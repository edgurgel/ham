defmodule Ham.TypeCheckerTest do
  use ExUnit.Case, async: true
  alias Ham.TypeChecker

  alias Ham.Test.{
    AdditionalBehaviour,
    Behaviour,
    Impl,
    LooseImplementation,
    MultiBehaviourImplementation,
    SmallBehaviour,
    SmallImplementation,
    TestModule
  }

  describe "validate/4" do
    test "valid type" do
      assert :ok = TypeChecker.validate(TestModule, :sum, [1, 2], 3)
    end

    test "valid behaviour type" do
      assert :ok =
               TypeChecker.validate(MultiBehaviourImplementation, :other_foo, [1], 3, [
                 SmallBehaviour
               ])
    end

    test "invalid type" do
      assert {:error, error} = TypeChecker.validate(TestModule, :sum, ["a", 2], :not_ok)

      assert Ham.TypeMatchError.translate(error) == [
               "1st argument value \"a\" does not match 1st parameter's type number().",
               "Value \"a\" does not match type integer() | float().",
               "Returned value :not_ok does not match type number().",
               "Value :not_ok does not match type integer() | float()."
             ]
    end

    test "specs that name their module" do
      assert :ok = TypeChecker.validate(:erlang, :abs, [-1], 1)
      assert {:error, _error} = TypeChecker.validate(:erlang, :abs, [-1], :not_ok)
    end

    test "unknown type" do
      assert {:error, error} = TypeChecker.validate(EstModule, :unknown, ["a", 2], :not_ok)

      assert Ham.TypeMatchError.translate(error) == ["Could not load module EstModule."]

      assert {:error, error} = TypeChecker.validate(:unknown_module, :unknown, [], :ok)
      assert Ham.TypeMatchError.translate(error) == ["Could not load module :unknown_module."]
    end

    test "unknown behaviour type" do
      assert {:error, error} =
               TypeChecker.validate(MultiBehaviourImplementation, :other_foo, [1], 3, [
                 UnknownBehaviour
               ])

      assert Ham.TypeMatchError.translate(error) == ["Could not load module UnknownBehaviour."]
    end
  end

  describe "strict" do
    test "function with a typespec" do
      assert :ok = validate_strict(TestModule, :sum, [1, 2], 3)
      assert :ok = validate_strict(:erlang, :abs, [-1], 1)
      assert ["1st argument value" <> _ | _] = validate_strict(TestModule, :sum, ["a", 2], 3)
    end

    test "function without a typespec" do
      assert validate_strict(TestModule, :nospec_fun, [], :ok) ==
               ["Function Ham.Test.TestModule.nospec_fun/0 has no typespec."]
    end

    test "function that does not exist" do
      assert validate_strict(TestModule, :unknown, [], :ok) ==
               ["Function Ham.Test.TestModule.unknown/0 is undefined or private."]

      assert validate_strict(:lists, :unknown, [1], :ok) ==
               ["Function :lists.unknown/1 is undefined or private."]
    end

    test "wrong arity" do
      assert validate_strict(TestModule, :sum, [1], 1) ==
               ["Function Ham.Test.TestModule.sum/1 is undefined or private."]
    end

    test "callback as the only typespec" do
      module = MultiBehaviourImplementation

      assert :ok = validate_strict(module, :other_foo, [1], 3)
      assert :ok = validate_strict(module, :additional_foo, [], 3)

      assert ["Call does not match callback Ham.Test.SmallBehaviour.other_foo/1." | _] =
               validate_strict(module, :other_foo, ["a"], 3)

      assert ["Call does not match callback Ham.Test.AdditionalBehaviour.additional_foo/0." | _] =
               validate_strict(module, :additional_foo, [], "a")

      assert validate_strict(module, :nospec_fun, [], 1) ==
               ["Function Ham.Test.MultiBehaviourImplementation.nospec_fun/0 has no typespec."]
    end

    test "typespec that allows more than the callback" do
      assert :ok = validate_strict(LooseImplementation, :other_foo, [1], 3)

      assert :ok =
               TypeChecker.validate(LooseImplementation, :other_foo, ["a"], 3, [SmallBehaviour])

      assert validate_strict(LooseImplementation, :other_foo, ["a"], 3) == [
               "Call does not match callback Ham.Test.SmallBehaviour.other_foo/1.",
               "1st argument value \"a\" does not match 1st parameter's type number().",
               "Value \"a\" does not match type integer() | float()."
             ]
    end

    test "typespec that allows less than the callback" do
      assert :ok = validate_strict(LooseImplementation, :foo, [], 1)
      assert :ok = TypeChecker.validate(LooseImplementation, :foo, [], 1.5, [SmallBehaviour])

      assert ["Returned value 1.5 does not match type integer()." | _] =
               validate_strict(LooseImplementation, :foo, [], 1.5)
    end

    test "behaviour that the module does not declare" do
      module = SmallImplementation

      assert ["Function " <> _] = validate_strict(module, :additional_foo, [], 1)
      assert :ok = validate_strict(module, :additional_foo, [], 1, [AdditionalBehaviour])

      assert ["Call does not match callback" <> _ | _] =
               validate_strict(module, :additional_foo, [], "a", [AdditionalBehaviour])
    end

    test "behaviours of Erlang modules and protocol implementations" do
      assert :ok = validate_strict(:error_logger_tty_h, :init, [[]], {:ok, :state})

      assert ["Call does not match callback :gen_event.init/1." | _] =
               validate_strict(:error_logger_tty_h, :init, [[]], :not_ok)

      assert :ok = validate_strict(Enumerable.List, :count, [[1]], {:error, Enumerable.List})

      assert ["Call does not match callback Enumerable.count/1." | _] =
               validate_strict(Enumerable.List, :count, [[1]], 1)
    end

    @tag :tmp_dir
    test "declared behaviour that can't be loaded", %{tmp_dir: tmp_dir} do
      module = Ham.TypeCheckerTest.UnknownDeclared

      ExUnit.CaptureIO.capture_io(:stderr, fn ->
        [{^module, beam}] =
          Code.compile_string("""
          defmodule #{inspect(module)} do
            # Typespecs are part of the debug info, which `mix test` leaves out
            @compile :debug_info
            @behaviour UnknownBehaviour
            def foo, do: 1
          end
          """)

        File.write!(Path.join(tmp_dir, "#{module}.beam"), beam)
      end)

      Code.prepend_path(tmp_dir)
      on_exit(fn -> Code.delete_path(tmp_dir) end)

      assert validate_strict(module, :foo, [], 1) == ["Could not load module UnknownBehaviour."]
    end

    test "callback that the module does not implement" do
      assert :ok = TypeChecker.validate(TestModule, :other_foo, [1], 3, [SmallBehaviour])

      assert validate_strict(TestModule, :other_foo, [1], 3, [SmallBehaviour]) ==
               ["Function Ham.Test.TestModule.other_foo/1 is undefined or private."]
    end

    defp validate_strict(module, function_name, args, return_value, behaviours \\ []) do
      with {:error, error} <-
             TypeChecker.validate(module, function_name, args, return_value, behaviours, true) do
        Ham.TypeMatchError.translate(error)
      end
    end
  end

  describe "union" do
    test "pass first type" do
      assert_pass(:foo_union, :a)
    end

    test "pass second type" do
      assert_pass(:foo_union, :b)
    end

    test "fail" do
      assert_fail(:foo_union, :c)
    end

    test "provides deepest stacktrace" do
      assert_fail(:foo_uneven_union, %{a: "a"}, ~r/Map value/)
    end
  end

  describe "any()" do
    test "pass" do
      assert_pass(:foo_any, :baz)
    end
  end

  describe "none()" do
    test "fail" do
      assert_fail(:foo_none, :baz)
    end
  end

  describe "atom()" do
    test "pass" do
      assert_pass(:foo_atom, :baz)
    end

    test "fail" do
      assert_fail(:foo_atom, "baz")
    end
  end

  describe "map()" do
    test "pass" do
      assert_pass(:foo_map, %{a: 1})
    end

    test "fail" do
      assert_fail(:foo_map, :baz)
    end
  end

  describe "pid()" do
    test "pass" do
      assert_pass(:foo_pid, self())
    end

    test "fail" do
      assert_fail(:foo_pid, 1)
    end
  end

  describe "port()" do
    test "pass" do
      assert_pass(:foo_port, hd(Port.list()))
    end

    test "fail" do
      assert_fail(:foo_port, :baz)
    end
  end

  describe "reference()" do
    test "pass" do
      assert_pass(:foo_reference, Kernel.make_ref())
    end

    test "fail" do
      assert_fail(:foo_reference, :baz)
    end
  end

  describe "struct()" do
    test "pass" do
      assert_pass(:foo_struct, %Ham.Test.Struct{foo: :bar})
    end

    test "fail" do
      assert_fail(:foo_struct, %{foo: :bar})
    end
  end

  describe "string()" do
    test "pass" do
      assert_pass(:foo_string, ~c"abc")
    end

    test "fail" do
      assert_fail(:foo_string, "abc")
    end
  end

  describe "tuple()" do
    test "pass empty" do
      assert_pass(:foo_tuple, {})
    end

    test "pass 1-tuple" do
      assert_pass(:foo_tuple, {:a})
    end

    test "fail" do
      assert_fail(:foo_tuple, [])
    end
  end

  describe "float()" do
    test "pass" do
      assert_pass(:foo_float, 0.0)
    end

    test "fail" do
      assert_fail(:foo_float, 0)
    end
  end

  describe "integer()" do
    test "pass" do
      assert_pass(:foo_integer, 0)
    end

    test "fail" do
      assert_fail(:foo_integer, 0.0)
    end
  end

  describe "neg_integer()" do
    test "pass" do
      assert_pass(:foo_neg_integer, -1)
    end

    test "fail float" do
      assert_fail(:foo_neg_integer, -1.0)
    end

    test "fail zero" do
      assert_fail(:foo_neg_integer, 0)
    end
  end

  describe "non_neg_integer()" do
    test "pass" do
      assert_pass(:foo_non_neg_integer, 0)
    end

    test "fail float" do
      assert_fail(:foo_non_neg_integer, 0.0)
    end

    test "fail" do
      assert_fail(:foo_non_neg_integer, -1)
    end
  end

  describe "pos_integer()" do
    test "pass" do
      assert_pass(:foo_pos_integer, 1)
    end

    test "fail float" do
      assert_fail(:foo_pos_integer, 1.0)
    end

    test "fail zero" do
      assert_fail(:foo_pos_integer, 0)
    end
  end

  describe "list(type)" do
    test "empty pass" do
      assert_pass(:foo_list, [])
    end

    test "pass" do
      assert_pass(:foo_list, [:a, :b])
    end

    test "fail" do
      assert_fail(:foo_list, [:a, 1, :b])
    end

    test "fail shows the index of the element" do
      assert_fail(:foo_list, [], [:a, 1, :b], ~r/Element 1 at index 1 does not match/)
    end

    test "improper fail" do
      assert_fail(:foo_list, [], [:a | :b], ~r/Got an improper list/)
      assert_fail(:foo_list, [], [:a, :b | :c], ~r/Got an improper list/)
    end
  end

  describe "nonempty_list(type)" do
    test "empty fail" do
      assert_fail(:foo_nonempty_list, [])
    end

    test "pass" do
      assert_pass(:foo_nonempty_list, [:a, :b])
    end

    test "fail" do
      assert_fail(:foo_nonempty_list, [:a, 1, :b])
    end

    test "improper fail" do
      assert_fail(:foo_nonempty_list, [], [:a | :b], ~r/Got an improper list/)
      assert_fail(:foo_nonempty_list, [], [:a, :b | :c], ~r/Got an improper list/)
    end
  end

  describe "maybe_improper_list(type1, type2)" do
    test "empty list pass" do
      assert_pass(:foo_maybe_improper_list, [])
    end

    test "proper list type pass" do
      assert_pass(:foo_maybe_improper_list, [:a])
    end

    test "proper list type fail" do
      assert_fail(:foo_maybe_improper_list, [:b])
    end

    test "improper list type fail" do
      assert_fail(:foo_maybe_improper_list, [:a | :a])
    end

    test "improper list type pass" do
      assert_pass(:foo_maybe_improper_list, [:a | :b])
      assert_pass(:foo_maybe_improper_list, [:a, :a | :b])
    end
  end

  describe "nonempty_improper_list(type1, type2)" do
    test "empty list fail" do
      assert_fail(:foo_nonempty_improper_list, [])
    end

    test "proper list fail" do
      assert_fail(:foo_nonempty_improper_list, [:b])
    end

    test "improper list type fail" do
      assert_fail(:foo_nonempty_improper_list, [:a | :a])
    end

    test "improper list pass" do
      assert_pass(:foo_nonempty_improper_list, [:a | :b])
    end
  end

  describe "nonempty_maybe_improper_list(type1, type2)" do
    test "empty list fail" do
      assert_fail(:foo_nonempty_maybe_improper_list, [])
    end

    test "proper list type pass" do
      assert_pass(:foo_nonempty_maybe_improper_list, [:a])
    end

    test "proper list type fail" do
      assert_fail(:foo_nonempty_maybe_improper_list, [:b])
    end

    test "improper list type fail" do
      assert_fail(:foo_nonempty_maybe_improper_list, [:a | :a])
    end

    test "improper list type pass" do
      assert_pass(:foo_nonempty_maybe_improper_list, [:a | :b])
    end
  end

  describe "atom literal" do
    test "pass" do
      assert_pass(:foo_atom_literal, :ok)
    end

    test "fail" do
      assert_fail(:foo_atom_literal, :other)
    end
  end

  describe "empty bitstring literal" do
    test "pass" do
      assert_pass(:foo_empty_bitstring_literal, <<>>)
    end

    test "fail" do
      assert_fail(:foo_empty_bitstring_literal, <<1>>)
    end
  end

  describe "bitstring with size literal" do
    test "pass" do
      assert_pass(:foo_bitstring_size_literal, <<1::size(3)>>)
    end

    test "fail" do
      assert_fail(:foo_bitstring_size_literal, <<1::size(4)>>)
    end
  end

  describe "bitstring with unit literal" do
    test "pass" do
      assert_pass(:foo_bitstring_unit_literal, <<1::9>>)
    end

    test "fail" do
      assert_fail(:foo_bitstring_unit_literal, <<1::7>>)
    end
  end

  describe "bitstring with size and unit literal" do
    test "pass" do
      assert_pass(:foo_bitstring_size_unit_literal, <<1::8>>)
    end

    test "fail" do
      assert_fail(:foo_bitstring_size_unit_literal, <<1::7>>)
    end

    test "pass with exactly the size" do
      assert_pass(:foo_binary_size_unit_literal, "ab")
    end

    test "fail when shorter than the size" do
      assert_fail(:foo_binary_size_unit_literal, "a")
      assert_fail(:foo_binary_size_unit_literal, "")
    end
  end

  describe "nullary function literal" do
    test "pass" do
      assert_pass(:foo_nullary_function_literal, fn -> nil end)
    end

    test "fail" do
      assert_fail(:foo_nullary_function_literal, fn _ -> nil end)
    end
  end

  describe "binary function literal" do
    test "pass" do
      assert_pass(:foo_binary_function_literal, fn _, _ -> nil end)
    end

    test "fail" do
      assert_fail(:foo_binary_function_literal, fn _, _, _ -> nil end)
    end
  end

  describe "any arity function literal" do
    test "pass zero" do
      assert_pass(:foo_any_arity_function_literal, fn -> nil end)
    end

    test "pass two" do
      assert_pass(:foo_any_arity_function_literal, fn _, _ -> nil end)
    end

    test "fail non function" do
      assert_fail(:foo_any_arity_function_literal, :fun)
    end
  end

  describe "integer literal" do
    test "pass" do
      assert_pass(:foo_integer_literal, 1)
    end

    test "fail" do
      assert_fail(:foo_integer_literal, 2)
    end
  end

  describe "negative integer literal" do
    test "pass" do
      assert_pass(:foo_neg_integer_literal, -1)
    end

    test "fail" do
      assert_fail(:foo_neg_integer_literal, 1)
    end

    test "fail float" do
      assert_fail(:foo_neg_integer_literal, -1.0)
    end
  end

  describe "integer range literal" do
    test "pass" do
      assert_pass(:foo_integer_range_literal, 5)
    end

    test "fail" do
      assert_fail(:foo_integer_range_literal, 11)
    end
  end

  describe "negative integer range literal" do
    test "pass" do
      for value <- [-10, -7, -5], do: assert_pass(:foo_neg_integer_range_literal, value)
    end

    test "fail" do
      for value <- [-11, -4, 7, -7.0], do: assert_fail(:foo_neg_integer_range_literal, value)
    end
  end

  describe "negative to positive integer range literal" do
    test "pass" do
      for value <- [-5, -3, 0, 5], do: assert_pass(:foo_neg_to_pos_integer_range_literal, value)
    end

    test "fail" do
      for value <- [-6, 6, 0.0] do
        assert_fail(:foo_neg_to_pos_integer_range_literal, value)
      end
    end

    test "fail shows the range" do
      assert_fail(:foo_neg_to_pos_integer_range_literal, 6, ~r/type -5\.\.5/)
    end
  end

  describe "list literal" do
    test "empty pass" do
      assert_pass(:foo_list_literal, [])
    end

    test "pass" do
      assert_pass(:foo_list_literal, [:a, :b])
    end

    test "fail" do
      assert_fail(:foo_list_literal, [:a, 1, :b])
    end
  end

  describe "empty list literal" do
    test "pass" do
      assert_pass(:foo_empty_list_literal, [])
    end

    test "fail" do
      assert_fail(:foo_empty_list_literal, [:a])
    end
  end

  describe "nonempty any list literal" do
    test "empty fail" do
      assert_fail(:foo_nonempty_any_list_literal, [])
    end

    test "pass" do
      assert_pass(:foo_nonempty_any_list_literal, [:a, :b])
    end

    test "fail" do
      assert_pass(:foo_nonempty_any_list_literal, [:a, 1, :b])
    end
  end

  describe "nonempty list literal" do
    test "empty fail" do
      assert_fail(:foo_nonempty_list_literal, [])
    end

    test "pass" do
      assert_pass(:foo_nonempty_list_literal, [:a, :b])
    end

    test "fail" do
      assert_fail(:foo_nonempty_list_literal, [:a, 1, :b])
    end
  end

  describe "keyword list literal" do
    test "empty pass" do
      assert_pass(:foo_keyword_list_literal, [])
    end

    test "missing key pass" do
      assert_pass(:foo_keyword_list_literal, key1: :bar)
    end

    test "different order pass" do
      assert_pass(:foo_keyword_list_literal, key2: 2, key1: :bar)
    end

    test "unknown key fail" do
      assert_fail(:foo_keyword_list_literal, key3: "bar")
    end

    test "wrong type fail" do
      assert_fail(:foo_keyword_list_literal, key1: "bar")
    end
  end

  describe "empty map literal" do
    test "pass" do
      assert_pass(:foo_empty_map_literal, %{})
    end

    test "fail" do
      assert_fail(:foo_empty_map_literal, %{a: 1})
    end
  end

  describe "map with required atom key literal" do
    test "empty fail" do
      assert_fail(:foo_map_required_atom_key_literal, %{})
    end

    test "pass" do
      assert_pass(:foo_map_required_atom_key_literal, %{key: :bar})
    end

    test "unknown key fail" do
      assert_fail(:foo_map_required_atom_key_literal, %{key: :bar, key2: :baz})
    end
  end

  describe "map with required key literal" do
    test "empty fail" do
      assert_fail(:foo_map_required_key_literal, %{})
    end

    test "pass" do
      assert_pass(:foo_map_required_key_literal, %{key: :bar})
    end

    test "pass multiple keys matching type" do
      assert_pass(:foo_map_required_key_literal, %{key1: :bar, key2: :baz})
    end

    test "unknown key type fail" do
      assert_fail(:foo_map_required_key_literal, %{key1: :bar, key2: 1})
    end
  end

  describe "map with optional key literal" do
    test "empty pass" do
      assert_pass(:foo_map_optional_key_literal, %{})
    end

    test "pass" do
      assert_pass(:foo_map_optional_key_literal, %{key: :bar})
    end

    test "unknown key type fail" do
      assert_fail(:foo_map_optional_key_literal, %{key1: :bar, key2: 1})
    end
  end

  describe "map with required and optional keys literal" do
    test "empty fail" do
      assert_fail(:foo_map_required_and_optional_key_literal, %{})
    end

    test "pass without optional" do
      assert_pass(:foo_map_required_and_optional_key_literal, %{key: :bar})
    end

    test "pass multiple keys matching required type" do
      assert_pass(:foo_map_required_and_optional_key_literal, %{key1: :bar, key2: :baz})
    end

    test "pass optional key type" do
      assert_pass(:foo_map_required_and_optional_key_literal, %{:key1 => :bar, 1 => 2})
    end

    test "fail unknown type" do
      assert_fail(:foo_map_required_and_optional_key_literal, %{key1: :bar, key2: []})
    end
  end

  describe "map with overlapping required key types" do
    test "empty fail" do
      assert_fail(:foo_map_overlapping_required_types_literal, %{})
    end

    test "one key fulfilling both pass" do
      assert_pass(:foo_map_overlapping_required_types_literal, %{foo: :bar})
    end
  end

  describe "map with __struct__ key" do
    test "empty fail" do
      assert_fail(:foo_map_struct_key, %{})
    end

    test "pass" do
      assert_pass(:foo_map_struct_key, %{
        __struct__: :foo,
        key: 42
      })
    end

    test "fail with missing __struct__" do
      assert_fail(:foo_map_struct_key, %{key: 42})
    end

    test "fail with incorrect __struct__" do
      assert_fail(:foo_map_struct_key, %{
        __struct__: "wrong type",
        key: 42
      })
    end

    test "fail with incorrect fields" do
      assert_fail(:foo_map_struct_key, %{
        __struct__: :foo,
        key: "not a number"
      })
    end

    test "fail with incorrect __struct__ and fields" do
      assert_fail(:foo_map_struct_key, %{
        __struct__: "wrong type",
        key: "not a number"
      })
    end

    test "user type" do
      assert_pass(:foo_map_struct_key_user_type, %{__struct__: :foo, key: 42})
      assert_fail(:foo_map_struct_key_user_type, %{__struct__: :other, key: 42})
      assert_fail(:foo_map_struct_key_user_type, %{__struct__: :foo, key: "not a number"})
      assert_fail(:foo_map_struct_key_user_type, %{__struct__: 1, key: 42})
    end

    test "integer" do
      assert_pass(:foo_map_struct_key_integer, %{__struct__: 1})
      assert_fail(:foo_map_struct_key_integer, %{__struct__: 2})
      assert_fail(:foo_map_struct_key_integer, %{__struct__: :foo})
    end

    test "there twice" do
      assert_pass(:foo_map_struct_key_twice, %{__struct__: :foo, key: 42})
      assert_fail(:foo_map_struct_key_twice, %{__struct__: :other, key: 42})
      assert_fail(:foo_map_struct_key_twice, %{__struct__: :foo, key: "not a number"})
      assert_fail(:foo_map_struct_key_twice, %{__struct__: 1, key: 42})
    end
  end

  describe "map with a __struct__ that is not an atom" do
    test "is a map like any other" do
      assert_pass(:foo_map, %{__struct__: 1})
      assert_pass(:foo_map_optional_key_literal, %{})
      assert_pass(:map_type_with_underscore, %{:__struct__ => 1, "key" => 2})
      assert_fail(:foo_map_optional_key_literal, %{__struct__: 1}, ~r/for key :__struct__/)
      assert_fail(:foo_map_required_atom_key_literal, %{__struct__: 1, key: :ok})
    end

    test "is not a struct" do
      assert_fail(
        :foo_struct_literal,
        %{__struct__: 1, foo: :bar},
        ~r/:__struct__.*Ham.Test.Struct/
      )
    end
  end

  describe "struct literal" do
    test "fail map" do
      assert_fail(:foo_struct_literal, %{foo: :bar})
    end

    test "fail different struct" do
      assert_fail(:foo_struct_literal, %Ham.Test.OtherStruct{})
    end

    test "pass default struct" do
      assert_pass(:foo_struct_literal, %Ham.Test.Struct{})
    end

    test "pass struct with fields" do
      assert_pass(:foo_struct_literal, %Ham.Test.Struct{foo: 1})
    end
  end

  describe "struct with fields literal" do
    test "fail map" do
      assert_fail(:foo_struct_fields_literal, %{foo: 1})
    end

    test "fail default struct" do
      assert_fail(:foo_struct_fields_literal, %Ham.Test.Struct{})
    end

    test "pass struct with correct fields" do
      assert_pass(:foo_struct_fields_literal, %Ham.Test.Struct{foo: 1})
    end

    test "fail struct with incorrect fields" do
      assert_fail(:foo_struct_fields_literal, %Ham.Test.Struct{foo: "bar"})
    end
  end

  describe "empty tuple" do
    test "pass" do
      assert_pass(:foo_empty_tuple_literal, {})
    end

    test "fail" do
      assert_fail(:foo_empty_tuple_literal, {:foo})
    end
  end

  describe "2-tuple" do
    test "fail different size" do
      assert_fail(:foo_two_tuple_literal, {:foo})
    end

    test "fail wrong type" do
      assert_fail(:foo_two_tuple_literal, {:error, :reason})
    end

    test "pass" do
      assert_pass(:foo_two_tuple_literal, {:ok, :details})
    end
  end

  describe "term()" do
    test "pass" do
      assert_pass(:foo_term, :any)
    end
  end

  describe "arity()" do
    test "pass" do
      assert_pass(:foo_arity, 100)
    end

    test "fail >255" do
      assert_fail(:foo_arity, 300)
    end

    test "fail <0" do
      assert_fail(:foo_arity, -1)
    end
  end

  describe "as_boolean(type)" do
    test "pass type" do
      assert_pass(:foo_as_boolean, :ok)
    end

    test "fail wrong type" do
      assert_fail(:foo_as_boolean, :error)
    end
  end

  describe "binary()" do
    test "pass string" do
      assert_pass(:foo_binary, "abc")
    end

    test "fail bitstring" do
      assert_fail(:foo_binary, <<1::7>>)
    end
  end

  describe "bitstring()" do
    test "pass string" do
      assert_pass(:foo_bitstring, "abc")
    end

    test "pass bitstring" do
      assert_pass(:foo_bitstring, <<1::7>>)
    end

    test "fail other" do
      assert_fail(:foo_bitstring, 1)
    end
  end

  describe "nonempty_binary()" do
    test "pass" do
      assert_pass(:foo_nonempty_binary, "abc")
    end

    test "fail empty" do
      assert_fail(:foo_nonempty_binary, "")
    end

    test "fail bitstring" do
      assert_fail(:foo_nonempty_binary, <<1::7>>)
    end

    test "fail other" do
      assert_fail(:foo_nonempty_binary, 1)
    end
  end

  describe "nonempty_bitstring()" do
    test "pass binary" do
      assert_pass(:foo_nonempty_bitstring, "abc")
    end

    test "pass bitstring" do
      assert_pass(:foo_nonempty_bitstring, <<1::7>>)
    end

    test "fail empty" do
      assert_fail(:foo_nonempty_bitstring, <<>>)
    end

    test "fail other" do
      assert_fail(:foo_nonempty_bitstring, 1)
    end
  end

  describe "bool()" do
    test "pass true" do
      assert_pass(:foo_bool, true)
    end

    test "pass false" do
      assert_pass(:foo_bool, false)
    end

    test "fail nil" do
      assert_fail(:foo_bool, nil)
    end
  end

  describe "boolean()" do
    test "pass true" do
      assert_pass(:foo_boolean, true)
    end

    test "pass false" do
      assert_pass(:foo_boolean, false)
    end

    test "fail nil" do
      assert_fail(:foo_boolean, nil)
    end
  end

  describe "byte()" do
    test "pass" do
      assert_pass(:foo_byte, 100)
    end

    test "fail >255" do
      assert_fail(:foo_byte, 300)
    end

    test "fail <0" do
      assert_fail(:foo_byte, -1)
    end
  end

  describe "char()" do
    test "pass" do
      assert_pass(:foo_char, 0x100000)
    end

    test "fail >0x10FFFF" do
      assert_fail(:foo_char, 0x200000)
    end

    test "fail <0" do
      assert_fail(:foo_char, -1)
    end
  end

  describe "charlist()" do
    test "pass" do
      assert_pass(:foo_charlist, [65])
    end

    test "fail" do
      assert_fail(:foo_charlist, "A")
    end
  end

  describe "nonempty_charlist()" do
    test "pass" do
      assert_pass(:foo_nonempty_charlist, [65])
    end

    test "fail empty" do
      assert_fail(:foo_nonempty_charlist, [])
    end

    test "fail string" do
      assert_fail(:foo_nonempty_charlist, "A")
    end
  end

  describe "fun()" do
    test "pass" do
      assert_pass(:foo_fun, fn -> nil end)
    end

    test "fail" do
      assert_fail(:foo_fun, :fun)
    end
  end

  describe "function()" do
    test "pass" do
      assert_pass(:foo_function, fn -> nil end)
    end

    test "fail" do
      assert_fail(:foo_function, :fun)
    end
  end

  describe "identifier()" do
    test "pass pid" do
      assert_pass(:foo_identifier, self())
    end

    test "pass port" do
      assert_pass(:foo_identifier, hd(Port.list()))
    end

    test "pass reference" do
      assert_pass(:foo_identifier, Kernel.make_ref())
    end

    test "fail integer" do
      assert_fail(:foo_identifier, 1)
    end
  end

  describe "iodata()" do
    test "pass iolist" do
      assert_pass(:foo_iodata, [[123 | "a"] | "ab"])
    end

    test "pass binary" do
      assert_pass(:foo_iodata, "abc")
    end

    test "fail" do
      assert_fail(:foo_iodata, [:a])
    end
  end

  describe "iolist()" do
    test "pass" do
      assert_pass(:foo_iolist, [[123 | "a"] | "ab"])
    end

    test "fail" do
      assert_fail(:foo_iolist, [:a])
    end
  end

  describe "keyword()" do
    test "pass" do
      assert_pass(:foo_keyword, a: 1)
    end

    test "fail" do
      assert_fail(:foo_keyword, [{1, 2}])
    end
  end

  describe "keyword(type)" do
    test "pass" do
      assert_pass(:foo_keyword_type, a: 1)
    end

    test "fail" do
      assert_fail(:foo_keyword_type, a: :b)
    end
  end

  describe "list()" do
    test "pass empty" do
      assert_pass(:foo_list_any, [])
    end

    test "pass nonempty" do
      assert_pass(:foo_list_any, [1])
    end

    test "fail" do
      assert_fail(:foo_list_any, "")
    end

    test "improper fail" do
      assert_fail(:foo_list_any, [], [1 | 2], ~r/Got an improper list/)
      assert_fail(:foo_list_any, [], [1, 2 | 3], ~r/Got an improper list/)
    end
  end

  describe "nonempty_list()" do
    test "pass" do
      assert_pass(:foo_nonempty_list_any, [1])
    end

    test "fail empty" do
      assert_fail(:foo_nonempty_list_any, [])
    end

    test "improper fail" do
      assert_fail(:foo_nonempty_list_any, [], [1 | 2], ~r/Got an improper list/)
      assert_fail(:foo_nonempty_list_any, [], [1, 2 | 3], ~r/Got an improper list/)
    end
  end

  describe "maybe_improper_list()" do
    test "empty list pass" do
      assert_pass(:foo_maybe_improper_list_any, [])
    end

    test "proper list type pass" do
      assert_pass(:foo_maybe_improper_list_any, [:a])
    end

    test "improper list type pass" do
      assert_pass(:foo_maybe_improper_list_any, [:a | :b])
    end

    test "not list fail" do
      assert_fail(:foo_maybe_improper_list_any, "b")
    end
  end

  describe "nonempty_maybe_improper_list()" do
    test "empty list fail" do
      assert_fail(:foo_nonempty_maybe_improper_list_any, [])
    end

    test "proper list pass" do
      assert_pass(:foo_nonempty_maybe_improper_list_any, [:a])
    end

    test "improper list type pass" do
      assert_pass(:foo_nonempty_maybe_improper_list_any, [:a | :b])
    end
  end

  describe "mfa()" do
    test "pass" do
      assert_pass(:foo_mfa, {Enum, :map, 2})
    end

    test "fail" do
      assert_fail(:foo_mfa, {Enum, :map, -1})
    end
  end

  describe "module()" do
    test "pass" do
      assert_pass(:foo_module, Enum)
    end

    test "fail" do
      assert_fail(:foo_module, "Enum")
    end
  end

  describe "no_return()" do
    test "fail" do
      assert_fail(:foo_no_return, :foo)
    end
  end

  describe "node()" do
    test "pass" do
      assert_pass(:foo_node, :node)
    end

    test "fail" do
      assert_fail(:foo_node, "node")
    end
  end

  describe "number()" do
    test "pass integer" do
      assert_pass(:foo_number, 1)
    end

    test "pass float" do
      assert_pass(:foo_number, 1.0)
    end

    test "fail" do
      assert_fail(:foo_number, "baz")
    end
  end

  describe "timeout()" do
    test "pass :infinity" do
      assert_pass(:foo_timeout, :infinity)
    end

    test "fail other atoms" do
      assert_fail(:foo_timeout, :foo)
    end

    test "pass non negative integer" do
      assert_pass(:foo_timeout, 0)
    end

    test "fail negative integer" do
      assert_fail(:foo_timeout, -1)
    end

    test "fail float" do
      assert_fail(:foo_timeout, 1.0)
    end
  end

  describe "remote type" do
    test "fail" do
      assert_fail(:foo_remote_type, :foo)
    end

    test "pass" do
      assert_pass(:foo_remote_type, [1])
    end
  end

  describe "remote type with param" do
    test "pass" do
      assert_pass(:foo_remote_type_with_arg, [[1]])
    end

    test "fail" do
      assert_fail(:foo_remote_type_with_arg, [1])
    end
  end

  describe "nonexistent remote module" do
    test "fail" do
      assert_fail(:foo_nonexistent_remote_module, :foo)
    end
  end

  describe "nonexistent remote type" do
    test "fail" do
      assert_fail(:foo_nonexistent_remote_type, :foo)
    end
  end

  describe "protocol remote type" do
    test "pass" do
      assert_pass(:foo_protocol_remote_type, [])
    end

    test "fail" do
      assert_fail(:foo_protocol_remote_type, :a)
    end
  end

  describe "user type" do
    test "pass" do
      assert_pass(:foo_user_type, [[:foo_type]])
    end

    test "fail" do
      assert_fail(:foo_user_type, [[:other_type]])
    end
  end

  describe "user type defined in module" do
    test "pass" do
      assert_pass(:foo_module_user_type, :foo_type)
    end

    test "fail" do
      assert_fail(:foo_module_user_type, :other_type)
    end
  end

  describe "user type as annotated param" do
    test "pass" do
      assert_pass(:foo_ann_type_user_type, [:foo_type], :ok)
    end

    test "fail" do
      assert_fail(:foo_ann_type_user_type, [:foo_type_wrong], :ok)
      assert_fail(:foo_ann_type_user_type, [:foo_type], :not_ok)
    end
  end

  describe "annotated return type" do
    test "pass" do
      assert_pass(:foo_annotated_return_type, :return_type)
    end

    test "fail" do
      assert_fail(:foo_annotated_return_type, :other_type)
    end
  end

  describe "annotated type in a container" do
    test "pass" do
      assert_pass(:foo_annotated_type_in_container, {:correct_type})
    end

    test "fail" do
      assert_fail(:foo_annotated_type_in_container, {:incorrect_type})
    end
  end

  describe "local type as remote type param" do
    test "pass" do
      assert_pass(:foo_remote_param_type, {:ok, :local})
    end

    test "fail" do
      assert_fail(:foo_remote_param_type, {:ok, :other})
    end
  end

  describe "arg type checking" do
    test "no args pass" do
      assert_pass(:foo_no_arg, :ok)
    end

    test "unnamed arg pass" do
      assert_pass(:foo_unnamed_arg, [:bar], :ok)
    end

    test "unnamed arg fail" do
      assert_fail(
        :foo_unnamed_arg,
        ["bar"],
        :ok,
        ~r/1st argument value "bar" does not match 1st parameter's type atom()./
      )
    end

    test "named arg pass" do
      assert_pass(:foo_named_arg, [:bar], :ok)
    end

    test "named arg fail" do
      assert_fail(
        :foo_named_arg,
        ["bar"],
        :ok,
        ~r/1st argument value "bar" does not match 1st parameter's type atom\(\) \("arg1"\)/
      )
    end

    test "named and unnamed arg pass" do
      assert_pass(:foo_named_and_unnamed_arg, [:bar, 1], :ok)
    end

    test "named and unnamed arg fail" do
      assert_fail(
        :foo_named_and_unnamed_arg,
        [:bar, "baz"],
        :ok,
        ~r/2nd argument value "baz" does not match 2nd parameter's type number\(\) \("arg2"\)/
      )
    end

    test "the argument with the most reasons is reported, or else the first" do
      assert_pass(:two_args, [:a, [1]], :ok)

      # The list has a reason for its element
      assert_fail(:two_args, [1, [:a]], :ok, ~r/\A2nd argument value \[:a\]/)
      assert_fail(:two_args, ["a", 1], :ok, ~r/\A1st argument value "a"/)
      assert_fail(:two_args, [:a, [:a]], :ok, ~r/\A2nd argument value \[:a\]/)
    end

    test "remote type arg pass" do
      assert_pass(:foo_remote_type_arg, [[]], :ok)
    end
  end

  describe "multiple typespec for one function" do
    test "passes first typespec" do
      assert_pass(:foo_multiple_typespec, [:a], :a)
    end

    test "passes second typespec" do
      assert_pass(:foo_multiple_typespec, [:b], :b)
    end

    test "fails mix of typespecs" do
      assert_fail(:foo_multiple_typespec, [:a], :b)
    end
  end

  describe "nested parametrized types" do
    test "pass" do
      assert_pass(:foo_nested_param_types, :param)
    end

    test "fail" do
      assert_fail(:foo_nested_param_types, :wrong_param)
    end
  end

  describe "multiline parametrized types" do
    test "works when param usage is on a line other than declaration line" do
      assert_pass(:foo_multiline_param_type, %{value: :arg})
    end
  end

  describe "private types" do
    test "pass" do
      assert_pass(:foo_private_type, :private_value)
    end

    test "fail" do
      assert_fail(:foo_private_type, :other)
    end
  end

  describe "opaque types" do
    test "pass" do
      assert_pass(:foo_opaque_type, :opaque_value)
    end

    test "fail" do
      assert_fail(:foo_opaque_type, :other)
    end
  end

  describe "guarded functions" do
    test "pass" do
      assert_pass(:foo_guarded, [1], [1])
    end

    test "fail" do
      assert_fail(:foo_guarded, [1], 1)
    end

    test "pass with a variable without a constraint" do
      assert_pass(:foo_unconstrained_var, [[:a]], {:ok, :a})
    end

    test "fail with a variable without a constraint" do
      assert_fail(:foo_unconstrained_var, [:a], {:ok, :a})
      assert_fail(:foo_unconstrained_var, [[:a]], :a)
    end

    test "pass with a variable in its own constraint" do
      assert_pass(:foo_recursive_var, [[1, [2, [3]]]], [1, 2, 3])
    end

    test "fail with a variable in its own constraint" do
      assert_fail(:foo_recursive_var, [{1, 2}], [1, 2])
      assert_fail(:foo_recursive_var, [[1, [2]]], {1, 2})
    end
  end

  describe "module with multiple behaviours" do
    test "pass" do
      assert :ok =
               TypeChecker.validate(Impl, :other_foo, [456], 123, [
                 AdditionalBehaviour,
                 SmallBehaviour
               ])

      assert :ok =
               TypeChecker.validate(Impl, :additional_foo, [], 123, [
                 AdditionalBehaviour,
                 SmallBehaviour
               ])

      assert :ok =
               TypeChecker.validate(Impl, :nospec_fun, [], 1, [
                 AdditionalBehaviour,
                 SmallBehaviour
               ])
    end

    test "fail" do
      assert {:error, error} =
               TypeChecker.validate(Impl, :other_foo, ["binary"], :not_a_number, [
                 AdditionalBehaviour,
                 SmallBehaviour
               ])

      message = Ham.TypeMatchError.message(error)
      assert Regex.match?(~r/"binary" does not match 1st parameter's type number/, message)
      assert Regex.match?(~r/:not_a_number does not match type number/, message)
    end
  end

  describe "multiple options" do
    test "pass" do
      assert_pass(:foo_multiple_options_annotated, [], {:ok, "a", "b"})
    end

    test "fail" do
      assert_fail(
        :foo_multiple_options_annotated,
        [],
        :ok,
        ~r/type \{:ok, binary\(\), req :: binary\(\)\} | \{:more, binary\(\), req :: binary\(\)\} \("result"\)/
      )
    end
  end

  describe "Erlang constant expressions" do
    test "computed range" do
      for value <- [-8, 0, 7], do: assert_pass_erlang(:computed_range, value)
      for value <- [-9, 8, 0.0, :a], do: assert_fail_erlang(:computed_range, value)
    end

    test "character range" do
      for value <- [?a, ?m, ?z], do: assert_pass_erlang(:char_range, value)
      for value <- [?A, ?{, "a"], do: assert_fail_erlang(:char_range, value)
    end

    test "computed literal" do
      assert_pass_erlang(:computed_literal, 8)
      for value <- [1, 3, 8.0], do: assert_fail_erlang(:computed_literal, value)
    end

    test "character literal" do
      for value <- [?+, ?/], do: assert_pass_erlang(:char_literal, value)
      for value <- [?-, "+"], do: assert_fail_erlang(:char_literal, value)
    end

    test "computed size" do
      for value <- ["ab", "abc"], do: assert_pass_erlang(:computed_size, value)
      for value <- ["", "a", <<1::20>>, 16], do: assert_fail_erlang(:computed_size, value)
    end

    test "types of OTP" do
      assert :ok = TypeChecker.validate(:rand, :mwc59_value32, [1], 1)
    end

    defp assert_pass_erlang(function_name, value),
      do: assert(:ok = TypeChecker.validate(:test, function_name, [], value))

    defp assert_fail_erlang(function_name, value),
      do: assert({:error, _error} = TypeChecker.validate(:test, function_name, [], value))
  end

  test "nonempty_string()" do
    for value <- [~c"a", ~c"abc"] do
      assert :ok = TypeChecker.validate(:test, :nonempty_string, [], value)
    end

    for value <- [~c"", "abc", 42, [:a], [-1], [?a | ?b]] do
      assert {:error, _} = TypeChecker.validate(:test, :nonempty_string, [], value)
    end
  end

  test "dynamic()" do
    assert :ok = Ham.TypeEngine.match_type(:anything, {:type, 1, :dynamic, []})
  end

  test "unknown type" do
    for type <- [{:type, 1, :unknown, []}, {:unknown, 1}] do
      assert {:error, reasons} = Ham.TypeEngine.match_type(1, type)

      assert Exception.message(%Ham.TypeMatchError{reasons: reasons}) ==
               "Value 1 can't be checked because Ham doesn't know the type #{inspect(type)}."
    end
  end

  describe "records" do
    test "pass" do
      assert_pass(:record_type, [], {:person, "name", 1})
      assert Ham.apply(:test, :new, ["name", 180]) == {:person, "name", 180}
      assert Ham.apply(:test, :person, []) == {:person, "name", :_}
      assert Ham.apply(:test, :tree, []) == {:tree, 1, {:tree, 2, nil, nil}, nil}
      assert Ham.apply(:test, :user, []) == {:user, 1, [], {:point, 0, 0, :undefined}}
      assert Ham.apply(:test, :points, []) == [{:point, 0, 0, :undefined}]

      # A field without a type accepts anything
      assert :ok = TypeChecker.validate(:test, :point, [{:point, 1, 2, "a"}], {:point, 1, 2, {}})
    end

    test "fail" do
      assert_fail(:record_type, [], :ok)

      for value <- [{:person, 1}, {:person, "name", 1, 2}, {:other, "name", 1}, {:person}] do
        assert_fail(:record_type, [], value, ~r/does not match type :test.person_record\(\)/)
      end
    end

    test "fail with the field that does not match" do
      assert_fail(
        :record_type,
        [],
        {:person, "name", :_},
        ~r/Field height of record person with value :_ does not match field type integer\(\)/
      )

      assert {:error, error} =
               TypeChecker.validate(:test, :user, [], {:user, 0, [], {:point, 0, 0, nil}})

      assert Exception.message(error) =~ "Field id of record user with value 0"

      assert {:error, error} =
               TypeChecker.validate(
                 :test,
                 :user,
                 [],
                 {:user, 1, [{:person, "a", 1.0}], {:point, 0, 0, nil}}
               )

      assert Exception.message(error) =~ "Field height of record person with value 1.0"

      # The type of `home` gives `x` the type 0
      assert {:error, error} =
               TypeChecker.validate(:test, :user, [], {:user, 1, [], {:point, 1, 0, nil}})

      assert Exception.message(error) =~ "Field x of record point with value 1"

      assert {:error, error} =
               TypeChecker.validate(:test, :tree, [], {:tree, 1, {:tree, :a, nil, nil}, nil})

      assert Exception.message(error) =~ "Field value of record tree with value :a"

      assert {:error, error} =
               TypeChecker.validate(:test, :points, [], [{:point, 0, 0, nil}, {:point, 0}])

      assert Exception.message(error) =~ "Value {:point, 0} does not match type record(:point)"
    end

    test "fail when the module has no such record" do
      record = Ham.Utils.tag_records({:type, 1, :record, [{:atom, 1, :unknown}]}, :test)
      assert {:error, reasons} = Ham.TypeEngine.match_type({:unknown}, record)

      assert Exception.message(%Ham.TypeMatchError{reasons: reasons}) ==
               "Could not find record unknown in :test."
    end

    test "fail without the module that defines the record" do
      record = {:type, 1, :record, [{:atom, 1, :person}]}

      assert {:error, [{:unknown_type, _, _}]} =
               Ham.TypeEngine.match_type({:person, "a", 1}, record)
    end
  end

  test "nospec" do
    assert_pass(:nospec_fun, [], :ok)
  end

  test "map with underscore: _ => _" do
    assert_pass(:map_type_with_underscore, [], %{"method" => "GET", :foo => "bar"})
  end

  defp assert_pass(function_name, args \\ [], return_value) do
    assert :ok = TypeChecker.validate(TestModule, function_name, args, return_value)

    assert :ok = TypeChecker.validate(Impl, function_name, args, return_value, [Behaviour])
  end

  defp assert_fail(function_name, return_value), do: assert_fail(function_name, [], return_value)

  defp assert_fail(function_name, args, return_value) when is_list(args) do
    assert {:error, _error} =
             TypeChecker.validate(TestModule, function_name, args, return_value)

    assert {:error, _error} =
             TypeChecker.validate(TestModule, function_name, args, return_value, [Behaviour])
  end

  defp assert_fail(function_name, return_value, expected_message)
       when is_struct(expected_message, Regex) do
    assert_fail(function_name, [], return_value, expected_message)
  end

  defp assert_fail(function_name, args, return_value, expected_message) do
    assert {:error, error} =
             TypeChecker.validate(TestModule, function_name, args, return_value)

    message = Ham.TypeMatchError.message(error)
    assert Regex.match?(expected_message, message)
  end
end
