defmodule HamTest do
  use ExUnit.Case, async: true
  alias Ham.Test.{CustomAccess, LooseImplementation, SmallBehaviour, TestModule}
  doctest Ham
  require Ham

  describe "apply/2" do
    test "with behaviours" do
      message = """
      Returned value :wrong does not match type {:ok, Access.value()} | :error.
        Value :wrong does not match type {:ok, Access.value()} | :error.\
      """

      assert_raise(Ham.TypeMatchError, message, fn ->
        Ham.apply(CustomAccess.fetch([], "key"), behaviours: [Access])
      end)

      assert Ham.apply(CustomAccess.pop([], "key"), behaviours: [Access]) == :wrong
    end

    test "strict" do
      message = """
      Call does not match callback Access.fetch/2.
        Returned value :wrong does not match type {:ok, Access.value()} | :error.
          Value :wrong does not match type {:ok, Access.value()} | :error.\
      """

      assert Ham.apply(CustomAccess.fetch([], "key")) == :wrong

      assert_raise(Ham.TypeMatchError, message, fn ->
        Ham.apply(CustomAccess.fetch([], "key"), strict: true)
      end)

      assert_raise(Ham.TypeMatchError, message, fn ->
        Ham.apply(CustomAccess, :fetch, [[], "key"], strict: true)
      end)

      # Its own typespec allows it, but not the callback
      assert_raise(Ham.TypeMatchError, ~r"does not match callback Access.pop/2", fn ->
        Ham.apply(CustomAccess.pop([], "key"), strict: true)
      end)
    end

    test "invalid call" do
      message = """
      1st argument value "a" does not match 1st parameter's type byte().
        Value "a" does not match type 0..255.\
      """

      assert_raise(Ham.TypeMatchError, message, fn ->
        Ham.apply(URI.char_reserved?("a"))
      end)

      assert_raise(Ham.TypeMatchError, message, fn ->
        Ham.apply(URI, :char_reserved?, ["a"])
      end)
    end

    test "pipes" do
      assert Ham.apply("a%20b" |> URI.decode()) == "a b"
      assert "a%20b" |> URI.decode() |> Ham.apply() == "a b"
      assert " a%20b" |> String.trim() |> URI.decode() |> Ham.apply() == "a b"

      assert_raise(Ham.TypeMatchError, fn -> "a" |> URI.char_reserved?() |> Ham.apply() end)

      assert_raise(Ham.TypeMatchError, ~r"does not match callback Access.fetch/2", fn ->
        [] |> CustomAccess.fetch("key") |> Ham.apply(strict: true)
      end)
    end

    test "only the last call of a pipe is validated" do
      assert 2 |> TestModule.nospec_notify() |> TestModule.notify() |> Ham.apply(strict: true) ==
               2
    end

    test "imported functions" do
      import URI, only: [char_reserved?: 1]

      assert Ham.apply(char_reserved?(?/)) == true
      assert ?/ |> char_reserved?() |> Ham.apply() == true
      assert Ham.apply(1 + 1) == 2

      assert_raise(Ham.TypeMatchError, fn -> Ham.apply(char_reserved?("a")) end)
    end

    test "imported functions are marked as used" do
      code = """
      defmodule Ham.Test.UnusedImport do
        require Ham
        import URI, only: [char_reserved?: 1]
        def reserved?, do: Ham.apply(char_reserved?(?/))
      end
      """

      assert ExUnit.CaptureIO.capture_io(:stderr, fn -> Code.eval_string(code) end) == ""
    end

    test "function of the current module" do
      assert Ham.apply(__MODULE__.public(1)) == 1
    end

    test "unsupported calls" do
      assert invalid_call("foo(1)") ==
               "invalid call foo(1): foo/1 is not imported. " <>
                 "If it is a public function of this module, call it as __MODULE__.foo"

      assert invalid_call("1 |> foo()") == invalid_call("foo(1)")
      assert invalid_call("to_string(1)") =~ "Kernel.to_string/1 is a macro"

      for code <- ["x", "x.(1)", "1", "URI", "%{}", "{1, 2, 3}", "fn -> 1 end"] do
        assert invalid_call(code) =~ "expected a function call such as Mod.fun(arg)"
      end
    end
  end

  def public(value), do: value

  defp invalid_call(code) do
    error =
      assert_raise(ArgumentError, fn ->
        Code.eval_string("require Ham; x = & &1; Ham.apply(#{code})")
      end)

    Exception.message(error)
  end

  describe "apply/4" do
    test "does not call the function if the arguments are invalid" do
      assert Ham.apply(TestModule, :notify, [1]) == 1
      assert_received 1

      assert_raise(Ham.TypeMatchError, ~r/^1st argument value "a" does not match/, fn ->
        Ham.apply(TestModule, :notify, ["a"])
      end)

      refute_received "a"
    end

    test "reports invalid arguments that the function does not accept" do
      assert_raise(Ham.TypeMatchError, fn -> Ham.apply(URI, :decode, [1]) end)
    end

    test "strict does not call a function without a typespec" do
      assert Ham.apply(TestModule, :nospec_notify, [1]) == 1
      assert_received 1

      assert_raise(Ham.TypeMatchError, ~r/has no typespec/, fn ->
        Ham.apply(TestModule, :nospec_notify, [2], strict: true)
      end)

      refute_received 2
    end

    test "the return value must match the same typespec as the arguments" do
      assert Ham.apply(TestModule, :foo_overloaded, [:a]) == :a
      assert Ham.apply(TestModule, :foo_overloaded, [1]) == 1

      assert_raise(Ham.TypeMatchError, fn ->
        Ham.apply(TestModule, :foo_overloaded, [:wrong])
      end)
    end

    test "a function that does not exist" do
      assert_raise(UndefinedFunctionError, fn -> Ham.apply(TestModule, :unknown, []) end)
    end
  end

  describe "validate_args/4" do
    test "valid" do
      assert :ok = Ham.validate_args(TestModule, :sum, [1, 2])
      assert :ok = Ham.validate_args(TestModule, :foo_atom, [])
      assert :ok = Ham.validate_args(TestModule, :foo_overloaded, [:a])
      assert :ok = Ham.validate_args!(TestModule, :sum, [1, 2])
    end

    test "invalid" do
      assert {:error, error} = Ham.validate_args(TestModule, :sum, [1, "a"])
      assert ["2nd argument value \"a\"" <> _, _] = Ham.TypeMatchError.translate(error)

      assert {:error, _} = Ham.validate_args(TestModule, :foo_overloaded, ["a"])

      assert_raise(Ham.TypeMatchError, fn ->
        Ham.validate_args!(TestModule, :sum, [1, "a"])
      end)
    end

    test "options" do
      args = [LooseImplementation, :other_foo, ["a"]]

      assert :ok = apply(Ham, :validate_args, args)
      assert :ok = apply(Ham, :validate_args, args ++ [[behaviours: [SmallBehaviour]]])
      assert {:error, _} = apply(Ham, :validate_args, args ++ [[strict: true]])
      assert {:error, _} = Ham.validate_args(TestModule, :nospec_fun, [], strict: true)
    end
  end

  describe "validate_return/5" do
    test "valid" do
      assert :ok = Ham.validate_return(TestModule, :sum, 2, 3)
      assert :ok = Ham.validate_return(TestModule, :foo_overloaded, 1, 1)
      assert :ok = Ham.validate_return(TestModule, :foo_overloaded, 1, :a)
      assert :ok = Ham.validate_return!(TestModule, :sum, 2, 3)
    end

    test "invalid" do
      assert {:error, error} = Ham.validate_return(TestModule, :sum, 2, :a)
      assert ["Returned value :a" <> _, _] = Ham.TypeMatchError.translate(error)

      assert {:error, _} = Ham.validate_return(TestModule, :foo_overloaded, 1, "a")
      assert_raise(Ham.TypeMatchError, fn -> Ham.validate_return!(TestModule, :sum, 2, :a) end)
    end

    test "options" do
      args = [LooseImplementation, :other_foo, 1, "a"]

      assert :ok = apply(Ham, :validate_return, args)
      assert :ok = apply(Ham, :validate_return, args ++ [[behaviours: [SmallBehaviour]]])
      assert {:error, _} = apply(Ham, :validate_return, args ++ [[strict: true]])
      assert {:error, _} = Ham.validate_return(TestModule, :sum, 3, 1, strict: true)
    end
  end
end
