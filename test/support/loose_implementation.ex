defmodule Ham.Test.LooseImplementation do
  @moduledoc false

  # Its typespecs allow more than the callbacks, or less
  @behaviour Ham.Test.SmallBehaviour
  @behaviour Ham.Test.AdditionalBehaviour

  @impl Ham.Test.SmallBehaviour
  @spec foo() :: integer()
  def foo, do: 1

  @impl Ham.Test.SmallBehaviour
  def other_foo, do: 1

  @impl Ham.Test.SmallBehaviour
  @spec other_foo(any()) :: any()
  def other_foo(value), do: value

  @impl Ham.Test.AdditionalBehaviour
  def additional_foo, do: 1
end
