-module(test).

-export([new/2, computed_range/0, char_range/0, computed_literal/0, char_literal/0,
         computed_size/0, nonempty_string/0, person/0, point/1, tree/0, user/0, points/0]).
-export_type([req/0, person_record/0, tree/0]).

-record(person, {name :: binary(), height :: integer() | '_'}).
-type person_record() :: #person{name :: binary(), height :: integer()}.

%% Default values, and a field without a type
-record(point, {x = 0 :: integer(), y = 0 :: integer(), label}).
%% A record that contains itself
-record(tree, {value :: integer(), left = nil :: #tree{} | nil, right = nil :: #tree{} | nil}).
-type tree() :: #tree{}.
%% A user type and other records in the fields
-type id() :: pos_integer().
-record(user, {id :: id(), friends = [] :: [#person{}], home :: #point{x :: 0}}).

-spec person() -> #person{}.
person() -> #person{name = <<"name">>, height = '_'}.

-spec point(#point{}) -> #point{}.
point(Point) -> Point.

-spec tree() -> tree().
tree() -> #tree{value = 1, left = #tree{value = 2}}.

-spec user() -> #user{}.
user() -> #user{id = 1, home = #point{}}.

-spec points() -> [#point{}].
points() -> [#point{}].

-spec new(binary(), integer()) -> person_record().
new(Name, Height) ->
    #person{name = Name, height = Height}.

%% Elixir evaluates these constants in types, while Erlang keeps the expressions.
-spec computed_range() -> -(1 bsl 3)..(1 bsl 3) - 1.
computed_range() -> 0.

-spec char_range() -> $a..$z.
char_range() -> $a.

-spec computed_literal() -> 1 bsl 3.
computed_literal() -> 8.

-spec char_literal() -> $+ | $/.
char_literal() -> $+.

-spec computed_size() -> <<_:(8 * 2), _:_*(4 + 4)>>.
computed_size() -> <<"ab">>.

-spec nonempty_string() -> nonempty_string().
nonempty_string() -> "a".

%-type person() :: #person{height :: height()}.
-type req() :: #{
  binary() => binary(),
  _ => _
}.

