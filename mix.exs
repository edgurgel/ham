defmodule Ham.MixProject do
  use Mix.Project

  @source_url "https://github.com/edgurgel/ham"
  @version "0.4.0"

  def project do
    [
      app: :ham,
      version: @version,
      elixir: "~> 1.18",
      elixirc_paths: elixirc_paths(Mix.env()),
      test_elixirc_options: [debug_info: true, tracers: [Ham.Tracer]],
      start_permanent: Mix.env() == :prod,
      deps: deps(),
      aliases: aliases(),
      # Kept in `_build` so that CI caches it
      dialyzer: [plt_core_path: "_build/plts"],

      # Docs
      name: "Ham",
      docs: docs(),
      package: package()
    ]
  end

  def application do
    []
  end

  defp aliases do
    [
      ci: ["format --check-formatted", "compile --warnings-as-errors", "test"]
    ]
  end

  defp deps do
    [
      {:credo, "~> 1.6", only: [:dev, :test], runtime: false},
      {:dialyxir, "~> 1.0", only: [:dev], runtime: false},
      {:ex_doc, "~> 0.21", only: :dev, runtime: false},
      # Proves the laws in test/laws. Needs Lean, see "Development" in the README.
      {:lynx, "~> 0.4", only: :test}
    ]
  end

  defp package do
    [
      description: "Runtime Type checking",
      licenses: ["Apache-2.0"],
      maintainers: [
        "Eduardo Gurgel"
      ],
      files: ["lib", "mix.exs", "LICENSE", "README.md", "CHANGELOG.md"],
      links: %{
        "GitHub" => @source_url,
        "Hammox" => "https://github.com/msz/hammox"
      }
    ]
  end

  defp docs do
    [
      extras: [
        LICENSE: [title: "License"],
        "README.md": [title: "Overview"],
        "CHANGELOG.md": [title: "Changelog"]
      ],
      main: "readme",
      # Internals that the proofs in the README name
      skip_code_autolink_to: [
        "Ham.Cache",
        "Ham.TypeChecker",
        "Ham.TypeEngine",
        "Ham.Utils",
        "Ham.Utils.replace_user_types/2",
        "Code.Typespec",
        "Enumerable.Range",
        "Stream.Reducers"
      ],
      source_url: @source_url,
      source_ref: "v#{@version}",
      formatters: ["html"]
    ]
  end

  defp elixirc_paths(:test), do: ["lib", "test/support"]

  defp elixirc_paths(_), do: ["lib"]
end
