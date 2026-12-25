# NjimaLean (Lean 4)

## Prerequisites
- Install VS Code and the extension `leanprover.lean4`.
- Install `elan` (Lean toolchain manager).

### Install `elan` on Windows (winget)
```powershell
winget search elan
# Use the Id shown by `winget search` (example):
winget install --id LeanProver.Elan -e
```

## Build and run this project
The workspace pins Lean and mathlib to `v4.37.1`. Elan selects the project
toolchain from `lean-toolchain`.
The root `lakefile.lean` is the authoritative configuration.
Its local libraries retain the pre-4.33 elaboration behavior with
`backward.isDefEq.respectTransparency.types = false`, as described in the
[Lean migration notes](https://lean-lang.org/doc/reference/latest/releases/v4.33.0/#breaking-changes).
Kernel checking remains enabled. This avoids unnecessary proof rewrites.

Initialize the central dependency from this directory before opening or building
any consumer project:

```sh
lake update
lake exe cache get
lake env lean --version
lake build
```

There is one physical mathlib checkout, `.lake/packages/mathlib`. Its revision is
pinned by the root configuration and resolved in `lake-manifest.json`. The
configured consumer projects use relative path dependencies to this checkout
and the same Lean toolchain.

After initialization, refresh and check each consumer from its own directory:

```sh
lake update
lake exe cache get
lake env lean --version
lake build
```

Only the root updates mathlib. Stop consumer builds before changing its revision,
then synchronize the retained `lean-toolchain` files and refresh consumer
manifests with Lake. Consumer updates must leave the canonical Git commit equal
to the root manifest's `mathlib.rev`.

The default root target is `RSATMain` and requires `research_public`.
From a checkout without `research_public`, use `lake build DisjointPaths`.
Build `DisjointPaths`, `KignmanSubadditiveErgodic`, `oriented_animal`, and
`GeneralizedLatala` explicitly when checking those developments. The retained
`PerceptronFixed2`, `PerceptronGibbs`, `percolation`, `FPP`, and `TAPAnnealed`
targets require their corresponding source directories.
The Perceptron commands check its independent Lake
environment, keeping its `SpinGlass.*` modules distinct from GeneralizedLatala's.
Standalone sources require separate `lake env lean <file>` checks. See
`Lean-migration-report.md` for actual migration validation and remaining failures.

For direct checks of legacy root proofs, pass the package's compatibility option
explicitly: `lake env lean '-Dbackward.isDefEq.respectTransparency.types=false' <file>`.
`lake env` supplies search paths; it does not automatically pass package compiler
options to an arbitrary Lean invocation.

## Optional SYK and Blueprint builds

With a local `SYK_CLT` checkout, use `../.lake/packages/mathlib` in its
`lakefile.toml` and `../../.lake/packages/mathlib` in its Blueprint configuration.
Use the root `lean-toolchain` in both directories and match the root's Verso
Blueprint revision in `SYK_CLT/Blueprint/lakefile.toml`. From the root, run
`lake -Ksyk update`, then `lake -Ksyk build SYK` to build the library and
Blueprint. The same flag enables `Model`, `CLT`, `SuperConcentration`,
`Annealed_FE`, and `Universality`. Run `lake update` for the standard manifest
after removing the local checkout.
