# Reproducing the purchasing example

These files accompany [Verification over Ontology](../verification-over-ontology.md). Run the commands below from this directory. Each language defines a serial budget update, proves its behavior on either side of the limit and proves the bound for every finite list of requests.

| File | Role |
| --- | --- |
| [Budget.lean](Budget.lean) | Lean definitions, proofs, evaluations and axiom reports |
| [src/Lib.antt](src/Lib.antt) | AnTT definitions, proofs and evaluations |
| [antt-project.json](antt-project.json) | Relative paths to the Rattle libraries and the native natural number extension |

## Lean

Use Lean 4.37.1 with Elan. The file needs no additional packages.

```sh
lean +leanprover/lean4:v4.37.1 Budget.lean
```

The file prints the dependencies of three theorems. The checked version reported no axioms for `Budget.fits`, `Budget.exceeds` or `Budget.run_safe`.

## AnTT

Use [Anthropic’s Rattle revision 3237c149](https://github.com/anthropics/rattle/tree/3237c1496bb7566637d2bacf51c67d8c984d4e56) beside the white paper directory. The project expects `../../rattle/antt/lib` relative to this README. If the checkout is elsewhere, adjust both mounts in `antt-project.json`. Preserve symlinks. The full Rattle compiler is unnecessary.

If you have the matching checker on your path, run the following command.

```sh
antt check --no-cache src
```

To build the checker separately with Cargo and the Rust version used for this example, use the following commands. They place the build in a temporary directory. The pinned dependencies may require a download on the first build.

```sh
build_dir="$(mktemp -d)"
cargo +1.99.1 build --locked --manifest-path ../../rattle/antt/Cargo.toml \
  --target-dir "$build_dir" -p antt --config profile.dev.incremental=false
"$build_dir/debug/antt" check --no-cache src
```

The check accepted all 11 declarations with no holes or rejections. It used AnTT’s default kernel and the `nat` native extension on macOS arm64. This was a research check. See [Anthropic’s caveats](https://github.com/anthropics/rattle#security-considerations) before relying on the tool.

## How to read the results

- `fits` adds exactly the amount when the new total fits. `exceeds` keeps the original total when the new total would exceed the cap.
- `step_safe` preserves the bound in one step. `run_safe` preserves it for all finite lists, given a valid starting total.
- The five computations cover both orderings, an exact fit, a refusal followed by a successful request, and two stale decisions. The last expression adds two commitments evaluated independently from zero. It exhibits an overrun outside the serial model.
- The files formalize corresponding rules independently. There is no translation proof between them. They make no claim about a deployed purchasing system, authentication, concurrent database updates or delivery to a vendor.
