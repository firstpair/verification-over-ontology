# First Pair publishing contract

slug: verification-over-ontology
shelf: querygraph
default_edition: full

## Ownership

This repository owns the white paper, the typeset PDF, both proof examples and the supplied cover and headboard. First Pair manages the shelf and reader routes.

## Build

Run from the clean, pushed source checkout alongside firstpair. Update the supplied PDF with any manuscript revisions.

```sh
../firstpair/publishing/scripts/build-library-book.sh --repo-root "$PWD"
../firstpair/publishing/scripts/verify-library-book.sh --repo-root "$PWD"
```

## Publish

From the source directory run the following with --dry-run --no-build --no-smoke --no-deploy --no-icloud first. Commit and push the resulting catalog and manifests in firstpair after publication.

```sh
npm --prefix ../firstpair run library:publish -- "$PWD" --full --title "Verification over Ontology" --kicker "White Paper" --tags "AI agents,formal verification,Lean,AnTT" --accent "#09665f" --description "Two purchasing agents check the same balance and together exceed their budget. Follow the spending rule through Lean and AnTT and see why a proof needs a transaction to keep the cap intact."
```
