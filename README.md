# C149 selected formal claims

The proof library uses Lean 4.35.0-rc4 and the locked Mathlib revision
`1f414401f69059aa7eead47b53ee40bd38455eeb`. The module layout gives all six
configurations access to one deduplicated proof tree.

Build the library with `lake build C149Proofs`. To compare the leading
prescribed-spectrum theorem, run `lake comparator --config comparator.json`.
The qubit, envelope, allocation with rounding, optimizer and algebraic groups
use `comparator-qubit.json`, `comparator-envelope.json`,
`comparator-allocation.json`, `comparator-optimizer.json` and
`comparator-algebraic.json` respectively. Each Challenge imports Mathlib
only and spells out the relevant definitions. The corresponding Solution
provides the accepted proof under the same precise hypotheses.

The matched article and printed locators are recorded in [SCOPE.md](SCOPE.md).
This is a private validation snapshot.

The companion is the [v0.6 article](paper/c149_manuscript_v0_6_finaldraft.pdf).
The root metadata describes the prescribed-spectrum configuration. Each other
configuration has its own metadata file under `metadata/` for future registry
intake.

| Comparator configuration | Metadata |
| --- | --- |
| `comparator.json` | [Prescribed-spectrum](formalization.yaml) |
| `comparator-qubit.json` | [Qubit](metadata/qubit/formalization.yaml) |
| `comparator-envelope.json` | [Envelope](metadata/envelope/formalization.yaml) |
| `comparator-allocation.json` | [Allocation and rounding](metadata/allocation/formalization.yaml) |
| `comparator-optimizer.json` | [Optimizer](metadata/optimizer/formalization.yaml) |
| `comparator-algebraic.json` | [Algebraic values](metadata/algebraic/formalization.yaml) |

The proposed Apache-2.0 license covers the Lean code. The companion PDF is a
private review copy with separate release terms.

## License and maintainer

The Lean code and the included manuscript PDF are licensed under [Apache-2.0](LICENSE). Mark Gladden is the responsible maintainer.
