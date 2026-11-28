# One NOT saves nothing: generic gate-elimination prover (work in progress)

Generalises the method of `lean/PEqualNP/Outside/L_meta_14082.lean` to any 8-vertex graph.

Proof shape, for a circuit with AND/OR/NOT (fan-in two) and at least one NOT computing the edge function f:
1. `trans_binary`: pushing NOTs out gives a circuit over the four zero-preserving binary
   operations (and, or, a&!b, !a&b) of `countBinary` gates, at most `length - 1`.
2. `remove_var`: zeroing a relevant vertex p (with the restriction still nonzero) costs a gate.
3. `core_lower`: after zeroing the removal list R, the core edge function has no circuit of
   `c4 - 1` gates over the four operations, by a kernel-checked exhaustive search on truth tables.
So such a circuit has at least |R| + c4 + 1 gates; a monotone witness of that many gates finishes.

Files
* `mc.c`: exact minimum circuit size (`mc c nops maxsize NP ID edges...`, nops 2 = monotone, 4 = zero-preserving).
* `mh.c`: heuristic monotone witness search (AND gates kept below f), fixed size.
* `drive.py`: tries every removal set R and reports |R| + C4(core).
* `gen.py`: writes the Lean file from a JSON spec (see its docstring).
* `template_14082.lean`: the accepted proof the generator copies from.

## Status (measured in this container)
* Pipeline checked: `gen.py` regenerates L-meta-14082 and it compiles (about 20 s).
* Determinism pruning (`TRN_det`, vectorised as `agreeN`/`detB`) cuts the 5-cycle depth-6 core search
  from about 3e10 to 2.4e5 nodes; the kernel checks it in about 13 min with an 8.7 GB peak, so
  bounds up to |R| + 7 + 1 = 11 gates are provable today.
* Depth-8 cores (needed for a bound of 12) are about 2.5e7 nodes: out of reach without a further speed-up.
* `wit.py` (forward search with the same pruning, then a check on all 256 inputs) shows the dense graphs
  of L-meta-35780, 33224, 33132 and 35260 have no monotone circuit of 11 gates, so they need a
  bound of 12 or more: not yet provable with this method. Sparser graphs (optimum at most 11) are.

Spec example: `example_14082.json`; run `python3 gen.py spec.json out.lean`.

## Limits found against the checker (2026-11-28)

The authoritative checker allows 20 minutes on 2 cores with about 6.5 GB of memory.
The depth-6 core search (5-cycle, about 2.4e5 nodes after determinism pruning)
already took about 764 s and peaked near 8.7 GB, so it is over the memory budget.
Depth-8 cores (needed for 12-gate bounds, about 2.5e7 nodes) are roughly 100x beyond
the limit. Reaching 12 gates needs a different argument (for example a removal lemma
that charges 2 gates for a high-fan-out variable), not a faster kernel search.
