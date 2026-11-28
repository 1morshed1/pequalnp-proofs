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
