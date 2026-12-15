# The chromatic number of ℝ⁴ with the 24-cell norm is 16

Date: 2026-12-15 (KST). Status: **computer-assisted proof with independently checked certificates; not peer reviewed.**
An AI Assistant was used for the computations and for writing this note.

## 1. Statement

Let B ⊂ ℝ⁴ be the regular 24-cell, i.e. the Voronoi cell of the root lattice D₄, and let ‖·‖ be the norm with unit ball B.
In coordinates (after scaling) we use

    ‖x‖ = (sum of the two largest |x_i|) / 4,      B = { x : |x_i| + |x_j| ≤ 4 for all i < j },

so that B is the Voronoi cell of the lattice 4·D₄ and has the 24 vertices (±4,0,0,0), (±2,±2,±2,±2).
The unit-distance graph G(ℝ⁴, ‖·‖) joins x and y when ‖x − y‖ = 1.

> **Theorem.** χ(ℝ⁴, ‖·‖) = 16. The measurable chromatic number is 16 as well.
>
> **Corollary (density).** Every measurable set A ⊂ ℝ⁴ with no two points at ‖·‖-distance 1 has upper density at most
> 848/12721 = 1/(15 + 1/848) < 1/15.

What was known: 15 ≤ χ ≤ 16. Bachoc, Bellitto, Moustrou and Pêcher (BBMP, 2019) proved that 2ⁿ colours suffice for
every parallelohedron norm (their Proposition 3) and that sets avoiding distance 1 for the Voronoi cell of Dₙ have density at most
1/((3/4)·2ⁿ + n − 1) (their Theorem 5), which is 1/15 for n = 4. The conjecture of Bachoc and Robins says the true maximal
density is 1/16.

What this note does **not** prove: the density 1/16. The density bound above improves 1/15 only by a factor 1.00008.
The point is that *strict* inequality "< 1/15" is exactly what the chromatic number needs.

## 2. The discrete model (from BBMP)

    V′ = { x ∈ ℤ⁴ : all coordinates have the same parity }.

- **gens**: the 24 vectors of V′ of norm 1/2, namely (±2,0,0,0) and its permutations, and (±1,±1,±1,±1).
- **unit**: the 144 vectors of V′ of norm 1.
- The *generator graph* on V′ joins x, y when x − y ∈ gens; d(·,·) is its graph distance, N[S] = S ∪ (S + gens) the closed
  neighbourhood of a set S, and a *tetrahedron* is a 4-clique of the generator graph.

Finite facts (checked by `model.py`):

- **(L1)** The nonzero vectors of V′ of norm < 1 are exactly the generators. For generators g, h the sum g + h is 0, a generator,
  or a unit vector. Every unit vector is a sum of two generators.
- **(L2)** Cliques of the generator graph have at most 4 points. Through a given point there are 24 edges, 96 triangles and
  96 tetrahedra. A clique C with 1, 2, 3, 4 points has |N[C]| = 25, 40, 51, 60.
- Balls of the generator graph have |B(x, r)| = (2r² + 2r + 1)²; in particular |B(x,5)| = 3721 and |B(x,7)| = 12769.

Call I ⊂ V′ *avoiding* if no two points of I are at norm-distance 1 (difference in unit).

**Lemma 1 (BBMP).** Let I be avoiding. Then "x − y ∈ gens ∪ {0}" is an equivalence relation on I; its classes are cliques
of the generator graph, and the closed neighbourhoods of distinct classes are disjoint.

*Proof.* If x − y and y − z are generators then x − z is 0, a generator, or a unit vector by (L1); the last is excluded. So the
relation is transitive and classes are cliques. If c + g = c′ + g′ with c, c′ ∈ I and g, g′ ∈ gens ∪ {0}, then
c − c′ = g′ − g is 0, a generator or a unit vector, hence 0 or a generator, so c and c′ are in the same class. ∎

By (L2) a class C satisfies |N[C]| ≥ 15|C|, with equality only for tetrahedra, and |N[C]| ≥ 17|C| otherwise. This gives the
density 1/15 of BBMP; equality would need the closed neighbourhoods of tetrahedra to tile V′.

## 3. The local obstruction

> **(L3)** Let C₀ be a tetrahedron. There is no family 𝓕 of tetrahedra such that C₀ ∈ 𝓕, the sets N[T] (T ∈ 𝓕) are pairwise
> disjoint, and every point x with d(x, C₀) ≤ 3 lies in N[T] for some T ∈ 𝓕.

For radius 2 instead of 3 such families exist (28 further tetrahedra), so the obstruction is not visible in the first two shells.

(L3) is a finite statement. Since translations preserve everything, it is enough to take for C₀ the 96 tetrahedra through 0.
For each of them `qsat.py` writes the following CNF formula Q(C₀, 3):

- P = points x with 3 ≤ d(x, C₀) ≤ 5; one variable y_x for each x ∈ P and one variable t_T for each tetrahedron T ⊂ P;
- (i) ¬y_x ∨ ¬y_z whenever x − z ∈ unit;
- (ii) t_T → y_x for x ∈ T, and y_x → ⋁_{T ∋ x} t_T;
- (iii) for every x with 2 ≤ d(x, C₀) ≤ 3: ⋁ { y_v : v ∈ N[{x}] ∩ P }.

If a family 𝓕 as in (L3) existed, put y_x = 1 exactly for the points of those T ∈ 𝓕 ∖ {C₀} that have a point within distance 4
of C₀ (all their points are then within distance 5, and at distance ≥ 3 from C₀ because N[T] ∩ N[C₀] = ∅), and t_T = 1 for these T.
Then (i) holds because distinct T have disjoint closed neighbourhoods, (ii) is clear, and (iii) holds because a point x at distance
2 or 3 from C₀ is not in N[C₀], so it is in N[T] for some other T ∈ 𝓕, and that T has a point within distance 1 of x.
Hence: **Q(C₀, 3) unsatisfiable ⟹ (L3) for C₀.**

All 96 formulas (78,478 variables and 516,404 clauses each) are unsatisfiable. See Section 5 for how this was checked.

## 4. From the obstruction to the theorem

**Proposition 2.** Let I ⊂ V′ ∩ [−L, L]⁴ be avoiding. Then (15 + 1/848)·|I| ≤ |V′ ∩ [−L−6, L+6]⁴|.

*Proof.* Let Q = V′ ∩ [−L−6, L+6]⁴. Split I into classes as in Lemma 1: τ tetrahedra, and s smaller classes containing
a_s ≥ s points in total; |I| = 4τ + a_s. All N[C] lie in Q and are disjoint. Let u be the number of points of Q in no N[C]. By (L2),

    |Q| ≥ 60τ + 17a_s + u = 15|I| + 2a_s + u ≥ 15|I| + a_s + (s + u).            (1)

Let C₀ be a tetrahedral class. The family of all tetrahedral classes contains C₀ and has disjoint closed neighbourhoods, so by (L3)
some point x with d(x, C₀) ≤ 3 lies in no N[T], T a tetrahedral class. This x is in Q, and it is either in no N[C] at all, or in
N[C] for a smaller class C. Charge C₀ to x in the first case and to C in the second.
An uncovered point x is charged by at most ⌊|B(x,5)|/60⌋ = 62 tetrahedra, since each of them has N[C₀] ⊂ B(x, 5) and these sets
are disjoint. A smaller class C, with a fixed point c ∈ C, is charged by at most ⌊|B(c,7)|/60⌋ = 212 tetrahedra, since each of them
has N[C₀] ⊂ B(c, 7). Hence τ ≤ 212 (s + u), and (1) gives

    |Q| − 15|I| ≥ a_s + τ/212 ≥ (a_s + 4τ)/848 = |I|/848. ∎

**Proof of the Theorem.** Upper bound: BBMP, Proposition 3 (colour x by the class in (2·D₄)/(4·D₄) of the centre of the half-size
cell containing x, cells taken half-open). The colouring is measurable. `colour16.py` re-checks on V′ that it is proper.

Lower bound: a proper colouring of ℝ⁴ with k colours restricts to V′. In the box V′ ∩ [−L, L]⁴ some colour class I has at least a
1/k fraction of the points and is avoiding, so by Proposition 2

    k ≥ (15 + 1/848) · |V′ ∩ [−L, L]⁴| / |V′ ∩ [−L−6, L+6]⁴|  →  15 + 1/848   (L → ∞).

Hence k ≥ 16. No measurability is used. ∎

**Proof of the Corollary.** For a measurable avoiding set A, intersecting A with a random translate of V′ gives avoiding subsets of
V′ whose average density is the density of A (BBMP, Lemma 2: the density is at most the independence ratio of any discrete induced subgraph), and Proposition 2 bounds each of them. ∎

## 5. How (L3) was checked

1. `qsat.py k 3 cadical153 out.cnf` builds Q(C₀,3) for the k-th tetrahedron through 0 from the definitions in `model.py`
   (nothing else is imported) and solves it with CaDiCaL: UNSAT for all 96.
2. `mkproof.py` solves the same CNF file with a second solver (Glucose 4) and stores its DRUP proof.
3. `rupcheck.c` is a small forward RUP checker written for this note (no solver code). It re-derives every proof clause by unit
   propagation from the CNF file and the earlier proof clauses and stops when the empty clause is reached. All 96 proofs pass
   (`verify_all.log`); between 244 and 781 proof clauses are needed per instance, and each check takes a fraction of a second.
4. Controls: for radius 2 the same program finds a solution, which is then checked directly (no unit pair, everything covered);
   deleting the covering clauses of the third shell makes the formula satisfiable and `rupcheck` then rejects the proofs;
   a truncated proof is rejected.
5. An earlier, separately written model in a different framework (CP-SAT, variables per point and per tetrahedron) gave the same
   answers for one C₀ (feasible for radius 2 with 28 tetrahedra, infeasible for radius 3).

`mus_targets.py` shows the obstruction is not tiny: for the first C₀ a minimal uncoverable set of points found by deletion has
91 points (64 at distance 2 and 27 at distance 3).

## 6. Caveats

- Not refereed. The upper bound and Lemma 1 are from BBMP; the new ingredients are (L3) and the remark that strictness settles
  the chromatic number.
- (L3) rests on a computation. The solvers are external; the proof checker and the instance generator were written by the same
  author as this note.
- Literature search (December 2026): BBMP (2019) and Hubert–Metzlaff–Moustrou–Riener (2023, "at least 15") were the latest
  statements found for this norm. Something newer may have been missed.
- The same argument cannot give Dₙ for n ≥ 5: there the clique bound (3/4)·2ⁿ + n − 1 is well below 2ⁿ − 1.

## 7. Formalization in Lean 4

The directory `lean/` contains a Lean 4 (Mathlib) development proving

    theorem R4_chromaticNumber : R4.chromaticNumber = 16

where `R4 : SimpleGraph (Fin 4 → ℝ)` joins `x` and `y` when `norm24 (x - y) = 1` and `norm24 x` is the largest
`|x_i| + |x_j|` (i < j) divided by 4. Both bounds are formalized: `R4_not_colorable_15` and `R4_colorable_16`.
The measurable chromatic number and the density corollary in ℝ⁴ are not formalized; the density bound on the lattice is
(`Avoid.density`).

Differences from the proof above:

- The counting of Proposition 2 is replaced by a discharging argument with local rules: every lattice point has budget
  M = 720000, every point of an avoiding set receives at least 15M + 1, nobody pays more than M. This gives the density
  1/(15 + 1/720000) (weaker than 1/(15 + 1/848), but strict, which is all the chromatic number needs).
- (L3) is stated with the norm instead of graph distances, and proved by a checker defined in Lean, whose soundness is a
  theorem, run on 96 certificates (one per tetrahedron through 0). The certificates were produced from solver proofs by
  an untrusted converter and are re-checked inside Lean.
- Trust: the run of the checker uses `native_decide`, i.e. compiled evaluation; `#print axioms` shows the three
  standard axioms plus that one. All other finite checks go through the kernel.

## 8. References

- C. Bachoc, T. Bellitto, P. Moustrou, A. Pêcher, On the density of sets avoiding parallelohedron distance 1,
  Discrete Comput. Geom. 62 (2019) 497–524. https://arxiv.org/abs/1708.00291
- E. Hubert, T. Metzlaff, P. Moustrou, C. Riener, Optimization of trigonometric polynomials with crystallographic symmetry and
  spectral bounds for set avoiding graphs. https://arxiv.org/abs/2303.09487
