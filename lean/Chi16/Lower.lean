import Chi16.Discharge

/-!
# The lattice graph is not 15-colourable

`G` is the graph on integer points in which `x` and `y` are adjacent when `y - x` is a vector of `V'` of norm 1
(a subgraph of the unit-distance graph of the 24-cell norm).
-/

namespace Chi16

open Classical

variable {I : Pt → Prop}

/-- An avoiding set has density at most `M / V = 1 / (15 + 1/720000)`: in the box `[0, n)^4` it has at most
`M / V` times the number of points of the box `[-8, n + 8)^4`. -/
theorem Avoid.density (hI : Avoid I) [DecidablePred I] (n : ℤ) :
    V * ((boxF 0 n).filter (fun x => I x)).card ≤ M * (boxF (-8) (n + 8)).card := by
  have h1 : V * ((boxF 0 n).filter (fun x => I x)).card ≤ ∑ x ∈ boxF 0 n, ∑ d ∈ Bx, pay I (x + d) x := by
    rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
    apply Finset.sum_le_sum
    intro x _
    split
    · rename_i hx
      exact hI.recv_ge hx
    · exact Nat.zero_le _
  have h3 : ∀ d ∈ Bx, ∑ x ∈ boxF 0 n, pay I (x + d) x ≤ ∑ q ∈ boxF (-8) (n + 8), pay I q (q - d) := by
    intro d hd
    have himg : ∑ x ∈ boxF 0 n, pay I (x + d) x = ∑ q ∈ (boxF 0 n).image (· + d), pay I q (q - d) := by
      rw [Finset.sum_image (fun a _ b _ h => add_right_cancel h)]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [add_sub_cancel_right]
    rw [himg]
    apply Finset.sum_le_sum_of_subset
    intro q hq
    rw [Finset.mem_image] at hq
    obtain ⟨x, hx, rfl⟩ := hq
    rw [mem_boxF] at hx ⊢
    rw [mem_Bx] at hd
    simp only [Pt.add_a, Pt.add_b, Pt.add_c, Pt.add_d]
    omega
  calc V * ((boxF 0 n).filter (fun x => I x)).card
      ≤ ∑ x ∈ boxF 0 n, ∑ d ∈ Bx, pay I (x + d) x := h1
    _ = ∑ d ∈ Bx, ∑ x ∈ boxF 0 n, pay I (x + d) x := Finset.sum_comm
    _ ≤ ∑ d ∈ Bx, ∑ q ∈ boxF (-8) (n + 8), pay I q (q - d) := Finset.sum_le_sum h3
    _ = ∑ q ∈ boxF (-8) (n + 8), ∑ d ∈ Bx, pay I q (q - d) := Finset.sum_comm
    _ ≤ ∑ q ∈ boxF (-8) (n + 8), M := Finset.sum_le_sum (fun q _ => hI.pay_le q)
    _ = M * (boxF (-8) (n + 8)).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- the lattice graph: `x ~ y` iff `y - x` is a vector of `V'` of norm 1 -/
def G : SimpleGraph Pt where
  Adj x y := UnitV (y - x)
  symm := ⟨fun x y h => by
    have := unitV_neg h
    rwa [neg_sub] at this⟩
  loopless := ⟨fun x h => by
    rw [sub_self] at h
    exact not_unitV_zero h⟩

/-- a proper colouring with 15 colours would force this inequality for every box size `N` -/
theorem coloring_bound (c : G.Coloring (Fin 15)) (N : ℕ) : V * N ^ 4 ≤ 15 * (M * (N + 16) ^ 4) := by
  have hav : ∀ i : Fin 15, Avoid (fun x => c x = i) := by
    intro i x y hx hy hu
    exact c.valid (show G.Adj x y from hu) (hx.trans hy.symm)
  have hsum : ∑ i : Fin 15, ((boxF 0 (N : ℤ)).filter (fun x => c x = i)).card = (boxF 0 (N : ℤ)).card :=
    (Finset.card_eq_sum_card_fiberwise (fun x _ => Finset.mem_univ (c x))).symm
  have hle := Finset.sum_le_sum (fun i _ => (hav i).density (N : ℤ) :
    ∀ i ∈ (Finset.univ : Finset (Fin 15)),
      V * ((boxF 0 (N : ℤ)).filter (fun x => c x = i)).card ≤ M * (boxF (-8) ((N : ℤ) + 8)).card)
  have e1 : ((N : ℤ) - 0).toNat = N := by omega
  have e2 : ((N : ℤ) + 8 - (-8)).toNat = N + 16 := by omega
  rw [← Finset.mul_sum, hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, card_boxF, card_boxF,
    smul_eq_mul, e1, e2] at hle
  exact hle

/-- the lattice graph has no proper colouring with 15 colours -/
theorem not_colorable_15 : ¬ G.Colorable 15 := by
  rintro ⟨c⟩
  have h := coloring_bound c 1000000000
  norm_num [V, M] at h

end Chi16
