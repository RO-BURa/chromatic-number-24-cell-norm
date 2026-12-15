import Chi16.Certs
import Chi16.Box

/-!
# (L3) every tetrahedral class has a defect nearby

For an avoiding set `I` and a point `x` in a tetrahedral class there is an offset `d` with coordinates in `[-8, 8]`
such that `x + d` is not in the closed neighbourhood of any tetrahedral class.
The proof turns `I` into a truth assignment that satisfies every allowed clause; the checked certificates say that
no such assignment exists if all target points are covered.
-/

namespace Chi16

open Classical

variable {I : Pt → Prop}

/-- the truth value of each variable for a set `I` -/
noncomputable def sem (I : Pt → Prop) : Var → Bool
  | .y v => decide (Tet I v)
  | .t v i => decide (∀ p ∈ tetPat i, Tet I (v + p))

/-- the points that must be covered, around a tetrahedron pattern `P` at the origin -/
def Target (P : List Pt) (d : Pt) : Prop := ∃ p ∈ P, Par (d - p) ∧ Le (d - p) 6

/-- a covered point is equal or adjacent to a tetrahedral point -/
theorem Avoid.cov_gen (hI : Avoid I) {d : Pt} (h : Cov I d) : ∃ g ∈ G0, Tet I (d + g) := by
  obtain ⟨x, hx, g, hg, hq⟩ := h
  refine ⟨x + g - d, mem_G0.2 ?_, ?_⟩
  · have := gen0_neg hq
    rwa [neg_sub] at this
  · have e : d + (x + g - d) = x + g := by abel
    rw [e]
    exact hI.tet_classmate hx hg

theorem sem_valid (hI : Avoid I) {P : List Pt} (hP : clsL I 0 = P) (h0 : Tet I 0)
    (hcov : ∀ d, Target P d → Cov I d) :
    ∀ d, validDesc P d = true → clauseTrue (sem I) (clauseOf d) = true := by
  intro d hd
  cases d with
  | unit p =>
    simp only [validDesc, decide_eq_true_eq] at hd
    have ht : Tet I (0 + p) := hI.tet_classmate h0 (hP ▸ hd)
    rw [zero_add] at ht
    simp [clauseOf, clauseTrue, litTrue, sem, ht]
  | conf u v =>
    simp only [validDesc, decide_eq_true_eq] at hd
    have hn : ¬ (Tet I u ∧ Tet I v) := fun h => hI u v h.1.1 h.2.1 hd
    by_cases hu : Tet I u
    · have hv : ¬ Tet I v := fun hv => hn ⟨hu, hv⟩
      simp [clauseOf, clauseTrue, litTrue, sem, hu, hv]
    · simp [clauseOf, clauseTrue, litTrue, sem, hu]
  | cover d =>
    simp only [validDesc, List.any_eq_true, decide_eq_true_eq] at hd
    obtain ⟨g, hg, ht⟩ := hI.cov_gen (hcov d hd)
    simp only [clauseOf, clauseTrue, List.any_map, List.any_eq_true]
    exact ⟨g, hg, by simp [litTrue, sem, ht]⟩
  | tetimp v i p =>
    simp only [validDesc, decide_eq_true_eq] at hd
    by_cases ht : ∀ p ∈ tetPat i, Tet I (v + p)
    · simp [clauseOf, clauseTrue, litTrue, sem, ht p hd]
    · simp [clauseOf, clauseTrue, litTrue, sem, ht]
  | ptimp v =>
    by_cases hv : Tet I v
    · have hmem : clsL I v ∈ T0 := by
        simp only [T0, List.mem_filter, decide_eq_true_eq]
        exact ⟨hI.clsL_mem_cl v, zero_mem_clsL hv.1, hv.2⟩
      obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hmem
      have hgd : tetPat i = clsL I v := by
        rw [tetPat, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, hget]; rfl
      have hall : ∀ p ∈ tetPat i, Tet I (v + p) := by
        intro p hp
        rw [hgd] at hp
        exact hI.tet_classmate hv hp
      simp only [clauseOf, clauseTrue, List.any_cons, List.any_map, Bool.or_eq_true, List.any_eq_true]
      right
      exact ⟨i, List.mem_range.2 hi, by simpa [litTrue, sem] using hall⟩
    · simp [clauseOf, clauseTrue, litTrue, sem, hv]

/-- (L3) at the origin -/
theorem Avoid.defect_zero (hI : Avoid I) (h0 : Tet I 0) : ∃ d ∈ Bx, ¬ Cov I d := by
  by_contra hcon
  push Not at hcon
  have hmem : clsL I 0 ∈ T0 := by
    simp only [T0, List.mem_filter, decide_eq_true_eq]
    exact ⟨hI.clsL_mem_cl 0, zero_mem_clsL h0.1, h0.2⟩
  obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hmem
  have hgd : tetPat i = clsL I 0 := by
    rw [tetPat, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, hget]; rfl
  have hi96 : i < 96 := by rw [T0_length] at hi; exact hi
  have hc := (List.all_eq_true.mp certs_ok) i (List.mem_range.2 hi96)
  rw [hgd] at hc
  refine check_sound hc (sem I) (sem_valid hI rfl h0 ?_)
  -- every target is one of the offsets
  rintro d ⟨p, hp, _, hle⟩
  apply hcon
  have hp2 : Le p 2 := (mem_clsL.mp hp).1.2
  have : Le (d - p + p) (6 + 2) := le_add hle hp2
  rw [sub_add_cancel] at this
  exact mem_Bx_of_le this

/-- translation of a set -/
def shift (I : Pt → Prop) (x : Pt) : Pt → Prop := fun y => I (x + y)

theorem Avoid.shifted (hI : Avoid I) (x : Pt) : Avoid (shift I x) := by
  intro y z hy hz hu
  refine hI _ _ hy hz ?_
  rwa [add_sub_add_left_eq_sub]

theorem clsL_shift (x y : Pt) : clsL (shift I x) y = clsL I (x + y) := by
  unfold clsL shift
  congr 1
  funext g
  rw [add_assoc]

theorem tet_shift (x y : Pt) : Tet (shift I x) y ↔ Tet I (x + y) := by
  simp only [Tet, clsL_shift, shift]

theorem nbc_shift (x q y : Pt) : NbC (shift I x) q y ↔ NbC I (x + q) (x + y) := by
  simp only [NbC, clsL_shift]
  constructor
  · rintro ⟨g, hg, h⟩
    exact ⟨g, hg, by rwa [show x + q - (x + y + g) = q - (y + g) by abel]⟩
  · rintro ⟨g, hg, h⟩
    exact ⟨g, hg, by rwa [show x + q - (x + y + g) = q - (y + g) by abel] at h⟩

theorem cov_shift (x q : Pt) : Cov (shift I x) q ↔ Cov I (x + q) := by
  constructor
  · rintro ⟨y, hy, hn⟩
    exact ⟨x + y, (tet_shift x y).1 hy, (nbc_shift x q y).1 hn⟩
  · rintro ⟨z, hz, hn⟩
    refine ⟨z - x, (tet_shift x (z - x)).2 (by rwa [add_sub_cancel]), (nbc_shift x q (z - x)).2 ?_⟩
    rwa [add_sub_cancel]

/-- (L3) every tetrahedral point has a defect within the offset box -/
theorem Avoid.defect (hI : Avoid I) {x : Pt} (hx : Tet I x) : ∃ d ∈ Bx, ¬ Cov I (x + d) := by
  have h0 : Tet (shift I x) 0 := (tet_shift x 0).2 (by rwa [add_zero])
  obtain ⟨d, hd, hc⟩ := (hI.shifted x).defect_zero h0
  exact ⟨d, hd, fun h => hc ((cov_shift x d).2 h)⟩

end Chi16
