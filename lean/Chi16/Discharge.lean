import Chi16.Defect

/-!
# Discharging

Every lattice point `q` has a budget `M` and pays the points of an avoiding set `I`:

* if `q` lies in the closed neighbourhood of the class of `x`, it pays `amt k` to `x`, `k` the size of the class;
* if `q` lies in no closed neighbourhood of a tetrahedral class (a *defect*), it pays 1 to every tetrahedral point `x`
  with `q - x` in the offset box.

Each point of `I` receives at least `V = 15 M + 1` (`recv_ge`) and nobody pays more than `M` (`pay_le`).
-/

namespace Chi16

open Classical

variable {I : Pt → Prop}

def amt : ℕ → ℕ
  | 1 => 432001
  | 2 => 270001
  | 3 => 211765
  | 4 => 180000
  | _ => 0

/-- the budget of a lattice point -/
def M : ℕ := 720000

/-- what every point of an avoiding set receives -/
def V : ℕ := 10800001

noncomputable def pay (I : Pt → Prop) (q x : Pt) : ℕ :=
  if I x then
    if NbC I q x then amt (clsL I x).length
    else if Tet I x ∧ ¬ Cov I q ∧ q - x ∈ Bx then 1 else 0
  else 0

theorem nbc_iff_mem_nbL {x d : Pt} : NbC I (x + d) x ↔ d ∈ nbL (clsL I x) := by
  rw [mem_nbL]
  simp only [NbC]
  constructor
  · rintro ⟨g, hg, h⟩
    exact ⟨g, hg, by rwa [show x + d - (x + g) = d - g by abel] at h⟩
  · rintro ⟨g, hg, h⟩
    exact ⟨g, hg, by rwa [show x + d - (x + g) = d - g by abel]⟩

theorem nbL_subset_Bx {P : List Pt} (hP : ∀ g ∈ P, Gen0 g) {d : Pt} (hd : d ∈ nbL P) : d ∈ Bx := by
  rw [mem_nbL] at hd
  obtain ⟨g, hg, h⟩ := hd
  have h4 : Le (d - g + g) (2 + 2) := le_add h.2 (hP g hg).2
  rw [sub_add_cancel] at h4
  exact mem_Bx_of_le (le_mono h4 (by norm_num))

theorem Avoid.card_filter_nbc (hI : Avoid I) {x : Pt} (hx : I x) :
    (Bx.filter (fun d => NbC I (x + d) x)).card = nbSize (clsL I x).length := by
  have h := (hI.cls_facts hx).2.2
  rw [← h]
  congr 1
  ext d
  simp only [Finset.mem_filter, List.mem_toFinset, nbc_iff_mem_nbL]
  constructor
  · exact fun h => h.2
  · exact fun h => ⟨nbL_subset_Bx (fun g hg => (mem_clsL.mp hg).1) h, h⟩

/-- (R) every point of an avoiding set receives at least `V` -/
theorem Avoid.recv_ge (hI : Avoid I) {x : Pt} (hx : I x) : V ≤ ∑ d ∈ Bx, pay I (x + d) x := by
  obtain ⟨h1, h4, _⟩ := hI.cls_facts hx
  have hcard := hI.card_filter_nbc hx
  have hsum : ∑ d ∈ Bx, (if NbC I (x + d) x then amt (clsL I x).length else 0)
      = nbSize (clsL I x).length * amt (clsL I x).length := by
    rw [← Finset.sum_filter, Finset.sum_const, hcard, smul_eq_mul]
  have hle : ∀ d ∈ Bx, (if NbC I (x + d) x then amt (clsL I x).length else 0) ≤ pay I (x + d) x := by
    intro d _
    simp only [pay, hx, ↓reduceIte]
    split <;> simp
  by_cases h4' : (clsL I x).length = 4
  · have ht : Tet I x := ⟨hx, h4'⟩
    obtain ⟨d0, hd0, hc⟩ := hI.defect ht
    have hn0 : ¬ NbC I (x + d0) x := fun h => hc ⟨x, ht, h⟩
    have h0 : (if NbC I (x + d0) x then amt (clsL I x).length else 0) + 1 ≤ pay I (x + d0) x := by
      simp [pay, hx, hn0, ht, hc, hd0]
    have hs := Finset.sum_le_sum (fun d hd => hle d (Finset.mem_of_mem_erase hd) :
      ∀ d ∈ Bx.erase d0, (if NbC I (x + d) x then amt (clsL I x).length else 0) ≤ pay I (x + d) x)
    have e1 := Finset.add_sum_erase Bx (fun d => if NbC I (x + d) x then amt (clsL I x).length else 0) hd0
    have e2 := Finset.add_sum_erase Bx (fun d => pay I (x + d) x) hd0
    have hV : V = nbSize 4 * amt 4 + 1 := by norm_num [V, nbSize, amt]
    rw [h4'] at hsum
    rw [h4'] at e1 hs h0
    omega
  · have hk : (clsL I x).length = 1 ∨ (clsL I x).length = 2 ∨ (clsL I x).length = 3 := by omega
    calc V ≤ nbSize (clsL I x).length * amt (clsL I x).length := by
            rcases hk with h | h | h <;> rw [h] <;> norm_num [V, nbSize, amt]
      _ = ∑ d ∈ Bx, (if NbC I (x + d) x then amt (clsL I x).length else 0) := hsum.symm
      _ ≤ ∑ d ∈ Bx, pay I (x + d) x := Finset.sum_le_sum hle

/-- offsets of the members of the class of `x`, seen from `q` -/
noncomputable def clsOff (I : Pt → Prop) (q x : Pt) : Finset Pt :=
  ((clsL I x).map (fun g => q - (x + g))).toFinset

theorem card_clsOff_le (q x : Pt) : (clsOff I q x).card ≤ (clsL I x).length := by
  unfold clsOff
  exact (List.toFinset_card_le _).trans (by simp)

/-- two points whose class neighbourhoods contain `q` are classmates -/
theorem Avoid.mem_clsOff (hI : Avoid I) {q x d : Pt} (hx : I x) (hnx : NbC I q x) (hd : I (q - d))
    (hnd : NbC I q (q - d)) : d ∈ clsOff I q x ∧ (clsL I (q - d)).length = (clsL I x).length := by
  have hg : Gen0 (q - d - x) := hI.nbc_same hx hd hnx hnd
  refine ⟨?_, hI.cls_length_eq hx hd hg⟩
  simp only [clsOff, List.mem_toFinset, List.mem_map]
  exact ⟨q - d - x, mem_clsL.2 ⟨hg, by rwa [add_sub_cancel]⟩, by abel⟩

theorem sum_ite_mem_le (D : Finset Pt) (c : ℕ) : ∑ d ∈ Bx, (if d ∈ D then c else 0) ≤ D.card * c := by
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
  exact Nat.mul_le_mul_right _ (Finset.card_le_card (fun d hd => (Finset.mem_filter.mp hd).2))

theorem pay_le_one_of_not_nbc {q x : Pt} (h : ¬ NbC I q x) : pay I q x ≤ 1 := by
  by_cases hx : I x
  · simp only [pay, hx, h, ↓reduceIte]
    split <;> simp
  · simp [pay, hx]

/-- (P) no point pays more than `M` -/
theorem Avoid.pay_le (hI : Avoid I) (q : Pt) : ∑ d ∈ Bx, pay I q (q - d) ≤ M := by
  by_cases hc : Cov I q
  · obtain ⟨x0, ht, hn⟩ := hc
    have hle : ∀ d ∈ Bx, pay I q (q - d) ≤ if d ∈ clsOff I q x0 then amt 4 else 0 := by
      intro d _
      by_cases h1 : I (q - d)
      · by_cases h2 : NbC I q (q - d)
        · obtain ⟨hm, hl⟩ := hI.mem_clsOff ht.1 hn h1 h2
          simp [pay, h1, h2, hm, hl, ht.2]
        · have hcov : Cov I q := ⟨x0, ht, hn⟩
          simp [pay, h1, h2, hcov]
      · simp [pay, h1]
    calc ∑ d ∈ Bx, pay I q (q - d) ≤ ∑ d ∈ Bx, (if d ∈ clsOff I q x0 then amt 4 else 0) :=
          Finset.sum_le_sum hle
      _ ≤ (clsOff I q x0).card * amt 4 := sum_ite_mem_le _ _
      _ ≤ 4 * amt 4 := Nat.mul_le_mul_right _ ((card_clsOff_le q x0).trans (le_of_eq ht.2))
      _ = M := by norm_num [amt, M]
  · by_cases he : ∃ x1, I x1 ∧ NbC I q x1
    · obtain ⟨x1, hx1, hn1⟩ := he
      obtain ⟨hk1, hk4, _⟩ := hI.cls_facts hx1
      have hk : (clsL I x1).length ≠ 4 := fun h => hc ⟨x1, ⟨hx1, h⟩, hn1⟩
      have hle : ∀ d ∈ Bx, pay I q (q - d) ≤
          (if d ∈ clsOff I q x1 then amt (clsL I x1).length else 0) + 1 := by
        intro d _
        by_cases h2 : I (q - d) ∧ NbC I q (q - d)
        · obtain ⟨hm, hl⟩ := hI.mem_clsOff hx1 hn1 h2.1 h2.2
          simp [pay, h2.1, h2.2, hm, hl]
        · by_cases h1 : I (q - d)
          · have h3 : ¬ NbC I q (q - d) := fun h => h2 ⟨h1, h⟩
            exact (pay_le_one_of_not_nbc h3).trans (Nat.le_add_left _ _)
          · simp [pay, h1]
      calc ∑ d ∈ Bx, pay I q (q - d)
          ≤ ∑ d ∈ Bx, ((if d ∈ clsOff I q x1 then amt (clsL I x1).length else 0) + 1) :=
            Finset.sum_le_sum hle
        _ = ∑ d ∈ Bx, (if d ∈ clsOff I q x1 then amt (clsL I x1).length else 0) + 83521 := by
            rw [Finset.sum_add_distrib, Finset.sum_const, card_Bx, smul_eq_mul, mul_one]
        _ ≤ (clsL I x1).length * amt (clsL I x1).length + 83521 :=
            Nat.add_le_add_right
              ((sum_ite_mem_le _ _).trans (Nat.mul_le_mul_right _ (card_clsOff_le q x1))) _
        _ ≤ M := by
            have hk3 : (clsL I x1).length = 1 ∨ (clsL I x1).length = 2 ∨ (clsL I x1).length = 3 := by
              omega
            rcases hk3 with h | h | h <;> rw [h] <;> norm_num [amt, M]
    · have hle : ∀ d ∈ Bx, pay I q (q - d) ≤ 1 := by
        intro d _
        by_cases h1 : I (q - d)
        · exact pay_le_one_of_not_nbc (fun h => he ⟨q - d, h1, h⟩)
        · simp [pay, h1]
      calc ∑ d ∈ Bx, pay I q (q - d) ≤ ∑ d ∈ Bx, 1 := Finset.sum_le_sum hle
        _ = 83521 := by rw [Finset.sum_const, card_Bx, smul_eq_mul, mul_one]
        _ ≤ M := by norm_num [M]

end Chi16
