import Chi16.Basic

/-!
# Boxes of lattice points
-/

namespace Chi16

/-- the point with given coordinates -/
def ptEmb : ℤ × ℤ × ℤ × ℤ ↪ Pt where
  toFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2⟩
  inj' := by
    rintro ⟨a, b, c, d⟩ ⟨a', b', c', d'⟩ h
    simp only [Pt.mk.injEq] at h
    simp [h.1, h.2.1, h.2.2.1, h.2.2.2]

/-- the points with all coordinates in `[lo, hi)` -/
def boxF (lo hi : ℤ) : Finset Pt :=
  (Finset.Ico lo hi ×ˢ Finset.Ico lo hi ×ˢ Finset.Ico lo hi ×ˢ Finset.Ico lo hi).map ptEmb

theorem mem_boxF {lo hi : ℤ} {x : Pt} : x ∈ boxF lo hi ↔
    (lo ≤ x.a ∧ x.a < hi) ∧ (lo ≤ x.b ∧ x.b < hi) ∧ (lo ≤ x.c ∧ x.c < hi) ∧ (lo ≤ x.d ∧ x.d < hi) := by
  simp only [boxF, Finset.mem_map, Finset.mem_product, Finset.mem_Ico, ptEmb, Prod.exists]
  constructor
  · rintro ⟨a, b, c, d, h, rfl⟩
    exact h
  · intro h
    exact ⟨x.a, x.b, x.c, x.d, h, rfl⟩

theorem card_boxF (lo hi : ℤ) : (boxF lo hi).card = (hi - lo).toNat ^ 4 := by
  simp only [boxF, Finset.card_map, Finset.card_product, Int.card_Ico]
  ring

/-- offsets with all coordinates between -8 and 8 -/
def Bx : Finset Pt := boxF (-8) 9

theorem mem_Bx {d : Pt} : d ∈ Bx ↔
    (-8 ≤ d.a ∧ d.a ≤ 8) ∧ (-8 ≤ d.b ∧ d.b ≤ 8) ∧ (-8 ≤ d.c ∧ d.c ≤ 8) ∧ (-8 ≤ d.d ∧ d.d ≤ 8) := by
  simp only [Bx, mem_boxF]; omega

theorem card_Bx : Bx.card = 83521 := by
  simp [Bx, card_boxF]

theorem mem_Bx_of_le {d : Pt} (h : Le d 8) : d ∈ Bx := by
  have := h.coords
  rw [mem_Bx]; omega

end Chi16
