import Chi16.Main
import Mathlib.Basic.Real.Basic

/-!
# The lower bound in `ℝ⁴`

`norm24 x = (largest |x_i| + |x_j|, i ≠ j) / 4` is the norm on `ℝ⁴` whose unit ball is the regular 24-cell with
vertices `(±4, 0, 0, 0)` and `(±2, ±2, ±2, ±2)` (the Voronoi cell of the lattice `4·D4`).
The integer points form a copy of the lattice graph `Gz` inside its unit-distance graph, so 15 colours are not enough
for `ℝ⁴` either.  No measurability is involved.
-/

namespace Chi16

/-- four times the 24-cell norm: the largest `|x_i| + |x_j|` over pairs `i < j` -/
noncomputable def n4 (x : Fin 4 → ℝ) : ℝ :=
  max (max (max (|x 0| + |x 1|) (|x 0| + |x 2|)) (max (|x 0| + |x 3|) (|x 1| + |x 2|)))
    (max (|x 1| + |x 3|) (|x 2| + |x 3|))

/-- the 24-cell norm on `ℝ⁴` -/
noncomputable def norm24 (x : Fin 4 → ℝ) : ℝ := n4 x / 4

/-- the unit-distance graph of the 24-cell norm on `ℝ⁴` -/
def R4 : SimpleGraph (Fin 4 → ℝ) where
  Adj x y := norm24 (x - y) = 1
  symm := ⟨fun x y h => by
    have e : n4 (y - x) = n4 (x - y) := by
      simp only [n4, Pi.sub_apply, abs_sub_comm (y _) (x _)]
    simpa [norm24, e] using h⟩
  loopless := ⟨fun x h => by simp [norm24, n4] at h⟩

/-- the same quantity for integer points -/
def n4z (d : Pt) : ℤ :=
  max (max (max (|d.a| + |d.b|) (|d.a| + |d.c|)) (max (|d.a| + |d.d|) (|d.b| + |d.c|)))
    (max (|d.b| + |d.d|) (|d.c| + |d.d|))

theorem abs_add_abs_le_iff (p q k : ℤ) :
    |p| + |q| ≤ k ↔ p + q ≤ k ∧ p - q ≤ k ∧ -p + q ≤ k ∧ -p - q ≤ k := by
  rcases abs_cases p with ⟨hp, _⟩ | ⟨hp, _⟩ <;> rcases abs_cases q with ⟨hq, _⟩ | ⟨hq, _⟩ <;>
    rw [hp, hq] <;> constructor <;> intro h <;> omega

theorem n4z_le_iff (d : Pt) (k : ℤ) : n4z d ≤ k ↔ Le d k := by
  simp only [n4z, max_le_iff, abs_add_abs_le_iff, Le]
  tauto

/-- the embedding of the lattice into `ℝ⁴` -/
def toR (p : Pt) : Fin 4 → ℝ := ![(p.a : ℝ), (p.b : ℝ), (p.c : ℝ), (p.d : ℝ)]

theorem toR_sub (p q : Pt) : toR p - toR q = toR (p - q) := by
  funext i
  fin_cases i <;> simp [toR]

theorem n4_toR (d : Pt) : n4 (toR d) = (n4z d : ℝ) := by
  have h0 : toR d 0 = d.a := by simp [toR]
  have h1 : toR d 1 = d.b := by simp [toR]
  have h2 : toR d 2 = d.c := by simp [toR]
  have h3 : toR d 3 = d.d := by simp [toR]
  simp only [n4, n4z, h0, h1, h2, h3, Int.cast_max, Int.cast_add, Int.cast_abs]

/-- integer points at lattice distance 1 are at distance 1 in `ℝ⁴` -/
theorem adj_toR {x y : Pt} (h : Gz.Adj x y) : R4.Adj (toR x) (toR y) := by
  have h' : Le (y - x) 4 ∧ ¬ Le (y - x) 3 := h
  rw [← n4z_le_iff, ← n4z_le_iff] at h'
  have h4 : n4z (y - x) = 4 := by omega
  have hsymm : R4.Adj (toR y) (toR x) := by
    show norm24 (toR y - toR x) = 1
    rw [toR_sub, norm24, n4_toR, h4]
    norm_num
  exact hsymm.symm

/-- the lattice graph maps into the unit-distance graph of `ℝ⁴` -/
def latticeHom : Gz →g R4 := ⟨toR, fun h => adj_toR h⟩

/-- **Lower bound in `ℝ⁴`.** The unit-distance graph of the 24-cell norm on `ℝ⁴` has no proper colouring with
15 colours. -/
theorem R4_not_colorable_15 : ¬ R4.Colorable 15 :=
  fun h => Gz_not_colorable_15 (h.of_hom latticeHom)

/-- so its chromatic number is at least 16 -/
theorem R4_chromaticNumber_ge : 16 ≤ R4.chromaticNumber := by
  have h : ¬ R4.chromaticNumber ≤ (15 : ℕ) :=
    fun h => R4_not_colorable_15 (SimpleGraph.chromaticNumber_le_iff_colorable.mp h)
  have h2 := Order.add_one_le_of_lt (not_le.mp h)
  exact_mod_cast h2

end Chi16
