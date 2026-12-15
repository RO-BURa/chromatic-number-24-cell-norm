import Chi16.Upper

/-!
# The chromatic number is 16

Two graphs on the integer lattice `ℤ⁴`, for the norm whose unit ball is the 24-cell
(`N(x) = (sum of the two largest |x_i|) / 4`):

* `Gz`: `x ~ y` iff `N(y - x) = 1`;
* `G` : `x ~ y` iff `N(y - x) = 1` and all coordinates of `y - x` have the same parity.

`G` is a subgraph of `Gz`.  `G` is not 15-colourable and `Gz` is 16-colourable, so both have chromatic number 16.
-/

namespace Chi16

/-- on `V'` the quantity `4N` is even -/
theorem le_two_of_par {d : Pt} (hp : Par d) (h : Le d 3) : Le d 2 := by
  simp only [Par] at hp
  simp only [Le] at h ⊢
  omega

theorem G_le_Gz : G ≤ Gz := by
  intro x y h
  exact ⟨h.2.1, fun h3 => h.2.2 (le_two_of_par h.1 h3)⟩

/-- lower bound: 15 colours are not enough, already for the sparser graph -/
theorem G_not_colorable_15 : ¬ G.Colorable 15 := not_colorable_15

theorem Gz_not_colorable_15 : ¬ Gz.Colorable 15 := fun h => not_colorable_15 (h.mono_left G_le_Gz)

/-- upper bound: 16 colours suffice, even for the denser graph -/
theorem G_colorable_16 : G.Colorable 16 := Gz_colorable_16.mono_left G_le_Gz

theorem chromaticNumber_eq_of {H : SimpleGraph Pt} (h16 : H.Colorable 16) (h15 : ¬ H.Colorable 15) :
    H.chromaticNumber = 16 := by
  apply le_antisymm
  · exact_mod_cast SimpleGraph.chromaticNumber_le_iff_colorable.mpr h16
  · have h : ¬ H.chromaticNumber ≤ (15 : ℕ) :=
      fun h => h15 (SimpleGraph.chromaticNumber_le_iff_colorable.mp h)
    have h2 := Order.add_one_le_of_lt (not_le.mp h)
    exact_mod_cast h2

/-- **Main theorem (lattice form).** The unit-distance graph of the 24-cell norm on `ℤ⁴` has chromatic number 16. -/
theorem chromaticNumber_Gz : Gz.chromaticNumber = 16 :=
  chromaticNumber_eq_of Gz_colorable_16 Gz_not_colorable_15

/-- The same for the subgraph that only uses differences in `V'`. -/
theorem chromaticNumber_G : G.chromaticNumber = 16 :=
  chromaticNumber_eq_of G_colorable_16 G_not_colorable_15

end Chi16
