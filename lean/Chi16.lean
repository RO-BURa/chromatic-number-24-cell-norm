import Chi16.RealUpper

/-!
# The chromatic number of `ℝ⁴` with the 24-cell norm is 16

Main statements (all in namespace `Chi16`):

* `R4_chromaticNumber : R4.chromaticNumber = 16`     (file `Chi16/RealUpper.lean`)
* `R4_not_colorable_15 : ¬ R4.Colorable 15`          (file `Chi16/Real.lean`)
* `chromaticNumber_Gz : Gz.chromaticNumber = 16`     (file `Chi16/Main.lean`, the integer lattice)
* `Avoid.density`                                     (file `Chi16/Lower.lean`, density at most `1 / (15 + 1/720000)`)
-/
