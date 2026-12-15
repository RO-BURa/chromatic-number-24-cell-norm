import Mathlib.Tactic
import Mathlib.Data.Int.Interval
import Mathlib.Data.List.Dedup
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

/-!
# The 24-cell norm on the integer lattice: basic definitions

Points are integer vectors `(a, b, c, d)`.  The norm is `N(x) = (sum of the two largest |x_i|) / 4`; we never
divide and write `Le x k` for `4 * N(x) ≤ k`, i.e. `|x_i| + |x_j| ≤ k` for all `i < j`, as 24 linear inequalities.

* `Par x`  : all coordinates of `x` have the same parity (`x ∈ V'`);
* `Gen0 x` : `x ∈ V'` and `N(x) ≤ 1/2` (zero or one of the 24 generators);
* `UnitV x`: `x ∈ V'` and `N(x) = 1`  (written as `4N ≤ 4` and not `4N ≤ 2`; `4N` is even on `V'`).
-/

namespace Chi16

@[ext] structure Pt where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
deriving DecidableEq, Repr, Hashable

namespace Pt

instance : Zero Pt := ⟨⟨0, 0, 0, 0⟩⟩
instance : Add Pt := ⟨fun x y => ⟨x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d⟩⟩
instance : Neg Pt := ⟨fun x => ⟨-x.a, -x.b, -x.c, -x.d⟩⟩
instance : Sub Pt := ⟨fun x y => ⟨x.a - y.a, x.b - y.b, x.c - y.c, x.d - y.d⟩⟩

@[simp] theorem zero_a : (0 : Pt).a = 0 := rfl
@[simp] theorem zero_b : (0 : Pt).b = 0 := rfl
@[simp] theorem zero_c : (0 : Pt).c = 0 := rfl
@[simp] theorem zero_d : (0 : Pt).d = 0 := rfl
@[simp] theorem add_a (x y : Pt) : (x + y).a = x.a + y.a := rfl
@[simp] theorem add_b (x y : Pt) : (x + y).b = x.b + y.b := rfl
@[simp] theorem add_c (x y : Pt) : (x + y).c = x.c + y.c := rfl
@[simp] theorem add_d (x y : Pt) : (x + y).d = x.d + y.d := rfl
@[simp] theorem neg_a (x : Pt) : (-x).a = -x.a := rfl
@[simp] theorem neg_b (x : Pt) : (-x).b = -x.b := rfl
@[simp] theorem neg_c (x : Pt) : (-x).c = -x.c := rfl
@[simp] theorem neg_d (x : Pt) : (-x).d = -x.d := rfl
@[simp] theorem sub_a (x y : Pt) : (x - y).a = x.a - y.a := rfl
@[simp] theorem sub_b (x y : Pt) : (x - y).b = x.b - y.b := rfl
@[simp] theorem sub_c (x y : Pt) : (x - y).c = x.c - y.c := rfl
@[simp] theorem sub_d (x y : Pt) : (x - y).d = x.d - y.d := rfl

instance : AddCommGroup Pt where
  add_assoc x y z := by ext <;> simp [add_assoc]
  zero_add x := by ext <;> simp
  add_zero x := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel x := by ext <;> simp
  add_comm x y := by ext <;> simp [add_comm]
  sub_eq_add_neg x y := by ext <;> simp [sub_eq_add_neg]

end Pt

/-- `4 * N(x) ≤ k`. -/
def Le (x : Pt) (k : ℤ) : Prop :=
  (x.a + x.b ≤ k ∧ x.a - x.b ≤ k ∧ -x.a + x.b ≤ k ∧ -x.a - x.b ≤ k) ∧
  (x.a + x.c ≤ k ∧ x.a - x.c ≤ k ∧ -x.a + x.c ≤ k ∧ -x.a - x.c ≤ k) ∧
  (x.a + x.d ≤ k ∧ x.a - x.d ≤ k ∧ -x.a + x.d ≤ k ∧ -x.a - x.d ≤ k) ∧
  (x.b + x.c ≤ k ∧ x.b - x.c ≤ k ∧ -x.b + x.c ≤ k ∧ -x.b - x.c ≤ k) ∧
  (x.b + x.d ≤ k ∧ x.b - x.d ≤ k ∧ -x.b + x.d ≤ k ∧ -x.b - x.d ≤ k) ∧
  (x.c + x.d ≤ k ∧ x.c - x.d ≤ k ∧ -x.c + x.d ≤ k ∧ -x.c - x.d ≤ k)

instance (x : Pt) (k : ℤ) : Decidable (Le x k) := by unfold Le; infer_instance

/-- All coordinates have the same parity. -/
def Par (x : Pt) : Prop := (x.a - x.b) % 2 = 0 ∧ (x.a - x.c) % 2 = 0 ∧ (x.a - x.d) % 2 = 0

instance (x : Pt) : Decidable (Par x) := by unfold Par; infer_instance

/-- Zero or a generator: a point of `V'` of norm at most 1/2. -/
def Gen0 (x : Pt) : Prop := Par x ∧ Le x 2

instance (x : Pt) : Decidable (Gen0 x) := by unfold Gen0; infer_instance

/-- A vector of `V'` of norm exactly 1. -/
def UnitV (x : Pt) : Prop := Par x ∧ Le x 4 ∧ ¬ Le x 2

instance (x : Pt) : Decidable (UnitV x) := by unfold UnitV; infer_instance

/-- Unfold the norm predicates and the coordinates of sums and differences, then call `omega`. -/
macro "pt_omega" : tactic =>
  `(tactic| (simp only [Gen0, UnitV, Le, Par, Pt.add_a, Pt.add_b, Pt.add_c, Pt.add_d, Pt.sub_a, Pt.sub_b,
      Pt.sub_c, Pt.sub_d, Pt.neg_a, Pt.neg_b, Pt.neg_c, Pt.neg_d, Pt.zero_a, Pt.zero_b, Pt.zero_c, Pt.zero_d,
      Pt.ext_iff] at *; omega))

theorem le_neg_iff {x : Pt} {k : ℤ} : Le (-x) k ↔ Le x k := by
  constructor <;> intro h <;> pt_omega

theorem par_neg_iff {x : Pt} : Par (-x) ↔ Par x := by
  constructor <;> intro h <;> pt_omega

theorem le_add {x y : Pt} {k m : ℤ} (hx : Le x k) (hy : Le y m) : Le (x + y) (k + m) := by pt_omega

theorem le_mono {x : Pt} {k m : ℤ} (hx : Le x k) (hkm : k ≤ m) : Le x m := by pt_omega

theorem par_add {x y : Pt} (hx : Par x) (hy : Par y) : Par (x + y) := by pt_omega

theorem par_zero : Par 0 := by decide
theorem le_zero_two : Le 0 2 := by decide
theorem gen0_zero : Gen0 0 := ⟨par_zero, le_zero_two⟩
theorem not_unitV_zero : ¬ UnitV 0 := fun h => h.2.2 le_zero_two
theorem gen0_neg {x : Pt} (h : Gen0 x) : Gen0 (-x) := ⟨par_neg_iff.2 h.1, le_neg_iff.2 h.2⟩
theorem unitV_neg {x : Pt} (h : UnitV x) : UnitV (-x) :=
  ⟨par_neg_iff.2 h.1, le_neg_iff.2 h.2.1, fun h2 => h.2.2 (le_neg_iff.1 h2)⟩

/-- (L1) the sum of two generators-or-zero is a generator-or-zero or a unit vector. -/
theorem gen0_add {x y : Pt} (hx : Gen0 x) (hy : Gen0 y) : Gen0 (x + y) ∨ UnitV (x + y) := by
  by_cases h : Le (x + y) 2
  · exact Or.inl ⟨par_add hx.1 hy.1, h⟩
  · exact Or.inr ⟨par_add hx.1 hy.1, le_add hx.2 hy.2, h⟩

theorem gen0_sub {x y : Pt} (hx : Gen0 x) (hy : Gen0 y) : Gen0 (x - y) ∨ UnitV (x - y) := by
  have := gen0_add hx (gen0_neg hy)
  rwa [← sub_eq_add_neg] at this

/-- coordinates of a point with `Le x k` are bounded by `k` -/
theorem Le.coords {x : Pt} {k : ℤ} (h : Le x k) :
    (-k ≤ x.a ∧ x.a ≤ k) ∧ (-k ≤ x.b ∧ x.b ≤ k) ∧ (-k ≤ x.c ∧ x.c ≤ k) ∧ (-k ≤ x.d ∧ x.d ≤ k) := by
  simp only [Le] at h; omega

/-- The 25 points of `V'` of norm at most 1/2, in lexicographic order. -/
def G0 : List Pt :=
  [⟨-2, 0, 0, 0⟩, ⟨-1, -1, -1, -1⟩, ⟨-1, -1, -1, 1⟩, ⟨-1, -1, 1, -1⟩, ⟨-1, -1, 1, 1⟩, ⟨-1, 1, -1, -1⟩,
   ⟨-1, 1, -1, 1⟩, ⟨-1, 1, 1, -1⟩, ⟨-1, 1, 1, 1⟩, ⟨0, -2, 0, 0⟩, ⟨0, 0, -2, 0⟩, ⟨0, 0, 0, -2⟩, ⟨0, 0, 0, 0⟩,
   ⟨0, 0, 0, 2⟩, ⟨0, 0, 2, 0⟩, ⟨0, 2, 0, 0⟩, ⟨1, -1, -1, -1⟩, ⟨1, -1, -1, 1⟩, ⟨1, -1, 1, -1⟩, ⟨1, -1, 1, 1⟩,
   ⟨1, 1, -1, -1⟩, ⟨1, 1, -1, 1⟩, ⟨1, 1, 1, -1⟩, ⟨1, 1, 1, 1⟩, ⟨2, 0, 0, 0⟩]

theorem G0_nodup : G0.Nodup := by decide

theorem gen0_of_mem_G0 : ∀ g ∈ G0, Gen0 g := by decide

private theorem mem_G0_aux : ∀ a ∈ ([-2, -1, 0, 1, 2] : List ℤ), ∀ b ∈ ([-2, -1, 0, 1, 2] : List ℤ),
    ∀ c ∈ ([-2, -1, 0, 1, 2] : List ℤ), ∀ d ∈ ([-2, -1, 0, 1, 2] : List ℤ),
    Gen0 ⟨a, b, c, d⟩ → (⟨a, b, c, d⟩ : Pt) ∈ G0 := by decide

theorem mem_G0 {g : Pt} : g ∈ G0 ↔ Gen0 g := by
  constructor
  · exact gen0_of_mem_G0 g
  · intro h
    obtain ⟨a, b, c, d⟩ := g
    have hc := h.2.coords
    simp only at hc
    have m : ∀ z : ℤ, -2 ≤ z ∧ z ≤ 2 → z ∈ ([-2, -1, 0, 1, 2] : List ℤ) := by
      intro z hz; simp; omega
    exact mem_G0_aux a (m a hc.1) b (m b hc.2.1) c (m c hc.2.2.1) d (m d hc.2.2.2) h

theorem zero_mem_G0 : (0 : Pt) ∈ G0 := mem_G0.mpr gen0_zero

end Chi16
