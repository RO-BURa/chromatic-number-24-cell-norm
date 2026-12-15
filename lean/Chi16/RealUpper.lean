import Chi16.Real

/-!
# The upper bound in `ℝ⁴`: a proper colouring with 16 colours

Every `x ∈ ℝ⁴` lies in a half-open half-size cell `μ + C` with `μ ∈ 2·D4`; the colour of `x` is the class of `μ`
modulo `4·D4`.  The cell is described by the 24 facet vectors `v` (`V24`): `⟨x - μ, v⟩ ≤ 4`, with strict inequality
for the 12 facets with `wt v > 0`.  A centre `μ` is obtained as a lattice point of `2·D4` nearest to `x`, ties being
broken by the largest `wt μ`.
-/

namespace Chi16

open Classical

/-- the 24 facet vectors `2(±e_i ± e_j)` -/
def V24 : List Pt :=
  [⟨2, 2, 0, 0⟩, ⟨2, -2, 0, 0⟩, ⟨-2, 2, 0, 0⟩, ⟨-2, -2, 0, 0⟩,
   ⟨2, 0, 2, 0⟩, ⟨2, 0, -2, 0⟩, ⟨-2, 0, 2, 0⟩, ⟨-2, 0, -2, 0⟩,
   ⟨2, 0, 0, 2⟩, ⟨2, 0, 0, -2⟩, ⟨-2, 0, 0, 2⟩, ⟨-2, 0, 0, -2⟩,
   ⟨0, 2, 2, 0⟩, ⟨0, 2, -2, 0⟩, ⟨0, -2, 2, 0⟩, ⟨0, -2, -2, 0⟩,
   ⟨0, 2, 0, 2⟩, ⟨0, 2, 0, -2⟩, ⟨0, -2, 0, 2⟩, ⟨0, -2, 0, -2⟩,
   ⟨0, 0, 2, 2⟩, ⟨0, 0, 2, -2⟩, ⟨0, 0, -2, 2⟩, ⟨0, 0, -2, -2⟩]

/-- a generic linear form, used to break ties -/
def wt (v : Pt) : ℤ := 8 * v.a + 4 * v.b + 2 * v.c + v.d

def dotZ (l v : Pt) : ℤ := l.a * v.a + l.b * v.b + l.c * v.c + l.d * v.d

noncomputable def dotR (g : Fin 4 → ℝ) (v : Pt) : ℝ := g 0 * v.a + g 1 * v.b + g 2 * v.c + g 3 * v.d

theorem V24_facts : ∀ v ∈ V24, -v ∈ V24 ∧ wt v ≠ 0 ∧ dotZ v v = 8 ∧ In2D4 v ∧
    (-2 ≤ v.a ∧ v.a ≤ 2) ∧ (-2 ≤ v.b ∧ v.b ≤ 2) ∧ (-2 ≤ v.c ∧ v.c ≤ 2) ∧ (-2 ≤ v.d ∧ v.d ≤ 2) := by
  decide

theorem wt_add (m v : Pt) : wt (m + v) = wt m + wt v := by simp [wt]; ring
theorem wt_neg (v : Pt) : wt (-v) = -wt v := by simp [wt]; ring

theorem dotR_sub (g h : Fin 4 → ℝ) (v : Pt) : dotR (g - h) v = dotR g v - dotR h v := by
  simp [dotR]; ring

theorem dotR_add (g h : Fin 4 → ℝ) (v : Pt) : dotR (g + h) v = dotR g v + dotR h v := by
  simp [dotR]; ring

theorem dotR_neg_right (g : Fin 4 → ℝ) (v : Pt) : dotR g (-v) = -dotR g v := by
  simp [dotR]; ring

theorem dotR_toR (l v : Pt) : dotR (toR l) v = (dotZ l v : ℝ) := by
  simp [dotR, toR, dotZ]

/-- the half-open half-size cell -/
def InCellR (g : Fin 4 → ℝ) : Prop := ∀ v ∈ V24, dotR g v ≤ 4 ∧ (0 < wt v → dotR g v < 4)

/-- squared Euclidean distance from `x` to a lattice point -/
noncomputable def d2 (x : Fin 4 → ℝ) (m : Pt) : ℝ :=
  (x 0 - m.a) ^ 2 + (x 1 - m.b) ^ 2 + (x 2 - m.c) ^ 2 + (x 3 - m.d) ^ 2

theorem d2_add (x : Fin 4 → ℝ) (m v : Pt) :
    d2 x (m + v) = d2 x m - 2 * dotR (x - toR m) v + (dotZ v v : ℝ) := by
  simp [d2, dotR, toR, dotZ]; ring

theorem sq_lt_36 {t : ℝ} (h : t ^ 2 < 36) : -6 < t ∧ t < 6 := by
  constructor <;> nlinarith [sq_nonneg (t + 6), sq_nonneg (t - 6)]

/-- candidates for the cell centre: points of `2·D4` with coordinates within 9 of those of `p` -/
noncomputable def candK (p : Pt) : Finset Pt := ((boxF (-9) 10).image (· + p)).filter (fun m => In2D4 m)

theorem mem_candK (p m : Pt) : m ∈ candK p ↔ In2D4 m ∧ ((-9 ≤ m.a - p.a ∧ m.a - p.a ≤ 9) ∧
    (-9 ≤ m.b - p.b ∧ m.b - p.b ≤ 9) ∧ (-9 ≤ m.c - p.c ∧ m.c - p.c ≤ 9) ∧ (-9 ≤ m.d - p.d ∧ m.d - p.d ≤ 9)) := by
  simp only [candK, Finset.mem_filter, Finset.mem_image, mem_boxF]
  constructor
  · rintro ⟨⟨q, hq, rfl⟩, h2⟩
    refine ⟨h2, ?_⟩
    simp only [Pt.add_a, Pt.add_b, Pt.add_c, Pt.add_d]
    omega
  · rintro ⟨h2, hb⟩
    refine ⟨⟨m - p, ?_, by abel⟩, h2⟩
    simp only [Pt.sub_a, Pt.sub_b, Pt.sub_c, Pt.sub_d]
    omega

/-- every point of `ℝ⁴` lies in a half-open cell around a point of `2·D4` -/
theorem exists_cell (x : Fin 4 → ℝ) : ∃ m : Pt, In2D4 m ∧ InCellR (x - toR m) := by
  -- the integer part of x and the centre of its lattice cell
  obtain ⟨p, hp⟩ : ∃ p : Pt, p = ⟨⌊x 0⌋, ⌊x 1⌋, ⌊x 2⌋, ⌊x 3⌋⟩ := ⟨_, rfl⟩
  have hpa : (p.a : ℝ) ≤ x 0 ∧ x 0 < p.a + 1 := by rw [hp]; exact ⟨Int.floor_le _, Int.lt_floor_add_one _⟩
  have hpb : (p.b : ℝ) ≤ x 1 ∧ x 1 < p.b + 1 := by rw [hp]; exact ⟨Int.floor_le _, Int.lt_floor_add_one _⟩
  have hpc : (p.c : ℝ) ≤ x 2 ∧ x 2 < p.c + 1 := by rw [hp]; exact ⟨Int.floor_le _, Int.lt_floor_add_one _⟩
  have hpd : (p.d : ℝ) ≤ x 3 ∧ x 3 < p.d + 1 := by rw [hp]; exact ⟨Int.floor_le _, Int.lt_floor_add_one _⟩
  obtain ⟨hc1, hc2⟩ := cellPt_spec p
  obtain ⟨c, hc⟩ : ∃ c : Pt, c = cellPt p := ⟨_, rfl⟩
  rw [← hc] at hc1 hc2
  -- candidates: points of 2·D4 with coordinates within 9 of those of p
  obtain ⟨K, hK⟩ : ∃ K : Finset Pt, K = candK p := ⟨_, rfl⟩
  have hmemK : ∀ m : Pt, m ∈ K ↔ In2D4 m ∧ ((-9 ≤ m.a - p.a ∧ m.a - p.a ≤ 9) ∧
      (-9 ≤ m.b - p.b ∧ m.b - p.b ≤ 9) ∧ (-9 ≤ m.c - p.c ∧ m.c - p.c ≤ 9) ∧ (-9 ≤ m.d - p.d ∧ m.d - p.d ≤ 9)) := by
    intro m; rw [hK]; exact mem_candK p m
  -- c is a candidate and is close to x
  have hcb : (-2 ≤ p.a - c.a ∧ p.a - c.a ≤ 2) ∧ (-2 ≤ p.b - c.b ∧ p.b - c.b ≤ 2) ∧
      (-2 ≤ p.c - c.c ∧ p.c - c.c ≤ 2) ∧ (-2 ≤ p.d - c.d ∧ p.d - c.d ≤ 2) := by
    simp only [InCell, Pt.sub_a, Pt.sub_b, Pt.sub_c, Pt.sub_d] at hc1
    omega
  have hcK : c ∈ K := by
    rw [hmemK]
    exact ⟨hc2, by omega⟩
  have hd2c : d2 x c < 36 := by
    have e : ∀ (t : ℝ) (pz cz : ℤ), (pz : ℝ) ≤ t → t < pz + 1 → -2 ≤ pz - cz → pz - cz ≤ 2 →
        (t - cz) ^ 2 < 9 := by
      intro t pz cz h1 h2 h3 h4
      have h3' : (-2 : ℝ) ≤ pz - cz := by exact_mod_cast h3
      have h4' : (pz : ℝ) - cz ≤ 2 := by exact_mod_cast h4
      nlinarith
    have ea := e (x 0) p.a c.a hpa.1 hpa.2 hcb.1.1 hcb.1.2
    have eb := e (x 1) p.b c.b hpb.1 hpb.2 hcb.2.1.1 hcb.2.1.2
    have ec := e (x 2) p.c c.c hpc.1 hpc.2 hcb.2.2.1.1 hcb.2.2.1.2
    have ed := e (x 3) p.d c.d hpd.1 hpd.2 hcb.2.2.2.1 hcb.2.2.2.2
    simp only [d2]
    linarith
  -- a nearest candidate, with the largest weight among the nearest ones
  obtain ⟨m1, hm1K, hm1min⟩ := Finset.exists_min_image K (d2 x) ⟨c, hcK⟩
  obtain ⟨m, hmK1, hmmax⟩ := Finset.exists_max_image (K.filter (fun m => d2 x m = d2 x m1)) wt
    ⟨m1, Finset.mem_filter.mpr ⟨hm1K, rfl⟩⟩
  have hmK : m ∈ K := (Finset.mem_filter.mp hmK1).1
  have hmd : d2 x m = d2 x m1 := (Finset.mem_filter.mp hmK1).2
  have hmin : ∀ m' ∈ K, d2 x m ≤ d2 x m' := fun m' h => hmd ▸ hm1min m' h
  have htie : ∀ m' ∈ K, d2 x m' = d2 x m → wt m' ≤ wt m :=
    fun m' h e => hmmax m' (Finset.mem_filter.mpr ⟨h, e.trans hmd⟩)
  have hm2 : In2D4 m := ((hmemK m).mp hmK).1
  -- m is within 6 of p in every coordinate
  have hd2m : d2 x m < 36 := lt_of_le_of_lt (hmin c hcK) hd2c
  have hnear : (-6 ≤ m.a - p.a ∧ m.a - p.a ≤ 6) ∧ (-6 ≤ m.b - p.b ∧ m.b - p.b ≤ 6) ∧
      (-6 ≤ m.c - p.c ∧ m.c - p.c ≤ 6) ∧ (-6 ≤ m.d - p.d ∧ m.d - p.d ≤ 6) := by
    simp only [d2] at hd2m
    have ha := sq_lt_36 (by nlinarith [sq_nonneg (x 1 - m.b), sq_nonneg (x 2 - m.c), sq_nonneg (x 3 - m.d)] :
      (x 0 - m.a) ^ 2 < 36)
    have hb := sq_lt_36 (by nlinarith [sq_nonneg (x 0 - m.a), sq_nonneg (x 2 - m.c), sq_nonneg (x 3 - m.d)] :
      (x 1 - m.b) ^ 2 < 36)
    have hc' := sq_lt_36 (by nlinarith [sq_nonneg (x 0 - m.a), sq_nonneg (x 1 - m.b), sq_nonneg (x 3 - m.d)] :
      (x 2 - m.c) ^ 2 < 36)
    have hd := sq_lt_36 (by nlinarith [sq_nonneg (x 0 - m.a), sq_nonneg (x 1 - m.b), sq_nonneg (x 2 - m.c)] :
      (x 3 - m.d) ^ 2 < 36)
    have i1 : (-7 : ℝ) < (m.a - p.a : ℤ) ∧ ((m.a - p.a : ℤ) : ℝ) < 7 := by push_cast; constructor <;> linarith
    have i2 : (-7 : ℝ) < (m.b - p.b : ℤ) ∧ ((m.b - p.b : ℤ) : ℝ) < 7 := by push_cast; constructor <;> linarith
    have i3 : (-7 : ℝ) < (m.c - p.c : ℤ) ∧ ((m.c - p.c : ℤ) : ℝ) < 7 := by push_cast; constructor <;> linarith
    have i4 : (-7 : ℝ) < (m.d - p.d : ℤ) ∧ ((m.d - p.d : ℤ) : ℝ) < 7 := by push_cast; constructor <;> linarith
    have j1 : -7 < m.a - p.a ∧ m.a - p.a < 7 := by exact_mod_cast i1
    have j2 : -7 < m.b - p.b ∧ m.b - p.b < 7 := by exact_mod_cast i2
    have j3 : -7 < m.c - p.c ∧ m.c - p.c < 7 := by exact_mod_cast i3
    have j4 : -7 < m.d - p.d ∧ m.d - p.d < 7 := by exact_mod_cast i4
    omega
  refine ⟨m, hm2, ?_⟩
  intro v hv
  obtain ⟨_, hwt, hvv, hv2, hvb⟩ := V24_facts v hv
  have hmvK : m + v ∈ K := by
    rw [hmemK]
    refine ⟨?_, ?_⟩
    · simp only [In2D4, Pt.add_a, Pt.add_b, Pt.add_c, Pt.add_d] at hm2 hv2 ⊢
      omega
    · simp only [Pt.add_a, Pt.add_b, Pt.add_c, Pt.add_d]
      omega
  have hexp := d2_add x m v
  rw [hvv] at hexp
  push_cast at hexp
  have h1 := hmin (m + v) hmvK
  refine ⟨by linarith, fun hw => ?_⟩
  by_contra hnot
  have heq : dotR (x - toR m) v = 4 := le_antisymm (by linarith) (not_lt.mp hnot)
  have h2 : d2 x (m + v) = d2 x m := by rw [hexp, heq]; ring
  have h3 := htie (m + v) hmvK h2
  rw [wt_add] at h3
  omega

/-- the centre of the cell containing `x` -/
noncomputable def cellR (x : Fin 4 → ℝ) : Pt := Classical.choose (exists_cell x)

theorem cellR_spec (x : Fin 4 → ℝ) : In2D4 (cellR x) ∧ InCellR (x - toR (cellR x)) :=
  Classical.choose_spec (exists_cell x)

noncomputable def colR (x : Fin 4 → ℝ) : Bool × Bool × Bool × Bool := colKey (cellR x)

/-- two points of the cell: every facet form of the difference is less than 8 -/
theorem cell_diff_lt {a b : Fin 4 → ℝ} (ha : InCellR a) (hb : InCellR b) : ∀ v ∈ V24, dotR (b - a) v < 8 := by
  intro v hv
  obtain ⟨hneg, hwt, _⟩ := V24_facts v hv
  have h1 := hb v hv
  have h2 := ha (-v) hneg
  rw [dotR_neg_right, wt_neg] at h2
  rw [dotR_sub]
  rcases lt_or_gt_of_ne hwt with h | h
  · have := h2.2 (by omega)
    linarith [h1.1]
  · have := h1.2 h
    linarith [h2.1]

theorem abs_add_abs_lt_iff (p q k : ℝ) :
    |p| + |q| < k ↔ p + q < k ∧ p - q < k ∧ -p + q < k ∧ -p - q < k := by
  constructor
  · intro h
    have h1 := le_abs_self p
    have h2 := neg_abs_le p
    have h3 := le_abs_self q
    have h4 := neg_abs_le q
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3, h4⟩
    rcases abs_cases p with ⟨hp, _⟩ | ⟨hp, _⟩ <;> rcases abs_cases q with ⟨hq, _⟩ | ⟨hq, _⟩ <;>
      rw [hp, hq] <;> linarith

theorem n4_lt_of {g : Fin 4 → ℝ} (h : ∀ v ∈ V24, dotR g v < 8) : n4 g < 4 := by
  simp only [V24, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true, dotR] at h
  norm_num at h
  simp only [n4, max_lt_iff, abs_add_abs_lt_iff]
  and_intros <;> linarith [h.1]

theorem dot_le_of_n4 {g : Fin 4 → ℝ} (h : n4 g ≤ 4) : ∀ v ∈ V24, dotR g v ≤ 8 := by
  have abs_le4 : ∀ p q : ℝ, |p| + |q| ≤ 4 → p + q ≤ 4 ∧ p - q ≤ 4 ∧ -p + q ≤ 4 ∧ -p - q ≤ 4 := by
    intro p q hpq
    have h1 := le_abs_self p
    have h2 := neg_abs_le p
    have h3 := le_abs_self q
    have h4 := neg_abs_le q
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  simp only [n4, max_le_iff] at h
  obtain ⟨⟨⟨h01, h02⟩, ⟨h03, h12⟩⟩, ⟨h13, h23⟩⟩ := h
  have a01 := abs_le4 _ _ h01
  have a02 := abs_le4 _ _ h02
  have a03 := abs_le4 _ _ h03
  have a12 := abs_le4 _ _ h12
  have a13 := abs_le4 _ _ h13
  have a23 := abs_le4 _ _ h23
  simp only [V24, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true, dotR]
  norm_num
  and_intros <;> linarith

theorem exists_big {l : Pt} (h : ¬ Le l 7) : ∃ v ∈ V24, 16 ≤ dotZ l v := by
  by_contra hcon
  apply h
  simp only [not_exists, not_and, not_le] at hcon
  simp only [V24, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true, dotZ] at hcon
  simp only [Le]
  omega

theorem toR_zero : toR 0 = 0 := by
  funext i
  fin_cases i <;> simp [toR]

theorem colR_proper {x y : Fin 4 → ℝ} (hadj : R4.Adj x y) : colR x ≠ colR y := by
  intro hc
  have h4 : n4 (x - y) = 4 := by
    have h1 : norm24 (x - y) = 1 := hadj
    simp only [norm24] at h1
    linarith
  obtain ⟨hx2, hx1⟩ := cellR_spec x
  obtain ⟨hy2, hy1⟩ := cellR_spec y
  have hl := same_col hy2 hx2 hc.symm
  have e : x - y = (x - toR (cellR x)) - (y - toR (cellR y)) + toR (cellR x - cellR y) := by
    rw [← toR_sub]; abel
  by_cases h0 : cellR x - cellR y = 0
  · have hlt := n4_lt_of (cell_diff_lt hy1 hx1)
    rw [e, h0, toR_zero, add_zero] at h4
    linarith
  · have hbig : ¬ Le (cellR x - cellR y) 7 := lam_big (by simpa using hl) h0
    obtain ⟨v, hv, hv16⟩ := exists_big hbig
    have h8 := dot_le_of_n4 (le_of_eq h4) v hv
    have hlt := cell_diff_lt hx1 hy1 v hv
    rw [e, dotR_add, dotR_toR] at h8
    rw [dotR_sub] at hlt h8
    have hv16' : (16 : ℝ) ≤ (dotZ (cellR x - cellR y) v : ℝ) := by exact_mod_cast hv16
    linarith

/-- **Upper bound in `ℝ⁴`.** -/
theorem R4_colorable_16 : R4.Colorable 16 := by
  have h := (SimpleGraph.Coloring.mk colR (fun {_ _} h => colR_proper h) : R4.Coloring _).colorable
  simpa using h

/-- **Main theorem.** The chromatic number of `ℝ⁴` with the 24-cell norm is 16. -/
theorem R4_chromaticNumber : R4.chromaticNumber = 16 :=
  le_antisymm (by exact_mod_cast SimpleGraph.chromaticNumber_le_iff_colorable.mpr R4_colorable_16)
    R4_chromaticNumber_ge

end Chi16
