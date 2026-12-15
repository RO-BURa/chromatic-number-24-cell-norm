import Chi16.Lower

/-!
# A proper colouring of the lattice with 16 colours

`Gz` joins two integer points when the norm of their difference is exactly 1 (`4N = 4`), for every integer difference
(not only those in `V'`).  The colouring is the classical one: every point `x` lies in exactly one half-open half-size
cell `μ + C`, `μ ∈ 2·D4`, and the colour of `x` is the class of `μ` modulo `4·D4`.
-/

namespace Chi16

/-- the half-open half-size cell: `|g_i| + |g_j| ≤ 2`, strict for the forms `g_i + g_j` and `g_i - g_j` (`i < j`) -/
def InCell (g : Pt) : Prop :=
  (g.a + g.b < 2 ∧ g.a - g.b < 2 ∧ -g.a + g.b ≤ 2 ∧ -g.a - g.b ≤ 2) ∧
  (g.a + g.c < 2 ∧ g.a - g.c < 2 ∧ -g.a + g.c ≤ 2 ∧ -g.a - g.c ≤ 2) ∧
  (g.a + g.d < 2 ∧ g.a - g.d < 2 ∧ -g.a + g.d ≤ 2 ∧ -g.a - g.d ≤ 2) ∧
  (g.b + g.c < 2 ∧ g.b - g.c < 2 ∧ -g.b + g.c ≤ 2 ∧ -g.b - g.c ≤ 2) ∧
  (g.b + g.d < 2 ∧ g.b - g.d < 2 ∧ -g.b + g.d ≤ 2 ∧ -g.b - g.d ≤ 2) ∧
  (g.c + g.d < 2 ∧ g.c - g.d < 2 ∧ -g.c + g.d ≤ 2 ∧ -g.c - g.d ≤ 2)

instance (g : Pt) : Decidable (InCell g) := by unfold InCell; infer_instance

/-- membership in the lattice `2·D4` -/
def In2D4 (m : Pt) : Prop :=
  m.a % 2 = 0 ∧ m.b % 2 = 0 ∧ m.c % 2 = 0 ∧ m.d % 2 = 0 ∧ (m.a + m.b + m.c + m.d) % 4 = 0

instance (m : Pt) : Decidable (In2D4 m) := by unfold In2D4; infer_instance

/-- candidates for `x - μ` -/
def cands : List Pt :=
  ([-2, -1, 0, 1, 2] : List ℤ).flatMap fun a => ([-2, -1, 0, 1, 2] : List ℤ).flatMap fun b =>
    ([-2, -1, 0, 1, 2] : List ℤ).flatMap fun c => ([-2, -1, 0, 1, 2] : List ℤ).map fun d => ⟨a, b, c, d⟩

/-- the offset `x - μ` for a point with coordinates `r` modulo 4 -/
def gOf (r : Pt) : Pt := (cands.find? (fun g => decide (InCell g ∧ In2D4 (r - g)))).getD 0

/-- residues modulo 4 -/
def res4 : List Pt :=
  ([0, 1, 2, 3] : List ℤ).flatMap fun a => ([0, 1, 2, 3] : List ℤ).flatMap fun b =>
    ([0, 1, 2, 3] : List ℤ).flatMap fun c => ([0, 1, 2, 3] : List ℤ).map fun d => ⟨a, b, c, d⟩

def gOfOK : Bool := res4.all (fun r => decide (InCell (gOf r) ∧ In2D4 (r - gOf r)))

set_option maxRecDepth 1000000 in
theorem gOfOK_true : gOfOK = true := by decide +kernel

def mod4 (x : Pt) : Pt := ⟨x.a % 4, x.b % 4, x.c % 4, x.d % 4⟩

theorem mod4_mem (x : Pt) : mod4 x ∈ res4 := by
  have m : ∀ z : ℤ, z % 4 ∈ ([0, 1, 2, 3] : List ℤ) := by
    intro z; simp; omega
  simp only [res4, mod4, List.mem_flatMap, List.mem_map]
  exact ⟨_, m x.a, _, m x.b, _, m x.c, _, m x.d, rfl⟩

/-- the centre of the cell containing `x` -/
def cellPt (x : Pt) : Pt := x - gOf (mod4 x)

theorem cellPt_spec (x : Pt) : InCell (x - cellPt x) ∧ In2D4 (cellPt x) := by
  have h := gOfOK_true
  simp only [gOfOK, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h (mod4 x) (mod4_mem x)
  refine ⟨by simpa [cellPt] using h1, ?_⟩
  show In2D4 (x - gOf (mod4 x))
  generalize gOf (mod4 x) = g at h2 ⊢
  simp only [In2D4, mod4, Pt.sub_a, Pt.sub_b, Pt.sub_c, Pt.sub_d] at h2 ⊢
  omega

/-- the colour of a point of `2·D4`: its class modulo `4·D4`, as four bits -/
def colKey (m : Pt) : Bool × Bool × Bool × Bool :=
  (decide (m.a % 4 = 0), decide (m.b % 4 = 0), decide (m.c % 4 = 0), decide ((m.a + m.b + m.c + m.d) % 8 = 0))

def col (x : Pt) : Bool × Bool × Bool × Bool := colKey (cellPt x)

/-- two points of `2·D4` with the same colour differ by an element of `4·D4` -/
theorem same_col {m m' : Pt} (hm : In2D4 m) (hm' : In2D4 m') (h : colKey m = colKey m') :
    (m'.a - m.a) % 4 = 0 ∧ (m'.b - m.b) % 4 = 0 ∧ (m'.c - m.c) % 4 = 0 ∧ (m'.d - m.d) % 4 = 0 ∧
      (m'.a - m.a + (m'.b - m.b) + (m'.c - m.c) + (m'.d - m.d)) % 8 = 0 := by
  simp only [In2D4] at hm hm'
  simp only [colKey, Prod.mk.injEq, decide_eq_decide] at h
  obtain ⟨ha, hb, hc, hs⟩ := h
  have e1 : (m'.a - m.a) % 4 = 0 := by omega
  have e2 : (m'.b - m.b) % 4 = 0 := by omega
  have e3 : (m'.c - m.c) % 4 = 0 := by omega
  have e5 : (m'.a - m.a + (m'.b - m.b) + (m'.c - m.c) + (m'.d - m.d)) % 8 = 0 := by omega
  exact ⟨e1, e2, e3, by omega, e5⟩

/-- a nonzero element of `4·D4` has norm at least 2 -/
theorem lam_big {l : Pt} (h4 : l.a % 4 = 0 ∧ l.b % 4 = 0 ∧ l.c % 4 = 0 ∧ l.d % 4 = 0 ∧
    (l.a + l.b + l.c + l.d) % 8 = 0) (hne : l ≠ 0) : ¬ Le l 7 := by
  intro hle
  apply hne
  have hc := hle.coords
  simp only [Le] at hle
  have ha : l.a = -4 ∨ l.a = 0 ∨ l.a = 4 := by omega
  have hb : l.b = -4 ∨ l.b = 0 ∨ l.b = 4 := by omega
  have hc' : l.c = -4 ∨ l.c = 0 ∨ l.c = 4 := by omega
  have hd : l.d = -4 ∨ l.d = 0 ∨ l.d = 4 := by omega
  ext <;> simp only [Pt.zero_a, Pt.zero_b, Pt.zero_c, Pt.zero_d] <;>
    rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb <;> rcases hc' with hc' | hc' | hc' <;>
    rcases hd with hd | hd | hd <;> omega

/-- the unit-distance graph of the 24-cell norm on all integer points -/
def Gz : SimpleGraph Pt where
  Adj x y := Le (y - x) 4 ∧ ¬ Le (y - x) 3
  symm := ⟨fun x y h => by
    rw [← neg_sub, le_neg_iff, le_neg_iff] at h
    exact h⟩
  loopless := ⟨fun x h => by
    rw [sub_self] at h
    exact h.2 (by decide)⟩

theorem cell_diff_le {a b : Pt} (ha : InCell a) (hb : InCell b) : Le (b - a) 3 := by
  simp only [InCell] at ha hb
  simp only [Le, Pt.sub_a, Pt.sub_b, Pt.sub_c, Pt.sub_d]
  omega

/-- points of different cells with the same colour are at distance more than 1 -/
theorem far_of_ne {a b l : Pt} (ha : InCell a) (hb : InCell b) (hl : ¬ Le l 7) : ¬ Le (b - a + l) 4 := by
  intro h
  apply hl
  simp only [InCell] at ha hb
  simp only [Le, Pt.sub_a, Pt.sub_b, Pt.sub_c, Pt.sub_d, Pt.add_a, Pt.add_b, Pt.add_c, Pt.add_d] at h ⊢
  omega

theorem col_proper {x y : Pt} (hadj : Gz.Adj x y) : col x ≠ col y := by
  intro hc
  have hadj' : Le (y - x) 4 ∧ ¬ Le (y - x) 3 := hadj
  obtain ⟨hx1, hx2⟩ := cellPt_spec x
  obtain ⟨hy1, hy2⟩ := cellPt_spec y
  have hl := same_col hx2 hy2 hc
  have e : y - x = (y - cellPt y) - (x - cellPt x) + (cellPt y - cellPt x) := by abel
  by_cases h0 : cellPt y - cellPt x = 0
  · rw [e, h0, add_zero] at hadj'
    exact hadj'.2 (cell_diff_le hx1 hy1)
  · have hbig : ¬ Le (cellPt y - cellPt x) 7 := lam_big (by simpa using hl) h0
    rw [e] at hadj'
    exact far_of_ne hx1 hy1 hbig hadj'.1

theorem Gz_colorable_16 : Gz.Colorable 16 := by
  have h := (SimpleGraph.Coloring.mk col (fun {_ _} h => col_proper h) : Gz.Coloring _).colorable
  simpa using h

end Chi16
