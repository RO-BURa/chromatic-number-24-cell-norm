import Chi16.Basic

/-!
# Avoiding sets: classes, cliques and their neighbourhoods

`I : Pt → Prop` is *avoiding* if no two of its points differ by a unit vector of `V'`.
For `x` the list `clsL I x` holds the offsets `g ∈ G0` with `x + g ∈ I` (the class of `x`, relative to `x`).
-/

namespace Chi16

open Classical

/-! ## Enumeration of pairwise compatible sublists -/

/-- All sublists of `l` whose elements are pairwise related by `R` (earlier element on the left). -/
def pwSublists {α : Type} (R : α → α → Bool) : List α → List (List α)
  | [] => [[]]
  | a :: l =>
    let r := pwSublists R l
    r ++ (r.filter (fun s => s.all (R a))).map (a :: ·)

theorem mem_pwSublists {α : Type} {R : α → α → Bool} {l s : List α} (hs : s.Sublist l)
    (hp : s.Pairwise (fun a b => R a b = true)) : s ∈ pwSublists R l := by
  induction hs with
  | slnil => simp [pwSublists]
  | cons a _ ih =>
    simp only [pwSublists, List.mem_append]
    exact Or.inl (ih hp)
  | cons_cons a _ ih =>
    rw [List.pairwise_cons] at hp
    simp only [pwSublists, List.mem_append, List.mem_map, List.mem_filter, List.all_eq_true]
    exact Or.inr ⟨_, ⟨ih hp.2, hp.1⟩, rfl⟩

theorem pairwise_of_forall {α : Type} {R : α → α → Prop} {l : List α} (h : ∀ a ∈ l, ∀ b ∈ l, R a b) :
    l.Pairwise R := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons a l ih =>
    rw [List.pairwise_cons]
    exact ⟨fun b hb => h a (by simp) b (by simp [hb]),
      ih (fun x hx y hy => h x (by simp [hx]) y (by simp [hy]))⟩

/-- compatibility of two offsets: their difference is zero or a generator -/
def compat (g h : Pt) : Bool := decide (Gen0 (g - h))

/-- all cliques inside `G0` (as sublists of `G0`) -/
def cl : List (List Pt) := pwSublists compat G0

/-- the tetrahedra through 0 -/
def T0 : List (List Pt) := cl.filter (fun P => decide ((0 : Pt) ∈ P ∧ P.length = 4))

/-- closed neighbourhood of a pattern -/
def nbL (P : List Pt) : List Pt := P.flatMap (fun p => G0.map (p + ·))

def nbSize : ℕ → ℕ
  | 1 => 25
  | 2 => 40
  | 3 => 51
  | 4 => 60
  | _ => 0

/-- the finite check behind `cl_facts`, as a Boolean computation -/
def clOK : Bool := cl.all (fun P => !(P.contains 0) ||
  (decide (1 ≤ P.length) && decide (P.length ≤ 4) && (nbL P).dedup.length == nbSize P.length))

set_option maxRecDepth 1000000 in
theorem clOK_true : clOK = true := by decide +kernel

/-- (L2) cliques through 0 have 1 to 4 points and closed neighbourhoods of 25, 40, 51, 60 points. -/
theorem cl_facts : ∀ P ∈ cl, (0 : Pt) ∈ P →
    (1 ≤ P.length ∧ P.length ≤ 4 ∧ (nbL P).toFinset.card = nbSize P.length) := by
  intro P hP h0
  have h := clOK_true
  simp only [clOK, List.all_eq_true] at h
  have h1 := h P hP
  have hc : P.contains 0 = true := by simpa using h0
  simp only [hc, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h1
  exact ⟨h1.1.1, h1.1.2, by rw [List.card_toFinset]; exact h1.2⟩

theorem T0_length : T0.length = 96 := by decide +kernel

theorem mem_nbL {P : List Pt} {d : Pt} : d ∈ nbL P ↔ ∃ g ∈ P, Gen0 (d - g) := by
  simp only [nbL, List.mem_flatMap, List.mem_map, mem_G0]
  constructor
  · rintro ⟨g, hg, h, hh, rfl⟩
    exact ⟨g, hg, by rwa [add_sub_cancel_left]⟩
  · rintro ⟨g, hg, h⟩
    exact ⟨g, hg, d - g, h, by abel⟩

/-! ## Avoiding sets -/

/-- no two points of `I` differ by a unit vector of `V'` -/
def Avoid (I : Pt → Prop) : Prop := ∀ x y, I x → I y → ¬ UnitV (y - x)

/-- offsets of the class of `x` -/
noncomputable def clsL (I : Pt → Prop) (x : Pt) : List Pt := G0.filter (fun g => decide (I (x + g)))

/-- `x` lies in a tetrahedral class -/
def Tet (I : Pt → Prop) (x : Pt) : Prop := I x ∧ (clsL I x).length = 4

/-- `q` lies in the closed neighbourhood of the class of `x` -/
def NbC (I : Pt → Prop) (q x : Pt) : Prop := ∃ g ∈ clsL I x, Gen0 (q - (x + g))

/-- `q` lies in the closed neighbourhood of a tetrahedral class -/
def Cov (I : Pt → Prop) (q : Pt) : Prop := ∃ x, Tet I x ∧ NbC I q x

variable {I : Pt → Prop}

theorem mem_clsL {x g : Pt} : g ∈ clsL I x ↔ Gen0 g ∧ I (x + g) := by
  simp [clsL, mem_G0]

theorem clsL_nodup (x : Pt) : (clsL I x).Nodup := G0_nodup.filter _

theorem zero_mem_clsL {x : Pt} (hx : I x) : (0 : Pt) ∈ clsL I x :=
  mem_clsL.2 ⟨gen0_zero, by simpa using hx⟩

/-- two points of an avoiding set whose difference is a sum of two generators-or-zero are in the same class -/
theorem Avoid.gen0_of_add (hI : Avoid I) {x y u v : Pt} (hx : I x) (hy : I y) (hu : Gen0 u) (hv : Gen0 v)
    (h : y - x = u + v) : Gen0 (y - x) := by
  rcases gen0_add hu hv with h1 | h1
  · rwa [h]
  · exact absurd (h ▸ h1) (hI x y hx hy)

theorem Avoid.trans (hI : Avoid I) {x y z : Pt} (hx : I x) (hz : I z)
    (h1 : Gen0 (y - x)) (h2 : Gen0 (z - y)) : Gen0 (z - x) :=
  hI.gen0_of_add hx hz h2 h1 (by abel)

theorem Avoid.symm_gen0 {x y : Pt} (h : Gen0 (y - x)) : Gen0 (x - y) := by
  have := gen0_neg h
  rwa [neg_sub] at this

/-- the class pattern is one of the enumerated cliques -/
theorem Avoid.clsL_mem_cl (hI : Avoid I) (x : Pt) : clsL I x ∈ cl := by
  refine mem_pwSublists List.filter_sublist (pairwise_of_forall ?_)
  intro g hg h hh
  rw [mem_clsL] at hg hh
  simp only [compat, decide_eq_true_eq]
  have := hI.gen0_of_add hh.2 hg.2 hg.1 (gen0_neg hh.1) (by abel)
  rwa [add_sub_add_left_eq_sub] at this

theorem Avoid.cls_facts (hI : Avoid I) {x : Pt} (hx : I x) :
    1 ≤ (clsL I x).length ∧ (clsL I x).length ≤ 4 ∧
      (nbL (clsL I x)).toFinset.card = nbSize (clsL I x).length :=
  cl_facts _ (hI.clsL_mem_cl x) (zero_mem_clsL hx)

/-- classmates have classes of the same size (one direction) -/
theorem Avoid.cls_length_le (hI : Avoid I) {x y : Pt} (hx : I x) (h : Gen0 (y - x)) :
    (clsL I y).length ≤ (clsL I x).length := by
  have hmap : ((clsL I y).map (· + (y - x))).Nodup :=
    (clsL_nodup y).map (fun a b hab => by simpa using hab)
  have hsub : (clsL I y).map (· + (y - x)) ⊆ clsL I x := by
    intro w hw
    rw [List.mem_map] at hw
    obtain ⟨g, hg, rfl⟩ := hw
    rw [mem_clsL] at hg ⊢
    have e : x + (g + (y - x)) = y + g := by abel
    refine ⟨?_, by rw [e]; exact hg.2⟩
    have := hI.gen0_of_add hx hg.2 hg.1 h (by abel : y + g - x = g + (y - x))
    rwa [show y + g - x = g + (y - x) by abel] at this
  have := (List.subperm_of_subset hmap hsub).length_le
  simpa using this

theorem Avoid.cls_length_eq (hI : Avoid I) {x y : Pt} (hx : I x) (hy : I y) (h : Gen0 (y - x)) :
    (clsL I y).length = (clsL I x).length :=
  le_antisymm (hI.cls_length_le hx h) (hI.cls_length_le hy (Avoid.symm_gen0 h))

/-- a classmate of a tetrahedral point is a tetrahedral point -/
theorem Avoid.tet_classmate (hI : Avoid I) {x g : Pt} (hx : Tet I x) (hg : g ∈ clsL I x) : Tet I (x + g) := by
  rw [mem_clsL] at hg
  refine ⟨hg.2, ?_⟩
  rw [hI.cls_length_eq hx.1 hg.2 (by simpa using hg.1)]
  exact hx.2

/-- if `q` is in the closed neighbourhoods of the classes of `x` and of `x'`, these are the same class -/
theorem Avoid.nbc_same (hI : Avoid I) {q x x' : Pt} (hx : I x) (hx' : I x') (h : NbC I q x) (h' : NbC I q x') :
    Gen0 (x' - x) := by
  obtain ⟨g, hg, hq⟩ := h
  obtain ⟨g', hg', hq'⟩ := h'
  rw [mem_clsL] at hg hg'
  -- the two class members adjacent to q are classmates
  have h1 : Gen0 (x' + g' - (x + g)) :=
    hI.gen0_of_add hg.2 hg'.2 hq (gen0_neg hq') (by abel)
  -- x ~ x+g ~ x'+g' ~ x'
  have h2 : Gen0 (x' + g' - x) := hI.trans hx hg'.2 (by simpa using hg.1) h1
  exact hI.trans hx hx' h2 (by simpa using gen0_neg hg'.1)

end Chi16
