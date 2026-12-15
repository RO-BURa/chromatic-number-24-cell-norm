import Chi16.Structure
import Std.Data.HashMap

/-!
# A small clause-proof checker

Variables are `y v` ("the point `v` lies in a tetrahedral class") and `t v i` ("the tetrahedron `v + T0[i]` consists of
tetrahedral points").  A certificate is a list of steps: original clauses, given by a description that is validated by
computation, and derived clauses, each with a list of hints.  A derived clause is accepted when unit propagation along
its hints, started from the negation of the clause, reaches a conflict (reverse unit propagation).
-/

namespace Chi16

inductive Var where
  | y (v : Pt)
  | t (v : Pt) (i : ℕ)
deriving DecidableEq, Hashable, Repr

abbrev Lit := Var × Bool
abbrev Clause := List Lit

def litTrue (σ : Var → Bool) (l : Lit) : Bool := σ l.1 == l.2
def clauseTrue (σ : Var → Bool) (c : Clause) : Bool := c.any (litTrue σ)

abbrev PAssign := Std.HashMap Var Bool

/-- the partial assignment making every literal of `c` false -/
def assume (c : Clause) : PAssign := c.foldl (fun α l => α.insert l.1 (!l.2)) ∅

def falsified (α : PAssign) (l : Lit) : Bool := α[l.1]? == some (!l.2)

/-- unit propagation along the hints; `true` when a conflict is reached -/
def propagate (db : Array Clause) : List ℕ → PAssign → Bool
  | [], _ => false
  | h :: hs, α =>
    match db[h]? with
    | none => false
    | some c =>
      match c.filter (fun l => !falsified α l) with
      | [] => true
      | l :: rest => if rest.all (· == l) then propagate db hs (α.insert l.1 l.2) else false

def checkRup (db : Array Clause) (c : Clause) (hs : List ℕ) : Bool := propagate db hs (assume c)

/-- `σ` agrees with the partial assignment -/
def Agrees (σ : Var → Bool) (α : PAssign) : Prop := ∀ v b, α[v]? = some b → σ v = b

theorem agrees_empty (σ : Var → Bool) : Agrees σ (∅ : PAssign) := by
  intro v b h; simp at h

theorem Agrees.insert {σ : Var → Bool} {α : PAssign} (h : Agrees σ α) {v : Var} {b : Bool} (hv : σ v = b) :
    Agrees σ (α.insert v b) := by
  intro w c hw
  rw [Std.HashMap.getElem?_insert] at hw
  by_cases e : v == w
  · simp only [e, ite_true, Option.some.injEq] at hw
    have : v = w := by simpa using e
    rw [← this, hv, hw]
  · simp only [e] at hw
    exact h w c (by simpa using hw)

theorem agrees_foldl {σ : Var → Bool} (c : Clause) (α : PAssign) (h : Agrees σ α)
    (hc : ∀ l ∈ c, litTrue σ l = false) : Agrees σ (c.foldl (fun α l => α.insert l.1 (!l.2)) α) := by
  induction c generalizing α with
  | nil => simpa using h
  | cons l c ih =>
    simp only [List.foldl_cons]
    refine ih _ (h.insert ?_) (fun l' hl' => hc l' (by simp [hl']))
    have := hc l (by simp)
    simp only [litTrue, beq_eq_false_iff_ne, ne_eq] at this
    cases hσ : σ l.1 <;> cases hl : l.2 <;> simp_all

theorem propagate_sound {σ : Var → Bool} {db : Array Clause}
    (hdb : ∀ (i : ℕ) (c : Clause), db[i]? = some c → clauseTrue σ c = true) :
    ∀ (hs : List ℕ) (α : PAssign), Agrees σ α → propagate db hs α = false := by
  intro hs
  induction hs with
  | nil => intro α _; rfl
  | cons h hs ih =>
    intro α hα
    simp only [propagate]
    cases hc : db[h]? with
    | none => rfl
    | some c =>
      simp only
      -- some literal of c is true under σ, hence not falsified by α
      have htrue := hdb h c hc
      simp only [clauseTrue, List.any_eq_true] at htrue
      obtain ⟨l, hl, hlt⟩ := htrue
      have hnf : falsified α l = false := by
        by_contra hf
        have hf' : α[l.1]? = some (!l.2) := by simpa [falsified] using hf
        have := hα _ _ hf'
        simp only [litTrue, beq_iff_eq] at hlt
        rw [hlt] at this
        cases hl2 : l.2 <;> simp [hl2] at this
      have hmem : l ∈ c.filter (fun l => !falsified α l) := by
        simp [List.mem_filter, hl, hnf]
      cases hfl : c.filter (fun l => !falsified α l) with
      | nil => rw [hfl] at hmem; simp at hmem
      | cons l0 rest =>
        simp only
        split
        · rename_i hall
          apply ih
          apply hα.insert
          rw [hfl] at hmem
          have hl0 : l = l0 := by
            rcases List.mem_cons.mp hmem with h1 | h1
            · exact h1
            · have := (List.all_eq_true.mp hall) l h1
              simpa using this
          simp only [litTrue, beq_iff_eq] at hlt
          rw [← hl0]; exact hlt
        · rfl

theorem checkRup_sound {σ : Var → Bool} {db : Array Clause}
    (hdb : ∀ (i : ℕ) (c : Clause), db[i]? = some c → clauseTrue σ c = true) {c : Clause} {hs : List ℕ}
    (h : checkRup db c hs = true) : clauseTrue σ c = true := by
  by_contra hc
  have hc' : ∀ l ∈ c, litTrue σ l = false := by
    intro l hl
    by_contra hl'
    exact hc (by simp only [clauseTrue, List.any_eq_true]; exact ⟨l, hl, by simpa using hl'⟩)
  have := propagate_sound hdb hs (assume c) (agrees_foldl c ∅ (agrees_empty σ) hc')
  simp only [checkRup] at h
  rw [this] at h
  exact absurd h (by simp)

/-! ## Original clauses -/

inductive Desc where
  | unit (p : Pt)
  | conf (u v : Pt)
  | cover (d : Pt)
  | tetimp (v : Pt) (i : ℕ) (p : Pt)
  | ptimp (v : Pt)
deriving Repr

inductive Step where
  | orig (d : Desc)
  | rup (c : Clause) (hs : List ℕ)
deriving Repr

/-- the `i`-th tetrahedron pattern (empty if `i` is out of range) -/
def tetPat (i : ℕ) : List Pt := T0.getD i []

def clauseOf : Desc → Clause
  | .unit p => [(.y p, true)]
  | .conf u v => [(.y u, false), (.y v, false)]
  | .cover d => G0.map (fun g => (.y (d + g), true))
  | .tetimp v i p => [(.t v i, false), (.y (v + p), true)]
  | .ptimp v => (.y v, false) :: (List.range T0.length).map (fun i => (.t v i, true))

/-- which descriptions are allowed, for the instance with tetrahedron pattern `P` at the origin -/
def validDesc (P : List Pt) : Desc → Bool
  | .unit p => decide (p ∈ P)
  | .conf u v => decide (UnitV (v - u))
  | .cover d => P.any (fun p => decide (Par (d - p) ∧ Le (d - p) 6))
  | .tetimp _ i p => decide (p ∈ tetPat i)
  | .ptimp _ => true

def run (P : List Pt) : List Step → Array Clause → Bool
  | [], _ => false
  | .orig d :: ss, db => validDesc P d && run P ss (db.push (clauseOf d))
  | .rup c hs :: ss, db => checkRup db c hs && (c.isEmpty || run P ss (db.push c))

def check (P : List Pt) (steps : List Step) : Bool := run P steps #[]

theorem run_sound {P : List Pt} {σ : Var → Bool}
    (hσ : ∀ d, validDesc P d = true → clauseTrue σ (clauseOf d) = true) :
    ∀ (steps : List Step) (db : Array Clause),
      (∀ (i : ℕ) (c : Clause), db[i]? = some c → clauseTrue σ c = true) →
      run P steps db = false := by
  intro steps
  induction steps with
  | nil => intro db _; rfl
  | cons s ss ih =>
    intro db hdb
    have hpush : ∀ c, clauseTrue σ c = true →
        ∀ (i : ℕ) (c' : Clause), (db.push c)[i]? = some c' → clauseTrue σ c' = true := by
      intro c hc i c' hi
      rw [Array.getElem?_push] at hi
      split at hi
      · simp only [Option.some.injEq] at hi; rw [← hi]; exact hc
      · exact hdb i c' hi
    cases s with
    | orig d =>
      simp only [run]
      by_cases hv : validDesc P d = true
      · rw [hv, Bool.true_and]
        exact ih _ (hpush _ (hσ d hv))
      · simp [hv]
    | rup c hs =>
      simp only [run]
      by_cases hr : checkRup db c hs = true
      · have hc := checkRup_sound hdb hr
        rw [hr, Bool.true_and]
        have hne : c.isEmpty = false := by
          cases c with
          | nil => simp [clauseTrue] at hc
          | cons _ _ => rfl
        rw [hne, Bool.false_or]
        exact ih _ (hpush _ hc)
      · simp [hr]

/-- If the certificate checks, no assignment satisfies all allowed original clauses. -/
theorem check_sound {P : List Pt} {steps : List Step} (h : check P steps = true) (σ : Var → Bool)
    (hσ : ∀ d, validDesc P d = true → clauseTrue σ (clauseOf d) = true) : False := by
  have := run_sound hσ steps #[] (by intro i c hi; simp at hi)
  simp only [check] at h
  rw [this] at h
  exact absurd h (by simp)

/-! ## Reading a certificate from text -/

def mkVar (k a b c d i : ℤ) : Var := if k = 0 then .y ⟨a, b, c, d⟩ else .t ⟨a, b, c, d⟩ i.toNat

/-- read `n` literals (7 numbers each) -/
def takeLits : ℕ → List ℤ → List Lit × List ℤ
  | 0, r => ([], r)
  | n + 1, s :: k :: a :: b :: c :: d :: i :: r =>
    let (ls, r') := takeLits n r
    ((mkVar k a b c d i, decide (s = 1)) :: ls, r')
  | _ + 1, _ => ([], [])

/-- decode the list of numbers into steps; `fuel` bounds the number of steps -/
def parseSteps : ℕ → List ℤ → List Step
  | 0, _ => []
  | fuel + 1, 1 :: a :: b :: c :: d :: r => .orig (.unit ⟨a, b, c, d⟩) :: parseSteps fuel r
  | fuel + 1, 2 :: a :: b :: c :: d :: a' :: b' :: c' :: d' :: r =>
    .orig (.conf ⟨a, b, c, d⟩ ⟨a', b', c', d'⟩) :: parseSteps fuel r
  | fuel + 1, 3 :: a :: b :: c :: d :: r => .orig (.cover ⟨a, b, c, d⟩) :: parseSteps fuel r
  | fuel + 1, 4 :: a :: b :: c :: d :: i :: a' :: b' :: c' :: d' :: r =>
    .orig (.tetimp ⟨a, b, c, d⟩ i.toNat ⟨a', b', c', d'⟩) :: parseSteps fuel r
  | fuel + 1, 5 :: a :: b :: c :: d :: r => .orig (.ptimp ⟨a, b, c, d⟩) :: parseSteps fuel r
  | fuel + 1, 6 :: n :: r =>
    let (ls, r1) := takeLits n.toNat r
    match r1 with
    | m :: r2 => .rup ls ((r2.take m.toNat).map Int.toNat) :: parseSteps fuel (r2.drop m.toNat)
    | [] => []
  | _ + 1, _ => []

/-- state of the tokenizer: numbers read so far (reversed) and the number being read (sign, digits) -/
structure TokState where
  acc : List ℤ
  cur : Option (Bool × ℕ)

def TokState.flush (st : TokState) : List ℤ :=
  match st.cur with
  | none => st.acc
  | some (neg, n) => (if neg then -(n : ℤ) else (n : ℤ)) :: st.acc

def tokStep (st : TokState) (ch : Char) : TokState :=
  if ch.isDigit then
    match st.cur with
    | none => ⟨st.acc, some (false, ch.toNat - 48)⟩
    | some (neg, n) => ⟨st.acc, some (neg, 10 * n + (ch.toNat - 48))⟩
  else if ch = '-' then ⟨st.flush, some (true, 0)⟩
  else ⟨st.flush, none⟩

/-- the integers written in a text (separated by anything that is not a digit or a minus sign) -/
def parseInts (s : String) : List ℤ := ((s.toList.foldl tokStep ⟨[], none⟩).flush).reverse

def parseCert (s : String) : List Step :=
  let nums := parseInts s
  parseSteps nums.length nums

end Chi16
