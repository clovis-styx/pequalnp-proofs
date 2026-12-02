import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_128003__k12
open PEqualNP.CircuitLowerBounds

abbrev Sig := BitVec 64
abbrev Row := Fin 64
def zero : Sig := 0
def one : Sig := BitVec.allOnes 64
def neg (a : Sig) : Sig := ~~~a
def bin (d : Nat) (a b : Sig) : Sig :=
  if d = 0 then a &&& b else if d = 1 then a ||| b else if d = 2 then a &&& ~~~b else ~~~a &&& b
def proper (a : Sig) : Prop := a ≠ zero ∧ a ≠ one
def allowed (u : Bool) (d : Nat) : Prop := d < 2 ∨ (u = true ∧ d < 4)
def flipOp (d : Nat) : Nat := if d = 2 then 3 else if d = 3 then 2 else d

theorem allowed_four {u d} (h : allowed u d) : d = 0 ∨ d = 1 ∨ (u = true ∧ d = 2) ∨ (u = true ∧ d = 3) := by
  rcases h with h | ⟨h, j⟩
  · omega
  · have : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
    rcases this with h1 | h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl ⟨h, h1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h, h1⟩))

theorem bin_flip {u d} (h : allowed u d) (a b : Sig) : bin d a b = bin (flipOp d) b a := by
  rcases allowed_four h with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp [bin, flipOp, BitVec.and_comm, BitVec.or_comm]

theorem flip_flip {u d} (h : allowed u d) : allowed u (flipOp d) ∧ flipOp (flipOp d) = d := by
  rcases allowed_four h with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
  all_goals simp_all [flipOp, allowed]

def Live (u : Bool) (target : Sig) : Nat → Finset Sig → Prop
  | 0, S => S = {target} ∧ proper target
  | k + 1, S => ∃ (U : Finset Sig) (a b : Sig) (d : Nat), allowed u d ∧ S = insert a (insert b U) ∧
      proper a ∧ proper b ∧ a ≠ b ∧
      bin d a b ∉ insert a (insert b U) ∧ Live u target k (insert (bin d a b) U)

theorem Live.stop {u} {target : Sig} (hp : proper target) : Live u target 0 {target} := ⟨rfl, hp⟩

theorem Live.binary {u} {target : Sig} {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
    (ha : proper a) (hb : proper b) (hab : a ≠ b)
    (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)) :
    Live u target (k + 1) (insert a (insert b U)) :=
  ⟨U, a, b, d, hd, rfl, ha, hb, hab, hfresh, tail⟩

theorem Live.ind {u} {target : Sig} {motive : ∀ (k : Nat) (S : Finset Sig), Live u target k S → Prop}
    (stop : ∀ (hp : proper target), motive 0 {target} (Live.stop hp))
    (binary : ∀ {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
      (ha : proper a) (hb : proper b) (hab : a ≠ b)
      (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)),
      motive k (insert (bin d a b) U) tail →
      motive (k + 1) (insert a (insert b U)) (Live.binary hd ha hb hab hfresh tail))
    {k : Nat} {S : Finset Sig} (h : Live u target k S) : motive k S h := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl, hp⟩ := h
    exact stop hp
  | succ k ih =>
    obtain ⟨U, a, b, d, hd, rfl, ha, hb, hab, hf, tail⟩ := h
    exact binary hd ha hb hab hf tail (ih tail)

private lemma live_proper {u target k S} (h : Live u target k S) : ∀ a ∈ S, proper a := by
  induction h using Live.ind with
  | stop hp => simpa using hp
  | binary hd ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha, hb, fun a h => ih a (Finset.mem_insert_of_mem h)⟩

private lemma live_size {u target k S} (h : Live u target k S) : S.card ≤ k + 1 := by
  induction h using Live.ind with
  | stop hp => simp
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have hu : bin d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    omega

def bit (i : Row) (a : Sig) : Bool := a.getLsbD i.val
private lemma bit_zero (i) : bit i zero = false := by simp [bit, zero]
private lemma bit_one (i) : bit i one = true := by unfold bit one; rw [BitVec.getLsbD_allOnes]; simp
private lemma bit_neg (i) (a : Sig) : bit i (neg a) = !(bit i a) := by simp [bit, neg, i.isLt]
private lemma bit_bin (i d) (a b : Sig) : bit i (bin d a b) =
    (if d = 0 then bit i a && bit i b else if d = 1 then bit i a || bit i b else
      if d = 2 then bit i a && !(bit i b) else !(bit i a) && bit i b) := by
  unfold bin
  split_ifs <;> simp [bit]
theorem bit_ext {a b : Sig} (h : ∀ i, bit i a = bit i b) : a = b :=
  BitVec.eq_of_getLsbD_eq fun j hj => h ⟨j, hj⟩

def nrm (u : Bool) (a : Sig) : Sig := if u && bit 0 a then neg a else a
theorem nrm_false (a : Sig) : nrm false a = a := rfl
theorem nrm_bit (a : Sig) : bit 0 (nrm true a) = false := by
  cases h : bit 0 a <;> simp [nrm, h, bit_neg]
theorem nrm_id {u} {a : Sig} (h : bit 0 a = false) : nrm u a = a := by simp [nrm, h]
theorem neg_neg' (a : Sig) : neg (neg a) = a := by simp [neg]
theorem nrm_neg (a : Sig) : nrm true (neg a) = nrm true a := by
  cases h : bit 0 a <;> simp [nrm, h, bit_neg, neg_neg']
theorem proper_neg {a : Sig} (h : proper (neg a)) : proper a := by
  refine ⟨?_, ?_⟩
  · rintro rfl; exact h.2 (by simp [neg, zero, one])
  · rintro rfl; exact h.1 (by simp [neg, zero, one])
theorem proper_nrm {u} {a : Sig} (h : proper (nrm u a)) : proper a := by
  unfold nrm at h
  split at h
  · exact proper_neg h
  · exact h

def prime (d : Bool) (a b : Sig) := if d then a ||| b else a &&& b
theorem bit_prime (i) (d : Bool) (a b : Sig) : bit i (prime d a b) =
    (if d then bit i a || bit i b else bit i a && bit i b) := by cases d <;> simp [prime, bit]
theorem nrm_prime (d : Bool) (a b : Sig) :
    ∃ e, e < 4 ∧ nrm true (prime d a b) = bin e (nrm true a) (nrm true b) := by
  refine ⟨if d then (if bit 0 a then (if bit 0 b then 0 else 2) else (if bit 0 b then 3 else 1))
    else (if bit 0 a then (if bit 0 b then 1 else 3) else (if bit 0 b then 2 else 0)), ?_, ?_⟩
  · split_ifs <;> omega
  · apply bit_ext
    intro i
    cases d <;> cases ha : bit 0 a <;> cases hb : bit 0 b <;>
      simp only [nrm, bit_prime, ha, hb, bit_bin, bit_neg, Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false, Bool.false_or,
        Bool.or_false, Bool.true_or, Bool.or_true, Bool.false_eq_true, ite_true, ite_false] <;>
      cases hx : bit i a <;> cases hy : bit i b <;> simp [hx, hy, bit_neg, bit_prime]

def gv (w : List Sig) (g : Gate) : Sig :=
  let xs := g.inputs.map (fun i => w.getD i zero)
  match g.op with
  | .and => xs.foldr (prime false) one
  | .or => xs.foldr (prime true) zero
  | .not => neg (xs.headD zero)
  | _ => zero

def execute : List Gate → List Sig → List Sig
  | [], w => w
  | g :: gs, w => execute gs (w ++ [gv w g])

def represented (w : List Sig) (v : Sig) : Prop := v ∈ w ∨ ¬proper v
def Repr (u : Bool) (w : List Sig) (v : Sig) : Prop := represented w (nrm u v)

private lemma bin_laws (a : Sig) :
    bin 0 a one = a ∧ bin 1 a zero = a ∧
    bin 0 a zero = zero ∧ bin 1 a one = one ∧
    bin 0 a a = a ∧ bin 1 a a = a ∧ bin 2 a a = zero ∧ bin 3 a a = zero ∧ bin 2 a zero = a ∧
    bin 3 zero a = a ∧ bin 2 zero a = zero ∧ bin 3 a zero = zero ∧ bin 0 zero a = zero ∧ bin 1 zero a = a ∧
    bin 0 one a = a ∧ bin 1 one a = one := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply bit_ext <;> intro i <;>
    simp [bit_bin, bit_zero, bit_one]

private lemma neg_laws : neg zero = one ∧ neg one = zero := by simp [neg, zero, one]

private lemma operand_cases {w : List Sig} {a : Sig} (h : represented w a) :
    a = zero ∨ a = one ∨ a ∈ w ∧ proper a := by
  by_cases hz : a = zero
  · exact Or.inl hz
  by_cases ho : a = one
  · exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr ⟨h.resolve_right (fun x => x ⟨hz, ho⟩), hz, ho⟩)

def witness (u : Bool) (w : List Sig) (z : Sig) : Prop :=
  ∃ d a b, allowed u d ∧ a ∈ w ∧ b ∈ w ∧ proper a ∧ proper b ∧ a ≠ b ∧ z = bin d a b

private lemma bin_rep {u w a b} (d : Nat) (hd : allowed u d) (ha : represented w a) (hb : represented w b)
    (no : u = true → a ≠ one ∧ b ≠ one) :
    represented w (bin d a b) ∨ witness u w (bin d a b) := by
  have rz : represented w zero := Or.inr (fun h => h.1 rfl)
  have ro : represented w one := Or.inr (fun h => h.2 rfl)
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16⟩ := bin_laws a
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16⟩ := bin_laws b
  by_cases he : a = b
  · subst b
    left
    rcases allowed_four hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact a5.symm ▸ ha
    · exact a6.symm ▸ ha
    · exact a7.symm ▸ rz
    · exact a8.symm ▸ rz
  rcases operand_cases ha with rfl | rfl | ⟨ham, hap⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact b13.symm ▸ rz
    · exact b14.symm ▸ hb
    · exact b11.symm ▸ rz
    · exact b10.symm ▸ hb
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
    · exact b15.symm ▸ hb
    · exact b16.symm ▸ ro
    · exact absurd rfl (no hu).1
    · exact absurd rfl (no hu).1
  rcases operand_cases hb with rfl | rfl | ⟨hbm, hbp⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact a3.symm ▸ rz
    · exact a2.symm ▸ ha
    · exact a9.symm ▸ ha
    · exact a12.symm ▸ rz
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
    · exact a1.symm ▸ ha
    · exact a4.symm ▸ ro
    · exact absurd rfl (no hu).2
    · exact absurd rfl (no hu).2
  exact Or.inr ⟨d, a, b, hd, ham, hbm, hap, hbp, he, rfl⟩

theorem norm_ne_one (a : Sig) : nrm true a ≠ one := by
  intro h
  have := nrm_bit a
  rw [h, bit_one] at this
  exact Bool.noConfusion this

theorem prime_rep {u w a b} (d : Bool) (ha : Repr u w a) (hb : Repr u w b) :
    Repr u w (prime d a b) ∨ witness u w (nrm u (prime d a b)) := by
  cases u
  · have e : prime d a b = bin (if d then 1 else 0) a b := by cases d <;> rfl
    have h := bin_rep (u := false) (if d then 1 else 0) (Or.inl (by split <;> omega)) ha hb (by simp)
    unfold Repr
    simp only [nrm_false] at h ⊢
    rwa [e]
  · obtain ⟨e, he, eq⟩ := nrm_prime d a b
    unfold Repr
    rw [eq]
    exact bin_rep e (Or.inr ⟨rfl, he⟩) ha hb (fun _ => ⟨norm_ne_one a, norm_ne_one b⟩)

theorem repr_const {u w} {v : Sig} (h : v = zero ∨ v = one) : Repr u w v := by
  refine Or.inr fun hp => ?_
  have := proper_nrm hp
  rcases h with rfl | rfl
  · exact this.1 rfl
  · exact this.2 rfl

private lemma get_rep {u} (w : List Sig) (i : Nat) : Repr u (w.map (nrm u)) (w.getD i zero) := by
  simp only [List.getD_eq_getElem?_getD]
  cases h : w[i]? with
  | none => exact repr_const (Or.inl rfl)
  | some a => exact Or.inl (List.mem_map_of_mem (List.mem_of_getElem? h))

theorem repr_neg {w a} (h : Repr true w a) : Repr true w (neg a) := by
  unfold Repr
  rwa [nrm_neg]

def isNot (g : Gate) : Bool := match g.op with
  | .not => true
  | _ => false

private lemma gate_rep (u : Bool) (w : List Sig) (g : Gate)
    (h : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (mono : u = false → isNot g = false) :
    Repr u (w.map (nrm u)) (gv w g) ∨ (isNot g = false ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) := by
  obtain ⟨o, l⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
  obtain ⟨ho, hl⟩ := h
  have prim (d : Bool) : Repr u (w.map (nrm u)) ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one)) ∨
      witness u (w.map (nrm u)) (nrm u ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one))) := by
    have unit (v : Sig) : prime d v (if d then zero else one) = v := by
      apply bit_ext
      intro i
      cases d <;> simp [bit_prime, bit_zero, bit_one]
    cases l with
    | nil => exact Or.inl (repr_const (by cases d <;> simp))
    | cons i l =>
      cases l with
      | nil =>
        simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, unit]
        exact Or.inl (get_rep w i)
      | cons j l =>
        cases l with
        | cons a l => simp at hl
        | nil =>
          simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, unit]
          exact prime_rep d (get_rep w i) (get_rep w j)
  rcases ho with rfl | rfl | rfl
  · exact (prim false).imp id (fun h => ⟨rfl, h⟩)
  · exact (prim true).imp id (fun h => ⟨rfl, h⟩)
  · cases u
    · exact absurd (mono rfl) (by simp [isNot])
    left
    cases l with
    | nil => exact repr_const (Or.inr (by simp [gv, neg_laws]))
    | cons i l => exact repr_neg (get_rep w i)

private lemma pull_gate {u target} {w : List Sig} {z : Sig} {k S c} (h : Live u target k S)
    (hz : represented w z ∨ (c = 1 ∧ witness u w z)) (sub : ∀ a ∈ S, a ∈ w ++ [z]) :
    ∃ k' S', k' ≤ k + c ∧ Live u target k' S' ∧ ∀ a ∈ S', a ∈ w := by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ w
    · refine ⟨k, S, by omega, h, ?_⟩
      intro a ha
      have hu : a ∈ w ∨ a = z := by simpa using sub a ha
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp := live_proper h z hm
      rcases hz with hr | ⟨rfl, d, a, b, hd, ha, hb, pa, pb, hab, eq⟩
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U := S.erase (bin d a b)
        have ht : Live u target k (insert (bin d a b) U) := by simpa [U, Finset.insert_erase hm] using h
        have hu : ∀ v ∈ U, v ∈ w := by
          intro v hv
          obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hv
          simpa [hne] using sub v hm
        have hf : bin d a b ∉ insert a (insert b U) := by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          rcases Finset.mem_insert.mp u with eq | u
          · exact hw (eq.symm ▸ hb)
          · exact hw (hu _ u)
        exact ⟨_, _, Nat.le_refl _, Live.binary hd pa pb hab hf ht, by simpa using And.intro ha (And.intro hb hu)⟩
  · refine ⟨k, S, by omega, h, ?_⟩
    intro a ha
    have hn : a ≠ z := fun hh => hm (hh ▸ ha)
    simpa [hn] using sub a ha

private lemma extract {u target} (gs : List Gate) (w : List Sig)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (mono : u = false → ∀ g ∈ gs, isNot g = false)
    (hp : proper target) (hout : target ∈ (execute gs w).map (nrm u)) :
    ∃ k S, k ≤ gs.countP (fun g => !isNot g) ∧ Live u target k S ∧ ∀ a ∈ S, a ∈ w.map (nrm u) := by
  induction gs generalizing w with
  | nil => exact ⟨0, {target}, by simp, Live.stop hp, by simpa [execute] using hout⟩
  | cons g gs ih =>
    obtain ⟨k, S, hk, ht, hs⟩ := ih (w ++ [gv w g]) (fun a ha => legal a (by simp [ha]))
      (fun hu a ha => mono hu a (by simp [ha])) hout
    have rep := gate_rep u w g (legal g (by simp)) (fun hu => mono hu g (by simp))
    rw [List.map_append] at hs
    have rep' : represented (w.map (nrm u)) (nrm u (gv w g)) ∨
        ((if isNot g then 0 else 1) = 1 ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) :=
      rep.imp id (fun h => ⟨by simp [h.1], h.2⟩)
    obtain ⟨l, T, hl, hu, hT⟩ := pull_gate ht rep' hs
    refine ⟨l, T, ?_, hu, hT⟩
    rw [List.countP_cons]
    cases hn : isNot g <;> simp [hn] at hl ⊢ <;> omega

private lemma b_read (i) (w : List Sig) (j : Nat) :
    (w.map (bit i)).getD j false = bit i (w.getD j zero) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases w[j]? with
  | none => exact (bit_zero _).symm
  | some a => rfl

private lemma run_bit (i) (g : Gate) (w : List Sig)
    (hg : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    bit i (gv w g) = g.op.eval (g.inputs.map fun j => (w.map (bit i)).getD j false) := by
  obtain ⟨o, l⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
  simp only [gv, b_read]
  rcases hg with rfl | rfl | rfl
  · induction l with
    | nil => exact bit_one _
    | cons a l ih =>
      change bit i (prime false _ _) = (_ && _)
      rw [bit_prime]; exact congrArg (fun x => bit i (w.getD a zero) && x) ih
  · induction l with
    | nil => exact bit_zero _
    | cons a l ih =>
      change bit i (prime true _ _) = (_ || _)
      rw [bit_prime]; exact congrArg (fun x => bit i (w.getD a zero) || x) ih
  · cases l with
    | nil =>
      change bit i (neg zero) = !false
      rw [bit_neg, bit_zero]
    | cons a l => exact bit_neg _ _

private lemma execute_bits (gs : List Gate) (i) (w : List Sig)
    (hg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (execute gs w).map (bit i) =
    gs.foldl (fun (l : List Bool) g => l ++ [g.op.eval (g.inputs.map fun j => l.getD j false)]) (w.map (bit i)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (execute gs (w ++ [gv w g])).map _ = _
    rw [ih _ (fun a ha => hg a (by simp [ha]))]
    simp only [List.foldl_cons, List.map_append, List.map_singleton, run_bit i g w (hg g (by simp))]

abbrev Wire (R : Type) := R → Bool

def inv {R} (a : Wire R) : Wire R := fun r => !(a r)

def combine {R} (isOr : Bool) (a b : Wire R) : Wire R :=
  if isOr then fun r => a r || b r else fun r => a r && b r
def comb {R} (d : Nat) (a b : Wire R) : Wire R :=
  if d = 0 then combine false a b else if d = 1 then combine true a b else
    if d = 2 then combine false a (inv b) else combine false (inv a) b

def Constant {R} (a : Wire R) : Prop := ∃ b : Bool, a = fun _ => b

noncomputable def cost {R} (a : Wire R) : Nat := by
  classical exact if Constant a then 1 else 0

noncomputable def mass {R} (xs : List (Wire R)) : Nat := (xs.map cost).sum

def Available {R} (u : Bool) (pool : List (Wire R)) (v : Wire R) : Prop :=
  v ∈ pool ∨ Constant v ∨ (u = true ∧ inv v ∈ pool)

def supply {R} (u : Bool) (pool xs : List (Wire R)) := ∀ a ∈ xs, Available u pool a

def Reach {R} (u : Bool) (roots : List (Wire R)) : Nat → List (Wire R) → Prop
  | 0, b => b = roots
  | p + 1, c => ∃ (op : Bool) (bank : List (Wire R)) (a b : Wire R), Reach u roots p bank ∧ Available u bank a ∧
      Available u bank b ∧ c = combine op a b :: bank
theorem Reach.start {R u} {roots : List (Wire R)} : Reach u roots 0 roots := rfl
theorem Reach.two {R u} {roots : List (Wire R)} {p bank a b} (op : Bool) (h : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) : Reach u roots (p + 1) (combine op a b :: bank) :=
  ⟨op, bank, a, b, h, ha, hb, rfl⟩
theorem Reach.ind {R u} {roots : List (Wire R)} {motive : ∀ p bank, Reach u roots p bank → Prop}
    (start : motive 0 roots Reach.start)
    (two : ∀ {p bank a b} (op : Bool) (h : Reach u roots p bank) (ha : Available u bank a)
      (hb : Available u bank b), motive p bank h →
      motive (p + 1) (combine op a b :: bank) (Reach.two op h ha hb))
    {p bank} (h : Reach u roots p bank) : motive p bank h := by
  induction p generalizing bank with
  | zero => obtain rfl := h; exact start
  | succ p ih => obtain ⟨op, bank, a, b, h, ha, hb, rfl⟩ := h; exact two op h ha hb (ih h)

def kept {α : Type} (save : Bool) (x : α) (xs : List α) := if save then x :: xs else xs

def Run {R} (u : Bool) (goal : Wire R) : Nat → List (Wire R) → Prop
  | 0, zs => List.Perm [goal] zs
  | s + 1, zs => ∃ (op : Nat) (ka kb : Bool) (a b : Wire R) (rest : List (Wire R)), allowed u op ∧ (a :: b :: rest).Perm zs ∧
      Run u goal s (comb op a b :: kept ka a (kept kb b rest))
theorem Run.stop {R u} {goal : Wire R} : Run u goal 0 [goal] := List.Perm.refl _
theorem Run.perm {R u} {goal : Wire R} {s : Nat} {xs zs : List (Wire R)} (p : xs.Perm zs)
    (h : Run u goal s xs) : Run u goal s zs := by
  cases s with
  | zero => exact List.Perm.trans h p
  | succ s => obtain ⟨op, ka, kb, a, b, rest, hd, q, h⟩ := h; exact ⟨op, ka, kb, a, b, rest, hd, q.trans p, h⟩
theorem Run.two {R u} {goal : Wire R} {s : Nat} {a b : Wire R} {rest : List (Wire R)} (op : Nat) (hd : allowed u op) (ka kb : Bool)
    (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))) : Run u goal (s + 1) (a :: b :: rest) :=
  ⟨op, ka, kb, a, b, rest, hd, List.Perm.refl _, h⟩
theorem Run.ind {R u} {goal : Wire R} {motive : ∀ s ws, Run u goal s ws → Prop}
    (stop : motive 0 [goal] Run.stop)
    (perm : ∀ {s xs zs} (p : List.Perm xs zs) (h : Run u goal s xs), motive s xs h → motive s zs (Run.perm p h))
    (two : ∀ {s a b rest} (op : Nat) (hd : allowed u op) (ka kb : Bool) (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))),
      motive s _ h → motive (s + 1) (a :: b :: rest) (Run.two op hd ka kb h))
    {s ws} (h : Run u goal s ws) : motive s ws h := by
  induction s generalizing ws with
  | zero => exact perm h Run.stop stop
  | succ s ih => obtain ⟨op, ka, kb, a, b, rest, hd, p, h⟩ := h; exact perm p (Run.two op hd ka kb h) (two op hd ka kb h (ih h))

theorem mass_cons {R} (a : Wire R) (xs) : mass (a :: xs) = cost a + mass xs := by simp [mass]
theorem mass_kept {R} (a : Wire R) (xs) (k : Bool) : mass xs ≤ mass (kept k a xs) := by cases k <;> simp [kept, mass_cons]
theorem inv_constant {R} {a : Wire R} (h : Constant a) : Constant (inv a) := by obtain ⟨v, rfl⟩ := h; exact ⟨!v, rfl⟩
theorem inv_inv' {R} (a : Wire R) : inv (inv a) = a := by funext r; simp [inv]
theorem cost_inv {R} (a : Wire R) : cost (inv a) = cost a := by
  have : Constant (inv a) ↔ Constant a := ⟨fun h => inv_inv' a ▸ inv_constant h, inv_constant⟩
  by_cases h : Constant a
  · simp only [cost, if_pos h, if_pos (this.mpr h)]
  · simp only [cost, if_neg h, if_neg (fun x => h (this.mp x))]
theorem avail_inv {R u} {bank : List (Wire R)} {a} (hu : u = true) (h : Available u bank a) : Available u bank (inv a) := by
  rcases h with h | h | ⟨_, h⟩
  · exact Or.inr (Or.inr ⟨hu, (inv_inv' a).symm ▸ h⟩)
  · exact Or.inr (Or.inl (inv_constant h))
  · exact Or.inl h
theorem both_constant {R} {a b : Wire R} (op) (h : Constant a) (g : Constant b) : Constant (combine op a b) := by
  obtain ⟨v, rfl⟩ := h; obtain ⟨w, rfl⟩ := g; cases op <;> exact ⟨_, rfl⟩
theorem from_constant {R u} (op) {a b : Wire R} {bank}
    (h : Constant a ∨ Constant b) (ha : Available u bank a) (hb : Available u bank b) : Available u bank (combine op a b) := by
  rcases h with ⟨v, rfl⟩ | ⟨v, rfl⟩
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp [combine]⟩)
    · simpa [combine] using hb
    · simpa [combine] using hb
    · exact Or.inr (Or.inl ⟨true, by funext x; simp [combine]⟩)
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp [combine]⟩)
    · simpa [combine] using ha
    · simpa [combine] using ha
    · exact Or.inr (Or.inl ⟨true, by funext x; simp [combine]⟩)
theorem available_cons {R u} {bank v} (w : Wire R) (h : Available u bank v) : Available u (w :: bank) v :=
  h.imp (List.mem_cons_of_mem _) (Or.imp id (And.imp id (List.mem_cons_of_mem _)))
theorem extend_two {R u} (roots : List (Wire R)) {p bank a b} (op) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next, Reach u roots q next ∧ Available u next (combine op a b) ∧
      (∀ v, Available u bank v → Available u next v) ∧ q + cost a + cost b ≤ p + 1 + cost (combine op a b) := by
  classical
  by_cases c : Constant a ∨ Constant b
  · refine ⟨p, bank, hp, from_constant op c ha hb, fun _ h => h, ?_⟩
    by_cases ca : Constant a <;> by_cases cb : Constant b
    · simp [cost, ca, cb, both_constant op ca cb]
    · simp [cost, ca, cb]
    · simp [cost, ca, cb]
    · exact False.elim (c.elim ca cb)
  · have ca : ¬Constant a := fun h => c (Or.inl h)
    have cb : ¬Constant b := fun h => c (Or.inr h)
    exact ⟨p + 1, _, Reach.two op hp ha hb, Or.inl (by simp), fun _ h => available_cons _ h, by simp [cost, ca, cb]⟩
theorem comb_prime {R u} {bank : List (Wire R)} {d a b} (hd : allowed u d) (ha : Available u bank a) (hb : Available u bank b) :
    ∃ op x y, comb d a b = combine op x y ∧ Available u bank x ∧ Available u bank y ∧ cost x = cost a ∧ cost y = cost b := by
  rcases allowed_four hd with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
  · exact ⟨false, a, b, rfl, ha, hb, rfl, rfl⟩
  · exact ⟨true, a, b, rfl, ha, hb, rfl, rfl⟩
  · exact ⟨false, a, inv b, rfl, ha, avail_inv hu hb, rfl, cost_inv b⟩
  · exact ⟨false, inv a, b, rfl, avail_inv hu ha, hb, cost_inv a, rfl⟩
theorem extend_comb {R u} (roots : List (Wire R)) {p bank a b} (d) (hd : allowed u d) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next, Reach u roots q next ∧ Available u next (comb d a b) ∧
      (∀ v, Available u bank v → Available u next v) ∧ q + cost a + cost b ≤ p + 1 + cost (comb d a b) := by
  obtain ⟨op, x, y, e, hx, hy, cx, cy⟩ := comb_prime hd ha hb
  rw [e, ← cx, ← cy]
  exact extend_two roots op hp hx hy

theorem mem_kept {α : Type} {k : Bool} {x a : α} {xs} (h : x ∈ kept k a xs) : x = a ∨ x ∈ xs := by cases k <;> simp_all [kept]

theorem contraction {R u} {goal : Wire R} (nc : ¬Constant goal) {s ws}
    (h : Run u goal s ws) (roots : List (Wire R)) {p bank}
    (hp : Reach u roots p bank) (hs : supply u bank ws) :
    ∃ q next, Reach u roots q next ∧ Available u next goal ∧ q + mass ws ≤ p + s := by
  classical
  induction h using Run.ind generalizing p bank with
  | stop => exact ⟨p, bank, hp, hs _ (by simp), by simp [mass, cost, nc]⟩
  | perm eq _ ih =>
    have hsub : supply u bank _ := fun v hv => hs v (eq.mem_iff.mp hv)
    obtain ⟨q, W, hW, hv, hl⟩ := ih hp hsub
    exact ⟨q, W, hW, hv, by simpa only [mass, ← (eq.map cost).sum_eq] using hl⟩
  | @two s a b rest op hd ka kb _ ih =>
    obtain ⟨r, T, hT, hz, inc, le⟩ := extend_comb roots op hd hp (hs a (by simp)) (hs b (by simp))
    have ht : supply u T (comb op a b :: kept ka a (kept kb b rest)) := by
      intro v h
      rcases List.mem_cons.mp h with rfl | hh
      · exact hz
      · apply inc v; apply hs
        rcases mem_kept hh with rfl | hh
        · simp
        · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (mem_kept hh))
    obtain ⟨q, W, hW, hv, hl⟩ := ih hT ht
    have hlen := mass_kept a (kept kb b rest) ka
    have hlen' := mass_kept b rest kb
    rw [mass_cons] at hl
    refine ⟨q, W, hW, hv, ?_⟩
    rw [mass_cons, mass_cons]
    omega

def restrictRows {R S : Type} (rows : S → R) (a : Wire R) : Wire S := fun r => a (rows r)
theorem restrict_kept {R S : Type} (rows : S → R) (k : Bool) (a : Wire R) (ws) :
    (kept k a ws).map (restrictRows rows) = kept k (restrictRows rows a) (ws.map (restrictRows rows)) := by cases k <;> simp [kept]
theorem restrict_comb {R S : Type} (rows : S → R) (d) (a b : Wire R) :
    restrictRows rows (comb d a b) = comb d (restrictRows rows a) (restrictRows rows b) := by unfold comb; split_ifs <;> rfl
theorem restrict_run {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws) :
    Run u (restrictRows rows goal) s (ws.map (restrictRows rows)) := by
  induction h using Run.ind with
  | stop => exact Run.stop
  | perm p _ ih => exact Run.perm (p.map _) ih
  | two op hd ka kb _ ih => simp only [List.map_cons, restrict_kept, restrict_comb] at ih ⊢; exact Run.two op hd ka kb ih

theorem projected_bound {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws)
    (nc : ¬Constant (restrictRows rows goal)) {roots : List (Wire S)} {p bank L}
    (hp : Reach u roots p bank) (hs : supply u bank (ws.map (restrictRows rows)))
    (hl : ∀ q bs, Reach u roots q bs → Available u bs (restrictRows rows goal) → L ≤ q) :
    L + mass (ws.map (restrictRows rows)) ≤ p + s := by
  obtain ⟨q, bs, hq, ht, hle⟩ := contraction nc (restrict_run rows h) roots hp hs
  have hqle := hl q bs hq ht
  omega

def observe (a : Sig) : Wire Row := fun r => bit r a
def table (f : Wire Row) : Sig := (BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)
theorem bit_table (f : Wire Row) (r : Row) : bit r (table f) = f r := by
  simp only [bit, table, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD, List.getElem?_ofFn]; simp [r.isLt]
theorem table_observe (v : Sig) : table (observe v) = v := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj; exact bit_table (observe v) ⟨j, hj⟩
theorem observe_table (f : Wire Row) : observe (table f) = f := by funext r; exact bit_table f r
theorem obs_neg (a : Sig) : observe (neg a) = inv (observe a) := by funext r; exact bit_neg _ _
theorem obs_bin (d : Nat) (a b : Sig) : observe (bin d a b) = comb d (observe a) (observe b) := by
  funext r; simp only [observe, bit_bin, comb]; split_ifs <;> rfl
theorem map_kept {α β : Type} (f : α → β) (d : Bool) (a : α) (l : List α) :
    (kept d a l).map f = kept d (f a) (l.map f) := by cases d <;> rfl
theorem kept_nd {α : Type} (k : Bool) (a : α) (l : List α)
    (hn : l.Nodup) (ha : a ∉ l) : (kept k a l).Nodup := by cases k <;> simp [kept, hn, ha]
theorem kept_fin (k : Bool) (a : Sig) (l : List Sig) :
    (kept k a l).toFinset = if k then insert a l.toFinset else l.toFinset := by cases k <;> simp [kept]

theorem list_run {u} {T : Sig} {k S} (h : Live u T k S) (v : List Sig)
    (hv : v.Nodup) (eqv : v.toFinset = S) : Run u (observe T) k (v.map observe) := by
  classical
  induction h using Live.ind generalizing v with
  | stop hp =>
    have eq : [T].Perm v := by apply List.perm_of_nodup_nodup_toFinset_eq (by simp) hv; simpa [eqv]
    exact Run.perm (eq.map _) Run.stop
  | @binary k U a b d hd ha hb hab fresh _ ih =>
    let rest := ((U.erase a).erase b).toList
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let mid := kept kb b rest
    let tail := kept ka a mid
    have er : rest.toFinset = (U.erase a).erase b := by simp [rest]
    have ar : a ∉ rest := by simp [rest]
    have br : b ∉ rest := by simp [rest]
    have hr : rest.Nodup := Finset.nodup_toList _
    have bm := kept_nd kb b rest hr br
    have am : a ∉ mid := by cases h : kb <;> simp [mid, kept, h, hab, ar]
    have nd := kept_nd ka a mid bm am
    have ht : tail.toFinset = U := by
      change (kept ka a (kept kb b rest)).toFinset = U
      rw [kept_fin, kept_fin, er]
      ext j
      by_cases aa : a ∈ U <;> by_cases bb : b ∈ U <;> by_cases aj : j = a <;> by_cases bj : j = b <;> simp_all [ka, kb]
    have hf : bin d a b ∉ tail := fun hz =>
      fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ht ▸ List.mem_toFinset.mpr hz)))
    have progress := ih (bin d a b :: tail) (List.nodup_cons.mpr ⟨hf, nd⟩) (by simp [ht])
    change Run _ _ _ ((bin d a b :: kept ka a (kept kb b rest)).map observe) at progress
    rw [List.map_cons, map_kept, map_kept, obs_bin] at progress
    have perm : (a :: b :: rest).Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (by simp [hab, ar, br, hr]) hv
      ext j
      by_cases ja : j = a <;> by_cases jb : j = b <;> simp_all [er]
    exact Run.perm (perm.map _) (Run.two d hd ka kb progress)

theorem table_inv (f : Wire Row) : table (inv f) = neg (table f) := by
  rw [← table_observe (neg (table f)), obs_neg, observe_table]
theorem table_prime (d : Bool) (f g : Wire Row) : table (combine d f g) = prime d (table f) (table g) := by
  apply bit_ext; intro r; rw [bit_table, bit_prime, bit_table, bit_table]; cases d <;> rfl
theorem available_rep {u} {bank : List (Wire Row)} {a} (h : Available u bank a) :
    Repr u ((bank.map table).map (nrm u)) (table a) := by
  rcases h with hm | ⟨b, rfl⟩ | ⟨rfl, hm⟩
  · exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hm))
  · apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i => (bit_table _ i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (bit_table _ i).trans (bit_one i).symm)
  · have := table_inv a
    refine Or.inl ?_
    rw [← nrm_neg, ← this]
    exact List.mem_map_of_mem (List.mem_map_of_mem hm)

theorem reach_live_sub {u} {roots : List (Wire Row)} {p bank}
    (h : Reach u roots p bank) {T k S} (run : Live u T k S)
    (sub : ∀ a ∈ S, a ∈ (bank.map table).map (nrm u)) :
    ∃ l V, l ≤ p + k ∧ Live u T l V ∧ ∀ a ∈ V, a ∈ (roots.map table).map (nrm u) := by
  induction h using Reach.ind generalizing k S with
  | start => exact ⟨k, S, by omega, run, sub⟩
  | @two p bank a b d h ha hb ih =>
    rw [List.map_cons, List.map_cons, table_prime] at sub
    have rep := prime_rep d (available_rep ha) (available_rep hb)
    obtain ⟨k', S', hk, run', sub'⟩ := pull_gate (c := 1) run (rep.imp id (fun h => ⟨rfl, h⟩))
      (fun a hm => by simpa [or_comm] using sub a hm)
    obtain ⟨l, V, hl, hr, hs⟩ := ih run' sub'
    exact ⟨l, V, by omega, hr, hs⟩

def plainWord (a : Sig) : Bool := !(bit 0 a)
theorem nrm_map {u} {w : List Sig} (h : w.all plainWord = true) : w.map (nrm u) = w := by
  have e : w.map (nrm u) = w.map id := by
    apply List.map_congr_left
    intro a ha
    exact nrm_id (by simpa [plainWord] using List.all_eq_true.mp h a ha)
  rw [e, List.map_id]
theorem reach_live {u} {roots : List Sig} {p bank T} (hp : proper T) (nT : plainWord T = true) (nR : roots.all plainWord = true)
    (h : Reach u (roots.map observe) p bank) (hit : Available u bank (observe T)) :
    ∃ k S, k ≤ p ∧ Live u T k S ∧ ∀ a ∈ S, a ∈ roots := by
  have hm := available_rep hit
  rw [table_observe] at hm
  unfold Repr at hm
  rw [nrm_id (by simpa [plainWord] using nT)] at hm
  have mem := hm.resolve_right (fun hn => hn hp)
  obtain ⟨l, V, hl, hr, hs⟩ := reach_live_sub h (Live.stop hp) (by simpa using mem)
  refine ⟨l, V, by omega, hr, ?_⟩
  have e : (roots.map observe).map table = roots := by simp [List.map_map, Function.comp_def, table_observe]
  rw [e, nrm_map nR] at hs
  exact hs

theorem live_row_difference {u T k S} (h : Live u T k S) {r s : Row}
    (diff : bit r T ≠ bit s T) : ∃ a ∈ S, bit r a ≠ bit s a := by
  induction h using Live.ind with
  | stop hp => exact ⟨_, by simp, diff⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v, hv, hd⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · by_cases aeq : bit r a = bit s a
      · refine ⟨b, by simp, ?_⟩
        intro beq
        exact hd (by rw [bit_bin, bit_bin, aeq, beq])
      · exact ⟨a, by simp, aeq⟩
    · exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu), hd⟩

theorem raw_required {u T k S} (h : Live u T k S) (roots : List Sig) (a : Sig)
    (sub : ∀ v ∈ S, v ∈ roots) (r s : Row) (diff : bit r T ≠ bit s T)
    (isolated : ∀ v ∈ roots, v ≠ a → bit r v = bit s v) : a ∈ S := by
  obtain ⟨v, hv, hd⟩ := live_row_difference h diff
  by_cases veq : v = a
  · simpa [veq] using hv
  · exact False.elim (hd (isolated v (sub v hv) veq))

def rename (f : Row → Row) (a : Sig) := table fun r => bit (f r) a
theorem bit_rename (f : Row → Row) (a : Sig) (r : Row) : bit r (rename f a) = bit (f r) a := bit_table _ _
theorem rename_bin (f : Row → Row) (d : Nat) (a b : Sig) : rename f (bin d a b) = bin d (rename f a) (rename f b) := by
  apply bit_ext; intro r; simp only [bit_rename, bit_bin]
theorem rename_inj (f : Row → Row) (onto : Function.Surjective f) : Function.Injective (rename f) := by
  intro a b h
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  obtain ⟨r, hr⟩ := onto ⟨j, hj⟩
  have he := congrArg (bit r) h
  change bit ⟨j, hj⟩ a = bit ⟨j, hj⟩ b
  rw [bit_rename, bit_rename, hr] at he
  exact he
theorem rename_constants (f : Row → Row) : rename f zero = zero ∧ rename f one = one := by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro j hj
  · exact (bit_rename f zero ⟨j, hj⟩).trans ((bit_zero _).trans (bit_zero ⟨j, hj⟩).symm)
  · exact (bit_rename f one ⟨j, hj⟩).trans ((bit_one _).trans (bit_one ⟨j, hj⟩).symm)
theorem live_rename {u T k S} (h : Live u T k S) (f : Row → Row) (onto : Function.Surjective f) :
    Live u (rename f T) k (S.image (rename f)) := by
  have inj := rename_inj f onto
  obtain ⟨fz, fo⟩ := rename_constants f
  have pp (v) (p : proper v) : proper (rename f v) :=
    ⟨fun e => p.1 (inj (e.trans fz.symm)), fun e => p.2 (inj (e.trans fo.symm))⟩
  induction h using Live.ind with
  | stop hp => simpa using Live.stop (pp _ hp)
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have fresh : rename f (bin d a b) ∉ (insert a (insert b U)).image (rename f) := by
      intro hm; obtain ⟨v, hv, eq⟩ := Finset.mem_image.mp hm; exact hf (inj eq ▸ hv)
    simp only [Finset.image_insert, rename_bin] at fresh ih ⊢
    exact Live.binary hd (pp _ ha) (pp _ hb) (fun hh => hab (inj hh)) fresh ih

theorem mono_row_difference {u T k S} (h : Live u T k S) (none : u = false) {r s : Row}
    (pos : bit r T = true) (negRow : bit s T = false) : ∃ a ∈ S, bit r a = true ∧ bit s a = false := by
  induction h using Live.ind with
  | stop hp => exact ⟨_, by simp, pos, negRow⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v, hv, hp, hn⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · rw [bit_bin] at hp hn
      subst none
      rcases allowed_four hd with rfl | rfl | ⟨h, _⟩ | ⟨h, _⟩
      · cases p : bit r a <;> cases q : bit s a <;> cases u : bit r b <;> cases z : bit s b <;> simp_all
      · cases p : bit r a <;> cases q : bit s a <;> cases u : bit r b <;> cases z : bit s b <;> simp_all
      · exact Bool.noConfusion h
      · exact Bool.noConfusion h
    · exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu), hp, hn⟩

def Lower (u : Bool) (roots : List Sig) (T : Sig) (L : Nat) : Prop :=
  ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (observe T) → L ≤ p
def Impossible (u : Bool) (T : Sig) (cap : Nat) (S : Finset Sig) : Prop := ∀ k, k ≤ cap → ¬Live u T k S
def Essential (T : Sig) (roots : List Sig) (a : Sig) : Prop :=
  ∃ r s : Row, bit r T ≠ bit s T ∧ ∀ v ∈ roots, v ≠ a → bit r v = bit s v

theorem lower_impossible {u roots T L} (hp : proper T) (nT : plainWord T = true) (nR : roots.all plainWord = true)
    (essential : ∀ a ∈ roots, Essential T roots a)
    (noRun : Impossible u T L roots.toFinset) : Lower u roots T (L + 1) := by
  intro p bank h ha
  obtain ⟨k, S, hk, run, hs⟩ := reach_live hp nT nR h ha
  have he : roots.toFinset = S := by
    ext a
    rw [List.mem_toFinset]
    refine ⟨fun hm => ?_, hs a⟩
    obtain ⟨r, s, hd, iso⟩ := essential _ hm
    exact raw_required run roots a hs r s hd iso
  by_contra! small
  exact noRun k (by omega) (he.symm ▸ run)

theorem observe_proper {v : Sig} (hv : proper v) : ¬Constant (observe v) := by
  rintro ⟨b, h⟩
  have hr : Repr false [] v := by
    apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i => (congrFun h i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (congrFun h i).trans (bit_one i).symm)
  exact (hr.resolve_left (by simp)) hv

def childTwo (ws : List Sig) (a b : Sig) (d : Nat) (ka kb : Bool) : List Sig :=
  bin d a b :: kept ka a (kept kb b ((ws.erase a).erase b))
theorem erase_fin {l : List Sig} (h : l.Nodup) (a : Sig) : (l.erase a).toFinset = l.toFinset.erase a := by
  ext x; simp [h.mem_erase_iff]

theorem enum_step {u} {T : Sig} {cap : Nat} {ws : List Sig} (hn : ws.Nodup) (out : T ∉ ws)
    (twoStep : ∀ a ∈ ws, ∀ b ∈ ws, ∀ d, allowed u d → ∀ ka kb, a ≠ b → bin d a b ∉ ws →
      proper (bin d a b) → (childTwo ws a b d ka kb).length ≤ cap →
      Impossible u T (cap - 1) (childTwo ws a b d ka kb).toFinset) :
    Impossible u T cap ws.toFinset := by
  classical
  intro k hk h
  generalize he : ws.toFinset = S at h
  induction h using Live.ind with
  | stop hp => exact out (List.mem_toFinset.mp (he.symm ▸ Finset.mem_singleton_self _))
  | @binary k U a b d hd ha hb hab hf tail _ =>
    have am : a ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_self _ _)
    have bm : b ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have fresh : bin d a b ∉ ws := fun h => hf (he ▸ List.mem_toFinset.mpr h)
    have hz := live_proper tail _ (Finset.mem_insert_self _ _)
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let rest := (ws.erase a).erase b
    have er : rest.toFinset = (ws.toFinset.erase a).erase b := by
      rw [show rest = (ws.erase a).erase b by rfl, erase_fin (hn.erase _) b, erase_fin hn a]
    have ke : (kept ka a (kept kb b rest)).toFinset = U := by
      rw [kept_fin, kept_fin, er, he]
      ext j
      by_cases aa : a ∈ U <;> by_cases bb : b ∈ U <;> by_cases ja : j = a <;> by_cases jb : j = b <;> simp_all [ka, kb]
    have rn : rest.Nodup := (hn.erase _).erase _
    have ar : a ∉ rest := fun h => (hn.not_mem_erase) (List.mem_of_mem_erase h)
    have br : b ∉ rest := (hn.erase a).not_mem_erase
    have nk := kept_nd kb b rest rn br
    have ax : a ∉ kept kb b rest := by cases kb <;> simp [kept, ar, hab]
    have nd : (childTwo ws a b d ka kb).Nodup := by
      refine List.nodup_cons.mpr ⟨?_, kept_nd ka a _ nk ax⟩
      intro h; exact hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr h)))
    have eq : (childTwo ws a b d ka kb).toFinset = insert (bin d a b) U := by
      change (bin d a b :: kept ka a (kept kb b rest)).toFinset = _; simp [ke]
    have sc := live_size tail
    have len : (childTwo ws a b d ka kb).length ≤ cap := by rw [← List.toFinset_card_of_nodup nd, eq]; omega
    exact twoStep a am b bm d hd ka kb hab fresh hz len k (by omega) (eq.symm ▸ tail)

def ofL : List Nat → Nat
  | [] => 0
  | x :: xs => Nat.add x (Nat.mul (ofL xs) 1152921504606846976)
def W (a : Nat) : Sig := BitVec.ofNat 64 a
def full : Nat := 18446744073709551615
def tbF (w p : Nat) : Bool := Nat.beq (Nat.mod (Nat.div w (Nat.pow 2 p)) 2) 1
theorem tbF_eq (w p : Nat) : tbF w p = w.testBit p := by
  unfold tbF
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  show (w / 2 ^ p % 2 == 1) = (w / 2 ^ p % 2 != 0)
  rcases Nat.mod_two_eq_zero_or_one (w / 2 ^ p) with h | h <;> rw [h] <;> rfl
def xN : Nat → Nat
  | 0 => 12297829382473034410
  | 1 => 14757395258967641292
  | 2 => 17361641481138401520
  | 3 => 18374966859414961920
  | 4 => 18446462603027742720
  | _ => 18446744069414584320
def nb (o a b : Nat) : Nat :=
  bif Nat.beq o 0 then Nat.land a b else bif Nat.beq o 1 then Nat.lor a b else
    bif Nat.beq o 2 then Nat.xor a (Nat.land a b) else Nat.xor b (Nat.land a b)
theorem bit_W (r : Row) (a : Nat) : bit r (W a) = a.testBit r.val := by
  unfold bit W; rw [BitVec.getLsbD_ofNat]; simp [r.isLt]
theorem tb_land (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := Nat.testBit_and ..
theorem tb_lor (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := Nat.testBit_or ..
theorem tb_xor (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i) := Nat.testBit_xor ..
theorem nbeq {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h
theorem W_nb (o a b : Nat) : W (nb o a b) = bin o (W a) (W b) := by
  apply bit_ext; intro r; rw [bit_bin, bit_W, bit_W, bit_W]
  by_cases h0 : o = 0
  · subst h0; exact tb_land a b _
  by_cases h1 : o = 1
  · subst h1; exact tb_lor a b _
  by_cases h2 : o = 2
  · subst h2
    change (Nat.xor a (Nat.land a b)).testBit r.val = _
    rw [tb_xor, tb_land]; cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
  · unfold nb; rw [nbeq h0, nbeq h1, nbeq h2, if_neg h0, if_neg h1, if_neg h2]
    change (Nat.xor b (Nat.land a b)).testBit r.val = _
    rw [tb_xor, tb_land]; cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
theorem bin_four (u : Bool) (o : Nat) (h : (u || Nat.blt o 2) = true) : ∃ e, allowed u e ∧ ∀ a b, bin o a b = bin e a b := by
  cases u
  · refine ⟨o, Or.inl ?_, fun _ _ => rfl⟩; simpa only [Bool.false_or, Nat.blt_eq] using h
  · by_cases h : o < 4
    · exact ⟨o, Or.inr ⟨rfl, h⟩, fun _ _ => rfl⟩
    · refine ⟨3, Or.inr ⟨rfl, by omega⟩, fun a b => ?_⟩
      have h0 : o ≠ 0 := by omega
      have h1 : o ≠ 1 := by omega
      have h2 : o ≠ 2 := by omega
      simp [bin, h0, h1, h2]
theorem W_full : W full = one := by
  apply bit_ext; intro r; rw [bit_W, bit_one]; revert r; decide +kernel
theorem W_inj {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : W a = W b) : a = b := by
  have := congrArg BitVec.toNat h
  simpa only [W, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using this

def rootsW (R : List Nat) : List Sig := R.map fun i => W (xN i)
def LowN (u : Bool) (R : List Nat) (T L : Nat) : Prop := Lower u (rootsW R) (W T) L
abbrev SliceD := Nat × Nat × List Nat × Bool
def SliceProp (u : Bool) (R : List Nat) (T : Nat) (s : SliceD) : Prop :=
  (∃ (f : Row → Row) (roots : List Sig), (∀ r, bit (f r) (W s.1) = true) ∧
    (∀ a ∈ rootsW R, Available u (roots.map observe) (restrictRows f (observe a))) ∧
    ¬Constant (restrictRows f (observe (W T))) ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe (W T))) → s.2.1 ≤ p) ∧
  ∀ v ∈ s.2.2.1, v ∈ R

def baseOK (T : Nat) (R : List Nat) (E : List (Nat × Nat × Nat)) : Bool :=
  decide (T < 2 ^ 64) && !(T.testBit 0) && (E.map Prod.fst == R) && !R.isEmpty && decide (rootsW R).Nodup &&
  R.all (fun i => !((xN i).testBit 0)) &&
  E.all (fun e => decide (e.2.1 < 64) && decide (e.2.2 < 64) && (T.testBit e.2.1 != T.testBit e.2.2) &&
    R.all (fun i => i == e.1 || (xN i).testBit e.2.1 == (xN i).testBit e.2.2))

abbrev BaseP (T : Nat) (R : List Nat) : Prop :=
  T < 2 ^ 64 ∧ plainWord (W T) = true ∧ (rootsW R).Nodup ∧ (rootsW R).all plainWord = true ∧
  (∀ a ∈ rootsW R, Essential (W T) (rootsW R) a) ∧ proper (W T)

theorem baseOK_ok {T R E} (h : baseOK T R E = true) : BaseP T R := by
  simp only [baseOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true', List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hT, h0⟩, hE⟩, hne⟩, nd⟩, pr⟩, he⟩ := h
  have ess : ∀ a ∈ rootsW R, Essential (W T) (rootsW R) a := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    rw [← hE] at hi
    obtain ⟨e, hem, rfl⟩ := List.mem_map.mp hi
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := he e hem
    refine ⟨⟨e.2.1, h1⟩, ⟨e.2.2, h2⟩, ?_, ?_⟩
    · rw [bit_W, bit_W]; simpa using h3
    · intro v hv hne
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv
      rw [bit_W, bit_W]
      have := h4 j hj
      simp only [Bool.or_eq_true, beq_iff_eq] at this
      rcases this with rfl | this
      · exact absurd rfl hne
      · exact this
  refine ⟨hT, ?_, nd, ?_, ess, ?_⟩
  · have : bit 0 (W T) = false := (bit_W 0 T).trans h0; simp [plainWord, this]
  · rw [List.all_eq_true]; intro a ha; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    have : bit 0 (W (xN i)) = false := (bit_W 0 _).trans (by simpa using pr i hi); simp [plainWord, this]
  · cases R with
    | nil => simp at hne
    | cons i R =>
      obtain ⟨r, s, hd, _⟩ := ess (W (xN i)) (by simp [rootsW])
      constructor
      · intro hh; rw [hh, bit_zero, bit_zero] at hd; exact hd rfl
      · intro hh; rw [hh, bit_one, bit_one] at hd; exact hd rfl

theorem lowOf {u T R E K} (hB : baseOK T R E = true) (h : Impossible u (W T) K (rootsW R).toFinset) :
    LowN u R T (K + 1) := by
  have b := baseOK_ok hB
  exact lower_impossible b.2.2.2.2.2 b.2.1 b.2.2.2.1 b.2.2.2.2.1 h

def rowOf : List Nat → Nat → Nat → Nat
  | [], w, _ => w
  | v :: vs, w, r => rowOf vs (w + ((r % 2) <<< v)) (r / 2)

def sliceChk (u : Bool) (R : List Nat) (T : Nat) (R' : List Nat) (G d : Nat) (vs : List Nat) (w : Nat) (flip : Bool) : Bool :=
  (!flip || u) &&
  vs.all (fun v => R.contains v) &&
  (List.range 64).all (fun r => let q := rowOf vs w r
    Nat.blt q 64 && d.testBit q && ((T.testBit q ^^ flip) == G.testBit r)) &&
  R.all (fun i => (List.range 64).all (fun r => !((xN i).testBit (rowOf vs w r))) ||
    (List.range 64).all (fun r => (xN i).testBit (rowOf vs w r)) ||
    R'.any (fun j => (List.range 64).all (fun r => (xN i).testBit (rowOf vs w r) == (xN j).testBit r)))

theorem mkSlice {u R T E R' G d L vs w flip} (_hB : baseOK T R E = true) (hB' : baseOK G R' E' = true)
    (hL : LowN u R' G L) (h : sliceChk u R T R' G d vs w flip = true) : SliceProp u R T (d, L, vs, flip) := by
  have b' := baseOK_ok hB'
  simp only [sliceChk, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq,
    Bool.not_eq_true', List.any_eq_true, Nat.blt_eq, List.contains_eq_mem, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hfu, hv⟩, hr⟩, hR⟩ := h
  let f : Row → Row := fun r => ⟨rowOf vs w r.val, (hr r.val r.isLt).1.1⟩
  have fe (r : Row) (a : Nat) : bit (f r) (W a) = a.testBit (rowOf vs w r.val) := bit_W _ _
  have hdom : ∀ r, bit (f r) (W d) = true := fun r => (fe r d).trans (hr r.val r.isLt).1.2
  have hav : ∀ a ∈ rootsW R, Available u ((rootsW R').map observe) (restrictRows f (observe a)) := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    rcases hR i hi with (h | h) | ⟨j, hj, h⟩
    · exact Or.inr (Or.inl ⟨false, funext fun r => (fe r _).trans (h r.val r.isLt)⟩)
    · exact Or.inr (Or.inl ⟨true, funext fun r => (fe r _).trans (h r.val r.isLt)⟩)
    · have e : restrictRows f (observe (W (xN i))) = observe (W (xN j)) := by
        funext r; exact (fe r _).trans ((h r.val r.isLt).trans (bit_W r _).symm)
      rw [e]; exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hj))
  refine ⟨⟨f, rootsW R', hdom, hav, ?_, ?_⟩, hv⟩
  · cases flip
    · have obs : restrictRows f (observe (W T)) = observe (W G) := by
        funext r; change bit (f r) (W T) = bit r (W G); rw [fe, bit_W]
        exact (by simpa using (hr r.val r.isLt).2 : T.testBit (rowOf vs w r.val) = G.testBit r.val)
      rw [obs]; exact observe_proper b'.2.2.2.2.2
    · have hu : u = true := by simpa using hfu
      have obs : restrictRows f (observe (W T)) = inv (observe (W G)) := by
        funext r; change bit (f r) (W T) = !(bit r (W G)); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2
        cases ht : T.testBit (rowOf vs w r.val) <;> cases hg : G.testBit r.val <;> simp_all
      rw [obs]; exact fun hc => observe_proper b'.2.2.2.2.2 (by rw [← inv_inv' (observe (W G))]; exact inv_constant hc)
  · cases flip
    · have obs : restrictRows f (observe (W T)) = observe (W G) := by
        funext r; change bit (f r) (W T) = bit r (W G); rw [fe, bit_W]
        exact (by simpa using (hr r.val r.isLt).2 : T.testBit (rowOf vs w r.val) = G.testBit r.val)
      rw [obs]; exact hL
    · have hu : u = true := by simpa using hfu
      have obs : restrictRows f (observe (W T)) = inv (observe (W G)) := by
        funext r; change bit (f r) (W T) = !(bit r (W G)); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2
        cases ht : T.testBit (rowOf vs w r.val) <;> cases hg : G.testBit r.val <;> simp_all
      intro p bank hrp ha
      rw [obs] at ha
      have ha' := avail_inv hu ha
      rw [inv_inv'] at ha'
      exact hL p bank hrp ha'

def opOK (u : Bool) (o : Nat) : Bool := u || Nat.blt o 2
def av (u : Bool) (d : Nat) (P : List Nat) (v : Nat) : Bool :=
  let m := Nat.land v d
  Nat.beq m 0 || Nat.beq m d || P.any (fun x => Nat.beq x m || (u && Nat.beq x (Nat.xor d m)))
def cn (d v : Nat) : Nat :=
  let m := Nat.land v d
  bif Nat.beq m 0 || Nat.beq m d then 1 else 0
def sumc (d : Nat) : List Nat → Nat
  | [] => 0
  | v :: l => Nat.add (cn d v) (sumc d l)
def mkPool (u : Bool) (P : List Nat) : List (Nat × Nat × Nat) → List Nat
  | [] => P
  | c :: cs => mkPool u (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) cs
def initPool (d : Nat) (vs : List Nat) : List Nat := vs.map fun v => Nat.land (xN v) d

abbrev RF (f : Row → Row) (v : Nat) : Wire Row := restrictRows f (observe (W v))
def PS (u : Bool) (f : Row → Row) (bank : List (Wire Row)) (P : List Nat) : Prop := ∀ v ∈ P, Available u bank (RF f v)
theorem rf_apply (f : Row → Row) (v : Nat) (r : Row) : RF f v r = v.testBit (f r).val := bit_W _ _
theorem rf_land {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) : RF f (Nat.land v d) = RF f v := by
  funext r; have h := dom r; rw [bit_W] at h; rw [rf_apply, rf_apply]
  have : (Nat.land v d).testBit (f r).val = (v.testBit (f r).val && d.testBit (f r).val) := Nat.testBit_and ..
  rw [this, h, Bool.and_true]
theorem rf_zero {f : Row → Row} : RF f 0 = fun _ => false := by funext r; rw [rf_apply]; exact Nat.zero_testBit _
theorem rf_dom {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) : RF f d = fun _ => true := by funext r; exact dom r
theorem rf_xor {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (m : Nat) : RF f (Nat.xor d m) = inv (RF f m) := by
  funext r; have h := dom r; rw [bit_W] at h; change RF f (Nat.xor d m) r = !(RF f m r); rw [rf_apply, rf_apply]
  have : (Nat.xor d m).testBit (f r).val = ((d.testBit (f r).val) ^^ (m.testBit (f r).val)) := Nat.testBit_xor ..
  rw [this, h, Bool.true_xor]
theorem cn_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) : cn d v ≤ cost (RF f v) := by
  change (bif (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) then 1 else 0) ≤ _
  cases h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d)
  · exact Nat.zero_le _
  · have c : Constant (RF f v) := by
      rw [← rf_land dom v]; rw [Bool.or_eq_true] at h
      rcases h with h | h
      · rw [Nat.eq_of_beq_eq_true h, rf_zero]; exact ⟨false, rfl⟩
      · rw [Nat.eq_of_beq_eq_true h, rf_dom dom]; exact ⟨true, rfl⟩
    simp only [cost, c, ↓reduceIte]; exact Nat.le_refl 1
theorem av_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P v} (hP : PS u f bank P)
    (h : av u d P v = true) : Available u bank (RF f v) := by
  simp only [av, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at h
  rw [← rf_land dom v]
  rcases h with (h | h) | ⟨x, hx, h | ⟨hu, h⟩⟩
  · rw [Nat.eq_of_beq_eq_true h, rf_zero]; exact Or.inr (Or.inl ⟨false, rfl⟩)
  · rw [Nat.eq_of_beq_eq_true h, rf_dom dom]; exact Or.inr (Or.inl ⟨true, rfl⟩)
  · rw [← Nat.eq_of_beq_eq_true h]; exact hP x hx
  · have e := hP x hx; rw [Nat.eq_of_beq_eq_true h, rf_xor dom] at e
    have e' := avail_inv hu e; rwa [inv_inv'] at e'
theorem pay_nb {u} {f : Row → Row} {roots bank p P} (o a b : Nat) (ho : opOK u o = true) (hr : Reach u roots p bank) (hP : PS u f bank P)
    (ha : Available u bank (RF f a)) (hb : Available u bank (RF f b)) :
    ∃ next, Reach u roots (p + 1) next ∧ PS u f next P ∧ Available u next (RF f (nb o a b)) ∧ ∀ v, Available u bank v → Available u next v := by
  obtain ⟨e, he, heq⟩ := bin_four u o ho
  have hn : RF f (nb o a b) = comb e (RF f a) (RF f b) := by unfold RF; rw [W_nb, heq, obs_bin, restrict_comb]
  obtain ⟨op, x, y, e1, hx, hy, _, _⟩ := comb_prime (d := e) he ha hb
  refine ⟨_, Reach.two op hr hx hy, fun v hv => available_cons _ (hP v hv), ?_, fun v hv => available_cons _ hv⟩
  rw [hn, e1]; exact Or.inl (by simp)
theorem getD_ps {u} {f : Row → Row} {bank P} (hP : PS u f bank P) (i : Nat) : Available u bank (RF f (P.getD i 0)) := by
  rw [List.getD_eq_getElem?_getD]
  cases h : P[i]? with
  | none => exact Or.inr (Or.inl ⟨false, rf_zero⟩)
  | some a => exact hP a (List.mem_of_getElem? h)
theorem mkPool_ok {u} {f : Row → Row} {roots} (cs : List (Nat × Nat × Nat)) {bank p P} (hr : Reach u roots p bank)
    (hP : PS u f bank P) : ∃ next, Reach u roots (p + cs.length) next ∧ PS u f next (mkPool u P cs) := by
  induction cs generalizing bank p P with
  | nil => exact ⟨bank, hr, hP⟩
  | cons c cs ih =>
    have big : ∃ next, Reach u roots (p + 1) next ∧ PS u f next (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) := by
      cases ho : opOK u c.1
      · refine ⟨_, Reach.two false hr (Or.inr (Or.inl ⟨false, rfl⟩)) (Or.inr (Or.inl ⟨false, rfl⟩)), fun v hv => available_cons _ (hP v hv)⟩
      · obtain ⟨next, h1, h2, h3, _⟩ := pay_nb c.1 _ _ ho hr hP (getD_ps hP c.2.1) (getD_ps hP c.2.2)
        refine ⟨next, h1, fun v hv => ?_⟩
        rw [Bool.cond_true] at hv
        rcases List.mem_append.mp hv with hv | hv
        · exact h2 v hv
        · rw [List.mem_singleton.mp hv]; exact h3
    obtain ⟨next, h1, this⟩ := big
    obtain ⟨out, o1, o2⟩ := ih h1 this
    exact ⟨out, by rw [List.length_cons, show p + (cs.length + 1) = p + 1 + cs.length by omega]; exact o1, o2⟩

def bl (b : Bool) : Nat := bif b then 1 else 0
abbrev CutV := Nat × Nat × Nat × List Nat
def avD (u : Bool) (d : Nat) (P : List Nat) (m : Nat) : Bool :=
  let dm := Nat.xor d m
  P.any (fun x => Nat.beq x m || (u && Nat.beq x dm))
def cutRest (u : Bool) (d : Nat) (P : List Nat) : List Nat → Nat → Option Nat
  | [], acc => some acc
  | v :: vs, acc =>
    let m := Nat.land v d
    if Nat.beq m 0 || Nat.beq m d then cutRest u d P vs (Nat.add acc 1)
    else if avD u d P m then cutRest u d P vs acc
    else none
def keepC (d : Nat) (ka : Bool) (a : Nat) : Nat := bif ka then cn d a else 0
def cutEval (u : Bool) (k : Nat) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (c : CutV) : Bool :=
  match cutRest u c.1 c.2.2.2 rest 0 with
  | none => false
  | some s0 =>
    let ma := Nat.land a c.1
    let ca := Nat.beq ma 0 || Nat.beq ma c.1
    if ka && !(ca || avD u c.1 c.2.2.2 ma) then false else
    let mb := Nat.land b c.1
    let cb := Nat.beq mb 0 || Nat.beq mb c.1
    if kb && !(cb || avD u c.1 c.2.2.2 mb) then false else
    let mz := Nat.land z c.1
    let cz := Nat.beq mz 0 || Nat.beq mz c.1
    let sum := Nat.add s0 (Nat.add (bif cz then 1 else 0) (Nat.add (bif ka && ca then 1 else 0) (bif kb && cb then 1 else 0)))
    if cz || avD u c.1 c.2.2.2 mz then Nat.blt (Nat.add k c.2.2.1) (Nat.add c.2.1 sum)
    else (ca || avD u c.1 c.2.2.2 ma) && (cb || avD u c.1 c.2.2.2 mb) &&
      Nat.blt (Nat.add (Nat.add k c.2.2.1) 1) (Nat.add c.2.1 sum)

def kidW (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Sig := W z :: kept ka (W a) (kept kb (W b) (rest.map W))
theorem avD_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P} (hP : PS u f bank P) {v}
    (h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d || avD u d P (Nat.land v d)) = true) :
    Available u bank (RF f v) :=
  av_ok dom hP (by simpa only [av, avD] using h)
theorem cutRest_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P} (hP : PS u f bank P) :
    ∀ (l : List Nat) (acc s0 : Nat), cutRest u d P l acc = some s0 →
      (∀ v ∈ l, Available u bank (RF f v)) ∧ acc + sumc d l = s0
  | [], acc, s0, h => by
    simp only [cutRest, Option.some.injEq] at h
    exact ⟨fun _ hv => (by cases hv), by rw [sumc, Nat.add_zero]; exact h⟩
  | v :: vs, acc, s0, h => by
    unfold cutRest at h; dsimp only at h
    cases hc : Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
      cases ha : avD u d P (Nat.land v d)
      · simp only [ha, Bool.false_eq_true, ↓reduceIte] at h; cases h
      · simp only [ha, ↓reduceIte] at h
        obtain ⟨ih1, ih2⟩ := cutRest_ok dom hP vs acc s0 h
        refine ⟨fun x hx => ?_, ?_⟩
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact avD_ok dom hP (by rw [ha, Bool.or_true])
          · exact ih1 x hx
        · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (sumc d vs)) = s0
          rw [hc]; simp only [Bool.cond_false, Nat.add_eq, Nat.zero_add]; exact ih2
    · simp only [hc, ↓reduceIte] at h
      obtain ⟨ih1, ih2⟩ := cutRest_ok dom hP vs (Nat.add acc 1) s0 h
      refine ⟨fun x hx => ?_, ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact avD_ok dom hP (by rw [hc, Bool.true_or])
        · exact ih1 x hx
      · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (sumc d vs)) = s0
        rw [hc]
        simp only [Bool.cond_true, Nat.add_eq] at ih2 ⊢
        omega
theorem sumc_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (l : List Nat) :
    sumc d l ≤ mass (l.map (RF f)) := by
  induction l with
  | nil => simp [sumc]
  | cons v l ih => rw [List.map_cons, mass_cons]; exact Nat.add_le_add (cn_ok dom v) ih
theorem mass_keep {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (ka : Bool) (a : Nat) (l : List (Wire Row)) :
    keepC d ka a + mass l ≤ mass (kept ka (RF f a) l) := by
  cases ka
  · simp [keepC, kept]
  · simp only [kept, ite_true, mass_cons]; exact Nat.add_le_add_right (cn_ok dom a) _
theorem kid_map (f : Row → Row) (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidW rest a b z ka kb).map observe).map (restrictRows f) =
      RF f z :: kept ka (RF f a) (kept kb (RF f b) (rest.map (RF f))) := by
  cases ka <;> cases kb <;> simp [kidW, kept, List.map_map, Function.comp_def, RF]

def CutP (u : Bool) (_R : List Nat) (T : Nat) (c : CutV) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig) (bank : List (Wire Row)), (∀ r, bit (f r) (W c.1) = true) ∧
    ¬Constant (restrictRows f (observe (W T))) ∧ Reach u (roots.map observe) c.2.2.1 bank ∧ PS u f bank c.2.2.2 ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe (W T))) → c.2.1 ≤ p

theorem cut_sound {u R T c k rest a b o ka kb} (hc : CutP u R T c) (ho : opOK u o = true)
    (nd : (kidW rest a b (nb o a b) ka kb).Nodup)
    (h : cutEval u k rest a b (nb o a b) ka kb c = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ka kb).toFinset := by
  obtain ⟨f, roots, bank, dom, nc, hr, hP, lo⟩ := hc
  unfold cutEval at h
  cases hr0 : cutRest u c.1 c.2.2.2 rest 0 with
  | none => rw [hr0] at h; exact Bool.noConfusion h
  | some s0 =>
    rw [hr0] at h; dsimp only at h
    obtain ⟨h1, hs0⟩ := cutRest_ok dom hP rest 0 s0 hr0
    simp only [Nat.zero_add] at hs0
    set ma := Nat.land a c.1
    set ca := Nat.beq ma 0 || Nat.beq ma c.1
    set mb := Nat.land b c.1
    set cb := Nat.beq mb 0 || Nat.beq mb c.1
    set mz := Nat.land (nb o a b) c.1
    set cz := Nat.beq mz 0 || Nat.beq mz c.1
    have hka : ka = true → (ca || avD u c.1 c.2.2.2 ma) = true := by
      intro hkt; subst hkt; simp only [Bool.true_and] at h
      cases hx : (ca || avD u c.1 c.2.2.2 ma)
      · rw [hx] at h; simp at h
      · rfl
    simp only [show (ka && !(ca || avD u c.1 c.2.2.2 ma)) = false by cases ka with | false => rfl | true => simp [hka rfl], Bool.false_eq_true, ↓reduceIte] at h
    have hkb : kb = true → (cb || avD u c.1 c.2.2.2 mb) = true := by
      intro hkt; subst hkt; simp only [Bool.true_and] at h
      cases hx : (cb || avD u c.1 c.2.2.2 mb)
      · rw [hx] at h; simp at h
      · rfl
    simp only [show (kb && !(cb || avD u c.1 c.2.2.2 mb)) = false by cases kb with | false => rfl | true => simp [hkb rfl], Bool.false_eq_true, ↓reduceIte] at h
    have hsum : s0 + ((bif cz then 1 else 0) + ((bif ka && ca then 1 else 0) + (bif kb && cb then 1 else 0))) =
        (sumc c.1 rest + cn c.1 (nb o a b)) + (keepC c.1 ka a + keepC c.1 kb b) := by
      have e1 : (bif cz then 1 else 0) = cn c.1 (nb o a b) := rfl
      have e2 : (bif ka && ca then 1 else 0) = keepC c.1 ka a := by cases ka <;> rfl
      have e3 : (bif kb && cb then 1 else 0) = keepC c.1 kb b := by cases kb <;> rfl
      rw [← hs0, e1, e2, e3]; omega
    have key : ∃ q bank', Reach u (roots.map observe) q bank' ∧ PS u f bank' c.2.2.2 ∧ Available u bank' (RF f (nb o a b)) ∧
        (∀ v, Available u bank v → Available u bank' v) ∧
        k + q < c.2.1 + ((sumc c.1 rest + cn c.1 (nb o a b)) + (keepC c.1 ka a + keepC c.1 kb b)) := by
      cases hz : cz || avD u c.1 c.2.2.2 mz
      · simp only [hz, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.blt_eq] at h
        obtain ⟨⟨ha', hb'⟩, hlt⟩ := h
        obtain ⟨next, n1, n2, n3, n4⟩ := pay_nb o a b ho hr hP (avD_ok dom hP ha') (avD_ok dom hP hb')
        refine ⟨_, next, n1, n2, n3, n4, ?_⟩
        simp only [Nat.add_eq] at hlt
        rw [hsum] at hlt
        exact hlt
      · simp only [hz, ↓reduceIte, Nat.blt_eq] at h
        refine ⟨_, bank, hr, hP, avD_ok dom hP hz, fun _ h => h, ?_⟩
        simp only [Nat.add_eq] at h
        rw [hsum] at h
        exact h
    obtain ⟨q, bank', r1, r2, r3, hadv, r4⟩ := key
    intro k' hk run
    have supp : supply u bank' (((kidW rest a b (nb o a b) ka kb).map observe).map (restrictRows f)) := by
      rw [kid_map]
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact r3
      have kb' : ∀ v ∈ kept kb (RF f b) (rest.map (RF f)), Available u bank' v := by
        intro v hv
        cases kb
        · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv; exact hadv _ (h1 x hx)
        · rcases List.mem_cons.mp hv with rfl | hv
          · exact avD_ok dom r2 (hkb rfl)
          · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv; exact hadv _ (h1 x hx)
      cases ka
      · exact kb' v hv
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact avD_ok dom r2 (hka rfl)
        · exact kb' v hv
    have bound := projected_bound f (list_run run _ nd rfl) nc r1 supp lo
    rw [kid_map, mass_cons] at bound
    have m1 := mass_keep dom ka a (kept kb (RF f b) (rest.map (RF f)))
    have m2 := mass_keep dom kb b (rest.map (RF f))
    have m3 := sumc_ok dom rest
    have m4 := cn_ok dom (nb o a b)
    omega

theorem disjoint_add_eq_xor (x y : Nat) (h : x &&& y = 0) : x + y = x ^^^ y := by
  induction x using Nat.strong_induction_on generalizing y with
  | ind x ih =>
    by_cases hx : x = 0
    · subst hx; simp
    · have h0 : x.testBit 0 = false ∨ y.testBit 0 = false := by
        have hb := congrArg (fun t => t.testBit 0) h
        simp only [Nat.testBit_and, Nat.zero_testBit, Bool.and_eq_false_iff] at hb
        exact hb
      have hxdiv : (x &&& y) / 2 = (x / 2) &&& (y / 2) := by
        apply Nat.eq_of_testBit_eq; intro i
        simp only [Nat.testBit_div_two, Nat.testBit_and]
      have ih' := ih (x / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hx) (by decide)) (y / 2)
        (by rw [← hxdiv, h])
      have hdiv : (x ^^^ y) / 2 = x / 2 ^^^ y / 2 := by
        apply Nat.eq_of_testBit_eq; intro i
        simp only [Nat.testBit_div_two, Nat.testBit_xor]
      have hmod_x : x % 2 = 0 ∨ x % 2 = 1 := Nat.mod_two_eq_zero_or_one x
      have hmod_y : y % 2 = 0 ∨ y % 2 = 1 := Nat.mod_two_eq_zero_or_one y
      have hxm : (x ^^^ y) % 2 = (x + y) % 2 := by
        have hb : (x ^^^ y).testBit 0 = (x + y).testBit 0 := by
          simp only [Nat.testBit_zero]
          rcases hmod_x with h1 | h1 <;> rcases hmod_y with h2 | h2 <;>
            simp [h1, h2, Nat.add_mod] at h0 ⊢
        simp only [Nat.testBit_zero, decide_eq_decide] at hb
        simp at hb ⊢
      have hc : (x + y) / 2 = x / 2 + y / 2 := by
        rcases hmod_x with h1 | h1 <;> rcases hmod_y with h2 | h2 <;>
          simp [Nat.testBit_zero, h1, h2] at h0 <;> omega
      have hd1 := Nat.div_add_mod (x ^^^ y) 2
      have hd2 := Nat.div_add_mod (x + y) 2
      omega

theorem and_sub_eq_xor (a b : Nat) : b - (a &&& b) = (a &&& b) ^^^ b := by
  have h0 : (a &&& b) &&& ((a &&& b) ^^^ b) = 0 := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  have h1 : (a &&& b) ^^^ ((a &&& b) ^^^ b) = b := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_xor, Nat.testBit_and]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  have hadd := disjoint_add_eq_xor (a &&& b) ((a &&& b) ^^^ b) h0
  rw [h1] at hadd
  omega

theorem sub_land_lt {a b K : Nat} (ha : a < 2 ^ K) : Nat.sub a (Nat.land a b) < 2 ^ K :=
  Nat.lt_of_le_of_lt (Nat.sub_le _ _) ha

theorem sub_land_tb (a b i : Nat) : (Nat.sub a (Nat.land a b)).testBit i = (a.testBit i && !(b.testBit i)) := by
  change (a - (a &&& b)).testBit i = _
  rw [Nat.and_comm a b]
  have he := and_sub_eq_xor b a
  rw [he, Nat.testBit_xor, Nat.testBit_and]
  cases a.testBit i <;> cases b.testBit i <;> rfl

theorem sub_allM_lt {K v : Nat} : Nat.sub (2 ^ K - 1) v < 2 ^ K := by
  change (2 ^ K - 1) - v < 2 ^ K
  have hpos : 0 < 2 ^ K := Nat.two_pow_pos K
  omega

theorem allM_land_eq {K v : Nat} (hv : v < 2 ^ K) : Nat.land (2 ^ K - 1) v = v := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [tb_land, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < K
  · simp [hi]
  · have hv0 : v.testBit i = false := Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) (by omega)))
    simp [hi, hv0]

theorem sub_allM_tb {K v : Nat} (hv : v < 2 ^ K) {i : Nat} (hi : i < K) :
    (Nat.sub (2 ^ K - 1) v).testBit i = !(v.testBit i) := by
  conv_lhs => rw [← allM_land_eq hv]
  rw [sub_land_tb, Nat.testBit_two_pow_sub_one]
  simp [hi]

theorem exists_false_tb_of_lt_ne_all {K m : Nat} (hm : m < 2 ^ K) (hne : Nat.beq m (2 ^ K - 1) = false) :
    ∃ idx < K, m.testBit idx = false := by
  by_contra h
  have hm_eq : m = 2 ^ K - 1 := by
    apply Nat.eq_of_testBit_eq; intro idx
    rw [Nat.testBit_two_pow_sub_one]
    by_cases hlt : idx < K
    · simp only [hlt, decide_true]
      cases hb : m.testBit idx
      · exact False.elim (h ⟨idx, hlt, hb⟩)
      · rfl
    · simp only [hlt, decide_false]
      exact Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (by omega) (by omega)))
  rw [hm_eq, Nat.beq_refl] at hne
  exact Bool.noConfusion hne

def mkRep (N : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => Nat.add 1 (Nat.mul (mkRep N m) (Nat.pow 2 N))

theorem mul_mkRep_lt (N : Nat) : ∀ (m x : Nat), x < 2 ^ N → Nat.mul x (mkRep N m) < 2 ^ (m * N)
  | 0, x, _ => by simp [mkRep]
  | m + 1, x, hx => by
    have ih := mul_mkRep_lt N m x hx
    change x * (1 + mkRep N m * 2 ^ N) < 2 ^ ((m + 1) * N)
    rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm x (mkRep N m), Nat.succ_mul, Nat.pow_add, Nat.mul_comm (2 ^ (m * N)) (2 ^ N)]
    have h1 : x * mkRep N m + 1 ≤ 2 ^ (m * N) := ih
    calc x + mkRep N m * x * 2 ^ N < 2 ^ N + mkRep N m * x * 2 ^ N := Nat.add_lt_add_right hx _
      _ = mkRep N m * x * 2 ^ N + 2 ^ N := Nat.add_comm _ _
      _ = (x * mkRep N m + 1) * 2 ^ N := by rw [Nat.mul_comm (mkRep N m) x, Nat.add_mul, Nat.one_mul]
      _ ≤ 2 ^ (m * N) * 2 ^ N := Nat.mul_le_mul_right _ h1
      _ = 2 ^ N * 2 ^ (m * N) := Nat.mul_comm _ _

theorem mul_mkRep_tb (N : Nat) : ∀ (m x : Nat), x < 2 ^ N → ∀ i j, i < m → j < N →
    (Nat.mul x (mkRep N m)).testBit (i * N + j) = x.testBit j
  | 0, _, _, i, _, hi, _ => by omega
  | m + 1, x, hx, i, j, hi, hj => by
    have e : Nat.mul x (mkRep N (m + 1)) = 2 ^ N * Nat.mul x (mkRep N m) + x := by
      change x * (1 + mkRep N m * 2 ^ N) = _
      rw [Nat.mul_add, Nat.mul_one, Nat.add_comm x, ← Nat.mul_assoc, Nat.mul_comm x (mkRep N m)]
      rw [Nat.mul_comm (mkRep N m) x, Nat.mul_comm (x * mkRep N m) (2 ^ N)]
      rfl
    rw [e, Nat.testBit_two_pow_mul_add _ hx]
    cases i with
    | zero => simp [hj]
    | succ i' =>
      have hge : ¬ (Nat.succ i' * N + j < N) := by
        have h1 : N ≤ Nat.succ i' * N := Nat.le_mul_of_pos_left N (Nat.succ_pos i')
        omega
      simp only [hge, ↓reduceIte]
      rw [Nat.succ_mul, Nat.add_assoc, Nat.add_comm N j, ← Nat.add_assoc, Nat.add_sub_cancel]
      exact mul_mkRep_tb N m x hx i' j (by omega) hj

def packU (blkM N : Nat) (w : Nat) : List Nat → Nat
  | [] => 0
  | p :: ps => Nat.lor (bif tbF w p then blkM else 0) (Nat.mul (packU blkM N w ps) (Nat.pow 2 N))

theorem packU_lt (N w : Nat) : ∀ P : List Nat, packU (Nat.sub (Nat.pow 2 N) 1) N w P < 2 ^ (P.length * N)
  | [] => by simp [packU]
  | p :: ps => by
    have ih := packU_lt N w ps
    unfold packU
    rw [List.length_cons, Nat.succ_mul, tbF_eq]
    apply Nat.or_lt_two_pow
    · have h1 : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N := by
        cases w.testBit p
        · exact Nat.two_pow_pos N
        · change (2 ^ N - 1) < 2 ^ N; exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (Nat.le_add_left N _))
    · change packU (Nat.sub (Nat.pow 2 N) 1) N w ps * 2 ^ N < 2 ^ (ps.length * N + N)
      rw [Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos N)

theorem packU_tb (N w : Nat) : ∀ (P : List Nat) i j (hi : i < P.length) (_hj : j < N),
    (packU (Nat.sub (Nat.pow 2 N) 1) N w P).testBit (i * N + j) = w.testBit P[i]
  | [], _, _, hi, _ => by simp at hi
  | p :: ps, i, j, hi, hj => by
    unfold packU
    rw [tb_lor, tbF_eq]
    have hblk : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N := by
      cases w.testBit p
      · exact Nat.two_pow_pos N
      · change (2 ^ N - 1) < 2 ^ N; exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
    cases i with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero]
      have h2 : (Nat.mul (packU (Nat.sub (Nat.pow 2 N) 1) N w ps) (Nat.pow 2 N)).testBit j = false := by
        change (packU (Nat.sub (Nat.pow 2 N) 1) N w ps * 2 ^ N).testBit j = false
        rw [show packU (Nat.sub (Nat.pow 2 N) 1) N w ps * 2 ^ N = packU (Nat.sub (Nat.pow 2 N) 1) N w ps <<< N from (Nat.shiftLeft_eq _ N).symm]
        rw [Nat.testBit_shiftLeft]; simp [show ¬(j ≥ N) by omega]
      rw [h2, Bool.or_false]
      cases w.testBit p
      · simp [Nat.zero_testBit]
      · simp only [Bool.cond_true]
        change (2 ^ N - 1).testBit j = true
        rw [Nat.testBit_two_pow_sub_one]; simp [hj]
    | succ i' =>
      simp only [List.getElem_cons_succ]
      have h1 : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0).testBit (Nat.succ i' * N + j) = false := by
        apply Nat.testBit_eq_false_of_lt
        refine Nat.lt_of_lt_of_le hblk (Nat.pow_le_pow_right (by omega) ?_)
        have := Nat.le_mul_of_pos_left N (Nat.succ_pos i'); omega
      rw [h1, Bool.false_or]
      change (packU (Nat.sub (Nat.pow 2 N) 1) N w ps * 2 ^ N).testBit (Nat.succ i' * N + j) = _
      rw [show packU (Nat.sub (Nat.pow 2 N) 1) N w ps * 2 ^ N = packU (Nat.sub (Nat.pow 2 N) 1) N w ps <<< N from (Nat.shiftLeft_eq _ N).symm]
      rw [Nat.testBit_shiftLeft, Nat.succ_mul]
      have hge : i' * N + N + j ≥ N := by omega
      rw [decide_eq_true hge, Bool.true_and]
      have hsub : i' * N + N + j - N = i' * N + j := by omega
      rw [hsub]
      exact packU_tb N w ps i' j (by simp at hi; exact hi) hj

def packVraw (w : Nat) : List Nat → Nat
  | [] => 0
  | q :: qs => Nat.lor (bif tbF w q then 1 else 0) (Nat.mul (packVraw w qs) 2)

theorem packVraw_lt (w : Nat) : ∀ Q : List Nat, packVraw w Q < 2 ^ Q.length
  | [] => by simp [packVraw]
  | q :: qs => by
    have ih := packVraw_lt w qs
    unfold packVraw; rw [List.length_cons, Nat.pow_succ, tbF_eq]
    change ((bif w.testBit q then 1 else 0) ||| (packVraw w qs * 2)) < 2 ^ qs.length * 2
    rw [show 2 ^ qs.length * 2 = 2 ^ (qs.length + 1) by rw [Nat.pow_succ]]
    apply Nat.or_lt_two_pow
    · have h1 : (bif w.testBit q then 1 else 0) < 2 ^ 1 := by cases w.testBit q <;> decide
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (by omega))
    · rw [Nat.pow_succ]; exact Nat.mul_lt_mul_of_pos_right ih (by decide)

theorem packVraw_tb (w : Nat) : ∀ (Q : List Nat) j (hj : j < Q.length),
    (packVraw w Q).testBit j = w.testBit Q[j]
  | [], _, hj => by simp at hj
  | q :: qs, j, hj => by
    unfold packVraw; rw [tb_lor, tbF_eq]
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero]
      have h2 : (Nat.mul (packVraw w qs) 2).testBit 0 = false := by
        change (packVraw w qs * 2).testBit 0 = false
        rw [show packVraw w qs * 2 = packVraw w qs <<< 1 from (Nat.shiftLeft_eq _ 1).symm, Nat.testBit_shiftLeft]; simp
      rw [h2, Bool.or_false]
      cases w.testBit q <;> rfl
    | succ j' =>
      simp only [List.getElem_cons_succ]
      have h1 : (bif w.testBit q then 1 else 0).testBit (j' + 1) = false := by
        apply Nat.testBit_eq_false_of_lt
        have : (bif w.testBit q then 1 else 0) < 2 ^ 1 := by cases w.testBit q <;> decide
        exact Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (by omega) (by omega))
      rw [h1, Bool.false_or]
      change (packVraw w qs * 2).testBit (j' + 1) = _
      rw [show packVraw w qs * 2 = packVraw w qs <<< 1 from (Nat.shiftLeft_eq _ 1).symm, Nat.testBit_shiftLeft]
      simp only [show decide (j' + 1 ≥ 1) = true by simp, Bool.true_and, Nat.add_sub_cancel]
      exact packVraw_tb w qs j' (by simp at hj; exact hj)

theorem killMask_sound {T k : Nat} {uB : Bool} {P Q l : List Nat} {mask : Nat}
    (hP : P.all (fun p => Nat.blt p 64 && T.testBit p) = true)
    (hQ : Q.all (fun q => Nat.blt q 64 && !(T.testBit q)) = true)
    (hlt : mask < 2 ^ (P.length * Q.length))
    (hne : Nat.beq mask (2 ^ (P.length * Q.length) - 1) = false)
    (hcov : ∀ i j (_hi : i < P.length) (_hj : j < Q.length), ∀ w ∈ l,
      mask.testBit (i * Q.length + j) = false →
      if uB = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true) :
    Impossible uB (W T) k (l.map W).toFinset := by
  obtain ⟨idx, hidx, htb⟩ := exists_false_tb_of_lt_ne_all hlt hne
  have hQpos : 0 < Q.length := by
    by_contra hq0
    have he0 : Q.length = 0 := by omega
    rw [he0, Nat.mul_zero] at hidx; omega
  let i := idx / Q.length
  let j := idx % Q.length
  have hi : i < P.length := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hidx)
  have hj : j < Q.length := Nat.mod_lt idx hQpos
  have eidx : i * Q.length + j = idx := by rw [Nat.mul_comm]; exact Nat.div_add_mod idx Q.length
  have hpi := List.all_eq_true.mp hP P[i] (List.getElem_mem hi)
  have hqj := List.all_eq_true.mp hQ Q[j] (List.getElem_mem hj)
  simp only [Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hpi hqj
  have hw0 : ∀ w ∈ l, if uB = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true :=
    fun w hw => hcov i j hi hj w hw (eidx.symm ▸ htb)
  intro k' _ run
  cases uB
  · obtain ⟨v, hv, hvp, hvq⟩ := mono_row_difference run rfl (r := ⟨P[i], hpi.1⟩) (s := ⟨Q[j], hqj.1⟩)
      (by rw [bit_W]; exact hpi.2) (by rw [bit_W]; exact hqj.2)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    rw [bit_W] at hvp hvq
    have hwx := hw0 x hx
    simp [hvp, hvq] at hwx
  · obtain ⟨v, hv, hne'⟩ := live_row_difference run (r := ⟨P[i], hpi.1⟩) (s := ⟨Q[j], hqj.1⟩)
      (by rw [bit_W, bit_W, hpi.2, hqj.2]; simp)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    apply hne'; rw [bit_W, bit_W]; exact hw0 x hx

def KWOwn (S : Finset Sig) (T : Sig) (owns : Sig → Row → Row → Prop) : Prop :=
  (∀ p n, bit p T = true → bit n T = false → ∃ v, owns v p n) ∧
  (∀ v p n, owns v p n → v ∈ S ∧ bit p v = true ∧ bit n v = false) ∧
  (∀ v w p n, owns v p n → owns w p n → v = w) ∧
  (∀ v p n p' n', owns v p n → owns v p' n' → owns v p n')
abbrev KWRooms (S : Finset Sig) (T : Sig) := {o : Sig → Row → Row → Prop // KWOwn S T o}
def KWRooms.owns {S T} (H : KWRooms S T) : Sig → Row → Row → Prop := H.1
theorem KWRooms.total {S T} (H : KWRooms S T) : ∀ p n, bit p T = true → bit n T = false → ∃ v, H.owns v p n := H.2.1
theorem KWRooms.valid {S T} (H : KWRooms S T) {v p n} : H.owns v p n → v ∈ S ∧ bit p v = true ∧ bit n v = false := H.2.2.1 v p n
theorem KWRooms.unique {S T} (H : KWRooms S T) {v w p n} : H.owns v p n → H.owns w p n → v = w := H.2.2.2.1 v w p n
theorem KWRooms.rect {S T} (H : KWRooms S T) {v p n p' n'} : H.owns v p n → H.owns v p' n' → H.owns v p n' := H.2.2.2.2 v p n p' n'
theorem kwLeaf (T : Sig) : Nonempty (KWRooms {T} T) := by
  refine ⟨⟨fun v p n => v = T ∧ bit p T = true ∧ bit n T = false, ?_, ?_, ?_, ?_⟩⟩
  · intro p n hp hn; exact ⟨T, rfl, hp, hn⟩
  · rintro v p n ⟨rfl, hp, hn⟩; exact ⟨by simp, hp, hn⟩
  · rintro v w p n ⟨rfl, _⟩ ⟨rfl, _⟩; rfl
  · rintro v p n p' n' ⟨rfl, hp, _⟩ ⟨_, _, hn⟩; exact ⟨rfl, hp, hn⟩
theorem kwFork {T : Sig} {U : Finset Sig} {a b : Sig} {d : Nat} (d01 : d = 0 ∨ d = 1) (hab : a ≠ b) (ha : a ∉ U) (hb : b ∉ U)
    (hz : bin d a b ∉ U) (H : KWRooms (insert (bin d a b) U) T) : Nonempty (KWRooms (insert a (insert b U)) T) := by
  classical
  let z := bin d a b
  let own : Sig → Row → Row → Prop := fun v p n => (v ∈ U ∧ H.owns v p n) ∨
    (H.owns z p n ∧ v = (if d = 0 then (if bit n a = false then a else b) else (if bit p a = true then a else b)))
  have pickU : ∀ (p n : Row), (if d = 0 then (if bit n a = false then a else b) else (if bit p a = true then a else b)) ∉ U := by
    intro p n; split <;> split <;> assumption
  refine ⟨⟨own, ?_, ?_, ?_, ?_⟩⟩
  · intro p n hp hn
    obtain ⟨v, hv⟩ := H.total p n hp hn
    rcases Finset.mem_insert.mp (H.valid hv).1 with e | hm
    · refine ⟨_, Or.inr ⟨?_, rfl⟩⟩; rw [show v = z from e] at hv; exact hv
    · exact ⟨v, Or.inl ⟨hm, hv⟩⟩
  · intro v p n h
    rcases h with ⟨hm, hv⟩ | ⟨hv, rfl⟩
    · exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm), (H.valid hv).2⟩
    · obtain ⟨_, hp, hn⟩ := H.valid hv
      change bit p (bin d a b) = true at hp
      change bit n (bin d a b) = false at hn
      rw [bit_bin] at hp hn
      rcases d01 with rfl | rfl
      · cases pa : bit p a <;> cases na : bit n a <;> cases pb : bit p b <;> cases nb' : bit n b <;> simp_all
      · cases pa : bit p a <;> cases na : bit n a <;> cases pb : bit p b <;> cases nb' : bit n b <;> simp_all
  · intro v w p n h1 h2
    rcases h1 with ⟨vU, hv⟩ | ⟨hv, rfl⟩ <;> rcases h2 with ⟨wU, hw⟩ | ⟨hw, rfl⟩
    · exact H.unique hv hw
    · exact absurd (show z ∈ U by rw [← H.unique hv hw]; exact vU) hz
    · exact absurd (show z ∈ U by rw [← H.unique hw hv]; exact wU) hz
    · rfl
  · intro v p n p' n' h1 h2
    rcases h1 with ⟨vU, hv⟩ | ⟨hv, e1⟩ <;> rcases h2 with ⟨wU, hw⟩ | ⟨hw, e2⟩
    · exact Or.inl ⟨vU, H.rect hv hw⟩
    · exact absurd (e2 ▸ vU) (pickU p' n')
    · exact absurd (e1 ▸ wU) (pickU p n)
    · refine Or.inr ⟨H.rect hv hw, ?_⟩
      by_cases h : d = 0
      · rw [if_pos h] at e2 ⊢; exact e2
      · rw [if_neg h] at e1 ⊢; exact e1
theorem kwTight {T : Sig} {k : Nat} {S : Finset Sig} (run : Live false T k S) (tight : S.card = k + 1) :
    Nonempty (KWRooms S T) := by
  induction k generalizing S with
  | zero => obtain ⟨rfl, _⟩ := run; exact kwLeaf T
  | succ k ih =>
    obtain ⟨U, a, b, d, hd, rfl, _, _, hab, hfresh, tail⟩ := run
    have fresh : bin d a b ∉ U := fun h => hfresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have li := live_size tail
    rw [Finset.card_insert_of_notMem fresh] at li
    have le1 := Finset.card_insert_le a (insert b U)
    have le2 := Finset.card_insert_le b U
    have ha : a ∉ U := by intro h; rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem h : a ∈ insert b U)] at tight; omega
    have hb : b ∉ U := by intro h; rw [Finset.insert_eq_of_mem h] at tight le1; omega
    have eq : (insert (bin d a b) U).card = k + 1 := by rw [Finset.card_insert_of_notMem fresh]; omega
    obtain ⟨H⟩ := ih tail eq
    have d01 : d = 0 ∨ d = 1 := by
      rcases hd with h | ⟨h, _⟩
      · omega
      · exact Bool.noConfusion h
    exact kwFork d01 hab ha hb fresh H

def only (l : List Nat) (p n a : Nat) : Bool :=
  Nat.blt p 64 && Nat.blt n 64 && l.all (fun x => !(Nat.testBit x p) || Nat.testBit x n || Nat.beq x a)
abbrev KwD := Nat × Nat × Nat × Nat × Nat × Nat
abbrev KwM := Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Bool
def mkKwM (q : KwD) : KwM :=
  let ep0 := Nat.pow 2 q.1
  let en0 := Nat.pow 2 q.2.1
  (Nat.lor ep0 (Nat.pow 2 q.2.2.1), ep0,
   Nat.lor (Nat.pow 2 q.2.2.2.1) en0, Nat.pow 2 q.2.2.2.1,
   Nat.lor ep0 (Nat.pow 2 q.2.2.2.2.1),
   Nat.lor (Nat.pow 2 q.2.2.2.2.2) en0, Nat.pow 2 q.2.2.2.2.2,
   Nat.lor ep0 en0,
   Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1)
def kwScan (m1 e1 m2 e2 : Nat) : Nat → List Nat → Bool × Nat
  | a, [] => (true, a)
  | a, w :: ws =>
    if Nat.beq (Nat.land w m1) e1 || Nat.beq (Nat.land w m2) e2 then
      if Nat.beq a 0 then kwScan m1 e1 m2 e2 w ws
      else if Nat.beq a w then kwScan m1 e1 m2 e2 a ws
      else (false, 0)
    else kwScan m1 e1 m2 e2 a ws
def kwOK (T : Nat) (q : KwD) : Bool :=
  Nat.blt q.1 64 && Nat.blt q.2.1 64 && Nat.blt q.2.2.1 64 &&
  Nat.blt q.2.2.2.1 64 && Nat.blt q.2.2.2.2.1 64 && Nat.blt q.2.2.2.2.2 64 &&
  tbF T q.1 && tbF T q.2.2.2.1 && tbF T q.2.2.2.2.2 &&
  !(tbF T q.2.1) && !(tbF T q.2.2.1) && !(tbF T q.2.2.2.2.1)
def kwFast (l : List Nat) (q : KwM) : Bool :=
  let r1 := kwScan q.1 q.2.1 q.2.2.1 q.2.2.2.1 0 l
  r1.1 && (bif q.2.2.2.2.2.2.2.2 then !(Nat.beq (Nat.land r1.2 q.2.2.2.2.2.2.2.1) q.2.1)
    else let r2 := kwScan q.2.2.2.2.1 q.2.1 q.2.2.2.2.2.1 q.2.2.2.2.2.2.1 0 l
      r2.1 && !(Nat.beq r1.2 r2.2))

theorem only_own {l : List Nat} {T p n a : Nat} (H : KWRooms ((l.map W).toFinset) (W T))
    (h : only l p n a = true) (tp : T.testBit p = true) (tn : T.testBit n = false) :
    ∃ (hp : p < 64) (hn : n < 64), H.owns (W a) ⟨p, hp⟩ ⟨n, hn⟩ := by
  simp only [only, Bool.and_eq_true, Nat.blt_eq, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨hp, hn⟩, hl⟩ := h
  refine ⟨hp, hn, ?_⟩
  obtain ⟨v, hv⟩ := H.total ⟨p, hp⟩ ⟨n, hn⟩ (by rw [bit_W]; exact tp) (by rw [bit_W]; exact tn)
  obtain ⟨hm, h1, h2⟩ := H.valid hv
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
  rw [bit_W] at h1 h2
  rcases hl x hx with (h | h) | h
  · rw [h] at h1; exact Bool.noConfusion h1
  · rw [h] at h2; exact Bool.noConfusion h2
  · rw [Nat.eq_of_beq_eq_true h] at hv; exact hv

theorem shl1_tb_self (p : Nat) : (Nat.pow 2 p).testBit p = true := by
  change (2 ^ p).testBit p = true; rw [Nat.testBit_two_pow]; simp
theorem shl1_tb_ne {p i : Nat} (h : i ≠ p) : (Nat.pow 2 p).testBit i = false := by
  change (2 ^ p).testBit i = false; rw [Nat.testBit_two_pow]; simp [Ne.symm h]
theorem shl1_ne_zero (p : Nat) : Nat.pow 2 p ≠ 0 :=
  Nat.ne_of_gt (Nat.two_pow_pos p)

theorem bitPair_eq {p q : Nat} (hpq : p ≠ q) (w : Nat) :
    Nat.beq (Nat.land w (Nat.lor (Nat.pow 2 p) (Nat.pow 2 q))) (Nat.pow 2 p) = (w.testBit p && !(w.testBit q)) := by
  cases hwp : w.testBit p <;> cases hwq : w.testBit q
  · simp only [Bool.false_and]
    by_contra h; simp only [Bool.not_eq_false] at h
    have e := congrArg (fun x => x.testBit p) (Nat.eq_of_beq_eq_true h)
    rw [tb_land, hwp, Bool.false_and, shl1_tb_self] at e; exact Bool.noConfusion e
  · simp only [Bool.false_and]
    by_contra h; simp only [Bool.not_eq_false] at h
    have e := congrArg (fun x => x.testBit p) (Nat.eq_of_beq_eq_true h)
    rw [tb_land, hwp, Bool.false_and, shl1_tb_self] at e; exact Bool.noConfusion e
  · simp only [Bool.true_and, Bool.not_false]
    have heq : Nat.land w (Nat.lor (Nat.pow 2 p) (Nat.pow 2 q)) = Nat.pow 2 p := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [tb_land, tb_lor]
      by_cases hip : i = p
      · subst hip; rw [hwp, shl1_tb_self]; simp
      · by_cases hiq : i = q
        · subst hiq; rw [hwq, shl1_tb_ne hip]; simp
        · rw [shl1_tb_ne hip, shl1_tb_ne hiq, Bool.or_false, Bool.and_false]
    rw [heq, Nat.beq_refl]
  · simp only [Bool.true_and, Bool.not_true]
    by_contra h; simp only [Bool.not_eq_false] at h
    have e := congrArg (fun x => x.testBit q) (Nat.eq_of_beq_eq_true h)
    rw [tb_land, tb_lor, hwq, shl1_tb_self, Bool.or_true, Bool.true_and, shl1_tb_ne hpq.symm] at e
    exact Bool.noConfusion e

theorem kwScan_ok {m1 e1 m2 e2 : Nat} (he1 : e1 ≠ 0) (he2 : e2 ≠ 0) :
    ∀ (ws : List Nat) (a : Nat),
    (kwScan m1 e1 m2 e2 a ws).1 = true →
    (a ≠ 0 → (kwScan m1 e1 m2 e2 a ws).2 = a) ∧
    (∀ w ∈ ws, (Nat.beq (Nat.land w m1) e1 = true ∨ Nat.beq (Nat.land w m2) e2 = true) → w = (kwScan m1 e1 m2 e2 a ws).2) ∧
    ((kwScan m1 e1 m2 e2 a ws).2 = 0 ∨ (kwScan m1 e1 m2 e2 a ws).2 = a ∨ (kwScan m1 e1 m2 e2 a ws).2 ∈ ws) := by
  intro ws
  induction ws with
  | nil =>
    intro a _
    exact ⟨fun _ => rfl, fun _ hw => False.elim (by cases hw), Or.inr (Or.inl rfl)⟩
  | cons w ws ih =>
    intro a h
    unfold kwScan at h ⊢
    cases hc : (Nat.beq (Nat.land w m1) e1 || Nat.beq (Nat.land w m2) e2)
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h ⊢
      have hc' : Nat.beq (Nat.land w m1) e1 = false ∧ Nat.beq (Nat.land w m2) e2 = false := Bool.or_eq_false_iff.mp hc
      obtain ⟨ih1, ih2, ih3⟩ := ih a h
      refine ⟨ih1, fun x hx hcx => ?_, ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · rcases hcx with hcx | hcx <;> [rw [hc'.1] at hcx; rw [hc'.2] at hcx] <;> exact Bool.noConfusion hcx
        · exact ih2 x hx hcx
      · rcases ih3 with h3 | h3 | h3
        · exact Or.inl h3
        · exact Or.inr (Or.inl h3)
        · exact Or.inr (Or.inr (List.mem_cons_of_mem _ h3))
    · simp only [hc, ↓reduceIte] at h ⊢
      have hw0 : w ≠ 0 := by
        intro hw
        rcases Bool.or_eq_true _ _ |>.mp hc with h1 | h2
        · have e := Nat.eq_of_beq_eq_true h1; rw [hw] at e; change (0 &&& m1) = e1 at e; rw [Nat.zero_and] at e; exact he1 e.symm
        · have e := Nat.eq_of_beq_eq_true h2; rw [hw] at e; change (0 &&& m2) = e2 at e; rw [Nat.zero_and] at e; exact he2 e.symm
      cases ha0 : Nat.beq a 0
      · simp only [ha0, Bool.false_eq_true, ↓reduceIte] at h ⊢
        cases haw : Nat.beq a w
        · simp only [haw, Bool.false_eq_true, ↓reduceIte] at h
        · simp only [haw, ↓reduceIte] at h ⊢
          have eaw : a = w := Nat.eq_of_beq_eq_true haw
          obtain ⟨ih1, ih2, ih3⟩ := ih a h
          refine ⟨ih1, fun x hx hcx => ?_, ?_⟩
          · rcases List.mem_cons.mp hx with rfl | hx
            · exact eaw.symm.trans (ih1 (fun h0 => by rw [h0, Nat.beq_refl] at ha0; exact Bool.noConfusion ha0)).symm
            · exact ih2 x hx hcx
          · rcases ih3 with h3 | h3 | h3
            · exact Or.inl h3
            · exact Or.inr (Or.inl h3)
            · exact Or.inr (Or.inr (List.mem_cons_of_mem _ h3))
      · simp only [ha0, ↓reduceIte] at h ⊢
        have ea0 : a = 0 := Nat.eq_of_beq_eq_true ha0
        obtain ⟨ih1, ih2, _⟩ := ih w h
        have hrw : (kwScan m1 e1 m2 e2 w ws).2 = w := ih1 hw0
        refine ⟨fun ha => absurd ea0 ha, fun x hx hcx => ?_, Or.inr (Or.inr (by rw [hrw]; exact List.mem_cons_self ..))⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hrw.symm
        · exact ih2 x hx hcx

theorem only_of_cov {p n a : Nat} (hp : p < 64) (hn : n < 64) (hpn : p ≠ n) (l : List Nat)
    (h : ∀ w ∈ l, Nat.beq (Nat.land w (Nat.lor (Nat.pow 2 p) (Nat.pow 2 n))) (Nat.pow 2 p) = true → w = a) :
    only l p n a = true := by
  simp only [only, Bool.and_eq_true, Nat.blt_eq, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true']
  refine ⟨⟨hp, hn⟩, fun w hw => ?_⟩
  cases hwp : w.testBit p
  · left; left; rfl
  · cases hwn : w.testBit n
    · right; rw [h w hw (by rw [bitPair_eq hpn, hwp, hwn]; rfl), Nat.beq_refl]
    · left; right; rfl

theorem kw_sound {T k : Nat} {l : List Nat} (nd : (l.map W).Nodup) (size : l.length = k + 1) (lt : ∀ x ∈ l, x < 2 ^ 64) (q : KwD)
    (hT : kwOK T q = true) (h : kwFast l (mkKwM q) = true) : Impossible false (W T) k (l.map W).toFinset := by
  intro k' hk run
  have lb := live_size run
  rw [List.toFinset_card_of_nodup nd, List.length_map] at lb
  obtain ⟨H⟩ := kwTight run (by rw [List.toFinset_card_of_nodup nd, List.length_map]; omega)
  simp only [kwOK, tbF_eq, Bool.and_eq_true, Bool.not_eq_true', Nat.blt_eq] at hT
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp, hn⟩, hq1⟩, hp1⟩, hq2⟩, hp2⟩, t1⟩, t2⟩, t3⟩, t4⟩, t5⟩, t6⟩ := hT
  have ne_T : ∀ x y, T.testBit x = true → T.testBit y = false → x ≠ y := fun x y hx hy e => by
    subst e; rw [hx] at hy; exact Bool.noConfusion hy
  have pq1 : q.1 ≠ q.2.2.1 := ne_T _ _ t1 t5
  have p1n : q.2.2.2.1 ≠ q.2.1 := ne_T _ _ t2 t4
  have pq2 : q.1 ≠ q.2.2.2.2.1 := ne_T _ _ t1 t6
  have p2n : q.2.2.2.2.2 ≠ q.2.1 := ne_T _ _ t3 t4
  have pn : q.1 ≠ q.2.1 := ne_T _ _ t1 t4
  unfold kwFast mkKwM at h
  dsimp only at h
  rw [Bool.and_eq_true] at h
  obtain ⟨hr1, hrest⟩ := h
  obtain ⟨_, cov1, mem1_r⟩ := kwScan_ok (shl1_ne_zero q.1) (shl1_ne_zero q.2.2.2.1) l 0 hr1
  have ho1 := only_of_cov hp hq1 pq1 l (fun w hw hc => cov1 w hw (Or.inl hc))
  have ho2 := only_of_cov hp1 hn p1n l (fun w hw hc => cov1 w hw (Or.inr hc))
  obtain ⟨_, _, o1⟩ := only_own H ho1 t1 t5
  obtain ⟨_, _, o2⟩ := only_own H ho2 t2 t4
  have own := H.rect o1 o2
  have r1_lt : (kwScan (Nat.lor (Nat.pow 2 q.1) (Nat.pow 2 q.2.2.1)) (Nat.pow 2 q.1)
      (Nat.lor (Nat.pow 2 q.2.2.2.1) (Nat.pow 2 q.2.1)) (Nat.pow 2 q.2.2.2.1) 0 l).2 < 2 ^ 64 := by
    rcases mem1_r with h0 | h0 | hm
    · rw [h0]; exact Nat.two_pow_pos 64
    · rw [h0]; exact Nat.two_pow_pos 64
    · exact lt _ hm
  cases hc : (Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1)
  · rw [hc, Bool.cond_false, Bool.and_eq_true, Bool.not_eq_true'] at hrest
    obtain ⟨hr2, hneq⟩ := hrest
    obtain ⟨_, cov2, mem2_r⟩ := kwScan_ok (shl1_ne_zero q.1) (shl1_ne_zero q.2.2.2.2.2) l 0 hr2
    have ho3 := only_of_cov hp hq2 pq2 l (fun w hw hc => cov2 w hw (Or.inl hc))
    have ho4 := only_of_cov hp2 hn p2n l (fun w hw hc => cov2 w hw (Or.inr hc))
    obtain ⟨_, _, o3⟩ := only_own H ho3 t1 t6
    obtain ⟨_, _, o4⟩ := only_own H ho4 t3 t4
    have ee := H.unique own (H.rect o3 o4)
    have r2_lt : (kwScan (Nat.lor (Nat.pow 2 q.1) (Nat.pow 2 q.2.2.2.2.1)) (Nat.pow 2 q.1)
        (Nat.lor (Nat.pow 2 q.2.2.2.2.2) (Nat.pow 2 q.2.1)) (Nat.pow 2 q.2.2.2.2.2) 0 l).2 < 2 ^ 64 := by
      rcases mem2_r with h0 | h0 | hm
      · rw [h0]; exact Nat.two_pow_pos 64
      · rw [h0]; exact Nat.two_pow_pos 64
      · exact lt _ hm
    have := W_inj r1_lt r2_lt ee
    rw [this, Nat.beq_refl] at hneq
    exact Bool.noConfusion hneq
  · rw [hc, Bool.cond_true, Bool.not_eq_true', bitPair_eq pn] at hrest
    have v := (H.valid own).2
    rw [bit_W, bit_W] at v
    rw [v.1, v.2] at hrest
    exact Bool.noConfusion hrest

def hiM : Nat → Nat
  | 0 => 2459565876494606882 | 1 => 868082074056920076 | 2 => 67555025218437360
  | 3 => 280375465148160 | _ => 4294901760
def loM : Nat → Nat
  | 0 => 4919131752989213764 | 1 => 3472328296227680304 | 2 => 1080880403494997760
  | 3 => 71776119077928960 | _ => 281470681743360
def keM : Nat → Nat
  | 0 => 11068046444225730969 | 1 => 14106333703424951235 | 2 => 17298308644996116495
  | 3 => 18374687579166474495 | _ => 18446462598732906495
def shM : Nat → Nat | 0 => 1 | 1 => 2 | 2 => 4 | 3 => 8 | _ => 16
def swapN (i v : Nat) : Nat :=
  Nat.lor (Nat.lor (Nat.land v (keM i)) (Nat.land v (hiM i) <<< shM i)) (Nat.land v (loM i) >>> shM i)
def sig (i : Nat) (r : Row) : Row :=
  if (hiM i).testBit r.val then Fin.ofNat 64 (r.val + shM i) else
    if (loM i).testBit r.val then Fin.ofNat 64 (r.val - shM i) else r
def swapFacts (i : Nat) (r : Row) : Prop :=
  ((keM i).testBit r.val = true ∧ (sig i r).val = r.val ∧ (decide (shM i ≤ r.val) && (hiM i).testBit (r.val - shM i)) = false ∧ (loM i).testBit (shM i + r.val) = false) ∨
  ((keM i).testBit r.val = false ∧ shM i ≤ r.val ∧ (sig i r).val = r.val - shM i ∧ (hiM i).testBit (r.val - shM i) = true ∧ (loM i).testBit (shM i + r.val) = false) ∨
  ((keM i).testBit r.val = false ∧ (sig i r).val = shM i + r.val ∧ (decide (shM i ≤ r.val) && (hiM i).testBit (r.val - shM i)) = false ∧ (loM i).testBit (shM i + r.val) = true)
theorem swap_facts : ∀ (i : Fin 5) (r : Row), swapFacts i.val r ∧ sig i.val (sig i.val r) = r := by
  unfold swapFacts; decide +kernel
theorem swap_ok (i : Nat) (hi : i < 5) (v : Nat) : W (swapN i v) = rename (sig i) (W v) := by
  apply bit_ext; intro r; rw [bit_W, bit_rename, bit_W]
  have e : (swapN i v).testBit r.val = (((v.testBit r.val && (keM i).testBit r.val) ||
      (decide (shM i ≤ r.val) && (v.testBit (r.val - shM i) && (hiM i).testBit (r.val - shM i)))) ||
      (v.testBit (shM i + r.val) && (loM i).testBit (shM i + r.val))) := by
    have s1 : ((Nat.land v (hiM i) <<< shM i).testBit r.val) =
        (decide (shM i ≤ r.val) && (Nat.land v (hiM i)).testBit (r.val - shM i)) := by
      simpa only [ge_iff_le] using Nat.testBit_shiftLeft (Nat.land v (hiM i))
    have s2 : ((Nat.land v (loM i) >>> shM i).testBit r.val) =
        (Nat.land v (loM i)).testBit (shM i + r.val) :=
      Nat.testBit_shiftRight (Nat.land v (loM i))
    unfold swapN; rw [tb_lor, tb_lor, s1, s2, tb_land, tb_land, tb_land]
  rw [e]
  rcases (swap_facts ⟨i, hi⟩ r).1 with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, h4⟩
  · change (sig i r).val = r.val at h2; rw [h2]; simp only [] at h1 h3 h4; rw [h1, h4]
    cases hd : decide (shM i ≤ r.val)
    · simp
    · rw [hd, Bool.true_and] at h3; rw [h3]; simp
  · change (sig i r).val = r.val - shM i at h3; rw [h3]; simp only [] at h1 h2 h4 h5; rw [h1, h4, h5, decide_eq_true h2]; simp
  · change (sig i r).val = shM i + r.val at h2; rw [h2]; simp only [] at h1 h3 h4; rw [h1, h4]
    cases hd : decide (shM i ≤ r.val)
    · simp
    · rw [hd, Bool.true_and] at h3; rw [h3]; simp
def permN (l : List Nat) (v : Nat) : Nat := l.foldl (fun v i => swapN i v) v
theorem permN_inj : ∀ (l : List Nat) (_hl : ∀ i ∈ l, i < 5) {a b : Nat}, W (permN l a) = W (permN l b) → W a = W b
  | [], _, _, _, h => h
  | i :: l, hl, a, b, h => by
    have hi : i < 5 := hl i (by simp)
    have hl' : ∀ j ∈ l, j < 5 := fun j hj => hl j (by simp [hj])
    have e : W (swapN i a) = W (swapN i b) := permN_inj l hl' h
    rw [swap_ok i hi a, swap_ok i hi b] at e
    apply bit_ext; intro r
    have e' := congrArg (bit (sig i r)) e
    rw [bit_rename, bit_rename, (swap_facts ⟨i, hi⟩ r).2] at e'
    exact e'
def symOK (T : Nat) (l : List Nat) : Bool := l.all (fun i => Nat.blt i 5) && Nat.beq (permN l T) T
theorem perm_sound {u T k} (l : List Nat) (hT : symOK T l = true) (s : List Nat)
    (h : Impossible u (W T) k ((s.map (permN l)).map W).toFinset) : Impossible u (W T) k (s.map W).toFinset := by
  simp only [symOK, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at hT
  have hp : ∀ (l : List Nat) (hl : ∀ i ∈ l, i < 5) (T : Nat) (s : List Nat)
      (h : Impossible u (W (permN l T)) k ((s.map (permN l)).map W).toFinset),
      Impossible u (W T) k (s.map W).toFinset := by
    intro l
    induction l with
    | nil => intro _ _ s hs; simpa [show (permN [] : Nat → Nat) = id from rfl] using hs
    | cons i l ih =>
      intro hl T s h
      have hi : i < 5 := hl i (by simp)
      have hl' : ∀ j ∈ l, j < 5 := fun j hj => hl j (by simp [hj])
      have hs' : Impossible u (W (swapN i T)) k ((s.map (swapN i)).map W).toFinset := by
        apply ih hl' (swapN i T) (s.map (swapN i))
        have e1 : (s.map (swapN i)).map (permN l) = s.map (permN (i :: l)) := by rw [List.map_map]; rfl
        have e2 : permN l (swapN i T) = permN (i :: l) T := rfl
        rw [e1, e2]; exact h
      intro k' hk run
      have onto : Function.Surjective (sig i) := fun r => ⟨sig i r, (swap_facts ⟨i, hi⟩ r).2⟩
      have r2 := live_rename run (sig i) onto
      rw [← swap_ok i hi T] at r2
      apply hs' k' hk
      have e : ((s.map (swapN i)).map W).toFinset = (s.map W).toFinset.image (rename (sig i)) := by
        ext v; simp only [List.mem_toFinset, List.mem_map, Finset.mem_image, exists_exists_and_eq_and, swap_ok i hi]
      rw [e]; exact r2
  apply hp l hT.1 T s
  rw [Nat.eq_of_beq_eq_true hT.2]; exact h

def mem1 (z : Nat) (l : List Nat) : Bool := l.any fun x => Nat.beq x z

def kidRaw (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Nat :=
  z :: (bif ka then a :: (bif kb then b :: rest else rest) else bif kb then b :: rest else rest)
theorem kidRaw_fin (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidRaw rest a b z ka kb).map W).toFinset = (kidW rest a b z ka kb).toFinset := by
  ext v; cases ka <;> cases kb <;> simp [kidRaw, kidW, kept]
theorem kidRaw_len (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    (kidRaw rest a b z ka kb).length = (kidW rest a b z ka kb).length := by
  cases ka <;> cases kb <;> simp [kidRaw, kidW, kept]
theorem mem_kidRaw {rest : List Nat} {a b z x : Nat} {ka kb : Bool} (hx : x ∈ kidRaw rest a b z ka kb) :
    x = z ∨ (ka = true ∧ x = a) ∨ (kb = true ∧ x = b) ∨ x ∈ rest := by
  cases ka <;> cases kb <;> simp [kidRaw] at hx <;> tauto
theorem kidRaw_nd {rest : List Nat} {a b z : Nat} {ka kb : Bool} (nk : (kidW rest a b z ka kb).Nodup) :
    ((kidRaw rest a b z ka kb).map W).Nodup := by
  apply List.dedup_eq_self.mp; apply (List.dedup_sublist _).eq_of_length
  have c1 : ((kidRaw rest a b z ka kb).map W).toFinset.card = (kidW rest a b z ka kb).length := by
    rw [kidRaw_fin, List.toFinset_card_of_nodup nk]
  rw [List.card_toFinset] at c1; rw [c1, List.length_map, kidRaw_len]

def nth : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n + 1 => nth xs n
theorem nth_mem : ∀ {l : List α} {n : Nat} {x : α}, nth l n = some x → x ∈ l
  | [], _, _, h => by cases h
  | _ :: _, 0, _, h => by cases h; exact List.mem_cons_self ..
  | _ :: _, _ + 1, _, h => List.mem_cons_of_mem _ (nth_mem h)

def grp16 : Nat → List α → List α → List (List α)
  | _, acc, [] => bif acc.isEmpty then [] else [acc.reverse]
  | 0, acc, x :: xs => acc.reverse :: grp16 15 [x] xs
  | n + 1, acc, x :: xs => grp16 n (x :: acc) xs
def toC16 (l : List α) : List (List α) := grp16 16 [] l
theorem grp16_mem {l : List α} : ∀ {k : Nat} {acc : List α} {b : List α} {x : α},
    b ∈ grp16 k acc l → x ∈ b → x ∈ acc ∨ x ∈ l := by
  induction l with
  | nil =>
    intro k acc b x hb hx; unfold grp16 at hb
    cases he : acc.isEmpty
    · rw [he, Bool.cond_false, List.mem_singleton] at hb; subst hb; exact Or.inl (List.mem_reverse.mp hx)
    · rw [he, Bool.cond_true] at hb; cases hb
  | cons y ys ih =>
    intro k acc b x hb hx
    cases k with
    | zero =>
      unfold grp16 at hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact Or.inl (List.mem_reverse.mp hx)
      · rcases ih hb hx with h | h
        · rw [List.mem_singleton] at h; subst h; exact Or.inr (List.mem_cons_self ..)
        · exact Or.inr (List.mem_cons_of_mem _ h)
    | succ n =>
      unfold grp16 at hb
      rcases ih hb hx with h | h
      · rcases List.mem_cons.mp h with rfl | h
        · exact Or.inr (List.mem_cons_self ..)
        · exact Or.inl h
      · exact Or.inr (List.mem_cons_of_mem _ h)
theorem toC16_mem {l b : List α} {x : α} (hb : b ∈ toC16 l) (hx : x ∈ b) : x ∈ l := by
  rcases grp16_mem hb hx with h | h
  · cases h
  · exact h
def get16 (cs : List (List α)) (i : Nat) : Option α :=
  match nth cs (Nat.div i 16) with
  | some blk => nth blk (Nat.mod i 16)
  | none => none
theorem get16_mem {l : List α} {i : Nat} {x : α} (h : get16 (toC16 l) i = some x) : x ∈ l := by
  unfold get16 at h
  cases hb : nth (toC16 l) (Nat.div i 16) with
  | none => rw [hb] at h; cases h
  | some blk => rw [hb] at h; exact toC16_mem (nth_mem hb) (nth_mem h)

def get16D (cs : List (List Nat)) (i : Nat) : Nat :=
  match get16 cs i with | some v => v | none => 0

def unpack16 : List Nat → List Nat
  | [] => []
  | w :: ws =>
    let w1 := Nat.div w 16; let w2 := Nat.div w1 16; let w3 := Nat.div w2 16
    let w4 := Nat.div w3 16; let w5 := Nat.div w4 16; let w6 := Nat.div w5 16
    let w7 := Nat.div w6 16; let w8 := Nat.div w7 16; let w9 := Nat.div w8 16
    let w10 := Nat.div w9 16; let w11 := Nat.div w10 16; let w12 := Nat.div w11 16
    let w13 := Nat.div w12 16; let w14 := Nat.div w13 16; let w15 := Nat.div w14 16
    Nat.mod w 16 :: Nat.mod w1 16 :: Nat.mod w2 16 :: Nat.mod w3 16 ::
    Nat.mod w4 16 :: Nat.mod w5 16 :: Nat.mod w6 16 :: Nat.mod w7 16 ::
    Nat.mod w8 16 :: Nat.mod w9 16 :: Nat.mod w10 16 :: Nat.mod w11 16 ::
    Nat.mod w12 16 :: Nat.mod w13 16 :: Nat.mod w14 16 :: w15 :: unpack16 ws

def pushRep (v : Nat) : Nat → List Nat → List Nat
  | 0, acc => acc
  | n + 1, acc => pushRep v n (v :: acc)

def rdNib (pal : List (List Nat)) (prev : Nat) : Nat → List Nat → List Nat → List Nat
  | 0, _, acc => acc.reverse
  | _ + 1, [], acc => acc.reverse
  | n + 1, b :: bs, acc =>
    if Nat.blt b 11 then
      let h := get16D pal b
      rdNib pal h n bs (h :: acc)
    else if Nat.blt b 14 then
      match bs with
      | x :: rest =>
        let h := get16D pal (Nat.add 11 (Nat.add (Nat.mul 16 (Nat.sub b 11)) x))
        rdNib pal h n rest (h :: acc)
      | [] => acc.reverse
    else if Nat.beq b 14 then
      match bs with
      | r :: rest =>
        if Nat.beq r 15 then
          match rest with
          | r0 :: r1 :: rest2 =>
            rdNib pal prev n rest2 (pushRep prev (Nat.add 17 (Nat.add r0 (Nat.mul 16 r1))) acc)
          | _ => acc.reverse
        else rdNib pal prev n rest (pushRep prev (Nat.add r 2) acc)
      | [] => acc.reverse
    else
      match bs with
      | a :: rest =>
        if Nat.blt a 13 then
          match rest with
          | b2 :: rest2 =>
            let h := get16D pal (Nat.add 59 (Nat.add (Nat.mul 16 a) b2))
            rdNib pal h n rest2 (h :: acc)
          | [] => acc.reverse
        else if Nat.beq a 13 then
          match rest with
          | n0 :: n1 :: n2 :: rest2 =>
            let h := Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0)))
            rdNib pal h n rest2 (h :: acc)
          | _ => acc.reverse
        else if Nat.beq a 14 then
          match rest with
          | n0 :: n1 :: n2 :: n3 :: rest2 =>
            let h := Nat.add n3 (Nat.mul 16 (Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0)))))
            rdNib pal h n rest2 (h :: acc)
          | _ => acc.reverse
        else
          match rest with
          | n0 :: n1 :: n2 :: n3 :: n4 :: n5 :: rest2 =>
            let h := Nat.add n5 (Nat.mul 16 (Nat.add n4 (Nat.mul 16 (Nat.add n3 (Nat.mul 16 (Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0)))))))))
            rdNib pal h n rest2 (h :: acc)
          | _ => acc.reverse
      | [] => acc.reverse

def decHints (pal : List (List Nat)) (tokens : Nat) (ws : List Nat) : List Nat :=
  rdNib pal 0 tokens (unpack16 ws) []

def mkCut (u : Bool) (Z : List SliceD) (c : Nat × List (Nat × Nat × Nat)) : CutV :=
  let s := Z.getD c.1 (0, 0, [], false)
  (s.1, s.2.1, c.2.length, mkPool u (initPool s.1 s.2.2.1) c.2)
abbrev Tabs := List CutV × List KwD × List (List Nat) × List Nat × List Nat
def Tabs.cuts (t : Tabs) : List CutV := t.1
def Tabs.kws (t : Tabs) : List KwD := t.2.1
def Tabs.perms (t : Tabs) : List (List Nat) := t.2.2.1
def Tabs.mts (t : Tabs) : List Nat := t.2.2.2.1
def Tabs.xts (t : Tabs) : List Nat := t.2.2.2.2

def hintOK (u : Bool) (k n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) : Bool :=
  bif Nat.blt i n0 then (match get16 cuts i with
    | some c => cutEval u k rest a b z ka kb c
    | none => false)
  else bif Nat.blt i n1 then
    if !u && Nat.beq (Nat.add rest.length (Nat.add (bl ka) (bl kb))) k then
      match get16 kwms (Nat.sub i n0) with
      | some q => kwFast (kidRaw rest a b z ka kb) q
      | none => false
    else false
  else
    let d := Nat.sub i n1
    match nth perms (Nat.div d nl), get16 nx (Nat.mod d nl) with
    | some l, some s =>
      let kd := kidRaw rest a b z ka kb
      Nat.beq kd.length s.length &&
      (bif l.isEmpty then kd.all (fun w => mem1 w s) else kd.all (fun w => mem1 (permN l w) s))
    | _, _ => false

def suffOr : List (Nat × Nat × Nat × Nat) → List Nat
  | [] => [0]
  | (_, _, _, kw) :: ws => match suffOr ws with | [] => [kw] | sf :: sfs => Nat.lor kw sf :: sf :: sfs

def chkBr (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (rest : List Nat) (a b z : Nat) (ka kb : Bool) (m : Nat) (hs : List Nat) : Option (List Nat) :=
  if Nat.blt k (Nat.add rlen (Nat.add (bl ka) (bl kb))) || !(Nat.beq m allM) then some hs
  else match hs with
    | h :: hs' => if hintOK u k n0 n1 nl cuts kwms perms nx rest a b z ka kb h then some hs' else none
    | [] => none

def chkOpKill (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a b z kaM kbM kRest kz : Nat) (rest hs : List Nat) : Option (List Nat) :=
  if Nat.beq z 0 || Nat.beq z full || mem1 z s then some hs
  else
    let m0 := Nat.lor kRest kz
    match chkBr u allM k rlen n0 n1 nl cuts kwms perms nx rest a b z true true (Nat.lor m0 (Nat.lor kaM kbM)) hs with
    | none => none
    | some hs1 =>
    match chkBr u allM k rlen n0 n1 nl cuts kwms perms nx rest a b z true false (Nat.lor m0 kaM) hs1 with
    | none => none
    | some hs2 =>
    match chkBr u allM k rlen n0 n1 nl cuts kwms perms nx rest a b z false true (Nat.lor m0 kbM) hs2 with
    | none => none
    | some hs3 =>
    chkBr u allM k rlen n0 n1 nl cuts kwms perms nx rest a b z false false m0 hs3

def pairKill (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va kaM b ub vb kbM kRest : Nat) (rest hs : List Nat) : Option (List Nat) :=
  bif u then
    match chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx s a b (Nat.land a b) kaM kbM kRest (Nat.xor (Nat.land ua ub) (Nat.land va vb)) rest hs with
    | none => none
    | some hs1 =>
    match chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx s a b (Nat.lor a b) kaM kbM kRest (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) rest hs1 with
    | none => none
    | some hs2 =>
    match chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx s a b (Nat.xor a (Nat.land a b)) kaM kbM kRest (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) rest hs2 with
    | none => none
    | some hs3 =>
    chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx s a b (Nat.xor b (Nat.land a b)) kaM kbM kRest (Nat.xor (Nat.sub ub (Nat.land ub ua)) (Nat.sub vb (Nat.land vb va))) rest hs3
  else
    match chkOpKill false allM k rlen n0 n1 nl cuts kwms perms nx s a b (Nat.land a b) kaM kbM kRest (Nat.land (Nat.land ua ub) (Nat.lor va vb)) rest hs with
    | none => none
    | some hs1 =>
    chkOpKill false allM k rlen n0 n1 nl cuts kwms perms nx s a b (Nat.lor a b) kaM kbM kRest (Nat.land (Nat.lor ua ub) (Nat.land va vb)) rest hs1

def goBK (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va kaM : Nat) (prefWs : List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [], _, _, _, hs => some hs
  | (b, ub, vb, kbM) :: bs, _ :: bsWs, _ :: sfs, prefK, hs =>
    let sfAfter := match sfs with | x :: _ => x | [] => 0
    let kRest := Nat.lor prefK sfAfter
    match pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM b ub vb kbM kRest (prefWs ++ bsWs) hs with
    | none => none
    | some hs' => goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM (b :: prefWs) bs bsWs sfs (Nat.lor prefK kbM) hs'
  | _, _, _, _, hs => some hs

def goAK (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s prefWs : List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [], _, _, _, hs => some hs
  | (a, ua, va, kaM) :: as, _ :: asWs, _ :: sfs, prefK, hs =>
    match goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM prefWs as asWs sfs prefK hs with
    | none => none
    | some hs' => goAK u allM k rlen n0 n1 nl cuts kwms perms nx s (a :: prefWs) as asWs sfs (Nat.lor prefK kaM) hs'
  | _, _, _, _, hs => some hs

def asc : List Nat → Bool
  | [] => true
  | [x] => Nat.blt x (2 ^ 64)
  | x :: y :: l => Nat.blt x y && asc (y :: l)
theorem asc_ok {l : List Nat} (h : asc l = true) : l.Pairwise (· < ·) ∧ ∀ x ∈ l, x < 2 ^ 64 := by
  induction l with
  | nil => simp
  | cons x l ih =>
    cases l with
    | nil => simp only [asc, Nat.blt_eq] at h; simpa using h
    | cons y l =>
      simp only [asc, Bool.and_eq_true, Nat.blt_eq] at h
      obtain ⟨i1, i2⟩ := ih h.2
      have hy := List.pairwise_cons.mp i1
      refine ⟨List.pairwise_cons.mpr ⟨fun v hv => ?_, i1⟩, fun v hv => ?_⟩
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1
        · exact h.1.trans (hy.1 v hv)
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1.trans (i2 y (by simp))
        · exact i2 v hv
theorem asc_nodup {l : List Nat} (h : asc l = true) : l.Nodup ∧ (l.map W).Nodup := by
  obtain ⟨h1, h2⟩ := asc_ok h
  have nd : l.Nodup := h1.imp (fun h => Nat.ne_of_lt h)
  refine ⟨nd, nd.map_on fun x hx y hy e => W_inj (h2 x hx) (h2 y hy) e⟩

def stOK (u : Bool) (T : Nat) (k n0 n1 nl blkM _M N repM allM : Nat) (P Q : List Nat)
    (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat))) (s hs : List Nat) : Option (List Nat) :=
  if !(asc s && !(mem1 T s)) then none
  else
    let winfo := s.map fun w =>
      let uw := packU blkM N w P
      let vw := Nat.mul (packVraw w Q) repM
      let vw' := bif u then vw else Nat.sub allM vw
      (w, uw, vw', bif u then Nat.xor uw vw' else Nat.land uw vw')
    let sfs := suffOr winfo
    goAK u allM k (s.length - 2) n0 n1 nl cuts kwms perms nx s [] winfo s sfs 0 hs

def levelLoop (u : Bool) (T k n0 n1 nl blkM M N repM allM : Nat) (P Q : List Nat)
    (cuts : List (List CutV)) (kwms : List (List KwM)) (perms : List (List Nat)) (nx : List (List (List Nat))) :
    List (List Nat) → List Nat → Bool
  | [], _ => true
  | s :: ss, hs =>
    match stOK u T k n0 n1 nl blkM M N repM allM P Q cuts kwms perms nx s hs with
    | none => false
    | some hs' => levelLoop u T k n0 n1 nl blkM M N repM allM P Q cuts kwms perms nx ss hs'

abbrev TabsP (u : Bool) (R : List Nat) (T : Nat) (t : Tabs) : Prop :=
  (∀ c ∈ t.cuts, CutP u R T c) ∧ t.kws.all (kwOK T) = true ∧ t.perms.all (symOK T) = true ∧
  t.mts.all (fun p => Nat.blt p 64 && T.testBit p) = true ∧
  t.xts.all (fun n => Nat.blt n 64 && !(T.testBit n)) = true
def tabsRestOK (T : Nat) (t : Tabs) : Bool :=
  t.kws.all (kwOK T) && t.perms.all (symOK T) &&
  t.mts.all (fun p => Nat.blt p 64 && tbF T p) &&
  t.xts.all (fun n => Nat.blt n 64 && !(tbF T n))
theorem mkTabsP {u R T t} (hc : ∀ c ∈ t.cuts, CutP u R T c) (h : tabsRestOK T t = true) : TabsP u R T t := by
  simp only [tabsRestOK, tbF_eq, Bool.and_eq_true] at h
  exact ⟨hc, h.1.1.1, h.1.1.2, h.1.2, h.2⟩
def LevelN (u : Bool) (T k : Nat) (Ws : List (List Nat)) : Prop :=
  ∀ s ∈ Ws, Impossible u (W T) k (s.map W).toFinset
theorem LevelN_nil (u T k) : LevelN u T k [] := fun _ h => by cases h
theorem LevelN_append {u T k D1 D2} (h1 : LevelN u T k D1) (h2 : LevelN u T k D2) : LevelN u T k (D1 ++ D2) := by
  intro st hst; rcases List.mem_append.mp hst with h | h
  · exact h1 st h
  · exact h2 st h
theorem cutsGood {u R T} {Z : List SliceD} {C : List (Nat × List (Nat × Nat × Nat))} (hZ : ∀ s ∈ Z, SliceProp u R T s)
    (hC : C.all (fun c => Nat.blt c.1 Z.length) = true) : ∀ c ∈ C.map (mkCut u Z), CutP u R T c := by
  intro c hc
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hc
  have hi : q.1 < Z.length := by simpa only [Nat.blt_eq] using List.all_eq_true.mp hC q hq
  have hm : Z.getD q.1 (0, 0, [], false) ∈ Z := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem hi
  obtain ⟨⟨f, roots, dom, base, nc, lo⟩, hv⟩ := hZ _ hm
  have ps : PS u f (roots.map observe) (initPool (Z.getD q.1 (0, 0, [], false)).1 (Z.getD q.1 (0, 0, [], false)).2.2.1) := by
    intro v hv'
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv'
    rw [rf_land dom]
    exact base _ (List.mem_map_of_mem (hv j hj))
  obtain ⟨bank, b1, b2⟩ := mkPool_ok q.2 (Reach.start (u := u) (roots := roots.map observe)) ps
  refine ⟨f, roots, bank, dom, nc, ?_, b2, lo⟩
  simpa [mkCut] using b1

theorem hint_sound {u R T t k next o rest a b ja jb i} (ht : TabsP u R T t)
    (hn : ∀ s ∈ next, Impossible u (W T) k (s.map W).toFinset)
    (ho4 : opOK u o = true) (nk : (kidW rest a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ kidRaw rest a b (nb o a b) ja jb, x < 2 ^ 64)
    (hi : hintOK u k t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) rest a b (nb o a b) ja jb i = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ja jb).toFinset := by
  unfold hintOK at hi
  dsimp only at hi
  cases h1 : Nat.blt i t.cuts.length
  · rw [h1, Bool.cond_false] at hi
    cases h2 : Nat.blt i (t.cuts.length + t.kws.length)
    · rw [h2, Bool.cond_false] at hi
      cases hp1 : nth t.perms (Nat.div (Nat.sub i (t.cuts.length + t.kws.length)) next.length) with
      | none => rw [hp1] at hi; exact Bool.noConfusion hi
      | some l =>
        cases hn1 : get16 (toC16 next) (Nat.mod (Nat.sub i (t.cuts.length + t.kws.length)) next.length) with
        | none => rw [hp1, hn1] at hi; exact Bool.noConfusion hi
        | some s =>
          rw [hp1, hn1] at hi
          dsimp only at hi
          simp only [Bool.and_eq_true] at hi
          obtain ⟨hlen, hall0⟩ := hi
          have hall : ∀ x ∈ kidRaw rest a b (nb o a b) ja jb, mem1 (permN l x) s = true := by
            cases hel : l.isEmpty
            · rw [hel, Bool.cond_false, List.all_eq_true] at hall0; exact hall0
            · rw [hel, Bool.cond_true, List.all_eq_true] at hall0
              have hl0 : l = [] := by cases l with | nil => rfl | cons _ _ => simp at hel
              subst hl0; exact hall0
          have hsym := List.all_eq_true.mp ht.2.2.1 l (nth_mem hp1)
          have hlt5 : ∀ j ∈ l, j < 5 := by
            simp only [symOK, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at hsym; exact hsym.1
          rw [← kidRaw_fin]
          apply perm_sound l hsym
          have hsub : (((kidRaw rest a b (nb o a b) ja jb).map (permN l)).map W).toFinset ⊆ (s.map W).toFinset := by
            intro v hv
            rw [List.mem_toFinset, List.mem_map] at hv
            obtain ⟨y, hy, rfl⟩ := hv
            rw [List.mem_map] at hy
            obtain ⟨x, hx, rfl⟩ := hy
            have hm := hall x hx
            obtain ⟨y, hy, he⟩ := List.any_eq_true.mp hm
            rw [List.mem_toFinset]
            exact List.mem_map.mpr ⟨y, hy, by rw [Nat.eq_of_beq_eq_true he]⟩
          have ndp : (((kidRaw rest a b (nb o a b) ja jb).map (permN l)).map W).Nodup := by
            have hgen : ∀ kr : List Nat, (kr.map W).Nodup → ((kr.map (permN l)).map W).Nodup := by
              intro kr
              induction kr with
              | nil => intro _; simp
              | cons x xs ih =>
                intro hd
                simp only [List.map_cons, List.nodup_cons, List.mem_map] at hd ⊢
                refine ⟨?_, ih hd.2⟩
                rintro ⟨_, ⟨y, hy, rfl⟩, he⟩
                exact hd.1 ⟨y, hy, permN_inj l hlt5 he⟩
            exact hgen _ (kidRaw_nd nk)
          have hcard : (s.map W).toFinset.card ≤ (((kidRaw rest a b (nb o a b) ja jb).map (permN l)).map W).toFinset.card := by
            rw [List.toFinset_card_of_nodup ndp, List.length_map, List.length_map, Nat.eq_of_beq_eq_true hlen]
            have hle := List.toFinset_card_le (s.map W)
            rw [List.length_map] at hle
            exact hle
          rw [Finset.eq_of_subset_of_card_le hsub hcard]
          exact hn s (get16_mem hn1)
    · rw [h2, Bool.cond_true] at hi
      by_cases hkwu : (!u && Nat.beq (Nat.add rest.length (Nat.add (bl ja) (bl jb))) k) = true
      · rw [if_pos hkwu] at hi
        cases hg : get16 (toC16 (t.kws.map mkKwM)) (Nat.sub i t.cuts.length) with
        | none => rw [hg] at hi; exact Bool.noConfusion hi
        | some qm =>
          rw [hg] at hi
          dsimp only at hi
          rw [← kidRaw_fin]
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (get16_mem hg)
          have hqok : kwOK T q = true := List.all_eq_true.mp ht.2.1 q hq
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hkwu
          obtain ⟨hu, hlen⟩ := hkwu
          have hlen' : (kidRaw rest a b (nb o a b) ja jb).length = k + 1 := by
            rw [kidRaw_len]; simp only [kidW, kept, List.length_cons]
            have e := Nat.eq_of_beq_eq_true hlen
            cases ja <;> cases jb <;> simp [bl] at e ⊢ <;> omega
          subst hu
          exact kw_sound (kidRaw_nd nk) hlen' sub q hqok hi
      · rw [if_neg hkwu] at hi; exact Bool.noConfusion hi
  · rw [h1, Bool.cond_true] at hi
    cases hg : get16 (toC16 t.cuts) i with
    | none => rw [hg] at hi; exact Bool.noConfusion hi
    | some q => rw [hg] at hi; exact cut_sound (ht.1 q (get16_mem hg)) ho4 nk hi

def WInv (u : Bool) (P Q : List Nat) (x : Nat × Nat × Nat × Nat) : Prop :=
  x.2.1 < 2 ^ (P.length * Q.length) ∧
  x.2.2.1 < 2 ^ (P.length * Q.length) ∧
  x.2.2.2 < 2 ^ (P.length * Q.length) ∧
  x.1 < 2 ^ 64 ∧
  ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
    x.2.1.testBit (i * Q.length + j) = x.1.testBit P[i] ∧
    x.2.2.1.testBit (i * Q.length + j) = (if u = true then x.1.testBit Q[j] else !(x.1.testBit Q[j])) ∧
    x.2.2.2.testBit (i * Q.length + j) = (if u = true then (x.1.testBit P[i] != x.1.testBit Q[j]) else (x.1.testBit P[i] && !(x.1.testBit Q[j])))

def KMaskCov (u : Bool) (P Q : List Nat) (mask : Nat) (l : List Nat) : Prop :=
  mask < 2 ^ (P.length * Q.length) ∧
  ∀ i j (_hi : i < P.length) (_hj : j < Q.length), ∀ w ∈ l,
    mask.testBit (i * Q.length + j) = false →
    if u = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true

theorem kmCov_zero (u : Bool) (P Q : List Nat) : KMaskCov u P Q 0 [] :=
  ⟨Nat.two_pow_pos _, fun _ _ _ _ _ hw => by cases hw⟩

theorem kmCov_lor {u P Q m1 m2 l1 l2} (h1 : KMaskCov u P Q m1 l1) (h2 : KMaskCov u P Q m2 l2) :
    KMaskCov u P Q (Nat.lor m1 m2) (l1 ++ l2) := by
  refine ⟨Nat.or_lt_two_pow h1.1 h2.1, fun i j hi hj w hw hm => ?_⟩
  rw [tb_lor, Bool.or_eq_false_iff] at hm
  rcases List.mem_append.mp hw with hw | hw
  · exact h1.2 i j hi hj w hw hm.1
  · exact h2.2 i j hi hj w hw hm.2

theorem kmCov_single {u P Q x} (hx : WInv u P Q x) : KMaskCov u P Q x.2.2.2 [x.1] := by
  refine ⟨hx.2.2.1, fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  have htb := (hx.2.2.2.2 i j hi hj).2.2
  rw [hm] at htb
  cases hu : u <;> simp [hu] at htb ⊢
  · cases hx1 : x.1.testBit P[i] <;> cases hx2 : x.1.testBit Q[j] <;> simp_all
  · exact htb

theorem wInv_mk (u : Bool) (P Q : List Nat) {w : Nat} (hw : w < 2 ^ 64) :
    let vw := Nat.mul (packVraw w Q) (mkRep Q.length P.length)
    let vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul P.length Q.length)) 1) vw
    WInv u P Q (w, packU (Nat.sub (Nat.pow 2 Q.length) 1) Q.length w P,
      vw',
      bif u then Nat.xor (packU (Nat.sub (Nat.pow 2 Q.length) 1) Q.length w P) vw'
      else Nat.land (packU (Nat.sub (Nat.pow 2 Q.length) 1) Q.length w P) vw') := by
  set M := P.length; set N := Q.length
  set uw := packU (Nat.sub (Nat.pow 2 N) 1) N w P
  set vw := Nat.mul (packVraw w Q) (mkRep N M)
  set vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul M N)) 1) vw
  have huw : uw < 2 ^ (M * N) := packU_lt N w P
  have hvw : vw < 2 ^ (M * N) := mul_mkRep_lt N M (packVraw w Q) (packVraw_lt w Q)
  have hall : Nat.sub (Nat.pow 2 (Nat.mul M N)) 1 = 2 ^ (M * N) - 1 := rfl
  have hvw' : vw' < 2 ^ (M * N) := by
    cases hu : u
    · simp only [vw', hu, Bool.cond_false, hall]; exact sub_allM_lt
    · simp only [vw', hu, Bool.cond_true]; exact hvw
  have hkw : (bif u then Nat.xor uw vw' else Nat.land uw vw') < 2 ^ (M * N) := by
    cases u
    · exact Nat.and_lt_two_pow _ hvw'
    · exact Nat.xor_lt_two_pow huw hvw'
  refine ⟨huw, hvw', hkw, hw, fun i j hi hj => ?_⟩
  have etu := packU_tb N w P i j hi hj
  have etv : vw.testBit (i * N + j) = w.testBit Q[j] := by
    rw [mul_mkRep_tb N M (packVraw w Q) (packVraw_lt w Q) i j hi hj, packVraw_tb w Q j hj]
  have hlt_idx : i * N + j < M * N := by
    calc i * N + j < i * N + N := Nat.add_lt_add_left hj _
      _ = (i + 1) * N := by rw [Nat.succ_mul]
      _ ≤ M * N := Nat.mul_le_mul_right N hi
  have etv' : vw'.testBit (i * N + j) = (if u = true then w.testBit Q[j] else !(w.testBit Q[j])) := by
    cases hu : u
    · simp only [vw', hu, Bool.cond_false, Bool.false_eq_true, ↓reduceIte]
      rw [hall, sub_allM_tb hvw hlt_idx, etv]
    · simp only [vw', hu, Bool.cond_true, ↓reduceIte]; exact etv
  refine ⟨etu, etv', ?_⟩
  cases u
  · dsimp only [M, N, vw'] at etu etv' ⊢
    rw [Bool.cond_false, tb_land, etu, etv']
    simp only [Bool.false_eq_true, ↓reduceIte]
  · dsimp only [M, N, vw'] at etu etv' ⊢
    rw [Bool.cond_true, tb_xor, etu, etv']
    simp only [↓reduceIte]

theorem suffOr_ok (u : Bool) (P Q : List Nat) : ∀ (ws : List (Nat × Nat × Nat × Nat)),
    (∀ x ∈ ws, WInv u P Q x) →
    KMaskCov u P Q ((suffOr ws).headD 0) (ws.map Prod.fst)
  | [], _ => kmCov_zero u P Q
  | x :: xs, hxs => by
    have ih := suffOr_ok u P Q xs (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
    have hx := kmCov_single (hxs x (List.mem_cons_self ..))
    unfold suffOr
    cases hs : suffOr xs with
    | nil =>
      rw [hs] at ih
      simp only [List.headD_nil] at ih ⊢
      simpa [List.map_cons] using kmCov_lor hx ih
    | cons sf tl =>
      rw [hs] at ih
      simp only [List.headD_cons] at ih ⊢
      simpa [List.map_cons] using kmCov_lor hx ih

theorem kz_cov_raw {u : Bool} {P Q : List Nat} {z kz : Nat}
    (hk_lt : kz < 2 ^ (P.length * Q.length))
    (hz_bit : ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
      kz.testBit (i * Q.length + j) =
        (if u = true then (z.testBit P[i] != z.testBit Q[j]) else (z.testBit P[i] && !(z.testBit Q[j])))) :
    KMaskCov u P Q kz [z] := by
  refine ⟨hk_lt, fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  have eb := hz_bit i j hi hj
  rw [hm] at eb
  cases hu : u <;> simp only [hu, ite_true, ite_false, Bool.false_eq_true] at eb ⊢
  · cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;> simp [h1, h2] at eb ⊢
  · cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;> simp [h1, h2] at eb ⊢

theorem kz_cov {u : Bool} {P Q : List Nat} {z uz vz : Nat}
    (hu_lt : uz < 2 ^ (P.length * Q.length)) (hv_lt : vz < 2 ^ (P.length * Q.length))
    (hz_bit : ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
      uz.testBit (i * Q.length + j) = z.testBit P[i] ∧ vz.testBit (i * Q.length + j) = z.testBit Q[j]) :
    KMaskCov u P Q (bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ (P.length * Q.length) - 1) vz)) [z] := by
  set K := P.length * Q.length
  have hk_lt : (bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ K - 1) vz)) < 2 ^ K := by
    cases u
    · exact Nat.and_lt_two_pow _ sub_allM_lt
    · exact Nat.xor_lt_two_pow hu_lt hv_lt
  refine ⟨hk_lt, fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  obtain ⟨eu, ev⟩ := hz_bit i j hi hj
  have hlt_idx : i * Q.length + j < K := by
    calc i * Q.length + j < i * Q.length + Q.length := Nat.add_lt_add_left hj _
      _ = (i + 1) * Q.length := by rw [Nat.succ_mul]
      _ ≤ P.length * Q.length := Nat.mul_le_mul_right Q.length hi
  cases hu : u <;> simp only [hu, Bool.cond_false, Bool.cond_true] at hm ⊢
  · rw [tb_land, sub_allM_tb hv_lt hlt_idx, eu, ev] at hm
    cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;> simp_all
  · rw [tb_xor, eu, ev] at hm
    cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;> simp_all

theorem kidW_append_fin (rest : List Nat) (a b z : Nat) (ja jb : Bool) :
    ((rest ++ z :: kept ja a (kept jb b [])).map W).toFinset = (kidW rest a b z ja jb).toFinset := by
  ext v; cases ja <;> cases jb <;> simp [kidW, kept, or_left_comm]

theorem chkBr_ok {u : Bool} {R : List Nat} {T0 : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a b o : Nat} {ja jb : Bool}
    {m : Nat} {rest hs hs' : List Nat} {extra : List Nat}
    (ht : TabsP u R T0 t) (hn : ∀ sx ∈ next, Impossible u (W T0) k (sx.map W).toFinset)
    (ho4 : opOK u o = true) (nk : (kidW rest a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ kidRaw rest a b (nb o a b) ja jb, x < 2 ^ 64)
    (rlen_eq : s.length - 2 = rest.length) (hfit : rest.length + (bl ja + bl jb) ≤ k)
    (hmc : KMaskCov u t.mts t.xts m (rest ++ extra))
    (hefin : ((rest ++ extra).map W).toFinset = (kidW rest a b (nb o a b) ja jb).toFinset)
    (hbr : chkBr u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
      rest a b (nb o a b) ja jb m hs = some hs') :
    Impossible u (W T0) k (kidW rest a b (nb o a b) ja jb).toFinset := by
  unfold chkBr at hbr
  cases hc : Nat.blt k (Nat.add (s.length - 2) (Nat.add (bl ja) (bl jb))) || !(Nat.beq m (2 ^ (t.mts.length * t.xts.length) - 1))
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hbr
    cases hs with
    | nil => cases hbr
    | cons h hs'' =>
      dsimp only at hbr
      cases hi : hintOK u k t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) rest a b (nb o a b) ja jb h
      · rw [hi] at hbr; cases hbr
      · exact hint_sound ht hn ho4 nk sub hi
  · simp only [Bool.or_eq_true, Bool.not_eq_true'] at hc
    rcases hc with hsz | hkm
    · exfalso; rw [Nat.blt_eq] at hsz; change k < s.length - 2 + (bl ja + bl jb) at hsz; rw [rlen_eq] at hsz; omega
    · rw [← hefin]; exact killMask_sound ht.2.2.2.1 ht.2.2.2.2 hmc.1 hkm hmc.2

theorem chkOpKill_ok {u : Bool} {R : List Nat} {T0 : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a b o : Nat} {ja jb : Bool}
    {kaM kbM kRest kz : Nat} {rest hs hs' : List Nat}
    (ht : TabsP u R T0 t) (hn : ∀ sx ∈ next, Impossible u (W T0) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (hlt_s : ∀ x ∈ s, x < 2 ^ 64) (ho4 : allowed u o)
    (hperm : (a :: b :: rest).Perm s)
    (hfit : rest.length + (bl ja + bl jb) ≤ k)
    (ha_lt : a < 2 ^ 64) (hb_lt : b < 2 ^ 64)
    (hfresh : W (nb o a b) ∉ s.map W) (hnot0 : W (nb o a b) ≠ zero) (hnot1 : W (nb o a b) ≠ one)
    (hkR : KMaskCov u t.mts t.xts kRest rest)
    (hka : KMaskCov u t.mts t.xts kaM [a]) (hkb : KMaskCov u t.mts t.xts kbM [b])
    (hkz : KMaskCov u t.mts t.xts kz [nb o a b])
    (hchk : chkOpKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
      s a b (nb o a b) kaM kbM kRest kz rest hs = some hs') :
    Impossible u (W T0) k (kidW rest a b (nb o a b) ja jb).toFinset := by
  have _ := R
  set z := nb o a b
  have opk : opOK u o = true := by
    cases u
    · rcases ho4 with h | ⟨h, _⟩
      · simpa only [opOK, Bool.false_or, Nat.blt_eq] using h
      · exact Bool.noConfusion h
    · rfl
  have ndp : ((a :: b :: rest).map W).Nodup := (hperm.map W).nodup_iff.mpr ndW
  simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at ndp
  have nk : (kidW rest a b z ja jb).Nodup := by
    have n1 := kept_nd jb (W b) _ ndp.2.2 ndp.2.1
    have n2 : W a ∉ kept jb (W b) (rest.map W) := by
      cases jb
      · exact ndp.1.2
      · simp only [kept, ite_true, List.mem_cons, not_or]; exact ndp.1
    refine List.nodup_cons.mpr ⟨?_, kept_nd ja _ _ n1 n2⟩
    intro hm; apply hfresh
    have sub : W z ∈ (a :: b :: rest).map W := by
      rcases mem_kept hm with h | h
      · rw [h]; simp
      · rcases mem_kept h with h | h
        · rw [h]; simp
        · simp [h]
    exact (hperm.map W).mem_iff.mp sub
  have sub : ∀ x ∈ kidRaw rest a b z ja jb, x < 2 ^ 64 := by
    intro x hx'
    rcases mem_kidRaw hx' with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | hx'
    · have la : Nat.land a b < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.and_le_left) ha_lt
      dsimp only [z, nb]
      cases Nat.beq o 0 <;> cases Nat.beq o 1 <;> cases Nat.beq o 2 <;>
        first | exact la | exact Nat.or_lt_two_pow ha_lt hb_lt | exact Nat.xor_lt_two_pow ha_lt la | exact Nat.xor_lt_two_pow hb_lt la
    · exact ha_lt
    · exact hb_lt
    · exact hlt_s x (hperm.mem_iff.mp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx')))
  unfold chkOpKill at hchk
  dsimp only at hchk
  cases hskip : Nat.beq z 0 || Nat.beq z full || mem1 z s
  · simp only [hskip, Bool.false_eq_true, ↓reduceIte] at hchk
    have rlen_eq : s.length - 2 = rest.length := by
      have hp := hperm.length_eq; simp only [List.length_cons] at hp; omega
    set allM := 2 ^ (t.mts.length * t.xts.length) - 1
    set n0 := t.cuts.length
    set n1 := t.cuts.length + t.kws.length
    set nl := next.length
    set cuts := toC16 t.cuts
    set kwms := toC16 (t.kws.map mkKwM)
    set nx := toC16 next
    set m0 := Nat.lor kRest kz
    cases h1 : chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx rest a b z true true (Nat.lor m0 (Nat.lor kaM kbM)) hs with
    | none => rw [h1] at hchk; cases hchk
    | some hs1 =>
      rw [h1] at hchk; dsimp only at hchk
      cases h2 : chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx rest a b z true false (Nat.lor m0 kaM) hs1 with
      | none => rw [h2] at hchk; cases hchk
      | some hs2 =>
        rw [h2] at hchk; dsimp only at hchk
        cases h3 : chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx rest a b z false true (Nat.lor m0 kbM) hs2 with
        | none => rw [h3] at hchk; cases hchk
        | some hs3 =>
          rw [h3] at hchk; dsimp only at hchk
          cases ja <;> cases jb
          · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (kmCov_lor hkR hkz) (kidW_append_fin rest a b z false false) hchk
          · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (by have h := kmCov_lor (kmCov_lor hkR hkz) hkb; rwa [List.append_assoc] at h) (kidW_append_fin rest a b z false true) h3
          · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (by have h := kmCov_lor (kmCov_lor hkR hkz) hka; rwa [List.append_assoc] at h) (kidW_append_fin rest a b z true false) h2
          · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (by have h := kmCov_lor (kmCov_lor hkR hkz) (kmCov_lor hka hkb); rwa [List.append_assoc] at h) (kidW_append_fin rest a b z true true) h1
  · simp only [Bool.or_eq_true] at hskip
    rcases hskip with (hz0 | hzf) | hzs
    · exfalso; apply hnot0; rw [Nat.eq_of_beq_eq_true hz0]; rfl
    · exfalso; apply hnot1; rw [Nat.eq_of_beq_eq_true hzf]; exact W_full
    · exfalso; obtain ⟨y, hy, e⟩ := List.any_eq_true.mp hzs; apply hfresh; rw [← Nat.eq_of_beq_eq_true e]; exact List.mem_map_of_mem hy

theorem pairKill_ok {u : Bool} {R : List Nat} {T : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a ua va kaM b ub vb kbM kRest o : Nat} {ja jb : Bool}
    {rest hs hs_out : List Nat}
    (ht : TabsP u R T t) (hn : ∀ sx ∈ next, Impossible u (W T) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (hlt_s : ∀ x ∈ s, x < 2 ^ 64) (ho4 : allowed u o)
    (hperm : (a :: b :: rest).Perm s) (hfit : rest.length + (bl ja + bl jb) ≤ k)
    (ha : WInv u t.mts t.xts (a, ua, va, kaM)) (hb : WInv u t.mts t.xts (b, ub, vb, kbM))
    (hkR : KMaskCov u t.mts t.xts kRest rest)
    (hfresh : W (nb o a b) ∉ s.map W) (hnot0 : W (nb o a b) ≠ zero) (hnot1 : W (nb o a b) ≠ one)
    (hpk : pairKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
      s a ua va kaM b ub vb kbM kRest rest hs = some hs_out) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ja jb).toFinset := by
  have chk1 := fun hs1 hs2 kz hkz hchk =>
    chkOpKill_ok ht hn ndW hlt_s ho4 hperm hfit ha.2.2.2.1 hb.2.2.2.1 hfresh hnot0 hnot1 hkR (kmCov_single ha) (kmCov_single hb) (kz := kz) hkz (hs := hs1) (hs' := hs2) hchk
  have ha_u := fun i j hi hj => (ha.2.2.2.2 i j hi hj).1
  have ha_v := fun i j hi hj => (ha.2.2.2.2 i j hi hj).2.1
  have hb_u := fun i j hi hj => (hb.2.2.2.2 i j hi hj).1
  have hb_v := fun i j hi hj => (hb.2.2.2.2 i j hi hj).2.1
  dsimp only at ha_u ha_v hb_u hb_v
  unfold pairKill at hpk
  cases u
  · simp only [Bool.cond_false] at hpk
    simp only [Bool.false_eq_true, ↓reduceIte] at ha_v hb_v
    cases hr0 : chkOpKill false (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
        t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
        s a b (Nat.land a b) kaM kbM kRest (Nat.land (Nat.land ua ub) (Nat.lor va vb)) rest hs with
    | none => rw [hr0] at hpk; cases hpk
    | some hs1 =>
      rw [hr0] at hpk; dsimp only at hpk
      rcases ho4 with ho2 | ⟨hf, _⟩
      · have ho01 : o = 0 ∨ o = 1 := by omega
        rcases ho01 with rfl | rfl
        · have hkz := kz_cov_raw (u := false) (z := nb 0 a b) (kz := Nat.land (Nat.land ua ub) (Nat.lor va vb))
            (Nat.and_lt_two_pow (Nat.land ua ub) (Nat.or_lt_two_pow ha.2.1 hb.2.1)) (fun i j hi hj => by
            rw [tb_land, tb_land, tb_lor, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.land a b).testBit _ && !((Nat.land a b).testBit _)))
            rw [tb_land, tb_land]; cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs hs1 _ hkz hr0
        · have hkz := kz_cov_raw (u := false) (z := nb 1 a b) (kz := Nat.land (Nat.lor ua ub) (Nat.land va vb))
            (Nat.and_lt_two_pow (Nat.lor ua ub) (Nat.and_lt_two_pow va hb.2.1)) (fun i j hi hj => by
            rw [tb_land, tb_lor, tb_land, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.lor a b).testBit _ && !((Nat.lor a b).testBit _)))
            rw [tb_lor, tb_lor]; cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs1 hs_out _ hkz hpk
      · exact Bool.noConfusion hf
  · simp only [Bool.cond_true] at hpk
    simp only [↓reduceIte] at ha_v hb_v
    cases hr0 : chkOpKill true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
        t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
        s a b (Nat.land a b) kaM kbM kRest (Nat.xor (Nat.land ua ub) (Nat.land va vb)) rest hs with
    | none => rw [hr0] at hpk; cases hpk
    | some hs1 =>
      rw [hr0] at hpk; dsimp only at hpk
      cases hr1 : chkOpKill true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
          s a b (Nat.lor a b) kaM kbM kRest (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) rest hs1 with
      | none => rw [hr1] at hpk; cases hpk
      | some hs2 =>
        rw [hr1] at hpk; dsimp only at hpk
        cases hr2 : chkOpKill true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
            t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
            s a b (Nat.xor a (Nat.land a b)) kaM kbM kRest (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) rest hs2 with
        | none => rw [hr2] at hpk; cases hpk
        | some hs3 =>
          rw [hr2] at hpk; dsimp only at hpk
          have ho03 : o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3 := by rcases ho4 with h | ⟨_, h⟩ <;> omega
          rcases ho03 with rfl | rfl | rfl | rfl
          · have hkz := kz_cov (u := true) (z := nb 0 a b) (Nat.and_lt_two_pow ua hb.1) (Nat.and_lt_two_pow va hb.2.1) (fun i j hi hj => by
              dsimp only; rw [Nat.testBit_and, Nat.testBit_and, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.land a b).testBit _ ∧ _ = (Nat.land a b).testBit _
              rw [tb_land, tb_land]; exact ⟨rfl, rfl⟩)
            exact chk1 hs hs1 _ hkz hr0
          · have hkz := kz_cov (u := true) (z := nb 1 a b) (Nat.or_lt_two_pow ha.1 hb.1) (Nat.or_lt_two_pow ha.2.1 hb.2.1) (fun i j hi hj => by
              dsimp only; rw [Nat.testBit_or, Nat.testBit_or, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.lor a b).testBit _ ∧ _ = (Nat.lor a b).testBit _
              rw [tb_lor, tb_lor]; exact ⟨rfl, rfl⟩)
            exact chk1 hs1 hs2 _ hkz hr1
          · have hkz := kz_cov (u := true) (z := nb 2 a b) (@sub_land_lt ua ub _ ha.1) (@sub_land_lt va vb _ ha.2.1) (fun i j hi hj => by
              rw [sub_land_tb, sub_land_tb, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.xor a (Nat.land a b)).testBit _ ∧ _ = (Nat.xor a (Nat.land a b)).testBit _
              rw [tb_xor, tb_land, tb_xor, tb_land]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl, by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs2 hs3 _ hkz hr2
          · have hkz := kz_cov (u := true) (z := nb 3 a b) (@sub_land_lt ub ua _ hb.1) (@sub_land_lt vb va _ hb.2.1) (fun i j hi hj => by
              rw [sub_land_tb, sub_land_tb, hb_u i j hi hj, ha_u i j hi hj, hb_v i j hi hj, ha_v i j hi hj]
              change _ = (Nat.xor b (Nat.land a b)).testBit _ ∧ _ = (Nat.xor b (Nat.land a b)).testBit _
              rw [tb_xor, tb_land, tb_xor, tb_land]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl, by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs3 hs_out _ hkz hpk

theorem goBK_ok {u : Bool} {allM k rlen n0 n1 nl : Nat} {cuts : List (List CutV)} {kwms : List (List KwM)}
    {perms : List (List Nat)} {nx : List (List (List Nat))} {s : List Nat} {P Q : List Nat}
    {a ua va kaM : Nat} :
    ∀ (ws : List (Nat × Nat × Nat × Nat)) (wsWs prefWs : List Nat) (prefK : Nat) (hs hs_out : List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws, WInv u P Q x) → KMaskCov u P Q prefK prefWs →
    goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM prefWs ws wsWs (suffOr ws) prefK hs = some hs_out →
    ∀ w ∈ ws, ∃ (rest : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
      (w.1 :: rest).Perm (prefWs ++ ws.map Prod.fst) ∧
      KMaskCov u P Q kRest rest ∧
      pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM w.1 w.2.1 w.2.2.1 w.2.2.2 kRest rest hs' = some hs_r := by
  intro ws
  induction ws with
  | nil => intro _ _ _ _ _ _ _ _ _ w hw; cases hw
  | cons hd tl ih =>
    intro wsWs prefWs prefK hs hs_out hwsWs hws hkP hgo w hw
    cases wsWs with
    | nil => cases hwsWs
    | cons b0 tlWs =>
      have htlWs : tlWs = tl.map Prod.fst := (List.cons.inj hwsWs).2
      have hhd : WInv u P Q hd := hws hd (List.mem_cons_self ..)
      have htl : ∀ x ∈ tl, WInv u P Q x := fun x hx => hws x (List.mem_cons_of_mem _ hx)
      have hsuf := suffOr_ok u P Q tl htl
      unfold goBK at hgo
      cases hst : suffOr tl with
      | nil =>
        have : ∀ l : List (Nat × Nat × Nat × Nat), suffOr l ≠ [] := fun l => by
          (cases l <;> simp [suffOr]; cases suffOr _ <;> simp)
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq : suffOr (hd :: tl) = (Nat.lor hd.2.2.2 sf) :: sf :: sfs := by
          unfold suffOr; rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        have hsf_cov : KMaskCov u P Q sf (tl.map Prod.fst) := by simpa [hst] using hsuf
        have hkR := kmCov_lor hkP hsf_cov
        cases hpk_eq : pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 (Nat.lor prefK sf) (prefWs ++ tlWs) hs with
        | none => rw [hpk_eq] at hgo; cases hgo
        | some hs1 =>
          rw [hpk_eq] at hgo; dsimp only at hgo
          rcases List.mem_cons.mp hw with rfl | hw
          · refine ⟨prefWs ++ tlWs, Nat.lor prefK sf, hs, hs1, ?_, ?_, hpk_eq⟩
            · rw [htlWs, List.map_cons]; exact List.perm_middle.symm
            · rw [htlWs]; exact hkR
          · have hkP' : KMaskCov u P Q (Nat.lor prefK hd.2.2.2) (hd.1 :: prefWs) := by
              have hc := kmCov_lor (kmCov_single hhd) hkP
              rwa [show Nat.lor hd.2.2.2 prefK = Nat.lor prefK hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo'' : goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM (hd.1 :: prefWs) tl tlWs (suffOr tl) (Nat.lor prefK hd.2.2.2) hs1 = some hs_out := by
              rw [hst]; exact hgo
            obtain ⟨rest, kRest, hs', hs_r, hp', hk', hpk'⟩ := ih tlWs (hd.1 :: prefWs) (Nat.lor prefK hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo'' w hw
            refine ⟨rest, kRest, hs', hs_r, hp'.trans ?_, hk', hpk'⟩
            rw [List.map_cons]
            exact List.perm_middle.symm

theorem goAK_ok {u : Bool} {allM k rlen n0 n1 nl : Nat} {cuts : List (List CutV)} {kwms : List (List KwM)}
    {perms : List (List Nat)} {nx : List (List (List Nat))} {s : List Nat} {P Q : List Nat} :
    ∀ (ws : List (Nat × Nat × Nat × Nat)) (wsWs prefWs : List Nat) (prefK : Nat) (hs hs_out : List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws, WInv u P Q x) → KMaskCov u P Q prefK prefWs →
    goAK u allM k rlen n0 n1 nl cuts kwms perms nx s prefWs ws wsWs (suffOr ws) prefK hs = some hs_out →
    ∀ x ∈ ws, ∀ y ∈ ws, x.1 ≠ y.1 →
      (∃ (rest : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
        (x.1 :: y.1 :: rest).Perm (prefWs ++ ws.map Prod.fst) ∧
        KMaskCov u P Q kRest rest ∧
        pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s x.1 x.2.1 x.2.2.1 x.2.2.2 y.1 y.2.1 y.2.2.1 y.2.2.2 kRest rest hs' = some hs_r) ∨
      (∃ (rest : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
        (y.1 :: x.1 :: rest).Perm (prefWs ++ ws.map Prod.fst) ∧
        KMaskCov u P Q kRest rest ∧
        pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s y.1 y.2.1 y.2.2.1 y.2.2.2 x.1 x.2.1 x.2.2.1 x.2.2.2 kRest rest hs' = some hs_r) := by
  intro ws
  induction ws with
  | nil => intro _ _ _ _ _ _ _ _ _ x hx; cases hx
  | cons hd tl ih =>
    intro wsWs prefWs prefK hs hs_out hwsWs hws hkP hgo x hx y hy hxy
    cases wsWs with
    | nil => cases hwsWs
    | cons a0 tlWs =>
      have htlWs : tlWs = tl.map Prod.fst := (List.cons.inj hwsWs).2
      have hhd : WInv u P Q hd := hws hd (List.mem_cons_self ..)
      have htl : ∀ z ∈ tl, WInv u P Q z := fun z hz => hws z (List.mem_cons_of_mem _ hz)
      unfold goAK at hgo
      cases hst : suffOr tl with
      | nil =>
        have : ∀ l : List (Nat × Nat × Nat × Nat), suffOr l ≠ [] := fun l => by
          (cases l <;> simp [suffOr]; cases suffOr _ <;> simp)
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq : suffOr (hd :: tl) = (Nat.lor hd.2.2.2 sf) :: sf :: sfs := by
          unfold suffOr; rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        cases hbk0 : goBK u allM k rlen n0 n1 nl cuts kwms perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 prefWs tl tlWs (sf :: sfs) prefK hs with
        | none => rw [hbk0] at hgo; cases hgo
        | some hs1 =>
          rw [hbk0] at hgo; dsimp only at hgo
          have hbk : goBK u allM k rlen n0 n1 nl cuts kwms perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 prefWs tl tlWs (suffOr tl) prefK hs = some hs1 := by
            rw [hst]; exact hbk0
          rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
          · exact absurd rfl hxy
          · obtain ⟨rest, kRest, hs', hs_r, hp', hk', hpk'⟩ := goBK_ok tl tlWs prefWs prefK hs hs1 htlWs htl hkP hbk y hy'
            refine Or.inl ⟨rest, kRest, hs', hs_r, (List.Perm.cons x.1 hp').trans ?_, hk', hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · obtain ⟨rest, kRest, hs', hs_r, hp', hk', hpk'⟩ := goBK_ok tl tlWs prefWs prefK hs hs1 htlWs htl hkP hbk x hx'
            refine Or.inr ⟨rest, kRest, hs', hs_r, (List.Perm.cons y.1 hp').trans ?_, hk', hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · have hkP' : KMaskCov u P Q (Nat.lor prefK hd.2.2.2) (hd.1 :: prefWs) := by
              have hc := kmCov_lor (kmCov_single hhd) hkP
              rwa [show Nat.lor hd.2.2.2 prefK = Nat.lor prefK hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo' : goAK u allM k rlen n0 n1 nl cuts kwms perms nx s (hd.1 :: prefWs) tl tlWs (suffOr tl) (Nat.lor prefK hd.2.2.2) hs1 = some hs_out := by rw [hst]; exact hgo
            have res := ih tlWs (hd.1 :: prefWs) (Nat.lor prefK hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo' x hx' y hy' hxy
            have hm : ((hd.1 :: prefWs) ++ tl.map Prod.fst).Perm (prefWs ++ (hd :: tl).map Prod.fst) := by
              rw [List.map_cons]; exact List.perm_middle.symm
            rcases res with ⟨rest, kRest, hs', hs_r, hp', hk', hpk'⟩ | ⟨rest, kRest, hs', hs_r, hp', hk', hpk'⟩
            · exact Or.inl ⟨rest, kRest, hs', hs_r, hp'.trans hm, hk', hpk'⟩
            · exact Or.inr ⟨rest, kRest, hs', hs_r, hp'.trans hm, hk', hpk'⟩

theorem stStep {u R T E t k next s hs hs_out} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hn : ∀ sx ∈ next, Impossible u (W T) k (sx.map W).toFinset)
    (h : stOK u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) t.mts.length t.xts.length
      (mkRep t.xts.length t.mts.length) (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1)
      t.mts t.xts (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) s hs = some hs_out) :
    Impossible u (W T) (k + 1) (s.map W).toFinset := by
  have b := baseOK_ok hB
  unfold stOK at h
  dsimp only at h
  cases hpre : asc s && !(mem1 T s)
  · simp only [hpre, Bool.not_false, ↓reduceIte] at h; cases h
  · simp only [hpre, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hpre
    obtain ⟨ha, hT⟩ := hpre
    obtain ⟨nd, ndW⟩ := asc_nodup ha
    have lt := (asc_ok ha).2
    have hTm : W T ∉ s.map W := by
      intro hm; obtain ⟨x, hx, e⟩ := List.mem_map.mp hm
      have := W_inj (lt x hx) b.1 e; subst this
      have : mem1 x s = true := List.any_eq_true.mpr ⟨x, hx, Nat.beq_refl x⟩
      rw [hT] at this; exact Bool.noConfusion this
    apply enum_step ndW hTm
    intro a' ha' b' hb' d hd ka kb hab fresh hprop hlen
    obtain ⟨a, ham, rfl⟩ := List.mem_map.mp ha'
    obtain ⟨c, hcm, rfl⟩ := List.mem_map.mp hb'
    have hac : a ≠ c := fun h => hab (by rw [h])
    let mkInfo : Nat → Nat × Nat × Nat × Nat := fun w =>
      let uw := packU (Nat.sub (Nat.pow 2 t.xts.length) 1) t.xts.length w t.mts
      let vw := Nat.mul (packVraw w t.xts) (mkRep t.xts.length t.mts.length)
      let vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) vw
      (w, uw, vw', bif u then Nat.xor uw vw' else Nat.land uw vw')
    let winfo := s.map mkInfo
    have hwinfo : ∀ x ∈ winfo, WInv u t.mts t.xts x := by
      intro x hx
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
      exact wInv_mk u t.mts t.xts (lt w hw)
    have allM_eq : Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 = 2 ^ (t.mts.length * t.xts.length) - 1 := rfl
    have hgo' : goAK u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
        t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
        s [] winfo s (suffOr winfo) 0 hs = some hs_out := by rw [← allM_eq]; exact h
    have hfst : winfo.map Prod.fst = s := by simp [winfo, List.map_map, Function.comp_def, mkInfo]
    have hpairs := goAK_ok winfo s [] 0 hs hs_out hfst.symm hwinfo (kmCov_zero u t.mts t.xts) hgo' (mkInfo a) (List.mem_map_of_mem ham) (mkInfo c) (List.mem_map_of_mem hcm) hac
    have runPair : ∀ {p1 p2 u1 v1 k1 u2 v2 k2 rest kRest hs' hs_r o ja jb},
        WInv u t.mts t.xts (p1, u1, v1, k1) → WInv u t.mts t.xts (p2, u2, v2, k2) →
        (p1 :: p2 :: rest).Perm s →
        KMaskCov u t.mts t.xts kRest rest →
        pairKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
          s p1 u1 v1 k1 p2 u2 v2 k2 kRest rest hs' = some hs_r →
        allowed u o → W (nb o p1 p2) = bin d (W a) (W c) →
        (rest.length + (bl ja + bl jb) ≤ k) →
        Impossible u (W T) k (kidW rest p1 p2 (nb o p1 p2) ja jb).toFinset := by
      intro p1 p2 u1 v1 k1 u2 v2 k2 rest kRest hs' hs_r o ja jb hp1 hp2 hperm hkR hpk ho4 hW hfit
      exact pairKill_ok ht hn ndW lt ho4 hperm hfit hp1 hp2 hkR (hW ▸ fresh) (hW ▸ hprop.1) (hW ▸ hprop.2) hpk
    rw [Nat.add_sub_cancel]
    rcases hpairs with ⟨rest, kRest, hs', hs_r, hperm, hkR, hpk⟩ | ⟨rest, kRest, hs', hs_r, hperm, hkR, hpk⟩
    · rw [hfst, List.nil_append] at hperm
      dsimp only [mkInfo] at hperm hpk
      have rp : (((s.map W).erase (W a)).erase (W c)).Perm (rest.map W) := by
        have e1 := (hperm.map W).erase (W a); simp only [List.map_cons, List.erase_cons_head] at e1
        have e2 := e1.erase (W c); simp only [List.erase_cons_head] at e2; exact e2.symm
      have lenr : (((s.map W).erase (W a)).erase (W c)).length = rest.length := by rw [rp.length_eq, List.length_map]
      have fits : rest.length + (bl ka + bl kb) ≤ k := by
        have h := hlen; unfold childTwo at h
        cases ka <;> cases kb <;> simp [kept, lenr] at h <;> simp [bl] <;> omega
      have r := runPair (hwinfo _ (List.mem_map_of_mem ham)) (hwinfo _ (List.mem_map_of_mem hcm)) hperm hkR hpk hd (W_nb d a c) fits
      have e : (childTwo (s.map W) (W a) (W c) d ka kb).toFinset = (kidW rest a c (nb d a c) ka kb).toFinset := by
        unfold childTwo kidW; rw [W_nb]; ext v; cases ka <;> cases kb <;> simp [kept, rp.mem_iff]
      rw [e]; exact r
    · rw [hfst, List.nil_append] at hperm
      dsimp only [mkInfo] at hperm hpk
      have rp : (((s.map W).erase (W a)).erase (W c)).Perm (rest.map W) := by
        have e := ((List.Perm.swap _ _ _).trans hperm).map W
        have e1 := e.erase (W a); simp only [List.map_cons, List.erase_cons_head] at e1
        have e2 := e1.erase (W c); simp only [List.erase_cons_head] at e2; exact e2.symm
      have lenr : (((s.map W).erase (W a)).erase (W c)).length = rest.length := by rw [rp.length_eq, List.length_map]
      have fits : rest.length + (bl kb + bl ka) ≤ k := by
        have h := hlen; unfold childTwo at h
        cases ka <;> cases kb <;> simp [kept, lenr] at h <;> simp [bl] <;> omega
      have hfl := flip_flip hd
      have r := runPair (hwinfo _ (List.mem_map_of_mem hcm)) (hwinfo _ (List.mem_map_of_mem ham)) hperm hkR hpk hfl.1 (by rw [W_nb]; exact (bin_flip hd _ _).symm) fits
      have e : (childTwo (s.map W) (W a) (W c) d ka kb).toFinset = (kidW rest c a (nb (flipOp d) c a) kb ka).toFinset := by
        unfold childTwo kidW; rw [W_nb, bin_flip hd]; ext v; cases ka <;> cases kb <;> simp [kept, rp.mem_iff, or_left_comm]
      rw [e]; exact r

theorem levelLoop_ok {u R T E t k next} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hn : ∀ sx ∈ next, Impossible u (W T) k (sx.map W).toFinset) :
    ∀ (Ws : List (List Nat)) (hs : List Nat),
    levelLoop u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) t.mts.length t.xts.length
      (mkRep t.xts.length t.mts.length) (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1)
      t.mts t.xts (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) Ws hs = true →
    LevelN u T (k + 1) Ws
  | [], _, _, _, h => by cases h
  | s :: ss, hs, hl, st, hst => by
    unfold levelLoop at hl
    cases h1 : stOK u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
        (Nat.sub (Nat.pow 2 t.xts.length) 1) t.mts.length t.xts.length
        (mkRep t.xts.length t.mts.length) (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1)
        t.mts t.xts (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) s hs with
    | none => rw [h1] at hl; cases hl
    | some hs' =>
      rw [h1] at hl; dsimp only at hl
      rcases List.mem_cons.mp hst with rfl | hst
      · exact stStep hB ht hn h1
      · exact levelLoop_ok hB ht hn ss hs' hl st hst

def cfgChk (t : Tabs) (n0 n1 blkM M N repM allM : Nat) : Bool :=
  Nat.beq n0 t.cuts.length && Nat.beq n1 (Nat.add t.cuts.length t.kws.length) &&
  Nat.beq M t.mts.length && Nat.beq N t.xts.length &&
  Nat.beq blkM (Nat.sub (Nat.pow 2 t.xts.length) 1) &&
  Nat.beq repM (mkRep t.xts.length t.mts.length) &&
  Nat.beq allM (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1)

def DagCfg (u : Bool) (R : List Nat) (T : Nat) (E : List (Nat × Nat × Nat)) (t : Tabs)
    (n0 n1 blkM M N repM allM : Nat) (cuts : List (List CutV)) (kwms : List (List KwM)) : Prop :=
  baseOK T R E = true ∧ TabsP u R T t ∧
  n0 = t.cuts.length ∧ n1 = t.cuts.length + t.kws.length ∧
  M = t.mts.length ∧ N = t.xts.length ∧
  blkM = Nat.sub (Nat.pow 2 t.xts.length) 1 ∧
  repM = mkRep t.xts.length t.mts.length ∧
  allM = Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 ∧
  cuts = toC16 t.cuts ∧ kwms = toC16 (t.kws.map mkKwM)

theorem mkDagCfg {u R T E t n0 n1 blkM M N repM allM} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hc : cfgChk t n0 n1 blkM M N repM allM = true) :
    DagCfg u R T E t n0 n1 blkM M N repM allM (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) := by
  simp only [cfgChk, Bool.and_eq_true] at hc
  exact ⟨hB, ht, Nat.eq_of_beq_eq_true hc.1.1.1.1.1.1, Nat.eq_of_beq_eq_true hc.1.1.1.1.1.2,
    Nat.eq_of_beq_eq_true hc.1.1.1.1.2, Nat.eq_of_beq_eq_true hc.1.1.1.2,
    Nat.eq_of_beq_eq_true hc.1.1.2, Nat.eq_of_beq_eq_true hc.1.2,
    Nat.eq_of_beq_eq_true hc.2, rfl, rfl⟩

theorem levelStep_fast {u R T E t k next Wpart n0 n1 nl blkM M N repM allM cuts kwms nx}
    (hs : List Nat) (hC : DagCfg u R T E t n0 n1 blkM M N repM allM cuts kwms)
    (hI : LevelN u T k next) (hnl : nl = next.length) (hnx : nx = toC16 next)
    (h : levelLoop u T k n0 n1 nl blkM M N repM allM t.mts t.xts cuts kwms t.perms nx Wpart hs = true) :
    LevelN u T (k + 1) Wpart := by
  obtain ⟨hB, ht, e0, e1, eM, eN, eblk, erep, eall, ecuts, ekwms⟩ := hC
  subst e0 e1 eM eN eblk erep eall ecuts ekwms hnl hnx
  exact levelLoop_ok hB ht hI Wpart hs h

theorem lowSearch {u R T E K W'} (hB : baseOK T R E = true) (hI : LevelN u T K W')
    (h : W'.contains (R.map xN) = true) : LowN u R T (K + 1) := by
  apply lowOf hB
  simp only [List.contains_eq_mem, decide_eq_true_eq] at h
  have := hI (R.map xN) h
  simpa only [rootsW, List.map_map, Function.comp_def] using this

def fOf (T : Nat) (x : Fin 6 → Bool) : Bool := T.testBit (PEqualNP.MetaComplexity.tableIndex x)
def plainOf (T : Nat) : Nat := if T.testBit 0 then T ^^^ full else T
def theInputs : List Sig := rootsW [0, 1, 2, 3, 4, 5]
def sample (r : Row) (i : Fin 6) : Bool := bit r (theInputs.getD i.val zero)
theorem theList : List.ofFn (fun i : Fin 6 => theInputs.getD i.val zero) = theInputs := rfl
theorem sampled (r : Row) : List.ofFn (sample r) = theInputs.map (bit r) := by rw [← theList, List.map_ofFn]; rfl
set_option maxHeartbeats 0 in
theorem sample_ti : ∀ r : Row, PEqualNP.MetaComplexity.tableIndex (sample r) = r.val := by decide +kernel
theorem theTable (T : Nat) : ∀ r : Row, bit r (W T) = fOf T (sample r) := by
  intro r; rw [bit_W]; simp only [fOf, sample_ti]
theorem theEval (C : Circuit) (h : PEqualNP.MetaComplexity.FanInTwo C) (i : Nat) (r : Row) :
    bit r ((execute C.gates theInputs).getD i zero) = (C.wires (List.ofFn (sample r))).getD i false := by
  rw [← b_read, execute_bits _ _ _ (fun g hg => (h g hg).1), sampled]; rfl

theorem physical {T_raw : Nat} {E} (hB : baseOK (if T_raw.testBit 0 then T_raw ^^^ full else T_raw) [0, 1, 2, 3, 4, 5] E = true)
    (u : Bool) (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (mono : u = false → ∀ g ∈ C.gates, isNot g = false)
    (h0 : T_raw.testBit 0 = false ∨ u = true)
    (computes : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf T_raw x) :
    ∃ k, k ≤ C.gates.countP (fun g => !isNot g) ∧ Live u (W (if T_raw.testBit 0 then T_raw ^^^ full else T_raw)) k theInputs.toFinset := by
  let Tp := if T_raw.testBit 0 then T_raw ^^^ full else T_raw
  have b := baseOK_ok hB
  have goalEq : (execute C.gates theInputs).getD C.output zero = W T_raw := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj; let r : Row := ⟨j, hj⟩
    exact (theEval C legal C.output r).trans ((computes (sample r)).trans (theTable T_raw r).symm)
  have hnorm : nrm u (W T_raw) = W Tp := by
    cases hb0 : T_raw.testBit 0
    · have ht : Tp = T_raw := by simp [Tp, hb0]
      have hbw : bit 0 (W T_raw) = false := (bit_W 0 T_raw).trans hb0
      rw [ht, nrm_id hbw]
    · have hu : u = true := h0.resolve_left (by simp [hb0])
      subst hu
      have ht : Tp = T_raw ^^^ full := by simp [Tp, hb0]
      have hbw : bit 0 (W T_raw) = true := (bit_W 0 T_raw).trans hb0
      rw [ht]; unfold nrm; simp only [hbw, Bool.true_and, ite_true]
      apply bit_ext; intro r; rw [bit_neg, bit_W, bit_W]
      have hfr : full.testBit r.val = true := by have := r.isLt; revert r; decide +kernel
      rw [Nat.testBit_xor, hfr]; cases T_raw.testBit r.val <;> rfl
  have out := get_rep (u := u) (execute C.gates theInputs) C.output
  unfold Repr at out
  rw [goalEq, hnorm] at out
  obtain ⟨k, S, hk, run, sub⟩ := extract (u := u) C.gates theInputs legal mono b.2.2.2.2.2 (out.resolve_right (fun h => h b.2.2.2.2.2))
  unfold theInputs at sub
  rw [nrm_map b.2.2.2.1] at sub
  have eq : S = theInputs.toFinset := by
    ext a; constructor
    · exact fun h => List.mem_toFinset.mpr (sub a h)
    · intro ha; obtain ⟨r, s, hd, iso⟩ := b.2.2.2.2.1 a (List.mem_toFinset.mp ha); exact raw_required run theInputs a sub r s hd iso
  exact ⟨k, hk, eq ▸ run⟩

theorem excludes {u : Bool} {T L : Nat} {E} (hB : baseOK T [0, 1, 2, 3, 4, 5] E = true) (low : LowN u [0, 1, 2, 3, 4, 5] T L) :
    ∀ k, k < L → ¬Live u (W T) k theInputs.toFinset := by
  intro k small run
  have nd : theInputs.Nodup := (baseOK_ok hB).2.2.1
  have steps := list_run run theInputs nd rfl
  obtain ⟨q, bank, built, hit, _⟩ := contraction (observe_proper (baseOK_ok hB).2.2.2.2.2) steps (theInputs.map observe) Reach.start (fun _ h => Or.inl h)
  have bound := low q bank built hit
  omega

theorem gate_mono (g : Gate) (hg : g.op = GateOp.and ∨ g.op = GateOp.or) (a b : List Bool)
    (hle : ∀ i, a.getD i false = true → b.getD i false = true) :
    g.op.eval (g.inputs.map fun i => a.getD i false) = true →
    g.op.eval (g.inputs.map fun i => b.getD i false) = true := by
  rcases hg with h | h <;> rw [h]
  · simp only [GateOp.eval, List.all_eq_true, List.mem_map, id_eq]; rintro h1 _ ⟨i, hi, rfl⟩; exact hle i (h1 _ ⟨i, hi, rfl⟩)
  · simp only [GateOp.eval, List.any_eq_true, List.mem_map, id_eq]; rintro ⟨_, ⟨i, hi, rfl⟩, h1⟩; exact ⟨_, ⟨i, hi, rfl⟩, hle i h1⟩

theorem wires_mono (gs : List Gate) (hgs : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or)
    (a b : List Bool) (hlen : a.length = b.length) (hle : ∀ i, a.getD i false = true → b.getD i false = true) :
    ∀ i, (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) a).getD i false = true →
    (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) b).getD i false = true := by
  induction gs generalizing a b with
  | nil => exact fun i hi => hle i hi
  | cons g gs ih =>
    intro i hi
    apply ih (fun g' hg' => hgs g' (List.mem_cons_of_mem g hg')) _ _ (by simp [hlen]) ?_ i hi
    intro j hj
    by_cases hlt : j < a.length
    · have hltb : j < b.length := hlen ▸ hlt
      rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hlt] at hj
      rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hltb, ← List.getD_eq_getElem _ _ hltb]
      rw [← List.getD_eq_getElem _ _ hlt] at hj
      exact hle j hj
    · have heq : j = a.length := by by_contra hne; rw [List.getD_eq_default _ _ (by simp; omega)] at hj; exact Bool.false_ne_true hj
      subst heq
      rw [List.getD_eq_getElem _ _ (by simp), List.getElem_append_right (Nat.le_refl _)] at hj
      rw [hlen, List.getD_eq_getElem _ _ (by simp), List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self, List.getElem_cons_zero] at hj ⊢
      exact gate_mono g (hgs g (List.mem_cons_self ..)) a b hle hj

set_option maxHeartbeats 0 in
theorem ti_row : ∀ p : Fin 64, PEqualNP.MetaComplexity.tableIndex (fun i : Fin 6 => (p : Nat).testBit i) = p := by decide +kernel

def nmOK (T p q : Nat) : Bool :=
  Nat.blt p 64 && Nat.blt q 64 && Nat.beq (Nat.land p q) p && T.testBit p && !(T.testBit q)

theorem tooSmall_nonmono {T Tp V p q : Nat} {E} (hTp : Nat.beq (plainOf T) Tp = true)
    (hnm : nmOK T p q = true)
    (hB : baseOK Tp [0, 1, 2, 3, 4, 5] E = true)
    (hf : LowN true [0, 1, 2, 3, 4, 5] Tp (V - 1))
    {t : Nat} (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt : t < V) : False := by
  classical
  have hTpEq : (if T.testBit 0 then T ^^^ full else T) = Tp := Nat.eq_of_beq_eq_true hTp
  have hB' : baseOK (if T.testBit 0 then T ^^^ full else T) [0, 1, 2, 3, 4, 5] E = true := hTpEq.symm ▸ hB
  simp only [nmOK, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hnm
  obtain ⟨⟨⟨⟨hp, hq⟩, hle'⟩, htp⟩, htq⟩ := hnm
  have hle : p &&& q = p := Nat.eq_of_beq_eq_true hle'
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have hasNot : ∃ g ∈ C.gates, isNot g = true := by
    by_contra hm
    push Not at hm
    have hgs : ∀ g ∈ C.gates, g.op = GateOp.and ∨ g.op = GateOp.or := by
      intro g hg
      have h1 := (legal g hg).1
      rcases h1 with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · simp only [Set.mem_singleton_iff] at h; have := hm g hg; simp [isNot, h] at this
    have hp0 : C.eval (List.ofFn fun i : Fin 6 => p.testBit i) = true := by
      rw [correct]; unfold fOf; have := ti_row ⟨p, hp⟩; simp only [Fin.val_mk] at this; rw [this, htp]
    have hq0 : C.eval (List.ofFn fun i : Fin 6 => q.testBit i) = false := by
      rw [correct]; unfold fOf; have := ti_row ⟨q, hq⟩; simp only [Fin.val_mk] at this; rw [this, htq]
    have hw : (C.wires (List.ofFn fun i : Fin 6 => q.testBit i)).getD C.output false = true :=
      wires_mono C.gates hgs _ _ (by simp) (fun i hi => by
        have hi6 : i < 6 := by by_contra hge; rw [List.getD_eq_default _ _ (by simp; omega)] at hi; exact Bool.false_ne_true hi
        rw [List.getD_eq_getElem _ _ (by simp [hi6]), List.getElem_ofFn] at hi
        rw [List.getD_eq_getElem _ _ (by simp [hi6]), List.getElem_ofFn]
        have he : (p &&& q).testBit i = p.testBit i := congrArg (fun z => z.testBit i) hle
        rw [Nat.testBit_and, hi, Bool.true_and] at he; exact he) C.output hp0
    simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
  obtain ⟨g, hg, hop⟩ := hasNot
  have lt : C.gates.countP (fun q => !isNot q) < C.gates.length := by
    rcases Nat.lt_or_ge (C.gates.countP (fun q => !isNot q)) C.gates.length with h | h
    · exact h
    · have eq := List.countP_eq_length.mp (Nat.le_antisymm List.countP_le_length h) g hg; simp [hop] at eq
  obtain ⟨k, hk, run⟩ := physical hB' true C legal (by simp) (Or.inr rfl) correct
  exact excludes hB hf k (by omega) (hTpEq ▸ run)

private lemma mono_ops (gs : List Gate)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hno : ∀ g ∈ gs, isNot g = false) :
    ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or := by
  intro g hg
  rcases (legal g hg).1 with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · simp only [Set.mem_singleton_iff] at h
    have := hno g hg
    simp [isNot, h] at this

private lemma foldl_split_not (gs : List Gate) (h : gs.countP isNot = 1) :
    ∃ pre g post, gs = pre ++ g :: post ∧ isNot g = true ∧
      (∀ x ∈ pre, isNot x = false) ∧ (∀ x ∈ post, isNot x = false) := by
  induction gs with
  | nil => simp at h
  | cons g gs ih =>
    rw [List.countP_cons] at h
    cases hg : isNot g
    · simp only [hg, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨pre, g', post, eq, hg', hp, hq⟩ := ih h
      refine ⟨g :: pre, g', post, by simp [eq], hg', ?_, hq⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hg
      · exact hp x hx
    · simp only [hg, ↓reduceIte] at h
      refine ⟨[], g, gs, rfl, hg, by simp, ?_⟩
      intro x hx
      have hz0 : gs.countP isNot = 0 := by omega
      rw [List.countP_eq_zero] at hz0
      cases hqx : isNot x
      · rfl
      · exact absurd hqx (hz0 x hx)

private lemma wires_len (gs : List Gate) (a : List Bool) :
    (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) a).length = a.length + gs.length := by
  induction gs generalizing a with
  | nil => simp
  | cons g gs ih => simp only [List.foldl_cons, ih, List.length_append, List.length_cons, List.length_nil]; omega

private lemma le_inputs (p q : Nat) (hle : p &&& q = p) :
    ∀ i, (List.ofFn fun j : Fin 6 => p.testBit j).getD i false = true →
      (List.ofFn fun j : Fin 6 => q.testBit j).getD i false = true := by
  intro i hi
  have hi6 : i < 6 := by
    by_contra hge
    rw [List.getD_eq_default _ _ (by simp; omega)] at hi
    exact Bool.false_ne_true hi
  rw [List.getD_eq_getElem _ _ (by simp [hi6]), List.getElem_ofFn] at hi
  rw [List.getD_eq_getElem _ _ (by simp [hi6]), List.getElem_ofFn]
  have he : (p &&& q).testBit i = p.testBit i := congrArg (fun z => z.testBit i) hle
  rw [Nat.testBit_and, hi, Bool.true_and] at he
  exact he

private lemma le_step_eq {wa wb : List Bool} {va vb : Bool} (hlen : wa.length = wb.length)
    (hle : ∀ i, wa.getD i false = true → wb.getD i false = true) (hveq : va = vb) :
    ∀ i, (wa ++ [va]).getD i false = true → (wb ++ [vb]).getD i false = true := by
  intro i hi
  by_cases hlt : i < wa.length
  · have hltb : i < wb.length := hlen ▸ hlt
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hlt] at hi
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hltb, ← List.getD_eq_getElem _ _ hltb]
    exact hle i (by rwa [List.getD_eq_getElem _ _ hlt])
  · by_cases heq : i = wa.length
    · subst heq
      rw [List.getD_eq_getElem _ _ (by simp), List.getElem_append_right (Nat.le_refl _)] at hi
      rw [hlen, List.getD_eq_getElem _ _ (by simp), List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self, List.getElem_cons_zero] at hi ⊢
      exact hveq ▸ hi
    · rw [List.getD_eq_default _ _ (by simp; omega)] at hi
      exact Bool.noConfusion hi

private lemma not_eval_anti (g : Gate) (hg : g.op = GateOp.not) {wa wb : List Bool}
    (hle : ∀ i, wa.getD i false = true → wb.getD i false = true) :
    g.op.eval (g.inputs.map fun j => wb.getD j false) = true →
      g.op.eval (g.inputs.map fun j => wa.getD j false) = true := by
  intro hv
  rw [hg] at hv ⊢
  cases hin : g.inputs with
  | nil => simp [GateOp.eval]
  | cons idx _ =>
    simp only [hin, List.map_cons, List.headD_cons, GateOp.eval, Bool.not_eq_true'] at hv ⊢
    by_contra hwt
    have hwa : wa.getD idx false = true := by cases hq : wa.getD idx false <;> simp_all
    rw [hle idx hwa] at hv
    exact Bool.noConfusion hv

private lemma countP_split (gs : List Gate) :
    gs.countP isNot + gs.countP (fun q => !isNot q) = gs.length := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
    rw [List.countP_cons, List.countP_cons]
    cases isNot g <;> simp <;> omega

def nm2OK (T p0 p1 p2 p3 : Nat) : Bool :=
  Nat.blt p0 64 && Nat.blt p1 64 && Nat.blt p2 64 && Nat.blt p3 64 &&
  Nat.beq (Nat.land p0 p1) p0 && Nat.beq (Nat.land p1 p2) p1 && Nat.beq (Nat.land p2 p3) p2 &&
  T.testBit p0 && !(T.testBit p1) && T.testBit p2 && !(T.testBit p3)

theorem tooSmall_two_not {T Tp V p0 p1 p2 p3 : Nat} {E} (hTp : Nat.beq (plainOf T) Tp = true)
    (hnm : nm2OK T p0 p1 p2 p3 = true)
    (hB : baseOK Tp [0, 1, 2, 3, 4, 5] E = true)
    (hf : LowN true [0, 1, 2, 3, 4, 5] Tp (V - 2))
    {t : Nat} (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt : t < V) : False := by
  classical
  have hTpEq : (if T.testBit 0 then T ^^^ full else T) = Tp := Nat.eq_of_beq_eq_true hTp
  have hB' : baseOK (if T.testBit 0 then T ^^^ full else T) [0, 1, 2, 3, 4, 5] E = true := hTpEq.symm ▸ hB
  simp only [nm2OK, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hnm
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp0, hp1⟩, hp2⟩, hp3⟩, h01'⟩, h12'⟩, h23'⟩, ht0⟩, ht1⟩, ht2⟩, ht3⟩ := hnm
  have h01 : p0 &&& p1 = p0 := Nat.eq_of_beq_eq_true h01'
  have h12 : p1 &&& p2 = p1 := Nat.eq_of_beq_eq_true h12'
  have h23 : p2 &&& p3 = p2 := Nat.eq_of_beq_eq_true h23'
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have twoNots : 2 ≤ C.gates.countP isNot := by
    by_contra hlt2
    have hle1 : C.gates.countP isNot ≤ 1 := by omega
    let x := fun p : Nat => List.ofFn fun i : Fin 6 => p.testBit i
    have eval_bit : ∀ (p : Nat) (hp : p < 64), C.eval (x p) = T.testBit p := by
      intro p hp
      rw [correct]; unfold fOf; have := ti_row ⟨p, hp⟩; simp only at this; rw [this]
    rcases Nat.eq_zero_or_pos (C.gates.countP isNot) with h0 | hpos
    · have hno : ∀ g ∈ C.gates, isNot g = false := fun g hg => by
        by_contra hnt
        have := List.countP_eq_zero.mp h0 g hg
        exact hnt (by cases hq : isNot g <;> simp_all)
      have hw : (C.wires (x p1)).getD C.output false = true :=
        wires_mono C.gates (mono_ops C.gates legal hno) _ _ (by simp) (le_inputs p0 p1 h01) C.output
          ((eval_bit p0 hp0).trans ht0 ▸ rfl)
      have hq0 : C.eval (x p1) = false := (eval_bit p1 hp1).trans ht1
      simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
    · have h1 : C.gates.countP isNot = 1 := by omega
      obtain ⟨pre, g, post, eqg, hgnot, hpre, hpost⟩ := foldl_split_not C.gates h1
      have lgpre : ∀ q ∈ pre, q.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ q.inputs.length ≤ 2 :=
        fun q hq => legal q (eqg ▸ List.mem_append_left _ hq)
      have lgpost : ∀ q ∈ post, q.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ q.inputs.length ≤ 2 :=
        fun q hq => legal q (eqg ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hq))
      have hgop : g.op = GateOp.not := by cases hgo : g.op <;> simp_all [isNot]
      let stepW := fun (w : List Bool) (q : Gate) => w ++ [q.op.eval (q.inputs.map fun j => w.getD j false)]
      let preW := fun p : Nat => pre.foldl stepW (x p)
      let gval := fun p : Nat => g.op.eval (g.inputs.map fun j => (preW p).getD j false)
      have wsplit : ∀ p : Nat, C.wires (x p) = post.foldl stepW (preW p ++ [gval p]) := by
        intro p; unfold Circuit.wires; rw [eqg, List.foldl_append, List.foldl_cons]
      have hpre01 : ∀ i, (preW p0).getD i false = true → (preW p1).getD i false = true :=
        wires_mono pre (mono_ops pre lgpre hpre) (x p0) (x p1) rfl (le_inputs p0 p1 h01)
      have hpre12 : ∀ i, (preW p1).getD i false = true → (preW p2).getD i false = true :=
        wires_mono pre (mono_ops pre lgpre hpre) (x p1) (x p2) rfl (le_inputs p1 p2 h12)
      have hpre23 : ∀ i, (preW p2).getD i false = true → (preW p3).getD i false = true :=
        wires_mono pre (mono_ops pre lgpre hpre) (x p2) (x p3) rfl (le_inputs p2 p3 h23)
      have l01 : (preW p0).length = (preW p1).length := by
        dsimp only [preW, stepW]; rw [wires_len, wires_len]; simp [x]
      have l23 : (preW p2).length = (preW p3).length := by
        dsimp only [preW, stepW]; rw [wires_len, wires_len]; simp [x]
      cases hv1 : gval p1
      · have hv2 : gval p2 = false := by
          by_contra hv2t
          have h2t : gval p2 = true := by cases hq : gval p2 <;> simp_all
          have := not_eval_anti g hgop hpre12 h2t
          change gval p1 = true at this
          rw [hv1] at this; exact Bool.noConfusion this
        have hv3 : gval p3 = false := by
          by_contra hv3t
          have h3t : gval p3 = true := by cases hq : gval p3 <;> simp_all
          have := not_eval_anti g hgop hpre23 h3t
          change gval p2 = true at this
          rw [hv2] at this; exact Bool.noConfusion this
        have hstep23 := le_step_eq l23 hpre23 (hv2.trans hv3.symm)
        have hw : (C.wires (x p3)).getD C.output false = true := by
          rw [wsplit p3]
          apply wires_mono post (mono_ops post lgpost hpost) (preW p2 ++ [gval p2]) (preW p3 ++ [gval p3]) (by simp [l23]) hstep23 C.output
          rw [← wsplit p2]; exact (eval_bit p2 hp2).trans ht2
        have hq0 : C.eval (x p3) = false := (eval_bit p3 hp3).trans ht3
        simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
      · have hv0 : gval p0 = true := not_eval_anti g hgop hpre01 hv1
        have hstep01 := le_step_eq l01 hpre01 (hv0.trans hv1.symm)
        have hw : (C.wires (x p1)).getD C.output false = true := by
          rw [wsplit p1]
          apply wires_mono post (mono_ops post lgpost hpost) (preW p0 ++ [gval p0]) (preW p1 ++ [gval p1]) (by simp [l01]) hstep01 C.output
          rw [← wsplit p0]; exact (eval_bit p0 hp0).trans ht0
        have hq0 : C.eval (x p1) = false := (eval_bit p1 hp1).trans ht1
        simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
  have hsum := countP_split C.gates
  have lt : C.gates.countP (fun q => !isNot q) < V - 2 := by omega
  obtain ⟨k, hk, run⟩ := physical hB' true C legal (by simp) (Or.inr rfl) correct
  exact excludes hB hf k (by omega) (hTpEq ▸ run)

def w0 : Nat := 723401728380766730
def w1 : Nat := 5787213827046133840
def w2 : Nat := 14757395258967641292
def w3 : Nat := 1012762419733073422
def w4 : Nat := 12297829382473034410
def w5 : Nat := 2459565876494606882
def w6 : Nat := 4919131752989213764
def w7 : Nat := 17361641481138401520
def w8 : Nat := 3617008641903833650
def w9 : Nat := 5497853135693827148
def w10 : Nat := 8102099357864587376
def w11 : Nat := 9982943851654580874
def w12 : Nat := 11719107999768421026
def w13 : Nat := 13889313184910721216
def w14 : Nat := 18229723555195321596
def w15 : Nat := 14468034567615334600
def w16 : Nat := 16204198715729174752
def w17 : Nat := 17940362863843014904
def w18 : Nat := 17072280789786094828
def w19 : Nat := 12587190073825341102
def w20 : Nat := 13455272147882261178
def w21 : Nat := 868082074056920076
def w22 : Nat := 3472328296227680304
def w23 : Nat := 9838263505978427528
def w24 : Nat := 11574427654092267680
def w25 : Nat := 17216961135462248174
def w26 : Nat := 18085043209519168250
def w27 : Nat := 18374966859414961920
def w28 : Nat := 6124988953138320640
def w29 : Nat := 18216212550151634124
def w30 : Nat := 12320347724212513530
def w31 : Nat := 67555025218437360
def w32 : Nat := 17294086455919964160
def w33 : Nat := 71776849222369450
def w34 : Nat := 71777141280145646
def w35 : Nat := 71777192819753210
def w36 : Nat := 922126094231669964
def w37 : Nat := 12321754755499010730
def w38 : Nat := 1085097073538173450
def w39 : Nat := 1085102528146640640
def w40 : Nat := 12252792698994076170
def w41 : Nat := 1085102571096313610
def w42 : Nat := 14758239683897969868
def w43 : Nat := 14762180333572836556
def w44 : Nat := 17221708680643202252
def w45 : Nat := 18230514997409074380
def w46 : Nat := 12299236757356915370
def w47 : Nat := 3689292726763978800
def w48 : Nat := 6196765802360690090
def w49 : Nat := 12254200073877957130
def w50 : Nat := 14974415481129127818
def w51 : Nat := 12321754068304243210
def w52 : Nat := 12321755047556786926
def w53 : Nat := 12321755099096394490
def w54 : Nat := 12374672051132934826
def w55 : Nat := 4222124651642880
def w56 : Nat := 23925373025976320
def w57 : Nat := 23925665083752516
def w58 : Nat := 23925716623360080
def w59 : Nat := 17365863605790044400
def w60 : Nat := 71776119077928960
def w61 : Nat := 18446650250148948650
def w62 : Nat := 18422818335611355050
def w63 : Nat := 230528005979701248
def w64 : Nat := 361695345157406720
def w65 : Nat := 6148820867675914240
def w66 : Nat := 18446742978492890880
def w67 : Nat := 1148435428713435120
def w68 : Nat := 18446462603027742720
def w69 : Nat := 1152651755159227050
def w70 : Nat := 1152654100211371212
def w71 : Nat := 12321567108377804800
def w72 : Nat := 17365598692207165440
def w73 : Nat := 18446479095702163200
def w74 : Nat := 18446556061516125440
def w75 : Nat := 18446738554676574970
def w76 : Nat := 18446743708637331370
def w77 : Nat := 18446744009285042160
def w78 : Nat := 3688504376926679856
def w79 : Nat := 18446687779573189836
def w80 : Nat := 3689292520605548544
def w81 : Nat := 3689330050029789730
def w82 : Nat := 3743336746938728688
def w83 : Nat := 13527593556008217258
def w84 : Nat := 5836471947981967440
def w85 : Nat := 12659524727630441130
def w86 : Nat := 18374873400926579200
def w87 : Nat := 18446725308997431022
def w88 : Nat := 6126302869533818880
def w89 : Nat := 6147507294877799760
def w90 : Nat := 6148914326164296960
def w91 : Nat := 6193857894752256240
def w92 : Nat := 6196765072216249600
def w93 : Nat := 6849787018337015040
def w94 : Nat := 8319081243147980880
def w95 : Nat := 8589302374813881600
def w96 : Nat := 12321717518132545740
def w97 : Nat := 12321744061030441200
def w98 : Nat := 12321754025354570240
def w99 : Nat := 12659491613432581260
def w100 : Nat := 12659529495044140800
def w101 : Nat := 17365775344212091050
def w102 : Nat := 17365810674613076172
def w103 : Nat := 17365862574997893120
def w104 : Nat := 17524614461899665408
def w105 : Nat := 17678299799219466240
def w106 : Nat := 18379095568527895050
def w107 : Nat := 18379132960513182732
def w108 : Nat := 18424225710495236010
def w109 : Nat := 18427603410216550314
def w110 : Nat := 18398892232440938240
def w111 : Nat := 18446463633819894000
def w112 : Nat := 18446550907555369040
def w113 : Nat := 18446726485818470400
def w114 : Nat := 15982393049595305420
def w115 : Nat := 18446740556131335372
def w116 : Nat := 18360329937284300492
def w117 : Nat := 18442521884633399280
def w118 : Nat := 18446650593746332410
def w119 : Nat := 1080880403494997760
def w120 : Nat := 70369817935872250
def w121 : Nat := 1085086035472220160
def w122 : Nat := 1224997790627664128
def w123 : Nat := 3684563667122271010
def w124 : Nat := 18446727516610621680
def w125 : Nat := 12610271374108307200
def w126 : Nat := 12658122850304700330
def w127 : Nat := 14770906264011328764
def w128 : Nat := 14973571339666640844
def w129 : Nat := 15914838024376868060
def w130 : Nat := 18014673391583296000
def w131 : Nat := 18062524867779689130
def w132 : Nat := 18397485201154441040
def w133 : Nat := 18441958926089912302
def w134 : Nat := 12249977906276641280
def w135 : Nat := 18017488184300730890
def w136 : Nat := 14766965554206919918
def w137 : Nat := 6123863036051346684
def w138 : Nat := 14902075604643794638
def w139 : Nat := 13416428008381659696
def w140 : Nat := 14699973487531969536
def w141 : Nat := 14954993707731570570
def w142 : Nat := 18206079296368868520
def w143 : Nat := 47851476196393130
def w144 : Nat := 2449995581255328256
def w145 : Nat := 2497847057451721386
def w146 : Nat := 3674993371882992384
def w147 : Nat := 18432388630850633676
def w148 : Nat := 5832250510525092080
def w149 : Nat := 8574984534393648896
def w150 : Nat := 9847833801217706154
def w151 : Nat := 18082228416801733360
def w152 : Nat := 15924971278159633664
def w153 : Nat := 17207390840222969548
def w154 : Nat := 768438411859724970
def w155 : Nat := 12295014589755599520
def w156 : Nat := 9838338272769133704
def w157 : Nat := 9838338564826909900
def w158 : Nat := 1084258154755919628
def w159 : Nat := 6147678406374912240
def w160 : Nat := 18432107379212156928
def w161 : Nat := 18389322083230547712
def w162 : Nat := 17578658688232845552
def w163 : Nat := 14757170082422194176
def w164 : Nat := 18428941610357145792
def w165 : Nat := 280375465148160
def w166 : Nat := 12297641735351828480
def w167 : Nat := 18442505391958978800
def w168 : Nat := 281251638476748
def w169 : Nat := 57421771435671756
def w170 : Nat := 57646071807790284
def w171 : Nat := 67818908009165040
def w172 : Nat := 4919056694140731392
def w173 : Nat := 15987159432502824140
def w174 : Nat := 12297642465496268970
def w175 : Nat := 12297922840961417130
def w176 : Nat := 1081144286285725440
def w177 : Nat := 1085099281151364108
def w178 : Nat := 3689345503322124336
def w179 : Nat := 3689348595698578176
def w180 : Nat := 4539697694678990592
def w181 : Nat := 4919337361663655748
def w182 : Nat := 18429010879589711808
def w183 : Nat := 13889366167627297008
def w184 : Nat := 13902824189954408688
def w185 : Nat := 14700029562624999168
def w186 : Nat := 14757382013288497344
def w187 : Nat := 14757394382794312704
def w188 : Nat := 17348130476094714048
def w189 : Nat := 17361588498421825728
def w190 : Nat := 17361640450346250240
def w191 : Nat := 18442520853841248000
def w192 : Nat := 17577817561837401072
def w193 : Nat := 6149046044221361356
def w194 : Nat := 6149085781258793200
def w195 : Nat := 6149101243141062400
def w196 : Nat := 8463724059399893040
def w197 : Nat := 8598835140628919040
def w198 : Nat := 9838394347862163336
def w199 : Nat := 12153241756550888700
def w200 : Nat := 12288352837779914700
def w201 : Nat := 12295108391841366000
def w202 : Nat := 18374686483949813760
def w203 : Nat := 14757170958595522764
def w204 : Nat := 18378077429350272012
def w205 : Nat := 12297866911897275596
def w206 : Nat := 12297906648934707440
def w207 : Nat := 12297922110816976640
def w208 : Nat := 224300372118528
def w209 : Nat := 225176545447116
def w210 : Nat := 264913582878960
def w211 : Nat := 17361376567555522560
def w212 : Nat := 14699749187159851008
def w213 : Nat := 71777214289019050
def w214 : Nat := 3689573991001008810
def w215 : Nat := 14757239351654760192
def w216 : Nat := 18446744069414584320
def w217 : Nat := 12303763536922454698
def w218 : Nat := 13527687379282471594
def w219 : Nat := 69269232566016
def w220 : Nat := 18389323178443865856
def w221 : Nat := 281470681808810
def w222 : Nat := 3689348814740796194
def w223 : Nat := 17802463348260864
def w224 : Nat := 22782911724974320
def w225 : Nat := 12321848579054021290
def w226 : Nat := 71777214277877760
def w227 : Nat := 18446462603022172160
def w228 : Nat := 72057589742960640
def w229 : Nat := 72057589743025920
def w230 : Nat := 9838338565972217036
def w231 : Nat := 18446744072277895850
def w232 : Nat := 13895224249615958208
def w233 : Nat := 12321755120565660330
def w234 : Nat := 14738254668493540556
def w235 : Nat := 3675217672255110912
def w236 : Nat := 3689348814455579170
def w237 : Nat := 12297923206033615530
def w238 : Nat := 3689349690628907690
def w239 : Nat := 3689423873304044066
def w240 : Nat := 3689573990428311552
def w241 : Nat := 3689573991286243242
def w242 : Nat := 13889382454143287232
def w243 : Nat := 4557430887737720832
def w244 : Nat := 4557430887737736960
def w245 : Nat := 4557430888797454122
def w246 : Nat := 5787390436101386480
def w247 : Nat := 6148914689804861440
def w248 : Nat := 9857404096456984780
def w249 : Nat := 13816973011718941354
def w250 : Nat := 18446463698227691520
def w251 : Nat := 14754004313567183040
def w252 : Nat := 18446744072648442048
def w253 : Nat := 18446744072850505728
def w254 : Nat := 18446744073692774400
def w255 : Nat := 18446744073692839680
def w256 : Nat := 18446744073705406656
def w257 : Nat := 18440763559381745856
def w258 : Nat := 18432387754677305088
def w259 : Nat := 18446674803415892160
def w260 : Nat := 18446463698238832810
def w261 : Nat := 12303740447178271402
def w262 : Nat := 18446463693949501440
def w263 : Nat := 18446744069414649600
def w264 : Nat := 14757450457887342336
def w265 : Nat := 281105609588650
def w266 : Nat := 281122789457838
def w267 : Nat := 281470681787050
def w268 : Nat := 18446744073703980970
def w269 : Nat := 3390945400458252
def w270 : Nat := 5911064705236992
def w271 : Nat := 24206843702149120
def w272 : Nat := 18446744073703915520
def w273 : Nat := 18422817605466914560
def w274 : Nat := 23925738092625920
def w275 : Nat := 18398892597507587840
def w276 : Nat := 14762180406586166476
def w277 : Nat := 23925738096820288
def w278 : Nat := 24019196580986880
def w279 : Nat := 18445320141726740720
def w280 : Nat := 54255126407332032
def w281 : Nat := 72057589754145450
def w282 : Nat := 6149102336926023680
def w283 : Nat := 15987178193492639744
def w284 : Nat := 18398705680530800640
def w285 : Nat := 18446744069583014410
def w286 : Nat := 18446744069987246626
def w287 : Nat := 18446744072277852160
def w288 : Nat := 18446744073703959210
def w289 : Nat := 67818909351342320
def w290 : Nat := 68384065575908082
def w291 : Nat := 68663332939493616
def w292 : Nat := 70633657776926960
def w293 : Nat := 18446463696812769450
def w294 : Nat := 14757320200119158920
def w295 : Nat := 14757451334060670924
def w296 : Nat := 18446462601596108800
def w297 : Nat := 71777214294589610
def w298 : Nat := 71870672766238720
def w299 : Nat := 72056494543077120
def w300 : Nat := 1085102592520621068
def w301 : Nat := 15046755950319947984
def w302 : Nat := 17361641480329937088
def w303 : Nat := 17506321826814554866
def w304 : Nat := 18085032171453214960
def w305 : Nat := 72057589743618570
def w306 : Nat := 72057589745197602
def w307 : Nat := 72057589751908488
def w308 : Nat := 72057589753487520
def w309 : Nat := 72057589755592896
def w310 : Nat := 289369487445330948
def w311 : Nat := 890881894860718080
def w312 : Nat := 936748718198095872
def w313 : Nat := 6125175870115086080
def w314 : Nat := 6148820866244280320
def w315 : Nat := 18446744069414628010
def w316 : Nat := 18446744069425725610
def w317 : Nat := 6148821231316500480
def w318 : Nat := 6148914689804883200
def w319 : Nat := 6148914691230924800
def w320 : Nat := 6148914691230946560
def w321 : Nat := 6148915419949301760
def w322 : Nat := 6149008514797120170
def w323 : Nat := 6149101606781583360
def w324 : Nat := 6149101606781648640
def w325 : Nat := 6172840429334713770
def w326 : Nat := 6196672707501752320
def w327 : Nat := 6196765435845672960
def w328 : Nat := 6196766165990113280
def w329 : Nat := 6196766167416198400
def w330 : Nat := 6196953082966835200
def w331 : Nat := 18446744072277852330
def w332 : Nat := 12297642465496312490
def w333 : Nat := 12297651261589293226
def w334 : Nat := 12297828652328593920
def w335 : Nat := 12297828652328594090
def w336 : Nat := 12297829382472990890
def w337 : Nat := 12321755117702348800
def w338 : Nat := 12321755120554519040
def w339 : Nat := 12321848576190709760
def w340 : Nat := 12609989891900571648
def w341 : Nat := 18446744070840669440
def w342 : Nat := 18374966859414940160
def w343 : Nat := 18398705676252610560
def w344 : Nat := 18398892593229332480
def w345 : Nat := 18398893323373772800
def w346 : Nat := 18423663129908871168
def w347 : Nat := 18446462963805061120
def w348 : Nat := 18446476888089034752
def w349 : Nat := 18446556422293422080
def w350 : Nat := 18446557152437862400
def w351 : Nat := 18446650610926223360
def w352 : Nat := 18446650613789534890
def w353 : Nat := 18446743339270144000
def w354 : Nat := 18446744069414584490
def w355 : Nat := 18446744069414606080
def w356 : Nat := 18446744069414627840
def w357 : Nat := 18446744069414646528
def w358 : Nat := 18446744069414649770
def w359 : Nat := 18446744069425725440
def w360 : Nat := 18446744069425769130
def w361 : Nat := 18446744070773559552
def w362 : Nat := 18446744070840647680
def w363 : Nat := 18446744072266711040
def w364 : Nat := 18446744072266754560
def w365 : Nat := 18446744072266754730
def w366 : Nat := 18446744072266776320
def w367 : Nat := 18446744072277895680
def w368 : Nat := 18446744072277917610
def w369 : Nat := 18446744073491447808
def w370 : Nat := 18446744073502127010
def w371 : Nat := 18446744073692817920
def w372 : Nat := 12297829382473056170
def w373 : Nat := 12297829747545254570
def w374 : Nat := 12297918442914905002
def w375 : Nat := 12297922840961395370
def w376 : Nat := 868082078133783564
def w377 : Nat := 868082769841622190
def w378 : Nat := 868083117733973004
def w379 : Nat := 868085372591804172
def w380 : Nat := 868349255382531852
def w381 : Nat := 868926498987248652
def w382 : Nat := 913681020294663180
def w383 : Nat := 913681716079365294
def w384 : Nat := 940421143088401420
def w385 : Nat := 1084254856221035532
def w386 : Nat := 1152657617700129450
def w387 : Nat := 1152921500490836650
def w388 : Nat := 2518342263435883250
def w389 : Nat := 3044198323197050880
def w390 : Nat := 3526583422635012336
def w391 : Nat := 3689423873587050240
def w392 : Nat := 3689480167726754474
def w393 : Nat := 3689572896070696704
def w394 : Nat := 3689573991283949568
def w395 : Nat := 3743600629729456368
def w396 : Nat := 3746770585886794410
def w397 : Nat := 3746994886258895530
def w398 : Nat := 4539628425446424576
def w399 : Nat := 16927600444109941482
def w400 : Nat := 15402545749803718080
def w401 : Nat := 18440833009002938346
def w402 : Nat := 4551519824092217130
def w403 : Nat := 4557361618505170944
def w404 : Nat := 4557430618215890688
def w405 : Nat := 4557430888090047744
def w406 : Nat := 4557430888445127210
def w407 : Nat := 4557430888794685440
def w408 : Nat := 4557641993970319104
def w409 : Nat := 4629911799125295168
def w410 : Nat := 13901135314323947754
def w411 : Nat := 6147501797319659600
def w412 : Nat := 14757395257822316680
def w413 : Nat := 18446744070121990698
def w414 : Nat := 18446744073355848426
def w415 : Nat := 14771750700680120490
def w416 : Nat := 17365863668866785450
def w417 : Nat := 18446744073692839850
def w418 : Nat := 13889365961468866752
def w419 : Nat := 13902876966512554224
def w420 : Nat := 14703140132560309260
def w421 : Nat := 14757382064828104908
def w422 : Nat := 17348077699536568512
def w423 : Nat := 17361588704580255984
def w424 : Nat := 17361644779673285616
def w425 : Nat := 17577814263302516976
def w426 : Nat := 18226332609794863344
def w427 : Nat := 14757398557502525388
def w428 : Nat := 6148925684921143040
def w429 : Nat := 6148952073200218880
def w430 : Nat := 6149064223386291200
def w431 : Nat := 6149090611665367040
def w432 : Nat := 6149102338352152320
def w433 : Nat := 6704747192488037388
def w434 : Nat := 6704836252929907980
def w435 : Nat := 6869490630435799040
def w436 : Nat := 6872316418017222400
def w437 : Nat := 6872316419611033600
def w438 : Nat := 8589208916325498880
def w439 : Nat := 8598872887950049280
def w440 : Nat := 8608480056630015744
def w441 : Nat := 8608480565726806016
def w442 : Nat := 8608480565726836480
def w443 : Nat := 8608480567723294720
def w444 : Nat := 9169187276335371520
def w445 : Nat := 9838113388281462784
def w446 : Nat := 18432332555757604044
def w447 : Nat := 9838301035402668714
def w448 : Nat := 12153149036796881064
def w449 : Nat := 12295003594639319200
def w450 : Nat := 12587011952941599918
def w451 : Nat := 16927554264621564138
def w452 : Nat := 12297652773417781770
def w453 : Nat := 12297679264776069666
def w454 : Nat := 12297783202984657066
def w455 : Nat := 12297791853048793224
def w456 : Nat := 12297818344407081120
def w457 : Nat := 12320424647076802800
def w458 : Nat := 12321755119862448320
def w459 : Nat := 12321755119997419520
def w460 : Nat := 12541412310919154700
def w461 : Nat := 12587011257156897804
def w462 : Nat := 13895224246382100480
def w463 : Nat := 13907115645025124352
def w464 : Nat := 13907115648258982080
def w465 : Nat := 18422537230001766400
def w466 : Nat := 14757357729543400106
def w467 : Nat := 14757395258963184776
def w468 : Nat := 16933511504873914368
def w469 : Nat := 16933511508107772096
def w470 : Nat := 18392488947298074624
def w471 : Nat := 18428729400316592042
def w472 : Nat := 18446463697183310016
def w473 : Nat := 18446674800182034432
def w474 : Nat := 18446744069414600448
def w475 : Nat := 18446744069766911232
def w476 : Nat := 18446744070471548928
def w477 : Nat := 18446744070474317610
def w478 : Nat := 18446744072648458176
def w479 : Nat := 18446744073000768960
def w480 : Nat := 18446744073708175338
def w481 : Nat := 15982242639840564480
def w482 : Nat := 17578572591318409890
def w483 : Nat := 17578660955975578368
def w484 : Nat := 13889313185967685824
def w485 : Nat := 13889313365299347690
def w486 : Nat := 13889313391069151472
def w487 : Nat := 13889313455493660864
def w488 : Nat := 13889330845816246480
def w489 : Nat := 13901135133935321280
def w490 : Nat := 13902823983795978432
def w491 : Nat := 13907046108447621312
def w492 : Nat := 14761955522098495488
def w493 : Nat := 14771806775773145770
def w494 : Nat := 14771806776916180992
def w495 : Nat := 15046738289414422720
def w496 : Nat := 15402522660059529408
def w497 : Nat := 15408433634571829440
def w498 : Nat := 15948747482385612800
def w499 : Nat := 15983504673031114960
def w500 : Nat := 15987178193492696320
def w501 : Nat := 15987178197200404480
def w502 : Nat := 16915732135208337600
def w503 : Nat := 16927554084232937664
def w504 : Nat := 17153663487987027470
def w505 : Nat := 17213005032495046880
def w506 : Nat := 17221671515717369856
def w507 : Nat := 17365880161541204650
def w508 : Nat := 17678129739899863040
def w509 : Nat := 17723342341202310400
def w510 : Nat := 17723342345312665600
def w511 : Nat := 18446463694117928970
def w512 : Nat := 18446463694522155042
def w513 : Nat := 18446463696240115848
def w514 : Nat := 18446463696644341920
def w515 : Nat := 18446480189487188650
def w516 : Nat := 18446519771905794730
def w517 : Nat := 18446556426571633920
def w518 : Nat := 18446687997184870570
def w519 : Nat := 18446727579603476650
def w520 : Nat := 17578660895846036210
def w521 : Nat := 17578661986767729648
def w522 : Nat := 17723336826295808240
def w523 : Nat := 18378077425273408524
def w524 : Nat := 18378642586917015054
def w525 : Nat := 18378925164844551180
def w526 : Nat := 18378925165700189196
def w527 : Nat := 18397469395674788080
def w528 : Nat := 18423676375588015116
def w529 : Nat := 18428941609300181184
def w530 : Nat := 18428994593073721584
def w531 : Nat := 18433462870891090128
def w532 : Nat := 18437984131425034464
def w533 : Nat := 18442505391100182720
def w534 : Nat := 18442505391875092720
def w535 : Nat := 18442505391955820736
def w536 : Nat := 18446744071705233544
def w537 : Nat := 18446744072109465760
def w538 : Nat := 12297852472217223082
def w539 : Nat := 13527611517561453312
def w540 : Nat := 65280
def w541 : Nat := 11141290
def w542 : Nat := 16711680
def w543 : Nat := 1426085120
def w544 : Nat := 1431633920
def w545 : Nat := 2863311530
def w546 : Nat := 3435973836
def w547 : Nat := 4042322160
def w548 : Nat := 4278190080
def w549 : Nat := 4289396650
def w550 : Nat := 4294901760
def w551 : Nat := 4294945450
def w552 : Nat := 4294967040
def w553 : Nat := 730144440490
def w554 : Nat := 1095216660480
def w555 : Nat := 16492674420480
def w556 : Nat := 56075093029632
def w557 : Nat := 93458488382720
def w558 : Nat := 93823560581120
def w559 : Nat := 186916976765440
def w560 : Nat := 187647121205930
def w561 : Nat := 263882790727680
def w562 : Nat := 267181325611776
def w563 : Nat := 280375465082880
def w564 : Nat := 280375465126400
def w565 : Nat := 12659337080509235200
def w566 : Nat := 14974187289516638208
def w567 : Nat := 15986934255957377024
def w568 : Nat := 17216698429492559872
def w569 : Nat := 18229445395933298688
def w570 : Nat := 18446462602168762368
def w571 : Nat := 280378901069772
def w572 : Nat := 280379507408880
def w573 : Nat := 17732923536900096
def w574 : Nat := 47850746051952640
def w575 : Nat := 48038393173158570
def w576 : Nat := 67253750442421998
def w577 : Nat := 18446744072850558156
def w578 : Nat := 68398419356614656
def w579 : Nat := 70644695842880250
def w580 : Nat := 71776119061217280
def w581 : Nat := 18374966857988876800
def w582 : Nat := 72057589756382412
def w583 : Nat := 72057589758750960
def w584 : Nat := 723671108729634570
def w585 : Nat := 792363097690933770
def w586 : Nat := 936480493413534732
def w587 : Nat := 5836754178872987904
def w588 : Nat := 5859464591549988864
def w589 : Nat := 6124895494649937920
def w590 : Nat := 6124988951712235520
def w591 : Nat := 6727546665606908940
def w592 : Nat := 12249790989299875840
def w593 : Nat := 12249978636421081770
def w594 : Nat := 12250071364765024000
def w595 : Nat := 12297923203170304000
def w596 : Nat := 17509995355293351936
def w597 : Nat := 17555862178641408930
def w598 : Nat := 18374686479671623680
def w599 : Nat := 18374967950353367040
def w600 : Nat := 18422724877122972330
def w601 : Nat := 18422818331321958400
def w602 : Nat := 18423944252698329006
def w603 : Nat := 18446650245854003200
def w604 : Nat := 18446654665375329966
def w605 : Nat := 18446742974197923840
def w606 : Nat := 18446743030032498444
def w607 : Nat := 18446744069431296000
def w608 : Nat := 18446744070846218240
def w609 : Nat := 18446744073709529770
def w610 : Nat := 18446744073709551360
def w611 : Nat := 1080863910820577280
def w612 : Nat := 1083959766197927850
def w613 : Nat := 1513232564892996864
def w614 : Nat := 1519120449661108224
def w615 : Nat := 2459808868564401954
def w616 : Nat := 2521771846362145314
def w617 : Nat := 3038287259199220266
def w618 : Nat := 3472555895134682928
def w619 : Nat := 3530593616420352048
def w620 : Nat := 3674937296789962752
def w621 : Nat := 3684788551609941930
def w622 : Nat := 14699974363705298124
def w623 : Nat := 3708432819026329600
def w624 : Nat := 3746751529407685290
def w625 : Nat := 4557407708860328490
def w626 : Nat := 4971767573646361668
def w627 : Nat := 5787406241581039440
def w628 : Nat := 6125139362893061580
def w629 : Nat := 6125165905790957040
def w630 : Nat := 18446744069666246400
def w631 : Nat := 18446744070270235392
def w632 : Nat := 18446744072837188608
def w633 : Nat := 18446744073441177600
def w634 : Nat := 17293822573129236480
def w635 : Nat := 17361377598347673840
def w636 : Nat := 17361657973812822000
def w637 : Nat := 6187102340690804940
def w638 : Nat := 6869413300897386240
def w639 : Nat := 6872316011595390720
def w640 : Nat := 8444378152304670000
def w641 : Nat := 9871759028214794376
def w642 : Nat := 11574515958619894000
def w643 : Nat := 11574532107696930720
def w644 : Nat := 11601167776886005920
def w645 : Nat := 18446744073456906480
def w646 : Nat := 12297923206022496000
def w647 : Nat := 18446720893771049706
def w648 : Nat := 18446743803126611904
def w649 : Nat := 14738310889611001770
def w650 : Nat := 14771675569963632810
def w651 : Nat := 14771750482783227084
def w652 : Nat := 14974339614826793610
def w653 : Nat := 14974414888423640832
def w654 : Nat := 15948877959487933440
def w655 : Nat := 15987177248027172096
def w656 : Nat := 17149970090989514478
def w657 : Nat := 17216699451694776558
def w658 : Nat := 17216960113260031488
def w659 : Nat := 17294087486712115440
def w660 : Nat := 17339139675023015850
def w661 : Nat := 17361553176610775200
def w662 : Nat := 17721757996317431040
def w663 : Nat := 17723341293061797120
def w664 : Nat := 18014674465325120250
def w665 : Nat := 18084768331612160250
def w666 : Nat := 18085042135777344000
def w667 : Nat := 18374686482523750400
def w668 : Nat := 18374911660495260876
def w669 : Nat := 18374686483963235532
def w670 : Nat := 18374686483965604080
def w671 : Nat := 18374967953205537450
def w672 : Nat := 18377512271783528970
def w673 : Nat := 18384294162584445474
def w674 : Nat := 18388250265551646768
def w675 : Nat := 18389228770771053090
def w676 : Nat := 18393901841219077188
def w677 : Nat := 18397292786619535440
def w678 : Nat := 18413117198488340616
def w679 : Nat := 18419899089289257120
def w680 : Nat := 18422553765625859850
def w681 : Nat := 18422593451123684130
def w682 : Nat := 18422762114489437320
def w683 : Nat := 18422801799987261600
def w684 : Nat := 18432294880304474760
def w685 : Nat := 18442428082547632800
def w686 : Nat := 18446463697385423052
def w687 : Nat := 18446463697991762160
def w688 : Nat := 18446650250132236800
def w689 : Nat := 18446742977061235200
def w690 : Nat := 14738254668489084040

def s0_T : Nat := 4774451407313060418
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[]],[1,6],[0,2,3,4,5,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide)) (by decide +kernel)
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 63 2 6 65 4095 s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[0,2,8,1,3,4,5,6,7,9,10,11,12,13,14]]
def s0_d_2 : List (List Nat) := [[w0,w1,w2],[w3,w4,w2],[w5,w6,w7],[w8,w4,w7],[w9,w4,w7],[w10,w4,w2],[w11,w2,w7],[w12,w2,w7],[w4,w13,w14],[w4,w15,w7],[w4,w2,w16],[w4,w2,w17],[w4,w18,w7],[w19,w2,w7],[w20,w2,w7]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 15 = s0_d_2.length := rfl
def s0_d_3 : List (List Nat) := [[w0,w4,w2,w7],[w21,w4,w2,w7],[w5,w4,w2,w7],[w22,w4,w2,w7],[w6,w4,w2,w7],[w1,w4,w2,w7],[w23,w4,w2,w7],[w24,w4,w2,w7],[w4,w13,w2,w7],[w4,w2,w25,w7],[w4,w2,w7,w26],[w4,w2,w7,w14]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 15) (nx := s0_x_2) (decHints s0_P 18 [5887905663697388208,2397090]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
def s0_x_3 := toC16 s0_d_3
theorem s0_n_3 : 12 = s0_d_3.length := rfl
def s0_d_4 : List (List Nat) := [[w4,w2,w7]]
set_option maxHeartbeats 0 in
theorem s0_l_4 : LevelN true s0_T 4 s0_d_4 := levelStep_fast (nl := 12) (nx := s0_x_3) (decHints s0_P 12 [1179442590798231]) s0_cfg s0_l_3 s0_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 5 := lowSearch s0_B s0_l_4 (by decide +kernel)

def s1_T : Nat := 4846510100879393602
def s1_R : List Nat := [0,1,2,3]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s1_s_0 : SliceProp true s1_R s1_T (71777214294589695,5,[0,1,2],false) := mkSlice (w := 0) s1_B s0_B s0_L (by decide +kernel)
def s1_Z : List SliceD := [(71777214294589695,5,[0,1,2],false)]
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := by
  intro s hs
  unfold s1_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s1_s_0
  exact absurd hs (by simp)
def s1_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[],[1,6,8,9,14],[0,2,3,4,5,7,10,11,12,13,15])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 1 1 2047 5 11 17600780175361 36028797018963967 s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0]]
def s1_d_5 : List (List Nat) := [[w4,w2,w7,w27]]
set_option maxHeartbeats 0 in
theorem s1_l_5 : LevelN true s1_T 5 s1_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 2 [53216]) s1_cfg (LevelN_nil true s1_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 6 := lowSearch s1_B s1_l_5 (by decide +kernel)

def s2_T : Nat := 6110914989551146190
def s2_R : List Nat := [0,1,2,3]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s2_s_0 : SliceProp true s2_R s2_T (3689348814741910323,5,[0,2,3],false) := mkSlice (w := 0) s2_B s0_B s0_L (by decide +kernel)
def s2_Z : List SliceD := [(3689348814741910323,5,[0,2,3],false)]
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := by
  intro s hs
  unfold s2_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s2_s_0
  exact absurd hs (by simp)
def s2_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[],[1,2,3,6,7,10,12,14],[0,4,5,8,9,11,13,15])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 1 1 255 8 8 72340172838076673 18446744073709551615 s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0]]
def s2_d_5 : List (List Nat) := [[w4,w2,w7,w27]]
set_option maxHeartbeats 0 in
theorem s2_l_5 : LevelN true s2_T 5 s2_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 2 [36832]) s2_cfg (LevelN_nil true s2_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 6 := lowSearch s2_B s2_l_5 (by decide +kernel)

def s3_T : Nat := 7378697629483820646
def s3_R : List Nat := [0,1]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[],[1,2],[0,3])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide)) (by decide +kernel)
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 3 2 2 5 15 s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := []
def s3_d_2 : List (List Nat) := [[w4,w2]]
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 3 := lowSearch s3_B s3_l_2 (by decide +kernel)

def s4_T : Nat := 1446803456761533460
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s4_s_0 : SliceProp true s4_R s4_T (6148914691236517205,3,[1,2],false) := mkSlice (w := 0) s4_B s3_B s3_L (by decide +kernel)
def s4_Z : List SliceD := [(6148914691236517205,3,[1,2],false)]
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := by
  intro s hs
  unfold s4_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_0
  exact absurd hs (by simp)
def s4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[],[2,4],[0,1,3,5,6,7])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 1 1 63 2 6 65 4095 s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0]]
def s4_d_3 : List (List Nat) := [[w4,w2,w7]]
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 2 [480]) s4_cfg (LevelN_nil true s4_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 4 := lowSearch s4_B s4_l_3 (by decide +kernel)

def s5_T : Nat := 13599952493558414524
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_s_0 : SliceProp true s5_R s5_T (6148914691236517205,3,[1,2],false) := mkSlice (w := 0) s5_B s3_B s3_L (by decide +kernel)
def s5_Z : List SliceD := [(6148914691236517205,3,[1,2],false)]
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := by
  intro s hs
  unfold s5_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_0
  exact absurd hs (by simp)
def s5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[],[2,3,4,5,7],[0,1,6])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 1 1 7 5 3 4681 32767 s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0]]
def s5_d_3 : List (List Nat) := [[w4,w2,w7]]
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 2 [480]) s5_cfg (LevelN_nil true s5_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)

def s6_T : Nat := 6655295901103053916
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceD := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[],[2,3,4,6],[0,1,5,7])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide)) (by decide +kernel)
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 15 4 4 4369 65535 s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := []
def s6_d_2 : List (List Nat) := [[w4,w2,w7]]
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 3 := lowSearch s6_B s6_l_2 (by decide +kernel)

def s7_T : Nat := 12335547604886661936
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,10,11),(1,4,6),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s7_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_1 : SliceProp true s7_R s7_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s7_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_2 : SliceProp true s7_R s7_T (17361641481138401520,3,[0,1,3],true) := mkSlice (w := 4) s7_B s6_B s6_L (by decide +kernel)
def s7_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false),(3689348814741910323,4,[0,2,3],false),(17361641481138401520,3,[0,1,3],true)]
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := by
  intro s hs
  unfold s7_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_2
  exact absurd hs (by simp)
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[4,5,8,9,11,13,15],[0,1,2,3,6,7,10,12,14])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 3 3 511 7 9 18049651735527937 9223372036854775807 s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0,1,2,3,4,5,6]]
def s7_d_3 : List (List Nat) := [[w22,w28,w2,w27],[w28,w2,w14,w27],[w4,w7,w29,w27],[w30,w2,w7,w27]]
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 2) rfl rfl (by decide +kernel)
def s7_x_3 := toC16 s7_d_3
theorem s7_n_3 : 4 = s7_d_3.length := rfl
def s7_d_4 : List (List Nat) := [[w31,w4,w2,w7,w27],[w28,w2,w7,w27],[w4,w2,w32,w7,w27]]
set_option maxHeartbeats 0 in
theorem s7_l_4 : LevelN true s7_T 4 s7_d_4 := levelStep_fast (nl := 4) (nx := s7_x_3) (decHints s7_P 7 [355732998]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_x_4 := toC16 s7_d_4
theorem s7_n_4 : 3 = s7_d_4.length := rfl
def s7_d_5 : List (List Nat) := [[w4,w2,w7,w27]]
set_option maxHeartbeats 0 in
theorem s7_l_5 : LevelN true s7_T 5 s7_d_5 := levelStep_fast (nl := 3) (nx := s7_x_4) (decHints s7_P 9 [2415246002912]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 6 := lowSearch s7_B s7_l_5 (by decide +kernel)

def s8_T : Nat := 10995706271387654296
def s8_R : List Nat := [0,1,2]
def s8_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (17361641481138401520,3,[0,1],true) := mkSlice (w := 4) s8_B s3_B s3_L (by decide +kernel)
def s8_Z : List SliceD := [(17361641481138401520,3,[0,1],true)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  intro s hs
  unfold s8_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_0
  exact absurd hs (by simp)
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[],[3,4,7],[0,1,2,5,6])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 1 1 31 3 5 1057 32767 s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0]]
def s8_d_3 : List (List Nat) := [[w4,w2,w7]]
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 2 [480]) s8_cfg (LevelN_nil true s8_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 4 := lowSearch s8_B s8_l_3 (by decide +kernel)

def s9_T : Nat := 16999659137676274666
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s9_B s8_B s8_L (by decide +kernel)
def s9_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  intro s hs
  unfold s9_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_0
  exact absurd hs (by simp)
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[],[1,3,5,6,7,8,9,11,13,14,15],[0,2,4,10,12])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 1 1 31 11 5 1162219258676257 36028797018963967 s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0]]
def s9_d_4 : List (List Nat) := [[w4,w2,w7,w27]]
set_option maxHeartbeats 0 in
theorem s9_l_4 : LevelN true s9_T 4 s9_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 2 [2016]) s9_cfg (LevelN_nil true s9_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 5 := lowSearch s9_B s9_l_4 (by decide +kernel)

def s10_T : Nat := 5714592174936313678
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
def s10_Z : List SliceD := []
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := fun _ h => by cases h
def s10_C : List (Nat × List (Nat × Nat × Nat)) := []
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[],[1,2,3,6,8,9,10,11,14],[0,4,5,7,12,13,15])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide)) (by decide +kernel)
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 0 0 127 9 7 72624976668147841 9223372036854775807 s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := []
def s10_d_3 : List (List Nat) := [[w4,w2,w7,w27]]
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 0 []) s10_cfg (LevelN_nil true s10_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 4 := lowSearch s10_B s10_l_3 (by decide +kernel)

def s11_T : Nat := 6111196464527922382
def s11_R : List Nat := [0,1,2,3,4]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,1,9),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (3689348814741910323,6,[0,2,3,4],false) := mkSlice (w := 0) s11_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_1 : SliceProp true s11_R s11_T (281470681808895,6,[0,1,2,3],false) := mkSlice (w := 0) s11_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_2 : SliceProp true s11_R s11_T (18446462603027742720,6,[0,1,2,3],true) := mkSlice (w := 16) s11_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_3 : SliceProp true s11_R s11_T (6148914691236517205,5,[1,2,3,4],false) := mkSlice (w := 0) s11_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_4 : SliceProp true s11_R s11_T (1085102592571150095,4,[0,1,3,4],false) := mkSlice (w := 0) s11_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_5 : SliceProp true s11_R s11_T (264913582878960,3,[0,1,3],false) := mkSlice (w := 4) s11_B s6_B s6_L (by decide +kernel)
def s11_Z : List SliceD := [(3689348814741910323,6,[0,2,3,4],false),(281470681808895,6,[0,1,2,3],false),(18446462603027742720,6,[0,1,2,3],true),(6148914691236517205,5,[1,2,3,4],false),(1085102592571150095,4,[0,1,3,4],false),(264913582878960,3,[0,1,3],false)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_5
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[1,2,3,6,7,10,12,14,16,17,18,19,22,23,26,28,30],[0,4,5,8,9,11,13,15,20,21,24,25,27,29,31])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 6 6 32767 17 15 (ofL [35185445863425,35185445863425,35185445863425,35185445863425,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[1,2,4,5,3,0,27,51,57,6,8,10,11,12,13,19],[26,7,9,14,16,17,25,42,55,56,15,18,20,21,22,23],[24,28,30,33,34,44,45,50,58,60,61,62,64,67,80,99],[29,31,32,35,36,37,38,39,40,41,43,46,47,48,49,52],[53,54,59,63,65,66,68,69,70,71,72,73,74,75,76,77],[78,79,81,82,83,84,93,94,95,97,100,101,103,104,105,107],[85,86,87,88,89,90,91,92,96,98,102,106]]
def s11_d_3_0 : List (List Nat) := [[w33,w4,w7,w29],[w34,w28,w2,w7],[w35,w22,w4,w2],[w35,w30,w2,w7],[w36,w37,w7,w27],[w38,w4,w29,w27],[w39,w40,w2,w27],[w41,w28,w2,w27],[w22,w4,w42,w27],[w22,w4,w43,w27],[w22,w4,w44,w27],[w22,w4,w45,w27],[w22,w46,w2,w27],[w22,w37,w2,w27],[w47,w4,w14,w27],[w48,w2,w7,w27],[w49,w2,w7,w27],[w4,w2,w50,w27],[w51,w2,w7,w27],[w37,w7,w29,w27]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_3_0 : LevelN true s11_T 3 s11_d_3_0 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 0 []) s11_cfg (LevelN_nil true s11_T 2) rfl rfl (by decide +kernel)
def s11_d_3_1 : List (List Nat) := [[w52,w2,w7,w27],[w53,w2,w7,w27],[w54,w7,w29,w27]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_3_1 : LevelN true s11_T 3 s11_d_3_1 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 0 []) s11_cfg (LevelN_nil true s11_T 2) rfl rfl (by decide +kernel)
def s11_d_3 : List (List Nat) := (s11_d_3_0 ++ s11_d_3_1)
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := (LevelN_append s11_l_3_0 s11_l_3_1)
def s11_x_3 := toC16 s11_d_3
set_option maxHeartbeats 0 in
theorem s11_n_3 : 23 = s11_d_3.length := by decide +kernel
def s11_d_4_0 : List (List Nat) := [[w55,w22,w4,w2,w27],[w56,w22,w4,w2,w27],[w57,w4,w2,w7,w27],[w58,w4,w2,w7,w27],[w31,w33,w4,w2,w7],[w31,w39,w4,w2,w27],[w31,w4,w2,w59,w27],[w31,w37,w2,w7,w27],[w60,w36,w4,w7,w27],[w60,w40,w2,w7,w27],[w60,w4,w7,w29,w27],[w60,w30,w2,w7,w27],[w33,w28,w2,w7,w27],[w33,w28,w2,w7,w61],[w33,w4,w2,w32,w7],[w33,w4,w2,w7,w62],[w63,w4,w7,w29,w27],[w64,w22,w4,w2,w27],[w36,w65,w4,w7,w27],[w36,w4,w7,w27,w61]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_4_0 : LevelN true s11_T 4 s11_d_4_0 := levelStep_fast (nl := 23) (nx := s11_x_3) (decHints s11_P 17 [14279531627822156556,1910042483081395]) s11_cfg s11_l_3 s11_n_3 rfl (by decide +kernel)
def s11_d_4_1 : List (List Nat) := [[w36,w4,w7,w27,w66],[w38,w28,w2,w7,w27],[w38,w4,w2,w32,w27],[w41,w4,w2,w27,w62],[w67,w4,w2,w27,w68],[w69,w4,w2,w7,w27],[w70,w4,w2,w7,w27],[w22,w28,w2,w27,w61],[w22,w28,w25,w27,w68],[w22,w4,w71,w2,w27],[w22,w4,w2,w72,w27],[w22,w4,w2,w27,w73],[w22,w4,w2,w27,w74],[w22,w4,w2,w27,w75],[w22,w4,w2,w27,w76],[w22,w4,w2,w27,w77],[w78,w4,w7,w27,w79],[w80,w40,w2,w7,w27],[w80,w4,w7,w29,w27],[w80,w30,w2,w7,w27]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_4_1 : LevelN true s11_T 4 s11_d_4_1 := levelStep_fast (nl := 23) (nx := s11_x_3) (decHints s11_P 9 [345277004918766363]) s11_cfg s11_l_3 s11_n_3 rfl (by decide +kernel)
def s11_d_4_2 : List (List Nat) := [[w81,w28,w2,w7,w27],[w82,w4,w2,w7,w27],[w1,w37,w2,w7,w27],[w1,w83,w2,w7,w27],[w84,w4,w2,w7,w27],[w28,w37,w2,w7,w27],[w28,w85,w2,w7,w27],[w28,w83,w2,w7,w27],[w28,w2,w7,w86,w61],[w28,w2,w7,w27,w87],[w28,w2,w7,w27,w75],[w28,w2,w7,w27,w76],[w28,w2,w14,w27,w61],[w88,w30,w2,w7,w27],[w89,w2,w7,w27,w61],[w65,w4,w7,w29,w27],[w65,w30,w2,w7,w27],[w90,w2,w7,w26,w27],[w90,w2,w7,w27,w62],[w91,w4,w2,w7,w27]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_4_2 : LevelN true s11_T 4 s11_d_4_2 := levelStep_fast (nl := 23) (nx := s11_x_3) (decHints s11_P 9 [56832730444256]) s11_cfg s11_l_3 s11_n_3 rfl (by decide +kernel)
def s11_d_4_3 : List (List Nat) := [[w92,w4,w2,w7,w27],[w93,w4,w2,w7,w27],[w94,w4,w2,w7,w27],[w95,w4,w2,w7,w27],[w40,w2,w7,w27,w79],[w40,w2,w7,w27,w66],[w40,w2,w14,w27,w68],[w4,w96,w2,w7,w27],[w4,w97,w2,w7,w27],[w4,w98,w2,w7,w27],[w4,w99,w2,w7,w27],[w4,w100,w2,w7,w27],[w4,w2,w7,w101,w27],[w4,w2,w7,w102,w27],[w4,w2,w7,w103,w27],[w4,w2,w7,w104,w27],[w4,w2,w7,w105,w27],[w4,w2,w7,w27,w106],[w4,w2,w7,w27,w107],[w4,w2,w7,w27,w108]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_4_3 : LevelN true s11_T 4 s11_d_4_3 := levelStep_fast (nl := 23) (nx := s11_x_3) (decHints s11_P 5 [17193771]) s11_cfg s11_l_3 s11_n_3 rfl (by decide +kernel)
def s11_d_4_4 : List (List Nat) := [[w4,w2,w7,w27,w109],[w4,w2,w7,w110,w62],[w4,w2,w14,w27,w111],[w4,w2,w14,w27,w112],[w4,w2,w14,w27,w74],[w4,w2,w14,w27,w113],[w4,w2,w14,w27,w76],[w4,w114,w14,w27,w68],[w4,w7,w29,w27,w61],[w4,w7,w29,w27,w79],[w4,w7,w29,w27,w115],[w4,w7,w29,w27,w66],[w4,w7,w116,w27,w68],[w4,w29,w14,w27,w68],[w4,w29,w27,w117,w68],[w30,w2,w7,w27,w61],[w30,w2,w7,w27,w118],[w30,w2,w7,w27,w79],[w30,w2,w7,w27,w66],[w30,w2,w14,w27,w68]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_4_4 : LevelN true s11_T 4 s11_d_4_4 := levelStep_fast (nl := 23) (nx := s11_x_3) (decHints s11_P 6 [33170338243]) s11_cfg s11_l_3 s11_n_3 rfl (by decide +kernel)
def s11_d_4_5 : List (List Nat) := [[w37,w2,w32,w7,w27],[w37,w2,w7,w27,w62]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_4_5 : LevelN true s11_T 4 s11_d_4_5 := levelStep_fast (nl := 23) (nx := s11_x_3) (decHints s11_P 2 [3003]) s11_cfg s11_l_3 s11_n_3 rfl (by decide +kernel)
def s11_d_4 : List (List Nat) := ((s11_d_4_0 ++ (s11_d_4_1 ++ s11_d_4_2)) ++ (s11_d_4_3 ++ (s11_d_4_4 ++ s11_d_4_5)))
theorem s11_l_4 : LevelN true s11_T 4 s11_d_4 := (LevelN_append (LevelN_append s11_l_4_0 (LevelN_append s11_l_4_1 s11_l_4_2)) (LevelN_append s11_l_4_3 (LevelN_append s11_l_4_4 s11_l_4_5)))
def s11_x_4 := toC16 s11_d_4
set_option maxHeartbeats 0 in
theorem s11_n_4 : 102 = s11_d_4.length := by decide +kernel
def s11_d_5_0 : List (List Nat) := [[w56,w4,w2,w7,w27,w62],[w31,w60,w4,w2,w7,w27],[w31,w119,w4,w2,w27,w68],[w31,w80,w4,w2,w7,w27],[w31,w65,w4,w2,w7,w27],[w31,w4,w2,w7,w27,w61],[w31,w4,w2,w7,w27,w79],[w31,w4,w2,w7,w27,w66],[w31,w4,w2,w26,w27,w68],[w31,w4,w2,w14,w27,w68],[w120,w4,w2,w7,w27,w68],[w60,w1,w4,w2,w7,w27],[w60,w28,w4,w2,w7,w27],[w60,w4,w2,w32,w7,w27],[w60,w4,w2,w7,w27,w62],[w119,w22,w4,w2,w27,w68],[w119,w4,w2,w7,w27,w61],[w119,w4,w2,w7,w27,w79],[w119,w4,w2,w7,w27,w66],[w121,w28,w4,w2,w7,w27]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_5_0 : LevelN true s11_T 5 s11_d_5_0 := levelStep_fast (nl := 102) (nx := s11_x_4) (decHints s11_P 65 [12952276318710592559,15028793275820603330,17379122208491712320,1946083844786614736,3463892838705476340,12956925921417294028,5904673952835500217,1142404725219091]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
def s11_d_5_1 : List (List Nat) := [[w121,w4,w2,w7,w27,w62],[w122,w4,w2,w7,w27,w68],[w22,w28,w4,w2,w27,w68],[w22,w4,w2,w26,w27,w68],[w22,w4,w2,w27,w62,w68],[w22,w4,w2,w27,w117,w68],[w8,w4,w2,w7,w27,w68],[w123,w4,w2,w7,w27,w68],[w78,w4,w2,w7,w27,w68],[w80,w1,w4,w2,w7,w27],[w80,w28,w4,w2,w7,w27],[w80,w4,w2,w32,w7,w27],[w80,w4,w2,w7,w27,w62],[w1,w4,w2,w7,w27,w79],[w1,w4,w2,w7,w27,w66],[w1,w4,w2,w14,w27,w68],[w1,w4,w2,w27,w117,w68],[w28,w4,w71,w2,w7,w27],[w28,w4,w2,w7,w27,w74],[w28,w4,w2,w7,w27,w79]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_5_1 : LevelN true s11_T 5 s11_d_5_1 := levelStep_fast (nl := 102) (nx := s11_x_4) (decHints s11_P 53 [10132129104585164079,3464850133476494547,17514229638328489217,7130794731601195200,509912760014020368,229646104]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
def s11_d_5_2 : List (List Nat) := [[w28,w4,w2,w7,w27,w124],[w28,w4,w2,w7,w27,w66],[w28,w4,w2,w14,w27,w68],[w28,w2,w25,w7,w27,w68],[w28,w2,w7,w26,w27,w68],[w28,w2,w7,w27,w62,w68],[w28,w2,w7,w27,w68,w61],[w28,w2,w7,w27,w61],[w89,w4,w2,w7,w27,w68],[w65,w4,w2,w32,w7,w27],[w4,w30,w2,w7,w27,w68],[w4,w125,w2,w7,w27,w68],[w4,w126,w2,w7,w27,w68],[w4,w2,w127,w7,w27,w68],[w4,w2,w128,w7,w27,w68],[w4,w2,w129,w7,w27,w68],[w4,w2,w114,w7,w27,w68],[w4,w2,w32,w7,w27,w61],[w4,w2,w32,w7,w27,w79],[w4,w2,w32,w7,w27,w66]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_5_2 : LevelN true s11_T 5 s11_d_5_2 := levelStep_fast (nl := 102) (nx := s11_x_4) (decHints s11_P 80 [3412355786404991473,37694753525324858,71416362937319492,18356694830670739179,1441447662100398209,17299768818986721296,2048131896434426289,945451013594399]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
def s11_d_5_3 : List (List Nat) := [[w4,w2,w32,w14,w27,w68],[w4,w2,w32,w27,w117,w68],[w4,w2,w7,w130,w27,w68],[w4,w2,w7,w131,w27,w68],[w4,w2,w7,w26,w27,w79],[w4,w2,w7,w26,w27,w66],[w4,w2,w7,w29,w27,w68],[w4,w2,w7,w27,w132,w68],[w4,w2,w7,w27,w62,w79],[w4,w2,w7,w27,w62,w124],[w4,w2,w7,w27,w62,w66],[w4,w2,w7,w27,w62,w76],[w4,w2,w7,w27,w133,w68],[w4,w2,w7,w27,w117,w61],[w4,w2,w7,w27,w117,w79],[w4,w2,w7,w27,w117,w66],[w4,w2,w14,w27,w62,w68],[w4,w7,w29,w27,w68],[w30,w2,w7,w27,w68]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_5_3 : LevelN true s11_T 5 s11_d_5_3 := levelStep_fast (nl := 102) (nx := s11_x_4) (decHints s11_P 77 [6786780542088181069,5562368796214362420,8870420077328781810,14123572955062993181,17564865461928809246,15199898271155616961,3672421557390417724,3010665283064562]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
def s11_d_5 : List (List Nat) := ((s11_d_5_0 ++ s11_d_5_1) ++ (s11_d_5_2 ++ s11_d_5_3))
theorem s11_l_5 : LevelN true s11_T 5 s11_d_5 := (LevelN_append (LevelN_append s11_l_5_0 s11_l_5_1) (LevelN_append s11_l_5_2 s11_l_5_3))
def s11_x_5 := toC16 s11_d_5
set_option maxHeartbeats 0 in
theorem s11_n_5 : 79 = s11_d_5.length := by decide +kernel
def s11_d_6 : List (List Nat) := [[w31,w4,w2,w7,w27,w68],[w119,w4,w2,w7,w27,w68],[w1,w4,w2,w7,w27,w68],[w28,w4,w2,w7,w27,w68],[w4,w2,w32,w7,w27,w68],[w4,w2,w7,w26,w27,w68],[w4,w2,w7,w27,w62,w68],[w4,w2,w7,w27,w117,w68]]
set_option maxHeartbeats 0 in
theorem s11_l_6 : LevelN true s11_T 6 s11_d_6 := levelStep_fast (nl := 79) (nx := s11_x_5) (decHints s11_P 275 [2814560935281158948,2931845616873180709,3030403247727381275,3836720827815343026,14065797180561752611,6062790900205106370,16222108802659668732,10217874608584130592,6200705148106367691,71228677165425458,17586290769164780303,70328915906741328,9291572609613369275,1091319793483576795,2369210273307106602,1028150089528562176,9030656043688673858,12948116353541487887,16446599382698111033,6133717734531560560,6566797064067424140,652481119421407044,15219386492019591984,3328772703960978262,53743734693666]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
def s11_x_6 := toC16 s11_d_6
theorem s11_n_6 : 8 = s11_d_6.length := rfl
def s11_d_7 : List (List Nat) := [[w4,w2,w7,w27,w68]]
set_option maxHeartbeats 0 in
theorem s11_l_7 : LevelN true s11_T 7 s11_d_7 := levelStep_fast (nl := 8) (nx := s11_x_6) (decHints s11_P 29 [34694765750206949,30280209817472513,234958337]) s11_cfg s11_l_6 s11_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 8 := lowSearch s11_B s11_l_7 (by decide +kernel)

def s12_T : Nat := 11863788345444574372
def s12_R : List Nat := [0,1,2]
def s12_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (14757395258967641292,3,[0,2],true) := mkSlice (w := 2) s12_B s3_B s3_L (by decide +kernel)
def s12_Z : List SliceD := [(14757395258967641292,3,[0,2],true)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[],[2,5,7],[0,1,3,4,6])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 1 1 31 3 5 1057 32767 s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0]]
def s12_d_3 : List (List Nat) := [[w4,w2,w7]]
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 2 [480]) s12_cfg (LevelN_nil true s12_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 4 := lowSearch s12_B s12_l_3 (by decide +kernel)

def s13_T : Nat := 7957419012188434030
def s13_R : List Nat := [0,1,2]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (17361641481138401520,3,[0,1],false) := mkSlice (w := 4) s13_B s3_B s3_L (by decide +kernel)
def s13_Z : List SliceD := [(17361641481138401520,3,[0,1],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[],[1,2,3,5,6],[0,4,7])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 1 1 7 5 3 4681 32767 s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0]]
def s13_d_3 : List (List Nat) := [[w4,w2,w7]]
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 2 [480]) s13_cfg (LevelN_nil true s13_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 4 := lowSearch s13_B s13_l_3 (by decide +kernel)

def s14_T : Nat := 8970181431921507452
def s14_R : List Nat := [0,1,2]
def s14_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (12297829382473034410,3,[1,2],false) := mkSlice (w := 1) s14_B s3_B s3_L (by decide +kernel)
def s14_Z : List SliceD := [(12297829382473034410,3,[1,2],false)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[],[2,3,4,5,6],[0,1,7])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 1 1 7 5 3 4681 32767 s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0]]
def s14_d_3 : List (List Nat) := [[w4,w2,w7]]
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 2 [480]) s14_cfg (LevelN_nil true s14_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 4 := lowSearch s14_B s14_l_3 (by decide +kernel)

def s15_T : Nat := 8536140394893047414
def s15_R : List Nat := [0,1,2]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (1085102592571150095,3,[0,1],false) := mkSlice (w := 0) s15_B s3_B s3_L (by decide +kernel)
def s15_Z : List SliceD := [(1085102592571150095,3,[0,1],false)]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  intro s hs
  unfold s15_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_0
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[],[1,2,4,5,6],[0,3,7])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 1 1 7 5 3 4681 32767 s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[0]]
def s15_d_3 : List (List Nat) := [[w4,w2,w7]]
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 2 [480]) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 4 := lowSearch s15_B s15_l_3 (by decide +kernel)

def s16_T : Nat := 16348879061405328098
def s16_R : List Nat := [0,1,2]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
def s16_Z : List SliceD := []
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := fun _ h => by cases h
def s16_C : List (Nat × List (Nat × Nat × Nat)) := []
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[],[1,5,6,7],[0,2,3,4])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide)) (by decide +kernel)
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 0 0 15 4 4 4369 65535 s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := []
def s16_d_2 : List (List Nat) := [[w4,w2,w7]]
set_option maxHeartbeats 0 in
theorem s16_l_2 : LevelN true s16_T 2 s16_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 0 []) s16_cfg (LevelN_nil true s16_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 3 := lowSearch s16_B s16_l_2 (by decide +kernel)

def s17_T : Nat := 8560910570806474446
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (12297829382473034410,4,[1,2,3],true) := mkSlice (w := 1) s17_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_1 : SliceProp true s17_R s17_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s17_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_2 : SliceProp true s17_R s17_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s17_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_3 : SliceProp true s17_R s17_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s17_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_4 : SliceProp true s17_R s17_T (3689348814741910323,3,[0,2,3],false) := mkSlice (w := 0) s17_B s16_B s16_L (by decide +kernel)
def s17_Z : List SliceD := [(12297829382473034410,4,[1,2,3],true),(1085102592571150095,4,[0,1,3],false),(17361641481138401520,4,[0,1,3],false),(18374966859414961920,4,[0,1,2],false),(3689348814741910323,3,[0,2,3],false)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  unfold s17_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_4
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[1,2,3,6,7,9,10,12,13,14],[0,4,5,8,11,15])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 5 5 63 10 6 18300341342965825 1152921504606846975 s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[1,2,0,4,3,5,9,10,11,6,7,8,12,13,14,16],[20,21,28,15,17,18,19,22,23,24,25,26,27,29,30,31],[32,33,34]]
def s17_d_2 : List (List Nat) := [[w134,w2,w135]]
set_option maxHeartbeats 0 in
theorem s17_l_2 : LevelN true s17_T 2 s17_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 0 []) s17_cfg (LevelN_nil true s17_T 1) rfl rfl (by decide +kernel)
def s17_x_2 := toC16 s17_d_2
theorem s17_n_2 : 1 = s17_d_2.length := rfl
def s17_d_3 : List (List Nat) := [[w0,w134,w2,w32],[w22,w4,w136,w27],[w137,w4,w2,w27],[w23,w138,w7,w27],[w4,w139,w2,w27],[w4,w140,w7,w29],[w4,w2,w141,w27],[w4,w2,w142,w27],[w4,w114,w14,w27]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_3 : LevelN true s17_T 3 s17_d_3 := levelStep_fast (nl := 1) (nx := s17_x_2) (decHints s17_P 1 [5]) s17_cfg s17_l_2 s17_n_2 rfl (by decide +kernel)
def s17_x_3 := toC16 s17_d_3
theorem s17_n_3 : 9 = s17_d_3.length := rfl
def s17_d_4_0 : List (List Nat) := [[w143,w22,w4,w2,w27],[w143,w4,w2,w14,w27],[w0,w23,w2,w7,w27],[w0,w134,w2,w7,w27],[w144,w4,w2,w7,w27],[w5,w22,w4,w2,w27],[w5,w134,w2,w7,w27],[w5,w4,w2,w14,w27],[w145,w4,w2,w7,w27],[w22,w146,w4,w2,w27],[w22,w28,w4,w2,w27],[w22,w134,w4,w2,w27],[w22,w4,w2,w25,w27],[w22,w4,w2,w27,w62],[w22,w4,w2,w27,w147],[w146,w134,w4,w2,w7],[w146,w4,w2,w14,w27],[w148,w134,w4,w2,w27],[w28,w4,w2,w14,w27],[w149,w4,w2,w7,w27]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_4_0 : LevelN true s17_T 4 s17_d_4_0 := levelStep_fast (nl := 9) (nx := s17_x_3) (decHints s17_P 18 [2883155058747289657,12977]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_d_4_1 : List (List Nat) := [[w150,w4,w2,w7,w27],[w134,w4,w2,w32,w7],[w134,w4,w2,w151,w27],[w134,w4,w2,w14,w27],[w4,w140,w2,w32,w7],[w4,w2,w152,w7,w27],[w4,w2,w153,w7,w27],[w4,w2,w25,w14,w27],[w4,w2,w14,w27,w62],[w4,w2,w14,w27,w147]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_4_1 : LevelN true s17_T 4 s17_d_4_1 := levelStep_fast (nl := 9) (nx := s17_x_3) (decHints s17_P 12 [863872929632338]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_d_4 : List (List Nat) := (s17_d_4_0 ++ s17_d_4_1)
theorem s17_l_4 : LevelN true s17_T 4 s17_d_4 := (LevelN_append s17_l_4_0 s17_l_4_1)
def s17_x_4 := toC16 s17_d_4
set_option maxHeartbeats 0 in
theorem s17_n_4 : 30 = s17_d_4.length := by decide +kernel
def s17_d_5 : List (List Nat) := [[w5,w4,w2,w7,w27],[w22,w4,w2,w27],[w146,w4,w2,w7,w27],[w23,w4,w2,w7,w27],[w134,w4,w2,w7,w27],[w4,w140,w2,w7,w27],[w4,w2,w14,w27]]
set_option maxHeartbeats 0 in
theorem s17_l_5 : LevelN true s17_T 5 s17_d_5 := levelStep_fast (nl := 30) (nx := s17_x_4) (decHints s17_P 144 [16299587281328541219,11182965734302134912,7184291682826537783,12996054821554682658,1014155312571364278,3720574875044425731,914478234788479780,5438980703614668320,1370292939669947828,4810704508762981134,15823053907614086595,68267221463264]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_x_5 := toC16 s17_d_5
theorem s17_n_5 : 7 = s17_d_5.length := rfl
def s17_d_6 : List (List Nat) := [[w4,w2,w7,w27]]
set_option maxHeartbeats 0 in
theorem s17_l_6 : LevelN true s17_T 6 s17_d_6 := levelStep_fast (nl := 7) (nx := s17_x_5) (decHints s17_P 26 [9296065569822495243,1103978854657]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 7 := lowSearch s17_B s17_l_6 (by decide +kernel)

def s18_T : Nat := 8633249639837955790
def s18_R : List Nat := [0,1,2,3,4]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,3,11),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (281470681808895,7,[0,1,2,3],false) := mkSlice (w := 0) s18_B s17_B s17_L (by decide +kernel)
def s18_Z : List SliceD := [(281470681808895,7,[0,1,2,3],false)]
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := by
  intro s hs
  unfold s18_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_0
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[],[1,2,3,6,7,9,10,12,13,14,16,17,18,19,22,23,24,25,26,28,29,30],[0,4,5,8,11,15,20,21,27,31])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 1 1 1023 22 10 (ofL [1127000493261825,1127000493261825,1127000493261825,1074791425]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1099511627775]) s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[0]]
def s18_d_7 : List (List Nat) := [[w4,w2,w7,w27,w68]]
set_option maxHeartbeats 0 in
theorem s18_l_7 : LevelN true s18_T 7 s18_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 2 [126944]) s18_cfg (LevelN_nil true s18_T 6) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 8 := lowSearch s18_B s18_l_7 (by decide +kernel)

def s19_T : Nat := 8602650351488909546
def s19_R : List Nat := [0,1,2,3,4]
def s19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,1,9),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (17361641481138401520,7,[0,1,3,4],false) := mkSlice (w := 4) s19_B s17_B s17_L (by decide +kernel)
def s19_Z : List SliceD := [(17361641481138401520,7,[0,1,3,4],false)]
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  intro s hs
  unfold s19_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_0
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[],[1,3,5,6,7,14,15,17,21,22,24,25,26,28,29,30],[0,2,4,8,9,10,11,12,13,16,18,19,20,23,27,31])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 1 1 65535 16 16 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[0]]
def s19_d_7 : List (List Nat) := [[w4,w2,w7,w27,w68]]
set_option maxHeartbeats 0 in
theorem s19_l_7 : LevelN true s19_T 7 s19_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 2 [102368]) s19_cfg (LevelN_nil true s19_T 6) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 8 := lowSearch s19_B s19_l_7 (by decide +kernel)

def s20_T : Nat := 3182967604875373612
def s20_R : List Nat := [0,1,2]
def s20_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (12297829382473034410,3,[1,2],false) := mkSlice (w := 1) s20_B s3_B s3_L (by decide +kernel)
def s20_Z : List SliceD := [(12297829382473034410,3,[1,2],false)]
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := by
  intro s hs
  unfold s20_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_0
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[],[2,3,5],[0,1,4,6,7])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 1 1 31 3 5 1057 32767 s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[0]]
def s20_d_3 : List (List Nat) := [[w4,w2,w7]]
set_option maxHeartbeats 0 in
theorem s20_l_3 : LevelN true s20_T 3 s20_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 2 [480]) s20_cfg (LevelN_nil true s20_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 4 := lowSearch s20_B s20_l_3 (by decide +kernel)

def s21_T : Nat := 175643065567937136
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s21_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_1 : SliceProp true s21_R s21_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s21_B s20_B s20_L (by decide +kernel)
def s21_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false),(3689348814741910323,4,[0,2,3],false)]
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := by
  intro s hs
  unfold s21_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_1
  exact absurd hs (by simp)
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[4,5,6,9],[0,1,2,3,7,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 2 2 4095 4 12 68736258049 281474976710655 s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[0,1,2,3,4,5,6]]
def s21_d_3 : List (List Nat) := [[w31,w119,w4,w2],[w154,w2,w7,w27],[w78,w4,w7,w27],[w155,w2,w7,w27],[w4,w7,w29,w27]]
set_option maxHeartbeats 0 in
theorem s21_l_3 : LevelN true s21_T 3 s21_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 0 []) s21_cfg (LevelN_nil true s21_T 2) rfl rfl (by decide +kernel)
def s21_x_3 := toC16 s21_d_3
theorem s21_n_3 : 5 = s21_d_3.length := rfl
def s21_d_4 : List (List Nat) := [[w31,w4,w2,w7,w27],[w119,w4,w2,w7,w27],[w4,w2,w32,w7,w27],[w4,w2,w7,w27,w117]]
set_option maxHeartbeats 0 in
theorem s21_l_4 : LevelN true s21_T 4 s21_d_4 := levelStep_fast (nl := 5) (nx := s21_x_3) (decHints s21_P 10 [279258214434]) s21_cfg s21_l_3 s21_n_3 rfl (by decide +kernel)
def s21_x_4 := toC16 s21_d_4
theorem s21_n_4 : 4 = s21_d_4.length := rfl
def s21_d_5 : List (List Nat) := [[w4,w2,w7,w27]]
set_option maxHeartbeats 0 in
theorem s21_l_5 : LevelN true s21_T 5 s21_d_5 := levelStep_fast (nl := 4) (nx := s21_x_4) (decHints s21_P 8 [216163818464]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 6 := lowSearch s21_B s21_l_5 (by decide +kernel)

def s22_T : Nat := 12281503584711912048
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s22_B s12_B s12_L (by decide +kernel)
def s22_Z : List SliceD := [(14757395258967641292,4,[0,2,3],false)]
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := by
  intro s hs
  unfold s22_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_0
  exact absurd hs (by simp)
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[],[4,5,6,9,11,13,15],[0,1,2,3,7,8,10,12,14])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 1 1 511 7 9 18049651735527937 9223372036854775807 s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[0]]
def s22_d_4 : List (List Nat) := [[w4,w2,w7,w27]]
set_option maxHeartbeats 0 in
theorem s22_l_4 : LevelN true s22_T 4 s22_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 2 [1504]) s22_cfg (LevelN_nil true s22_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 5 := lowSearch s22_B s22_l_4 (by decide +kernel)

def s23_T : Nat := 10155772124505083120
def s23_R : List Nat := [0,1,2,3]
def s23_E : List (Nat × Nat × Nat) := [(0,14,15),(1,8,10),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s23_B s20_B s20_L (by decide +kernel)
def s23_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := by
  intro s hs
  unfold s23_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_0
  exact absurd hs (by simp)
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[],[4,5,6,7,10,11,15],[0,1,2,3,8,9,12,13,14])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 1 1 511 7 9 18049651735527937 9223372036854775807 s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[0]]
def s23_d_4 : List (List Nat) := [[w4,w2,w7,w27]]
set_option maxHeartbeats 0 in
theorem s23_l_4 : LevelN true s23_T 4 s23_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 2 [1504]) s23_cfg (LevelN_nil true s23_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 5 := lowSearch s23_B s23_l_4 (by decide +kernel)

def s24_T : Nat := 9813493330065000496
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,10,11),(1,4,6),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s24_B s12_B s12_L (by decide +kernel)
def s24_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := by
  intro s hs
  unfold s24_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_0
  exact absurd hs (by simp)
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[],[4,5,11,15],[0,1,2,3,6,7,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 1 1 4095 4 12 68736258049 281474976710655 s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[0]]
def s24_d_4 : List (List Nat) := [[w4,w2,w7,w27]]
set_option maxHeartbeats 0 in
theorem s24_l_4 : LevelN true s24_T 4 s24_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 2 [1504]) s24_cfg (LevelN_nil true s24_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 5 := lowSearch s24_B s24_l_4 (by decide +kernel)

def s25_T : Nat := 6365935209750747224
def s25_R : List Nat := [0,1,2]
def s25_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (14757395258967641292,3,[0,2],false) := mkSlice (w := 2) s25_B s3_B s3_L (by decide +kernel)
def s25_Z : List SliceD := [(14757395258967641292,3,[0,2],false)]
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := by
  intro s hs
  unfold s25_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_0
  exact absurd hs (by simp)
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[],[3,4,6],[0,1,2,5,7])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 1 1 31 3 5 1057 32767 s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := [[0]]
def s25_d_3 : List (List Nat) := [[w4,w2,w7]]
set_option maxHeartbeats 0 in
theorem s25_l_3 : LevelN true s25_T 3 s25_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 2 [480]) s25_cfg (LevelN_nil true s25_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 4 := lowSearch s25_B s25_l_3 (by decide +kernel)

def s26_T : Nat := 8629028554568398784
def s26_R : List Nat := [0,1,2,3]
def s26_E : List (Nat × Nat × Nat) := [(0,10,11),(1,4,6),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s26_B s25_B s25_L (by decide +kernel)
def s26_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s26_Z_ok : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := by
  intro s hs
  unfold s26_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_0
  exact absurd hs (by simp)
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[],[6,7,8,9,10,12,13,14],[0,1,2,3,4,5,11,15])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 1 1 255 8 8 72340172838076673 18446744073709551615 s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[0]]
def s26_d_4 : List (List Nat) := [[w4,w2,w7,w27]]
set_option maxHeartbeats 0 in
theorem s26_l_4 : LevelN true s26_T 4 s26_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 2 [1504]) s26_cfg (LevelN_nil true s26_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 5 := lowSearch s26_B s26_l_4 (by decide +kernel)

def s27_T : Nat := 9839308557421133568
def s27_R : List Nat := [0,1,2,3,4]
def s27_E : List (Nat × Nat × Nat) := [(0,22,23),(1,12,14),(2,10,14),(3,0,8),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s27_s_0 : SliceProp true s27_R s27_T (6148914691236517205,6,[1,2,3,4],false) := mkSlice (w := 0) s27_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_1 : SliceProp true s27_R s27_T (14757395258967641292,6,[0,2,3,4],false) := mkSlice (w := 2) s27_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_2 : SliceProp true s27_R s27_T (12297829382473034410,5,[1,2,3,4],false) := mkSlice (w := 1) s27_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_3 : SliceProp true s27_R s27_T (1085102592571150095,5,[0,1,3,4],false) := mkSlice (w := 0) s27_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_4 : SliceProp true s27_R s27_T (17361641481138401520,5,[0,1,3,4],false) := mkSlice (w := 4) s27_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_5 : SliceProp true s27_R s27_T (18374966859414961920,5,[0,1,2,4],true) := mkSlice (w := 8) s27_B s26_B s26_L (by decide +kernel)
def s27_Z : List SliceD := [(6148914691236517205,6,[1,2,3,4],false),(14757395258967641292,6,[0,2,3,4],false),(12297829382473034410,5,[1,2,3,4],false),(1085102592571150095,5,[0,1,3,4],false),(17361641481138401520,5,[0,1,3,4],false),(18374966859414961920,5,[0,1,2,4],true)]
theorem s27_Z_ok : ∀ s ∈ s27_Z, SliceProp true s27_R s27_T s := by
  intro s hs
  unfold s27_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_5
  exact absurd hs (by simp)
def s27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[])]
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[]],[8,9,10,11,12,13,18,19,23,27,31],[0,1,2,3,4,5,6,7,14,15,16,17,20,21,22,24,25,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 6 6 2097151 11 21 (ofL [4398048608257,35184388866056,281475110928448,1073742336]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,2251799813685247]) s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := [[0,2,1,5,3,4,7,8,22,10,12,13,21,6,9,11],[45,15,24,25,26,34,35,44,14,16,17,18,19,20,23,27],[28,29,30,31,32,33,36,37,38,39,40,41,42,43,46,47],[48,49,50,51,52,53,54,55,56,57,58,68,69,70,71,79],[80,85,59,60,61,62,63,64,65,66,67,72,73,74,75,76],[77,78,81,82,83,84,86]]
def s27_d_3 : List (List Nat) := [[w21,w156,w27,w68],[w21,w157,w27,w68],[w158,w157,w27,w68],[w159,w2,w27,w68],[w157,w7,w27,w160],[w157,w7,w161,w68],[w157,w162,w27,w68],[w4,w163,w27,w164]]
set_option maxHeartbeats 0 in
theorem s27_l_3 : LevelN true s27_T 3 s27_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 0 []) s27_cfg (LevelN_nil true s27_T 2) rfl rfl (by decide +kernel)
def s27_x_3 := toC16 s27_d_3
theorem s27_n_3 : 8 = s27_d_3.length := rfl
def s27_d_4_0 : List (List Nat) := [[w165,w60,w166,w2,w7],[w165,w4,w71,w2,w7],[w165,w4,w13,w163,w27],[w165,w4,w140,w163,w7],[w165,w4,w2,w167,w68],[w168,w65,w2,w7,w27],[w169,w157,w7,w27,w68],[w170,w23,w7,w27,w68],[w171,w6,w2,w27,w68],[w171,w65,w2,w27,w68],[w171,w23,w2,w27,w68],[w171,w166,w2,w27,w68],[w21,w172,w2,w27,w68],[w21,w65,w157,w27,w68],[w21,w65,w166,w2,w27],[w21,w65,w13,w27,w68],[w21,w65,w2,w27,w68],[w21,w65,w173,w27,w68],[w21,w157,w2,w27,w68],[w21,w157,w7,w27,w68]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_4_0 : LevelN true s27_T 4 s27_d_4_0 := levelStep_fast (nl := 8) (nx := s27_x_3) (decHints s27_P 2 [230]) s27_cfg s27_l_3 s27_n_3 rfl (by decide +kernel)
def s27_d_4_1 : List (List Nat) := [[w21,w157,w27,w68],[w21,w166,w2,w27,w68],[w21,w174,w2,w27,w68],[w21,w175,w2,w27,w68],[w176,w65,w2,w7,w68],[w158,w65,w2,w27,w68],[w177,w65,w2,w27,w68],[w39,w65,w2,w27,w68],[w80,w65,w13,w27,w68],[w80,w157,w7,w27,w68],[w178,w65,w7,w27,w68],[w179,w65,w7,w27,w68],[w180,w65,w13,w2,w68],[w180,w65,w2,w7,w68],[w172,w13,w2,w27,w68],[w6,w2,w27,w167,w68],[w181,w2,w7,w27,w68],[w65,w166,w13,w2,w27],[w65,w13,w163,w27,w68],[w65,w13,w2,w27,w68]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_4_1 : LevelN true s27_T 4 s27_d_4_1 := levelStep_fast (nl := 8) (nx := s27_x_3) (decHints s27_P 4 [4957995]) s27_cfg s27_l_3 s27_n_3 rfl (by decide +kernel)
def s27_d_4_2 : List (List Nat) := [[w65,w13,w2,w182,w68],[w65,w183,w2,w27,w68],[w65,w184,w2,w27,w68],[w65,w185,w2,w7,w68],[w65,w186,w7,w27,w68],[w65,w187,w7,w27,w68],[w65,w2,w188,w27,w68],[w65,w2,w189,w27,w68],[w65,w2,w190,w27,w68],[w65,w2,w7,w27,w160],[w65,w2,w7,w161,w68],[w65,w2,w7,w182,w68],[w65,w2,w7,w191,w68],[w65,w2,w192,w27,w68],[w65,w2,w162,w27,w68],[w65,w2,w27,w167,w68],[w193,w2,w7,w27,w68],[w194,w2,w7,w27,w68],[w195,w2,w7,w27,w68],[w196,w2,w7,w27,w68]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_4_2 : LevelN true s27_T 4 s27_d_4_2 := levelStep_fast (nl := 8) (nx := s27_x_3) (decHints s27_P 3 [42169]) s27_cfg s27_l_3 s27_n_3 rfl (by decide +kernel)
def s27_d_4_3 : List (List Nat) := [[w197,w2,w7,w27,w68],[w23,w2,w27,w167,w68],[w157,w13,w2,w27,w68],[w157,w163,w7,w27,w68],[w157,w7,w14,w27,w68],[w157,w7,w27,w147,w68],[w198,w2,w7,w27,w68],[w199,w2,w7,w27,w68],[w200,w2,w7,w27,w68],[w201,w2,w7,w27,w68],[w166,w13,w2,w27,w68],[w166,w2,w27,w167,w68],[w174,w13,w2,w27,w68],[w4,w13,w163,w202,w27],[w4,w13,w203,w27,w68],[w4,w2,w27,w204,w68],[w4,w2,w27,w164,w68],[w205,w2,w7,w27,w68],[w206,w2,w7,w27,w68],[w207,w2,w7,w27,w68]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_4_3 : LevelN true s27_T 4 s27_d_4_3 := levelStep_fast (nl := 8) (nx := s27_x_3) (decHints s27_P 7 [47433095014]) s27_cfg s27_l_3 s27_n_3 rfl (by decide +kernel)
def s27_d_4_4 : List (List Nat) := [[w175,w13,w2,w27,w68]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_4_4 : LevelN true s27_T 4 s27_d_4_4 := levelStep_fast (nl := 8) (nx := s27_x_3) (decHints s27_P 0 []) s27_cfg s27_l_3 s27_n_3 rfl (by decide +kernel)
def s27_d_4 : List (List Nat) := ((s27_d_4_0 ++ s27_d_4_1) ++ (s27_d_4_2 ++ (s27_d_4_3 ++ s27_d_4_4)))
theorem s27_l_4 : LevelN true s27_T 4 s27_d_4 := (LevelN_append (LevelN_append s27_l_4_0 s27_l_4_1) (LevelN_append s27_l_4_2 (LevelN_append s27_l_4_3 s27_l_4_4)))
def s27_x_4 := toC16 s27_d_4
set_option maxHeartbeats 0 in
theorem s27_n_4 : 81 = s27_d_4.length := by decide +kernel
def s27_d_5_0 : List (List Nat) := [[w208,w4,w2,w7,w27,w68],[w209,w165,w4,w2,w7,w27],[w209,w65,w2,w7,w27,w68],[w209,w4,w2,w7,w202,w27],[w210,w65,w2,w7,w27,w68],[w165,w21,w4,w2,w27,w68],[w165,w119,w4,w2,w7,w68],[w165,w6,w2,w7,w27,w68],[w165,w28,w4,w2,w7,w68],[w165,w65,w2,w7,w27,w68],[w165,w23,w2,w7,w27,w68],[w165,w166,w2,w7,w27,w68],[w165,w174,w2,w7,w27,w68],[w165,w4,w13,w2,w27,w68],[w165,w4,w140,w2,w7,w68],[w165,w4,w163,w2,w7,w27],[w165,w4,w2,w7,w202,w68],[w165,w175,w2,w7,w27,w68],[w169,w65,w2,w7,w27,w68],[w170,w4,w2,w7,w27,w68]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_5_0 : LevelN true s27_T 5 s27_d_5_0 := levelStep_fast (nl := 81) (nx := s27_x_4) (decHints s27_P 34 [2109310575935812097,1348281631651198465,13203189961184115487,3041528067]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_d_5_1 : List (List Nat) := [[w31,w65,w2,w7,w27,w68],[w171,w4,w2,w202,w27,w68],[w60,w65,w2,w7,w27,w68],[w21,w65,w2,w7,w27,w68],[w21,w65,w2,w27,w68],[w21,w4,w2,w202,w27,w68],[w119,w65,w2,w7,w27,w68],[w121,w65,w2,w7,w27,w68],[w22,w65,w2,w7,w27,w68],[w146,w65,w2,w7,w27,w68],[w80,w65,w2,w7,w27,w68],[w6,w2,w7,w202,w27,w68],[w65,w13,w2,w7,w27,w68],[w65,w13,w2,w27,w68],[w65,w140,w2,w7,w27,w68],[w65,w163,w2,w7,w27,w68],[w65,w2,w32,w7,w27,w68],[w65,w2,w211,w7,w27,w68],[w65,w2,w7,w14,w27,w68],[w65,w2,w7,w202,w27,w68]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_5_1 : LevelN true s27_T 5 s27_d_5_1 := levelStep_fast (nl := 81) (nx := s27_x_4) (decHints s27_P 56 [12809293720494127285,12813010809655577015,15568680430355996917,14906264795164892628,9346129404851372478,15902508259073580093,7750967714648225743]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_d_5_2 : List (List Nat) := [[w65,w2,w7,w27,w147,w68],[w65,w2,w7,w27,w117,w68],[w65,w2,w7,w27,w68,w79],[w65,w2,w7,w27,w68,w124],[w65,w2,w7,w27,w68,w66],[w23,w2,w7,w202,w27,w68],[w157,w2,w7,w27,w68],[w166,w2,w7,w202,w27,w68],[w4,w13,w2,w202,w27,w68],[w4,w212,w2,w7,w27,w68],[w4,w163,w2,w7,w202,w27],[w4,w203,w2,w7,w27,w68],[w4,w2,w202,w27,w167,w68]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_5_2 : LevelN true s27_T 5 s27_d_5_2 := levelStep_fast (nl := 81) (nx := s27_x_4) (decHints s27_P 51 [1494307537705440015,14400857516257964831,17344115046137815291,8872355213136227312,5907510016944872331,292492444254609403,4804849]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_d_5 : List (List Nat) := (s27_d_5_0 ++ (s27_d_5_1 ++ s27_d_5_2))
theorem s27_l_5 : LevelN true s27_T 5 s27_d_5 := (LevelN_append s27_l_5_0 (LevelN_append s27_l_5_1 s27_l_5_2))
def s27_x_5 := toC16 s27_d_5
set_option maxHeartbeats 0 in
theorem s27_n_5 : 53 = s27_d_5.length := by decide +kernel
def s27_d_6 : List (List Nat) := [[w165,w4,w2,w7,w27,w68],[w65,w2,w7,w27,w68],[w4,w2,w7,w202,w27,w68]]
set_option maxHeartbeats 0 in
theorem s27_l_6 : LevelN true s27_T 6 s27_d_6 := levelStep_fast (nl := 53) (nx := s27_x_5) (decHints s27_P 97 [17087267215399326656,13669282398183376212,9959177530838730431,15856617804580917475,8880531853701598188,14534472639304240571,6659554306688471769,10141362734765231245,5043279773815059149,241293612108]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
def s27_x_6 := toC16 s27_d_6
theorem s27_n_6 : 3 = s27_d_6.length := rfl
def s27_d_7 : List (List Nat) := [[w4,w2,w7,w27,w68]]
set_option maxHeartbeats 0 in
theorem s27_l_7 : LevelN true s27_T 7 s27_d_7 := levelStep_fast (nl := 3) (nx := s27_x_6) (decHints s27_P 20 [4991479197837828832,850621765]) s27_cfg s27_l_6 s27_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 8 := lowSearch s27_B s27_l_7 (by decide +kernel)

def s28_T : Nat := 18271095480518703240
def s28_R : List Nat := [0,1,2,3,4]
def s28_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,4,12),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s28_s_0 : SliceProp true s28_R s28_T (18446462603027742720,6,[0,1,2,3],true) := mkSlice (w := 16) s28_B s21_B s21_L (by decide +kernel)
def s28_Z : List SliceD := [(18446462603027742720,6,[0,1,2,3],true)]
theorem s28_Z_ok : ∀ s ∈ s28_Z, SliceProp true s28_R s28_T s := by
  intro s hs
  unfold s28_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_0
  exact absurd hs (by simp)
def s28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[],[3,7,11,12,13,14,15,16,17,18,19,23,24,26,27,28,29,30,31],[0,1,2,4,5,6,8,9,10,20,21,22,25])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 1 1 8191 19 13 (ofL [4504149450301441,144132782409646112,563018681287680,18016597801205764]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_P : List (List Nat) := [[0]]
def s28_d_6 : List (List Nat) := [[w4,w2,w7,w27,w68]]
set_option maxHeartbeats 0 in
theorem s28_l_6 : LevelN true s28_T 6 s28_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s28_P 2 [110560]) s28_cfg (LevelN_nil true s28_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 7 := lowSearch s28_B s28_l_6 (by decide +kernel)

def s29_T : Nat := 8290970828218003978
def s29_R : List Nat := [0,1,2,3,4]
def s29_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,1,5),(3,3,11),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s29_s_0 : SliceProp true s29_R s29_T (14757395258967641292,6,[0,2,3,4],false) := mkSlice (w := 2) s29_B s1_B s1_L (by decide +kernel)
def s29_Z : List SliceD := [(14757395258967641292,6,[0,2,3,4],false)]
theorem s29_Z_ok : ∀ s ∈ s29_Z, SliceProp true s29_R s29_T s := by
  intro s hs
  unfold s29_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_0
  exact absurd hs (by simp)
def s29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[],[1,3,9,12,13,14,16,17,18,19,24,25,28,29,30],[0,2,4,5,6,7,8,10,11,15,20,21,22,23,26,27,31])
set_option maxHeartbeats 0 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_C16 := toC16 s29_t.cuts
def s29_K16 := toC16 (s29_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 1 1 131071 15 17 (ofL [2251816993685505,576465150383489280,1125908496842752,288232575191744640]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s29_C16 s29_K16 := mkDagCfg s29_B s29_tp (by decide +kernel)
def s29_P : List (List Nat) := [[0]]
def s29_d_6 : List (List Nat) := [[w4,w2,w7,w27,w68]]
set_option maxHeartbeats 0 in
theorem s29_l_6 : LevelN true s29_T 6 s29_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s29_P 2 [118752]) s29_cfg (LevelN_nil true s29_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 7 := lowSearch s29_B s29_l_6 (by decide +kernel)

def s30_T : Nat := 9182416802816098158
def s30_R : List Nat := [0,1,2,3]
def s30_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s30_s_0 : SliceProp true s30_R s30_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s30_B s15_B s15_L (by decide +kernel)
def s30_Z : List SliceD := [(17361641481138401520,4,[0,1,3],false)]
theorem s30_Z_ok : ∀ s ∈ s30_Z, SliceProp true s30_R s30_T s := by
  intro s hs
  unfold s30_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_0
  exact absurd hs (by simp)
def s30_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s30_t : Tabs := (s30_C.map (mkCut true s30_Z),[],[],[1,2,3,5,6,8,9,10,11,12,13,14],[0,4,7,15])
set_option maxHeartbeats 0 in
theorem s30_tp : TabsP true s30_R s30_T s30_t := mkTabsP (cutsGood s30_Z_ok (by decide +kernel)) (by decide +kernel)
def s30_C16 := toC16 s30_t.cuts
def s30_K16 := toC16 (s30_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s30_cfg : DagCfg true s30_R s30_T s30_E s30_t 1 1 15 12 4 18764998447377 281474976710655 s30_C16 s30_K16 := mkDagCfg s30_B s30_tp (by decide +kernel)
def s30_P : List (List Nat) := [[0]]
def s30_d_4 : List (List Nat) := [[w4,w2,w7,w27]]
set_option maxHeartbeats 0 in
theorem s30_l_4 : LevelN true s30_T 4 s30_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s30_P 2 [1504]) s30_cfg (LevelN_nil true s30_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 5 := lowSearch s30_B s30_l_4 (by decide +kernel)

def s31_T : Nat := 8358508192530916074
def s31_R : List Nat := [0,1,2,3,4]
def s31_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,3,11),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s31_B : baseOK s31_T s31_R s31_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s31_s_0 : SliceProp true s31_R s31_T (17361641481138401520,5,[0,1,3,4],false) := mkSlice (w := 4) s31_B s30_B s30_L (by decide +kernel)
def s31_Z : List SliceD := [(17361641481138401520,5,[0,1,3,4],false)]
theorem s31_Z_ok : ∀ s ∈ s31_Z, SliceProp true s31_R s31_T s := by
  intro s hs
  unfold s31_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_0
  exact absurd hs (by simp)
def s31_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s31_t : Tabs := (s31_C.map (mkCut true s31_Z),[],[],[1,3,5,6,7,9,13,14,16,17,18,19,20,21,22,23,24,25,28,29,30],[0,2,4,8,10,11,12,15,26,27,31])
set_option maxHeartbeats 0 in
theorem s31_tp : TabsP true s31_R s31_T s31_t := mkTabsP (cutsGood s31_Z_ok (by decide +kernel)) (by decide +kernel)
def s31_C16 := toC16 s31_t.cuts
def s31_K16 := toC16 (s31_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s31_cfg : DagCfg true s31_R s31_T s31_E s31_t 1 1 2047 21 11 (ofL [36046397799139329,1126449931223104,72092795598278658,1100048760960]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,2251799813685247]) s31_C16 s31_K16 := mkDagCfg s31_B s31_tp (by decide +kernel)
def s31_P : List (List Nat) := [[0]]
def s31_d_5 : List (List Nat) := [[w4,w2,w7,w27,w68]]
set_option maxHeartbeats 0 in
theorem s31_l_5 : LevelN true s31_T 5 s31_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s31_P 2 [1504]) s31_cfg (LevelN_nil true s31_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_L : LowN true s31_R s31_T 6 := lowSearch s31_B s31_l_5 (by decide +kernel)

def s32_T : Nat := 8608199088459380598
def s32_R : List Nat := [0,1,2,3]
def s32_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s32_B : baseOK s32_T s32_R s32_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s32_s_0 : SliceProp true s32_R s32_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s32_B s15_B s15_L (by decide +kernel)
def s32_Z : List SliceD := [(1085102592571150095,4,[0,1,3],false)]
theorem s32_Z_ok : ∀ s ∈ s32_Z, SliceProp true s32_R s32_T s := by
  intro s hs
  unfold s32_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_0
  exact absurd hs (by simp)
def s32_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s32_t : Tabs := (s32_C.map (mkCut true s32_Z),[],[],[1,2,4,5,6,8,9,10,12,13,14],[0,3,7,11,15])
set_option maxHeartbeats 0 in
theorem s32_tp : TabsP true s32_R s32_T s32_t := mkTabsP (cutsGood s32_Z_ok (by decide +kernel)) (by decide +kernel)
def s32_C16 := toC16 s32_t.cuts
def s32_K16 := toC16 (s32_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s32_cfg : DagCfg true s32_R s32_T s32_E s32_t 1 1 31 11 5 1162219258676257 36028797018963967 s32_C16 s32_K16 := mkDagCfg s32_B s32_tp (by decide +kernel)
def s32_P : List (List Nat) := [[0]]
def s32_d_4 : List (List Nat) := [[w4,w2,w7,w27]]
set_option maxHeartbeats 0 in
theorem s32_l_4 : LevelN true s32_T 4 s32_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s32_P 2 [2784]) s32_cfg (LevelN_nil true s32_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_L : LowN true s32_R s32_T 5 := lowSearch s32_B s32_l_4 (by decide +kernel)

def s33_T : Nat := 8607354577629706082
def s33_R : List Nat := [0,1,2,3,4]
def s33_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,2,6),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s33_B : baseOK s33_T s33_R s33_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s33_s_0 : SliceProp true s33_R s33_T (17361641481138401520,5,[0,1,3,4],false) := mkSlice (w := 4) s33_B s32_B s32_L (by decide +kernel)
def s33_Z : List SliceD := [(17361641481138401520,5,[0,1,3,4],false)]
theorem s33_Z_ok : ∀ s ∈ s33_Z, SliceProp true s33_R s33_T s := by
  intro s hs
  unfold s33_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_0
  exact absurd hs (by simp)
def s33_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s33_t : Tabs := (s33_C.map (mkCut true s33_Z),[],[],[1,5,6,8,9,10,12,13,14,16,17,20,21,22,24,25,26,28,29,30],[0,2,3,4,7,11,15,18,19,23,27,31])
set_option maxHeartbeats 0 in
theorem s33_tp : TabsP true s33_R s33_T s33_t := mkTabsP (cutsGood s33_Z_ok (by decide +kernel)) (by decide +kernel)
def s33_C16 := toC16 s33_t.cuts
def s33_K16 := toC16 (s33_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s33_cfg : DagCfg true s33_R s33_T s33_E s33_t 1 1 4095 20 12 (ofL [281543712968705,281543712968705,281543712968705,281543712968705]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) s33_C16 s33_K16 := mkDagCfg s33_B s33_tp (by decide +kernel)
def s33_P : List (List Nat) := [[0]]
def s33_d_5 : List (List Nat) := [[w4,w2,w7,w27,w68]]
set_option maxHeartbeats 0 in
theorem s33_l_5 : LevelN true s33_T 5 s33_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s33_P 2 [3040]) s33_cfg (LevelN_nil true s33_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_L : LowN true s33_R s33_T 6 := lowSearch s33_B s33_l_5 (by decide +kernel)

def s34_T : Nat := 15625477333024561368
def s34_R : List Nat := [0,1,2]
def s34_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s34_B : baseOK s34_T s34_R s34_E = true := by decide +kernel
def s34_Z : List SliceD := []
theorem s34_Z_ok : ∀ s ∈ s34_Z, SliceProp true s34_R s34_T s := fun _ h => by cases h
def s34_C : List (Nat × List (Nat × Nat × Nat)) := []
def s34_t : Tabs := (s34_C.map (mkCut true s34_Z),[],[],[3,4,6,7],[0,1,2,5])
set_option maxHeartbeats 0 in
theorem s34_tp : TabsP true s34_R s34_T s34_t := mkTabsP (cutsGood s34_Z_ok (by decide)) (by decide +kernel)
def s34_C16 := toC16 s34_t.cuts
def s34_K16 := toC16 (s34_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s34_cfg : DagCfg true s34_R s34_T s34_E s34_t 0 0 15 4 4 4369 65535 s34_C16 s34_K16 := mkDagCfg s34_B s34_tp (by decide +kernel)
def s34_P : List (List Nat) := []
def s34_d_2 : List (List Nat) := [[w4,w2,w7]]
set_option maxHeartbeats 0 in
theorem s34_l_2 : LevelN true s34_T 2 s34_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s34_P 0 []) s34_cfg (LevelN_nil true s34_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_L : LowN true s34_R s34_T 3 := lowSearch s34_B s34_l_2 (by decide +kernel)

def s35_T : Nat := 17573876852032992226
def s35_R : List Nat := [0,1,2,3]
def s35_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s35_B : baseOK s35_T s35_R s35_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s35_s_0 : SliceProp true s35_R s35_T (6148914691236517205,3,[1,2,3],false) := mkSlice (w := 0) s35_B s34_B s34_L (by decide +kernel)
def s35_Z : List SliceD := [(6148914691236517205,3,[1,2,3],false)]
theorem s35_Z_ok : ∀ s ∈ s35_Z, SliceProp true s35_R s35_T s := by
  intro s hs
  unfold s35_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_0
  exact absurd hs (by simp)
def s35_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s35_t : Tabs := (s35_C.map (mkCut true s35_Z),[],[],[1,5,6,7,8,9,12,13,14,15],[0,2,3,4,10,11])
set_option maxHeartbeats 0 in
theorem s35_tp : TabsP true s35_R s35_T s35_t := mkTabsP (cutsGood s35_Z_ok (by decide +kernel)) (by decide +kernel)
def s35_C16 := toC16 s35_t.cuts
def s35_K16 := toC16 (s35_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s35_cfg : DagCfg true s35_R s35_T s35_E s35_t 1 1 63 10 6 18300341342965825 1152921504606846975 s35_C16 s35_K16 := mkDagCfg s35_B s35_tp (by decide +kernel)
def s35_P : List (List Nat) := [[0]]
def s35_d_3 : List (List Nat) := [[w4,w2,w7,w27]]
set_option maxHeartbeats 0 in
theorem s35_l_3 : LevelN true s35_T 3 s35_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s35_P 1 [0]) s35_cfg (LevelN_nil true s35_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_L : LowN true s35_R s35_T 4 := lowSearch s35_B s35_l_3 (by decide +kernel)

def stop_T : Nat := 8607435516287303914
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,1,9),(4,3,19),(5,0,32)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (14757395258967641292,8,[0,2,3,4,5],false) := mkSlice (w := 2) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (17361641481138401520,8,[0,1,3,4,5],false) := mkSlice (w := 4) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (4294967295,8,[0,1,2,3,4],false) := mkSlice (w := 0) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (18446744069414584320,8,[0,1,2,3,4],true) := mkSlice (w := 32) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (6148914691236517205,7,[1,2,3,4,5],false) := mkSlice (w := 0) stop_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (1085102592571150095,7,[0,1,3,4,5],false) := mkSlice (w := 0) stop_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (71777214294589695,6,[0,1,2,4,5],false) := mkSlice (w := 0) stop_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (18446462603027742720,6,[0,1,2,3,5],false) := mkSlice (w := 16) stop_B s33_B s33_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (2863311530,5,[1,2,3,4],true) := mkSlice (w := 1) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (4278255360,5,[0,1,2,4],false) := mkSlice (w := 8) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (217020518514230019,4,[0,3,4,5],false) := mkSlice (w := 0) stop_B s35_B s35_L (by decide +kernel)
def stop_Z : List SliceD := [(14757395258967641292,8,[0,2,3,4,5],false),(17361641481138401520,8,[0,1,3,4,5],false),(4294967295,8,[0,1,2,3,4],false),(18446744069414584320,8,[0,1,2,3,4],true),(6148914691236517205,7,[1,2,3,4,5],false),(1085102592571150095,7,[0,1,3,4,5],false),(71777214294589695,6,[0,1,2,4,5],false),(18446462603027742720,6,[0,1,2,3,5],false),(2863311530,5,[1,2,3,4],true),(4278255360,5,[0,1,2,4],false),(217020518514230019,4,[0,3,4,5],false)]
theorem stop_Z_ok : ∀ s ∈ stop_Z, SliceProp true stop_R stop_T s := by
  intro s hs
  unfold stop_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_10
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[1,3,5,6,7,14,15,17,21,22,24,25,26,28,29,30,32,33,34,35,36,37,38,39,46,47,48,49,52,53,54,56,57,58,60,61,62],[0,2,4,8,9,10,11,12,13,16,18,19,20,23,27,31,40,41,42,43,44,45,50,51,55,59,63])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 11 11 134217727 37 27 (ofL [18014398643699713,281474978807808,4398046543872,68719477248,144115189149597704,2251799830462464,35184372350976,549755817984,8589934656,18014398643699713,281474978807808,4398046543872,68719477248,144115189149597704,2251799830462464,35184372350976,4096]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,549755813887]) stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[8,6,9,0,4,1,7,5,3,10,2,68,78,29,52,343],[768,153,11,15,60,12,14,46,142,352,688,765,943,13,24,25],[26,27,35,40,47,55,56,66,111,123,350,17,18,20,22,28],[31,37,41,43,49,54,57,59,100,109,115,117,138,160,175,237],[241,271,287,340,365,510,752,16,19,23,32,33,34,36,39,53],[58,63,64,98,99,101,110,113,148,155,161,167,190,191,198,232],[242,269,273,281,284,285,291,292,293,294,295,306,320,327,338,345],[371,403,445,496,512,622,638,665,727,743,763,772,920,21,30,38],[42,45,50,51,61,62,67,69,73,74,77,82,89,90,102,106],[112,118,122,133,137,141,149,151,157,168,184,187,200,235,264,265],[266,276,278,282,355,356,361,398,404,405,406,418,440,449,504,561],[592,599,630,700,751,762,776,782,786,813,901,44,48,65,72,75],[76,79,80,81,83,84,95,97,104,105,107,108,114,121,124,127],[128,130,131,136,139,140,143,146,147,150,152,156,158,163,164,165],[169,170,171,173,188,193,196,197,201,221,234,243,250,267,274,335],[342,353,357,360,366,388,392,393,395,399,400,419,431,442,446,460],[462,463,485,500,501,511,513,514,528,530,536]]
def stop_d_3 : List (List Nat) := [[w213,w4,w163,w164],[w214,w4,w27,w164],[w4,w215,w164,w216],[w217,w163,w27,w164],[w218,w163,w27,w164]]
set_option maxHeartbeats 0 in
theorem stop_l_3 : LevelN true stop_T 3 stop_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 0 []) stop_cfg (LevelN_nil true stop_T 2) rfl rfl (by decide +kernel)
def stop_x_3 := toC16 stop_d_3
theorem stop_n_3 : 5 = stop_d_3.length := rfl
def stop_d_4_0 : List (List Nat) := [[w219,w4,w163,w164,w216],[w219,w4,w163,w182,w216],[w165,w214,w4,w13,w27],[w165,w4,w13,w163,w220],[w165,w4,w163,w164,w216],[w165,w218,w13,w163,w27],[w221,w222,w4,w13,w27],[w223,w4,w163,w27,w164],[w224,w225,w2,w27,w68],[w226,w4,w163,w27,w164],[w213,w21,w4,w2,w227],[w213,w4,w13,w163,w202],[w213,w4,w13,w2,w227],[w213,w4,w2,w164,w68],[w228,w4,w163,w27,w164],[w229,w4,w13,w163,w27],[w21,w230,w27,w68,w231],[w21,w4,w232,w27,w68],[w21,w233,w234,w27,w68],[w21,w218,w2,w27,w68]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4_0 : LevelN true stop_T 4 stop_d_4_0 := levelStep_fast (nl := 5) (nx := stop_x_3) (decHints stop_P 4 [2071706412]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_1 : List (List Nat) := [[w235,w4,w163,w164,w216],[w236,w237,w13,w27,w68],[w238,w4,w13,w27,w68],[w239,w4,w13,w27,w68],[w240,w4,w163,w27,w164],[w214,w65,w13,w27,w68],[w214,w4,w13,w202,w27],[w241,w4,w13,w27,w68],[w180,w4,w242,w163,w216],[w180,w4,w163,w164,w216],[w243,w4,w163,w27,w164],[w244,w4,w2,w182,w68],[w245,w4,w2,w182,w68],[w246,w225,w2,w27,w68],[w159,w2,w27,w68,w231],[w247,w4,w163,w27,w164],[w157,w7,w27,w160,w231],[w248,w249,w13,w27,w68],[w4,w13,w163,w27,w250],[w4,w232,w2,w182,w68]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4_1 : LevelN true stop_T 4 stop_d_4_1 := levelStep_fast (nl := 5) (nx := stop_x_3) (decHints stop_P 2 [43915]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_2 : List (List Nat) := [[w4,w251,w27,w160,w216],[w4,w163,w27,w164,w216],[w4,w163,w27,w164,w231],[w4,w163,w27,w164,w252],[w4,w163,w27,w164,w253],[w4,w163,w27,w164,w254],[w4,w163,w27,w164,w255],[w4,w163,w27,w164,w256],[w4,w163,w27,w257,w216],[w4,w163,w164,w182,w216],[w4,w163,w164,w258,w216],[w4,w2,w182,w68,w259],[w4,w2,w167,w68,w260],[w261,w13,w2,w27,w68],[w217,w13,w2,w27,w68],[w217,w2,w27,w164,w68],[w218,w13,w163,w202,w27],[w218,w13,w2,w27,w68],[w218,w2,w27,w167,w68]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4_2 : LevelN true stop_T 4 stop_d_4_2 := levelStep_fast (nl := 5) (nx := stop_x_3) (decHints stop_P 4 [2344319915]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4 : List (List Nat) := (stop_d_4_0 ++ (stop_d_4_1 ++ stop_d_4_2))
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := (LevelN_append stop_l_4_0 (LevelN_append stop_l_4_1 stop_l_4_2))
def stop_x_4 := toC16 stop_d_4
set_option maxHeartbeats 0 in
theorem stop_n_4 : 59 = stop_d_4.length := by decide +kernel
def stop_d_5_0 : List (List Nat) := [[w219,w4,w13,w163,w27,w216],[w219,w4,w2,w164,w68,w216],[w219,w4,w2,w182,w68,w216],[w209,w213,w4,w2,w7,w202],[w209,w229,w4,w2,w7,w27],[w209,w4,w2,w7,w27,w250],[w209,w4,w2,w27,w204,w216],[w209,w4,w2,w27,w164,w216],[w165,w226,w4,w13,w163,w27],[w165,w240,w4,w13,w163,w27],[w165,w214,w4,w2,w7,w27],[w165,w180,w4,w13,w163,w216],[w165,w243,w4,w13,w163,w27],[w165,w28,w4,w13,w163,w216],[w165,w247,w4,w13,w163,w27],[w165,w174,w13,w163,w27,w216],[w165,w4,w13,w163,w202,w216],[w165,w4,w13,w163,w27,w262],[w165,w4,w13,w163,w27,w216],[w165,w4,w13,w163,w27,w263]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_0 : LevelN true stop_T 5 stop_d_5_0 := levelStep_fast (nl := 59) (nx := stop_x_4) (decHints stop_P 11 [13529083501621115819,145956652]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_1 : List (List Nat) := [[w165,w4,w13,w163,w27,w231],[w165,w4,w13,w163,w27,w252],[w165,w4,w13,w163,w27,w253],[w165,w4,w13,w163,w27,w255],[w165,w4,w13,w163,w62,w216],[w165,w4,w13,w163,w182,w216],[w165,w4,w13,w187,w27,w216],[w165,w4,w13,w264,w27,w216],[w165,w4,w163,w2,w7,w220],[w165,w4,w2,w164,w68,w216],[w165,w175,w13,w163,w27,w216],[w165,w218,w163,w2,w7,w27],[w265,w4,w13,w163,w27,w216],[w266,w21,w4,w2,w27,w216],[w168,w65,w2,w7,w27,w231],[w267,w213,w4,w2,w7,w202],[w267,w21,w65,w2,w27,w231],[w267,w65,w13,w2,w27,w231],[w221,w21,w4,w2,w27,w216],[w221,w21,w4,w2,w27,w268]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_1 : LevelN true stop_T 5 stop_d_5_1 := levelStep_fast (nl := 59) (nx := stop_x_4) (decHints stop_P 6 [3394792543984940]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_2 : List (List Nat) := [[w221,w4,w13,w2,w27,w216],[w221,w4,w13,w2,w27,w268],[w269,w226,w4,w2,w27,w68],[w269,w228,w4,w2,w27,w68],[w269,w247,w4,w2,w27,w68],[w269,w4,w2,w27,w68,w231],[w269,w4,w2,w27,w68,w254],[w269,w4,w2,w27,w68,w255],[w270,w4,w13,w2,w27,w68],[w223,w4,w13,w2,w27,w68],[w223,w4,w2,w27,w164,w68],[w224,w271,w4,w2,w27,w68],[w224,w4,w2,w27,w68,w272],[w224,w4,w2,w273,w68,w216],[w274,w171,w4,w2,w27,w68],[w274,w21,w4,w13,w27,w68],[w274,w21,w4,w234,w27,w68],[w274,w21,w4,w2,w27,w68],[w274,w21,w4,w2,w275,w68],[w274,w21,w4,w276,w27,w68]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_2 : LevelN true stop_T 5 stop_d_5_2 := levelStep_fast (nl := 59) (nx := stop_x_4) (decHints stop_P 8 [15928983169730551565,692]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_3 : List (List Nat) := [[w274,w21,w233,w2,w27,w68],[w274,w177,w4,w2,w27,w68],[w274,w80,w4,w13,w27,w68],[w274,w178,w4,w7,w27,w68],[w274,w180,w4,w13,w2,w68],[w274,w180,w4,w2,w7,w68],[w274,w4,w13,w163,w27,w68],[w274,w4,w13,w2,w27,w68],[w274,w4,w13,w2,w275,w68],[w274,w4,w13,w2,w182,w68],[w274,w4,w183,w2,w27,w68],[w274,w4,w186,w7,w27,w68],[w274,w4,w2,w189,w27,w68],[w274,w4,w2,w162,w27,w68],[w274,w4,w2,w27,w167,w68],[w274,w233,w13,w2,w27,w68],[w277,w4,w13,w2,w27,w68],[w278,w171,w4,w2,w27,w68],[w278,w21,w4,w2,w27,w68],[w278,w4,w13,w2,w27,w68]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_3 : LevelN true stop_T 5 stop_d_5_3 := levelStep_fast (nl := 59) (nx := stop_x_4) (decHints stop_P 2 [479019]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_4 : List (List Nat) := [[w278,w4,w2,w27,w167,w68],[w271,w21,w4,w2,w27,w68],[w271,w4,w13,w2,w27,w68],[w271,w4,w2,w27,w279,w68],[w143,w248,w13,w27,w68,w216],[w280,w226,w4,w2,w27,w68],[w280,w228,w4,w2,w27,w68],[w280,w80,w4,w27,w68,w216],[w280,w247,w4,w2,w27,w68],[w280,w4,w163,w202,w27,w216],[w280,w4,w2,w27,w68,w231],[w280,w4,w2,w27,w68,w254],[w280,w4,w2,w27,w68,w255],[w169,w157,w7,w27,w68,w231],[w170,w23,w7,w27,w68,w231],[w171,w213,w4,w2,w202,w68],[w171,w213,w4,w2,w27,w68],[w171,w281,w4,w2,w27,w68],[w171,w6,w2,w27,w68,w231],[w171,w65,w2,w27,w68,w231]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_4 : LevelN true stop_T 5 stop_d_5_4 := levelStep_fast (nl := 59) (nx := stop_x_4) (decHints stop_P 1 [59]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_5 : List (List Nat) := [[w171,w247,w4,w2,w27,w68],[w171,w247,w2,w27,w68,w231],[w171,w282,w4,w2,w27,w68],[w171,w23,w2,w27,w68,w231],[w171,w166,w2,w27,w68,w231],[w171,w4,w2,w283,w27,w68],[w171,w4,w2,w27,w284,w68],[w171,w4,w2,w27,w275,w68],[w171,w4,w2,w27,w160,w216],[w171,w4,w2,w27,w68,w285],[w171,w4,w2,w27,w68,w286],[w171,w4,w2,w27,w68,w287],[w171,w4,w2,w27,w68,w231],[w171,w4,w2,w27,w68,w288],[w171,w4,w2,w27,w68,w268],[w171,w4,w2,w273,w68,w216],[w289,w4,w2,w27,w68,w231],[w290,w4,w2,w27,w68,w216],[w291,w4,w2,w27,w68,w216],[w292,w4,w2,w27,w68,w216]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_5 : LevelN true stop_T 5 stop_d_5_5 := levelStep_fast (nl := 59) (nx := stop_x_4) (decHints stop_P 0 []) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_6 : List (List Nat) := [[w60,w213,w21,w4,w2,w68],[w60,w213,w6,w2,w7,w68],[w60,w213,w65,w2,w7,w68],[w60,w213,w23,w2,w7,w68],[w60,w213,w166,w2,w7,w68],[w60,w213,w4,w13,w2,w68],[w60,w4,w2,w7,w68,w293],[w33,w226,w21,w4,w2,w68],[w33,w226,w4,w13,w2,w68],[w226,w21,w174,w2,w27,w68],[w226,w21,w4,w2,w86,w68],[w226,w21,w4,w2,w27,w68],[w226,w21,w175,w2,w27,w68],[w226,w81,w4,w13,w27,w68],[w226,w179,w4,w13,w27,w68],[w226,w248,w4,w13,w27,w68],[w226,w174,w13,w2,w27,w68],[w226,w4,w13,w163,w202,w27],[w226,w4,w13,w203,w27,w68],[w226,w4,w13,w294,w27,w68]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_6 : LevelN true stop_T 5 stop_d_5_6 := levelStep_fast (nl := 59) (nx := stop_x_4) (decHints stop_P 2 [11677]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_7 : List (List Nat) := [[w226,w4,w13,w187,w27,w68],[w226,w4,w13,w2,w86,w68],[w226,w4,w13,w2,w27,w68],[w226,w4,w13,w295,w27,w68],[w226,w4,w13,w114,w27,w68],[w226,w4,w2,w27,w204,w68],[w226,w4,w2,w27,w164,w68],[w226,w175,w13,w2,w27,w68],[w213,w21,w28,w4,w2,w68],[w213,w21,w65,w2,w27,w68],[w213,w21,w4,w2,w202,w68],[w213,w21,w4,w2,w27,w68],[w213,w21,w4,w2,w62,w68],[w213,w21,w4,w2,w68,w268],[w213,w6,w2,w7,w202,w68],[w213,w28,w4,w13,w2,w68],[w213,w65,w13,w2,w27,w68],[w213,w65,w2,w7,w202,w68],[w213,w23,w2,w7,w202,w68],[w213,w157,w2,w7,w27,w68]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_7 : LevelN true stop_T 5 stop_d_5_7 := levelStep_fast (nl := 59) (nx := stop_x_4) (decHints stop_P 2 [151341]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_8 : List (List Nat) := [[w213,w166,w2,w7,w202,w68],[w213,w166,w2,w7,w27,w68],[w213,w4,w13,w2,w202,w68],[w213,w4,w13,w2,w27,w68],[w213,w4,w13,w2,w62,w68],[w213,w4,w13,w2,w68,w268],[w213,w4,w163,w2,w7,w202],[w213,w4,w2,w7,w202,w296],[w213,w4,w2,w202,w167,w68],[w213,w4,w2,w27,w167,w68],[w297,w21,w4,w2,w68,w216],[w297,w4,w13,w2,w68,w216],[w298,w21,w4,w2,w27,w68],[w298,w4,w13,w2,w27,w68],[w299,w21,w4,w2,w27,w216],[w299,w21,w4,w2,w68,w216],[w299,w4,w13,w2,w27,w216],[w299,w4,w13,w2,w68,w216],[w299,w4,w2,w7,w68,w231],[w228,w21,w4,w13,w27,w68]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_8 : LevelN true stop_T 5 stop_d_5_8 := levelStep_fast (nl := 59) (nx := stop_x_4) (decHints stop_P 6 [1723501086981436]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_9 : List (List Nat) := [[w228,w21,w4,w2,w27,w68],[w228,w300,w4,w2,w27,w68],[w228,w80,w4,w13,w27,w68],[w228,w180,w4,w13,w2,w68],[w228,w246,w4,w2,w27,w68],[w228,w4,w13,w163,w202,w27],[w228,w4,w13,w163,w27,w68],[w228,w4,w13,w2,w27,w68],[w228,w4,w13,w2,w182,w68],[w228,w4,w183,w2,w27,w68],[w228,w4,w2,w301,w27,w68],[w228,w4,w2,w302,w27,w68],[w228,w4,w2,w303,w27,w68],[w228,w4,w2,w162,w27,w68],[w228,w4,w2,w304,w27,w68],[w228,w4,w2,w27,w204,w68],[w228,w4,w2,w27,w164,w68],[w229,w21,w4,w2,w27,w68],[w229,w4,w13,w2,w27,w68],[w229,w4,w163,w2,w7,w27]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_9 : LevelN true stop_T 5 stop_d_5_9 := levelStep_fast (nl := 59) (nx := stop_x_4) (decHints stop_P 5 [6346967924879]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_10 : List (List Nat) := [[w305,w4,w2,w7,w27,w68],[w306,w4,w2,w7,w27,w68],[w307,w4,w2,w7,w27,w68],[w308,w4,w2,w7,w27,w68],[w281,w21,w4,w2,w27,w68],[w281,w6,w2,w7,w27,w68],[w281,w65,w2,w7,w27,w68],[w281,w23,w2,w7,w27,w68],[w281,w166,w2,w7,w27,w68],[w281,w4,w13,w2,w27,w68],[w281,w4,w2,w7,w27,w68],[w281,w4,w2,w27,w167,w68],[w309,w4,w13,w2,w27,w68],[w309,w4,w2,w7,w27,w68],[w310,w174,w2,w27,w68,w216],[w21,w311,w4,w2,w27,w68],[w21,w312,w4,w2,w27,w68],[w21,w172,w2,w27,w68,w231],[w21,w6,w2,w27,w68,w268],[w21,w28,w4,w2,w275,w68]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_10 : LevelN true stop_T 5 stop_d_5_10 := levelStep_fast (nl := 59) (nx := stop_x_4) (decHints stop_P 1 [847]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_11 : List (List Nat) := [[w21,w313,w174,w2,w68,w216],[w21,w313,w4,w2,w68,w216],[w21,w313,w2,w62,w68,w216],[w21,w314,w2,w27,w68,w231],[w21,w65,w166,w2,w27,w231],[w21,w65,w233,w2,w27,w68],[w21,w65,w13,w27,w68,w231],[w21,w65,w2,w27,w296,w231],[w21,w65,w2,w27,w68,w315],[w21,w65,w2,w27,w68,w316],[w21,w65,w2,w27,w68,w231],[w21,w65,w2,w27,w68,w268],[w21,w317,w4,w2,w27,w68],[w21,w317,w175,w2,w27,w68],[w21,w90,w2,w27,w68,w231],[w21,w247,w174,w2,w27,w68],[w21,w247,w175,w2,w27,w68],[w21,w318,w4,w2,w27,w68],[w21,w319,w4,w2,w27,w68],[w21,w320,w4,w2,w27,w68]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_11 : LevelN true stop_T 5 stop_d_5_11 := levelStep_fast (nl := 59) (nx := stop_x_4) (decHints stop_P 1 [108]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_12 : List (List Nat) := [[w21,w320,w2,w27,w62,w68],[w21,w320,w2,w27,w68,w268],[w21,w321,w4,w2,w27,w68],[w21,w322,w4,w2,w27,w216],[w21,w322,w2,w27,w68,w216],[w21,w323,w174,w2,w27,w68],[w21,w323,w4,w2,w27,w68],[w21,w324,w4,w2,w27,w68],[w21,w282,w4,w2,w27,w68],[w21,w325,w4,w2,w68,w216],[w21,w325,w2,w27,w68,w216],[w21,w326,w4,w2,w27,w68],[w21,w327,w4,w2,w27,w68],[w21,w328,w4,w2,w27,w68],[w21,w329,w4,w2,w27,w68],[w21,w330,w4,w2,w27,w68],[w21,w23,w2,w27,w68,w268],[w21,w157,w2,w27,w68,w231],[w21,w166,w2,w27,w68,w231],[w21,w166,w2,w27,w68,w268]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_12 : LevelN true stop_T 5 stop_d_5_12 := levelStep_fast (nl := 59) (nx := stop_x_4) (decHints stop_P 0 []) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_13 : List (List Nat) := [[w21,w174,w13,w27,w68,w216],[w21,w174,w2,w27,w68,w262],[w21,w174,w2,w27,w68,w216],[w21,w174,w2,w27,w68,w263],[w21,w174,w2,w27,w68,w331],[w21,w174,w2,w27,w68,w231],[w21,w174,w2,w27,w68,w255],[w21,w174,w2,w62,w68,w216],[w21,w332,w2,w27,w68,w216],[w21,w333,w2,w27,w68,w216],[w21,w334,w2,w27,w68,w231],[w21,w335,w2,w27,w68,w216],[w21,w336,w2,w27,w68,w216],[w21,w4,w337,w13,w27,w68],[w21,w4,w337,w2,w27,w68],[w21,w4,w338,w2,w27,w68],[w21,w4,w233,w2,w27,w68],[w21,w4,w339,w2,w27,w68],[w21,w4,w225,w2,w27,w68],[w21,w4,w340,w2,w27,w68]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_13 : LevelN true stop_T 5 stop_d_5_13 := levelStep_fast (nl := 59) (nx := stop_x_4) (decHints stop_P 0 []) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_14 : List (List Nat) := [[w21,w4,w13,w27,w68,w262],[w21,w4,w13,w27,w68,w263],[w21,w4,w13,w27,w68,w341],[w21,w4,w13,w27,w68,w254],[w21,w4,w13,w27,w68,w268],[w21,w4,w2,w342,w68,w216],[w21,w4,w2,w27,w343,w68],[w21,w4,w2,w27,w284,w68],[w21,w4,w2,w27,w344,w68],[w21,w4,w2,w27,w275,w68],[w21,w4,w2,w27,w345,w68],[w21,w4,w2,w27,w346,w216],[w21,w4,w2,w27,w227,w216],[w21,w4,w2,w27,w227,w268],[w21,w4,w2,w27,w68,w347],[w21,w4,w2,w27,w68,w262],[w21,w4,w2,w27,w68,w293],[w21,w4,w2,w27,w68,w250],[w21,w4,w2,w27,w68,w348],[w21,w4,w2,w27,w68,w349]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_14 : LevelN true stop_T 5 stop_d_5_14 := levelStep_fast (nl := 59) (nx := stop_x_4) (decHints stop_P 1 [591]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_15 : List (List Nat) := [[w21,w4,w2,w27,w68,w350],[w21,w4,w2,w27,w68,w351],[w21,w4,w2,w27,w68,w352],[w21,w4,w2,w27,w68,w353],[w21,w4,w2,w27,w68,w354],[w21,w4,w2,w27,w68,w355],[w21,w4,w2,w27,w68,w356],[w21,w4,w2,w27,w68,w315],[w21,w4,w2,w27,w68,w357],[w21,w4,w2,w27,w68,w263],[w21,w4,w2,w27,w68,w358],[w21,w4,w2,w27,w68,w359],[w21,w4,w2,w27,w68,w316],[w21,w4,w2,w27,w68,w360],[w21,w4,w2,w27,w68,w361],[w21,w4,w2,w27,w68,w362],[w21,w4,w2,w27,w68,w341],[w21,w4,w2,w27,w68,w363],[w21,w4,w2,w27,w68,w364],[w21,w4,w2,w27,w68,w365]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_15 : LevelN true stop_T 5 stop_d_5_15 := levelStep_fast (nl := 59) (nx := stop_x_4) (decHints stop_P 0 []) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_16 : List (List Nat) := [[w21,w4,w2,w27,w68,w366],[w21,w4,w2,w27,w68,w287],[w21,w4,w2,w27,w68,w331],[w21,w4,w2,w27,w68,w367],[w21,w4,w2,w27,w68,w368],[w21,w4,w2,w27,w68,w369],[w21,w4,w2,w27,w68,w370],[w21,w4,w2,w27,w68,w254],[w21,w4,w2,w27,w68,w371],[w21,w4,w2,w27,w68,w255],[w21,w4,w2,w27,w68,w272],[w21,w4,w2,w27,w68,w288],[w21,w4,w2,w27,w68,w268],[w21,w4,w2,w275,w62,w68],[w21,w4,w2,w273,w68,w216],[w21,w372,w2,w27,w68,w216],[w21,w373,w2,w27,w68,w216],[w21,w374,w2,w27,w68,w216],[w21,w375,w2,w27,w68,w216],[w21,w175,w13,w27,w68,w216]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_16 : LevelN true stop_T 5 stop_d_5_16 := levelStep_fast (nl := 59) (nx := stop_x_4) (decHints stop_P 0 []) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_17 : List (List Nat) := [[w21,w175,w2,w27,w68,w262],[w21,w175,w2,w27,w68,w216],[w21,w175,w2,w27,w68,w263],[w21,w175,w2,w27,w68,w231],[w21,w175,w2,w27,w68,w368],[w21,w175,w2,w27,w68,w255],[w21,w237,w2,w27,w68,w216],[w21,w237,w2,w27,w68,w231],[w21,w233,w2,w27,w62,w68],[w376,w4,w2,w27,w68,w216],[w377,w4,w2,w27,w68,w216],[w378,w4,w2,w27,w68,w216],[w379,w247,w4,w2,w27,w68],[w379,w4,w2,w27,w68,w231],[w380,w4,w13,w27,w68,w216],[w381,w4,w2,w27,w68,w231],[w382,w4,w2,w27,w68,w216],[w383,w4,w2,w27,w68,w216],[w384,w4,w2,w27,w68,w255],[w3,w174,w2,w27,w68,w216]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_17 : LevelN true stop_T 5 stop_d_5_17 := levelStep_fast (nl := 59) (nx := stop_x_4) (decHints stop_P 0 []) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_18 : List (List Nat) := [[w3,w4,w2,w27,w68,w263],[w3,w4,w2,w27,w68,w254],[w176,w4,w2,w7,w68,w268],[w385,w247,w4,w2,w27,w68],[w385,w4,w2,w27,w68,w231],[w158,w65,w2,w27,w68,w231],[w177,w65,w2,w27,w68,w231],[w177,w4,w337,w2,w27,w68],[w177,w4,w2,w27,w68,w341],[w177,w4,w2,w27,w68,w268],[w39,w4,w2,w27,w68,w252],[w300,w174,w2,w27,w68,w216],[w300,w4,w2,w27,w68,w262],[w300,w175,w2,w27,w68,w216],[w386,w65,w2,w7,w27,w68],[w387,w4,w2,w7,w27,w68],[w388,w4,w2,w27,w68,w216],[w389,w4,w13,w2,w27,w68],[w390,w247,w4,w2,w27,w68],[w390,w4,w2,w27,w68,w231]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_18 : LevelN true stop_T 5 stop_d_5_18 := levelStep_fast (nl := 59) (nx := stop_x_4) (decHints stop_P 1 [1823]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_19 : List (List Nat) := [[w235,w4,w13,w163,w202,w216],[w80,w65,w13,w27,w68,w231],[w80,w157,w7,w27,w68,w231],[w80,w174,w13,w27,w68,w216],[w80,w4,w337,w13,w27,w68],[w80,w4,w13,w27,w68,w262],[w80,w4,w13,w27,w68,w263],[w80,w4,w13,w27,w68,w341],[w80,w4,w13,w27,w68,w254],[w80,w4,w13,w27,w68,w268],[w80,w4,w251,w27,w68,w216],[w80,w4,w27,w164,w68,w216],[w80,w175,w13,w27,w68,w216],[w81,w180,w4,w13,w68,w216],[w81,w243,w4,w13,w27,w68],[w81,w247,w4,w13,w27,w68],[w81,w4,w13,w27,w68,w231],[w81,w4,w13,w27,w68,w252],[w81,w4,w13,w27,w68,w255],[w81,w4,w13,w182,w68,w216]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_19 : LevelN true stop_T 5 stop_d_5_19 := levelStep_fast (nl := 59) (nx := stop_x_4) (decHints stop_P 2 [15197]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_20 : List (List Nat) := [[w178,w65,w7,w27,w68,w231],[w178,w4,w337,w7,w27,w68],[w178,w4,w7,w27,w68,w341],[w178,w4,w7,w27,w68,w268],[w179,w180,w4,w13,w68,w216],[w179,w243,w4,w13,w27,w68],[w179,w6,w7,w27,w68,w231],[w179,w247,w4,w13,w27,w68],[w179,w4,w13,w27,w68,w231],[w179,w4,w13,w27,w68,w252],[w179,w4,w13,w27,w68,w255],[w179,w4,w13,w182,w68,w216],[w179,w4,w7,w27,w68,w252],[w236,w65,w13,w27,w68,w231],[w222,w4,w13,w27,w68,w268],[w238,w4,w2,w7,w27,w68],[w391,w4,w2,w7,w27,w68],[w392,w4,w13,w27,w68,w216],[w393,w4,w13,w27,w68,w216],[w240,w4,w13,w163,w202,w27]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_20 : LevelN true stop_T 5 stop_d_5_20 := levelStep_fast (nl := 59) (nx := stop_x_4) (decHints stop_P 7 [561629440486989583]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_21 : List (List Nat) := [[w240,w4,w2,w27,w167,w68],[w214,w65,w2,w7,w27,w68],[w214,w4,w2,w7,w202,w27],[w394,w4,w2,w7,w27,w68],[w241,w4,w2,w7,w27,w68],[w395,w4,w2,w27,w68,w216],[w396,w65,w2,w7,w27,w68],[w397,w4,w2,w7,w27,w68],[w398,w4,w13,w163,w27,w216],[w180,w65,w13,w2,w68,w231],[w180,w65,w2,w399,w68,w216],[w180,w65,w2,w7,w68,w231],[w180,w174,w13,w2,w68,w216],[w180,w4,w337,w13,w2,w68],[w180,w4,w13,w163,w202,w216],[w180,w4,w13,w2,w68,w262],[w180,w4,w13,w2,w68,w263],[w180,w4,w13,w2,w68,w341],[w180,w4,w13,w2,w68,w254],[w180,w4,w13,w2,w68,w268]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_21 : LevelN true stop_T 5 stop_d_5_21 := levelStep_fast (nl := 59) (nx := stop_x_4) (decHints stop_P 8 [14101983196453403727,8]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_22 : List (List Nat) := [[w180,w4,w13,w295,w68,w216],[w180,w4,w13,w114,w68,w216],[w180,w4,w242,w2,w68,w216],[w180,w4,w2,w400,w68,w216],[w180,w4,w2,w7,w68,w268],[w180,w4,w2,w164,w68,w216],[w180,w4,w2,w401,w68,w216],[w180,w175,w13,w2,w68,w216],[w402,w4,w2,w182,w68,w216],[w403,w4,w13,w2,w27,w68],[w404,w4,w2,w27,w68,w252],[w404,w4,w2,w182,w68,w216],[w243,w174,w13,w2,w27,w68],[w243,w174,w2,w7,w27,w68],[w243,w4,w13,w163,w202,w27],[w243,w4,w13,w295,w27,w68],[w243,w4,w13,w114,w27,w68],[w243,w4,w2,w27,w164,w68],[w243,w175,w13,w2,w27,w68],[w244,w4,w13,w2,w27,w68]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_22 : LevelN true stop_T 5 stop_d_5_22 := levelStep_fast (nl := 59) (nx := stop_x_4) (decHints stop_P 5 [93423454962463]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_23 : List (List Nat) := [[w244,w4,w2,w7,w27,w68],[w405,w4,w13,w2,w27,w68],[w406,w65,w13,w2,w27,w68],[w406,w65,w2,w7,w27,w68],[w407,w4,w13,w2,w27,w68],[w407,w4,w2,w7,w27,w68],[w245,w4,w13,w2,w27,w68],[w245,w4,w2,w7,w27,w68],[w408,w4,w13,w2,w27,w68],[w409,w174,w2,w27,w68,w216],[w172,w13,w2,w27,w68,w231],[w6,w13,w2,w27,w68,w268],[w6,w187,w7,w27,w68,w231],[w6,w2,w7,w27,w68,w293],[w6,w2,w27,w167,w68,w231],[w181,w2,w7,w27,w68,w231],[w181,w2,w7,w62,w68,w216],[w246,w4,w2,w27,w68,w254],[w246,w4,w2,w27,w68,w255],[w28,w324,w4,w2,w7,w68]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_23 : LevelN true stop_T 5 stop_d_5_23 := levelStep_fast (nl := 59) (nx := stop_x_4) (decHints stop_P 2 [2957]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_24 : List (List Nat) := [[w28,w4,w13,w2,w275,w68],[w28,w4,w410,w2,w68,w216],[w28,w4,w2,w7,w68,w293],[w28,w249,w13,w2,w27,w68],[w313,w174,w13,w2,w68,w216],[w313,w4,w13,w2,w68,w216],[w313,w13,w2,w62,w68,w216],[w411,w2,w27,w167,w68,w231],[w159,w4,w2,w27,w68,w216],[w314,w13,w2,w27,w68,w231],[w65,w166,w13,w2,w27,w231],[w65,w233,w13,w2,w27,w68],[w65,w249,w13,w2,w27,w68],[w65,w13,w163,w27,w68,w231],[w65,w13,w412,w27,w68,w231],[w65,w13,w2,w27,w296,w231],[w65,w13,w2,w27,w68,w315],[w65,w13,w2,w27,w68,w316],[w65,w13,w2,w27,w68,w413],[w65,w13,w2,w27,w68,w231]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_24 : LevelN true stop_T 5 stop_d_5_24 := levelStep_fast (nl := 59) (nx := stop_x_4) (decHints stop_P 4 [37341772707615]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_25 : List (List Nat) := [[w65,w13,w2,w27,w68,w414],[w65,w13,w2,w27,w68,w268],[w65,w13,w2,w182,w68,w231],[w65,w183,w2,w27,w68,w231],[w65,w410,w2,w27,w68,w216],[w65,w184,w2,w27,w68,w231],[w65,w186,w7,w27,w68,w231],[w65,w2,w415,w7,w27,w68],[w65,w2,w188,w27,w68,w231],[w65,w2,w189,w27,w68,w231],[w65,w2,w7,w416,w27,w68],[w65,w2,w7,w27,w160,w231],[w65,w2,w7,w27,w68,w293],[w65,w2,w7,w27,w68,w417],[w65,w2,w7,w182,w68,w231],[w65,w2,w192,w27,w68,w231],[w65,w2,w162,w27,w68,w231],[w65,w2,w27,w167,w68,w231],[w317,w174,w2,w7,w27,w68],[w317,w4,w13,w2,w27,w68]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_25 : LevelN true stop_T 5 stop_d_5_25 := levelStep_fast (nl := 59) (nx := stop_x_4) (decHints stop_P 1 [156]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_26 : List (List Nat) := [[w317,w175,w13,w2,w27,w68],[w317,w2,w7,w27,w68,w293],[w90,w13,w2,w27,w68,w231],[w247,w248,w4,w13,w27,w68],[w247,w174,w13,w2,w27,w68],[w247,w4,w13,w163,w202,w27],[w247,w4,w13,w203,w27,w68],[w247,w4,w13,w294,w27,w68],[w247,w4,w13,w187,w27,w68],[w247,w4,w13,w295,w27,w68],[w247,w4,w13,w114,w27,w68],[w247,w4,w418,w2,w27,w68],[w247,w4,w419,w2,w27,w68],[w247,w4,w420,w2,w27,w68],[w247,w4,w251,w2,w27,w68],[w247,w4,w421,w7,w27,w68],[w247,w4,w2,w422,w27,w68],[w247,w4,w2,w423,w27,w68],[w247,w4,w2,w424,w27,w68],[w247,w4,w2,w425,w27,w68]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_26 : LevelN true stop_T 5 stop_d_5_26 := levelStep_fast (nl := 59) (nx := stop_x_4) (decHints stop_P 1 [203]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_27 : List (List Nat) := [[w247,w4,w2,w426,w27,w68],[w247,w4,w2,w27,w204,w68],[w247,w4,w2,w27,w164,w68],[w247,w4,w2,w27,w167,w68],[w247,w4,w427,w7,w27,w68],[w247,w175,w13,w2,w27,w68],[w247,w2,w7,w27,w68,w293],[w247,w2,w27,w167,w68,w231],[w318,w4,w13,w2,w27,w68],[w319,w4,w13,w2,w27,w68],[w320,w4,w13,w2,w27,w68],[w320,w13,w2,w27,w62,w68],[w320,w13,w2,w27,w68,w268],[w321,w4,w13,w2,w27,w68],[w428,w4,w2,w7,w27,w68],[w429,w4,w2,w7,w27,w68],[w322,w4,w13,w2,w27,w216],[w322,w13,w2,w27,w68,w216],[w322,w2,w7,w27,w68,w255],[w193,w2,w7,w27,w68,w231]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_27 : LevelN true stop_T 5 stop_d_5_27 := levelStep_fast (nl := 59) (nx := stop_x_4) (decHints stop_P 1 [203]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_28 : List (List Nat) := [[w430,w4,w2,w7,w27,w68],[w194,w2,w7,w27,w68,w231],[w431,w4,w2,w7,w27,w68],[w195,w2,w7,w27,w68,w231],[w195,w2,w7,w62,w68,w216],[w323,w174,w13,w2,w27,w68],[w323,w4,w13,w2,w27,w68],[w324,w174,w2,w7,w27,w68],[w324,w4,w13,w2,w27,w68],[w324,w175,w2,w7,w27,w68],[w324,w2,w7,w27,w68,w368],[w282,w4,w13,w2,w27,w68],[w282,w4,w2,w27,w167,w68],[w432,w4,w2,w7,w27,w68],[w325,w4,w13,w2,w68,w216],[w325,w13,w2,w27,w68,w216],[w326,w4,w13,w2,w27,w68],[w327,w4,w13,w2,w27,w68],[w328,w4,w13,w2,w27,w68],[w329,w4,w13,w2,w27,w68]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_28 : LevelN true stop_T 5 stop_d_5_28 := levelStep_fast (nl := 59) (nx := stop_x_4) (decHints stop_P 0 []) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_29 : List (List Nat) := [[w330,w4,w13,w2,w27,w68],[w433,w4,w2,w27,w68,w216],[w434,w4,w13,w27,w68,w216],[w435,w4,w2,w7,w27,w68],[w436,w4,w2,w7,w27,w68],[w437,w4,w2,w7,w27,w68],[w196,w2,w7,w27,w68,w231],[w438,w4,w13,w27,w68,w216],[w95,w4,w13,w27,w68,w216],[w197,w2,w7,w27,w68,w231],[w439,w4,w2,w7,w27,w68],[w440,w2,w7,w27,w68,w231],[w441,w4,w2,w27,w167,w68],[w442,w4,w2,w7,w27,w68],[w443,w4,w2,w7,w27,w68],[w444,w4,w13,w2,w27,w68],[w445,w2,w7,w27,w68,w268],[w23,w13,w2,w27,w68,w268],[w23,w2,w7,w27,w68,w293],[w23,w2,w27,w167,w68,w231]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_29 : LevelN true stop_T 5 stop_d_5_29 := levelStep_fast (nl := 59) (nx := stop_x_4) (decHints stop_P 0 []) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_30 : List (List Nat) := [[w23,w7,w27,w446,w68,w231],[w447,w2,w7,w27,w68,w268],[w157,w4,w7,w27,w160,w216],[w157,w13,w2,w27,w68,w231],[w157,w163,w7,w27,w68,w231],[w157,w2,w7,w27,w68,w316],[w157,w7,w27,w147,w68,w231],[w198,w2,w7,w27,w68,w231],[w248,w4,w337,w13,w27,w68],[w248,w4,w13,w27,w68,w341],[w248,w4,w13,w27,w68,w231],[w248,w4,w13,w27,w68,w255],[w248,w13,w27,w62,w68,w216],[w11,w2,w7,w27,w68,w268],[w448,w2,w7,w27,w68,w268],[w199,w2,w7,w27,w68,w231],[w200,w2,w7,w27,w68,w231],[w449,w2,w27,w167,w68,w231],[w201,w2,w7,w27,w68,w231],[w166,w13,w2,w27,w68,w231]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_30 : LevelN true stop_T 5 stop_d_5_30 := levelStep_fast (nl := 59) (nx := stop_x_4) (decHints stop_P 2 [40092]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_31 : List (List Nat) := [[w166,w13,w2,w27,w68,w268],[w166,w2,w7,w27,w68,w293],[w166,w2,w27,w167,w68,w231],[w174,w450,w2,w27,w68,w216],[w174,w13,w163,w27,w68,w216],[w174,w13,w203,w27,w68,w216],[w174,w13,w2,w27,w68,w262],[w174,w13,w2,w27,w68,w216],[w174,w13,w2,w27,w68,w263],[w174,w13,w2,w27,w68,w331],[w174,w13,w2,w27,w68,w231],[w174,w13,w2,w27,w68,w252],[w174,w13,w2,w27,w68,w255],[w174,w13,w2,w62,w68,w216],[w174,w13,w2,w182,w68,w216],[w174,w13,w295,w27,w68,w216],[w174,w2,w16,w27,w68,w216],[w174,w2,w451,w27,w68,w216],[w174,w2,w302,w27,w68,w216],[w174,w2,w7,w27,w68,w293]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_31 : LevelN true stop_T 5 stop_d_5_31 := levelStep_fast (nl := 59) (nx := stop_x_4) (decHints stop_P 1 [1615]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_32 : List (List Nat) := [[w174,w2,w7,w27,w68,w368],[w174,w2,w7,w27,w68,w252],[w174,w2,w7,w182,w68,w216],[w332,w13,w2,w27,w68,w216],[w452,w2,w7,w27,w68,w268],[w453,w2,w7,w27,w68,w268],[w454,w13,w2,w27,w68,w216],[w455,w2,w7,w27,w68,w268],[w456,w2,w7,w27,w68,w268],[w334,w13,w2,w27,w68,w231],[w335,w13,w2,w27,w68,w216],[w336,w13,w2,w27,w68,w216],[w4,w457,w2,w27,w68,w216],[w4,w337,w13,w163,w27,w68],[w4,w337,w13,w2,w27,w68],[w4,w337,w13,w2,w182,w68],[w4,w337,w13,w114,w27,w68],[w4,w337,w183,w2,w27,w68],[w4,w337,w186,w7,w27,w68],[w4,w337,w2,w189,w27,w68]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_32 : LevelN true stop_T 5 stop_d_5_32 := levelStep_fast (nl := 59) (nx := stop_x_4) (decHints stop_P 0 []) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_33 : List (List Nat) := [[w4,w337,w2,w162,w27,w68],[w4,w458,w13,w2,w27,w68],[w4,w458,w2,w7,w27,w68],[w4,w459,w2,w7,w27,w68],[w4,w338,w13,w2,w27,w68],[w4,w233,w13,w2,w27,w68],[w4,w339,w13,w2,w27,w68],[w4,w225,w13,w2,w27,w68],[w4,w460,w2,w27,w68,w216],[w4,w461,w2,w27,w68,w216],[w4,w450,w2,w27,w68,w216],[w4,w13,w242,w163,w27,w216],[w4,w13,w462,w2,w27,w68],[w4,w13,w232,w2,w27,w68],[w4,w13,w463,w2,w27,w68],[w4,w13,w464,w2,w27,w68],[w4,w13,w163,w264,w27,w216],[w4,w13,w163,w202,w27,w216],[w4,w13,w163,w202,w27,w231],[w4,w13,w163,w202,w27,w252]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_33 : LevelN true stop_T 5 stop_d_5_33 := levelStep_fast (nl := 59) (nx := stop_x_4) (decHints stop_P 8 [15480032159404970783,2771]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_34 : List (List Nat) := [[w4,w13,w163,w202,w27,w253],[w4,w13,w163,w202,w27,w254],[w4,w13,w163,w202,w27,w255],[w4,w13,w163,w202,w182,w216],[w4,w13,w163,w202,w258,w216],[w4,w13,w163,w27,w465,w216],[w4,w13,w163,w27,w164,w216],[w4,w13,w163,w27,w68,w262],[w4,w13,w163,w27,w68,w263],[w4,w13,w163,w27,w68,w341],[w4,w13,w163,w27,w68,w254],[w4,w13,w163,w27,w68,w268],[w4,w13,w203,w27,w68,w262],[w4,w13,w203,w27,w68,w263],[w4,w13,w203,w27,w68,w231],[w4,w13,w203,w27,w68,w255],[w4,w13,w294,w27,w68,w231],[w4,w13,w294,w27,w68,w255],[w4,w13,w466,w27,w68,w216],[w4,w13,w187,w202,w27,w216]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_34 : LevelN true stop_T 5 stop_d_5_34 := levelStep_fast (nl := 59) (nx := stop_x_4) (decHints stop_P 13 [13607995277771127980,315856053262537]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_35 : List (List Nat) := [[w4,w13,w187,w27,w68,w231],[w4,w13,w187,w27,w68,w255],[w4,w13,w467,w27,w68,w268],[w4,w13,w2,w468,w27,w68],[w4,w13,w2,w469,w27,w68],[w4,w13,w2,w342,w68,w216],[w4,w13,w2,w27,w470,w68],[w4,w13,w2,w27,w343,w68],[w4,w13,w2,w27,w284,w68],[w4,w13,w2,w27,w344,w68],[w4,w13,w2,w27,w275,w68],[w4,w13,w2,w27,w345,w68],[w4,w13,w2,w27,w471,w68],[w4,w13,w2,w27,w227,w216],[w4,w13,w2,w27,w227,w268],[w4,w13,w2,w27,w68,w347],[w4,w13,w2,w27,w68,w262],[w4,w13,w2,w27,w68,w293],[w4,w13,w2,w27,w68,w472],[w4,w13,w2,w27,w68,w250]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_35 : LevelN true stop_T 5 stop_d_5_35 := levelStep_fast (nl := 59) (nx := stop_x_4) (decHints stop_P 3 [2648764447]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_36 : List (List Nat) := [[w4,w13,w2,w27,w68,w349],[w4,w13,w2,w27,w68,w350],[w4,w13,w2,w27,w68,w351],[w4,w13,w2,w27,w68,w352],[w4,w13,w2,w27,w68,w473],[w4,w13,w2,w27,w68,w259],[w4,w13,w2,w27,w68,w353],[w4,w13,w2,w27,w68,w354],[w4,w13,w2,w27,w68,w474],[w4,w13,w2,w27,w68,w355],[w4,w13,w2,w27,w68,w356],[w4,w13,w2,w27,w68,w315],[w4,w13,w2,w27,w68,w263],[w4,w13,w2,w27,w68,w358],[w4,w13,w2,w27,w68,w359],[w4,w13,w2,w27,w68,w316],[w4,w13,w2,w27,w68,w360],[w4,w13,w2,w27,w68,w475],[w4,w13,w2,w27,w68,w476],[w4,w13,w2,w27,w68,w477]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_36 : LevelN true stop_T 5 stop_d_5_36 := levelStep_fast (nl := 59) (nx := stop_x_4) (decHints stop_P 1 [2639]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_37 : List (List Nat) := [[w4,w13,w2,w27,w68,w362],[w4,w13,w2,w27,w68,w341],[w4,w13,w2,w27,w68,w363],[w4,w13,w2,w27,w68,w364],[w4,w13,w2,w27,w68,w365],[w4,w13,w2,w27,w68,w366],[w4,w13,w2,w27,w68,w287],[w4,w13,w2,w27,w68,w331],[w4,w13,w2,w27,w68,w367],[w4,w13,w2,w27,w68,w368],[w4,w13,w2,w27,w68,w478],[w4,w13,w2,w27,w68,w479],[w4,w13,w2,w27,w68,w254],[w4,w13,w2,w27,w68,w371],[w4,w13,w2,w27,w68,w255],[w4,w13,w2,w27,w68,w272],[w4,w13,w2,w27,w68,w288],[w4,w13,w2,w27,w68,w268],[w4,w13,w2,w27,w68,w256],[w4,w13,w2,w27,w68,w480]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_37 : LevelN true stop_T 5 stop_d_5_37 := levelStep_fast (nl := 59) (nx := stop_x_4) (decHints stop_P 0 []) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_38 : List (List Nat) := [[w4,w13,w2,w275,w62,w68],[w4,w13,w2,w273,w68,w216],[w4,w13,w2,w182,w68,w262],[w4,w13,w2,w182,w68,w263],[w4,w13,w2,w182,w68,w341],[w4,w13,w2,w182,w68,w254],[w4,w13,w2,w182,w68,w268],[w4,w13,w264,w27,w68,w216],[w4,w13,w295,w27,w68,w262],[w4,w13,w295,w27,w68,w263],[w4,w13,w295,w27,w68,w231],[w4,w13,w295,w27,w68,w252],[w4,w13,w295,w27,w68,w255],[w4,w13,w295,w182,w68,w216],[w4,w13,w481,w27,w68,w216],[w4,w13,w114,w27,w68,w341],[w4,w13,w114,w27,w68,w231],[w4,w13,w114,w27,w68,w252],[w4,w13,w114,w27,w68,w255],[w4,w13,w114,w182,w68,w216]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_38 : LevelN true stop_T 5 stop_d_5_38 := levelStep_fast (nl := 59) (nx := stop_x_4) (decHints stop_P 3 [2371156559]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_39 : List (List Nat) := [[w4,w13,w482,w27,w68,w216],[w4,w13,w483,w27,w68,w216],[w4,w484,w2,w27,w68,w216],[w4,w485,w2,w27,w68,w216],[w4,w486,w2,w27,w68,w231],[w4,w487,w2,w27,w68,w216],[w4,w488,w2,w27,w68,w255],[w4,w418,w2,w27,w68,w231],[w4,w183,w2,w27,w68,w341],[w4,w183,w2,w27,w68,w254],[w4,w183,w2,w27,w68,w268],[w4,w232,w2,w7,w27,w68],[w4,w489,w2,w27,w68,w216],[w4,w410,w2,w27,w68,w216],[w4,w410,w2,w62,w68,w216],[w4,w490,w2,w27,w68,w231],[w4,w419,w2,w27,w68,w231],[w4,w491,w2,w182,w68,w216],[w4,w464,w2,w7,w27,w68],[w4,w185,w2,w7,w68,w268]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_39 : LevelN true stop_T 5 stop_d_5_39 := levelStep_fast (nl := 59) (nx := stop_x_4) (decHints stop_P 1 [77]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_40 : List (List Nat) := [[w4,w420,w2,w27,w68,w231],[w4,w251,w163,w202,w27,w216],[w4,w251,w2,w27,w68,w231],[w4,w163,w2,w7,w27,w250],[w4,w163,w2,w27,w204,w216],[w4,w163,w2,w27,w164,w216],[w4,w163,w422,w202,w27,w216],[w4,w163,w7,w27,w164,w216],[w4,w163,w202,w27,w164,w216],[w4,w163,w27,w164,w68,w216],[w4,w163,w27,w164,w216],[w4,w163,w27,w446,w167,w216],[w4,w186,w7,w27,w465,w216],[w4,w186,w7,w27,w68,w341],[w4,w186,w7,w27,w68,w268],[w4,w421,w7,w27,w68,w231],[w4,w2,w492,w7,w27,w68],[w4,w2,w493,w7,w27,w68],[w4,w2,w494,w7,w27,w68],[w4,w2,w495,w27,w68,w255]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_40 : LevelN true stop_T 5 stop_d_5_40 := levelStep_fast (nl := 59) (nx := stop_x_4) (decHints stop_P 21 [13027727021341953851,13243615191373660664,16639261429979065]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_41 : List (List Nat) := [[w4,w2,w301,w27,w68,w262],[w4,w2,w301,w27,w68,w263],[w4,w2,w301,w27,w68,w254],[w4,w2,w496,w27,w68,w216],[w4,w2,w497,w182,w68,w216],[w4,w2,w498,w7,w27,w68],[w4,w2,w499,w27,w68,w216],[w4,w2,w283,w27,w167,w68],[w4,w2,w500,w7,w27,w68],[w4,w2,w501,w7,w27,w68],[w4,w2,w16,w27,w68,w263],[w4,w2,w16,w27,w68,w254],[w4,w2,w502,w27,w68,w216],[w4,w2,w503,w27,w68,w216],[w4,w2,w451,w27,w68,w216],[w4,w2,w469,w7,w27,w68],[w4,w2,w504,w27,w68,w216],[w4,w2,w505,w27,w68,w216],[w4,w2,w506,w7,w27,w68],[w4,w2,w422,w27,w68,w231]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_41 : LevelN true stop_T 5 stop_d_5_41 := levelStep_fast (nl := 59) (nx := stop_x_4) (decHints stop_P 0 []) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_42 : List (List Nat) := [[w4,w2,w189,w27,w68,w341],[w4,w2,w189,w27,w68,w268],[w4,w2,w423,w27,w68,w231],[w4,w2,w302,w27,w68,w262],[w4,w2,w7,w507,w27,w68],[w4,w2,w7,w508,w27,w68],[w4,w2,w7,w509,w27,w68],[w4,w2,w7,w510,w27,w68],[w4,w2,w7,w202,w68,w293],[w4,w2,w7,w202,w68,w260],[w4,w2,w7,w27,w160,w253],[w4,w2,w7,w27,w68,w511],[w4,w2,w7,w27,w68,w512],[w4,w2,w7,w27,w68,w513],[w4,w2,w7,w27,w68,w514],[w4,w2,w7,w27,w68,w293],[w4,w2,w7,w27,w68,w472],[w4,w2,w7,w27,w68,w515],[w4,w2,w7,w27,w68,w516],[w4,w2,w7,w27,w68,w517]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_42 : LevelN true stop_T 5 stop_d_5_42 := levelStep_fast (nl := 59) (nx := stop_x_4) (decHints stop_P 1 [1567]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_43 : List (List Nat) := [[w4,w2,w7,w27,w68,w259],[w4,w2,w7,w27,w68,w518],[w4,w2,w7,w27,w68,w519],[w4,w2,w7,w62,w68,w293],[w4,w2,w424,w27,w68,w231],[w4,w2,w303,w27,w68,w262],[w4,w2,w303,w27,w68,w263],[w4,w2,w303,w27,w68,w254],[w4,w2,w425,w27,w68,w231],[w4,w2,w162,w27,w68,w341],[w4,w2,w162,w27,w68,w254],[w4,w2,w162,w27,w68,w268],[w4,w2,w520,w27,w68,w255],[w4,w2,w521,w27,w68,w231],[w4,w2,w522,w182,w68,w216],[w4,w2,w304,w27,w68,w254],[w4,w2,w304,w27,w68,w255],[w4,w2,w426,w27,w68,w231],[w4,w2,w27,w523,w68,w216],[w4,w2,w27,w204,w68,w216]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_43 : LevelN true stop_T 5 stop_d_5_43 := levelStep_fast (nl := 59) (nx := stop_x_4) (decHints stop_P 0 []) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_44 : List (List Nat) := [[w4,w2,w27,w204,w68,w231],[w4,w2,w27,w204,w68,w254],[w4,w2,w27,w204,w68,w255],[w4,w2,w27,w524,w68,w216],[w4,w2,w27,w525,w68,w216],[w4,w2,w27,w526,w68,w216],[w4,w2,w27,w527,w68,w216],[w4,w2,w27,w284,w167,w68],[w4,w2,w27,w275,w167,w68],[w4,w2,w27,w528,w68,w216],[w4,w2,w27,w529,w68,w216],[w4,w2,w27,w164,w68,w216],[w4,w2,w27,w164,w68,w231],[w4,w2,w27,w164,w68,w252],[w4,w2,w27,w164,w68,w254],[w4,w2,w27,w164,w68,w255],[w4,w2,w27,w164,w68,w256],[w4,w2,w27,w530,w68,w216],[w4,w2,w27,w160,w167,w216],[w4,w2,w27,w531,w68,w216]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_44 : LevelN true stop_T 5 stop_d_5_44 := levelStep_fast (nl := 59) (nx := stop_x_4) (decHints stop_P 8 [5907557000409259835,2127]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_45 : List (List Nat) := [[w4,w2,w27,w532,w68,w216],[w4,w2,w27,w257,w68,w216],[w4,w2,w27,w533,w68,w216],[w4,w2,w27,w534,w68,w231],[w4,w2,w27,w535,w68,w216],[w4,w2,w27,w167,w68,w286],[w4,w2,w27,w167,w68,w536],[w4,w2,w27,w167,w68,w537],[w4,w2,w27,w167,w68,w287],[w4,w2,w27,w167,w68,w231],[w4,w2,w27,w167,w68,w252],[w4,w2,w27,w167,w68,w253],[w4,w2,w27,w167,w68,w288],[w4,w2,w27,w167,w68,w268],[w4,w2,w27,w279,w68,w272],[w4,w2,w273,w167,w68,w216],[w4,w2,w273,w279,w68,w216],[w4,w2,w164,w182,w68,w216],[w4,w2,w164,w68,w66,w216],[w4,w2,w258,w167,w68,w216]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_45 : LevelN true stop_T 5 stop_d_5_45 := levelStep_fast (nl := 59) (nx := stop_x_4) (decHints stop_P 2 [39885]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_46 : List (List Nat) := [[w4,w427,w7,w27,w68,w231],[w372,w13,w2,w27,w68,w216],[w373,w13,w2,w27,w68,w216],[w538,w13,w2,w27,w68,w216],[w205,w2,w7,w27,w68,w231],[w206,w2,w7,w27,w68,w231],[w207,w2,w7,w27,w68,w231],[w207,w2,w7,w62,w68,w216],[w375,w13,w2,w27,w68,w216],[w175,w13,w163,w27,w68,w216],[w175,w13,w203,w27,w68,w216],[w175,w13,w2,w27,w68,w262],[w175,w13,w2,w27,w68,w216],[w175,w13,w2,w27,w68,w263],[w175,w13,w2,w27,w68,w231],[w175,w13,w2,w27,w68,w368],[w175,w13,w2,w27,w68,w252],[w175,w13,w2,w27,w68,w255],[w175,w13,w2,w182,w68,w216],[w175,w13,w295,w27,w68,w216]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_46 : LevelN true stop_T 5 stop_d_5_46 := levelStep_fast (nl := 59) (nx := stop_x_4) (decHints stop_P 0 []) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_47 : List (List Nat) := [[w175,w2,w301,w27,w68,w216],[w175,w2,w302,w27,w68,w216],[w175,w2,w7,w27,w68,w293],[w175,w2,w7,w27,w68,w252],[w175,w2,w7,w182,w68,w216],[w175,w2,w303,w27,w68,w216],[w237,w13,w2,w27,w68,w216],[w237,w13,w2,w27,w68,w231],[w233,w13,w2,w27,w62,w68],[w539,w2,w7,w27,w68,w231],[w218,w163,w2,w7,w202,w27]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_47 : LevelN true stop_T 5 stop_d_5_47 := levelStep_fast (nl := 59) (nx := stop_x_4) (decHints stop_P 3 [189738767]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5 : List (List Nat) := (((((stop_d_5_0 ++ (stop_d_5_1 ++ stop_d_5_2)) ++ (stop_d_5_3 ++ (stop_d_5_4 ++ stop_d_5_5))) ++ ((stop_d_5_6 ++ (stop_d_5_7 ++ stop_d_5_8)) ++ (stop_d_5_9 ++ (stop_d_5_10 ++ stop_d_5_11)))) ++ (((stop_d_5_12 ++ (stop_d_5_13 ++ stop_d_5_14)) ++ (stop_d_5_15 ++ (stop_d_5_16 ++ stop_d_5_17))) ++ ((stop_d_5_18 ++ (stop_d_5_19 ++ stop_d_5_20)) ++ (stop_d_5_21 ++ (stop_d_5_22 ++ stop_d_5_23))))) ++ ((((stop_d_5_24 ++ (stop_d_5_25 ++ stop_d_5_26)) ++ (stop_d_5_27 ++ (stop_d_5_28 ++ stop_d_5_29))) ++ ((stop_d_5_30 ++ (stop_d_5_31 ++ stop_d_5_32)) ++ (stop_d_5_33 ++ (stop_d_5_34 ++ stop_d_5_35)))) ++ (((stop_d_5_36 ++ (stop_d_5_37 ++ stop_d_5_38)) ++ (stop_d_5_39 ++ (stop_d_5_40 ++ stop_d_5_41))) ++ ((stop_d_5_42 ++ (stop_d_5_43 ++ stop_d_5_44)) ++ (stop_d_5_45 ++ (stop_d_5_46 ++ stop_d_5_47))))))
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_5_0 (LevelN_append stop_l_5_1 stop_l_5_2)) (LevelN_append stop_l_5_3 (LevelN_append stop_l_5_4 stop_l_5_5))) (LevelN_append (LevelN_append stop_l_5_6 (LevelN_append stop_l_5_7 stop_l_5_8)) (LevelN_append stop_l_5_9 (LevelN_append stop_l_5_10 stop_l_5_11)))) (LevelN_append (LevelN_append (LevelN_append stop_l_5_12 (LevelN_append stop_l_5_13 stop_l_5_14)) (LevelN_append stop_l_5_15 (LevelN_append stop_l_5_16 stop_l_5_17))) (LevelN_append (LevelN_append stop_l_5_18 (LevelN_append stop_l_5_19 stop_l_5_20)) (LevelN_append stop_l_5_21 (LevelN_append stop_l_5_22 stop_l_5_23))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_5_24 (LevelN_append stop_l_5_25 stop_l_5_26)) (LevelN_append stop_l_5_27 (LevelN_append stop_l_5_28 stop_l_5_29))) (LevelN_append (LevelN_append stop_l_5_30 (LevelN_append stop_l_5_31 stop_l_5_32)) (LevelN_append stop_l_5_33 (LevelN_append stop_l_5_34 stop_l_5_35)))) (LevelN_append (LevelN_append (LevelN_append stop_l_5_36 (LevelN_append stop_l_5_37 stop_l_5_38)) (LevelN_append stop_l_5_39 (LevelN_append stop_l_5_40 stop_l_5_41))) (LevelN_append (LevelN_append stop_l_5_42 (LevelN_append stop_l_5_43 stop_l_5_44)) (LevelN_append stop_l_5_45 (LevelN_append stop_l_5_46 stop_l_5_47))))))
def stop_x_5 := toC16 stop_d_5
set_option maxHeartbeats 0 in
theorem stop_n_5 : 951 = stop_d_5.length := by decide +kernel
def stop_d_6_0 : List (List Nat) := [[w540,w21,w4,w2,w27,w68,w216],[w540,w4,w13,w2,w27,w68,w216],[w541,w65,w2,w7,w27,w68,w255],[w542,w21,w4,w2,w27,w68,w216],[w542,w4,w13,w2,w27,w68,w216],[w543,w21,w4,w2,w27,w68,w216],[w543,w4,w13,w2,w27,w68,w216],[w544,w21,w4,w2,w27,w68,w216],[w544,w4,w13,w2,w27,w68,w216],[w545,w171,w4,w2,w27,w68,w216],[w545,w21,w65,w2,w27,w68,w216],[w545,w65,w13,w2,w27,w68,w216],[w545,w4,w2,w27,w167,w68,w216],[w546,w174,w2,w7,w27,w68,w216],[w546,w4,w2,w27,w167,w68,w216],[w547,w174,w2,w7,w27,w68,w216],[w548,w21,w4,w2,w27,w68,w216],[w548,w4,w13,w2,w27,w68,w216],[w549,w21,w4,w2,w27,w68,w216],[w549,w4,w13,w2,w27,w68,w216]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 951) (nx := stop_x_5) (decHints stop_P 28 [4463418735645577695,4539879083891416906,11598193924127127858,8724562317402698063,95731519]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 : List (List Nat) := [[w550,w171,w4,w2,w27,w68,w216],[w550,w4,w2,w27,w167,w68,w216],[w551,w21,w4,w2,w27,w68,w216],[w551,w4,w13,w2,w27,w68,w216],[w552,w21,w4,w2,w27,w68,w216],[w552,w4,w13,w2,w27,w68,w216],[w553,w21,w4,w2,w27,w68,w216],[w553,w4,w13,w2,w27,w68,w216],[w554,w21,w4,w2,w27,w68,w216],[w554,w4,w13,w2,w27,w68,w216],[w555,w247,w4,w2,w7,w27,w68],[w555,w4,w2,w7,w27,w68,w231],[w556,w247,w4,w2,w7,w27,w68],[w556,w4,w2,w7,w27,w68,w231],[w219,w4,w13,w2,w27,w68,w216],[w557,w21,w4,w2,w27,w68,w216],[w557,w4,w13,w2,w27,w68,w216],[w558,w21,w4,w2,w27,w68,w216],[w558,w4,w13,w2,w27,w68,w216],[w559,w21,w4,w2,w27,w68,w216]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 951) (nx := stop_x_5) (decHints stop_P 71 [11753826794129808239,3310958125950571487,9726457839972638494,1431961260456664979,2512798195363320700,4464091834903309819,4658466800441096355,7196541382544401119,11808304348706192891,3311239599847190006,2160656759029181693,15937663911584799875,2159246858432411583,120709075]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_2 : List (List Nat) := [[w559,w4,w13,w2,w27,w68,w216],[w560,w21,w65,w4,w2,w27,w216],[w560,w21,w65,w2,w27,w68,w216],[w560,w21,w4,w2,w27,w68,w216],[w560,w21,w4,w2,w27,w61,w216],[w560,w65,w4,w13,w2,w27,w216],[w560,w65,w13,w2,w27,w68,w216],[w560,w65,w2,w7,w27,w68,w255],[w560,w4,w13,w2,w27,w68,w216],[w560,w4,w13,w2,w27,w61,w216],[w560,w4,w2,w7,w27,w68,w255],[w208,w247,w4,w2,w7,w27,w68],[w208,w4,w2,w7,w27,w68,w231],[w209,w165,w21,w4,w2,w27,w216],[w209,w165,w28,w4,w2,w7,w216],[w209,w165,w247,w4,w2,w7,w27],[w209,w165,w4,w13,w2,w27,w216],[w209,w165,w4,w2,w7,w27,w231],[w209,w165,w4,w2,w7,w62,w216],[w209,w274,w4,w2,w7,w27,w68]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_2 : LevelN true stop_T 6 stop_d_6_2 := levelStep_fast (nl := 951) (nx := stop_x_5) (decHints stop_P 36 [18217869038258305855,16140353507451465485,16101263616142868017,3312734937473218610,9492794127958381504,9512740077599876063,2384549209055]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_3 : List (List Nat) := [[w209,w171,w4,w2,w202,w27,w216],[w209,w226,w4,w2,w7,w202,w27],[w209,w228,w4,w2,w7,w202,w27],[w209,w21,w4,w2,w202,w27,w216],[w209,w65,w2,w7,w27,w68,w231],[w209,w247,w4,w2,w7,w202,w27],[w209,w4,w337,w2,w7,w27,w68],[w209,w4,w13,w2,w202,w27,w216],[w209,w4,w2,w7,w202,w27,w231],[w209,w4,w2,w7,w202,w27,w254],[w209,w4,w2,w7,w202,w27,w255],[w209,w4,w2,w7,w27,w465,w216],[w209,w4,w2,w7,w27,w68,w341],[w209,w4,w2,w7,w27,w68,w268],[w209,w4,w2,w202,w27,w167,w216],[w561,w247,w4,w2,w7,w27,w68],[w561,w4,w2,w7,w27,w68,w231],[w210,w274,w4,w2,w7,w27,w68],[w210,w65,w2,w7,w27,w68,w231],[w210,w4,w337,w2,w7,w27,w68]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_3 : LevelN true stop_T 6 stop_d_6_3 := levelStep_fast (nl := 951) (nx := stop_x_5) (decHints stop_P 18 [13483209537686133775,4660437122911432843,3433634258090048]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_4 : List (List Nat) := [[w210,w4,w2,w7,w27,w68,w341],[w210,w4,w2,w7,w27,w68,w268],[w562,w21,w4,w2,w27,w68,w216],[w563,w21,w4,w2,w27,w68,w216],[w563,w4,w13,w2,w27,w68,w216],[w564,w4,w2,w7,w27,w68,w231],[w165,w267,w4,w2,w7,w27,w231],[w165,w60,w21,w4,w2,w27,w216],[w165,w60,w21,w4,w2,w68,w216],[w165,w60,w4,w13,w2,w27,w216],[w165,w60,w4,w13,w2,w68,w216],[w165,w60,w4,w2,w7,w68,w231],[w165,w226,w21,w4,w2,w27,w68],[w165,w226,w4,w13,w2,w27,w68],[w165,w226,w4,w163,w2,w7,w27],[w165,w21,w28,w4,w2,w68,w216],[w165,w21,w247,w4,w2,w27,w68],[w165,w21,w174,w2,w27,w68,w216],[w165,w21,w4,w13,w27,w68,w216],[w165,w21,w4,w163,w2,w27,w216]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_4 : LevelN true stop_T 6 stop_d_6_4 := levelStep_fast (nl := 951) (nx := stop_x_5) (decHints stop_P 51 [9303869833797447152,18253616312787874271,9430460919923568925,17330524126759352638,17991606710147455757,18131224978486450957,1008136829675823017,15056326163955408809,9155238321182340143,17298853092476252383,3148856369906435472]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_5 : List (List Nat) := [[w165,w21,w4,w2,w202,w68,w216],[w165,w21,w4,w2,w27,w68,w262],[w165,w21,w4,w2,w27,w68,w216],[w165,w21,w4,w2,w27,w68,w263],[w165,w21,w4,w2,w27,w68,w231],[w165,w21,w4,w2,w27,w68,w255],[w165,w21,w4,w2,w27,w66,w216],[w165,w21,w4,w2,w62,w68,w216],[w165,w21,w175,w2,w27,w68,w216],[w165,w3,w4,w2,w27,w68,w216],[w165,w300,w4,w2,w27,w68,w216],[w165,w22,w4,w163,w7,w27,w216],[w165,w80,w4,w13,w27,w68,w216],[w165,w240,w4,w163,w2,w7,w27],[w165,w180,w4,w13,w2,w68,w216],[w165,w243,w4,w13,w2,w27,w68],[w165,w6,w2,w7,w27,w68,w231],[w165,w6,w2,w7,w62,w68,w216],[w165,w28,w247,w4,w2,w7,w68],[w165,w28,w4,w13,w2,w68,w216]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_5 : LevelN true stop_T 6 stop_d_6_5 := levelStep_fast (nl := 951) (nx := stop_x_5) (decHints stop_P 67 [16939146583033060851,17563875751362819887,2158560570291379971,3761032703319371571,17362816884007958383,2157367016376182557,18276134142768707815,9358436173967646563,13970010820215894716,4331888629631360506,18239002156973366777,3251025876512273615,5628919021633003769,14429334065092485599,3]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_6 : List (List Nat) := [[w165,w28,w4,w163,w2,w7,w216],[w165,w28,w4,w2,w7,w68,w231],[w165,w65,w2,w7,w27,w68,w231],[w165,w65,w2,w7,w62,w68,w216],[w165,w247,w174,w2,w7,w27,w68],[w165,w247,w4,w13,w2,w27,w68],[w165,w247,w4,w163,w2,w7,w27],[w165,w247,w4,w2,w7,w202,w68],[w165,w247,w175,w2,w7,w27,w68],[w165,w324,w4,w2,w7,w27,w68],[w165,w23,w2,w7,w27,w68,w231],[w165,w23,w2,w7,w62,w68,w216],[w165,w166,w2,w7,w27,w68,w231],[w165,w166,w2,w7,w62,w68,w216],[w165,w174,w13,w2,w27,w68,w216],[w165,w174,w2,w7,w27,w68,w231],[w165,w4,w565,w2,w7,w27,w216],[w165,w4,w13,w163,w2,w27,w216],[w165,w4,w13,w163,w7,w27,w216],[w165,w4,w13,w163,w27,w68,w216]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_6 : LevelN true stop_T 6 stop_d_6_6 := levelStep_fast (nl := 951) (nx := stop_x_5) (decHints stop_P 50 [16072840057217479740,3310782205695752962,13992119783197110289,14488888971997156063,4818750464518497476,3310227514628255220,4465445332802854678,16124907527604214954,13271527958468493170,8277557007549629151,12334791700112227835,108]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_7 : List (List Nat) := [[w165,w4,w13,w163,w27,w216],[w165,w4,w13,w203,w27,w68,w216],[w165,w4,w13,w2,w202,w68,w216],[w165,w4,w13,w2,w27,w68,w262],[w165,w4,w13,w2,w27,w68,w216],[w165,w4,w13,w2,w27,w68,w263],[w165,w4,w13,w2,w27,w68,w231],[w165,w4,w13,w2,w27,w68,w252],[w165,w4,w13,w2,w27,w68,w255],[w165,w4,w13,w2,w27,w66,w216],[w165,w4,w13,w2,w62,w68,w216],[w165,w4,w13,w2,w182,w68,w216],[w165,w4,w13,w295,w27,w68,w216],[w165,w4,w163,w2,w7,w27,w231],[w165,w4,w163,w2,w7,w27,w253],[w165,w4,w163,w2,w7,w27,w255],[w165,w4,w163,w2,w7,w62,w216],[w165,w4,w2,w566,w7,w27,w216],[w165,w4,w2,w301,w27,w68,w216],[w165,w4,w2,w567,w7,w27,w216]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_7 : LevelN true stop_T 6 stop_d_6_7 := levelStep_fast (nl := 951) (nx := stop_x_5) (decHints stop_P 99 [16088256149842779261,4358443429411606434,18307115940277341277,18276697801291148545,13813348250502285101,15505329071888043058,14185846224304407519,16081179983398286321,3313527686297415859,3310624972342116108,17500737660829032216,3311187922976058872,11325983459435642664,4464055551205965583,3539738244994490352,16094525827701727085,6934972784950035842,3312032346906362847,17490577837361330536,13916090129247591716,3737710879882034679,79]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_8 : List (List Nat) := [[w165,w4,w2,w16,w27,w68,w216],[w165,w4,w2,w568,w7,w27,w216],[w165,w4,w2,w302,w27,w68,w216],[w165,w4,w2,w7,w569,w27,w216],[w165,w4,w2,w7,w202,w68,w231],[w165,w4,w2,w7,w27,w296,w216],[w165,w4,w2,w7,w27,w296,w231],[w165,w4,w2,w7,w27,w570,w216],[w165,w4,w2,w7,w27,w68,w293],[w165,w4,w2,w7,w27,w68,w285],[w165,w4,w2,w7,w27,w68,w286],[w165,w4,w2,w7,w27,w68,w536],[w165,w4,w2,w7,w27,w68,w537],[w165,w4,w2,w7,w27,w68,w231],[w165,w4,w2,w7,w27,w68,w368],[w165,w4,w2,w7,w27,w68,w252],[w165,w4,w2,w7,w465,w68,w216],[w165,w4,w2,w7,w62,w68,w231],[w165,w4,w2,w303,w27,w68,w216],[w165,w175,w13,w2,w27,w68,w216]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_8 : LevelN true stop_T 6 stop_d_6_8 := levelStep_fast (nl := 951) (nx := stop_x_5) (decHints stop_P 60 [4463077417840815600,16115660536141766539,3312876773549017939,16518631964363972520,449788495682992192,2755631501155366976,12339285064834100720,4464267226862355167,4466836216137113510,18276697364493975494,8652813437757]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_9 : List (List Nat) := [[w165,w175,w2,w7,w27,w68,w231],[w571,w4,w2,w7,w27,w68,w216],[w572,w4,w2,w7,w27,w68,w216],[w265,w21,w4,w2,w27,w68,w216],[w265,w4,w13,w2,w27,w68,w216],[w267,w4,w2,w7,w202,w27,w231],[w269,w4,w2,w202,w27,w68,w216],[w573,w4,w13,w2,w27,w68,w216],[w224,w4,w2,w27,w465,w68,w216],[w56,w21,w4,w2,w27,w68,w216],[w56,w4,w13,w2,w27,w68,w216],[w274,w21,w4,w2,w7,w27,w68],[w274,w21,w4,w2,w27,w62,w68],[w274,w21,w4,w2,w27,w68],[w274,w21,w4,w2,w27,w68,w216],[w274,w121,w4,w2,w7,w27,w68],[w274,w22,w4,w2,w7,w27,w68],[w274,w80,w4,w2,w7,w27,w68],[w274,w4,w13,w2,w7,w27,w68],[w274,w4,w13,w2,w27,w62,w68]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_9 : LevelN true stop_T 6 stop_d_6_9 := levelStep_fast (nl := 951) (nx := stop_x_5) (decHints stop_P 49 [1449594732747677444,16108863465455694303,15842102044258784978,2160824363525807962,1113530352582909814,2440886106705890807,17910719999223381196,16126362164832493524,391651393459]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_10 : List (List Nat) := [[w274,w4,w13,w2,w27,w68],[w274,w4,w13,w2,w27,w68,w216],[w274,w4,w163,w2,w7,w27,w68],[w274,w4,w2,w211,w7,w27,w68],[w274,w4,w2,w7,w14,w27,w68],[w274,w4,w2,w7,w27,w68,w79],[w274,w4,w2,w7,w27,w68,w124],[w574,w21,w4,w2,w27,w68,w216],[w574,w4,w13,w2,w27,w68,w216],[w143,w21,w28,w4,w2,w68,w216],[w143,w21,w28,w2,w27,w68,w216],[w143,w21,w65,w2,w27,w68,w216],[w143,w21,w4,w2,w27,w68,w216],[w143,w21,w4,w2,w62,w68,w216],[w143,w28,w4,w13,w2,w68,w216],[w143,w28,w13,w2,w27,w68,w216],[w143,w65,w13,w2,w27,w68,w216],[w143,w65,w2,w7,w27,w68,w255],[w143,w157,w2,w7,w27,w68,w216],[w143,w4,w13,w2,w27,w68,w216]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_10 : LevelN true stop_T 6 stop_d_6_10 := levelStep_fast (nl := 951) (nx := stop_x_5) (decHints stop_P 50 [15898515144262963423,8714672819614476540,18064850688490665103,16496790133367835636,16079009504491954655,16347790632124546337,5773038586235268601,3755427075212767455,14852301211746116063,2158071806344970975,16101534010692202703,221117154]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_11 : List (List Nat) := [[w143,w4,w13,w2,w62,w68,w216],[w575,w21,w4,w2,w27,w68,w216],[w575,w4,w13,w2,w27,w68,w216],[w280,w4,w2,w202,w27,w68,w216],[w169,w65,w2,w7,w27,w68,w231],[w170,w5,w4,w7,w27,w68,w216],[w170,w80,w4,w7,w27,w68,w216],[w170,w247,w4,w2,w7,w27,w68],[w170,w4,w163,w7,w202,w27,w216],[w170,w4,w2,w7,w27,w68,w231],[w576,w4,w2,w7,w27,w68,w216],[w31,w65,w2,w7,w27,w68,w231],[w171,w5,w4,w2,w27,w68,w216],[w171,w80,w4,w2,w27,w68,w216],[w171,w65,w4,w2,w27,w68,w216],[w171,w247,w4,w2,w7,w27,w68],[w171,w247,w4,w2,w202,w27,w68],[w171,w247,w4,w2,w27,w68],[w171,w166,w4,w2,w27,w68,w216],[w171,w4,w163,w2,w202,w27,w216]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_11 : LevelN true stop_T 6 stop_d_6_11 := levelStep_fast (nl := 951) (nx := stop_x_5) (decHints stop_P 46 [10528840067616941023,15457444551542432479,10518191946534434301,16093587961557278124,12817041189750403969,70407088336543604,6192487831256453343,16102500479849095148,16131328449831706224,1904]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_12 : List (List Nat) := [[w171,w4,w2,w25,w27,w68,w216],[w171,w4,w2,w7,w27,w68,w231],[w171,w4,w2,w202,w27,w68,w231],[w171,w4,w2,w27,w68,w216,w231],[w171,w4,w2,w27,w68,w216,w577],[w171,w4,w2,w27,w68,w231],[w578,w21,w4,w2,w27,w68,w216],[w579,w4,w2,w7,w27,w68,w216],[w580,w21,w4,w2,w27,w68,w216],[w580,w4,w13,w2,w27,w68,w216],[w60,w226,w21,w4,w2,w27,w68],[w60,w226,w4,w13,w2,w27,w68],[w60,w21,w247,w4,w2,w27,w68],[w60,w21,w4,w13,w27,w68,w216],[w60,w21,w4,w2,w202,w27,w216],[w60,w21,w4,w2,w27,w68,w216],[w60,w21,w4,w2,w27,w68,w231],[w60,w21,w4,w2,w27,w68,w255],[w60,w21,w4,w2,w68,w66,w216],[w60,w3,w4,w2,w27,w68,w216]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_12 : LevelN true stop_T 6 stop_d_6_12 := levelStep_fast (nl := 951) (nx := stop_x_5) (decHints stop_P 23 [17338640798991007223,16114441814843678533,18287745887333120803,4007983735926480725]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_13 : List (List Nat) := [[w60,w80,w4,w13,w27,w68,w216],[w60,w180,w4,w13,w2,w68,w216],[w60,w243,w4,w13,w2,w27,w68],[w60,w6,w2,w7,w27,w68,w231],[w60,w246,w4,w2,w27,w68,w216],[w60,w65,w2,w7,w27,w68,w231],[w60,w247,w4,w13,w2,w27,w68],[w60,w23,w2,w7,w27,w68,w231],[w60,w166,w2,w7,w27,w68,w231],[w60,w4,w13,w163,w27,w68,w216],[w60,w4,w13,w2,w202,w27,w216],[w60,w4,w13,w2,w27,w68,w216],[w60,w4,w13,w2,w27,w68,w231],[w60,w4,w13,w2,w27,w68,w252],[w60,w4,w13,w2,w27,w68,w255],[w60,w4,w13,w2,w182,w68,w216],[w60,w4,w13,w2,w68,w66,w216],[w60,w4,w183,w2,w27,w68,w216],[w60,w4,w2,w301,w27,w68,w216],[w60,w4,w2,w16,w27,w68,w216]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_13 : LevelN true stop_T 6 stop_d_6_13 := levelStep_fast (nl := 951) (nx := stop_x_5) (decHints stop_P 11 [1006133264277340383,3996984112290462584]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_14 : List (List Nat) := [[w60,w4,w2,w7,w581,w68,w231],[w60,w4,w2,w7,w27,w68,w285],[w60,w4,w2,w7,w27,w68,w286],[w60,w4,w2,w7,w27,w68,w536],[w60,w4,w2,w7,w27,w68,w537],[w60,w4,w2,w7,w27,w68,w287],[w60,w4,w2,w7,w27,w68,w252],[w60,w4,w2,w7,w27,w68,w253],[w60,w4,w2,w303,w27,w68,w216],[w60,w4,w2,w162,w27,w68,w216],[w60,w4,w2,w304,w27,w68,w216],[w33,w21,w4,w2,w27,w68,w216],[w33,w4,w13,w2,w27,w68,w216],[w226,w21,w28,w4,w2,w27,w68],[w226,w21,w65,w4,w2,w27,w68],[w226,w21,w4,w2,w202,w27,w68],[w226,w21,w4,w2,w27,w62,w68],[w226,w21,w4,w2,w27,w68,w61],[w226,w21,w4,w2,w27,w68,w66],[w226,w28,w4,w13,w2,w27,w68]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_14 : LevelN true stop_T 6 stop_d_6_14 := levelStep_fast (nl := 951) (nx := stop_x_5) (decHints stop_P 16 [18221809588269682930,13214088255985632029,2298012223238697140,51710]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_15 : List (List Nat) := [[w226,w65,w4,w13,w2,w27,w68],[w226,w4,w13,w2,w202,w27,w68],[w226,w4,w13,w2,w27,w62,w68],[w226,w4,w13,w2,w27,w68,w61],[w226,w4,w13,w2,w27,w68,w66],[w226,w4,w163,w2,w7,w202,w27],[w213,w65,w2,w7,w27,w68],[w213,w4,w2,w7,w202,w68],[w213,w4,w2,w7,w202,w68,w231],[w228,w21,w4,w2,w7,w27,w68],[w228,w21,w4,w2,w202,w27,w68],[w228,w21,w4,w2,w27,w68],[w228,w21,w4,w2,w27,w68,w216],[w228,w121,w4,w2,w7,w27,w68],[w228,w22,w4,w2,w7,w27,w68],[w228,w80,w4,w2,w7,w27,w68],[w228,w4,w13,w2,w7,w27,w68],[w228,w4,w13,w2,w202,w27,w68],[w228,w4,w13,w2,w27,w68],[w228,w4,w13,w2,w27,w68,w216]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_15 : LevelN true stop_T 6 stop_d_6_15 := levelStep_fast (nl := 951) (nx := stop_x_5) (decHints stop_P 83 [1008067089005998559,11464858411036647174,18185423143509233150,1012499774259009805,1081704628389545647,17450414874074015218,10015547602936049498,17559780941823344415,17379332872824431173,6850570946500157235,17523280686593310961,12187830941882764301,14483506994749714194,16874409870444329903,13897865394366647451,188002247380471]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_16 : List (List Nat) := [[w228,w4,w163,w2,w7,w202,w27],[w228,w4,w163,w2,w7,w27,w68],[w228,w4,w2,w211,w7,w27,w68],[w228,w4,w2,w7,w14,w27,w68],[w281,w4,w2,w7,w202,w27,w68],[w281,w4,w2,w7,w27,w68],[w281,w4,w2,w7,w27,w68,w216],[w281,w4,w2,w7,w27,w68,w231],[w582,w4,w2,w7,w27,w68,w216],[w583,w4,w2,w7,w27,w68,w216],[w0,w4,w2,w7,w27,w68,w263],[w0,w4,w2,w7,w27,w68,w254],[w584,w4,w2,w7,w27,w68,w216],[w585,w4,w2,w7,w27,w68,w216],[w21,w380,w4,w2,w27,w68,w216],[w21,w586,w4,w2,w27,w68,w216],[w21,w6,w2,w27,w62,w68,w216],[w21,w587,w4,w2,w27,w68,w216],[w21,w588,w4,w2,w27,w68,w216],[w21,w589,w4,w2,w27,w68,w216]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_16 : LevelN true stop_T 6 stop_d_6_16 := levelStep_fast (nl := 951) (nx := stop_x_5) (decHints stop_P 45 [2521083049855138546,16107311027197108008,1007628600210225872,6307991727115394973,1897105648963783290,6061271019677093800,7214196185621471711,8671]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_17 : List (List Nat) := [[w21,w590,w4,w2,w27,w68,w216],[w21,w28,w247,w4,w2,w27,w68],[w21,w28,w134,w4,w2,w68,w216],[w21,w28,w4,w337,w2,w27,w68],[w21,w28,w4,w13,w27,w68,w216],[w21,w28,w4,w2,w27,w68,w216],[w21,w28,w4,w2,w27,w68,w341],[w21,w28,w4,w2,w27,w68,w231],[w21,w28,w4,w2,w27,w68,w255],[w21,w28,w4,w2,w68,w66,w216],[w21,w28,w2,w27,w62,w68,w216],[w21,w314,w4,w2,w27,w68,w216],[w21,w65,w247,w4,w2,w27,w68],[w21,w65,w166,w4,w2,w27,w216],[w21,w65,w4,w13,w27,w68,w216],[w21,w65,w4,w2,w27,w68,w216],[w21,w65,w4,w2,w27,w68,w231],[w21,w65,w4,w2,w27,w68,w255],[w21,w65,w2,w7,w27,w68,w231],[w21,w65,w2,w27,w62,w68,w216]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_17 : LevelN true stop_T 6 stop_d_6_17 := levelStep_fast (nl := 951) (nx := stop_x_5) (decHints stop_P 31 [4555075321700547119,2592155643629874674,17946271735206836783,17532794478908019167,1104211418572656422,5439156]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_18 : List (List Nat) := [[w21,w65,w2,w27,w68,w61,w216],[w21,w65,w2,w27,w68,w216,w231],[w21,w65,w2,w27,w68,w231],[w21,w90,w4,w2,w27,w68,w216],[w21,w247,w4,w2,w202,w27,w68],[w21,w247,w4,w2,w27,w62,w68],[w21,w247,w4,w2,w27,w68,w61],[w21,w247,w4,w2,w27,w68,w66],[w21,w434,w4,w2,w27,w68,w216],[w21,w591,w4,w2,w27,w68,w216],[w21,w23,w2,w27,w62,w68,w216],[w21,w592,w4,w2,w27,w68,w216],[w21,w134,w4,w2,w27,w68,w216],[w21,w134,w4,w2,w62,w68,w216],[w21,w134,w2,w27,w62,w68,w216],[w21,w593,w4,w2,w27,w68,w216],[w21,w594,w4,w2,w27,w68,w216],[w21,w166,w4,w2,w27,w68,w216],[w21,w166,w4,w2,w27,w61,w216],[w21,w166,w2,w27,w62,w68,w216]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_18 : LevelN true stop_T 6 stop_d_6_18 := levelStep_fast (nl := 951) (nx := stop_x_5) (decHints stop_P 49 [1007134238379604723,18083693198236049230,17153632703354397151,16117400300363505564,17344690726685243937,4824896913562080557,3961269774741684703,18032939918161084895,6925968062313885725,4746586149074019039,16136131340896574972,3760060896]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_19 : List (List Nat) := [[w21,w166,w2,w27,w68,w61,w216],[w21,w174,w4,w2,w27,w68,w216],[w21,w174,w2,w7,w27,w68,w216],[w21,w174,w2,w27,w68,w216],[w21,w334,w4,w2,w27,w68,w216],[w21,w4,w175,w2,w27,w68,w216],[w21,w4,w595,w2,w27,w68,w216],[w21,w4,w71,w2,w27,w68,w216],[w21,w4,w37,w2,w27,w68,w216],[w21,w4,w337,w2,w7,w27,w68],[w21,w4,w337,w2,w27,w68],[w21,w4,w337,w2,w27,w68,w216],[w21,w4,w13,w202,w27,w68,w216],[w21,w4,w13,w27,w62,w68,w216],[w21,w4,w13,w27,w68,w61,w216],[w21,w4,w13,w27,w68,w66,w216],[w21,w4,w163,w2,w202,w27,w216],[w21,w4,w2,w7,w27,w68,w262],[w21,w4,w2,w7,w27,w68,w263],[w21,w4,w2,w7,w27,w68,w341]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_19 : LevelN true stop_T 6 stop_d_6_19 := levelStep_fast (nl := 951) (nx := stop_x_5) (decHints stop_P 52 [16087690861466349791,16097825974466248001,2165662367115966192,16104324673905620495,12246714411181273873,9438965238433969215,861523981150347743,18176408220028041151,17379359066388630384,9312869471191682290,18171939779269353467,210]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_20 : List (List Nat) := [[w21,w4,w2,w7,w27,w68,w254],[w21,w4,w2,w7,w27,w68,w268],[w21,w4,w2,w596,w27,w68,w216],[w21,w4,w2,w597,w27,w68,w216],[w21,w4,w2,w482,w27,w68,w216],[w21,w4,w2,w483,w27,w68,w216],[w21,w4,w2,w598,w27,w68,w216],[w21,w4,w2,w202,w27,w68,w216],[w21,w4,w2,w202,w27,w68,w231],[w21,w4,w2,w202,w27,w68,w254],[w21,w4,w2,w202,w27,w68,w255],[w21,w4,w2,w202,w27,w66,w216],[w21,w4,w2,w202,w68,w66,w216],[w21,w4,w2,w86,w27,w68,w216],[w21,w4,w2,w27,w599,w68,w216],[w21,w4,w2,w27,w204,w68,w216],[w21,w4,w2,w27,w110,w68,w216],[w21,w4,w2,w27,w465,w68,w216],[w21,w4,w2,w27,w600,w68,w216],[w21,w4,w2,w27,w601,w68,w216]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_20 : LevelN true stop_T 6 stop_d_6_20 := levelStep_fast (nl := 951) (nx := stop_x_5) (decHints stop_P 40 [368726120099675695,17501233433751576799,17696681396470247741,16078681073092124450,17435634140127677299,18263186255264904159,12745075954658893649,16115559180646292986,5827470029980914819,2975816700]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_21 : List (List Nat) := [[w21,w4,w2,w27,w62,w68,w216],[w21,w4,w2,w27,w62,w68,w231],[w21,w4,w2,w27,w62,w68,w255],[w21,w4,w2,w27,w62,w68,w268],[w21,w4,w2,w27,w602,w68,w216],[w21,w4,w2,w27,w68,w262],[w21,w4,w2,w27,w68,w262,w216],[w21,w4,w2,w27,w68,w74,w216],[w21,w4,w2,w27,w68,w603,w216],[w21,w4,w2,w27,w68,w61,w216],[w21,w4,w2,w27,w68,w61,w231],[w21,w4,w2,w27,w68,w61,w255],[w21,w4,w2,w27,w68,w604,w216],[w21,w4,w2,w27,w68,w605,w216],[w21,w4,w2,w27,w68,w66,w216],[w21,w4,w2,w27,w68,w66,w231],[w21,w4,w2,w27,w68,w66,w255],[w21,w4,w2,w27,w68,w606,w216],[w21,w4,w2,w27,w68,w76,w216],[w21,w4,w2,w27,w68,w216,w263]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_21 : LevelN true stop_T 6 stop_d_6_21 := levelStep_fast (nl := 951) (nx := stop_x_5) (decHints stop_P 22 [13766924294824069963,16071986956768054091,3593824103444315681,17883601695956470777,24333]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_22 : List (List Nat) := [[w21,w4,w2,w27,w68,w216,w607],[w21,w4,w2,w27,w68,w216,w341],[w21,w4,w2,w27,w68,w216,w608],[w21,w4,w2,w27,w68,w216,w254],[w21,w4,w2,w27,w68,w216,w268],[w21,w4,w2,w27,w68,w216,w609],[w21,w4,w2,w27,w68,w216,w610],[w21,w4,w2,w27,w68,w263],[w21,w4,w2,w27,w68,w341],[w21,w4,w2,w27,w68,w254],[w21,w4,w2,w27,w68,w268],[w21,w4,w2,w62,w68,w66,w216],[w21,w175,w2,w7,w27,w68,w216],[w21,w175,w2,w27,w68,w216],[w380,w4,w2,w7,w27,w68,w216],[w586,w4,w2,w7,w27,w68,w216],[w3,w4,w2,w202,w27,w68,w216],[w3,w4,w2,w27,w68,w66,w216],[w611,w247,w4,w2,w7,w27,w68],[w611,w4,w2,w7,w27,w68,w231]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_22 : LevelN true stop_T 6 stop_d_6_22 := levelStep_fast (nl := 951) (nx := stop_x_5) (decHints stop_P 55 [12745048535739605471,17938082833297818357,17419725107226467200,1005921146449681280,17491800576927207327,17419733134598954509,3593655841420463885,10876703066334131440,4111570541699461343,5971496518041891807,8448181244996542370]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_23 : List (List Nat) := [[w119,w65,w2,w7,w27,w68,w231],[w612,w4,w2,w7,w27,w68,w216],[w158,w65,w4,w2,w27,w68,w216],[w158,w4,w2,w27,w68,w61,w216],[w121,w65,w2,w7,w27,w68,w231],[w121,w4,w337,w2,w7,w27,w68],[w121,w4,w2,w7,w27,w465,w216],[w121,w4,w2,w7,w27,w68,w341],[w121,w4,w2,w7,w27,w68,w254],[w121,w4,w2,w7,w27,w68,w268],[w38,w4,w2,w7,w27,w68,w255],[w177,w28,w4,w2,w27,w68,w216],[w177,w4,w2,w27,w62,w68,w216],[w39,w4,w2,w7,w27,w68,w231],[w300,w4,w2,w202,w27,w68,w216],[w69,w4,w2,w7,w27,w68,w216],[w613,w4,w13,w2,w27,w68,w216],[w614,w4,w13,w2,w27,w68,w216],[w5,w4,w2,w7,w27,w68,w263],[w5,w4,w2,w7,w27,w68,w254]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_23 : LevelN true stop_T 6 stop_d_6_23 := levelStep_fast (nl := 951) (nx := stop_x_5) (decHints stop_P 26 [16102745673082875376,4106282165650455409,16092219147665048543,4466836217738951906,4467117691777185796,2218653716]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_24 : List (List Nat) := [[w5,w4,w2,w27,w167,w68,w216],[w615,w4,w2,w7,w27,w68,w216],[w616,w4,w2,w7,w27,w68,w216],[w617,w65,w13,w2,w27,w68,w216],[w22,w65,w2,w7,w27,w68,w231],[w22,w174,w2,w7,w27,w68,w216],[w22,w4,w337,w2,w7,w27,w68],[w22,w4,w163,w7,w202,w27,w216],[w22,w4,w2,w7,w27,w68,w262],[w22,w4,w2,w7,w27,w68,w263],[w22,w4,w2,w7,w27,w68,w341],[w22,w4,w2,w7,w27,w68,w254],[w22,w4,w2,w7,w27,w68,w268],[w22,w175,w2,w7,w27,w68,w216],[w618,w4,w2,w7,w27,w68,w216],[w619,w4,w2,w7,w27,w68,w216],[w620,w247,w4,w2,w7,w27,w68],[w620,w4,w2,w7,w27,w68,w231],[w146,w65,w2,w7,w27,w68,w231],[w235,w4,w163,w2,w7,w202,w216]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_24 : LevelN true stop_T 6 stop_d_6_24 := levelStep_fast (nl := 951) (nx := stop_x_5) (decHints stop_P 41 [7223198293316353525,1082362406926940801,18320594904494879738,17421524740967710640,1359913561996563757,16106882037129802767,16131944376290901043,33809939652609026]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_25 : List (List Nat) := [[w621,w4,w2,w7,w27,w68,w216],[w80,w28,w4,w13,w27,w68,w216],[w80,w65,w4,w13,w27,w68,w216],[w80,w65,w2,w7,w27,w68,w231],[w80,w157,w4,w7,w27,w68,w216],[w80,w4,w337,w2,w7,w27,w68],[w80,w4,w13,w202,w27,w68,w216],[w80,w4,w13,w27,w62,w68,w216],[w80,w4,w13,w27,w68,w61,w216],[w80,w4,w13,w27,w68,w66,w216],[w80,w4,w622,w7,w27,w68,w216],[w80,w4,w2,w7,w27,w68,w341],[w80,w4,w2,w7,w27,w68,w254],[w80,w4,w2,w7,w27,w68,w268],[w80,w4,w2,w27,w167,w68,w216],[w81,w4,w13,w27,w68,w61,w216],[w81,w4,w2,w7,w27,w68,w255],[w178,w28,w4,w7,w27,w68,w216],[w178,w4,w7,w27,w62,w68,w216],[w179,w4,w13,w27,w68,w66,w216]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_25 : LevelN true stop_T 6 stop_d_6_25 := levelStep_fast (nl := 951) (nx := stop_x_5) (decHints stop_P 56 [13546194115408427649,13545912666396221188,15851706279093206207,12321496195373588475,11546655236975558591,18189778247308309471,17360234308972779325,17443072418294744621,17949410746752279101,16111942114691987261,16500786475069996433,9]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_26 : List (List Nat) := [[w179,w4,w2,w7,w27,w68,w231],[w240,w4,w163,w2,w7,w202,w27],[w623,w4,w2,w7,w27,w68,w216],[w624,w4,w2,w7,w27,w68,w216],[w398,w4,w13,w2,w27,w68,w216],[w180,w28,w4,w13,w2,w68,w216],[w180,w65,w4,w13,w2,w68,w216],[w180,w65,w4,w2,w7,w68,w216],[w180,w4,w13,w2,w202,w68,w216],[w180,w4,w13,w2,w62,w68,w216],[w180,w4,w13,w2,w68,w61,w216],[w180,w4,w13,w2,w68,w66,w216],[w180,w4,w2,w7,w68,w61,w216],[w402,w4,w13,w2,w27,w68,w216],[w402,w4,w2,w7,w27,w68,w216],[w625,w4,w13,w2,w27,w68,w216],[w625,w4,w2,w7,w27,w68,w216],[w404,w4,w13,w2,w27,w68,w216],[w404,w4,w2,w7,w27,w68,w216],[w243,w28,w4,w13,w2,w27,w68]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_26 : LevelN true stop_T 6 stop_d_6_26 := levelStep_fast (nl := 951) (nx := stop_x_5) (decHints stop_P 57 [11664236439565229888,18348191692997201137,16130255583837120573,17963765959325874097,9194976035360148509,2879840357757431025,17492508289294057695,3312389958095272264,12138252257655447534,8348580750822691637,2161413221963944671,2365]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_27 : List (List Nat) := [[w243,w65,w4,w13,w2,w27,w68],[w243,w4,w13,w2,w202,w27,w68],[w243,w4,w13,w2,w27,w62,w68],[w243,w4,w13,w2,w27,w68,w61],[w243,w4,w13,w2,w27,w68,w66],[w6,w4,w2,w7,w27,w68,w263],[w6,w4,w2,w7,w27,w68,w254],[w6,w4,w2,w27,w167,w68,w216],[w6,w13,w2,w27,w62,w68,w216],[w6,w2,w7,w202,w27,w68,w231],[w6,w2,w7,w27,w68,w66,w231],[w6,w2,w7,w62,w68,w66,w216],[w181,w4,w2,w7,w27,w68,w216],[w626,w4,w2,w7,w27,w68,w216],[w1,w4,w2,w7,w27,w68,w263],[w1,w4,w2,w7,w27,w68,w254],[w246,w4,w2,w202,w27,w68,w216],[w627,w4,w2,w7,w27,w68,w216],[w84,w4,w2,w7,w27,w68,w216],[w589,w4,w13,w2,w27,w68,w216]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_27 : LevelN true stop_T 6 stop_d_6_27 := levelStep_fast (nl := 951) (nx := stop_x_5) (decHints stop_P 43 [15122977443699749343,18000110553209626484,16084552193253702118,12649782256781292257,11664109858227216132,16099838668379739969,4916820255774306691,6498124163695395807]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_28 : List (List Nat) := [[w590,w4,w13,w2,w27,w68,w216],[w28,w247,w4,w13,w2,w27,w68],[w28,w248,w4,w13,w27,w68,w216],[w28,w134,w4,w13,w2,w68,w216],[w28,w4,w337,w13,w2,w27,w68],[w28,w4,w13,w163,w27,w68,w216],[w28,w4,w13,w2,w27,w68,w216],[w28,w4,w13,w2,w27,w68,w341],[w28,w4,w13,w2,w27,w68,w231],[w28,w4,w13,w2,w27,w68,w252],[w28,w4,w13,w2,w27,w68,w255],[w28,w4,w13,w2,w182,w68,w216],[w28,w4,w13,w2,w68,w66,w216],[w28,w4,w13,w114,w27,w68,w216],[w28,w4,w183,w2,w27,w68,w216],[w28,w4,w186,w7,w27,w68,w216],[w28,w4,w2,w189,w27,w68,w216],[w28,w4,w2,w7,w27,w68,w252],[w28,w4,w2,w7,w27,w68,w253],[w28,w4,w2,w7,w68,w66,w231]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_28 : LevelN true stop_T 6 stop_d_6_28 := levelStep_fast (nl := 951) (nx := stop_x_5) (decHints stop_P 62 [18235883149441384339,18402516475674845485,3313258698597451309,9797881422229462969,18176441205452739295,17515589408619945943,7642033123086816813,16071708774130521055,7007024476120675603,18266488569242598905,10793208555543443757,6043711785942922207,3312426310682881523,1066]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_29 : List (List Nat) := [[w28,w4,w2,w162,w27,w68,w216],[w28,w13,w2,w27,w62,w68,w216],[w628,w4,w2,w7,w27,w68,w216],[w629,w4,w2,w7,w27,w68,w216],[w314,w4,w13,w2,w27,w68,w216],[w65,w247,w4,w13,w2,w27,w68],[w65,w166,w4,w13,w2,w27,w216],[w65,w4,w13,w163,w27,w68,w216],[w65,w4,w13,w2,w27,w68,w216],[w65,w4,w13,w2,w27,w68,w231],[w65,w4,w13,w2,w27,w68,w252],[w65,w4,w13,w2,w27,w68,w255],[w65,w4,w13,w2,w182,w68,w216],[w65,w4,w183,w2,w27,w68,w216],[w65,w4,w184,w2,w27,w68,w216],[w65,w4,w2,w188,w27,w68,w216],[w65,w4,w2,w7,w27,w160,w216],[w65,w4,w2,w7,w27,w68,w630],[w65,w4,w2,w7,w27,w68,w631],[w65,w4,w2,w7,w27,w68,w252]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_29 : LevelN true stop_T 6 stop_d_6_29 := levelStep_fast (nl := 951) (nx := stop_x_5) (decHints stop_P 24 [4567459233417688031,11597753777488197839,17812930566881606095,17799034144064065468,246978570311213]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_30 : List (List Nat) := [[w65,w4,w2,w7,w27,w68,w632],[w65,w4,w2,w7,w27,w68,w253],[w65,w4,w2,w7,w27,w68,w633],[w65,w4,w2,w7,w27,w68,w254],[w65,w4,w2,w7,w182,w68,w216],[w65,w4,w2,w192,w27,w68,w216],[w65,w4,w2,w162,w27,w68,w216],[w65,w4,w2,w27,w167,w68,w216],[w65,w13,w2,w399,w27,w68,w216],[w65,w13,w2,w7,w27,w68,w231],[w65,w13,w2,w27,w62,w68,w216],[w65,w13,w2,w27,w68,w61,w216],[w65,w13,w2,w27,w68,w216,w231],[w65,w13,w2,w27,w68,w231],[w65,w140,w2,w7,w27,w68,w231],[w65,w163,w2,w7,w27,w68,w231],[w65,w2,w32,w7,w27,w68,w231],[w65,w2,w211,w7,w27,w68,w231],[w65,w2,w7,w14,w27,w68,w231],[w65,w2,w7,w202,w27,w68,w231]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_30 : LevelN true stop_T 6 stop_d_6_30 := levelStep_fast (nl := 951) (nx := stop_x_5) (decHints stop_P 59 [16127440805957595616,12817101396560969218,2157273686697028857,16108517783939321773,11310336224610090419,1099158357581559679,18001415119455632629,17915846667152375607,16069282927718969235,801060699109590449,17470271102090412927,6889678332376239952,14]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_31 : List (List Nat) := [[w65,w2,w7,w27,w147,w68,w231],[w65,w2,w7,w27,w117,w68,w231],[w65,w2,w7,w27,w68,w79,w231],[w65,w2,w7,w27,w68,w124,w231],[w65,w2,w7,w27,w68,w66,w231],[w90,w4,w13,w2,w27,w68,w216],[w247,w4,w13,w2,w202,w27,w68],[w247,w4,w13,w2,w27,w62,w68],[w247,w4,w13,w2,w27,w68,w61],[w247,w4,w13,w2,w27,w68,w66],[w247,w4,w212,w2,w7,w27,w68],[w247,w4,w163,w2,w7,w202,w27],[w247,w4,w203,w2,w7,w27,w68],[w247,w4,w2,w295,w7,w27,w68],[w247,w4,w2,w634,w7,w27,w68],[w247,w4,w2,w635,w7,w27,w68],[w247,w4,w2,w7,w636,w27,w68],[w247,w4,w2,w7,w27,w446,w68],[w247,w4,w2,w7,w27,w167,w68],[w247,w4,w2,w202,w27,w167,w68]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_31 : LevelN true stop_T 6 stop_d_6_31 := levelStep_fast (nl := 951) (nx := stop_x_5) (decHints stop_P 49 [8083384580893663967,16070619869702812127,2159479180175996274,10511208213681266583,18171449532919463419,16140049078580802143,18406107420787323651,3313035508703015213,10461298774604111730,3126025774603965151,2158106991315669983,993977062148403815]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_32 : List (List Nat) := [[w247,w4,w2,w27,w167,w68],[w324,w4,w2,w7,w27,w68],[w637,w4,w2,w7,w27,w68,w216],[w91,w4,w2,w7,w27,w68,w216],[w434,w4,w2,w7,w27,w68,w216],[w591,w4,w2,w7,w27,w68,w216],[w93,w4,w2,w7,w27,w68,w216],[w638,w4,w2,w7,w27,w68,w216],[w639,w4,w2,w7,w27,w68,w216],[w640,w4,w2,w7,w27,w68,w216],[w196,w4,w2,w7,w27,w68,w216],[w438,w4,w2,w7,w27,w68,w216],[w95,w4,w2,w7,w27,w68,w216],[w197,w4,w2,w7,w27,w68,w216],[w440,w4,w2,w7,w27,w68,w216],[w23,w4,w2,w7,w27,w68,w263],[w23,w4,w2,w7,w27,w68,w254],[w23,w4,w2,w27,w167,w68,w216],[w23,w13,w2,w27,w62,w68,w216],[w23,w2,w7,w202,w27,w68,w231]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_32 : LevelN true stop_T 6 stop_d_6_32 := levelStep_fast (nl := 951) (nx := stop_x_5) (decHints stop_P 45 [1005292135986897631,9823527242207256405,3313208824493654751,16082726862886919988,17539258109614429522,888017861734270253,5971589753484946936,3904040759441370619,15050750262747463311,23290]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_33 : List (List Nat) := [[w23,w2,w7,w27,w68,w66,w231],[w23,w2,w7,w62,w68,w66,w216],[w157,w4,w2,w7,w27,w68,w255],[w157,w4,w7,w27,w147,w68,w216],[w157,w2,w7,w27,w68,w231],[w198,w4,w2,w7,w27,w68,w216],[w248,w4,w13,w27,w68,w216],[w248,w4,w7,w27,w68,w79,w216],[w641,w4,w2,w7,w27,w68,w216],[w24,w4,w2,w7,w27,w68,w263],[w24,w4,w2,w7,w27,w68,w254],[w642,w4,w2,w7,w27,w68,w255],[w643,w4,w2,w7,w27,w68,w216],[w644,w4,w2,w7,w27,w68,w216],[w592,w4,w13,w2,w27,w68,w216],[w134,w4,w13,w2,w27,w68,w216],[w134,w4,w13,w2,w62,w68,w216],[w134,w13,w2,w27,w62,w68,w216],[w593,w4,w13,w2,w27,w68,w216],[w594,w4,w13,w2,w27,w68,w216]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_33 : LevelN true stop_T 6 stop_d_6_33 := levelStep_fast (nl := 951) (nx := stop_x_5) (decHints stop_P 57 [7124578259578465780,134938861330776069,13796265075555053052,10762022972292509452,3313400238356976351,14554014546400567254,12111396417840537481,16077619738976142303,3313878427151236930,4818639593014484884,3169751617368524]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_34 : List (List Nat) := [[w200,w4,w2,w7,w27,w68,w216],[w201,w4,w2,w7,w27,w68,w216],[w166,w4,w13,w2,w27,w68,w216],[w166,w4,w13,w2,w27,w61,w216],[w166,w4,w2,w7,w27,w68,w254],[w166,w4,w2,w7,w27,w68,w255],[w166,w4,w2,w27,w167,w68,w216],[w166,w13,w2,w27,w62,w68,w216],[w166,w13,w2,w27,w68,w61,w216],[w166,w2,w7,w202,w27,w68,w231],[w166,w2,w7,w27,w68,w61,w255],[w166,w2,w7,w27,w68,w66,w231],[w174,w4,w13,w2,w27,w68,w216],[w174,w13,w2,w7,w27,w68,w216],[w174,w13,w2,w27,w68,w216],[w174,w2,w7,w14,w27,w68,w216],[w174,w2,w7,w27,w68,w216,w577],[w174,w2,w7,w27,w68,w216,w645],[w334,w4,w13,w2,w27,w68,w216],[w4,w175,w13,w2,w27,w68,w216]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_34 : LevelN true stop_T 6 stop_d_6_34 := levelStep_fast (nl := 951) (nx := stop_x_5) (decHints stop_P 82 [14140728278733237747,4818674777352766711,16097903524978849782,2159321947970808033,16806853834914140830,4818703433302400849,8587786085606043127,1004581542656750303,18316948457693622205,3312101617783264317,1359832198143991572,15123026173389975031,16072817073316651248,3310289624670008450,2158775492612067076,18118789909883051963,17811694691169576989,17500712167863719981,1962993924251528695,4168863532720863]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_35 : List (List Nat) := [[w4,w595,w13,w2,w27,w68,w216],[w4,w646,w2,w7,w27,w68,w255],[w4,w71,w13,w2,w27,w68,w216],[w4,w71,w2,w7,w68,w66,w216],[w4,w96,w2,w7,w27,w68,w216],[w4,w97,w2,w7,w27,w68,w216],[w4,w37,w13,w2,w27,w68,w216],[w4,w337,w13,w2,w7,w27,w68],[w4,w337,w13,w2,w27,w68],[w4,w337,w13,w2,w27,w68,w216],[w4,w337,w163,w2,w7,w27,w68],[w4,w337,w2,w211,w7,w27,w68],[w4,w337,w2,w7,w14,w27,w68],[w4,w337,w2,w7,w27,w68,w79],[w4,w337,w2,w7,w27,w68,w124],[w4,w565,w2,w7,w202,w27,w216],[w4,w100,w2,w7,w27,w68,w216],[w4,w539,w2,w7,w27,w68,w216],[w4,w13,w242,w2,w27,w68,w216],[w4,w13,w491,w2,w27,w68,w216]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_35 : LevelN true stop_T 6 stop_d_6_35 := levelStep_fast (nl := 951) (nx := stop_x_5) (decHints stop_P 44 [16084966980507775967,1966434735560502851,17955687941518639839,10583400978962374562,17911624551995792376,10583361396610883490,13969898029416259069,11736183790356100405,125976058]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_36 : List (List Nat) := [[w4,w13,w163,w2,w202,w27,w216],[w4,w13,w163,w7,w202,w27,w216],[w4,w13,w163,w202,w27,w68,w216],[w4,w13,w163,w202,w27,w216],[w4,w13,w163,w27,w62,w68,w216],[w4,w13,w163,w27,w68,w61,w216],[w4,w13,w163,w27,w68,w66,w216],[w4,w13,w203,w27,w68,w216],[w4,w13,w294,w27,w68,w61,w216],[w4,w13,w294,w27,w68,w216],[w4,w13,w187,w27,w68,w66,w216],[w4,w13,w187,w27,w68,w216],[w4,w13,w2,w400,w27,w68,w216],[w4,w13,w2,w497,w27,w68,w216],[w4,w13,w2,w7,w27,w68,w262],[w4,w13,w2,w7,w27,w68,w263],[w4,w13,w2,w7,w27,w68,w341],[w4,w13,w2,w7,w27,w68,w254],[w4,w13,w2,w7,w27,w68,w268],[w4,w13,w2,w598,w27,w68,w216]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_36 : LevelN true stop_T 6 stop_d_6_36 := levelStep_fast (nl := 951) (nx := stop_x_5) (decHints stop_P 114 [3737744964720800735,12889140277653200788,16083266836927347953,17776516399061914931,16083230708733239155,2158265319303280562,16121466865211632874,17931278589317215666,11664263790099163949,10761653534038291133,3311190205303567134,11039200738425364284,8948079424678707935,16111965348342469343,2160706976902207170,3764440564615304044,16105201226125401874,9308147716565694417,17905219147545760223,14346393345846557]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_37 : List (List Nat) := [[w4,w13,w2,w202,w27,w68,w216],[w4,w13,w2,w202,w27,w68,w231],[w4,w13,w2,w202,w27,w68,w252],[w4,w13,w2,w202,w27,w68,w254],[w4,w13,w2,w202,w27,w68,w255],[w4,w13,w2,w202,w27,w66,w216],[w4,w13,w2,w202,w182,w68,w216],[w4,w13,w2,w202,w68,w66,w216],[w4,w13,w2,w86,w27,w68,w216],[w4,w13,w2,w27,w599,w68,w216],[w4,w13,w2,w27,w110,w68,w216],[w4,w13,w2,w27,w465,w68,w216],[w4,w13,w2,w27,w600,w68,w216],[w4,w13,w2,w27,w601,w68,w216],[w4,w13,w2,w27,w62,w68,w216],[w4,w13,w2,w27,w62,w68,w231],[w4,w13,w2,w27,w62,w68,w252],[w4,w13,w2,w27,w62,w68,w255],[w4,w13,w2,w27,w62,w68,w268],[w4,w13,w2,w27,w164,w68,w216]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_37 : LevelN true stop_T 6 stop_d_6_37 := levelStep_fast (nl := 951) (nx := stop_x_5) (decHints stop_P 66 [16083197869560333279,18387618604182009731,16102765463795978463,4467519011843601074,4463963655594270616,15050848732677463976,17801108580006112753,11808293147484580653,18419711467723922161,3310233185307527485,12853272434527231983,278971780397381041,17417023065492360690,16071726328525562669,3311502384017832129,665992427419]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_38 : List (List Nat) := [[w4,w13,w2,w27,w401,w68,w216],[w4,w13,w2,w27,w68,w262],[w4,w13,w2,w27,w68,w262,w216],[w4,w13,w2,w27,w68,w74,w216],[w4,w13,w2,w27,w68,w603,w216],[w4,w13,w2,w27,w68,w61,w216],[w4,w13,w2,w27,w68,w61,w231],[w4,w13,w2,w27,w68,w61,w252],[w4,w13,w2,w27,w68,w61,w255],[w4,w13,w2,w27,w68,w647,w216],[w4,w13,w2,w27,w68,w605,w216],[w4,w13,w2,w27,w68,w66,w216],[w4,w13,w2,w27,w68,w66,w231],[w4,w13,w2,w27,w68,w66,w252],[w4,w13,w2,w27,w68,w66,w255],[w4,w13,w2,w27,w68,w76,w216],[w4,w13,w2,w27,w68,w648,w216],[w4,w13,w2,w27,w68,w216,w263],[w4,w13,w2,w27,w68,w216,w607],[w4,w13,w2,w27,w68,w216,w341]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_38 : LevelN true stop_T 6 stop_d_6_38 := levelStep_fast (nl := 951) (nx := stop_x_5) (decHints stop_P 44 [15195089206133768671,17655200172414594302,18064746576888389436,18018683552904562717,17911343035109555245,3311152163956149293,8128852389254061897,10100998515340460511,14287217119]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_39 : List (List Nat) := [[w4,w13,w2,w27,w68,w216,w608],[w4,w13,w2,w27,w68,w216,w254],[w4,w13,w2,w27,w68,w216,w268],[w4,w13,w2,w27,w68,w216,w609],[w4,w13,w2,w27,w68,w216,w610],[w4,w13,w2,w27,w68,w263],[w4,w13,w2,w27,w68,w341],[w4,w13,w2,w27,w68,w254],[w4,w13,w2,w27,w68,w268],[w4,w13,w2,w62,w182,w68,w216],[w4,w13,w2,w62,w68,w66,w216],[w4,w13,w2,w182,w68,w61,w216],[w4,w13,w2,w182,w68,w66,w216],[w4,w183,w2,w202,w27,w68,w216],[w4,w183,w2,w27,w62,w68,w216],[w4,w242,w2,w7,w27,w68,w216],[w4,w184,w2,w27,w68,w61,w216],[w4,w491,w2,w7,w27,w68,w216],[w4,w212,w2,w7,w27,w68,w231],[w4,w622,w2,w7,w27,w68,w231]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_39 : LevelN true stop_T 6 stop_d_6_39 := levelStep_fast (nl := 951) (nx := stop_x_5) (decHints stop_P 93 [14042005406370422585,3312664566485945852,2158917328018616306,12889140634072571899,17617900782631788027,17348392912776478674,12739680075710062503,4603505870423141878,15122823931980920819,3312028978006142459,17960204878208950022,279025208754626375,15933157155149716985,2159971763562132191,15194875822505779098,10344836478292325301,16111011567247099127,17303919919168976545,8334038142447509270,7718598462446007263]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_40 : List (List Nat) := [[w4,w649,w2,w7,w27,w68,w216],[w4,w163,w2,w264,w7,w27,w216],[w4,w163,w2,w7,w202,w27,w216],[w4,w163,w2,w7,w202,w27,w231],[w4,w163,w2,w7,w202,w27,w253],[w4,w163,w2,w7,w202,w27,w254],[w4,w163,w2,w7,w202,w27,w255],[w4,w163,w2,w7,w202,w258,w216],[w4,w163,w2,w7,w27,w465,w216],[w4,w163,w2,w7,w27,w68,w341],[w4,w163,w2,w7,w27,w68,w254],[w4,w163,w2,w7,w27,w68,w268],[w4,w163,w2,w202,w27,w167,w216],[w4,w163,w2,w27,w167,w68,w216],[w4,w163,w7,w202,w27,w446,w216],[w4,w203,w2,w7,w27,w68,w231],[w4,w294,w2,w7,w27,w68,w255],[w4,w186,w7,w27,w62,w68,w216],[w4,w187,w2,w7,w27,w68,w231],[w4,w187,w25,w7,w27,w68,w216]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_40 : LevelN true stop_T 6 stop_d_6_40 := levelStep_fast (nl := 951) (nx := stop_x_5) (decHints stop_P 61 [1953984974267015080,18254179021953807071,6570173836110740269,3310201230750568671,3310904249696585867,16085483445330042843,4464813117083090610,2088143963539365826,3310217417164275193,17966199079643772956,17311942053616579389,10935548766949228061]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_41 : List (List Nat) := [[w4,w2,w295,w7,w27,w68,w231],[w4,w2,w650,w7,w27,w68,w216],[w4,w2,w651,w7,w27,w68,w231],[w4,w2,w141,w7,w27,w68,w216],[w4,w2,w566,w7,w202,w27,w216],[w4,w2,w652,w7,w27,w68,w216],[w4,w2,w653,w7,w27,w68,w216],[w4,w2,w301,w202,w27,w68,w216],[w4,w2,w301,w27,w68,w66,w216],[w4,w2,w400,w7,w27,w68,w216],[w4,w2,w497,w7,w27,w68,w216],[w4,w2,w654,w7,w27,w68,w216],[w4,w2,w481,w7,w27,w68,w216],[w4,w2,w567,w7,w202,w27,w216],[w4,w2,w173,w7,w27,w68,w255],[w4,w2,w655,w7,w27,w68,w216],[w4,w2,w16,w202,w27,w68,w216],[w4,w2,w16,w27,w68,w66,w216],[w4,w2,w656,w7,w27,w68,w216],[w4,w2,w568,w7,w202,w27,w216]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_41 : LevelN true stop_T 6 stop_d_6_41 := levelStep_fast (nl := 951) (nx := stop_x_5) (decHints stop_P 36 [7052603197839630084,4218112954676036396,8348250133099348959,16374511723358319528,11834888041362715103,13200]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_42 : List (List Nat) := [[w4,w2,w657,w7,w27,w68,w216],[w4,w2,w658,w7,w27,w68,w216],[w4,w2,w25,w7,w27,w68,w263],[w4,w2,w25,w7,w27,w68,w254],[w4,w2,w25,w27,w167,w68,w216],[w4,w2,w634,w7,w27,w68,w231],[w4,w2,w659,w7,w27,w68,w231],[w4,w2,w660,w7,w27,w68,w216],[w4,w2,w188,w27,w68,w61,w216],[w4,w2,w211,w7,w27,w68,w341],[w4,w2,w211,w7,w27,w68,w254],[w4,w2,w211,w7,w27,w68,w268],[w4,w2,w635,w7,w27,w68,w231],[w4,w2,w661,w7,w27,w68,w255],[w4,w2,w189,w27,w62,w68,w216],[w4,w2,w190,w7,w27,w68,w231],[w4,w2,w302,w202,w27,w68,w216],[w4,w2,w7,w636,w27,w68,w231],[w4,w2,w7,w101,w27,w68,w216],[w4,w2,w7,w59,w27,w68,w231]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_42 : LevelN true stop_T 6 stop_d_6_42 := levelStep_fast (nl := 951) (nx := stop_x_5) (decHints stop_P 26 [11834885049218366084,16109029543455781343,17686162545043997313,16106905530656572733,2752]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_43 : List (List Nat) := [[w4,w2,w7,w597,w27,w68,w216],[w4,w2,w7,w482,w27,w68,w216],[w4,w2,w7,w483,w27,w68,w216],[w4,w2,w7,w105,w27,w68,w216],[w4,w2,w7,w662,w27,w68,w216],[w4,w2,w7,w522,w27,w68,w255],[w4,w2,w7,w663,w27,w68,w216],[w4,w2,w7,w664,w27,w68,w216],[w4,w2,w7,w665,w27,w68,w216],[w4,w2,w7,w666,w27,w68,w216],[w4,w2,w7,w26,w27,w68,w263],[w4,w2,w7,w26,w27,w68,w254],[w4,w2,w7,w569,w202,w27,w216],[w4,w2,w7,w14,w27,w68,w262],[w4,w2,w7,w14,w27,w68,w263],[w4,w2,w7,w14,w27,w68,w341],[w4,w2,w7,w14,w27,w68,w254],[w4,w2,w7,w14,w27,w68,w268],[w4,w2,w7,w667,w27,w68,w231],[w4,w2,w7,w202,w668,w27,w216]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_43 : LevelN true stop_T 6 stop_d_6_43 := levelStep_fast (nl := 951) (nx := stop_x_5) (decHints stop_P 20 [4864237188323080835,16083465047001546549,12630893346857615730,14]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_44 : List (List Nat) := [[w4,w2,w7,w202,w581,w68,w231],[w4,w2,w7,w202,w27,w284,w68],[w4,w2,w7,w202,w27,w296,w216],[w4,w2,w7,w202,w27,w296,w231],[w4,w2,w7,w202,w27,w570,w216],[w4,w2,w7,w202,w27,w68,w285],[w4,w2,w7,w202,w27,w68,w286],[w4,w2,w7,w202,w27,w68,w536],[w4,w2,w7,w202,w27,w68,w537],[w4,w2,w7,w202,w27,w68,w287],[w4,w2,w7,w202,w27,w68,w231],[w4,w2,w7,w202,w27,w68,w252],[w4,w2,w7,w202,w27,w68,w253],[w4,w2,w7,w202,w27,w68,w288],[w4,w2,w7,w202,w68,w66,w231],[w4,w2,w7,w669,w27,w68,w216],[w4,w2,w7,w670,w27,w68,w216],[w4,w2,w7,w27,w671,w68,w231],[w4,w2,w7,w27,w672,w68,w216],[w4,w2,w7,w27,w204,w68,w216]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_44 : LevelN true stop_T 6 stop_d_6_44 := levelStep_fast (nl := 951) (nx := stop_x_5) (decHints stop_P 55 [1006706253390667560,17568787923474535211,4464422789018765629,9757398193655482713,17476041853369766111,9770908980090563604,4463781540659257567,6546841820288229305,3647610]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_45 : List (List Nat) := [[w4,w2,w7,w27,w106,w68,w216],[w4,w2,w7,w27,w673,w68,w216],[w4,w2,w7,w27,w674,w68,w216],[w4,w2,w7,w27,w675,w68,w216],[w4,w2,w7,w27,w676,w68,w216],[w4,w2,w7,w27,w677,w68,w216],[w4,w2,w7,w27,w284,w68],[w4,w2,w7,w27,w678,w68,w216],[w4,w2,w7,w27,w679,w68,w216],[w4,w2,w7,w27,w465,w68,w272],[w4,w2,w7,w27,w465,w124,w216],[w4,w2,w7,w27,w680,w68,w216],[w4,w2,w7,w27,w681,w68,w216],[w4,w2,w7,w27,w682,w68,w216],[w4,w2,w7,w27,w683,w68,w216],[w4,w2,w7,w27,w62,w68,w252],[w4,w2,w7,w27,w62,w68,w253],[w4,w2,w7,w27,w164,w68,w216],[w4,w2,w7,w27,w160,w61,w216],[w4,w2,w7,w27,w684,w68,w216]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_45 : LevelN true stop_T 6 stop_d_6_45 := levelStep_fast (nl := 951) (nx := stop_x_5) (decHints stop_P 50 [16139825710003234933,18272194027338770977,9753256889065382497,2539450197598558858,2822408019]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_46 : List (List Nat) := [[w4,w2,w7,w27,w446,w68,w231],[w4,w2,w7,w27,w685,w68,w216],[w4,w2,w7,w27,w167,w68,w231],[w4,w2,w7,w27,w68,w293],[w4,w2,w7,w27,w68,w293,w216],[w4,w2,w7,w27,w68,w293,w231],[w4,w2,w7,w27,w68,w686,w216],[w4,w2,w7,w27,w68,w687,w216],[w4,w2,w7,w27,w68,w688,w255],[w4,w2,w7,w27,w68,w61,w630],[w4,w2,w7,w27,w68,w61,w631],[w4,w2,w7,w27,w68,w61,w252],[w4,w2,w7,w27,w68,w61,w632],[w4,w2,w7,w27,w68,w61,w633],[w4,w2,w7,w27,w68,w79,w341],[w4,w2,w7,w27,w68,w79,w268],[w4,w2,w7,w27,w68,w124,w341],[w4,w2,w7,w27,w68,w124,w268],[w4,w2,w7,w27,w68,w689,w231],[w4,w2,w7,w27,w68,w66,w285]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_46 : LevelN true stop_T 6 stop_d_6_46 := levelStep_fast (nl := 951) (nx := stop_x_5) (decHints stop_P 48 [8205317994046513887,16090831441224467495,3312523831760779875,16087189898569899952,10807323948906051794,2512908033234695304,16120386322117364397,16124889926039700114,16069849385506043955,708285692211]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_47 : List (List Nat) := [[w4,w2,w7,w27,w68,w66,w286],[w4,w2,w7,w27,w68,w66,w536],[w4,w2,w7,w27,w68,w66,w537],[w4,w2,w7,w27,w68,w66,w252],[w4,w2,w7,w182,w68,w61,w216],[w4,w2,w303,w202,w27,w68,w216],[w4,w2,w303,w27,w68,w66,w216],[w4,w2,w192,w27,w68,w61,w216],[w4,w2,w162,w202,w27,w68,w216],[w4,w2,w162,w27,w62,w68,w216],[w4,w2,w304,w202,w27,w68,w216],[w4,w2,w202,w27,w204,w68,w216],[w4,w2,w202,w27,w164,w68,w216],[w4,w2,w202,w27,w167,w68,w231],[w4,w2,w27,w204,w68,w216],[w4,w2,w27,w465,w279,w68,w216],[w4,w2,w27,w164,w68,w216],[w4,w2,w27,w167,w68,w216,w231],[w4,w2,w27,w167,w68,w216,w577],[w4,w2,w27,w167,w68,w231]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_47 : LevelN true stop_T 6 stop_d_6_47 := levelStep_fast (nl := 951) (nx := stop_x_5) (decHints stop_P 74 [6482323762375695865,1733311619644941279,17470553447000536031,15856600840571319720,3692387373855227381,18361106272377239436,16085465882161035581,16078940799020956531,17868381100520717808,16102688630151043389,17596653374084045090,738012622286050109,6892827368300470187,16132507364002119165,8277472020612993427,16131042237100269044,4466390504118811170,78700489]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_48 : List (List Nat) := [[w175,w13,w2,w7,w27,w68,w216],[w175,w13,w2,w27,w68,w216],[w175,w2,w7,w14,w27,w68,w216]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_48 : LevelN true stop_T 6 stop_d_6_48 := levelStep_fast (nl := 951) (nx := stop_x_5) (decHints stop_P 18 [16139786932247573471,12961337720984957619,6709786973729201653,1942375111340106719,235]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6 : List (List Nat) := (((((stop_d_6_0 ++ (stop_d_6_1 ++ stop_d_6_2)) ++ (stop_d_6_3 ++ (stop_d_6_4 ++ stop_d_6_5))) ++ ((stop_d_6_6 ++ (stop_d_6_7 ++ stop_d_6_8)) ++ (stop_d_6_9 ++ (stop_d_6_10 ++ stop_d_6_11)))) ++ (((stop_d_6_12 ++ (stop_d_6_13 ++ stop_d_6_14)) ++ (stop_d_6_15 ++ (stop_d_6_16 ++ stop_d_6_17))) ++ ((stop_d_6_18 ++ (stop_d_6_19 ++ stop_d_6_20)) ++ (stop_d_6_21 ++ (stop_d_6_22 ++ stop_d_6_23))))) ++ ((((stop_d_6_24 ++ (stop_d_6_25 ++ stop_d_6_26)) ++ (stop_d_6_27 ++ (stop_d_6_28 ++ stop_d_6_29))) ++ ((stop_d_6_30 ++ (stop_d_6_31 ++ stop_d_6_32)) ++ (stop_d_6_33 ++ (stop_d_6_34 ++ stop_d_6_35)))) ++ (((stop_d_6_36 ++ (stop_d_6_37 ++ stop_d_6_38)) ++ (stop_d_6_39 ++ (stop_d_6_40 ++ stop_d_6_41))) ++ ((stop_d_6_42 ++ (stop_d_6_43 ++ stop_d_6_44)) ++ ((stop_d_6_45 ++ stop_d_6_46) ++ (stop_d_6_47 ++ stop_d_6_48))))))
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_6_0 (LevelN_append stop_l_6_1 stop_l_6_2)) (LevelN_append stop_l_6_3 (LevelN_append stop_l_6_4 stop_l_6_5))) (LevelN_append (LevelN_append stop_l_6_6 (LevelN_append stop_l_6_7 stop_l_6_8)) (LevelN_append stop_l_6_9 (LevelN_append stop_l_6_10 stop_l_6_11)))) (LevelN_append (LevelN_append (LevelN_append stop_l_6_12 (LevelN_append stop_l_6_13 stop_l_6_14)) (LevelN_append stop_l_6_15 (LevelN_append stop_l_6_16 stop_l_6_17))) (LevelN_append (LevelN_append stop_l_6_18 (LevelN_append stop_l_6_19 stop_l_6_20)) (LevelN_append stop_l_6_21 (LevelN_append stop_l_6_22 stop_l_6_23))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_6_24 (LevelN_append stop_l_6_25 stop_l_6_26)) (LevelN_append stop_l_6_27 (LevelN_append stop_l_6_28 stop_l_6_29))) (LevelN_append (LevelN_append stop_l_6_30 (LevelN_append stop_l_6_31 stop_l_6_32)) (LevelN_append stop_l_6_33 (LevelN_append stop_l_6_34 stop_l_6_35)))) (LevelN_append (LevelN_append (LevelN_append stop_l_6_36 (LevelN_append stop_l_6_37 stop_l_6_38)) (LevelN_append stop_l_6_39 (LevelN_append stop_l_6_40 stop_l_6_41))) (LevelN_append (LevelN_append stop_l_6_42 (LevelN_append stop_l_6_43 stop_l_6_44)) (LevelN_append (LevelN_append stop_l_6_45 stop_l_6_46) (LevelN_append stop_l_6_47 stop_l_6_48))))))
def stop_x_6 := toC16 stop_d_6
set_option maxHeartbeats 0 in
theorem stop_n_6 : 963 = stop_d_6.length := by decide +kernel
def stop_d_7_0 : List (List Nat) := [[w545,w165,w4,w2,w7,w27,w68,w216],[w545,w4,w2,w7,w202,w27,w68,w216],[w546,w165,w4,w2,w7,w27,w68,w216],[w546,w4,w2,w7,w202,w27,w68,w216],[w547,w165,w4,w2,w7,w27,w68,w216],[w547,w4,w2,w7,w202,w27,w68,w216],[w550,w4,w2,w7,w202,w27,w68,w216],[w209,w28,w4,w2,w7,w27,w68,w216],[w209,w4,w2,w7,w202,w27,w216],[w209,w4,w2,w7,w27,w62,w68,w216],[w210,w28,w4,w2,w7,w27,w68,w216],[w210,w4,w2,w7,w27,w62,w68,w216],[w165,w0,w4,w2,w7,w27,w68,w216],[w165,w21,w4,w2,w7,w27,w68,w216],[w165,w21,w4,w2,w27,w68,w216],[w165,w5,w4,w2,w7,w27,w68,w216],[w165,w22,w4,w2,w7,w27,w68,w216],[w165,w6,w4,w2,w7,w27,w68,w216],[w165,w1,w4,w2,w7,w27,w68,w216],[w165,w247,w4,w2,w7,w27,w68]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 963) (nx := stop_x_6) (decHints stop_P 276 [9262360785195243528,13897979269764610033,1776738191181349248,12131573191391480140,12153148815338651128,7012912874777415442,16714592144049371441,1970595932670475766,7440192140815318607,7206761647251093750,10331362844826918752,8437253306256199162,4465045527657664735,13079876070107215273,1004619741827171604,13793669215613309515,15605500032541218172,16101764863167315806,18208284052524234608,15894110904140939017,11521630577262391423,6194625154307071473,18311615516792697311,8213193499744690021,5120022265109417948,17582929126622716127,7000194551183875613,1869520727704467119,17428804084965521395,3665674322350367219,11482473441743077395,3311680674820448116,9430303010038177875,9286156391151215148,3312631184493966407,16104159981348118328,17357706333067998850,18215195690804385805,57872]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := [[w165,w23,w4,w2,w7,w27,w68,w216],[w165,w24,w4,w2,w7,w27,w68,w216],[w165,w4,w13,w2,w7,w27,w68,w216],[w165,w4,w13,w2,w27,w68,w216],[w165,w4,w163,w2,w7,w27,w216],[w165,w4,w2,w25,w7,w27,w68,w216],[w165,w4,w2,w7,w26,w27,w68,w216],[w165,w4,w2,w7,w14,w27,w68,w216],[w165,w4,w2,w7,w27,w68,w216,w231],[w165,w4,w2,w7,w27,w68,w216,w577],[w165,w4,w2,w7,w27,w68,w216,w645],[w165,w4,w2,w7,w27,w68,w231],[w165,w4,w2,w7,w62,w68,w216],[w169,w65,w4,w2,w7,w27,w68,w216],[w169,w4,w2,w7,w27,w68,w61,w216],[w170,w4,w2,w7,w27,w68,w216],[w31,w65,w4,w2,w7,w27,w68,w216],[w31,w4,w2,w7,w27,w68,w61,w216],[w60,w0,w4,w2,w7,w27,w68,w216],[w60,w21,w4,w2,w7,w27,w68,w216]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 963) (nx := stop_x_6) (decHints stop_P 337 [761916754045316596,16089778013586120466,17375039292367444898,8125302677315943181,3312210030057890783,15180242298423402414,17781019551380518398,18099388082001071165,10909118881485406943,12890110960149082799,791384248456026102,10439251307724542943,17771188669052370426,17483219777749557205,18239551062949222157,15136435537008418793,17358800405904990717,17307165039462171197,17631348890176565113,6895569992486297401,16083220747038363127,8133354624695268179,16092792431552630264,16130836066725658467,8349488157853684418,12144590189047562740,435457124055513217,17988466747229061855,14041948945151860618,157426579668277892,18389287315287351054,7196599432454070024,3422508115006805236,16072935512880844274,11958926041021281200,6897813138639090847,3526516076690403880,5516657815263076130,1558204862710236177,17481555936950160881,16286982518714294257,7072614250149240576,6303088120127110646,12144558043135309145,17153631473061727737,16730299844227830169,6882590355417429255,15122897071023608287,236077806882]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := [[w60,w21,w4,w2,w27,w68,w216],[w60,w121,w4,w2,w7,w27,w68,w216],[w60,w5,w4,w2,w7,w27,w68,w216],[w60,w22,w4,w2,w7,w27,w68,w216],[w60,w80,w4,w2,w7,w27,w68,w216],[w60,w6,w4,w2,w7,w27,w68,w216],[w60,w1,w4,w2,w7,w27,w68,w216],[w60,w65,w4,w2,w7,w27,w68,w216],[w60,w23,w4,w2,w7,w27,w68,w216],[w60,w24,w4,w2,w7,w27,w68,w216],[w60,w166,w4,w2,w7,w27,w68,w216],[w60,w4,w13,w2,w7,w27,w68,w216],[w60,w4,w13,w2,w27,w68,w216],[w60,w4,w163,w2,w7,w27,w68,w216],[w60,w4,w2,w25,w7,w27,w68,w216],[w60,w4,w2,w211,w7,w27,w68,w216],[w60,w4,w2,w7,w26,w27,w68,w216],[w60,w4,w2,w7,w14,w27,w68,w216],[w60,w4,w2,w7,w27,w68,w231],[w0,w4,w2,w7,w202,w27,w68,w216]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 963) (nx := stop_x_6) (decHints stop_P 237 [15050837548184444405,10608554506317720570,134835260267689519,3961375329540120051,3406681755563587695,135037748810580470,3306169003672958805,3662254574794841587,17524090570378244575,1297632611373387821,17815096789257094671,1315073358273090349,17501819552988612207,1454433168570315894,1310861939573735488,2584915629776052703,17479066025362552616,18280071502576541494,4139704903330634541,16111619076043247507,17938646055226569729,17685414687901987101,17811616611063292189,18291105466736935197,10597869736534093729,9303859183318281855,2157824413481694002,17677320209523103712,2594149730878678589,7196517063117063135,9813201811863232294,8150938904271029215,1018587233171678831,6738475010265117535,101117791321585]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 : List (List Nat) := [[w0,w4,w2,w7,w27,w68,w66,w216],[w21,w28,w4,w2,w7,w27,w68,w216],[w21,w28,w4,w2,w27,w68,w216],[w21,w65,w4,w2,w7,w27,w68,w216],[w21,w65,w4,w2,w27,w68,w216],[w21,w4,w2,w7,w202,w27,w68,w216],[w21,w4,w2,w7,w27,w62,w68,w216],[w21,w4,w2,w7,w27,w68,w61,w216],[w21,w4,w2,w7,w27,w68,w66,w216],[w21,w4,w2,w202,w27,w68,w216],[w21,w4,w2,w27,w62,w68,w216],[w21,w4,w2,w27,w68,w61,w216],[w21,w4,w2,w27,w68,w66,w216],[w119,w65,w4,w2,w7,w27,w68,w216],[w119,w4,w2,w7,w27,w68,w61,w216],[w121,w28,w4,w2,w7,w27,w68,w216],[w121,w65,w4,w2,w7,w27,w68,w216],[w121,w4,w2,w7,w202,w27,w68,w216],[w121,w4,w2,w7,w27,w62,w68,w216],[w5,w4,w2,w7,w202,w27,w68,w216]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 963) (nx := stop_x_6) (decHints stop_P 350 [2788818705527956754,10511249072197217781,16094582897430756346,14967415681133771857,18433077004253868945,13831994800582912797,16123163476079943159,7778158419099120225,7358317397206236015,2159302157926973419,16101871721873536259,2158850527881916785,4114026437302357973,9358223820707593363,16115601279388360179,17469990548855182785,2250484782240623885,6277442225550269940,2157349427157529167,8464021913012663571,7196559039453011445,1007840805053257463,8466326971858904492,6293770555256428117,14114186802853574207,15644930932603633138,18429908188959502815,8727399468140453644,16093319079288229455,5545833155918688673,4746569835478114156,5115464249814687218,16091587345286275551,16129393569656951729,1004726986794203985,7502429011230551822,10984806204973412831,6697099898527806355,2158123480743016031,2157627931490418634,13970021037194207210,1008173958766129853,17706779301128335308,12427716112012015901,16112505031019459903,12862150922038647153,12484855520708140540,17302702353718304684,17657521180472471320,2881669944432331293,11128921607134895981,69702300177658771,16139526632805692975,16126015807623918897,371878975363336641,6221672165950021440,10583266478897062879,6688373131124482385,8463879011113895764,1316209975673976082,16099755001399604485,4466642704764104929,14140728966633091940,16275954137649218527,46739164155]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_4 : List (List Nat) := [[w5,w4,w2,w7,w27,w68,w66,w216],[w22,w28,w4,w2,w7,w27,w68,w216],[w22,w65,w4,w2,w7,w27,w68,w216],[w22,w4,w2,w7,w202,w27,w68,w216],[w22,w4,w2,w7,w27,w62,w68,w216],[w22,w4,w2,w7,w27,w68,w61,w216],[w22,w4,w2,w7,w27,w68,w66,w216],[w146,w65,w4,w2,w7,w27,w68,w216],[w146,w4,w2,w7,w27,w68,w61,w216],[w80,w28,w4,w2,w7,w27,w68,w216],[w80,w65,w4,w2,w7,w27,w68,w216],[w80,w4,w2,w7,w202,w27,w68,w216],[w80,w4,w2,w7,w27,w62,w68,w216],[w6,w4,w2,w7,w202,w27,w68,w216],[w6,w4,w2,w7,w27,w68,w66,w216],[w1,w4,w2,w7,w202,w27,w68,w216],[w1,w4,w2,w7,w27,w68,w66,w216],[w28,w4,w13,w2,w7,w27,w68,w216],[w28,w4,w13,w2,w27,w68,w216],[w28,w4,w163,w2,w7,w27,w68,w216]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_4 : LevelN true stop_T 7 stop_d_7_4 := levelStep_fast (nl := 963) (nx := stop_x_6) (decHints stop_P 242 [17537881664376386527,5273138090567787581,17428821677034364691,16275841859728891697,4464777079718909951,16100120140958523188,17457041978687751489,17538063682991259421,4890687353808045117,3311271869006427029,2157248608289873798,7165858121248620767,3311005148519874035,1338745563597706105,3763108508526576351,16085823089311347712,16139561841344705282,207139130712405027,17649853024882134837,882129409746645037,18096553125780726751,17369554713868984365,3310201660551215421,15194975821483604450,10655362325007248888,7146640135983948148,1748486776055363184,14042151267796875575,14231259308341719342,4818736694234595184,17699955351775809080,16114774463339291437,18100775714234680835,995645119730230317,18429537872852759263,16203703029604541229,8040891480139902450,16088034345593613818,8371621331399996962,16075090755205330591,2437255828256398147,549162274922966513]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_5 : List (List Nat) := [[w28,w4,w2,w211,w7,w27,w68,w216],[w28,w4,w2,w7,w14,w27,w68,w216],[w28,w4,w2,w7,w27,w68,w79,w216],[w28,w4,w2,w7,w27,w68,w124,w216],[w28,w4,w2,w7,w68,w66,w216],[w65,w4,w13,w2,w7,w27,w68,w216],[w65,w4,w13,w2,w27,w68,w216],[w65,w4,w140,w2,w7,w27,w68,w216],[w65,w4,w163,w2,w7,w27,w68,w216],[w65,w4,w2,w32,w7,w27,w68,w216],[w65,w4,w2,w211,w7,w27,w68,w216],[w65,w4,w2,w7,w14,w27,w68,w216],[w65,w4,w2,w7,w202,w27,w68,w216],[w65,w4,w2,w7,w27,w147,w68,w216],[w65,w4,w2,w7,w27,w117,w68,w216],[w65,w4,w2,w7,w27,w68,w255],[w65,w2,w7,w27,w68,w231],[w247,w4,w2,w7,w202,w27,w68],[w23,w4,w2,w7,w202,w27,w68,w216],[w23,w4,w2,w7,w27,w68,w66,w216]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_5 : LevelN true stop_T 7 stop_d_7_5 := levelStep_fast (nl := 963) (nx := stop_x_6) (decHints stop_P 324 [3313615644988423671,3311961980061946413,16083223583055834941,3311503481700744130,14042035721827639220,11830382082209299964,4688839586314591695,1783271718159396340,17584117239836303217,16114211482247349805,16103605234828247650,3312735726925117666,17488286434622365603,16083812177514812717,13127420905205593875,17573291856987349471,9596603302405952813,5971558731962344159,1360004821557416180,7290755100934745593,16075372231540997071,7124438621658090051,17470271372965130243,11979002597809866285,8094707903872581744,10606055385150739541,4616823218541785823,3311817944357271423,12889076744973135974,11321484670169198067,5417255652712993503,16072577270447370975,1919341635521413538,14042091734106571010,1010247836486393608,5620617540321275948,1011622047127937759,6281941431422955002,18438263914689032671,17428691927173109549,14936462435939724797,3424756565266079244,12046553352498912757,16102604940234322271,3593641632840678258,18191128695521033741,16069973829248244029,3310571097381797234,9430466280288214920,16111678199403862258,1006256410422278786,2382225111214251903,16074588684801871662,3312747801439380099,4559403281560762825,10583188841802972668,15]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_6 : List (List Nat) := [[w157,w4,w2,w7,w27,w68,w216],[w248,w4,w2,w7,w27,w68,w216],[w24,w4,w2,w7,w202,w27,w68,w216],[w24,w4,w2,w7,w27,w68,w66,w216],[w166,w4,w2,w7,w202,w27,w68,w216],[w4,w71,w2,w7,w27,w68,w216],[w4,w13,w2,w7,w202,w27,w68,w216],[w4,w13,w2,w7,w27,w62,w68,w216],[w4,w13,w2,w7,w27,w68,w61,w216],[w4,w13,w2,w7,w27,w68,w66,w216],[w4,w13,w2,w202,w27,w68,w216],[w4,w13,w2,w27,w62,w68,w216],[w4,w13,w2,w27,w68,w61,w216],[w4,w13,w2,w27,w68,w66,w216],[w4,w140,w2,w7,w27,w68,w61,w216],[w4,w622,w2,w7,w27,w68,w216],[w4,w690,w2,w7,w27,w68,w216],[w4,w163,w2,w7,w202,w27,w68,w216],[w4,w163,w2,w7,w202,w27,w216],[w4,w163,w2,w7,w27,w62,w68,w216]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_6 : LevelN true stop_T 7 stop_d_7_6 := levelStep_fast (nl := 963) (nx := stop_x_6) (decHints stop_P 514 [3752098227407566435,26473976023255619,11036684386711085791,1369147175718814431,10583290436045460849,3312837335146203302,17587003646129838426,16101815092023425341,16084938071804610978,320650514869987763,17906101169023816212,4646357992074091309,8455388698937200704,9845172529305234932,1928348903692578298,9502333628940416798,16093428332182781734,1309974676375862498,3311682282595455967,1360011487213576158,17359755828124415615,3312229379426695654,8463283424565911378,16113331906717298165,9179459135332219442,14114065993953435504,6858409467986292599,10962569767981617887,3314036759207998355,3450310046840200173,16082123367114573560,17888824720476731411,16091130542193353757,2158335688229435122,11736365433292513155,1454088182635036607,3313913613603698047,161551036622520303,2512853577567572703,17551540547858935280,16099821068157451565,2158841736564963296,15777165987242737555,17947934200854016735,15050798017635414333,13487707707154435572,10393738665275309979,2467393702507541215,2512863473172288223,1021747718170623474,5633426864649732831,9187112290320511891,2160324706628925901,11618714209694240163,17817048345273291039,18190847332306607149,17816230163749269565,8292217071494705725,18096271449155445471,17717969728005152301,5705484501972643373,1118853201797771999,1144471971943235063,10097627902319279602,17311907458245849441,1397865574450766397,207044815266292019,3987220451336330793,1047549888816386884,17375770339189562016,4464918658752346173,16099315195372763523,17519885897069100579,16137028559026922301,3313755284231287826,4463963461408382957,2015136392214011795,3737904256417783654,12461470141928119793,16069687701561906143,26192523917484851]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_7 : List (List Nat) := [[w4,w203,w2,w7,w27,w68,w216],[w4,w294,w2,w7,w27,w68,w216],[w4,w187,w2,w7,w27,w68,w216],[w4,w2,w25,w7,w202,w27,w68,w216],[w4,w2,w25,w7,w27,w68,w66,w216],[w4,w2,w32,w7,w27,w68,w61,w216],[w4,w2,w211,w7,w202,w27,w68,w216],[w4,w2,w211,w7,w27,w62,w68,w216],[w4,w2,w7,w26,w202,w27,w68,w216],[w4,w2,w7,w26,w27,w68,w66,w216],[w4,w2,w7,w14,w202,w27,w68,w216],[w4,w2,w7,w14,w27,w62,w68,w216],[w4,w2,w7,w14,w27,w68,w61,w216],[w4,w2,w7,w14,w27,w68,w66,w216],[w4,w2,w7,w202,w27,w68,w216,w231],[w4,w2,w7,w202,w27,w68,w216,w577],[w4,w2,w7,w202,w27,w68,w216,w645],[w4,w2,w7,w202,w27,w68,w231],[w4,w2,w7,w27,w465,w68,w216],[w4,w2,w7,w27,w62,w68,w79,w216]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_7 : LevelN true stop_T 7 stop_d_7_7 := levelStep_fast (nl := 963) (nx := stop_x_6) (decHints stop_P 341 [1240792249975899140,12144579144309634391,3537121319812521881,3540417912892481584,3312849013137056580,289368593477835086,6297770829742486495,2371314739376694133,2765818849187043754,1428168796957451790,8448179115830497523,16374508137811275999,4989413144423382515,810074957973713763,16128865772924925296,4465549788132224321,2314275264127885285,7279855447025597941,7166316868812474357,10506621833480467423,1727078640585143043,14114038667848660537,2159618582209564152,17997474197091066133,3578247288740380429,12138730914103762419,229119062834214225,18090716126836098052,17356655526756474636,16098396298068041200,4464408494690138195,135071765015617452,16078684043950759408,4561003929151601011,2526405307798986227,3593858337607480287,2162081089444068862,3737769136107682431,1006368441006228979,4745982540083320700,16150478850760307010,17311848650166587296,3731581883929007677,9693190372848]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_8 : List (List Nat) := [[w4,w2,w7,w27,w62,w68,w124,w216],[w4,w2,w7,w27,w147,w68,w61,w216],[w4,w2,w7,w27,w117,w68,w61,w216],[w4,w2,w7,w27,w68,w61,w255],[w4,w2,w7,w27,w68,w66,w231],[w175,w2,w7,w27,w68,w216]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_8 : LevelN true stop_T 7 stop_d_7_8 := levelStep_fast (nl := 963) (nx := stop_x_6) (decHints stop_P 118 [16101794931935534852,12961084152066566547,12474402880538611188,16084098798609081311,17573286736351876259,16069040549106004029,1288556159602392834,9852255238326583824,18321451581955452400,2323930299540433709,15221590389996515872,16078455667179052834,3413515390597145825,16581714930521453535,16126332517239176705,16228704566440164803,2162262312937856609,1992673]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := (((stop_d_7_0 ++ stop_d_7_1) ++ (stop_d_7_2 ++ stop_d_7_3)) ++ ((stop_d_7_4 ++ stop_d_7_5) ++ (stop_d_7_6 ++ (stop_d_7_7 ++ stop_d_7_8))))
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append (LevelN_append stop_l_7_0 stop_l_7_1) (LevelN_append stop_l_7_2 stop_l_7_3)) (LevelN_append (LevelN_append stop_l_7_4 stop_l_7_5) (LevelN_append stop_l_7_6 (LevelN_append stop_l_7_7 stop_l_7_8))))
def stop_x_7 := toC16 stop_d_7
set_option maxHeartbeats 0 in
theorem stop_n_7 : 166 = stop_d_7.length := by decide +kernel
def stop_d_8 : List (List Nat) := [[w165,w4,w2,w7,w27,w68,w216],[w60,w4,w2,w7,w27,w68,w216],[w28,w4,w2,w7,w27,w68,w216],[w65,w4,w2,w7,w27,w68,w216],[w4,w2,w7,w202,w27,w68,w216],[w4,w2,w7,w27,w62,w68,w216],[w4,w2,w7,w27,w68,w61,w216],[w4,w2,w7,w27,w68,w66,w216]]
set_option maxHeartbeats 0 in
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := levelStep_fast (nl := 166) (nx := stop_x_7) (decHints stop_P 687 [1459695191839478081,1519145859929019150,11608054982314962455,17788953878069376474,17446488528330501088,2234334411446636337,8962692588695733489,2442672911300698598,2442708113146678141,11467047619858014244,2369190715141203756,14132059222168840234,5697653576855517627,5696539297060091497,2426741971940499962,1306358535980261138,6995885800604526284,1014458228829983265,1519145826136298259,11640099562699427399,16436138259177900049,18252870441283422714,15121996497931060493,17460202858008878605,16171898294742574349,8104773094199019073,16433881468594311248,4485724085288438272,5120014314185440838,5827456699932733455,1006588640024815101,17902053838909564535,16097600074210400013,17295264470894774096,17402154565211580173,1006659902101235981,4684096856182022137,5400638828015645665,18041303514439401055,1017339486569598961,7737133521641261843,3149881869623873782,17429301580574839153,13902663899894736597,11608054982314700306,208397955674235162,1098385926532634596,10342797259729403313,17513939357927547419,1288159295708770281,12617666716529787170,1306341043009352663,433945413794402957,765620769253887494,11474686160069977118,6980304483090676217,2262210680714759664,2162588066305224297,16597187332890357935,7002642086758864498,4674993758792737038,17771105751341917710,17762443122091024353,15064015156784717600,3526917072294784623,10320826001091326178,7723217210122934518,3341989858690262582,6995797892340868455,3341918459958223374,174614634]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_x_8 := toC16 stop_d_8
theorem stop_n_8 : 8 = stop_d_8.length := rfl
def stop_d_9 : List (List Nat) := [[w4,w2,w7,w27,w68,w216]]
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 8) (nx := stop_x_8) (decHints stop_P 30 [955542403964359139,16501468520732339124,354247986532964537]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 10 := lowSearch stop_B stop_l_9 (by decide +kernel)

def T_raw : Nat := 9839308557422247701
def wit : Circuit := ⟨[⟨.and, [1, 2]⟩, ⟨.and, [3, 4]⟩, ⟨.and, [1, 4]⟩, ⟨.or, [0, 5]⟩, ⟨.or, [6, 7]⟩, ⟨.not, [9]⟩, ⟨.not, [10]⟩, ⟨.or, [8, 11]⟩, ⟨.and, [3, 12]⟩, ⟨.or, [0, 12]⟩, ⟨.or, [13, 14]⟩, ⟨.and, [15, 16]⟩], 17⟩
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := by decide +kernel
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 12 := ⟨wit, by simp [PEqualNP.MetaComplexity.FanInTwo, wit], by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 12 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 12) (p0 := 0) (p1 := 1) (p2 := 9) (p3 := 15) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 10; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_128003__k12

theorem PEqualNP.Outside.V_meta_128003__k12 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9839308557422247701 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9839308557422247701 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_128003__k12.upper, PEqualNP.Outside.V_meta_128003__k12.lower⟩
