module

public import Mathlib.Data.Fintype.Sum
public import Mathlib.Tactic.DeriveFintype

/-!
# Two-counter machines and normal-form counter programs

This file formalizes Section 3.1 of the paper:

* `Machine Q`: a two-counter (Minsky) machine with locations `Q` and instructions `inc`, `dec`,
  `halt`, running on configurations `(q; v_0, v_1)` (`Config Q`).
* `Prog Λ`: a counter program with instructions `add`, `sub`, `nop`, `test`, and its normal form
  `Prog.NF` (the two targets of every `test` are distinct `nop` locations).
* `Machine.compile`: compiles any `Machine Q` into a normal-form counter program on `Loc Q` by
  splitting each `dec` at `q` into `main q` (`test`), `zero q` (`nop`), `pos q` (`nop`), and
  `neg q` (`sub`), while `halt` becomes `nop (main q)`.
-/

@[expose] public section

namespace PolynomialPositivity

/-- A configuration `(q; v_0, v_1)`: the current location and the values of the two counters. -/
@[ext]
structure Config (Q : Type) where
  /-- the current location -/
  loc : Q
  /-- the counter values `v_r` (`r : Fin 2`) -/
  val : Fin 2 → ℕ

/-! ## Two-counter machines -/

/-- The instructions of a two-counter machine with locations `Q`. -/
inductive Instr (Q : Type) where
  /-- increment `v_r` and go to `next` -/
  | inc (r : Fin 2) (next : Q)
  /-- if `v_r = 0` go to `zero`, else decrement `v_r` and go to `next` -/
  | dec (r : Fin 2) (next zero : Q)
  /-- halt -/
  | halt
  deriving DecidableEq

/-- A two-counter machine: one instruction at every location. -/
structure Machine (Q : Type) where
  /-- the instruction at a location -/
  instr : Q → Instr Q

namespace Machine

variable {Q : Type}

/-- One step of a two-counter machine. At a `halt` location the configuration stays fixed. -/
def step (M : Machine Q) (c : Config Q) : Config Q :=
  match M.instr c.loc with
  | .inc r next => ⟨next, Function.update c.val r (c.val r + 1)⟩
  | .dec r next zero =>
      if c.val r = 0 then ⟨zero, c.val⟩ else ⟨next, Function.update c.val r (c.val r - 1)⟩
  | .halt => c

/-- The configuration after `n` steps. -/
def run (M : Machine Q) (c : Config Q) (n : ℕ) : Config Q :=
  M.step^[n] c

/-- The machine halts from `c` if its run reaches a `halt` location. -/
def Halts (M : Machine Q) (c : Config Q) : Prop :=
  ∃ n, M.instr (M.run c n).loc = .halt

@[simp] theorem run_zero (M : Machine Q) (c : Config Q) : M.run c 0 = c := rfl

theorem run_succ (M : Machine Q) (c : Config Q) (n : ℕ) :
    M.run c (n + 1) = M.step (M.run c n) :=
  Function.iterate_succ_apply' _ _ _

end Machine

/-! ## Counter programs (Section 3.1) -/

/-- The instructions of a counter program with locations `Λ`. -/
inductive PInstr (Λ : Type) where
  /-- increment `v_r` and go to `next` -/
  | add (r : Fin 2) (next : Λ)
  /-- decrement `v_r` and go to `next` (executed only when `v_r ≥ 1`) -/
  | sub (r : Fin 2) (next : Λ)
  /-- go to `next` -/
  | nop (next : Λ)
  /-- go to `zero` if `v_r = 0`, else to `pos` -/
  | test (r : Fin 2) (zero pos : Λ)
  deriving DecidableEq

/-- A counter program: one instruction at every location. -/
structure Prog (Λ : Type) where
  /-- the instruction at a location -/
  instr : Λ → PInstr Λ

namespace Prog

variable {Λ : Type}

/-- One step of a counter program. -/
def step (P : Prog Λ) (c : Config Λ) : Config Λ :=
  match P.instr c.loc with
  | .add r next => ⟨next, Function.update c.val r (c.val r + 1)⟩
  | .sub r next => ⟨next, Function.update c.val r (c.val r - 1)⟩
  | .nop next => ⟨next, c.val⟩
  | .test r zero pos => ⟨if c.val r = 0 then zero else pos, c.val⟩

/-- The configuration after `n` steps. -/
def run (P : Prog Λ) (c : Config Λ) (n : ℕ) : Config Λ :=
  P.step^[n] c

@[simp] theorem run_zero (P : Prog Λ) (c : Config Λ) : P.run c 0 = c := rfl

theorem run_succ (P : Prog Λ) (c : Config Λ) (n : ℕ) :
    P.run c (n + 1) = P.step (P.run c n) :=
  Function.iterate_succ_apply' _ _ _

theorem run_add (P : Prog Λ) (c : Config Λ) (m n : ℕ) :
    P.run c (m + n) = P.run (P.run c n) m :=
  Function.iterate_add_apply _ _ _ _

/-- `p` is one of the two targets `q_0, q_+` of some `test` instruction. -/
def IsTestTarget (P : Prog Λ) (p : Λ) : Prop :=
  ∃ q r q0 q1, P.instr q = .test r q0 q1 ∧ (p = q0 ∨ p = q1)

/-- Assumption (i) of Section 3.1: the two targets of every `test` are distinct `nop` locations. -/
def NF (P : Prog Λ) : Prop :=
  ∀ q r q0 q1, P.instr q = .test r q0 q1 →
    q0 ≠ q1 ∧ (∃ p, P.instr q0 = .nop p) ∧ (∃ p, P.instr q1 = .nop p)

theorem NF.nop_of_isTestTarget {P : Prog Λ} (hP : P.NF) {p : Λ} (hp : P.IsTestTarget p) :
    ∃ q, P.instr p = .nop q := by
  obtain ⟨s, r, q0, q1, hs, h | h⟩ := hp
  · exact h ▸ (hP s r q0 q1 hs).2.1
  · exact h ▸ (hP s r q0 q1 hs).2.2

end Prog

/-! ## Compiling a two-counter machine to a normal-form counter program -/

/-- The locations of the compiled program: each machine location `q` yields `main q` and the three
auxiliary locations `zero q` (`q_0`), `pos q` (`q_+`), `neg q` (`q_-`). -/
inductive Loc (Q : Type) where
  /-- the machine location `q` -/
  | main (q : Q)
  /-- zero branch `q_0` of a `dec` at `q` -/
  | zero (q : Q)
  /-- positive branch `q_+` of a `dec` at `q` -/
  | pos (q : Q)
  /-- decrement location `q_-` after `pos q` -/
  | neg (q : Q)
  deriving DecidableEq, Fintype

namespace Machine

variable {Q : Type}

/-- Compiling a two-counter machine into a normal-form counter program (Section 3.1). -/
def compile (M : Machine Q) : Prog (Loc Q) where
  instr
    | .main q =>
      match M.instr q with
      | .inc r next => .add r (.main next)
      | .dec r _ _ => .test r (.zero q) (.pos q)
      | .halt => .nop (.main q)
    | .zero q =>
      match M.instr q with
      | .dec _ _ zero => .nop (.main zero)
      | _ => .nop (.zero q)
    | .pos q => .nop (.neg q)
    | .neg q =>
      match M.instr q with
      | .dec r next _ => .sub r (.main next)
      | _ => .nop (.neg q)

/-- Embedding a machine configuration into the compiled program at `main c.loc`. -/
def embed (c : Config Q) : Config (Loc Q) :=
  ⟨.main c.loc, c.val⟩

theorem compile_NF (M : Machine Q) : M.compile.NF := by
  intro q r q0 q1 hq
  cases q with
  | main q =>
    cases hi : M.instr q with
    | inc _ _ | halt => simp [compile, hi] at hq
    | dec _ _ _ =>
      simp only [compile, hi, PInstr.test.injEq] at hq
      obtain ⟨-, rfl, rfl⟩ := hq
      simp [compile, hi]
  | zero q | neg q => cases hi : M.instr q <;> simp [compile, hi] at hq
  | pos q => simp [compile] at hq

theorem not_isTestTarget_main (M : Machine Q) (q : Q) : ¬ M.compile.IsTestTarget (.main q) := by
  rintro ⟨s, r, q0, q1, hs, h⟩
  cases s with
  | main q' =>
    cases hi : M.instr q' with
    | inc _ _ | halt => simp [compile, hi] at hs
    | dec _ _ _ =>
      simp only [compile, hi, PInstr.test.injEq] at hs
      obtain ⟨-, rfl, rfl⟩ := hs
      simp at h
  | zero q' | neg q' => cases hi : M.instr q' <;> simp [compile, hi] at hs
  | pos q' => simp [compile] at hs

/-- Simulation relation: `pc` is an intermediate configuration of `M.compile` during the step of
`M` from `c`. -/
def Rel (M : Machine Q) (pc : Config (Loc Q)) (c : Config Q) : Prop :=
  pc.val = c.val ∧
    (pc.loc = .main c.loc ∨
      ∃ r next zero, M.instr c.loc = .dec r next zero ∧
        ((pc.loc = .zero c.loc ∧ c.val r = 0) ∨
          ((pc.loc = .pos c.loc ∨ pc.loc = .neg c.loc) ∧ c.val r ≠ 0)))

theorem rel_step (M : Machine Q) {pc : Config (Loc Q)} {c : Config Q} (h : M.Rel pc c) :
    M.Rel (M.compile.step pc) c ∨ M.Rel (M.compile.step pc) (M.step c) := by
  obtain ⟨ploc, pval⟩ := pc
  obtain ⟨q, val⟩ := c
  obtain ⟨hval, hloc⟩ := h
  simp only at hval hloc
  subst hval
  rcases hloc with rfl | ⟨r, next, zero, hq, ⟨rfl, h0⟩ | ⟨rfl | rfl, h0⟩⟩
  · cases hq : M.instr q with
    | inc r next => right; simp [Rel, Prog.step, Machine.step, compile, hq]
    | dec r next zero =>
      left
      by_cases h0 : pval r = 0 <;> simp [Rel, Prog.step, compile, hq, h0]
    | halt => left; simp [Rel, Prog.step, compile, hq]
  · right; simp [Rel, Prog.step, Machine.step, compile, hq, h0]
  · left; simp [Rel, Prog.step, compile, hq, h0]
  · right; simp [Rel, Prog.step, Machine.step, compile, hq, h0]

theorem exists_rel (M : Machine Q) (c : Config Q) (k : ℕ) :
    ∃ n, M.Rel (M.compile.run (embed c) k) (M.run c n) := by
  induction k with
  | zero => exact ⟨0, rfl, Or.inl rfl⟩
  | succ k ih =>
    obtain ⟨n, hn⟩ := ih
    rw [Prog.run_succ]
    rcases M.rel_step hn with h | h
    · exact ⟨n, h⟩
    · exact ⟨n + 1, by rw [Machine.run_succ]; exact h⟩

/-- One step of `M` is simulated by 0, 1, 2, or 3 steps of `M.compile`. -/
theorem exists_run_eq_embed_step (M : Machine Q) (c : Config Q) :
    ∃ j, M.compile.run (embed c) j = embed (M.step c) := by
  obtain ⟨q, val⟩ := c
  cases hq : M.instr q with
  | inc r next => exact ⟨1, by simp [Prog.run, Prog.step, Machine.step, compile, embed, hq]⟩
  | dec r next zero =>
    by_cases h0 : val r = 0
    · exact ⟨2, by simp [Prog.run, Prog.step, Machine.step, compile, embed, hq, h0]⟩
    · exact ⟨3, by simp [Prog.run, Prog.step, Machine.step, compile, embed, hq, h0]⟩
  | halt => exact ⟨0, by simp [Machine.step, embed, hq]⟩

theorem exists_run_eq_embed (M : Machine Q) (c : Config Q) (n : ℕ) :
    ∃ k, M.compile.run (embed c) k = embed (M.run c n) := by
  induction n with
  | zero => exact ⟨0, rfl⟩
  | succ n ih =>
    obtain ⟨k, hk⟩ := ih
    obtain ⟨j, hj⟩ := M.exists_run_eq_embed_step (M.run c n)
    exact ⟨j + k, by rw [Prog.run_add, hk, hj, Machine.run_succ]⟩

/-- The compiled program reaches `main q` iff the machine reaches `q`. -/
theorem reaches_main_iff (M : Machine Q) (c : Config Q) (q : Q) :
    (∃ k, (M.compile.run (embed c) k).loc = .main q) ↔ ∃ n, (M.run c n).loc = q := by
  constructor
  · rintro ⟨k, hk⟩
    obtain ⟨n, hn⟩ := M.exists_rel c k
    refine ⟨n, ?_⟩
    obtain ⟨-, h | ⟨r, next, zero, -, ⟨h, -⟩ | ⟨h | h, -⟩⟩⟩ := hn <;> rw [hk] at h <;>
      simp at h
    exact h.symm
  · rintro ⟨n, hn⟩
    obtain ⟨k, hk⟩ := M.exists_run_eq_embed c n
    exact ⟨k, by rw [hk, embed, hn]⟩

/-- Assumption (iii) of Section 3.1: `M.compile` never executes `sub r` when `v_r = 0`. -/
theorem safe (M : Machine Q) (c : Config Q) (k : ℕ) {r : Fin 2} {next : Loc Q}
    (h : M.compile.instr (M.compile.run (embed c) k).loc = .sub r next) :
    1 ≤ (M.compile.run (embed c) k).val r := by
  obtain ⟨n, hn⟩ := M.exists_rel c k
  generalize M.compile.run (embed c) k = pc at h hn
  generalize M.run c n = c' at hn
  obtain ⟨ploc, pval⟩ := pc
  obtain ⟨q, val⟩ := c'
  obtain ⟨hval, hloc⟩ := hn
  simp only at hval hloc h
  subst hval
  rcases hloc with rfl | ⟨r', next', zero', hq, ⟨rfl, h0⟩ | ⟨rfl | rfl, h0⟩⟩
  · cases hq : M.instr q <;> simp [compile, hq] at h
  · simp [compile, hq] at h
  · simp [compile] at h
  · simp only [compile, hq, PInstr.sub.injEq] at h
    obtain ⟨rfl, -⟩ := h
    exact Nat.one_le_iff_ne_zero.mpr h0

/-- Once `M.compile` reaches `main h` for a `halt` location `h`, it stays there forever. -/
theorem compile_run_halt (M : Machine Q) (c : Config Q) {h : Q} (hh : M.instr h = .halt)
    {k : ℕ} (hk : (M.compile.run (embed c) k).loc = .main h) (j : ℕ) :
    (M.compile.run (embed c) (k + j)).loc = .main h := by
  induction j with
  | zero => exact hk
  | succ j ih =>
    have hins : M.compile.instr (M.compile.run (embed c) (k + j)).loc = .nop (.main h) := by
      rw [ih]
      simp [compile, hh]
    rw [← Nat.add_assoc, Prog.run_succ]
    simp [Prog.step, hins]

end Machine

end PolynomialPositivity
