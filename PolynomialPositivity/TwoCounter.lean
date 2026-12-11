module

public import PolynomialPositivity.Machine
public import Start.FsubPierce
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases

/-!
# Adapter from `third_party/lambda-computability` two-counter machines

The third-party library `third_party/lambda-computability` represents two-counter machines as lists
of instructions (`FsubGhelli.CM`, halting on any label outside the list) and proves that halting
for one fixed machine `Minsky.Universal.M_u` is undecidable
(`Minsky.Universal.cm_halts_undecidable`). This file turns any `P : CM` into a `Machine` on
`Fin (P.length + 1)` (`Machine.ofCM`), whose unique `halt` location is `Fin.last P.length`, and
shows that halting agrees (`Machine.ofCM_halts_iff`).
-/

@[expose] public section

namespace PolynomialPositivity

open FsubGhelli

namespace Machine

/-- Clamp a label `l` into `Fin (n + 1)`: every label `≥ n` maps to `Fin.last n`. -/
def clamp (n l : ℕ) : Fin (n + 1) :=
  ⟨min l n, Nat.lt_succ_of_le (min_le_right l n)⟩

theorem clamp_of_lt {n l : ℕ} (h : l < n) : (clamp n l : ℕ) = l := by
  simp [clamp, h.le]

theorem clamp_of_le {n l : ℕ} (h : n ≤ l) : clamp n l = Fin.last n := by
  ext
  simp [clamp, h]

/-- Counter index for a `Bool` flag: `true` is counter `0`, `false` is counter `1`. -/
def ctrOf (b : Bool) : Fin 2 :=
  if b then 0 else 1

/-- Convert a `CM` program `P` into a `Machine` on `Fin (P.length + 1)` whose unique `halt`
location is `Fin.last P.length`. -/
def ofCM (P : CM) : Machine (Fin (P.length + 1)) where
  instr q :=
    match P[(q : ℕ)]? with
    | some (.inc b l) => .inc (ctrOf b) (clamp P.length l)
    | some (.test b l₁ l₂) => .dec (ctrOf b) (clamp P.length l₂) (clamp P.length l₁)
    | none => .halt

/-- Convert a `CMConf` into a `Config` of `ofCM P`. -/
def ofCMConf (P : CM) (c : CMConf) : Config (Fin (P.length + 1)) :=
  ⟨clamp P.length c.pc, ![c.a, c.b]⟩

theorem ofCM_instr_inc {P : CM} {pc l : ℕ} {b : Bool} (h : P[pc]? = some (.inc b l)) :
    (ofCM P).instr (clamp P.length pc) = .inc (ctrOf b) (clamp P.length l) := by
  have hlt : pc < P.length := (List.getElem?_eq_some_iff.1 h).1
  simp [ofCM, clamp_of_lt hlt, h]

theorem ofCM_instr_test {P : CM} {pc l₁ l₂ : ℕ} {b : Bool}
    (h : P[pc]? = some (.test b l₁ l₂)) :
    (ofCM P).instr (clamp P.length pc) =
      .dec (ctrOf b) (clamp P.length l₂) (clamp P.length l₁) := by
  have hlt : pc < P.length := (List.getElem?_eq_some_iff.1 h).1
  simp [ofCM, clamp_of_lt hlt, h]

theorem ofCM_instr_last (P : CM) : (ofCM P).instr (Fin.last P.length) = .halt := by
  simp [ofCM]

/-- `Fin.last P.length` is the unique `halt` location of `ofCM P`. -/
theorem ofCM_instr_eq_halt_iff (P : CM) (q : Fin (P.length + 1)) :
    (ofCM P).instr q = .halt ↔ q = Fin.last P.length := by
  constructor
  · intro h
    by_contra hq
    have hlt : (q : ℕ) < P.length := Fin.val_lt_last hq
    have hget : P[(q : ℕ)]? = some P[(q : ℕ)] := List.getElem?_eq_getElem hlt
    cases hi : P[(q : ℕ)] <;> simp [ofCM, hget, hi] at h
  · rintro rfl
    exact ofCM_instr_last P

theorem update_zero (a b v : ℕ) : Function.update ![a, b] 0 v = ![v, b] := by
  ext i
  fin_cases i <;> simp

theorem update_one (a b v : ℕ) : Function.update ![a, b] 1 v = ![a, v] := by
  ext i
  fin_cases i <;> simp

/-- Every step of `P` corresponds to a step of `ofCM P`. -/
theorem ofCM_step {P : CM} {c c' : CMConf} (h : CM.Step P c c') :
    (ofCM P).step (ofCMConf P c) = ofCMConf P c' := by
  cases h with
  | incA h => simp [Machine.step, ofCMConf, ofCM_instr_inc h, ctrOf, update_zero]
  | incB h => simp [Machine.step, ofCMConf, ofCM_instr_inc h, ctrOf, update_one]
  | zeroA h ha => simp [Machine.step, ofCMConf, ofCM_instr_test h, ctrOf, ha]
  | decA h ha => simp [Machine.step, ofCMConf, ofCM_instr_test h, ctrOf, ha, update_zero]
  | zeroB h hb => simp [Machine.step, ofCMConf, ofCM_instr_test h, ctrOf, hb]
  | decB h hb => simp [Machine.step, ofCMConf, ofCM_instr_test h, ctrOf, hb, update_one]

/-- At any label outside `P`, `ofCM P` stays fixed. -/
theorem ofCM_step_of_le {P : CM} {c : CMConf} (h : P.length ≤ c.pc) :
    (ofCM P).step (ofCMConf P c) = ofCMConf P c := by
  simp [Machine.step, ofCMConf, clamp_of_le h, ofCM_instr_last]

/-- `ofCM P` halts from `(0; v_0, v_1)` iff `P` halts from `(v_0, v_1)`. -/
theorem ofCM_halts_iff (P : CM) (v0 v1 : ℕ) :
    (ofCM P).Halts ⟨0, ![v0, v1]⟩ ↔ CM.Halts P v0 v1 := by
  have h0 : (⟨0, ![v0, v1]⟩ : Config (Fin (P.length + 1))) = ofCMConf P ⟨0, v0, v1⟩ := by
    simp [ofCMConf, clamp]
  rw [h0]
  constructor
  · rintro ⟨n, hn⟩
    have key : ∀ n, ∃ c, Relation.ReflTransGen (CM.Step P) ⟨0, v0, v1⟩ c ∧
        (ofCM P).run (ofCMConf P ⟨0, v0, v1⟩) n = ofCMConf P c := by
      intro n
      induction n with
      | zero => exact ⟨_, Relation.ReflTransGen.refl, rfl⟩
      | succ n ih =>
        obtain ⟨c, hc, hrun⟩ := ih
        rw [Machine.run_succ, hrun]
        by_cases hlt : c.pc < P.length
        · obtain ⟨c', hs⟩ := FsubPierce.progress hlt
          exact ⟨c', hc.tail hs, ofCM_step hs⟩
        · exact ⟨c, hc, ofCM_step_of_le (not_lt.mp hlt)⟩
    obtain ⟨c, hc, hrun⟩ := key n
    refine ⟨c, hc, ?_⟩
    rw [hrun] at hn
    by_contra hlt
    have hv := congrArg Fin.val ((ofCM_instr_eq_halt_iff P _).1 hn)
    rw [show (ofCMConf P c).loc = clamp P.length c.pc from rfl,
      clamp_of_lt (not_le.mp hlt), Fin.val_last] at hv
    omega
  · rintro ⟨c, hc, hle⟩
    have key : ∀ c, Relation.ReflTransGen (CM.Step P) ⟨0, v0, v1⟩ c →
        ∃ n, (ofCM P).run (ofCMConf P ⟨0, v0, v1⟩) n = ofCMConf P c := by
      intro c hc
      induction hc with
      | refl => exact ⟨0, rfl⟩
      | tail _ hs ih =>
        obtain ⟨n, hn⟩ := ih
        exact ⟨n + 1, by rw [Machine.run_succ, hn, ofCM_step hs]⟩
    obtain ⟨n, hn⟩ := key c hc
    refine ⟨n, ?_⟩
    rw [hn, show (ofCMConf P c).loc = clamp P.length c.pc from rfl, clamp_of_le hle]
    exact ofCM_instr_last P

end Machine

end PolynomialPositivity
