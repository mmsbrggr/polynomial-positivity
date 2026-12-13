module

public import PolynomialPositivity.MaxPlusMachine

/-!
# The main theorem: a polynomial map simulates a two-counter machine

For a two-counter machine `M` with locations `Q` and a configuration `c`, this file constructs
the lifted polynomial map `M.poly` of total degree at most `12` with coefficients in `{0, 1, 2}`
and the strictly positive integer start point `Machine.start c`, and proves the main theorem of
the paper:

* `Machine.poly_totalDegree_le`, `Machine.exists_poly_totalDegree_eq`, `Machine.poly_coeff_mem`,
  `Machine.start_pos`;
* `Machine.halts_iff`: `M` halts from `c` iff `Z(n) < T_h(n)` for some `n`;
* `Machine.orbit_ne`: `Z(n) ≠ T_q(n)` for all `n`;
* `Machine.halts_iff_eventually`: `M` halts from `c` iff `Z(n) < T_h(n)` for all large `n`.
-/

@[expose] public section

namespace PolynomialPositivity

namespace Machine

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- The polynomial map `G` of a two-counter machine `M` (main theorem): the lift of the max-plus map
of `M.compile`, on `Option (Var (Loc Q))` (`none` is the unit `b`). -/
noncomputable def poly (M : Machine Q) (w : Option (Var (Loc Q))) :
    MvPolynomial (Option (Var (Loc Q))) ℤ :=
  M.compile.poly w

/-- Every coordinate of `M.poly` has total degree at most `12` (main theorem). -/
theorem poly_totalDegree_le (M : Machine Q) (w : Option (Var (Loc Q))) :
    (M.poly w).totalDegree ≤ 12 :=
  M.compile.poly_totalDegree_le w

/-- For any location `q`, the coordinate `T_{q_-}` of `M.poly` has total degree `12`. -/
theorem poly_totalDegree_neg (M : Machine Q) (q : Q) :
    (M.poly (some (.T (.neg q)))).totalDegree = 12 := by
  refine le_antisymm (M.poly_totalDegree_le _) ?_
  have ht : (⟨3, [.Z, .T (.pos q), .T (.pos q)]⟩ : MaxPlus.Term (Var (Loc Q))) ∈
      M.compile.maxPlusMap.terms (.T (.neg q)) := by
    simp only [Prog.maxPlusMap, Finset.mem_filterMap, Finset.mem_univ, true_and]
    exact ⟨.pos q, by simp [Prog.incomingTerm, compile]⟩
  exact M.compile.maxPlusMap.le_poly_totalDegree ht

/-- When `Q` is nonempty, some coordinate of `M.poly` has total degree exactly `12`. Together with
`Machine.poly_totalDegree_le`, the polynomial map of the main theorem has total degree `12`. -/
theorem exists_poly_totalDegree_eq (M : Machine Q) [Nonempty Q] :
    ∃ w : Option (Var (Loc Q)), (M.poly w).totalDegree = 12 :=
  let ⟨q⟩ := ‹Nonempty Q›
  ⟨some (.T (.neg q)), M.poly_totalDegree_neg q⟩

/-- Every coefficient of every coordinate of `M.poly` lies in `{0, 1, 2}` (main theorem). -/
theorem poly_coeff_mem (M : Machine Q) (w : Option (Var (Loc Q)))
    (d : Option (Var (Loc Q)) →₀ ℕ) :
    (M.poly w).coeff d ∈ ({0, 1, 2} : Set ℤ) :=
  M.compile.poly_coeff_mem w d

/-- The positive integer start point `X(0)` for configuration `c` (main theorem). It depends only on
`c`, not on the instructions of `M`. -/
def start (c : Config Q) (w : Option (Var (Loc Q))) : ℤ :=
  (Prog.startNat (embed c) w : ℕ)

/-- Every coordinate of `Machine.start c` is a strictly positive integer (main theorem). -/
theorem start_pos (c : Config Q) (w : Option (Var (Loc Q))) : 0 < start c w := by
  have hB : 0 < Prog.base (Loc Q) := lt_of_lt_of_le (by norm_num) Prog.two_le_base
  cases w with
  | none => simp only [start, Prog.startNat]; exact_mod_cast hB
  | some v =>
    cases v with
    | Z | C _ => simp only [start, Prog.startNat]; exact_mod_cast pow_pos hB _
    | T q => simp only [start, Prog.startNat]; split_ifs <;> exact_mod_cast pow_pos hB _

/-- The orbit `X(n) = G^n(X(0))` of `Machine.start c` under `M.poly`. -/
noncomputable def orbit (M : Machine Q) (c : Config Q) (n : ℕ) : Option (Var (Loc Q)) → ℤ :=
  polyOrbit M.poly (start c) n

theorem orbit_eq (M : Machine Q) (c : Config Q) (n : ℕ) (w : Option (Var (Loc Q))) :
    M.orbit c n w =
      (((M.compile.maxPlusMap.lift)^[n] (Prog.startNat (embed c)) w : ℕ) : ℤ) :=
  Prog.polyOrbit_poly_natCast M.compile (Prog.startNat (embed c)) n w

/-- Step-by-step simulation: `M.compile` is at `main q` after `n` steps iff `Z(n) < T_q(n)`. -/
theorem compile_loc_eq_iff (M : Machine Q) (c : Config Q) (n : ℕ) (q : Q) :
    (M.compile.run (embed c) n).loc = .main q ↔
      M.orbit c n (some .Z) < M.orbit c n (some (.T (.main q))) := by
  rw [orbit_eq, orbit_eq, Nat.cast_lt]
  exact Prog.loc_eq_iff M.compile_NF (embed c) (fun n _ _ h => M.safe c n h) n
    (M.not_isTestTarget_main q)

/-- **Main theorem (separation):** `Z(n) ≠ T_q(n)` at every step `n` of the orbit. -/
theorem orbit_ne (M : Machine Q) (c : Config Q) (n : ℕ) (q : Q) :
    M.orbit c n (some .Z) ≠ M.orbit c n (some (.T (.main q))) := by
  rw [orbit_eq, orbit_eq, Ne, Nat.cast_inj]
  exact Prog.Z_ne_T M.compile_NF (embed c) (fun n _ _ h => M.safe c n h) n
    (M.not_isTestTarget_main q)

/-- Reachability: `M` reaches `q` from `c` iff `Z(n) < T_q(n)` for some `n`. -/
theorem reaches_iff (M : Machine Q) (c : Config Q) (q : Q) :
    (∃ n, (M.run c n).loc = q) ↔
      ∃ n, M.orbit c n (some .Z) < M.orbit c n (some (.T (.main q))) := by
  rw [← M.reaches_main_iff c q]
  exact exists_congr fun n => M.compile_loc_eq_iff c n q

/-- **Main theorem:** if `h` is the unique `halt` location of `M`, then `M` halts
from `c` iff `Z(n) < T_h(n)` for some `n`. -/
theorem halts_iff (M : Machine Q) (c : Config Q) {h : Q}
    (hh : ∀ q, M.instr q = .halt ↔ q = h) :
    M.Halts c ↔ ∃ n, M.orbit c n (some .Z) < M.orbit c n (some (.T (.main h))) := by
  rw [← M.reaches_iff c h]
  exact exists_congr fun n => hh _

/-- **Main theorem (eventual form):** `M` halts from `c` iff `Z(n) < T_h(n)` for all sufficiently
large `n`. -/
theorem halts_iff_eventually (M : Machine Q) (c : Config Q) {h : Q}
    (hh : ∀ q, M.instr q = .halt ↔ q = h) :
    M.Halts c ↔
      ∃ N, ∀ n, N ≤ n → M.orbit c n (some .Z) < M.orbit c n (some (.T (.main h))) := by
  constructor
  · intro hH
    obtain ⟨n, hn⟩ : ∃ n, (M.run c n).loc = h := by
      obtain ⟨n, hn⟩ := hH
      exact ⟨n, (hh _).mp hn⟩
    obtain ⟨k, hk⟩ := (M.reaches_main_iff c h).mpr ⟨n, hn⟩
    refine ⟨k, fun n hkn => ?_⟩
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hkn
    exact (M.compile_loc_eq_iff c (k + j) h).mp
      (M.compile_run_halt c ((hh h).mpr rfl) hk j)
  · rintro ⟨N, hN⟩
    exact (M.halts_iff c hh).mpr ⟨N, hN N le_rfl⟩

end Machine

end PolynomialPositivity
