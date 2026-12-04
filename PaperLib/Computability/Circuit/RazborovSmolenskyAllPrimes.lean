module

public import Mathlib.Algebra.CharP.Basic
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Tactic
public import PaperLib.Computability.Circuit.RazborovSmolenskyAllPrimesCore1

@[expose] public section

namespace PaperLib.Computability.Circuit.RazborovSmolenskyAllPrimes

/-!
# Razborov–Smolensky Mod-p Polynomial Approximation for Unbounded-Fan-In AC⁰[p]

This module develops the Razborov–Smolensky randomized polynomial approximation theorem for
unbounded-fan-in `AC⁰[p]` formulas over an arbitrary field `K` of prime characteristic `p`
(including `ZMod p` and every finite field `𝔽_q` of characteristic `p`).

Every depth-`d`, size-`S` unbounded-fan-in `AC⁰[p]` formula is approximated pointwise with
error at most `S / p^ℓ` by a finite-support randomized polynomial over `K` of total degree
at most `(ℓ * (p - 1))^d`, using explicit prefix-telescoping error accounting across gate
children. Averaging over any probability distribution `μ` on `{0, 1}^n` yields a deterministic
polynomial of degree `O((log(S / ε))^d)` (with explicit constants) having `μ`-weighted error
at most `ε`.
-/

/-! ## Section 1: Boolean Encoding and Fermat's Little Theorem in Characteristic `p` -/

/-- Pointwise error bound for `approxFormula` via prefix-telescoping induction:
for every input `v`, the error probability is at most `φ.errorGateCount / p^ℓ`. -/
lemma approxFormula_errProb_le_errorGateCount (K : Type*) [Field K] {p n : ℕ}
    (hp : Nat.Prime p) [CharP K p] [NeZero p] (ℓ : ℕ)
    (φ : AC0pFormula p n) (v : Fin n → Bool) :
    (approxFormula K ℓ φ).errProb φ.eval v ≤ (φ.errorGateCount : ℝ) / (p : ℝ) ^ ℓ := by
  have hmem_size : ∀ (cs : List (AC0pFormula p n)) (c : AC0pFormula p n),
      c ∈ cs → c.size ≤ (cs.map AC0pFormula.size).sum := by
    intro cs c hc
    induction cs with
    | nil => cases hc
    | cons a l ih =>
      simp only [List.map_cons, List.sum_cons]
      rcases List.mem_cons.mp hc with rfl | hc'
      · exact Nat.le_add_right _ _
      · exact le_trans (ih hc') (Nat.le_add_left _ _)
  have hsum : ∀ (l : List (AC0pFormula p n)),
      (∀ c ∈ l, (approxFormula K ℓ c).errProb c.eval v ≤ (c.errorGateCount : ℝ) / (p : ℝ) ^ ℓ) →
      (((l.map (approxFormula K ℓ)).zip (l.map AC0pFormula.eval)).map
        (fun q => q.1.errProb q.2 v)).sum ≤
      ((l.map AC0pFormula.errorGateCount).sum : ℝ) / (p : ℝ) ^ ℓ := by
    intro l hl
    induction l with
    | nil =>
      simp only [List.map_nil, List.zip_nil_right, List.sum_nil, Nat.cast_zero, zero_div, le_refl]
    | cons c l ih =>
      simp only [List.map_cons, List.zip_cons_cons, List.sum_cons, Nat.cast_add, add_div]
      exact add_le_add (hl c List.mem_cons_self)
        (ih (fun c' hc' => hl c' (List.mem_cons_of_mem c hc')))
  suffices h : ∀ (m : ℕ) (φ : AC0pFormula p n), φ.size ≤ m →
      (approxFormula K ℓ φ).errProb φ.eval v ≤ (φ.errorGateCount : ℝ) / (p : ℝ) ^ ℓ by
    exact h φ.size φ le_rfl
  intro m
  induction m with
  | zero =>
    intro φ hφ
    have h1 := φ.one_le_size
    omega
  | succ m ih =>
    intro φ hφ
    cases φ with
    | var i =>
      rw [approxFormula, RandPoly.errProb_deterministic_eq_zero _ _ _
        (by simp only [AC0pFormula.eval, evalBool_X])]
      simp only [AC0pFormula.errorGateCount, Nat.cast_zero, zero_div, le_refl]
    | const b =>
      rw [approxFormula, RandPoly.errProb_deterministic_eq_zero _ _ _
        (by simp only [AC0pFormula.eval, evalBool_C])]
      simp only [AC0pFormula.errorGateCount, Nat.cast_zero, zero_div, le_refl]
    | not ψ =>
      have hev : (AC0pFormula.not ψ).eval = fun x => !(ψ.eval x) := by
        funext x; rw [AC0pFormula.eval]
      rw [approxFormula, hev, RandPoly.errProb_not_eq]
      have hsz : ψ.size ≤ m := by
        rw [AC0pFormula.size] at hφ; omega
      have hcnt : (AC0pFormula.not ψ).errorGateCount = ψ.errorGateCount := by
        rw [AC0pFormula.errorGateCount]
      rw [hcnt]
      exact ih ψ hsz
    | or cs =>
      have hev : (AC0pFormula.or cs).eval =
          fun x => ((cs.map AC0pFormula.eval).map (fun f => f x)).any id := by
        funext x
        rw [AC0pFormula.eval]
        simp only [List.map_map, Function.comp_def]
      rw [approxFormula, hev]
      have h1 := errProb_randOrGate_le (K := K) hp ℓ
        (RandPolyList.ofList (cs.map (approxFormula K ℓ)))
        (cs.map AC0pFormula.eval)
        (by simp only [RandPolyList.ofList_length, List.length_map]) v
      have h2 := RandPolyList.anyErrProb_ofList_le
        (cs.map (approxFormula K ℓ)) (cs.map AC0pFormula.eval)
        (by simp only [List.length_map]) v
      have h3 := hsum cs (fun c hc => ih c (by
        have hcs := hmem_size cs c hc
        rw [AC0pFormula.size] at hφ
        omega))
      calc
        (randOrGate (p := p) ℓ (RandPolyList.ofList (cs.map (approxFormula K ℓ)))).errProb
            (fun x => ((cs.map AC0pFormula.eval).map (fun f => f x)).any id) v
          ≤ 1 / (p : ℝ) ^ ℓ +
            (RandPolyList.ofList (cs.map (approxFormula K ℓ))).anyErrProb
              (cs.map AC0pFormula.eval) v := h1
        _ ≤ 1 / (p : ℝ) ^ ℓ +
            (((cs.map (approxFormula K ℓ)).zip (cs.map AC0pFormula.eval)).map
              (fun q => q.1.errProb q.2 v)).sum := add_le_add le_rfl h2
        _ ≤ 1 / (p : ℝ) ^ ℓ +
            ((cs.map AC0pFormula.errorGateCount).sum : ℝ) / (p : ℝ) ^ ℓ := add_le_add le_rfl h3
        _ = ((AC0pFormula.or cs).errorGateCount : ℝ) / (p : ℝ) ^ ℓ := by
            rw [AC0pFormula.errorGateCount]
            simp only [Nat.cast_add, Nat.cast_one, add_div]
    | and cs =>
      have hev : (AC0pFormula.and cs).eval =
          fun x => ((cs.map AC0pFormula.eval).map (fun f => f x)).all id := by
        funext x
        rw [AC0pFormula.eval]
        simp only [List.map_map, Function.comp_def]
      rw [approxFormula, hev]
      have h1 := errProb_randAndGate_le (K := K) hp ℓ
        (RandPolyList.ofList (cs.map (approxFormula K ℓ)))
        (cs.map AC0pFormula.eval)
        (by simp only [RandPolyList.ofList_length, List.length_map]) v
      have h2 := RandPolyList.anyErrProb_ofList_le
        (cs.map (approxFormula K ℓ)) (cs.map AC0pFormula.eval)
        (by simp only [List.length_map]) v
      have h3 := hsum cs (fun c hc => ih c (by
        have hcs := hmem_size cs c hc
        rw [AC0pFormula.size] at hφ
        omega))
      calc
        (randAndGate (p := p) ℓ (RandPolyList.ofList (cs.map (approxFormula K ℓ)))).errProb
            (fun x => ((cs.map AC0pFormula.eval).map (fun f => f x)).all id) v
          ≤ 1 / (p : ℝ) ^ ℓ +
            (RandPolyList.ofList (cs.map (approxFormula K ℓ))).anyErrProb
              (cs.map AC0pFormula.eval) v := h1
        _ ≤ 1 / (p : ℝ) ^ ℓ +
            (((cs.map (approxFormula K ℓ)).zip (cs.map AC0pFormula.eval)).map
              (fun q => q.1.errProb q.2 v)).sum := add_le_add le_rfl h2
        _ ≤ 1 / (p : ℝ) ^ ℓ +
            ((cs.map AC0pFormula.errorGateCount).sum : ℝ) / (p : ℝ) ^ ℓ := add_le_add le_rfl h3
        _ = ((AC0pFormula.and cs).errorGateCount : ℝ) / (p : ℝ) ^ ℓ := by
            rw [AC0pFormula.errorGateCount]
            simp only [Nat.cast_add, Nat.cast_one, add_div]
    | modP cs =>
      have hev : (AC0pFormula.modP cs).eval =
          fun x => decide (¬ p ∣ ((cs.map AC0pFormula.eval).map (fun f => f x)).countP id) := by
        funext x
        rw [AC0pFormula.eval]
        simp only [List.map_map, Function.comp_def]
      rw [approxFormula, hev]
      have h1 := errProb_randModPGate_le (K := K) hp
        (RandPolyList.ofList (cs.map (approxFormula K ℓ)))
        (cs.map AC0pFormula.eval) v
      have h2 := RandPolyList.anyErrProb_ofList_le
        (cs.map (approxFormula K ℓ)) (cs.map AC0pFormula.eval)
        (by simp only [List.length_map]) v
      have h3 := hsum cs (fun c hc => ih c (by
        have hcs := hmem_size cs c hc
        rw [AC0pFormula.size] at hφ
        omega))
      calc
        (randModPGate p (RandPolyList.ofList (cs.map (approxFormula K ℓ)))).errProb
            (fun x => decide (¬ p ∣ ((cs.map AC0pFormula.eval).map (fun f => f x)).countP id)) v
          ≤ (RandPolyList.ofList (cs.map (approxFormula K ℓ))).anyErrProb
              (cs.map AC0pFormula.eval) v := h1
        _ ≤ (((cs.map (approxFormula K ℓ)).zip (cs.map AC0pFormula.eval)).map
              (fun q => q.1.errProb q.2 v)).sum := h2
        _ ≤ ((cs.map AC0pFormula.errorGateCount).sum : ℝ) / (p : ℝ) ^ ℓ := h3
        _ = ((AC0pFormula.modP cs).errorGateCount : ℝ) / (p : ℝ) ^ ℓ := by
            rw [AC0pFormula.errorGateCount]

/-- **Headline Theorem 1 (Randomized Razborov–Smolensky Approximation for `AC⁰[p]`)**:
Every unbounded-fan-in `AC⁰[p]` formula `φ` over any field `K` of prime characteristic `p`
is approximated pointwise with error at most `φ.size / p^ℓ` by a finite-support randomized
polynomial of total degree at most `(ℓ * (p - 1)) ^ φ.depth`. -/
theorem razborov_smolensky_formula_randPoly (K : Type*) [Field K] {p n : ℕ}
    (hp : Nat.Prime p) [CharP K p] [NeZero p] {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (φ : AC0pFormula p n) :
    ∃ R : RandPoly K n,
      (∀ ω, (R.poly ω).totalDegree ≤ (ℓ * (p - 1)) ^ φ.depth) ∧
      (∀ v, R.errProb φ.eval v ≤ (φ.size : ℝ) / (p : ℝ) ^ ℓ) := by
  refine ⟨approxFormula K ℓ φ, approxFormula_degree_le K hp hℓ φ, fun v => ?_⟩
  have h1 := approxFormula_errProb_le_errorGateCount K hp ℓ φ v
  have h2 : (φ.errorGateCount : ℝ) ≤ (φ.size : ℝ) := by
    exact_mod_cast φ.errorGateCount_le_size
  have hp_pos : (0 : ℝ) < (p : ℝ) ^ ℓ := by
    have : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
    positivity
  exact h1.trans (div_le_div_of_nonneg_right h2 hp_pos.le)

/-! ## Section 9: Input-Distribution Averaging and Explicit `O((log(S / ε))^d)` Bounds -/

/-- Weighted disagreement error of a polynomial `P` against a Boolean function `f` under
an input weight function `μ : (Fin n → Bool) → ℝ`. -/
noncomputable def distError {K : Type*} [Field K] {n : ℕ}
    (μ : (Fin n → Bool) → ℝ) (P : MvPolynomial (Fin n) K) (f : (Fin n → Bool) → Bool) : ℝ :=
  open Classical in
  ∑ v ∈ (Finset.univ : Finset (Fin n → Bool)).filter
    (fun v => evalBool P v ≠ boolToField K (f v)), μ v

/-- Uniform probability distribution on `{0, 1}^n`. -/
noncomputable def uniformDist (n : ℕ) : (Fin n → Bool) → ℝ :=
  fun _ => 1 / (2 : ℝ) ^ n

lemma uniformDist_nonneg (n : ℕ) (v : Fin n → Bool) : 0 ≤ uniformDist n v := by
  unfold uniformDist
  positivity

lemma uniformDist_sum (n : ℕ) : ∑ v : Fin n → Bool, uniformDist n v = 1 := by
  unfold uniformDist
  simp

lemma distError_uniformDist {K : Type*} [Field K] {n : ℕ}
    (P : MvPolynomial (Fin n) K) (f : (Fin n → Bool) → Bool) :
    open Classical in
    distError (uniformDist n) P f =
      (((Finset.univ : Finset (Fin n → Bool)).filter
        (fun v => evalBool P v ≠ boolToField K (f v))).card : ℝ) / (2 : ℝ) ^ n := by
  unfold distError uniformDist
  simp [div_eq_mul_inv]

/-- Fubini averaging identity: the average `μ`-weighted error of a randomized polynomial
equals the `μ`-weighted sum of its pointwise error probabilities. -/
lemma avg_distError_eq_sum_errProb {K : Type*} [Field K] {n : ℕ}
    (R : RandPoly K n) (μ : (Fin n → Bool) → ℝ) (f : (Fin n → Bool) → Bool) :
    (∑ ω ∈ @Finset.univ R.Ω R.fintypeΩ, distError μ (R.poly ω) f) /
      (@Fintype.card R.Ω R.fintypeΩ : ℝ) =
      ∑ v : Fin n → Bool, μ v * R.errProb f v := by
  let := R.fintypeΩ
  classical
  unfold distError RandPoly.errProb
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  ring

/-- Averaging principle: if a randomized polynomial has pointwise error at most `ε`,
then for every probability distribution `μ` on `{0, 1}^n` there exists a deterministic
polynomial in its support with `μ`-weighted error at most `ε`. -/
lemma exists_poly_distError_le_of_randPoly {K : Type*} [Field K] {n : ℕ}
    (R : RandPoly K n) (f : (Fin n → Bool) → Bool)
    (μ : (Fin n → Bool) → ℝ) (hμ_nonneg : ∀ v, 0 ≤ μ v) (hμ_sum : ∑ v, μ v = 1)
    {ε : ℝ} (herr : ∀ v, R.errProb f v ≤ ε) :
    ∃ ω : R.Ω, distError μ (R.poly ω) f ≤ ε := by
  let := R.fintypeΩ
  let := R.nonemptyΩ
  by_contra h
  push Not at h
  have havg : (∑ ω : R.Ω, distError μ (R.poly ω) f) / (Fintype.card R.Ω : ℝ) ≤ ε := by
    rw [avg_distError_eq_sum_errProb]
    calc
      ∑ v : Fin n → Bool, μ v * R.errProb f v
          ≤ ∑ v : Fin n → Bool, μ v * ε :=
        Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (herr v) (hμ_nonneg v)
      _ = (∑ v : Fin n → Bool, μ v) * ε := by rw [← Finset.sum_mul]
      _ = ε := by rw [hμ_sum, one_mul]
  have hcard_pos : (0 : ℝ) < (Fintype.card R.Ω : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hsum_gt : ε * (Fintype.card R.Ω : ℝ) < ∑ ω : R.Ω, distError μ (R.poly ω) f := by
    have hlt : ∑ ω : R.Ω, ε < ∑ ω : R.Ω, distError μ (R.poly ω) f :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun ω _ => h ω
    simpa [Finset.sum_const, nsmul_eq_mul, mul_comm] using hlt
  have havg_gt : ε < (∑ ω : R.Ω, distError μ (R.poly ω) f) / (Fintype.card R.Ω : ℝ) :=
    (lt_div_iff₀ hcard_pos).mpr hsum_gt
  linarith

/-- **Headline Theorem 2 (Distribution-Specific Deterministic Polynomial Approximation)**:
For every `AC⁰[p]` formula `φ`, parameter `ℓ ≥ 1`, and probability distribution `μ` on
`{0, 1}^n`, there exists a deterministic polynomial `P` over `K` of total degree at most
`(ℓ * (p - 1)) ^ φ.depth` whose `μ`-weighted error against `φ.eval` is at most
`φ.size / p^ℓ`. -/
theorem razborov_smolensky_formula_distApprox (K : Type*) [Field K] {p n : ℕ}
    (hp : Nat.Prime p) [CharP K p] [NeZero p] {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (φ : AC0pFormula p n)
    (μ : (Fin n → Bool) → ℝ) (hμ_nonneg : ∀ v, 0 ≤ μ v) (hμ_sum : ∑ v, μ v = 1) :
    ∃ P : MvPolynomial (Fin n) K,
      P.totalDegree ≤ (ℓ * (p - 1)) ^ φ.depth ∧
      distError μ P φ.eval ≤ (φ.size : ℝ) / (p : ℝ) ^ ℓ := by
  obtain ⟨R, hdeg, herr⟩ := razborov_smolensky_formula_randPoly K hp hℓ φ
  obtain ⟨ω, hω⟩ := exists_poly_distError_le_of_randPoly R φ.eval μ hμ_nonneg hμ_sum herr
  exact ⟨R.poly ω, hdeg ω, hω⟩

/-- Explicit repetition parameter `ℓ(p, S, ε) = ⌈log(S / ε) / log p⌉ + 1`. -/
noncomputable def repParam (p S : ℕ) (ε : ℝ) : ℕ :=
  Nat.ceil (Real.log ((S : ℝ) / ε) / Real.log (p : ℝ)) + 1

lemma one_le_repParam (p S : ℕ) (ε : ℝ) : 1 ≤ repParam p S ε := by
  simp [repParam]

/-- For any prime `p`, `S ≥ 1`, and `ε > 0`, the choice `ℓ = repParam p S ε` guarantees
`S / p^ℓ ≤ ε`. -/
lemma size_div_pow_repParam_le {p S : ℕ} (hp : Nat.Prime p) (hS : 1 ≤ S)
    {ε : ℝ} (hε : 0 < ε) :
    (S : ℝ) / (p : ℝ) ^ repParam p S ε ≤ ε := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos hp1
  have hS_pos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hS)
  have hdiv_pos : 0 < (S : ℝ) / ε := div_pos hS_pos hε
  have hpow_pos : (0 : ℝ) < (p : ℝ) ^ repParam p S ε := pow_pos hp_pos _
  have hceil : Real.log ((S : ℝ) / ε) / Real.log (p : ℝ) ≤ (repParam p S ε : ℝ) := by
    unfold repParam
    push_cast
    linarith [Nat.le_ceil (Real.log ((S : ℝ) / ε) / Real.log (p : ℝ))]
  have hlog_le : Real.log ((S : ℝ) / ε) ≤ Real.log ((p : ℝ) ^ repParam p S ε) := by
    rw [Real.log_pow]
    exact (div_le_iff₀ hlogp_pos).mp hceil
  have hexp_le : (S : ℝ) / ε ≤ (p : ℝ) ^ repParam p S ε := by
    have h := Real.exp_le_exp.mpr hlog_le
    rwa [Real.exp_log hdiv_pos, Real.exp_log hpow_pos] at h
  rw [div_le_iff₀ hpow_pos]
  have hS_le : (S : ℝ) ≤ (p : ℝ) ^ repParam p S ε * ε := (div_le_iff₀ hε).mp hexp_le
  linarith

/-- Explicit upper bound on `repParam p S ε` for all `0 < ε ≤ 1` and `1 ≤ S`. -/
lemma repParam_le_log_div_log_add_two {p S : ℕ} (hp : Nat.Prime p) (hS : 1 ≤ S)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    (repParam p S ε : ℝ) ≤ Real.log ((S : ℝ) / ε) / Real.log (p : ℝ) + 2 := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos hp1
  have hS_ge : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS
  have hdiv_ge : (1 : ℝ) ≤ (S : ℝ) / ε := (one_le_div hε0).mpr (by linarith)
  have hlog_nonneg : 0 ≤ Real.log ((S : ℝ) / ε) := Real.log_nonneg hdiv_ge
  have hx_nonneg : 0 ≤ Real.log ((S : ℝ) / ε) / Real.log (p : ℝ) :=
    div_nonneg hlog_nonneg hlogp_pos.le
  unfold repParam
  push_cast
  linarith [Nat.ceil_lt_add_one hx_nonneg]

/-- Explicit multiplicative `O(log(S / ε))` upper bound on `repParam p S ε` for `0 < ε ≤ 1/2`. -/
lemma repParam_le_const_mul_log {p S : ℕ} (hp : Nat.Prime p) (hS : 1 ≤ S)
    {ε : ℝ} (hε0 : 0 < ε) (hε_half : ε ≤ 1 / 2) :
    (repParam p S ε : ℝ) ≤ (3 / Real.log 2) * Real.log ((S : ℝ) / ε) := by
  have hε1 : ε ≤ 1 := by linarith
  have h1 := repParam_le_log_div_log_add_two hp hS hε0 hε1
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hlogp : Real.log 2 ≤ Real.log (p : ℝ) := Real.log_le_log (by norm_num) hp2
  have hS_real : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS
  have h2_le : (2 : ℝ) ≤ (S : ℝ) / ε := (le_div_iff₀ hε0).mpr (by linarith)
  have hlogS : Real.log 2 ≤ Real.log ((S : ℝ) / ε) := Real.log_le_log (by norm_num) h2_le
  have hdiv : Real.log ((S : ℝ) / ε) / Real.log (p : ℝ) ≤
      Real.log ((S : ℝ) / ε) / Real.log 2 :=
    div_le_div_of_nonneg_left (hlog2_pos.le.trans hlogS) hlog2_pos hlogp
  have hone_le : (1 : ℝ) ≤ Real.log ((S : ℝ) / ε) / Real.log 2 :=
    (one_le_div hlog2_pos).mpr hlogS
  calc
    (repParam p S ε : ℝ) ≤ Real.log ((S : ℝ) / ε) / Real.log (p : ℝ) + 2 := h1
    _ ≤ Real.log ((S : ℝ) / ε) / Real.log 2 + 2 * (Real.log ((S : ℝ) / ε) / Real.log 2) := by
      linarith
    _ = (3 / Real.log 2) * Real.log ((S : ℝ) / ε) := by ring

/-- **Headline Theorem 3 (Explicit-Constant Approximation for All `0 < ε ≤ 1`)**:
For any prime `p`, field `K` of characteristic `p`, `AC⁰[p]` formula `φ`, `0 < ε ≤ 1`,
and input distribution `μ`, there exists a polynomial `P` over `K` with `μ`-weighted error
at most `ε` and degree at most `((p - 1) * (log(S / ε) / log p + 2)) ^ d`. -/
theorem razborov_smolensky_formula_explicit_degree (K : Type*) [Field K] {p n : ℕ}
    (hp : Nat.Prime p) [CharP K p] [NeZero p] (φ : AC0pFormula p n)
    (μ : (Fin n → Bool) → ℝ) (hμ_nonneg : ∀ v, 0 ≤ μ v) (hμ_sum : ∑ v, μ v = 1)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ P : MvPolynomial (Fin n) K,
      (P.totalDegree : ℝ) ≤
        (((p - 1 : ℕ) : ℝ) * (Real.log ((φ.size : ℝ) / ε) / Real.log (p : ℝ) + 2)) ^ φ.depth ∧
      distError μ P φ.eval ≤ ε := by
  let ℓ := repParam p φ.size ε
  obtain ⟨P, hdeg, herr⟩ := razborov_smolensky_formula_distApprox K hp
    (one_le_repParam p φ.size ε) φ μ hμ_nonneg hμ_sum
  refine ⟨P, ?_, herr.trans (size_div_pow_repParam_le hp φ.one_le_size hε0)⟩
  have hdegR : (P.totalDegree : ℝ) ≤ ((ℓ : ℝ) * ((p - 1 : ℕ) : ℝ)) ^ φ.depth := by
    exact_mod_cast hdeg
  have hℓ_le := repParam_le_log_div_log_add_two hp φ.one_le_size hε0 hε1
  have hbase_le : (ℓ : ℝ) * ((p - 1 : ℕ) : ℝ) ≤
      ((p - 1 : ℕ) : ℝ) * (Real.log ((φ.size : ℝ) / ε) / Real.log (p : ℝ) + 2) := by
    rw [mul_comm (ℓ : ℝ)]
    exact mul_le_mul_of_nonneg_left hℓ_le (Nat.cast_nonneg _)
  exact hdegR.trans (pow_le_pow_left₀ (by positivity) hbase_le φ.depth)

/-- **Headline Theorem 4 (Explicit `O((log(S / ε))^d)` Degree Bound for `0 < ε ≤ 1/2`)**:
For any prime `p`, field `K` of characteristic `p`, `AC⁰[p]` formula `φ` of size `S` and
depth `d`, `0 < ε ≤ 1/2`, and input distribution `μ`, there exists a polynomial `P` over `K`
with `μ`-weighted error at most `ε` and degree at most
`(3 * (p - 1) / log 2) ^ d * (log(S / ε)) ^ d`. -/
theorem razborov_smolensky_formula_explicit_log_degree (K : Type*) [Field K] {p n : ℕ}
    (hp : Nat.Prime p) [CharP K p] [NeZero p] (φ : AC0pFormula p n)
    (μ : (Fin n → Bool) → ℝ) (hμ_nonneg : ∀ v, 0 ≤ μ v) (hμ_sum : ∑ v, μ v = 1)
    {ε : ℝ} (hε0 : 0 < ε) (hε_half : ε ≤ 1 / 2) :
    ∃ P : MvPolynomial (Fin n) K,
      (P.totalDegree : ℝ) ≤
        (3 * ((p - 1 : ℕ) : ℝ) / Real.log 2) ^ φ.depth *
          (Real.log ((φ.size : ℝ) / ε)) ^ φ.depth ∧
      distError μ P φ.eval ≤ ε := by
  let ℓ := repParam p φ.size ε
  obtain ⟨P, hdeg, herr⟩ := razborov_smolensky_formula_distApprox K hp
    (one_le_repParam p φ.size ε) φ μ hμ_nonneg hμ_sum
  refine ⟨P, ?_, herr.trans (size_div_pow_repParam_le hp φ.one_le_size hε0)⟩
  have hdegR : (P.totalDegree : ℝ) ≤ ((ℓ : ℝ) * ((p - 1 : ℕ) : ℝ)) ^ φ.depth := by
    exact_mod_cast hdeg
  have hℓ_le := repParam_le_const_mul_log hp φ.one_le_size hε0 hε_half
  have hbase_le : (ℓ : ℝ) * ((p - 1 : ℕ) : ℝ) ≤
      (3 * ((p - 1 : ℕ) : ℝ) / Real.log 2) * Real.log ((φ.size : ℝ) / ε) := by
    calc
      (ℓ : ℝ) * ((p - 1 : ℕ) : ℝ)
          ≤ ((3 / Real.log 2) * Real.log ((φ.size : ℝ) / ε)) * ((p - 1 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_right hℓ_le (Nat.cast_nonneg _)
      _ = (3 * ((p - 1 : ℕ) : ℝ) / Real.log 2) * Real.log ((φ.size : ℝ) / ε) := by ring
  calc
    (P.totalDegree : ℝ) ≤ ((ℓ : ℝ) * ((p - 1 : ℕ) : ℝ)) ^ φ.depth := hdegR
    _ ≤ ((3 * ((p - 1 : ℕ) : ℝ) / Real.log 2) * Real.log ((φ.size : ℝ) / ε)) ^ φ.depth :=
      pow_le_pow_left₀ (by positivity) hbase_le φ.depth
    _ = (3 * ((p - 1 : ℕ) : ℝ) / Real.log 2) ^ φ.depth *
          (Real.log ((φ.size : ℝ) / ε)) ^ φ.depth := mul_pow _ _ _

/-- **Headline Theorem 5 (Uniform-Distribution Corollary)**:
Over the uniform distribution on `{0, 1}^n`, every `AC⁰[p]` formula `φ` has a polynomial
approximator over `K` of degree at most `(3 * (p - 1) / log 2) ^ d * (log(S / ε)) ^ d`
disagreeing with `φ.eval` on at most `ε * 2^n` inputs. -/
theorem razborov_smolensky_formula_uniform (K : Type*) [Field K] {p n : ℕ}
    (hp : Nat.Prime p) [CharP K p] [NeZero p] (φ : AC0pFormula p n)
    {ε : ℝ} (hε0 : 0 < ε) (hε_half : ε ≤ 1 / 2) :
    open Classical in
    ∃ P : MvPolynomial (Fin n) K,
      (P.totalDegree : ℝ) ≤
        (3 * ((p - 1 : ℕ) : ℝ) / Real.log 2) ^ φ.depth *
          (Real.log ((φ.size : ℝ) / ε)) ^ φ.depth ∧
      (((Finset.univ : Finset (Fin n → Bool)).filter
        (fun v => evalBool P v ≠ boolToField K (φ.eval v))).card : ℝ) ≤
        ε * (2 : ℝ) ^ n := by
  classical
  obtain ⟨P, hdeg, herr⟩ := razborov_smolensky_formula_explicit_log_degree K hp φ
    (uniformDist n) (uniformDist_nonneg n) (uniformDist_sum n) hε0 hε_half
  refine ⟨P, hdeg, ?_⟩
  rw [distError_uniformDist] at herr
  exact (div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)).mp herr

/-- **Headline Theorem 6 (Specialization to `𝔽_p = ZMod p`)**:
Direct instantiation of `razborov_smolensky_formula_explicit_log_degree` over `ZMod p`
for any prime `p`. -/
theorem razborov_smolensky_formula_zmod {p n : ℕ} [Fact (Nat.Prime p)]
    (φ : AC0pFormula p n)
    (μ : (Fin n → Bool) → ℝ) (hμ_nonneg : ∀ v, 0 ≤ μ v) (hμ_sum : ∑ v, μ v = 1)
    {ε : ℝ} (hε0 : 0 < ε) (hε_half : ε ≤ 1 / 2) :
    ∃ P : MvPolynomial (Fin n) (ZMod p),
      (P.totalDegree : ℝ) ≤
        (3 * ((p - 1 : ℕ) : ℝ) / Real.log 2) ^ φ.depth *
          (Real.log ((φ.size : ℝ) / ε)) ^ φ.depth ∧
      distError μ P φ.eval ≤ ε :=
  razborov_smolensky_formula_explicit_log_degree (ZMod p) (Fact.out) φ μ hμ_nonneg hμ_sum
    hε0 hε_half

end PaperLib.Computability.Circuit.RazborovSmolenskyAllPrimes
