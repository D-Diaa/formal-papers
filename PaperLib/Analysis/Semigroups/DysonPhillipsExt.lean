module

public import PaperLib.Analysis.Semigroups.Duhamel
public import TauCeti.Analysis.Semigroups.Generation.BoundedPerturbation

import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Operator.Exponential
import TauCeti.Analysis.Semigroups.BoundedGenerator.Basic

/-!
# The Dyson–Phillips Perturbation Series

Infinite Dyson–Phillips series expansion for bounded perturbations `B +ᵥ S.generator` of
strongly continuous semigroups `S` on real Banach spaces `X`.

## Main declarations

* `TauCeti.Semigroups.StronglyContinuousSemigroup.dysonApply`: pointwise recursive Dyson–Phillips
  iterates `D₀(t) x = S(t) x`, `D_{n+1}(t) x = ∫ s in (0, t], S(t - s) (B (Dₙ(s) x))`.
* `TauCeti.Semigroups.StronglyContinuousSemigroup.dysonTerm`: bounded linear operators
  `S.dysonTerm B n t : X →L[ℝ] X`, with growth-bound factorial estimate
  `norm_dysonTerm_le` and convolution law `dysonTerm_add`.
* `TauCeti.Semigroups.StronglyContinuousSemigroup.realOperator_sub_sum_dysonTerm_apply_eq`,
  `TauCeti.Semigroups.StronglyContinuousSemigroup.norm_realOperator_sub_sum_dysonTerm_le`:
  exact integral remainder recursion and quantitative factorial remainder bound whenever
  `T.generator = (B : X →ₗ[ℝ] X) +ᵥ S.generator`.
* `TauCeti.Semigroups.StronglyContinuousSemigroup.hasSum_dysonTerm`,
  `TauCeti.Semigroups.StronglyContinuousSemigroup.hasSum_dysonTerm_apply`,
  `TauCeti.Semigroups.StronglyContinuousSemigroup.tendstoUniformlyOn_sum_dysonTerm_apply`:
  operator-norm and pointwise convergence of the Dyson–Phillips series and compact-time uniform
  orbit convergence.
* `StronglyContinuousSemigroup.hasGrowthBound_of_generator_eq_vadd`,
  `StronglyContinuousSemigroup.exists_stronglyContinuousSemigroup_hasSum_dysonTerm`:
  series-induced growth bound `(ω + M * ‖B‖, M)` and bounded-perturbation generation with series
  expansion.
* `TauCeti.Semigroups.StronglyContinuousSemigroup.dysonTerm_eq_of_commutesWith`,
  `TauCeti.Semigroups.StronglyContinuousSemigroup.dysonTerm_smul_id`: closed-form commuting and
  scalar-shift Dyson–Phillips terms.
* `Analysis.Semigroups.dysonTerm_id_smul_id_eq`,
  `Analysis.Semigroups.dysonPhillips_noncommuting_withLp_witness`: explicit scalar exponential and
  non-commuting upper-triangular `WithLp 2 (ℝ × ℝ)` witnesses.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology NNReal

namespace TauCeti.Semigroups

private lemma hasSum_pow_div_factorial (r : ℝ) :
    HasSum (fun n : ℕ ↦ r ^ n / (n.factorial : ℝ)) (Real.exp r) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp r

namespace StronglyContinuousSemigroup

section DysonApplyDef

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private lemma integral_pow_Ioc (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (∫ s in Set.Ioc 0 t, s ^ n) = t ^ (n + 1) / ((n : ℝ) + 1) := by
  rw [← intervalIntegral.integral_of_le ht, integral_pow,
    zero_pow (Nat.succ_ne_zero n), sub_zero]

private lemma integrableOn_pow_Ioc (n : ℕ) (t : ℝ) :
    IntegrableOn (fun s : ℝ ↦ s ^ n) (Set.Ioc 0 t) volume :=
  ((continuous_pow n).continuousOn.integrableOn_compact isCompact_Icc).mono_set
    Ioc_subset_Icc_self

private lemma norm_integral_comp_bound {φ : ℝ → X} {t C : ℝ} (ht : 0 ≤ t) (n : ℕ)
    (hint : IntegrableOn φ (Set.Ioc 0 t) volume)
    (hbound : ∀ s ∈ Set.Ioc 0 t, ‖φ s‖ ≤ C * s ^ n) :
    ‖∫ s in Set.Ioc 0 t, φ s‖ ≤ C * (t ^ (n + 1) / ((n : ℝ) + 1)) := by
  calc ‖∫ s in Set.Ioc 0 t, φ s‖
      ≤ ∫ s in Set.Ioc 0 t, ‖φ s‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ s in Set.Ioc 0 t, C * s ^ n := by
        refine setIntegral_mono_on hint.norm ((integrableOn_pow_Ioc n t).const_mul C)
          measurableSet_Ioc fun s hs ↦ hbound s hs
    _ = C * ∫ s in Set.Ioc 0 t, s ^ n := integral_const_mul C _
    _ = C * (t ^ (n + 1) / ((n : ℝ) + 1)) := by rw [integral_pow_Ioc n ht]

private lemma div_factorial_succ_eq (a t : ℝ) (n : ℕ) :
    (a ^ (n + 1) / (n.factorial : ℝ)) * (t ^ (n + 1) / ((n : ℝ) + 1)) =
      (a * t) ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  rw [mul_pow, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have h2 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp [h1, h2]

/-- Pointwise Dyson–Phillips iterates for a strongly continuous semigroup `S` perturbed by a
bounded linear operator `B : X →L[ℝ] X`. At `n = 0`, `S.dysonApply B 0 t x = S.realOperator t x`,
and inductively `S.dysonApply B (n + 1) t x = ∫ s in (0, t], S.realOperator (t - s) (B (Dₙ(s) x))`.
For `t ≤ 0`, `S.dysonApply B 0 t x = x` and `S.dysonApply B (n + 1) t x = 0`. -/
noncomputable def dysonApply (S : StronglyContinuousSemigroup X) (B : X →L[ℝ] X) :
    ℕ → ℝ → X → X
  | 0, t, x => S.realOperator t x
  | n + 1, t, x => ∫ s in Set.Ioc 0 t, S.realOperator (t - s) (B (dysonApply S B n s x))

/-- Equational unfolding of `dysonApply` at `n = 0`. -/
theorem dysonApply_zero (S : StronglyContinuousSemigroup X) (B : X →L[ℝ] X) (t : ℝ) (x : X) :
    S.dysonApply B 0 t x = S.realOperator t x := by
  rw [dysonApply]

/-- Equational unfolding of `dysonApply` at `n + 1`. -/
theorem dysonApply_succ (S : StronglyContinuousSemigroup X) (B : X →L[ℝ] X) (n : ℕ) (t : ℝ)
    (x : X) :
    S.dysonApply B (n + 1) t x =
      ∫ s in Set.Ioc 0 t, S.realOperator (t - s) (B (S.dysonApply B n s x)) := by
  rw [dysonApply]

end DysonApplyDef

section DysonPhillips

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

private theorem continuousOn_dysonApply_aux (S : StronglyContinuousSemigroup X) (B : X →L[ℝ] X)
    (n : ℕ) (x : X) : ContinuousOn (fun t ↦ S.dysonApply B n t x) (Set.Ici 0) := by
  induction n with
  | zero => exact S.realOperator_continuousOn_Ici x
  | succ n ih =>
    have hcont := S.continuousOn_duhamel (B.continuous.comp_continuousOn ih) 0
    refine hcont.congr fun t _ ↦ ?_
    rw [S.duhamel_apply, ContinuousLinearMap.map_zero, zero_add, S.dysonApply_succ]
    rfl

/-- For every `n : ℕ` and `x : X`, the trajectory `t ↦ S.dysonApply B n t x` is continuous on
`[0, ∞)`. -/
theorem continuousOn_dysonApply (S : StronglyContinuousSemigroup X) (B : X →L[ℝ] X) (n : ℕ)
    (x : X) : ContinuousOn (fun t ↦ S.dysonApply B n t x) (Set.Ici 0) :=
  S.continuousOn_dysonApply_aux B n x

private theorem integrableOn_dyson_step (S : StronglyContinuousSemigroup X) (B : X →L[ℝ] X)
    {φ : ℝ → X} (hφ : ContinuousOn φ (Set.Ici 0)) (t : ℝ) :
    IntegrableOn (fun s ↦ S.realOperator (t - s) (B (φ s))) (Set.Ioc 0 t) volume := by
  have hc : ContinuousOn (fun s ↦ S.realOperator (t - s) (B (φ s))) (Set.Icc 0 t) :=
    S.continuousOn_realOperator_apply (continuous_const.sub continuous_id).continuousOn
      ((B.continuous.comp_continuousOn hφ).mono Icc_subset_Ici_self)
  exact (hc.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self

private theorem dysonApply_linear_norm_spec (S : StronglyContinuousSemigroup X) (B : X →L[ℝ] X)
    (n : ℕ) :
    (∀ t x y, S.dysonApply B n t (x + y) = S.dysonApply B n t x + S.dysonApply B n t y) ∧
    (∀ t (c : ℝ) x, S.dysonApply B n t (c • x) = c • S.dysonApply B n t x) ∧
    (∀ {ω M : ℝ}, S.HasGrowthBound ω M → ∀ {t : ℝ}, 0 ≤ t → ∀ x,
      ‖S.dysonApply B n t x‖ ≤
        M * (M * ‖B‖ * t) ^ n / (n.factorial : ℝ) * Real.exp (ω * t) * ‖x‖) := by
  induction n with
  | zero =>
    refine ⟨fun t x y ↦ (S.realOperator t).map_add x y,
      fun t c x ↦ (S.realOperator t).map_smul c x, ?_⟩
    intro ω M hb t ht x
    simp only [dysonApply_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, div_one]
    exact ((S.realOperator t).le_opNorm x).trans
      (mul_le_mul_of_nonneg_right (hb.bound t ht) (norm_nonneg x))
  | succ n ih =>
    rcases ih with ⟨hadd, hsmul, hnorm⟩
    refine ⟨?_, ?_, ?_⟩
    · intro t x y
      simp_rw [dysonApply_succ, hadd, B.map_add, ContinuousLinearMap.map_add]
      exact integral_add
        (S.integrableOn_dyson_step B (S.continuousOn_dysonApply B n x) t)
        (S.integrableOn_dyson_step B (S.continuousOn_dysonApply B n y) t)
    · intro t c x
      simp only [dysonApply_succ, hsmul, map_smul, integral_smul]
    · intro ω M hb t ht x
      rw [dysonApply_succ]
      have hM : 0 ≤ M := zero_le_one.trans hb.one_le
      set C : ℝ := M * (M * ‖B‖) ^ (n + 1) / (n.factorial : ℝ) * Real.exp (ω * t) * ‖x‖
      have hbound : ∀ s ∈ Set.Ioc 0 t,
          ‖S.realOperator (t - s) (B (S.dysonApply B n s x))‖ ≤ C * s ^ n := by
        intro s hs
        have hts : 0 ≤ t - s := sub_nonneg.mpr hs.2
        have hexp : Real.exp (ω * (t - s)) * Real.exp (ω * s) = Real.exp (ω * t) := by
          rw [← Real.exp_add]; congr 1; ring
        calc ‖S.realOperator (t - s) (B (S.dysonApply B n s x))‖
            ≤ ‖S.realOperator (t - s)‖ * ‖B (S.dysonApply B n s x)‖ :=
              (S.realOperator (t - s)).le_opNorm _
          _ ≤ (M * Real.exp (ω * (t - s))) * (‖B‖ * ‖S.dysonApply B n s x‖) :=
              mul_le_mul (hb.bound (t - s) hts) (B.le_opNorm _) (norm_nonneg _) (by positivity)
          _ ≤ (M * Real.exp (ω * (t - s))) *
                (‖B‖ * (M * (M * ‖B‖ * s) ^ n / (n.factorial : ℝ) *
                  Real.exp (ω * s) * ‖x‖)) := by
              gcongr; exact hnorm hb hs.1.le x
          _ = M * (M * ‖B‖) ^ (n + 1) / (n.factorial : ℝ) *
                (Real.exp (ω * (t - s)) * Real.exp (ω * s)) * ‖x‖ * s ^ n := by
              rw [mul_pow, pow_succ (M * ‖B‖)]; ring
          _ = C * s ^ n := by rw [hexp]
      calc ‖∫ s in Set.Ioc 0 t, S.realOperator (t - s) (B (S.dysonApply B n s x))‖
          ≤ C * (t ^ (n + 1) / ((n : ℝ) + 1)) :=
            norm_integral_comp_bound ht n
              (S.integrableOn_dyson_step B (S.continuousOn_dysonApply B n x) t) hbound
        _ = M * ((M * ‖B‖) ^ (n + 1) / (n.factorial : ℝ) * (t ^ (n + 1) / ((n : ℝ) + 1))) *
              Real.exp (ω * t) * ‖x‖ := by simp only [C]; ring
        _ = M * (M * ‖B‖ * t) ^ (n + 1) / ((n + 1).factorial : ℝ) *
              Real.exp (ω * t) * ‖x‖ := by
            rw [div_factorial_succ_eq (M * ‖B‖) t n]; ring

/-- The `n`-th Dyson–Phillips bounded linear operator `S.dysonTerm B n t : X →L[ℝ] X`
for a strongly continuous semigroup `S` on a Banach space `X` perturbed by `B : X →L[ℝ] X`. -/
noncomputable def dysonTerm (S : StronglyContinuousSemigroup X) (B : X →L[ℝ] X) (n : ℕ)
    (t : ℝ) : X →L[ℝ] X :=
  let hgb := S.existsGrowthBound
  let ω := hgb.choose
  let M := hgb.choose_spec.choose
  let hb : S.HasGrowthBound ω M := hgb.choose_spec.choose_spec
  LinearMap.mkContinuous
    { toFun := S.dysonApply B n t
      map_add' := (S.dysonApply_linear_norm_spec B n).1 t
      map_smul' := (S.dysonApply_linear_norm_spec B n).2.1 t }
    (M * (M * ‖B‖ * max t 0) ^ n / (n.factorial : ℝ) * Real.exp (ω * max t 0)) fun x ↦ by
      rcases le_total t 0 with ht | ht
      · have h0 : S.dysonApply B n t x = S.dysonApply B n 0 x := by
          cases n with
          | zero => rw [dysonApply_zero, dysonApply_zero, S.realOperator_of_nonpos ht,
              S.realOperator_zero]
          | succ m =>
            rw [dysonApply_succ, dysonApply_succ, Set.Ioc_eq_empty (not_lt.mpr ht),
              Set.Ioc_eq_empty (not_lt.mpr le_rfl), setIntegral_empty, setIntegral_empty]
        rw [max_eq_right ht]
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
        rw [h0]
        simpa [mul_zero] using (S.dysonApply_linear_norm_spec B n).2.2 hb le_rfl x
      · rw [max_eq_left ht]
        exact (S.dysonApply_linear_norm_spec B n).2.2 hb ht x

/-- Function-level unfolding of `dysonTerm`. -/
theorem dysonTerm_def (S : StronglyContinuousSemigroup X) (B : X →L[ℝ] X) (n : ℕ) (t : ℝ) :
    ⇑(S.dysonTerm B n t) = S.dysonApply B n t := by
  rw [dysonTerm]; rfl

/-- Pointwise evaluation of `dysonTerm`. -/
@[simp, grind =]
theorem dysonTerm_apply (S : StronglyContinuousSemigroup X) (B : X →L[ℝ] X) (n : ℕ) (t : ℝ)
    (x : X) : S.dysonTerm B n t x = S.dysonApply B n t x := by
  rw [dysonTerm]; rfl

/-- At `n = 0`, `S.dysonTerm B 0 t` equals `S.realOperator t`. -/
@[simp]
theorem dysonTerm_zero (S : StronglyContinuousSemigroup X) (B : X →L[ℝ] X) (t : ℝ) :
    S.dysonTerm B 0 t = S.realOperator t := by
  ext x; rw [dysonTerm_apply, dysonApply_zero]

/-- Recursive Duhamel formula for `S.dysonTerm B (n + 1) t x`. -/
theorem dysonTerm_succ_apply (S : StronglyContinuousSemigroup X) (B : X →L[ℝ] X) (n : ℕ) (t : ℝ)
    (x : X) : S.dysonTerm B (n + 1) t x =
      ∫ s in Set.Ioc 0 t, S.realOperator (t - s) (B (S.dysonTerm B n s x)) := by
  simp only [dysonTerm_apply, dysonApply_succ]

/-- First-order Dyson–Phillips correction formula at `n = 1`. -/
theorem dysonTerm_one_apply (S : StronglyContinuousSemigroup X) (B : X →L[ℝ] X) (t : ℝ)
    (x : X) : S.dysonTerm B 1 t x =
      ∫ s in Set.Ioc 0 t, S.realOperator (t - s) (B (S.realOperator s x)) := by
  simp only [dysonTerm_succ_apply, dysonTerm_zero]

/-- At nonpositive time `t ≤ 0`, `S.dysonTerm B n t` equals `id` at `n = 0` and `0` at `n ≥ 1`. -/
theorem dysonTerm_of_nonpos (S : StronglyContinuousSemigroup X) (B : X →L[ℝ] X) (n : ℕ) {t : ℝ}
    (ht : t ≤ 0) :
    S.dysonTerm B n t = if n = 0 then ContinuousLinearMap.id ℝ X else 0 := by
  cases n with
  | zero => simp [S.realOperator_of_nonpos ht]
  | succ m =>
    ext x
    rw [dysonTerm_succ_apply, Set.Ioc_eq_empty (not_lt.mpr ht), setIntegral_empty]
    simp

/-- At `t = 0`, `S.dysonTerm B n 0` equals `id` at `n = 0` and `0` at `n ≥ 1`. -/
@[simp]
theorem dysonTerm_at_zero (S : StronglyContinuousSemigroup X) (B : X →L[ℝ] X) (n : ℕ) :
    S.dysonTerm B n 0 = if n = 0 then ContinuousLinearMap.id ℝ X else 0 :=
  S.dysonTerm_of_nonpos B n le_rfl

/-- For every `n : ℕ` and `x : X`, `t ↦ S.dysonTerm B n t x` is continuous on `[0, ∞)`. -/
theorem continuousOn_dysonTerm_apply (S : StronglyContinuousSemigroup X) (B : X →L[ℝ] X) (n : ℕ)
    (x : X) : ContinuousOn (fun t ↦ S.dysonTerm B n t x) (Set.Ici 0) :=
  S.continuousOn_dysonApply B n x

/-- Quantitative factorial operator-norm estimate for `S.dysonTerm B n t` under any growth bound
`S.HasGrowthBound ω M` and `0 ≤ t`:
`‖S.dysonTerm B n t‖ ≤ M * (M * ‖B‖ * t) ^ n / (n.factorial : ℝ) * Real.exp (ω * t)`. -/
theorem norm_dysonTerm_le (S : StronglyContinuousSemigroup X) (B : X →L[ℝ] X) {ω M : ℝ}
    (hb : S.HasGrowthBound ω M) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ‖S.dysonTerm B n t‖ ≤
      M * (M * ‖B‖ * t) ^ n / (n.factorial : ℝ) * Real.exp (ω * t) := by
  have hM : 0 ≤ M := zero_le_one.trans hb.one_le
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  rw [dysonTerm_apply]
  exact (S.dysonApply_linear_norm_spec B n).2.2 hb ht x

/-- At every real time `t : ℝ`, the operator norms of the Dyson–Phillips terms are summable. -/
theorem summable_norm_dysonTerm (S : StronglyContinuousSemigroup X) (B : X →L[ℝ] X) (t : ℝ) :
    Summable fun n : ℕ ↦ ‖S.dysonTerm B n t‖ := by
  obtain ⟨ω, M, hb⟩ := S.existsGrowthBound
  rcases le_total t 0 with ht | ht
  · refine (hasSum_single 0 fun n hn ↦ ?_).summable
    rw [norm_eq_zero, S.dysonTerm_of_nonpos B n ht, ite_eq_right_iff]
    exact fun h ↦ absurd h hn
  · have hexp : Summable fun n : ℕ ↦
        (M * Real.exp (ω * t)) * ((M * ‖B‖ * t) ^ n / (n.factorial : ℝ)) :=
      (hasSum_pow_div_factorial (M * ‖B‖ * t)).summable.mul_left _
    refine hexp.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
    exact (S.norm_dysonTerm_le B hb n ht).trans_eq (by ring)

/-- At every real time `t : ℝ`, the Dyson–Phillips series `∑' n, S.dysonTerm B n t` is
unconditionally summable in operator norm `X →L[ℝ] X`. -/
theorem summable_dysonTerm (S : StronglyContinuousSemigroup X) (B : X →L[ℝ] X) (t : ℝ) :
    Summable fun n : ℕ ↦ S.dysonTerm B n t :=
  (S.summable_norm_dysonTerm B t).of_norm

/-- Chapman–Kolmogorov convolution identity for Dyson–Phillips operators at nonnegative times:
`S.dysonTerm B n (s + t) =
  ∑ k ∈ Finset.range (n + 1), (S.dysonTerm B k s).comp (S.dysonTerm B (n - k) t)`. -/
theorem dysonTerm_add (S : StronglyContinuousSemigroup X) (B : X →L[ℝ] X) (n : ℕ) {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) :
    S.dysonTerm B n (s + t) =
      ∑ k ∈ Finset.range (n + 1),
        (S.dysonTerm B k s).comp (S.dysonTerm B (n - k) t) := by
  induction n generalizing s t with
  | zero =>
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, Nat.sub_self,
      dysonTerm_zero, S.realOperator_add s t hs ht]
  | succ n ih =>
    ext x
    rw [sum_apply, Finset.sum_range_succ']
    simp only [Nat.sub_zero, ContinuousLinearMap.comp_apply, dysonTerm_zero,
      dysonTerm_succ_apply]
    have hst : 0 ≤ s + t := add_nonneg hs ht
    have hint : IntegrableOn
        (fun r ↦ S.realOperator (s + t - r) (B (S.dysonTerm B n r x)))
        (Set.Ioc 0 (s + t)) volume :=
      S.integrableOn_dyson_step B (S.continuousOn_dysonTerm_apply B n x) (s + t)
    have hunion : Set.Ioc 0 (s + t) = Set.Ioc 0 t ∪ Set.Ioc t (s + t) :=
      (Set.Ioc_union_Ioc_eq_Ioc ht (by linarith)).symm
    have hdisj : Disjoint (Set.Ioc 0 t) (Set.Ioc t (s + t)) :=
      Set.Ioc_disjoint_Ioc_of_le le_rfl
    rw [hunion, setIntegral_union hdisj measurableSet_Ioc
      (hint.mono_set (Set.Ioc_subset_Ioc_right (by linarith)))
      (hint.mono_set (Set.Ioc_subset_Ioc_left ht))]
    have hfirst :
        (∫ r in Set.Ioc 0 t, S.realOperator (s + t - r) (B (S.dysonTerm B n r x))) =
          S.realOperator s
            (∫ r in Set.Ioc 0 t, S.realOperator (t - r) (B (S.dysonTerm B n r x))) := by
      have hint_t : IntegrableOn
          (fun r ↦ S.realOperator (t - r) (B (S.dysonTerm B n r x))) (Set.Ioc 0 t) volume :=
        S.integrableOn_dyson_step B (S.continuousOn_dysonTerm_apply B n x) t
      rw [← (S.realOperator s).integral_comp_comm hint_t]
      refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
      rw [← S.realOperator_add_apply s (t - r) hs (sub_nonneg.mpr hr.2),
        show s + (t - r) = s + t - r by ring]
    have hsecond :
        (∫ r in Set.Ioc t (s + t), S.realOperator (s + t - r) (B (S.dysonTerm B n r x))) =
          ∑ k ∈ Finset.range (n + 1),
            ∫ τ in Set.Ioc 0 s,
              S.realOperator (s - τ) (B (S.dysonTerm B k τ (S.dysonTerm B (n - k) t x))) := by
      have hshift :
          (∫ r in Set.Ioc t (s + t), S.realOperator (s + t - r) (B (S.dysonTerm B n r x))) =
            ∫ τ in Set.Ioc 0 s, S.realOperator (s - τ) (B (S.dysonTerm B n (τ + t) x)) := by
        let G : ℝ → X := fun τ ↦ S.realOperator (s - τ) (B (S.dysonTerm B n (τ + t) x))
        have hpt :
            (Set.Ioc t (s + t)).indicator
              (fun r ↦ S.realOperator (s + t - r) (B (S.dysonTerm B n r x))) =
                fun r ↦ (Set.Ioc 0 s).indicator G (r - t) := by
          ext r
          by_cases hr : r ∈ Set.Ioc t (s + t)
          · have hsub : r - t ∈ Set.Ioc 0 s := ⟨sub_pos.mpr hr.1, by linarith [hr.2]⟩
            simp only [Set.indicator_of_mem hr, Set.indicator_of_mem hsub, G, sub_add_cancel,
              show s - (r - t) = s + t - r by ring]
          · have hsub : r - t ∉ Set.Ioc 0 s :=
              fun h ↦ hr ⟨by linarith [h.1], by linarith [h.2]⟩
            simp only [Set.indicator_of_notMem hr, Set.indicator_of_notMem hsub]
        rw [← integral_indicator measurableSet_Ioc, hpt,
          integral_sub_right_eq_self (fun τ ↦ (Set.Ioc 0 s).indicator G τ) t,
          integral_indicator measurableSet_Ioc]
      rw [hshift]
      have hpt_ih : ∀ τ ∈ Set.Ioc 0 s,
          S.realOperator (s - τ) (B (S.dysonTerm B n (τ + t) x)) =
            ∑ k ∈ Finset.range (n + 1),
              S.realOperator (s - τ) (B (S.dysonTerm B k τ (S.dysonTerm B (n - k) t x))) := by
        intro τ hτ
        have hih := DFunLike.congr_fun (ih (le_of_lt hτ.1) ht) x
        rw [sum_apply] at hih
        rw [hih, map_sum, map_sum]
        rfl
      rw [setIntegral_congr_fun measurableSet_Ioc hpt_ih, integral_finsetSum]
      intro k _
      exact S.integrableOn_dyson_step B
        (S.continuousOn_dysonTerm_apply B k (S.dysonTerm B (n - k) t x)) s
    rw [hfirst, hsecond, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Nat.succ_sub_succ_eq_sub]

/-! ### Perturbed semigroup remainder recursion, convergence, and generation -/

/-- Exact integral remainder recursion for bounded perturbations: whenever
`T.generator = (B : X →ₗ[ℝ] X) +ᵥ S.generator`, the `(n + 1)`-th Dyson–Phillips remainder
satisfies
`(T.realOperator t - ∑ k ∈ range (n + 1), S.dysonTerm B k t) x =
  ∫ s in (0, t], S.realOperator (t - s)
    (B ((T.realOperator s - ∑ k ∈ range n, S.dysonTerm B k s) x))`. -/
theorem realOperator_sub_sum_dysonTerm_apply_eq {S T : StronglyContinuousSemigroup X}
    {B : X →L[ℝ] X} (hgen : T.generator = (B : X →ₗ[ℝ] X) +ᵥ S.generator) (n : ℕ) {t : ℝ}
    (ht : 0 ≤ t) (x : X) :
    (T.realOperator t - ∑ k ∈ Finset.range (n + 1), S.dysonTerm B k t) x =
      ∫ s in Set.Ioc 0 t,
        S.realOperator (t - s)
          (B ((T.realOperator s - ∑ k ∈ Finset.range n, S.dysonTerm B k s) x)) := by
  have hduh : T.realOperator t x - S.realOperator t x =
      ∫ s in Set.Ioc 0 t, S.realOperator (t - s) (B (T.realOperator s x)) := by
    rw [S.realOperator_eq_duhamel_of_generator_eq_vadd hgen x ht, S.duhamel_apply,
      add_sub_cancel_left]
  have hintT : IntegrableOn (fun s ↦ S.realOperator (t - s) (B (T.realOperator s x)))
      (Set.Ioc 0 t) volume :=
    S.integrableOn_dyson_step B (T.realOperator_continuousOn_Ici x) t
  have hint_k : ∀ k : ℕ, IntegrableOn
      (fun s ↦ S.realOperator (t - s) (B (S.dysonTerm B k s x))) (Set.Ioc 0 t) volume :=
    fun k ↦ S.integrableOn_dyson_step B (S.continuousOn_dysonTerm_apply B k x) t
  have hint_sum : IntegrableOn
      (fun s ↦ ∑ k ∈ Finset.range n, S.realOperator (t - s) (B (S.dysonTerm B k s x)))
      (Set.Ioc 0 t) volume :=
    integrable_finsetSum (Finset.range n) fun k _ ↦ hint_k k
  have hpt : ∀ s : ℝ,
      S.realOperator (t - s)
          (B ((T.realOperator s - ∑ k ∈ Finset.range n, S.dysonTerm B k s) x)) =
        S.realOperator (t - s) (B (T.realOperator s x)) -
          ∑ k ∈ Finset.range n, S.realOperator (t - s) (B (S.dysonTerm B k s x)) := fun s ↦ by
    simp only [sub_apply, sum_apply, map_sub, map_sum]
  simp_rw [hpt]
  rw [integral_sub hintT hint_sum,
    integral_finsetSum _ fun k _ ↦ hint_k k, ← hduh]
  rw [sub_apply, sum_apply, Finset.sum_range_succ']
  simp_rw [dysonTerm_zero, dysonTerm_succ_apply]
  abel

/-- Quantitative Dyson–Phillips truncation error estimate: whenever
`T.generator = (B : X →ₗ[ℝ] X) +ᵥ S.generator` with growth bounds `S.HasGrowthBound ω₁ M₁`
and `T.HasGrowthBound ω₂ M₂`, for every `n : ℕ` and `0 ≤ t`,
`‖T.realOperator t - ∑ k ∈ Finset.range n, S.dysonTerm B k t‖ ≤
  M₂ * (M₁ * ‖B‖ * t) ^ n / (n.factorial : ℝ) * Real.exp (max ω₁ ω₂ * t)`. -/
theorem norm_realOperator_sub_sum_dysonTerm_le {S T : StronglyContinuousSemigroup X}
    {B : X →L[ℝ] X} (hgen : T.generator = (B : X →ₗ[ℝ] X) +ᵥ S.generator)
    {ω₁ M₁ ω₂ M₂ : ℝ} (hbS : S.HasGrowthBound ω₁ M₁) (hbT : T.HasGrowthBound ω₂ M₂)
    (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ‖T.realOperator t - ∑ k ∈ Finset.range n, S.dysonTerm B k t‖ ≤
      M₂ * (M₁ * ‖B‖ * t) ^ n / (n.factorial : ℝ) * Real.exp (max ω₁ ω₂ * t) := by
  have hM₁ : 0 ≤ M₁ := zero_le_one.trans hbS.one_le
  have hM₂ : 0 ≤ M₂ := zero_le_one.trans hbT.one_le
  set ω := max ω₁ ω₂
  have hbS' : S.HasGrowthBound ω M₁ := hbS.mono_omega (le_max_left ω₁ ω₂)
  have hbT' : T.HasGrowthBound ω M₂ := hbT.mono_omega (le_max_right ω₁ ω₂)
  induction n generalizing t with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, sub_zero, pow_zero, Nat.factorial_zero,
      Nat.cast_one, mul_one, div_one]
    exact hbT'.bound t ht
  | succ n ih =>
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
    rw [S.realOperator_sub_sum_dysonTerm_apply_eq hgen n ht x]
    set C : ℝ := M₂ * (M₁ * ‖B‖) ^ (n + 1) / (n.factorial : ℝ) * Real.exp (ω * t) * ‖x‖
    have hcont_rem : ContinuousOn
        (fun s ↦ (T.realOperator s - ∑ k ∈ Finset.range n, S.dysonTerm B k s) x)
        (Set.Ici 0) := by
      simp_rw [sub_apply, sum_apply]
      refine (T.realOperator_continuousOn_Ici x).sub ?_
      exact continuousOn_finsetSum _ fun k _ ↦ S.continuousOn_dysonTerm_apply B k x
    have hint := S.integrableOn_dyson_step B hcont_rem t
    have hbound : ∀ s ∈ Set.Ioc 0 t,
        ‖S.realOperator (t - s)
          (B ((T.realOperator s - ∑ k ∈ Finset.range n, S.dysonTerm B k s) x))‖ ≤ C * s ^ n := by
      intro s hs
      have hts : 0 ≤ t - s := sub_nonneg.mpr hs.2
      have hexp : Real.exp (ω * (t - s)) * Real.exp (ω * s) = Real.exp (ω * t) := by
        rw [← Real.exp_add]; congr 1; ring
      calc ‖S.realOperator (t - s)
            (B ((T.realOperator s - ∑ k ∈ Finset.range n, S.dysonTerm B k s) x))‖
          ≤ ‖S.realOperator (t - s)‖ *
              ‖B ((T.realOperator s - ∑ k ∈ Finset.range n, S.dysonTerm B k s) x)‖ :=
            (S.realOperator (t - s)).le_opNorm _
        _ ≤ (M₁ * Real.exp (ω * (t - s))) *
              (‖B‖ * ‖(T.realOperator s - ∑ k ∈ Finset.range n, S.dysonTerm B k s) x‖) :=
            mul_le_mul (hbS'.bound (t - s) hts) (B.le_opNorm _) (norm_nonneg _) (by positivity)
        _ ≤ (M₁ * Real.exp (ω * (t - s))) *
              (‖B‖ * (‖T.realOperator s - ∑ k ∈ Finset.range n, S.dysonTerm B k s‖ * ‖x‖)) := by
            gcongr; exact (T.realOperator s - ∑ k ∈ Finset.range n, S.dysonTerm B k s).le_opNorm x
        _ ≤ (M₁ * Real.exp (ω * (t - s))) *
              (‖B‖ * ((M₂ * (M₁ * ‖B‖ * s) ^ n / (n.factorial : ℝ) *
                Real.exp (ω * s)) * ‖x‖)) := by
            gcongr; exact ih hs.1.le
        _ = M₂ * (M₁ * ‖B‖) ^ (n + 1) / (n.factorial : ℝ) *
              (Real.exp (ω * (t - s)) * Real.exp (ω * s)) * ‖x‖ * s ^ n := by
            rw [mul_pow, pow_succ (M₁ * ‖B‖)]; ring
        _ = C * s ^ n := by rw [hexp]
    calc ‖∫ s in Set.Ioc 0 t, S.realOperator (t - s)
            (B ((T.realOperator s - ∑ k ∈ Finset.range n, S.dysonTerm B k s) x))‖
        ≤ C * (t ^ (n + 1) / ((n : ℝ) + 1)) := norm_integral_comp_bound ht n hint hbound
      _ = M₂ * ((M₁ * ‖B‖) ^ (n + 1) / (n.factorial : ℝ) * (t ^ (n + 1) / ((n : ℝ) + 1))) *
            Real.exp (ω * t) * ‖x‖ := by simp only [C]; ring
      _ = M₂ * (M₁ * ‖B‖ * t) ^ (n + 1) / ((n + 1).factorial : ℝ) *
            Real.exp (ω * t) * ‖x‖ := by
          rw [div_factorial_succ_eq (M₁ * ‖B‖) t n]; ring

/-- Operator-norm Dyson–Phillips series convergence: whenever
`T.generator = (B : X →ₗ[ℝ] X) +ᵥ S.generator`, the series `∑ n, S.dysonTerm B n t` has
unconditional sum `T.realOperator t` in `X →L[ℝ] X` for every `t : ℝ`. -/
theorem hasSum_dysonTerm {S T : StronglyContinuousSemigroup X} {B : X →L[ℝ] X}
    (hgen : T.generator = (B : X →ₗ[ℝ] X) +ᵥ S.generator) (t : ℝ) :
    HasSum (fun n : ℕ ↦ S.dysonTerm B n t) (T.realOperator t) := by
  rcases le_total t 0 with ht | ht
  · have hlim : T.realOperator t = S.dysonTerm B 0 t := by
      rw [T.realOperator_of_nonpos ht, S.dysonTerm_zero, S.realOperator_of_nonpos ht]
    rw [hlim]
    refine hasSum_single 0 fun n hn ↦ ?_
    rw [S.dysonTerm_of_nonpos B n ht, ite_eq_right_iff]
    exact fun h ↦ absurd h hn
  · obtain ⟨ω₁, M₁, hbS⟩ := S.existsGrowthBound
    obtain ⟨ω₂, M₂, hbT⟩ := T.existsGrowthBound
    have htend : Tendsto
        (fun n : ℕ ↦ ∑ k ∈ Finset.range n, S.dysonTerm B k t) atTop
        (𝓝 (T.realOperator t)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hterm : Tendsto (fun n : ℕ ↦ (M₁ * ‖B‖ * t) ^ n / (n.factorial : ℝ)) atTop (𝓝 0) :=
        (hasSum_pow_div_factorial (M₁ * ‖B‖ * t)).summable.tendsto_atTop_zero
      have hbound_tend : Tendsto
          (fun n : ℕ ↦ M₂ * (M₁ * ‖B‖ * t) ^ n / (n.factorial : ℝ) *
            Real.exp (max ω₁ ω₂ * t)) atTop (𝓝 0) := by
        simpa [mul_div_assoc] using (hterm.const_mul M₂).mul_const (Real.exp (max ω₁ ω₂ * t))
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hbound_tend
      rw [norm_sub_rev]
      exact S.norm_realOperator_sub_sum_dysonTerm_le hgen hbS hbT n ht
    rw [hasSum_iff_tendsto_nat_of_summable_norm (S.summable_norm_dysonTerm B t)]
    exact htend

/-- Exact `tsum` equality for the Dyson–Phillips operator series. -/
theorem tsum_dysonTerm_eq_realOperator {S T : StronglyContinuousSemigroup X} {B : X →L[ℝ] X}
    (hgen : T.generator = (B : X →ₗ[ℝ] X) +ᵥ S.generator) (t : ℝ) :
    (∑' n : ℕ, S.dysonTerm B n t) = T.realOperator t :=
  (S.hasSum_dysonTerm hgen t).tsum_eq

/-- Pointwise Dyson–Phillips series convergence: for every `t : ℝ` and `x : X`,
`HasSum (fun n : ℕ ↦ S.dysonTerm B n t x) (T.realOperator t x)`. -/
theorem hasSum_dysonTerm_apply {S T : StronglyContinuousSemigroup X} {B : X →L[ℝ] X}
    (hgen : T.generator = (B : X →ₗ[ℝ] X) +ᵥ S.generator) (t : ℝ) (x : X) :
    HasSum (fun n : ℕ ↦ S.dysonTerm B n t x) (T.realOperator t x) := by
  simpa only [ContinuousLinearMap.apply_apply] using
    (S.hasSum_dysonTerm hgen t).mapL (ContinuousLinearMap.apply ℝ X x)

/-- Exact pointwise `tsum` equality for the Dyson–Phillips series. -/
theorem tsum_dysonTerm_apply_eq_realOperator {S T : StronglyContinuousSemigroup X} {B : X →L[ℝ] X}
    (hgen : T.generator = (B : X →ₗ[ℝ] X) +ᵥ S.generator) (t : ℝ) (x : X) :
    (∑' n : ℕ, S.dysonTerm B n t x) = T.realOperator t x :=
  (S.hasSum_dysonTerm_apply hgen t x).tsum_eq

/-- Uniqueness of the perturbed semigroup from Dyson–Phillips summability. -/
theorem eq_realOperator_of_hasSum_dysonTerm {S T : StronglyContinuousSemigroup X} {B : X →L[ℝ] X}
    (hgen : T.generator = (B : X →ₗ[ℝ] X) +ᵥ S.generator) (t : ℝ)
    {U : X →L[ℝ] X} (hU : HasSum (fun n : ℕ ↦ S.dysonTerm B n t) U) :
    U = T.realOperator t :=
  hU.unique (S.hasSum_dysonTerm hgen t)

/-- Any semigroup `T` generated by `(B : X →ₗ[ℝ] X) +ᵥ S.generator` inherits the quantitative
exponential growth bound `(ω + M * ‖B‖, M)` from `S.HasGrowthBound ω M` via the
Dyson–Phillips series. -/
theorem hasGrowthBound_of_generator_eq_vadd {S T : StronglyContinuousSemigroup X}
    {B : X →L[ℝ] X} (hgen : T.generator = (B : X →ₗ[ℝ] X) +ᵥ S.generator)
    {ω M : ℝ} (hb : S.HasGrowthBound ω M) :
    T.HasGrowthBound (ω + M * ‖B‖) M := by
  refine hasGrowthBound_of_bound hb.one_le fun t ht ↦ ?_
  have hsum_norm : Summable fun n : ℕ ↦ ‖S.dysonTerm B n t‖ := S.summable_norm_dysonTerm B t
  have hexp : HasSum
      (fun n : ℕ ↦ (M * Real.exp (ω * t)) * ((M * ‖B‖ * t) ^ n / (n.factorial : ℝ)))
      ((M * Real.exp (ω * t)) * Real.exp (M * ‖B‖ * t)) :=
    (hasSum_pow_div_factorial (M * ‖B‖ * t)).mul_left _
  calc ‖T.realOperator t‖
      = ‖∑' n : ℕ, S.dysonTerm B n t‖ := by rw [S.tsum_dysonTerm_eq_realOperator hgen t]
    _ ≤ ∑' n : ℕ, ‖S.dysonTerm B n t‖ := norm_tsum_le_tsum_norm hsum_norm
    _ ≤ ∑' n : ℕ, (M * Real.exp (ω * t)) * ((M * ‖B‖ * t) ^ n / (n.factorial : ℝ)) :=
        hsum_norm.tsum_le_tsum (fun n ↦ (S.norm_dysonTerm_le B hb n ht).trans_eq (by ring))
          hexp.summable
    _ = M * Real.exp ((ω + M * ‖B‖) * t) := by
        rw [hexp.tsum_eq, mul_assoc, ← Real.exp_add]; congr 2; ring

/-- Compact-time uniform convergence of the Dyson–Phillips partial sums to `T.realOperator t x`
on `[a, b]` for `0 ≤ a`. -/
theorem tendstoUniformlyOn_sum_dysonTerm_apply {S T : StronglyContinuousSemigroup X}
    {B : X →L[ℝ] X} (hgen : T.generator = (B : X →ₗ[ℝ] X) +ᵥ S.generator) (x : X)
    {a b : ℝ} (ha : 0 ≤ a) :
    TendstoUniformlyOn
      (fun N t ↦ ∑ k ∈ Finset.range N, S.dysonTerm B k t x)
      (fun t ↦ T.realOperator t x) atTop (Set.Icc a b) := by
  obtain ⟨ω₁, M₁, hbS⟩ := S.existsGrowthBound
  obtain ⟨ω₂, M₂, hbT⟩ := T.existsGrowthBound
  set ω := max ω₁ ω₂
  have hM₁ : 0 ≤ M₁ := zero_le_one.trans hbS.one_le
  have hM₂ : 0 ≤ M₂ := zero_le_one.trans hbT.one_le
  set C : ℝ := max (Real.exp (ω * a)) (Real.exp (ω * b))
  have hC : 0 ≤ C := le_max_of_le_left (Real.exp_nonneg _)
  set R : ℝ := max b 0
  have hR : 0 ≤ R := le_max_right b 0
  have htail : Tendsto
      (fun N : ℕ ↦ (M₂ * C * ‖x‖) * ((M₁ * ‖B‖ * R) ^ N / (N.factorial : ℝ)))
      atTop (𝓝 0) := by
    simpa using ((hasSum_pow_div_factorial (M₁ * ‖B‖ * R)).summable.tendsto_atTop_zero).const_mul
      (M₂ * C * ‖x‖)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [htail (Metric.ball_mem_nhds 0 hε)] with N hN t ht
  have ht0 : 0 ≤ t := ha.trans ht.1
  have htR : t ≤ R := ht.2.trans (le_max_left b 0)
  have hexp_le : Real.exp (ω * t) ≤ C := by
    rcases le_total ω 0 with hω | hω
    · exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left ht.1 hω)).trans (le_max_left _ _)
    · exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hω)).trans (le_max_right _ _)
  have hrem := (T.realOperator t - ∑ k ∈ Finset.range N, S.dysonTerm B k t).le_opNorm x
  have hnorm_rem := S.norm_realOperator_sub_sum_dysonTerm_le hgen hbS hbT N ht0
  have hdist :
      dist (T.realOperator t x) (∑ k ∈ Finset.range N, S.dysonTerm B k t x) ≤
        (M₂ * C * ‖x‖) * ((M₁ * ‖B‖ * R) ^ N / (N.factorial : ℝ)) := by
    rw [dist_eq_norm]
    calc ‖T.realOperator t x - ∑ k ∈ Finset.range N, S.dysonTerm B k t x‖
        = ‖(T.realOperator t - ∑ k ∈ Finset.range N, S.dysonTerm B k t) x‖ := by
          rw [sub_apply, sum_apply]
      _ ≤ ‖T.realOperator t - ∑ k ∈ Finset.range N, S.dysonTerm B k t‖ * ‖x‖ := hrem
      _ ≤ (M₂ * (M₁ * ‖B‖ * t) ^ N / (N.factorial : ℝ) * Real.exp (ω * t)) * ‖x‖ :=
          mul_le_mul_of_nonneg_right hnorm_rem (norm_nonneg x)
      _ ≤ (M₂ * (M₁ * ‖B‖ * R) ^ N / (N.factorial : ℝ) * C) * ‖x‖ := by
          gcongr
      _ = (M₂ * C * ‖x‖) * ((M₁ * ‖B‖ * R) ^ N / (N.factorial : ℝ)) := by ring
  rw [Set.mem_preimage, Metric.mem_ball, Real.dist_0_eq_abs, abs_of_nonneg (by positivity)] at hN
  exact hdist.trans_lt hN

/-- Existence and Dyson–Phillips series representation for bounded perturbations: given a
strongly continuous semigroup `S` on a Banach space `X` with growth bound `(ω, M)` and any
`B : X →L[ℝ] X`, `(B : X →ₗ[ℝ] X) +ᵥ S.generator` generates a strongly continuous semigroup `T`
with growth bound `(ω + M * ‖B‖, M)` whose operators are the Dyson–Phillips series sums
`HasSum (fun n ↦ S.dysonTerm B n t) (T.realOperator t)`. -/
theorem exists_stronglyContinuousSemigroup_hasSum_dysonTerm
    (S : StronglyContinuousSemigroup X) {ω M : ℝ} (hb : S.HasGrowthBound ω M) (B : X →L[ℝ] X) :
    ∃ T : StronglyContinuousSemigroup X,
      T.generator = (B : X →ₗ[ℝ] X) +ᵥ S.generator ∧
        T.HasGrowthBound (ω + M * ‖B‖) M ∧
        ∀ t : ℝ, HasSum (fun n : ℕ ↦ S.dysonTerm B n t) (T.realOperator t) := by
  obtain ⟨T, hgen, hgb⟩ := S.exists_generator_eq_vadd hb B
  exact ⟨T, hgen, hgb, fun t ↦ S.hasSum_dysonTerm hgen t⟩

/-! ### Commuting bounded perturbations and scalar shifts -/

omit [CompleteSpace X] in
private theorem pow_comp_realOperator_of_comm {S : StronglyContinuousSemigroup X}
    {B : X →L[ℝ] X} (hcomm : ∀ s : ℝ, 0 ≤ s → B ∘L S.realOperator s = S.realOperator s ∘L B)
    (n : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    (B ^ n) ∘L S.realOperator s = S.realOperator s ∘L (B ^ n) := by
  induction n with
  | zero => simp [ContinuousLinearMap.one_def]
  | succ n ih =>
    calc (B ^ (n + 1)) ∘L S.realOperator s
        = (B ∘L B ^ n) ∘L S.realOperator s := by rw [pow_succ', ContinuousLinearMap.mul_def]
      _ = B ∘L ((B ^ n) ∘L S.realOperator s) := ContinuousLinearMap.comp_assoc _ _ _
      _ = B ∘L (S.realOperator s ∘L (B ^ n)) := by rw [ih]
      _ = (B ∘L S.realOperator s) ∘L (B ^ n) := (ContinuousLinearMap.comp_assoc _ _ _).symm
      _ = (S.realOperator s ∘L B) ∘L (B ^ n) := by rw [hcomm s hs]
      _ = S.realOperator s ∘L (B ∘L B ^ n) := ContinuousLinearMap.comp_assoc _ _ _
      _ = S.realOperator s ∘L (B ^ (n + 1)) := by
          have hmul : B ∘L B ^ n = B ^ (n + 1) :=
            (ContinuousLinearMap.mul_def B (B ^ n)).symm.trans (pow_succ' B n).symm
          rw [hmul]

/-- When `B` commutes with `S.realOperator s` at all nonnegative times `s ≥ 0`, every
Dyson–Phillips operator at `t ≥ 0` simplifies to `((t ^ n / n!) • B ^ n) ∘L S.realOperator t`. -/
theorem dysonTerm_eq_of_commutesWith (S : StronglyContinuousSemigroup X) (B : X →L[ℝ] X)
    (hcomm : ∀ s : ℝ, 0 ≤ s → B ∘L S.realOperator s = S.realOperator s ∘L B)
    (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    S.dysonTerm B n t = ((t ^ n / (n.factorial : ℝ)) • (B ^ n)) ∘L S.realOperator t := by
  induction n generalizing t with
  | zero =>
    ext x
    simp [ContinuousLinearMap.one_def]
  | succ n ih =>
    ext x
    rw [dysonTerm_succ_apply]
    have hcongr : ∀ s ∈ Set.Ioc 0 t,
        S.realOperator (t - s) (B (S.dysonTerm B n s x)) =
          ((s ^ n / (n.factorial : ℝ))) • ((B ^ (n + 1)) (S.realOperator t x)) := by
      intro s hs
      have hts : 0 ≤ t - s := sub_nonneg.mpr hs.2
      have hcomm1 : S.realOperator (t - s) (B ((B ^ n) (S.realOperator s x))) =
          (B ^ (n + 1)) (S.realOperator (t - s) (S.realOperator s x)) := by
        have hstep : B ((B ^ n) (S.realOperator s x)) = (B ^ (n + 1)) (S.realOperator s x) := by
          simp [pow_succ']
        rw [hstep]
        exact (DFunLike.congr_fun (pow_comp_realOperator_of_comm hcomm (n + 1) hts) _).symm
      rw [ih hs.1.le, ContinuousLinearMap.comp_apply, smul_apply, map_smul,
        map_smul, hcomm1, ← S.realOperator_add_apply (t - s) s hts hs.1.le x, sub_add_cancel]
    rw [setIntegral_congr_fun measurableSet_Ioc hcongr, integral_smul_const, integral_div,
      integral_pow_Ioc n ht]
    have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    simp only [ContinuousLinearMap.comp_apply, smul_apply]
    congr 1
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    field_simp [h1, h2]

/-- Closed-form Dyson–Phillips operators for a scalar shift perturbation `c • id`:
`S.dysonTerm (c • id) n t = ((c * t) ^ n / n!) • S.realOperator t` for `0 ≤ t`. -/
theorem dysonTerm_smul_id (S : StronglyContinuousSemigroup X) (c : ℝ) (n : ℕ) {t : ℝ}
    (ht : 0 ≤ t) :
    S.dysonTerm (c • ContinuousLinearMap.id ℝ X) n t =
      ((c * t) ^ n / (n.factorial : ℝ)) • S.realOperator t := by
  have hcomm : ∀ s : ℝ, 0 ≤ s →
      (c • ContinuousLinearMap.id ℝ X) ∘L S.realOperator s =
        S.realOperator s ∘L (c • ContinuousLinearMap.id ℝ X) := by
    intro _ _; ext x; simp
  rw [S.dysonTerm_eq_of_commutesWith (c • ContinuousLinearMap.id ℝ X) hcomm n ht]
  ext x
  have hpow : (c • ContinuousLinearMap.id ℝ X) ^ n = (c ^ n) • ContinuousLinearMap.id ℝ X := by
    rw [smul_pow, ← ContinuousLinearMap.one_def, one_pow]
  rw [ContinuousLinearMap.comp_apply, smul_apply, smul_apply, hpow, smul_apply,
    ContinuousLinearMap.id_apply, smul_smul, mul_pow]
  congr 1
  ring

end DysonPhillips

end StronglyContinuousSemigroup

end TauCeti.Semigroups

/-! ### Non-vacuous scalar and non-commuting witnesses -/

namespace Analysis.Semigroups

open TauCeti.Semigroups

section Witnesses

private theorem real_exp_eq_of_integral {t x : ℝ} (ht : 0 ≤ t) (c : ℝ) :
    (StronglyContinuousSemigroup.ofBounded (c • ContinuousLinearMap.id ℝ ℝ)).realOperator t x =
      Real.exp (c * t) * x := by
  rw [StronglyContinuousSemigroup.ofBounded_realOperator_apply_of_nonneg _ ht]
  have hsmul : (t • (c • ContinuousLinearMap.id ℝ ℝ)) x = (c * t) • x := by
    simp [smul_apply, smul_eq_mul]; ring
  rw [ContinuousLinearMap.exp_apply_of_apply_eq_smul _ hsmul, smul_eq_mul, Real.exp_eq_exp_ℝ]

/-- Scalar exponential witness for the Dyson–Phillips series on `ℝ`: perturbing the identity
semigroup by `c • id ℝ ℝ` yields `dysonTerm n t x = ((c * t)^n / n!) * x`, summing via the
Dyson–Phillips theorem to `exp (c * t) * x`. -/
theorem dysonTerm_id_smul_id_eq (c : ℝ) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    (∀ n : ℕ, (StronglyContinuousSemigroup.id ℝ).dysonTerm
        (c • ContinuousLinearMap.id ℝ ℝ) n t x =
      ((c * t) ^ n / (n.factorial : ℝ)) * x) ∧
    HasSum
      (fun n : ℕ ↦ (StronglyContinuousSemigroup.id ℝ).dysonTerm
        (c • ContinuousLinearMap.id ℝ ℝ) n t x)
      (Real.exp (c * t) * x) := by
  refine ⟨fun n ↦ ?_, ?_⟩
  · rw [(StronglyContinuousSemigroup.id ℝ).dysonTerm_smul_id c n ht,
      smul_apply, StronglyContinuousSemigroup.realOperator_def,
      StronglyContinuousSemigroup.id_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
  · set S0 := StronglyContinuousSemigroup.id ℝ
    set B : ℝ →L[ℝ] ℝ := c • ContinuousLinearMap.id ℝ ℝ
    set T := StronglyContinuousSemigroup.ofBounded B
    have hgen : T.generator = (B : ℝ →ₗ[ℝ] ℝ) +ᵥ S0.generator := by
      have heq : ∀ {A₁ A₂ : ℝ →ₗ.[ℝ] ℝ}, A₁ = A₂ →
          ∀ (y : ℝ) (h₁ : y ∈ A₁.domain) (h₂ : y ∈ A₂.domain),
            A₁ ⟨y, h₁⟩ = A₂ ⟨y, h₂⟩ := by
        rintro A₁ _ rfl y h₁ h₂
        rfl
      refine LinearPMap.ext ?_ ?_
      · simp [T, StronglyContinuousSemigroup.ofBounded_generator, S0]
      · intro y hy₁ hy₂
        have hy₂' : y ∈ S0.generator.domain := by
          simpa [LinearPMap.vadd_domain] using hy₂
        have hTval : T.generator ⟨y, hy₁⟩ = B y :=
          heq (StronglyContinuousSemigroup.ofBounded_generator B) y hy₁ trivial
        have hSval : S0.generator ⟨y, hy₂'⟩ = 0 :=
          heq (show S0.generator = 0 from StronglyContinuousSemigroup.id_generator_eq_zero)
            y hy₂' trivial
        rw [hTval, LinearPMap.vadd_apply, hSval, add_zero]
        rfl
    have hsum := S0.hasSum_dysonTerm_apply hgen t x
    rwa [real_exp_eq_of_integral ht c] at hsum

private noncomputable def diagExp2CLM (a b t : ℝ) :
    WithLp 2 (ℝ × ℝ) →L[ℝ] WithLp 2 (ℝ × ℝ) :=
  ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm :
      ℝ × ℝ →L[ℝ] WithLp 2 (ℝ × ℝ)).comp
    ((Real.exp (a * t) • WithLp.fstL 2 ℝ ℝ ℝ).prod
      (Real.exp (b * t) • WithLp.sndL 2 ℝ ℝ ℝ))

@[simp]
private theorem diagExp2CLM_fst (a b t : ℝ) (p : WithLp 2 (ℝ × ℝ)) :
    (diagExp2CLM a b t p).fst = Real.exp (a * t) * p.fst := by
  simp [diagExp2CLM]

@[simp]
private theorem diagExp2CLM_snd (a b t : ℝ) (p : WithLp 2 (ℝ × ℝ)) :
    (diagExp2CLM a b t p).snd = Real.exp (b * t) * p.snd := by
  simp [diagExp2CLM]

private noncomputable def diagExp2Semigroup (a b : ℝ) :
    StronglyContinuousSemigroup (WithLp 2 (ℝ × ℝ)) where
  toFun t := diagExp2CLM a b t
  map_zero' := by
    ext p : 1
    apply (WithLp.equiv 2 (ℝ × ℝ)).injective
    refine Prod.ext ?_ ?_ <;> simp [diagExp2CLM]
  map_add' s t := by
    ext p : 1
    apply (WithLp.equiv 2 (ℝ × ℝ)).injective
    refine Prod.ext ?_ ?_
    · change (diagExp2CLM a b (s + t : ℝ≥0) p).fst =
        (diagExp2CLM a b s (diagExp2CLM a b t p)).fst
      simp only [diagExp2CLM_fst, NNReal.coe_add, mul_add, Real.exp_add]; ring
    · change (diagExp2CLM a b (s + t : ℝ≥0) p).snd =
        (diagExp2CLM a b s (diagExp2CLM a b t p)).snd
      simp only [diagExp2CLM_snd, NNReal.coe_add, mul_add, Real.exp_add]; ring
  continuousAt_zero' p := by
    have hcont : Continuous (fun t : ℝ≥0 ↦ diagExp2CLM a b t p) := by
      have hc : Continuous (fun t : ℝ≥0 ↦
          (Real.exp (a * (t : ℝ)) * p.fst, Real.exp (b * (t : ℝ)) * p.snd)) :=
        Continuous.prodMk
          ((Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)).mul
            continuous_const)
          ((Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)).mul
            continuous_const)
      exact (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm.continuous.comp hc
    exact hcont.continuousAt

private theorem diagExp2Semigroup_realOperator (a b t : ℝ) (p : WithLp 2 (ℝ × ℝ)) :
    ((diagExp2Semigroup a b).realOperator t p).fst = Real.exp (a * max t 0) * p.fst ∧
    ((diagExp2Semigroup a b).realOperator t p).snd = Real.exp (b * max t 0) * p.snd := by
  rw [StronglyContinuousSemigroup.realOperator_def]
  change (diagExp2CLM a b (t.toNNReal : ℝ) p).fst = _ ∧
    (diagExp2CLM a b (t.toNNReal : ℝ) p).snd = _
  simp [diagExp2CLM, Real.coe_toNNReal']

private noncomputable def upperShift2CLM (c : ℝ) :
    WithLp 2 (ℝ × ℝ) →L[ℝ] WithLp 2 (ℝ × ℝ) :=
  ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm :
      ℝ × ℝ →L[ℝ] WithLp 2 (ℝ × ℝ)).comp
    ((c • WithLp.sndL 2 ℝ ℝ ℝ).prod (0 : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ))

@[simp]
private theorem upperShift2CLM_fst (c : ℝ) (p : WithLp 2 (ℝ × ℝ)) :
    (upperShift2CLM c p).fst = c * p.snd := by
  simp [upperShift2CLM]

@[simp]
private theorem upperShift2CLM_snd (c : ℝ) (p : WithLp 2 (ℝ × ℝ)) :
    (upperShift2CLM c p).snd = 0 := by
  simp [upperShift2CLM]

/-- Non-commuting nilpotent Dyson–Phillips witness on `WithLp 2 (ℝ × ℝ)`: for the diagonal
decay semigroup `S(t)(x₁, x₂) = (e^{-t} x₁, e^{-2t} x₂)` perturbed by the upper-triangular shift
`B(x₁, x₂) = (c x₂, 0)`, `B` does not commute with `S` (`S(1) B ≠ B S(1)`), every term with
`n ≥ 2` vanishes identically (`dysonTerm S B n t = 0`), and at `t ≥ 0` the first correction
equals `(c * (exp (-t) - exp (-2t)) * x₂, 0)` while `T(t)(x₁, x₂)` is the exact two-term sum
`S(t)(x₁, x₂) + dysonTerm S B 1 t (x₁, x₂)`. -/
theorem dysonPhillips_noncommuting_withLp_witness {c : ℝ} (hc : c ≠ 0) :
    ∃ (S T : StronglyContinuousSemigroup (WithLp 2 (ℝ × ℝ)))
      (B : WithLp 2 (ℝ × ℝ) →L[ℝ] WithLp 2 (ℝ × ℝ)),
      (∀ t : ℝ, 0 ≤ t → ∀ p : WithLp 2 (ℝ × ℝ),
        (S.realOperator t p).fst = Real.exp (-t) * p.fst ∧
        (S.realOperator t p).snd = Real.exp (-2 * t) * p.snd) ∧
      (∀ p : WithLp 2 (ℝ × ℝ), (B p).fst = c * p.snd ∧ (B p).snd = 0) ∧
      B ∘L S.realOperator 1 ≠ S.realOperator 1 ∘L B ∧
      (∀ n : ℕ, 2 ≤ n → ∀ t : ℝ, S.dysonTerm B n t = 0) ∧
      T.generator = (B : WithLp 2 (ℝ × ℝ) →ₗ[ℝ] WithLp 2 (ℝ × ℝ)) +ᵥ S.generator ∧
      (∀ {t : ℝ}, 0 ≤ t → ∀ p : WithLp 2 (ℝ × ℝ),
        ((S.dysonTerm B 1 t p).fst = c * (Real.exp (-t) - Real.exp (-2 * t)) * p.snd) ∧
        (S.dysonTerm B 1 t p).snd = 0) ∧
      (∀ {t : ℝ}, 0 ≤ t →
        T.realOperator t = S.realOperator t + S.dysonTerm B 1 t) := by
  let S : StronglyContinuousSemigroup (WithLp 2 (ℝ × ℝ)) := diagExp2Semigroup (-1) (-2)
  let B : WithLp 2 (ℝ × ℝ) →L[ℝ] WithLp 2 (ℝ × ℝ) := upperShift2CLM c
  have hS_formula : ∀ t : ℝ, 0 ≤ t → ∀ p : WithLp 2 (ℝ × ℝ),
      (S.realOperator t p).fst = Real.exp (-t) * p.fst ∧
      (S.realOperator t p).snd = Real.exp (-2 * t) * p.snd := fun t ht p ↦ by
    have h := diagExp2Semigroup_realOperator (-1) (-2) t p
    simpa [S, max_eq_left ht] using h
  have hB_formula : ∀ p : WithLp 2 (ℝ × ℝ), (B p).fst = c * p.snd ∧ (B p).snd = 0 :=
    fun p ↦ ⟨upperShift2CLM_fst c p, upperShift2CLM_snd c p⟩
  have hnoncomm : B ∘L S.realOperator 1 ≠ S.realOperator 1 ∘L B := by
    intro heq
    have h1 := DFunLike.congr_fun heq (WithLp.toLp 2 (0, 1))
    have hfst := congrArg (fun p : WithLp 2 (ℝ × ℝ) ↦ p.fst) h1
    simp only [ContinuousLinearMap.comp_apply] at hfst
    rw [upperShift2CLM_fst] at hfst
    have hL : (S.realOperator 1 (WithLp.toLp 2 (0, 1))).snd = Real.exp (-2) := by
      have hs := (diagExp2Semigroup_realOperator (-1) (-2) 1 (WithLp.toLp 2 (0, 1))).2
      simpa [S] using hs
    have hR : (S.realOperator 1 (B (WithLp.toLp 2 (0, 1)))).fst = c * Real.exp (-1) := by
      have hf := (diagExp2Semigroup_realOperator (-1) (-2) 1 (B (WithLp.toLp 2 (0, 1)))).1
      simpa [S, B, mul_comm] using hf
    rw [hL, hR] at hfst
    have hdiff : Real.exp (-2) ≠ Real.exp (-1) := (Real.exp_lt_exp.mpr (by norm_num)).ne
    exact hdiff (mul_left_cancel₀ hc hfst)
  have h2 : ∀ t : ℝ, S.dysonTerm B 2 t = 0 := fun t ↦ by
    ext p : 1
    rw [StronglyContinuousSemigroup.dysonTerm_succ_apply]
    have hzero_integrand : ∀ s : ℝ,
        S.realOperator (t - s) (B (S.dysonTerm B 1 s p)) = 0 := fun s ↦ by
      have hsnd : (S.dysonTerm B 1 s p).snd = 0 := by
        have hint1 : IntegrableOn
            (fun r ↦ S.realOperator (s - r) (B (S.realOperator r p))) (Set.Ioc 0 s) volume :=
          S.integrableOn_dyson_step B (S.realOperator_continuousOn_Ici p) s
        change (WithLp.sndL 2 ℝ ℝ ℝ) (S.dysonTerm B 1 s p) = 0
        rw [StronglyContinuousSemigroup.dysonTerm_one_apply,
          ← (WithLp.sndL 2 ℝ ℝ ℝ).integral_comp_comm hint1]
        have hpt0 : ∀ r : ℝ,
            (WithLp.sndL 2 ℝ ℝ ℝ) (S.realOperator (s - r) (B (S.realOperator r p))) = 0 := by
          intro r
          change (S.realOperator (s - r) (B (S.realOperator r p))).snd = 0
          rw [(diagExp2Semigroup_realOperator (-1) (-2) (s - r) (B (S.realOperator r p))).2,
            upperShift2CLM_snd, mul_zero]
        exact integral_eq_zero_of_ae (ae_of_all _ fun r ↦ hpt0 r)
      have hBsnd : B (S.dysonTerm B 1 s p) = 0 := by
        apply (WithLp.equiv 2 (ℝ × ℝ)).injective
        refine Prod.ext ?_ (by simp [B])
        change (B (S.dysonTerm B 1 s p)).fst = 0
        rw [upperShift2CLM_fst, hsnd, mul_zero]
      rw [hBsnd, map_zero]
    exact integral_eq_zero_of_ae (ae_of_all _ fun s ↦ hzero_integrand s)
  have hge2 : ∀ n : ℕ, 2 ≤ n → ∀ t : ℝ, S.dysonTerm B n t = 0 := by
    intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    induction k with
    | zero => simpa using h2
    | succ k ih =>
      intro t; ext p
      rw [← add_assoc, StronglyContinuousSemigroup.dysonTerm_succ_apply]
      exact integral_eq_zero_of_ae (ae_of_all _ fun s ↦ by
        simp only [Pi.zero_apply, ih (by omega) s, zero_apply, map_zero])
  obtain ⟨ω, M, hb⟩ := S.existsGrowthBound
  obtain ⟨T, hgen, _, hsum⟩ := S.exists_stronglyContinuousSemigroup_hasSum_dysonTerm hb B
  refine ⟨S, T, B, hS_formula, hB_formula, hnoncomm, hge2, hgen, ?_, ?_⟩
  · intro t ht p
    have hint1 : IntegrableOn
        (fun s ↦ S.realOperator (t - s) (B (S.realOperator s p))) (Set.Ioc 0 t) volume :=
      S.integrableOn_dyson_step B (S.realOperator_continuousOn_Ici p) t
    refine ⟨?_, ?_⟩
    · change (WithLp.fstL 2 ℝ ℝ ℝ) (S.dysonTerm B 1 t p) = _
      rw [StronglyContinuousSemigroup.dysonTerm_one_apply,
        ← (WithLp.fstL 2 ℝ ℝ ℝ).integral_comp_comm hint1]
      have hpt : ∀ s ∈ Set.Ioc 0 t,
          (WithLp.fstL 2 ℝ ℝ ℝ) (S.realOperator (t - s) (B (S.realOperator s p))) =
            (c * p.snd * Real.exp (-t)) * Real.exp (-s) := by
        intro s hs
        change (S.realOperator (t - s) (B (S.realOperator s p))).fst = _
        rw [(diagExp2Semigroup_realOperator (-1) (-2) (t - s) _).1,
          upperShift2CLM_fst, (diagExp2Semigroup_realOperator (-1) (-2) s p).2,
          max_eq_left (sub_nonneg.mpr hs.2), max_eq_left hs.1.le]
        have hexp : Real.exp (-1 * (t - s)) * Real.exp (-2 * s) =
            Real.exp (-t) * Real.exp (-s) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        calc Real.exp (-1 * (t - s)) * (c * (Real.exp (-2 * s) * p.snd))
            = c * p.snd * (Real.exp (-1 * (t - s)) * Real.exp (-2 * s)) := by ring
          _ = (c * p.snd * Real.exp (-t)) * Real.exp (-s) := by rw [hexp]; ring
      rw [setIntegral_congr_fun measurableSet_Ioc hpt, integral_const_mul,
        ← intervalIntegral.integral_of_le ht,
        intervalIntegral.integral_comp_neg (f := Real.exp), integral_exp,
        neg_zero, Real.exp_zero]
      have hexp : Real.exp (-t) * (1 - Real.exp (-t)) =
          Real.exp (-t) - Real.exp (-2 * t) := by
        rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
      calc (c * p.snd * Real.exp (-t)) * (1 - Real.exp (-t))
          = c * p.snd * (Real.exp (-t) * (1 - Real.exp (-t))) := by ring
        _ = c * (Real.exp (-t) - Real.exp (-2 * t)) * p.snd := by rw [hexp]; ring
    · change (WithLp.sndL 2 ℝ ℝ ℝ) (S.dysonTerm B 1 t p) = 0
      rw [StronglyContinuousSemigroup.dysonTerm_one_apply,
        ← (WithLp.sndL 2 ℝ ℝ ℝ).integral_comp_comm hint1]
      have hpt : ∀ s : ℝ,
          (WithLp.sndL 2 ℝ ℝ ℝ) (S.realOperator (t - s) (B (S.realOperator s p))) = 0 := by
        intro s
        change (S.realOperator (t - s) (B (S.realOperator s p))).snd = 0
        rw [(diagExp2Semigroup_realOperator (-1) (-2) (t - s) _).2,
          upperShift2CLM_snd, mul_zero]
      exact integral_eq_zero_of_ae (ae_of_all _ fun s ↦ hpt s)
  · intro t _
    rw [← (hsum t).tsum_eq, tsum_eq_sum (s := Finset.range 2)]
    · simp [Finset.sum_range_succ]
    · intro n hn
      exact hge2 n (by simp only [Finset.mem_range, not_lt] at hn; exact hn) t

end Witnesses

end Analysis.Semigroups

end
