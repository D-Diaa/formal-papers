module

public import PaperLib.NumberTheory.ModularForms.Congruence.ShimuraMultiplier
public import Mathlib.NumberTheory.ModularForms.QExpansion

import TauCeti.Analysis.Complex.Sqrt
import TauCeti.Data.ZMod.FinEquiv
import TauCeti.NumberTheory.Modular.ConjugateTranslation
import TauCeti.NumberTheory.ModularForms.JacobiTheta.OneVariable
import TauCeti.NumberTheory.ModularForms.QExpansion.Basic
import TauCeti.Topology.Algebra.InfiniteSum.NatInt

/-!
# Half-Integral Weight Theta Series and Arithmetic-Progression Projection

infrastructure for half-integral weight theta series and arithmetic-progression
projection operators on $\Gamma_0(4)$ and $\Gamma_0(4 a^2)$, built on
`PaperLib.NumberTheory.ModularForms.Congruence.ShimuraMultiplier`:

1. **Coset and rescaled theta series**: `ModularForm.thetaSeriesAB`, holomorphy, continuity,
   periodicity, $q$-expansion coefficients `ModularForm.qExpansion_cosetTheta_coeff`,
   `ModularForm.qExpansion_thetaSeriesOne_coeff_zero`, cusp asymptotics and boundedness
   (`ModularForm.cosetTheta_slash_asymptotic`, `ModularForm.cosetTheta_slash_isBoundedAtImInfty`,
   `ModularForm.thetaSeriesOne_slash_asymptotic`,
   `ModularForm.thetaSeriesOne_slash_isBoundedAtImInfty`), and the $S$-sharpness witness
   `ModularForm.not_modular_thetaSeriesOne_S`.
2. **Arithmetic-progression projection operator $S_{a, b}$**: `ModularForm.progProj`, linearity,
   holomorphy, continuity, periodicity, Fourier projection `ModularForm.qExpansion_progProj_coeff`,
   coset theta decomposition `ModularForm.progProj_thetaSeriesOne_eq_sum_cosetTheta`, constant-term
   identity `ModularForm.qExpansion_progProj_zero_thetaSeriesOne_coeff_zero`, the
   $\Gamma_0(4 a^2)$ transformation theorem `ModularForm.progProj_smul_of_gamma0_four_modularity`,
   and cusp asymptotic stability `ModularForm.progProj_slash_asymptotic`.

## Main declarations

- `ModularForm.thetaSeriesAB`, `ModularForm.qExpansion_cosetTheta_coeff`,
  `ModularForm.qExpansion_thetaSeriesOne_coeff_zero`,
  `ModularForm.cosetTheta_slash_asymptotic`, `ModularForm.cosetTheta_slash_isBoundedAtImInfty`,
  `ModularForm.thetaSeriesOne_slash_asymptotic`,
  `ModularForm.thetaSeriesOne_slash_isBoundedAtImInfty`,
  `ModularForm.not_modular_thetaSeriesOne_S`.
- `ModularForm.progProj`, `ModularForm.qExpansion_progProj_coeff`,
  `ModularForm.progProj_thetaSeriesOne_eq_sum_cosetTheta`,
  `ModularForm.qExpansion_progProj_zero_thetaSeriesOne_coeff_zero`,
  `ModularForm.progProj_smul_of_gamma0_four_modularity`,
  `ModularForm.progProj_slash_asymptotic`.
-/

public noncomputable section

open Complex Filter Topology Asymptotics
open UpperHalfPlane hiding I
open scoped Real Manifold MatrixGroups ModularForm CongruenceSubgroup

namespace ModularForm

/-! ### 1. Coset Theta Series, Asymptotics, and $q$-Expansions -/

section CosetTheta

/-- The rescaled coset theta series $\theta_{a, b}(\tau / a)$ for $a > 0$, and $0$ for $a = 0$. -/
def thetaSeriesAB (a : ℕ) (b : ℤ) (τ : ℍ) : ℂ :=
  if a = 0 then 0
  else ∑' k : ℤ, cexp (2 * π * I * (((a : ℤ) * k + b : ℤ) : ℂ) ^ 2 * (τ : ℂ) / (a : ℂ))

/-- Defining formula for `ModularForm.thetaSeriesAB`. -/
theorem thetaSeriesAB_def (a : ℕ) (b : ℤ) (τ : ℍ) :
    thetaSeriesAB a b τ =
      if a = 0 then 0
      else ∑' k : ℤ, cexp (2 * π * I * (((a : ℤ) * k + b : ℤ) : ℂ) ^ 2 * (τ : ℂ) / (a : ℂ)) := by
  rfl

@[simp, grind =]
theorem thetaSeriesAB_zero_left (b : ℤ) (τ : ℍ) : thetaSeriesAB 0 b τ = 0 := by
  exact ite_eq_left rfl

/-- For $a > 0$, `thetaSeriesAB a b τ` equals `cosetTheta a b` evaluated at $\tau / a$. -/
theorem thetaSeriesAB_eq_cosetTheta_div {a : ℕ} (ha : 0 < a) (b : ℤ) (τ : ℍ) :
    thetaSeriesAB a b τ = cosetTheta a b (ofComplex ((τ : ℂ) / (a : ℂ))) := by
  have him : 0 < ((τ : ℂ) / (a : ℂ)).im := by
    rw [← ofReal_natCast, div_ofReal_im]; exact div_pos τ.im_pos (Nat.cast_pos.mpr ha)
  have hcoe : ((ofComplex ((τ : ℂ) / (a : ℂ)) : ℍ) : ℂ) = (τ : ℂ) / (a : ℂ) := by
    rw [ofComplex_apply_of_im_pos him]
  rw [thetaSeriesAB_def, ite_eq_right ha.ne', cosetTheta_def, hcoe]
  exact tsum_congr fun k ↦ by congr 1; ring

private lemma cosetTheta_term_eq_jacobiTheta₂_term' (a : ℕ) (β : ℤ) (τ : ℍ) (k : ℤ) :
    cexp (2 * π * I * (((a : ℤ) * k + β : ℤ) : ℂ) ^ 2 * (τ : ℂ)) =
      cexp (2 * π * I * (β : ℂ) ^ 2 * (τ : ℂ)) *
        jacobiTheta₂_term k (2 * (a : ℂ) * (β : ℂ) * (τ : ℂ)) (2 * (a : ℂ) ^ 2 * (τ : ℂ)) := by
  rw [jacobiTheta₂_term, ← Complex.exp_add]; congr 1; push_cast; ring

private lemma cosetTheta_eq_mul_jacobiTheta₂ (a : ℕ) (β : ℤ) (τ : ℍ) :
    cosetTheta a β τ =
      cexp (2 * π * I * (β : ℂ) ^ 2 * (τ : ℂ)) *
        jacobiTheta₂ (2 * (a : ℂ) * (β : ℂ) * (τ : ℂ)) (2 * (a : ℂ) ^ 2 * (τ : ℂ)) := by
  rw [cosetTheta_def, jacobiTheta₂, ← tsum_mul_left]
  exact tsum_congr (cosetTheta_term_eq_jacobiTheta₂_term' a β τ)

private lemma im_two_mul_sq_mul_pos' {a : ℕ} (ha : 0 < a) (τ : ℍ) :
    0 < (2 * (a : ℂ) ^ 2 * (τ : ℂ)).im := by
  rw [show 2 * (a : ℂ) ^ 2 * (τ : ℂ) = ((2 * (a : ℝ) ^ 2 : ℝ) : ℂ) * (τ : ℂ) by push_cast; ring,
    im_ofReal_mul]
  exact mul_pos (by positivity) τ.im_pos

/-- `cosetTheta a β` is holomorphic on $\mathbb{H}$. -/
theorem cosetTheta_mdifferentiable (a : ℕ) (β : ℤ) : MDiff (cosetTheta a β) := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · have h0 : cosetTheta 0 β = 0 := by
      ext τ; rw [cosetTheta_eq_mul_jacobiTheta₂]
      simp [jacobiTheta₂_undef _ (by simp : (0 : ℂ).im ≤ 0)]
    rw [h0]; exact mdifferentiable_const
  · intro τ
    have h1 := (hasFDerivAt_jacobiTheta₂ (2 * (a : ℂ) * (β : ℂ) * (τ : ℂ))
      (im_two_mul_sq_mul_pos' ha τ)).differentiableAt
    have h2 : DifferentiableAt ℂ
        (fun z : ℂ ↦ (2 * (a : ℂ) * (β : ℂ) * z, 2 * (a : ℂ) ^ 2 * z)) (τ : ℂ) :=
      (differentiableAt_id.const_mul _).prodMk (differentiableAt_id.const_mul _)
    have hcomp : DifferentiableAt ℂ
        (fun z : ℂ ↦ jacobiTheta₂ (2 * (a : ℂ) * (β : ℂ) * z) (2 * (a : ℂ) ^ 2 * z)) (τ : ℂ) := by
      simpa only [Function.comp_def] using h1.comp (τ : ℂ) h2
    have hmul := ((differentiableAt_id.const_mul (2 * π * I * (β : ℂ) ^ 2)).cexp).mul hcomp
    rw [show cosetTheta a β = (fun z : ℂ ↦ cexp (2 * π * I * (β : ℂ) ^ 2 * z) *
        jacobiTheta₂ (2 * (a : ℂ) * (β : ℂ) * z) (2 * (a : ℂ) ^ 2 * z)) ∘ (↑) from
      funext (cosetTheta_eq_mul_jacobiTheta₂ a β)]
    exact hmul.mdifferentiableAt.comp τ τ.mdifferentiable_coe

/-- `cosetTheta a β` is continuous on $\mathbb{H}$. -/
theorem cosetTheta_continuous (a : ℕ) (β : ℤ) : Continuous (cosetTheta a β) :=
  (cosetTheta_mdifferentiable a β).continuous

/-- `cosetTheta a β` is invariant under integer translations $\tau \mapsto \tau + m$. -/
theorem cosetTheta_vadd_int (a : ℕ) (β : ℤ) (m : ℤ) (τ : ℍ) :
    cosetTheta a β ((m : ℝ) +ᵥ τ) = cosetTheta a β τ := by
  rw [cosetTheta_def, cosetTheta_def]
  exact tsum_congr fun k ↦ by
    rw [UpperHalfPlane.coe_vadd, show 2 * π * I * (((a : ℤ) * k + β : ℤ) : ℂ) ^ 2 *
        (((m : ℝ) : ℂ) + (τ : ℂ)) =
        2 * π * I * (((a : ℤ) * k + β : ℤ) : ℂ) ^ 2 * (τ : ℂ) +
          ((((a : ℤ) * k + β) ^ 2 * m : ℤ) : ℂ) * (2 * π * I) by push_cast; ring,
      cexp_add_int_mul_two_pi_I]

@[simp, grind =]
theorem cosetTheta_periodic (a : ℕ) (β : ℤ) (τ : ℍ) :
    cosetTheta a β ((1 : ℝ) +ᵥ τ) = cosetTheta a β τ := by
  simpa using cosetTheta_vadd_int a β 1 τ

/-- `cosetTheta a β ∘ ofComplex` is $1$-periodic on $\mathbb{C}$. -/
theorem cosetTheta_periodic_comp_ofComplex (a : ℕ) (β : ℤ) :
    Function.Periodic (cosetTheta a β ∘ ofComplex) 1 :=
  UpperHalfPlane.periodic_comp_ofComplex (cosetTheta_periodic a β)

@[simp, grind =]
theorem cosetTheta_neg (a : ℕ) (β : ℤ) (τ : ℍ) : cosetTheta a (-β) τ = cosetTheta a β τ := by
  rw [cosetTheta_def, cosetTheta_def, ← (Equiv.neg ℤ).tsum_eq]
  exact tsum_congr fun k ↦ by congr 1; simp only [Equiv.neg_apply]; push_cast; ring

/-- `cosetTheta a β` depends on $\beta$ only modulo $a$. -/
theorem cosetTheta_congr_modEq {a : ℕ} {β₁ β₂ : ℤ} (h : β₁ ≡ β₂ [ZMOD a]) (τ : ℍ) :
    cosetTheta a β₁ τ = cosetTheta a β₂ τ := by
  obtain ⟨q, hq⟩ := h.symm.dvd
  rw [cosetTheta_def, cosetTheta_def, ← (Equiv.subRight q).tsum_eq]
  exact tsum_congr fun k ↦ by
    congr 1; simp only [Equiv.subRight_apply, show β₁ = β₂ + (a : ℤ) * q by linarith]
    push_cast; ring

/-- The unary theta series `thetaSeriesOne τ` equals Mathlib's `jacobiTheta (2 * τ)`. -/
theorem thetaSeriesOne_eq_jacobiTheta (τ : ℍ) :
    thetaSeriesOne τ = jacobiTheta (2 * (τ : ℂ)) := by
  rw [thetaSeriesOne_def, cosetTheta_def, jacobiTheta]
  exact tsum_congr fun k ↦ by congr 1; push_cast; ring

private lemma cosetTheta_bound_atImInfty {a : ℕ} (ha : 0 < a) (β : ℤ) :
    ∃ d₀ : ℂ, (fun τ : ℍ ↦ cosetTheta a β τ - d₀) =O[atImInfty]
      (fun τ : ℍ ↦ Real.exp (-2 * π * τ.im)) := by
  set β' : ℤ := β % (a : ℤ)
  rw [show cosetTheta a β = cosetTheta a β' from
    funext fun τ ↦ cosetTheta_congr_modEq (Int.mod_modEq β (a : ℤ)).symm τ]
  have haZ : (0 : ℤ) < (a : ℤ) := Nat.cast_pos.mpr ha
  have hβ_nn : 0 ≤ β' := Int.emod_nonneg β haZ.ne'
  have hβ_lt : β' < (a : ℤ) := Int.emod_lt_of_pos β haZ
  rcases eq_or_lt_of_le hβ_nn with h0 | hpos
  · refine ⟨1, ?_⟩
    rw [show (fun τ : ℍ ↦ cosetTheta a β' τ - 1) =
        fun τ : ℍ ↦ jacobiTheta (2 * (a : ℂ) ^ 2 * (τ : ℂ)) - 1 by
      ext τ; rw [← h0, cosetTheta_def, jacobiTheta]; congr 1
      exact tsum_congr fun k ↦ by congr 1; push_cast; ring]
    have him (τ : ℍ) : (2 * (a : ℂ) ^ 2 * (τ : ℂ)).im = 2 * (a : ℝ) ^ 2 * τ.im := by
      rw [show 2 * (a : ℂ) ^ 2 * (τ : ℂ) = ((2 * (a : ℝ) ^ 2 : ℝ) : ℂ) * (τ : ℂ) by push_cast; ring,
        im_ofReal_mul, UpperHalfPlane.coe_im]
    have ht : Tendsto (fun τ : ℍ ↦ 2 * (a : ℂ) ^ 2 * (τ : ℂ))
        atImInfty (comap Complex.im atTop) := by
      rw [tendsto_comap_iff, show (Complex.im ∘ fun τ : ℍ ↦ 2 * (a : ℂ) ^ 2 * (τ : ℂ)) =
        fun τ : ℍ ↦ (2 * (a : ℝ) ^ 2) * τ.im from funext him]
      exact (tendsto_comap (f := UpperHalfPlane.im)).const_mul_atTop (by positivity)
    refine (isBigO_at_im_infty_jacobiTheta_sub_one.comp_tendsto ht).trans (IsBigO.of_bound 1 ?_)
    filter_upwards [preimage_mem_comap (Ici_mem_atTop (0 : ℝ))] with τ (hτ : 0 ≤ τ.im)
    simp only [Function.comp_apply, one_mul, Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.exp_le_exp, him]
    have ha1 : (1 : ℝ) ≤ (a : ℝ) ^ 2 := by exact_mod_cast Nat.one_le_pow 2 a ha
    have hpi : 0 ≤ 2 * π * τ.im := by positivity [Real.pi_pos]
    nlinarith
  · refine ⟨0, IsBigO.of_bound (2 / (1 - Real.exp (-2 * π))) ?_⟩
    filter_upwards [preimage_mem_comap (Ici_mem_atTop (1 : ℝ))] with τ (hτ : 1 ≤ τ.im)
    simp only [sub_zero, Real.norm_of_nonneg (Real.exp_pos _).le]
    set r : ℝ := Real.exp (-2 * π * τ.im)
    have hr0 : 0 ≤ r := (Real.exp_pos _).le
    have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
    have hr_le : r ≤ Real.exp (-2 * π) := Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
    have hbd (k : ℤ) : ‖cexp (2 * π * I * (((a : ℤ) * k + β' : ℤ) : ℂ) ^ 2 * (τ : ℂ))‖ ≤
        r ^ ((a : ℤ) * k + β').natAbs := by
      have h := norm_exp_mul_sq_le (by simp [τ.im_pos] : 0 < (2 * (τ : ℂ)).im) ((a : ℤ) * k + β')
      rw [show (2 * (τ : ℂ)).im = 2 * τ.im by simp,
        show π * I * (((a : ℤ) * k + β' : ℤ) : ℂ) ^ 2 * (2 * (τ : ℂ)) =
          2 * π * I * (((a : ℤ) * k + β' : ℤ) : ℂ) ^ 2 * (τ : ℂ) by ring,
        show -π * (2 * τ.im) = -2 * π * τ.im by ring] at h
      exact h
    have hgeom : HasSum (fun n : ℕ ↦ r ^ (n + 1)) (r / (1 - r)) := by
      have hr_ne : r ≠ 0 := Real.exp_ne_zero _
      simp_rw [pow_succ', div_eq_mul_inv, hasSum_mul_left_iff hr_ne]
      exact hasSum_geometric_of_lt_one hr0 hr1
    let maj : ℤ → ℝ := Int.rec (fun n ↦ r ^ (n + 1)) (fun n ↦ r ^ (n + 1))
    have hmaj_sum : HasSum maj (r / (1 - r) + r / (1 - r)) := hgeom.int_rec hgeom
    have hle_maj (k : ℤ) :
        ‖cexp (2 * π * I * (((a : ℤ) * k + β' : ℤ) : ℂ) ^ 2 * (τ : ℂ))‖ ≤ maj k := by
      cases k with
      | ofNat n =>
        refine (hbd (Int.ofNat n)).trans (pow_le_pow_of_le_one hr0 hr1.le ?_)
        rw [Int.ofNat_eq_natCast]
        have : (n : ℤ) + 1 ≤ (a : ℤ) * (n : ℤ) + β' := by nlinarith
        omega
      | negSucc n =>
        refine (hbd (Int.negSucc n)).trans (pow_le_pow_of_le_one hr0 hr1.le ?_)
        rw [Int.negSucc_eq]
        have : (a : ℤ) * -((n : ℤ) + 1) + β' ≤ -((n : ℤ) + 1) := by nlinarith
        omega
    have htsum_le : ‖cosetTheta a β' τ‖ ≤ 2 * (r / (1 - r)) := by
      have h1 := norm_tsum_le_tsum_norm (summable_cosetTheta ha β' τ).norm
      have h2 := (summable_cosetTheta ha β' τ).norm.tsum_mono hmaj_sum.summable hle_maj
      rw [hmaj_sum.tsum_eq] at h2; rw [cosetTheta_def]; linarith [h1.trans h2]
    have hdenom : 0 < 1 - Real.exp (-2 * π) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos]))
    have hdenom_le : 1 - Real.exp (-2 * π) ≤ 1 - r := by linarith
    calc ‖cosetTheta a β' τ‖ ≤ 2 * (r / (1 - r)) := htsum_le
      _ = 2 / (1 - r) * r := by ring
      _ ≤ 2 / (1 - Real.exp (-2 * π)) * r := by gcongr

private lemma isBoundedAtImInfty_of_sub_const_isBigO {f : ℍ → ℂ} {d₀ : ℂ} {g : ℍ → ℝ}
    (hfg : (fun τ ↦ f τ - d₀) =O[atImInfty] g) (hg : g =O[atImInfty] (fun _ : ℍ ↦ (1 : ℝ))) :
    IsBoundedAtImInfty f := by
  have hc : (fun _ : ℍ ↦ d₀) =O[atImInfty] (fun _ : ℍ ↦ (1 : ℝ)) :=
    IsBigO.of_bound ‖d₀‖ (Eventually.of_forall fun _ ↦ by simp)
  have hsum := (hfg.trans hg).add hc
  rwa [show (fun τ : ℍ ↦ f τ - d₀ + d₀) = f from funext fun _ ↦ sub_add_cancel _ _] at hsum

/-- For $a > 0$, `cosetTheta a β` is bounded at $i\infty$. -/
theorem cosetTheta_isBoundedAtImInfty {a : ℕ} (ha : 0 < a) (β : ℤ) :
    IsBoundedAtImInfty (cosetTheta a β) := by
  obtain ⟨d₀, hd₀⟩ := cosetTheta_bound_atImInfty ha β
  refine isBoundedAtImInfty_of_sub_const_isBigO hd₀ (IsBigO.of_bound 1 ?_)
  filter_upwards [preimage_mem_comap (Ici_mem_atTop (0 : ℝ))] with τ (hτ : 0 ≤ τ.im)
  rw [one_mul, Real.norm_of_nonneg (Real.exp_pos _).le, norm_one]
  exact Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos])

/-- The $n$-th $q$-expansion coefficient of `cosetTheta a β` ($a > 0$) counts integers
$m \in [-n, n]$ with $m^2 = n$ and $m \equiv \beta \pmod a$. -/
theorem qExpansion_cosetTheta_coeff {a : ℕ} (ha : 0 < a) (β : ℤ) (n : ℕ) :
    (qExpansion 1 (cosetTheta a β)).coeff n =
      (((Finset.Icc (-(n : ℤ)) (n : ℤ)).filter
        (fun m : ℤ ↦ m ^ 2 = (n : ℤ) ∧ m ≡ β [ZMOD a])).card : ℂ) := by
  let S (m : ℕ) : Finset ℤ :=
    (Finset.Icc (-(m : ℤ)) (m : ℤ)).filter (fun x : ℤ ↦ x ^ 2 = (m : ℤ) ∧ x ≡ β [ZMOD a])
  have hana : AnalyticAt ℂ (cuspFunction 1 (cosetTheta a β)) 0 :=
    analyticAt_cuspFunction_zero one_pos (cosetTheta_periodic_comp_ofComplex a β)
      (cosetTheta_mdifferentiable a β) (cosetTheta_isBoundedAtImInfty ha β)
  symm
  refine TauCeti.UpperHalfPlane.qExpansion_coeff_unique one_pos hana
    (c := fun m : ℕ ↦ ((S m).card : ℂ)) (fun τ ↦ ?_) n
  let g : ℤ → ℕ := fun k ↦ ((a : ℤ) * k + β).natAbs ^ 2
  have hsum : HasSum (fun k : ℤ ↦ Function.Periodic.qParam 1 (τ : ℂ) ^ g k) (cosetTheta a β τ) := by
    rw [cosetTheta_def]
    exact (summable_cosetTheta ha β τ).hasSum.congr_fun fun k ↦ by
      rw [Function.Periodic.qParam, ofReal_one, div_one, ← Complex.exp_nat_mul]; congr 1
      have hsq : ((g k : ℕ) : ℂ) = (((a : ℤ) * k + β : ℤ) : ℂ) ^ 2 := by
        dsimp [g]
        rw [Nat.cast_pow, ← Int.cast_natCast, ← Int.cast_pow, Int.natAbs_sq, Int.cast_pow]
      rw [hsq]; ring
  refine (hsum.tsum_fiberwise g).congr_fun fun m ↦ ?_
  have hbij : (g ⁻¹' {m}) ≃ S m :=
    { toFun := fun x ↦ ⟨(a : ℤ) * x.1 + β, by
        have hx : ((a : ℤ) * x.1 + β).natAbs ^ 2 = m := x.2
        have hsq : ((a : ℤ) * x.1 + β) ^ 2 = (m : ℤ) := by rw [← Int.natAbs_sq]; exact_mod_cast hx
        have hle : ((a : ℤ) * x.1 + β).natAbs ≤ m := (Nat.le_self_pow two_ne_zero _).trans_eq hx
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hsq,
          Int.modEq_iff_dvd.mpr ⟨-x.1, by ring⟩⟩⟩
      invFun := fun y ↦ ⟨(y.1 - β) / (a : ℤ), by
        have hy := (Finset.mem_filter.mp y.2).2
        obtain ⟨q, hq⟩ := hy.2.symm.dvd
        have hmul : (a : ℤ) * ((y.1 - β) / (a : ℤ)) + β = y.1 := by
          rw [Int.mul_ediv_cancel' ⟨q, by linarith⟩]; ring
        change ((a : ℤ) * ((y.1 - β) / (a : ℤ)) + β).natAbs ^ 2 = m
        rw [hmul]; exact_mod_cast (Int.natAbs_sq y.1).trans hy.1⟩
      left_inv := fun x ↦ by
        ext; dsimp; rw [add_sub_cancel_right]
        exact Int.mul_ediv_cancel_left x.1 (Nat.cast_ne_zero.mpr ha.ne')
      right_inv := fun y ↦ by
        ext; dsimp; obtain ⟨q, hq⟩ := (Finset.mem_filter.mp y.2).2.2.symm.dvd
        rw [Int.mul_ediv_cancel' ⟨q, by linarith⟩]; ring }
  simp_rw [show ∀ x : g ⁻¹' {m}, Function.Periodic.qParam 1 (τ : ℂ) ^ g x.1 =
    Function.Periodic.qParam 1 (τ : ℂ) ^ m from fun x ↦ by rw [x.2]]
  rw [hbij.tsum_eq (fun _ : S m ↦ Function.Periodic.qParam 1 (τ : ℂ) ^ m), tsum_fintype,
    Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, smul_eq_mul]

@[simp, grind =]
theorem qExpansion_thetaSeriesOne_coeff_zero : (qExpansion 1 thetaSeriesOne).coeff 0 = 1 := by
  rw [show thetaSeriesOne = cosetTheta 1 0 from funext thetaSeriesOne_def,
    qExpansion_cosetTheta_coeff one_pos 0 0]
  have hcard : ((Finset.Icc (-(0 : ℤ)) (0 : ℤ)).filter
      (fun m : ℤ ↦ m ^ 2 = (0 : ℤ) ∧ m ≡ 0 [ZMOD (1 : ℕ)])).card = 1 := by decide
  simpa using congrArg (Nat.cast : ℕ → ℂ) hcard

private lemma isBigO_exp_neg_rpow_neg_half {p : ℝ} (hp : 0 < p) :
    (fun τ : ℍ ↦ Real.exp (-p * τ.im)) =O[atImInfty]
      (fun τ : ℍ ↦ (τ.im : ℝ) ^ (-(1 / 2 : ℝ))) := by
  rw [isBigO_iff]; refine ⟨p⁻¹, ?_⟩
  filter_upwards [preimage_mem_comap (Ici_mem_atTop (1 : ℝ))] with τ (hτ : 1 ≤ τ.im)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)]
  have hle1 : (τ.im : ℝ)⁻¹ ≤ (τ.im : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [show (τ.im : ℝ)⁻¹ = (τ.im : ℝ) ^ (-1 : ℝ) by rw [Real.rpow_neg_one]]
    exact Real.rpow_le_rpow_of_exponent_le hτ (by norm_num)
  have hexp : Real.exp (-p * τ.im) ≤ (p * τ.im)⁻¹ := by
    rw [neg_mul, Real.exp_neg, inv_le_inv₀ (Real.exp_pos _) (by positivity)]
    linarith [Real.add_one_le_exp (p * τ.im)]
  calc Real.exp (-p * τ.im) ≤ (p * τ.im)⁻¹ := hexp
    _ = p⁻¹ * (τ.im)⁻¹ := mul_inv p τ.im
    _ ≤ p⁻¹ * (τ.im : ℝ) ^ (-(1 / 2 : ℝ)) := by gcongr

/-- **Cusp asymptotics for `cosetTheta`**: at every cusp $\gamma \in \mathrm{SL}_2(\mathbb{Z})$,
`halfWeightSLSlash 1 γ (cosetTheta a β)` approaches a constant $d_0$ with error
$O((\mathrm{Im}\,\tau)^{-1/2})$ as $\mathrm{Im}\,\tau \to \infty$. -/
theorem cosetTheta_slash_asymptotic {a : ℕ} (ha : 0 < a) (β : ℤ) (γ : SL(2, ℤ)) :
    ∃ d₀ : ℂ, (fun τ : ℍ ↦ halfWeightSLSlash 1 γ (cosetTheta a β) τ - d₀) =O[atImInfty]
      (fun τ : ℍ ↦ (τ.im : ℝ) ^ (-(1 / 2 : ℝ))) := by
  have hpos_case : ∀ {M : SL(2, ℤ)}, 0 < M 1 0 →
      ∃ d₀ : ℂ, (fun τ : ℍ ↦ halfWeightSLSlash 1 M (cosetTheta a β) τ - d₀) =O[atImInfty]
        (fun τ : ℍ ↦ (τ.im : ℝ) ^ (-(1 / 2 : ℝ))) := by
    intro M hMc
    set cN := (M 1 0).natAbs; have hcN_pos : 0 < cN := Int.natAbs_pos.mpr hMc.ne'
    have hc_eq : M 1 0 = (cN : ℤ) := (Int.ofNat_natAbs_of_nonneg hMc.le).symm
    let pref : ℂ := (Real.sqrt cN : ℂ) / ((1 + I) * (a : ℂ) * (cN : ℂ))
    let coeff (r : Fin cN) : ℂ :=
      cexp (2 * π * I * (M 0 0 : ℂ) * (((a : ℤ) * (r : ℕ) + β : ℤ) : ℂ) ^ 2 / (cN : ℂ))
    refine ⟨pref * ∑ r : Fin cN, coeff r, ?_⟩
    have hdiff : (fun τ : ℍ ↦
        halfWeightSLSlash 1 M (cosetTheta a β) τ - pref * ∑ r : Fin cN, coeff r) =
        fun τ : ℍ ↦ pref * (∑ r : Fin cN, fun w : ℍ ↦ coeff r *
          (jacobiTheta₂ (((((a : ℤ) * (r : ℕ) + β : ℤ) : ℂ)) / ((a : ℂ) * (cN : ℂ)))
            ((cN : ℂ) * denom (M : GL (Fin 2) ℝ) w /
              (2 * (a : ℂ) ^ 2 * (cN : ℂ) ^ 2)) - 1)) τ := by
      ext τ; rw [Finset.sum_apply]
      have hsp := cosetTheta_split_functional_eq ha hcN_pos hcN_pos β hc_eq
        ⟨2 * a, by ring⟩ ⟨a ^ 2 * cN, by ring⟩ τ
      have hdz : (denom (M : GL (Fin 2) ℝ) τ) ^ ((1 : ℂ) / 2) ≠ 0 :=
        cpow_ne_zero_iff.mpr (Or.inl (denom_ne_zero (M : GL (Fin 2) ℝ) τ))
      rw [halfWeightSLSlash_def, Int.cast_one, hsp, ← mul_assoc, ← mul_assoc,
        mul_comm (((denom (M : GL (Fin 2) ℝ) τ) ^ ((1 : ℂ) / 2))⁻¹) pref, mul_assoc pref,
        inv_mul_cancel₀ hdz, mul_one, ← mul_sub, ← Finset.sum_sub_distrib]
      congr 1; exact Finset.sum_congr rfl fun r _ ↦ by ring
    rw [hdiff]
    have hθ_decay : (fun τ : ℍ ↦ jacobiTheta (I * ((τ.im / (2 * (a : ℝ) ^ 2) : ℝ) : ℂ)) - 1)
        =O[atImInfty] (fun τ : ℍ ↦ (τ.im : ℝ) ^ (-(1 / 2 : ℝ))) := by
      have him_eq (τ : ℍ) : (I * ((τ.im / (2 * (a : ℝ) ^ 2) : ℝ) : ℂ)).im =
          (2 * (a : ℝ) ^ 2)⁻¹ * τ.im := by
        rw [Complex.mul_im, Complex.I_re, Complex.I_im, ofReal_re, ofReal_im]; ring
      have ht : Tendsto (fun τ : ℍ ↦ I * ((τ.im / (2 * (a : ℝ) ^ 2) : ℝ) : ℂ))
          atImInfty (comap Complex.im atTop) := by
        rw [tendsto_comap_iff, show (Complex.im ∘
          fun τ : ℍ ↦ I * ((τ.im / (2 * (a : ℝ) ^ 2) : ℝ) : ℂ)) =
          fun τ : ℍ ↦ (2 * (a : ℝ) ^ 2)⁻¹ * τ.im from funext him_eq]
        exact (tendsto_comap (f := UpperHalfPlane.im)).const_mul_atTop (by positivity)
      have h1 := isBigO_at_im_infty_jacobiTheta_sub_one.comp_tendsto ht
      rw [show ((fun z : ℂ ↦ Real.exp (-π * z.im)) ∘
          fun τ : ℍ ↦ I * ((τ.im / (2 * (a : ℝ) ^ 2) : ℝ) : ℂ)) =
          fun τ : ℍ ↦ Real.exp (-(π / (2 * (a : ℝ) ^ 2)) * τ.im) by
        ext τ; simp only [Function.comp_apply, him_eq]; congr 1; ring] at h1
      exact h1.trans (isBigO_exp_neg_rpow_neg_half (by positivity))
    refine (IsBigO.sum fun r _ ↦ IsBigO.const_mul_left ?_ (coeff r)).const_mul_left pref
    refine IsBigO.trans (IsBigO.of_bound 1 (Eventually.of_forall fun τ ↦ ?_)) hθ_decay
    rw [one_mul]
    have hz_im : (((((a : ℤ) * (r : ℕ) + β : ℤ) : ℂ)) / ((a : ℂ) * (cN : ℂ))).im = 0 := by
      rw [show ((((a : ℤ) * (r : ℕ) + β : ℤ) : ℂ)) / ((a : ℂ) * (cN : ℂ)) =
        ((((((a : ℤ) * (r : ℕ) + β : ℤ) : ℝ) / ((a : ℝ) * (cN : ℝ))) : ℝ) : ℂ) by push_cast; ring,
        ofReal_im]
    have hw_im : ((cN : ℂ) * denom (M : GL (Fin 2) ℝ) τ /
        (2 * (a : ℂ) ^ 2 * (cN : ℂ) ^ 2)).im = τ.im / (2 * (a : ℝ) ^ 2) := by
      have hc0 : (cN : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hcN_pos.ne'
      have ha0 : (a : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
      rw [show (cN : ℂ) * denom (M : GL (Fin 2) ℝ) τ / (2 * (a : ℂ) ^ 2 * (cN : ℂ) ^ 2) =
          (((2 * (a : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) * (τ : ℂ) +
            ((((M 1 1 : ℝ) / (2 * (a : ℝ) ^ 2 * (cN : ℝ)) : ℝ)) : ℂ) by
          rw [sl_denom_eq, hc_eq]; push_cast; field_simp [hc0, ha0],
        add_im, im_ofReal_mul, ofReal_im, add_zero, UpperHalfPlane.coe_im, div_eq_inv_mul]
    have hbd := TauCeti.norm_jacobiTheta₂_sub_one_le
      (τ := (cN : ℂ) * denom (M : GL (Fin 2) ℝ) τ / (2 * (a : ℂ) ^ 2 * (cN : ℂ) ^ 2)) hz_im
    rwa [hw_im] at hbd
  rcases lt_trichotomy (γ 1 0) 0 with hcneg | hc0 | hcpos
  · obtain ⟨d₀, hd₀⟩ := hpos_case (M := -γ) (by simp [hcneg])
    refine ⟨I * d₀, ?_⟩
    have hrel (τ : ℍ) : halfWeightSLSlash 1 γ (cosetTheta a β) τ - I * d₀ =
        I * (halfWeightSLSlash 1 (-γ) (cosetTheta a β) τ - d₀) := by
      have hden_im : (denom (γ : GL (Fin 2) ℝ) τ).im < 0 := by
        rw [sl_denom_eq, add_im, ← ofReal_intCast, im_ofReal_mul, Complex.intCast_im, add_zero,
          UpperHalfPlane.coe_im]
        exact mul_neg_of_neg_of_pos (Int.cast_lt_zero.mpr hcneg) τ.im_pos
      rw [halfWeightSLSlash_def, halfWeightSLSlash_def, sl_neg_smul, sl_denom_neg, Int.cast_one,
        neg_cpow_half_of_im_neg hden_im, mul_inv, inv_I]; ring_nf; rw [I_sq]; ring
    simp_rw [hrel]; exact hd₀.const_mul_left I
  · obtain ⟨d₀, hd₀⟩ := cosetTheta_bound_atImInfty ha β
    have hden (τ : ℍ) : denom (γ : GL (Fin 2) ℝ) τ = (γ 1 1 : ℂ) := by simp [sl_denom_eq, hc0]
    have hper (τ : ℍ) : cosetTheta a β (γ • τ) = cosetTheta a β τ := by
      rcases TauCeti.ModularGroup.eq_T_zpow_or_eq_neg_T_zpow_of_c_eq_zero hc0 with hT | hT
      · rw [hT, UpperHalfPlane.modular_T_zpow_smul, cosetTheta_vadd_int]
      · rw [hT, sl_neg_smul, UpperHalfPlane.modular_T_zpow_smul, cosetTheta_vadd_int]
    refine ⟨(((γ 1 1 : ℂ) ^ ((1 : ℂ) / 2))⁻¹) * d₀, ?_⟩
    have hrel (τ : ℍ) :
        halfWeightSLSlash 1 γ (cosetTheta a β) τ - (((γ 1 1 : ℂ) ^ ((1 : ℂ) / 2))⁻¹) * d₀ =
          (((γ 1 1 : ℂ) ^ ((1 : ℂ) / 2))⁻¹) * (cosetTheta a β τ - d₀) := by
      rw [halfWeightSLSlash_def, Int.cast_one, hden, hper]; ring
    simp_rw [hrel]
    have h2pi : (0 : ℝ) < 2 * π := mul_pos two_pos Real.pi_pos
    exact (hd₀.trans
      (by simpa only [neg_mul] using isBigO_exp_neg_rpow_neg_half h2pi)).const_mul_left _
  · exact hpos_case hcpos

/-- For $a > 0$, `halfWeightSLSlash 1 γ (cosetTheta a β)` is bounded at $i\infty$. -/
theorem cosetTheta_slash_isBoundedAtImInfty {a : ℕ} (ha : 0 < a) (β : ℤ) (γ : SL(2, ℤ)) :
    IsBoundedAtImInfty (halfWeightSLSlash 1 γ (cosetTheta a β)) := by
  obtain ⟨d₀, hd₀⟩ := cosetTheta_slash_asymptotic ha β γ
  refine isBoundedAtImInfty_of_sub_const_isBigO hd₀ (IsBigO.of_bound 1 ?_)
  filter_upwards [preimage_mem_comap (Ici_mem_atTop (1 : ℝ))] with τ (hτ : 1 ≤ τ.im)
  rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _), norm_one]
  exact Real.rpow_le_one_of_one_le_of_nonpos hτ (by norm_num)

/-- Cusp asymptotics for `thetaSeriesOne` at every $\gamma \in \mathrm{SL}_2(\mathbb{Z})$. -/
theorem thetaSeriesOne_slash_asymptotic (γ : SL(2, ℤ)) :
    ∃ d₀ : ℂ, (fun τ : ℍ ↦ halfWeightSLSlash 1 γ thetaSeriesOne τ - d₀) =O[atImInfty]
      (fun τ : ℍ ↦ (τ.im : ℝ) ^ (-(1 / 2 : ℝ))) := by
  rw [show thetaSeriesOne = cosetTheta 1 0 from funext thetaSeriesOne_def]
  exact cosetTheta_slash_asymptotic one_pos 0 γ

/-- Boundedness at $i\infty$ of `halfWeightSLSlash 1 γ thetaSeriesOne`. -/
theorem thetaSeriesOne_slash_isBoundedAtImInfty (γ : SL(2, ℤ)) :
    IsBoundedAtImInfty (halfWeightSLSlash 1 γ thetaSeriesOne) := by
  rw [show thetaSeriesOne = cosetTheta 1 0 from funext thetaSeriesOne_def]
  exact cosetTheta_slash_isBoundedAtImInfty one_pos 0 γ

/-- **Sharpness witness**: `thetaSeriesOne` does not transform with weight $1/2$ under
$S = \begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix}$ for any unimodular constant $\omega$. -/
theorem not_modular_thetaSeriesOne_S :
    ¬ ∃ ω : ℂ, ‖ω‖ = 1 ∧ ∀ τ : ℍ,
      thetaSeriesOne (ModularGroup.S • τ) = ω * (τ : ℂ) ^ ((1 : ℂ) / 2) * thetaSeriesOne τ := by
  rintro ⟨ω, hω, hmod⟩
  have hlim (c : ℝ) (hc : 0 < c) :
      Tendsto (fun y : ℝ ↦ ‖jacobiTheta (I * ((c / y : ℝ) : ℂ))‖) (𝓝[>] 0) (𝓝 1) := by
    have ht : Tendsto (fun y : ℝ ↦ I * ((c / y : ℝ) : ℂ)) (𝓝[>] 0) (comap Complex.im atTop) := by
      rw [tendsto_comap_iff, show (Complex.im ∘ fun y : ℝ ↦ I * ((c / y : ℝ) : ℂ)) =
        fun y ↦ c * y⁻¹ by
        ext y; simp only [Function.comp_apply, Complex.mul_im, Complex.I_re, Complex.I_im,
          ofReal_re, ofReal_im]; ring]
      exact tendsto_inv_nhdsGT_zero.const_mul_atTop hc
    simpa using (TauCeti.tendsto_jacobiTheta_comap_im_atTop.comp ht).norm
  have heq : (fun y : ℝ ↦ ‖jacobiTheta (I * ((2 / y : ℝ) : ℂ))‖) =ᶠ[𝓝[>] 0]
      fun y : ℝ ↦ (Real.sqrt 2)⁻¹ * ‖jacobiTheta (I * (((1 / 2 : ℝ) / y : ℝ) : ℂ))‖ := by
    filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
    let τ : ℍ := ⟨I * (y : ℂ), by simp [hy]⟩
    have hy0 : (y : ℂ) ≠ 0 := ofReal_ne_zero.mpr hy.ne'
    have hτ_mod := congrArg norm (hmod τ)
    have hS : (2 : ℂ) * ((ModularGroup.S • τ : ℍ) : ℂ) = I * ((2 / y : ℝ) : ℂ) := by
      rw [UpperHalfPlane.modular_S_smul, UpperHalfPlane.coe_mk]
      change (2 : ℂ) * (-(I * (y : ℂ)))⁻¹ = I * ((2 / y : ℝ) : ℂ)
      push_cast; field_simp [I_ne_zero, hy0]; rw [I_sq]
    have hcpow : ‖(τ : ℂ) ^ ((1 : ℂ) / 2)‖ = Real.sqrt y := by
      rw [show (τ : ℂ) ^ ((1 : ℂ) / 2) = Complex.sqrt (τ : ℂ) by rw [Complex.sqrt, one_div]]
      refine (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp ?_
      rw [← norm_pow, Complex.sq_sqrt, Real.sq_sqrt hy.le]; simp [τ, abs_of_pos hy]
    rw [thetaSeriesOne_eq_jacobiTheta, thetaSeriesOne_eq_jacobiTheta, hS,
      show (2 : ℂ) * (τ : ℂ) = I * ((2 * y : ℝ) : ℂ) by simp only [τ]; push_cast; ring,
      TauCeti.jacobiTheta_I_mul (y := 2 * y),
      show I / ((2 * y : ℝ) : ℂ) = I * (((1 / 2 : ℝ) / y : ℝ) : ℂ) by push_cast; field_simp [hy0],
      norm_mul, norm_mul, hω, one_mul, hcpow, norm_div, norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_mul two_pos.le] at hτ_mod
    rw [hτ_mod]; field_simp [(Real.sqrt_pos.mpr hy).ne']
  have h1 := tendsto_nhds_unique ((hlim 2 two_pos).congr' heq)
    ((hlim (1 / 2) (by norm_num)).const_mul (Real.sqrt 2)⁻¹)
  rw [mul_one] at h1
  have hsq : Real.sqrt 2 = 1 := by simpa using (congrArg (·⁻¹) h1).symm
  have h2 : (2 : ℝ) = 1 := by
    have := congrArg (· ^ 2) hsq; rwa [Real.sq_sqrt two_pos.le, one_pow] at this
  norm_num at h2

end CosetTheta

/-! ### 2. Arithmetic-Progression Projection Operator `progProj` ($S_{a, b}$) -/

section ProgressionProjection

/-- The arithmetic-progression projection operator $S_{a, b}$ on $\mathbb{H} \to \mathbb{C}$:
for $a > 0$, $(S_{a, b} f)(\tau) = a^{-1} \sum_{\lambda = 0}^{a - 1}
e^{-2\pi i \lambda b / a}\,f(\tau + \lambda / a)$, and $0$ for $a = 0$. -/
def progProj (a : ℕ) (b : ℤ) (f : ℍ → ℂ) (τ : ℍ) : ℂ :=
  if a = 0 then 0
  else ((a : ℂ))⁻¹ * ∑ j : Fin a,
    cexp (-2 * π * I * ((j : ℕ) : ℂ) * (b : ℂ) / (a : ℂ)) *
      f (ofComplex ((τ : ℂ) + ((j : ℕ) : ℂ) / (a : ℂ)))

/-- Defining formula for `ModularForm.progProj`. -/
theorem progProj_def (a : ℕ) (b : ℤ) (f : ℍ → ℂ) (τ : ℍ) :
    progProj a b f τ =
      if a = 0 then 0
      else ((a : ℂ))⁻¹ * ∑ j : Fin a,
        cexp (-2 * π * I * ((j : ℕ) : ℂ) * (b : ℂ) / (a : ℂ)) *
          f (ofComplex ((τ : ℂ) + ((j : ℕ) : ℂ) / (a : ℂ))) := by rfl

private lemma ofComplex_add_div_eq_vadd (a j : ℕ) (τ : ℍ) :
    ofComplex ((τ : ℂ) + (j : ℂ) / (a : ℂ)) = ((j : ℝ) / (a : ℝ)) +ᵥ τ := by
  have him : 0 < ((τ : ℂ) + (j : ℂ) / (a : ℂ)).im := by
    rw [add_im, ← ofReal_natCast, ← ofReal_natCast, ← ofReal_div, ofReal_im, add_zero]
    exact τ.im_pos
  ext; rw [ofComplex_apply_of_im_pos him, UpperHalfPlane.coe_mk, UpperHalfPlane.coe_vadd]
  push_cast; ring

@[simp, grind =]
theorem progProj_zero_left (b : ℤ) (f : ℍ → ℂ) (τ : ℍ) : progProj 0 b f τ = 0 := by
  rw [progProj_def]; exact ite_eq_left rfl

@[simp, grind =]
theorem progProj_zero (a : ℕ) (b : ℤ) (τ : ℍ) : progProj a b 0 τ = 0 := by
  rw [progProj_def]; split_ifs <;> simp

@[simp, grind =]
theorem progProj_add (a : ℕ) (b : ℤ) (f g : ℍ → ℂ) (τ : ℍ) :
    progProj a b (f + g) τ = progProj a b f τ + progProj a b g τ := by
  rw [progProj_def, progProj_def, progProj_def]; split_ifs
  · simp
  · simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]

@[simp, grind =]
theorem progProj_smul (a : ℕ) (b : ℤ) (c : ℂ) (f : ℍ → ℂ) (τ : ℍ) :
    progProj a b (c • f) τ = c * progProj a b f τ := by
  rw [progProj_def, progProj_def]; split_ifs
  · simp
  · simp only [Pi.smul_apply, smul_eq_mul]
    rw [show ∑ j : Fin a, cexp (-2 * π * I * ((j : ℕ) : ℂ) * (b : ℂ) / (a : ℂ)) *
        (c * f (ofComplex ((τ : ℂ) + ((j : ℕ) : ℂ) / (a : ℂ)))) =
        c * ∑ j : Fin a, cexp (-2 * π * I * ((j : ℕ) : ℂ) * (b : ℂ) / (a : ℂ)) *
          f (ofComplex ((τ : ℂ) + ((j : ℕ) : ℂ) / (a : ℂ))) by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
    ring

/-- `progProj a b f` depends on $b$ only modulo $a$. -/
theorem progProj_congr_modEq {a : ℕ} {b₁ b₂ : ℤ} (h : b₁ ≡ b₂ [ZMOD a]) (f : ℍ → ℂ) (τ : ℍ) :
    progProj a b₁ f τ = progProj a b₂ f τ := by
  rw [progProj_def, progProj_def]; split_ifs with ha0
  · rfl
  · have haC : (a : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr ha0
    obtain ⟨q, hq⟩ := h.symm.dvd
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_; congr 1
    rw [show b₁ = b₂ + q * (a : ℤ) by linarith,
      show -2 * π * I * ((j : ℕ) : ℂ) * ((b₂ + q * (a : ℤ) : ℤ) : ℂ) / (a : ℂ) =
        -2 * π * I * ((j : ℕ) : ℂ) * (b₂ : ℂ) / (a : ℂ) +
          ((-(j : ℤ) * q : ℤ) : ℂ) * (2 * π * I) by push_cast; field_simp [haC]; ring,
      cexp_add_int_mul_two_pi_I]

/-- `progProj a b` preserves $1$-periodicity on $\mathbb{H}$. -/
theorem progProj_periodic (a : ℕ) (b : ℤ) {f : ℍ → ℂ} (hf : ∀ τ : ℍ, f ((1 : ℝ) +ᵥ τ) = f τ)
    (τ : ℍ) : progProj a b f ((1 : ℝ) +ᵥ τ) = progProj a b f τ := by
  rw [progProj_def, progProj_def]; split_ifs
  · rfl
  · congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ofComplex_add_div_eq_vadd, ofComplex_add_div_eq_vadd,
      show ((j : ℝ) / (a : ℝ)) +ᵥ ((1 : ℝ) +ᵥ τ) = (1 : ℝ) +ᵥ (((j : ℝ) / (a : ℝ)) +ᵥ τ) by
        rw [vadd_vadd, vadd_vadd, add_comm], hf]

/-- `progProj a b` preserves holomorphy on $\mathbb{H}$. -/
theorem progProj_mdifferentiable (a : ℕ) (b : ℤ) {f : ℍ → ℂ} (hf : MDiff f) :
    MDiff (progProj a b f) := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · rw [show progProj 0 b f = 0 from funext fun τ ↦ progProj_zero_left b f τ]
    exact mdifferentiable_const
  · intro τ
    have hfun : progProj a b f = fun z : ℍ ↦ ((a : ℂ))⁻¹ *
        (∑ j : Fin a, fun w : ℍ ↦
          cexp (-2 * π * I * ((j : ℕ) : ℂ) * (b : ℂ) / (a : ℂ)) *
            f (((j : ℝ) / (a : ℝ)) +ᵥ w)) z := by
      ext z; rw [progProj_def, ite_eq_right ha.ne', Finset.sum_apply]
      simp_rw [ofComplex_add_div_eq_vadd]
    rw [hfun]
    have hshift (j : Fin a) : MDiffAt (fun z : ℍ ↦ f (((j : ℝ) / (a : ℝ)) +ᵥ z)) τ := by
      rw [UpperHalfPlane.mdifferentiableAt_iff]
      have hf' :=
        (UpperHalfPlane.mdifferentiableAt_iff.mp (hf (((j : ℝ) / (a : ℝ)) +ᵥ τ))).hasDerivAt
      have heq : ((fun z : ℍ ↦ f (((j : ℝ) / (a : ℝ)) +ᵥ z)) ∘ ofComplex) =ᶠ[𝓝 (τ : ℂ)]
          fun w : ℂ ↦ (f ∘ ofComplex) (w + (((j : ℝ) / (a : ℝ) : ℝ) : ℂ)) := by
        filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos] with w hw
        have hw' : 0 < (w + (((j : ℝ) / (a : ℝ) : ℝ) : ℂ)).im := by simpa using hw
        simp only [Function.comp_apply, ofComplex_apply_of_im_pos hw, ofComplex_apply_of_im_pos hw']
        congr 1; ext; simp [UpperHalfPlane.coe_vadd, add_comm]
      exact ((hf'.comp_of_eq (τ : ℂ) ((hasDerivAt_id (τ : ℂ)).add_const _)
        (by simp [UpperHalfPlane.coe_vadd, add_comm])).differentiableAt).congr_of_eventuallyEq heq
    exact mdifferentiableAt_const.mul
      (MDifferentiableAt.sum fun j _ ↦ mdifferentiableAt_const.mul (hshift j))

/-- `progProj a b` preserves continuity on $\mathbb{H}$. -/
theorem progProj_continuous (a : ℕ) (b : ℤ) {f : ℍ → ℂ} (hf : Continuous f) :
    Continuous (progProj a b f) := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · rw [show progProj 0 b f = 0 from funext fun τ ↦ progProj_zero_left b f τ]
    exact continuous_const
  · have hfun : progProj a b f = fun z : ℍ ↦ ((a : ℂ))⁻¹ *
        (∑ j : Fin a, fun w : ℍ ↦
          cexp (-2 * π * I * ((j : ℕ) : ℂ) * (b : ℂ) / (a : ℂ)) *
            f (((j : ℝ) / (a : ℝ)) +ᵥ w)) z := by
      ext z; rw [progProj_def, ite_eq_right ha.ne', Finset.sum_apply]
      simp_rw [ofComplex_add_div_eq_vadd]
    rw [hfun]
    have hvadd (r : ℝ) : Continuous (fun w : ℍ ↦ r +ᵥ w) :=
      isEmbedding_coe.continuous_iff.mpr <| by
        change Continuous fun w : ℍ ↦ (((r +ᵥ w : ℍ) : ℂ))
        simp_rw [UpperHalfPlane.coe_vadd]
        exact continuous_const.add UpperHalfPlane.continuous_coe
    exact continuous_const.mul (Finset.sum_induction _ Continuous (fun _ _ ↦ Continuous.add)
      continuous_const fun j _ ↦ continuous_const.mul (hf.comp (hvadd _)))

private lemma sum_fin_cexp_orth {a : ℕ} (ha : 0 < a) (m : ℤ) :
    ((a : ℂ))⁻¹ * ∑ j : Fin a, cexp (2 * π * I * ((j : ℕ) : ℂ) * (m : ℂ) / (a : ℂ)) =
      if (a : ℤ) ∣ m then 1 else 0 := by
  have ha0 : (a : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
  let ζ : ℂ := cexp (2 * π * I * (m : ℂ) / (a : ℂ))
  have hpow (j : ℕ) : cexp (2 * π * I * (j : ℂ) * (m : ℂ) / (a : ℂ)) = ζ ^ j := by
    rw [← Complex.exp_nat_mul]; congr 1; ring
  rw [show ∑ j : Fin a, cexp (2 * π * I * ((j : ℕ) : ℂ) * (m : ℂ) / (a : ℂ)) =
      ∑ j : Fin a, ζ ^ (j : ℕ) from Finset.sum_congr rfl fun j _ ↦ hpow j,
    Fin.sum_univ_eq_sum_range]
  split_ifs with hdvd
  · obtain ⟨q, rfl⟩ := hdvd
    have hζ1 : ζ = 1 := by
      dsimp only [ζ]
      rw [show 2 * π * I * (((a : ℤ) * q : ℤ) : ℂ) / (a : ℂ) = (q : ℂ) * (2 * π * I) by
        push_cast; field_simp [ha0], Complex.exp_int_mul_two_pi_mul_I]
    simp [hζ1, ha0]
  · have hζ_ne : ζ ≠ 1 := by
      intro h1; obtain ⟨q, hq⟩ := Complex.exp_eq_one_iff.mp h1
      have h2piI : (2 * (π : ℂ) * I) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
      have hdiv : (m : ℂ) / (a : ℂ) = (q : ℂ) := mul_left_cancel₀ h2piI (by linear_combination hq)
      have hmul : (m : ℂ) = (((a : ℤ) * q : ℤ) : ℂ) := by
        push_cast; rw [mul_comm, ← (div_eq_iff ha0).mp hdiv]
      exact hdvd ⟨q, by exact_mod_cast hmul⟩
    have hζa : ζ ^ a = 1 := by
      dsimp only [ζ]
      rw [← Complex.exp_nat_mul, show (a : ℂ) * (2 * π * I * (m : ℂ) / (a : ℂ)) =
        (m : ℂ) * (2 * π * I) by field_simp [ha0], Complex.exp_int_mul_two_pi_mul_I]
    rw [geom_sum_eq hζ_ne, hζa, sub_self, zero_div, mul_zero]

/-- **Fourier projection property of `progProj`**: for a $1$-periodic holomorphic function $f$
bounded at $i\infty$, the $n$-th $q$-expansion coefficient of `progProj a b f` ($a > 0$) is
`(qExpansion 1 f).coeff n` if $n \equiv b \pmod a$, and $0$ otherwise. -/
theorem qExpansion_progProj_coeff {a : ℕ} (ha : 0 < a) (b : ℤ) {f : ℍ → ℂ}
    (hfper : Function.Periodic (f ∘ ofComplex) 1) (hfhol : MDiff f)
    (hfbdd : IsBoundedAtImInfty f) (n : ℕ) :
    (qExpansion 1 (progProj a b f)).coeff n =
      if (n : ℤ) ≡ b [ZMOD a] then (qExpansion 1 f).coeff n else 0 := by
  have hfperH (τ : ℍ) : f ((1 : ℝ) +ᵥ τ) = f τ := by
    have him : 0 < ((τ : ℂ) + 1).im := by simpa using τ.im_pos
    have hcoe : ((ofComplex ((τ : ℂ) + 1) : ℍ) : ℂ) = (τ : ℂ) + 1 := by
      rw [ofComplex_apply_of_im_pos him]
    rw [show (1 : ℝ) +ᵥ τ = ofComplex ((τ : ℂ) + 1) by
      ext; rw [UpperHalfPlane.coe_vadd, hcoe]; push_cast; ring]
    simpa [Function.comp_apply, UpperHalfPlane.ofComplex_apply] using hfper (τ : ℂ)
  have hbdd' : IsBoundedAtImInfty (progProj a b f) := by
    rw [show progProj a b f = fun z : ℍ ↦ ((a : ℂ))⁻¹ *
        (∑ j : Fin a, fun w : ℍ ↦
          cexp (-2 * π * I * ((j : ℕ) : ℂ) * (b : ℂ) / (a : ℂ)) *
            f (((j : ℝ) / (a : ℝ)) +ᵥ w)) z by
      ext z; rw [progProj_def, ite_eq_right ha.ne', Finset.sum_apply]
      simp_rw [ofComplex_add_div_eq_vadd]]
    have hterm (j : Fin a) : (fun z : ℍ ↦ f (((j : ℝ) / (a : ℝ)) +ᵥ z)) =O[atImInfty]
        (fun _ : ℍ ↦ (1 : ℝ)) := by
      refine hfbdd.comp_tendsto ?_; rw [UpperHalfPlane.atImInfty, tendsto_comap_iff]
      have : (fun z : ℍ ↦ (((j : ℝ) / (a : ℝ)) +ᵥ z).im) = UpperHalfPlane.im := by ext z; simp
      rw [Function.comp_def, this]; exact tendsto_comap
    exact (IsBigO.sum fun j _ ↦ (hterm j).const_mul_left _).const_mul_left _
  have hana : AnalyticAt ℂ (cuspFunction 1 (progProj a b f)) 0 :=
    analyticAt_cuspFunction_zero one_pos
      (UpperHalfPlane.periodic_comp_ofComplex (progProj_periodic a b hfperH))
      (progProj_mdifferentiable a b hfhol) hbdd'
  symm
  refine TauCeti.UpperHalfPlane.qExpansion_coeff_unique one_pos hana
    (c := fun m : ℕ ↦ if (m : ℤ) ≡ b [ZMOD a] then (qExpansion 1 f).coeff m else 0) (fun τ ↦ ?_) n
  have hsum_j (j : Fin a) :
      HasSum (fun m : ℕ ↦
        (cexp (2 * π * I * ((j : ℕ) : ℂ) * ((m : ℤ) - b : ℂ) / (a : ℂ)) *
          (qExpansion 1 f).coeff m) * Function.Periodic.qParam 1 (τ : ℂ) ^ m)
        (cexp (-2 * π * I * ((j : ℕ) : ℂ) * (b : ℂ) / (a : ℂ)) *
          f (ofComplex ((τ : ℂ) + ((j : ℕ) : ℂ) / (a : ℂ)))) :=
    ((UpperHalfPlane.hasSum_qExpansion one_pos hfper hfhol hfbdd _).mul_left _).congr_fun fun m ↦ by
      rw [ofComplex_add_div_eq_vadd, smul_eq_mul, Function.Periodic.qParam,
        Function.Periodic.qParam, ofReal_one, div_one, div_one, UpperHalfPlane.coe_vadd,
        ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, mul_left_comm (cexp _), ← Complex.exp_add,
        mul_comm (cexp _) ((qExpansion 1 f).coeff m), mul_assoc, ← Complex.exp_add]
      congr 2; push_cast; ring
  have htot := (hasSum_sum fun j (_ : j ∈ (Finset.univ : Finset (Fin a))) ↦ hsum_j j).mul_left
    ((a : ℂ))⁻¹
  rw [show ((a : ℂ))⁻¹ * ∑ j : Fin a,
      cexp (-2 * π * I * ((j : ℕ) : ℂ) * (b : ℂ) / (a : ℂ)) *
        f (ofComplex ((τ : ℂ) + ((j : ℕ) : ℂ) / (a : ℂ))) = progProj a b f τ by
    rw [progProj_def, ite_eq_right ha.ne']] at htot
  refine htot.congr_fun fun m ↦ ?_
  rw [← Finset.sum_mul, ← Finset.sum_mul, ← mul_assoc, ← mul_assoc,
    show ((a : ℂ))⁻¹ * ∑ j : Fin a, cexp (2 * π * I * ((j : ℕ) : ℂ) * ((m : ℤ) - b : ℂ) / (a : ℂ)) =
      ((a : ℂ))⁻¹ * ∑ j : Fin a,
        cexp (2 * π * I * ((j : ℕ) : ℂ) * (((m : ℤ) - b : ℤ) : ℂ) / (a : ℂ)) by push_cast; rfl,
    sum_fin_cexp_orth ha ((m : ℤ) - b)]
  have hdvd_iff : (a : ℤ) ∣ (m : ℤ) - b ↔ (m : ℤ) ≡ b [ZMOD a] :=
    (Int.modEq_iff_dvd.trans dvd_sub_comm).symm
  simp only [hdvd_iff]; split_ifs <;> simp

/-- Decomposition of `progProj a b thetaSeriesOne` ($a > 0$) into the sum of `cosetTheta a r` over
residue classes $r \in \mathrm{Fin}\ a$ satisfying $r^2 \equiv b \pmod a$. -/
theorem progProj_thetaSeriesOne_eq_sum_cosetTheta {a : ℕ} (ha : 0 < a) (b : ℤ) (τ : ℍ) :
    progProj a b thetaSeriesOne τ =
      ∑ r ∈ (Finset.univ : Finset (Fin a)).filter (fun r : Fin a ↦ ((r : ℕ) : ℤ) ^ 2 ≡ b [ZMOD a]),
        cosetTheta a (r : ℕ) τ := by
  have : NeZero a := ⟨ha.ne'⟩
  have hsum_j (j : Fin a) :
      cexp (-2 * π * I * ((j : ℕ) : ℂ) * (b : ℂ) / (a : ℂ)) *
        thetaSeriesOne (ofComplex ((τ : ℂ) + ((j : ℕ) : ℂ) / (a : ℂ))) =
      ∑' m : ℤ, cexp (2 * π * I * ((j : ℕ) : ℂ) * ((m ^ 2 - b : ℤ) : ℂ) / (a : ℂ)) *
        cexp (2 * π * I * (m : ℂ) ^ 2 * (τ : ℂ)) := by
    rw [thetaSeriesOne_def, cosetTheta_def, ← tsum_mul_left, ofComplex_add_div_eq_vadd]
    exact tsum_congr fun m ↦ by
      rw [UpperHalfPlane.coe_vadd, ← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
  have hsumm (j : Fin a) : Summable (fun m : ℤ ↦
      cexp (2 * π * I * ((j : ℕ) : ℂ) * ((m ^ 2 - b : ℤ) : ℂ) / (a : ℂ)) *
        cexp (2 * π * I * (m : ℂ) ^ 2 * (τ : ℂ))) :=
    (summable_cosetTheta one_pos 0 τ).norm.of_norm_bounded fun m ↦ by
      rw [norm_mul, show 2 * π * I * ((j : ℕ) : ℂ) * ((m ^ 2 - b : ℤ) : ℂ) / (a : ℂ) =
        ((2 * π * ((j : ℕ) : ℝ) * ((m ^ 2 - b : ℤ) : ℝ) / (a : ℝ) : ℝ) : ℂ) * I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, one_mul]; simp
  rw [progProj_def, ite_eq_right ha.ne']; simp_rw [hsum_j]
  rw [← Summable.tsum_finsetSum (fun j _ ↦ hsumm j), ← tsum_mul_left]
  have htsum_eq :
      ∑' m : ℤ, ((a : ℂ))⁻¹ * ∑ j : Fin a,
        cexp (2 * π * I * ((j : ℕ) : ℂ) * ((m ^ 2 - b : ℤ) : ℂ) / (a : ℂ)) *
          cexp (2 * π * I * (m : ℂ) ^ 2 * (τ : ℂ)) =
      ∑' m : ℤ, if m ^ 2 ≡ b [ZMOD a] then cexp (2 * π * I * (m : ℂ) ^ 2 * (τ : ℂ)) else 0 := by
    refine tsum_congr fun m ↦ ?_
    rw [← Finset.sum_mul, ← mul_assoc, sum_fin_cexp_orth ha (m ^ 2 - b)]
    have hiff : (a : ℤ) ∣ m ^ 2 - b ↔ m ^ 2 ≡ b [ZMOD a] :=
      (Int.modEq_iff_dvd.trans dvd_sub_comm).symm
    simp only [hiff]; split_ifs <;> simp
  rw [htsum_eq]
  have hsumm_ind : Summable (fun m : ℤ ↦
      if m ^ 2 ≡ b [ZMOD a] then cexp (2 * π * I * (m : ℂ) ^ 2 * (τ : ℂ)) else 0) :=
    (summable_cosetTheta one_pos 0 τ).norm.of_norm_bounded fun m ↦ by split_ifs <;> simp
  rw [TauCeti.tsum_int_eq_sum_fin_tsum hsumm_ind a, Finset.sum_filter]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hmod_iff (q : ℤ) : (q * (a : ℤ) + (r : ℕ)) ^ 2 ≡ b [ZMOD a] ↔
      ((r : ℕ) : ℤ) ^ 2 ≡ b [ZMOD a] := by
    have hcong : (q * (a : ℤ) + (r : ℕ)) ^ 2 ≡ ((r : ℕ) : ℤ) ^ 2 [ZMOD a] :=
      Int.modEq_iff_dvd.mpr ⟨-(q ^ 2 * (a : ℤ) + 2 * q * (r : ℕ)), by ring⟩
    exact ⟨hcong.symm.trans, hcong.trans⟩
  simp_rw [hmod_iff]; split_ifs
  · rw [cosetTheta_def]; exact tsum_congr fun q ↦ by congr 1; push_cast; ring
  · simp

/-- For $a > 0$, the constant term of `progProj a 0 thetaSeriesOne` is $1$. -/
theorem qExpansion_progProj_zero_thetaSeriesOne_coeff_zero {a : ℕ} (ha : 0 < a) :
    (qExpansion 1 (progProj a 0 thetaSeriesOne)).coeff 0 = 1 := by
  rw [show thetaSeriesOne = cosetTheta 1 0 from funext thetaSeriesOne_def,
    qExpansion_progProj_coeff ha 0 (cosetTheta_periodic_comp_ofComplex 1 0)
      (cosetTheta_mdifferentiable 1 0) (cosetTheta_isBoundedAtImInfty one_pos 0) 0]
  simp [show cosetTheta 1 0 = thetaSeriesOne from (funext thetaSeriesOne_def).symm]

/-- **$\Gamma_0(4 a^2)$ transformation theorem for `progProj`**: if $f$ transforms on $\Gamma_0(4)$
with multiplier $\nu(M)^k (c\tau + d)^{k/2}$, then for every $a > 0$, $b, k \in \mathbb{Z}$,
$\sigma \in \Gamma_0(4 a^2)$, and $\tau \in \mathbb{H}$,
$$(S_{a, b} f)(\sigma \cdot \tau) = \nu(\sigma)^k (c\tau + d)^{k/2}\,
(S_{a, b \sigma_{0,0}^2} f)(\tau).$$ -/
theorem progProj_smul_of_gamma0_four_modularity {a : ℕ} (ha : 0 < a) (b k : ℤ) {f : ℍ → ℂ}
    (hf : ∀ M ∈ CongruenceSubgroup.Gamma0 4, ∀ τ : ℍ,
      f (M • τ) = thetaMultiplier M ^ k * (denom (M : GL (Fin 2) ℝ) τ) ^ ((k : ℂ) / 2) * f τ)
    {σ : SL(2, ℤ)} (hσ : σ ∈ CongruenceSubgroup.Gamma0 (4 * a ^ 2)) (τ : ℍ) :
    progProj a b f (σ • τ) =
      thetaMultiplier σ ^ k * (denom (σ : GL (Fin 2) ℝ) τ) ^ ((k : ℂ) / 2) *
        progProj a (b * σ 0 0 ^ 2) f τ := by
  have : NeZero a := ⟨ha.ne'⟩; have ha0 : (a : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
  have hσ4 : σ ∈ CongruenceSubgroup.Gamma0 4 := gamma0_four_of_four_mul_sq hσ
  obtain ⟨c₀, hc₀⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (σ 1 0) (4 * a ^ 2)).mp hσ
  have hc_eq : σ 1 0 = 4 * (a : ℤ) ^ 2 * c₀ := by push_cast at hc₀; linarith
  have hdet := sl_det_eq σ
  have hαδ_mod : ((σ 0 0 : ℤ) : ZMod a) * ((σ 1 1 : ℤ) : ZMod a) = 1 := by
    have hm : (σ 0 0 * σ 1 1 : ℤ) ≡ 1 [ZMOD a] :=
      Int.modEq_iff_dvd.mpr ⟨-(σ 0 1 * (4 * (a : ℤ) * c₀)), by rw [hc_eq] at hdet; linarith⟩
    simpa using (ZMod.intCast_eq_intCast_iff _ _ a).mpr hm
  let uα : (ZMod a)ˣ := ⟨((σ 0 0 : ℤ) : ZMod a), ((σ 1 1 : ℤ) : ZMod a), hαδ_mod,
    by rw [mul_comm, hαδ_mod]⟩
  let eFin : Fin a ≃ Fin a :=
    (ZMod.finEquiv a).toEquiv.trans ((Units.mulLeft (uα ^ 2)).trans (ZMod.finEquiv a).toEquiv.symm)
  rw [progProj_def, progProj_def, ite_eq_right ha.ne', ite_eq_right ha.ne',
    show thetaMultiplier σ ^ k * (denom (σ : GL (Fin 2) ℝ) τ) ^ ((k : ℂ) / 2) *
        (((a : ℂ))⁻¹ * ∑ μ : Fin a,
          cexp (-2 * π * I * ((μ : ℕ) : ℂ) * ((b * σ 0 0 ^ 2 : ℤ) : ℂ) / (a : ℂ)) *
            f (ofComplex ((τ : ℂ) + ((μ : ℕ) : ℂ) / (a : ℂ)))) =
      ((a : ℂ))⁻¹ * ∑ μ : Fin a,
        cexp (-2 * π * I * ((μ : ℕ) : ℂ) * ((b * σ 0 0 ^ 2 : ℤ) : ℂ) / (a : ℂ)) *
          (thetaMultiplier σ ^ k * (denom (σ : GL (Fin 2) ℝ) τ) ^ ((k : ℂ) / 2) *
            f (ofComplex ((τ : ℂ) + ((μ : ℕ) : ℂ) / (a : ℂ)))) by
      rw [mul_left_comm, Finset.mul_sum]; congr 1
      exact Finset.sum_congr rfl fun _ _ ↦ by ring]
  congr 1; rw [← Equiv.sum_comp eFin]; refine Finset.sum_congr rfl fun μ _ ↦ ?_
  set j : Fin a := eFin μ
  have hj_mod : ((j : ℕ) : ℤ) ≡ ((μ : ℕ) : ℤ) * σ 0 0 ^ 2 [ZMOD a] := by
    apply (ZMod.intCast_eq_intCast_iff _ _ a).mp
    have hval : ((j : ℕ) : ZMod a) = ((uα ^ 2 : (ZMod a)ˣ) : ZMod a) * ((μ : ℕ) : ZMod a) := by
      rw [← ZMod.finEquiv_apply j]
      change (ZMod.finEquiv a) ((ZMod.finEquiv a).symm
        (((uα ^ 2 : (ZMod a)ˣ) : ZMod a) * (ZMod.finEquiv a) μ)) = _
      rw [RingEquiv.apply_symm_apply, ZMod.finEquiv_apply]
    simpa [uα, mul_comm, pow_two] using hval
  have hcexp_eq : cexp (-2 * π * I * ((j : ℕ) : ℂ) * (b : ℂ) / (a : ℂ)) =
      cexp (-2 * π * I * ((μ : ℕ) : ℂ) * ((b * σ 0 0 ^ 2 : ℤ) : ℂ) / (a : ℂ)) := by
    obtain ⟨q, hq⟩ := hj_mod.symm.dvd
    have hjC : ((j : ℕ) : ℂ) = ((μ : ℕ) : ℂ) * (σ 0 0 : ℂ) ^ 2 + (q : ℂ) * (a : ℂ) := by
      exact_mod_cast (by linarith : ((j : ℕ) : ℤ) = ((μ : ℕ) : ℤ) * σ 0 0 ^ 2 + q * (a : ℤ))
    rw [hjC, show -2 * π * I * (((μ : ℕ) : ℂ) * (σ 0 0 : ℂ) ^ 2 + (q : ℂ) * (a : ℂ)) * (b : ℂ) /
        (a : ℂ) = -2 * π * I * ((μ : ℕ) : ℂ) * ((b * σ 0 0 ^ 2 : ℤ) : ℂ) / (a : ℂ) +
          ((-(q * b) : ℤ) : ℂ) * (2 * π * I) by push_cast; field_simp [ha0]; ring,
      cexp_add_int_mul_two_pi_I]
  obtain ⟨q, hq⟩ : (a : ℤ) ∣ ((j : ℕ) : ℤ) * σ 1 1 - ((μ : ℕ) : ℤ) * σ 0 0 := by
    obtain ⟨q₁, hq₁⟩ := hj_mod.symm.dvd
    refine ⟨q₁ * σ 1 1 + ((μ : ℕ) : ℤ) * σ 0 0 * (σ 0 1 * (4 * (a : ℤ) * c₀)), ?_⟩
    rw [show ((j : ℕ) : ℤ) = ((μ : ℕ) : ℤ) * σ 0 0 ^ 2 + q₁ * (a : ℤ) by linarith]
    linear_combination ((μ : ℕ) : ℤ) * σ 0 0 * (by rw [hc_eq] at hdet; linarith :
      σ 0 0 * σ 1 1 - 1 = σ 0 1 * (4 * (a : ℤ) ^ 2 * c₀))
  let Mmat : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of
    ![![σ 0 0 + 4 * (a : ℤ) * c₀ * (j : ℕ), σ 0 1 + q - 4 * c₀ * (j : ℕ) * (μ : ℕ)],
      ![σ 1 0, σ 1 1 - 4 * (a : ℤ) * c₀ * (μ : ℕ)]]
  have hMdet : Mmat.det = 1 := by
    rw [Matrix.det_fin_two]
    simp only [Mmat, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hc_eq] at hdet ⊢
    linear_combination hdet + 4 * (a : ℤ) * c₀ * (by linarith :
      ((j : ℕ) : ℤ) * σ 1 1 - ((μ : ℕ) : ℤ) * σ 0 0 - (a : ℤ) * q = 0)
  let M : SL(2, ℤ) := ⟨Mmat, hMdet⟩
  have hM00 : M 0 0 = σ 0 0 + 4 * (a : ℤ) * c₀ * (j : ℕ) := rfl
  have hM01 : M 0 1 = σ 0 1 + q - 4 * c₀ * (j : ℕ) * (μ : ℕ) := rfl
  have hM10 : M 1 0 = σ 1 0 := rfl
  have hM11 : M 1 1 = σ 1 1 - 4 * (a : ℤ) * c₀ * (μ : ℕ) := rfl
  have hM4 : M ∈ CongruenceSubgroup.Gamma0 4 := by
    rw [CongruenceSubgroup.Gamma0_mem, hM10]; exact hσ4
  have hden_eq : denom (M : GL (Fin 2) ℝ) (ofComplex ((τ : ℂ) + ((μ : ℕ) : ℂ) / (a : ℂ))) =
      denom (σ : GL (Fin 2) ℝ) τ := by
    rw [ofComplex_add_div_eq_vadd, sl_denom_eq, sl_denom_eq, UpperHalfPlane.coe_vadd,
      hM10, hM11, hc_eq]; push_cast; field_simp [ha0]; ring
  have hsmul_eq : M • ofComplex ((τ : ℂ) + ((μ : ℕ) : ℂ) / (a : ℂ)) =
      ofComplex (((σ • τ : ℍ) : ℂ) + ((j : ℕ) : ℂ) / (a : ℂ)) := by
    ext
    rw [sl_coe_smul, hden_eq, ofComplex_add_div_eq_vadd, ofComplex_add_div_eq_vadd,
      UpperHalfPlane.coe_vadd, UpperHalfPlane.coe_vadd, sl_coe_smul, hM00, hM01]
    have hqC : (a : ℂ) * (q : ℂ) = ((j : ℕ) : ℂ) * (σ 1 1 : ℂ) - ((μ : ℕ) : ℂ) * (σ 0 0 : ℂ) := by
      exact_mod_cast hq.symm
    have hcC : (σ 1 0 : ℂ) = 4 * (a : ℂ) ^ 2 * (c₀ : ℂ) := by exact_mod_cast hc_eq
    have hden_s := sl_denom_eq σ τ
    field_simp [denom_ne_zero (σ : GL (Fin 2) ℝ) τ, ha0]
    rw [hden_s, hcC]; push_cast; field_simp [ha0]; linear_combination hqC
  have hmult_eq : thetaMultiplier M = thetaMultiplier σ := by
    have hinv := shimuraJacobi_eq_of_modEq_four_mul ha c₀ hc_eq (gamma0_odd_diag hM4).2
      (gamma0_odd_diag hσ4).2 (sl_gcd_c_d M) (sl_gcd_c_d σ)
      ⟨-(μ : ℤ), by rw [hM11]; ring⟩ ⟨-((a : ℤ) * c₀ * (μ : ℤ)), by rw [hM11]; ring⟩
    rw [thetaMultiplier_def, thetaMultiplier_def, hM10, hinv.1, hinv.2]
  rw [hcexp_eq, ← hsmul_eq, hf M hM4 _, hmult_eq, hden_eq]

private lemma progProj_slash_term_asymptotic {a : ℕ} (ha : 0 < a) (k : ℤ) {f : ℍ → ℂ}
    (hf : ∀ γ : SL(2, ℤ), ∃ c₀ : ℂ,
      (fun τ : ℍ ↦ halfWeightSLSlash k γ f τ - c₀) =O[atImInfty]
        (fun τ : ℍ ↦ (τ.im : ℝ) ^ (-(1 / 2 : ℝ))))
    (γ : SL(2, ℤ)) (j : Fin a) :
    ∃ cⱼ : ℂ, (fun τ : ℍ ↦ ((denom (γ : GL (Fin 2) ℝ) τ) ^ ((k : ℂ) / 2))⁻¹ *
      f (ofComplex (((γ • τ : ℍ) : ℂ) + ((j : ℕ) : ℂ) / (a : ℂ))) - cⱼ) =O[atImInfty]
      (fun τ : ℍ ↦ (τ.im : ℝ) ^ (-(1 / 2 : ℝ))) := by
  have ha0 : (a : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
  let u : ℤ := (a : ℤ) * γ 0 0 + (j : ℕ) * γ 1 0; let v : ℤ := (a : ℤ) * γ 1 0
  let p : ℕ := Int.gcd u v
  have hp_pos : 0 < p := Int.gcd_pos_iff.mpr <| by
    by_cases hc0 : γ 1 0 = 0
    · left; have hdet := sl_det_eq γ; rw [hc0, mul_zero, sub_zero] at hdet
      have ha_ne : γ 0 0 ≠ 0 := fun h ↦ by simp [h] at hdet
      dsimp [u]; rw [hc0, mul_zero, add_zero]; exact mul_ne_zero (Nat.cast_ne_zero.mpr ha.ne') ha_ne
    · right; exact mul_ne_zero (Nat.cast_ne_zero.mpr ha.ne') hc0
  let u' : ℤ := u / (p : ℤ); let v' : ℤ := v / (p : ℤ)
  have hu_eq : (p : ℤ) * u' = u := Int.mul_ediv_cancel' (Int.gcd_dvd_left u v)
  have hv_eq : (p : ℤ) * v' = v := Int.mul_ediv_cancel' (Int.gcd_dvd_right u v)
  have hcop_uv : IsCoprime u' v' := Int.isCoprime_iff_gcd_eq_one.mpr <| by
    have hmul : p * Int.gcd u' v' = p := by
      have h1 := (Int.gcd_mul_left (p : ℤ) u' v').symm
      rw [Int.natAbs_natCast, hu_eq, hv_eq] at h1; exact h1
    exact Nat.eq_of_mul_eq_mul_left hp_pos (by simpa using hmul)
  obtain ⟨y, x', hbez⟩ := hcop_uv; let x : ℤ := -x'
  have hγ'_det : (Matrix.of ![![u', x], ![v', y]] : Matrix (Fin 2) (Fin 2) ℤ).det = 1 := by
    rw [Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, x]; linarith
  let γ' : SL(2, ℤ) := ⟨Matrix.of ![![u', x], ![v', y]], hγ'_det⟩
  let m01 : ℤ := (a : ℤ) * γ 0 1 + (j : ℕ) * γ 1 1; let m11 : ℤ := (a : ℤ) * γ 1 1
  let q : ℤ := y * m01 - x * m11; let r : ℤ := -v' * m01 + u' * m11
  have hpr : (p : ℤ) * r = (a : ℤ) ^ 2 := by
    calc (p : ℤ) * r = -((p : ℤ) * v') * m01 + ((p : ℤ) * u') * m11 := by dsimp [r]; ring
      _ = -v * m01 + u * m11 := by rw [hu_eq, hv_eq]
      _ = (a : ℤ) ^ 2 * (γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0) := by dsimp [u, v, m01, m11]; ring
      _ = (a : ℤ) ^ 2 := by rw [sl_det_eq γ, mul_one]
  have hr_pos : 0 < r := by
    have : (0 : ℤ) < (a : ℤ) ^ 2 := by positivity
    have : (0 : ℤ) < (p : ℤ) := Nat.cast_pos.mpr hp_pos
    nlinarith
  have hrR_pos : (0 : ℝ) < (r : ℝ) := Int.cast_pos.mpr hr_pos
  have hrC_ne : (r : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hr_pos.ne'
  have hlin0 : u' * q + x * r = m01 := by
    dsimp [q, r]; linear_combination m01 * (by dsimp [x]; linarith : u' * y - v' * x = 1)
  have hlin1 : v' * q + y * r = m11 := by
    dsimp [q, r]; linear_combination m11 * (by dsimp [x]; linarith : u' * y - v' * x = 1)
  let φ : ℍ → ℍ := fun τ ↦ ofComplex (((p : ℂ) * (τ : ℂ) + (q : ℂ)) / (r : ℂ))
  have hφ_coe (τ : ℍ) : ((φ τ : ℍ) : ℂ) = ((p : ℂ) * (τ : ℂ) + (q : ℂ)) / (r : ℂ) := by
    have him : 0 < (((p : ℂ) * (τ : ℂ) + (q : ℂ)) / (r : ℂ)).im := by
      rw [← ofReal_intCast r, div_ofReal_im, add_im, ← ofReal_natCast, im_ofReal_mul,
        ← ofReal_intCast q, ofReal_im, add_zero, UpperHalfPlane.coe_im]
      exact div_pos (mul_pos (Nat.cast_pos.mpr hp_pos) τ.im_pos) hrR_pos
    dsimp only [φ]; rw [ofComplex_apply_of_im_pos him, UpperHalfPlane.coe_mk]
  have hφ_im (τ : ℍ) : (φ τ).im = ((p : ℝ) / (r : ℝ)) * τ.im := by
    rw [← UpperHalfPlane.coe_im, hφ_coe, ← ofReal_intCast r, div_ofReal_im, add_im,
      ← ofReal_natCast, im_ofReal_mul, ← ofReal_intCast q, ofReal_im, add_zero,
      UpperHalfPlane.coe_im, div_mul_eq_mul_div]
  have hden_rel (τ : ℍ) :
      denom (γ' : GL (Fin 2) ℝ) (φ τ) =
        (((a : ℝ) / (r : ℝ) : ℝ) : ℂ) * denom (γ : GL (Fin 2) ℝ) τ := by
    rw [sl_denom_eq, sl_denom_eq, hφ_coe]
    change (v' : ℂ) * (((p : ℂ) * (τ : ℂ) + (q : ℂ)) / (r : ℂ)) + (y : ℂ) = _
    have hvC : (p : ℂ) * (v' : ℂ) = (a : ℂ) * (γ 1 0 : ℂ) := by exact_mod_cast hv_eq
    have hlin1C : (v' : ℂ) * (q : ℂ) + (y : ℂ) * (r : ℂ) = (a : ℂ) * (γ 1 1 : ℂ) := by
      exact_mod_cast hlin1
    push_cast; field_simp [hrC_ne]; linear_combination (τ : ℂ) * hvC + hlin1C
  have hsmul_rel (τ : ℍ) :
      γ' • (φ τ) = ofComplex (((γ • τ : ℍ) : ℂ) + ((j : ℕ) : ℂ) / (a : ℂ)) := by
    ext
    rw [ofComplex_add_div_eq_vadd, UpperHalfPlane.coe_vadd, sl_coe_smul, sl_coe_smul,
      hden_rel, hφ_coe]
    change ((u' : ℂ) * (((p : ℂ) * (τ : ℂ) + (q : ℂ)) / (r : ℂ)) + (x : ℂ)) / _ = _
    have huC : (p : ℂ) * (u' : ℂ) = (a : ℂ) * (γ 0 0 : ℂ) + ((j : ℕ) : ℂ) * (γ 1 0 : ℂ) := by
      exact_mod_cast hu_eq
    have hlin0C : (u' : ℂ) * (q : ℂ) + (x : ℂ) * (r : ℂ) =
        (a : ℂ) * (γ 0 1 : ℂ) + ((j : ℕ) : ℂ) * (γ 1 1 : ℂ) := by exact_mod_cast hlin0
    have hden_s := sl_denom_eq γ τ
    push_cast; field_simp [hrC_ne, ha0, denom_ne_zero (γ : GL (Fin 2) ℝ) τ]
    rw [hden_s]; linear_combination (τ : ℂ) * huC + hlin0C
  obtain ⟨c₀, hc₀⟩ := hf γ'
  let lam : ℝ := (a : ℝ) / (r : ℝ)
  have hlam_pos : 0 < lam := div_pos (Nat.cast_pos.mpr ha) hrR_pos
  let scale : ℂ := (lam : ℂ) ^ ((k : ℂ) / 2)
  refine ⟨scale * c₀, ?_⟩
  have hrew (τ : ℍ) :
      ((denom (γ : GL (Fin 2) ℝ) τ) ^ ((k : ℂ) / 2))⁻¹ *
          f (ofComplex (((γ • τ : ℍ) : ℂ) + ((j : ℕ) : ℂ) / (a : ℂ))) - scale * c₀ =
        scale * (halfWeightSLSlash k γ' f (φ τ) - c₀) := by
    have hsc_ne : scale ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl (ofReal_ne_zero.mpr hlam_pos.ne'))
    rw [halfWeightSLSlash_def, hsmul_rel, hden_rel,
      ofReal_mul_cpow hlam_pos (denom_ne_zero (γ : GL (Fin 2) ℝ) τ), mul_inv, mul_sub,
      show scale * (scale⁻¹ * ((denom (γ : GL (Fin 2) ℝ) τ) ^ ((k : ℂ) / 2))⁻¹ *
        f (ofComplex (((γ • τ : ℍ) : ℂ) + ((j : ℕ) : ℂ) / (a : ℂ)))) =
        ((denom (γ : GL (Fin 2) ℝ) τ) ^ ((k : ℂ) / 2))⁻¹ *
          f (ofComplex (((γ • τ : ℍ) : ℂ) + ((j : ℕ) : ℂ) / (a : ℂ))) by
        rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hsc_ne, one_mul]]
  simp_rw [hrew]
  have hφ_tendsto : Tendsto φ atImInfty atImInfty := by
    rw [UpperHalfPlane.atImInfty, tendsto_comap_iff]; simp_rw [Function.comp_def, hφ_im]
    exact (tendsto_comap (f := UpperHalfPlane.im)).const_mul_atTop
      (div_pos (Nat.cast_pos.mpr hp_pos) hrR_pos)
  refine ((hc₀.comp_tendsto hφ_tendsto).const_mul_left scale).trans ?_
  have hrpow_eq (τ : ℍ) : ((φ τ).im : ℝ) ^ (-(1 / 2 : ℝ)) =
      (((p : ℝ) / (r : ℝ)) ^ (-(1 / 2 : ℝ))) * (τ.im : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [hφ_im, Real.mul_rpow (div_nonneg (Nat.cast_nonneg p) hrR_pos.le) τ.im_pos.le]
  simp_rw [Function.comp_def, hrpow_eq]; exact (isBigO_refl _ _).const_mul_left _

/-- **Cusp asymptotic stability for `progProj`**: if $f$ satisfies
$O((\mathrm{Im}\,\tau)^{-1/2})$ cusp asymptotics under `halfWeightSLSlash k γ` for every
$\gamma \in \mathrm{SL}_2(\mathbb{Z})$, then so does `progProj a b f` for every $a > 0$ and
$b \in \mathbb{Z}$. -/
theorem progProj_slash_asymptotic {a : ℕ} (ha : 0 < a) (b k : ℤ) {f : ℍ → ℂ}
    (hf : ∀ γ : SL(2, ℤ), ∃ c₀ : ℂ,
      (fun τ : ℍ ↦ halfWeightSLSlash k γ f τ - c₀) =O[atImInfty]
        (fun τ : ℍ ↦ (τ.im : ℝ) ^ (-(1 / 2 : ℝ))))
    (γ : SL(2, ℤ)) :
    ∃ d₀ : ℂ, (fun τ : ℍ ↦ halfWeightSLSlash k γ (progProj a b f) τ - d₀) =O[atImInfty]
      (fun τ : ℍ ↦ (τ.im : ℝ) ^ (-(1 / 2 : ℝ))) := by
  choose cⱼ hcⱼ using fun j : Fin a ↦ progProj_slash_term_asymptotic ha k hf γ j
  refine ⟨((a : ℂ))⁻¹ * ∑ j : Fin a,
      cexp (-2 * π * I * ((j : ℕ) : ℂ) * (b : ℂ) / (a : ℂ)) * cⱼ j, ?_⟩
  have hrew (τ : ℍ) :
      halfWeightSLSlash k γ (progProj a b f) τ -
        ((a : ℂ))⁻¹ * ∑ j : Fin a,
          cexp (-2 * π * I * ((j : ℕ) : ℂ) * (b : ℂ) / (a : ℂ)) * cⱼ j =
      ((a : ℂ))⁻¹ * (∑ j : Fin a, fun w : ℍ ↦
        cexp (-2 * π * I * ((j : ℕ) : ℂ) * (b : ℂ) / (a : ℂ)) *
          (((denom (γ : GL (Fin 2) ℝ) w) ^ ((k : ℂ) / 2))⁻¹ *
            f (ofComplex (((γ • w : ℍ) : ℂ) + ((j : ℕ) : ℂ) / (a : ℂ))) - cⱼ j)) τ := by
    rw [Finset.sum_apply, halfWeightSLSlash_def, progProj_def, ite_eq_right ha.ne',
      show ((denom (γ : GL (Fin 2) ℝ) τ) ^ ((k : ℂ) / 2))⁻¹ *
          (((a : ℂ))⁻¹ * ∑ j : Fin a,
            cexp (-2 * π * I * ((j : ℕ) : ℂ) * (b : ℂ) / (a : ℂ)) *
              f (ofComplex (((γ • τ : ℍ) : ℂ) + ((j : ℕ) : ℂ) / (a : ℂ)))) =
        ((a : ℂ))⁻¹ * ∑ j : Fin a,
          cexp (-2 * π * I * ((j : ℕ) : ℂ) * (b : ℂ) / (a : ℂ)) *
            (((denom (γ : GL (Fin 2) ℝ) τ) ^ ((k : ℂ) / 2))⁻¹ *
              f (ofComplex (((γ • τ : ℍ) : ℂ) + ((j : ℕ) : ℂ) / (a : ℂ)))) by
        rw [mul_left_comm, Finset.mul_sum]; congr 1
        exact Finset.sum_congr rfl fun _ _ ↦ by ring,
      ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [hrew]
  exact (IsBigO.sum fun j _ ↦ (hcⱼ j).const_mul_left _).const_mul_left _

end ProgressionProjection

end ModularForm
