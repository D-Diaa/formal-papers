module

public import PaperLib.NumericalAnalysis.TimeIntegration.SchrodingerPotential

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Analysis.ODE.Gronwall.TwoSided

/-!
# Strang Splitting Error Analysis for the Linear Schrödinger Equation

Establishes the Jahnke--Lubich second-order `O(t_n h²)` global error theory for Strang
time-splitting applied to `i ∂_t ψ = -Δ ψ + V ψ` on a finite-dimensional real inner product space
`E` under `V ∈ C_b⁴(E, ℝ; M)` and `ψ ∈ C([a, b], H²(E, ℂ))`. (The sharpness counterexample showing
that `V ∈ C_b²` alone is strictly insufficient is proved in
`PaperLib.NumericalAnalysis.TimeIntegration.SchrodingerStrangSharpness`.)

## Main declarations

* `SchrodingerSplitting.strangStep`, `norm_strangStep_apply`, `norm_strangStep_iterate_sub`:
  unitary Strang step on `L²(E, ℂ)` and `n`-step `L²` stability.
* `SchrodingerSplitting.IsSchrodingerH2Solution`, `norm_sobolevToLp2_isSchrodingerH2Solution`,
  `eqOn_isSchrodingerH2Solution`, `exists_isSchrodingerH2Solution`,
  `norm_isSchrodingerH2Solution_le`: `H²` TDSE solutions, `L²` conservation, uniqueness, global
  existence for `V ∈ C_b²`, and exponential `H²` growth bounds.
* `SchrodingerSplitting.duhamel_isSchrodingerH2Solution`,
  `norm_sobolevToLp2_sub_schrodingerPropagator_le`,
  `norm_schrodingerPropagator_mulPotentialOp_comm_le`, `norm_midpoint_sub_integral_le`,
  `norm_midpoint_schrodinger_comm_le`: Duhamel formula, commutator bound, Banach-valued midpoint
  Peano remainder, and second-commutator midpoint bound for `V ∈ C_b⁴`.
* `SchrodingerSplitting.strangErrorCoeff`, `norm_strangStep_sub_isSchrodingerH2Solution_le`,
  `norm_strangStep_iterate_sub_isSchrodingerH2Solution_le`: Jahnke--Lubich `O(h³)` local and
  `O(t_n h²)` global error bounds for `V ∈ C_b⁴` and `H²` solutions.

## References

* T. Jahnke and C. Lubich, *Error bounds for exponential operator splittings*,
  BIT Numer. Math. **40** (2000), no. 4, 735--744.
-/

public section

noncomputable section

open MeasureTheory Filter Topology FourierTransform TemperedDistribution InnerProductSpace
open PaperLib.Analysis.PDE.SchrodingerSobolev
open TauCeti (schrodingerPropagator phaseSymbol laplacianSymbol)
open scoped ENNReal NNReal SchwartzMap BesselPotentialSpace ComplexInnerProductSpace

namespace SchrodingerSplitting

private lemma h02 : (0 : ℝ) ≤ 2 := by norm_num

private theorem integral_eq_sub_of_hasDerivWithinAt_uIcc {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] {f f' : ℝ → X} {a b : ℝ}
    (hd : ∀ x ∈ Set.uIcc a b, HasDerivWithinAt f (f' x) (Set.uIcc a b) x)
    (hint : IntervalIntegrable f' volume a b) : ∫ x in a..b, f' x = f b - f a :=
  intervalIntegral.integral_eq_sub_of_hasDeriv_right (fun x hx ↦ (hd x hx).continuousWithinAt)
    (fun x hx ↦ ((hd x (Set.mem_Icc_of_Ioo hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2))
      |>.hasDerivWithinAt) hint

private theorem norm_integral_le_mul_pow_div {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : ℝ → X} {a b C : ℝ} {n : ℕ} (hab : a ≤ b)
    (hbd : ∀ s ∈ Set.Ioc a b, ‖f s‖ ≤ C * (s - a) ^ n) :
    ‖∫ s in a..b, f s‖ ≤ C * (b - a) ^ (n + 1) / (n + 1 : ℝ) := by
  have hn : (n + 1 : ℝ) ≠ 0 := by positivity
  have hprim (s : ℝ) : HasDerivAt (fun r : ℝ ↦ C * (r - a) ^ (n + 1) / (n + 1 : ℝ))
      (C * (s - a) ^ n) s :=
    ((((hasDerivAt_id s).sub_const a).pow (n + 1)).const_mul C).div_const (n + 1 : ℝ)
      |>.congr_deriv (by simp only [id_eq, Nat.add_sub_cancel]; push_cast; field_simp [hn])
  have hint := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) hab
    (Eventually.of_forall hbd) ((by fun_prop : Continuous _).intervalIntegrable a b)
  rwa [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hprim s)
    ((by fun_prop : Continuous _).intervalIntegrable a b), sub_self,
    zero_pow (Nat.succ_ne_zero n), mul_zero, zero_div, sub_zero] at hint

private theorem norm_integral_zero_le_mul_pow_div {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {f : ℝ → X} {h C : ℝ} {n : ℕ} (hh : 0 ≤ h)
    (hbd : ∀ s ∈ Set.Ioc 0 h, ‖f s‖ ≤ C * s ^ n) :
    ‖∫ s in (0 : ℝ)..h, f s‖ ≤ C * h ^ (n + 1) / (n + 1 : ℝ) := by
  simpa only [sub_zero] using norm_integral_le_mul_pow_div hh (by simpa only [sub_zero] using hbd)

/-! ### Part 1: Strang splitting step, unitarity, and exact `H²` solutions -/

section StrangAndSolutions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private theorem norm_sp (t : ℝ) (u : Lp ℂ 2 (volume : Measure E)) :
    ‖schrodingerPropagator ℂ t u‖ = ‖u‖ := TauCeti.norm_phasePropagator_apply laplacianSymbol t u

private theorem sp_add (t₁ t₂ : ℝ) (u : Lp ℂ 2 (volume : Measure E)) :
    schrodingerPropagator ℂ (t₁ + t₂) u =
      schrodingerPropagator ℂ t₁ (schrodingerPropagator ℂ t₂ u) :=
  TauCeti.phasePropagator_add_apply laplacianSymbol t₁ t₂ u

private theorem sp_zero (u : Lp ℂ 2 (volume : Measure E)) : schrodingerPropagator ℂ 0 u = u := by
  simp

private theorem mulPotentialOp_congr {V : E → ℝ} {M₁ M₂ : ℝ} (h1 : HasBoundedDerivs 0 V M₁)
    (h2 : HasBoundedDerivs 0 V M₂) : mulPotentialOp h1 = mulPotentialOp h2 := by
  ext1 u; apply Lp.ext
  filter_upwards [coeFn_mulPotentialOp h1 u, coeFn_mulPotentialOp h2 u] with x h₁ h₂; rw [h₁, h₂]

private theorem potentialPropagator_congr {V : E → ℝ} {M₁ M₂ : ℝ} (h1 : HasBoundedDerivs 0 V M₁)
    (h2 : HasBoundedDerivs 0 V M₂) (t : ℝ) :
    potentialPropagator h1 t = potentialPropagator h2 t := by
  ext1 u; apply Lp.ext
  filter_upwards [coeFn_potentialPropagator h1 t u, coeFn_potentialPropagator h2 t u] with x h₁ h₂
  rw [h₁, h₂]

private theorem sobolevToLp2_injective {s : ℝ} (hs : 0 ≤ s) :
    Function.Injective (sobolevToLp2 (E := E) hs) := fun u v huv ↦ by
  apply BesselPotentialSpace.ext
  rw [← toDistr_sobolevToLp2 hs u, ← toDistr_sobolevToLp2 hs v, huv]

private theorem continuous_sp_uncurry :
    Continuous fun p : ℝ × Lp ℂ 2 (volume : Measure E) ↦ schrodingerPropagator ℂ p.1 p.2 := by
  let e := BesselPotentialSpace.toLpₗᵢ E ℂ 0 2
  have hfun : (fun p : ℝ × Lp ℂ 2 (volume : Measure E) ↦ schrodingerPropagator ℂ p.1 p.2) =
      fun p ↦ e (schrodingerPropagatorH ℂ 0 p.1 (e.symm p.2)) := by
    ext1 p; rw [BesselPotentialSpace.toLpₗᵢ_apply, toLp_schrodingerPropagatorH,
      ← BesselPotentialSpace.toLpₗᵢ_apply, LinearIsometryEquiv.apply_symm_apply]
  rw [hfun]
  exact e.continuous.comp <| (continuous_schrodingerPropagatorH_uncurry (E := E) (F := ℂ)
    0).comp (continuous_fst.prodMk (e.symm.continuous.comp continuous_snd))

/-- One step of the symmetric Strang splitting `S(h/2) ∘ exp(-i h V) ∘ S(h/2)` on `L²(E, ℂ)`. -/
def strangStep {V : E → ℝ} {M : ℝ} (hV : HasBoundedDerivs 0 V M) (h : ℝ) :
    Lp ℂ 2 (volume : Measure E) →L[ℂ] Lp ℂ 2 (volume : Measure E) :=
  schrodingerPropagator ℂ (h / 2) ∘L potentialPropagator hV h ∘L schrodingerPropagator ℂ (h / 2)

/-- Definitional formula for `strangStep`. -/
theorem strangStep_def {V : E → ℝ} {M : ℝ} (hV : HasBoundedDerivs 0 V M) (h : ℝ) :
    strangStep hV h =
      schrodingerPropagator ℂ (h / 2) ∘L potentialPropagator hV h ∘L
        schrodingerPropagator ℂ (h / 2) := by rfl

/-- Applied form of `strangStep`. -/
theorem strangStep_apply {V : E → ℝ} {M : ℝ} (hV : HasBoundedDerivs 0 V M) (h : ℝ)
    (u : Lp ℂ 2 (volume : Measure E)) :
    strangStep hV h u =
      schrodingerPropagator ℂ (h / 2)
        (potentialPropagator hV h (schrodingerPropagator ℂ (h / 2) u)) := by rfl

/-- At step size `h = 0`, `strangStep` reduces to the identity operator on `L²(E, ℂ)`. -/
@[simp]
theorem strangStep_zero {V : E → ℝ} {M : ℝ} (hV : HasBoundedDerivs 0 V M) :
    strangStep hV 0 = ContinuousLinearMap.id ℂ (Lp ℂ 2 (volume : Measure E)) := by
  ext1 u; simp [strangStep_apply]

/-- Exact `L²` unitarity (isometry) of one Strang splitting step. -/
@[simp]
theorem norm_strangStep_apply {V : E → ℝ} {M : ℝ} (hV : HasBoundedDerivs 0 V M) (h : ℝ)
    (u : Lp ℂ 2 (volume : Measure E)) : ‖strangStep hV h u‖ = ‖u‖ := by
  rw [strangStep_apply, norm_sp, norm_potentialPropagator_apply, norm_sp]

/-- Exact `L²` stability of `n` iterates of the Strang splitting step. -/
theorem norm_strangStep_iterate_sub {V : E → ℝ} {M : ℝ} (hV : HasBoundedDerivs 0 V M) (h : ℝ)
    (n : ℕ) (u v : Lp ℂ 2 (volume : Measure E)) :
    ‖(strangStep hV h)^[n] u - (strangStep hV h)^[n] v‖ = ‖u - v‖ := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← map_sub,
      norm_strangStep_apply, ih]

/-- Predicate characterizing an exact `H²(E, ℂ)` solution `ψ` of `i ∂_t ψ = -Δ ψ + V ψ` on
`[a, b]`. -/
def IsSchrodingerH2Solution {V : E → ℝ} {M : ℝ} (hV : HasBoundedDerivs 0 V M)
    (ψ : ℝ → H^{2}(E, ℂ)) (a b : ℝ) : Prop :=
  ContinuousOn ψ (Set.Icc a b) ∧
    ∀ t ∈ Set.Icc a b,
      HasDerivWithinAt (fun s ↦ sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2) (ψ s))
        (Complex.I • laplacianOp (ψ t) +
          (-Complex.I) • mulPotentialOp hV (sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2) (ψ t)))
        (Set.Icc a b) t

/-- Definitional formula for `IsSchrodingerH2Solution`. -/
theorem isSchrodingerH2Solution_def {V : E → ℝ} {M : ℝ} (hV : HasBoundedDerivs 0 V M)
    (ψ : ℝ → H^{2}(E, ℂ)) (a b : ℝ) :
    IsSchrodingerH2Solution hV ψ a b =
      (ContinuousOn ψ (Set.Icc a b) ∧
        ∀ t ∈ Set.Icc a b,
          HasDerivWithinAt (fun s ↦ sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2) (ψ s))
            (Complex.I • laplacianOp (ψ t) +
              (-Complex.I) • mulPotentialOp hV (sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2) (ψ t)))
            (Set.Icc a b) t) := by rfl

/-- Characterization of `IsSchrodingerH2Solution`. -/
@[simp, grind =]
theorem isSchrodingerH2Solution_iff {V : E → ℝ} {M : ℝ} (hV : HasBoundedDerivs 0 V M)
    {ψ : ℝ → H^{2}(E, ℂ)} {a b : ℝ} :
    IsSchrodingerH2Solution hV ψ a b ↔
      ContinuousOn ψ (Set.Icc a b) ∧
        ∀ t ∈ Set.Icc a b,
          HasDerivWithinAt (fun s ↦ sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2) (ψ s))
            (Complex.I • laplacianOp (ψ t) +
              (-Complex.I) • mulPotentialOp hV (sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2) (ψ t)))
            (Set.Icc a b) t := by rfl

private theorem isSchrodingerH2Solution_congr {V : E → ℝ} {M₁ M₂ : ℝ}
    (h1 : HasBoundedDerivs 0 V M₁) (h2 : HasBoundedDerivs 0 V M₂) {ψ : ℝ → H^{2}(E, ℂ)}
    {a b : ℝ} : IsSchrodingerH2Solution h1 ψ a b ↔ IsSchrodingerH2Solution h2 ψ a b := by
  simp only [isSchrodingerH2Solution_iff, mulPotentialOp_congr h1 h2]

private theorem isSchrodingerH2Solution_mono {V : E → ℝ} {M : ℝ} (hV : HasBoundedDerivs 0 V M)
    {ψ : ℝ → H^{2}(E, ℂ)} {a b a' b' : ℝ} (hsub : Set.Icc a' b' ⊆ Set.Icc a b)
    (hψ : IsSchrodingerH2Solution hV ψ a b) : IsSchrodingerH2Solution hV ψ a' b' :=
  ⟨hψ.1.mono hsub, fun t ht ↦ (hψ.2 t (hsub ht)).mono hsub⟩

private theorem hasDerivWithinAt_norm_sq_complex {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {u : ℝ → H} {u' : H} {s : Set ℝ} {t : ℝ}
    (hu : HasDerivWithinAt u u' s t) :
    HasDerivWithinAt (fun r ↦ ‖u r‖ ^ 2) (2 * RCLike.re ⟪u t, u'⟫_ℂ) s t := by
  have hc := hu.continuousWithinAt; rw [hasDerivWithinAt_iff_isLittleO] at hu ⊢
  have hbig : (fun r ↦ u r - u t) =O[𝓝[s] t] fun r ↦ r - t := by
    simpa [sub_add_cancel] using hu.isBigO.add (Asymptotics.IsBigO.of_bound ‖u'‖
      (Eventually.of_forall fun r ↦
        (by rw [norm_smul, mul_comm] : ‖(r - t) • u'‖ ≤ ‖u'‖ * ‖r - t‖)))
  have h1 : (fun r ↦ ‖u r - u t‖ ^ 2) =o[𝓝[s] t] fun r ↦ r - t :=
    (((Asymptotics.isLittleO_one_iff ℝ).2 (by
      simpa [sub_self] using (hc.sub (continuousWithinAt_const (b := u t))).norm.tendsto))
      |>.mul_isBigO hbig.norm_left).congr (fun r ↦ by simp [sq]) (fun r ↦ by simp)
  have h2 : (fun r ↦ 2 * RCLike.re ⟪u t, u r - u t - (r - t) • u'⟫_ℂ) =o[𝓝[s] t] fun r ↦ r - t :=
    (Asymptotics.IsBigO.of_bound (2 * ‖u t‖) (Eventually.of_forall fun r ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg zero_le_two]
      exact (mul_le_mul_of_nonneg_left ((RCLike.abs_re_le_norm _).trans (norm_inner_le_norm _ _))
        zero_le_two).trans_eq (by ring))).trans_isLittleO hu
  refine (h1.add h2).congr (fun r ↦ ?_) (fun _ ↦ rfl)
  have hsq : ‖u r‖ ^ 2 = ‖u t‖ ^ 2 + 2 * RCLike.re ⟪u t, u r - u t⟫_ℂ + ‖u r - u t‖ ^ 2 := by
    simpa [add_sub_cancel] using norm_add_sq (𝕜 := ℂ) (u t) (u r - u t)
  rw [inner_sub_right, ← algebraMap_smul ℂ (r - t), inner_smul_right, Complex.coe_algebraMap,
    map_sub, RCLike.re_to_complex, RCLike.re_to_complex, RCLike.re_to_complex, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  simp only [smul_eq_mul, RCLike.re_to_complex] at hsq ⊢; linarith

/-- Conservation of the `L²` norm along any exact `H²` solution of `i ∂_t ψ = -Δ ψ + V ψ`. -/
theorem norm_sobolevToLp2_isSchrodingerH2Solution {V : E → ℝ} {M : ℝ}
    (hV : HasBoundedDerivs 0 V M) {ψ : ℝ → H^{2}(E, ℂ)} {a b t₀ t : ℝ}
    (hψ : IsSchrodingerH2Solution hV ψ a b) (ht₀ : t₀ ∈ Set.Icc a b) (ht : t ∈ Set.Icc a b) :
    ‖sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2) (ψ t)‖ =
      ‖sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2) (ψ t₀)‖ := by
  have hd : ∀ s ∈ Set.uIcc t₀ t,
      HasDerivWithinAt (fun r ↦ ‖sobolevToLp2 h02 (ψ r)‖ ^ 2) 0 (Set.uIcc t₀ t) s := fun s hs ↦
    ((hasDerivWithinAt_norm_sq_complex (hψ.2 s ((Set.uIcc_subset_Icc ht₀ ht) hs))).mono
      (Set.uIcc_subset_Icc ht₀ ht)).congr_deriv <| by
      rw [inner_add_right, map_add, re_inner_I_laplacianOp_eq_zero,
        re_inner_neg_I_mulPotentialOp_eq_zero, add_zero, mul_zero]
  have hftc := integral_eq_sub_of_hasDerivWithinAt_uIcc hd intervalIntegrable_const
  rw [intervalIntegral.integral_zero] at hftc
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by linarith)

/-- Uniqueness of exact `H²` solutions of `i ∂_t ψ = -Δ ψ + V ψ` on `[a, b]` for `V ∈ C_b⁰`. -/
theorem eqOn_isSchrodingerH2Solution {V : E → ℝ} {M : ℝ} (hV : HasBoundedDerivs 0 V M)
    {ψ₁ ψ₂ : ℝ → H^{2}(E, ℂ)} {a b t₀ : ℝ}
    (hψ₁ : IsSchrodingerH2Solution hV ψ₁ a b) (hψ₂ : IsSchrodingerH2Solution hV ψ₂ a b)
    (ht₀ : t₀ ∈ Set.Icc a b) (heq : ψ₁ t₀ = ψ₂ t₀) : Set.EqOn ψ₁ ψ₂ (Set.Icc a b) := by
  have hdiff : IsSchrodingerH2Solution hV (fun t ↦ ψ₁ t - ψ₂ t) a b :=
    ⟨hψ₁.1.sub hψ₂.1, fun t ht ↦ (((hψ₁.2 t ht).sub (hψ₂.2 t ht)).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ by simp [map_sub]) (by simp [map_sub])).congr_deriv
      (by simp only [map_sub, smul_sub]; abel)⟩
  intro t ht
  have hnorm := norm_sobolevToLp2_isSchrodingerH2Solution hV hdiff ht₀ ht
  rw [heq, sub_self, map_zero, norm_zero, norm_eq_zero, map_sub, sub_eq_zero] at hnorm
  exact sobolevToLp2_injective h02 hnorm

private theorem hasDerivWithinAt_sp_affine_sobolevToLp2 (c σ : ℝ) {u : ℝ → H^{2}(E, ℂ)}
    {v' : Lp ℂ 2 (volume : Measure E)} {s : Set ℝ} {t : ℝ}
    (hu : HasDerivWithinAt (fun r ↦ sobolevToLp2 h02 (u r)) v' s t) :
    HasDerivWithinAt (fun r ↦ schrodingerPropagator ℂ (c + σ * r) (sobolevToLp2 h02 (u r)))
      (σ • (Complex.I • laplacianOp (schrodingerPropagatorH ℂ 2 (c + σ * t) (u t))) +
        schrodingerPropagator ℂ (c + σ * t) v') s t := by
  let S := schrodingerPropagator (E := E) ℂ
  have haff : HasDerivAt (fun r : ℝ ↦ c + σ * r) σ t := by
    simpa [id_eq] using ((hasDerivAt_id t).const_mul σ).const_add c
  have hA : HasDerivWithinAt (fun r ↦ S (c + σ * r) (sobolevToLp2 h02 (u t)))
      (σ • (Complex.I • laplacianOp (schrodingerPropagatorH ℂ 2 (c + σ * t) (u t)))) s t :=
    ((HasDerivAt.scomp t (hasDerivAt_sobolevToLp2_schrodingerPropagatorH (c + σ * t) (u t)) haff)
      |>.congr_of_eventuallyEq (Eventually.of_forall fun r ↦
        schrodingerPropagator_comp_sobolevToLp2 (c + σ * r) (u t))).hasDerivWithinAt
  rw [hasDerivWithinAt_iff_isLittleO] at hu hA ⊢
  have hB : (fun r ↦ S (c + σ * r) (sobolevToLp2 h02 (u r) - sobolevToLp2 h02 (u t) -
      (r - t) • v')) =o[𝓝[s] t] fun r ↦ r - t :=
    (Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun r ↦ by rw [norm_sp, one_mul]))
      |>.trans_isLittleO hu
  have hC : (fun r ↦ (r - t) • (S (c + σ * r) v' - S (c + σ * t) v')) =o[𝓝[s] t]
      fun r ↦ r - t := by
    have h1 : Continuous fun r : ℝ ↦ S (c + σ * r) v' :=
      (TauCeti.continuous_phasePropagator_apply laplacianSymbol v').comp (by fun_prop)
    have hcont : Tendsto (fun r ↦ S (c + σ * r) v' - S (c + σ * t) v') (𝓝[s] t) (𝓝 0) := by
      simpa [sub_self] using ((h1.continuousAt (x := t)).tendsto.mono_left nhdsWithin_le_nhds).sub
        (tendsto_const_nhds (x := S (c + σ * t) v'))
    refine Asymptotics.isLittleO_iff.2 fun ε hε ↦ ?_
    filter_upwards [hcont (Metric.ball_mem_nhds 0 hε)] with r hr
    rw [norm_smul, mul_comm]
    have hnr : ‖S (c + σ * r) v' - S (c + σ * t) v'‖ < ε := by
      simpa [Metric.mem_ball, dist_zero_right] using hr
    exact mul_le_mul_of_nonneg_right hnr.le (norm_nonneg _)
  refine ((hA.add hB).add hC).congr (fun r ↦ ?_) (fun _ ↦ rfl)
  simp only [map_sub, ContinuousLinearMap.map_smul_of_tower, smul_add, smul_sub]; abel

private theorem norm_intervalIntegral_exp_abs_le {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {α R : ℝ} (hα : 0 < α) (hR : 0 ≤ R) (t₀ t : ℝ)
    {f : ℝ → X} (hb : ∀ s ∈ Set.uIcc t₀ t, ‖f s‖ ≤ Real.exp (α * |s - t₀|) * R) :
    ‖∫ s in t₀..t, f s‖ ≤ (Real.exp (α * |t - t₀|) / α) * R := by
  have hpos (a : ℝ) (ha : 0 ≤ a) {g : ℝ → X}
      (hg : ∀ u ∈ Set.Icc 0 a, ‖g u‖ ≤ Real.exp (α * u) * R) :
      ‖∫ u in (0 : ℝ)..a, g u‖ ≤ (Real.exp (α * a) / α) * R := by
    have hprim (u : ℝ) : HasDerivAt (fun r : ℝ ↦ (Real.exp (α * r) / α) * R)
        (Real.exp (α * u) * R) u :=
      (((hasDerivAt_id u).const_mul α).exp.div_const α).mul_const R
        |>.congr_deriv (by simp only [id_eq]; field_simp [hα.ne'])
    have hint := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) ha
      (Eventually.of_forall fun u hu ↦ hg u ⟨hu.1.le, hu.2⟩)
      ((by fun_prop : Continuous _).intervalIntegrable 0 a)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hprim u)
      ((by fun_prop : Continuous _).intervalIntegrable 0 a), mul_zero] at hint
    linarith [show (0 : ℝ) ≤ (Real.exp 0 / α) * R by positivity]
  rcases le_total t₀ t with ht | ht
  · have hc := intervalIntegral.integral_comp_add_left (f := f) t₀ (a := 0) (b := t - t₀)
    simp only [add_zero, add_sub_cancel] at hc; rw [← hc, abs_of_nonneg (sub_nonneg.2 ht)]
    exact hpos (t - t₀) (sub_nonneg.2 ht) fun u hu ↦ by
      simpa [add_sub_cancel_left, abs_of_nonneg hu.1] using
        hb (t₀ + u) (by rw [Set.uIcc_of_le ht]; exact ⟨by linarith [hu.1], by linarith [hu.2]⟩)
  · have hc := intervalIntegral.integral_comp_sub_left (f := f) t₀ (a := 0) (b := t₀ - t)
    simp only [sub_zero, sub_sub_cancel] at hc
    rw [intervalIntegral.integral_symm, norm_neg, ← hc, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.2 ht)]
    exact hpos (t₀ - t) (sub_nonneg.2 ht) fun u hu ↦ by
      simpa [sub_sub_cancel_left, abs_neg, abs_of_nonneg hu.1] using
        hb (t₀ - u) (by rw [Set.uIcc_of_ge ht]; exact ⟨by linarith [hu.2], by linarith [hu.1]⟩)

/-- Global existence and exponential `H²` growth bound for the linear Schrödinger equation
`i ∂_t ψ = -Δ ψ + V ψ` with `V ∈ C_b²(E, ℝ; M)` and initial datum `u₀ ∈ H²(E, ℂ)`. -/
theorem exists_isSchrodingerH2Solution {V : E → ℝ} {M : ℝ} (hV : HasBoundedDerivs 2 V M)
    {a b t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc a b) (u₀ : H^{2}(E, ℂ)) :
    ∃ ψ : ℝ → H^{2}(E, ℂ), ψ t₀ = u₀ ∧ IsSchrodingerH2Solution hV.of_le_zero ψ a b ∧
      ∀ t ∈ Set.Icc a b,
        ‖ψ t‖ ≤
          Real.exp ((2 + (Module.finrank ℝ E : ℝ) * (1 + 4 * Real.pi) / (4 * Real.pi ^ 2)) *
            M * |t - t₀|) * ‖u₀‖ := by
  have hab : a ≤ b := ht₀.1.trans ht₀.2; have hM : 0 ≤ M := hV.nonneg
  set C₂ : ℝ := 2 + (Module.finrank ℝ E : ℝ) * (1 + 4 * Real.pi) / (4 * Real.pi ^ 2)
  set α : ℝ := 2 * C₂ * M + 1; have hC₂ : 0 ≤ C₂ := by positivity
  have hα : 0 < α := by positivity
  let S2 := schrodingerPropagatorH (E := E) ℂ 2
  have hcS2 := continuous_schrodingerPropagatorH_uncurry (E := E) (F := ℂ) 2
  let ew (c s : ℝ) : ℂ := ((Real.exp (c * |s - t₀|) : ℝ) : ℂ)
  have hew (c s : ℝ) : ‖ew c s‖ = Real.exp (c * |s - t₀|) := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  let BCF := BoundedContinuousFunction (Set.Icc a b) H^{2}(E, ℂ)
  let g (ζ : BCF) (s : ℝ) : H^{2}(E, ℂ) :=
    ew α s • S2 (-s) ((-Complex.I) • mulPotentialH2 hV (S2 s (ζ (Set.projIcc a b hab s))))
  have hg_cont (ζ : BCF) : Continuous (g ζ) := by
    dsimp only [g, S2, ew]
    exact (by fun_prop : Continuous fun s : ℝ ↦ ((Real.exp (α * |s - t₀|) : ℝ) : ℂ)).smul <|
      hcS2.comp <| continuous_neg.prodMk <| ((mulPotentialH2 hV).continuous.comp <|
        hcS2.comp <| continuous_id.prodMk (ζ.continuous.comp continuous_projIcc)).const_smul
        (-Complex.I)
  let Φ (ζ : BCF) : BCF := BoundedContinuousFunction.mkOfCompact
    ⟨fun t : Set.Icc a b ↦ ew (-α) t • (S2 (-t₀) u₀ + ∫ s in t₀..(t : ℝ), g ζ s),
      (by fun_prop : Continuous fun t : Set.Icc a b ↦ ew (-α) t).smul (continuous_const.add
        ((intervalIntegral.continuous_primitive (fun _ _ ↦ (hg_cont ζ).intervalIntegrable _ _)
          t₀).comp continuous_subtype_val))⟩
  have hcontract : ContractingWith (1 / 2 : ℝ≥0) Φ := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun ζ₁ ζ₂ ↦ ?_⟩
    rw [dist_eq_norm, dist_eq_norm, BoundedContinuousFunction.norm_le (by positivity)]
    intro t; change ‖Φ ζ₁ t - Φ ζ₂ t‖ ≤ _
    rw [show Φ ζ₁ t - Φ ζ₂ t = ew (-α) t • ∫ s in t₀..(t : ℝ), (g ζ₁ s - g ζ₂ s) by
      change ew (-α) t • (S2 (-t₀) u₀ + ∫ s in t₀..(t : ℝ), g ζ₁ s) -
          ew (-α) t • (S2 (-t₀) u₀ + ∫ s in t₀..(t : ℝ), g ζ₂ s) = _
      rw [← smul_sub, add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub
        ((hg_cont ζ₁).intervalIntegrable t₀ t) ((hg_cont ζ₂).intervalIntegrable t₀ t)],
      norm_smul, hew]
    have hbd (s : ℝ) (_ : s ∈ Set.uIcc t₀ (t : ℝ)) :
        ‖g ζ₁ s - g ζ₂ s‖ ≤ Real.exp (α * |s - t₀|) * (C₂ * M * ‖ζ₁ - ζ₂‖) := by
      rw [show g ζ₁ s - g ζ₂ s = ew α s • S2 (-s) ((-Complex.I) •
          mulPotentialH2 hV (S2 s ((ζ₁ - ζ₂) (Set.projIcc a b hab s)))) by
        simp only [g, sub_apply, ← smul_sub, ← map_sub],
        norm_smul, hew, norm_schrodingerPropagatorH_apply, norm_smul, norm_neg,
        Complex.norm_I, one_mul]
      refine mul_le_mul_of_nonneg_left ((norm_mulPotentialH2_apply_le hV _).trans ?_)
        (Real.exp_pos _).le
      rw [norm_schrodingerPropagatorH_apply]
      exact mul_le_mul_of_nonneg_left (BoundedContinuousFunction.norm_coe_le_norm (ζ₁ - ζ₂) _)
        (by positivity)
    have h1 : Real.exp (-α * |(t : ℝ) - t₀|) * ‖∫ s in t₀..(t : ℝ), (g ζ₁ s - g ζ₂ s)‖ ≤
        (C₂ * M / α) * ‖ζ₁ - ζ₂‖ := by
      have hint := norm_intervalIntegral_exp_abs_le hα (by positivity) t₀ t hbd
      calc Real.exp (-α * |(t : ℝ) - t₀|) * ‖∫ s in t₀..(t : ℝ), (g ζ₁ s - g ζ₂ s)‖
          ≤ Real.exp (-α * |(t : ℝ) - t₀|) *
              (Real.exp (α * |(t : ℝ) - t₀|) / α * (C₂ * M * ‖ζ₁ - ζ₂‖)) :=
            mul_le_mul_of_nonneg_left hint (Real.exp_pos _).le
        _ = (Real.exp (-α * |(t : ℝ) - t₀|) * Real.exp (α * |(t : ℝ) - t₀|)) / α *
              (C₂ * M * ‖ζ₁ - ζ₂‖) := by ring
        _ = (C₂ * M / α) * ‖ζ₁ - ζ₂‖ := by
            rw [← Real.exp_add, show -α * |(t : ℝ) - t₀| + α * |(t : ℝ) - t₀| = 0 by ring,
              Real.exp_zero, one_div]; ring
    have h2 : C₂ * M / α ≤ ((1 / 2 : ℝ≥0) : ℝ) := by
      rw [show ((1 / 2 : ℝ≥0) : ℝ) = (1 : ℝ) / 2 by norm_num, div_le_div_iff₀ hα zero_lt_two]
      linarith
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
  set ζ := hcontract.fixedPoint Φ
  let η (t : ℝ) : H^{2}(E, ℂ) := S2 (-t₀) u₀ + ∫ s in t₀..t, g ζ s
  let ψ (t : ℝ) : H^{2}(E, ℂ) := S2 t (η t)
  have hg_eq (s : ℝ) (hs : s ∈ Set.Icc a b) :
      g ζ s = S2 (-s) ((-Complex.I) • mulPotentialH2 hV (ψ s)) := by
    have hval := congrFun (congrArg DFunLike.coe hcontract.fixedPoint_isFixedPt) ⟨s, hs⟩
    change ew (-α) s • η s = ζ ⟨s, hs⟩ at hval
    have hζ : ew α s • ζ ⟨s, hs⟩ = η s := by
      rw [← hval, smul_smul]; dsimp only [ew]
      rw [← Complex.ofReal_mul, ← Real.exp_add,
        show α * |s - t₀| + -α * |s - t₀| = 0 by ring, Real.exp_zero, Complex.ofReal_one, one_smul]
    simp only [g, ψ, Set.projIcc_of_mem hab hs, ← hζ, map_smul]; rw [smul_comm]
  have hη_deriv (t : ℝ) : HasDerivAt η (g ζ t) t :=
    ((hasDerivAt_const t (S2 (-t₀) u₀)).add (intervalIntegral.integral_hasDerivAt_right
      ((hg_cont ζ).intervalIntegrable t₀ t) ((hg_cont ζ).stronglyMeasurableAtFilter volume (𝓝 t))
      (hg_cont ζ).continuousAt)).congr_deriv (zero_add _)
  have hψ_sol : IsSchrodingerH2Solution hV.of_le_zero ψ a b := by
    refine ⟨(hcS2.comp (continuous_id.prodMk (continuous_const.add
      (intervalIntegral.continuous_primitive (fun _ _ ↦ (hg_cont ζ).intervalIntegrable _ _)
        t₀)))).continuousOn, fun t ht ↦ ?_⟩
    have hιη := (((sobolevToLp2 (E := E) h02).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t
      (hη_deriv t)).hasDerivWithinAt (s := Set.Icc a b)
    refine ((hasDerivWithinAt_sp_affine_sobolevToLp2 0 1 hιη).congr_of_eventuallyEq
      (Eventually.of_forall fun r ↦ by
        dsimp only [ψ]; rw [zero_add, one_mul, schrodingerPropagator_comp_sobolevToLp2])
      (by dsimp only [ψ]; rw [zero_add, one_mul, schrodingerPropagator_comp_sobolevToLp2]))
      |>.congr_deriv ?_
    rw [zero_add, one_mul, one_smul, hg_eq t ht, ContinuousLinearMap.coe_restrictScalars',
      schrodingerPropagator_comp_sobolevToLp2, schrodingerPropagatorH_apply_neg_self,
      map_smul, sobolevToLp2_mulPotentialH2]
  refine ⟨ψ, by simp [ψ, η, S2], hψ_sol, fun t ht ↦ ?_⟩
  have hgron := TauCeti.norm_le_gronwallBound_of_norm_derivWithin_le ht₀ (f := η) (f' := g ζ)
    (δ := ‖u₀‖) (K := C₂ * M) (ε := 0) (fun s _ ↦ (hη_deriv s).hasDerivWithinAt) (by simp [η, S2])
    (fun s hs ↦ by
      rw [hg_eq s hs, norm_schrodingerPropagatorH_apply, norm_smul, norm_neg,
        Complex.norm_I, one_mul, add_zero]
      exact (norm_mulPotentialH2_apply_le hV (ψ s)).trans_eq (by
        rw [show ‖ψ s‖ = ‖η s‖ from norm_schrodingerPropagatorH_apply 2 s (η s)])) t ht
  rw [gronwallBound_ε0, mul_comm] at hgron; simpa [ψ, S2] using hgron

/-- Exponential `H²` growth bound for any exact `H²` solution when `V ∈ C_b²(E, ℝ; M)`. -/
theorem norm_isSchrodingerH2Solution_le {V : E → ℝ} {M : ℝ} (hV : HasBoundedDerivs 2 V M)
    {ψ : ℝ → H^{2}(E, ℂ)} {a b t₀ t : ℝ}
    (hψ : IsSchrodingerH2Solution hV.of_le_zero ψ a b) (ht₀ : t₀ ∈ Set.Icc a b)
    (ht : t ∈ Set.Icc a b) :
    ‖ψ t‖ ≤
      Real.exp ((2 + (Module.finrank ℝ E : ℝ) * (1 + 4 * Real.pi) / (4 * Real.pi ^ 2)) *
        M * |t - t₀|) * ‖ψ t₀‖ := by
  obtain ⟨φ, hφ0, hφsol, hφbd⟩ := exists_isSchrodingerH2Solution hV ht₀ (ψ t₀)
  rw [eqOn_isSchrodingerH2Solution hV.of_le_zero hψ hφsol ht₀ hφ0.symm ht]; exact hφbd t ht

private theorem intervalIntegrable_sp_mul_sp {V : E → ℝ} {M : ℝ} (hV : HasBoundedDerivs 0 V M)
    (t a b : ℝ) (v : Lp ℂ 2 (volume : Measure E)) :
    IntervalIntegrable (fun σ ↦ schrodingerPropagator ℂ (t - σ)
      (mulPotentialOp hV (schrodingerPropagator ℂ σ v))) volume a b :=
  (continuous_sp_uncurry.comp <| (continuous_const.sub continuous_id).prodMk
    ((mulPotentialOp hV).continuous.comp
      (TauCeti.continuous_phasePropagator_apply laplacianSymbol v))).intervalIntegrable a b

end StrangAndSolutions

/-! ### Part 2: Duhamel formula, propagator--potential commutator, and midpoint quadrature -/

section DuhamelAndMidpoint

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Duhamel representation for an exact `H²` solution of `i ∂_t ψ = -Δ ψ + V ψ`. -/
theorem duhamel_isSchrodingerH2Solution {V : E → ℝ} {M : ℝ} (hV : HasBoundedDerivs 0 V M)
    {ψ : ℝ → H^{2}(E, ℂ)} {a b t₀ t₁ : ℝ}
    (hψ : IsSchrodingerH2Solution hV ψ a b) (ht₀ : t₀ ∈ Set.Icc a b) (ht₁ : t₁ ∈ Set.Icc a b) :
    sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2) (ψ t₁) =
      schrodingerPropagator ℂ (t₁ - t₀) (sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2) (ψ t₀)) +
        ∫ s in t₀..t₁, schrodingerPropagator ℂ (t₁ - s)
          ((-Complex.I) • mulPotentialOp hV (sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2) (ψ s))) := by
  have hsub : Set.uIcc t₀ t₁ ⊆ Set.Icc a b := Set.uIcc_subset_Icc ht₀ ht₁
  have hderiv (s : ℝ) (hs : s ∈ Set.uIcc t₀ t₁) :
      HasDerivWithinAt (fun r ↦ schrodingerPropagator ℂ (t₁ - r) (sobolevToLp2 h02 (ψ r)))
        (schrodingerPropagator ℂ (t₁ - s)
          ((-Complex.I) • mulPotentialOp hV (sobolevToLp2 h02 (ψ s)))) (Set.uIcc t₀ t₁) s := by
    refine ((hasDerivWithinAt_sp_affine_sobolevToLp2 t₁ (-1)
      ((hψ.2 s (hsub hs)).mono hsub)).congr_of_eventuallyEq
      (Eventually.of_forall fun r ↦ by simp only [neg_one_mul, ← sub_eq_add_neg])
      (by simp only [neg_one_mul, ← sub_eq_add_neg])).congr_deriv ?_
    simp only [neg_one_mul, ← sub_eq_add_neg, neg_one_smul, map_add, map_smul,
      schrodingerPropagator_laplacianOp, neg_add_cancel_left]
  have hcont : ContinuousOn (fun s ↦ schrodingerPropagator ℂ (t₁ - s)
      ((-Complex.I) • mulPotentialOp hV (sobolevToLp2 h02 (ψ s)))) (Set.uIcc t₀ t₁) :=
    continuous_sp_uncurry.comp_continuousOn <| (continuous_const.sub continuous_id).continuousOn
      |>.prodMk (((mulPotentialOp hV).continuous.comp (sobolevToLp2 h02).continuous)
        |>.comp_continuousOn (hψ.1.mono hsub) |>.const_smul (-Complex.I))
  have hftc := integral_eq_sub_of_hasDerivWithinAt_uIcc hderiv hcont.intervalIntegrable
  rw [sub_self, sp_zero] at hftc; exact eq_add_of_sub_eq' hftc.symm

/-- First-order `L²` deviation of an exact `H²` solution from free Schrödinger evolution. -/
theorem norm_sobolevToLp2_sub_schrodingerPropagator_le {V : E → ℝ} {M : ℝ}
    (hV : HasBoundedDerivs 0 V M) {ψ : ℝ → H^{2}(E, ℂ)} {a b t₀ s : ℝ}
    (hψ : IsSchrodingerH2Solution hV ψ a b) (ht₀ : t₀ ∈ Set.Icc a b) (hs : s ∈ Set.Icc a b) :
    ‖sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2) (ψ s) -
        schrodingerPropagator ℂ (s - t₀) (sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2) (ψ t₀))‖ ≤
      |s - t₀| * M * ‖sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2) (ψ t₀)‖ := by
  rw [duhamel_isSchrodingerH2Solution hV hψ ht₀ hs, add_sub_cancel_left]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := M * ‖sobolevToLp2 h02 (ψ t₀)‖)
    fun τ hτ ↦ ?_).trans_eq (by ring)
  rw [norm_sp, norm_smul, norm_neg, Complex.norm_I, one_mul]
  exact (norm_mulPotentialOp_apply_le hV _).trans_eq <| by
    rw [norm_sobolevToLp2_isSchrodingerH2Solution hV hψ ht₀
      ((Set.uIcc_subset_Icc ht₀ hs) (Set.uIoc_subset_uIcc hτ))]

private theorem hasDerivAt_sp_mulPotential_orbit {V : E → ℝ} {M : ℝ} (hV : HasBoundedDerivs 2 V M)
    (r τ : ℝ) (w : H^{2}(E, ℂ)) :
    HasDerivAt (fun s ↦ schrodingerPropagator ℂ (r - s)
        (mulPotentialOp hV.of_le_zero (schrodingerPropagator ℂ s (sobolevToLp2 h02 w))))
      ((-Complex.I) • schrodingerPropagator ℂ (r - τ)
        (commLaplacianPotential hV (schrodingerPropagatorH ℂ 2 τ w))) τ := by
  have hu : HasDerivAt
      (fun s ↦ sobolevToLp2 h02 (mulPotentialH2 hV (schrodingerPropagatorH ℂ 2 s w)))
      (mulPotentialOp hV.of_le_zero
        (Complex.I • laplacianOp (schrodingerPropagatorH ℂ 2 τ w))) τ :=
    (((mulPotentialOp hV.of_le_zero).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt τ
      (hasDerivAt_sobolevToLp2_schrodingerPropagatorH τ w)).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ by
        change sobolevToLp2 h02 _ = mulPotentialOp hV.of_le_zero _
        rw [sobolevToLp2_mulPotentialH2])
  refine (((hasDerivWithinAt_sp_affine_sobolevToLp2 r (-1) hu.hasDerivWithinAt).hasDerivAt
    Filter.univ_mem).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
      simp only [neg_one_mul, ← sub_eq_add_neg, sobolevToLp2_mulPotentialH2,
        schrodingerPropagator_comp_sobolevToLp2])).congr_deriv ?_
  simp only [neg_one_mul, ← sub_eq_add_neg, map_smul, ← schrodingerPropagator_laplacianOp,
    commLaplacianPotential_eq_sub, map_sub, smul_sub, neg_smul, sub_neg_eq_add, one_smul]

/-- Quantitative `H² → L²` commutator bound between the free Schrödinger propagator and bounded
potential multiplication when `V ∈ C_b²(E, ℝ; M)`. -/
theorem norm_schrodingerPropagator_mulPotentialOp_comm_le {V : E → ℝ} {M : ℝ}
    (hV : HasBoundedDerivs 2 V M) (r : ℝ) (w : H^{2}(E, ℂ)) :
    ‖schrodingerPropagator ℂ r
        (mulPotentialOp hV.of_le_zero (sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2) w)) -
      mulPotentialOp hV.of_le_zero
        (schrodingerPropagator ℂ r (sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2) w))‖ ≤
      |r| * ((Module.finrank ℝ E : ℝ) * (1 + 4 * Real.pi)) * M * ‖w‖ := by
  have hcont : Continuous fun s : ℝ ↦ (-Complex.I) • schrodingerPropagator ℂ (r - s)
      (commLaplacianPotential hV (schrodingerPropagatorH ℂ 2 s w)) :=
    (continuous_sp_uncurry.comp <| (continuous_const.sub continuous_id).prodMk
      ((commLaplacianPotential hV).continuous.comp
        (continuous_schrodingerPropagatorH_apply 2 w))).const_smul (-Complex.I)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ hasDerivAt_sp_mulPotential_orbit hV r s w) (hcont.intervalIntegrable 0 r)
  simp only [sub_self, sub_zero, sp_zero] at hftc
  rw [← norm_neg, neg_sub, ← hftc]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C :=
      ((Module.finrank ℝ E : ℝ) * (1 + 4 * Real.pi)) * M * ‖w‖) fun s _ ↦ ?_).trans_eq
    (by rw [sub_zero]; ring)
  rw [norm_smul, norm_neg, Complex.norm_I, one_mul, norm_sp]
  exact (norm_commLaplacianPotential_le hV _).trans_eq
    (by rw [norm_schrodingerPropagatorH_apply])

/-- Banach-valued midpoint quadrature error bound via the Peano kernel on `[0, h]`. -/
theorem norm_midpoint_sub_integral_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] {h K : ℝ} (hh : 0 ≤ h) {F F' F'' : ℝ → X}
    (hF' : ∀ s ∈ Set.Icc 0 h, HasDerivWithinAt F (F' s) (Set.Icc 0 h) s)
    (hF'' : ∀ s ∈ Set.Icc 0 h, HasDerivWithinAt F' (F'' s) (Set.Icc 0 h) s)
    (hcont'' : ContinuousOn F'' (Set.Icc 0 h)) (hK : ∀ s ∈ Set.Icc 0 h, ‖F'' s‖ ≤ K) :
    ‖h • F (h / 2) - ∫ s in (0 : ℝ)..h, F s‖ ≤ (K / 24) * h ^ 3 := by
  have ha0 : 0 ≤ h / 2 := by linarith
  have hah : h / 2 ≤ h := by linarith
  have hs1 : Set.Icc 0 (h / 2) ⊆ Set.Icc 0 h := Set.Icc_subset_Icc_right hah
  have hs2 : Set.Icc (h / 2) h ⊆ Set.Icc 0 h := Set.Icc_subset_Icc_left ha0
  have hibp {G G' G'' : ℝ → X}
      (hG' : ∀ s ∈ Set.Icc 0 (h / 2), HasDerivWithinAt G (G' s) (Set.Icc 0 (h / 2)) s)
      (hG'' : ∀ s ∈ Set.Icc 0 (h / 2), HasDerivWithinAt G' (G'' s) (Set.Icc 0 (h / 2)) s)
      (hc'' : ContinuousOn G'' (Set.Icc 0 (h / 2))) :
      (h / 2) • G (h / 2) - ∫ s in (0 : ℝ)..(h / 2), G s =
        ((h / 2) ^ 2 / 2) • G' (h / 2) - ∫ s in (0 : ℝ)..(h / 2), (s ^ 2 / 2) • G'' s := by
    have hc' : ContinuousOn G' (Set.Icc 0 (h / 2)) := fun s hs ↦ (hG'' s hs).continuousWithinAt
    have h1 := intervalIntegral.integral_smul_deriv_eq_deriv_smul_of_hasDerivWithinAt
      (u := fun s : ℝ ↦ s) (u' := fun _ ↦ (1 : ℝ)) (v := G) (v' := G') (a := 0) (b := h / 2)
      (fun s _ ↦ (hasDerivAt_id s).hasDerivWithinAt)
      (fun s hs ↦ by rw [Set.uIcc_of_le ha0] at hs ⊢; exact hG' s hs)
      intervalIntegrable_const (hc'.mono (Set.uIcc_of_le ha0).le).intervalIntegrable
    have h2 := intervalIntegral.integral_smul_deriv_eq_deriv_smul_of_hasDerivWithinAt
      (u := fun s : ℝ ↦ s ^ 2 / 2) (u' := fun s ↦ s) (v := G') (v' := G'') (a := 0) (b := h / 2)
      (fun s _ ↦ (((hasDerivAt_pow 2 s).div_const 2).congr_deriv (by ring)).hasDerivWithinAt)
      (fun s hs ↦ by rw [Set.uIcc_of_le ha0] at hs ⊢; exact hG'' s hs)
      (continuous_id.intervalIntegrable 0 (h / 2))
      (hc''.mono (Set.uIcc_of_le ha0).le).intervalIntegrable
    simp only [one_smul, zero_smul, sub_zero, zero_pow two_ne_zero, zero_div] at h1 h2
    rw [← h1]; exact eq_sub_of_add_eq' (eq_sub_iff_add_eq.1 h2)
  have hrev : Set.MapsTo (fun s : ℝ ↦ h - s) (Set.Icc 0 (h / 2)) (Set.Icc 0 h) :=
    fun _ hs ↦ ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hL := hibp (fun s hs ↦ (hF' s (hs1 hs)).mono hs1) (fun s hs ↦ (hF'' s (hs1 hs)).mono hs1)
    (hcont''.mono hs1)
  have hR := hibp (G := fun s ↦ F (h - s)) (G' := fun s ↦ -F' (h - s)) (G'' := fun s ↦ F'' (h - s))
    (fun s hs ↦ ((hF' (h - s) (hrev hs)).scomp s
      ((hasDerivAt_const s h).sub (hasDerivAt_id s)).hasDerivWithinAt hrev).congr_deriv (by simp))
    (fun s hs ↦ (((hF'' (h - s) (hrev hs)).scomp s
      ((hasDerivAt_const s h).sub (hasDerivAt_id s)).hasDerivWithinAt hrev).neg).congr_deriv
      (by simp)) (hcont''.comp (continuous_const.sub continuous_id).continuousOn hrev)
  have hcomp := intervalIntegral.integral_comp_sub_left (f := F) h (a := 0) (b := h / 2)
  simp only [sub_zero, show h - h / 2 = h / 2 by ring] at hcomp hR
  have hcF : ContinuousOn F (Set.Icc 0 h) := fun s hs ↦ (hF' s hs).continuousWithinAt
  have hpeano : h • F (h / 2) - ∫ s in (0 : ℝ)..h, F s =
      -(∫ s in (0 : ℝ)..(h / 2), (s ^ 2 / 2) • F'' s) -
        ∫ s in (0 : ℝ)..(h / 2), (s ^ 2 / 2) • F'' (h - s) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
        (hcF.mono (by rw [Set.uIcc_of_le ha0]; exact hs1)).intervalIntegrable
        (hcF.mono (by rw [Set.uIcc_of_le hah]; exact hs2)).intervalIntegrable,
      ← hcomp, show h • F (h / 2) = (h / 2) • F (h / 2) + (h / 2) • F (h / 2) by
        rw [← add_smul, add_halves],
      show (h / 2) • F (h / 2) + (h / 2) • F (h / 2) -
          ((∫ s in (0 : ℝ)..(h / 2), F s) + ∫ s in (0 : ℝ)..(h / 2), F (h - s)) =
        ((h / 2) • F (h / 2) - ∫ s in (0 : ℝ)..(h / 2), F s) +
          ((h / 2) • F (h / 2) - ∫ s in (0 : ℝ)..(h / 2), F (h - s)) by abel, hL, hR]
    simp only [smul_neg]; abel
  have hbd (G : ℝ → X) (hG : ∀ s ∈ Set.Icc 0 (h / 2), ‖G s‖ ≤ K) :
      ‖∫ s in (0 : ℝ)..(h / 2), (s ^ 2 / 2) • G s‖ ≤ K * (h ^ 3 / 48) :=
    (norm_integral_zero_le_mul_pow_div (C := K / 2) (n := 2) ha0 fun s hs ↦ by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      exact (mul_le_mul_of_nonneg_left (hG s ⟨hs.1.le, hs.2⟩) (by positivity)).trans_eq
        (by ring)).trans_eq (by norm_num; ring)
  rw [hpeano]
  refine (norm_sub_le _ _).trans ?_; rw [norm_neg]
  exact (add_le_add (hbd F'' fun s hs ↦ hK s (hs1 hs))
    (hbd (fun s ↦ F'' (h - s)) fun s hs ↦ hK (h - s) (hrev hs))).trans_eq (by ring)

private theorem hasDerivAt_inclusion24_spH (t : ℝ) (u : H^{4}(E, ℂ)) :
    HasDerivAt (fun r : ℝ ↦ BesselPotentialSpace.inclusion (by norm_num : (2 : ℝ) ≤ 4)
        (schrodingerPropagatorH ℂ 4 r u))
      (Complex.I • laplacian4To2 (schrodingerPropagatorH ℂ 4 t u)) t := by
  have hs : (4 : ℝ) = 2 + 2 := by norm_num
  have hcopy (r : ℝ) : schrodingerPropagatorH ℂ (2 + 2) r (u.copy (2 + 2) hs) =
      (schrodingerPropagatorH ℂ 4 r u).copy (2 + 2) hs := by
    apply BesselPotentialSpace.injective_toLp E ℂ (2 + 2) 2
    rw [toLp_schrodingerPropagatorH, BesselPotentialSpace.toLp_copy _ hs,
      BesselPotentialSpace.toLp_copy _ hs, toLp_schrodingerPropagatorH]
  refine ((hasDerivAt_inclusion_schrodingerPropagatorH 2 t (u.copy (2 + 2) hs)).congr_deriv
    ?_).congr_of_eventuallyEq (Eventually.of_forall fun r ↦ ?_)
  · congr 1; apply BesselPotentialSpace.ext
    rw [toDistr_laplacian4To2, toDistr_laplacianH, hcopy t,
      BesselPotentialSpace.toDistr_copy _ hs]
  · apply BesselPotentialSpace.ext
    rw [BesselPotentialSpace.toDistr_inclusion, BesselPotentialSpace.toDistr_inclusion, hcopy r,
      BesselPotentialSpace.toDistr_copy _ hs]

/-- Second-commutator midpoint quadrature bound for the linear potential term in Strang splitting
when `V ∈ C_b⁴(E, ℝ; M)` and `u₀ ∈ H²(E, ℂ)`. -/
theorem norm_midpoint_schrodinger_comm_le {V : E → ℝ} {M : ℝ} (hV : HasBoundedDerivs 4 V M)
    {h : ℝ} (hh : 0 ≤ h) (u₀ : H^{2}(E, ℂ)) :
    ‖h • schrodingerPropagator ℂ (h / 2)
          (mulPotentialOp hV.of_le_zero
            (schrodingerPropagator ℂ (h / 2) (sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2) u₀))) -
        ∫ s in (0 : ℝ)..h, schrodingerPropagator ℂ (h - s)
          (mulPotentialOp hV.of_le_zero
            (schrodingerPropagator ℂ s (sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2) u₀)))‖ ≤
      (((Module.finrank ℝ E : ℝ) ^ 2 * (1 + 8 * Real.pi + 16 * Real.pi ^ 2)) * M / 24) *
        h ^ 3 * ‖u₀‖ := by
  let S := schrodingerPropagator (E := E) ℂ
  let MV := mulPotentialOp hV.of_le_zero; let ι := sobolevToLp2 (E := E) h02
  have hV2 : HasBoundedDerivs 2 V M := hV.mono_order (by decide : 2 ≤ 4)
  set C₄ : ℝ := (Module.finrank ℝ E : ℝ) ^ 2 * (1 + 8 * Real.pi + 16 * Real.pi ^ 2)
  have hG_cont : Continuous fun u : H^{2}(E, ℂ) ↦
      h • S (h / 2) (MV (S (h / 2) (ι u))) - ∫ s in (0 : ℝ)..h, S (h - s) (MV (S s (ι u))) := by
    refine Continuous.sub (by fun_prop) (LipschitzWith.continuous
      (K := ⟨h * M, mul_nonneg hh hV.nonneg⟩) (LipschitzWith.of_dist_le_mul fun v u ↦ ?_))
    rw [dist_eq_norm, dist_eq_norm, ← intervalIntegral.integral_sub
      (intervalIntegrable_sp_mul_sp hV.of_le_zero h 0 h (ι v))
      (intervalIntegrable_sp_mul_sp hV.of_le_zero h 0 h (ι u))]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := M * ‖v - u‖) (a := 0) (b := h)
      fun s _ ↦ ?_).trans_eq (by rw [sub_zero, abs_of_nonneg hh]; change _ = (h * M) * _; ring)
    rw [← map_sub, ← map_sub, ← map_sub, ← map_sub, norm_sp]
    exact (norm_mulPotentialOp_apply_le _ _).trans <| mul_le_mul_of_nonneg_left
      ((norm_sp _ _).trans_le (norm_sobolevToLp2_le _ _)) hV.nonneg
  refine (SchwartzMap.denseRange_toBesselPotentialSpaceCLM (E := E) (F := ℂ) (p := 2) 2
    ENNReal.ofNat_ne_top).induction_on u₀
    (isClosed_le hG_cont.norm (continuous_const.mul continuous_norm)) fun φ ↦ ?_
  set u4 : H^{4}(E, ℂ) := SchwartzMap.toBesselPotentialSpaceCLM 4 2 φ
  set u2 : H^{2}(E, ℂ) := SchwartzMap.toBesselPotentialSpaceCLM 2 2 φ
  have hu2 : BesselPotentialSpace.inclusion (by norm_num : (2 : ℝ) ≤ 4) u4 = u2 :=
    BesselPotentialSpace.inclusion_toBesselPotentialSpaceCLM (by norm_num : (2 : ℝ) ≤ 4) φ
  let w4 (r : ℝ) := schrodingerPropagatorH ℂ 4 r u4
  let w2 (r : ℝ) := schrodingerPropagatorH ℂ 2 r u2
  let F (s : ℝ) := S (h - s) (MV (S s (ι u2)))
  let F' (s : ℝ) := (-Complex.I) • S (h - s) (commLaplacianPotential hV2 (w2 s))
  let F'' (s : ℝ) := -(S (h - s) (doubleCommLaplacianPotential hV (w2 s)))
  have hF'' (s : ℝ) (_ : s ∈ Set.Icc 0 h) : HasDerivWithinAt F' (F'' s) (Set.Icc 0 h) s := by
    have hcomm : HasDerivAt (fun r ↦ ι (commLaplacianPotentialH2 hV (w4 r)))
        (commLaplacianPotential hV2 (Complex.I • laplacian4To2 (w4 s))) s :=
      (((commLaplacianPotential hV2).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s
        (hasDerivAt_inclusion24_spH s u4)).congr_of_eventuallyEq (Eventually.of_forall fun r ↦ by
          dsimp only [ι]; rw [sobolevToLp2_commLaplacianPotentialH2]; rfl)
    have hsm := (((hasDerivWithinAt_sp_affine_sobolevToLp2 h (-1) hcomm.hasDerivWithinAt).hasDerivAt
      Filter.univ_mem).const_smul (-Complex.I)).hasDerivWithinAt (s := Set.Icc 0 h)
    have hF'eq (r : ℝ) : F' r = (-Complex.I) • S (h + -1 * r)
        (ι (commLaplacianPotentialH2 hV (w4 r))) := by
      simp only [F', S, ι, w4, w2, neg_one_mul, ← sub_eq_add_neg,
        sobolevToLp2_commLaplacianPotentialH2, schrodingerPropagatorH_comp_inclusion, hu2]
    refine (hsm.congr_of_eventuallyEq (Eventually.of_forall hF'eq) (hF'eq s)).congr_deriv ?_
    simp only [F'', S, w4, w2, neg_one_mul, ← sub_eq_add_neg, neg_one_smul, map_smul,
      ← schrodingerPropagator_laplacianOp]
    rw [show -(Complex.I • S (h - s) (laplacianOp (commLaplacianPotentialH2 hV (w4 s)))) +
        Complex.I • S (h - s) (commLaplacianPotential hV2 (laplacian4To2 (w4 s))) =
      (-Complex.I) • S (h - s) (laplacianOp (commLaplacianPotentialH2 hV (w4 s)) -
        commLaplacianPotential hV2 (laplacian4To2 (w4 s))) by
      rw [map_sub, smul_sub, neg_smul, neg_smul, sub_neg_eq_add],
      laplacianOp_commLaplacianPotentialH2_sub_eq hV, schrodingerPropagatorH_comp_inclusion,
      hu2, smul_smul, show (-Complex.I) * (-Complex.I) = (-1 : ℂ) by simp, neg_one_smul]
  have hmid := norm_midpoint_sub_integral_le hh
    (fun s _ ↦ (hasDerivAt_sp_mulPotential_orbit hV2 h s u2).hasDerivWithinAt) hF''
    ((continuous_sp_uncurry.comp <| (continuous_const.sub continuous_id).prodMk
      ((doubleCommLaplacianPotential hV).continuous.comp
        (continuous_schrodingerPropagatorH_apply 2 u2))).neg.continuousOn)
    (fun s _ ↦ by
      simp only [F'', S, w2, norm_neg, norm_sp]
      exact (norm_doubleCommLaplacianPotential_le hV _).trans_eq
        (by rw [norm_schrodingerPropagatorH_apply]))
  have hhalf : h - h / 2 = h / 2 := by ring
  simpa only [F, S, MV, ι, hhalf, mulPotentialOp_congr hV2.of_le_zero hV.of_le_zero] using
    hmid.trans_eq (by ring : (C₄ * M * ‖u2‖ / 24) * h ^ 3 = (C₄ * M / 24) * h ^ 3 * ‖u2‖)

end DuhamelAndMidpoint

/-! ### Part 3: Jahnke--Lubich local `O(h³)` and global `O(t_n h²)` Strang error bounds -/

section JahnkeLubich

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Explicit dimension- and potential-bound-dependent coefficient for the Jahnke--Lubich
`O(h³)` local and `O(t_n h²)` global Strang splitting error bounds on `H²(E, ℂ)`. -/
def strangErrorCoeff (d : ℕ) (M : ℝ) : ℝ :=
  ((d : ℝ) ^ 2 * (1 + 8 * Real.pi + 16 * Real.pi ^ 2) / 24) * M +
    Real.pi ^ 2 * (3 + (d : ℝ) * (1 + 4 * Real.pi) / (4 * Real.pi ^ 2)) ^ 2 * M ^ 2 + M ^ 3 / 3

/-- Definitional formula for `strangErrorCoeff`. -/
theorem strangErrorCoeff_def (d : ℕ) (M : ℝ) :
    strangErrorCoeff d M =
      ((d : ℝ) ^ 2 * (1 + 8 * Real.pi + 16 * Real.pi ^ 2) / 24) * M +
        Real.pi ^ 2 * (3 + (d : ℝ) * (1 + 4 * Real.pi) / (4 * Real.pi ^ 2)) ^ 2 * M ^ 2 +
        M ^ 3 / 3 := by rfl

/-- Nonnegativity of `strangErrorCoeff d M` whenever `0 ≤ M`. -/
theorem strangErrorCoeff_nonneg (d : ℕ) {M : ℝ} (hM : 0 ≤ M) : 0 ≤ strangErrorCoeff d M := by
  rw [strangErrorCoeff_def]; positivity

private theorem norm_sp_sobolevToLp2_sub_le (t₁ t₂ : ℝ) (u : H^{2}(E, ℂ)) :
    ‖schrodingerPropagator ℂ t₁ (sobolevToLp2 h02 u) -
      schrodingerPropagator ℂ t₂ (sobolevToLp2 h02 u)‖ ≤ 4 * Real.pi ^ 2 * |t₁ - t₂| * ‖u‖ := by
  have hcont : Continuous fun s : ℝ ↦ Complex.I • laplacianOp (schrodingerPropagatorH ℂ 2 s u) :=
    (laplacianOp.continuous.comp
      (continuous_schrodingerPropagatorH_apply 2 u)).const_smul Complex.I
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := t₂) (b := t₁)
    (fun s _ ↦ hasDerivAt_sobolevToLp2_schrodingerPropagatorH s u) (hcont.intervalIntegrable t₂ t₁)
  rw [schrodingerPropagator_comp_sobolevToLp2, schrodingerPropagator_comp_sobolevToLp2, ← hftc]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 4 * Real.pi ^ 2 * ‖u‖)
    fun s _ ↦ ?_).trans_eq (by ring)
  rw [norm_smul, Complex.norm_I, one_mul]
  exact (norm_laplacianOp_apply_le _).trans_eq (by rw [norm_schrodingerPropagatorH_apply])

private theorem norm_strangStep_taylor_two_le {V : E → ℝ} {M : ℝ} (hV : HasBoundedDerivs 0 V M)
    {h : ℝ} (hh : 0 ≤ h) (u : Lp ℂ 2 (volume : Measure E)) :
    ‖strangStep hV h u - (schrodingerPropagator ℂ h u +
        (-Complex.I) • (h • schrodingerPropagator ℂ (h / 2)
          (mulPotentialOp hV (schrodingerPropagator ℂ (h / 2) u))) -
        (h ^ 2 / 2 : ℝ) • schrodingerPropagator ℂ (h / 2)
          (mulPotentialOp hV (mulPotentialOp hV (schrodingerPropagator ℂ (h / 2) u))))‖ ≤
      (M ^ 3 / 6) * h ^ 3 * ‖u‖ := by
  let S := schrodingerPropagator (E := E) ℂ
  let MV := mulPotentialOp hV; set w := S (h / 2) u
  have hrew : strangStep hV h u - (S h u + (-Complex.I) • (h • S (h / 2) (MV w)) -
      (h ^ 2 / 2 : ℝ) • S (h / 2) (MV (MV w))) =
      S (h / 2) (potentialPropagator hV h w - (w + (-Complex.I * (h : ℂ)) • MV w +
        (-((h : ℂ) ^ 2) / 2) • MV (MV w))) := by
    simp only [strangStep_apply, map_sub, map_add, map_smul, w, S, MV, ← sp_add, add_halves]
    rw [show (-Complex.I * (h : ℂ)) • schrodingerPropagator ℂ (h / 2) (mulPotentialOp hV w) =
        (-Complex.I) • (h • schrodingerPropagator ℂ (h / 2) (mulPotentialOp hV w)) by
      rw [← algebraMap_smul ℂ h, smul_smul, Complex.coe_algebraMap],
      show (-((h : ℂ) ^ 2) / 2) • schrodingerPropagator ℂ (h / 2)
          (mulPotentialOp hV (mulPotentialOp hV w)) =
        -((h ^ 2 / 2 : ℝ) • schrodingerPropagator ℂ (h / 2)
          (mulPotentialOp hV (mulPotentialOp hV w))) by
      rw [← algebraMap_smul ℂ (h ^ 2 / 2), ← neg_smul, Complex.coe_algebraMap]
      congr 1; push_cast; ring]
    abel
  rw [hrew, norm_sp]
  exact (norm_potentialPropagator_taylor_two_le hV h w).trans_eq <| by
    rw [abs_of_nonneg hh, norm_sp]; ring

private theorem continuous_duhamel_inner {V : E → ℝ} {M : ℝ} (hV : HasBoundedDerivs 0 V M)
    (v : Lp ℂ 2 (volume : Measure E)) :
    Continuous fun τ : ℝ ↦ ∫ σ in (0 : ℝ)..τ, schrodingerPropagator ℂ (τ - σ)
      (mulPotentialOp hV (schrodingerPropagator ℂ σ v)) := by
  have hneg : Continuous fun σ : ℝ ↦ schrodingerPropagator ℂ (-σ)
      (mulPotentialOp hV (schrodingerPropagator ℂ σ v)) :=
    continuous_sp_uncurry.comp <| continuous_neg.prodMk ((mulPotentialOp hV).continuous.comp
      (TauCeti.continuous_phasePropagator_apply laplacianSymbol v))
  have hfun : (fun τ : ℝ ↦ ∫ σ in (0 : ℝ)..τ, schrodingerPropagator ℂ (τ - σ)
        (mulPotentialOp hV (schrodingerPropagator ℂ σ v))) =
      fun τ ↦ schrodingerPropagator ℂ τ (∫ σ in (0 : ℝ)..τ, schrodingerPropagator ℂ (-σ)
        (mulPotentialOp hV (schrodingerPropagator ℂ σ v))) := by
    ext1 τ
    rw [← (schrodingerPropagator ℂ τ).intervalIntegral_comp_comm (hneg.intervalIntegrable 0 τ)]
    exact intervalIntegral.integral_congr fun σ _ ↦ by rw [← sp_add, ← sub_eq_add_neg]
  rw [hfun]
  exact continuous_sp_uncurry.comp <| continuous_id.prodMk <|
    intervalIntegral.continuous_primitive (fun _ _ ↦ hneg.intervalIntegrable _ _) 0

private theorem norm_duhamel_iterated_rem_le {V : E → ℝ} {M : ℝ} (hV : HasBoundedDerivs 0 V M)
    {ψ : ℝ → H^{2}(E, ℂ)} {a b t₀ h : ℝ} (hh : 0 ≤ h)
    (hψ : IsSchrodingerH2Solution hV ψ a b) (ht₀ : t₀ ∈ Set.Icc a b) (ht₁ : t₀ + h ∈ Set.Icc a b) :
    ‖sobolevToLp2 h02 (ψ (t₀ + h)) - (schrodingerPropagator ℂ h (sobolevToLp2 h02 (ψ t₀)) +
        (-Complex.I) • (∫ τ in (0 : ℝ)..h, schrodingerPropagator ℂ (h - τ)
          (mulPotentialOp hV (schrodingerPropagator ℂ τ (sobolevToLp2 h02 (ψ t₀))))) -
        ∫ τ in (0 : ℝ)..h, schrodingerPropagator ℂ (h - τ) (mulPotentialOp hV
          (∫ σ in (0 : ℝ)..τ, schrodingerPropagator ℂ (τ - σ)
            (mulPotentialOp hV (schrodingerPropagator ℂ σ (sobolevToLp2 h02 (ψ t₀)))))))‖ ≤
      (M ^ 3 / 6) * h ^ 3 * ‖sobolevToLp2 h02 (ψ t₀)‖ := by
  let S := schrodingerPropagator (E := E) ℂ
  let MV := mulPotentialOp hV; let ι := sobolevToLp2 (E := E) h02; have hM : 0 ≤ M := hV.nonneg
  let v₀ := ι (ψ t₀)
  have hmem (τ : ℝ) (hτ : τ ∈ Set.Icc 0 h) : t₀ + τ ∈ Set.Icc a b :=
    ⟨by linarith [ht₀.1, hτ.1], by linarith [ht₁.2, hτ.2]⟩
  have hduh (τ : ℝ) (hτ : τ ∈ Set.Icc 0 h) : ι (ψ (t₀ + τ)) = S τ v₀ +
      (-Complex.I) • ∫ σ in (0 : ℝ)..τ, S (τ - σ) (MV (ι (ψ (t₀ + σ)))) := by
    have hd := duhamel_isSchrodingerH2Solution hV hψ ht₀ (hmem τ hτ)
    simp_rw [add_sub_cancel_left, map_smul, intervalIntegral.integral_smul] at hd
    have hc := intervalIntegral.integral_comp_add_left
      (f := fun s ↦ S (t₀ + τ - s) (MV (ι (ψ s)))) t₀ (a := 0) (b := τ)
    simp only [add_zero, add_sub_add_left_eq_sub] at hc; rw [hd, ← hc]
  let w (τ : ℝ) :=
    ι (ψ (t₀ + τ)) - S τ v₀ - (-Complex.I) • ∫ σ in (0 : ℝ)..τ, S (τ - σ) (MV (S σ v₀))
  have hint_s (τ : ℝ) (hτ : τ ∈ Set.Icc 0 h) :
      IntervalIntegrable (fun σ ↦ S (τ - σ) (MV (ι (ψ (t₀ + σ))))) volume 0 τ :=
    (continuous_sp_uncurry.comp_continuousOn <| (continuous_const.sub continuous_id).continuousOn
      |>.prodMk ((MV.continuous.comp ι.continuous).comp_continuousOn
        (hψ.1.comp (continuous_const.add continuous_id).continuousOn fun σ hσ ↦
          hmem σ (by rw [Set.uIcc_of_le hτ.1] at hσ; exact ⟨hσ.1, hσ.2.trans hτ.2⟩))))
      |>.intervalIntegrable
  have hw_bd (τ : ℝ) (hτ : τ ∈ Set.Icc 0 h) : ‖w τ‖ ≤ (M ^ 2 * τ ^ 2 / 2) * ‖v₀‖ := by
    rw [show w τ = (-Complex.I) • ∫ σ in (0 : ℝ)..τ, S (τ - σ)
        (MV (ι (ψ (t₀ + σ)) - S σ v₀)) by
      dsimp only [w]
      rw [hduh τ hτ, add_sub_cancel_left, ← smul_sub,
        ← intervalIntegral.integral_sub (hint_s τ hτ) (intervalIntegrable_sp_mul_sp hV τ 0 τ _)]
      congr 1; exact intervalIntegral.integral_congr fun σ _ ↦ by rw [map_sub, map_sub],
      norm_smul, norm_neg, Complex.norm_I, one_mul]
    exact (norm_integral_zero_le_mul_pow_div (C := M ^ 2 * ‖v₀‖) (n := 1) hτ.1 fun σ hσ ↦ by
      rw [norm_sp, pow_one]
      have hdev := norm_sobolevToLp2_sub_schrodingerPropagator_le hV hψ ht₀
        (hmem σ ⟨hσ.1.le, hσ.2.trans hτ.2⟩)
      rw [add_sub_cancel_left, abs_of_nonneg hσ.1.le] at hdev
      exact (norm_mulPotentialOp_apply_le hV _).trans <|
        (mul_le_mul_of_nonneg_left hdev hM).trans_eq (by ring)).trans_eq (by norm_num; ring)
  have hint_c : IntervalIntegrable (fun τ ↦ (-Complex.I) • S (h - τ) (MV
      (∫ σ in (0 : ℝ)..τ, S (τ - σ) (MV (S σ v₀))))) volume 0 h :=
    ((continuous_sp_uncurry.comp <| (continuous_const.sub continuous_id).prodMk
      (MV.continuous.comp (continuous_duhamel_inner hV _))).const_smul (-Complex.I))
      |>.intervalIntegrable 0 h
  have hrew : ι (ψ (t₀ + h)) - (S h v₀ + (-Complex.I) •
        (∫ τ in (0 : ℝ)..h, S (h - τ) (MV (S τ v₀))) -
        ∫ τ in (0 : ℝ)..h, S (h - τ) (MV (∫ σ in (0 : ℝ)..τ, S (τ - σ) (MV (S σ v₀))))) =
      (-Complex.I) • ∫ τ in (0 : ℝ)..h, S (h - τ) (MV (w τ)) := by
    rw [show (fun τ ↦ S (h - τ) (MV (w τ))) = fun τ ↦
        (S (h - τ) (MV (ι (ψ (t₀ + τ)))) - S (h - τ) (MV (S τ v₀))) -
        (-Complex.I) • S (h - τ) (MV (∫ σ in (0 : ℝ)..τ, S (τ - σ) (MV (S σ v₀)))) by
      ext1 τ; simp only [w, map_sub, map_smul],
      intervalIntegral.integral_sub
        ((hint_s h ⟨hh, le_rfl⟩).sub (intervalIntegrable_sp_mul_sp hV h 0 h _)) hint_c,
      intervalIntegral.integral_sub (hint_s h ⟨hh, le_rfl⟩)
        (intervalIntegrable_sp_mul_sp hV h 0 h _),
      intervalIntegral.integral_smul, smul_sub, smul_sub, smul_smul,
      show (-Complex.I) * (-Complex.I) = (-1 : ℂ) by simp, neg_one_smul, sub_neg_eq_add,
      hduh h ⟨hh, le_rfl⟩]
    abel
  rw [hrew, norm_smul, norm_neg, Complex.norm_I, one_mul]
  exact (norm_integral_zero_le_mul_pow_div (C := M ^ 3 * ‖v₀‖ / 2) (n := 2) hh fun τ hτ ↦ by
    rw [norm_sp]
    exact (norm_mulPotentialOp_apply_le hV _).trans <|
      (mul_le_mul_of_nonneg_left (hw_bd τ ⟨hτ.1.le, hτ.2⟩) hM).trans_eq (by ring)).trans_eq
    (by norm_num; ring)

private theorem norm_quadratic_duhamel_quadrature_le {V : E → ℝ} {M : ℝ}
    (hV : HasBoundedDerivs 2 V M) {h : ℝ} (hh : 0 ≤ h) (u₀ : H^{2}(E, ℂ)) :
    ‖(∫ τ in (0 : ℝ)..h, schrodingerPropagator ℂ (h - τ) (mulPotentialOp hV.of_le_zero
          (∫ σ in (0 : ℝ)..τ, schrodingerPropagator ℂ (τ - σ)
            (mulPotentialOp hV.of_le_zero (schrodingerPropagator ℂ σ (sobolevToLp2 h02 u₀)))))) -
        (h ^ 2 / 2 : ℝ) • schrodingerPropagator ℂ (h / 2) (mulPotentialOp hV.of_le_zero
          (mulPotentialOp hV.of_le_zero (schrodingerPropagator ℂ (h / 2) (sobolevToLp2 h02 u₀))))‖ ≤
      Real.pi ^ 2 * (3 + (Module.finrank ℝ E : ℝ) * (1 + 4 * Real.pi) / (4 * Real.pi ^ 2)) ^ 2 *
        M ^ 2 * h ^ 3 * ‖u₀‖ := by
  let S := schrodingerPropagator (E := E) ℂ
  let MV := mulPotentialOp hV.of_le_zero; let ι := sobolevToLp2 (E := E) h02
  have hM : 0 ≤ M := hV.nonneg
  set C₂ : ℝ := 2 + (Module.finrank ℝ E : ℝ) * (1 + 4 * Real.pi) / (4 * Real.pi ^ 2)
  have hC₂ : 0 ≤ C₂ := by positivity
  let G₀ := S (h / 2) (MV (MV (S (h / 2) (ι u₀))))
  set K : ℝ := 2 * Real.pi ^ 2 * (C₂ + 1) ^ 2 * M ^ 2 * h * ‖u₀‖
  have hpt (τ σ : ℝ) (hτ : τ ∈ Set.Icc 0 h) (hσ : σ ∈ Set.Icc 0 τ) :
      ‖S (h - τ) (MV (S (τ - σ) (MV (S σ (ι u₀))))) - G₀‖ ≤ K := by
    let w₂ := mulPotentialH2 hV (schrodingerPropagatorH ℂ 2 σ u₀)
    let w₁ := mulPotentialH2 hV (schrodingerPropagatorH ℂ 2 (τ - σ) w₂)
    have hw₂ : ‖w₂‖ ≤ C₂ * M * ‖u₀‖ := (norm_mulPotentialH2_apply_le hV _).trans_eq
      (by rw [norm_schrodingerPropagatorH_apply])
    have hw₁ : ‖w₁‖ ≤ (C₂ * M) ^ 2 * ‖u₀‖ := ((norm_mulPotentialH2_apply_le hV _).trans_eq
      (by rw [norm_schrodingerPropagatorH_apply]) |>.trans
        (mul_le_mul_of_nonneg_left hw₂ (by positivity))).trans_eq (by ring)
    have heq1 : ι w₁ = MV (S (τ - σ) (ι w₂)) := by
      simp only [w₁, ι, MV, S, sobolevToLp2_mulPotentialH2, schrodingerPropagator_comp_sobolevToLp2]
    have heq2 : ι w₂ = MV (S σ (ι u₀)) := by
      simp only [w₂, ι, MV, S, sobolevToLp2_mulPotentialH2, schrodingerPropagator_comp_sobolevToLp2]
    have ht1 : ‖S (h - τ) (ι w₁) - S (h / 2) (ι w₁)‖ ≤
        2 * Real.pi ^ 2 * C₂ ^ 2 * M ^ 2 * h * ‖u₀‖ := by
      have : |h - τ - h / 2| ≤ h / 2 := abs_le.2 ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
      exact ((norm_sp_sobolevToLp2_sub_le _ _ w₁).trans
        (by gcongr : _ ≤ 4 * Real.pi ^ 2 * (h / 2) * ((C₂ * M) ^ 2 * ‖u₀‖))).trans_eq (by ring)
    have ht2 : ‖S (h / 2) (MV (S (τ - σ) (ι w₂))) - S (h / 2) (MV (ι w₂))‖ ≤
        4 * Real.pi ^ 2 * C₂ * M ^ 2 * h * ‖u₀‖ := by
      rw [← map_sub, ← map_sub, norm_sp]
      have : |τ - σ - 0| ≤ h := by
        rw [sub_zero, abs_of_nonneg (sub_nonneg.2 hσ.2)]; linarith [hσ.1, hτ.2]
      have hlip : ‖S (τ - σ) (ι w₂) - ι w₂‖ ≤ 4 * Real.pi ^ 2 * |τ - σ - 0| * ‖w₂‖ := by
        simpa only [sp_zero] using norm_sp_sobolevToLp2_sub_le (τ - σ) 0 w₂
      exact (((norm_mulPotentialOp_apply_le hV.of_le_zero _).trans
        (mul_le_mul_of_nonneg_left hlip hM)).trans
        (by gcongr : _ ≤ M * (4 * Real.pi ^ 2 * h * (C₂ * M * ‖u₀‖)))).trans_eq (by ring)
    have ht3 : ‖S (h / 2) (MV (MV (S σ (ι u₀)))) - G₀‖ ≤ 2 * Real.pi ^ 2 * M ^ 2 * h * ‖u₀‖ := by
      dsimp only [G₀]; rw [← map_sub, ← map_sub, ← map_sub, norm_sp]
      have : |σ - h / 2| ≤ h / 2 := abs_le.2 ⟨by linarith [hσ.1], by linarith [hσ.2, hτ.2]⟩
      exact (((norm_mulPotentialOp_apply_le hV.of_le_zero _).trans <|
        mul_le_mul_of_nonneg_left ((norm_mulPotentialOp_apply_le hV.of_le_zero _).trans <|
          mul_le_mul_of_nonneg_left (norm_sp_sobolevToLp2_sub_le _ _ u₀) hM) hM).trans
        (by gcongr : _ ≤ M * (M * (4 * Real.pi ^ 2 * (h / 2) * ‖u₀‖)))).trans_eq (by ring)
    rw [show S (h - τ) (MV (S (τ - σ) (MV (S σ (ι u₀))))) - G₀ =
        (S (h - τ) (ι w₁) - S (h / 2) (ι w₁)) +
        (S (h / 2) (MV (S (τ - σ) (ι w₂))) - S (h / 2) (MV (ι w₂))) +
        (S (h / 2) (MV (MV (S σ (ι u₀)))) - G₀) by rw [heq1, heq2]; abel]
    exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
      ((add_le_add (add_le_add ht1 ht2) ht3).trans_eq (by dsimp only [K]; ring))
  have hint_I₂ : IntervalIntegrable (fun τ ↦ S (h - τ) (MV (∫ σ in (0 : ℝ)..τ,
      S (τ - σ) (MV (S σ (ι u₀)))))) volume 0 h :=
    (continuous_sp_uncurry.comp <| (continuous_const.sub continuous_id).prodMk
      (MV.continuous.comp (continuous_duhamel_inner hV.of_le_zero _))).intervalIntegrable 0 h
  rw [show (h ^ 2 / 2 : ℝ) • G₀ = ∫ τ in (0 : ℝ)..h, τ • G₀ by
      rw [intervalIntegral.integral_smul_const, integral_id, zero_pow two_ne_zero, sub_zero],
    ← intervalIntegral.integral_sub hint_I₂
      ((by fun_prop : Continuous fun τ : ℝ ↦ τ • G₀).intervalIntegrable 0 h)]
  refine (norm_integral_zero_le_mul_pow_div (C := K) (n := 1) hh fun τ hτ ↦ ?_).trans_eq
    (by dsimp only [K, C₂]; norm_num; ring)
  have hpull := ((S (h - τ)).comp MV).intervalIntegral_comp_comm
    (intervalIntegrable_sp_mul_sp hV.of_le_zero τ 0 τ (ι u₀))
  simp only [ContinuousLinearMap.comp_apply] at hpull
  have hint_o : IntervalIntegrable (fun σ ↦ S (h - τ) (MV (S (τ - σ) (MV (S σ (ι u₀))))))
      volume 0 τ :=
    (((S (h - τ)).continuous.comp MV.continuous).comp (continuous_sp_uncurry.comp <|
      (continuous_const.sub continuous_id).prodMk (MV.continuous.comp
        (TauCeti.continuous_phasePropagator_apply laplacianSymbol _)))).intervalIntegrable 0 τ
  rw [← hpull, show τ • G₀ = ∫ _ in (0 : ℝ)..τ, G₀ by simp,
    ← intervalIntegral.integral_sub hint_o intervalIntegrable_const, pow_one]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := K) fun σ hσ ↦ ?_).trans_eq
    (by rw [sub_zero, abs_of_nonneg hτ.1.le])
  rw [Set.uIoc_of_le hτ.1.le] at hσ; exact hpt τ σ ⟨hτ.1.le, hτ.2⟩ ⟨hσ.1.le, hσ.2⟩

/-- **Jahnke--Lubich local error bound (`O(h³)`)**: for `V ∈ C_b⁴(E, ℝ; M)`, step size `h ≥ 0`,
and an exact `H²` solution `ψ` on `[a, b]` with `[t₀, t₀ + h] ⊆ [a, b]`, one Strang splitting
step has `L²` local error bounded by `strangErrorCoeff (dim E) M * h³ * ‖ψ t₀‖_{H²}`. -/
theorem norm_strangStep_sub_isSchrodingerH2Solution_le {V : E → ℝ} {M : ℝ}
    (hV : HasBoundedDerivs 4 V M) {ψ : ℝ → H^{2}(E, ℂ)} {a b t₀ h : ℝ} (hh : 0 ≤ h)
    (hψ : IsSchrodingerH2Solution hV.of_le_zero ψ a b)
    (ht₀ : t₀ ∈ Set.Icc a b) (ht₁ : t₀ + h ∈ Set.Icc a b) :
    ‖strangStep hV.of_le_zero h (sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2) (ψ t₀)) -
        sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2) (ψ (t₀ + h))‖ ≤
      strangErrorCoeff (Module.finrank ℝ E) M * h ^ 3 * ‖ψ t₀‖ := by
  let S := schrodingerPropagator (E := E) ℂ
  let MV := mulPotentialOp hV.of_le_zero; let ι := sobolevToLp2 (E := E) h02
  have hM : 0 ≤ M := hV.nonneg; have hV2 : HasBoundedDerivs 2 V M := hV.mono_order (by decide)
  have hR₁ := (norm_strangStep_taylor_two_le hV.of_le_zero hh (ι (ψ t₀))).trans <|
    mul_le_mul_of_nonneg_left (norm_sobolevToLp2_le _ (ψ t₀)) (by positivity)
  have hR₂ := (norm_duhamel_iterated_rem_le hV.of_le_zero hh hψ ht₀ ht₁).trans <|
    mul_le_mul_of_nonneg_left (norm_sobolevToLp2_le _ (ψ t₀)) (by positivity)
  have hA := norm_midpoint_schrodinger_comm_le hV hh (ψ t₀)
  have hB := norm_quadratic_duhamel_quadrature_le hV2 hh (ψ t₀)
  rw [mulPotentialOp_congr hV2.of_le_zero hV.of_le_zero] at hB
  let I₁ := ∫ τ in (0 : ℝ)..h, S (h - τ) (MV (S τ (ι (ψ t₀))))
  let I₂ := ∫ τ in (0 : ℝ)..h, S (h - τ) (MV (∫ σ in (0 : ℝ)..τ, S (τ - σ) (MV (S σ (ι (ψ t₀))))))
  let G₀ := S (h / 2) (MV (MV (S (h / 2) (ι (ψ t₀)))))
  let M₀ := h • S (h / 2) (MV (S (h / 2) (ι (ψ t₀))))
  rw [show strangStep hV.of_le_zero h (ι (ψ t₀)) - ι (ψ (t₀ + h)) =
      (-Complex.I) • (M₀ - I₁) + (I₂ - (h ^ 2 / 2 : ℝ) • G₀) +
        ((strangStep hV.of_le_zero h (ι (ψ t₀)) - (S h (ι (ψ t₀)) + (-Complex.I) • M₀ -
            (h ^ 2 / 2 : ℝ) • G₀)) -
          (ι (ψ (t₀ + h)) - (S h (ι (ψ t₀)) + (-Complex.I) • I₁ - I₂))) by rw [smul_sub]; abel,
    strangErrorCoeff_def]
  refine ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (norm_sub_le _ _))).trans ?_
  rw [norm_smul, norm_neg, Complex.norm_I, one_mul]
  exact (add_le_add (add_le_add hA hB) (add_le_add hR₁ hR₂)).trans_eq (by ring)

/-- **Jahnke--Lubich global error bound (`O(t_n h²)`)**: for `V ∈ C_b⁴(E, ℝ; M)`, step size
`h ≥ 0`, `n` uniform steps `[t₀, t₀ + n h] ⊆ [a, b]`, and an exact `H²` solution `ψ`, the global
`L²` Strang splitting error is bounded by
`(n h) h² * strangErrorCoeff (dim E) M * sup_{j < n} ‖ψ (t₀ + j h)‖_{H²}`. -/
theorem norm_strangStep_iterate_sub_isSchrodingerH2Solution_le {V : E → ℝ} {M : ℝ}
    (hV : HasBoundedDerivs 4 V M) {ψ : ℝ → H^{2}(E, ℂ)} {a b t₀ h : ℝ} (hh : 0 ≤ h)
    (n : ℕ) (hψ : IsSchrodingerH2Solution hV.of_le_zero ψ a b)
    (ht₀ : t₀ ∈ Set.Icc a b) (htn : t₀ + (n : ℝ) * h ∈ Set.Icc a b) :
    ‖(strangStep hV.of_le_zero h)^[n] (sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2) (ψ t₀)) -
        sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2) (ψ (t₀ + (n : ℝ) * h))‖ ≤
      ((n : ℝ) * h) * h ^ 2 * strangErrorCoeff (Module.finrank ℝ E) M *
        (((Finset.range n).sup fun j ↦ ‖ψ (t₀ + (j : ℝ) * h)‖₊ : ℝ≥0) : ℝ) := by
  let T := strangStep hV.of_le_zero h; let ι := sobolevToLp2 (E := E) h02
  have hsum_bd : ∀ k : ℕ, t₀ + (k : ℝ) * h ∈ Set.Icc a b →
      ‖T^[k] (ι (ψ t₀)) - ι (ψ (t₀ + (k : ℝ) * h))‖ ≤
        ∑ j ∈ Finset.range k,
          strangErrorCoeff (Module.finrank ℝ E) M * h ^ 3 * ‖ψ (t₀ + (j : ℝ) * h)‖ := by
    intro k; induction k with
    | zero => intro _; simp
    | succ m ih =>
      intro hm1
      have hstep : t₀ + ((m + 1 : ℕ) : ℝ) * h = t₀ + (m : ℝ) * h + h := by push_cast; ring
      have hm : t₀ + (m : ℝ) * h ∈ Set.Icc a b := ⟨by nlinarith [ht₀.1, hh], by linarith [hm1.2]⟩
      rw [Function.iterate_succ_apply', hstep, Finset.sum_range_succ,
        show T (T^[m] (ι (ψ t₀))) - ι (ψ (t₀ + (m : ℝ) * h + h)) =
          (T (T^[m] (ι (ψ t₀))) - T (ι (ψ (t₀ + (m : ℝ) * h)))) +
          (T (ι (ψ (t₀ + (m : ℝ) * h))) - ι (ψ (t₀ + (m : ℝ) * h + h))) by abel]
      refine (norm_add_le _ _).trans ?_; rw [← map_sub, norm_strangStep_apply]
      exact add_le_add (ih hm)
        (norm_strangStep_sub_isSchrodingerH2Solution_le hV hh hψ hm (hstep ▸ hm1))
  have hC : 0 ≤ strangErrorCoeff (Module.finrank ℝ E) M * h ^ 3 :=
    mul_nonneg (strangErrorCoeff_nonneg _ hV.nonneg) (pow_nonneg hh 3)
  refine (hsum_bd n htn).trans <| (Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left
    (NNReal.coe_le_coe.2 (Finset.le_sup (f := fun i : ℕ ↦ ‖ψ (t₀ + (i : ℝ) * h)‖₊) hj)) hC)
    |>.trans_eq ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

end JahnkeLubich

end SchrodingerSplitting
