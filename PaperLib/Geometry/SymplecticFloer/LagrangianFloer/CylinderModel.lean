module

public import PaperLib.Geometry.Symplectic.ExactSymplectomorphism
public import PaperLib.Geometry.SymplecticFloer.LagrangianFoundations

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.AlgebraicTopology.Singular.Torus.AddCircle
import TauCeti.Geometry.Manifold.Flow.NormedSpace
import TauCeti.Geometry.Manifold.SmoothEmbedding.Graph

/-!
# Cylinder Model ($S^1 \times \mathbb{R}$) for Lagrangian Floer Intersections

This module develops the (under standard Lean axioms) two-dimensional cylinder base case
$(S^1 \times \mathbb{R}, \sigma_{\mathrm{cyl}}, -\theta_1)$ extracted from
`PaperLib.Geometry.SymplecticFloer.LagrangianFloer`:

1. **Cylinder symplectic & Liouville structure**: `cylinderSymplecticForm`,
   `cylinderZeroSection`, `isLiouvilleCompletion_cylinder`,
   `isSmoothEmbedding_cylinderZeroSection`, and `isExactLagrangianMap_cylinderZeroSection`.
2. **Cosine Morse perturbation API on $S^1$**: `circleCos`, `circleCosDeriv`, smoothness,
   derivative bounds, nondegenerate critical-point derivatives, and `zero_ne_half_addCircle`.
3. **Cylinder base case & negative transversality witness**:
   `totalBettiNumber_addCircle_zmod_two`,
   `exists_compactlySupportedHamiltonian_cylinder_morse_bound`, and
   `not_areTransverseMaps_cylinderZeroSection_self`.

## Main declarations

- `TauCeti.cylinderSymplecticForm` (`_def`)
- `TauCeti.cylinderZeroSection` (`_apply`)
- `TauCeti.isLiouvilleCompletion_cylinder`
- `TauCeti.isSmoothEmbedding_cylinderZeroSection`
- `TauCeti.isExactLagrangianMap_cylinderZeroSection`
- `TauCeti.circleCos` (`_coe`), `TauCeti.circleCosDeriv` (`_coe`)
- `TauCeti.contMDiff_circleCos`, `TauCeti.hasMFDerivAt_circleCos`,
  `TauCeti.contMDiff_circleCosDeriv`, `TauCeti.abs_circleCosDeriv_le`,
  `TauCeti.mul_circleCosDeriv_mem_ball`, `TauCeti.exists_ne_zero_hasMFDerivAt_circleCosDeriv`,
  `TauCeti.zero_ne_half_addCircle`
- `TauCeti.totalBettiNumber_addCircle_zmod_two`
- `TauCeti.exists_compactlySupportedHamiltonian_cylinder_morse_bound`
- `TauCeti.not_areTransverseMaps_cylinderZeroSection_self`
-/

public section

noncomputable section

open CategoryTheory Filter Function Limits Metric Module PaperLib.Symplectic Set Topology
open scoped ContDiff InnerProductSpace Manifold Matrix

namespace TauCeti

section CylinderModel

private instance instFactZeroLtOneCylinder : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

local notation "S¹" => AddCircle (1 : ℝ)
local notation "ICyl" => ModelWithCorners.prod 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)

/-- The canonical symplectic two-form $\sigma_{\mathrm{cyl}} = -d\theta_1$ on
$S^1 \times \mathbb{R}$. -/
def cylinderSymplecticForm : SmoothTwoForm ICyl (S¹ × ℝ) :=
  -mextDerivₗ ICyl 1 (cylinderLiouvilleForm (1 : ℝ))

/-- Definitional characterization of `cylinderSymplecticForm`. -/
theorem cylinderSymplecticForm_def :
    cylinderSymplecticForm = -mextDerivₗ ICyl 1 (cylinderLiouvilleForm (1 : ℝ)) := (rfl)

/-- The canonical zero-section embedding $q \mapsto (q, 0)$ of $S^1$ into
$S^1 \times \mathbb{R}$. -/
def cylinderZeroSection (q : S¹) : S¹ × ℝ := (q, 0)

/-- Evaluation of `cylinderZeroSection` at $q \in S^1$. -/
@[simp]
theorem cylinderZeroSection_apply (q : S¹) : cylinderZeroSection q = (q, 0) := (rfl)

/-- The cylinder $S^1 \times \mathbb{R}$ with $\sigma_{\mathrm{cyl}} = d(-\theta_1)$ is a
Liouville completion of the compact band $S^1 \times [-1, 1]$. -/
theorem isLiouvilleCompletion_cylinder :
    IsLiouvilleCompletion cylinderSymplecticForm (-cylinderLiouvilleForm (1 : ℝ))
      {z : S¹ × ℝ | z.2 ^ 2 ≤ 1} := by
  have hsymp : cylinderSymplecticForm.IsSymplectic :=
    isSymplectic_neg_mextDerivₗ_cylinderLiouvilleForm (1 : ℝ)
  have hprim : mextDeriv (-cylinderLiouvilleForm (1 : ℝ)).1 = cylinderSymplecticForm.1 := by
    change mextDeriv (-(cylinderLiouvilleForm (1 : ℝ)).1) =
      (-mextDerivₗ ICyl 1 (cylinderLiouvilleForm (1 : ℝ))).1
    rw [Submodule.coe_neg, mextDerivₗ_apply, mextDeriv_neg]
  let Z : (z : S¹ × ℝ) → TangentSpace ICyl z := fun z ↦ ((0 : ℝ), z.2)
  have hZ_int : RoughForm.interior Z cylinderSymplecticForm.1 =
      (-cylinderLiouvilleForm (1 : ℝ)).1 := by
    funext z; refine ContinuousAlternatingMap.ext fun v ↦ ?_
    have hv : v = ![v 0] := by ext i; fin_cases i; rfl
    rw [hv, RoughForm.interior_apply, ← SmoothBundleForm.eval₂_apply]
    change SmoothBundleForm.eval₂ (-mextDerivₗ ICyl 1 (cylinderLiouvilleForm (1 : ℝ))) z
        (Z z) (v 0) = -(cylinderLiouvilleForm (1 : ℝ)).1 z ![v 0]
    rw [eval₂_neg_mextDerivₗ_cylinderLiouvilleForm, cylinderLiouvilleForm_apply]
    simp only [Matrix.cons_val_zero]; change (0 : ℝ) * (v 0).2 - (v 0).1 * z.2 = -(z.2 * (v 0).1)
    ring
  have hZ_smooth : ContMDiff ICyl (ICyl).tangent ∞ (T% Z) := by
    have h1 : ContMDiff ICyl 𝓘(ℝ).tangent ∞
        (fun z : S¹ × ℝ ↦ (⟨z.1, (0 : TangentSpace 𝓘(ℝ) z.1)⟩ : TangentBundle 𝓘(ℝ) S¹)) :=
      (Bundle.contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ))).comp contMDiff_fst
    have h2 : ContMDiff ICyl 𝓘(ℝ).tangent ∞
        (fun z : S¹ × ℝ ↦ (⟨z.2, (z.2 : TangentSpace 𝓘(ℝ) z.2)⟩ : TangentBundle 𝓘(ℝ) ℝ)) :=
      (contMDiff_vectorSpace_iff_contDiff.mpr contDiff_id).comp contMDiff_snd
    exact (contMDiff_equivTangentBundleProd_symm.comp (h1.prodMk h2)).congr fun _ ↦ rfl
  have hcurve (z : S¹ × ℝ) :
      IsMIntegralCurve (I := ICyl) (fun t : ℝ ↦ (z.1, Real.exp t * z.2)) Z := by
    intro t
    have h1 : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ) (fun _ : ℝ ↦ z.1) t 0 := hasMFDerivAt_const z.1 t
    have h2 : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ) (fun s : ℝ ↦ Real.exp s * z.2) t
        ((1 : ℝ →L[ℝ] ℝ).smulRight (Real.exp t * z.2)) :=
      ((Real.hasDerivAt_exp t).mul_const z.2).hasFDerivAt.hasMFDerivAt
    exact (h1.prodMk h2).congr_mfderiv (ContinuousLinearMap.ext fun r ↦ by
      let r' : ℝ := r
      refine Prod.ext (by change (0 : ℝ) = r' * 0; ring)
        (by change r' * (Real.exp t * z.2) = r' * (Real.exp t * z.2); rfl))
  have hcomp : IsCompleteVectorField Z := by
    rw [isCompleteVectorField_iff_exists_isMIntegralCurve (hZ_smooth.of_le (by simp))]
    exact fun z ↦ ⟨fun t ↦ (z.1, Real.exp t * z.2), by simp, hcurve z⟩
  have hflow (t : ℝ) (z : S¹ × ℝ) : flowOf Z t z = (z.1, Real.exp t * z.2) := by
    simpa using flowOf_eq_of_isMIntegralCurve (hZ_smooth.of_le (by simp)) (hcurve z) t
  have hW_cpt : IsCompact {z : S¹ × ℝ | z.2 ^ 2 ≤ 1} := by
    have heq : {z : S¹ × ℝ | z.2 ^ 2 ≤ 1} = (Set.univ : Set S¹) ×ˢ Set.Icc (-1 : ℝ) 1 := by
      ext z; simp only [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_univ, true_and, Set.mem_Icc]
      exact (sq_le_one_iff_abs_le_one z.2).trans abs_le
    rw [heq]; exact isCompact_univ.prod isCompact_Icc
  refine ⟨⟨hsymp.isNondegenerate, hprim, hW_cpt, by simp [ModelWithCorners.interior_eq_univ],
      Z, hZ_smooth, hZ_int, fun z : S¹ × ℝ ↦ z.2 ^ 2, 1, continuous_snd.pow 2, rfl,
      fun z hz ↦ ?_⟩, Z, hZ_int, hcomp, fun z ↦ ?_⟩
  · refine ⟨(contMDiff_snd.pow 2).contMDiffAt, ?_⟩
    have hsq : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ) (fun r : ℝ ↦ r ^ 2) z.2 ((2 * z.2 : ℝ) • (1 : ℝ →L[ℝ] ℝ)) :=
      ((hasDerivAt_pow 2 z.2).hasFDerivAt.hasMFDerivAt).congr_mfderiv
        (ContinuousLinearMap.ext fun r ↦ by simp [smul_eq_mul]; ring)
    have hfd : HasMFDerivAt ICyl 𝓘(ℝ) (fun z : S¹ × ℝ ↦ z.2 ^ 2) z _ :=
      hsq.comp z (hasMFDerivAt_snd (I := 𝓘(ℝ)) (I' := 𝓘(ℝ)) (x := z))
    rw [mvfderiv_apply_eq_mfderiv_apply, hfd.mfderiv]
    change (2 * z.2) * z.2 > 0; nlinarith
  · refine ⟨-Real.log (|z.2| + 1), ?_⟩
    have hpos : 0 < |z.2| + 1 := by linarith [abs_nonneg z.2]
    rw [hflow, Set.mem_ofPred_eq, Real.exp_neg, Real.exp_log hpos]
    exact (sq_le_one_iff_abs_le_one _).2 (by
      rw [abs_mul, abs_of_pos (inv_pos.2 hpos), inv_mul_le_iff₀ hpos, mul_one]; linarith)

/-- The zero section $q \mapsto (q, 0)$ is a smooth embedding of $S^1$ into
$S^1 \times \mathbb{R}$. -/
theorem isSmoothEmbedding_cylinderZeroSection :
    Manifold.IsSmoothEmbedding 𝓘(ℝ) ICyl ∞ cylinderZeroSection :=
  (contMDiff_const (c := (0 : ℝ))).isSmoothEmbedding_graph

/-- The zero section $q \mapsto (q, 0)$ is an exact Lagrangian map into
$(S^1 \times \mathbb{R}, \sigma_{\mathrm{cyl}}, -\theta_1)$ with primitive $0$. -/
theorem isExactLagrangianMap_cylinderZeroSection :
    (isSymplectic_neg_mextDerivₗ_cylinderLiouvilleForm (1 : ℝ)).isNondegenerate.IsExactLagrangianMap
      𝓘(ℝ) (-cylinderLiouvilleForm (1 : ℝ)) cylinderZeroSection (fun _ ↦ 0) := by
  have hnd := (isSymplectic_neg_mextDerivₗ_cylinderLiouvilleForm (1 : ℝ)).isNondegenerate
  have hinj : ∀ q : S¹, Function.Injective (mfderiv 𝓘(ℝ) ICyl cylinderZeroSection q) := fun q ↦
    isSmoothEmbedding_cylinderZeroSection.isImmersion.mfderiv_injective (by simp) q
  have hpull_pos : mpullback 𝓘(ℝ) ICyl cylinderZeroSection (cylinderLiouvilleForm (1 : ℝ)).1 =
      mextDeriv (RoughForm.ofFunction 𝓘(ℝ) (fun _ : S¹ ↦ (0 : ℝ))) := by
    funext q; refine ContinuousAlternatingMap.ext fun v ↦ ?_
    have hv : v = ![v 0] := by ext i; fin_cases i; rfl
    rw [hv, mpullback_apply, cylinderLiouvilleForm_apply, cylinderZeroSection_apply, zero_mul,
      mextDeriv_ofFunction_apply, mfderiv_const]; rfl
  have hpull_neg : mpullback 𝓘(ℝ) ICyl cylinderZeroSection (-cylinderLiouvilleForm (1 : ℝ)).1 =
      mextDeriv (RoughForm.ofFunction 𝓘(ℝ) (fun _ : S¹ ↦ (0 : ℝ))) := by
    funext q; refine ContinuousAlternatingMap.ext fun v ↦ ?_
    have hv : v = ![v 0] := by ext i; fin_cases i; rfl
    rw [hv, mpullback_apply, Submodule.coe_neg, Pi.neg_apply, ContinuousAlternatingMap.neg_apply,
      cylinderLiouvilleForm_apply, cylinderZeroSection_apply, zero_mul, neg_zero,
      mextDeriv_ofFunction_apply, mfderiv_const]; rfl
  have hpos := (hnd.isExactLagrangianMap_iff_of_finrank (θ := cylinderLiouvilleForm (1 : ℝ)) rfl
    isSmoothEmbedding_cylinderZeroSection.contMDiff hinj (by simp)).2 ⟨contMDiff_const, hpull_pos⟩
  exact ⟨hpos.isLagrangianMap, contMDiff_const, hpull_neg⟩

/-- The smooth cosine Morse function $q \mapsto \cos(2\pi q)$ on $S^1 = \mathbb{R}/\mathbb{Z}$. -/
def circleCos : S¹ → ℝ :=
  Function.Periodic.lift (f := fun t : ℝ ↦ Real.cos (2 * Real.pi * t)) fun t ↦ by
    dsimp only; rw [show 2 * Real.pi * (t + 1) = 2 * Real.pi * t + 2 * Real.pi by ring,
      Real.cos_add_two_pi]

/-- Evaluation of `circleCos` on the quotient projection `ℝ → S¹`. -/
@[simp]
theorem circleCos_coe (t : ℝ) : circleCos (t : S¹) = Real.cos (2 * Real.pi * t) := (rfl)

/-- The derivative $q \mapsto -2\pi \sin(2\pi q)$ of `circleCos` on $S^1$. -/
def circleCosDeriv : S¹ → ℝ :=
  Function.Periodic.lift (f := fun t : ℝ ↦ -(2 * Real.pi * Real.sin (2 * Real.pi * t))) fun t ↦ by
    dsimp only; rw [show 2 * Real.pi * (t + 1) = 2 * Real.pi * t + 2 * Real.pi by ring,
      Real.sin_add_two_pi]

/-- Evaluation of `circleCosDeriv` on the quotient projection `ℝ → S¹`. -/
theorem circleCosDeriv_coe (t : ℝ) :
    circleCosDeriv (t : S¹) = -(2 * Real.pi * Real.sin (2 * Real.pi * t)) := (rfl)

/-- `circleCos` is smooth on $S^1$. -/
theorem contMDiff_circleCos : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ circleCos := by
  rw [← (AddCircle.isLocalDiffeomorph_coe (1 : ℝ) ∞).contMDiff_comp_iff
    QuotientAddGroup.mk_surjective le_rfl]
  exact (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)).contMDiff

private theorem hasMFDerivAt_circleLift {g : S¹ → ℝ} (hg : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ g)
    {t c : ℝ} (hd : HasDerivAt (g ∘ ((↑) : ℝ → S¹)) c t) :
    HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ) g (t : S¹) (c • (1 : ℝ →L[ℝ] ℝ)) := by
  have hcomp : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ) (g ∘ ((↑) : ℝ → S¹)) t (c • (1 : ℝ →L[ℝ] ℝ)) :=
    hd.hasFDerivAt.hasMFDerivAt.congr_mfderiv
      (ContinuousLinearMap.ext fun r ↦ by simp [smul_eq_mul]; ring)
  exact ((hg (t : S¹)).mdifferentiableAt (by simp)).hasMFDerivAt.congr_mfderiv
    (by rw [← AddCircle.mfderiv_comp_coe (p := (1 : ℝ)), hcomp.mfderiv])

/-- Manifold derivative of `circleCos` at every point of $S^1$. -/
theorem hasMFDerivAt_circleCos (q : S¹) :
    HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ) circleCos q (circleCosDeriv q • (1 : ℝ →L[ℝ] ℝ)) := by
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective q
  exact hasMFDerivAt_circleLift contMDiff_circleCos <|
    ((Real.hasDerivAt_cos (2 * Real.pi * t)).comp t
      ((hasDerivAt_id t).const_mul (2 * Real.pi))).congr_deriv (by rw [circleCosDeriv_coe]; ring)

/-- `circleCosDeriv` is smooth on $S^1$. -/
theorem contMDiff_circleCosDeriv : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ circleCosDeriv := by
  rw [← (AddCircle.isLocalDiffeomorph_coe (1 : ℝ) ∞).contMDiff_comp_iff
    QuotientAddGroup.mk_surjective le_rfl]
  exact ((contDiff_const.mul (Real.contDiff_sin.comp
    (contDiff_const.mul contDiff_id))).neg).contMDiff

/-- Uniform bound $|(\text{circleCosDeriv})(q)| \le 2\pi$ on $S^1$. -/
theorem abs_circleCosDeriv_le (q : S¹) : |circleCosDeriv q| ≤ 2 * Real.pi := by
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective q
  rw [circleCosDeriv_coe, abs_neg, abs_mul, abs_of_pos (by linarith [Real.pi_pos])]
  nlinarith [Real.abs_sin_le_one (2 * Real.pi * t), Real.pi_pos]

/-- Along times $u \in (-1/4, 5/4)$, the scaled derivative $u \cdot \text{circleCosDeriv}(q)$ stays
inside `Metric.ball 0 10`. -/
theorem mul_circleCosDeriv_mem_ball (q : S¹) {u : ℝ}
    (hu : u ∈ Set.Ioo (-1 / 4 : ℝ) (5 / 4)) :
    u * circleCosDeriv q ∈ Metric.ball (0 : ℝ) 10 := by
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_mul]
  have hu_abs : |u| < 5 / 4 := abs_lt.2 ⟨by linarith [hu.1], hu.2⟩
  nlinarith [mul_le_mul_of_nonneg_left (abs_circleCosDeriv_le q) (abs_nonneg u),
    Real.pi_pos, Real.pi_lt_four, abs_nonneg u]

/-- Every critical point of `circleCos` is nondegenerate (`circleCosDeriv` has nonzero derivative
there). -/
theorem exists_ne_zero_hasMFDerivAt_circleCosDeriv {q : S¹} (hq : circleCosDeriv q = 0) :
    ∃ lam : ℝ, lam ≠ 0 ∧ HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ) circleCosDeriv q (lam • (1 : ℝ →L[ℝ] ℝ)) := by
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective q
  have hsin0 : Real.sin (2 * Real.pi * t) = 0 := by
    rw [circleCosDeriv_coe] at hq; nlinarith [Real.pi_pos]
  have hcos_ne : Real.cos (2 * Real.pi * t) ≠ 0 := fun hcos0 ↦ by
    have hsq := Real.sin_sq_add_cos_sq (2 * Real.pi * t); rw [hsin0, hcos0] at hsq
    norm_num at hsq
  refine ⟨-(4 * Real.pi ^ 2 * Real.cos (2 * Real.pi * t)), fun h0 ↦
    hcos_ne ((mul_eq_zero.1 (neg_eq_zero.1 h0)).resolve_left (by positivity)),
    hasMFDerivAt_circleLift contMDiff_circleCosDeriv <|
      ((((Real.hasDerivAt_sin (2 * Real.pi * t)).comp t
        ((hasDerivAt_id t).const_mul (2 * Real.pi))).const_mul (2 * Real.pi)).neg).congr_deriv
          (by ring)⟩

/-- The antipodal points $0$ and $1/2$ are distinct in $S^1 = \mathbb{R}/\mathbb{Z}$. -/
theorem zero_ne_half_addCircle : (0 : S¹) ≠ ((1 / 2 : ℝ) : S¹) := fun heq ↦ by
  have h2 : ((1 / 2 : ℝ) : S¹) = 0 := heq.symm
  rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff] at h2
  obtain ⟨m, hm⟩ := h2; rw [zsmul_eq_mul, mul_one] at hm
  have : (2 * m : ℤ) = 1 := by exact_mod_cast (show 2 * (m : ℝ) = 1 by linarith)
  omega

/-- **Total mod-$2$ Betti number of the circle.** $\sum_{i = 0}^{1} b_i(S^1; \mathbb{Z}/2) = 2$. -/
theorem totalBettiNumber_addCircle_zmod_two : totalBettiNumber (ZMod 2) S¹ 1 = 2 := by
  let e : S¹ ≃ₜ (Fin 1 → S¹) :=
    { toFun := fun q _ ↦ q, invFun := fun f ↦ f 0
      left_inv := fun _ ↦ rfl, right_inv := fun f ↦ by ext i; fin_cases i; rfl
      continuous_toFun := continuous_pi fun _ ↦ continuous_id
      continuous_invFun := continuous_apply (0 : Fin 1) }
  rw [e.toHomotopyEquiv.totalBettiNumber_eq (ZMod 2) 1, totalBettiNumber_def,
    Finset.sum_range_succ, Finset.sum_range_one]
  simp only [bettiNumber_def,
    ModuleCat.finrank_singularHomology_pi_addCircle (ModuleCat.of (ZMod 2) (ZMod 2))
      (fun _ : Fin 1 ↦ (1 : ℝ))]
  norm_num

/-- **Base case (under standard Lean axioms) 1 ($S^1 \times \{0\} \subset S^1 \times \mathbb{R}$
  with
exact cosine
Morse perturbation).** The compactly supported Hamiltonian $H(q, p) = -b(p)\cos(2\pi q)$ generates
a compactly supported Hamiltonian diffeomorphism $\varphi$ of $(S^1 \times \mathbb{R},
\sigma_{\mathrm{cyl}})$ mapping $(q, 0) \mapsto (q, -2\pi \sin(2\pi q))$, which intersects
$S^1 \times \{0\}$ transversely in at least $2 = \sum_{i = 0}^{1} b_i(S^1; \mathbb{Z}/2)$ points. -/
theorem exists_compactlySupportedHamiltonian_cylinder_morse_bound :
    ∃ φ : S¹ × ℝ → S¹ × ℝ,
      cylinderSymplecticForm.IsCompactlySupportedHamiltonianDiffeomorphism φ ∧
      AreTransverseMaps 𝓘(ℝ) 𝓘(ℝ) ICyl cylinderZeroSection (φ ∘ cylinderZeroSection) ∧
      (totalBettiNumber (ZMod 2) S¹ 1 : ℕ∞) ≤
        (Set.range cylinderZeroSection ∩ φ '' Set.range cylinderZeroSection).encard := by
  have hnd := (isSymplectic_neg_mextDerivₗ_cylinderLiouvilleForm (1 : ℝ)).isNondegenerate
  let b : ContDiffBump (0 : ℝ) := ⟨10, 11, by norm_num, by norm_num⟩
  let H₀ : S¹ × ℝ → ℝ := fun z ↦ -circleCos z.1
  let H : S¹ × ℝ → ℝ := fun z ↦ b z.2 * H₀ z
  have hH_smooth : ContMDiff (𝓘(ℝ, ℝ).prod ICyl) 𝓘(ℝ) ∞
      (Function.uncurry fun (_ : ℝ) (z : S¹ × ℝ) ↦ H z) :=
    ((b.contDiff.contMDiff.comp contMDiff_snd).mul
      (contMDiff_circleCos.comp contMDiff_fst).neg).comp contMDiff_snd
  let K : Set (S¹ × ℝ) := (Set.univ : Set S¹) ×ˢ Metric.closedBall (0 : ℝ) 11
  have hsupp : ∀ (t : ℝ) (z : S¹ × ℝ), z ∉ K → H z = 0 := fun _ z hz ↦ by
    have hz2 : z.2 ∉ Metric.closedBall (0 : ℝ) 11 := fun hmem ↦ hz ⟨Set.mem_univ _, hmem⟩
    simp [H, b.zero_of_le_dist (by rw [Metric.mem_closedBall, not_le] at hz2; exact hz2.le)]
  let φ := timeDependentFlowOf (fun _ ↦ cylinderSymplecticForm.hamiltonianVectorField H) 0 1
  have hφ_ham : cylinderSymplecticForm.IsCompactlySupportedHamiltonianDiffeomorphism φ :=
    hnd.isCompactlySupportedHamiltonianDiffeomorphism_of_isCompact hH_smooth
      (isCompact_univ.prod (isCompact_closedBall (0 : ℝ) 11)) hsupp
  have hX_smooth : ContMDiff (𝓘(ℝ, ℝ).prod ICyl) (ICyl).tangent 1
      (fun p : ℝ × S¹ × ℝ ↦ (⟨p.2, cylinderSymplecticForm.hamiltonianVectorField H p.2⟩ :
        TangentBundle ICyl (S¹ × ℝ))) :=
    hnd.contMDiff_hamiltonianVectorField_uncurry (n := 1) (by simp) (hH_smooth.of_le (by simp))
  have hXH₀ (z : S¹ × ℝ) :
      cylinderSymplecticForm.hamiltonianVectorField H₀ z = ((0 : ℝ), circleCosDeriv z.1) := by
    have hX : cylinderSymplecticForm.IsHamiltonianVectorField H₀
        (fun w : S¹ × ℝ ↦ (((0 : ℝ), circleCosDeriv w.1) : TangentSpace ICyl w)) :=
      SmoothTwoForm.isHamiltonianVectorField_iff.2 fun w v ↦ by
        let u : TangentSpace ICyl w := ((0 : ℝ), circleCosDeriv w.1)
        have hfd : HasMFDerivAt ICyl 𝓘(ℝ) H₀ w _ := ((hasMFDerivAt_circleCos w.1).neg).comp w
          (hasMFDerivAt_fst (I := 𝓘(ℝ)) (I' := 𝓘(ℝ)) (x := w))
        rw [mvfderiv_apply_eq_mfderiv_apply, hfd.mfderiv]
        refine (eval₂_neg_mextDerivₗ_cylinderLiouvilleForm (1 : ℝ) w u v).trans ?_
        change (0 : ℝ) * v.2 - v.1 * circleCosDeriv w.1 = -(circleCosDeriv w.1 * v.1); ring
    exact congrFun (hnd.isHamiltonianVectorField_iff_eq.1 hX).symm z
  have hXH_eq (z : S¹ × ℝ) (hz : z.2 ∈ Metric.ball (0 : ℝ) 10) :
      cylinderSymplecticForm.hamiltonianVectorField H z = ((0 : ℝ), circleCosDeriv z.1) := by
    have hev : H =ᶠ[𝓝 z] H₀ := Filter.eventually_of_mem
      ((isOpen_univ.prod Metric.isOpen_ball).mem_nhds ⟨Set.mem_univ _, hz⟩) fun w hw ↦ by
        simp [H, b.one_of_mem_closedBall (Metric.ball_subset_closedBall hw.2)]
    exact (hev.hamiltonianVectorField_eq cylinderSymplecticForm).trans (hXH₀ z)
  have hφ_on (q : S¹) : φ (q, 0) = (q, circleCosDeriv q) := by
    let γ : ℝ → S¹ × ℝ := fun s ↦ (q, s * circleCosDeriv q)
    have hγ_ode (u : ℝ) (hu : u ∈ Set.Ioo (-1 / 4 : ℝ) (5 / 4)) :
        HasMFDerivAt 𝓘(ℝ) ICyl γ u
          ((1 : ℝ →L[ℝ] ℝ).smulRight (cylinderSymplecticForm.hamiltonianVectorField H (γ u))) := by
      rw [hXH_eq (γ u) (mul_circleCosDeriv_mem_ball q hu)]
      have h2 := ((hasDerivAt_id u).mul_const (circleCosDeriv q)).hasFDerivAt.hasMFDerivAt
      exact ((hasMFDerivAt_const q u).prodMk h2).congr_mfderiv (ContinuousLinearMap.ext fun r ↦ by
        let r' : ℝ := r
        refine Prod.ext (by change (0 : ℝ) = r' • (0 : ℝ); simp)
          (by change r' * (1 * circleCosDeriv q) = r' • circleCosDeriv q; simp [smul_eq_mul]))
    simpa [φ, γ] using timeDependentFlowOf_eq_of_hasMFDerivAt hX_smooth (s := 0) (t := 1)
      (a := -1 / 4) (b := 5 / 4) hγ_ode ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
  have htrans : AreTransverseMaps 𝓘(ℝ) 𝓘(ℝ) ICyl cylinderZeroSection (φ ∘ cylinderZeroSection) := by
    rw [areTransverseMaps_iff]
    intro q₁ q₂ hq
    have hcomp_eq : φ ∘ cylinderZeroSection = fun q : S¹ ↦ (q, circleCosDeriv q) := funext hφ_on
    have hsin0 : circleCosDeriv q₂ = 0 :=
      (congrArg Prod.snd (hq.trans (congrFun hcomp_eq q₂))).symm
    obtain ⟨lam, hlam, hder_sin⟩ := exists_ne_zero_hasMFDerivAt_circleCosDeriv hsin0
    have hder1 : HasMFDerivAt 𝓘(ℝ) ICyl cylinderZeroSection q₁
        (ContinuousLinearMap.inl ℝ ℝ ℝ :
          TangentSpace 𝓘(ℝ) q₁ →L[ℝ] TangentSpace ICyl (cylinderZeroSection q₁)) :=
      ((hasMFDerivAt_id q₁).prodMk (hasMFDerivAt_const (0 : ℝ) q₁)).congr_mfderiv
        (ContinuousLinearMap.ext fun _ ↦ rfl)
    have hder2 : HasMFDerivAt 𝓘(ℝ) ICyl (φ ∘ cylinderZeroSection) q₂
        (((1 : ℝ →L[ℝ] ℝ).prod (lam • (1 : ℝ →L[ℝ] ℝ))) : TangentSpace 𝓘(ℝ) q₂ →L[ℝ]
          TangentSpace ICyl ((φ ∘ cylinderZeroSection) q₂)) := by
      rw [hcomp_eq]; exact (hasMFDerivAt_id q₂).prodMk hder_sin
    rw [hder1.mfderiv, hder2.mfderiv]
    refine top_unique fun ⟨a, c⟩ _ ↦ ?_
    rw [show (a, c) = (a - c / lam, (0 : ℝ)) + (c / lam, c) from
      Prod.ext (by dsimp; ring) (by dsimp; ring)]
    exact Submodule.add_mem_sup ⟨a - c / lam, rfl⟩
      ⟨c / lam, Prod.ext rfl (by change lam * (c / lam) = c; exact mul_div_cancel₀ c hlam)⟩
  refine ⟨φ, hφ_ham, htrans, ?_⟩
  rw [totalBettiNumber_addCircle_zmod_two]
  let p₀ : S¹ × ℝ := ((0 : S¹), 0); let p₁ : S¹ × ℝ := (((1 / 2 : ℝ) : S¹), 0)
  have hne : p₀ ≠ p₁ := fun heq ↦ zero_ne_half_addCircle (congrArg Prod.fst heq)
  have hp₀ : p₀ ∈ Set.range cylinderZeroSection ∩ φ '' Set.range cylinderZeroSection :=
    ⟨⟨(0 : S¹), rfl⟩, ⟨p₀, ⟨(0 : S¹), rfl⟩, by
      change φ (((0 : ℝ) : S¹), 0) = p₀; rw [hφ_on, circleCosDeriv_coe]; simp [p₀]⟩⟩
  have hp₁ : p₁ ∈ Set.range cylinderZeroSection ∩ φ '' Set.range cylinderZeroSection :=
    ⟨⟨((1 / 2 : ℝ) : S¹), rfl⟩, ⟨p₁, ⟨((1 / 2 : ℝ) : S¹), rfl⟩, by
      rw [hφ_on, circleCosDeriv_coe, show 2 * Real.pi * (1 / 2 : ℝ) = Real.pi by ring,
        Real.sin_pi]; simp [p₁]⟩⟩
  calc (2 : ℕ∞) = ({p₀, p₁} : Set (S¹ × ℝ)).encard := (Set.encard_pair hne).symm
    _ ≤ (Set.range cylinderZeroSection ∩ φ '' Set.range cylinderZeroSection).encard :=
        Set.encard_le_encard fun z hz ↦ by rcases hz with rfl | rfl <;> assumption

/-- Negative witness for `AreTransverseMaps`: the zero section $S^1 \times \{0\} \subset
S^1 \times \mathbb{R}$ is not transverse to itself. -/
theorem not_areTransverseMaps_cylinderZeroSection_self :
    ¬ AreTransverseMaps 𝓘(ℝ) 𝓘(ℝ) ICyl cylinderZeroSection cylinderZeroSection := by
  intro htrans
  have hder : HasMFDerivAt 𝓘(ℝ) ICyl cylinderZeroSection (0 : S¹)
      (ContinuousLinearMap.inl ℝ ℝ ℝ :
        TangentSpace 𝓘(ℝ) (0 : S¹) →L[ℝ] TangentSpace ICyl (cylinderZeroSection (0 : S¹))) :=
    ((hasMFDerivAt_id (0 : S¹)).prodMk (hasMFDerivAt_const (0 : ℝ) (0 : S¹))).congr_mfderiv
      (ContinuousLinearMap.ext fun _ ↦ rfl)
  have htop : LinearMap.range (ContinuousLinearMap.inl ℝ ℝ ℝ).toLinearMap = ⊤ := by
    have h := (areTransverseMaps_iff.1 htrans) (0 : S¹) (0 : S¹) rfl
    rw [hder.mfderiv, sup_idem] at h
    exact h
  have hmem : ((0 : ℝ), (1 : ℝ)) ∈ LinearMap.range (ContinuousLinearMap.inl ℝ ℝ ℝ).toLinearMap := by
    rw [htop]; trivial
  rcases hmem with ⟨a, ha⟩
  exact one_ne_zero (congrArg Prod.snd ha).symm

end CylinderModel

end TauCeti

end
