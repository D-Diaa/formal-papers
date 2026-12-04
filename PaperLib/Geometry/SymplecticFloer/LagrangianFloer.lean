module

public import PaperLib.Geometry.SymplecticFloer.LagrangianFloer.CylinderModel
public import PaperLib.Geometry.SymplecticFloer.LagrangianFloer.ProdCylinderModel
public import PaperLib.Meta.Megatheorem

import TauCeti.Geometry.Manifold.DifferentialForm.Integration.AddCircle
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.BoundarylessStokes
import TauCeti.Geometry.Manifold.Flow.NormedSpace
import TauCeti.Geometry.Manifold.SmoothEmbedding.LeftInverse
import TauCeti.Geometry.Symplectic.Hamiltonian.Standard

/-!
# Floer's Exact Lagrangian Intersection Bound and Gromov's Non-Existence Theorem

This module formalizes the canonical missing-pillar megatheorem for **Floer's exact Lagrangian
intersection bound** on Liouville completions (Floer 1988, *J. Differential Geom.* 28, 513–547;
Oh 1993; Seidel 2008): for a $2n$-dimensional Liouville completion $(M, \sigma, \alpha, W)$, a
closed smooth $n$-manifold $L$ with a smooth exact Lagrangian embedding $\iota : L \to M$, a
compactly supported Hamiltonian diffeomorphism $\varphi : M \to M$ with $\iota \pitchfork
(\varphi \circ \iota)$, and a field $k$ of characteristic $2$,
$\sum_{i = 0}^{n} b_i(L; k) \le \#(\mathrm{range}(\iota) \cap \varphi(\mathrm{range}(\iota)))$.

Building on the foundations under standard Lean axioms in `LagrangianFoundations` and the (under
standard Lean axioms) cylinder and
product-cylinder base-case models in `LagrangianFloer.CylinderModel` and
`LagrangianFloer.ProdCylinderModel`, this module declares the canonical megatheorem, provides
(under standard Lean axioms) hypothesis-sharpness counterexamples on $\mathbb{R}^2$ (non-exact
$S^1 \subset \mathbb{R}^2$ and noncompact $\mathbb{R} \times \{0\} \subset \mathbb{R}^2$), and
deduces `@[megatheorem_corollary]` consequences including **Hamiltonian non-displaceability** and
**Gromov's theorem (1985)** (no closed exact Lagrangian in $\mathbb{R}^{2n}$ for $n \ge 1$).

## Main declarations

- **Canonical megatheorem**: `IsLiouvilleCompletion.floer_exact_lagrangian_intersection_bound`.
- **Sharpness counterexamples (under standard Lean axioms) on $\mathbb{R}^2$**:
  `unitCircleEmb` (`_coe`), `isSmoothEmbedding_unitCircleEmb`, `isLagrangianMap_unitCircleEmb`,
  `not_isExactLagrangianMap_unitCircleEmb`,
  `exists_compactlySupportedHamiltonian_displace_unitCircleEmb`, `realLineEmb` (`_apply`),
  `isSmoothEmbedding_realLineEmb`, `isExactLagrangianMap_realLineEmb`, `planeVerticalShift`
  (`_apply`), `isHamiltonianDiffeomorphism_planeVerticalShift`,
  `disjoint_range_realLineEmb_planeVerticalShift`.
- **Megatheorem corollaries (`@[megatheorem_corollary]`)**:
  `IsLiouvilleCompletion.floer_exact_lagrangian_intersection_bound_zmod_two`,
  `IsLiouvilleCompletion.two_le_encard_inter_exact_lagrangian`,
  `IsLiouvilleCompletion.nonempty_inter_exact_lagrangian`,
  `not_exists_compact_exact_lagrangian_euclidean`.
-/

public section

noncomputable section

open CategoryTheory Filter Function Limits Metric Module Set Topology
open scoped ContDiff InnerProductSpace Manifold Matrix

universe u

namespace TauCeti

/-! ### Canonical megatheorem: Floer exact Lagrangian intersection bound -/

namespace IsLiouvilleCompletion

end IsLiouvilleCompletion

/-! ### Under standard Lean axioms, hypothesis-sharpness counterexamples on $\mathbb{R}^2$ -/

section SharpnessUnitCircle

private instance instFactZeroLtOneCircle : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

local notation "S¹" => AddCircle (1 : ℝ)
local notation "E₁" => EuclideanSpace ℝ (Fin 1)

/-- Parametrization of the unit circle $S^1 \subset \mathbb{R}^1 \times \mathbb{R}^1$ by
$t \mapsto (\cos(2\pi t), \sin(2\pi t))$. -/
def unitCircleEmb : S¹ → E₁ × E₁ :=
  Function.Periodic.lift
    (f := fun t : ℝ ↦ (Real.cos (2 * Real.pi * t) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ),
      Real.sin (2 * Real.pi * t) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)))
    fun t ↦ by
      dsimp only
      rw [show 2 * Real.pi * (t + 1) = 2 * Real.pi * t + 2 * Real.pi by ring,
        Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- Evaluation of `unitCircleEmb` on the quotient class of a real parameter $t \in \mathbb{R}$. -/
theorem unitCircleEmb_coe (t : ℝ) :
    unitCircleEmb (t : S¹) =
      (Real.cos (2 * Real.pi * t) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ),
        Real.sin (2 * Real.pi * t) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) := (rfl)

private theorem contMDiff_unitCircleEmb : ContMDiff 𝓘(ℝ) 𝓘(ℝ, E₁ × E₁) ∞ unitCircleEmb := by
  rw [← (AddCircle.isLocalDiffeomorph_coe (1 : ℝ) ∞).contMDiff_comp_iff
    QuotientAddGroup.mk_surjective le_rfl]
  exact (((Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)).smul contDiff_const).prodMk
    ((Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).smul contDiff_const)).contMDiff

private theorem hasMFDerivAt_unitCircleEmb (t : ℝ) :
    HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ, E₁ × E₁) unitCircleEmb (t : S¹)
      ((1 : ℝ →L[ℝ] ℝ).smulRight
        ((-(2 * Real.pi * Real.sin (2 * Real.pi * t))) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ),
          (2 * Real.pi * Real.cos (2 * Real.pi * t)) •
            EuclideanSpace.single (0 : Fin 1) (1 : ℝ))) := by
  let e : E₁ := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  have hd1 : HasDerivAt (fun s : ℝ ↦ Real.cos (2 * Real.pi * s) • e)
      ((-(2 * Real.pi * Real.sin (2 * Real.pi * t))) • e) t :=
    (((Real.hasDerivAt_cos (2 * Real.pi * t)).comp t
      ((hasDerivAt_id t).const_mul (2 * Real.pi))).congr_deriv (by ring)).smul_const e
  have hd2 : HasDerivAt (fun s : ℝ ↦ Real.sin (2 * Real.pi * s) • e)
      ((2 * Real.pi * Real.cos (2 * Real.pi * t)) • e) t :=
    (((Real.hasDerivAt_sin (2 * Real.pi * t)).comp t
      ((hasDerivAt_id t).const_mul (2 * Real.pi))).congr_deriv (by ring)).smul_const e
  have hcomp : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ, E₁ × E₁) (unitCircleEmb ∘ ((↑) : ℝ → S¹)) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight
        ((-(2 * Real.pi * Real.sin (2 * Real.pi * t))) • e,
          (2 * Real.pi * Real.cos (2 * Real.pi * t)) • e)) :=
    (hd1.hasFDerivAt.prodMk hd2.hasFDerivAt).hasMFDerivAt.congr_mfderiv
      (ContinuousLinearMap.ext fun _ ↦ rfl)
  exact ((contMDiff_unitCircleEmb (t : S¹)).mdifferentiableAt (by simp)).hasMFDerivAt.congr_mfderiv
    (by rw [← AddCircle.mfderiv_comp_coe (p := (1 : ℝ)), hcomp.mfderiv])

/-- The unit circle parametrization `unitCircleEmb` is a smooth embedding of $S^1$ into
$\mathbb{R}^1 \times \mathbb{R}^1$. -/
theorem isSmoothEmbedding_unitCircleEmb :
    Manifold.IsSmoothEmbedding 𝓘(ℝ) 𝓘(ℝ, E₁ × E₁) ∞ unitCircleEmb := by
  have hinj_mf : ∀ q : S¹, Function.Injective (mfderiv 𝓘(ℝ) 𝓘(ℝ, E₁ × E₁) unitCircleEmb q) := by
    intro q; obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective q
    rw [(hasMFDerivAt_unitCircleEmb t).mfderiv]; intro v₁ v₂ hv
    let a₁ : ℝ := v₁; let a₂ : ℝ := v₂
    let e : E₁ := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
    have hv1 : a₁ * (-(2 * Real.pi * Real.sin (2 * Real.pi * t))) =
        a₂ * (-(2 * Real.pi * Real.sin (2 * Real.pi * t))) := by
      have h1 : (a₁ • ((-(2 * Real.pi * Real.sin (2 * Real.pi * t))) • e)) 0 =
          (a₂ • ((-(2 * Real.pi * Real.sin (2 * Real.pi * t))) • e)) 0 :=
        congrArg (fun p : E₁ × E₁ ↦ p.1 0) hv
      simpa [e, smul_eq_mul] using h1
    have hv2 : a₁ * (2 * Real.pi * Real.cos (2 * Real.pi * t)) =
        a₂ * (2 * Real.pi * Real.cos (2 * Real.pi * t)) := by
      have h2 : (a₁ • ((2 * Real.pi * Real.cos (2 * Real.pi * t)) • e)) 0 =
          (a₂ • ((2 * Real.pi * Real.cos (2 * Real.pi * t)) • e)) 0 :=
        congrArg (fun p : E₁ × E₁ ↦ p.2 0) hv
      simpa [e, smul_eq_mul] using h2
    have hsq : (a₁ - a₂) * ((2 * Real.pi) ^ 2 *
        (Real.sin (2 * Real.pi * t) ^ 2 + Real.cos (2 * Real.pi * t) ^ 2)) = 0 := by
      linear_combination -(2 * Real.pi * Real.sin (2 * Real.pi * t)) * hv1 +
        (2 * Real.pi * Real.cos (2 * Real.pi * t)) * hv2
    rw [Real.sin_sq_add_cos_sq, mul_one] at hsq
    exact sub_eq_zero.1 ((mul_eq_zero.1 hsq).resolve_right (by positivity))
  have hinj : Function.Injective unitCircleEmb := by
    intro q₁ q₂ hq
    obtain ⟨t₁, rfl⟩ := QuotientAddGroup.mk_surjective q₁
    obtain ⟨t₂, rfl⟩ := QuotientAddGroup.mk_surjective q₂
    have hcos : Real.cos (2 * Real.pi * t₁) = Real.cos (2 * Real.pi * t₂) := by
      simpa [unitCircleEmb_coe] using congrArg (fun p : E₁ × E₁ ↦ p.1 0) hq
    have hsin : Real.sin (2 * Real.pi * t₁) = Real.sin (2 * Real.pi * t₂) := by
      simpa [unitCircleEmb_coe] using congrArg (fun p : E₁ × E₁ ↦ p.2 0) hq
    have hexp : Complex.exp ((2 * Real.pi * t₁ : ℝ) * Complex.I) =
        Complex.exp ((2 * Real.pi * t₂ : ℝ) * Complex.I) := by
      rw [Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_cos,
        ← Complex.ofReal_sin, ← Complex.ofReal_sin, hcos, hsin]
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 hexp
    have hEq : 2 * Real.pi * t₁ = 2 * Real.pi * t₂ + (k : ℝ) * (2 * Real.pi) := by
      simpa [Complex.mul_im, Complex.add_im] using congrArg Complex.im hk
    have hdiff : t₁ - t₂ = (k : ℝ) :=
      mul_left_cancel₀ (by linarith [Real.pi_pos] : 2 * Real.pi ≠ 0) (by linarith)
    rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
    exact ⟨-k, by simp [zsmul_eq_mul]; linarith⟩
  refine ⟨contMDiff_unitCircleEmb.isImmersion_of_injective_mfderiv (by simp) hinj_mf,
    (contMDiff_unitCircleEmb.continuous.isClosedEmbedding hinj).isEmbedding⟩

/-- The unit circle $S^1 \subset \mathbb{R}^1 \times \mathbb{R}^1$ is a Lagrangian submanifold for
the standard symplectic form $\omega_{\mathrm{std}}$. -/
theorem isLagrangianMap_unitCircleEmb :
    (SymplecticForm.isSymplectic_constSmooth
      (stdSymplecticForm (V := E₁))).isNondegenerate.IsLagrangianMap 𝓘(ℝ) unitCircleEmb := by
  have hnd := (SymplecticForm.isSymplectic_constSmooth
    (stdSymplecticForm (V := E₁))).isNondegenerate
  have hinj : ∀ q : S¹, Function.Injective (mfderiv 𝓘(ℝ) 𝓘(ℝ, E₁ × E₁) unitCircleEmb q) := fun q ↦
    isSmoothEmbedding_unitCircleEmb.isImmersion.mfderiv_injective (by simp) q
  have hdim : 2 * Module.finrank ℝ ℝ = Module.finrank ℝ (E₁ × E₁) := by
    rw [Module.finrank_prod, finrank_euclideanSpace_fin]; norm_num
  have hiso : hnd.IsIsotropicMap 𝓘(ℝ) unitCircleEmb := by
    rw [hnd.isIsotropicMap_iff_mpullback_eq_zero isSmoothEmbedding_unitCircleEmb.contMDiff]
    apply Subtype.ext; funext q; refine ContinuousAlternatingMap.ext fun v ↦ ?_
    rw [SmoothForm.coe_mpullback, mpullback_apply, Submodule.coe_zero, Pi.zero_apply]
    have hcomp : (fun i : Fin 2 ↦ mfderiv 𝓘(ℝ) 𝓘(ℝ, E₁ × E₁) unitCircleEmb q (v i)) =
        ![mfderiv 𝓘(ℝ) 𝓘(ℝ, E₁ × E₁) unitCircleEmb q (v 0),
          mfderiv 𝓘(ℝ) 𝓘(ℝ, E₁ × E₁) unitCircleEmb q (v 1)] := by ext i; fin_cases i <;> rfl
    rw [hcomp, ← SmoothBundleForm.eval₂_apply, SymplecticForm.fromTangentSpace_constSmooth_apply]
    let df : ℝ →L[ℝ] E₁ × E₁ := mfderiv 𝓘(ℝ) 𝓘(ℝ, E₁ × E₁) unitCircleEmb q
    let a₀ : ℝ := v 0; let a₁ : ℝ := v 1
    have h0 : df a₀ = a₀ • df 1 := by simpa only [smul_eq_mul, mul_one] using map_smul df a₀ 1
    have h1 : df a₁ = a₁ • df 1 := by simpa only [smul_eq_mul, mul_one] using map_smul df a₁ 1
    change stdSymplecticForm (df a₀) (df a₁) = 0
    rw [h0, h1]; dsimp only
    rw [map_smul, map_smul, LinearMap.smul_apply,
      (stdSymplecticForm (V := E₁)).isAlt.self_eq_zero, smul_zero, smul_zero]
  exact hiso.isLagrangianMap_of_finrank hinj hdim

/-- **Sharpness (under standard Lean axioms) counterexample 1a (the unit circle is not exact).** The
unit circle
$S^1 \subset (\mathbb{R}^1 \times \mathbb{R}^1, \omega_{\mathrm{std}}, \theta_{\mathrm{std}})$
admits no smooth primitive $h : S^1 \to \mathbb{R}$ satisfying $\iota^*\theta_{\mathrm{std}} = dh$,
since $\int_{S^1} \iota^*\theta_{\mathrm{std}} = \pi \neq 0$. -/
theorem not_isExactLagrangianMap_unitCircleEmb (h : S¹ → ℝ) :
    ¬ (SymplecticForm.isSymplectic_constSmooth
        (stdSymplecticForm (V := E₁))).isNondegenerate.IsExactLagrangianMap
        𝓘(ℝ) (stdSymplecticForm (V := E₁)).radialPrimitive unitCircleEmb h := by
  intro hL
  have hpull : mpullback 𝓘(ℝ) 𝓘(ℝ, E₁ × E₁) unitCircleEmb
      (stdSymplecticForm (V := E₁)).radialPrimitive.1 =
      (Real.pi • AddCircle.timeForm (1 : ℝ)).1 := by
    funext q; refine ContinuousAlternatingMap.ext fun v ↦ ?_
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective q
    let a : ℝ := v 0; let e : E₁ := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
    have hv : v = ![v 0] := by ext i; fin_cases i; rfl
    rw [hv, mpullback_apply, Submodule.coe_smul, Pi.smul_apply,
      ContinuousAlternatingMap.smul_apply, AddCircle.timeForm_apply, Matrix.cons_val_zero]
    have hcomp : (fun i : Fin 1 ↦ mfderiv 𝓘(ℝ) 𝓘(ℝ, E₁ × E₁) unitCircleEmb (t : S¹) (![v 0] i)) =
        ![mfderiv 𝓘(ℝ) 𝓘(ℝ, E₁ × E₁) unitCircleEmb (t : S¹) (v 0)] := by ext i; fin_cases i; rfl
    rw [hcomp, SymplecticForm.radialPrimitive_apply, (hasMFDerivAt_unitCircleEmb t).mfderiv,
      unitCircleEmb_coe]
    change 2⁻¹ * stdSymplecticForm (Real.cos (2 * Real.pi * t) • e, Real.sin (2 * Real.pi * t) • e)
      (a • ((-(2 * Real.pi * Real.sin (2 * Real.pi * t))) • e,
        (2 * Real.pi * Real.cos (2 * Real.pi * t)) • e)) = Real.pi * a
    have hee : ⟪e, e⟫_ℝ = 1 := by simp [e]
    simp only [stdSymplecticForm_apply, Prod.smul_fst, Prod.smul_snd, inner_smul_left,
      inner_smul_right, conj_trivial, hee, mul_one]
    linear_combination Real.pi * a * Real.cos_sq_add_sin_sq (2 * Real.pi * t)
  have hint := congrArg (integralTopForm (AddCircle.orientation (1 : ℝ)))
    (hpull.symm.trans hL.mpullback_eq)
  have hrhs : integralTopForm (AddCircle.orientation (1 : ℝ))
      (mextDeriv (RoughForm.ofFunction 𝓘(ℝ) h)) = 0 := by
    let hm : SmoothForm 𝓘(ℝ) S¹ ℝ 0 :=
      SmoothForm.ofFunction (F := ℝ) (⟨h, hL.contMDiff_primitive⟩ : C^∞⟮𝓘(ℝ), S¹; ℝ⟯)
    have heq : hm.1 = RoughForm.ofFunction 𝓘(ℝ) h := SmoothForm.coe_ofFunction _
    rw [← heq]
    exact integralTopForm_mextDeriv_eq_zero (AddCircle.orientation (1 : ℝ))
      (hm.isSmoothForm.of_le (by simp))
      (isCompact_univ.of_isClosed_subset (isClosed_tsupport _) (Set.subset_univ _))
  rw [hrhs, Submodule.coe_smul, integralTopForm_smul, AddCircle.integralTopForm_timeForm (1 : ℝ),
    mul_one] at hint
  exact Real.pi_ne_zero hint

/-- **Sharpness (under standard Lean axioms) counterexample 1b (dropping exactness allows
  Hamiltonian
displacement).**
The non-exact compact Lagrangian $S^1 \subset (\mathbb{R}^1 \times \mathbb{R}^1,
\omega_{\mathrm{std}})$ is displaced from itself by a compactly supported Hamiltonian
diffeomorphism. -/
theorem exists_compactlySupportedHamiltonian_displace_unitCircleEmb :
    ∃ φ : E₁ × E₁ → E₁ × E₁,
      (stdSymplecticForm (V := E₁)).constSmooth.IsCompactlySupportedHamiltonianDiffeomorphism φ ∧
      Disjoint (Set.range unitCircleEmb) (φ '' Set.range unitCircleEmb) :=
  exists_compactlySupportedHamiltonian_displace_compact (n := 1) le_rfl
    (isCompact_range isSmoothEmbedding_unitCircleEmb.contMDiff.continuous)

end SharpnessUnitCircle

section SharpnessRealLine

/-- The horizontal axis embedding $q \mapsto (q, 0)$ of $\mathbb{R}$ into
$\mathbb{R} \times \mathbb{R}$. -/
def realLineEmb (q : ℝ) : ℝ × ℝ := (q, 0)

/-- Evaluation of `realLineEmb` at $q \in \mathbb{R}$. -/
@[simp]
theorem realLineEmb_apply (q : ℝ) : realLineEmb q = (q, 0) := (rfl)

/-- The horizontal axis $q \mapsto (q, 0)$ is a smooth embedding of $\mathbb{R}$ into
$\mathbb{R} \times \mathbb{R}$. -/
theorem isSmoothEmbedding_realLineEmb :
    Manifold.IsSmoothEmbedding 𝓘(ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ realLineEmb :=
  (ContinuousLinearMap.inl ℝ ℝ ℝ).contMDiff.isSmoothEmbedding_of_leftInverse (by simp)
    (ContinuousLinearMap.fst ℝ ℝ ℝ).contMDiff fun _ ↦ rfl

/-- The horizontal axis $\mathbb{R} \times \{0\} \subset (\mathbb{R} \times \mathbb{R},
\omega_{\mathrm{std}}, \theta_{\mathrm{std}})$ is an exact Lagrangian embedding with primitive
$0$. -/
theorem isExactLagrangianMap_realLineEmb :
    (SymplecticForm.isSymplectic_constSmooth
      (stdSymplecticForm (V := ℝ))).isNondegenerate.IsExactLagrangianMap
      𝓘(ℝ) (stdSymplecticForm (V := ℝ)).radialPrimitive realLineEmb (fun _ ↦ 0) := by
  have hnd := (SymplecticForm.isSymplectic_constSmooth
    (stdSymplecticForm (V := ℝ))).isNondegenerate
  have hinj : ∀ q : ℝ, Function.Injective (mfderiv 𝓘(ℝ) 𝓘(ℝ, ℝ × ℝ) realLineEmb q) := fun q ↦
    isSmoothEmbedding_realLineEmb.isImmersion.mfderiv_injective (by simp) q
  have hmf (q : ℝ) (v : TangentSpace 𝓘(ℝ) q) :
      mfderiv 𝓘(ℝ) 𝓘(ℝ, ℝ × ℝ) realLineEmb q v = (v, 0) := by
    have hfd : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ, ℝ × ℝ) realLineEmb q (ContinuousLinearMap.inl ℝ ℝ ℝ) :=
      (ContinuousLinearMap.inl ℝ ℝ ℝ).hasFDerivAt.hasMFDerivAt
    rw [hfd.mfderiv]; rfl
  have hpull0 : mpullback 𝓘(ℝ) 𝓘(ℝ, ℝ × ℝ) realLineEmb
      (stdSymplecticForm (V := ℝ)).radialPrimitive.1 =
      mextDeriv (RoughForm.ofFunction 𝓘(ℝ) (fun _ : ℝ ↦ (0 : ℝ))) := by
    funext q; refine ContinuousAlternatingMap.ext fun v ↦ ?_
    have hv : v = ![v 0] := by ext i; fin_cases i; rfl
    have hcomp : (fun i : Fin 1 ↦ mfderiv 𝓘(ℝ) 𝓘(ℝ, ℝ × ℝ) realLineEmb q (![v 0] i)) =
        ![mfderiv 𝓘(ℝ) 𝓘(ℝ, ℝ × ℝ) realLineEmb q (v 0)] := by ext i; fin_cases i; rfl
    rw [hv, mpullback_apply, hcomp, SymplecticForm.radialPrimitive_apply, hmf, realLineEmb_apply,
      mextDeriv_ofFunction_apply, mfderiv_const]
    let a : ℝ := v 0
    change 2⁻¹ * stdSymplecticForm (q, (0 : ℝ)) (a, (0 : ℝ)) = 0; simp [stdSymplecticForm_apply]
  have hiso : hnd.IsIsotropicMap 𝓘(ℝ) realLineEmb := by
    rw [hnd.isIsotropicMap_iff_mpullback_eq_zero isSmoothEmbedding_realLineEmb.contMDiff]
    apply Subtype.ext; funext q; refine ContinuousAlternatingMap.ext fun v ↦ ?_
    rw [SmoothForm.coe_mpullback, mpullback_apply, Submodule.coe_zero, Pi.zero_apply]
    have hcomp : (fun i : Fin 2 ↦ mfderiv 𝓘(ℝ) 𝓘(ℝ, ℝ × ℝ) realLineEmb q (v i)) =
        ![mfderiv 𝓘(ℝ) 𝓘(ℝ, ℝ × ℝ) realLineEmb q (v 0),
          mfderiv 𝓘(ℝ) 𝓘(ℝ, ℝ × ℝ) realLineEmb q (v 1)] := by ext i; fin_cases i <;> rfl
    rw [hcomp, ← SmoothBundleForm.eval₂_apply, SymplecticForm.fromTangentSpace_constSmooth_apply,
      hmf, hmf]
    let a₀ : ℝ := v 0; let a₁ : ℝ := v 1
    change stdSymplecticForm (a₀, (0 : ℝ)) (a₁, (0 : ℝ)) = 0; simp [stdSymplecticForm_apply]
  exact ⟨hiso.isLagrangianMap_of_finrank hinj (by simp), contMDiff_const, hpull0⟩

/-- Vertical shift $(q, p) \mapsto (q, p + 1)$ on $(\mathbb{R} \times \mathbb{R}, \omega_0)$. -/
def planeVerticalShift (x : ℝ × ℝ) : ℝ × ℝ := (x.1, x.2 + 1)

/-- Evaluation of `planeVerticalShift` at $x \in \mathbb{R} \times \mathbb{R}$. -/
@[simp]
theorem planeVerticalShift_apply (x : ℝ × ℝ) : planeVerticalShift x = (x.1, x.2 + 1) := (rfl)

/-- The vertical shift `planeVerticalShift` is a Hamiltonian diffeomorphism of
$(\mathbb{R} \times \mathbb{R}, \omega_0)$, generated by $H(q, p) = -q$. -/
theorem isHamiltonianDiffeomorphism_planeVerticalShift :
    (stdSymplecticForm (V := ℝ)).constSmooth.IsHamiltonianDiffeomorphism planeVerticalShift := by
  set σ := (stdSymplecticForm (V := ℝ)).constSmooth
  let L : (ℝ × ℝ) →L[ℝ] ℝ := -(ContinuousLinearMap.fst ℝ ℝ ℝ)
  let H : ℝ × ℝ → ℝ := fun x ↦ L x
  have hH : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ × ℝ)) 𝓘(ℝ) ∞
      (Function.uncurry fun (_ : ℝ) (x : ℝ × ℝ) ↦ H x) := L.contMDiff.comp contMDiff_snd
  have hnd := (SymplecticForm.isSymplectic_constSmooth (stdSymplecticForm (V := ℝ))).isNondegenerate
  have hXH (x : ℝ × ℝ) : σ.hamiltonianVectorField H x = ((0 : ℝ), (1 : ℝ)) := by
    rw [SymplecticForm.hamiltonianVectorField_constSmooth]
    have hfd : HasFDerivAt H ((innerSL ℝ (-1 : ℝ)).coprod (innerSL ℝ (0 : ℝ))) x :=
      L.hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun v ↦ by simp [L])
    have h := stdSymplecticForm_hamiltonianVectorField hfd; rw [neg_neg] at h; exact h
  have hX : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ × ℝ)) 𝓘(ℝ, ℝ × ℝ).tangent 1
      (fun p : ℝ × ℝ × ℝ ↦ (⟨p.2, σ.hamiltonianVectorField H p.2⟩ :
        TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ))) :=
    hnd.contMDiff_hamiltonianVectorField_uncurry (n := 1) (by simp) (hH.of_le (by simp))
  have hcurve (x : ℝ × ℝ) (u : ℝ) :
      HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun s : ℝ ↦ (x.1, x.2 + s)) u
        ((1 : ℝ →L[ℝ] ℝ).smulRight (σ.hamiltonianVectorField H (x.1, x.2 + u))) := by
    rw [hXH]
    exact ((hasDerivAt_const u x.1).hasFDerivAt.prodMk
      ((hasDerivAt_id u).const_add x.2).hasFDerivAt).hasMFDerivAt.congr_mfderiv
        (ContinuousLinearMap.ext fun _ ↦ rfl)
  refine SmoothTwoForm.isHamiltonianDiffeomorphism_iff.2 ⟨fun _ ↦ H, hH, ?_, ?_⟩
  · rw [isCompleteVectorField_iff_exists_isMIntegralCurve
      (contMDiff_timeDependentSuspensionField hX)]
    rintro ⟨s, x⟩
    refine ⟨fun τ ↦ (s + τ, (x.1, x.2 + τ)), by simp, fun τ ↦
      ((hasMFDerivAt_iff_hasFDerivAt.2 ((hasFDerivAt_id τ).const_add s)).prodMk
        (hcurve x τ)).congr_mfderiv (ContinuousLinearMap.ext fun r ↦ by
      let r' : ℝ := r
      refine Prod.ext (by
        change r' = r' • (timeDependentSuspensionField
          (fun _ ↦ σ.hamiltonianVectorField H) (s + τ, x.1, x.2 + τ)).1
        rw [timeDependentSuspensionField_fst]; exact (mul_one r').symm) (by
        change r' • σ.hamiltonianVectorField H (x.1, x.2 + τ) = r' • (timeDependentSuspensionField
          (fun _ ↦ σ.hamiltonianVectorField H) (s + τ, x.1, x.2 + τ)).2
        rw [timeDependentSuspensionField_snd]; rfl))⟩
  · exact funext fun x ↦ by
      simpa [planeVerticalShift_apply] using timeDependentFlowOf_eq_of_hasMFDerivAt hX (s := 0)
        (t := 1) (a := -1) (b := 2) (fun u _ ↦ hcurve x u) ⟨by norm_num, by norm_num⟩
        ⟨by norm_num, by norm_num⟩

/-- **Sharpness (under standard Lean axioms) counterexample 2 (dropping compactness of $L$).** The
noncompact exact
Lagrangian $\mathbb{R} \times \{0\} \subset (\mathbb{R} \times \mathbb{R}, \omega_{\mathrm{std}},
\theta_{\mathrm{std}})$ is displaced by the Hamiltonian diffeomorphism `planeVerticalShift`. -/
theorem disjoint_range_realLineEmb_planeVerticalShift :
    Disjoint (Set.range realLineEmb) (planeVerticalShift '' Set.range realLineEmb) :=
  Set.disjoint_left.2 fun _ ⟨_, h1⟩ ⟨_, ⟨_, h2⟩, h3⟩ ↦ by
    have h := congrArg Prod.snd (h1.trans h3.symm)
    rw [← h2] at h; simp [realLineEmb_apply, planeVerticalShift_apply] at h

end SharpnessRealLine

/-! ### Megatheorem corollaries -/

namespace IsLiouvilleCompletion

section Corollaries

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {σ : SmoothTwoForm I M} {α : SmoothForm I M ℝ 1} {W : Set M}
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {L : Type} [TopologicalSpace L] [ChartedSpace H' L] [T2Space L] [CompactSpace L]
  [IsManifold J ∞ L]

end Corollaries

end IsLiouvilleCompletion

end TauCeti

end
