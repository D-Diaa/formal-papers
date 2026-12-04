module

public import PaperLib.Geometry.HamiltonianCircle.IsotropyWeights
public import PaperLib.Geometry.HamiltonianCircle.MomentMap
public import TauCeti.AlgebraicTopology.Singular.BettiNumber
public import TauCeti.Geometry.Manifold.Morse.Hessian
public import TauCeti.Geometry.Manifold.Morse.Perfect

import Mathlib.Analysis.Calculus.FDeriv.ContinuousAlternatingMap
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import TauCeti.Analysis.Calculus.ParametricFDeriv
import TauCeti.Geometry.Manifold.DifferentialForm.VectorField
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.Geometry.Manifold.VectorField.Regularity
import TauCeti.Geometry.Symplectic.WeightDecomposition

/-!
# Critical Hessian, Morse Perfection, and Isolated Localization for Hamiltonian Circle Actions

For a smooth ($C^\infty$) boundaryless manifold `M` equipped with a smooth `Circle`-action, a
symplectic (or fiberwise nondegenerate) two-form `σ : SmoothTwoForm I M`, and a Hamiltonian circle
moment map `μ : M → ℝ`, this module establishes the local Hessian/Morse-index formulas at fixed
points and the global standard Lean axioms consequences when all fixed points are isolated:

1. **Critical Hessian and Morse index at fixed points**:
   at every $p \in M^{S^1}$,
   $$\mathrm{Hess}_p(\mu)(v, w)
     = -\sigma_p\bigl(L_p(\xi_{\mathbb{Z}}) v, w\bigr)
     = 2\pi \, \mathrm{circleIsotropyBilinForm}_p(v, w),$$
   whose quadratic form in any equivariant Darboux basis `(b, w)` is
   $2\pi \sum_{j=0}^{n-1} w_j (v_{q_j}^2 + v_{p_j}^2)$. Consequently, the Morse index of `μ` at `p`
   is $2 \cdot \#\{j \mid w_j < 0\}$ (always even), and that of `-μ` is
   $2 \cdot \#\{j \mid 0 < w_j\}$.
2. **Morse perfection and Betti numbers for isolated fixed points**:
   when `M` is Hausdorff and $M^{S^1}$ carries the discrete topology (equivalently, all isotropy
   weights are nonzero), both `μ` and `-μ` are Morse functions; when `M` is also compact, the
   lacunary principle makes both `μ` and `-μ` perfect Morse functions over every division ring `k`
   of coefficients, yielding $b_{2i}(M; k) = \#\{p \in M^{S^1} \mid \mathrm{ind}_\mu(p) = 2i\}$,
   $b_{2i+1}(M; k) = 0$, and $b_{2(n-i)}(M; k) = b_{2i}(M; k)$ for $i \le n$.
3. **Isolated Atiyah–Bott–Berline–Vergne localization (under standard Lean axioms)**:
   on compact Hausdorff boundaryless $2n$-dimensional symplectic manifolds with discrete $M^{S^1}$,
   every Cartan cocycle truncates to an equivariantly closed even differential form, so
   `TauCeti.berlineVergne_equivariant_localization` yields both the scalar top-degree formula
   (`TauCeti.cartanFiberIntegral_isolated`) and the full rational-function localization identity
   (`TauCeti.cartanFiberIntegralAlg_isolated`) in `RatFunc ℝ` for all elements of
   `CartanEvenEquivAlgebra I M`.

## Main declarations

- `TauCeti.criticalHessian_circleMomentMap_eq_neg_eval₂`,
  `TauCeti.criticalHessian_circleMomentMap_apply`,
  `TauCeti.criticalHessian_circleMomentMap_eq_two_pi_bilinForm`,
  `TauCeti.IsEquivariantDarbouxWeights.criticalHessian_self`: critical Hessian formulas at
  `Circle`-fixed points.
- `TauCeti.IsEquivariantDarbouxWeights.manifoldMorseIndex_eq`,
  `TauCeti.IsEquivariantDarbouxWeights.manifoldMorseIndex_neg_eq`,
  `TauCeti.manifoldMorseIndex_circleMomentMap_eq`,
  `TauCeti.manifoldMorseIndex_neg_circleMomentMap_eq`,
  `TauCeti.even_manifoldMorseIndex_circleMomentMap`: Morse index formulas and parity at fixed
  points.
- `TauCeti.IsEquivariantDarbouxWeights.isManifoldNondegenerateCriticalPoint`,
  `TauCeti.isManifoldNondegenerateCriticalPoint_circleMomentMap`,
  `TauCeti.isMorse_circleMomentMap`, `TauCeti.isMorse_neg_circleMomentMap`,
  `TauCeti.isPerfectMorse_circleMomentMap`, `TauCeti.isPerfectMorse_neg_circleMomentMap`: Morse
  nondegeneracy and perfection over arbitrary division rings.
- `TauCeti.bettiNumber_even_eq_card_fixedPoints`,
  `TauCeti.bettiNumber_even_eq_card_fixedPoints_fintype`,
  `TauCeti.bettiNumber_odd_eq_zero`, `TauCeti.bettiNumber_even_symm`: singular Betti number
  formulas and Poincaré-type symmetry in even degrees.
- `TauCeti.isEquivariantlyClosedEvenForm_of_cartanCocycle`,
  `TauCeti.cartanFiberIntegral_isolated`, `TauCeti.cartanFiberIntegral_isolated_fintype`,
  `TauCeti.prod_circleIsotropyWeights_ratFunc_ne_zero`,
  `TauCeti.cartanFiberIntegralAlg_isolated`,
  `TauCeti.cartanFiberIntegralAlg_isolated_fintype`: standard Lean axioms isolated ABBV localization
  in `ℝ`
  and `RatFunc ℝ`.
-/

@[expose] public noncomputable section

open Bundle Filter Function Manifold Module Polynomial QuadraticMap Set
open PaperLib.Geometry.Symplectic.HamiltonianCircle
open scoped ContDiff DirectSum Manifold Polynomial Topology

universe u

namespace TauCeti

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

/-! ### 1. Critical Hessian and Morse Index at Fixed Points -/

section CriticalHessianAndMorseIndex

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [MulAction Circle M] [ContMDiffSMul (𝓡 1) I ∞ Circle M]
  {σ : SmoothTwoForm I M} {μ : M → ℝ}

/-- At a `Circle`-fixed point `p`, the chart Fréchet derivative of `circleIntegralVectorField I M`
equals `isotropyInfinitesimalEndo (𝓡 1) I circleIntegralGenerator p.1`. -/
private lemma fderiv_mpullbackWithin_circleIntegralVectorField_eq
    (p : MulAction.fixedPoints Circle M) :
    fderiv ℝ
      (VectorField.mpullbackWithin 𝓘(ℝ, E) I (extChartAt I p.1).symm
        (circleIntegralVectorField I M) (range I))
      (extChartAt I p.1 p.1) =
    isotropyInfinitesimalEndo (𝓡 1) I circleIntegralGenerator p.1 := by
  have : ContMDiffSMul (𝓡 1) I 2 Circle M := ContMDiffSMul.of_le (M := M) ENat.LEInfty.out
  let z₀ : E := extChartAt I p.1 p.1
  let ψ : ℝ → M → M :=
    fun u x ↦ mulInvariantExp (I := 𝓡 1) (G := Circle) (u • circleIntegralGenerator) • x
  let G : ℝ × E → E := fun q ↦ extChartAt I p.1 (ψ q.1 ((extChartAt I p.1).symm q.2))
  let V₀ : E → E := VectorField.mpullbackWithin 𝓘(ℝ, E) I (extChartAt I p.1).symm
    (circleIntegralVectorField I M) (range I)
  have htgt : (extChartAt I p.1).target ∈ 𝓝 z₀ :=
    extChartAt_target_mem_nhds (I := I) p.1
  have hrange : range I ∈ 𝓝 z₀ := by rw [I.range_eq_univ]; exact univ_mem
  have hψ_smooth : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (uncurry ψ) := by
    have hexp : ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓡 1) ∞
        (fun q : ℝ × M ↦ Circle.exp (2 * Real.pi * q.1)) :=
      contMDiff_circleExp.comp (contMDiff_const.mul contMDiff_fst)
    refine ContMDiff.congr (hexp.smul contMDiff_snd) fun q ↦ ?_
    simp only [uncurry, ψ, mulInvariantExp_circleIntegralGenerator]
    rfl
  have hsymm : ContMDiffAt 𝓘(ℝ, E) I 2 (extChartAt I p.1).symm z₀ :=
    (contMDiffWithinAt_extChartAt_symm_range_self (I := I) (n := 2) p.1).contMDiffAt hrange
  have hpair : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, ℝ).prod I) 2
      (fun q : ℝ × E ↦ (q.1, (extChartAt I p.1).symm q.2)) (0, z₀) :=
    contMDiffAt_fst.prodMk (hsymm.comp (0, z₀) contMDiffAt_snd)
  have hext : ContMDiffAt I 𝓘(ℝ, E) 2 (extChartAt I p.1) p.1 :=
    (contMDiffOn_extChartAt (I := I) (n := 2) (x := p.1)).contMDiffAt
      (chart_source_mem_nhds H p.1)
  have hGsmooth : ContDiffAt ℝ 2 G (0, z₀) := by
    have hcomp' := hext.comp_of_eq
      (((hψ_smooth (0, p.1)).of_le ENat.LEInfty.out).comp_of_eq hpair
        (Prod.ext rfl (extChartAt_to_inv p.1)))
      (by simp [ψ, z₀])
    rwa [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, contMDiffAt_iff_contDiffAt] at hcomp'
  have hvel : ∀ x : M, HasMFDerivAt 𝓘(ℝ, ℝ) I (fun u ↦ ψ u x) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight (circleIntegralVectorField I M (ψ 0 x))) := fun x ↦ by
    simpa only [ψ, zero_smul, mulInvariantExp_zero, one_smul, circleIntegralVectorField_apply]
      using isMIntegralCurve_mulInvariantExp_smul_smul (I := 𝓡 1) (I' := I)
        circleIntegralGenerator x 0
  have hvel' : ∀ᶠ z in 𝓝 z₀, HasDerivAt (fun u ↦ G (u, z)) (V₀ z) 0 := by
    filter_upwards [htgt] with z hz
    have hsrc : ψ 0 ((extChartAt I p.1).symm z) ∈ (extChartAt I p.1).source := by
      simpa only [ψ, zero_smul, mulInvariantExp_zero, one_smul] using
        (extChartAt I p.1).map_target hz
    refine ((hvel ((extChartAt I p.1).symm z)).hasDerivAt_extChartAt_comp hsrc).congr_deriv ?_
    have hz0 : ψ 0 ((extChartAt I p.1).symm z) = (extChartAt I p.1).symm z := by simp [ψ]
    conv_rhs => rw [← (extChartAt I p.1).right_inv hz, ← hz0]
    exact (VectorField.mpullbackWithin_extChartAt_symm_apply
      (circleIntegralVectorField I M) hsrc).symm
  have hspatial : HasDerivAt (fun u ↦ fderiv ℝ (fun z ↦ G (u, z)) z₀) (fderiv ℝ V₀ z₀) 0 :=
    ContDiffAt.hasDerivAt_fderiv_slice_of_eventually_hasDerivAt
      (by simpa only [minSmoothness_of_isRCLikeNormedField] using hGsmooth) hvel'
  let Φ : ℝ → (E →L[ℝ] E) := fun u ↦ mfderiv I I (fun y : M ↦ ψ u y) p.1
  have hmfderiv_eq : Φ = fun u ↦ fderiv ℝ (fun z ↦ G (u, z)) z₀ := funext fun u ↦ by
    have hd : MDifferentiableAt I I (fun y : M ↦ ψ u y) p.1 :=
      ((ContMDiffSMul.contMDiff_const_smul (I := 𝓡 1) (I' := I) (n := ∞) _
        p.1).mdifferentiableAt (by simp))
    have hfix : ψ u p.1 = p.1 := p.2 _
    dsimp only [Φ]
    rw [mfderiv, ite_eq_left hd, fderivWithin_of_mem_nhds hrange]
    ext v
    simp only [ContinuousLinearMap.comp_apply, writtenInExtChartAt, hfix, Function.comp_def, G, z₀]
    rfl
  have hdef : (isotropyInfinitesimalEndo (𝓡 1) I circleIntegralGenerator p.1 : E →L[ℝ] E) =
      deriv Φ 0 := isotropyInfinitesimalEndo_def (𝓡 1) I circleIntegralGenerator p.1
  change fderiv ℝ V₀ z₀ =
    (isotropyInfinitesimalEndo (𝓡 1) I circleIntegralGenerator p.1 : E →L[ℝ] E)
  rw [hdef, hmfderiv_eq, hspatial.deriv]

/-- Pointwise critical Hessian formula for a Hamiltonian circle moment map at a fixed point `p`,
without assuming nondegeneracy of `σ`:
$\mathrm{Hess}_p(\mu)(v, w) = -\sigma_p(L_p(\xi_{\mathbb{Z}}) v, w)$. -/
theorem criticalHessian_circleMomentMap_eq_neg_eval₂
    (hμ : IsCircleMomentMap I σ μ) (p : MulAction.fixedPoints Circle M)
    (v w : TangentSpace I p.1) :
    criticalHessian I μ p.1 v w =
      -SmoothBundleForm.eval₂ σ p.1
        (isotropyInfinitesimalEndo (𝓡 1) I circleIntegralGenerator p.1 v) w := by
  let V : (y : M) → TangentSpace I y := circleIntegralVectorField I M
  let W : (y : M) → TangentSpace I y := FiberBundle.extend E w
  let F : Fin 2 → (y : M) → TangentSpace I y := ![V, W]
  let z₀ : E := extChartAt I p.1 p.1
  let F' : Fin 2 → E → E :=
    fun i ↦ VectorField.mpullbackWithin 𝓘(ℝ, E) I (extChartAt I p.1).symm (F i) (range I)
  have hμ2 : ContMDiffAt I 𝓘(ℝ) 2 μ p.1 := (hμ.contMDiff p.1).of_le ENat.LEInfty.out
  have hfun : (fun y ↦ mvfderiv I μ y (W y)) = -(fun y ↦ σ.1 y (F · y)) := funext fun y ↦ by
    have hvec : (fun i : Fin 2 ↦ F i y) = ![V y, W y] := by ext i; fin_cases i <;> rfl
    simp only [Pi.neg_apply, hvec, V, hμ.apply_circleIntegralVectorField y (W y), neg_neg]
  rw [← mvfderiv_mvfderiv_extend_eq_criticalHessian hμ2 v w, hfun, mvfderiv_neg, neg_apply,
    ← mvfderivWithin_univ]
  have hset : (extChartAt I p.1).symm ⁻¹' (univ : Set M) ∩ range I = univ := by
    rw [preimage_univ, univ_inter, I.range_eq_univ]
  have hσ_diff : DifferentiableAt ℝ (RoughForm.inChartAt σ.1 p.1) z₀ := by
    have h := RoughForm.differentiableWithinAt_range_inChartAt_of_mdifferentiableAt σ.1
      (σ.mdifferentiableAt p.1)
    rwa [I.range_eq_univ, differentiableWithinAt_univ] at h
  have hF_mdiff : ∀ i : Fin 2,
      MDifferentiableAt I I.tangent (fun y ↦ (F i y : TangentBundle I M)) p.1 := fun i ↦ by
    fin_cases i
    · exact ((circleIntegralVectorField I M).contMDiff p.1).mdifferentiableAt (by simp)
    · exact FiberBundle.mdifferentiableAt_extend I E w
  have hF'_within : ∀ i : Fin 2, DifferentiableWithinAt ℝ
      (VectorField.mpullbackWithin 𝓘(ℝ, E) I (extChartAt I p.1).symm (F i) (range I))
      ((extChartAt I p.1).symm ⁻¹' (univ : Set M) ∩ range I) (extChartAt I p.1 p.1) := fun i ↦
    MDifferentiableWithinAt.differentiableWithinAt_mpullbackWithin_extChartAt_symm
      ((hF_mdiff i).mdifferentiableWithinAt (s := univ))
  have hF'_diff : ∀ i : Fin 2, DifferentiableAt ℝ (F' i) z₀ := fun i ↦ by
    have h : DifferentiableWithinAt ℝ (F' i) univ z₀ := by
      simpa only [hset] using hF'_within i
    exact h.differentiableAt univ_mem
  have hchart := fderivWithin_inChartAt_apply_mpullbackWithin (s := univ) (x := p.1) σ.1 F
    (by rwa [hset, differentiableWithinAt_univ]) hF'_within
  rw [← hchart, hset, fderivWithin_univ]
  change -(fderiv ℝ (fun z ↦ RoughForm.inChartAt σ.1 p.1 z (F' · z)) z₀ v) = _
  rw [fderiv_continuousAlternatingMap_apply_apply hσ_diff hF'_diff v]
  have hF'0 : F' 0 z₀ = 0 := by
    change VectorField.mpullbackWithin 𝓘(ℝ, E) I (extChartAt I p.1).symm V (range I)
      (extChartAt I p.1 p.1) = 0
    rw [VectorField.mpullbackWithin_extChartAt_symm_self]
    exact circleIntegralVectorField_eq_zero_of_mem_fixedPoints I p.2
  have hF'1 : F' 1 z₀ = w := by
    change VectorField.mpullbackWithin 𝓘(ℝ, E) I (extChartAt I p.1).symm W (range I)
      (extChartAt I p.1 p.1) = w
    rw [VectorField.mpullbackWithin_extChartAt_symm_self]
    exact FiberBundle.extend_apply_self E w
  have hterm0 : fderiv ℝ (RoughForm.inChartAt σ.1 p.1) z₀ v (F' · z₀) = 0 :=
    (fderiv ℝ (RoughForm.inChartAt σ.1 p.1) z₀ v).map_coord_zero (0 : Fin 2) hF'0
  have hterm2 :
      RoughForm.inChartAt σ.1 p.1 z₀ (Function.update (F' · z₀) 1 (fderiv ℝ (F' 1) z₀ v)) = 0 :=
    (RoughForm.inChartAt σ.1 p.1 z₀).map_coord_zero (0 : Fin 2) (by simp [hF'0])
  have hupd0 : Function.update (F' · z₀) 0 (fderiv ℝ (F' 0) z₀ v) =
      ![fderiv ℝ (F' 0) z₀ v, w] := by
    ext i
    fin_cases i
    · rfl
    · exact hF'1
  rw [hterm0, zero_add, Fin.sum_univ_two, hterm2, add_zero, hupd0,
    RoughForm.inChartAt_extChartAt_self]
  have hfderiv0 : fderiv ℝ (F' 0) z₀ v =
      isotropyInfinitesimalEndo (𝓡 1) I circleIntegralGenerator p.1 v :=
    congrFun (congrArg DFunLike.coe (fderiv_mpullbackWithin_circleIntegralVectorField_eq p)) v
  rw [hfderiv0]
  exact (congrArg Neg.neg (SmoothBundleForm.eval₂_apply σ p.1
    (isotropyInfinitesimalEndo (𝓡 1) I circleIntegralGenerator p.1 v) w)).symm

/-- Pointwise critical Hessian formula for a Hamiltonian circle moment map at $p \in M^{S^1}$ in
terms of the tangent symplectic form `hσ.symplecticFormAt p.1`:
$\mathrm{Hess}_p(\mu)(v, w) = -\sigma_p(L_p(\xi_{\mathbb{Z}}) v, w)$. -/
theorem criticalHessian_circleMomentMap_apply
    (hσ : σ.IsNondegenerate) (hμ : IsCircleMomentMap I σ μ)
    (p : MulAction.fixedPoints Circle M) (v w : TangentSpace I p.1) :
    criticalHessian I μ p.1 v w =
      -hσ.symplecticFormAt p.1
        (isotropyInfinitesimalEndo (𝓡 1) I circleIntegralGenerator p.1 v) w := by
  rw [criticalHessian_circleMomentMap_eq_neg_eval₂ hμ p v w, hσ.symplecticFormAt_apply]

/-- At any fixed point $p \in M^{S^1}$, the critical Hessian of a circle moment map `μ` equals
$2\pi$ times `circleIsotropyBilinForm hσ p.1`. -/
theorem criticalHessian_circleMomentMap_eq_two_pi_bilinForm
    (hσ : σ.IsNondegenerate) (hμ : IsCircleMomentMap I σ μ)
    (p : MulAction.fixedPoints Circle M) (v w : TangentSpace I p.1) :
    criticalHessian I μ p.1 v w =
      (2 * Real.pi) * circleIsotropyBilinForm hσ p.1 v w := by
  rw [criticalHessian_circleMomentMap_apply hσ hμ p v w, circleIntegralGenerator_def,
    isotropyInfinitesimalEndo_smul, smul_apply, circleIsotropyBilinForm_apply]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  ring

/-- Quadratic isometry equivalence between `(criticalHessian I μ p.1).toBilinForm.toQuadraticMap`
and `(circleIsotropyBilinForm hσ p.1).toQuadraticMap` induced by scaling tangent vectors by
$\sqrt{2\pi} > 0$. -/
private lemma equivalent_criticalHessian_circleIsotropyBilinForm
    (hσ : σ.IsNondegenerate) (hμ : IsCircleMomentMap I σ μ)
    (p : MulAction.fixedPoints Circle M) :
    QuadraticMap.Equivalent (criticalHessian I μ p.1).toBilinForm.toQuadraticMap
      (circleIsotropyBilinForm hσ p.1).toQuadraticMap := by
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  let s : ℝ := Real.sqrt (2 * Real.pi)
  have hs : s ≠ 0 := (Real.sqrt_pos.mpr h2pi_pos).ne'
  let e : TangentSpace I p.1 ≃ₗ[ℝ] TangentSpace I p.1 :=
    { toFun := fun v ↦ s • v
      map_add' := fun u v ↦ smul_add s u v
      map_smul' := fun r v ↦ smul_comm s r v
      invFun := fun v ↦ s⁻¹ • v
      left_inv := fun v ↦ by dsimp only; rw [smul_smul, inv_mul_cancel₀ hs, one_smul]
      right_inv := fun v ↦ by dsimp only; rw [smul_smul, mul_inv_cancel₀ hs, one_smul] }
  refine ⟨⟨e, fun v ↦ ?_⟩⟩
  change (circleIsotropyBilinForm hσ p.1).toQuadraticMap (s • v) =
    (criticalHessian I μ p.1).toBilinForm.toQuadraticMap v
  rw [QuadraticMap.map_smul, LinearMap.BilinMap.toQuadraticMap_apply,
    LinearMap.BilinMap.toQuadraticMap_apply, ContinuousLinearMap.toBilinForm_apply,
    criticalHessian_circleMomentMap_eq_two_pi_bilinForm hσ hμ p v v, smul_eq_mul, ← _root_.sq,
    Real.sq_sqrt h2pi_pos.le]

/-- In any equivariant Darboux basis `(b, w)` at $p \in M^{S^1}$, the critical Hessian quadratic
form of `μ` evaluates to $2\pi \sum_{j=0}^{n-1} w_j(v_{q_j}^2 + v_{p_j}^2)$. -/
theorem IsEquivariantDarbouxWeights.criticalHessian_self {n : ℕ}
    {hσ : σ.IsNondegenerate} {p : MulAction.fixedPoints Circle M}
    {b : Module.Basis (Fin n × Fin 2) ℝ (TangentSpace I p.1)} {w : Fin n → ℤ}
    (hb : IsEquivariantDarbouxWeights hσ p b w) (hμ : IsCircleMomentMap I σ μ)
    (v : TangentSpace I p.1) :
    criticalHessian I μ p.1 v v =
      2 * Real.pi * ∑ j : Fin n, (w j : ℝ) * (b.repr v (j, 0) ^ 2 + b.repr v (j, 1) ^ 2) := by
  rw [criticalHessian_circleMomentMap_apply hσ hμ p v v, hb.neg_symplecticFormAt_integral_self]

/-- In any equivariant Darboux basis `(b, w)` at $p \in M^{S^1}$, the Morse index of `μ` at `p` is
twice the number of negative isotropy weights:
$\mathrm{ind}_\mu(p) = 2 \cdot \#\{j \mid w_j < 0\}$. -/
theorem IsEquivariantDarbouxWeights.manifoldMorseIndex_eq {n : ℕ}
    {hσ : σ.IsNondegenerate} {p : MulAction.fixedPoints Circle M}
    {b : Module.Basis (Fin n × Fin 2) ℝ (TangentSpace I p.1)} {w : Fin n → ℤ}
    (hb : IsEquivariantDarbouxWeights hσ p b w) (hμ : IsCircleMomentMap I σ μ) :
    manifoldMorseIndex I μ p.1 = 2 * (Finset.univ.filter (fun j : Fin n ↦ w j < 0)).card := by
  rw [manifoldMorseIndex_eq_sigNeg_criticalHessian,
    (equivalent_criticalHessian_circleIsotropyBilinForm hσ hμ p).sigNeg_eq,
    hb.sigNeg_circleIsotropyBilinForm]

/-- In any equivariant Darboux basis `(b, w)` at $p \in M^{S^1}$, the Morse index of `-μ` at `p` is
twice the number of positive isotropy weights:
$\mathrm{ind}_{-\mu}(p) = 2 \cdot \#\{j \mid 0 < w_j\}$. -/
theorem IsEquivariantDarbouxWeights.manifoldMorseIndex_neg_eq {n : ℕ}
    {hσ : σ.IsNondegenerate} {p : MulAction.fixedPoints Circle M}
    {b : Module.Basis (Fin n × Fin 2) ℝ (TangentSpace I p.1)} {w : Fin n → ℤ}
    (hb : IsEquivariantDarbouxWeights hσ p b w) (hμ : IsCircleMomentMap I σ μ) :
    manifoldMorseIndex I (-μ) p.1 = 2 * (Finset.univ.filter (fun j : Fin n ↦ 0 < w j)).card := by
  rw [manifoldMorseIndex_neg_eq_sigPos_criticalHessian,
    (equivalent_criticalHessian_circleIsotropyBilinForm hσ hμ p).sigPos_eq,
    hb.sigPos_circleIsotropyBilinForm]

/-- If every weight $w_j$ in an equivariant Darboux basis `(b, w)` at $p \in M^{S^1}$ is nonzero,
then `p.1` is a nondegenerate critical point of `μ`. -/
theorem IsEquivariantDarbouxWeights.isManifoldNondegenerateCriticalPoint {n : ℕ}
    {hσ : σ.IsNondegenerate} {p : MulAction.fixedPoints Circle M}
    {b : Module.Basis (Fin n × Fin 2) ℝ (TangentSpace I p.1)} {w : Fin n → ℤ}
    (hb : IsEquivariantDarbouxWeights hσ p b w) (hμ : IsCircleMomentMap I σ μ)
    (hw : ∀ j : Fin n, w j ≠ 0) :
    IsManifoldNondegenerateCriticalPoint I μ p.1 := by
  have : FiniteDimensional ℝ E := Module.Finite.of_basis b
  rw [isManifoldNondegenerateCriticalPoint_iff_criticalHessian]
  refine ⟨(hμ.contMDiff p.1).of_le ENat.LEInfty.out,
    mem_criticalPoints.mp (hμ.fixedPoints_subset_criticalPoints p.2),
    criticalHessian_isInvertible_of_injective ?_⟩
  rw [injective_iff_map_eq_zero]
  intro v hv
  rw [← b.repr.map_eq_zero_iff, Finsupp.ext_iff]
  rintro ⟨j, a⟩
  simp only [Finsupp.coe_zero, Pi.zero_apply]
  have heval : criticalHessian I μ p.1 v (b (j, a)) = 0 := by rw [hv, zero_apply]
  rw [criticalHessian_circleMomentMap_eq_two_pi_bilinForm hσ hμ p v (b (j, a)),
    hb.circleIsotropyBilinForm_eq_sum, mul_eq_zero,
    or_iff_right (mul_ne_zero two_ne_zero Real.pi_ne_zero)] at heval
  have hjR : (w j : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (hw j)
  have ha : a = 0 ∨ a = 1 := by fin_cases a <;> simp
  rcases ha with rfl | rfl
  · rw [Finset.sum_eq_single j] at heval
    · have h00 : b.repr (b (j, 0)) (j, 0) = 1 := by rw [Basis.repr_self, Finsupp.single_eq_same]
      have h01 : b.repr (b (j, 0)) (j, 1) = 0 := by
        rw [Basis.repr_self, Finsupp.single_eq_of_ne (by simp)]
      rw [h00, h01, mul_one, mul_zero, add_zero, mul_eq_zero] at heval
      exact heval.resolve_left hjR
    · intro k _ hkj
      have hk0 : b.repr (b (j, 0)) (k, 0) = 0 := by
        rw [Basis.repr_self, Finsupp.single_eq_of_ne (by intro h; exact hkj (Prod.mk.inj h).1)]
      have hk1 : b.repr (b (j, 0)) (k, 1) = 0 := by
        rw [Basis.repr_self, Finsupp.single_eq_of_ne (by simp)]
      rw [hk0, hk1]
      ring
    · exact fun hj ↦ (hj (Finset.mem_univ j)).elim
  · rw [Finset.sum_eq_single j] at heval
    · have h10 : b.repr (b (j, 1)) (j, 0) = 0 := by
        rw [Basis.repr_self, Finsupp.single_eq_of_ne (by simp)]
      have h11 : b.repr (b (j, 1)) (j, 1) = 1 := by rw [Basis.repr_self, Finsupp.single_eq_same]
      rw [h10, h11, mul_zero, mul_one, zero_add, mul_eq_zero] at heval
      exact heval.resolve_left hjR
    · intro k _ hkj
      have hk0 : b.repr (b (j, 1)) (k, 0) = 0 := by
        rw [Basis.repr_self, Finsupp.single_eq_of_ne (by simp)]
      have hk1 : b.repr (b (j, 1)) (k, 1) = 0 := by
        rw [Basis.repr_self, Finsupp.single_eq_of_ne (by intro h; exact hkj (Prod.mk.inj h).1)]
      rw [hk0, hk1]
      ring
    · exact fun hj ↦ (hj (Finset.mem_univ j)).elim

omit [I.Boundaryless] [MulAction Circle M] [ContMDiffSMul (𝓡 1) I ∞ Circle M] in
/-- A finite-dimensional model space supporting a fiberwise nondegenerate two-form at some point
`x : M` automatically has even real dimension. -/
private lemma exists_finrank_eq_two_mul_of_point [FiniteDimensional ℝ E]
    (hσ : σ.IsNondegenerate) (x : M) :
    ∃ n : ℕ, Module.finrank ℝ E = 2 * n := by
  have : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
  obtain ⟨n, b, _⟩ := (hσ.symplecticFormAt x).exists_isDarbouxBasis
  refine ⟨n, ?_⟩
  have hcard : Module.finrank ℝ (TangentSpace I x) = n * 2 := by
    simpa only [Fintype.card_prod, Fintype.card_fin] using Module.finrank_eq_card_basis b
  change Module.finrank ℝ E = n * 2 at hcard
  omega

/-- On a $2n$-dimensional boundaryless symplectic `Circle`-manifold with moment map `μ`, the Morse
index of `μ` at any fixed point $p \in M^{S^1}$ equals twice the number of negative canonical
isotropy weights $w_j(p) < 0$. -/
theorem manifoldMorseIndex_circleMomentMap_eq [FiniteDimensional ℝ E] {n : ℕ}
    (hdim : Module.finrank ℝ E = 2 * n) (hσ : σ.IsSymplectic) (hμ : IsCircleMomentMap I σ μ)
    (p : MulAction.fixedPoints Circle M) :
    manifoldMorseIndex I μ p.1 =
      2 * (Finset.univ.filter (fun j : Fin n ↦
        circleIsotropyWeights hdim hσ.isNondegenerate
          (hμ.mpullback_smul_eq_self hσ.isClosed) p j < 0)).card := by
  obtain ⟨_, hb⟩ := exists_isEquivariantDarbouxWeights_circleIsotropyWeights hdim
    hσ.isNondegenerate (hμ.mpullback_smul_eq_self hσ.isClosed) p
  exact hb.manifoldMorseIndex_eq hμ

/-- On a $2n$-dimensional boundaryless symplectic `Circle`-manifold with moment map `μ`, the Morse
index of `-μ` at any fixed point $p \in M^{S^1}$ equals twice the number of positive canonical
isotropy weights $0 < w_j(p)$. -/
theorem manifoldMorseIndex_neg_circleMomentMap_eq [FiniteDimensional ℝ E] {n : ℕ}
    (hdim : Module.finrank ℝ E = 2 * n) (hσ : σ.IsSymplectic) (hμ : IsCircleMomentMap I σ μ)
    (p : MulAction.fixedPoints Circle M) :
    manifoldMorseIndex I (-μ) p.1 =
      2 * (Finset.univ.filter (fun j : Fin n ↦
        0 < circleIsotropyWeights hdim hσ.isNondegenerate
          (hμ.mpullback_smul_eq_self hσ.isClosed) p j)).card := by
  obtain ⟨_, hb⟩ := exists_isEquivariantDarbouxWeights_circleIsotropyWeights hdim
    hσ.isNondegenerate (hμ.mpullback_smul_eq_self hσ.isClosed) p
  exact hb.manifoldMorseIndex_neg_eq hμ

/-- At every `Circle`-fixed point of a finite-dimensional boundaryless symplectic `Circle`-manifold,
the Morse index of a Hamiltonian circle moment map `μ` is even. -/
theorem even_manifoldMorseIndex_circleMomentMap [FiniteDimensional ℝ E]
    (hσ : σ.IsSymplectic) (hμ : IsCircleMomentMap I σ μ)
    (p : MulAction.fixedPoints Circle M) :
    Even (manifoldMorseIndex I μ p.1) := by
  obtain ⟨n, hdim⟩ := exists_finrank_eq_two_mul_of_point hσ.isNondegenerate p.1
  rw [manifoldMorseIndex_circleMomentMap_eq hdim hσ hμ p]
  exact even_two_mul _

end CriticalHessianAndMorseIndex

/-! ### 2. Morse Perfection and Betti Numbers for Isolated Fixed Points -/

section MorseAndBetti

section NoncompactMorse

variable {E H : Type*} {M : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [MulAction Circle M]
  [ContMDiffSMul (𝓡 1) I ∞ Circle M] {σ : SmoothTwoForm I M} {μ : M → ℝ}

/-- When $M^{S^1}$ carries the discrete topology, every `Circle`-fixed point is a nondegenerate
critical point of a Hamiltonian circle moment map `μ`. -/
theorem isManifoldNondegenerateCriticalPoint_circleMomentMap
    (hσ : σ.IsSymplectic) (hμ : IsCircleMomentMap I σ μ)
    (hdisc : DiscreteTopology (MulAction.fixedPoints Circle M))
    (p : MulAction.fixedPoints Circle M) :
    IsManifoldNondegenerateCriticalPoint I μ p.1 := by
  obtain ⟨n, hdim⟩ := exists_finrank_eq_two_mul_of_point hσ.isNondegenerate p.1
  have hσ_inv := hμ.mpullback_smul_eq_self hσ.isClosed
  have hw := (discreteTopology_fixedPoints_iff_circleIsotropyWeights_ne_zero hdim
    hσ.isNondegenerate hσ_inv).mp hdisc p
  obtain ⟨_, hb⟩ := exists_isEquivariantDarbouxWeights_circleIsotropyWeights hdim
    hσ.isNondegenerate hσ_inv p
  exact hb.isManifoldNondegenerateCriticalPoint hμ hw

/-- On a finite-dimensional Hausdorff boundaryless symplectic `Circle`-manifold with discrete fixed
locus $M^{S^1}$, every Hamiltonian circle moment map `μ` is a Morse function. -/
theorem isMorse_circleMomentMap
    (hσ : σ.IsSymplectic) (hμ : IsCircleMomentMap I σ μ)
    (hdisc : DiscreteTopology (MulAction.fixedPoints Circle M)) :
    IsMorse I μ := by
  rw [← isMorseOn_univ, isMorseOn_iff_criticalPoints, contMDiffOn_univ,
    hμ.criticalPoints_eq_fixedPoints hσ.isNondegenerate]
  exact ⟨hμ.contMDiff, fun x _ hx ↦
    isManifoldNondegenerateCriticalPoint_circleMomentMap hσ hμ hdisc ⟨x, hx⟩⟩

/-- On a finite-dimensional Hausdorff boundaryless symplectic `Circle`-manifold with discrete fixed
locus $M^{S^1}$, `-μ` is also a Morse function. -/
theorem isMorse_neg_circleMomentMap
    (hσ : σ.IsSymplectic) (hμ : IsCircleMomentMap I σ μ)
    (hdisc : DiscreteTopology (MulAction.fixedPoints Circle M)) :
    IsMorse I (-μ) :=
  (isMorse_circleMomentMap hσ hμ hdisc).neg

end NoncompactMorse

section CompactPerfectionAndBetti

variable {E H : Type*} {M : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [MulAction Circle M]
  [ContMDiffSMul (𝓡 1) I ∞ Circle M] {σ : SmoothTwoForm I M} {μ : M → ℝ}

omit [FiniteDimensional ℝ E] in
/-- On a compact Hausdorff boundaryless symplectic `Circle`-manifold with discrete fixed locus,
`criticalCount I μ j` equals `Nat.card {p : MulAction.fixedPoints Circle M //
manifoldMorseIndex I μ p.1 = j}`. -/
private lemma criticalCount_circleMomentMap_eq_natCard
    (hσ : σ.IsSymplectic) (hμ : IsCircleMomentMap I σ μ)
    (hdisc : DiscreteTopology (MulAction.fixedPoints Circle M)) (j : ℕ) :
    criticalCount I μ j =
      (Nat.card {p : MulAction.fixedPoints Circle M // manifoldMorseIndex I μ p.1 = j} : ℕ∞) := by
  have : Finite (MulAction.fixedPoints Circle M) := finite_fixedPoints_of_discreteTopology I hdisc
  cases nonempty_fintype (MulAction.fixedPoints Circle M)
  have himg : {x ∈ criticalPoints I μ | manifoldMorseIndex I μ x = j} =
      Subtype.val '' {p : MulAction.fixedPoints Circle M | manifoldMorseIndex I μ p.1 = j} := by
    rw [hμ.criticalPoints_eq_fixedPoints hσ.isNondegenerate]
    exact Set.ext fun x ↦ ⟨fun ⟨hx, hm⟩ ↦ ⟨⟨x, hx⟩, hm, rfl⟩, fun ⟨q, hm, hq⟩ ↦ hq ▸ ⟨q.2, hm⟩⟩
  rw [criticalCount_def, himg, Subtype.val_injective.encard_image, Set.encard_ofPred,
    ENat.card_eq_coe_fintype_card, Nat.card_eq_fintype_card]

/-- **Morse perfection of Hamiltonian circle moment maps.** On a compact Hausdorff boundaryless
symplectic `Circle`-manifold with isolated fixed points, `μ` is a perfect Morse function over every
division ring `k` of coefficients. -/
theorem isPerfectMorse_circleMomentMap (k : Type u) [DivisionRing k]
    (hσ : σ.IsSymplectic) (hμ : IsCircleMomentMap I σ μ)
    (hdisc : DiscreteTopology (MulAction.fixedPoints Circle M)) :
    IsPerfectMorse I k μ := by
  refine (isMorse_circleMomentMap hσ hμ hdisc).isPerfectMorse_of_forall_ne_add_one ?_
  rw [hμ.criticalPoints_eq_fixedPoints hσ.isNondegenerate]
  intro x hx y hy
  obtain ⟨a, ha⟩ := even_manifoldMorseIndex_circleMomentMap hσ hμ ⟨x, hx⟩
  obtain ⟨b, hb⟩ := even_manifoldMorseIndex_circleMomentMap hσ hμ ⟨y, hy⟩
  rw [ha, hb]
  omega

/-- **Morse perfection of `-μ`.** On a compact Hausdorff boundaryless symplectic `Circle`-manifold
with isolated fixed points, `-μ` is a perfect Morse function over every division ring `k` of
coefficients. -/
theorem isPerfectMorse_neg_circleMomentMap (k : Type u) [DivisionRing k]
    (hσ : σ.IsSymplectic) (hμ : IsCircleMomentMap I σ μ)
    (hdisc : DiscreteTopology (MulAction.fixedPoints Circle M)) :
    IsPerfectMorse I k (-μ) := by
  have hσ_neg : (-σ).IsSymplectic := ⟨hσ.isClosed.neg, hσ.isNondegenerate.neg⟩
  exact isPerfectMorse_circleMomentMap k hσ_neg hμ.neg hdisc

/-- **Even Betti numbers count fixed points by Morse index.** Over any division ring `k`,
$b_{2i}(M; k) = \#\{p \in M^{S^1} \mid \mathrm{ind}_\mu(p) = 2i\}$. -/
theorem bettiNumber_even_eq_card_fixedPoints (k : Type u) [DivisionRing k]
    (hσ : σ.IsSymplectic) (hμ : IsCircleMomentMap I σ μ)
    (hdisc : DiscreteTopology (MulAction.fixedPoints Circle M)) (i : ℕ) :
    bettiNumber k M (2 * i) =
      Nat.card {p : MulAction.fixedPoints Circle M // manifoldMorseIndex I μ p.1 = 2 * i} := by
  have hperf := (isPerfectMorse_circleMomentMap k hσ hμ hdisc).criticalCount_eq (2 * i)
  rw [criticalCount_circleMomentMap_eq_natCard hσ hμ hdisc (2 * i), ← bettiNumber_def] at hperf
  exact ENat.natCast_inj.mp hperf.symm

/-- `Finset.filter` companion of `bettiNumber_even_eq_card_fixedPoints` when a `Fintype` instance on
`MulAction.fixedPoints Circle M` is available (discreteness is automatic since `M` is `T2Space`). -/
theorem bettiNumber_even_eq_card_fixedPoints_fintype (k : Type u) [DivisionRing k]
    [Fintype (MulAction.fixedPoints Circle M)]
    (hσ : σ.IsSymplectic) (hμ : IsCircleMomentMap I σ μ) (i : ℕ) :
    bettiNumber k M (2 * i) =
      (Finset.univ.filter
        (fun p : MulAction.fixedPoints Circle M ↦ manifoldMorseIndex I μ p.1 = 2 * i)).card := by
  rw [bettiNumber_even_eq_card_fixedPoints k hσ hμ inferInstance i, Nat.card_eq_fintype_card,
    Fintype.card_subtype]

/-- **Vanishing of odd Betti numbers.** Over any division ring `k`, a compact Hausdorff boundaryless
symplectic `Circle`-manifold with isolated fixed points has $b_{2i+1}(M; k) = 0$ for all $i$. -/
theorem bettiNumber_odd_eq_zero (k : Type u) [DivisionRing k]
    (hσ : σ.IsSymplectic) (hμ : IsCircleMomentMap I σ μ)
    (hdisc : DiscreteTopology (MulAction.fixedPoints Circle M)) (i : ℕ) :
    bettiNumber k M (2 * i + 1) = 0 := by
  have hperf := (isPerfectMorse_circleMomentMap k hσ hμ hdisc).criticalCount_eq (2 * i + 1)
  have : IsEmpty {p : MulAction.fixedPoints Circle M //
      manifoldMorseIndex I μ p.1 = 2 * i + 1} :=
    ⟨fun ⟨p, hp⟩ ↦ by
      obtain ⟨a, ha⟩ := even_manifoldMorseIndex_circleMomentMap hσ hμ p
      rw [ha] at hp
      omega⟩
  rw [criticalCount_circleMomentMap_eq_natCard hσ hμ hdisc (2 * i + 1), Nat.card_of_isEmpty,
    Nat.cast_zero, ← bettiNumber_def] at hperf
  exact ENat.natCast_inj.mp hperf.symm

/-- **Poincaré-type symmetry of even Betti numbers.** On a $2n$-dimensional compact Hausdorff
boundaryless symplectic `Circle`-manifold with isolated fixed points,
$b_{2(n-i)}(M; k) = b_{2i}(M; k)$ for every division ring `k` and every $i \le n$. -/
theorem bettiNumber_even_symm (k : Type u) [DivisionRing k] {n : ℕ}
    (hdim : Module.finrank ℝ E = 2 * n)
    (hσ : σ.IsSymplectic) (hμ : IsCircleMomentMap I σ μ)
    (hdisc : DiscreteTopology (MulAction.fixedPoints Circle M)) {i : ℕ} (hi : i ≤ n) :
    bettiNumber k M (2 * (n - i)) = bettiNumber k M (2 * i) := by
  have h1 := (isPerfectMorse_neg_circleMomentMap k hσ hμ hdisc).criticalCount_eq (2 * i)
  have h2 := (isPerfectMorse_circleMomentMap k hσ hμ hdisc).criticalCount_eq (2 * (n - i))
  have hneg := (isMorse_circleMomentMap hσ hμ hdisc).criticalCount_neg
    (j := 2 * i) (by omega)
  have hsub : Module.finrank ℝ E - 2 * i = 2 * (n - i) := by omega
  rw [← bettiNumber_def] at h1 h2
  rw [hsub, h2] at hneg
  exact ENat.natCast_inj.mp (hneg.symm.trans h1)

end CompactPerfectionAndBetti

end MorseAndBetti

/-! ### 3. Isolated Atiyah–Bott–Berline–Vergne Localization (under standard Lean axioms)-/

section IsolatedLocalization

section CocycleTruncation

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MulAction Circle M] [ContMDiffSMul (𝓡 1) I ∞ Circle M]

/-- Every degree-`k` Cartan cocycle `η : cartanCocycles I M k` restricts on even form degrees
$0, 2, \dots, 2d$ to an equivariantly closed even differential form for
`fundamentalVectorField I circleIntegralGenerator`. -/
theorem isEquivariantlyClosedEvenForm_of_cartanCocycle {k : ℕ}
    (η : cartanCocycles I M k) (d : ℕ) :
    IsEquivariantlyClosedEvenForm I (fundamentalVectorField I circleIntegralGenerator)
      (fun j : Fin (d + 1) ↦ η.1.1 (2 * j.1)) := by
  rw [isEquivariantlyClosedEvenForm_iff]
  intro j
  have h0 : cartanDiffRaw I M η.1.1 (2 * j.1 + 1) = 0 :=
    congrArg (fun x : cartanCochains I M (k + 1) ↦ x.1 (2 * j.1 + 1))
      ((mem_cartanCocycles_iff I M k η.1).mp η.2)
  rw [cartanDiffRaw_succ, sub_eq_zero] at h0
  have hval := congrArg Subtype.val h0
  rw [mextDerivₗ_apply, SmoothForm.coe_interior] at hval
  exact hval

end CocycleTruncation

section LocalizationFormula

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M] [T2Space M] [MulAction Circle M]
  [ContMDiffSMul (𝓡 1) I ∞ Circle M] {n : ℕ} {σ : SmoothTwoForm I M} {μ : M → ℝ}

/-- **Scalar isolated ABBV localization (`finsum` form).** For any $m \in \mathbb{N}$ and any
$\alpha \in H^{2m}_{S^1,\mathrm{dR}}(M)$ on a compact Hausdorff boundaryless $2n$-dimensional
symplectic `Circle`-manifold with discrete fixed locus,
$\int_{(M, o_\sigma)} \alpha_{2n} = \sum_{p \in M^{S^1}} \mathrm{ev}_{p,m}(\alpha) /
\prod_{j=0}^{n-1} w_j(p)$. -/
theorem cartanFiberIntegral_isolated
    (hdim : Module.finrank ℝ E = 2 * n) (hσ : σ.IsSymplectic) (hμ : IsCircleMomentMap I σ μ)
    (hdisc : DiscreteTopology (MulAction.fixedPoints Circle M)) (m : ℕ)
    (α : cartanEquivCohomology I M (2 * m)) :
    cartanFiberIntegral I M (hσ.isNondegenerate.volumeOrientation hdim) m α =
      ∑ᶠ p : MulAction.fixedPoints Circle M,
        cartanFixedPtEval I M p m α /
          ∏ j : Fin n,
            (circleIsotropyWeights hdim hσ.isNondegenerate
              (hμ.mpullback_smul_eq_self hσ.isClosed) p j : ℝ) := by
  classical
  obtain ⟨η, rfl⟩ := cartanEquivCohomology.mk_surjective I M (2 * m) α
  let hσ_inv := hμ.mpullback_smul_eq_self hσ.isClosed
  have hw_ne := (discreteTopology_fixedPoints_iff_circleIsotropyWeights_ne_zero hdim
    hσ.isNondegenerate hσ_inv).mp hdisc
  have : Finite (MulAction.fixedPoints Circle M) := finite_fixedPoints_of_discreteTopology I hdisc
  cases nonempty_fintype (MulAction.fixedPoints Circle M)
  let s : Finset M := (Finset.univ : Finset (MulAction.fixedPoints Circle M)).map
    ⟨Subtype.val, Subtype.val_injective⟩
  have hs : ∀ x : M, x ∈ s ↔ fundamentalVectorField I circleIntegralGenerator x = 0 := fun x ↦ by
    rw [Finset.mem_map, fundamentalVectorField_circleIntegralGenerator_eq_zero_iff]
    exact ⟨fun ⟨p, _, hp⟩ ↦ hp ▸ p.2, fun hx ↦ ⟨⟨x, hx⟩, Finset.mem_univ _, rfl⟩⟩
  let wR : M → Fin n → ℝ := fun x j ↦
    if hx : x ∈ MulAction.fixedPoints Circle M then
      (2 * Real.pi) * (circleIsotropyWeights hdim hσ.isNondegenerate hσ_inv ⟨x, hx⟩ j : ℝ)
    else 1
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  have hw_rot : ∀ x : M, fundamentalVectorField I circleIntegralGenerator x = 0 →
      HasOrientedRotationWeights (𝓡 1) I (hσ.isNondegenerate.volumeOrientation hdim)
        circleIntegralGenerator x (wR x) := fun x hx0 ↦ by
    have hx : x ∈ MulAction.fixedPoints Circle M :=
      (fundamentalVectorField_circleIntegralGenerator_eq_zero_iff x).mp hx0
    have hw_eq : wR x = fun j ↦ (2 * Real.pi) *
        (circleIsotropyWeights hdim hσ.isNondegenerate hσ_inv ⟨x, hx⟩ j : ℝ) :=
      funext fun j ↦ dite_eq_left hx
    rw [hw_eq]
    exact hasOrientedRotationWeights_circleIsotropyWeights_integral hdim hσ.isNondegenerate
      hσ_inv ⟨x, hx⟩
  have hw_nd : ∀ x : M, fundamentalVectorField I circleIntegralGenerator x = 0 →
      ∀ j : Fin n, wR x j ≠ 0 := fun x hx0 j ↦ by
    have hx : x ∈ MulAction.fixedPoints Circle M :=
      (fundamentalVectorField_circleIntegralGenerator_eq_zero_iff x).mp hx0
    dsimp only [wR]
    rw [dite_eq_left hx]
    exact mul_ne_zero h2pi (Int.cast_ne_zero.mpr (hw_ne ⟨x, hx⟩ j))
  have hloc := (berlineVergne_equivariant_localization (𝓡 1) I
    (hσ.isNondegenerate.volumeOrientation hdim) circleIntegralGenerator wR hw_rot hw_nd).2 s hs
    (fun k : Fin (n + 1) ↦ η.1.1 (2 * k.1))
    (isEquivariantlyClosedEvenForm_of_cartanCocycle η n)
  rw [cartanFiberIntegral_mk]
  change integralTopForm (hσ.isNondegenerate.volumeOrientation hdim)
    ((fun k : Fin (n + 1) ↦ η.1.1 (2 * k.1)) (Fin.last n)).1 = _
  rw [hloc, Finset.sum_map, finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  dsimp only [Function.Embedding.coeFn_mk]
  have hw_p : ∀ j : Fin n, wR p.1 j =
      (2 * Real.pi) * (circleIsotropyWeights hdim hσ.isNondegenerate hσ_inv p j : ℝ) :=
    fun j ↦ dite_eq_left p.2
  simp_rw [hw_p]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, cartanFixedPtEval_mk]
  exact mul_div_mul_left ((η.1.1 0).1 p.1 0) _ (pow_ne_zero n h2pi)

/-- `Fintype` companion of `cartanFiberIntegral_isolated`. -/
theorem cartanFiberIntegral_isolated_fintype
    [Fintype (MulAction.fixedPoints Circle M)]
    (hdim : Module.finrank ℝ E = 2 * n) (hσ : σ.IsSymplectic) (hμ : IsCircleMomentMap I σ μ)
    (m : ℕ) (α : cartanEquivCohomology I M (2 * m)) :
    cartanFiberIntegral I M (hσ.isNondegenerate.volumeOrientation hdim) m α =
      ∑ p : MulAction.fixedPoints Circle M,
        cartanFixedPtEval I M p m α /
          ∏ j : Fin n,
            (circleIsotropyWeights hdim hσ.isNondegenerate
              (hμ.mpullback_smul_eq_self hσ.isClosed) p j : ℝ) := by
  rw [cartanFiberIntegral_isolated hdim hσ hμ inferInstance m α, finsum_eq_sum_of_fintype]

omit [CompactSpace M] in
/-- Explicit nonvanishing denominator guard in `RatFunc ℝ`: when $M^{S^1}$ is discrete, the Euler
weight product $\prod_{j=0}^{n-1} (w_j(p)\, X)$ at every fixed point $p \in M^{S^1}$ is nonzero in
`RatFunc ℝ`. -/
theorem prod_circleIsotropyWeights_ratFunc_ne_zero
    (hdim : Module.finrank ℝ E = 2 * n) (hσ : σ.IsSymplectic) (hμ : IsCircleMomentMap I σ μ)
    (hdisc : DiscreteTopology (MulAction.fixedPoints Circle M))
    (p : MulAction.fixedPoints Circle M) :
    (∏ j : Fin n,
      algebraMap ℝ[X] (RatFunc ℝ)
        ((circleIsotropyWeights hdim hσ.isNondegenerate
          (hμ.mpullback_smul_eq_self hσ.isClosed) p j : ℝ) • Polynomial.X)) ≠ 0 := by
  have hw := (discreteTopology_fixedPoints_iff_circleIsotropyWeights_ne_zero hdim
    hσ.isNondegenerate (hμ.mpullback_smul_eq_self hσ.isClosed)).mp hdisc p
  rw [Finset.prod_ne_zero_iff]
  intro j _
  rw [Polynomial.smul_eq_C_mul, map_mul, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
  exact mul_ne_zero
    ((map_ne_zero (RatFunc.C (K := ℝ))).mpr (Int.cast_ne_zero.mpr (hw j)))
    RatFunc.X_ne_zero

omit [CompactSpace M] [T2Space M] in
/-- Rewrites the Euler denominator product at `p` in `RatFunc ℝ` as
`RatFunc.C (∏ j, w_j(p)) * RatFunc.X ^ n`. -/
private lemma prod_circleIsotropyWeights_ratFunc_eq
    (hdim : Module.finrank ℝ E = 2 * n) (hσ : σ.IsSymplectic) (hμ : IsCircleMomentMap I σ μ)
    (p : MulAction.fixedPoints Circle M) :
    (∏ j : Fin n,
      algebraMap ℝ[X] (RatFunc ℝ)
        ((circleIsotropyWeights hdim hσ.isNondegenerate
          (hμ.mpullback_smul_eq_self hσ.isClosed) p j : ℝ) • Polynomial.X)) =
      RatFunc.C (∏ j : Fin n,
        (circleIsotropyWeights hdim hσ.isNondegenerate
          (hμ.mpullback_smul_eq_self hσ.isClosed) p j : ℝ)) *
        (RatFunc.X : RatFunc ℝ) ^ n := by
  simp_rw [Polynomial.smul_eq_C_mul, map_mul, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
  rw [Finset.prod_mul_distrib, ← map_prod, Finset.prod_const, Finset.card_fin]

/-- **Isolated Atiyah–Bott–Berline–Vergne localization (`finsum` form). (under standard Lean
  axioms)** On a compact
Hausdorff boundaryless $2n$-dimensional symplectic `Circle`-manifold with discrete fixed locus
$M^{S^1}$, for every $\alpha \in H^{\mathrm{even}}_{S^1,\mathrm{dR}}(M)$,
$$\int_{(M, o_\sigma)} \alpha
  = \sum_{p \in M^{S^1}} \frac{r_p(\alpha)}{\prod_{j=0}^{n-1} (w_j(p)\, X)}$$
in `RatFunc ℝ`. -/
theorem cartanFiberIntegralAlg_isolated
    (hdim : Module.finrank ℝ E = 2 * n) (hσ : σ.IsSymplectic) (hμ : IsCircleMomentMap I σ μ)
    (hdisc : DiscreteTopology (MulAction.fixedPoints Circle M))
    (α : CartanEvenEquivAlgebra I M) :
    algebraMap ℝ[X] (RatFunc ℝ)
        (cartanFiberIntegralAlg I M (hσ.isNondegenerate.volumeOrientation hdim) α) =
      ∑ᶠ p : MulAction.fixedPoints Circle M,
        algebraMap ℝ[X] (RatFunc ℝ) (cartanFixedPtRestrict I M p α) /
          ∏ j : Fin n,
            algebraMap ℝ[X] (RatFunc ℝ)
              ((circleIsotropyWeights hdim hσ.isNondegenerate
                (hμ.mpullback_smul_eq_self hσ.isClosed) p j : ℝ) • Polynomial.X) := by
  have : Finite (MulAction.fixedPoints Circle M) := finite_fixedPoints_of_discreteTopology I hdisc
  cases nonempty_fintype (MulAction.fixedPoints Circle M)
  rw [finsum_eq_sum_of_fintype]
  refine DirectSum.induction_on α ?_ (fun k a ↦ ?_) (fun x y hx hy ↦ ?_)
  · simp only [map_zero, zero_div, Finset.sum_const_zero]
  · by_cases hk : Even k
    · obtain ⟨m, hm⟩ := hk
      have hkm : k = 2 * m := by omega
      subst hkm
      have hrhs :
          (∑ p : MulAction.fixedPoints Circle M,
            algebraMap ℝ[X] (RatFunc ℝ)
              (cartanFixedPtRestrict I M p (DirectSum.of (CartanEvenPiece I M) (2 * m) a)) /
              ∏ j : Fin n,
                algebraMap ℝ[X] (RatFunc ℝ)
                  ((circleIsotropyWeights hdim hσ.isNondegenerate
                    (hμ.mpullback_smul_eq_self hσ.isClosed) p j : ℝ) • Polynomial.X)) =
            RatFunc.C
              (cartanFiberIntegral I M (hσ.isNondegenerate.volumeOrientation hdim) m a.1) *
              ((RatFunc.X : RatFunc ℝ) ^ m / (RatFunc.X : RatFunc ℝ) ^ n) := by
        simp_rw [cartanFixedPtRestrict_of_even, RatFunc.algebraMap_monomial,
          prod_circleIsotropyWeights_ratFunc_eq hdim hσ hμ, mul_div_mul_comm, ← map_div₀]
        rw [← Finset.sum_mul, ← map_sum,
          ← cartanFiberIntegral_isolated_fintype hdim hσ hμ m a.1]
      rw [hrhs]
      by_cases hle : n ≤ m
      · rw [cartanFiberIntegralAlg_of_ge I M _ hle a, RatFunc.algebraMap_monomial]
        congr 1
        rw [eq_div_iff (pow_ne_zero n RatFunc.X_ne_zero), ← pow_add, Nat.sub_add_cancel hle]
      · have hlt : m < n := Nat.lt_of_not_ge hle
        rw [cartanFiberIntegralAlg_of_lt I M _ hlt a,
          cartanFiberIntegral_eq_zero_of_lt I M _ hlt a.1, map_zero, map_zero, zero_mul]
    · have ha0 : a = 0 := Subtype.ext (by simpa [cartanEvenSubmodule_of_not_even I M hk] using a.2)
      rw [ha0, map_zero]
      simp only [map_zero, zero_div, Finset.sum_const_zero]
  · simp_rw [map_add, add_div]
    rw [Finset.sum_add_distrib, hx, hy]

/-- `Fintype` companion of `cartanFiberIntegralAlg_isolated` (discreteness of $M^{S^1}$ is
automatic when `[Fintype (MulAction.fixedPoints Circle M)]` and `[T2Space M]` hold). -/
theorem cartanFiberIntegralAlg_isolated_fintype
    [Fintype (MulAction.fixedPoints Circle M)]
    (hdim : Module.finrank ℝ E = 2 * n) (hσ : σ.IsSymplectic) (hμ : IsCircleMomentMap I σ μ)
    (α : CartanEvenEquivAlgebra I M) :
    algebraMap ℝ[X] (RatFunc ℝ)
        (cartanFiberIntegralAlg I M (hσ.isNondegenerate.volumeOrientation hdim) α) =
      ∑ p : MulAction.fixedPoints Circle M,
        algebraMap ℝ[X] (RatFunc ℝ) (cartanFixedPtRestrict I M p α) /
          ∏ j : Fin n,
            algebraMap ℝ[X] (RatFunc ℝ)
              ((circleIsotropyWeights hdim hσ.isNondegenerate
                (hμ.mpullback_smul_eq_self hσ.isClosed) p j : ℝ) • Polynomial.X) := by
  rw [cartanFiberIntegralAlg_isolated hdim hσ hμ inferInstance α, finsum_eq_sum_of_fintype]

end LocalizationFormula

end IsolatedLocalization

end TauCeti

end
