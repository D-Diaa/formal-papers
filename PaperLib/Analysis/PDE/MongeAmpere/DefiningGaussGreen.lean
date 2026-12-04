module

public import PaperLib.Analysis.LipschitzMaxwellRegularity.DomainGeometry.GaussGreen
public import PaperLib.Analysis.PDE.MongeAmpere.BoundaryRegularity

import PaperLib.Analysis.EllipticBoundarySystems.DomainRegularity
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Geometry.Manifold.PartitionOfUnity
import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.Sobolev.Trace.IntegrationByParts
import TauCeti.MeasureTheory.Function.AreaFormula.Graph
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Gauss--Green Divergence Theorem and Trace--Poincaré Inequalities on Defining-Function Domains

Establishes the classical $C^1$ Gauss--Green divergence theorem
(`MeasureTheory.IsGaussGreenBoundaryDomain`) for every bounded open domain
$\Omega \subseteq \mathbb{R}^n$ ($n \ge 1$) admitting a $C^2$ defining function $\rho$ on an open
neighborhood $W \supseteq \overline{\Omega}$ — in particular every uniformly convex $C^k$ domain
(`PaperLib.PDE.IsUniformlyConvexDomainOfClass`) — together with general divergence, Green
integration-by-parts, and explicit trace--Poincaré inequalities on arbitrary Gauss--Green domains.

## Main declarations

* `TauCeti.PDE.definingGaussGreenBundle`, `definingGaussGreenBundle_def`,
  `definingGaussGreenBundle_outwardNormal_eq_on_frontier`, and field accessors.
* `TauCeti.PDE.isGaussGreenBoundaryDomain_definingGaussGreenBundle`,
  `TauCeti.PDE.isGaussGreenBoundaryDomain_of_isUniformlyConvexDomainOfClass`.
* `TauCeti.PDE.integral_laplacian_eq_boundary_normal`,
  `TauCeti.PDE.integral_mul_fderivDivergence_add_inner_gradient`.
* `TauCeti.PDE.setIntegral_sq_le_trace_poincare`,
  `TauCeti.PDE.setIntegral_sq_le_of_eqOn_frontier_zero`,
  `TauCeti.PDE.setIntegral_sq_le_trace_poincare_of_approx`,
  `TauCeti.PDE.setIntegral_sq_le_trace_poincare_of_ae_tendsto`.
* `TauCeti.PDE.isGaussGreenBoundaryDomain_unitBall`: concrete unit-ball positive witness.
-/

public section

noncomputable section

open PaperLib.PDE (IsUniformlyConvexDomainOfClass isUniformlyConvexDomainOfClass_iff)
open Filter InnerProductSpace Laplacian MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Gradient Manifold NNReal RealInnerProductSpace

namespace TauCeti.PDE

/-! ### Section 1: Canonical defining-function Gauss--Green bundle -/

section Bundle

variable {n : ℕ}

/-- Canonical Gauss--Green boundary bundle attached to a domain `Ω ⊆ ℝⁿ` and a defining function
`ρ` on `W`, carrying Lebesgue volume on `Ω`, `(n - 1)`-dimensional Euclidean Hausdorff measure
restricted to `frontier Ω`, and outward normal `W.indicator (fun x ↦ ‖∇ ρ x‖⁻¹ • ∇ ρ x)`. -/
def definingGaussGreenBundle (Ω W : Set (EuclideanSpace ℝ (Fin n)))
    (ρ : EuclideanSpace ℝ (Fin n) → ℝ) : GaussGreenBundle n where
  interiorSet := Ω
  boundarySet := frontier Ω
  interiorMeasure := volume
  boundaryMeasure := (μHE[n - 1] : Measure (EuclideanSpace ℝ (Fin n))).restrict (frontier Ω)
  outwardNormal := W.indicator (fun x ↦ ‖∇ ρ x‖⁻¹ • ∇ ρ x)

/-- Definitional unfolding of `definingGaussGreenBundle`. -/
theorem definingGaussGreenBundle_def (Ω W : Set (EuclideanSpace ℝ (Fin n)))
    (ρ : EuclideanSpace ℝ (Fin n) → ℝ) :
    definingGaussGreenBundle Ω W ρ =
      ⟨Ω, frontier Ω, volume,
        (μHE[n - 1] : Measure (EuclideanSpace ℝ (Fin n))).restrict (frontier Ω),
        W.indicator (fun x ↦ ‖∇ ρ x‖⁻¹ • ∇ ρ x)⟩ := by rfl

@[simp, grind =] theorem definingGaussGreenBundle_interiorSet
    (Ω W : Set (EuclideanSpace ℝ (Fin n))) (ρ : EuclideanSpace ℝ (Fin n) → ℝ) :
    (definingGaussGreenBundle Ω W ρ).interiorSet = Ω := by rfl

@[simp, grind =] theorem definingGaussGreenBundle_boundarySet
    (Ω W : Set (EuclideanSpace ℝ (Fin n))) (ρ : EuclideanSpace ℝ (Fin n) → ℝ) :
    (definingGaussGreenBundle Ω W ρ).boundarySet = frontier Ω := by rfl

@[simp, grind =] theorem definingGaussGreenBundle_interiorMeasure
    (Ω W : Set (EuclideanSpace ℝ (Fin n))) (ρ : EuclideanSpace ℝ (Fin n) → ℝ) :
    (definingGaussGreenBundle Ω W ρ).interiorMeasure = volume := by rfl

@[simp, grind =] theorem definingGaussGreenBundle_boundaryMeasure
    (Ω W : Set (EuclideanSpace ℝ (Fin n))) (ρ : EuclideanSpace ℝ (Fin n) → ℝ) :
    (definingGaussGreenBundle Ω W ρ).boundaryMeasure =
      (μHE[n - 1] : Measure (EuclideanSpace ℝ (Fin n))).restrict (frontier Ω) := by rfl

@[simp, grind =] theorem definingGaussGreenBundle_outwardNormal
    (Ω W : Set (EuclideanSpace ℝ (Fin n))) (ρ : EuclideanSpace ℝ (Fin n) → ℝ) :
    (definingGaussGreenBundle Ω W ρ).outwardNormal =
      W.indicator (fun x ↦ ‖∇ ρ x‖⁻¹ • ∇ ρ x) := by rfl

/-- On `frontier Ω`, the outward normal of `definingGaussGreenBundle Ω W ρ` equals
`‖∇ ρ x‖⁻¹ • ∇ ρ x` whenever `closure Ω ⊆ W`. -/
theorem definingGaussGreenBundle_outwardNormal_eq_on_frontier
    {Ω W : Set (EuclideanSpace ℝ (Fin n))} {ρ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hcl : closure Ω ⊆ W) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ frontier Ω) :
    (definingGaussGreenBundle Ω W ρ).outwardNormal x = ‖∇ ρ x‖⁻¹ • ∇ ρ x := by
  rw [definingGaussGreenBundle_outwardNormal, indicator_of_mem (hcl (frontier_subset_closure hx))]

end Bundle

/-! ### Section 2: Split-coordinate calculus and local `C²` boundary graph charts -/

section SplitGeometry

private abbrev SplitSpace (n : ℕ) := WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1)))

private def splitFstCLM (n : ℕ) : SplitSpace n →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin (n - 1)))).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (EuclideanSpace ℝ (Fin (n - 1)))).toContinuousLinearMap

private def splitSndCLM (n : ℕ) : SplitSpace n →L[ℝ] EuclideanSpace ℝ (Fin (n - 1)) :=
  (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin (n - 1)))).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (EuclideanSpace ℝ (Fin (n - 1)))).toContinuousLinearMap

private def splitCyl (n : ℕ) (a b : ℝ) : Set (SplitSpace n) :=
  {z | |z.fst| < a ∧ z.snd ∈ ball 0 b}

private lemma isOpen_splitCyl (n : ℕ) (a b : ℝ) : IsOpen (splitCyl n a b) :=
  (isOpen_lt (continuous_abs.comp (splitFstCLM n).continuous) continuous_const).inter
    (isOpen_ball.preimage (splitSndCLM n).continuous)

private lemma hasFDerivAt_affineIsometryEquiv_symm {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (e : E ≃ᵃⁱ[ℝ] F) (z : F) :
    HasFDerivAt e.symm e.linearIsometryEquiv.symm.toContinuousLinearMap z := by
  have haff : ∀ w, e.symm w = e.linearIsometryEquiv.symm (w - e 0) := fun w ↦ by
    have h1 : e.symm w - e.symm (e 0) = e.symm.linearIsometryEquiv (w - e 0) :=
      (e.symm.map_vsub w (e 0)).symm
    rwa [e.symm_apply_apply, sub_zero] at h1
  exact ((e.linearIsometryEquiv.symm.toContinuousLinearMap.hasFDerivAt.comp z
    ((hasFDerivAt_id z).sub_const (e 0))).congr_fderiv
      (ContinuousLinearMap.comp_id _)).congr_of_eventuallyEq
      (Eventually.of_forall fun w ↦ by rw [haff w]; rfl)

private lemma contDiff_affineIsometryEquiv {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : WithTop ℕ∞} (e : E ≃ᵃⁱ[ℝ] F) : ContDiff ℝ k e := by
  rw [show (e : E → F) = fun x ↦ e.linearIsometryEquiv.toContinuousLinearMap (x - 0) + e 0 by
    ext x; exact eq_add_of_sub_eq (e.map_vsub x 0).symm]
  exact (e.linearIsometryEquiv.toContinuousLinearMap.contDiff.comp
    (contDiff_id.sub contDiff_const)).add contDiff_const

private def splitDiv {n : ℕ} (G : SplitSpace n → SplitSpace n) (z : SplitSpace n) : ℝ :=
  fderiv ℝ (fun w ↦ (G w).fst) z (WithLp.toLp 2 ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin (n - 1))))) +
    ∑ k : Fin (n - 1),
      fderiv ℝ (fun w ↦ (G w).snd k) z (WithLp.toLp 2 ((0 : ℝ), EuclideanSpace.single k 1))

private lemma splitDiv_eq_zero_of_notMem_tsupport {n : ℕ} {G : SplitSpace n → SplitSpace n}
    {w : SplitSpace n} (hw : w ∉ tsupport G) : splitDiv G w = 0 := by
  have hnt1 : w ∉ tsupport (fun u ↦ (G u).fst) := fun h ↦ hw <|
    closure_mono (Function.support_subset_iff.mpr fun _ hu h0 ↦ hu (by simp [h0])) h
  have hntk : ∀ k, w ∉ tsupport (fun u ↦ (G u).snd k) := fun k h ↦ hw <|
    closure_mono (Function.support_subset_iff.mpr fun _ hu h0 ↦ hu (by simp [h0])) h
  rw [splitDiv, fderiv_of_notMem_tsupport ℝ hnt1, zero_apply, zero_add]
  exact Finset.sum_eq_zero fun k _ ↦ by simp [fderiv_of_notMem_tsupport ℝ (hntk k)]

private lemma fderivDivergence_eq_trace {n : ℕ}
    {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hG : Differentiable ℝ G)
    (x : EuclideanSpace ℝ (Fin n)) :
    fderivDivergence G x =
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) (fderiv ℝ G x).toLinearMap := by
  rw [LinearMap.trace_eq_matrix_trace ℝ (EuclideanSpace.basisFun (Fin n) ℝ).toBasis,
    Matrix.trace, fderivDivergence_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.coe_toBasis_repr_apply]
  simp only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply,
    ContinuousLinearMap.coe_coe]
  let pj : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj j
  have hcomp : HasFDerivAt (fun y ↦ G y j) (pj.comp (fderiv ℝ G x)) x :=
    pj.hasFDerivAt.comp x (hG x).hasFDerivAt
  rw [hcomp.fderiv]; rfl

private lemma splitDiv_conj_eq_fderivDivergence {n : ℕ}
    (e_iso : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] SplitSpace n)
    {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hG : Differentiable ℝ G)
    (z : SplitSpace n) :
    splitDiv (fun w ↦ e_iso.linearIsometryEquiv (G (e_iso.symm w))) z =
      fderivDivergence G (e_iso.symm z) := by
  let b : Module.Basis (Option (Fin (n - 1))) ℝ (SplitSpace n) := Module.Basis.ofEquivFun
    { toFun := fun z o ↦ match o with | none => z.fst | some k => z.snd k
      invFun := fun f ↦ WithLp.toLp 2 (f none, WithLp.toLp 2 (fun k ↦ f (some k)))
      map_add' := fun _ _ ↦ by ext o; cases o <;> rfl
      map_smul' := fun _ _ ↦ by ext o; cases o <;> rfl
      left_inv := fun _ ↦ by apply WithLp.ofLp_injective; ext <;> rfl
      right_inv := fun _ ↦ by ext o; cases o <;> rfl }
  let Q := e_iso.linearIsometryEquiv
  let G_rot : SplitSpace n → SplitSpace n := fun w ↦ Q (G (e_iso.symm w))
  have hfd : ∀ w, HasFDerivAt G_rot (Q.toContinuousLinearMap.comp
      ((fderiv ℝ G (e_iso.symm w)).comp Q.symm.toContinuousLinearMap)) w := fun w ↦
    Q.toContinuousLinearMap.hasFDerivAt.comp w
      ((hG (e_iso.symm w)).hasFDerivAt.comp w (hasFDerivAt_affineIsometryEquiv_symm e_iso w))
  have htr : splitDiv G_rot z =
      LinearMap.trace ℝ (SplitSpace n) (fderiv ℝ G_rot z).toLinearMap := by
    rw [LinearMap.trace_eq_matrix_trace ℝ b, Matrix.trace, Fintype.sum_option, splitDiv]
    congr 1
    · rw [Matrix.diag_apply, LinearMap.toMatrix_apply, show b none = WithLp.toLp 2 ((1 : ℝ), 0) by
        apply WithLp.ofLp_injective; ext <;> simp [b]]
      have h1 : HasFDerivAt (fun w ↦ (G_rot w).fst) ((splitFstCLM n).comp (fderiv ℝ G_rot z)) z :=
        (splitFstCLM n).hasFDerivAt.comp z (hfd z).differentiableAt.hasFDerivAt
      rw [h1.fderiv]; rfl
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Matrix.diag_apply, LinearMap.toMatrix_apply,
        show b (some k) = WithLp.toLp 2 ((0 : ℝ), EuclideanSpace.single k 1) by
          apply WithLp.ofLp_injective; ext
          · simp [b]
          · rename_i j; by_cases hjk : j = k <;> simp [b, EuclideanSpace.single, hjk]]
      let pk : SplitSpace n →L[ℝ] ℝ := (EuclideanSpace.proj k).comp (splitSndCLM n)
      have hk : HasFDerivAt (fun w ↦ (G_rot w).snd k) (pk.comp (fderiv ℝ G_rot z)) z :=
        pk.hasFDerivAt.comp z (hfd z).differentiableAt.hasFDerivAt
      rw [hk.fderiv]; rfl
  rw [htr, (hfd z).fderiv, fderivDivergence_eq_trace hG]
  simpa [LinearEquiv.conj_apply, LinearMap.comp_assoc] using
    LinearMap.trace_conj' (f := (fderiv ℝ G (e_iso.symm z)).toLinearMap) Q.toLinearEquiv

private lemma continuousOn_gradient_of_contDiffOn2 {n : ℕ}
    {W : Set (EuclideanSpace ℝ (Fin n))} {ρ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hW : IsOpen W) (hρ : ContDiffOn ℝ 2 ρ W) : ContinuousOn (∇ ρ) W := by
  rw [show (∇ ρ) = fun x ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
      (fderiv ℝ ρ x) from by ext x; rfl]
  exact (InnerProductSpace.toDual ℝ _).symm.continuous.comp_continuousOn
    ((hρ.continuousOn_fderivWithin hW.uniqueDiffOn (by simp)).congr fun x hx ↦
      (fderivWithin_of_isOpen hW hx).symm)

private lemma exists_inward_normal_affineIsometry {n : ℕ} (hn : 0 < n)
    (x₀ g : EuclideanSpace ℝ (Fin n)) (hg : g ≠ 0) :
    ∃ e_iso : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] SplitSpace n,
      e_iso x₀ = 0 ∧
      e_iso.linearIsometryEquiv.symm
        (WithLp.toLp 2 ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin (n - 1))))) = -(‖g‖⁻¹ • g) := by
  let u : EuclideanSpace ℝ (Fin n) := -(‖g‖⁻¹ • g)
  let v : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ 1
  have hu : ‖u‖ = 1 := by
    rw [norm_neg, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hg)]
  have hv : ‖v‖ = 1 := by simp [v, PiLp.norm_single]
  have hR_ex : ∃ R : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n), R u = v := by
    by_cases huv : u = v
    · exact ⟨LinearIsometryEquiv.refl ℝ _, huv⟩
    let w := u - v; have hw0 : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr huv)
    let f : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
      LinearMap.id - (2 / ‖w‖ ^ 2) • (innerSL ℝ w).toLinearMap.smulRight w
    have hf : ∀ x, f x = x - ((2 / ‖w‖ ^ 2) * ⟪w, x⟫_ℝ) • w := fun x ↦ by simp [f, smul_smul]
    have hinv : Function.Involutive f := fun x ↦ by
      simp only [hf, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
      rw [show (2 / ‖w‖ ^ 2) * (⟪w, x⟫_ℝ - (2 / ‖w‖ ^ 2) * ⟪w, x⟫_ℝ * ‖w‖ ^ 2) =
        -((2 / ‖w‖ ^ 2) * ⟪w, x⟫_ℝ) by field_simp [hw0]; ring, neg_smul, sub_neg_eq_add,
        sub_add_cancel]
    have hnorm : ∀ x, ‖f x‖ = ‖x‖ := fun x ↦ by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), hf, norm_sub_sq_real, norm_smul, mul_pow,
        Real.norm_eq_abs, sq_abs, real_inner_smul_right, real_inner_comm x w]
      field_simp [hw0]; ring
    refine ⟨{ toLinearEquiv := LinearEquiv.ofInvolutive f hinv, norm_map' := hnorm }, ?_⟩
    change f u = v
    have hwu : 2 * ⟪w, u⟫_ℝ = ‖w‖ ^ 2 := by
      have h1 := norm_sub_sq_real u v
      have h2 : ⟪w, u⟫_ℝ = ‖u‖ ^ 2 - ⟪u, v⟫_ℝ := by
        simp only [w, inner_sub_left, real_inner_self_eq_norm_sq, real_inner_comm v u]
      rw [hu, hv] at h1; rw [hu] at h2; linarith
    rw [hf, show (2 / ‖w‖ ^ 2) * ⟪w, u⟫_ℝ = 1 by field_simp [hw0]; linarith, one_smul]; simp [w]
  obtain ⟨R, hR⟩ := hR_ex
  let Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] SplitSpace n := R.trans (euclideanSplitEquiv hn)
  let e_iso : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] SplitSpace n :=
    (AffineIsometryEquiv.vaddConst ℝ (-x₀)).trans Q.toAffineIsometryEquiv
  refine ⟨e_iso, by simp [e_iso], Q.injective ?_⟩
  change Q (Q.symm _) = Q u; rw [Q.apply_symm_apply]
  simp only [Q, LinearIsometryEquiv.trans_apply, hR]
  apply WithLp.ofLp_injective; ext
  · change 1 = (euclideanSplitEquiv hn v).fst
    rw [fst_euclideanSplitEquiv hn v, MeasureTheory.verticalCoord_apply_of_pos hn]; simp [v]
  · rename_i j; change 0 = (euclideanSplitEquiv hn v).snd j
    rw [snd_euclideanSplitEquiv hn v, MeasureTheory.tangentialCoord_apply]
    have hne : (⟨j.1, by omega⟩ : Fin n) ≠ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ := fun h ↦ by
      have := congrArg Fin.val h; dsimp at this; omega
    simp [v, EuclideanSpace.single, hne]

private lemma epigraph_and_frontier_of_strictAntiOn {n : ℕ}
    {Ω W : Set (EuclideanSpace ℝ (Fin n))} {ρ : EuclideanSpace ℝ (Fin n) → ℝ}
    {e_iso : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] SplitSpace n}
    {a b : ℝ} {φ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ}
    (hΩ : IsOpen Ω) (hsign : ∀ x ∈ W, x ∈ Ω ↔ ρ x < 0)
    (hcylW : ∀ z ∈ splitCyl n a b, e_iso.symm z ∈ W)
    (hφ_cd : ContDiffOn ℝ 2 φ (ball 0 b)) (hφ_lt : ∀ y ∈ ball 0 b, |φ y| < a)
    (hρ_graph : ∀ y ∈ ball 0 b, ρ (e_iso.symm (WithLp.toLp 2 (φ y, y))) = 0)
    (hstrict : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin (n - 1))) b,
      StrictAntiOn (fun t : ℝ ↦ ρ (e_iso.symm (WithLp.toLp 2 (t, y)))) (Ioo (-a) a)) :
    (∀ z ∈ splitCyl n a b, e_iso.symm z ∈ Ω ↔ φ z.snd < z.fst) ∧
      (∀ z ∈ splitCyl n a b, e_iso.symm z ∈ frontier Ω ↔ z.fst = φ z.snd) := by
  let E' := EuclideanSpace ℝ (Fin (n - 1))
  let e_prod := WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E'
  have hmem_epi : ∀ z ∈ splitCyl n a b, e_iso.symm z ∈ Ω ↔ φ z.snd < z.fst := by
    intro z hz; rw [hsign _ (hcylW z hz)]
    have htI := abs_lt.mp hz.1; have hφI := abs_lt.mp (hφ_lt z.snd hz.2)
    have h0 := hρ_graph z.snd hz.2; have hs := hstrict z.snd hz.2
    have htz : z = WithLp.toLp 2 (z.fst, z.snd) := rfl
    refine ⟨fun hlt ↦ by_contra fun hle ↦ ?_, fun hgt ↦ ?_⟩
    · push Not at hle
      rcases eq_or_lt_of_le hle with heq | hgt
      · rw [htz, heq, h0] at hlt; exact lt_irrefl 0 hlt
      · have h1 := hs htI hφI hgt; dsimp only at h1; rw [h0, ← htz] at h1; linarith
    · have h1 := hs hφI htI hgt; dsimp only at h1; rwa [h0, ← htz] at h1
  refine ⟨hmem_epi, fun z hz ↦ ⟨fun hfr_z ↦ ?_, fun heq ↦ ?_⟩⟩
  · have hnotΩ : e_iso.symm z ∉ Ω := by rw [hΩ.frontier_eq] at hfr_z; exact hfr_z.2
    have hle : z.fst ≤ φ z.snd := not_lt.mp fun h ↦ hnotΩ ((hmem_epi z hz).mpr h)
    by_contra hne; have hlt : z.fst < φ z.snd := lt_of_le_of_ne hle hne
    have hcont : ContinuousOn (fun w : SplitSpace n ↦ (w.fst, φ w.snd)) (splitCyl n a b) :=
      (splitFstCLM n).continuous.continuousOn.prodMk
        (hφ_cd.continuousOn.comp (splitSndCLM n).continuous.continuousOn fun _ hw ↦ hw.2)
    have hopen_lt := hcont.isOpen_inter_preimage (isOpen_splitCyl n a b)
      (isOpen_lt continuous_fst continuous_snd)
    obtain ⟨y, hy1, hyΩ⟩ := mem_closure_iff.mp (frontier_subset_closure hfr_z)
      (e_iso ⁻¹' {w | w ∈ splitCyl n a b ∧ w.fst < φ w.snd})
      (hopen_lt.preimage e_iso.continuous) (by simpa using ⟨hz, hlt⟩)
    exact not_lt_of_ge ((hmem_epi (e_iso y) hy1.1).mp (by simpa using hyΩ)).le hy1.2
  · rw [hΩ.frontier_eq]
    refine ⟨mem_closure_iff_seq_limit.mpr ?_,
      fun hxΩ ↦ (lt_irrefl (φ z.snd)) (heq ▸ (hmem_epi z hz).mp hxΩ)⟩
    have hgap : 0 < a - z.fst := by linarith [(abs_lt.mp hz.1).2]
    refine ⟨fun k ↦ e_iso.symm (WithLp.toLp 2 (z.fst + (a - z.fst) / (k + 2 : ℝ), z.snd)),
      fun k ↦ ?_, ?_⟩
    · have hk : (1 : ℝ) < (k + 2 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hstep : 0 < (a - z.fst) / (k + 2 : ℝ) ∧ (a - z.fst) / (k + 2 : ℝ) < a - z.fst :=
        ⟨div_pos hgap (by positivity), (div_lt_iff₀ (by positivity)).mpr (by nlinarith)⟩
      let z' : SplitSpace n := WithLp.toLp 2 (z.fst + (a - z.fst) / (k + 2 : ℝ), z.snd)
      have hz'_cyl : z' ∈ splitCyl n a b :=
        ⟨by simpa [z'] using abs_lt.mpr ⟨by linarith [(abs_lt.mp hz.1).1], by linarith⟩, hz.2⟩
      exact (hmem_epi z' hz'_cyl).mpr (by
        change φ z.snd < z.fst + (a - z.fst) / (k + 2 : ℝ)
        linarith [heq, hstep.1])
    · have h0 : Tendsto (fun k : ℕ ↦ (a - z.fst) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have htend : Tendsto (fun k : ℕ ↦ z.fst + (a - z.fst) / (k + 2 : ℝ)) atTop (𝓝 z.fst) := by
        simpa using tendsto_const_nhds.add h0
      exact (e_iso.symm.continuous.tendsto z).comp
        ((e_prod.symm.continuous.tendsto (z.fst, z.snd)).comp
          (htend.prodMk_nhds tendsto_const_nhds))

/-- Local `C²` boundary graph chart at `x₀ ∈ frontier Ω` via the `C²` inverse function theorem. -/
private lemma exists_boundary_graph_chart {n : ℕ} (hn : 0 < n)
    {Ω W : Set (EuclideanSpace ℝ (Fin n))} {ρ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΩ : IsOpen Ω) (hW : IsOpen W) (hcl : closure Ω ⊆ W) (hρ : ContDiffOn ℝ 2 ρ W)
    (hsign : ∀ x ∈ W, x ∈ Ω ↔ ρ x < 0) (hfr : ∀ x ∈ frontier Ω, ρ x = 0 ∧ ∇ ρ x ≠ 0)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ frontier Ω) :
    ∃ (e_iso : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] SplitSpace n)
      (a b : ℝ) (φ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ),
      0 < a ∧ 0 < b ∧ e_iso x₀ = 0 ∧ e_iso.symm '' splitCyl n a b ⊆ W ∧
      ContDiffOn ℝ 2 φ (ball 0 b) ∧ (∀ y ∈ ball 0 b, |φ y| < a) ∧
      (∀ y ∈ ball 0 b, ρ (e_iso.symm (WithLp.toLp 2 (φ y, y))) = 0) ∧
      (∀ z ∈ splitCyl n a b,
        ⟪∇ ρ (e_iso.symm z), e_iso.linearIsometryEquiv.symm
          (WithLp.toLp 2 ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin (n - 1)))))⟫_ℝ < 0) ∧
      (∀ z ∈ splitCyl n a b, e_iso.symm z ∈ Ω ↔ φ z.snd < z.fst) ∧
      (∀ z ∈ splitCyl n a b, e_iso.symm z ∈ frontier Ω ↔ z.fst = φ z.snd) := by
  let E' := EuclideanSpace ℝ (Fin (n - 1)); let g := ∇ ρ x₀
  have hg_pos : 0 < ‖g‖ := norm_pos_iff.mpr (hfr x₀ hx₀).2
  obtain ⟨e_iso, he0, he1⟩ := exists_inward_normal_affineIsometry hn x₀ g (hfr x₀ hx₀).2
  let Q := e_iso.linearIsometryEquiv; let e_prod := WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E'
  have he_symm0 : e_iso.symm 0 = x₀ := by rw [← he0, e_iso.symm_apply_apply]
  have hx₀W : x₀ ∈ W := hcl (frontier_subset_closure hx₀)
  let ψ : SplitSpace n → ℝ × E' := fun z ↦ (-(‖g‖⁻¹ * ρ (e_iso.symm z)), z.snd)
  have hψ_cd : ContDiffOn ℝ 2 ψ (e_iso.symm ⁻¹' W) :=
    ((contDiffOn_const.mul (hρ.comp (contDiff_affineIsometryEquiv e_iso.symm).contDiffOn
      (mapsTo_preimage _ W))).neg).prodMk (splitSndCLM n).contDiff.contDiffOn
  have hψ_at : ContDiffAt ℝ 2 ψ 0 :=
    hψ_cd.contDiffAt ((hW.preimage e_iso.symm.continuous).mem_nhds
      (by rwa [mem_preimage, he_symm0]))
  have hψ_fd : HasFDerivAt ψ e_prod.toContinuousLinearMap 0 := by
    have hρd := (hρ.contDiffAt (hW.mem_nhds hx₀W)).differentiableAt two_ne_zero
    have hρ_at : HasFDerivAt ρ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) g)
        (e_iso.symm 0) := he_symm0.symm ▸ hasGradientAt_iff_hasFDerivAt.mp hρd.hasGradientAt
    have h1 : HasFDerivAt (fun z : SplitSpace n ↦ -(‖g‖⁻¹ * ρ (e_iso.symm z)))
        (splitFstCLM n) 0 := by
      refine (((hρ_at.comp (0 : SplitSpace n)
        (hasFDerivAt_affineIsometryEquiv_symm e_iso 0)).const_mul ‖g‖⁻¹).neg).congr_fderiv
        (ContinuousLinearMap.ext fun v ↦ ?_)
      simp only [neg_apply, smul_apply, ContinuousLinearMap.comp_apply,
        InnerProductSpace.toDual_apply_apply, smul_eq_mul]
      change -(‖g‖⁻¹ * ⟪g, Q.symm v⟫_ℝ) = v.fst
      have hQv : ⟪-(‖g‖⁻¹ • g), Q.symm v⟫_ℝ = v.fst := by
        rw [← he1, ← Q.inner_map_map, Q.apply_symm_apply, WithLp.prod_inner_apply]; simp
      simpa [inner_neg_left, real_inner_smul_left] using hQv
    exact (h1.prodMk (splitSndCLM n).hasFDerivAt).congr_fderiv (ContinuousLinearMap.ext fun _ ↦ rfl)
  let loc := hψ_at.toOpenPartialHomeomorph ψ hψ_fd two_ne_zero
  have hψ0 : ψ 0 = (0, 0) := by ext <;> simp [ψ, he_symm0, (hfr x₀ hx₀).1]
  have hinv_ev : ∀ᶠ y in 𝓝 (ψ 0), ContDiffAt ℝ 2 loc.symm y :=
    (hψ_at.to_localInverse hψ_fd two_ne_zero).eventually (by simp)
  rw [hψ0] at hinv_ev
  obtain ⟨V₀, hV₀_sub, hV₀_open, h0_V₀⟩ := _root_.mem_nhds_iff.mp
    (Filter.inter_mem (loc.open_target.mem_nhds
      (hψ0 ▸ hψ_at.image_mem_toOpenPartialHomeomorph_target hψ_fd two_ne_zero)) hinv_ev)
  let φ : E' → ℝ := fun y ↦ (loc.symm (0, y)).fst
  have hφ0 : φ 0 = 0 := by
    simp [φ, show loc.symm (0, 0) = 0 by
      rw [← hψ0]; exact loc.left_inv (hψ_at.mem_toOpenPartialHomeomorph_source hψ_fd two_ne_zero)]
  have hcont_g : ContinuousOn (fun z : SplitSpace n ↦
      ⟪∇ ρ (e_iso.symm z), Q.symm (WithLp.toLp 2 ((1 : ℝ), (0 : E')))⟫_ℝ) (e_iso.symm ⁻¹' W) :=
    ((continuousOn_gradient_of_contDiffOn2 hW hρ).comp e_iso.symm.continuous.continuousOn
      (mapsTo_preimage _ W)).inner continuousOn_const
  have hU_open : IsOpen {z : SplitSpace n | e_iso.symm z ∈ W ∧
      ⟪∇ ρ (e_iso.symm z), Q.symm (WithLp.toLp 2 ((1 : ℝ), (0 : E')))⟫_ℝ < 0} :=
    hcont_g.isOpen_inter_preimage (hW.preimage e_iso.symm.continuous) isOpen_Iio
  have hg0_neg : ⟪∇ ρ (e_iso.symm 0), Q.symm (WithLp.toLp 2 ((1 : ℝ), (0 : E')))⟫_ℝ < 0 := by
    rw [he_symm0, he1, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    have : ‖g‖⁻¹ * ‖g‖ ^ 2 = ‖g‖ := by field_simp [hg_pos.ne']
    linarith
  obtain ⟨r₁, hr₁, hr₁_sub⟩ := Metric.isOpen_iff.mp hU_open 0 ⟨by rwa [he_symm0], hg0_neg⟩
  let a : ℝ := r₁ / 2; have ha : 0 < a := half_pos hr₁
  have hloc_cd : ContDiffOn ℝ 2 loc.symm V₀ := fun _ hp ↦ (hV₀_sub hp).2.contDiffWithinAt
  have hopen_y : IsOpen {y : E' | ((0 : ℝ), y) ∈ V₀ ∧ |φ y| < a} :=
    (continuous_abs.comp_continuousOn ((splitFstCLM n).continuous.comp_continuousOn
      (hloc_cd.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        fun _ hy ↦ hy))).isOpen_inter_preimage
      (hV₀_open.preimage (continuous_const.prodMk continuous_id)) isOpen_Iio
  obtain ⟨r₂, hr₂, hr₂_sub⟩ := Metric.isOpen_iff.mp hopen_y 0 ⟨h0_V₀, by simpa [hφ0] using ha⟩
  let b : ℝ := min (r₁ / 2) r₂; have hb : 0 < b := lt_min ha hr₂
  have hcyl_sub : ∀ z ∈ splitCyl n a b, e_iso.symm z ∈ W ∧
      ⟪∇ ρ (e_iso.symm z), Q.symm (WithLp.toLp 2 ((1 : ℝ), (0 : E')))⟫_ℝ < 0 := fun z hz ↦ by
    refine hr₁_sub (mem_ball_zero_iff.mpr ?_)
    have h1 : ‖z.fst‖ < r₁ / 2 := by simpa [Real.norm_eq_abs, a] using hz.1
    have h2 : ‖z.snd‖ < r₁ / 2 := lt_of_lt_of_le (mem_ball_zero_iff.mp hz.2) (min_le_left _ _)
    nlinarith [WithLp.prod_norm_sq_eq_of_L2 z, norm_nonneg z, norm_nonneg z.fst, norm_nonneg z.snd]
  have hy_sub : ∀ y ∈ ball (0 : E') b, ((0 : ℝ), y) ∈ V₀ ∧ |φ y| < a := fun y hy ↦
    hr₂_sub (Metric.ball_subset_ball (min_le_right _ _) hy)
  have hρ_graph : ∀ y ∈ ball (0 : E') b, ρ (e_iso.symm (WithLp.toLp 2 (φ y, y))) = 0 := by
    intro y hy
    have hψ_inv : ψ (loc.symm (0, y)) = (0, y) := loc.right_inv (hV₀_sub (hy_sub y hy).1).1
    have hsnd : (loc.symm (0, y)).snd = y := congrArg Prod.snd hψ_inv
    have hloc_eq : loc.symm (0, y) = WithLp.toLp 2 (φ y, y) :=
      WithLp.ofLp_injective 2 (Prod.ext rfl hsnd)
    have hfst0 : -(‖g‖⁻¹ * ρ (e_iso.symm (WithLp.toLp 2 (φ y, y)))) = 0 := by
      simpa [ψ, hloc_eq] using congrArg Prod.fst hψ_inv
    exact (mul_eq_zero.mp (neg_eq_zero.mp hfst0)).resolve_left (inv_ne_zero hg_pos.ne')
  have hφ_cd : ContDiffOn ℝ 2 φ (ball 0 b) :=
    (splitFstCLM n).contDiff.comp_contDiffOn
      (hloc_cd.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun y hy ↦ (hy_sub y hy).1)
  have hstrict : ∀ y ∈ ball (0 : E') b,
      StrictAntiOn (fun t : ℝ ↦ ρ (e_iso.symm (WithLp.toLp 2 (t, y)))) (Ioo (-a) a) := by
    intro y hy
    refine strictAntiOn_of_deriv_neg (convex_Ioo (-a) a) ?_ fun t ht ↦ ?_
    · refine hρ.continuousOn.comp (e_iso.symm.continuous.comp
        (e_prod.symm.continuous.comp
          (continuous_id.prodMk continuous_const))).continuousOn fun t ht ↦
          (hcyl_sub _ ⟨by simpa using abs_lt.mpr ht, by simpa using hy⟩).1
    · rw [interior_Ioo] at ht
      have htz : WithLp.toLp 2 (t, y) ∈ splitCyl n a b :=
        ⟨by simpa using abs_lt.mpr ht, by simpa using hy⟩
      have hρd := (hρ.contDiffAt (hW.mem_nhds (hcyl_sub _ htz).1)).differentiableAt two_ne_zero
      have hl : HasDerivAt (fun s : ℝ ↦ WithLp.toLp 2 (s, y))
          (WithLp.toLp 2 ((1 : ℝ), (0 : E'))) t :=
        e_prod.symm.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t y))
      have hline := (hasFDerivAt_affineIsometryEquiv_symm e_iso _).comp_hasDerivAt t hl
      have hcomp : HasDerivAt (fun s : ℝ ↦ ρ (e_iso.symm (WithLp.toLp 2 (s, y))))
          (fderiv ℝ ρ (e_iso.symm (WithLp.toLp 2 (t, y)))
            (Q.symm (WithLp.toLp 2 ((1 : ℝ), (0 : E'))))) t :=
        hρd.hasFDerivAt.comp_hasDerivAt t hline
      rw [hcomp.deriv]
      have hg_eq : fderiv ℝ ρ (e_iso.symm (WithLp.toLp 2 (t, y)))
          (Q.symm (WithLp.toLp 2 ((1 : ℝ), (0 : E')))) =
          ⟪∇ ρ (e_iso.symm (WithLp.toLp 2 (t, y))),
            Q.symm (WithLp.toLp 2 ((1 : ℝ), (0 : E')))⟫_ℝ := by
        rw [gradient, InnerProductSpace.toDual_symm_apply]
      rw [hg_eq]
      exact (hcyl_sub _ htz).2
  have ⟨hmem_epi, hmem_fr⟩ := epigraph_and_frontier_of_strictAntiOn hΩ hsign
    (fun z hz ↦ (hcyl_sub z hz).1) hφ_cd (fun y hy ↦ (hy_sub y hy).2) hρ_graph hstrict
  exact ⟨e_iso, a, b, φ, ha, hb, he0, fun _ ⟨z, hz, hx⟩ ↦ hx ▸ (hcyl_sub z hz).1, hφ_cd,
    fun y hy ↦ (hy_sub y hy).2, hρ_graph, fun z hz ↦ (hcyl_sub z hz).2, hmem_epi, hmem_fr⟩

end SplitGeometry

/-! ### Section 3: Shear divergence, boundary area formula, and global Gauss--Green theorem -/

section GlobalGaussGreen

private lemma integral_fderivDivergence_eq_zero_of_tsupport_subset {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hG : ContDiff ℝ 1 G) (hGc : HasCompactSupport G) (hsupp : tsupport G ⊆ Ω) :
    ∫ x in Ω, fderivDivergence G x = 0 := by
  have hzero : ∀ x ∉ Ω, fderivDivergence G x = 0 := fun x hx ↦ by
    rw [fderivDivergence_apply]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hntj : x ∉ tsupport (fun y ↦ G y j) := fun h ↦ hx <| hsupp <|
      closure_mono (Function.support_subset_iff.mpr fun _ hy h0 ↦ hy (by simp [h0])) h
    simp [fderiv_of_notMem_tsupport ℝ hntj]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
  simp_rw [fderivDivergence_apply]
  have hint : ∀ j : Fin n,
      Integrable (fun x ↦ fderiv ℝ (fun y ↦ G y j) x (EuclideanSpace.single j 1)) := fun j ↦ by
    let pj : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj j
    exact TauCeti.integrable_fderiv_apply_of_hasCompactSupport (pj.contDiff.comp hG)
      (hGc.comp_left (show (0 : EuclideanSpace ℝ (Fin n)) j = 0 by rfl)) (EuclideanSpace.single j 1)
  rw [integral_finsetSum _ fun j _ ↦ hint j]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  let pj : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj j
  exact TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport (pj.contDiff.comp hG)
    (hGc.comp_left (show (0 : EuclideanSpace ℝ (Fin n)) j = 0 by rfl)) (EuclideanSpace.single j 1)

private lemma shear_splitDiv_eq {n : ℕ}
    {φ_ext : EuclideanSpace ℝ (Fin (n - 1)) → ℝ} (hφ : ContDiff ℝ 2 φ_ext)
    {G_rot : SplitSpace n → SplitSpace n} (hG : ContDiff ℝ 1 G_rot) (z : SplitSpace n) :
    let E' := EuclideanSpace ℝ (Fin (n - 1))
    let S : SplitSpace n → SplitSpace n := fun w ↦ WithLp.toLp 2 (w.fst + φ_ext w.snd, w.snd)
    let h₁ : SplitSpace n → ℝ := fun w ↦ (G_rot (S w)).fst - fderiv ℝ φ_ext w.snd (G_rot (S w)).snd
    let h₂ : Fin (n - 1) → SplitSpace n → ℝ := fun k w ↦ (G_rot (S w)).snd k
    fderiv ℝ h₁ z (WithLp.toLp 2 ((1 : ℝ), (0 : E'))) +
      ∑ k : Fin (n - 1), fderiv ℝ (h₂ k) z (WithLp.toLp 2 ((0 : ℝ), EuclideanSpace.single k 1)) =
      splitDiv G_rot (S z) := by
  intro E' S h₁ h₂
  let e_prod := WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E'
  let e1 : SplitSpace n := WithLp.toLp 2 ((1 : ℝ), (0 : E'))
  have hG_diff : Differentiable ℝ G_rot := hG.differentiable one_ne_zero
  have hS_cd : ContDiff ℝ 2 S :=
    e_prod.symm.contDiff.comp
      (((splitFstCLM n).contDiff.add (hφ.comp (splitSndCLM n).contDiff)).prodMk
        (splitSndCLM n).contDiff)
  have hGS_cd : ContDiff ℝ 1 (G_rot ∘ S) := hG.comp (hS_cd.of_le (by simp))
  have hh1_cd : ContDiff ℝ 1 h₁ :=
    ((splitFstCLM n).contDiff.comp hGS_cd).sub
      (((hφ.fderiv_right (m := 1) (by norm_num)).comp (splitSndCLM n).contDiff).clm_apply
        ((splitSndCLM n).contDiff.comp hGS_cd))
  have hS_fd : HasFDerivAt S
      (e_prod.symm.toContinuousLinearMap.comp
        (((splitFstCLM n) + (fderiv ℝ φ_ext z.snd).comp (splitSndCLM n)).prod (splitSndCLM n))) z :=
    e_prod.symm.hasFDerivAt.comp z (((splitFstCLM n).hasFDerivAt.add
      (((hφ.differentiable two_ne_zero z.snd).hasFDerivAt).comp z
        (splitSndCLM n).hasFDerivAt)).prodMk (splitSndCLM n).hasFDerivAt)
  have hh1_e1 : fderiv ℝ h₁ z e1 =
      (fderiv ℝ G_rot (S z) e1).fst - fderiv ℝ φ_ext z.snd (fderiv ℝ G_rot (S z) e1).snd := by
    let L : SplitSpace n →L[ℝ] ℝ := splitFstCLM n - (fderiv ℝ φ_ext z.snd).comp (splitSndCLM n)
    have harg1 : HasDerivAt (fun t : ℝ ↦ WithLp.toLp 2 (t, z.snd)) e1 z.fst :=
      e_prod.symm.hasFDerivAt.comp_hasDerivAt z.fst
        ((hasDerivAt_id z.fst).prodMk (hasDerivAt_const z.fst z.snd))
    have harg2 : HasDerivAt (fun t : ℝ ↦ WithLp.toLp 2 (t + φ_ext z.snd, z.snd)) e1 z.fst :=
      e_prod.symm.hasFDerivAt.comp_hasDerivAt z.fst
        (((hasDerivAt_id z.fst).add_const (φ_ext z.snd)).prodMk (hasDerivAt_const z.fst z.snd))
    have hline : HasDerivAt (fun t : ℝ ↦ h₁ (WithLp.toLp 2 (t, z.snd)))
        (fderiv ℝ h₁ z e1) z.fst := by
      change HasDerivAt (h₁ ∘ fun t : ℝ ↦ WithLp.toLp 2 (t, z.snd)) _ _
      exact (hh1_cd.differentiable one_ne_zero z).hasFDerivAt.comp_hasDerivAt z.fst harg1
    have hcomp : HasDerivAt (fun t : ℝ ↦ L (G_rot (WithLp.toLp 2 (t + φ_ext z.snd, z.snd))))
        (L (fderiv ℝ G_rot (S z) e1)) z.fst := by
      change HasDerivAt (L ∘ (G_rot ∘ fun t : ℝ ↦ WithLp.toLp 2 (t + φ_ext z.snd, z.snd))) _ _
      exact L.hasFDerivAt.comp_hasDerivAt z.fst
        ((hG_diff (S z)).hasFDerivAt.comp_hasDerivAt z.fst harg2)
    exact hline.unique hcomp
  have hh2_ek : ∀ k : Fin (n - 1),
      fderiv ℝ (h₂ k) z (WithLp.toLp 2 ((0 : ℝ), EuclideanSpace.single k 1)) =
        fderiv ℝ φ_ext z.snd (EuclideanSpace.single k 1) * (fderiv ℝ G_rot (S z) e1).snd k +
          fderiv ℝ (fun w ↦ (G_rot w).snd k) (S z)
            (WithLp.toLp 2 ((0 : ℝ), EuclideanSpace.single k 1)) := fun k ↦ by
    let pk : SplitSpace n →L[ℝ] ℝ := (EuclideanSpace.proj k).comp (splitSndCLM n)
    have hpkG : HasFDerivAt (fun w ↦ (G_rot w).snd k) (pk.comp (fderiv ℝ G_rot (S z))) (S z) :=
      pk.hasFDerivAt.comp (S z) (hG_diff (S z)).hasFDerivAt
    have hcomp : HasFDerivAt (h₂ k)
        ((fderiv ℝ (fun w ↦ (G_rot w).snd k) (S z)).comp
          (e_prod.symm.toContinuousLinearMap.comp
            (((splitFstCLM n) + (fderiv ℝ φ_ext z.snd).comp (splitSndCLM n)).prod (splitSndCLM n))))
        z := hpkG.differentiableAt.hasFDerivAt.comp z hS_fd
    have hS_ek :
        (e_prod.symm.toContinuousLinearMap.comp
          (((splitFstCLM n) + (fderiv ℝ φ_ext z.snd).comp (splitSndCLM n)).prod (splitSndCLM n)))
          (WithLp.toLp 2 ((0 : ℝ), EuclideanSpace.single k 1)) =
        fderiv ℝ φ_ext z.snd (EuclideanSpace.single k 1) • e1 +
          WithLp.toLp 2 ((0 : ℝ), EuclideanSpace.single k 1) := by
      apply WithLp.ofLp_injective; ext <;> simp [e1, e_prod, splitFstCLM, splitSndCLM]
    rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, hS_ek, map_add, map_smul, smul_eq_mul]
    congr 1; rw [hpkG.fderiv]; rfl
  have hexpand : fderiv ℝ φ_ext z.snd (fderiv ℝ G_rot (S z) e1).snd =
      ∑ k : Fin (n - 1),
        fderiv ℝ φ_ext z.snd (EuclideanSpace.single k 1) * (fderiv ℝ G_rot (S z) e1).snd k := by
    let v : E' := (fderiv ℝ G_rot (S z) e1).snd
    have hv : v = ∑ k : Fin (n - 1), (v k) • EuclideanSpace.single k 1 := by
      ext j; simp [Finset.sum_apply, EuclideanSpace.single, Pi.single_apply]
    conv_lhs => rw [show (fderiv ℝ G_rot (S z) e1).snd = v from rfl, hv, map_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
  have hfst_eq : (fderiv ℝ G_rot (S z) e1).fst = fderiv ℝ (fun w ↦ (G_rot w).fst) (S z) e1 := by
    have hf1 : HasFDerivAt (fun w ↦ (G_rot w).fst)
        ((splitFstCLM n).comp (fderiv ℝ G_rot (S z))) (S z) :=
      (splitFstCLM n).hasFDerivAt.comp (S z) (hG_diff (S z)).hasFDerivAt
    rw [hf1.fderiv]; rfl
  rw [hh1_e1, hfst_eq, hexpand]; simp_rw [hh2_ek, Finset.sum_add_distrib]; rw [splitDiv]; ring

private lemma boundary_flux_density_eq {n : ℕ}
    {W : Set (EuclideanSpace ℝ (Fin n))} {ρ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hW : IsOpen W) (hρ : ContDiffOn ℝ 2 ρ W)
    {e_iso : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] SplitSpace n}
    {a b : ℝ} {φ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ}
    (hcylW : e_iso.symm '' splitCyl n a b ⊆ W) (hφ : ContDiffOn ℝ 2 φ (ball 0 b))
    (hφ_lt : ∀ y ∈ ball 0 b, |φ y| < a)
    (hρ_graph : ∀ y ∈ ball 0 b, ρ (e_iso.symm (WithLp.toLp 2 (φ y, y))) = 0)
    (hgrad_neg : ∀ z ∈ splitCyl n a b,
      ⟪∇ ρ (e_iso.symm z), e_iso.linearIsometryEquiv.symm
        (WithLp.toLp 2 ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin (n - 1)))))⟫_ℝ < 0)
    (G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {y : EuclideanSpace ℝ (Fin (n - 1))} (hy : y ∈ ball 0 b) :
    let z := WithLp.toLp 2 (φ y, y)
    let x := e_iso.symm z
    let G_rot := fun w ↦ e_iso.linearIsometryEquiv (G (e_iso.symm w))
    Real.sqrt (1 + ‖fderiv ℝ φ y‖ ^ 2) * ⟪G x, ‖∇ ρ x‖⁻¹ • ∇ ρ x⟫_ℝ =
      fderiv ℝ φ y (G_rot z).snd - (G_rot z).fst := by
  intro z x G_rot
  let E' := EuclideanSpace ℝ (Fin (n - 1)); let Q := e_iso.linearIsometryEquiv
  have hz_cyl : z ∈ splitCyl n a b := ⟨by simpa [z] using hφ_lt y hy, hy⟩
  have hxW : x ∈ W := hcylW ⟨z, hz_cyl, rfl⟩
  let ν : SplitSpace n := Q (∇ ρ x)
  have hν_orth : ∀ w : E', ν.fst * fderiv ℝ φ y w + ⟪ν.snd, w⟫_ℝ = 0 := fun w ↦ by
    have hρd := (hρ.contDiffAt (hW.mem_nhds hxW)).differentiableAt two_ne_zero
    have hφd := (hφ.contDiffAt (isOpen_ball.mem_nhds hy)).differentiableAt two_ne_zero
    have hcomp := (hasGradientAt_iff_hasFDerivAt.mp hρd.hasGradientAt).comp y
      ((hasFDerivAt_affineIsometryEquiv_symm e_iso z).comp y
        ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E').symm.hasFDerivAt.comp y
          (hφd.hasFDerivAt.prodMk (hasFDerivAt_id y))))
    have h0 : HasFDerivAt (fun u : E' ↦ ρ (e_iso.symm (WithLp.toLp 2 (φ u, u)))) 0 y :=
      (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) y).congr_of_eventuallyEq
        (eventuallyEq_of_mem (isOpen_ball.mem_nhds hy) hρ_graph)
    have heq := congrArg (fun L : E' →L[ℝ] ℝ ↦ L w) (hcomp.unique h0)
    simp only [ContinuousLinearMap.comp_apply, zero_apply,
      InnerProductSpace.toDual_apply_apply, ContinuousLinearMap.prod_apply] at heq
    have hinner : ⟪∇ ρ x, Q.symm (WithLp.toLp 2 (fderiv ℝ φ y w, w))⟫_ℝ =
        ⟪ν, WithLp.toLp 2 (fderiv ℝ φ y w, w)⟫_ℝ := by
      simpa [ν, Q.apply_symm_apply] using (Q.inner_map_map (∇ ρ x)
        (Q.symm (WithLp.toLp 2 (fderiv ℝ φ y w, w)))).symm
    change ⟪∇ ρ x, Q.symm (WithLp.toLp 2 (fderiv ℝ φ y w, w))⟫_ℝ = 0 at heq
    rw [hinner, WithLp.prod_inner_apply] at heq; simpa [mul_comm] using heq
  let c : ℝ := -ν.fst
  have hc_pos : 0 < c := by
    have h1 : ν.fst = ⟪∇ ρ x, Q.symm (WithLp.toLp 2 ((1 : ℝ), (0 : E')))⟫_ℝ := by
      simpa [ν, Q.apply_symm_apply, WithLp.prod_inner_apply] using
        Q.inner_map_map (∇ ρ x) (Q.symm (WithLp.toLp 2 ((1 : ℝ), (0 : E'))))
    linarith [h1 ▸ hgrad_neg z hz_cyl]
  have hν_snd : InnerProductSpace.toDual ℝ E' ν.snd = c • fderiv ℝ φ y := by
    ext w; simp only [InnerProductSpace.toDual_apply_apply, smul_apply, smul_eq_mul, c]
    linarith [hν_orth w]
  have hnorm_snd : ‖ν.snd‖ = c * ‖fderiv ℝ φ y‖ := by
    rw [← (InnerProductSpace.toDual ℝ E').norm_map ν.snd, hν_snd, norm_smul,
      Real.norm_of_nonneg hc_pos.le]
  have hnorm_grad : ‖∇ ρ x‖ = c * Real.sqrt (1 + ‖fderiv ℝ φ y‖ ^ 2) := by
    rw [show ‖∇ ρ x‖ = ‖ν‖ from (Q.norm_map _).symm]
    have hsq : ‖ν‖ ^ 2 = c ^ 2 * (1 + ‖fderiv ℝ φ y‖ ^ 2) := by
      rw [WithLp.prod_norm_sq_eq_of_L2 ν, hnorm_snd, Real.norm_eq_abs, sq_abs,
        show ν.fst = -c by simp [c]]; ring
    nlinarith [sq_nonneg (‖ν‖ - c * Real.sqrt (1 + ‖fderiv ℝ φ y‖ ^ 2)),
      Real.sq_sqrt (show (0 : ℝ) ≤ 1 + ‖fderiv ℝ φ y‖ ^ 2 by positivity), norm_nonneg ν,
      show 0 ≤ c * Real.sqrt (1 + ‖fderiv ℝ φ y‖ ^ 2) by positivity]
  have hinner_G : ⟪G x, ∇ ρ x⟫_ℝ = c * (fderiv ℝ φ y (G_rot z).snd - (G_rot z).fst) := by
    rw [(Q.inner_map_map (G x) (∇ ρ x)).symm]; change ⟪G_rot z, ν⟫_ℝ = _
    rw [WithLp.prod_inner_apply]
    have hsnd : ⟪(G_rot z).snd, ν.snd⟫_ℝ = c * fderiv ℝ φ y (G_rot z).snd := by
      rw [real_inner_comm]
      simpa [InnerProductSpace.toDual_apply_apply] using
        congrArg (fun L : E' →L[ℝ] ℝ ↦ L (G_rot z).snd) hν_snd
    change ν.fst * (G_rot z).fst + ⟪(G_rot z).snd, ν.snd⟫_ℝ = _
    rw [show ν.fst = -c by simp [c], hsnd]; ring
  rw [real_inner_smul_right, hinner_G, hnorm_grad]
  have hsq_pos : 0 < Real.sqrt (1 + ‖fderiv ℝ φ y‖ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  field_simp [hc_pos.ne', hsq_pos.ne']

private lemma integral_splitDiv_epigraph_eq {n : ℕ}
    {φ_ext : EuclideanSpace ℝ (Fin (n - 1)) → ℝ} (hφ : ContDiff ℝ 2 φ_ext)
    {G_rot : SplitSpace n → SplitSpace n}
    (hG : ContDiff ℝ 1 G_rot) (hGc : HasCompactSupport G_rot) :
    ∫ w in {w : SplitSpace n | φ_ext w.snd < w.fst}, splitDiv G_rot w =
      ∫ y : EuclideanSpace ℝ (Fin (n - 1)),
        (fderiv ℝ φ_ext y (G_rot (WithLp.toLp 2 (φ_ext y, y))).snd -
          (G_rot (WithLp.toLp 2 (φ_ext y, y))).fst) := by
  let E' := EuclideanSpace ℝ (Fin (n - 1))
  let e_prod := WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E'
  let S : SplitSpace n → SplitSpace n := fun w ↦ WithLp.toLp 2 (w.fst + φ_ext w.snd, w.snd)
  let S_inv : SplitSpace n → SplitSpace n := fun w ↦ WithLp.toLp 2 (w.fst - φ_ext w.snd, w.snd)
  have hS_cd : ContDiff ℝ 2 S :=
    e_prod.symm.contDiff.comp
      (((splitFstCLM n).contDiff.add (hφ.comp (splitSndCLM n).contDiff)).prodMk
        (splitSndCLM n).contDiff)
  have hS_inv_cont : Continuous S_inv :=
    e_prod.symm.continuous.comp
      (((splitFstCLM n).continuous.sub (hφ.continuous.comp (splitSndCLM n).continuous)).prodMk
        (splitSndCLM n).continuous)
  let hS_homeo : Homeomorph (SplitSpace n) (SplitSpace n) :=
    { toFun := S, invFun := S_inv
      left_inv := fun _ ↦ by apply WithLp.ofLp_injective; ext <;> simp [S, S_inv]
      right_inv := fun _ ↦ by apply WithLp.ofLp_injective; ext <;> simp [S, S_inv]
      continuous_toFun := hS_cd.continuous, continuous_invFun := hS_inv_cont }
  have hGS_cpt : HasCompactSupport (G_rot ∘ S) :=
    HasCompactSupport.of_support_subset_isCompact (hGc.image hS_inv_cont) fun w hw ↦
      ⟨S w, subset_tsupport G_rot hw, hS_homeo.left_inv w⟩
  have hsplit_cont : Continuous (splitDiv G_rot) :=
    ((((splitFstCLM n).contDiff.comp hG).continuous_fderiv one_ne_zero).clm_apply
      continuous_const).add (continuous_finsetSum _ fun k _ ↦
        ((((EuclideanSpace.proj k).comp (splitSndCLM n)).contDiff.comp hG).continuous_fderiv
          one_ne_zero).clm_apply continuous_const)
  have hsplit_int : Integrable (splitDiv G_rot) :=
    hsplit_cont.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hGc fun _ hw ↦
        by_contra fun hnt ↦ hw (splitDiv_eq_zero_of_notMem_tsupport hnt))
  have hS_tsupp : S ⁻¹' tsupport G_rot = tsupport (G_rot ∘ S) := by
    rw [tsupport, tsupport, Function.support_comp_eq_preimage]
    exact hS_homeo.preimage_closure (Function.support G_rot)
  have hsplitS_int : Integrable (fun z ↦ splitDiv G_rot (S z)) :=
    (hsplit_cont.comp hS_cd.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hGS_cpt fun _ hz ↦
        by_contra fun hnt ↦ hz (splitDiv_eq_zero_of_notMem_tsupport fun hm ↦ hnt (hS_tsupp ▸ hm)))
  have hshear : ∫ w in {w : SplitSpace n | φ_ext w.snd < w.fst}, splitDiv G_rot w =
      ∫ z in TauCeti.normalHalfSpace (E := E') 0, splitDiv G_rot (S z) := by
    have htoLp := WithLp.volume_preserving_toLp ℝ E'
    rw [← htoLp.setIntegral_preimage_emb (MeasurableEquiv.toLp 2 (ℝ × E')).measurableEmbedding,
      ← htoLp.setIntegral_preimage_emb (MeasurableEquiv.toLp 2 (ℝ × E')).measurableEmbedding]
    have h1m : MeasurableSet {p : ℝ × E' | φ_ext p.2 < p.1} :=
      (isOpen_lt (hφ.continuous.comp continuous_snd) continuous_fst).measurableSet
    have h2m : MeasurableSet {p : ℝ × E' | (0 : ℝ) < p.1} :=
      (isOpen_lt continuous_const continuous_fst).measurableSet
    have hint1 : Integrable (({p : ℝ × E' | φ_ext p.2 < p.1}).indicator
        (fun p ↦ splitDiv G_rot (WithLp.toLp 2 p))) :=
      ((htoLp.integrable_comp_emb (MeasurableEquiv.toLp 2 (ℝ × E')).measurableEmbedding).mpr
        hsplit_int).indicator h1m
    have hint2 : Integrable (({p : ℝ × E' | (0 : ℝ) < p.1}).indicator
        (fun p ↦ splitDiv G_rot (S (WithLp.toLp 2 p)))) :=
      ((htoLp.integrable_comp_emb (MeasurableEquiv.toLp 2 (ℝ × E')).measurableEmbedding).mpr
        hsplitS_int).indicator h2m
    have hpre1 : WithLp.toLp 2 ⁻¹' {w : SplitSpace n | φ_ext w.snd < w.fst} =
        {p : ℝ × E' | φ_ext p.2 < p.1} := rfl
    have hpre2 : WithLp.toLp 2 ⁻¹' (TauCeti.normalHalfSpace (E := E') 0 : Set (SplitSpace n)) =
        {p : ℝ × E' | (0 : ℝ) < p.1} := by
      ext p; exact TauCeti.mem_normalHalfSpace 0 (WithLp.toLp 2 p)
    rw [hpre1, hpre2, ← integral_indicator h1m, ← integral_indicator h2m, Measure.volume_eq_prod,
      integral_prod_symm _ hint1, integral_prod_symm _ hint2]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_); dsimp only
    rw [← integral_add_right_eq_self (fun t : ℝ ↦ ({p : ℝ × E' | φ_ext p.2 < p.1}).indicator
      (fun p ↦ splitDiv G_rot (WithLp.toLp 2 p)) (t, y)) (φ_ext y)]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    by_cases ht : (0 : ℝ) < t
    · simp [ht, show φ_ext y < t + φ_ext y by linarith, S]
    · simp [ht, show ¬ (φ_ext y < t + φ_ext y) by linarith]
  let h₁ : SplitSpace n → ℝ := fun w ↦ (G_rot (S w)).fst - fderiv ℝ φ_ext w.snd (G_rot (S w)).snd
  let h₂ : Fin (n - 1) → SplitSpace n → ℝ := fun k w ↦ (G_rot (S w)).snd k
  have hh₁_cd : ContDiff ℝ 1 h₁ :=
    ((splitFstCLM n).contDiff.comp (hG.comp (hS_cd.of_le (by simp)))).sub
      (((hφ.fderiv_right (m := 1) (by norm_num)).comp (splitSndCLM n).contDiff).clm_apply
        ((splitSndCLM n).contDiff.comp (hG.comp (hS_cd.of_le (by simp)))))
  have hh₂_cd : ∀ k, ContDiff ℝ 1 (h₂ k) := fun k ↦
    ((EuclideanSpace.proj k).comp (splitSndCLM n)).contDiff.comp (hG.comp (hS_cd.of_le (by simp)))
  have hh₁_cpt : HasCompactSupport h₁ :=
    HasCompactSupport.of_support_subset_isCompact hGS_cpt fun w hw ↦ by_contra fun hnt ↦ by
      have h0 : (G_rot ∘ S) w = 0 := image_eq_zero_of_notMem_tsupport hnt
      exact hw (by simp [h₁, show G_rot (S w) = 0 from h0])
  have hh₂_cpt : ∀ k, HasCompactSupport (h₂ k) := fun k ↦
    HasCompactSupport.of_support_subset_isCompact hGS_cpt fun w hw ↦ by_contra fun hnt ↦ by
      have h0 : (G_rot ∘ S) w = 0 := image_eq_zero_of_notMem_tsupport hnt
      exact hw (by simp [h₂, show G_rot (S w) = 0 from h0])
  have hshear_eq : ∀ z : SplitSpace n, splitDiv G_rot (S z) =
      fderiv ℝ h₁ z (WithLp.toLp 2 ((1 : ℝ), (0 : E'))) +
        ∑ k : Fin (n - 1),
          fderiv ℝ (h₂ k) z (WithLp.toLp 2 ((0 : ℝ), EuclideanSpace.single k 1)) :=
    fun z ↦ (shear_splitDiv_eq hφ hG z).symm
  rw [hshear]
  simp_rw [hshear_eq]
  have hi1 : IntegrableOn (fun z ↦ fderiv ℝ h₁ z (WithLp.toLp 2 ((1 : ℝ), (0 : E'))))
      (TauCeti.normalHalfSpace (E := E') 0 : Set (SplitSpace n)) volume :=
    (TauCeti.integrable_fderiv_apply_of_hasCompactSupport hh₁_cd hh₁_cpt
      (WithLp.toLp 2 ((1 : ℝ), (0 : E')))).integrableOn
  have hi2 : ∀ k : Fin (n - 1),
      IntegrableOn (fun z ↦ fderiv ℝ (h₂ k) z (WithLp.toLp 2 ((0 : ℝ), EuclideanSpace.single k 1)))
        (TauCeti.normalHalfSpace (E := E') 0 : Set (SplitSpace n)) volume := fun k ↦
    (TauCeti.integrable_fderiv_apply_of_hasCompactSupport (hh₂_cd k) (hh₂_cpt k)
      (WithLp.toLp 2 ((0 : ℝ), EuclideanSpace.single k 1))).integrableOn
  rw [integral_add hi1 (integrable_finsetSum _ fun k _ ↦ hi2 k),
    integral_finsetSum _ fun k _ ↦ hi2 k,
    TauCeti.setIntegral_normalHalfSpace_fderiv_apply hh₁_cd hh₁_cpt 0 _,
    Finset.sum_eq_zero fun k _ ↦ by
      rw [TauCeti.setIntegral_normalHalfSpace_fderiv_apply (hh₂_cd k) (hh₂_cpt k) 0 _]
      simp [WithLp.toLp_fst],
    add_zero]
  simp only [WithLp.toLp_fst, one_mul, ← integral_neg]
  exact integral_congr_ae (Eventually.of_forall fun y ↦ by
    simp only [h₁, S, WithLp.toLp_fst, WithLp.toLp_snd, zero_add]; ring)

private lemma integral_fderivDivergence_chart {n : ℕ}
    {Ω W : Set (EuclideanSpace ℝ (Fin n))} {ρ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΩ : IsOpen Ω) (hW : IsOpen W) (hρ : ContDiffOn ℝ 2 ρ W)
    {e_iso : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] SplitSpace n}
    {a b : ℝ} {φ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ}
    (hcylW : e_iso.symm '' splitCyl n a b ⊆ W) (hφ : ContDiffOn ℝ 2 φ (ball 0 b))
    (hφ_lt : ∀ y ∈ ball 0 b, |φ y| < a)
    (hρ_graph : ∀ y ∈ ball 0 b, ρ (e_iso.symm (WithLp.toLp 2 (φ y, y))) = 0)
    (hgrad_neg : ∀ z ∈ splitCyl n a b,
      ⟪∇ ρ (e_iso.symm z), e_iso.linearIsometryEquiv.symm
        (WithLp.toLp 2 ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin (n - 1)))))⟫_ℝ < 0)
    (hmem_epi : ∀ z ∈ splitCyl n a b, e_iso.symm z ∈ Ω ↔ φ z.snd < z.fst)
    (hmem_fr : ∀ z ∈ splitCyl n a b, e_iso.symm z ∈ frontier Ω ↔ z.fst = φ z.snd)
    {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hG : ContDiff ℝ 1 G) (hGc : HasCompactSupport G)
    (hsupp : tsupport G ⊆ e_iso.symm '' splitCyl n a b) :
    ∫ x in Ω, fderivDivergence G x =
      ∫ x in frontier Ω,
        ⟪G x, (definingGaussGreenBundle Ω W ρ).outwardNormal x⟫_ℝ
        ∂(definingGaussGreenBundle Ω W ρ).boundaryMeasure := by
  let E' := EuclideanSpace ℝ (Fin (n - 1)); let Q := e_iso.linearIsometryEquiv
  let G_rot : SplitSpace n → SplitSpace n := fun w ↦ Q (G (e_iso.symm w))
  have hG_rot_cd : ContDiff ℝ 1 G_rot :=
    Q.toContinuousLinearMap.contDiff.comp (hG.comp (contDiff_affineIsometryEquiv e_iso.symm))
  have hpre_tsupp : tsupport G_rot ⊆ e_iso.symm ⁻¹' tsupport G :=
    closure_minimal (fun _ hu ↦ subset_tsupport G fun h0 ↦ hu (by simp [G_rot, h0]))
      ((isClosed_tsupport G).preimage e_iso.symm.continuous)
  have hG_rot_tsupp : tsupport G_rot ⊆ splitCyl n a b := fun w hw ↦ by
    obtain ⟨z, hzc, hzw⟩ := hsupp (hpre_tsupp hw); rwa [← e_iso.symm.injective hzw]
  have hG_rot_cpt : HasCompactSupport G_rot :=
    (hGc.image e_iso.continuous).of_isClosed_subset (isClosed_tsupport G_rot) fun w hw ↦
      ⟨e_iso.symm w, hpre_tsupp hw, e_iso.apply_symm_apply w⟩
  let K_y : Set E' := (fun w : SplitSpace n ↦ w.snd) '' tsupport G_rot
  have hKy_sub : K_y ⊆ ball 0 b := by rintro y ⟨w, hw, rfl⟩; exact (hG_rot_tsupp hw).2
  obtain ⟨φ_ext, hφ_ext_cd, -, -, -, hφ_ext_eq⟩ :=
    hφ.exists_contDiff_eventuallyEq_on_isCompact (hG_rot_cpt.image (splitSndCLM n).continuous)
      isOpen_ball hKy_sub
  have hφ_ext_on : ∀ y ∈ K_y, φ_ext y = φ y ∧ fderiv ℝ φ_ext y = fderiv ℝ φ y := fun y hy ↦
    ⟨(hφ_ext_eq y hy).eq_of_nhds, (hφ_ext_eq y hy).fderiv_eq⟩
  have hlhs : ∫ x in Ω, fderivDivergence G x =
      ∫ y : E', (fderiv ℝ φ_ext y (G_rot (WithLp.toLp 2 (φ_ext y, y))).snd -
        (G_rot (WithLp.toLp 2 (φ_ext y, y))).fst) := by
    have hpre : e_iso.symm ⁻¹' Ω = e_iso '' Ω := by
      ext w; exact ⟨fun hw ↦ ⟨e_iso.symm w, hw, e_iso.apply_symm_apply w⟩,
        by rintro ⟨x, hx, rfl⟩; simpa using hx⟩
    have hlhs1 : ∫ x in Ω, fderivDivergence G x = ∫ w in e_iso '' Ω, splitDiv G_rot w := by
      rw [← hpre, ← e_iso.symm.measurePreserving.setIntegral_preimage_emb
        e_iso.symm.toHomeomorph.measurableEmbedding]
      exact setIntegral_congr_fun (hΩ.preimage e_iso.symm.continuous).measurableSet fun w _ ↦
        (splitDiv_conj_eq_fderivDivergence e_iso (hG.differentiable one_ne_zero) w).symm
    have hE_meas : MeasurableSet {w : SplitSpace n | φ_ext w.snd < w.fst} :=
      (isOpen_lt (hφ_ext_cd.continuous.comp (splitSndCLM n).continuous)
        (splitFstCLM n).continuous).measurableSet
    have hlhs2 : ∫ w in e_iso '' Ω, splitDiv G_rot w =
        ∫ w in {w : SplitSpace n | φ_ext w.snd < w.fst}, splitDiv G_rot w := by
      rw [← integral_indicator (hpre ▸ (hΩ.preimage e_iso.symm.continuous).measurableSet),
        ← integral_indicator hE_meas]
      refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
      by_cases hwt : w ∈ tsupport G_rot
      · have hiff : w ∈ e_iso '' Ω ↔ φ_ext w.snd < w.fst := by
          rw [← hpre, mem_preimage, hmem_epi w (hG_rot_tsupp hwt),
            (hφ_ext_on w.snd ⟨w, hwt, rfl⟩).1]
        by_cases hm : φ_ext w.snd < w.fst <;> simp [hm, hiff]
      · simp only [Set.indicator, splitDiv_eq_zero_of_notMem_tsupport hwt, ite_self]
    rw [hlhs1, hlhs2, integral_splitDiv_epigraph_eq hφ_ext_cd hG_rot_cd hG_rot_cpt]
  have hrhs : ∫ x in frontier Ω,
      ⟪G x, (definingGaussGreenBundle Ω W ρ).outwardNormal x⟫_ℝ
      ∂(definingGaussGreenBundle Ω W ρ).boundaryMeasure =
      ∫ y : E', (fderiv ℝ φ_ext y (G_rot (WithLp.toLp 2 (φ_ext y, y))).snd -
        (G_rot (WithLp.toLp 2 (φ_ext y, y))).fst) := by
    rw [definingGaussGreenBundle_boundaryMeasure, definingGaussGreenBundle_outwardNormal,
      Measure.restrict_restrict isClosed_frontier.measurableSet, inter_self]
    have hgraph_eq : e_iso.symm '' (TauCeti.normalGraphEmbedding φ '' ball (0 : E') b) =
        frontier Ω ∩ (e_iso.symm '' splitCyl n a b) := by
      ext x; constructor
      · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
        have hz : TauCeti.normalGraphEmbedding φ y ∈ splitCyl n a b :=
          ⟨by simpa [TauCeti.normalGraphEmbedding_fst] using hφ_lt y hy,
            by simpa [TauCeti.normalGraphEmbedding_snd] using hy⟩
        exact ⟨(hmem_fr _ hz).mpr (by
          simp [TauCeti.normalGraphEmbedding_fst, TauCeti.normalGraphEmbedding_snd]), ⟨_, hz, rfl⟩⟩
      · rintro ⟨hxfr, z, hzc, rfl⟩
        exact ⟨z, ⟨z.snd, hzc.2, WithLp.ofLp_injective 2 (Prod.ext
          (by simp [(hmem_fr z hzc).mp hxfr])
          (by simp))⟩, rfl⟩
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero isClosed_frontier.measurableSet
      (hgraph_eq ▸ inter_subset_left) fun x hx ↦ by
        simp [image_eq_zero_of_notMem_tsupport (fun hxt ↦ hx.2 (hgraph_eq ▸ ⟨hx.1, hsupp hxt⟩))]]
    have hpres_H := e_iso.symm.toIsometryEquiv.measurePreserving_euclideanHausdorffMeasure (n - 1)
    have hpre_graph : e_iso.symm.toIsometryEquiv ⁻¹'
        (e_iso.symm '' (TauCeti.normalGraphEmbedding φ '' ball (0 : E') b)) =
        TauCeti.normalGraphEmbedding φ '' ball (0 : E') b := by
      ext z; simp [e_iso.symm.injective.eq_iff]
    rw [← hpres_H.setIntegral_preimage_emb e_iso.symm.toHomeomorph.measurableEmbedding, hpre_graph]
    have harea :=
      TauCeti.integral_normalGraphEmbedding_image_eq_integral_sqrt_one_add_norm_fderiv_sq_smul
        (φ := φ) (s := ball (0 : E') b) isOpen_ball.measurableSet
        (fun y hy ↦ (hφ.contDiffAt (isOpen_ball.mem_nhds hy)).differentiableAt two_ne_zero)
        (fun z ↦ ⟪G (e_iso.symm.toIsometryEquiv z),
          W.indicator (fun u ↦ ‖∇ ρ u‖⁻¹ • ∇ ρ u) (e_iso.symm.toIsometryEquiv z)⟫_ℝ)
    rw [finrank_euclideanSpace_fin] at harea
    have hrhs_ball : ∫ y : E', (fderiv ℝ φ_ext y (G_rot (WithLp.toLp 2 (φ_ext y, y))).snd -
          (G_rot (WithLp.toLp 2 (φ_ext y, y))).fst) =
        ∫ y in ball (0 : E') b, (fderiv ℝ φ_ext y (G_rot (WithLp.toLp 2 (φ_ext y, y))).snd -
          (G_rot (WithLp.toLp 2 (φ_ext y, y))).fst) :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by
        simp [show G_rot (WithLp.toLp 2 (φ_ext y, y)) = 0 from
          image_eq_zero_of_notMem_tsupport fun hm ↦ hy (hKy_sub ⟨_, hm, rfl⟩)]).symm
    rw [harea, hrhs_ball]
    refine setIntegral_congr_fun isOpen_ball.measurableSet fun y hy ↦ ?_
    have hz_eq : TauCeti.normalGraphEmbedding φ y = WithLp.toLp 2 (φ y, y) :=
      WithLp.ofLp_injective 2 (Prod.ext (TauCeti.normalGraphEmbedding_fst φ y)
        (TauCeti.normalGraphEmbedding_snd φ y))
    have hxW : e_iso.symm (WithLp.toLp 2 (φ y, y)) ∈ W :=
      hcylW ⟨WithLp.toLp 2 (φ y, y), ⟨by simpa using hφ_lt y hy, hy⟩, rfl⟩
    simp only [AffineIsometryEquiv.coe_toIsometryEquiv, smul_eq_mul, hz_eq, indicator_of_mem hxW]
    rw [boundary_flux_density_eq hW hρ hcylW hφ hφ_lt hρ_graph hgrad_neg G hy]
    by_cases hyK : y ∈ K_y
    · rw [(hφ_ext_on y hyK).1, (hφ_ext_on y hyK).2]
    · have h0a : e_iso.linearIsometryEquiv (G (e_iso.symm (WithLp.toLp 2 (φ y, y)))) = 0 :=
        image_eq_zero_of_notMem_tsupport (f := G_rot) fun hm ↦ hyK ⟨_, hm, rfl⟩
      have h0b : G_rot (WithLp.toLp 2 (φ_ext y, y)) = 0 :=
        image_eq_zero_of_notMem_tsupport fun hm ↦ hyK ⟨_, hm, rfl⟩
      simp [h0a, h0b]
  rw [hlhs, hrhs]

private lemma euclideanHausdorffMeasure_frontier_inter_cyl_lt_top {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {e_iso : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] SplitSpace n}
    {a b : ℝ} {φ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ}
    (hb : 0 < b) (hφ : ContDiffOn ℝ 2 φ (ball 0 b))
    (hfr : ∀ z ∈ splitCyl n a b, e_iso.symm z ∈ frontier Ω ↔ z.fst = φ z.snd) :
    (μHE[n - 1] : Measure (EuclideanSpace ℝ (Fin n)))
      (frontier Ω ∩ e_iso.symm '' splitCyl n a (b / 2)) < ⊤ := by
  let E' := EuclideanSpace ℝ (Fin (n - 1))
  have hcb_sub : closedBall (0 : E') (b / 2) ⊆ ball (0 : E') b :=
    Metric.closedBall_subset_ball (half_lt_self hb)
  have hpiece_sub : frontier Ω ∩ e_iso.symm '' splitCyl n a (b / 2) ⊆
      e_iso.symm '' (TauCeti.normalGraphEmbedding φ '' closedBall (0 : E') (b / 2)) := by
    rintro x ⟨hxfr, z, hz, rfl⟩
    have heq := (hfr z ⟨hz.1, Metric.ball_subset_ball (by linarith) hz.2⟩).mp hxfr
    exact ⟨z, ⟨z.snd, Metric.ball_subset_closedBall hz.2, WithLp.ofLp_injective 2 (Prod.ext
      (by simp [heq])
      (by simp))⟩, rfl⟩
  refine lt_of_le_of_lt (measure_mono hpiece_sub) ?_
  rw [e_iso.symm.isometry.euclideanHausdorffMeasure_image]
  have hgr :=
    euclideanHausdorffMeasure_normalGraphEmbedding_image_eq_lintegral_sqrt_one_add_norm_fderiv_sq
      isClosed_closedBall.measurableSet fun y hy ↦
        (hφ.contDiffAt (isOpen_ball.mem_nhds (hcb_sub hy))).differentiableAt two_ne_zero
  rw [finrank_euclideanSpace_fin] at hgr; rw [hgr]
  have hdf : ContinuousOn (fderiv ℝ φ) (ball 0 b) :=
    (hφ.continuousOn_fderivWithin isOpen_ball.uniqueDiffOn (by simp)).congr fun y hy ↦
      (fderivWithin_of_isOpen isOpen_ball hy).symm
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : E') (b / 2)).exists_bound_of_continuousOn
    ((continuousOn_const.add ((hdf.mono hcb_sub).norm.pow 2)).sqrt)
  calc ∫⁻ y in closedBall (0 : E') (b / 2),
          ENNReal.ofReal (Real.sqrt (1 + ‖fderiv ℝ φ y‖ ^ 2))
      ≤ ∫⁻ _ in closedBall (0 : E') (b / 2), ENNReal.ofReal M :=
        setLIntegral_mono' isClosed_closedBall.measurableSet fun y hy ↦
          ENNReal.ofReal_le_ofReal (le_trans (le_abs_self _)
            (by simpa [Real.norm_eq_abs] using hM y hy))
    _ = ENNReal.ofReal M * volume (closedBall (0 : E') (b / 2)) := setLIntegral_const _ _
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_closedBall_lt_top

/-- **Gauss--Green divergence theorem for bounded `C²` defining-function domains**: any bounded
open set `Ω ⊆ ℝⁿ` (`n ≥ 1`) with a `C²` defining function `ρ` on an open neighborhood
`W ⊇ closure Ω` satisfies `IsGaussGreenBoundaryDomain Ω (definingGaussGreenBundle Ω W ρ)`. -/
theorem isGaussGreenBoundaryDomain_definingGaussGreenBundle {n : ℕ} (hn : 0 < n)
    {Ω W : Set (EuclideanSpace ℝ (Fin n))} {ρ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hW : IsOpen W) (hcl : closure Ω ⊆ W)
    (hρ : ContDiffOn ℝ 2 ρ W) (hsign : ∀ x ∈ W, x ∈ Ω ↔ ρ x < 0)
    (hfr : ∀ x ∈ frontier Ω, ρ x = 0 ∧ ∇ ρ x ≠ 0) :
    IsGaussGreenBoundaryDomain Ω (definingGaussGreenBundle Ω W ρ) := by
  let D := definingGaussGreenBundle Ω W ρ
  have hcompl : D.boundaryMeasure (frontier Ω)ᶜ = 0 := by
    rw [definingGaussGreenBundle_boundaryMeasure,
      Measure.restrict_apply isClosed_frontier.isOpen_compl.measurableSet, compl_inter_self,
      measure_empty]
  have hmeas_ν : Measurable D.outwardNormal := by
    have hg_meas : Measurable (W.indicator (∇ ρ)) := by
      classical
      rw [show W.indicator (∇ ρ) = W.piecewise (∇ ρ) 0 by ext x; by_cases hx : x ∈ W <;> simp [hx]]
      exact (continuousOn_gradient_of_contDiffOn2 hW hρ).measurable_piecewise continuousOn_const
        hW.measurableSet
    rw [show D.outwardNormal = fun x ↦ ‖W.indicator (∇ ρ) x‖⁻¹ • W.indicator (∇ ρ) x by
      ext x; by_cases hx : x ∈ W <;> simp [D, hx]]
    exact (hg_meas.norm.inv).smul hg_meas
  have hν_unit : ∀ x ∈ frontier Ω, ‖D.outwardNormal x‖ = 1 := fun x hx ↦ by
    rw [definingGaussGreenBundle_outwardNormal_eq_on_frontier hcl hx, norm_smul, norm_inv,
      norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hfr x hx).2)]
  have hfr_cpt : IsCompact (frontier Ω) :=
    hΩb.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  choose e_fn a_fn b_fn φ_fn ha_fn hb_fn he0_fn hcylW_fn hφ_fn hφ_lt_fn hρ_g_fn hgn_fn
    hepi_fn hfr_fn using fun x : frontier Ω ↦
      exists_boundary_graph_chart hn hΩ hW hcl hρ hsign hfr x.2
  let U_bd : frontier Ω → Set (EuclideanSpace ℝ (Fin n)) :=
    fun x ↦ (e_fn x).symm '' splitCyl n (a_fn x) (b_fn x / 2)
  have hU_bd_open : ∀ x : frontier Ω, IsOpen (U_bd x) := fun x ↦ by
    rw [show U_bd x = e_fn x ⁻¹' splitCyl n (a_fn x) (b_fn x / 2) by
      ext y; simp [U_bd, (e_fn x).symm_apply_eq]]
    exact (isOpen_splitCyl n (a_fn x) (b_fn x / 2)).preimage (e_fn x).continuous
  obtain ⟨s, hs_cover⟩ := hfr_cpt.elim_finite_subcover U_bd hU_bd_open fun x hx ↦
    mem_iUnion.mpr ⟨⟨x, hx⟩, ⟨0, ⟨by simpa using ha_fn ⟨x, hx⟩,
      mem_ball_zero_iff.mpr (by simpa using half_pos (hb_fn ⟨x, hx⟩))⟩, by
        rw [← he0_fn ⟨x, hx⟩, (e_fn ⟨x, hx⟩).symm_apply_apply]⟩⟩
  have hfin_bd : IsFiniteMeasure D.boundaryMeasure := by
    refine ⟨?_⟩; rw [definingGaussGreenBundle_boundaryMeasure, Measure.restrict_apply_univ]
    have hsub : frontier Ω ⊆ ⋃ i ∈ s, frontier Ω ∩ U_bd i := fun x hx ↦ by
      obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (hs_cover hx); exact mem_iUnion₂.mpr ⟨i, hi, hx, hxi⟩
    exact lt_of_le_of_lt ((measure_mono hsub).trans (measure_biUnion_finset_le _ _))
      (ENNReal.sum_lt_top.mpr fun i _ ↦
        euclideanHausdorffMeasure_frontier_inter_cyl_lt_top (hb_fn i) (hφ_fn i) (hfr_fn i))
  let U_cov : Option s → Set (EuclideanSpace ℝ (Fin n)) :=
    fun o ↦ match o with | none => Ω | some i => U_bd i.1
  have hU_cov_open : ∀ o : Option s, IsOpen (U_cov o) := fun o ↦ by
    cases o with | none => exact hΩ | some i => exact hU_bd_open i.1
  have hcl_cover : closure Ω ⊆ ⋃ o : Option s, U_cov o := fun x hx ↦ by
    by_cases hxΩ : x ∈ Ω
    · exact mem_iUnion.mpr ⟨none, hxΩ⟩
    · obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (hs_cover (by rw [hΩ.frontier_eq]; exact ⟨hx, hxΩ⟩))
      exact mem_iUnion.mpr ⟨some ⟨i, hi⟩, hxi⟩
  obtain ⟨χ, hχ_sub⟩ := SmoothPartitionOfUnity.exists_isSubordinate
    𝓘(ℝ, EuclideanSpace ℝ (Fin n)) isClosed_closure U_cov hU_cov_open hcl_cover
  obtain ⟨ψ, hψ_cd, hψ_cpt, -, -, hψ_ev⟩ :=
    (contDiffOn_const (c := (1 : ℝ)) (n := (1 : WithTop ℕ∞))
      (s := (univ : Set _))).exists_contDiff_eventuallyEq_on_isCompact
      hΩb.isCompact_closure isOpen_univ (subset_univ _)
  have hψ_one : ∀ x ∈ closure Ω, ψ x = 1 := fun x hx ↦ (hψ_ev x hx).eq_of_nhds
  refine isGaussGreenBoundaryDomain_iff.mpr
    ⟨rfl, rfl, rfl, hfin_bd, hcompl, hmeas_ν, hν_unit, fun F hF ↦ ?_⟩
  have hdiv_int : ∀ H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
      ContDiff ℝ 1 H → IntegrableOn (fderivDivergence H) Ω volume := fun H hH ↦ by
    have hc : Continuous (fderivDivergence H) := by
      rw [fderivDivergence_def]
      exact continuous_finsetSum _ fun j _ ↦
        (((EuclideanSpace.proj j).contDiff.comp hH).continuous_fderiv one_ne_zero).clm_apply
          continuous_const
    exact (hc.continuousOn.integrableOn_compact hΩb.isCompact_closure).mono_set subset_closure
  have hflux_int : ∀ H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
      ContDiff ℝ 1 H →
      IntegrableOn (fun x ↦ ⟪H x, D.outwardNormal x⟫_ℝ) (frontier Ω) D.boundaryMeasure := by
    intro H hH
    obtain ⟨M, hM⟩ := hΩb.isCompact_closure.exists_bound_of_continuousOn hH.continuous.continuousOn
    refine Integrable.integrableOn (Integrable.of_bound
      ((continuous_inner.measurable.comp
        (hH.continuous.measurable.prodMk hmeas_ν)).aestronglyMeasurable) (max M 0) ?_)
    filter_upwards [ae_restrict_mem isClosed_frontier.measurableSet] with x hx
    exact ((norm_inner_le_norm _ _).trans_eq (by rw [hν_unit x hx, mul_one])).trans
      ((hM x (frontier_subset_closure hx)).trans (le_max_left _ _))
  refine ⟨hdiv_int F hF, hflux_int F hF, ?_⟩
  let G : Option s → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun o x ↦ (ψ x * χ o x) • F x
  have hG_cd : ∀ o, ContDiff ℝ 1 (G o) := fun o ↦
    ((hψ_cd.of_le (by simp)).mul ((χ o).contMDiff.contDiff.of_le (by simp))).smul hF
  have hG_cpt : ∀ o, HasCompactSupport (G o) := fun o ↦ (hψ_cpt.mul_right).smul_right
  have hG_supp : ∀ o, tsupport (G o) ⊆ U_cov o := fun o ↦
    (closure_mono (Function.support_subset_iff.mpr fun _ hx h0 ↦ hx (by simp [G, h0]))).trans
      (hχ_sub o)
  have hsum_F : ∀ x ∈ closure Ω, ∑ o : Option s, G o x = F x := fun x hx ↦ by
    have hsum1 : ∑ o : Option s, χ o x = 1 := by
      have h := χ.sum_eq_one hx; rwa [finsum_eq_sum_of_fintype] at h
    simp only [G, ← Finset.sum_smul, ← Finset.mul_sum, hsum1, hψ_one x hx, mul_one, one_smul]
  have hsum_div : ∀ x ∈ Ω, fderivDivergence F x = ∑ o : Option s, fderivDivergence (G o) x := by
    intro x hx
    have hev : (fun y ↦ ∑ o : Option s, G o y) =ᶠ[𝓝 x] F :=
      eventuallyEq_of_mem (hΩ.mem_nhds hx) fun y hy ↦ hsum_F y (subset_closure hy)
    rw [fderivDivergence_eq_trace (hF.differentiable one_ne_zero) x, ← hev.fderiv_eq,
      fderiv_fun_sum fun o _ ↦ (hG_cd o).differentiable one_ne_zero x]
    simp_rw [fun o ↦ fderivDivergence_eq_trace ((hG_cd o).differentiable one_ne_zero) x]
    simp [map_sum]
  have hpiece : ∀ o : Option s,
      ∫ x in Ω, fderivDivergence (G o) x =
        ∫ x in frontier Ω, ⟪G o x, D.outwardNormal x⟫_ℝ ∂D.boundaryMeasure := fun o ↦ by
    cases o with
    | none =>
      rw [integral_fderivDivergence_eq_zero_of_tsupport_subset (hG_cd none) (hG_cpt none)
        (hG_supp none)]
      exact (setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by
        have hx' : x ∉ Ω := by rw [hΩ.frontier_eq] at hx; exact hx.2
        have h0 : G none x = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hx' (hG_supp none h)
        simp [h0]).symm
    | some i =>
      refine integral_fderivDivergence_chart hΩ hW hρ (hcylW_fn i.1) (hφ_fn i.1) (hφ_lt_fn i.1)
        (hρ_g_fn i.1) (hgn_fn i.1) (hepi_fn i.1) (hfr_fn i.1) (hG_cd (some i)) (hG_cpt (some i))
        ((hG_supp (some i)).trans (image_mono fun z hz ↦
          ⟨hz.1, Metric.ball_subset_ball (by linarith [hb_fn i.1]) hz.2⟩))
  calc ∫ x in Ω, fderivDivergence F x
      = ∫ x in Ω, ∑ o : Option s, fderivDivergence (G o) x :=
        setIntegral_congr_fun hΩ.measurableSet hsum_div
    _ = ∑ o : Option s, ∫ x in Ω, fderivDivergence (G o) x :=
        integral_finsetSum _ fun o _ ↦ hdiv_int (G o) (hG_cd o)
    _ = ∑ o : Option s, ∫ x in frontier Ω, ⟪G o x, D.outwardNormal x⟫_ℝ ∂D.boundaryMeasure :=
        Finset.sum_congr rfl fun o _ ↦ hpiece o
    _ = ∫ x in frontier Ω, ∑ o : Option s, ⟪G o x, D.outwardNormal x⟫_ℝ ∂D.boundaryMeasure :=
        (integral_finsetSum _ fun o _ ↦ hflux_int (G o) (hG_cd o)).symm
    _ = ∫ x in frontier Ω, ⟪F x, D.outwardNormal x⟫_ℝ ∂D.boundaryMeasure :=
        setIntegral_congr_fun isClosed_frontier.measurableSet fun x hx ↦ by
          rw [← sum_inner, hsum_F x (frontier_subset_closure hx)]

/-- Every uniformly convex `C^k` domain admits a Gauss--Green boundary bundle satisfying
`IsGaussGreenBoundaryDomain Ω D`. -/
theorem isGaussGreenBoundaryDomain_of_isUniformlyConvexDomainOfClass {n : ℕ} {k : WithTop ℕ∞}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsUniformlyConvexDomainOfClass k Ω) :
    ∃ D : GaussGreenBundle n, IsGaussGreenBoundaryDomain Ω D := by
  obtain ⟨hn, hopen, hbdd, -, -, W, ρ, -, hW, hcl, hρ2, -, -, hsign, hfr, -⟩ :=
    (isUniformlyConvexDomainOfClass_iff k Ω).mp hΩ
  exact ⟨definingGaussGreenBundle Ω W ρ,
    isGaussGreenBoundaryDomain_definingGaussGreenBundle hn hopen hbdd hW hcl hρ2 hsign hfr⟩

end GlobalGaussGreen

/-! ### Section 4: Divergence, Green integration-by-parts, and trace--Poincaré corollaries -/

section Corollaries

variable {n : ℕ}

private lemma fderivDivergence_gradient_eq_laplacian
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiff ℝ 2 u) (x : EuclideanSpace ℝ (Fin n)) :
    fderivDivergence (∇ u) x = Δ u x := by
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin n) ℝ)
    ((hu.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero x), fderivDivergence_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hb : EuclideanSpace.basisFun (Fin n) ℝ j = EuclideanSpace.single j (1 : ℝ) := by
    ext k; simp [EuclideanSpace.basisFun_apply, PiLp.single_apply]
  have hfun : (fun y ↦ ∇ u y j) = fun y ↦ fderiv ℝ u y (EuclideanSpace.single j 1) := by
    ext y
    have hproj : ⟪∇ u y, EuclideanSpace.single j (1 : ℝ)⟫_ℝ = ∇ u y j := by
      rw [EuclideanSpace.inner_single_right]; simp
    rw [← hproj, gradient, InnerProductSpace.toDual_symm_apply]
  rw [hb, hfun]

/-- **Green's divergence theorem for the Laplacian**: on any Gauss--Green domain `Ω` with bundle
`D`, every globally `C²` function `u : ℝⁿ → ℝ` satisfies
`∫ x in Ω, Δ u x = ∫ y in frontier Ω, ⟪∇ u y, D.outwardNormal y⟫_ℝ ∂D.boundaryMeasure`. -/
theorem integral_laplacian_eq_boundary_normal
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {D : GaussGreenBundle n}
    (hD : IsGaussGreenBoundaryDomain Ω D)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiff ℝ 2 u) :
    ∫ x in Ω, Δ u x =
      ∫ y in frontier Ω, ⟪∇ u y, D.outwardNormal y⟫_ℝ ∂D.boundaryMeasure := by
  have hgrad_cd : ContDiff ℝ 1 (∇ u) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.contDiff.comp
      (hu.fderiv_right (m := 1) le_rfl)
  have hgg := ((isGaussGreenBoundaryDomain_iff.mp hD).2.2.2.2.2.2.2 (∇ u) hgrad_cd).2.2
  rwa [show fderivDivergence (∇ u) = Δ u from funext (fderivDivergence_gradient_eq_laplacian hu)]
    at hgg

/-- **Product-rule Gauss--Green identity**: on any Gauss--Green domain `Ω` with bundle `D`, every
`C¹` scalar field `f : ℝⁿ → ℝ` and `C¹` vector field `V : ℝⁿ → ℝⁿ` satisfy
`∫ x in Ω, (f x * fderivDivergence V x + ⟪∇ f x, V x⟫_ℝ) =
  ∫ y in frontier Ω, f y * ⟪V y, D.outwardNormal y⟫_ℝ ∂D.boundaryMeasure`. -/
theorem integral_mul_fderivDivergence_add_inner_gradient
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {D : GaussGreenBundle n}
    (hD : IsGaussGreenBoundaryDomain Ω D)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 1 f)
    {V : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hV : ContDiff ℝ 1 V) :
    ∫ x in Ω, (f x * fderivDivergence V x + ⟪∇ f x, V x⟫_ℝ) =
      ∫ y in frontier Ω, f y * ⟪V y, D.outwardNormal y⟫_ℝ ∂D.boundaryMeasure := by
  have hgg := ((isGaussGreenBoundaryDomain_iff.mp hD).2.2.2.2.2.2.2 (fun y ↦ f y • V y)
    (hf.smul hV)).2.2
  have hdiv_eq : fderivDivergence (fun y ↦ f y • V y) =
      fun x ↦ f x * fderivDivergence V x + ⟪∇ f x, V x⟫_ℝ := by
    ext x
    have hfd := hf.differentiable one_ne_zero x; have hVd := hV.differentiable one_ne_zero x
    have hterm : ∀ j : Fin n, fderiv ℝ (fun y ↦ f y * V y j) x (EuclideanSpace.single j 1) =
        f x * fderiv ℝ (fun y ↦ V y j) x (EuclideanSpace.single j 1) +
          fderiv ℝ f x (EuclideanSpace.single j 1) * V x j := fun j ↦ by
      let pj : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj j
      have hVj : DifferentiableAt ℝ (fun y ↦ V y j) x := pj.differentiableAt.comp x hVd
      rw [(hfd.hasFDerivAt.fun_mul hVj.hasFDerivAt).fderiv]; simp; ring
    have hgrad_inner : ∑ j : Fin n, fderiv ℝ f x (EuclideanSpace.single j 1) * V x j =
        ⟪∇ f x, V x⟫_ℝ := by
      rw [gradient, InnerProductSpace.toDual_symm_apply]
      conv_rhs => rw [show V x = ∑ j : Fin n, V x j • EuclideanSpace.single j (1 : ℝ) by
        ext k; simp [Finset.sum_apply, Pi.single_apply], map_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
    simp only [fderivDivergence_apply, PiLp.smul_apply, smul_eq_mul, hterm, Finset.sum_add_distrib,
      ← Finset.mul_sum, hgrad_inner]
  rw [hdiv_eq] at hgg; simpa only [real_inner_smul_left] using hgg

/-- **Explicit trace--Poincaré inequality**: on any Gauss--Green domain `Ω ⊆ closedBall 0 R`
(`n ≥ 1`) with bundle `D`, every `C¹` function `w : ℝⁿ → ℝ` satisfies
`∫ x in Ω, w x ^ 2 ≤ (4 * R ^ 2 / n ^ 2) * (∫ x in Ω, ‖∇ w x‖ ^ 2) +
  (2 * R / n) * (∫ y in frontier Ω, w y ^ 2 ∂D.boundaryMeasure)`. -/
theorem setIntegral_sq_le_trace_poincare (hn : 0 < n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {D : GaussGreenBundle n} {R : ℝ}
    (hΩ_sub : Ω ⊆ closedBall 0 R) (hD : IsGaussGreenBoundaryDomain Ω D)
    {w : EuclideanSpace ℝ (Fin n) → ℝ} (hw : ContDiff ℝ 1 w) :
    ∫ x in Ω, w x ^ 2 ≤
      (4 * R ^ 2 / (n : ℝ) ^ 2) * (∫ x in Ω, ‖∇ w x‖ ^ 2) +
        (2 * R / (n : ℝ)) * ∫ y in frontier Ω, w y ^ 2 ∂D.boundaryMeasure := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hD_unp := isGaussGreenBoundaryDomain_iff.mp hD
  have hfin_bd : IsFiniteMeasure D.boundaryMeasure := hD_unp.2.2.2.1
  have hν_unit : ∀ y ∈ frontier Ω, ‖D.outwardNormal y‖ = 1 := hD_unp.2.2.2.2.2.2.1
  have hcl_sub : closure Ω ⊆ closedBall 0 R := closure_minimal hΩ_sub isClosed_closedBall
  have hgrad_cont : Continuous (∇ w) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp
      (hw.continuous_fderiv one_ne_zero)
  have hgrad_sq : ∀ x : EuclideanSpace ℝ (Fin n), ∇ (fun y ↦ w y ^ 2) x = (2 * w x) • ∇ w x :=
    fun x ↦ by
      have hd := (hasDerivAt_pow 2 (w x)).comp_hasFDerivAt x
        (hasGradientAt_iff_hasFDerivAt.mp (hw.differentiable one_ne_zero x).hasGradientAt)
      have h1 : HasGradientAt (fun y ↦ w y ^ 2) ((2 * w x) • ∇ w x) x := by
        rw [hasGradientAt_iff_hasFDerivAt]
        refine hd.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
        simp only [smul_apply, InnerProductSpace.toDual_apply_apply,
          smul_eq_mul, real_inner_smul_left]
        ring
      exact h1.gradient
  have hibp := integral_mul_fderivDivergence_add_inner_gradient hD (hw.pow 2)
    (V := fun y ↦ y) contDiff_id
  simp_rw [fderivDivergence_id, hgrad_sq, real_inner_smul_left] at hibp
  have hint_w2 : IntegrableOn (fun x ↦ w x ^ 2) Ω volume :=
    ((hw.continuous.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall 0 R)).mono_set
      hΩ_sub
  have hint_g2 : IntegrableOn (fun x ↦ ‖∇ w x‖ ^ 2) Ω volume :=
    ((hgrad_cont.norm.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall 0 R)).mono_set
      hΩ_sub
  have hint_div : IntegrableOn (fun x ↦ w x ^ 2 * (n : ℝ) + 2 * w x * ⟪∇ w x, x⟫_ℝ) Ω volume :=
    ((((hw.continuous.pow 2).mul continuous_const).add
      ((continuous_const.mul hw.continuous).mul
        (hgrad_cont.inner continuous_id))).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 R)).mono_set hΩ_sub
  have hbulk_le : (n : ℝ) / 2 * ∫ x in Ω, w x ^ 2 ≤
      (∫ x in Ω, (w x ^ 2 * (n : ℝ) + 2 * w x * ⟪∇ w x, x⟫_ℝ)) +
        (2 * R ^ 2 / (n : ℝ)) * ∫ x in Ω, ‖∇ w x‖ ^ 2 := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add hint_div (hint_g2.const_mul _)]
    refine integral_mono_ae (hint_w2.const_mul _) (hint_div.add (hint_g2.const_mul _)) ?_
    filter_upwards [(ae_restrict_mem isClosed_closedBall.measurableSet).filter_mono
      (ae_mono (Measure.restrict_mono hΩ_sub le_rfl))] with x hx
    have hxR : ‖x‖ ≤ R := by simpa [mem_closedBall_zero_iff] using hx
    have hcs : |2 * w x * ⟪∇ w x, x⟫_ℝ| ≤ 2 * |w x| * (R * ‖∇ w x‖) := by
      rw [abs_mul, abs_mul, abs_of_nonneg zero_le_two]
      have h1 := (abs_real_inner_le_norm (∇ w x) x).trans
        (mul_le_mul_of_nonneg_left hxR (norm_nonneg _))
      nlinarith [abs_nonneg (w x), norm_nonneg (∇ w x)]
    have hyoung : 2 * |w x| * (R * ‖∇ w x‖) ≤
        (n : ℝ) / 2 * w x ^ 2 + (2 * R ^ 2 / (n : ℝ)) * ‖∇ w x‖ ^ 2 := by
      have hsq : 0 ≤ ((n : ℝ) * |w x| - 2 * R * ‖∇ w x‖) ^ 2 := sq_nonneg _
      have heq : (n : ℝ) * ((n : ℝ) / 2 * w x ^ 2 + (2 * R ^ 2 / (n : ℝ)) * ‖∇ w x‖ ^ 2) =
          (n : ℝ) ^ 2 / 2 * |w x| ^ 2 + 2 * R ^ 2 * ‖∇ w x‖ ^ 2 := by
        rw [sq_abs]; field_simp [hn_pos.ne']
      exact le_of_mul_le_mul_left (by nlinarith) hn_pos
    linarith [(abs_le.mp hcs).1]
  have hbd_int_w2 : IntegrableOn (fun y ↦ w y ^ 2) (frontier Ω) D.boundaryMeasure := by
    obtain ⟨M, hM⟩ :=
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R).exists_bound_of_continuousOn
        (hw.continuous.pow 2).continuousOn
    refine Integrable.of_bound
      (hw.continuous.pow 2).measurable.aestronglyMeasurable (max M 0) ?_
    filter_upwards [ae_restrict_mem isClosed_frontier.measurableSet] with y hy
    exact (hM y (hcl_sub (frontier_subset_closure hy))).trans (le_max_left _ _)
  have hbd_int_flux : IntegrableOn (fun y ↦ w y ^ 2 * ⟪y, D.outwardNormal y⟫_ℝ) (frontier Ω)
      D.boundaryMeasure := by
    simpa only [real_inner_smul_left] using
      (hD_unp.2.2.2.2.2.2.2 (fun y ↦ (w y ^ 2) • y) ((hw.pow 2).smul contDiff_id)).2.1
  have hbd_le : ∫ y in frontier Ω, w y ^ 2 * ⟪y, D.outwardNormal y⟫_ℝ ∂D.boundaryMeasure ≤
      R * ∫ y in frontier Ω, w y ^ 2 ∂D.boundaryMeasure := by
    rw [← integral_const_mul]
    refine integral_mono_ae hbd_int_flux (hbd_int_w2.const_mul R) ?_
    filter_upwards [ae_restrict_mem isClosed_frontier.measurableSet] with y hy
    have hin : ⟪y, D.outwardNormal y⟫_ℝ ≤ R :=
      ((real_inner_le_norm _ _).trans_eq (by rw [hν_unit y hy, mul_one])).trans
        (by simpa [mem_closedBall_zero_iff] using hcl_sub (frontier_subset_closure hy))
    nlinarith [sq_nonneg (w y)]
  have hcomb : (n : ℝ) / 2 * ∫ x in Ω, w x ^ 2 ≤
      R * (∫ y in frontier Ω, w y ^ 2 ∂D.boundaryMeasure) +
        (2 * R ^ 2 / (n : ℝ)) * ∫ x in Ω, ‖∇ w x‖ ^ 2 := by linarith
  have hmul2 := mul_le_mul_of_nonneg_left hcomb (show 0 ≤ 2 / (n : ℝ) by positivity)
  have hl : (2 / (n : ℝ)) * ((n : ℝ) / 2 * ∫ x in Ω, w x ^ 2) = ∫ x in Ω, w x ^ 2 := by
    field_simp [hn_pos.ne']
  set I_g : ℝ := ∫ x in Ω, ‖∇ w x‖ ^ 2
  set I_b : ℝ := ∫ y in frontier Ω, w y ^ 2 ∂D.boundaryMeasure
  have hr : (2 / (n : ℝ)) * (R * I_b + (2 * R ^ 2 / (n : ℝ)) * I_g) =
      (4 * R ^ 2 / (n : ℝ) ^ 2) * I_g + (2 * R / (n : ℝ)) * I_b := by
    field_simp [hn_pos.ne']; ring
  rw [hl, hr] at hmul2
  exact hmul2

/-- **Zero-boundary Poincaré inequality**: on any Gauss--Green domain `Ω ⊆ closedBall 0 R`
(`n ≥ 1`) with bundle `D`, every `C¹` function `w : ℝⁿ → ℝ` vanishing on `frontier Ω`
satisfies `∫ x in Ω, w x ^ 2 ≤ (4 * R ^ 2 / n ^ 2) * ∫ x in Ω, ‖∇ w x‖ ^ 2`. -/
theorem setIntegral_sq_le_of_eqOn_frontier_zero (hn : 0 < n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {D : GaussGreenBundle n} {R : ℝ}
    (hΩ_sub : Ω ⊆ closedBall 0 R) (hD : IsGaussGreenBoundaryDomain Ω D)
    {w : EuclideanSpace ℝ (Fin n) → ℝ} (hw : ContDiff ℝ 1 w)
    (hw0 : EqOn w 0 (frontier Ω)) :
    ∫ x in Ω, w x ^ 2 ≤ (4 * R ^ 2 / (n : ℝ) ^ 2) * ∫ x in Ω, ‖∇ w x‖ ^ 2 := by
  have htp := setIntegral_sq_le_trace_poincare hn hΩ_sub hD hw
  have hbd0 : ∫ y in frontier Ω, w y ^ 2 ∂D.boundaryMeasure = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ by simp [hw0 hy]
  simpa [hbd0] using htp

private lemma tendsto_integral_sq_of_tendstoUniformlyOn
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {R : ℝ} (hΩ_sub : Ω ⊆ closedBall 0 R)
    {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsFiniteMeasure μ]
    (hμ : ∀ᵐ x ∂μ, x ∈ closure Ω)
    {w_k : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} {w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hw_k : ∀ k : ℕ, Continuous (w_k k))
    (hw_unif : TendstoUniformlyOn w_k w atTop (closure Ω)) :
    Tendsto (fun k ↦ ∫ x, w_k k x ^ 2 ∂μ) atTop (𝓝 (∫ x, w x ^ 2 ∂μ)) := by
  have hcl_cpt : IsCompact (closure Ω) :=
    (isCompact_closedBall 0 R).of_isClosed_subset isClosed_closure
      (closure_minimal hΩ_sub isClosed_closedBall)
  obtain ⟨M, hM⟩ := hcl_cpt.exists_bound_of_continuousOn
    (hw_unif.continuousOn (Frequently.of_forall fun k ↦ (hw_k k).continuousOn))
  have hev1 : ∀ᶠ k in atTop, ∀ x ∈ closure Ω, |w_k k x - w x| < 1 := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hw_unif 1 zero_lt_one] with k hk x hx
    simpa [Real.dist_eq, abs_sub_comm] using hk x hx
  refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (max M 0 + 1) ^ 2)
    (Eventually.of_forall fun k ↦ (hw_k k).pow 2 |>.measurable.aestronglyMeasurable)
    ?_ (integrable_const _) (hμ.mono fun _ hx ↦ (hw_unif.tendsto_at hx).pow 2)
  filter_upwards [hev1] with k hk
  filter_upwards [hμ] with x hx
  have hwx : |w x| ≤ max M 0 :=
    le_trans (by simpa [Real.norm_eq_abs] using hM x hx) (le_max_left _ _)
  have hwkx : |w_k k x| ≤ max M 0 + 1 := by
    linarith [abs_sub_abs_le_abs_sub (w_k k x) (w x), hk x hx]
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  nlinarith [abs_nonneg (w_k k x), sq_abs (w_k k x), le_max_right M 0]

/-- **Approximation extension of trace--Poincaré (`L²` gradient convergence)**: if `w_k` (`C¹`)
converges uniformly to `w` on `closure Ω` and `∇ (w_k k) → g` in `L²(Ω)`, then the explicit
trace--Poincaré inequality persists for `(w, g)`. -/
theorem setIntegral_sq_le_trace_poincare_of_approx (hn : 0 < n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {D : GaussGreenBundle n} {R : ℝ}
    (hΩ_sub : Ω ⊆ closedBall 0 R) (hD : IsGaussGreenBoundaryDomain Ω D)
    {w_k : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} {w : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hw_k : ∀ k : ℕ, ContDiff ℝ 1 (w_k k))
    (hw_unif : TendstoUniformlyOn w_k w atTop (closure Ω))
    (hg_mem : MemLp g 2 (volume.restrict Ω))
    (hgrad_L2 : Tendsto (fun k ↦ ∫ x in Ω, ‖∇ (w_k k) x - g x‖ ^ 2) atTop (𝓝 0)) :
    ∫ x in Ω, w x ^ 2 ≤
      (4 * R ^ 2 / (n : ℝ) ^ 2) * (∫ x in Ω, ‖g x‖ ^ 2) +
        (2 * R / (n : ℝ)) * ∫ y in frontier Ω, w y ^ 2 ∂D.boundaryMeasure := by
  have : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by rw [Measure.restrict_apply_univ]
        exact (measure_mono hΩ_sub).trans_lt measure_closedBall_lt_top⟩
  have : IsFiniteMeasure D.boundaryMeasure := (isGaussGreenBoundaryDomain_iff.mp hD).2.2.2.1
  have hlhs := tendsto_integral_sq_of_tendstoUniformlyOn (μ := volume.restrict Ω) hΩ_sub
    ((ae_restrict_mem isClosed_closure.measurableSet).filter_mono
      (ae_mono (Measure.restrict_mono subset_closure le_rfl)))
    (fun k ↦ (hw_k k).continuous) hw_unif
  have hbd := tendsto_integral_sq_of_tendstoUniformlyOn
    (μ := D.boundaryMeasure.restrict (frontier Ω)) hΩ_sub
    ((ae_restrict_mem isClosed_frontier.measurableSet).mono fun _ hy ↦ frontier_subset_closure hy)
    (fun k ↦ (hw_k k).continuous) hw_unif
  have hg2_int : IntegrableOn (fun x ↦ ‖g x‖ ^ 2) Ω volume := hg_mem.norm.integrable_sq
  let A := (4 * R ^ 2 / (n : ℝ) ^ 2) * ∫ x in Ω, ‖g x‖ ^ 2
  have hA_nn : 0 ≤ A := mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _)
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  let ε : ℝ := δ / (A + 1)
  have hε : 0 < ε := div_pos hδ (by positivity)
  have hbound : ∀ k : ℕ, ∫ x in Ω, w_k k x ^ 2 ≤
      (4 * R ^ 2 / (n : ℝ) ^ 2) *
        ((1 + ε) * (∫ x in Ω, ‖g x‖ ^ 2) + (1 + ε⁻¹) * (∫ x in Ω, ‖∇ (w_k k) x - g x‖ ^ 2)) +
        (2 * R / (n : ℝ)) * ∫ y in frontier Ω, w_k k y ^ 2 ∂D.boundaryMeasure := fun k ↦ by
    have hgk_cont : Continuous (∇ (w_k k)) :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp
        ((hw_k k).continuous_fderiv one_ne_zero)
    have hgk_mem : MemLp (∇ (w_k k)) 2 (volume.restrict Ω) := by
      obtain ⟨M, hM⟩ :=
        (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R).exists_bound_of_continuousOn
          hgk_cont.continuousOn
      refine MemLp.of_bound hgk_cont.aestronglyMeasurable (max M 0) ?_
      filter_upwards [(ae_restrict_mem isClosed_closedBall.measurableSet).filter_mono
        (ae_mono (Measure.restrict_mono hΩ_sub le_rfl))] with x hx
      exact (hM x hx).trans (le_max_left _ _)
    have hdiff2_int : IntegrableOn (fun x ↦ ‖∇ (w_k k) x - g x‖ ^ 2) Ω volume :=
      (hgk_mem.sub hg_mem).norm.integrable_sq
    have hgrad_le : ∫ x in Ω, ‖∇ (w_k k) x‖ ^ 2 ≤
        (1 + ε) * (∫ x in Ω, ‖g x‖ ^ 2) + (1 + ε⁻¹) * (∫ x in Ω, ‖∇ (w_k k) x - g x‖ ^ 2) := by
      rw [← integral_const_mul, ← integral_const_mul,
        ← integral_add (hg2_int.const_mul _) (hdiff2_int.const_mul _)]
      refine integral_mono hgk_mem.norm.integrable_sq
        ((hg2_int.const_mul _).add (hdiff2_int.const_mul _)) fun x ↦ ?_
      have htri : ‖∇ (w_k k) x‖ ≤ ‖g x‖ + ‖∇ (w_k k) x - g x‖ := by
        calc ‖∇ (w_k k) x‖ = ‖g x + (∇ (w_k k) x - g x)‖ := by rw [add_sub_cancel]
          _ ≤ ‖g x‖ + ‖∇ (w_k k) x - g x‖ := norm_add_le _ _
      have h1 : ‖∇ (w_k k) x‖ ^ 2 ≤ (‖g x‖ + ‖∇ (w_k k) x - g x‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
      have h2 : ε * ((1 + ε) * ‖g x‖ ^ 2 + (1 + ε⁻¹) * ‖∇ (w_k k) x - g x‖ ^ 2) =
          ε * (1 + ε) * ‖g x‖ ^ 2 + (ε + 1) * ‖∇ (w_k k) x - g x‖ ^ 2 := by
        field_simp [hε.ne']
      exact le_of_mul_le_mul_left (by nlinarith [sq_nonneg (ε * ‖g x‖ - ‖∇ (w_k k) x - g x‖)]) hε
    exact (setIntegral_sq_le_trace_poincare hn hΩ_sub hD (hw_k k)).trans (by gcongr)
  have hrhs : Tendsto (fun k ↦ (4 * R ^ 2 / (n : ℝ) ^ 2) *
        ((1 + ε) * (∫ x in Ω, ‖g x‖ ^ 2) + (1 + ε⁻¹) * (∫ x in Ω, ‖∇ (w_k k) x - g x‖ ^ 2)) +
        (2 * R / (n : ℝ)) * ∫ y in frontier Ω, w_k k y ^ 2 ∂D.boundaryMeasure)
      atTop (𝓝 ((4 * R ^ 2 / (n : ℝ) ^ 2) * ((1 + ε) * ∫ x in Ω, ‖g x‖ ^ 2) +
        (2 * R / (n : ℝ)) * ∫ y in frontier Ω, w y ^ 2 ∂D.boundaryMeasure)) := by
    simpa [mul_zero, add_zero] using
      (tendsto_const_nhds.mul (tendsto_const_nhds.add (tendsto_const_nhds.mul hgrad_L2))).add
        (tendsto_const_nhds.mul hbd)
  have hlim := le_of_tendsto_of_tendsto hlhs hrhs (Eventually.of_forall hbound)
  have hεA : ε * A ≤ δ := by
    calc ε * A ≤ ε * (A + 1) := mul_le_mul_of_nonneg_left (by linarith) hε.le
      _ = δ := div_mul_cancel₀ δ (by positivity)
  linarith [show (4 * R ^ 2 / (n : ℝ) ^ 2) * ((1 + ε) * ∫ x in Ω, ‖g x‖ ^ 2) = A + ε * A by
    dsimp only [A]; ring]

/-- **Approximation extension of trace--Poincaré (bounded a.e. gradient convergence)**: if `w_k`
(`C¹`) converges uniformly to `w` on `closure Ω` and `∇ (w_k k) → g` a.e. on `Ω` with a uniform
a.e. norm bound, then the explicit trace--Poincaré inequality persists for `(w, g)`. -/
theorem setIntegral_sq_le_trace_poincare_of_ae_tendsto (hn : 0 < n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {D : GaussGreenBundle n} {R : ℝ}
    (hΩ_sub : Ω ⊆ closedBall 0 R) (hD : IsGaussGreenBoundaryDomain Ω D)
    {w_k : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} {w : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hw_k : ∀ k : ℕ, ContDiff ℝ 1 (w_k k))
    (hw_unif : TendstoUniformlyOn w_k w atTop (closure Ω))
    (hgrad_ae : ∀ᵐ x ∂volume.restrict Ω, Tendsto (fun k ↦ ∇ (w_k k) x) atTop (𝓝 (g x)))
    (hgrad_bdd : ∃ M : ℝ, ∀ k : ℕ, ∀ᵐ x ∂volume.restrict Ω, ‖∇ (w_k k) x‖ ≤ M) :
    ∫ x in Ω, w x ^ 2 ≤
      (4 * R ^ 2 / (n : ℝ) ^ 2) * (∫ x in Ω, ‖g x‖ ^ 2) +
        (2 * R / (n : ℝ)) * ∫ y in frontier Ω, w y ^ 2 ∂D.boundaryMeasure := by
  have : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by rw [Measure.restrict_apply_univ]
        exact (measure_mono hΩ_sub).trans_lt measure_closedBall_lt_top⟩
  obtain ⟨M, hM⟩ := hgrad_bdd
  have hgk_meas : ∀ k, AEStronglyMeasurable (∇ (w_k k)) (volume.restrict Ω) := fun k ↦
    ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp
      ((hw_k k).continuous_fderiv one_ne_zero)).aestronglyMeasurable
  have hg_meas : AEStronglyMeasurable g (volume.restrict Ω) :=
    aestronglyMeasurable_of_tendsto_ae atTop hgk_meas hgrad_ae
  have hg_bdd : ∀ᵐ x ∂volume.restrict Ω, ‖g x‖ ≤ max M 0 := by
    filter_upwards [hgrad_ae, ae_all_iff.mpr hM] with x htx hMx
    exact (le_of_tendsto htx.norm (Eventually.of_forall hMx)).trans (le_max_left _ _)
  have hL2 : Tendsto (fun k ↦ ∫ x in Ω, ‖∇ (w_k k) x - g x‖ ^ 2) atTop (𝓝 0) := by
    rw [← integral_zero (EuclideanSpace ℝ (Fin n)) ℝ (μ := volume.restrict Ω)]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (2 * max M 0) ^ 2)
      (fun k ↦ ((hgk_meas k).sub hg_meas).norm.pow 2) (integrable_const _) (fun k ↦ ?_) ?_
    · filter_upwards [hM k, hg_bdd] with x hMk hgx
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _)
        ((norm_sub_le _ _).trans (by linarith [le_max_left M 0])) 2
    · filter_upwards [hgrad_ae] with x htx
      simpa [sub_self] using (htx.sub (tendsto_const_nhds (x := g x))).norm.pow 2
  exact setIntegral_sq_le_trace_poincare_of_approx hn hΩ_sub hD hw_k hw_unif
    (MemLp.of_bound hg_meas (max M 0) hg_bdd) hL2

/-- Positive witness under standard Lean axioms: the open Euclidean unit ball `ball 0 1 ⊆ ℝⁿ` (`n
≥ 1`) satisfies
`IsGaussGreenBoundaryDomain` with the explicit defining function `x ↦ ‖x‖ ^ 2 - 1`. -/
theorem isGaussGreenBoundaryDomain_unitBall (hn : 0 < n) :
    IsGaussGreenBoundaryDomain (ball (0 : EuclideanSpace ℝ (Fin n)) 1)
      (definingGaussGreenBundle (ball (0 : EuclideanSpace ℝ (Fin n)) 1) univ
        (fun x ↦ ‖x‖ ^ 2 - 1)) := by
  refine isGaussGreenBoundaryDomain_definingGaussGreenBundle hn isOpen_ball isBounded_ball
    isOpen_univ (subset_univ _) ((contDiff_norm_sq ℝ).sub contDiff_const).contDiffOn
    (fun x _ ↦ ?_) (fun x hx ↦ ?_)
  · simp only [mem_ball_zero_iff, sub_neg]
    exact ⟨fun h ↦ by nlinarith [norm_nonneg x], fun h ↦ by nlinarith [norm_nonneg x]⟩
  · rw [frontier_ball (0 : EuclideanSpace ℝ (Fin n)) one_ne_zero, mem_sphere_zero_iff_norm] at hx
    have hgrad : ∇ (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2 - 1) x = (2 : ℝ) • x :=
      (hasGradientAt_iff_hasFDerivAt.mpr
        (((hasStrictFDerivAt_norm_sq x).hasFDerivAt.sub_const 1).congr_fderiv
          (ContinuousLinearMap.ext fun v ↦ by
            simp [InnerProductSpace.toDual_apply_apply]))).gradient
    refine ⟨by simp [hx], fun h0 ↦ ?_⟩
    rw [hgrad, smul_eq_zero] at h0
    rcases h0 with h2 | hx0
    · norm_num at h2
    · simp [hx0] at hx

end Corollaries

end TauCeti.PDE
