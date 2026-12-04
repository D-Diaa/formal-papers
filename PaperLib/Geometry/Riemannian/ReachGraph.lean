module

public import PaperLib.Geometry.Riemannian.ReachTangentLip
public import PaperLib.Geometry.Riemannian.ReachCurvature
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.ChangeOfVariables
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Normed.Operator.NormedSpace

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Matrix.PosDef
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Injective
import TauCeti.Geometry.Manifold.MFDeriv.Curve
import TauCeti.Geometry.Manifold.MFDeriv.Inner
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Immersion
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Local Tangent-Space Graphs, Jacobian Distortion, and Taylor Bounds under Positive Reach

Under standard Lean axioms, this module develops local extrinsic tangent-plane graph
parameterizations for compact boundaryless $C^2$ Riemannian submanifolds $f \colon M \to F$
isometrically embedded in a finite-dimensional real inner product space with Federer reach
$\mathrm{reach}_{\mathrm{e}}(\mathrm{range}(f)) \ge \tau > 0$:

Around every $x \in M$, orthogonal projection onto $T_x^{\mathrm{emb}} f$ admits a $C^2$ inverse
$\Phi$ over the tangent ball of radius $\tau / 24$ representing $f(\Phi(u)) = f(x) + u + g(u)$
with $g(u) \in (T_x^{\mathrm{emb}} f)^\perp$, quadratic and curvature bounds
$\|g(u)\| \le \tau^{-1} \|u\|^2$, $\|Dg(u)\| \le 2\tau^{-1} \|u\|$, and
$\|D^2 g(u)\| \le 2\tau^{-1}$, Riemannian Jacobian bounds
$1 \le J(u) \le 1 + C_J(d) \tau^{-2} \|u\|^2$, Bochner integral change of variables, and
quadratic Taylor control for $C^2$ scalar pullbacks $p \circ \Phi$.

## References

- H. Federer, *Curvature measures*, Trans. Amer. Math. Soc. 93 (1959), 418–491 (Theorem 4.18).
- P. Niyogi, S. Smale, and S. Weinberger, *Finding the homology of submanifolds with high
  confidence from random samples*, Discrete Comput. Geom. 39 (2008), 419–441 (Lemmas 5.3–5.4).
- E. Aamari and C. Levrard, *Nonasymptotic rates for manifold, tangent space and curvature
  estimation*, Ann. Statist. 47(1) (2019), 177–204 (Lemma 2 and Proposition 2).

## Main declarations

- `Manifold.reachJacobianConst`, `Manifold.reachJacobianConst_def`,
  `Manifold.reachJacobianConst_pos`.
- `Manifold.reach_local_graph_at`, `Manifold.exists_reach_local_graph`.
-/

public section

open Bundle Filter Function MeasureTheory Metric Set Topology
open PaperLib.Geometry.Riemannian
open scoped Bundle ContDiff ENNReal InnerProductSpace Manifold NNReal
open scoped RealInnerProductSpace Topology
noncomputable section

namespace Manifold

/-! ### 1. Local tangent-plane graph parameterization, Jacobian bounds, and Taylor estimate -/

section LocalGraph

private lemma norm_mvfderiv_eq_of_isometric
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {f : M → F}
    (hf : IsIsometricEmbedding I 𝓘(ℝ, F) 2 f) (z : M) (u : TangentSpace I z) :
    ‖mvfderiv I f z u‖ = ‖u‖ :=
  (norm_mfderiv_eq_norm_mvfderiv f z u).symm.trans (hf.norm_mfderiv z u)

/-- Explicit polynomial-in-dimension constant controlling the Riemannian Jacobian distortion on
the local tangent graph: $C_J(d) = 4 d^2 (1 + 4 d)^d + 1$. -/
def reachJacobianConst (d : ℕ) : ℝ :=
  4 * (d : ℝ) ^ 2 * (1 + 4 * (d : ℝ)) ^ d + 1

/-- Definitional unfolding of `Manifold.reachJacobianConst`. -/
theorem reachJacobianConst_def (d : ℕ) :
    reachJacobianConst d = 4 * (d : ℝ) ^ 2 * (1 + 4 * (d : ℝ)) ^ d + 1 := by
  rw [reachJacobianConst]

/-- Positivity of `Manifold.reachJacobianConst`. -/
@[simp]
theorem reachJacobianConst_pos (d : ℕ) : 0 < reachJacobianConst d := by
  rw [reachJacobianConst_def]; positivity

private lemma sqrt_det_one_add_gram_le {d : ℕ} {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (L : V →L[ℝ] W) (hL : ‖L‖ ≤ 2) (b : OrthonormalBasis (Fin d) ℝ V) :
    let G := (1 : Matrix (Fin d) (Fin d) ℝ) + Matrix.gram ℝ (fun i ↦ L (b i))
    1 ≤ Real.sqrt G.det ∧
      Real.sqrt G.det ≤ 1 + ((d : ℝ) ^ 2 * (1 + 4 * (d : ℝ)) ^ d / 2) * ‖L‖ ^ 2 := by
  intro G
  let M_L : Matrix (Fin d) (Fin d) ℝ := Matrix.gram ℝ (fun i ↦ L (b i))
  have hM_psd : M_L.PosSemidef := Matrix.posSemidef_gram ℝ (fun i ↦ L (b i))
  have hG_psd : G.PosSemidef := Matrix.PosSemidef.one.add hM_psd
  have hG_herm : G.IsHermitian := hG_psd.isHermitian
  set a : Fin d → ℝ := fun i ↦ hG_herm.eigenvalues i - 1
  have ha : ∀ i, 0 ≤ a i := fun i ↦ by
    have hv : star (hG_herm.eigenvectorBasis i).ofLp ⬝ᵥ
        (hG_herm.eigenvectorBasis i).ofLp = 1 := by
      have hn := congrArg (· ^ 2) (hG_herm.eigenvectorBasis.orthonormal.1 i)
      rwa [one_pow, ← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct] at hn
    have hMnn := hM_psd.dotProduct_mulVec_nonneg (hG_herm.eigenvectorBasis i).ofLp
    have hev := hG_herm.eigenvalues_eq i
    change hG_herm.eigenvalues i = RCLike.re (star _ ⬝ᵥ G.mulVec _) at hev
    rw [RCLike.re_to_real, show G.mulVec _ = _ + M_L.mulVec _ from Matrix.add_mulVec 1 M_L _,
      Matrix.one_mulVec, dotProduct_add, hv] at hev
    dsimp [a]; linarith
  have hsum_a : ∑ i, a i = M_L.trace := by
    have ht := hG_herm.trace_eq_sum_eigenvalues
    rw [Matrix.trace_add, Matrix.trace_one, Fintype.card_fin] at ht
    simp only [a, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, RCLike.ofReal_real_eq_id, id_eq] at ht ⊢; linarith
  have hM_trace : M_L.trace ≤ (d : ℝ) * ‖L‖ ^ 2 := by
    have hdiag : ∀ i : Fin d, M_L i i ≤ ‖L‖ ^ 2 := fun i ↦ by
      change ⟪L (b i), L (b i)⟫ ≤ ‖L‖ ^ 2; rw [real_inner_self_eq_norm_sq]
      exact pow_le_pow_left₀ (norm_nonneg _)
        (by simpa [b.orthonormal.norm_eq_one i] using L.le_opNorm (b i)) 2
    exact (Finset.sum_le_sum fun i _ ↦ hdiag i).trans_eq (by simp)
  have hM_le : M_L.trace ≤ 4 * (d : ℝ) := by
    have hL2 : ‖L‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg L]
    exact hM_trace.trans ((mul_le_mul_of_nonneg_left hL2 (Nat.cast_nonneg d)).trans_eq (by ring))
  have hdet_eq : G.det = ∏ i : Fin d, (1 + a i) := by
    rw [hG_herm.det_eq_prod_eigenvalues]
    simp only [RCLike.ofReal_real_eq_id, id_eq]
    exact Finset.prod_congr rfl fun i _ ↦ by dsimp [a]; ring
  refine ⟨Real.one_le_sqrt.mpr (hdet_eq ▸ Finset.one_le_prod₀ fun i _ ↦ by linarith [ha i]), ?_⟩
  have hdet_le : G.det ≤ 1 + (d : ℝ) ^ 2 * (1 + 4 * (d : ℝ)) ^ d * ‖L‖ ^ 2 := by
    rw [hdet_eq, Finset.prod_one_add_ordered]
    have hle : ∀ j, a j ≤ 4 * (d : ℝ) := fun j ↦
      (Finset.single_le_sum (fun k _ ↦ ha k) (Finset.mem_univ j)).trans (hsum_a ▸ hM_le)
    have hprod : ∀ i : Fin d, ∏ j ∈ Finset.univ.filter (· < i), (1 + a j) ≤
        (1 + 4 * (d : ℝ)) ^ d := fun i ↦
      ((Finset.prod_le_prod₀ (fun j _ ↦ by linarith [ha j]) fun j _ ↦
        by linarith [hle j]).trans_eq (Finset.prod_const _)).trans (pow_le_pow_right₀
          (by linarith [Nat.cast_nonneg (α := ℝ) d])
          ((Finset.card_le_univ _).trans_eq (Fintype.card_fin d)))
    have hsum_le : ∑ i : Fin d, a i * ∏ j ∈ Finset.univ.filter (· < i), (1 + a j) ≤
        (1 + 4 * (d : ℝ)) ^ d * M_L.trace := by
      rw [← hsum_a, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦
        (mul_le_mul_of_nonneg_left (hprod i) (ha i)).trans_eq (mul_comm _ _)
    have hmul : (1 + 4 * (d : ℝ)) ^ d * M_L.trace ≤
        (d : ℝ) ^ 2 * (1 + 4 * (d : ℝ)) ^ d * ‖L‖ ^ 2 := by
      have hd_sq : (d : ℝ) ≤ (d : ℝ) ^ 2 := by
        rcases Nat.eq_zero_or_pos d with rfl | hd1
        · simp
        · have h1d : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd1; nlinarith
      have h1 : (1 + 4 * (d : ℝ)) ^ d * M_L.trace ≤
          (1 + 4 * (d : ℝ)) ^ d * ((d : ℝ) * ‖L‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hM_trace (by positivity)
      have h2 : (1 + 4 * (d : ℝ)) ^ d * ((d : ℝ) * ‖L‖ ^ 2) ≤
          (d : ℝ) ^ 2 * (1 + 4 * (d : ℝ)) ^ d * ‖L‖ ^ 2 :=
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hd_sq (sq_nonneg ‖L‖))
          (by positivity : (0 : ℝ) ≤ (1 + 4 * (d : ℝ)) ^ d)).trans_eq (by ring)
      exact h1.trans h2
    linarith
  have hnn_rhs : (0 : ℝ) ≤ (d : ℝ) ^ 2 * (1 + 4 * (d : ℝ)) ^ d * ‖L‖ ^ 2 := by positivity
  calc Real.sqrt G.det ≤ Real.sqrt (1 + (d : ℝ) ^ 2 * (1 + 4 * (d : ℝ)) ^ d * ‖L‖ ^ 2) :=
        Real.sqrt_le_sqrt hdet_le
    _ ≤ 1 + ((d : ℝ) ^ 2 * (1 + 4 * (d : ℝ)) ^ d * ‖L‖ ^ 2) / 2 :=
        Real.sqrt_one_add_le (by linarith)
    _ = 1 + ((d : ℝ) ^ 2 * (1 + 4 * (d : ℝ)) ^ d / 2) * ‖L‖ ^ 2 := by ring

private lemma local_graph_scalar_taylor_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {f : M → F} (hf : IsIsometricEmbedding I 𝓘(ℝ, F) 2 f) {τ : ℝ} (hτ : 0 < τ) (x : M)
    {U : Set M} (hU_open : IsOpen U) {Ψ : M → embeddedTangentSubspace I f x}
    {Φ : embeddedTangentSubspace I f x → M} (g : embeddedTangentSubspace I f x → F)
    (hΨ_cmd : ContMDiffOn I 𝓘(ℝ, embeddedTangentSubspace I f x) 2 Ψ U)
    (hΦ_cmd : ContMDiffOn 𝓘(ℝ, embeddedTangentSubspace I f x) I 2 Φ
      (Metric.ball (0 : embeddedTangentSubspace I f x) ((1 / 24 : ℝ) * τ)))
    (hΦ_bij : Set.BijOn Φ
      (Metric.ball (0 : embeddedTangentSubspace I f x) ((1 / 24 : ℝ) * τ)) U)
    (hΦ0 : Φ 0 = x) (hΨU : ∀ y ∈ U, Ψ y ∈ Metric.ball (0 : embeddedTangentSubspace I f x)
      ((1 / 24 : ℝ) * τ))
    (hΦΨ : ∀ y ∈ U, Φ (Ψ y) = y) (hΨΦ : ∀ v ∈ Metric.ball (0 : embeddedTangentSubspace I f x)
      ((1 / 24 : ℝ) * τ), Ψ (Φ v) = v)
    (hg_cd : ContDiffOn ℝ 2 g
      (Metric.ball (0 : embeddedTangentSubspace I f x) ((1 / 24 : ℝ) * τ)))
    (hjet : ∀ v ∈ Metric.ball (0 : embeddedTangentSubspace I f x) ((1 / 24 : ℝ) * τ),
      ∀ w : embeddedTangentSubspace I f x, fderiv ℝ g v w ∈ (embeddedTangentSubspace I f x)ᗮ ∧
        mvfderiv I f (Φ v) (reachGraphDifferential I Φ v w) = (w : F) + fderiv ℝ g v w ∧
        ‖reachGraphDifferential I Φ v w‖ ^ 2 = ‖w‖ ^ 2 + ‖fderiv ℝ g v w‖ ^ 2)
    (hDg_bound : ∀ u ∈ Metric.ball (0 : embeddedTangentSubspace I f x) ((1 / 24 : ℝ) * τ),
      ‖fderiv ℝ g u‖ ≤ 2 * τ⁻¹ * ‖u‖)
    (hD2g_B : ∀ v ∈ Metric.ball (0 : embeddedTangentSubspace I f x) ((1 / 24 : ℝ) * τ),
      ∀ w₁ w₂ : embeddedTangentSubspace I f x,
        ‖fderiv ℝ (fderiv ℝ g) v w₁ w₂‖ ≤ 2 * τ⁻¹ * ‖w₁‖ * ‖w₂‖)
    {p : M → ℝ} (hp : ContMDiff I 𝓘(ℝ) 2 p) {G₁ G₂ : ℝ} (hG₁ : 0 ≤ G₁) (hG₂ : 0 ≤ G₂)
    (hp_g : ∀ y, ‖TauCeti.Manifold.mgradient I p y‖ ≤ G₁)
    (hp_h : ∀ y u v, |TauCeti.Manifold.hessian I p y u v| ≤ G₂ * ‖u‖ * ‖v‖) :
    let T_x := embeddedTangentSubspace I f x
    ∃ ℓ : T_x →L[ℝ] ℝ, ‖ℓ‖ ≤ G₁ ∧ ∀ u ∈ Metric.ball (0 : T_x) ((1 / 24 : ℝ) * τ),
      |p (Φ u) - p x - ℓ u| ≤ (2 * G₂ + 2 * τ⁻¹ * G₁) * ‖u‖ ^ 2 := by
  let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := I) (n := 1) (F := E) (V := fun y : M ↦ TangentSpace I y)
  have : IsManifold I (minSmoothness ℝ 2) M := by
    rw [minSmoothness_of_isRCLikeNormedField]; infer_instance
  let T_x := embeddedTangentSubspace I f x
  let B : Set T_x := Metric.ball (0 : T_x) ((1 / 24 : ℝ) * τ)
  have h0_mem : (0 : T_x) ∈ B := by rw [Metric.mem_ball, dist_zero_right, norm_zero]; positivity
  let ℓ : T_x →L[ℝ] ℝ := mfderiv 𝓘(ℝ, T_x) 𝓘(ℝ) (p ∘ Φ) 0
  have hℓ_apply : ∀ w : T_x, ℓ w = mvfderiv I p (Φ 0) (reachGraphDifferential I Φ 0 w) := fun w ↦ by
    have hΦ_md := (hΦ_cmd.contMDiffAt (isOpen_ball.mem_nhds h0_mem)).mdifferentiableAt two_ne_zero
    have hp_md := (hp (Φ 0)).mdifferentiableAt two_ne_zero
    dsimp [ℓ]; rw [mfderiv_comp 0 hp_md hΦ_md, reachGraphDifferential_apply]; rfl
  have hℓ_norm : ‖ℓ‖ ≤ G₁ := by
    refine ContinuousLinearMap.opNorm_le_bound ℓ hG₁ fun w ↦ ?_
    have hgd0 : fderiv ℝ g 0 w = 0 := by
      have hj := hjet 0 h0_mem w
      have hgd_mem : mvfderiv I f (Φ 0) (reachGraphDifferential I Φ 0 w) ∈ T_x := by
        rw [hΦ0]; exact mvfderiv_mem_embeddedTangentSubspace I f x _
      rw [hj.2.1] at hgd_mem
      have horth := T_x.sub_mem hgd_mem w.2; rw [add_sub_cancel_left] at horth
      exact Submodule.disjoint_def.mp T_x.orthogonal_disjoint _ horth hj.1
    have hΦ0_norm : ‖reachGraphDifferential I Φ 0 w‖ = ‖w‖ := by
      have hsq : ‖reachGraphDifferential I Φ 0 w‖ ^ 2 = ‖w‖ ^ 2 + ‖fderiv ℝ g 0 w‖ ^ 2 :=
        (hjet 0 h0_mem w).2.2
      rw [hgd0, norm_zero] at hsq
      nlinarith [norm_nonneg (reachGraphDifferential I Φ 0 w), norm_nonneg w]
    rw [hℓ_apply w, ← TauCeti.Manifold.inner_mgradient, real_inner_comm]
    have hcs : |⟪reachGraphDifferential I Φ 0 w, TauCeti.Manifold.mgradient I p (Φ 0)⟫| ≤
        ‖reachGraphDifferential I Φ 0 w‖ * ‖TauCeti.Manifold.mgradient I p (Φ 0)‖ :=
      abs_real_inner_le_norm _ _
    have hmul :
        ‖reachGraphDifferential I Φ 0 w‖ * ‖TauCeti.Manifold.mgradient I p (Φ 0)‖ ≤ ‖w‖ * G₁ :=
      by rw [hΦ0_norm]; exact mul_le_mul_of_nonneg_left (hp_g (Φ 0)) (norm_nonneg w)
    exact (hcs.trans hmul).trans_eq (mul_comm _ _)
  refine ⟨ℓ, hℓ_norm, fun u hu ↦ ?_⟩
  have huB : ‖u‖ < (1 / 24 : ℝ) * τ := by simpa [B, Metric.mem_ball, dist_zero_right] using hu
  have hmem_seg : ∀ t ∈ Set.Icc (0 : ℝ) 1, t • u ∈ B := fun t ht ↦ by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg u) ht.2).trans_lt huB
  let X : Π y : M, TangentSpace I y := fun y ↦
    @dite _ (y ∈ U) (Classical.propDecidable _)
      (fun hy ↦ (hΦΨ y hy) ▸ mfderiv 𝓘(ℝ, T_x) I Φ (Ψ y) u) (fun _ ↦ 0)
  have hX_mem : ∀ v ∈ B, X (Φ v) = reachGraphDifferential I Φ v u := fun v hv ↦ by
    dsimp [X]; rw [dite_eq_left (hΦ_bij.mapsTo hv), reachGraphDifferential_apply]
    exact eq_of_heq ((eqRec_heq _ _).trans (by rw [hΨΦ v hv]))
  have hmk : ContMDiffOn 𝓘(ℝ, T_x) I.tangent 1
      (fun v ↦ (⟨Φ v, mfderiv 𝓘(ℝ, T_x) I Φ v u⟩ : TangentBundle I M)) B :=
    hΦ_cmd.contMDiffOn_totalSpaceMk_mfderiv_apply (m := 1) (n := 2) (by norm_cast) isOpen_ball u
  have hX_cmd : ContMDiffOn I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)) U := by
    refine (hmk.comp (hΨ_cmd.of_le one_le_two) hΨU).congr fun y hy ↦ ?_
    dsimp only [Function.comp_def, X]; rw [dite_eq_left hy]
    exact Bundle.TotalSpace.ext (hΦΨ y hy).symm (eqRec_heq _ _)
  let ψ : M → ℝ := fun y ↦ mvfderiv I p y (X y)
  let V : M → F := fun y ↦ mvfderiv I f y (X y)
  have hψ_cmd : ContMDiffOn I 𝓘(ℝ, ℝ) 1 ψ U :=
    hp.contMDiffOn.contMDiffOn_mvfderiv_apply hU_open hX_cmd (by norm_cast)
  have hV_cmd : ContMDiffOn I 𝓘(ℝ, F) 1 V U :=
    hf.contMDiff.contMDiffOn.contMDiffOn_mvfderiv_apply hU_open hX_cmd (by norm_cast)
  let q : ℝ → ℝ := fun s ↦ p (Φ (s • u)) - p x - s * ℓ u
  let q' : ℝ → ℝ := fun s ↦ ψ (Φ (s • u)) - ℓ u
  have hline_mf : ∀ t : ℝ, HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, T_x) (fun s : ℝ ↦ s • u) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight u) := fun t ↦
    (by simpa using (hasDerivAt_id t).smul_const u :
      HasDerivAt (fun s : ℝ ↦ s • u) u t).hasFDerivAt.hasMFDerivAt
  have hγ_mf : ∀ t : ℝ, t • u ∈ B → HasMFDerivAt 𝓘(ℝ, ℝ) I (fun s : ℝ ↦ Φ (s • u)) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (X (Φ (t • u)))) := fun t htB ↦ by
    have hΦ_at := ((hΦ_cmd.contMDiffAt (isOpen_ball.mem_nhds htB)).mdifferentiableAt
      two_ne_zero).hasMFDerivAt
    have hL : (mfderiv 𝓘(ℝ, T_x) I Φ (t • u)).comp ((1 : ℝ →L[ℝ] ℝ).smulRight u) =
        (1 : ℝ →L[ℝ] ℝ).smulRight (X (Φ (t • u))) := by
      rw [hX_mem _ htB, reachGraphDifferential_apply]
      exact ContinuousLinearMap.ext fun c ↦ map_smul (mfderiv 𝓘(ℝ, T_x) I Φ (t • u)) c u
    exact hL ▸ hΦ_at.comp t (hline_mf t)
  have hq_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt q (q' t) (Set.Icc 0 1) t :=
    fun t ht ↦ by
    have htB : t • u ∈ B := hmem_seg t ht
    have hΦ_at := ((hΦ_cmd.contMDiffAt (isOpen_ball.mem_nhds htB)).mdifferentiableAt
      two_ne_zero).hasMFDerivAt
    have hp_at := ((hp (Φ (t • u))).mdifferentiableAt two_ne_zero).hasMFDerivAt
    have hline : HasDerivAt (fun s : ℝ ↦ s • u) u t := by
      simpa using (hasDerivAt_id t).smul_const u
    have hc : HasDerivAt (fun s : ℝ ↦ p (Φ (s • u)))
        (mvfderiv I p (Φ (t • u)) (reachGraphDifferential I Φ (t • u) u)) t := by
      have hc0 := (hp_at.comp (t • u) hΦ_at).hasFDerivAt.comp_hasDerivAt t hline
      have harg : (mfderiv 𝓘(ℝ, T_x) I Φ (t • u)) u = reachGraphDifferential I Φ (t • u) u :=
        (reachGraphDifferential_apply I Φ (t • u) u).symm
      change HasDerivAt (fun s ↦ p (Φ (s • u)))
        (mvfderiv I p (Φ (t • u)) (mfderiv 𝓘(ℝ, T_x) I Φ (t • u) u)) t at hc0
      rwa [← harg]
    rw [← hX_mem _ htB] at hc
    exact (by simpa [q, q', ψ] using
      (hc.sub_const (p x)).fun_sub ((hasDerivAt_id t).mul_const (ℓ u)) :
      HasDerivAt q (q' t) t).hasDerivWithinAt
  have hq'_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt q' (mvfderiv I ψ (Φ (t • u)) (X (Φ (t • u)))) (Set.Icc 0 1) t :=
    fun t ht ↦ by
    have htB : t • u ∈ B := hmem_seg t ht
    have hψ_md : MDiffAt ψ (Φ (t • u)) :=
      (hψ_cmd.contMDiffAt (hU_open.mem_nhds (hΦ_bij.mapsTo htB))).mdifferentiableAt one_ne_zero
    exact ((TauCeti.Manifold.hasDerivAt_comp_curve (g := ψ) (γ := fun s : ℝ ↦ Φ (s • u))
      hψ_md (hγ_mf t htB)).sub_const (ℓ u)).hasDerivWithinAt
  have hq''_bound : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖mvfderiv I ψ (Φ (t • u)) (X (Φ (t • u)))‖ ≤ (2 * G₂ + 2 * τ⁻¹ * G₁) * ‖u‖ ^ 2 :=
    fun t ht ↦ by
    have htB : t • u ∈ B := hmem_seg t ht
    have htU : Φ (t • u) ∈ U := hΦ_bij.mapsTo htB
    set z : M := Φ (t • u)
    have hX_md : MDiffAt (T% X) z :=
      (hX_cmd.contMDiffAt (hU_open.mem_nhds htU)).mdifferentiableAt one_ne_zero
    have hhess := TauCeti.Manifold.hessian_apply_eq_mvfderiv_sub z (hp z) X X hX_md
    have hV_md : MDiffAt V z :=
      (hV_cmd.contMDiffAt (hU_open.mem_nhds htU)).mdifferentiableAt one_ne_zero
    have hd1 := TauCeti.Manifold.hasDerivAt_comp_curve (g := V) (γ := fun s : ℝ ↦ Φ (s • u))
      hV_md (hγ_mf t htB)
    have hV_ev : (fun s : ℝ ↦ V (Φ (s • u))) =ᶠ[𝓝 t]
        fun s : ℝ ↦ (u : F) + fderiv ℝ g (s • u) u := by
      have hsm : ContinuousAt (fun s : ℝ ↦ s • u) t :=
        (continuous_id.smul continuous_const).continuousAt
      filter_upwards [hsm.preimage_mem_nhds (isOpen_ball.mem_nhds htB)] with s hs
      change mvfderiv I f (Φ (s • u)) (X (Φ (s • u))) = _
      rw [hX_mem _ hs]; exact (hjet (s • u) hs u).2.1
    have hd2 : HasDerivAt (fun s : ℝ ↦ (u : F) + fderiv ℝ g (s • u) u)
        (fderiv ℝ (fderiv ℝ g) (t • u) u u) t := by
      let ev : (T_x →L[ℝ] F) →L[ℝ] F := ContinuousLinearMap.apply ℝ F u
      have hdiff1 : DifferentiableAt ℝ (fderiv ℝ g) (t • u) :=
        ((hg_cd.contDiffAt (isOpen_ball.mem_nhds htB)).fderiv_right
          (m := 1) le_rfl).differentiableAt one_ne_zero
      have hline_d : HasDerivAt (fun s : ℝ ↦ s • u) u t := by
        simpa using (hasDerivAt_id t).smul_const u
      have hcomp := (ev.hasFDerivAt (x := fderiv ℝ g (t • u))).comp (t • u) hdiff1.hasFDerivAt
      simpa [ev, Function.comp_def] using
        (hasDerivAt_const t (u : F)).fun_add (hcomp.comp_hasDerivAt t hline_d)
    have hVd : mvfderiv I V z (X z) = fderiv ℝ (fderiv ℝ g) (t • u) u u :=
      (hd1.congr_of_eventuallyEq hV_ev.symm).unique hd2
    let w : TangentSpace I z := (CovariantDerivative.leviCivitaConnection I M).toFun X z (X z)
    have hinner :=
      (CovariantDerivative.isLeviCivitaConnection_leviCivitaConnection
        I).inner_apply_eq_inner_mvfderiv (hf.contMDiff z) (fun y v₁ v₂ ↦ by
          rw [← inner_mfderiv_eq_inner_mvfderiv, hf.inner_mfderiv]) hX_md hX_md w
    change ⟪w, w⟫ = ⟪mvfderiv I V z (X z), mvfderiv I f z w⟫ at hinner
    have hw_norm : ‖w‖ ≤ 2 * τ⁻¹ * ‖u‖ ^ 2 := by
      have hD2u : ‖fderiv ℝ (fderiv ℝ g) (t • u) u u‖ ≤ 2 * τ⁻¹ * ‖u‖ ^ 2 :=
        (hD2g_B (t • u) htB u u).trans_eq (by ring)
      have hsq : ‖w‖ ^ 2 ≤ (2 * τ⁻¹ * ‖u‖ ^ 2) * ‖w‖ := by
        rw [← real_inner_self_eq_norm_sq, hinner, hVd]
        calc ⟪fderiv ℝ (fderiv ℝ g) (t • u) u u, mvfderiv I f z w⟫
            ≤ ‖fderiv ℝ (fderiv ℝ g) (t • u) u u‖ * ‖mvfderiv I f z w‖ := real_inner_le_norm _ _
          _ = ‖fderiv ℝ (fderiv ℝ g) (t • u) u u‖ * ‖w‖ := by
              rw [norm_mvfderiv_eq_of_isometric hf z w]
          _ ≤ (2 * τ⁻¹ * ‖u‖ ^ 2) * ‖w‖ := mul_le_mul_of_nonneg_right hD2u (norm_nonneg w)
      by_cases hw0 : w = 0; · rw [hw0, norm_zero]; positivity
      rw [sq] at hsq; exact le_of_mul_le_mul_right hsq (norm_pos_iff.mpr hw0)
    have hX_norm : ‖X z‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 := by
      have hsq_eq : ‖X z‖ ^ 2 = ‖u‖ ^ 2 + ‖fderiv ℝ g (t • u) u‖ ^ 2 := by
        rw [hX_mem _ htB]; exact (hjet (t • u) htB u).2.2
      have hdg : ‖fderiv ℝ g (t • u) u‖ ≤ ‖u‖ := by
        have htu : ‖t • u‖ ≤ (1 / 24 : ℝ) * τ := by
          rw [norm_smul, Real.norm_of_nonneg ht.1]
          exact (mul_le_of_le_one_left (norm_nonneg u) ht.2).trans huB.le
        have h1 : 2 * τ⁻¹ * ‖t • u‖ ≤ 1 := by
          have := mul_le_mul_of_nonneg_left htu (by positivity : (0 : ℝ) ≤ 2 * τ⁻¹)
          have h2 : 2 * τ⁻¹ * ((1 / 24 : ℝ) * τ) = 1 / 12 := by field_simp [hτ.ne']; norm_num
          linarith
        exact (ContinuousLinearMap.le_opNorm _ _).trans
          ((mul_le_mul_of_nonneg_right ((hDg_bound (t • u) htB).trans h1)
            (norm_nonneg u)).trans_eq (one_mul _))
      have hdg_sq : ‖fderiv ℝ g (t • u) u‖ ^ 2 ≤ ‖u‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hdg 2
      linarith
    have hterm1 : |TauCeti.Manifold.hessian I p z (X z) (X z)| ≤ 2 * G₂ * ‖u‖ ^ 2 := by
      calc |TauCeti.Manifold.hessian I p z (X z) (X z)| ≤ G₂ * ‖X z‖ * ‖X z‖ := hp_h z (X z) (X z)
        _ = G₂ * ‖X z‖ ^ 2 := by ring
        _ ≤ G₂ * (2 * ‖u‖ ^ 2) := mul_le_mul_of_nonneg_left hX_norm hG₂
        _ = 2 * G₂ * ‖u‖ ^ 2 := by ring
    have hterm2 : |mvfderiv I p z w| ≤ 2 * τ⁻¹ * G₁ * ‖u‖ ^ 2 := by
      rw [← TauCeti.Manifold.inner_mgradient (I := I)]
      have hcs : |⟪TauCeti.Manifold.mgradient I p z, w⟫| ≤
          ‖TauCeti.Manifold.mgradient I p z‖ * ‖w‖ := abs_real_inner_le_norm _ _
      exact (hcs.trans (mul_le_mul (hp_g z) hw_norm (norm_nonneg w) hG₁)).trans_eq (by ring)
    change |mvfderiv I ψ z (X z)| ≤ _
    have hmvf_ψ : mvfderiv I ψ z (X z) =
        TauCeti.Manifold.hessian I p z (X z) (X z) + mvfderiv I p z w := by
      rw [hhess]; dsimp [ψ, w]; ring
    rw [hmvf_ψ]
    calc |TauCeti.Manifold.hessian I p z (X z) (X z) + mvfderiv I p z w|
        ≤ |TauCeti.Manifold.hessian I p z (X z) (X z)| + |mvfderiv I p z w| := abs_add_le _ _
      _ ≤ 2 * G₂ * ‖u‖ ^ 2 + 2 * τ⁻¹ * G₁ * ‖u‖ ^ 2 := add_le_add hterm1 hterm2
      _ = (2 * G₂ + 2 * τ⁻¹ * G₁) * ‖u‖ ^ 2 := by ring
  have hq'_bound : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖q' t‖ ≤ (2 * G₂ + 2 * τ⁻¹ * G₁) * ‖u‖ ^ 2 := by
    intro t ht
    have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hq'_deriv hq''_bound
      (convex_Icc 0 1) (Set.left_mem_Icc.mpr zero_le_one) ht
    have hq'0 : q' 0 = 0 := by
      have hX0 := hX_mem 0 h0_mem
      have hψ0 : ψ (Φ 0) = mvfderiv I p (Φ 0) (X (Φ 0)) := rfl
      rw [hX0] at hψ0
      dsimp [q']; rw [zero_smul, hψ0, hℓ_apply u, sub_self]
    rw [hq'0, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, sub_zero] at hm
    exact hm.trans (mul_le_of_le_one_right (by positivity)
      (abs_le.mpr ⟨by linarith [ht.1], ht.2⟩))
  have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hq_deriv hq'_bound
    (convex_Icc 0 1) (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
  have hq0 : q 0 = 0 := by simp [q, hΦ0]
  have hq1 : q 1 = p (Φ u) - p x - ℓ u := by simp [q]
  rw [hq0, hq1, sub_zero] at hm; simpa using hm

private lemma tangentProj_ball_diffeo
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [CompactSpace M] [ChartedSpace H M]
    [IsManifold I 2 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {f : M → F} (hf : IsIsometricEmbedding I 𝓘(ℝ, F) 2 f) {τ : ℝ} (hτ : 0 < τ)
    (hreach : ENNReal.ofReal τ ≤ Metric.federerReachEdist (Set.range f)) (x : M) :
    let T_x := embeddedTangentSubspace I f x
    ∃ (U : Set M) (Φ_pd : PartialDiffeomorph 𝓘(ℝ, T_x) I T_x M 2),
      IsOpen U ∧ x ∈ U ∧
      {y : M | ‖f y - f x‖ < (1 / 32 : ℝ) * τ} ⊆ U ∧
      U ⊆ {y : M | ‖f y - f x‖ < (1 / 8 : ℝ) * τ} ∧
      Φ_pd.source = Metric.ball (0 : T_x) ((1 / 24 : ℝ) * τ) ∧
      Φ_pd.target = U ∧ Φ_pd 0 = x ∧
      (∀ u ∈ Metric.ball (0 : T_x) ((1 / 24 : ℝ) * τ),
        T_x.orthogonalProjectionOnto (f (Φ_pd u) - f x) = u) := by
  let _ : Nonempty M := ⟨x⟩
  let T_x := embeddedTangentSubspace I f x
  have : IsManifold I (minSmoothness ℝ 2) M := by
    rw [minSmoothness_of_isRCLikeNormedField]; infer_instance
  let W : Set M := {y : M | ‖f y - f x‖ < (1 / 8 : ℝ) * τ}
  have hW_open : IsOpen W :=
    isOpen_lt ((hf.contMDiff.continuous.sub continuous_const).norm) continuous_const
  let B : Set T_x := Metric.ball (0 : T_x) ((1 / 24 : ℝ) * τ)
  let U : Set M := W ∩ tangentProjectionMap I f x ⁻¹' B
  have hU_open : IsOpen U :=
    hW_open.inter (isOpen_ball.preimage (contMDiff_tangentProjectionMap hf.contMDiff x).continuous)
  have hU_sub_W : U ⊆ W := Set.inter_subset_left
  have hx_W : x ∈ W := by change ‖f x - f x‖ < _; rw [sub_self, norm_zero]; positivity
  have hx_B : tangentProjectionMap I f x x ∈ B := by
    change tangentProjectionMap I f x x ∈ Metric.ball 0 ((1 / 24 : ℝ) * τ)
    rw [Metric.mem_ball, dist_zero_right, tangentProjectionMap_self, norm_zero]
    positivity
  have hinj_diff_W : ∀ z ∈ W, Injective (mvfderiv I (tangentProjectionMap I f x) z) :=
    fun z hz v₁ v₂ hv ↦ by
    have hz_tau : ‖f z - f x‖ ≤ τ / 4 := (le_of_lt hz).trans (by linarith)
    have hproj0 : T_x.starProjection (mvfderiv I f z (v₁ - v₂)) = 0 := by
      rw [← coe_mvfderiv_tangentProjectionMap hf.contMDiff x z (v₁ - v₂), map_sub, hv, sub_self,
        Submodule.coe_zero]
    have hsplit : mvfderiv I f z (v₁ - v₂) = T_xᗮ.starProjection (mvfderiv I f z (v₁ - v₂)) := by
      conv_lhs => rw [← Submodule.starProjection_add_starProjection_orthogonal (K := T_x)
        (mvfderiv I f z (v₁ - v₂)), hproj0, zero_add]
    have h38 : (3 / τ) * ‖f z - f x‖ ≤ 3 / 8 := by
      have h1 := mul_le_mul_of_nonneg_left (le_of_lt hz) (by positivity : (0 : ℝ) ≤ 3 / τ)
      have h2 : (3 / τ) * ((1 / 8 : ℝ) * τ) = 3 / 8 := by field_simp [hτ.ne']
      linarith
    have hle : ‖v₁ - v₂‖ ≤ (3 / 8 : ℝ) * ‖v₁ - v₂‖ := by
      calc ‖v₁ - v₂‖ = ‖T_xᗮ.starProjection (mvfderiv I f z (v₁ - v₂))‖ := by
            rw [← hsplit, norm_mvfderiv_eq_of_isometric hf z]
        _ ≤ (3 / τ) * ‖f z - f x‖ * ‖v₁ - v₂‖ :=
            norm_orthogonalProjection_embeddedTangentSubspace_le_of_reach hf hτ hreach hz_tau
              (v₁ - v₂)
        _ ≤ (3 / 8 : ℝ) * ‖v₁ - v₂‖ := mul_le_mul_of_nonneg_right h38 (norm_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp (by linarith [norm_nonneg (v₁ - v₂)]))
  have hld_W : IsLocalDiffeomorphOn I 𝓘(ℝ, T_x) 2 (tangentProjectionMap I f x) W := fun z ↦
    isLocalDiffeomorphAt_tangentProjectionMap_of_injective hf x z.1 (hinj_diff_W z.1 z.2)
  have hinj_W : Set.InjOn (tangentProjectionMap I f x) W := fun z₁ hz₁ z₂ hz₂ hproj ↦ by
    set δ : F := f z₂ - f z₁
    have hδ_lt : ‖δ‖ < (1 / 4 : ℝ) * τ := by
      have htri := norm_sub_le (f z₂ - f x) (f z₁ - f x)
      rw [show (f z₂ - f x) - (f z₁ - f x) = δ from by dsimp [δ]; abel] at htri
      have h1 : ‖f z₁ - f x‖ < (1 / 8 : ℝ) * τ := hz₁
      have h2 : ‖f z₂ - f x‖ < (1 / 8 : ℝ) * τ := hz₂
      linarith
    have hδ_orth : δ ∈ T_xᗮ := by
      have hp : T_x.starProjection δ = 0 := by
        have h0 :
            (tangentProjectionMap I f x z₂ : F) - (tangentProjectionMap I f x z₁ : F) = 0 := by
          rw [hproj, sub_self]
        rwa [tangentProjectionMap_def, tangentProjectionMap_def,
          Submodule.coe_orthogonalProjectionOnto_apply,
          Submodule.coe_orthogonalProjectionOnto_apply, ← map_sub,
          show (f z₂ - f x) - (f z₁ - f x) = δ from by dsimp [δ]; abel] at h0
      exact Submodule.orthogonalProjectionOnto_eq_zero_iff.mp
        (Subtype.ext (by rwa [Submodule.coe_orthogonalProjectionOnto_apply, Submodule.coe_zero]))
    have hTz₁_orth : ‖(embeddedTangentSubspace I f z₁)ᗮ.starProjection δ‖ ≤ (1 / 8 : ℝ) * ‖δ‖ := by
      have hb := norm_orthogonalProjection_sub_le_of_reach_of_isIsometricEmbedding one_le_two hf
        hτ hreach z₁ z₂
      have h1 : ‖δ‖ / (2 * τ) ≤ (1 / 8 : ℝ) := by rw [div_le_iff₀ (by positivity)]; linarith
      calc ‖(embeddedTangentSubspace I f z₁)ᗮ.starProjection δ‖ ≤ ‖δ‖ ^ 2 / (2 * τ) := hb
        _ = (‖δ‖ / (2 * τ)) * ‖δ‖ := by ring
        _ ≤ (1 / 8 : ℝ) * ‖δ‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    set u_tan : F := (embeddedTangentSubspace I f z₁).starProjection δ
    obtain ⟨u₁, hu₁⟩ := (mem_embeddedTangentSubspace_iff (I := I) (f := f) (x := z₁)).mp
      (Submodule.starProjection_apply_mem _ δ)
    have hu₁_norm : ‖u₁‖ ≤ ‖δ‖ := by
      rw [← norm_mvfderiv_eq_of_isometric hf z₁ u₁, hu₁]
      exact (embeddedTangentSubspace I f z₁).norm_starProjection_apply_le δ
    have hTx_tan : ‖T_xᗮ.starProjection u_tan‖ ≤ (3 / 8 : ℝ) * ‖δ‖ := by
      have hb := norm_orthogonalProjection_embeddedTangentSubspace_le_of_reach hf hτ hreach
        ((le_of_lt hz₁).trans (by linarith)) u₁
      rw [hu₁] at hb
      have h38 : (3 / τ) * ‖f z₁ - f x‖ ≤ 3 / 8 := by
        have h1 := mul_le_mul_of_nonneg_left (le_of_lt hz₁) (by positivity : (0 : ℝ) ≤ 3 / τ)
        have h2 : (3 / τ) * ((1 / 8 : ℝ) * τ) = 3 / 8 := by field_simp [hτ.ne']
        linarith
      calc ‖T_xᗮ.starProjection u_tan‖ ≤ (3 / τ) * ‖f z₁ - f x‖ * ‖u₁‖ := hb
        _ ≤ (3 / 8 : ℝ) * ‖δ‖ := mul_le_mul h38 hu₁_norm (norm_nonneg _) (by positivity)
    have hδ_le_half : ‖δ‖ ≤ (1 / 2 : ℝ) * ‖δ‖ := by
      have h1 : δ = T_xᗮ.starProjection u_tan +
          T_xᗮ.starProjection ((embeddedTangentSubspace I f z₁)ᗮ.starProjection δ) := by
        conv_lhs => rw [← Submodule.starProjection_eq_self_iff.mpr hδ_orth,
          ← Submodule.starProjection_add_starProjection_orthogonal
            (K := embeddedTangentSubspace I f z₁) δ, map_add]
      calc ‖δ‖ = ‖T_xᗮ.starProjection u_tan +
            T_xᗮ.starProjection ((embeddedTangentSubspace I f z₁)ᗮ.starProjection δ)‖ :=
          congrArg norm h1
        _ ≤ ‖T_xᗮ.starProjection u_tan‖ +
            ‖T_xᗮ.starProjection ((embeddedTangentSubspace I f z₁)ᗮ.starProjection δ)‖ :=
          norm_add_le _ _
        _ ≤ (3 / 8 : ℝ) * ‖δ‖ + (1 / 8 : ℝ) * ‖δ‖ :=
            add_le_add hTx_tan ((T_xᗮ.norm_starProjection_apply_le _).trans hTz₁_orth)
        _ = (1 / 2 : ℝ) * ‖δ‖ := by ring
    exact (hf.injective (sub_eq_zero.mp (norm_eq_zero.mp (by linarith [norm_nonneg δ])))).symm
  have hB_sub_img : B ⊆ tangentProjectionMap I f x '' W := by
    let C : Set B := {u | (u : T_x) ∈ tangentProjectionMap I f x '' W}
    have hB_preconn : PreconnectedSpace B :=
      isPreconnected_iff_preconnectedSpace.mp
        ((convex_ball (0 : T_x) ((1 / 24 : ℝ) * τ)).isPreconnected)
    have hC_open : IsOpen C :=
      (hld_W.isLocalHomeomorphOn.isOpen_image hW_open).preimage continuous_subtype_val
    have hC_closed : IsClosed C := by
      let K_M : Set M := {z : M | ‖f z - f x‖ ≤ (1 / 12 : ℝ) * τ}
      have hK_compact : IsCompact K_M :=
        (isClosed_le ((hf.contMDiff.continuous.sub continuous_const).norm)
          continuous_const).isCompact
      have himg_closed : IsClosed (tangentProjectionMap I f x '' K_M) :=
        (hK_compact.image (contMDiff_tangentProjectionMap hf.contMDiff x).continuous).isClosed
      have hC_eq : C = Subtype.val ⁻¹' (tangentProjectionMap I f x '' K_M) := by
        ext ⟨u, huB⟩; constructor
        · rintro ⟨z, hzW, hzu⟩
          have hz_proj_norm : ‖tangentProjectionMap I f x z‖ < (1 / 24 : ℝ) * τ := by
            have huB' : ‖u‖ < (1 / 24 : ℝ) * τ := by
              simpa [B, Metric.mem_ball, dist_zero_right] using huB
            rw [hzu]; exact huB'
          have hz_orth := norm_orthogonalProjection_sub_le_of_reach_of_isIsometricEmbedding
            one_le_two hf hτ hreach x z
          have hfz_lt : ‖f z - f x‖ ≤ (1 / 12 : ℝ) * τ := by
            have h_est : ‖f z - f x‖ ≤ ‖tangentProjectionMap I f x z‖ +
                ‖T_xᗮ.starProjection (f z - f x)‖ := by
              have hsum := T_x.starProjection_add_starProjection_orthogonal (f z - f x)
              rw [← Submodule.norm_coe (tangentProjectionMap I f x z), tangentProjectionMap_def,
                Submodule.coe_orthogonalProjectionOnto_apply]
              calc ‖f z - f x‖ = ‖T_x.starProjection (f z - f x) +
                    T_xᗮ.starProjection (f z - f x)‖ := by rw [hsum]
                _ ≤ _ := norm_add_le _ _
            have horth_lin :
                ‖T_xᗮ.starProjection (f z - f x)‖ ≤ (1 / 16 : ℝ) * ‖f z - f x‖ := by
              have hzW' : ‖f z - f x‖ < (1 / 8 : ℝ) * τ := hzW
              have h1 : ‖f z - f x‖ / (2 * τ) ≤ 1 / 16 := by
                rw [div_le_iff₀ (by positivity)]; linarith
              calc ‖T_xᗮ.starProjection (f z - f x)‖ ≤ ‖f z - f x‖ ^ 2 / (2 * τ) := hz_orth
                _ = (‖f z - f x‖ / (2 * τ)) * ‖f z - f x‖ := by ring
                _ ≤ (1 / 16 : ℝ) * ‖f z - f x‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
            linarith
          exact ⟨z, hfz_lt, hzu⟩
        · rintro ⟨z, hzK, hzu⟩
          have hzK' : ‖f z - f x‖ ≤ (1 / 12 : ℝ) * τ := hzK
          exact ⟨z, hzK'.trans_lt (by linarith), hzu⟩
      rw [hC_eq]; exact himg_closed.preimage continuous_subtype_val
    have h0_mem_B : (0 : T_x) ∈ B := by rw [Metric.mem_ball, dist_zero_right, norm_zero]; positivity
    have hC_univ : C = Set.univ :=
      IsClopen.eq_univ ⟨hC_closed, hC_open⟩
        ⟨⟨0, h0_mem_B⟩, ⟨x, hx_W, tangentProjectionMap_self I f x⟩⟩
    intro u huB; exact Set.eq_univ_iff_forall.mp hC_univ ⟨u, huB⟩
  have himg_U : tangentProjectionMap I f x '' U = B := by
    ext u; constructor
    · rintro ⟨z, ⟨-, hzB⟩, rfl⟩; exact hzB
    · intro huB; obtain ⟨z, hzW, rfl⟩ := hB_sub_img huB; exact ⟨z, ⟨hzW, huB⟩, rfl⟩
  have hU_sub_r1 : {y : M | ‖f y - f x‖ < (1 / 32 : ℝ) * τ} ⊆ U := fun y hy ↦ by
    have hy' : ‖f y - f x‖ < (1 / 32 : ℝ) * τ := hy
    refine ⟨hy'.trans (by linarith), ?_⟩
    rw [Set.mem_preimage, Metric.mem_ball, dist_zero_right]
    have hproj_le : ‖tangentProjectionMap I f x y‖ ≤ ‖f y - f x‖ := by
      rw [← Submodule.norm_coe, tangentProjectionMap_def,
        Submodule.coe_orthogonalProjectionOnto_apply]
      exact T_x.norm_starProjection_apply_le (f y - f x)
    linarith
  let hld_U : IsLocalDiffeomorphOn I 𝓘(ℝ, T_x) 2 (tangentProjectionMap I f x) U :=
    fun z ↦ hld_W ⟨z.1, hU_sub_W z.2⟩
  let Ψ : PartialDiffeomorph I 𝓘(ℝ, T_x) M T_x 2 :=
    hld_U.partialDiffeomorphOfInjOn hU_open (hinj_W.mono hU_sub_W)
  let Φ_pd : PartialDiffeomorph 𝓘(ℝ, T_x) I T_x M 2 := Ψ.symm
  have hΦ_src : Φ_pd.source = B := by
    change Ψ.toPartialEquiv.symm.source = B
    rw [PartialEquiv.symm_source, show Ψ.target = B from by
      dsimp [Ψ]; rw [hld_U.partialDiffeomorphOfInjOn_target, himg_U]]
  have hΦ_tgt : Φ_pd.target = U := by
    change Ψ.toPartialEquiv.symm.target = U
    rw [PartialEquiv.symm_target]
    exact hld_U.partialDiffeomorphOfInjOn_source hU_open (hinj_W.mono hU_sub_W)
  have hΦ0 : Φ_pd 0 = x := by
    have hx_tgt : x ∈ Ψ.source := by
      dsimp [Ψ]; rw [hld_U.partialDiffeomorphOfInjOn_source]; exact ⟨hx_W, hx_B⟩
    have h0_eq : Ψ x = 0 := by
      change (hld_U.partialDiffeomorphOfInjOn hU_open (hinj_W.mono hU_sub_W)) x = 0
      rw [hld_U.coe_partialDiffeomorphOfInjOn, tangentProjectionMap_self]
    change Ψ.toPartialEquiv.symm 0 = x
    rw [← h0_eq]; exact Ψ.toPartialEquiv.left_inv hx_tgt
  have hsec : ∀ u ∈ B, T_x.orthogonalProjectionOnto (f (Φ_pd u) - f x) = u := fun u hu ↦ by
    have hu_src : u ∈ Ψ.target := by
      dsimp [Ψ]; rw [hld_U.partialDiffeomorphOfInjOn_target, himg_U]; exact hu
    have hinv := Ψ.toPartialEquiv.right_inv hu_src
    change (hld_U.partialDiffeomorphOfInjOn hU_open (hinj_W.mono hU_sub_W)) (Φ_pd u) = u at hinv
    rw [hld_U.coe_partialDiffeomorphOfInjOn, tangentProjectionMap_def] at hinv
    exact hinv
  exact ⟨U, Φ_pd, hU_open, ⟨hx_W, hx_B⟩, hU_sub_r1, hU_sub_W, hΦ_src, hΦ_tgt, hΦ0, hsec⟩

private lemma local_graph_g_bounds
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [CompactSpace M] [ChartedSpace H M] [IsManifold I 2 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {f : M → F} (hf : IsIsometricEmbedding I 𝓘(ℝ, F) 2 f) {τ : ℝ} (hτ : 0 < τ)
    (hreach : ENNReal.ofReal τ ≤ Metric.federerReachEdist (Set.range f)) (x : M)
    {Φ : embeddedTangentSubspace I f x → M}
    (hΦ_cmd : ContMDiffOn 𝓘(ℝ, embeddedTangentSubspace I f x) I 2 Φ
      (Metric.ball (0 : embeddedTangentSubspace I f x) ((1 / 24 : ℝ) * τ)))
    (hΦ0 : Φ 0 = x)
    (hΦ_W : ∀ v ∈ Metric.ball (0 : embeddedTangentSubspace I f x) ((1 / 24 : ℝ) * τ),
      ‖f (Φ v) - f x‖ < (1 / 8 : ℝ) * τ)
    (hsec : ∀ v ∈ Metric.ball (0 : embeddedTangentSubspace I f x) ((1 / 24 : ℝ) * τ),
      (embeddedTangentSubspace I f x).orthogonalProjectionOnto (f (Φ v) - f x) = v) :
    let T_x := embeddedTangentSubspace I f x
    let B : Set T_x := Metric.ball (0 : T_x) ((1 / 24 : ℝ) * τ)
    let g : T_x → F := fun u ↦ T_xᗮ.starProjection (f (Φ u) - f x)
    g 0 = 0 ∧ ContDiffOn ℝ 2 g B ∧
      (∀ u ∈ B, g u ∈ T_xᗮ ∧ f (Φ u) = f x + (u : F) + g u ∧
        ‖g u‖ ≤ τ⁻¹ * ‖u‖ ^ 2 ∧ ‖fderiv ℝ g u‖ ≤ 2 * τ⁻¹ * ‖u‖ ∧
        ‖fderiv ℝ (fderiv ℝ g) u‖ ≤ 2 * τ⁻¹) ∧
      (∀ v ∈ B, ∀ w : T_x, fderiv ℝ g v w ∈ T_xᗮ ∧
        mvfderiv I f (Φ v) (reachGraphDifferential I Φ v w) = (w : F) + fderiv ℝ g v w ∧
        ‖reachGraphDifferential I Φ v w‖ ^ 2 = ‖w‖ ^ 2 + ‖fderiv ℝ g v w‖ ^ 2) := by
  let T_x := embeddedTangentSubspace I f x
  let _ := Submodule.normedSpace (𝕜 := ℝ) T_x
  let B : Set T_x := Metric.ball (0 : T_x) ((1 / 24 : ℝ) * τ)
  let g : T_x → F := fun u ↦ T_xᗮ.starProjection (f (Φ u) - f x)
  have hTx_dim : Module.finrank ℝ T_x = Module.finrank ℝ E :=
    finrank_embeddedTangentSubspace_of_isIsometricImmersion hf.isIsometricImmersion x
  have hg0 : g 0 = 0 := by simp [g, hΦ0]
  obtain ⟨hg_cd, hdecomp, hjet, -, hD2g⟩ :=
    localGraphCurvatureBounds hf hτ hreach x hTx_dim isOpen_ball hΦ_cmd hsec
  have hD2g_op : ∀ v ∈ B, ‖fderiv ℝ (fderiv ℝ g) v‖ ≤ 2 * τ⁻¹ := fun v hv ↦ by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w₁ ↦
      ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (by positivity) (norm_nonneg w₁))
        fun w₂ ↦ hD2g v hv (fun w' ↦ ?_) w₁ w₂
    have hv_W : ‖f (Φ v) - f x‖ < (1 / 8 : ℝ) * τ := hΦ_W v hv
    have hj := hjet v hv w'
    have hb := norm_orthogonalProjection_embeddedTangentSubspace_le_of_reach hf hτ hreach
      ((le_of_lt hv_W).trans (by linarith)) (reachGraphDifferential I Φ v w')
    rw [hj.2.1] at hb
    have hp1 : T_xᗮ.starProjection ((w' : F) + fderiv ℝ g v w') = fderiv ℝ g v w' := by
      rw [map_add, (Submodule.starProjection_apply_eq_zero_iff T_xᗮ).mpr
        (Submodule.le_orthogonal_orthogonal T_x w'.2), zero_add,
        Submodule.starProjection_eq_self_iff.mpr hj.1]
    rw [hp1] at hb
    have h38 : (3 / τ) * ‖f (Φ v) - f x‖ ≤ 3 / 8 := by
      have h1 := mul_le_mul_of_nonneg_left (le_of_lt hv_W) (by positivity : (0 : ℝ) ≤ 3 / τ)
      have h2 : (3 / τ) * ((1 / 8 : ℝ) * τ) = 3 / 8 := by field_simp [hτ.ne']
      linarith
    have hdg_le_gd : ‖fderiv ℝ g v w'‖ ≤ (3 / 8 : ℝ) * ‖reachGraphDifferential I Φ v w'‖ :=
      hb.trans (mul_le_mul_of_nonneg_right h38 (norm_nonneg _))
    have hsq : ‖fderiv ℝ g v w'‖ ^ 2 ≤ (9 / 64 : ℝ) * (‖w'‖ ^ 2 + ‖fderiv ℝ g v w'‖ ^ 2) := by
      have hp := pow_le_pow_left₀ (norm_nonneg _) hdg_le_gd 2
      rw [mul_pow, hj.2.2] at hp; nlinarith
    have hsq2 : ‖fderiv ℝ g v w'‖ ^ 2 ≤ ((3 / 5 : ℝ) * ‖w'‖) ^ 2 := by nlinarith
    nlinarith [norm_nonneg (fderiv ℝ g v w'), norm_nonneg w']
  have hDg_bound : ∀ u ∈ B, ‖fderiv ℝ g u‖ ≤ 2 * τ⁻¹ * ‖u‖ := fun u hu ↦ by
    have hdiff_B : ∀ v ∈ B, DifferentiableAt ℝ (fderiv ℝ g) v := fun v hv ↦
      (((hg_cd.contDiffAt (isOpen_ball.mem_nhds hv)).fderiv_right (m := 1) le_rfl).differentiableAt
        one_ne_zero)
    have hDg0 : fderiv ℝ g 0 = 0 := by
      ext w'
      have h0_mem_B : (0 : T_x) ∈ B := by
        rw [Metric.mem_ball, dist_zero_right, norm_zero]; positivity
      have hj := hjet 0 h0_mem_B w'
      have hgd_mem : mvfderiv I f (Φ 0) (reachGraphDifferential I Φ 0 w') ∈ T_x := by
        rw [hΦ0]; exact mvfderiv_mem_embeddedTangentSubspace I f x _
      rw [hj.2.1] at hgd_mem
      have horth := T_x.sub_mem hgd_mem w'.2; rw [add_sub_cancel_left] at horth
      exact Submodule.disjoint_def.mp T_x.orthogonal_disjoint _ horth hj.1
    have hdiff_cvx := Convex.norm_image_sub_le_of_norm_fderiv_le hdiff_B hD2g_op
      (convex_ball (0 : T_x) ((1 / 24 : ℝ) * τ))
      (by rw [Metric.mem_ball, dist_zero_right, norm_zero]; positivity) hu
    rwa [hDg0, sub_zero, sub_zero] at hdiff_cvx
  have hg_bound : ∀ u ∈ B, ‖g u‖ ≤ τ⁻¹ * ‖u‖ ^ 2 := fun u hu ↦ by
    have huB : ‖u‖ < (1 / 24 : ℝ) * τ := by simpa [B, Metric.mem_ball, dist_zero_right] using hu
    have hmem_seg : ∀ t ∈ Set.Icc (0 : ℝ) 1, t • u ∈ B := fun t ht ↦ by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg u) ht.2).trans_lt huB
    have hgc : ContinuousOn (fun t : ℝ ↦ g (t • u)) (Set.Icc 0 1) :=
      (hg_cd.continuousOn).comp (continuous_id.smul continuous_const).continuousOn hmem_seg
    have hgd : ∀ t ∈ Set.Ico (0 : ℝ) 1,
        HasDerivWithinAt (fun s : ℝ ↦ g (s • u)) (fderiv ℝ g (t • u) u) (Set.Ici t) t :=
      fun t ht ↦ by
        have hdiff_t := (hg_cd.contDiffAt (isOpen_ball.mem_nhds
          (hmem_seg t ⟨ht.1, ht.2.le⟩))).differentiableAt two_ne_zero
        have hline_t : HasDerivAt (fun s : ℝ ↦ s • u) u t := by
          simpa using (hasDerivAt_id t).smul_const u
        exact (by simpa only [Function.comp_def] using
          hdiff_t.hasFDerivAt.comp_hasDerivAt t hline_t :
          HasDerivAt (fun s ↦ g (s • u)) (fderiv ℝ g (t • u) u) t).hasDerivWithinAt
    have hB_deriv : ∀ t : ℝ,
        HasDerivAt (fun s : ℝ ↦ (τ⁻¹ * ‖u‖ ^ 2) * s ^ 2) ((2 * τ⁻¹ * ‖u‖ ^ 2) * t) t :=
      fun t ↦ by
        convert ((hasDerivAt_pow 2 t).const_mul (τ⁻¹ * ‖u‖ ^ 2)) using 1
        simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring
    have hbound : ∀ t ∈ Set.Ico (0 : ℝ) 1, ‖fderiv ℝ g (t • u) u‖ ≤ 2 * τ⁻¹ * ‖u‖ ^ 2 * t :=
      fun t ht ↦ by
      calc ‖fderiv ℝ g (t • u) u‖
          ≤ ‖fderiv ℝ g (t • u)‖ * ‖u‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (2 * τ⁻¹ * ‖t • u‖) * ‖u‖ :=
            mul_le_mul_of_nonneg_right (hDg_bound (t • u) (hmem_seg t ⟨ht.1, ht.2.le⟩))
              (norm_nonneg u)
        _ = 2 * τ⁻¹ * ‖u‖ ^ 2 * t := by rw [norm_smul, Real.norm_of_nonneg ht.1]; ring
    simpa [mul_assoc] using image_norm_le_of_norm_deriv_right_le_deriv_boundary hgc hgd
      (by simp [hg0]) hB_deriv hbound (x := 1) ⟨zero_le_one, le_rfl⟩
  exact ⟨hg0, hg_cd, fun u hu ↦ ⟨(hdecomp u hu).1, (hdecomp u hu).2, hg_bound u hu,
    hDg_bound u hu, hD2g_op u hu⟩, hjet⟩

private lemma local_graph_jacobian_and_cov
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [CompactSpace M] [ChartedSpace H M]
    [IsManifold I 2 M] [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {f : M → F} (hf : IsIsometricEmbedding I 𝓘(ℝ, F) 2 f) {τ : ℝ} (hτ : 0 < τ) (x : M)
    {U : Set M} (Φ_pd : PartialDiffeomorph 𝓘(ℝ, embeddedTangentSubspace I f x) I
      (embeddedTangentSubspace I f x) M 2)
    (g : embeddedTangentSubspace I f x → F)
    (hΦ_src : Φ_pd.source = Metric.ball (0 : embeddedTangentSubspace I f x) ((1 / 24 : ℝ) * τ))
    (hΦ_tgt : Φ_pd.target = U)
    (hDg_bound : ∀ u ∈ Metric.ball (0 : embeddedTangentSubspace I f x) ((1 / 24 : ℝ) * τ),
      ‖fderiv ℝ g u‖ ≤ 2 * τ⁻¹ * ‖u‖)
    (hjet : ∀ v ∈ Metric.ball (0 : embeddedTangentSubspace I f x) ((1 / 24 : ℝ) * τ),
      ∀ w : embeddedTangentSubspace I f x, fderiv ℝ g v w ∈ (embeddedTangentSubspace I f x)ᗮ ∧
        mvfderiv I f (Φ_pd v) (reachGraphDifferential I Φ_pd v w) = (w : F) + fderiv ℝ g v w ∧
        ‖reachGraphDifferential I Φ_pd v w‖ ^ 2 = ‖w‖ ^ 2 + ‖fderiv ℝ g v w‖ ^ 2)
    [MeasurableSpace (embeddedTangentSubspace I f x)]
    [BorelSpace (embeddedTangentSubspace I f x)] :
    let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
      (IB := I) (n := 1) (F := E) (V := fun x : M ↦ TangentSpace I x)
    ∃ J : embeddedTangentSubspace I f x → ℝ, Measurable J ∧
      (∀ u ∈ Metric.ball (0 : embeddedTangentSubspace I f x) ((1 / 24 : ℝ) * τ),
        1 ≤ J u ∧ J u ≤ 1 + reachJacobianConst (Module.finrank ℝ E) * τ⁻¹ ^ 2 * ‖u‖ ^ 2) ∧
      (∀ φ : M → ℝ, IntegrableOn φ U (TauCeti.riemannianVolume I M) →
        ∫ y in U, φ y ∂TauCeti.riemannianVolume I M =
          ∫ u in Metric.ball (0 : embeddedTangentSubspace I f x) ((1 / 24 : ℝ) * τ),
            J u * φ (Φ_pd u)) := by
  let T_x := embeddedTangentSubspace I f x
  let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := I) (n := 1) (F := E) (V := fun x : M ↦ TangentSpace I x)
  let B : Set T_x := Metric.ball (0 : T_x) ((1 / 24 : ℝ) * τ)
  let Φ : T_x → M := Φ_pd
  have hTx_dim : Module.finrank ℝ T_x = Module.finrank ℝ E :=
    finrank_embeddedTangentSubspace_of_isIsometricImmersion hf.isIsometricImmersion x
  have hΦ_cmd : ContMDiffOn 𝓘(ℝ, T_x) I 2 Φ B := by
    dsimp [Φ, B]; rw [← hΦ_src]; exact Φ_pd.contMDiffOn_toFun
  let b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ T_x :=
    (stdOrthonormalBasis ℝ T_x).reindex (finCongr hTx_dim)
  classical
  let J : T_x → ℝ :=
    B.piecewise (TauCeti.riemannianJacobian (I := I) b.toBasis Φ) (fun _ ↦ 0)
  have hJ_meas : Measurable J :=
    ContinuousOn.measurable_piecewise
      (TauCeti.continuousOn_riemannianJacobian b.toBasis (hΦ_cmd.of_le one_le_two) isOpen_ball)
      continuousOn_const measurableSet_ball
  have hJ_bounds : ∀ u ∈ B, 1 ≤ J u ∧
      J u ≤ 1 + reachJacobianConst (Module.finrank ℝ E) * τ⁻¹ ^ 2 * ‖u‖ ^ 2 := fun u hu ↦ by
    rw [show J u = TauCeti.riemannianJacobian (I := I) b.toBasis Φ u from
      Set.piecewise_eq_of_mem B _ _ hu, TauCeti.riemannianJacobian_eq_sqrt_det_gram]
    have hgram_eq : Matrix.gram ℝ (fun i ↦ mfderiv 𝓘(ℝ, T_x) I Φ u (b.toBasis i)) =
        (1 : Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ) +
          Matrix.gram ℝ (fun i ↦ fderiv ℝ g u (b i)) := by
      ext i j; rw [Matrix.gram_apply, Matrix.add_apply, Matrix.one_apply, Matrix.gram_apply]
      have hGD : ∀ w : T_x, reachGraphDifferential I Φ u w = mfderiv 𝓘(ℝ, T_x) I Φ u w :=
        fun w ↦ reachGraphDifferential_apply I Φ u w
      have hbi : (b.toBasis i : T_x) = b i := rfl
      have hbj : (b.toBasis j : T_x) = b j := rfl
      have hi_eq : mvfderiv I f (Φ u) (mfderiv 𝓘(ℝ, T_x) I Φ u (b.toBasis i)) =
          (b i : F) + fderiv ℝ g u (b i) := by
        rw [hbi, ← hGD (b i)]; exact (hjet u hu (b i)).2.1
      have hj_eq : mvfderiv I f (Φ u) (mfderiv 𝓘(ℝ, T_x) I Φ u (b.toBasis j)) =
          (b j : F) + fderiv ℝ g u (b j) := by
        rw [hbj, ← hGD (b j)]; exact (hjet u hu (b j)).2.1
      have hinner_eq :
          ⟪mfderiv 𝓘(ℝ, T_x) I Φ u (b.toBasis i), mfderiv 𝓘(ℝ, T_x) I Φ u (b.toBasis j)⟫ =
          ⟪(b i : F) + fderiv ℝ g u (b i), (b j : F) + fderiv ℝ g u (b j)⟫ := by
        have hisom := hf.inner_mfderiv (Φ u)
          (mfderiv 𝓘(ℝ, T_x) I Φ u (b.toBasis i)) (mfderiv 𝓘(ℝ, T_x) I Φ u (b.toBasis j))
        have h1 : ⟪mvfderiv I f (Φ u) (mfderiv 𝓘(ℝ, T_x) I Φ u (b.toBasis i)),
            mvfderiv I f (Φ u) (mfderiv 𝓘(ℝ, T_x) I Φ u (b.toBasis j))⟫ =
            ⟪mfderiv 𝓘(ℝ, T_x) I Φ u (b.toBasis i), mfderiv 𝓘(ℝ, T_x) I Φ u (b.toBasis j)⟫ := by
          simpa [PaperLib.Geometry.Riemannian.inner_mfderiv_eq_inner_mvfderiv] using hisom
        rw [← h1, hi_eq, hj_eq]
      have horth_ij : ⟪(b i : F), fderiv ℝ g u (b j)⟫ = 0 :=
        (Submodule.mem_orthogonal T_x _).mp (hjet u hu (b j)).1 (b i) (b i).2
      have horth_ji : ⟪fderiv ℝ g u (b i), (b j : F)⟫ = 0 := by
        rw [real_inner_comm]
        exact (Submodule.mem_orthogonal T_x _).mp (hjet u hu (b i)).1 (b j) (b j).2
      have hbij : ⟪(b i : F), (b j : F)⟫ = if i = j then 1 else 0 := by
        change ⟪b i, b j⟫ = _; rw [orthonormal_iff_ite.mp b.orthonormal i j]
      change ⟪mfderiv 𝓘(ℝ, T_x) I Φ u (b.toBasis i), mfderiv 𝓘(ℝ, T_x) I Φ u (b.toBasis j)⟫ = _
      rw [show ⟪mfderiv 𝓘(ℝ, T_x) I Φ u (b.toBasis i), mfderiv 𝓘(ℝ, T_x) I Φ u (b.toBasis j)⟫ =
          ⟪(b i : F) + fderiv ℝ g u (b i), (b j : F) + fderiv ℝ g u (b j)⟫ from hinner_eq,
        inner_add_left, inner_add_right, inner_add_right, horth_ij, horth_ji, hbij]
      split_ifs <;> ring
    change 1 ≤ Real.sqrt (Matrix.gram ℝ _).det ∧ _; rw [hgram_eq]
    have huB : ‖u‖ < (1 / 24 : ℝ) * τ := by simpa [B, Metric.mem_ball, dist_zero_right] using hu
    have hDg_le2 : ‖fderiv ℝ g u‖ ≤ 2 := by
      have h1 := mul_le_mul_of_nonneg_left huB.le (by positivity : (0 : ℝ) ≤ 2 * τ⁻¹)
      have h2 : 2 * τ⁻¹ * ((1 / 24 : ℝ) * τ) = 1 / 12 := by field_simp [hτ.ne']; norm_num
      linarith [hDg_bound u hu]
    obtain ⟨h1, h2⟩ := sqrt_det_one_add_gram_le (fderiv ℝ g u) hDg_le2 b
    refine ⟨h1, h2.trans ?_⟩
    have hDg_sq : ‖fderiv ℝ g u‖ ^ 2 ≤ 4 * τ⁻¹ ^ 2 * ‖u‖ ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) (hDg_bound u hu) 2).trans_eq (by ring)
    have hmul : ((Module.finrank ℝ E : ℝ) ^ 2 * (1 + 4 * (Module.finrank ℝ E : ℝ)) ^
          Module.finrank ℝ E / 2) * ‖fderiv ℝ g u‖ ^ 2 ≤
        (2 * (Module.finrank ℝ E : ℝ) ^ 2 * (1 + 4 * (Module.finrank ℝ E : ℝ)) ^
          Module.finrank ℝ E) * τ⁻¹ ^ 2 * ‖u‖ ^ 2 :=
      (mul_le_mul_of_nonneg_left hDg_sq (by positivity)).trans_eq (by ring)
    have hcj : (2 * (Module.finrank ℝ E : ℝ) ^ 2 * (1 + 4 * (Module.finrank ℝ E : ℝ)) ^
          Module.finrank ℝ E) ≤ reachJacobianConst (Module.finrank ℝ E) := by
      rw [reachJacobianConst_def]; linarith [show (0 : ℝ) ≤ (Module.finrank ℝ E : ℝ) ^ 2 *
        (1 + 4 * (Module.finrank ℝ E : ℝ)) ^ Module.finrank ℝ E by positivity]
    have hmul2 := mul_le_mul_of_nonneg_right hcj (by positivity : (0 : ℝ) ≤ τ⁻¹ ^ 2 * ‖u‖ ^ 2)
    linarith
  have hcov : ∀ φ : M → ℝ, IntegrableOn φ U (TauCeti.riemannianVolume I M) →
      ∫ y in U, φ y ∂TauCeti.riemannianVolume I M = ∫ u in B, J u * φ (Φ u) := fun φ hφ_int ↦ by
    let Φ_pd1 : PartialDiffeomorph 𝓘(ℝ, T_x) I T_x M 1 :=
      { toPartialEquiv := Φ_pd.toPartialEquiv
        open_source := Φ_pd.open_source
        open_target := Φ_pd.open_target
        contMDiffOn_toFun := Φ_pd.contMDiffOn_toFun.of_le (by norm_cast)
        contMDiffOn_invFun := Φ_pd.contMDiffOn_invFun.of_le (by norm_cast) }
    have hmap := Φ_pd1.map_withDensity_riemannianJacobian one_ne_zero b.toBasis
    rw [show Φ_pd1.source = B from hΦ_src, show Φ_pd1.target = U from hΦ_tgt,
      show (Φ_pd1 : T_x → M) = Φ from rfl, b.addHaar_eq_volume] at hmap
    let ρ : T_x → ℝ≥0∞ := fun u ↦
      ENNReal.ofReal (TauCeti.riemannianJacobian (I := I) b.toBasis Φ u)
    let μB : Measure T_x := ((volume : Measure T_x).restrict B).withDensity ρ
    have hΦ_aem : AEMeasurable Φ μB :=
      (Φ_pd.contMDiffOn_toFun.continuousOn.mono hΦ_src.symm.subset |>.aemeasurable
        measurableSet_ball).mono_ac (withDensity_absolutelyContinuous _ _)
    have hint_eq := integral_map hΦ_aem (by rw [hmap]; exact hφ_int.aestronglyMeasurable)
    rw [hmap] at hint_eq
    have hρ_aem : AEMeasurable ρ ((volume : Measure T_x).restrict B) :=
      (ENNReal.continuous_ofReal.comp_continuousOn
        (TauCeti.continuousOn_riemannianJacobian b.toBasis
          (hΦ_cmd.of_le one_le_two) isOpen_ball)).aemeasurable measurableSet_ball
    change ∫ y in U, φ y ∂TauCeti.riemannianVolume I M =
      ∫ u, φ (Φ u) ∂(((volume : Measure T_x).restrict B).withDensity ρ) at hint_eq
    rw [hint_eq, integral_withDensity_eq_integral_toReal_smul₀ hρ_aem
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine setIntegral_congr_fun measurableSet_ball fun u hu ↦ ?_
    simp only [ρ, ENNReal.toReal_ofReal (TauCeti.riemannianJacobian_nonneg _ _ _), smul_eq_mul, J,
      Set.piecewise_eq_of_mem B _ _ hu]
  exact ⟨J, hJ_meas, hJ_bounds, hcov⟩

/-- **Pointwise local tangent-plane graph parameterization at `x : M`**: around any point `x : M`
on a compact boundaryless $C^2$ Riemannian submanifold $f \colon M \to F$ with reach $\ge \tau > 0$,
orthogonal projection onto $T_x^{\mathrm{emb}} f$ induces a $C^2$ inverse chart $\Phi$ on
$B(0, \tau / 24)$ with image $U$, explicit $C^2$ normal remainder $g$, Riemannian Jacobian
distortion $1 \le J(u) \le 1 + C_J(d) \tau^{-2} \|u\|^2$, integral change of variables, and
pullback Taylor control for $C^2$ scalar functions. -/
theorem reach_local_graph_at
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [CompactSpace M] [ChartedSpace H M]
    [IsManifold I 2 M] [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {f : M → F} (hf : IsIsometricEmbedding I 𝓘(ℝ, F) 2 f) {τ : ℝ} (hτ : 0 < τ)
    (hreach : ENNReal.ofReal τ ≤ Metric.federerReachEdist (Set.range f)) (x : M) :
    let T_x := embeddedTangentSubspace I f x
    let _ : MeasurableSpace T_x := borel T_x
    let _ : BorelSpace T_x := ⟨rfl⟩
    let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
      (IB := I) (n := 1) (F := E) (V := fun x : M ↦ TangentSpace I x)
    ∃ (U : Set M) (Φ : T_x → M) (g : T_x → F) (J : T_x → ℝ),
      IsOpen U ∧ MeasurableSet U ∧ x ∈ U ∧
      {y : M | ‖f y - f x‖ < (1 / 32 : ℝ) * τ} ⊆ U ∧
      U ⊆ {y : M | ‖f y - f x‖ < (1 / 8 : ℝ) * τ} ∧
      Set.BijOn Φ (Metric.ball (0 : T_x) ((1 / 24 : ℝ) * τ)) U ∧
      Φ 0 = x ∧ g 0 = 0 ∧
      ContMDiffOn 𝓘(ℝ, T_x) I 2 Φ (Metric.ball (0 : T_x) ((1 / 24 : ℝ) * τ)) ∧
      ContDiffOn ℝ 2 g (Metric.ball (0 : T_x) ((1 / 24 : ℝ) * τ)) ∧
      Measurable J ∧
      (∀ u ∈ Metric.ball (0 : T_x) ((1 / 24 : ℝ) * τ),
        g u ∈ T_xᗮ ∧ f (Φ u) = f x + (u : F) + g u ∧
        ‖g u‖ ≤ τ⁻¹ * ‖u‖ ^ 2 ∧ ‖fderiv ℝ g u‖ ≤ 2 * τ⁻¹ * ‖u‖ ∧
        ‖fderiv ℝ (fderiv ℝ g) u‖ ≤ 2 * τ⁻¹ ∧
        1 ≤ J u ∧ J u ≤ 1 + reachJacobianConst (Module.finrank ℝ E) * τ⁻¹ ^ 2 * ‖u‖ ^ 2) ∧
      (∀ φ : M → ℝ, IntegrableOn φ U (TauCeti.riemannianVolume I M) →
        ∫ y in U, φ y ∂TauCeti.riemannianVolume I M =
          ∫ u in Metric.ball (0 : T_x) ((1 / 24 : ℝ) * τ), J u * φ (Φ u)) ∧
      (∀ (p : M → ℝ), ContMDiff I 𝓘(ℝ) 2 p → ∀ {G₁ G₂ : ℝ}, 0 ≤ G₁ → 0 ≤ G₂ →
        (∀ y, ‖TauCeti.Manifold.mgradient I p y‖ ≤ G₁) →
        (∀ y u v, |TauCeti.Manifold.hessian I p y u v| ≤ G₂ * ‖u‖ * ‖v‖) →
        ∃ ℓ : T_x →L[ℝ] ℝ, ‖ℓ‖ ≤ G₁ ∧
          ∀ u ∈ Metric.ball (0 : T_x) ((1 / 24 : ℝ) * τ),
            |p (Φ u) - p x - ℓ u| ≤ (2 * G₂ + 2 * τ⁻¹ * G₁) * ‖u‖ ^ 2) := by
  let T_x := embeddedTangentSubspace I f x
  let _ : MeasurableSpace T_x := borel T_x
  let _ : BorelSpace T_x := ⟨rfl⟩
  let B : Set T_x := Metric.ball (0 : T_x) ((1 / 24 : ℝ) * τ)
  obtain ⟨U, Φ_pd, hU_open, hxU, hU_sub_r1, hU_sub_W, hΦ_src, hΦ_tgt, hΦ0, hsec⟩ :=
    tangentProj_ball_diffeo hf hτ hreach x
  have hΦ_bij : Set.BijOn Φ_pd B U := by
    dsimp [B]; rw [← hΦ_src, ← hΦ_tgt]; exact Φ_pd.toPartialEquiv.bijOn
  have hΦ_cmd : ContMDiffOn 𝓘(ℝ, T_x) I 2 Φ_pd B := by
    dsimp [B]; rw [← hΦ_src]; exact Φ_pd.contMDiffOn_toFun
  have hΦ_W : ∀ v ∈ B, ‖f (Φ_pd v) - f x‖ < (1 / 8 : ℝ) * τ :=
    fun v hv ↦ hU_sub_W (hΦ_bij.mapsTo hv)
  let g : T_x → F := fun u ↦ T_xᗮ.starProjection (f (Φ_pd u) - f x)
  obtain ⟨hg0, hg_cd, hg_all, hjet⟩ :=
    local_graph_g_bounds hf hτ hreach x hΦ_cmd hΦ0 hΦ_W hsec
  have hDg_bound : ∀ u ∈ B, ‖fderiv ℝ g u‖ ≤ 2 * τ⁻¹ * ‖u‖ := fun u hu ↦ (hg_all u hu).2.2.2.1
  obtain ⟨J, hJ_meas, hJ_bounds, hcov⟩ :=
    local_graph_jacobian_and_cov hf hτ x Φ_pd g hΦ_src hΦ_tgt hDg_bound hjet
  have hΨ_cmd : ContMDiffOn I 𝓘(ℝ, T_x) 2 Φ_pd.symm U := by
    rw [← hΦ_tgt]; exact Φ_pd.contMDiffOn_invFun
  have hΨU : ∀ y ∈ U, Φ_pd.symm y ∈ B := fun y hy ↦ by
    dsimp [B]; rw [← hΦ_src]; exact Φ_pd.map_target (hΦ_tgt ▸ hy)
  have hΦΨ : ∀ y ∈ U, Φ_pd (Φ_pd.symm y) = y := fun y hy ↦ Φ_pd.right_inv (hΦ_tgt ▸ hy)
  have hΨΦ : ∀ v ∈ B, Φ_pd.symm (Φ_pd v) = v := fun v hv ↦ Φ_pd.left_inv (hΦ_src ▸ hv)
  refine ⟨U, Φ_pd, g, J, hU_open, hU_open.measurableSet, hxU, hU_sub_r1, hU_sub_W, hΦ_bij, hΦ0,
    hg0, hΦ_cmd, hg_cd, hJ_meas, fun u hu ↦ ⟨(hg_all u hu).1, (hg_all u hu).2.1,
      (hg_all u hu).2.2.1, (hg_all u hu).2.2.2.1, (hg_all u hu).2.2.2.2,
      (hJ_bounds u hu).1, (hJ_bounds u hu).2⟩,
    hcov, fun p hp {G₁ G₂} hG₁ hG₂ hp_g hp_h ↦ local_graph_scalar_taylor_bound hf hτ x hU_open g
      hΨ_cmd hΦ_cmd hΦ_bij hΦ0 hΨU hΦΨ hΨΦ hg_cd hjet hDg_bound
      (fun u hu w₁ w₂ ↦ (ContinuousLinearMap.le_opNorm₂ (fderiv ℝ (fderiv ℝ g) u) w₁ w₂).trans
        (by have := (hg_all u hu).2.2.2.2; gcongr))
      hp hG₁ hG₂ hp_g hp_h⟩

/-- **Local tangent-plane graph parameterization, Jacobian distortion, change of variables, and
$C^2$ scalar pullback Taylor bound**: for a $C^2$ isometric embedding $f \colon M \to F$ of a
compact boundaryless Riemannian manifold with
$\mathrm{ENNReal.ofReal}(\tau) \le \mathrm{reach}_{\mathrm{e}}(\mathrm{range}(f))$ ($\tau > 0$),
around every $x \in M$ the orthogonal projection onto $T_x^{\mathrm{emb}} f$ is a $C^2$
diffeomorphism from an open neighborhood $U \subseteq M$ onto the tangent ball
$B(0, \tau / 24) \subseteq T_x^{\mathrm{emb}} f$, yielding the graph representation
$f(\Phi(u)) = f(x) + u + g(u)$ with quadratic normal bounds, Jacobian bounds
$1 \le J(u) \le 1 + C_J(d)\tau^{-2}\|u\|^2$, Bochner integral change of variables on $U$, and
quadratic Taylor bounds for $C^2$ scalar pullbacks $p \circ \Phi$. -/
theorem exists_reach_local_graph
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [CompactSpace M] [ChartedSpace H M]
    [IsManifold I 2 M] [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {f : M → F} (hf : IsIsometricEmbedding I 𝓘(ℝ, F) 2 f) {τ : ℝ} (hτ : 0 < τ)
    (hreach : ENNReal.ofReal τ ≤ Metric.federerReachEdist (Set.range f)) :
    ∃ r₁ r₂ r₃ : ℝ, 0 < r₁ ∧ r₁ < r₂ ∧ r₂ < r₃ ∧
      ∀ x : M,
        let T_x := embeddedTangentSubspace I f x
        let _ : MeasurableSpace T_x := borel T_x
        let _ : BorelSpace T_x := ⟨rfl⟩
        let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
          (IB := I) (n := 1) (F := E) (V := fun x : M ↦ TangentSpace I x)
        ∃ (U : Set M) (Φ : T_x → M) (g : T_x → F) (J : T_x → ℝ),
          IsOpen U ∧ MeasurableSet U ∧ x ∈ U ∧
          {y : M | ‖f y - f x‖ < r₁ * τ} ⊆ U ∧ U ⊆ {y : M | ‖f y - f x‖ < r₃ * τ} ∧
          Set.BijOn Φ (Metric.ball (0 : T_x) (r₂ * τ)) U ∧
          Φ 0 = x ∧ g 0 = 0 ∧
          ContMDiffOn 𝓘(ℝ, T_x) I 2 Φ (Metric.ball (0 : T_x) (r₂ * τ)) ∧
          ContDiffOn ℝ 2 g (Metric.ball (0 : T_x) (r₂ * τ)) ∧
          Measurable J ∧
          (∀ u ∈ Metric.ball (0 : T_x) (r₂ * τ),
            g u ∈ T_xᗮ ∧ f (Φ u) = f x + (u : F) + g u ∧
            ‖g u‖ ≤ τ⁻¹ * ‖u‖ ^ 2 ∧ ‖fderiv ℝ g u‖ ≤ 2 * τ⁻¹ * ‖u‖ ∧
            ‖fderiv ℝ (fderiv ℝ g) u‖ ≤ 2 * τ⁻¹ ∧
            1 ≤ J u ∧
            J u ≤ 1 + reachJacobianConst (Module.finrank ℝ E) * τ⁻¹ ^ 2 * ‖u‖ ^ 2) ∧
          (∀ φ : M → ℝ, IntegrableOn φ U (TauCeti.riemannianVolume I M) →
            ∫ y in U, φ y ∂TauCeti.riemannianVolume I M =
              ∫ u in Metric.ball (0 : T_x) (r₂ * τ), J u * φ (Φ u)) ∧
          (∀ (p : M → ℝ), ContMDiff I 𝓘(ℝ) 2 p → ∀ {G₁ G₂ : ℝ}, 0 ≤ G₁ → 0 ≤ G₂ →
            (∀ y, ‖TauCeti.Manifold.mgradient I p y‖ ≤ G₁) →
            (∀ y u v, |TauCeti.Manifold.hessian I p y u v| ≤ G₂ * ‖u‖ * ‖v‖) →
            ∃ ℓ : T_x →L[ℝ] ℝ, ‖ℓ‖ ≤ G₁ ∧
              ∀ u ∈ Metric.ball (0 : T_x) (r₂ * τ),
                |p (Φ u) - p x - ℓ u| ≤ (2 * G₂ + 2 * τ⁻¹ * G₁) * ‖u‖ ^ 2) :=
  ⟨1 / 32, 1 / 24, 1 / 8, by norm_num, by norm_num, by norm_num,
    fun x ↦ reach_local_graph_at hf hτ hreach x⟩

end LocalGraph

end Manifold

end
