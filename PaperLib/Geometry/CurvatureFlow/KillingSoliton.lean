module

public import PaperLib.Geometry.MinimalSurface.SubmanifoldMeanCurvature
public import PaperLib.Geometry.Riemannian.CodimOneGauss
public import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem
public import TauCeti.Geometry.Manifold.Riemannian.Killing.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Prod.Basic

import PaperLib.Geometry.Riemannian.SubmanifoldGeometry
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Euclidean
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Prod

/-!
# Killing Solitons of Mean Curvature Flow and Parallel-Gradient Rigidity

Theory (under standard Lean axioms) of Killing solitons for the mean curvature flow: immersions
$\varphi : M \to N$ into a Riemannian manifold $(N, g)$ whose ambient mean curvature vector
$H_\varphi(x) \in (d\varphi_x(T_x M))^\perp$ equals the normal projection $X^\perp(\varphi(x))$ of
an ambient Killing vector field $X \in \Gamma(TN)$.

When $X = \nabla^N f$ is the gradient of a smooth function $f : N \to \mathbb{R}$ with parallel
gradient ($\nabla^N (\nabla^N f) = 0$), $X$ is automatically a Killing field, the submanifold
Laplace--Beltrami operator satisfies $\Delta^M (f \circ \varphi) = \langle H_\varphi, \nabla^N f
\circ \varphi \rangle$, and on any closed Killing soliton the divergence theorem forces
$H_\varphi \equiv 0$, $f \circ \varphi$ to be locally constant, and
$\nabla^N f \circ \varphi \equiv 0$.
Specializing to a Riemannian product $P \times \mathbb{R}$ with vertical translation
field $\partial_t = \nabla(p \mapsto p_2)$ ($\lVert \partial_t \rVert = 1$) proves that no closed
nonempty $C^2$ isometric immersion $\varphi : M \to P \times \mathbb{R}$ is a
$\partial_t$-soliton.

## Main declarations

- `Manifold.IsKillingSoliton` with `isKillingSoliton_def`, `isKillingSoliton_iff`,
  `isKillingSoliton_iff_starProjection_eq`, `isKillingSoliton_of_isMinimal_of_orthogonal`,
  `scalarMeanCurvature_eq_neg_inner_immersionMeanCurvature`, and
  `isKillingSoliton_iff_scalarMeanCurvature_eq`.
- `Manifold.isKillingField_mgradient_of_leviCivitaConnection_eq_zero`,
  `Manifold.laplaceBeltrami_comp_eq_inner_immersionMeanCurvature_of_parallel`,
  `Manifold.isMinimal_and_const_of_closed_killingSoliton_parallel_mgradient`,
  `Manifold.mgradient_comp_eq_zero_of_closed_killingSoliton_parallel_mgradient`, and
  `Manifold.exists_eq_const_of_closed_connected_killingSoliton_parallel_mgradient`:
  parallel-gradient Killing field rigidity on closed submanifolds.
- `Manifold.verticalTranslationField`, `Manifold.verticalTranslationField_def`,
  `Manifold.tangentSpaceProdEquiv_verticalTranslationField`,
  `Manifold.leviCivitaConnection_verticalTranslationField_eq_zero`,
  `Manifold.isKillingField_verticalTranslationField`, and
  `Manifold.not_isKillingSoliton_verticalTranslationField_of_closed_nonempty`: vertical
  translating solitons in Riemannian products $P \times \mathbb{R}$.
- `Manifold.isKillingSoliton_verticalTranslationField_verticalPlane`,
  `Manifold.not_isKillingSoliton_verticalTranslationField_paraboloid`, and
  `Manifold.not_isKillingSoliton_verticalTranslationField_sphere`: concrete
  `[Nontrivial]` positive and negative witnesses.
-/

public section

open Bundle CovariantDerivative FiberBundle Filter Function Manifold MeasureTheory Metric Set
open PaperLib.Geometry.MinimalSurface
  TauCeti TauCeti.Manifold Topology VectorField
open PaperLib.Geometry.Riemannian
open scoped Bundle ContDiff ENNReal InnerProductSpace Manifold TauCeti Topology

noncomputable section

namespace Manifold

/-! ### 1. Killing solitons of mean curvature flow and codimension-one scalar equivalence -/

section KillingSolitonDef

variable {E_M : Type*} [NormedAddCommGroup E_M] [NormedSpace ℝ E_M] [FiniteDimensional ℝ E_M]
  {H_M : Type*} [TopologicalSpace H_M] (I_M : ModelWithCorners ℝ E_M H_M)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H_M M]
  [IsManifold I_M ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I_M x)]
  [IsContMDiffRiemannianBundle I_M ∞ E_M (fun x : M ↦ TangentSpace I_M x)]
  {E_N : Type*} [NormedAddCommGroup E_N] [NormedSpace ℝ E_N] [FiniteDimensional ℝ E_N]
  {H_N : Type*} [TopologicalSpace H_N] (I_N : ModelWithCorners ℝ E_N H_N)
  {N : Type*} [TopologicalSpace N] [ChartedSpace H_N N] [IsManifold I_N ∞ N]
  [RiemannianBundle (fun y : N ↦ TangentSpace I_N y)]
  [IsContMDiffRiemannianBundle I_N ∞ E_N (fun y : N ↦ TangentSpace I_N y)]

/-- A **Killing soliton of mean curvature flow**: a map `φ : M → N` and an ambient Killing vector
field `X` on `(N, I_N)` such that at every `x : M`, the ambient mean curvature vector
`immersionMeanCurvature I_M I_N φ x` has the same pairing as `X (φ x)` against every normal
vector $\nu \in (d\varphi_x(T_x M))^\perp$. -/
def IsKillingSoliton (φ : M → N) (X : Π y : N, TangentSpace I_N y) : Prop :=
  IsKillingField I_N X ∧
    ∀ (x : M) (ν : TangentSpace I_N (φ x)),
      ν ∈ (LinearMap.range (mfderiv I_M I_N φ x).toLinearMap)ᗮ →
        inner ℝ (immersionMeanCurvature I_M I_N φ x) ν = inner ℝ (X (φ x)) ν

/-- Definitional unfolding of `IsKillingSoliton`. -/
theorem isKillingSoliton_def (φ : M → N) (X : Π y : N, TangentSpace I_N y) :
    IsKillingSoliton I_M I_N φ X ↔
      IsKillingField I_N X ∧
        ∀ (x : M) (ν : TangentSpace I_N (φ x)),
          ν ∈ (LinearMap.range (mfderiv I_M I_N φ x).toLinearMap)ᗮ →
            inner ℝ (immersionMeanCurvature I_M I_N φ x) ν = inner ℝ (X (φ x)) ν :=
  Iff.rfl

variable {I_M I_N}

/-- Equivalence unfolding `IsKillingSoliton` with implicit model structures. -/
theorem isKillingSoliton_iff {φ : M → N} {X : Π y : N, TangentSpace I_N y} :
    IsKillingSoliton I_M I_N φ X ↔
      IsKillingField I_N X ∧
        ∀ (x : M) (ν : TangentSpace I_N (φ x)),
          ν ∈ (LinearMap.range (mfderiv I_M I_N φ x).toLinearMap)ᗮ →
            inner ℝ (immersionMeanCurvature I_M I_N φ x) ν = inner ℝ (X (φ x)) ν :=
  Iff.rfl

/-- **Normal-projection characterization of Killing solitons**: `φ` is an `X`-soliton if and
only if `X` is Killing and $H_\varphi(x) = (d\varphi_x(T_x M))^\perp(X(\varphi(x)))$ at every
`x : M`. -/
theorem isKillingSoliton_iff_starProjection_eq
    {φ : M → N} {X : Π y : N, TangentSpace I_N y} :
    IsKillingSoliton I_M I_N φ X ↔
      IsKillingField I_N X ∧
        ∀ x : M,
          immersionMeanCurvature I_M I_N φ x =
            (LinearMap.range (mfderiv I_M I_N φ x).toLinearMap)ᗮ.starProjection (X (φ x)) := by
  refine and_congr_right fun _ ↦ ⟨fun h x ↦ ?_, fun h x ν hν ↦ ?_⟩
  · let K := LinearMap.range (mfderiv I_M I_N φ x).toLinearMap
    let d : TangentSpace I_N (φ x) :=
      immersionMeanCurvature I_M I_N φ x - Kᗮ.starProjection (X (φ x))
    have hd_mem : d ∈ Kᗮ :=
      Kᗮ.sub_mem (immersionMeanCurvature_mem_orthogonal I_M I_N φ x)
        (Submodule.starProjection_apply_mem Kᗮ (X (φ x)))
    have h1 : inner ℝ (immersionMeanCurvature I_M I_N φ x) d = inner ℝ (X (φ x)) d :=
      h x d hd_mem
    have h2 : inner ℝ (Kᗮ.starProjection (X (φ x))) d = inner ℝ (X (φ x)) d := by
      rw [Submodule.inner_starProjection_left_eq_right,
        Submodule.starProjection_eq_self_iff.mpr hd_mem]
    have hd0 : inner ℝ d d = 0 := by
      change inner ℝ (immersionMeanCurvature I_M I_N φ x - Kᗮ.starProjection (X (φ x))) d = 0
      rw [inner_sub_left, h1, h2, sub_self]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hd0)
  · rw [h x, Submodule.inner_starProjection_left_eq_right,
      Submodule.starProjection_eq_self_iff.mpr hν]

/-- Any minimal map (`H_φ ≡ 0`) tangent to an ambient Killing field `X` is a Killing soliton
for `X`. -/
theorem isKillingSoliton_of_isMinimal_of_orthogonal
    {φ : M → N} {X : Π y : N, TangentSpace I_N y} (hX : IsKillingField I_N X)
    (hH : ∀ x : M, immersionMeanCurvature I_M I_N φ x = 0)
    (horth : ∀ (x : M) (ν : TangentSpace I_N (φ x)),
      ν ∈ (LinearMap.range (mfderiv I_M I_N φ x).toLinearMap)ᗮ → inner ℝ (X (φ x)) ν = 0) :
    IsKillingSoliton I_M I_N φ X :=
  ⟨hX, fun x ν hν ↦ by rw [hH x, inner_zero_left, horth x ν hν]⟩

/-- Comparison between `scalarMeanCurvature` (defined with O'Neill's outward-normal sign
convention $A_\nu(u, v) = -\langle \mathrm{II}(u, v), \nu \rangle$) and the ambient mean
curvature vector `immersionMeanCurvature`: $H_\nu(x) = -\langle H_\varphi(x), \nu \rangle$. -/
theorem scalarMeanCurvature_eq_neg_inner_immersionMeanCurvature [I_M.Boundaryless] [T2Space M]
    {φ : M → N} (hφ : ContMDiff I_M I_N 2 φ) (x : M) (ν : TangentSpace I_N (φ x)) :
    scalarMeanCurvature I_M I_N φ x ν =
      -inner ℝ (immersionMeanCurvature I_M I_N φ x) ν := by
  rw [scalarMeanCurvature_def, immersionMeanCurvature_def, sum_inner, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [scalarSecondFundamentalForm_def,
    manifoldSecondFundamentalForm_self_eq_starProjection_acceleration (hφ x),
    immersionSecondFundamentalFormDiag_def]

/-- **Codimension-one scalar Killing soliton equation**: for a `C²` isometric immersion
`φ : M → N` with $\dim N = \dim M + 1$ and unit normal field $\nu(x)$, `φ` is an `X`-soliton if
and only if `X` is Killing and $-H_{\nu(x)}(x) = \langle \nu(x), X(\varphi(x)) \rangle$ for all
`x : M` (manifestly invariant under $\nu \mapsto -\nu$). -/
theorem isKillingSoliton_iff_scalarMeanCurvature_eq [I_M.Boundaryless] [T2Space M]
    {φ : M → N} (hφ : IsIsometricImmersion I_M I_N 2 φ)
    (hcodim : Module.finrank ℝ E_N = Module.finrank ℝ E_M + 1)
    {ν : ∀ x : M, TangentSpace I_N (φ x)}
    (hν_mem : ∀ x : M, ν x ∈ (LinearMap.range (mfderiv I_M I_N φ x).toLinearMap)ᗮ)
    (hν_norm : ∀ x : M, ‖ν x‖ = 1)
    {X : Π y : N, TangentSpace I_N y} :
    IsKillingSoliton I_M I_N φ X ↔
      IsKillingField I_N X ∧
        ∀ x : M, -scalarMeanCurvature I_M I_N φ x (ν x) = inner ℝ (ν x) (X (φ x)) := by
  refine and_congr_right fun _ ↦ ⟨fun h x ↦ ?_, fun h x w hw ↦ ?_⟩
  · rw [scalarMeanCurvature_eq_neg_inner_immersionMeanCurvature hφ.contMDiff x (ν x), neg_neg]
    exact (h x (ν x) (hν_mem x)).trans (real_inner_comm _ _)
  · have hdim : Module.finrank ℝ (LinearMap.range (mfderiv I_M I_N φ x).toLinearMap)ᗮ = 1 :=
      (finrank_orthogonal_range_mfderiv_eq_one_iff hφ x).mpr hcodim
    have hw_eq : w = inner ℝ w (ν x) • ν x :=
      eq_inner_smul_of_finrank_orthogonal_eq_one hdim (hν_mem x) (hν_norm x) hw
    have hx := h x
    rw [scalarMeanCurvature_eq_neg_inner_immersionMeanCurvature hφ.contMDiff x (ν x), neg_neg] at hx
    have hx' : inner ℝ (immersionMeanCurvature I_M I_N φ x) (ν x) = inner ℝ (X (φ x)) (ν x) :=
      hx.trans (real_inner_comm _ _)
    conv_lhs => rw [hw_eq]
    conv_rhs => rw [hw_eq]
    rw [real_inner_smul_right, real_inner_smul_right, hx']

end KillingSolitonDef

/-! ### 2. Parallel-gradient Killing fields and closed-soliton rigidity -/

section ParallelGradientRigidity

variable {E_N : Type*} [NormedAddCommGroup E_N] [NormedSpace ℝ E_N] [FiniteDimensional ℝ E_N]
  {H_N : Type*} [TopologicalSpace H_N] {I_N : ModelWithCorners ℝ E_N H_N}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H_N N] [IsManifold I_N ∞ N]
  [RiemannianBundle (fun y : N ↦ TangentSpace I_N y)]
  [IsContMDiffRiemannianBundle I_N ∞ E_N (fun y : N ↦ TangentSpace I_N y)]

/-- A smooth scalar function `f : N → ℝ` whose Riemannian gradient is parallel for the
Levi-Civita connection ($\nabla^N (\nabla^N f) = 0$) generates a Killing vector field
`mgradient I_N f`. -/
theorem isKillingField_mgradient_of_leviCivitaConnection_eq_zero [T2Space N]
    {f : N → ℝ} (hf : ContMDiff I_N 𝓘(ℝ) ∞ f)
    (hpar : ∀ (p : N) (u : TangentSpace I_N p),
      leviCivitaConnection I_N N (mgradient I_N f) p u = 0) :
    IsKillingField I_N (mgradient I_N f) := by
  have hle : ((∞ : ℕ∞ω) + 1) ≤ (∞ : ℕ∞ω) := by simp
  have hle2 : (∞ : ℕ∞ω) ≤ (∞ : ℕ∞ω) := le_rfl
  have _ : IsManifold I_N ((∞ : ℕ∞ω) + 1) N := IsManifold.of_le (n := (∞ : ℕ∞ω)) hle
  rw [(isMetricCompatible_leviCivitaConnection I_N).isKillingField_iff_inner_self
    (torsion_leviCivitaConnection_eq_zero I_N)]
  refine ⟨contMDiff_mgradient (I := I_N) (n := (∞ : ℕ∞ω)) (hf.of_le hle2), fun p u ↦ ?_⟩
  rw [hpar p u, inner_zero_left]

variable {E_M : Type*} [NormedAddCommGroup E_M] [NormedSpace ℝ E_M] [FiniteDimensional ℝ E_M]
  {H_M : Type*} [TopologicalSpace H_M] {I_M : ModelWithCorners ℝ E_M H_M}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H_M M] [I_M.Boundaryless] [T2Space M]
  [IsManifold I_M ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I_M x)]
  [IsContMDiffRiemannianBundle I_M ∞ E_M (fun x : M ↦ TangentSpace I_M x)]

/-- **Submanifold Laplacian along a parallel ambient gradient**: for any `C²` isometric
immersion `φ : M → N` (in arbitrary codimension) and any `C²` function `f : N → ℝ` whose
gradient is parallel, $\Delta^M (f \circ \varphi)(x) = \langle H_\varphi(x),
\nabla^N f(\varphi(x)) \rangle$. -/
theorem laplaceBeltrami_comp_eq_inner_immersionMeanCurvature_of_parallel
    {φ : M → N} (hφ : IsIsometricImmersion I_M I_N 2 φ)
    {f : N → ℝ} (hf : ContMDiff I_N 𝓘(ℝ) 2 f)
    (hpar : ∀ (p : N) (u : TangentSpace I_N p),
      leviCivitaConnection I_N N (mgradient I_N f) p u = 0)
    (x : M) :
    laplaceBeltrami I_M (f ∘ φ) x =
      inner ℝ (immersionMeanCurvature I_M I_N φ x) (mgradient I_N f (φ x)) := by
  let _ : IsManifold I_N 2 N := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I_N 1 E_N (fun y : N ↦ TangentSpace I_N y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  set b := stdOrthonormalBasis ℝ (TangentSpace I_M x)
  rw [laplaceBeltrami_eq_sum_hessian I_M (f ∘ φ) x b, immersionMeanCurvature_def, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hessian_comp_isIsometricImmersion hφ (hf (φ x)) (b i) (b i), hessian_def,
    hpar, inner_zero_left, zero_add, real_inner_comm,
    manifoldSecondFundamentalForm_self_eq_starProjection_acceleration (hφ.contMDiff x),
    immersionSecondFundamentalFormDiag_def]

omit [I_M.Boundaryless] [T2Space M]
  [IsContMDiffRiemannianBundle I_M ∞ E_M (fun x : M ↦ TangentSpace I_M x)] in
private theorem isOpenPosMeasure_riemannianVolume
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [IsContinuousRiemannianBundle E_M (fun x : M ↦ TangentSpace I_M x)] :
    MeasureTheory.Measure.IsOpenPosMeasure (riemannianVolume I_M M) := by
  refine ⟨fun U hU hne ↦ ?_⟩
  obtain ⟨α, hα⟩ := hne
  let s := U ∩ (chartAt H_M α).source
  have hs_open : IsOpen s := hU.inter (chartAt H_M α).open_source
  have hs_ne : s.Nonempty := ⟨α, hα, mem_chart_source H_M α⟩
  have hpos : 0 < riemannianVolume I_M M s := by
    rw [riemannianVolume_apply_of_subset inter_subset_right]
    exact chartRiemannianVolume_pos_of_isOpen_subset_source α hs_open inter_subset_right hs_ne
  exact (hpos.trans_le (measure_mono inter_subset_left)).ne'

omit [T2Space M] [IsContMDiffRiemannianBundle I_M ∞ E_M (fun x : M ↦ TangentSpace I_M x)] in
private theorem isLocallyConstant_of_mgradient_eq_zero
    {g : M → ℝ} (hg : MDifferentiable I_M 𝓘(ℝ) g)
    (hgrad : ∀ x : M, mgradient I_M g x = 0) :
    IsLocallyConstant g := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro p
  let e := extChartAt I_M p
  have hp : p ∈ e.source := mem_extChartAt_source p
  have hopen_tgt : IsOpen e.target := isOpen_extChartAt_target p
  obtain ⟨r, hr_pos, hr_ball⟩ :=
    Metric.isOpen_iff.mp hopen_tgt (e p) (e.map_source hp)
  have he_symm_md : ∀ y ∈ e.target, MDifferentiableAt 𝓘(ℝ, E_M) I_M e.symm y := fun y hy ↦
    ((contMDiffWithinAt_extChartAt_symm_target p hy).contMDiffAt
      (hopen_tgt.mem_nhds hy)).mdifferentiableAt one_ne_zero
  have hdiff_chart : ∀ y ∈ Metric.ball (e p) r, DifferentiableAt ℝ (g ∘ e.symm) y := by
    intro y hy
    exact ((hg (e.symm y)).comp y (he_symm_md y (hr_ball hy))).differentiableAt
  have hgrad_chart : ∀ y ∈ Metric.ball (e p) r, fderiv ℝ (g ∘ e.symm) y = 0 := by
    intro y hy
    have hy_tgt : y ∈ e.target := hr_ball hy
    ext v
    have hcomp := mfderiv_comp_apply y (hg (e.symm y)) (he_symm_md y hy_tgt) v
    have h1 : inner ℝ (mgradient I_M g (e.symm y)) (mfderiv 𝓘(ℝ, E_M) I_M e.symm y v) = 0 := by
      rw [hgrad (e.symm y), inner_zero_left]
    rw [inner_mgradient, mvfderiv_apply_eq_mfderiv_apply] at h1
    have h0 : mfderiv 𝓘(ℝ, E_M) 𝓘(ℝ) (g ∘ e.symm) y v = 0 := hcomp.trans h1
    rw [← ((hdiff_chart y hy).hasFDerivAt.hasMFDerivAt).mfderiv]
    exact h0
  have hconst_ball : ∀ y ∈ Metric.ball (e p) r, (g ∘ e.symm) y = (g ∘ e.symm) (e p) := by
    intro y hy
    exact (convex_ball (e p) r).is_const_of_fderivWithin_eq_zero
      (fun z hz ↦ (hdiff_chart z hz).differentiableWithinAt)
      (fun z hz ↦ by
        rw [fderivWithin_of_isOpen Metric.isOpen_ball hz, hgrad_chart z hz])
      hy (Metric.mem_ball_self hr_pos)
  have hnhds : e.source ∩ e ⁻¹' Metric.ball (e p) r ∈ 𝓝 p :=
    Filter.inter_mem (extChartAt_source_mem_nhds p)
      ((continuousAt_extChartAt p).preimage_mem_nhds (Metric.ball_mem_nhds _ hr_pos))
  filter_upwards [hnhds] with x hx
  have h1 := hconst_ball (e x) hx.2
  simp only [Function.comp_apply, e.left_inv hx.1, e.left_inv hp] at h1
  exact h1

/-- **Closed parallel-gradient Killing soliton rigidity**: if `M` is compact and boundaryless,
`f : N → ℝ` is `C²` with parallel gradient $\nabla^N(\nabla^N f) = 0$, and `φ : M → N` is a `C²`
isometric immersion solving the Killing soliton equation for `mgradient I_N f`, then:
1. `φ` is minimal (`∀ x : M, immersionMeanCurvature I_M I_N φ x = 0`);
2. `f ∘ φ` has vanishing intrinsic gradient (`∀ x : M, mgradient I_M (f ∘ φ) x = 0`);
3. `f ∘ φ` is locally constant on `M`. -/
theorem isMinimal_and_const_of_closed_killingSoliton_parallel_mgradient
    [CompactSpace M]
    {φ : M → N} (hφ : IsIsometricImmersion I_M I_N 2 φ)
    {f : N → ℝ} (hf : ContMDiff I_N 𝓘(ℝ) 2 f)
    (hpar : ∀ (p : N) (u : TangentSpace I_N p),
      leviCivitaConnection I_N N (mgradient I_N f) p u = 0)
    (hsol : IsKillingSoliton I_M I_N φ (mgradient I_N f)) :
    (∀ x : M, immersionMeanCurvature I_M I_N φ x = 0) ∧
      (∀ x : M, mgradient I_M (f ∘ φ) x = 0) ∧
      IsLocallyConstant (f ∘ φ) := by
  let _ : IsContinuousRiemannianBundle E_M (fun x : M ↦ TangentSpace I_M x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I_M) (n := ∞)
  let _ : MeasurableSpace M := borel M
  have _ : BorelSpace M := ⟨rfl⟩
  have _ : MeasureTheory.Measure.IsOpenPosMeasure (riemannianVolume I_M M) :=
    isOpenPosMeasure_riemannianVolume
  have hg : ContMDiff I_M 𝓘(ℝ) 2 (f ∘ φ) := hf.comp hφ.contMDiff
  have hlap_eq (x : M) :
      laplaceBeltrami I_M (f ∘ φ) x = ‖immersionMeanCurvature I_M I_N φ x‖ ^ 2 := by
    rw [laplaceBeltrami_comp_eq_inner_immersionMeanCurvature_of_parallel hφ hf hpar x,
      real_inner_comm, ← hsol.2 x _ (immersionMeanCurvature_mem_orthogonal I_M I_N φ x),
      real_inner_self_eq_norm_sq]
  have hlap_cont : Continuous (laplaceBeltrami I_M (f ∘ φ)) := continuous_laplaceBeltrami hg
  have hlap_int0 : ∫ x, laplaceBeltrami I_M (f ∘ φ) x ∂riemannianVolume I_M M = 0 :=
    integral_laplaceBeltrami_eq_zero hg (HasCompactSupport.of_compactSpace (f ∘ φ))
  have hnorm_cont : Continuous (fun x : M ↦ ‖immersionMeanCurvature I_M I_N φ x‖ ^ 2) := by
    have heq : (fun x : M ↦ ‖immersionMeanCurvature I_M I_N φ x‖ ^ 2) =
        laplaceBeltrami I_M (f ∘ φ) := funext fun x ↦ (hlap_eq x).symm
    rw [heq]; exact hlap_cont
  have hnorm_int :
      Integrable (fun x : M ↦ ‖immersionMeanCurvature I_M I_N φ x‖ ^ 2) (riemannianVolume I_M M) :=
    hnorm_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hnorm_ae :
      (fun x : M ↦ ‖immersionMeanCurvature I_M I_N φ x‖ ^ 2) =ᵐ[riemannianVolume I_M M] 0 := by
    rw [← integral_eq_zero_iff_of_nonneg (fun x ↦ sq_nonneg _) hnorm_int]
    simpa only [hlap_eq] using hlap_int0
  have hH_zero : ∀ x : M, immersionMeanCurvature I_M I_N φ x = 0 := by
    have hsq0 : (fun x : M ↦ ‖immersionMeanCurvature I_M I_N φ x‖ ^ 2) = 0 :=
      (hnorm_cont.ae_eq_iff_eq (riemannianVolume I_M M) continuous_const).mp hnorm_ae
    intro x
    have hx := congrFun hsq0 x
    simp only [Pi.zero_apply, sq_eq_zero_iff, norm_eq_zero] at hx
    exact hx
  have hlap_zero : ∀ x : M, laplaceBeltrami I_M (f ∘ φ) x = 0 := fun x ↦ by
    rw [hlap_eq x, hH_zero x, norm_zero, sq, mul_zero]
  have hgreen :=
    integral_mul_laplaceBeltrami (hg.of_le (by norm_num)) (HasCompactSupport.of_compactSpace _) hg
  simp only [hlap_zero, mul_zero, integral_zero, real_inner_self_eq_norm_sq, zero_eq_neg] at hgreen
  have hgrad_cont : Continuous (fun x : M ↦ ‖mgradient I_M (f ∘ φ) x‖ ^ 2) :=
    continuous_norm_sq_mgradient (hg.of_le (by norm_num))
  have hgrad_int :
      Integrable (fun x : M ↦ ‖mgradient I_M (f ∘ φ) x‖ ^ 2) (riemannianVolume I_M M) :=
    hgrad_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hgrad_ae :
      (fun x : M ↦ ‖mgradient I_M (f ∘ φ) x‖ ^ 2) =ᵐ[riemannianVolume I_M M] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun x ↦ sq_nonneg _) hgrad_int).mp hgreen
  have hgrad_zero : ∀ x : M, mgradient I_M (f ∘ φ) x = 0 := by
    have hsq0 : (fun x : M ↦ ‖mgradient I_M (f ∘ φ) x‖ ^ 2) = 0 :=
      (hgrad_cont.ae_eq_iff_eq (riemannianVolume I_M M) continuous_const).mp hgrad_ae
    intro x
    have hx := congrFun hsq0 x
    simp only [Pi.zero_apply, sq_eq_zero_iff, norm_eq_zero] at hx
    exact hx
  exact ⟨hH_zero, hgrad_zero,
    isLocallyConstant_of_mgradient_eq_zero (hg.mdifferentiable (by norm_num)) hgrad_zero⟩

/-- Along any closed Killing soliton driven by a parallel ambient gradient `mgradient I_N f`,
the ambient gradient vanishes identically along `φ(M)`. -/
theorem mgradient_comp_eq_zero_of_closed_killingSoliton_parallel_mgradient
    [CompactSpace M]
    {φ : M → N} (hφ : IsIsometricImmersion I_M I_N 2 φ)
    {f : N → ℝ} (hf : ContMDiff I_N 𝓘(ℝ) 2 f)
    (hpar : ∀ (p : N) (u : TangentSpace I_N p),
      leviCivitaConnection I_N N (mgradient I_N f) p u = 0)
    (hsol : IsKillingSoliton I_M I_N φ (mgradient I_N f)) (x : M) :
    mgradient I_N f (φ x) = 0 := by
  obtain ⟨hH, hgrad, _⟩ :=
    isMinimal_and_const_of_closed_killingSoliton_parallel_mgradient hφ hf hpar hsol
  have horth : mgradient I_N f (φ x) ∈ (LinearMap.range (mfderiv I_M I_N φ x).toLinearMap)ᗮ := by
    rw [Submodule.mem_orthogonal]
    rintro _ ⟨v, rfl⟩
    have hcomp := mfderiv_comp_apply x
      ((hf (φ x)).mdifferentiableAt (by norm_num))
      (hφ.mdifferentiableAt (by norm_num) x) v
    have hm1 : inner ℝ (mfderiv I_M I_N φ x v) (mgradient I_N f (φ x)) =
        mfderiv I_M 𝓘(ℝ) (f ∘ φ) x v := by
      rw [real_inner_comm, inner_mgradient, mvfderiv_apply_eq_mfderiv_apply, ← hcomp]
    have hm2 : mfderiv I_M 𝓘(ℝ) (f ∘ φ) x v = 0 := by
      rw [← mvfderiv_apply_eq_mfderiv_apply, ← inner_mgradient (I := I_M), hgrad x]
      change inner ℝ (0 : TangentSpace I_M x) v = (0 : ℝ)
      exact inner_zero_left v
    exact hm1.trans hm2
  have hsq := hsol.2 x (mgradient I_N f (φ x)) horth
  rw [hH x, inner_zero_left, real_inner_self_eq_norm_sq] at hsq
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq.symm)

/-- On a closed connected manifold `M`, `f ∘ φ` is globally constant for every Killing soliton
driven by a parallel ambient gradient `mgradient I_N f`. -/
theorem exists_eq_const_of_closed_connected_killingSoliton_parallel_mgradient
    [CompactSpace M] [ConnectedSpace M]
    {φ : M → N} (hφ : IsIsometricImmersion I_M I_N 2 φ)
    {f : N → ℝ} (hf : ContMDiff I_N 𝓘(ℝ) 2 f)
    (hpar : ∀ (p : N) (u : TangentSpace I_N p),
      leviCivitaConnection I_N N (mgradient I_N f) p u = 0)
    (hsol : IsKillingSoliton I_M I_N φ (mgradient I_N f)) :
    (∀ x : M, immersionMeanCurvature I_M I_N φ x = 0) ∧
      ∃ c : ℝ, ∀ x : M, f (φ x) = c := by
  obtain ⟨hH, _, hloc⟩ :=
    isMinimal_and_const_of_closed_killingSoliton_parallel_mgradient hφ hf hpar hsol
  obtain ⟨x₀⟩ := (inferInstance : Nonempty M)
  exact ⟨hH, f (φ x₀), fun x ↦ hloc.apply_eq_of_isPreconnected isPreconnected_univ
    (mem_univ x) (mem_univ x₀)⟩

end ParallelGradientRigidity

/-! ### 3. Vertical translating solitons in Riemannian products `P × ℝ` -/

section ProductVerticalSoliton

variable {E_P : Type*} [NormedAddCommGroup E_P] [NormedSpace ℝ E_P] [FiniteDimensional ℝ E_P]
  {H_P : Type*} [TopologicalSpace H_P] (I_P : ModelWithCorners ℝ E_P H_P)
  {P : Type*} [TopologicalSpace P] [ChartedSpace H_P P] [IsManifold I_P ∞ P]
  [RiemannianBundle (fun x : P ↦ TangentSpace I_P x)]

/-- The **vertical translation vector field** $\partial_t = \nabla(p \mapsto p_2)$ on the
Riemannian product $P \times \mathbb{R}$. -/
def verticalTranslationField : Π p : P × ℝ, TangentSpace (I_P.prod 𝓘(ℝ)) p :=
  mgradient (I_P.prod 𝓘(ℝ)) (Prod.snd : P × ℝ → ℝ)

/-- Definitional unfolding of `verticalTranslationField`. -/
theorem verticalTranslationField_def :
    verticalTranslationField (P := P) I_P =
      mgradient (I_P.prod 𝓘(ℝ)) (Prod.snd : P × ℝ → ℝ) := by
  rfl

variable {I_P} [IsContMDiffRiemannianBundle I_P ∞ E_P (fun x : P ↦ TangentSpace I_P x)]

omit [IsContMDiffRiemannianBundle I_P ∞ E_P (fun x : P ↦ TangentSpace I_P x)] in
/-- In the product tangent splitting $T_{(x, t)}(P \times \mathbb{R}) \cong T_x P \times
T_t \mathbb{R}$, the vertical translation field equals $(0, 1)$. -/
theorem tangentSpaceProdEquiv_verticalTranslationField (p : P × ℝ) :
    tangentSpaceProdEquiv p (verticalTranslationField I_P p) =
      ((0 : TangentSpace I_P p.1), (1 : TangentSpace 𝓘(ℝ) p.2)) := by
  have hcomp := mgradient_comp_snd (I₁ := I_P) (I₂ := 𝓘(ℝ)) (M₁ := P) (M₂ := ℝ) id p
  have hid : mgradient 𝓘(ℝ) (id : ℝ → ℝ) p.2 = (1 : TangentSpace 𝓘(ℝ) p.2) := by
    apply ext_inner_right ℝ
    intro v
    rw [inner_mgradient, mvfderiv_apply_eq_mfderiv_apply, mfderiv_id]
    let x : ℝ := v
    exact (mul_one x).symm
  rw [verticalTranslationField_def, show (Prod.snd : P × ℝ → ℝ) = id ∘ Prod.snd from rfl,
    hcomp, hid]

/-- The vertical translation field on $P \times \mathbb{R}$ is parallel for the product
Levi-Civita connection. -/
theorem leviCivitaConnection_verticalTranslationField_eq_zero (p : P × ℝ)
    (u : TangentSpace (I_P.prod 𝓘(ℝ)) p) :
    leviCivitaConnection (I_P.prod 𝓘(ℝ)) (P × ℝ) (verticalTranslationField I_P) p u = 0 := by
  let _ : IsContMDiffRiemannianBundle I_P 1 E_P (fun x : P ↦ TangentSpace I_P x) :=
    IsContMDiffRiemannianBundle.of_le (n := (∞ : ℕ∞ω)) (by simp)
  have hprod : verticalTranslationField I_P =
      prodVectorField (fun x : P ↦ (0 : TangentSpace I_P x))
        (fun t : ℝ ↦ (1 : TangentSpace 𝓘(ℝ) t)) :=
    funext fun q ↦ (tangentSpaceProdEquiv q).injective <| by
      rw [tangentSpaceProdEquiv_verticalTranslationField, tangentSpaceProdEquiv_prodVectorField]
  have h0_md : MDiffAt (T% (fun x : P ↦ (0 : TangentSpace I_P x))) p.1 :=
    (contMDiff_zeroSection ℝ (TangentSpace I_P) p.1).mdifferentiableAt one_ne_zero
  have h1_md : MDiffAt (T% (fun t : ℝ ↦ (1 : TangentSpace 𝓘(ℝ) t))) p.2 :=
    (((contMDiffAt_vectorSpace_iff_contDiffAt (n := (1 : ℕ∞ω))
      (V := fun _ : ℝ ↦ (1 : ℝ))).2 (contDiff_const (c := (1 : ℝ))).contDiffAt).mdifferentiableAt
      one_ne_zero)
  apply (tangentSpaceProdEquiv p).injective
  rw [hprod, tangentSpaceProdEquiv_leviCivitaConnection_prodVectorField h0_md h1_md u, map_zero]
  refine Prod.ext ?_ ?_
  · rw [show (fun x : P ↦ (0 : TangentSpace I_P x)) = 0 from rfl,
      (leviCivitaConnection I_P P).isCovariantDerivativeOnUniv.zero, zero_apply]
    rfl
  · change (leviCivitaConnection 𝓘(ℝ) ℝ (fun _ : ℝ ↦ (1 : ℝ)) p.2) _ = 0
    rw [leviCivitaConnection_const_model_space, zero_apply]

/-- The vertical translation field on $P \times \mathbb{R}$ is a Killing vector field. -/
theorem isKillingField_verticalTranslationField [T2Space P] :
    IsKillingField (I_P.prod 𝓘(ℝ)) (verticalTranslationField (P := P) I_P) :=
  isKillingField_mgradient_of_leviCivitaConnection_eq_zero
    (I_N := I_P.prod 𝓘(ℝ)) (N := P × ℝ) contMDiff_snd
    (leviCivitaConnection_verticalTranslationField_eq_zero (I_P := I_P))

/-- **Nonexistence of closed nonempty vertical translating solitons in $P \times \mathbb{R}$**:
no closed (compact, boundaryless, Hausdorff), nonempty `C²` isometric immersion
$\varphi : M \to P \times \mathbb{R}$ satisfies the Killing soliton equation for
`verticalTranslationField I_P`, since `mgradient` of `Prod.snd` equals $(0, 1) \ne 0$. -/
theorem not_isKillingSoliton_verticalTranslationField_of_closed_nonempty
    {E_M : Type*} [NormedAddCommGroup E_M] [NormedSpace ℝ E_M] [FiniteDimensional ℝ E_M]
    {H_M : Type*} [TopologicalSpace H_M] {I_M : ModelWithCorners ℝ E_M H_M}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H_M M] [CompactSpace M] [Nonempty M]
    [I_M.Boundaryless] [T2Space M] [IsManifold I_M ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I_M x)]
    [IsContMDiffRiemannianBundle I_M ∞ E_M (fun x : M ↦ TangentSpace I_M x)]
    {φ : M → P × ℝ} (hφ : IsIsometricImmersion I_M (I_P.prod 𝓘(ℝ)) 2 φ) :
    ¬ IsKillingSoliton I_M (I_P.prod 𝓘(ℝ)) φ (verticalTranslationField (P := P) I_P) := by
  intro hsol
  obtain ⟨x₀⟩ := (inferInstance : Nonempty M)
  have hzero := mgradient_comp_eq_zero_of_closed_killingSoliton_parallel_mgradient hφ
    contMDiff_snd (leviCivitaConnection_verticalTranslationField_eq_zero (I_P := I_P)) hsol x₀
  have h2 := congrArg (fun w : TangentSpace (I_P.prod 𝓘(ℝ)) (φ x₀) ↦
    (tangentSpaceProdEquiv (φ x₀) w).2) hzero
  rw [← verticalTranslationField_def, tangentSpaceProdEquiv_verticalTranslationField, map_zero]
    at h2
  have h10 : (1 : ℝ) = 0 := h2
  exact one_ne_zero h10

end ProductVerticalSoliton

/-! ### 4. Concrete `[Nontrivial]` witnesses -/

section ConcreteWitnesses

private theorem acceleration_prod_euclideanSpace
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {γ : ℝ → F × ℝ} (hγ : ContDiff ℝ 2 γ) :
    tangentSpaceProdEquiv (γ 0)
        (acceleration (leviCivitaConnection (𝓘(ℝ, F).prod 𝓘(ℝ)) (F × ℝ)) γ 0) =
      (deriv (deriv (Prod.fst ∘ γ)) 0, deriv (deriv (Prod.snd ∘ γ)) 0) := by
  let _ : IsManifold (𝓘(ℝ, F).prod 𝓘(ℝ)) (1 + 1) (F × ℝ) := by
    rw [one_add_one_eq_two]; infer_instance
  have hγ_cmd : ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, F).prod 𝓘(ℝ)) 2 γ :=
    (contDiff_fst.comp hγ).contMDiff.prodMk (contDiff_snd.comp hγ).contMDiff
  have hγ_md : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓘(ℝ, F).prod 𝓘(ℝ)) γ 0 :=
    (hγ_cmd 0).mdifferentiableAt (by norm_num)
  let v₁ : F := deriv (Prod.fst ∘ γ) 0
  let v₂ : ℝ := deriv (Prod.snd ∘ γ) 0
  let V : Π p : F × ℝ, TangentSpace (𝓘(ℝ, F).prod 𝓘(ℝ)) p :=
    prodVectorField (fun x : F ↦ (v₁ : TangentSpace 𝓘(ℝ, F) x))
      (fun y : ℝ ↦ (v₂ : TangentSpace 𝓘(ℝ) y))
  let W : Π p : F × ℝ, TangentSpace (𝓘(ℝ, F).prod 𝓘(ℝ)) p :=
    prodVectorField (fun x : F ↦ (deriv (deriv (Prod.fst ∘ γ)) 0 : TangentSpace 𝓘(ℝ, F) x))
      (fun y : ℝ ↦ (deriv (deriv (Prod.snd ∘ γ)) 0 : TangentSpace 𝓘(ℝ) y))
  have hV_md : MDiffAt (T% V) (γ 0) :=
    mdifferentiableAt_prodVectorField
      (((contMDiffAt_vectorSpace_iff_contDiffAt (n := (1 : ℕ∞ω))
        (V := fun _ : F ↦ v₁)).2
        (contDiff_const (c := v₁)).contDiffAt).mdifferentiableAt
        one_ne_zero)
      (((contMDiffAt_vectorSpace_iff_contDiffAt (n := (1 : ℕ∞ω))
        (V := fun _ : ℝ ↦ v₂)).2
        (contDiff_const (c := v₂)).contDiffAt).mdifferentiableAt
        one_ne_zero)
  have hvel : curveVelocity (𝓘(ℝ, F).prod 𝓘(ℝ)) γ =
      fun t ↦ (tangentSpaceProdEquiv (γ t)).symm
        (deriv (Prod.fst ∘ γ) t, deriv (Prod.snd ∘ γ) t) := by
    funext t
    apply (tangentSpaceProdEquiv (γ t)).injective
    rw [ContinuousLinearEquiv.apply_symm_apply, tangentSpaceProdEquiv_apply,
      curveVelocity_apply]
    have h1 := mfderiv_comp_apply t (contMDiffAt_fst.mdifferentiableAt one_ne_zero)
      ((hγ_cmd t).mdifferentiableAt (by norm_num)) (1 : ℝ)
    have h2 := mfderiv_comp_apply t (contMDiffAt_snd.mdifferentiableAt one_ne_zero)
      ((hγ_cmd t).mdifferentiableAt (by norm_num)) (1 : ℝ)
    rw [mfderiv_fst] at h1
    rw [mfderiv_snd] at h2
    refine Prod.ext ?_ ?_
    · refine h1.symm.trans ?_
      rw [mfderiv_eq_fderiv]
      change (NormedSpace.fromTangentSpace ((Prod.fst ∘ γ) t)).symm
        (fderiv ℝ (Prod.fst ∘ γ) t (1 : ℝ)) = _
      rw [fderiv_eq_smul_deriv, one_smul]
      rfl
    · refine h2.symm.trans ?_
      rw [mfderiv_eq_fderiv]
      change (NormedSpace.fromTangentSpace ((Prod.snd ∘ γ) t)).symm
        (fderiv ℝ (Prod.snd ∘ γ) t (1 : ℝ)) = _
      rw [fderiv_eq_smul_deriv, one_smul]
      rfl
  let e := trivializationAt (F × ℝ) (TangentSpace (𝓘(ℝ, F).prod 𝓘(ℝ))) (γ 0)
  have hmem : γ 0 ∈ e.baseSet :=
    FiberBundle.mem_baseSet_trivializationAt _ _ _
  have htriv_id (q : F × ℝ) (w : TangentSpace (𝓘(ℝ, F).prod 𝓘(ℝ, ℝ)) q) :
      e.continuousLinearMapAt ℝ q w =
        (((tangentSpaceProdEquiv q w).1 : F), ((tangentSpaceProdEquiv q w).2 : ℝ)) := by
    dsimp only [e]
    rw [TangentBundle.continuousLinearMapAt_trivializationAt
      (by simp : q ∈ (chartAt (ModelProd F ℝ) (γ 0)).source)]
    have hext_eq_id :
        (extChartAt (𝓘(ℝ, F).prod 𝓘(ℝ, ℝ)) (γ 0) : F × ℝ → ModelProd F ℝ) = id := rfl
    have hid_md :
        MDifferentiableAt (𝓘(ℝ, F).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, F × ℝ) (id : F × ℝ → F × ℝ) q := by
      rw [← hext_eq_id]
      exact mdifferentiableAt_extChartAt (by simp)
    rw [hext_eq_id]
    refine Prod.ext ?_ ?_
    · have hfst_md : MDifferentiableAt 𝓘(ℝ, F × ℝ) 𝓘(ℝ, F) (Prod.fst : F × ℝ → F) (id q) :=
        (ContinuousLinearMap.fst ℝ F ℝ).differentiableAt.mdifferentiableAt
      have h1 := mfderiv_comp_apply (I := 𝓘(ℝ, F).prod 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, F × ℝ))
        (I'' := 𝓘(ℝ, F)) q hfst_md hid_md w
      have hfst_mf : mfderiv 𝓘(ℝ, F × ℝ) 𝓘(ℝ, F) (Prod.fst : F × ℝ → F) (id q) =
          ContinuousLinearMap.fst ℝ F ℝ := by
        rw [mfderiv_eq_fderiv]
        exact (ContinuousLinearMap.fst ℝ F ℝ).hasFDerivAt.fderiv
      rw [hfst_mf, Function.comp_id, mfderiv_fst] at h1
      rw [tangentSpaceProdEquiv_apply]
      exact h1.symm
    · have hsnd_md : MDifferentiableAt 𝓘(ℝ, F × ℝ) 𝓘(ℝ, ℝ) (Prod.snd : F × ℝ → ℝ) (id q) :=
        (ContinuousLinearMap.snd ℝ F ℝ).differentiableAt.mdifferentiableAt
      have h2 := mfderiv_comp_apply (I := 𝓘(ℝ, F).prod 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, F × ℝ))
        (I'' := 𝓘(ℝ, ℝ)) q hsnd_md hid_md w
      have hsnd_mf : mfderiv 𝓘(ℝ, F × ℝ) 𝓘(ℝ, ℝ) (Prod.snd : F × ℝ → ℝ) (id q) =
          ContinuousLinearMap.snd ℝ F ℝ := by
        rw [mfderiv_eq_fderiv]
        exact (ContinuousLinearMap.snd ℝ F ℝ).hasFDerivAt.fderiv
      rw [hsnd_mf, Function.comp_id, mfderiv_snd] at h2
      rw [tangentSpaceProdEquiv_apply]
      exact h2.symm
  have hcoord_eq :
      sectionCoord ℝ (F := F × ℝ) γ (curveVelocity (𝓘(ℝ, F).prod 𝓘(ℝ)) γ) (γ 0) =
        fun t ↦ (deriv (Prod.fst ∘ γ) t, deriv (Prod.snd ∘ γ) t) := by
    funext t
    rw [sectionCoord_apply, hvel, htriv_id, ContinuousLinearEquiv.apply_symm_apply]
    rfl
  have h1_diff : DifferentiableAt ℝ (deriv (Prod.fst ∘ γ)) 0 :=
    (contDiff_fst.comp hγ).differentiable_deriv_two 0
  have h2_diff : DifferentiableAt ℝ (deriv (Prod.snd ∘ γ)) 0 :=
    (contDiff_snd.comp hγ).differentiable_deriv_two 0
  have hcoord_deriv :
      HasDerivAt (sectionCoord ℝ (F := F × ℝ) γ (curveVelocity (𝓘(ℝ, F).prod 𝓘(ℝ)) γ) (γ 0))
        (deriv (deriv (Prod.fst ∘ γ)) 0, deriv (deriv (Prod.snd ∘ γ)) 0) 0 := by
    rw [hcoord_eq]
    exact h1_diff.hasDerivAt.prodMk h2_diff.hasDerivAt
  have hW_eq : W (γ 0) = (tangentSpaceProdEquiv (γ 0)).symm
      (deriv (deriv (Prod.fst ∘ γ)) 0, deriv (deriv (Prod.snd ∘ γ)) 0) := by
    apply (tangentSpaceProdEquiv (γ 0)).injective
    rw [ContinuousLinearEquiv.apply_symm_apply, tangentSpaceProdEquiv_prodVectorField]
  have hcovV0 : leviCivitaConnection (𝓘(ℝ, F).prod 𝓘(ℝ)) (F × ℝ) V (γ 0)
      (curveVelocity (𝓘(ℝ, F).prod 𝓘(ℝ)) γ 0) = 0 := by
    apply (tangentSpaceProdEquiv (γ 0)).injective
    dsimp only [V]
    rw [tangentSpaceProdEquiv_leviCivitaConnection_prodVectorField
        (((contMDiffAt_vectorSpace_iff_contDiffAt (n := (1 : ℕ∞ω))
          (V := fun _ : F ↦ v₁)).2
          (contDiff_const (c := v₁)).contDiffAt).mdifferentiableAt
          one_ne_zero)
        (((contMDiffAt_vectorSpace_iff_contDiffAt (n := (1 : ℕ∞ω))
          (V := fun _ : ℝ ↦ v₂)).2
          (contDiff_const (c := v₂)).contDiffAt).mdifferentiableAt
          one_ne_zero) _,
      map_zero]
    refine Prod.ext ?_ ?_
    · change (leviCivitaConnection 𝓘(ℝ, F) F (fun _ : F ↦ v₁) (γ 0).1) _ = 0
      rw [leviCivitaConnection_const_model_space, zero_apply]
    · change (leviCivitaConnection 𝓘(ℝ) ℝ (fun _ : ℝ ↦ v₂) (γ 0).2) _ = 0
      rw [leviCivitaConnection_const_model_space, zero_apply]
  have hV_along : alongCurve (leviCivitaConnection (𝓘(ℝ, F).prod 𝓘(ℝ)) (F × ℝ)) γ
      (fun t ↦ V (γ t)) 0 = 0 := by
    rw [alongCurve_pullback _ γ V (hasMFDerivAt_curveVelocity hγ_md) hV_md, hcovV0]
  have hV_coord :
      sectionCoord ℝ (F := F × ℝ) γ (fun t ↦ V (γ t)) (γ 0) =
        fun _ : ℝ ↦ (v₁, v₂) := by
    funext t
    rw [sectionCoord_apply, htriv_id]
    exact congrArg
      (fun p : TangentSpace 𝓘(ℝ, F) (γ t).1 × TangentSpace 𝓘(ℝ) (γ t).2 ↦
        ((p.1 : F), (p.2 : ℝ)))
      (tangentSpaceProdEquiv_prodVectorField (I := 𝓘(ℝ, F)) (J := 𝓘(ℝ))
        (fun x : F ↦ (v₁ : TangentSpace 𝓘(ℝ, F) x))
        (fun y : ℝ ↦ (v₂ : TangentSpace 𝓘(ℝ) y)) (γ t))
  have hsec_sub :
      sectionCoord ℝ (F := F × ℝ) γ
          (fun t ↦ curveVelocity (𝓘(ℝ, F).prod 𝓘(ℝ)) γ t - V (γ t)) (γ 0) =
        sectionCoord ℝ (F := F × ℝ) γ (curveVelocity (𝓘(ℝ, F).prod 𝓘(ℝ)) γ) (γ 0) -
          sectionCoord ℝ (F := F × ℝ) γ (fun t ↦ V (γ t)) (γ 0) := by
    funext t
    rw [Pi.sub_apply, sectionCoord_apply, sectionCoord_apply, sectionCoord_apply, map_sub]
  have hdiff_coord :
      HasDerivAt (sectionCoord ℝ (F := F × ℝ) γ
          (fun t ↦ curveVelocity (𝓘(ℝ, F).prod 𝓘(ℝ)) γ t - V (γ t)) (γ 0))
        (deriv (deriv (Prod.fst ∘ γ)) 0, deriv (deriv (Prod.snd ∘ γ)) 0) 0 := by
    rw [hsec_sub]
    simpa only [hV_coord, sub_zero] using hcoord_deriv.sub (hasDerivAt_const 0 _)
  have hsub_along :
      e.continuousLinearMapAt ℝ (γ 0)
          (alongCurve (leviCivitaConnection (𝓘(ℝ, F).prod 𝓘(ℝ)) (F × ℝ)) γ
            (fun t ↦ curveVelocity (𝓘(ℝ, F).prod 𝓘(ℝ)) γ t - V (γ t)) 0) =
        (deriv (deriv (Prod.fst ∘ γ)) 0, deriv (deriv (Prod.snd ∘ γ)) 0) := by
    rw [← alongCurveWithin_univ]
    have hC := CovariantDerivative.continuousLinearMapAt_alongCurveWithin
      (leviCivitaConnection (𝓘(ℝ, F).prod 𝓘(ℝ)) (F × ℝ)) (γ := γ) (s := univ) (t := 0) rfl
      (fun t ↦ curveVelocity (𝓘(ℝ, F).prod 𝓘(ℝ)) γ t - V (γ t))
    have hval0 : curveVelocity (𝓘(ℝ, F).prod 𝓘(ℝ)) γ 0 - V (γ 0) = 0 := by
      apply (tangentSpaceProdEquiv (γ 0)).injective
      have hV0 : tangentSpaceProdEquiv (γ 0) (V (γ 0)) =
          ((v₁ : TangentSpace 𝓘(ℝ, F) (γ 0).1), (v₂ : TangentSpace 𝓘(ℝ) (γ 0).2)) :=
        tangentSpaceProdEquiv_prodVectorField
          (fun x : F ↦ (v₁ : TangentSpace 𝓘(ℝ, F) x))
          (fun y : ℝ ↦ (v₂ : TangentSpace 𝓘(ℝ) y)) (γ 0)
      rw [map_sub, map_zero, hvel, ContinuousLinearEquiv.apply_symm_apply, hV0]
      exact sub_self (v₁, v₂)
    simp only [hval0, map_zero, zero_apply, add_zero, derivWithin_univ,
      hdiff_coord.deriv] at hC
    exact hC
  have hacc_eq :
      acceleration (leviCivitaConnection (𝓘(ℝ, F).prod 𝓘(ℝ)) (F × ℝ)) γ 0 = W (γ 0) := by
    apply (e.continuousLinearEquivAt ℝ (γ 0) hmem).injective
    rw [Bundle.Trivialization.coe_continuousLinearEquivAt_eq _ hmem]
    have hadd :
        alongCurve (leviCivitaConnection (𝓘(ℝ, F).prod 𝓘(ℝ)) (F × ℝ)) γ
          (curveVelocity (𝓘(ℝ, F).prod 𝓘(ℝ)) γ) 0 =
        alongCurve (leviCivitaConnection (𝓘(ℝ, F).prod 𝓘(ℝ)) (F × ℝ)) γ
          (fun t ↦ curveVelocity (𝓘(ℝ, F).prod 𝓘(ℝ)) γ t - V (γ t)) 0 +
        alongCurve (leviCivitaConnection (𝓘(ℝ, F).prod 𝓘(ℝ)) (F × ℝ)) γ
          (fun t ↦ V (γ t)) 0 := by
      have hsum := alongCurve_add (leviCivitaConnection (𝓘(ℝ, F).prod 𝓘(ℝ)) (F × ℝ)) γ
        (fun t ↦ curveVelocity (𝓘(ℝ, F).prod 𝓘(ℝ)) γ t - V (γ t)) (fun t ↦ V (γ t))
        hdiff_coord.differentiableAt (by rw [hV_coord]; exact differentiableAt_const _)
      simpa only [sub_add_cancel] using hsum
    rw [acceleration_def, hadd, hV_along, add_zero, hsub_along, hW_eq, htriv_id,
      ContinuousLinearEquiv.apply_symm_apply]
    rfl
  rw [hacc_eq, hW_eq, ContinuousLinearEquiv.apply_symm_apply]
  rfl

/-- **Positive witness under standard Lean axioms**: the vertical plane
$\varphi(x, t) = (\iota_{1,2}(x), t) \in \mathbb{R}^2 \times \mathbb{R}$ is a smooth isometric
embedding with vanishing ambient mean curvature and solves the Killing soliton equation for
`verticalTranslationField` (since $\partial_t = (0, 1)$ is tangent to $\varphi$). -/
theorem isKillingSoliton_verticalTranslationField_verticalPlane :
    let φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) × ℝ :=
      fun p ↦ (WithLp.toLp 2 ![p 0, 0], p 1)
    IsIsometricImmersion 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod 𝓘(ℝ)) ∞ φ ∧
      (∀ p : EuclideanSpace ℝ (Fin 2),
        immersionMeanCurvature 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
          (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod 𝓘(ℝ)) φ p = 0) ∧
      IsKillingSoliton 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod 𝓘(ℝ)) φ
        (verticalTranslationField 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) := by
  intro φ
  let I₀ := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
  let I₂ := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod 𝓘(ℝ)
  let L₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun p ↦ WithLp.toLp 2 ![p 0, 0]
        map_add' := fun a b ↦ by ext i; fin_cases i <;> simp
        map_smul' := fun c a ↦ by ext i; fin_cases i <;> simp }
  let L₂ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun p ↦ p 1
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
  have hφ_eq : φ = fun p ↦ (L₁ p, L₂ p) := rfl
  have hfst_eq : (Prod.fst ∘ φ) = L₁ := rfl
  have hsnd_eq : (Prod.snd ∘ φ) = L₂ := rfl
  have hφ_cmd : ContMDiff I₀ I₂ ∞ φ :=
    L₁.contDiff.contMDiff.prodMk L₂.contDiff.contMDiff
  have hmf (p : EuclideanSpace ℝ (Fin 2)) (v : TangentSpace I₀ p) :
      tangentSpaceProdEquiv (φ p) (mfderiv I₀ I₂ φ p v) = (L₁ v, L₂ v) := by
    rw [tangentSpaceProdEquiv_apply]
    have h1 := mfderiv_comp_apply p
      ((contMDiffAt_fst (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
        (J := 𝓘(ℝ))).mdifferentiableAt one_ne_zero)
      ((hφ_cmd p).mdifferentiableAt (by simp)) v
    have h2 := mfderiv_comp_apply p
      ((contMDiffAt_snd (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
        (J := 𝓘(ℝ))).mdifferentiableAt one_ne_zero)
      ((hφ_cmd p).mdifferentiableAt (by simp)) v
    rw [mfderiv_fst, hfst_eq] at h1
    rw [mfderiv_snd, hsnd_eq] at h2
    refine Prod.ext ?_ ?_
    · exact h1.symm.trans (by rw [mfderiv_eq_fderiv, L₁.hasFDerivAt.fderiv]; rfl)
    · exact h2.symm.trans (by rw [mfderiv_eq_fderiv, L₂.hasFDerivAt.fderiv]; rfl)
  have hφ_iso : IsIsometricImmersion I₀ I₂ ∞ φ := by
    rw [isIsometricImmersion_iff_contMDiff_inner_mfderiv (by simp)]
    refine ⟨hφ_cmd, fun p v w ↦ ?_⟩
    rw [inner_tangentSpace_prod, hmf p v, hmf p w]
    have hL₁ (u : TangentSpace I₀ p) :
        L₁ u = WithLp.toLp 2 ![(NormedSpace.fromTangentSpace p u) 0, 0] := rfl
    have hL₂ (u : TangentSpace I₀ p) :
        L₂ u = (NormedSpace.fromTangentSpace p u) 1 := rfl
    have hinner : inner ℝ v w =
        inner ℝ (NormedSpace.fromTangentSpace p v) (NormedSpace.fromTangentSpace p w) := rfl
    change inner ℝ (L₁ v) (L₁ w) + inner ℝ (L₂ v) (L₂ w) = inner ℝ v w
    rw [hL₁, hL₁, hL₂, hL₂, hinner]
    simp [PiLp.inner_apply, Fin.sum_univ_two]
  have hH_zero (p : EuclideanSpace ℝ (Fin 2)) :
      immersionMeanCurvature I₀ I₂ φ p = 0 := by
    rw [immersionMeanCurvature_def]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [immersionSecondFundamentalFormDiag_def]
    set u := stdOrthonormalBasis ℝ (TangentSpace I₀ p) i
    let u₀ : EuclideanSpace ℝ (Fin 2) := NormedSpace.fromTangentSpace p u
    have hgeo : maximalGeodesic I₀ (EuclideanSpace ℝ (Fin 2)) p u = fun t : ℝ ↦ p + t • u₀ := by
      funext t
      exact maximalGeodesic_model_space (F := EuclideanSpace ℝ (Fin 2)) p u t
    have hcomp : φ ∘ maximalGeodesic I₀ (EuclideanSpace ℝ (Fin 2)) p u =
        fun t : ℝ ↦ (L₁ p + t • L₁ u₀, L₂ p + t • L₂ u₀) := by
      funext t
      simp only [Function.comp_apply, hgeo, hφ_eq, map_add, map_smul]
    have hacc0 : acceleration (leviCivitaConnection I₂ (EuclideanSpace ℝ (Fin 2) × ℝ))
        (φ ∘ maximalGeodesic I₀ (EuclideanSpace ℝ (Fin 2)) p u) 0 = 0 := by
      have hraw := acceleration_prod_euclideanSpace (F := EuclideanSpace ℝ (Fin 2))
        (γ := fun t : ℝ ↦ (L₁ p + t • L₁ u₀, L₂ p + t • L₂ u₀)) (by fun_prop)
      have hd1 : deriv (fun t : ℝ ↦ L₁ p + t • L₁ u₀) = fun _ : ℝ ↦ L₁ u₀ := by
        funext t
        simpa only [id_eq, zero_add, one_smul] using
          (((hasDerivAt_id t).smul_const (L₁ u₀)).const_add (L₁ p)).deriv
      have hd2 : deriv (fun t : ℝ ↦ L₂ p + t • L₂ u₀) = fun _ : ℝ ↦ L₂ u₀ := by
        funext t
        simpa only [id_eq, zero_add, one_smul] using
          (((hasDerivAt_id t).smul_const (L₂ u₀)).const_add (L₂ p)).deriv
      have hfst : (Prod.fst ∘ fun t : ℝ ↦ (L₁ p + t • L₁ u₀, L₂ p + t • L₂ u₀)) =
          fun t : ℝ ↦ L₁ p + t • L₁ u₀ := rfl
      have hsnd : (Prod.snd ∘ fun t : ℝ ↦ (L₁ p + t • L₁ u₀, L₂ p + t • L₂ u₀)) =
          fun t : ℝ ↦ L₂ p + t • L₂ u₀ := rfl
      rw [hfst, hsnd, hd1, hd2, deriv_const', deriv_const'] at hraw
      rw [hcomp]
      apply (tangentSpaceProdEquiv
        ((fun t : ℝ ↦ (L₁ p + t • L₁ u₀, L₂ p + t • L₂ u₀)) 0)).injective
      rw [map_zero]
      exact hraw
    have h0 : (φ ∘ maximalGeodesic I₀ (EuclideanSpace ℝ (Fin 2)) p u) 0 = φ p := by
      simp [maximalGeodesic_zero]
    generalize hq : (φ ∘ maximalGeodesic I₀ (EuclideanSpace ℝ (Fin 2)) p u) 0 = q at hacc0 h0 ⊢
    subst h0
    rw [hacc0, map_zero]
  have horth (p : EuclideanSpace ℝ (Fin 2)) (ν : TangentSpace I₂ (φ p))
      (hν : ν ∈ (LinearMap.range (mfderiv I₀ I₂ φ p).toLinearMap)ᗮ) :
      inner ℝ (verticalTranslationField 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (φ p)) ν = 0 := by
    have htan : verticalTranslationField 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (φ p) ∈
        LinearMap.range (mfderiv I₀ I₂ φ p).toLinearMap := by
      refine ⟨(WithLp.toLp 2 ![0, 1] : TangentSpace I₀ p), ?_⟩
      apply (tangentSpaceProdEquiv (φ p)).injective
      change tangentSpaceProdEquiv (φ p)
          (mfderiv I₀ I₂ φ p (WithLp.toLp 2 ![0, 1] : TangentSpace I₀ p)) =
        tangentSpaceProdEquiv (φ p)
          (verticalTranslationField 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (φ p))
      rw [hmf p (WithLp.toLp 2 ![0, 1] : TangentSpace I₀ p),
        tangentSpaceProdEquiv_verticalTranslationField]
      refine Prod.ext (PiLp.ext fun i ↦ ?_) rfl
      change L₁ (WithLp.toLp 2 ![0, 1]) i = (0 : EuclideanSpace ℝ (Fin 2)) i
      fin_cases i <;> simp [L₁]
    exact Submodule.inner_right_of_mem_orthogonal htan hν
  exact ⟨hφ_iso, hH_zero, isKillingSoliton_of_isMinimal_of_orthogonal
    (isKillingField_verticalTranslationField (P := EuclideanSpace ℝ (Fin 2))
      (I_P := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))))
    hH_zero horth⟩

/-- **Negative witness (non-minimal paraboloid graph)**: the paraboloid
$\psi(x) = (x, \frac{1}{2}\lVert x \rVert^2) \in \mathbb{R}^2 \times \mathbb{R}$ has ambient mean
curvature $(0, 2)$ at the origin, whereas the normal component of `verticalTranslationField` at
$\psi(0)$ is $(0, 1)$, so $\psi$ is not a `verticalTranslationField`-soliton. -/
theorem not_isKillingSoliton_verticalTranslationField_paraboloid :
    let ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) × ℝ :=
      fun x ↦ (x, (1 / 2 : ℝ) * ‖x‖ ^ 2)
    ¬ IsKillingSoliton 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod 𝓘(ℝ)) ψ
        (verticalTranslationField 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) := by
  intro ψ hsol
  let I₀ := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
  let I₂ := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod 𝓘(ℝ)
  have hψ_cmd : ContMDiff I₀ I₂ ∞ ψ :=
    contMDiff_id.prodMk (contMDiff_const.mul (contDiff_norm_sq ℝ).contMDiff)
  have hmf0 (v : TangentSpace I₀ 0) :
      tangentSpaceProdEquiv (ψ 0) (mfderiv I₀ I₂ ψ 0 v) = (v, (0 : TangentSpace 𝓘(ℝ) (ψ 0).2)) := by
    rw [tangentSpaceProdEquiv_apply]
    have h1 := mfderiv_comp_apply (0 : EuclideanSpace ℝ (Fin 2))
      ((contMDiffAt_fst (I := I₀) (J := 𝓘(ℝ))).mdifferentiableAt one_ne_zero)
      ((hψ_cmd 0).mdifferentiableAt (by simp)) v
    have h2 := mfderiv_comp_apply (0 : EuclideanSpace ℝ (Fin 2))
      ((contMDiffAt_snd (I := I₀) (J := 𝓘(ℝ))).mdifferentiableAt one_ne_zero)
      ((hψ_cmd 0).mdifferentiableAt (by simp)) v
    have hfst_eq : (Prod.fst ∘ ψ) = id := rfl
    have hsnd_eq : (Prod.snd ∘ ψ) =
        fun x : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2 := rfl
    have hfd0 :
        HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2)
          (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) 0 := by
      simpa using ((hasFDerivAt_id (0 : EuclideanSpace ℝ (Fin 2))).norm_sq).const_mul (1 / 2 : ℝ)
    rw [mfderiv_fst, hfst_eq] at h1
    rw [mfderiv_snd, hsnd_eq] at h2
    have hmd0 :
        HasMFDerivAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ)
          (fun x : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2)
          (0 : EuclideanSpace ℝ (Fin 2))
          (0 : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (0 : EuclideanSpace ℝ (Fin 2)) →L[ℝ]
            TangentSpace 𝓘(ℝ) ((1 / 2 : ℝ) * ‖(0 : EuclideanSpace ℝ (Fin 2))‖ ^ 2)) :=
      hfd0.hasMFDerivAt
    refine Prod.ext ?_ ?_
    · exact h1.symm.trans (by rw [mfderiv_id]; rfl)
    · exact h2.symm.trans (by rw [hmd0.mfderiv]; rfl)
  let ν₀ : TangentSpace I₂ (ψ 0) := (tangentSpaceProdEquiv (ψ 0)).symm (0, 1)
  have hν₀_mem : ν₀ ∈ (LinearMap.range (mfderiv I₀ I₂ ψ 0).toLinearMap)ᗮ := by
    rw [Submodule.mem_orthogonal]
    rintro _ ⟨v, rfl⟩
    change inner ℝ (mfderiv I₀ I₂ ψ 0 v) ν₀ = 0
    rw [inner_tangentSpace_prod, hmf0 v, ContinuousLinearEquiv.apply_symm_apply,
      inner_zero_right, inner_zero_left, add_zero]
  have hacc (u : TangentSpace I₀ 0) :
      tangentSpaceProdEquiv (I := I₀) (J := 𝓘(ℝ)) (ψ 0)
          (acceleration (leviCivitaConnection I₂ (EuclideanSpace ℝ (Fin 2) × ℝ))
            (ψ ∘ maximalGeodesic I₀ (EuclideanSpace ℝ (Fin 2)) 0 u) 0) =
        (0, ‖u‖ ^ 2) := by
    let u₀ : EuclideanSpace ℝ (Fin 2) :=
      NormedSpace.fromTangentSpace (0 : EuclideanSpace ℝ (Fin 2)) u
    have hu_norm : ‖u₀‖ = ‖u‖ := norm_tangentSpace_vectorSpace.symm
    have hgeo : maximalGeodesic I₀ (EuclideanSpace ℝ (Fin 2)) 0 u = fun t : ℝ ↦ t • u₀ := by
      funext t
      exact (maximalGeodesic_model_space (F := EuclideanSpace ℝ (Fin 2)) 0 u t).trans (zero_add _)
    have hcomp : ψ ∘ maximalGeodesic I₀ (EuclideanSpace ℝ (Fin 2)) 0 u =
        fun t : ℝ ↦ (t • u₀, (1 / 2 : ℝ) * ‖u‖ ^ 2 * t ^ 2) := by
      funext t
      simp only [Function.comp_apply, hgeo, ψ, norm_smul, Real.norm_eq_abs, hu_norm, mul_pow,
        sq_abs]
      ring_nf
    let γ₀ : ℝ → EuclideanSpace ℝ (Fin 2) × ℝ :=
      fun t : ℝ ↦ (t • u₀, (1 / 2 : ℝ) * ‖u‖ ^ 2 * t ^ 2)
    have hraw := acceleration_prod_euclideanSpace (F := EuclideanSpace ℝ (Fin 2))
      (γ := γ₀) (by dsimp only [γ₀]; fun_prop)
    have hd1 : deriv (Prod.fst ∘ γ₀) = fun _ : ℝ ↦ u₀ := by
      funext t
      simpa [γ₀, Function.comp_def] using ((hasDerivAt_id t).smul_const u₀).deriv
    have hd2 : deriv (Prod.snd ∘ γ₀) = fun t : ℝ ↦ ‖u‖ ^ 2 * t := by
      funext t
      have hd := (hasDerivAt_pow 2 t).const_mul ((1 / 2 : ℝ) * ‖u‖ ^ 2)
      have hval : (1 / 2 : ℝ) * ‖u‖ ^ 2 * ((2 : ℕ) * t ^ (2 - 1)) = ‖u‖ ^ 2 * t := by
        push_cast; norm_num; ring
      rw [hval] at hd
      simpa [γ₀, Function.comp_def] using hd.deriv
    have hdd2 : deriv (fun t : ℝ ↦ ‖u‖ ^ 2 * t) 0 = ‖u‖ ^ 2 := by
      simp
    rw [hd1, hd2, deriv_const', hdd2] at hraw
    have hγ₀_eq : γ₀ = ψ ∘ maximalGeodesic I₀ (EuclideanSpace ℝ (Fin 2)) 0 u := hcomp.symm
    have h0 : (ψ ∘ maximalGeodesic I₀ (EuclideanSpace ℝ (Fin 2)) 0 u) 0 = ψ 0 := by
      simp [maximalGeodesic_zero, ψ]
    generalize hc : γ₀ = c at hraw hγ₀_eq
    subst hγ₀_eq
    generalize hq : (ψ ∘ maximalGeodesic I₀ (EuclideanSpace ℝ (Fin 2)) 0 u) 0 = q at hraw h0 ⊢
    subst h0
    exact hraw
  have hdiag (u : TangentSpace I₀ 0) :
      inner ℝ (immersionSecondFundamentalFormDiag I₀ I₂ ψ 0 u) ν₀ = ‖u‖ ^ 2 := by
    have hacc_symm :
        acceleration (leviCivitaConnection I₂ (EuclideanSpace ℝ (Fin 2) × ℝ))
          (ψ ∘ maximalGeodesic I₀ (EuclideanSpace ℝ (Fin 2)) 0 u) 0 =
        (tangentSpaceProdEquiv (I := I₀) (J := 𝓘(ℝ)) (ψ 0)).symm (0, ‖u‖ ^ 2) :=
      (tangentSpaceProdEquiv (I := I₀) (J := 𝓘(ℝ)) (ψ 0)).injective <| by
        rw [hacc u, ContinuousLinearEquiv.apply_symm_apply]
        rfl
    rw [immersionSecondFundamentalFormDiag_def, hacc_symm,
      Submodule.inner_starProjection_left_eq_right,
      Submodule.starProjection_eq_self_iff.mpr hν₀_mem,
      inner_tangentSpace_prod (I := I₀) (J := 𝓘(ℝ)),
      ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply,
      inner_zero_left, zero_add]
    change inner ℝ (‖u‖ ^ 2) (1 : ℝ) = ‖u‖ ^ 2
    simp
  have hH_pair : inner ℝ (immersionMeanCurvature I₀ I₂ ψ 0) ν₀ = 2 := by
    rw [immersionMeanCurvature_def, sum_inner]
    have hfin : Module.finrank ℝ (TangentSpace (𝓡 2) (0 : EuclideanSpace ℝ (Fin 2))) = 2 :=
      finrank_euclideanSpace_fin
    let b := stdOrthonormalBasis ℝ (TangentSpace (𝓡 2) (0 : EuclideanSpace ℝ (Fin 2)))
    have hsum : ∑ i, inner ℝ (immersionSecondFundamentalFormDiag I₀ I₂ ψ 0 (b i)) ν₀ =
        ∑ _i : Fin (Module.finrank ℝ (TangentSpace (𝓡 2) (0 : EuclideanSpace ℝ (Fin 2)))),
          (1 : ℝ) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hdiag (b i), b.orthonormal.1 i, one_pow]
    rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, hfin]
    norm_num
  have hX_pair : inner ℝ (verticalTranslationField I₀ (ψ 0)) ν₀ = 1 := by
    rw [inner_tangentSpace_prod, tangentSpaceProdEquiv_verticalTranslationField,
      ContinuousLinearEquiv.apply_symm_apply, inner_zero_left, zero_add]
    change inner ℝ (1 : ℝ) (1 : ℝ) = 1
    simp
  have heq := hsol.2 0 ν₀ hν₀_mem
  linarith

/-- **Negative witness (closed sphere non-existence)**: for every $n, m \in \mathbb{N}$,
no $C^2$ isometric immersion of the unit sphere $S^n$ into $\mathbb{R}^m \times \mathbb{R}$ is a
`verticalTranslationField`-soliton. -/
theorem not_isKillingSoliton_verticalTranslationField_sphere (n m : ℕ)
    {φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
      EuclideanSpace ℝ (Fin m) × ℝ}
    (hφ : IsIsometricImmersion (𝓡 n)
      (𝓘(ℝ, EuclideanSpace ℝ (Fin m)).prod 𝓘(ℝ)) 2 φ) :
    ¬ IsKillingSoliton (𝓡 n)
        (𝓘(ℝ, EuclideanSpace ℝ (Fin m)).prod 𝓘(ℝ)) φ
        (verticalTranslationField 𝓘(ℝ, EuclideanSpace ℝ (Fin m))) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  let p₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
    ⟨WithLp.toLp 2 (fun i : Fin (n + 1) ↦ if i = 0 then (1 : ℝ) else 0), by
      rw [mem_sphere_zero_iff_norm, norm_eq_sqrt_real_inner, PiLp.inner_apply]
      simp⟩
  let _ : Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := ⟨p₀⟩
  exact not_isKillingSoliton_verticalTranslationField_of_closed_nonempty hφ

end ConcreteWitnesses

end Manifold

end
