module

public import PaperLib.Geometry.InformationGeometry.FisherRao.Simplex
public import PaperLib.Geometry.InformationGeometry.FisherRao.SimplexMetric
public import PaperLib.Geometry.InformationGeometry.Core.FisherRaoMonotonicity
public import PaperLib.Geometry.InformationGeometry.Core.StatisticalManifold
public import PaperLib.InformationTheory.FisherInformation.FisherRao.Basic
public import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.InformationTheory.KullbackLeibler.Finite

/-!
# Bregman Divergence, Generalized Pythagorean Theorem, and Information Projections

Divergence geometry, Eguchi recovery, information projections, and canonical statistical-manifold
instantiations built atop `StatisticalManifold`, `FisherRaoMonotonicity`,
`PaperLib.Geometry.InformationGeometry.FisherRao.Simplex`, and
`PaperLib.InformationTheory.FisherInformation.FisherRao.Basic`.

## Main declarations

- `Geometry.StatisticalManifold.DuallyFlatHessianStructure.bregman_three_point`,
  `Geometry.StatisticalManifold.DuallyFlatHessianStructure.bregman_add_symm`,
  `Geometry.StatisticalManifold.DuallyFlatHessianStructure.eguchi_metric_recovery_first`,
  `Geometry.StatisticalManifold.DuallyFlatHessianStructure.eguchi_metric_recovery_mixed`,
  `Geometry.StatisticalManifold.DuallyFlatHessianStructure.tendsto_two_mul_bregman_div_sq`,
  `Geometry.StatisticalManifold.DuallyFlatHessianStructure.eguchi_primal_connection_recovery`, and
  `Geometry.StatisticalManifold.DuallyFlatHessianStructure.eguchi_dual_connection_recovery`:
  Eguchi metric and `±1`-connection recovery from the canonical Bregman divergence.
- `Geometry.StatisticalManifold.bregmanDivergence_generalizedPythagorean`: Generalized
  Pythagorean Theorem under `g_ψ`-orthogonality at `q ∈ S.domain`.
- `Geometry.StatisticalManifold.DuallyFlatHessianStructure.primalProjection_iff_orthogonal`,
  `Geometry.StatisticalManifold.DuallyFlatHessianStructure.primalProjection_unique`,
  `Geometry.StatisticalManifold.DuallyFlatHessianStructure.dualProjection_iff_orthogonal`,
  `Geometry.StatisticalManifold.DuallyFlatHessianStructure.dualProjection_unique`,
  `Geometry.StatisticalManifold.DuallyFlatHessianStructure`
  (`exists_unique_primalProjection_of_compact`, `exists_dualProjection_of_compact`), and
  `Geometry.StatisticalManifold.informationProjection_dualProjection_unique`: orthogonality
  characterizations, compactness existence, and uniqueness of primal (`e`-) and dual (`m`-)
  information projections.
- `Geometry.StatisticalManifold.quadDuallyFlat`,
  `Geometry.StatisticalManifold.klDiv_multivariateGaussian_id_eq_quadDuallyFlat`,
  `Geometry.StatisticalManifold.exists_unique_quadDuallyFlat_projection`,
  `Geometry.StatisticalManifold.expSumDuallyFlat`,
  `Geometry.StatisticalManifold.expSumDuallyFlat_nontrivial_witness`,
  `Geometry.StatisticalManifold.simplexDuallyFlat`,
  `Geometry.StatisticalManifold.ofReal_simplexDuallyFlat_bregman_eq_klDiv`, and
  `Geometry.StatisticalManifold.simplexDuallyFlat_metric_eq_fisherRaoMetric`: canonical Gaussian,
  separable exponential, and open `2`-simplex instantiations bridged directly to
  `PaperLib.InformationGeometry.OpenSimplex` / `PaperLib.InformationGeometry.fisherRaoMetric` and
  `InformationTheory.OpenProbSimplex` / `InformationTheory.fisherRaoInner`.
-/

public section
noncomputable section

open Filter InnerProductSpace MeasureTheory ProbabilityTheory Set
open scoped ContDiff ENNReal InnerProductSpace Manifold Matrix Topology

namespace Geometry.StatisticalManifold

section BregmanPythagorean
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Three-point Bregman divergence decomposition
`D_ψ(p ‖ r) = D_ψ(p ‖ q) + D_ψ(q ‖ r) + ⟪p - q, η(q) - η(r)⟫`. -/
theorem DuallyFlatHessianStructure.bregman_three_point (S : DuallyFlatHessianStructure E)
    (p q r : E) :
    S.bregman p r =
      S.bregman p q + S.bregman q r + ⟪p - q, S.dualCoord q - S.dualCoord r⟫_ℝ := by
  rw [S.bregman_eq_sub, S.bregman_eq_sub, S.bregman_eq_sub, inner_sub_right,
    S.inner_dualCoord_right, S.inner_dualCoord_right,
    show p - r = (p - q) + (q - r) by abel, map_add, map_sub, map_sub]; ring

/-- Symmetrized Bregman divergence identity
`D_ψ(p ‖ q) + D_ψ(q ‖ p) = ⟪p - q, η(p) - η(q)⟫`. -/
theorem DuallyFlatHessianStructure.bregman_add_symm (S : DuallyFlatHessianStructure E)
    (p q : E) :
    S.bregman p q + S.bregman q p = ⟪p - q, S.dualCoord p - S.dualCoord q⟫_ℝ := by
  have h := S.bregman_three_point p q p
  rw [S.bregman_self, ← neg_sub (S.dualCoord p) (S.dualCoord q), inner_neg_right] at h
  linarith

/-- First-argument Fréchet derivative of `w ↦ S.bregman w y` at `z ∈ S.domain`. -/
theorem DuallyFlatHessianStructure.hasFDerivAt_bregman_first (S : DuallyFlatHessianStructure E)
    {z : E} (hz : z ∈ S.domain) (y : E) :
    HasFDerivAt (fun w : E ↦ S.bregman w y)
      (fderiv ℝ S.potential z - fderiv ℝ S.potential y) z := by
  have hlin : HasFDerivAt (fun w : E ↦ ⟪w, S.dualCoord y⟫_ℝ) (fderiv ℝ S.potential y) z := by
    rw [show (fun w : E ↦ ⟪w, S.dualCoord y⟫_ℝ) = fun w ↦ fderiv ℝ S.potential y w from
      funext fun w ↦ S.inner_dualCoord_right y w]
    exact (fderiv ℝ S.potential y).hasFDerivAt
  rw [show (fun w : E ↦ S.bregman w y) =
      fun w ↦ S.potential w + S.dualPotential y - ⟪w, S.dualCoord y⟫_ℝ from
    funext fun w ↦ S.bregman_def w y]
  exact ((S.differentiableAt hz).hasFDerivAt.add_const (S.dualPotential y)).sub hlin

private theorem DuallyFlatHessianStructure.hasFDerivAt_fderiv_apply
    (S : DuallyFlatHessianStructure E) {x : E} (hx : x ∈ S.domain) (u : E) :
    HasFDerivAt (fun z : E ↦ fderiv ℝ S.potential z u)
      ((ContinuousLinearMap.apply ℝ ℝ u).comp (fderiv ℝ (fderiv ℝ S.potential) x)) x :=
  (ContinuousLinearMap.apply ℝ ℝ u).hasFDerivAt.comp x
    (((S.contDiffAt_two hx).fderiv_right (m := 1) (by norm_num)).differentiableAt
      one_ne_zero).hasFDerivAt

private theorem DuallyFlatHessianStructure.fderiv_bregman_first_apply
    (S : DuallyFlatHessianStructure E) {x : E} (hx : x ∈ S.domain) (y u v : E) :
    fderiv ℝ (fun z : E ↦ fderiv ℝ (fun w : E ↦ S.bregman w y) z u) x v = S.metric x u v := by
  have hev : (fun z : E ↦ fderiv ℝ (fun w : E ↦ S.bregman w y) z u) =ᶠ[𝓝 x]
      fun z ↦ fderiv ℝ S.potential z u - fderiv ℝ S.potential y u := by
    filter_upwards [S.isOpen_domain.mem_nhds hx] with z hz
    rw [(S.hasFDerivAt_bregman_first hz y).fderiv, sub_apply]
  rw [(((S.hasFDerivAt_fderiv_apply hx u).sub_const _).congr_of_eventuallyEq hev).fderiv,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
    ← S.metric_apply, S.metric_comm hx]

/-- **Eguchi metric recovery (first-argument Hessian)**: `D_v D_u D_ψ(· ‖ x)|_x = g_ψ(x)(u, v)`. -/
theorem DuallyFlatHessianStructure.eguchi_metric_recovery_first (S : DuallyFlatHessianStructure E)
    {x : E} (hx : x ∈ S.domain) (u v : E) :
    fderiv ℝ (fun z : E ↦ fderiv ℝ (fun w : E ↦ S.bregman w x) z u) x v = S.metric x u v :=
  S.fderiv_bregman_first_apply hx x u v

/-- **Eguchi mixed second-derivative metric recovery**:
`D^{(2)}_v D^{(1)}_u D_ψ(z ‖ y)|_{z = y = x} = -g_ψ(x)(u, v)`. -/
theorem DuallyFlatHessianStructure.eguchi_metric_recovery_mixed (S : DuallyFlatHessianStructure E)
    {x : E} (hx : x ∈ S.domain) (u v : E) :
    fderiv ℝ (fun y : E ↦ fderiv ℝ (fun z : E ↦ S.bregman z y) x u) x v = -S.metric x u v := by
  have hfun : (fun y : E ↦ fderiv ℝ (fun z : E ↦ S.bregman z y) x u) =
      fun y ↦ fderiv ℝ S.potential x u - fderiv ℝ S.potential y u :=
    funext fun y ↦ by rw [(S.hasFDerivAt_bregman_first hx y).fderiv, sub_apply]
  rw [hfun, ((S.hasFDerivAt_fderiv_apply hx u).const_sub _).fderiv, neg_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
    ← S.metric_apply, S.metric_comm hx]

/-- **Second-variation recovery of `g_ψ`**:
`lim_{t → 0} 2 D_ψ(x + t u ‖ x) / t² = g_ψ(x)(u, u)`. -/
theorem DuallyFlatHessianStructure.tendsto_two_mul_bregman_div_sq
    (S : DuallyFlatHessianStructure E) {x : E} (hx : x ∈ S.domain) (u : E) :
    Tendsto (fun t : ℝ ↦ 2 * S.bregman (x + t • u) x / t ^ 2) (𝓝[≠] 0) (𝓝 (S.metric x u u)) := by
  have hline_ev : ∀ᶠ t : ℝ in 𝓝 0, x + t • u ∈ S.domain :=
    (continuous_const.add (continuous_id.smul continuous_const)).continuousAt.preimage_mem_nhds
      (S.isOpen_domain.mem_nhds (by simpa using hx))
  have hline_d (t : ℝ) : HasDerivAt (fun s : ℝ ↦ x + s • u) u t := by
    simpa using ((hasDerivAt_id t).smul_const u).const_add x
  have hff' : ∀ᶠ t : ℝ in 𝓝[≠] 0, HasDerivAt (fun s : ℝ ↦ 2 * S.bregman (x + s • u) x)
      (2 * (fderiv ℝ S.potential (x + t • u) u - fderiv ℝ S.potential x u)) t := by
    filter_upwards [nhdsWithin_le_nhds hline_ev] with t ht
    exact ((S.hasFDerivAt_bregman_first ht x).comp_hasDerivAt t (hline_d t)).const_mul 2
  have hgg' : ∀ᶠ t : ℝ in 𝓝[≠] 0, HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t :=
    Filter.Eventually.of_forall fun t ↦ by simpa using hasDerivAt_pow 2 t
  have hg'0 : ∀ᶠ t : ℝ in 𝓝[≠] 0, 2 * t ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with t ht using mul_ne_zero two_ne_zero ht
  have hf0 : Tendsto (fun t : ℝ ↦ 2 * S.bregman (x + t • u) x) (𝓝[≠] 0) (𝓝 0) := by
    have hcont : ContinuousAt (fun t : ℝ ↦ 2 * S.bregman (x + t • u) x) 0 :=
      (((S.hasFDerivAt_bregman_first (by simpa using hx) x).comp_hasDerivAt 0
        (hline_d 0)).const_mul 2).continuousAt
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hg0 : Tendsto (fun t : ℝ ↦ t ^ 2) (𝓝[≠] 0) (𝓝 0) := by
    simpa using ((continuous_pow 2).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  have hg'_deriv : HasDerivAt
      (fun t : ℝ ↦ fderiv ℝ S.potential (x + t • u) u - fderiv ℝ S.potential x u)
      (S.metric x u u) 0 := by
    have hcomp := (show HasFDerivAt (fun y : E ↦ fderiv ℝ S.potential y u) _ (x + (0 : ℝ) • u) by
      simpa using S.hasFDerivAt_fderiv_apply hx u).comp_hasDerivAt 0 (hline_d 0)
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
      ← S.metric_apply] at hcomp
    exact hcomp.sub_const _
  have hdiv : Tendsto (fun t : ℝ ↦
      (2 * (fderiv ℝ S.potential (x + t • u) u - fderiv ℝ S.potential x u)) / (2 * t))
      (𝓝[≠] 0) (𝓝 (S.metric x u u)) := by
    refine (hasDerivAt_iff_tendsto_slope_zero.mp hg'_deriv).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp only [zero_add, zero_smul, add_zero, sub_self, sub_zero, smul_eq_mul]; field_simp [ht]
  exact HasDerivAt.lhopital_zero_nhdsNE hff' hgg' hg'0 hf0 hg0 hdiv

/-- **Eguchi recovery of the primal (`+1`) connection** (`Γ^{(1)} = 0`). -/
theorem DuallyFlatHessianStructure.eguchi_primal_connection_recovery
    (S : DuallyFlatHessianStructure E) {x : E} (hx : x ∈ S.domain) (u v w : E) :
    -fderiv ℝ (fun y : E ↦
        fderiv ℝ (fun z : E ↦ fderiv ℝ (fun p : E ↦ S.bregman p y) z u) x v) x w = 0 := by
  have hconst : (fun y : E ↦
      fderiv ℝ (fun z : E ↦ fderiv ℝ (fun p : E ↦ S.bregman p y) z u) x v) =
      fun _ ↦ S.metric x u v := funext fun y ↦ S.fderiv_bregman_first_apply hx y u v
  rw [hconst, fderiv_const_apply]; simp

/-- **Eguchi recovery of the dual (`-1`) connection** (`Γ^{(-1)} = C_ψ`). -/
theorem DuallyFlatHessianStructure.eguchi_dual_connection_recovery
    (S : DuallyFlatHessianStructure E) {x : E} (hx : x ∈ S.domain) (u v w : E) :
    -fderiv ℝ (fun y : E ↦
        fderiv ℝ (fun q : E ↦ fderiv ℝ (fun p : E ↦ S.bregman p q) x u) y v) x w =
      S.cubicForm x w v u := by
  have hev : (fun y : E ↦ fderiv ℝ (fun q : E ↦ fderiv ℝ (fun p : E ↦ S.bregman p q) x u) y v)
      =ᶠ[𝓝 x] fun y ↦ -fderiv ℝ (fderiv ℝ S.potential) y v u := by
    filter_upwards [S.isOpen_domain.mem_nhds hx] with y hy
    have hfun : (fun q : E ↦ fderiv ℝ (fun p : E ↦ S.bregman p q) x u) =
        fun q ↦ fderiv ℝ S.potential x u - fderiv ℝ S.potential q u :=
      funext fun q ↦ by rw [(S.hasFDerivAt_bregman_first hx q).fderiv, sub_apply]
    rw [hfun, ((S.hasFDerivAt_fderiv_apply hy u).const_sub _).fderiv, neg_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
  have hdiff3 : DifferentiableAt ℝ (fun y ↦ fderiv ℝ (fderiv ℝ S.potential) y) x :=
    (((S.contDiffAt hx).fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1)
      (by norm_num)).differentiableAt one_ne_zero
  have hd3 : HasFDerivAt (fun y : E ↦ -fderiv ℝ (fderiv ℝ S.potential) y v u)
      (-((ContinuousLinearMap.apply ℝ ℝ u).comp
        ((ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) v).comp
          (fderiv ℝ (fun y ↦ fderiv ℝ (fderiv ℝ S.potential) y) x)))) x :=
    ((ContinuousLinearMap.apply ℝ ℝ u).hasFDerivAt.comp x
      ((ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) v).hasFDerivAt.comp x hdiff3.hasFDerivAt)).neg
  rw [(hd3.congr_of_eventuallyEq hev).fderiv, neg_apply, neg_neg,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply, ContinuousLinearMap.apply_apply,
    S.cubicForm_apply]

/-- **Generalized Pythagorean Theorem for Bregman / $\psi$-divergences**:
$g_\psi$-orthogonality at `q ∈ S.domain` of the primal $e$-geodesic tangent `p - q` and dual
$m$-geodesic tangent `(Dη(q))⁻¹ (η(r) - η(q))` is equivalent to `⟪p - q, η(r) - η(q)⟫ = 0`, and
implies `D_ψ(p ‖ r) = D_ψ(p ‖ q) + D_ψ(q ‖ r)`. -/
theorem bregmanDivergence_generalizedPythagorean (S : DuallyFlatHessianStructure E)
    {p q r : E} (hq : q ∈ S.domain) :
    (S.metric q (p - q) ((S.hessianEquiv hq).symm (S.dualCoord r - S.dualCoord q)) = 0 ↔
        ⟪p - q, S.dualCoord r - S.dualCoord q⟫_ℝ = 0) ∧
      (S.metric q (p - q) ((S.hessianEquiv hq).symm (S.dualCoord r - S.dualCoord q)) = 0 →
        S.bregman p r = S.bregman p q + S.bregman q r) := by
  have hbio := S.metric_apply_hessianEquiv_symm hq (p - q) (S.dualCoord r - S.dualCoord q)
  refine ⟨by rw [hbio], fun horth ↦ ?_⟩
  rw [hbio] at horth
  have hneg : ⟪p - q, S.dualCoord q - S.dualCoord r⟫_ℝ = 0 := by
    rw [← neg_sub (S.dualCoord r) (S.dualCoord q), inner_neg_right, horth, neg_zero]
  rw [S.bregman_three_point p q r, hneg, add_zero]

end BregmanPythagorean

section InformationProjections
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Primal (`e`-flat) information projection orthogonality characterization** onto a relatively
open slice `S₁` of an affine subspace `P`. -/
theorem DuallyFlatHessianStructure.primalProjection_iff_orthogonal
    (S : DuallyFlatHessianStructure E) {P : AffineSubspace ℝ E} {S₁ : Set E}
    (hS₁dom : S₁ ⊆ S.domain) (hS₁P : S₁ ⊆ (P : Set E))
    (hS₁open : IsOpen (((↑) : P → E) ⁻¹' S₁)) {p q : E} (hq : q ∈ S₁) :
    (∀ z ∈ S₁, S.bregman q p ≤ S.bregman z p) ↔ S.dualCoord q - S.dualCoord p ∈ P.directionᗮ := by
  constructor
  · intro hmin
    refine (Submodule.mem_orthogonal' _ _).mpr fun v hv ↦ ?_
    let γ : ℝ → P := fun t ↦
      ⟨q + t • v, by
        rw [add_comm]
        exact P.vadd_mem_of_mem_direction (P.direction.smul_mem t hv) (hS₁P hq)⟩
    have hγ_cont : Continuous γ :=
      Continuous.subtype_mk (continuous_const.add (continuous_id.smul continuous_const)) _
    have h0_mem : (0 : ℝ) ∈ γ ⁻¹' (((↑) : P → E) ⁻¹' S₁) := by simpa [γ] using hq
    obtain ⟨δ, hδ_pos, hδ_sub⟩ :=
      Metric.isOpen_iff.mp (hS₁open.preimage hγ_cont) 0 h0_mem
    have hlocal : IsLocalMin (fun t : ℝ ↦ S.bregman (q + t • v) p) 0 := by
      refine Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hδ_pos) fun t ht ↦ ?_
      have htS₁ : q + t • v ∈ S₁ := hδ_sub ht
      simpa using hmin (q + t • v) htS₁
    have hline : HasDerivAt (fun t : ℝ ↦ q + t • v) v (0 : ℝ) := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add q
    have hfb : HasFDerivAt (fun w : E ↦ S.bregman w p)
        (fderiv ℝ S.potential q - fderiv ℝ S.potential p) (q + (0 : ℝ) • v) := by
      simpa using S.hasFDerivAt_bregman_first (hS₁dom hq) p
    have hd : HasDerivAt (fun t : ℝ ↦ S.bregman (q + t • v) p)
        ⟪S.dualCoord q - S.dualCoord p, v⟫_ℝ 0 := by
      have hfd := hfb.comp_hasDerivAt (0 : ℝ) hline
      rwa [sub_apply, ← S.inner_dualCoord_left q v,
        ← S.inner_dualCoord_left p v, ← inner_sub_left] at hfd
    exact hlocal.hasDerivAt_eq_zero hd
  · intro horth z hz
    have hzq : z - q ∈ P.direction := by
      simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction (hS₁P hz) (hS₁P hq)
    have hinner : ⟪z - q, S.dualCoord q - S.dualCoord p⟫_ℝ = 0 := by
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal' _ _).mp horth (z - q) hzq
    have h3 := S.bregman_three_point z q p
    have hnn := S.bregman_nonneg (hS₁dom hz) (hS₁dom hq)
    linarith

/-- **Uniqueness of the primal (`e`-flat) information projection** onto a relatively open slice
`S₁` of an affine subspace `P`. -/
theorem DuallyFlatHessianStructure.primalProjection_unique
    (S : DuallyFlatHessianStructure E) {P : AffineSubspace ℝ E} {S₁ : Set E}
    (hS₁dom : S₁ ⊆ S.domain) (hS₁P : S₁ ⊆ (P : Set E))
    (hS₁open : IsOpen (((↑) : P → E) ⁻¹' S₁)) {p q₁ q₂ : E} (hq₁ : q₁ ∈ S₁) (hq₂ : q₂ ∈ S₁)
    (hmin₁ : ∀ z ∈ S₁, S.bregman q₁ p ≤ S.bregman z p)
    (hmin₂ : ∀ z ∈ S₁, S.bregman q₂ p ≤ S.bregman z p) : q₁ = q₂ := by
  have h1 := (S.primalProjection_iff_orthogonal hS₁dom hS₁P hS₁open hq₁).mp hmin₁
  have h2 := (S.primalProjection_iff_orthogonal hS₁dom hS₁P hS₁open hq₂).mp hmin₂
  have horth : S.dualCoord q₁ - S.dualCoord q₂ ∈ P.directionᗮ := by
    have hd := P.directionᗮ.sub_mem h1 h2
    rwa [sub_sub_sub_cancel_right] at hd
  have hdir : q₁ - q₂ ∈ P.direction := by
    simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction (hS₁P hq₁) (hS₁P hq₂)
  have hinner : ⟪q₁ - q₂, S.dualCoord q₁ - S.dualCoord q₂⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact (Submodule.mem_orthogonal' _ _).mp horth (q₁ - q₂) hdir
  have hsymm := S.bregman_add_symm q₁ q₂
  have hnn₁ := S.bregman_nonneg (hS₁dom hq₁) (hS₁dom hq₂)
  have hnn₂ := S.bregman_nonneg (hS₁dom hq₂) (hS₁dom hq₁)
  have hb0 : S.bregman q₁ q₂ = 0 := by linarith
  exact (S.bregman_eq_zero_iff (hS₁dom hq₁) (hS₁dom hq₂)).mp hb0

private theorem DuallyFlatHessianStructure.hasFDerivAt_bregman_second
    (S : DuallyFlatHessianStructure E) (p : E) {q : E} (hq : q ∈ S.domain) :
    HasFDerivAt (fun y : E ↦ S.bregman p y)
      ((InnerProductSpace.toDual ℝ E (q - p)).comp (S.hessianOp q)) q := by
  have hfun : (fun y : E ↦ S.bregman p y) =
      fun y ↦ S.potential p - S.potential y + ⟪y - p, S.dualCoord y⟫_ℝ :=
    funext fun y ↦ by
      rw [S.bregman_def, S.dualPotential_apply, inner_sub_left]; ring
  have hdiff1 : HasFDerivAt (fun y : E ↦ S.potential p - S.potential y)
      (-fderiv ℝ S.potential q) q :=
    (S.differentiableAt hq).hasFDerivAt.const_sub (S.potential p)
  have hdiff2 : HasFDerivAt (fun y : E ↦ ⟪y - p, S.dualCoord y⟫_ℝ)
      ((fderivInnerCLM ℝ (q - p, S.dualCoord q)).comp
        ((ContinuousLinearMap.id ℝ E).prod (S.hessianOp q))) q :=
    HasFDerivAt.inner ℝ ((hasFDerivAt_id q).sub_const p) (S.hasFDerivAt_dualCoord hq)
  rw [hfun]
  refine (hdiff1.add hdiff2).congr_fderiv (ContinuousLinearMap.ext fun u ↦ ?_)
  simp only [add_apply, neg_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, fderivInnerCLM_apply,
    InnerProductSpace.toDual_apply_apply, S.inner_dualCoord_right q u]
  ring

private theorem DuallyFlatHessianStructure.hasStrictFDerivAt_dualCoord
    (S : DuallyFlatHessianStructure E) {q : E} (hq : q ∈ S.domain) :
    HasStrictFDerivAt S.dualCoord (S.hessianEquiv hq : E →L[ℝ] E) q := by
  let Φ : (E →L[ℝ] ℝ) →L[ℝ] E := (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearMap
  have hc : ContDiffAt ℝ 2 S.dualCoord q := by
    rw [show S.dualCoord = Φ ∘ fderiv ℝ S.potential from
      funext fun y ↦ by rw [DuallyFlatHessianStructure.dualCoord_apply]; rfl]
    exact Φ.contDiff.contDiffAt.comp q ((S.contDiffAt hq).fderiv_right (m := 2) (by norm_num))
  have hfd : HasFDerivAt S.dualCoord (S.hessianEquiv hq : E →L[ℝ] E) q := by
    convert S.hasFDerivAt_dualCoord hq using 1
    ext u; exact S.hessianEquiv_apply hq u
  exact hc.hasStrictFDerivAt hfd (by norm_num)

/-- **Dual (`m`-flat) information projection orthogonality characterization** onto a slice `S₂`
whose dual-coordinate image is relatively open in an affine subspace `Q`. -/
theorem DuallyFlatHessianStructure.dualProjection_iff_orthogonal
    (S : DuallyFlatHessianStructure E) {Q : AffineSubspace ℝ E} {S₂ : Set E}
    (hS₂dom : S₂ ⊆ S.domain) (hS₂Q : S.dualCoord '' S₂ ⊆ (Q : Set E))
    (hS₂open : IsOpen (((↑) : Q → E) ⁻¹' (S.dualCoord '' S₂))) {p q : E} (hq : q ∈ S₂) :
    (∀ z ∈ S₂, S.bregman p q ≤ S.bregman p z) ↔ q - p ∈ Q.directionᗮ := by
  constructor
  · intro hmin
    refine (Submodule.mem_orthogonal' _ _).mpr fun w hw ↦ ?_
    have hf := S.hasStrictFDerivAt_dualCoord (hS₂dom hq)
    let g := hf.localInverse S.dualCoord (S.hessianEquiv (hS₂dom hq)) q
    let γ : ℝ → E := fun t ↦ g (S.dualCoord q + t • w)
    have hηqQ : S.dualCoord q ∈ (Q : Set E) := hS₂Q ⟨q, hq, rfl⟩
    let lineQ : ℝ → Q := fun t ↦
      ⟨S.dualCoord q + t • w, by
        rw [add_comm]
        exact Q.vadd_mem_of_mem_direction (Q.direction.smul_mem t hw) hηqQ⟩
    have hlineQ_cont : Continuous lineQ :=
      Continuous.subtype_mk (continuous_const.add (continuous_id.smul continuous_const)) _
    have hline_d : HasDerivAt (fun t : ℝ ↦ S.dualCoord q + t • w) w (0 : ℝ) := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add (S.dualCoord q)
    have hline_tend : Tendsto (fun t : ℝ ↦ S.dualCoord q + t • w) (𝓝 (0 : ℝ))
        (𝓝 (S.dualCoord q)) := by
      simpa using hline_d.continuousAt.tendsto
    have hγ_tend : Tendsto γ (𝓝 (0 : ℝ)) (𝓝 q) := hf.localInverse_tendsto.comp hline_tend
    have hev_dom : ∀ᶠ t : ℝ in 𝓝 0, γ t ∈ S.domain :=
      hγ_tend.eventually (S.isOpen_domain.mem_nhds (hS₂dom hq))
    have hev_rinv : ∀ᶠ t : ℝ in 𝓝 0, S.dualCoord (γ t) = S.dualCoord q + t • w :=
      hline_tend.eventually hf.eventually_right_inverse
    have h0_mem : (0 : ℝ) ∈ lineQ ⁻¹' (((↑) : Q → E) ⁻¹' (S.dualCoord '' S₂)) := by
      simpa [lineQ] using ⟨q, hq, rfl⟩
    have hev_img : ∀ᶠ t : ℝ in 𝓝 0, S.dualCoord q + t • w ∈ S.dualCoord '' S₂ :=
      (hS₂open.preimage hlineQ_cont).mem_nhds h0_mem
    have hlocal : IsLocalMin (fun t : ℝ ↦ S.bregman p (γ t)) 0 := by
      filter_upwards [hev_dom, hev_rinv, hev_img] with t ht_dom ht_rinv ht_img
      rcases ht_img with ⟨z, hzS₂, hηz⟩
      have hγ_eq_z : γ t = z :=
        S.dualCoord_injOn ht_dom (hS₂dom hzS₂) (ht_rinv.trans hηz.symm)
      have hγ0 : γ 0 = q := by simp [γ, g]
      rw [hγ0, hγ_eq_z]
      exact hmin z hzS₂
    have hγ_d : HasDerivAt γ ((S.hessianEquiv (hS₂dom hq)).symm w) (0 : ℝ) := by
      have hg_d : HasFDerivAt g ((S.hessianEquiv (hS₂dom hq)).symm : E →L[ℝ] E)
          (S.dualCoord q + (0 : ℝ) • w) := by
        simpa using hf.to_localInverse.hasFDerivAt
      exact hg_d.comp_hasDerivAt (0 : ℝ) hline_d
    have hγ0 : γ 0 = q := by simp [γ, g]
    have hcomp_d : HasDerivAt (fun t : ℝ ↦ S.bregman p (γ t)) ⟪q - p, w⟫_ℝ 0 := by
      have hb_d : HasFDerivAt (fun y : E ↦ S.bregman p y)
          ((InnerProductSpace.toDual ℝ E (q - p)).comp (S.hessianOp q)) (γ 0) := by
        simpa [hγ0] using S.hasFDerivAt_bregman_second p (hS₂dom hq)
      have hd := hb_d.comp_hasDerivAt (0 : ℝ) hγ_d
      rw [ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply] at hd
      rwa [← S.hessianEquiv_apply (hS₂dom hq), ContinuousLinearEquiv.apply_symm_apply] at hd
    exact hlocal.hasDerivAt_eq_zero hcomp_d
  · intro horth z hz
    have hηqz : S.dualCoord q - S.dualCoord z ∈ Q.direction := by
      simpa [vsub_eq_sub] using
        AffineSubspace.vsub_mem_direction (hS₂Q ⟨q, hq, rfl⟩) (hS₂Q ⟨z, hz, rfl⟩)
    have hinner : ⟪p - q, S.dualCoord q - S.dualCoord z⟫_ℝ = 0 := by
      have h0 := (Submodule.mem_orthogonal' _ _).mp horth (S.dualCoord q - S.dualCoord z) hηqz
      rw [← neg_sub q p, inner_neg_left, h0, neg_zero]
    have h3 := S.bregman_three_point p q z
    have hnn := S.bregman_nonneg (hS₂dom hq) (hS₂dom hz)
    linarith

/-- **Uniqueness of the dual (`m`-flat) information projection** onto a slice `S₂` whose
dual-coordinate image is relatively open in an affine subspace `Q`. -/
theorem DuallyFlatHessianStructure.dualProjection_unique
    (S : DuallyFlatHessianStructure E) {Q : AffineSubspace ℝ E} {S₂ : Set E}
    (hS₂dom : S₂ ⊆ S.domain) (hS₂Q : S.dualCoord '' S₂ ⊆ (Q : Set E))
    (hS₂open : IsOpen (((↑) : Q → E) ⁻¹' (S.dualCoord '' S₂))) {p q₁ q₂ : E}
    (hq₁ : q₁ ∈ S₂) (hq₂ : q₂ ∈ S₂)
    (hmin₁ : ∀ z ∈ S₂, S.bregman p q₁ ≤ S.bregman p z)
    (hmin₂ : ∀ z ∈ S₂, S.bregman p q₂ ≤ S.bregman p z) : q₁ = q₂ := by
  have h1 := (S.dualProjection_iff_orthogonal hS₂dom hS₂Q hS₂open hq₁).mp hmin₁
  have h2 := (S.dualProjection_iff_orthogonal hS₂dom hS₂Q hS₂open hq₂).mp hmin₂
  have horth : q₁ - q₂ ∈ Q.directionᗮ := by
    have hd := Q.directionᗮ.sub_mem h1 h2
    rwa [sub_sub_sub_cancel_right] at hd
  have hdir : S.dualCoord q₁ - S.dualCoord q₂ ∈ Q.direction := by
    simpa [vsub_eq_sub] using
      AffineSubspace.vsub_mem_direction (hS₂Q ⟨q₁, hq₁, rfl⟩) (hS₂Q ⟨q₂, hq₂, rfl⟩)
  have hinner : ⟪q₁ - q₂, S.dualCoord q₁ - S.dualCoord q₂⟫_ℝ = 0 :=
    (Submodule.mem_orthogonal' _ _).mp horth (S.dualCoord q₁ - S.dualCoord q₂) hdir
  have hsymm := S.bregman_add_symm q₁ q₂
  have hnn₁ := S.bregman_nonneg (hS₂dom hq₁) (hS₂dom hq₂)
  have hnn₂ := S.bregman_nonneg (hS₂dom hq₂) (hS₂dom hq₁)
  have hb0 : S.bregman q₁ q₂ = 0 := by linarith
  exact (S.bregman_eq_zero_iff (hS₂dom hq₁) (hS₂dom hq₂)).mp hb0

/-- Existence and uniqueness of the primal projection onto any nonempty compact convex
`K ⊆ S.domain`. -/
theorem DuallyFlatHessianStructure.exists_unique_primalProjection_of_compact
    (S : DuallyFlatHessianStructure E) {K : Set E} (hKsub : K ⊆ S.domain)
    (hKcomp : IsCompact K) (hKne : K.Nonempty) (hKconv : Convex ℝ K) (p : E) :
    ∃! q : E, q ∈ K ∧ ∀ z ∈ K, S.bregman q p ≤ S.bregman z p := by
  have hcont : ContinuousOn (fun z : E ↦ S.bregman z p) K := fun z hz ↦ by
    rw [show (fun w : E ↦ S.bregman w p) =
        fun w ↦ S.potential w + S.dualPotential p - ⟪w, S.dualCoord p⟫_ℝ from
      funext fun w ↦ S.bregman_def w p]
    exact (((S.differentiableAt (hKsub hz)).continuousAt.add continuousAt_const).sub
      (continuousAt_id.inner continuousAt_const)).continuousWithinAt
  obtain ⟨q₀, hq₀K, hmin₀⟩ := hKcomp.exists_isMinOn hKne hcont
  refine ⟨q₀, ⟨hq₀K, fun z hz ↦ hmin₀ hz⟩, ?_⟩
  rintro q₁ ⟨hq₁K, hmin₁⟩; by_contra hne
  set m := (1 / 2 : ℝ) • q₁ + (1 / 2 : ℝ) • q₀
  have hmK : m ∈ K := hKconv hq₁K hq₀K (by norm_num) (by norm_num) (by norm_num)
  have hstrict : S.potential m < (1 / 2 : ℝ) * S.potential q₁ + (1 / 2 : ℝ) * S.potential q₀ := by
    simpa only [smul_eq_mul] using S.strictConvexOn_potential.2 (hKsub hq₁K) (hKsub hq₀K) hne
      (by norm_num) (by norm_num) (by norm_num)
  have hlin : ⟪m, S.dualCoord p⟫_ℝ =
      (1 / 2 : ℝ) * ⟪q₁, S.dualCoord p⟫_ℝ + (1 / 2 : ℝ) * ⟪q₀, S.dualCoord p⟫_ℝ := by
    simp only [m, inner_add_left, real_inner_smul_left]
  have hbm_lt : S.bregman m p < (1 / 2 : ℝ) * S.bregman q₁ p + (1 / 2 : ℝ) * S.bregman q₀ p := by
    rw [S.bregman_def, S.bregman_def, S.bregman_def]; linarith
  have hle0 : S.bregman q₀ p ≤ S.bregman m p := hmin₀ hmK
  linarith [hmin₁ m hmK, hle0]

/-- Existence of a dual projection onto any nonempty compact `K ⊆ S.domain`. -/
theorem DuallyFlatHessianStructure.exists_dualProjection_of_compact
    (S : DuallyFlatHessianStructure E) {K : Set E} (hKsub : K ⊆ S.domain)
    (hKcomp : IsCompact K) (hKne : K.Nonempty) (p : E) :
    ∃ q ∈ K, ∀ z ∈ K, S.bregman p q ≤ S.bregman p z := by
  have hcont : ContinuousOn (fun z : E ↦ S.bregman p z) K := fun z hz ↦ by
    rw [show (fun w : E ↦ S.bregman p w) =
        fun w ↦ S.potential p + (⟪w, S.dualCoord w⟫_ℝ - S.potential w) - ⟪p, S.dualCoord w⟫_ℝ from
      funext fun w ↦ by rw [S.bregman_def, S.dualPotential_apply]]
    have hηcont := (S.hasFDerivAt_dualCoord (hKsub hz)).continuousAt
    exact ((continuousAt_const.add
      ((continuousAt_id.inner hηcont).sub (S.differentiableAt (hKsub hz)).continuousAt)).sub
      (continuousAt_const.inner hηcont)).continuousWithinAt
  obtain ⟨q₀, hq₀K, hmin₀⟩ := hKcomp.exists_isMinOn hKne hcont
  exact ⟨q₀, hq₀K, fun z hz ↦ hmin₀ hz⟩

/-- **Primal (`e`-flat) and dual (`m`-flat) information projection theorem**:
orthogonality characterization and uniqueness of both projections. -/
theorem informationProjection_dualProjection_unique (S : DuallyFlatHessianStructure E)
    {P Q : AffineSubspace ℝ E} {S₁ S₂ : Set E}
    (hS₁dom : S₁ ⊆ S.domain) (hS₁P : S₁ ⊆ (P : Set E))
    (hS₁open : IsOpen (((↑) : P → E) ⁻¹' S₁))
    (hS₂dom : S₂ ⊆ S.domain) (hS₂Q : S.dualCoord '' S₂ ⊆ (Q : Set E))
    (hS₂open : IsOpen (((↑) : Q → E) ⁻¹' (S.dualCoord '' S₂))) (p : E) :
    (∀ q ∈ S₁, (∀ z ∈ S₁, S.bregman q p ≤ S.bregman z p) ↔
        S.dualCoord q - S.dualCoord p ∈ P.directionᗮ) ∧
      (∀ q₁ ∈ S₁, ∀ q₂ ∈ S₁, (∀ z ∈ S₁, S.bregman q₁ p ≤ S.bregman z p) →
        (∀ z ∈ S₁, S.bregman q₂ p ≤ S.bregman z p) → q₁ = q₂) ∧
      (∀ q ∈ S₂, (∀ z ∈ S₂, S.bregman p q ≤ S.bregman p z) ↔ q - p ∈ Q.directionᗮ) ∧
      (∀ q₁ ∈ S₂, ∀ q₂ ∈ S₂, (∀ z ∈ S₂, S.bregman p q₁ ≤ S.bregman p z) →
        (∀ z ∈ S₂, S.bregman p q₂ ≤ S.bregman p z) → q₁ = q₂) :=
  ⟨fun _ hq ↦ S.primalProjection_iff_orthogonal hS₁dom hS₁P hS₁open hq,
    fun _ hq₁ _ hq₂ hm₁ hm₂ ↦ S.primalProjection_unique hS₁dom hS₁P hS₁open hq₁ hq₂ hm₁ hm₂,
    fun _ hq ↦ S.dualProjection_iff_orthogonal hS₂dom hS₂Q hS₂open hq,
    fun _ hq₁ _ hq₂ hm₁ hm₂ ↦ S.dualProjection_unique hS₂dom hS₂Q hS₂open hq₁ hq₂ hm₁ hm₂⟩

end InformationProjections

section Witnesses

private theorem strictConvexOn_univ_of_hessianPos {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {ψ : E → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hpos : ∀ z d : E, d ≠ 0 → 0 < fderiv ℝ (fderiv ℝ ψ) z d d) :
    StrictConvexOn ℝ Set.univ ψ := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  set d := y - x
  have hd : d ≠ 0 := sub_ne_zero.mpr hxy.symm
  let f : ℝ → ℝ := fun t ↦ ψ (x + t • d)
  have hf_cont : Continuous f :=
    hψ.continuous.comp (continuous_const.add (continuous_id.smul continuous_const))
  have hf_deriv (t : ℝ) : HasDerivAt f (fderiv ℝ ψ (x + t • d) d) t := by
    have hline : HasDerivAt (fun s : ℝ ↦ x + s • d) d t := by
      simpa using ((hasDerivAt_id t).smul_const d).const_add x
    exact ((hψ.differentiable (by simp)).differentiableAt.hasFDerivAt).comp_hasDerivAt t hline
  have hg_deriv (t : ℝ) : HasDerivAt (deriv f) (fderiv ℝ (fderiv ℝ ψ) (x + t • d) d d) t := by
    have heq : deriv f = fun s ↦ fderiv ℝ ψ (x + s • d) d :=
      funext fun s ↦ (hf_deriv s).deriv
    rw [heq]
    have h2 : ContDiffAt ℝ 2 ψ (x + t • d) := (hψ.contDiffAt).of_le (by simp)
    have hfdiff := (h2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hline : HasDerivAt (fun s : ℝ ↦ x + s • d) d t := by
      simpa using ((hasDerivAt_id t).smul_const d).const_add x
    have h1 := ((ContinuousLinearMap.apply ℝ ℝ d).hasFDerivAt.comp (x + t • d)
      hfdiff.hasFDerivAt).comp_hasDerivAt t hline
    rwa [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply] at h1
  have hmono : StrictMono (deriv f) :=
    strictMono_of_deriv_pos fun t ↦ by rw [(hg_deriv t).deriv]; exact hpos (x + t • d) d hd
  have hstrict := StrictMono.strictConvexOn_univ_of_deriv hf_cont hmono
  have hlt := hstrict.2 (mem_univ (0 : ℝ)) (mem_univ (1 : ℝ)) zero_ne_one ha hb hab
  have hxy_eq : x + (a • (0 : ℝ) + b • (1 : ℝ)) • d = a • x + b • y := by
    have ha' : a = 1 - b := by linarith
    rw [ha']; simp only [smul_eq_mul, mul_zero, zero_add, mul_one, d]; module
  have hx0 : f 0 = ψ x := by simp [f]
  have hx1 : f 1 = ψ y := by simp [f, d]
  have hxm : f (a • (0 : ℝ) + b • (1 : ℝ)) = ψ (a • x + b • y) := by
    dsimp only [f]; rw [hxy_eq]
  rw [hx0, hx1, hxm] at hlt
  exact hlt

private theorem contDiff_half_norm_sq_fin2 :
    ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) := by
  rw [show (fun x : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) =
      fun x : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ((x 0) ^ 2 + (x 1) ^ 2) from
    funext fun x ↦ by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [Real.norm_eq_abs, sq_abs]]
  exact contDiff_const.mul (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.pow 2).add
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.pow 2))

private theorem hasFDerivAt_half_norm_sq_fin2 (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) x) x := by
  have h := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (1 / 2 : ℝ)
  convert h using 1
  ext v; simp [smul_eq_mul]

private theorem fderiv_half_norm_sq_fin2_eq :
    fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) =
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).toContinuousLinearMap :=
  funext fun x ↦ (hasFDerivAt_half_norm_sq_fin2 x).fderiv

private theorem strictConvexOn_half_norm_sq_fin2 :
    StrictConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  have hid : a * ((1 / 2 : ℝ) * ‖x‖ ^ 2) + b * ((1 / 2 : ℝ) * ‖y‖ ^ 2) -
      (1 / 2 : ℝ) * ‖a • x + b • y‖ ^ 2 = (1 / 2 : ℝ) * (a * b * ‖x - y‖ ^ 2) := by
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha.le,
      Real.norm_of_nonneg hb.le, mul_pow, mul_pow, real_inner_smul_left, real_inner_smul_right,
      norm_sub_sq_real]
    have ha' : a ^ 2 = a - a * b := by nlinarith
    have hb' : b ^ 2 = b - a * b := by nlinarith
    rw [ha', hb']; ring
  have hpos : 0 < (1 / 2 : ℝ) * (a * b * ‖x - y‖ ^ 2) :=
    mul_pos (by norm_num)
      (mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy))))
  simp only [smul_eq_mul]; linarith

/-- Canonical quadratic / Gaussian dually flat Hessian structure on `ℝ²` with potential
`x ↦ (1 / 2) * ‖x‖ ^ 2`. -/
def quadDuallyFlat : DuallyFlatHessianStructure (EuclideanSpace ℝ (Fin 2)) where
  domain := Set.univ
  potential := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
  isOpen_domain := isOpen_univ
  contDiffOn_potential := (contDiff_half_norm_sq_fin2.of_le (by simp)).contDiffOn
  strictConvexOn_potential := strictConvexOn_half_norm_sq_fin2
  hessian_pos x _ v hv := by
    rw [fderiv_half_norm_sq_fin2_eq,
      (ContinuousLinearMap.hasFDerivAt
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).toContinuousLinearMap).fderiv]
    change ⟪v, v⟫_ℝ > 0
    rw [real_inner_self_eq_norm_sq]
    exact sq_pos_of_pos (norm_pos_iff.mpr hv)

/-- The parameter domain of `quadDuallyFlat` is all of `ℝ²`. -/
@[simp, grind =]
theorem quadDuallyFlat_domain : quadDuallyFlat.domain = Set.univ := by
  rw [quadDuallyFlat]

/-- Pointwise evaluation of the potential of `quadDuallyFlat`. -/
@[simp, grind =]
theorem quadDuallyFlat_potential (x : EuclideanSpace ℝ (Fin 2)) :
    quadDuallyFlat.potential x = (1 / 2 : ℝ) * ‖x‖ ^ 2 := by
  rw [quadDuallyFlat]

/-- The dual coordinate map of `quadDuallyFlat` is the identity. -/
@[simp, grind =]
theorem quadDuallyFlat_dualCoord (x : EuclideanSpace ℝ (Fin 2)) :
    quadDuallyFlat.dualCoord x = x := by
  rw [DuallyFlatHessianStructure.dualCoord_apply, quadDuallyFlat, fderiv_half_norm_sq_fin2_eq]
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm_apply_apply x

/-- The Hessian metric of `quadDuallyFlat` is the Euclidean inner product. -/
@[simp, grind =]
theorem quadDuallyFlat_metric (x u v : EuclideanSpace ℝ (Fin 2)) :
    quadDuallyFlat.metric x u v = ⟪u, v⟫_ℝ := by
  rw [DuallyFlatHessianStructure.metric_apply, quadDuallyFlat, fderiv_half_norm_sq_fin2_eq,
    (ContinuousLinearMap.hasFDerivAt
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).toContinuousLinearMap).fderiv]
  rfl

/-- The Hessian cubic form of `quadDuallyFlat` vanishes identically. -/
@[simp, grind =]
theorem quadDuallyFlat_cubicForm (x u v w : EuclideanSpace ℝ (Fin 2)) :
    quadDuallyFlat.cubicForm x u v w = 0 := by
  rw [DuallyFlatHessianStructure.cubicForm_apply, quadDuallyFlat]
  rw [show (fun y : EuclideanSpace ℝ (Fin 2) ↦
        fderiv ℝ (fderiv ℝ fun x : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) y) =
      fun _ ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).toContinuousLinearMap from
    funext fun y ↦ by
      rw [fderiv_half_norm_sq_fin2_eq,
        (ContinuousLinearMap.hasFDerivAt
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).toContinuousLinearMap).fderiv]]
  simp

/-- The Bregman divergence of `quadDuallyFlat` is half the squared Euclidean distance. -/
@[simp, grind =]
theorem quadDuallyFlat_bregman (p q : EuclideanSpace ℝ (Fin 2)) :
    quadDuallyFlat.bregman p q = (1 / 2 : ℝ) * ‖p - q‖ ^ 2 := by
  rw [DuallyFlatHessianStructure.bregman_eq_sub,
    show quadDuallyFlat.potential = fun x : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2 from
      funext quadDuallyFlat_potential,
    (hasFDerivAt_half_norm_sq_fin2 q).fderiv,
    InnerProductSpace.toDual_apply_apply, inner_sub_right, real_inner_self_eq_norm_sq,
    norm_sub_sq_real, real_inner_comm q p]
  linarith

/-- **Multivariate Gaussian KL divergence equals the quadratic Bregman divergence**. -/
theorem klDiv_multivariateGaussian_id_eq_quadDuallyFlat (m₁ m₂ : EuclideanSpace ℝ (Fin 2)) :
    InformationTheory.klDiv
        (ProbabilityTheory.multivariateGaussian m₁ (1 : Matrix (Fin 2) (Fin 2) ℝ))
        (ProbabilityTheory.multivariateGaussian m₂ (1 : Matrix (Fin 2) (Fin 2) ℝ)) =
      ENNReal.ofReal (quadDuallyFlat.bregman m₂ m₁) := by
  rw [InformationTheory.klDiv_multivariateGaussian_same_cov m₁ m₂ Matrix.PosDef.one,
    quadDuallyFlat_bregman]; congr 1
  simp [Matrix.toEuclideanLin, one_div]

/-- Existence and uniqueness of projection onto any nonempty affine subspace `P ⊆ ℝ²` in the
Gaussian / quadratic family. -/
theorem exists_unique_quadDuallyFlat_projection (P : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))
    (hP : (P : Set (EuclideanSpace ℝ (Fin 2))).Nonempty) (p : EuclideanSpace ℝ (Fin 2)) :
    ∃! q : EuclideanSpace ℝ (Fin 2),
      q ∈ (P : Set (EuclideanSpace ℝ (Fin 2))) ∧
        ∀ z ∈ (P : Set (EuclideanSpace ℝ (Fin 2))),
          quadDuallyFlat.bregman q p ≤ quadDuallyFlat.bregman z p := by
  obtain ⟨p₀, hp₀⟩ := hP
  let q₀ : EuclideanSpace ℝ (Fin 2) := p₀ + P.direction.starProjection (p - p₀)
  have hq₀P : q₀ ∈ (P : Set (EuclideanSpace ℝ (Fin 2))) := by
    simpa [q₀, add_comm] using
      P.vadd_mem_of_mem_direction (Submodule.starProjection_apply_mem P.direction (p - p₀)) hp₀
  have hpre : ((↑) : P → EuclideanSpace ℝ (Fin 2)) ⁻¹' (P : Set _) = Set.univ := by
    ext ⟨z, hz⟩; simp [hz]
  have horth : quadDuallyFlat.dualCoord q₀ - quadDuallyFlat.dualCoord p ∈ P.directionᗮ := by
    rw [quadDuallyFlat_dualCoord, quadDuallyFlat_dualCoord,
      show q₀ - p = -((p - p₀) - P.direction.starProjection (p - p₀)) by dsimp only [q₀]; abel]
    exact P.directionᗮ.neg_mem (Submodule.sub_starProjection_mem_orthogonal (p - p₀))
  have hmin₀ := (quadDuallyFlat.primalProjection_iff_orthogonal
    (quadDuallyFlat_domain ▸ subset_univ _) subset_rfl (hpre ▸ isOpen_univ) hq₀P).mpr horth
  exact ⟨q₀, ⟨hq₀P, hmin₀⟩, fun q₁ ⟨hq₁P, hmin₁⟩ ↦
    quadDuallyFlat.primalProjection_unique (quadDuallyFlat_domain ▸ subset_univ _) subset_rfl
      (hpre ▸ isOpen_univ) hq₁P hq₀P hmin₁ hmin₀⟩

private theorem contDiff_expSum_fin2 :
    ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (x 0) + Real.exp (x 1)) :=
  (Real.contDiff_exp.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff).add
    (Real.contDiff_exp.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff)

private theorem hasFDerivAt_exp_coord (θ : EuclideanSpace ℝ (Fin 2)) (j : Fin 2) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (y j))
      (Real.exp (θ j) • EuclideanSpace.proj (𝕜 := ℝ) j) θ := by
  simpa [Function.comp_def] using
    (Real.hasDerivAt_exp (θ j)).comp_hasFDerivAt θ (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt

private theorem hasFDerivAt_expSum_fin2 (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (y 0) + Real.exp (y 1))
      (Real.exp (x 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
        Real.exp (x 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) x :=
  (hasFDerivAt_exp_coord x 0).add (hasFDerivAt_exp_coord x 1)

private theorem hasFDerivAt_fderiv_expSum_fin2 (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fderiv ℝ fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (y 0) + Real.exp (y 1))
      ((Real.exp (x 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) +
        (Real.exp (x 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight
          (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))) x := by
  rw [show fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (y 0) + Real.exp (y 1)) =
      fun y : EuclideanSpace ℝ (Fin 2) ↦
        Real.exp (y 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
          Real.exp (y 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) from
    funext fun y ↦ (hasFDerivAt_expSum_fin2 y).fderiv]
  exact ((hasFDerivAt_exp_coord x 0).smul_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))).fun_add
    ((hasFDerivAt_exp_coord x 1).smul_const (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)))

private theorem hessian_expSum_fin2 (x u v : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fderiv ℝ fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (y 0) + Real.exp (y 1)) x u v =
      Real.exp (x 0) * u 0 * v 0 + Real.exp (x 1) * u 1 * v 1 := by
  rw [(hasFDerivAt_fderiv_expSum_fin2 x).fderiv]
  simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
    EuclideanSpace.coe_proj, smul_eq_mul]

private theorem cubic_expSum_fin2 (x u v w : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fun y ↦ fderiv ℝ (fderiv ℝ fun z : EuclideanSpace ℝ (Fin 2) ↦
        Real.exp (z 0) + Real.exp (z 1)) y) x u v w =
      Real.exp (x 0) * u 0 * v 0 * w 0 + Real.exp (x 1) * u 1 * v 1 * w 1 := by
  let P0 := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  let P1 := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  let A0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := P0.smulRight P0
  let A1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := P1.smulRight P1
  have hfun : (fun y ↦ fderiv ℝ (fderiv ℝ fun z : EuclideanSpace ℝ (Fin 2) ↦
        Real.exp (z 0) + Real.exp (z 1)) y) =
      fun y ↦ Real.exp (y 0) • A0 + Real.exp (y 1) • A1 := funext fun y ↦ by
    rw [(hasFDerivAt_fderiv_expSum_fin2 y).fderiv]
    ext a b; simp [A0, A1, P0, P1]; ring
  have hd : HasFDerivAt (fun y ↦ Real.exp (y 0) • A0 + Real.exp (y 1) • A1)
      ((Real.exp (x 0) • P0).smulRight A0 + (Real.exp (x 1) • P1).smulRight A1) x :=
    ((hasFDerivAt_exp_coord x 0).smul_const A0).fun_add
      ((hasFDerivAt_exp_coord x 1).smul_const A1)
  rw [hfun, hd.fderiv]
  simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul,
    A0, A1, P0, P1, EuclideanSpace.coe_proj]; ring

private theorem hessian_expSum_fin2_pos (x v : EuclideanSpace ℝ (Fin 2)) (hv : v ≠ 0) :
    0 < fderiv ℝ (fderiv ℝ fun y : EuclideanSpace ℝ (Fin 2) ↦
      Real.exp (y 0) + Real.exp (y 1)) x v v := by
  rw [hessian_expSum_fin2]
  have hne : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
    by_contra! hall; apply hv; ext i; fin_cases i <;> [exact hall.1; exact hall.2]
  rcases hne with h0 | h1
  · linarith [mul_pos (Real.exp_pos (x 0)) (mul_self_pos.mpr h0),
      mul_nonneg (Real.exp_pos (x 1)).le (mul_self_nonneg (v 1))]
  · linarith [mul_pos (Real.exp_pos (x 1)) (mul_self_pos.mpr h1),
      mul_nonneg (Real.exp_pos (x 0)).le (mul_self_nonneg (v 0))]

/-- Non-Euclidean dually flat Hessian structure on `ℝ²` generated by `x ↦ exp(x 0) + exp(x 1)`. -/
def expSumDuallyFlat : DuallyFlatHessianStructure (EuclideanSpace ℝ (Fin 2)) where
  domain := Set.univ
  potential := fun x ↦ Real.exp (x 0) + Real.exp (x 1)
  isOpen_domain := isOpen_univ
  contDiffOn_potential := (contDiff_expSum_fin2.of_le (by simp)).contDiffOn
  strictConvexOn_potential :=
    strictConvexOn_univ_of_hessianPos contDiff_expSum_fin2 hessian_expSum_fin2_pos
  hessian_pos x _ v hv := hessian_expSum_fin2_pos x v hv

/-- The parameter domain of `expSumDuallyFlat` is all of `ℝ²`. -/
@[simp, grind =]
theorem expSumDuallyFlat_domain : expSumDuallyFlat.domain = Set.univ := by
  rw [expSumDuallyFlat]

/-- Pointwise evaluation of the potential of `expSumDuallyFlat`. -/
@[simp, grind =]
theorem expSumDuallyFlat_potential (x : EuclideanSpace ℝ (Fin 2)) :
    expSumDuallyFlat.potential x = Real.exp (x 0) + Real.exp (x 1) := by
  rw [expSumDuallyFlat]

/-- Coordinate evaluation of the dual coordinate map of `expSumDuallyFlat`. -/
@[simp, grind =]
theorem expSumDuallyFlat_dualCoord_apply (x : EuclideanSpace ℝ (Fin 2))
    (i : Fin 2) : expSumDuallyFlat.dualCoord x i = Real.exp (x i) := by
  have h := expSumDuallyFlat.inner_dualCoord_left x (EuclideanSpace.single i 1)
  rw [show expSumDuallyFlat.potential =
        fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (y 0) + Real.exp (y 1) from
      funext expSumDuallyFlat_potential,
    (hasFDerivAt_expSum_fin2 x).fderiv, EuclideanSpace.inner_single_right] at h
  simp only [one_mul, add_apply, smul_apply, EuclideanSpace.coe_proj, smul_eq_mul,
    EuclideanSpace.single, PiLp.single_apply] at h
  fin_cases i <;> simpa using h

/-- Pointwise evaluation of the Hessian metric of `expSumDuallyFlat`. -/
@[simp, grind =]
theorem expSumDuallyFlat_metric (x u v : EuclideanSpace ℝ (Fin 2)) :
    expSumDuallyFlat.metric x u v =
      Real.exp (x 0) * u 0 * v 0 + Real.exp (x 1) * u 1 * v 1 := by
  rw [DuallyFlatHessianStructure.metric_apply, expSumDuallyFlat]
  exact hessian_expSum_fin2 x u v

/-- Pointwise evaluation of the Hessian cubic form of `expSumDuallyFlat`. -/
@[simp, grind =]
theorem expSumDuallyFlat_cubicForm (x u v w : EuclideanSpace ℝ (Fin 2)) :
    expSumDuallyFlat.cubicForm x u v w =
      Real.exp (x 0) * u 0 * v 0 * w 0 + Real.exp (x 1) * u 1 * v 1 * w 1 := by
  rw [DuallyFlatHessianStructure.cubicForm_apply, expSumDuallyFlat]
  exact cubic_expSum_fin2 x u v w

/-- Non-triviality witness for `expSumDuallyFlat`: nonvanishing cubic form, strict Bregman
asymmetry, and vanishing curvature of both conjugate connections. -/
theorem expSumDuallyFlat_nontrivial_witness :
    (∃ x u v w : EuclideanSpace ℝ (Fin 2), expSumDuallyFlat.cubicForm x u v w ≠ 0) ∧
      (∃ x y : EuclideanSpace ℝ (Fin 2),
        expSumDuallyFlat.bregman x y ≠ expSumDuallyFlat.bregman y x) ∧
      let hpot : ContDiff ℝ ∞ expSumDuallyFlat.potential := by
        rw [show expSumDuallyFlat.potential =
            fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (x 0) + Real.exp (x 1) from
          funext expSumDuallyFlat_potential]; exact contDiff_expSum_fin2
      let g := expSumDuallyFlat.toNondegenerateMetric expSumDuallyFlat_domain hpot
      let nablaE := CovariantDerivative.leviCivitaConnection
        𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))
      let nablaM := conjugateConnection g nablaE
      let _ : CovariantDerivative.ContMDiffCovariantDerivative nablaM ∞ :=
        contMDiffCovariantDerivative_conjugateConnection g nablaE
      (∀ x, nablaE.curvatureTensor x = 0) ∧ (∀ x, nablaM.curvatureTensor x = 0) := by
  have hpot : ContDiff ℝ ∞ expSumDuallyFlat.potential := by
    rw [show expSumDuallyFlat.potential =
        fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (x 0) + Real.exp (x 1) from
      funext expSumDuallyFlat_potential]; exact contDiff_expSum_fin2
  have hflat := expSumDuallyFlat.duallyFlat_connections expSumDuallyFlat_domain hpot
  refine ⟨?_, ?_, hflat.2.2.2.1, hflat.2.2.2.2⟩
  · refine ⟨0, EuclideanSpace.single 0 1, EuclideanSpace.single 0 1, EuclideanSpace.single 0 1, ?_⟩
    rw [expSumDuallyFlat_cubicForm]; simp
  · refine ⟨0, EuclideanSpace.single 0 1, ?_⟩
    have hpot_eq : expSumDuallyFlat.potential =
        fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (x 0) + Real.exp (x 1) :=
      funext expSumDuallyFlat_potential
    have h1 : expSumDuallyFlat.bregman 0 (EuclideanSpace.single 0 1) = 1 := by
      rw [DuallyFlatHessianStructure.bregman_eq_sub, hpot_eq, (hasFDerivAt_expSum_fin2 _).fderiv]
      simp [Real.exp_zero]
    have h2 : expSumDuallyFlat.bregman (EuclideanSpace.single 0 1) 0 = Real.exp 1 - 2 := by
      rw [DuallyFlatHessianStructure.bregman_eq_sub, hpot_eq, (hasFDerivAt_expSum_fin2 _).fderiv]
      simp [Real.exp_zero]; ring
    rw [h1, h2]; linarith [Real.exp_one_lt_d9]

/-- Log-partition potential `ψ_Δ(θ) = log (1 + exp(θ 0) + exp(θ 1))` of the open `2`-simplex. -/
def simplexLogPartition (θ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.log (1 + Real.exp (θ 0) + Real.exp (θ 1))

/-- Definitional formula for `simplexLogPartition`. -/
theorem simplexLogPartition_def (θ : EuclideanSpace ℝ (Fin 2)) :
    simplexLogPartition θ = Real.log (1 + Real.exp (θ 0) + Real.exp (θ 1)) := by
  rw [simplexLogPartition]

private theorem simplexPartition_pos (θ : EuclideanSpace ℝ (Fin 2)) :
    0 < 1 + Real.exp (θ 0) + Real.exp (θ 1) := by
  linarith [Real.exp_pos (θ 0), Real.exp_pos (θ 1)]

/-- Natural-coordinate probability vector `θ ↦ p(θ)` on `Fin 3`. -/
def simplexProb (θ : EuclideanSpace ℝ (Fin 2)) (j : Fin 3) : ℝ :=
  if j = 0 then Real.exp (θ 0) / (1 + Real.exp (θ 0) + Real.exp (θ 1))
  else if j = 1 then Real.exp (θ 1) / (1 + Real.exp (θ 0) + Real.exp (θ 1))
  else 1 / (1 + Real.exp (θ 0) + Real.exp (θ 1))

/-- Evaluation of `simplexProb` at state `0`. -/
@[simp, grind =]
theorem simplexProb_zero (θ : EuclideanSpace ℝ (Fin 2)) :
    simplexProb θ 0 = Real.exp (θ 0) / (1 + Real.exp (θ 0) + Real.exp (θ 1)) := by
  rw [simplexProb]; simp

/-- Evaluation of `simplexProb` at state `1`. -/
@[simp, grind =]
theorem simplexProb_one (θ : EuclideanSpace ℝ (Fin 2)) :
    simplexProb θ 1 = Real.exp (θ 1) / (1 + Real.exp (θ 0) + Real.exp (θ 1)) := by
  rw [simplexProb]; simp

/-- Evaluation of `simplexProb` at state `2`. -/
@[simp, grind =]
theorem simplexProb_two (θ : EuclideanSpace ℝ (Fin 2)) :
    simplexProb θ 2 = 1 / (1 + Real.exp (θ 0) + Real.exp (θ 1)) := by
  rw [simplexProb]; simp

/-- Every entry of `simplexProb θ` is strictly positive. -/
theorem simplexProb_pos (θ : EuclideanSpace ℝ (Fin 2)) (j : Fin 3) : 0 < simplexProb θ j := by
  have hZ := simplexPartition_pos θ
  fin_cases j <;> [exact div_pos (Real.exp_pos _) hZ; exact div_pos (Real.exp_pos _) hZ;
    exact div_pos zero_lt_one hZ]

/-- The entries of `simplexProb θ` sum to `1`. -/
theorem simplexProb_sum_eq_one (θ : EuclideanSpace ℝ (Fin 2)) :
    ∑ j : Fin 3, simplexProb θ j = 1 := by
  have hZ := (simplexPartition_pos θ).ne'
  rw [Fin.sum_univ_three, simplexProb_zero, simplexProb_one, simplexProb_two]
  field_simp [hZ]; ring

/-- Canonical `PaperLib.InformationGeometry.OpenSimplex 3` point associated to natural coordinates
`θ`. -/
def simplexOpenSimplex (θ : EuclideanSpace ℝ (Fin 2)) :
    PaperLib.InformationGeometry.OpenSimplex 3 where
  val := WithLp.toLp 2 (simplexProb θ)
  sum_eq_one' := simplexProb_sum_eq_one θ
  pos' := simplexProb_pos θ

/-- Coordinate evaluation of `simplexOpenSimplex`. -/
@[simp, grind =]
theorem simplexOpenSimplex_apply (θ : EuclideanSpace ℝ (Fin 2)) (j : Fin 3) :
    simplexOpenSimplex θ j = simplexProb θ j := by
  rw [simplexOpenSimplex]; rfl

/-- Canonical `InformationTheory.OpenProbSimplex (Fin 3)` point associated to `θ`. -/
def simplexOpenProbSimplex (θ : EuclideanSpace ℝ (Fin 2)) :
    InformationTheory.OpenProbSimplex (Fin 3) :=
  InformationTheory.OpenProbSimplex.ofFun (simplexProb θ)
    (simplexProb_pos θ) (simplexProb_sum_eq_one θ)

/-- Coordinate weights of `simplexOpenProbSimplex`. -/
@[simp, grind =]
theorem simplexOpenProbSimplex_weights (θ : EuclideanSpace ℝ (Fin 2)) (j : Fin 3) :
    (simplexOpenProbSimplex θ).toProbSimplex.weights j = simplexProb θ j := by
  rw [simplexOpenProbSimplex, InformationTheory.OpenProbSimplex.ofFun_weights]

/-- Canonical `PMF (Fin 3)` induced by `simplexProb θ`. -/
def simplexPMF (θ : EuclideanSpace ℝ (Fin 2)) : PMF (Fin 3) :=
  PMF.ofFintype (fun j ↦ ENNReal.ofReal (simplexProb θ j)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ (simplexProb_pos θ j).le),
      simplexProb_sum_eq_one θ, ENNReal.ofReal_one])

/-- Pointwise evaluation of `simplexPMF`. -/
@[simp, grind =]
theorem simplexPMF_apply (θ : EuclideanSpace ℝ (Fin 2)) (j : Fin 3) :
    simplexPMF θ j = ENNReal.ofReal (simplexProb θ j) := by
  rw [simplexPMF, PMF.ofFintype_apply]

/-- Smoothness (`C^∞`) of the simplex log-partition potential `simplexLogPartition`. -/
theorem contDiff_simplexLogPartition : ContDiff ℝ ∞ simplexLogPartition := by
  rw [show simplexLogPartition =
      fun θ : EuclideanSpace ℝ (Fin 2) ↦ Real.log (1 + Real.exp (θ 0) + Real.exp (θ 1)) from
    funext simplexLogPartition_def]
  exact ((contDiff_const.add
    (Real.contDiff_exp.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff)).add
    (Real.contDiff_exp.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff)).log
      fun θ ↦ (simplexPartition_pos θ).ne'

private theorem hasFDerivAt_simplexLogPartition (θ : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt simplexLogPartition
      (simplexProb θ 0 • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
        simplexProb θ 1 • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) θ := by
  have hlog := (Real.hasDerivAt_log (simplexPartition_pos θ).ne').comp_hasFDerivAt θ
    (((hasFDerivAt_exp_coord θ 0).const_add (1 : ℝ)).add (hasFDerivAt_exp_coord θ 1))
  have hL : (1 + Real.exp (θ 0) + Real.exp (θ 1))⁻¹ •
      (Real.exp (θ 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
        Real.exp (θ 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) =
      simplexProb θ 0 • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
        simplexProb θ 1 • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) := by
    ext v; simp only [add_apply, smul_apply, EuclideanSpace.coe_proj, smul_eq_mul,
      simplexProb_zero, simplexProb_one]; ring
  rw [show simplexLogPartition =
      fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.log (1 + Real.exp (y 0) + Real.exp (y 1)) from
    funext simplexLogPartition_def, ← hL]
  simpa [Function.comp_def, Pi.add_apply] using hlog

private theorem hasFDerivAt_simplexProb_coord (θ : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ simplexProb y i.castSucc)
      (simplexProb θ i.castSucc •
        (EuclideanSpace.proj (𝕜 := ℝ) i -
          (simplexProb θ 0 • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
            simplexProb θ 1 • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)))) θ := by
  have hZne := (simplexPartition_pos θ).ne'
  have hinv := (hasDerivAt_inv hZne).comp_hasFDerivAt θ
    (((hasFDerivAt_exp_coord θ 0).const_add (1 : ℝ)).add (hasFDerivAt_exp_coord θ 1))
  have hfun : (fun y : EuclideanSpace ℝ (Fin 2) ↦ simplexProb y i.castSucc) =
      fun y ↦ Real.exp (y i) * (1 + Real.exp (y 0) + Real.exp (y 1))⁻¹ := by
    funext y; fin_cases i <;> simp [div_eq_mul_inv]
  have hL : Real.exp (θ i) • (-((1 + Real.exp (θ 0) + Real.exp (θ 1)) ^ 2)⁻¹ •
      (Real.exp (θ 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
        Real.exp (θ 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))) +
      (1 + Real.exp (θ 0) + Real.exp (θ 1))⁻¹ •
        (Real.exp (θ i) • EuclideanSpace.proj (𝕜 := ℝ) i) =
      simplexProb θ i.castSucc • (EuclideanSpace.proj (𝕜 := ℝ) i -
        (simplexProb θ 0 • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
          simplexProb θ 1 • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))) := by
    ext v; fin_cases i <;> (simp only [Fin.zero_eta, Fin.mk_one, Fin.castSucc_zero,
      Fin.castSucc_one, add_apply, sub_apply, smul_apply, EuclideanSpace.coe_proj, smul_eq_mul,
      simplexProb_zero, simplexProb_one]; field_simp [hZne]; ring)
  rw [hfun, ← hL]; exact (hasFDerivAt_exp_coord θ i).mul (by simpa [Function.comp_def] using hinv)

private theorem hessian_simplexLogPartition (θ u v : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fderiv ℝ simplexLogPartition) θ u v =
      simplexProb θ 0 * u 0 * v 0 + simplexProb θ 1 * u 1 * v 1 -
        (simplexProb θ 0 * u 0 + simplexProb θ 1 * u 1) *
          (simplexProb θ 0 * v 0 + simplexProb θ 1 * v 1) := by
  have hf : fderiv ℝ simplexLogPartition = fun y : EuclideanSpace ℝ (Fin 2) ↦
      simplexProb y (0 : Fin 2).castSucc • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
        simplexProb y (1 : Fin 2).castSucc • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) :=
    funext fun y ↦ (hasFDerivAt_simplexLogPartition y).fderiv
  have hd := ((hasFDerivAt_simplexProb_coord θ 0).smul_const
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))).fun_add
    ((hasFDerivAt_simplexProb_coord θ 1).smul_const
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)))
  rw [hf, hd.fderiv]
  simp only [add_apply, ContinuousLinearMap.smulRight_apply, sub_apply, smul_apply,
    EuclideanSpace.coe_proj, smul_eq_mul, Fin.castSucc_zero, Fin.castSucc_one]; ring

private theorem hessian_simplexLogPartition_pos (θ v : EuclideanSpace ℝ (Fin 2)) (hv : v ≠ 0) :
    0 < fderiv ℝ (fderiv ℝ simplexLogPartition) θ v v := by
  rw [hessian_simplexLogPartition]
  set p0 := simplexProb θ 0; set p1 := simplexProb θ 1
  set p2 := simplexProb θ 2; set μ := p0 * v 0 + p1 * v 1
  have hp0 := simplexProb_pos θ 0; have hp1 := simplexProb_pos θ 1
  have hp2 := simplexProb_pos θ 2
  have hsum : p0 + p1 + p2 = 1 := by
    have h := simplexProb_sum_eq_one θ; rwa [Fin.sum_univ_three] at h
  have hvar : p0 * v 0 * v 0 + p1 * v 1 * v 1 - μ * μ =
      p0 * (v 0 - μ) ^ 2 + p1 * (v 1 - μ) ^ 2 + p2 * (0 - μ) ^ 2 := by
    rw [show p2 = 1 - p0 - p1 by linarith]; ring
  rw [hvar]
  have hne : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
    by_contra! hall; apply hv; ext i; fin_cases i <;> [exact hall.1; exact hall.2]
  by_cases hμ : μ = 0
  · rcases hne with h0 | h1
    · linarith [mul_pos hp0 (sq_pos_of_ne_zero (by rwa [hμ, sub_zero] : v 0 - μ ≠ 0)),
        mul_nonneg hp1.le (sq_nonneg (v 1 - μ)), mul_nonneg hp2.le (sq_nonneg (0 - μ))]
    · linarith [mul_pos hp1 (sq_pos_of_ne_zero (by rwa [hμ, sub_zero] : v 1 - μ ≠ 0)),
        mul_nonneg hp0.le (sq_nonneg (v 0 - μ)), mul_nonneg hp2.le (sq_nonneg (0 - μ))]
  · linarith [mul_pos hp2 (sq_pos_of_ne_zero (by simp [hμ] : 0 - μ ≠ 0)),
      mul_nonneg hp0.le (sq_nonneg (v 0 - μ)), mul_nonneg hp1.le (sq_nonneg (v 1 - μ))]

/-- Strict convexity of `simplexLogPartition` on `ℝ²`. -/
theorem strictConvexOn_simplexLogPartition : StrictConvexOn ℝ Set.univ simplexLogPartition :=
  strictConvexOn_univ_of_hessianPos contDiff_simplexLogPartition hessian_simplexLogPartition_pos

/-- Canonical dually flat Hessian structure of the open `2`-simplex in natural (`e`-)
coordinates. -/
def simplexDuallyFlat : DuallyFlatHessianStructure (EuclideanSpace ℝ (Fin 2)) where
  domain := Set.univ
  potential := simplexLogPartition
  isOpen_domain := isOpen_univ
  contDiffOn_potential := (contDiff_simplexLogPartition.of_le (by simp)).contDiffOn
  strictConvexOn_potential := strictConvexOn_simplexLogPartition
  hessian_pos θ _ v hv := hessian_simplexLogPartition_pos θ v hv

/-- The parameter domain of `simplexDuallyFlat` is all of `ℝ²`. -/
@[simp, grind =]
theorem simplexDuallyFlat_domain : simplexDuallyFlat.domain = Set.univ := by
  rw [simplexDuallyFlat]

/-- Pointwise evaluation of the potential of `simplexDuallyFlat`. -/
@[simp, grind =]
theorem simplexDuallyFlat_potential (θ : EuclideanSpace ℝ (Fin 2)) :
    simplexDuallyFlat.potential θ = simplexLogPartition θ := by
  rw [simplexDuallyFlat]

/-- Coordinate evaluation of the dual (expectation) coordinates of `simplexDuallyFlat`. -/
@[simp, grind =]
theorem simplexDuallyFlat_dualCoord_apply (θ : EuclideanSpace ℝ (Fin 2))
    (i : Fin 2) : simplexDuallyFlat.dualCoord θ i = simplexProb θ i.castSucc := by
  have h := simplexDuallyFlat.inner_dualCoord_left θ (EuclideanSpace.single i 1)
  rw [show simplexDuallyFlat.potential = simplexLogPartition from
    funext simplexDuallyFlat_potential, (hasFDerivAt_simplexLogPartition θ).fderiv,
    EuclideanSpace.inner_single_right] at h
  simp only [one_mul, add_apply, smul_apply, EuclideanSpace.coe_proj, smul_eq_mul,
    EuclideanSpace.single, PiLp.single_apply] at h
  fin_cases i <;> simpa using h

/-- Explicit covariance formula for the Hessian metric of `simplexDuallyFlat`. -/
@[simp, grind =]
theorem simplexDuallyFlat_metric (θ u v : EuclideanSpace ℝ (Fin 2)) :
    simplexDuallyFlat.metric θ u v =
      simplexProb θ 0 * u 0 * v 0 + simplexProb θ 1 * u 1 * v 1 -
        (simplexProb θ 0 * u 0 + simplexProb θ 1 * u 1) *
          (simplexProb θ 0 * v 0 + simplexProb θ 1 * v 1) := by
  rw [DuallyFlatHessianStructure.metric_apply, simplexDuallyFlat]
  exact hessian_simplexLogPartition θ u v

/-- **Open probability simplex Bregman divergence equals KL divergence**. -/
theorem ofReal_simplexDuallyFlat_bregman_eq_klDiv (θ₁ θ₂ : EuclideanSpace ℝ (Fin 2)) :
    ENNReal.ofReal (simplexDuallyFlat.bregman θ₂ θ₁) =
      InformationTheory.klDiv (simplexPMF θ₁).toMeasure (simplexPMF θ₂).toMeasure := by
  have hν : ∀ j : Fin 3, (simplexPMF θ₂).toMeasure {j} ≠ 0 := fun j ↦ by
    rw [PMF.toMeasure_apply_singleton (simplexPMF θ₂) j (MeasurableSet.singleton j),
      simplexPMF_apply]
    exact (ENNReal.ofReal_pos.mpr (simplexProb_pos θ₂ j)).ne'
  rw [TauCeti.klDiv_eq_ofReal_sum_log_singleton hν]
  have hreal (θ : EuclideanSpace ℝ (Fin 2)) (j : Fin 3) :
      (simplexPMF θ).toMeasure.real {j} = simplexProb θ j := by
    rw [Measure.real_def,
      PMF.toMeasure_apply_singleton (simplexPMF θ) j (MeasurableSet.singleton j),
      simplexPMF_apply, ENNReal.toReal_ofReal (simplexProb_pos θ j).le]
  have huniv (θ : EuclideanSpace ℝ (Fin 2)) : (simplexPMF θ).toMeasure.real Set.univ = 1 := by
    simp [Measure.real_def]
  simp only [hreal, huniv, add_sub_cancel_right]
  congr 1
  rw [simplexDuallyFlat.bregman_eq_sub,
    show simplexDuallyFlat.potential = simplexLogPartition from
      funext simplexDuallyFlat_potential,
    (hasFDerivAt_simplexLogPartition θ₁).fderiv]
  simp only [simplexLogPartition_def, Fin.sum_univ_three, add_apply, smul_apply,
    EuclideanSpace.coe_proj, smul_eq_mul, PiLp.sub_apply]
  set Z₁ := 1 + Real.exp (θ₁ 0) + Real.exp (θ₁ 1); set Z₂ := 1 + Real.exp (θ₂ 0) + Real.exp (θ₂ 1)
  have hZ₁ := simplexPartition_pos θ₁; have hZ₂ := simplexPartition_pos θ₂
  have hlog_ratio (a b : ℝ) :
      Real.log ((Real.exp a / Z₁) / (Real.exp b / Z₂)) = (a - b) + (Real.log Z₂ - Real.log Z₁) := by
    rw [div_div_div_eq,
      Real.log_div (mul_pos (Real.exp_pos _) hZ₂).ne' (mul_pos hZ₁ (Real.exp_pos _)).ne',
      Real.log_mul (Real.exp_pos _).ne' hZ₂.ne', Real.log_mul hZ₁.ne' (Real.exp_pos _).ne',
      Real.log_exp, Real.log_exp]; ring
  set p0 := simplexProb θ₁ 0; set p1 := simplexProb θ₁ 1; set p2 := simplexProb θ₁ 2
  have hsum : p0 + p1 + p2 = 1 := by
    have h := simplexProb_sum_eq_one θ₁; rwa [Fin.sum_univ_three] at h
  have h0_eq : Real.log (p0 / simplexProb θ₂ 0) =
      (θ₁ 0 - θ₂ 0) + (Real.log Z₂ - Real.log Z₁) := by
    simpa [p0, simplexProb_zero] using hlog_ratio (θ₁ 0) (θ₂ 0)
  have h1_eq : Real.log (p1 / simplexProb θ₂ 1) =
      (θ₁ 1 - θ₂ 1) + (Real.log Z₂ - Real.log Z₁) := by
    simpa [p1, simplexProb_one] using hlog_ratio (θ₁ 1) (θ₂ 1)
  have h2_eq : Real.log (p2 / simplexProb θ₂ 2) = Real.log Z₂ - Real.log Z₁ := by
    rw [show p2 = 1 / Z₁ from simplexProb_two θ₁, simplexProb_two,
      div_div_div_eq, one_mul, mul_one, Real.log_div hZ₂.ne' hZ₁.ne']
  rw [h0_eq, h1_eq, h2_eq]
  have hmul : (p0 + p1 + p2) * (Real.log Z₂ - Real.log Z₁) = Real.log Z₂ - Real.log Z₁ := by
    rw [hsum, one_mul]
  linarith

/-- Natural-coordinate directional derivative `D_u p(θ)` of `θ ↦ simplexProb θ`. -/
def simplexTangentDeriv (θ u : EuclideanSpace ℝ (Fin 2)) (j : Fin 3) : ℝ :=
  let p := simplexProb θ
  let μ := p 0 * u 0 + p 1 * u 1
  if j = 0 then p 0 * (u 0 - μ)
  else if j = 1 then p 1 * (u 1 - μ)
  else p 2 * (-μ)

/-- Evaluation of `simplexTangentDeriv` at state `0`. -/
@[simp, grind =]
theorem simplexTangentDeriv_zero (θ u : EuclideanSpace ℝ (Fin 2)) :
    simplexTangentDeriv θ u 0 =
      simplexProb θ 0 * (u 0 - (simplexProb θ 0 * u 0 + simplexProb θ 1 * u 1)) := by
  rw [simplexTangentDeriv]; simp

/-- Evaluation of `simplexTangentDeriv` at state `1`. -/
@[simp, grind =]
theorem simplexTangentDeriv_one (θ u : EuclideanSpace ℝ (Fin 2)) :
    simplexTangentDeriv θ u 1 =
      simplexProb θ 1 * (u 1 - (simplexProb θ 0 * u 0 + simplexProb θ 1 * u 1)) := by
  rw [simplexTangentDeriv]; simp

/-- Evaluation of `simplexTangentDeriv` at state `2`. -/
@[simp, grind =]
theorem simplexTangentDeriv_two (θ u : EuclideanSpace ℝ (Fin 2)) :
    simplexTangentDeriv θ u 2 =
      simplexProb θ 2 * (-(simplexProb θ 0 * u 0 + simplexProb θ 1 * u 1)) := by
  rw [simplexTangentDeriv]; simp

/-- The entries of `simplexTangentDeriv θ u` sum to zero. -/
theorem simplexTangentDeriv_sum_eq_zero (θ u : EuclideanSpace ℝ (Fin 2)) :
    ∑ j : Fin 3, simplexTangentDeriv θ u j = 0 := by
  rw [Fin.sum_univ_three, simplexTangentDeriv_zero, simplexTangentDeriv_one,
    simplexTangentDeriv_two]
  have hp2 : simplexProb θ 2 = 1 - simplexProb θ 0 - simplexProb θ 1 := by
    have h := simplexProb_sum_eq_one θ; rw [Fin.sum_univ_three] at h; linarith
  rw [hp2]; ring

/-- Canonical `PaperLib.InformationGeometry.TangentSimplex 3` tangent vector pushed forward from
`u`. -/
def simplexTangentVec (θ u : EuclideanSpace ℝ (Fin 2)) :
    PaperLib.InformationGeometry.TangentSimplex 3 :=
  ⟨WithLp.toLp 2 (simplexTangentDeriv θ u),
    PaperLib.InformationGeometry.mem_tangentSimplex_iff.mpr (simplexTangentDeriv_sum_eq_zero θ u)⟩

/-- Coordinate evaluation of `simplexTangentVec`. -/
@[simp, grind =]
theorem simplexTangentVec_apply (θ u : EuclideanSpace ℝ (Fin 2)) (j : Fin 3) :
    (simplexTangentVec θ u).1 j = simplexTangentDeriv θ u j := by
  rw [simplexTangentVec]

/-- Canonical `InformationTheory.simplexTangent (Fin 3)` tangent vector pushed forward from `u`. -/
def simplexProbTangent (θ u : EuclideanSpace ℝ (Fin 2)) :
    InformationTheory.simplexTangent (Fin 3) :=
  ⟨simplexTangentDeriv θ u,
    InformationTheory.mem_simplexTangent_sum_iff.mpr (simplexTangentDeriv_sum_eq_zero θ u)⟩

/-- Coordinate evaluation of `simplexProbTangent`. -/
@[simp, grind =]
theorem simplexProbTangent_apply (θ u : EuclideanSpace ℝ (Fin 2)) (j : Fin 3) :
    (simplexProbTangent θ u).1 j = simplexTangentDeriv θ u j := by
  rw [simplexProbTangent]

/-- Exact derivative of `t ↦ simplexProb (θ + t • u) j` at `t = 0`. -/
theorem hasDerivAt_simplexProb (θ u : EuclideanSpace ℝ (Fin 2)) (j : Fin 3) :
    HasDerivAt (fun t : ℝ ↦ simplexProb (θ + t • u) j) (simplexTangentDeriv θ u j) 0 := by
  have hline : HasDerivAt (fun t : ℝ ↦ θ + t • u) u (0 : ℝ) := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add θ
  have hd0 : HasDerivAt (fun t : ℝ ↦ simplexProb (θ + t • u) 0) (simplexTangentDeriv θ u 0) 0 := by
    have hf : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ simplexProb y ((0 : Fin 2).castSucc))
        (simplexProb θ (0 : Fin 2).castSucc •
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) -
            (simplexProb θ 0 • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
              simplexProb θ 1 • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))))
        (θ + (0 : ℝ) • u) := by
      rw [zero_smul, add_zero]; exact hasFDerivAt_simplexProb_coord θ 0
    have h := hf.comp_hasDerivAt (0 : ℝ) hline
    convert h using 1
    · rfl
    · rw [simplexTangentDeriv_zero]
      simp only [sub_apply, add_apply, smul_apply, EuclideanSpace.coe_proj, smul_eq_mul,
        Fin.castSucc_zero]
  have hd1 : HasDerivAt (fun t : ℝ ↦ simplexProb (θ + t • u) 1) (simplexTangentDeriv θ u 1) 0 := by
    have hf : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ simplexProb y ((1 : Fin 2).castSucc))
        (simplexProb θ (1 : Fin 2).castSucc •
          (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) -
            (simplexProb θ 0 • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
              simplexProb θ 1 • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))))
        (θ + (0 : ℝ) • u) := by
      rw [zero_smul, add_zero]; exact hasFDerivAt_simplexProb_coord θ 1
    have h := hf.comp_hasDerivAt (0 : ℝ) hline
    convert h using 1
    · rfl
    · rw [simplexTangentDeriv_one]
      simp only [sub_apply, add_apply, smul_apply, EuclideanSpace.coe_proj, smul_eq_mul,
        Fin.castSucc_one]
  fin_cases j
  · exact hd0
  · exact hd1
  · change HasDerivAt (fun t : ℝ ↦ simplexProb (θ + t • u) 2) (simplexTangentDeriv θ u 2) 0
    have hsum : (fun t : ℝ ↦ simplexProb (θ + t • u) 2) =
        fun t ↦ 1 - simplexProb (θ + t • u) 0 - simplexProb (θ + t • u) 1 := funext fun t ↦ by
      have h := simplexProb_sum_eq_one (θ + t • u); rw [Fin.sum_univ_three] at h; linarith
    rw [hsum]
    have hd2 := ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub hd0).sub hd1
    convert hd2 using 1
    have hp2 : simplexProb θ 2 = 1 - simplexProb θ 0 - simplexProb θ 1 := by
      have h := simplexProb_sum_eq_one θ; rw [Fin.sum_univ_three] at h; linarith
    rw [simplexTangentDeriv_two, simplexTangentDeriv_zero, simplexTangentDeriv_one, hp2]; ring

/-- Coordinate sum formula identifying `simplexDuallyFlat.metric` with the Fisher–Rao sum on
`Fin 3`. -/
theorem simplexDuallyFlat_metric_eq_fisherRaoSum (θ u v : EuclideanSpace ℝ (Fin 2)) :
    simplexDuallyFlat.metric θ u v =
      ∑ j : Fin 3, simplexTangentDeriv θ u j * simplexTangentDeriv θ v j / simplexProb θ j := by
  rw [Fin.sum_univ_three, simplexDuallyFlat_metric, simplexTangentDeriv_zero,
    simplexTangentDeriv_one, simplexTangentDeriv_two, simplexTangentDeriv_zero,
    simplexTangentDeriv_one, simplexTangentDeriv_two]
  have hp0 := (simplexProb_pos θ 0).ne'; have hp1 := (simplexProb_pos θ 1).ne'
  have hp2 := (simplexProb_pos θ 2).ne'
  have hp2_eq : simplexProb θ 2 = 1 - simplexProb θ 0 - simplexProb θ 1 := by
    have h := simplexProb_sum_eq_one θ; rw [Fin.sum_univ_three] at h; linarith
  field_simp [hp0, hp1, hp2]; rw [hp2_eq]; ring

/-- Identification of `simplexDuallyFlat.metric` with `InformationTheory.fisherRaoInner`. -/
theorem simplexDuallyFlat_metric_eq_fisherRaoInner (θ u v : EuclideanSpace ℝ (Fin 2)) :
    simplexDuallyFlat.metric θ u v =
      InformationTheory.fisherRaoInner (simplexOpenProbSimplex θ)
        (simplexProbTangent θ u) (simplexProbTangent θ v) := by
  rw [simplexDuallyFlat_metric_eq_fisherRaoSum, InformationTheory.fisherRaoInner_def]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [simplexProbTangent_apply, simplexProbTangent_apply, simplexOpenProbSimplex_weights]

/-- **Isometry between `simplexDuallyFlat.metric` and the canonical Fisher–Rao metrics on the
open `2`-simplex**: agrees simultaneously with the Riemannian inner product on
`PaperLib.InformationGeometry.OpenSimplex 3` (`PaperLib.InformationGeometry.fisherRaoMetric`),
`InformationTheory.fisherRaoInner` on `InformationTheory.OpenProbSimplex (Fin 3)`, and the
explicit `Fin 3` Fisher–Rao coordinate sum. -/
theorem simplexDuallyFlat_metric_eq_fisherRaoMetric (θ u v : EuclideanSpace ℝ (Fin 2)) :
    simplexDuallyFlat.metric θ u v =
        (PaperLib.InformationGeometry.fisherRaoMetric 3).inner (simplexOpenSimplex θ)
          (simplexTangentVec θ u) (simplexTangentVec θ v) ∧
      simplexDuallyFlat.metric θ u v =
        InformationTheory.fisherRaoInner (simplexOpenProbSimplex θ)
          (simplexProbTangent θ u) (simplexProbTangent θ v) ∧
      simplexDuallyFlat.metric θ u v =
        ∑ j : Fin 3, simplexTangentDeriv θ u j * simplexTangentDeriv θ v j / simplexProb θ j := by
  refine ⟨?_, simplexDuallyFlat_metric_eq_fisherRaoInner θ u v,
    simplexDuallyFlat_metric_eq_fisherRaoSum θ u v⟩
  have hfr : (PaperLib.InformationGeometry.fisherRaoMetric 3).inner (simplexOpenSimplex θ)
      (simplexTangentVec θ u) (simplexTangentVec θ v) =
      ∑ j : Fin 3, (simplexTangentVec θ u).1 j * (simplexTangentVec θ v).1 j /
        simplexOpenSimplex θ j :=
    PaperLib.InformationGeometry.fisherRaoMetric_inner 3 (simplexOpenSimplex θ)
      (simplexTangentVec θ u) (simplexTangentVec θ v)
  rw [hfr, simplexDuallyFlat_metric_eq_fisherRaoSum]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [simplexTangentVec_apply, simplexTangentVec_apply, simplexOpenSimplex_apply]

/-- **Bartlett score second-moment identity on the open `2`-simplex**: `simplexDuallyFlat.metric`
equals the expected product of log-likelihood score functions. -/
theorem simplexDuallyFlat_metric_eq_expected_score_prod (θ u v : EuclideanSpace ℝ (Fin 2)) :
    simplexDuallyFlat.metric θ u v = ∑ j : Fin 3, simplexProb θ j *
      (fderiv ℝ (fun η ↦ Real.log (simplexProb η j)) θ u *
        fderiv ℝ (fun η ↦ Real.log (simplexProb η j)) θ v) := by
  have hc2 (j : Fin 3) : ContDiffAt ℝ 2 (fun η ↦ simplexProb η j) θ := by
    have hZ : ContDiff ℝ ∞ (fun η : EuclideanSpace ℝ (Fin 2) ↦
        1 + Real.exp (η 0) + Real.exp (η 1)) :=
      (contDiff_const.add
        (Real.contDiff_exp.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff)).add
        (Real.contDiff_exp.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff)
    have hZne (η : EuclideanSpace ℝ (Fin 2)) : 1 + Real.exp (η 0) + Real.exp (η 1) ≠ 0 :=
      (simplexPartition_pos η).ne'
    fin_cases j
    · have h0 : (fun η ↦ simplexProb η 0) =
          fun η ↦ Real.exp (η 0) / (1 + Real.exp (η 0) + Real.exp (η 1)) :=
        funext simplexProb_zero
      change ContDiffAt ℝ 2 (fun η ↦ simplexProb η 0) θ
      rw [h0]
      exact (((Real.contDiff_exp.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff).div hZ
        hZne).of_le (by simp)).contDiffAt
    · have h1 : (fun η ↦ simplexProb η 1) =
          fun η ↦ Real.exp (η 1) / (1 + Real.exp (η 0) + Real.exp (η 1)) :=
        funext simplexProb_one
      change ContDiffAt ℝ 2 (fun η ↦ simplexProb η 1) θ
      rw [h1]
      exact (((Real.contDiff_exp.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff).div hZ
        hZne).of_le (by simp)).contDiffAt
    · have h2 : (fun η ↦ simplexProb η 2) =
          fun η ↦ 1 / (1 + Real.exp (η 0) + Real.exp (η 1)) :=
        funext simplexProb_two
      change ContDiffAt ℝ 2 (fun η ↦ simplexProb η 2) θ
      rw [h2]
      exact (((contDiff_const (c := (1 : ℝ))).div hZ hZne).of_le (by simp)).contDiffAt
  rw [bartlett_second_deriv_identity_finite
    (Filter.Eventually.of_forall fun η j ↦ simplexProb_pos η j)
    (Filter.Eventually.of_forall simplexProb_sum_eq_one) hc2 u v]
  have hlog (j : Fin 3) :
      fderiv ℝ (fun η ↦ fderiv ℝ (fun ξ ↦ Real.log (simplexProb ξ j)) η v) θ u =
        -simplexDuallyFlat.metric θ u v := by
    have hZ (η : EuclideanSpace ℝ (Fin 2)) := simplexPartition_pos η
    let c : ℝ := match j with | ⟨0, _⟩ => v 0 | ⟨1, _⟩ => v 1 | ⟨2, _⟩ => 0
    have hder_eq (η : EuclideanSpace ℝ (Fin 2)) :
        fderiv ℝ (fun ξ ↦ Real.log (simplexProb ξ j)) η v =
          c - fderiv ℝ simplexLogPartition η v := by
      have hfd : HasFDerivAt simplexLogPartition (fderiv ℝ simplexLogPartition η) η :=
        ((contDiff_simplexLogPartition.contDiffAt (x := η)).differentiableAt
          (by simp)).hasFDerivAt
      fin_cases j
      · have hlog0 : (fun ξ ↦ Real.log (simplexProb ξ 0)) =
            ⇑(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) - simplexLogPartition := by
          funext ξ; simp [simplexProb_zero, simplexLogPartition_def,
            Real.log_div (Real.exp_pos _).ne' (hZ ξ).ne']
        change fderiv ℝ (fun ξ ↦ Real.log (simplexProb ξ 0)) η v = _
        rw [hlog0, ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.sub hfd).fderiv]
        simp [c]
      · have hlog1 : (fun ξ ↦ Real.log (simplexProb ξ 1)) =
            ⇑(EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) - simplexLogPartition := by
          funext ξ; simp [simplexProb_one, simplexLogPartition_def,
            Real.log_div (Real.exp_pos _).ne' (hZ ξ).ne']
        change fderiv ℝ (fun ξ ↦ Real.log (simplexProb ξ 1)) η v = _
        rw [hlog1, ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.sub hfd).fderiv]
        simp [c]
      · have hlog2 : (fun ξ ↦ Real.log (simplexProb ξ 2)) = -simplexLogPartition := by
          funext ξ; simp [simplexProb_two, simplexLogPartition_def]
        change fderiv ℝ (fun ξ ↦ Real.log (simplexProb ξ 2)) η v = _
        rw [hlog2, hfd.neg.fderiv]; simp [c]
    have hconst_sub : HasFDerivAt (fun η ↦ c - fderiv ℝ simplexLogPartition η v)
        (-((ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ simplexLogPartition) θ)))
        θ :=
      ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp θ
        (((contDiff_simplexLogPartition.contDiffAt (x := θ)).fderiv_right (m := 1)
          (by simp)).differentiableAt one_ne_zero).hasFDerivAt).const_sub c
    rw [funext hder_eq, hconst_sub.fderiv, neg_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.apply_apply, DuallyFlatHessianStructure.metric_apply,
      show simplexDuallyFlat.potential = simplexLogPartition from
        funext simplexDuallyFlat_potential]
  have hsum_eq : ∑ j : Fin 3, simplexProb θ j *
      fderiv ℝ (fun η ↦ fderiv ℝ (fun ξ ↦ Real.log (simplexProb ξ j)) η v) θ u =
      ∑ j : Fin 3, simplexProb θ j * (-simplexDuallyFlat.metric θ u v) :=
    Finset.sum_congr rfl fun j _ ↦ by rw [hlog j]
  rw [hsum_eq]
  simp only [mul_neg, Finset.sum_neg_distrib, neg_neg, ← Finset.sum_mul,
    simplexProb_sum_eq_one, one_mul]

end Witnesses

end Geometry.StatisticalManifold
