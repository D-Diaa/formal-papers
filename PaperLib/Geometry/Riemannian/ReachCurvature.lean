module

public import PaperLib.Geometry.Euclidean.FedererReach
public import PaperLib.Geometry.Riemannian.GaussEquation

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import TauCeti.Analysis.Calculus.ContDiff.Differentiable
import TauCeti.Analysis.Calculus.DerivativeTest
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Inner
import TauCeti.Geometry.Manifold.Morse.Hessian
import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Federer Reach, Normal Displacement, and Second Fundamental Form Bounds

Under standard Lean axioms, this module connects Federer's reach of an embedded submanifold in a
finite-dimensional real inner product space to its extrinsic tangent and normal spaces, quadratic
normal-displacement bounds, and sharp operator-norm bounds on the second fundamental form.

For a $C^1$ smooth embedding $f \colon M \to F$ of a boundaryless manifold into a
finite-dimensional real inner product space, we identify the contingent tangent cone of $f(M)$ at
$f(x)$ with the embedded tangent subspace $\mathrm{range}(df_x)$ (establishing bilateral tangency)
and identify Federer's normal cone $N(f(M), f(x))$ with $\mathrm{range}(df_x)^\perp$. Whenever
$\mathrm{reach}_{\mathrm{e}}(f(M)) \ge \tau > 0$, orthogonal normal displacement satisfies
$\|P_x^\perp(f(y) - f(x))\| \le \|f(y) - f(x)\|^2 / (2\tau)$. When $M$ is Riemannian and $f$ is a
$C^2$ isometric embedding, necessary second-order optimality of the normal-cone quadratic form and
symmetric bilinear polarization yield the sharp extrinsic curvature bounds
$\|\mathrm{II}_x(u, u)\| \le \tau^{-1} \|u\|^2$ and
$\|\mathrm{II}_x(u, v)\| \le \tau^{-1} \|u\| \|v\|$, whose constant $\tau^{-1}$ is attained on the
unit sphere $S^2 \subseteq \mathbb{R}^3$.

## References

- H. Federer, *Curvature measures*, Trans. Amer. Math. Soc. 93 (1959), 418–491 (Theorem 4.18).
- P. Niyogi, S. Smale, and S. Weinberger, *Finding the homology of submanifolds with high
  confidence from random samples*, Discrete Comput. Geom. 39 (2008), 419–441 (Proposition 6.1).
- E. Aamari and C. Levrard, *Nonasymptotic rates for manifold, tangent space and curvature
  estimation*, Ann. Statist. 47(1) (2019), 177–204.

## Main declarations

- `Manifold.embeddedTangentSubspace`, `Manifold.embeddedTangentSubspace_def`,
  `Manifold.mem_embeddedTangentSubspace_iff`, `Manifold.finrank_embeddedTangentSubspace`,
  `Manifold.finrank_embeddedTangentSubspace_of_isImmersion`,
  `Manifold.finrank_embeddedTangentSubspace_of_isIsometricImmersion`.
- `Manifold.isBilateralTangentSubspace_range_of_isSmoothEmbedding`,
  `Manifold.federerNormalCone_range_of_isSmoothEmbedding`,
  `Manifold.isBilateralTangentSubspace_range_of_isIsometricEmbedding`,
  `Manifold.federerNormalCone_range_of_isIsometricEmbedding`.
- `Manifold.norm_orthogonalProjection_sub_le_of_reach`,
  `Manifold.norm_orthogonalProjection_sub_le_of_reach_of_isIsometricEmbedding`,
  `Manifold.norm_orthogonalProjection_sub_le_of_federerReach_pos`.
- `Manifold.norm_secondFundamentalForm_self_le_of_reach`,
  `Manifold.norm_secondFundamentalForm_le_of_reach`,
  `Manifold.norm_secondFundamentalForm_self_le_inv_federerReach`,
  `Manifold.norm_secondFundamentalForm_le_inv_federerReach`,
  `Manifold.secondFundamentalForm_eq_zero_of_federerReachEdist_eq_top`.
- `Manifold.secondFundamentalForm_coe_sphere`,
  `Manifold.norm_secondFundamentalForm_coe_sphere_self`,
  `Manifold.federerReachEdist_range_coe_sphere_three`,
  `Manifold.federerReach_range_coe_sphere_three`,
  `Manifold.exists_unit_norm_secondFundamentalForm_coe_sphere_three_eq_one`.
-/

public section

open Bundle Filter Function Metric Set Topology
open PaperLib.Geometry.Riemannian
open scoped Bundle ContDiff ENNReal InnerProductSpace Manifold NNReal
open scoped RealInnerProductSpace Topology
noncomputable section

namespace Manifold

/-! ### 1. Embedded tangent subspace and dimension -/

section EmbeddedTangentSubspace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The embedded tangent subspace $\mathrm{range}(df_x) \subseteq F$ of $f \colon M \to F$ at
$x \in M$. -/
def embeddedTangentSubspace (I : ModelWithCorners ℝ E H) (f : M → F) (x : M) : Submodule ℝ F :=
  LinearMap.range (mvfderiv I f x).toLinearMap

/-- Definitional unfolding of `Manifold.embeddedTangentSubspace`. -/
theorem embeddedTangentSubspace_def (I : ModelWithCorners ℝ E H) (f : M → F) (x : M) :
    embeddedTangentSubspace I f x = LinearMap.range (mvfderiv I f x).toLinearMap := by rfl

/-- Membership characterization for `Manifold.embeddedTangentSubspace`. -/
@[simp, grind =]
theorem mem_embeddedTangentSubspace_iff {I : ModelWithCorners ℝ E H} {f : M → F} {x : M} {w : F} :
    w ∈ embeddedTangentSubspace I f x ↔ ∃ u : TangentSpace I x, mvfderiv I f x u = w :=
  LinearMap.mem_range

/-- Every directional derivative `mvfderiv I f x u` lies in `embeddedTangentSubspace I f x`. -/
theorem mvfderiv_mem_embeddedTangentSubspace (I : ModelWithCorners ℝ E H) (f : M → F) (x : M)
    (u : TangentSpace I x) : mvfderiv I f x u ∈ embeddedTangentSubspace I f x :=
  mem_embeddedTangentSubspace_iff.mpr ⟨u, rfl⟩

/-- When `mvfderiv I f x` is injective, `embeddedTangentSubspace I f x` has dimension
`Module.finrank ℝ E`. -/
theorem finrank_embeddedTangentSubspace {I : ModelWithCorners ℝ E H} {f : M → F} {x : M}
    (hinj : Injective (mvfderiv I f x)) :
    Module.finrank ℝ (embeddedTangentSubspace I f x) = Module.finrank ℝ E :=
  LinearMap.finrank_range_of_inj hinj

private lemma mvfderiv_injective_of_mfderiv_injective {I : ModelWithCorners ℝ E H} {f : M → F}
    {x : M} (hinj : Injective (mfderiv I 𝓘(ℝ, F) f x)) : Injective (mvfderiv I f x) := by
  intro _ _ h; rw [mvfderiv_apply_eq_mfderiv_apply, mvfderiv_apply_eq_mfderiv_apply] at h
  exact hinj h

/-- For any $C^r$ ($r \ne 0$) immersion $f \colon M \to F$, `embeddedTangentSubspace I f x` has
dimension `Module.finrank ℝ E`. -/
theorem finrank_embeddedTangentSubspace_of_isImmersion {I : ModelWithCorners ℝ E H} {r : ℕ∞ω}
    {f : M → F} (hf : IsImmersion I 𝓘(ℝ, F) r f) (hr : r ≠ 0) (x : M) :
    Module.finrank ℝ (embeddedTangentSubspace I f x) = Module.finrank ℝ E :=
  finrank_embeddedTangentSubspace
    (mvfderiv_injective_of_mfderiv_injective (hf.mfderiv_injective hr x))

end EmbeddedTangentSubspace

/-- For any $C^r$ isometric immersion $f \colon M \to F$ into a real inner product space,
`embeddedTangentSubspace I f x` has dimension `Module.finrank ℝ E`. -/
theorem finrank_embeddedTangentSubspace_of_isIsometricImmersion
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {r : ℕ∞ω} {f : M → F}
    (hf : PaperLib.Geometry.Riemannian.IsIsometricImmersion I 𝓘(ℝ, F) r f) (x : M) :
    Module.finrank ℝ (embeddedTangentSubspace I f x) = Module.finrank ℝ E :=
  finrank_embeddedTangentSubspace
    (mvfderiv_injective_of_mfderiv_injective (hf.mfderiv_injective x))

/-! ### 2. Bilateral tangency and Federer normal cone for smooth and isometric embeddings -/

section BilateralTangency

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- For a $C^1$ smooth embedding $f \colon M \to F$ of a boundaryless finite-dimensional manifold
into a finite-dimensional real inner product space, $\mathrm{range}(df_x)$ is a bilateral tangent
subspace to $\mathrm{range}(f)$ at $f(x)$. -/
theorem isBilateralTangentSubspace_range_of_isSmoothEmbedding {f : M → F}
    (hf : IsSmoothEmbedding I 𝓘(ℝ, F) 1 f) (x : M) :
    Metric.IsBilateralTangentSubspace (Set.range f) (f x) (embeddedTangentSubspace I f x) := by
  let e := extChartAt I x
  let u₀ : E := e x
  let g : E → F := f ∘ e.symm
  let p : F := f x
  let L : E →L[ℝ] F := mvfderiv I f x
  let K : Submodule ℝ F := embeddedTangentSubspace I f x
  have hp : g u₀ = p := by simp [g, u₀, e, p]
  have hmem : ∀ᶠ u in 𝓝 u₀, g u ∈ Set.range f := Eventually.of_forall fun u ↦ ⟨e.symm u, rfl⟩
  have hg_cd : ContDiffAt ℝ 1 g u₀ := (hf.contMDiff x).contDiffAt_comp_extChartAt_symm
  have hL_eq : fderiv ℝ g u₀ = L :=
    (TauCeti.mvfderiv_eq_fderiv_comp_extChartAt_symm (I := I) (f := f) (x := x)).symm
  have hg_fderiv : HasFDerivAt g L u₀ := by
    rw [← hL_eq]; exact (hg_cd.differentiableAt one_ne_zero).hasFDerivAt
  have hg_strict : HasStrictFDerivAt g L u₀ := hg_cd.hasStrictFDerivAt hg_fderiv one_ne_zero
  have hL_inj : Injective L :=
    mvfderiv_injective_of_mfderiv_injective (hf.isImmersion.mfderiv_injective one_ne_zero x)
  let EL : E ≃L[ℝ] K := (LinearEquiv.ofInjective L.toLinearMap hL_inj).toContinuousLinearEquiv
  let πK : F →L[ℝ] K := K.orthogonalProjectionOnto
  have hπL : πK.comp L = (EL : E →L[ℝ] K) := by
    ext v
    have hv : L v ∈ K := mvfderiv_mem_embeddedTangentSubspace I f x v
    exact congrArg Subtype.val (K.orthogonalProjectionOnto_mem_subspace_eq_self ⟨L v, hv⟩)
  have hπg_strict : HasStrictFDerivAt (πK ∘ g) (EL : E →L[ℝ] K) u₀ :=
    hπL ▸ πK.hasStrictFDerivAt.comp u₀ hg_strict
  let φ : OpenPartialHomeomorph E K := hπg_strict.toOpenPartialHomeomorph (πK ∘ g)
  have hu₀_src : u₀ ∈ φ.source := hπg_strict.mem_toOpenPartialHomeomorph_source
  have hφ_u₀ : φ u₀ = πK p := by change (πK ∘ g) u₀ = πK p; rw [Function.comp_apply, hp]
  have hφ_symm_fderiv : HasFDerivAt φ.symm (EL.symm : K →L[ℝ] E) (πK p) := by
    rw [← hφ_u₀]; exact (hπg_strict.to_localInverse (f := πK ∘ g)).hasFDerivAt
  let ψ : F → E := φ.symm ∘ πK
  have hψ : HasFDerivAt ψ ((EL.symm : K →L[ℝ] E).comp πK) p :=
    hφ_symm_fderiv.comp p πK.hasFDerivAt
  have hψp : ψ p = u₀ := by dsimp [ψ]; rw [← hφ_u₀]; exact φ.left_inv hu₀_src
  have hW : e.source ∩ e ⁻¹' φ.source ∈ 𝓝 x :=
    Filter.inter_mem (extChartAt_source_mem_nhds x)
      ((continuousAt_extChartAt x).preimage_mem_nhds (φ.open_source.mem_nhds hu₀_src))
  obtain ⟨V₀, hV₀, hpre⟩ := Filter.mem_comap.mp (hf.isEmbedding.nhds_eq_comap x ▸ hW)
  change Metric.IsBilateralTangentSubspace (Set.range f) (f x) (LinearMap.range L.toLinearMap)
  refine Metric.isBilateralTangentSubspace_of_hasFDerivAt_retraction
    hg_fderiv hp hmem hψ hψp hV₀ ?_
  rintro _ ⟨⟨z, rfl⟩, hzV₀⟩
  obtain ⟨hz_e, hz_φ⟩ := hpre hzV₀
  have hgz : g (e z) = f z := by dsimp only [g, Function.comp_apply]; rw [e.left_inv hz_e]
  have hψz : ψ (f z) = e z := by dsimp [ψ]; rw [← hgz]; exact φ.left_inv hz_φ
  rw [hψz, hgz]

/-- For a $C^1$ smooth embedding $f \colon M \to F$ of a boundaryless finite-dimensional manifold
into a finite-dimensional real inner product space, Federer's normal cone to $\mathrm{range}(f)$
at $f(x)$ equals $(\mathrm{embeddedTangentSubspace}\; I\; f\; x)^\perp$. -/
theorem federerNormalCone_range_of_isSmoothEmbedding {f : M → F}
    (hf : IsSmoothEmbedding I 𝓘(ℝ, F) 1 f) (x : M) :
    Metric.federerNormalCone (Set.range f) (f x) = ((embeddedTangentSubspace I f x)ᗮ : Set F) :=
  (isBilateralTangentSubspace_range_of_isSmoothEmbedding hf x).federerNormalCone_eq

/-- For a $C^r$ ($1 \le r$) isometric embedding $f \colon M \to F$ of a boundaryless Riemannian
manifold, $\mathrm{range}(df_x)$ is a bilateral tangent subspace to $\mathrm{range}(f)$ at
$f(x)$. -/
theorem isBilateralTangentSubspace_range_of_isIsometricEmbedding {r : ℕ∞ω}
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] (hr : 1 ≤ r) {f : M → F}
    (hf : PaperLib.Geometry.Riemannian.IsIsometricEmbedding I 𝓘(ℝ, F) r f) (x : M) :
    Metric.IsBilateralTangentSubspace (Set.range f) (f x) (embeddedTangentSubspace I f x) :=
  isBilateralTangentSubspace_range_of_isSmoothEmbedding (hf.isSmoothEmbedding.of_le hr) x

/-- For a $C^r$ ($1 \le r$) isometric embedding $f \colon M \to F$ of a boundaryless Riemannian
manifold, Federer's normal cone to $\mathrm{range}(f)$ at $f(x)$ equals
$(\mathrm{embeddedTangentSubspace}\; I\; f\; x)^\perp$. -/
theorem federerNormalCone_range_of_isIsometricEmbedding {r : ℕ∞ω}
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] (hr : 1 ≤ r) {f : M → F}
    (hf : PaperLib.Geometry.Riemannian.IsIsometricEmbedding I 𝓘(ℝ, F) r f) (x : M) :
    Metric.federerNormalCone (Set.range f) (f x) = ((embeddedTangentSubspace I f x)ᗮ : Set F) :=
  (isBilateralTangentSubspace_range_of_isIsometricEmbedding hr hf x).federerNormalCone_eq

end BilateralTangency

/-! ### 3. Quadratic normal-displacement bound from Federer reach -/

section NormalDisplacement

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- **Quadratic normal-displacement bound**: for a $C^1$ smooth embedding $f \colon M \to F$ whose
image satisfies $\mathrm{ENNReal.ofReal}(\tau) \le \mathrm{reach}_{\mathrm{e}}(\mathrm{range}(f))$
($\tau > 0$), orthogonal projection onto the normal space at $f(x)$ satisfies
$\|P_x^\perp(f(y) - f(x))\| \le \|f(y) - f(x)\|^2 / (2\tau)$ for all $x, y \in M$. -/
theorem norm_orthogonalProjection_sub_le_of_reach {f : M → F}
    (hf : IsSmoothEmbedding I 𝓘(ℝ, F) 1 f) {τ : ℝ} (hτ : 0 < τ)
    (hreach : ENNReal.ofReal τ ≤ Metric.federerReachEdist (Set.range f)) (x y : M) :
    ‖(embeddedTangentSubspace I f x)ᗮ.starProjection (f y - f x)‖ ≤
      ‖f y - f x‖ ^ 2 / (2 * τ) := by
  let P := (embeddedTangentSubspace I f x)ᗮ.starProjection
  set v : F := P (f y - f x)
  by_cases hv0 : v = 0
  · rw [hv0, norm_zero]; exact div_nonneg (sq_nonneg _) (by positivity)
  · have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    have hv_cone : v ∈ Metric.federerNormalCone (Set.range f) (f x) := by
      rw [federerNormalCone_range_of_isSmoothEmbedding hf x]
      exact Submodule.starProjection_apply_mem _ _
    have hineq := (Metric.ofReal_le_federerReachEdist_iff_inner_le hτ).mp hreach
      (f x) ⟨x, rfl⟩ (f y) ⟨y, rfl⟩ v hv_cone
    have hinner : ⟪v, f y - f x⟫ = ‖v‖ ^ 2 := by
      have hvv : P v = v := Submodule.starProjection_eq_self_iff.mpr
        (Submodule.starProjection_apply_mem _ _)
      conv_lhs => rw [← hvv]
      rw [Submodule.inner_starProjection_left_eq_right]; exact real_inner_self_eq_norm_sq v
    rw [hinner] at hineq
    rw [le_div_iff₀ (by positivity : 0 < 2 * τ)]
    have hmul := mul_le_mul_of_nonneg_left hineq hτ.le
    have hrhs : τ * (‖v‖ / τ * ‖f y - f x‖ ^ 2) = ‖v‖ * ‖f y - f x‖ ^ 2 := by field_simp [hτ.ne']
    rw [hrhs] at hmul; nlinarith

/-- Quadratic normal-displacement bound for a $C^r$ ($1 \le r$) isometric embedding with extended
Federer reach at least $\tau > 0$. -/
theorem norm_orthogonalProjection_sub_le_of_reach_of_isIsometricEmbedding {r : ℕ∞ω}
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] (hr : 1 ≤ r) {f : M → F}
    (hf : PaperLib.Geometry.Riemannian.IsIsometricEmbedding I 𝓘(ℝ, F) r f) {τ : ℝ} (hτ : 0 < τ)
    (hreach : ENNReal.ofReal τ ≤ Metric.federerReachEdist (Set.range f)) (x y : M) :
    ‖(embeddedTangentSubspace I f x)ᗮ.starProjection (f y - f x)‖ ≤
      ‖f y - f x‖ ^ 2 / (2 * τ) :=
  norm_orthogonalProjection_sub_le_of_reach (hf.isSmoothEmbedding.of_le hr) hτ hreach x y

omit [FiniteDimensional ℝ F] in
private lemma ofReal_federerReach_le_of_pos {S : Set F} (hpos : 0 < Metric.federerReach S) :
    ENNReal.ofReal (Metric.federerReach S) ≤ Metric.federerReachEdist S := by
  have hne_top : Metric.federerReachEdist S ≠ ⊤ := fun htop ↦ by
    rw [Metric.federerReach_def, htop, ENNReal.toReal_top] at hpos; exact lt_irrefl 0 hpos
  exact (Metric.ofReal_federerReach hne_top).le

/-- Quadratic normal-displacement bound in terms of the real Federer reach
$\tau = \mathrm{reach}(\mathrm{range}(f))$ whenever $\mathrm{reach}(\mathrm{range}(f)) > 0$. -/
theorem norm_orthogonalProjection_sub_le_of_federerReach_pos {f : M → F}
    (hf : IsSmoothEmbedding I 𝓘(ℝ, F) 1 f) (hreach : 0 < Metric.federerReach (Set.range f))
    (x y : M) :
    ‖(embeddedTangentSubspace I f x)ᗮ.starProjection (f y - f x)‖ ≤
      ‖f y - f x‖ ^ 2 / (2 * Metric.federerReach (Set.range f)) :=
  norm_orthogonalProjection_sub_le_of_reach hf hreach (ofReal_federerReach_le_of_pos hreach) x y

end NormalDisplacement

/-! ### 4. Second fundamental form norm bounds from Federer reach -/

section SecondFundamentalFormBounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- **Diagonal second fundamental form reach bound**: for any $C^2$ isometric embedding
$f \colon M \to F$ of a boundaryless Riemannian manifold with
$\mathrm{ENNReal.ofReal}(\tau) \le \mathrm{reach}_{\mathrm{e}}(\mathrm{range}(f))$ ($\tau > 0$),
every tangent vector $u \in T_x M$ satisfies $\|\mathrm{II}_x(u, u)\| \le \tau^{-1} \|u\|^2$. -/
theorem norm_secondFundamentalForm_self_le_of_reach {f : M → F}
    (hf : PaperLib.Geometry.Riemannian.IsIsometricEmbedding I 𝓘(ℝ, F) 2 f) {τ : ℝ} (hτ : 0 < τ)
    (hreach : ENNReal.ofReal τ ≤ Metric.federerReachEdist (Set.range f))
    (x : M) (u : TangentSpace I x) :
    ‖TauCeti.Manifold.secondFundamentalForm I f x u u‖ ≤ τ⁻¹ * ‖u‖ ^ 2 := by
  have : IsManifold I (minSmoothness ℝ 2) M := by
    rw [minSmoothness_of_isRCLikeNormedField]; infer_instance
  set w : F := TauCeti.Manifold.secondFundamentalForm I f x u u
  by_cases hw0 : w = 0
  · rw [hw0, norm_zero]; exact mul_nonneg (inv_nonneg.mpr hτ.le) (sq_nonneg _)
  · have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    set ν : F := ‖w‖⁻¹ • w
    have hν_orth : ν ∈ (embeddedTangentSubspace I f x)ᗮ :=
      Submodule.smul_mem _ _
        (TauCeti.Manifold.secondFundamentalForm_mem_orthogonal_range I f x u u)
    have hν_norm : ‖ν‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hwn.le), inv_mul_cancel₀ hwn.ne']
    have hν_cone : ν ∈ Metric.federerNormalCone (Set.range f) (f x) := by
      rw [federerNormalCone_range_of_isIsometricEmbedding one_le_two hf x]; exact hν_orth
    let q : F → ℝ := (fun z ↦ (2 * τ)⁻¹ * ⟪z - f x, z - f x⟫) - fun z ↦ ⟪ν, z - f x⟫
    let ψ : M → ℝ := q ∘ f
    have hψ_min : IsLocalMin ψ x := Eventually.of_forall fun y ↦ by
      have hψx : ψ x = 0 := by simp [ψ, q]
      rw [hψx]; dsimp [ψ, q]; rw [real_inner_self_eq_norm_sq]
      have hineq := (Metric.ofReal_le_federerReachEdist_iff_inner_le hτ).mp hreach
        (f x) ⟨x, rfl⟩ (f y) ⟨y, rfl⟩ ν hν_cone
      rw [hν_norm] at hineq
      have hdiv : (2 * τ)⁻¹ * ‖f y - f x‖ ^ 2 = (1 / τ * ‖f y - f x‖ ^ 2) / 2 := by
        field_simp [hτ.ne']
      linarith
    have hmin_chart : IsLocalMin (ψ ∘ (extChartAt I x).symm) (extChartAt I x x) := by
      have hm : IsLocalMin ψ ((extChartAt I x).symm (extChartAt I x x)) := by simpa using hψ_min
      exact hm.comp_continuous (continuousAt_extChartAt_symm x)
    have hq_cd : ContDiff ℝ 2 q :=
      (contDiff_const.mul ((contDiff_id.sub contDiff_const).inner ℝ
        (contDiff_id.sub contDiff_const))).sub
        (contDiff_const.inner ℝ (contDiff_id.sub contDiff_const))
    have hψ_cmd : ContMDiff I 𝓘(ℝ) 2 ψ := hq_cd.contMDiff.comp hf.contMDiff
    have hhess_nonneg : 0 ≤ TauCeti.criticalHessian I ψ x u u := by
      rw [TauCeti.criticalHessian_def]
      exact TauCeti.fderiv_fderiv_self_nonneg_of_isLocalMin
        ((hψ_cmd x).contDiffAt_comp_extChartAt_symm.eventually_differentiableAt (by norm_num))
        hmin_chart u
    let U : Π y : M, TangentSpace I y := FiberBundle.extend E u
    rw [← TauCeti.mvfderiv_mvfderiv_extend_eq_criticalHessian (hψ_cmd x) u u] at hhess_nonneg
    let α : F → F := fun z ↦ τ⁻¹ • (z - f x) - ν
    have hψ_mvf : ∀ y (v : TangentSpace I y),
        mvfderiv I ψ y v = ⟪α (f y), mvfderiv I f y v⟫ := fun y v ↦ by
      have hsub : HasFDerivAt (fun z : F ↦ z - f x) (ContinuousLinearMap.id ℝ F) (f y) := by
        simpa using (hasFDerivAt_id (f y)).sub_const (f x)
      have hL : (2 * τ)⁻¹ • ((fderivInnerCLM ℝ (f y - f x, f y - f x)).comp
          ((ContinuousLinearMap.id ℝ F).prod (.id ℝ F))) -
          (fderivInnerCLM ℝ (ν, f y - f x)).comp
            ((0 : F →L[ℝ] F).prod (.id ℝ F)) = innerSL ℝ (α (f y)) := by
        ext z
        simp only [α, sub_apply, smul_apply, zero_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.id_apply, fderivInnerCLM_apply, ContinuousLinearMap.prod_apply,
          innerSL_apply_apply, inner_sub_left, real_inner_smul_left,
          real_inner_comm z (f y - f x), inner_zero_left, add_zero, smul_eq_mul]
        field_simp [hτ.ne']; ring
      have hq_fd := hL ▸ (((hsub.inner ℝ hsub).const_mul (2 * τ)⁻¹).sub
        ((hasFDerivAt_const ν (f y)).inner ℝ hsub))
      rw [PaperLib.Geometry.Riemannian.mvfderiv_comp_hasFDerivAt hq_fd
        (hf.isIsometricImmersion.mdifferentiableAt two_ne_zero y) v]; rfl
    rw [show (fun y ↦ mvfderiv I ψ y (U y)) = fun y ↦ ⟪(α ∘ f) y, mvfderiv I f y (U y)⟫ from
      funext fun y ↦ hψ_mvf y (U y)] at hhess_nonneg
    have hα_fd : HasFDerivAt α (τ⁻¹ • ContinuousLinearMap.id ℝ F) (f x) := by
      have hsub : HasFDerivAt (fun z : F ↦ z - f x) (ContinuousLinearMap.id ℝ F) (f x) := by
        simpa using (hasFDerivAt_id (f x)).sub_const (f x)
      simpa [α] using (hsub.const_smul τ⁻¹).sub_const ν
    have hf_md : MDiffAt f x := hf.isIsometricImmersion.mdifferentiableAt two_ne_zero x
    have hαf_md : MDiffAt (α ∘ f) x :=
      ((contDiff_const.smul (contDiff_id.sub contDiff_const)).sub
        contDiff_const).contMDiff.contMDiffAt.mdifferentiableAt one_ne_zero |>.comp x hf_md
    have hdfU_md : MDiffAt (fun y ↦ mvfderiv I f y (U y)) x :=
      TauCeti.mdifferentiableAt_mvfderiv_apply (hf.contMDiff x)
        le_rfl
        (FiberBundle.mdifferentiableAt_extend I E u)
    rw [TauCeti.mvfderiv_inner_apply (𝕜 := ℝ) hαf_md hdfU_md u,
      PaperLib.Geometry.Riemannian.mvfderiv_comp_hasFDerivAt hα_fd hf_md u] at hhess_nonneg
    have hfirst : ⟪(τ⁻¹ • ContinuousLinearMap.id ℝ F) (mvfderiv I f x u),
        mvfderiv I f x (U x)⟫ = τ⁻¹ * ‖u‖ ^ 2 := by
      have hUx : U x = u := FiberBundle.extend_apply_self E u
      rw [hUx, smul_apply, ContinuousLinearMap.id_apply, real_inner_smul_left,
        ← inner_mfderiv_eq_inner_mvfderiv, hf.inner_mfderiv, real_inner_self_eq_norm_sq]
    have hsecond : ⟪(α ∘ f) x, mvfderiv I (fun y ↦ mvfderiv I f y (U y)) x u⟫ = -‖w‖ := by
      have hαx : (α ∘ f) x = -ν := by simp [α]
      have hproj : ⟪ν, mvfderiv I (fun y ↦ mvfderiv I f y (U y)) x u⟫ = ⟪ν, w⟫ := by
        conv_lhs => rw [← Submodule.starProjection_eq_self_iff.mpr hν_orth]
        dsimp only [w, U]
        simp only [embeddedTangentSubspace_def, TauCeti.Manifold.secondFundamentalForm_def]
        exact Submodule.inner_starProjection_left_eq_right _ _ _
      rw [hαx, inner_neg_left, hproj, show ⟪ν, w⟫ = ‖w‖ by
        dsimp [ν]; rw [real_inner_smul_left, real_inner_self_eq_norm_sq]; field_simp [hwn.ne']]
    rw [hfirst, hsecond] at hhess_nonneg; linarith

/-- **Bilinear second fundamental form reach bound**: for any $C^2$ isometric embedding
$f \colon M \to F$ of a boundaryless Riemannian manifold with
$\mathrm{ENNReal.ofReal}(\tau) \le \mathrm{reach}_{\mathrm{e}}(\mathrm{range}(f))$ ($\tau > 0$),
all tangent vectors $u, v \in T_x M$ satisfy the sharp operator-norm bound
$\|\mathrm{II}_x(u, v)\| \le \tau^{-1} \|u\| \|v\|$. -/
theorem norm_secondFundamentalForm_le_of_reach {f : M → F}
    (hf : PaperLib.Geometry.Riemannian.IsIsometricEmbedding I 𝓘(ℝ, F) 2 f) {τ : ℝ} (hτ : 0 < τ)
    (hreach : ENNReal.ofReal τ ≤ Metric.federerReachEdist (Set.range f))
    (x : M) (u v : TangentSpace I x) :
    ‖TauCeti.Manifold.secondFundamentalForm I f x u v‖ ≤ τ⁻¹ * ‖u‖ * ‖v‖ := by
  have hf2x : ContMDiffAt I 𝓘(ℝ, F) 2 f x := hf.contMDiff x
  by_cases hu0 : u = 0
  · subst hu0
    have hz : TauCeti.Manifold.secondFundamentalForm I f x 0 v = 0 := by
      simpa using
        TauCeti.Manifold.secondFundamentalForm_smul_left I f x 0 (0 : TangentSpace I x) v
    rw [hz, norm_zero, norm_zero, mul_zero, zero_mul]
  by_cases hv0 : v = 0
  · subst hv0
    have hz : TauCeti.Manifold.secondFundamentalForm I f x u 0 = 0 := by
      simpa using
        TauCeti.Manifold.secondFundamentalForm_smul_right I hf2x 0 u (0 : TangentSpace I x)
    rw [hz, norm_zero, norm_zero, mul_zero]
  have hun : 0 < ‖u‖ := norm_pos_iff.mpr hu0
  have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  set u₀ : TangentSpace I x := ‖u‖⁻¹ • u
  set v₀ : TangentSpace I x := ‖v‖⁻¹ • v
  have hu₀_norm : ‖u₀‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hun.le), inv_mul_cancel₀ hun.ne']
  have hv₀_norm : ‖v₀‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hvn.le), inv_mul_cancel₀ hvn.ne']
  have hpol : TauCeti.Manifold.secondFundamentalForm I f x (u₀ + v₀) (u₀ + v₀) -
      TauCeti.Manifold.secondFundamentalForm I f x (u₀ - v₀) (u₀ - v₀) =
        (4 : ℝ) • TauCeti.Manifold.secondFundamentalForm I f x u₀ v₀ := by
    rw [sub_eq_add_neg u₀ v₀, ← neg_one_smul ℝ v₀]
    simp only [TauCeti.Manifold.secondFundamentalForm_add_left,
      TauCeti.Manifold.secondFundamentalForm_add_right I hf2x,
      TauCeti.Manifold.secondFundamentalForm_smul_left,
      TauCeti.Manifold.secondFundamentalForm_smul_right I hf2x,
      TauCeti.Manifold.secondFundamentalForm_symm I hf2x v₀ u₀]; module
  have h4 : 4 * ‖TauCeti.Manifold.secondFundamentalForm I f x u₀ v₀‖ ≤ 4 * τ⁻¹ := by
    have hnorm4 : 4 * ‖TauCeti.Manifold.secondFundamentalForm I f x u₀ v₀‖ =
        ‖(4 : ℝ) • TauCeti.Manifold.secondFundamentalForm I f x u₀ v₀‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have hpara : ‖u₀ + v₀‖ ^ 2 + ‖u₀ - v₀‖ ^ 2 = 4 := by
      have hp := parallelogram_law_with_norm ℝ
        (mfderiv I 𝓘(ℝ, F) f x u₀) (mfderiv I 𝓘(ℝ, F) f x v₀)
      rw [← map_add, ← map_sub, hf.norm_mfderiv, hf.norm_mfderiv, hf.norm_mfderiv,
        hf.norm_mfderiv, hu₀_norm, hv₀_norm] at hp; nlinarith
    calc
      4 * ‖TauCeti.Manifold.secondFundamentalForm I f x u₀ v₀‖
          = ‖TauCeti.Manifold.secondFundamentalForm I f x (u₀ + v₀) (u₀ + v₀) -
              TauCeti.Manifold.secondFundamentalForm I f x (u₀ - v₀) (u₀ - v₀)‖ := by
            rw [hnorm4, ← hpol]
      _ ≤ ‖TauCeti.Manifold.secondFundamentalForm I f x (u₀ + v₀) (u₀ + v₀)‖ +
            ‖TauCeti.Manifold.secondFundamentalForm I f x (u₀ - v₀) (u₀ - v₀)‖ := norm_sub_le _ _
      _ ≤ τ⁻¹ * ‖u₀ + v₀‖ ^ 2 + τ⁻¹ * ‖u₀ - v₀‖ ^ 2 :=
            add_le_add (norm_secondFundamentalForm_self_le_of_reach hf hτ hreach x (u₀ + v₀))
              (norm_secondFundamentalForm_self_le_of_reach hf hτ hreach x (u₀ - v₀))
      _ = τ⁻¹ * (‖u₀ + v₀‖ ^ 2 + ‖u₀ - v₀‖ ^ 2) := by ring
      _ = 4 * τ⁻¹ := by rw [hpara]; ring
  have hunit : ‖TauCeti.Manifold.secondFundamentalForm I f x u₀ v₀‖ ≤ τ⁻¹ := by linarith
  have hscale : TauCeti.Manifold.secondFundamentalForm I f x u₀ v₀ =
      (‖u‖⁻¹ * ‖v‖⁻¹) • TauCeti.Manifold.secondFundamentalForm I f x u v := by
    dsimp [u₀, v₀]; rw [TauCeti.Manifold.secondFundamentalForm_smul_left,
      TauCeti.Manifold.secondFundamentalForm_smul_right I hf2x, smul_smul]
  rw [hscale, norm_smul, Real.norm_of_nonneg (by positivity)] at hunit
  have hmul := mul_le_mul_of_nonneg_left hunit (mul_nonneg hun.le hvn.le)
  have hlhs : ‖u‖ * ‖v‖ * (‖u‖⁻¹ * ‖v‖⁻¹ * ‖TauCeti.Manifold.secondFundamentalForm I f x u v‖) =
      ‖TauCeti.Manifold.secondFundamentalForm I f x u v‖ := by field_simp [hun.ne', hvn.ne']
  linarith

/-- Diagonal second fundamental form bound in terms of the real Federer reach
$\mathrm{reach}(\mathrm{range}(f)) > 0$. -/
theorem norm_secondFundamentalForm_self_le_inv_federerReach {f : M → F}
    (hf : PaperLib.Geometry.Riemannian.IsIsometricEmbedding I 𝓘(ℝ, F) 2 f)
    (hreach : 0 < Metric.federerReach (Set.range f)) (x : M) (u : TangentSpace I x) :
    ‖TauCeti.Manifold.secondFundamentalForm I f x u u‖ ≤
      (Metric.federerReach (Set.range f))⁻¹ * ‖u‖ ^ 2 :=
  norm_secondFundamentalForm_self_le_of_reach hf hreach (ofReal_federerReach_le_of_pos hreach) x u

/-- Bilinear second fundamental form bound in terms of the real Federer reach
$\mathrm{reach}(\mathrm{range}(f)) > 0$. -/
theorem norm_secondFundamentalForm_le_inv_federerReach {f : M → F}
    (hf : PaperLib.Geometry.Riemannian.IsIsometricEmbedding I 𝓘(ℝ, F) 2 f)
    (hreach : 0 < Metric.federerReach (Set.range f)) (x : M) (u v : TangentSpace I x) :
    ‖TauCeti.Manifold.secondFundamentalForm I f x u v‖ ≤
      (Metric.federerReach (Set.range f))⁻¹ * ‖u‖ * ‖v‖ :=
  norm_secondFundamentalForm_le_of_reach hf hreach (ofReal_federerReach_le_of_pos hreach) x u v

/-- If a $C^2$ isometric embedding $f \colon M \to F$ has infinite extended Federer reach
$\mathrm{reach}_{\mathrm{e}}(\mathrm{range}(f)) = \infty$, its second fundamental form vanishes
identically. -/
theorem secondFundamentalForm_eq_zero_of_federerReachEdist_eq_top {f : M → F}
    (hf : PaperLib.Geometry.Riemannian.IsIsometricEmbedding I 𝓘(ℝ, F) 2 f)
    (hreach : Metric.federerReachEdist (Set.range f) = ⊤) (x : M) (u v : TangentSpace I x) :
    TauCeti.Manifold.secondFundamentalForm I f x u v = 0 := by
  by_contra hne
  have hpos : 0 < ‖TauCeti.Manifold.secondFundamentalForm I f x u v‖ := norm_pos_iff.mpr hne
  set C : ℝ := ‖u‖ * ‖v‖ + 1
  have hC : 0 < C := by positivity
  set τ : ℝ := 2 * C / ‖TauCeti.Manifold.secondFundamentalForm I f x u v‖
  have hτ : 0 < τ := by positivity
  have hle := norm_secondFundamentalForm_le_of_reach hf hτ (by rw [hreach]; exact le_top) x u v
  have h1 : τ⁻¹ * C = ‖TauCeti.Manifold.secondFundamentalForm I f x u v‖ / 2 := by
    dsimp [τ]; field_simp [hpos.ne', hC.ne']
  have h2 : τ⁻¹ * ‖u‖ * ‖v‖ < τ⁻¹ * C := by
    have : ‖u‖ * ‖v‖ < C := by dsimp [C]; linarith
    nlinarith [inv_pos.mpr hτ]
  linarith

end SecondFundamentalFormBounds

/-! ### 5. Round sphere evaluation and sharpness of the $\tau^{-1}$ constant -/

section SphereSharpness

/-- Explicit second fundamental form of the canonical inclusion of the unit round sphere
$S^n \subseteq F$ (`dim F = n + 1`): $\mathrm{II}_p(u, v) = -\langle u, v \rangle\, p$. -/
theorem secondFundamentalForm_coe_sphere {n : ℕ} {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [Fact (Module.finrank ℝ F = n + 1)]
    (p : Metric.sphere (0 : F) 1) (u v : TangentSpace (𝓡 n) p) :
    TauCeti.Manifold.secondFundamentalForm (𝓡 n) ((↑) : Metric.sphere (0 : F) 1 → F) p u v =
      -inner ℝ u v • (p : F) := by
  have : IsManifold (𝓡 n) (minSmoothness ℝ 2) (Metric.sphere (0 : F) 1) := by
    rw [minSmoothness_of_isRCLikeNormedField]; infer_instance
  let ι : Metric.sphere (0 : F) 1 → F := Subtype.val
  have hι : PaperLib.Geometry.Riemannian.IsIsometricEmbedding (𝓡 n) 𝓘(ℝ, F) 2 ι :=
    (PaperLib.Geometry.Riemannian.isIsometricEmbedding_coe_sphere (E := F) (n := n)).of_le (by simp)
  have hp_norm : ‖(p : F)‖ = 1 := by simp
  have hp_inner : ⟪(p : F), (p : F)⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hp_norm, one_pow]
  let q : F → ℝ := fun z ↦ (1 / 2 : ℝ) * ⟪z, z⟫
  have hq_const : q ∘ ι = fun _ ↦ (1 / 2 : ℝ) := funext fun y ↦ by
    have hy : ‖(y : F)‖ = 1 := by simp
    simp [q, ι, hy]
  have hq_mvf : ∀ (y : Metric.sphere (0 : F) 1) (w : TangentSpace (𝓡 n) y),
      0 = ⟪(y : F), mvfderiv (𝓡 n) ι y w⟫ := fun y w ↦ by
    have hq_fd : HasFDerivAt q (innerSL ℝ (y : F)) (y : F) := by
      have hL : (1 / 2 : ℝ) • ((fderivInnerCLM ℝ ((y : F), (y : F))).comp
          ((ContinuousLinearMap.id ℝ F).prod (.id ℝ F))) = innerSL ℝ (y : F) := by
        ext z; simp [real_inner_comm]; ring
      simpa only [q, id_eq, hL] using
        ((hasFDerivAt_id (y : F)).inner ℝ (hasFDerivAt_id (y : F))).const_mul (1 / 2 : ℝ)
    have h0 : mvfderiv (𝓡 n) (q ∘ ι) y w = 0 := by rw [hq_const, mvfderiv_const, zero_apply]
    rw [PaperLib.Geometry.Riemannian.mvfderiv_comp_hasFDerivAt hq_fd
      (hι.isIsometricImmersion.mdifferentiableAt two_ne_zero y) w] at h0
    exact h0.symm
  let K : Submodule ℝ F := embeddedTangentSubspace (𝓡 n) ι p
  have hp_orth : (p : F) ∈ Kᗮ := (Submodule.mem_orthogonal K (p : F)).mpr fun _ ⟨w, hw⟩ ↦ by
    rw [← hw, real_inner_comm]; exact (hq_mvf p w).symm
  have hKorth_dim : Module.finrank ℝ Kᗮ = 1 := by
    have hK_dim : Module.finrank ℝ K = n := by
      rw [finrank_embeddedTangentSubspace_of_isIsometricImmersion hι.isIsometricImmersion p,
        finrank_euclideanSpace_fin]
    have hsum := Submodule.finrank_add_finrank_orthogonal K
    have hF_dim : Module.finrank ℝ F = n + 1 := Fact.out; omega
  have horth_eq : ∀ z ∈ Kᗮ, z = ⟪(p : F), z⟫ • (p : F) := fun z hz ↦ by
    have hp_ne : (⟨(p : F), hp_orth⟩ : Kᗮ) ≠ 0 := fun h0 ↦ by
      have hp0 : (p : F) = 0 := congrArg Subtype.val h0
      rw [hp0, norm_zero] at hp_norm; norm_num at hp_norm
    have htop : (ℝ ∙ (⟨(p : F), hp_orth⟩ : Kᗮ)) = ⊤ := Submodule.eq_top_of_finrank_eq <| by
      rw [finrank_span_singleton hp_ne, hKorth_dim]
    obtain ⟨c, hc⟩ :=
      Submodule.mem_span_singleton.mp (show (⟨z, hz⟩ : Kᗮ) ∈ _ by rw [htop]; trivial)
    have hzc : c • (p : F) = z := congrArg Subtype.val hc
    rw [← hzc, real_inner_smul_right, hp_inner, mul_one]
  let V : Π y : Metric.sphere (0 : F) 1, TangentSpace (𝓡 n) y :=
    FiberBundle.extend (EuclideanSpace ℝ (Fin n)) v
  have h0_fun : (fun y : Metric.sphere (0 : F) 1 ↦ ⟪(y : F), mvfderiv (𝓡 n) ι y (V y)⟫) =
      fun _ ↦ (0 : ℝ) := funext fun y ↦ (hq_mvf y (V y)).symm
  have hdfV_md : MDiffAt (fun y : Metric.sphere (0 : F) 1 ↦ mvfderiv (𝓡 n) ι y (V y)) p :=
    TauCeti.mdifferentiableAt_mvfderiv_apply (hι.contMDiff p)
      le_rfl
      (FiberBundle.mdifferentiableAt_extend (𝓡 n) (EuclideanSpace ℝ (Fin n)) v)
  have hprod := TauCeti.mvfderiv_inner_apply (𝕜 := ℝ)
    (hι.isIsometricImmersion.mdifferentiableAt two_ne_zero p) hdfV_md u
  rw [h0_fun, mvfderiv_const, zero_apply] at hprod
  have hVp : V p = v := FiberBundle.extend_apply_self (EuclideanSpace ℝ (Fin n)) v
  have hfirst : ⟪mvfderiv (𝓡 n) ι p u, mvfderiv (𝓡 n) ι p (V p)⟫ = inner ℝ u v := by
    rw [hVp, ← PaperLib.Geometry.Riemannian.inner_mfderiv_eq_inner_mvfderiv, hι.inner_mfderiv]
  have hsecond : ⟪(p : F), mvfderiv (𝓡 n) (fun y ↦ mvfderiv (𝓡 n) ι y (V y)) p u⟫ =
      ⟪(p : F), TauCeti.Manifold.secondFundamentalForm (𝓡 n) ι p u v⟫ := by
    conv_lhs => rw [← Submodule.starProjection_eq_self_iff.mpr hp_orth]
    dsimp only [K, V]
    simp only [embeddedTangentSubspace_def, TauCeti.Manifold.secondFundamentalForm_def]
    exact Submodule.inner_starProjection_left_eq_right _ _ _
  rw [hfirst, hsecond] at hprod
  have hII_mem : TauCeti.Manifold.secondFundamentalForm (𝓡 n) ι p u v ∈ Kᗮ :=
    TauCeti.Manifold.secondFundamentalForm_mem_orthogonal_range (𝓡 n) ι p u v
  rw [horth_eq _ hII_mem, show ⟪(p : F), TauCeti.Manifold.secondFundamentalForm (𝓡 n) ι p u v⟫ =
    -inner ℝ u v by linarith]

/-- Every diagonal value of the second fundamental form on the unit round sphere $S^n \subseteq F$
has exact norm $\|\mathrm{II}_p(u, u)\| = \|u\|^2$. -/
theorem norm_secondFundamentalForm_coe_sphere_self {n : ℕ} {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [Fact (Module.finrank ℝ F = n + 1)]
    (p : Metric.sphere (0 : F) 1) (u : TangentSpace (𝓡 n) p) :
    ‖TauCeti.Manifold.secondFundamentalForm (𝓡 n) ((↑) : Metric.sphere (0 : F) 1 → F) p u u‖ =
      ‖u‖ ^ 2 := by
  have hp_norm : ‖(p : F)‖ = 1 := by simp
  rw [secondFundamentalForm_coe_sphere, real_inner_self_eq_norm_sq, norm_smul, hp_norm, mul_one,
    Real.norm_eq_abs, abs_neg, abs_of_nonneg (sq_nonneg ‖u‖)]

/-- The embedded image of the unit round $2$-sphere $S^2 \hookrightarrow \mathbb{R}^3$ has
extended Federer reach equal to $1$. -/
theorem federerReachEdist_range_coe_sphere_three :
    Metric.federerReachEdist
      (Set.range ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 →
        EuclideanSpace ℝ (Fin 3))) = 1 := by
  rw [Subtype.range_coe, Metric.federerReachEdist_sphere 0 zero_lt_one, ENNReal.ofReal_one]

/-- The embedded image of the unit round $2$-sphere $S^2 \hookrightarrow \mathbb{R}^3$ has real
Federer reach equal to $1$. -/
theorem federerReach_range_coe_sphere_three :
    Metric.federerReach
      (Set.range ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 →
        EuclideanSpace ℝ (Fin 3))) = 1 := by
  rw [Subtype.range_coe, Metric.federerReach_sphere 0 zero_lt_one]

/-- **Sharpness and joint non-vacuity witness on $S^2 \subseteq \mathbb{R}^3$**: the canonical
inclusion $S^2 \hookrightarrow \mathbb{R}^3$ is a $C^2$ isometric embedding with extended Federer
reach $1$, and admits a point $p \in S^2$ and a unit tangent vector $u \in T_p S^2$ attaining
$\|\mathrm{II}_p(u, u)\| = 1 = 1^{-1} \|u\|^2$. -/
theorem exists_unit_norm_secondFundamentalForm_coe_sphere_three_eq_one :
    let ι : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3) :=
      Subtype.val
    PaperLib.Geometry.Riemannian.IsIsometricEmbedding (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 2 ι ∧
      Metric.federerReachEdist (Set.range ι) = 1 ∧
      ∃ (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (u : TangentSpace (𝓡 2) p),
        ‖u‖ = 1 ∧ ‖TauCeti.Manifold.secondFundamentalForm (𝓡 2) ι p u u‖ = 1 := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  dsimp only
  refine ⟨(isIsometricEmbedding_coe_sphere_euclideanSpace 2).of_le (by simp),
    federerReachEdist_range_coe_sphere_three, ?_⟩
  let p₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 (1 : ℝ)
  have hp₀ : p₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
    rw [mem_sphere, dist_zero_right]; simp [p₀]
  let p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨p₀, hp₀⟩
  have hdim : 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) := by
    rw [finrank_euclideanSpace_fin]; omega
  have : Nontrivial (EuclideanSpace ℝ (Fin 2)) := Module.nontrivial_of_finrank_pos hdim
  obtain ⟨(v : TangentSpace (𝓡 2) p), hv⟩ := exists_ne (0 : EuclideanSpace ℝ (Fin 2))
  have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let u : TangentSpace (𝓡 2) p := ‖v‖⁻¹ • v
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hvn.le), inv_mul_cancel₀ hvn.ne']
  refine ⟨p, u, hu_norm, ?_⟩
  rw [norm_secondFundamentalForm_coe_sphere_self p u, hu_norm, one_pow]

end SphereSharpness

end Manifold

end
