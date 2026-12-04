module

public import PaperLib.Analysis.Analytic.Submanifold
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Dimension.Basic
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Function

import PaperLib.Geometry.RealAlgebraic.Dimension
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import TauCeti.Analysis.Calculus.Sard.OutermostStratum
import TauCeti.Analysis.Calculus.TangentCone.Basic
import TauCeti.Analysis.Calculus.TangentCone.Chart
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Dimension.Closure
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Image
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Topology
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.MeasureTheory.Measure.LocallyNull

/-!
# Geometric Smooth Tangent Subspaces, Semialgebraic Tangent Bundles, and Semialgebraic Sard

For any subset `S` of a real normed space `E` and basepoint `x : E`,
`Semialgebraic.curveTangentSet S x` collects the velocities `γ'(0)` of curves `γ : ℝ → E` passing
through `x` at `0`, remaining locally inside `S`, and differentiable at `0`; its `ℝ`-linear span is
`Semialgebraic.smoothTangentSubspace S x`. This construction is local in `𝓝 x`, covariant under
differentiable maps (`HasFDerivAt` and `DifferentiableAt`), and invariant under
`ContinuousLinearEquiv`s.

On a `d`-dimensional real-analytic submanifold `S ⊆ Fin n → ℝ` (`TauCeti.IsAnalyticSubmanifold`),
`curveTangentSet S x` at `x ∈ S` already equals both the range of every local chart parametrization
derivative and `{v | ∀ i, d ≤ i.val → fderiv ℝ e x v i = 0}`, identifying
`smoothTangentSubspace S x` with `TauCeti.submanifoldTangentSpace ℝ d S x` (of dimension `d`) and
characterizing tangent vectors via a metric (Bouligand) approximation condition. When `S` is also
semialgebraic, quantifier elimination makes its tangent bundle semialgebraic in both
`Fin n ⊕ Fin n → ℝ` and `Fin (n + n) → ℝ`.

Combining tangent-bundle semialgebraicity with an intrinsic metric characterization of directional
derivatives along `M` yields **Semialgebraic Sard's Theorem** (Coste, Theorem 4.8;
Bochnak–Coste–Roy, Theorem 9.5.2): for semialgebraic analytic submanifolds `M ⊆ Fin m → ℝ` (of
dimension `dM`) and `N ⊆ Fin p → ℝ` (of dimension `dN`) and a map `f` taking `M` into `N` that is
semialgebraic on `M` and `C^k` at every point of `M` for `k ≥ dM - dN + 1` (in particular `C^∞`),
`Semialgebraic.semialgebraicCritPoints M N f` and `Semialgebraic.semialgebraicCritValues M N f`
are semialgebraic, `TauCeti.semialgebraicDim (semialgebraicCritValues M N f) < dN`, and
`N₀ := N \ closure (semialgebraicCritValues M N f)` is a nonempty, relatively open, dense
semialgebraic `dN`-dimensional analytic submanifold of regular values in `N`.

## Main declarations

- `Semialgebraic.curveTangentSet`, `Semialgebraic.smoothTangentSubspace`,
  `Semialgebraic.subset_smoothTangentSubspace`,
  `Semialgebraic.mem_smoothTangentSubspace_of_hasDerivAt`,
  `Semialgebraic.smoothTangentSubspace_congr_of_eventuallyEq`,
  `Semialgebraic.smoothTangentSubspace_image_continuousLinearEquiv`,
  `Semialgebraic.image_smoothTangentSubspace_subset_of_hasFDerivAt`,
  `Semialgebraic.image_smoothTangentSubspace_subset_of_differentiableAt`
- `Semialgebraic.curveTangentSet_eq_setOf_of_isAnalyticChart`,
  `Semialgebraic.curveTangentSet_eq_range_of_isAnalyticChart`,
  `Semialgebraic.smoothTangentSubspace_eq_submanifoldTangentSpace`,
  `Semialgebraic.mem_smoothTangentSubspace_iff_mem_curveTangentSet`,
  `Semialgebraic.finrank_smoothTangentSubspace`,
  `Semialgebraic.mem_smoothTangentSubspace_iff_bouligand`,
  `Semialgebraic.isSemialgebraic_tangentBundle`,
  `Semialgebraic.isSemialgebraic_tangentBundle_finAdd`
- `Semialgebraic.semialgebraicDim_eq_of_isAnalyticSubmanifold`,
  `Semialgebraic.subset_closure_sdiff_of_semialgebraicDim_lt`
- `Semialgebraic.isSubmersionPoint`, `Semialgebraic.semialgebraicCritPoints`,
  `Semialgebraic.semialgebraicCritValues`,
  `Semialgebraic.isSemialgebraic_semialgebraicCritPoints`,
  `Semialgebraic.isSemialgebraic_semialgebraicCritValues`,
  `Semialgebraic.semialgebraicDim_semialgebraicCritValues_lt`,
  `Semialgebraic.exists_open_dense_semialgebraic_regularValues`,
  `Semialgebraic.exists_open_dense_semialgebraic_regularValues_of_contDiffOn`
-/

public section

open Filter Function MeasureTheory MeasureTheory.Measure Module MvPolynomial Set TauCeti Topology
open scoped ContDiff

namespace Semialgebraic

/-! ### Geometric smooth tangent subspace on real normed spaces -/

section SmoothTangentSubspace

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Curve tangent vectors to `S ⊆ E` at `x : E`: derivatives `γ'(0)` of curves `γ : ℝ → E` with
`γ 0 = x` that stay in `S` on a neighborhood of `0`. -/
def curveTangentSet (S : Set E) (x : E) : Set E :=
  {v : E | ∃ γ : ℝ → E, γ 0 = x ∧ (∀ᶠ t in 𝓝 0, γ t ∈ S) ∧ HasDerivAt γ v 0}

/-- Definitional expansion of `TauCeti.curveTangentSet`. -/
theorem curveTangentSet_def (S : Set E) (x : E) :
    curveTangentSet S x =
      {v : E | ∃ γ : ℝ → E, γ 0 = x ∧ (∀ᶠ t in 𝓝 0, γ t ∈ S) ∧ HasDerivAt γ v 0} := by rfl

@[simp, grind =]
theorem mem_curveTangentSet_iff {S : Set E} {x v : E} :
    v ∈ curveTangentSet S x ↔
      ∃ γ : ℝ → E, γ 0 = x ∧ (∀ᶠ t in 𝓝 0, γ t ∈ S) ∧ HasDerivAt γ v 0 := by rfl

/-- Outside `S`, `curveTangentSet S x` is empty because any curve locally in `S` satisfies
`γ 0 ∈ S`. -/
@[simp, grind =]
theorem curveTangentSet_eq_empty_of_notMem {S : Set E} {x : E} (hx : x ∉ S) :
    curveTangentSet S x = ∅ := by
  ext v; simp only [mem_curveTangentSet_iff, mem_empty_iff_false, iff_false, not_exists, not_and]
  exact fun _ h0 hS _ ↦ hx (h0 ▸ hS.self_of_nhds)

/-- At every `x ∈ S`, `0 ∈ curveTangentSet S x` via the constant curve. -/
theorem zero_mem_curveTangentSet {S : Set E} {x : E} (hx : x ∈ S) :
    (0 : E) ∈ curveTangentSet S x :=
  ⟨fun _ ↦ x, rfl, Eventually.of_forall fun _ ↦ hx, hasDerivAt_const 0 x⟩

/-- `curveTangentSet S x` is closed under real scalar multiplication via `t ↦ γ (c * t)`. -/
theorem smul_mem_curveTangentSet {S : Set E} {x v : E} (c : ℝ) (hv : v ∈ curveTangentSet S x) :
    c • v ∈ curveTangentSet S x := by
  obtain ⟨γ, h0, hS, hd⟩ := hv
  refine ⟨fun t ↦ γ (c * t), by simp [h0], ?_, ?_⟩
  · have hc : ContinuousAt (fun t : ℝ ↦ c * t) 0 := by fun_prop
    exact hc.tendsto.eventually (by simpa using hS)
  · have hm : HasDerivAt (fun t : ℝ ↦ c * t) c 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul c
    change HasDerivAt (γ ∘ fun t ↦ c * t) (c • v) 0
    exact HasDerivAt.scomp (0 : ℝ) (by simpa using hd) hm

/-- Monotonicity of `curveTangentSet` in the subset argument. -/
theorem curveTangentSet_mono {S T : Set E} (hST : S ⊆ T) (x : E) :
    curveTangentSet S x ⊆ curveTangentSet T x :=
  fun _ ⟨γ, h0, hS, hd⟩ ↦ ⟨γ, h0, hS.mono fun _ ht ↦ hST ht, hd⟩

/-- Locality of `curveTangentSet`: sets agreeing near `x` have the same curve tangent set at `x`. -/
theorem curveTangentSet_congr_of_eventuallyEq {S T : Set E} {x : E} (h : S =ᶠ[𝓝 x] T) :
    curveTangentSet S x = curveTangentSet T x := by
  have haux : ∀ {A B : Set E}, A =ᶠ[𝓝 x] B → curveTangentSet A x ⊆ curveTangentSet B x := by
    intro A B hAB v ⟨γ, h0, hA, hd⟩
    have hev := hd.continuousAt.tendsto.eventually (h0.symm ▸ eventuallyEqSet_iff.1 hAB)
    exact ⟨γ, h0, hA.mp (hev.mono fun _ hiff ha ↦ hiff.1 ha), hd⟩
  exact Subset.antisymm (haux h) (haux h.symm)

/-- Every curve tangent vector belongs to Mathlib's Bouligand tangent cone `tangentConeAt ℝ S x`. -/
theorem curveTangentSet_subset_tangentConeAt (S : Set E) (x : E) :
    curveTangentSet S x ⊆ tangentConeAt ℝ S x := by
  rintro _ ⟨_, rfl, hS, hd⟩
  exact hd.mem_tangentConeAt hS

/-- The **geometric smooth tangent subspace** to `S ⊆ E` at `x : E`, defined as the `ℝ`-linear span
of `TauCeti.curveTangentSet S x`. -/
def smoothTangentSubspace (S : Set E) (x : E) : Submodule ℝ E :=
  Submodule.span ℝ (curveTangentSet S x)

/-- Definitional expansion of `TauCeti.smoothTangentSubspace`. -/
theorem smoothTangentSubspace_def (S : Set E) (x : E) :
    smoothTangentSubspace S x = Submodule.span ℝ (curveTangentSet S x) := by rfl

/-- Every curve tangent vector lies in `smoothTangentSubspace S x`. -/
theorem subset_smoothTangentSubspace (S : Set E) (x : E) :
    curveTangentSet S x ⊆ (smoothTangentSubspace S x : Set E) :=
  Submodule.subset_span

/-- If `γ 0 = x`, `γ` stays in `S` near `0`, and `HasDerivAt γ v 0`, then
`v ∈ smoothTangentSubspace S x`. -/
theorem mem_smoothTangentSubspace_of_hasDerivAt {S : Set E} {x v : E} {γ : ℝ → E}
    (h0 : γ 0 = x) (hS : ∀ᶠ t in 𝓝 0, γ t ∈ S) (hd : HasDerivAt γ v 0) :
    v ∈ smoothTangentSubspace S x :=
  subset_smoothTangentSubspace S x ⟨γ, h0, hS, hd⟩

/-- Outside `S`, `smoothTangentSubspace S x` is `⊥`. -/
@[simp, grind =]
theorem smoothTangentSubspace_eq_bot_of_notMem {S : Set E} {x : E} (hx : x ∉ S) :
    smoothTangentSubspace S x = ⊥ := by
  rw [smoothTangentSubspace_def, curveTangentSet_eq_empty_of_notMem hx, Submodule.span_empty]

/-- On the empty set, `smoothTangentSubspace ∅ x` is `⊥`. -/
theorem smoothTangentSubspace_empty (x : E) : smoothTangentSubspace (∅ : Set E) x = ⊥ :=
  smoothTangentSubspace_eq_bot_of_notMem (notMem_empty x)

/-- At any point `x` of an open set `U ⊆ E`, `smoothTangentSubspace U x = ⊤`. -/
theorem smoothTangentSubspace_isOpen {U : Set E} (hU : IsOpen U) {x : E} (hx : x ∈ U) :
    smoothTangentSubspace U x = ⊤ := by
  rw [eq_top_iff]; intro v _
  refine mem_smoothTangentSubspace_of_hasDerivAt (γ := fun t : ℝ ↦ x + t • v) (by simp) ?_ ?_
  · have hc : ContinuousAt (fun t : ℝ ↦ x + t • v) 0 := by fun_prop
    exact hc.preimage_mem_nhds (by simpa using hU.mem_nhds hx)
  · simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x

@[simp]
theorem smoothTangentSubspace_univ (x : E) : smoothTangentSubspace (univ : Set E) x = ⊤ :=
  smoothTangentSubspace_isOpen isOpen_univ (mem_univ x)

/-- Monotonicity of `smoothTangentSubspace` with respect to set inclusion. -/
theorem smoothTangentSubspace_mono {S T : Set E} (hST : S ⊆ T) (x : E) :
    smoothTangentSubspace S x ≤ smoothTangentSubspace T x :=
  Submodule.span_mono (curveTangentSet_mono hST x)

/-- Locality of `smoothTangentSubspace`: sets agreeing near `x` have equal tangent subspaces. -/
theorem smoothTangentSubspace_congr_of_eventuallyEq {S T : Set E} {x : E} (h : S =ᶠ[𝓝 x] T) :
    smoothTangentSubspace S x = smoothTangentSubspace T x := by
  rw [smoothTangentSubspace_def, smoothTangentSubspace_def, curveTangentSet_congr_of_eventuallyEq h]

/-- A map with Fréchet derivative `f'` at `x` carrying `S` into `T` sends `curveTangentSet S x`
into `curveTangentSet T (f x)`. -/
theorem mapsTo_curveTangentSet_of_hasFDerivAt {S : Set E} {T : Set F} {f : E → F}
    {f' : E →L[ℝ] F} {x : E} (hf : HasFDerivAt f f' x) (hST : f '' S ⊆ T) :
    MapsTo f' (curveTangentSet S x) (curveTangentSet T (f x)) :=
  fun _ ⟨γ, h0, hS, hd⟩ ↦ ⟨f ∘ γ, by simp [h0], hS.mono fun _ ht ↦ hST (mem_image_of_mem f ht),
    HasFDerivAt.comp_hasDerivAt 0 (h0 ▸ hf) hd⟩

/-- Submodule pushforward of `smoothTangentSubspace` under `HasFDerivAt`. -/
theorem map_smoothTangentSubspace_le_of_hasFDerivAt {S : Set E} {T : Set F} {f : E → F}
    {f' : E →L[ℝ] F} {x : E} (hf : HasFDerivAt f f' x) (hST : f '' S ⊆ T) :
    (smoothTangentSubspace S x).map f'.toLinearMap ≤ smoothTangentSubspace T (f x) := by
  rw [smoothTangentSubspace_def, smoothTangentSubspace_def, Submodule.map_span]
  exact Submodule.span_mono (mapsTo_curveTangentSet_of_hasFDerivAt hf hST).image_subset

/-- Image inclusion for `smoothTangentSubspace` under `HasFDerivAt` via `fderiv ℝ f x`. -/
theorem image_smoothTangentSubspace_subset_of_hasFDerivAt {S : Set E} {T : Set F} {f : E → F}
    {f' : E →L[ℝ] F} {x : E} (hf : HasFDerivAt f f' x) (hST : f '' S ⊆ T) :
    fderiv ℝ f x '' (smoothTangentSubspace S x : Set E) ⊆
      (smoothTangentSubspace T (f x) : Set F) := by
  rw [hf.fderiv]; exact map_smoothTangentSubspace_le_of_hasFDerivAt hf hST

/-- Image inclusion for `smoothTangentSubspace` under a map `f` differentiable at `x` with
`f '' S ⊆ T`. -/
theorem image_smoothTangentSubspace_subset_of_differentiableAt {S : Set E} {T : Set F}
    {f : E → F} {x : E} (hf : DifferentiableAt ℝ f x) (hST : f '' S ⊆ T) :
    fderiv ℝ f x '' (smoothTangentSubspace S x : Set E) ⊆
      (smoothTangentSubspace T (f x) : Set F) :=
  image_smoothTangentSubspace_subset_of_hasFDerivAt hf.hasFDerivAt hST

/-- Equivariance of `smoothTangentSubspace` under any continuous linear equivalence
`L : E ≃L[ℝ] F`. -/
@[simp]
theorem smoothTangentSubspace_image_continuousLinearEquiv (L : E ≃L[ℝ] F) (S : Set E) (x : E) :
    smoothTangentSubspace (L '' S) (L x) =
      (smoothTangentSubspace S x).map L.toLinearEquiv.toLinearMap := by
  refine le_antisymm ?_ (map_smoothTangentSubspace_le_of_hasFDerivAt L.hasFDerivAt Subset.rfl)
  have hsymm := map_smoothTangentSubspace_le_of_hasFDerivAt L.symm.hasFDerivAt
    (S := L '' S) (T := S) (x := L x) (by simp [image_image])
  rw [L.symm_apply_apply] at hsymm
  exact fun w hw ↦ ⟨L.symm w, hsymm ⟨w, hw, rfl⟩, L.apply_symm_apply w⟩

/-- Membership in `smoothTangentSubspace (L '' S) (L x)` via `L.symm`. -/
theorem mem_smoothTangentSubspace_image_continuousLinearEquiv_iff (L : E ≃L[ℝ] F) (S : Set E)
    (x : E) (w : F) :
    w ∈ smoothTangentSubspace (L '' S) (L x) ↔ L.symm w ∈ smoothTangentSubspace S x := by
  rw [smoothTangentSubspace_image_continuousLinearEquiv, Submodule.mem_map]
  exact ⟨fun ⟨v, hv, hLv⟩ ↦ by simpa [← hLv] using hv,
    fun h ↦ ⟨L.symm w, h, L.apply_symm_apply w⟩⟩

end SmoothTangentSubspace

/-! ### Analytic submanifold tangent space, Bouligand cone, and semialgebraic tangent bundle -/

section AnalyticSubmanifoldTangent

variable {n d : ℕ} {S : Set (Fin n → ℝ)}
  {e : OpenPartialHomeomorph (Fin n → ℝ) (Fin n → ℝ)} {x : Fin n → ℝ}

/-- In any `d`-dimensional real-analytic chart `e` of `S` around `x ∈ S`, `curveTangentSet S x`
equals `{v | ∀ i, d ≤ i.val → fderiv ℝ e x v i = 0}`. -/
theorem curveTangentSet_eq_setOf_of_isAnalyticChart
    (he : IsAnalyticChart d S e) (hx_src : x ∈ e.source) (hx : x ∈ S) :
    curveTangentSet S x = {v : Fin n → ℝ | ∀ i : Fin n, d ≤ i.val → fderiv ℝ e x v i = 0} := by
  ext v; refine ⟨fun ⟨γ, h0, hS, hd⟩ i hi ↦ ?_, fun hv ↦ ?_⟩
  · have hmem : ∀ᶠ t in 𝓝 (0 : ℝ), e (γ t) i = 0 := by
      have he_nhds := hd.continuousAt.preimage_mem_nhds (h0.symm ▸ e.open_source.mem_nhds hx_src)
      filter_upwards [he_nhds, hS] with t ht_src htS
      exact (he.mem_iff ht_src).1 htS i hi
    have hder_e : HasDerivAt (fun t ↦ e (γ t)) (fderiv ℝ e x v) 0 :=
      HasFDerivAt.comp_hasDerivAt 0
        (h0 ▸ (he.analyticOnNhd x hx_src).differentiableAt.hasFDerivAt) hd
    have hder_i : HasDerivAt (fun t ↦ e (γ t) i) (fderiv ℝ e x v i) 0 :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt
        0 hder_e
    exact hder_i.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hmem)
  · have hsub : v ∈ submanifoldTangentSpace ℝ d S x :=
      (he.mem_submanifoldTangentSpace_iff hx_src hx).2 hv
    rw [he.submanifoldTangentSpace_eq_range hx_src hx, LinearMap.mem_range] at hsub
    obtain ⟨w, rfl⟩ := hsub
    set u₀ := firstCoords ℝ n d (e x)
    set φ : (Fin d → ℝ) → Fin n → ℝ := fun u ↦ e.symm (firstCoords ℝ d n u)
    have hφ_an : AnalyticAt ℝ φ u₀ := he.analyticAt_symm_firstCoords hx_src hx
    have hlin : HasDerivAt (fun t : ℝ ↦ u₀ + t • w) w 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add u₀
    have hφ_fd : HasFDerivAt φ (fderiv ℝ φ u₀) (u₀ + (0 : ℝ) • w) := by
      simpa only [zero_smul, add_zero] using hφ_an.differentiableAt.hasFDerivAt
    refine ⟨fun t ↦ φ (u₀ + t • w),
      by simpa [φ, u₀] using he.symm_firstCoords_firstCoords_apply hx_src hx, ?_, ?_⟩
    · exact hlin.continuousAt.tendsto.eventually
        (by simpa using (he.eventually_symm_firstCoords_mem hx_src hx).mono fun _ hu ↦ hu.2)
    · change HasDerivAt (φ ∘ fun t ↦ u₀ + t • w) (fderiv ℝ φ u₀ w) 0
      exact HasFDerivAt.comp_hasDerivAt 0 hφ_fd hlin

/-- In any `d`-dimensional real-analytic chart `e` of `S` around `x ∈ S`, `curveTangentSet S x`
equals `Set.range (fderiv ℝ (fun u ↦ e.symm (firstCoords ℝ d n u)) (firstCoords ℝ n d (e x)))`. -/
theorem curveTangentSet_eq_range_of_isAnalyticChart
    (he : IsAnalyticChart d S e) (hx_src : x ∈ e.source) (hx : x ∈ S) :
    curveTangentSet S x =
      Set.range (fderiv ℝ (fun u : Fin d → ℝ ↦ e.symm (firstCoords ℝ d n u))
        (firstCoords ℝ n d (e x))) := by
  ext v
  rw [curveTangentSet_eq_setOf_of_isAnalyticChart he hx_src hx, mem_ofPred_eq,
    ← he.mem_submanifoldTangentSpace_iff hx_src hx, he.submanifoldTangentSpace_eq_range hx_src hx]
  rfl

/-- In any `d`-dimensional real-analytic chart `e` of `S` around `x ∈ S`,
`smoothTangentSubspace S x` agrees with `submanifoldTangentSpace ℝ d S x`. -/
theorem smoothTangentSubspace_eq_submanifoldTangentSpace_of_isAnalyticChart
    (he : IsAnalyticChart d S e) (hx_src : x ∈ e.source) (hx : x ∈ S) :
    smoothTangentSubspace S x = submanifoldTangentSpace ℝ d S x := by
  rw [smoothTangentSubspace_def, curveTangentSet_eq_range_of_isAnalyticChart he hx_src hx,
    he.submanifoldTangentSpace_eq_range hx_src hx]
  exact Submodule.span_eq
    (LinearMap.range (fderiv ℝ (fun u : Fin d → ℝ ↦ e.symm (firstCoords ℝ d n u))
      (firstCoords ℝ n d (e x))).toLinearMap)

/-- On any `d`-dimensional real-analytic submanifold `S ⊆ Fin n → ℝ`, `smoothTangentSubspace S x`
coincides with `submanifoldTangentSpace ℝ d S x` at every `x : Fin n → ℝ`. -/
theorem smoothTangentSubspace_eq_submanifoldTangentSpace
    (hS : IsAnalyticSubmanifold d S) (x : Fin n → ℝ) :
    smoothTangentSubspace S x = submanifoldTangentSpace ℝ d S x := by
  by_cases hx : x ∈ S
  · obtain ⟨e, hx_src, he⟩ := hS.exists_isAnalyticChart x hx
    exact smoothTangentSubspace_eq_submanifoldTangentSpace_of_isAnalyticChart he hx_src hx
  · rw [smoothTangentSubspace_eq_bot_of_notMem hx, submanifoldTangentSpace_eq_bot_of_notMem hx]

/-- At `x ∈ S` on a real-analytic submanifold `S`, `curveTangentSet S x` already forms the carrier
of `smoothTangentSubspace S x`. -/
theorem curveTangentSet_eq_smoothTangentSubspace
    (hS : IsAnalyticSubmanifold d S) (hx : x ∈ S) :
    curveTangentSet S x = (smoothTangentSubspace S x : Set (Fin n → ℝ)) := by
  obtain ⟨e, hx_src, he⟩ := hS.exists_isAnalyticChart x hx
  rw [smoothTangentSubspace_eq_submanifoldTangentSpace_of_isAnalyticChart he hx_src hx,
    he.submanifoldTangentSpace_eq_range hx_src hx,
    curveTangentSet_eq_range_of_isAnalyticChart he hx_src hx]
  rfl

/-- On a real-analytic submanifold `S`, `v ∈ smoothTangentSubspace S x ↔ v ∈ curveTangentSet S x`
for every `x ∈ S`. -/
theorem mem_smoothTangentSubspace_iff_mem_curveTangentSet
    (hS : IsAnalyticSubmanifold d S) (hx : x ∈ S) {v : Fin n → ℝ} :
    v ∈ smoothTangentSubspace S x ↔ v ∈ curveTangentSet S x := by
  rw [curveTangentSet_eq_smoothTangentSubspace hS hx, SetLike.mem_coe]

/-- At every `x ∈ S` of a `d`-dimensional real-analytic submanifold `S ⊆ Fin n → ℝ`,
`smoothTangentSubspace S x` has real dimension `d`. -/
theorem finrank_smoothTangentSubspace
    (hS : IsAnalyticSubmanifold d S) (hx : x ∈ S) :
    Module.finrank ℝ (smoothTangentSubspace S x) = d := by
  rw [smoothTangentSubspace_eq_submanifoldTangentSpace hS x]
  exact hS.finrank_submanifoldTangentSpace hx

private lemma norm_sub_le_and_lt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x y v : E} {t ε' δ ρ : ℝ} (ht0 : 0 < t) (hε'1 : ε' ≤ 1) (hρ : 0 < ρ)
    (ht_le : t ≤ min (δ / 2) (ρ / (2 * (‖v‖ + 1)))) (hyd : dist y (x + t • v) < ε' * t) :
    ‖y - x‖ ≤ (‖v‖ + 1) * t ∧ ‖y - x‖ < ρ := by
  have hv1 : 0 < ‖v‖ + 1 := by positivity
  have htri : ‖y - x‖ ≤ ‖y - (x + t • v)‖ + ‖t • v‖ := by
    rw [show y - x = (y - (x + t • v)) + t • v by abel]; exact norm_add_le _ _
  have htv : ‖t • v‖ = t * ‖v‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht0]
  rw [dist_eq_norm] at hyd
  have hle : ‖y - x‖ ≤ (‖v‖ + 1) * t := by nlinarith
  have ht_ρ : (‖v‖ + 1) * t ≤ ρ / 2 := by
    have := mul_le_mul_of_nonneg_left (ht_le.trans (min_le_right _ _)) hv1.le
    have hsimpl : (‖v‖ + 1) * (ρ / (2 * (‖v‖ + 1))) = ρ / 2 := by field_simp
    linarith
  exact ⟨hle, by linarith⟩

private lemma bouligand_of_mem_curveTangentSet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {x v : E} (hv : v ∈ curveTangentSet S x) :
    ∀ ε > 0, ∃ δ > 0, ∀ t : ℝ, 0 < t → t < δ → ∃ y ∈ S, dist (x + t • v) y < ε * t := by
  obtain ⟨γ, h0, hS, hd⟩ := hv
  intro ε hε
  have hbound : ∀ᶠ t in 𝓝 (0 : ℝ), ‖γ t - x - t • v‖ ≤ (ε / 2) * ‖t‖ := by
    simpa [h0, sub_zero, ContinuousLinearMap.smulRight_apply] using
      hd.hasFDerivAt.isLittleO.bound (half_pos hε)
  obtain ⟨δ, hδ, hmem⟩ := Metric.eventually_nhds_iff.1 (hS.and hbound)
  refine ⟨δ, hδ, fun t ht0 htδ ↦ ⟨γ t, ?_⟩⟩
  obtain ⟨hγS, hγb⟩ := hmem (by rwa [Real.dist_eq, sub_zero, abs_of_pos ht0])
  refine ⟨hγS, ?_⟩
  rw [dist_comm, dist_eq_norm, show γ t - (x + t • v) = γ t - x - t • v by abel]
  calc ‖γ t - x - t • v‖ ≤ (ε / 2) * ‖t‖ := hγb
    _ = (ε / 2) * t := by rw [Real.norm_eq_abs, abs_of_pos ht0]
    _ < ε * t := by nlinarith

/-- **Bouligand / metric tangent characterization on real-analytic submanifolds.** For
`hS : IsAnalyticSubmanifold d S` and `hx : x ∈ S`, `v ∈ smoothTangentSubspace S x` holds if and
only if `dist (x + t • v, S) = o(t)` as `t → 0⁺`. -/
theorem mem_smoothTangentSubspace_iff_bouligand
    (hS : IsAnalyticSubmanifold d S) (hx : x ∈ S) {v : Fin n → ℝ} :
    v ∈ smoothTangentSubspace S x ↔
      ∀ ε > 0, ∃ δ > 0, ∀ t : ℝ, 0 < t → t < δ → ∃ y ∈ S, dist (x + t • v) y < ε * t := by
  refine ⟨fun hv ↦ bouligand_of_mem_curveTangentSet
    ((mem_smoothTangentSubspace_iff_mem_curveTangentSet hS hx).1 hv), fun hb ↦ ?_⟩
  obtain ⟨e, hx_src, he⟩ := hS.exists_isAnalyticChart x hx
  rw [smoothTangentSubspace_eq_submanifoldTangentSpace hS x,
    he.mem_submanifoldTangentSpace_iff hx_src hx]
  intro i hi
  set L := fderiv ℝ e x
  have hL : HasFDerivAt e L x := (he.analyticOnNhd x hx_src).differentiableAt.hasFDerivAt
  have hex0 : e x i = 0 := (he.mem_iff hx_src).1 hx i hi
  by_contra hne
  set η := |L v i|
  have hpos : 0 < η := abs_pos.2 hne
  have hL2 : 0 < ‖L‖ + 2 := by positivity
  set α := η / (2 * (‖v‖ + 1))
  set ε' := min 1 (η / (2 * (‖L‖ + 2)))
  have hα : 0 < α := div_pos hpos (by positivity)
  have hε' : 0 < ε' := lt_min one_pos (div_pos hpos (by positivity))
  obtain ⟨ρ, hρ, hρ_mem⟩ := Metric.eventually_nhds_iff.1
    (Filter.inter_mem (e.open_source.mem_nhds hx_src) (hL.isLittleO.bound hα))
  obtain ⟨δ, hδ, hbδ⟩ := hb ε' hε'
  set t := min (δ / 2) (ρ / (2 * (‖v‖ + 1)))
  have ht0 : 0 < t := lt_min (half_pos hδ) (div_pos hρ (by positivity))
  obtain ⟨y, hyS, hyd⟩ := hbδ t ht0 ((min_le_left _ _).trans_lt (half_lt_self hδ))
  obtain ⟨hyx_le, hyx_norm⟩ :=
    norm_sub_le_and_lt ht0 (min_le_left _ _) hρ le_rfl (dist_comm (x + t • v) y ▸ hyd)
  obtain ⟨hy_src, hy_tay⟩ := hρ_mem (by rwa [dist_eq_norm])
  have hey0 : e y i = 0 := (he.mem_iff hy_src).1 hyS i hi
  have hcoord : t * η ≤ ‖L ((x + t • v) - y)‖ + ‖e y - e x - L (y - x)‖ := by
    have hid : t * L v i = (L ((x + t • v) - y)) i - (e y - e x - L (y - x)) i := by
      have hlin : L (t • v) = L ((x + t • v) - y) + L (y - x) := by
        rw [← map_add]; congr 1; abel
      have hsmul : (L (t • v)) i = t * L v i := by rw [map_smul]; rfl
      have hi_lin := congrFun hlin i
      simp only [Pi.add_apply, Pi.sub_apply, hey0, hex0, sub_zero] at hsmul hi_lin ⊢
      linarith
    calc t * η = |t * L v i| := by rw [abs_mul, abs_of_pos ht0]
      _ ≤ |(L ((x + t • v) - y)) i| + |(e y - e x - L (y - x)) i| := hid ▸ abs_sub _ _
      _ ≤ ‖L ((x + t • v) - y)‖ + ‖e y - e x - L (y - x)‖ :=
          add_le_add
            (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm (L ((x + t • v) - y)) i)
            (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm (e y - e x - L (y - x)) i)
  have h1 : ‖L ((x + t • v) - y)‖ ≤ ‖L‖ * (ε' * t) :=
    (L.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (dist_eq_norm (x + t • v) y ▸ hyd.le) (norm_nonneg L))
  have h2 : ‖e y - e x - L (y - x)‖ ≤ (η / 2) * t :=
    hy_tay.trans ((mul_le_mul_of_nonneg_left hyx_le hα.le).trans_eq (by dsimp [α]; field_simp))
  have hL_strict : ‖L‖ * ε' < η / 2 := by
    calc ‖L‖ * ε' < (‖L‖ + 2) * ε' := by nlinarith
      _ ≤ (‖L‖ + 2) * (η / (2 * (‖L‖ + 2))) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) hL2.le
      _ = η / 2 := by field_simp
  exact lt_irrefl (t * η) (by nlinarith)

private lemma isSemialgebraic_forall_eps_exists_delta {σ₀ τ : Type*} [Finite τ]
    {A : Set ((((σ₀ ⊕ Unit) ⊕ Unit) ⊕ Unit) ⊕ τ → ℝ)} (hA : IsSemialgebraic A) :
    IsSemialgebraic {z : σ₀ → ℝ | ∀ ε > 0, ∃ δ > 0, ∀ t : ℝ, 0 < t → t < δ →
      ∃ w : τ → ℝ, Sum.elim (Sum.elim (Sum.elim (Sum.elim z (fun _ ↦ ε)) (fun _ ↦ δ))
        (fun _ ↦ t)) w ∈ A} := by
  let σ₁ := σ₀ ⊕ Unit
  let σ₂ := σ₁ ⊕ Unit
  let σ₃ := σ₂ ⊕ Unit
  have hA₃ := ((isSemialgebraic_eval_pos (X (.inr ()) : MvPolynomial σ₃ ℝ)).inter
    (isSemialgebraic_eval_lt (X (.inr ()) : MvPolynomial σ₃ ℝ)
      (X (.inl (.inr ()))))).compl.union hA.setOf_exists_sumElim
  have hδ := ((isSemialgebraic_eval_pos (X (.inr ()) : MvPolynomial σ₂ ℝ)).inter
    hA₃.setOf_forall_sumElim).setOf_exists_sumElim
  have hA₁ := (isSemialgebraic_eval_pos (X (.inr ()) : MvPolynomial σ₁ ℝ)).compl.union hδ
  convert hA₁.setOf_forall_sumElim using 1
  ext z
  simp only [mem_ofPred_eq, mem_union, mem_compl_iff, mem_inter_iff, ← imp_iff_not_or, eval_X]
  refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
  · obtain ⟨δ, hδ0, hb⟩ := h (ε ()) hε
    refine ⟨fun _ ↦ δ, hδ0, fun t ⟨ht0, htδ⟩ ↦ ?_⟩
    obtain ⟨w, hw⟩ := hb (t ()) ht0 htδ
    refine ⟨w, ?_⟩
    convert hw using 2
  · obtain ⟨δ, hδ0, hb⟩ := h (fun _ ↦ ε) hε
    refine ⟨δ (), hδ0, fun t ht0 htδ ↦ ?_⟩
    exact hb (fun _ ↦ t) ⟨ht0, htδ⟩

/-- **Semialgebraicity of the smooth tangent bundle** (`Fin n ⊕ Fin n → ℝ` coordinates). -/
theorem isSemialgebraic_tangentBundle (hSa : IsAnalyticSubmanifold d S) (hSs : IsSemialgebraic S) :
    IsSemialgebraic
      {z : Fin n ⊕ Fin n → ℝ |
        z ∘ Sum.inl ∈ S ∧ z ∘ Sum.inr ∈ smoothTangentSubspace S (z ∘ Sum.inl)} := by
  let σ₄ := ((((Fin n ⊕ Fin n) ⊕ Unit) ⊕ Unit) ⊕ Unit) ⊕ Fin n
  let xP : Fin n → MvPolynomial σ₄ ℝ := fun i ↦ X (.inl (.inl (.inl (.inl (.inl i)))))
  let vP : Fin n → MvPolynomial σ₄ ℝ := fun i ↦ X (.inl (.inl (.inl (.inl (.inr i)))))
  let eP : MvPolynomial σ₄ ℝ := X (.inl (.inl (.inl (.inr ()))))
  let tP : MvPolynomial σ₄ ℝ := X (.inl (.inr ()))
  let yP : Fin n → MvPolynomial σ₄ ℝ := fun i ↦ X (.inr i)
  have hA₄ := (hSs.preimage_comp (Sum.inr : Fin n → σ₄)).inter
    (isSemialgebraic_setOf_dist_eval_lt (fun i ↦ xP i + tP * vP i) yP (eP * tP))
  convert (hSs.preimage_comp Sum.inl).inter (isSemialgebraic_forall_eps_exists_delta hA₄) using 1
  ext z
  simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage]
  refine and_congr_right fun hzS ↦ ?_
  rw [mem_smoothTangentSubspace_iff_bouligand hSa hzS]
  simp only [xP, vP, eP, tP, yP, map_add, map_mul, eval_X, Sum.elim_comp_inr]
  rfl

/-- **Semialgebraicity of the smooth tangent bundle** (`Fin (n + n) → ℝ` coordinates). -/
theorem isSemialgebraic_tangentBundle_finAdd (hSa : IsAnalyticSubmanifold d S)
    (hSs : IsSemialgebraic S) :
    IsSemialgebraic
      {z : Fin (n + n) → ℝ |
        z ∘ Fin.castAdd n ∈ S ∧
          z ∘ Fin.natAdd n ∈ smoothTangentSubspace S (z ∘ Fin.castAdd n)} := by
  convert (isSemialgebraic_tangentBundle hSa hSs).preimage_comp
    (finSumFinEquiv : Fin n ⊕ Fin n ≃ Fin (n + n)) using 1
  ext z; simp [comp_def]

end AnalyticSubmanifoldTangent

/-! ### Semialgebraic dimension of analytic submanifolds and Semialgebraic Sard's Theorem -/

section SemialgebraicSard

/-- Every `d`-dimensional real-analytic submanifold `S ⊆ Fin n → ℝ` has `semialgebraicDim S = d`. -/
theorem semialgebraicDim_eq_of_isAnalyticSubmanifold {n d : ℕ} {S : Set (Fin n → ℝ)}
    (hS : IsAnalyticSubmanifold d S) :
    semialgebraicDim S = d := by
  refine le_antisymm (semialgebraicDim_le_iff.2 fun t ht htne k g hg ↦ ?_) ?_
  · obtain ⟨x₀, hx₀t⟩ := htne
    obtain ⟨e, hx₀e, he⟩ := hS.exists_isAnalyticChart x₀ (ht hx₀t)
    let W : Set t := Subtype.val ⁻¹' e.source
    have hWo : IsOpen W := e.open_source.preimage continuous_subtype_val
    have : Nonempty W := ⟨⟨⟨x₀, hx₀t⟩, hx₀e⟩⟩
    let V : Set (Fin d → ℝ) := firstCoords ℝ d n ⁻¹' e.target
    have hqV : ∀ w : W, firstCoords ℝ n d (e w.1.1) ∈ V := fun w ↦ by
      change firstCoords ℝ d n (firstCoords ℝ n d (e w.1.1)) ∈ e.target
      rw [he.firstCoords_firstCoords_apply w.2 (ht w.1.2)]; exact e.map_source w.2
    let q : W → V := fun w ↦ ⟨firstCoords ℝ n d (e w.1.1), hqV w⟩
    have hq_cont : Continuous q :=
      Continuous.subtype_mk
        ((firstCoords ℝ n d).continuous.comp
          (e.continuousOn.comp_continuous
            (continuous_subtype_val.comp continuous_subtype_val) fun w ↦ w.2)) hqV
    let r : V → Fin n → ℝ := fun u ↦ e.symm (firstCoords ℝ d n u.1)
    have hr_cont : Continuous r :=
      e.continuousOn_symm.comp_continuous
        ((firstCoords ℝ d n).continuous.comp continuous_subtype_val) fun u ↦ u.2
    have hrq : r ∘ q = Subtype.val ∘ Subtype.val :=
      funext fun w ↦ he.symm_firstCoords_firstCoords_apply w.2 (ht w.1.2)
    have hq_emb : IsEmbedding (Subtype.val ∘ q : W → Fin d → ℝ) :=
      IsEmbedding.subtypeVal.comp
        (.of_comp hq_cont hr_cont (hrq ▸ IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal))
    have hdim := (hg.comp hWo.isOpenEmbedding_subtypeVal).finrank_le_of_isEmbedding hq_emb
    simp only [finrank_fin_fun] at hdim
    exact_mod_cast hdim
  · obtain ⟨x₀, hx₀⟩ := hS.nonempty
    obtain ⟨e, hx₀e, he⟩ := hS.exists_isAnalyticChart x₀ hx₀
    let V : Set (Fin d → ℝ) := firstCoords ℝ d n ⁻¹' e.target
    have hVo : IsOpen V := e.open_target.preimage (firstCoords ℝ d n).continuous
    have hu₀V : firstCoords ℝ n d (e x₀) ∈ V := by
      change firstCoords ℝ d n (firstCoords ℝ n d (e x₀)) ∈ e.target
      rw [he.firstCoords_firstCoords_apply hx₀e hx₀]; exact e.map_source hx₀e
    have : Nonempty V := ⟨⟨firstCoords ℝ n d (e x₀), hu₀V⟩⟩
    let φ : V → Fin n → ℝ := fun u ↦ e.symm (firstCoords ℝ d n u.1)
    have hφ_src : ∀ u : V, φ u ∈ e.source := fun u ↦ e.map_target u.2
    have hφ_S : range φ ⊆ S := by
      rintro _ ⟨u, rfl⟩
      refine (he.mem_iff (hφ_src u)).2 fun i hi ↦ ?_
      rw [e.right_inv u.2]; exact firstCoords_apply_of_le u.1 hi
    let ψ : e.source → Fin d → ℝ := fun z ↦ firstCoords ℝ n d (e z.1)
    have hψ_cont : Continuous ψ := (firstCoords ℝ n d).continuous.comp e.continuousOn.domRestrict
    let φ' : V → e.source := fun u ↦ ⟨φ u, hφ_src u⟩
    have hφ'_cont : Continuous φ' :=
      Continuous.subtype_mk
        (e.continuousOn_symm.comp_continuous
          ((firstCoords ℝ d n).continuous.comp continuous_subtype_val) fun u ↦ u.2) hφ_src
    have hψφ' : ψ ∘ φ' = Subtype.val := funext fun u ↦ by
      change firstCoords ℝ n d (e (e.symm (firstCoords ℝ d n u.1))) = u.1
      rw [e.right_inv u.2, firstCoords_firstCoords_of_le hS.le]
    have hφ_emb : IsEmbedding φ :=
      IsEmbedding.subtypeVal.comp (.of_comp hφ'_cont hψ_cont (hψφ' ▸ IsEmbedding.subtypeVal))
    exact le_semialgebraicDim hφ_emb hφ_S hVo.isOpenEmbedding_subtypeVal

/-- Removing any `K ⊆ Fin p → ℝ` with `semialgebraicDim K < dN` from a `dN`-dimensional
real-analytic submanifold `N ⊆ Fin p → ℝ` leaves a subset dense in `N` (`N ⊆ closure (N \ K)`). -/
theorem subset_closure_sdiff_of_semialgebraicDim_lt {p dN : ℕ}
    {N K : Set (Fin p → ℝ)} (hNa : IsAnalyticSubmanifold dN N)
    (hK : semialgebraicDim K < (dN : WithBot ℕ∞)) :
    N ⊆ closure (N \ K) := by
  intro y hyN; rw [mem_closure_iff]; intro U hUo hyU
  by_contra hdisj; rw [not_nonempty_iff_eq_empty] at hdisj
  have hsub : N ∩ U ⊆ K := fun z ⟨hzN, hzU⟩ ↦ by
    by_contra hzK; exact eq_empty_iff_forall_notMem.1 hdisj z ⟨hzU, hzN, hzK⟩
  have hdim_eq : semialgebraicDim (N ∩ U) = (dN : WithBot ℕ∞) :=
    semialgebraicDim_eq_of_isAnalyticSubmanifold (hNa.inter hUo ⟨y, hyN, hyU⟩)
  exact (hK.not_ge (hdim_eq ▸ semialgebraicDim_mono hsub)).elim

variable {m p dM dN : ℕ} {M : Set (Fin m → ℝ)} {N : Set (Fin p → ℝ)} {f : (Fin m → ℝ) → (Fin p → ℝ)}

/-- `x : Fin m → ℝ` is a **submersion point** of `f` from `M` to `N` if `x ∈ M` and `fderiv ℝ f x`
maps `smoothTangentSubspace M x` onto `smoothTangentSubspace N (f x)`. -/
def isSubmersionPoint (M : Set (Fin m → ℝ)) (N : Set (Fin p → ℝ))
    (f : (Fin m → ℝ) → (Fin p → ℝ)) (x : Fin m → ℝ) : Prop :=
  x ∈ M ∧ ∀ w ∈ smoothTangentSubspace N (f x), ∃ v ∈ smoothTangentSubspace M x, fderiv ℝ f x v = w

/-- Definitional expansion of `Semialgebraic.isSubmersionPoint`. -/
theorem isSubmersionPoint_def (M : Set (Fin m → ℝ)) (N : Set (Fin p → ℝ))
    (f : (Fin m → ℝ) → (Fin p → ℝ)) (x : Fin m → ℝ) :
    isSubmersionPoint M N f x ↔
      x ∈ M ∧ ∀ w ∈ smoothTangentSubspace N (f x),
        ∃ v ∈ smoothTangentSubspace M x, fderiv ℝ f x v = w := by rfl

@[simp, grind =]
theorem isSubmersionPoint_iff {x : Fin m → ℝ} :
    isSubmersionPoint M N f x ↔
      x ∈ M ∧ ∀ w ∈ smoothTangentSubspace N (f x),
        ∃ v ∈ smoothTangentSubspace M x, fderiv ℝ f x v = w := by rfl

/-- When `MapsTo f M N` and `DifferentiableAt ℝ f x`, `isSubmersionPoint M N f x` holds iff
`x ∈ M` and `fderiv ℝ f x '' smoothTangentSubspace M x = smoothTangentSubspace N (f x)`. -/
theorem isSubmersionPoint_iff_image_eq {x : Fin m → ℝ} (hf_maps : MapsTo f M N)
    (hd : DifferentiableAt ℝ f x) :
    isSubmersionPoint M N f x ↔
      x ∈ M ∧ fderiv ℝ f x '' (smoothTangentSubspace M x : Set (Fin m → ℝ)) =
        (smoothTangentSubspace N (f x) : Set (Fin p → ℝ)) := by
  rw [isSubmersionPoint_iff]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ Subset.antisymm
    (image_smoothTangentSubspace_subset_of_differentiableAt hd hf_maps.image_subset) h,
    fun heq w hw ↦ by
      have hw' : w ∈ fderiv ℝ f x '' (smoothTangentSubspace M x : Set (Fin m → ℝ)) :=
        heq.symm ▸ hw
      exact hw'⟩

/-- The **critical points** of `f` from `M` to `N`: `{x ∈ M | ¬ isSubmersionPoint M N f x}`. -/
def semialgebraicCritPoints (M : Set (Fin m → ℝ)) (N : Set (Fin p → ℝ))
    (f : (Fin m → ℝ) → (Fin p → ℝ)) : Set (Fin m → ℝ) :=
  {x ∈ M | ¬ isSubmersionPoint M N f x}

/-- Definitional expansion of `Semialgebraic.semialgebraicCritPoints`. -/
theorem semialgebraicCritPoints_def (M : Set (Fin m → ℝ)) (N : Set (Fin p → ℝ))
    (f : (Fin m → ℝ) → (Fin p → ℝ)) :
    semialgebraicCritPoints M N f = {x ∈ M | ¬ isSubmersionPoint M N f x} := by rfl

@[simp, grind =]
theorem mem_semialgebraicCritPoints_iff {x : Fin m → ℝ} :
    x ∈ semialgebraicCritPoints M N f ↔ x ∈ M ∧ ¬ isSubmersionPoint M N f x := by rfl

/-- Every critical point in `semialgebraicCritPoints M N f` belongs to `M`. -/
theorem semialgebraicCritPoints_subset (M : Set (Fin m → ℝ)) (N : Set (Fin p → ℝ))
    (f : (Fin m → ℝ) → (Fin p → ℝ)) : semialgebraicCritPoints M N f ⊆ M := sep_subset _ _

/-- The **critical values** `f '' semialgebraicCritPoints M N f` in `Fin p → ℝ`. -/
def semialgebraicCritValues (M : Set (Fin m → ℝ)) (N : Set (Fin p → ℝ))
    (f : (Fin m → ℝ) → (Fin p → ℝ)) : Set (Fin p → ℝ) :=
  f '' semialgebraicCritPoints M N f

/-- Definitional expansion of `Semialgebraic.semialgebraicCritValues`. -/
theorem semialgebraicCritValues_def (M : Set (Fin m → ℝ)) (N : Set (Fin p → ℝ))
    (f : (Fin m → ℝ) → (Fin p → ℝ)) :
    semialgebraicCritValues M N f = f '' semialgebraicCritPoints M N f := by rfl

@[simp, grind =]
theorem mem_semialgebraicCritValues_iff {y : Fin p → ℝ} :
    y ∈ semialgebraicCritValues M N f ↔ ∃ x ∈ semialgebraicCritPoints M N f, f x = y := by rfl

/-- When `MapsTo f M N`, every critical value belongs to `N`. -/
theorem semialgebraicCritValues_subset (hf_maps : MapsTo f M N) :
    semialgebraicCritValues M N f ⊆ N :=
  (image_mono (semialgebraicCritPoints_subset M N f)).trans hf_maps.image_subset

/-- `y ∉ semialgebraicCritValues M N f` iff every `x ∈ M` with `f x = y` is a submersion point. -/
theorem notMem_semialgebraicCritValues_iff {y : Fin p → ℝ} :
    y ∉ semialgebraicCritValues M N f ↔ ∀ x ∈ M, f x = y → isSubmersionPoint M N f x := by
  simp only [mem_semialgebraicCritValues_iff, mem_semialgebraicCritPoints_iff]
  exact ⟨fun h x hxM hfx ↦ by_contra fun hn ↦ h ⟨x, ⟨hxM, hn⟩, hfx⟩,
    fun h ⟨x, ⟨hxM, hn⟩, hfx⟩ ↦ hn (h x hxM hfx)⟩

/-- **Intrinsic Bouligand characterization of directional derivatives along an analytic
submanifold.** Only values of `f` on `M` enter the right-hand side. -/
theorem fderiv_apply_eq_iff_bouligand {x v : Fin m → ℝ} {w : Fin p → ℝ}
    (hMa : IsAnalyticSubmanifold dM M) (hx : x ∈ M) (hd : DifferentiableAt ℝ f x)
    (hv : v ∈ smoothTangentSubspace M x) :
    fderiv ℝ f x v = w ↔
      ∀ ε > 0, ∃ δ > 0, ∀ t : ℝ, 0 < t → t < δ →
        ∃ y ∈ M, dist y (x + t • v) < ε * t ∧ dist (f y) (f x + t • w) < ε * t := by
  refine ⟨fun hfw ε hε ↦ ?_, fun hb ↦ ?_⟩
  · obtain ⟨γ, h0, hM, hγd⟩ := (mem_smoothTangentSubspace_iff_mem_curveTangentSet hMa hx).1 hv
    have hfγd : HasDerivAt (f ∘ γ) w 0 :=
      hfw ▸ HasFDerivAt.comp_hasDerivAt 0 (h0 ▸ hd.hasFDerivAt) hγd
    have hb1 : ∀ᶠ t in 𝓝 (0 : ℝ), ‖γ t - x - t • v‖ ≤ (ε / 2) * ‖t‖ := by
      simpa [h0, sub_zero, ContinuousLinearMap.smulRight_apply] using
        hγd.hasFDerivAt.isLittleO.bound (half_pos hε)
    have hb2 : ∀ᶠ t in 𝓝 (0 : ℝ), ‖f (γ t) - f x - t • w‖ ≤ (ε / 2) * ‖t‖ := by
      simpa [Function.comp_apply, h0, sub_zero, ContinuousLinearMap.smulRight_apply] using
        hfγd.hasFDerivAt.isLittleO.bound (half_pos hε)
    obtain ⟨δ, hδ, hmem⟩ := Metric.eventually_nhds_iff.1 (hM.and (hb1.and hb2))
    refine ⟨δ, hδ, fun t ht0 htδ ↦ ⟨γ t, ?_⟩⟩
    obtain ⟨hγM, h1, h2⟩ := hmem (by rwa [Real.dist_eq, sub_zero, abs_of_pos ht0])
    refine ⟨hγM, ?_, ?_⟩
    · rw [dist_eq_norm, show γ t - (x + t • v) = γ t - x - t • v by abel]
      calc ‖γ t - x - t • v‖ ≤ (ε / 2) * ‖t‖ := h1
        _ = (ε / 2) * t := by rw [Real.norm_eq_abs, abs_of_pos ht0]
        _ < ε * t := by nlinarith
    · rw [dist_eq_norm, show f (γ t) - (f x + t • w) = f (γ t) - f x - t • w by abel]
      calc ‖f (γ t) - f x - t • w‖ ≤ (ε / 2) * ‖t‖ := h2
        _ = (ε / 2) * t := by rw [Real.norm_eq_abs, abs_of_pos ht0]
        _ < ε * t := by nlinarith
  · set L := fderiv ℝ f x
    by_contra hne
    set η := ‖w - L v‖
    have hpos : 0 < η := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hne))
    have hL2 : 0 < ‖L‖ + 2 := by positivity
    set α := η / (2 * (‖v‖ + 1))
    set ε' := min 1 (η / (2 * (‖L‖ + 2)))
    have hα : 0 < α := div_pos hpos (by positivity)
    have hε' : 0 < ε' := lt_min one_pos (div_pos hpos (by positivity))
    obtain ⟨ρ, hρ, hρ_tay⟩ := Metric.eventually_nhds_iff.1 (hd.hasFDerivAt.isLittleO.bound hα)
    obtain ⟨δ, hδ, hbδ⟩ := hb ε' hε'
    set t := min (δ / 2) (ρ / (2 * (‖v‖ + 1)))
    have ht0 : 0 < t := lt_min (half_pos hδ) (div_pos hρ (by positivity))
    obtain ⟨y, _, hyd1, hyd2⟩ := hbδ t ht0 ((min_le_left _ _).trans_lt (half_lt_self hδ))
    obtain ⟨hyx_le, hyx_lt⟩ := norm_sub_le_and_lt ht0 (min_le_left _ _) hρ le_rfl hyd1
    have htay : ‖f y - f x - L (y - x)‖ ≤ (η / 2) * t :=
      (hρ_tay (by rwa [dist_eq_norm])).trans
        ((mul_le_mul_of_nonneg_left hyx_le hα.le).trans_eq (by dsimp [α]; field_simp))
    have hL_err : ‖L (y - (x + t • v))‖ ≤ ‖L‖ * (ε' * t) :=
      (L.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (dist_eq_norm y (x + t • v) ▸ hyd1.le) (norm_nonneg L))
    have htri_main : t * η ≤ ‖(f x + t • w) - f y‖ + ‖f y - f x - L (y - x)‖ +
        ‖L (y - (x + t • v))‖ := by
      have hid : t • (w - L v) = ((f x + t • w) - f y) + (f y - f x - L (y - x)) +
          L (y - (x + t • v)) := by simp only [smul_sub, map_sub, map_add, map_smul]; abel
      calc t * η = ‖t • (w - L v)‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht0]
        _ ≤ ‖((f x + t • w) - f y) + (f y - f x - L (y - x))‖ + ‖L (y - (x + t • v))‖ :=
            hid ▸ norm_add_le _ _
        _ ≤ ‖(f x + t • w) - f y‖ + ‖f y - f x - L (y - x)‖ + ‖L (y - (x + t • v))‖ :=
            add_le_add (norm_add_le _ _) le_rfl
    have hfw_err : ‖(f x + t • w) - f y‖ < ε' * t := by rwa [dist_comm, dist_eq_norm] at hyd2
    have hL_strict : (‖L‖ + 1) * ε' < η / 2 := by
      calc (‖L‖ + 1) * ε' < (‖L‖ + 2) * ε' := by nlinarith
        _ ≤ (‖L‖ + 2) * (η / (2 * (‖L‖ + 2))) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) hL2.le
        _ = η / 2 := by field_simp
    exact lt_irrefl (t * η) (by nlinarith)

private lemma isSemialgebraic_fderiv_tangentGraph (hMa : IsAnalyticSubmanifold dM M)
    (hf_sa : IsSemialgebraicOn f M) (hd : ∀ x ∈ M, DifferentiableAt ℝ f x) :
    IsSemialgebraic
      {z : (Fin m ⊕ Fin m) ⊕ Fin p → ℝ |
        (z ∘ Sum.inl ∘ Sum.inl) ∈ M ∧
        (z ∘ Sum.inl ∘ Sum.inr) ∈ smoothTangentSubspace M (z ∘ Sum.inl ∘ Sum.inl) ∧
        fderiv ℝ f (z ∘ Sum.inl ∘ Sum.inl) (z ∘ Sum.inl ∘ Sum.inr) = z ∘ Sum.inr} := by
  let σ₀ := (Fin m ⊕ Fin m) ⊕ Fin p
  let τ := (Fin m ⊕ Fin p) ⊕ Fin p
  let σ₄ := (((σ₀ ⊕ Unit) ⊕ Unit) ⊕ Unit) ⊕ τ
  let xP : Fin m → MvPolynomial σ₄ ℝ := fun i ↦ X (.inl (.inl (.inl (.inl (.inl (.inl i))))))
  let vP : Fin m → MvPolynomial σ₄ ℝ := fun i ↦ X (.inl (.inl (.inl (.inl (.inl (.inr i))))))
  let wP : Fin p → MvPolynomial σ₄ ℝ := fun j ↦ X (.inl (.inl (.inl (.inl (.inr j)))))
  let eP : MvPolynomial σ₄ ℝ := X (.inl (.inl (.inl (.inr ()))))
  let tP : MvPolynomial σ₄ ℝ := X (.inl (.inr ()))
  let yP : Fin m → MvPolynomial σ₄ ℝ := fun i ↦ X (.inr (.inl (.inl i)))
  let aP : Fin p → MvPolynomial σ₄ ℝ := fun j ↦ X (.inr (.inl (.inr j)))
  let bP : Fin p → MvPolynomial σ₄ ℝ := fun j ↦ X (.inr (.inr j))
  have hGx : IsSemialgebraic {q' : σ₄ → ℝ | (fun i ↦ eval q' (xP i)) ∈ M ∧
      f (fun i ↦ eval q' (xP i)) = fun j ↦ eval q' (aP j)} := by
    convert hf_sa.graph.preimage_eval (Sum.elim xP aP) using 1
    ext q'; rw [mem_preimage, mem_preimage_sumArrowEquivProdArrow_graphOn]; rfl
  have hGy : IsSemialgebraic {q' : σ₄ → ℝ | (fun i ↦ eval q' (yP i)) ∈ M ∧
      f (fun i ↦ eval q' (yP i)) = fun j ↦ eval q' (bP j)} := by
    convert hf_sa.graph.preimage_eval (Sum.elim yP bP) using 1
    ext q'; rw [mem_preimage, mem_preimage_sumArrowEquivProdArrow_graphOn]; rfl
  have hD1 := isSemialgebraic_setOf_dist_eval_lt yP (fun i ↦ xP i + tP * vP i) (eP * tP)
  have hD2 := isSemialgebraic_setOf_dist_eval_lt bP (fun j ↦ aP j + tP * wP j) (eP * tP)
  have hA₄ := (hGx.inter hGy).inter (hD1.inter hD2)
  have hTM := (isSemialgebraic_tangentBundle hMa hf_sa.isSemialgebraic).preimage_comp
    (Sum.inl : Fin m ⊕ Fin m → σ₀)
  have hmem_A₄ (z : σ₀ → ℝ) (ε δ t : ℝ) (yab : τ → ℝ) :
      Sum.elim (Sum.elim (Sum.elim (Sum.elim z (fun _ ↦ ε)) (fun _ ↦ δ)) (fun _ ↦ t)) yab ∈
          (({q' : σ₄ → ℝ | (fun i ↦ eval q' (xP i)) ∈ M ∧
              f (fun i ↦ eval q' (xP i)) = fun j ↦ eval q' (aP j)} ∩
            {q' : σ₄ → ℝ | (fun i ↦ eval q' (yP i)) ∈ M ∧
              f (fun i ↦ eval q' (yP i)) = fun j ↦ eval q' (bP j)}) ∩
          ({q' : σ₄ → ℝ | dist (fun i ↦ eval q' (yP i))
              (fun i ↦ eval q' (xP i + tP * vP i)) < eval q' (eP * tP)} ∩
            {q' : σ₄ → ℝ | dist (fun j ↦ eval q' (bP j))
              (fun j ↦ eval q' (aP j + tP * wP j)) < eval q' (eP * tP)})) ↔
        ((z ∘ Sum.inl ∘ Sum.inl ∈ M ∧ f (z ∘ Sum.inl ∘ Sum.inl) = yab ∘ Sum.inl ∘ Sum.inr) ∧
          (yab ∘ Sum.inl ∘ Sum.inl ∈ M ∧ f (yab ∘ Sum.inl ∘ Sum.inl) = yab ∘ Sum.inr)) ∧
        (dist (yab ∘ Sum.inl ∘ Sum.inl)
            ((z ∘ Sum.inl ∘ Sum.inl) + t • (z ∘ Sum.inl ∘ Sum.inr)) < ε * t ∧
          dist (yab ∘ Sum.inr) ((yab ∘ Sum.inl ∘ Sum.inr) + t • (z ∘ Sum.inr)) < ε * t) := by
    set q : σ₄ → ℝ :=
      Sum.elim (Sum.elim (Sum.elim (Sum.elim z (fun _ ↦ ε)) (fun _ ↦ δ)) (fun _ ↦ t)) yab
    change (((fun i ↦ eval q (xP i)) ∈ M ∧ f (fun i ↦ eval q (xP i)) = fun j ↦ eval q (aP j)) ∧
        ((fun i ↦ eval q (yP i)) ∈ M ∧ f (fun i ↦ eval q (yP i)) = fun j ↦ eval q (bP j))) ∧
      (dist (fun i ↦ eval q (yP i)) (fun i ↦ eval q (xP i + tP * vP i)) < eval q (eP * tP) ∧
        dist (fun j ↦ eval q (bP j)) (fun j ↦ eval q (aP j + tP * wP j)) < eval q (eP * tP)) ↔ _
    have hqx : (fun i ↦ eval q (xP i)) = z ∘ Sum.inl ∘ Sum.inl := by ext i; simp [q, xP]
    have hqy : (fun i ↦ eval q (yP i)) = yab ∘ Sum.inl ∘ Sum.inl := by ext i; simp [q, yP]
    have hqa : (fun j ↦ eval q (aP j)) = yab ∘ Sum.inl ∘ Sum.inr := by ext j; simp [q, aP]
    have hqb : (fun j ↦ eval q (bP j)) = yab ∘ Sum.inr := by ext j; simp [q, bP]
    have hqv : (fun i ↦ eval q (xP i + tP * vP i)) =
        (z ∘ Sum.inl ∘ Sum.inl) + t • (z ∘ Sum.inl ∘ Sum.inr) := by ext i; simp [q, xP, tP, vP]
    have hqw : (fun j ↦ eval q (aP j + tP * wP j)) =
        (yab ∘ Sum.inl ∘ Sum.inr) + t • (z ∘ Sum.inr) := by ext j; simp [q, aP, tP, wP]
    have hqe : eval q (eP * tP) = ε * t := by simp [q, eP, tP]
    rw [hqx, hqy, hqa, hqb, hqv, hqw, hqe]
  convert hTM.inter (isSemialgebraic_forall_eps_exists_delta hA₄) using 1
  ext z
  simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, comp_assoc]
  refine ⟨fun ⟨hzM, hzv, hfw⟩ ↦ ⟨⟨hzM, hzv⟩, ?_⟩, fun ⟨⟨hzM, hzv⟩, hb⟩ ↦ ⟨hzM, hzv, ?_⟩⟩
  · have hb := (fderiv_apply_eq_iff_bouligand hMa hzM (hd _ hzM) hzv).1 hfw
    intro ε hε
    obtain ⟨δ, hδ0, hδb⟩ := hb ε hε
    refine ⟨δ, hδ0, fun t ht0 htδ ↦ ?_⟩
    obtain ⟨y, hyM, hy1, hy2⟩ := hδb t ht0 htδ
    refine ⟨Sum.elim (Sum.elim y (f (z ∘ Sum.inl ∘ Sum.inl))) (f y), (hmem_A₄ z ε δ t _).2 ?_⟩
    exact ⟨⟨⟨hzM, rfl⟩, ⟨hyM, rfl⟩⟩, hy1, hy2⟩
  · refine (fderiv_apply_eq_iff_bouligand hMa hzM (hd _ hzM) hzv).2 fun ε hε ↦ ?_
    obtain ⟨δ, hδ0, hδb⟩ := hb ε hε
    refine ⟨δ, hδ0, fun t ht0 htδ ↦ ?_⟩
    obtain ⟨yab, hyab⟩ := hδb t ht0 htδ
    obtain ⟨⟨⟨_, hfa⟩, ⟨hyM, hfb⟩⟩, hy1, hy2⟩ := (hmem_A₄ z ε δ t yab).1 hyab
    exact ⟨yab ∘ Sum.inl ∘ Sum.inl, hyM, hy1, by rwa [hfb, hfa]⟩

/-- **Semialgebraicity of the critical point locus.** -/
theorem isSemialgebraic_semialgebraicCritPoints
    (hMa : IsAnalyticSubmanifold dM M) (hNa : IsAnalyticSubmanifold dN N)
    (hNs : IsSemialgebraic N) (hf_maps : MapsTo f M N)
    (hf_sa : IsSemialgebraicOn f M) (hd : ∀ x ∈ M, DifferentiableAt ℝ f x) :
    IsSemialgebraic (semialgebraicCritPoints M N f) := by
  have hD := isSemialgebraic_fderiv_tangentGraph hMa hf_sa hd
  have hTN := isSemialgebraic_tangentBundle hNa hNs
  let κN : Fin m ⊕ Fin p → (Fin m ⊕ Fin p) ⊕ Fin p := Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr
  let ρN : Fin p ⊕ Fin p → (Fin m ⊕ Fin p) ⊕ Fin p := Sum.elim Sum.inr (Sum.inl ∘ Sum.inr)
  have hWN : IsSemialgebraic {u : Fin m ⊕ Fin p → ℝ |
      ∃ yN : Fin p → ℝ, u ∘ Sum.inl ∈ M ∧ f (u ∘ Sum.inl) = yN ∧
        yN ∈ N ∧ u ∘ Sum.inr ∈ smoothTangentSubspace N yN} := by
    convert ((hf_sa.graph.preimage_comp κN).inter (hTN.preimage_comp ρN)).setOf_exists_sumElim
      using 1
    ext u
    simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_graphOn,
      κN, ρN, Sum.comp_elim, ← comp_assoc, Sum.elim_comp_inl, Sum.elim_comp_inr]
    tauto
  let ρM : (Fin m ⊕ Fin m) ⊕ Fin p → (Fin m ⊕ Fin p) ⊕ Fin m :=
    Sum.elim (Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr) (Sum.inl ∘ Sum.inr)
  have hWM : IsSemialgebraic {u : Fin m ⊕ Fin p → ℝ |
      ∃ v : Fin m → ℝ, u ∘ Sum.inl ∈ M ∧ v ∈ smoothTangentSubspace M (u ∘ Sum.inl) ∧
        fderiv ℝ f (u ∘ Sum.inl) v = u ∘ Sum.inr} := by
    convert (hD.preimage_comp ρM).setOf_exists_sumElim using 1
    ext u; simp only [mem_ofPred_eq, mem_preimage, ρM, Sum.comp_elim, ← comp_assoc,
      Sum.elim_comp_inl, Sum.elim_comp_inr]
  have hSubm : IsSemialgebraic {x : Fin m → ℝ | isSubmersionPoint M N f x} := by
    convert hf_sa.isSemialgebraic.inter (hWN.compl.union hWM).setOf_forall_sumElim using 1
    ext x
    simp only [isSubmersionPoint_iff, mem_inter_iff, mem_ofPred_eq, mem_union, mem_compl_iff,
      Sum.elim_comp_inl, Sum.elim_comp_inr, ← imp_iff_not_or]
    refine and_congr_right fun hxM ↦ forall_congr' fun w ↦ ?_
    have hexN : (∃ yN, x ∈ M ∧ f x = yN ∧ yN ∈ N ∧ w ∈ smoothTangentSubspace N yN) ↔
        w ∈ smoothTangentSubspace N (f x) :=
      ⟨fun ⟨_, _, hfx, _, hw⟩ ↦ hfx ▸ hw, fun hw ↦ ⟨f x, hxM, rfl, hf_maps hxM, hw⟩⟩
    have hexM : (∃ v, x ∈ M ∧ v ∈ smoothTangentSubspace M x ∧ fderiv ℝ f x v = w) ↔
        ∃ v ∈ smoothTangentSubspace M x, fderiv ℝ f x v = w := by simp [hxM]
    rw [hexN, hexM]
  exact hf_sa.isSemialgebraic.sdiff hSubm

/-- **Semialgebraicity of the critical value locus.** -/
theorem isSemialgebraic_semialgebraicCritValues
    (hMa : IsAnalyticSubmanifold dM M) (hNa : IsAnalyticSubmanifold dN N)
    (hNs : IsSemialgebraic N) (hf_maps : MapsTo f M N)
    (hf_sa : IsSemialgebraicOn f M) (hd : ∀ x ∈ M, DifferentiableAt ℝ f x) :
    IsSemialgebraic (semialgebraicCritValues M N f) :=
  (hf_sa.mono (isSemialgebraic_semialgebraicCritPoints hMa hNa hNs hf_maps hf_sa hd)
    (semialgebraicCritPoints_subset M N f)).isSemialgebraic_image

private lemma chart_not_surjective_of_critPoint
    {eM : OpenPartialHomeomorph (Fin m → ℝ) (Fin m → ℝ)}
    {eN : OpenPartialHomeomorph (Fin p → ℝ) (Fin p → ℝ)} {x : Fin m → ℝ}
    (heM : IsAnalyticChart dM M eM) (heN : IsAnalyticChart dN N eN)
    (hf_maps : MapsTo f M N) (hd : DifferentiableAt ℝ f x)
    (hx_crit : x ∈ semialgebraicCritPoints M N f) (hx_eM : x ∈ eM.source)
    (hfx_eN : f x ∈ eN.source) :
    ¬ Surjective (fderiv ℝ
        (fun u : Fin dM → ℝ ↦ firstCoords ℝ p dN (eN (f (eM.symm (firstCoords ℝ dM m u)))))
        (firstCoords ℝ m dM (eM x))) := by
  intro hsurj
  obtain ⟨hxM, hnot_subm⟩ := hx_crit
  apply hnot_subm
  refine ⟨hxM, fun w hw ↦ ?_⟩
  set u₀ := firstCoords ℝ m dM (eM x)
  set φM : (Fin dM → ℝ) → Fin m → ℝ := fun u ↦ eM.symm (firstCoords ℝ dM m u)
  have hφM_x : φM u₀ = x := heM.symm_firstCoords_firstCoords_apply hx_eM hxM
  have hφM_diff : DifferentiableAt ℝ φM u₀ :=
    (heM.analyticAt_symm_firstCoords hx_eM hxM).differentiableAt
  have heN_diff : DifferentiableAt ℝ eN (f x) :=
    (heN.analyticOnNhd (f x) hfx_eN).differentiableAt
  obtain ⟨AN, hAN⟩ := eN.exists_hasFDerivAt_of_chart hfx_eN heN_diff
    (heN.analyticOnNhd_symm (eN (f x)) (eN.map_source hfx_eN)).differentiableAt
  obtain ⟨ξ, hξ⟩ := hsurj (firstCoords ℝ p dN (fderiv ℝ eN (f x) w))
  set v := fderiv ℝ φM u₀ ξ
  have hvM : v ∈ smoothTangentSubspace M x :=
    subset_smoothTangentSubspace M x
      ((curveTangentSet_eq_range_of_isAnalyticChart heM hx_eM hxM).symm ▸ mem_range_self ξ)
  refine ⟨v, hvM, ?_⟩
  have hfd1 : HasFDerivAt φM (fderiv ℝ φM u₀) u₀ := hφM_diff.hasFDerivAt
  have hfd2 : HasFDerivAt f (fderiv ℝ f x) (φM u₀) := hφM_x.symm ▸ hd.hasFDerivAt
  have hfd3 : HasFDerivAt eN (fderiv ℝ eN (f x)) (f (φM u₀)) :=
    (congrArg f hφM_x).symm ▸ heN_diff.hasFDerivAt
  have hchain : fderiv ℝ (fun u ↦ firstCoords ℝ p dN (eN (f (φM u)))) u₀ =
      (firstCoords ℝ p dN).comp
        ((fderiv ℝ eN (f x)).comp ((fderiv ℝ f x).comp (fderiv ℝ φM u₀))) :=
    ((firstCoords ℝ p dN).hasFDerivAt.comp u₀ (hfd3.comp u₀ (hfd2.comp u₀ hfd1))).fderiv
  have hfvN : fderiv ℝ f x v ∈ smoothTangentSubspace N (f x) :=
    image_smoothTangentSubspace_subset_of_differentiableAt hd hf_maps.image_subset ⟨v, hvM, rfl⟩
  have hfxN : f x ∈ N := hf_maps hxM
  have h1 : ∀ i : Fin p, dN ≤ i.val → fderiv ℝ eN (f x) (fderiv ℝ f x v) i = 0 :=
    (heN.mem_submanifoldTangentSpace_iff hfx_eN hfxN).1
      (smoothTangentSubspace_eq_submanifoldTangentSpace_of_isAnalyticChart heN hfx_eN hfxN ▸ hfvN)
  have h2 : ∀ i : Fin p, dN ≤ i.val → fderiv ℝ eN (f x) w i = 0 :=
    (heN.mem_submanifoldTangentSpace_iff hfx_eN hfxN).1
      (smoothTangentSubspace_eq_submanifoldTangentSpace_of_isAnalyticChart heN hfx_eN hfxN ▸ hw)
  have hfirst : firstCoords ℝ p dN (fderiv ℝ eN (f x) (fderiv ℝ f x v)) =
      firstCoords ℝ p dN (fderiv ℝ eN (f x) w) := by
    have hξ' : (fderiv ℝ (fun u ↦ firstCoords ℝ p dN (eN (f (φM u)))) u₀) ξ =
        firstCoords ℝ p dN (fderiv ℝ eN (f x) w) := hξ
    rw [hchain] at hξ'; exact hξ'
  have heq_eN : fderiv ℝ eN (f x) (fderiv ℝ f x v) = fderiv ℝ eN (f x) w := by
    rw [← firstCoords_firstCoords_of_forall h1, hfirst, firstCoords_firstCoords_of_forall h2]
  rw [hAN.fderiv] at heq_eN
  exact AN.injective heq_eN

/-- **Semialgebraic Sard's Theorem — strict critical-value dimension bound.** Let
`M ⊆ Fin m → ℝ` (`dM`-dimensional) and `N ⊆ Fin p → ℝ` (`dN`-dimensional) be semialgebraic
real-analytic submanifolds, and let `f` map `M` into `N`, be semialgebraic on `M`, and be `C^k` at
every point of `M` with `k ≥ dM - dN + 1`. Then
`TauCeti.semialgebraicDim (semialgebraicCritValues M N f) < dN`. -/
theorem semialgebraicDim_semialgebraicCritValues_lt {k : ℕ∞ω}
    (hMa : IsAnalyticSubmanifold dM M) (hNa : IsAnalyticSubmanifold dN N)
    (hNs : IsSemialgebraic N) (hf_maps : MapsTo f M N) (hf_sa : IsSemialgebraicOn f M)
    (hf_smooth : ∀ x ∈ M, ContDiffAt ℝ k f x) (hk : ((dM - dN + 1 : ℕ) : ℕ∞ω) ≤ k) :
    semialgebraicDim (semialgebraicCritValues M N f) < (dN : WithBot ℕ∞) := by
  have hk0 : k ≠ 0 := fun h0 ↦ by simp [h0] at hk
  have hd : ∀ x ∈ M, DifferentiableAt ℝ f x := fun x hx ↦ (hf_smooth x hx).differentiableAt hk0
  set C := semialgebraicCritPoints M N f
  set V := semialgebraicCritValues M N f
  have _ : IsSemialgebraic V :=
    isSemialgebraic_semialgebraicCritValues hMa hNa hNs hf_maps hf_sa hd
  have hVN : V ⊆ N := semialgebraicCritValues_subset hf_maps
  have hle : semialgebraicDim V ≤ (dN : WithBot ℕ∞) :=
    semialgebraicDim_eq_of_isAnalyticSubmanifold hNa ▸ semialgebraicDim_mono hVN
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hVne : V.Nonempty := nonempty_iff_ne_empty.2 fun h0 ↦ by simp [h0] at heq
  obtain ⟨T, hTV, _, hTne, d', hd', g, hg⟩ := exists_isOpenEmbedding_semialgebraicDim_eq hVne
  obtain rfl : d' = dN := by exact_mod_cast hd'.symm.trans heq
  obtain ⟨y₀, hy₀T⟩ := hTne
  obtain ⟨eN, hy₀_eN, heN⟩ := hNa.exists_isAnalyticChart y₀ (hVN (hTV hy₀T))
  let T₀ : Set T := Subtype.val ⁻¹' eN.source
  have hT₀_open : IsOpen T₀ := eN.open_source.preimage continuous_subtype_val
  have : Nonempty T₀ := ⟨⟨⟨y₀, hy₀T⟩, hy₀_eN⟩⟩
  let hg₀ : IsOpenEmbedding (g ∘ Subtype.val : T₀ → Fin d' → ℝ) :=
    hg.comp hT₀_open.isOpenEmbedding_subtypeVal
  let O : Set (Fin d' → ℝ) := range (g ∘ Subtype.val : T₀ → Fin d' → ℝ)
  have hO_open : IsOpen O := hg₀.isOpen_range
  let ψ : T₀ → Fin d' → ℝ := fun z ↦ firstCoords ℝ p d' (eN z.1.1)
  have hψ_cont : Continuous ψ :=
    (firstCoords ℝ p d').continuous.comp
      (eN.continuousOn.comp_continuous (continuous_subtype_val.comp continuous_subtype_val)
        fun z ↦ z.2)
  have hψ_inj : Injective ψ := fun z₁ z₂ hz ↦ by
    have h1 := heN.symm_firstCoords_firstCoords_apply z₁.2 (hVN (hTV z₁.1.2))
    have h2 := heN.symm_firstCoords_firstCoords_apply z₂.2 (hVN (hTV z₂.1.2))
    have h3 := congrArg (fun u ↦ eN.symm (firstCoords ℝ d' p u)) hz
    exact Subtype.ext (Subtype.ext (h1.symm.trans (h3.trans h2)))
  classical
  let h : (Fin d' → ℝ) → (Fin d' → ℝ) :=
    fun w ↦ if hw : w ∈ O then ψ (hg₀.isEmbedding.toHomeomorph.symm ⟨w, hw⟩) else 0
  have hh_eq : ∀ z : T₀, h (g z.1) = ψ z := fun z ↦ by
    have hw : g z.1 ∈ O := ⟨z, rfl⟩
    have hsymm : hg₀.isEmbedding.toHomeomorph.symm ⟨g z.1, hw⟩ = z :=
      hg₀.isEmbedding.toHomeomorph.symm_apply_eq.2 rfl
    simp [h, hw, hsymm]
  have hh_cont : ContinuousOn h O := by
    rw [continuousOn_iff_continuous_domRestrict]
    convert hψ_cont.comp hg₀.isEmbedding.toHomeomorph.symm.continuous using 1
    ext ⟨w, hw⟩; simp [h, hw]
  have hh_inj : InjOn h O := by
    rintro _ ⟨z₁, rfl⟩ _ ⟨z₂, rfl⟩ h12
    change h (g z₁.1) = h (g z₂.1) at h12
    rw [hh_eq z₁, hh_eq z₂] at h12
    exact congrArg (g ∘ Subtype.val) (hψ_inj h12)
  have hImg_open : IsOpen (h '' O) :=
    hO_open.image_of_continuousOn_of_injOn (E := Fin d' → ℝ) (F := Fin d' → ℝ) hh_cont hh_inj rfl
  have hImg_pos : (addHaar : Measure (Fin d' → ℝ)) (h '' O) ≠ 0 :=
    hImg_open.measure_ne_zero addHaar ((range_nonempty _).image h)
  let C' : Set (Fin m → ℝ) := C ∩ f ⁻¹' eN.source
  have hImg_sub : h '' O ⊆ (fun x ↦ firstCoords ℝ p d' (eN (f x))) '' C' := by
    rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩
    change h (g z.1) ∈ _; rw [hh_eq z]
    obtain ⟨x, hxC, hfx⟩ := hTV z.1.2
    exact ⟨x, ⟨hxC, show f x ∈ eN.source by rw [hfx]; exact z.2⟩, by simp [ψ, hfx]⟩
  have hNull : (addHaar : Measure (Fin d' → ℝ))
      ((fun x ↦ firstCoords ℝ p d' (eN (f x))) '' C') = 0 := by
    refine measure_image_null_of_locally_null (HereditarilyLindelofSpace.isLindelof C')
      fun x₀ hx₀ ↦ ?_
    obtain ⟨eM, hx₀_eM, heM⟩ := hMa.exists_isAnalyticChart x₀ hx₀.1.1
    refine ⟨C' ∩ eM.source, inter_mem_nhdsWithin _ (eM.open_source.mem_nhds hx₀_eM), ?_⟩
    let F : (Fin dM → ℝ) → (Fin d' → ℝ) :=
      fun u ↦ firstCoords ℝ p d' (eN (f (eM.symm (firstCoords ℝ dM m u))))
    let UM : Set (Fin dM → ℝ) := (fun x ↦ firstCoords ℝ m dM (eM x)) '' (C' ∩ eM.source)
    have hF_smooth : ∀ u ∈ UM, ContDiffAt ℝ k F u := by
      rintro _ ⟨x, ⟨⟨hxC, hfx_eN⟩, hx_eM⟩, rfl⟩
      set u := firstCoords ℝ m dM (eM x)
      have hφx : eM.symm (firstCoords ℝ dM m u) = x :=
        heM.symm_firstCoords_firstCoords_apply hx_eM hxC.1
      have h1 := (heM.analyticAt_symm_firstCoords hx_eM hxC.1).contDiffAt (n := k)
      have h2 : ContDiffAt ℝ k f (eM.symm (firstCoords ℝ dM m u)) :=
        hφx.symm ▸ hf_smooth x hxC.1
      have h3 : ContDiffAt ℝ k eN (f (eM.symm (firstCoords ℝ dM m u))) :=
        (congrArg f hφx).symm ▸ (heN.analyticOnNhd (f x) hfx_eN).contDiffAt
      exact (firstCoords ℝ p d').contDiff.contDiffAt.comp u (h3.comp u (h2.comp u h1))
    have hF_crit : (fun x ↦ firstCoords ℝ p d' (eN (f x))) '' (C' ∩ eM.source) ⊆
        F '' (UM ∩ {u | ¬ Surjective (fderiv ℝ F u)}) := by
      rintro _ ⟨x, hx, rfl⟩
      refine ⟨firstCoords ℝ m dM (eM x), ⟨⟨x, hx, rfl⟩,
        chart_not_surjective_of_critPoint heM heN hf_maps (hd x hx.1.1.1) hx.1.1 hx.2 hx.1.2⟩, ?_⟩
      simp [F, heM.symm_firstCoords_firstCoords_apply hx.2 hx.1.1.1]
    exact measure_mono_null hF_crit
      (addHaar_image_criticalPoints_eq_zero addHaar hF_smooth
        (by simpa only [finrank_fin_fun] using hk))
  exact hImg_pos (measure_mono_null hImg_sub hNull)

/-- Ambient-open `ContDiffOn` specialization of
`Semialgebraic.semialgebraicDim_semialgebraicCritValues_lt`. -/
theorem semialgebraicDim_semialgebraicCritValues_lt_of_contDiffOn {k : ℕ∞ω} {U : Set (Fin m → ℝ)}
    (hMa : IsAnalyticSubmanifold dM M) (hNa : IsAnalyticSubmanifold dN N)
    (hNs : IsSemialgebraic N) (hf_maps : MapsTo f M N) (hf_sa : IsSemialgebraicOn f M)
    (hUo : IsOpen U) (hMU : M ⊆ U) (hf_smooth : ContDiffOn ℝ k f U)
    (hk : ((dM - dN + 1 : ℕ) : ℕ∞ω) ≤ k) :
    semialgebraicDim (semialgebraicCritValues M N f) < (dN : WithBot ℕ∞) :=
  semialgebraicDim_semialgebraicCritValues_lt hMa hNa hNs hf_maps hf_sa
    (fun _ hx ↦ hf_smooth.contDiffAt (hUo.mem_nhds (hMU hx))) hk

/-- **Semialgebraic Sard's Theorem — open dense semialgebraic locus of regular values.** Under the
hypotheses of `Semialgebraic.semialgebraicDim_semialgebraicCritValues_lt`,
`N₀ := N \ closure (semialgebraicCritValues M N f)` is semialgebraic, is a nonempty relatively open
`dN`-dimensional analytic submanifold of `N`, is dense in `N` (`N ⊆ closure N₀`) with
`semialgebraicDim (N \ N₀) < dN`, and every `y ∈ N₀` is a regular value of `f`. -/
theorem exists_open_dense_semialgebraic_regularValues {k : ℕ∞ω}
    (hMa : IsAnalyticSubmanifold dM M) (hNa : IsAnalyticSubmanifold dN N)
    (hNs : IsSemialgebraic N) (hf_maps : MapsTo f M N) (hf_sa : IsSemialgebraicOn f M)
    (hf_smooth : ∀ x ∈ M, ContDiffAt ℝ k f x) (hk : ((dM - dN + 1 : ℕ) : ℕ∞ω) ≤ k) :
    let N₀ := N \ closure (semialgebraicCritValues M N f)
    IsSemialgebraic N₀ ∧ N₀ ⊆ N ∧ IsOpen (Subtype.val ⁻¹' N₀ : Set N) ∧
      IsAnalyticSubmanifold dN N₀ ∧ N ⊆ closure N₀ ∧
      semialgebraicDim (N \ N₀) < (dN : WithBot ℕ∞) ∧
      ∀ y ∈ N₀, ∀ x ∈ M, f x = y →
        isSubmersionPoint M N f x ∧
          fderiv ℝ f x '' (smoothTangentSubspace M x : Set (Fin m → ℝ)) =
            (smoothTangentSubspace N y : Set (Fin p → ℝ)) := by
  intro N₀
  have hk0 : k ≠ 0 := fun h0 ↦ by simp [h0] at hk
  have hd : ∀ x ∈ M, DifferentiableAt ℝ f x := fun x hx ↦ (hf_smooth x hx).differentiableAt hk0
  set V := semialgebraicCritValues M N f
  have hVs : IsSemialgebraic V :=
    isSemialgebraic_semialgebraicCritValues hMa hNa hNs hf_maps hf_sa hd
  have hVdim : semialgebraicDim (closure V) < (dN : WithBot ℕ∞) := by
    rw [hVs.semialgebraicDim_closure]
    exact semialgebraicDim_semialgebraicCritValues_lt hMa hNa hNs hf_maps hf_sa hf_smooth hk
  have hN₀s : IsSemialgebraic N₀ := hNs.sdiff hVs.closure
  have hN₀_open : IsOpen (Subtype.val ⁻¹' N₀ : Set N) := by
    have heq : (Subtype.val ⁻¹' N₀ : Set N) = Subtype.val ⁻¹' (closure V)ᶜ := by
      ext ⟨y, hyN⟩; change y ∈ N ∧ y ∉ closure V ↔ y ∉ closure V; simp [hyN]
    rw [heq]; exact isClosed_closure.isOpen_compl.preimage continuous_subtype_val
  have hdense : N ⊆ closure N₀ :=
    subset_closure_sdiff_of_semialgebraicDim_lt hNa hVdim
  have hcomp_dim : semialgebraicDim (N \ N₀) < (dN : WithBot ℕ∞) :=
    (semialgebraicDim_mono fun y (hy : y ∈ N \ N₀) ↦ by
      by_contra hycl; exact hy.2 ⟨hy.1, hycl⟩).trans_lt hVdim
  have hN₀_ne : N₀.Nonempty := by
    obtain ⟨y, hyN⟩ := hNa.nonempty
    exact closure_nonempty_iff.1 ⟨y, hdense hyN⟩
  refine ⟨hN₀s, sdiff_subset, hN₀_open, hNa.of_isOpen_preimage_val sdiff_subset hN₀_open hN₀_ne,
    hdense, hcomp_dim, fun y hyN₀ x hxM hfx ↦ ?_⟩
  have hyV : y ∉ V := fun h ↦ hyN₀.2 (subset_closure h)
  have hsubm : isSubmersionPoint M N f x := notMem_semialgebraicCritValues_iff.1 hyV x hxM hfx
  exact ⟨hsubm, hfx ▸ ((isSubmersionPoint_iff_image_eq hf_maps (hd x hxM)).1 hsubm).2⟩

/-- Ambient-open `ContDiffOn` specialization of
`Semialgebraic.exists_open_dense_semialgebraic_regularValues`. -/
theorem exists_open_dense_semialgebraic_regularValues_of_contDiffOn {k : ℕ∞ω} {U : Set (Fin m → ℝ)}
    (hMa : IsAnalyticSubmanifold dM M) (hNa : IsAnalyticSubmanifold dN N)
    (hNs : IsSemialgebraic N) (hf_maps : MapsTo f M N) (hf_sa : IsSemialgebraicOn f M)
    (hUo : IsOpen U) (hMU : M ⊆ U) (hf_smooth : ContDiffOn ℝ k f U)
    (hk : ((dM - dN + 1 : ℕ) : ℕ∞ω) ≤ k) :
    let N₀ := N \ closure (semialgebraicCritValues M N f)
    IsSemialgebraic N₀ ∧ N₀ ⊆ N ∧ IsOpen (Subtype.val ⁻¹' N₀ : Set N) ∧
      IsAnalyticSubmanifold dN N₀ ∧ N ⊆ closure N₀ ∧
      semialgebraicDim (N \ N₀) < (dN : WithBot ℕ∞) ∧
      ∀ y ∈ N₀, ∀ x ∈ M, f x = y →
        isSubmersionPoint M N f x ∧
          fderiv ℝ f x '' (smoothTangentSubspace M x : Set (Fin m → ℝ)) =
            (smoothTangentSubspace N y : Set (Fin p → ℝ)) :=
  exists_open_dense_semialgebraic_regularValues hMa hNa hNs hf_maps hf_sa
    (fun _ hx ↦ hf_smooth.contDiffAt (hUo.mem_nhds (hMU hx))) hk

/-- **Concrete benchmark witness**: for `f : (Fin 1 → ℝ) → (Fin 1 → ℝ)`, `f x = fun _ ↦ (x 0) ^ 2`
on `univ`, both `semialgebraicCritPoints univ univ f` and `semialgebraicCritValues univ univ f`
equal `{0}` of dimension `0 < 1`. -/
theorem semialgebraicCritValues_sq_fin_one :
    let f : (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun x _ ↦ (x 0) ^ 2
    semialgebraicCritPoints univ univ f = {0} ∧
      semialgebraicCritValues univ univ f = {0} ∧
      semialgebraicDim (semialgebraicCritValues univ univ f) = 0 := by
  intro f
  have hdf (x : Fin 1 → ℝ) : HasFDerivAt f
      (ContinuousLinearMap.pi fun _ : Fin 1 ↦
        (2 * x 0) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0) x := by
    refine hasFDerivAt_pi.2 fun _ ↦ ?_
    have p0 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).hasFDerivAt (x := x)
    have hmul : HasFDerivAt (fun y : Fin 1 → ℝ ↦ y 0 * y 0)
        ((x 0) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0 +
          (x 0) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0) x := p0.mul p0
    convert hmul using 1
    · ext y; exact sq (y 0)
    · ext v; simp [two_mul, add_mul]
  have hcp : semialgebraicCritPoints univ univ f = {0} := by
    ext x
    simp only [mem_semialgebraicCritPoints_iff, mem_univ, true_and, isSubmersionPoint_iff,
      smoothTangentSubspace_univ, Submodule.mem_top, forall_true_left, not_forall, not_exists,
      mem_singleton_iff, (hdf x).fderiv]
    refine ⟨fun ⟨w, hw⟩ ↦ ?_, fun hx0 ↦ ⟨1, fun v hv ↦ ?_⟩⟩
    · ext i; fin_cases i
      by_contra hne
      have hx0 : x 0 ≠ 0 := by simpa using hne
      exact hw (fun _ ↦ w 0 / (2 * x 0)) (by ext j; fin_cases j; simp; field_simp)
    · subst hx0; have := congrFun hv 0; simp at this
  have hcv : semialgebraicCritValues univ univ f = {0} := by
    rw [semialgebraicCritValues_def, hcp, image_singleton]
    congr 1; ext i; fin_cases i; simp [f]
  exact ⟨hcp, hcv, hcv.symm ▸ semialgebraicDim_singleton 0⟩

end SemialgebraicSard

end Semialgebraic
