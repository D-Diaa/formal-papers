module

public import PaperLib.Geometry.Convex.SupportFunction
public import PaperLib.Geometry.SpaceForm.Quermassintegral.Defs
public import PaperLib.Analysis.FourierRestriction.LevelHypersurface

import PaperLib.NumberTheory.IntegralLattice.LatticePointDiscrepancy.QuadraticPhase
import PaperLib.NumberTheory.IntegralLattice.LatticePointDiscrepancy.SmoothConvexSupport
import PaperLib.Analysis.FourierRestriction.StationaryPhase
import PaperLib.Analysis.FourierRestriction.SurfaceFourier
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.Analysis.Calculus.Gradient

/-!
# Tilted Local Boundary Graphs and Support-Point Uniqueness in Dimension Three

For a compact convex body $K \subset \mathbb{R}^3$ whose boundary $\partial K$ is smooth
($C^\infty$) with strictly positive principal curvatures everywhere, this module establishes the
outward normal and Gaussian curvature formula along any tilted local boundary graph, uniqueness of
boundary support points, and local strongly concave boundary-graph cylinders equipped with uniform
two-dimensional Morse stationary-phase expansions.

## Main results

- `PaperLib.LatticePointDiscrepancy.gaussCurvature_eq_det_hessian_div_one_add_norm_sq`: outward unit
  normal and Gaussian curvature $\kappa_1 \kappa_2 = \det(-\nabla^2\phi) / (1 + \|\nabla\phi\|^2)^2$
  along any tilted local boundary graph of a smooth positively curved domain in $\mathbb{R}^3$.
- `PaperLib.LatticePointDiscrepancy.unique_support_point_of_strictConvex`: uniqueness of boundary
  support points for smooth positively curved convex bodies in $\mathbb{R}^3$.
- `PaperLib.LatticePointDiscrepancy.exists_local_convex_boundary_graph`,
  `PaperLib.LatticePointDiscrepancy.chart_critical_point_identities`: local strongly concave
  boundary-graph cylinder extraction and critical-point curvature/support-point identification.

## References

* E. Hlawka, *Über Integrale auf konvexen Körpern I*, Monatsh. Math. **54** (1950), 1–36.
* C. S. Herz, *Fourier transforms related to convex sets*, Ann. of Math. (2) **75** (1962), 81–92.
-/

public section

open Filter Function InnerProductSpace MeasureTheory Metric Set
open scoped ContDiff Gradient Pointwise RealInnerProductSpace Topology

namespace PaperLib.LatticePointDiscrepancy

/-! ### 1. Local Boundary Signed Distance and Tilted Graph Gaussian Curvature -/

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private lemma inner_appendCoord_eq (z₁ z₂ : E2) (s₁ s₂ : ℝ) :
    ⟪EuclideanSpace.appendCoord (N := 3) z₁ s₁,
      EuclideanSpace.appendCoord (N := 3) z₂ s₂⟫_ℝ = ⟪z₁, z₂⟫_ℝ + s₁ * s₂ := by
  rw [← EuclideanSpace.appendCoordL2_toLp (N := 3) (by decide) s₁ z₁,
    ← EuclideanSpace.appendCoordL2_toLp (N := 3) (by decide) s₂ z₂,
    (EuclideanSpace.appendCoordL2 (N := 3) (by decide)).inner_map_map,
    WithLp.prod_inner_apply]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

private lemma det_adjoint_fin_two (L : E2 →ₗ[ℝ] E2) :
    (LinearMap.adjoint L).det = L.det := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  rw [← LinearMap.det_toMatrix b.toBasis, ← LinearMap.det_toMatrix b.toBasis,
    LinearMap.toMatrix_adjoint, Matrix.det_conjTranspose, star_trivial]

private lemma gradient_neg_eq (ϕ : E2 → ℝ) (z : E2) :
    gradient (fun w ↦ -ϕ w) z = -gradient ϕ z := by
  apply (InnerProductSpace.toDual ℝ E2).injective
  change InnerProductSpace.toDual ℝ E2 (gradient (-ϕ) z) = _
  rw [map_neg, toDual_gradient, toDual_gradient, fderiv_neg]

private lemma inj_of_fderiv_iso_bg {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) →L[ℝ] SpaceForm.EuclideanAmbient n}
    (hIso : ∀ v w, ⟪f v, f w⟫ = ⟪v, w⟫) : Injective f := fun v w hvw ↦ by
  have h0 : ‖f (v - w)‖ = 0 := by rw [map_sub, hvw, sub_self, norm_zero]
  have h1 : ‖v - w‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq, ← hIso, real_inner_self_eq_norm_sq, h0, zero_pow two_ne_zero]
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h1))

private lemma exists_boundaryChart_signedDist_bg {n : ℕ} {K : Set (SpaceForm.EuclideanAmbient n)}
    {p : SpaceForm.EuclideanAmbient n}
    {φ ν : EuclideanSpace ℝ (Fin n) → SpaceForm.EuclideanAmbient n}
    (hc : SpaceForm.IsEuclideanBoundaryChart K p φ ν) :
    ∃ S : SpaceForm.EuclideanAmbient n → ℝ,
      ContDiffAt ℝ ∞ S p ∧ (∀ᶠ x in 𝓝 p, ContDiffAt ℝ ∞ S x) ∧
      S p = 0 ∧ HasFDerivAt S (innerSL ℝ (ν 0)) p ∧
      (∀ᶠ x in 𝓝 p, x ∈ K ↔ S x ≤ 0) := by
  rcases hc with ⟨r, hr, δ, hδ, _, _, _, hφ0, hφd, hνd, hν_orth, hIso, _, _, hmem⟩
  let L : EuclideanSpace ℝ (Fin n) × ℝ →L[ℝ] SpaceForm.EuclideanAmbient n :=
    (fderiv ℝ φ 0).comp (ContinuousLinearMap.fst ℝ _ _) +
      (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) ℝ).smulRight (ν 0)
  let L_inv : SpaceForm.EuclideanAmbient n →L[ℝ] EuclideanSpace ℝ (Fin n) × ℝ :=
    (fderiv ℝ φ 0).adjoint.prod (innerSL ℝ (ν 0))
  have hν0_norm : ‖ν 0‖ = 1 := (hν_orth 0 (mem_ball_self hr)).1
  have hφν0 : ∀ v, ⟪ν 0, fderiv ℝ φ 0 v⟫ = 0 := fun v ↦ by
    rw [real_inner_comm]; exact (hν_orth 0 (mem_ball_self hr)).2 v
  have hleft : ∀ q, L_inv (L q) = q := by
    rintro ⟨v, t⟩; apply Prod.ext
    · apply ext_inner_right ℝ; intro w
      change ⟪(fderiv ℝ φ 0).adjoint (fderiv ℝ φ 0 v + t • ν 0), w⟫ = ⟪v, w⟫
      rw [ContinuousLinearMap.adjoint_inner_left, inner_add_left, real_inner_smul_left,
        hφν0 w, mul_zero, add_zero, hIso v w]
    · change ⟪ν 0, fderiv ℝ φ 0 v + t • ν 0⟫ = t
      rw [inner_add_right, real_inner_smul_right, hφν0 v, zero_add,
        real_inner_self_eq_norm_sq, hν0_norm, one_pow, mul_one]
  have hL_inj : Injective L := fun q₁ q₂ h ↦ by
    have := congrArg L_inv h; rwa [hleft q₁, hleft q₂] at this
  have hL_surj : Surjective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by simp [Module.finrank_prod])).mp hL_inj
  have hright : ∀ x, L (L_inv x) = x := fun x ↦ by obtain ⟨q, rfl⟩ := hL_surj x; rw [hleft q]
  let L_equiv := ContinuousLinearEquiv.equivOfInverse L L_inv hleft hright
  let Ψ : EuclideanSpace ℝ (Fin n) × ℝ → SpaceForm.EuclideanAmbient n :=
    fun q ↦ φ q.1 + q.2 • ν q.1
  have hφ_ω : ContDiffAt ℝ ω φ 0 := hφd.contDiffAt (ball_mem_nhds 0 hr)
  have hν_ω : ContDiffAt ℝ ω ν 0 := hνd.contDiffAt (ball_mem_nhds 0 hr)
  let p₀ : EuclideanSpace ℝ (Fin n) × ℝ := (0, 0)
  have hΨ_ω : ContDiffAt ℝ ω Ψ p₀ :=
    (hφ_ω.comp p₀ contDiffAt_fst).add (contDiffAt_snd.smul (hν_ω.comp p₀ contDiffAt_fst))
  have hΨ_at : ContDiffAt ℝ ∞ Ψ p₀ := hΨ_ω.of_le le_top
  have hΨ_deriv : HasFDerivAt Ψ (L_equiv : (EuclideanSpace ℝ (Fin n) × ℝ) →L[ℝ] _) p₀ := by
    have h1 := ((hφ_ω.differentiableAt (by simp)).hasFDerivAt).comp p₀
      (hasFDerivAt_fst (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin n)) (F := ℝ) (p := p₀))
    have h2 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦ q.2 • ν q.1)
        ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) ℝ).smulRight (ν 0)) p₀ :=
      ((hasFDerivAt_snd (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin n)) (F := ℝ) (p := p₀)).smul
        (((hν_ω.differentiableAt (by simp)).hasFDerivAt).comp p₀
          (hasFDerivAt_fst (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin n)) (F := ℝ)
            (p := p₀)))).congr_fderiv
        (ContinuousLinearMap.ext fun q ↦ by simp [p₀])
    exact (h1.add h2).congr_fderiv (ContinuousLinearMap.ext fun q ↦ by simp [L_equiv, L])
  have hstrict := hΨ_ω.hasStrictFDerivAt hΨ_deriv (by simp)
  let e := hΨ_ω.toOpenPartialHomeomorph Ψ hΨ_deriv (by simp)
  let S : SpaceForm.EuclideanAmbient n → ℝ := fun x ↦ (e.symm x).2
  have hΨ0 : Ψ p₀ = p := by simp [Ψ, p₀, hφ0]
  have hS_ω : ContDiffAt ℝ ω S p :=
    contDiffAt_snd.comp p (by rw [← hΨ0]; exact hΨ_ω.to_localInverse hΨ_deriv (by simp))
  have hSp : S p = 0 := by
    dsimp only [S]
    have hsrc : p₀ ∈ e.source :=
      hΨ_ω.mem_toOpenPartialHomeomorph_source hΨ_deriv (by simp)
    have hcoe : (e : _ → _) = Ψ :=
      hΨ_ω.toOpenPartialHomeomorph_coe hΨ_deriv (by simp)
    have hinv := e.left_inv hsrc
    rw [hcoe, hΨ0] at hinv
    exact congrArg Prod.snd hinv
  refine ⟨S, hS_ω.of_le le_top, (hS_ω.eventually (by simp)).mono fun _ hx ↦ hx.of_le le_top,
    hSp, ?_, ?_⟩
  · have hd : HasFDerivAt e.symm (L_equiv.symm : SpaceForm.EuclideanAmbient n →L[ℝ] _) p := by
      rw [← hΨ0]; exact hstrict.to_localInverse.hasFDerivAt
    exact ((hasFDerivAt_snd (𝕜 := ℝ) (p := e.symm p)).comp p hd).congr_fderiv
      (ContinuousLinearMap.ext fun _ ↦ rfl)
  · have h1 : ∀ᶠ x in 𝓝 p, Ψ (e.symm x) = x := by
      rw [← hΨ0]; exact hstrict.eventually_right_inverse
    have h2 : ∀ᶠ x in 𝓝 p,
        e.symm x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r ×ˢ Ioo (-δ) δ := by
      rw [← hΨ0]
      exact hstrict.localInverse_tendsto.eventually
        (prod_mem_nhds (ball_mem_nhds 0 hr) (Ioo_mem_nhds (neg_lt_zero.mpr hδ) hδ))
    filter_upwards [h1, h2] with x hx1 hx2
    conv_lhs => rw [← hx1]
    dsimp only [Ψ, S]
    exact hmem (e.symm x).1 hx2.1 (e.symm x).2 hx2.2

private lemma signedDist_comp_chart_eq_zero_bg {n : ℕ} {K : Set (SpaceForm.EuclideanAmbient n)}
    {p : SpaceForm.EuclideanAmbient n}
    {φ ν : EuclideanSpace ℝ (Fin n) → SpaceForm.EuclideanAmbient n}
    {S : SpaceForm.EuclideanAmbient n → ℝ} (hS_cd : ContDiffAt ℝ ∞ S p)
    (hS_mem : ∀ᶠ x in 𝓝 p, x ∈ K ↔ S x ≤ 0) (hc : SpaceForm.IsEuclideanBoundaryChart K p φ ν) :
    ∀ᶠ y in 𝓝 (0 : EuclideanSpace ℝ (Fin n)), S (φ y) = 0 := by
  rcases hc with ⟨r, hr, δ, hδ, _, _, _, hφ0, hφd, _, _, _, _, _, hmem⟩
  have hS_ev_cont : ∀ᶠ x in 𝓝 p, ContinuousAt S x :=
    ((hS_cd.of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)).mono
      fun _ hx ↦ hx.continuousAt
  have hcomb : ∀ᶠ x in 𝓝 (φ 0),
      (x ∈ K ↔ S x ≤ 0) ∧ ContinuousAt S x ∧ (∀ᶠ z in 𝓝 x, z ∈ K ↔ S z ≤ 0) := by
    rw [hφ0]; exact hS_mem.and (hS_ev_cont.and (eventually_eventually_nhds.mpr hS_mem))
  have hφ_at := (hφd.contDiffAt (ball_mem_nhds 0 hr)).continuousAt
  filter_upwards [ball_mem_nhds 0 hr, hφ_at.tendsto.eventually hcomb]
    with y hy ⟨hiff, hS_at, hy_nhds⟩
  refine le_antisymm (hiff.mp (by simpa using (hmem y hy 0 ⟨neg_lt_zero.mpr hδ, hδ⟩).mpr le_rfl)) ?_
  have htend : Tendsto (fun s : ℝ ↦ φ y + s • ν y) (𝓝[>] 0) (𝓝 (φ y)) := by
    have hcont : Continuous (fun s : ℝ ↦ φ y + s • ν y) := by fun_prop
    simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto (hS_at.tendsto.comp htend) ?_
  filter_upwards [Ioo_mem_nhdsGT hδ, htend.eventually hy_nhds] with s hs hs_iff
  have hout : ¬ (φ y + s • ν y ∈ K) := by
    rw [hmem y hy s ⟨by linarith [hs.1], hs.2⟩]; linarith [hs.1]
  exact le_of_lt (not_le.mp fun h0 ↦ hout (hs_iff.mpr h0))

private lemma signedDist_hessian_shapeOperator_bg {n : ℕ} {K : Set (SpaceForm.EuclideanAmbient n)}
    {p : SpaceForm.EuclideanAmbient n}
    {φ ν : EuclideanSpace ℝ (Fin n) → SpaceForm.EuclideanAmbient n}
    {S : SpaceForm.EuclideanAmbient n → ℝ} (hS_cd : ContDiffAt ℝ ∞ S p)
    (hS_ne : fderiv ℝ S p ≠ 0) (hS_mem : ∀ᶠ x in 𝓝 p, x ∈ K ↔ S x ≤ 0)
    (hc : SpaceForm.IsEuclideanBoundaryChart K p φ ν) :
    let g := (InnerProductSpace.toDual ℝ (SpaceForm.EuclideanAmbient n)).symm (fderiv ℝ S p)
    0 < ‖g‖ ∧ fderiv ℝ S p = innerSL ℝ g ∧ ν 0 = ‖g‖⁻¹ • g ∧
      ∀ v w : EuclideanSpace ℝ (Fin n),
        ⟪TauCeti.shapeOperator φ 0 (-ν 0) v, w⟫ =
          ‖g‖⁻¹ * fderiv ℝ (fderiv ℝ S) p (fderiv ℝ φ 0 v) (fderiv ℝ φ 0 w) := by
  intro g
  have hS_fd_eq : fderiv ℝ S p = innerSL ℝ g := by
    ext x
    rw [innerSL_apply_apply, ← InnerProductSpace.toDual_apply_apply]
    exact (congrArg (fun F : SpaceForm.EuclideanAmbient n →L[ℝ] ℝ ↦ F x)
      ((InnerProductSpace.toDual ℝ _).apply_symm_apply (fderiv ℝ S p))).symm
  have hg_pos : 0 < ‖g‖ := by
    rw [show ‖g‖ = ‖fderiv ℝ S p‖ from (InnerProductSpace.toDual ℝ _).symm.norm_map _]
    exact norm_pos_iff.mpr hS_ne
  have hSφ := signedDist_comp_chart_eq_zero_bg hS_cd hS_mem hc
  have hc' := hc
  obtain ⟨r, hr, δ, hδ, _, _, _, hφ0, hφd, _, hν_orth, hIso, _, _, hmem⟩ := hc'
  have hφ2 : ContDiffAt ℝ 2 φ 0 := (hφd.contDiffAt (ball_mem_nhds 0 hr)).of_le (by simp)
  have hS2 : ContDiffAt ℝ 2 S p := hS_cd.of_le (by simp)
  have hInj := inj_of_fderiv_iso_bg hIso
  have hS_fd : HasFDerivAt S (innerSL ℝ g) p :=
    (hS2.differentiableAt (by simp)).hasFDerivAt.congr_fderiv hS_fd_eq
  have hg_orth : ∀ v, ⟪g, fderiv ℝ φ 0 v⟫ = 0 := fun v ↦ by
    have hcomp := (show HasFDerivAt S (innerSL ℝ g) (φ 0) by rwa [hφ0]).comp 0
      (hφ2.differentiableAt (by simp)).hasFDerivAt
    have h0 : fderiv ℝ (S ∘ φ) 0 = 0 := by
      have hcon : S ∘ φ =ᶠ[𝓝 0] fun _ ↦ 0 := hSφ
      rw [hcon.fderiv_eq]; simp
    simpa using congrArg (fun F : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ ↦ F v)
      (hcomp.fderiv.symm.trans h0)
  have hν_eq : ν 0 = ‖g‖⁻¹ • g := by
    have hg_mem : g ∈ (fderiv ℝ φ 0).rangeᗮ := by
      rintro _ ⟨v, rfl⟩; rw [real_inner_comm]; exact hg_orth v
    have hν_mem : ν 0 ∈ (fderiv ℝ φ 0).rangeᗮ := by
      rintro _ ⟨v, rfl⟩; exact (hν_orth 0 (mem_ball_self hr)).2 v
    have hν_norm : ‖ν 0‖ = 1 := (hν_orth 0 (mem_ball_self hr)).1
    have hdim_orth : Module.finrank ℝ (fderiv ℝ φ 0).rangeᗮ = 1 := by
      have h1 := (fderiv ℝ φ 0).range.finrank_add_finrank_orthogonal
      have hdom : Module.finrank ℝ (fderiv ℝ φ 0).range = n := by
        rw [LinearMap.finrank_range_of_inj hInj, finrank_euclideanSpace_fin]
      have hamb : Module.finrank ℝ (SpaceForm.EuclideanAmbient n) = n + 1 :=
        finrank_euclideanSpace_fin
      omega
    have hspan : Submodule.span ℝ {ν 0} = (fderiv ℝ φ 0).rangeᗮ :=
      Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (singleton_subset_iff.mpr hν_mem))
        (by rw [finrank_span_singleton (fun h0 ↦ by simp [h0] at hν_norm), hdim_orth])
    rcases Submodule.mem_span_singleton.mp (hspan ▸ hg_mem) with ⟨c, hc_eq⟩
    have hc_sq : c ^ 2 = ‖g‖ ^ 2 := by
      have h := congrArg (fun x ↦ ‖x‖ ^ 2) hc_eq
      rw [norm_smul, hν_norm, mul_one, Real.norm_eq_abs, sq_abs] at h; exact h
    have hc_nn : 0 ≤ c := by
      let γ : ℝ → SpaceForm.EuclideanAmbient n := fun t ↦ p + t • ν 0
      have hγ : HasDerivAt γ (ν 0) (0 : ℝ) :=
        (((hasDerivAt_id (0 : ℝ)).smul_const (ν 0)).const_add p).congr_deriv (one_smul ℝ (ν 0))
      have hS_fd' : HasFDerivAt S (innerSL ℝ g) (γ 0) := by simpa [γ] using hS_fd
      have hg_deriv : HasDerivAt (S ∘ γ) ⟪g, ν 0⟫ 0 := hS_fd'.comp_hasDerivAt 0 hγ
      have hg0 : (S ∘ γ) 0 = 0 := by simpa [γ, hφ0] using hSφ.self_of_nhds
      have hg_pos' : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 ≤ (S ∘ γ) t := by
        have htend : Tendsto γ (𝓝[>] 0) (𝓝 p) := by
          simpa [γ] using hγ.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        filter_upwards [Ioo_mem_nhdsGT hδ, htend.eventually hS_mem] with t ht ht_iff
        have hout : ¬ (γ t ∈ K) := by
          rw [show γ t = φ 0 + t • ν 0 by simp [γ, hφ0],
            hmem 0 (mem_ball_self hr) t ⟨by linarith [ht.1], ht.2⟩]
          linarith [ht.1]
        exact le_of_lt (not_le.mp fun hle ↦ hout (ht_iff.mpr hle))
      have hderiv_nn : 0 ≤ ⟪g, ν 0⟫ := by
        refine ge_of_tendsto hg_deriv.tendsto_slope_zero_right ?_
        filter_upwards [show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin, hg_pos']
          with t ht hgt
        rw [zero_add, hg0, sub_zero, smul_eq_mul]
        exact mul_nonneg (inv_nonneg.mpr ht.le) hgt
      have hc_in : ⟪g, ν 0⟫ = c := by
        rw [← hc_eq, real_inner_smul_left, real_inner_self_eq_norm_sq, hν_norm, one_pow, mul_one]
      rwa [← hc_in]
    have hc_eq_norm : c = ‖g‖ := by nlinarith [norm_nonneg g, hc_nn, hc_sq]
    calc ν 0 = 1 • ν 0 := (one_smul ℝ _).symm
      _ = (‖g‖⁻¹ * ‖g‖) • ν 0 := by rw [inv_mul_cancel₀ hg_pos.ne']
      _ = ‖g‖⁻¹ • (c • ν 0) := by rw [← hc_eq_norm, smul_smul]
      _ = ‖g‖⁻¹ • g := by rw [hc_eq]
  refine ⟨hg_pos, hS_fd_eq, hν_eq, fun v w ↦ ?_⟩
  have h0 : fderiv ℝ (fderiv ℝ (S ∘ φ)) 0 v w = 0 := by
    have h1 : fderiv ℝ (S ∘ φ) =ᶠ[𝓝 0] fun _ ↦ 0 :=
      (eventually_eventually_nhds.mpr hSφ).mono fun _ hx ↦ by
        have hcon : S ∘ φ =ᶠ[𝓝 _] fun _ ↦ 0 := hx
        rw [hcon.fderiv_eq]; simp
    rw [h1.fderiv_eq]; simp
  have hc'' := TauCeti.fderiv_fderiv_comp_apply (f := S) (φ := φ) (b := 0)
    (by rwa [hφ0]) hφ2 v w
  rw [h0, hφ0, hS_fd_eq] at hc''
  have hS_in : ⟪fderiv ℝ φ 0 (TauCeti.shapeOperator φ 0 (-ν 0) v), fderiv ℝ φ 0 w⟫ =
      ⟪-ν 0, fderiv ℝ (fderiv ℝ φ) 0 v w⟫ := by
    rw [TauCeti.inner_fderiv_shapeOperator_apply hInj]
    refine TauCeti.inner_secondFundamentalForm_apply_of_mem_orthogonal ?_ v w
    rintro x ⟨u, rfl⟩
    simp only [ContinuousLinearMap.coe_coe, inner_neg_right]
    rw [(hν_orth 0 (mem_ball_self hr)).2 u, neg_zero]
  rw [hIso] at hS_in
  have hinner_g : ⟪g, fderiv ℝ (fderiv ℝ φ) 0 v w⟫ =
      -‖g‖ * ⟪TauCeti.shapeOperator φ 0 (-ν 0) v, w⟫ := by
    calc ⟪g, fderiv ℝ (fderiv ℝ φ) 0 v w⟫
        = ⟪‖g‖ • ν 0, fderiv ℝ (fderiv ℝ φ) 0 v w⟫ := by
            rw [hν_eq, smul_smul, mul_inv_cancel₀ hg_pos.ne', one_smul]
      _ = ‖g‖ * ⟪ν 0, fderiv ℝ (fderiv ℝ φ) 0 v w⟫ := real_inner_smul_left _ _ _
      _ = -‖g‖ * ⟪TauCeti.shapeOperator φ 0 (-ν 0) v, w⟫ := by
            rw [hS_in, inner_neg_left]; ring
  simp only [innerSL_apply_apply] at hc''
  rw [hinner_g] at hc''
  have hhess_eq : ‖g‖ * ⟪TauCeti.shapeOperator φ 0 (-ν 0) v, w⟫ =
      fderiv ℝ (fderiv ℝ S) p (fderiv ℝ φ 0 v) (fderiv ℝ φ 0 w) := by linarith
  calc ⟪TauCeti.shapeOperator φ 0 (-ν 0) v, w⟫
      = ‖g‖⁻¹ * (‖g‖ * ⟪TauCeti.shapeOperator φ 0 (-ν 0) v, w⟫) := by
          rw [← mul_assoc, inv_mul_cancel₀ hg_pos.ne', one_mul]
    _ = ‖g‖⁻¹ * fderiv ℝ (fderiv ℝ S) p (fderiv ℝ φ 0 v) (fderiv ℝ φ 0 w) := by rw [hhess_eq]

private lemma det_symmetric_two_eq_prod_eigenvalues {A : E2 →ₗ[ℝ] E2} (hA : A.IsSymmetric) :
    A.det = ∏ i : Fin 2, hA.eigenvalues (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)) i := by
  let b := hA.eigenvectorBasis (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))
  rw [← LinearMap.det_toMatrix b.toBasis]
  have hdiag : LinearMap.toMatrix b.toBasis b.toBasis A =
      Matrix.diagonal (hA.eigenvalues (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))) := by
    ext i j
    rw [LinearMap.toMatrix_apply, b.coe_toBasis_repr_apply, b.coe_toBasis, b.repr_apply_apply,
      hA.apply_eigenvectorBasis (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)) j,
      real_inner_smul_right]
    simp only [RCLike.ofReal_real_eq_id, id_eq]
    by_cases hij : i = j
    · subst hij
      rw [Matrix.diagonal_apply_eq, real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow, mul_one]
    · rw [Matrix.diagonal_apply_ne _ hij, orthonormal_iff_ite.mp b.orthonormal i j,
        ite_eq_right_iff.mpr fun h ↦ absurd h hij, mul_zero]
  rw [hdiag, Matrix.det_diagonal]

private lemma det_one_add_rankOne_fin_two (q : E2) :
    (LinearMap.id +
      ((InnerProductSpace.toDual ℝ E2 q).toLinearMap).smulRight q).det = 1 + ‖q‖ ^ 2 := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  let M : E2 →ₗ[ℝ] E2 := LinearMap.id + ((InnerProductSpace.toDual ℝ E2 q).toLinearMap).smulRight q
  change M.det = 1 + ‖q‖ ^ 2
  rw [← LinearMap.det_toMatrix b.toBasis, Matrix.det_fin_two]
  have hqb : ∀ k : Fin 2, ⟪q, b k⟫ = q k := fun k ↦ by
    simp [b, EuclideanSpace.inner_single_right]
  have hentry : ∀ i j : Fin 2, LinearMap.toMatrix b.toBasis b.toBasis M i j =
      (if j = i then 1 else 0) + q j * q i := fun i j ↦ by
    rw [LinearMap.toMatrix_apply, b.coe_toBasis_repr_apply, b.coe_toBasis, b.repr_apply_apply]
    simp only [M, LinearMap.add_apply, LinearMap.id_apply, LinearMap.coe_smulRight,
      ContinuousLinearMap.coe_coe, InnerProductSpace.toDual_apply_apply,
      inner_add_right, real_inner_smul_right]
    rw [real_inner_comm q (b i), hqb j, hqb i, orthonormal_iff_ite.mp b.orthonormal i j]
    by_cases hij : i = j
    · subst hij; simp
    · have hij' : j ≠ i := Ne.symm hij; simp [hij, hij']
  rw [hentry 0 0, hentry 0 1, hentry 1 0, hentry 1 1]
  simp only [↓reduceIte, Fin.isValue, zero_ne_one, one_ne_zero, zero_add]
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]
  ring

private lemma shapeOperator_quad_lower_bound {K : Set E3} {m₀ : E3}
    {φ ν : E2 → E3} {hSymm : LinearMap.IsSymmetric (TauCeti.shapeOperator φ 0 (-ν 0))}
    (heig : SpaceForm.euclideanPrincipalCurvatures K m₀ =
      hSymm.eigenvalues (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)))
    (v : E2) :
    min (SpaceForm.euclideanPrincipalCurvatures K m₀ 0)
        (SpaceForm.euclideanPrincipalCurvatures K m₀ 1) * ‖v‖ ^ 2 ≤
      ⟪TauCeti.shapeOperator φ 0 (-ν 0) v, v⟫ := by
  let b := hSymm.eigenvectorBasis (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))
  have hsum : ⟪TauCeti.shapeOperator φ 0 (-ν 0) v, v⟫ =
      ∑ k : Fin 2, hSymm.eigenvalues (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)) k *
        (b.repr v k) ^ 2 := by
    rw [real_inner_comm, ← b.repr.inner_map_map, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hrepr : b.repr (TauCeti.shapeOperator φ 0 (-ν 0) v) k =
        hSymm.eigenvalues (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)) k * b.repr v k := by
      rw [OrthonormalBasis.repr_apply_apply, OrthonormalBasis.repr_apply_apply, ← hSymm (b k) v,
        hSymm.apply_eigenvectorBasis (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)) k,
        real_inner_smul_left]
      simp only [RCLike.ofReal_real_eq_id, id_eq]
      rfl
    rw [hrepr]; ring
  have hv_sq : ‖v‖ ^ 2 = ∑ k : Fin 2, (b.repr v k) ^ 2 := by
    rw [← b.repr.norm_map, EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp
  rw [hsum, hv_sq, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  rw [← heig]
  fin_cases k <;> [exact min_le_left _ _; exact min_le_right _ _]

/-- **Tilted local boundary graph normal and Gaussian curvature**: for a smooth domain
`K ⊂ ℝ³` with strictly positive principal curvatures everywhere on `frontier K` represented locally
near `p₀` in an orthonormal frame `Q` by `p₀ + Q (appendCoord z s) ∈ K ↔ s ≤ ϕ z`, at every point
`ξ = p₀ + Q (appendCoord z_* (ϕ z_*))` (`z_* ∈ ball 0 r`):
1. `ξ ∈ frontier K` and any boundary chart `(φ, ν)` at `ξ` has outward unit normal
   `ν 0 = (1 + ‖∇ϕ(z_*)‖²)^(-1/2) • Q (appendCoord (-∇ϕ(z_*)) 1)`;
2. `-fderiv ℝ (gradient ϕ) z_*` is strictly positive definite
   (`∃ c₀ > 0, c₀ ‖v‖² ≤ ⟪-Hess ϕ v, v⟫`), has strictly positive determinant, and satisfies
   `∏ i : Fin 2, euclideanPrincipalCurvatures K ξ i =
     (-fderiv ℝ (gradient ϕ) z_*).toLinearMap.det / (1 + ‖gradient ϕ z_*‖ ^ 2) ^ 2`. -/
theorem gaussCurvature_eq_det_hessian_div_one_add_norm_sq
    {K : Set (EuclideanSpace ℝ (Fin 3))} (hsm : SpaceForm.IsSmoothEuclideanDomain K)
    (hpos : ∀ p ∈ frontier K, ∀ i : Fin 2, 0 < SpaceForm.euclideanPrincipalCurvatures K p i)
    {p₀ : EuclideanSpace ℝ (Fin 3)}
    (Q : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    {r δ : ℝ} (_hr : 0 < r) (_hδ : 0 < δ)
    {ϕ : EuclideanSpace ℝ (Fin 2) → ℝ} (hϕ_cd : ContDiffOn ℝ ∞ ϕ (ball 0 r))
    (hϕ_bd : ∀ z ∈ ball 0 r, ϕ z ∈ Ioo (-δ) δ)
    (hmem : ∀ z ∈ ball 0 r, ∀ s ∈ Ioo (-δ) δ,
      p₀ + Q (EuclideanSpace.appendCoord (N := 3) z s) ∈ K ↔ s ≤ ϕ z)
    {zStar : EuclideanSpace ℝ (Fin 2)} (hzStar : zStar ∈ ball 0 r) :
    let ξ := p₀ + Q (EuclideanSpace.appendCoord (N := 3) zStar (ϕ zStar))
    ξ ∈ frontier K ∧
      (∀ {φ ν : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)},
        SpaceForm.IsEuclideanBoundaryChart K ξ φ ν →
          ν 0 = (Real.sqrt (1 + ‖gradient ϕ zStar‖ ^ 2))⁻¹ •
            Q (EuclideanSpace.appendCoord (N := 3) (-gradient ϕ zStar) 1)) ∧
      (∃ c₀ > 0, ∀ v : EuclideanSpace ℝ (Fin 2),
        c₀ * ‖v‖ ^ 2 ≤ ⟪(-fderiv ℝ (gradient ϕ) zStar) v, v⟫) ∧
      0 < (-fderiv ℝ (gradient ϕ) zStar).toLinearMap.det ∧
      (∏ i : Fin 2, SpaceForm.euclideanPrincipalCurvatures K ξ i) =
        (-fderiv ℝ (gradient ϕ) zStar).toLinearMap.det / (1 + ‖gradient ϕ zStar‖ ^ 2) ^ 2 := by
  intro ξ
  have hϕz_in : ϕ zStar ∈ Ioo (-δ) δ := hϕ_bd zStar hzStar
  let e_coord : E3 ≃L[ℝ] E2 × ℝ :=
    Q.symm.toContinuousLinearEquiv.trans
      (EuclideanSpace.appendCoordEquiv (N := 3) (by decide)).symm
  let P12 : E3 →L[ℝ] E2 := (ContinuousLinearMap.fst ℝ E2 ℝ).comp e_coord.toContinuousLinearMap
  let P3 : E3 →L[ℝ] ℝ := (ContinuousLinearMap.snd ℝ E2 ℝ).comp e_coord.toContinuousLinearMap
  have hP12_apply : ∀ u : E3, P12 u = EuclideanSpace.dropLastCoord (Q.symm u) := fun _ ↦ rfl
  have hP3_apply : ∀ u : E3, P3 u = (Q.symm u) 2 := fun _ ↦ rfl
  let Ucyl : Set E3 :=
    (fun x : E3 ↦ (P12 (x - p₀), P3 (x - p₀))) ⁻¹' (ball (0 : E2) r ×ˢ Ioo (-δ) δ)
  have hUcyl_open : IsOpen Ucyl :=
    (isOpen_ball.prod isOpen_Ioo).preimage
      (((P12.continuous.comp (continuous_id.sub continuous_const)).prodMk
        (P3.continuous.comp (continuous_id.sub continuous_const))))
  have hξ_Ucyl : ξ ∈ Ucyl := by
    simp only [Ucyl, mem_preimage, mem_prod, ξ, add_sub_cancel_left, hP12_apply, hP3_apply,
      Q.symm_apply_apply, EuclideanSpace.dropLastCoord_appendCoord]
    refine ⟨hzStar, ?_⟩
    have hlast : (EuclideanSpace.appendCoord (N := 3) zStar (ϕ zStar)) 2 = ϕ zStar :=
      EuclideanSpace.appendCoord_apply_last (N := 3) (by decide) zStar (ϕ zStar)
    rwa [hlast]
  have hξ_mem : ξ ∈ K := (hmem zStar hzStar (ϕ zStar) hϕz_in).mpr le_rfl
  have hξ_fr : ξ ∈ frontier K := by
    refine ⟨subset_closure hξ_mem, fun hξ_int ↦ ?_⟩
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hξ_int)
    let η : ℝ := min (ε / 2) ((δ - ϕ zStar) / 2)
    have hη_pos : 0 < η := lt_min (half_pos hε) (by linarith [hϕz_in.2])
    let x_out : E3 := p₀ + Q (EuclideanSpace.appendCoord (N := 3) zStar (ϕ zStar + η))
    have hx_dist : x_out ∈ ball ξ ε := by
      rw [mem_ball, dist_eq_norm]
      have hdiff : x_out - ξ = η • Q (EuclideanSpace.single 2 1) := by
        dsimp only [x_out, ξ]
        rw [add_sub_add_left_eq_sub, ← map_sub,
          EuclideanSpace.appendCoord_eq_add_smul_single (N := 3) (by decide) zStar (ϕ zStar + η),
          EuclideanSpace.appendCoord_eq_add_smul_single (N := 3) (by decide) zStar (ϕ zStar)]
        simp [add_smul, map_smul]
      rw [hdiff, norm_smul, Real.norm_of_nonneg hη_pos.le, Q.norm_map, PiLp.norm_single,
        norm_one, mul_one]
      exact (min_le_left _ _).trans_lt (half_lt_self hε)
    have hs_in : ϕ zStar + η ∈ Ioo (-δ) δ :=
      ⟨by linarith [hϕz_in.1, hη_pos], by linarith [min_le_right (ε / 2) ((δ - ϕ zStar) / 2)]⟩
    have hx_le := (hmem zStar hzStar (ϕ zStar + η) hs_in).mp (hball hx_dist)
    linarith
  let S : E3 → ℝ := fun x ↦ P3 (x - p₀) - ϕ (P12 (x - p₀))
  have hP12_ξ : P12 (ξ - p₀) = zStar := by
    simp [ξ, hP12_apply, EuclideanSpace.dropLastCoord_appendCoord]
  have hS_cd : ContDiffAt ℝ ∞ S ξ := by
    have h1 : ContDiffAt ℝ ∞ (fun x : E3 ↦ P3 (x - p₀)) ξ :=
      (P3.contDiff.comp (contDiff_id.sub contDiff_const)).contDiffAt
    have h2 : ContDiffAt ℝ ∞ (fun x : E3 ↦ ϕ (P12 (x - p₀))) ξ :=
      (hϕ_cd.contDiffAt (isOpen_ball.mem_nhds (hP12_ξ.symm ▸ hzStar))).comp ξ
        (P12.contDiff.comp (contDiff_id.sub contDiff_const)).contDiffAt
    exact h1.sub h2
  have hS_mem : ∀ᶠ x in 𝓝 ξ, x ∈ K ↔ S x ≤ 0 := by
    filter_upwards [hUcyl_open.mem_nhds hξ_Ucyl] with x hx
    have hx_eq : x = p₀ + Q (EuclideanSpace.appendCoord (N := 3) (P12 (x - p₀)) (P3 (x - p₀))) := by
      have h1 := EuclideanSpace.appendCoord_dropLastCoord (N := 3) (by decide) (Q.symm (x - p₀))
      calc x = p₀ + Q (Q.symm (x - p₀)) := by simp
        _ = p₀ + Q (EuclideanSpace.appendCoord (N := 3) (P12 (x - p₀)) (P3 (x - p₀))) := by
            rw [← h1]; rfl
    conv_lhs => rw [hx_eq]
    rw [hmem (P12 (x - p₀)) hx.1 (P3 (x - p₀)) hx.2]
    exact ⟨sub_nonpos.mpr, sub_nonpos.mp⟩
  let q : E2 := gradient ϕ zStar
  let gvec : E3 := Q (EuclideanSpace.appendCoord (N := 3) (-q) 1)
  have hgvec_norm_sq : ‖gvec‖ ^ 2 = 1 + ‖q‖ ^ 2 := by
    dsimp only [gvec]
    rw [Q.norm_map, ← real_inner_self_eq_norm_sq, inner_appendCoord_eq,
      real_inner_self_eq_norm_sq, norm_neg]
    ring
  have hgvec_norm : ‖gvec‖ = Real.sqrt (1 + ‖q‖ ^ 2) := by
    rw [← hgvec_norm_sq, Real.sqrt_sq (norm_nonneg gvec)]
  have hgvec_pos : 0 < ‖gvec‖ := by rw [hgvec_norm]; positivity
  have hS_hasFDeriv : ∀ x ∈ Ucyl,
      HasFDerivAt S
        (P3 - (InnerProductSpace.toDual ℝ E2 (gradient ϕ (P12 (x - p₀)))).comp P12) x := by
    intro x hx
    have h1 : HasFDerivAt (fun y : E3 ↦ P3 (y - p₀)) P3 x :=
      (P3.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const p₀)).congr_fderiv
        (ContinuousLinearMap.comp_id P3)
    have hϕ_diff : DifferentiableAt ℝ ϕ (P12 (x - p₀)) :=
      (hϕ_cd.contDiffAt (isOpen_ball.mem_nhds hx.1)).differentiableAt (by simp)
    have hP12_sub : HasFDerivAt (fun y : E3 ↦ P12 (y - p₀)) P12 x :=
      (P12.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const p₀)).congr_fderiv
        (ContinuousLinearMap.comp_id P12)
    have h2 : HasFDerivAt (fun y : E3 ↦ ϕ (P12 (y - p₀)))
        ((InnerProductSpace.toDual ℝ E2 (gradient ϕ (P12 (x - p₀)))).comp P12) x :=
      hϕ_diff.hasGradientAt.hasFDerivAt.comp x hP12_sub
    exact h1.sub h2
  have hS_fd_ξ : fderiv ℝ S ξ = innerSL ℝ gvec := by
    rw [(hS_hasFDeriv ξ hξ_Ucyl).fderiv, hP12_ξ]
    ext u
    change P3 u - ⟪gradient ϕ zStar, P12 u⟫ = ⟪gvec, u⟫
    rw [hP3_apply, hP12_apply]
    dsimp only [gvec]
    rw [← Q.symm.inner_map_map, Q.symm_apply_apply]
    have hu_eq := (EuclideanSpace.appendCoord_dropLastCoord (N := 3) (by decide) (Q.symm u)).symm
    conv_rhs => rw [hu_eq]
    rw [inner_appendCoord_eq, inner_neg_left]
    change (Q.symm u) 2 - ⟪q, (Q.symm u).dropLastCoord⟫ =
      -⟪q, (Q.symm u).dropLastCoord⟫ + 1 * (Q.symm u) 2
    ring
  have hS_ne : fderiv ℝ S ξ ≠ 0 := by
    intro h0
    have h1 := congrArg (fun L : E3 →L[ℝ] ℝ ↦ L gvec) (hS_fd_ξ.symm.trans h0)
    change ⟪gvec, gvec⟫ = 0 at h1
    rw [real_inner_self_eq_norm_sq] at h1
    linarith [sq_pos_of_pos hgvec_pos]
  have hS_hess_ξ : ∀ u w : E3,
      fderiv ℝ (fderiv ℝ S) ξ u w = -⟪fderiv ℝ (gradient ϕ) zStar (P12 u), P12 w⟫ := by
    intro u w
    have hev : fderiv ℝ S =ᶠ[𝓝 ξ]
        fun x ↦ P3 - (InnerProductSpace.toDual ℝ E2 (gradient ϕ (P12 (x - p₀)))).comp P12 := by
      filter_upwards [hUcyl_open.mem_nhds hξ_Ucyl] with x hx using (hS_hasFDeriv x hx).fderiv
    rw [hev.fderiv_eq]
    have hgrad_diff : DifferentiableAt ℝ (gradient ϕ) zStar :=
      ((hϕ_cd.contDiffAt (isOpen_ball.mem_nhds hzStar)).gradient_right
        (m := 1) (by simp)).differentiableAt one_ne_zero
    have hgd : HasFDerivAt (gradient ϕ) (fderiv ℝ (gradient ϕ) zStar) (P12 (ξ - p₀)) := by
      rw [hP12_ξ]; exact hgrad_diff.hasFDerivAt
    have hP12_sub : HasFDerivAt (fun x : E3 ↦ P12 (x - p₀)) P12 ξ :=
      (P12.hasFDerivAt.comp ξ ((hasFDerivAt_id ξ).sub_const p₀)).congr_fderiv
        (ContinuousLinearMap.comp_id P12)
    have hcomp_grad : HasFDerivAt (fun x : E3 ↦ gradient ϕ (P12 (x - p₀)))
        ((fderiv ℝ (gradient ϕ) zStar).comp P12) ξ :=
      HasFDerivAt.comp (g := gradient ϕ) (f := fun x : E3 ↦ P12 (x - p₀)) ξ hgd hP12_sub
    let Tmap : E2 →L[ℝ] (E3 →L[ℝ] ℝ) :=
      (ContinuousLinearMap.compL ℝ E3 E2 ℝ).flip P12 ∘L
        (InnerProductSpace.toDual ℝ E2).toContinuousLinearMap
    have hsub_fd : HasFDerivAt
        (fun x : E3 ↦ P3 - Tmap (gradient ϕ (P12 (x - p₀))))
        (0 - (Tmap.comp ((fderiv ℝ (gradient ϕ) zStar).comp P12))) ξ :=
      (hasFDerivAt_const P3 ξ).sub (Tmap.hasFDerivAt.comp ξ hcomp_grad)
    change fderiv ℝ (fun x : E3 ↦ P3 - Tmap (gradient ϕ (P12 (x - p₀)))) ξ u w = _
    rw [hsub_fd.fderiv]
    simp [Tmap]
  have hg_dual : (InnerProductSpace.toDual ℝ E3).symm (fderiv ℝ S ξ) = gvec := by
    apply (InnerProductSpace.toDual ℝ E3).injective
    rw [LinearIsometryEquiv.apply_symm_apply, hS_fd_ξ]
    ext x; simp
  obtain ⟨φ, ν, hc, hSymm, heig⟩ :=
    SpaceForm.euclideanPrincipalCurvatures_spec K ξ (hsm.2.2 ξ hξ_fr)
  have hform := signedDist_hessian_shapeOperator_bg hS_cd hS_ne hS_mem hc
  let L : E2 →ₗ[ℝ] E2 := (P12.comp (fderiv ℝ φ 0)).toLinearMap
  let M_q : E2 →ₗ[ℝ] E2 :=
    LinearMap.id + ((InnerProductSpace.toDual ℝ E2 q).toLinearMap).smulRight q
  have hL_gram : ∀ v w : E2, ⟪v, w⟫ = ⟪M_q (L v), L w⟫ := by
    intro v w
    rcases hc with ⟨r', hr', _, _, _, _, _, _, _, _, hν_orth, hIso, _, _, _⟩
    have hν_eq : ν 0 = ‖gvec‖⁻¹ • gvec := by simpa [hg_dual] using hform.2.2.1
    have horth_u : ∀ z : E2, (Q.symm (fderiv ℝ φ 0 z)) 2 = ⟪q, L z⟫ := fun z ↦ by
      have h0 : ⟪fderiv ℝ φ 0 z, ν 0⟫ = 0 := (hν_orth 0 (mem_ball_self hr')).2 z
      rw [hν_eq, real_inner_smul_right, mul_eq_zero] at h0
      have hg0 : ⟪fderiv ℝ φ 0 z, gvec⟫ = 0 :=
        h0.resolve_left (inv_ne_zero hgvec_pos.ne')
      dsimp only [gvec] at hg0
      rw [← Q.symm.inner_map_map, Q.symm_apply_apply] at hg0
      have hz_eq := (EuclideanSpace.appendCoord_dropLastCoord (N := 3) (by decide)
        (Q.symm (fderiv ℝ φ 0 z))).symm
      rw [hz_eq, inner_appendCoord_eq, inner_neg_right] at hg0
      change -⟪(Q.symm (fderiv ℝ φ 0 z)).dropLastCoord, q⟫ +
        (Q.symm (fderiv ℝ φ 0 z)) 2 * 1 = 0 at hg0
      change (Q.symm (fderiv ℝ φ 0 z)) 2 = ⟪q, (Q.symm (fderiv ℝ φ 0 z)).dropLastCoord⟫
      rw [real_inner_comm]
      linarith
    rw [← hIso v w, ← Q.symm.inner_map_map]
    have hv_eq := (EuclideanSpace.appendCoord_dropLastCoord (N := 3) (by decide)
      (Q.symm (fderiv ℝ φ 0 v))).symm
    have hw_eq := (EuclideanSpace.appendCoord_dropLastCoord (N := 3) (by decide)
      (Q.symm (fderiv ℝ φ 0 w))).symm
    conv_lhs => rw [hv_eq, hw_eq]
    rw [inner_appendCoord_eq]
    change ⟪L v, L w⟫ + (Q.symm (fderiv ℝ φ 0 v)) 2 * (Q.symm (fderiv ℝ φ 0 w)) 2 = _
    rw [horth_u v, horth_u w]
    simp only [M_q, LinearMap.add_apply, LinearMap.id_apply, LinearMap.coe_smulRight,
      ContinuousLinearMap.coe_coe, InnerProductSpace.toDual_apply_apply,
      inner_add_left, real_inner_smul_left]
  have hL_id : LinearMap.adjoint L ∘ₗ M_q ∘ₗ L = LinearMap.id :=
    LinearMap.ext fun v ↦ ext_inner_right ℝ fun w ↦ by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.adjoint_inner_left,
        LinearMap.id_apply, ← hL_gram v w]
  have hdet_L_sq : L.det ^ 2 = (1 + ‖q‖ ^ 2)⁻¹ := by
    have h1 := congrArg LinearMap.det hL_id
    rw [LinearMap.det_comp, LinearMap.det_comp, det_adjoint_fin_two, LinearMap.det_id,
      show M_q.det = 1 + ‖q‖ ^ 2 from det_one_add_rankOne_fin_two q] at h1
    exact eq_inv_of_mul_eq_one_left (by linarith [h1] : L.det ^ 2 * (1 + ‖q‖ ^ 2) = 1)
  let B : E2 →ₗ[ℝ] E2 := (-fderiv ℝ (gradient ϕ) zStar).toLinearMap
  have hA_eq : TauCeti.shapeOperator φ 0 (-ν 0) =
      ‖gvec‖⁻¹ • (LinearMap.adjoint L ∘ₗ B ∘ₗ L) :=
    LinearMap.ext fun v ↦ ext_inner_right ℝ fun w ↦ by
      have hf := hform.2.2.2 v w
      rw [hg_dual, hS_hess_ξ] at hf
      rw [hf, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.comp_apply,
        real_inner_smul_left, LinearMap.adjoint_inner_left]
      simp [B, L, inner_neg_left]
  have hprod_eq : (∏ i : Fin 2, SpaceForm.euclideanPrincipalCurvatures K ξ i) =
      B.det / (1 + ‖q‖ ^ 2) ^ 2 := by
    rw [heig, ← det_symmetric_two_eq_prod_eigenvalues hSymm, hA_eq,
      LinearMap.det_smul, finrank_euclideanSpace_fin, LinearMap.det_comp,
      LinearMap.det_comp, det_adjoint_fin_two]
    have hinv_sq : (‖gvec‖⁻¹) ^ 2 = (1 + ‖q‖ ^ 2)⁻¹ := by rw [inv_pow, hgvec_norm_sq]
    rw [hinv_sq]
    have hL2 : L.det * (B.det * L.det) = B.det * L.det ^ 2 := by ring
    rw [hL2, hdet_L_sq]
    field_simp [show (1 + ‖q‖ ^ 2) ≠ 0 by positivity]
  have hB_pos_def : ∃ c₀ > 0, ∀ w : E2, c₀ * ‖w‖ ^ 2 ≤ ⟪(-fderiv ℝ (gradient ϕ) zStar) w, w⟫ := by
    have hL_inj : Injective L := fun u₁ u₂ h ↦ by
      have h0 : L (u₁ - u₂) = 0 := by rw [map_sub, h, sub_self]
      have hg := hL_gram (u₁ - u₂) (u₁ - u₂)
      rw [h0, map_zero, inner_zero_left, real_inner_self_eq_norm_sq] at hg
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hg))
    have hL_surj : Surjective L :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hL_inj
    let κ_min : ℝ := min (SpaceForm.euclideanPrincipalCurvatures K ξ 0)
      (SpaceForm.euclideanPrincipalCurvatures K ξ 1)
    have hκ_pos : 0 < κ_min := lt_min (hpos ξ hξ_fr 0) (hpos ξ hξ_fr 1)
    refine ⟨‖gvec‖ * κ_min / (1 + ‖q‖ ^ 2), by positivity, fun w ↦ ?_⟩
    obtain ⟨v, rfl⟩ := hL_surj w
    have hw_le : ‖L v‖ ^ 2 ≤ (1 + ‖q‖ ^ 2) * ‖v‖ ^ 2 := by
      have hg := hL_gram v v
      simp only [M_q, LinearMap.add_apply, LinearMap.id_apply, LinearMap.coe_smulRight,
        ContinuousLinearMap.coe_coe, InnerProductSpace.toDual_apply_apply,
        inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq] at hg
      have h1 : ‖L v‖ ^ 2 ≤ ‖v‖ ^ 2 := by nlinarith [sq_nonneg ⟪q, L v⟫]
      nlinarith [sq_nonneg ‖q‖, sq_nonneg ‖v‖]
    have hquad_A := shapeOperator_quad_lower_bound heig v
    have hAB : ‖gvec‖ * ⟪TauCeti.shapeOperator φ 0 (-ν 0) v, v⟫ =
        ⟪(-fderiv ℝ (gradient ϕ) zStar) (L v), L v⟫ := by
      rw [hA_eq, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.comp_apply,
        real_inner_smul_left, LinearMap.adjoint_inner_left, ← mul_assoc,
        mul_inv_cancel₀ hgvec_pos.ne', one_mul]
      rfl
    rw [← hAB, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    calc ‖gvec‖ * κ_min * ‖L v‖ ^ 2
        ≤ ‖gvec‖ * κ_min * ((1 + ‖q‖ ^ 2) * ‖v‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hw_le (by positivity)
      _ = (‖gvec‖ * (κ_min * ‖v‖ ^ 2)) * (1 + ‖q‖ ^ 2) := by ring
      _ ≤ (‖gvec‖ * ⟪TauCeti.shapeOperator φ 0 (-ν 0) v, v⟫) * (1 + ‖q‖ ^ 2) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hquad_A hgvec_pos.le) (by positivity)
  refine ⟨hξ_fr, fun {φ' ν'} hc' ↦ ?_, hB_pos_def, ?_, hprod_eq⟩
  · have hform' := signedDist_hessian_shapeOperator_bg hS_cd hS_ne hS_mem hc'
    have hν0 := hform'.2.2.1
    rwa [hg_dual, hgvec_norm] at hν0
  · have hprod_pos : 0 < ∏ i : Fin 2, SpaceForm.euclideanPrincipalCurvatures K ξ i := by
      rw [Fin.prod_univ_two]
      exact mul_pos (hpos ξ hξ_fr 0) (hpos ξ hξ_fr 1)
    rw [hprod_eq] at hprod_pos
    exact (div_pos_iff_of_pos_right (by positivity : 0 < (1 + ‖q‖ ^ 2) ^ 2)).mp hprod_pos

/-! ### 2. Strict Uniqueness of Support Points and Outward Normal Alignment -/

/-- Any point of a convex body `K ⊂ ℝ³` attaining `K.innerSupportFun u` for `u ≠ 0` lies on
`frontier K`. -/
theorem support_point_mem_frontier {K : ConvexBody (EuclideanSpace ℝ (Fin 3))}
    {p u : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ K) (hatt : ⟪p, u⟫ = K.innerSupportFun u) (hu : u ≠ 0) :
    p ∈ frontier (K : Set (EuclideanSpace ℝ (Fin 3))) := by
  refine ⟨subset_closure hp, fun hp_int ↦ ?_⟩
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp_int)
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  let v : E3 := p + ((r / 2) / ‖u‖) • u
  have hv_ball : v ∈ ball p r := by
    rw [mem_ball, dist_eq_norm, show v - p = ((r / 2) / ‖u‖) • u by dsimp [v]; abel,
      norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hu_pos.ne']
    linarith
  have hv_le := K.inner_le_innerSupportFun u (hball hv_ball)
  have hv_eq : ⟪v, u⟫ = ⟪p, u⟫ + (r / 2) * ‖u‖ := by
    simp only [v, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    field_simp [hu_pos.ne']
  linarith [mul_pos (half_pos hr) hu_pos]

private lemma outward_normal_eq_unit_of_support {K : ConvexBody E3}
    {p u : E3} (hatt : ⟪p, u⟫ = K.innerSupportFun u) (hu : ‖u‖ = 1)
    {φ ν : E2 → SpaceForm.EuclideanAmbient 2}
    (hc : SpaceForm.IsEuclideanBoundaryChart (K : Set E3) p φ ν) :
    ν 0 = u := by
  rcases hc with ⟨r, hr, δ, hδ, _, _, _, hφ0, hφd, _, hν_orth, hIso, _, _, hmem⟩
  have hInj := inj_of_fderiv_iso_bg hIso
  have hφ1 : DifferentiableAt ℝ φ 0 :=
    (hφd.contDiffAt (ball_mem_nhds 0 hr)).differentiableAt (by simp)
  have hu_orth : u ∈ (fderiv ℝ φ 0).rangeᗮ := by
    rintro _ ⟨v, rfl⟩
    let g : ℝ → ℝ := fun t ↦ ⟪φ (t • v), u⟫ - ⟪p, u⟫
    have hg_diff : HasDerivAt g ⟪fderiv ℝ φ 0 v, u⟫ 0 := by
      have hφ_at : HasFDerivAt φ (fderiv ℝ φ 0) ((0 : ℝ) • v) := by
        rw [zero_smul]; exact hφ1.hasFDerivAt
      have h1 : HasDerivAt (fun t : ℝ ↦ φ (t • v)) (fderiv ℝ φ 0 v) 0 :=
        (hφ_at.comp_hasDerivAt 0 ((hasDerivAt_id (0 : ℝ)).smul_const v)).congr_deriv (by simp)
      have h2 := ((innerSL ℝ u).hasFDerivAt.comp_hasDerivAt 0 h1).sub_const ⟪p, u⟫
      have h3 := h2.congr_deriv (by rw [innerSL_apply_apply, real_inner_comm])
      exact h3.congr_of_eventuallyEq
        (Eventually.of_forall fun t ↦ by simp [g, real_inner_comm])
    have hg0 : g 0 = 0 := by simp [g, hφ0]
    have hle : ∀ᶠ t : ℝ in 𝓝 0, g t ≤ 0 := by
      have htend : Tendsto (fun t : ℝ ↦ t • v) (𝓝 0) (𝓝 0) := by
        have hcont : Continuous (fun t : ℝ ↦ t • v) := by fun_prop
        simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto
      filter_upwards [htend.eventually (ball_mem_nhds 0 hr)] with t ht
      have hmem_t : φ (t • v) ∈ K := by
        simpa using (hmem (t • v) ht 0 ⟨neg_lt_zero.mpr hδ, hδ⟩).mpr le_rfl
      dsimp only [g]
      linarith [K.inner_le_innerSupportFun u hmem_t, hatt]
    have hge0 : 0 ≤ ⟪fderiv ℝ φ 0 v, u⟫ := by
      refine ge_of_tendsto hg_diff.tendsto_slope_zero_left ?_
      filter_upwards [show ∀ᶠ t : ℝ in 𝓝[<] 0, t < 0 from self_mem_nhdsWithin,
        hle.filter_mono nhdsWithin_le_nhds] with t ht hgt
      rw [zero_add, hg0, sub_zero, smul_eq_mul]
      exact mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.mpr ht.le) hgt
    have hle0 : ⟪fderiv ℝ φ 0 v, u⟫ ≤ 0 := by
      refine le_of_tendsto hg_diff.tendsto_slope_zero_right ?_
      filter_upwards [show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin,
        hle.filter_mono nhdsWithin_le_nhds] with t ht hgt
      rw [zero_add, hg0, sub_zero, smul_eq_mul]
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr ht.le) hgt
    exact le_antisymm hle0 hge0
  have hν_mem : ν 0 ∈ (fderiv ℝ φ 0).rangeᗮ := by
    rintro _ ⟨v, rfl⟩; exact (hν_orth 0 (mem_ball_self hr)).2 v
  have hν_norm : ‖ν 0‖ = 1 := (hν_orth 0 (mem_ball_self hr)).1
  have hdim_orth : Module.finrank ℝ (fderiv ℝ φ 0).rangeᗮ = 1 := by
    have h1 := (fderiv ℝ φ 0).range.finrank_add_finrank_orthogonal
    have hdom : Module.finrank ℝ (fderiv ℝ φ 0).range = 2 := by
      rw [LinearMap.finrank_range_of_inj hInj, finrank_euclideanSpace_fin]
    have hamb : Module.finrank ℝ (SpaceForm.EuclideanAmbient 2) = 3 := finrank_euclideanSpace_fin
    omega
  have hspan : Submodule.span ℝ {ν 0} = (fderiv ℝ φ 0).rangeᗮ :=
    Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (singleton_subset_iff.mpr hν_mem))
      (by rw [finrank_span_singleton (fun h0 ↦ by simp [h0] at hν_norm), hdim_orth])
  rcases Submodule.mem_span_singleton.mp (hspan ▸ hu_orth) with ⟨c, hc_eq⟩
  have hc_sq : c ^ 2 = 1 := by
    have h := congrArg (fun x ↦ ‖x‖ ^ 2) hc_eq
    rw [norm_smul, hν_norm, mul_one, hu, one_pow, Real.norm_eq_abs, sq_abs] at h; exact h
  have hc_nn : 0 ≤ c := by
    let s₀ : ℝ := δ / 2
    have hs₀_pos : 0 < s₀ := half_pos hδ
    have hin_mem : p - s₀ • ν 0 ∈ K := by
      have := (hmem 0 (mem_ball_self hr) (-s₀)
        ⟨by dsimp [s₀]; linarith, by dsimp [s₀]; linarith⟩).mpr (by linarith)
      simpa [hφ0, sub_eq_add_neg, neg_smul] using this
    have hle := K.inner_le_innerSupportFun u hin_mem
    rw [← hatt, inner_sub_left, real_inner_smul_left, ← hc_eq, real_inner_smul_right,
      real_inner_smul_right, real_inner_self_eq_norm_sq, hν_norm, one_pow, mul_one] at hle
    nlinarith
  have hc1 : c = 1 := by nlinarith
  rw [← hc_eq, hc1, one_smul]

private lemma outward_normal_implies_support {K : ConvexBody E3}
    {p u : E3} (hp : p ∈ K) {φ ν : E2 → SpaceForm.EuclideanAmbient 2}
    (hc : SpaceForm.IsEuclideanBoundaryChart (K : Set E3) p φ ν) (hν : ν 0 = u) :
    ⟪p, u⟫ = K.innerSupportFun u := by
  obtain ⟨x, hx, hxu⟩ := K.exists_mem_inner_eq_innerSupportFun u
  refine le_antisymm (K.inner_le_innerSupportFun u hp) ?_
  rw [← hxu]
  obtain ⟨S, _, _, hS0, hS_fd, hS_mem⟩ := exists_boundaryChart_signedDist_bg hc
  let γ : ℝ → SpaceForm.EuclideanAmbient 2 := fun t ↦ p + t • (x - p)
  have hγ : HasDerivAt γ (x - p) 0 :=
    (((hasDerivAt_id (0 : ℝ)).smul_const (x - p)).const_add p).congr_deriv (one_smul ℝ _)
  have hSγ : HasDerivAt (S ∘ γ) ⟪u, x - p⟫ 0 := by
    have hfd : HasFDerivAt S (innerSL ℝ u) (γ 0) := by simpa [γ, hν] using hS_fd
    exact (hfd.comp_hasDerivAt 0 hγ).congr_deriv (by simp)
  have hle : ∀ᶠ t : ℝ in 𝓝[>] 0, (S ∘ γ) t ≤ 0 := by
    have htend : Tendsto γ (𝓝[>] 0) (𝓝 p) := by
      simpa [γ] using hγ.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    filter_upwards [Ioo_mem_nhdsGT one_pos, htend.eventually hS_mem] with t ht ht_iff
    have hmem_t : γ t ∈ K := by
      have heq : γ t = (1 - t) • p + t • x := by dsimp [γ]; module
      rw [heq]
      exact K.convex hp hx (by linarith [ht.2]) ht.1.le (by ring)
    exact ht_iff.mp hmem_t
  have h0 : (S ∘ γ) 0 = 0 := by simpa [γ] using hS0
  have hderiv_le : ⟪u, x - p⟫ ≤ 0 := by
    refine le_of_tendsto hSγ.tendsto_slope_zero_right ?_
    filter_upwards [show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin, hle] with t ht hgt
    rw [zero_add, h0, sub_zero, smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr ht.le) hgt
  rw [inner_sub_right, real_inner_comm x u, real_inner_comm p u] at hderiv_le
  linarith

/-- **Uniqueness of boundary support points**: for a smooth convex body `K ⊂ ℝ³` with strictly
positive principal curvatures everywhere on `frontier K`, at most one point `p ∈ K` achieves
`⟪p, u⟫ = K.innerSupportFun u` in any nonzero direction `u ≠ 0`. -/
theorem unique_support_point_of_strictConvex {K : ConvexBody (EuclideanSpace ℝ (Fin 3))}
    (hsm : SpaceForm.IsSmoothEuclideanDomain (K : Set (EuclideanSpace ℝ (Fin 3))))
    (hpos : ∀ p ∈ frontier (K : Set (EuclideanSpace ℝ (Fin 3))),
      ∀ i : Fin 2, 0 < SpaceForm.euclideanPrincipalCurvatures
        (K : Set (EuclideanSpace ℝ (Fin 3))) p i)
    {p₁ p₂ u : EuclideanSpace ℝ (Fin 3)} (hu : u ≠ 0)
    (hp₁ : p₁ ∈ K) (h₁ : ⟪p₁, u⟫ = K.innerSupportFun u)
    (hp₂ : p₂ ∈ K) (h₂ : ⟪p₂, u⟫ = K.innerSupportFun u) :
    p₁ = p₂ := by
  let m₀ : E3 := (1 / 2 : ℝ) • p₁ + (1 / 2 : ℝ) • p₂
  have hm₀_K : m₀ ∈ K := K.convex hp₁ hp₂ (by norm_num) (by norm_num) (by norm_num)
  have hm₀_att : ⟪m₀, u⟫ = K.innerSupportFun u := by
    simp only [m₀, inner_add_left, real_inner_smul_left, h₁, h₂]; ring
  have hm₀_fr : m₀ ∈ frontier (K : Set E3) := support_point_mem_frontier hm₀_K hm₀_att hu
  obtain ⟨φ, ν, hc, hSymm, heig⟩ :=
    SpaceForm.euclideanPrincipalCurvatures_spec (K : Set E3) m₀ (hsm.2.2 m₀ hm₀_fr)
  obtain ⟨S, hS_cd, _, hS0, hS_fd, hS_mem⟩ := exists_boundaryChart_signedDist_bg hc
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  let u_unit : E3 := ‖u‖⁻¹ • u
  have hu_unit_norm : ‖u_unit‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le), inv_mul_cancel₀ hu_pos.ne']
  have hm₀_unit : ⟪m₀, u_unit⟫ = K.innerSupportFun u_unit := by
    rw [real_inner_smul_right, hm₀_att,
      K.innerSupportFun_smul_of_nonneg u (inv_nonneg.mpr hu_pos.le)]
  have hν_eq : ν 0 = u_unit := outward_normal_eq_unit_of_support hm₀_unit hu_unit_norm hc
  let d : SpaceForm.EuclideanAmbient 2 := p₁ - m₀
  have hd_orth : ⟪d, ν 0⟫ = 0 := by
    rw [hν_eq]
    dsimp only [d, m₀, u_unit]
    rw [inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_right, h₁, h₂]
    ring
  have hc_save := hc
  rcases hc with ⟨r, hr, δ, hδ, _, _, _, _, _, _, hν_orth, hIso, _, _, _⟩
  have hInj := inj_of_fderiv_iso_bg hIso
  have hν_norm : ‖ν 0‖ = 1 := (hν_orth 0 (mem_ball_self hr)).1
  have hrange : (fderiv ℝ φ 0).range = (ℝ ∙ ν 0)ᗮ := by
    have hle : (fderiv ℝ φ 0).range ≤ (ℝ ∙ ν 0)ᗮ := by
      rintro _ ⟨v, rfl⟩
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
      exact (hν_orth 0 (mem_ball_self hr)).2 v
    refine Submodule.eq_of_le_of_finrank_eq hle ?_
    have h1 := (ℝ ∙ ν 0).finrank_add_finrank_orthogonal
    rw [finrank_span_singleton (fun h0 ↦ by simp [h0] at hν_norm)] at h1
    have hdom : Module.finrank ℝ (fderiv ℝ φ 0).range = 2 := by
      rw [LinearMap.finrank_range_of_inj hInj, finrank_euclideanSpace_fin]
    have hamb : Module.finrank ℝ (SpaceForm.EuclideanAmbient 2) = 3 := finrank_euclideanSpace_fin
    omega
  obtain ⟨v, hv⟩ : d ∈ (fderiv ℝ φ 0).range := by
    rw [hrange, Submodule.mem_orthogonal_singleton_iff_inner_left]; exact hd_orth
  let aff : ℝ → SpaceForm.EuclideanAmbient 2 := fun t ↦ m₀ + t • d
  let g : ℝ → ℝ := fun t ↦ S (aff t)
  have haff0 : aff 0 = m₀ := by simp [aff]
  have hg2 : ContDiffAt ℝ 2 g 0 := by
    have hS2 : ContDiffAt ℝ 2 S (aff 0) := haff0.symm ▸ (hS_cd.of_le (by simp))
    exact hS2.comp 0
      (contDiffAt_const.add ((contDiffAt_id (𝕜 := ℝ) (E := ℝ)).smul contDiffAt_const))
  have hg0 : g 0 = 0 := by simp [g, haff0, hS0]
  have hseg_K : ∀ t ∈ Icc (-1 : ℝ) 1, aff t ∈ K := fun t ht ↦ by
    have heq : aff t = ((1 + t) / 2) • p₁ + ((1 - t) / 2) • p₂ := by
      dsimp only [aff, m₀, d]; module
    rw [heq]
    exact K.convex hp₁ hp₂ (by linarith [ht.1]) (by linarith [ht.2]) (by ring)
  have haff_cont : Continuous aff := by fun_prop
  have hle : ∀ᶠ t : ℝ in 𝓝 0, g t ≤ 0 := by
    have htend : Tendsto aff (𝓝 0) (𝓝 m₀) := by
      simpa [haff0] using (haff_cont.continuousAt (x := (0 : ℝ))).tendsto
    filter_upwards [Icc_mem_nhds (by norm_num : (-1 : ℝ) < 0) zero_lt_one,
      htend.eventually hS_mem] with t ht ht_iff
    exact ht_iff.mp (hseg_K t ht)
  have hg''_le : deriv (deriv g) 0 ≤ 0 := by
    by_contra hgt; push Not at hgt
    have hg1 : HasDerivAt g (deriv g 0) 0 := (hg2.differentiableAt (by simp)).hasDerivAt
    have hg'0 : deriv g 0 = 0 := by
      have hge' : 0 ≤ deriv g 0 := by
        refine ge_of_tendsto hg1.tendsto_slope_zero_left ?_
        filter_upwards [show ∀ᶠ t : ℝ in 𝓝[<] 0, t < 0 from self_mem_nhdsWithin,
          hle.filter_mono nhdsWithin_le_nhds] with t ht hgt'
        rw [zero_add, hg0, sub_zero, smul_eq_mul]
        exact mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.mpr ht.le) hgt'
      have hle' : deriv g 0 ≤ 0 := by
        refine le_of_tendsto hg1.tendsto_slope_zero_right ?_
        filter_upwards [show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin,
          hle.filter_mono nhdsWithin_le_nhds] with t ht hgt'
        rw [zero_add, hg0, sub_zero, smul_eq_mul]
        exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr ht.le) hgt'
      linarith
    have hg'1 : HasDerivAt (deriv g) (deriv (deriv g) 0) 0 := by
      have h2_eq : ((1 : ℕ) : WithTop ℕ∞) + 1 ≤ 2 := by norm_num
      have hfd : HasDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) 0 1) 0 :=
        ((hg2.fderiv_right (m := 1) h2_eq).differentiableAt (by simp)).hasDerivAt
      have h1 := hfd.clm_apply (hasDerivAt_const (0 : ℝ) (1 : ℝ))
      have hfun : (fun t ↦ fderiv ℝ g t 1) = deriv g := funext fun _ ↦ rfl
      rw [hfun] at h1; exact h1.differentiableAt.hasDerivAt
    have hderiv_pos : ∀ᶠ t in 𝓝[>] 0, 0 < deriv g t := by
      have hlt := hg'1.tendsto_slope_zero_right.eventually (Ioi_mem_nhds hgt)
      filter_upwards [show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin, hlt] with t ht hlt'
      rw [zero_add, hg'0, sub_zero, smul_eq_mul] at hlt'
      exact pos_of_mul_pos_right hlt' (inv_nonneg.mpr ht.le)
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp
      ((eventually_nhdsWithin_iff.mp hderiv_pos).and (hle.and (hg2.eventually (by simp))))
    have hdiff_on : ∀ t ∈ Icc (0 : ℝ) (ε / 2), HasDerivAt g (deriv g t) t := fun t ht ↦
      ((hball (by rw [mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]; linarith [ht.2]))
        |>.2.2.differentiableAt (by simp)).hasDerivAt
    obtain ⟨c, hc_in, hslope⟩ := exists_hasDerivAt_eq_slope g (deriv g) (half_pos hε)
      (fun t ht ↦ (hdiff_on t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ hdiff_on t ⟨ht.1.le, ht.2.le⟩)
    have hderiv_c : 0 < deriv g c :=
      (hball (by rw [mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hc_in.1.le]
                 linarith [hc_in.2])).1 hc_in.1
    have hgt_le : g (ε / 2) ≤ 0 :=
      (hball (by rw [mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg (half_pos hε).le]
                 linarith)).2.1
    rw [hg0, sub_zero, sub_zero] at hslope
    have hmul : g (ε / 2) = deriv g c * (ε / 2) := by
      field_simp [(half_pos hε).ne'] at hslope ⊢; linarith
    linarith [mul_pos hderiv_c (half_pos hε)]
  have hg''_eq : deriv (deriv g) 0 = fderiv ℝ (fderiv ℝ S) m₀ d d := by
    have hS2 : ContDiffAt ℝ 2 S m₀ := hS_cd.of_le (by simp)
    have htend0 : Tendsto aff (𝓝 0) (𝓝 m₀) := by
      simpa [haff0] using (haff_cont.continuousAt (x := (0 : ℝ))).tendsto
    have hS_ev : ∀ᶠ t : ℝ in 𝓝 0, ContDiffAt ℝ 2 S (aff t) :=
      htend0.eventually (hS2.eventually (by simp))
    have hdg : deriv g =ᶠ[𝓝 0] fun t ↦ fderiv ℝ S (aff t) d := by
      filter_upwards [hS_ev] with t ht
      exact ((ht.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
        (((hasDerivAt_id t).smul_const d).const_add m₀ |>.congr_deriv (one_smul ℝ d))).deriv
    have h2_eq : ((1 : ℕ) : WithTop ℕ∞) + 1 ≤ 2 := by norm_num
    have hfd1 : HasDerivAt (fun t : ℝ ↦ fderiv ℝ S (aff t)) (fderiv ℝ (fderiv ℝ S) m₀ d) 0 := by
      have h1 : HasFDerivAt (fderiv ℝ S) (fderiv ℝ (fderiv ℝ S) m₀) (aff 0) :=
        haff0.symm ▸ ((hS2.fderiv_right (m := 1) h2_eq).differentiableAt (by simp)).hasFDerivAt
      exact h1.comp_hasDerivAt 0
        (((hasDerivAt_id (0 : ℝ)).smul_const d).const_add m₀ |>.congr_deriv (one_smul ℝ d))
    have hclm : HasDerivAt (fun t : ℝ ↦ fderiv ℝ S (aff t) d)
        (fderiv ℝ (fderiv ℝ S) m₀ d d) 0 := by
      simpa using hfd1.clm_apply (hasDerivAt_const (0 : ℝ) d)
    rw [hdg.deriv_eq, hclm.deriv]
  have hS_ne : fderiv ℝ S m₀ ≠ 0 := by
    intro h0
    have h1 := congrArg (fun L : SpaceForm.EuclideanAmbient 2 →L[ℝ] ℝ ↦ L (ν 0))
      (hS_fd.fderiv.symm.trans h0)
    change ⟪ν 0, ν 0⟫ = 0 at h1
    rw [real_inner_self_eq_norm_sq, hν_norm, one_pow] at h1
    exact one_ne_zero h1
  have hform := signedDist_hessian_shapeOperator_bg hS_cd hS_ne hS_mem hc_save
  have hg_norm1 :
      ‖(InnerProductSpace.toDual ℝ (SpaceForm.EuclideanAmbient 2)).symm (fderiv ℝ S m₀)‖ = 1 := by
    rw [(InnerProductSpace.toDual ℝ _).symm.norm_map, hS_fd.fderiv]
    have : innerSL ℝ (ν 0) = InnerProductSpace.toDual ℝ _ (ν 0) := by ext; simp
    rw [this, (InnerProductSpace.toDual ℝ _).norm_map, hν_norm]
  have hquad_eq : ⟪TauCeti.shapeOperator φ 0 (-ν 0) v, v⟫ = fderiv ℝ (fderiv ℝ S) m₀ d d := by
    have hsp := hform.2.2.2 v v
    change fderiv ℝ φ 0 v = d at hv
    rwa [hg_norm1, inv_one, one_mul, hv] at hsp
  have hc_lo_pos : 0 < min (SpaceForm.euclideanPrincipalCurvatures (K : Set E3) m₀ 0)
      (SpaceForm.euclideanPrincipalCurvatures (K : Set E3) m₀ 1) :=
    lt_min (hpos m₀ hm₀_fr 0) (hpos m₀ hm₀_fr 1)
  have hquad_lb := shapeOperator_quad_lower_bound heig v
  have hv0 : ‖v‖ ^ 2 ≤ 0 := by nlinarith [hc_lo_pos, hquad_lb, hquad_eq, hg''_eq, hg''_le]
  have hv_eq0 : v = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hv0 (sq_nonneg _)))
  have hd0 : d = 0 := by rw [← hv, hv_eq0, map_zero]
  dsimp only [d, m₀] at hd0
  have hsub0 : (1 / 2 : ℝ) • (p₁ - p₂) = 0 := by
    calc (1 / 2 : ℝ) • (p₁ - p₂) = p₁ - ((1 / 2 : ℝ) • p₁ + (1 / 2 : ℝ) • p₂) := by module
      _ = 0 := hd0
  exact sub_eq_zero.mp ((smul_eq_zero.mp hsub0).resolve_left (by norm_num))

/-! ### 3. Strongly Concave Local Boundary Graphs and Critical-Point Identification -/

/-- **Local strongly concave boundary-graph cylinder with Morse expansion**: around every
`p₀ ∈ frontier K`, there exist an orthonormal frame `Q`, radii `0 < η < r` and `δ > 0`, `c₀ > 0`,
and a smooth function `ϕ : E2 → ℝ` representing `K` locally by `s ≤ ϕ z` with `‖∇ϕ‖ ≤ 1/4`,
`-∇²ϕ ⪰ c₀ I₂`, and a uniform `O(lam⁻²)` two-dimensional Morse stationary-phase bound on
`closedBall 0 (η / 2)`. -/
theorem exists_local_convex_boundary_graph {K : ConvexBody (EuclideanSpace ℝ (Fin 3))}
    (hsm : SpaceForm.IsSmoothEuclideanDomain (K : Set (EuclideanSpace ℝ (Fin 3))))
    (hpos : ∀ p ∈ frontier (K : Set (EuclideanSpace ℝ (Fin 3))),
      ∀ i : Fin 2, 0 < SpaceForm.euclideanPrincipalCurvatures
        (K : Set (EuclideanSpace ℝ (Fin 3))) p i)
    {p₀ : EuclideanSpace ℝ (Fin 3)}
    (hp₀ : p₀ ∈ frontier (K : Set (EuclideanSpace ℝ (Fin 3)))) :
    ∃ (Q : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
      (r η δ c₀ : ℝ) (ϕ : EuclideanSpace ℝ (Fin 2) → ℝ),
      0 < r ∧ η ∈ Ioo 0 r ∧ 0 < δ ∧ 0 < c₀ ∧
      ContDiffOn ℝ ∞ ϕ (ball 0 r) ∧ ϕ 0 = 0 ∧ gradient ϕ 0 = 0 ∧
      (∀ z ∈ ball 0 η, ‖gradient ϕ z‖ ≤ 1 / 4) ∧
      (∀ z ∈ ball 0 r, ϕ z ∈ Ioo (-3 * δ / 4) (3 * δ / 4)) ∧
      (∀ z ∈ ball 0 η, ∀ v : EuclideanSpace ℝ (Fin 2),
        c₀ * ‖v‖ ^ 2 ≤ ⟪(-fderiv ℝ (gradient ϕ) z) v, v⟫) ∧
      (∀ z ∈ ball 0 r, ∀ s ∈ Ioo (-δ) δ,
        p₀ + Q (EuclideanSpace.appendCoord (N := 3) z s) ∈ K ↔ s ≤ ϕ z) ∧
      (∀ {a : EuclideanSpace ℝ (Fin 2) → ℂ},
        ContDiff ℝ ∞ a → tsupport a ⊆ closedBall 0 (η / 2) →
        ∃ C_morse > 0, ∀ (μ : EuclideanSpace ℝ (Fin 2)) (σ : ℝ),
          (σ = 1 ∨ σ = -1) → ∀ ⦃lam : ℝ⦄, 1 ≤ lam →
            (∀ zStar ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) η,
              gradient (fun z ↦ -ϕ z) zStar = μ →
              ‖(∫ z : EuclideanSpace ℝ (Fin 2),
                  Complex.exp (Complex.I * ((σ * lam * (-ϕ z - ⟪μ, z⟫_ℝ) : ℝ) : ℂ)) * a z) -
                Complex.exp (Complex.I * ((σ * lam * (-ϕ zStar - ⟪μ, zStar⟫_ℝ) : ℝ) : ℂ)) *
                  ((2 * Real.pi * Complex.I * (σ : ℂ)) /
                    ((lam : ℂ) *
                      (Real.sqrt (fderiv ℝ (gradient (fun z ↦ -ϕ z)) zStar).toLinearMap.det :
                        ℂ))) * a zStar‖ ≤ C_morse / lam ^ 2) ∧
            (μ ∉ (gradient (fun z ↦ -ϕ z)) '' ball 0 η →
              ‖∫ z : EuclideanSpace ℝ (Fin 2),
                  Complex.exp (Complex.I * ((σ * lam * (-ϕ z - ⟪μ, z⟫_ℝ) : ℝ) : ℂ)) * a z‖ ≤
                C_morse / lam ^ 2)) := by
  obtain ⟨φ₀, ν₀, hc₀⟩ := hsm.2.2 p₀ hp₀
  obtain ⟨S₀, _, hS₀_ev, hS₀0, hS₀_fd, hS₀_mem⟩ := exists_boundaryChart_signedDist_bg hc₀
  obtain ⟨ε₀, hε₀, hball_S₀⟩ :=
    Metric.mem_nhds_iff.mp (hS₀_ev.and hS₀_mem)
  obtain ⟨χ, hχ_cd, _, hχ_supp, _, hχ_one⟩ :=
    EuclideanSpace.exists_smooth_cutoff_of_isCompact_subset_isOpen
      (isCompact_closedBall p₀ (ε₀ / 2)) isOpen_ball (closedBall_subset_ball (half_lt_self hε₀))
  let F : E3 → ℝ := fun x ↦ χ x * S₀ x
  have hF_cd : ContDiff ℝ ∞ F := by
    rw [contDiff_iff_contDiffAt]; intro x
    by_cases hx : x ∈ tsupport χ
    · exact hχ_cd.contDiffAt.mul ((hball_S₀ (hχ_supp hx)).1)
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hx] with y hy
      simp [F, image_eq_zero_of_notMem_tsupport hy]
  have hF_eq_nhds : F =ᶠ[𝓝 p₀] S₀ := by
    filter_upwards [ball_mem_nhds p₀ (half_pos hε₀)] with x hx
    simp [F, hχ_one x (ball_subset_closedBall hx)]
  have hFp₀ : F p₀ = 0 := by rw [hF_eq_nhds.eq_of_nhds, hS₀0]
  have hgradF : gradient F p₀ = ν₀ 0 := by
    apply (InnerProductSpace.toDual ℝ E3).injective
    rw [toDual_gradient, hF_eq_nhds.fderiv_eq, hS₀_fd.fderiv]
    ext u; simp
  have hν₀_norm : ‖ν₀ 0‖ = 1 := by
    rcases hc₀ with ⟨r, hr, _, _, _, _, _, _, _, _, hν, _⟩
    exact (hν 0 (mem_ball_self hr)).1
  have hgradF_ne : gradient F p₀ ≠ 0 := fun h0 ↦ by
    rw [hgradF] at h0; rw [h0, norm_zero] at hν₀_norm; exact zero_ne_one hν₀_norm
  obtain ⟨Q, r₁, δ₁, _, _, ϕ₂, hr₁, hδ₁, _, _, hQ_lu, hϕ₂_cd, hϕ₂0, hgrad_ϕ₂0, hF_zero,
      _, _, _, _⟩ :=
    EuclideanSpace.exists_local_parametric_graph (N := 3) (by decide) hF_cd hFp₀ hgradF_ne
  have hQ_single : Q (EuclideanSpace.single 2 1) = ν₀ 0 := by
    have hidx : (⟨3 - 1, by decide⟩ : Fin 3) = 2 := rfl
    rw [← hidx, hQ_lu, EuclideanSpace.levelUnitNormal_def, hgradF, hν₀_norm, inv_one, one_smul]
  let ϕ₀ : E2 → ℝ := fun z ↦ ϕ₂ z 0
  have hϕ₀_cd : ContDiffOn ℝ ∞ ϕ₀ (ball 0 r₁) :=
    hϕ₂_cd.comp (contDiff_id.prodMk contDiff_const).contDiffOn
      fun z hz ↦ ⟨hz, neg_lt_zero.mpr hδ₁, hδ₁⟩
  let mapQ : E2 × ℝ → E3 := fun p ↦ p₀ + Q (EuclideanSpace.appendCoord (N := 3) p.1 p.2)
  have hmapQ_cont : Continuous mapQ :=
    continuous_const.add (Q.continuous.comp
      (EuclideanSpace.appendCoordEquiv (N := 3) (by decide)).continuous)
  have hgradF_cont : Continuous (gradient F) :=
    (InnerProductSpace.toDual ℝ E3).symm.continuous.comp
      (hF_cd.fderiv_right (m := 1) (by simp)).continuous
  have hds_cont : Continuous (fun p : E2 × ℝ ↦
      ⟪gradient F (mapQ p), Q (EuclideanSpace.single 2 1)⟫) :=
    (hgradF_cont.comp hmapQ_cont).inner continuous_const
  have hopen_box : IsOpen (mapQ ⁻¹' ball p₀ (ε₀ / 2) ∩
      {p : E2 × ℝ | 0 < ⟪gradient F (mapQ p), Q (EuclideanSpace.single 2 1)⟫}) :=
    (isOpen_ball.preimage hmapQ_cont).inter (isOpen_lt continuous_const hds_cont)
  have h00_mem : ((0 : E2), (0 : ℝ)) ∈ mapQ ⁻¹' ball p₀ (ε₀ / 2) ∩
      {p : E2 × ℝ | 0 < ⟪gradient F (mapQ p), Q (EuclideanSpace.single 2 1)⟫} := by
    refine ⟨by simp [mapQ, half_pos hε₀], ?_⟩
    change 0 < ⟪gradient F (mapQ (0, 0)), Q (EuclideanSpace.single 2 1)⟫
    simp [mapQ, EuclideanSpace.appendCoord_zero_zero, hgradF, hQ_single, hν₀_norm]
  obtain ⟨δ₂, hδ₂_pos, hbox_sub⟩ := Metric.mem_nhds_iff.mp (hopen_box.mem_nhds h00_mem)
  have hϕ₀_cont0 : ContinuousAt ϕ₀ 0 := (hϕ₀_cd.contDiffAt (ball_mem_nhds 0 hr₁)).continuousAt
  have hϕ₀_ev : ∀ᶠ z in 𝓝 (0 : E2), ϕ₀ z ∈ Ioo (-3 * δ₂ / 4) (3 * δ₂ / 4) :=
    hϕ₀_cont0.tendsto.eventually
      (by rw [show ϕ₀ 0 = 0 from hϕ₂0]
          exact Ioo_mem_nhds (by linarith) (by linarith))
  obtain ⟨r_b, hrb_pos, hrb_sub⟩ := Metric.mem_nhds_iff.mp hϕ₀_ev
  let r₂ : ℝ := min (r₁ / 2) (min δ₂ r_b)
  have hr₂_pos : 0 < r₂ := lt_min (half_pos hr₁) (lt_min hδ₂_pos hrb_pos)
  have hr₂_lt : r₂ < r₁ := (min_le_left _ _).trans_lt (half_lt_self hr₁)
  have hϕ₀_bd2 : ∀ z ∈ ball 0 r₂, ϕ₀ z ∈ Ioo (-3 * δ₂ / 4) (3 * δ₂ / 4) := fun z hz ↦
    hrb_sub (ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hz)
  have hϕ₀_bd2' : ∀ z ∈ ball 0 r₂, ϕ₀ z ∈ Ioo (-δ₂) δ₂ := fun z hz ↦
    ⟨by linarith [(hϕ₀_bd2 z hz).1], by linarith [(hϕ₀_bd2 z hz).2]⟩
  have hmem_box : ∀ z ∈ ball (0 : E2) δ₂, ∀ t ∈ Ioo (-δ₂) δ₂,
      mapQ (z, t) ∈ ball p₀ (ε₀ / 2) ∧
        0 < ⟪gradient F (mapQ (z, t)), Q (EuclideanSpace.single 2 1)⟫ := fun z hz t ht ↦ by
    refine hbox_sub ?_
    rw [mem_ball, Prod.dist_eq, max_lt_iff]
    refine ⟨by simpa using hz, ?_⟩
    rw [Real.dist_eq, sub_zero, abs_lt]
    exact ht
  have hmem2 : ∀ z ∈ ball 0 r₂, ∀ s ∈ Ioo (-δ₂) δ₂, mapQ (z, s) ∈ K ↔ s ≤ ϕ₀ z := by
    intro z hz s hs
    have hz_ra : z ∈ ball 0 δ₂ :=
      ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hz
    have hbox_s := hmem_box z hz_ra s hs
    have hmono : StrictMonoOn (fun t : ℝ ↦ F (mapQ (z, t))) (Ioo (-δ₂) δ₂) := by
      have hderiv : ∀ t ∈ Ioo (-δ₂) δ₂, HasDerivAt (fun u : ℝ ↦ F (mapQ (z, u)))
          ⟪gradient F (mapQ (z, t)), Q (EuclideanSpace.single 2 1)⟫ t := fun t _ ↦ by
        have h1 := ((hF_cd.differentiable (by simp)) (mapQ (z, t))).hasGradientAt.hasFDerivAt
        have hlin : (fun u : ℝ ↦ mapQ (z, u)) =
            fun u ↦ (p₀ + Q (EuclideanSpace.appendCoord (N := 3) z 0)) +
              u • Q (EuclideanSpace.single 2 1) := by
          ext u
          dsimp only [mapQ]
          rw [EuclideanSpace.appendCoord_eq_add_smul_single (N := 3) (by decide) z u,
            EuclideanSpace.appendCoord_eq_add_smul_single (N := 3) (by decide) z 0]
          simp [map_add, map_smul, add_assoc]
        have h2 : HasDerivAt (fun u : ℝ ↦ mapQ (z, u)) (Q (EuclideanSpace.single 2 1)) t := by
          rw [hlin]
          exact (((hasDerivAt_id t).smul_const _).const_add _).congr_deriv (one_smul ℝ _)
        exact (h1.comp_hasDerivAt t h2).congr_deriv InnerProductSpace.toDual_apply_apply
      refine strictMonoOn_of_deriv_pos (convex_Ioo (-δ₂) δ₂)
        (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt) fun t ht ↦ ?_
      rw [interior_Ioo] at ht
      rw [(hderiv t ht).deriv]
      exact (hmem_box z hz_ra t ht).2
    have hF_ϕ0 : F (mapQ (z, ϕ₀ z)) = 0 :=
      hF_zero z (ball_subset_ball hr₂_lt.le hz) 0 ⟨neg_lt_zero.mpr hδ₁, hδ₁⟩
    have hS_iff : mapQ (z, s) ∈ K ↔ F (mapQ (z, s)) ≤ 0 := by
      have hball_half : mapQ (z, s) ∈ ball p₀ (ε₀ / 2) := hbox_s.1
      have hball_full : mapQ (z, s) ∈ ball p₀ ε₀ :=
        ball_subset_ball (half_lt_self hε₀).le hball_half
      rw [← SetLike.mem_coe, (hball_S₀ hball_full).2]
      simp [F, hχ_one _ (ball_subset_closedBall hball_half)]
    rw [hS_iff, ← hF_ϕ0]
    exact hmono.le_iff_le hs (hϕ₀_bd2' z hz)
  obtain ⟨c₀_init, hc₀_init, hHess0⟩ :=
    (gaussCurvature_eq_det_hessian_div_one_add_norm_sq hsm hpos Q hr₂_pos hδ₂_pos
      (hϕ₀_cd.mono (ball_subset_ball hr₂_lt.le)) hϕ₀_bd2' hmem2 (mem_ball_self hr₂_pos)).2.2.1
  have hgrad_cont0 : ContinuousAt (gradient ϕ₀) 0 :=
    ((hϕ₀_cd.contDiffAt (ball_mem_nhds 0 hr₁)).gradient_right (m := 1) (by simp)).continuousAt
  have hhess_cont0 : ContinuousAt (fderiv ℝ (gradient ϕ₀)) 0 :=
    (((hϕ₀_cd.contDiffAt (ball_mem_nhds 0 hr₁)).gradient_right (m := 2) (by simp)).fderiv_right
      (m := 1) (by norm_num)).continuousAt
  have hev_shrink : ∀ᶠ z in 𝓝 (0 : E2),
      ‖gradient ϕ₀ z‖ < 1 / 4 ∧
        ‖fderiv ℝ (gradient ϕ₀) z - fderiv ℝ (gradient ϕ₀) 0‖ < c₀_init / 2 := by
    have h1 := hgrad_cont0.norm.tendsto.eventually
      (Iio_mem_nhds (show ‖gradient ϕ₀ 0‖ < 1 / 4 by rw [hgrad_ϕ₂0, norm_zero]; norm_num))
    have h2 := (hhess_cont0.sub
        (continuousAt_const (y := fderiv ℝ (gradient ϕ₀) 0))).norm.tendsto.eventually
      (Iio_mem_nhds (show ‖fderiv ℝ (gradient ϕ₀) 0 - fderiv ℝ (gradient ϕ₀) 0‖ < c₀_init / 2 by
        rw [sub_self, norm_zero]; positivity))
    exact h1.and h2
  obtain ⟨r_c, hrc_pos, hrc_sub⟩ := Metric.mem_nhds_iff.mp hev_shrink
  let r₃ : ℝ := min r₂ r_c
  have hr₃_pos : 0 < r₃ := lt_min hr₂_pos hrc_pos
  have hr₃_le : r₃ ≤ r₂ := min_le_left _ _
  let ψ : E2 → ℝ := fun z ↦ -ϕ₀ z
  have hψ_cd : ContDiffOn ℝ ∞ ψ (ball 0 r₃) :=
    (hϕ₀_cd.mono (ball_subset_ball (hr₃_le.trans hr₂_lt.le))).neg
  have hgrad_ψ_eq : ∀ z : E2, gradient ψ z = -gradient ϕ₀ z := gradient_neg_eq ϕ₀
  have hfderiv_grad_ψ_eq : ∀ z : E2,
      fderiv ℝ (gradient ψ) z = -fderiv ℝ (gradient ϕ₀) z := fun z ↦ by
    have hev : gradient ψ = -gradient ϕ₀ := funext hgrad_ψ_eq
    rw [hev, fderiv_neg]
  have hHess_ψ0 : ∀ v : E2, c₀_init * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (gradient ψ) 0 v, v⟫_ℝ := fun v ↦ by
    rw [hfderiv_grad_ψ_eq 0]
    exact hHess0 v
  obtain ⟨η, hη_in, _, _, hMorse⟩ :=
    exists_tilted_convex_phase_oscillatory_asymptotic_2d hr₃_pos hc₀_init hψ_cd hHess_ψ0
  have hHess_r3 : ∀ z ∈ ball (0 : E2) r₃, ∀ v : E2,
      (c₀_init / 2) * ‖v‖ ^ 2 ≤ ⟪(-fderiv ℝ (gradient ϕ₀) z) v, v⟫ := fun z hz v ↦ by
    have hdiff_le : ‖fderiv ℝ (gradient ϕ₀) z - fderiv ℝ (gradient ϕ₀) 0‖ ≤ c₀_init / 2 :=
      (hrc_sub (ball_subset_ball (min_le_right _ _) hz)).2.le
    have hcs : |⟪(fderiv ℝ (gradient ϕ₀) z - fderiv ℝ (gradient ϕ₀) 0) v, v⟫| ≤
        (c₀_init / 2) * ‖v‖ ^ 2 := by
      calc |⟪(fderiv ℝ (gradient ϕ₀) z - fderiv ℝ (gradient ϕ₀) 0) v, v⟫|
          ≤ ‖(fderiv ℝ (gradient ϕ₀) z - fderiv ℝ (gradient ϕ₀) 0) v‖ * ‖v‖ :=
            abs_real_inner_le_norm _ _
        _ ≤ (‖fderiv ℝ (gradient ϕ₀) z - fderiv ℝ (gradient ϕ₀) 0‖ * ‖v‖) * ‖v‖ :=
            mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ v) (norm_nonneg v)
        _ ≤ (c₀_init / 2) * ‖v‖ ^ 2 := by
            have := mul_le_mul_of_nonneg_right hdiff_le (sq_nonneg ‖v‖); nlinarith
    have h0 := hHess0 v
    have hid : ⟪(-fderiv ℝ (gradient ϕ₀) z) v, v⟫ =
        ⟪(-fderiv ℝ (gradient ϕ₀) 0) v, v⟫ -
          ⟪(fderiv ℝ (gradient ϕ₀) z - fderiv ℝ (gradient ϕ₀) 0) v, v⟫ := by
      simp only [neg_apply, sub_apply,
        inner_sub_left, inner_neg_left]
      ring
    rw [hid]
    linarith [(abs_le.mp hcs).2]
  exact ⟨Q, r₃, η, δ₂, c₀_init / 2, ϕ₀, hr₃_pos, hη_in, hδ₂_pos, half_pos hc₀_init,
    hϕ₀_cd.mono (ball_subset_ball (hr₃_le.trans hr₂_lt.le)), hϕ₂0, hgrad_ϕ₂0,
    fun z hz ↦ (hrc_sub (ball_subset_ball (hη_in.2.le.trans (min_le_right _ _)) hz)).1.le,
    fun z hz ↦ hϕ₀_bd2 z (ball_subset_ball hr₃_le hz),
    fun z hz v ↦ hHess_r3 z (ball_subset_ball hη_in.2.le hz) v,
    fun z hz s hs ↦ hmem2 z (ball_subset_ball hr₃_le hz) s hs,
    fun {a} ha ha_supp ↦ hMorse ha ha_supp⟩

/-- **Critical-point support and curvature identities on a boundary-graph cylinder**: for a local
boundary graph `(p₀, Q, r, η, δ, ϕ)` of `K`, if the support point `p (σ • ξ)` lies in the open
half-cylinder `ball 0 (η / 2) × (-δ / 2, δ / 2)`, then `σ * ω₃ > 1 / 2` and `p (σ • ξ)` corresponds
to a critical point `z_* ∈ ball 0 (η / 2)` with `-∇ϕ(z_*) = ω₃⁻¹ • ω'`; conversely, any critical
point `z_* ∈ ball 0 η` when `σ * ω₃ > 0` maps to `p (σ • ξ)` with
`ω₃² √(det(-∇²ϕ(z_*))) = √(κ₁ κ₂)`. -/
theorem chart_critical_point_identities {K : ConvexBody (EuclideanSpace ℝ (Fin 3))}
    (hsm : SpaceForm.IsSmoothEuclideanDomain (K : Set (EuclideanSpace ℝ (Fin 3))))
    (hpos : ∀ q ∈ frontier (K : Set (EuclideanSpace ℝ (Fin 3))),
      ∀ i : Fin 2, 0 < SpaceForm.euclideanPrincipalCurvatures
        (K : Set (EuclideanSpace ℝ (Fin 3))) q i)
    {p : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hp_mem : ∀ u, p u ∈ K) (hp_supp : ∀ u, ⟪p u, u⟫_ℝ = K.innerSupportFun u)
    (p₀ : EuclideanSpace ℝ (Fin 3))
    (Q : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    {r η δ : ℝ} (hr : 0 < r) (hη : η ∈ Ioo 0 r) (hδ : 0 < δ)
    {ϕ : EuclideanSpace ℝ (Fin 2) → ℝ} (hϕ_cd : ContDiffOn ℝ ∞ ϕ (ball 0 r))
    (hslope : ∀ z ∈ ball 0 η, ‖gradient ϕ z‖ ≤ 1 / 4)
    (hϕ_bd : ∀ z ∈ ball 0 r, ϕ z ∈ Ioo (-3 * δ / 4) (3 * δ / 4))
    (hmem : ∀ z ∈ ball 0 r, ∀ s ∈ Ioo (-δ) δ,
      p₀ + Q (EuclideanSpace.appendCoord (N := 3) z s) ∈ K ↔ s ≤ ϕ z)
    {ξ : EuclideanSpace ℝ (Fin 3)} (hξ_ne : ξ ≠ 0) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    let u₀ : EuclideanSpace ℝ (Fin 3) := ‖ξ‖⁻¹ • ξ
    let u' : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.dropLastCoord (Q.symm u₀)
    let u₃ : ℝ := (Q.symm u₀) 2
    let u_σ : EuclideanSpace ℝ (Fin 3) := σ • ξ
    ((EuclideanSpace.appendCoordEquiv (N := 3) (by decide)).symm (Q.symm (p u_σ - p₀)) ∈
        ball (0 : EuclideanSpace ℝ (Fin 2)) (η / 2) ×ˢ Ioo (-δ / 2) (δ / 2) →
      1 / 2 < σ * u₃ ∧
        ∃ zStar ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) (η / 2),
          p u_σ = p₀ + Q (EuclideanSpace.appendCoord (N := 3) zStar (ϕ zStar)) ∧
          gradient (fun z ↦ -ϕ z) zStar = u₃⁻¹ • u') ∧
    (0 < σ * u₃ → ∀ zStar ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) η,
      gradient (fun z ↦ -ϕ z) zStar = u₃⁻¹ • u' →
        p₀ + Q (EuclideanSpace.appendCoord (N := 3) zStar (ϕ zStar)) = p u_σ ∧
          u₃ ^ 2 *
            Real.sqrt (fderiv ℝ (gradient (fun z ↦ -ϕ z)) zStar).toLinearMap.det =
            Real.sqrt (∏ i : Fin 2,
              SpaceForm.euclideanPrincipalCurvatures
                (K : Set (EuclideanSpace ℝ (Fin 3))) (p u_σ) i)) := by
  intro u₀ u' u₃ u_σ
  have hξ_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ_ne
  have hσ_abs : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hσ_ne : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  have hu₀_norm : ‖u₀‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hξ_pos.le), inv_mul_cancel₀ hξ_pos.ne']
  have hu_ne : u_σ ≠ 0 := smul_ne_zero hσ_ne hξ_ne
  have hu₀_unit_u : ‖u_σ‖⁻¹ • u_σ = σ • u₀ := by
    dsimp only [u_σ, u₀]
    rw [norm_smul, Real.norm_eq_abs, hσ_abs, one_mul, smul_comm]
  have hu₀_norm_sq : ‖u'‖ ^ 2 + u₃ ^ 2 = 1 := by
    have h1 : ‖Q.symm u₀‖ ^ 2 = 1 := by rw [Q.symm.norm_map, hu₀_norm, one_pow]
    have h2 := (EuclideanSpace.appendCoord_dropLastCoord (N := 3) (by decide) (Q.symm u₀)).symm
    rw [h2, ← real_inner_self_eq_norm_sq, inner_appendCoord_eq,
      real_inner_self_eq_norm_sq] at h1
    change ‖u'‖ ^ 2 + u₃ * u₃ = 1 at h1
    linarith
  have hgrad_neg : ∀ z : E2, gradient (fun w ↦ -ϕ w) z = -gradient ϕ z := gradient_neg_eq ϕ
  have hfderiv_neg : ∀ z : E2,
      fderiv ℝ (gradient (fun w ↦ -ϕ w)) z = -fderiv ℝ (gradient ϕ) z := fun z ↦ by
    have hev : gradient (fun w ↦ -ϕ w) = -gradient ϕ := funext hgrad_neg
    rw [hev, fderiv_neg]
  have hϕ_bd_full : ∀ z ∈ ball 0 r, ϕ z ∈ Ioo (-δ) δ := fun z hz ↦
    ⟨by linarith [(hϕ_bd z hz).1], by linarith [(hϕ_bd z hz).2]⟩
  constructor
  · intro hp_cyl
    let zStar : E2 := EuclideanSpace.dropLastCoord (Q.symm (p u_σ - p₀))
    let sStar : ℝ := (Q.symm (p u_σ - p₀)) 2
    have hz_half : zStar ∈ ball (0 : E2) (η / 2) := hp_cyl.1
    have hs_half : sStar ∈ Ioo (-δ / 2) (δ / 2) := hp_cyl.2
    have hz_η : zStar ∈ ball (0 : E2) η :=
      ball_subset_ball (half_lt_self hη.1).le hz_half
    have hz_r : zStar ∈ ball (0 : E2) r := ball_subset_ball hη.2.le hz_η
    have hs_δ : sStar ∈ Ioo (-δ) δ :=
      ⟨by linarith [hs_half.1, hδ], by linarith [hs_half.2, hδ]⟩
    have hp_decomp : p u_σ = p₀ + Q (EuclideanSpace.appendCoord (N := 3) zStar sStar) := by
      have h1 := EuclideanSpace.appendCoord_dropLastCoord (N := 3) (by decide)
        (Q.symm (p u_σ - p₀))
      calc p u_σ = p₀ + Q (Q.symm (p u_σ - p₀)) := by simp
        _ = _ := by rw [← h1]; rfl
    have hp_fr : p u_σ ∈ frontier (K : Set E3) :=
      support_point_mem_frontier (hp_mem u_σ) (hp_supp u_σ) hu_ne
    have hs_eq : sStar = ϕ zStar := by
      have hs_le : sStar ≤ ϕ zStar :=
        (hmem zStar hz_r sStar hs_δ).mp (hp_decomp ▸ hp_mem u_σ)
      refine le_antisymm hs_le (by_contra fun hnot ↦ hp_fr.2 ?_)
      have hlt : sStar < ϕ zStar := lt_of_not_ge hnot
      let e_c : E3 ≃L[ℝ] E2 × ℝ := Q.symm.toContinuousLinearEquiv.trans
        (EuclideanSpace.appendCoordEquiv (N := 3) (by decide)).symm
      let V : Set E3 := {x : E3 | (e_c (x - p₀)).1 ∈ ball (0 : E2) r ∧
        (e_c (x - p₀)).2 ∈ Ioo (-δ) δ}
      have hV_open : IsOpen V :=
        (isOpen_ball.prod isOpen_Ioo).preimage (e_c.continuous.comp
          (continuous_id.sub continuous_const))
      have hsub_cont : ContinuousOn
          (fun x : E3 ↦ (e_c (x - p₀)).2 - ϕ (e_c (x - p₀)).1) V :=
        (continuous_snd.comp (e_c.continuous.comp
          (continuous_id.sub continuous_const))).continuousOn.sub
          (hϕ_cd.continuousOn.comp
            (continuous_fst.comp (e_c.continuous.comp
              (continuous_id.sub continuous_const))).continuousOn fun _ hx ↦ hx.1)
      have hW_open : IsOpen (V ∩ {x : E3 | (e_c (x - p₀)).2 - ϕ (e_c (x - p₀)).1 < 0}) :=
        hsub_cont.isOpen_inter_preimage hV_open isOpen_Iio
      refine mem_interior.mpr ⟨_, ?_, hW_open, ?_⟩
      · intro x hx
        have hx_eq : x = p₀ + Q (EuclideanSpace.appendCoord (N := 3)
            (e_c (x - p₀)).1 (e_c (x - p₀)).2) := by
          have h1 := EuclideanSpace.appendCoord_dropLastCoord (N := 3) (by decide)
            (Q.symm (x - p₀))
          calc x = p₀ + Q (Q.symm (x - p₀)) := by simp
            _ = _ := by rw [← h1]; rfl
        rw [hx_eq, SetLike.mem_coe, hmem _ hx.1.1 _ hx.1.2]
        exact le_of_lt (sub_neg.mp hx.2)
      · refine ⟨⟨hz_r, hs_δ⟩, ?_⟩
        change sStar - ϕ zStar < 0
        linarith
    have hp_graph : p u_σ = p₀ + Q (EuclideanSpace.appendCoord (N := 3) zStar (ϕ zStar)) :=
      hs_eq ▸ hp_decomp
    have hgc := gaussCurvature_eq_det_hessian_div_one_add_norm_sq hsm hpos Q hr hδ
      hϕ_cd hϕ_bd_full hmem hz_r
    obtain ⟨φ, ν, hc⟩ := hsm.2.2 (p u_σ) hp_fr
    have h_unit_supp : ⟪p u_σ, σ • u₀⟫ = K.innerSupportFun (σ • u₀) := by
      rw [← hu₀_unit_u, real_inner_smul_right, hp_supp u_σ,
        K.innerSupportFun_smul_of_nonneg u_σ (inv_nonneg.mpr (norm_nonneg _))]
    have h_unit_norm : ‖σ • u₀‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, hσ_abs, hu₀_norm, mul_one]
    have hν1 : ν 0 = σ • u₀ := outward_normal_eq_unit_of_support h_unit_supp h_unit_norm hc
    have hν2 := hgc.2.1 (hp_graph ▸ hc)
    have h_align : Q.symm (σ • u₀) =
        (Real.sqrt (1 + ‖gradient ϕ zStar‖ ^ 2))⁻¹ •
          EuclideanSpace.appendCoord (N := 3) (-gradient ϕ zStar) 1 := by
      have h1 := congrArg Q.symm (hν1.symm.trans hν2)
      rwa [map_smul Q.symm (Real.sqrt (1 + ‖gradient ϕ zStar‖ ^ 2))⁻¹,
        Q.symm_apply_apply] at h1
    have h_coord2 : σ * u₃ = (Real.sqrt (1 + ‖gradient ϕ zStar‖ ^ 2))⁻¹ := by
      have h2 := congrArg (fun v : E3 ↦ v 2) h_align
      have hlast1 : (EuclideanSpace.appendCoord (N := 3) (-gradient ϕ zStar) 1) 2 = 1 :=
        EuclideanSpace.appendCoord_apply_last (N := 3) (by decide) (-gradient ϕ zStar) 1
      rw [map_smul, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul,
        hlast1, mul_one] at h2
      exact h2
    have hslope_z : ‖gradient ϕ zStar‖ ≤ 1 / 4 := hslope zStar hz_η
    have hsqrt_lt : Real.sqrt (1 + ‖gradient ϕ zStar‖ ^ 2) < 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_lt_sqrt (by positivity)
        (by nlinarith [norm_nonneg (gradient ϕ zStar), hslope_z])
    have hσu₃_gt : 1 / 2 < σ * u₃ := by
      rw [h_coord2, one_div]
      exact inv_strictAnti₀ (by positivity) hsqrt_lt
    have h_drop : σ • u' = (σ * u₃) • (-gradient ϕ zStar) := by
      have hd := congrArg EuclideanSpace.dropLastCoord h_align
      have hd_smul : ∀ (c : ℝ) (w : E3),
          EuclideanSpace.dropLastCoord (c • w) = c • EuclideanSpace.dropLastCoord w :=
        fun _ _ ↦ rfl
      rw [map_smul, hd_smul, hd_smul, EuclideanSpace.dropLastCoord_appendCoord, ← h_coord2] at hd
      exact hd
    refine ⟨hσu₃_gt, zStar, hz_half, hp_graph, ?_⟩
    have hu₃_ne' : u₃ ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hσu₃_gt; linarith
    rw [hgrad_neg zStar]
    calc -gradient ϕ zStar
        = (σ * u₃)⁻¹ • (σ • u') := by
            rw [h_drop, smul_smul, inv_mul_cancel₀ (by linarith), one_smul]
      _ = u₃⁻¹ • u' := by
            rw [smul_smul]
            congr 1
            field_simp [hσ_ne, hu₃_ne']
  · intro hσu₃_pos zStar hz_η hgrad_eq
    have hz_r : zStar ∈ ball (0 : E2) r := ball_subset_ball hη.2.le hz_η
    have hu₃_ne : u₃ ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hσu₃_pos; exact lt_irrefl 0 hσu₃_pos
    have hgrad_z : -gradient ϕ zStar = u₃⁻¹ • u' := by rwa [← hgrad_neg zStar]
    have h1_add_sq : 1 + ‖gradient ϕ zStar‖ ^ 2 = (u₃ ^ 2)⁻¹ := by
      have hsq : ‖gradient ϕ zStar‖ ^ 2 = ‖u₃⁻¹ • u'‖ ^ 2 := by
        rw [← norm_neg (gradient ϕ zStar), hgrad_z]
      rw [hsq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow]
      field_simp [pow_ne_zero 2 hu₃_ne]
      linarith [hu₀_norm_sq]
    have hsqrt_inv : (Real.sqrt (1 + ‖gradient ϕ zStar‖ ^ 2))⁻¹ = σ * u₃ := by
      rw [h1_add_sq, Real.sqrt_inv, Real.sqrt_sq_eq_abs, inv_inv]
      rcases hσ with rfl | rfl
      · rw [one_mul] at hσu₃_pos ⊢; exact abs_of_pos hσu₃_pos
      · rw [neg_one_mul] at hσu₃_pos ⊢; exact abs_of_neg (neg_pos.mp hσu₃_pos)
    let ξStar : E3 := p₀ + Q (EuclideanSpace.appendCoord (N := 3) zStar (ϕ zStar))
    have hgc := gaussCurvature_eq_det_hessian_div_one_add_norm_sq hsm hpos Q hr hδ
      hϕ_cd hϕ_bd_full hmem hz_r
    obtain ⟨φ, ν, hc⟩ := hsm.2.2 ξStar hgc.1
    have hν_eq : ν 0 = σ • u₀ := by
      rw [hgc.2.1 hc, hsqrt_inv, hgrad_z]
      apply Q.symm.injective
      rw [map_smul, map_smul, Q.symm_apply_apply]
      ext i
      by_cases hi : i.val < 2
      · rw [PiLp.smul_apply, PiLp.smul_apply,
          EuclideanSpace.appendCoord_apply_of_lt _ _ i hi]
        dsimp only [u']
        rw [PiLp.smul_apply, EuclideanSpace.dropLastCoord_apply]
        simp only [smul_eq_mul]
        field_simp [hu₃_ne]
      · have hi2 : i = 2 := Fin.ext (by omega)
        subst hi2
        rw [PiLp.smul_apply, PiLp.smul_apply]
        have hlast := EuclideanSpace.appendCoord_apply_last (N := 3) (by decide)
          (u₃⁻¹ • u') (1 : ℝ)
        change (EuclideanSpace.appendCoord (N := 3) (u₃⁻¹ • u') 1) 2 = 1 at hlast
        rw [hlast]
        dsimp only [u₃]
        simp only [smul_eq_mul, mul_one]
    have hξ_mem : ξStar ∈ K :=
      (hmem zStar hz_r (ϕ zStar) (hϕ_bd_full zStar hz_r)).mpr le_rfl
    have hξ_supp_unit : ⟪ξStar, σ • u₀⟫ = K.innerSupportFun (σ • u₀) :=
      outward_normal_implies_support hξ_mem hc hν_eq
    have hξ_supp_u : ⟪ξStar, u_σ⟫ = K.innerSupportFun u_σ := by
      have hpos_norm : 0 < ‖u_σ‖ := norm_pos_iff.mpr hu_ne
      have hu_eq : u_σ = ‖u_σ‖ • (σ • u₀) := by
        rw [← hu₀_unit_u, smul_smul, mul_inv_cancel₀ hpos_norm.ne', one_smul]
      rw [hu_eq, real_inner_smul_right, hξ_supp_unit,
        K.innerSupportFun_smul_of_nonneg _ hpos_norm.le]
    have hξ_eq_p : ξStar = p u_σ :=
      unique_support_point_of_strictConvex hsm hpos hu_ne hξ_mem hξ_supp_u
        (hp_mem u_σ) (hp_supp u_σ)
    refine ⟨hξ_eq_p, ?_⟩
    rw [← hξ_eq_p, hgc.2.2.2.2, h1_add_sq, hfderiv_neg zStar,
      div_eq_mul_inv, inv_pow, inv_inv, Real.sqrt_mul hgc.2.2.2.1.le,
      show (u₃ ^ 2) ^ 2 = (u₃ ^ 2) ^ (2 : ℕ) from rfl,
      Real.sqrt_sq (sq_nonneg u₃), mul_comm]

/-- Lower bound `c₀ ≤ √(det(-∇²ϕ(z)))` on the square-root Hessian determinant from a uniform
quadratic lower bound `c₀ ‖v‖² ≤ ⟪-∇²ϕ(z) v, v⟫` in dimension two. -/
theorem sqrt_det_hessian_ge_of_quad_lb {r η c₀ : ℝ} (hη : η ∈ Ioo 0 r) (hc₀ : 0 < c₀)
    {ϕ : EuclideanSpace ℝ (Fin 2) → ℝ} (hϕ_cd : ContDiffOn ℝ ∞ ϕ (ball 0 r))
    (hHess : ∀ z ∈ ball 0 η, ∀ v : EuclideanSpace ℝ (Fin 2),
      c₀ * ‖v‖ ^ 2 ≤ ⟪(-fderiv ℝ (gradient ϕ) z) v, v⟫)
    {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ ball 0 η) :
    c₀ ≤ Real.sqrt (fderiv ℝ (gradient (fun w ↦ -ϕ w)) z).toLinearMap.det := by
  have hz_r : z ∈ ball 0 r := ball_subset_ball hη.2.le hz
  have hψ_c2 : ContDiffAt ℝ (2 : ℕ) (fun w ↦ -ϕ w) z :=
    ((hϕ_cd.contDiffAt (isOpen_ball.mem_nhds hz_r)).neg).of_le (by simp)
  have hSymm := Microlocal.isSymmetric_fderiv_gradient hψ_c2
  have hfderiv_eq : fderiv ℝ (gradient (fun w ↦ -ϕ w)) z = -fderiv ℝ (gradient ϕ) z := by
    have hev : gradient (fun w ↦ -ϕ w) = -gradient ϕ := funext (gradient_neg_eq ϕ)
    rw [hev, fderiv_neg]
  let b := hSymm.eigenvectorBasis (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))
  have heig_ge : ∀ i : Fin 2,
      c₀ ≤ hSymm.eigenvalues (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)) i := fun i ↦ by
    have hnorm : ‖b i‖ = 1 := b.orthonormal.1 i
    have h1 := hHess z hz (b i)
    rw [← hfderiv_eq, hnorm, one_pow, mul_one] at h1
    have h2 : ⟪(fderiv ℝ (gradient (fun w ↦ -ϕ w)) z) (b i), b i⟫ =
        hSymm.eigenvalues (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)) i := by
      change ⟪(fderiv ℝ (gradient (fun w ↦ -ϕ w)) z).toLinearMap (b i), b i⟫ = _
      rw [hSymm.apply_eigenvectorBasis (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)) i,
        real_inner_smul_left, real_inner_self_eq_norm_sq, hnorm, one_pow, mul_one]
      simp only [RCLike.ofReal_real_eq_id, id_eq]
    linarith
  rw [← Real.sqrt_sq hc₀.le]
  refine Real.sqrt_le_sqrt ?_
  rw [det_symmetric_two_eq_prod_eigenvalues hSymm, Fin.prod_univ_two, sq]
  exact mul_le_mul (heig_ge 0) (heig_ge 1) hc₀.le (hc₀.le.trans (heig_ge 0))

/-- Open local boundary-graph half-cylinder around `p₀` in the orthonormal frame `Q`. -/
noncomputable def cylOpenSet (p₀ : EuclideanSpace ℝ (Fin 3))
    (Q : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) (η δ : ℝ) :
    Set (EuclideanSpace ℝ (Fin 3)) :=
  (fun x : EuclideanSpace ℝ (Fin 3) ↦
    (EuclideanSpace.appendCoordEquiv (N := 3) (by decide)).symm (Q.symm (x - p₀))) ⁻¹'
    (ball (0 : EuclideanSpace ℝ (Fin 2)) (η / 2) ×ˢ Ioo (-δ / 2) (δ / 2))

/-- Membership criterion for `cylOpenSet p₀ Q η δ`. -/
theorem mem_cylOpenSet_iff {p₀ x : EuclideanSpace ℝ (Fin 3)}
    {Q : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)} {η δ : ℝ} :
    x ∈ cylOpenSet p₀ Q η δ ↔
      (EuclideanSpace.appendCoordEquiv (N := 3) (by decide)).symm (Q.symm (x - p₀)) ∈
        ball (0 : EuclideanSpace ℝ (Fin 2)) (η / 2) ×ˢ Ioo (-δ / 2) (δ / 2) :=
  Iff.rfl

/-- `cylOpenSet p₀ Q η δ` is open in `ℝ³`. -/
theorem isOpen_cylOpenSet (p₀ : EuclideanSpace ℝ (Fin 3))
    (Q : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) (η δ : ℝ) :
    IsOpen (cylOpenSet p₀ Q η δ) :=
  (isOpen_ball.prod isOpen_Ioo).preimage
    ((EuclideanSpace.appendCoordEquiv (N := 3) (by decide)).symm.continuous.comp
      (Q.symm.continuous.comp (continuous_id.sub continuous_const)))

/-- The base point `p₀` belongs to `cylOpenSet p₀ Q η δ` for `η > 0` and `δ > 0`. -/
theorem center_mem_cylOpenSet (p₀ : EuclideanSpace ℝ (Fin 3))
    (Q : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) {η δ : ℝ}
    (hη : 0 < η) (hδ : 0 < δ) : p₀ ∈ cylOpenSet p₀ Q η δ := by simp [cylOpenSet, hη, neg_div, hδ]

end PaperLib.LatticePointDiscrepancy
