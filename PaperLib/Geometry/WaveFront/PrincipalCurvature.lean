module

public import PaperLib.Geometry.WaveFront.AdaptedChartExistence
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Coordinate-Free Principal Curvature, Ridge Invariance, and Diffeomorphism Transport

This module establishes local diffeomorphism invariance of Gauss-map, function-germ, Hessian, and
curve-contact invariants, together with the coordinate-free existence and uniqueness theory of
smooth bounded principal curvatures, principal vector fields, and ridge points at non-degenerate
singular points of smooth wave fronts in $\mathbb{R}^3$ (all under standard Lean axioms).

## Main declarations

* `WaveFront.IsBoundedPrincipalPairAt`: coordinate-free characterization of a smooth bounded
  principal curvature $\kappa$ and nonvanishing smooth principal vector field $V$ at $p$ via the
  Rodrigues equation $d\nu_q(V(q)) + \kappa(q)\,df_q(V(q)) = 0$ near $p$.
* `WaveFront.frontMeanCurvNumer`: the smooth density
  $-(\det(\nu_u, f_v, \nu) + \det(f_u, \nu_v, \nu))$ whose quotient by `signedAreaDensity` is
  $2 H = \kappa + \tilde\kappa$ on regular points.
* `WaveFront.IsGaussFoldAt.comp_diffeo_iff`..`WaveFront.IsGaussBeaksAt.comp_diffeo_iff`,
  `WaveFront.IsD4PlusAt.comp_diffeo_iff`..`WaveFront.IsD4At.comp_diffeo_iff`,
  `WaveFront.planarHessian_comp_diffeo_invariants`, `WaveFront.hasPointContactAt_comp_diffeo_iff`.
* `WaveFront.IsFrontOn.exists_isBoundedPrincipalPairAt` and
  `WaveFront.IsFrontOn.isBoundedPrincipalPairAt_unique`.
* `WaveFront.IsFrontOn.ridge_invariance_of_isBoundedPrincipalPairAt` and
  `WaveFront.ridge_pullback_diffeo_iff`.
-/

@[expose] public section

open Filter InnerProductGeometry Matrix Set Topology WithLp
open scoped ContDiff Matrix RealInnerProductSpace

namespace WaveFront

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Diffeomorphism invariance of planar, Gauss-map, and height singularities -/

/-- Precomposing a planar map germ `g : ℝ² → ℝ²` with a local smooth diffeomorphism `ψ` sending
`q₀ ↦ p` yields an $\mathcal{A}$-equivalent planar map germ `(g ∘ ψ, q₀) ∼_{\mathcal{A}} (g, p)`. -/
theorem isPlanarAEquivAt_comp_diffeo (g : ℝ² → ℝ²) {ψ : OpenPartialHomeomorph ℝ² ℝ²}
    {q₀ p : ℝ²} (hq₀ : q₀ ∈ ψ.source) (hψp : ψ q₀ = p)
    (hψ : ContDiffAt ℝ ∞ ψ q₀) (hψs : ContDiffAt ℝ ∞ ψ.symm p) :
    IsPlanarAEquivAt (g ∘ ψ) g q₀ p :=
  ⟨ψ, OpenPartialHomeomorph.refl ℝ², hq₀, hψp, hψ, hψs,
    mem_univ _, congrArg g hψp, contDiffAt_id, contDiffAt_id,
    Eventually.of_forall fun _ ↦ ⟨mem_univ _, rfl⟩⟩

/-- Right-side $\mathcal{A}$-equivalence to `(m, pₘ)` is invariant under precomposition by a local
smooth diffeomorphism `ψ` sending `q₀ ↦ p`. -/
theorem IsPlanarAEquivAt.comp_diffeo_iff {g m : ℝ² → ℝ²} {ψ : OpenPartialHomeomorph ℝ² ℝ²}
    {q₀ p pₘ : ℝ²} (hq₀ : q₀ ∈ ψ.source) (hψp : ψ q₀ = p)
    (hψ : ContDiffAt ℝ ∞ ψ q₀) (hψs : ContDiffAt ℝ ∞ ψ.symm p) :
    IsPlanarAEquivAt (g ∘ ψ) m q₀ pₘ ↔ IsPlanarAEquivAt g m p pₘ := by
  have heq := isPlanarAEquivAt_comp_diffeo g hq₀ hψp hψ hψs
  exact ⟨fun h ↦ heq.symm.trans h, fun h ↦ heq.trans h⟩

/-- Gauss-map fold singularity is invariant under local smooth coordinate diffeomorphisms. -/
theorem IsGaussFoldAt.comp_diffeo_iff {ν : ℝ² → ℝ³} {ψ : OpenPartialHomeomorph ℝ² ℝ²}
    {q₀ p : ℝ²} (hq₀ : q₀ ∈ ψ.source) (hψp : ψ q₀ = p)
    (hψ : ContDiffAt ℝ ∞ ψ q₀) (hψs : ContDiffAt ℝ ∞ ψ.symm p) :
    IsGaussFoldAt (ν ∘ ψ) q₀ ↔ IsGaussFoldAt ν p := by
  rw [isGaussFoldAt_def, isGaussFoldAt_def, gaussChart_comp_of_eq hψp]
  exact IsPlanarAEquivAt.comp_diffeo_iff hq₀ hψp hψ hψs

/-- Gauss-map cusp singularity is invariant under local smooth coordinate diffeomorphisms. -/
theorem IsGaussCuspAt.comp_diffeo_iff {ν : ℝ² → ℝ³} {ψ : OpenPartialHomeomorph ℝ² ℝ²}
    {q₀ p : ℝ²} (hq₀ : q₀ ∈ ψ.source) (hψp : ψ q₀ = p)
    (hψ : ContDiffAt ℝ ∞ ψ q₀) (hψs : ContDiffAt ℝ ∞ ψ.symm p) :
    IsGaussCuspAt (ν ∘ ψ) q₀ ↔ IsGaussCuspAt ν p := by
  rw [isGaussCuspAt_def, isGaussCuspAt_def, gaussChart_comp_of_eq hψp]
  exact IsPlanarAEquivAt.comp_diffeo_iff hq₀ hψp hψ hψs

/-- Gauss-map swallowtail singularity is invariant under local smooth coordinate diffeomorphisms. -/
theorem IsGaussSwallowtailAt.comp_diffeo_iff {ν : ℝ² → ℝ³} {ψ : OpenPartialHomeomorph ℝ² ℝ²}
    {q₀ p : ℝ²} (hq₀ : q₀ ∈ ψ.source) (hψp : ψ q₀ = p)
    (hψ : ContDiffAt ℝ ∞ ψ q₀) (hψs : ContDiffAt ℝ ∞ ψ.symm p) :
    IsGaussSwallowtailAt (ν ∘ ψ) q₀ ↔ IsGaussSwallowtailAt ν p := by
  rw [isGaussSwallowtailAt_def, isGaussSwallowtailAt_def, gaussChart_comp_of_eq hψp]
  exact IsPlanarAEquivAt.comp_diffeo_iff hq₀ hψp hψ hψs

/-- Gauss-map lips singularity is invariant under local smooth coordinate diffeomorphisms. -/
theorem IsGaussLipsAt.comp_diffeo_iff {ν : ℝ² → ℝ³} {ψ : OpenPartialHomeomorph ℝ² ℝ²}
    {q₀ p : ℝ²} (hq₀ : q₀ ∈ ψ.source) (hψp : ψ q₀ = p)
    (hψ : ContDiffAt ℝ ∞ ψ q₀) (hψs : ContDiffAt ℝ ∞ ψ.symm p) :
    IsGaussLipsAt (ν ∘ ψ) q₀ ↔ IsGaussLipsAt ν p := by
  rw [isGaussLipsAt_def, isGaussLipsAt_def, gaussChart_comp_of_eq hψp]
  exact IsPlanarAEquivAt.comp_diffeo_iff hq₀ hψp hψ hψs

/-- Gauss-map beaks singularity is invariant under local smooth coordinate diffeomorphisms. -/
theorem IsGaussBeaksAt.comp_diffeo_iff {ν : ℝ² → ℝ³} {ψ : OpenPartialHomeomorph ℝ² ℝ²}
    {q₀ p : ℝ²} (hq₀ : q₀ ∈ ψ.source) (hψp : ψ q₀ = p)
    (hψ : ContDiffAt ℝ ∞ ψ q₀) (hψs : ContDiffAt ℝ ∞ ψ.symm p) :
    IsGaussBeaksAt (ν ∘ ψ) q₀ ↔ IsGaussBeaksAt ν p := by
  rw [isGaussBeaksAt_def, isGaussBeaksAt_def, gaussChart_comp_of_eq hψp]
  exact IsPlanarAEquivAt.comp_diffeo_iff hq₀ hψp hψ hψs

/-- Precomposing a scalar function germ `g : ℝ² → ℝ` with a local smooth diffeomorphism `ψ`
sending `q₀ ↦ p` yields an $\mathcal{R}$-equivalent germ `(g ∘ ψ, q₀) ∼_{\mathcal{R}} (g, p)`. -/
theorem isREquivAt_comp_diffeo (g : ℝ² → ℝ) {ψ : OpenPartialHomeomorph ℝ² ℝ²}
    {q₀ p : ℝ²} (hq₀ : q₀ ∈ ψ.source) (hψp : ψ q₀ = p)
    (hψ : ContDiffAt ℝ ∞ ψ q₀) (hψs : ContDiffAt ℝ ∞ ψ.symm p) :
    IsREquivAt (g ∘ ψ) g q₀ p :=
  ⟨ψ, hq₀, hψp, hψ, hψs, Eventually.of_forall fun _ ↦ rfl⟩

/-- $D_4^+$ function-germ singularity is invariant under local smooth coordinate diffeomorphisms. -/
theorem IsD4PlusAt.comp_diffeo_iff {g : ℝ² → ℝ} {ψ : OpenPartialHomeomorph ℝ² ℝ²}
    {q₀ p : ℝ²} (hq₀ : q₀ ∈ ψ.source) (hψp : ψ q₀ = p)
    (hψ : ContDiffAt ℝ ∞ ψ q₀) (hψs : ContDiffAt ℝ ∞ ψ.symm p) :
    IsD4PlusAt (g ∘ ψ) q₀ ↔ IsD4PlusAt g p :=
  (isREquivAt_comp_diffeo g hq₀ hψp hψ hψs).isD4PlusAt_iff

/-- $D_4^-$ function-germ singularity is invariant under local smooth coordinate diffeomorphisms. -/
theorem IsD4MinusAt.comp_diffeo_iff {g : ℝ² → ℝ} {ψ : OpenPartialHomeomorph ℝ² ℝ²}
    {q₀ p : ℝ²} (hq₀ : q₀ ∈ ψ.source) (hψp : ψ q₀ = p)
    (hψ : ContDiffAt ℝ ∞ ψ q₀) (hψs : ContDiffAt ℝ ∞ ψ.symm p) :
    IsD4MinusAt (g ∘ ψ) q₀ ↔ IsD4MinusAt g p :=
  (isREquivAt_comp_diffeo g hq₀ hψp hψ hψs).isD4MinusAt_iff

/-- $D_4^\pm$ function-germ singularity is invariant under local smooth coordinate
diffeomorphisms. -/
theorem IsD4At.comp_diffeo_iff {g : ℝ² → ℝ} {ψ : OpenPartialHomeomorph ℝ² ℝ²}
    {q₀ p : ℝ²} (hq₀ : q₀ ∈ ψ.source) (hψp : ψ q₀ = p)
    (hψ : ContDiffAt ℝ ∞ ψ q₀) (hψs : ContDiffAt ℝ ∞ ψ.symm p) :
    IsD4At (g ∘ ψ) q₀ ↔ IsD4At g p :=
  (isREquivAt_comp_diffeo g hq₀ hψp hψ hψs).isD4At_iff

/-- Vanishing of the Fréchet derivative of a differentiable map `g : ℝ² → E` is invariant under
precomposition by a local smooth diffeomorphism `ψ` sending `q₀ ↦ p`. -/
theorem fderiv_comp_diffeo_eq_zero_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ² → E} {ψ : OpenPartialHomeomorph ℝ² ℝ²} {q₀ p : ℝ²}
    (hq₀ : q₀ ∈ ψ.source) (hψp : ψ q₀ = p)
    (hψ : ContDiffAt ℝ ∞ ψ q₀) (hψs : ContDiffAt ℝ ∞ ψ.symm p)
    (hg : DifferentiableAt ℝ g p) :
    fderiv ℝ (g ∘ ψ) q₀ = 0 ↔ fderiv ℝ g p = 0 := by
  have hg' : DifferentiableAt ℝ g (ψ q₀) := hψp ▸ hg
  have hψd : DifferentiableAt ℝ ψ q₀ := hψ.differentiableAt (by simp)
  have hcomp : fderiv ℝ (g ∘ ψ) q₀ = (fderiv ℝ g p).comp (fderiv ℝ ψ q₀) := by
    rw [← hψp]
    exact fderiv_comp q₀ hg' hψd
  constructor
  · intro h0
    have hinv : (fderiv ℝ ψ q₀).comp (fderiv ℝ ψ.symm p) = ContinuousLinearMap.id ℝ ℝ² := by
      rw [← hψp]
      exact (fderiv_openPartialHomeomorph_comp_symm hq₀ hψd
        ((hψp ▸ hψs).differentiableAt (by simp))).1
    calc fderiv ℝ g p
        = (fderiv ℝ g p).comp ((fderiv ℝ ψ q₀).comp (fderiv ℝ ψ.symm p)) := by rw [hinv]; rfl
      _ = ((fderiv ℝ g p).comp (fderiv ℝ ψ q₀)).comp (fderiv ℝ ψ.symm p) := rfl
      _ = 0 := by rw [← hcomp, h0, ContinuousLinearMap.zero_comp]
  · intro h0
    rw [hcomp, h0, ContinuousLinearMap.zero_comp]

/-- At a critical point `fderiv ℝ g p = 0`, positivity and negativity of the Hessian determinant,
as well as the Hessian corank, are invariant under local smooth coordinate diffeomorphisms `ψ`
sending `q₀ ↦ p`. -/
theorem planarHessian_comp_diffeo_invariants {g : ℝ² → ℝ} {ψ : OpenPartialHomeomorph ℝ² ℝ²}
    {q₀ p : ℝ²} (hq₀ : q₀ ∈ ψ.source) (hψp : ψ q₀ = p)
    (hψ : ContDiffAt ℝ ∞ ψ q₀) (hψs : ContDiffAt ℝ ∞ ψ.symm p)
    (hg : ContDiffAt ℝ 2 g p) (hcrit : fderiv ℝ g p = 0) :
    ((0 < (planarHessian (g ∘ ψ) q₀).det ↔ 0 < (planarHessian g p).det) ∧
      ((planarHessian (g ∘ ψ) q₀).det < 0 ↔ (planarHessian g p).det < 0)) ∧
      planarHessianCorank (g ∘ ψ) q₀ = planarHessianCorank g p := by
  have hg' : ContDiffAt ℝ 2 g (ψ q₀) := hψp ▸ hg
  have hcrit' : fderiv ℝ g (ψ q₀) = 0 := hψp ▸ hcrit
  have hdet_eq : (planarHessian (g ∘ ψ) q₀).det =
      planarJacDet ψ q₀ ^ 2 * (planarHessian g p).det := by
    simpa [hψp] using planarHessian_det_comp_of_critical hg' (hψ.of_le (by simp)) hcrit'
  have hJ_ne : planarJacDet ψ q₀ ≠ 0 :=
    planarJacDet_ne_zero_of_openPartialHomeomorph hq₀ hψ (hψp ▸ hψs)
  have hJ_pos : 0 < planarJacDet ψ q₀ ^ 2 := sq_pos_of_ne_zero hJ_ne
  have hpos : 0 < (planarHessian (g ∘ ψ) q₀).det ↔ 0 < (planarHessian g p).det := by
    rw [hdet_eq]
    exact mul_pos_iff_of_pos_left hJ_pos
  have hneg : (planarHessian (g ∘ ψ) q₀).det < 0 ↔ (planarHessian g p).det < 0 := by
    rw [hdet_eq]
    exact ⟨fun h ↦ neg_of_mul_neg_right h hJ_pos.le, fun h ↦ mul_neg_of_pos_of_neg hJ_pos h⟩
  refine ⟨⟨hpos, hneg⟩, ?_⟩
  have hzero_iff : planarHessian (g ∘ ψ) q₀ = 0 ↔ planarHessian g p = 0 := by
    constructor
    · intro hH0
      have hgsym : g =ᶠ[𝓝 p] (g ∘ ψ) ∘ ψ.symm := by
        filter_upwards [ψ.open_target.mem_nhds (hψp ▸ ψ.map_source hq₀)] with r hr
        simp [ψ.right_inv hr]
      have hcrit_comp : fderiv ℝ (g ∘ ψ) q₀ = 0 :=
        (fderiv_comp_diffeo_eq_zero_iff hq₀ hψp hψ hψs
          (hg.differentiableAt (by norm_num))).mpr hcrit
      have hψsp : ψ.symm p = q₀ := hψp ▸ ψ.left_inv hq₀
      have hgc2 : ContDiffAt ℝ 2 (g ∘ ψ) (ψ.symm p) := by
        rw [hψsp]
        exact hg'.comp q₀ (hψ.of_le (by simp))
      have hH_symm := planarHessian_comp_of_critical hgc2 (hψs.of_le (by simp))
        (hψsp ▸ hcrit_comp)
      dsimp only at hH_symm
      rw [hψsp, hH0, Matrix.mul_zero, Matrix.zero_mul] at hH_symm
      have hH_congr : planarHessian g p = planarHessian ((g ∘ ψ) ∘ ψ.symm) p := by
        ext i j
        simp only [planarHessian_def, Matrix.of_apply]
        have hfd1 : (fun r ↦ fderiv ℝ g r (EuclideanSpace.single j 1)) =ᶠ[𝓝 p]
            fun r ↦ fderiv ℝ ((g ∘ ψ) ∘ ψ.symm) r (EuclideanSpace.single j 1) :=
          (hgsym.fderiv (𝕜 := ℝ)).mono fun r hr ↦ by dsimp only; rw [hr]
        rw [hfd1.fderiv_eq (𝕜 := ℝ)]
      exact hH_congr.trans hH_symm
    · intro hH0
      have hH_comp := planarHessian_comp_of_critical hg' (hψ.of_le (by simp)) hcrit'
      dsimp only at hH_comp
      rw [hψp, hH0, Matrix.mul_zero, Matrix.zero_mul] at hH_comp
      exact hH_comp
  have hdet_zero_iff : (planarHessian (g ∘ ψ) q₀).det = 0 ↔ (planarHessian g p).det = 0 := by
    rw [hdet_eq, mul_eq_zero]
    exact ⟨fun h ↦ h.resolve_left hJ_pos.ne', fun h ↦ Or.inr h⟩
  by_cases hH : planarHessian g p = 0
  · rw [(planarHessianCorank_eq_two_iff _ _).mpr (hzero_iff.mpr hH),
      (planarHessianCorank_eq_two_iff _ _).mpr hH]
  · by_cases hd : (planarHessian g p).det = 0
    · rw [(planarHessianCorank_eq_one_iff _ _).mpr ⟨mt hzero_iff.mp hH, hdet_zero_iff.mpr hd⟩,
        (planarHessianCorank_eq_one_iff _ _).mpr ⟨hH, hd⟩]
    · rw [(planarHessianCorank_eq_zero_iff _ _).mpr (mt hdet_zero_iff.mp hd),
        (planarHessianCorank_eq_zero_iff _ _).mpr hd]

/-- Transformation law for `gaussIdentifier` under a differentiable planar map `ψ : ℝ² → ℝ²`:
`gaussIdentifier (ν ∘ ψ) q = planarJacDet ψ q * gaussIdentifier ν (ψ q)`. -/
theorem gaussIdentifier_comp {ν : ℝ² → ℝ³} {ψ : ℝ² → ℝ²} {q : ℝ²}
    (hν : DifferentiableAt ℝ ν (ψ q)) (hψ : DifferentiableAt ℝ ψ q) :
    gaussIdentifier (ν ∘ ψ) q = planarJacDet ψ q * gaussIdentifier ν (ψ q) :=
  signedAreaDensity_comp hν hψ

/-- Vanishing and non-degeneracy (`Λ(p) = 0 ∧ dΛ_p ≠ 0`) of `gaussIdentifier` are invariant under
local smooth coordinate diffeomorphisms `ψ` sending `q₀ ↦ p`. -/
theorem gaussIdentifier_comp_diffeo_iff {ν : ℝ² → ℝ³} {ψ : OpenPartialHomeomorph ℝ² ℝ²}
    {q₀ p : ℝ²} (hq₀ : q₀ ∈ ψ.source) (hψp : ψ q₀ = p)
    (hψ : ContDiffAt ℝ ∞ ψ q₀) (hψs : ContDiffAt ℝ ∞ ψ.symm p)
    (hν : ContDiffAt ℝ ∞ ν p) :
    (gaussIdentifier (ν ∘ ψ) q₀ = 0 ↔ gaussIdentifier ν p = 0) ∧
      ((gaussIdentifier (ν ∘ ψ) q₀ = 0 ∧ fderiv ℝ (gaussIdentifier (ν ∘ ψ)) q₀ ≠ 0) ↔
        (gaussIdentifier ν p = 0 ∧ fderiv ℝ (gaussIdentifier ν) p ≠ 0)) := by
  have hν_q : ContDiffAt ℝ ∞ ν (ψ q₀) := hψp ▸ hν
  have hJ_ne : planarJacDet ψ q₀ ≠ 0 :=
    planarJacDet_ne_zero_of_openPartialHomeomorph hq₀ hψ (hψp ▸ hψs)
  have h0_iff : gaussIdentifier (ν ∘ ψ) q₀ = 0 ↔ gaussIdentifier ν p = 0 := by
    rw [gaussIdentifier_comp (hν_q.differentiableAt (by simp)) (hψ.differentiableAt (by simp)),
      hψp, mul_eq_zero]
    exact ⟨fun h ↦ h.resolve_left hJ_ne, fun h ↦ Or.inr h⟩
  refine ⟨h0_iff, ?_⟩
  have hΛ_c : ContDiffAt ℝ ∞ (gaussIdentifier ν) p := by
    change ContDiffAt ℝ ∞ (signedAreaDensity ν ν) p
    have h1 : ContDiffAt ℝ ∞ (fun q ↦ cross3 (partialU ν q) (partialV ν q)) p :=
      contDiff_cross3_prod.contDiffAt.comp p
        ((hν.partialU (by simp)).prodMk (hν.partialV (by simp)))
    have heq : signedAreaDensity ν ν = fun q ↦ inner ℝ (cross3 (partialU ν q) (partialV ν q))
        (ν q) := by
      ext q; exact tripleProduct3_eq_inner_cross3_left _ _ _
    rw [heq]
    exact h1.inner ℝ hν
  have hev : gaussIdentifier (ν ∘ ψ) =ᶠ[𝓝 q₀]
      fun q ↦ planarJacDet ψ q * gaussIdentifier ν (ψ q) := by
    have h1ev : ∀ᶠ q in 𝓝 q₀, DifferentiableAt ℝ ν (ψ q) :=
      hψ.continuousAt.tendsto.eventually
        (((hν_q.of_le (by simp) : ContDiffAt ℝ 1 ν (ψ q₀)).eventually (by simp)).mono
          fun _ hq ↦ hq.differentiableAt one_ne_zero)
    have h2ev : ∀ᶠ q in 𝓝 q₀, DifferentiableAt ℝ ψ q :=
      ((hψ.of_le (by simp) : ContDiffAt ℝ 1 ψ q₀).eventually (by simp)).mono
        fun _ hq ↦ hq.differentiableAt one_ne_zero
    filter_upwards [h1ev, h2ev] with q hνq hψq
    exact gaussIdentifier_comp hνq hψq
  refine ⟨fun ⟨h0, hdf⟩ ↦ ?_, fun ⟨h0, hdf⟩ ↦ ?_⟩
  · have hp0 : gaussIdentifier ν p = 0 := h0_iff.mp h0
    refine ⟨hp0, ?_⟩
    have hdf_eq : fderiv ℝ (gaussIdentifier (ν ∘ ψ)) q₀ =
        planarJacDet ψ q₀ • fderiv ℝ ((gaussIdentifier ν) ∘ ψ) q₀ := by
      rw [hev.fderiv_eq]
      have hd1 : DifferentiableAt ℝ (planarJacDet ψ) q₀ :=
        (planarJacDet_contDiffAt hψ).differentiableAt (by simp)
      have hd2 : DifferentiableAt ℝ ((gaussIdentifier ν) ∘ ψ) q₀ :=
        ((hψp ▸ hΛ_c).comp q₀ hψ).differentiableAt (by simp)
      exact (hd1.hasFDerivAt.mul hd2.hasFDerivAt).fderiv.trans (by simp [hψp, hp0])
    rw [hdf_eq] at hdf
    have hcomp_ne : fderiv ℝ ((gaussIdentifier ν) ∘ ψ) q₀ ≠ 0 :=
      fun hc ↦ hdf (by rw [hc, smul_zero])
    exact mt (fderiv_comp_diffeo_eq_zero_iff hq₀ hψp hψ hψs
      (hΛ_c.differentiableAt (by simp))).mpr hcomp_ne
  · refine ⟨h0_iff.mpr h0, ?_⟩
    have hdf_eq : fderiv ℝ (gaussIdentifier (ν ∘ ψ)) q₀ =
        planarJacDet ψ q₀ • fderiv ℝ ((gaussIdentifier ν) ∘ ψ) q₀ := by
      rw [hev.fderiv_eq]
      have hd1 : DifferentiableAt ℝ (planarJacDet ψ) q₀ :=
        (planarJacDet_contDiffAt hψ).differentiableAt (by simp)
      have hd2 : DifferentiableAt ℝ ((gaussIdentifier ν) ∘ ψ) q₀ :=
        ((hψp ▸ hΛ_c).comp q₀ hψ).differentiableAt (by simp)
      exact (hd1.hasFDerivAt.mul hd2.hasFDerivAt).fderiv.trans (by simp [hψp, h0])
    rw [hdf_eq]
    have hcomp_ne : fderiv ℝ ((gaussIdentifier ν) ∘ ψ) q₀ ≠ 0 :=
      mt (fderiv_comp_diffeo_eq_zero_iff hq₀ hψp hψ hψs
        (hΛ_c.differentiableAt (by simp))).mp hdf
    exact smul_ne_zero hJ_ne hcomp_ne

/-- Multiplying a smooth scalar function `F` near `γ t₀` by a smooth nonvanishing factor `μ`
(`μ (γ t₀) ≠ 0`) preserves `HasAtLeastPointContactAt` for every order `k : ℕ`. -/
theorem hasPointContactAt_mul_iff {γ : ℝ → ℝ²} {μ F : ℝ² → ℝ} {t₀ : ℝ} (k : ℕ)
    (hγ : ContDiffAt ℝ ∞ γ t₀) (hμ : ContDiffAt ℝ ∞ μ (γ t₀)) (hF : ContDiffAt ℝ ∞ F (γ t₀))
    (hμ0 : μ (γ t₀) ≠ 0) :
    HasAtLeastPointContactAt γ (fun q ↦ μ q * F q) t₀ k ↔ HasAtLeastPointContactAt γ F t₀ k := by
  have aux : ∀ {m g : ℝ → ℝ}, ContDiffAt ℝ ∞ m t₀ → ContDiffAt ℝ ∞ g t₀ →
      (∀ j ≤ k, iteratedDeriv j g t₀ = 0) →
      ∀ j ≤ k, iteratedDeriv j (m * g) t₀ = 0 := by
    intro m g hm hg hvan j hjk
    rw [iteratedDeriv_mul (hm.of_le (by simp)) (hg.of_le (by simp))]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hij : j - i ≤ k := Nat.le_trans (Nat.sub_le j i) hjk
    rw [hvan (j - i) hij, mul_zero]
  have hm_c : ContDiffAt ℝ ∞ (μ ∘ γ) t₀ := hμ.comp t₀ hγ
  have hg_c : ContDiffAt ℝ ∞ (F ∘ γ) t₀ := hF.comp t₀ hγ
  constructor
  · intro h
    have hminv_c : ContDiffAt ℝ ∞ (fun t ↦ (μ (γ t))⁻¹) t₀ := hm_c.inv hμ0
    have hev : F ∘ γ =ᶠ[𝓝 t₀] (fun t ↦ (μ (γ t))⁻¹) * ((fun q ↦ μ q * F q) ∘ γ) := by
      filter_upwards [hm_c.continuousAt.eventually_ne hμ0] with t ht
      change F (γ t) = (μ (γ t))⁻¹ * (μ (γ t) * F (γ t))
      exact (inv_mul_cancel_left₀ ht (F (γ t))).symm
    intro j hjk
    rw [hev.iteratedDeriv_eq j]
    exact aux hminv_c (hm_c.mul hg_c) h j hjk
  · intro h j hjk
    exact aux hm_c hg_c h j hjk

/-- Exact `(k + 1)`-point contact (`HasPointContactAt`) is invariant under multiplying `F` by a
smooth nonvanishing factor `μ` (`μ (γ t₀) ≠ 0`). -/
theorem hasPointContactAt_exact_mul_iff {γ : ℝ → ℝ²} {μ F : ℝ² → ℝ} {t₀ : ℝ} (k : ℕ)
    (hγ : ContDiffAt ℝ ∞ γ t₀) (hμ : ContDiffAt ℝ ∞ μ (γ t₀)) (hF : ContDiffAt ℝ ∞ F (γ t₀))
    (hμ0 : μ (γ t₀) ≠ 0) :
    HasPointContactAt γ (fun q ↦ μ q * F q) t₀ k ↔ HasPointContactAt γ F t₀ k := by
  have hatLeast := hasPointContactAt_mul_iff k hγ hμ hF hμ0
  refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩
  · have hF1 : HasAtLeastPointContactAt γ F t₀ k := hatLeast.mp h1
    refine ⟨hF1, ?_⟩
    intro hvan_next
    have hvan_all : HasAtLeastPointContactAt γ F t₀ (k + 1) := fun j hj ↦ by
      rcases Nat.of_le_succ hj with hle | rfl
      · exact hF1 j hle
      · exact hvan_next
    exact h2 ((hasPointContactAt_mul_iff (k + 1) hγ hμ hF hμ0).mpr hvan_all (k + 1) le_rfl)
  · refine ⟨hatLeast.mpr h1, ?_⟩
    intro hvan_next
    have hvan_all : HasAtLeastPointContactAt γ (fun q ↦ μ q * F q) t₀ (k + 1) := fun j hj ↦ by
      rcases Nat.of_le_succ hj with hle | rfl
      · exact (hatLeast.mpr h1) j hle
      · exact hvan_next
    exact h2 ((hasPointContactAt_mul_iff (k + 1) hγ hμ hF hμ0).mp hvan_all (k + 1) le_rfl)

/-- Local diffeomorphism invariance of `HasAtLeastPointContactAt` and `HasPointContactAt`: pulling
back a curve `γ` (`γ t₀ = p`) to `ψ.symm ∘ γ` and pushing forward `F` to `F ∘ ψ` preserves exact
and lower-bound contact orders. -/
theorem hasPointContactAt_comp_diffeo_iff {γ : ℝ → ℝ²} {F : ℝ² → ℝ}
    {ψ : OpenPartialHomeomorph ℝ² ℝ²} {t₀ : ℝ} {q₀ p : ℝ²} (k : ℕ)
    (hq₀ : q₀ ∈ ψ.source) (hψp : ψ q₀ = p) (hγ0 : γ t₀ = p) (hγc : ContinuousAt γ t₀) :
    (HasAtLeastPointContactAt (ψ.symm ∘ γ) (F ∘ ψ) t₀ k ↔ HasAtLeastPointContactAt γ F t₀ k) ∧
      (HasPointContactAt (ψ.symm ∘ γ) (F ∘ ψ) t₀ k ↔ HasPointContactAt γ F t₀ k) := by
  have hev : (F ∘ ψ) ∘ (ψ.symm ∘ γ) =ᶠ[𝓝 t₀] F ∘ γ := by
    have htgt : p ∈ ψ.target := hψp ▸ ψ.map_source hq₀
    filter_upwards [hγc.tendsto.eventually (hγ0 ▸ ψ.open_target.mem_nhds htgt)] with t ht
    simp [ψ.right_inv ht]
  have hatLeast :
      HasAtLeastPointContactAt (ψ.symm ∘ γ) (F ∘ ψ) t₀ k ↔ HasAtLeastPointContactAt γ F t₀ k := by
    refine ⟨fun h j hj ↦ ?_, fun h j hj ↦ ?_⟩
    · rw [← hev.iteratedDeriv_eq j]; exact h j hj
    · rw [hev.iteratedDeriv_eq j]; exact h j hj
  exact ⟨hatLeast, and_congr hatLeast (not_congr (by rw [hev.iteratedDeriv_eq (k + 1)]))⟩

/-! ### 2. Intrinsic bounded principal curvature and principal vector field -/

/-- Coordinate-free characterization of a smooth bounded principal curvature `κ` and smooth
nonvanishing principal vector field `V` of a wave front `(f, ν)` at `p`: `κ` and `V` are $C^\infty$
at `p`, `V p ≠ 0`, and the Rodrigues equation `dν_q(V(q)) + κ(q) • df_q(V(q)) = 0` holds on a
neighborhood of `p`. -/
def IsBoundedPrincipalPairAt (f ν : ℝ² → ℝ³) (κ : ℝ² → ℝ) (V : ℝ² → ℝ²) (p : ℝ²) : Prop :=
  ContDiffAt ℝ ∞ κ p ∧ ContDiffAt ℝ ∞ V p ∧ V p ≠ 0 ∧
    ∀ᶠ q in 𝓝 p, fderiv ℝ ν q (V q) + κ q • fderiv ℝ f q (V q) = 0

/-- Definitional unfolding of `WaveFront.IsBoundedPrincipalPairAt`. -/
theorem isBoundedPrincipalPairAt_def (f ν : ℝ² → ℝ³) (κ : ℝ² → ℝ) (V : ℝ² → ℝ²) (p : ℝ²) :
    IsBoundedPrincipalPairAt f ν κ V p ↔
      ContDiffAt ℝ ∞ κ p ∧ ContDiffAt ℝ ∞ V p ∧ V p ≠ 0 ∧
        ∀ᶠ q in 𝓝 p, fderiv ℝ ν q (V q) + κ q • fderiv ℝ f q (V q) = 0 := Iff.rfl

/-- Symmetry of the second fundamental form of any smooth frontal `(f, ν)` on `U`:
`⟨df_q v, dν_q w⟩ = ⟨dν_q v, df_q w⟩` for all `q ∈ U` and `v, w : ℝ²`. -/
theorem IsFrontalOn.inner_fderiv_front_fderiv_normal_comm {f ν : ℝ² → ℝ³} {U : Set ℝ²}
    (hf : IsFrontalOn f ν U) {q : ℝ²} (hq : q ∈ U) (v w : ℝ²) :
    inner ℝ (fderiv ℝ f q v) (fderiv ℝ ν q w) = inner ℝ (fderiv ℝ ν q v) (fderiv ℝ f q w) := by
  have hnhds : U ∈ 𝓝 q := hf.isOpen.mem_nhds hq
  have hf_c : ContDiffAt ℝ ∞ f q := hf.contDiffOn_front.contDiffAt hnhds
  have hν_c : ContDiffAt ℝ ∞ ν q := hf.contDiffOn_normal.contDiffAt hnhds
  have hfu_d : DifferentiableAt ℝ (partialU f) q :=
    (hf_c.partialU (m := 1) (by simp)).differentiableAt one_ne_zero
  have hfv_d : DifferentiableAt ℝ (partialV f) q :=
    (hf_c.partialV (m := 1) (by simp)).differentiableAt one_ne_zero
  have hν_d : DifferentiableAt ℝ ν q := hν_c.differentiableAt (by simp)
  have hu0 : (fun r ↦ inner ℝ (partialU f r) (ν r)) =ᶠ[𝓝 q] 0 :=
    eventually_of_mem hnhds fun r hr ↦ hf.inner_partialU_normal hr
  have hv0 : (fun r ↦ inner ℝ (partialV f r) (ν r)) =ᶠ[𝓝 q] 0 :=
    eventually_of_mem hnhds fun r hr ↦ hf.inner_partialV_normal hr
  have h1 :
      inner ℝ (partialV (partialU f) q) (ν q) + inner ℝ (partialU f q) (partialV ν q) = 0 := by
    have h0 : partialV (fun r ↦ inner ℝ (partialU f r) (ν r)) q = 0 := by
      rw [partialV_def, hu0.fderiv_eq]; simp
    rwa [partialV_inner hfu_d hν_d] at h0
  have h2 :
      inner ℝ (partialU (partialV f) q) (ν q) + inner ℝ (partialV f q) (partialU ν q) = 0 := by
    have h0 : partialU (fun r ↦ inner ℝ (partialV f r) (ν r)) q = 0 := by
      rw [partialU_def, hv0.fderiv_eq]; simp
    rwa [partialU_inner hfv_d hν_d] at h0
  have hmix : partialU (partialV f) q = partialV (partialU f) q :=
    partialU_partialV_eq_partialV_partialU (hf_c.of_le (by simp))
  have hcomm1 : inner ℝ (partialU f q) (partialV ν q) = inner ℝ (partialV f q) (partialU ν q) := by
    rw [hmix] at h2
    linarith
  have hcomm2 : inner ℝ (partialV ν q) (partialU f q) = inner ℝ (partialU ν q) (partialV f q) :=
    (real_inner_comm _ _).trans (hcomm1.trans (real_inner_comm _ _))
  have hc_uu : inner ℝ (partialU ν q) (partialU f q) = inner ℝ (partialU f q) (partialU ν q) :=
    real_inner_comm _ _
  have hc_vv : inner ℝ (partialV ν q) (partialV f q) = inner ℝ (partialV f q) (partialV ν q) :=
    real_inner_comm _ _
  have hc_uv : inner ℝ (partialU ν q) (partialV f q) = inner ℝ (partialV f q) (partialU ν q) :=
    real_inner_comm _ _
  rw [fderiv_eq_partialU_add_partialV f q v, fderiv_eq_partialU_add_partialV ν q w,
    fderiv_eq_partialU_add_partialV ν q v, fderiv_eq_partialU_add_partialV f q w]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, hcomm2, hc_uu, hc_vv, hc_uv, hcomm1]

/-- In first-kind adapted coordinates `IsFirstKindAdapted f ν h U p`, `(ceKappa f h ν p,
cePrincipalV f h ν p)` is a smooth bounded principal pair at `p`. -/
theorem IsFirstKindAdapted.isBoundedPrincipalPairAt {f ν h : ℝ² → ℝ³} {U : Set ℝ²} {p : ℝ²}
    (ha : IsFirstKindAdapted f ν h U p) :
    IsBoundedPrincipalPairAt f ν (ceKappa f h ν p) (cePrincipalV f h ν p) p := by
  obtain ⟨hκ_c, _, hV_c⟩ := ha.contDiffAt_ceKappa_ceKappaHat_cePrincipalV
  have hV_ne : cePrincipalV f h ν p p ≠ 0 := by
    intro h0
    have h1 := congrArg (fun v : ℝ² ↦ v 0) h0
    rw [cePrincipalV_def] at h1
    simp only [Matrix.cons_val_zero, sub_self, zero_mul, sub_zero, PiLp.zero_apply] at h1
    exact ha.ceN_ne_zero_on_axis ha.mem_domain rfl h1
  refine ⟨hκ_c, hV_c, hV_ne, ?_⟩
  have hsame : 0 < ceN h ν p * ceN h ν p :=
    mul_self_pos.mpr (ha.ceN_ne_zero_on_axis ha.mem_domain rfl)
  filter_upwards [ha.isOpen.mem_nhds ha.mem_domain,
    ha.ceKappa_quadratic_on_axis ha.mem_domain rfl hsame] with q hq hquad
  have hdet0 : ceDet f h q ≠ 0 := (ha.ceDet_pos hq).1.ne'
  obtain ⟨hνu, hνv⟩ := ha.weingarten_equations hq
  rw [fderiv_eq_partialU_add_partialV ν q, fderiv_eq_partialU_add_partialV f q, hνu, hνv,
    ha.partialV_eq hq]
  set κ := ceKappa f h ν p q
  set v := q 1 - p 1
  set v0 := cePrincipalV f h ν p q 0
  set v1 := cePrincipalV f h ν p q 1
  have hv0 : v0 = ceN h ν q - v * ceG h q * κ := rfl
  have hv1 : v1 = -ceM h ν q + ceF f h q * κ := rfl
  have hA : ceA f h ν p q =
      ceE f q * ceN h ν q - 2 * v * ceF f h q * ceM h ν q + v * ceG h q * ceL f ν q := rfl
  have hD : ceDet f h q = ceE f q * ceG h q - ceF f h q ^ 2 := rfl
  have hc1 : v0 * ((ceF f h q * ceM h ν q - ceG h q * ceL f ν q) / ceDet f h q) +
      v1 * ((ceF f h q * ceN h ν q - v * ceG h q * ceM h ν q) / ceDet f h q) + κ * v0 = 0 := by
    rw [hv0, hv1]; field_simp [hdet0]; rw [hD]
    have hq' : v * (ceE f q * ceG h q - ceF f h q ^ 2) * κ ^ 2 -
        (ceE f q * ceN h ν q - 2 * v * ceF f h q * ceM h ν q + v * ceG h q * ceL f ν q) * κ +
        (ceL f ν q * ceN h ν q - v * ceM h ν q ^ 2) = 0 := by
      simpa [hD, hA, v, κ] using hquad
    linear_combination -ceG h q * hq'
  have hc2 : v0 * ((ceF f h q * ceL f ν q - ceE f q * ceM h ν q) / ceDet f h q) +
      v1 * ((v * ceF f h q * ceM h ν q - ceE f q * ceN h ν q) / ceDet f h q) +
      κ * (v1 * v) = 0 := by
    rw [hv0, hv1]; field_simp [hdet0]; rw [hD]
    have hq' : v * (ceE f q * ceG h q - ceF f h q ^ 2) * κ ^ 2 -
        (ceE f q * ceN h ν q - 2 * v * ceF f h q * ceM h ν q + v * ceG h q * ceL f ν q) * κ +
        (ceL f ν q * ceN h ν q - v * ceM h ν q ^ 2) = 0 := by
      simpa [hD, hA, v, κ] using hquad
    linear_combination ceF f h q * hq'
  calc (v0 • (((ceF f h q * ceM h ν q - ceG h q * ceL f ν q) / ceDet f h q) • partialU f q +
          ((ceF f h q * ceL f ν q - ceE f q * ceM h ν q) / ceDet f h q) • h q) +
        v1 • (((ceF f h q * ceN h ν q - v * ceG h q * ceM h ν q) / ceDet f h q) • partialU f q +
          ((v * ceF f h q * ceM h ν q - ceE f q * ceN h ν q) / ceDet f h q) • h q)) +
        κ • (v0 • partialU f q + v1 • (v • h q))
      = (v0 * ((ceF f h q * ceM h ν q - ceG h q * ceL f ν q) / ceDet f h q) +
          v1 * ((ceF f h q * ceN h ν q - v * ceG h q * ceM h ν q) / ceDet f h q) + κ * v0) •
          partialU f q +
        (v0 * ((ceF f h q * ceL f ν q - ceE f q * ceM h ν q) / ceDet f h q) +
          v1 * ((v * ceF f h q * ceM h ν q - ceE f q * ceN h ν q) / ceDet f h q) +
          κ * (v1 * v)) • h q := by module
    _ = 0 := by rw [hc1, hc2, zero_smul, zero_smul, add_zero]

/-- Quadratic equation satisfied near `p` by `skKappa` in second-kind adapted coordinates. -/
theorem IsSecondKindAdapted.skKappa_quadratic {f ν h : ℝ² → ℝ³} {ε : ℝ → ℝ} {U : Set ℝ²} {p : ℝ²}
    (ha : IsSecondKindAdapted f ν h ε U p) :
    ∀ᶠ q in 𝓝 p,
      (q 1 - p 1) * skDet f h q * skKappa f h ν ε p q ^ 2 -
        skA f h ν ε p q * skKappa f h ν ε p q +
        ((skL h ν q + ε (q 0) * skM h ν q) * skN f ν q - (q 1 - p 1) * skM h ν q ^ 2) = 0 := by
  have hnhds := ha.isOpen.mem_nhds ha.mem_domain
  obtain ⟨hE, hF, hG, hD, hL, hM, hN⟩ := ha.contDiffOn_fundamentals
  have heps_c : ContinuousAt (fun q : ℝ² ↦ ε (q 0)) p :=
    (ha.contDiffOn_eps.contDiffAt hnhds).continuousAt
  set rad : ℝ² → ℝ := fun q ↦
    skA f h ν ε p q ^ 2 - 4 * (q 1 - p 1) * skDet f h q *
      ((skL h ν q + ε (q 0) * skM h ν q) * skN f ν q - (q 1 - p 1) * skM h ν q ^ 2)
  have hA_cont : ContinuousAt (skA f h ν ε p) p := by
    have hcG := (hG.contDiffAt hnhds).continuousAt
    have hcL := (hL.contDiffAt hnhds).continuousAt
    have hcM := (hM.contDiffAt hnhds).continuousAt
    have hcF := (hF.contDiffAt hnhds).continuousAt
    have hcE := (hE.contDiffAt hnhds).continuousAt
    have hcN := (hN.contDiffAt hnhds).continuousAt
    have h1 : ContinuousAt (fun q : ℝ² ↦ q 1 - p 1) p :=
      ((PiLp.continuous_apply 2 _ 1).continuousAt).sub continuousAt_const
    exact ((hcG.mul (hcL.add (heps_c.mul hcM))).sub
      (((continuousAt_const.mul h1).mul hcF).mul hcM)).add ((h1.mul hcE).mul hcN)
  have hrad_cont : ContinuousAt rad p := by
    have hcD := (hD.contDiffAt hnhds).continuousAt
    have hcL := (hL.contDiffAt hnhds).continuousAt
    have hcM := (hM.contDiffAt hnhds).continuousAt
    have hcN := (hN.contDiffAt hnhds).continuousAt
    have h1 : ContinuousAt (fun q : ℝ² ↦ q 1 - p 1) p :=
      ((PiLp.continuous_apply 2 _ 1).continuousAt).sub continuousAt_const
    exact (hA_cont.pow 2).sub
      (((continuousAt_const.mul h1).mul hcD).mul
        (((hcL.add (heps_c.mul hcM)).mul hcN).sub (h1.mul (hcM.pow 2))))
  have hAp_ne : skA f h ν ε p p ≠ 0 := by
    have hAp : skA f h ν ε p p = skG f p * skL h ν p := by
      simp [skA_def, ha.eps_at_p]
    rw [hAp]
    exact mul_ne_zero (ha.skDet_pos ha.mem_domain).2.2.ne' ha.skL_ne_zero
  have hrad_p : 0 < rad p := by
    have : rad p = skA f h ν ε p p ^ 2 := by simp [rad]
    rw [this]
    exact sq_pos_of_ne_zero hAp_ne
  have hden_cont : ContinuousAt (fun q ↦ skA f h ν ε p q + skSignedB f h ν ε p q) p := by
    have hD_at := (hD.contDiffAt hnhds).continuousAt
    have hκh_at := ha.contDiffAt_skKappa_skKappaHat_skPrincipalV.2.1.continuousAt
    have hmul : (fun q ↦ skA f h ν ε p q + skSignedB f h ν ε p q) =ᶠ[𝓝 p]
        fun q ↦ skKappaHat f h ν ε p q * (2 * Real.sqrt (skDet f h q)) :=
      eventually_of_mem hnhds fun q hq ↦ by
        dsimp only; rw [skKappaHat_def]
        exact (div_mul_cancel₀ _
          (mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr (ha.skDet_pos hq).1).ne')).symm
    exact (hκh_at.mul (continuousAt_const.mul hD_at.sqrt)).congr hmul.symm
  filter_upwards [hrad_cont.eventually (lt_mem_nhds hrad_p),
    hden_cont.eventually_ne ha.skKappa_at_p.2.1] with q hrad_q hden0
  have hsBsq : skSignedB f h ν ε p q ^ 2 = rad q := by
    have hBsq : skB f h ν ε p q ^ 2 = rad q := Real.sq_sqrt hrad_q.le
    rw [skSignedB_def]; split_ifs <;> simp [hBsq]
  rw [skKappa_def]
  field_simp [hden0]
  linear_combination
    ((skL h ν q + ε (q 0) * skM h ν q) * skN f ν q - (q 1 - p 1) * skM h ν q ^ 2) * hsBsq

/-- In second-kind adapted coordinates `IsSecondKindAdapted f ν h ε U p`,
`(skKappa f h ν ε p, skPrincipalV f h ν ε p)` is a smooth bounded principal pair at `p`. -/
theorem IsSecondKindAdapted.isBoundedPrincipalPairAt {f ν h : ℝ² → ℝ³} {ε : ℝ → ℝ}
    {U : Set ℝ²} {p : ℝ²} (ha : IsSecondKindAdapted f ν h ε U p) :
    IsBoundedPrincipalPairAt f ν (skKappa f h ν ε p) (skPrincipalV f h ν ε p) p := by
  obtain ⟨hκ_c, _, hV_c⟩ := ha.contDiffAt_skKappa_skKappaHat_skPrincipalV
  have hV_ne : skPrincipalV f h ν ε p p ≠ 0 := by
    intro h0
    have h1 := congrArg (fun v : ℝ² ↦ v 1) h0
    simp only [skPrincipalV_apply_one, sub_self, zero_mul, ha.eps_at_p, sub_zero, mul_zero,
      PiLp.zero_apply] at h1
    exact ha.skL_ne_zero h1
  refine ⟨hκ_c, hV_c, hV_ne, ?_⟩
  filter_upwards [ha.isOpen.mem_nhds ha.mem_domain, ha.skKappa_quadratic] with q hq hquad
  have hdet0 : skDet f h q ≠ 0 := (ha.skDet_pos hq).1.ne'
  obtain ⟨hνu, hνv⟩ := ha.weingarten_equations hq
  have hfu : partialU f q = (q 1 - p 1) • h q - ε (q 0) • partialV f q :=
    eq_sub_of_add_eq (ha.partialU_add_eq hq)
  rw [fderiv_eq_partialU_add_partialV ν q, fderiv_eq_partialU_add_partialV f q, hνu, hνv, hfu]
  set κ := skKappa f h ν ε p q
  set v := q 1 - p 1
  set e := ε (q 0)
  set P := v * skM h ν q - e * skN f ν q
  set v0 := skPrincipalV f h ν ε p q 0
  set v1 := skPrincipalV f h ν ε p q 1
  have hv0 : v0 = -skM h ν q + κ * skF f h q := rfl
  have hv1 : v1 = skL h ν q - κ * (v * skE h q - e * skF f h q) := rfl
  have hD : skDet f h q = skE h q * skG f q - skF f h q ^ 2 := rfl
  have hA : skA f h ν ε p q =
      skG f q * (skL h ν q + e * skM h ν q) - 2 * v * skF f h q * skM h ν q +
        v * skE h q * skN f ν q := rfl
  have hq' : v * (skE h q * skG f q - skF f h q ^ 2) * κ ^ 2 -
      (skG f q * (skL h ν q + e * skM h ν q) - 2 * v * skF f h q * skM h ν q +
        v * skE h q * skN f ν q) * κ +
      ((skL h ν q + e * skM h ν q) * skN f ν q - v * skM h ν q ^ 2) = 0 := by
    simpa [hD, hA, v, e, κ] using hquad
  have hc1 : v0 * ((skF f h q * P - skG f q * skL h ν q) / skDet f h q) +
      v1 * ((skF f h q * skN f ν q - skG f q * skM h ν q) / skDet f h q) + κ * (v0 * v) = 0 := by
    rw [hv0, hv1]; field_simp [hdet0]; simp only [P]; rw [hD]
    linear_combination skF f h q * hq'
  have hc2 : v0 * ((skF f h q * skL h ν q - skE h q * P) / skDet f h q) +
      v1 * ((skF f h q * skM h ν q - skE h q * skN f ν q) / skDet f h q) +
      κ * (v1 - v0 * e) = 0 := by
    rw [hv0, hv1]; field_simp [hdet0]; simp only [P]; rw [hD]
    linear_combination -skE h q * hq'
  calc (v0 • (((skF f h q * P - skG f q * skL h ν q) / skDet f h q) • h q +
          ((skF f h q * skL h ν q - skE h q * P) / skDet f h q) • partialV f q) +
        v1 • (((skF f h q * skN f ν q - skG f q * skM h ν q) / skDet f h q) • h q +
          ((skF f h q * skM h ν q - skE h q * skN f ν q) / skDet f h q) • partialV f q)) +
        κ • (v0 • (v • h q - e • partialV f q) + v1 • partialV f q)
      = (v0 * ((skF f h q * P - skG f q * skL h ν q) / skDet f h q) +
          v1 * ((skF f h q * skN f ν q - skG f q * skM h ν q) / skDet f h q) + κ * (v0 * v)) •
          h q +
        (v0 * ((skF f h q * skL h ν q - skE h q * P) / skDet f h q) +
          v1 * ((skF f h q * skM h ν q - skE h q * skN f ν q) / skDet f h q) +
          κ * (v1 - v0 * e)) • partialV f q := by module
    _ = 0 := by rw [hc1, hc2, zero_smul, zero_smul, add_zero]

/-- Pulling back a bounded principal pair `(κ, V)` along a local smooth diffeomorphism `ψ`
(`ψ q₀ = p`) yields a bounded principal pair `(κ ∘ ψ, q ↦ d(ψ.symm)_{ψ q}(V (ψ q)))` for
`(f ∘ ψ, ν ∘ ψ)` at `q₀`. -/
theorem IsBoundedPrincipalPairAt.pullback_diffeo {f ν : ℝ² → ℝ³} {κ : ℝ² → ℝ} {V : ℝ² → ℝ²}
    {ψ : OpenPartialHomeomorph ℝ² ℝ²} {q₀ p : ℝ²}
    (hb : IsBoundedPrincipalPairAt f ν κ V p) (hf : ContDiffAt ℝ ∞ f p) (hν : ContDiffAt ℝ ∞ ν p)
    (hq₀ : q₀ ∈ ψ.source) (hψp : ψ q₀ = p)
    (hψ : ContDiffAt ℝ ∞ ψ q₀) (hψs : ContDiffAt ℝ ∞ ψ.symm p) :
    IsBoundedPrincipalPairAt (f ∘ ψ) (ν ∘ ψ) (κ ∘ ψ)
      (fun q ↦ fderiv ℝ ψ.symm (ψ q) (V (ψ q))) q₀ := by
  obtain ⟨hκ, hV, hV0, hrod⟩ := hb
  have hψs' : ContDiffAt ℝ ∞ ψ.symm (ψ q₀) := hψp ▸ hψs
  have hV' : ContDiffAt ℝ ∞ (fun q ↦ fderiv ℝ ψ.symm (ψ q) (V (ψ q))) q₀ :=
    contDiffAt_pullbackField hψ hψs' (hψp ▸ hV)
  have hV'_ne : fderiv ℝ ψ.symm (ψ q₀) (V (ψ q₀)) ≠ 0 := by
    intro h0
    have hinv := fderiv_openPartialHomeomorph_comp_symm hq₀ (hψ.differentiableAt (by simp))
      (hψs'.differentiableAt (by simp))
    have := congrArg (fderiv ℝ ψ q₀) h0
    rw [map_zero, ← ContinuousLinearMap.comp_apply, hinv.1, ContinuousLinearMap.id_apply,
      hψp] at this
    exact hV0 this
  refine ⟨(hψp ▸ hκ).comp q₀ hψ, hV', hV'_ne, ?_⟩
  have hsrc : ψ.source ∈ 𝓝 q₀ := ψ.open_source.mem_nhds hq₀
  have hψ_ev : ∀ᶠ q in 𝓝 q₀, DifferentiableAt ℝ ψ q :=
    ((hψ.of_le (by simp) : ContDiffAt ℝ 1 ψ q₀).eventually (by simp)).mono
      fun _ hq ↦ hq.differentiableAt one_ne_zero
  have hψs_ev : ∀ᶠ q in 𝓝 q₀, DifferentiableAt ℝ ψ.symm (ψ q) :=
    hψ.continuousAt.tendsto.eventually
      (((hψs'.of_le (by simp) : ContDiffAt ℝ 1 ψ.symm (ψ q₀)).eventually (by simp)).mono
        fun _ hq ↦ hq.differentiableAt one_ne_zero)
  have hf_ev : ∀ᶠ q in 𝓝 q₀, DifferentiableAt ℝ f (ψ q) :=
    hψ.continuousAt.tendsto.eventually
      ((((hψp ▸ hf).of_le (by simp) : ContDiffAt ℝ 1 f (ψ q₀)).eventually (by simp)).mono
        fun _ hq ↦ hq.differentiableAt one_ne_zero)
  have hν_ev : ∀ᶠ q in 𝓝 q₀, DifferentiableAt ℝ ν (ψ q) :=
    hψ.continuousAt.tendsto.eventually
      ((((hψp ▸ hν).of_le (by simp) : ContDiffAt ℝ 1 ν (ψ q₀)).eventually (by simp)).mono
        fun _ hq ↦ hq.differentiableAt one_ne_zero)
  have hrod_ev := hψ.continuousAt.tendsto.eventually (hψp ▸ hrod)
  filter_upwards [hsrc, hψ_ev, hψs_ev, hf_ev, hν_ev, hrod_ev] with q hq hψq hψsq hfq hνq hrodq
  have hinv := fderiv_openPartialHomeomorph_comp_symm hq hψq hψsq
  have hdν : fderiv ℝ (ν ∘ ψ) q (fderiv ℝ ψ.symm (ψ q) (V (ψ q))) = fderiv ℝ ν (ψ q) (V (ψ q)) := by
    rw [fderiv_comp q hνq hψq]
    exact congrArg (fderiv ℝ ν (ψ q)) (by simpa using DFunLike.congr_fun hinv.1 (V (ψ q)))
  have hdf : fderiv ℝ (f ∘ ψ) q (fderiv ℝ ψ.symm (ψ q) (V (ψ q))) = fderiv ℝ f (ψ q) (V (ψ q)) := by
    rw [fderiv_comp q hfq hψq]
    exact congrArg (fderiv ℝ f (ψ q)) (by simpa using DFunLike.congr_fun hinv.1 (V (ψ q)))
  rw [hdν, hdf]
  exact hrodq

/-- **Existence of a smooth bounded principal pair at every non-degenerate singular point (pure
ZFC)**: for any smooth wave front `(f, ν)` on `dom` and any non-degenerate singular point `p ∈ dom`,
there exist smooth `κ` and `V` satisfying `IsBoundedPrincipalPairAt f ν κ V p`. -/
theorem IsFrontOn.exists_isBoundedPrincipalPairAt {f ν : ℝ² → ℝ³} {dom : Set ℝ²}
    (hf : IsFrontOn f ν dom) {p : ℝ²} (hp : p ∈ dom) (hnd : IsNonDegenerateSingularPoint f ν p) :
    ∃ (κ : ℝ² → ℝ) (V : ℝ² → ℝ²), IsBoundedPrincipalPairAt f ν κ V p := by
  have hnhds := hf.isFrontalOn.isOpen.mem_nhds hp
  have hf_at := hf.isFrontalOn.contDiffOn_front.contDiffAt hnhds
  have hν_at := hf.isFrontalOn.contDiffOn_normal.contDiffAt hnhds
  rcases isFirstKindNonDegenerateAt_or_isSecondKindNonDegenerateAt hnd with h1 | h2
  · obtain ⟨ψ, U, h, hU, h0U, hUsrc, _, hψ0, hψ_on, hψs, _, ha⟩ :=
      hf.exists_orientedFirstKindAdaptedChart hp h1
    have hψ_at := hψ_on.contDiffAt (hU.mem_nhds h0U)
    have h0src : (0 : ℝ²) ∈ ψ.source := hUsrc h0U
    have hp_symm : p ∈ ψ.symm.source := hψ0 ▸ ψ.map_source h0src
    have hsymm_p : ψ.symm p = 0 := hψ0 ▸ ψ.left_inv h0src
    have hb0 := ha.isBoundedPrincipalPairAt
    have hpull := hb0.pullback_diffeo ((hψ0 ▸ hf_at).comp 0 hψ_at) ((hψ0 ▸ hν_at).comp 0 hψ_at)
      hp_symm hsymm_p hψs (hsymm_p.symm ▸ hψ_at)
    have hf_eq : (f ∘ ψ) ∘ ψ.symm =ᶠ[𝓝 p] f := by
      filter_upwards [ψ.open_target.mem_nhds hp_symm] with r hr
      simp [ψ.right_inv hr]
    have hν_eq : (ν ∘ ψ) ∘ ψ.symm =ᶠ[𝓝 p] ν := by
      filter_upwards [ψ.open_target.mem_nhds hp_symm] with r hr
      simp [ψ.right_inv hr]
    refine ⟨_, _, hpull.1, hpull.2.1, hpull.2.2.1, ?_⟩
    filter_upwards [hpull.2.2.2, hf_eq.fderiv (𝕜 := ℝ), hν_eq.fderiv (𝕜 := ℝ)] with r hr hfd hνd
    rwa [hfd, hνd] at hr
  · obtain ⟨ψ, U, h, ε, hU, h0U, hUsrc, _, hψ0, hψ_on, hψs, _, hsa⟩ :=
      hf.exists_stronglyAdaptedSecondKindChart hp h2
    have hψ_at := hψ_on.contDiffAt (hU.mem_nhds h0U)
    have h0src : (0 : ℝ²) ∈ ψ.source := hUsrc h0U
    have hp_symm : p ∈ ψ.symm.source := hψ0 ▸ ψ.map_source h0src
    have hsymm_p : ψ.symm p = 0 := hψ0 ▸ ψ.left_inv h0src
    have hb0 := hsa.isSecondKindAdapted.isBoundedPrincipalPairAt
    have hpull := hb0.pullback_diffeo ((hψ0 ▸ hf_at).comp 0 hψ_at) ((hψ0 ▸ hν_at).comp 0 hψ_at)
      hp_symm hsymm_p hψs (hsymm_p.symm ▸ hψ_at)
    have hf_eq : (f ∘ ψ) ∘ ψ.symm =ᶠ[𝓝 p] f := by
      filter_upwards [ψ.open_target.mem_nhds hp_symm] with r hr
      simp [ψ.right_inv hr]
    have hν_eq : (ν ∘ ψ) ∘ ψ.symm =ᶠ[𝓝 p] ν := by
      filter_upwards [ψ.open_target.mem_nhds hp_symm] with r hr
      simp [ψ.right_inv hr]
    refine ⟨_, _, hpull.1, hpull.2.1, hpull.2.2.1, ?_⟩
    filter_upwards [hpull.2.2.2, hf_eq.fderiv (𝕜 := ℝ), hν_eq.fderiv (𝕜 := ℝ)] with r hr hfd hνd
    rwa [hfd, hνd] at hr

/-- Numerator density `-(det(ν_u, f_v, ν) + det(f_u, ν_v, ν))` of twice the mean curvature `2 H =
κ + κ̃` of a frontal `(f, ν)`. -/
noncomputable def frontMeanCurvNumer (f ν : ℝ² → ℝ³) (q : ℝ²) : ℝ :=
  -(tripleProduct3 (partialU ν q) (partialV f q) (ν q) +
    tripleProduct3 (partialU f q) (partialV ν q) (ν q))

/-- Definitional unfolding of `WaveFront.frontMeanCurvNumer`. -/
theorem frontMeanCurvNumer_def (f ν : ℝ² → ℝ³) (q : ℝ²) :
    frontMeanCurvNumer f ν q =
      -(tripleProduct3 (partialU ν q) (partialV f q) (ν q) +
        tripleProduct3 (partialU f q) (partialV ν q) (ν q)) := rfl

/-- Transformation law for `frontMeanCurvNumer` under a differentiable planar map `ψ : ℝ² → ℝ²`:
`frontMeanCurvNumer (f ∘ ψ) (ν ∘ ψ) q = planarJacDet ψ q * frontMeanCurvNumer f ν (ψ q)`. -/
theorem frontMeanCurvNumer_comp {f ν : ℝ² → ℝ³} {ψ : ℝ² → ℝ²} {q : ℝ²}
    (hf : DifferentiableAt ℝ f (ψ q)) (hν : DifferentiableAt ℝ ν (ψ q))
    (hψ : DifferentiableAt ℝ ψ q) :
    frontMeanCurvNumer (f ∘ ψ) (ν ∘ ψ) q = planarJacDet ψ q * frontMeanCurvNumer f ν (ψ q) := by
  have hfu : partialU (f ∘ ψ) q =
      partialU ψ q 0 • partialU f (ψ q) + partialU ψ q 1 • partialV f (ψ q) := by
    rw [partialU_def, fderiv_comp q hf hψ, ContinuousLinearMap.comp_apply, ← partialU_def,
      fderiv_eq_partialU_add_partialV]
  have hfv : partialV (f ∘ ψ) q =
      partialV ψ q 0 • partialU f (ψ q) + partialV ψ q 1 • partialV f (ψ q) := by
    rw [partialV_def, fderiv_comp q hf hψ, ContinuousLinearMap.comp_apply, ← partialV_def,
      fderiv_eq_partialU_add_partialV]
  have hνu : partialU (ν ∘ ψ) q =
      partialU ψ q 0 • partialU ν (ψ q) + partialU ψ q 1 • partialV ν (ψ q) := by
    rw [partialU_def, fderiv_comp q hν hψ, ContinuousLinearMap.comp_apply, ← partialU_def,
      fderiv_eq_partialU_add_partialV]
  have hνv : partialV (ν ∘ ψ) q =
      partialV ψ q 0 • partialU ν (ψ q) + partialV ψ q 1 • partialV ν (ψ q) := by
    rw [partialV_def, fderiv_comp q hν hψ, ContinuousLinearMap.comp_apply, ← partialV_def,
      fderiv_eq_partialU_add_partialV]
  rw [frontMeanCurvNumer_def, frontMeanCurvNumer_def, Function.comp_apply, hfu, hfv, hνu, hνv,
    planarJacDet_def]
  simp only [tripleProduct3_add_left, tripleProduct3_add_mid, tripleProduct3_smul_left,
    tripleProduct3_smul_mid]
  rw [tripleProduct3_swap_left (partialU f (ψ q)) (partialU ν (ψ q)),
    tripleProduct3_swap_left (partialV f (ψ q)) (partialV ν (ψ q)),
    tripleProduct3_swap_left (partialV ν (ψ q)) (partialU f (ψ q)),
    tripleProduct3_swap_left (partialV f (ψ q)) (partialU ν (ψ q))]
  ring

/-- Helper: if three pairwise orthogonal vectors `u, v, n : ℝ³` satisfy `u ≠ 0`, `v ≠ 0`, and
`‖n‖ = 1`, then `tripleProduct3 u v n ≠ 0`. -/
private lemma tripleProduct3_ne_zero_of_orthog {u v n : ℝ³}
    (hu : u ≠ 0) (hv : v ≠ 0) (hn : ‖n‖ = 1)
    (huv : ⟪u, v⟫ = 0) (hun : ⟪u, n⟫ = 0) (hvn : ⟪v, n⟫ = 0) :
    tripleProduct3 u v n ≠ 0 := by
  intro h0
  have hcc : cross3 (cross3 u v) n = 0 := by
    rw [cross3_cross3_left, hun, hvn, zero_smul, zero_smul, sub_zero]
  have hlag := norm_cross3_sq (cross3 u v) n
  rw [hcc, norm_zero, ← tripleProduct3_eq_inner_cross3_left, h0, norm_cross3_of_inner_eq_zero huv,
    hn] at hlag
  have hpos : 0 < (‖u‖ * ‖v‖) ^ 2 :=
    sq_pos_of_ne_zero (mul_ne_zero (norm_ne_zero_iff.mpr hu) (norm_ne_zero_iff.mpr hv))
  linarith

/-- At any corank-one singular point `p` (`signedAreaDensity f ν p = 0` and `fderiv ℝ f p ≠ 0`) of
a smooth wave front `(f, ν)` on `U`, `frontMeanCurvNumer f ν p ≠ 0`. -/
theorem IsFrontOn.frontMeanCurvNumer_ne_zero {f ν : ℝ² → ℝ³} {U : Set ℝ²}
    (hf : IsFrontOn f ν U) {p : ℝ²} (hp : p ∈ U) (hsing : signedAreaDensity f ν p = 0)
    (hdf : fderiv ℝ f p ≠ 0) :
    frontMeanCurvNumer f ν p ≠ 0 := by
  have hcross0 : cross3 (partialU f p) (partialV f p) = 0 := by
    rw [hf.isFrontalOn.cross3_partialU_partialV_eq hp, hsing, zero_smul]
  have hν_unit : ‖ν p‖ = 1 := hf.isFrontalOn.norm_normal_eq_one hp
  have hnhds := hf.isFrontalOn.isOpen.mem_nhds hp
  have hν_d : DifferentiableAt ℝ ν p :=
    (hf.isFrontalOn.contDiffOn_normal.contDiffAt hnhds).differentiableAt (by simp)
  rcases (fderiv_ne_zero_iff_partialU_or_partialV f p).mp hdf with hfu_ne | hfv_ne
  · set c : ℝ := inner ℝ (partialU f p) (partialV f p) / ‖partialU f p‖ ^ 2
    have hfv_eq : partialV f p = c • partialU f p := by
      have htri := cross3_triple_right (partialU f p) (partialV f p)
      rw [cross3_anticomm (partialV f p) (partialU f p), hcross0, neg_zero, cross3_zero_right,
        real_inner_self_eq_norm_sq] at htri
      have h1 : ‖partialU f p‖ ^ 2 • partialV f p =
          inner ℝ (partialU f p) (partialV f p) • partialU f p :=
        eq_of_sub_eq_zero htri.symm
      have hn : ‖partialU f p‖ ^ 2 ≠ 0 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hfu_ne) |>.ne'
      calc partialV f p = (‖partialU f p‖ ^ 2)⁻¹ • (‖partialU f p‖ ^ 2 • partialV f p) := by
            rw [inv_smul_smul₀ hn]
        _ = c • partialU f p := by rw [h1, smul_smul]; simp [c, div_eq_inv_mul]
    set w : ℝ² := toLp 2 ![-c, 1]
    have hw_ne : w ≠ 0 := fun h0 ↦ one_ne_zero (congrArg (fun x : ℝ² ↦ x 1) h0)
    have hdfw : fderiv ℝ f p w = 0 := by
      rw [fderiv_eq_partialU_add_partialV, hfv_eq]
      simp [w]
    have hdνw_ne : fderiv ℝ ν p w ≠ 0 := fun h0 ↦ hw_ne (hf.legendrian_immersion hp hdfw h0)
    have horth_fu : inner ℝ (partialU f p) (fderiv ℝ ν p w) = 0 := by
      rw [partialU_def, hf.isFrontalOn.inner_fderiv_front_fderiv_normal_comm hp _ w, hdfw,
        inner_zero_right]
    have horth_ν : inner ℝ (fderiv ℝ ν p w) (ν p) = 0 :=
      inner_fderiv_unitNormal_eq_zero hf.isFrontalOn.isOpen hp hν_d
        (fun r hr ↦ hf.isFrontalOn.norm_normal_eq_one hr) w
    have hnum_eq : frontMeanCurvNumer f ν p =
        -tripleProduct3 (partialU f p) (fderiv ℝ ν p w) (ν p) := by
      have hw_dν : fderiv ℝ ν p w = (-c) • partialU ν p + partialV ν p := by
        simp [fderiv_eq_partialU_add_partialV, w]
      rw [frontMeanCurvNumer_def, hfv_eq, hw_dν]
      simp only [tripleProduct3_smul_mid, tripleProduct3_add_mid,
        tripleProduct3_swap_left (partialU ν p) (partialU f p)]
      ring
    rw [hnum_eq, neg_ne_zero]
    exact tripleProduct3_ne_zero_of_orthog hfu_ne hdνw_ne hν_unit horth_fu
      (hf.isFrontalOn.inner_partialU_normal hp) horth_ν
  · set c : ℝ := inner ℝ (partialV f p) (partialU f p) / ‖partialV f p‖ ^ 2
    have hfu_eq : partialU f p = c • partialV f p := by
      have htri := cross3_triple_right (partialV f p) (partialU f p)
      rw [hcross0, cross3_zero_right, real_inner_self_eq_norm_sq] at htri
      have h1 : ‖partialV f p‖ ^ 2 • partialU f p =
          inner ℝ (partialV f p) (partialU f p) • partialV f p :=
        eq_of_sub_eq_zero htri.symm
      have hn : ‖partialV f p‖ ^ 2 ≠ 0 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hfv_ne) |>.ne'
      calc partialU f p = (‖partialV f p‖ ^ 2)⁻¹ • (‖partialV f p‖ ^ 2 • partialU f p) := by
            rw [inv_smul_smul₀ hn]
        _ = c • partialV f p := by rw [h1, smul_smul]; simp [c, div_eq_inv_mul]
    set w : ℝ² := toLp 2 ![1, -c]
    have hw_ne : w ≠ 0 := fun h0 ↦ one_ne_zero (congrArg (fun x : ℝ² ↦ x 0) h0)
    have hdfw : fderiv ℝ f p w = 0 := by
      rw [fderiv_eq_partialU_add_partialV, hfu_eq]
      simp [w]
    have hdνw_ne : fderiv ℝ ν p w ≠ 0 := fun h0 ↦ hw_ne (hf.legendrian_immersion hp hdfw h0)
    have horth_fv : inner ℝ (partialV f p) (fderiv ℝ ν p w) = 0 := by
      rw [partialV_def, hf.isFrontalOn.inner_fderiv_front_fderiv_normal_comm hp _ w, hdfw,
        inner_zero_right]
    have horth_ν : inner ℝ (fderiv ℝ ν p w) (ν p) = 0 :=
      inner_fderiv_unitNormal_eq_zero hf.isFrontalOn.isOpen hp hν_d
        (fun r hr ↦ hf.isFrontalOn.norm_normal_eq_one hr) w
    have hnum_eq : frontMeanCurvNumer f ν p =
        -tripleProduct3 (fderiv ℝ ν p w) (partialV f p) (ν p) := by
      have hw_dν : fderiv ℝ ν p w = partialU ν p + (-c) • partialV ν p := by
        simp [fderiv_eq_partialU_add_partialV, w]
      rw [frontMeanCurvNumer_def, hfu_eq, hw_dν]
      simp only [tripleProduct3_smul_left, tripleProduct3_add_left,
        tripleProduct3_swap_left (partialV ν p) (partialV f p)]
      ring
    rw [hnum_eq, neg_ne_zero]
    exact tripleProduct3_ne_zero_of_orthog hdνw_ne hfv_ne hν_unit
      (by rwa [real_inner_comm]) horth_ν (hf.isFrontalOn.inner_partialV_normal hp)

/-- **Coordinate-free uniqueness of `(κ, V)` at any non-degenerate singular point (standard Lean
  axioms only)**:
if `(κ₁, V₁)` and `(κ₂, V₂)` both satisfy `IsBoundedPrincipalPairAt f ν κ_i V_i p` at a
non-degenerate singular point `p ∈ dom` of a smooth wave front `(f, ν)` on `dom`, then `κ₁ =ᶠ[𝓝 p]
κ₂` and there exists a smooth scalar function `c : ℝ² → ℝ` at `p` with `c p ≠ 0` such that
`V₂ =ᶠ[𝓝 p] fun q ↦ c q • V₁ q`. -/
theorem IsFrontOn.isBoundedPrincipalPairAt_unique {f ν : ℝ² → ℝ³} {dom : Set ℝ²}
    (hf : IsFrontOn f ν dom) {p : ℝ²} (hp : p ∈ dom) (hnd : IsNonDegenerateSingularPoint f ν p)
    {κ₁ κ₂ : ℝ² → ℝ} {V₁ V₂ : ℝ² → ℝ²}
    (hb₁ : IsBoundedPrincipalPairAt f ν κ₁ V₁ p) (hb₂ : IsBoundedPrincipalPairAt f ν κ₂ V₂ p) :
    κ₁ =ᶠ[𝓝 p] κ₂ ∧
      ∃ c : ℝ² → ℝ, ContDiffAt ℝ ∞ c p ∧ c p ≠ 0 ∧ V₂ =ᶠ[𝓝 p] fun q ↦ c q • V₁ q := by
  obtain ⟨hκ₁, hV₁, hV₁0, hrod₁⟩ := hb₁
  obtain ⟨_, hV₂, hV₂0, hrod₂⟩ := hb₂
  have hnhds := hf.isFrontalOn.isOpen.mem_nhds hp
  have hf_at := hf.isFrontalOn.contDiffOn_front.contDiffAt hnhds
  have hν_at := hf.isFrontalOn.contDiffOn_normal.contDiffAt hnhds
  have hdfV₁ : fderiv ℝ f p (V₁ p) ≠ 0 := by
    intro h0
    have hdν0 : fderiv ℝ ν p (V₁ p) = 0 := by
      have hr := hrod₁.self_of_nhds
      rw [h0, smul_zero, add_zero] at hr; exact hr
    exact hV₁0 (hf.legendrian_immersion hp h0 hdν0)
  have hdfV₂ : fderiv ℝ f p (V₂ p) ≠ 0 := by
    intro h0
    have hdν0 : fderiv ℝ ν p (V₂ p) = 0 := by
      have hr := hrod₂.self_of_nhds
      rw [h0, smul_zero, add_zero] at hr; exact hr
    exact hV₂0 (hf.legendrian_immersion hp h0 hdν0)
  have hcross0 : cross3 (fderiv ℝ f p (V₁ p)) (fderiv ℝ f p (V₂ p)) = 0 := by
    have hc_uv : cross3 (partialU f p) (partialV f p) = 0 := by
      rw [hf.isFrontalOn.cross3_partialU_partialV_eq hp, hnd.1, zero_smul]
    rw [fderiv_eq_partialU_add_partialV f p (V₁ p), fderiv_eq_partialU_add_partialV f p (V₂ p)]
    have hbilin : cross3 (V₁ p 0 • partialU f p + V₁ p 1 • partialV f p)
        (V₂ p 0 • partialU f p + V₂ p 1 • partialV f p) =
        (V₁ p 0 * V₂ p 1 - V₁ p 1 * V₂ p 0) • cross3 (partialU f p) (partialV f p) := by
      ext i; fin_cases i <;> simp [cross3_apply_zero, cross3_apply_one, cross3_apply_two] <;> ring
    rw [hbilin, hc_uv, smul_zero]
  have hinner_ne : inner ℝ (fderiv ℝ f p (V₁ p)) (fderiv ℝ f p (V₂ p)) ≠ 0 := by
    intro hin0
    have hlag := norm_cross3_sq (fderiv ℝ f p (V₁ p)) (fderiv ℝ f p (V₂ p))
    rw [hcross0, norm_zero, hin0] at hlag
    have hpos : 0 < ‖fderiv ℝ f p (V₁ p)‖ ^ 2 * ‖fderiv ℝ f p (V₂ p)‖ ^ 2 :=
      mul_pos (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hdfV₁))
        (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hdfV₂))
    linarith
  have hdfV_cont :
      ContinuousAt (fun q ↦ inner ℝ (fderiv ℝ f q (V₁ q)) (fderiv ℝ f q (V₂ q))) p := by
    have h1 : ContDiffAt ℝ ∞ (fun q ↦ fderiv ℝ f q (V₁ q)) p := hV₁.dirDeriv hf_at (by simp)
    have h2 : ContDiffAt ℝ ∞ (fun q ↦ fderiv ℝ f q (V₂ q)) p := hV₂.dirDeriv hf_at (by simp)
    exact (h1.inner ℝ h2).continuousAt
  have hκ_eq : κ₁ =ᶠ[𝓝 p] κ₂ := by
    filter_upwards [hnhds, hrod₁, hrod₂, hdfV_cont.eventually_ne hinner_ne]
      with q hq hr1 hr2 hin_ne
    have hd1 : fderiv ℝ ν q (V₁ q) = (-κ₁ q) • fderiv ℝ f q (V₁ q) := by
      rw [neg_smul]; exact eq_neg_of_add_eq_zero_left hr1
    have hd2 : fderiv ℝ ν q (V₂ q) = (-κ₂ q) • fderiv ℝ f q (V₂ q) := by
      rw [neg_smul]; exact eq_neg_of_add_eq_zero_left hr2
    have hsym := hf.isFrontalOn.inner_fderiv_front_fderiv_normal_comm hq (V₁ q) (V₂ q)
    rw [hd1, hd2, real_inner_smul_right, real_inner_smul_left] at hsym
    have : (-κ₂ q - -κ₁ q) * inner ℝ (fderiv ℝ f q (V₁ q)) (fderiv ℝ f q (V₂ q)) = 0 := by
      linarith
    linarith [mul_eq_zero.mp this |>.resolve_right hin_ne]
  refine ⟨hκ_eq, ?_⟩
  have hdf_p_ne : fderiv ℝ f p ≠ 0 :=
    hf.isFrontalOn.fderiv_front_ne_zero_of_isNonDegenerateSingularPoint hp hnd
  have hM_ne : frontMeanCurvNumer f ν p ≠ 0 :=
    hf.frontMeanCurvNumer_ne_zero hp hnd.1 hdf_p_ne
  have hgap_cont : ContinuousAt
      (fun q ↦ frontMeanCurvNumer f ν q - 2 * κ₁ q * signedAreaDensity f ν q) p := by
    have hM_c : ContDiffAt ℝ ∞ (frontMeanCurvNumer f ν) p := by
      have hfu : ContDiffAt ℝ ∞ (partialU f) p := hf_at.partialU (by simp)
      have hfv : ContDiffAt ℝ ∞ (partialV f) p := hf_at.partialV (by simp)
      have hνu : ContDiffAt ℝ ∞ (partialU ν) p := hν_at.partialU (by simp)
      have hνv : ContDiffAt ℝ ∞ (partialV ν) p := hν_at.partialV (by simp)
      have ht1 : ContDiffAt ℝ ∞ (fun q ↦ tripleProduct3 (partialU ν q) (partialV f q) (ν q)) p := by
        have : (fun q ↦ tripleProduct3 (partialU ν q) (partialV f q) (ν q)) =
            fun q ↦ inner ℝ (cross3 (partialU ν q) (partialV f q)) (ν q) := by
          ext q; exact tripleProduct3_eq_inner_cross3_left _ _ _
        rw [this]
        exact (contDiff_cross3_prod.contDiffAt.comp p (hνu.prodMk hfv)).inner ℝ hν_at
      have ht2 : ContDiffAt ℝ ∞ (fun q ↦ tripleProduct3 (partialU f q) (partialV ν q) (ν q)) p := by
        have : (fun q ↦ tripleProduct3 (partialU f q) (partialV ν q) (ν q)) =
            fun q ↦ inner ℝ (cross3 (partialU f q) (partialV ν q)) (ν q) := by
          ext q; exact tripleProduct3_eq_inner_cross3_left _ _ _
        rw [this]
        exact (contDiff_cross3_prod.contDiffAt.comp p (hfu.prodMk hνv)).inner ℝ hν_at
      exact (ht1.add ht2).neg
    have hΛ_c := hf.isFrontalOn.contDiffAt_signedAreaDensity hp
    exact hM_c.continuousAt.sub ((continuousAt_const.mul hκ₁.continuousAt).mul hΛ_c.continuousAt)
  have hgap_p : frontMeanCurvNumer f ν p - 2 * κ₁ p * signedAreaDensity f ν p ≠ 0 := by
    rw [hnd.1, mul_zero, sub_zero]
    exact hM_ne
  have hdetV_zero : ∀ᶠ q in 𝓝 p, V₁ q 0 * V₂ q 1 - V₁ q 1 * V₂ q 0 = 0 := by
    filter_upwards [hrod₁, hrod₂, hκ_eq, hgap_cont.eventually_ne hgap_p]
      with q hr1 hr2 hκq hgapq
    by_contra hdet_ne
    rw [← hκq] at hr2
    set D := V₁ q 0 * V₂ q 1 - V₁ q 1 * V₂ q 0
    have he0 : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) =
        (V₂ q 1 / D) • V₁ q - (V₁ q 1 / D) • V₂ q := by
      ext i; fin_cases i
      · simp only [Fin.isValue, Fin.zero_eta, PiLp.single_eq_same, PiLp.sub_apply, PiLp.smul_apply,
          smul_eq_mul]
        field_simp [hdet_ne]; simp only [D]; ring
      · simp only [Fin.isValue, Fin.mk_one, ne_eq, one_ne_zero, not_false_eq_true,
          PiLp.single_eq_of_ne, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        field_simp [hdet_ne]; simp only [D]; ring
    have he1 : EuclideanSpace.single (1 : Fin 2) (1 : ℝ) =
        -(V₂ q 0 / D) • V₁ q + (V₁ q 0 / D) • V₂ q := by
      ext i; fin_cases i
      · simp only [Fin.isValue, Fin.zero_eta, ne_eq, zero_ne_one, not_false_eq_true,
          PiLp.single_eq_of_ne, neg_smul, PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply,
          smul_eq_mul]
        field_simp [hdet_ne]; simp only [D]; ring
      · simp only [Fin.isValue, Fin.mk_one, PiLp.single_eq_same, neg_smul, PiLp.add_apply,
          PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
        field_simp [hdet_ne]; simp only [D]; ring
    have hνu_eq : partialU ν q = (-κ₁ q) • partialU f q := by
      have hcomb : fderiv ℝ ν q (EuclideanSpace.single 0 1) +
          κ₁ q • fderiv ℝ f q (EuclideanSpace.single 0 1) = 0 := by
        rw [he0, map_sub, map_smul, map_smul, map_sub, map_smul, map_smul]
        calc ((V₂ q 1 / D) • fderiv ℝ ν q (V₁ q) - (V₁ q 1 / D) • fderiv ℝ ν q (V₂ q)) +
              κ₁ q • ((V₂ q 1 / D) • fderiv ℝ f q (V₁ q) - (V₁ q 1 / D) • fderiv ℝ f q (V₂ q))
            = (V₂ q 1 / D) • (fderiv ℝ ν q (V₁ q) + κ₁ q • fderiv ℝ f q (V₁ q)) -
              (V₁ q 1 / D) • (fderiv ℝ ν q (V₂ q) + κ₁ q • fderiv ℝ f q (V₂ q)) := by module
          _ = 0 := by rw [hr1, hr2, smul_zero, smul_zero, sub_zero]
      rw [partialU_def, partialU_def, neg_smul]
      exact eq_neg_of_add_eq_zero_left hcomb
    have hνv_eq : partialV ν q = (-κ₁ q) • partialV f q := by
      have hcomb : fderiv ℝ ν q (EuclideanSpace.single 1 1) +
          κ₁ q • fderiv ℝ f q (EuclideanSpace.single 1 1) = 0 := by
        rw [he1, map_add, map_smul, map_smul, map_add, map_smul, map_smul]
        calc (-(V₂ q 0 / D)) • fderiv ℝ ν q (V₁ q) + (V₁ q 0 / D) • fderiv ℝ ν q (V₂ q) +
              κ₁ q • ((-(V₂ q 0 / D)) • fderiv ℝ f q (V₁ q) +
                (V₁ q 0 / D) • fderiv ℝ f q (V₂ q))
            = (-(V₂ q 0 / D)) • (fderiv ℝ ν q (V₁ q) + κ₁ q • fderiv ℝ f q (V₁ q)) +
              (V₁ q 0 / D) • (fderiv ℝ ν q (V₂ q) + κ₁ q • fderiv ℝ f q (V₂ q)) := by module
          _ = 0 := by rw [hr1, hr2, smul_zero, smul_zero, add_zero]
      rw [partialV_def, partialV_def, neg_smul]
      exact eq_neg_of_add_eq_zero_left hcomb
    have hgap0 : frontMeanCurvNumer f ν q - 2 * κ₁ q * signedAreaDensity f ν q = 0 := by
      rw [frontMeanCurvNumer_def, signedAreaDensity_def, hνu_eq, hνv_eq,
        tripleProduct3_smul_left, tripleProduct3_smul_mid]
      ring
    exact hgapq hgap0
  have hV₁_coord : V₁ p 0 ≠ 0 ∨ V₁ p 1 ≠ 0 := by
    by_contra! hall
    apply hV₁0
    ext i; fin_cases i <;> simp [hall]
  have hP0 : ContDiff ℝ ∞ (fun v : ℝ² ↦ v 0) :=
    (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0).contDiff
  have hP1 : ContDiff ℝ ∞ (fun v : ℝ² ↦ v 1) :=
    (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1).contDiff
  rcases hV₁_coord with hv0 | hv1
  · refine ⟨fun q ↦ V₂ q 0 / V₁ q 0,
      (hP0.contDiffAt.comp p hV₂).div (hP0.contDiffAt.comp p hV₁) hv0, ?_, ?_⟩
    · intro hc0
      have hz0 : V₂ p 0 = 0 := (div_eq_zero_iff.mp hc0).resolve_right hv0
      have hz1 : V₂ p 1 = 0 := by
        have hd := hdetV_zero.self_of_nhds
        rw [hz0, mul_zero, sub_zero] at hd
        exact (mul_eq_zero.mp hd).resolve_left hv0
      apply hV₂0; ext i; fin_cases i <;> simp [hz0, hz1]
    · filter_upwards [hdetV_zero,
        ((hP0.contDiffAt.comp p hV₁).continuousAt).eventually_ne hv0] with q hd hq0
      have hq0' : V₁ q 0 ≠ 0 := hq0
      ext i; fin_cases i
      · simp only [Fin.zero_eta, PiLp.smul_apply, smul_eq_mul]
        exact (div_mul_cancel₀ _ hq0').symm
      · simp only [Fin.mk_one, PiLp.smul_apply, smul_eq_mul]
        rw [div_mul_eq_mul_div, eq_div_iff hq0']
        linarith
  · refine ⟨fun q ↦ V₂ q 1 / V₁ q 1,
      (hP1.contDiffAt.comp p hV₂).div (hP1.contDiffAt.comp p hV₁) hv1, ?_, ?_⟩
    · intro hc0
      have hz1 : V₂ p 1 = 0 := (div_eq_zero_iff.mp hc0).resolve_right hv1
      have hz0 : V₂ p 0 = 0 := by
        have hd := hdetV_zero.self_of_nhds
        rw [hz1, mul_zero, zero_sub, neg_eq_zero] at hd
        exact (mul_eq_zero.mp hd).resolve_left hv1
      apply hV₂0; ext i; fin_cases i <;> simp [hz0, hz1]
    · filter_upwards [hdetV_zero,
        ((hP1.contDiffAt.comp p hV₁).continuousAt).eventually_ne hv1] with q hd hq1
      have hq1' : V₁ q 1 ≠ 0 := hq1
      ext i; fin_cases i
      · simp only [Fin.zero_eta, PiLp.smul_apply, smul_eq_mul]
        rw [div_mul_eq_mul_div, eq_div_iff hq1']
        linarith
      · simp only [Fin.mk_one, PiLp.smul_apply, smul_eq_mul]
        exact (div_mul_cancel₀ _ hq1').symm

/-- Invariance of `IsRidgePointAt`, `IsKthOrderRidgeAt ... 1`, and `IsKthOrderRidgeAt ... 2` across
any two smooth bounded principal pairs `(κ₁, V₁)` and `(κ₂, V₂)` at `p`. -/
theorem IsFrontOn.ridge_invariance_of_isBoundedPrincipalPairAt {f ν : ℝ² → ℝ³} {dom : Set ℝ²}
    (hf : IsFrontOn f ν dom) {p : ℝ²} (hp : p ∈ dom) (hnd : IsNonDegenerateSingularPoint f ν p)
    {κ₁ κ₂ : ℝ² → ℝ} {V₁ V₂ : ℝ² → ℝ²}
    (hb₁ : IsBoundedPrincipalPairAt f ν κ₁ V₁ p) (hb₂ : IsBoundedPrincipalPairAt f ν κ₂ V₂ p) :
    (IsRidgePointAt V₁ κ₁ p ↔ IsRidgePointAt V₂ κ₂ p) ∧
      (IsKthOrderRidgeAt V₁ κ₁ p 1 ↔ IsKthOrderRidgeAt V₂ κ₂ p 1) ∧
      (IsKthOrderRidgeAt V₁ κ₁ p 2 ↔ IsKthOrderRidgeAt V₂ κ₂ p 2) := by
  obtain ⟨hκ_eq, c, hc, hcp, hV_eq⟩ :=
    hf.isBoundedPrincipalPairAt_unique hp hnd hb₁ hb₂
  have hc_d : DifferentiableAt ℝ c p := hc.differentiableAt (by simp)
  have hVκ_d : DifferentiableAt ℝ (dirDeriv V₁ κ₁) p :=
    ((hb₁.2.1.of_le (by simp) : ContDiffAt ℝ 1 V₁ p).dirDeriv hb₁.1 (by simp)).differentiableAt
      one_ne_zero
  have h1_ev : dirDeriv V₂ κ₂ =ᶠ[𝓝 p] fun q ↦ c q * dirDeriv V₁ κ₁ q := by
    have hdκ : fderiv ℝ κ₂ =ᶠ[𝓝 p] fderiv ℝ κ₁ := hκ_eq.symm.fderiv (𝕜 := ℝ)
    filter_upwards [hdκ, hV_eq] with q hfd hv
    simp [dirDeriv_def, hfd, hv, map_smul, smul_eq_mul]
  have h1_at : dirDeriv V₂ κ₂ p = c p * dirDeriv V₁ κ₁ p := h1_ev.self_of_nhds
  have hridge : IsRidgePointAt V₁ κ₁ p ↔ IsRidgePointAt V₂ κ₂ p := by
    rw [isRidgePointAt_iff, isRidgePointAt_iff, h1_at, mul_eq_zero]
    exact ⟨fun h ↦ Or.inr h, fun h ↦ h.resolve_left hcp⟩
  have hev2 : iterDirDeriv V₂ 2 κ₂ =ᶠ[𝓝 p] iterDirDeriv (fun q ↦ c q • V₁ q) 2 κ₁ := by
    have hstep1 : dirDeriv V₂ κ₂ =ᶠ[𝓝 p] dirDeriv (fun q ↦ c q • V₁ q) κ₁ := by
      filter_upwards [h1_ev] with q hq
      rw [hq, dirDeriv_smul_field, smul_eq_mul]
    filter_upwards [hstep1.fderiv (𝕜 := ℝ), hV_eq] with q hfd hv
    change dirDeriv V₂ (dirDeriv V₂ κ₂) q =
      dirDeriv (fun r ↦ c r • V₁ r) (dirDeriv (fun r ↦ c r • V₁ r) κ₁) q
    rw [dirDeriv_def, dirDeriv_def, hfd, hv]
  have hk1 : IsKthOrderRidgeAt V₁ κ₁ p 1 ↔ IsKthOrderRidgeAt V₂ κ₂ p 1 := by
    rw [isKthOrderRidgeAt_one_iff, isKthOrderRidgeAt_one_iff]
    refine ⟨fun ⟨hr, h2⟩ ↦ ?_, fun ⟨hr, h2⟩ ↦ ?_⟩
    · refine ⟨hridge.mp hr, ?_⟩
      rw [hev2.self_of_nhds, iterDirDeriv_two_smul_field_of_eq_zero hc_d hVκ_d hr, smul_eq_mul]
      exact mul_ne_zero (sq_pos_of_ne_zero hcp).ne' h2
    · have hr1 : dirDeriv V₁ κ₁ p = 0 := hridge.mpr hr
      refine ⟨hr1, ?_⟩
      rw [hev2.self_of_nhds, iterDirDeriv_two_smul_field_of_eq_zero hc_d hVκ_d hr1,
        smul_eq_mul] at h2
      exact right_ne_zero_of_mul h2
  refine ⟨hridge, hk1, ?_⟩
  rw [isKthOrderRidgeAt_two_iff, isKthOrderRidgeAt_two_iff]
  have hev3 : iterDirDeriv V₂ 3 κ₂ =ᶠ[𝓝 p] iterDirDeriv (fun q ↦ c q • V₁ q) 3 κ₁ := by
    filter_upwards [hev2.fderiv (𝕜 := ℝ), hV_eq] with q hfd hv
    change dirDeriv V₂ (iterDirDeriv V₂ 2 κ₂) q =
      dirDeriv (fun r ↦ c r • V₁ r) (iterDirDeriv (fun r ↦ c r • V₁ r) 2 κ₁) q
    rw [dirDeriv_def, dirDeriv_def, hfd, hv]
  refine ⟨fun ⟨hr1, hr2, hr3⟩ ↦ ?_, fun ⟨hr1, hr2, hr3⟩ ↦ ?_⟩
  · refine ⟨hridge.mp hr1, ?_, ?_⟩
    · rw [hev2.self_of_nhds, iterDirDeriv_two_smul_field_of_eq_zero hc_d hVκ_d hr1, hr2, smul_zero]
    · rw [hev3.self_of_nhds,
        iterDirDeriv_three_smul_field_of_eq_zero (hb₁.2.1.of_le (by simp)) (hc.of_le (by simp))
          (hb₁.1.of_le (by simp)) hr1 hr2,
        smul_eq_mul]
      exact mul_ne_zero (pow_ne_zero 3 hcp) hr3
  · have h10 : dirDeriv V₁ κ₁ p = 0 := hridge.mpr hr1
    have h20 : iterDirDeriv V₁ 2 κ₁ p = 0 := by
      rw [hev2.self_of_nhds, iterDirDeriv_two_smul_field_of_eq_zero hc_d hVκ_d h10,
        smul_eq_mul] at hr2
      exact (mul_eq_zero.mp hr2).resolve_left (sq_pos_of_ne_zero hcp).ne'
    refine ⟨h10, h20, ?_⟩
    rw [hev3.self_of_nhds,
      iterDirDeriv_three_smul_field_of_eq_zero (hb₁.2.1.of_le (by simp)) (hc.of_le (by simp))
        (hb₁.1.of_le (by simp)) h10 h20,
      smul_eq_mul] at hr3
    exact right_ne_zero_of_mul hr3

/-- Diffeomorphism pullback invariance of `IsRidgePointAt`, `IsKthOrderRidgeAt ... 1`, and
`IsKthOrderRidgeAt ... 2`. -/
theorem ridge_pullback_diffeo_iff {κ : ℝ² → ℝ} {V : ℝ² → ℝ²}
    {ψ : OpenPartialHomeomorph ℝ² ℝ²} {q₀ p : ℝ²}
    (hκ : ContDiffAt ℝ ∞ κ p) (hV : ContDiffAt ℝ ∞ V p)
    (hq₀ : q₀ ∈ ψ.source) (hψp : ψ q₀ = p)
    (hψ : ContDiffAt ℝ ∞ ψ q₀) (hψs : ContDiffAt ℝ ∞ ψ.symm p) :
    let V' : ℝ² → ℝ² := fun q ↦ fderiv ℝ ψ.symm (ψ q) (V (ψ q))
    (IsRidgePointAt V' (κ ∘ ψ) q₀ ↔ IsRidgePointAt V κ p) ∧
      (IsKthOrderRidgeAt V' (κ ∘ ψ) q₀ 1 ↔ IsKthOrderRidgeAt V κ p 1) ∧
      (IsKthOrderRidgeAt V' (κ ∘ ψ) q₀ 2 ↔ IsKthOrderRidgeAt V κ p 2) := by
  intro V'
  have h1 := (iterDirDeriv_pullback_eventuallyEq hq₀ hψ (hψp ▸ hψs) (hψp ▸ hV) (hψp ▸ hκ)
    1).self_of_nhds
  have h2 := (iterDirDeriv_pullback_eventuallyEq hq₀ hψ (hψp ▸ hψs) (hψp ▸ hV) (hψp ▸ hκ)
    2).self_of_nhds
  have h3 := (iterDirDeriv_pullback_eventuallyEq hq₀ hψ (hψp ▸ hψs) (hψp ▸ hV) (hψp ▸ hκ)
    3).self_of_nhds
  simp only [iterDirDeriv_one, Function.comp_apply, hψp] at h1
  simp only [Function.comp_apply, hψp] at h2 h3
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [V']; rw [isRidgePointAt_iff, isRidgePointAt_iff, h1]
  · dsimp only [V']; rw [isKthOrderRidgeAt_one_iff, isKthOrderRidgeAt_one_iff, h1, h2]
  · dsimp only [V']; rw [isKthOrderRidgeAt_two_iff, isKthOrderRidgeAt_two_iff, h1, h2, h3]

/-! ### 3. Concrete witnesses (under standard Lean axioms) -/

/-- Non-vacuity witness: the standard cuspidal edge `(u, v² / 2, v³ / 3)` admits an explicit smooth
bounded principal pair at `0`. -/
theorem isBoundedPrincipalPairAt_standardCuspidalEdge :
    let f : ℝ² → ℝ³ := fun q ↦ toLp 2 ![q 0, (1 / 2 : ℝ) * q 1 ^ 2, (1 / 3 : ℝ) * q 1 ^ 3]
    let ν : ℝ² → ℝ³ := fun q ↦
      (Real.sqrt (1 + q 1 ^ 2))⁻¹ • toLp 2 ![(0 : ℝ), -q 1, 1]
    ∃ κ V, IsBoundedPrincipalPairAt f ν κ V 0 :=
  ⟨_, _, isFirstKindAdapted_standardCuspidalEdge.isBoundedPrincipalPairAt⟩

/-- Negative witness: `(κ, V) = (0, 0)` is never a bounded principal pair at any point. -/
theorem not_isBoundedPrincipalPairAt_zero (f ν : ℝ² → ℝ³) (p : ℝ²) :
    ¬ IsBoundedPrincipalPairAt f ν (fun _ ↦ 0) (fun _ ↦ 0) p :=
  fun h ↦ h.2.2.1 rfl

end WaveFront
