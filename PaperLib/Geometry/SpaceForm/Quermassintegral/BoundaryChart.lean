module

public import PaperLib.Geometry.SpaceForm.Quermassintegral.BallCurvatures

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Space-Form Quermassintegrals: Boundary Chart Reparametrization and Spectral Bounds

Shared differential-geometric and linear-algebraic utilities (under standard Lean axioms) for
constructing orthonormal-at-0 spherical and hyperbolic boundary charts (`IsSphereBoundaryChart`,
`IsHypBoundaryChart`) from smooth hypersurface immersions and for bounding principal curvatures
under congruent second fundamental forms.

## Main declarations

* `SpaceForm.orthonormalizeLinearMap`: orthonormalizes an injective linear map from
  `EuclideanSpace ℝ (Fin n)` into a finite-dimensional inner product space.
* `SpaceForm.isSphereBoundaryChart_of_immersion`: constructs an `IsSphereBoundaryChart` from a
  smooth spherical hypersurface immersion and unit normal field.
* `SpaceForm.isHypBoundaryChart_of_immersion`: constructs an `IsHypBoundaryChart` from a smooth
  hyperbolic hypersurface immersion and unit normal field.
* `SpaceForm.pos_eigenvalues_of_congruent_form`, `SpaceForm.eigenvalues_le_of_quad_le`:
  positivity and upper bounds for eigenvalues of self-adjoint operators under congruent forms.
-/

public section
noncomputable section

open Filter Function MeasureTheory Metric Module Set TauCeti
open scoped RealInnerProductSpace Topology

namespace SpaceForm

/-! ### 1. Orthonormal Reparametrization and Spectral Bounds -/

/-- Reparametrizes an injective linear map `L : EuclideanSpace ℝ (Fin n) →L[ℝ] E` by a continuous
linear equivalence `M` of `EuclideanSpace ℝ (Fin n)` so that `L ∘ M` is an isometry. -/
theorem orthonormalizeLinearMap {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (L : EuclideanSpace ℝ (Fin n) →L[ℝ] E) (hL : Injective L) :
    ∃ M : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n),
      ∀ v w, ⟪L (M v), L (M w)⟫ = ⟪v, w⟫ := by
  let W : Submodule ℝ E := LinearMap.range L.toLinearMap
  have hdim : Module.finrank ℝ W = n := by
    rw [LinearEquiv.finrank_eq (LinearEquiv.ofInjective L.toLinearMap hL).symm,
      finrank_euclideanSpace_fin]
  obtain ⟨ι, _, hιW, _, _, _⟩ := exists_orth_frame W hdim
  let e : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] W := LinearEquiv.ofInjective L.toLinearMap hL
  let gW : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] W :=
    { toFun := fun v ↦ ⟨ι v, hιW v⟩
      map_add' := fun u v ↦ Subtype.ext (ι.map_add u v)
      map_smul' := fun c v ↦ Subtype.ext (ι.map_smul c v) }
  let f : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) := e.symm.toLinearMap.comp gW
  have hf_inj : Injective f := by
    intro u v huv
    have h1 : gW u = gW v := e.symm.injective huv
    exact ι.injective (congrArg Subtype.val h1)
  let M : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (LinearEquiv.ofInjectiveEndo f hf_inj).toContinuousLinearEquiv
  refine ⟨M, fun v w ↦ ?_⟩
  have hLM : ∀ u, L (M u) = ι u := fun u ↦ by
    have h2 : e (f u) = gW u := e.apply_symm_apply (gW u)
    exact congrArg Subtype.val h2
  rw [hLM v, hLM w, ι.inner_map_map]

/-- If `S₁` is symmetric on `EuclideanSpace ℝ (Fin n)` and `⟪S₁ v, v⟫ = c * ⟪S₀ (M v), M v⟫` for
some `c > 0`, a symmetric strictly positive operator `S₀`, and an invertible `M`, then every
eigenvalue of `S₁` is strictly positive. -/
theorem pos_eigenvalues_of_congruent_form {n : ℕ}
    {S₁ S₀ : Module.End ℝ (EuclideanSpace ℝ (Fin n))}
    (hS₁ : S₁.IsSymmetric) (hS₀ : S₀.IsSymmetric)
    (hpos₀ : ∀ i : Fin n, 0 < hS₀.eigenvalues (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)) i)
    {c : ℝ} (hc : 0 < c)
    (M : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (hform : ∀ v, ⟪S₁ v, v⟫ = c * ⟪S₀ (M v), M v⟫)
    (i : Fin n) :
    0 < hS₁.eigenvalues (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)) i := by
  let hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  let b₁ := hS₁.eigenvectorBasis hn
  let b₀ := hS₀.eigenvectorBasis hn
  have h1 : hS₁.eigenvalues hn i = ⟪S₁ (b₁ i), b₁ i⟫ := by
    rw [hS₁.apply_eigenvectorBasis hn i, RCLike.ofReal_real_eq_id, id_eq, inner_smul_left,
      real_inner_self_eq_norm_sq, b₁.orthonormal.1 i, one_pow, mul_one, starRingEnd_apply,
      star_trivial]
  let w : EuclideanSpace ℝ (Fin n) := M (b₁ i)
  have hw_ne : w ≠ 0 := fun h0 ↦ by
    have hb0 : b₁ i = 0 := M.injective (by simpa [w] using h0)
    have hnorm := b₁.orthonormal.1 i
    rw [hb0, norm_zero] at hnorm; exact zero_ne_one hnorm
  have hS₀w : 0 < ⟪S₀ w, w⟫ := by
    let c : Fin n → ℝ := fun j ↦ ⟪b₀ j, w⟫
    have hw_eq : w = ∑ j : Fin n, c j • b₀ j := by
      conv_lhs => rw [← b₀.sum_repr w]
      simp [c, b₀.repr_apply_apply]
    have hSw_eq : S₀ w = ∑ j : Fin n, (c j * hS₀.eigenvalues hn j) • b₀ j := by
      conv_lhs => rw [hw_eq]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, hS₀.apply_eigenvectorBasis hn j, RCLike.ofReal_real_eq_id, id_eq, smul_smul]
    have hsum : ⟪S₀ w, w⟫ = ∑ j : Fin n, hS₀.eigenvalues hn j * c j ^ 2 := by
      conv_lhs => rw [hSw_eq, hw_eq]
      simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, starRingEnd_apply,
        star_trivial]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_eq_single j]
      · rw [real_inner_self_eq_norm_sq, b₀.orthonormal.1 j, one_pow, mul_one]; ring
      · intro k _ hkj; rw [b₀.orthonormal.2 hkj, mul_zero]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    rw [hsum]
    have hne_coeff : ∃ j : Fin n, c j ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hw_ne (b₀.repr.injective (by ext j; simpa [c, b₀.repr_apply_apply] using hall j))
    obtain ⟨j₀, hj₀⟩ := hne_coeff
    exact Finset.sum_pos' (fun j _ ↦ mul_nonneg (hpos₀ j).le (sq_nonneg _))
      ⟨j₀, Finset.mem_univ j₀, mul_pos (hpos₀ j₀) (sq_pos_of_ne_zero hj₀)⟩
  rw [h1, hform (b₁ i)]
  exact mul_pos hc hS₀w

/-- Upper bound on all eigenvalues of a symmetric operator `S` from a quadratic form bound
`⟪S v, v⟫ ≤ b * ‖v‖ ^ 2`. -/
theorem eigenvalues_le_of_quad_le {n : ℕ}
    {S : Module.End ℝ (EuclideanSpace ℝ (Fin n))} (hS : S.IsSymmetric)
    {b : ℝ} (hb : ∀ v, ⟪S v, v⟫ ≤ b * ‖v‖ ^ 2) (i : Fin n) :
    hS.eigenvalues (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)) i ≤ b := by
  let hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  let basis := hS.eigenvectorBasis hn
  have h1 : hS.eigenvalues hn i = ⟪S (basis i), basis i⟫ := by
    rw [hS.apply_eigenvectorBasis hn i, RCLike.ofReal_real_eq_id, id_eq, inner_smul_left,
      real_inner_self_eq_norm_sq, basis.orthonormal.1 i, one_pow, mul_one, starRingEnd_apply,
      star_trivial]
  have h2 := hb (basis i)
  rw [basis.orthonormal.1 i, one_pow, mul_one] at h2
  linarith

/-! ### 2. Spherical Immersion to `IsSphereBoundaryChart` -/

/-- Continuity of the ambient Euclidean coordinate map on `SphereSpace n c`. -/
theorem continuous_sphereSpace_val (n : ℕ) (c : ℝ) :
    Continuous (fun x : SphereSpace n c ↦ (x.val : EuclideanSpace ℝ (Fin (n + 1)))) := by
  simpa only [comp_def, SphereSpace.toSphereHomeomorph_apply] using
    continuous_subtype_val.comp (SphereSpace.toSphereHomeomorph n c).continuous

private lemma inner_self_fderiv_zero_of_norm_one {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {r : ℝ} (hr : 0 < r) {φ : EuclideanSpace ℝ (Fin n) → E}
    (hφ : ContDiffOn ℝ ⊤ φ (Metric.ball 0 r))
    (hnorm : ∀ y ∈ Metric.ball 0 r, ‖φ y‖ = 1) (v : EuclideanSpace ℝ (Fin n)) :
    ⟪fderiv ℝ φ 0 v, φ 0⟫ = 0 := by
  have hd : DifferentiableAt ℝ φ 0 :=
    (hφ.contDiffAt (Metric.ball_mem_nhds 0 hr)).differentiableAt (by simp)
  have h0 : fderiv ℝ (fun y ↦ ‖φ y‖ ^ 2) 0 = 0 := by
    have hev : (fun y ↦ ‖φ y‖ ^ 2) =ᶠ[𝓝 (0 : EuclideanSpace ℝ (Fin n))] fun _ ↦ (1 : ℝ) :=
      Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hr) fun y hy ↦ by
        dsimp only; rw [hnorm y hy, one_pow]
    rw [hev.fderiv_eq]; simp
  have hns := hd.hasFDerivAt.norm_sq.fderiv
  have hv := congrArg (fun F : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ ↦ F v) (h0.symm.trans hns)
  simp only [zero_apply, smul_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
    innerSL_apply_apply, nsmul_eq_mul, Nat.cast_ofNat] at hv
  rw [real_inner_comm] at hv
  linarith

private lemma inner_self_fderiv_zero_of_lorentz_neg_one {n : ℕ} {r : ℝ} (hr : 0 < r)
    {φ : EuclideanSpace ℝ (Fin n) → DeSitterAmbient n}
    (hφ : ContDiffOn ℝ ⊤ φ (Metric.ball 0 r))
    (hmem : ∀ y ∈ Metric.ball 0 r, φ y ∈ TauCeti.hyperboloid (EuclideanAmbient n))
    (v : EuclideanSpace ℝ (Fin n)) :
    TauCeti.lorentzForm (fderiv ℝ φ 0 v) (φ 0) = 0 := by
  have hd : DifferentiableAt ℝ φ 0 :=
    (hφ.contDiffAt (Metric.ball_mem_nhds 0 hr)).differentiableAt (by simp)
  have hd1 : DifferentiableAt ℝ (fun y ↦ (φ y).1) 0 := differentiableAt_fst.comp 0 hd
  have hd2 : DifferentiableAt ℝ (fun y ↦ (φ y).2) 0 := differentiableAt_snd.comp 0 hd
  have h0 : fderiv ℝ (fun y ↦ ‖(φ y).2‖ ^ 2 - (φ y).1 ^ 2) 0 = 0 := by
    have hev : (fun y ↦ ‖(φ y).2‖ ^ 2 - (φ y).1 ^ 2) =ᶠ[𝓝 (0 : EuclideanSpace ℝ (Fin n))]
        fun _ ↦ (-1 : ℝ) :=
      Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hr) fun y hy ↦ by
        dsimp only
        have hm := (TauCeti.mem_hyperboloid.mp (hmem y hy)).2
        rw [TauCeti.minkowskiNormSq_def] at hm
        linarith
    rw [hev.fderiv_eq]; simp
  have hdiff := (hd2.hasFDerivAt.norm_sq.sub (hd1.hasFDerivAt.pow 2)).fderiv
  have hv := congrArg (fun F : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ ↦ F v) (h0.symm.trans hdiff)
  simp only [zero_apply, sub_apply, smul_apply, ContinuousLinearMap.coe_comp,
    Function.comp_apply, innerSL_apply_apply, nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat] at hv
  norm_num at hv
  have hf1 : fderiv ℝ (fun y ↦ (φ y).1) 0 v = (fderiv ℝ φ 0 v).1 := by
    change fderiv ℝ (Prod.fst ∘ φ) 0 v = (fderiv ℝ φ 0 v).1
    rw [fderiv_comp 0 differentiableAt_fst hd, fderiv_fst]; rfl
  have hf2 : fderiv ℝ (fun y ↦ (φ y).2) 0 v = (fderiv ℝ φ 0 v).2 := by
    change fderiv ℝ (Prod.snd ∘ φ) 0 v = (fderiv ℝ φ 0 v).2
    rw [fderiv_comp 0 differentiableAt_snd hd, fderiv_snd]; rfl
  rw [hf1, hf2] at hv
  rw [TauCeti.lorentzForm_apply, real_inner_comm]
  linarith

/-- Variant of `isSphereBoundaryChart_of_immersion` exposing the linear reparametrization `M`
so `φ = ψ ∘ M` and `ν = N ∘ M` (in particular `ν 0 = N 0`). -/
theorem isSphereBoundaryChart_of_immersion_exists_linearEquiv {n : ℕ} {K : Set (SphereAmbient n)}
    {p : SphereAmbient n} {r₀ δ₀ : ℝ} (hr₀ : 0 < r₀) (hδ₀ : 0 < δ₀)
    {ψ N : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 2))}
    (hψ0 : ψ 0 = (p.val : EuclideanSpace ℝ (Fin (n + 2))))
    (hψd : ContDiffOn ℝ ⊤ ψ (Metric.ball 0 r₀))
    (hNd : ContDiffOn ℝ ⊤ N (Metric.ball 0 r₀))
    (hunit : ∀ y ∈ Metric.ball 0 r₀, ‖ψ y‖ = 1 ∧ ‖N y‖ = 1 ∧ ⟪ψ y, N y⟫ = 0 ∧
      ∀ v, ⟪fderiv ℝ ψ y v, N y⟫ = 0)
    (hinj : Injective (fderiv ℝ ψ 0))
    (hmem : ∀ y ∈ Metric.ball 0 r₀, ∀ s ∈ Ioo (-δ₀) δ₀, ∀ x : SphereAmbient n,
      (x.val : EuclideanSpace ℝ (Fin (n + 2))) = Real.cos s • ψ y + Real.sin s • N y →
        (x ∈ K ↔ s ≤ 0)) :
    ∃ M : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n),
      (∀ v w, ⟪fderiv ℝ ψ 0 (M v), fderiv ℝ ψ 0 (M w)⟫ = ⟪v, w⟫) ∧
      IsSphereBoundaryChart K p (ψ ∘ M) (N ∘ M) := by
  obtain ⟨M, hM⟩ := orthonormalizeLinearMap (fderiv ℝ ψ 0) hinj
  let φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 2)) := ψ ∘ M
  let ν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 2)) := N ∘ M
  let cM : ℝ := ‖(M : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))‖ + 1
  have hcM : 0 < cM := by positivity
  let r₁ : ℝ := r₀ / cM
  have hr₁ : 0 < r₁ := div_pos hr₀ hcM
  have hM_maps : MapsTo M (Metric.ball 0 r₁) (Metric.ball 0 r₀) := by
    intro y hy
    rw [mem_ball_zero_iff] at hy ⊢
    calc ‖M y‖ ≤ ‖(M : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))‖ * ‖y‖ :=
          M.toContinuousLinearMap.le_opNorm y
      _ ≤ cM * ‖y‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg y)
      _ < cM * r₁ := mul_lt_mul_of_pos_left hy hcM
      _ = r₀ := mul_div_cancel₀ r₀ hcM.ne'
  have hφ0 : φ 0 = (p.val : EuclideanSpace ℝ (Fin (n + 2))) := by
    simp [φ, hψ0]
  have hφd : ContDiffOn ℝ ⊤ φ (Metric.ball 0 r₁) :=
    hψd.comp M.toContinuousLinearMap.contDiff.contDiffOn hM_maps
  have hνd : ContDiffOn ℝ ⊤ ν (Metric.ball 0 r₁) :=
    hNd.comp M.toContinuousLinearMap.contDiff.contDiffOn hM_maps
  have hunit' : ∀ y ∈ Metric.ball 0 r₁, ‖φ y‖ = 1 ∧ ‖ν y‖ = 1 ∧ ⟪φ y, ν y⟫ = 0 ∧
      ∀ v, ⟪fderiv ℝ φ y v, ν y⟫ = 0 := by
    intro y hy
    have hMy := hM_maps hy
    obtain ⟨h1, h2, h3, h4⟩ := hunit (M y) hMy
    refine ⟨h1, h2, h3, fun v ↦ ?_⟩
    have hd : DifferentiableAt ℝ ψ (M y) :=
      (hψd.contDiffAt (isOpen_ball.mem_nhds hMy)).differentiableAt (by simp)
    have hcomp : fderiv ℝ φ y = (fderiv ℝ ψ (M y)).comp M.toContinuousLinearMap :=
      (hd.hasFDerivAt.comp y M.hasFDerivAt).fderiv
    rw [hcomp, ContinuousLinearMap.comp_apply]
    exact h4 (M v)
  have hIso : ∀ v w, ⟪fderiv ℝ φ 0 v, fderiv ℝ φ 0 w⟫ = ⟪v, w⟫ := by
    intro v w
    have hd : DifferentiableAt ℝ ψ (M 0) := by
      rw [map_zero]; exact (hψd.contDiffAt (Metric.ball_mem_nhds 0 hr₀)).differentiableAt (by simp)
    have hcomp : fderiv ℝ φ 0 = (fderiv ℝ ψ (M 0)).comp M.toContinuousLinearMap :=
      (hd.hasFDerivAt.comp 0 M.hasFDerivAt).fderiv
    rw [hcomp, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, map_zero]
    exact hM v w
  let Eamb := EuclideanSpace ℝ (Fin (n + 2))
  let Dom := (EuclideanSpace ℝ (Fin n) × ℝ) × ℝ
  let Φ : Dom → Eamb := fun q ↦ q.2 • (Real.cos q.1.2 • φ q.1.1 + Real.sin q.1.2 • ν q.1.1)
  let a₀ : Dom := ((0, 0), 1)
  have hφ_cd : ContDiffAt ℝ ⊤ φ 0 := hφd.contDiffAt (Metric.ball_mem_nhds 0 hr₁)
  have hν_cd : ContDiffAt ℝ ⊤ ν 0 := hνd.contDiffAt (Metric.ball_mem_nhds 0 hr₁)
  have hq11_cd : ContDiffAt ℝ ⊤ (fun q : Dom ↦ q.1.1) a₀ :=
    contDiffAt_fst.comp a₀ contDiffAt_fst
  have hq12_cd : ContDiffAt ℝ ⊤ (fun q : Dom ↦ q.1.2) a₀ :=
    contDiffAt_snd.comp a₀ contDiffAt_fst
  have hΦ_cd : ContDiffAt ℝ ⊤ Φ a₀ := by
    have hc1 : ContDiffAt ℝ ⊤ (fun q : Dom ↦ q.2) a₀ := contDiffAt_snd
    have hc2 : ContDiffAt ℝ ⊤ (fun q : Dom ↦ Real.cos q.1.2) a₀ :=
      Real.contDiff_cos.contDiffAt.comp a₀ hq12_cd
    have hc3 : ContDiffAt ℝ ⊤ (fun q : Dom ↦ φ q.1.1) a₀ :=
      ContDiffAt.comp (g := φ) (f := fun q : Dom ↦ q.1.1) a₀ hφ_cd hq11_cd
    have hc4 : ContDiffAt ℝ ⊤ (fun q : Dom ↦ Real.sin q.1.2) a₀ :=
      Real.contDiff_sin.contDiffAt.comp a₀ hq12_cd
    have hc5 : ContDiffAt ℝ ⊤ (fun q : Dom ↦ ν q.1.1) a₀ :=
      ContDiffAt.comp (g := ν) (f := fun q : Dom ↦ q.1.1) a₀ hν_cd hq11_cd
    exact hc1.smul ((hc2.smul hc3).add (hc4.smul hc5))
  let π11 : Dom →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) ℝ).comp
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n) × ℝ) ℝ)
  let π12 : Dom →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) ℝ).comp
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n) × ℝ) ℝ)
  let π2 : Dom →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n) × ℝ) ℝ
  let DΦ_lin : Dom →L[ℝ] Eamb :=
    (fderiv ℝ φ 0).comp π11 + π12.smulRight (ν 0) + π2.smulRight (φ 0)
  have hΦ_deriv : HasFDerivAt Φ DΦ_lin a₀ := by
    have hq2 : HasFDerivAt (fun q : Dom ↦ q.2) π2 a₀ := π2.hasFDerivAt
    have hq11 : HasFDerivAt (fun q : Dom ↦ q.1.1) π11 a₀ := π11.hasFDerivAt
    have hq12 : HasFDerivAt (fun q : Dom ↦ q.1.2) π12 a₀ := π12.hasFDerivAt
    have hcos : HasFDerivAt (fun q : Dom ↦ Real.cos q.1.2) (0 : Dom →L[ℝ] ℝ) a₀ := by
      have h := (Real.hasDerivAt_cos (0 : ℝ)).comp_hasFDerivAt a₀ hq12
      rw [Real.sin_zero, neg_zero, zero_smul] at h; exact h
    have hsin : HasFDerivAt (fun q : Dom ↦ Real.sin q.1.2) π12 a₀ := by
      have h := (Real.hasDerivAt_sin (0 : ℝ)).comp_hasFDerivAt a₀ hq12
      rw [Real.cos_zero, one_smul] at h; exact h
    have hφ_d : HasFDerivAt (fun q : Dom ↦ φ q.1.1) ((fderiv ℝ φ 0).comp π11) a₀ :=
      HasFDerivAt.comp (g := φ) (f := fun q : Dom ↦ q.1.1) a₀
        ((hφ_cd.differentiableAt (by simp)).hasFDerivAt) hq11
    have hν_d : HasFDerivAt (fun q : Dom ↦ ν q.1.1) ((fderiv ℝ ν 0).comp π11) a₀ :=
      HasFDerivAt.comp (g := ν) (f := fun q : Dom ↦ q.1.1) a₀
        ((hν_cd.differentiableAt (by simp)).hasFDerivAt) hq11
    have htot := hq2.smul ((hcos.smul hφ_d).add (hsin.smul hν_d))
    refine htot.congr_fderiv (ContinuousLinearMap.ext fun dq ↦ ?_)
    simp [DΦ_lin, π11, π12, π2, a₀, Real.cos_zero, Real.sin_zero]
  have hu0 := hunit' 0 (Metric.mem_ball_self hr₁)
  have hφ0_orth : ∀ v, ⟪fderiv ℝ φ 0 v, φ 0⟫ = 0 :=
    inner_self_fderiv_zero_of_norm_one hr₁ hφd (fun y hy ↦ (hunit' y hy).1)
  have hDΦ_inj : Injective DΦ_lin := by
    intro q₁ q₂ hq
    have hsub : DΦ_lin (q₁ - q₂) = 0 := by rw [map_sub, hq, sub_self]
    set dq := q₁ - q₂
    have hdq_eq : fderiv ℝ φ 0 dq.1.1 + dq.1.2 • ν 0 + dq.2 • φ 0 = 0 := hsub
    have h1 : dq.2 = 0 := by
      have h := congrArg (fun w ↦ ⟪w, φ 0⟫) hdq_eq
      simp only [inner_add_left, inner_smul_left, inner_zero_left, hφ0_orth,
        real_inner_self_eq_norm_sq, hu0.1, one_pow, starRingEnd_apply, star_trivial,
        mul_one, zero_add] at h
      rw [real_inner_comm, hu0.2.2.1, mul_zero, zero_add] at h
      exact h
    have h2 : dq.1.2 = 0 := by
      have h := congrArg (fun w ↦ ⟪w, ν 0⟫) hdq_eq
      simp only [inner_add_left, inner_smul_left, inner_zero_left, hu0.2.2.2, hu0.2.1,
        real_inner_self_eq_norm_sq, one_pow, hu0.2.2.1, starRingEnd_apply, star_trivial,
        mul_zero, mul_one, zero_add, add_zero] at h
      exact h
    have h3 : dq.1.1 = 0 := by
      rw [h1, h2, zero_smul, zero_smul, add_zero, add_zero] at hdq_eq
      exact inj_of_isometry_fderiv hIso (hdq_eq.trans (map_zero _).symm)
    exact sub_eq_zero.mp (Prod.ext (Prod.ext h3 h2) h1)
  have hdim_eq : Module.finrank ℝ Dom = Module.finrank ℝ Eamb := by
    simp only [Dom, Eamb, Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin]
  let DΦ_equiv : Dom ≃L[ℝ] Eamb :=
    (LinearEquiv.ofInjectiveOfFinrankEq DΦ_lin.toLinearMap hDΦ_inj hdim_eq).toContinuousLinearEquiv
  have hΦ_hasDeriv : HasFDerivAt Φ (DΦ_equiv : Dom →L[ℝ] Eamb) a₀ := hΦ_deriv
  let e := hΦ_cd.toOpenPartialHomeomorph Φ hΦ_hasDeriv (by simp)
  have ha₀_src : a₀ ∈ e.source :=
    hΦ_cd.mem_toOpenPartialHomeomorph_source hΦ_hasDeriv (by simp)
  obtain ⟨ε₁, hε₁, hball_src⟩ := Metric.isOpen_iff.mp e.open_source a₀ ha₀_src
  let r : ℝ := min (r₁ / 2) (ε₁ / 3)
  let δ : ℝ := min (δ₀ / 2) (min (Real.pi / 4) (ε₁ / 3))
  let τ : ℝ := min (1 / 2) (ε₁ / 3)
  have hr : 0 < r := lt_min (half_pos hr₁) (by positivity)
  have hδ : 0 < δ := lt_min (half_pos hδ₀) (lt_min (by positivity) (by positivity))
  have hτ : 0 < τ := lt_min (by norm_num) (by positivity)
  let W : Set Dom := (Metric.ball 0 r ×ˢ Ioo (-δ) δ) ×ˢ Ioo (1 - τ) (1 + τ)
  have hW_open : IsOpen W := (Metric.isOpen_ball.prod isOpen_Ioo).prod isOpen_Ioo
  have hW_sub : W ⊆ e.source := by
    rintro ⟨⟨y, s⟩, t⟩ ⟨⟨hy, hs⟩, ht⟩
    refine hball_src ?_
    rw [Metric.mem_ball, Prod.dist_eq, Prod.dist_eq]
    have hy' : dist y 0 < ε₁ / 3 := (mem_ball.mp hy).trans_le (min_le_right _ _)
    have hs' : dist s 0 < ε₁ / 3 := by
      rw [Real.dist_eq, sub_zero]
      exact (abs_lt.mpr hs).trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have ht' : dist t 1 < ε₁ / 3 := by
      rw [Real.dist_eq, abs_lt]
      dsimp only [τ] at ht
      have hm : min (1 / 2 : ℝ) (ε₁ / 3) ≤ ε₁ / 3 := min_le_right _ _
      exact ⟨by linarith [ht.1, hm], by linarith [ht.2, hm]⟩
    exact max_lt (max_lt hy' hs') ht' |> fun h ↦ h.trans (by linarith)
  let U : Set (SphereAmbient n) :=
    {x | (x.val : Eamb) ∈ e.target ∧ e.symm (x.val : Eamb) ∈ W}
  have hcont_S : Continuous (fun z : SphereAmbient n ↦ (z.val : Eamb)) :=
    continuous_sphereSpace_val (n + 1) 1
  have hU_open : IsOpen U := by
    refine isOpen_iff_mem_nhds.mpr fun x hx ↦ ?_
    have h1 : ∀ᶠ z in 𝓝 x, (z.val : Eamb) ∈ e.target :=
      hcont_S.continuousAt.preimage_mem_nhds (e.open_target.mem_nhds hx.1)
    have h2 : ∀ᶠ z in 𝓝 x, e.symm (z.val : Eamb) ∈ W := by
      have hs_cont : ContinuousAt e.symm (x.val : Eamb) :=
        e.continuousOn_symm.continuousAt (e.open_target.mem_nhds hx.1)
      have hc2 : ContinuousAt (fun z : SphereAmbient n ↦ e.symm (z.val : Eamb)) x :=
        ContinuousAt.comp (g := e.symm) (f := fun z : SphereAmbient n ↦ (z.val : Eamb))
          hs_cont hcont_S.continuousAt
      exact hc2.preimage_mem_nhds (hW_open.mem_nhds hx.2)
    filter_upwards [h1, h2] with z hz1 hz2
    exact ⟨hz1, hz2⟩
  have hΦ_val : ∀ y s, Φ ((y, s), 1) = Real.cos s • φ y + Real.sin s • ν y := fun y s ↦ by
    simp [Φ]
  have hΦ_norm : ∀ y ∈ Metric.ball 0 r₁, ∀ s : ℝ,
      ‖Real.cos s • φ y + Real.sin s • ν y‖ = 1 := by
    intro y hy s
    obtain ⟨h1, h2, h3, _⟩ := hunit' y hy
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [@norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      h1, h2, mul_one, mul_one, inner_smul_left, inner_smul_right, h3,
      starRingEnd_apply, star_trivial, mul_zero, mul_zero, mul_zero, add_zero, sq_abs, sq_abs]
    linarith [Real.cos_sq_add_sin_sq s]
  refine ⟨M, hM, r, hr, δ, hδ, U, hU_open, ?_, hφ0,
    hφd.mono (Metric.ball_subset_ball (by linarith [min_le_left (r₁ / 2) (ε₁ / 3)])),
    hνd.mono (Metric.ball_subset_ball (by linarith [min_le_left (r₁ / 2) (ε₁ / 3)])),
    fun y hy ↦ hunit' y (Metric.ball_subset_ball (by linarith [min_le_left (r₁ / 2) (ε₁ / 3)]) hy),
    hIso, ?_, ?_⟩
  · have ha₀_W : a₀ ∈ W :=
      ⟨⟨Metric.mem_ball_self hr, ⟨by linarith, hδ⟩⟩, ⟨by linarith, by linarith⟩⟩
    have hp_eq : Φ a₀ = (p.val : Eamb) := by
      dsimp only [Φ, a₀]; rw [Real.cos_zero, Real.sin_zero, hφ0]; simp
    refine ⟨?_, ?_⟩
    · rw [← hp_eq]; exact e.map_source ha₀_src
    · rw [← hp_eq]; change e.symm (e a₀) ∈ W; rw [e.left_inv ha₀_src]; exact ha₀_W
  · intro x hx
    set q := e.symm (x.val : Eamb)
    have hq_W : q ∈ W := hx.2
    have hq_src : q ∈ e.source := hW_sub hq_W
    have hΦq : Φ q = (x.val : Eamb) := e.right_inv hx.1
    have hq_r₁ : q.1.1 ∈ Metric.ball 0 r₁ :=
      Metric.ball_subset_ball (by linarith [min_le_left (r₁ / 2) (ε₁ / 3)]) hq_W.1.1
    have hnorm_x : ‖(x.val : Eamb)‖ = 1 := x.norm_val
    have hnorm_q : ‖Φ q‖ = q.2 := by
      dsimp only [Φ]
      rw [norm_smul, Real.norm_of_nonneg (by linarith [hq_W.2.1, min_le_left (1 / 2 : ℝ) (ε₁ / 3)]),
        hΦ_norm _ hq_r₁, mul_one]
    have hq2 : q.2 = 1 := by linarith [hΦq ▸ hnorm_q]
    refine ⟨q.1, ⟨hq_W.1, ?_⟩, ?_⟩
    · have h1 := hΦq.symm; dsimp only [Φ] at h1; rw [hq2, one_smul] at h1; exact h1
    · rintro ⟨y', s'⟩ ⟨hy', hxs'⟩
      have hmemW : ((y', s'), (1 : ℝ)) ∈ W := ⟨hy', ⟨by linarith, by linarith⟩⟩
      have hsrc' : ((y', s'), (1 : ℝ)) ∈ e.source := hW_sub hmemW
      have hΦ' : Φ ((y', s'), 1) = (x.val : Eamb) := by rw [hΦ_val, hxs']
      have h_inj := e.injOn hsrc' hq_src (hΦ'.trans hΦq.symm)
      exact congrArg Prod.fst h_inj
  · intro y hy s hs x hx
    have hy_r₁ : y ∈ Metric.ball 0 r₁ :=
      Metric.ball_subset_ball (by linarith [min_le_left (r₁ / 2) (ε₁ / 3)]) hy
    have hmemW : ((y, s), (1 : ℝ)) ∈ W := ⟨⟨hy, hs⟩, ⟨by linarith, by linarith⟩⟩
    have hsrc : ((y, s), (1 : ℝ)) ∈ e.source := hW_sub hmemW
    have hΦ' : Φ ((y, s), 1) = (x.val : Eamb) := by rw [hΦ_val, hx]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [← hΦ']; exact e.map_source hsrc
    · rw [← hΦ']; change e.symm (e ((y, s), 1)) ∈ W; rw [e.left_inv hsrc]; exact hmemW
    · have hs₀ : s ∈ Ioo (-δ₀) δ₀ :=
        Ioo_subset_Ioo (by linarith [min_le_left (δ₀ / 2) (min (Real.pi / 4) (ε₁ / 3))])
          (by linarith [min_le_left (δ₀ / 2) (min (Real.pi / 4) (ε₁ / 3))]) hs
      exact hmem (M y) (hM_maps hy_r₁) s hs₀ x hx

/-- Constructs an orthonormal-at-0 `IsSphereBoundaryChart K p φ ν` from a smooth immersion
`ψ : B_{r₀}(0) → ℝ^{n+2}` and outward unit normal field `N : B_{r₀}(0) → ℝ^{n+2}` satisfying the
local signed tubular-neighborhood condition. -/
theorem isSphereBoundaryChart_of_immersion {n : ℕ} {K : Set (SphereAmbient n)}
    {p : SphereAmbient n} {r₀ δ₀ : ℝ} (hr₀ : 0 < r₀) (hδ₀ : 0 < δ₀)
    {ψ N : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 2))}
    (hψ0 : ψ 0 = (p.val : EuclideanSpace ℝ (Fin (n + 2))))
    (hψd : ContDiffOn ℝ ⊤ ψ (Metric.ball 0 r₀))
    (hNd : ContDiffOn ℝ ⊤ N (Metric.ball 0 r₀))
    (hunit : ∀ y ∈ Metric.ball 0 r₀, ‖ψ y‖ = 1 ∧ ‖N y‖ = 1 ∧ ⟪ψ y, N y⟫ = 0 ∧
      ∀ v, ⟪fderiv ℝ ψ y v, N y⟫ = 0)
    (hinj : Injective (fderiv ℝ ψ 0))
    (hmem : ∀ y ∈ Metric.ball 0 r₀, ∀ s ∈ Ioo (-δ₀) δ₀, ∀ x : SphereAmbient n,
      (x.val : EuclideanSpace ℝ (Fin (n + 2))) = Real.cos s • ψ y + Real.sin s • N y →
        (x ∈ K ↔ s ≤ 0)) :
    ∃ φ ν, IsSphereBoundaryChart K p φ ν := by
  obtain ⟨M, _, hch⟩ := isSphereBoundaryChart_of_immersion_exists_linearEquiv
    hr₀ hδ₀ hψ0 hψd hNd hunit hinj hmem
  exact ⟨ψ ∘ M, N ∘ M, hch⟩

/-! ### 3. Hyperbolic Immersion to `IsHypBoundaryChart` -/

/-- Constructs an orthonormal-at-0 `IsHypBoundaryChart K p φ ν` from a smooth hyperbolic
hypersurface immersion `ψ : B_{r₀}(0) → ℝ^{n+1, 1}` and outward spacelike unit normal field
`N : B_{r₀}(0) → ℝ^{n+1, 1}` satisfying the local signed tubular-neighborhood condition. -/
theorem isHypBoundaryChart_of_immersion {n : ℕ} {K : Set (HypAmbient n)}
    {p : HypAmbient n} {r₀ δ₀ : ℝ} (hr₀ : 0 < r₀) (hδ₀ : 0 < δ₀)
    {ψ N : EuclideanSpace ℝ (Fin n) → DeSitterAmbient n}
    (hψ0 : ψ 0 = (p.toHyperboloid : DeSitterAmbient n))
    (hψd : ContDiffOn ℝ ⊤ ψ (Metric.ball 0 r₀))
    (hNd : ContDiffOn ℝ ⊤ N (Metric.ball 0 r₀))
    (hunit : ∀ y ∈ Metric.ball 0 r₀, ψ y ∈ TauCeti.hyperboloid (EuclideanAmbient n) ∧
      TauCeti.lorentzForm (N y) (N y) = 1 ∧ TauCeti.lorentzForm (ψ y) (N y) = 0 ∧
      ∀ v, TauCeti.lorentzForm (fderiv ℝ ψ y v) (N y) = 0)
    (hinj : Injective (fderiv ℝ ψ 0))
    (hmem : ∀ y ∈ Metric.ball 0 r₀, ∀ s ∈ Ioo (-δ₀) δ₀, ∀ x : HypAmbient n,
      (x.toHyperboloid : DeSitterAmbient n) = Real.cosh s • ψ y + Real.sinh s • N y →
        (x ∈ K ↔ s ≤ 0)) :
    ∃ φ ν, IsHypBoundaryChart K p φ ν := by
  have hψ0_lor : TauCeti.lorentzForm (ψ 0) (ψ 0) = -1 := by
    have hm := (TauCeti.mem_hyperboloid.mp (hunit 0 (Metric.mem_ball_self hr₀)).1).2
    rw [TauCeti.minkowskiNormSq_def] at hm
    rw [TauCeti.lorentzForm_apply, real_inner_self_eq_norm_sq]; linarith
  have hψ0_orth : ∀ v, TauCeti.lorentzForm (ψ 0) (fderiv ℝ ψ 0 v) = 0 := fun v ↦ by
    rw [TauCeti.lorentzForm_comm]
    exact inner_self_fderiv_zero_of_lorentz_neg_one hr₀ hψd (fun y hy ↦ (hunit y hy).1) v
  let e_embed : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] DeSitterAmbient n := (fderiv ℝ ψ 0).toLinearMap
  have he_pos : ∀ v ≠ 0, 0 < TauCeti.lorentzForm (e_embed v) (e_embed v) := by
    intro v hv
    have hw : e_embed v ≠ 0 := fun h0 ↦ hv (hinj (h0.trans (map_zero _).symm))
    have horth : (ψ 0).1 * (e_embed v).1 = ⟪(ψ 0).2, (e_embed v).2⟫ := by
      have h := hψ0_orth v
      dsimp only [e_embed, ContinuousLinearMap.coe_coe]
      rw [TauCeti.lorentzForm_apply] at h; linarith
    have hx1 : 0 < (ψ 0).1 := (TauCeti.mem_hyperboloid.mp (hunit 0 (Metric.mem_ball_self hr₀)).1).1
    have hx_sq : (ψ 0).1 ^ 2 - 1 = ‖(ψ 0).2‖ ^ 2 := by
      rw [TauCeti.lorentzForm_apply, real_inner_self_eq_norm_sq] at hψ0_lor; linarith
    rw [TauCeti.lorentzForm_apply, real_inner_self_eq_norm_sq]
    by_cases hw1 : (e_embed v).1 = 0
    · have hw2 : (e_embed v).2 ≠ 0 := fun h0 ↦ hw (Prod.ext hw1 h0)
      rw [hw1]; nlinarith [norm_pos_iff.mpr hw2]
    · have hcs := abs_real_inner_le_norm (ψ 0).2 (e_embed v).2
      rw [← horth] at hcs
      have hsq : (ψ 0).1 ^ 2 * (e_embed v).1 ^ 2 ≤ ‖(ψ 0).2‖ ^ 2 * ‖(e_embed v).2‖ ^ 2 := by
        have := pow_le_pow_left₀ (abs_nonneg _) hcs 2
        rwa [sq_abs, mul_pow, mul_pow] at this
      rw [← hx_sq] at hsq
      nlinarith [sq_pos_of_ne_zero hw1, sq_nonneg ‖(e_embed v).2‖]
  let obStd := EuclideanSpace.basisFun (Fin n) ℝ
  let stdB := obStd.toBasis
  let G_lin : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    stdB.constr ℝ fun i ↦
      ∑ j : Fin n, TauCeti.lorentzForm (e_embed (stdB i)) (e_embed (stdB j)) • stdB j
  have hG_basis : ∀ i j : Fin n,
      ⟪G_lin (stdB i), stdB j⟫ = TauCeti.lorentzForm (e_embed (stdB i)) (e_embed (stdB j)) := by
    intro i j
    simp only [G_lin, Basis.constr_basis, sum_inner, inner_smul_left, starRingEnd_apply,
      star_trivial]
    rw [Finset.sum_eq_single j]
    · change TauCeti.lorentzForm (e_embed (stdB i)) (e_embed (stdB j)) * ⟪obStd j, obStd j⟫ = _
      rw [real_inner_self_eq_norm_sq, obStd.orthonormal.1 j, one_pow, mul_one]
    · intro k _ hkj
      change TauCeti.lorentzForm (e_embed (stdB i)) (e_embed (stdB k)) * ⟪obStd k, obStd j⟫ = 0
      rw [obStd.orthonormal.2 hkj, mul_zero]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have hG_apply : ∀ v w, ⟪G_lin v, w⟫ = TauCeti.lorentzForm (e_embed v) (e_embed w) := by
    intro v w
    rw [← stdB.sum_repr v, ← stdB.sum_repr w]
    simp only [map_sum, map_smul, sum_apply, smul_apply,
      sum_inner, inner_sum, inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial,
      smul_eq_mul]
    simp_rw [hG_basis]
  have hG_symm : G_lin.IsSymmetric := fun v w ↦ by
    rw [hG_apply, real_inner_comm, hG_apply, TauCeti.lorentzForm_comm]
  let hn_dim : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  let bG := hG_symm.eigenvectorBasis hn_dim
  let μG := hG_symm.eigenvalues hn_dim
  have hμG_pos : ∀ i : Fin n, 0 < μG i := by
    intro i
    have h1 : μG i = ⟪G_lin (bG i), bG i⟫ := by
      change hG_symm.eigenvalues hn_dim i = ⟪G_lin (bG i), bG i⟫
      rw [hG_symm.apply_eigenvectorBasis hn_dim i, RCLike.ofReal_real_eq_id, id_eq,
        inner_smul_left, real_inner_self_eq_norm_sq, bG.orthonormal.1 i, one_pow, mul_one,
        starRingEnd_apply, star_trivial]
    rw [h1, hG_apply]
    refine he_pos (bG i) fun h0 ↦ ?_
    have hn1 := bG.orthonormal.1 i
    rw [h0, norm_zero] at hn1; exact zero_ne_one hn1
  let M_lin : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    stdB.constr ℝ fun i ↦ (Real.sqrt (μG i))⁻¹ • bG i
  have hM_inner : ∀ v w, ⟪G_lin (M_lin v), M_lin w⟫ = ⟪v, w⟫ := by
    have hbasis : ∀ i j : Fin n, ⟪G_lin (M_lin (stdB i)), M_lin (stdB j)⟫ = ⟪stdB i, stdB j⟫ := by
      intro i j
      simp only [M_lin, Basis.constr_basis]
      have hGi : G_lin (bG i) = μG i • bG i := by
        rw [hG_symm.apply_eigenvectorBasis hn_dim i, RCLike.ofReal_real_eq_id, id_eq]
      rw [map_smul, hGi, smul_smul, inner_smul_left, inner_smul_right,
        starRingEnd_apply, star_trivial]
      by_cases hij : i = j
      · subst hij
        rw [real_inner_self_eq_norm_sq, bG.orthonormal.1 i, one_pow, mul_one]
        change (Real.sqrt (μG i))⁻¹ * μG i * (Real.sqrt (μG i))⁻¹ = ⟪obStd i, obStd i⟫
        rw [real_inner_self_eq_norm_sq, obStd.orthonormal.1 i, one_pow]
        have hs : 0 < Real.sqrt (μG i) := Real.sqrt_pos.mpr (hμG_pos i)
        calc (Real.sqrt (μG i))⁻¹ * μG i * (Real.sqrt (μG i))⁻¹
            = μG i / (Real.sqrt (μG i)) ^ 2 := by field_simp [hs.ne']
          _ = 1 := by rw [Real.sq_sqrt (hμG_pos i).le, div_self (hμG_pos i).ne']
      · rw [bG.orthonormal.2 hij, mul_zero, mul_zero]
        change (0 : ℝ) = ⟪obStd i, obStd j⟫
        rw [obStd.orthonormal.2 hij]
    intro v w
    rw [← stdB.sum_repr v, ← stdB.sum_repr w]
    simp only [map_sum, map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right, hbasis]
  have hM_inj : Injective M_lin := by
    intro u v huv
    have h0 : ⟪G_lin (M_lin (u - v)), M_lin (u - v)⟫ = 0 := by
      rw [map_sub, huv, sub_self, map_zero, inner_zero_left]
    rw [hM_inner, real_inner_self_eq_norm_sq] at h0
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))
  let M : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (LinearEquiv.ofInjectiveEndo M_lin hM_inj).toContinuousLinearEquiv
  let φ : EuclideanSpace ℝ (Fin n) → DeSitterAmbient n := ψ ∘ M
  let ν : EuclideanSpace ℝ (Fin n) → DeSitterAmbient n := N ∘ M
  let cM : ℝ := ‖(M : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))‖ + 1
  have hcM : 0 < cM := by positivity
  let r₁ : ℝ := r₀ / cM
  have hr₁ : 0 < r₁ := div_pos hr₀ hcM
  have hM_maps : MapsTo M (Metric.ball 0 r₁) (Metric.ball 0 r₀) := by
    intro y hy
    rw [mem_ball_zero_iff] at hy ⊢
    calc ‖M y‖ ≤ ‖(M : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))‖ * ‖y‖ :=
          M.toContinuousLinearMap.le_opNorm y
      _ ≤ cM * ‖y‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg y)
      _ < cM * r₁ := mul_lt_mul_of_pos_left hy hcM
      _ = r₀ := mul_div_cancel₀ r₀ hcM.ne'
  have hφ0 : φ 0 = (p.toHyperboloid : DeSitterAmbient n) := by simp [φ, hψ0]
  have hφd : ContDiffOn ℝ ⊤ φ (Metric.ball 0 r₁) :=
    hψd.comp M.toContinuousLinearMap.contDiff.contDiffOn hM_maps
  have hνd : ContDiffOn ℝ ⊤ ν (Metric.ball 0 r₁) :=
    hNd.comp M.toContinuousLinearMap.contDiff.contDiffOn hM_maps
  have hunit' : ∀ y ∈ Metric.ball 0 r₁, φ y ∈ TauCeti.hyperboloid (EuclideanAmbient n) ∧
      TauCeti.lorentzForm (ν y) (ν y) = 1 ∧ TauCeti.lorentzForm (φ y) (ν y) = 0 ∧
      ∀ v, TauCeti.lorentzForm (fderiv ℝ φ y v) (ν y) = 0 := by
    intro y hy
    have hMy := hM_maps hy
    obtain ⟨h1, h2, h3, h4⟩ := hunit (M y) hMy
    refine ⟨h1, h2, h3, fun v ↦ ?_⟩
    have hd : DifferentiableAt ℝ ψ (M y) :=
      (hψd.contDiffAt (isOpen_ball.mem_nhds hMy)).differentiableAt (by simp)
    have hcomp : fderiv ℝ φ y = (fderiv ℝ ψ (M y)).comp M.toContinuousLinearMap :=
      (hd.hasFDerivAt.comp y M.hasFDerivAt).fderiv
    rw [hcomp, ContinuousLinearMap.comp_apply]
    exact h4 (M v)
  have hIso : ∀ v w, TauCeti.lorentzForm (fderiv ℝ φ 0 v) (fderiv ℝ φ 0 w) = ⟪v, w⟫ := by
    intro v w
    have hd : DifferentiableAt ℝ ψ (M 0) := by
      rw [map_zero]; exact (hψd.contDiffAt (Metric.ball_mem_nhds 0 hr₀)).differentiableAt (by simp)
    have hcomp : fderiv ℝ φ 0 = (fderiv ℝ ψ (M 0)).comp M.toContinuousLinearMap :=
      (hd.hasFDerivAt.comp 0 M.hasFDerivAt).fderiv
    rw [hcomp, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, map_zero]
    change TauCeti.lorentzForm (e_embed (M_lin v)) (e_embed (M_lin w)) = ⟪v, w⟫
    rw [← hG_apply, hM_inner]
  let Dom := (EuclideanSpace ℝ (Fin n) × ℝ) × ℝ
  let Φ : Dom → DeSitterAmbient n :=
    fun q ↦ q.2 • (Real.cosh q.1.2 • φ q.1.1 + Real.sinh q.1.2 • ν q.1.1)
  let a₀ : Dom := ((0, 0), 1)
  have hφ_cd : ContDiffAt ℝ ⊤ φ 0 := hφd.contDiffAt (Metric.ball_mem_nhds 0 hr₁)
  have hν_cd : ContDiffAt ℝ ⊤ ν 0 := hνd.contDiffAt (Metric.ball_mem_nhds 0 hr₁)
  have hq11_cd : ContDiffAt ℝ ⊤ (fun q : Dom ↦ q.1.1) a₀ :=
    contDiffAt_fst.comp a₀ contDiffAt_fst
  have hq12_cd : ContDiffAt ℝ ⊤ (fun q : Dom ↦ q.1.2) a₀ :=
    contDiffAt_snd.comp a₀ contDiffAt_fst
  have hΦ_cd : ContDiffAt ℝ ⊤ Φ a₀ := by
    have hc1 : ContDiffAt ℝ ⊤ (fun q : Dom ↦ q.2) a₀ := contDiffAt_snd
    have hc2 : ContDiffAt ℝ ⊤ (fun q : Dom ↦ Real.cosh q.1.2) a₀ :=
      Real.contDiff_cosh.contDiffAt.comp a₀ hq12_cd
    have hc3 : ContDiffAt ℝ ⊤ (fun q : Dom ↦ φ q.1.1) a₀ :=
      ContDiffAt.comp (g := φ) (f := fun q : Dom ↦ q.1.1) a₀ hφ_cd hq11_cd
    have hc4 : ContDiffAt ℝ ⊤ (fun q : Dom ↦ Real.sinh q.1.2) a₀ :=
      Real.contDiff_sinh.contDiffAt.comp a₀ hq12_cd
    have hc5 : ContDiffAt ℝ ⊤ (fun q : Dom ↦ ν q.1.1) a₀ :=
      ContDiffAt.comp (g := ν) (f := fun q : Dom ↦ q.1.1) a₀ hν_cd hq11_cd
    exact hc1.smul ((hc2.smul hc3).add (hc4.smul hc5))
  let π11 : Dom →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) ℝ).comp
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n) × ℝ) ℝ)
  let π12 : Dom →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) ℝ).comp
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n) × ℝ) ℝ)
  let π2 : Dom →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n) × ℝ) ℝ
  let DΦ_lin : Dom →L[ℝ] DeSitterAmbient n :=
    (fderiv ℝ φ 0).comp π11 + π12.smulRight (ν 0) + π2.smulRight (φ 0)
  have hΦ_deriv : HasFDerivAt Φ DΦ_lin a₀ := by
    have hq2 : HasFDerivAt (fun q : Dom ↦ q.2) π2 a₀ := π2.hasFDerivAt
    have hq11 : HasFDerivAt (fun q : Dom ↦ q.1.1) π11 a₀ := π11.hasFDerivAt
    have hq12 : HasFDerivAt (fun q : Dom ↦ q.1.2) π12 a₀ := π12.hasFDerivAt
    have hcosh' : HasFDerivAt (fun q : Dom ↦ Real.cosh q.1.2) (0 : Dom →L[ℝ] ℝ) a₀ := by
      have h := (Real.hasDerivAt_cosh (0 : ℝ)).comp_hasFDerivAt a₀ hq12
      rw [Real.sinh_zero, zero_smul] at h; exact h
    have hsinh : HasFDerivAt (fun q : Dom ↦ Real.sinh q.1.2) π12 a₀ := by
      have h := (Real.hasDerivAt_sinh (0 : ℝ)).comp_hasFDerivAt a₀ hq12
      rw [Real.cosh_zero, one_smul] at h; exact h
    have hφ_d : HasFDerivAt (fun q : Dom ↦ φ q.1.1) ((fderiv ℝ φ 0).comp π11) a₀ :=
      HasFDerivAt.comp (g := φ) (f := fun q : Dom ↦ q.1.1) a₀
        ((hφ_cd.differentiableAt (by simp)).hasFDerivAt) hq11
    have hν_d : HasFDerivAt (fun q : Dom ↦ ν q.1.1) ((fderiv ℝ ν 0).comp π11) a₀ :=
      HasFDerivAt.comp (g := ν) (f := fun q : Dom ↦ q.1.1) a₀
        ((hν_cd.differentiableAt (by simp)).hasFDerivAt) hq11
    have htot := hq2.smul ((hcosh'.smul hφ_d).add (hsinh.smul hν_d))
    refine htot.congr_fderiv (ContinuousLinearMap.ext fun dq ↦ ?_)
    simp [DΦ_lin, π11, π12, π2, a₀, Real.cosh_zero, Real.sinh_zero]
  have hu0 := hunit' 0 (Metric.mem_ball_self hr₁)
  have hφ0_lor : TauCeti.lorentzForm (φ 0) (φ 0) = -1 := by
    have hm := (TauCeti.mem_hyperboloid.mp hu0.1).2
    rw [TauCeti.minkowskiNormSq_def] at hm
    change (φ 0).1 ^ 2 - ‖(φ 0).2‖ ^ 2 = 1 at hm
    rw [TauCeti.lorentzForm_apply, real_inner_self_eq_norm_sq]; linarith
  have hφ0_orth : ∀ v, TauCeti.lorentzForm (φ 0) (fderiv ℝ φ 0 v) = 0 := fun v ↦ by
    rw [TauCeti.lorentzForm_comm]
    exact inner_self_fderiv_zero_of_lorentz_neg_one hr₁ hφd (fun y hy ↦ (hunit' y hy).1) v
  have hDΦ_inj : Injective DΦ_lin := by
    intro q₁ q₂ hq
    have hsub : DΦ_lin (q₁ - q₂) = 0 := by rw [map_sub, hq, sub_self]
    set dq := q₁ - q₂
    have hdq_eq : fderiv ℝ φ 0 dq.1.1 + dq.1.2 • ν 0 + dq.2 • φ 0 = 0 := hsub
    have h1 : dq.2 = 0 := by
      have h := congrArg (TauCeti.lorentzForm (φ 0)) hdq_eq
      simp only [map_add, map_smul, map_zero, hφ0_orth, hu0.2.2.1, hφ0_lor, smul_eq_mul,
        mul_zero, add_zero, zero_add] at h
      linarith
    have h2 : dq.1.2 = 0 := by
      have h := congrArg (TauCeti.lorentzForm (ν 0)) hdq_eq
      simp only [map_add, map_smul, map_zero, TauCeti.lorentzForm_comm (ν 0) (fderiv ℝ φ 0 _),
        hu0.2.2.2, hu0.2.1, TauCeti.lorentzForm_comm (ν 0) (φ 0), hu0.2.2.1, smul_eq_mul,
        mul_zero, zero_add, add_zero, mul_one] at h
      exact h
    have h3 : dq.1.1 = 0 := by
      rw [h1, h2, zero_smul, zero_smul, add_zero, add_zero] at hdq_eq
      have h0 : ⟪dq.1.1, dq.1.1⟫ = 0 := by
        rw [← hIso, hdq_eq, map_zero]
      rw [real_inner_self_eq_norm_sq] at h0
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
    exact sub_eq_zero.mp (Prod.ext (Prod.ext h3 h2) h1)
  have hdim_eq : Module.finrank ℝ Dom = Module.finrank ℝ (DeSitterAmbient n) := by
    change Module.finrank ℝ ((EuclideanSpace ℝ (Fin n) × ℝ) × ℝ) =
      Module.finrank ℝ (ℝ × EuclideanSpace ℝ (Fin (n + 1)))
    simp only [Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin]
    omega
  let DΦ_equiv : Dom ≃L[ℝ] DeSitterAmbient n :=
    (LinearEquiv.ofInjectiveOfFinrankEq DΦ_lin.toLinearMap hDΦ_inj hdim_eq).toContinuousLinearEquiv
  have hΦ_hasDeriv : HasFDerivAt Φ (DΦ_equiv : Dom →L[ℝ] DeSitterAmbient n) a₀ := hΦ_deriv
  let e := hΦ_cd.toOpenPartialHomeomorph Φ hΦ_hasDeriv (by simp)
  have ha₀_src : a₀ ∈ e.source :=
    hΦ_cd.mem_toOpenPartialHomeomorph_source hΦ_hasDeriv (by simp)
  obtain ⟨ε₁, hε₁, hball_src⟩ := Metric.isOpen_iff.mp e.open_source a₀ ha₀_src
  let r : ℝ := min (r₁ / 2) (ε₁ / 3)
  let δ : ℝ := min (δ₀ / 2) (ε₁ / 3)
  have hr : 0 < r := lt_min (half_pos hr₁) (by positivity)
  have hδ : 0 < δ := lt_min (half_pos hδ₀) (by positivity)
  let τ : ℝ := min (1 / 2) (ε₁ / 3)
  have hτ : 0 < τ := lt_min (by norm_num) (by positivity)
  let W : Set Dom := (Metric.ball 0 r ×ˢ Ioo (-δ) δ) ×ˢ Ioo (1 - τ) (1 + τ)
  have hW_open : IsOpen W := (Metric.isOpen_ball.prod isOpen_Ioo).prod isOpen_Ioo
  have hW_sub : W ⊆ e.source := by
    rintro ⟨⟨y, s⟩, t⟩ ⟨⟨hy, hs⟩, ht⟩
    refine hball_src ?_
    rw [Metric.mem_ball, Prod.dist_eq, Prod.dist_eq]
    have hy' : dist y 0 < ε₁ / 3 := (mem_ball.mp hy).trans_le (min_le_right _ _)
    have hs' : dist s 0 < ε₁ / 3 := by
      rw [Real.dist_eq, sub_zero]
      exact (abs_lt.mpr hs).trans_le (min_le_right _ _)
    have ht' : dist t 1 < ε₁ / 3 := by
      rw [Real.dist_eq, abs_lt]
      dsimp only [τ] at ht
      have hm : min (1 / 2 : ℝ) (ε₁ / 3) ≤ ε₁ / 3 := min_le_right _ _
      exact ⟨by linarith [ht.1, hm], by linarith [ht.2, hm]⟩
    exact max_lt (max_lt hy' hs') ht' |> fun h ↦ h.trans (by linarith)
  let U : Set (HypAmbient n) :=
    {x | (x.toHyperboloid : DeSitterAmbient n) ∈ e.target ∧
      e.symm (x.toHyperboloid : DeSitterAmbient n) ∈ W}
  have hcont_H : Continuous (fun x : HypAmbient n ↦ (x.toHyperboloid : DeSitterAmbient n)) :=
    HyperbolicSpace.continuous_coe_toHyperboloid (n + 1) (-1)
  have hU_open : IsOpen U := by
    refine isOpen_iff_mem_nhds.mpr fun x hx ↦ ?_
    have h1 : ∀ᶠ z in 𝓝 x, (z.toHyperboloid : DeSitterAmbient n) ∈ e.target :=
      hcont_H.continuousAt.preimage_mem_nhds (e.open_target.mem_nhds hx.1)
    have h2 : ∀ᶠ z in 𝓝 x, e.symm (z.toHyperboloid : DeSitterAmbient n) ∈ W := by
      have hs_cont : ContinuousAt e.symm (x.toHyperboloid : DeSitterAmbient n) :=
        e.continuousOn_symm.continuousAt (e.open_target.mem_nhds hx.1)
      have hc2 :
          ContinuousAt (fun z : HypAmbient n ↦ e.symm (z.toHyperboloid : DeSitterAmbient n)) x :=
        ContinuousAt.comp (g := e.symm)
          (f := fun z : HypAmbient n ↦ (z.toHyperboloid : DeSitterAmbient n))
          hs_cont hcont_H.continuousAt
      exact hc2.preimage_mem_nhds (hW_open.mem_nhds hx.2)
    filter_upwards [h1, h2] with z hz1 hz2
    exact ⟨hz1, hz2⟩
  have hΦ_val : ∀ y s, Φ ((y, s), 1) = Real.cosh s • φ y + Real.sinh s • ν y := fun y s ↦ by
    simp [Φ]
  have hΦ_lor : ∀ y ∈ Metric.ball 0 r₁, ∀ s : ℝ,
      TauCeti.lorentzForm (Real.cosh s • φ y + Real.sinh s • ν y)
        (Real.cosh s • φ y + Real.sinh s • ν y) = -1 := by
    intro y hy s
    obtain ⟨h1, h2, h3, _⟩ := hunit' y hy
    have hφ_lor : TauCeti.lorentzForm (φ y) (φ y) = -1 := by
      have hm := (TauCeti.mem_hyperboloid.mp h1).2
      rw [TauCeti.minkowskiNormSq_def] at hm
      change (φ y).1 ^ 2 - ‖(φ y).2‖ ^ 2 = 1 at hm
      rw [TauCeti.lorentzForm_apply, real_inner_self_eq_norm_sq]; linarith
    have h1' : TauCeti.lorentzForm (Real.cosh s • φ y + Real.sinh s • ν y) (φ y) =
        -Real.cosh s := by
      rw [TauCeti.lorentzForm_comm, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
        hφ_lor, h3]; ring
    have h2' : TauCeti.lorentzForm (Real.cosh s • φ y + Real.sinh s • ν y) (ν y) =
        Real.sinh s := by
      rw [TauCeti.lorentzForm_comm, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
        TauCeti.lorentzForm_comm (ν y) (φ y), h3, h2]; ring
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, h1', h2']
    linarith [Real.cosh_sq_sub_sinh_sq s]
  refine ⟨φ, ν, r, hr, δ, hδ, U, hU_open, ?_, hφ0,
    hφd.mono (Metric.ball_subset_ball (by linarith [min_le_left (r₁ / 2) (ε₁ / 3)])),
    hνd.mono (Metric.ball_subset_ball (by linarith [min_le_left (r₁ / 2) (ε₁ / 3)])),
    fun y hy ↦ hunit' y (Metric.ball_subset_ball (by linarith [min_le_left (r₁ / 2) (ε₁ / 3)]) hy),
    hIso, ?_, ?_⟩
  · have ha₀_W : a₀ ∈ W :=
      ⟨⟨Metric.mem_ball_self hr, ⟨by linarith, hδ⟩⟩, ⟨by linarith, by linarith⟩⟩
    have hp_eq : Φ a₀ = (p.toHyperboloid : DeSitterAmbient n) := by
      dsimp only [Φ, a₀]; rw [Real.cosh_zero, Real.sinh_zero, hφ0]; simp
    refine ⟨?_, ?_⟩
    · rw [← hp_eq]; exact e.map_source ha₀_src
    · rw [← hp_eq]; change e.symm (e a₀) ∈ W; rw [e.left_inv ha₀_src]; exact ha₀_W
  · intro x hx
    set q := e.symm (x.toHyperboloid : DeSitterAmbient n)
    have hq_W : q ∈ W := hx.2
    have hq_src : q ∈ e.source := hW_sub hq_W
    have hΦq : Φ q = (x.toHyperboloid : DeSitterAmbient n) := e.right_inv hx.1
    have hq_r₁ : q.1.1 ∈ Metric.ball 0 r₁ :=
      Metric.ball_subset_ball (by linarith [min_le_left (r₁ / 2) (ε₁ / 3)]) hq_W.1.1
    have hx_lor : TauCeti.lorentzForm (x.toHyperboloid : DeSitterAmbient n)
        (x.toHyperboloid : DeSitterAmbient n) = -1 := by
      have hm := x.val.time_sq
      rw [← HyperbolicSpace.toHyperboloid_def] at hm
      rw [TauCeti.lorentzForm_apply, real_inner_self_eq_norm_sq]; linarith
    have hq_lor : TauCeti.lorentzForm (Φ q) (Φ q) = -(q.2 ^ 2) := by
      let u := Real.cosh q.1.2 • φ q.1.1 + Real.sinh q.1.2 • ν q.1.1
      change TauCeti.lorentzForm (q.2 • u) (q.2 • u) = -(q.2 ^ 2)
      rw [map_smul, TauCeti.lorentzForm_comm, map_smul, smul_eq_mul, smul_eq_mul,
        hΦ_lor _ hq_r₁]; ring
    rw [hΦq, hx_lor] at hq_lor
    have hq2_sq : q.2 ^ 2 = 1 := by linarith
    have hq2 : q.2 = 1 :=
      (sq_eq_one_iff.mp hq2_sq).resolve_right
        (by linarith [hq_W.2.1, min_le_left (1 / 2 : ℝ) (ε₁ / 3)])
    refine ⟨q.1, ⟨hq_W.1, ?_⟩, ?_⟩
    · have h1 := hΦq.symm; dsimp only [Φ] at h1; rw [hq2, one_smul] at h1; exact h1
    · rintro ⟨y', s'⟩ ⟨hy', hxs'⟩
      have hmemW : ((y', s'), (1 : ℝ)) ∈ W := ⟨hy', ⟨by linarith, by linarith⟩⟩
      have hsrc' : ((y', s'), (1 : ℝ)) ∈ e.source := hW_sub hmemW
      have hΦ' : Φ ((y', s'), 1) = (x.toHyperboloid : DeSitterAmbient n) := by rw [hΦ_val, hxs']
      have h_inj := e.injOn hsrc' hq_src (hΦ'.trans hΦq.symm)
      exact congrArg Prod.fst h_inj
  · intro y hy s hs x hx
    have hy_r₁ : y ∈ Metric.ball 0 r₁ :=
      Metric.ball_subset_ball (by linarith [min_le_left (r₁ / 2) (ε₁ / 3)]) hy
    have hmemW : ((y, s), (1 : ℝ)) ∈ W := ⟨⟨hy, hs⟩, ⟨by linarith, by linarith⟩⟩
    have hsrc : ((y, s), (1 : ℝ)) ∈ e.source := hW_sub hmemW
    have hΦ' : Φ ((y, s), 1) = (x.toHyperboloid : DeSitterAmbient n) := by rw [hΦ_val, hx]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [← hΦ']; exact e.map_source hsrc
    · rw [← hΦ']; change e.symm (e ((y, s), 1)) ∈ W; rw [e.left_inv hsrc]; exact hmemW
    · have hs₀ : s ∈ Ioo (-δ₀) δ₀ :=
        Ioo_subset_Ioo (by linarith [min_le_left (δ₀ / 2) (ε₁ / 3)])
          (by linarith [min_le_left (δ₀ / 2) (ε₁ / 3)]) hs
      exact hmem (M y) (hM_maps hy_r₁) s hs₀ x hx

end SpaceForm
