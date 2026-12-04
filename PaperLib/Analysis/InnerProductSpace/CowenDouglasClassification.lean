module

public import PaperLib.Analysis.InnerProductSpace.BlockOperator
public import PaperLib.Analysis.InnerProductSpace.CowenDouglasCurvature

import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.InnerProductSpace.Projection.Completeness

/-!
# Cowen–Douglas Unitary Classification, Block Intertwiners, and Normalized Coupling

Rank-one unitary classification of Cowen–Douglas operators via scalar Chern curvature, projective
unitary commutant rigidity, automatic upper-triangularity and unitary block-diagonalization of
intertwiners for upper-triangular `2 × 2` block operators, unitary classification via the intrinsic
normalized coupling invariant, and the curvature of the unilateral backward shift under standard
Lean axioms.

## Main declarations

* Rank-one unitary classification and unitary commutant rigidity:
  `ContinuousLinearMap.IsCowenDouglas.ker_adjoint_sub_smul_eq_bot`,
  `ContinuousLinearMap.IsCowenDouglas.ker_sub_smul_eq_bot_of_adjoint`,
  `ContinuousLinearMap.isCowenDouglas_unitary_equiv_iff_curvature_eq_of_isPreconnected`,
  `ContinuousLinearMap.isCowenDouglas_unitary_equiv_iff_curvature_eq`,
  `ContinuousLinearMap.IsCowenDouglas.exists_norm_eq_one_smul_of_unitary_intertwine`.
* Direct-sum linear isometric congruence, block intertwiner triangularity, and normalized coupling:
  `WithLp.prodCongrLi`,
  `ContinuousLinearMap.blockEntry21_eq_zero_of_intertwine_isCowenDouglas`,
  `ContinuousLinearMap.blockIntertwine_cle_structure`,
  `ContinuousLinearMap.exists_prodCongrLi_of_unitary_intertwine_isCowenDouglas`,
  `ContinuousLinearMap.cowenDouglasCoupling`,
  `ContinuousLinearMap.ker_blockOp_sub_smul_of_adjoint_isCowenDouglas`,
  `ContinuousLinearMap.ker_adjoint_blockOp_sub_smul_of_isCowenDouglas`,
  `ContinuousLinearMap.cowenDouglasCoupling_eq_norm_inner_div`,
  `ContinuousLinearMap.blockOp_conjugate_diagonal_unitary_equiv_iff`,
  `ContinuousLinearMap.blockOp_conjugate_diagonal_unitary_equiv_ball_iff`.
* Concrete witnesses on `ℓ²(ℕ, ℂ)`:
  `ContinuousLinearMap.cowenDouglasScalarCurvature_backwardShift`,
  `ContinuousLinearMap.isCowenDouglas_double_backwardShift`,
  `ContinuousLinearMap.not_unitary_equiv_backwardShift_two_smul`.
-/

public section
noncomputable section

open scoped ENNReal InnerProduct InnerProductSpace Topology

/-! ### Section 1: Direct-Sum Linear Isometric Equivalence `WithLp.prodCongrLi` -/

namespace WithLp

section ProdCongrLi

variable {𝕜 E₁ E₂ F₁ F₂ : Type*} [Semiring 𝕜]
  [SeminormedAddCommGroup E₁] [SeminormedAddCommGroup E₂]
  [SeminormedAddCommGroup F₁] [SeminormedAddCommGroup F₂]
  [Module 𝕜 E₁] [Module 𝕜 E₂] [Module 𝕜 F₁] [Module 𝕜 F₂]

/-- Componentwise linear isometric equivalence between `L²` product spaces `WithLp 2 (E₁ × E₂)` and
`WithLp 2 (F₁ × F₂)` induced by `U₁ : E₁ ≃ₗᵢ[𝕜] F₁` and `U₂ : E₂ ≃ₗᵢ[𝕜] F₂`. -/
def prodCongrLi (U₁ : E₁ ≃ₗᵢ[𝕜] F₁) (U₂ : E₂ ≃ₗᵢ[𝕜] F₂) :
    WithLp 2 (E₁ × E₂) ≃ₗᵢ[𝕜] WithLp 2 (F₁ × F₂) where
  toFun x := toLp 2 (U₁ x.fst, U₂ x.snd)
  invFun y := toLp 2 (U₁.symm y.fst, U₂.symm y.snd)
  map_add' x y := ofLp_injective 2 <| Prod.ext (map_add U₁ _ _) (map_add U₂ _ _)
  map_smul' c x := ofLp_injective 2 <| Prod.ext (map_smul U₁ _ _) (map_smul U₂ _ _)
  left_inv x := ofLp_injective 2 <| Prod.ext (U₁.symm_apply_apply _) (U₂.symm_apply_apply _)
  right_inv y := ofLp_injective 2 <| Prod.ext (U₁.apply_symm_apply _) (U₂.apply_symm_apply _)
  norm_map' x := by
    change ‖toLp 2 (U₁ x.fst, U₂ x.snd)‖ = ‖x‖
    rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg x),
      prod_norm_sq_eq_of_L2, prod_norm_sq_eq_of_L2]
    change Real.sqrt (‖U₁ x.fst‖ ^ 2 + ‖U₂ x.snd‖ ^ 2) = Real.sqrt (‖x.fst‖ ^ 2 + ‖x.snd‖ ^ 2)
    rw [U₁.norm_map, U₂.norm_map]

@[simp, grind =]
theorem prodCongrLi_apply (U₁ : E₁ ≃ₗᵢ[𝕜] F₁) (U₂ : E₂ ≃ₗᵢ[𝕜] F₂) (x : WithLp 2 (E₁ × E₂)) :
    prodCongrLi U₁ U₂ x = toLp 2 (U₁ x.fst, U₂ x.snd) := by rfl

@[simp, grind =]
theorem prodCongrLi_symm (U₁ : E₁ ≃ₗᵢ[𝕜] F₁) (U₂ : E₂ ≃ₗᵢ[𝕜] F₂) :
    (prodCongrLi U₁ U₂).symm = prodCongrLi U₁.symm U₂.symm := by
  ext y
  exact ofLp_injective 2 <| Prod.ext rfl rfl

/-- The continuous linear map underlying `WithLp.prodCongrLi U₁ U₂` is the block-diagonal operator
`blockOp (U₁ : E₁ →L[𝕜] F₁) 0 0 (U₂ : E₂ →L[𝕜] F₂)`. -/
theorem toContinuousLinearMap_prodCongrLi (U₁ : E₁ ≃ₗᵢ[𝕜] F₁) (U₂ : E₂ ≃ₗᵢ[𝕜] F₂) :
    (prodCongrLi U₁ U₂ : WithLp 2 (E₁ × E₂) →L[𝕜] WithLp 2 (F₁ × F₂)) =
      ContinuousLinearMap.blockOp (U₁ : E₁ →L[𝕜] F₁) 0 0 (U₂ : E₂ →L[𝕜] F₂) := by
  ext x
  exact ofLp_injective 2 <| Prod.ext (add_zero _).symm (zero_add _).symm

end ProdCongrLi

end WithLp

/-! ### Section 2: Rank-One Unitary Classification and Unitary Commutant Rigidity -/

namespace ContinuousLinearMap

open PaperLib.ContinuousLinearMap

section RankOneClassification

variable {H H₁ H₂ : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]

/-- For any operator `T ∈ B_n(Ω)` on a complete complex Hilbert space, the point spectrum of `T†`
is empty: `ker (T† - μ • 1) = ⊥` for every `μ : ℂ`. -/
theorem IsCowenDouglas.ker_adjoint_sub_smul_eq_bot {n : ℕ} {Ω : Set ℂ} {T : H →L[ℂ] H}
    (hT : IsCowenDouglas n Ω T) (μ : ℂ) :
    LinearMap.ker (((T†) - μ • (1 : H →L[ℂ] H)) : H →ₗ[ℂ] H) = ⊥ := by
  by_cases hμ : star μ ∈ Ω
  · have hsurj : LinearMap.range ((T - (star μ) • (1 : H →L[ℂ] H)) : H →ₗ[ℂ] H) = ⊤ :=
      hT.range_sub_smul_eq_top hμ
    have hadj : ((T†) - μ • (1 : H →L[ℂ] H))† = T - (star μ) • (1 : H →L[ℂ] H) := by
      rw [map_sub, adjoint_adjoint, map_smulₛₗ, starRingEnd_apply, adjoint_one]
    exact ker_eq_bot_of_range_adjoint_eq_top (by rwa [hadj])
  · rw [Submodule.eq_bot_iff]
    intro x hx
    rw [LinearMap.mem_ker] at hx
    have hTx : (T†) x = μ • x := sub_eq_zero.mp (by simpa [sub_apply] using hx)
    have horth : x ∈ (⨆ z ∈ Ω, LinearMap.ker ((T - z • (1 : H →L[ℂ] H)) : H →ₗ[ℂ] H))ᗮ := by
      rw [Submodule.mem_orthogonal]
      intro v hv
      have hvan : ∀ z ∈ Ω, ∀ y ∈ LinearMap.ker ((T - z • (1 : H →L[ℂ] H)) : H →ₗ[ℂ] H),
          ⟪y, x⟫_ℂ = 0 := by
        intro z hz y hy
        rw [LinearMap.mem_ker] at hy
        have hTy : T y = z • y := sub_eq_zero.mp (by simpa [sub_apply] using hy)
        have hrel : (μ - star z) * ⟪y, x⟫_ℂ = 0 := by
          calc (μ - star z) * ⟪y, x⟫_ℂ
              = ⟪y, μ • x⟫_ℂ - ⟪z • y, x⟫_ℂ := by
                  rw [inner_smul_right, inner_smul_left, starRingEnd_apply]; ring
            _ = ⟪y, (T†) x⟫_ℂ - ⟪T y, x⟫_ℂ := by rw [hTx, hTy]
            _ = 0 := by rw [adjoint_inner_right, sub_self]
        have hne : μ - star z ≠ 0 :=
          sub_ne_zero.mpr fun (heq : μ = star z) ↦ hμ (by rw [heq, star_star]; exact hz)
        exact (mul_eq_zero.mp hrel).resolve_left hne
      refine Submodule.iSup_induction (fun z ↦ ⨆ (_ : z ∈ Ω),
          LinearMap.ker ((T - z • (1 : H →L[ℂ] H)) : H →ₗ[ℂ] H))
        (motive := fun y ↦ ⟪y, x⟫_ℂ = 0) hv
        (fun z y hy ↦ ?_) (inner_zero_left x)
        (fun y₁ y₂ hy₁ hy₂ ↦ by rw [inner_add_left, hy₁, hy₂, add_zero])
      by_cases hz : z ∈ Ω
      · rw [iSup_pos hz] at hy
        exact hvan z hz y hy
      · rw [iSup_neg hz, Submodule.mem_bot] at hy
        rw [hy, inner_zero_left]
    have hbot : (⨆ z ∈ Ω, LinearMap.ker ((T - z • (1 : H →L[ℂ] H)) : H →ₗ[ℂ] H))ᗮ = ⊥ :=
      Submodule.topologicalClosure_eq_top_iff.mp hT.topologicalClosure_iSup_ker_eq_top
    rwa [hbot, Submodule.mem_bot] at horth

/-- Dual point-spectrum emptiness: if `A† ∈ B_n(Ω)` on a complete complex Hilbert space, then
`ker (A - μ • 1) = ⊥` for every `μ : ℂ`. -/
theorem IsCowenDouglas.ker_sub_smul_eq_bot_of_adjoint {n : ℕ} {Ω : Set ℂ} {A : H →L[ℂ] H}
    (hA : IsCowenDouglas n Ω (A†)) (μ : ℂ) :
    LinearMap.ker ((A - μ • (1 : H →L[ℂ] H)) : H →ₗ[ℂ] H) = ⊥ := by
  simpa only [adjoint_adjoint] using IsCowenDouglas.ker_adjoint_sub_smul_eq_bot hA μ

/-- **Cowen–Douglas rank-one unitary classification on a preconnected open set.** For `T₁ ∈ B_1(Ω)`
on `H₁` and `T₂ ∈ B_1(Ω)` on `H₂` over a nonempty preconnected open set `Ω ⊆ ℂ`, `T₁` and `T₂` are
unitarily equivalent if and only if `cowenDouglasScalarCurvature T₁ w =`
`cowenDouglasScalarCurvature T₂ w` for every `w ∈ Ω`. -/
theorem isCowenDouglas_unitary_equiv_iff_curvature_eq_of_isPreconnected
    {Ω : Set ℂ} (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty) (hΩ_pre : IsPreconnected Ω)
    {T₁ : H₁ →L[ℂ] H₁} {T₂ : H₂ →L[ℂ] H₂}
    (hT₁ : IsCowenDouglas 1 Ω T₁) (hT₂ : IsCowenDouglas 1 Ω T₂) :
    (∃ U : H₁ ≃ₗᵢ[ℂ] H₂, (U : H₁ →L[ℂ] H₂) ∘L T₁ ∘L (U.symm : H₂ →L[ℂ] H₁) = T₂) ↔
      ∀ w ∈ Ω, T₁.cowenDouglasScalarCurvature w = T₂.cowenDouglasScalarCurvature w := by
  constructor
  · rintro ⟨U, rfl⟩ w _
    exact (cowenDouglasScalarCurvature_unitary_conj U T₁ w).symm
  · intro hcurv
    obtain ⟨w₀, hw₀⟩ := hΩ_ne
    obtain ⟨r₁, hr₁, hr₁_sub, γ₁₀, hγ₁₀⟩ :=
      IsCowenDouglas.exists_isHolomorphicSpanningSection_ball hT₁ hΩ_open hw₀
    obtain ⟨r₂, hr₂, _, γ₂₀, hγ₂₀⟩ :=
      IsCowenDouglas.exists_isHolomorphicSpanningSection_ball hT₂ hΩ_open hw₀
    set r : ℝ := min r₁ r₂
    have hr : 0 < r := lt_min hr₁ hr₂
    set D : Set ℂ := Metric.ball w₀ r
    have hD_sub : D ⊆ Ω := (Metric.ball_subset_ball (min_le_left r₁ r₂)).trans hr₁_sub
    have hγ₁ : T₁.IsHolomorphicSpanningSection D γ₁₀ :=
      hγ₁₀.mono (Metric.ball_subset_ball (min_le_left r₁ r₂))
    have hγ₂ : T₂.IsHolomorphicSpanningSection D γ₂₀ :=
      hγ₂₀.mono (Metric.ball_subset_ball (min_le_right r₁ r₂))
    have hsec_eq : ∀ z ∈ D, sectionCurvature γ₁₀ z = sectionCurvature γ₂₀ z := fun z hz ↦ by
      rw [← hγ₁.cowenDouglasScalarCurvature_eq hT₁ Metric.isOpen_ball hD_sub hz,
        ← hγ₂.cowenDouglasScalarCurvature_eq hT₂ Metric.isOpen_ball hD_sub hz]
      exact hcurv z (hD_sub hz)
    have hharm : InnerProductSpace.HarmonicOnNhd
        (fun z ↦ Real.log (‖γ₁₀ z‖ ^ 2 / ‖γ₂₀ z‖ ^ 2)) D :=
      (harmonicOnNhd_log_norm_sq_div_iff_sectionCurvature_eq Metric.isOpen_ball
        hγ₁.differentiableOn hγ₂.differentiableOn
        (fun _ hz ↦ hγ₁.ne_zero hz) (fun _ hz ↦ hγ₂.ne_zero hz)).mpr hsec_eq
    obtain ⟨F, hF_an, hF_re⟩ := hharm.exists_analyticOnNhd_ball_re_eq
    let φ : ℂ → ℂ := fun z ↦ Complex.exp (F z / 2)
    let γ₂ : ℂ → H₂ := fun z ↦ φ z • γ₂₀ z
    have hφ_diff : DifferentiableOn ℂ φ D := fun z hz ↦
      (DifferentiableAt.cexp ((hF_an.differentiableOn z hz).differentiableAt
        (Metric.isOpen_ball.mem_nhds hz) |>.div_const 2)).differentiableWithinAt
    have hφ_ne : ∀ z ∈ D, φ z ≠ 0 := fun z _ ↦ Complex.exp_ne_zero _
    have hγ₂' : T₂.IsHolomorphicSpanningSection D γ₂ :=
      hγ₂.smul_of_differentiableOn hφ_diff hφ_ne
    have hnorm_eq : ∀ z ∈ D, ‖γ₁₀ z‖ = ‖γ₂ z‖ := by
      intro z hz
      have h₁_pos : 0 < ‖γ₁₀ z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (hγ₁.ne_zero hz))
      have h₂_pos : 0 < ‖γ₂₀ z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (hγ₂.ne_zero hz))
      have hsq : ‖γ₂ z‖ ^ 2 = ‖γ₁₀ z‖ ^ 2 := by
        have hexp : ‖φ z‖ ^ 2 = Real.exp ((F z).re) := by
          change ‖Complex.exp (F z / 2)‖ ^ 2 = Real.exp ((F z).re)
          rw [Complex.norm_exp, Complex.div_ofNat_re, ← Real.exp_nat_mul]
          congr 1
          ring
        have hFre : (F z).re = Real.log (‖γ₁₀ z‖ ^ 2 / ‖γ₂₀ z‖ ^ 2) := hF_re hz
        calc ‖γ₂ z‖ ^ 2 = ‖φ z‖ ^ 2 * ‖γ₂₀ z‖ ^ 2 := by rw [norm_smul, mul_pow]
          _ = Real.exp (Real.log (‖γ₁₀ z‖ ^ 2 / ‖γ₂₀ z‖ ^ 2)) * ‖γ₂₀ z‖ ^ 2 := by
              rw [hexp, hFre]
          _ = (‖γ₁₀ z‖ ^ 2 / ‖γ₂₀ z‖ ^ 2) * ‖γ₂₀ z‖ ^ 2 := by
              rw [Real.exp_log (div_pos h₁_pos h₂_pos)]
          _ = ‖γ₁₀ z‖ ^ 2 := div_mul_cancel₀ _ h₂_pos.ne'
      nlinarith [norm_nonneg (γ₁₀ z), norm_nonneg (γ₂ z)]
    have hinner := InnerProductSpace.inner_eq_of_norm_eq_on_ball hγ₁.differentiableOn
      hγ₂'.differentiableOn hnorm_eq
    let a : D → H₁ := fun z ↦ γ₁₀ z.1
    let b : D → H₂ := fun z ↦ γ₂ z.1
    have hrange_a : Set.range a = γ₁₀ '' D := by ext x; simp [a]
    have hrange_b : Set.range b = γ₂ '' D := by ext y; simp [b]
    have ha_dense : (Submodule.span ℂ (Set.range a)).topologicalClosure = ⊤ := by
      rw [hrange_a]
      exact hγ₁.topologicalClosure_span_image_eq_top hT₁ hΩ_open hΩ_pre hD_sub
        Metric.isOpen_ball (Metric.nonempty_ball.mpr hr)
    have hb_dense : (Submodule.span ℂ (Set.range b)).topologicalClosure = ⊤ := by
      rw [hrange_b]
      exact hγ₂'.topologicalClosure_span_image_eq_top hT₂ hΩ_open hΩ_pre hD_sub
        Metric.isOpen_ball (Metric.nonempty_ball.mpr hr)
    obtain ⟨U, hU⟩ := InnerProductSpace.exists_linearIsometryEquiv_of_inner_eq ha_dense hb_dense
      fun z₁ z₂ ↦ hinner z₁.1 z₁.2 z₂.1 z₂.2
    refine ⟨U, ?_⟩
    set M : H₁ →L[ℂ] H₂ := (U : H₁ →L[ℂ] H₂) ∘L T₁ - T₂ ∘L (U : H₁ →L[ℂ] H₂)
    have hspan_ker : Submodule.span ℂ (Set.range a) ≤ LinearMap.ker (M : H₁ →ₗ[ℂ] H₂) := by
      rw [Submodule.span_le]
      rintro _ ⟨z, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker]
      change U (T₁ (γ₁₀ z.1)) - T₂ (U (γ₁₀ z.1)) = 0
      have hUz : U (γ₁₀ z.1) = γ₂ z.1 := hU z
      rw [hγ₁.map_eq_smul z.2, map_smul, hUz, hγ₂'.map_eq_smul z.2, sub_self]
    have hker_top : LinearMap.ker (M : H₁ →ₗ[ℂ] H₂) = ⊤ :=
      top_unique <| ha_dense ▸ Submodule.topologicalClosure_minimal _ hspan_ker M.isClosed_ker
    have hM0 : M = 0 := by
      ext x
      exact LinearMap.mem_ker.mp (hker_top ▸ Submodule.mem_top)
    have hinter : (U : H₁ →L[ℂ] H₂) ∘L T₁ = T₂ ∘L (U : H₁ →L[ℂ] H₂) := sub_eq_zero.mp hM0
    ext y
    have hy := DFunLike.congr_fun hinter (U.symm y)
    simpa [comp_apply, U.apply_symm_apply] using hy

/-- **Cowen–Douglas rank-one unitary classification on an open disk `Metric.ball c δ`.** -/
theorem isCowenDouglas_unitary_equiv_iff_curvature_eq {c : ℂ} {δ : ℝ} (hδ : 0 < δ)
    {T₁ : H₁ →L[ℂ] H₁} {T₂ : H₂ →L[ℂ] H₂}
    (hT₁ : IsCowenDouglas 1 (Metric.ball c δ) T₁)
    (hT₂ : IsCowenDouglas 1 (Metric.ball c δ) T₂) :
    (∃ U : H₁ ≃ₗᵢ[ℂ] H₂, (U : H₁ →L[ℂ] H₂) ∘L T₁ ∘L (U.symm : H₂ →L[ℂ] H₁) = T₂) ↔
      ∀ w ∈ Metric.ball c δ,
        T₁.cowenDouglasScalarCurvature w = T₂.cowenDouglasScalarCurvature w :=
  isCowenDouglas_unitary_equiv_iff_curvature_eq_of_isPreconnected Metric.isOpen_ball
    (Metric.nonempty_ball.mpr hδ) (convex_ball c δ).isPreconnected hT₁ hT₂

/-- **Projective unitary commutant rigidity for `B_1(Ω)`.** Every linear isometric equivalence
`U : H ≃ₗᵢ[ℂ] H` commuting with `T ∈ B_1(Ω)` on a nonempty preconnected open set `Ω ⊆ ℂ` is a
unimodular scalar multiple of the identity. -/
theorem IsCowenDouglas.exists_norm_eq_one_smul_of_unitary_intertwine
    {Ω : Set ℂ} (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty) (hΩ_pre : IsPreconnected Ω)
    {T : H →L[ℂ] H} (hT : IsCowenDouglas 1 Ω T) (U : H ≃ₗᵢ[ℂ] H)
    (hcomm : (U : H →L[ℂ] H) ∘L T = T ∘L (U : H →L[ℂ] H)) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ (U : H →L[ℂ] H) = c • (1 : H →L[ℂ] H) := by
  obtain ⟨w₀, hw₀⟩ := hΩ_ne
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hΩ_open w₀ hw₀
  have hrank : Module.rank ℂ (LinearMap.ker ((T - w₀ • (1 : H →L[ℂ] H)) : H →ₗ[ℂ] H)) = 1 := by
    simpa using hT.rank_ker_eq hw₀
  obtain ⟨e₀, he₀, hker₀⟩ := exists_unit_span_of_rank_eq_one hrank
  set A : H →L[ℂ] H := T - w₀ • (1 : H →L[ℂ] H)
  have hcommA : (U : H →L[ℂ] H) ∘L A = A ∘L (U : H →L[ℂ] H) := by
    ext x
    have hx := DFunLike.congr_fun hcomm x
    simp only [A, comp_apply, sub_apply, smul_apply, one_apply_eq_self, map_sub, map_smul] at hx ⊢
    rw [hx]
  have hUe₀_ker : U e₀ ∈ LinearMap.ker (A : H →ₗ[ℂ] H) := by
    rw [LinearMap.mem_ker]
    have he₀_ker : A e₀ = 0 := LinearMap.mem_ker.mp (hker₀ ▸ Submodule.mem_span_singleton_self e₀)
    have hx := DFunLike.congr_fun hcommA e₀
    change U (A e₀) = A (U e₀) at hx
    rw [he₀_ker, map_zero] at hx
    exact hx.symm
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (show U e₀ ∈ ℂ ∙ e₀ from hker₀ ▸ hUe₀_ker)
  have hc_norm : ‖c‖ = 1 := by
    have h1 : ‖c • e₀‖ = 1 := by rw [hc, U.norm_map, he₀]
    rwa [norm_smul, he₀, mul_one] at h1
  set R : H →L[ℂ] H := canonicalRightInverse A
  have hstd : IsStandardRightInverse A R :=
    (isStandardRightInverse_iff_eq_canonicalRightInverse (hT.range_sub_smul_eq_top hw₀)).mpr rfl
  have hstd' : IsStandardRightInverse A ((U : H →L[ℂ] H) ∘L R ∘L (U.symm : H →L[ℂ] H)) := by
    refine isStandardRightInverse_iff.mpr
      ⟨?_, fun x ↦ (Submodule.mem_orthogonal _ _).mpr fun v hv ↦ ?_⟩
    · ext x
      have hx := DFunLike.congr_fun hcommA (R (U.symm x))
      have hRx := DFunLike.congr_fun (isStandardRightInverse_iff.mp hstd).1 (U.symm x)
      change U (A (R (U.symm x))) = A (U (R (U.symm x))) at hx
      change A (R (U.symm x)) = U.symm x at hRx
      change A (U (R (U.symm x))) = x
      rw [← hx, hRx, U.apply_symm_apply]
    · have hvs : U.symm v ∈ LinearMap.ker (A : H →ₗ[ℂ] H) := by
        rw [LinearMap.mem_ker]
        have hx := DFunLike.congr_fun hcommA (U.symm v)
        change U (A (U.symm v)) = A (U (U.symm v)) at hx
        rw [U.apply_symm_apply, show A v = 0 from hv] at hx
        exact U.injective (hx.trans (map_zero U).symm)
      change ⟪v, U (R (U.symm x))⟫_ℂ = 0
      rw [← U.apply_symm_apply v, U.inner_map_map]
      exact (Submodule.mem_orthogonal _ _).mp
        ((isStandardRightInverse_iff.mp hstd).2 (U.symm x)) (U.symm v) hvs
  have hR_conj : (U : H →L[ℂ] H) ∘L R ∘L (U.symm : H →L[ℂ] H) = R := hstd'.unique hstd
  have hcommR : (U : H →L[ℂ] H) ∘L R = R ∘L (U : H →L[ℂ] H) := by
    ext x
    have hx := DFunLike.congr_fun hR_conj (U x)
    simpa [comp_apply, U.symm_apply_apply] using hx
  have hpow (n : ℕ) : U ((R ^ n) e₀) = c • ((R ^ n) e₀) := by
    induction n with
    | zero =>
        change U e₀ = c • e₀
        exact hc.symm
    | succ k ih =>
        have hstep : (R ^ (k + 1)) e₀ = R ((R ^ k) e₀) := by rw [pow_succ']; rfl
        have hr := DFunLike.congr_fun hcommR ((R ^ k) e₀)
        change U (R ((R ^ k) e₀)) = R (U ((R ^ k) e₀)) at hr
        rw [hstep, hr, ih, map_smul]
  obtain ⟨r, hr, hrδ, hγ₀, _, _⟩ :=
    IsCowenDouglas.exists_canonical_holomorphicSpanningSection_ball hT hδ hball he₀ hker₀
  set γ₀ : ℂ → H := fun z ↦ ∑' n : ℕ, (z - w₀) ^ n • ((R ^ n) e₀)
  set N : Submodule ℂ H := LinearMap.ker (((U : H →L[ℂ] H) - c • (1 : H →L[ℂ] H)) : H →ₗ[ℂ] H)
  have hN_closed : IsClosed (N : Set H) := ((U : H →L[ℂ] H) - c • (1 : H →L[ℂ] H)).isClosed_ker
  have hγ₀_mem : ∀ z ∈ Metric.ball w₀ r, γ₀ z ∈ N := by
    intro z _
    let f : ℕ → H := fun n ↦ (z - w₀) ^ n • ((R ^ n) e₀)
    have hf_mem (n : ℕ) : f n ∈ N := by
      refine N.smul_mem ((z - w₀) ^ n) ?_
      rw [LinearMap.mem_ker]
      change U ((R ^ n) e₀) - c • ((R ^ n) e₀) = 0
      rw [hpow n, sub_self]
    by_cases hsum : Summable f
    · exact hN_closed.mem_of_tendsto hsum.hasSum
        (Filter.Eventually.of_forall fun s ↦ N.sum_mem fun n _ ↦ hf_mem n)
    · change ∑' n : ℕ, f n ∈ N
      rw [tsum_eq_zero_of_not_summable hsum]
      exact N.zero_mem
  have hspan_le : Submodule.span ℂ (γ₀ '' Metric.ball w₀ r) ≤ N := by
    rw [Submodule.span_le]
    rintro _ ⟨z, hz, rfl⟩
    exact hγ₀_mem z hz
  have hdense := hγ₀.topologicalClosure_span_image_eq_top hT hΩ_open hΩ_pre
    ((Metric.ball_subset_ball hrδ).trans hball) Metric.isOpen_ball
    (Metric.nonempty_ball.mpr hr)
  have hN_top : N = ⊤ := top_unique <| hdense ▸ Submodule.topologicalClosure_minimal _ hspan_le
    hN_closed
  refine ⟨c, hc_norm, sub_eq_zero.mp ?_⟩
  ext x
  have hNx : x ∈ N := hN_top ▸ Submodule.mem_top
  exact LinearMap.mem_ker.mp hNx

end RankOneClassification

/-! ### Section 3: Block Intertwiners, Diagonal Unitaries, and Normalized Coupling -/

section BlockClassification

variable {H₁ H₂ H₁' H₂' : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
  [NormedAddCommGroup H₁'] [InnerProductSpace ℂ H₁'] [CompleteSpace H₁']
  [NormedAddCommGroup H₂'] [InnerProductSpace ℂ H₂'] [CompleteSpace H₂']

omit [CompleteSpace H₁] [CompleteSpace H₂] [CompleteSpace H₁'] in
/-- **Automatic upper-triangularity of block intertwiners.** If `M` intertwines
`blockOp S₁ X 0 S₂` and `blockOp S₁' X' 0 S₂'` where `S₁ ∈ B_{n₁}(Ω₁)` and `S₂'† ∈ B_{n₂}(Ω₂)`, then
the lower-left block `M.blockEntry21` vanishes. -/
theorem blockEntry21_eq_zero_of_intertwine_isCowenDouglas
    {n₁ n₂ : ℕ} {Ω₁ Ω₂ : Set ℂ}
    {S₁ : H₁ →L[ℂ] H₁} {X : H₂ →L[ℂ] H₁} {S₂ : H₂ →L[ℂ] H₂}
    {S₁' : H₁' →L[ℂ] H₁'} {X' : H₂' →L[ℂ] H₁'} {S₂' : H₂' →L[ℂ] H₂'}
    (hS₁ : IsCowenDouglas n₁ Ω₁ S₁) (hS₂' : IsCowenDouglas n₂ Ω₂ (S₂'†))
    {M : WithLp 2 (H₁ × H₂) →L[ℂ] WithLp 2 (H₁' × H₂')}
    (hinter : M ∘L blockOp S₁ X 0 S₂ = blockOp S₁' X' 0 S₂' ∘L M) :
    M.blockEntry21 = 0 := by
  have hblk : blockOp M.blockEntry11 M.blockEntry12 M.blockEntry21 M.blockEntry22 ∘L
      blockOp S₁ X 0 S₂ = blockOp S₁' X' 0 S₂' ∘L
        blockOp M.blockEntry11 M.blockEntry12 M.blockEntry21 M.blockEntry22 := by
    simpa only [blockOp_blockEntries] using hinter
  rw [blockOp_comp_blockOp, blockOp_comp_blockOp, blockOp_eq_iff] at hblk
  have h21 : M.blockEntry21 ∘L S₁ = S₂' ∘L M.blockEntry21 := by
    simpa only [comp_zero, zero_comp, add_zero, zero_add] using hblk.2.2.1
  have hle : (⨆ w ∈ Ω₁, LinearMap.ker ((S₁ - w • (1 : H₁ →L[ℂ] H₁)) : H₁ →ₗ[ℂ] H₁)) ≤
      LinearMap.ker (M.blockEntry21 : H₁ →ₗ[ℂ] H₂') := by
    refine iSup_le fun w ↦ iSup_le fun _ x hx ↦ ?_
    rw [LinearMap.mem_ker] at hx ⊢
    have hS₁x : S₁ x = w • x := sub_eq_zero.mp (by simpa [sub_apply] using hx)
    have hmem : M.blockEntry21 x ∈
        LinearMap.ker ((S₂' - w • (1 : H₂' →L[ℂ] H₂')) : H₂' →ₗ[ℂ] H₂') := by
      rw [LinearMap.mem_ker]
      have happ := DFunLike.congr_fun h21 x
      change M.blockEntry21 (S₁ x) = S₂' (M.blockEntry21 x) at happ
      change S₂' (M.blockEntry21 x) - w • M.blockEntry21 x = 0
      rw [← happ, hS₁x, map_smul, sub_self]
    rwa [IsCowenDouglas.ker_sub_smul_eq_bot_of_adjoint hS₂' w, Submodule.mem_bot] at hmem
  have hker_top : LinearMap.ker (M.blockEntry21 : H₁ →ₗ[ℂ] H₂') = ⊤ :=
    top_unique <| hS₁.topologicalClosure_iSup_ker_eq_top ▸
      Submodule.topologicalClosure_minimal _ hle M.blockEntry21.isClosed_ker
  ext x
  exact LinearMap.mem_ker.mp (hker_top ▸ Submodule.mem_top)

omit [CompleteSpace H₁] [CompleteSpace H₁'] in
/-- **Invertible block intertwiner triangularity and diagonal similarity.** If a continuous linear
equivalence `L` intertwines `blockOp S₁ X 0 S₂` and `blockOp S₁' X' 0 S₂'` with
`S₁, S₁' ∈ B_{n₁}(Ω₁)` and `S₂†, S₂'† ∈ B_{n₂}(Ω₂)`, then both `L` and `L.symm` are upper-triangular
and their diagonal blocks are continuous linear equivalences intertwining `(S₁, S₁')` and
`(S₂, S₂')`. -/
theorem blockIntertwine_cle_structure
    {n₁ n₂ : ℕ} {Ω₁ Ω₂ : Set ℂ}
    {S₁ : H₁ →L[ℂ] H₁} {X : H₂ →L[ℂ] H₁} {S₂ : H₂ →L[ℂ] H₂}
    {S₁' : H₁' →L[ℂ] H₁'} {X' : H₂' →L[ℂ] H₁'} {S₂' : H₂' →L[ℂ] H₂'}
    (hS₁ : IsCowenDouglas n₁ Ω₁ S₁) (hS₁' : IsCowenDouglas n₁ Ω₁ S₁')
    (hS₂ : IsCowenDouglas n₂ Ω₂ (S₂†)) (hS₂' : IsCowenDouglas n₂ Ω₂ (S₂'†))
    (L : WithLp 2 (H₁ × H₂) ≃L[ℂ] WithLp 2 (H₁' × H₂'))
    (hinter : (L : WithLp 2 (H₁ × H₂) →L[ℂ] WithLp 2 (H₁' × H₂')) ∘L blockOp S₁ X 0 S₂ =
      blockOp S₁' X' 0 S₂' ∘L (L : WithLp 2 (H₁ × H₂) →L[ℂ] WithLp 2 (H₁' × H₂'))) :
    (L : WithLp 2 (H₁ × H₂) →L[ℂ] WithLp 2 (H₁' × H₂')).blockEntry21 = 0 ∧
      (L.symm : WithLp 2 (H₁' × H₂') →L[ℂ] WithLp 2 (H₁ × H₂)).blockEntry21 = 0 ∧
      ∃ (L₁ : H₁ ≃L[ℂ] H₁') (L₂ : H₂ ≃L[ℂ] H₂'),
        (L₁ : H₁ →L[ℂ] H₁') = (L : WithLp 2 (H₁ × H₂) →L[ℂ] WithLp 2 (H₁' × H₂')).blockEntry11 ∧
        (L₂ : H₂ →L[ℂ] H₂') = (L : WithLp 2 (H₁ × H₂) →L[ℂ] WithLp 2 (H₁' × H₂')).blockEntry22 ∧
        (L₁ : H₁ →L[ℂ] H₁') ∘L S₁ = S₁' ∘L (L₁ : H₁ →L[ℂ] H₁') ∧
        (L₂ : H₂ →L[ℂ] H₂') ∘L S₂ = S₂' ∘L (L₂ : H₂ →L[ℂ] H₂') := by
  let M : WithLp 2 (H₁ × H₂) →L[ℂ] WithLp 2 (H₁' × H₂') :=
    (L : WithLp 2 (H₁ × H₂) →L[ℂ] WithLp 2 (H₁' × H₂'))
  let N : WithLp 2 (H₁' × H₂') →L[ℂ] WithLp 2 (H₁ × H₂) :=
    (L.symm : WithLp 2 (H₁' × H₂') →L[ℂ] WithLp 2 (H₁ × H₂))
  have hM21 : M.blockEntry21 = 0 :=
    blockEntry21_eq_zero_of_intertwine_isCowenDouglas hS₁ hS₂' hinter
  have hinter_symm : N ∘L blockOp S₁' X' 0 S₂' = blockOp S₁ X 0 S₂ ∘L N := by
    ext y
    have hy := DFunLike.congr_fun hinter (L.symm y)
    simp only [comp_apply] at hy
    exact L.injective (by simpa [N, comp_apply, L.apply_symm_apply] using hy.symm)
  have hN21 : N.blockEntry21 = 0 :=
    blockEntry21_eq_zero_of_intertwine_isCowenDouglas hS₁' hS₂ hinter_symm
  have hMN : blockOp M.blockEntry11 M.blockEntry12 0 M.blockEntry22 ∘L
      blockOp N.blockEntry11 N.blockEntry12 0 N.blockEntry22 = 1 := by
    have h1 : M ∘L N = 1 := by ext y; simp [M, N]
    simpa only [← hM21, ← hN21, blockOp_blockEntries] using h1
  have hNM : blockOp N.blockEntry11 N.blockEntry12 0 N.blockEntry22 ∘L
      blockOp M.blockEntry11 M.blockEntry12 0 M.blockEntry22 = 1 := by
    have h1 : N ∘L M = 1 := by ext x; simp [M, N]
    simpa only [← hM21, ← hN21, blockOp_blockEntries] using h1
  rw [blockOp_comp_blockOp, ← blockOp_one, blockOp_eq_iff] at hMN hNM
  have hMN11 : M.blockEntry11 ∘L N.blockEntry11 = 1 := by simpa using hMN.1
  have hMN22 : M.blockEntry22 ∘L N.blockEntry22 = 1 := by simpa using hMN.2.2.2
  have hNM11 : N.blockEntry11 ∘L M.blockEntry11 = 1 := by simpa using hNM.1
  have hNM22 : N.blockEntry22 ∘L M.blockEntry22 = 1 := by simpa using hNM.2.2.2
  let L₁ : H₁ ≃L[ℂ] H₁' := ContinuousLinearEquiv.equivOfInverse M.blockEntry11 N.blockEntry11
    (fun x ↦ by simpa [comp_apply] using DFunLike.congr_fun hNM11 x)
    (fun y ↦ by simpa [comp_apply] using DFunLike.congr_fun hMN11 y)
  let L₂ : H₂ ≃L[ℂ] H₂' := ContinuousLinearEquiv.equivOfInverse M.blockEntry22 N.blockEntry22
    (fun x ↦ by simpa [comp_apply] using DFunLike.congr_fun hNM22 x)
    (fun y ↦ by simpa [comp_apply] using DFunLike.congr_fun hMN22 y)
  have hblk : blockOp M.blockEntry11 M.blockEntry12 0 M.blockEntry22 ∘L blockOp S₁ X 0 S₂ =
      blockOp S₁' X' 0 S₂' ∘L blockOp M.blockEntry11 M.blockEntry12 0 M.blockEntry22 := by
    simpa only [← hM21, blockOp_blockEntries] using hinter
  rw [blockOp_comp_blockOp, blockOp_comp_blockOp, blockOp_eq_iff] at hblk
  have hL₁_eq : (L₁ : H₁ →L[ℂ] H₁') = M.blockEntry11 := rfl
  have hL₂_eq : (L₂ : H₂ →L[ℂ] H₂') = M.blockEntry22 := rfl
  exact ⟨hM21, hN21, L₁, L₂, hL₁_eq, hL₂_eq,
    by rw [hL₁_eq]; simpa using hblk.1, by rw [hL₂_eq]; simpa using hblk.2.2.2⟩

/-- **Automatic block-diagonalization of unitary intertwiners.** Every unitary equivalence `U`
intertwining `blockOp S₁ X 0 S₂` and `blockOp S₁' X' 0 S₂'` with `S₁, S₁' ∈ B_{n₁}(Ω₁)` and
`S₂†, S₂'† ∈ B_{n₂}(Ω₂)` decomposes as `U = WithLp.prodCongrLi U₁ U₂` for unitary equivalences
`U₁` and `U₂` intertwining the diagonal blocks and off-diagonal couplings. -/
theorem exists_prodCongrLi_of_unitary_intertwine_isCowenDouglas
    {n₁ n₂ : ℕ} {Ω₁ Ω₂ : Set ℂ}
    {S₁ : H₁ →L[ℂ] H₁} {X : H₂ →L[ℂ] H₁} {S₂ : H₂ →L[ℂ] H₂}
    {S₁' : H₁' →L[ℂ] H₁'} {X' : H₂' →L[ℂ] H₁'} {S₂' : H₂' →L[ℂ] H₂'}
    (hS₁ : IsCowenDouglas n₁ Ω₁ S₁) (hS₁' : IsCowenDouglas n₁ Ω₁ S₁')
    (hS₂ : IsCowenDouglas n₂ Ω₂ (S₂†)) (hS₂' : IsCowenDouglas n₂ Ω₂ (S₂'†))
    (U : WithLp 2 (H₁ × H₂) ≃ₗᵢ[ℂ] WithLp 2 (H₁' × H₂'))
    (hinter : (U : WithLp 2 (H₁ × H₂) →L[ℂ] WithLp 2 (H₁' × H₂')) ∘L blockOp S₁ X 0 S₂ =
      blockOp S₁' X' 0 S₂' ∘L (U : WithLp 2 (H₁ × H₂) →L[ℂ] WithLp 2 (H₁' × H₂'))) :
    ∃ (U₁ : H₁ ≃ₗᵢ[ℂ] H₁') (U₂ : H₂ ≃ₗᵢ[ℂ] H₂'),
      U = WithLp.prodCongrLi U₁ U₂ ∧
      (U₁ : H₁ →L[ℂ] H₁') ∘L S₁ = S₁' ∘L (U₁ : H₁ →L[ℂ] H₁') ∧
      (U₂ : H₂ →L[ℂ] H₂') ∘L S₂ = S₂' ∘L (U₂ : H₂ →L[ℂ] H₂') ∧
      (U₁ : H₁ →L[ℂ] H₁') ∘L X = X' ∘L (U₂ : H₂ →L[ℂ] H₂') := by
  let M : WithLp 2 (H₁ × H₂) →L[ℂ] WithLp 2 (H₁' × H₂') :=
    (U : WithLp 2 (H₁ × H₂) →L[ℂ] WithLp 2 (H₁' × H₂'))
  let N : WithLp 2 (H₁' × H₂') →L[ℂ] WithLp 2 (H₁ × H₂) :=
    (U.symm : WithLp 2 (H₁' × H₂') →L[ℂ] WithLp 2 (H₁ × H₂))
  obtain ⟨hM21, hN21, L₁, L₂, hL₁, hL₂, hinter₁, hinter₂⟩ :=
    blockIntertwine_cle_structure hS₁ hS₁' hS₂ hS₂' U.toContinuousLinearEquiv hinter
  have hadj : M† = N := by
    refine ((eq_adjoint_iff _ _).mpr fun x y ↦ ?_).symm
    change ⟪U.symm x, y⟫_ℂ = ⟪x, U y⟫_ℂ
    rw [← U.inner_map_map (U.symm x) y, U.apply_symm_apply]
  have hM12 : M.blockEntry12 = 0 := by
    have h1 : (M†).blockEntry21 = (M.blockEntry12)† := by
      conv_lhs => rw [← blockOp_blockEntries M]
      rw [adjoint_blockOp, blockEntry21_blockOp]
    rw [hadj] at h1
    have h2 : (M.blockEntry12)† = 0 := h1.symm.trans hN21
    simpa only [adjoint_adjoint, map_zero] using congrArg ContinuousLinearMap.adjoint h2
  have hM_diag : M = blockOp (L₁ : H₁ →L[ℂ] H₁') 0 0 (L₂ : H₂ →L[ℂ] H₂') := by
    conv_lhs => rw [← blockOp_blockEntries M]
    change blockOp M.blockEntry11 M.blockEntry12 M.blockEntry21 M.blockEntry22 = _
    rw [hM12, show M.blockEntry21 = 0 from hM21, ← hL₁, ← hL₂]
  have hnorm₁ (x₁ : H₁) : ‖L₁ x₁‖ = ‖x₁‖ := by
    have h := U.norm_map (WithLp.toLp 2 (x₁, (0 : H₂)))
    have hMx : M (WithLp.toLp 2 (x₁, (0 : H₂))) = WithLp.toLp 2 (L₁ x₁, (0 : H₂')) := by
      rw [hM_diag]
      exact WithLp.ofLp_injective 2 <| Prod.ext (by simp) (by simp)
    change ‖M (WithLp.toLp 2 (x₁, (0 : H₂)))‖ = ‖WithLp.toLp 2 (x₁, (0 : H₂))‖ at h
    rw [hMx, WithLp.norm_toLp_fst 2 H₁' H₂', WithLp.norm_toLp_fst 2 H₁ H₂] at h
    exact h
  have hnorm₂ (x₂ : H₂) : ‖L₂ x₂‖ = ‖x₂‖ := by
    have h := U.norm_map (WithLp.toLp 2 ((0 : H₁), x₂))
    have hMx : M (WithLp.toLp 2 ((0 : H₁), x₂)) = WithLp.toLp 2 ((0 : H₁'), L₂ x₂) := by
      rw [hM_diag]
      exact WithLp.ofLp_injective 2 <| Prod.ext (by simp) (by simp)
    change ‖M (WithLp.toLp 2 ((0 : H₁), x₂))‖ = ‖WithLp.toLp 2 ((0 : H₁), x₂)‖ at h
    rw [hMx, WithLp.norm_toLp_snd 2 H₁' H₂', WithLp.norm_toLp_snd 2 H₁ H₂] at h
    exact h
  let U₁' : H₁ ≃ₗᵢ[ℂ] H₁' := { L₁.toLinearEquiv with norm_map' := hnorm₁ }
  let U₂' : H₂ ≃ₗᵢ[ℂ] H₂' := { L₂.toLinearEquiv with norm_map' := hnorm₂ }
  have hU_eq : U = WithLp.prodCongrLi U₁' U₂' := by
    ext z
    have hz : U z = M z := rfl
    rw [hz, hM_diag]
    exact WithLp.ofLp_injective 2 <| Prod.ext (by simp [U₁']) (by simp [U₂'])
  have hblk : blockOp (U₁' : H₁ →L[ℂ] H₁') 0 0 (U₂' : H₂ →L[ℂ] H₂') ∘L blockOp S₁ X 0 S₂ =
      blockOp S₁' X' 0 S₂' ∘L blockOp (U₁' : H₁ →L[ℂ] H₁') 0 0 (U₂' : H₂ →L[ℂ] H₂') := by
    have hcoe₁ : (U₁' : H₁ →L[ℂ] H₁') = (L₁ : H₁ →L[ℂ] H₁') := rfl
    have hcoe₂ : (U₂' : H₂ →L[ℂ] H₂') = (L₂ : H₂ →L[ℂ] H₂') := rfl
    rwa [hcoe₁, hcoe₂, ← hM_diag]
  rw [blockOp_comp_blockOp, blockOp_comp_blockOp, blockOp_eq_iff] at hblk
  exact ⟨U₁', U₂', hU_eq, hinter₁, hinter₂, by simpa using hblk.2.1⟩

/-- **Intrinsic Cowen–Douglas normalized coupling** of an upper-triangular block operator
`blockOp S₁ X 0 S₂` at `(w₁, w₂) ∈ ℂ × ℂ`, defined without section choices as the operator norm
`‖(ker (S₁ - w₁ • 1)).starProjection ∘L X ∘L (ker ((S₂†) - star w₂ • 1)).starProjection‖`. -/
def cowenDouglasCoupling (S₁ : H₁ →L[ℂ] H₁) (X : H₂ →L[ℂ] H₁) (S₂ : H₂ →L[ℂ] H₂)
    (w₁ w₂ : ℂ) : ℝ :=
  let A₁ : H₁ →L[ℂ] H₁ := S₁ - w₁ • (1 : H₁ →L[ℂ] H₁);
  let A₂ : H₂ →L[ℂ] H₂ := (S₂†) - (star w₂) • (1 : H₂ →L[ℂ] H₂);
  let _ : CompleteSpace ↥(LinearMap.ker (A₁ : H₁ →ₗ[ℂ] H₁)) := A₁.isClosed_ker.completeSpace_coe;
  let _ : CompleteSpace ↥(LinearMap.ker (A₂ : H₂ →ₗ[ℂ] H₂)) := A₂.isClosed_ker.completeSpace_coe;
  ‖(LinearMap.ker (A₁ : H₁ →ₗ[ℂ] H₁)).starProjection ∘L X ∘L
    (LinearMap.ker (A₂ : H₂ →ₗ[ℂ] H₂)).starProjection‖

theorem cowenDouglasCoupling_def (S₁ : H₁ →L[ℂ] H₁) (X : H₂ →L[ℂ] H₁) (S₂ : H₂ →L[ℂ] H₂)
    (w₁ w₂ : ℂ) :
    cowenDouglasCoupling S₁ X S₂ w₁ w₂ =
      let A₁ : H₁ →L[ℂ] H₁ := S₁ - w₁ • (1 : H₁ →L[ℂ] H₁);
      let A₂ : H₂ →L[ℂ] H₂ := (S₂†) - (star w₂) • (1 : H₂ →L[ℂ] H₂);
      let _ : CompleteSpace ↥(LinearMap.ker (A₁ : H₁ →ₗ[ℂ] H₁)) :=
        A₁.isClosed_ker.completeSpace_coe;
      let _ : CompleteSpace ↥(LinearMap.ker (A₂ : H₂ →ₗ[ℂ] H₂)) :=
        A₂.isClosed_ker.completeSpace_coe;
      ‖(LinearMap.ker (A₁ : H₁ →ₗ[ℂ] H₁)).starProjection ∘L X ∘L
        (LinearMap.ker (A₂ : H₂ →ₗ[ℂ] H₂)).starProjection‖ := by rfl

omit [CompleteSpace H₁] in
/-- Kernel identification `ker (blockOp S₁ X 0 S₂ - w • 1) = inl (ker (S₁ - w • 1))` whenever
`S₂† ∈ B_n(Ω)`. -/
theorem ker_blockOp_sub_smul_of_adjoint_isCowenDouglas {n : ℕ} {Ω : Set ℂ}
    (S₁ : H₁ →L[ℂ] H₁) (X : H₂ →L[ℂ] H₁) {S₂ : H₂ →L[ℂ] H₂}
    (hS₂ : IsCowenDouglas n Ω (S₂†)) (w : ℂ) :
    LinearMap.ker (((blockOp S₁ X 0 S₂) -
        w • (1 : WithLp 2 (H₁ × H₂) →L[ℂ] WithLp 2 (H₁ × H₂))) :
          WithLp 2 (H₁ × H₂) →ₗ[ℂ] WithLp 2 (H₁ × H₂)) =
      (LinearMap.ker ((S₁ - w • (1 : H₁ →L[ℂ] H₁)) : H₁ →ₗ[ℂ] H₁)).map
        (WithLp.inlL 2 ℂ H₁ H₂).toLinearMap := by
  have hker₂ : LinearMap.ker ((S₂ - w • (1 : H₂ →L[ℂ] H₂)) : H₂ →ₗ[ℂ] H₂) = ⊥ :=
    IsCowenDouglas.ker_sub_smul_eq_bot_of_adjoint hS₂ w
  have hsub : blockOp S₁ X 0 S₂ - w • (1 : WithLp 2 (H₁ × H₂) →L[ℂ] WithLp 2 (H₁ × H₂)) =
      blockOp (S₁ - w • (1 : H₁ →L[ℂ] H₁)) X 0 (S₂ - w • (1 : H₂ →L[ℂ] H₂)) := by
    rw [← blockOp_one, ← blockOp_smul, ← blockOp_sub]
    simp
  ext z
  rw [LinearMap.mem_ker, Submodule.mem_map]
  change (blockOp S₁ X 0 S₂ - w • (1 : WithLp 2 (H₁ × H₂) →L[ℂ] WithLp 2 (H₁ × H₂))) z = 0 ↔ _
  rw [hsub]
  constructor
  · intro hz
    have hz1 : (S₁ - w • (1 : H₁ →L[ℂ] H₁)) z.fst + X z.snd = 0 := by
      simpa [fst_blockOp_apply] using congrArg WithLp.fst hz
    have hz2 : (S₂ - w • (1 : H₂ →L[ℂ] H₂)) z.snd = 0 := by
      simpa [snd_blockOp_apply] using congrArg WithLp.snd hz
    have hsnd : z.snd = 0 := (Submodule.mem_bot ℂ).mp (hker₂ ▸ LinearMap.mem_ker.mpr hz2)
    rw [hsnd, map_zero, add_zero] at hz1
    exact ⟨z.fst, LinearMap.mem_ker.mpr hz1, WithLp.ofLp_injective 2 <| Prod.ext rfl hsnd.symm⟩
  · rintro ⟨x, hx, rfl⟩
    have hx0 : (S₁ - w • (1 : H₁ →L[ℂ] H₁)) x = 0 := LinearMap.mem_ker.mp hx
    exact WithLp.ofLp_injective 2 <| Prod.ext (by simpa using hx0) (by simp)

/-- Kernel identification `ker ((blockOp S₁ X 0 S₂)† - w • 1) = inr (ker (S₂† - w • 1))` whenever
`S₁ ∈ B_n(Ω)`. -/
theorem ker_adjoint_blockOp_sub_smul_of_isCowenDouglas {n : ℕ} {Ω : Set ℂ}
    {S₁ : H₁ →L[ℂ] H₁} (X : H₂ →L[ℂ] H₁) (S₂ : H₂ →L[ℂ] H₂)
    (hS₁ : IsCowenDouglas n Ω S₁) (w : ℂ) :
    LinearMap.ker ((((blockOp S₁ X 0 S₂)†) -
        w • (1 : WithLp 2 (H₁ × H₂) →L[ℂ] WithLp 2 (H₁ × H₂))) :
          WithLp 2 (H₁ × H₂) →ₗ[ℂ] WithLp 2 (H₁ × H₂)) =
      (LinearMap.ker (((S₂†) - w • (1 : H₂ →L[ℂ] H₂)) : H₂ →ₗ[ℂ] H₂)).map
        (WithLp.inrL 2 ℂ H₁ H₂).toLinearMap := by
  have hker₁ : LinearMap.ker (((S₁†) - w • (1 : H₁ →L[ℂ] H₁)) : H₁ →ₗ[ℂ] H₁) = ⊥ :=
    IsCowenDouglas.ker_adjoint_sub_smul_eq_bot hS₁ w
  have hsub : (blockOp S₁ X 0 S₂)† - w • (1 : WithLp 2 (H₁ × H₂) →L[ℂ] WithLp 2 (H₁ × H₂)) =
      blockOp ((S₁†) - w • (1 : H₁ →L[ℂ] H₁)) 0 (X†) ((S₂†) - w • (1 : H₂ →L[ℂ] H₂)) := by
    rw [adjoint_blockOp, map_zero, ← blockOp_one, ← blockOp_smul, ← blockOp_sub]
    simp
  ext z
  rw [LinearMap.mem_ker, Submodule.mem_map]
  change ((blockOp S₁ X 0 S₂)† - w • (1 : WithLp 2 (H₁ × H₂) →L[ℂ] WithLp 2 (H₁ × H₂))) z = 0 ↔ _
  rw [hsub]
  constructor
  · intro hz
    have hz1 : ((S₁†) - w • (1 : H₁ →L[ℂ] H₁)) z.fst = 0 := by
      simpa [fst_blockOp_apply] using congrArg WithLp.fst hz
    have hfst : z.fst = 0 := (Submodule.mem_bot ℂ).mp (hker₁ ▸ LinearMap.mem_ker.mpr hz1)
    have hz2 : (X†) z.fst + ((S₂†) - w • (1 : H₂ →L[ℂ] H₂)) z.snd = 0 := by
      simpa [snd_blockOp_apply] using congrArg WithLp.snd hz
    rw [hfst, map_zero, zero_add] at hz2
    exact ⟨z.snd, LinearMap.mem_ker.mpr hz2, WithLp.ofLp_injective 2 <| Prod.ext hfst.symm rfl⟩
  · rintro ⟨y, hy, rfl⟩
    have hy0 : ((S₂†) - w • (1 : H₂ →L[ℂ] H₂)) y = 0 := LinearMap.mem_ker.mp hy
    exact WithLp.ofLp_injective 2 <| Prod.ext (by simp) (by simpa using hy0)

omit [CompleteSpace H₁] [CompleteSpace H₂] in
private lemma opNorm_rankOne_comp_op_comp_rankOne
    {e₁ : H₁} {e₂ : H₂} (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (X : H₂ →L[ℂ] H₁) :
    ‖InnerProductSpace.rankOne ℂ e₁ e₁ ∘L X ∘L InnerProductSpace.rankOne ℂ e₂ e₂‖ =
      ‖⟪e₁, X e₂⟫_ℂ‖ := by
  let M : H₂ →L[ℂ] H₁ :=
    InnerProductSpace.rankOne ℂ e₁ e₁ ∘L X ∘L InnerProductSpace.rankOne ℂ e₂ e₂
  have hM_apply (y : H₂) : M y = (⟪e₂, y⟫_ℂ * ⟪e₁, X e₂⟫_ℂ) • e₁ := by
    simp [M, comp_apply, InnerProductSpace.rankOne_apply, map_smul, smul_smul]
  refine le_antisymm ?_ ?_
  · refine opNorm_le_bound _ (norm_nonneg _) fun y ↦ ?_
    rw [hM_apply, norm_smul, he₁, mul_one, norm_mul]
    calc ‖⟪e₂, y⟫_ℂ‖ * ‖⟪e₁, X e₂⟫_ℂ‖
        ≤ (‖e₂‖ * ‖y‖) * ‖⟪e₁, X e₂⟫_ℂ‖ :=
          mul_le_mul_of_nonneg_right (norm_inner_le_norm e₂ y) (norm_nonneg _)
      _ = ‖⟪e₁, X e₂⟫_ℂ‖ * ‖y‖ := by rw [he₂, one_mul, mul_comm]
  · have hMe₂ : M e₂ = ⟪e₁, X e₂⟫_ℂ • e₁ := by
      rw [hM_apply, inner_self_eq_norm_sq_to_K, he₂]
      simp
    have hle := M.le_opNorm e₂
    rwa [hMe₂, norm_smul, he₁, he₂, mul_one, mul_one] at hle

/-- **Section evaluation of `cowenDouglasCoupling`.** For `S₁ ∈ B_1(Ω₁)` (`w₁ ∈ Ω₁`) and
`S₂† ∈ B_1(Ω₂)` (`star w₂ ∈ Ω₂`), and any nonzero vectors `γ₁ ∈ ker (blockOp S₁ X 0 S₂ - w₁ • 1)`
and `δ₂ ∈ ker ((blockOp S₁ X 0 S₂)† - star w₂ • 1)`, `cowenDouglasCoupling S₁ X S₂ w₁ w₂` equals
both `‖⟪γ₁.fst, X δ₂.snd⟫_ℂ‖ / (‖γ₁‖ * ‖δ₂‖)` and
`‖⟪γ₁, blockOp 0 X 0 0 δ₂⟫_ℂ‖ / (‖γ₁‖ * ‖δ₂‖)`. -/
theorem cowenDouglasCoupling_eq_norm_inner_div {Ω₁ Ω₂ : Set ℂ}
    {S₁ : H₁ →L[ℂ] H₁} (X : H₂ →L[ℂ] H₁) {S₂ : H₂ →L[ℂ] H₂}
    (hS₁ : IsCowenDouglas 1 Ω₁ S₁) (hS₂ : IsCowenDouglas 1 Ω₂ (S₂†))
    {w₁ w₂ : ℂ} (hw₁ : w₁ ∈ Ω₁) (hw₂ : star w₂ ∈ Ω₂)
    {γ₁ δ₂ : WithLp 2 (H₁ × H₂)}
    (hγ₁_ne : γ₁ ≠ 0)
    (hγ₁_ker : γ₁ ∈ LinearMap.ker (((blockOp S₁ X 0 S₂) -
      w₁ • (1 : WithLp 2 (H₁ × H₂) →L[ℂ] WithLp 2 (H₁ × H₂))) :
        WithLp 2 (H₁ × H₂) →ₗ[ℂ] WithLp 2 (H₁ × H₂)))
    (hδ₂_ne : δ₂ ≠ 0)
    (hδ₂_ker : δ₂ ∈ LinearMap.ker ((((blockOp S₁ X 0 S₂)†) -
      (star w₂) • (1 : WithLp 2 (H₁ × H₂) →L[ℂ] WithLp 2 (H₁ × H₂))) :
        WithLp 2 (H₁ × H₂) →ₗ[ℂ] WithLp 2 (H₁ × H₂))) :
    cowenDouglasCoupling S₁ X S₂ w₁ w₂ = ‖⟪γ₁.fst, X δ₂.snd⟫_ℂ‖ / (‖γ₁‖ * ‖δ₂‖) ∧
      ‖⟪γ₁.fst, X δ₂.snd⟫_ℂ‖ / (‖γ₁‖ * ‖δ₂‖) =
        ‖⟪γ₁, blockOp (0 : H₁ →L[ℂ] H₁) X 0 (0 : H₂ →L[ℂ] H₂) δ₂⟫_ℂ‖ / (‖γ₁‖ * ‖δ₂‖) := by
  have hblk_inner : ⟪γ₁, blockOp (0 : H₁ →L[ℂ] H₁) X 0 (0 : H₂ →L[ℂ] H₂) δ₂⟫_ℂ =
      ⟪γ₁.fst, X δ₂.snd⟫_ℂ := by
    rw [inner_blockOp_apply]
    simp
  refine ⟨?_, by rw [hblk_inner]⟩
  have hrank₁ : Module.rank ℂ (LinearMap.ker ((S₁ - w₁ • (1 : H₁ →L[ℂ] H₁)) : H₁ →ₗ[ℂ] H₁)) =
      1 := by simpa using hS₁.rank_ker_eq hw₁
  have hrank₂ : Module.rank ℂ
      (LinearMap.ker (((S₂†) - (star w₂) • (1 : H₂ →L[ℂ] H₂)) : H₂ →ₗ[ℂ] H₂)) = 1 := by
    simpa using hS₂.rank_ker_eq hw₂
  obtain ⟨e₁, he₁, hspan₁⟩ := exists_unit_span_of_rank_eq_one hrank₁
  obtain ⟨e₂, he₂, hspan₂⟩ := exists_unit_span_of_rank_eq_one hrank₂
  rw [ker_blockOp_sub_smul_of_adjoint_isCowenDouglas S₁ X hS₂ w₁, hspan₁] at hγ₁_ker
  rw [ker_adjoint_blockOp_sub_smul_of_isCowenDouglas X S₂ hS₁ (star w₂), hspan₂] at hδ₂_ker
  obtain ⟨u₁, hu₁, hγ₁_eq⟩ := Submodule.mem_map.mp hγ₁_ker
  obtain ⟨u₂, hu₂, hδ₂_eq⟩ := Submodule.mem_map.mp hδ₂_ker
  obtain ⟨c₁, rfl⟩ := Submodule.mem_span_singleton.mp hu₁
  obtain ⟨c₂, rfl⟩ := Submodule.mem_span_singleton.mp hu₂
  have hc₁_ne : c₁ ≠ 0 := fun h0 ↦ hγ₁_ne (by rw [← hγ₁_eq, h0, zero_smul, map_zero])
  have hc₂_ne : c₂ ≠ 0 := fun h0 ↦ hδ₂_ne (by rw [← hδ₂_eq, h0, zero_smul, map_zero])
  let A₁ : H₁ →L[ℂ] H₁ := S₁ - w₁ • (1 : H₁ →L[ℂ] H₁)
  let A₂ : H₂ →L[ℂ] H₂ := (S₂†) - (star w₂) • (1 : H₂ →L[ℂ] H₂)
  let _ : CompleteSpace ↥(LinearMap.ker (A₁ : H₁ →ₗ[ℂ] H₁)) := A₁.isClosed_ker.completeSpace_coe
  let _ : CompleteSpace ↥(LinearMap.ker (A₂ : H₂ →ₗ[ℂ] H₂)) := A₂.isClosed_ker.completeSpace_coe
  have hK₁ : LinearMap.ker (A₁ : H₁ →ₗ[ℂ] H₁) = ℂ ∙ e₁ := hspan₁
  have hK₂ : LinearMap.ker (A₂ : H₂ →ₗ[ℂ] H₂) = ℂ ∙ e₂ := hspan₂
  have hP₁ : (LinearMap.ker (A₁ : H₁ →ₗ[ℂ] H₁)).starProjection =
      InnerProductSpace.rankOne ℂ e₁ e₁ := by
    rw [← starProjection_span_singleton_eq_rankOne he₁]
    ext x
    obtain ⟨a, ha, b, hb, rfl⟩ := (ℂ ∙ e₁).exists_add_mem_mem_orthogonal x
    have ha' : a ∈ LinearMap.ker (A₁ : H₁ →ₗ[ℂ] H₁) := hK₁.symm ▸ ha
    have hb' : b ∈ (LinearMap.ker (A₁ : H₁ →ₗ[ℂ] H₁))ᗮ := by rwa [hK₁]
    rw [map_add, map_add, Submodule.starProjection_eq_self_iff.mpr ha',
      (Submodule.starProjection_apply_eq_zero_iff _).mpr hb',
      Submodule.starProjection_eq_self_iff.mpr ha,
      (Submodule.starProjection_apply_eq_zero_iff _).mpr hb]
  have hP₂ : (LinearMap.ker (A₂ : H₂ →ₗ[ℂ] H₂)).starProjection =
      InnerProductSpace.rankOne ℂ e₂ e₂ := by
    rw [← starProjection_span_singleton_eq_rankOne he₂]
    ext y
    obtain ⟨a, ha, b, hb, rfl⟩ := (ℂ ∙ e₂).exists_add_mem_mem_orthogonal y
    have ha' : a ∈ LinearMap.ker (A₂ : H₂ →ₗ[ℂ] H₂) := hK₂.symm ▸ ha
    have hb' : b ∈ (LinearMap.ker (A₂ : H₂ →ₗ[ℂ] H₂))ᗮ := by rwa [hK₂]
    rw [map_add, map_add, Submodule.starProjection_eq_self_iff.mpr ha',
      (Submodule.starProjection_apply_eq_zero_iff _).mpr hb',
      Submodule.starProjection_eq_self_iff.mpr ha,
      (Submodule.starProjection_apply_eq_zero_iff _).mpr hb]
  have hcoupl : cowenDouglasCoupling S₁ X S₂ w₁ w₂ = ‖⟪e₁, X e₂⟫_ℂ‖ := by
    rw [cowenDouglasCoupling_def]
    change ‖(LinearMap.ker (A₁ : H₁ →ₗ[ℂ] H₁)).starProjection ∘L X ∘L
      (LinearMap.ker (A₂ : H₂ →ₗ[ℂ] H₂)).starProjection‖ = _
    rw [hP₁, hP₂, opNorm_rankOne_comp_op_comp_rankOne he₁ he₂ X]
  rw [hcoupl, ← hγ₁_eq, ← hδ₂_eq]
  have hfst : ((WithLp.inlL 2 ℂ H₁ H₂).toLinearMap (c₁ • e₁)).fst = c₁ • e₁ := rfl
  have hsnd : ((WithLp.inrL 2 ℂ H₁ H₂).toLinearMap (c₂ • e₂)).snd = c₂ • e₂ := rfl
  have hn₁ : ‖(WithLp.inlL 2 ℂ H₁ H₂).toLinearMap (c₁ • e₁)‖ = ‖c₁‖ := by
    change ‖WithLp.toLp 2 (c₁ • e₁, (0 : H₂))‖ = ‖c₁‖
    rw [WithLp.norm_toLp_fst 2 H₁ H₂, norm_smul, he₁, mul_one]
  have hn₂ : ‖(WithLp.inrL 2 ℂ H₁ H₂).toLinearMap (c₂ • e₂)‖ = ‖c₂‖ := by
    change ‖WithLp.toLp 2 ((0 : H₁), c₂ • e₂)‖ = ‖c₂‖
    rw [WithLp.norm_toLp_snd 2 H₁ H₂, norm_smul, he₂, mul_one]
  rw [hfst, hsnd, hn₁, hn₂, map_smul, inner_smul_left, inner_smul_right,
    norm_mul, norm_mul, starRingEnd_apply, norm_star]
  have hprod_ne : ‖c₁‖ * ‖c₂‖ ≠ 0 :=
    mul_ne_zero (norm_ne_zero_iff.mpr hc₁_ne) (norm_ne_zero_iff.mpr hc₂_ne)
  rw [← mul_assoc, mul_div_cancel_left₀ _ hprod_ne]

private lemma starProjection_ker_unitary_conj
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (V : E ≃ₗᵢ[ℂ] F) (B : E →L[ℂ] E) (B' : F →L[ℂ] F)
    [CompleteSpace ↥(LinearMap.ker (B : E →ₗ[ℂ] E))]
    [CompleteSpace ↥(LinearMap.ker (B' : F →ₗ[ℂ] F))]
    (hB' : B' = (V : E →L[ℂ] F) ∘L B ∘L (V.symm : F →L[ℂ] E)) :
    (LinearMap.ker (B' : F →ₗ[ℂ] F)).starProjection =
      (V : E →L[ℂ] F) ∘L (LinearMap.ker (B : E →ₗ[ℂ] E)).starProjection ∘L
        (V.symm : F →L[ℂ] E) := by
  ext y
  obtain ⟨u, hu, v, hv, hsum⟩ :=
    (LinearMap.ker (B : E →ₗ[ℂ] E)).exists_add_mem_mem_orthogonal (V.symm y)
  have hy : y = V u + V v := by
    calc y = V (V.symm y) := (V.apply_symm_apply y).symm
      _ = V (u + v) := by rw [hsum]
      _ = V u + V v := map_add V u v
  have hu' : V u ∈ LinearMap.ker (B' : F →ₗ[ℂ] F) := by
    rw [LinearMap.mem_ker]; change B' (V u) = 0; rw [hB']
    change V (B (V.symm (V u))) = 0
    rw [V.symm_apply_apply, show B u = 0 from hu, map_zero]
  have hv' : V v ∈ (LinearMap.ker (B' : F →ₗ[ℂ] F))ᗮ := by
    rw [Submodule.mem_orthogonal]; intro z hz
    have hzs : V.symm z ∈ LinearMap.ker (B : E →ₗ[ℂ] E) := by
      rw [LinearMap.mem_ker]; have hz' : B' z = 0 := hz; rw [hB'] at hz'
      exact V.injective (hz'.trans (map_zero V).symm)
    rw [← V.apply_symm_apply z, V.inner_map_map]
    exact (Submodule.mem_orthogonal _ _).mp hv (V.symm z) hzs
  have hL : (LinearMap.ker (B' : F →ₗ[ℂ] F)).starProjection y = V u := by
    rw [hy, map_add, Submodule.starProjection_eq_self_iff.mpr hu',
      (Submodule.starProjection_apply_eq_zero_iff _).mpr hv', add_zero]
  have hR : (LinearMap.ker (B : E →ₗ[ℂ] E)).starProjection (V.symm y) = u := by
    rw [hsum, map_add, Submodule.starProjection_eq_self_iff.mpr hu,
      (Submodule.starProjection_apply_eq_zero_iff _).mpr hv, add_zero]
  rw [hL]; change V u = V ((LinearMap.ker (B : E →ₗ[ℂ] E)).starProjection (V.symm y)); rw [hR]

private lemma cowenDouglasCoupling_prodCongrLi
    (U₁ : H₁ ≃ₗᵢ[ℂ] H₁') (U₂ : H₂ ≃ₗᵢ[ℂ] H₂')
    (S₁ : H₁ →L[ℂ] H₁) (X : H₂ →L[ℂ] H₁) (S₂ : H₂ →L[ℂ] H₂) (w₁ w₂ : ℂ) :
    cowenDouglasCoupling ((U₁ : H₁ →L[ℂ] H₁') ∘L S₁ ∘L (U₁.symm : H₁' →L[ℂ] H₁))
      ((U₁ : H₁ →L[ℂ] H₁') ∘L X ∘L (U₂.symm : H₂' →L[ℂ] H₂))
      ((U₂ : H₂ →L[ℂ] H₂') ∘L S₂ ∘L (U₂.symm : H₂' →L[ℂ] H₂)) w₁ w₂ =
      cowenDouglasCoupling S₁ X S₂ w₁ w₂ := by
  set A₁ : H₁ →L[ℂ] H₁ := S₁ - w₁ • (1 : H₁ →L[ℂ] H₁)
  set A₁' : H₁' →L[ℂ] H₁' :=
    ((U₁ : H₁ →L[ℂ] H₁') ∘L S₁ ∘L (U₁.symm : H₁' →L[ℂ] H₁)) - w₁ • (1 : H₁' →L[ℂ] H₁')
  set A₂ : H₂ →L[ℂ] H₂ := (S₂†) - (star w₂) • (1 : H₂ →L[ℂ] H₂)
  set A₂' : H₂' →L[ℂ] H₂' :=
    (((U₂ : H₂ →L[ℂ] H₂') ∘L S₂ ∘L (U₂.symm : H₂' →L[ℂ] H₂))†) -
      (star w₂) • (1 : H₂' →L[ℂ] H₂')
  let _ : CompleteSpace ↥(LinearMap.ker (A₁ : H₁ →ₗ[ℂ] H₁)) := A₁.isClosed_ker.completeSpace_coe
  let _ : CompleteSpace ↥(LinearMap.ker (A₁' : H₁' →ₗ[ℂ] H₁')) := A₁'.isClosed_ker.completeSpace_coe
  let _ : CompleteSpace ↥(LinearMap.ker (A₂ : H₂ →ₗ[ℂ] H₂)) := A₂.isClosed_ker.completeSpace_coe
  let _ : CompleteSpace ↥(LinearMap.ker (A₂' : H₂' →ₗ[ℂ] H₂')) := A₂'.isClosed_ker.completeSpace_coe
  have hA₁' : A₁' = (U₁ : H₁ →L[ℂ] H₁') ∘L A₁ ∘L (U₁.symm : H₁' →L[ℂ] H₁) := by
    ext y; simp [A₁, A₁']
  have hadj₂ : ((U₂ : H₂ →L[ℂ] H₂') ∘L S₂ ∘L (U₂.symm : H₂' →L[ℂ] H₂))† =
      (U₂ : H₂ →L[ℂ] H₂') ∘L (S₂†) ∘L (U₂.symm : H₂' →L[ℂ] H₂) := by
    refine ((eq_adjoint_iff _ _).mpr fun x y ↦ ?_).symm
    change ⟪U₂ ((S₂†) (U₂.symm x)), y⟫_ℂ = ⟪x, U₂ (S₂ (U₂.symm y))⟫_ℂ
    rw [← U₂.apply_symm_apply y, U₂.inner_map_map, adjoint_inner_left, ← U₂.inner_map_map,
      U₂.apply_symm_apply, U₂.apply_symm_apply]
  have hA₂' : A₂' = (U₂ : H₂ →L[ℂ] H₂') ∘L A₂ ∘L (U₂.symm : H₂' →L[ℂ] H₂) := by
    dsimp only [A₂, A₂']
    rw [hadj₂]
    ext y
    simp
  have hP₁ := starProjection_ker_unitary_conj U₁ A₁ A₁' hA₁'
  have hP₂ := starProjection_ker_unitary_conj U₂ A₂ A₂' hA₂'
  rw [cowenDouglasCoupling_def, cowenDouglasCoupling_def]
  set M₀ : H₂ →L[ℂ] H₁ :=
    (LinearMap.ker (A₁ : H₁ →ₗ[ℂ] H₁)).starProjection ∘L X ∘L
      (LinearMap.ker (A₂ : H₂ →ₗ[ℂ] H₂)).starProjection
  set M₁ : H₂' →L[ℂ] H₁' :=
    (LinearMap.ker (A₁' : H₁' →ₗ[ℂ] H₁')).starProjection ∘L
      ((U₁ : H₁ →L[ℂ] H₁') ∘L X ∘L (U₂.symm : H₂' →L[ℂ] H₂)) ∘L
      (LinearMap.ker (A₂' : H₂' →ₗ[ℂ] H₂')).starProjection
  change ‖M₁‖ = ‖M₀‖
  have hM₁ : M₁ = (U₁ : H₁ →L[ℂ] H₁') ∘L M₀ ∘L (U₂.symm : H₂' →L[ℂ] H₂) := by
    ext y; simp [M₀, M₁, hP₁, hP₂]
  rw [hM₁]
  refine le_antisymm ?_ ?_
  · refine opNorm_le_bound _ (norm_nonneg M₀) fun y ↦ ?_
    change ‖U₁ (M₀ (U₂.symm y))‖ ≤ ‖M₀‖ * ‖y‖
    rw [U₁.norm_map, ← U₂.symm.norm_map y]
    exact M₀.le_opNorm (U₂.symm y)
  · refine opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
    have h := ((U₁ : H₁ →L[ℂ] H₁') ∘L M₀ ∘L (U₂.symm : H₂' →L[ℂ] H₂)).le_opNorm (U₂ x)
    change ‖U₁ (M₀ (U₂.symm (U₂ x)))‖ ≤ _ * ‖U₂ x‖ at h
    rwa [U₂.symm_apply_apply, U₁.norm_map, U₂.norm_map] at h

/-- **Block unitary classification via normalized coupling.** Let `Ω₁, Ω₂ ⊆ ℂ` be nonempty
preconnected open sets, and let `S₁, S₁' ∈ B_1(Ω₁)` and `S₂†, S₂'† ∈ B_1(Ω₂)` with `S₁ ∼_u S₁'` and
`S₂ ∼_u S₂'`. Then `blockOp S₁ X 0 S₂` and `blockOp S₁' X' 0 S₂'` are unitarily equivalent iff
`cowenDouglasCoupling S₁ X S₂ w₁ w₂ = cowenDouglasCoupling S₁' X' S₂' w₁ w₂` for all `w₁ ∈ Ω₁` and
all `w₂ : ℂ` with `star w₂ ∈ Ω₂`. -/
theorem blockOp_conjugate_diagonal_unitary_equiv_iff
    {Ω₁ Ω₂ : Set ℂ}
    (hΩ₁_open : IsOpen Ω₁) (hΩ₁_ne : Ω₁.Nonempty) (hΩ₁_pre : IsPreconnected Ω₁)
    (hΩ₂_open : IsOpen Ω₂) (hΩ₂_ne : Ω₂.Nonempty) (hΩ₂_pre : IsPreconnected Ω₂)
    {S₁ : H₁ →L[ℂ] H₁} {X : H₂ →L[ℂ] H₁} {S₂ : H₂ →L[ℂ] H₂}
    {S₁' : H₁' →L[ℂ] H₁'} {X' : H₂' →L[ℂ] H₁'} {S₂' : H₂' →L[ℂ] H₂'}
    (hS₁ : IsCowenDouglas 1 Ω₁ S₁) (hS₁' : IsCowenDouglas 1 Ω₁ S₁')
    (hS₂ : IsCowenDouglas 1 Ω₂ (S₂†)) (hS₂' : IsCowenDouglas 1 Ω₂ (S₂'†))
    (hu₁ : ∃ U₁ : H₁ ≃ₗᵢ[ℂ] H₁', (U₁ : H₁ →L[ℂ] H₁') ∘L S₁ ∘L (U₁.symm : H₁' →L[ℂ] H₁) = S₁')
    (hu₂ : ∃ U₂ : H₂ ≃ₗᵢ[ℂ] H₂', (U₂ : H₂ →L[ℂ] H₂') ∘L S₂ ∘L (U₂.symm : H₂' →L[ℂ] H₂) = S₂') :
    (∃ U : WithLp 2 (H₁ × H₂) ≃ₗᵢ[ℂ] WithLp 2 (H₁' × H₂'),
      (U : WithLp 2 (H₁ × H₂) →L[ℂ] WithLp 2 (H₁' × H₂')) ∘L blockOp S₁ X 0 S₂ ∘L
        (U.symm : WithLp 2 (H₁' × H₂') →L[ℂ] WithLp 2 (H₁ × H₂)) = blockOp S₁' X' 0 S₂') ↔
      ∀ w₁ ∈ Ω₁, ∀ w₂ : ℂ, star w₂ ∈ Ω₂ →
        cowenDouglasCoupling S₁ X S₂ w₁ w₂ = cowenDouglasCoupling S₁' X' S₂' w₁ w₂ := by
  constructor
  · rintro ⟨U, hU⟩ w₁ _ w₂ _
    have hinter : (U : WithLp 2 (H₁ × H₂) →L[ℂ] WithLp 2 (H₁' × H₂')) ∘L blockOp S₁ X 0 S₂ =
        blockOp S₁' X' 0 S₂' ∘L (U : WithLp 2 (H₁ × H₂) →L[ℂ] WithLp 2 (H₁' × H₂')) := by
      rw [← hU]; ext z; simp
    obtain ⟨V₁, V₂, _, hV₁, hV₂, hVX⟩ :=
      exists_prodCongrLi_of_unitary_intertwine_isCowenDouglas hS₁ hS₁' hS₂ hS₂' U hinter
    have hS₁'_eq : (V₁ : H₁ →L[ℂ] H₁') ∘L S₁ ∘L (V₁.symm : H₁' →L[ℂ] H₁) = S₁' := by
      ext y; have hy := DFunLike.congr_fun hV₁ (V₁.symm y)
      simpa [comp_apply, V₁.apply_symm_apply] using hy
    have hS₂'_eq : (V₂ : H₂ →L[ℂ] H₂') ∘L S₂ ∘L (V₂.symm : H₂' →L[ℂ] H₂) = S₂' := by
      ext y; have hy := DFunLike.congr_fun hV₂ (V₂.symm y)
      simpa [comp_apply, V₂.apply_symm_apply] using hy
    have hX'_eq : (V₁ : H₁ →L[ℂ] H₁') ∘L X ∘L (V₂.symm : H₂' →L[ℂ] H₂) = X' := by
      ext y; have hy := DFunLike.congr_fun hVX (V₂.symm y)
      simpa [comp_apply, V₂.apply_symm_apply] using hy
    rw [← hS₁'_eq, ← hX'_eq, ← hS₂'_eq, cowenDouglasCoupling_prodCongrLi]
  · intro hcoupl
    obtain ⟨V₁, hV₁⟩ := hu₁
    obtain ⟨V₂, hV₂⟩ := hu₂
    set Y : H₂' →L[ℂ] H₁' := (V₁ : H₁ →L[ℂ] H₁') ∘L X ∘L (V₂.symm : H₂' →L[ℂ] H₂)
    have hcoupl_Y : ∀ z₁ ∈ Ω₁, ∀ ζ₂ ∈ Ω₂,
        cowenDouglasCoupling S₁' Y S₂' z₁ (star ζ₂) =
          cowenDouglasCoupling S₁' X' S₂' z₁ (star ζ₂) := by
      intro z₁ hz₁ ζ₂ hζ₂
      have hstar : star (star ζ₂) ∈ Ω₂ := by rwa [star_star]
      have hpush := cowenDouglasCoupling_prodCongrLi V₁ V₂ S₁ X S₂ z₁ (star ζ₂)
      rw [hV₁, hV₂] at hpush
      exact hpush.trans (hcoupl z₁ hz₁ (star ζ₂) hstar)
    obtain ⟨p₁, hp₁⟩ := hΩ₁_ne
    obtain ⟨r₁, hr₁, hD₁_sub, γ₁, hγ₁⟩ :=
      IsCowenDouglas.exists_isHolomorphicSpanningSection_ball hS₁' hΩ₁_open hp₁
    obtain ⟨p₂, hp₂⟩ := hΩ₂_ne
    obtain ⟨r₂, hr₂, hD₂_sub, γ₂, hγ₂⟩ :=
      IsCowenDouglas.exists_isHolomorphicSpanningSection_ball hS₂' hΩ₂_open hp₂
    have hmod : ∀ z₁ ∈ Metric.ball p₁ r₁, ∀ ζ₂ ∈ Metric.ball p₂ r₂,
        ‖⟪γ₁ z₁, Y (γ₂ ζ₂)⟫_ℂ‖ = ‖⟪γ₁ z₁, X' (γ₂ ζ₂)⟫_ℂ‖ := by
      intro z₁ hz₁ ζ₂ hζ₂
      have hz₁Ω : z₁ ∈ Ω₁ := hD₁_sub hz₁
      have hζ₂Ω : star (star ζ₂) ∈ Ω₂ := by rw [star_star]; exact hD₂_sub hζ₂
      let v₁ : WithLp 2 (H₁' × H₂') := WithLp.toLp 2 (γ₁ z₁, 0)
      let v₂ : WithLp 2 (H₁' × H₂') := WithLp.toLp 2 (0, γ₂ ζ₂)
      have hv₁_ne : v₁ ≠ 0 := fun h0 ↦
        hγ₁.ne_zero hz₁ (by simpa [v₁] using congrArg WithLp.fst h0)
      have hv₂_ne : v₂ ≠ 0 := fun h0 ↦
        hγ₂.ne_zero hζ₂ (by simpa [v₂] using congrArg WithLp.snd h0)
      have hv₁_Y : v₁ ∈ LinearMap.ker (((blockOp S₁' Y 0 S₂') -
          z₁ • (1 : WithLp 2 (H₁' × H₂') →L[ℂ] WithLp 2 (H₁' × H₂'))) :
            WithLp 2 (H₁' × H₂') →ₗ[ℂ] WithLp 2 (H₁' × H₂')) := by
        rw [ker_blockOp_sub_smul_of_adjoint_isCowenDouglas S₁' Y hS₂' z₁, Submodule.mem_map]
        exact ⟨γ₁ z₁, hγ₁.mem_ker hz₁, rfl⟩
      have hv₁_X : v₁ ∈ LinearMap.ker (((blockOp S₁' X' 0 S₂') -
          z₁ • (1 : WithLp 2 (H₁' × H₂') →L[ℂ] WithLp 2 (H₁' × H₂'))) :
            WithLp 2 (H₁' × H₂') →ₗ[ℂ] WithLp 2 (H₁' × H₂')) := by
        rw [ker_blockOp_sub_smul_of_adjoint_isCowenDouglas S₁' X' hS₂' z₁, Submodule.mem_map]
        exact ⟨γ₁ z₁, hγ₁.mem_ker hz₁, rfl⟩
      have hv₂_Y : v₂ ∈ LinearMap.ker ((((blockOp S₁' Y 0 S₂')†) -
          (star (star ζ₂)) • (1 : WithLp 2 (H₁' × H₂') →L[ℂ] WithLp 2 (H₁' × H₂'))) :
            WithLp 2 (H₁' × H₂') →ₗ[ℂ] WithLp 2 (H₁' × H₂')) := by
        rw [ker_adjoint_blockOp_sub_smul_of_isCowenDouglas Y S₂' hS₁', star_star, Submodule.mem_map]
        exact ⟨γ₂ ζ₂, hγ₂.mem_ker hζ₂, rfl⟩
      have hv₂_X : v₂ ∈ LinearMap.ker ((((blockOp S₁' X' 0 S₂')†) -
          (star (star ζ₂)) • (1 : WithLp 2 (H₁' × H₂') →L[ℂ] WithLp 2 (H₁' × H₂'))) :
            WithLp 2 (H₁' × H₂') →ₗ[ℂ] WithLp 2 (H₁' × H₂')) := by
        rw [ker_adjoint_blockOp_sub_smul_of_isCowenDouglas X' S₂' hS₁', star_star,
          Submodule.mem_map]
        exact ⟨γ₂ ζ₂, hγ₂.mem_ker hζ₂, rfl⟩
      have h1 := (cowenDouglasCoupling_eq_norm_inner_div Y hS₁' hS₂' hz₁Ω hζ₂Ω
        hv₁_ne hv₁_Y hv₂_ne hv₂_Y).1
      have h2 := (cowenDouglasCoupling_eq_norm_inner_div X' hS₁' hS₂' hz₁Ω hζ₂Ω
        hv₁_ne hv₁_X hv₂_ne hv₂_X).1
      have hEq : ‖⟪v₁.fst, Y v₂.snd⟫_ℂ‖ / (‖v₁‖ * ‖v₂‖) =
          ‖⟪v₁.fst, X' v₂.snd⟫_ℂ‖ / (‖v₁‖ * ‖v₂‖) := by
        rw [← h1, ← h2]
        exact hcoupl_Y z₁ hz₁Ω ζ₂ (hD₂_sub hζ₂)
      have hden : ‖v₁‖ * ‖v₂‖ ≠ 0 :=
        mul_ne_zero (norm_ne_zero_iff.mpr hv₁_ne) (norm_ne_zero_iff.mpr hv₂_ne)
      exact (div_left_inj₀ hden).mp hEq
    let F : ℂ → ℂ → ℂ := fun u₁ u₂ ↦ ⟪γ₁ (star u₁), Y (γ₂ u₂)⟫_ℂ
    let G : ℂ → ℂ → ℂ := fun u₁ u₂ ↦ ⟪γ₁ (star u₁), X' (γ₂ u₂)⟫_ℂ
    have hstar_mem {u₁ : ℂ} (hu₁ : u₁ ∈ Metric.ball (star p₁) r₁) :
        star u₁ ∈ Metric.ball p₁ r₁ := by
      rw [Metric.mem_ball, dist_eq_norm] at hu₁ ⊢
      have hn : ‖star u₁ - p₁‖ = ‖star (u₁ - star p₁)‖ := by rw [star_sub, star_star]
      rwa [hn, norm_star]
    have hhol_pair (M : H₂' →L[ℂ] H₁') :
        (∀ u₁ ∈ Metric.ball (star p₁) r₁,
          DifferentiableOn ℂ (fun u₂ ↦ ⟪γ₁ (star u₁), M (γ₂ u₂)⟫_ℂ) (Metric.ball p₂ r₂)) ∧
        (∀ u₂ ∈ Metric.ball p₂ r₂,
          DifferentiableOn ℂ (fun u₁ ↦ ⟪γ₁ (star u₁), M (γ₂ u₂)⟫_ℂ)
            (Metric.ball (star p₁) r₁)) := by
      refine ⟨fun u₁ _ ↦ ?_, fun u₂ _ ↦ ?_⟩
      · exact ((innerSL ℂ (γ₁ (star u₁))).comp M).differentiable.comp_differentiableOn
          hγ₂.differentiableOn
      · let h : ℂ → ℂ := fun z ↦ (innerSL ℂ (M (γ₂ u₂))) (γ₁ z)
        have hh : DifferentiableOn ℂ h (Metric.ball p₁ r₁) :=
          (innerSL ℂ (M (γ₂ u₂))).differentiable.comp_differentiableOn hγ₁.differentiableOn
        have hEq : (fun u₁ ↦ ⟪γ₁ (star u₁), M (γ₂ u₂)⟫_ℂ) = fun u₁ ↦ star (h (star u₁)) := by
          ext u₁
          simp [h, inner_conj_symm]
        rw [hEq]
        exact (Complex.differentiableOn_star_comp_star Metric.isOpen_ball hh).mono fun u₁ hu₁ ↦
          ⟨star u₁, hstar_mem hu₁, star_star u₁⟩
    obtain ⟨c, hc_norm, hc_eq⟩ := Complex.exists_norm_eq_one_mul_eq_of_norm_eq_on_ball_prod
      hr₁ hr₂ (F := F) (G := G) (hhol_pair Y).2 (hhol_pair Y).1 (hhol_pair X').2 (hhol_pair X').1
      fun u₁ hu₁ u₂ hu₂ ↦ hmod (star u₁) (hstar_mem hu₁) u₂ hu₂
    have hinner_eq : ∀ z₁ ∈ Metric.ball p₁ r₁, ∀ ζ₂ ∈ Metric.ball p₂ r₂,
        ⟪γ₁ z₁, X' (γ₂ ζ₂)⟫_ℂ = ⟪γ₁ z₁, (c • Y) (γ₂ ζ₂)⟫_ℂ := by
      intro z₁ hz₁ ζ₂ hζ₂
      have hsz₁ : star z₁ ∈ Metric.ball (star p₁) r₁ := by
        rw [Metric.mem_ball, dist_eq_norm] at hz₁ ⊢
        have hn : ‖star z₁ - star p₁‖ = ‖star (z₁ - p₁)‖ := by rw [← star_sub z₁ p₁]
        rwa [hn, norm_star]
      have h := hc_eq (star z₁) hsz₁ ζ₂ hζ₂
      dsimp only [F, G] at h
      rw [star_star] at h
      rw [h, smul_apply, inner_smul_right]
    have hdense₁ := hγ₁.topologicalClosure_span_image_eq_top hS₁' hΩ₁_open hΩ₁_pre hD₁_sub
      Metric.isOpen_ball (Metric.nonempty_ball.mpr hr₁)
    have hdense₂ := hγ₂.topologicalClosure_span_image_eq_top hS₂' hΩ₂_open hΩ₂_pre hD₂_sub
      Metric.isOpen_ball (Metric.nonempty_ball.mpr hr₂)
    have hX'_eq_cY : X' = c • Y := by
      have h_on_γ₂ : ∀ ζ₂ ∈ Metric.ball p₂ r₂, X' (γ₂ ζ₂) = (c • Y) (γ₂ ζ₂) := by
        intro ζ₂ hζ₂
        have horth : X' (γ₂ ζ₂) - (c • Y) (γ₂ ζ₂) ∈
            (Submodule.span ℂ (γ₁ '' Metric.ball p₁ r₁))ᗮ := by
          rw [Submodule.mem_orthogonal]
          intro v hv
          refine Submodule.span_induction (fun x hx ↦ ?_) (by simp)
            (fun x y _ _ hx hy ↦ by rw [inner_add_left, hx, hy, add_zero])
            (fun a x _ hx ↦ by rw [inner_smul_left, hx, mul_zero]) hv
          obtain ⟨z₁, hz₁, rfl⟩ := hx
          rw [inner_sub_right, hinner_eq z₁ hz₁ ζ₂ hζ₂, sub_self]
        have hbot : (Submodule.span ℂ (γ₁ '' Metric.ball p₁ r₁))ᗮ = ⊥ :=
          Submodule.topologicalClosure_eq_top_iff.mp hdense₁
        rw [hbot, Submodule.mem_bot] at horth
        exact sub_eq_zero.mp horth
      set D_op : H₂' →L[ℂ] H₁' := X' - c • Y
      have hle : Submodule.span ℂ (γ₂ '' Metric.ball p₂ r₂) ≤
          LinearMap.ker (D_op : H₂' →ₗ[ℂ] H₁') := by
        rw [Submodule.span_le]
        rintro _ ⟨ζ₂, hζ₂, rfl⟩
        exact LinearMap.mem_ker.mpr (sub_eq_zero.mpr (h_on_γ₂ ζ₂ hζ₂))
      have hker_top : LinearMap.ker (D_op : H₂' →ₗ[ℂ] H₁') = ⊤ :=
        top_unique <| hdense₂ ▸ Submodule.topologicalClosure_minimal _ hle D_op.isClosed_ker
      refine sub_eq_zero.mp ?_
      ext y
      exact LinearMap.mem_ker.mp (hker_top ▸ Submodule.mem_top)
    let V₁' : H₁ ≃ₗᵢ[ℂ] H₁' :=
      { toFun := fun x ↦ c • V₁ x
        invFun := fun y ↦ (star c) • V₁.symm y
        map_add' := fun x y ↦ by rw [map_add, smul_add]
        map_smul' := fun a x ↦ by simp [map_smul, smul_smul, mul_comm]
        left_inv := fun x ↦ by
          change (star c) • V₁.symm (c • V₁ x) = x
          rw [map_smul, V₁.symm_apply_apply, smul_smul, ← starRingEnd_apply,
            Complex.conj_mul', hc_norm]
          simp
        right_inv := fun y ↦ by
          change c • V₁ ((star c) • V₁.symm y) = y
          rw [map_smul, V₁.apply_symm_apply, smul_smul, mul_comm, ← starRingEnd_apply,
            Complex.conj_mul', hc_norm]
          simp
        norm_map' := fun x ↦ by
          change ‖c • V₁ x‖ = ‖x‖
          rw [norm_smul, hc_norm, one_mul, V₁.norm_map] }
    have hV₁'_S₁ : (V₁' : H₁ →L[ℂ] H₁') ∘L S₁ ∘L (V₁'.symm : H₁' →L[ℂ] H₁) = S₁' := by
      have hcs : c * star c = 1 := by
        rw [mul_comm, ← starRingEnd_apply, Complex.conj_mul', hc_norm]; norm_num
      rw [← hV₁]
      ext y
      change c • V₁ (S₁ ((star c) • V₁.symm y)) = V₁ (S₁ (V₁.symm y))
      rw [map_smul, map_smul, smul_smul, hcs, one_smul]
    have hV₁'_X : (V₁' : H₁ →L[ℂ] H₁') ∘L X ∘L (V₂.symm : H₂' →L[ℂ] H₂) = X' := by
      rw [hX'_eq_cY]
      ext y
      rfl
    refine ⟨WithLp.prodCongrLi V₁' V₂, ?_⟩
    rw [WithLp.prodCongrLi_symm, WithLp.toContinuousLinearMap_prodCongrLi,
      WithLp.toContinuousLinearMap_prodCongrLi, blockOp_comp_blockOp, blockOp_comp_blockOp,
      blockOp_eq_iff]
    refine ⟨?_, ?_, by simp, ?_⟩
    · simpa [comp_assoc] using hV₁'_S₁
    · simpa [comp_assoc] using hV₁'_X
    · simpa [comp_assoc] using hV₂

/-- Specialization of `blockOp_conjugate_diagonal_unitary_equiv_iff` to a centered open disk
`Metric.ball 0 δ` (`0 < δ`), which is invariant under complex conjugation. -/
theorem blockOp_conjugate_diagonal_unitary_equiv_ball_iff {δ : ℝ} (hδ : 0 < δ)
    {S₁ : H₁ →L[ℂ] H₁} {X : H₂ →L[ℂ] H₁} {S₂ : H₂ →L[ℂ] H₂}
    {S₁' : H₁' →L[ℂ] H₁'} {X' : H₂' →L[ℂ] H₁'} {S₂' : H₂' →L[ℂ] H₂'}
    (hS₁ : IsCowenDouglas 1 (Metric.ball 0 δ) S₁)
    (hS₁' : IsCowenDouglas 1 (Metric.ball 0 δ) S₁')
    (hS₂ : IsCowenDouglas 1 (Metric.ball 0 δ) (S₂†))
    (hS₂' : IsCowenDouglas 1 (Metric.ball 0 δ) (S₂'†))
    (hu₁ : ∃ U₁ : H₁ ≃ₗᵢ[ℂ] H₁', (U₁ : H₁ →L[ℂ] H₁') ∘L S₁ ∘L (U₁.symm : H₁' →L[ℂ] H₁) = S₁')
    (hu₂ : ∃ U₂ : H₂ ≃ₗᵢ[ℂ] H₂', (U₂ : H₂ →L[ℂ] H₂') ∘L S₂ ∘L (U₂.symm : H₂' →L[ℂ] H₂) = S₂') :
    (∃ U : WithLp 2 (H₁ × H₂) ≃ₗᵢ[ℂ] WithLp 2 (H₁' × H₂'),
      (U : WithLp 2 (H₁ × H₂) →L[ℂ] WithLp 2 (H₁' × H₂')) ∘L blockOp S₁ X 0 S₂ ∘L
        (U.symm : WithLp 2 (H₁' × H₂') →L[ℂ] WithLp 2 (H₁ × H₂)) = blockOp S₁' X' 0 S₂') ↔
      ∀ w₁ ∈ Metric.ball (0 : ℂ) δ, ∀ w₂ ∈ Metric.ball (0 : ℂ) δ,
        cowenDouglasCoupling S₁ X S₂ w₁ w₂ = cowenDouglasCoupling S₁' X' S₂' w₁ w₂ := by
  rw [blockOp_conjugate_diagonal_unitary_equiv_iff
    Metric.isOpen_ball (Metric.nonempty_ball.mpr hδ) (convex_ball 0 δ).isPreconnected
    Metric.isOpen_ball (Metric.nonempty_ball.mpr hδ) (convex_ball 0 δ).isPreconnected
    hS₁ hS₁' hS₂ hS₂' hu₁ hu₂]
  have hstar_iff (w₂ : ℂ) : star w₂ ∈ Metric.ball (0 : ℂ) δ ↔ w₂ ∈ Metric.ball (0 : ℂ) δ := by
    simp [Metric.mem_ball, dist_zero_right]
  simp_rw [hstar_iff]

end BlockClassification

/-! ### Section 4: Backward-Shift Curvature Formula and Non-Equivalent Scaled Shift -/

section ShiftWitnesses

private abbrev ComplexL2 := lp (fun _ : ℕ ↦ ℂ) 2

private lemma memℓp_geomSeq_unitDisk {w : ℂ} (hw : ‖w‖ < 1) : Memℓp (fun n : ℕ ↦ w ^ n) 2 := by
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  have hsq : ‖w‖ ^ 2 < 1 := by nlinarith [norm_nonneg w]
  refine (summable_geometric_of_lt_one (sq_nonneg ‖w‖) hsq).congr fun n ↦ ?_
  rw [norm_pow, ENNReal.toReal_ofNat, Real.rpow_two, ← pow_mul, mul_comm, pow_mul]

private def szegoVec {w : ℂ} (hw : ‖w‖ < 1) : ComplexL2 :=
  ⟨fun n ↦ w ^ n, memℓp_geomSeq_unitDisk hw⟩

private lemma ker_backwardShift_sub_smul {w : ℂ} (hw : ‖w‖ < 1) :
    LinearMap.ker ((backwardShift - w • (1 : ComplexL2 →L[ℂ] ComplexL2)) :
      ComplexL2 →ₗ[ℂ] ComplexL2) = ℂ ∙ szegoVec hw := by
  refine le_antisymm ?_ ?_
  · intro x hx
    rw [LinearMap.mem_ker] at hx
    have hstep (n : ℕ) : x (n + 1) = w * x n := by
      have h0 := congrArg (fun v : ComplexL2 ↦ v n) hx
      change (backwardShift x - w • x) n = 0 at h0
      simp only [lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        backwardShift_apply] at h0
      exact sub_eq_zero.mp h0
    have hrec (n : ℕ) : x n = x 0 * w ^ n := by
      induction n with
      | zero => simp
      | succ k ih => rw [hstep k, ih, pow_succ]; ring
    exact Submodule.mem_span_singleton.mpr ⟨x 0, by ext n; simp [szegoVec, hrec n]⟩
  · rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
    ext n
    change (backwardShift (szegoVec hw) - w • szegoVec hw) n = 0
    rw [lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, backwardShift_apply]
    change w ^ (n + 1) - w * w ^ n = 0
    rw [pow_succ', sub_self]

/-- **Scalar Chern curvature of the unilateral backward shift.** For every `w ∈ Metric.ball 0 1`,
`backwardShift.cowenDouglasScalarCurvature w = -((1 - ‖w‖ ^ 2) ^ 2)⁻¹`. -/
theorem cowenDouglasScalarCurvature_backwardShift {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    backwardShift.cowenDouglasScalarCurvature w = -((1 - ‖w‖ ^ 2) ^ 2)⁻¹ := by
  have hw' : ‖w‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hw
  have h1_pos : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  let g : ComplexL2 := szegoVec hw'
  let e₀ : ComplexL2 := lp.single 2 0 (1 : ℂ)
  have hSstar_g : backwardShift g = w • g := by
    ext n
    change w ^ (n + 1) = w * w ^ n
    exact pow_succ' w n
  have h1Sub_g : ((1 : ComplexL2 →L[ℂ] ComplexL2) - w • forwardShift) g = e₀ := by
    ext n
    simp only [sub_apply, one_apply_eq_self, smul_apply, lp.coeFn_sub, lp.coeFn_smul,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    cases n with
    | zero =>
        rw [forwardShift_apply_zero, mul_zero, sub_zero]
        simp [g, szegoVec, e₀, lp.single_apply]
    | succ k =>
        rw [forwardShift_apply_succ]
        have hs0 : (e₀ : ℕ → ℂ) (k + 1) = 0 := by simp [e₀, lp.single_apply]
        change g (k + 1) - w * g k = (e₀ : ℕ → ℂ) (k + 1)
        rw [hs0]
        change w ^ (k + 1) - w * w ^ k = 0
        rw [pow_succ', sub_self]
  have he₀_g : ⟪e₀, g⟫_ℂ = 1 := by
    have hsum : Summable (fun n : ℕ ↦ ⟪e₀ n, g n⟫_ℂ) := (lp.hasSum_inner e₀ g).summable
    rw [lp.inner_eq_tsum, hsum.tsum_eq_zero_add]
    have htail : ∑' n : ℕ, ⟪e₀ (n + 1), g (n + 1)⟫_ℂ = 0 := by
      have h0 (n : ℕ) : ⟪e₀ (n + 1), g (n + 1)⟫_ℂ = 0 := by
        simp [e₀, lp.single_apply]
      simp_rw [h0]
      exact tsum_zero
    rw [htail, add_zero]
    simp [e₀, g, szegoVec, lp.single_apply]
  have hg_pos : 0 < ‖g‖ := norm_pos_iff.mpr fun h0 ↦ by
    rw [h0, inner_zero_right] at he₀_g
    exact one_ne_zero he₀_g.symm
  have hnorm_wS : ‖w • forwardShift‖ < 1 := by
    calc ‖w • forwardShift‖ = ‖w‖ * ‖forwardShift‖ := norm_smul w forwardShift
      _ ≤ ‖w‖ * 1 := mul_le_mul_of_nonneg_left opNorm_forwardShift_le (norm_nonneg w)
      _ < 1 := by simpa using hw'
  let u := Units.oneSub (w • forwardShift) hnorm_wS
  let h : ComplexL2 := (↑u⁻¹ : ComplexL2 →L[ℂ] ComplexL2) g
  have huh : ((1 : ComplexL2 →L[ℂ] ComplexL2) - w • forwardShift) h = g := by
    have hmul := DFunLike.congr_fun u.mul_inv g
    have hu_coe : (↑u : ComplexL2 →L[ℂ] ComplexL2) = 1 - w • forwardShift := rfl
    simpa only [h, hu_coe, mul_apply_eq_comp, one_apply_eq_self] using hmul
  have hh_eq : h - w • forwardShift h = g := by
    simpa only [sub_apply, one_apply_eq_self, smul_apply] using huh
  have hSF_h : backwardShift (forwardShift h) = h := by
    ext n; simp [backwardShift_apply, forwardShift_apply_succ]
  have hSstar_h : backwardShift h = w • h + w • g := by
    have h1 := congrArg backwardShift hh_eq
    rw [map_sub, map_smul, hSF_h, hSstar_g] at h1
    exact sub_eq_iff_eq_add'.mp h1
  let v : ComplexL2 := forwardShift h - (star w) • h
  have hAv : (backwardShift - w • (1 : ComplexL2 →L[ℂ] ComplexL2)) v =
      ((1 - ‖w‖ ^ 2 : ℝ) : ℂ) • g := by
    change backwardShift (forwardShift h - (star w) • h) -
      w • (forwardShift h - (star w) • h) = _
    rw [map_sub, map_smul, hSF_h, hSstar_h, smul_add, smul_sub]
    simp only [smul_smul]
    have hsub : h - ((star w * w) • h + (star w * w) • g) -
        (w • forwardShift h - (w * star w) • h) =
        (h - w • forwardShift h) - (star w * w) • g := by
      rw [mul_comm w (star w)]
      abel
    rw [hsub, hh_eq]
    nth_rw 1 [← one_smul ℂ g]
    rw [← sub_smul, ← starRingEnd_apply, Complex.conj_mul']
    push_cast
    rfl
  have horth_gv : ⟪g, v⟫_ℂ = 0 := by
    change ⟪g, forwardShift h - (star w) • h⟫_ℂ = 0
    rw [inner_sub_right, inner_smul_right, ← adjoint_inner_left, adjoint_forwardShift, hSstar_g,
      inner_smul_left, starRingEnd_apply, sub_self]
  have hnorm_v : ‖v‖ = ‖g‖ := by
    have hinner_eq : ⟪v, v⟫_ℂ = ⟪g, g⟫_ℂ := by
      rw [← hh_eq]
      change ⟪forwardShift h - (star w) • h, forwardShift h - (star w) • h⟫_ℂ =
        ⟪h - w • forwardShift h, h - w • forwardShift h⟫_ℂ
      have hSS : ⟪forwardShift h, forwardShift h⟫_ℂ = ⟪h, h⟫_ℂ := by
        rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, norm_forwardShift_apply]
      simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
        starRingEnd_apply, star_star, hSS]
      ring
    have hre : ‖v‖ ^ 2 = ‖g‖ ^ 2 := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ), hinner_eq]
    nlinarith [norm_nonneg v, norm_nonneg g]
  let e_w : ComplexL2 := ((‖g‖⁻¹ : ℝ) : ℂ) • g
  have he_w_norm : ‖e_w‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hg_pos.le),
      inv_mul_cancel₀ hg_pos.ne']
  have hker_ew : LinearMap.ker ((backwardShift - w • (1 : ComplexL2 →L[ℂ] ComplexL2)) :
      ComplexL2 →ₗ[ℂ] ComplexL2) = ℂ ∙ e_w := by
    rw [ker_backwardShift_sub_smul hw']
    refine le_antisymm ?_ ?_
    · rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_span_singleton]
      refine ⟨(‖g‖ : ℂ), ?_⟩
      dsimp only [e_w]
      rw [smul_smul]
      have hne : (‖g‖ : ℂ) ≠ 0 := by exact_mod_cast hg_pos.ne'
      push_cast
      rw [mul_inv_cancel₀ hne, one_smul]
    · rw [Submodule.span_singleton_le_iff_mem]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self g)
  let r_w : ComplexL2 := (((1 - ‖w‖ ^ 2)⁻¹ * ‖g‖⁻¹ : ℝ) : ℂ) • v
  let A : ComplexL2 →L[ℂ] ComplexL2 := backwardShift - w • (1 : ComplexL2 →L[ℂ] ComplexL2)
  have hAr : A r_w = e_w := by
    dsimp only [r_w, e_w]
    rw [map_smul, hAv, smul_smul]
    congr 1
    have hne : (1 - (‖w‖ : ℂ) ^ 2) ≠ 0 := by exact_mod_cast h1_pos.ne'
    push_cast
    rw [mul_right_comm, inv_mul_cancel₀ hne, one_mul]
  have hr_orth : r_w ∈ (LinearMap.ker (A : ComplexL2 →ₗ[ℂ] ComplexL2))ᗮ := by
    have hK : LinearMap.ker (A : ComplexL2 →ₗ[ℂ] ComplexL2) = ℂ ∙ e_w := hker_ew
    rw [hK, Submodule.mem_orthogonal_singleton_iff_inner_right]
    dsimp only [r_w, e_w]
    rw [inner_smul_left, inner_smul_right, horth_gv, mul_zero, mul_zero]
  have hstd : IsStandardRightInverse A (canonicalRightInverse A) :=
    (isStandardRightInverse_iff_eq_canonicalRightInverse
      (isCowenDouglas_backwardShift.range_sub_smul_eq_top hw)).mpr rfl
  have hRe_eq : canonicalRightInverse A e_w = r_w := by
    have hdiff_ker : canonicalRightInverse A e_w - r_w ∈
        LinearMap.ker (A : ComplexL2 →ₗ[ℂ] ComplexL2) := by
      rw [LinearMap.mem_ker]
      have h1 : A (canonicalRightInverse A e_w) = e_w := by
        simpa [comp_apply] using DFunLike.congr_fun (isStandardRightInverse_iff.mp hstd).1 e_w
      change A (canonicalRightInverse A e_w - r_w) = 0
      rw [map_sub, h1, hAr, sub_self]
    have hdiff_orth : canonicalRightInverse A e_w - r_w ∈
        (LinearMap.ker (A : ComplexL2 →ₗ[ℂ] ComplexL2))ᗮ :=
      Submodule.sub_mem _ ((isStandardRightInverse_iff.mp hstd).2 e_w) hr_orth
    exact sub_eq_zero.mp <| inner_self_eq_zero.mp <|
      (Submodule.mem_orthogonal _ _).mp hdiff_orth _ hdiff_ker
  have hr_norm : ‖r_w‖ = (1 - ‖w‖ ^ 2)⁻¹ := by
    dsimp only [r_w]
    rw [norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr h1_pos.le) (inv_nonneg.mpr hg_pos.le)),
      hnorm_v, mul_assoc, inv_mul_cancel₀ hg_pos.ne', mul_one]
  rw [IsCowenDouglas.cowenDouglasScalarCurvature_eq_neg_norm_rightInverse_sq he_w_norm hker_ew,
    hRe_eq, hr_norm, inv_pow]

/-- The scaled backward shift `(2 : ℂ) • backwardShift` also belongs to `B_1(Metric.ball 0 1)`. -/
theorem isCowenDouglas_double_backwardShift :
    IsCowenDouglas 1 (Metric.ball 0 1) ((2 : ℂ) • backwardShift) := by
  set T : ComplexL2 →L[ℂ] ComplexL2 := (2 : ℂ) • backwardShift
  have hfactor (z : ℂ) : T - z • (1 : ComplexL2 →L[ℂ] ComplexL2) =
      (2 : ℂ) • (backwardShift - (z / 2) • (1 : ComplexL2 →L[ℂ] ComplexL2)) := by
    ext x
    simp only [T, sub_apply, smul_apply, one_apply_eq_self, smul_sub, smul_smul]
    rw [show (2 : ℂ) * (z / 2) = z by ring]
  have hker_eq (z : ℂ) :
      LinearMap.ker ((T - z • (1 : ComplexL2 →L[ℂ] ComplexL2)) : ComplexL2 →ₗ[ℂ] ComplexL2) =
        LinearMap.ker ((backwardShift - (z / 2) • (1 : ComplexL2 →L[ℂ] ComplexL2)) :
          ComplexL2 →ₗ[ℂ] ComplexL2) := by
    ext x
    simp only [LinearMap.mem_ker]
    change (T - z • (1 : ComplexL2 →L[ℂ] ComplexL2)) x = 0 ↔
      (backwardShift - (z / 2) • (1 : ComplexL2 →L[ℂ] ComplexL2)) x = 0
    rw [hfactor, smul_apply, smul_eq_zero]
    exact or_iff_right (by norm_num)
  have hT_ball2 : IsCowenDouglas 1 (Metric.ball 0 2) T := by
    have hhalf2 {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 2) : z / 2 ∈ Metric.ball (0 : ℂ) 1 := by
      rw [Metric.mem_ball, dist_zero_right] at hz ⊢
      rw [norm_div, Complex.norm_ofNat]
      linarith
    refine isCowenDouglas_iff.mpr ⟨?_, ?_, ?_, ?_⟩
    · intro z hz
      rw [spectrum.mem_iff]
      rintro ⟨u, hu⟩
      have hmem := isCowenDouglas_backwardShift.subset_spectrum (hhalf2 hz)
      rw [spectrum.mem_iff] at hmem
      refine hmem ?_
      have heq : Algebra.algebraMap ℂ (ComplexL2 →L[ℂ] ComplexL2) (z / 2) - backwardShift =
          (2 : ℂ)⁻¹ • (Algebra.algebraMap ℂ (ComplexL2 →L[ℂ] ComplexL2) z - T) := by
        ext x
        simp only [T, Algebra.algebraMap_eq_smul_one, sub_apply, smul_apply, one_apply_eq_self,
          smul_sub, smul_smul]
        have h1 : (2 : ℂ)⁻¹ * z = z / 2 := by ring
        have h2 : (2 : ℂ)⁻¹ * 2 = 1 := by norm_num
        rw [h1, h2, one_smul]
      rw [heq, ← hu]
      refine ⟨⟨(2 : ℂ)⁻¹ • ↑u, (2 : ℂ) • ↑u⁻¹, ?_, ?_⟩, rfl⟩
      · rw [smul_mul_smul_comm, inv_mul_cancel₀ (by norm_num), one_smul, u.mul_inv]
      · rw [smul_mul_smul_comm, mul_inv_cancel₀ (by norm_num), one_smul, u.inv_mul]
    · intro z hz
      rw [LinearMap.range_eq_top]
      intro y
      obtain ⟨x, hx⟩ := isCowenDouglas_backwardShift.surjective_sub_smul (hhalf2 hz) ((2 : ℂ)⁻¹ • y)
      refine ⟨x, ?_⟩
      change (T - z • (1 : ComplexL2 →L[ℂ] ComplexL2)) x = y
      rw [hfactor, smul_apply, hx, smul_smul]
      norm_num
    · have hsup : (⨆ z ∈ Metric.ball (0 : ℂ) 2,
          LinearMap.ker ((T - z • (1 : ComplexL2 →L[ℂ] ComplexL2)) : ComplexL2 →ₗ[ℂ] ComplexL2)) =
          ⨆ w ∈ Metric.ball (0 : ℂ) 1,
            LinearMap.ker ((backwardShift - w • (1 : ComplexL2 →L[ℂ] ComplexL2)) :
              ComplexL2 →ₗ[ℂ] ComplexL2) := by
        refine le_antisymm ?_ ?_
        · refine iSup_le fun z ↦ iSup_le fun hz ↦ ?_
          rw [hker_eq]
          exact le_iSup₂_of_le (z / 2) (hhalf2 hz) le_rfl
        · refine iSup_le fun w ↦ iSup_le fun hw ↦ ?_
          have h2w : 2 * w ∈ Metric.ball (0 : ℂ) 2 := by
            rw [Metric.mem_ball, dist_zero_right] at hw ⊢
            rw [norm_mul, Complex.norm_ofNat]
            linarith
          have hdiv : (2 * w) / 2 = w := by ring
          refine le_iSup₂_of_le (2 * w) h2w ?_
          rw [hker_eq, hdiv]
      rw [hsup]
      exact isCowenDouglas_backwardShift.topologicalClosure_iSup_ker_eq_top
    · intro z hz
      rw [hker_eq]
      exact isCowenDouglas_backwardShift.rank_ker_eq (hhalf2 hz)
  exact IsCowenDouglas.mono_of_isPreconnected hT_ball2 Metric.isOpen_ball
    (convex_ball 0 2).isPreconnected (Metric.ball_subset_ball (by norm_num)) Metric.isOpen_ball
    (Metric.nonempty_ball.mpr zero_lt_one)

/-- Negative classification witness: `backwardShift` and `(2 : ℂ) • backwardShift` both belong to
`B_1(Metric.ball 0 1)` on `ℓ²(ℕ, ℂ)` yet are not unitarily equivalent because their scalar Chern
curvatures at `0` are `-1` and `-1 / 4`. -/
theorem not_unitary_equiv_backwardShift_two_smul :
    ¬ ∃ U : lp (fun _ : ℕ ↦ ℂ) 2 ≃ₗᵢ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2,
      (U : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) ∘L backwardShift ∘L
        (U.symm : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) =
        (2 : ℂ) • backwardShift := by
  rintro ⟨U, hU⟩
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := Metric.mem_ball_self zero_lt_one
  have hc1 : backwardShift.cowenDouglasScalarCurvature 0 = -1 := by
    rw [cowenDouglasScalarCurvature_backwardShift h0]
    norm_num
  have hcurv_eq : ((2 : ℂ) • backwardShift).cowenDouglasScalarCurvature 0 =
      backwardShift.cowenDouglasScalarCurvature 0 := by
    rw [← hU]
    exact cowenDouglasScalarCurvature_unitary_conj U backwardShift 0
  let e₀ : ComplexL2 := lp.single 2 0 (1 : ℂ)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hker2 : LinearMap.ker
      ((((2 : ℂ) • backwardShift) - (0 : ℂ) • (1 : ComplexL2 →L[ℂ] ComplexL2)) :
        ComplexL2 →ₗ[ℂ] ComplexL2) = ℂ ∙ e₀ := by
    have hker1 := ker_backwardShift_sub_smul (w := 0) (by norm_num)
    have hsz : szegoVec (w := 0) (by norm_num) = e₀ := by
      ext n
      cases n <;> simp [szegoVec, e₀]
    rw [hsz] at hker1
    ext x
    simp only [LinearMap.mem_ker, zero_smul, sub_zero] at hker1 ⊢
    change ((2 : ℂ) • backwardShift) x = 0 ↔ _
    rw [smul_apply, smul_eq_zero, or_iff_right (by norm_num)]
    exact Iff.trans (Iff.rfl) (LinearMap.mem_ker.symm.trans (by rw [hker1]))
  let A : ComplexL2 →L[ℂ] ComplexL2 :=
    (2 : ℂ) • backwardShift - (0 : ℂ) • (1 : ComplexL2 →L[ℂ] ComplexL2)
  let r₀ : ComplexL2 := (2 : ℂ)⁻¹ • forwardShift e₀
  have hstd : IsStandardRightInverse A (canonicalRightInverse A) :=
    (isStandardRightInverse_iff_eq_canonicalRightInverse
      (isCowenDouglas_double_backwardShift.range_sub_smul_eq_top h0)).mpr rfl
  have hAr₀ : A r₀ = e₀ := by
    change ((2 : ℂ) • backwardShift - (0 : ℂ) • 1) ((2 : ℂ)⁻¹ • forwardShift e₀) = e₀
    have hSF : backwardShift (forwardShift e₀) = e₀ := by
      ext n; simp [backwardShift_apply, forwardShift_apply_succ]
    simp [smul_apply, hSF, smul_smul]
  have hr₀_orth : r₀ ∈ (LinearMap.ker (A : ComplexL2 →ₗ[ℂ] ComplexL2))ᗮ := by
    have hK : LinearMap.ker (A : ComplexL2 →ₗ[ℂ] ComplexL2) = ℂ ∙ e₀ := hker2
    rw [hK, Submodule.mem_orthogonal_singleton_iff_inner_right]
    have hsum : Summable (fun n : ℕ ↦ ⟪e₀ n, (forwardShift e₀) n⟫_ℂ) :=
      (lp.hasSum_inner e₀ (forwardShift e₀)).summable
    have hinner0 : ⟪e₀, forwardShift e₀⟫_ℂ = 0 := by
      rw [lp.inner_eq_tsum, hsum.tsum_eq_zero_add]
      have htail : ∑' n : ℕ, ⟪e₀ (n + 1), (forwardShift e₀) (n + 1)⟫_ℂ = 0 := by
        have h0 (n : ℕ) : ⟪e₀ (n + 1), (forwardShift e₀) (n + 1)⟫_ℂ = 0 := by
          simp [e₀, lp.single_apply]
        simp_rw [h0]
        exact tsum_zero
      rw [htail, add_zero]
      simp [forwardShift_apply_zero]
    rw [inner_smul_right, hinner0, mul_zero]
  have hRe₀ : canonicalRightInverse A e₀ = r₀ := by
    have hdk : canonicalRightInverse A e₀ - r₀ ∈ LinearMap.ker (A : ComplexL2 →ₗ[ℂ] ComplexL2) := by
      rw [LinearMap.mem_ker]
      have h1 : A (canonicalRightInverse A e₀) = e₀ := by
        simpa [comp_apply] using DFunLike.congr_fun (isStandardRightInverse_iff.mp hstd).1 e₀
      change A (canonicalRightInverse A e₀ - r₀) = 0
      rw [map_sub, h1, hAr₀, sub_self]
    have hdo : canonicalRightInverse A e₀ - r₀ ∈
        (LinearMap.ker (A : ComplexL2 →ₗ[ℂ] ComplexL2))ᗮ :=
      Submodule.sub_mem _ ((isStandardRightInverse_iff.mp hstd).2 e₀) hr₀_orth
    exact sub_eq_zero.mp <| inner_self_eq_zero.mp <|
      (Submodule.mem_orthogonal _ _).mp hdo _ hdk
  have hc2 : ((2 : ℂ) • backwardShift).cowenDouglasScalarCurvature 0 = -(1 / 4 : ℝ) := by
    rw [IsCowenDouglas.cowenDouglasScalarCurvature_eq_neg_norm_rightInverse_sq he₀ hker2]
    change -‖canonicalRightInverse A e₀‖ ^ 2 = -(1 / 4 : ℝ)
    rw [hRe₀]
    dsimp only [r₀]
    rw [norm_smul, norm_forwardShift_apply, he₀, mul_one, norm_inv, Complex.norm_ofNat]
    norm_num
  linarith

end ShiftWitnesses

end ContinuousLinearMap
