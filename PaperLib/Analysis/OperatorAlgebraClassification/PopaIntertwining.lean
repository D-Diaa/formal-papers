module

public import PaperLib.Analysis.OperatorAlgebraClassification.IntertwiningVector

import Mathlib.Analysis.InnerProductSpace.ProdL2
import TauCeti.Analysis.InnerProductSpace.Polar.Bounded
import TauCeti.Analysis.VonNeumannAlgebra.Bicommutant
import TauCeti.Analysis.VonNeumannAlgebra.Lattice

/-!
# Popa's Intertwining Partial Isometry Theorem

This module completes Popa's intertwining-by-bimodules pipeline from an intertwining vector
`(q₁, θ, ξ)` in `L²(M, τ)` to a nonzero intertwining partial isometry `v ∈ M` conjugating
a nonzero corner of a MASA `A` onto a nonzero corner of a MASA `B`:

1. Taking the orthogonal projection onto the closed graph
   `cl { (R(ι q₁ x) ξ, L(ι q₁ x) Ω) | x ∈ M } ⊆ L²(M, τ) ⊕ L²(M, τ)`, extracting its off-diagonal
   block `a₁₂ ∈ M`, and passing to its polar factor `w ∈ M`.
2. Applying `exists_partialIsometry_from_abelian_to_masa` in `θ(A)' ∩ M` to compress `w` to a
   nonzero partial isometry `v ∈ M` with `v* v ∈ A`, `v v* ∈ B`, `v A v* ⊆ B`, and `v* B v ⊆ A`.

## Main declarations

- `VonNeumannAlgebra.exists_intertwining_partialIsometry_of_popaIntertwinesIn`: extracts a nonzero
  partial isometry `v ∈ M` intertwining nonzero corners of two MASAs `A, B ≤ M` whenever
  `PopaIntertwinesIn hAM hBM τ E` holds in a Type $\mathrm{II}_1$ factor `M`.
-/

@[expose] public section

open Filter Topology TauCeti
open scoped InnerProductSpace ComplexOrder NNReal ENNReal

namespace VonNeumannAlgebra

section IntertwiningPartialIsometry

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Helper turning an intertwining vector `(q₁, θ, ξ)` in a standard representation `ρ` into a
nonzero intertwining partial isometry `v ∈ M` between MASAs `A` and `B`. -/
private theorem exists_intertwining_partialIsometry_of_vector
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {M A B : VonNeumannAlgebra H}
    {τ : M →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState) (hfaith : τ.IsFaithful)
    (huw : IsUltraweakNormLimit τ) (ρ : StandardRep M τ K)
    {hAM : A ≤ M} {hBM : B ≤ M}
    (hA : IsMaximalAbelianSubalgebra M A) (hB : IsMaximalAbelianSubalgebra M B)
    {q₁ : B} (hq₁ : IsStarProjection q₁) (θ : A →⋆ₙₐ[ℂ] B) (hθ1 : θ 1 = q₁)
    {ξ : K} (hξ_ne : ξ ≠ 0) (hξ_q₁ : ρ.R (inclusion hBM q₁) ξ = ξ)
    (hξ_int : ∀ a : A, ρ.L (inclusion hAM a) ξ = ρ.R (inclusion hBM (θ a)) ξ) :
    ∃ v : M, IsPartialIsometry v ∧ v ≠ 0 ∧
      (star v * v).1 ∈ A ∧ (v * star v).1 ∈ B ∧
      (∀ x ∈ A, v.1 * x * star v.1 ∈ B) ∧
      (∀ y ∈ B, star v.1 * y * v.1 ∈ A) := by
  let K2 := WithLp 2 (K × K)
  let φ : M →ₗ[ℂ] K2 :=
    { toFun := fun x ↦ WithLp.toLp 2 (ρ.R (inclusion hBM q₁ * x) ξ, ρ.L (inclusion hBM q₁ * x) ρ.Ω)
      map_add' := fun x₁ x₂ ↦ by
        apply WithLp.ofLp_injective
        apply Prod.ext
        · change ρ.R (inclusion hBM q₁ * (x₁ + x₂)) ξ =
            ρ.R (inclusion hBM q₁ * x₁) ξ + ρ.R (inclusion hBM q₁ * x₂) ξ
          rw [mul_add, ρ.R_add, add_apply]
        · change ρ.L (inclusion hBM q₁ * (x₁ + x₂)) ρ.Ω =
            ρ.L (inclusion hBM q₁ * x₁) ρ.Ω + ρ.L (inclusion hBM q₁ * x₂) ρ.Ω
          rw [mul_add, map_add, add_apply]
      map_smul' := fun c x ↦ by
        apply WithLp.ofLp_injective
        apply Prod.ext
        · change ρ.R (inclusion hBM q₁ * (c • x)) ξ = c • ρ.R (inclusion hBM q₁ * x) ξ
          rw [mul_smul_comm, ρ.R_smul, smul_apply]
        · change ρ.L (inclusion hBM q₁ * (c • x)) ρ.Ω = c • ρ.L (inclusion hBM q₁ * x) ρ.Ω
          rw [mul_smul_comm, map_smul, smul_apply] }
  let G : Submodule ℂ K2 := (LinearMap.range φ).topologicalClosure
  have hG_closed : IsClosed (G : Set K2) := Submodule.isClosed_topologicalClosure _
  have _ : CompleteSpace G := hG_closed.completeSpace_coe
  -- Closed-graph property: `(η, 0) ∈ G → η = 0`.
  have hgraph : ∀ η : K, WithLp.toLp 2 (η, (0 : K)) ∈ G → η = 0 := fun η hη ↦ by
    have hinner0 : ∀ y : M, ⟪ρ.L y ρ.Ω, η⟫_ℂ = 0 := fun y ↦ by
      have hG_mem : WithLp.toLp 2 (η, (0 : K)) ∈ closure (LinearMap.range φ : Set K2) := hη
      have hf_eq : ∀ x : M, ⟪ρ.L y ρ.Ω, ρ.R (inclusion hBM q₁ * x) ξ⟫_ℂ =
          ⟪ρ.J (ρ.L (inclusion hBM q₁ * x) ρ.Ω), ρ.L (star y) ξ⟫_ℂ := fun x ↦ by
        calc ⟪ρ.L y ρ.Ω, ρ.R (inclusion hBM q₁ * x) ξ⟫_ℂ
            = ⟪ρ.R (star (inclusion hBM q₁ * x)) (ρ.L y ρ.Ω), ξ⟫_ℂ := by
              rw [ρ.R_star hτ, ContinuousLinearMap.star_eq_adjoint,
                ContinuousLinearMap.adjoint_inner_left]
          _ = ⟪ρ.L (y * star (inclusion hBM q₁ * x)) ρ.Ω, ξ⟫_ℂ := by rw [ρ.R_apply_L]
          _ = ⟪ρ.L y (ρ.L (star (inclusion hBM q₁ * x)) ρ.Ω), ξ⟫_ℂ := by
              rw [map_mul, mul_apply_eq_comp]
          _ = ⟪ρ.L (star (inclusion hBM q₁ * x)) ρ.Ω, ρ.L (star y) ξ⟫_ℂ := by
              rw [map_star ρ.L y, ContinuousLinearMap.star_eq_adjoint,
                ContinuousLinearMap.adjoint_inner_right]
          _ = ⟪ρ.J (ρ.L (inclusion hBM q₁ * x) ρ.Ω), ρ.L (star y) ξ⟫_ℂ := by rw [ρ.J_apply_L]
      let pEquiv := WithLp.prodContinuousLinearEquiv 2 ℂ K K
      have hcont1 : Continuous (fun w : K2 ↦ ⟪ρ.L y ρ.Ω, (pEquiv w).1⟫_ℂ) :=
        continuous_const.inner (continuous_fst.comp pEquiv.continuous)
      have hcont2 : Continuous (fun w : K2 ↦ ⟪ρ.J (pEquiv w).2, ρ.L (star y) ξ⟫_ℂ) :=
        (ρ.J.continuous.comp (continuous_snd.comp pEquiv.continuous)).inner continuous_const
      have hclosed_eq : IsClosed {w : K2 |
          ⟪ρ.L y ρ.Ω, (pEquiv w).1⟫_ℂ = ⟪ρ.J (pEquiv w).2, ρ.L (star y) ξ⟫_ℂ} :=
        isClosed_eq hcont1 hcont2
      have hsub_eq : (LinearMap.range φ : Set K2) ⊆
          {w : K2 | ⟪ρ.L y ρ.Ω, (pEquiv w).1⟫_ℂ = ⟪ρ.J (pEquiv w).2, ρ.L (star y) ξ⟫_ℂ} := by
        rintro _ ⟨x, rfl⟩; exact hf_eq x
      have hη_eq := closure_minimal hsub_eq hclosed_eq hG_mem
      change ⟪ρ.L y ρ.Ω, η⟫_ℂ = ⟪ρ.J 0, ρ.L (star y) ξ⟫_ℂ at hη_eq
      rwa [map_zero, inner_zero_left] at hη_eq
    have hall : ∀ ζ : K, ⟪ζ, η⟫_ℂ = 0 := fun ζ ↦
      ρ.denseRange.induction (by rintro _ ⟨y, rfl⟩; exact hinner0 y)
        (isClosed_eq (continuous_id.inner continuous_const) continuous_const) ζ
    exact inner_self_eq_zero.mp (hall η)
  -- Block operators on `K2`.
  let pEquiv := WithLp.prodContinuousLinearEquiv 2 ℂ K K
  let π₁ : K2 →L[ℂ] K := (ContinuousLinearMap.fst ℂ K K).comp pEquiv.toContinuousLinearMap
  let π₂ : K2 →L[ℂ] K := (ContinuousLinearMap.snd ℂ K K).comp pEquiv.toContinuousLinearMap
  let i₁ : K →L[ℂ] K2 := pEquiv.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℂ K K)
  let i₂ : K →L[ℂ] K2 := pEquiv.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℂ K K)
  let diagOp (S₁ S₂ : K →L[ℂ] K) : K2 →L[ℂ] K2 :=
    pEquiv.symm.toContinuousLinearMap.comp ((S₁.prodMap S₂).comp pEquiv.toContinuousLinearMap)
  have hdiag_apply (S₁ S₂ : K →L[ℂ] K) (u v : K) :
      diagOp S₁ S₂ (WithLp.toLp 2 (u, v)) = WithLp.toLp 2 (S₁ u, S₂ v) := rfl
  have hdiag_star (S₁ S₂ : K →L[ℂ] K) : star (diagOp S₁ S₂) = diagOp (star S₁) (star S₂) := by
    apply ContinuousLinearMap.ext; intro w
    refine ext_inner_right ℂ fun z ↦ ?_
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left,
      WithLp.prod_inner_apply, WithLp.prod_inner_apply]
    change ⟪(WithLp.ofLp w).1, S₁ (WithLp.ofLp z).1⟫_ℂ +
        ⟪(WithLp.ofLp w).2, S₂ (WithLp.ofLp z).2⟫_ℂ =
      ⟪(star S₁) (WithLp.ofLp w).1, (WithLp.ofLp z).1⟫_ℂ +
        ⟪(star S₂) (WithLp.ofLp w).2, (WithLp.ofLp z).2⟫_ℂ
    simp only [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
  let PG : K2 →L[ℂ] K2 := G.starProjection
  let P₀₁ : K →L[ℂ] K := π₁.comp (PG.comp i₂)
  -- `diagOp (R z) (R z)` preserves `G` for all `z : M`.
  have hR_inv : ∀ z : M, ∀ w ∈ G, diagOp (ρ.R z) (ρ.R z) w ∈ G := fun z w hw ↦ by
    have hsub : (LinearMap.range φ : Set K2) ⊆ {v : K2 | diagOp (ρ.R z) (ρ.R z) v ∈ G} := by
      rintro _ ⟨x, rfl⟩
      change WithLp.toLp 2 (ρ.R z (ρ.R (inclusion hBM q₁ * x) ξ),
        ρ.R z (ρ.L (inclusion hBM q₁ * x) ρ.Ω)) ∈ G
      have h1 : ρ.R z (ρ.R (inclusion hBM q₁ * x) ξ) =
          ρ.R (inclusion hBM q₁ * (x * z)) ξ := by
        rw [← mul_apply_eq_comp, ← ρ.R_mul, mul_assoc]
      have h2 : ρ.R z (ρ.L (inclusion hBM q₁ * x) ρ.Ω) =
          ρ.L (inclusion hBM q₁ * (x * z)) ρ.Ω := by rw [ρ.R_apply_L, mul_assoc]
      rw [h1, h2]
      exact Submodule.le_topologicalClosure _ ⟨x * z, rfl⟩
    exact closure_minimal hsub (hG_closed.preimage (diagOp (ρ.R z) (ρ.R z)).continuous) hw
  have hP₀₁_comm_R : ∀ z : M, Commute P₀₁ (ρ.R z) := fun z ↦ by
    have hPG_comm : Commute PG (diagOp (ρ.R z) (ρ.R z)) :=
      starProjection_commute_of_invariant (hR_inv z) fun w hw ↦ by
        rw [hdiag_star, ← ρ.R_star hτ]; exact hR_inv (star z) w hw
    rw [Commute, SemiconjBy]; ext v
    have h1 : diagOp (ρ.R z) (ρ.R z) (i₂ v) = i₂ (ρ.R z v) := by
      change WithLp.toLp 2 (ρ.R z 0, ρ.R z v) = WithLp.toLp 2 (0, ρ.R z v)
      rw [map_zero]
    change π₁ (PG (i₂ (ρ.R z v))) = ρ.R z (π₁ (PG (i₂ v)))
    rw [← h1]
    exact congrArg π₁ (DFunLike.congr_fun hPG_comm.eq (i₂ v))
  obtain ⟨a₁₂, ha₁₂_eq⟩ := mem_range_of_commute_rightRep hτ hfaith huw
    ρ.L ρ.J ρ.R ρ.Ω ρ.inner_eq ρ.denseRange ρ.J_apply_L ρ.R_apply hP₀₁_comm_R
  -- `a₁₂ ≠ 0`.
  have ha₁₂_ne : a₁₂ ≠ 0 := fun h0 ↦ hξ_ne <| by
    have hP₀₁_zero : P₀₁ = 0 := by rw [ha₁₂_eq, h0, map_zero]
    have hPG_i₁ : ∀ u : K, PG (i₁ u) = 0 := fun u ↦ by
      have hpi₂ : π₂ (PG (i₁ u)) = 0 := by
        refine ext_inner_left ℂ fun v ↦ ?_
        have h1 : ⟪i₂ v, PG (i₁ u)⟫_ℂ = ⟪v, π₂ (PG (i₁ u))⟫_ℂ := by
          rw [WithLp.prod_inner_apply]
          change ⟪(0 : K), _⟫_ℂ + ⟪v, π₂ (PG (i₁ u))⟫_ℂ = _
          rw [inner_zero_left, zero_add]
        rw [← h1]
        have hsa : star PG = PG := (isStarProjection_starProjection (U := G)).isSelfAdjoint.star_eq
        calc ⟪i₂ v, PG (i₁ u)⟫_ℂ
            = ⟪(star PG) (i₂ v), i₁ u⟫_ℂ := by
              rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
          _ = ⟪PG (i₂ v), i₁ u⟫_ℂ := by rw [hsa]
          _ = ⟪π₁ (PG (i₂ v)), u⟫_ℂ + ⟪π₂ (PG (i₂ v)), 0⟫_ℂ := WithLp.prod_inner_apply _ _
          _ = 0 := by
              have h0v : π₁ (PG (i₂ v)) = 0 := DFunLike.congr_fun hP₀₁_zero v
              rw [h0v, inner_zero_left, inner_zero_right, add_zero]
          _ = ⟪v, 0⟫_ℂ := (inner_zero_right v).symm
      have hmemG : WithLp.toLp 2 (π₁ (PG (i₁ u)), (0 : K)) ∈ G := by
        have hEq : WithLp.toLp 2 (π₁ (PG (i₁ u)), (0 : K)) = PG (i₁ u) :=
          WithLp.ofLp_injective 2 (Prod.ext rfl hpi₂.symm)
        rw [hEq]; exact Submodule.starProjection_apply_mem G (i₁ u)
      have hpi₁ : π₁ (PG (i₁ u)) = 0 := hgraph _ hmemG
      exact WithLp.ofLp_injective 2 (Prod.ext hpi₁ hpi₂)
    have hφ1_mem : WithLp.toLp 2 (ξ, ρ.L (inclusion hBM q₁) ρ.Ω) ∈ G := by
      have h1 : φ 1 = WithLp.toLp 2 (ξ, ρ.L (inclusion hBM q₁) ρ.Ω) := by
        dsimp [φ]; rw [mul_one, hξ_q₁]
      rw [← h1]; exact Submodule.le_topologicalClosure _ ⟨1, rfl⟩
    have hinner : ⟪i₁ ξ, WithLp.toLp 2 (ξ, ρ.L (inclusion hBM q₁) ρ.Ω)⟫_ℂ = 0 := by
      have hsa : star PG = PG := (isStarProjection_starProjection (U := G)).isSelfAdjoint.star_eq
      calc ⟪i₁ ξ, WithLp.toLp 2 (ξ, ρ.L (inclusion hBM q₁) ρ.Ω)⟫_ℂ
          = ⟪i₁ ξ, PG (WithLp.toLp 2 (ξ, ρ.L (inclusion hBM q₁) ρ.Ω))⟫_ℂ := by
            rw [Submodule.starProjection_eq_self_iff.mpr hφ1_mem]
        _ = ⟪(star PG) (i₁ ξ), WithLp.toLp 2 (ξ, ρ.L (inclusion hBM q₁) ρ.Ω)⟫_ℂ := by
            rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
        _ = ⟪PG (i₁ ξ), WithLp.toLp 2 (ξ, ρ.L (inclusion hBM q₁) ρ.Ω)⟫_ℂ := by rw [hsa]
        _ = 0 := by rw [hPG_i₁ ξ, inner_zero_left]
    rw [WithLp.prod_inner_apply] at hinner
    change ⟪ξ, ξ⟫_ℂ + ⟪(0 : K), ρ.L (inclusion hBM q₁) ρ.Ω⟫_ℂ = 0 at hinner
    rw [inner_zero_left, add_zero, inner_self_eq_zero] at hinner
    exact hinner
  -- `diagOp (L (ι a)) (L (ι (θ a)))` preserves `G` for all `a : A`.
  have hL_inv : ∀ a : A, ∀ w ∈ G,
      diagOp (ρ.L (inclusion hAM a)) (ρ.L (inclusion hBM (θ a))) w ∈ G := fun a w hw ↦ by
    have hq₁_θ : inclusion hBM (θ a) * inclusion hBM q₁ = inclusion hBM q₁ * inclusion hBM (θ a) :=
      Subtype.ext (hB.isAbelian.comm (θ a).2 q₁.2)
    have hsub : (LinearMap.range φ : Set K2) ⊆
        {v : K2 | diagOp (ρ.L (inclusion hAM a)) (ρ.L (inclusion hBM (θ a))) v ∈ G} := by
      rintro _ ⟨x, rfl⟩
      change WithLp.toLp 2 (ρ.L (inclusion hAM a) (ρ.R (inclusion hBM q₁ * x) ξ),
        ρ.L (inclusion hBM (θ a)) (ρ.L (inclusion hBM q₁ * x) ρ.Ω)) ∈ G
      have h1 : ρ.L (inclusion hAM a) (ρ.R (inclusion hBM q₁ * x) ξ) =
          ρ.R (inclusion hBM q₁ * (inclusion hBM (θ a) * x)) ξ := by
        have hcomm := DFunLike.congr_fun
          (ρ.commute_L_R (inclusion hAM a) (inclusion hBM q₁ * x)).eq ξ
        rw [mul_apply_eq_comp, mul_apply_eq_comp] at hcomm
        rw [hcomm, hξ_int a, ← mul_apply_eq_comp, ← ρ.R_mul, ← mul_assoc, hq₁_θ, mul_assoc]
      have h2 : ρ.L (inclusion hBM (θ a)) (ρ.L (inclusion hBM q₁ * x) ρ.Ω) =
          ρ.L (inclusion hBM q₁ * (inclusion hBM (θ a) * x)) ρ.Ω := by
        rw [← mul_apply_eq_comp, ← map_mul, ← mul_assoc, hq₁_θ, mul_assoc]
      rw [h1, h2]
      exact Submodule.le_topologicalClosure _ ⟨inclusion hBM (θ a) * x, rfl⟩
    exact closure_minimal hsub
      (hG_closed.preimage
        (diagOp (ρ.L (inclusion hAM a)) (ρ.L (inclusion hBM (θ a)))).continuous) hw
  have ha₁₂_int : ∀ a : A, inclusion hAM a * a₁₂ = a₁₂ * inclusion hBM (θ a) := fun a ↦ by
    have hPG_comm : Commute PG (diagOp (ρ.L (inclusion hAM a)) (ρ.L (inclusion hBM (θ a)))) :=
      starProjection_commute_of_invariant (hL_inv a) fun w hw ↦ by
        rw [hdiag_star, ← map_star, ← map_star, ← map_star, ← map_star, ← map_star]
        exact hL_inv (star a) w hw
    apply ρ.L_apply_Ω_injective hfaith
    dsimp only
    rw [map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, ← ha₁₂_eq]
    have h1 : diagOp (ρ.L (inclusion hAM a)) (ρ.L (inclusion hBM (θ a))) (i₂ ρ.Ω) =
        i₂ (ρ.L (inclusion hBM (θ a)) ρ.Ω) := by
      change WithLp.toLp 2 (ρ.L (inclusion hAM a) 0, ρ.L (inclusion hBM (θ a)) ρ.Ω) =
        WithLp.toLp 2 (0, ρ.L (inclusion hBM (θ a)) ρ.Ω)
      rw [map_zero]
    change ρ.L (inclusion hAM a) (π₁ (PG (i₂ ρ.Ω))) =
      π₁ (PG (i₂ (ρ.L (inclusion hBM (θ a)) ρ.Ω)))
    rw [← h1]
    exact (congrArg π₁ (DFunLike.congr_fun hPG_comm.eq (i₂ ρ.Ω))).symm
  -- Polar factor `w ∈ M`.
  let w : M := ⟨a₁₂.1.polarFactor, M.polarFactor_mem a₁₂.2⟩
  obtain ⟨hw_pi, hw_ne_imp, _, hw_int⟩ :
      IsPartialIsometry w ∧ (a₁₂ ≠ 0 → w ≠ 0) ∧ w * inclusion hBM q₁ = w ∧
        ∀ a : A, inclusion hAM a * w = w * inclusion hBM (θ a) :=
    polarFactor_intertwine hq₁ θ hθ1 ha₁₂_int
  have hw_ne : w ≠ 0 := hw_ne_imp ha₁₂_ne
  have hw_star_int : ∀ a : A, star w * inclusion hAM a = inclusion hBM (θ a) * star w := fun a ↦ by
    have h := congrArg star (hw_int (star a))
    simpa [star_mul, map_star] using h
  -- Relative commutant `N_big = θ(A)' ∩ M`, MASA `B ≤ N_big`, abelian `q₀ = w* w ∈ N_big`.
  let S_θ : Set (H →L[ℂ] H) := Set.range fun a : A ↦ (inclusion hBM (θ a) : H →L[ℂ] H)
  let Q_θ : VonNeumannAlgebra H := adjoin S_θ
  have hQ_θ_le_B : Q_θ ≤ B := adjoin_le_iff.mpr <| by rintro _ ⟨a, rfl⟩; exact (θ a).2
  let N_big : VonNeumannAlgebra H := relCommutant M Q_θ
  have hN_big_le : N_big ≤ M := fun _ hx ↦ (mem_relCommutant_iff.mp hx).1
  have hB_le_N_big : B ≤ N_big := fun b hb ↦ mem_relCommutant_iff.mpr ⟨hBM hb,
    commutant_le_commutant hQ_θ_le_B (hB.isAbelian hb)⟩
  have hB_masa_big : IsMaximalAbelianSubalgebra N_big B := by
    refine ⟨hB_le_N_big, ?_⟩
    apply le_antisymm
    · intro x hx
      rw [mem_relCommutant_iff] at hx
      rw [← hB.2, mem_relCommutant_iff]
      exact ⟨hN_big_le hx.1, hx.2⟩
    · intro x hx
      rw [mem_relCommutant_iff]
      exact ⟨hB_le_N_big hx, hB.isAbelian hx⟩
  have hmem_N_big : ∀ x : M, (∀ a : A, inclusion hBM (θ a) * x = x * inclusion hBM (θ a)) →
      x.1 ∈ N_big := fun x hcomm ↦ by
    rw [mem_relCommutant_iff]
    refine ⟨x.2, ?_⟩
    change x.1 ∈ ((adjoin S_θ).commutant : Set (H →L[ℂ] H))
    rw [coe_commutant_adjoin, Set.mem_centralizer_iff]
    rintro y (⟨a, rfl⟩ | hy)
    · exact congrArg Subtype.val (hcomm a)
    · obtain ⟨a, ha⟩ := Set.mem_star.mp hy
      have hy_eq : y = (inclusion hBM (θ (star a))).1 := by
        rw [← star_star y, ← ha, ← StarMemClass.coe_star, ← map_star, ← map_star]
      rw [hy_eq]
      exact congrArg Subtype.val (hcomm (star a))
  have hconj_A : ∀ x : M, x.1 ∈ N_big → (w * x * star w).1 ∈ A := fun x hx ↦ by
    rw [← hA.2, mem_relCommutant_iff]
    refine ⟨(w * x * star w).2, mem_commutant_iff.mpr fun a ha ↦ ?_⟩
    have hcomm_x : (inclusion hBM (θ ⟨a, ha⟩)).1 * x.1 = x.1 * (inclusion hBM (θ ⟨a, ha⟩)).1 :=
      mem_commutant_iff.mp (mem_relCommutant_iff.mp hx).2 _ (subset_adjoin S_θ ⟨⟨a, ha⟩, rfl⟩)
    have hcomm_xM : inclusion hBM (θ ⟨a, ha⟩) * x = x * inclusion hBM (θ ⟨a, ha⟩) :=
      Subtype.ext hcomm_x
    have heq : inclusion hAM ⟨a, ha⟩ * (w * x * star w) =
        (w * x * star w) * inclusion hAM ⟨a, ha⟩ := by
      calc inclusion hAM ⟨a, ha⟩ * (w * x * star w)
          = (inclusion hAM ⟨a, ha⟩ * w) * x * star w := by simp only [mul_assoc]
        _ = w * (inclusion hBM (θ ⟨a, ha⟩) * x) * star w := by
            rw [hw_int ⟨a, ha⟩]; simp only [mul_assoc]
        _ = w * x * (inclusion hBM (θ ⟨a, ha⟩) * star w) := by
            rw [hcomm_xM]; simp only [mul_assoc]
        _ = (w * x * star w) * inclusion hAM ⟨a, ha⟩ := by
            rw [← hw_star_int ⟨a, ha⟩]; simp only [mul_assoc]
    exact congrArg Subtype.val heq
  let q₀_M : M := star w * w
  have hq₀_big_mem : q₀_M.1 ∈ N_big := hmem_N_big q₀_M fun a ↦ by
    dsimp [q₀_M]
    calc inclusion hBM (θ a) * (star w * w)
        = (inclusion hBM (θ a) * star w) * w := (mul_assoc _ _ _).symm
      _ = star w * (inclusion hAM a * w) := by rw [← hw_star_int a, mul_assoc]
      _ = (star w * w) * inclusion hBM (θ a) := by rw [hw_int a, mul_assoc]
  let q₀_big : N_big := ⟨q₀_M.1, hq₀_big_mem⟩
  have hq₀_proj : IsStarProjection q₀_big :=
    ⟨Subtype.ext (congrArg (fun x : M ↦ x.1)
      hw_pi.isStarProjection_star_mul_self.isIdempotentElem.eq),
     Subtype.ext (congrArg (fun x : M ↦ x.1)
      hw_pi.isStarProjection_star_mul_self.isSelfAdjoint.star_eq)⟩
  have hq₀_ab : StarProjection.IsAbelianProjection q₀_big := by
    refine ⟨hq₀_proj, fun x y ↦ Subtype.ext ?_⟩
    let xM : M := ⟨x.1, hN_big_le x.2⟩
    let yM : M := ⟨y.1, hN_big_le y.2⟩
    have hwx : (w * xM * star w).1 ∈ A := hconj_A xM x.2
    have hwy : (w * yM * star w).1 ∈ A := hconj_A yM y.2
    have hcomm_A := hA.isAbelian.comm hwx hwy
    have hprod (z : M) : q₀_M * z * q₀_M = star w * (w * z * star w) * w := by
      dsimp [q₀_M]; simp only [mul_assoc]
    change (q₀_M * xM * q₀_M * (q₀_M * yM * q₀_M)).1 = (q₀_M * yM * q₀_M * (q₀_M * xM * q₀_M)).1
    have hcal : q₀_M * xM * q₀_M * (q₀_M * yM * q₀_M) =
        q₀_M * yM * q₀_M * (q₀_M * xM * q₀_M) := by
      rw [hprod xM, hprod yM]
      have hcomm_M : (w * xM * star w) * (w * yM * star w) =
          (w * yM * star w) * (w * xM * star w) := Subtype.ext hcomm_A
      calc star w * (w * xM * star w) * w * (star w * (w * yM * star w) * w)
          = star w * ((w * xM * star w) * (w * star w) * (w * yM * star w)) * w := by
            simp only [mul_assoc]
        _ = star w * ((w * xM * star w) * (w * yM * star w)) * w := by
            have h1 : (w * xM * star w) * (w * star w) = w * xM * star w := by
              calc (w * xM * star w) * (w * star w)
                  = w * xM * (star w * w * star w) := by simp only [mul_assoc]
                _ = w * xM * star w := by
                    have hs := congrArg star hw_pi.mul_star_mul_self
                    simpa [star_mul, mul_assoc] using congrArg (w * xM * ·) hs
            rw [h1]
        _ = star w * ((w * yM * star w) * (w * xM * star w)) * w := by rw [hcomm_M]
        _ = star w * ((w * yM * star w) * (w * star w) * (w * xM * star w)) * w := by
            have h1 : (w * yM * star w) * (w * star w) = w * yM * star w := by
              calc (w * yM * star w) * (w * star w)
                  = w * yM * (star w * w * star w) := by simp only [mul_assoc]
                _ = w * yM * star w := by
                    have hs := congrArg star hw_pi.mul_star_mul_self
                    simpa [star_mul, mul_assoc] using congrArg (w * yM * ·) hs
            rw [h1]
        _ = star w * (w * yM * star w) * w * (star w * (w * xM * star w) * w) := by
            simp only [mul_assoc]
    exact congrArg Subtype.val hcal
  have hq₀_ne : q₀_big ≠ 0 := fun h0 ↦ hw_ne <|
    star_mul_self_eq_zero.mp (Subtype.ext (congrArg (fun x : N_big ↦ x.1) h0))
  -- Apply `exists_partialIsometry_from_abelian_to_masa` in `N_big`.
  let τ_big := restrictPositiveLinearMap hN_big_le τ
  have hτ_big_tr : ∀ x y : N_big, τ_big (x * y) = τ_big (y * x) :=
    (isTracialState_restrictPositiveLinearMap hN_big_le hτ).map_mul_comm
  have hτ_big_faith : τ_big.IsFaithful := isFaithful_restrictPositiveLinearMap hN_big_le hfaith
  obtain ⟨u, hu_pi, hu_ne, hu_rng_le, hu_src_B⟩ :=
    exists_partialIsometry_from_abelian_to_masa hτ_big_tr hτ_big_faith hq₀_ab hq₀_ne hB_masa_big
  let u_M : M := ⟨u.1, hN_big_le u.2⟩
  have hu_M_pi : IsPartialIsometry u_M := by
    rw [TauCeti.isPartialIsometry_iff]
    exact Subtype.ext (congrArg (fun x : N_big ↦ x.1) hu_pi.mul_star_mul_self)
  have hq₀_u : q₀_M * u_M = u_M := by
    have h1 : q₀_big * (u * star u) = u * star u :=
      hu_rng_le.mul_eq_right hu_pi.isStarProjection_mul_star_self hq₀_proj
    have h2 : q₀_M * (u_M * star u_M) = u_M * star u_M :=
      Subtype.ext (congrArg (fun x : N_big ↦ x.1) h1)
    calc q₀_M * u_M = q₀_M * ((u_M * star u_M) * u_M) := by rw [hu_M_pi.mul_star_mul_self]
      _ = (q₀_M * (u_M * star u_M)) * u_M := (mul_assoc _ _ _).symm
      _ = (u_M * star u_M) * u_M := by rw [h2]
      _ = u_M := hu_M_pi.mul_star_mul_self
  let v : M := star (w * u_M)
  have hv_rng : v * star v = star u_M * u_M := by
    dsimp [v]; rw [star_star, star_mul, mul_assoc, ← mul_assoc (star w) w u_M]
    change star u_M * (q₀_M * u_M) = star u_M * u_M
    rw [hq₀_u]
  have hv_pi : IsPartialIsometry v := by
    have h1 : IsPartialIsometry (w * u_M) :=
      isPartialIsometry_of_star_mul_self_proj <| by
        have hsrc : star (w * u_M) * (w * u_M) = star u_M * u_M := by
          simpa [v, star_star] using hv_rng
        rw [hsrc]
        exact hu_M_pi.isStarProjection_star_mul_self
    rw [TauCeti.isPartialIsometry_iff]
    have hs := congrArg star h1.mul_star_mul_self
    simpa [v, star_mul, mul_assoc] using hs
  have hv_ne : v ≠ 0 := fun h0 ↦ hu_ne <| by
    have h1 : star u_M * u_M = 0 := by rw [← hv_rng, h0, zero_mul]
    exact star_mul_self_eq_zero.mp (Subtype.ext (congrArg (fun x : M ↦ x.1) h1))
  have hv_src_A : (star v * v).1 ∈ A := by
    have heq : star v * v = w * (u_M * star u_M) * star w := by
      dsimp [v]; rw [star_star, star_mul]; simp only [mul_assoc]
    rw [heq]
    exact hconj_A (u_M * star u_M) (mul_mem u.2 (star_mem u.2))
  have hv_rng_B : (v * star v).1 ∈ B := by rw [hv_rng]; exact hu_src_B
  have hv_A_B : ∀ x ∈ A, v.1 * x * star v.1 ∈ B := fun x hx ↦ by
    let a : A := ⟨x, hx⟩
    have hcomm_us : star u_M * inclusion hBM (θ a) = inclusion hBM (θ a) * star u_M := by
      have h := congrArg star (Subtype.ext (mem_commutant_iff.mp
        (mem_relCommutant_iff.mp u.2).2 _ (subset_adjoin S_θ ⟨star a, rfl⟩)) :
        inclusion hBM (θ (star a)) * u_M = u_M * inclusion hBM (θ (star a)))
      simpa [star_mul, map_star] using h
    have hcalc : v * inclusion hAM a * star v = inclusion hBM (θ a) * (star u_M * u_M) := by
      dsimp [v]; rw [star_star, star_mul]
      calc star u_M * star w * inclusion hAM a * (w * u_M)
          = star u_M * (star w * inclusion hAM a) * (w * u_M) := by simp only [mul_assoc]
        _ = (star u_M * inclusion hBM (θ a)) * (q₀_M * u_M) := by
            rw [hw_star_int a]; dsimp [q₀_M]; simp only [mul_assoc]
        _ = inclusion hBM (θ a) * (star u_M * u_M) := by
            rw [hcomm_us, hq₀_u, mul_assoc]
    change (v * inclusion hAM a * star v).1 ∈ B
    rw [hcalc]
    exact mul_mem (θ a).2 hu_src_B
  have hv_B_A : ∀ y ∈ B, star v.1 * y * v.1 ∈ A := fun y hy ↦ by
    let b : B := ⟨y, hy⟩
    have heq : star v * inclusion hBM b * v = w * (u_M * inclusion hBM b * star u_M) * star w := by
      dsimp [v]; rw [star_star, star_mul]; simp only [mul_assoc]
    change (star v * inclusion hBM b * v).1 ∈ A
    rw [heq]
    exact hconj_A (u_M * inclusion hBM b * star u_M)
      (mul_mem (mul_mem u.2 (hB_le_N_big hy)) (star_mem u.2))
  exact ⟨v, hv_pi, hv_ne, hv_src_A, hv_rng_B, hv_A_B, hv_B_A⟩

end IntertwiningPartialIsometry

/-- **Popa's intertwining partial isometry criterion for MASAs:** in a Type $\mathrm{II}_1$ factor
`M` on a complex Hilbert space `H` with faithful tracial state `τ` and trace-preserving
conditional expectation `E : M → B`, if `A, B ≤ M` are MASAs with `PopaIntertwinesIn hAM hBM τ E`,
then there exists a nonzero partial isometry `v ∈ M` with `v* v ∈ A`, `v v* ∈ B`,
`v A v* ⊆ B`, and `v* B v ⊆ A`. -/
theorem exists_intertwining_partialIsometry_of_popaIntertwinesIn.{u}
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M A B : VonNeumannAlgebra H} {D : M → ℝ≥0∞}
    (hTM : StarProjection.IsTypeII1Factor M D)
    {τ : M →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState) (hfaith : τ.IsFaithful)
    {hAM : A ≤ M} {hBM : B ≤ M}
    (E : CStarConditionalExpectation (inclusion hBM))
    (hEτ : ∀ x : M, τ (inclusion hBM (E x)) = τ x)
    (hA : IsMaximalAbelianSubalgebra M A) (hB : IsMaximalAbelianSubalgebra M B)
    (hint : PopaIntertwinesIn hAM hBM τ E) :
    ∃ v : M, IsPartialIsometry v ∧ v ≠ 0 ∧
      (star v * v).1 ∈ A ∧ (v * star v).1 ∈ B ∧
      (∀ x ∈ A, v.1 * x * star v.1 ∈ B) ∧
      (∀ y ∈ B, star v.1 * y * v.1 ∈ A) := by
  have huw : IsUltraweakNormLimit τ := isUltraweakNormLimit_of_isTypeII1Factor hTM hτ hfaith
  obtain ⟨K, iN, iI, iC, L, J, R, Ω, hinner, hdense, hJ, hR⟩ := exists_standardRep hτ
  let ρ : StandardRep M τ K := ⟨L, J, R, Ω, hinner, hdense, hJ, hR⟩
  obtain ⟨q₁, θ, ξ, hq₁, _, hθ1, hξ_ne, hξ_q₁, hξ_int⟩ :=
    exists_intertwining_vector_of_popaIntertwinesIn hTM hτ hfaith huw ρ E hEτ
      hA.isAbelian hB.isAbelian hint
  exact exists_intertwining_partialIsometry_of_vector hτ hfaith huw ρ hA hB hq₁ θ hθ1
    hξ_ne hξ_q₁ hξ_int

end VonNeumannAlgebra
