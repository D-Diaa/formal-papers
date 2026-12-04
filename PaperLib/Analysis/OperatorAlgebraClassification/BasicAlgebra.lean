module

public import PaperLib.Analysis.OperatorAlgebraClassification.AbelianCorner
public import PaperLib.Analysis.OperatorAlgebraClassification.CartanSubalgebra
public import TauCeti.Analysis.CStarAlgebra.ConditionalExpectation.Basic

import TauCeti.Analysis.VonNeumannAlgebra.Bicommutant

/-!
# Standard Representations, Jones Projection, and Basic Algebra `R(B)'`

This module defines bundled standard representations `StandardRep M τ K`, constructs the Jones
subspace `jonesSubspace`, the Jones projection `jonesProj`, and the basic construction von Neumann
algebra `basicAlgebra = R(B)'`, proves the fundamental compression identity
`e_B T e_B = L(ι b) e_B` for unique `b ∈ B` via Tomita's bounded commutation theorem on
`range(e_B)`, classifies subprojections of `e_B` in `R(B)'`, and proves that `e_B` is an abelian
projection of central support `1` in `R(B)'` whenever `B` is abelian.

## Main declarations

* `VonNeumannAlgebra.StandardRep`: bundled standard representation `(L, J, R, Ω)` of `(M, τ)`.
* `VonNeumannAlgebra.jonesSubspace`, `VonNeumannAlgebra.jonesProj`,
  `VonNeumannAlgebra.basicAlgebra`, `VonNeumannAlgebra.jonesProjElem`: Jones projection and basic
  construction `R(B)'`.
* `VonNeumannAlgebra.jonesProj_apply_L`: `e_B (L x Ω) = L(ι (E x)) Ω`.
* `VonNeumannAlgebra.existsUnique_jonesProj_mul_mul_jonesProj`: `e_B T e_B = L(ι b) e_B` for
  unique `b ∈ B`.
* `VonNeumannAlgebra.existsUnique_proj_le_jonesProjElem`: classification of subprojections
  `r ≤ e_B` in `R(B)'`.
* `VonNeumannAlgebra.isAbelianProjection_jonesProjElem`,
  `VonNeumannAlgebra.centralSupport_jonesProjElem_eq_one`: abelianness and full central support
  of `e_B` in `R(B)'`.
-/

@[expose] public section

open Filter Topology TauCeti
open scoped InnerProductSpace ComplexOrder NNReal ENNReal

namespace VonNeumannAlgebra

/-! ### Section 1: Bundled Standard Representations -/

section StandardRepSection

/-- A bundled standard representation `(L, J, R, Ω)` of a concrete von Neumann algebra `M`
equipped with a tracial state `τ`. -/
structure StandardRep {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (M : VonNeumannAlgebra H) (τ : M →ₚ[ℂ] ℂ)
    (K : Type*) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] where
  /-- Left multiplication `⋆`-representation `L : M →⋆ₐ[ℂ] B(K)`. -/
  L : M →⋆ₐ[ℂ] (K →L[ℂ] K)
  /-- Tomita modular conjugation `J : K →ₗᵢ⋆[ℂ] K`. -/
  J : K →ₗᵢ⋆[ℂ] K
  /-- Right action `R a ξ = J (L (star a) (J ξ))`. -/
  R : M → (K →L[ℂ] K)
  /-- Cyclic and separating tracial vector `Ω ∈ K`. -/
  Ω : K
  /-- Inner product realization of `τ`. -/
  inner_eq : ∀ a b : M, ⟪L a Ω, L b Ω⟫_ℂ = τ (star a * b)
  /-- Cyclicity of `Ω` for `L(M)`. -/
  denseRange : DenseRange (fun a : M ↦ L a Ω)
  /-- Action of `J` on `L(M) Ω`. -/
  J_apply_L : ∀ a : M, J (L a Ω) = L (star a) Ω
  /-- Characterization of the right action `R` in terms of `J` and `L`. -/
  R_apply : ∀ a : M, ∀ ξ : K, R a ξ = J (L (star a) (J ξ))

namespace StandardRep

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
variable {M : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ} (ρ : StandardRep M τ K)

/-- The modular conjugation `J` is an involution: `J (J ξ) = ξ`. -/
lemma J_invol (ξ : K) : ρ.J (ρ.J ξ) = ξ := by
  refine ρ.denseRange.induction ?_
    (isClosed_eq (ρ.J.continuous.comp ρ.J.continuous) continuous_id) ξ
  rintro _ ⟨a, rfl⟩
  rw [ρ.J_apply_L, ρ.J_apply_L, star_star]

/-- The unit operator `L 1` fixes the cyclic vector `Ω`. -/
lemma L_one_apply_Ω : ρ.L 1 ρ.Ω = ρ.Ω := by
  have h : ρ.L 1 = 1 := map_one ρ.L
  rw [h, one_apply_eq_self]

/-- The modular conjugation `J` fixes the cyclic vector `Ω`. -/
lemma J_Ω : ρ.J ρ.Ω = ρ.Ω := by
  have h := ρ.J_apply_L 1
  rwa [star_one, ρ.L_one_apply_Ω] at h

/-- The right action satisfies `R b (L a Ω) = L (a * b) Ω`. -/
lemma R_apply_L (a b : M) : ρ.R b (ρ.L a ρ.Ω) = ρ.L (a * b) ρ.Ω := by
  rw [ρ.R_apply, ρ.J_apply_L, ← mul_apply_eq_comp, ← map_mul, ρ.J_apply_L, star_mul, star_star,
    star_star]

/-- On the cyclic vector `Ω`, right and left actions coincide: `R a Ω = L a Ω`. -/
lemma R_apply_Ω (a : M) : ρ.R a ρ.Ω = ρ.L a ρ.Ω := by
  have h := ρ.R_apply_L 1 a
  rwa [ρ.L_one_apply_Ω, one_mul] at h

/-- Every left multiplication operator `L a` commutes with every right action operator `R b`. -/
lemma commute_L_R (a b : M) : Commute (ρ.L a) (ρ.R b) := by
  rw [Commute, SemiconjBy]
  ext ξ
  refine ρ.denseRange.induction ?_
    (isClosed_eq (ρ.L a * ρ.R b).continuous (ρ.R b * ρ.L a).continuous) ξ
  rintro _ ⟨x, rfl⟩
  change ρ.L a (ρ.R b (ρ.L x ρ.Ω)) = ρ.R b (ρ.L a (ρ.L x ρ.Ω))
  rw [ρ.R_apply_L, ← mul_apply_eq_comp, ← map_mul, ← mul_apply_eq_comp (ρ.L a), ← map_mul,
    ρ.R_apply_L, mul_assoc]

/-- The right action maps `1` to the identity operator. -/
lemma R_one : ρ.R 1 = 1 := by
  ext ξ
  rw [ρ.R_apply, star_one, map_one]
  exact ρ.J_invol ξ

/-- The right action is anti-multiplicative: `R (a * b) = R b * R a`. -/
lemma R_mul (a b : M) : ρ.R (a * b) = ρ.R b * ρ.R a := by
  ext ξ
  refine ρ.denseRange.induction ?_
    (isClosed_eq (ρ.R (a * b)).continuous (ρ.R b * ρ.R a).continuous) ξ
  rintro _ ⟨x, rfl⟩
  change ρ.R (a * b) (ρ.L x ρ.Ω) = ρ.R b (ρ.R a (ρ.L x ρ.Ω))
  rw [ρ.R_apply_L, ρ.R_apply_L, ρ.R_apply_L, mul_assoc]

/-- For a tracial state `τ`, the right action preserves adjoints: `R (star a) = star (R a)`. -/
lemma R_star (hτ : τ.IsTracialState) (a : M) : ρ.R (star a) = star (ρ.R a) := by
  apply ContinuousLinearMap.ext
  intro ξ
  refine ext_inner_right ℂ fun η ↦ ?_
  refine ρ.denseRange.induction ?_
    (isClosed_eq (continuous_const.inner continuous_id) (continuous_const.inner continuous_id)) η
  rintro _ ⟨y, rfl⟩
  refine ρ.denseRange.induction ?_
    (isClosed_eq ((ρ.R (star a)).continuous.inner continuous_const)
      ((star (ρ.R a)).continuous.inner continuous_const)) ξ
  rintro _ ⟨x, rfl⟩
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left,
    ρ.R_apply_L, ρ.R_apply_L, ρ.inner_eq, ρ.inner_eq, star_mul, star_star, mul_assoc]
  exact hτ.map_mul_comm a (star x * y)

/-- The right action is additive. -/
lemma R_add (a b : M) : ρ.R (a + b) = ρ.R a + ρ.R b := by
  ext ξ
  rw [add_apply, ρ.R_apply, ρ.R_apply, ρ.R_apply, star_add, map_add, add_apply, map_add]

/-- The right action is `ℂ`-homogeneous. -/
lemma R_smul (c : ℂ) (a : M) : ρ.R (c • a) = c • ρ.R a := by
  ext ξ
  rw [smul_apply, ρ.R_apply, ρ.R_apply, star_smul, map_smul, smul_apply, map_smulₛₗ,
    RCLike.star_def, RingHomCompTriple.comp_apply, RingHom.id_apply]

/-- For a tracial state `τ`, `R p` is a `*`-projection whenever `p` is. -/
lemma isStarProjection_R (hτ : τ.IsTracialState) {p : M} (hp : IsStarProjection p) :
    IsStarProjection (ρ.R p) := by
  refine ⟨?_, ?_⟩
  · rw [IsIdempotentElem, ← ρ.R_mul, hp.isIdempotentElem.eq]
  · rw [IsSelfAdjoint, ← ρ.R_star hτ, hp.isSelfAdjoint.star_eq]

/-- For a faithful `τ`, the map `a ↦ L a Ω` is injective (separating property of `Ω`). -/
lemma L_apply_Ω_injective (hfaith : τ.IsFaithful) :
    Function.Injective (fun a : M ↦ ρ.L a ρ.Ω) := by
  intro a b hab
  dsimp only at hab
  have hsub : ρ.L (a - b) ρ.Ω = 0 := by
    rw [map_sub, sub_apply, hab, sub_self]
  have h0 : τ (star (a - b) * (a - b)) = 0 := by
    rw [← ρ.inner_eq (a - b) (a - b), hsub, inner_zero_left]
  exact sub_eq_zero.mp (hfaith (a - b) h0)

end StandardRep

end StandardRepSection

/-! ### Section 2: Jones Projection `e_B` and Basic Algebra `R(B)'` -/

section JonesAndBasicAlgebra

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- The linear map `b ↦ L(ι b) Ω` from `B` into `K`. -/
noncomputable def jonesLin {M B : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ}
    (ρ : StandardRep M τ K) (hBM : B ≤ M) : B →ₗ[ℂ] K where
  toFun b := ρ.L (inclusion hBM b) ρ.Ω
  map_add' b₁ b₂ := by rw [map_add, map_add, add_apply]
  map_smul' c b := by rw [map_smul, map_smul, smul_apply]; rfl

/-- The closed subspace `L²(B, τ) = cl { L(ι b) Ω | b ∈ B } ⊆ K`. -/
noncomputable def jonesSubspace {M B : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ}
    (ρ : StandardRep M τ K) (hBM : B ≤ M) : Submodule ℂ K :=
  (LinearMap.range (jonesLin ρ hBM)).topologicalClosure

/-- The Jones subspace `L²(B, τ)` is closed in `K`. -/
lemma isClosed_jonesSubspace {M B : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ}
    (ρ : StandardRep M τ K) (hBM : B ≤ M) : IsClosed (jonesSubspace ρ hBM : Set K) :=
  Submodule.isClosed_topologicalClosure _

/-- Completeness of the closed Jones subspace `jonesSubspace ρ hBM`. -/
instance instCompleteSpaceJonesSubspace {M B : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ}
    (ρ : StandardRep M τ K) (hBM : B ≤ M) : CompleteSpace (jonesSubspace ρ hBM) :=
  (isClosed_jonesSubspace ρ hBM).completeSpace_coe

/-- The Jones projection `e_B ∈ B(K)` onto `L²(B, τ)`. -/
noncomputable def jonesProj {M B : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ}
    (ρ : StandardRep M τ K) (hBM : B ≤ M) : K →L[ℂ] K :=
  (jonesSubspace ρ hBM).starProjection

/-- A vector is fixed by the Jones projection `e_B` iff it lies in `jonesSubspace ρ hBM`. -/
lemma jonesProj_eq_self_iff {M B : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ}
    (ρ : StandardRep M τ K) (hBM : B ≤ M) {v : K} :
    jonesProj ρ hBM v = v ↔ v ∈ jonesSubspace ρ hBM :=
  Submodule.starProjection_eq_self_iff

/-- The Jones projection `jonesProj ρ hBM` is a `*`-projection in `B(K)`. -/
lemma isStarProjection_jonesProj {M B : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ}
    (ρ : StandardRep M τ K) (hBM : B ≤ M) : IsStarProjection (jonesProj ρ hBM) :=
  isStarProjection_starProjection (U := jonesSubspace ρ hBM)

/-- For every `b : B`, `L (inclusion hBM b) Ω` lies in the Jones subspace `L²(B, τ)`. -/
lemma mem_jonesSubspace_L {M B : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ}
    (ρ : StandardRep M τ K) (hBM : B ≤ M) (b : B) :
    ρ.L (inclusion hBM b) ρ.Ω ∈ jonesSubspace ρ hBM :=
  Submodule.le_topologicalClosure _ ⟨b, rfl⟩

/-- The cyclic vector `Ω` lies in the Jones subspace `L²(B, τ)`. -/
lemma mem_jonesSubspace_Ω {M B : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ}
    (ρ : StandardRep M τ K) (hBM : B ≤ M) : ρ.Ω ∈ jonesSubspace ρ hBM := by
  have h := mem_jonesSubspace_L ρ hBM 1
  rwa [map_one, ρ.L_one_apply_Ω] at h

/-- The Jones projection fixes `L (inclusion hBM b) Ω` for every `b : B`. -/
lemma jonesProj_apply_L_sub {M B : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ}
    (ρ : StandardRep M τ K) (hBM : B ≤ M) (b : B) :
    jonesProj ρ hBM (ρ.L (inclusion hBM b) ρ.Ω) = ρ.L (inclusion hBM b) ρ.Ω :=
  (jonesProj_eq_self_iff ρ hBM).mpr (mem_jonesSubspace_L ρ hBM b)

/-- The Jones projection fixes the cyclic vector `Ω`. -/
@[simp]
lemma jonesProj_apply_Ω {M B : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ}
    (ρ : StandardRep M τ K) (hBM : B ≤ M) : jonesProj ρ hBM ρ.Ω = ρ.Ω :=
  (jonesProj_eq_self_iff ρ hBM).mpr (mem_jonesSubspace_Ω ρ hBM)

/-- The Jones projection acts on `L(M) Ω` by `e_B (L x Ω) = L(ι (E x)) Ω`. -/
theorem jonesProj_apply_L {M B : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ}
    (ρ : StandardRep M τ K) {hBM : B ≤ M}
    (E : CStarConditionalExpectation (inclusion hBM))
    (hEτ : ∀ x : M, τ (inclusion hBM (E x)) = τ x) (x : M) :
    jonesProj ρ hBM (ρ.L x ρ.Ω) = ρ.L (inclusion hBM (E x)) ρ.Ω := by
  let y : K := ρ.L (inclusion hBM (E x)) ρ.Ω
  have hy_mem : y ∈ jonesSubspace ρ hBM := mem_jonesSubspace_L ρ hBM (E x)
  have horth : ρ.L x ρ.Ω - y ∈ (jonesSubspace ρ hBM)ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro v hv
    have hv' : v ∈ closure (LinearMap.range (jonesLin ρ hBM) : Set K) := hv
    have hclosed : IsClosed {w : K | ⟪w, ρ.L x ρ.Ω - y⟫_ℂ = 0} :=
      isClosed_eq (continuous_id.inner continuous_const) continuous_const
    have hsub : (LinearMap.range (jonesLin ρ hBM) : Set K) ⊆
        {w : K | ⟪w, ρ.L x ρ.Ω - y⟫_ℂ = 0} := by
      rintro _ ⟨b, rfl⟩
      change ⟪ρ.L (inclusion hBM b) ρ.Ω, ρ.L x ρ.Ω - y⟫_ℂ = 0
      rw [inner_sub_right, ρ.inner_eq, ρ.inner_eq, ← hEτ (star (inclusion hBM b) * x),
        ← map_star (inclusion hBM), E.map_mul_left, map_mul, sub_self]
    exact closure_minimal hsub hclosed hv'
  have hsplit : ρ.L x ρ.Ω = y + (ρ.L x ρ.Ω - y) := by abel
  have hzero : jonesProj ρ hBM (ρ.L x ρ.Ω - y) = 0 := by
    rw [← inner_self_eq_zero (𝕜 := ℂ)]
    have hmem : jonesProj ρ hBM (ρ.L x ρ.Ω - y) ∈ jonesSubspace ρ hBM :=
      Submodule.starProjection_apply_mem _ _
    have hself := (isStarProjection_jonesProj ρ hBM).isSelfAdjoint.star_eq
    have hidem := (isStarProjection_jonesProj ρ hBM).isIdempotentElem.eq
    calc ⟪jonesProj ρ hBM (ρ.L x ρ.Ω - y), jonesProj ρ hBM (ρ.L x ρ.Ω - y)⟫_ℂ
        = ⟪(star (jonesProj ρ hBM) * jonesProj ρ hBM) (ρ.L x ρ.Ω - y), ρ.L x ρ.Ω - y⟫_ℂ := by
          rw [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
            ContinuousLinearMap.adjoint_inner_left]
      _ = ⟪jonesProj ρ hBM (ρ.L x ρ.Ω - y), ρ.L x ρ.Ω - y⟫_ℂ := by rw [hself, hidem]
      _ = 0 := (Submodule.mem_orthogonal _ _).mp horth _ hmem
  conv_lhs => rw [hsplit]
  rw [map_add, (jonesProj_eq_self_iff ρ hBM).mpr hy_mem, hzero, add_zero]

/-- Left multiplication by `b ∈ B` commutes with the Jones projection `e_B`. -/
lemma commute_L_jonesProj {M B : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ}
    (ρ : StandardRep M τ K) {hBM : B ≤ M}
    (E : CStarConditionalExpectation (inclusion hBM))
    (hEτ : ∀ x : M, τ (inclusion hBM (E x)) = τ x) (b : B) :
    Commute (ρ.L (inclusion hBM b)) (jonesProj ρ hBM) := by
  rw [Commute, SemiconjBy]
  ext ξ
  refine ρ.denseRange.induction ?_
    (isClosed_eq (ρ.L (inclusion hBM b) * jonesProj ρ hBM).continuous
      (jonesProj ρ hBM * ρ.L (inclusion hBM b)).continuous) ξ
  rintro _ ⟨x, rfl⟩
  change ρ.L (inclusion hBM b) (jonesProj ρ hBM (ρ.L x ρ.Ω)) =
    jonesProj ρ hBM (ρ.L (inclusion hBM b) (ρ.L x ρ.Ω))
  rw [jonesProj_apply_L ρ E hEτ, ← mul_apply_eq_comp, ← map_mul ρ.L,
    ← mul_apply_eq_comp (ρ.L (inclusion hBM b)), ← map_mul ρ.L,
    jonesProj_apply_L ρ E hEτ, E.map_mul_left, map_mul (inclusion hBM)]

/-- Right multiplication by `b ∈ B` commutes with the Jones projection `e_B`. -/
lemma commute_R_jonesProj {M B : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ}
    (ρ : StandardRep M τ K) {hBM : B ≤ M}
    (E : CStarConditionalExpectation (inclusion hBM))
    (hEτ : ∀ x : M, τ (inclusion hBM (E x)) = τ x) (b : B) :
    Commute (ρ.R (inclusion hBM b)) (jonesProj ρ hBM) := by
  rw [Commute, SemiconjBy]
  ext ξ
  refine ρ.denseRange.induction ?_
    (isClosed_eq (ρ.R (inclusion hBM b) * jonesProj ρ hBM).continuous
      (jonesProj ρ hBM * ρ.R (inclusion hBM b)).continuous) ξ
  rintro _ ⟨x, rfl⟩
  change ρ.R (inclusion hBM b) (jonesProj ρ hBM (ρ.L x ρ.Ω)) =
    jonesProj ρ hBM (ρ.R (inclusion hBM b) (ρ.L x ρ.Ω))
  rw [jonesProj_apply_L ρ E hEτ, ρ.R_apply_L, ρ.R_apply_L, jonesProj_apply_L ρ E hEτ,
    E.map_mul_right, map_mul (inclusion hBM)]

/-- The basic construction von Neumann algebra `R(B)' ⊆ B(K)`. -/
noncomputable def basicAlgebra {M B : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ}
    (ρ : StandardRep M τ K) (hBM : B ≤ M) : VonNeumannAlgebra K :=
  (adjoin (Set.range fun b : B ↦ ρ.R (inclusion hBM b))).commutant

/-- An operator lies in `basicAlgebra ρ hBM = R(B)'` iff it commutes with `R(ι b)` for all
`b ∈ B`. -/
theorem mem_basicAlgebra_iff {M B : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ}
    (hτ : τ.IsTracialState) (ρ : StandardRep M τ K) (hBM : B ≤ M) {T : K →L[ℂ] K} :
    T ∈ basicAlgebra ρ hBM ↔ ∀ b : B, Commute T (ρ.R (inclusion hBM b)) := by
  have hcoe := coe_commutant_adjoin (Set.range fun b : B ↦ ρ.R (inclusion hBM b))
  change T ∈ ((adjoin (Set.range fun b : B ↦ ρ.R (inclusion hBM b))).commutant :
    Set (K →L[ℂ] K)) ↔ _
  rw [hcoe, Set.mem_centralizer_iff]
  constructor
  · intro hT b
    exact (hT (ρ.R (inclusion hBM b)) (Or.inl ⟨b, rfl⟩)).symm
  · rintro hT y (⟨b, rfl⟩ | hy)
    · exact (hT b).symm
    · obtain ⟨b, hb⟩ := Set.mem_star.mp hy
      have hy_eq : y = ρ.R (inclusion hBM (star b)) := by
        rw [← star_star y, ← hb, ← ρ.R_star hτ, ← map_star]
      rw [hy_eq]
      exact (hT (star b)).symm

/-- Left multiplication operators `L x` belong to `basicAlgebra ρ hBM`. -/
lemma L_mem_basicAlgebra {M B : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ}
    (hτ : τ.IsTracialState) (ρ : StandardRep M τ K) (hBM : B ≤ M) (x : M) :
    ρ.L x ∈ basicAlgebra ρ hBM :=
  (mem_basicAlgebra_iff hτ ρ hBM).mpr fun b ↦ ρ.commute_L_R x (inclusion hBM b)

/-- The Jones projection `e_B` belongs to `basicAlgebra ρ hBM`. -/
lemma jonesProj_mem_basicAlgebra {M B : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ}
    (hτ : τ.IsTracialState) (ρ : StandardRep M τ K) {hBM : B ≤ M}
    (E : CStarConditionalExpectation (inclusion hBM))
    (hEτ : ∀ x : M, τ (inclusion hBM (E x)) = τ x) :
    jonesProj ρ hBM ∈ basicAlgebra ρ hBM :=
  (mem_basicAlgebra_iff hτ ρ hBM).mpr fun b ↦ (commute_R_jonesProj ρ E hEτ b).symm

/-- The Jones projection viewed as an element of `basicAlgebra ρ hBM = R(B)'`. -/
noncomputable def jonesProjElem {M B : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ}
    (hτ : τ.IsTracialState) (ρ : StandardRep M τ K) {hBM : B ≤ M}
    (E : CStarConditionalExpectation (inclusion hBM))
    (hEτ : ∀ x : M, τ (inclusion hBM (E x)) = τ x) : basicAlgebra ρ hBM :=
  ⟨jonesProj ρ hBM, jonesProj_mem_basicAlgebra hτ ρ E hEτ⟩

/-- Underlying operator of `jonesProjElem hτ ρ E hEτ` in `B(K)`. -/
@[simp]
lemma jonesProjElem_coe {M B : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ}
    (hτ : τ.IsTracialState) (ρ : StandardRep M τ K) {hBM : B ≤ M}
    (E : CStarConditionalExpectation (inclusion hBM))
    (hEτ : ∀ x : M, τ (inclusion hBM (E x)) = τ x) :
    (jonesProjElem hτ ρ E hEτ : K →L[ℂ] K) = jonesProj ρ hBM := rfl

/-- The Jones projection `jonesProjElem` is a `*`-projection in `basicAlgebra ρ hBM`. -/
lemma isStarProjection_jonesProjElem {M B : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ}
    (hτ : τ.IsTracialState) (ρ : StandardRep M τ K) {hBM : B ≤ M}
    (E : CStarConditionalExpectation (inclusion hBM))
    (hEτ : ∀ x : M, τ (inclusion hBM (E x)) = τ x) :
    IsStarProjection (jonesProjElem hτ ρ E hEτ) :=
  ⟨Subtype.ext (isStarProjection_jonesProj ρ hBM).isIdempotentElem.eq,
    Subtype.ext (isStarProjection_jonesProj ρ hBM).isSelfAdjoint.star_eq⟩

private lemma L_mapsTo_jonesSubspace {M B : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ}
    (ρ : StandardRep M τ K) {hBM : B ≤ M}
    (E : CStarConditionalExpectation (inclusion hBM))
    (hEτ : ∀ x : M, τ (inclusion hBM (E x)) = τ x) (b : B) {v : K}
    (hv : v ∈ jonesSubspace ρ hBM) : ρ.L (inclusion hBM b) v ∈ jonesSubspace ρ hBM := by
  rw [← jonesProj_eq_self_iff ρ hBM] at hv ⊢
  rw [← mul_apply_eq_comp, ← (commute_L_jonesProj ρ E hEτ b).eq, mul_apply_eq_comp, hv]

private lemma R_mapsTo_jonesSubspace {M B : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ}
    (ρ : StandardRep M τ K) {hBM : B ≤ M}
    (E : CStarConditionalExpectation (inclusion hBM))
    (hEτ : ∀ x : M, τ (inclusion hBM (E x)) = τ x) (b : B) {v : K}
    (hv : v ∈ jonesSubspace ρ hBM) : ρ.R (inclusion hBM b) v ∈ jonesSubspace ρ hBM := by
  rw [← jonesProj_eq_self_iff ρ hBM] at hv ⊢
  rw [← mul_apply_eq_comp, ← (commute_R_jonesProj ρ E hEτ b).eq, mul_apply_eq_comp, hv]

private lemma J_mapsTo_jonesSubspace {M B : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ}
    (ρ : StandardRep M τ K) (hBM : B ≤ M) {v : K}
    (hv : v ∈ jonesSubspace ρ hBM) : ρ.J v ∈ jonesSubspace ρ hBM := by
  have hclosed : IsClosed {w : K | ρ.J w ∈ jonesSubspace ρ hBM} :=
    (isClosed_jonesSubspace ρ hBM).preimage ρ.J.continuous
  have hsub : (LinearMap.range (jonesLin ρ hBM) : Set K) ⊆
      {w : K | ρ.J w ∈ jonesSubspace ρ hBM} := by
    rintro _ ⟨b, rfl⟩
    change ρ.J (ρ.L (inclusion hBM b) ρ.Ω) ∈ jonesSubspace ρ hBM
    rw [ρ.J_apply_L, ← map_star]
    exact mem_jonesSubspace_L ρ hBM (star b)
  exact closure_minimal hsub hclosed hv

/-- Every `T ∈ R(B)'` compresses under `e_B` to `e_B T e_B = L(ι b) e_B` for a unique `b ∈ B`. -/
theorem existsUnique_jonesProj_mul_mul_jonesProj {M B : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ}
    (hτ : τ.IsTracialState) (hfaith : τ.IsFaithful) (huw : IsUltraweakNormLimit τ)
    (ρ : StandardRep M τ K) {hBM : B ≤ M}
    (E : CStarConditionalExpectation (inclusion hBM))
    (hEτ : ∀ x : M, τ (inclusion hBM (E x)) = τ x)
    {T : K →L[ℂ] K} (hT : T ∈ basicAlgebra ρ hBM) :
    ∃! b : B, jonesProj ρ hBM * T * jonesProj ρ hBM =
      ρ.L (inclusion hBM b) * jonesProj ρ hBM := by
  let U : Submodule ℂ K := jonesSubspace ρ hBM
  let P_U : K →L[ℂ] U := U.orthogonalProjectionOnto
  let ι_U : U →L[ℂ] K := U.subtypeL
  have hcoe_P : ∀ ξ : K, (P_U ξ : K) = jonesProj ρ hBM ξ := fun _ ↦ rfl
  let compU (S : K →L[ℂ] K) : U →L[ℂ] U := P_U.comp (S.comp ι_U)
  have hcomp_coe : ∀ (S : K →L[ℂ] K) (v : U), (compU S v : K) = jonesProj ρ hBM (S v.1) :=
    fun _ _ ↦ rfl
  let L_B : B →⋆ₐ[ℂ] (U →L[ℂ] U) :=
    { toFun := fun b ↦ compU (ρ.L (inclusion hBM b))
      map_one' := by
        ext v
        rw [hcomp_coe, map_one, map_one, one_apply_eq_self, (jonesProj_eq_self_iff ρ hBM).mpr v.2]
        rfl
      map_mul' := fun b₁ b₂ ↦ by
        ext v
        rw [hcomp_coe, mul_apply_eq_comp, hcomp_coe, hcomp_coe, map_mul, map_mul, mul_apply_eq_comp,
          (jonesProj_eq_self_iff ρ hBM).mpr (L_mapsTo_jonesSubspace ρ E hEτ b₂ v.2)]
      map_zero' := by ext v; simp [compU]
      map_add' := fun b₁ b₂ ↦ by
        ext v
        simp only [hcomp_coe, map_add, add_apply, Submodule.coe_add]
      commutes' := fun c ↦ by
        ext v
        simp only [Algebra.algebraMap_eq_smul_one, hcomp_coe, map_smul, map_one, smul_apply,
          one_apply_eq_self, (jonesProj_eq_self_iff ρ hBM).mpr v.2, SetLike.val_smul]
      map_star' := fun b ↦ by
        apply ContinuousLinearMap.ext; intro v
        refine ext_inner_left ℂ fun w ↦ ?_
        rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
        change ⟪(w : K), (compU (ρ.L (inclusion hBM (star b))) v : K)⟫_ℂ =
          ⟪(compU (ρ.L (inclusion hBM b)) w : K), (v : K)⟫_ℂ
        rw [hcomp_coe, hcomp_coe,
          (jonesProj_eq_self_iff ρ hBM).mpr (L_mapsTo_jonesSubspace ρ E hEτ (star b) v.2),
          (jonesProj_eq_self_iff ρ hBM).mpr (L_mapsTo_jonesSubspace ρ E hEτ b w.2),
          map_star, map_star, ContinuousLinearMap.star_eq_adjoint,
          ContinuousLinearMap.adjoint_inner_right] }
  let J_B : U →ₗᵢ⋆[ℂ] U :=
    { toFun := fun v ↦ ⟨ρ.J v.1, J_mapsTo_jonesSubspace ρ hBM v.2⟩
      map_add' := fun v w ↦ Subtype.ext (map_add ρ.J v.1 w.1)
      map_smul' := fun c v ↦ Subtype.ext (map_smulₛₗ ρ.J c v.1)
      norm_map' := fun v ↦ ρ.J.norm_map v.1 }
  let R_B : B → (U →L[ℂ] U) := fun b ↦ compU (ρ.R (inclusion hBM b))
  let Ω_B : U := ⟨ρ.Ω, mem_jonesSubspace_Ω ρ hBM⟩
  have hL_B_coe : ∀ (b : B) (v : U), (L_B b v : K) = ρ.L (inclusion hBM b) v.1 := fun b v ↦
    (jonesProj_eq_self_iff ρ hBM).mpr (L_mapsTo_jonesSubspace ρ E hEτ b v.2)
  have hR_B_coe : ∀ (b : B) (v : U), (R_B b v : K) = ρ.R (inclusion hBM b) v.1 := fun b v ↦
    (jonesProj_eq_self_iff ρ hBM).mpr (R_mapsTo_jonesSubspace ρ E hEτ b v.2)
  have hinner_B : ∀ a b : B, ⟪L_B a Ω_B, L_B b Ω_B⟫_ℂ =
      restrictPositiveLinearMap hBM τ (star a * b) := fun a b ↦ by
    change ⟪(L_B a Ω_B : K), (L_B b Ω_B : K)⟫_ℂ = _
    rw [hL_B_coe, hL_B_coe, ρ.inner_eq, restrictPositiveLinearMap_apply, map_mul (inclusion hBM),
      map_star (inclusion hBM)]
  have hdense_B : DenseRange (fun b : B ↦ L_B b Ω_B) := by
    rw [denseRange_iff_closure_range]
    ext v
    simp only [Set.mem_univ, iff_true]
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hv : v.1 ∈ closure (LinearMap.range (jonesLin ρ hBM) : Set K) := v.2
    obtain ⟨w, ⟨b, rfl⟩, hw⟩ := Metric.mem_closure_iff.mp hv ε hε
    refine ⟨L_B b Ω_B, ⟨b, rfl⟩, ?_⟩
    change dist v.1 (L_B b Ω_B : K) < ε
    rwa [hL_B_coe]
  have hJ_B : ∀ b : B, J_B (L_B b Ω_B) = L_B (star b) Ω_B := fun b ↦ Subtype.ext <| by
    change ρ.J (L_B b Ω_B : K) = (L_B (star b) Ω_B : K)
    rw [hL_B_coe, hL_B_coe, ρ.J_apply_L, ← map_star (inclusion hBM)]
  have hR_B : ∀ (b : B) (v : U), R_B b v = J_B (L_B (star b) (J_B v)) := fun b v ↦
    Subtype.ext <| by
      change (R_B b v : K) = ρ.J (L_B (star b) (J_B v) : K)
      rw [hR_B_coe, hL_B_coe, map_star (inclusion hBM), ρ.R_apply]
      rfl
  have hT_comm : ∀ b : B, Commute (compU T) (R_B b) := fun b ↦ by
    rw [Commute, SemiconjBy]
    ext v
    change (compU T (R_B b v) : K) = (R_B b (compU T v) : K)
    rw [hcomp_coe, hR_B_coe, hR_B_coe, hcomp_coe]
    have h1 := DFunLike.congr_fun ((mem_basicAlgebra_iff hτ ρ hBM).mp hT b).eq v.1
    have h2 := DFunLike.congr_fun (commute_R_jonesProj ρ E hEτ b).eq (T v.1)
    simp only [mul_apply_eq_comp] at h1 h2
    rw [h1, ← h2]
  obtain ⟨b, hb⟩ := mem_range_of_commute_rightRep
    (isTracialState_restrictPositiveLinearMap hBM hτ)
    (isFaithful_restrictPositiveLinearMap hBM hfaith)
    (huw.restrict hBM) L_B J_B R_B Ω_B hinner_B hdense_B hJ_B hR_B hT_comm
  have hmain : jonesProj ρ hBM * T * jonesProj ρ hBM =
      ρ.L (inclusion hBM b) * jonesProj ρ hBM := by
    ext ξ
    change jonesProj ρ hBM (T (jonesProj ρ hBM ξ)) =
      ρ.L (inclusion hBM b) (jonesProj ρ hBM ξ)
    have hξ := congrArg (fun S : U →L[ℂ] U ↦ (S (P_U ξ) : K)) hb
    simpa only [hcomp_coe, hL_B_coe, hcoe_P] using hξ
  refine ⟨b, hmain, fun b' hb' ↦ ?_⟩
  have h1 := DFunLike.congr_fun hb' ρ.Ω
  have h2 := DFunLike.congr_fun hmain ρ.Ω
  simp only [mul_apply_eq_comp, jonesProj_apply_Ω] at h1 h2
  have heq := ρ.L_apply_Ω_injective hfaith (h1.symm.trans h2)
  exact Subtype.ext (congrArg (fun x : M ↦ (x : H →L[ℂ] H)) heq)

/-- Every subprojection `r ≤ e_B` in `R(B)'` has the form `L(ι q) e_B` for a unique projection
`q ∈ B`. -/
theorem existsUnique_proj_le_jonesProjElem {M B : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ}
    (hτ : τ.IsTracialState) (hfaith : τ.IsFaithful) (huw : IsUltraweakNormLimit τ)
    (ρ : StandardRep M τ K) {hBM : B ≤ M}
    (E : CStarConditionalExpectation (inclusion hBM))
    (hEτ : ∀ x : M, τ (inclusion hBM (E x)) = τ x)
    {r : basicAlgebra ρ hBM} (hr : IsStarProjection r)
    (hle : StarProjection.ProjLe r (jonesProjElem hτ ρ E hEτ)) :
    ∃! q : B, IsStarProjection q ∧ r.1 = ρ.L (inclusion hBM q) * jonesProj ρ hBM := by
  obtain ⟨q, hq_eq, hq_uniq⟩ :=
    existsUnique_jonesProj_mul_mul_jonesProj hτ hfaith huw ρ E hEτ r.2
  have hcorner : jonesProj ρ hBM * r.1 * jonesProj ρ hBM = r.1 := by
    have h1 : jonesProjElem hτ ρ E hEτ * r * jonesProjElem hτ ρ E hEτ = r := by
      rw [hle.mul_eq_right hr (isStarProjection_jonesProjElem hτ ρ E hEτ), hle.mul_eq]
    exact congrArg Subtype.val h1
  have hr_eq : r.1 = ρ.L (inclusion hBM q) * jonesProj ρ hBM := hcorner.symm.trans hq_eq
  have hq_id : q * q = q := by
    apply hq_uniq (q * q)
    calc jonesProj ρ hBM * r.1 * jonesProj ρ hBM = r.1 := hcorner
      _ = r.1 * r.1 := (congrArg Subtype.val hr.isIdempotentElem.eq).symm
      _ = (ρ.L (inclusion hBM q) * jonesProj ρ hBM) *
            (ρ.L (inclusion hBM q) * jonesProj ρ hBM) := by rw [hr_eq]
      _ = ρ.L (inclusion hBM q) * (jonesProj ρ hBM * ρ.L (inclusion hBM q)) *
            jonesProj ρ hBM := by simp only [mul_assoc]
      _ = ρ.L (inclusion hBM q) * (ρ.L (inclusion hBM q) * jonesProj ρ hBM) *
            jonesProj ρ hBM := by rw [(commute_L_jonesProj ρ E hEτ q).eq]
      _ = (ρ.L (inclusion hBM q) * ρ.L (inclusion hBM q)) *
            (jonesProj ρ hBM * jonesProj ρ hBM) := by simp only [mul_assoc]
      _ = ρ.L (inclusion hBM (q * q)) * jonesProj ρ hBM := by
            rw [← map_mul, ← map_mul, (isStarProjection_jonesProj ρ hBM).isIdempotentElem.eq]
  have hq_sa : star q = q := by
    apply hq_uniq (star q)
    calc jonesProj ρ hBM * r.1 * jonesProj ρ hBM = r.1 := hcorner
      _ = star r.1 := (congrArg Subtype.val hr.isSelfAdjoint.star_eq).symm
      _ = star (ρ.L (inclusion hBM q) * jonesProj ρ hBM) := by rw [hr_eq]
      _ = jonesProj ρ hBM * ρ.L (inclusion hBM (star q)) := by
            rw [star_mul, (isStarProjection_jonesProj ρ hBM).isSelfAdjoint.star_eq, ← map_star,
              ← map_star]
      _ = ρ.L (inclusion hBM (star q)) * jonesProj ρ hBM :=
            (commute_L_jonesProj ρ E hEτ (star q)).eq.symm
  refine ⟨q, ⟨⟨hq_id, hq_sa⟩, hr_eq⟩, fun q' ⟨_, hq'⟩ ↦ ?_⟩
  exact hq_uniq q' (hcorner.trans hq')

/-- When `B` is abelian, the Jones projection `e_B` is an abelian projection in `R(B)'`. -/
theorem isAbelianProjection_jonesProjElem {M B : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ}
    (hτ : τ.IsTracialState) (hfaith : τ.IsFaithful) (huw : IsUltraweakNormLimit τ)
    (ρ : StandardRep M τ K) {hBM : B ≤ M}
    (E : CStarConditionalExpectation (inclusion hBM))
    (hEτ : ∀ x : M, τ (inclusion hBM (E x)) = τ x) (hB : B.IsAbelian) :
    StarProjection.IsAbelianProjection (jonesProjElem hτ ρ E hEτ) := by
  refine ⟨isStarProjection_jonesProjElem hτ ρ E hEτ, fun x y ↦ Subtype.ext ?_⟩
  obtain ⟨bx, hbx, -⟩ := existsUnique_jonesProj_mul_mul_jonesProj hτ hfaith huw ρ E hEτ x.2
  obtain ⟨by_, hby, -⟩ := existsUnique_jonesProj_mul_mul_jonesProj hτ hfaith huw ρ E hEτ y.2
  have hmul : ∀ b₁ b₂ : B,
      (ρ.L (inclusion hBM b₁) * jonesProj ρ hBM) * (ρ.L (inclusion hBM b₂) * jonesProj ρ hBM) =
        ρ.L (inclusion hBM (b₁ * b₂)) * jonesProj ρ hBM := fun b₁ b₂ ↦ by
    calc (ρ.L (inclusion hBM b₁) * jonesProj ρ hBM) * (ρ.L (inclusion hBM b₂) * jonesProj ρ hBM)
        = ρ.L (inclusion hBM b₁) * (jonesProj ρ hBM * ρ.L (inclusion hBM b₂)) *
            jonesProj ρ hBM := by simp only [mul_assoc]
      _ = ρ.L (inclusion hBM b₁) * (ρ.L (inclusion hBM b₂) * jonesProj ρ hBM) *
            jonesProj ρ hBM := by rw [(commute_L_jonesProj ρ E hEτ b₂).eq]
      _ = (ρ.L (inclusion hBM b₁) * ρ.L (inclusion hBM b₂)) *
            (jonesProj ρ hBM * jonesProj ρ hBM) := by simp only [mul_assoc]
      _ = ρ.L (inclusion hBM (b₁ * b₂)) * jonesProj ρ hBM := by
            rw [← map_mul, ← map_mul, (isStarProjection_jonesProj ρ hBM).isIdempotentElem.eq]
  change (jonesProj ρ hBM * x.1 * jonesProj ρ hBM) * (jonesProj ρ hBM * y.1 * jonesProj ρ hBM) =
    (jonesProj ρ hBM * y.1 * jonesProj ρ hBM) * (jonesProj ρ hBM * x.1 * jonesProj ρ hBM)
  rw [hbx, hby, hmul bx by_, hmul by_ bx,
    show bx * by_ = by_ * bx from Subtype.ext (hB.comm bx.2 by_.2)]

/-- The central support of the Jones projection `e_B` in `R(B)'` equals `1`. -/
theorem centralSupport_jonesProjElem_eq_one {M B : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ}
    (hτ : τ.IsTracialState) (ρ : StandardRep M τ K) {hBM : B ≤ M}
    (E : CStarConditionalExpectation (inclusion hBM))
    (hEτ : ∀ x : M, τ (inclusion hBM (E x)) = τ x) :
    centralSupport (basicAlgebra ρ hBM) (jonesProjElem hτ ρ E hEτ) = 1 := by
  let z := centralSupport (basicAlgebra ρ hBM) (jonesProjElem hτ ρ E hEτ)
  have hz_cent := isCentralStarProjection_centralSupport (basicAlgebra ρ hBM)
    (jonesProjElem hτ ρ E hEτ)
  have hz_e : z * jonesProjElem hτ ρ E hEτ = jonesProjElem hτ ρ E hEτ :=
    mul_centralSupport_eq_self (basicAlgebra ρ hBM) (jonesProjElem hτ ρ E hEτ)
  have hz_Ω : z.1 ρ.Ω = ρ.Ω := by
    have h2 := DFunLike.congr_fun (congrArg Subtype.val hz_e) ρ.Ω
    simpa only [MulMemClass.coe_mul, mul_apply_eq_comp, jonesProjElem_coe,
      jonesProj_apply_Ω] using h2
  apply Subtype.ext
  ext ξ
  refine ρ.denseRange.induction ?_ (isClosed_eq z.1.continuous continuous_id) ξ
  rintro _ ⟨a, rfl⟩
  have hcomm := DFunLike.congr_fun
    (congrArg Subtype.val (hz_cent.mul_comm ⟨ρ.L a, L_mem_basicAlgebra hτ ρ hBM a⟩)) ρ.Ω
  rw [MulMemClass.coe_mul, MulMemClass.coe_mul, mul_apply_eq_comp, mul_apply_eq_comp] at hcomm
  rw [← hcomm, hz_Ω]; rfl

end JonesAndBasicAlgebra

end VonNeumannAlgebra
