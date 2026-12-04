module

public import PaperLib.Analysis.OperatorAlgebraClassification.BasicProjection

import Mathlib.Analysis.CStarAlgebra.Unitary.Span
import TauCeti.Analysis.InnerProductSpace.Polar.Bounded
import TauCeti.Analysis.VonNeumannAlgebra.Bicommutant
import TauCeti.Analysis.VonNeumannAlgebra.Lattice

/-!
# Intertwining Vectors from Popa's Intertwining Projection

This module extracts a nonzero intertwining vector from the finite-trace projection
`p ∈ L(A)' ∩ R(B)'` produced by `BasicProjection.lean`: first showing that the polar partial
isometry of an intertwining operator lies in the ambient von Neumann algebra and preserves the
intertwining relation, and then exhausting Popa's projection by partial isometries into `e_B`,
truncating the summable tail in abelian `B`, and applying abelian projection comparison in a corner
MASA to produce a nonzero intertwining vector `ξ ∈ K` and `⋆`-homomorphism `θ : A →⋆ₙₐ[ℂ] B`.

## Main declarations

* `VonNeumannAlgebra.isPartialIsometry_of_star_mul_self_proj`: criterion for a partial isometry via
  its source projection `star v * v`.
* `VonNeumannAlgebra.polarFactor_intertwine`: the polar partial isometry of an operator `a₁₂ ∈ M`
  intertwining `A` and `θ : A →⋆ₙₐ[ℂ] B` lies in `M`, is nonzero when `a₁₂ ≠ 0`, and satisfies the
  same intertwining relation.
* `VonNeumannAlgebra.starProjection_commute_of_invariant`: commutation of an orthogonal projection
  with a bounded operator leaving its range reducing.
* `VonNeumannAlgebra.exists_intertwining_vector_of_popaIntertwinesIn`: extraction of a nonzero
  projection `q₁ ∈ B`, a `⋆`-homomorphism `θ : A →⋆ₙₐ[ℂ] B` with `θ 1 = q₁`, and a nonzero vector
  `ξ ∈ K` with `R(ι q₁) ξ = ξ` and `L(ι a) ξ = R(ι (θ a)) ξ` from `PopaIntertwinesIn hAM hBM τ E`.
-/

@[expose] public section

open Filter Topology TauCeti
open scoped InnerProductSpace ComplexOrder NNReal ENNReal Pointwise

namespace VonNeumannAlgebra

/-! ### Polar Factor and Corner Helpers -/

section PolarFactorHelpers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma isStarProjection_coe_val'' {N : VonNeumannAlgebra H} {p : N}
    (hp : IsStarProjection p) : IsStarProjection p.1 :=
  ⟨congrArg Subtype.val hp.isIdempotentElem.eq, congrArg Subtype.val hp.isSelfAdjoint.star_eq⟩

/-- An element `v` of a concrete von Neumann algebra whose source `star v * v` is a star
projection is a partial isometry. -/
lemma isPartialIsometry_of_star_mul_self_proj {N : VonNeumannAlgebra H}
    {v : N} (h : IsStarProjection (star v * v)) : IsPartialIsometry v := by
  have h1 : v.1.IsPartialIsometry :=
    (ContinuousLinearMap.isPartialIsometry_iff_isStarProjection_adjoint_comp_self.mpr <| by
      rw [← ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.mul_def]
      exact isStarProjection_coe_val'' h)
  rw [TauCeti.isPartialIsometry_iff]
  exact Subtype.ext (ContinuousLinearMap.isPartialIsometry_iff_starMul.mp h1).mul_star_mul_self

private lemma isStarProjection_mul_central' {N : VonNeumannAlgebra H} {z p : N}
    (hz : StarProjection.IsCentralStarProjection z) (hp : IsStarProjection p) :
    IsStarProjection (z * p) :=
  ⟨by rw [IsIdempotentElem, mul_assoc, ← mul_assoc p z p, hz.mul_comm p, mul_assoc z p p,
      ← mul_assoc z z, hz.isStarProjection.isIdempotentElem.eq, hp.isIdempotentElem.eq],
    by rw [IsSelfAdjoint, star_mul, hp.isSelfAdjoint.star_eq,
      hz.isStarProjection.isSelfAdjoint.star_eq, hz.mul_comm p]⟩

private lemma liftCornerOp_nonneg {p : H →L[ℂ] H} {S : cornerSubspace p →L[ℂ] cornerSubspace p}
    (hS : 0 ≤ S) : (0 : H →L[ℂ] H) ≤ liftCornerOp p S := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff] at hS ⊢
  refine ⟨ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (by
    rw [isSelfAdjoint_iff, ← liftCornerOp_star]
    exact congrArg (liftCornerOp p)
      (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr hS.1)),
    fun v ↦ ?_⟩
  let Pz := (cornerSubspace p).orthogonalProjectionOnto
  have hv_split : v = (Pz v : H) + (v - (Pz v : H)) := by abel
  have horth_v : v - (Pz v : H) ∈ (cornerSubspace p)ᗮ :=
    Submodule.sub_starProjection_mem_orthogonal v
  have hinner : ⟪liftCornerOp p S v, v⟫_ℂ = ⟪S (Pz v), Pz v⟫_ℂ := by
    rw [liftCornerOp_apply]
    calc ⟪(S (Pz v) : H), v⟫_ℂ
        = ⟪(S (Pz v) : H), (Pz v : H) + (v - (Pz v : H))⟫_ℂ := by rw [← hv_split]
      _ = ⟪(S (Pz v) : H), (Pz v : H)⟫_ℂ + ⟪(S (Pz v) : H), v - (Pz v : H)⟫_ℂ :=
          inner_add_right _ _ _
      _ = ⟪S (Pz v), Pz v⟫_ℂ := by
          rw [(Submodule.mem_orthogonal (cornerSubspace p) (v - (Pz v : H))).mp horth_v _
            (S (Pz v)).2, add_zero]
          rfl
  rw [hinner]
  exact hS.2 (Pz v)

private noncomputable def unitaryToLinearIsometryEquiv (u : H →L[ℂ] H)
    (hL : star u * u = 1) (hR : u * star u = 1) : H ≃ₗᵢ[ℂ] H where
  toFun x := u x
  invFun x := (star u) x
  left_inv x := by
    have h := DFunLike.congr_fun hL x
    simpa only [mul_apply_eq_comp, one_apply_eq_self] using h
  right_inv x := by
    have h := DFunLike.congr_fun hR x
    simpa only [mul_apply_eq_comp, one_apply_eq_self] using h
  map_add' := u.map_add
  map_smul' := u.map_smul
  norm_map' x := by
    have hsq : ‖u x‖ ^ 2 = ‖x‖ ^ 2 := by
      have h1 : ⟪u x, u x⟫_ℂ = ⟪x, x⟫_ℂ := by
        calc ⟪u x, u x⟫_ℂ
            = ⟪(star u) (u x), x⟫_ℂ := by
              rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
          _ = ⟪(star u * u) x, x⟫_ℂ := rfl
          _ = ⟪x, x⟫_ℂ := by rw [hL, one_apply_eq_self]
      have h2 := congrArg Complex.re h1
      simpa only [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
        ← Complex.ofReal_pow, Complex.ofReal_re] using h2
    change ‖u x‖ = ‖x‖
    nlinarith [norm_nonneg (u x), norm_nonneg x]

private lemma coe_unitaryToLinearIsometryEquiv (u : H →L[ℂ] H)
    (hL : star u * u = 1) (hR : u * star u = 1) :
    (unitaryToLinearIsometryEquiv u hL hR : H →L[ℂ] H) = u := by
  ext x; rfl

private lemma coe_symm_unitaryToLinearIsometryEquiv (u : H →L[ℂ] H)
    (hL : star u * u = 1) (hR : u * star u = 1) :
    ((unitaryToLinearIsometryEquiv u hL hR).symm : H →L[ℂ] H) = star u := by
  ext x; rfl

/-- If `a₁₂ ∈ M` intertwines `A` and `θ : A →⋆ₙₐ[ℂ] B` with `θ 1 = q₁`, then its polar factor
`w ∈ M` is a partial isometry with `w ≠ 0` (when `a₁₂ ≠ 0`), `w * ι q₁ = w`, and
`ι a * w = w * ι (θ a)` for all `a ∈ A`. -/
theorem polarFactor_intertwine {M A B : VonNeumannAlgebra H}
    {hAM : A ≤ M} {hBM : B ≤ M} {a₁₂ : M} {q₁ : B} (hq₁ : IsStarProjection q₁)
    (θ : A →⋆ₙₐ[ℂ] B) (hθ1 : θ 1 = q₁)
    (hint : ∀ a : A, inclusion hAM a * a₁₂ = a₁₂ * inclusion hBM (θ a)) :
    let w : M := ⟨a₁₂.1.polarFactor, M.polarFactor_mem a₁₂.2⟩
    IsPartialIsometry w ∧ (a₁₂ ≠ 0 → w ≠ 0) ∧ w * inclusion hBM q₁ = w ∧
      ∀ a : A, inclusion hAM a * w = w * inclusion hBM (θ a) := by
  intro w
  have hw_pi : IsPartialIsometry w := by
    rw [TauCeti.isPartialIsometry_iff]
    exact Subtype.ext
      (ContinuousLinearMap.isPartialIsometry_iff_starMul.mp
        a₁₂.1.isPartialIsometry_polarFactor).mul_star_mul_self
  have hw_ne : a₁₂ ≠ 0 → w ≠ 0 := fun ha0 hw0 ↦ ha0 <| Subtype.ext <| by
    have hcomp := a₁₂.1.polarFactor_comp_modulus
    have hw0' : a₁₂.1.polarFactor = 0 := congrArg Subtype.val hw0
    rw [hw0', ContinuousLinearMap.zero_comp] at hcomp
    exact hcomp.symm
  have ha_q₁ : a₁₂ * inclusion hBM q₁ = a₁₂ := by
    have h1 := hint 1
    rw [map_one, one_mul, hθ1] at h1
    exact h1.symm
  have hw_q₁ : w * inclusion hBM q₁ = w := by
    have hsub : w * (1 - inclusion hBM q₁) = 0 := by
      apply Subtype.ext; ext x
      have hker : (1 - (inclusion hBM q₁).1) x ∈ a₁₂.1.ker := by
        rw [LinearMap.mem_ker]
        have h0 : a₁₂ * (1 - inclusion hBM q₁) = 0 := by rw [mul_sub, mul_one, ha_q₁, sub_self]
        exact DFunLike.congr_fun (congrArg Subtype.val h0) x
      exact a₁₂.1.polarFactor_apply_of_mem_ker hker
    have hsub' : w - w * inclusion hBM q₁ = 0 := by simpa [mul_sub] using hsub
    exact (sub_eq_zero.mp hsub').symm
  have hw_unitary : ∀ u : unitary A, inclusion hAM u.1 * w = w * inclusion hBM (θ u.1) := fun u ↦ by
    have huL : star u.1 * u.1 = 1 := (Unitary.mem_iff.mp u.2).1
    have huR : u.1 * star u.1 = 1 := (Unitary.mem_iff.mp u.2).2
    have hθ_q₁ : ∀ a : A, θ a * q₁ = θ a ∧ q₁ * θ a = θ a := fun a ↦
      ⟨by rw [← hθ1, ← map_mul, mul_one], by rw [← hθ1, ← map_mul, one_mul]⟩
    let v : B := θ u.1 + (1 - q₁)
    have hvL : star v * v = 1 := by
      have h1q := hq₁.one_sub
      calc star v * v
          = (θ (star u.1) + (1 - q₁)) * (θ u.1 + (1 - q₁)) := by
            dsimp [v]; rw [star_add, map_star, h1q.isSelfAdjoint.star_eq]
        _ = θ (star u.1) * θ u.1 + θ (star u.1) * (1 - q₁) +
              (1 - q₁) * θ u.1 + (1 - q₁) * (1 - q₁) := by
            rw [add_mul, mul_add, mul_add]; abel
        _ = q₁ + 0 + 0 + (1 - q₁) := by
            rw [← map_mul, huL, hθ1, mul_sub, mul_one, (hθ_q₁ (star u.1)).1, sub_self,
              sub_mul, one_mul, (hθ_q₁ u.1).2, sub_self, h1q.isIdempotentElem.eq]
        _ = 1 := by rw [add_zero, add_zero, add_sub_cancel]
    have hvR : v * star v = 1 := by
      have h1q := hq₁.one_sub
      calc v * star v
          = (θ u.1 + (1 - q₁)) * (θ (star u.1) + (1 - q₁)) := by
            dsimp [v]; rw [star_add, map_star, h1q.isSelfAdjoint.star_eq]
        _ = θ u.1 * θ (star u.1) + θ u.1 * (1 - q₁) +
              (1 - q₁) * θ (star u.1) + (1 - q₁) * (1 - q₁) := by
            rw [add_mul, mul_add, mul_add]; abel
        _ = q₁ + 0 + 0 + (1 - q₁) := by
            rw [← map_mul, huR, hθ1, mul_sub, mul_one, (hθ_q₁ u.1).1, sub_self,
              sub_mul, one_mul, (hθ_q₁ (star u.1)).2, sub_self, h1q.isIdempotentElem.eq]
        _ = 1 := by rw [add_zero, add_zero, add_sub_cancel]
    let e₁ := unitaryToLinearIsometryEquiv (inclusion hAM u.1).1
      (congrArg (fun x : A ↦ (inclusion hAM x).1) huL)
      (congrArg (fun x : A ↦ (inclusion hAM x).1) huR)
    let e₂ := unitaryToLinearIsometryEquiv (inclusion hBM v).1
      (congrArg (fun x : B ↦ (inclusion hBM x).1) hvL)
      (congrArg (fun x : B ↦ (inclusion hBM x).1) hvR)
    have ha_v : inclusion hAM u.1 * a₁₂ = a₁₂ * inclusion hBM v := by
      calc inclusion hAM u.1 * a₁₂
          = a₁₂ * inclusion hBM (θ u.1) := hint u.1
        _ = a₁₂ * inclusion hBM (θ u.1) + a₁₂ * (1 - inclusion hBM q₁) := by
            rw [mul_sub, mul_one, ha_q₁, sub_self, add_zero]
        _ = a₁₂ * inclusion hBM v := by
            dsimp [v]; rw [map_add, map_sub, map_one, mul_add]
    have he₁ : (e₁ : H →L[ℂ] H) = (inclusion hAM u.1).1 :=
      coe_unitaryToLinearIsometryEquiv _ _ _
    have he₂ : (e₂.symm : H →L[ℂ] H) = star (inclusion hBM v).1 :=
      coe_symm_unitaryToLinearIsometryEquiv _ _ _
    have hconj_a : (e₁ : H →L[ℂ] H) ∘L a₁₂.1 ∘L (e₂.symm : H →L[ℂ] H) = a₁₂.1 := by
      rw [he₁, he₂]
      change (inclusion hAM u.1).1 * (a₁₂.1 * star (inclusion hBM v).1) = a₁₂.1
      have ha_v' : (inclusion hAM u.1).1 * a₁₂.1 = a₁₂.1 * (inclusion hBM v).1 :=
        congrArg Subtype.val ha_v
      have hvR' : (inclusion hBM v).1 * star (inclusion hBM v).1 = 1 :=
        congrArg (fun x : B ↦ (inclusion hBM x).1) hvR
      rw [← mul_assoc, ha_v', mul_assoc, hvR', mul_one]
    have hconj_pf := ContinuousLinearMap.polarFactor_conj e₁ e₂ a₁₂.1
    rw [hconj_a, he₁, he₂] at hconj_pf
    have hw_v : inclusion hAM u.1 * w = w * inclusion hBM v := Subtype.ext <| by
      change (inclusion hAM u.1).1 * a₁₂.1.polarFactor = a₁₂.1.polarFactor * (inclusion hBM v).1
      have h1 : a₁₂.1.polarFactor =
          (inclusion hAM u.1).1 * (a₁₂.1.polarFactor * star (inclusion hBM v).1) := hconj_pf
      calc (inclusion hAM u.1).1 * a₁₂.1.polarFactor
          = (inclusion hAM u.1).1 * (a₁₂.1.polarFactor *
              (star (inclusion hBM v).1 * (inclusion hBM v).1)) := by
            have hvL' : star (inclusion hBM v).1 * (inclusion hBM v).1 = 1 :=
              congrArg (fun x : B ↦ (inclusion hBM x).1) hvL
            rw [hvL', mul_one]
        _ = ((inclusion hAM u.1).1 * (a₁₂.1.polarFactor * star (inclusion hBM v).1)) *
              (inclusion hBM v).1 := by simp only [mul_assoc]
        _ = a₁₂.1.polarFactor * (inclusion hBM v).1 := by rw [← h1]
    calc inclusion hAM u.1 * w
        = w * inclusion hBM v := hw_v
      _ = w * inclusion hBM (θ u.1) + w * (1 - inclusion hBM q₁) := by
          dsimp [v]; rw [map_add, map_sub, map_one, mul_add]
      _ = w * inclusion hBM (θ u.1) := by rw [mul_sub, mul_one, hw_q₁, sub_self, add_zero]
  refine ⟨hw_pi, hw_ne, hw_q₁, fun a ↦ ?_⟩
  obtain ⟨u, c, rfl, -⟩ := CStarAlgebra.exists_sum_four_unitary a
  rw [map_sum, map_sum, map_sum, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, map_smul, map_smul, smul_mul_assoc, mul_smul_comm, hw_unitary (u i)]

/-- If a bounded operator `T` and its adjoint `star T` both leave a subspace `U` invariant, then
the orthogonal projection `U.starProjection` commutes with `T`. -/
lemma starProjection_commute_of_invariant {U : Submodule ℂ H} [U.HasOrthogonalProjection]
    {T : H →L[ℂ] H} (hT : ∀ u ∈ U, T u ∈ U) (hTs : ∀ u ∈ U, (star T) u ∈ U) :
    Commute U.starProjection T := by
  rw [Commute, SemiconjBy]
  ext x
  have hsplit : x = U.starProjection x + (x - U.starProjection x) := by abel
  have hx_mem : U.starProjection x ∈ U := Submodule.starProjection_apply_mem U x
  have hx_orth : x - U.starProjection x ∈ Uᗮ := Submodule.sub_starProjection_mem_orthogonal x
  have hT_orth : T (x - U.starProjection x) ∈ Uᗮ := by
    rw [Submodule.mem_orthogonal]
    intro u hu
    calc ⟪u, T (x - U.starProjection x)⟫_ℂ
        = ⟪(star T) u, x - U.starProjection x⟫_ℂ := by
          rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
      _ = 0 := (Submodule.mem_orthogonal U _).mp hx_orth _ (hTs u hu)
  have hP_zero : U.starProjection (T (x - U.starProjection x)) = 0 := by
    rw [← inner_self_eq_zero (𝕜 := ℂ)]
    have hsp := isStarProjection_starProjection (U := U)
    calc ⟪U.starProjection (T (x - U.starProjection x)),
            U.starProjection (T (x - U.starProjection x))⟫_ℂ
        = ⟪(star U.starProjection * U.starProjection) (T (x - U.starProjection x)),
            T (x - U.starProjection x)⟫_ℂ := by
          rw [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
            ContinuousLinearMap.adjoint_inner_left]
      _ = ⟪U.starProjection (T (x - U.starProjection x)), T (x - U.starProjection x)⟫_ℂ := by
          rw [hsp.isSelfAdjoint.star_eq, hsp.isIdempotentElem.eq]
      _ = 0 := (Submodule.mem_orthogonal U _).mp hT_orth _ (Submodule.starProjection_apply_mem U _)
  change U.starProjection (T x) = T (U.starProjection x)
  conv_lhs => rw [hsplit, map_add, map_add]
  rw [Submodule.starProjection_eq_self_iff.mpr (hT _ hx_mem), hP_zero, add_zero]

end PolarFactorHelpers

/-! ### Intertwining Vector from Popa's Intertwining Projection -/

section IntertwiningVector

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

private lemma projLe_projSupFamily_idx {ι : Type*} {N : VonNeumannAlgebra K}
    (fam : ι → N) (hfam : ∀ i, IsStarProjection (fam i)) (i : ι) :
    StarProjection.ProjLe (fam i) (projSupFamily fam) := by
  rw [StarProjection.projLe_iff]; apply Subtype.ext; rw [MulMemClass.coe_mul, projSupFamily_def]
  obtain ⟨_, hpi_eq⟩ := isStarProjection_iff_eq_starProjection_range.mp
    (isStarProjection_coe_val'' (hfam i))
  rw [hpi_eq]
  exact ((Submodule.projLe_starProjection_iff).mpr
    ((Submodule.le_topologicalClosure _).trans
      ((le_iSup (fun j ↦ ((fam j : N) : K →L[ℂ] K).range.topologicalClosure) i).trans
        (Submodule.le_topologicalClosure _)))).mul_eq

private lemma projSupFamily_projLe_of_forall {ι : Type*} {N : VonNeumannAlgebra K}
    (fam : ι → N) (hfam : ∀ i, IsStarProjection (fam i)) {p : N} (hp : IsStarProjection p)
    (hle : ∀ i, StarProjection.ProjLe (fam i) p) :
    StarProjection.ProjLe (projSupFamily fam) p := by
  rw [StarProjection.projLe_iff]; apply Subtype.ext; rw [MulMemClass.coe_mul, projSupFamily_def]
  obtain ⟨_, hp_eq⟩ := isStarProjection_iff_eq_starProjection_range.mp
    (isStarProjection_coe_val'' hp)
  have hp_isClosed : IsClosed (p.1.range : Set K) := by
    have heq : (p.1.range : Set K) = {x : K | p.1 x = x} := by
      ext x
      refine ⟨fun ⟨y, hy⟩ ↦ ?_, fun hx ↦ ⟨x, hx⟩⟩
      change p.1 x = x
      rw [← hy]
      exact DFunLike.congr_fun (isStarProjection_coe_val'' hp).isIdempotentElem.eq y
    rw [heq]
    exact isClosed_eq p.1.continuous continuous_id
  rw [hp_eq]
  refine (Submodule.projLe_starProjection_iff.mpr ?_).mul_eq
  refine Submodule.topologicalClosure_minimal _ (iSup_le fun i ↦ ?_) hp_isClosed
  refine Submodule.topologicalClosure_minimal _ ?_ hp_isClosed
  rintro _ ⟨x, rfl⟩
  have hmul : p * fam i = fam i := (hle i).mul_eq_right (hfam i) hp
  exact ⟨(fam i).1 x, DFunLike.congr_fun (congrArg Subtype.val hmul) x⟩

private lemma exists_partialIsometry_to_jonesProj_of_ne_zero {M B : VonNeumannAlgebra H}
    {τ : M →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState) (ρ : StandardRep M τ K)
    {hBM : B ≤ M} (E : CStarConditionalExpectation (inclusion hBM))
    (hEτ : ∀ x : M, τ (inclusion hBM (E x)) = τ x)
    (r : basicAlgebra ρ hBM) (hr : IsStarProjection r) (hr_ne : r ≠ 0) :
    ∃ V : basicAlgebra ρ hBM,
      V ≠ 0 ∧ IsPartialIsometry V ∧
      StarProjection.ProjLe (star V * V) (jonesProjElem hτ ρ E hEτ) ∧
      StarProjection.ProjLe (V * star V) r := by
  let N := basicAlgebra ρ hBM
  let eB : N := jonesProjElem hτ ρ E hEτ
  have heB : IsStarProjection eB := isStarProjection_jonesProjElem hτ ρ E hEτ
  obtain ⟨z, hz, hsub1, hsub2⟩ := generalized_projection_comparison N hr heB
  have h1z : StarProjection.IsCentralStarProjection (1 - z) :=
    ⟨hz.isStarProjection.one_sub, fun a ↦ by rw [sub_mul, mul_sub, one_mul, mul_one, hz.mul_comm]⟩
  by_cases hzr : z * r ≠ 0
  · obtain ⟨e', he', he'_le, ⟨W, hW_src, hW_rng⟩⟩ := hsub1
    have he'_le_eB : StarProjection.ProjLe e' eB := by
      refine he'_le.trans ?_
      rw [StarProjection.projLe_iff, mul_assoc, heB.isIdempotentElem.eq]
    have hzr_le_r : StarProjection.ProjLe (z * r) r := by
      rw [StarProjection.projLe_iff, mul_assoc, hr.isIdempotentElem.eq]
    refine ⟨star W, ?_, ?_, ?_, ?_⟩
    · intro h0
      apply hzr
      have hW0 : W = 0 := by
        have h := congrArg star h0
        rwa [star_star, star_zero] at h
      rw [← hW_src, hW0, mul_zero]
    · exact isPartialIsometry_of_star_mul_self_proj (by rw [star_star, hW_rng]; exact he')
    · rw [star_star, hW_rng]; exact he'_le_eB
    · rw [star_star, hW_src]; exact hzr_le_r
  · push Not at hzr
    have h1z_eB : (1 - z) * eB ≠ 0 := by
      intro h0
      have hzeB : z * eB = eB := by
        rw [sub_mul, one_mul] at h0
        exact (sub_eq_zero.mp h0).symm
      have h1_le_z : StarProjection.ProjLe (1 : N) z := by
        rw [← centralSupport_jonesProjElem_eq_one hτ ρ E hEτ]
        exact projLe_central_of_mul_eq_self N hz hzeB
      have hz1 : z = 1 := by
        have h := h1_le_z.mul_eq
        rw [one_mul] at h
        exact h
      apply hr_ne
      rw [← one_mul r, ← hz1, hzr]
    obtain ⟨r', hr', hr'_le, ⟨W, hW_src, hW_rng⟩⟩ := hsub2
    have hr'_le_r : StarProjection.ProjLe r' r := by
      refine hr'_le.trans ?_
      rw [StarProjection.projLe_iff, mul_assoc, hr.isIdempotentElem.eq]
    have h1zeB_le : StarProjection.ProjLe ((1 - z) * eB) eB := by
      rw [StarProjection.projLe_iff, mul_assoc, heB.isIdempotentElem.eq]
    refine ⟨W, ?_, ?_, ?_, ?_⟩
    · intro h0; apply h1z_eB; rw [← hW_src, h0, mul_zero]
    · exact isPartialIsometry_of_star_mul_self_proj (by
        rw [hW_src]; exact isStarProjection_mul_central' h1z heB)
    · rw [hW_src]; exact h1zeB_le
    · rw [hW_rng]; exact hr'_le_r

private lemma exists_exhausting_partialIsometry_family {N : VonNeumannAlgebra K}
    (eB p : N) (hp : IsStarProjection p)
    (hstep : ∀ r : N, IsStarProjection r → r ≠ 0 →
      ∃ V : N, V ≠ 0 ∧ IsPartialIsometry V ∧
        StarProjection.ProjLe (star V * V) eB ∧ StarProjection.ProjLe (V * star V) r) :
    ∃ ℱ : Set N,
      (∀ U ∈ ℱ, U ≠ 0 ∧ IsPartialIsometry U ∧
        StarProjection.ProjLe (star U * U) eB ∧ StarProjection.ProjLe (U * star U) p) ∧
      (ℱ.Pairwise fun U V ↦ (U * star U) * (V * star V) = 0) ∧
      projSupFamily (fun U : ℱ ↦ U.1 * star U.1) = p := by
  let Valid (U : N) : Prop :=
    U ≠ 0 ∧ IsPartialIsometry U ∧ StarProjection.ProjLe (star U * U) eB ∧
      StarProjection.ProjLe (U * star U) p
  let 𝒮 : Set (Set N) :=
    {S | (∀ U ∈ S, Valid U) ∧ S.Pairwise fun U V ↦ (U * star U) * (V * star V) = 0}
  obtain ⟨ℱ, hℱ_max⟩ := zorn_subset 𝒮 fun c hc hchain ↦
    ⟨⋃₀ c,
      ⟨fun U ⟨S, hSc, hUS⟩ ↦ (hc hSc).1 U hUS,
       fun U ⟨S₁, hS₁, hU⟩ V ⟨S₂, hS₂, hV⟩ hne ↦ (hchain.total hS₁ hS₂).elim
         (fun hsub ↦ (hc hS₂).2 (hsub hU) hV hne)
         (fun hsub ↦ (hc hS₁).2 hU (hsub hV) hne)⟩,
      fun _ hS ↦ Set.subset_sUnion_of_mem hS⟩
  obtain ⟨hℱ_val, hℱ_orth⟩ := hℱ_max.prop
  let P_sup : N := projSupFamily (fun U : ℱ ↦ U.1 * star U.1)
  have hP_sup_proj : IsStarProjection P_sup :=
    isStarProjection_projSupFamily (fun U : ℱ ↦ U.1 * star U.1)
  have hP_sup_le : StarProjection.ProjLe P_sup p :=
    projSupFamily_projLe_of_forall (fun U : ℱ ↦ U.1 * star U.1)
      (fun U ↦ (hℱ_val U.1 U.2).2.1.isStarProjection_mul_star_self)
      hp fun U ↦ (hℱ_val U.1 U.2).2.2.2
  have hP_sup_eq : P_sup = p := by
    by_contra hne_p
    let r : N := p - P_sup
    have hr : IsStarProjection r :=
      ⟨by dsimp [r]; rw [IsIdempotentElem, sub_mul, mul_sub, mul_sub, hp.isIdempotentElem.eq,
            hP_sup_proj.isIdempotentElem.eq, hP_sup_le.mul_eq,
            hP_sup_le.mul_eq_right hP_sup_proj hp, sub_self, sub_zero],
       by rw [IsSelfAdjoint, star_sub, hp.isSelfAdjoint.star_eq,
            hP_sup_proj.isSelfAdjoint.star_eq]⟩
    have hr_le : StarProjection.ProjLe r p := by
      rw [StarProjection.projLe_iff, sub_mul, hp.isIdempotentElem.eq, hP_sup_le.mul_eq]
    have hr_ne : r ≠ 0 := fun h0 ↦ hne_p (sub_eq_zero.mp h0).symm
    have hr_orth : ∀ U ∈ ℱ, r * (U * star U) = 0 := fun U hU ↦ by
      have hU_le : StarProjection.ProjLe (U * star U) P_sup :=
        projLe_projSupFamily_idx (fun W : ℱ ↦ W.1 * star W.1)
          (fun W ↦ (hℱ_val W.1 W.2).2.1.isStarProjection_mul_star_self) ⟨U, hU⟩
      dsimp [r]
      rw [sub_mul, (hℱ_val U hU).2.2.2.mul_eq_right
        (hℱ_val U hU).2.1.isStarProjection_mul_star_self hp,
        hU_le.mul_eq_right (hℱ_val U hU).2.1.isStarProjection_mul_star_self hP_sup_proj, sub_self]
    obtain ⟨V, hV_ne, hV_pi, hV_src, hV_le_r⟩ := hstep r hr hr_ne
    have hV_val : Valid V := ⟨hV_ne, hV_pi, hV_src, hV_le_r.trans hr_le⟩
    have hV_orth : ∀ U ∈ ℱ, (V * star V) * (U * star U) = 0 := fun U hU ↦ by
      calc (V * star V) * (U * star U)
          = ((V * star V) * r) * (U * star U) := by rw [hV_le_r.mul_eq]
        _ = (V * star V) * (r * (U * star U)) := mul_assoc _ _ _
        _ = 0 := by rw [hr_orth U hU, mul_zero]
    have hV_not : V ∉ ℱ := fun hV_in ↦ hV_ne <| by
      have h0 := hV_orth V hV_in
      rw [hV_pi.isStarProjection_mul_star_self.isIdempotentElem.eq] at h0
      have h0' : star (star V) * star V = 0 := by rwa [star_star]
      exact star_eq_zero.mp (star_mul_self_eq_zero.mp h0')
    have hins : insert V ℱ ∈ 𝒮 :=
      ⟨fun U hU ↦ hU.elim (fun h ↦ h ▸ hV_val) (fun h ↦ hℱ_val U h),
       fun U hU W hW hne ↦ hU.elim
         (fun hU' ↦ hW.elim (fun hW' ↦ absurd (hU'.trans hW'.symm) hne)
           (fun hW' ↦ hU' ▸ hV_orth W hW'))
         (fun hU' ↦ hW.elim
           (fun hW' ↦ hW' ▸ StarProjection.mul_eq_zero_symm_of_isStarProjection
             hV_pi.isStarProjection_mul_star_self
             (hℱ_val U hU').2.1.isStarProjection_mul_star_self (hV_orth U hU'))
           (fun hW' ↦ hℱ_orth hU' hW' hne))⟩
    have heq : insert V ℱ = ℱ := (hℱ_max.eq_of_le hins (Set.subset_insert V ℱ)).symm
    exact hV_not (heq ▸ Set.mem_insert V ℱ)
  exact ⟨ℱ, hℱ_val, hℱ_orth, hP_sup_eq⟩

private lemma exists_finite_abelian_decomp_of_popaIntertwinesIn {M A B : VonNeumannAlgebra H}
    {D : M → ℝ≥0∞} (hTM : StarProjection.IsTypeII1Factor M D)
    {τ : M →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState) (hfaith : τ.IsFaithful)
    (huw : IsUltraweakNormLimit τ) (ρ : StandardRep M τ K)
    {hAM : A ≤ M} {hBM : B ≤ M}
    (E : CStarConditionalExpectation (inclusion hBM))
    (hEτ : ∀ x : M, τ (inclusion hBM (E x)) = τ x)
    (hB : B.IsAbelian) (hint : PopaIntertwinesIn hAM hBM τ E) :
    ∃ (p' : basicAlgebra ρ hBM) (n : ℕ) (W : Fin n → basicAlgebra ρ hBM),
      IsStarProjection p' ∧ p' ≠ 0 ∧
      (∀ a : A, Commute p'.1 (ρ.L (inclusion hAM a))) ∧
      (∀ i, IsPartialIsometry (W i)) ∧
      (∀ i, StarProjection.ProjLe (star (W i) * W i) (jonesProjElem hτ ρ E hEτ)) ∧
      (∀ i, StarProjection.ProjLe (W i * star (W i)) p') ∧
      ∑ i : Fin n, W i * star (W i) = p' := by
  obtain ⟨p, C, hp, hp0, hC0, hpA, hbound⟩ :=
    exists_intertwining_proj_of_popaIntertwinesIn hτ hfaith huw ρ E hEτ hint
  let N := basicAlgebra ρ hBM
  let eB : N := jonesProjElem hτ ρ E hEτ
  obtain ⟨ℱ, hℱ_val, hℱ_orth, hP_sup_eq⟩ :=
    exists_exhausting_partialIsometry_family eB p hp
      (exists_partialIsometry_to_jonesProj_of_ne_zero hτ ρ E hEτ)
  -- Step 3: Extract `q_of U ∈ P(B)`, prove summability & countability of `ℱ`, cut off the tail.
  have hq_ex : ∀ U : ℱ, ∃ q : B, IsStarProjection q ∧
      (star U.1 * U.1).1 = ρ.L (inclusion hBM q) * jonesProj ρ hBM := fun U ↦
    (existsUnique_proj_le_jonesProjElem hτ hfaith huw ρ E hEτ
      (hℱ_val U.1 U.2).2.1.isStarProjection_star_mul_self (hℱ_val U.1 U.2).2.2.1).exists
  let q_of : ℱ → B := fun U ↦ (hq_ex U).choose
  have hq_proj (U : ℱ) : IsStarProjection (q_of U) := (hq_ex U).choose_spec.1
  have hq_eq (U : ℱ) : (star U.1 * U.1).1 = ρ.L (inclusion hBM (q_of U)) * jonesProj ρ hBM :=
    (hq_ex U).choose_spec.2
  let f : ℱ → ℝ := fun U ↦ (τ (inclusion hBM (q_of U))).re
  have hf_pos : ∀ U : ℱ, 0 < f U := fun U ↦ by
    have hq_ne : q_of U ≠ 0 := fun h0 ↦ (hℱ_val U.1 U.2).1 <| by
      have hsrc : star U.1 * U.1 = 0 := Subtype.ext <| by
        rw [hq_eq U, h0, map_zero, map_zero, zero_mul]; rfl
      exact star_mul_self_eq_zero.mp hsrc
    have hnn := (positiveLinearMap_map_proj_nonneg_im_zero τ
      ((hq_proj U).map (inclusion hBM))).1
    have him := (positiveLinearMap_map_proj_nonneg_im_zero τ
      ((hq_proj U).map (inclusion hBM))).2
    refine lt_of_le_of_ne hnn fun hzero ↦ hq_ne <| Subtype.ext <| ?_
    have hτ0 : τ (star (inclusion hBM (q_of U)) * inclusion hBM (q_of U)) = 0 := by
      have hsp := (hq_proj U).map (inclusion hBM)
      rw [hsp.isSelfAdjoint.star_eq, hsp.isIdempotentElem.eq]
      exact Complex.ext hzero.symm him
    exact congrArg (fun x : M ↦ x.1) (hfaith (inclusion hBM (q_of U)) hτ0)
  have hfin_bound : ∀ F : Finset ℱ, ∑ U ∈ F, f U ≤ C := fun F ↦ by
    let eF := F.equivFin
    let Uf : Fin F.card → N := fun i ↦ (eF.symm i).1.1
    let qf : Fin F.card → B := fun i ↦ q_of (eF.symm i).1
    have hb := hbound F.card Uf qf (fun i ↦ hq_proj _) (fun i ↦ hq_eq _)
      (fun i ↦ (hℱ_val _ (eF.symm i).1.2).2.2.2)
      (fun i j hij ↦ hℱ_orth (eF.symm i).1.2 (eF.symm j).1.2 fun heq ↦ hij <|
        eF.symm.injective (Subtype.ext (Subtype.ext heq)))
    have hsum_eq : ∑ U ∈ F, f U = ∑ i : Fin F.card, f (eF.symm i).1 := by
      rw [← Finset.sum_coe_sort F f]
      exact Fintype.sum_equiv eF (fun U : F ↦ f U.1) (fun i ↦ f (eF.symm i).1) fun U ↦ by
        simp [eF]
    rw [hsum_eq]
    exact hb
  have hsumm_f : Summable f := summable_of_sum_le (fun U ↦ le_of_lt (hf_pos U)) hfin_bound
  have hcnt_ℱ : Countable ℱ := by
    have hsupp : Function.support f = Set.univ := Set.eq_univ_of_forall fun U ↦ ne_of_gt (hf_pos U)
    have hcu : (Set.univ : Set ℱ).Countable := hsupp ▸ hsumm_f.countable_support
    exact Set.countable_univ_iff.mp hcu
  have hℱ_ne : Nonempty ℱ := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    apply hp0
    rw [← hP_sup_eq]
    apply Subtype.ext; ext ξ
    have hhas := projSupFamily_hasSum_of_pairwise_mul_eq_zero
      (p := fun U : ℱ ↦ U.1 * star U.1)
      (fun U ↦ (hℱ_val U.1 U.2).2.1.isStarProjection_mul_star_self)
      (fun U V hUV ↦ hℱ_orth U.2 V.2 (fun h ↦ hUV (Subtype.ext h))) ξ
    have h0 : HasSum (fun U : ℱ ↦ (U.1 * star U.1).1 ξ) 0 := hasSum_empty
    exact hhas.unique h0
  obtain ⟨U₀⟩ := hℱ_ne
  let ε : ℝ := f U₀
  have hε : 0 < ε := hf_pos U₀
  classical
  have hlim : Filter.Tendsto (fun F : Finset ℱ ↦ ∑ U ∈ F, f U)
      Filter.atTop (nhds (∑' U : ℱ, f U)) := hsumm_f.hasSum
  obtain ⟨F₁, hF₁⟩ := Metric.tendsto_atTop.mp hlim (ε / 2) (half_pos hε)
  let F₀ : Finset ℱ := insert U₀ F₁
  have hU₀_F₀ : U₀ ∈ F₀ := Finset.mem_insert_self U₀ F₁
  have htail_lt : (∑' U : ℱ, f U) - ∑ U ∈ F₀, f U < ε / 2 := by
    have hdist := hF₁ F₀ (Finset.subset_insert U₀ F₁)
    have hle := hsumm_f.sum_le_tsum F₀ fun U _ ↦ le_of_lt (hf_pos U)
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hle), neg_sub] at hdist
    exact hdist
  let Tail := {U : ℱ // U ∉ F₀}
  have hcnt_tail : Countable Tail := @Subtype.countable ℱ hcnt_ℱ _
  obtain ⟨enc, henc⟩ := @exists_injective_nat Tail hcnt_tail
  let q_nat_B : ℕ → B := fun n ↦ if h : ∃ U : Tail, enc U = n then q_of h.choose.1 else 0
  have hq_nat_proj : ∀ n : ℕ, IsStarProjection (q_nat_B n) := fun n ↦ by
    dsimp [q_nat_B]; split_ifs with h
    · exact hq_proj h.choose.1
    · exact ⟨by simp [IsIdempotentElem], by simp [IsSelfAdjoint]⟩
  have hq_nat_val : ∀ U : Tail, q_nat_B (enc U) = q_of U.1 := fun U ↦ by
    dsimp [q_nat_B]
    split_ifs with hex
    · exact congrArg (fun V : Tail ↦ q_of V.1) (henc hex.choose_spec)
    · exact absurd ⟨U, rfl⟩ hex
  let g : ℕ → ℝ := fun n ↦ (τ (inclusion hBM (q_nat_B n))).re
  have hg_nn : ∀ n : ℕ, 0 ≤ g n := fun n ↦
    (positiveLinearMap_map_proj_nonneg_im_zero τ ((hq_nat_proj n).map (inclusion hBM))).1
  have hg_fin_le : ∀ s : Finset ℕ, ∑ n ∈ s, g n ≤ (∑' U : ℱ, f U) - ∑ U ∈ F₀, f U := fun s ↦ by
    let s_hit := s.filter (fun n ↦ ∃ U : Tail, enc U = n)
    have hsum_hit : ∑ n ∈ s, g n = ∑ n ∈ s_hit, g n := by
      rw [← Finset.sum_filter_add_sum_filter_not s (fun n ↦ ∃ U : Tail, enc U = n) g]
      have hzero : ∑ n ∈ s.filter (fun n ↦ ¬ ∃ U : Tail, enc U = n), g n = 0 :=
        Finset.sum_eq_zero fun n hn ↦ by
          have hno : ¬ ∃ U : Tail, enc U = n := (Finset.mem_filter.mp hn).2
          dsimp [g, q_nat_B]
          split_ifs
          rw [map_zero, map_zero, Complex.zero_re]
      rw [hzero, add_zero]
    let inv (n : s_hit) : ℱ := ((Finset.mem_filter.mp n.2).2).choose.1
    let T_s : Finset ℱ := s_hit.attach.image inv
    have hinv_inj : Set.InjOn inv (s_hit.attach : Set s_hit) := by
      intro a _ b _ hab
      have ha := ((Finset.mem_filter.mp a.2).2).choose_spec
      have hb := ((Finset.mem_filter.mp b.2).2).choose_spec
      have hsub : ((Finset.mem_filter.mp a.2).2).choose =
          ((Finset.mem_filter.mp b.2).2).choose := Subtype.ext hab
      exact Subtype.ext (ha.symm.trans (congrArg enc hsub |>.trans hb))
    have hsum_T : ∑ n ∈ s_hit, g n = ∑ U ∈ T_s, f U := by
      rw [Finset.sum_image (fun a ha b hb h ↦ hinv_inj ha hb h), ← Finset.sum_attach s_hit g]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      have hex := (Finset.mem_filter.mp n.2).2
      dsimp [g, q_nat_B, inv, f]
      split_ifs
      rfl
    have hdisj : Disjoint F₀ T_s := Finset.disjoint_left.mpr fun U hUF hUT ↦ by
      obtain ⟨n, -, rfl⟩ := Finset.mem_image.mp hUT
      exact ((Finset.mem_filter.mp n.2).2).choose.2 hUF
    have hle_tsum := hsumm_f.sum_le_tsum (F₀ ∪ T_s) fun U _ ↦ le_of_lt (hf_pos U)
    rw [Finset.sum_union hdisj] at hle_tsum
    rw [hsum_hit, hsum_T]
    linarith
  have hsumm_g : Summable g := summable_of_sum_le hg_nn hg_fin_le
  have htsum_g_lt : ∑' n : ℕ, g n < ε / 2 :=
    (hsumm_g.tsum_le_of_sum_le hg_fin_le).trans_lt htail_lt
  let q_tail : B := projSupFamily q_nat_B
  have hq_tail_proj : IsStarProjection q_tail := isStarProjection_projSupFamily q_nat_B
  have hq_tail_coe : inclusion hBM q_tail = projSupFamily (fun n ↦ inclusion hBM (q_nat_B n)) :=
    Subtype.ext <| by
      change q_tail.1 = (projSupFamily (fun n ↦ inclusion hBM (q_nat_B n))).1
      rw [projSupFamily_def, projSupFamily_def]
      rfl
  have hq_tail_tr : (τ (inclusion hBM q_tail)).re < ε / 2 := by
    rw [hq_tail_coe]
    exact (trace_projSupFamily_le_tsum hTM hτ hfaith (fun n ↦ inclusion hBM (q_nat_B n))
      (fun n ↦ (hq_nat_proj n).map (inclusion hBM)) hsumm_g).trans_lt htsum_g_lt
  -- Step 4: Cut by `q' = q_of U₀ * (1 - q_tail)` and form the central projection `Rq' ∈ R(B)'`.
  have hcomm_B : ∀ b₁ b₂ : B, b₁ * b₂ = b₂ * b₁ := fun b₁ b₂ ↦ Subtype.ext (hB.comm b₁.2 b₂.2)
  let q' : B := q_of U₀ * (1 - q_tail)
  have hq'_proj : IsStarProjection q' := by
    have h1q := hq_tail_proj.one_sub
    refine ⟨?_, ?_⟩
    · rw [IsIdempotentElem, mul_assoc, ← mul_assoc (1 - q_tail) (q_of U₀),
        hcomm_B (1 - q_tail) (q_of U₀), mul_assoc (q_of U₀), ← mul_assoc (q_of U₀) (q_of U₀),
        (hq_proj U₀).isIdempotentElem.eq, h1q.isIdempotentElem.eq]
    · rw [IsSelfAdjoint, star_mul, h1q.isSelfAdjoint.star_eq, (hq_proj U₀).isSelfAdjoint.star_eq,
        hcomm_B (1 - q_tail) (q_of U₀)]
  have hq'_ne : q' ≠ 0 := fun h0 ↦ by
    have hsplit : q_of U₀ = q' + q_of U₀ * q_tail := by
      dsimp [q']; rw [mul_sub, mul_one, sub_add_cancel]
    have hprod_proj : IsStarProjection (q_of U₀ * q_tail) := by
      refine ⟨?_, ?_⟩
      · rw [IsIdempotentElem, mul_assoc, ← mul_assoc q_tail (q_of U₀),
          hcomm_B q_tail (q_of U₀), mul_assoc (q_of U₀), ← mul_assoc (q_of U₀) (q_of U₀),
          (hq_proj U₀).isIdempotentElem.eq, hq_tail_proj.isIdempotentElem.eq]
      · rw [IsSelfAdjoint, star_mul, hq_tail_proj.isSelfAdjoint.star_eq,
          (hq_proj U₀).isSelfAdjoint.star_eq, hcomm_B q_tail (q_of U₀)]
    have hle_tail : StarProjection.ProjLe (inclusion hBM (q_of U₀ * q_tail))
        (inclusion hBM q_tail) := by
      rw [StarProjection.projLe_iff, ← map_mul, mul_assoc, hq_tail_proj.isIdempotentElem.eq]
    have htr_prod : (τ (inclusion hBM (q_of U₀ * q_tail))).re ≤ (τ (inclusion hBM q_tail)).re :=
      positiveLinearMap_re_le_of_projLe τ (hprod_proj.map (inclusion hBM))
        (hq_tail_proj.map (inclusion hBM)) hle_tail
    have hε_eq : ε = (τ (inclusion hBM (q_of U₀ * q_tail))).re := by
      calc ε = (τ (inclusion hBM (q_of U₀))).re := rfl
        _ = (τ (inclusion hBM (q' + q_of U₀ * q_tail))).re := by rw [← hsplit]
        _ = (τ (inclusion hBM (q_of U₀ * q_tail))).re := by rw [h0, zero_add]
    linarith
  have hq_tail_kills : ∀ U : ℱ, U ∉ F₀ → q_of U * q' = 0 := fun U hU ↦ by
    have hle : StarProjection.ProjLe (q_of U) q_tail := by
      have hidx := projLe_projSupFamily_idx q_nat_B hq_nat_proj (enc ⟨U, hU⟩)
      rwa [hq_nat_val ⟨U, hU⟩] at hidx
    calc q_of U * q'
        = (q_of U * (1 - q_tail)) * q_of U₀ := by
          dsimp [q']; rw [hcomm_B (q_of U₀) (1 - q_tail), ← mul_assoc]
      _ = 0 := by rw [mul_sub, mul_one, hle.mul_eq, sub_self, zero_mul]
  let Rq' : N := ⟨ρ.R (inclusion hBM q'), (mem_basicAlgebra_iff hτ ρ hBM).mpr fun b ↦ by
    rw [Commute, SemiconjBy, ← ρ.R_mul, ← ρ.R_mul, ← map_mul, ← map_mul, hcomm_B b q']⟩
  have hRq'_cent : StarProjection.IsCentralStarProjection Rq' := by
    have hsp := ρ.isStarProjection_R hτ (hq'_proj.map (inclusion hBM))
    refine ⟨⟨Subtype.ext hsp.isIdempotentElem.eq, Subtype.ext hsp.isSelfAdjoint.star_eq⟩,
      fun T ↦ Subtype.ext ((mem_basicAlgebra_iff hτ ρ hBM).mp T.2 q').eq⟩
  let p' : N := Rq' * p
  have hp'_proj : IsStarProjection p' := isStarProjection_mul_central' hRq'_cent hp
  have hp'_A : ∀ a : A, Commute p'.1 (ρ.L (inclusion hAM a)) := fun a ↦
    ((ρ.commute_L_R (inclusion hAM a) (inclusion hBM q')).symm).mul_left (hpA a)
  let W (U : ℱ) : N := Rq' * U.1
  have hW_src : ∀ U : ℱ, (star (W U) * W U).1 =
      ρ.L (inclusion hBM (q_of U * q')) * jonesProj ρ hBM := fun U ↦ by
    have h1 : star (W U) * W U = (star U.1 * U.1) * Rq' := by
      dsimp [W]
      rw [star_mul, hRq'_cent.isStarProjection.isSelfAdjoint.star_eq, mul_assoc,
        ← mul_assoc Rq' Rq' U.1, hRq'_cent.isStarProjection.isIdempotentElem.eq,
        ← mul_assoc, hRq'_cent.mul_comm (star U.1), mul_assoc, hRq'_cent.mul_comm (star U.1 * U.1)]
    rw [congrArg Subtype.val h1, MulMemClass.coe_mul, hq_eq U]
    ext ξ
    refine ρ.denseRange.induction ?_
      (isClosed_eq ((ρ.L (inclusion hBM (q_of U)) * jonesProj ρ hBM) * Rq'.1).continuous
        (ρ.L (inclusion hBM (q_of U * q')) * jonesProj ρ hBM).continuous) ξ
    rintro _ ⟨x, rfl⟩
    change (ρ.L (inclusion hBM (q_of U)) * jonesProj ρ hBM) (ρ.R (inclusion hBM q') (ρ.L x ρ.Ω)) =
      ρ.L (inclusion hBM (q_of U * q')) (jonesProj ρ hBM (ρ.L x ρ.Ω))
    rw [ρ.R_apply_L, mul_apply_eq_comp, jonesProj_apply_L ρ E hEτ, jonesProj_apply_L ρ E hEτ,
      E.map_mul_right, ← mul_apply_eq_comp, ← map_mul, ← map_mul, hcomm_B (E x) q', ← mul_assoc,
      map_mul, map_mul, mul_apply_eq_comp]
  have hW_pi (U : ℱ) : IsPartialIsometry (W U) :=
    isPartialIsometry_of_star_mul_self_proj <| by
      have hsrc : star (W U) * W U = Rq' * (star U.1 * U.1) := by
        dsimp [W]
        rw [star_mul, hRq'_cent.isStarProjection.isSelfAdjoint.star_eq, mul_assoc,
          ← mul_assoc Rq' Rq' U.1, hRq'_cent.isStarProjection.isIdempotentElem.eq,
          ← mul_assoc, hRq'_cent.mul_comm (star U.1), mul_assoc]
      rw [hsrc]
      exact isStarProjection_mul_central' hRq'_cent
        (hℱ_val U.1 U.2).2.1.isStarProjection_star_mul_self
  have hW_rng (U : ℱ) : W U * star (W U) = Rq' * (U.1 * star U.1) := by
    dsimp [W]
    rw [star_mul, hRq'_cent.isStarProjection.isSelfAdjoint.star_eq, mul_assoc Rq' U.1,
      ← mul_assoc U.1 (star U.1) Rq', hRq'_cent.mul_comm (U.1 * star U.1), ← mul_assoc,
      hRq'_cent.isStarProjection.isIdempotentElem.eq]
  have hW_src_le (U : ℱ) : StarProjection.ProjLe (star (W U) * W U) eB := by
    rw [StarProjection.projLe_iff]; apply Subtype.ext
    rw [MulMemClass.coe_mul, hW_src U, jonesProjElem_coe, mul_assoc,
      (isStarProjection_jonesProj ρ hBM).isIdempotentElem.eq]
  have hW_zero_of_not_mem : ∀ U : ℱ, U ∉ F₀ → W U = 0 := fun U hU ↦ by
    apply star_mul_self_eq_zero.mp
    apply Subtype.ext
    rw [hW_src U, hq_tail_kills U hU, map_zero, map_zero, zero_mul]; rfl
  have hp'_sum : ∑ U ∈ F₀, W U * star (W U) = p' := by
    apply Subtype.ext; ext ξ
    have hhas := projSupFamily_hasSum_of_pairwise_mul_eq_zero
      (p := fun U : ℱ ↦ U.1 * star U.1)
      (fun U ↦ (hℱ_val U.1 U.2).2.1.isStarProjection_mul_star_self)
      (fun U V hUV ↦ hℱ_orth U.2 V.2 (fun h ↦ hUV (Subtype.ext h))) ξ
    rw [hP_sup_eq] at hhas
    have hhas' : HasSum (fun U : ℱ ↦ Rq'.1 ((U.1 * star U.1).1 ξ)) (p'.1 ξ) :=
      hhas.map Rq'.1 Rq'.1.continuous
    have hterm : ∀ U : ℱ, Rq'.1 ((U.1 * star U.1).1 ξ) = (W U * star (W U)).1 ξ := fun U ↦ by
      rw [hW_rng U]; rfl
    simp_rw [hterm] at hhas'
    have hfin : HasSum (fun U : ℱ ↦ (W U * star (W U)).1 ξ)
        (∑ U ∈ F₀, (W U * star (W U)).1 ξ) :=
      hasSum_sum_of_ne_finset_zero fun U hU ↦ by rw [hW_zero_of_not_mem U hU, zero_mul]; rfl
    have hsum_val : (∑ U ∈ F₀, W U * star (W U)).1 ξ = ∑ U ∈ F₀, (W U * star (W U)).1 ξ := by
      have h1 : (∑ U ∈ F₀, W U * star (W U)).1 = ∑ U ∈ F₀, (W U * star (W U)).1 :=
        map_sum N.toStarSubalgebra.subtype (fun U ↦ W U * star (W U)) F₀
      rw [h1, sum_apply]
    rw [hsum_val]
    exact hfin.unique hhas'
  have hp'_ne : p' ≠ 0 := fun h0 ↦ hq'_ne <| by
    have hWU₀ : W U₀ ≠ 0 := fun hW0 ↦ hq'_ne <| by
      have h1 := hW_src U₀
      rw [hW0, star_zero, zero_mul] at h1
      have h2 := DFunLike.congr_fun h1 ρ.Ω
      rw [mul_apply_eq_comp, jonesProj_apply_Ω] at h2
      have h3 : q_of U₀ * q' = q' := by
        dsimp [q']; rw [← mul_assoc, (hq_proj U₀).isIdempotentElem.eq]
      rw [h3] at h2
      have h4 : inclusion hBM q' = 0 :=
        ρ.L_apply_Ω_injective hfaith (by simpa [map_zero] using h2.symm)
      exact Subtype.ext (congrArg (fun x : M ↦ x.1) h4)
    have hprod : W U₀ * star (W U₀) = 0 := by
      have hle : StarProjection.ProjLe (W U₀ * star (W U₀)) p' := by
        rw [StarProjection.projLe_iff, hW_rng U₀, mul_assoc Rq' (U₀.1 * star U₀.1),
          ← mul_assoc (U₀.1 * star U₀.1) Rq' p, hRq'_cent.mul_comm (U₀.1 * star U₀.1),
          mul_assoc Rq' (U₀.1 * star U₀.1) p, ← mul_assoc Rq' Rq',
          hRq'_cent.isStarProjection.isIdempotentElem.eq, (hℱ_val U₀.1 U₀.2).2.2.2.mul_eq]
      rw [← hle.mul_eq, h0, mul_zero]
    exact absurd
      (star_eq_zero.mp (star_mul_self_eq_zero.mp (by simpa [star_star] using hprod))) hWU₀
  let eF₀ := F₀.equivFin
  refine ⟨p', F₀.card, fun i ↦ W (eF₀.symm i).1, hp'_proj, hp'_ne, hp'_A,
    fun i ↦ hW_pi _, fun i ↦ hW_src_le _, fun i ↦ ?_, ?_⟩
  · let U := (eF₀.symm i).1
    rw [StarProjection.projLe_iff, hW_rng U, mul_assoc Rq' (U.1 * star U.1),
      ← mul_assoc (U.1 * star U.1) Rq' p, hRq'_cent.mul_comm (U.1 * star U.1),
      mul_assoc Rq' (U.1 * star U.1) p, ← mul_assoc Rq' Rq',
      hRq'_cent.isStarProjection.isIdempotentElem.eq, (hℱ_val U.1 U.2).2.2.2.mul_eq]
  · rw [← hp'_sum, ← Finset.sum_coe_sort F₀ (fun U ↦ W U * star (W U))]
    exact (Fintype.sum_equiv eF₀ (fun U : F₀ ↦ W U.1 * star (W U.1))
      (fun i ↦ W (eF₀.symm i).1 * star (W (eF₀.symm i).1)) fun U ↦ by simp [eF₀]).symm

private lemma exists_abelian_proj_commuting_of_finite_decomp {M A B : VonNeumannAlgebra H}
    {τ : M →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState) (hfaith : τ.IsFaithful)
    (huw : IsUltraweakNormLimit τ) (ρ : StandardRep M τ K)
    {hAM : A ≤ M} {hBM : B ≤ M}
    (E : CStarConditionalExpectation (inclusion hBM))
    (hEτ : ∀ x : M, τ (inclusion hBM (E x)) = τ x)
    (hA : A.IsAbelian) (hB : B.IsAbelian)
    (p' : basicAlgebra ρ hBM) (n : ℕ) (W : Fin n → basicAlgebra ρ hBM)
    (hp'_proj : IsStarProjection p') (hp'_ne : p' ≠ 0)
    (hp'_A : ∀ a : A, Commute p'.1 (ρ.L (inclusion hAM a)))
    (hW_pi : ∀ i, IsPartialIsometry (W i))
    (hW_src_le : ∀ i, StarProjection.ProjLe (star (W i) * W i) (jonesProjElem hτ ρ E hEτ))
    (hW_rng_le : ∀ i, StarProjection.ProjLe (W i * star (W i)) p')
    (hp'_sum : ∑ i : Fin n, W i * star (W i) = p') :
    ∃ P₁' : basicAlgebra ρ hBM,
      P₁' ≠ 0 ∧ StarProjection.IsAbelianProjection P₁' ∧
      ∀ a : A, Commute P₁'.1 (ρ.L (inclusion hAM a)) := by
  let N := basicAlgebra ρ hBM
  let eB : N := jonesProjElem hτ ρ E hEτ
  have heB : IsStarProjection eB := isStarProjection_jonesProjElem hτ ρ E hEτ
  have heB_ab : StarProjection.IsAbelianProjection eB :=
    isAbelianProjection_jonesProjElem hτ hfaith huw ρ E hEτ hB
  -- Step 5: Corner `N₀ = p' N p'`, faithful tracial `Φ`, abelian sum, MASA `D₀`.
  have hp'1 : IsStarProjection p'.1 := isStarProjection_coe_val'' hp'_proj
  let N₀ := cornerVonNeumannAlgebra N p'.2 hp'1
  have hlift_p' : ∀ S : cornerSubspace p'.1 →L[ℂ] cornerSubspace p'.1,
      p'.1 * liftCornerOp p'.1 S = liftCornerOp p'.1 S ∧
      liftCornerOp p'.1 S * p'.1 = liftCornerOp p'.1 S := fun S ↦
    ⟨Eq.trans (congrArg (· * _) (liftCornerOp_one hp'1).symm) (by rw [← liftCornerOp_mul, one_mul]),
     Eq.trans (congrArg (_ * ·) (liftCornerOp_one hp'1).symm) (by rw [← liftCornerOp_mul, mul_one])⟩
  have _ : Nontrivial N₀ := ⟨⟨1, 0, fun h ↦ hp'_ne <| Subtype.ext <| by
    have h1 := congrArg (fun x : N₀ ↦ liftCornerOp p'.1 x.1) h
    simpa [liftCornerOp_one hp'1, liftCornerOp_zero] using h1⟩⟩
  let liftM (S : N₀) : N := ⟨liftCornerOp p'.1 S.1, S.2⟩
  have hliftM_zero : liftM 0 = 0 := Subtype.ext (liftCornerOp_zero p'.1)
  have hliftM_add (S₁ S₂ : N₀) : liftM (S₁ + S₂) = liftM S₁ + liftM S₂ :=
    Subtype.ext (liftCornerOp_add p'.1 S₁.1 S₂.1)
  have hliftM_smul (c : ℂ) (S : N₀) : liftM (c • S) = c • liftM S :=
    Subtype.ext (liftCornerOp_smul p'.1 c S.1)
  have hliftM_mul (S₁ S₂ : N₀) : liftM (S₁ * S₂) = liftM S₁ * liftM S₂ :=
    Subtype.ext (liftCornerOp_mul p'.1 S₁.1 S₂.1)
  have hliftM_star (S : N₀) : liftM (star S) = star (liftM S) :=
    Subtype.ext (liftCornerOp_star p'.1 S.1)
  have hliftM_sub (S₁ S₂ : N₀) : liftM (S₁ - S₂) = liftM S₁ - liftM S₂ := Subtype.ext <| by
    change liftCornerOp p'.1 (S₁.1 - S₂.1) = liftCornerOp p'.1 S₁.1 - liftCornerOp p'.1 S₂.1
    rw [sub_eq_add_neg, sub_eq_add_neg, liftCornerOp_add, ← neg_one_smul ℂ S₂.1,
      liftCornerOp_smul, neg_one_smul]
  have hW_eB (i : Fin n) : W i * eB = W i := by
    calc W i * eB = (W i * (star (W i) * W i)) * eB := by
          rw [← mul_assoc, (hW_pi i).mul_star_mul_self]
      _ = W i * ((star (W i) * W i) * eB) := mul_assoc _ _ _
      _ = W i * (star (W i) * W i) := by rw [(hW_src_le i).mul_eq]
      _ = W i := by rw [← mul_assoc, (hW_pi i).mul_star_mul_self]
  have hWstar_eB (i : Fin n) : eB * star (W i) = star (W i) := by
    have h := congrArg star (hW_eB i)
    simpa [star_mul, heB.isSelfAdjoint.star_eq] using h
  let Φ : N₀ →ₚ[ℂ] ℂ :=
    { toFun := fun T ↦ ∑ i : Fin n, ⟪(W i).1 ρ.Ω, (liftM T).1 ((W i).1 ρ.Ω)⟫_ℂ
      map_add' := fun T₁ T₂ ↦ by
        simp only [hliftM_add, AddMemClass.coe_add, add_apply, inner_add_right,
          Finset.sum_add_distrib]
      map_smul' := fun c T ↦ by
        simp only [hliftM_smul, SetLike.val_smul, smul_apply, inner_smul_right,
          ← Finset.mul_sum, RingHom.id_apply, smul_eq_mul]
      monotone' := fun T₁ T₂ hT ↦ by
        rw [← sub_nonneg, ← Finset.sum_sub_distrib]
        refine Finset.sum_nonneg fun i _ ↦ ?_
        rw [← inner_sub_right, ← sub_apply]
        have hsub : (liftM T₂).1 - (liftM T₁).1 = liftCornerOp p'.1 (T₂.1 - T₁.1) := by
          simpa [liftM] using (congrArg Subtype.val (hliftM_sub T₂ T₁)).symm
        rw [hsub]
        have hpos : (liftCornerOp p'.1 (T₂.1 - T₁.1)).IsPositive :=
          ContinuousLinearMap.nonneg_iff_isPositive.mp
            (liftCornerOp_nonneg (sub_nonneg.mpr (Subtype.coe_le_coe.mpr hT)))
        exact hpos.inner_nonneg_right ((W i).1 ρ.Ω) }
  have hΦ_tr : ∀ T₁ T₂ : N₀, Φ (T₁ * T₂) = Φ (T₂ * T₁) := fun T₁ T₂ ↦ by
    have hterm_eq : ∀ (S₁ S₂ : N₀),
        Φ (S₁ * S₂) = ∑ i : Fin n, ∑ j : Fin n,
          ⟪ρ.Ω, ((star (W i) * liftM S₁ * W j) * (star (W j) * liftM S₂ * W i)).1 ρ.Ω⟫_ℂ := by
      intro S₁ S₂
      change ∑ i : Fin n, ⟪(W i).1 ρ.Ω, (liftM (S₁ * S₂)).1 ((W i).1 ρ.Ω)⟫_ℂ = _
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hmid : liftM (S₁ * S₂) = liftM S₁ * p' * liftM S₂ := by
        rw [hliftM_mul]; apply Subtype.ext; simp only [MulMemClass.coe_mul, liftM]
        rw [(hlift_p' S₁.1).2]
      rw [hmid, ← hp'_sum, Finset.mul_sum, Finset.sum_mul]
      have hcoe_sum : (∑ j : Fin n, liftM S₁ * (W j * star (W j)) * liftM S₂).1 =
          ∑ j : Fin n, (liftM S₁ * (W j * star (W j)) * liftM S₂).1 :=
        map_sum N.toStarSubalgebra.subtype _ Finset.univ
      rw [hcoe_sum, sum_apply, inner_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_right,
        ← ContinuousLinearMap.star_eq_adjoint]
      congr 1
    have hpair : ∀ (S₁ S₂ : N₀) (i j : Fin n),
        ⟪ρ.Ω, ((star (W i) * liftM S₁ * W j) * (star (W j) * liftM S₂ * W i)).1 ρ.Ω⟫_ℂ =
          ⟪ρ.Ω, ((star (W j) * liftM S₂ * W i) * (star (W i) * liftM S₁ * W j)).1 ρ.Ω⟫_ℂ := by
      intro S₁ S₂ i j
      obtain ⟨c, hc, -⟩ := existsUnique_jonesProj_mul_mul_jonesProj hτ hfaith huw ρ E hEτ
        (star (W i) * liftM S₁ * W j).2
      obtain ⟨d, hd, -⟩ := existsUnique_jonesProj_mul_mul_jonesProj hτ hfaith huw ρ E hEτ
        (star (W j) * liftM S₂ * W i).2
      have hc' : (star (W i) * liftM S₁ * W j).1 = ρ.L (inclusion hBM c) * jonesProj ρ hBM := by
        have h1 : eB * (star (W i) * liftM S₁ * W j) * eB = star (W i) * liftM S₁ * W j := by
          simp only [mul_assoc, hW_eB j]; rw [← mul_assoc eB, hWstar_eB i]
        rw [← congrArg Subtype.val h1]; exact hc
      have hd' : (star (W j) * liftM S₂ * W i).1 = ρ.L (inclusion hBM d) * jonesProj ρ hBM := by
        have h1 : eB * (star (W j) * liftM S₂ * W i) * eB = star (W j) * liftM S₂ * W i := by
          simp only [mul_assoc, hW_eB i]; rw [← mul_assoc eB, hWstar_eB j]
        rw [← congrArg Subtype.val h1]; exact hd
      have heval : ∀ b₁ b₂ : B,
          ⟪ρ.Ω, ((ρ.L (inclusion hBM b₁) * jonesProj ρ hBM) *
            (ρ.L (inclusion hBM b₂) * jonesProj ρ hBM)) ρ.Ω⟫_ℂ =
            τ (inclusion hBM b₁ * inclusion hBM b₂) := fun b₁ b₂ ↦ by
        change ⟪ρ.Ω, ρ.L (inclusion hBM b₁)
          (jonesProj ρ hBM (ρ.L (inclusion hBM b₂) (jonesProj ρ hBM ρ.Ω)))⟫_ℂ = _
        rw [jonesProj_apply_Ω, jonesProj_apply_L_sub ρ hBM b₂, ← mul_apply_eq_comp, ← map_mul]
        have h1 : ⟪ρ.Ω, ρ.L (inclusion hBM b₁ * inclusion hBM b₂) ρ.Ω⟫_ℂ =
            ⟪ρ.L 1 ρ.Ω, ρ.L (inclusion hBM b₁ * inclusion hBM b₂) ρ.Ω⟫_ℂ := by
          rw [ρ.L_one_apply_Ω]
        rw [h1, ρ.inner_eq, star_one, one_mul]
      have hmul12 : ((star (W i) * liftM S₁ * W j) * (star (W j) * liftM S₂ * W i)).1 =
          (star (W i) * liftM S₁ * W j).1 * (star (W j) * liftM S₂ * W i).1 := rfl
      have hmul21 : ((star (W j) * liftM S₂ * W i) * (star (W i) * liftM S₁ * W j)).1 =
          (star (W j) * liftM S₂ * W i).1 * (star (W i) * liftM S₁ * W j).1 := rfl
      rw [hmul12, hmul21, hc', hd', heval c d, heval d c, hτ.map_mul_comm]
    rw [hterm_eq T₁ T₂, hterm_eq T₂ T₁, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hpair T₁ T₂ j i
  have hΦ_faith : Φ.IsFaithful := fun T h0 ↦ by
    have hsum0 : ∑ i : Fin n, ‖(liftM T * W i).1 ρ.Ω‖ ^ 2 = 0 := by
      have hre := congrArg Complex.re h0
      change (∑ i : Fin n, ⟪(W i).1 ρ.Ω, (liftM (star T * T)).1 ((W i).1 ρ.Ω)⟫_ℂ).re = 0 at hre
      rw [Complex.re_sum] at hre
      rw [← hre]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hliftM_mul, hliftM_star]
      have h1 : ⟪(W i).1 ρ.Ω, ((star (liftM T) * liftM T).1 ((W i).1 ρ.Ω))⟫_ℂ =
          ⟪(liftM T * W i).1 ρ.Ω, (liftM T * W i).1 ρ.Ω⟫_ℂ := by
        rw [MulMemClass.coe_mul, mul_apply_eq_comp, StarMemClass.coe_star,
          ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
        rfl
      rw [h1, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
        Complex.ofReal_re]
    have hkill : ∀ i : Fin n, (liftM T * W i).1 ρ.Ω = 0 := fun i ↦ by
      have hsq : ‖(liftM T * W i).1 ρ.Ω‖ ^ 2 = 0 := by
        have hle := Finset.single_le_sum (f := fun j : Fin n ↦ ‖(liftM T * W j).1 ρ.Ω‖ ^ 2)
          (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
        linarith [sq_nonneg ‖(liftM T * W i).1 ρ.Ω‖]
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    have hkill_W : ∀ i : Fin n, liftM T * W i = 0 := fun i ↦ by
      have hkill_eB : (liftM T * W i) * eB = 0 := by
        apply Subtype.ext; ext ξ
        have hsub : (LinearMap.range (jonesLin ρ hBM) : Set K) ⊆
            {v : K | (liftM T * W i).1 v = 0} := by
          rintro _ ⟨b, rfl⟩
          change (liftM T * W i).1 (ρ.L (inclusion hBM b) ρ.Ω) = 0
          rw [← ρ.R_apply_Ω]
          have hcomm := DFunLike.congr_fun
            ((mem_basicAlgebra_iff hτ ρ hBM).mp (liftM T * W i).2 b).eq ρ.Ω
          rw [mul_apply_eq_comp, mul_apply_eq_comp] at hcomm
          rw [hcomm, hkill i, map_zero]
        have hclosed : IsClosed {v : K | (liftM T * W i).1 v = 0} :=
          isClosed_eq (liftM T * W i).1.continuous continuous_const
        have hmem : jonesProj ρ hBM ξ ∈ jonesSubspace ρ hBM :=
          Submodule.starProjection_apply_mem _ ξ
        exact closure_minimal hsub hclosed hmem
      calc liftM T * W i = liftM T * (W i * eB) := by rw [hW_eB i]
        _ = (liftM T * W i) * eB := (mul_assoc _ _ _).symm
        _ = 0 := hkill_eB
    have hlift0 : liftM T = 0 := by
      have h1 : liftM T = liftM T * p' := Subtype.ext (hlift_p' T.1).2.symm
      rw [h1, ← hp'_sum, Finset.mul_sum]
      exact Finset.sum_eq_zero fun i _ ↦ by rw [← mul_assoc, hkill_W i, zero_mul]
    apply Subtype.ext
    exact Function.LeftInverse.injective (compressOp_liftCornerOp p'.1) <| by
      simpa [liftM, liftCornerOp_zero] using congrArg Subtype.val hlift0
  -- Finite family of abelian projections in `N₀` summing to `1`.
  let e₀ : Fin n → N₀ := fun i ↦
    ⟨compressOp p'.1 (W i * star (W i)).1,
      compressOp_mem_cornerVonNeumannAlgebra p'.2 hp'1 (W i * star (W i)).2⟩
  have he₀_lift (i : Fin n) : liftM (e₀ i) = W i * star (W i) := by
    have hle := hW_rng_le i
    apply Subtype.ext
    change liftCornerOp p'.1 (compressOp p'.1 (W i * star (W i)).1) = (W i * star (W i)).1
    rw [liftCornerOp_compressOp hp'1]
    have h1 := congrArg Subtype.val
      (hle.mul_eq_right (hW_pi i).isStarProjection_mul_star_self hp'_proj)
    have h2 := congrArg Subtype.val hle.mul_eq
    change p'.1 * (W i * star (W i)).1 = (W i * star (W i)).1 at h1
    change (W i * star (W i)).1 * p'.1 = (W i * star (W i)).1 at h2
    rw [h1, h2]
  have he₀_ab (i : Fin n) : StarProjection.IsAbelianProjection (e₀ i) := by
    have hWU_ab : StarProjection.IsAbelianProjection (W i * star (W i)) :=
      isAbelianProjection_of_murrayVonNeumannEquiv
        (isAbelianProjection_of_projLe heB_ab (hW_pi i).isStarProjection_star_mul_self
          (hW_src_le i))
        (hW_pi i).isStarProjection_mul_star_self
        ⟨star (W i), by rw [star_star], by rw [star_star]⟩
    refine ⟨⟨?_, ?_⟩, fun x y ↦ ?_⟩
    · apply Subtype.ext; apply Function.LeftInverse.injective (compressOp_liftCornerOp p'.1)
      change liftCornerOp p'.1 ((e₀ i).1 * (e₀ i).1) = liftCornerOp p'.1 (e₀ i).1
      rw [liftCornerOp_mul]
      have hl : liftCornerOp p'.1 (e₀ i).1 = (W i * star (W i)).1 :=
        congrArg Subtype.val (he₀_lift i)
      rw [hl]
      exact congrArg Subtype.val (hW_pi i).isStarProjection_mul_star_self.isIdempotentElem.eq
    · apply Subtype.ext; apply Function.LeftInverse.injective (compressOp_liftCornerOp p'.1)
      change liftCornerOp p'.1 (star (e₀ i).1) = liftCornerOp p'.1 (e₀ i).1
      rw [liftCornerOp_star]
      have hl : liftCornerOp p'.1 (e₀ i).1 = (W i * star (W i)).1 :=
        congrArg Subtype.val (he₀_lift i)
      rw [hl]
      exact congrArg Subtype.val (hW_pi i).isStarProjection_mul_star_self.isSelfAdjoint.star_eq
    · apply Subtype.ext; apply Function.LeftInverse.injective (compressOp_liftCornerOp p'.1)
      have h := hWU_ab.corner_mul_comm (liftM x) (liftM y)
      have hl : liftCornerOp p'.1 (e₀ i).1 = (W i * star (W i)).1 :=
        congrArg Subtype.val (he₀_lift i)
      simpa [liftM, hl, liftCornerOp_mul] using congrArg Subtype.val h
  have he₀_sum : ∑ i : Fin n, e₀ i = 1 := by
    have hlift_sum : ∀ s : Finset (Fin n),
        liftM (∑ i ∈ s, e₀ i) = ∑ i ∈ s, W i * star (W i) := fun s ↦ by
      refine Finset.induction_on s ?_ fun i s' hi ih ↦ ?_
      · rw [Finset.sum_empty, Finset.sum_empty, hliftM_zero]
      · rw [Finset.sum_insert hi, Finset.sum_insert hi, hliftM_add, he₀_lift i, ih]
    have hsum1 : liftM (∑ i : Fin n, e₀ i) = p' := (hlift_sum Finset.univ).trans hp'_sum
    apply Subtype.ext; apply Function.LeftInverse.injective (compressOp_liftCornerOp p'.1)
    have h1 : liftCornerOp p'.1 (1 : N₀).1 = p'.1 := liftCornerOp_one hp'1
    exact (congrArg Subtype.val hsum1).trans h1.symm
  -- Compress `L(A)` into `N₀` and extend to a MASA `D₀` of `N₀`.
  let S_A : Set (cornerSubspace p'.1 →L[ℂ] cornerSubspace p'.1) :=
    Set.range fun a : A ↦ compressOp p'.1 (ρ.L (inclusion hAM a))
  let A₀ : VonNeumannAlgebra (cornerSubspace p'.1) := adjoin S_A
  have hA₀_le : A₀ ≤ N₀ := adjoin_le_iff.mpr <| by
    rintro _ ⟨a, rfl⟩
    exact compressOp_mem_cornerVonNeumannAlgebra p'.2 hp'1 (L_mem_basicAlgebra hτ ρ hBM _)
  have hA₀_ab : A₀.IsAbelian := by
    have hS_star : star S_A ⊆ S_A := by
      rintro x ⟨a, ha⟩
      refine ⟨star a, ?_⟩
      apply Function.LeftInverse.injective (compressOp_liftCornerOp p'.1)
      dsimp only at ha ⊢
      have hst : star (liftCornerOp p'.1 x) = p'.1 * ρ.L (inclusion hAM a) * p'.1 := by
        rw [← liftCornerOp_star, ← ha, liftCornerOp_compressOp hp'1]
      rw [liftCornerOp_compressOp hp'1, map_star, map_star]
      have hst' := congrArg star hst
      rw [star_star, star_mul, star_mul, hp'1.isSelfAdjoint.star_eq, ← mul_assoc] at hst'
      exact hst'.symm
    rw [isAbelian_iff, adjoin_le_iff]
    rintro _ ⟨a, rfl⟩
    rw [coe_commutant_adjoin, Set.union_eq_left.mpr hS_star]
    rintro _ ⟨b, rfl⟩
    apply Function.LeftInverse.injective (compressOp_liftCornerOp p'.1)
    rw [liftCornerOp_mul, liftCornerOp_mul, liftCornerOp_compressOp hp'1,
      liftCornerOp_compressOp hp'1]
    have hpa := (hp'_A a).eq
    have hpb := (hp'_A b).eq
    have hab : ρ.L (inclusion hAM a) * ρ.L (inclusion hAM b) =
        ρ.L (inclusion hAM b) * ρ.L (inclusion hAM a) := by
      rw [← map_mul, ← map_mul, ← map_mul, ← map_mul,
        show a * b = b * a from Subtype.ext (hA.comm a.2 b.2)]
    calc p'.1 * ρ.L (inclusion hAM b) * p'.1 * (p'.1 * ρ.L (inclusion hAM a) * p'.1)
        = p'.1 * (ρ.L (inclusion hAM b) * ρ.L (inclusion hAM a)) * p'.1 := by
          simp only [mul_assoc, ← hpa, ← hpb]
          simp only [← mul_assoc, hp'1.isIdempotentElem.eq]
      _ = p'.1 * (ρ.L (inclusion hAM a) * ρ.L (inclusion hAM b)) * p'.1 := by rw [hab]
      _ = p'.1 * ρ.L (inclusion hAM a) * p'.1 * (p'.1 * ρ.L (inclusion hAM b) * p'.1) := by
          simp only [mul_assoc, ← hpa, ← hpb]
          simp only [← mul_assoc, hp'1.isIdempotentElem.eq]
  obtain ⟨D₀, hA₀D₀, hD₀_masa⟩ := exists_masa_of_isAbelian hA₀_le hA₀_ab
  obtain ⟨P₁, hP₁D₀, hP₁_ab, hP₁0⟩ :=
    exists_abelian_proj_in_masa_of_abelian_sum hΦ_tr hΦ_faith e₀ he₀_ab he₀_sum hD₀_masa
  -- Step 6: Lift `P₁` to `P₁' ∈ R(B)' ∩ L(A)'` and map into `eB` via MvN equivalence.
  let P₁' : N := liftM P₁
  have hP₁'_ne : P₁' ≠ 0 := fun h0 ↦ hP₁0 <| Subtype.ext <|
    Function.LeftInverse.injective (compressOp_liftCornerOp p'.1) <| by
      simpa [P₁', liftM, liftCornerOp_zero] using congrArg Subtype.val h0
  have hP₁'_proj : IsStarProjection P₁' :=
    ⟨by rw [IsIdempotentElem, ← hliftM_mul, hP₁_ab.isStarProjection.isIdempotentElem.eq],
     by rw [IsSelfAdjoint, ← hliftM_star, hP₁_ab.isStarProjection.isSelfAdjoint.star_eq]⟩
  have hP₁'_ab : StarProjection.IsAbelianProjection P₁' := by
    refine ⟨hP₁'_proj, fun x y ↦ ?_⟩
    let xC : N₀ := ⟨compressOp p'.1 x.1, compressOp_mem_cornerVonNeumannAlgebra p'.2 hp'1 x.2⟩
    let yC : N₀ := ⟨compressOp p'.1 y.1, compressOp_mem_cornerVonNeumannAlgebra p'.2 hp'1 y.2⟩
    have hrc (w : N) : P₁' * w * P₁' =
        liftM (P₁ * ⟨compressOp p'.1 w.1,
          compressOp_mem_cornerVonNeumannAlgebra p'.2 hp'1 w.2⟩ * P₁) :=
      Subtype.ext <| by
        change liftCornerOp p'.1 P₁.1 * w.1 * liftCornerOp p'.1 P₁.1 =
          liftCornerOp p'.1 (P₁.1 * compressOp p'.1 w.1 * P₁.1)
        rw [liftCornerOp_mul, liftCornerOp_mul, liftCornerOp_compressOp hp'1,
          ← mul_assoc (liftCornerOp p'.1 P₁.1) (p'.1 * w.1) p'.1,
          ← mul_assoc (liftCornerOp p'.1 P₁.1) p'.1 w.1, (hlift_p' P₁.1).2,
          mul_assoc (liftCornerOp p'.1 P₁.1 * w.1) p'.1, (hlift_p' P₁.1).1]
    rw [hrc x, hrc y, ← hliftM_mul, ← hliftM_mul, hP₁_ab.corner_mul_comm xC yC]
  have hP₁'_comm_A : ∀ a : A, Commute P₁'.1 (ρ.L (inclusion hAM a)) := fun a ↦ by
    have ha_mem : compressOp p'.1 (ρ.L (inclusion hAM a)) ∈ D₀ :=
      hA₀D₀ (subset_adjoin S_A ⟨a, rfl⟩)
    have hcomm_D : P₁.1 * compressOp p'.1 (ρ.L (inclusion hAM a)) =
        compressOp p'.1 (ρ.L (inclusion hAM a)) * P₁.1 := hD₀_masa.isAbelian.comm hP₁D₀ ha_mem
    have hlift_eq := congrArg (liftCornerOp p'.1) hcomm_D
    rw [liftCornerOp_mul, liftCornerOp_mul, liftCornerOp_compressOp hp'1] at hlift_eq
    rw [Commute, SemiconjBy]
    calc P₁'.1 * ρ.L (inclusion hAM a)
        = liftCornerOp p'.1 P₁.1 * ρ.L (inclusion hAM a) := rfl
      _ = liftCornerOp p'.1 P₁.1 * (p'.1 * ρ.L (inclusion hAM a) * p'.1) := by
          symm
          rw [mul_assoc p'.1, ← (hp'_A a).eq, ← mul_assoc p'.1 p'.1, hp'1.isIdempotentElem.eq,
            ← mul_assoc, (hlift_p' P₁.1).2]
      _ = (p'.1 * ρ.L (inclusion hAM a) * p'.1) * liftCornerOp p'.1 P₁.1 := hlift_eq
      _ = ρ.L (inclusion hAM a) * P₁'.1 := by
          rw [mul_assoc (p'.1 * ρ.L (inclusion hAM a)) p'.1, (hlift_p' P₁.1).1,
            (hp'_A a).eq, mul_assoc (ρ.L (inclusion hAM a)) p'.1, (hlift_p' P₁.1).1]
  exact ⟨P₁', hP₁'_ne, hP₁'_ab, hP₁'_comm_A⟩

private lemma exists_intertwining_vector_of_abelian_proj {M A B : VonNeumannAlgebra H}
    {τ : M →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState) (hfaith : τ.IsFaithful)
    (huw : IsUltraweakNormLimit τ) (ρ : StandardRep M τ K)
    {hAM : A ≤ M} {hBM : B ≤ M}
    (E : CStarConditionalExpectation (inclusion hBM))
    (hEτ : ∀ x : M, τ (inclusion hBM (E x)) = τ x) (hB : B.IsAbelian)
    (P₁' : basicAlgebra ρ hBM) (hP₁'_ne : P₁' ≠ 0)
    (hP₁'_ab : StarProjection.IsAbelianProjection P₁')
    (hP₁'_comm_A : ∀ a : A, Commute P₁'.1 (ρ.L (inclusion hAM a))) :
    ∃ (q₁ : B) (θ : A →⋆ₙₐ[ℂ] B) (ξ : K),
      IsStarProjection q₁ ∧ q₁ ≠ 0 ∧ θ 1 = q₁ ∧ ξ ≠ 0 ∧
      ρ.R (inclusion hBM q₁) ξ = ξ ∧
      ∀ a : A, ρ.L (inclusion hAM a) ξ = ρ.R (inclusion hBM (θ a)) ξ := by
  let N := basicAlgebra ρ hBM
  let eB : N := jonesProjElem hτ ρ E hEτ
  have heB : IsStarProjection eB := isStarProjection_jonesProjElem hτ ρ E hEτ
  have heB_ab : StarProjection.IsAbelianProjection eB :=
    isAbelianProjection_jonesProjElem hτ hfaith huw ρ E hEτ hB
  have hcs_le : StarProjection.ProjLe (centralSupport N P₁') (centralSupport N eB) := by
    rw [centralSupport_jonesProjElem_eq_one hτ ρ E hEτ, StarProjection.projLe_iff, mul_one]
  obtain ⟨V₀, hV₀_src, hV₀_rng⟩ :=
    murrayVonNeumannEquiv_of_abelian_centralSupport N heB_ab hP₁'_ab hcs_le
  let U₀ : N := star V₀
  have hU₀_rng : U₀ * star U₀ = P₁' := by dsimp [U₀]; rw [star_star]; exact hV₀_src
  have hU₀_src : star U₀ * U₀ = centralSupport N P₁' * eB := by
    dsimp [U₀]; rw [star_star]; exact hV₀_rng
  have hU₀_src_le : StarProjection.ProjLe (star U₀ * U₀) eB := by
    rw [StarProjection.projLe_iff, hU₀_src, mul_assoc, heB.isIdempotentElem.eq]
  have hU₀_src_proj : IsStarProjection (star U₀ * U₀) := by
    rw [hU₀_src]
    exact isStarProjection_mul_central' (isCentralStarProjection_centralSupport N P₁') heB
  have hU₀_pi : IsPartialIsometry U₀ :=
    isPartialIsometry_of_star_mul_self_proj hU₀_src_proj
  have hU₀_eB : U₀ * eB = U₀ := by
    calc U₀ * eB = (U₀ * (star U₀ * U₀)) * eB := by rw [← mul_assoc, hU₀_pi.mul_star_mul_self]
      _ = U₀ * ((star U₀ * U₀) * eB) := mul_assoc _ _ _
      _ = U₀ * (star U₀ * U₀) := by rw [hU₀_src_le.mul_eq]
      _ = U₀ := by rw [← mul_assoc, hU₀_pi.mul_star_mul_self]
  have hU₀star_eB : eB * star U₀ = star U₀ := by
    have h := congrArg star hU₀_eB
    simpa [star_mul, heB.isSelfAdjoint.star_eq] using h
  obtain ⟨q₁, ⟨hq₁_proj, hq₁_eq⟩, hq₁_uniq⟩ :=
    existsUnique_proj_le_jonesProjElem hτ hfaith huw ρ E hEτ hU₀_src_proj hU₀_src_le
  have hq₁_ne : q₁ ≠ 0 := fun h0 ↦ hP₁'_ne <| by
    have hsrc0 : star U₀ * U₀ = 0 := Subtype.ext <| by
      rw [hq₁_eq, h0, map_zero, map_zero, zero_mul]; rfl
    have hU₀0 : U₀ = 0 := star_mul_self_eq_zero.mp hsrc0
    rw [← hU₀_rng, hU₀0, zero_mul]
  -- Step 7: Define `θ : A →⋆ₙₐ[ℂ] B` and `ξ := U₀.1 ρ.Ω`.
  have hθ_ex : ∀ a : A, ∃! b : B,
      (star U₀).1 * ρ.L (inclusion hAM a) * U₀.1 = ρ.L (inclusion hBM b) * jonesProj ρ hBM := by
    intro a
    let La : N := ⟨ρ.L (inclusion hAM a), L_mem_basicAlgebra hτ ρ hBM _⟩
    have hcorner : eB * (star U₀ * La * U₀) * eB = star U₀ * La * U₀ := by
      simp only [mul_assoc, hU₀_eB]; rw [← mul_assoc eB, hU₀star_eB]
    have hcorner' : jonesProj ρ hBM * (star U₀ * La * U₀).1 * jonesProj ρ hBM =
        (star U₀).1 * ρ.L (inclusion hAM a) * U₀.1 := congrArg Subtype.val hcorner
    obtain ⟨b, hb, hbu⟩ :=
      existsUnique_jonesProj_mul_mul_jonesProj hτ hfaith huw ρ E hEτ (star U₀ * La * U₀).2
    refine ⟨b, ?_, fun b' hb' ↦ hbu b' ?_⟩
    · dsimp only; rw [← hcorner']; exact hb
    · dsimp only at hb' ⊢; rw [hcorner']; exact hb'
  let θ_fun (a : A) : B := (hθ_ex a).choose
  have hθ_eq (a : A) : (star U₀).1 * ρ.L (inclusion hAM a) * U₀.1 =
      ρ.L (inclusion hBM (θ_fun a)) * jonesProj ρ hBM := (hθ_ex a).choose_spec.1
  have hθ_uniq (a : A) (b : B)
      (hb : (star U₀).1 * ρ.L (inclusion hAM a) * U₀.1 = ρ.L (inclusion hBM b) * jonesProj ρ hBM) :
      b = θ_fun a := (hθ_ex a).choose_spec.2 b hb
  let θ : A →⋆ₙₐ[ℂ] B :=
    { toFun := θ_fun
      map_zero' := (hθ_uniq 0 0 (by simp [map_zero])).symm
      map_add' := fun a₁ a₂ ↦ (hθ_uniq (a₁ + a₂) (θ_fun a₁ + θ_fun a₂) (by
        rw [map_add, map_add, mul_add, add_mul, hθ_eq a₁, hθ_eq a₂, map_add, map_add,
          add_mul])).symm
      map_smul' := fun c a ↦ (hθ_uniq (c • a) (c • θ_fun a) (by
        rw [map_smul, map_smul, mul_smul_comm, smul_mul_assoc, hθ_eq a, map_smul, map_smul,
          smul_mul_assoc])).symm
      map_mul' := fun a₁ a₂ ↦ (hθ_uniq (a₁ * a₂) (θ_fun a₁ * θ_fun a₂) (by
        have hmul_b : (ρ.L (inclusion hBM (θ_fun a₁)) * jonesProj ρ hBM) *
            (ρ.L (inclusion hBM (θ_fun a₂)) * jonesProj ρ hBM) =
            ρ.L (inclusion hBM (θ_fun a₁ * θ_fun a₂)) * jonesProj ρ hBM := by
          calc (ρ.L (inclusion hBM (θ_fun a₁)) * jonesProj ρ hBM) *
                (ρ.L (inclusion hBM (θ_fun a₂)) * jonesProj ρ hBM)
              = ρ.L (inclusion hBM (θ_fun a₁)) *
                  (jonesProj ρ hBM * ρ.L (inclusion hBM (θ_fun a₂))) * jonesProj ρ hBM := by
                simp only [mul_assoc]
            _ = ρ.L (inclusion hBM (θ_fun a₁)) *
                  (ρ.L (inclusion hBM (θ_fun a₂)) * jonesProj ρ hBM) * jonesProj ρ hBM := by
                rw [(commute_L_jonesProj ρ E hEτ (θ_fun a₂)).eq]
            _ = ρ.L (inclusion hBM (θ_fun a₁ * θ_fun a₂)) * jonesProj ρ hBM := by
                simp only [← mul_assoc]
                rw [mul_assoc _ (jonesProj ρ hBM) (jonesProj ρ hBM),
                  (isStarProjection_jonesProj ρ hBM).isIdempotentElem.eq, ← map_mul, ← map_mul]
        rw [← hmul_b, ← hθ_eq a₁, ← hθ_eq a₂]
        have hUstarP : (star U₀).1 * P₁'.1 = (star U₀).1 := by
          rw [← hU₀_rng]
          have h := congrArg (fun x : N ↦ (star x).1) hU₀_pi.mul_star_mul_self
          simpa [star_mul, mul_assoc] using h
        calc (star U₀).1 * ρ.L (inclusion hAM (a₁ * a₂)) * U₀.1
            = ((star U₀).1 * P₁'.1) * (ρ.L (inclusion hAM a₁) * ρ.L (inclusion hAM a₂)) * U₀.1 := by
              rw [hUstarP, map_mul, map_mul]
          _ = (star U₀).1 * (P₁'.1 * ρ.L (inclusion hAM a₁)) * ρ.L (inclusion hAM a₂) * U₀.1 := by
              simp only [mul_assoc]
          _ = (star U₀).1 * (ρ.L (inclusion hAM a₁) * P₁'.1) * ρ.L (inclusion hAM a₂) * U₀.1 := by
              rw [(hP₁'_comm_A a₁).eq]
          _ = (star U₀).1 * ρ.L (inclusion hAM a₁) * U₀.1 *
                ((star U₀).1 * ρ.L (inclusion hAM a₂) * U₀.1) := by
              rw [← hU₀_rng]
              simp only [MulMemClass.coe_mul, StarMemClass.coe_star, mul_assoc])).symm
      map_star' := fun a ↦ (hθ_uniq (star a) (star (θ_fun a)) (by
        have hst := congrArg star (hθ_eq a)
        simp only [star_mul, ← StarMemClass.coe_star, star_star, ← map_star,
          (isStarProjection_jonesProj ρ hBM).isSelfAdjoint.star_eq] at hst
        rw [← mul_assoc] at hst
        rw [hst, (commute_L_jonesProj ρ E hEτ (star (θ_fun a))).eq])).symm }
  have hθ1 : θ 1 = q₁ := (hθ_uniq 1 q₁ (by
    rw [map_one, map_one, mul_one]; exact hq₁_eq)).symm
  let ξ : K := U₀.1 ρ.Ω
  have hξ_ne : ξ ≠ 0 := fun h0 ↦ hq₁_ne <| by
    have h1 : ⟪ξ, ξ⟫_ℂ = τ (inclusion hBM q₁) := by
      calc ⟪U₀.1 ρ.Ω, U₀.1 ρ.Ω⟫_ℂ
          = ⟪ρ.Ω, (star U₀.1) (U₀.1 ρ.Ω)⟫_ℂ := by
            rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
        _ = ⟪ρ.Ω, ((star U₀ * U₀).1) ρ.Ω⟫_ℂ := rfl
        _ = ⟪ρ.L 1 ρ.Ω, ρ.L (inclusion hBM q₁) ρ.Ω⟫_ℂ := by
            rw [hq₁_eq, mul_apply_eq_comp, jonesProj_apply_Ω, ρ.L_one_apply_Ω]
        _ = τ (inclusion hBM q₁) := by rw [ρ.inner_eq, star_one, one_mul]
    rw [h0, inner_zero_left] at h1
    have hsp := hq₁_proj.map (inclusion hBM)
    have hτ0 : τ (star (inclusion hBM q₁) * inclusion hBM q₁) = 0 := by
      rw [hsp.isSelfAdjoint.star_eq, hsp.isIdempotentElem.eq]; exact h1.symm
    exact Subtype.ext (congrArg (fun x : M ↦ x.1) (hfaith (inclusion hBM q₁) hτ0))
  have hξ_q₁ : ρ.R (inclusion hBM q₁) ξ = ξ := by
    have hcomm := DFunLike.congr_fun ((mem_basicAlgebra_iff hτ ρ hBM).mp U₀.2 q₁).eq ρ.Ω
    rw [mul_apply_eq_comp, mul_apply_eq_comp] at hcomm
    calc ρ.R (inclusion hBM q₁) (U₀.1 ρ.Ω)
        = U₀.1 (ρ.R (inclusion hBM q₁) ρ.Ω) := hcomm.symm
      _ = U₀.1 (ρ.L (inclusion hBM q₁) ρ.Ω) := by rw [ρ.R_apply_Ω]
      _ = U₀.1 ((star U₀ * U₀).1 ρ.Ω) := by rw [hq₁_eq, mul_apply_eq_comp, jonesProj_apply_Ω]
      _ = (U₀ * star U₀ * U₀).1 ρ.Ω := by simp only [MulMemClass.coe_mul, mul_assoc]; rfl
      _ = U₀.1 ρ.Ω := by rw [hU₀_pi.mul_star_mul_self]
  have hξ_int : ∀ a : A, ρ.L (inclusion hAM a) ξ = ρ.R (inclusion hBM (θ a)) ξ := fun a ↦ by
    have hcomm := DFunLike.congr_fun ((mem_basicAlgebra_iff hτ ρ hBM).mp U₀.2 (θ a)).eq ρ.Ω
    rw [mul_apply_eq_comp, mul_apply_eq_comp] at hcomm
    symm
    calc ρ.R (inclusion hBM (θ a)) (U₀.1 ρ.Ω)
        = U₀.1 (ρ.R (inclusion hBM (θ a)) ρ.Ω) := hcomm.symm
      _ = U₀.1 (ρ.L (inclusion hBM (θ a)) ρ.Ω) := by rw [ρ.R_apply_Ω]
      _ = U₀.1 ((ρ.L (inclusion hBM (θ a)) * jonesProj ρ hBM) ρ.Ω) := by
          rw [mul_apply_eq_comp, jonesProj_apply_Ω]
      _ = U₀.1 (((star U₀).1 * ρ.L (inclusion hAM a) * U₀.1) ρ.Ω) := by
          change U₀.1 ((ρ.L (inclusion hBM (θ_fun a)) * jonesProj ρ hBM) ρ.Ω) = _
          rw [← hθ_eq a]
      _ = (P₁'.1 * ρ.L (inclusion hAM a) * U₀.1) ρ.Ω := by
          rw [← hU₀_rng]; simp only [MulMemClass.coe_mul, StarMemClass.coe_star, mul_assoc]; rfl
      _ = (ρ.L (inclusion hAM a) * (P₁'.1 * U₀.1)) ρ.Ω := by
          rw [(hP₁'_comm_A a).eq, mul_assoc]
      _ = ρ.L (inclusion hAM a) (U₀.1 ρ.Ω) := by
          have hPU : P₁' * U₀ = U₀ := by rw [← hU₀_rng]; exact hU₀_pi.mul_star_mul_self
          rw [← MulMemClass.coe_mul, hPU]; rfl
  exact ⟨q₁, θ, ξ, hq₁_proj, hq₁_ne, hθ1, hξ_ne, hξ_q₁, hξ_int⟩

/-- **Popa's intertwining vector theorem:** if `A, B ≤ M` are abelian subalgebras of a Type
$\mathrm{II}_1$ factor `M` with `PopaIntertwinesIn hAM hBM τ E`, then in any standard
representation `ρ` of `(M, τ)` there exist a nonzero projection `q₁ ∈ B`, a `⋆`-homomorphism
`θ : A →⋆ₙₐ[ℂ] B` with `θ 1 = q₁`, and a nonzero vector `ξ ∈ K` satisfying
`R(ι q₁) ξ = ξ` and `L(ι a) ξ = R(ι (θ a)) ξ` for all `a ∈ A`. -/
theorem exists_intertwining_vector_of_popaIntertwinesIn {M A B : VonNeumannAlgebra H}
    {D : M → ℝ≥0∞} (hTM : StarProjection.IsTypeII1Factor M D)
    {τ : M →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState) (hfaith : τ.IsFaithful)
    (huw : IsUltraweakNormLimit τ) (ρ : StandardRep M τ K)
    {hAM : A ≤ M} {hBM : B ≤ M}
    (E : CStarConditionalExpectation (inclusion hBM))
    (hEτ : ∀ x : M, τ (inclusion hBM (E x)) = τ x)
    (hA : A.IsAbelian) (hB : B.IsAbelian)
    (hint : PopaIntertwinesIn hAM hBM τ E) :
    ∃ (q₁ : B) (θ : A →⋆ₙₐ[ℂ] B) (ξ : K),
      IsStarProjection q₁ ∧ q₁ ≠ 0 ∧ θ 1 = q₁ ∧ ξ ≠ 0 ∧
      ρ.R (inclusion hBM q₁) ξ = ξ ∧
      ∀ a : A, ρ.L (inclusion hAM a) ξ = ρ.R (inclusion hBM (θ a)) ξ := by
  obtain ⟨p', n, W, hp'_proj, hp'_ne, hp'_A, hW_pi, hW_src_le, hW_rng_le, hp'_sum⟩ :=
    exists_finite_abelian_decomp_of_popaIntertwinesIn hTM hτ hfaith huw ρ E hEτ hB hint
  obtain ⟨P₁', hP₁'_ne, hP₁'_ab, hP₁'_comm_A⟩ :=
    exists_abelian_proj_commuting_of_finite_decomp hτ hfaith huw ρ E hEτ hA hB p' n W
      hp'_proj hp'_ne hp'_A hW_pi hW_src_le hW_rng_le hp'_sum
  exact exists_intertwining_vector_of_abelian_proj hτ hfaith huw ρ E hEτ hB P₁'
    hP₁'_ne hP₁'_ab hP₁'_comm_A

end IntertwiningVector

end VonNeumannAlgebra
