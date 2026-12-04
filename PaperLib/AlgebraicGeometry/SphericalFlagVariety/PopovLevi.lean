/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.SphericalFlagVariety.PopovGrading

/-!
# 3- and 5-Grading Riccati Formula and Levi Reductions

This module builds on `PopovGrading` to establish the graded Levi reduction machinery used across
all classical and exceptional Dynkin families in Popov's maximal-parabolic classification.

## Main declarations

- **Opposite unipotent coordinates**: `negUnipotentVec`, `negUnipotentVec_val`,
  `negUnipotentVec_zero`, `negUnipotentVec_repr_ord`, `negUnipotentVec_bijective`.
- **3-Grading Riccati formula & Levi reductions**:
  `adjointLieEquiv_inv_unipotentProd_threeGrading`,
  `projNegUnipotent_adjointLieEquiv_inv_threeGrading`,
  `eq_gradeProj_zero_add_one_of_threeGrading`,
  `isGenericallyTransitiveOnFlag_of_threeGrading_surjective`,
  `isGenericallyTransitiveOnFlag_of_threeGrading_levi_surjective`,
  `lie_mem_negUnipotent_of_mem_levi`,
  `exists_threeGrading_levi_surjective_avoiding`.
- **5-Grading triangular reduction**:
  `exists_fiveGrading_levi_surjective_avoiding`,
  `isGenericallyTransitiveOnFlag_of_fiveGrading_levi_surjective`.
-/

public section

namespace TauCeti.PopovProof

universe u

open TauCeti TauCeti.DynkinType
open PaperLib.AlgebraicGeometry.SphericalFlagVariety.ChevalleyParabolic
open scoped TensorProduct

/-! ### 3-Grading Riccati Formula and Levi Reductions -/

section ThreeAndFiveGradingReduction

variable {t : DynkinType} {ht : t.Valid}
variable (K : Type u) [Field K] [IsAlgClosed K] [CharZero K]

/-- Linear combination of opposite root vectors attached to coordinates along `ord`. -/
noncomputable def negUnipotentVec {J : Set (Fin t.rank)} {m : ℕ}
    (ord : Fin m ≃ {γ : Fin t.numRoots // γ ∉ parabolicRoots t ht J})
    (coords : Fin m → K) : negUnipotentSubmodule t ht J K :=
  ⟨∑ s : Fin m, coords s • ((1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht (ord s).1),
    Submodule.sum_mem _ fun s _ ↦ Submodule.smul_mem _ _
      (one_tmul_chevalleySystem_mem_negUnipotentSubmodule K (ord s).2)⟩

omit [IsAlgClosed K] in
/-- Underlying Lie algebra sum for `negUnipotentVec`. -/
theorem negUnipotentVec_val {J : Set (Fin t.rank)} {m : ℕ}
    (ord : Fin m ≃ {γ : Fin t.numRoots // γ ∉ parabolicRoots t ht J})
    (coords : Fin m → K) :
    (negUnipotentVec K ord coords).1 =
      ∑ s : Fin m, coords s • ((1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht (ord s).1) := by
  rfl

omit [IsAlgClosed K] in
/-- Evaluating `negUnipotentVec` at the zero coordinate vector yields `0`. -/
@[simp]
theorem negUnipotentVec_zero {J : Set (Fin t.rank)} {m : ℕ}
    (ord : Fin m ≃ {γ : Fin t.numRoots // γ ∉ parabolicRoots t ht J}) :
    negUnipotentVec K ord 0 = 0 := by
  apply Subtype.ext
  simp [negUnipotentVec]

omit [IsAlgClosed K] in
/-- The Chevalley basis coordinate of `negUnipotentVec K ord coords` at `ord s` is `coords s`. -/
@[simp]
theorem negUnipotentVec_repr_ord {J : Set (Fin t.rank)} {m : ℕ}
    (ord : Fin m ≃ {γ : Fin t.numRoots // γ ∉ parabolicRoots t ht J})
    (coords : Fin m → K) (s : Fin m) :
    ((chevalleyLieBasis t ht).baseChange K).repr (negUnipotentVec K ord coords).1
        (.inr (ord s).1) = coords s := by
  let b := (chevalleyLieBasis t ht).baseChange K
  simp only [negUnipotentVec, map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply,
    Finsupp.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single s]
  · have hbe : ((1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht (ord s).1) = b (.inr (ord s).1) := by
      simp [b, Module.Basis.baseChange_apply]
    rw [hbe, b.repr_self, Finsupp.single_eq_same, mul_one]
  · intro s' _ hne
    have hbe : ((1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht (ord s').1) = b (.inr (ord s').1) := by
      simp [b, Module.Basis.baseChange_apply]
    rw [hbe, b.repr_self, Finsupp.single_eq_of_ne, mul_zero]
    intro h
    exact hne (ord.injective (Subtype.ext (Sum.inr.inj h).symm))
  · intro hnot; exact absurd (Finset.mem_univ s) hnot

omit [IsAlgClosed K] in
/-- Coordinate parametrization `negUnipotentVec K ord` is bijective onto `𝔲_J^-`. -/
theorem negUnipotentVec_bijective {J : Set (Fin t.rank)} {m : ℕ}
    (ord : Fin m ≃ {γ : Fin t.numRoots // γ ∉ parabolicRoots t ht J}) :
    Function.Bijective (negUnipotentVec K ord) := by
  classical
  let b := (chevalleyLieBasis t ht).baseChange K
  refine ⟨fun c₁ c₂ heq ↦ funext fun s ↦ ?_, fun u ↦ ?_⟩
  · have hrepr := congrArg
      (fun v : negUnipotentSubmodule t ht J K ↦ b.repr v.1 (.inr (ord s).1)) heq
    rwa [negUnipotentVec_repr_ord, negUnipotentVec_repr_ord] at hrepr
  · refine ⟨fun s ↦ b.repr u.1 (.inr (ord s).1), Subtype.ext ?_⟩
    have hproj := congrArg Subtype.val (projNegUnipotent_apply_mem K J u)
    rw [projNegUnipotent_val_eq_sum] at hproj
    conv_rhs => rw [← hproj]
    rw [← Finset.sum_coe_sort (Finset.univ.filter (fun γ : Fin t.numRoots ↦
      γ ∉ parabolicRoots t ht J))]
    change ∑ s : Fin m, _ = _
    refine Fintype.sum_equiv (ord.trans (Equiv.subtypeEquivRight fun γ ↦ by simp)) _ _ fun s ↦ ?_
    have hbe : ((1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht (ord s).1) = b (.inr (ord s).1) := by
      simp [b, Module.Basis.baseChange_apply]
    rw [hbe]
    rfl

omit [IsAlgClosed K] [CharZero K] in
private theorem unipotentListProd_cons_inv (D : DynkinType.ChevalleyDatum t ht)
    {J : Set (Fin t.rank)} {m : ℕ}
    (ord : Fin m ≃ {γ : Fin t.numRoots // γ ∉ parabolicRoots t ht J})
    (coords : Fin m → K) (s : Fin m) (l : List (Fin m)) :
    (((s :: l).map fun s' ↦
        D.rootSubgroupPoints (ord s').1 K (Multiplicative.ofAdd (coords s'))).prod)⁻¹ =
      ((l.map fun s' ↦
        D.rootSubgroupPoints (ord s').1 K (Multiplicative.ofAdd (coords s'))).prod)⁻¹ *
        D.rootSubgroupPoints (ord s).1 K (Multiplicative.ofAdd (-coords s)) := by
  rw [List.map_cons, List.prod_cons, mul_inv_rev]
  congr 1
  rw [← map_inv, ← ofAdd_neg]

private theorem adjointLieEquiv_rootSubgroupPoints_eq_self (D : DynkinType.ChevalleyDatum t ht)
    (γ : Fin t.numRoots) (u : K) (w : K ⊗[ℚ] t.lieAlgebra ht)
    (h1 : ⁅u • ((1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht γ), w⁆ = 0) :
    adjointLieEquiv D K (D.rootSubgroupPoints γ K (Multiplicative.ofAdd u)) w = w := by
  let _ : LieAlgebra ℚ (K ⊗[ℚ] t.lieAlgebra ht) := TauCeti.ratLieAlgebra K _
  rw [← adjointAction_smul, adjointAction_rootSubgroupPoints]
  exact TauCeti.expAd_apply_of_lie_eq_zero _ h1

private theorem adjointLieEquiv_rootSubgroupPoints_eq_add_lie (D : DynkinType.ChevalleyDatum t ht)
    (γ : Fin t.numRoots) (u : K) (w : K ⊗[ℚ] t.lieAlgebra ht)
    (h2 : ⁅u • ((1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht γ),
      ⁅u • ((1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht γ), w⁆⁆ = 0) :
    adjointLieEquiv D K (D.rootSubgroupPoints γ K (Multiplicative.ofAdd u)) w =
      w + ⁅u • ((1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht γ), w⁆ := by
  let _ : LieAlgebra ℚ (K ⊗[ℚ] t.lieAlgebra ht) := TauCeti.ratLieAlgebra K _
  rw [← adjointAction_smul, adjointAction_rootSubgroupPoints]
  exact TauCeti.expAd_apply_of_lie_lie_eq_zero _ h2

omit [IsAlgClosed K] in
private theorem rat_half_smul_eq_half_smul {M : Type*} [AddCommGroup M] [Module K M]
    (hM : Module ℚ M) (v : M) :
    @HSMul.hSMul ℚ M M (@instHSMul ℚ M hM.toDistribMulAction.toSMul) (2⁻¹ : ℚ) v =
      (2⁻¹ : K) • v := by
  let _ : Module ℚ M := hM
  apply smul_right_injective M (two_ne_zero : (2 : K) ≠ 0)
  dsimp only
  have h2K : (2 : K) • ((2⁻¹ : ℚ) • v) = (2 : ℕ) • ((2⁻¹ : ℚ) • v) := by
    rw [← Nat.cast_smul_eq_nsmul K 2]; norm_num
  have h2Q : (2 : ℕ) • ((2⁻¹ : ℚ) • v) = v := by
    rw [← Nat.cast_smul_eq_nsmul ℚ 2, smul_smul]; norm_num
  rw [h2K, h2Q, smul_smul]; norm_num

private theorem adjointLieEquiv_rootSubgroupPoints_eq_three_terms
    (D : DynkinType.ChevalleyDatum t ht) (γ : Fin t.numRoots) (u : K)
    (w : K ⊗[ℚ] t.lieAlgebra ht)
    (h3 : ⁅u • ((1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht γ),
      ⁅u • ((1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht γ),
        ⁅u • ((1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht γ), w⁆⁆⁆ = 0) :
    adjointLieEquiv D K (D.rootSubgroupPoints γ K (Multiplicative.ofAdd u)) w =
      w + ⁅u • ((1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht γ), w⁆ +
        (2⁻¹ : K) • ⁅u • ((1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht γ),
          ⁅u • ((1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht γ), w⁆⁆ := by
  let hRL : LieAlgebra ℚ (K ⊗[ℚ] t.lieAlgebra ht) := TauCeti.ratLieAlgebra K _
  let _ : LieAlgebra ℚ (K ⊗[ℚ] t.lieAlgebra ht) := hRL
  let y := u • ((1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht γ)
  have hnil : IsNilpotent (LieAlgebra.ad K (K ⊗[ℚ] t.lieAlgebra ht) y) :=
    isNilpotent_ad_smul_one_tmul_chevalleySystem t ht K γ u
  have hAd : adjointLieEquiv D K (D.rootSubgroupPoints γ K (Multiplicative.ofAdd u)) w =
      TauCeti.expAd (K := K) y hnil.exists_pow_apply_eq_zero w := by
    rw [← adjointAction_smul, adjointAction_rootSubgroupPoints]
    rfl
  rw [hAd, TauCeti.expAd_apply_of_lie_lie_lie_eq_zero _ h3]
  exact congrArg (w + ⁅y, w⁆ + ·) (rat_half_smul_eq_half_smul K hRL.toModule ⁅y, ⁅y, w⁆⁆)

omit [IsAlgClosed K] in
private theorem riccati_step_identity {L : Type*} [LieRing L] [LieAlgebra K L]
    (y Xl h₀ h₁ : L) (hcomm : ⁅-Xl, y⁆ = 0) :
    (h₀ + h₁) + ⁅-Xl, h₀ + h₁⁆ + (2⁻¹ : K) • ⁅-Xl, ⁅-Xl, h₁⁆⁆ +
      (⁅y, h₁⁆ + ⁅-Xl, ⁅y, h₁⁆⁆) + (⁅y, h₀⁆ + (2⁻¹ : K) • ⁅y, ⁅y, h₁⁆⁆) =
      (h₀ + h₁) + ⁅y + -Xl, h₀ + h₁⁆ + (2⁻¹ : K) • ⁅y + -Xl, ⁅y + -Xl, h₁⁆⁆ := by
  have hjac : ⁅-Xl, ⁅y, h₁⁆⁆ = ⁅y, ⁅-Xl, h₁⁆⁆ := by
    have h0 := lie_jacobi (-Xl) y h₁
    rw [hcomm, lie_zero, add_zero, ← lie_skew h₁ (-Xl), lie_neg] at h0
    exact eq_of_sub_eq_zero (by rw [sub_eq_add_neg]; exact h0)
  have h2inv : (2⁻¹ : K) + (2⁻¹ : K) = 1 := by
    have h2 : (2 : K) ≠ 0 := two_ne_zero
    field_simp; ring
  have hmid : (2⁻¹ : K) • ⁅y, ⁅-Xl, h₁⁆⁆ + (2⁻¹ : K) • ⁅y, ⁅-Xl, h₁⁆⁆ = ⁅y, ⁅-Xl, h₁⁆⁆ := by
    rw [← add_smul, h2inv, one_smul]
  have hquad : (2⁻¹ : K) • ⁅y + -Xl, ⁅y + -Xl, h₁⁆⁆ =
      (2⁻¹ : K) • ⁅-Xl, ⁅-Xl, h₁⁆⁆ + ⁅-Xl, ⁅y, h₁⁆⁆ + (2⁻¹ : K) • ⁅y, ⁅y, h₁⁆⁆ := by
    rw [add_lie, add_lie, lie_add, lie_add, hjac, smul_add, smul_add, smul_add]
    calc (2⁻¹ : K) • ⁅y, ⁅y, h₁⁆⁆ + (2⁻¹ : K) • ⁅y, ⁅-Xl, h₁⁆⁆ +
          ((2⁻¹ : K) • ⁅y, ⁅-Xl, h₁⁆⁆ + (2⁻¹ : K) • ⁅-Xl, ⁅-Xl, h₁⁆⁆)
        = (2⁻¹ : K) • ⁅-Xl, ⁅-Xl, h₁⁆⁆ +
            ((2⁻¹ : K) • ⁅y, ⁅-Xl, h₁⁆⁆ + (2⁻¹ : K) • ⁅y, ⁅-Xl, h₁⁆⁆) +
            (2⁻¹ : K) • ⁅y, ⁅y, h₁⁆⁆ := by abel
      _ = (2⁻¹ : K) • ⁅-Xl, ⁅-Xl, h₁⁆⁆ + ⁅y, ⁅-Xl, h₁⁆⁆ + (2⁻¹ : K) • ⁅y, ⁅y, h₁⁆⁆ := by
            rw [hmid]
  rw [hquad, add_lie, lie_add, lie_add]
  abel

omit [IsAlgClosed K] in
private theorem poly_threeGrading_cons_step {L : Type*} [LieRing L] [LieAlgebra K L]
    (f g : L ≃ₗ⁅K⁆ L) {y Xl Xnew h₀ h₁ : L}
    (hExp0 : g h₀ = h₀ + ⁅y, h₀⁆)
    (hExp1 : g h₁ = h₁ + ⁅y, h₁⁆ + (2⁻¹ : K) • ⁅y, ⁅y, h₁⁆⁆)
    (hAdl : f (h₀ + h₁) = (h₀ + h₁) + ⁅-Xl, h₀ + h₁⁆ + (2⁻¹ : K) • ⁅-Xl, ⁅-Xl, h₁⁆⁆)
    (hAd0 : f ⁅y, h₁⁆ = ⁅y, h₁⁆ + ⁅-Xl, ⁅y, h₁⁆⁆)
    (hAd1 : f (⁅y, h₀⁆ + (2⁻¹ : K) • ⁅y, ⁅y, h₁⁆⁆) = ⁅y, h₀⁆ + (2⁻¹ : K) • ⁅y, ⁅y, h₁⁆⁆)
    (hneg : -Xnew = y + -Xl)
    (hcomm : ⁅-Xl, y⁆ = 0) :
    f (g (h₀ + h₁)) = (h₀ + h₁) + ⁅-Xnew, h₀ + h₁⁆ + (2⁻¹ : K) • ⁅-Xnew, ⁅-Xnew, h₁⁆⁆ := by
  have hreg : (h₀ + ⁅y, h₀⁆) + (h₁ + ⁅y, h₁⁆ + (2⁻¹ : K) • ⁅y, ⁅y, h₁⁆⁆) =
      (h₀ + h₁) + ⁅y, h₁⁆ + (⁅y, h₀⁆ + (2⁻¹ : K) • ⁅y, ⁅y, h₁⁆⁆) := by abel
  rw [map_add g, hExp0, hExp1, hreg, map_add f, map_add f, hAdl, hAd0, hAd1, hneg]
  exact riccati_step_identity K y Xl h₀ h₁ hcomm

omit [IsAlgClosed K] [CharZero K] in
private theorem poly_proj_threeGrading {L : Type*} [LieRing L] [LieAlgebra K L]
    {U : Submodule K L} (π : L →ₗ[K] U) {x h₀ h₁ X : L}
    (hx : x = (h₀ + h₁) + ⁅-X, h₀ + h₁⁆ + (2⁻¹ : K) • ⁅-X, ⁅-X, h₁⁆⁆)
    (h0 : π h₀ = 0) (h1 : π h₁ = 0) (hXh1 : π ⁅-X, h₁⁆ = 0)
    (hm1 : ⁅-X, h₀⁆ ∈ U) (hm2 : (2⁻¹ : K) • ⁅-X, ⁅-X, h₁⁆⁆ ∈ U)
    (hfix : ∀ u : U, π u.1 = u) :
    (π x).1 = ⁅h₀, X⁆ + (2⁻¹ : K) • ⁅⁅h₁, X⁆, X⁆ := by
  rw [hx, lie_add, map_add π, map_add π, map_add π, map_add π, h0, h1, hXh1,
    zero_add, zero_add, add_zero, hfix ⟨_, hm1⟩, hfix ⟨_, hm2⟩, Submodule.coe_add]
  dsimp only
  have ha : ⁅-X, h₀⁆ = ⁅h₀, X⁆ := by rw [neg_lie, ← lie_skew, neg_neg]
  have hb : ⁅-X, ⁅-X, h₁⁆⁆ = ⁅⁅h₁, X⁆, X⁆ := by
    rw [neg_lie, neg_lie, lie_neg, neg_neg, ← lie_skew X h₁, lie_neg, ← lie_skew, neg_neg]
  rw [ha, hb]

omit [IsAlgClosed K] in
private theorem fiveGrading_step_identity {L : Type*} [LieRing L] [LieAlgebra K L]
    (p₁ p₂ e h : L) :
    h + ⁅-p₁, h⁆ + ⁅-p₂, h⁆ + (2⁻¹ : K) • ⁅-p₁, ⁅-p₁, h⁆⁆ +
        (⁅-e, h⁆ + ⁅-p₁, ⁅-e, h⁆⁆) + (2⁻¹ : K) • ⁅-e, ⁅-e, h⁆⁆ =
      h + ⁅-(p₁ + e), h⁆ + ⁅-(p₂ + (2⁻¹ : K) • ⁅e, p₁⁆), h⁆ +
        (2⁻¹ : K) • ⁅-(p₁ + e), ⁅-(p₁ + e), h⁆⁆ := by
  have hjac : ⁅-p₁, ⁅-e, h⁆⁆ - ⁅-e, ⁅-p₁, h⁆⁆ = ⁅⁅-p₁, -e⁆, h⁆ := by
    have h0 := lie_jacobi (-p₁) (-e) h
    have h1 : ⁅-p₁, ⁅-e, h⁆⁆ = ⁅-e, ⁅-p₁, h⁆⁆ + ⁅⁅-p₁, -e⁆, h⁆ := by
      rw [← lie_skew h (-p₁), lie_neg, ← lie_skew h ⁅-p₁, -e⁆] at h0
      exact eq_of_sub_eq_zero (by
        have h2 : ⁅-p₁, ⁅-e, h⁆⁆ - (⁅-e, ⁅-p₁, h⁆⁆ + ⁅⁅-p₁, -e⁆, h⁆) =
            ⁅-p₁, ⁅-e, h⁆⁆ + -⁅-e, ⁅-p₁, h⁆⁆ + -⁅⁅-p₁, -e⁆, h⁆ := by abel
        rw [h2]; exact h0)
    rw [h1]; abel
  have h2inv : (2⁻¹ : K) + (2⁻¹ : K) = 1 := by
    have h2 : (2 : K) ≠ 0 := two_ne_zero
    field_simp; ring
  have hsplit : ⁅-p₁, ⁅-e, h⁆⁆ =
      (2⁻¹ : K) • ⁅-p₁, ⁅-e, h⁆⁆ + (2⁻¹ : K) • ⁅-e, ⁅-p₁, h⁆⁆ +
        (2⁻¹ : K) • ⁅⁅-p₁, -e⁆, h⁆ := by
    have h1 : (2⁻¹ : K) • ⁅-p₁, ⁅-e, h⁆⁆ + (2⁻¹ : K) • ⁅-p₁, ⁅-e, h⁆⁆ =
        ⁅-p₁, ⁅-e, h⁆⁆ := by rw [← add_smul, h2inv, one_smul]
    rw [← hjac, smul_sub, ← add_sub_assoc]
    calc ⁅-p₁, ⁅-e, h⁆⁆
        = (2⁻¹ : K) • ⁅-p₁, ⁅-e, h⁆⁆ + (2⁻¹ : K) • ⁅-p₁, ⁅-e, h⁆⁆ := h1.symm
      _ = (2⁻¹ : K) • ⁅-p₁, ⁅-e, h⁆⁆ + (2⁻¹ : K) • ⁅-e, ⁅-p₁, h⁆⁆ +
            (2⁻¹ : K) • ⁅-p₁, ⁅-e, h⁆⁆ - (2⁻¹ : K) • ⁅-e, ⁅-p₁, h⁆⁆ := by abel
  have hneg_br : ⁅⁅-p₁, -e⁆, h⁆ = -⁅⁅e, p₁⁆, h⁆ := by
    rw [neg_lie, lie_neg, neg_neg, ← lie_skew p₁ e, neg_lie]
  rw [hsplit, hneg_br]
  simp only [neg_add, add_lie, lie_add, neg_lie, smul_lie, smul_neg, smul_add]
  abel

omit [IsAlgClosed K] in
private theorem poly_fiveGrading_cons1_step {L : Type*} [LieRing L] [LieAlgebra K L]
    (f g : L ≃ₗ⁅K⁆ L) {p₁ p₂ e h : L}
    (hstep1 : g h = h + ⁅-e, h⁆ + (2⁻¹ : K) • ⁅-e, ⁅-e, h⁆⁆)
    (hAdl : f h = h + ⁅-p₁, h⁆ + ⁅-p₂, h⁆ + (2⁻¹ : K) • ⁅-p₁, ⁅-p₁, h⁆⁆)
    (hact1 : f ⁅-e, h⁆ = ⁅-e, h⁆ + ⁅-p₁, ⁅-e, h⁆⁆)
    (hfix2 : f ((2⁻¹ : K) • ⁅-e, ⁅-e, h⁆⁆) = (2⁻¹ : K) • ⁅-e, ⁅-e, h⁆⁆) :
    f (g h) = h + ⁅-(p₁ + e), h⁆ + ⁅-(p₂ + (2⁻¹ : K) • ⁅e, p₁⁆), h⁆ +
      (2⁻¹ : K) • ⁅-(p₁ + e), ⁅-(p₁ + e), h⁆⁆ := by
  rw [hstep1, map_add f, map_add f, hAdl, hact1, hfix2]
  exact fiveGrading_step_identity K p₁ p₂ e h

omit [IsAlgClosed K] [CharZero K] in
private theorem poly_fiveGrading_cons2_step {L : Type*} [LieRing L] [LieAlgebra K L]
    (f g : L ≃ₗ⁅K⁆ L) {p₁ p₂ e h : L}
    (hstep2 : g h = h + ⁅-e, h⁆)
    (hAdl : f h = h + ⁅-p₁, h⁆ + ⁅-p₂, h⁆ + (2⁻¹ : K) • ⁅-p₁, ⁅-p₁, h⁆⁆)
    (hfix2 : f ⁅-e, h⁆ = ⁅-e, h⁆) :
    f (g h) = h + ⁅-p₁, h⁆ + ⁅-(p₂ + e), h⁆ + (2⁻¹ : K) • ⁅-p₁, ⁅-p₁, h⁆⁆ := by
  rw [hstep2, map_add f, hAdl, hfix2, neg_add, add_lie]
  abel

omit [IsAlgClosed K] [CharZero K] in
private theorem poly_proj_fiveGrading {L : Type*} [LieRing L] [LieAlgebra K L]
    {U : Submodule K L} (π : L →ₗ[K] U) {x h p₁ p₂ : L}
    (hx : x = h + ⁅-p₁, h⁆ + ⁅-p₂, h⁆ + (2⁻¹ : K) • ⁅-p₁, ⁅-p₁, h⁆⁆)
    (h0 : π h = 0)
    (hm1 : ⁅-p₁, h⁆ ∈ U) (hm2 : ⁅-p₂, h⁆ ∈ U) (hm3 : (2⁻¹ : K) • ⁅-p₁, ⁅-p₁, h⁆⁆ ∈ U)
    (hfix : ∀ u : U, π u.1 = u) :
    (π x).1 = ⁅h, p₁⁆ + ⁅h, p₂⁆ + (2⁻¹ : K) • ⁅⁅h, p₁⁆, p₁⁆ := by
  rw [hx, map_add π, map_add π, map_add π, h0, zero_add,
    hfix ⟨_, hm1⟩, hfix ⟨_, hm2⟩, hfix ⟨_, hm3⟩, Submodule.coe_add, Submodule.coe_add]
  dsimp only
  have h1 : ⁅-p₁, h⁆ = ⁅h, p₁⁆ := by rw [neg_lie, ← lie_skew, neg_neg]
  have h2 : ⁅-p₂, h⁆ = ⁅h, p₂⁆ := by rw [neg_lie, ← lie_skew, neg_neg]
  have h3 : ⁅-p₁, ⁅-p₁, h⁆⁆ = ⁅⁅h, p₁⁆, p₁⁆ := by rw [h1, neg_lie, ← lie_skew, neg_neg]
  rw [h3, h1, h2]

omit [IsAlgClosed K] [CharZero K] in
private theorem poly_gradeProj_cancel {L : Type*} [AddCommGroup L] [Module K L]
    {V : Submodule K L} (gp : L →ₗ[K] V) {a₁ a₂ c z d : L}
    (heq : a₁ + a₂ + c = z + d)
    (ha₁ : (gp a₁).1 = a₁) (ha₂ : gp a₂ = 0) (hc : gp c = 0) (hd : gp d = 0) :
    (gp z).1 = a₁ := by
  have h := congrArg (fun v ↦ (gp v).1) heq
  simp only [map_add, ha₁, ha₂, hc, hd, add_zero] at h
  exact h.symm

/-- **3-Grading Riccati Formula**: for any 3-grading (`|c_i(γ)| ≤ 1`) and any `h₀ ∈ 𝔤_0`,
`h₁ ∈ 𝔤_1`, `Ad(u(coords))⁻¹ (h₀ + h₁) = (h₀ + h₁) + ⁅-X, h₀ + h₁⁆ + ½ ⁅-X, ⁅-X, h₁⁆⁆`. -/
theorem adjointLieEquiv_inv_unipotentProd_threeGrading (D : DynkinType.ChevalleyDatum t ht)
    {i : Fin t.rank} (h3 : ∀ γ : Fin t.numRoots, |rootCoord t ht γ i| ≤ 1)
    {m : ℕ} (ord : Fin m ≃ {γ : Fin t.numRoots // γ ∉ parabolicRoots t ht ({i}ᶜ)})
    (coords : Fin m → K) {h₀ h₁ : K ⊗[ℚ] t.lieAlgebra ht}
    (hh₀ : h₀ ∈ gradeSubmodule t ht i 0 K) (hh₁ : h₁ ∈ gradeSubmodule t ht i 1 K) :
    let X := (negUnipotentVec K ord coords).1
    adjointLieEquiv D K (unipotentProd D K ord coords)⁻¹ (h₀ + h₁) =
      (h₀ + h₁) + ⁅-X, h₀ + h₁⁆ + (2⁻¹ : K) • ⁅-X, ⁅-X, h₁⁆⁆ := by
  have hneg2 : gradeSubmodule t ht i (-2) K = ⊥ :=
    gradeSubmodule_eq_bot_of_forall_ne K (by omega) fun γ ↦ by
      have := h3 γ; rw [abs_le] at this; omega
  have hneg_grade (s : Fin m) : rootCoord t ht (ord s).1 i = -1 := by
    have hlt : rootCoord t ht (ord s).1 i < 0 := by
      by_contra hge; push Not at hge
      apply (ord s).2; rw [mem_parabolicRoots]; intro j hj
      have hji : j = i := by simpa using hj
      rwa [hji]
    have := h3 (ord s).1; rw [abs_le] at this; omega
  have hcomm_neg1 : ∀ u v : K ⊗[ℚ] t.lieAlgebra ht,
      u ∈ gradeSubmodule t ht i (-1) K → v ∈ gradeSubmodule t ht i (-1) K → ⁅u, v⁆ = 0 := by
    intro u v hu hv
    have hm := lie_gradeSubmodule_mem K i hu hv
    rw [show (-1 : ℤ) + (-1) = -2 by omega, hneg2, Submodule.mem_bot] at hm
    exact hm
  have hAd_u_neg1 : ∀ (l' : List (Fin m)) (w : K ⊗[ℚ] t.lieAlgebra ht),
      w ∈ gradeSubmodule t ht i (-1) K →
      adjointLieEquiv D K ((l'.map fun s' ↦
        D.rootSubgroupPoints (ord s').1 K (Multiplicative.ofAdd (coords s'))).prod)⁻¹ w = w := by
    intro l'
    induction l' with
    | nil => intro w _; simp [adjointLieEquiv_one]
    | cons s' l'' ihl =>
      intro w hw
      rw [unipotentListProd_cons_inv K D ord coords s' l'', adjointLieEquiv_mul]
      have hy' : (-coords s') • ((1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht (ord s').1) ∈
          gradeSubmodule t ht i (-1) K :=
        Submodule.smul_mem _ _ (one_tmul_chevalleySystem_mem_gradeSubmodule K (hneg_grade s'))
      rw [adjointLieEquiv_rootSubgroupPoints_eq_self K D _ _ _ (hcomm_neg1 _ _ hy' hw), ihl w hw]
  have hAd_u_zero : ∀ (l' : List (Fin m)) (w : K ⊗[ℚ] t.lieAlgebra ht),
      w ∈ gradeSubmodule t ht i 0 K →
      adjointLieEquiv D K ((l'.map fun s' ↦
        D.rootSubgroupPoints (ord s').1 K (Multiplicative.ofAdd (coords s'))).prod)⁻¹ w =
        w + ⁅-(l'.map fun s' ↦
          coords s' • ((1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht (ord s').1)).sum, w⁆ := by
    intro l'
    induction l' with
    | nil => intro w _; simp [adjointLieEquiv_one]
    | cons s' l'' ihl =>
      intro w hw
      rw [unipotentListProd_cons_inv K D ord coords s' l'', adjointLieEquiv_mul]
      have hy' : (-coords s') • ((1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht (ord s').1) ∈
          gradeSubmodule t ht i (-1) K :=
        Submodule.smul_mem _ _ (one_tmul_chevalleySystem_mem_gradeSubmodule K (hneg_grade s'))
      have hbr_mem : ⁅(-coords s') • ((1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht (ord s').1), w⁆ ∈
          gradeSubmodule t ht i (-1) K := by
        simpa only [add_zero] using lie_gradeSubmodule_mem K i hy' hw
      rw [adjointLieEquiv_rootSubgroupPoints_eq_add_lie K D _ _ _ (hcomm_neg1 _ _ hy' hbr_mem),
        map_add (adjointLieEquiv D K _), ihl w hw, hAd_u_neg1 l'' _ hbr_mem]
      simp only [List.map_cons, List.sum_cons, neg_add, add_lie, neg_smul]
      rw [add_assoc, add_comm ⁅-(coords s' • _), w⁆]
  have hstep : ∀ l : List (Fin m),
      let u := (l.map fun s ↦
        D.rootSubgroupPoints (ord s).1 K (Multiplicative.ofAdd (coords s))).prod
      let X := (l.map fun s ↦
        coords s • ((1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht (ord s).1)).sum
      X ∈ gradeSubmodule t ht i (-1) K ∧
        adjointLieEquiv D K u⁻¹ (h₀ + h₁) =
          (h₀ + h₁) + ⁅-X, h₀ + h₁⁆ + (2⁻¹ : K) • ⁅-X, ⁅-X, h₁⁆⁆ := by
    intro l
    induction l with
    | nil =>
      refine ⟨Submodule.zero_mem _, ?_⟩
      simp [adjointLieEquiv_one]
    | cons s l ih =>
      obtain ⟨hXl, hAdl⟩ := ih
      let Xl := (l.map fun s' ↦
        coords s' • ((1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht (ord s').1)).sum
      let y := (-coords s) • ((1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht (ord s).1)
      have hy_mem : y ∈ gradeSubmodule t ht i (-1) K :=
        Submodule.smul_mem _ _ (one_tmul_chevalleySystem_mem_gradeSubmodule K (hneg_grade s))
      have hX_mem : coords s • ((1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht (ord s).1) + Xl ∈
          gradeSubmodule t ht i (-1) K :=
        Submodule.add_mem _
          (Submodule.smul_mem _ _ (one_tmul_chevalleySystem_mem_gradeSubmodule K (hneg_grade s)))
          hXl
      refine ⟨hX_mem, ?_⟩
      have hyh1_0 : ⁅y, h₁⁆ ∈ gradeSubmodule t ht i 0 K := by
        have hm := lie_gradeSubmodule_mem K i hy_mem hh₁
        rwa [show (-1 : ℤ) + 1 = 0 by omega] at hm
      have hyh0_neg1 : ⁅y, h₀⁆ ∈ gradeSubmodule t ht i (-1) K := by
        simpa only [add_zero] using lie_gradeSubmodule_mem K i hy_mem hh₀
      have hyyh1_neg1 : ⁅y, ⁅y, h₁⁆⁆ ∈ gradeSubmodule t ht i (-1) K := by
        simpa only [add_zero] using lie_gradeSubmodule_mem K i hy_mem hyh1_0
      have hExp_h0 : adjointLieEquiv D K
          (D.rootSubgroupPoints (ord s).1 K (Multiplicative.ofAdd (-coords s))) h₀ =
          h₀ + ⁅y, h₀⁆ :=
        adjointLieEquiv_rootSubgroupPoints_eq_add_lie K D _ _ _
          (hcomm_neg1 y ⁅y, h₀⁆ hy_mem hyh0_neg1)
      have hExp_h1 : adjointLieEquiv D K
          (D.rootSubgroupPoints (ord s).1 K (Multiplicative.ofAdd (-coords s))) h₁ =
          h₁ + ⁅y, h₁⁆ + (2⁻¹ : K) • ⁅y, ⁅y, h₁⁆⁆ :=
        adjointLieEquiv_rootSubgroupPoints_eq_three_terms K D _ _ _
          (hcomm_neg1 y ⁅y, ⁅y, h₁⁆⁆ hy_mem hyyh1_neg1)
      rw [unipotentListProd_cons_inv K D ord coords s l, adjointLieEquiv_mul]
      have hneg_sum : -(List.map (fun s' ↦
          coords s' • ((1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht (ord s').1)) (s :: l)).sum =
          y + (-Xl) := by
        simp only [List.map_cons, List.sum_cons, neg_add, y, Xl, neg_smul]
      exact poly_threeGrading_cons_step K _ _ hExp_h0 hExp_h1 hAdl
        (hAd_u_zero l _ hyh1_0)
        (hAd_u_neg1 l _ (Submodule.add_mem _ hyh0_neg1 (Submodule.smul_mem _ _ hyyh1_neg1)))
        hneg_sum (hcomm_neg1 (-Xl) y (Submodule.neg_mem _ hXl) hy_mem)
  have hfull := (hstep (List.finRange m)).2
  have hsum_eq : (List.map (fun s ↦
      coords s • ((1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht (ord s).1)) (List.finRange m)).sum =
      (negUnipotentVec K ord coords).1 := by
    rw [← Fin.sum_univ_def, negUnipotentVec_val]
  rw [unipotentProd_eq_list_prod]
  simpa only [hsum_eq] using hfull

/-- Projected 3-grading Riccati formula:
`π_{𝔲_i^-}(Ad(u(coords))⁻¹ (h₀ + h₁)) = ⁅h₀, X⁆ + ½ ⁅⁅h₁, X⁆, X⁆`. -/
theorem projNegUnipotent_adjointLieEquiv_inv_threeGrading (D : DynkinType.ChevalleyDatum t ht)
    {i : Fin t.rank} (h3 : ∀ γ : Fin t.numRoots, |rootCoord t ht γ i| ≤ 1)
    {m : ℕ} (ord : Fin m ≃ {γ : Fin t.numRoots // γ ∉ parabolicRoots t ht ({i}ᶜ)})
    (coords : Fin m → K) {h₀ h₁ : K ⊗[ℚ] t.lieAlgebra ht}
    (hh₀ : h₀ ∈ gradeSubmodule t ht i 0 K) (hh₁ : h₁ ∈ gradeSubmodule t ht i 1 K) :
    let X := (negUnipotentVec K ord coords).1
    (projNegUnipotent t ht ({i}ᶜ) K
      (adjointLieEquiv D K (unipotentProd D K ord coords)⁻¹ (h₀ + h₁))).1 =
      ⁅h₀, X⁆ + (2⁻¹ : K) • ⁅⁅h₁, X⁆, X⁆ := by
  have hX_mem : (negUnipotentVec K ord coords).1 ∈ gradeSubmodule t ht i (-1) K := by
    rw [negUnipotentVec_val]
    refine Submodule.sum_mem _ fun s _ ↦ Submodule.smul_mem _ _ ?_
    have hlt : rootCoord t ht (ord s).1 i < 0 := by
      by_contra hge; push Not at hge
      apply (ord s).2; rw [mem_parabolicRoots]; intro j hj
      have hji : j = i := by simpa using hj
      rwa [hji]
    have hle := h3 (ord s).1; rw [abs_le] at hle
    exact one_tmul_chevalleySystem_mem_gradeSubmodule K (by omega)
  let X := (negUnipotentVec K ord coords).1
  have hXh1_par : ⁅-X, h₁⁆ ∈ parabolicLieSubalgebra t ht ({i}ᶜ) K := by
    have hm := lie_gradeSubmodule_mem K i (Submodule.neg_mem _ hX_mem) hh₁
    rw [show (-1 : ℤ) + 1 = 0 by omega] at hm
    exact gradeSubmodule_le_parabolic K (le_refl 0) hm
  have hXh0_neg : ⁅-X, h₀⁆ ∈ negUnipotentSubmodule t ht ({i}ᶜ) K := by
    have hm := lie_gradeSubmodule_mem K i (Submodule.neg_mem _ hX_mem) hh₀
    rw [add_zero] at hm
    exact gradeSubmodule_le_negUnipotent K (by omega) hm
  have hXXh1_neg : (2⁻¹ : K) • ⁅-X, ⁅-X, h₁⁆⁆ ∈ negUnipotentSubmodule t ht ({i}ᶜ) K := by
    have hm1 := lie_gradeSubmodule_mem K i (Submodule.neg_mem _ hX_mem) hh₁
    rw [show (-1 : ℤ) + 1 = 0 by omega] at hm1
    have hm2 := lie_gradeSubmodule_mem K i (Submodule.neg_mem _ hX_mem) hm1
    rw [add_zero] at hm2
    exact Submodule.smul_mem _ _ (gradeSubmodule_le_negUnipotent K (by omega) hm2)
  exact poly_proj_threeGrading K (projNegUnipotent t ht ({i}ᶜ) K)
    (adjointLieEquiv_inv_unipotentProd_threeGrading K D h3 ord coords hh₀ hh₁)
    ((projNegUnipotent_eq_zero_iff K ({i}ᶜ) _).mpr (gradeSubmodule_le_parabolic K (le_refl 0) hh₀))
    ((projNegUnipotent_eq_zero_iff K ({i}ᶜ) _).mpr (gradeSubmodule_le_parabolic K (by omega) hh₁))
    ((projNegUnipotent_eq_zero_iff K ({i}ᶜ) _).mpr hXh1_par)
    hXh0_neg hXXh1_neg (projNegUnipotent_apply_mem K ({i}ᶜ))

omit [IsAlgClosed K] in
/-- Every element of `𝔭_i` in a 3-grading splits as `gradeProj 0 h + gradeProj 1 h`. -/
theorem eq_gradeProj_zero_add_one_of_threeGrading {i : Fin t.rank}
    (h3 : ∀ γ : Fin t.numRoots, |rootCoord t ht γ i| ≤ 1)
    {h : K ⊗[ℚ] t.lieAlgebra ht} (hh : h ∈ parabolicLieSubalgebra t ht ({i}ᶜ) K) :
    h = (gradeProj t ht i 0 K h).1 + (gradeProj t ht i 1 K h).1 := by
  let b := (chevalleyLieBasis t ht).baseChange K
  apply b.repr.injective
  ext idx
  rw [map_add, Finsupp.add_apply, gradeProj_repr_apply, gradeProj_repr_apply]
  cases idx with
  | inl j => simp [b]
  | inr γ =>
    simp only [gradePred_inr]
    by_cases hneg : rootCoord t ht γ i < 0
    · have hnot : γ ∉ parabolicRoots t ht ({i}ᶜ) := by
        rw [mem_parabolicRoots]; push Not; exact ⟨i, by simp, hneg⟩
      rw [(mem_parabolicLieSubalgebra_iff t ht ({i}ᶜ) K h).mp hh γ hnot]
      simp [show rootCoord t ht γ i ≠ 0 by omega, show rootCoord t ht γ i ≠ 1 by omega]
    · have hle := h3 γ; rw [abs_le] at hle
      have hcases : rootCoord t ht γ i = 0 ∨ rootCoord t ht γ i = 1 := by omega
      rcases hcases with h0 | h1
      · simp [b, h0]
      · simp [b, h1]

omit [IsAlgClosed K] in
private theorem mem_gradeSubmodule_neg_one_of_threeGrading {i : Fin t.rank}
    (h3 : ∀ γ : Fin t.numRoots, |rootCoord t ht γ i| ≤ 1)
    {u : K ⊗[ℚ] t.lieAlgebra ht} (hu : u ∈ negUnipotentSubmodule t ht ({i}ᶜ) K) :
    u ∈ gradeSubmodule t ht i (-1) K := by
  obtain ⟨hinl, hinr⟩ := (mem_negUnipotentSubmodule_iff K ({i}ᶜ) u).mp hu
  rw [mem_gradeSubmodule_iff]
  refine ⟨fun _ ↦ hinl, fun γ hγ ↦ hinr γ ?_⟩
  rw [mem_parabolicRoots]; intro j hj
  have hji : j = i := by simpa using hj
  subst hji
  have := h3 γ; rw [abs_le] at this; omega

/-- **Positive 3-Grading Riccati Criterion** (works even when `i* ≠ i`, e.g., `E_6` node 1):
if there exists `X : Fin r → 𝔤_{-1}` such that the Riccati differential on `𝔮_i` is surjective onto
`(𝔲_i^-)^r`, then `G(K)` acts generically `(r + 2)`-transitively on `G(K) / P_i(K)`. -/
theorem isGenericallyTransitiveOnFlag_of_threeGrading_surjective
    (D : DynkinType.ChevalleyDatum t ht) {i : Fin t.rank}
    (h3 : ∀ γ : Fin t.numRoots, |rootCoord t ht γ i| ≤ 1) {r : ℕ}
    (X : Fin r → negUnipotentSubmodule t ht ({i}ᶜ) K)
    (hsurj : Function.Surjective
      (fun h : parabolicIntersectOpp D K ({i}ᶜ) ↦ fun k : Fin r ↦
        (⟨⁅(gradeProj t ht i 0 K h.1).1, (X k).1⁆ +
          (2⁻¹ : K) • ⁅⁅(gradeProj t ht i 1 K h.1).1, (X k).1⁆, (X k).1⁆, by
            have hX_mem := mem_gradeSubmodule_neg_one_of_threeGrading K h3 (X k).2
            have hm1 := lie_gradeSubmodule_mem K i (gradeProj t ht i 0 K h.1).2 hX_mem
            rw [zero_add] at hm1
            have hm2 := lie_gradeSubmodule_mem K i (gradeProj t ht i 1 K h.1).2 hX_mem
            rw [show (1 : ℤ) + (-1) = 0 by omega] at hm2
            have hm3 := lie_gradeSubmodule_mem K i hm2 hX_mem
            rw [zero_add] at hm3
            exact Submodule.add_mem _ (gradeSubmodule_le_negUnipotent K (by omega) hm1)
              (Submodule.smul_mem _ _ (gradeSubmodule_le_negUnipotent K (by omega) hm3))⟩ :
          negUnipotentSubmodule t ht ({i}ᶜ) K))) :
    IsGenericallyTransitiveOnFlag D K ({i}ᶜ) (r + 2) := by
  classical
  let m := Fintype.card {γ : Fin t.numRoots // γ ∉ parabolicRoots t ht ({i}ᶜ)}
  let ord : Fin m ≃ {γ : Fin t.numRoots // γ ∉ parabolicRoots t ht ({i}ᶜ)} :=
    (Fintype.equivFin _).symm
  have hbij := negUnipotentVec_bijective K ord
  choose coords hcoords using fun k : Fin r ↦ hbij.2 (X k)
  rw [isGenericallyTransitiveOnFlag_iff_exists_surjective_adjoint]
  refine ⟨bigCellTuple D K ord coords, ?_⟩
  rw [bigCellTuple_eq_cons]
  refine (isSurjectiveAdjoint_cons_one_longest_iff K D ({i}ᶜ) _).mpr ?_
  convert hsurj using 1
  funext h k
  apply Subtype.ext
  have hh_par : h.1 ∈ parabolicLieSubalgebra t ht ({i}ᶜ) K :=
    ((mem_parabolicIntersectOpp_iff D K ({i}ᶜ) h.1).mp h.2).1
  have hh_eq := eq_gradeProj_zero_add_one_of_threeGrading K h3 hh_par
  conv_lhs => rw [hh_eq]
  rw [projNegUnipotent_adjointLieEquiv_inv_threeGrading K D h3 ord (coords k)
    (gradeProj t ht i 0 K h.1).2 (gradeProj t ht i 1 K h.1).2, hcoords k]

/-- **Positive 3-Grading Levi Criterion** (when `i* = i`): if there exists `X : Fin r → 𝔤_{-1}`
such that `h ∈ 𝔤_0 ↦ (fun k ↦ ⁅h, X k⁆)` is surjective onto `(𝔤_{-1})^r`, then
`IsGenericallyTransitiveOnFlag D K ({i}ᶜ) (r + 2)`. -/
theorem isGenericallyTransitiveOnFlag_of_threeGrading_levi_surjective
    (D : DynkinType.ChevalleyDatum t ht) {i : Fin t.rank}
    (h3 : ∀ γ : Fin t.numRoots, |rootCoord t ht γ i| ≤ 1)
    (hself : ∀ γ : Fin t.numRoots,
      rootCoord t ht (longestRootPerm t ht γ) i = -rootCoord t ht γ i) {r : ℕ}
    (X : Fin r → gradeSubmodule t ht i (-1) K)
    (hsurj : Function.Surjective
      (fun h : leviSubalgebra t ht i K ↦ fun k : Fin r ↦
        (⟨⁅h.1, (X k).1⁆, by
          have hh0 := (mem_leviSubalgebra_iff_mem_gradeSubmodule_zero K i h.1).mp h.2
          have hm := lie_gradeSubmodule_mem K i hh0 (X k).2
          rwa [zero_add] at hm⟩ : gradeSubmodule t ht i (-1) K))) :
    IsGenericallyTransitiveOnFlag D K ({i}ᶜ) (r + 2) := by
  have heq_q := parabolicIntersectOpp_eq_leviSubalgebra K D hself
  refine isGenericallyTransitiveOnFlag_of_threeGrading_surjective K D h3
    (fun k ↦ ⟨(X k).1, gradeSubmodule_le_negUnipotent K (by omega) (X k).2⟩) ?_
  intro Y
  let Y' : Fin r → gradeSubmodule t ht i (-1) K := fun k ↦
    ⟨(Y k).1, mem_gradeSubmodule_neg_one_of_threeGrading K h3 (Y k).2⟩
  obtain ⟨h, hh⟩ := hsurj Y'
  have hh0 : h.1 ∈ gradeSubmodule t ht i 0 K :=
    (mem_leviSubalgebra_iff_mem_gradeSubmodule_zero K i h.1).mp h.2
  refine ⟨⟨h.1, heq_q.symm ▸ h.2⟩, funext fun k ↦ Subtype.ext ?_⟩
  have h0 : (gradeProj t ht i 0 K h.1).1 = h.1 :=
    congrArg Subtype.val (gradeProj_apply_mem K i 0 ⟨h.1, hh0⟩)
  have h1 : (gradeProj t ht i 1 K h.1).1 = 0 :=
    congrArg Subtype.val (gradeProj_apply_mem_ne K i (by decide : (0 : ℤ) ≠ 1) hh0)
  have hhk := congrArg Subtype.val (congrFun hh k)
  simpa only [h0, h1, zero_lie, smul_zero, add_zero] using hhk

omit [IsAlgClosed K] in
/-- The Levi bracket preserves `negUnipotentSubmodule t ht ({i}ᶜ) K`. -/
theorem lie_mem_negUnipotent_of_mem_levi {i : Fin t.rank}
    {h u : K ⊗[ℚ] t.lieAlgebra ht}
    (hh : h ∈ leviSubalgebra t ht i K) (hu : u ∈ negUnipotentSubmodule t ht ({i}ᶜ) K) :
    ⁅h, u⁆ ∈ negUnipotentSubmodule t ht ({i}ᶜ) K := by
  have hh0 : h ∈ gradeSubmodule t ht i 0 K :=
    (mem_leviSubalgebra_iff_mem_gradeSubmodule_zero K i h).mp hh
  let b := (chevalleyLieBasis t ht).baseChange K
  obtain ⟨hinl, hinr⟩ := (mem_negUnipotentSubmodule_iff K ({i}ᶜ) u).mp hu
  rw [← b.sum_repr u, lie_sum]
  refine Submodule.sum_mem _ fun idx _ ↦ ?_
  rw [lie_smul]
  cases idx with
  | inl j => rw [hinl j, zero_smul]; exact Submodule.zero_mem _
  | inr γ =>
    by_cases hγ : γ ∈ parabolicRoots t ht ({i}ᶜ)
    · rw [hinr γ hγ, zero_smul]; exact Submodule.zero_mem _
    · have hlt : rootCoord t ht γ i < 0 := by
        by_contra hge; push Not at hge
        apply hγ; rw [mem_parabolicRoots]; intro j hj
        have hji : j = i := by simpa using hj
        rwa [hji]
      have hγ_mem : b (.inr γ) ∈ gradeSubmodule t ht i (rootCoord t ht γ i) K := by
        have hbe : b (.inr γ) = (1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht γ := by
          simp [b, Module.Basis.baseChange_apply]
        rw [hbe]
        exact one_tmul_chevalleySystem_mem_gradeSubmodule K rfl
      have hm := lie_gradeSubmodule_mem K i hh0 hγ_mem
      rw [zero_add] at hm
      exact Submodule.smul_mem _ _ (gradeSubmodule_le_negUnipotent K hlt hm)

/-- **Negative 3-Grading Levi Reduction**: when `|c_i(γ)| ≤ 1` and `i* = i`, generic
`(r + 2)`-transitivity yields points avoiding any nonzero polynomial hypersurface where the pure
Levi bracket `h ∈ 𝔤_0 ↦ (fun k ↦ ⁅h, X k⁆)` is surjective. -/
theorem exists_threeGrading_levi_surjective_avoiding (D : DynkinType.ChevalleyDatum t ht)
    {i : Fin t.rank} (h3 : ∀ γ : Fin t.numRoots, |rootCoord t ht γ i| ≤ 1)
    (hself : ∀ γ : Fin t.numRoots,
      rootCoord t ht (longestRootPerm t ht γ) i = -rootCoord t ht γ i)
    {m r : ℕ} (ord : Fin m ≃ {γ : Fin t.numRoots // γ ∉ parabolicRoots t ht ({i}ᶜ)})
    (hgen : IsGenericallyTransitiveOnFlag D K ({i}ᶜ) (r + 2))
    (W : MvPolynomial (Fin r × Fin m) K) (hW : W ≠ 0) :
    ∃ coords : Fin r → Fin m → K,
      MvPolynomial.eval (fun p : Fin r × Fin m ↦ coords p.1 p.2) W ≠ 0 ∧
      Function.Surjective
        (fun h : leviSubalgebra t ht i K ↦ fun k : Fin r ↦
          (⟨⁅h.1, (negUnipotentVec K ord (coords k)).1⁆,
            lie_mem_negUnipotent_of_mem_levi K h.2 (negUnipotentVec K ord (coords k)).2⟩ :
            negUnipotentSubmodule t ht ({i}ᶜ) K)) := by
  obtain ⟨coords, hW_ev, hsurj⟩ := exists_unipotent_surjective_avoiding D K ord hgen W hW
  refine ⟨coords, hW_ev, fun Y ↦ ?_⟩
  obtain ⟨h, hh⟩ := hsurj Y
  have hq := parabolicIntersectOpp_eq_leviSubalgebra K D hself
  have hh_levi : h.1 ∈ leviSubalgebra t ht i K := hq ▸ h.2
  have hh0 : h.1 ∈ gradeSubmodule t ht i 0 K :=
    (mem_leviSubalgebra_iff_mem_gradeSubmodule_zero K i h.1).mp hh_levi
  refine ⟨⟨h.1, hh_levi⟩, funext fun k ↦ Subtype.ext ?_⟩
  have hhk := congrArg Subtype.val (congrFun hh k)
  have hric := projNegUnipotent_adjointLieEquiv_inv_threeGrading K D h3 ord (coords k)
    hh0 (Submodule.zero_mem (gradeSubmodule t ht i 1 K))
  simp only [add_zero, zero_lie, smul_zero] at hric
  exact hric.symm.trans hhk

/-! ### 5-Grading Exact Triangular Reduction -/

omit [IsAlgClosed K] in
/-- Recursive `(X₁, X₂)` shift along a list of opposite-root indices in a 5-grading:
`X₁` is linear in grade `-1` coordinates, and `X₂ = (linear in grade -2) + B(grade -1)`. -/
private noncomputable def fiveGradingPair {i : Fin t.rank} {m : ℕ}
    (ord : Fin m ≃ {γ : Fin t.numRoots // γ ∉ parabolicRoots t ht ({i}ᶜ)})
    (coords : Fin m → K) :
    List (Fin m) → (K ⊗[ℚ] t.lieAlgebra ht) × (K ⊗[ℚ] t.lieAlgebra ht)
  | [] => (0, 0)
  | s :: l =>
    let p := fiveGradingPair ord coords l
    let e := coords s • ((1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht (ord s).1)
    if rootCoord t ht (ord s).1 i = -1 then
      (p.1 + e, p.2 + (2⁻¹ : K) • ⁅e, p.1⁆)
    else
      (p.1, p.2 + e)

omit [IsAlgClosed K] in
private theorem fiveGrading_grade_neg {i : Fin t.rank}
    (h5 : ∀ γ : Fin t.numRoots, |rootCoord t ht γ i| ≤ 2) {m : ℕ}
    (ord : Fin m ≃ {γ : Fin t.numRoots // γ ∉ parabolicRoots t ht ({i}ᶜ)}) (s : Fin m) :
    rootCoord t ht (ord s).1 i = -1 ∨ rootCoord t ht (ord s).1 i = -2 := by
  have hlt : rootCoord t ht (ord s).1 i < 0 := by
    by_contra hge; push Not at hge
    apply (ord s).2; rw [mem_parabolicRoots]; intro j hj
    have hji : j = i := by simpa using hj
    rwa [hji]
  have := h5 (ord s).1; rw [abs_le] at this; omega

omit [IsAlgClosed K] in
private theorem fiveGrading_lie_neg1_neg2_eq_zero {i : Fin t.rank}
    (h5 : ∀ γ : Fin t.numRoots, |rootCoord t ht γ i| ≤ 2)
    {u v : K ⊗[ℚ] t.lieAlgebra ht}
    (hu : u ∈ gradeSubmodule t ht i (-1) K) (hv : v ∈ gradeSubmodule t ht i (-2) K) :
    ⁅u, v⁆ = 0 := by
  have hbot3 : gradeSubmodule t ht i (-3) K = ⊥ :=
    gradeSubmodule_eq_bot_of_forall_ne K (by omega) fun γ ↦ by
      have := h5 γ; rw [abs_le] at this; omega
  have hm := lie_gradeSubmodule_mem K i hu hv
  rw [show (-1 : ℤ) + (-2) = -3 by omega, hbot3, Submodule.mem_bot] at hm
  exact hm

omit [IsAlgClosed K] in
private theorem fiveGrading_lie_neg2_neg2_eq_zero {i : Fin t.rank}
    (h5 : ∀ γ : Fin t.numRoots, |rootCoord t ht γ i| ≤ 2)
    {u v : K ⊗[ℚ] t.lieAlgebra ht}
    (hu : u ∈ gradeSubmodule t ht i (-2) K) (hv : v ∈ gradeSubmodule t ht i (-2) K) :
    ⁅u, v⁆ = 0 := by
  have hbot4 : gradeSubmodule t ht i (-4) K = ⊥ :=
    gradeSubmodule_eq_bot_of_forall_ne K (by omega) fun γ ↦ by
      have := h5 γ; rw [abs_le] at this; omega
  have hm := lie_gradeSubmodule_mem K i hu hv
  rw [show (-2 : ℤ) + (-2) = -4 by omega, hbot4, Submodule.mem_bot] at hm
  exact hm

private theorem adjointLieEquiv_inv_fiveGrading_fix2 (D : DynkinType.ChevalleyDatum t ht)
    {i : Fin t.rank} (h5 : ∀ γ : Fin t.numRoots, |rootCoord t ht γ i| ≤ 2)
    {m : ℕ} (ord : Fin m ≃ {γ : Fin t.numRoots // γ ∉ parabolicRoots t ht ({i}ᶜ)})
    (coords : Fin m → K) (l : List (Fin m)) {w : K ⊗[ℚ] t.lieAlgebra ht}
    (hw : w ∈ gradeSubmodule t ht i (-2) K) :
    adjointLieEquiv D K ((l.map fun s ↦
      D.rootSubgroupPoints (ord s).1 K (Multiplicative.ofAdd (coords s))).prod)⁻¹ w = w := by
  induction l with
  | nil => simp [adjointLieEquiv_one]
  | cons s l'' ihl =>
    rw [unipotentListProd_cons_inv K D ord coords s l'', adjointLieEquiv_mul]
    have h1 : adjointLieEquiv D K
        (D.rootSubgroupPoints (ord s).1 K (Multiplicative.ofAdd (-coords s))) w = w := by
      refine adjointLieEquiv_rootSubgroupPoints_eq_self K D _ _ _ ?_
      rcases fiveGrading_grade_neg h5 ord s with h1 | h2
      · exact fiveGrading_lie_neg1_neg2_eq_zero K h5
          (Submodule.smul_mem _ _ (one_tmul_chevalleySystem_mem_gradeSubmodule K h1)) hw
      · exact fiveGrading_lie_neg2_neg2_eq_zero K h5
          (Submodule.smul_mem _ _ (one_tmul_chevalleySystem_mem_gradeSubmodule K h2)) hw
    rw [h1, ihl]

private theorem adjointLieEquiv_inv_fiveGrading_act1 (D : DynkinType.ChevalleyDatum t ht)
    {i : Fin t.rank} (h5 : ∀ γ : Fin t.numRoots, |rootCoord t ht γ i| ≤ 2)
    {m : ℕ} (ord : Fin m ≃ {γ : Fin t.numRoots // γ ∉ parabolicRoots t ht ({i}ᶜ)})
    (coords : Fin m → K) (l : List (Fin m)) {w : K ⊗[ℚ] t.lieAlgebra ht}
    (hw : w ∈ gradeSubmodule t ht i (-1) K) :
    adjointLieEquiv D K ((l.map fun s ↦
      D.rootSubgroupPoints (ord s).1 K (Multiplicative.ofAdd (coords s))).prod)⁻¹ w =
      w + ⁅-(fiveGradingPair K ord coords l).1, w⁆ := by
  induction l with
  | nil => simp [fiveGradingPair, adjointLieEquiv_one]
  | cons s l'' ihl =>
    rw [unipotentListProd_cons_inv K D ord coords s l'', adjointLieEquiv_mul]
    let e := coords s • ((1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht (ord s).1)
    rcases fiveGrading_grade_neg h5 ord s with hs1 | hs2
    · have he1 : e ∈ gradeSubmodule t ht i (-1) K :=
        Submodule.smul_mem _ _ (one_tmul_chevalleySystem_mem_gradeSubmodule K hs1)
      have hbr2 : ⁅-e, w⁆ ∈ gradeSubmodule t ht i (-2) K := by
        have hm2 := lie_gradeSubmodule_mem K i (Submodule.neg_mem _ he1) hw
        rwa [show (-1 : ℤ) + (-1) = -2 by omega] at hm2
      have hstep1 : adjointLieEquiv D K
          (D.rootSubgroupPoints (ord s).1 K (Multiplicative.ofAdd (-coords s))) w =
          w + ⁅-e, w⁆ := by
        have hneg_e : (-coords s) • ((1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht (ord s).1) = -e := by
          simp [e]
        have hll : ⁅(-coords s) • ((1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht (ord s).1),
            ⁅(-coords s) • ((1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht (ord s).1), w⁆⁆ = 0 := by
          rw [hneg_e]; exact fiveGrading_lie_neg1_neg2_eq_zero K h5 (Submodule.neg_mem _ he1) hbr2
        simpa only [hneg_e] using
          adjointLieEquiv_rootSubgroupPoints_eq_add_lie K D (ord s).1 (-coords s) w hll
      rw [hstep1, map_add (adjointLieEquiv D K _), ihl,
        adjointLieEquiv_inv_fiveGrading_fix2 K D h5 ord coords l'' hbr2]
      simp only [fiveGradingPair, hs1, ↓reduceIte, neg_add, add_lie, e]
      rw [add_assoc]
    · have hstep2 : adjointLieEquiv D K
          (D.rootSubgroupPoints (ord s).1 K (Multiplicative.ofAdd (-coords s))) w = w := by
        refine adjointLieEquiv_rootSubgroupPoints_eq_self K D _ _ _ ?_
        rw [← lie_skew]
        have h0 := fiveGrading_lie_neg1_neg2_eq_zero K h5 hw
          (Submodule.smul_mem _ (-coords s) (one_tmul_chevalleySystem_mem_gradeSubmodule K hs2))
        rw [h0, neg_zero]
      rw [hstep2, ihl]
      have hne : rootCoord t ht (ord s).1 i ≠ -1 := by omega
      simp only [fiveGradingPair, hne, ↓reduceIte]

/-- Exact 5-grading evaluation of `Ad(u(coords))⁻¹ h` for `h ∈ 𝔤_0`. -/
private theorem adjointLieEquiv_inv_fiveGradingPair (D : DynkinType.ChevalleyDatum t ht)
    {i : Fin t.rank} (h5 : ∀ γ : Fin t.numRoots, |rootCoord t ht γ i| ≤ 2)
    {m : ℕ} (ord : Fin m ≃ {γ : Fin t.numRoots // γ ∉ parabolicRoots t ht ({i}ᶜ)})
    (coords : Fin m → K) (l : List (Fin m)) :
    let p := fiveGradingPair K ord coords l
    p.1 ∈ gradeSubmodule t ht i (-1) K ∧
    p.2 ∈ gradeSubmodule t ht i (-2) K ∧
    ∀ h ∈ gradeSubmodule t ht i 0 K,
      adjointLieEquiv D K
          ((l.map fun s ↦
            D.rootSubgroupPoints (ord s).1 K (Multiplicative.ofAdd (coords s))).prod)⁻¹ h =
        h + ⁅-p.1, h⁆ + ⁅-p.2, h⁆ + (2⁻¹ : K) • ⁅-p.1, ⁅-p.1, h⁆⁆ := by
  induction l with
  | nil =>
    refine ⟨Submodule.zero_mem _, Submodule.zero_mem _, fun h _ ↦ ?_⟩
    simp [fiveGradingPair, adjointLieEquiv_one]
  | cons s l ih =>
    obtain ⟨hp1, hp2, hAdl⟩ := ih
    let p := fiveGradingPair K ord coords l
    let e := coords s • ((1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht (ord s).1)
    rcases fiveGrading_grade_neg h5 ord s with hs1 | hs2
    · have he1 : e ∈ gradeSubmodule t ht i (-1) K :=
        Submodule.smul_mem _ _ (one_tmul_chevalleySystem_mem_gradeSubmodule K hs1)
      have hbr12 : ⁅e, p.1⁆ ∈ gradeSubmodule t ht i (-2) K := by
        have hm2 := lie_gradeSubmodule_mem K i he1 hp1
        rwa [show (-1 : ℤ) + (-1) = -2 by omega] at hm2
      simp only [fiveGradingPair, hs1, ↓reduceIte]
      refine ⟨Submodule.add_mem _ hp1 he1,
        Submodule.add_mem _ hp2 (Submodule.smul_mem _ _ hbr12), fun h hh ↦ ?_⟩
      rw [unipotentListProd_cons_inv K D ord coords s l, adjointLieEquiv_mul]
      have heh1 : ⁅-e, h⁆ ∈ gradeSubmodule t ht i (-1) K := by
        simpa only [add_zero] using lie_gradeSubmodule_mem K i (Submodule.neg_mem _ he1) hh
      have heeh2 : ⁅-e, ⁅-e, h⁆⁆ ∈ gradeSubmodule t ht i (-2) K := by
        have hm := lie_gradeSubmodule_mem K i (Submodule.neg_mem _ he1) heh1
        rwa [show (-1 : ℤ) + (-1) = -2 by omega] at hm
      have hstep1 : adjointLieEquiv D K
          (D.rootSubgroupPoints (ord s).1 K (Multiplicative.ofAdd (-coords s))) h =
          h + ⁅-e, h⁆ + (2⁻¹ : K) • ⁅-e, ⁅-e, h⁆⁆ := by
        have hneg_e : (-coords s) • ((1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht (ord s).1) = -e := by
          simp [e]
        have hlll : ⁅(-coords s) • ((1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht (ord s).1),
            ⁅(-coords s) • ((1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht (ord s).1),
              ⁅(-coords s) • ((1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht (ord s).1), h⁆⁆⁆ = 0 := by
          rw [hneg_e]; exact fiveGrading_lie_neg1_neg2_eq_zero K h5 (Submodule.neg_mem _ he1) heeh2
        simpa only [hneg_e] using
          adjointLieEquiv_rootSubgroupPoints_eq_three_terms K D (ord s).1 (-coords s) h hlll
      exact poly_fiveGrading_cons1_step K _ _ hstep1 (hAdl h hh)
        (adjointLieEquiv_inv_fiveGrading_act1 K D h5 ord coords l heh1)
        (adjointLieEquiv_inv_fiveGrading_fix2 K D h5 ord coords l (Submodule.smul_mem _ _ heeh2))
    · have he2 : e ∈ gradeSubmodule t ht i (-2) K :=
        Submodule.smul_mem _ _ (one_tmul_chevalleySystem_mem_gradeSubmodule K hs2)
      have hne : rootCoord t ht (ord s).1 i ≠ -1 := by omega
      simp only [fiveGradingPair, hne, ↓reduceIte]
      refine ⟨hp1, Submodule.add_mem _ hp2 he2, fun h hh ↦ ?_⟩
      rw [unipotentListProd_cons_inv K D ord coords s l, adjointLieEquiv_mul]
      have heh2 : ⁅-e, h⁆ ∈ gradeSubmodule t ht i (-2) K := by
        simpa only [add_zero] using lie_gradeSubmodule_mem K i (Submodule.neg_mem _ he2) hh
      have hstep2 : adjointLieEquiv D K
          (D.rootSubgroupPoints (ord s).1 K (Multiplicative.ofAdd (-coords s))) h =
          h + ⁅-e, h⁆ := by
        have hneg_e : (-coords s) • ((1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht (ord s).1) = -e := by
          simp [e]
        have hll : ⁅(-coords s) • ((1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht (ord s).1),
            ⁅(-coords s) • ((1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht (ord s).1), h⁆⁆ = 0 := by
          rw [hneg_e]; exact fiveGrading_lie_neg2_neg2_eq_zero K h5 (Submodule.neg_mem _ he2) heh2
        simpa only [hneg_e] using
          adjointLieEquiv_rootSubgroupPoints_eq_add_lie K D (ord s).1 (-coords s) h hll
      exact poly_fiveGrading_cons2_step K _ _ hstep2 (hAdl h hh)
        (adjointLieEquiv_inv_fiveGrading_fix2 K D h5 ord coords l heh2)

omit [IsAlgClosed K] in
/-- Polynomial shift map for a single factor in a 5-grading: grade-`-1` variables are fixed,
grade-`-2` variables are shifted by a quadratic polynomial in grade-`-1` variables. -/
private noncomputable def fiveGradingShiftPoly {i : Fin t.rank} {m : ℕ}
    (ord : Fin m ≃ {γ : Fin t.numRoots // γ ∉ parabolicRoots t ht ({i}ᶜ)})
    (l : List (Fin m)) (s : Fin m) : MvPolynomial (Fin m) K :=
  let _ : DecidableEq (Fin m) := inferInstance
  match l with
  | [] => 0
  | s₀ :: l' =>
    let b := (chevalleyLieBasis t ht).baseChange K
    if rootCoord t ht (ord s₀).1 i = -1 then
      let term : MvPolynomial (Fin m) K :=
        ∑ s₁ ∈ l'.toFinset.filter (fun s₁ ↦ rootCoord t ht (ord s₁).1 i = -1),
          MvPolynomial.C ((2⁻¹ : K) *
            b.repr ⁅(1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht (ord s₀).1,
              (1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht (ord s₁).1⁆ (.inr (ord s).1)) *
            MvPolynomial.X s₀ * MvPolynomial.X s₁
      fiveGradingShiftPoly ord l' s + term
    else
      fiveGradingShiftPoly ord l' s

omit [IsAlgClosed K] in
private theorem fiveGradingPair_fst_eq {i : Fin t.rank} {m : ℕ}
    (ord : Fin m ≃ {γ : Fin t.numRoots // γ ∉ parabolicRoots t ht ({i}ᶜ)})
    (coords : Fin m → K) (l : List (Fin m)) :
    (fiveGradingPair K ord coords l).1 =
      ((l.filter (fun s ↦ decide (rootCoord t ht (ord s).1 i = -1))).map
        (fun s ↦ coords s • ((1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht (ord s).1))).sum := by
  induction l with
  | nil => simp [fiveGradingPair]
  | cons s l ih =>
    by_cases h1 : rootCoord t ht (ord s).1 i = -1
    · simp only [fiveGradingPair, h1, ↓reduceIte, List.filter_cons, decide_true,
        List.map_cons, List.sum_cons, ih]
      exact add_comm _ _
    · simp only [fiveGradingPair, h1, ↓reduceIte, List.filter_cons, decide_false,
        Bool.false_eq_true, ↓reduceIte, ih]

omit [IsAlgClosed K] in
private theorem eval_fiveGradingShiftPoly {i : Fin t.rank} {m : ℕ}
    (ord : Fin m ≃ {γ : Fin t.numRoots // γ ∉ parabolicRoots t ht ({i}ᶜ)})
    (coords : Fin m → K) (l : List (Fin m)) (hnodup : l.Nodup) (s : Fin m)
    (hs2 : rootCoord t ht (ord s).1 i = -2) :
    let b := (chevalleyLieBasis t ht).baseChange K
    b.repr (fiveGradingPair K ord coords l).2 (.inr (ord s).1) =
      (if s ∈ l then coords s else 0) +
        MvPolynomial.eval coords (fiveGradingShiftPoly K ord l s) := by
  classical
  let b := (chevalleyLieBasis t ht).baseChange K
  induction l with
  | nil => simp [fiveGradingPair, fiveGradingShiftPoly]
  | cons s₀ l' ih =>
    obtain ⟨hs₀_not, hnd'⟩ := List.nodup_cons.mp hnodup
    have ih' := ih hnd'
    by_cases h1 : rootCoord t ht (ord s₀).1 i = -1
    · have hne_s : s ≠ s₀ := fun h ↦ by rw [h, h1] at hs2; omega
      simp only [fiveGradingPair, fiveGradingShiftPoly, h1, ↓reduceIte, map_add, map_smul,
        Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, ih',
        List.mem_cons, hne_s, false_or]
      rw [add_assoc]
      congr 1
      congr 1
      rw [fiveGradingPair_fst_eq, map_sum]
      have hfl : ((l'.filter fun s₁ ↦ decide (rootCoord t ht (ord s₁).1 i = -1)).map fun s₁ ↦
          coords s₁ • ((1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht (ord s₁).1)).sum =
          ∑ s₁ ∈ l'.toFinset.filter (fun s₁ ↦ rootCoord t ht (ord s₁).1 i = -1),
            coords s₁ • ((1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht (ord s₁).1) := by
        rw [← List.sum_toFinset _ (hnd'.filter _)]
        congr 1; ext x; simp
      rw [hfl, lie_sum, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s₁ _ ↦ ?_
      simp only [smul_lie, lie_smul, map_smul, Finsupp.smul_apply, smul_eq_mul, map_mul,
        MvPolynomial.eval_C, MvPolynomial.eval_X]
      ring
    · simp only [fiveGradingPair, fiveGradingShiftPoly, h1, ↓reduceIte, map_add, map_smul,
        Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, ih',
        List.mem_cons]
      have hcoord_s₀ : b.repr ((1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht (ord s₀).1) (.inr (ord s).1) =
          if s = s₀ then 1 else 0 := by
        have hbe : ((1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht (ord s₀).1) = b (.inr (ord s₀).1) := by
          simp [b, Module.Basis.baseChange_apply]
        rw [hbe, b.repr_self]
        by_cases heq : s = s₀
        · subst heq; simp
        · simp only [heq, ↓reduceIte]
          rw [Finsupp.single_eq_of_ne]
          intro h; exact heq (ord.injective (Subtype.ext (Sum.inr.inj h)))
      rw [hcoord_s₀]
      by_cases heq : s = s₀
      · subst heq; simp [hs₀_not]; ring
      · simp [heq]

omit [IsAlgClosed K] in
private theorem fiveGradingShiftPoly_aeval_fixed {i : Fin t.rank} {m : ℕ}
    (ord : Fin m ≃ {γ : Fin t.numRoots // γ ∉ parabolicRoots t ht ({i}ᶜ)})
    (f : Fin m → MvPolynomial (Fin m) K)
    (hfix : ∀ s : Fin m, rootCoord t ht (ord s).1 i = -1 → f s = MvPolynomial.X s)
    (l : List (Fin m)) (s : Fin m) :
    MvPolynomial.aeval f (fiveGradingShiftPoly K ord l s) = fiveGradingShiftPoly K ord l s := by
  induction l with
  | nil => simp [fiveGradingShiftPoly]
  | cons s₀ l' ih =>
    by_cases h1 : rootCoord t ht (ord s₀).1 i = -1
    · simp only [fiveGradingShiftPoly, h1, ↓reduceIte, map_add, ih, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun s₁ hs₁ ↦ ?_
      have hs₁_1 : rootCoord t ht (ord s₁).1 i = -1 := (Finset.mem_filter.mp hs₁).2
      simp [hfix s₀ h1, hfix s₁ hs₁_1]
    · simp only [fiveGradingShiftPoly, h1, ↓reduceIte, ih]

private theorem fiveGrading_negUnipotentVec_eq (D : DynkinType.ChevalleyDatum t ht)
    {i : Fin t.rank} (h5 : ∀ γ : Fin t.numRoots, |rootCoord t ht γ i| ≤ 2)
    {m : ℕ} (ord : Fin m ≃ {γ : Fin t.numRoots // γ ∉ parabolicRoots t ht ({i}ᶜ)})
    (c : Fin m → K) :
    let l0 := List.finRange m
    let p := fiveGradingPair K ord c l0
    let c' : Fin m → K := fun s ↦
      if rootCoord t ht (ord s).1 i = -1 then c s
      else c s + MvPolynomial.eval c (fiveGradingShiftPoly K ord l0 s)
    (negUnipotentVec K ord c').1 = p.1 + p.2 := by
  classical
  let l0 := List.finRange m
  have hnd0 : l0.Nodup := List.nodup_finRange m
  let b := (chevalleyLieBasis t ht).baseChange K
  let c' : Fin m → K := fun s ↦
    if rootCoord t ht (ord s).1 i = -1 then c s
    else c s + MvPolynomial.eval c (fiveGradingShiftPoly K ord l0 s)
  obtain ⟨hp1, hp2, _⟩ := adjointLieEquiv_inv_fiveGradingPair K D h5 ord c l0
  apply b.repr.injective
  ext idx
  rw [map_add, Finsupp.add_apply]
  have hnu1 := (mem_negUnipotentSubmodule_iff K ({i}ᶜ) (negUnipotentVec K ord c').1).mp
    (negUnipotentVec K ord c').2
  cases idx with
  | inl j =>
    rw [hnu1.1 j, ((mem_gradeSubmodule_iff K i (-1) _).mp hp1).1 (by omega) j,
      ((mem_gradeSubmodule_iff K i (-2) _).mp hp2).1 (by omega) j, add_zero]
  | inr γ =>
    by_cases hγ : γ ∈ parabolicRoots t ht ({i}ᶜ)
    · have hge : 0 ≤ rootCoord t ht γ i := (mem_parabolicRoots t ht).mp hγ i (by simp)
      rw [hnu1.2 γ hγ, ((mem_gradeSubmodule_iff K i (-1) _).mp hp1).2 γ (by omega),
        ((mem_gradeSubmodule_iff K i (-2) _).mp hp2).2 γ (by omega), add_zero]
    · let s : Fin m := ord.symm ⟨γ, hγ⟩
      have hsγ : (ord s).1 = γ := congrArg Subtype.val (ord.apply_symm_apply ⟨γ, hγ⟩)
      rw [← hsγ, negUnipotentVec_repr_ord]
      rcases fiveGrading_grade_neg h5 ord s with h1 | h2
      · rw [((mem_gradeSubmodule_iff K i (-2) _).mp hp2).2 (ord s).1 (by omega), add_zero]
        simp only [h1, ↓reduceIte]
        rw [fiveGradingPair_fst_eq]
        have hfl : ((l0.filter fun s₁ ↦ decide (rootCoord t ht (ord s₁).1 i = -1)).map fun s₁ ↦
            c s₁ • ((1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht (ord s₁).1)).sum =
            ∑ s₁ ∈ Finset.univ.filter (fun s₁ : Fin m ↦ rootCoord t ht (ord s₁).1 i = -1),
              c s₁ • ((1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht (ord s₁).1) := by
          rw [← List.sum_toFinset _ (hnd0.filter _)]
          congr 1; ext x; simp [l0]
        rw [hfl, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply, Finset.sum_eq_single s]
        · have hbe : ((1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht (ord s).1) = b (.inr (ord s).1) := by
            simp [b, Module.Basis.baseChange_apply]
          rw [map_smul, Finsupp.smul_apply, smul_eq_mul, hbe, b.repr_self,
            Finsupp.single_eq_same, mul_one]
        · intro s' _ hne
          have hbe : ((1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht (ord s').1) = b (.inr (ord s').1) := by
            simp [b, Module.Basis.baseChange_apply]
          rw [map_smul, Finsupp.smul_apply, smul_eq_mul, hbe, b.repr_self,
            Finsupp.single_eq_of_ne, mul_zero]
          intro h; exact hne (ord.injective (Subtype.ext (Sum.inr.inj h).symm))
        · intro hnot
          exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ s, h1⟩) hnot
      · rw [((mem_gradeSubmodule_iff K i (-1) _).mp hp1).2 (ord s).1 (by omega), zero_add]
        have hev := eval_fiveGradingShiftPoly K ord c l0 hnd0 s h2
        simp only [l0, List.mem_finRange, ↓reduceIte] at hev
        have hne1 : rootCoord t ht (ord s).1 i ≠ -1 := by omega
        simpa only [c', hne1, ↓reduceIte] using hev.symm

private theorem projNegUnipotent_adjointLieEquiv_inv_fiveGrading
    (D : DynkinType.ChevalleyDatum t ht)
    {i : Fin t.rank} (h5 : ∀ γ : Fin t.numRoots, |rootCoord t ht γ i| ≤ 2)
    {m : ℕ} (ord : Fin m ≃ {γ : Fin t.numRoots // γ ∉ parabolicRoots t ht ({i}ᶜ)})
    (c : Fin m → K) {h : K ⊗[ℚ] t.lieAlgebra ht} (hh0 : h ∈ gradeSubmodule t ht i 0 K) :
    let p := fiveGradingPair K ord c (List.finRange m)
    (projNegUnipotent t ht ({i}ᶜ) K
      (adjointLieEquiv D K (unipotentProd D K ord c)⁻¹ h)).1 =
      ⁅h, p.1⁆ + ⁅h, p.2⁆ + (2⁻¹ : K) • ⁅⁅h, p.1⁆, p.1⁆ := by
  let l0 := List.finRange m
  let p := fiveGradingPair K ord c l0
  obtain ⟨hp1, hp2, hAd⟩ := adjointLieEquiv_inv_fiveGradingPair K D h5 ord c l0
  have hAd_u : adjointLieEquiv D K (unipotentProd D K ord c)⁻¹ h =
      h + ⁅-p.1, h⁆ + ⁅-p.2, h⁆ + (2⁻¹ : K) • ⁅-p.1, ⁅-p.1, h⁆⁆ := by
    rw [unipotentProd_eq_list_prod]
    exact hAd h hh0
  have hm1 : ⁅-p.1, h⁆ ∈ negUnipotentSubmodule t ht ({i}ᶜ) K := by
    have hm := lie_gradeSubmodule_mem K i (Submodule.neg_mem _ hp1) hh0
    rw [add_zero] at hm; exact gradeSubmodule_le_negUnipotent K (by omega) hm
  have hm2 : ⁅-p.2, h⁆ ∈ negUnipotentSubmodule t ht ({i}ᶜ) K := by
    have hm := lie_gradeSubmodule_mem K i (Submodule.neg_mem _ hp2) hh0
    rw [add_zero] at hm; exact gradeSubmodule_le_negUnipotent K (by omega) hm
  have hm3 : (2⁻¹ : K) • ⁅-p.1, ⁅-p.1, h⁆⁆ ∈ negUnipotentSubmodule t ht ({i}ᶜ) K := by
    have hm1' := lie_gradeSubmodule_mem K i (Submodule.neg_mem _ hp1) hh0
    rw [add_zero] at hm1'
    have hm2' := lie_gradeSubmodule_mem K i (Submodule.neg_mem _ hp1) hm1'
    rw [show (-1 : ℤ) + (-1) = -2 by omega] at hm2'
    exact Submodule.smul_mem _ _ (gradeSubmodule_le_negUnipotent K (by omega) hm2')
  exact poly_proj_fiveGrading K (projNegUnipotent t ht ({i}ᶜ) K) hAd_u
    ((projNegUnipotent_eq_zero_iff K ({i}ᶜ) _).mpr (gradeSubmodule_le_parabolic K (le_refl 0) hh0))
    hm1 hm2 hm3 (projNegUnipotent_apply_mem K ({i}ᶜ))

/-- **Negative 5-Grading Levi Reduction** (general `r`, `i* = i`): if `|c_i(γ)| ≤ 2` and `i* = i`,
then generic `(r + 2)`-transitivity yields points avoiding any nonzero polynomial hypersurface where
the pure Levi bracket `h ∈ 𝔤_0 ↦ (fun k ↦ ⁅h, Y k⁆)` is surjective onto `(𝔲_i^-)^r`. -/
theorem exists_fiveGrading_levi_surjective_avoiding (D : DynkinType.ChevalleyDatum t ht)
    {i : Fin t.rank} (h5 : ∀ γ : Fin t.numRoots, |rootCoord t ht γ i| ≤ 2)
    (hself : ∀ γ : Fin t.numRoots,
      rootCoord t ht (longestRootPerm t ht γ) i = -rootCoord t ht γ i)
    {m r : ℕ} (ord : Fin m ≃ {γ : Fin t.numRoots // γ ∉ parabolicRoots t ht ({i}ᶜ)})
    (hgen : IsGenericallyTransitiveOnFlag D K ({i}ᶜ) (r + 2))
    (W : MvPolynomial (Fin r × Fin m) K) (hW : W ≠ 0) :
    ∃ coords : Fin r → Fin m → K,
      MvPolynomial.eval (fun p : Fin r × Fin m ↦ coords p.1 p.2) W ≠ 0 ∧
      Function.Surjective
        (fun h : leviSubalgebra t ht i K ↦ fun k : Fin r ↦
          (⟨⁅h.1, (negUnipotentVec K ord (coords k)).1⁆,
            lie_mem_negUnipotent_of_mem_levi K h.2 (negUnipotentVec K ord (coords k)).2⟩ :
            negUnipotentSubmodule t ht ({i}ᶜ) K)) := by
  classical
  let l0 : List (Fin m) := List.finRange m
  let liftK (k : Fin r) : MvPolynomial (Fin m) K →ₐ[K] MvPolynomial (Fin r × Fin m) K :=
    MvPolynomial.aeval fun s ↦ MvPolynomial.X (k, s)
  let shift (p : Fin r × Fin m) : MvPolynomial (Fin r × Fin m) K :=
    if rootCoord t ht (ord p.2).1 i = -1 then
      MvPolynomial.X p
    else
      MvPolynomial.X p + liftK p.1 (fiveGradingShiftPoly K ord l0 p.2)
  let shiftInv (p : Fin r × Fin m) : MvPolynomial (Fin r × Fin m) K :=
    if rootCoord t ht (ord p.2).1 i = -1 then
      MvPolynomial.X p
    else
      MvPolynomial.X p - liftK p.1 (fiveGradingShiftPoly K ord l0 p.2)
  let φ : MvPolynomial (Fin r × Fin m) K →ₐ[K] MvPolynomial (Fin r × Fin m) K :=
    MvPolynomial.aeval shift
  let ψ : MvPolynomial (Fin r × Fin m) K →ₐ[K] MvPolynomial (Fin r × Fin m) K :=
    MvPolynomial.aeval shiftInv
  have hcomp_id : ψ.comp φ = AlgHom.id K _ := by
    apply MvPolynomial.algHom_ext
    rintro ⟨k, s⟩
    simp only [AlgHom.comp_apply, AlgHom.id_apply, φ, MvPolynomial.aeval_X, shift]
    split_ifs with h1
    · simp [ψ, shiftInv, h1]
    · simp only [map_add, ψ, MvPolynomial.aeval_X, shiftInv, h1, ↓reduceIte]
      have hfix : (MvPolynomial.aeval shiftInv).comp (liftK k) =
          (liftK k).comp (MvPolynomial.aeval fun s' ↦
            if rootCoord t ht (ord s').1 i = -1 then MvPolynomial.X s'
            else MvPolynomial.X s' - fiveGradingShiftPoly K ord l0 s') := by
        apply MvPolynomial.algHom_ext
        intro s'
        simp only [AlgHom.comp_apply, liftK, MvPolynomial.aeval_X, shiftInv]
        split_ifs <;> simp
      have hfixed := AlgHom.congr_fun hfix (fiveGradingShiftPoly K ord l0 s)
      rw [AlgHom.comp_apply, AlgHom.comp_apply,
        fiveGradingShiftPoly_aeval_fixed K ord _ (fun s' hs' ↦ by simp [hs'])] at hfixed
      rw [hfixed, sub_add_cancel]
  have hφW_ne : φ W ≠ 0 := fun h0 ↦ hW (by
    have := congrArg ψ h0
    rw [map_zero, ← AlgHom.comp_apply, hcomp_id, AlgHom.id_apply] at this
    exact this)
  obtain ⟨c0, hc0_ev, hsurj0⟩ := exists_unipotent_surjective_avoiding D K ord hgen (φ W) hφW_ne
  let Ypair (k : Fin r) := fiveGradingPair K ord (c0 k) l0
  let coords (k : Fin r) (s : Fin m) : K :=
    if rootCoord t ht (ord s).1 i = -1 then c0 k s
    else c0 k s + MvPolynomial.eval (c0 k) (fiveGradingShiftPoly K ord l0 s)
  have hW_ev : MvPolynomial.eval (fun p : Fin r × Fin m ↦ coords p.1 p.2) W ≠ 0 := by
    have heval_φ : MvPolynomial.eval (fun p : Fin r × Fin m ↦ c0 p.1 p.2) (φ W) =
        MvPolynomial.eval (fun p : Fin r × Fin m ↦ coords p.1 p.2) W := by
      have hcomp : (MvPolynomial.aeval (fun p : Fin r × Fin m ↦ c0 p.1 p.2)).comp φ =
          MvPolynomial.aeval (fun p : Fin r × Fin m ↦ coords p.1 p.2) := by
        apply MvPolynomial.algHom_ext
        rintro ⟨k, s⟩
        simp only [AlgHom.comp_apply, φ, MvPolynomial.aeval_X, shift, coords]
        split_ifs with h1
        · simp
        · simp only [map_add, MvPolynomial.aeval_X]
          congr 1
          have hlk : (MvPolynomial.aeval (fun p : Fin r × Fin m ↦ c0 p.1 p.2)).comp (liftK k) =
              MvPolynomial.aeval (c0 k) := by
            apply MvPolynomial.algHom_ext; intro s'; simp [liftK]
          exact AlgHom.congr_fun hlk (fiveGradingShiftPoly K ord l0 s)
      exact AlgHom.congr_fun hcomp W
    rwa [← heval_φ]
  refine ⟨coords, hW_ev, fun Z ↦ ?_⟩
  let Z' : Fin r → negUnipotentSubmodule t ht ({i}ᶜ) K := fun k ↦
    ⟨(Z k).1 + (2⁻¹ : K) • ⁅(gradeProj t ht i (-1) K (Z k).1).1, (Ypair k).1⁆, by
      obtain ⟨hp1, _, _⟩ := adjointLieEquiv_inv_fiveGradingPair K D h5 ord (c0 k) l0
      have hm2 := lie_gradeSubmodule_mem K i (gradeProj t ht i (-1) K (Z k).1).2 hp1
      rw [show (-1 : ℤ) + (-1) = -2 by omega] at hm2
      exact Submodule.add_mem _ (Z k).2
        (Submodule.smul_mem _ _ (gradeSubmodule_le_negUnipotent K (by omega) hm2))⟩
  obtain ⟨h, hh⟩ := hsurj0 Z'
  have hq := parabolicIntersectOpp_eq_leviSubalgebra K D hself
  have hh_levi : h.1 ∈ leviSubalgebra t ht i K := hq ▸ h.2
  have hh0 : h.1 ∈ gradeSubmodule t ht i 0 K :=
    (mem_leviSubalgebra_iff_mem_gradeSubmodule_zero K i h.1).mp hh_levi
  refine ⟨⟨h.1, hh_levi⟩, funext fun k ↦ Subtype.ext ?_⟩
  obtain ⟨hp1, hp2, _⟩ := adjointLieEquiv_inv_fiveGradingPair K D h5 ord (c0 k) l0
  have hproj_eq := projNegUnipotent_adjointLieEquiv_inv_fiveGrading K D h5 ord (c0 k) hh0
  have hhk : ⁅h.1, (Ypair k).1⁆ + ⁅h.1, (Ypair k).2⁆ +
      (2⁻¹ : K) • ⁅⁅h.1, (Ypair k).1⁆, (Ypair k).1⁆ =
      (Z k).1 + (2⁻¹ : K) • ⁅(gradeProj t ht i (-1) K (Z k).1).1, (Ypair k).1⁆ :=
    hproj_eq.symm.trans (congrArg Subtype.val (congrFun hh k))
  have h1_mem : ⁅h.1, (Ypair k).1⁆ ∈ gradeSubmodule t ht i (-1) K := by
    simpa only [zero_add] using lie_gradeSubmodule_mem K i hh0 hp1
  have h2_mem : ⁅h.1, (Ypair k).2⁆ ∈ gradeSubmodule t ht i (-2) K := by
    simpa only [zero_add] using lie_gradeSubmodule_mem K i hh0 hp2
  have h3_mem : (2⁻¹ : K) • ⁅⁅h.1, (Ypair k).1⁆, (Ypair k).1⁆ ∈ gradeSubmodule t ht i (-2) K :=
    Submodule.smul_mem _ _ (by
      have hm := lie_gradeSubmodule_mem K i h1_mem hp1
      rwa [show (-1 : ℤ) + (-1) = -2 by omega] at hm)
  have h4_mem : (2⁻¹ : K) • ⁅(gradeProj t ht i (-1) K (Z k).1).1, (Ypair k).1⁆ ∈
      gradeSubmodule t ht i (-2) K :=
    Submodule.smul_mem _ _ (by
      have hm := lie_gradeSubmodule_mem K i (gradeProj t ht i (-1) K (Z k).1).2 hp1
      rwa [show (-1 : ℤ) + (-1) = -2 by omega] at hm)
  have hproj1_eq : (gradeProj t ht i (-1) K (Z k).1).1 = ⁅h.1, (Ypair k).1⁆ :=
    poly_gradeProj_cancel K (gradeProj t ht i (-1) K) hhk
      (congrArg Subtype.val (gradeProj_apply_mem K i (-1) ⟨_, h1_mem⟩))
      (gradeProj_apply_mem_ne K i (by decide : (-2 : ℤ) ≠ -1) h2_mem)
      (gradeProj_apply_mem_ne K i (by decide : (-2 : ℤ) ≠ -1) h3_mem)
      (gradeProj_apply_mem_ne K i (by decide : (-2 : ℤ) ≠ -1) h4_mem)
  rw [hproj1_eq] at hhk
  have hcancel : ⁅h.1, (Ypair k).1⁆ + ⁅h.1, (Ypair k).2⁆ = (Z k).1 := add_right_cancel hhk
  change ⁅h.1, (negUnipotentVec K ord (coords k)).1⁆ = (Z k).1
  rw [fiveGrading_negUnipotentVec_eq K D h5 ord (c0 k), lie_add, hcancel]

/-- **Positive 5-Grading Levi Criterion** (general `r`, `i* = i`): if `|c_i(γ)| ≤ 2`, `i* = i`,
and there exists `X : Fin r → 𝔲_i^-` such that the pure Levi bracket
`h ∈ 𝔤_0 ↦ (fun k ↦ ⁅h, X k⁆)` is surjective onto `(𝔲_i^-)^r`, then `G(K)` acts generically
`(r + 2)`-transitively on `G(K) / P_i(K)`. -/
theorem isGenericallyTransitiveOnFlag_of_fiveGrading_levi_surjective
    (D : DynkinType.ChevalleyDatum t ht) {i : Fin t.rank}
    (h5 : ∀ γ : Fin t.numRoots, |rootCoord t ht γ i| ≤ 2)
    (hself : ∀ γ : Fin t.numRoots,
      rootCoord t ht (longestRootPerm t ht γ) i = -rootCoord t ht γ i)
    {r : ℕ} (X : Fin r → negUnipotentSubmodule t ht ({i}ᶜ) K)
    (hsurj : Function.Surjective
      (fun h : leviSubalgebra t ht i K ↦ fun k : Fin r ↦
        (⟨⁅h.1, (X k).1⁆, lie_mem_negUnipotent_of_mem_levi K h.2 (X k).2⟩ :
          negUnipotentSubmodule t ht ({i}ᶜ) K))) :
    IsGenericallyTransitiveOnFlag D K ({i}ᶜ) (r + 2) := by
  classical
  let m := Fintype.card {γ : Fin t.numRoots // γ ∉ parabolicRoots t ht ({i}ᶜ)}
  let ord : Fin m ≃ {γ : Fin t.numRoots // γ ∉ parabolicRoots t ht ({i}ᶜ)} :=
    (Fintype.equivFin _).symm
  have hbij := negUnipotentVec_bijective K ord
  choose coords hcoords using fun k : Fin r ↦ hbij.2 (X k)
  let l0 : List (Fin m) := List.finRange m
  let c0 (k : Fin r) (s : Fin m) : K :=
    if rootCoord t ht (ord s).1 i = -1 then coords k s
    else coords k s - MvPolynomial.eval (coords k) (fiveGradingShiftPoly K ord l0 s)
  let Ypair (k : Fin r) := fiveGradingPair K ord (c0 k) l0
  have hX_eq (k : Fin r) : (X k).1 = (Ypair k).1 + (Ypair k).2 := by
    have hshift_eq (s : Fin m) :
        MvPolynomial.eval (c0 k) (fiveGradingShiftPoly K ord l0 s) =
          MvPolynomial.eval (coords k) (fiveGradingShiftPoly K ord l0 s) := by
      let f : Fin m → MvPolynomial (Fin m) K := fun s' ↦
        if rootCoord t ht (ord s').1 i = -1 then MvPolynomial.X s'
        else MvPolynomial.X s' - fiveGradingShiftPoly K ord l0 s'
      have hfix := fiveGradingShiftPoly_aeval_fixed K ord f
        (fun s' hs' ↦ by simp [f, hs']) l0 s
      have hcomp : (MvPolynomial.aeval (coords k)).comp (MvPolynomial.aeval f) =
          MvPolynomial.aeval (c0 k) := by
        apply MvPolynomial.algHom_ext; intro s'
        simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, f, c0]
        split_ifs <;> simp
      have h1 := congrArg (MvPolynomial.aeval (coords k)) hfix
      rw [← AlgHom.comp_apply, hcomp] at h1
      exact h1
    have hc_eq : (fun s : Fin m ↦
        if rootCoord t ht (ord s).1 i = -1 then c0 k s
        else c0 k s + MvPolynomial.eval (c0 k) (fiveGradingShiftPoly K ord l0 s)) = coords k := by
      funext s
      simp only [c0, hshift_eq s]
      split_ifs <;> ring
    have hvec := fiveGrading_negUnipotentVec_eq K D h5 ord (c0 k)
    dsimp only at hvec
    rw [hc_eq, hcoords k] at hvec
    exact hvec
  rw [isGenericallyTransitiveOnFlag_iff_exists_surjective_adjoint]
  refine ⟨bigCellTuple D K ord c0, ?_⟩
  rw [bigCellTuple_eq_cons]
  refine (isSurjectiveAdjoint_cons_one_longest_iff K D ({i}ᶜ) _).mpr fun Z ↦ ?_
  let Z' : Fin r → negUnipotentSubmodule t ht ({i}ᶜ) K := fun k ↦
    ⟨(Z k).1 - (2⁻¹ : K) • ⁅(gradeProj t ht i (-1) K (Z k).1).1, (Ypair k).1⁆, by
      obtain ⟨hp1, _, _⟩ := adjointLieEquiv_inv_fiveGradingPair K D h5 ord (c0 k) l0
      have hm2 := lie_gradeSubmodule_mem K i (gradeProj t ht i (-1) K (Z k).1).2 hp1
      rw [show (-1 : ℤ) + (-1) = -2 by omega] at hm2
      exact Submodule.sub_mem _ (Z k).2
        (Submodule.smul_mem _ _ (gradeSubmodule_le_negUnipotent K (by omega) hm2))⟩
  obtain ⟨h, hh⟩ := hsurj Z'
  have hq := parabolicIntersectOpp_eq_leviSubalgebra K D hself
  have hh0 : h.1 ∈ gradeSubmodule t ht i 0 K :=
    (mem_leviSubalgebra_iff_mem_gradeSubmodule_zero K i h.1).mp h.2
  refine ⟨⟨h.1, hq.symm ▸ h.2⟩, funext fun k ↦ Subtype.ext ?_⟩
  obtain ⟨hp1, hp2, _⟩ := adjointLieEquiv_inv_fiveGradingPair K D h5 ord (c0 k) l0
  have hproj_eq := projNegUnipotent_adjointLieEquiv_inv_fiveGrading K D h5 ord (c0 k) hh0
  have hhk : ⁅h.1, (Ypair k).1⁆ + ⁅h.1, (Ypair k).2⁆ =
      (Z k).1 - (2⁻¹ : K) • ⁅(gradeProj t ht i (-1) K (Z k).1).1, (Ypair k).1⁆ := by
    have hval := congrArg Subtype.val (congrFun hh k)
    dsimp only [Z'] at hval
    rwa [hX_eq k, lie_add] at hval
  have h1_mem : ⁅h.1, (Ypair k).1⁆ ∈ gradeSubmodule t ht i (-1) K := by
    simpa only [zero_add] using lie_gradeSubmodule_mem K i hh0 hp1
  have h2_mem : ⁅h.1, (Ypair k).2⁆ ∈ gradeSubmodule t ht i (-2) K := by
    simpa only [zero_add] using lie_gradeSubmodule_mem K i hh0 hp2
  have h4_mem : (2⁻¹ : K) • ⁅(gradeProj t ht i (-1) K (Z k).1).1, (Ypair k).1⁆ ∈
      gradeSubmodule t ht i (-2) K :=
    Submodule.smul_mem _ _ (by
      have hm := lie_gradeSubmodule_mem K i (gradeProj t ht i (-1) K (Z k).1).2 hp1
      rwa [show (-1 : ℤ) + (-1) = -2 by omega] at hm)
  have hproj1_eq : (gradeProj t ht i (-1) K (Z k).1).1 = ⁅h.1, (Ypair k).1⁆ := by
    have hgp := congrArg (fun v ↦ (gradeProj t ht i (-1) K v).1) hhk
    have h1p : (gradeProj t ht i (-1) K ⁅h.1, (Ypair k).1⁆).1 = ⁅h.1, (Ypair k).1⁆ :=
      congrArg Subtype.val (gradeProj_apply_mem K i (-1) ⟨_, h1_mem⟩)
    have h2p : (gradeProj t ht i (-1) K ⁅h.1, (Ypair k).2⁆).1 = 0 :=
      congrArg Subtype.val (gradeProj_apply_mem_ne K i (by decide : (-2 : ℤ) ≠ -1) h2_mem)
    have h4p : (gradeProj t ht i (-1) K
        ((2⁻¹ : K) • ⁅(gradeProj t ht i (-1) K (Z k).1).1, (Ypair k).1⁆)).1 = 0 :=
      congrArg Subtype.val (gradeProj_apply_mem_ne K i (by decide : (-2 : ℤ) ≠ -1) h4_mem)
    simp only [map_add, map_sub, Submodule.coe_add, Submodule.coe_sub, h1p, h2p, h4p,
      add_zero, sub_zero] at hgp
    exact hgp.symm
  dsimp only at hproj_eq ⊢
  rw [hproj_eq, hhk, ← hproj1_eq, sub_add_cancel]

end ThreeAndFiveGradingReduction

end TauCeti.PopovProof
