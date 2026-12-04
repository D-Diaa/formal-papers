module

public import PaperLib.Combinatorics.MatroidHodge.SemiSmallDecomp
public import PaperLib.Combinatorics.MatroidHodge.KahlerProduct

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Kähler Package for Matroid Chow Rings via Semi-Small Decomposition

Proves the Adiprasito–Huh–Katz Kähler package (`SatisfiesKahlerPackage`) for `ChowRing ℝ M` at
every strictly submodular (ample) class `ℓ : IsAmpleChowClass M ℓ` on every finite loopless
matroid `M` of rank `d + 1`, using the Braden–Huh–Matherne–Proudfoot–Wang (2020) semi-small
orthogonal decomposition (`SemiSmallDecomp`) and strong induction on `|E(M)|`.

## Main declarations
- `Matroid.chowDeg_chowPieceZero`, `Matroid.chowPiece_zero_eq_span_one`,
  `Matroid.nontrivial_chowRing`: basic degree-0 Chow ring properties.
- `Matroid.satisfiesKahlerPackage_of_isAmpleChowClass`: the full Kähler package (Poincaré duality,
  Hard Lefschetz, and Hodge–Riemann relations) for `ChowRing ℝ M` at every ample class.
-/

@[expose] public section

open Set Finset GradedAlgebra
open scoped TensorProduct

namespace Matroid

attribute [local instance] gradedAlgebraChowPiece

section BasicChowHelpers
variable {α : Type*}

/-- On a rank-1 finite loopless matroid, `chowDeg` is the inverse of `chowPieceZeroLinearEquiv`. -/
lemma chowDeg_chowPieceZero (M : Matroid α) [M.Finite] [M.Loopless]
    (hd : M.rank = 0 + 1) (r : ℝ) :
    chowDeg M hd (chowPieceZeroLinearEquiv ℝ M r) = r := by
  have h1 : chowDeg M hd (chowPieceZeroLinearEquiv ℝ M 1) = 1 := by
    have hfl := chowDeg_flagMonomial M hd (s := ∅) (by simp) Finset.card_empty
    convert hfl using 2
    apply Subtype.ext
    simp [chowFlagMonomial_empty]
  have hr : chowPieceZeroLinearEquiv ℝ M r = r • chowPieceZeroLinearEquiv ℝ M 1 := by
    rw [← map_smul, smul_eq_mul, mul_one]
  rw [hr, map_smul, h1, smul_eq_mul, mul_one]

/-- Degree-0 piece `chowPiece ℝ M 0` is the 1-dimensional span of `1`. -/
lemma chowPiece_zero_eq_span_one (M : Matroid α) [M.Finite] :
    chowPiece ℝ M 0 = Submodule.span ℝ {(1 : ChowRing ℝ M)} := by
  ext x
  rw [Submodule.mem_span_singleton]
  refine ⟨fun hx ↦ ⟨(chowPieceZeroLinearEquiv ℝ M).symm ⟨x, hx⟩, ?_⟩, fun ⟨r, hr⟩ ↦
    hr ▸ Submodule.smul_mem _ r SetLike.GradedOne.one_mem⟩
  have h := congrArg Subtype.val
    ((chowPieceZeroLinearEquiv ℝ M).apply_symm_apply ⟨x, hx⟩)
  rw [coe_chowPieceZeroLinearEquiv_apply, Algebra.algebraMap_eq_smul_one] at h
  exact h

/-- `ChowRing ℝ M` is nontrivial for every finite matroid `M`. -/
lemma nontrivial_chowRing (M : Matroid α) [M.Finite] : Nontrivial (ChowRing ℝ M) := by
  refine ⟨⟨0, 1, fun h ↦ zero_ne_one (α := ℝ) ?_⟩⟩
  have hsub : (⟨0, (chowPiece ℝ M 0).zero_mem⟩ : chowPiece ℝ M 0) =
      ⟨1, SetLike.GradedOne.one_mem⟩ := Subtype.ext h
  have hsym := congrArg (chowPieceZeroLinearEquiv ℝ M).symm hsub
  have h0 : (chowPieceZeroLinearEquiv ℝ M).symm ⟨0, (chowPiece ℝ M 0).zero_mem⟩ = 0 := map_zero _
  have h1 : (chowPieceZeroLinearEquiv ℝ M).symm ⟨1, SetLike.GradedOne.one_mem⟩ = 1 := by
    simpa using chowPieceZeroLinearEquiv_symm_algebraMap ℝ M 1
  rw [h0, h1] at hsym
  exact hsym

/-- `chowPiece ℝ M k` vanishes for all `k > d` when `M.rank = d + 1`. -/
lemma chowPiece_vanish (M : Matroid α) [M.Finite] {d : ℕ} (hd : M.rank = d + 1) :
    ∀ k, d < k → chowPiece ℝ M k = ⊥ := fun k hk ↦
  chowPiece_eq_bot_of_rank_le ℝ (by omega) (by omega)

/-- `1 ≠ 0` in the tensor product of two real Chow rings. -/
private lemma one_ne_zero_tensor_chowRing (M₁ M₂ : Matroid α) [M₁.Finite] [M₂.Finite] :
    (1 : ChowRing ℝ M₁ ⊗[ℝ] ChowRing ℝ M₂) ≠ 0 := by
  let φ₁ : ChowRing ℝ M₁ →ₗ[ℝ] ℝ :=
    (chowPieceZeroLinearEquiv ℝ M₁).symm.toLinearMap.comp (gradedProj (chowPiece ℝ M₁) 0)
  let φ₂ : ChowRing ℝ M₂ →ₗ[ℝ] ℝ :=
    (chowPieceZeroLinearEquiv ℝ M₂).symm.toLinearMap.comp (gradedProj (chowPiece ℝ M₂) 0)
  intro h
  have h1 : tensorMulLinear φ₁ φ₂ (1 : ChowRing ℝ M₁ ⊗[ℝ] ChowRing ℝ M₂) = 0 := by
    rw [h, map_zero]
  rw [Algebra.TensorProduct.one_def, tensorMulLinear_tmul] at h1
  simp only [φ₁, φ₂, LinearMap.comp_apply, LinearEquiv.coe_coe] at h1
  rw [gradedProj_of_mem (chowPiece ℝ M₁) SetLike.GradedOne.one_mem,
    gradedProj_of_mem (chowPiece ℝ M₂) SetLike.GradedOne.one_mem] at h1
  have ho₁ : (chowPieceZeroLinearEquiv ℝ M₁).symm ⟨1, SetLike.GradedOne.one_mem⟩ = 1 := by
    simpa using chowPieceZeroLinearEquiv_symm_algebraMap ℝ M₁ 1
  have ho₂ : (chowPieceZeroLinearEquiv ℝ M₂).symm ⟨1, SetLike.GradedOne.one_mem⟩ = 1 := by
    simpa using chowPieceZeroLinearEquiv_symm_algebraMap ℝ M₂ 1
  rw [ho₁, ho₂, mul_one] at h1
  exact one_ne_zero h1

private lemma ncard_deleteSingle_lt {M : Matroid α} [M.Finite] {i : α} (hi : i ∈ M.E) :
    (M ＼ ({i} : Set α)).E.ncard < M.E.ncard := by
  rw [delete_ground]
  exact Set.ncard_lt_ncard (Set.sdiff_singleton_ssubset.mpr hi) M.ground_finite

private lemma ncard_restrictProperFlat_lt {M : Matroid α} [M.Finite] (G : M.ProperFlat) :
    (M ↾ (G : Set α)).E.ncard < M.E.ncard := by
  rw [restrict_ground_eq]
  exact Set.ncard_lt_ncard (Set.ssubset_iff_subset_ne.mpr ⟨G.subset_ground, fun hEq ↦
    G.lt_top.ne (SetLike.coe_injective (by simpa [Flat.coe_top] using hEq))⟩) M.ground_finite

private lemma ncard_contractProperFlat_lt {M : Matroid α} [M.Finite]
    (G : M.ProperFlat) : (M ／ (G : Set α)).E.ncard < M.E.ncard := by
  rw [contract_ground]
  obtain ⟨a, haG, _⟩ := G.exists_mem_sdiff_loops
  exact Set.ncard_lt_ncard (Set.ssubset_iff_subset_ne.mpr ⟨Set.sdiff_subset, fun hEq ↦
    (hEq.symm ▸ G.subset_ground haG).2 haG⟩) M.ground_finite

private lemma exists_properFlat_of_two_le_rank {M : Matroid α} [M.Loopless]
    (hr : 2 ≤ M.rank) : Nonempty M.ProperFlat := by
  have hEne : M.E.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have hr0 : M.rank = 0 := by rw [← M.rk_ground, h, M.rk_empty]
    omega
  obtain ⟨e, he⟩ := hEne
  refine ⟨⟨Flat.ofClosure M {e}, ?_, ?_⟩⟩
  · refine lt_of_le_of_ne bot_le fun hEq ↦ ?_
    have h0 : M.closure {e} = ∅ := by
      have := congrArg (fun K : M.Flat ↦ (K : Set α)) hEq.symm
      simpa [Flat.coe_bot, loops_eq_empty] using this
    exact (h0 ▸ M.subset_closure {e} (Set.singleton_subset_iff.mpr he) (Set.mem_singleton e) :
      e ∈ (∅ : Set α))
  · refine lt_of_le_of_ne le_top fun hEq ↦ ?_
    have htop : M.closure {e} = M.E := by
      have := congrArg (fun K : M.Flat ↦ (K : Set α)) hEq
      simpa [Flat.coe_top] using this
    have hr1 : M.rank ≤ 1 := by
      rw [← M.rk_ground, ← htop, M.rk_closure_eq]
      exact (M.rk_le_ncard (Set.finite_singleton e)).trans (by simp)
    omega

/-- Rank-1 (`d = 0`) base case of the Kähler package for `ChowRing ℝ M`. -/
private lemma satisfiesKahlerPackage_rank_one (M : Matroid α) [M.Finite] [M.Loopless]
    (hd : M.rank = 0 + 1) {ℓ : ChowRing ℝ M} (hℓ : ℓ ∈ chowPiece ℝ M 1) :
    SatisfiesKahlerPackage (chowPiece ℝ M) 0 (chowDeg M hd) hℓ := by
  let e0 : ℝ ≃ₗ[ℝ] chowPiece ℝ M 0 := chowPieceZeroLinearEquiv ℝ M
  refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_, fun k hk x hx hne ↦ ?_⟩
  · obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk
    have hpair : ∀ a b : ℝ,
        poincarePairing (chowPiece ℝ M) 0 (chowDeg M hd) 0 hk (e0 a) (e0 b) = a * b := by
      intro a b
      rw [poincarePairing_apply, show (⟨(e0 a).1 * (e0 b).1,
          mul_mem_top_of_le (chowPiece ℝ M) 0 hk (e0 a).2 (e0 b).2⟩ : chowPiece ℝ M 0) =
          e0 (a * b) by ext; simp [e0, map_mul], chowDeg_chowPieceZero]
    refine ⟨fun x₁ x₂ h ↦ ?_, fun φ ↦ ?_⟩
    · obtain ⟨a₁, rfl⟩ := e0.surjective x₁
      obtain ⟨a₂, rfl⟩ := e0.surjective x₂
      have h1 := LinearMap.congr_fun h (e0 1)
      rw [hpair, hpair, mul_one, mul_one] at h1
      rw [h1]
    · refine ⟨e0 (φ (e0 1)), ?_⟩
      ext y
      obtain ⟨b, rfl⟩ := e0.surjective y
      rw [hpair]
      have hb : e0 b = b • e0 1 := by rw [← map_smul, smul_eq_mul, mul_one]
      rw [hb, map_smul, smul_eq_mul, mul_comm]
  · obtain rfl : k = 0 := by omega
    rw [show lefschetzMap (chowPiece ℝ M) 0 hℓ 0 hk = LinearMap.id by
      ext x; simp [coe_lefschetzMap_apply]]
    exact Function.bijective_id
  · obtain rfl : k = 0 := by omega
    obtain ⟨c, rfl⟩ := e0.surjective x
    have hc : c ≠ 0 := fun h ↦ hne (by rw [h, map_zero])
    rw [pow_zero, one_mul, lefschetzBilin_apply,
      show (⟨ℓ ^ (0 - 2 * 0) * ((e0 c).1 * (e0 c).1),
        pow_sub_two_mul_mul_mem_top (chowPiece ℝ M) 0 hℓ hk (e0 c).2 (e0 c).2⟩ :
        chowPiece ℝ M 0) = e0 (c * c) by ext; simp [e0, map_mul],
      chowDeg_chowPieceZero]
    exact mul_self_pos.mpr hc

private lemma satisfiesHardLefschetz_of_eq {A : Type*} [CommRing A] [Algebra ℝ A]
    {𝒜 : ℕ → Submodule ℝ A} [SetLike.GradedMonoid 𝒜] {d : ℕ}
    {ℓ₁ ℓ₂ : A} {hℓ₁ : ℓ₁ ∈ 𝒜 1} {hℓ₂ : ℓ₂ ∈ 𝒜 1} (h : ℓ₁ = ℓ₂)
    (hHL : SatisfiesHardLefschetz 𝒜 d hℓ₁) : SatisfiesHardLefschetz 𝒜 d hℓ₂ := by
  subst h; exact hHL

private lemma satisfiesHodgeRiemann_of_eq {A : Type*} [CommRing A] [Algebra ℝ A]
    {𝒜 : ℕ → Submodule ℝ A} [SetLike.GradedMonoid 𝒜] {d : ℕ} {deg : 𝒜 d →ₗ[ℝ] ℝ}
    {ℓ₁ ℓ₂ : A} {hℓ₁ : ℓ₁ ∈ 𝒜 1} {hℓ₂ : ℓ₂ ∈ 𝒜 1} (h : ℓ₁ = ℓ₂)
    (hHR : SatisfiesHodgeRiemann 𝒜 d deg hℓ₁) : SatisfiesHodgeRiemann 𝒜 d deg hℓ₂ := by
  subst h; exact hHR

private lemma satisfiesKahlerPackage_of_eq {A : Type*} [CommRing A] [Algebra ℝ A]
    {𝒜 : ℕ → Submodule ℝ A} [SetLike.GradedMonoid 𝒜] {d : ℕ} {deg : 𝒜 d →ₗ[ℝ] ℝ}
    {ℓ₁ ℓ₂ : A} {hℓ₁ : ℓ₁ ∈ 𝒜 1} {hℓ₂ : ℓ₂ ∈ 𝒜 1} (h : ℓ₁ = ℓ₂)
    (hKP : SatisfiesKahlerPackage 𝒜 d deg hℓ₁) : SatisfiesKahlerPackage 𝒜 d deg hℓ₂ := by
  subst h; exact hKP

end BasicChowHelpers

/-! ### Semi-Small Orthogonal Direct Sum, Hard Lefschetz, and Homotopy Induction -/

section SemiSmallInduction
variable {α : Type*}

/-- Strong induction hypothesis for the Chow Kähler package on matroids with fewer than `M.E.ncard`
elements. -/
private abbrev ChowKahlerIH (M : Matroid α) : Prop :=
  ∀ (N : Matroid α) [N.Finite] [N.Loopless], N.E.ncard < M.E.ncard →
    ∀ {dN : ℕ} (hdN : N.rank = dN + 1) {ℓN : ChowRing ℝ N} (hℓN : IsAmpleChowClass N ℓN),
      SatisfiesKahlerPackage (chowPiece ℝ N) dN (chowDeg N hdN) hℓN.mem_chowPiece_one

/-- For any `F : SplittingFlat M i`, the tensor summand `(M ↾ F) ⊗ (M ／ insert i F)` satisfies
the Kähler package at `chowSplitDivisor F (chowSubmodClass (M ＼ {i}) c')` under `ih`. -/
private lemma splittingSummand_kahlerPackage {M : Matroid α} [M.Finite] [M.Loopless]
    {i : α} (F : SplittingFlat M i) {c' : Set α → ℝ}
    (hc' : IsStrictlySubmodular (M ＼ ({i} : Set α)) c') (ih : ChowKahlerIH M) :
    let _ : (M ↾ (F.carrier : Set α)).Loopless := restrictProperFlat_loopless M F.carrier
    let _ : (M ／ (F.lift : Set α)).Loopless := contractProperFlat_loopless M F.lift
    let dL : ℕ := M.rk (F.carrier : Set α) - 1
    let dR : ℕ := M.rank - M.rk (F.lift : Set α) - 1
    let hdL : (M ↾ (F.carrier : Set α)).rank = dL + 1 := by
      rw [restrictProperFlat_rank]; have := F.carrier.one_le_rk; omega
    let hdR : (M ／ (F.lift : Set α)).rank = dR + 1 := by
      rw [contractProperFlat_rank]; have := F.lift.rk_lt_rank; omega
    ∃ hmem : chowSplitDivisor F (chowSubmodClass (M ＼ ({i} : Set α)) c') ∈
        tensorPiece (chowPiece ℝ (M ↾ (F.carrier : Set α)))
          (chowPiece ℝ (M ／ (F.lift : Set α))) 1,
      SatisfiesKahlerPackage
        (tensorPiece (chowPiece ℝ (M ↾ (F.carrier : Set α)))
          (chowPiece ℝ (M ／ (F.lift : Set α))))
        (dL + dR)
        (tensorDeg (chowPiece ℝ (M ↾ (F.carrier : Set α)))
          (chowPiece ℝ (M ／ (F.lift : Set α)))
          (chowDeg (M ↾ (F.carrier : Set α)) hdL)
          (chowDeg (M ／ (F.lift : Set α)) hdR)) hmem := by
  let _ : (M ↾ (F.carrier : Set α)).Loopless := restrictProperFlat_loopless M F.carrier
  let _ : (M ／ (F.lift : Set α)).Loopless := contractProperFlat_loopless M F.lift
  let _ := finiteDimensional_chowPiece (M ↾ (F.carrier : Set α))
  let _ := finiteDimensional_chowPiece (M ／ (F.lift : Set α))
  let dL : ℕ := M.rk (F.carrier : Set α) - 1
  let dR : ℕ := M.rank - M.rk (F.lift : Set α) - 1
  have hdL : (M ↾ (F.carrier : Set α)).rank = dL + 1 := by
    rw [restrictProperFlat_rank]; have := F.carrier.one_le_rk; omega
  have hdR : (M ／ (F.lift : Set α)).rank = dR + 1 := by
    rw [contractProperFlat_rank]; have := F.lift.rk_lt_rank; omega
  obtain ⟨ℓL, ℓR, hℓL, hℓR, hsplit⟩ := chowSplitDivisor_chowSubmodClass F hc'
  have hKPL := ih (M ↾ (F.carrier : Set α)) (ncard_restrictProperFlat_lt F.carrier) hdL hℓL
  have hKPR := ih (M ／ (F.lift : Set α)) (ncard_contractProperFlat_lt F.lift) hdR hℓR
  have hKP := hKPL.tensorProduct (chowPiece_vanish _ hdL) (chowPiece_vanish _ hdR) hKPR
  have hmem : chowSplitDivisor F (chowSubmodClass (M ＼ ({i} : Set α)) c') ∈
      tensorPiece (chowPiece ℝ (M ↾ (F.carrier : Set α)))
        (chowPiece ℝ (M ／ (F.lift : Set α))) 1 := by
    rw [hsplit]
    exact tensorClass_mem_one hℓL.mem_chowPiece_one hℓR.mem_chowPiece_one
  refine ⟨hmem, satisfiesKahlerPackage_of_eq hsplit.symm hKP⟩

/-- **Non-Coloop Semi-Small Step**: produces a weakly submodular base class `c_base` on `M`
whose `chowSubmodClass` satisfies `SatisfiesKahlerPackage`. -/
private lemma exists_base_kahlerPackage_of_not_isColoop {M : Matroid α} [M.Finite] [M.Loopless]
    {d : ℕ} (hd : M.rank = d + 1) {i : α} (hi : i ∈ M.E) (hnc : ¬ M.IsColoop i)
    (hE' : (M.E \ {i}).Nonempty) (ih : ChowKahlerIH M) :
    ∃ c_base : Set α → ℝ, IsWeaklySubmodular M c_base ∧
      SatisfiesKahlerPackage (chowPiece ℝ M) d (chowDeg M hd)
        (chowSubmodClass_mem_chowPiece_one M c_base) := by
  classical
  let _ := Fintype.ofFinite (SplittingFlat M i)
  let c' : Set α → ℝ := stdSubmodFn (M ＼ ({i} : Set α))
  have hc' : IsStrictlySubmodular (M ＼ ({i} : Set α)) c' :=
    isStrictlySubmodular_stdSubmodFn (M ＼ ({i} : Set α))
  let ℓ' : ChowRing ℝ (M ＼ ({i} : Set α)) := chowSubmodClass (M ＼ ({i} : Set α)) c'
  have hℓ' : IsAmpleChowClass (M ＼ ({i} : Set α)) ℓ' := ⟨c', hc', rfl⟩
  let c_base : Set α → ℝ := fun A ↦ c' (A \ {i})
  have hc_base : IsWeaklySubmodular M c_base :=
    isWeaklySubmodular_deletePull i hc'.isWeaklySubmodular
  have hℓ_eq : chowSubmodClass M c_base = chowDeletePullback M i ℓ' :=
    (chowDeletePullback_chowSubmodClass M i hc'.1 (by simpa [delete_ground] using hc'.2.1)).symm
  have hd' : (M ＼ ({i} : Set α)).rank = d + 1 := by
    rw [deleteSingle_rank_of_not_isColoop M hnc, hd]
  let B : Option (SplittingFlat M i) → Type _ := fun
    | none => ChowRing ℝ (M ＼ ({i} : Set α))
    | some F => ChowRing ℝ (M ↾ (F.carrier : Set α)) ⊗[ℝ] ChowRing ℝ (M ／ (F.lift : Set α))
  let _ : ∀ j, CommRing (B j) := fun | none => inferInstance | some _ => inferInstance
  let _ : ∀ j, Algebra ℝ (B j) := fun | none => inferInstance | some _ => inferInstance
  let ℬ : ∀ j, ℕ → Submodule ℝ (B j) := fun
    | none => chowPiece ℝ (M ＼ ({i} : Set α))
    | some F => tensorPiece (chowPiece ℝ (M ↾ (F.carrier : Set α)))
        (chowPiece ℝ (M ／ (F.lift : Set α)))
  let _ : ∀ j, SetLike.GradedMonoid (ℬ j) := fun | none => inferInstance | some _ => inferInstance
  let s : Option (SplittingFlat M i) → ℕ := fun | none => 0 | some _ => 1
  let dB : Option (SplittingFlat M i) → ℕ := fun
    | none => d
    | some F => (M.rk (F.carrier : Set α) - 1) + (M.rank - M.rk (F.lift : Set α) - 1)
  have hdB : ∀ j, dB j + 2 * s j = d := by
    rintro (_ | F)
    · simp [dB, s]
    · have h1 := F.carrier.one_le_rk
      have h2 := F.lift.rk_lt_rank
      have h3 := F.rk_lift
      dsimp only [dB, s]; omega
  have hvanB : ∀ j k, dB j < k → ℬ j k = ⊥ := by
    rintro (_ | F) k hk
    · exact chowPiece_vanish (M ＼ ({i} : Set α)) hd' k hk
    · let _ : (M ↾ (F.carrier : Set α)).Loopless := restrictProperFlat_loopless M F.carrier
      let _ : (M ／ (F.lift : Set α)).Loopless := contractProperFlat_loopless M F.lift
      have hdL : (M ↾ (F.carrier : Set α)).rank = (M.rk (F.carrier : Set α) - 1) + 1 := by
        rw [restrictProperFlat_rank]; have := F.carrier.one_le_rk; omega
      have hdR : (M ／ (F.lift : Set α)).rank = (M.rank - M.rk (F.lift : Set α) - 1) + 1 := by
        rw [contractProperFlat_rank]; have := F.lift.rk_lt_rank; omega
      exact tensorPiece_eq_bot_of_gt (chowPiece_vanish _ hdL) (chowPiece_vanish _ hdR) hk
  let degB : ∀ j, ℬ j (dB j) →ₗ[ℝ] ℝ := fun
    | none => chowDeg (M ＼ ({i} : Set α)) hd'
    | some F =>
      let _ : (M ↾ (F.carrier : Set α)).Loopless := restrictProperFlat_loopless M F.carrier
      let _ : (M ／ (F.lift : Set α)).Loopless := contractProperFlat_loopless M F.lift
      tensorDeg (chowPiece ℝ (M ↾ (F.carrier : Set α)))
        (chowPiece ℝ (M ／ (F.lift : Set α)))
        (chowDeg (M ↾ (F.carrier : Set α)) (d := M.rk (F.carrier : Set α) - 1)
          (by rw [restrictProperFlat_rank]; have := F.carrier.one_le_rk; omega))
        (chowDeg (M ／ (F.lift : Set α)) (d := M.rank - M.rk (F.lift : Set α) - 1)
          (by rw [contractProperFlat_rank]; have := F.lift.rk_lt_rank; omega))
  let ℓB : ∀ j, B j := fun
    | none => ℓ'
    | some F => chowSplitDivisor F ℓ'
  have hℓB : ∀ j, ℓB j ∈ ℬ j 1 := by
    rintro (_ | F)
    · exact hℓ'.mem_chowPiece_one
    · exact (splittingSummand_kahlerPackage F hc' ih).1
  let f : ∀ j, B j →ₗ[ℝ] ChowRing ℝ M := fun
    | none => (chowDeletePullback M i).toLinearMap
    | some F => splitGysin F
  have hKP_sum : SatisfiesKahlerPackage (chowPiece ℝ M) d (chowDeg M hd)
      (chowSubmodClass_mem_chowPiece_one M c_base) := by
    refine satisfiesKahlerPackage_of_orthoDirectSum (chowPiece ℝ M) d ℬ dB s hdB hvanB
      (chowDeg M hd) (chowSubmodClass_mem_chowPiece_one M c_base) degB ℓB hℓB f
      ?_ ?_ ?_ ?_ ?_ ?_
    · rintro (_ | F) k x hx
      · exact chowDeletePullback_mem_chowPiece M i hx
      · exact splitGysin_mem_chowPiece F hx
    · rintro (_ | F) x
      · change chowSubmodClass M c_base * chowDeletePullback M i x =
          chowDeletePullback M i (ℓ' * x)
        rw [hℓ_eq, map_mul]
      · change chowSubmodClass M c_base * splitGysin F x =
          splitGysin F (chowSplitDivisor F ℓ' * x)
        rw [hℓ_eq, mul_splitGysin]
    · rintro (_ | F₁) (_ | F₂) hne k₁ k₂ hk x y hx hy
      · exact absurd rfl hne
      · exact chowDegFull_deletePullback_mul_splitGysin hd F₂ x y
      · change chowDegFull M hd (splitGysin F₁ x * chowDeletePullback M i y) = 0
        rw [mul_comm]
        exact chowDegFull_deletePullback_mul_splitGysin hd F₁ y x
      · exact chowDegFull_splitGysin_mul_of_ne hd (fun h ↦ hne (congrArg some h)) x y
    · rintro (_ | F) k₁ k₂ hk x y hx hy
      · change chowDegFull M hd (chowDeletePullback M i x * chowDeletePullback M i y) =
          (-1 : ℝ) ^ 0 * chowDegFull (M ＼ ({i} : Set α)) hd' (x * y)
        rw [pow_zero, one_mul, ← map_mul,
          chowDegFull_chowDeletePullback_of_not_isColoop M hd hd']
      · let _ : (M ↾ (F.carrier : Set α)).Loopless := restrictProperFlat_loopless M F.carrier
        let _ : (M ／ (F.lift : Set α)).Loopless := contractProperFlat_loopless M F.lift
        have hdL : (M ↾ (F.carrier : Set α)).rank = (M.rk (F.carrier : Set α) - 1) + 1 := by
          rw [restrictProperFlat_rank]; have := F.carrier.one_le_rk; omega
        have hdR : (M ／ (F.lift : Set α)).rank = (M.rank - M.rk (F.lift : Set α) - 1) + 1 := by
          rw [contractProperFlat_rank]; have := F.lift.rk_lt_rank; omega
        change chowDegFull M hd (splitGysin F x * splitGysin F y) =
          (-1 : ℝ) ^ 1 * tensorDegFull (chowPiece ℝ (M ↾ (F.carrier : Set α)))
            (chowPiece ℝ (M ／ (F.lift : Set α)))
            (chowDeg (M ↾ (F.carrier : Set α)) hdL) (chowDeg (M ／ (F.lift : Set α)) hdR) (x * y)
        rw [chowDegFull_splitGysin_mul_splitGysin hd F,
          tensorMulLinear_chowDegFull_eq_tensorDegFull _ _ hdL hdR, pow_one, neg_one_mul]
    · intro k _ z
      obtain ⟨x₀, xS, hx₀, hxS, hz⟩ := semiSmall_surj_of_not_isColoop hi hnc hE' k z
      refine ⟨(fun | none => x₀ | some F => xS F),
        (fun | none => ⟨fun _ ↦ hx₀, fun h ↦ absurd h (Nat.not_lt_zero k)⟩ | some F => hxS F), ?_⟩
      rw [Fintype.sum_option]
      exact hz
    · rintro (_ | F)
      · exact ih (M ＼ ({i} : Set α)) (ncard_deleteSingle_lt hi) hd' hℓ'
      · exact (splittingSummand_kahlerPackage F hc' ih).2
  exact ⟨c_base, hc_base, hKP_sum⟩

/-- **Coloop Semi-Small Step**: for `M.rank = (d' + 1) + 1` and coloop `i`, produces a weakly
submodular base class `c_base` on `M` whose `chowSubmodClass` satisfies `SatisfiesKahlerPackage`. -/
private lemma exists_base_kahlerPackage_of_isColoop {M : Matroid α} [M.Finite] [M.Loopless]
    {d' : ℕ} (hd : M.rank = (d' + 1) + 1) {i : α} (hc : M.IsColoop i)
    (hE' : (M.E \ {i}).Nonempty) (ih : ChowKahlerIH M) :
    ∃ c_base : Set α → ℝ, IsWeaklySubmodular M c_base ∧
      SatisfiesKahlerPackage (chowPiece ℝ M) (d' + 1) (chowDeg M hd)
        (chowSubmodClass_mem_chowPiece_one M c_base) := by
  classical
  let _ := Fintype.ofFinite (SplittingFlat M i)
  let _ := Fintype.ofFinite M.ProperFlat
  let _ := finiteDimensional_chowPiece (M ＼ ({i} : Set α))
  let c' : Set α → ℝ := stdSubmodFn (M ＼ ({i} : Set α))
  have hc' : IsStrictlySubmodular (M ＼ ({i} : Set α)) c' :=
    isStrictlySubmodular_stdSubmodFn (M ＼ ({i} : Set α))
  let ℓ' : ChowRing ℝ (M ＼ ({i} : Set α)) := chowSubmodClass (M ＼ ({i} : Set α)) c'
  have hℓ' : IsAmpleChowClass (M ＼ ({i} : Set α)) ℓ' := ⟨c', hc', rfl⟩
  have hd' : (M ＼ ({i} : Set α)).rank = d' + 1 := by
    have h := deleteSingle_rank_of_isColoop M hc; omega
  have hKP' := ih (M ＼ ({i} : Set α)) (ncard_deleteSingle_lt hc.mem_ground) hd' hℓ'
  obtain ⟨δ, hδ_pos, hδ_weak⟩ := exists_pos_isWeaklySubmodular_coloopPerturb hc.mem_ground hE' hc'
  let hnegβ : -bergmanBetaClass ℝ (M ＼ ({i} : Set α)) ∈ chowPiece ℝ (M ＼ ({i} : Set α)) 1 :=
    Submodule.neg_mem _ (bergmanBetaClass_mem_chowPiece_one ℝ (M ＼ ({i} : Set α)))
  obtain ⟨ε, hε_pos, hε_lt, hKP_pb⟩ := exists_pos_lt_satisfiesKahlerPackage_projBundle
    (chowPiece ℝ (M ＼ ({i} : Set α))) hnegβ d' (chowPiece_vanish _ hd') hKP' hδ_pos
  let c_base : Set α → ℝ := fun A ↦
    let _ := Classical.dec (A = M.E \ {i})
    c' (A \ {i}) + if A = M.E \ {i} then ε else 0
  have hc_base : IsWeaklySubmodular M c_base := hδ_weak ε hε_pos.le hε_lt.le
  let H : M.ProperFlat := coloopHyperplane hc hE'
  have hℓ_eq : chowSubmodClass M c_base =
      chowDeletePullback M i ℓ' + ε • chowFlatClass ℝ M H := by
    have hsplit_c : chowSubmodClass M c_base =
        chowSubmodClass M (fun A ↦ c' (A \ {i})) +
        chowSubmodClass M (fun A ↦
          let _ := Classical.dec (A = M.E \ {i})
          if A = M.E \ {i} then ε else 0) := chowSubmodClass_add M _ _
    have h1 : chowSubmodClass M (fun A ↦ c' (A \ {i})) = chowDeletePullback M i ℓ' :=
      (chowDeletePullback_chowSubmodClass M i hc'.1
        (by simpa [delete_ground] using hc'.2.1)).symm
    have h2 : chowSubmodClass M (fun A ↦
          let _ := Classical.dec (A = M.E \ {i})
          if A = M.E \ {i} then ε else 0) = ε • chowFlatClass ℝ M H := by
      rw [chowSubmodClass_def, Finset.sum_eq_single H]
      · simp [H, coe_coloopHyperplane]
      · intro G _ hne
        have hGne : (G : Set α) ≠ M.E \ {i} := fun hEq ↦
          hne (SetLike.coe_injective (by rw [hEq, coe_coloopHyperplane]))
        simp [hGne]
      · intro h; exact absurd (Finset.mem_univ H) h
    rw [hsplit_c, h1, h2]
  have hℓ_lift : chowSubmodClass M c_base =
      chowColoopLift M hc hE' (projBundleClass ℓ' ε) := by
    rw [hℓ_eq, chowColoopLift_apply]
    change chowDeletePullback M i ℓ' + ε • chowFlatClass ℝ M H =
      chowDeletePullback M i ℓ' +
        chowDeletePullback M i (algebraMap ℝ _ ε) * chowFlatClass ℝ M H
    rw [AlgHom.commutes, Algebra.smul_def]
  let B : Option (SplittingFlat M i) → Type _ := fun
    | none => ProjBundle (-bergmanBetaClass ℝ (M ＼ ({i} : Set α)))
    | some F => ChowRing ℝ (M ↾ (F.carrier : Set α)) ⊗[ℝ] ChowRing ℝ (M ／ (F.lift : Set α))
  let _ : ∀ j, CommRing (B j) := fun | none => inferInstance | some _ => inferInstance
  let _ : ∀ j, Algebra ℝ (B j) := fun | none => inferInstance | some _ => inferInstance
  let ℬ : ∀ j, ℕ → Submodule ℝ (B j) := fun
    | none => projBundlePiece (chowPiece ℝ (M ＼ ({i} : Set α))) hnegβ
    | some F => tensorPiece (chowPiece ℝ (M ↾ (F.carrier : Set α)))
        (chowPiece ℝ (M ／ (F.lift : Set α)))
  let _ : ∀ j, SetLike.GradedMonoid (ℬ j) := fun | none => inferInstance | some _ => inferInstance
  let s : Option (SplittingFlat M i) → ℕ := fun | none => 0 | some _ => 1
  let dB : Option (SplittingFlat M i) → ℕ := fun
    | none => d' + 1
    | some F => (M.rk (F.carrier : Set α) - 1) + (M.rank - M.rk (F.lift : Set α) - 1)
  have hdB : ∀ j, dB j + 2 * s j = d' + 1 := by
    rintro (_ | F)
    · simp [dB, s]
    · have h1 := F.carrier.one_le_rk
      have h2 := F.lift.rk_lt_rank
      have h3 := F.rk_lift
      dsimp only [dB, s]; omega
  have hvanB : ∀ j k, dB j < k → ℬ j k = ⊥ := by
    rintro (_ | F) k hk
    · exact projBundlePiece_eq_bot_of_gt (chowPiece ℝ (M ＼ ({i} : Set α))) hnegβ
        (chowPiece_vanish _ hd') hk
    · let _ : (M ↾ (F.carrier : Set α)).Loopless := restrictProperFlat_loopless M F.carrier
      let _ : (M ／ (F.lift : Set α)).Loopless := contractProperFlat_loopless M F.lift
      have hdL : (M ↾ (F.carrier : Set α)).rank = (M.rk (F.carrier : Set α) - 1) + 1 := by
        rw [restrictProperFlat_rank]; have := F.carrier.one_le_rk; omega
      have hdR : (M ／ (F.lift : Set α)).rank = (M.rank - M.rk (F.lift : Set α) - 1) + 1 := by
        rw [contractProperFlat_rank]; have := F.lift.rk_lt_rank; omega
      exact tensorPiece_eq_bot_of_gt (chowPiece_vanish _ hdL) (chowPiece_vanish _ hdR) hk
  let degB : ∀ j, ℬ j (dB j) →ₗ[ℝ] ℝ := fun
    | none => projBundleDeg (chowPiece ℝ (M ＼ ({i} : Set α))) hnegβ d'
        (chowDeg (M ＼ ({i} : Set α)) hd')
    | some F =>
      let _ : (M ↾ (F.carrier : Set α)).Loopless := restrictProperFlat_loopless M F.carrier
      let _ : (M ／ (F.lift : Set α)).Loopless := contractProperFlat_loopless M F.lift
      tensorDeg (chowPiece ℝ (M ↾ (F.carrier : Set α)))
        (chowPiece ℝ (M ／ (F.lift : Set α)))
        (chowDeg (M ↾ (F.carrier : Set α)) (d := M.rk (F.carrier : Set α) - 1)
          (by rw [restrictProperFlat_rank]; have := F.carrier.one_le_rk; omega))
        (chowDeg (M ／ (F.lift : Set α)) (d := M.rank - M.rk (F.lift : Set α) - 1)
          (by rw [contractProperFlat_rank]; have := F.lift.rk_lt_rank; omega))
  let ℓB : ∀ j, B j := fun
    | none => projBundleClass ℓ' ε
    | some F => chowSplitDivisor F ℓ'
  have hℓB : ∀ j, ℓB j ∈ ℬ j 1 := by
    rintro (_ | F)
    · exact projBundleClass_mem_one (chowPiece ℝ (M ＼ ({i} : Set α))) hnegβ
        hℓ'.mem_chowPiece_one ε
    · exact (splittingSummand_kahlerPackage F hc' ih).1
  let f : ∀ j, B j →ₗ[ℝ] ChowRing ℝ M := fun
    | none => (chowColoopLift M hc hE').toLinearMap
    | some F => splitGysin F
  have hKP_sum : SatisfiesKahlerPackage (chowPiece ℝ M) (d' + 1) (chowDeg M hd)
      (chowSubmodClass_mem_chowPiece_one M c_base) := by
    refine satisfiesKahlerPackage_of_orthoDirectSum (chowPiece ℝ M) (d' + 1) ℬ dB s hdB hvanB
      (chowDeg M hd) (chowSubmodClass_mem_chowPiece_one M c_base) degB ℓB hℓB f
      ?_ ?_ ?_ ?_ ?_ ?_
    · rintro (_ | F) k x hx
      · exact chowColoopLift_mem_chowPiece M hc hE' hx
      · exact splitGysin_mem_chowPiece F hx
    · rintro (_ | F) x
      · change chowSubmodClass M c_base * chowColoopLift M hc hE' x =
          chowColoopLift M hc hE' (projBundleClass ℓ' ε * x)
        rw [hℓ_lift, map_mul]
      · change chowSubmodClass M c_base * splitGysin F x =
          splitGysin F (chowSplitDivisor F ℓ' * x)
        rw [hℓ_eq, add_mul, smul_mul_assoc, coloopHyperplane_mul_splitGysin hc hE' F x,
          smul_zero, add_zero, mul_splitGysin]
    · rintro (_ | F₁) (_ | F₂) hne k₁ k₂ hk x y hx hy
      · exact absurd rfl hne
      · change chowDegFull M hd (chowColoopLift M hc hE' x * splitGysin F₂ y) = 0
        rw [chowColoopLift_apply, add_mul, mul_assoc,
          coloopHyperplane_mul_splitGysin hc hE' F₂ y, mul_zero, add_zero]
        exact chowDegFull_deletePullback_mul_splitGysin hd F₂ x.fst y
      · change chowDegFull M hd (splitGysin F₁ x * chowColoopLift M hc hE' y) = 0
        rw [mul_comm, chowColoopLift_apply, add_mul, mul_assoc,
          coloopHyperplane_mul_splitGysin hc hE' F₁ x, mul_zero, add_zero]
        exact chowDegFull_deletePullback_mul_splitGysin hd F₁ y.fst x
      · exact chowDegFull_splitGysin_mul_of_ne hd (fun h ↦ hne (congrArg some h)) x y
    · rintro (_ | F) k₁ k₂ hk x y hx hy
      · change chowDegFull M hd (chowColoopLift M hc hE' x * chowColoopLift M hc hE' y) =
          (-1 : ℝ) ^ 0 * chowDegFull (M ＼ ({i} : Set α)) hd' (x * y).snd
        rw [pow_zero, one_mul, ← map_mul, chowDegFull_chowColoopLift M hc hE' hd hd']
      · let _ : (M ↾ (F.carrier : Set α)).Loopless := restrictProperFlat_loopless M F.carrier
        let _ : (M ／ (F.lift : Set α)).Loopless := contractProperFlat_loopless M F.lift
        have hdL : (M ↾ (F.carrier : Set α)).rank = (M.rk (F.carrier : Set α) - 1) + 1 := by
          rw [restrictProperFlat_rank]; have := F.carrier.one_le_rk; omega
        have hdR : (M ／ (F.lift : Set α)).rank = (M.rank - M.rk (F.lift : Set α) - 1) + 1 := by
          rw [contractProperFlat_rank]; have := F.lift.rk_lt_rank; omega
        change chowDegFull M hd (splitGysin F x * splitGysin F y) =
          (-1 : ℝ) ^ 1 * tensorDegFull (chowPiece ℝ (M ↾ (F.carrier : Set α)))
            (chowPiece ℝ (M ／ (F.lift : Set α)))
            (chowDeg (M ↾ (F.carrier : Set α)) hdL) (chowDeg (M ／ (F.lift : Set α)) hdR) (x * y)
        rw [chowDegFull_splitGysin_mul_splitGysin hd F,
          tensorMulLinear_chowDegFull_eq_tensorDegFull _ _ hdL hdR, pow_one, neg_one_mul]
    · intro k _ z
      obtain ⟨x₀, xS, hx₀, hxS, hz⟩ := semiSmall_surj_of_isColoop hc hE' k z
      refine ⟨(fun | none => x₀ | some F => xS F),
        (fun | none => ⟨fun _ ↦ hx₀, fun h ↦ absurd h (Nat.not_lt_zero k)⟩ | some F => hxS F), ?_⟩
      rw [Fintype.sum_option]
      exact hz
    · rintro (_ | F)
      · exact hKP_pb
      · exact (splittingSummand_kahlerPackage F hc' ih).2
  exact ⟨c_base, hc_base, hKP_sum⟩

/-- **Hard Lefschetz for Every Ample Class**: given Poincaré duality on `M` and the induction
hypothesis `ih` on all proper minors, Hard Lefschetz holds at every ample class `ℓ` on `M`. -/
private lemma satisfiesHardLefschetz_of_ih {M : Matroid α} [M.Finite] [M.Loopless]
    {d : ℕ} (hd : M.rank = d + 1)
    (hPD : SatisfiesPoincareDuality (chowPiece ℝ M) d (chowDeg M hd))
    (ih : ChowKahlerIH M) {ℓ : ChowRing ℝ M} (hℓ : IsAmpleChowClass M ℓ) :
    SatisfiesHardLefschetz (chowPiece ℝ M) d hℓ.mem_chowPiece_one := by
  classical
  let _ := Fintype.ofFinite M.ProperFlat
  let _ := finiteDimensional_chowPiece M
  obtain ⟨c, hc, rfl⟩ := hℓ
  obtain ⟨coeff, hcoeff_pos, hℓ_exp⟩ := exists_pos_expansion_of_isStrictlySubmodular M hc
  dsimp only at hℓ_exp
  intro k hk
  have hfin := finrank_eq_finrank_sub_of_satisfiesPoincareDuality
    (chowPiece ℝ M) d hPD k (by omega)
  suffices hinj : Function.Injective
      (lefschetzMap (chowPiece ℝ M) d (chowSubmodClass_mem_chowPiece_one M c) k hk) from
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hinj⟩
  rw [injective_iff_map_eq_zero]
  intro x hx0
  have hx_mul : chowSubmodClass M c ^ (d - 2 * k) * x.1 = 0 := by
    have h := congrArg Subtype.val hx0
    simpa [coe_lefschetzMap_apply] using h
  by_cases h2k : 2 * k = d
  · apply Subtype.ext
    simpa [show d - 2 * k = 0 by omega] using hx_mul
  have hlt : 2 * k < d := by omega
  have hd1 : 1 ≤ d := by omega
  have hG_KP : ∀ G : M.ProperFlat,
      let _ : (M ↾ (G : Set α)).Loopless := restrictProperFlat_loopless M G
      let _ : (M ／ (G : Set α)).Loopless := contractProperFlat_loopless M G
      let dL := M.rk (G : Set α) - 1
      let dR := M.rank - M.rk (G : Set α) - 1
      let hdL : (M ↾ (G : Set α)).rank = dL + 1 := by
        rw [restrictProperFlat_rank]; have := G.one_le_rk; omega
      let hdR : (M ／ (G : Set α)).rank = dR + 1 := by
        rw [contractProperFlat_rank]; have := G.rk_lt_rank; omega
      ∃ hmem : chowDivisorMap G (chowSubmodClass M c) ∈
          tensorPiece (chowPiece ℝ (M ↾ (G : Set α))) (chowPiece ℝ (M ／ (G : Set α))) 1,
        SatisfiesKahlerPackage
          (tensorPiece (chowPiece ℝ (M ↾ (G : Set α))) (chowPiece ℝ (M ／ (G : Set α))))
          (dL + dR)
          (tensorDeg (chowPiece ℝ (M ↾ (G : Set α))) (chowPiece ℝ (M ／ (G : Set α)))
            (chowDeg (M ↾ (G : Set α)) hdL) (chowDeg (M ／ (G : Set α)) hdR)) hmem := by
    intro G
    let _ : (M ↾ (G : Set α)).Loopless := restrictProperFlat_loopless M G
    let _ : (M ／ (G : Set α)).Loopless := contractProperFlat_loopless M G
    let _ := finiteDimensional_chowPiece (M ↾ (G : Set α))
    let _ := finiteDimensional_chowPiece (M ／ (G : Set α))
    have hdL : (M ↾ (G : Set α)).rank = (M.rk (G : Set α) - 1) + 1 := by
      rw [restrictProperFlat_rank]; have := G.one_le_rk; omega
    have hdR : (M ／ (G : Set α)).rank = (M.rank - M.rk (G : Set α) - 1) + 1 := by
      rw [contractProperFlat_rank]; have := G.rk_lt_rank; omega
    obtain ⟨cL, cR, hcL, hcR, hdiv⟩ := chowDivisorMap_chowSubmodClass G hc
    have hKPL := ih (M ↾ (G : Set α)) (ncard_restrictProperFlat_lt G) hdL ⟨cL, hcL, rfl⟩
    have hKPR := ih (M ／ (G : Set α)) (ncard_contractProperFlat_lt G) hdR ⟨cR, hcR, rfl⟩
    have hKP := hKPL.tensorProduct (chowPiece_vanish _ hdL) (chowPiece_vanish _ hdR) hKPR
    have hmem : chowDivisorMap G (chowSubmodClass M c) ∈
        tensorPiece (chowPiece ℝ (M ↾ (G : Set α))) (chowPiece ℝ (M ／ (G : Set α))) 1 := by
      rw [hdiv]
      exact tensorClass_mem_one (chowSubmodClass_mem_chowPiece_one _ cL)
        (chowSubmodClass_mem_chowPiece_one _ cR)
    refine ⟨hmem, satisfiesKahlerPackage_of_eq hdiv.symm hKP⟩
  by_cases hk0 : k = 0
  · subst hk0
    have hpow_pos : 0 < chowDegFull M hd (chowSubmodClass M c ^ d) := by
      have hsplit_pow : chowSubmodClass M c ^ d =
          ∑ G : M.ProperFlat, coeff G •
            (chowSubmodClass M c ^ (d - 1) * chowFlatClass ℝ M G) := by
        calc chowSubmodClass M c ^ d
            = chowSubmodClass M c ^ (d - 1) * chowSubmodClass M c := by
                rw [← pow_succ, show d - 1 + 1 = d by omega]
          _ = chowSubmodClass M c ^ (d - 1) *
                ∑ G : M.ProperFlat, coeff G • chowFlatClass ℝ M G := by
                rw [hℓ_exp]
          _ = ∑ G : M.ProperFlat, coeff G •
                (chowSubmodClass M c ^ (d - 1) * chowFlatClass ℝ M G) := by
                rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun G _ ↦ by rw [mul_smul_comm]
      rw [hsplit_pow, map_sum]
      obtain ⟨G₀⟩ := exists_properFlat_of_two_le_rank (M := M) (by omega)
      refine Finset.sum_pos (fun G _ ↦ ?_) ⟨G₀, Finset.mem_univ G₀⟩
      rw [map_smul, smul_eq_mul]
      refine mul_pos (hcoeff_pos G) ?_
      let _ : (M ↾ (G : Set α)).Loopless := restrictProperFlat_loopless M G
      let _ : (M ／ (G : Set α)).Loopless := contractProperFlat_loopless M G
      have hdL : (M ↾ (G : Set α)).rank = (M.rk (G : Set α) - 1) + 1 := by
        rw [restrictProperFlat_rank]; have := G.one_le_rk; omega
      have hdR : (M ／ (G : Set α)).rank = (M.rank - M.rk (G : Set α) - 1) + 1 := by
        rw [contractProperFlat_rank]; have := G.rk_lt_rank; omega
      have hdLR : (M.rk (G : Set α) - 1) + (M.rank - M.rk (G : Set α) - 1) = d - 1 := by
        have := G.one_le_rk; have := G.rk_lt_rank; omega
      rw [chowDegFull_mul_chowFlatClass M hd G,
        tensorMulLinear_chowDegFull_eq_tensorDegFull _ _ hdL hdR, map_pow]
      obtain ⟨hmem, hKP⟩ := hG_KP G
      have hvan := tensorPiece_eq_bot_of_gt (chowPiece_vanish _ hdL) (chowPiece_vanish _ hdR)
        (k := (M.rk (G : Set α) - 1) + (M.rank - M.rk (G : Set α) - 1) + 1) (by omega)
      have hpos := deg_pow_pos_of_satisfiesHodgeRiemann
        (tensorPiece (chowPiece ℝ (M ↾ (G : Set α))) (chowPiece ℝ (M ／ (G : Set α))))
        ((M.rk (G : Set α) - 1) + (M.rank - M.rk (G : Set α) - 1))
        hvan (one_ne_zero_tensor_chowRing _ _) hKP.2.2
      rw [← hdLR]
      exact hpos
    obtain ⟨r, rfl⟩ := (chowPieceZeroLinearEquiv ℝ M).surjective x
    have hr0 : r * chowDegFull M hd (chowSubmodClass M c ^ d) = 0 := by
      have h := congrArg (chowDegFull M hd) hx_mul
      simp only [Nat.mul_zero, Nat.sub_zero, coe_chowPieceZeroLinearEquiv_apply,
        Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, map_smul, smul_eq_mul,
        map_zero] at h
      exact h
    have hr : r = 0 := (mul_eq_zero.mp hr0).resolve_right hpow_pos.ne'
    rw [hr, map_zero]
  · have hdiv_zero : ∀ G : M.ProperFlat, chowDivisorMap G x.1 = 0 := by
      have hterm_nonneg : ∀ G : M.ProperFlat,
          0 ≤ coeff G * ((-1 : ℝ) ^ k *
            chowDegFull M hd (chowSubmodClass M c ^ (d - 1 - 2 * k) *
              (x.1 * x.1) * chowFlatClass ℝ M G)) := fun G ↦ by
        let _ : (M ↾ (G : Set α)).Loopless := restrictProperFlat_loopless M G
        let _ : (M ／ (G : Set α)).Loopless := contractProperFlat_loopless M G
        have hdL : (M ↾ (G : Set α)).rank = (M.rk (G : Set α) - 1) + 1 := by
          rw [restrictProperFlat_rank]; have := G.one_le_rk; omega
        have hdR : (M ／ (G : Set α)).rank = (M.rank - M.rk (G : Set α) - 1) + 1 := by
          rw [contractProperFlat_rank]; have := G.rk_lt_rank; omega
        have hdLR : (M.rk (G : Set α) - 1) + (M.rank - M.rk (G : Set α) - 1) = d - 1 := by
          have := G.one_le_rk; have := G.rk_lt_rank; omega
        obtain ⟨hmem, hKP⟩ := hG_KP G
        let xG : tensorPiece (chowPiece ℝ (M ↾ (G : Set α)))
            (chowPiece ℝ (M ／ (G : Set α))) k :=
          ⟨chowDivisorMap G x.1, chowDivisorMap_mem_tensorPiece G x.2⟩
        have hxG_prim : xG ∈ kahlerPrimitive
            (tensorPiece (chowPiece ℝ (M ↾ (G : Set α))) (chowPiece ℝ (M ／ (G : Set α))))
            ((M.rk (G : Set α) - 1) + (M.rank - M.rk (G : Set α) - 1))
            (chowDivisorMap G (chowSubmodClass M c)) k := by
          rw [kahlerPrimitive_def, LinearMap.mem_ker, LinearMap.comp_apply,
            LinearMap.mulLeft_apply, Submodule.coe_subtype, hdLR,
            show d - 1 - 2 * k + 1 = d - 2 * k by omega, ← map_pow, ← map_mul, hx_mul, map_zero]
        have hval : chowDegFull M hd (chowSubmodClass M c ^ (d - 1 - 2 * k) *
            (x.1 * x.1) * chowFlatClass ℝ M G) =
            lefschetzBilin
              (tensorPiece (chowPiece ℝ (M ↾ (G : Set α))) (chowPiece ℝ (M ／ (G : Set α))))
              ((M.rk (G : Set α) - 1) + (M.rank - M.rk (G : Set α) - 1))
              (tensorDeg (chowPiece ℝ (M ↾ (G : Set α))) (chowPiece ℝ (M ／ (G : Set α)))
                (chowDeg (M ↾ (G : Set α)) hdL) (chowDeg (M ／ (G : Set α)) hdR))
              hmem k (by omega) xG xG := by
          rw [chowDegFull_mul_chowFlatClass M hd G,
            tensorMulLinear_chowDegFull_eq_tensorDegFull _ _ hdL hdR,
            map_mul (chowDivisorMap G), map_pow (chowDivisorMap G),
            map_mul (chowDivisorMap G), lefschetzBilin_apply]
          rw [← hdLR]
          rfl
        rw [hval]
        refine mul_nonneg (hcoeff_pos G).le ?_
        by_cases hxG0 : xG = 0
        · simp [hxG0]
        · exact (hKP.2.2 k (by omega) xG hxG_prim hxG0).le
      have hsum_zero : ∑ G : M.ProperFlat, coeff G * ((-1 : ℝ) ^ k *
          chowDegFull M hd (chowSubmodClass M c ^ (d - 1 - 2 * k) *
            (x.1 * x.1) * chowFlatClass ℝ M G)) = 0 := by
        have heq : ∑ G : M.ProperFlat, coeff G * ((-1 : ℝ) ^ k *
            chowDegFull M hd (chowSubmodClass M c ^ (d - 1 - 2 * k) *
              (x.1 * x.1) * chowFlatClass ℝ M G)) =
            (-1 : ℝ) ^ k * chowDegFull M hd
              ((chowSubmodClass M c ^ (d - 2 * k) * x.1) * x.1) := by
          rw [show d - 2 * k = (d - 1 - 2 * k) + 1 by omega, pow_succ,
            show chowSubmodClass M c ^ (d - 1 - 2 * k) * chowSubmodClass M c * x.1 * x.1 =
              chowSubmodClass M c ^ (d - 1 - 2 * k) * (x.1 * x.1) * chowSubmodClass M c by ring,
            hℓ_exp, Finset.mul_sum, map_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun G _ ↦ ?_
          rw [mul_smul_comm, map_smul, smul_eq_mul]
          ring
        rw [heq, hx_mul, zero_mul, map_zero, mul_zero]
      intro G
      have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg (fun F _ ↦ hterm_nonneg F)).mp
        hsum_zero G (Finset.mem_univ G)
      have hbil0 : (-1 : ℝ) ^ k * chowDegFull M hd (chowSubmodClass M c ^ (d - 1 - 2 * k) *
          (x.1 * x.1) * chowFlatClass ℝ M G) = 0 :=
        (mul_eq_zero.mp hterm0).resolve_left (hcoeff_pos G).ne'
      let _ : (M ↾ (G : Set α)).Loopless := restrictProperFlat_loopless M G
      let _ : (M ／ (G : Set α)).Loopless := contractProperFlat_loopless M G
      have hdL : (M ↾ (G : Set α)).rank = (M.rk (G : Set α) - 1) + 1 := by
        rw [restrictProperFlat_rank]; have := G.one_le_rk; omega
      have hdR : (M ／ (G : Set α)).rank = (M.rank - M.rk (G : Set α) - 1) + 1 := by
        rw [contractProperFlat_rank]; have := G.rk_lt_rank; omega
      have hdLR : (M.rk (G : Set α) - 1) + (M.rank - M.rk (G : Set α) - 1) = d - 1 := by
        have := G.one_le_rk; have := G.rk_lt_rank; omega
      obtain ⟨hmem, hKP⟩ := hG_KP G
      let xG : tensorPiece (chowPiece ℝ (M ↾ (G : Set α)))
          (chowPiece ℝ (M ／ (G : Set α))) k :=
        ⟨chowDivisorMap G x.1, chowDivisorMap_mem_tensorPiece G x.2⟩
      have hxG_prim : xG ∈ kahlerPrimitive
          (tensorPiece (chowPiece ℝ (M ↾ (G : Set α))) (chowPiece ℝ (M ／ (G : Set α))))
          ((M.rk (G : Set α) - 1) + (M.rank - M.rk (G : Set α) - 1))
          (chowDivisorMap G (chowSubmodClass M c)) k := by
        rw [kahlerPrimitive_def, LinearMap.mem_ker, LinearMap.comp_apply,
          LinearMap.mulLeft_apply, Submodule.coe_subtype, hdLR,
          show d - 1 - 2 * k + 1 = d - 2 * k by omega, ← map_pow, ← map_mul, hx_mul, map_zero]
      by_contra hne
      have hxG_ne : xG ≠ 0 := fun h ↦ hne (congrArg Subtype.val h)
      have hpos := hKP.2.2 k (by omega) xG hxG_prim hxG_ne
      have hval : chowDegFull M hd (chowSubmodClass M c ^ (d - 1 - 2 * k) *
          (x.1 * x.1) * chowFlatClass ℝ M G) =
          lefschetzBilin
            (tensorPiece (chowPiece ℝ (M ↾ (G : Set α))) (chowPiece ℝ (M ／ (G : Set α))))
            ((M.rk (G : Set α) - 1) + (M.rank - M.rk (G : Set α) - 1))
            (tensorDeg (chowPiece ℝ (M ↾ (G : Set α))) (chowPiece ℝ (M ／ (G : Set α)))
              (chowDeg (M ↾ (G : Set α)) hdL) (chowDeg (M ／ (G : Set α)) hdR))
            hmem k (by omega) xG xG := by
        rw [chowDegFull_mul_chowFlatClass M hd G,
          tensorMulLinear_chowDegFull_eq_tensorDegFull _ _ hdL hdR,
          map_mul (chowDivisorMap G), map_pow (chowDivisorMap G),
          map_mul (chowDivisorMap G), lefschetzBilin_apply]
        rw [← hdLR]
        rfl
      rw [hval] at hbil0
      linarith
    have hx_flat : ∀ G : M.ProperFlat, x.1 * chowFlatClass ℝ M G = 0 := fun G ↦ by
      rw [← chowGysinMap_one_tmul_one G, mul_chowGysinMap, hdiv_zero G, zero_mul, map_zero]
    have hx_ann : ∀ u ∈ chowPiece ℝ M (d - k), x.1 * u = 0 := fun u hu ↦ by
      rw [chowPiece_eq_span_flagMonomials] at hu
      refine Submodule.span_induction (p := fun w _ ↦ x.1 * w = 0) ?_ (mul_zero _)
        (fun _ _ _ _ ha hb ↦ by rw [mul_add, ha, hb, add_zero])
        (fun r _ _ ha ↦ by rw [mul_smul_comm, ha, smul_zero]) hu
      rintro _ ⟨s, _, hcard, rfl⟩
      have hsne : s.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨G, hGs⟩ := hsne
      rw [chowFlagMonomial_def, ← Finset.mul_prod_erase s _ hGs]
      calc x.1 * (chowFlatClass ℝ M G * ∏ F ∈ s.erase G, chowFlatClass ℝ M F)
          = (x.1 * chowFlatClass ℝ M G) * ∏ F ∈ s.erase G, chowFlatClass ℝ M F := by ring
        _ = 0 := by rw [hx_flat G, zero_mul]
    refine (hPD k (by omega)).1 ?_
    ext y
    rw [poincarePairing_apply, map_zero, LinearMap.zero_apply]
    change chowDegFull M hd (x.1 * y.1) = 0
    rw [hx_ann y.1 y.2, map_zero]

/-- **Adiprasito–Huh–Katz Kähler Package at Every Ample Class**: for every finite loopless matroid
`M` of rank `d + 1` and every ample (strictly submodular) class `ℓ`, `ChowRing ℝ M` satisfies
Poincaré duality, Hard Lefschetz, and the Hodge–Riemann relations with respect to `chowDeg M hd`
and `ℓ`. -/
theorem satisfiesKahlerPackage_of_isAmpleChowClass {M : Matroid α} [M.Finite] [M.Loopless]
    {d : ℕ} (hd : M.rank = d + 1) {ℓ : ChowRing ℝ M} (hℓ : IsAmpleChowClass M ℓ) :
    SatisfiesKahlerPackage (chowPiece ℝ M) d (chowDeg M hd) hℓ.mem_chowPiece_one := by
  suffices hmain : ∀ n : ℕ, ∀ (N : Matroid α) [N.Finite] [N.Loopless], N.E.ncard ≤ n →
      ∀ {dN : ℕ} (hdN : N.rank = dN + 1) {ℓN : ChowRing ℝ N} (hℓN : IsAmpleChowClass N ℓN),
        SatisfiesKahlerPackage (chowPiece ℝ N) dN (chowDeg N hdN) hℓN.mem_chowPiece_one from
    hmain M.E.ncard M le_rfl hd hℓ
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih_nat =>
    intro N _ _ hn dN hdN ℓN hℓN
    cases dN with
    | zero => exact satisfiesKahlerPackage_rank_one N hdN hℓN.mem_chowPiece_one
    | succ d' =>
      have ih : ChowKahlerIH N := fun K _ _ hlt ↦
        ih_nat K.E.ncard (lt_of_lt_of_le hlt hn) K le_rfl
      have hEne : N.E.Nonempty := by
        by_contra h
        rw [Set.not_nonempty_iff_eq_empty] at h
        have hr0 : N.rank = 0 := by rw [← N.rk_ground, h, N.rk_empty]
        omega
      obtain ⟨i, hi⟩ := hEne
      have hE' : (N.E \ {i}).Nonempty := by
        by_contra h
        rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at h
        have hr1 : N.rank ≤ 1 := by
          rw [← N.rk_ground]
          exact (N.rk_mono h).trans ((N.rk_le_ncard (Set.finite_singleton i)).trans (by simp))
        omega
      obtain ⟨c_base, hc_base, hKP_base⟩ :
          ∃ c_base : Set α → ℝ, IsWeaklySubmodular N c_base ∧
            SatisfiesKahlerPackage (chowPiece ℝ N) (d' + 1) (chowDeg N hdN)
              (chowSubmodClass_mem_chowPiece_one N c_base) := by
        by_cases hc : N.IsColoop i
        · exact exists_base_kahlerPackage_of_isColoop hdN hc hE' ih
        · exact exists_base_kahlerPackage_of_not_isColoop hdN hi hc hE' ih
      have hPD : SatisfiesPoincareDuality (chowPiece ℝ N) (d' + 1) (chowDeg N hdN) := hKP_base.1
      have hHL : SatisfiesHardLefschetz (chowPiece ℝ N) (d' + 1) hℓN.mem_chowPiece_one :=
        satisfiesHardLefschetz_of_ih hdN hPD ih hℓN
      obtain ⟨c, hc, hℓN_eq⟩ := hℓN
      let _ := finiteDimensional_chowPiece N
      have hHR : SatisfiesHodgeRiemann (chowPiece ℝ N) (d' + 1) (chowDeg N hdN)
          (chowSubmodClass_mem_chowPiece_one N c) := by
        refine satisfiesHodgeRiemann_of_line_homotopy (chowPiece ℝ N) (d' + 1)
          (chowPiece_vanish N hdN (d' + 2) (by omega)) hPD
          (chowSubmodClass_mem_chowPiece_one N c_base) (chowSubmodClass_mem_chowPiece_one N c)
          ?_ hKP_base.2.2
        intro t ht
        rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
        · exact satisfiesHardLefschetz_of_eq (by simp) hKP_base.2.1
        · let ct : Set α → ℝ := fun A ↦ (1 - t) * c_base A + t * c A
          have hct : IsStrictlySubmodular N ct :=
            (hc_base.smul (by linarith [ht.2])).add_strict (hc.smul ht_pos)
          have hct_eq : chowSubmodClass N ct =
              (1 - t) • chowSubmodClass N c_base + t • chowSubmodClass N c := by
            rw [← chowSubmodClass_smul, ← chowSubmodClass_smul, ← chowSubmodClass_add]
          have hHLt := satisfiesHardLefschetz_of_ih hdN hPD ih ⟨ct, hct, rfl⟩
          exact satisfiesHardLefschetz_of_eq hct_eq hHLt
      exact ⟨hPD, hHL, satisfiesHodgeRiemann_of_eq hℓN_eq.symm hHR⟩

end SemiSmallInduction

end Matroid
