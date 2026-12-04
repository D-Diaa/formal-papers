module

public import PaperLib.GroupTheory.AsymptoticRigidity.TreeSimplicity
public import PaperLib.Dynamics.Homogeneous.Mautner

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# Howe–Moore Property for `AltTreeGroup`

This module establishes the **Howe–Moore property** (`AltTreeGroup.hasHoweMooreProperty`) for the
locally compact universal tree-automorphism group `AltTreeGroup X` with `3 ≤ Fintype.card X`:
every strongly continuous unitary representation of `AltTreeGroup X` on a complex Hilbert space
(in any universe `u`) with trivial invariant subspace has `C₀` matrix coefficients.

The proof proceeds via:
1. Powers of a generator and the hyperbolic shift `hypShift x₀`.
2. Cartan (`KAK`) decomposition (`exists_cartan_decomp`) and compact exhaustion.
3. Horospherical inclusions and `mautnerSubgroup (hypShift x₀) = ⊤`.
4. Piecewise branch restriction `branchRestrict`.
5. Geodesic-horospherical approximation and `U⁻(a)`-invariance propagation.
6. Universe-polymorphic Hilbert weak sequential compactness and the Howe–Moore theorem.

## Main declarations
- `Group.BurgerMozes.AltTreeGroup.hypShift`
- `Group.BurgerMozes.AltTreeGroup.exists_cartan_decomp`
- `Group.BurgerMozes.AltTreeGroup.mautnerSubgroup_hypShift_eq_top`
- `Group.BurgerMozes.AltTreeGroup.branchRestrict`
- `Group.BurgerMozes.AltTreeGroup.hasHoweMooreProperty`
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace NNReal

namespace Group.BurgerMozes
namespace AltTreeGroup

/-! ### 1. Powers of a Generator and Hyperbolic Translation -/

section FreeGroupPow

variable {X : Type*}

lemma toWord_of_pow [DecidableEq X] (x₀ : X) (n : ℕ) :
    ((FreeGroup.of x₀ : FreeGroup X) ^ n).toWord = List.replicate n (x₀, true) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', show (FreeGroup.of x₀ : FreeGroup X) = signedGen (x₀, true) from rfl]
    have h := toWord_signedGen_mul (x₀, true) ((FreeGroup.of x₀ : FreeGroup X) ^ k)
    rw [ih] at h
    cases k with
    | zero => simp
    | succ m =>
      have hne : (x₀, true) ≠ (x₀, !true) := by simp
      simpa [List.replicate_succ, hne] using h

lemma norm_of_pow [DecidableEq X] (x₀ : X) (n : ℕ) :
    FreeGroup.norm ((FreeGroup.of x₀ : FreeGroup X) ^ n) = n := by
  rw [FreeGroup.norm, toWord_of_pow, List.length_replicate]

lemma norm_of_zpow [DecidableEq X] (x₀ : X) (k : ℤ) :
    FreeGroup.norm ((FreeGroup.of x₀ : FreeGroup X) ^ k) = k.natAbs := by
  cases k with
  | ofNat n =>
    exact norm_of_pow x₀ n
  | negSucc n =>
    rw [zpow_negSucc, FreeGroup.norm_inv_eq, norm_of_pow]
    rfl

lemma wordDist_of_zpow [DecidableEq X] (x₀ : X) (k m : ℤ) :
    wordDist ((FreeGroup.of x₀ : FreeGroup X) ^ k) ((FreeGroup.of x₀ : FreeGroup X) ^ m) =
      (m - k).natAbs := by
  rw [wordDist, ← zpow_neg, ← zpow_add, add_comm (-k) m, ← sub_eq_add_neg, norm_of_zpow]

lemma adj_of_zpow (x₀ : X) (k : ℤ) :
    (freeCayleyTree X).Adj ((FreeGroup.of x₀ : FreeGroup X) ^ k)
      ((FreeGroup.of x₀ : FreeGroup X) ^ (k + 1)) := by
  classical
  rw [← wordDist_eq_one_iff_adj, wordDist_of_zpow]
  have : k + 1 - k = 1 := by omega
  rw [this]; rfl

lemma parent_of_pow_succ [DecidableEq X] (x₀ : X) (n : ℕ) :
    parent ((FreeGroup.of x₀ : FreeGroup X) ^ (n + 1)) = (FreeGroup.of x₀ : FreeGroup X) ^ n := by
  have hadj : (freeCayleyTree X).Adj ((FreeGroup.of x₀ : FreeGroup X) ^ (n + 1))
      ((FreeGroup.of x₀ : FreeGroup X) ^ n) := by
    have h := (adj_of_zpow x₀ (n : ℤ)).symm
    have h1 : (FreeGroup.of x₀ : FreeGroup X) ^ ((n : ℤ) + 1) =
        (FreeGroup.of x₀ : FreeGroup X) ^ (n + 1) := by
      rw [← zpow_natCast, Nat.cast_add, Nat.cast_one]
    rwa [h1, zpow_natCast] at h
  have hlt : FreeGroup.norm ((FreeGroup.of x₀ : FreeGroup X) ^ n) <
      FreeGroup.norm ((FreeGroup.of x₀ : FreeGroup X) ^ (n + 1)) := by
    rw [norm_of_pow, norm_of_pow]; omega
  exact (parent_unique hadj hlt).symm

lemma parent_of_inv_pow_succ [DecidableEq X] (x₀ : X) (n : ℕ) :
    parent ((FreeGroup.of x₀ : FreeGroup X)⁻¹ ^ (n + 1)) =
      (FreeGroup.of x₀ : FreeGroup X)⁻¹ ^ n := by
  have hadj : (freeCayleyTree X).Adj ((FreeGroup.of x₀ : FreeGroup X)⁻¹ ^ (n + 1))
      ((FreeGroup.of x₀ : FreeGroup X)⁻¹ ^ n) := by
    have h := adj_of_zpow x₀ (-(n + 1 : ℤ))
    have heq1 : (FreeGroup.of x₀ : FreeGroup X) ^ (-(n + 1 : ℤ)) =
        (FreeGroup.of x₀ : FreeGroup X)⁻¹ ^ (n + 1) := by
      rw [zpow_neg, inv_pow]; norm_cast
    have heq2 : (FreeGroup.of x₀ : FreeGroup X) ^ (-(n + 1 : ℤ) + 1) =
        (FreeGroup.of x₀ : FreeGroup X)⁻¹ ^ n := by
      rw [show -(n + 1 : ℤ) + 1 = -(n : ℤ) by omega, zpow_neg, inv_pow]; norm_cast
    rwa [heq1, heq2] at h
  have hlt : FreeGroup.norm ((FreeGroup.of x₀ : FreeGroup X)⁻¹ ^ n) <
      FreeGroup.norm ((FreeGroup.of x₀ : FreeGroup X)⁻¹ ^ (n + 1)) := by
    rw [inv_pow, FreeGroup.norm_inv_eq, norm_of_pow,
      inv_pow, FreeGroup.norm_inv_eq, norm_of_pow]
    omega
  exact (parent_unique hadj hlt).symm

lemma norm_ge_of_inBranch_of_pow [DecidableEq X] (x₀ : X) (n : ℕ) {z : FreeGroup X}
    (hz : inBranch ((FreeGroup.of x₀ : FreeGroup X) ^ n)
      ((FreeGroup.of x₀ : FreeGroup X) ^ (n + 1)) z) :
    n + 1 ≤ FreeGroup.norm z := by
  have hne : (FreeGroup.of x₀ : FreeGroup X) ^ (n + 1) ≠ 1 := by
    intro h
    have := congrArg FreeGroup.norm h
    rw [norm_of_pow, FreeGroup.norm_one] at this
    omega
  rw [← parent_of_pow_succ x₀ n] at hz
  have h := inBranch_parent_imp_norm_ge hne hz
  rwa [norm_of_pow] at h

lemma norm_ge_of_inBranch_of_inv_pow [DecidableEq X] (x₀ : X) (n : ℕ) {z : FreeGroup X}
    (hz : inBranch ((FreeGroup.of x₀ : FreeGroup X)⁻¹ ^ n)
      ((FreeGroup.of x₀ : FreeGroup X)⁻¹ ^ (n + 1)) z) :
    n + 1 ≤ FreeGroup.norm z := by
  have hne : (FreeGroup.of x₀ : FreeGroup X)⁻¹ ^ (n + 1) ≠ 1 := by
    intro h
    have := congrArg FreeGroup.norm h
    rw [inv_pow, FreeGroup.norm_inv_eq, norm_of_pow, FreeGroup.norm_one] at this
    omega
  rw [← parent_of_inv_pow_succ x₀ n] at hz
  have h := inBranch_parent_imp_norm_ge hne hz
  rwa [inv_pow, FreeGroup.norm_inv_eq, norm_of_pow] at h

lemma freeGroupParity_of_mul_self (x₀ : X) :
    freeGroupParity X ((FreeGroup.of x₀ : FreeGroup X) * FreeGroup.of x₀) = 1 := by
  rw [map_mul, freeGroupParity_of]
  decide

lemma freeGroupParity_of_pow_two_mul (x₀ : X) (m : ℕ) :
    freeGroupParity X ((FreeGroup.of x₀ : FreeGroup X) ^ (2 * m)) = 1 := by
  rw [pow_mul, map_pow, sq, freeGroupParity_of_mul_self, one_pow]

end FreeGroupPow

section HyperbolicShift

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The hyperbolic translation `a(v) = x₀² * v` in `AltTreeGroup X`. -/
def hypShift (x₀ : X) : AltTreeGroup X :=
  evenTrans ((FreeGroup.of x₀ : FreeGroup X) * FreeGroup.of x₀) (freeGroupParity_of_mul_self x₀)

@[simp] lemma hypShift_apply (x₀ : X) (v : FreeGroup X) :
    hypShift x₀ v = (FreeGroup.of x₀ : FreeGroup X) * FreeGroup.of x₀ * v :=
  evenTrans_apply _ _ v

lemma hypShift_pow_apply (x₀ : X) (n : ℕ) (v : FreeGroup X) :
    (hypShift x₀ ^ n) v = (FreeGroup.of x₀ : FreeGroup X) ^ (2 * n : ℤ) * v := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply, ih, hypShift_apply]
    have hpow : (FreeGroup.of x₀ : FreeGroup X) * FreeGroup.of x₀ *
        (FreeGroup.of x₀ : FreeGroup X) ^ (2 * k : ℤ) =
        (FreeGroup.of x₀ : FreeGroup X) ^ (2 * (k + 1 : ℕ) : ℤ) := by
      have : (2 * (k + 1 : ℕ) : ℤ) = (1 : ℤ) + (1 : ℤ) + (2 * k : ℤ) := by omega
      rw [this, zpow_add, zpow_add, zpow_one]
    rw [← hpow]
    group

lemma hypShift_pow_inv_apply (x₀ : X) (n : ℕ) (v : FreeGroup X) :
    ((hypShift x₀ ^ n)⁻¹) v = (FreeGroup.of x₀ : FreeGroup X) ^ (-(2 * n : ℤ)) * v := by
  have h : (hypShift x₀ ^ n) ((FreeGroup.of x₀ : FreeGroup X) ^ (-(2 * n : ℤ)) * v) = v := by
    rw [hypShift_pow_apply, ← mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, one_mul]
  calc ((hypShift x₀ ^ n)⁻¹) v
      = ((hypShift x₀ ^ n)⁻¹) ((hypShift x₀ ^ n)
          ((FreeGroup.of x₀ : FreeGroup X) ^ (-(2 * n : ℤ)) * v)) := by rw [h]
    _ = (FreeGroup.of x₀ : FreeGroup X) ^ (-(2 * n : ℤ)) * v :=
        (hypShift x₀ ^ n).inv_apply_apply _

lemma hypShift_inv_apply (x₀ : X) (v : FreeGroup X) :
    (hypShift x₀)⁻¹ v = (FreeGroup.of x₀ : FreeGroup X) ^ (-2 : ℤ) * v := by
  have h := hypShift_pow_inv_apply x₀ 1 v
  rw [pow_one] at h
  simpa using h

lemma conjLeftTrans_hypShift (x₀ : X) :
    conjLeftTrans (FreeGroup.of x₀) (hypShift x₀) = hypShift x₀ := by
  apply toIso_injective
  ext v
  change FreeGroup.of x₀ * (FreeGroup.of x₀ * FreeGroup.of x₀ * ((FreeGroup.of x₀)⁻¹ * v)) =
    FreeGroup.of x₀ * FreeGroup.of x₀ * v
  group

end HyperbolicShift

/-! ### 2. Branch-Shift Mapping Helpers and Cartan (`KAK`) Decomposition -/

section CartanDecomposition

variable {X : Type*} [Fintype X] [DecidableEq X]

private lemma exists_branchShift_map (hX : 3 ≤ Fintype.card X) {u w₁ w₂ : FreeGroup X}
    (hu : u ≠ 1) (h1 : (freeCayleyTree X).Adj u w₁) (h2 : (freeCayleyTree X).Adj u w₂)
    (hne1 : w₁ ≠ parent u) (hne2 : w₂ ≠ parent u) :
    ∃ b : AltTreeGroup X, b ∈ branchStab (parent u) u ∧ b ∈ ballStab X (FreeGroup.norm u) ∧
      b u = u ∧ b w₁ = w₂ := by
  have h6 := card_prod_bool_ge hX
  have hc1 : freeCayleyColor X u ⟨w₁, h1⟩ ≠ parentColor u hu := by
    rw [parentColor_def]
    intro heq
    exact hne1 (congrArg Subtype.val ((freeCayleyColor X u).injective heq))
  have hc2 : freeCayleyColor X u ⟨w₂, h2⟩ ≠ parentColor u hu := by
    rw [parentColor_def]
    intro heq
    exact hne2 (congrArg Subtype.val ((freeCayleyColor X u).injective heq))
  obtain ⟨τ, hτ⟩ := exists_altPointStab_map (by omega) hc1 hc2
  let b := branchShift u hu τ.1.1 τ.1.2 (altPointStab_apply τ)
  refine ⟨b, branchShift_mem_branchStab hu τ.1.2 (altPointStab_apply τ),
    branchShift_mem_ballStab hu τ.1.2 (altPointStab_apply τ),
    branchShift_apply_self hu τ.1.2 (altPointStab_apply τ), ?_⟩
  have hloc : locPerm b u = τ.1.1 := by
    rw [locPerm_branchShift hu τ.1.2 (altPointStab_apply τ)]
    simp only [inBranch_self (adj_parent hu).symm, ↓reduceIte]
  exact apply_eq_of_freeCayleyColor_eq h1 h2
    (branchShift_apply_self hu τ.1.2 (altPointStab_apply τ)) (by rw [hloc, hτ])

private lemma exists_rootBranchShift_map (hX : 3 ≤ Fintype.card X) {u₁ w₁ w₂ : FreeGroup X}
    (hu₁ : FreeGroup.norm u₁ = 1) (h1 : (freeCayleyTree X).Adj 1 w₁)
    (h2 : (freeCayleyTree X).Adj 1 w₂) (hne1 : w₁ ≠ u₁) (hne2 : w₂ ≠ u₁) :
    ∃ r : AltTreeGroup X, r ∈ branchStab u₁ 1 ∧ r 1 = 1 ∧ r w₁ = w₂ := by
  have h6 := card_prod_bool_ge hX
  have hu₁_ne : u₁ ≠ 1 := by intro h; subst h; rw [FreeGroup.norm_one] at hu₁; omega
  have hp : parent u₁ = 1 := by
    have := norm_parent_add_one hu₁_ne; exact FreeGroup.norm_eq_zero.mp (by omega)
  have hadj_u₁ : (freeCayleyTree X).Adj 1 u₁ := hp ▸ (adj_parent hu₁_ne).symm
  have hpc : parentColor u₁ hu₁_ne = freeCayleyColor X 1 ⟨u₁, hadj_u₁⟩ := by
    rw [parentColor_eq_edgeColor_parent]
    exact freeCayleyColor_congr (adj_parent hu₁_ne).symm hadj_u₁ hp rfl
  have hc1 : freeCayleyColor X 1 ⟨w₁, h1⟩ ≠ parentColor u₁ hu₁_ne := by
    rw [hpc]; intro heq
    exact hne1 (congrArg Subtype.val ((freeCayleyColor X 1).injective heq))
  have hc2 : freeCayleyColor X 1 ⟨w₂, h2⟩ ≠ parentColor u₁ hu₁_ne := by
    rw [hpc]; intro heq
    exact hne2 (congrArg Subtype.val ((freeCayleyColor X 1).injective heq))
  obtain ⟨τ, hτ⟩ := exists_altPointStab_map (by omega) hc1 hc2
  let r := rootBranchShift u₁ hu₁ τ.1.1 τ.1.2 (altPointStab_apply τ)
  refine ⟨r, rootBranchShift_mem_branchStab u₁ hu₁ τ.1.1 τ.1.2 (altPointStab_apply τ),
    rootBranchShift_one u₁ hu₁ τ.1.1 τ.1.2 (altPointStab_apply τ), ?_⟩
  have hloc : locPerm r 1 = τ.1.1 := by
    rw [locPerm_rootBranchShift u₁ hu₁ τ.1.1 τ.1.2 (altPointStab_apply τ)]
    simp only [inBranch_self hadj_u₁.symm, ↓reduceIte]
  exact apply_eq_of_freeCayleyColor_eq h1 h2
    (rootBranchShift_one u₁ hu₁ τ.1.1 τ.1.2 (altPointStab_apply τ)) (by rw [hloc, hτ])

lemma ballStab_zero_transitive_sphere (hX : 3 ≤ Fintype.card X) (r : ℕ) :
    ∀ v w : FreeGroup X, FreeGroup.norm v = r → FreeGroup.norm w = r →
      ∃ k ∈ ballStab X 0, k v = w := by
  have h6 := card_prod_bool_ge hX
  induction r with
  | zero =>
    intro v w hv hw
    rw [FreeGroup.norm_eq_zero.mp hv, FreeGroup.norm_eq_zero.mp hw]
    exact ⟨1, Subgroup.one_mem _, rfl⟩
  | succ m ih =>
    intro v w hv hw
    cases m with
    | zero =>
      have hv_adj : (freeCayleyTree X).Adj 1 v :=
        wordDist_eq_one_iff_adj.mp (by rw [wordDist_one_left]; exact hv)
      have hw_adj : (freeCayleyTree X).Adj 1 w :=
        wordDist_eq_one_iff_adj.mp (by rw [wordDist_one_left]; exact hw)
      obtain ⟨σ, hσ⟩ := exists_alt_map_one (by omega)
        (freeCayleyColor X 1 ⟨v, hv_adj⟩) (freeCayleyColor X 1 ⟨w, hw_adj⟩)
      refine ⟨rootShift σ.1 σ.2, mem_ballStab_zero_iff.mpr (rootShift_one σ.1 σ.2), ?_⟩
      exact apply_eq_of_freeCayleyColor_eq hv_adj hw_adj (rootShift_one σ.1 σ.2)
        (by rw [locPerm_rootShift, hσ])
    | succ d =>
      have hvne : v ≠ 1 := by intro h; subst h; rw [FreeGroup.norm_one] at hv; omega
      have hwne : w ≠ 1 := by intro h; subst h; rw [FreeGroup.norm_one] at hw; omega
      have hpv : FreeGroup.norm (parent v) = d + 1 := by
        have := norm_parent_add_one hvne; omega
      have hpw : FreeGroup.norm (parent w) = d + 1 := by
        have := norm_parent_add_one hwne; omega
      obtain ⟨k₁, hk₁, hk₁_eq⟩ := ih (parent v) (parent w) hpv hpw
      have hpw_ne : parent w ≠ 1 := by intro h; rw [h, FreeGroup.norm_one] at hpw; omega
      let z := k₁ v
      have hz_adj : (freeCayleyTree X).Adj (parent w) z := by
        rw [← hk₁_eq]; exact (k₁.map_adj).mpr (adj_parent hvne).symm
      have hw_adj : (freeCayleyTree X).Adj (parent w) w := (adj_parent hwne).symm
      have hz_norm : FreeGroup.norm z = d + 2 := by
        rw [norm_eq_of_mem_ballStab_zero hk₁, hv]
      have hppw_norm : FreeGroup.norm (parent (parent w)) = d := by
        have := norm_parent_add_one hpw_ne; omega
      have hz_ne : z ≠ parent (parent w) := by intro h; rw [h, hppw_norm] at hz_norm; omega
      have hw_ne : w ≠ parent (parent w) := by intro h; rw [h, hppw_norm] at hw; omega
      obtain ⟨k₂, _, hk₂b, _, hk₂_z⟩ :=
        exists_branchShift_map hX hpw_ne hz_adj hw_adj hz_ne hw_ne
      exact ⟨k₂ * k₁, Subgroup.mul_mem _ (ballStab_antitone (Nat.zero_le _) hk₂b) hk₁, hk₂_z⟩

/-- **Cartan (`KAK`) decomposition** of `AltTreeGroup X` with `K = ballStab X 0` and
`a = hypShift x₀`: every `g` factors as `g = k₁ * a ^ n * k₂` with `k₁, k₂ ∈ K` and
`FreeGroup.norm (g 1) = 2 * n`. -/
theorem exists_cartan_decomp (hX : 3 ≤ Fintype.card X) (x₀ : X) (g : AltTreeGroup X) :
    ∃ (k₁ k₂ : AltTreeGroup X) (n : ℕ),
      k₁ ∈ ballStab X 0 ∧ k₂ ∈ ballStab X 0 ∧
        g = k₁ * hypShift x₀ ^ n * k₂ ∧ FreeGroup.norm (g 1) = 2 * n := by
  have hp : freeGroupParity X (g 1) = 1 := by simpa using g.preserves_parity 1
  obtain ⟨n, hn⟩ := (freeGroupParity_eq_one_iff_even_norm (g 1)).mp hp
  have han : (hypShift x₀ ^ n) 1 = (FreeGroup.of x₀ : FreeGroup X) ^ (2 * n) := by
    rw [hypShift_pow_apply, mul_one]; norm_cast
  have hnorm_an : FreeGroup.norm ((hypShift x₀ ^ n) 1) = 2 * n := by
    rw [han, norm_of_pow]
  obtain ⟨k₁, hk₁, hk₁_eq⟩ :=
    ballStab_zero_transitive_sphere hX (2 * n) ((hypShift x₀ ^ n) 1) (g 1) hnorm_an (by omega)
  let k₂ : AltTreeGroup X := (hypShift x₀ ^ n)⁻¹ * k₁⁻¹ * g
  have hk₂ : k₂ ∈ ballStab X 0 := mem_ballStab_zero_iff.mpr <| by
    change ((hypShift x₀ ^ n)⁻¹) (k₁⁻¹ (g 1)) = 1
    rw [← hk₁_eq, k₁.inv_apply_apply, (hypShift x₀ ^ n).inv_apply_apply]
  refine ⟨k₁, k₂, n, hk₁, hk₂, ?_, by omega⟩
  dsimp only [k₂]; group

lemma isCompact_norm_one_le (hX : 3 ≤ Fintype.card X) (x₀ : X) (N : ℕ) :
    IsCompact {g : AltTreeGroup X | FreeGroup.norm (g 1) ≤ 2 * N} := by
  let f : ℕ → AltTreeGroup X × AltTreeGroup X → AltTreeGroup X :=
    fun m p ↦ p.1 * hypShift x₀ ^ m * p.2
  let Kset : Set (AltTreeGroup X) := (ballStab X 0 : Set (AltTreeGroup X))
  have heq : {g : AltTreeGroup X | FreeGroup.norm (g 1) ≤ 2 * N} =
      ⋃ m ∈ (Finset.range (N + 1) : Set ℕ), f m '' (Kset ×ˢ Kset) := by
    ext g
    simp only [mem_ofPred_eq, mem_iUnion, Finset.mem_range, mem_image, mem_prod,
      SetLike.mem_coe, Prod.exists, Kset]
    constructor
    · intro hle
      obtain ⟨k₁, k₂, m, hk₁, hk₂, rfl, hnorm⟩ := exists_cartan_decomp hX x₀ g
      exact ⟨m, by omega, k₁, k₂, ⟨hk₁, hk₂⟩, rfl⟩
    · rintro ⟨m, hm, k₁, k₂, ⟨hk₁, hk₂⟩, rfl⟩
      have hk₂1 : k₂ 1 = 1 := mem_ballStab_zero_iff.mp hk₂
      change FreeGroup.norm (k₁ ((hypShift x₀ ^ m) (k₂ 1))) ≤ 2 * N
      rw [hk₂1, norm_eq_of_mem_ballStab_zero hk₁, hypShift_pow_apply, mul_one, norm_of_zpow]
      omega
  rw [heq]
  refine (Finset.range (N + 1)).finite_toSet.isCompact_biUnion fun m _ ↦ ?_
  have hcont : Continuous (f m) :=
    ((continuous_fst.mul continuous_const).mul continuous_snd)
  exact (isCompact_ballStab_zero.prod isCompact_ballStab_zero).image hcont

end CartanDecomposition

/-! ### 4. Horospherical Subgroups and `mautnerSubgroup (hypShift x₀) = ⊤` -/

section MautnerSubgroupTop

variable {X : Type*} [Fintype X] [DecidableEq X]

lemma tendsto_one_of_eventually_ballStab {u : ℕ → AltTreeGroup X}
    (hu : ∀ r : ℕ, ∀ᶠ n in atTop, u n ∈ ballStab X r) :
    Tendsto u atTop (𝓝 1) := by
  rw [Filter.tendsto_def]
  intro s hs
  obtain ⟨r, hr⟩ := (mem_nhds_one_iff s).mp hs
  exact (hu r).mono fun n hn ↦ hr hn

lemma branchStab_le_forwardHorospherical (x₀ : X) (k : ℤ) :
    branchStab ((FreeGroup.of x₀ : FreeGroup X) ^ (k - 1))
      ((FreeGroup.of x₀ : FreeGroup X) ^ k) ≤
      Dynamics.forwardHorosphericalSubgroup (hypShift x₀) := by
  intro g hg
  rw [Dynamics.mem_forwardHorosphericalSubgroup_iff]
  refine tendsto_one_of_eventually_ballStab fun r ↦ ?_
  filter_upwards [eventually_ge_atTop (r + k.natAbs + 1)] with n hn
  rw [mem_ballStab_iff]
  intro v hv
  have hnorm_v : FreeGroup.norm v ≤ r := mem_ball_iff.mp hv
  change (hypShift x₀ ^ n) (g (((hypShift x₀ ^ n)⁻¹) v)) = v
  let m : ℕ := Int.toNat (2 * (n : ℤ) + k - 1)
  have hm_eq : (m : ℤ) = 2 * (n : ℤ) + k - 1 := Int.toNat_of_nonneg (by omega)
  have hnot : ¬ inBranch ((FreeGroup.of x₀ : FreeGroup X) ^ (k - 1))
      ((FreeGroup.of x₀ : FreeGroup X) ^ k) (((hypShift x₀ ^ n)⁻¹) v) := by
    intro hin
    have hshift := (inBranch_mul_left ((FreeGroup.of x₀ : FreeGroup X) ^ (2 * n : ℤ))
      ((FreeGroup.of x₀ : FreeGroup X) ^ (k - 1))
      ((FreeGroup.of x₀ : FreeGroup X) ^ k) (((hypShift x₀ ^ n)⁻¹) v)).mpr hin
    rw [hypShift_pow_inv_apply, ← mul_assoc, ← zpow_add, ← zpow_add, ← zpow_add,
      add_neg_cancel, zpow_zero, one_mul] at hshift
    have h1 : (FreeGroup.of x₀ : FreeGroup X) ^ ((2 * n : ℤ) + (k - 1)) =
        (FreeGroup.of x₀ : FreeGroup X) ^ m := by
      rw [← zpow_natCast, hm_eq]; congr 1; omega
    have h2 : (FreeGroup.of x₀ : FreeGroup X) ^ ((2 * n : ℤ) + k) =
        (FreeGroup.of x₀ : FreeGroup X) ^ (m + 1) := by
      rw [← zpow_natCast]; congr 1; omega
    rw [h1, h2] at hshift
    have := norm_ge_of_inBranch_of_pow x₀ m hshift
    omega
  rw [mem_branchStab_iff.mp hg _ hnot, (hypShift x₀ ^ n).apply_inv_apply]

lemma branchStab_le_backwardHorospherical (x₀ : X) (k : ℤ) :
    branchStab ((FreeGroup.of x₀ : FreeGroup X) ^ k)
      ((FreeGroup.of x₀ : FreeGroup X) ^ (k - 1)) ≤
      Dynamics.backwardHorosphericalSubgroup (hypShift x₀) := by
  intro g hg
  rw [Dynamics.mem_backwardHorosphericalSubgroup_iff]
  refine tendsto_one_of_eventually_ballStab fun r ↦ ?_
  filter_upwards [eventually_ge_atTop (r + k.natAbs + 1)] with n hn
  rw [mem_ballStab_iff]
  intro v hv
  have hnorm_v : FreeGroup.norm v ≤ r := mem_ball_iff.mp hv
  change ((hypShift x₀ ^ n)⁻¹) (g ((hypShift x₀ ^ n) v)) = v
  let m : ℕ := Int.toNat (2 * (n : ℤ) - k)
  have hm_eq : (m : ℤ) = 2 * (n : ℤ) - k := Int.toNat_of_nonneg (by omega)
  have hnot : ¬ inBranch ((FreeGroup.of x₀ : FreeGroup X) ^ k)
      ((FreeGroup.of x₀ : FreeGroup X) ^ (k - 1)) ((hypShift x₀ ^ n) v) := by
    intro hin
    have hshift := (inBranch_mul_left ((FreeGroup.of x₀ : FreeGroup X) ^ (-(2 * n : ℤ)))
      ((FreeGroup.of x₀ : FreeGroup X) ^ k)
      ((FreeGroup.of x₀ : FreeGroup X) ^ (k - 1)) ((hypShift x₀ ^ n) v)).mpr hin
    rw [hypShift_pow_apply, ← mul_assoc, ← zpow_add, ← zpow_add, ← zpow_add,
      neg_add_cancel, zpow_zero, one_mul] at hshift
    have h1 : (FreeGroup.of x₀ : FreeGroup X) ^ (-(2 * n : ℤ) + k) =
        (FreeGroup.of x₀ : FreeGroup X)⁻¹ ^ m := by
      rw [inv_pow, ← zpow_natCast, ← zpow_neg, hm_eq]; congr 1; omega
    have h2 : (FreeGroup.of x₀ : FreeGroup X) ^ (-(2 * n : ℤ) + (k - 1)) =
        (FreeGroup.of x₀ : FreeGroup X)⁻¹ ^ (m + 1) := by
      rw [inv_pow, ← zpow_natCast, ← zpow_neg]; congr 1; omega
    rw [h1, h2] at hshift
    have := norm_ge_of_inBranch_of_inv_pow x₀ m hshift
    omega
  rw [mem_branchStab_iff.mp hg _ hnot, (hypShift x₀ ^ n).inv_apply_apply]

lemma branchStab_pow_le_backwardHorospherical (x₀ : X) (n : ℕ) :
    branchStab ((FreeGroup.of x₀ : FreeGroup X) ^ (n + 1))
      ((FreeGroup.of x₀ : FreeGroup X) ^ n) ≤
      Dynamics.backwardHorosphericalSubgroup (hypShift x₀) := by
  have h := branchStab_le_backwardHorospherical x₀ (n + 1 : ℤ)
  have h1 : (FreeGroup.of x₀ : FreeGroup X) ^ (n + 1 : ℤ) =
      (FreeGroup.of x₀ : FreeGroup X) ^ (n + 1) := by norm_cast
  have h2 : (FreeGroup.of x₀ : FreeGroup X) ^ ((n + 1 : ℤ) - 1) =
      (FreeGroup.of x₀ : FreeGroup X) ^ n := by rw [add_sub_cancel_right]; norm_cast
  rwa [h1, h2] at h

lemma sup_two_altPointStab_eq_top {α : Type*} [Fintype α] [DecidableEq α]
    (hα : 4 ≤ Fintype.card α) {c₁ c₂ : α} (hne : c₁ ≠ c₂) :
    altPointStab c₁ ⊔ altPointStab c₂ = ⊤ := by
  rw [eq_top_iff, ← iSup_altPointStab_eq_top hα]
  refine iSup_le fun c ↦ ?_
  by_cases hc1 : c = c₁
  · subst hc1; exact le_sup_left
  by_cases hc2 : c = c₂
  · subst hc2; exact le_sup_right
  obtain ⟨σ, hσ⟩ := exists_altPointStab_map hα (c := c₁) hne.symm hc1
  intro τ hτ
  have hconj : σ.1⁻¹ * τ * σ.1 ∈ altPointStab c₂ := by
    change (σ.1⁻¹ * τ * σ.1).1 c₂ = c₂
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, Equiv.Perm.mul_apply, hσ]
    have hτc : τ.1 c = c := hτ
    rw [hτc, ← hσ]
    exact σ.1.1.symm_apply_apply c₂
  have h1 : σ.1 ∈ altPointStab c₁ ⊔ altPointStab c₂ := Subgroup.mem_sup_left σ.2
  have h2 : σ.1⁻¹ * τ * σ.1 ∈ altPointStab c₁ ⊔ altPointStab c₂ := Subgroup.mem_sup_right hconj
  have hmem : σ.1 * (σ.1⁻¹ * τ * σ.1) * σ.1⁻¹ ∈ altPointStab c₁ ⊔ altPointStab c₂ :=
    Subgroup.mul_mem _ (Subgroup.mul_mem _ h1 h2) (Subgroup.inv_mem _ h1)
  simpa [mul_assoc] using hmem

lemma branchStab_parent_le_mautner (x₀ : X) {u : FreeGroup X} (hu : u ≠ 1) :
    branchStab (parent u) u ≤ Dynamics.mautnerSubgroup (hypShift x₀) := by
  have hpos : branchStab ((FreeGroup.of x₀ : FreeGroup X)⁻¹) 1 ≤
      Dynamics.mautnerSubgroup (hypShift x₀) := by
    have h := branchStab_le_forwardHorospherical x₀ 0
    simpa [zpow_zero, zpow_neg_one] using
      h.trans (Dynamics.forwardHorosphericalSubgroup_le_mautnerSubgroup _)
  have hneg : branchStab (FreeGroup.of x₀ : FreeGroup X) 1 ≤
      Dynamics.mautnerSubgroup (hypShift x₀) := by
    have h := branchStab_le_backwardHorospherical x₀ 1
    simpa [zpow_zero, zpow_one] using
      h.trans (Dynamics.backwardHorosphericalSubgroup_le_mautnerSubgroup _)
  have hsub_fs : ∀ z, inBranch (parent u) u z → inBranch 1 (firstStep u hu) z := by
    intro z hz
    suffices ∀ n (y : FreeGroup X) (hy : y ≠ 1), FreeGroup.norm y = n →
        inBranch (parent y) y z → inBranch 1 (firstStep y hy) z from
      this (FreeGroup.norm u) u hu rfl hz
    intro n
    induction n with
    | zero =>
      intro y hy h0
      exact absurd (FreeGroup.norm_eq_zero.mp h0) hy
    | succ k ih =>
      intro y hy hn hzy
      by_cases hpy : parent y = 1
      · have hfs : y = firstStep y hy := by
          apply firstStep_unique hy (hpy ▸ (adj_parent hy).symm)
          rw [wordDist_self]; have := norm_parent_add_one hy; rw [hpy, FreeGroup.norm_one] at this
          omega
        rwa [hpy, hfs] at hzy
      · have hpn : FreeGroup.norm (parent y) = k := by
          have := norm_parent_add_one hy; omega
        have hpp_ne : parent (parent y) ≠ y := by
          intro h
          have h1 := norm_parent_add_one hy
          have h2 := norm_parent_add_one hpy
          rw [h] at h2; omega
        have hzpy : inBranch (parent (parent y)) (parent y) z :=
          inBranch_subset_of_adj_ne (adj_parent hpy).symm (adj_parent hy).symm hpp_ne hzy
        rw [← firstStep_parent hy hpy]
        exact ih (parent y) hpy hpn hzpy
  have hu0_ne : (FreeGroup.of x₀ : FreeGroup X) ≠ (FreeGroup.of x₀ : FreeGroup X)⁻¹ := by
    intro h
    have h2 : (FreeGroup.of x₀ : FreeGroup X) ^ (2 : ℕ) = 1 := by
      rw [sq]; exact mul_eq_one_iff_eq_inv.mpr h
    have hnorm := congrArg FreeGroup.norm h2
    rw [norm_of_pow, FreeGroup.norm_one] at hnorm; omega
  have hadj_fs : (freeCayleyTree X).Adj 1 (firstStep u hu) := adj_one_firstStep hu
  by_cases hfs : firstStep u hu = FreeGroup.of x₀
  · refine (fun g hg ↦ hpos fun z hz ↦ hg z fun hzu ↦ hz ?_)
    have h1 : inBranch 1 (FreeGroup.of x₀) z := hfs ▸ hsub_fs z hzu
    have hadj_inv : (freeCayleyTree X).Adj 1 (FreeGroup.of x₀ : FreeGroup X)⁻¹ := by
      have h := (adj_of_zpow x₀ (-1)).symm; simpa using h
    have hadj_pos : (freeCayleyTree X).Adj 1 (FreeGroup.of x₀ : FreeGroup X) := by
      have h := adj_of_zpow x₀ 0; simpa using h
    exact (inBranch_or_symm hadj_inv.symm z).resolve_right fun hc ↦
      inBranch_disjoint hadj_pos hadj_inv hu0_ne ⟨h1, hc⟩
  · refine (fun g hg ↦ hneg fun z hz ↦ hg z fun hzu ↦ hz ?_)
    have h1 : inBranch 1 (firstStep u hu) z := hsub_fs z hzu
    have hadj_pos : (freeCayleyTree X).Adj 1 (FreeGroup.of x₀ : FreeGroup X) := by
      have h := adj_of_zpow x₀ 0; simpa using h
    exact (inBranch_or_symm hadj_pos.symm z).resolve_right fun hc ↦
      inBranch_disjoint hadj_fs hadj_pos hfs ⟨h1, hc⟩

/-- The Mautner horospherical subgroup `Dynamics.mautnerSubgroup (hypShift x₀)` is all of
`AltTreeGroup X`. -/
theorem mautnerSubgroup_hypShift_eq_top (hX : 3 ≤ Fintype.card X) (x₀ : X) :
    Dynamics.mautnerSubgroup (hypShift x₀) = ⊤ := by
  have h6 := card_prod_bool_ge hX
  let a := hypShift x₀
  let M := Dynamics.mautnerSubgroup a
  have hMclosed : IsClosed (M : Set (AltTreeGroup X)) := Dynamics.isClosed_mautnerSubgroup a
  have hpos : branchStab ((FreeGroup.of x₀ : FreeGroup X)⁻¹) 1 ≤ M := by
    have h := branchStab_le_forwardHorospherical x₀ 0
    simpa [M, a, zpow_zero, zpow_neg_one] using
      h.trans (Dynamics.forwardHorosphericalSubgroup_le_mautnerSubgroup _)
  have hneg : branchStab (FreeGroup.of x₀ : FreeGroup X) 1 ≤ M := by
    have h := branchStab_le_backwardHorospherical x₀ 1
    simpa [M, a, zpow_zero, zpow_one] using
      h.trans (Dynamics.backwardHorosphericalSubgroup_le_mautnerSubgroup _)
  -- Step 1: Local permutations at `1` realized by `M ∩ ballStab X 0` cover `alternatingGroup`.
  have hroot_surj : ∀ σ ∈ alternatingGroup (X × Bool),
      ∃ h ∈ M, h ∈ ballStab X 0 ∧ locPerm h 1 = σ := by
    let Im : Subgroup (alternatingGroup (X × Bool)) :=
      { carrier := {σ | ∃ h ∈ M, h ∈ ballStab X 0 ∧ locPerm h 1 = σ.1}
        one_mem' := ⟨1, M.one_mem, Subgroup.one_mem _, by rw [locPerm_one]; rfl⟩
        mul_mem' := by
          rintro σ₁ σ₂ ⟨h₁, hh₁M, hh₁0, hl₁⟩ ⟨h₂, hh₂M, hh₂0, hl₂⟩
          refine ⟨h₁ * h₂, M.mul_mem hh₁M hh₂M, Subgroup.mul_mem _ hh₁0 hh₂0, ?_⟩
          rw [locPerm_mul, mem_ballStab_zero_iff.mp hh₂0, hl₁, hl₂]; rfl
        inv_mem' := by
          rintro σ ⟨h, hhM, hh0, hl⟩
          refine ⟨h⁻¹, M.inv_mem hhM, Subgroup.inv_mem _ hh0, ?_⟩
          rw [locPerm_inv, mem_ballStab_zero_iff.mp (Subgroup.inv_mem _ hh0), hl]; rfl }
    have hu_pos_norm : FreeGroup.norm (FreeGroup.of x₀ : FreeGroup X) = 1 := by simp
    have hu_neg_norm : FreeGroup.norm (FreeGroup.of x₀ : FreeGroup X)⁻¹ = 1 := by
      rw [FreeGroup.norm_inv_eq]; simp
    have hu_pos_ne : (FreeGroup.of x₀ : FreeGroup X) ≠ 1 := by
      intro h; have := congrArg FreeGroup.norm h; rw [hu_pos_norm, FreeGroup.norm_one] at this
      omega
    have hu_neg_ne : (FreeGroup.of x₀ : FreeGroup X)⁻¹ ≠ 1 := by
      intro h; have := congrArg FreeGroup.norm h; rw [hu_neg_norm, FreeGroup.norm_one] at this
      omega
    have hc_ne : parentColor (FreeGroup.of x₀ : FreeGroup X) hu_pos_ne ≠
        parentColor (FreeGroup.of x₀ : FreeGroup X)⁻¹ hu_neg_ne := by
      rw [parentColor_eq_edgeColor_parent, parentColor_eq_edgeColor_parent]
      have hp1 : parent (FreeGroup.of x₀ : FreeGroup X) = 1 := by
        have := norm_parent_add_one hu_pos_ne; exact FreeGroup.norm_eq_zero.mp (by omega)
      have hp2 : parent (FreeGroup.of x₀ : FreeGroup X)⁻¹ = 1 := by
        have := norm_parent_add_one hu_neg_ne; exact FreeGroup.norm_eq_zero.mp (by omega)
      have ha1 : (freeCayleyTree X).Adj 1 (FreeGroup.of x₀ : FreeGroup X) :=
        hp1 ▸ (adj_parent hu_pos_ne).symm
      have ha2 : (freeCayleyTree X).Adj 1 (FreeGroup.of x₀ : FreeGroup X)⁻¹ :=
        hp2 ▸ (adj_parent hu_neg_ne).symm
      rw [freeCayleyColor_congr (adj_parent hu_pos_ne).symm ha1 hp1 rfl,
        freeCayleyColor_congr (adj_parent hu_neg_ne).symm ha2 hp2 rfl]
      intro heq
      have hval : (FreeGroup.of x₀ : FreeGroup X) = (FreeGroup.of x₀ : FreeGroup X)⁻¹ :=
        congrArg Subtype.val ((freeCayleyColor X 1).injective heq)
      have hsq : (FreeGroup.of x₀ : FreeGroup X) ^ (2 : ℕ) = 1 := by
        rw [sq]; exact mul_eq_one_iff_eq_inv.mpr hval
      have := congrArg FreeGroup.norm hsq; rw [norm_of_pow, FreeGroup.norm_one] at this; omega
    have hle1 : altPointStab (parentColor (FreeGroup.of x₀ : FreeGroup X) hu_pos_ne) ≤ Im := by
      intro τ hτ
      let τ' : altPointStab (parentColor (FreeGroup.of x₀ : FreeGroup X) hu_pos_ne) := ⟨τ, hτ⟩
      let r := rootBranchShift (FreeGroup.of x₀ : FreeGroup X) hu_pos_norm τ'.1.1 τ'.1.2
        (altPointStab_apply τ')
      have hrM : r ∈ M :=
        hneg (rootBranchShift_mem_branchStab _ hu_pos_norm τ'.1.1 τ'.1.2 (altPointStab_apply τ'))
      have hr0 : r ∈ ballStab X 0 :=
        mem_ballStab_zero_iff.mpr
          (rootBranchShift_one _ hu_pos_norm τ'.1.1 τ'.1.2 (altPointStab_apply τ'))
      have hadj : (freeCayleyTree X).Adj (FreeGroup.of x₀ : FreeGroup X) 1 := by
        have h := (adj_of_zpow x₀ 0).symm; simpa using h
      have hloc : locPerm r 1 = τ.1 := by
        dsimp only [r]
        rw [locPerm_rootBranchShift _ hu_pos_norm τ'.1.1 τ'.1.2 (altPointStab_apply τ')]
        simp only [inBranch_self hadj, ↓reduceIte]; rfl
      exact ⟨r, hrM, hr0, hloc⟩
    have hle2 : altPointStab (parentColor (FreeGroup.of x₀ : FreeGroup X)⁻¹ hu_neg_ne) ≤ Im := by
      intro τ hτ
      let τ' : altPointStab (parentColor (FreeGroup.of x₀ : FreeGroup X)⁻¹ hu_neg_ne) := ⟨τ, hτ⟩
      let r := rootBranchShift (FreeGroup.of x₀ : FreeGroup X)⁻¹ hu_neg_norm τ'.1.1 τ'.1.2
        (altPointStab_apply τ')
      have hrM : r ∈ M :=
        hpos (rootBranchShift_mem_branchStab _ hu_neg_norm τ'.1.1 τ'.1.2 (altPointStab_apply τ'))
      have hr0 : r ∈ ballStab X 0 :=
        mem_ballStab_zero_iff.mpr
          (rootBranchShift_one _ hu_neg_norm τ'.1.1 τ'.1.2 (altPointStab_apply τ'))
      have hadj : (freeCayleyTree X).Adj (FreeGroup.of x₀ : FreeGroup X)⁻¹ 1 := by
        have h := adj_of_zpow x₀ (-1); simpa using h
      have hloc : locPerm r 1 = τ.1 := by
        dsimp only [r]
        rw [locPerm_rootBranchShift _ hu_neg_norm τ'.1.1 τ'.1.2 (altPointStab_apply τ')]
        simp only [inBranch_self hadj, ↓reduceIte]; rfl
      exact ⟨r, hrM, hr0, hloc⟩
    have hIm_top : Im = ⊤ := eq_top_iff.mpr <| by
      rw [← sup_two_altPointStab_eq_top (by omega) hc_ne]
      exact sup_le hle1 hle2
    intro σ hσ
    have hmem : (⟨σ, hσ⟩ : alternatingGroup (X × Bool)) ∈ Im := hIm_top ▸ Subgroup.mem_top _
    exact hmem
  -- Step 2: Approximate every `g ∈ ballStab X 0` on `ball X r` by elements of `M ∩ ballStab X 0`.
  have happrox : ∀ (r : ℕ) (g : AltTreeGroup X), g ∈ ballStab X 0 →
      ∃ h ∈ M, h ∈ ballStab X 0 ∧ ∀ v ∈ ball X r, h v = g v := by
    intro r
    induction r with
    | zero =>
      intro g hg
      refine ⟨1, M.one_mem, Subgroup.one_mem _, fun v hv ↦ ?_⟩
      have hv1 : v = 1 := FreeGroup.norm_eq_zero.mp (Nat.le_zero.mp (mem_ball_iff.mp hv))
      subst hv1; exact (mem_ballStab_zero_iff.mp hg).symm
    | succ r ih =>
      intro g hg
      obtain ⟨h₀, hh₀M, hh₀0, hh₀_eq⟩ := ih g hg
      let g' := h₀⁻¹ * g
      have hg'_ball : g' ∈ ballStab X r := mem_ballStab_iff.mpr fun v hv ↦ by
        change h₀⁻¹ (g v) = v
        rw [← hh₀_eq v hv, h₀.inv_apply_apply]
      cases r with
      | zero =>
        obtain ⟨h₁, hh₁M, hh₁0, hh₁_loc⟩ := hroot_surj (locPerm g' 1) (locPerm_mem g' 1)
        refine ⟨h₀ * h₁, M.mul_mem hh₀M hh₁M, Subgroup.mul_mem _ hh₀0 hh₁0, fun v hv ↦ ?_⟩
        have h1_eq : h₁ v = g' v := by
          have hv_le : FreeGroup.norm v ≤ 1 := mem_ball_iff.mp hv
          by_cases hv1 : v = 1
          · subst hv1
            rw [mem_ballStab_zero_iff.mp hh₁0, mem_ballStab_zero_iff.mp hg'_ball]
          · have hv_adj : (freeCayleyTree X).Adj 1 v := wordDist_eq_one_iff_adj.mp (by
              rw [wordDist_one_left]
              have : FreeGroup.norm v ≠ 0 := mt FreeGroup.norm_eq_zero.mp hv1; omega)
            exact apply_adj_eq_of_locPerm hv_adj
              (by rw [mem_ballStab_zero_iff.mp hh₁0, mem_ballStab_zero_iff.mp hg'_ball]) hh₁_loc
        change h₀ (h₁ v) = g v
        rw [h1_eq]; change h₀ (h₀⁻¹ (g v)) = g v; rw [h₀.apply_inv_apply]
      | succ d =>
        let S := sphere X (d + 1)
        have hbuild : ∀ T : Finset (FreeGroup X), T ⊆ S →
            ∃ h₁ ∈ M, h₁ ∈ ballStab X (d + 1) ∧
              (∀ u ∈ T, locPerm h₁ u = locPerm g' u) ∧
              (∀ u ∈ S, u ∉ T → locPerm h₁ u = 1) := by
          intro T
          refine Finset.induction_on T ?_ ?_
          · intro _
            exact ⟨1, M.one_mem, Subgroup.one_mem _, fun _ hu ↦ absurd hu (by simp),
              fun _ _ _ ↦ locPerm_one _⟩
          · intro u T' huT' ihT hsub
            obtain ⟨h₁, hh₁M, hh₁b, hh₁_in, hh₁_out⟩ :=
              ihT (Finset.Subset.trans (Finset.subset_insert u T') hsub)
            have huS : u ∈ S := hsub (Finset.mem_insert_self u T')
            have hu_norm : FreeGroup.norm u = d + 1 := mem_sphere_iff.mp huS
            have hune : u ≠ 1 := by intro h; subst h; rw [FreeGroup.norm_one] at hu_norm; omega
            have hloc_mem : (⟨locPerm g' u, locPerm_mem g' u⟩ : alternatingGroup (X × Bool)) ∈
                altPointStab (parentColor u hune) :=
              locPerm_mem_altPointStab (by omega) hg'_ball huS
            let τu : altPointStab (parentColor u hune) :=
              ⟨⟨locPerm g' u, locPerm_mem g' u⟩, hloc_mem⟩
            let b := branchShift u hune τu.1.1 τu.1.2 (altPointStab_apply τu)
            have hbM : b ∈ M :=
              branchStab_parent_le_mautner x₀ hune
                (branchShift_mem_branchStab hune τu.1.2 (altPointStab_apply τu))
            have hbb : b ∈ ballStab X (d + 1) := by
              have := branchShift_mem_ballStab hune τu.1.2 (altPointStab_apply τu)
              rwa [hu_norm] at this
            refine ⟨b * h₁, M.mul_mem hbM hh₁M, Subgroup.mul_mem _ hbb hh₁b, ?_, ?_⟩
            · intro w hw
              rw [locPerm_mul, mem_ballStab_iff.mp hh₁b w
                (mem_ball_iff.mpr (by rw [mem_sphere_iff.mp (hsub hw)]))]
              rcases Finset.mem_insert.mp hw with rfl | hwT'
              · rw [hh₁_out w huS huT', mul_one,
                  locPerm_branchShift hune τu.1.2 (altPointStab_apply τu)]
                simp only [inBranch_self (adj_parent hune).symm, ↓reduceIte]
                rfl
              · have hne : w ≠ u := fun h ↦ huT' (h ▸ hwT')
                have hw_norm : FreeGroup.norm w = d + 1 :=
                  mem_sphere_iff.mp (hsub (Finset.mem_insert_of_mem hwT'))
                have hnot : ¬ inBranch (parent u) u w := fun hin ↦
                  hne ((inBranch_parent_eq_iff hune (by rw [hw_norm, hu_norm])).mp hin)
                rw [locPerm_branchShift hune τu.1.2 (altPointStab_apply τu)]
                simp only [hnot, ↓reduceIte, one_mul]
                exact hh₁_in w hwT'
            · intro w hwS hw_not
              have hne : w ≠ u := fun h ↦ hw_not (h ▸ Finset.mem_insert_self u T')
              have hw_notT' : w ∉ T' := fun h ↦ hw_not (Finset.mem_insert_of_mem h)
              have hw_norm : FreeGroup.norm w = d + 1 := mem_sphere_iff.mp hwS
              have hnot : ¬ inBranch (parent u) u w := fun hin ↦
                hne ((inBranch_parent_eq_iff hune (by rw [hw_norm, hu_norm])).mp hin)
              rw [locPerm_mul, mem_ballStab_iff.mp hh₁b w (mem_ball_iff.mpr (by rw [hw_norm])),
                hh₁_out w hwS hw_notT', mul_one,
                locPerm_branchShift hune τu.1.2 (altPointStab_apply τu)]
              simp only [hnot, ↓reduceIte]
        obtain ⟨h₁, hh₁M, hh₁b, hh₁_loc, _⟩ := hbuild S (Finset.Subset.refl S)
        have hh₁0 : h₁ ∈ ballStab X 0 := ballStab_antitone (Nat.zero_le _) hh₁b
        refine ⟨h₀ * h₁, M.mul_mem hh₀M hh₁M, Subgroup.mul_mem _ hh₀0 hh₁0, fun v hv ↦ ?_⟩
        have hloc_ball : ∀ w ∈ ball X (d + 1), locPerm h₁ w = locPerm g' w := fun w hw ↦ by
          have hw_le : FreeGroup.norm w ≤ d + 1 := mem_ball_iff.mp hw
          by_cases hweq : FreeGroup.norm w = d + 1
          · exact hh₁_loc w (mem_sphere_iff.mpr hweq)
          · have hwd : w ∈ ball X d := mem_ball_iff.mpr (by omega)
            rw [locPerm_eq_one_of_mem_ballStab_succ hh₁b hwd,
              locPerm_eq_one_of_mem_ballStab_succ hg'_ball hwd]
        have h1_eq : h₁ v = g' v := eq_on_ball_succ_of_locPerm
          (by rw [mem_ballStab_zero_iff.mp hh₁0,
            mem_ballStab_zero_iff.mp (ballStab_antitone (Nat.zero_le _) hg'_ball)])
          hloc_ball v hv
        change h₀ (h₁ v) = g v
        rw [h1_eq]; change h₀ (h₀⁻¹ (g v)) = g v; rw [h₀.apply_inv_apply]
  have hK0_le : ballStab X 0 ≤ M := by
    intro g hg
    rw [← SetLike.mem_coe, ← hMclosed.closure_eq, mem_closure_iff_ball]
    intro r
    obtain ⟨h, hhM, _, hheq⟩ := happrox r g hg
    exact ⟨h, hhM, hheq⟩
  -- Step 3: `conjLeftTrans (FreeGroup.of x₀)` fixes `a`, hence preserves `M`.
  have hconj_M : M.map (conjLeftTrans (FreeGroup.of x₀)).toMonoidHom ≤ M := by
    have hcont : Continuous (conjLeftTrans (FreeGroup.of x₀)) :=
      continuous_conjLeftTrans (FreeGroup.of x₀)
    have hfwd : (Dynamics.forwardHorosphericalSubgroup a).map
        (conjLeftTrans (FreeGroup.of x₀)).toMonoidHom ≤
        Dynamics.forwardHorosphericalSubgroup a := by
      rintro _ ⟨u, hu, rfl⟩
      rw [SetLike.mem_coe, Dynamics.mem_forwardHorosphericalSubgroup_iff] at hu
      rw [Dynamics.mem_forwardHorosphericalSubgroup_iff]
      have heq : (fun n : ℕ ↦ a ^ n * (conjLeftTrans (FreeGroup.of x₀)).toMonoidHom u * (a ^ n)⁻¹) =
          fun n : ℕ ↦ conjLeftTrans (FreeGroup.of x₀) (a ^ n * u * (a ^ n)⁻¹) := by
        funext n
        change a ^ n * conjLeftTrans (FreeGroup.of x₀) u * (a ^ n)⁻¹ =
          conjLeftTrans (FreeGroup.of x₀) (a ^ n * u * (a ^ n)⁻¹)
        rw [map_mul, map_mul, map_inv, map_pow, conjLeftTrans_hypShift]
      rw [heq]
      have hlim := (hcont.tendsto 1).comp hu
      rw [map_one] at hlim
      exact hlim
    have hbwd : (Dynamics.backwardHorosphericalSubgroup a).map
        (conjLeftTrans (FreeGroup.of x₀)).toMonoidHom ≤
        Dynamics.backwardHorosphericalSubgroup a := by
      rintro _ ⟨u, hu, rfl⟩
      rw [SetLike.mem_coe, Dynamics.mem_backwardHorosphericalSubgroup_iff] at hu
      rw [Dynamics.mem_backwardHorosphericalSubgroup_iff]
      have heq : (fun n : ℕ ↦ (a ^ n)⁻¹ * (conjLeftTrans (FreeGroup.of x₀)).toMonoidHom u * a ^ n) =
          fun n : ℕ ↦ conjLeftTrans (FreeGroup.of x₀) ((a ^ n)⁻¹ * u * a ^ n) := by
        funext n
        change (a ^ n)⁻¹ * conjLeftTrans (FreeGroup.of x₀) u * a ^ n =
          conjLeftTrans (FreeGroup.of x₀) ((a ^ n)⁻¹ * u * a ^ n)
        rw [map_mul, map_mul, map_inv, map_pow, conjLeftTrans_hypShift]
      rw [heq]
      have hlim := (hcont.tendsto 1).comp hu
      rw [map_one] at hlim
      exact hlim
    have hpre_closed : IsClosed (M.comap (conjLeftTrans (FreeGroup.of x₀)).toMonoidHom :
        Set (AltTreeGroup X)) :=
      hMclosed.preimage hcont
    have hle_comap : M ≤ M.comap (conjLeftTrans (FreeGroup.of x₀)).toMonoidHom := by
      conv_lhs => dsimp only [M]; rw [Dynamics.mautnerSubgroup_def]
      refine Subgroup.topologicalClosure_minimal _ (sup_le ?_ ?_) hpre_closed
      · intro u hu
        exact Dynamics.forwardHorosphericalSubgroup_le_mautnerSubgroup a (hfwd ⟨u, hu, rfl⟩)
      · intro u hu
        exact Dynamics.backwardHorosphericalSubgroup_le_mautnerSubgroup a (hbwd ⟨u, hu, rfl⟩)
    rintro _ ⟨u, hu, rfl⟩
    exact hle_comap hu
  have hK1_le : (ballStab X 0).map (conjLeftTrans (FreeGroup.of x₀)).toMonoidHom ≤ M :=
    (Subgroup.map_mono hK0_le).trans hconj_M
  exact eq_top_iff.mpr <| by
    rw [← sup_ballStab_conj_eq_top hX x₀]
    exact sup_le hK0_le hK1_le

end MautnerSubgroupTop

/-! ### 5. Piecewise Branch Restriction `branchRestrict` -/

section BranchRestrict

variable {X : Type*} [Fintype X] [DecidableEq X]

private lemma preserves_inBranch_of_fix {p u : FreeGroup X} (g₀ : AltTreeGroup X)
    (hp : g₀ p = p) (hu : g₀ u = u) (w : FreeGroup X) :
    inBranch p u (g₀ w) ↔ inBranch p u w := by
  have h := inBranch_map g₀.toIso p u w
  change inBranch (g₀ p) (g₀ u) (g₀ w) ↔ inBranch p u w at h
  rwa [hp, hu] at h

/-- Restrict an element `g₀ : AltTreeGroup X` fixing an adjacent pair `(p, u)` to the half-tree
`inBranch p u`, acting as the identity outside `inBranch p u`. -/
noncomputable def branchRestrict {p u : FreeGroup X} (hadj : (freeCayleyTree X).Adj p u)
    (g₀ : AltTreeGroup X) (hp : g₀ p = p) (hu : g₀ u = u) : AltTreeGroup X := by
  have hpinv : g₀⁻¹ p = p := by
    calc g₀⁻¹ p = g₀⁻¹ (g₀ p) := by rw [hp]
      _ = p := g₀.inv_apply_apply p
  have huinv : g₀⁻¹ u = u := by
    calc g₀⁻¹ u = g₀⁻¹ (g₀ u) := by rw [hu]
      _ = u := g₀.inv_apply_apply u
  let f : FreeGroup X → FreeGroup X :=
    fun w ↦ @ite _ (inBranch p u w) (Classical.propDecidable _) (g₀ w) w
  let fInv : FreeGroup X → FreeGroup X :=
    fun w ↦ @ite _ (inBranch p u w) (Classical.propDecidable _) (g₀⁻¹ w) w
  have hleft : LeftInverse fInv f := fun w ↦ by
    by_cases hw : inBranch p u w
    · have hgw : inBranch p u (g₀ w) := (preserves_inBranch_of_fix g₀ hp hu w).mpr hw
      simp only [f, fInv, hw, hgw, ↓reduceIte]
      exact g₀.inv_apply_apply w
    · simp only [f, fInv, hw, ↓reduceIte]
  have hright : RightInverse fInv f := fun w ↦ by
    by_cases hw : inBranch p u w
    · have hgw : inBranch p u (g₀⁻¹ w) := (preserves_inBranch_of_fix g₀⁻¹ hpinv huinv w).mpr hw
      simp only [f, fInv, hw, hgw, ↓reduceIte]
      exact g₀.apply_inv_apply w
    · simp only [f, fInv, hw, ↓reduceIte]
  have hadj_fwd : ∀ {x y : FreeGroup X}, (freeCayleyTree X).Adj x y →
      (freeCayleyTree X).Adj (f x) (f y) := by
    intro x y hxy
    by_cases hx : inBranch p u x <;> by_cases hy : inBranch p u y
    · simp only [f, hx, hy, ↓reduceIte]; exact (g₀.map_adj).mpr hxy
    · simp only [f, hx, hy, ↓reduceIte]
      have hy' : inBranch u p y := (inBranch_or_symm hadj y).resolve_left hy
      have heq := eq_of_inBranch_adj hadj hxy hx hy'
      rw [heq.1, heq.2, hu]; exact hadj.symm
    · simp only [f, hx, hy, ↓reduceIte]
      have hx' : inBranch u p x := (inBranch_or_symm hadj x).resolve_left hx
      have heq := eq_of_inBranch_adj hadj hxy.symm hy hx'
      rw [heq.2, heq.1, hu]; exact hadj
    · simp only [f, hx, hy, ↓reduceIte]; exact hxy
  have hadj_bwd : ∀ {x y : FreeGroup X}, (freeCayleyTree X).Adj x y →
      (freeCayleyTree X).Adj (fInv x) (fInv y) := by
    intro x y hxy
    by_cases hx : inBranch p u x <;> by_cases hy : inBranch p u y
    · simp only [fInv, hx, hy, ↓reduceIte]; exact (g₀⁻¹.map_adj).mpr hxy
    · simp only [fInv, hx, hy, ↓reduceIte]
      have hy' : inBranch u p y := (inBranch_or_symm hadj y).resolve_left hy
      have heq := eq_of_inBranch_adj hadj hxy hx hy'
      rw [heq.1, heq.2, huinv]; exact hadj.symm
    · simp only [fInv, hx, hy, ↓reduceIte]
      have hx' : inBranch u p x := (inBranch_or_symm hadj x).resolve_left hx
      have heq := eq_of_inBranch_adj hadj hxy.symm hy hx'
      rw [heq.2, heq.1, huinv]; exact hadj
    · simp only [fInv, hx, hy, ↓reduceIte]; exact hxy
  let iso : freeCayleyTree X ≃g freeCayleyTree X :=
    { toEquiv := ⟨f, fInv, hleft, hright⟩
      map_rel_iff' := fun {x y} ↦
        ⟨fun h ↦ by
            have h' := hadj_bwd h
            change (freeCayleyTree X).Adj (fInv (f x)) (fInv (f y)) at h'
            rwa [hleft x, hleft y] at h',
          hadj_fwd⟩ }
  refine ⟨iso, ?_, ?_⟩
  · intro w
    change freeGroupParity X (f w) = freeGroupParity X w
    by_cases hw : inBranch p u w
    · simp only [f, hw, ↓reduceIte]; exact g₀.preserves_parity w
    · simp only [f, hw, ↓reduceIte]
  · intro w
    by_cases hw : inBranch p u w
    · have heq : localPerm (freeCayleyColor X) iso w = locPerm g₀ w := by
        refine Equiv.Perm.ext fun c ↦ ?_
        rw [localPerm_apply]
        let nbr := (freeCayleyColor X w).symm c
        have hnbr_adj : (freeCayleyTree X).Adj w nbr.1 := nbr.2
        have hfw : iso w = g₀ w := by change f w = g₀ w; simp only [f, hw, ↓reduceIte]
        have hfnbr : iso nbr.1 = g₀ nbr.1 := by
          change f nbr.1 = g₀ nbr.1
          by_cases hnbr : inBranch p u nbr.1
          · simp only [f, hnbr, ↓reduceIte]
          · simp only [f, hnbr, ↓reduceIte]
            have hnbr' : inBranch u p nbr.1 := (inBranch_or_symm hadj nbr.1).resolve_left hnbr
            have hcross := eq_of_inBranch_adj hadj hnbr_adj hw hnbr'
            rw [hcross.2, hp]
        have hc_eq : (freeCayleyColor X (iso w)) ⟨iso nbr.1, iso.map_rel_iff.mpr hnbr_adj⟩ =
            (freeCayleyColor X (g₀ w)) ⟨g₀ nbr.1, (g₀.map_adj).mpr hnbr_adj⟩ :=
          freeCayleyColor_congr _ _ hfw hfnbr
        rw [hc_eq]
        have hloc := freeCayleyColor_apply g₀ hnbr_adj
        rw [Equiv.apply_symm_apply] at hloc
        exact hloc
      rw [heq]; exact locPerm_mem g₀ w
    · have heq : localPerm (freeCayleyColor X) iso w = 1 := by
        refine Equiv.Perm.ext fun c ↦ ?_
        rw [localPerm_apply, Equiv.Perm.one_apply]
        let nbr := (freeCayleyColor X w).symm c
        have hnbr_adj : (freeCayleyTree X).Adj w nbr.1 := nbr.2
        have hfw : iso w = w := by change f w = w; simp only [f, hw, ↓reduceIte]
        have hfnbr : iso nbr.1 = nbr.1 := by
          change f nbr.1 = nbr.1
          by_cases hnbr : inBranch p u nbr.1
          · simp only [f, hnbr, ↓reduceIte]
            have hw' : inBranch u p w := (inBranch_or_symm hadj w).resolve_left hw
            have hcross := eq_of_inBranch_adj hadj hnbr_adj.symm hnbr hw'
            rw [hcross.1, hu]
          · simp only [f, hnbr, ↓reduceIte]
        have hc_eq : (freeCayleyColor X (iso w)) ⟨iso nbr.1, iso.map_rel_iff.mpr hnbr_adj⟩ =
            (freeCayleyColor X w) ⟨nbr.1, hnbr_adj⟩ :=
          freeCayleyColor_congr _ _ hfw hfnbr
        rw [hc_eq]
        exact Equiv.apply_symm_apply (freeCayleyColor X w) c
      rw [heq]; exact Subgroup.one_mem _

@[simp] lemma branchRestrict_apply_of_inBranch {p u : FreeGroup X}
    (hadj : (freeCayleyTree X).Adj p u) (g₀ : AltTreeGroup X) (hp : g₀ p = p) (hu : g₀ u = u)
    {w : FreeGroup X} (hw : inBranch p u w) :
    branchRestrict hadj g₀ hp hu w = g₀ w := by
  change (@ite _ (inBranch p u w) (Classical.propDecidable _) (g₀ w) w) = g₀ w
  simp only [hw, ↓reduceIte]

@[simp] lemma branchRestrict_apply_of_not_inBranch {p u : FreeGroup X}
    (hadj : (freeCayleyTree X).Adj p u) (g₀ : AltTreeGroup X) (hp : g₀ p = p) (hu : g₀ u = u)
    {w : FreeGroup X} (hw : ¬ inBranch p u w) :
    branchRestrict hadj g₀ hp hu w = w := by
  change (@ite _ (inBranch p u w) (Classical.propDecidable _) (g₀ w) w) = w
  simp only [hw, ↓reduceIte]

lemma branchRestrict_mem_branchStab {p u : FreeGroup X} (hadj : (freeCayleyTree X).Adj p u)
    (g₀ : AltTreeGroup X) (hp : g₀ p = p) (hu : g₀ u = u) :
    branchRestrict hadj g₀ hp hu ∈ branchStab p u :=
  fun _ hw ↦ branchRestrict_apply_of_not_inBranch hadj g₀ hp hu hw

end BranchRestrict

/-! ### 6. Geodesic-Horospherical Approximation and Propagation -/

section HorosphericalPropagation

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- **Geodesic approximation by `U⁻(a)`**: for every `r : ℕ`, there exist
`h, h' ∈ backwardHorosphericalSubgroup (hypShift x₀)` and `ε, δ ∈ ballStab X r` such that
`h * ε * h' = (hypShift x₀)⁻¹ * δ`. -/
lemma exists_backwardHorospherical_approx (hX : 3 ≤ Fintype.card X) (x₀ : X) (r : ℕ) :
    ∃ h h' ε δ : AltTreeGroup X,
      h ∈ Dynamics.backwardHorosphericalSubgroup (hypShift x₀) ∧
      h' ∈ Dynamics.backwardHorosphericalSubgroup (hypShift x₀) ∧
      ε ∈ ballStab X r ∧ δ ∈ ballStab X r ∧
      h * ε * h' = (hypShift x₀)⁻¹ * δ := by
  have hcard2 : 1 < Fintype.card X := by omega
  obtain ⟨y₀, hy₀⟩ : ∃ y₀ : X, y₀ ≠ x₀ := by
    obtain ⟨a, b, hab⟩ := Fintype.exists_pair_of_one_lt_card hcard2
    by_cases hax : a = x₀
    · exact ⟨b, hax ▸ hab.symm⟩
    · exact ⟨a, hax⟩
  let u₀ : FreeGroup X := FreeGroup.of x₀
  let v₀ : FreeGroup X := FreeGroup.of y₀
  let K : ℕ := 2 * r + 4
  let q : FreeGroup X := u₀ ^ K
  let q1 : FreeGroup X := u₀ ^ (K + 1)
  let c : FreeGroup X := u₀ ^ (K - 1)
  let c1 : FreeGroup X := u₀ ^ (K - 2)
  let c2 : FreeGroup X := u₀ ^ (K - 3)
  have hq_even : freeGroupParity X q = 1 := by
    rw [show q = u₀ ^ (2 * (r + 2)) by dsimp only [q, K]; congr 1]
    exact freeGroupParity_of_pow_two_mul x₀ (r + 2)
  have hc1_even : freeGroupParity X c1 = 1 := by
    rw [show c1 = u₀ ^ (2 * (r + 1)) by dsimp only [c1, K]; congr 1]
    exact freeGroupParity_of_pow_two_mul x₀ (r + 1)
  let e_q : AltTreeGroup X := evenTrans q hq_even
  let e_c1 : AltTreeGroup X := evenTrans c1 hc1_even
  have hq_u₀ : q * u₀ = q1 := by dsimp only [q, q1]; rw [← pow_succ]
  have hq_u₀inv : q * u₀⁻¹ = c := by
    dsimp only [q, c]
    conv_lhs => rw [show K = (K - 1) + 1 by omega]
    rw [pow_succ, mul_inv_cancel_right]
  have hc_u₀ : c * u₀ = q := by dsimp only [c, q]; rw [← pow_succ, show K - 1 + 1 = K by omega]
  have hc_u₀inv : c * u₀⁻¹ = c1 := by
    dsimp only [c, c1]
    conv_lhs => rw [show K - 1 = (K - 2) + 1 by omega]
    rw [pow_succ, mul_inv_cancel_right]
  have hc1_u₀ : c1 * u₀ = c := by
    dsimp only [c1, c]; rw [← pow_succ, show K - 2 + 1 = K - 1 by omega]
  have hc1_u₀inv : c1 * u₀⁻¹ = c2 := by
    dsimp only [c1, c2]
    conv_lhs => rw [show K - 2 = (K - 3) + 1 by omega]
    rw [pow_succ, mul_inv_cancel_right]
  have hu₀_norm : FreeGroup.norm u₀ = 1 := by simp [u₀]
  have hu₀inv_norm : FreeGroup.norm u₀⁻¹ = 1 := by rw [FreeGroup.norm_inv_eq]; exact hu₀_norm
  have hu₀inv_ne : u₀⁻¹ ≠ 1 := by
    intro h; have := congrArg FreeGroup.norm h; rw [hu₀inv_norm, FreeGroup.norm_one] at this; omega
  have hv₀_norm : FreeGroup.norm v₀ = 1 := by simp [v₀]
  have hv₀_ne_u₀ : v₀ ≠ u₀ := fun h ↦ hy₀ (FreeGroup.of_injective h)
  have hu₀inv_ne_u₀ : u₀⁻¹ ≠ u₀ := by
    intro h
    have hsq : u₀ ^ (2 : ℕ) = 1 := by rw [sq]; exact mul_eq_one_iff_eq_inv.mpr h.symm
    have := congrArg FreeGroup.norm hsq; rw [norm_of_pow, FreeGroup.norm_one] at this; omega
  have hv₀_ne_u₀inv : v₀ ≠ u₀⁻¹ := by
    intro h
    have h1 := congrArg FreeGroup.toWord h
    have h2 : v₀.toWord = [(y₀, true)] := by simp [v₀]
    have h3 : u₀⁻¹.toWord = [(x₀, false)] := by simpa [u₀] using signedGen_toWord (x₀, false)
    rw [h2, h3] at h1
    exact absurd (List.cons.inj h1).1 (by simp)
  -- Step A: `h' ∈ branchStab q1 q ≤ U⁻(a)` with `h' q = q` and `h' c = q * v₀`.
  have hadj_1_u₀inv : (freeCayleyTree X).Adj 1 u₀⁻¹ :=
    wordDist_eq_one_iff_adj.mp (by rw [wordDist_one_left]; exact hu₀inv_norm)
  have hadj_1_v₀ : (freeCayleyTree X).Adj 1 v₀ :=
    wordDist_eq_one_iff_adj.mp (by rw [wordDist_one_left]; exact hv₀_norm)
  obtain ⟨r', hr'_bs, hr'_1, hr'_u₀inv⟩ :=
    exists_rootBranchShift_map hX hu₀_norm hadj_1_u₀inv hadj_1_v₀ hu₀inv_ne_u₀ hv₀_ne_u₀
  let h' : AltTreeGroup X := e_q * r' * e_q⁻¹
  have hh'_U : h' ∈ Dynamics.backwardHorosphericalSubgroup (hypShift x₀) := by
    have hconj : h' ∈ branchStab (e_q u₀) (e_q 1) :=
      branchStab_conj_eq e_q u₀ 1 ▸ ⟨r', hr'_bs, rfl⟩
    have he1 : e_q u₀ = q1 := by change q * u₀ = q1; exact hq_u₀
    have he2 : e_q 1 = q := by change q * 1 = q; exact mul_one q
    rw [he1, he2] at hconj
    exact branchStab_pow_le_backwardHorospherical x₀ K hconj
  have hh'_q : h' q = q := by change q * r' (q⁻¹ * q) = q; rw [inv_mul_cancel, hr'_1, mul_one]
  have hh'_c : h' c = q * v₀ := by
    change q * r' (q⁻¹ * c) = q * v₀; rw [← hq_u₀inv, inv_mul_cancel_left, hr'_u₀inv]
  -- Step B: `ε ∈ ballStab X r` with `ε c = c` and `ε q = c * v₀`.
  have hc_norm : FreeGroup.norm c = K - 1 := norm_of_pow x₀ (K - 1)
  have hc_ne : c ≠ 1 := by
    intro h; have := congrArg FreeGroup.norm h; rw [hc_norm, FreeGroup.norm_one] at this; omega
  have hpc : parent c = c1 := by
    dsimp only [c, c1]; rw [show K - 1 = (K - 2) + 1 by omega]; exact parent_of_pow_succ x₀ (K - 2)
  have hadj_c_q : (freeCayleyTree X).Adj c q :=
    wordDist_eq_one_iff_adj.mp (by rw [wordDist, ← hc_u₀, inv_mul_cancel_left]; exact hu₀_norm)
  have hadj_c_cv₀ : (freeCayleyTree X).Adj c (c * v₀) :=
    wordDist_eq_one_iff_adj.mp (by rw [wordDist, inv_mul_cancel_left]; exact hv₀_norm)
  have hq_ne_pc : q ≠ parent c := by
    rw [hpc]; intro h; rw [← hc_u₀, ← hc_u₀inv] at h
    exact hu₀inv_ne_u₀ (mul_left_cancel h).symm
  have hcv₀_ne_pc : c * v₀ ≠ parent c := by
    rw [hpc]; intro h; rw [← hc_u₀inv] at h; exact hv₀_ne_u₀inv (mul_left_cancel h)
  obtain ⟨ε, _, hε_b, hε_c, hε_q⟩ :=
    exists_branchShift_map hX hc_ne hadj_c_q hadj_c_cv₀ hq_ne_pc hcv₀_ne_pc
  have hε_ball : ε ∈ ballStab X r := ballStab_antitone (by rw [hc_norm]; omega) hε_b
  -- Step C1: `h₁a ∈ branchStab q c ≤ U⁻(a)` with `h₁a c = c` and `h₁a (c * v₀) = c1`.
  have hp_u₀inv : parent u₀⁻¹ = 1 := by
    have := norm_parent_add_one hu₀inv_ne; exact FreeGroup.norm_eq_zero.mp (by omega)
  have hadj_u₀inv_v₀ : (freeCayleyTree X).Adj u₀⁻¹ (u₀⁻¹ * v₀) :=
    wordDist_eq_one_iff_adj.mp (by rw [wordDist, inv_mul_cancel_left]; exact hv₀_norm)
  have hadj_u₀inv_u₀inv : (freeCayleyTree X).Adj u₀⁻¹ (u₀⁻¹ * u₀⁻¹) :=
    wordDist_eq_one_iff_adj.mp (by rw [wordDist, inv_mul_cancel_left]; exact hu₀inv_norm)
  obtain ⟨b₁, hb₁_bs, _, hb₁_self, hb₁_map⟩ :=
    exists_branchShift_map hX hu₀inv_ne hadj_u₀inv_v₀ hadj_u₀inv_u₀inv
      (by rw [hp_u₀inv]; intro h; exact hv₀_ne_u₀ (inv_mul_eq_one.mp h).symm)
      (by rw [hp_u₀inv]; intro h; exact hu₀inv_ne_u₀ (inv_mul_eq_one.mp h).symm)
  let h₁a : AltTreeGroup X := e_q * b₁ * e_q⁻¹
  have hh₁a_U : h₁a ∈ Dynamics.backwardHorosphericalSubgroup (hypShift x₀) := by
    rw [hp_u₀inv] at hb₁_bs
    have hconj : h₁a ∈ branchStab (e_q 1) (e_q u₀⁻¹) :=
      branchStab_conj_eq e_q 1 u₀⁻¹ ▸ ⟨b₁, hb₁_bs, rfl⟩
    have he1 : e_q 1 = q := by change q * 1 = q; exact mul_one q
    have he2 : e_q u₀⁻¹ = c := by change q * u₀⁻¹ = c; exact hq_u₀inv
    rw [he1, he2] at hconj
    have h := branchStab_pow_le_backwardHorospherical x₀ (K - 1)
    rw [show K - 1 + 1 = K by omega] at h
    exact h hconj
  have hh₁a_c : h₁a c = c := by
    change q * b₁ (q⁻¹ * c) = c; rw [← hq_u₀inv, inv_mul_cancel_left, hb₁_self, hq_u₀inv]
  have hh₁a_cv₀ : h₁a (c * v₀) = c1 := by
    change q * b₁ (q⁻¹ * (c * v₀)) = c1
    rw [← hq_u₀inv, mul_assoc q u₀⁻¹ v₀, inv_mul_cancel_left, hb₁_map, ← mul_assoc, hq_u₀inv,
      hc_u₀inv]
  -- Step C2: `h₁b ∈ branchStab c c1 ≤ U⁻(a)` with `h₁b c1 = c1` and `h₁b w₂' = c2`.
  let w₂' : FreeGroup X := h₁a (ε (q * v₀))
  have hadj_q_qv₀ : (freeCayleyTree X).Adj q (q * v₀) :=
    wordDist_eq_one_iff_adj.mp (by rw [wordDist, inv_mul_cancel_left]; exact hv₀_norm)
  have hw₂'_adj : (freeCayleyTree X).Adj c1 w₂' := by
    have h1 : (freeCayleyTree X).Adj (c * v₀) (ε (q * v₀)) := by
      rw [← hε_q]; exact (ε.map_adj).mpr hadj_q_qv₀
    have h2 := (h₁a.map_adj).mpr h1; rwa [hh₁a_cv₀] at h2
  have hw₂'_ne_c : w₂' ≠ c := by
    intro h
    have h1 : ε (q * v₀) = c := h₁a.toIso.injective (h.trans hh₁a_c.symm)
    have h2 : q * v₀ = c := ε.toIso.injective (h1.trans hε_c.symm)
    rw [← hq_u₀inv] at h2; exact hv₀_ne_u₀inv (mul_left_cancel h2)
  let z' : FreeGroup X := c1⁻¹ * w₂'
  have hz'_adj : (freeCayleyTree X).Adj 1 z' := by
    have h := (leftTrans c1⁻¹).map_rel_iff.mpr hw₂'_adj
    change (freeCayleyTree X).Adj (c1⁻¹ * c1) (c1⁻¹ * w₂') at h; rwa [inv_mul_cancel] at h
  have hz'_ne_u₀ : z' ≠ u₀ := by
    intro h; apply hw₂'_ne_c
    calc w₂' = c1 * z' := by dsimp only [z']; rw [mul_inv_cancel_left]
      _ = c1 * u₀ := by rw [h]
      _ = c := hc1_u₀
  obtain ⟨r₂, hr₂_bs, hr₂_1, hr₂_z'⟩ :=
    exists_rootBranchShift_map hX hu₀_norm hz'_adj hadj_1_u₀inv hz'_ne_u₀ hu₀inv_ne_u₀
  let h₁b : AltTreeGroup X := e_c1 * r₂ * e_c1⁻¹
  have hh₁b_U : h₁b ∈ Dynamics.backwardHorosphericalSubgroup (hypShift x₀) := by
    have hconj : h₁b ∈ branchStab (e_c1 u₀) (e_c1 1) :=
      branchStab_conj_eq e_c1 u₀ 1 ▸ ⟨r₂, hr₂_bs, rfl⟩
    have he1 : e_c1 u₀ = c := by change c1 * u₀ = c; exact hc1_u₀
    have he2 : e_c1 1 = c1 := by change c1 * 1 = c1; exact mul_one c1
    rw [he1, he2] at hconj
    have h := branchStab_pow_le_backwardHorospherical x₀ (K - 2)
    rw [show K - 2 + 1 = K - 1 by omega] at h
    exact h hconj
  have hh₁b_c1 : h₁b c1 = c1 := by
    change c1 * r₂ (c1⁻¹ * c1) = c1; rw [inv_mul_cancel, hr₂_1, mul_one]
  have hh₁b_w₂' : h₁b w₂' = c2 := by
    change c1 * r₂ (c1⁻¹ * w₂') = c2
    rw [show c1⁻¹ * w₂' = z' from rfl, hr₂_z', hc1_u₀inv]
  let h₁ : AltTreeGroup X := h₁b * h₁a
  have hh₁_U : h₁ ∈ Dynamics.backwardHorosphericalSubgroup (hypShift x₀) :=
    Subgroup.mul_mem _ hh₁b_U hh₁a_U
  have hmap_q : (h₁ * ε * h') q = c1 := by
    change h₁b (h₁a (ε (h' q))) = c1; rw [hh'_q, hε_q, hh₁a_cv₀, hh₁b_c1]
  have hmap_c : (h₁ * ε * h') c = c2 := by
    change h₁b (h₁a (ε (h' c))) = c2; rw [hh'_c]; exact hh₁b_w₂'
  have hainv_q : (hypShift x₀)⁻¹ q = c1 := by
    rw [hypShift_inv_apply]; dsimp only [q, c1, u₀]
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add]; congr 1; omega
  have hainv_c : (hypShift x₀)⁻¹ c = c2 := by
    rw [hypShift_inv_apply]; dsimp only [c, c2, u₀]
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add]; congr 1; omega
  -- Step D: `h₂ := branchRestrict (c1, c2) ((hypShift x₀)⁻¹ * (h₁ * ε * h')⁻¹) ∈ U⁻(a)`.
  let g₀ : AltTreeGroup X := (hypShift x₀)⁻¹ * (h₁ * ε * h')⁻¹
  have hg₀_c1 : g₀ c1 = c1 := by
    change (hypShift x₀)⁻¹ ((h₁ * ε * h')⁻¹ c1) = c1
    conv_lhs => rw [← hmap_q]
    rw [(h₁ * ε * h').inv_apply_apply, hainv_q]
  have hg₀_c2 : g₀ c2 = c2 := by
    change (hypShift x₀)⁻¹ ((h₁ * ε * h')⁻¹ c2) = c2
    conv_lhs => rw [← hmap_c]
    rw [(h₁ * ε * h').inv_apply_apply, hainv_c]
  have hadj_c1_c2 : (freeCayleyTree X).Adj c1 c2 :=
    wordDist_eq_one_iff_adj.mp (by
      rw [wordDist, ← hc1_u₀inv, inv_mul_cancel_left]; exact hu₀inv_norm)
  let h₂ : AltTreeGroup X := branchRestrict hadj_c1_c2 g₀ hg₀_c1 hg₀_c2
  have hh₂_U : h₂ ∈ Dynamics.backwardHorosphericalSubgroup (hypShift x₀) := by
    have h := branchStab_pow_le_backwardHorospherical x₀ (K - 3)
    rw [show K - 3 + 1 = K - 2 by omega] at h
    exact h (branchRestrict_mem_branchStab hadj_c1_c2 g₀ hg₀_c1 hg₀_c2)
  let h : AltTreeGroup X := h₂ * h₁
  let δ : AltTreeGroup X := hypShift x₀ * (h * ε * h')
  have hδ_ball : δ ∈ ballStab X r := mem_ballStab_iff.mpr fun v hv ↦ by
    have hv_norm : FreeGroup.norm v ≤ r := mem_ball_iff.mp hv
    have hin_qc : inBranch q c v := by
      refine (inBranch_or_symm hadj_c_q.symm v).resolve_right fun hcq ↦ ?_
      have hcq' : inBranch (u₀ ^ (K - 1)) (u₀ ^ ((K - 1) + 1)) v := by
        simpa [c, q, show K - 1 + 1 = K by omega] using hcq
      have := norm_ge_of_inBranch_of_pow x₀ (K - 1) hcq'
      omega
    have hin_img : inBranch c1 c2 ((h₁ * ε * h') v) := by
      rw [← hmap_q, ← hmap_c]
      exact (inBranch_map (h₁ * ε * h').toIso q c v).mpr hin_qc
    have hstep : (h * ε * h') v = (hypShift x₀)⁻¹ v := by
      change h₂ ((h₁ * ε * h') v) = (hypShift x₀)⁻¹ v
      rw [branchRestrict_apply_of_inBranch hadj_c1_c2 g₀ hg₀_c1 hg₀_c2 hin_img]
      change (hypShift x₀)⁻¹ ((h₁ * ε * h')⁻¹ ((h₁ * ε * h') v)) = (hypShift x₀)⁻¹ v
      rw [(h₁ * ε * h').inv_apply_apply]
    change hypShift x₀ ((h * ε * h') v) = v
    rw [hstep, (hypShift x₀).apply_inv_apply]
  refine ⟨h, h', ε, δ, Subgroup.mul_mem _ hh₂_U hh₁_U, hh'_U, hε_ball, hδ_ball, ?_⟩
  dsimp only [δ]; group

/-- If a vector `w` in a strongly continuous unitary representation of `AltTreeGroup X` is fixed by
`backwardHorosphericalSubgroup (hypShift x₀)`, then `w` is fixed by all of `AltTreeGroup X`. -/
theorem apply_eq_self_of_forall_backwardHorospherical (hX : 3 ≤ Fintype.card X) (x₀ : X)
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {π : ContRepresentation ℂ (AltTreeGroup X) V} (hπ : π.IsUnitary)
    (hsc : π.IsJointlyContinuous) {w : V}
    (hw : ∀ u ∈ Dynamics.backwardHorosphericalSubgroup (hypShift x₀), π u w = w) :
    ∀ g : AltTreeGroup X, π g w = w := by
  let a := hypShift x₀
  have hchoose : ∀ r : ℕ, ∃ h h' ε δ : AltTreeGroup X,
      h ∈ Dynamics.backwardHorosphericalSubgroup a ∧
      h' ∈ Dynamics.backwardHorosphericalSubgroup a ∧
      ε ∈ ballStab X r ∧ δ ∈ ballStab X r ∧
      h * ε * h' = a⁻¹ * δ :=
    fun r ↦ exists_backwardHorospherical_approx hX x₀ r
  choose h h' ε δ hh hh' hε hδ heq using hchoose
  have hε_lim : Tendsto ε atTop (𝓝 1) := tendsto_one_of_eventually_ballStab fun R ↦ by
    filter_upwards [eventually_ge_atTop R] with r hr
    exact ballStab_antitone hr (hε r)
  have hδ_lim : Tendsto δ atTop (𝓝 1) := tendsto_one_of_eventually_ballStab fun R ↦ by
    filter_upwards [eventually_ge_atTop R] with r hr
    exact ballStab_antitone hr (hδ r)
  have hinner_eq (r : ℕ) : ⟪π (ε r) w, w⟫_ℂ = ⟪π a⁻¹ (π (δ r) w), w⟫_ℂ := by
    have h1 : ⟪π (h r * ε r * h' r) w, w⟫_ℂ = ⟪π (ε r) w, w⟫_ℂ := by
      rw [map_mul, map_mul]
      change ⟪π (h r) (π (ε r) (π (h' r) w)), w⟫_ℂ = ⟪π (ε r) w, w⟫_ℂ
      rw [hw (h' r) (hh' r), hπ.inner_map_left, hw (h r)⁻¹ (Subgroup.inv_mem _ (hh r))]
    have h2 : ⟪π (a⁻¹ * δ r) w, w⟫_ℂ = ⟪π a⁻¹ (π (δ r) w), w⟫_ℂ := by
      rw [map_mul]; rfl
    rw [← h1, heq r, h2]
  have hlim_lhs : Tendsto (fun r ↦ ⟪π (ε r) w, w⟫_ℂ) atTop (𝓝 ⟪w, w⟫_ℂ) := by
    have hcont : Continuous (fun g : AltTreeGroup X ↦ ⟪π g w, w⟫_ℂ) :=
      (hsc.continuous_apply w).inner continuous_const
    have h1 := (hcont.tendsto 1).comp hε_lim
    rw [map_one] at h1
    exact h1
  have hlim_rhs :
      Tendsto (fun r ↦ ⟪π a⁻¹ (π (δ r) w), w⟫_ℂ) atTop (𝓝 ⟪π a⁻¹ w, w⟫_ℂ) := by
    have hcont : Continuous (fun g : AltTreeGroup X ↦ ⟪π a⁻¹ (π g w), w⟫_ℂ) :=
      ((π a⁻¹).continuous.comp (hsc.continuous_apply w)).inner continuous_const
    have h1 := (hcont.tendsto 1).comp hδ_lim
    rw [map_one] at h1
    exact h1
  have hinner : ⟪π a⁻¹ w, w⟫_ℂ = ⟪w, w⟫_ℂ :=
    tendsto_nhds_unique (hlim_rhs.congr fun r ↦ (hinner_eq r).symm) hlim_lhs
  have hnorm_sub : ‖π a⁻¹ w - w‖ ^ 2 = 0 := by
    rw [norm_sub_sq (𝕜 := ℂ), hπ.norm_map a⁻¹ w, hinner,
      inner_self_eq_norm_sq (𝕜 := ℂ)]
    ring
  have hainv_w : π a⁻¹ w = w :=
    sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_sub))
  have ha_w : π a w = w := by
    calc π a w = π a (π a⁻¹ w) := by rw [hainv_w]
      _ = (π a * π a⁻¹) w := rfl
      _ = π (a * a⁻¹) w := by rw [← map_mul]
      _ = w := by rw [mul_inv_cancel, map_one]; rfl
  intro g
  have hmem : g ∈ Dynamics.mautnerSubgroup a :=
    (mautnerSubgroup_hypShift_eq_top hX x₀).symm ▸ Subgroup.mem_top g
  exact hπ.apply_eq_self_of_mem_mautnerSubgroup hsc hmem ha_w

end HorosphericalPropagation

/-! ### 7. Hilbert Weak Sequential Compactness and Howe–Moore Property -/

section HoweMooreTheorem

/-- Weak sequential compactness of bounded sequences in any complex Hilbert space (universe
polymorphic). -/
lemma exists_subseq_tendsto_weak_hilbert.{u} {V : Type u} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] {x : ℕ → V} {C : ℝ} (hC : 0 ≤ C)
    (hx : ∀ n, ‖x n‖ ≤ C) :
    ∃ (φ : ℕ → ℕ) (w : V), StrictMono φ ∧
      ∀ z : V, Tendsto (fun n ↦ ⟪x (φ n), z⟫_ℂ) atTop (𝓝 ⟪w, z⟫_ℂ) := by
  let S : Set (ℕ → ℂ) := Set.univ.pi fun k ↦ Metric.closedBall (0 : ℂ) (C * ‖x k‖)
  have hS_comp : IsCompact S := isCompact_univ_pi fun k ↦ isCompact_closedBall 0 (C * ‖x k‖)
  have hS_seq : IsSeqCompact S := hS_comp.isSeqCompact
  let f : ℕ → (ℕ → ℂ) := fun n k ↦ ⟪x n, x k⟫_ℂ
  have hf_mem : ∀ n, f n ∈ S := fun n k _ ↦ by
    simp only [Metric.mem_closedBall, dist_zero_right, f]
    exact (norm_inner_le_norm (x n) (x k)).trans
      (mul_le_mul_of_nonneg_right (hx n) (norm_nonneg _))
  obtain ⟨L, _, φ, hφ_mono, hφ_lim⟩ := hS_seq hf_mem
  have hlim_k (k : ℕ) : Tendsto (fun n ↦ ⟪x (φ n), x k⟫_ℂ) atTop (𝓝 (L k)) :=
    (continuous_apply k).tendsto L |>.comp hφ_lim
  let E0 : Submodule ℂ V := Submodule.span ℂ (Set.range x)
  let E : Submodule ℂ V := E0.topologicalClosure
  have hconv_E0 : ∀ y ∈ E0, ∃ l : ℂ, Tendsto (fun n ↦ ⟪x (φ n), y⟫_ℂ) atTop (𝓝 l) := by
    intro y hy
    refine Submodule.span_induction
      (p := fun y _ ↦ ∃ l : ℂ, Tendsto (fun n ↦ ⟪x (φ n), y⟫_ℂ) atTop (𝓝 l))
      ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨k, rfl⟩; exact ⟨L k, hlim_k k⟩
    · exact ⟨0, by simpa only [inner_zero_right] using tendsto_const_nhds⟩
    · intro u v _ _ ⟨lu, hu⟩ ⟨lv, hv⟩
      exact ⟨lu + lv, by simpa only [inner_add_right] using hu.add hv⟩
    · intro c u _ ⟨lu, hu⟩
      exact ⟨c * lu, by simpa only [inner_smul_right] using hu.const_mul c⟩
  have hcauchy_E : ∀ y : E, CauchySeq (fun n ↦ ⟪x (φ n), (y : V)⟫_ℂ) := by
    intro y
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hpos : 0 < ε / (3 * (C + 1)) := by positivity
    have hy_clos : (y : V) ∈ closure (E0 : Set V) := y.2
    obtain ⟨y₀, hy₀, hdist⟩ := Metric.mem_closure_iff.mp hy_clos (ε / (3 * (C + 1))) hpos
    obtain ⟨l₀, hl₀⟩ := hconv_E0 y₀ hy₀
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hl₀.cauchySeq (ε / 3) (by positivity)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hdiff : ⟪x (φ m), (y : V)⟫_ℂ - ⟪x (φ n), (y : V)⟫_ℂ =
        ⟪x (φ m), (y : V) - y₀⟫_ℂ + (⟪x (φ m), y₀⟫_ℂ - ⟪x (φ n), y₀⟫_ℂ) +
        ⟪x (φ n), y₀ - (y : V)⟫_ℂ := by
      rw [inner_sub_right, inner_sub_right]; ring
    have h1 : ‖⟪x (φ m), (y : V) - y₀⟫_ℂ‖ ≤ C * dist (y : V) y₀ := by
      rw [dist_eq_norm]
      exact (norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (hx (φ m)) (norm_nonneg _))
    have h2 : ‖⟪x (φ n), y₀ - (y : V)⟫_ℂ‖ ≤ C * dist (y : V) y₀ := by
      rw [dist_comm, dist_eq_norm]
      exact (norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (hx (φ n)) (norm_nonneg _))
    have h3 : C * dist (y : V) y₀ < ε / 3 := by
      have hd0 : 0 ≤ dist (y : V) y₀ := dist_nonneg
      calc C * dist (y : V) y₀ ≤ (C + 1) * dist (y : V) y₀ := by nlinarith
        _ < (C + 1) * (ε / (3 * (C + 1))) := by gcongr
        _ = ε / 3 := by field_simp
    have hmid : ‖⟪x (φ m), y₀⟫_ℂ - ⟪x (φ n), y₀⟫_ℂ‖ < ε / 3 := by
      simpa only [dist_eq_norm] using hN m hm n hn
    have htri := norm_add_le (⟪x (φ m), (y : V) - y₀⟫_ℂ)
      (⟪x (φ m), y₀⟫_ℂ - ⟪x (φ n), y₀⟫_ℂ)
    have htri2 := norm_add_le
      (⟪x (φ m), (y : V) - y₀⟫_ℂ + (⟪x (φ m), y₀⟫_ℂ - ⟪x (φ n), y₀⟫_ℂ))
      (⟪x (φ n), y₀ - (y : V)⟫_ℂ)
    rw [dist_eq_norm, hdiff]
    linarith
  have hconv_E :
      ∀ y : E, ∃ l : ℂ, Tendsto (fun n ↦ ⟪x (φ n), (y : V)⟫_ℂ) atTop (𝓝 l) :=
    fun y ↦ cauchySeq_tendsto_of_complete (hcauchy_E y)
  choose ℓ hℓ using hconv_E
  let ℓ_lin : E →ₗ[ℂ] ℂ :=
    { toFun := ℓ
      map_add' := fun u v ↦ by
        have hsum :
            Tendsto (fun n ↦ ⟪x (φ n), (u : V) + (v : V)⟫_ℂ) atTop (𝓝 (ℓ u + ℓ v)) := by
          simpa only [inner_add_right] using (hℓ u).add (hℓ v)
        exact tendsto_nhds_unique (hℓ (u + v)) hsum
      map_smul' := fun c u ↦ by
        have hsm :
            Tendsto (fun n ↦ ⟪x (φ n), c • (u : V)⟫_ℂ) atTop (𝓝 (c * ℓ u)) := by
          simpa only [inner_smul_right] using (hℓ u).const_mul c
        exact tendsto_nhds_unique (hℓ (c • u)) hsm }
  let ℓ_cont : StrongDual ℂ E := ℓ_lin.mkContinuous C fun y ↦ by
    have hnorm_lim :
        Tendsto (fun n ↦ ‖⟪x (φ n), (y : V)⟫_ℂ‖) atTop (𝓝 ‖ℓ y‖) :=
      (continuous_norm.tendsto _).comp (hℓ y)
    refine le_of_tendsto hnorm_lim (Eventually.of_forall fun n ↦ ?_)
    exact (norm_inner_le_norm (x (φ n)) (y : V)).trans
      (mul_le_mul_of_nonneg_right (hx (φ n)) (norm_nonneg _))
  have _ : CompleteSpace E := E0.isClosed_topologicalClosure.completeSpace_coe
  let wE : E := (InnerProductSpace.toDual ℂ E).symm ℓ_cont
  refine ⟨φ, (wE : V), hφ_mono, fun z ↦ ?_⟩
  let zE : E := E.orthogonalProjectionOnto z
  have hmem_E (n : ℕ) : x n ∈ E :=
    E0.le_topologicalClosure (Submodule.subset_span ⟨n, rfl⟩)
  have heq_n (n : ℕ) : ⟪x (φ n), z⟫_ℂ = ⟪x (φ n), (zE : V)⟫_ℂ :=
    (Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left ⟨x (φ n), hmem_E (φ n)⟩ z).symm
  have heq_w : ⟪(wE : V), z⟫_ℂ = ℓ zE := by
    have h1 := (Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left wE z).symm
    have h2 : ⟪wE, zE⟫_ℂ = ℓ zE := by
      have := InnerProductSpace.toDual_apply_apply (𝕜 := ℂ) (x := wE) (y := zE)
      change ⟪wE, zE⟫_ℂ = ℓ_cont zE
      rw [← this]
      simp [wE]
    exact h1.trans h2
  rw [heq_w]
  simpa only [heq_n] using hℓ zE

/-- **Howe–Moore theorem for `AltTreeGroup X`** (`3 ≤ Fintype.card X`): every strongly
continuous unitary representation of `AltTreeGroup X` on a complex Hilbert space (in any
universe `u`) with trivial invariant subspace has `C₀` matrix coefficients. -/
theorem hasHoweMooreProperty.{u} {X : Type*} [Fintype X] [DecidableEq X]
    (hX : 3 ≤ Fintype.card X) :
    ContRepresentation.HasHoweMooreProperty.{u} ℂ (AltTreeGroup X) := by
  have hne : Nonempty X := Fintype.card_pos_iff.mp (by omega)
  let x₀ : X := Classical.arbitrary X
  let a : AltTreeGroup X := hypShift x₀
  rw [ContRepresentation.hasHoweMooreProperty_iff]
  intro V _ _ _ π hπ hsc hinv
  rw [ContRepresentation.hasC0MatrixCoeffs_iff_forall_pos_exists_isCompact]
  intro v w ε hε
  by_contra hcontra
  simp only [not_exists, not_and, Classical.not_forall, not_lt] at hcontra
  have hseq : ∀ N : ℕ, ∃ g : AltTreeGroup X,
      ¬ (FreeGroup.norm (g 1) ≤ 2 * N) ∧ ε ≤ ‖⟪π g v, w⟫_ℂ‖ := fun N ↦ by
    obtain ⟨g, hgnot, hge⟩ := hcontra _ (isCompact_norm_one_le hX x₀ N)
    exact ⟨g, hgnot, hge⟩
  choose g hg_out hg_ge using hseq
  have hcartan (N : ℕ) := exists_cartan_decomp hX x₀ (g N)
  choose k₁ k₂ m hk₁ hk₂ hg_eq hg_norm using hcartan
  have hm_tendsto : Tendsto m atTop atTop := tendsto_atTop_atTop.mpr fun B ↦ ⟨B, fun N hN ↦ by
    have h1 := hg_out N
    have h2 := hg_norm N
    omega⟩
  let KK : Set (AltTreeGroup X × AltTreeGroup X) :=
    (ballStab X 0 : Set (AltTreeGroup X)) ×ˢ (ballStab X 0 : Set (AltTreeGroup X))
  have hKK_seq : IsSeqCompact KK :=
    (isCompact_ballStab_zero.prod isCompact_ballStab_zero).isSeqCompact
  obtain ⟨⟨k₁₀, k₂₀⟩, _, ψ, hψ_mono, hψ_lim⟩ :=
    hKK_seq (show ∀ N, (k₁ N, k₂ N) ∈ KK from fun N ↦ ⟨hk₁ N, hk₂ N⟩)
  have hk₁_lim : Tendsto (fun j ↦ k₁ (ψ j)) atTop (𝓝 k₁₀) :=
    (continuous_fst.tendsto _).comp hψ_lim
  have hk₂_lim : Tendsto (fun j ↦ k₂ (ψ j)) atTop (𝓝 k₂₀) :=
    (continuous_snd.tendsto _).comp hψ_lim
  let y : ℕ → V := fun j ↦ π (a ^ m (ψ j)) (π k₂₀ v)
  have hy_bound (j : ℕ) : ‖y j‖ ≤ ‖v‖ := by
    dsimp only [y]
    rw [hπ.norm_map, hπ.norm_map]
  obtain ⟨φ, u, hφ_mono, hu_weak⟩ :=
    exists_subseq_tendsto_weak_hilbert (norm_nonneg v) hy_bound
  let idx : ℕ → ℕ := fun j ↦ ψ (φ j)
  let s : ℕ → ℕ := fun j ↦ m (idx j)
  have hs_tendsto : Tendsto s atTop atTop :=
    hm_tendsto.comp (hψ_mono.tendsto_atTop.comp hφ_mono.tendsto_atTop)
  have hu_bwd : ∀ h ∈ Dynamics.backwardHorosphericalSubgroup a, π h u = u := by
    intro h hh
    have hh' : h ∈ Dynamics.forwardHorosphericalSubgroup a⁻¹ := by
      rwa [Dynamics.forwardHorosphericalSubgroup_inv]
    refine hπ.apply_eq_self_of_tendsto_weak_pow_inv (v := π k₂₀ v) hsc hh' hs_tendsto (fun z ↦ ?_)
    have heq_fn : (fun j ↦ ⟪π ((a⁻¹ ^ s j)⁻¹) (π k₂₀ v), z⟫_ℂ) =
        fun j ↦ ⟪y (φ j), z⟫_ℂ := by
      funext j
      rw [inv_pow, inv_inv]
    rw [heq_fn]
    exact hu_weak z
  have hu_all : ∀ q : AltTreeGroup X, π q u = u :=
    apply_eq_self_of_forall_backwardHorospherical hX x₀ hπ hsc hu_bwd
  have hu_inv : u ∈ π.invariants := (π.mem_invariants u).mpr hu_all
  have hu_zero : u = 0 := by rw [hinv, Submodule.mem_bot] at hu_inv; exact hu_inv
  have hlim_main : Tendsto (fun j ↦ ⟪y (φ j), π k₁₀⁻¹ w⟫_ℂ) atTop (𝓝 0) := by
    simpa [hu_zero] using hu_weak (π k₁₀⁻¹ w)
  have hk₂_v : Tendsto (fun j ↦ ‖π (k₂ (idx j)) v - π k₂₀ v‖) atTop (𝓝 0) := by
    rw [← tendsto_iff_norm_sub_tendsto_zero]
    exact ((hsc.continuous_apply v).tendsto k₂₀).comp (hk₂_lim.comp hφ_mono.tendsto_atTop)
  have hk₁_w :
      Tendsto (fun j ↦ ‖π (k₁ (idx j))⁻¹ w - π k₁₀⁻¹ w‖) atTop (𝓝 0) := by
    rw [← tendsto_iff_norm_sub_tendsto_zero]
    have hinv_lim : Tendsto (fun j ↦ (k₁ (idx j))⁻¹) atTop (𝓝 k₁₀⁻¹) :=
      (continuous_inv.tendsto k₁₀).comp (hk₁_lim.comp hφ_mono.tendsto_atTop)
    exact ((hsc.continuous_apply w).tendsto k₁₀⁻¹).comp hinv_lim
  have hdiff_lim :
      Tendsto (fun j ↦ ⟪π (g (idx j)) v, w⟫_ℂ - ⟪y (φ j), π k₁₀⁻¹ w⟫_ℂ)
        atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun j ↦ ?_)
      (by simpa using (hk₂_v.mul_const ‖w‖).add (hk₁_w.const_mul ‖v‖))
    have hsplit : ⟪π (g (idx j)) v, w⟫_ℂ - ⟪y (φ j), π k₁₀⁻¹ w⟫_ℂ =
        ⟪π (a ^ s j) (π (k₂ (idx j)) v - π k₂₀ v), π (k₁ (idx j))⁻¹ w⟫_ℂ +
        ⟪y (φ j), π (k₁ (idx j))⁻¹ w - π k₁₀⁻¹ w⟫_ℂ := by
      have hg_inner : ⟪π (g (idx j)) v, w⟫_ℂ =
          ⟪π (a ^ s j) (π (k₂ (idx j)) v), π (k₁ (idx j))⁻¹ w⟫_ℂ := by
        rw [hg_eq (idx j), map_mul, map_mul]
        change ⟪π (k₁ (idx j)) (π (a ^ s j) (π (k₂ (idx j)) v)), w⟫_ℂ = _
        rw [hπ.inner_map_left]
      rw [hg_inner, map_sub, inner_sub_left, inner_sub_right]
      dsimp only [y, s, idx]
      ring
    rw [hsplit]
    have h1 := norm_add_le
      (⟪π (a ^ s j) (π (k₂ (idx j)) v - π k₂₀ v), π (k₁ (idx j))⁻¹ w⟫_ℂ)
      (⟪y (φ j), π (k₁ (idx j))⁻¹ w - π k₁₀⁻¹ w⟫_ℂ)
    have h2 := norm_inner_le_norm (𝕜 := ℂ)
      (π (a ^ s j) (π (k₂ (idx j)) v - π k₂₀ v)) (π (k₁ (idx j))⁻¹ w)
    have h3 := norm_inner_le_norm (𝕜 := ℂ) (y (φ j)) (π (k₁ (idx j))⁻¹ w - π k₁₀⁻¹ w)
    rw [hπ.norm_map, hπ.norm_map] at h2
    have hy_eq : ‖y (φ j)‖ = ‖v‖ := by dsimp only [y]; rw [hπ.norm_map, hπ.norm_map]
    rw [hy_eq] at h3
    linarith
  have hlim_g : Tendsto (fun j ↦ ‖⟪π (g (idx j)) v, w⟫_ℂ‖) atTop (𝓝 0) := by
    have h0 : Tendsto (fun j ↦ ⟪π (g (idx j)) v, w⟫_ℂ) atTop (𝓝 0) := by
      simpa using hdiff_lim.add hlim_main
    have h1 := h0.norm
    rwa [norm_zero] at h1
  have hle0 : ε ≤ 0 := ge_of_tendsto' hlim_g (fun j ↦ hg_ge (idx j))
  linarith

end HoweMooreTheorem

end AltTreeGroup
end Group.BurgerMozes
