/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.HyperplaneArrangement.AdditionDeletion

import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The Multiple Addition Theorem and MAT-Free Hyperplane Arrangements

Over an arbitrary field `K` and finite-dimensional `K`-vector space `V`, establishes the Multiple
Addition Theorem of Abe, Barakat, Cuntz, Hoge, and Terao (*J. Eur. Math. Soc.* **18** (2016),
1339–1348) and the theory of MAT-partitions and MAT-free central hyperplane arrangements of Cuntz
and Mücksch (*Electron. J. Combin.* **27**(1) (2020), #P1.28) under standard Lean axioms.

## Main declarations

- **Exponent extrema**: `maxExponent`, `maxExponentMultiplicity`.
- **Multiple addition**: `IsMATStep`, `IsMATStep.card_le_maxExponentMultiplicity`,
  `IsMATStep.isFreeCentral_disjUnion`, `IsMATStep.exponents_disjUnion`, `multiple_addition`.
- **MAT-freeness**: `matPrefix`, `IsMATPartition`, `IsMATFree`, `matDualExponents`,
  `IsMATPartition.card_zero_gt_one`, `IsMATPartition.isFreeCentral`, `IsMATFree.isFreeCentral`.
- **Witnesses**: `isMATFree_coordPlanesCentral`, `threeLinesCentral`,
  `isMATFree_threeLinesCentral`, `not_isMATFree_genericFourPlanesCentral`,
  `exists_not_exponents_shift_without_center_cond`.
-/

public section
universe u v w
namespace HyperplaneArrangement

open scoped LinearAlgebra.Projectivization Finset
open Module (Dual finrank)
open MvPolynomial (C X)
open PaperLib.Projectivization (hyperplane hyperplane_mk hyperplane_injective
  mem_hyperplane_iff_rep)

/-! ### 1. Maximum exponent and multiplicity on exponent multisets -/
section MaxExponent
/-- The maximum element of a finite multiset of natural numbers (`0` on the empty multiset). -/
def maxExponent (E : Multiset ℕ) : ℕ := E.toFinset.sup id
lemma maxExponent_def (E : Multiset ℕ) : maxExponent E = E.toFinset.sup id := by rfl
@[simp, grind =] theorem maxExponent_zero : maxExponent 0 = 0 := by simp [maxExponent_def]
@[simp] theorem maxExponent_le_iff {E : Multiset ℕ} {m : ℕ} :
    maxExponent E ≤ m ↔ ∀ d ∈ E, d ≤ m := by simp [maxExponent_def]
/-- Every element of `E` is bounded above by `maxExponent E`. -/
theorem le_maxExponent_of_mem {E : Multiset ℕ} {d : ℕ} (hd : d ∈ E) : d ≤ maxExponent E :=
  maxExponent_le_iff.mp le_rfl d hd
/-- For any nonempty multiset `E`, `maxExponent E` belongs to `E`. -/
theorem maxExponent_mem_of_ne_zero {E : Multiset ℕ} (hne : E ≠ 0) : maxExponent E ∈ E := by
  obtain ⟨d, hd, hsup⟩ :=
    Finset.exists_mem_eq_sup E.toFinset (Multiset.toFinset_nonempty.mpr hne) id
  rw [maxExponent_def, hsup]; exact Multiset.mem_toFinset.mp hd
@[simp] theorem maxExponent_eq_zero_iff {E : Multiset ℕ} : maxExponent E = 0 ↔ ∀ d ∈ E, d = 0 :=
  by simpa [Nat.le_zero] using maxExponent_le_iff (E := E) (m := 0)
@[simp] theorem maxExponent_singleton (d : ℕ) : maxExponent {d} = d := by simp [maxExponent_def]
/-- `maxExponent` distributes over multiset addition as `max`. -/
theorem maxExponent_add (E₁ E₂ : Multiset ℕ) :
    maxExponent (E₁ + E₂) = max (maxExponent E₁) (maxExponent E₂) := by
  simp [maxExponent_def, Multiset.toFinset_add, Finset.sup_union]
/-- On a nonempty constant multiset `Multiset.replicate n d`, `maxExponent` equals `d`. -/
theorem maxExponent_replicate {n : ℕ} (hn : n ≠ 0) (d : ℕ) :
    maxExponent (Multiset.replicate n d) = d :=
  le_antisymm (maxExponent_le_iff.mpr fun _ hx ↦ (Multiset.eq_of_mem_replicate hx).le)
    (le_maxExponent_of_mem (Multiset.mem_replicate.mpr ⟨hn, rfl⟩))
/-- The multiplicity of `maxExponent E` in `E`. -/
def maxExponentMultiplicity (E : Multiset ℕ) : ℕ := E.count (maxExponent E)
lemma maxExponentMultiplicity_def (E : Multiset ℕ) :
    maxExponentMultiplicity E = E.count (maxExponent E) := by rfl
@[simp, grind =] theorem maxExponentMultiplicity_zero : maxExponentMultiplicity 0 = 0 := by
  simp [maxExponentMultiplicity_def]
/-- Any nonempty multiset of natural numbers has positive maximum-exponent multiplicity. -/
theorem maxExponentMultiplicity_pos_of_ne_zero {E : Multiset ℕ} (hne : E ≠ 0) :
    0 < maxExponentMultiplicity E := Multiset.count_pos.mpr (maxExponent_mem_of_ne_zero hne)
/-- `maxExponent` of `E₀ + Multiset.replicate p e` (`p > 0`, all `d ∈ E₀` `< e`) equals `e`. -/
theorem maxExponent_eq_of_replicate_add {E₀ : Multiset ℕ} {p e : ℕ} (hp : 0 < p)
    (hE₀ : ∀ d ∈ E₀, d < e) : maxExponent (E₀ + Multiset.replicate p e) = e := by
  rw [maxExponent_add, maxExponent_replicate hp.ne', max_eq_right_iff, maxExponent_le_iff]
  exact fun d hd ↦ (hE₀ d hd).le
/-- Multiplicity of `maxExponent` in `E₀ + Multiset.replicate p e` (`p > 0`, `E₀ < e`) is `p`. -/
theorem maxExponentMultiplicity_eq_of_replicate_add {E₀ : Multiset ℕ} {p e : ℕ} (hp : 0 < p)
    (hE₀ : ∀ d ∈ E₀, d < e) : maxExponentMultiplicity (E₀ + Multiset.replicate p e) = p := by
  rw [maxExponentMultiplicity_def, maxExponent_eq_of_replicate_add hp hE₀, Multiset.count_add,
    Multiset.count_replicate_self, Multiset.count_eq_zero.mpr (fun h ↦ (hE₀ e h).false), zero_add]
end MaxExponent

/-! ### 2. Restriction insert identity and Multiple Addition steps -/
section MATStep
section BasicStep
variable {K : Type u} [Field K] {V : Type v} [AddCommGroup V] [Module K V]
/-- Inserting `H` into `A` does not change the restriction of `A` to `H`. -/
@[simp, grind =] theorem restrictCentral_insert_self [DecidableEq (ℙ K (Dual K V))]
    (A : Finset (ℙ K (Dual K V))) (H : ℙ K (Dual K V)) :
    restrictCentral (insert H A) H = restrictCentral A H := by
  ext K'; simp only [mem_restrictCentral_iff, Finset.mem_insert]
  exact ⟨fun ⟨H', hH', hne, hK'⟩ ↦ ⟨H', hH'.resolve_left hne, hne, hK'⟩,
    fun ⟨H', hH', hne, hK'⟩ ↦ ⟨H', Or.inr hH', hne, hK'⟩⟩
/-- Restricting `insert H A` to `H` produces at most `A.card` hyperplanes. -/
theorem card_restrictCentral_insert_le [DecidableEq (ℙ K (Dual K V))]
    (A : Finset (ℙ K (Dual K V))) (H : ℙ K (Dual K V)) :
    (restrictCentral (insert H A) H).card ≤ A.card := by
  rw [restrictCentral_insert_self]; exact card_restrictCentral_le A H
private lemma center_mapCentral_subset_biUnion_iff {W : Type w} [AddCommGroup W] [Module K W]
    (e : V ≃ₗ[K] W) (A' S : Finset (ℙ K (Dual K V))) :
    ((center (mapCentral e S) : Set W) ⊆ ⋃ H' ∈ mapCentral e A', (hyperplane H' : Set W)) ↔
      ((center S : Set V) ⊆ ⋃ H ∈ A', (hyperplane H : Set V)) := by
  rw [center_mapCentral]; refine ⟨fun h v hv ↦ ?_, fun h w hw ↦ ?_⟩
  · have hw := h (Submodule.mem_map_of_mem hv)
    simp only [Set.mem_iUnion, SetLike.mem_coe, mem_mapCentral_iff_exists] at hw
    obtain ⟨_, ⟨H, hHA', rfl⟩, hvH⟩ := hw; rw [hyperplane_mapDual, Submodule.mem_map_equiv] at hvH
    exact Set.mem_biUnion hHA' (by simpa using hvH)
  · obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.mp hw
    have hvU := h hv; simp only [Set.mem_iUnion, SetLike.mem_coe] at hvU
    obtain ⟨H, hHA', hvH⟩ := hvU; refine Set.mem_biUnion ((mem_mapCentral_iff_exists e).mpr
      ⟨H, hHA', rfl⟩) (by rw [hyperplane_mapDual]; exact Submodule.mem_map_of_mem hvH)
end BasicStep
section FiniteDimStep
variable {K : Type u} [Field K] {V : Type v} [AddCommGroup V] [Module K V] [Module.Finite K V]
  {W : Type w} [AddCommGroup W] [Module K W] [Module.Finite K W]
/-- `IsMATStep A' S` asserts that `A'` is a free central arrangement disjoint from `S` satisfying
`rank S = S.card`, `center S ⊈ ⋃ H ∈ A', hyperplane H`, and
`A'.card - (restrictCentral A' H).card = maxExponent (exponents A')` for every `H ∈ S`. -/
def IsMATStep (A' S : Finset (ℙ K (Dual K V))) : Prop :=
  IsFreeCentral A' ∧ Disjoint A' S ∧ rank S = S.card ∧
    ¬ ((center S : Set V) ⊆ ⋃ H ∈ A', (hyperplane H : Set V)) ∧
    (∀ H ∈ S, A'.card - (restrictCentral A' H).card = maxExponent (exponents A'))
lemma isMATStep_def (A' S : Finset (ℙ K (Dual K V))) :
    IsMATStep A' S ↔ IsFreeCentral A' ∧ Disjoint A' S ∧ rank S = S.card ∧
      ¬ ((center S : Set V) ⊆ ⋃ H ∈ A', (hyperplane H : Set V)) ∧
      (∀ H ∈ S, A'.card - (restrictCentral A' H).card = maxExponent (exponents A')) := by rfl
/-- Equivalent characterization of `IsMATStep` written with `restrictCentral (insert H A') H`. -/
theorem isMATStep_iff_insert [DecidableEq (ℙ K (Dual K V))] (A' S : Finset (ℙ K (Dual K V))) :
    IsMATStep A' S ↔ IsFreeCentral A' ∧ Disjoint A' S ∧ rank S = S.card ∧
      ¬ ((center S : Set V) ⊆ ⋃ H ∈ A', (hyperplane H : Set V)) ∧
      (∀ H ∈ S, A'.card - (restrictCentral (insert H A') H).card =
        maxExponent (exponents A')) := by simp [isMATStep_def]
namespace IsMATStep
variable {A' S : Finset (ℙ K (Dual K V))}
/-- The base arrangement `A'` of a multiple addition step is free. -/
theorem isFreeCentral_left (h : IsMATStep A' S) : IsFreeCentral A' := h.1
/-- The base arrangement `A'` and added block `S` of a multiple addition step are disjoint. -/
theorem disjoint (h : IsMATStep A' S) : Disjoint A' S := h.2.1
/-- The added block `S` of a multiple addition step has full rank `S.card`. -/
theorem rank_eq_card (h : IsMATStep A' S) : rank S = S.card := h.2.2.1
/-- In a multiple addition step, `center S` is not contained in `⋃ H ∈ A', hyperplane H`. -/
theorem not_center_subset_iUnion (h : IsMATStep A' S) :
    ¬ ((center S : Set V) ⊆ ⋃ H ∈ A', (hyperplane H : Set V)) := h.2.2.2.1
/-- Multiplicity difference identity for each hyperplane `H ∈ S` in a multiple addition step. -/
theorem card_sub_card_restrictCentral (h : IsMATStep A' S) {H : ℙ K (Dual K V)} (hH : H ∈ S) :
    A'.card - (restrictCentral A' H).card = maxExponent (exponents A') := h.2.2.2.2 H hH
/-- Multiplicity difference identity using `insert H A'` for each `H ∈ S`. -/
theorem card_sub_card_restrictCentral_insert [DecidableEq (ℙ K (Dual K V))] (h : IsMATStep A' S)
    {H : ℙ K (Dual K V)} (hH : H ∈ S) :
    A'.card - (restrictCentral (insert H A') H).card = maxExponent (exponents A') := by
  simpa using h.card_sub_card_restrictCentral hH
end IsMATStep
/-- `IsMATStep` is invariant under linear equivalences of ambient spaces. -/
theorem isMATStep_mapCentral_iff (e : V ≃ₗ[K] W) (A' S : Finset (ℙ K (Dual K V))) :
    IsMATStep (mapCentral e A') (mapCentral e S) ↔ IsMATStep A' S := by
  rw [isMATStep_def, isMATStep_def, isFreeCentral_mapCentral_iff, rank_mapCentral,
    card_mapCentral, exponents_mapCentral, mapCentral_def, mapCentral_def, Finset.disjoint_map,
    ← mapCentral_def, ← mapCentral_def, not_congr (center_mapCentral_subset_biUnion_iff e A' S)]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ ⟨fun h H hH ↦ ?_, fun h H' hH' ↦ ?_⟩
  · have h' := h (mapDual e H) ((mem_mapCentral_iff_exists e).mpr ⟨H, hH, rfl⟩)
    rwa [card_mapCentral, restrictCentral_mapCentral, card_mapCentral] at h'
  · obtain ⟨H, hH, rfl⟩ := (mem_mapCentral_iff_exists e).mp hH'
    rw [card_mapCentral, restrictCentral_mapCentral, card_mapCentral]; exact h H hH
/-- `IsMATStep A' S` fails whenever `center S` lies in the union of hyperplanes of `A'`. -/
theorem not_isMATStep_of_subset_union {A' S : Finset (ℙ K (Dual K V))}
    (hsub : (center S : Set V) ⊆ ⋃ H ∈ A', (hyperplane H : Set V)) : ¬ IsMATStep A' S :=
  fun h ↦ h.not_center_subset_iUnion hsub
end FiniteDimStep
end MATStep

/-! ### 3. Proof of the Multiple Addition Theorem -/

section MultipleAdditionProof
private abbrev Poly (K : Type*) [Field K] (m : ℕ) := MvPolynomial (Fin m) K
private abbrev Der (K : Type*) [Field K] (m : ℕ) :=
  Derivation K (MvPolynomial (Fin m) K) (MvPolynomial (Fin m) K)
private abbrev Arr (K : Type*) [Field K] (m : ℕ) := Finset (ℙ K (Dual K (Fin m → K)))
private lemma projCoord_ne_zero (K : Type*) [Field K] {m : ℕ} (i : Fin m) :
    (LinearMap.proj (R := K) (φ := fun _ : Fin m ↦ K) i : Dual K (Fin m → K)) ≠ 0 :=
  fun h ↦ by simpa [Pi.single_eq_same] using LinearMap.congr_fun h (Pi.single i 1)
private def projCoordHyperplane (K : Type*) [Field K] {m : ℕ} (i : Fin m) :
    ℙ K (Dual K (Fin m → K)) :=
  Projectivization.mk K (LinearMap.proj (R := K) i) (projCoord_ne_zero K i)
private lemma hyperplane_projCoordHyperplane (K : Type*) [Field K] {m : ℕ} (i : Fin m) :
    hyperplane (projCoordHyperplane K i) =
      LinearMap.ker (LinearMap.proj (R := K) (φ := fun _ : Fin m ↦ K) i) :=
  hyperplane_mk (projCoord_ne_zero K i)
private lemma projCoordHyperplane_injective (K : Type*) [Field K] {m : ℕ} :
    Function.Injective (projCoordHyperplane K (m := m)) := fun i₁ i₂ h ↦ by
  by_contra hne
  have hin : (Pi.single i₂ 1 : Fin m → K) ∈ hyperplane (projCoordHyperplane K i₁) := by
    simp [hyperplane_projCoordHyperplane, Pi.single_eq_of_ne hne]
  rw [h] at hin; simp [hyperplane_projCoordHyperplane] at hin
private def swapCoordEquiv (K : Type*) [Field K] {n : ℕ} (i : Fin (n + 1)) :
    (Fin (n + 1) → K) ≃ₗ[K] (Fin (n + 1) → K) :=
  LinearEquiv.funCongrLeft K K (Equiv.swap (0 : Fin (n + 1)) i)
private lemma swapCoordEquiv_symm (K : Type*) [Field K] {n : ℕ} (i : Fin (n + 1)) :
    (swapCoordEquiv K i).symm = swapCoordEquiv K i := by ext x k; simp [swapCoordEquiv]
private lemma mapDual_swapCoordEquiv_projCoord (K : Type*) [Field K] {n : ℕ} (i : Fin (n + 1)) :
    mapDual (swapCoordEquiv K i) (projCoordHyperplane K i) = projZeroHyperplane K n := by
  apply hyperplane_injective; ext w
  simp [hyperplane_mapDual, hyperplane_projCoordHyperplane, hyperplane_projZeroHyperplane,
    Submodule.mem_map_equiv, swapCoordEquiv]
private lemma coordAlgEquiv_swapCoordEquiv_X {K : Type*} [Field K] {n : ℕ} (i k : Fin (n + 1)) :
    coordAlgEquiv (swapCoordEquiv K i) (X k) = X (Equiv.swap (0 : Fin (n + 1)) i k) := by
  rw [coordAlgEquiv_X, swapCoordEquiv_symm]
  have hlin : (LinearMap.proj (R := K) (φ := fun _ : Fin (n + 1) ↦ K) k).comp
      (swapCoordEquiv K i).toLinearMap =
      LinearMap.proj (R := K) (Equiv.swap (0 : Fin (n + 1)) i k) := by
    ext x; simp [swapCoordEquiv]
  rw [hlin, linearPoly_proj]
private noncomputable def embedWithoutCoord {K : Type*} [Field K] {n : ℕ} (i : Fin (n + 1)) :
    Poly K n →ₐ[K] Poly K (n + 1) :=
  (coordAlgEquiv (swapCoordEquiv K i)).toAlgHom.comp (MvPolynomial.rename Fin.succ)
private lemma embedWithoutCoord_injective {K : Type*} [Field K] {n : ℕ} (i : Fin (n + 1)) :
    Function.Injective (embedWithoutCoord (K := K) i) :=
  (coordAlgEquiv (swapCoordEquiv K i)).injective.comp
    (MvPolynomial.rename_injective _ (Fin.succ_injective n))
private lemma embedWithoutCoord_isHomogeneous {K : Type*} [Field K] {n d : ℕ} (i : Fin (n + 1))
    {p : Poly K n} (hp : p.IsHomogeneous d) :
    (embedWithoutCoord (K := K) i p).IsHomogeneous d := by
  have hren_eq : MvPolynomial.rename Fin.succ p =
      MvPolynomial.aeval (fun j : Fin n ↦ (X j.succ : Poly K (n + 1))) p :=
    AlgHom.congr_fun (by ext j; simp) p
  have hren : (MvPolynomial.rename Fin.succ p).IsHomogeneous d := by
    rw [hren_eq]; simpa only [one_mul] using hp.aeval
      (fun j ↦ (X j.succ : Poly K (n + 1))) fun j ↦ MvPolynomial.isHomogeneous_X K j.succ
  exact coordAlgEquiv_isHomogeneous (swapCoordEquiv K i) hren
private noncomputable def killCoord {K : Type*} [Field K] {n : ℕ} (i : Fin (n + 1)) :
    Poly K (n + 1) →ₐ[K] Poly K (n + 1) :=
  (embedWithoutCoord (K := K) i).comp
    (evalZeroAlgHom.comp (coordAlgEquiv (swapCoordEquiv K i)).toAlgHom)
private lemma killCoord_X_self {K : Type*} [Field K] {n : ℕ} (i : Fin (n + 1)) :
    killCoord (K := K) i (X i) = 0 := by
  change embedWithoutCoord i (evalZeroAlgHom (coordAlgEquiv (swapCoordEquiv K i) (X i))) = 0
  rw [coordAlgEquiv_swapCoordEquiv_X, Equiv.swap_apply_right, evalZeroAlgHom_X_zero, map_zero]
private lemma killCoord_X_ne {K : Type*} [Field K] {n : ℕ} {i k : Fin (n + 1)} (hk : k ≠ i) :
    killCoord (K := K) i (X k) = X k := by
  have hne0 : Equiv.swap (0 : Fin (n + 1)) i k ≠ 0 := fun h0 ↦
    hk (by simpa using congrArg (Equiv.swap (0 : Fin (n + 1)) i) h0)
  obtain ⟨m, hm⟩ := Fin.exists_succ_eq.mpr hne0
  change embedWithoutCoord i (evalZeroAlgHom (coordAlgEquiv (swapCoordEquiv K i) (X k))) = X k
  rw [coordAlgEquiv_swapCoordEquiv_X, ← hm, evalZeroAlgHom_X_succ]
  change coordAlgEquiv (swapCoordEquiv K i) (MvPolynomial.rename Fin.succ (X m)) = X k
  rw [MvPolynomial.rename_X, hm, coordAlgEquiv_swapCoordEquiv_X, Equiv.swap_apply_self]
private lemma eval_killCoord_of_eq_zero {K : Type*} [Field K] {n : ℕ} {i : Fin (n + 1)}
    {v : Fin (n + 1) → K} (hv : v i = 0) (p : Poly K (n + 1)) :
    MvPolynomial.eval v (killCoord i p) = MvPolynomial.eval v p := by
  rw [← MvPolynomial.coe_aeval_eq_eval]
  change ((MvPolynomial.aeval v).comp (killCoord i)) p = (MvPolynomial.aeval v) p
  refine AlgHom.congr_fun (MvPolynomial.algHom_ext fun k ↦ ?_) p
  by_cases hk : k = i; · subst hk; simp [killCoord_X_self, hv]
  · simp [killCoord_X_ne hk]
private lemma killCoord_isHomogeneous {K : Type*} [Field K] {n d : ℕ} (i : Fin (n + 1))
    {p : Poly K (n + 1)} (hp : p.IsHomogeneous d) : (killCoord i p).IsHomogeneous d :=
  embedWithoutCoord_isHomogeneous i
    (evalZeroAlgHom_isHomogeneous (coordAlgEquiv_isHomogeneous (swapCoordEquiv K i) hp))
private lemma killCoord_eq_zero_iff_X_dvd {K : Type*} [Field K] {n : ℕ} (i : Fin (n + 1))
    {p : Poly K (n + 1)} : killCoord i p = 0 ↔ X i ∣ p := by
  change embedWithoutCoord i (evalZeroAlgHom (coordAlgEquiv (swapCoordEquiv K i) p)) = 0 ↔ _
  have hX0 : (X (0 : Fin (n + 1)) : Poly K (n + 1)) =
      coordAlgEquiv (swapCoordEquiv K i) (X i) := by
    rw [coordAlgEquiv_swapCoordEquiv_X, Equiv.swap_apply_right]
  rw [← map_zero (embedWithoutCoord i), (embedWithoutCoord_injective i).eq_iff,
    evalZeroAlgHom_eq_zero_iff_X_zero_dvd, hX0, map_dvd_iff (coordAlgEquiv (swapCoordEquiv K i))]
private lemma exists_multiplicityQuot_coord {K : Type*} [Field K] {n : ℕ}
    (B' : Arr K (n + 1)) (i : Fin (n + 1)) (hi : projCoordHyperplane K i ∉ B') :
    let e := B'.card - (restrictCentral B' (projCoordHyperplane K i)).card
    ∃ Q : Poly K (n + 1), Q ≠ 0 ∧ Q.IsHomogeneous e ∧ Q ∣ killCoord i (definingPoly B') ∧
      ∀ θ ∈ logDerSubmodule B', Q ∣ killCoord i (θ (X i)) := by
  classical
  intro e; set sw := swapCoordEquiv K i; set B₁ := mapCentral sw B'
  have h0_notMem : projZeroHyperplane K n ∉ B₁ := fun hmem ↦ by
    obtain ⟨H, hB, hEq⟩ := (mem_mapCentral_iff_exists sw).mp hmem
    rw [← mapDual_swapCoordEquiv_projCoord K i] at hEq; exact hi ((mapDual sw).injective hEq ▸ hB)
  set B := insert (projZeroHyperplane K n) B₁
  have hrc : (restrictCentral B₁ (projZeroHyperplane K n)).card =
      (restrictCentral B' (projCoordHyperplane K i)).card := by
    rw [← mapDual_swapCoordEquiv_projCoord K i, restrictCentral_mapCentral, card_mapCentral]
  have hcard_diff : B₁.card - (restrictCoordZero K B).card = e := by
    rw [restrictCoordZero_def, card_mapCentral (tailHyperplaneEquiv K n),
      restrictCentral_insert_self, hrc, card_mapCentral sw B']
  obtain ⟨q₀, hq₀_ne, hq₀_hom, hq₀_def, hq₀_dvd⟩ :=
    exists_multiplicityQuot_dvd_evalZero_apply_X_zero (K := K) B
  rw [Finset.erase_insert h0_notMem] at hq₀_hom hq₀_def hq₀_dvd; rw [hcard_diff] at hq₀_hom
  refine ⟨embedWithoutCoord i q₀,
    fun h0 ↦ hq₀_ne ((embedWithoutCoord_injective i) (h0.trans (map_zero _).symm)),
    embedWithoutCoord_isHomogeneous i hq₀_hom, ?_, fun θ hθ ↦ ?_⟩
  · obtain ⟨u, hu⟩ := (associated_definingPoly_mapCentral sw B').symm
    have hkill : killCoord i (definingPoly B') =
        embedWithoutCoord i (evalZeroAlgHom (definingPoly B₁ * (u : Poly K (n + 1)))) := by
      change embedWithoutCoord i (evalZeroAlgHom (coordAlgEquiv sw _)) = _; rw [hu]
    rw [hkill, map_mul, map_mul, hq₀_def, map_mul, mul_assoc]; exact dvd_mul_right _ _
  · have hξ := (mem_logDerSubmodule_transportDeriv_iff_mapCentral sw).mpr hθ
    have hX0 : transportDeriv sw θ (X 0) = coordAlgEquiv sw (θ (X i)) := by
      have hXi : (X (0 : Fin (n + 1)) : Poly K (n + 1)) = coordAlgEquiv sw (X i) := by
        rw [coordAlgEquiv_swapCoordEquiv_X, Equiv.swap_apply_right]
      rw [hXi, transportDeriv_apply_coordAlgEquiv]
    have hd := map_dvd (embedWithoutCoord i) (hq₀_dvd (transportDeriv sw θ) hξ); rwa [hX0] at hd
private lemma eq_zero_of_dvd_of_lt_deg {K : Type*} [Field K] {n d e : ℕ}
    {Q g : Poly K (n + 1)} (hQ_ne : Q ≠ 0) (hQ_hom : Q.IsHomogeneous e)
    (hg_hom : g.IsHomogeneous d) (hd : d < e) (hdvd : Q ∣ g) : g = 0 := by
  by_contra hg_ne; obtain ⟨r, rfl⟩ := hdvd; have hr_ne : r ≠ 0 := right_ne_zero_of_mul hg_ne
  have := hQ_hom.totalDegree hQ_ne; have := hg_hom.totalDegree hg_ne
  have := MvPolynomial.totalDegree_mul_of_isDomain hQ_ne hr_ne; omega
private lemma exists_scalar_of_dvd_same_deg {K : Type*} [Field K] {n e : ℕ}
    {Q g : Poly K (n + 1)} (hQ_ne : Q ≠ 0) (hQ_hom : Q.IsHomogeneous e)
    (hg_hom : g.IsHomogeneous e) (hdvd : Q ∣ g) : ∃ c : K, g = C c * Q := by
  by_cases hg : g = 0; · exact ⟨0, by simp [hg]⟩
  · obtain ⟨r, rfl⟩ := hdvd; have hr_ne : r ≠ 0 := right_ne_zero_of_mul hg
    have h1 := hQ_hom.totalDegree hQ_ne; have h2 := hg_hom.totalDegree hg
    have h3 := MvPolynomial.totalDegree_mul_of_isDomain hQ_ne hr_ne
    have hr0 : r.totalDegree = 0 := by omega
    exact ⟨r.coeff 0, by rw [← MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hr0, mul_comm]⟩
private lemma sum_univ_subtype {α M : Type*} [Fintype α] [AddCommMonoid M] (p : α → Prop)
    [DecidablePred p] (f : α → M) (hf : ∀ a, ¬ p a → f a = 0) :
    ∑ a : α, f a = ∑ x : {a : α // p a}, f x.1 := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ p,
    Finset.sum_eq_zero fun a ha ↦ hf a (Finset.mem_filter.mp ha).2, add_zero]
  exact Finset.sum_subtype (Finset.univ.filter p) (fun _ ↦ by simp) f
private def combineFinLinearEquiv {K : Type*} [Field K] {q m : ℕ} (hq : q ≤ m) :
    ((Fin q → K) × (Fin (m - q) → K)) ≃ₗ[K] (Fin m → K) where
  toFun p i := if h : i.1 < q then p.1 ⟨i.1, h⟩ else p.2 ⟨i.1 - q, by omega⟩
  invFun x := (fun j ↦ x (j.castLE hq), fun r ↦ x ⟨q + r.1, by omega⟩)
  map_add' _ _ := funext fun _ ↦ by dsimp; split_ifs <;> rfl
  map_smul' _ _ := funext fun _ ↦ by dsimp; split_ifs <;> rfl
  left_inv p := Prod.ext (funext fun j ↦ by simp [j.2]) (funext fun r ↦ by
    simp only [show ¬ q + r.1 < q by omega, ↓reduceDIte]
    exact congrArg p.2 (Fin.ext (by dsimp; omega)))
  right_inv x := funext fun i ↦ by
    by_cases h : i.1 < q; · simp [h]
    · simp only [h, ↓reduceDIte]; exact congrArg x (Fin.ext (by dsimp; omega))
private lemma combineFinLinearEquiv_apply_castLE {K : Type*} [Field K] {q m : ℕ} (hq : q ≤ m)
    (p : (Fin q → K) × (Fin (m - q) → K)) (j : Fin q) :
    combineFinLinearEquiv hq p (j.castLE hq) = p.1 j := by simp [combineFinLinearEquiv, j.2]
private noncomputable def surjectiveSplitEquiv {K E : Type*} [Field K] [AddCommGroup E]
    [Module K E] {q : ℕ} (f : E →ₗ[K] (Fin q → K)) (hf : Function.Surjective f) :
    E ≃ₗ[K] ((Fin q → K) × ↥(LinearMap.ker f)) := by
  choose u hu using fun j : Fin q ↦ hf (Pi.single j 1)
  let σ : (Fin q → K) →ₗ[K] E :=
    ∑ j : Fin q, (LinearMap.proj (R := K) (φ := fun _ : Fin q ↦ K) j).smulRight (u j)
  have hfσ : ∀ x : Fin q → K, f (σ x) = x := fun x ↦ by
    simp only [σ, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply,
      map_sum, map_smul, hu]; ext k; simp [Finset.sum_apply, Pi.single_apply]
  exact
    { toFun := fun v ↦ (f v, ⟨v - σ (f v), by rw [LinearMap.mem_ker, map_sub, hfσ, sub_self]⟩)
      invFun := fun p ↦ σ p.1 + p.2.1
      map_add' := fun v₁ v₂ ↦ Prod.ext (map_add f v₁ v₂) <| Subtype.ext <| by
        simp only [Prod.snd_add, Submodule.coe_add, map_add]; abel
      map_smul' := fun c v ↦ Prod.ext (map_smul f c v) <| Subtype.ext <| by
        simp only [Prod.smul_snd, RingHom.id_apply, SetLike.val_smul, map_smul, smul_sub]
      left_inv := fun _ ↦ by simp
      right_inv := fun p ↦ by
        have hp2 : f p.2.1 = 0 := LinearMap.mem_ker.mp p.2.2
        refine Prod.ext (by dsimp only; rw [map_add, hfσ, hp2, add_zero]) (Subtype.ext ?_)
        dsimp only; rw [map_add, hfσ, hp2, add_zero, add_sub_cancel_left] }
private lemma apply_surjectiveSplitEquiv_symm {K E : Type*} [Field K] [AddCommGroup E]
    [Module K E] {q : ℕ} (f : E →ₗ[K] (Fin q → K)) (hf : Function.Surjective f)
    (p : (Fin q → K) × ↥(LinearMap.ker f)) : f ((surjectiveSplitEquiv f hf).symm p) = p.1 :=
  congrArg Prod.fst ((surjectiveSplitEquiv f hf).apply_symm_apply p)
private lemma exists_adaptedCoords_of_rank_eq_card {K : Type u} [Field K] {V : Type v}
    [AddCommGroup V] [Module K V] [Module.Finite K V] {S : Finset (ℙ K (Dual K V))}
    (hrank : rank S = S.card) {n : ℕ} (hn : finrank K V = n + 1) (hqn : S.card ≤ n + 1) :
    ∃ e : V ≃ₗ[K] (Fin (n + 1) → K),
      (∀ w, w ∈ center (mapCentral e S) ↔ ∀ j : Fin S.card, w (j.castLE hqn) = 0) ∧
      ∀ H, H ∈ mapCentral e S ↔ ∃ j : Fin S.card, projCoordHyperplane K (j.castLE hqn) = H := by
  classical
  let fS : Fin S.card ≃ S := S.equivFin.symm
  let Φ : V →ₗ[K] (Fin S.card → K) := LinearMap.pi fun j : Fin S.card ↦ (fS j).1.rep
  have hker : LinearMap.ker Φ = center S := by
    ext v; simp only [Φ, LinearMap.mem_ker, funext_iff, LinearMap.pi_apply, Pi.zero_apply,
      ← mem_hyperplane_iff_rep, mem_center_iff]
    exact ⟨fun h H hH ↦ by simpa using h (fS.symm ⟨H, hH⟩), fun h j ↦ h (fS j).1 (fS j).2⟩
  have hsurj : Function.Surjective Φ := by
    rw [← LinearMap.range_eq_top]; apply Submodule.eq_top_of_finrank_eq
    rw [← Φ.quotKerEquivRange.finrank_eq, hker, ← rank_def, hrank, Module.finrank_pi]; simp
  have hfin_c : finrank K ↥(LinearMap.ker Φ) = n + 1 - S.card := by
    rw [hker]; have h := rank_add_finrank_center S; rw [hrank, hn] at h; omega
  let e_ker := (Module.finBasisOfFinrankEq K ↥(LinearMap.ker Φ) hfin_c).equivFun
  let e : V ≃ₗ[K] (Fin (n + 1) → K) := (surjectiveSplitEquiv Φ hsurj).trans
    ((LinearEquiv.prodCongr (LinearEquiv.refl K _) e_ker).trans (combineFinLinearEquiv hqn))
  have he_coord : ∀ (v : V) (j : Fin S.card), e v (j.castLE hqn) = (fS j).1.rep v := fun v j ↦ by
    change combineFinLinearEquiv hqn (Φ v, e_ker _) (j.castLE hqn) = _
    rw [combineFinLinearEquiv_apply_castLE]; rfl
  have hmap_fS : ∀ j : Fin S.card, mapDual e (fS j).1 = projCoordHyperplane K (j.castLE hqn) :=
    fun j ↦ hyperplane_injective <| by
      ext w; rw [hyperplane_mapDual, Submodule.mem_map_equiv,
        mem_hyperplane_iff_rep, hyperplane_projCoordHyperplane]
      rw [LinearMap.mem_ker, LinearMap.proj_apply, ← he_coord (e.symm w) j, e.apply_symm_apply]
  refine ⟨e, fun w ↦ ?_, fun H' ↦ ?_⟩
  · rw [center_mapCentral, Submodule.mem_map_equiv, ← hker, LinearMap.mem_ker]
    simp only [Φ, funext_iff, LinearMap.pi_apply, Pi.zero_apply, ← he_coord (e.symm w),
      e.apply_symm_apply]
  · rw [mem_mapCentral_iff_exists]
    exact ⟨fun ⟨H, hH, hEq⟩ ↦ ⟨fS.symm ⟨H, hH⟩, by rw [← hEq, ← hmap_fS (fS.symm ⟨H, hH⟩)]; simp⟩,
      fun ⟨j, hj⟩ ↦ ⟨(fS j).1, (fS j).2, (hmap_fS j).trans hj⟩⟩
private lemma exists_colBasis_of_leftKer_trivial {K P : Type*} [Field K] [Fintype P]
    [DecidableEq P] {q : ℕ} (c : Fin q → P → K)
    (hinj : ∀ a : Fin q → K, (∀ k : P, ∑ j : Fin q, a j * c j k = 0) → a = 0) :
    q ≤ Fintype.card P ∧ ∃ (ι : Fin q ↪ P) (U U_inv : Matrix P P K), U * U_inv = 1 ∧
      (∀ (j j₀ : Fin q), ∑ m : P, c j m * U m (ι j₀) = if j = j₀ then 1 else 0) ∧
      (∀ (j : Fin q) (k : P), (∀ j₀ : Fin q, ι j₀ ≠ k) → ∑ m : P, c j m * U m k = 0) := by
  let L : (P → K) →ₗ[K] (Fin q → K) :=
    { toFun := fun x j ↦ ∑ m : P, c j m * x m
      map_add' := fun _ _ ↦ funext fun _ ↦ by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ funext fun _ ↦ by simp [Finset.mul_sum, mul_left_comm] }
  have hsurj : Function.Surjective L := by
    rw [← LinearMap.range_eq_top]; by_contra hlt
    have hfin_lt := Submodule.finrank_lt hlt
    have hq_pos : 0 < finrank K ((Fin q → K) ⧸ LinearMap.range L) := by
      have := Submodule.finrank_quotient_add_finrank (LinearMap.range L); omega
    let bQ := Module.finBasis K ((Fin q → K) ⧸ LinearMap.range L)
    let φ : (Fin q → K) →ₗ[K] K := (bQ.coord ⟨0, hq_pos⟩).comp (LinearMap.range L).mkQ
    have ha_zero : (fun j ↦ φ (Pi.single j 1)) = 0 := hinj _ fun k ↦ by
      have h0 : φ (L (Pi.single k 1)) = 0 := by
        simp [φ, (Submodule.Quotient.mk_eq_zero _).mpr (LinearMap.mem_range_self L _)]
      have hsum : L (Pi.single k 1) = ∑ j : Fin q, c j k • Pi.single j 1 := by
        ext j; simp [L, Pi.single_apply, Finset.sum_apply]
      rw [hsum, map_sum] at h0; simpa [map_smul, smul_eq_mul, mul_comm] using h0
    obtain ⟨y₀, hy₀⟩ := Submodule.Quotient.mk_surjective _ (bQ ⟨0, hq_pos⟩)
    have h1 : φ y₀ = 1 := by simp [φ, Submodule.mkQ_apply, hy₀]
    have h0 : φ y₀ = 0 := by
      rw [show y₀ = ∑ j : Fin q, y₀ j • Pi.single j 1 by ext j; simp [Pi.single_apply]]
      simp [map_sum, show ∀ j, φ (Pi.single j 1) = 0 from congrFun ha_zero]
    exact zero_ne_one (h0.symm.trans h1)
  have hqp : q ≤ Fintype.card P := by
    simpa [Module.finrank_pi] using LinearMap.finrank_le_finrank_of_surjective hsurj
  have hfin_ker : finrank K ↥(LinearMap.ker L) = Fintype.card P - q := by
    have h := LinearMap.finrank_range_add_finrank_ker L
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top] at h
    simp only [Module.finrank_pi, Fintype.card_fin] at h; omega
  let e_ker := (Module.finBasisOfFinrankEq K ↥(LinearMap.ker L) hfin_ker).equivFun.symm
  let eqvFinP : Fin (Fintype.card P) ≃ P := (Fintype.equivFin P).symm
  let E_P : (P → K) ≃ₗ[K] (P → K) :=
    (LinearEquiv.funCongrLeft K K eqvFinP).trans ((combineFinLinearEquiv hqp).symm.trans
      ((LinearEquiv.prodCongr (LinearEquiv.refl K _) e_ker).trans
        (surjectiveSplitEquiv L hsurj).symm))
  let ι : Fin q ↪ P :=
    ⟨fun j ↦ eqvFinP (j.castLE hqp), fun _ _ h ↦ Fin.castLE_injective hqp (eqvFinP.injective h)⟩
  let U : Matrix P P K := Matrix.of fun m k ↦ E_P (Pi.single k 1) m
  let U_inv : Matrix P P K := Matrix.of fun m k ↦ E_P.symm (Pi.single k 1) m
  have hUU : U * U_inv = 1 := by
    ext m k; simp only [Matrix.mul_apply, U, U_inv, Matrix.of_apply, Matrix.one_apply]
    have hdecomp : E_P.symm (Pi.single k 1) =
        ∑ r : P, (E_P.symm (Pi.single k 1) r) • Pi.single r 1 := by
      ext r; simp [Pi.single_apply, Finset.sum_apply]
    have happ := congrFun (E_P.apply_symm_apply (Pi.single k 1)) m
    rw [hdecomp, map_sum] at happ
    simpa [Finset.sum_apply, mul_comm, Pi.single_apply, eq_comm] using happ
  refine ⟨hqp, ι, U, U_inv, hUU, fun j j₀ ↦ ?_, fun j k hk ↦ ?_⟩
  · change L (E_P (Pi.single (ι j₀) 1)) j = _
    simp only [E_P, LinearEquiv.trans_apply, apply_surjectiveSplitEquiv_symm,
      LinearEquiv.prodCongr_apply, LinearEquiv.refl_apply]
    change (Pi.single (ι j₀) (1 : K) : P → K) (ι j) = if j = j₀ then 1 else 0
    simp [Pi.single_apply, ι.injective.eq_iff]
  · change L (E_P (Pi.single k 1)) j = 0
    simp only [E_P, LinearEquiv.trans_apply, apply_surjectiveSplitEquiv_symm,
      LinearEquiv.prodCongr_apply, LinearEquiv.refl_apply]
    change (Pi.single k (1 : K) : P → K) (ι j) = 0; simp [hk j]
private def extendBlockMatrix {K : Type*} [Zero K] [One K] {m e : ℕ} (deg : Fin m → ℕ)
    (U : Matrix {k : Fin m // deg k = e} {k : Fin m // deg k = e} K) : Matrix (Fin m) (Fin m) K :=
  Matrix.of fun r k ↦ if hr : deg r = e then if hk : deg k = e then U ⟨r, hr⟩ ⟨k, hk⟩ else 0
    else if r = k then 1 else 0
private lemma extendBlockMatrix_det_ne_zero {K : Type*} [Field K] {m e : ℕ} (deg : Fin m → ℕ)
    {U U_inv : Matrix {k : Fin m // deg k = e} {k : Fin m // deg k = e} K}
    (hUU : U * U_inv = 1) : (extendBlockMatrix deg U).det ≠ 0 := by
  have hmul : extendBlockMatrix deg U * extendBlockMatrix deg U_inv = 1 := by
    ext r s; simp only [Matrix.mul_apply, extendBlockMatrix, Matrix.of_apply, Matrix.one_apply]
    by_cases hr : deg r = e
    · by_cases hs : deg s = e
      · rw [sum_univ_subtype (fun k ↦ deg k = e) _ (fun k hk ↦ by simp [hr, hk])]
        refine (Finset.sum_congr rfl (g := fun kP ↦ U ⟨r, hr⟩ kP * U_inv kP ⟨s, hs⟩)
          fun kP _ ↦ by simp [hr, hs, kP.2]).trans ?_
        simpa [Matrix.mul_apply, Matrix.one_apply, Subtype.ext_iff] using
          congrArg (fun M ↦ M ⟨r, hr⟩ ⟨s, hs⟩) hUU
      · simp only [show r ≠ s from fun hEq ↦ hs (hEq ▸ hr), ↓reduceIte]
        exact Finset.sum_eq_zero fun k _ ↦ by by_cases hk : deg k = e <;> simp [hr, hs, hk]
    · simp only [hr, ↓reduceDIte]
      rw [Finset.sum_eq_single r (fun _ _ hkr ↦ by simp [Ne.symm hkr])
        (fun hr' ↦ absurd (Finset.mem_univ r) hr')]; simp [hr]
  intro h0; have := congrArg Matrix.det hmul
  rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at this; exact zero_ne_one this
private lemma leftKer_trivial_of_eval_saito {K : Type*} [Field K] {n q e : ℕ} (hqn : q ≤ n + 1)
    {B' : Arr K (n + 1)} {θ : Fin (n + 1) → Der K (n + 1)} {deg : Fin (n + 1) → ℕ}
    (hdet : Associated (saitoMatrix θ).det (definingPoly B')) {v₀ : Fin (n + 1) → K}
    (hv₀0 : ∀ j : Fin q, v₀ (j.castLE hqn) = 0)
    (hv₀_def_ne : MvPolynomial.eval v₀ (definingPoly B') ≠ 0) {Q : Fin q → Poly K (n + 1)}
    (hv₀_Q_ne : ∀ j : Fin q, MvPolynomial.eval v₀ (Q j) ≠ 0)
    (hkill_lt : ∀ (j : Fin q) (k : Fin (n + 1)), deg k ≠ e →
      killCoord (j.castLE hqn) (θ k (X (j.castLE hqn))) = 0)
    {c : Fin q → {k : Fin (n + 1) // deg k = e} → K}
    (hc : ∀ (j : Fin q) (k : {k : Fin (n + 1) // deg k = e}),
      killCoord (j.castLE hqn) (θ k.1 (X (j.castLE hqn))) = C (c j k) * Q j)
    (a : Fin q → K)
    (ha : ∀ k : {k : Fin (n + 1) // deg k = e}, ∑ j : Fin q, a j * c j k = 0) : a = 0 := by
  let S₀ : Matrix (Fin (n + 1)) (Fin (n + 1)) K := (saitoMatrix θ).map (MvPolynomial.eval v₀)
  have hS₀_det : S₀.det ≠ 0 := by
    rw [ringHom_map_det_eq]; obtain ⟨u, hu⟩ := hdet; intro h0
    have := congrArg (MvPolynomial.eval v₀) hu
    rw [map_mul, h0, zero_mul] at this; exact hv₀_def_ne this.symm
  let w : Fin (n + 1) → K := fun r ↦
    if hr : r.1 < q then a ⟨r.1, hr⟩ * (MvPolynomial.eval v₀ (Q ⟨r.1, hr⟩))⁻¹ else 0
  have hw_mul : S₀.vecMul w = 0 := by
    ext k; simp only [Matrix.vecMul, dotProduct, Pi.zero_apply]
    rw [sum_univ_subtype (fun r : Fin (n + 1) ↦ r.1 < q) _ (fun r hr ↦ by simp [w, hr])]
    have hsum_eq : ∑ x : {r : Fin (n + 1) // r.1 < q}, w x.1 * S₀ x.1 k =
        ∑ j : Fin q, (a j * (MvPolynomial.eval v₀ (Q j))⁻¹) * S₀ (j.castLE hqn) k :=
      Fintype.sum_equiv
        { toFun := fun x ↦ ⟨x.1.1, x.2⟩, invFun := fun j ↦ ⟨j.castLE hqn, j.2⟩
          left_inv := fun x ↦ Subtype.ext (Fin.ext rfl), right_inv := fun j ↦ Fin.ext rfl }
        _ _ fun x ↦ by simp [w, x.2]
    rw [hsum_eq]; by_cases hk : deg k = e
    · have hterm : ∀ j : Fin q,
          (a j * (MvPolynomial.eval v₀ (Q j))⁻¹) * S₀ (j.castLE hqn) k = a j * c j ⟨k, hk⟩ :=
        fun j ↦ by
          have hS : S₀ (j.castLE hqn) k = c j ⟨k, hk⟩ * MvPolynomial.eval v₀ (Q j) := by
            simp only [S₀, Matrix.map_apply, saitoMatrix_apply]
            rw [← eval_killCoord_of_eq_zero (hv₀0 j), hc j ⟨k, hk⟩, map_mul, MvPolynomial.eval_C]
          rw [hS, mul_assoc, mul_left_comm (MvPolynomial.eval v₀ (Q j))⁻¹,
            inv_mul_cancel₀ (hv₀_Q_ne j), mul_one]
      simp_rw [hterm]; exact ha ⟨k, hk⟩
    · refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hS : S₀ (j.castLE hqn) k = 0 := by
        simp only [S₀, Matrix.map_apply, saitoMatrix_apply]
        rw [← eval_killCoord_of_eq_zero (hv₀0 j), hkill_lt j k hk, map_zero]
      rw [hS, mul_zero]
  have hw0 : w = 0 := by
    have := congrArg (fun x ↦ S₀⁻¹.vecMul x) hw_mul
    simpa [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv S₀ (Ne.isUnit hS₀_det)] using this
  ext j; have hj : w (j.castLE hqn) = 0 := congrFun hw0 (j.castLE hqn)
  simp only [w, Fin.val_castLE, j.2, ↓reduceDIte, Fin.eta] at hj
  exact (mul_eq_zero.mp hj).resolve_right (inv_ne_zero (hv₀_Q_ne j))
private lemma exists_saito_union_of_colBasis {K : Type*} [Field K] {n q e : ℕ}
    [DecidableEq (ℙ K (Dual K (Fin (n + 1) → K)))] (hqn : q ≤ n + 1)
    {B' T : Arr K (n + 1)} (hdisj_BT : Disjoint B' T)
    (hT_eq : T = Finset.univ.image (fun j : Fin q ↦ projCoordHyperplane K (j.castLE hqn)))
    {θ : Fin (n + 1) → Der K (n + 1)} {deg : Fin (n + 1) → ℕ}
    (hθd : ∀ k, θ k ∈ logDerSubmodule B' ∧ IsHomogeneousDeriv (θ k) (deg k))
    (hdet : Associated (saitoMatrix θ).det (definingPoly B')) {Q : Fin q → Poly K (n + 1)}
    (hkill_lt : ∀ (j : Fin q) (k : Fin (n + 1)), deg k ≠ e →
      killCoord (j.castLE hqn) (θ k (X (j.castLE hqn))) = 0)
    {c : Fin q → {k : Fin (n + 1) // deg k = e} → K}
    (hc : ∀ (j : Fin q) (k : {k : Fin (n + 1) // deg k = e}),
      killCoord (j.castLE hqn) (θ k.1 (X (j.castLE hqn))) = C (c j k) * Q j)
    (ι : Fin q ↪ {k : Fin (n + 1) // deg k = e})
    {U U_inv : Matrix {k : Fin (n + 1) // deg k = e} {k : Fin (n + 1) // deg k = e} K}
    (hUU : U * U_inv = 1)
    (hU_pivot : ∀ j j₀ : Fin q, ∑ m, c j m * U m (ι j₀) = if j = j₀ then 1 else 0)
    (hU_nonpivot : ∀ (j : Fin q) (k : {k : Fin (n + 1) // deg k = e}),
      (∀ j₀ : Fin q, ι j₀ ≠ k) → ∑ m, c j m * U m k = 0) :
    IsFreeCoord (B' ∪ T) ∧ coordExponents (B' ∪ T) =
      (Finset.univ.val.map deg - Multiset.replicate q e) + Multiset.replicate q (e + 1) := by
  let idx (j : Fin q) : Fin (n + 1) := j.castLE hqn
  let U_full := extendBlockMatrix deg U
  have hU_full_det_ne := extendBlockMatrix_det_ne_zero deg hUU
  let η : Fin (n + 1) → Der K (n + 1) := fun k ↦
    ∑ r : Fin (n + 1), (C (U_full r k) : Poly K (n + 1)) • θ r
  have hη_mem : ∀ k, η k ∈ logDerSubmodule B' := fun k ↦
    Submodule.sum_mem _ fun r _ ↦ Submodule.smul_mem _ _ (hθd r).1
  have hη_hom : ∀ k, IsHomogeneousDeriv (η k) (deg k) := fun k ↦ by
    refine Finset.sum_induction (fun r ↦ (C (U_full r k) : Poly K (n + 1)) • θ r)
      (fun D ↦ IsHomogeneousDeriv D (deg k)) (fun _ _ ↦ isHomogeneousDeriv_add)
      (isHomogeneousDeriv_zero (deg k)) fun r _ ↦ ?_
    by_cases h0 : U_full r k = 0; · simp [h0, isHomogeneousDeriv_zero]
    · have hdeg_eq : deg r = deg k := by
        simp only [U_full, extendBlockMatrix, Matrix.of_apply] at h0
        by_cases hr : deg r = e <;> by_cases hk : deg k = e <;> by_cases hrk : r = k <;> simp_all
      simpa [hdeg_eq] using
        isHomogeneousDeriv_smul (MvPolynomial.isHomogeneous_C _ (U_full r k)) (hθd r).2
  have hη_det : Associated (saitoMatrix η).det (definingPoly B') := by
    have hs : saitoMatrix η = saitoMatrix θ * U_full.map C := by
      ext r k; simp [saitoMatrix_apply, η, Matrix.mul_apply, mul_comm]
    rw [hs, Matrix.det_mul, ringHom_map_det_eq]
    exact (associated_mul_unit_right _ _ ((Ne.isUnit hU_full_det_ne).map C)).symm.trans hdet
  let κ : Fin q ↪ Fin (n + 1) := ⟨fun j ↦ (ι j).1, fun _ _ hEq ↦ ι.injective (Subtype.ext hEq)⟩
  have hη_dvd : ∀ (j : Fin q) (k : Fin (n + 1)), κ j ≠ k → X (idx j) ∣ η k (X (idx j)) := by
    intro j k hne_jk; rw [← killCoord_eq_zero_iff_X_dvd]
    simp only [η, deriv_sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, map_sum,
      map_mul, MvPolynomial.algHom_C, MvPolynomial.algebraMap_eq]
    by_cases hk : deg k = e
    · rw [sum_univ_subtype (fun r ↦ deg r = e) _ (fun r hr ↦ by
        simp [U_full, extendBlockMatrix, hr, show r ≠ k from fun hEq ↦ hr (hEq ▸ hk)])]
      have hsum_P : ∑ m : {r : Fin (n + 1) // deg r = e},
          C (U_full m.1 k) * killCoord (idx j) (θ m.1 (X (idx j))) =
          C (∑ m, c j m * U m ⟨k, hk⟩) * Q j := by
        rw [map_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun m _ ↦ ?_
        dsimp only [U_full, extendBlockMatrix, Matrix.of_apply, idx]
        simp only [m.2, hk, ↓reduceDIte]
        rw [hc j m, ← mul_assoc, ← map_mul, mul_comm (U m ⟨k, hk⟩)]
      rw [hsum_P]; by_cases hmem : ∃ j₀ : Fin q, ι j₀ = ⟨k, hk⟩
      · obtain ⟨j₀, hj₀⟩ := hmem
        have hjj₀ : j ≠ j₀ := fun hEq ↦ hne_jk (by rw [hEq]; exact congrArg Subtype.val hj₀)
        rw [← hj₀, hU_pivot j j₀]; simp [hjj₀]
      · push Not at hmem; rw [hU_nonpivot j ⟨k, hk⟩ hmem, map_zero, zero_mul]
    · refine Finset.sum_eq_zero fun r _ ↦ ?_
      by_cases hr : deg r = e; · simp [U_full, extendBlockMatrix, hr, hk]
      · rw [hkill_lt j r hr, mul_zero]
  classical
  let θ_new : Fin (n + 1) → Der K (n + 1) := fun k ↦
    if hmem : ∃ j : Fin q, κ j = k then (X (idx (Classical.choose hmem)) : Poly K (n + 1)) • η k
    else η k
  let deg_new : Fin (n + 1) → ℕ := fun k ↦ if ∃ j : Fin q, κ j = k then e + 1 else deg k
  have hθ_new_hom : ∀ k, IsHomogeneousDeriv (θ_new k) (deg_new k) := fun k ↦ by
    by_cases hmem : ∃ j : Fin q, κ j = k
    · simp only [θ_new, deg_new, hmem, ↓reduceDIte, ↓reduceIte]
      have hk_eq : deg k = e := by rw [← Classical.choose_spec hmem]; exact (ι _).2
      simpa [add_comm, hk_eq] using
        isHomogeneousDeriv_smul (MvPolynomial.isHomogeneous_X K _) (hη_hom k)
    · simp [θ_new, deg_new, hmem, hη_hom k]
  have hθ_new_mem : ∀ k, θ_new k ∈ logDerSubmodule (B' ∪ T) := fun k ↦ by
    refine mem_logDerSubmodule_iff.mpr fun H' hH' ↦ ?_
    rcases Finset.mem_union.mp hH' with hH'B' | hH'T
    · have hB' : θ_new k ∈ logDerSubmodule B' := by
        by_cases hmem : ∃ j : Fin q, κ j = k
        · simp only [θ_new, hmem, ↓reduceDIte]; exact Submodule.smul_mem _ _ (hη_mem k)
        · simp [θ_new, hmem, hη_mem k]
      exact (mem_logDerSubmodule_iff.mp hB') H' hH'B'
    · rw [hT_eq, Finset.mem_image] at hH'T; obtain ⟨j, -, rfl⟩ := hH'T
      change linearPoly (projCoordHyperplane K (idx j)).rep ∣
        θ_new k (linearPoly (projCoordHyperplane K (idx j)).rep)
      rw [← dvd_deriv_linearPoly_iff_of_mk_eq (H := projCoordHyperplane K (idx j))
        (projCoord_ne_zero K (idx j)) rfl, linearPoly_proj]
      by_cases hmem : ∃ j₀ : Fin q, κ j₀ = k
      · simp only [θ_new, hmem, ↓reduceDIte, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
        by_cases hjj₀ : j = Classical.choose hmem; · rw [hjj₀]; exact dvd_mul_right _ _
        · exact dvd_mul_of_dvd_right (hη_dvd j k fun hEq ↦
            hjj₀ (κ.injective (hEq.trans (Classical.choose_spec hmem).symm))) _
      · simp only [θ_new, hmem, ↓reduceDIte]; exact hη_dvd j k fun hEq ↦ hmem ⟨j, hEq⟩
  let d_scale : Fin (n + 1) → Poly K (n + 1) := fun k ↦
    if hmem : ∃ j : Fin q, κ j = k then X (idx (Classical.choose hmem)) else 1
  have hsaito_new : saitoMatrix θ_new = saitoMatrix η * Matrix.diagonal d_scale := by
    ext r k; rw [Matrix.mul_diagonal, saitoMatrix_apply, saitoMatrix_apply]
    by_cases hmem : ∃ j : Fin q, κ j = k
    · simp only [θ_new, d_scale, hmem, ↓reduceDIte]
      rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
    · simp only [θ_new, d_scale, hmem, ↓reduceDIte, mul_one]
  have hprod_scale : ∏ k : Fin (n + 1), d_scale k = ∏ j : Fin q, X (idx j) := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
      (fun k : Fin (n + 1) ↦ ∃ j : Fin q, κ j = k),
      Finset.prod_eq_one (s := Finset.univ.filter fun k : Fin (n + 1) ↦ ¬ ∃ j : Fin q, κ j = k)
        (fun k hk ↦ by rw [Finset.mem_filter] at hk; simp [d_scale, hk.2]), mul_one]; symm
    refine Finset.prod_bij (fun j _ ↦ κ j)
      (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, rfl⟩)
      (fun _ _ _ _ hEq ↦ κ.injective hEq)
      (fun _ h ↦ by
        obtain ⟨_, j, rfl⟩ := Finset.mem_filter.mp h; exact ⟨j, Finset.mem_univ _, rfl⟩)
      (fun j _ ↦ ?_)
    have hmem : ∃ j₀ : Fin q, κ j₀ = κ j := ⟨j, rfl⟩
    simp only [d_scale, hmem, ↓reduceDIte, κ.injective (Classical.choose_spec hmem)]
  have hassoc_T : Associated (∏ j : Fin q, X (idx j)) (definingPoly T) := by
    rw [definingPoly_def, hT_eq, Finset.prod_image (fun _ _ _ _ hEq ↦
      Fin.castLE_injective hqn (projCoordHyperplane_injective K hEq))]
    refine associated_finset_prod Finset.univ fun j _ ↦ ?_
    rw [← linearPoly_proj (K := K) (idx j),
      associated_linearPoly_iff (projCoord_ne_zero K (idx j))
        (projCoordHyperplane K (idx j)).rep_ne_zero, Projectivization.mk_rep]; rfl
  have hdet_new : Associated (saitoMatrix θ_new).det (definingPoly (B' ∪ T)) := by
    rw [hsaito_new, Matrix.det_mul, Matrix.det_diagonal, hprod_scale,
      definingPoly_def, Finset.prod_union hdisj_BT, ← definingPoly_def, ← definingPoly_def]
    exact hη_det.mul_mul hassoc_T
  refine ⟨(isFreeCoord_def (B' ∪ T)).mpr
    ⟨θ_new, deg_new, fun k ↦ ⟨hθ_new_mem k, hθ_new_hom k⟩, hdet_new⟩, ?_⟩
  rw [coordExponents_eq_of_saito (fun k ↦ ⟨hθ_new_mem k, hθ_new_hom k⟩) hdet_new]
  set S_κ : Finset (Fin (n + 1)) := Finset.univ.map κ
  set R_κ : Finset (Fin (n + 1)) := Finset.univ \ S_κ
  have huniv : (Finset.univ : Finset (Fin (n + 1))).val = R_κ.val + S_κ.val := by
    rw [← Finset.disjUnion_val R_κ S_κ Finset.sdiff_disjoint, Finset.disjUnion_eq_union,
      Finset.sdiff_union_of_subset (Finset.subset_univ S_κ)]
  have hS_deg : S_κ.val.map deg = Multiset.replicate q e :=
    Multiset.eq_replicate.mpr ⟨by simp [S_κ], fun d hd ↦ by
      simp only [S_κ, Finset.map_val, Multiset.mem_map] at hd
      obtain ⟨_, ⟨j, -, rfl⟩, rfl⟩ := hd; exact (ι j).2⟩
  have hS_deg_new : S_κ.val.map deg_new = Multiset.replicate q (e + 1) :=
    Multiset.eq_replicate.mpr ⟨by simp [S_κ], fun d hd ↦ by
      simp only [S_κ, Finset.map_val, Multiset.mem_map] at hd
      obtain ⟨_, ⟨j, -, rfl⟩, rfl⟩ := hd; simp [deg_new]⟩
  have hR_eq : R_κ.val.map deg_new = R_κ.val.map deg := Multiset.map_congr rfl fun k hk ↦ by
    simp [deg_new, show ¬ ∃ j : Fin q, κ j = k by
      simpa [S_κ] using (Finset.mem_sdiff.mp (Finset.mem_def.mpr hk)).2]
  rw [huniv, Multiset.map_add, Multiset.map_add, hS_deg, hS_deg_new, hR_eq,
    Multiset.add_sub_cancel_right]
private lemma multiple_addition_core {K : Type u} [Field K] {V : Type v}
    [AddCommGroup V] [Module K V] [Module.Finite K V]
    {A' S : Finset (ℙ K (Dual K V))} (h : IsMATStep A' S) :
    S.card ≤ maxExponentMultiplicity (exponents A') ∧ IsFreeCentral (A'.disjUnion S h.disjoint) ∧
      exponents (A'.disjUnion S h.disjoint) =
        (exponents A' - Multiset.replicate S.card (maxExponent (exponents A'))) +
          Multiset.replicate S.card (maxExponent (exponents A') + 1) := by
  classical
  by_cases hq0 : S.card = 0
  · obtain rfl := Finset.card_eq_zero.mp hq0; simp [h.isFreeCentral_left]
  · have hq_le_fin : S.card ≤ finrank K V := h.rank_eq_card ▸ rank_le_finrank S
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : finrank K V ≠ 0)
    have hqn : S.card ≤ n + 1 := by omega
    obtain ⟨e_coord, hcenter_T, hmem_T⟩ :=
      exists_adaptedCoords_of_rank_eq_card h.rank_eq_card hn hqn
    set e := maxExponent (exponents A'); set B' := mapCentral e_coord A'
    set T := mapCentral e_coord S
    have hdisj_BT : Disjoint B' T := by
      dsimp only [B', T]; rw [mapCentral_def, mapCentral_def, Finset.disjoint_map]
      exact h.disjoint
    have hfree_B' := (isFreeCentral_iff_of_equiv e_coord A').mp h.isFreeCentral_left
    have hT_eq : T = Finset.univ.image
        (fun j : Fin S.card ↦ projCoordHyperplane K (j.castLE hqn)) := by ext H'; simp [hmem_T]
    have hproj_mem_T : ∀ j : Fin S.card, projCoordHyperplane K (j.castLE hqn) ∈ T := fun j ↦ by
      rw [hT_eq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
    have hmult_B' (j : Fin S.card) :
        B'.card - (restrictCentral B' (projCoordHyperplane K (j.castLE hqn))).card = e := by
      obtain ⟨H, hHS, hEq⟩ := (mem_mapCentral_iff_exists e_coord).mp (hproj_mem_T j)
      rw [← hEq, restrictCentral_mapCentral, card_mapCentral (mapHyperplaneEquiv e_coord H),
        card_mapCentral e_coord A']; exact h.card_sub_card_restrictCentral hHS
    obtain ⟨v_raw, hv_center, hv_not_union⟩ : ∃ v ∈ center S, ∀ H ∈ A', v ∉ hyperplane H := by
      by_contra hall; push Not at hall; exact h.not_center_subset_iUnion fun v hv ↦ by
        obtain ⟨H, hH, hvH⟩ := hall v hv; exact Set.mem_biUnion hH hvH
    set v₀ : Fin (n + 1) → K := e_coord v_raw
    have hv₀_zero : ∀ j : Fin S.card, v₀ (j.castLE hqn) = 0 :=
      (hcenter_T v₀).mp (by rw [center_mapCentral]; exact Submodule.mem_map_of_mem hv_center)
    have hv₀_def_ne : MvPolynomial.eval v₀ (definingPoly B') ≠ 0 := by
      rw [ne_eq, eval_definingPoly_eq_zero_iff]; rintro ⟨H', hH'B', hv₀H'⟩
      obtain ⟨H, hHA', rfl⟩ := (mem_mapCentral_iff_exists e_coord).mp hH'B'
      rw [hyperplane_mapDual, Submodule.mem_map_equiv] at hv₀H'
      simp only [v₀, LinearEquiv.symm_apply_apply] at hv₀H'; exact hv_not_union H hHA' hv₀H'
    have hex_Q (j : Fin S.card) : ∃ Q : Poly K (n + 1), Q ≠ 0 ∧ Q.IsHomogeneous e ∧
        Q ∣ killCoord (j.castLE hqn) (definingPoly B') ∧
        ∀ ξ ∈ logDerSubmodule B', Q ∣ killCoord (j.castLE hqn) (ξ (X (j.castLE hqn))) := by
      have hex := exists_multiplicityQuot_coord B' (j.castLE hqn)
        (Finset.disjoint_right.mp hdisj_BT (hproj_mem_T j))
      rwa [hmult_B' j] at hex
    choose Q hQ_ne hQ_hom hQ_dvd_def hQ_dvd_der using hex_Q
    have hv₀_Q_ne : ∀ j : Fin S.card, MvPolynomial.eval v₀ (Q j) ≠ 0 := fun j hQ0 ↦ by
      obtain ⟨R, hR⟩ := hQ_dvd_def j; have hev := congrArg (MvPolynomial.eval v₀) hR
      rw [eval_killCoord_of_eq_zero (hv₀_zero j), map_mul, hQ0, zero_mul] at hev
      exact hv₀_def_ne hev
    obtain ⟨θ, deg, hθd, hdet⟩ := (isFreeCoord_def B').mp hfree_B'
    have hcoord_deg : exponents A' = Finset.univ.val.map deg := by
      rw [exponents_eq_coordExponents e_coord, coordExponents_eq_of_saito hθd hdet]
    have hdeg_le : ∀ k : Fin (n + 1), deg k ≤ e := fun k ↦
      le_maxExponent_of_mem (hcoord_deg ▸ Multiset.mem_map_of_mem deg (Finset.mem_univ k))
    have hcard_P : Fintype.card {k : Fin (n + 1) // deg k = e} =
        maxExponentMultiplicity (exponents A') := by
      rw [maxExponentMultiplicity_def, show maxExponent (exponents A') = e from rfl,
        congrArg (Multiset.count e) hcoord_deg, Multiset.count_map, ← Finset.filter_val,
        ← Finset.card_def, Fintype.card_subtype]; congr 1; ext k; simp [eq_comm]
    have hkill_lt : ∀ (j : Fin S.card) (k : Fin (n + 1)), deg k ≠ e →
        killCoord (j.castLE hqn) (θ k (X (j.castLE hqn))) = 0 := fun j k hne ↦
      eq_zero_of_dvd_of_lt_deg (hQ_ne j) (hQ_hom j)
        (killCoord_isHomogeneous _ (isHomogeneousDeriv_iff.mp (hθd k).2 _))
        (lt_of_le_of_ne (hdeg_le k) hne) (hQ_dvd_der j (θ k) (hθd k).1)
    have hhom_c : ∀ (j : Fin S.card) (k : {k : Fin (n + 1) // deg k = e}),
        (killCoord (j.castLE hqn) (θ k.1 (X (j.castLE hqn)))).IsHomogeneous e := by
      rintro j ⟨k₀, hk₀⟩; dsimp only; rw [← hk₀]
      exact killCoord_isHomogeneous _ (isHomogeneousDeriv_iff.mp (hθd k₀).2 _)
    choose c hc using fun (j : Fin S.card) (k : {k : Fin (n + 1) // deg k = e}) ↦
      exists_scalar_of_dvd_same_deg (hQ_ne j) (hQ_hom j) (hhom_c j k)
        (hQ_dvd_der j (θ k.1) (hθd k.1).1)
    obtain ⟨hqp, ι, U, U_inv, hUU, hU_pivot, hU_nonpivot⟩ := exists_colBasis_of_leftKer_trivial c
      (leftKer_trivial_of_eval_saito hqn hdet hv₀_zero hv₀_def_ne hv₀_Q_ne hkill_lt hc)
    obtain ⟨hfree_union, hexp_union⟩ := exists_saito_union_of_colBasis hqn hdisj_BT hT_eq hθd hdet
      hkill_lt hc ι hUU hU_pivot hU_nonpivot
    have hmap_disj : mapCentral e_coord (A'.disjUnion S h.disjoint) = B' ∪ T := by
      rw [Finset.disjUnion_eq_union, mapCentral_union]
    exact ⟨hcard_P ▸ hqp, (isFreeCentral_iff_of_equiv e_coord _).mpr (hmap_disj ▸ hfree_union), by
      rw [exponents_eq_coordExponents e_coord, hmap_disj, hexp_union, ← hcoord_deg]⟩
section PublicMAT
variable {K : Type u} [Field K] {V : Type v} [AddCommGroup V] [Module K V] [Module.Finite K V]
namespace IsMATStep
variable {A' S : Finset (ℙ K (Dual K V))}
/-- In `IsMATStep A' S`, `S.card` is at most `maxExponentMultiplicity (exponents A')`. -/
theorem card_le_maxExponentMultiplicity (h : IsMATStep A' S) :
    S.card ≤ maxExponentMultiplicity (exponents A') := (multiple_addition_core h).1
/-- Adding `S` to `A'` via a multiple addition step preserves freeness (`disjUnion` form). -/
theorem isFreeCentral_disjUnion (h : IsMATStep A' S) :
    IsFreeCentral (A'.disjUnion S h.disjoint) := (multiple_addition_core h).2.1
/-- Exponent shift formula for `A'.disjUnion S h.disjoint` under `IsMATStep A' S`. -/
theorem exponents_disjUnion (h : IsMATStep A' S) :
    exponents (A'.disjUnion S h.disjoint) =
      (exponents A' - Multiset.replicate S.card (maxExponent (exponents A'))) +
        Multiset.replicate S.card (maxExponent (exponents A') + 1) :=
  (multiple_addition_core h).2.2
/-- Adding `S` to `A'` via a multiple addition step preserves freeness (`A' ∪ S` form). -/
theorem isFreeCentral_union [DecidableEq (ℙ K (Dual K V))] (h : IsMATStep A' S) :
    IsFreeCentral (A' ∪ S) := by
  rw [← Finset.disjUnion_eq_union A' S h.disjoint]; exact h.isFreeCentral_disjUnion
/-- Exponent shift formula for `A' ∪ S` under `IsMATStep A' S`. -/
theorem exponents_union [DecidableEq (ℙ K (Dual K V))] (h : IsMATStep A' S) :
    exponents (A' ∪ S) =
      (exponents A' - Multiset.replicate S.card (maxExponent (exponents A'))) +
        Multiset.replicate S.card (maxExponent (exponents A') + 1) := by
  rw [← Finset.disjUnion_eq_union A' S h.disjoint]; exact h.exponents_disjUnion
end IsMATStep
/-- **Multiple Addition Theorem** (Abe–Barakat–Cuntz–Hoge–Terao): if `A'` is a free central
arrangement with `exponents A' = E₀ + replicate p e` (`p ≥ 1`, `E₀ < e`) and disjoint `S` has
`rank S = S.card`, `center S ⊈ ⋃_{H ∈ A'} H`, and
`A'.card - (restrictCentral (insert H A') H).card = e` on `S`, then `S.card ≤ p`, `A' ∪ S` is
free, and `S.card` copies of `e` shift to `e + 1`. -/
theorem multiple_addition [DecidableEq (ℙ K (Dual K V))]
    {A' S : Finset (ℙ K (Dual K V))} {E₀ : Multiset ℕ} {p e : ℕ}
    (hA' : IsFreeCentral A') (hdisj : Disjoint A' S)
    (hexp : exponents A' = E₀ + Multiset.replicate p e) (hE₀ : ∀ d ∈ E₀, d < e) (hp : 1 ≤ p)
    (hrank : rank S = S.card) (hnsub : ¬ ((center S : Set V) ⊆ ⋃ H ∈ A', (hyperplane H : Set V)))
    (hmult : ∀ H ∈ S, A'.card - (restrictCentral (insert H A') H).card = e) :
    S.card ≤ p ∧ IsFreeCentral (A' ∪ S) ∧ exponents (A' ∪ S) =
      E₀ + Multiset.replicate (p - S.card) e + Multiset.replicate S.card (e + 1) := by
  have hmax : maxExponent (exponents A') = e := hexp ▸ maxExponent_eq_of_replicate_add hp hE₀
  have hmult_p : maxExponentMultiplicity (exponents A') = p :=
    hexp ▸ maxExponentMultiplicity_eq_of_replicate_add hp hE₀
  have hstep : IsMATStep A' S := (isMATStep_iff_insert A' S).mpr
    ⟨hA', hdisj, hrank, hnsub, fun H hH ↦ (hmult H hH).trans hmax.symm⟩
  have hqp : S.card ≤ p := hmult_p ▸ hstep.card_le_maxExponentMultiplicity
  refine ⟨hqp, hstep.isFreeCentral_union, ?_⟩
  rw [hstep.exponents_union, hmax, hexp, show Multiset.replicate p e =
    Multiset.replicate (p - S.card) e + Multiset.replicate S.card e by
    rw [← Multiset.replicate_add, Nat.sub_add_cancel hqp], ← add_assoc,
    Multiset.add_sub_cancel_right]
end PublicMAT
end MultipleAdditionProof

/-! ### 4. MAT-partitions, dual exponent multisets, and MAT-free arrangements -/

section MATFree
section PrefixAndPartition
variable {K : Type u} [Field K] {V : Type v} [AddCommGroup V] [Module K V]
  {W : Type w} [AddCommGroup W] [Module K W]
/-- The `k`-th prefix `⋃_{i < k} π i` of an `n`-block ordered family `π` of arrangements. -/
noncomputable def matPrefix {n : ℕ} (π : Fin n → Finset (ℙ K (Dual K V))) (k : ℕ) :
    Finset (ℙ K (Dual K V)) := by
  classical exact (Finset.univ.filter fun i : Fin n ↦ i.1 < k).biUnion π
@[simp, grind =] theorem mem_matPrefix_iff {n : ℕ} {π : Fin n → Finset (ℙ K (Dual K V))}
    {k : ℕ} {H : ℙ K (Dual K V)} :
    H ∈ matPrefix π k ↔ ∃ i : Fin n, i.1 < k ∧ H ∈ π i := by classical simp [matPrefix]
lemma matPrefix_def [DecidableEq (ℙ K (Dual K V))] {n : ℕ}
    (π : Fin n → Finset (ℙ K (Dual K V))) (k : ℕ) :
    matPrefix π k = (Finset.univ.filter fun i : Fin n ↦ i.1 < k).biUnion π := by ext H; simp
@[simp] theorem matPrefix_zero {n : ℕ} (π : Fin n → Finset (ℙ K (Dual K V))) :
    matPrefix π 0 = ∅ := by ext H; simp
/-- Recursive decomposition `matPrefix π (k + 1) = matPrefix π k ∪ π k`. -/
theorem matPrefix_succ [DecidableEq (ℙ K (Dual K V))] {n : ℕ}
    (π : Fin n → Finset (ℙ K (Dual K V))) (k : Fin n) :
    matPrefix π (k.1 + 1) = matPrefix π k.1 ∪ π k := by
  ext H; simp only [mem_matPrefix_iff, Finset.mem_union]
  exact ⟨fun ⟨i, hi, hH⟩ ↦ (Nat.lt_succ_iff_lt_or_eq.mp hi).imp (fun hlt ↦ ⟨i, hlt, hH⟩)
      (fun heq ↦ (Fin.ext heq : i = k) ▸ hH),
    fun h ↦ h.elim (fun ⟨i, hi, hH⟩ ↦ ⟨i, Nat.lt_succ_of_lt hi, hH⟩)
      (fun hH ↦ ⟨k, Nat.lt_succ_self k.1, hH⟩)⟩
@[simp] theorem matPrefix_of_ge {n : ℕ} (π : Fin n → Finset (ℙ K (Dual K V))) {k : ℕ}
    (hk : n ≤ k) : matPrefix π k = matPrefix π n := by
  ext H; simp only [mem_matPrefix_iff]
  exact ⟨fun ⟨i, _, hH⟩ ↦ ⟨i, i.2, hH⟩, fun ⟨i, hi, hH⟩ ↦ ⟨i, lt_of_lt_of_le hi hk, hH⟩⟩
/-- At `k = n`, `matPrefix π n` coincides with `Finset.univ.biUnion π`. -/
theorem matPrefix_eq_biUnion_univ [DecidableEq (ℙ K (Dual K V))] {n : ℕ}
    (π : Fin n → Finset (ℙ K (Dual K V))) : matPrefix π n = Finset.univ.biUnion π := by
  ext H; simp [mem_matPrefix_iff]
/-- Pushforward of `matPrefix` along a linear equivalence `e : V ≃ₗ[K] W`. -/
theorem mapCentral_matPrefix (e : V ≃ₗ[K] W) {n : ℕ}
    (π : Fin n → Finset (ℙ K (Dual K V))) (k : ℕ) :
    mapCentral e (matPrefix π k) = matPrefix (fun i ↦ mapCentral e (π i)) k := by
  ext H'; simp [mem_mapCentral_iff]
/-- An ordered partition `π = (π₀ | ⋯ | π_{n-1})` of `A` is an **MAT-partition** (Cuntz–Mücksch)
if its blocks are nonempty, pairwise disjoint, with union `A`, and for every `k : Fin n`,
`rank (π k) = (π k).card`, `center (π k) ⊈ ⋃ H' ∈ matPrefix π k, hyperplane H'`, and
`(matPrefix π k).card - (restrictCentral (matPrefix π k) H).card = k` on `π k`. -/
def IsMATPartition {n : ℕ} (A : Finset (ℙ K (Dual K V)))
    (π : Fin n → Finset (ℙ K (Dual K V))) : Prop :=
  (∀ i : Fin n, (π i).Nonempty) ∧ Pairwise (fun i j ↦ Disjoint (π i) (π j)) ∧
  matPrefix π n = A ∧ (∀ k : Fin n, rank (π k) = (π k).card ∧
    ¬ ((center (π k) : Set V) ⊆ ⋃ H' ∈ matPrefix π k.1, (hyperplane H' : Set V)) ∧
    (∀ H ∈ π k, (matPrefix π k.1).card - (restrictCentral (matPrefix π k.1) H).card = k.1))
lemma isMATPartition_def {n : ℕ} (A : Finset (ℙ K (Dual K V)))
    (π : Fin n → Finset (ℙ K (Dual K V))) :
    IsMATPartition A π ↔
      (∀ i : Fin n, (π i).Nonempty) ∧ Pairwise (fun i j ↦ Disjoint (π i) (π j)) ∧
      matPrefix π n = A ∧ (∀ k : Fin n, rank (π k) = (π k).card ∧
        ¬ ((center (π k) : Set V) ⊆ ⋃ H' ∈ matPrefix π k.1, (hyperplane H' : Set V)) ∧
        (∀ H ∈ π k,
          (matPrefix π k.1).card - (restrictCentral (matPrefix π k.1) H).card = k.1)) := by rfl
/-- `IsMATPartition` written with `Finset.univ.biUnion π = A` and `insert H (matPrefix π k.1)`. -/
theorem isMATPartition_iff_biUnion [DecidableEq (ℙ K (Dual K V))] {n : ℕ}
    (A : Finset (ℙ K (Dual K V))) (π : Fin n → Finset (ℙ K (Dual K V))) :
    IsMATPartition A π ↔
      (∀ i : Fin n, (π i).Nonempty) ∧ Pairwise (fun i j ↦ Disjoint (π i) (π j)) ∧
      Finset.univ.biUnion π = A ∧ (∀ k : Fin n, rank (π k) = (π k).card ∧
        ¬ ((center (π k) : Set V) ⊆ ⋃ H' ∈ matPrefix π k.1, (hyperplane H' : Set V)) ∧
        (∀ H ∈ π k, (matPrefix π k.1).card -
          (restrictCentral (insert H (matPrefix π k.1)) H).card = k.1)) := by
  simp [isMATPartition_def, matPrefix_eq_biUnion_univ]
/-- A central hyperplane arrangement `A` is **MAT-free** if it admits an MAT-partition. -/
def IsMATFree (A : Finset (ℙ K (Dual K V))) : Prop :=
  ∃ (n : ℕ) (π : Fin n → Finset (ℙ K (Dual K V))), IsMATPartition A π
lemma isMATFree_def (A : Finset (ℙ K (Dual K V))) :
    IsMATFree A ↔ ∃ (n : ℕ) (π : Fin n → Finset (ℙ K (Dual K V))), IsMATPartition A π := by rfl
/-- Dual-partition exponent multiset `(|{i | t ≤ |π_i|}|)_{1 ≤ t ≤ ℓ}` in dimension `ℓ`. -/
def matDualExponents (ℓ : ℕ) {n : ℕ} (π : Fin n → Finset (ℙ K (Dual K V))) : Multiset ℕ :=
  (Finset.Icc 1 ℓ).val.map fun t ↦ (Finset.univ.filter fun i : Fin n ↦ t ≤ (π i).card).card
lemma matDualExponents_def (ℓ : ℕ) {n : ℕ} (π : Fin n → Finset (ℙ K (Dual K V))) :
    matDualExponents ℓ π = (Finset.Icc 1 ℓ).val.map
      fun t ↦ (Finset.univ.filter fun i : Fin n ↦ t ≤ (π i).card).card := by rfl
@[simp] theorem card_matDualExponents (ℓ : ℕ) {n : ℕ} (π : Fin n → Finset (ℙ K (Dual K V))) :
    (matDualExponents ℓ π).card = ℓ := by simp [matDualExponents_def]
private lemma icc_val_split {r ℓ : ℕ} (hr : r ≤ ℓ) :
    (Finset.Icc 1 ℓ).val = (Finset.Icc (r + 1) ℓ).val + (Finset.Icc 1 r).val := by
  have hdisj : Disjoint (Finset.Icc (r + 1) ℓ) (Finset.Icc 1 r) :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦ by rw [Finset.mem_Icc] at h1 h2; omega
  have hun : Finset.Icc 1 ℓ = Finset.Icc (r + 1) ℓ ∪ Finset.Icc 1 r := by
    ext t; simp only [Finset.mem_union, Finset.mem_Icc]; omega
  rw [hun, ← Finset.disjUnion_eq_union _ _ hdisj, Finset.disjUnion_val]
private lemma icc_map_card_filter_eq_replicate {k r : ℕ} (g : Fin k → ℕ) (hg : ∀ i, r ≤ g i) :
    (Finset.Icc 1 r).val.map (fun t ↦ (Finset.univ.filter fun i : Fin k ↦ t ≤ g i).card) =
      Multiset.replicate r k :=
  Multiset.eq_replicate.mpr ⟨by simp, fun d hd ↦ by
    obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.mp hd
    have ht_le : t ≤ r := (Finset.mem_Icc.mp (Finset.mem_def.mpr ht)).2
    rw [Finset.filter_eq_self.mpr fun i _ ↦ ht_le.trans (hg i)]; simp⟩
private lemma matDualExponents_zero_blocks (ℓ : ℕ) (π : Fin 0 → Finset (ℙ K (Dual K V))) :
    matDualExponents ℓ π = Multiset.replicate ℓ 0 :=
  Multiset.eq_replicate.mpr ⟨card_matDualExponents ℓ π, fun d hd ↦ by
    rw [matDualExponents_def] at hd; obtain ⟨_, -, rfl⟩ := Multiset.mem_map.mp hd; simp⟩
private lemma maxExponent_matDualExponents_of_min {ℓ m : ℕ} (hm : 0 < m)
    (π : Fin m → Finset (ℙ K (Dual K V))) (hpos : 1 ≤ (π ⟨m - 1, by omega⟩).card)
    (hle_ℓ : (π ⟨m - 1, by omega⟩).card ≤ ℓ)
    (hmin : ∀ i : Fin m, (π ⟨m - 1, by omega⟩).card ≤ (π i).card) :
    maxExponent (matDualExponents ℓ π) = m ∧
      maxExponentMultiplicity (matDualExponents ℓ π) = (π ⟨m - 1, by omega⟩).card := by
  let r := (π ⟨m - 1, by omega⟩).card
  let f := fun t : ℕ ↦ (Finset.univ.filter fun i : Fin m ↦ t ≤ (π i).card).card
  have hS₂ : ∀ d ∈ (Finset.Icc (r + 1) ℓ).val.map f, d < m := fun d hd ↦ by
    obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.mp hd
    have ht_gt : r + 1 ≤ t := (Finset.mem_Icc.mp (Finset.mem_def.mpr ht)).1
    refine lt_of_lt_of_eq (Finset.card_lt_card (t := Finset.univ) ⟨Finset.subset_univ _,
      fun hsub ↦ ?_⟩) (by simp)
    have := (Finset.mem_filter.mp (hsub (Finset.mem_univ ⟨m - 1, by omega⟩))).2
    dsimp only [r] at ht_gt; omega
  rw [matDualExponents_def, icc_val_split hle_ℓ, Multiset.map_add,
    icc_map_card_filter_eq_replicate (fun i ↦ (π i).card) hmin]
  exact ⟨maxExponent_eq_of_replicate_add hpos hS₂,
    maxExponentMultiplicity_eq_of_replicate_add hpos hS₂⟩
private lemma matDualExponents_snoc_step {ℓ m : ℕ}
    (π : Fin (m + 1) → Finset (ℙ K (Dual K V))) (hq_ℓ : (π (Fin.last m)).card ≤ ℓ)
    (hmin : ∀ i : Fin m, (π (Fin.last m)).card ≤ (π i.castSucc).card) :
    matDualExponents ℓ π =
      (matDualExponents ℓ (fun i : Fin m ↦ π i.castSucc) -
        Multiset.replicate (π (Fin.last m)).card m) +
        Multiset.replicate (π (Fin.last m)).card (m + 1) := by
  let q := (π (Fin.last m)).card
  let f₀ := fun t : ℕ ↦ (Finset.univ.filter fun i : Fin m ↦ t ≤ (π i.castSucc).card).card
  let f₁ := fun t : ℕ ↦ (Finset.univ.filter fun i : Fin (m + 1) ↦ t ≤ (π i).card).card
  have hS₂_eq : (Finset.Icc (q + 1) ℓ).val.map f₁ = (Finset.Icc (q + 1) ℓ).val.map f₀ :=
    Multiset.map_congr rfl fun t ht ↦ by
      have ht_gt : q + 1 ≤ t := (Finset.mem_Icc.mp (Finset.mem_def.mpr ht)).1
      have hmap : (Finset.univ.filter fun i : Fin (m + 1) ↦ t ≤ (π i).card) =
          (Finset.univ.filter fun i : Fin m ↦ t ≤ (π i.castSucc).card).map Fin.castSuccEmb := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Fin.castSuccEmb_apply]; constructor
        · intro hi; cases i using Fin.lastCases with
          | last => dsimp only [q] at ht_gt; omega
          | cast j => exact ⟨j, hi, rfl⟩
        · rintro ⟨j, hj, rfl⟩; exact hj
      simp [f₁, f₀, hmap]
  rw [matDualExponents_def, matDualExponents_def, icc_val_split hq_ℓ, Multiset.map_add,
    Multiset.map_add, icc_map_card_filter_eq_replicate (fun i ↦ (π i.castSucc).card) hmin,
    icc_map_card_filter_eq_replicate (fun i ↦ (π i).card) (fun i ↦ Fin.lastCases le_rfl hmin i),
    hS₂_eq, Multiset.add_sub_cancel_right]

namespace IsMATPartition
variable {n : ℕ} {A : Finset (ℙ K (Dual K V))} {π : Fin n → Finset (ℙ K (Dual K V))}
/-- Every block `π i` of an MAT-partition is nonempty. -/
theorem nonempty_part (h : IsMATPartition A π) (i : Fin n) : (π i).Nonempty := h.1 i
/-- Distinct blocks of an MAT-partition are disjoint. -/
theorem pairwise_disjoint (h : IsMATPartition A π) : Pairwise (fun i j ↦ Disjoint (π i) (π j)) :=
  h.2.1
/-- Each block `π k` is disjoint from the preceding prefix `matPrefix π k.1`. -/
theorem disjoint_matPrefix (h : IsMATPartition A π) (k : Fin n) :
    Disjoint (matPrefix π k.1) (π k) :=
  Finset.disjoint_left.mpr fun _ hpre hπk ↦ by
    obtain ⟨i, hi, hHi⟩ := mem_matPrefix_iff.mp hpre
    exact Finset.disjoint_left.mp (h.pairwise_disjoint (Fin.ne_of_lt hi)) hHi hπk
/-- **Prefix closure of MAT-partitions**: for every `m ≤ n`, the first `m` blocks of an
MAT-partition `π` form an MAT-partition of `matPrefix π m`. -/
theorem take (h : IsMATPartition A π) {m : ℕ} (hm : m ≤ n) :
    IsMATPartition (matPrefix π m) (fun i : Fin m ↦ π (i.castLE hm)) := by
  have hpre : ∀ r ≤ m, matPrefix (fun i : Fin m ↦ π (i.castLE hm)) r = matPrefix π r :=
    fun r hr ↦ by
      ext H; simp only [mem_matPrefix_iff]
      exact ⟨fun ⟨i, hi, hH⟩ ↦ ⟨i.castLE hm, hi, hH⟩,
        fun ⟨j, hj, hH⟩ ↦ ⟨⟨j.1, lt_of_lt_of_le hj hr⟩, hj, hH⟩⟩
  refine ⟨fun i ↦ h.1 (i.castLE hm),
    fun i j hij ↦ h.2.1 ((Fin.castLE_injective hm).ne hij), hpre m le_rfl, fun k ↦ ?_⟩
  rw [hpre k.1 k.2.le]; exact h.2.2.2 (k.castLE hm)
/-- `IsMATPartition` is preserved by linear equivalences of ambient spaces. -/
theorem mapCentral (e : V ≃ₗ[K] W) (h : IsMATPartition A π) :
    IsMATPartition (HyperplaneArrangement.mapCentral e A)
      (fun i ↦ HyperplaneArrangement.mapCentral e (π i)) := by
  refine ⟨fun i ↦ by dsimp only; rw [mapCentral_def]; exact (h.1 i).map,
    fun i j hij ↦ by
      dsimp only; rw [mapCentral_def, mapCentral_def, Finset.disjoint_map]; exact h.2.1 hij,
    by rw [← mapCentral_matPrefix, h.2.2.1], fun k ↦ ?_⟩
  obtain ⟨hrk, hnsub, hmult⟩ := h.2.2.2 k
  refine ⟨by rw [rank_mapCentral, card_mapCentral, hrk], fun hsub ↦ hnsub ?_, fun H' hH' ↦ ?_⟩
  · rw [← center_mapCentral_subset_biUnion_iff e (matPrefix π k.1) (π k), mapCentral_matPrefix]
    exact hsub
  · obtain ⟨H, hH, rfl⟩ := (mem_mapCentral_iff_exists e).mp hH'
    rw [← mapCentral_matPrefix, card_mapCentral, restrictCentral_mapCentral, card_mapCentral]
    exact hmult H hH
end IsMATPartition

/-- `IsMATFree` is invariant under linear equivalences of ambient spaces. -/
theorem isMATFree_mapCentral_iff (e : V ≃ₗ[K] W) (A : Finset (ℙ K (Dual K V))) :
    IsMATFree (mapCentral e A) ↔ IsMATFree A :=
  ⟨fun ⟨n, π, hπ⟩ ↦ ⟨n, fun i ↦ mapCentral e.symm (π i), by simpa using hπ.mapCentral e.symm⟩,
    fun ⟨n, π, hπ⟩ ↦ ⟨n, fun i ↦ mapCentral e (π i), hπ.mapCentral e⟩⟩
/-- The empty central arrangement is MAT-free (with the empty `0`-block partition). -/
theorem isMATFree_empty : IsMATFree (∅ : Finset (ℙ K (Dual K V))) :=
  ⟨0, Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, matPrefix_zero _, fun k ↦ k.elim0⟩
private lemma isMATFree_of_rank_eq_card {A : Finset (ℙ K (Dual K V))} (hA : A.Nonempty)
    (hrk : rank A = A.card) : IsMATFree A := by
  refine ⟨1, fun _ ↦ A, fun _ ↦ hA, fun i j hij ↦ absurd (Subsingleton.elim i j) hij,
    by ext H; simp, fun k ↦ ⟨hrk, fun hsub ↦ ?_, fun _ _ ↦ by simp [restrictCentral_empty]⟩⟩
  have h0 := hsub (Submodule.zero_mem (center A)); simp at h0
/-- Every singleton central arrangement `{H}` is MAT-free (with a `1`-block partition). -/
theorem isMATFree_singleton (H : ℙ K (Dual K V)) : IsMATFree ({H} : Finset (ℙ K (Dual K V))) :=
  isMATFree_of_rank_eq_card (Finset.singleton_nonempty H) (by simp)
private lemma card_restrictCentral_eq_of_not_center_le {B : Finset (ℙ K (Dual K V))}
    {H : ℙ K (Dual K V)} (hHB : H ∉ B) (hrk : rank B = B.card)
    (hnot_le : ¬ center B ≤ hyperplane H) : (restrictCentral B H).card = B.card := by
  classical
  set C := insert H B; have hC_card : C.card = B.card + 1 := Finset.card_insert_of_notMem hHB
  have hC_rk : rank C = C.card := by
    let q_map := Submodule.factor (center_mono (Finset.subset_insert H B))
    obtain ⟨v₀, hv₀B, hv₀H⟩ : ∃ v ∈ center B, v ∉ hyperplane H := by
      by_contra hall; push Not at hall; exact hnot_le hall
    let x₀ : V ⧸ center C := Submodule.Quotient.mk v₀
    have hx₀_ne : x₀ ≠ 0 := fun h0 ↦ hv₀H <| by
      have hvC := (Submodule.Quotient.mk_eq_zero _).mp h0; rw [center_insert] at hvC; exact hvC.1
    have : Nontrivial ↥(LinearMap.ker q_map) :=
      ⟨⟨⟨x₀, LinearMap.mem_ker.mpr ((Submodule.Quotient.mk_eq_zero _).mpr hv₀B)⟩, 0,
        fun hEq ↦ hx₀_ne (congrArg Subtype.val hEq)⟩⟩
    have hpos : 0 < finrank K ↥(LinearMap.ker q_map) := Module.finrank_pos
    have hrn := LinearMap.finrank_range_add_finrank_ker q_map
    rw [LinearMap.range_eq_top.mpr (Submodule.factor_surjective _), finrank_top,
      ← rank_def B, ← rank_def C] at hrn; have hle := rank_le_card C; omega
  rw [← restrictCentral_insert_self B H, restrictCentral_def, Finset.card_image_of_injective]
  · rw [Finset.card_attach, Finset.erase_insert hHB]
  · intro ⟨H₁, h₁⟩ ⟨H₂, h₂⟩ hEq; by_contra hne_sub
    have hne12 : H₁ ≠ H₂ := fun h ↦ hne_sub (Subtype.ext h)
    have hhyp := congrArg hyperplane hEq
    rw [hyperplane_restrictPoint, hyperplane_restrictPoint] at hhyp
    have hH₂C : H₂ ∈ C := Finset.erase_subset H C h₂
    have hle_H₂ : center (C.erase H₂) ≤ hyperplane H₂ := fun v hv ↦ by
      have hvH : v ∈ hyperplane H := mem_center_iff.mp hv H
        (Finset.mem_erase.mpr ⟨(Finset.ne_of_mem_erase h₂).symm, Finset.mem_insert_self H B⟩)
      have hmem : (⟨v, hvH⟩ : ↥(hyperplane H)) ∈ (hyperplane H₁).comap (hyperplane H).subtype :=
        mem_center_iff.mp hv H₁ (Finset.mem_erase.mpr ⟨hne12, Finset.erase_subset H C h₁⟩)
      rwa [hhyp] at hmem
    have hcenter_eq : center C = center (C.erase H₂) := by
      conv_lhs => rw [← Finset.insert_erase hH₂C, center_insert]
      exact inf_eq_right.mpr hle_H₂
    have hrk_eq : rank C = rank (C.erase H₂) := by rw [rank_def, rank_def, hcenter_eq]
    have := rank_le_card (C.erase H₂); have := Finset.card_erase_of_mem hH₂C; omega
/-- In any MAT-partition with `1 < n`, `(π 1).card < (π 0).card`. -/
theorem IsMATPartition.card_zero_gt_one {n : ℕ} {A : Finset (ℙ K (Dual K V))}
    {π : Fin n → Finset (ℙ K (Dual K V))} (h : IsMATPartition A π) (h1 : 1 < n) :
    (π ⟨1, h1⟩).card < (π ⟨0, by omega⟩).card := by
  let i₀ : Fin n := ⟨0, by omega⟩; let i₁ : Fin n := ⟨1, h1⟩
  have hpre1 : matPrefix π 1 = π i₀ := by
    ext H; simp only [mem_matPrefix_iff]
    exact ⟨fun ⟨i, hi, hH⟩ ↦ (Fin.ext (by dsimp [i₀]; omega) : i = i₀) ▸ hH,
      fun hH ↦ ⟨i₀, by simp [i₀], hH⟩⟩
  obtain ⟨hrk₀, -, -⟩ := h.2.2.2 i₀; obtain ⟨hrk₁, hnsub₁, hmult₁⟩ := h.2.2.2 i₁
  have hdisj01 : Disjoint (π i₀) (π i₁) := h.pairwise_disjoint (Fin.ne_of_lt (by simp [i₀, i₁]))
  have hle_center : center (π i₀) ≤ center (π i₁) := le_center_iff.mpr fun H hH ↦ by
    by_contra hnot_le; have hm := hmult₁ H hH; dsimp only [i₁] at hm
    rw [hpre1, card_restrictCentral_eq_of_not_center_le (Finset.disjoint_right.mp hdisj01 hH)
      hrk₀ hnot_le, Nat.sub_self] at hm; exact zero_ne_one hm
  have hcard_le : (π i₁).card ≤ (π i₀).card := by
    rw [← hrk₁, ← hrk₀, rank_def, rank_def]
    exact LinearMap.finrank_le_finrank_of_surjective (Submodule.factor_surjective hle_center)
  refine lt_of_le_of_ne hcard_le fun hEq ↦ hnsub₁ ?_
  have hinj : Function.Injective (Submodule.factor hle_center) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [← rank_def, ← rank_def, hrk₀, hrk₁, hEq])).mpr
      (Submodule.factor_surjective hle_center)
  have hcenter_eq : center (π i₁) = center (π i₀) := le_antisymm
    (fun v hv ↦ (Submodule.Quotient.mk_eq_zero _).mp <| hinj <| by
      change Submodule.Quotient.mk v = 0; exact (Submodule.Quotient.mk_eq_zero _).mpr hv)
    hle_center
  obtain ⟨H₀, hH₀⟩ := h.1 i₀; intro v hv; rw [SetLike.mem_coe, hcenter_eq] at hv; rw [hpre1]
  exact Set.mem_biUnion hH₀ (center_le_hyperplane hH₀ hv)
end PrefixAndPartition
section FiniteDimMATFree
variable {K : Type u} [Field K] {V : Type v} [AddCommGroup V] [Module K V] [Module.Finite K V]
private lemma matPartition_induction {n : ℕ} {A : Finset (ℙ K (Dual K V))}
    {π : Fin n → Finset (ℙ K (Dual K V))} (h : IsMATPartition A π) :
    IsFreeCentral A ∧ exponents A = matDualExponents (finrank K V) π ∧
      (∀ i : Fin n, (π i).card ≤ finrank K V) ∧
      (∀ i j : Fin n, 1 ≤ i.1 → i ≤ j → (π j).card ≤ (π i).card) := by
  induction n generalizing A with
  | zero =>
    obtain rfl : A = ∅ := by rw [← h.2.2.1, matPrefix_zero]
    exact ⟨isFreeCentral_empty,
      exponents_empty.trans (matDualExponents_zero_blocks (finrank K V) π).symm,
      fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  | succ m ih =>
    let π_init : Fin m → Finset (ℙ K (Dual K V)) := fun i ↦ π (i.castLE (Nat.le_succ m))
    have hπ_init_eq : (fun i : Fin m ↦ π i.castSucc) = π_init :=
      funext fun _ ↦ congrArg π (Fin.ext rfl)
    set A_m := matPrefix π m; set S := π (Fin.last m)
    have h_init : IsMATPartition A_m π_init := h.take (Nat.le_succ m)
    obtain ⟨hfree_m, hexp_m, hle_fin_m, hanti_m⟩ := ih h_init
    have hdisj : Disjoint A_m S := h.disjoint_matPrefix (Fin.last m)
    have hA_eq : A = A_m.disjUnion S hdisj := by
      classical
      rw [← h.2.2.1, Finset.disjUnion_eq_union]
      simpa [A_m, S] using matPrefix_succ π (Fin.last m)
    obtain ⟨hrk_S, hnsub_S, hmult_S⟩ := h.2.2.2 (Fin.last m)
    have hS_fin : S.card ≤ finrank K V := hrk_S ▸ rank_le_finrank S
    have hall_fin : ∀ i : Fin (m + 1), (π i).card ≤ finrank K V := fun i ↦
      Fin.lastCases hS_fin (fun j ↦ by
        rw [show j.castSucc = j.castLE (Nat.le_succ m) from Fin.ext rfl]; exact hle_fin_m j) i
    by_cases hm0 : m = 0
    · subst hm0
      have hmax0 : maxExponent (exponents A_m) = 0 := by
        rw [hexp_m, matDualExponents_zero_blocks]
        exact maxExponent_eq_zero_iff.mpr fun d hd ↦ Multiset.eq_of_mem_replicate hd
      have hstep : IsMATStep A_m S :=
        ⟨hfree_m, hdisj, hrk_S, hnsub_S, fun H hH ↦ (hmult_S H hH).trans hmax0.symm⟩
      rw [hA_eq]; refine ⟨hstep.isFreeCentral_disjUnion, ?_, hall_fin,
        fun i _ hi _ ↦ absurd hi (by have := i.2; omega)⟩
      rw [hstep.exponents_disjUnion, hmax0, hexp_m, ← hπ_init_eq,
        matDualExponents_snoc_step π hS_fin (fun i ↦ i.elim0)]
    · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
      have hmin_init (i : Fin m) : (π_init ⟨m - 1, by omega⟩).card ≤ (π_init i).card := by
        by_cases hi0 : i.1 = 0
        · rw [show i = ⟨0, hm_pos⟩ from Fin.ext hi0]; by_cases hm1 : m = 1; · subst hm1; rfl
          · have := h_init.card_zero_gt_one (by omega)
            have := hanti_m ⟨1, by omega⟩ ⟨m - 1, by omega⟩ le_rfl (Fin.mk_le_mk.mpr (by omega))
            omega
        · exact hanti_m i ⟨m - 1, by omega⟩ (by omega) (Fin.mk_le_mk.mpr (by omega))
      obtain ⟨hmax_m, hmult_m⟩ := maxExponent_matDualExponents_of_min hm_pos π_init
        (Finset.card_pos.mpr (h_init.1 ⟨m - 1, by omega⟩)) (hle_fin_m ⟨m - 1, by omega⟩) hmin_init
      have hstep : IsMATStep A_m S := ⟨hfree_m, hdisj, hrk_S, hnsub_S,
        fun H hH ↦ (hmult_S H hH).trans (by rw [hexp_m, hmax_m]; rfl)⟩
      have hS_le_prev : S.card ≤ (π_init ⟨m - 1, by omega⟩).card := by
        have h1 := hstep.card_le_maxExponentMultiplicity; rwa [hexp_m, hmult_m] at h1
      have hmin_S (i : Fin m) : S.card ≤ (π i.castSucc).card := by
        rw [show i.castSucc = i.castLE (Nat.le_succ m) from Fin.ext rfl]
        exact hS_le_prev.trans (hmin_init i)
      have hanti_succ : ∀ i j : Fin (m + 1), 1 ≤ i.1 → i ≤ j → (π j).card ≤ (π i).card := by
        intro i j hi hij; by_cases hj : j = Fin.last m
        · subst hj; by_cases hi_last : i = Fin.last m; · subst hi_last; exact le_rfl
          · exact hmin_S ⟨i.1, lt_of_le_of_ne (Nat.le_of_lt_succ i.2) fun h ↦ hi_last (Fin.ext h)⟩
        · have hj_lt : j.1 < m := lt_of_le_of_ne (Nat.le_of_lt_succ j.2) fun h ↦ hj (Fin.ext h)
          exact hanti_m ⟨i.1, lt_of_le_of_lt hij hj_lt⟩ ⟨j.1, hj_lt⟩ hi hij
      rw [hA_eq]; refine ⟨hstep.isFreeCentral_disjUnion, ?_, hall_fin, hanti_succ⟩
      rw [hstep.exponents_disjUnion, hexp_m, hmax_m, ← hπ_init_eq,
        matDualExponents_snoc_step π hS_fin hmin_S]
namespace IsMATPartition
variable {n : ℕ} {A : Finset (ℙ K (Dual K V))} {π : Fin n → Finset (ℙ K (Dual K V))}
/-- Every central arrangement admitting an MAT-partition is free. -/
theorem isFreeCentral (h : IsMATPartition A π) : IsFreeCentral A := (matPartition_induction h).1
/-- For any MAT-partition `π` of `A`, `exponents A` is the dual partition `matDualExponents`. -/
theorem exponents_eq (h : IsMATPartition A π) :
    exponents A = matDualExponents (finrank K V) π := (matPartition_induction h).2.1
/-- Every block `π i` of an MAT-partition has cardinality at most `finrank K V`. -/
theorem card_le_finrank (h : IsMATPartition A π) (i : Fin n) :
    (π i).card ≤ finrank K V := (matPartition_induction h).2.2.1 i
/-- From block `1` onward, block sizes of an MAT-partition are antitone. -/
theorem card_antitone_tail (h : IsMATPartition A π) {i j : Fin n} (hi : 1 ≤ i.1) (hij : i ≤ j) :
    (π j).card ≤ (π i).card := (matPartition_induction h).2.2.2 i j hi hij
/-- Block sizes of an MAT-partition are antitone across all indices `i ≤ j`. -/
theorem card_antitone (h : IsMATPartition A π) : Antitone (fun i : Fin n ↦ (π i).card) :=
  fun i j hij ↦ by
    dsimp only; by_cases hi0 : i.1 = 0
    · by_cases hj0 : j.1 = 0; · rw [show i = j from Fin.ext (hi0.trans hj0.symm)]
      · have h1n : 1 < n := lt_of_le_of_lt (Nat.pos_of_ne_zero hj0) j.2
        have := h.card_zero_gt_one h1n
        have := h.card_antitone_tail (i := ⟨1, h1n⟩) (j := j) le_rfl (Fin.mk_le_mk.mpr (by omega))
        rw [show i = ⟨0, by omega⟩ from Fin.ext hi0]; omega
    · exact h.card_antitone_tail (Nat.pos_of_ne_zero hi0) hij
/-- The sum of `matDualExponents (finrank K V) π` equals `A.card`. -/
theorem sum_matDualExponents (h : IsMATPartition A π) :
    (matDualExponents (finrank K V) π).sum = A.card := by
  rw [← h.exponents_eq, h.isFreeCentral.sum_exponents]
/-- Every step `(matPrefix π k.1, π k)` of an MAT-partition is a valid `IsMATStep`. -/
theorem isMATStep (h : IsMATPartition A π) (k : Fin n) : IsMATStep (matPrefix π k.1) (π k) := by
  obtain ⟨m, hm⟩ := k; have hpre := h.take hm.le; obtain ⟨hrk, hnsub, hmult⟩ := h.2.2.2 ⟨m, hm⟩
  have hmax : maxExponent (exponents (matPrefix π m)) = m := by
    rw [hpre.exponents_eq]; by_cases hm0 : m = 0
    · subst hm0; rw [matDualExponents_zero_blocks]
      exact maxExponent_eq_zero_iff.mpr fun d hd ↦ Multiset.eq_of_mem_replicate hd
    · exact (maxExponent_matDualExponents_of_min (Nat.pos_of_ne_zero hm0)
        (fun i : Fin m ↦ π (i.castLE hm.le))
        (Finset.card_pos.mpr (hpre.1 ⟨m - 1, by omega⟩)) (hpre.card_le_finrank ⟨m - 1, by omega⟩)
        (fun i ↦ hpre.card_antitone (Fin.mk_le_mk.mpr (by omega)))).1
  exact ⟨hpre.isFreeCentral, h.disjoint_matPrefix ⟨m, hm⟩, hrk, hnsub,
    fun H hH ↦ (hmult H hH).trans hmax.symm⟩
end IsMATPartition
/-- **MAT-free implies free** (Abe–Barakat–Cuntz–Hoge–Terao / Cuntz–Mücksch): every MAT-free
central hyperplane arrangement over an arbitrary field `K` is free. -/
theorem IsMATFree.isFreeCentral {A : Finset (ℙ K (Dual K V))} (h : IsMATFree A) :
    IsFreeCentral A := by obtain ⟨_, _, hπ⟩ := h; exact hπ.isFreeCentral
end FiniteDimMATFree
end MATFree

/-! ### 5. Non-vacuity and sharpness witnesses -/
section Witnesses
private lemma card_sub_card_restrictCentral_of_free_insert {K : Type*} [Field K] {V : Type*}
    [AddCommGroup V] [Module K V] [Module.Finite K V] [DecidableEq (ℙ K (Dual K V))]
    {A' : Finset (ℙ K (Dual K V))} {H : ℙ K (Dual K V)} {e : ℕ} (hH : H ∉ A')
    (hA' : IsFreeCentral A') (hins : IsFreeCentral (insert H A'))
    (hcnt : (exponents A').count (e + 1) < (exponents (insert H A')).count (e + 1)) :
    A'.card - (restrictCentral A' H).card = e := by
  have her : (insert H A').erase H = A' := Finset.erase_insert hH
  obtain ⟨hres, d, hd1, hd2⟩ := exists_exponents_add_of_isFreeCentral_of_erase
    (Finset.mem_insert_self H A') hins (by rw [her]; exact hA')
  rw [restrictCentral_insert_self] at hres hd1 hd2; rw [her] at hd2
  have hsum : A'.card = (restrictCentral A' H).card + d := by
    simpa [hA'.sum_exponents, hres.sum_exponents] using congrArg Multiset.sum hd2
  have hde : d = e := by
    by_contra hne; rw [hd1, hd2, Multiset.count_add, Multiset.count_add] at hcnt
    have h0 : ({d + 1} : Multiset ℕ).count (e + 1) = 0 :=
      Multiset.count_eq_zero.mpr (by simp; omega)
    rw [h0, add_zero] at hcnt; omega
  omega
section ArbitraryField
variable (K : Type u) [Field K]
/-- Positive witness: `coordPlanesCentral K` in `Fin 2 → K` is MAT-free (`1`-block partition). -/
theorem isMATFree_coordPlanesCentral : IsMATFree (coordPlanesCentral K) :=
  isMATFree_of_rank_eq_card (Finset.card_pos.mp (by rw [coordPlanesCentral_card]; omega))
    (by rw [rank_coordPlanesCentral, coordPlanesCentral_card])
private def diagHyperplane : ℙ K (Dual K (Fin 2 → K)) :=
  Projectivization.mk K (braidForm K (0 : Fin 2) 1) (braidForm_ne_zero K (by decide))
private lemma diagHyperplane_ne_projCoord (i : Fin 2) :
    diagHyperplane K ≠ projCoordHyperplane K i := fun hEq ↦ by
  have hv : (fun _ : Fin 2 ↦ (1 : K)) ∈ hyperplane (diagHyperplane K) := by
    simp [diagHyperplane, hyperplane_mk, braidForm_apply]
  rw [hEq, hyperplane_projCoordHyperplane, LinearMap.mem_ker, LinearMap.proj_apply] at hv
  exact one_ne_zero hv
/-- The central arrangement of three lines `{x₀ = 0, x₁ = 0, x₀ - x₁ = 0}` in `Fin 2 → K`. -/
noncomputable def threeLinesCentral : Finset (ℙ K (Dual K (Fin 2 → K))) := by
  classical exact {projCoordHyperplane K (0 : Fin 2), projCoordHyperplane K 1, diagHyperplane K}
/-- Multi-step witness: `threeLinesCentral K` has a `2`-block MAT-partition of sizes `2 > 1`. -/
theorem isMATFree_threeLinesCentral : IsMATFree (threeLinesCentral K) := by
  classical
  let H₀ := projCoordHyperplane K (0 : Fin 2); let H₁ := projCoordHyperplane K (1 : Fin 2)
  let Hd := diagHyperplane K
  have h01 : H₀ ≠ H₁ := fun h ↦ Fin.zero_ne_one (projCoordHyperplane_injective K h)
  have hHd : Hd ∉ ({H₀, H₁} : Finset _) := by simp [Hd, H₀, H₁, diagHyperplane_ne_projCoord]
  let π : Fin 2 → Finset (ℙ K (Dual K (Fin 2 → K))) := ![{H₀, H₁}, {Hd}]
  refine ⟨2, π, fun i ↦ by fin_cases i <;> simp [π], fun i j hij ↦ ?_, ?_, fun k ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;>
      simp_all [π, Finset.disjoint_singleton_right, Finset.disjoint_singleton_left]
  · ext H
    simp only [mem_matPrefix_iff, threeLinesCentral, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨i, _, hH⟩ ↦ by fin_cases i <;> simp [π, H₀, H₁, Hd] at hH <;> tauto,
      fun hH ↦ by rcases hH with rfl | rfl | rfl; exacts [⟨0, by decide, by simp [π, H₀]⟩,
        ⟨0, by decide, by simp [π, H₁]⟩, ⟨1, by decide, by simp [π, Hd]⟩]⟩
  · fin_cases k
    · have hrk0 : rank ({H₀, H₁} : Finset _) = 2 := by
        rw [rank_def, center_insert, center_singleton, finrank_quotient_inf_hyperplane h01]
      refine ⟨by simp [π, Finset.card_pair h01, hrk0], fun hsub ↦ ?_,
        fun _ _ ↦ by simp [restrictCentral_empty]⟩
      have h0 := hsub (Submodule.zero_mem _); simp at h0
    · have hpre1 : matPrefix π 1 = {H₀, H₁} := by
        ext H; simp only [mem_matPrefix_iff]
        exact ⟨fun ⟨i, hi, hH⟩ ↦ by simpa [show i = 0 from Fin.ext (by omega), π] using hH,
          fun hH ↦ ⟨0, by decide, by simpa [π] using hH⟩⟩
      refine ⟨by simp [π], fun hsub ↦ ?_, fun H hH ↦ ?_⟩
      · have hv₁ : (fun _ : Fin 2 ↦ (1 : K)) ∈ center ({Hd} : Finset _) := by
          simp [Hd, diagHyperplane, hyperplane_mk, braidForm_apply]
        have hv₁_u := hsub hv₁; rw [hpre1] at hv₁_u
        simp only [Set.mem_iUnion, SetLike.mem_coe, Finset.mem_insert,
          Finset.mem_singleton] at hv₁_u
        rcases hv₁_u with ⟨_, rfl | rfl, hvH'⟩ <;>
          · rw [hyperplane_projCoordHyperplane, LinearMap.mem_ker, LinearMap.proj_apply] at hvH'
            exact one_ne_zero hvH'
      · obtain rfl : H = Hd := by simpa [π] using hH
        rw [hpre1]; refine card_sub_card_restrictCentral_of_free_insert hHd
          (isFreeCentral_of_finrank_eq_two (by simp) _)
          (isFreeCentral_of_finrank_eq_two (by simp) _) ?_
        rw [exponents_of_finrank_eq_two (by simp) (by simp),
          exponents_of_finrank_eq_two (by simp) (by simp),
          Finset.card_insert_of_notMem hHd, Finset.card_pair h01]; decide
/-- Negative witness: over every field `K`, `genericFourPlanesCentral K` is not MAT-free. -/
theorem not_isMATFree_genericFourPlanesCentral : ¬ IsMATFree (genericFourPlanesCentral K) :=
  fun h ↦ not_isFreeCentral_genericFourPlanesCentral K h.isFreeCentral
end ArbitraryField
section Sharpness
private def form2Q (a b : ℚ) : Dual ℚ (Fin 2 → ℚ) :=
  a • LinearMap.proj (R := ℚ) (φ := fun _ : Fin 2 ↦ ℚ) 0 +
    b • LinearMap.proj (R := ℚ) (φ := fun _ : Fin 2 ↦ ℚ) 1
private lemma form2Q_ne_zero {a b : ℚ} (hab : a ≠ 0 ∨ b ≠ 0) : form2Q a b ≠ 0 := fun h ↦ by
  rcases hab with ha | hb
  · exact ha (by simpa [form2Q] using LinearMap.congr_fun h (Pi.single (0 : Fin 2) 1))
  · exact hb (by simpa [form2Q] using LinearMap.congr_fun h (Pi.single (1 : Fin 2) 1))
private def line2Q (a b : ℚ) (hab : a ≠ 0 ∨ b ≠ 0) : ℙ ℚ (Dual ℚ (Fin 2 → ℚ)) :=
  Projectivization.mk ℚ (form2Q a b) (form2Q_ne_zero hab)
private lemma line2Q_ne {a₁ b₁ a₂ b₂ : ℚ} {h₁ : a₁ ≠ 0 ∨ b₁ ≠ 0} {h₂ : a₂ ≠ 0 ∨ b₂ ≠ 0}
    (hdet : a₁ * b₂ - a₂ * b₁ ≠ 0) : line2Q a₁ b₁ h₁ ≠ line2Q a₂ b₂ h₂ := fun hEq ↦ by
  have hv : (![-b₁, a₁] : Fin 2 → ℚ) ∈ hyperplane (line2Q a₁ b₁ h₁) := by
    simp [line2Q, hyperplane_mk, form2Q]; ring
  rw [hEq] at hv; simp only [line2Q, hyperplane_mk, LinearMap.mem_ker, form2Q,
    LinearMap.add_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one] at hv
  exact hdet (by linarith)
/-- Sharpness of condition (2) in `multiple_addition`: without `center S ⊈ ⋃_{H ∈ A'} H`,
the MAT exponent shift formula can fail (`{1, 3, 0} ≠ {0, 2, 2}`). -/
theorem exists_not_exponents_shift_without_center_cond :
    ∃ (A' S : Finset (ℙ ℚ (Dual ℚ ((Fin 2 → ℚ) × ℚ)))) (hdisj : Disjoint A' S),
      IsFreeCentral A' ∧ S.card = 2 ∧ rank S = S.card ∧
      (∀ H ∈ S, A'.card - (restrictCentral A' H).card = maxExponent (exponents A')) ∧
      ((center S : Set ((Fin 2 → ℚ) × ℚ)) ⊆ ⋃ H ∈ A', (hyperplane H : Set ((Fin 2 → ℚ) × ℚ))) ∧
      exponents (A'.disjUnion S hdisj) ≠
        (exponents A' - Multiset.replicate S.card (maxExponent (exponents A'))) +
          Multiset.replicate S.card (maxExponent (exponents A') + 1) := by
  classical
  let L₀ := line2Q 1 0 (Or.inl one_ne_zero); let L₁ := line2Q 0 1 (Or.inr one_ne_zero)
  let Ld := line2Q 1 (-1) (Or.inl one_ne_zero); let Ls := line2Q 1 1 (Or.inl one_ne_zero)
  have h01 : L₀ ≠ L₁ := line2Q_ne (by norm_num); have hds : Ld ≠ Ls := line2Q_ne (by norm_num)
  let B₀ : Finset (ℙ ℚ (Dual ℚ (Fin 2 → ℚ))) := {L₀, L₁}
  let B₁ : Finset (ℙ ℚ (Dual ℚ (Fin 2 → ℚ))) := {Ld, Ls}
  let A' : Finset (ℙ ℚ (Dual ℚ ((Fin 2 → ℚ) × ℚ))) := prodCentral B₀ ∅
  let S : Finset (ℙ ℚ (Dual ℚ ((Fin 2 → ℚ) × ℚ))) := prodCentral B₁ ∅
  have hdisj_B : Disjoint B₀ B₁ := by
    simp only [B₀, B₁, Finset.disjoint_insert_left, Finset.disjoint_singleton_left,
      Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨⟨line2Q_ne (by norm_num), line2Q_ne (by norm_num)⟩,
      line2Q_ne (by norm_num), line2Q_ne (by norm_num)⟩
  have hdisj : Disjoint A' S := Finset.disjoint_left.mpr fun H hHA' hHS ↦ by
    simp only [A', S, mem_prodCentral_iff, Finset.notMem_empty, false_and, exists_false,
      or_false] at hHA' hHS
    obtain ⟨L', hL', rfl⟩ := hHA'; obtain ⟨L'', hL'', hEq⟩ := hHS
    exact Finset.disjoint_left.mp hdisj_B hL' (inlDual_injective hEq ▸ hL'')
  have hfree_B₀ : IsFreeCentral B₀ := isFreeCentral_of_finrank_eq_two (by simp) B₀
  have hfree_A' : IsFreeCentral A' := hfree_B₀.prodCentral isFreeCentral_empty
  have hB₀_card : B₀.card = 2 := Finset.card_pair h01
  have hB₁_card : B₁.card = 2 := Finset.card_pair hds
  have hexp_A' : exponents A' = {0} + Multiset.replicate 2 1 := by
    rw [exponents_prodCentral hfree_B₀ isFreeCentral_empty,
      exponents_of_finrank_eq_two (by simp) ⟨L₀, by simp [B₀]⟩, hB₀_card, exponents_empty]
    simp [add_comm]
  have hmax_A' : maxExponent (exponents A') = 1 :=
    hexp_A' ▸ maxExponent_eq_of_replicate_add (by omega) (by simp)
  have hS_card : S.card = 2 := by rw [card_prodCentral, hB₁_card]; simp
  have hrk_B₁ : rank B₁ = 2 := by
    rw [rank_def, center_insert, center_singleton, finrank_quotient_inf_hyperplane hds]
  have hrk_S : rank S = S.card := by rw [rank_prodCentral, rank_empty, add_zero, hrk_B₁, hS_card]
  have hcenter_B₁ : center B₁ = ⊥ :=
    (isEssentialCentral_def _).mp ((isEssentialCentral_iff_rank_eq _).mpr (by simpa using hrk_B₁))
  have hmult : ∀ H ∈ S, A'.card - (restrictCentral A' H).card = maxExponent (exponents A') := by
    intro H hHS; rw [hmax_A']
    obtain ⟨L, hLB₁, rfl⟩ : ∃ L ∈ B₁, inlDual L = H := by simpa [S, mem_prodCentral_iff] using hHS
    have hLB₀ : L ∉ B₀ := Finset.disjoint_right.mp hdisj_B hLB₁
    have hinl_notMem : inlDual (V₂ := ℚ) L ∉ A' := fun hm ↦ by
      obtain ⟨L', hL', hEq⟩ : ∃ L' ∈ B₀, inlDual L' = inlDual (V₂ := ℚ) L := by
        simpa [A', mem_prodCentral_iff] using hm
      exact hLB₀ (inlDual_injective hEq ▸ hL')
    have hins_eq : insert (inlDual (V₂ := ℚ) L) A' = prodCentral (insert L B₀) ∅ := by
      ext K'; simp [A', mem_prodCentral_iff, eq_comm]
    have hfree_insB : IsFreeCentral (insert L B₀) := isFreeCentral_of_finrank_eq_two (by simp) _
    refine card_sub_card_restrictCentral_of_free_insert hinl_notMem hfree_A'
      (hins_eq ▸ hfree_insB.prodCentral isFreeCentral_empty) ?_
    rw [hexp_A', hins_eq, exponents_prodCentral hfree_insB isFreeCentral_empty,
      exponents_of_finrank_eq_two (by simp) (Finset.insert_nonempty L B₀),
      Finset.card_insert_of_notMem hLB₀, hB₀_card, exponents_empty]; simp
  have hsub_union : (center S : Set ((Fin 2 → ℚ) × ℚ)) ⊆
      ⋃ H ∈ A', (hyperplane H : Set ((Fin 2 → ℚ) × ℚ)) := fun p hp ↦ by
    rw [SetLike.mem_coe, center_prodCentral, hcenter_B₁, center_empty, Submodule.mem_prod,
      Submodule.mem_bot] at hp
    refine Set.mem_biUnion (x := inlDual L₀) (by simp [A', B₀, mem_prodCentral_iff]) ?_
    rw [SetLike.mem_coe, hyperplane_inlDual, Submodule.mem_prod, hp.1]
    exact ⟨Submodule.zero_mem _, trivial⟩
  have hunion_eq : A'.disjUnion S hdisj = prodCentral (B₀ ∪ B₁) ∅ := by
    rw [Finset.disjUnion_eq_union]; ext H
    simp [A', S, mem_prodCentral_iff, or_and_right, exists_or]
  have hexp_union : exponents (A'.disjUnion S hdisj) = {1, 3, 0} := by
    rw [hunion_eq, exponents_prodCentral (isFreeCentral_of_finrank_eq_two (by simp) _)
      isFreeCentral_empty, exponents_of_finrank_eq_two (by simp) ⟨L₀, by simp [B₀]⟩,
      Finset.card_union_of_disjoint hdisj_B, hB₀_card, hB₁_card, exponents_empty]; simp
  refine ⟨A', S, hdisj, hfree_A', hS_card, hrk_S, hmult, hsub_union, ?_⟩
  rw [hexp_union, hS_card, hmax_A', hexp_A', Multiset.add_sub_cancel_right]; decide
end Sharpness
end Witnesses

end HyperplaneArrangement
