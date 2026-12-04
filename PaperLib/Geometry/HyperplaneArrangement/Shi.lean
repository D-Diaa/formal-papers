/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.HyperplaneArrangement.Factorization
public import PaperLib.Geometry.HyperplaneArrangement.ShiDeformation

import Mathlib.Algebra.CharZero.Infinite
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Shi Arrangements and Athanasiadis's Theorem

This module proves **Athanasiadis's Theorem** characterizing freeness and inductive freeness of
deleted Shi arrangements $\mathcal{S}(G)$ over any field `K` of characteristic zero:
- **Forward direction** (via `ShiDeformation.isInductivelyFree_and_exponents_shiPrefixDeform`):
  every right-closed graph `G` yields an inductively free cone
  `coneCoord (deletedShiArrangement K G)` with explicit exponents; transporting by a Shi-free
  permutation gives inductive freeness for every graph admitting `G.HasShiFreeOrdering`, and in
  particular for the full Shi arrangement `shiArrangement K ℓ` with characteristic polynomial
  `t (t - ℓ)^{ℓ - 1}` and `(ℓ + 1)^{ℓ - 1}` regions.
- **Converse direction** (via localization onto induced subgraphs and Terao's Restriction Theorem):
  if `coneCoord (deletedShiArrangement K G)` is free over a field of characteristic zero, then `G`
  avoids both induced directed $P_3$ and induced $2K_2$ (whose deleted Shi cones fail
  `exponents_restrictCentral_le` and `exponents_restrictCentral_le_erase` respectively), hence
  `G.HasShiFreeOrdering`.
- **Full TFAE**: `IsFreeCentral`, `IsInductivelyFree`, and `G.HasShiFreeOrdering` are equivalent
  for both `coneCoord (deletedShiArrangement K G)` and `cone (deletedShiArrangement K G)`.

## Main declarations

- **Forward freeness & Shi characteristic polynomial**:
  `SimpleGraph.IsRightClosed.isInductivelyFree_and_exponents_coneCoord_deletedShiArrangement`,
  `SimpleGraph.HasShiFreeOrdering.isInductivelyFree_coneCoord_deletedShiArrangement`,
  `isInductivelyFree_coneCoord_shiArrangement`, `exponents_coneCoord_shiArrangement`,
  `charPolyAffine_shiArrangement`, `eval_neg_one_charPolyAffine_shiArrangement`.
- **Converse obstructions & Athanasiadis's TFAE**:
  `IsFreeCentral.comap_strictMono_deletedShiArrangement`,
  `not_isFreeCentral_coneCoord_deletedShiArrangement_shiPathThreeGraph`,
  `not_isFreeCentral_coneCoord_deletedShiArrangement_shiMatchingFourGraph`,
  `coneCoord_deletedShiArrangement_free_tfae`, `cone_deletedShiArrangement_free_tfae`,
  `isFreeCentral_coneCoord_deletedShiArrangement_iff`,
  `isFreeCentral_cone_deletedShiArrangement_iff`.
-/

public section

namespace HyperplaneArrangement

open scoped LinearAlgebra.Projectivization Finset
open Module (Dual finrank)
open PaperLib.Projectivization (hyperplane hyperplane_mk hyperplane_injective)

/-! ### 1. Forward Athanasiadis and full Shi arrangement -/

section ForwardShi

variable {K : Type*} [Field K]

/-- For every right-closed graph `G` on `Fin ℓ` over a field `K` of characteristic zero,
`coneCoord (deletedShiArrangement K G)` is inductively free with exponents
`{0, 1} + (Finset.univ : Finset (Fin (ℓ - 1))).val.map ...` (in fact `{1}` for `ℓ = 0`, and
`{0, 1} + map (fun k : Fin (ℓ - 1) ↦ |N_G(k.succ)| + (ℓ - 1 - k.1))` for `ℓ = n + 1`). -/
theorem SimpleGraph.IsRightClosed.isInductivelyFree_and_exponents_coneCoord_deletedShiArrangement
    [CharZero K] {n : ℕ} {G : SimpleGraph (Fin (n + 1))} (hG : G.IsRightClosed) :
    IsInductivelyFree (coneCoord (deletedShiArrangement K G)) ∧
      exponents (coneCoord (deletedShiArrangement K G)) =
        {0, 1} + (Finset.univ : Finset (Fin n)).val.map fun k : Fin n ↦
          (G.lowerNeighborFinset k.succ).card + (n - k.1) := by
  classical
  have hG' := SimpleGraph.isRightClosed_iff.mp hG
  have hmono : ∀ ⦃k₁ k₂ : Fin n⦄, k₁ < k₂ → G.Adj 0 k₁.succ → G.Adj 0 k₂.succ :=
    fun k₁ k₂ hlt hadj ↦ hG' (Fin.succ_pos k₁) (Fin.succ_lt_succ_iff.mpr hlt) hadj
  obtain ⟨p, hpn, hpiff⟩ := exists_suffix_threshold (fun k : Fin n ↦ G.Adj 0 k.succ) hmono
  let G' : SimpleGraph (Fin n) := G.comap Fin.succ
  have hG'rc : G'.IsRightClosed := SimpleGraph.isRightClosed_iff.mpr fun a b c hab hbc hadj ↦
    hG' (Fin.succ_lt_succ_iff.mpr hab) (Fin.succ_lt_succ_iff.mpr hbc) hadj
  have hEq : coneCoord (deletedShiArrangement K G) = shiPrefixDeform K G' 0 p := by
    ext H; rw [mem_coneCoord_deletedShiArrangement_iff, mem_shiPrefixDeform_iff]
    constructor
    · rintro (rfl | ⟨i, j, hij, rfl⟩ | ⟨i, j, hij, hadj, rfl⟩)
      · exact Or.inl rfl
      · cases i using Fin.cases with
        | zero =>
          cases j using Fin.cases with
          | zero => exact (lt_irrefl 0 hij).elim
          | succ b => exact Or.inr (Or.inl ⟨b, 0, by simp, by simp⟩)
        | succ a =>
          cases j using Fin.cases with
          | zero => exact (Nat.not_lt_zero _ hij).elim
          | succ b => exact Or.inr (Or.inr (Or.inl ⟨a, b, Fin.succ_lt_succ_iff.mp hij, rfl⟩))
      · cases i using Fin.cases with
        | zero =>
          cases j using Fin.cases with
          | zero => exact (lt_irrefl 0 hij).elim
          | succ b =>
            have hbp : ¬ b.1 < p := not_lt_of_ge ((hpiff b).mp hadj)
            exact Or.inr (Or.inl ⟨b, 1, by simp [hbp], by simp⟩)
        | succ a =>
          cases j using Fin.cases with
          | zero => exact (Nat.not_lt_zero _ hij).elim
          | succ b =>
            exact Or.inr (Or.inr (Or.inr ⟨a, b, Fin.succ_lt_succ_iff.mp hij, hadj, rfl⟩))
    · rintro (rfl | ⟨k, c, hc, rfl⟩ | ⟨a, b, hab, rfl⟩ | ⟨a, b, hab, hadj, rfl⟩)
      · exact Or.inl rfl
      · have hle1 : c ≤ 1 := by split_ifs at hc <;> omega
        rcases (by omega : c = 0 ∨ c = 1) with rfl | rfl
        · exact Or.inr (Or.inl ⟨0, k.succ, Fin.succ_pos k, by simp⟩)
        · have hkp : ¬ k.1 < p := fun h ↦ by simp only [h, ↓reduceIte] at hc; omega
          exact Or.inr (Or.inr ⟨0, k.succ, Fin.succ_pos k, (hpiff k).mpr (not_lt.mp hkp), by simp⟩)
      · exact Or.inr (Or.inl ⟨a.succ, b.succ, Fin.succ_lt_succ_iff.mpr hab, rfl⟩)
      · exact Or.inr (Or.inr ⟨a.succ, b.succ, Fin.succ_lt_succ_iff.mpr hab, hadj, rfl⟩)
  have hmain := isInductivelyFree_and_exponents_shiPrefixDeform (K := K) n G' hG'rc 0 p hpn
  rw [hEq, hmain.2]
  refine ⟨hmain.1, ?_⟩
  rw [shiPrefixExponents_def]
  congr 1
  refine Multiset.map_congr rfl fun k _ ↦ ?_
  have hcard : (G.lowerNeighborFinset k.succ).card =
      (if k.1 < p then 0 else 1) + (G'.lowerNeighborFinset k).card := by
    have hbij : (G'.lowerNeighborFinset k).image Fin.succ =
        (G.lowerNeighborFinset k.succ).erase 0 := by
      ext u; simp only [Finset.mem_image, SimpleGraph.mem_lowerNeighborFinset_iff, Finset.mem_erase,
        G', SimpleGraph.comap_adj]
      constructor
      · rintro ⟨a, ⟨hak, hadj⟩, rfl⟩
        exact ⟨Fin.succ_ne_zero a, Fin.succ_lt_succ_iff.mpr hak, hadj⟩
      · rintro ⟨hu0, huk, hadj⟩
        cases u using Fin.cases with
        | zero => exact (hu0 rfl).elim
        | succ a => exact ⟨a, ⟨Fin.succ_lt_succ_iff.mp huk, hadj⟩, rfl⟩
    have hcard_img : ((G'.lowerNeighborFinset k).image Fin.succ).card =
        (G'.lowerNeighborFinset k).card :=
      Finset.card_image_of_injective _ (Fin.succ_injective n)
    rw [← hcard_img, hbij]
    by_cases hkp : k.1 < p
    · have hnot : (0 : Fin (n + 1)) ∉ G.lowerNeighborFinset k.succ := fun hm ↦
        not_lt_of_ge ((hpiff k).mp (SimpleGraph.mem_lowerNeighborFinset_iff.mp hm).2) hkp
      rw [Finset.erase_eq_of_notMem hnot, ite_eq_left hkp, zero_add]
    · have hmem : (0 : Fin (n + 1)) ∈ G.lowerNeighborFinset k.succ :=
        SimpleGraph.mem_lowerNeighborFinset_iff.mpr ⟨Fin.succ_pos k, (hpiff k).mpr (not_lt.mp hkp)⟩
      have hpos : 1 ≤ (G.lowerNeighborFinset k.succ).card := Finset.card_pos.mpr ⟨0, hmem⟩
      rw [Finset.card_erase_of_mem hmem, ite_eq_right hkp]; omega
  split_ifs at hcard ⊢ <;> omega

/-- Every graph `G` on `Fin ℓ` admitting a Shi-free ordering yields an inductively free deleted Shi
cone `coneCoord (deletedShiArrangement K G)` over any field `K` of characteristic zero. -/
theorem SimpleGraph.HasShiFreeOrdering.isInductivelyFree_coneCoord_deletedShiArrangement
    [CharZero K] {ℓ : ℕ} {G : SimpleGraph (Fin ℓ)} (hG : G.HasShiFreeOrdering) :
    IsInductivelyFree (coneCoord (deletedShiArrangement K G)) := by
  cases ℓ with
  | zero =>
    have hbot : G = ⊥ := by ext u; exact Fin.elim0 u
    subst hbot
    exact isInductivelyFree_coneCoord_deletedShiArrangement_bot K 0
  | succ n =>
    obtain ⟨w, hord, hrc⟩ := (G.hasShiFreeOrdering_iff_exists_comap_isRightClosed).mp hG
    rw [← isInductivelyFree_mapCentral_iff (shiPermEquiv K w),
      mapCentral_shiPermEquiv_deletedShiArrangement hord]
    exact (SimpleGraph.IsRightClosed.isInductivelyFree_and_exponents_coneCoord_deletedShiArrangement
      (K := K) hrc).1

/-- Coordinate-free form: every graph `G` with a Shi-free ordering yields an inductively free
`cone (deletedShiArrangement K G)` over any field `K` of characteristic zero. -/
theorem SimpleGraph.HasShiFreeOrdering.isInductivelyFree_cone_deletedShiArrangement
    [CharZero K] {ℓ : ℕ} {G : SimpleGraph (Fin ℓ)} (hG : G.HasShiFreeOrdering) :
    IsInductivelyFree (cone (deletedShiArrangement K G)) :=
  (isInductivelyFree_mapCentral_iff (snocLinearEquiv K ℓ) _).mp
    (coneCoord_def (deletedShiArrangement K G) ▸
      SimpleGraph.HasShiFreeOrdering.isInductivelyFree_coneCoord_deletedShiArrangement (K := K) hG)

variable (K) in
/-- The cone of the full Shi arrangement `shiArrangement K ℓ` is inductively free over any field
`K` of characteristic zero. -/
theorem isInductivelyFree_coneCoord_shiArrangement [CharZero K] (ℓ : ℕ) :
    IsInductivelyFree (coneCoord (shiArrangement K ℓ)) := by
  rw [← coneCoord_deletedShiArrangement_top K ℓ]
  exact SimpleGraph.HasShiFreeOrdering.isInductivelyFree_coneCoord_deletedShiArrangement
    (SimpleGraph.hasShiFreeOrdering_top (ℓ := ℓ))

variable (K) in
/-- The cone of the full Shi arrangement `shiArrangement K ℓ` is free over any field `K` of
characteristic zero. -/
theorem isFreeCentral_coneCoord_shiArrangement [CharZero K] (ℓ : ℕ) :
    IsFreeCentral (coneCoord (shiArrangement K ℓ)) :=
  (isInductivelyFree_coneCoord_shiArrangement K ℓ).isFreeCentral

variable (K) in
/-- Exponents of the full Shi cone `coneCoord (shiArrangement K (n + 1))` over characteristic zero:
`{0, 1} + Multiset.replicate n (n + 1)` (i.e. `(0, 1, ℓ, ..., ℓ)` with `ℓ - 1` copies of `ℓ`). -/
theorem exponents_coneCoord_shiArrangement [CharZero K] (n : ℕ) :
    exponents (coneCoord (shiArrangement K (n + 1))) =
      {0, 1} + Multiset.replicate n (n + 1) := by
  rw [← coneCoord_deletedShiArrangement_top K (n + 1),
    (SimpleGraph.IsRightClosed.isInductivelyFree_and_exponents_coneCoord_deletedShiArrangement
      (K := K) (SimpleGraph.isRightClosed_top (ℓ := n + 1))).2]
  congr 1
  have hconst : ∀ k : Fin n,
      ((⊤ : SimpleGraph (Fin (n + 1))).lowerNeighborFinset k.succ).card + (n - k.1) = n + 1 := by
    intro k
    have hlow : (⊤ : SimpleGraph (Fin (n + 1))).lowerNeighborFinset k.succ =
        Finset.univ.filter fun i : Fin (n + 1) ↦ i < k.succ := by
      ext i; simp only [SimpleGraph.mem_lowerNeighborFinset_iff, SimpleGraph.top_adj,
        Finset.mem_filter, Finset.mem_univ, true_and, and_iff_left_iff_imp]
      exact ne_of_lt
    have hcard : (Finset.univ.filter fun i : Fin (n + 1) ↦ i < k.succ).card = k.1 + 1 := by
      have hbij : (Finset.univ.filter fun i : Fin (n + 1) ↦ i < k.succ).image Fin.val =
          Finset.range (k.1 + 1) := by
        ext m; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_range]
        refine ⟨fun ⟨i, hi, heq⟩ ↦ heq ▸ hi, fun hm ↦ ⟨⟨m, by omega⟩, hm, rfl⟩⟩
      rw [← Finset.card_image_of_injective _ Fin.val_injective, hbij, Finset.card_range]
    rw [hlow, hcard]; omega
  rw [Multiset.map_congr rfl fun k _ ↦ hconst k, Multiset.map_const', Finset.card_val,
    Finset.card_fin]

variable (K) in
/-- **Characteristic polynomial of the Shi arrangement** (Athanasiadis): over any field `K` of
characteristic zero, for every `ℓ ≥ 1`,
`charPolyAffine (shiArrangement K ℓ) = X * (X - ℓ) ^ (ℓ - 1)`. -/
theorem charPolyAffine_shiArrangement [CharZero K] (ℓ : ℕ) [NeZero ℓ] :
    charPolyAffine (shiArrangement K ℓ) =
      Polynomial.X * (Polynomial.X - Polynomial.C (ℓ : ℤ)) ^ (ℓ - 1) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne ℓ)
  have hfac := (isFreeCentral_coneCoord_shiArrangement K (n + 1)).charPolyAffine_eq_of_coneCoord
  rw [hfac, exponents_coneCoord_shiArrangement K n]
  have herase : ({0, 1} + Multiset.replicate n (n + 1) : Multiset ℕ).erase 1 =
      {0} + Multiset.replicate n (n + 1) := by
    have h1 : ({0, 1} + Multiset.replicate n (n + 1) : Multiset ℕ) =
        1 ::ₘ ({0} + Multiset.replicate n (n + 1)) := by
      rw [Multiset.insert_eq_cons, Multiset.cons_add, Multiset.singleton_add, Multiset.cons_swap,
        Multiset.singleton_add]
    rw [h1, Multiset.erase_cons_head]
  rw [herase, Multiset.map_add, Multiset.prod_add, Multiset.map_singleton, Multiset.prod_singleton,
    Multiset.map_replicate, Multiset.prod_replicate]
  simp

variable (K) in
/-- Evaluation at `-1`: `(-1)^ℓ * χ(Shi_ℓ, -1) = (ℓ + 1)^(ℓ - 1)` (the Pak–Stanley / Shi region
count formula). -/
theorem eval_neg_one_charPolyAffine_shiArrangement [CharZero K] (ℓ : ℕ) [NeZero ℓ] :
    (-1 : ℤ) ^ ℓ * Polynomial.eval (-1 : ℤ) (charPolyAffine (shiArrangement K ℓ)) =
      ((ℓ + 1 : ℕ) : ℤ) ^ (ℓ - 1) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne ℓ)
  rw [charPolyAffine_shiArrangement K (n + 1)]
  simp only [Nat.add_sub_cancel, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_pow,
    Polynomial.eval_sub, Polynomial.eval_C, Nat.cast_add, Nat.cast_one]
  calc
    (-1 : ℤ) ^ (n + 1) * (-1 * (-1 - ((n : ℤ) + 1)) ^ n)
        = (-1 : ℤ) ^ n * (-1 - ((n : ℤ) + 1)) ^ n := by rw [pow_succ]; ring
    _ = ((-1 : ℤ) * (-1 - ((n : ℤ) + 1))) ^ n := (mul_pow _ _ _).symm
    _ = ((n : ℤ) + 1 + 1) ^ n := by congr 1; ring

end ForwardShi

/-! ### 2. Pullback localization and forbidden-subgraph obstructions (`P_3` and `2K_2`) -/

section ConverseShi

variable {K : Type*} [Field K]

private lemma mem_map_mkQ_iff_of_le {V : Type*} [AddCommGroup V] [Module K V]
    {S T : Submodule K V} (hST : S ≤ T) (v : V) : S.mkQ v ∈ T.map S.mkQ ↔ v ∈ T :=
  ⟨fun hv ↦ by
    obtain ⟨u, hu, huv⟩ := Submodule.mem_map.mp hv
    simpa [add_sub_cancel] using
      Submodule.add_mem T hu (hST ((Submodule.Quotient.eq S).mp huv.symm)),
    Submodule.mem_map_of_mem⟩

private lemma isFreeCentral_pullback_iff {V W : Type*} [AddCommGroup V] [Module K V]
    [Module.Finite K V] [AddCommGroup W] [Module K W] [Module.Finite K W]
    {π : V →ₗ[K] W} (hπ : Function.Surjective π) (B : Finset (ℙ K (Dual K W))) :
    IsFreeCentral (B.map ⟨Projectivization.map π.dualMap
        (LinearMap.dualMap_injective_of_surjective hπ),
      Projectivization.map_injective _ _⟩) ↔ IsFreeCentral B := by
  set emb : ℙ K (Dual K W) ↪ ℙ K (Dual K V) :=
    ⟨Projectivization.map π.dualMap (LinearMap.dualMap_injective_of_surjective hπ),
      Projectivization.map_injective _ _⟩
  set A := B.map emb
  have hpull : ∀ G, hyperplane (emb G) = (hyperplane G).comap π := fun G ↦ by
    induction G using Projectivization.ind with | h α hα =>
    ext v; simp [emb, Projectivization.map_mk, hyperplane_mk]
  have hcent : center A = (center B).comap π := by ext v; simp [A, mem_center_iff, hpull]
  let f : V →ₗ[K] (W ⧸ center B) := (center B).mkQ.comp π
  have hker : LinearMap.ker f = center A := by
    rw [hcent]; ext v; simp [f, Submodule.Quotient.mk_eq_zero]
  let eQ : (V ⧸ center A) ≃ₗ[K] (W ⧸ center B) := (Submodule.quotEquivOfEq _ _ hker.symm).trans
    (f.quotKerEquivOfSurjective ((Submodule.mkQ_surjective _).comp hπ))
  have heQ : ∀ v, eQ ((center A).mkQ v) = (center B).mkQ (π v) := fun _ ↦ by
    simp [eQ, f, Submodule.quotEquivOfEq_mk]
  have hpt : ∀ {G} (hG : G ∈ B),
      mapDual eQ (essentializePoint A (Finset.mem_map.mpr ⟨G, hG, rfl⟩)) =
        essentializePoint B hG := fun {G} hG ↦ by
    apply hyperplane_injective; ext q
    induction q using Submodule.Quotient.induction_on with | H w =>
    obtain ⟨v, rfl⟩ := hπ w; change (center B).mkQ (π v) ∈ _ ↔ (center B).mkQ (π v) ∈ _
    have hmemA : emb G ∈ A := Finset.mem_map.mpr ⟨G, hG, rfl⟩
    rw [← heQ v, hyperplane_mapDual, Submodule.mem_map_equiv, eQ.symm_apply_apply, heQ v,
      hyperplane_essentializePoint, hyperplane_essentializePoint,
      mem_map_mkQ_iff_of_le (center_le_hyperplane hmemA),
      mem_map_mkQ_iff_of_le (center_le_hyperplane hG), hpull, Submodule.mem_comap]
  have hmap : mapCentral eQ (essentialize A) = essentialize B := by
    ext H'; rw [mem_mapCentral_iff_exists, mem_essentialize_iff]; constructor
    · rintro ⟨_, hE, rfl⟩; obtain ⟨_, hH, rfl⟩ := mem_essentialize_iff.mp hE
      obtain ⟨G, hG, rfl⟩ := Finset.mem_map.mp hH; exact ⟨G, hG, (hpt hG).symm⟩
    · rintro ⟨G, hG, rfl⟩
      exact ⟨_, mem_essentialize_iff.mpr ⟨emb G, Finset.mem_map.mpr ⟨G, hG, rfl⟩, rfl⟩, hpt hG⟩
  rw [← isFreeCentral_essentialize_iff A, ← isFreeCentral_mapCentral_iff eQ, hmap,
    isFreeCentral_essentialize_iff]

/-- Freeness of `coneCoord (deletedShiArrangement K G)` is hereditary under taking induced
subgraphs along any strictly monotone map `f : Fin m → Fin ℓ` (over any infinite field `K`). -/
theorem IsFreeCentral.comap_strictMono_deletedShiArrangement [Infinite K] {ℓ m : ℕ}
    {G : SimpleGraph (Fin ℓ)} (hfree : IsFreeCentral (coneCoord (deletedShiArrangement K G)))
    {f : Fin m → Fin ℓ} (hf : StrictMono f) :
    IsFreeCentral (coneCoord (deletedShiArrangement K (G.comap f))) := by
  classical
  let X : Submodule K (Fin (ℓ + 1) → K) :=
    { carrier := {x | x (Fin.last ℓ) = 0 ∧ ∀ r s : Fin m, x (f r).castSucc = x (f s).castSucc}
      zero_mem' := ⟨rfl, fun _ _ ↦ rfl⟩
      add_mem' := fun hx hy ↦ ⟨by simp [hx.1, hy.1], fun r s ↦ by simp [hx.2 r s, hy.2 r s]⟩
      smul_mem' := fun c _ hx ↦ ⟨by simp [hx.1], fun r s ↦ by simp [hx.2 r s]⟩ }
  let π : (Fin (ℓ + 1) → K) →ₗ[K] (Fin (m + 1) → K) :=
    { toFun := fun x ↦ Fin.lastCases (x (Fin.last ℓ)) (fun r : Fin m ↦ x (f r).castSucc)
      map_add' := fun _ _ ↦ funext fun i ↦ by
        cases i using Fin.lastCases <;> simp [Fin.lastCases_last, Fin.lastCases_castSucc]
      map_smul' := fun _ _ ↦ funext fun i ↦ by
        cases i using Fin.lastCases <;> simp [Fin.lastCases_last, Fin.lastCases_castSucc] }
  have hπ_surj : Function.Surjective π := fun y ↦ by
    refine ⟨Fin.lastCases (y (Fin.last m)) (fun i : Fin ℓ ↦
      if h : ∃ r : Fin m, f r = i then y h.choose.castSucc else 0), funext fun i ↦ ?_⟩
    cases i using Fin.lastCases with
    | last => simp [π]
    | cast r =>
      have hex : ∃ r' : Fin m, f r' = f r := ⟨r, rfl⟩
      simp only [π, LinearMap.coe_mk, AddHom.coe_mk, Fin.lastCases_castSucc, hex, ↓reduceDIte]
      rw [hf.injective hex.choose_spec]
  let emb : ℙ K (Dual K (Fin (m + 1) → K)) ↪ ℙ K (Dual K (Fin (ℓ + 1) → K)) :=
    ⟨Projectivization.map π.dualMap (LinearMap.dualMap_injective_of_surjective hπ_surj),
      Projectivization.map_injective _ _⟩
  have hemb_hyp : ∀ H : ℙ K (Dual K (Fin (m + 1) → K)),
      hyperplane (emb H) = (hyperplane H).comap π := fun H ↦ by
    induction H using Projectivization.ind with | h α hα =>
    ext v; simp [emb, Projectivization.map_mk, hyperplane_mk]
  have hemb_inf : emb (shiInfHyperplane K m) = shiInfHyperplane K ℓ := by
    apply hyperplane_injective; ext v
    rw [hemb_hyp, Submodule.mem_comap, mem_shiInfHyperplane_iff, mem_shiInfHyperplane_iff]
    simp [π]
  have hemb_shift : ∀ {r s : Fin m} (hrs : r ≠ s) (c : K),
      emb (shiShiftHyperplane K hrs c) = shiShiftHyperplane K (hf.injective.ne hrs) c := by
    intro r s hrs c
    apply hyperplane_injective; ext v
    rw [hemb_hyp, Submodule.mem_comap, mem_shiShiftHyperplane_iff, mem_shiShiftHyperplane_iff]
    simp [π]
  have hloc : HyperplaneArrangement.localize (coneCoord (deletedShiArrangement K G)) X =
      (coneCoord (deletedShiArrangement K (G.comap f))).map emb := by
    ext H; rw [mem_localize_iff, Finset.mem_map]
    constructor
    · rintro ⟨hH, hX⟩
      rcases mem_coneCoord_deletedShiArrangement_iff.mp hH with
        rfl | ⟨i, j, hij, rfl⟩ | ⟨i, j, hij, hadj, rfl⟩
      · exact ⟨shiInfHyperplane K m,
          mem_coneCoord_deletedShiArrangement_iff.mpr (Or.inl rfl), hemb_inf⟩
      · have hsingle : ∀ k : Fin ℓ, k ∉ Set.range f → Pi.single k.castSucc (1 : K) ∈ X :=
          fun k hk ↦ ⟨Pi.single_eq_of_ne (Fin.castSucc_lt_last k).ne' _, fun r s ↦ by
            have hr : (f r).castSucc ≠ k.castSucc := fun e ↦ hk ⟨r, Fin.castSucc_inj.mp e⟩
            have hs : (f s).castSucc ≠ k.castSucc := fun e ↦ hk ⟨s, Fin.castSucc_inj.mp e⟩
            rw [Pi.single_eq_of_ne hr, Pi.single_eq_of_ne hs]⟩
        have hi : i ∈ Set.range f := by_contra fun hi ↦ by
          have hv := hX (hsingle i hi)
          rw [mem_shiShiftHyperplane_iff] at hv
          have hji : j.castSucc ≠ i.castSucc := fun e ↦ hij.ne' (Fin.castSucc_inj.mp e)
          simp [Pi.single_eq_same, Pi.single_eq_of_ne hji] at hv
        have hj : j ∈ Set.range f := by_contra fun hj ↦ by
          have hv := hX (hsingle j hj)
          rw [mem_shiShiftHyperplane_iff] at hv
          have hij' : i.castSucc ≠ j.castSucc := fun e ↦ hij.ne (Fin.castSucc_inj.mp e)
          simp [Pi.single_eq_same, Pi.single_eq_of_ne hij'] at hv
        obtain ⟨r, rfl⟩ := hi; obtain ⟨s, rfl⟩ := hj
        have hrs : r < s := hf.lt_iff_lt.mp hij
        exact ⟨shiShiftHyperplane K hrs.ne 0,
          mem_coneCoord_deletedShiArrangement_iff.mpr (Or.inr (Or.inl ⟨r, s, hrs, rfl⟩)),
          hemb_shift hrs.ne 0⟩
      · have hsingle : ∀ k : Fin ℓ, k ∉ Set.range f → Pi.single k.castSucc (1 : K) ∈ X :=
          fun k hk ↦ ⟨Pi.single_eq_of_ne (Fin.castSucc_lt_last k).ne' _, fun r s ↦ by
            have hr : (f r).castSucc ≠ k.castSucc := fun e ↦ hk ⟨r, Fin.castSucc_inj.mp e⟩
            have hs : (f s).castSucc ≠ k.castSucc := fun e ↦ hk ⟨s, Fin.castSucc_inj.mp e⟩
            rw [Pi.single_eq_of_ne hr, Pi.single_eq_of_ne hs]⟩
        have hi : i ∈ Set.range f := by_contra fun hi ↦ by
          have hv := hX (hsingle i hi)
          rw [mem_shiShiftHyperplane_iff] at hv
          have hji : j.castSucc ≠ i.castSucc := fun e ↦ hij.ne' (Fin.castSucc_inj.mp e)
          simp [Pi.single_eq_same, Pi.single_eq_of_ne hji] at hv
        have hj : j ∈ Set.range f := by_contra fun hj ↦ by
          have hv := hX (hsingle j hj)
          rw [mem_shiShiftHyperplane_iff] at hv
          have hij' : i.castSucc ≠ j.castSucc := fun e ↦ hij.ne (Fin.castSucc_inj.mp e)
          simp [Pi.single_eq_same, Pi.single_eq_of_ne hij'] at hv
        obtain ⟨r, rfl⟩ := hi; obtain ⟨s, rfl⟩ := hj
        have hrs : r < s := hf.lt_iff_lt.mp hij
        exact ⟨shiShiftHyperplane K hrs.ne 1,
          mem_coneCoord_deletedShiArrangement_iff.mpr (Or.inr (Or.inr ⟨r, s, hrs, hadj, rfl⟩)),
          hemb_shift hrs.ne 1⟩
    · rintro ⟨H', hH', rfl⟩
      rcases mem_coneCoord_deletedShiArrangement_iff.mp hH' with
        rfl | ⟨r, s, hrs, rfl⟩ | ⟨r, s, hrs, hadj, rfl⟩
      · rw [hemb_inf]
        exact ⟨mem_coneCoord_deletedShiArrangement_iff.mpr (Or.inl rfl),
          fun x hx ↦ mem_shiInfHyperplane_iff.mpr hx.1⟩
      · rw [hemb_shift hrs.ne 0]
        exact ⟨mem_coneCoord_deletedShiArrangement_iff.mpr
            (Or.inr (Or.inl ⟨f r, f s, hf hrs, rfl⟩)),
          fun x hx ↦ by rw [mem_shiShiftHyperplane_iff, hx.2 r s, sub_self, zero_mul]⟩
      · rw [hemb_shift hrs.ne 1]
        exact ⟨mem_coneCoord_deletedShiArrangement_iff.mpr
            (Or.inr (Or.inr ⟨f r, f s, hf hrs, hadj, rfl⟩)),
          fun x hx ↦ by rw [mem_shiShiftHyperplane_iff, hx.2 r s, sub_self, hx.1, mul_zero]⟩
  have hfloc :
      IsFreeCentral (HyperplaneArrangement.localize (coneCoord (deletedShiArrangement K G)) X) :=
    hfree.localize X
  rw [hloc, isFreeCentral_pullback_iff hπ_surj] at hfloc
  exact hfloc

variable (K) in
/-- Non-freeness of the deleted Shi cone of $P_3$ (`shiPathThreeGraph`) over any field `K` of
characteristic zero, proved via Terao's Restriction Theorem (`exponents_restrictCentral_le`) by
realizing it as a deletion of the full Shi arrangement `shiArrangement K 3`. -/
theorem not_isFreeCentral_coneCoord_deletedShiArrangement_shiPathThreeGraph [CharZero K] :
    ¬ IsFreeCentral (coneCoord (deletedShiArrangement K SimpleGraph.shiPathThreeGraph)) := by
  classical
  intro hfree
  let H : ℙ K (Dual K (Fin 4 → K)) :=
    shiShiftHyperplane K (by decide : (0 : Fin 3) ≠ 2) (1 : K)
  let A := coneCoord (shiArrangement K 3)
  have hHA : H ∈ A := by
    rw [show A = coneCoord (deletedShiArrangement K (⊤ : SimpleGraph (Fin 3))) from
      (coneCoord_deletedShiArrangement_top K 3).symm, mem_coneCoord_deletedShiArrangement_iff]
    exact Or.inr (Or.inr ⟨0, 2, by decide, by decide, rfl⟩)
  have herase : A.erase H = coneCoord (deletedShiArrangement K SimpleGraph.shiPathThreeGraph) := by
    ext Q
    rw [Finset.mem_erase, show A = coneCoord (deletedShiArrangement K (⊤ : SimpleGraph (Fin 3)))
        from (coneCoord_deletedShiArrangement_top K 3).symm,
      mem_coneCoord_deletedShiArrangement_iff, mem_coneCoord_deletedShiArrangement_iff]
    constructor
    · rintro ⟨hQH, rfl | ⟨i, j, hij, rfl⟩ | ⟨i, j, hij, _, rfl⟩⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨i, j, hij, rfl⟩)
      · fin_cases i <;> fin_cases j <;> try exact absurd hij (by decide)
        · exact Or.inr (Or.inr ⟨0, 1, by decide, by simp, rfl⟩)
        · exact (hQH (by rfl)).elim
        · exact Or.inr (Or.inr ⟨1, 2, by decide, by simp, rfl⟩)
    · rintro (rfl | ⟨i, j, hij, rfl⟩ | ⟨i, j, hij, hadj, rfl⟩)
      · exact ⟨shiInfHyperplane_ne_shiShiftHyperplane _ _, Or.inl rfl⟩
      · refine ⟨fun heq ↦ ?_, Or.inr (Or.inl ⟨i, j, hij, rfl⟩)⟩
        have hEq := (shiShiftHyperplane_eq_iff_of_lt hij (by decide : (0 : Fin 3) < 2)).mp heq
        exact zero_ne_one hEq.2.2
      · refine ⟨fun heq ↦ ?_, Or.inr (Or.inr ⟨i, j, hij, hij.ne, rfl⟩)⟩
        have hEq := (shiShiftHyperplane_eq_iff_of_lt hij (by decide : (0 : Fin 3) < 2)).mp heq
        rcases hEq with ⟨rfl, rfl, -⟩
        simp at hadj
  have hle : exponents (restrictCentral A H) ≤ exponents A :=
    exponents_restrictCentral_le hHA (isFreeCentral_coneCoord_shiArrangement K 3) (herase ▸ hfree)
  have hAexp : exponents A = {0, 1, 3, 3} := by
    rw [show A = coneCoord (shiArrangement K 3) from rfl, exponents_coneCoord_shiArrangement K 2]
    rw [Multiset.replicate_succ, Multiset.replicate_one, Multiset.insert_eq_cons,
      Multiset.insert_eq_cons, Multiset.cons_add, Multiset.singleton_add]
    simp only [Multiset.insert_eq_cons]
  -- Identify `restrictCentral A H` via `(x₀, x₁, x₂, z) ↦ (x₁, x₂, z)` (with `x₀ = x₂ + z`)
  let e : ↥(hyperplane H) ≃ₗ[K] (Fin 3 → K) :=
    { toFun := fun v ↦ ![v.1 1, v.1 2, v.1 3]
      invFun := fun w ↦ ⟨![w 1 + w 2, w 0, w 1, w 2], by
        rw [mem_shiShiftHyperplane_iff]; simp⟩
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp
      left_inv := fun v ↦ by
        apply Subtype.ext; ext i
        have hv : v.1 0 - v.1 2 = 1 * v.1 3 :=
          (mem_shiShiftHyperplane_iff (K := K) (hij := (by decide : (0 : Fin 3) ≠ 2))
            (c := (1 : K))).mp v.2
        fin_cases i
        · simp only [Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val,
            Fin.zero_eta]
          rw [one_mul] at hv; rw [← hv]; ring
        · rfl
        · rfl
        · rfl
      right_inv := fun w ↦ by ext i; fin_cases i <;> simp }
  let L0 : ℙ K (Dual K (Fin 3 → K)) := shiInfHyperplane K 2
  let L1 : ℙ K (Dual K (Fin 3 → K)) := shiShiftHyperplane K (by decide : (0 : Fin 2) ≠ 1) (0 : K)
  let L2 : ℙ K (Dual K (Fin 3 → K)) := shiShiftHyperplane K (by decide : (0 : Fin 2) ≠ 1) (1 : K)
  have hiff_pt : ∀ (Q : ℙ K (Dual K (Fin 4 → K))) (M : ℙ K (Dual K (Fin 3 → K))) (hQH : Q ≠ H),
      (∀ w : Fin 3 → K, (e.symm w : Fin 4 → K) ∈ hyperplane Q ↔ w ∈ hyperplane M) →
      mapDual e (restrictPoint hQH) = M := fun Q M hQH hiff ↦ by
    apply hyperplane_injective; ext w
    rw [hyperplane_mapDual, Submodule.mem_map_equiv, hyperplane_restrictPoint,
      Submodule.mem_comap, Submodule.subtype_apply, hiff w]
  have hmap : mapCentral e (restrictCentral A H) = {L0, L1, L2} := by
    ext L
    rw [mem_mapCentral_iff_exists, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨R, hR, rfl⟩
      obtain ⟨Q, hQA, hQH, rfl⟩ := mem_restrictCentral_iff.mp hR
      rw [show A = coneCoord (deletedShiArrangement K (⊤ : SimpleGraph (Fin 3))) from
        (coneCoord_deletedShiArrangement_top K 3).symm,
        mem_coneCoord_deletedShiArrangement_iff] at hQA
      rcases hQA with rfl | ⟨i, j, hij, rfl⟩ | ⟨i, j, hij, _, rfl⟩
      · exact Or.inl (hiff_pt _ L0 hQH fun w ↦ by
          simp [e, L0, mem_shiInfHyperplane_iff, Fin.last])
      · fin_cases i <;> fin_cases j <;> try exact absurd hij (by decide)
        · exact Or.inr (Or.inr (hiff_pt _ L2 hQH fun w ↦ by
            rw [mem_shiShiftHyperplane_iff, mem_shiShiftHyperplane_iff]
            change (w 1 + w 2) - w 0 = 0 * w 2 ↔ w 0 - w 1 = 1 * w 2
            simp only [zero_mul, one_mul]
            constructor <;> intro h <;> rw [← sub_eq_zero] at h ⊢
            · calc w 0 - w 1 - w 2 = -(w 1 + w 2 - w 0 - 0) := by ring
                _ = 0 := by rw [h, neg_zero]
            · calc w 1 + w 2 - w 0 - 0 = -(w 0 - w 1 - w 2) := by ring
                _ = 0 := by rw [h, neg_zero]))
        · exact Or.inl (hiff_pt _ L0 hQH fun w ↦ by
            rw [mem_shiShiftHyperplane_iff, mem_shiInfHyperplane_iff]
            change (w 1 + w 2) - w 1 = 0 * w 2 ↔ w 2 = 0
            simp)
        · exact Or.inr (Or.inl (hiff_pt _ L1 hQH fun w ↦ by
            rw [mem_shiShiftHyperplane_iff, mem_shiShiftHyperplane_iff]
            change w 0 - w 1 = 0 * w 2 ↔ w 0 - w 1 = 0 * w 2; rfl))
      · fin_cases i <;> fin_cases j <;> try exact absurd hij (by decide)
        · exact Or.inr (Or.inl (hiff_pt _ L1 hQH fun w ↦ by
            rw [mem_shiShiftHyperplane_iff, mem_shiShiftHyperplane_iff]
            change (w 1 + w 2) - w 0 = 1 * w 2 ↔ w 0 - w 1 = 0 * w 2
            simp only [zero_mul, one_mul]
            constructor <;> intro h <;> rw [← sub_eq_zero] at h ⊢
            · calc w 0 - w 1 - 0 = -(w 1 + w 2 - w 0 - w 2) := by ring
                _ = 0 := by rw [h, neg_zero]
            · calc w 1 + w 2 - w 0 - w 2 = -(w 0 - w 1 - 0) := by ring
                _ = 0 := by rw [h, neg_zero]))
        · exact (hQH (by rfl)).elim
        · exact Or.inr (Or.inr (hiff_pt _ L2 hQH fun w ↦ by
            rw [mem_shiShiftHyperplane_iff, mem_shiShiftHyperplane_iff]
            change w 0 - w 1 = 1 * w 2 ↔ w 0 - w 1 = 1 * w 2; rfl))
    · rintro (rfl | rfl | rfl)
      · have hQ : shiInfHyperplane K 3 ∈ A := by
          rw [show A = coneCoord (deletedShiArrangement K (⊤ : SimpleGraph (Fin 3))) from
            (coneCoord_deletedShiArrangement_top K 3).symm,
            mem_coneCoord_deletedShiArrangement_iff]
          exact Or.inl rfl
        have hQH : shiInfHyperplane K 3 ≠ H := shiInfHyperplane_ne_shiShiftHyperplane _ _
        exact ⟨restrictPoint hQH, mem_restrictCentral_iff.mpr ⟨_, hQ, hQH, rfl⟩,
          hiff_pt _ L0 hQH fun w ↦ by simp [e, L0, mem_shiInfHyperplane_iff, Fin.last]⟩
      · have hQ : shiShiftHyperplane K (by decide : (1 : Fin 3) ≠ 2) (0 : K) ∈ A := by
          rw [show A = coneCoord (deletedShiArrangement K (⊤ : SimpleGraph (Fin 3))) from
            (coneCoord_deletedShiArrangement_top K 3).symm,
            mem_coneCoord_deletedShiArrangement_iff]
          exact Or.inr (Or.inl ⟨1, 2, by decide, rfl⟩)
        have hQH : shiShiftHyperplane K (by decide : (1 : Fin 3) ≠ 2) (0 : K) ≠ H := fun heq ↦ by
          have := (shiShiftHyperplane_eq_iff_of_lt (by decide : (1 : Fin 3) < 2)
            (by decide : (0 : Fin 3) < 2)).mp heq
          exact absurd this.1 (by decide)
        exact ⟨restrictPoint hQH, mem_restrictCentral_iff.mpr ⟨_, hQ, hQH, rfl⟩,
          hiff_pt _ L1 hQH fun w ↦ by
            rw [mem_shiShiftHyperplane_iff, mem_shiShiftHyperplane_iff]
            change w 0 - w 1 = 0 * w 2 ↔ w 0 - w 1 = 0 * w 2; rfl⟩
      · have hQ : shiShiftHyperplane K (by decide : (1 : Fin 3) ≠ 2) (1 : K) ∈ A := by
          rw [show A = coneCoord (deletedShiArrangement K (⊤ : SimpleGraph (Fin 3))) from
            (coneCoord_deletedShiArrangement_top K 3).symm,
            mem_coneCoord_deletedShiArrangement_iff]
          exact Or.inr (Or.inr ⟨1, 2, by decide, by decide, rfl⟩)
        have hQH : shiShiftHyperplane K (by decide : (1 : Fin 3) ≠ 2) (1 : K) ≠ H := fun heq ↦ by
          have := (shiShiftHyperplane_eq_iff_of_lt (by decide : (1 : Fin 3) < 2)
            (by decide : (0 : Fin 3) < 2)).mp heq
          exact absurd this.1 (by decide)
        exact ⟨restrictPoint hQH, mem_restrictCentral_iff.mpr ⟨_, hQ, hQH, rfl⟩,
          hiff_pt _ L2 hQH fun w ↦ by
            rw [mem_shiShiftHyperplane_iff, mem_shiShiftHyperplane_iff]
            change w 0 - w 1 = 1 * w 2 ↔ w 0 - w 1 = 1 * w 2; rfl⟩
  have hB : mapCentral e (restrictCentral A H) = coneCoord (shiArrangement K 2) := by
    rw [hmap, ← coneCoord_deletedShiArrangement_top K 2]
    ext Q
    rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton,
      mem_coneCoord_deletedShiArrangement_iff]
    constructor
    · rintro (rfl | rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨0, 1, by decide, rfl⟩)
      · exact Or.inr (Or.inr ⟨0, 1, by decide, by decide, rfl⟩)
    · rintro (rfl | ⟨i, j, hij, rfl⟩ | ⟨i, j, hij, _, rfl⟩)
      · exact Or.inl rfl
      · fin_cases i <;> fin_cases j <;> try exact absurd hij (by decide)
        exact Or.inr (Or.inl rfl)
      · fin_cases i <;> fin_cases j <;> try exact absurd hij (by decide)
        exact Or.inr (Or.inr rfl)
  have hRexp : exponents (restrictCentral A H) = {0, 1, 2} := by
    rw [← exponents_mapCentral e, hB]
    simpa [Multiset.replicate_one] using exponents_coneCoord_shiArrangement K 1
  rw [hRexp, hAexp] at hle
  have h2 : (2 : ℕ) ∈ ({0, 1, 3, 3} : Multiset ℕ) :=
    Multiset.mem_of_le hle (by simp)
  simp at h2

private def shiSingleEdgeFourGraph : SimpleGraph (Fin 4) :=
  SimpleGraph.fromEdgeSet {s((0 : Fin 4), 1)}

private lemma shiSingleEdgeFourGraph_adj (i j : Fin 4) :
    shiSingleEdgeFourGraph.Adj i j ↔ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by
  fin_cases i <;> fin_cases j <;> simp [shiSingleEdgeFourGraph, SimpleGraph.fromEdgeSet_adj]

private lemma exponents_coneCoord_deletedShiArrangement_shiSingleEdgeFourGraph [CharZero K] :
    IsFreeCentral (coneCoord (deletedShiArrangement K shiSingleEdgeFourGraph)) ∧
      exponents (coneCoord (deletedShiArrangement K shiSingleEdgeFourGraph)) =
        {0, 1, 3, 2, 2} := by
  classical
  let w : Equiv.Perm (Fin 4) :=
    { toFun := ![0, 2, 3, 1]
      invFun := ![0, 3, 1, 2]
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun i ↦ by fin_cases i <;> rfl }
  have hord : ∀ ⦃i j : Fin 4⦄, w i < w j → shiSingleEdgeFourGraph.Adj (w i) (w j) → i < j := by
    intro i j hlt hadj
    fin_cases i <;> fin_cases j <;>
      first | decide | exact absurd hlt (by decide)
            | exact absurd ((shiSingleEdgeFourGraph_adj _ _).mp hadj) (by decide)
  have hrc : (shiSingleEdgeFourGraph.comap w.toEmbedding).IsRightClosed :=
    SimpleGraph.isRightClosed_iff.mpr fun a b c hab hbc hadj ↦ by
      fin_cases a <;> fin_cases b <;> fin_cases c <;>
        first | exact absurd hab (by decide) | exact absurd hbc (by decide)
              | exact absurd ((shiSingleEdgeFourGraph_adj _ _).mp hadj) (by decide)
  have hG1 :=
    SimpleGraph.IsRightClosed.isInductivelyFree_and_exponents_coneCoord_deletedShiArrangement
      (K := K) hrc
  rw [← mapCentral_shiPermEquiv_deletedShiArrangement hord,
    isInductivelyFree_mapCentral_iff, exponents_mapCentral] at hG1
  refine ⟨hG1.1.isFreeCentral, ?_⟩
  rw [hG1.2]
  let G' := shiSingleEdgeFourGraph.comap w.toEmbedding
  have hu : (Finset.univ : Finset (Fin 3)).val = {0, 1, 2} := by decide
  have hc0 : (G'.lowerNeighborFinset 1).card = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro u; fin_cases u <;> simp [G', SimpleGraph.mem_lowerNeighborFinset_iff, w,
      shiSingleEdgeFourGraph_adj]
  have hc1 : (G'.lowerNeighborFinset 2).card = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro u; fin_cases u <;> simp [G', SimpleGraph.mem_lowerNeighborFinset_iff, w,
      shiSingleEdgeFourGraph_adj]
  have hc2 : (G'.lowerNeighborFinset 3).card = 1 := by
    have hset : G'.lowerNeighborFinset 3 = {0} := by
      ext u; fin_cases u <;> simp [G', SimpleGraph.mem_lowerNeighborFinset_iff, w,
        shiSingleEdgeFourGraph_adj]
    rw [hset, Finset.card_singleton]
  change {0, 1} + Multiset.map (fun k : Fin 3 ↦ (G'.lowerNeighborFinset k.succ).card + (3 - k.1))
      (Finset.univ : Finset (Fin 3)).val = {0, 1, 3, 2, 2}
  simp only [hu, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    show (0 : Fin 3).succ = 1 from rfl, show (1 : Fin 3).succ = 2 from rfl,
    show (2 : Fin 3).succ = 3 from rfl, hc0, hc1, hc2, Fin.val_zero, Fin.val_one, Fin.val_two,
    zero_add, Nat.sub_zero, Nat.reduceSub, Nat.reduceAdd, Multiset.cons_add, Multiset.singleton_add]

variable (K) in
private def shiMatchingElimEquiv :
    ↥(hyperplane (shiShiftHyperplane K (by decide : (2 : Fin 4) ≠ 3) (1 : K))) ≃ₗ[K] (Fin 4 → K) :=
  { toFun := fun v ↦ ![v.1 0, v.1 1, v.1 3, v.1 4]
    invFun := fun y ↦ ⟨![y 0, y 1, y 2 + y 3, y 2, y 3], by
      rw [mem_shiShiftHyperplane_iff]; simp⟩
    map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp
    map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp
    left_inv := fun v ↦ by
      apply Subtype.ext; ext i
      have hv : v.1 2 - v.1 3 = 1 * v.1 4 :=
        (mem_shiShiftHyperplane_iff (K := K) (hij := (by decide : (2 : Fin 4) ≠ 3))
          (c := (1 : K))).mp v.2
      fin_cases i
      · rfl
      · rfl
      · simp only [Nat.reduceAdd, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero,
          Matrix.cons_val, Fin.reduceFinMk]
        rw [one_mul] at hv; rw [← hv]; ring
      · rfl
      · rfl
    right_inv := fun y ↦ by ext i; fin_cases i <;> simp }

private lemma mapCentral_restrict_shiMatchingFourGraph_eq :
    mapCentral (shiMatchingElimEquiv K)
      (restrictCentral (coneCoord (deletedShiArrangement K SimpleGraph.shiMatchingFourGraph))
        (shiShiftHyperplane K (by decide : (2 : Fin 4) ≠ 3) (1 : K))) =
      coneCoord (shiArrangement K 3) := by
  classical
  set A := coneCoord (deletedShiArrangement K SimpleGraph.shiMatchingFourGraph)
  set H : ℙ K (Dual K (Fin 5 → K)) :=
    shiShiftHyperplane K (by decide : (2 : Fin 4) ≠ 3) (1 : K)
  set e := shiMatchingElimEquiv K
  have hiff_pt : ∀ (Q : ℙ K (Dual K (Fin 5 → K))) (M : ℙ K (Dual K (Fin 4 → K))) (hQH : Q ≠ H),
      (∀ y : Fin 4 → K, (e.symm y : Fin 5 → K) ∈ hyperplane Q ↔ y ∈ hyperplane M) →
      mapDual e (restrictPoint hQH) = M := fun Q M hQH hiff ↦ by
    apply hyperplane_injective; ext y
    rw [hyperplane_mapDual, Submodule.mem_map_equiv, hyperplane_restrictPoint,
      Submodule.mem_comap, Submodule.subtype_apply, hiff y]
  have hlin : ∀ a b z : K, (a - (b + z) = 0 * z ↔ a - b = 1 * z) := fun a b z ↦ by
    simp only [zero_mul, one_mul]
    constructor <;> intro h <;> rw [← sub_eq_zero] at h ⊢
    · calc a - b - z = a - (b + z) - 0 := by ring
        _ = 0 := h
    · calc a - (b + z) - 0 = a - b - z := by ring
        _ = 0 := h
  rw [← coneCoord_deletedShiArrangement_top K 3]
  ext L; rw [mem_mapCentral_iff_exists, mem_coneCoord_deletedShiArrangement_iff]
  constructor
  · rintro ⟨R, hR, rfl⟩
    obtain ⟨Q, hQA, hQH, rfl⟩ := mem_restrictCentral_iff.mp hR
    rcases mem_coneCoord_deletedShiArrangement_iff.mp hQA with
      rfl | ⟨i, j, hij, rfl⟩ | ⟨i, j, hij, hadj, rfl⟩
    · exact Or.inl (hiff_pt _ (shiInfHyperplane K 3) hQH fun y ↦ by
        rw [mem_shiInfHyperplane_iff, mem_shiInfHyperplane_iff]; rfl)
    · fin_cases i <;> fin_cases j <;> try exact absurd hij (by decide)
      · exact Or.inr (Or.inl ⟨0, 1, by decide, hiff_pt _ _ hQH fun y ↦ by
          rw [mem_shiShiftHyperplane_iff, mem_shiShiftHyperplane_iff]; rfl⟩)
      · exact Or.inr (Or.inr ⟨0, 2, by decide, by decide, hiff_pt _ _ hQH fun y ↦ by
          rw [mem_shiShiftHyperplane_iff, mem_shiShiftHyperplane_iff]; exact hlin _ _ _⟩)
      · exact Or.inr (Or.inl ⟨0, 2, by decide, hiff_pt _ _ hQH fun y ↦ by
          rw [mem_shiShiftHyperplane_iff, mem_shiShiftHyperplane_iff]; rfl⟩)
      · exact Or.inr (Or.inr ⟨1, 2, by decide, by decide, hiff_pt _ _ hQH fun y ↦ by
          rw [mem_shiShiftHyperplane_iff, mem_shiShiftHyperplane_iff]; exact hlin _ _ _⟩)
      · exact Or.inr (Or.inl ⟨1, 2, by decide, hiff_pt _ _ hQH fun y ↦ by
          rw [mem_shiShiftHyperplane_iff, mem_shiShiftHyperplane_iff]; rfl⟩)
      · exact Or.inl (hiff_pt _ (shiInfHyperplane K 3) hQH fun y ↦ by
          rw [mem_shiShiftHyperplane_iff, mem_shiInfHyperplane_iff]
          change (y 2 + y 3) - y 2 = 0 * y 3 ↔ y 3 = 0; simp)
    · fin_cases i <;> fin_cases j <;> try exact absurd hij (by decide)
      · exact Or.inr (Or.inr ⟨0, 1, by decide, by decide, hiff_pt _ _ hQH fun y ↦ by
          rw [mem_shiShiftHyperplane_iff, mem_shiShiftHyperplane_iff]; rfl⟩)
      · exact absurd hadj (by simp)
      · exact absurd hadj (by simp)
      · exact absurd hadj (by simp)
      · exact absurd hadj (by simp)
      · exact (hQH (by rfl)).elim
  · rintro (rfl | ⟨i, j, hij, rfl⟩ | ⟨i, j, hij, _, rfl⟩)
    · have hQ : shiInfHyperplane K 4 ∈ A :=
        mem_coneCoord_deletedShiArrangement_iff.mpr (Or.inl rfl)
      have hQH : shiInfHyperplane K 4 ≠ H := shiInfHyperplane_ne_shiShiftHyperplane _ _
      exact ⟨restrictPoint hQH, mem_restrictCentral_iff.mpr ⟨_, hQ, hQH, rfl⟩,
        hiff_pt _ _ hQH fun y ↦ by
          rw [mem_shiInfHyperplane_iff, mem_shiInfHyperplane_iff]; rfl⟩
    · fin_cases i <;> fin_cases j <;> try exact absurd hij (by decide)
      · have hQ : shiShiftHyperplane K (by decide : (0 : Fin 4) ≠ 1) (0 : K) ∈ A :=
          mem_coneCoord_deletedShiArrangement_iff.mpr (Or.inr (Or.inl ⟨0, 1, by decide, rfl⟩))
        have hQH : shiShiftHyperplane K (by decide : (0 : Fin 4) ≠ 1) (0 : K) ≠ H := fun heq ↦
          zero_ne_one ((shiShiftHyperplane_eq_iff_of_lt (by decide : (0 : Fin 4) < 1)
            (by decide : (2 : Fin 4) < 3)).mp heq).2.2
        exact ⟨restrictPoint hQH, mem_restrictCentral_iff.mpr ⟨_, hQ, hQH, rfl⟩,
          hiff_pt _ _ hQH fun y ↦ by
            rw [mem_shiShiftHyperplane_iff, mem_shiShiftHyperplane_iff]; rfl⟩
      · have hQ : shiShiftHyperplane K (by decide : (0 : Fin 4) ≠ 3) (0 : K) ∈ A :=
          mem_coneCoord_deletedShiArrangement_iff.mpr (Or.inr (Or.inl ⟨0, 3, by decide, rfl⟩))
        have hQH : shiShiftHyperplane K (by decide : (0 : Fin 4) ≠ 3) (0 : K) ≠ H := fun heq ↦
          zero_ne_one ((shiShiftHyperplane_eq_iff_of_lt (by decide : (0 : Fin 4) < 3)
            (by decide : (2 : Fin 4) < 3)).mp heq).2.2
        exact ⟨restrictPoint hQH, mem_restrictCentral_iff.mpr ⟨_, hQ, hQH, rfl⟩,
          hiff_pt _ _ hQH fun y ↦ by
            rw [mem_shiShiftHyperplane_iff, mem_shiShiftHyperplane_iff]; rfl⟩
      · have hQ : shiShiftHyperplane K (by decide : (1 : Fin 4) ≠ 3) (0 : K) ∈ A :=
          mem_coneCoord_deletedShiArrangement_iff.mpr (Or.inr (Or.inl ⟨1, 3, by decide, rfl⟩))
        have hQH : shiShiftHyperplane K (by decide : (1 : Fin 4) ≠ 3) (0 : K) ≠ H := fun heq ↦
          zero_ne_one ((shiShiftHyperplane_eq_iff_of_lt (by decide : (1 : Fin 4) < 3)
            (by decide : (2 : Fin 4) < 3)).mp heq).2.2
        exact ⟨restrictPoint hQH, mem_restrictCentral_iff.mpr ⟨_, hQ, hQH, rfl⟩,
          hiff_pt _ _ hQH fun y ↦ by
            rw [mem_shiShiftHyperplane_iff, mem_shiShiftHyperplane_iff]; rfl⟩
    · fin_cases i <;> fin_cases j <;> try exact absurd hij (by decide)
      · have hQ : shiShiftHyperplane K (by decide : (0 : Fin 4) ≠ 1) (1 : K) ∈ A :=
          mem_coneCoord_deletedShiArrangement_iff.mpr
            (Or.inr (Or.inr ⟨0, 1, by decide, by simp, rfl⟩))
        have hQH : shiShiftHyperplane K (by decide : (0 : Fin 4) ≠ 1) (1 : K) ≠ H := fun heq ↦
          absurd ((shiShiftHyperplane_eq_iff_of_lt (by decide : (0 : Fin 4) < 1)
            (by decide : (2 : Fin 4) < 3)).mp heq).1 (by decide)
        exact ⟨restrictPoint hQH, mem_restrictCentral_iff.mpr ⟨_, hQ, hQH, rfl⟩,
          hiff_pt _ _ hQH fun y ↦ by
            rw [mem_shiShiftHyperplane_iff, mem_shiShiftHyperplane_iff]; rfl⟩
      · have hQ : shiShiftHyperplane K (by decide : (0 : Fin 4) ≠ 2) (0 : K) ∈ A :=
          mem_coneCoord_deletedShiArrangement_iff.mpr (Or.inr (Or.inl ⟨0, 2, by decide, rfl⟩))
        have hQH : shiShiftHyperplane K (by decide : (0 : Fin 4) ≠ 2) (0 : K) ≠ H := fun heq ↦
          zero_ne_one ((shiShiftHyperplane_eq_iff_of_lt (by decide : (0 : Fin 4) < 2)
            (by decide : (2 : Fin 4) < 3)).mp heq).2.2
        exact ⟨restrictPoint hQH, mem_restrictCentral_iff.mpr ⟨_, hQ, hQH, rfl⟩,
          hiff_pt _ _ hQH fun y ↦ by
            rw [mem_shiShiftHyperplane_iff, mem_shiShiftHyperplane_iff]; exact hlin _ _ _⟩
      · have hQ : shiShiftHyperplane K (by decide : (1 : Fin 4) ≠ 2) (0 : K) ∈ A :=
          mem_coneCoord_deletedShiArrangement_iff.mpr (Or.inr (Or.inl ⟨1, 2, by decide, rfl⟩))
        have hQH : shiShiftHyperplane K (by decide : (1 : Fin 4) ≠ 2) (0 : K) ≠ H := fun heq ↦
          zero_ne_one ((shiShiftHyperplane_eq_iff_of_lt (by decide : (1 : Fin 4) < 2)
            (by decide : (2 : Fin 4) < 3)).mp heq).2.2
        exact ⟨restrictPoint hQH, mem_restrictCentral_iff.mpr ⟨_, hQ, hQH, rfl⟩,
          hiff_pt _ _ hQH fun y ↦ by
            rw [mem_shiShiftHyperplane_iff, mem_shiShiftHyperplane_iff]; exact hlin _ _ _⟩

variable (K) in
/-- Non-freeness of the deleted Shi cone of $2K_2$ (`shiMatchingFourGraph`) over any field `K` of
characteristic zero, proved via Terao's Restriction Theorem (`exponents_restrictCentral_le_erase`):
erasing `H = {x₂ - x₃ = z}` gives a Shi-free graph with exponents `{0, 1, 2, 2, 3}`, while
restricting to `H` is linearly isomorphic to `coneCoord (shiArrangement K 3)` with exponents
`{0, 1, 3, 3} ≰ {0, 1, 2, 2, 3}`. -/
theorem not_isFreeCentral_coneCoord_deletedShiArrangement_shiMatchingFourGraph [CharZero K] :
    ¬ IsFreeCentral (coneCoord (deletedShiArrangement K SimpleGraph.shiMatchingFourGraph)) := by
  classical
  intro hfree
  let A := coneCoord (deletedShiArrangement K SimpleGraph.shiMatchingFourGraph)
  let H : ℙ K (Dual K (Fin 5 → K)) :=
    shiShiftHyperplane K (by decide : (2 : Fin 4) ≠ 3) (1 : K)
  have hHA : H ∈ A :=
    mem_coneCoord_deletedShiArrangement_iff.mpr (Or.inr (Or.inr ⟨2, 3, by decide, by simp, rfl⟩))
  have herase : A.erase H = coneCoord (deletedShiArrangement K shiSingleEdgeFourGraph) := by
    ext Q; rw [Finset.mem_erase, mem_coneCoord_deletedShiArrangement_iff,
      mem_coneCoord_deletedShiArrangement_iff]
    constructor
    · rintro ⟨hQH, rfl | ⟨i, j, hij, rfl⟩ | ⟨i, j, hij, hadj, rfl⟩⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨i, j, hij, rfl⟩)
      · fin_cases i <;> fin_cases j <;> try exact absurd hij (by decide)
        all_goals
          first
          | exact Or.inr (Or.inr ⟨0, 1, by decide,
              (shiSingleEdgeFourGraph_adj 0 1).mpr (Or.inl ⟨rfl, rfl⟩), rfl⟩)
          | exact (hQH (by rfl)).elim
          | exact absurd hadj (by simp)
    · rintro (rfl | ⟨i, j, hij, rfl⟩ | ⟨i, j, hij, hadj, rfl⟩)
      · exact ⟨shiInfHyperplane_ne_shiShiftHyperplane _ _, Or.inl rfl⟩
      · refine ⟨fun heq ↦ ?_, Or.inr (Or.inl ⟨i, j, hij, rfl⟩)⟩
        exact zero_ne_one
          ((shiShiftHyperplane_eq_iff_of_lt hij (by decide : (2 : Fin 4) < 3)).mp heq).2.2
      · fin_cases i <;> fin_cases j <;> try exact absurd hij (by decide)
        all_goals
          first
          | exact absurd ((shiSingleEdgeFourGraph_adj _ _).mp hadj) (by decide)
          | (refine ⟨fun heq ↦ ?_, Or.inr (Or.inr ⟨0, 1, by decide, by simp, rfl⟩)⟩;
             exact absurd
               ((shiShiftHyperplane_eq_iff_of_lt (by decide : (0 : Fin 4) < 1)
                 (by decide : (2 : Fin 4) < 3)).mp heq).1 (by decide))
  have hG1 := exponents_coneCoord_deletedShiArrangement_shiSingleEdgeFourGraph (K := K)
  have hle : exponents (restrictCentral A H) ≤ exponents (A.erase H) :=
    exponents_restrictCentral_le_erase hHA hfree (herase ▸ hG1.1)
  have hmap := mapCentral_restrict_shiMatchingFourGraph_eq (K := K)
  have hRexp : exponents (restrictCentral A H) = {0, 1, 3, 3} := by
    rw [← exponents_mapCentral (shiMatchingElimEquiv K) (restrictCentral A H), hmap,
      exponents_coneCoord_shiArrangement K 2]
    rw [Multiset.replicate_succ, Multiset.replicate_one, Multiset.insert_eq_cons,
      Multiset.insert_eq_cons, Multiset.cons_add, Multiset.singleton_add]
    simp only [Multiset.insert_eq_cons]
  rw [hRexp, herase, hG1.2] at hle
  have hcnt := Multiset.count_le_of_le 3 hle
  norm_num at hcnt

/-- Converse direction of Athanasiadis's Theorem: over any field `K` of characteristic zero, if
`coneCoord (deletedShiArrangement K G)` is free, then `G` admits a Shi-free ordering. -/
theorem IsFreeCentral.hasShiFreeOrdering_of_deletedShiArrangement [CharZero K] {ℓ : ℕ}
    {G : SimpleGraph (Fin ℓ)}
    (hfree : IsFreeCentral (coneCoord (deletedShiArrangement K G))) :
    G.HasShiFreeOrdering := by
  by_contra hnot
  rcases G.not_hasShiFreeOrdering_iff_p3_or_twoK2.mp hnot with hp3 | h2k2
  · obtain ⟨f, hf, hcomap⟩ := G.hasDirectedP3_iff_exists_comap.mp hp3
    have h3 := hfree.comap_strictMono_deletedShiArrangement hf
    rw [hcomap] at h3
    exact not_isFreeCentral_coneCoord_deletedShiArrangement_shiPathThreeGraph K h3
  · obtain ⟨f, hfinj, hcomap⟩ := G.hasDirectedTwoK2_iff_exists_comap.mp h2k2
    let s : Finset (Fin ℓ) := Finset.univ.image f
    have hcard : s.card = 4 := by
      rw [Finset.card_image_of_injective _ hfinj, Finset.card_fin]
    let g : Fin 4 ↪o Fin ℓ := s.orderEmbOfFin hcard
    have h4 : IsFreeCentral (coneCoord (deletedShiArrangement K (G.comap g))) :=
      hfree.comap_strictMono_deletedShiArrangement g.strictMono
    -- Transport `G.comap g` to `shiMatchingFourGraph` via an orientation-preserving permutation
    have hbij : ∀ i : Fin 4, ∃ j : Fin 4, g j = f i := fun i ↦ by
      have hm : f i ∈ s := Finset.mem_image_of_mem f (Finset.mem_univ i)
      obtain ⟨j, hj⟩ := (s.orderIsoOfFin hcard).surjective ⟨f i, hm⟩
      exact ⟨j, congrArg Subtype.val hj⟩
    let σ : Fin 4 → Fin 4 := fun i ↦ (hbij i).choose
    have hσ_eq : ∀ i, g (σ i) = f i := fun i ↦ (hbij i).choose_spec
    have hσ_inj : Function.Injective σ := fun a b h ↦
      hfinj (by rw [← hσ_eq a, ← hσ_eq b, h])
    let eσ : Equiv.Perm (Fin 4) := Equiv.ofBijective σ (Finite.injective_iff_bijective.mp hσ_inj)
    let u0 := min (eσ 0) (eσ 1)
    let v0 := max (eσ 0) (eσ 1)
    let u1 := min (eσ 2) (eσ 3)
    let v1 := max (eσ 2) (eσ 3)
    let wFun : Fin 4 → Fin 4 := ![u0, v0, u1, v1]
    have h01_lt : u0 < v0 := by
      rcases lt_or_gt_of_ne (eσ.injective.ne (by decide : (0 : Fin 4) ≠ 1)) with h | h
      · simpa [u0, v0, min_eq_left h.le, max_eq_right h.le] using h
      · simpa [u0, v0, min_eq_right h.le, max_eq_left h.le] using h
    have h23_lt : u1 < v1 := by
      rcases lt_or_gt_of_ne (eσ.injective.ne (by decide : (2 : Fin 4) ≠ 3)) with h | h
      · simpa [u1, v1, min_eq_left h.le, max_eq_right h.le] using h
      · simpa [u1, v1, min_eq_right h.le, max_eq_left h.le] using h
    have hw_inj : Function.Injective wFun := by
      have hdisj : ∀ a ∈ ({eσ 0, eσ 1} : Finset (Fin 4)), ∀ b ∈ ({eσ 2, eσ 3} : Finset (Fin 4)),
          a ≠ b := by
        intro a ha b hb
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
          exact eσ.injective.ne (by decide)
      have hu0 : u0 ∈ ({eσ 0, eσ 1} : Finset (Fin 4)) := by
        rcases min_choice (eσ 0) (eσ 1) with h | h <;> simp [u0, h]
      have hv0 : v0 ∈ ({eσ 0, eσ 1} : Finset (Fin 4)) := by
        rcases max_choice (eσ 0) (eσ 1) with h | h <;> simp [v0, h]
      have hu1 : u1 ∈ ({eσ 2, eσ 3} : Finset (Fin 4)) := by
        rcases min_choice (eσ 2) (eσ 3) with h | h <;> simp [u1, h]
      have hv1 : v1 ∈ ({eσ 2, eσ 3} : Finset (Fin 4)) := by
        rcases max_choice (eσ 2) (eσ 3) with h | h <;> simp [v1, h]
      intro i j hij
      fin_cases i <;> fin_cases j <;>
        first | rfl | exact absurd hij h01_lt.ne | exact absurd hij h01_lt.ne'
              | exact absurd hij h23_lt.ne | exact absurd hij h23_lt.ne'
              | exact absurd hij (hdisj _ hu0 _ hu1) | exact absurd hij (hdisj _ hu0 _ hv1)
              | exact absurd hij (hdisj _ hv0 _ hu1) | exact absurd hij (hdisj _ hv0 _ hv1)
              | exact absurd hij (hdisj _ hu0 _ hu1).symm
              | exact absurd hij (hdisj _ hu0 _ hv1).symm
              | exact absurd hij (hdisj _ hv0 _ hu1).symm
              | exact absurd hij (hdisj _ hv0 _ hv1).symm
    let w : Equiv.Perm (Fin 4) := Equiv.ofBijective wFun (Finite.injective_iff_bijective.mp hw_inj)
    have hG4_adj : ∀ a b : Fin 4, (G.comap g).Adj a b ↔
        SimpleGraph.shiMatchingFourGraph.Adj (eσ.symm a) (eσ.symm b) := fun a b ↦ by
      have heq : G.Adj (f (eσ.symm a)) (f (eσ.symm b)) ↔
          SimpleGraph.shiMatchingFourGraph.Adj (eσ.symm a) (eσ.symm b) := by
        change (G.comap f).Adj _ _ ↔ _; rw [hcomap]
      rw [← heq]; simp only [SimpleGraph.comap_adj, ← hσ_eq]
      have ha : σ (eσ.symm a) = a := eσ.apply_symm_apply a
      have hb : σ (eσ.symm b) = b := eσ.apply_symm_apply b
      rw [ha, hb]
    have hcomp_eq : (G.comap g).comap w.toEmbedding = SimpleGraph.shiMatchingFourGraph := by
      ext i j
      change (G.comap g).Adj (wFun i) (wFun j) ↔ _
      rw [hG4_adj]
      have h01 : (eσ.symm u0 = 0 ∧ eσ.symm v0 = 1) ∨ (eσ.symm u0 = 1 ∧ eσ.symm v0 = 0) := by
        rcases le_total (eσ 0) (eσ 1) with h | h
        · left; simp [u0, v0, min_eq_left h, max_eq_right h]
        · right; simp [u0, v0, min_eq_right h, max_eq_left h]
      have h23 : (eσ.symm u1 = 2 ∧ eσ.symm v1 = 3) ∨ (eσ.symm u1 = 3 ∧ eσ.symm v1 = 2) := by
        rcases le_total (eσ 2) (eσ 3) with h | h
        · left; simp [u1, v1, min_eq_left h, max_eq_right h]
        · right; simp [u1, v1, min_eq_right h, max_eq_left h]
      rcases h01 with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rcases h23 with ⟨hc, hd⟩ | ⟨hc, hd⟩ <;>
        fin_cases i <;> fin_cases j <;> simp [wFun, ha, hb, hc, hd]
    have hord : ∀ ⦃i j : Fin 4⦄, w i < w j → (G.comap g).Adj (w i) (w j) → i < j := by
      intro i j hlt hadj
      have hm : SimpleGraph.shiMatchingFourGraph.Adj i j := by
        rw [← hcomp_eq]; exact hadj
      have hmp := SimpleGraph.shiMatchingFourGraph_adj.mp hm
      rcases hmp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · decide
      · exact (lt_asymm h01_lt hlt).elim
      · decide
      · exact (lt_asymm h23_lt hlt).elim
    have hfinal : IsFreeCentral
        (coneCoord (deletedShiArrangement K SimpleGraph.shiMatchingFourGraph)) := by
      rw [← hcomp_eq, ← mapCentral_shiPermEquiv_deletedShiArrangement hord,
        isFreeCentral_mapCentral_iff]
      exact h4
    exact not_isFreeCentral_coneCoord_deletedShiArrangement_shiMatchingFourGraph K hfinal

end ConverseShi

/-! ### 3. Athanasiadis's Theorem (`List.TFAE`) and witnesses -/

section AthanasiadisTFAE

variable {K : Type*} [Field K]

/-- **Athanasiadis's Theorem** (coordinate cone form): over any field `K` of characteristic zero,
for any simple graph `G` on `Fin ℓ`, the following are equivalent:
1. `IsFreeCentral (coneCoord (deletedShiArrangement K G))`
2. `IsInductivelyFree (coneCoord (deletedShiArrangement K G))`
3. `G.HasShiFreeOrdering`. -/
theorem coneCoord_deletedShiArrangement_free_tfae [CharZero K] {ℓ : ℕ}
    (G : SimpleGraph (Fin ℓ)) :
    List.TFAE [
      IsFreeCentral (coneCoord (deletedShiArrangement K G)),
      IsInductivelyFree (coneCoord (deletedShiArrangement K G)),
      G.HasShiFreeOrdering
    ] := by
  tfae_have 1 → 3 := fun h ↦ h.hasShiFreeOrdering_of_deletedShiArrangement
  tfae_have 3 → 2 := fun h ↦
    SimpleGraph.HasShiFreeOrdering.isInductivelyFree_coneCoord_deletedShiArrangement (K := K) h
  tfae_have 2 → 1 := fun h ↦ h.isFreeCentral
  tfae_finish

/-- **Athanasiadis's Theorem** (coordinate-free cone form): over any field `K` of characteristic
zero, `IsFreeCentral`, `IsInductivelyFree`, and `G.HasShiFreeOrdering` are equivalent for
`cone (deletedShiArrangement K G)`. -/
theorem cone_deletedShiArrangement_free_tfae [CharZero K] {ℓ : ℕ}
    (G : SimpleGraph (Fin ℓ)) :
    List.TFAE [
      IsFreeCentral (cone (deletedShiArrangement K G)),
      IsInductivelyFree (cone (deletedShiArrangement K G)),
      G.HasShiFreeOrdering
    ] := by
  tfae_have 1 → 3 := fun h ↦
    ((coneCoord_deletedShiArrangement_free_tfae (K := K) G).out 1 3).mp
      (coneCoord_def (deletedShiArrangement K G) ▸
        (isFreeCentral_mapCentral_iff (snocLinearEquiv K ℓ) _).mpr h)
  tfae_have 3 → 2 := fun h ↦
    SimpleGraph.HasShiFreeOrdering.isInductivelyFree_cone_deletedShiArrangement (K := K) h
  tfae_have 2 → 1 := fun h ↦ h.isFreeCentral
  tfae_finish

/-- Biconditional form of Athanasiadis's Theorem for `coneCoord (deletedShiArrangement K G)`. -/
theorem isFreeCentral_coneCoord_deletedShiArrangement_iff [CharZero K] {ℓ : ℕ}
    (G : SimpleGraph (Fin ℓ)) :
    IsFreeCentral (coneCoord (deletedShiArrangement K G)) ↔ G.HasShiFreeOrdering :=
  (coneCoord_deletedShiArrangement_free_tfae (K := K) G).out 1 3

/-- Biconditional form of Athanasiadis's Theorem for `cone (deletedShiArrangement K G)`. -/
theorem isFreeCentral_cone_deletedShiArrangement_iff [CharZero K] {ℓ : ℕ}
    (G : SimpleGraph (Fin ℓ)) :
    IsFreeCentral (cone (deletedShiArrangement K G)) ↔ G.HasShiFreeOrdering :=
  (cone_deletedShiArrangement_free_tfae (K := K) G).out 1 3

end AthanasiadisTFAE

/-! ### 4. Concrete positive and negative witnesses -/

section Witnesses

variable (K : Type*) [Field K]

/-- Positive witness: `shiSingleEdgeThreeGraph` is not right-closed, yet admits a Shi-free ordering,
so its deleted Shi cone is inductively free over any field of characteristic zero. -/
theorem isInductivelyFree_coneCoord_deletedShiArrangement_shiSingleEdgeThreeGraph [CharZero K] :
    IsInductivelyFree (coneCoord (deletedShiArrangement K SimpleGraph.shiSingleEdgeThreeGraph)) :=
  SimpleGraph.HasShiFreeOrdering.isInductivelyFree_coneCoord_deletedShiArrangement
    SimpleGraph.hasShiFreeOrdering_shiSingleEdgeThreeGraph

/-- Positive witness: `charPolyAffine (shiArrangement ℚ 3) = X * (X - 3)^2` and evaluates at `-1`
to `-16` (16 regions). -/
theorem charPolyAffine_shiArrangement_rat_three :
    charPolyAffine (shiArrangement ℚ 3) = Polynomial.X * (Polynomial.X - 3) ^ 2 ∧
      (-1 : ℤ) ^ 3 * Polynomial.eval (-1 : ℤ) (charPolyAffine (shiArrangement ℚ 3)) = 16 := by
  refine ⟨by simpa using charPolyAffine_shiArrangement ℚ 3, ?_⟩
  simpa using eval_neg_one_charPolyAffine_shiArrangement ℚ 3

end Witnesses

end HyperplaneArrangement
