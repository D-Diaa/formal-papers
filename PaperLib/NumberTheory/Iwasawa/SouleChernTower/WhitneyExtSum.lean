/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.AdamsPureMap

import all PaperLib.NumberTheory.Iwasawa.SouleChernTower.AdamsPolyBundle
import all PaperLib.NumberTheory.Iwasawa.SouleChernTower.GrassmannIsoHomotopy
import all PaperLib.NumberTheory.Iwasawa.SouleChernTower.GrassmannLineChern
import all PaperLib.NumberTheory.Iwasawa.SouleChernTower.GrassmannTensorEmbed
import Mathlib.Tactic.Ring

/-!
# Order-Embedding Functoriality and Whitney Exterior-Power Direct Sum on Grassmannians

Establishes the finite-Grassmannian coordinate-embedding theorems for exterior powers of
order-embedded bundles and block direct sums:

1. **Order-Embedding Functoriality**: proves `grassmannEmbed_extPower_of_orderEmb` and
   `grassmannEmbed_polyBundle_of_orderEmb` for any strictly monotone coordinate embedding
   `ι : Fin M₁ ↪o Fin M₂`.
2. **Whitney Exterior-Power Direct Sum**: constructs the partial direct sum `extSplitGrassmann`
   and proves `grassmannEmbed_extPower_blockSum` (`⨁_{i=0}^k (⋀^i V ⊗ ⋀^{k-i} W) ↪ ⋀^k(V ⊕ W)`)
   via Leibniz pigeonhole block-determinant vanishing and `Matrix.det_fromBlocks_zero₂₁`.
-/

public noncomputable section

open Matrix Module Set Topology TauCeti
open TauCeti.finiteGrassmannian TauCeti.finiteOrthonormalFrame
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.AdamsPolyBundle
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.GrassmannIsoHomotopy
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.GrassmannLineChern
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.GrassmannTensorEmbed
open scoped BigOperators InnerProductSpace Matrix Topology

namespace PaperLib.NumberTheory.Iwasawa.SouleChernTower.WhitneyExtSum

/-! ### 1. Order-Embedding Functoriality and Whitney Exterior-Power Direct Sum -/

section WhitneyExteriorSum

private lemma orderEmbOfFin_map {a b k : ℕ} (f : Fin a ↪o Fin b) (s : Finset (Fin a))
    (hs : s.card = k) (hsm : (s.map f.toEmbedding).card = k) (t : Fin k) :
    (s.map f.toEmbedding).orderEmbOfFin hsm t = f (s.orderEmbOfFin hs t) := by
  let g : Fin k ↪o Fin b := (s.orderEmbOfFin hs).trans f
  have hmem : ∀ i : Fin k, g i ∈ s.map f.toEmbedding := fun i ↦
    Finset.mem_map.mpr ⟨s.orderEmbOfFin hs i, Finset.orderEmbOfFin_mem s hs i, rfl⟩
  exact congrArg (fun e : Fin k ↪o Fin b ↦ e t) (Finset.orderEmbOfFin_unique' hsm hmem).symm

private def finCastAddEmb (M N : ℕ) : Fin M ↪o Fin (M + N) :=
  OrderEmbedding.ofStrictMono (Fin.castAdd N) fun _ _ h ↦ h

private def finNatAddEmb (M N : ℕ) : Fin N ↪o Fin (M + N) :=
  OrderEmbedding.ofStrictMono (Fin.natAdd M) fun _ _ h ↦ by
    change M + _ < M + _; exact Nat.add_lt_add_left h M

private lemma disjoint_castAdd_natAdd {M N : ℕ} (s₁ : Finset (Fin M)) (s₂ : Finset (Fin N)) :
    Disjoint (s₁.map (finCastAddEmb M N).toEmbedding) (s₂.map (finNatAddEmb M N).toEmbedding) := by
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx₁
  obtain ⟨j, _, hj⟩ := Finset.mem_map.mp hx₂
  have hv := congrArg Fin.val hj
  change M + j.1 = i.1 at hv
  omega

private lemma orderEmbOfFin_union_castAdd_natAdd {M N i j k : ℕ} (hijk : i + j = k)
    (s₁ : Finset (Fin M)) (hs₁ : s₁.card = i) (s₂ : Finset (Fin N)) (hs₂ : s₂.card = j)
    (hcard : (s₁.map (finCastAddEmb M N).toEmbedding ∪
      s₂.map (finNatAddEmb M N).toEmbedding).card = k) :
    (∀ a : Fin i, (s₁.map (finCastAddEmb M N).toEmbedding ∪
        s₂.map (finNatAddEmb M N).toEmbedding).orderEmbOfFin hcard ⟨a.1, by omega⟩ =
      Fin.castAdd N (s₁.orderEmbOfFin hs₁ a)) ∧
    (∀ b : Fin j, (s₁.map (finCastAddEmb M N).toEmbedding ∪
        s₂.map (finNatAddEmb M N).toEmbedding).orderEmbOfFin hcard ⟨i + b.1, by omega⟩ =
      Fin.natAdd M (s₂.orderEmbOfFin hs₂ b)) := by
  let e : Fin (i + j) ≃ Fin k := finCongr hijk
  let g : Fin k → Fin (M + N) := fun t ↦
    Fin.addCases (fun a : Fin i ↦ Fin.castAdd N (s₁.orderEmbOfFin hs₁ a))
      (fun b : Fin j ↦ Fin.natAdd M (s₂.orderEmbOfFin hs₂ b)) (e.symm t)
  have hgMono : StrictMono g := by
    intro t₁ t₂ ht
    have hlt : e.symm t₁ < e.symm t₂ := ht
    dsimp only [g]
    refine Fin.addCases (fun a₁ ↦ Fin.addCases (fun a₂ ↦ ?_) (fun b₂ ↦ ?_) (e.symm t₂))
      (fun b₁ ↦ Fin.addCases (fun a₂ ↦ ?_) (fun b₂ ↦ ?_) (e.symm t₂)) (e.symm t₁) hlt
    · intro hlt'
      simp only [Fin.addCases_left]
      exact (finCastAddEmb M N).strictMono ((s₁.orderEmbOfFin hs₁).strictMono hlt')
    · intro _
      simp only [Fin.addCases_left, Fin.addCases_right]
      change (s₁.orderEmbOfFin hs₁ a₁).1 < M + (s₂.orderEmbOfFin hs₂ b₂).1
      omega
    · intro hlt'
      exfalso; change i + b₁.1 < a₂.1 at hlt'; omega
    · intro hlt'
      simp only [Fin.addCases_right]
      have hb : b₁ < b₂ := by
        change i + b₁.1 < i + b₂.1 at hlt'; exact Fin.mk_lt_mk.mpr (by omega)
      exact (finNatAddEmb M N).strictMono ((s₂.orderEmbOfFin hs₂).strictMono hb)
  let gO : Fin k ↪o Fin (M + N) := OrderEmbedding.ofStrictMono g hgMono
  have hmem : ∀ t : Fin k, gO t ∈ s₁.map (finCastAddEmb M N).toEmbedding ∪
      s₂.map (finNatAddEmb M N).toEmbedding := fun t ↦ by
    change g t ∈ _; dsimp only [g]
    refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) (e.symm t)
    · simp only [Fin.addCases_left]
      exact Finset.mem_union_left _ (Finset.mem_map.mpr
        ⟨s₁.orderEmbOfFin hs₁ a, Finset.orderEmbOfFin_mem s₁ hs₁ a, rfl⟩)
    · simp only [Fin.addCases_right]
      exact Finset.mem_union_right _ (Finset.mem_map.mpr
        ⟨s₂.orderEmbOfFin hs₂ b, Finset.orderEmbOfFin_mem s₂ hs₂ b, rfl⟩)
  have hEq := (Finset.orderEmbOfFin_unique' (f := gO) hcard hmem).symm
  refine ⟨fun a ↦ ?_, fun b ↦ ?_⟩
  · have h := congrArg (fun f : Fin k ↪o Fin (M + N) ↦ f ⟨a.1, by omega⟩) hEq
    refine h.trans ?_
    change g ⟨a.1, by omega⟩ = _; dsimp only [g]
    have he : e.symm ⟨a.1, by omega⟩ = Fin.castAdd j a := Fin.ext rfl
    rw [he, Fin.addCases_left]
  · have h := congrArg (fun f : Fin k ↪o Fin (M + N) ↦ f ⟨i + b.1, by omega⟩) hEq
    refine h.trans ?_
    change g ⟨i + b.1, by omega⟩ = _; dsimp only [g]
    have he : e.symm ⟨i + b.1, by omega⟩ = Fin.natAdd i b := Fin.ext rfl
    rw [he, Fin.addCases_right]

private lemma det_eq_zero_of_block_mismatch {k i j : ℕ} (hi : i ≤ k) (hj : j ≤ k) (hij : i ≠ j)
    (B : Matrix (Fin k) (Fin k) ℂ)
    (hUR : ∀ r c : Fin k, r.1 < i → j ≤ c.1 → B r c = 0)
    (hLL : ∀ r c : Fin k, i ≤ r.1 → c.1 < j → B r c = 0) : B.det = 0 := by
  rw [Matrix.det_apply]
  refine Finset.sum_eq_zero fun σ _ ↦ ?_
  suffices h0 : ∏ r : Fin k, B (σ r) r = 0 by rw [h0, smul_zero]
  have hcardLt (m : ℕ) (hm : m ≤ k) :
      (Finset.univ.filter (fun x : Fin k ↦ x.1 < m)).card = m := by
    have hbij : Finset.univ.filter (fun x : Fin k ↦ x.1 < m) =
        (Finset.univ : Finset (Fin m)).map ⟨Fin.castLE hm, Fin.castLE_injective hm⟩ := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Function.Embedding.coeFn_mk]
      exact ⟨fun hx ↦ ⟨⟨x.1, hx⟩, Fin.ext rfl⟩, fun ⟨a, ha⟩ ↦ by rw [← ha]; exact a.2⟩
    rw [hbij, Finset.card_map, Finset.card_fin]
  by_cases hlt : j < i
  · let S := Finset.univ.filter (fun r : Fin k ↦ r.1 < i)
    let T := Finset.univ.filter (fun c : Fin k ↦ c.1 < j)
    have hnotSub : ¬ (S.image σ.symm ⊆ T) := fun hsub ↦ by
      have hle := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ σ.symm.injective, hcardLt i hi, hcardLt j hj] at hle
      omega
    rw [Finset.not_subset] at hnotSub
    obtain ⟨c, hcS, hcT⟩ := hnotSub
    obtain ⟨r, hrS, rfl⟩ := Finset.mem_image.mp hcS
    have hrLt : r.1 < i := (Finset.mem_filter.mp hrS).2
    have hcGe : j ≤ (σ.symm r).1 := by
      have h := Finset.mem_filter.not.mp hcT; simp only [Finset.mem_univ, true_and] at h; omega
    refine Finset.prod_eq_zero (Finset.mem_univ (σ.symm r)) ?_
    rw [Equiv.apply_symm_apply]
    exact hUR r (σ.symm r) hrLt hcGe
  · have hij' : i < j := by omega
    let S := Finset.univ.filter (fun c : Fin k ↦ c.1 < j)
    let T := Finset.univ.filter (fun r : Fin k ↦ r.1 < i)
    have hnotSub : ¬ (S.image σ ⊆ T) := fun hsub ↦ by
      have hle := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ σ.injective, hcardLt j hj, hcardLt i hi] at hle
      omega
    rw [Finset.not_subset] at hnotSub
    obtain ⟨r, hrS, hrT⟩ := hnotSub
    obtain ⟨c, hcS, rfl⟩ := Finset.mem_image.mp hrS
    have hcLt : c.1 < j := (Finset.mem_filter.mp hcS).2
    have hrGe : i ≤ (σ c).1 := by
      have h := Finset.mem_filter.not.mp hrT; simp only [Finset.mem_univ, true_and] at h; omega
    exact Finset.prod_eq_zero (Finset.mem_univ c) (hLL (σ c) c hrGe hcLt)

private lemma det_of_block_match {k i : ℕ} (hi : i ≤ k) (B : Matrix (Fin k) (Fin k) ℂ)
    (A : Matrix (Fin i) (Fin i) ℂ) (D : Matrix (Fin (k - i)) (Fin (k - i)) ℂ)
    (hUL : ∀ r c : Fin i, B ⟨r.1, by omega⟩ ⟨c.1, by omega⟩ = A r c)
    (hLR : ∀ r c : Fin (k - i), B ⟨i + r.1, by omega⟩ ⟨i + c.1, by omega⟩ = D r c)
    (hUR : ∀ r c : Fin k, r.1 < i → i ≤ c.1 → B r c = 0)
    (hLL : ∀ r c : Fin k, i ≤ r.1 → c.1 < i → B r c = 0) : B.det = A.det * D.det := by
  let e : Fin i ⊕ Fin (k - i) ≃ Fin k := finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hi))
  have heL (r : Fin i) : e (Sum.inl r) = ⟨r.1, by omega⟩ := Fin.ext rfl
  have heR (r : Fin (k - i)) : e (Sum.inr r) = ⟨i + r.1, by omega⟩ := Fin.ext rfl
  rw [← Matrix.det_reindex_self e.symm B]
  have hRe : Matrix.reindex e.symm e.symm B = Matrix.fromBlocks A 0 0 D := by
    ext p q
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm]
    cases p with
    | inl r =>
      cases q with
      | inl c => rw [heL, heL]; exact hUL r c
      | inr c =>
        rw [heL, heR]
        exact hUR ⟨r.1, by omega⟩ ⟨i + c.1, by omega⟩ r.2 (by dsimp; omega)
    | inr r =>
      cases q with
      | inl c =>
        rw [heR, heL]
        exact hLL ⟨i + r.1, by omega⟩ ⟨c.1, by omega⟩ (by dsimp; omega) c.2
      | inr c => rw [heR, heR]; exact hLR r c
  rw [hRe, Matrix.det_fromBlocks_zero₂₁]

/-- Functoriality of `extPowerGrassmann k` under strictly monotone coordinate embeddings
`ι : Fin M₁ ↪o Fin M₂` (`\label{lem:sct-wes-order}`). -/
theorem grassmannEmbed_extPower_of_orderEmb {X : Type*} {r M₁ M₂ : ℕ} (k : ℕ)
    (ι : Fin M₁ ↪o Fin M₂) (f : X → finiteGrassmannian ℂ r M₁) (g : X → finiteGrassmannian ℂ r M₂)
    (hfg : ∀ x, (g x).1 = (f x).1.map (Function.ExtendByZero.linearMap ℂ ℂ ι.toEmbedding)) :
    GrassmannEmbed (fun x ↦ extPowerGrassmann k (f x)) (fun x ↦ extPowerGrassmann k (g x)) := by
  let κ : Fin (M₁.choose k) ↪ Fin (M₂.choose k) :=
    ⟨fun J ↦ kSubsetEquiv k M₂ ⟨((kSubsetEquiv k M₁).symm J).1.map ι.toEmbedding, by
        rw [Finset.card_map, ((kSubsetEquiv k M₁).symm J).2]⟩,
      fun J₁ J₂ h ↦ by
        have h1 := congrArg Subtype.val ((kSubsetEquiv k M₂).injective h)
        exact (kSubsetEquiv k M₁).symm.injective
          (Subtype.ext (Finset.map_injective ι.toEmbedding h1))⟩
  have hκ (J : Fin (M₁.choose k)) : κ J = kSubsetEquiv k M₂
      ⟨((kSubsetEquiv k M₁).symm J).1.map ι.toEmbedding, by
        rw [Finset.card_map, ((kSubsetEquiv k M₁).symm J).2]⟩ := rfl
  refine ⟨κ, fun x ↦ ?_⟩
  obtain ⟨u, hu⟩ := frameSpan_toFullRankFrame_surjective (f x)
  have hgx : g x = frameSpan (embedFrame ι.toEmbedding u).toFullRankFrame := by
    apply Subtype.ext; rw [hfg x, ← hu, frameSpan_embedFrame]
  dsimp only
  rw [hgx, ← hu, extPowerGrassmann_frameSpan, extPowerGrassmann_frameSpan, ← frameSpan_embedFrame κ]
  congr 2; ext I J
  simp only [coe_toFullRankFrame, extFrame_apply, compoundMatrix_apply, embedFrame]
  by_cases hJ : J ∈ range κ
  · rcases hJ with ⟨J₀, rfl⟩
    rw [extendByZero_apply_of_mem]
    congr 1; ext a b
    simp only [Matrix.submatrix_apply, Matrix.of_apply]
    have hord := orderEmbOfFin_map ι ((kSubsetEquiv k M₁).symm J₀).1
      ((kSubsetEquiv k M₁).symm J₀).2 (by rw [Finset.card_map, ((kSubsetEquiv k M₁).symm J₀).2]) b
    have hEq : ((kSubsetEquiv k M₂).symm (κ J₀)).1.orderEmbOfFin
        ((kSubsetEquiv k M₂).symm (κ J₀)).2 b =
        ι (((kSubsetEquiv k M₁).symm J₀).1.orderEmbOfFin ((kSubsetEquiv k M₁).symm J₀).2 b) := by
      have hsym : (kSubsetEquiv k M₂).symm (κ J₀) =
          ⟨((kSubsetEquiv k M₁).symm J₀).1.map ι.toEmbedding, by
            rw [Finset.card_map, ((kSubsetEquiv k M₁).symm J₀).2]⟩ := by
        rw [hκ, Equiv.symm_apply_apply]
      simpa only [hsym] using hord
    rw [hEq]
    exact extendByZero_apply_of_mem ι.toEmbedding _ _
  · rw [Function.ExtendByZero.linearMap_apply_of_notMem_range ℂ _ hJ]
    set sJ := (kSubsetEquiv k M₂).symm J
    have hex : ∃ b : Fin k, sJ.1.orderEmbOfFin sJ.2 b ∉ range ι.toEmbedding := by
      by_contra hall; push Not at hall
      let sJ0 : Finset (Fin M₁) := Finset.univ.image fun b : Fin k ↦ (hall b).choose
      have hmap : sJ0.map ι.toEmbedding = sJ.1 := by
        ext y; simp only [Finset.mem_map, sJ0, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨w, ⟨b, rfl⟩, rfl⟩
          rw [(hall b).choose_spec]; exact Finset.orderEmbOfFin_mem sJ.1 sJ.2 b
        · intro hy
          let b := (sJ.1.orderIsoOfFin sJ.2).symm ⟨y, hy⟩
          have hb : sJ.1.orderEmbOfFin sJ.2 b = y :=
            congrArg Subtype.val ((sJ.1.orderIsoOfFin sJ.2).apply_symm_apply ⟨y, hy⟩)
          exact ⟨(hall b).choose, ⟨b, rfl⟩, (hall b).choose_spec.trans hb⟩
      have hcard : sJ0.card = k := by
        have := congrArg Finset.card hmap; rwa [Finset.card_map, sJ.2] at this
      apply hJ
      refine ⟨kSubsetEquiv k M₁ ⟨sJ0, hcard⟩, ?_⟩
      rw [hκ]
      have hsub : (⟨((kSubsetEquiv k M₁).symm (kSubsetEquiv k M₁ ⟨sJ0, hcard⟩)).1.map
            ι.toEmbedding, by rw [Finset.card_map, ((kSubsetEquiv k M₁).symm _).2]⟩ :
          {s : Finset (Fin M₂) // s.card = k}) = sJ := by
        apply Subtype.ext; simpa only [Equiv.symm_apply_apply] using hmap
      rw [hsub]; exact (kSubsetEquiv k M₂).apply_symm_apply J
    obtain ⟨b, hb⟩ := hex
    refine Matrix.det_eq_zero_of_column_eq_zero b fun a ↦ ?_
    simp only [Matrix.submatrix_apply, Matrix.of_apply]
    exact Function.ExtendByZero.linearMap_apply_of_notMem_range ℂ _ hb

/-- Functoriality of `polyBundleGrassmann L` under strictly monotone coordinate embeddings
(`\label{lem:sct-wes-order}`). -/
theorem grassmannEmbed_polyBundle_of_orderEmb {X : Type*} {r M₁ M₂ : ℕ} (L : List (List ℕ))
    (ι : Fin M₁ ↪o Fin M₂) (f : X → finiteGrassmannian ℂ r M₁) (g : X → finiteGrassmannian ℂ r M₂)
    (hfg : ∀ x, (g x).1 = (f x).1.map (Function.ExtendByZero.linearMap ℂ ℂ ι.toEmbedding)) :
    GrassmannEmbed (fun x ↦ polyBundleGrassmann L (f x)) (fun x ↦ polyBundleGrassmann L (g x)) := by
  have hMon : ∀ a : List ℕ,
      GrassmannEmbed (fun x ↦ extMonomGrassmann a (f x)) (fun x ↦ extMonomGrassmann a (g x)) := by
    intro a; induction a with
    | nil => exact GrassmannEmbed.refl _
    | cons k ks ih =>
      exact GrassmannEmbed.tensor (grassmannEmbed_extPower_of_orderEmb k ι f g hfg) ih
  induction L with
  | nil => exact GrassmannEmbed.refl _
  | cons a L ih => exact GrassmannEmbed.blockSum (hMon a) ih

/-- Rank of the partial Whitney direct sum `⨁_{i < m} (⋀^i V ⊗ ⋀^{k-i} W)`. -/
@[expose] def extSplitRank (a b k : ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => a.choose m * b.choose (k - m) + extSplitRank a b k m

/-- Ambient dimension of the partial Whitney direct sum `⨁_{i < m} (⋀^i V ⊗ ⋀^{k-i} W)`. -/
@[expose] def extSplitAmb (M N k : ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => M.choose m * N.choose (k - m) + extSplitAmb M N k m

@[simp] theorem extSplitRank_zero (a b k : ℕ) : extSplitRank a b k 0 = 0 := rfl
@[simp] theorem extSplitAmb_zero (M N k : ℕ) : extSplitAmb M N k 0 = 0 := rfl

/-- Partial Whitney direct sum `⨁_{i < m} (⋀^i V ⊗ ⋀^{k-i} W)` on Grassmannians
(`\label{def:sct-wes-split}`). -/
def extSplitGrassmann {a M b N : ℕ} (k : ℕ) :
    (m : ℕ) → finiteGrassmannian ℂ a M → finiteGrassmannian ℂ b N →
      finiteGrassmannian ℂ (extSplitRank a b k m) (extSplitAmb M N k m)
  | 0, _, _ => ⟨⊥, by rw [extSplitRank_zero, finrank_bot]⟩
  | m + 1, V, W =>
      blockSum (tensorGrassmann (extPowerGrassmann m V) (extPowerGrassmann (k - m) W))
        (extSplitGrassmann k m V W)

private def extSplitFrame {a M b N : ℕ} (k : ℕ) :
    (m : ℕ) → finiteOrthonormalFrame ℂ a M → finiteOrthonormalFrame ℂ b N →
      finiteOrthonormalFrame ℂ (extSplitRank a b k m) (extSplitAmb M N k m)
  | 0, _, _ => standard ℂ (le_refl 0)
  | m + 1, u, v => blockSumFrame (kronFrame (extFrame m u) (extFrame (k - m) v))
      (extSplitFrame k m u v)

private lemma frameSpan_extSplitFrame {a M b N : ℕ} (k : ℕ) (m : ℕ)
    (u : finiteOrthonormalFrame ℂ a M) (v : finiteOrthonormalFrame ℂ b N) :
    frameSpan (extSplitFrame k m u v).toFullRankFrame =
      extSplitGrassmann k m (frameSpan u.toFullRankFrame) (frameSpan v.toFullRankFrame) := by
  induction m with
  | zero =>
    change (frameSpan _ : finiteGrassmannian ℂ 0 0) = _
    exact Subsingleton.elim _ _
  | succ m ih =>
    change frameSpan (blockSumFrame (kronFrame (extFrame m u) (extFrame (k - m) v))
        (extSplitFrame k m u v)).toFullRankFrame =
      blockSum (tensorGrassmann (extPowerGrassmann m (frameSpan u.toFullRankFrame))
          (extPowerGrassmann (k - m) (frameSpan v.toFullRankFrame)))
        (extSplitGrassmann k m (frameSpan u.toFullRankFrame) (frameSpan v.toFullRankFrame))
    rw [frameSpan_blockSumFrame, extPowerGrassmann_frameSpan, extPowerGrassmann_frameSpan,
      tensorGrassmann_frameSpan, ih]

private lemma extSplitRank_eq_sum (a b k m : ℕ) :
    extSplitRank a b k m = ∑ i ∈ Finset.range m, a.choose i * b.choose (k - i) := by
  induction m with
  | zero => simp [extSplitRank]
  | succ m ih => rw [extSplitRank, ih, Finset.sum_range_succ, add_comm]

private lemma extSplitRank_full (a b k : ℕ) :
    extSplitRank a b k (k + 1) = (a + b).choose k := by
  rw [extSplitRank_eq_sum, Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

private def splitSubsetPair (M N k i : ℕ) (hi : i ≤ k) (J : Fin (M.choose i * N.choose (k - i))) :
    {s : Finset (Fin (M + N)) // s.card = k} :=
  let s₁ := ((kSubsetEquiv i M).symm (finProdFinEquiv.symm J).1).1
  let s₂ := ((kSubsetEquiv (k - i) N).symm (finProdFinEquiv.symm J).2).1
  ⟨s₁.map (finCastAddEmb M N).toEmbedding ∪ s₂.map (finNatAddEmb M N).toEmbedding, by
    rw [Finset.card_union_of_disjoint (disjoint_castAdd_natAdd s₁ s₂), Finset.card_map,
      Finset.card_map, ((kSubsetEquiv i M).symm _).2, ((kSubsetEquiv (k - i) N).symm _).2]
    omega⟩

private lemma splitSubsetPair_filter_left {M N k i : ℕ} (hi : i ≤ k)
    (J : Fin (M.choose i * N.choose (k - i))) :
    ((splitSubsetPair M N k i hi J).1.filter fun x : Fin (M + N) ↦ x.1 < M).card = i := by
  set s₁ := ((kSubsetEquiv i M).symm (finProdFinEquiv.symm J).1).1
  have hEq : (splitSubsetPair M N k i hi J).1.filter (fun x : Fin (M + N) ↦ x.1 < M) =
      s₁.map (finCastAddEmb M N).toEmbedding := by
    ext x
    simp only [splitSubsetPair, Finset.mem_filter, Finset.mem_union, Finset.mem_map]
    constructor
    · rintro ⟨⟨a, ha, rfl⟩ | ⟨b, _, rfl⟩, hx⟩
      · exact ⟨a, ha, rfl⟩
      · exfalso; change M + b.1 < M at hx; omega
    · rintro ⟨a, ha, rfl⟩; exact ⟨Or.inl ⟨a, ha, rfl⟩, a.2⟩
  rw [hEq, Finset.card_map, ((kSubsetEquiv i M).symm _).2]

private lemma splitSubsetPair_inj {M N k i : ℕ} (hi : i ≤ k) :
    Function.Injective (splitSubsetPair M N k i hi) := by
  intro J₁ J₂ h
  have hS := congrArg Subtype.val h
  have hLeft : ∀ J, (splitSubsetPair M N k i hi J).1.filter (fun x : Fin (M + N) ↦ x.1 < M) =
      ((kSubsetEquiv i M).symm (finProdFinEquiv.symm J).1).1.map
        (finCastAddEmb M N).toEmbedding := by
    intro J; ext x
    simp only [splitSubsetPair, Finset.mem_filter, Finset.mem_union, Finset.mem_map]
    constructor
    · rintro ⟨⟨a, ha, rfl⟩ | ⟨b, _, rfl⟩, hx⟩
      · exact ⟨a, ha, rfl⟩
      · exfalso; change M + b.1 < M at hx; omega
    · rintro ⟨a, ha, rfl⟩; exact ⟨Or.inl ⟨a, ha, rfl⟩, a.2⟩
  have hRight : ∀ J, (splitSubsetPair M N k i hi J).1.filter (fun x : Fin (M + N) ↦ M ≤ x.1) =
      ((kSubsetEquiv (k - i) N).symm (finProdFinEquiv.symm J).2).1.map
        (finNatAddEmb M N).toEmbedding := by
    intro J; ext x
    simp only [splitSubsetPair, Finset.mem_filter, Finset.mem_union, Finset.mem_map]
    constructor
    · rintro ⟨⟨a, _, rfl⟩ | ⟨b, hb, rfl⟩, hx⟩
      · exfalso; change M ≤ a.1 at hx; omega
      · exact ⟨b, hb, rfl⟩
    · rintro ⟨b, hb, rfl⟩; exact ⟨Or.inr ⟨b, hb, rfl⟩, by change M ≤ M + b.1; omega⟩
  have h1 := congrArg (fun s : Finset (Fin (M + N)) ↦ s.filter fun x ↦ x.1 < M) hS
  rw [hLeft J₁, hLeft J₂] at h1
  have h1' := (kSubsetEquiv i M).symm.injective (Subtype.ext (Finset.map_injective _ h1))
  have h2 := congrArg (fun s : Finset (Fin (M + N)) ↦ s.filter fun x ↦ M ≤ x.1) hS
  rw [hRight J₁, hRight J₂] at h2
  have h2' := (kSubsetEquiv (k - i) N).symm.injective (Subtype.ext (Finset.map_injective _ h2))
  exact finProdFinEquiv.symm.injective (Prod.ext h1' h2')

private lemma exists_splitSubsetPair (M N k : ℕ) (J : Fin ((M + N).choose k)) :
    ∃ (j : ℕ) (hj : j ≤ k) (J₀ : Fin (M.choose j * N.choose (k - j))),
      J = kSubsetEquiv k (M + N) (splitSubsetPair M N k j hj J₀) := by
  set s := (kSubsetEquiv k (M + N)).symm J
  let sL : Finset (Fin M) :=
    (s.1.filter fun x : Fin (M + N) ↦ x.1 < M).preimage (finCastAddEmb M N).toEmbedding
      (fun _ _ _ _ h ↦ (finCastAddEmb M N).injective h)
  let sR : Finset (Fin N) :=
    (s.1.filter fun x : Fin (M + N) ↦ M ≤ x.1).preimage (finNatAddEmb M N).toEmbedding
      (fun _ _ _ _ h ↦ (finNatAddEmb M N).injective h)
  have hLmap : sL.map (finCastAddEmb M N).toEmbedding =
      s.1.filter (fun x : Fin (M + N) ↦ x.1 < M) := by
    ext x; rw [Finset.mem_map, Finset.mem_filter]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact Finset.mem_filter.mp (Finset.mem_preimage.mp ha)
    · rintro ⟨hx, hlt⟩
      refine ⟨⟨x.1, hlt⟩, Finset.mem_preimage.mpr (Finset.mem_filter.mpr ⟨?_, ?_⟩), Fin.ext rfl⟩
      · exact hx
      · exact hlt
  have hRmap : sR.map (finNatAddEmb M N).toEmbedding =
      s.1.filter (fun x : Fin (M + N) ↦ M ≤ x.1) := by
    ext x; rw [Finset.mem_map, Finset.mem_filter]
    constructor
    · rintro ⟨b, hb, rfl⟩
      exact Finset.mem_filter.mp (Finset.mem_preimage.mp hb)
    · rintro ⟨hx, hge⟩
      have hEq : (finNatAddEmb M N).toEmbedding ⟨x.1 - M, by omega⟩ = x :=
        Fin.ext (by change M + (x.1 - M) = x.1; omega)
      refine ⟨⟨x.1 - M, by omega⟩, Finset.mem_preimage.mpr (Finset.mem_filter.mpr ⟨?_, ?_⟩), hEq⟩
      · rwa [hEq]
      · rw [hEq]; exact hge
  have hunion : sL.map (finCastAddEmb M N).toEmbedding ∪
      sR.map (finNatAddEmb M N).toEmbedding = s.1 := by
    rw [hLmap, hRmap]; ext x; simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (h | h) <;> exact h.1
    · intro hx; by_cases hlt : x.1 < M
      · exact Or.inl ⟨hx, hlt⟩
      · exact Or.inr ⟨hx, by omega⟩
  have hcardSum : sL.card + sR.card = k := by
    have h := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint (disjoint_castAdd_natAdd sL sR), Finset.card_map,
      Finset.card_map, s.2] at h
    exact h
  let j := sL.card
  have hj : j ≤ k := by omega
  have hRcard : sR.card = k - j := by omega
  let J₀ := finProdFinEquiv (kSubsetEquiv j M ⟨sL, rfl⟩, kSubsetEquiv (k - j) N ⟨sR, hRcard⟩)
  refine ⟨j, hj, J₀, ?_⟩
  have hsub : splitSubsetPair M N k j hj J₀ = s := by
    apply Subtype.ext
    simpa only [splitSubsetPair, J₀, Equiv.symm_apply_apply] using hunion
  rw [hsub, Equiv.apply_symm_apply]

private def extSplitCoordFun (M N k : ℕ) :
    (m : ℕ) → m ≤ k + 1 → Fin (extSplitAmb M N k m) → Fin ((M + N).choose k)
  | 0, _, x => Fin.elim0 x
  | m + 1, hm, x =>
      Fin.addCases (fun J ↦ kSubsetEquiv k (M + N) (splitSubsetPair M N k m (by omega) J))
        (extSplitCoordFun M N k m (by omega)) x

private lemma extSplitCoordFun_castAdd {M N k m : ℕ} (hm : m + 1 ≤ k + 1)
    (J : Fin (M.choose m * N.choose (k - m))) :
    extSplitCoordFun M N k (m + 1) hm (Fin.castAdd (extSplitAmb M N k m) J) =
      kSubsetEquiv k (M + N) (splitSubsetPair M N k m (by omega) J) := by
  change Fin.addCases (motive := fun _ ↦ Fin ((M + N).choose k)) _ _ (Fin.castAdd _ J) = _
  exact Fin.addCases_left J

private lemma extSplitCoordFun_natAdd {M N k m : ℕ} (hm : m + 1 ≤ k + 1)
    (y : Fin (extSplitAmb M N k m)) :
    extSplitCoordFun M N k (m + 1) hm (Fin.natAdd (M.choose m * N.choose (k - m)) y) =
      extSplitCoordFun M N k m (by omega) y := by
  change Fin.addCases (motive := fun _ ↦ Fin ((M + N).choose k)) _ _ (Fin.natAdd _ y) = _
  exact Fin.addCases_right y

private lemma extSplitCoordFun_filter_lt {M N k m : ℕ} (hm : m ≤ k + 1)
    (y : Fin (extSplitAmb M N k m)) :
    (((kSubsetEquiv k (M + N)).symm (extSplitCoordFun M N k m hm y)).1.filter
      fun x : Fin (M + N) ↦ x.1 < M).card < m := by
  induction m with
  | zero => exact Fin.elim0 y
  | succ m ih =>
    refine Fin.addCases (fun J ↦ ?_) (fun y' ↦ ?_) y
    · rw [extSplitCoordFun_castAdd, Equiv.symm_apply_apply, splitSubsetPair_filter_left]; omega
    · rw [extSplitCoordFun_natAdd]; exact Nat.lt_succ_of_lt (ih (by omega) y')

private lemma extSplitCoordFun_injective {M N k m : ℕ} (hm : m ≤ k + 1) :
    Function.Injective (extSplitCoordFun M N k m hm) := by
  induction m with
  | zero => intro x; exact Fin.elim0 x
  | succ m ih =>
    intro x y hxy
    refine Fin.addCases (fun J₁ ↦ Fin.addCases (fun J₂ ↦ ?_) (fun y₂ ↦ ?_) y)
      (fun y₁ ↦ Fin.addCases (fun J₂ ↦ ?_) (fun y₂ ↦ ?_) y) x hxy
    · rw [extSplitCoordFun_castAdd, extSplitCoordFun_castAdd]; intro h
      exact congrArg (Fin.castAdd _)
        (splitSubsetPair_inj (by omega) ((kSubsetEquiv k (M + N)).injective h))
    · rw [extSplitCoordFun_castAdd, extSplitCoordFun_natAdd]; intro h
      have h1 := congrArg (fun z ↦ (((kSubsetEquiv k (M + N)).symm z).1.filter
        fun w : Fin (M + N) ↦ w.1 < M).card) h
      rw [Equiv.symm_apply_apply, splitSubsetPair_filter_left] at h1
      have := extSplitCoordFun_filter_lt (M := M) (N := N) (k := k) (by omega) y₂; omega
    · rw [extSplitCoordFun_natAdd, extSplitCoordFun_castAdd]; intro h
      have h1 := congrArg (fun z ↦ (((kSubsetEquiv k (M + N)).symm z).1.filter
        fun w : Fin (M + N) ↦ w.1 < M).card) h.symm
      rw [Equiv.symm_apply_apply, splitSubsetPair_filter_left] at h1
      have := extSplitCoordFun_filter_lt (M := M) (N := N) (k := k) (by omega) y₁; omega
    · rw [extSplitCoordFun_natAdd, extSplitCoordFun_natAdd]; intro h
      exact congrArg (Fin.natAdd _) (ih (by omega) h)

private def extSplitCoordEmb (M N k m : ℕ) (hm : m ≤ k + 1) :
    Fin (extSplitAmb M N k m) ↪ Fin ((M + N).choose k) :=
  ⟨extSplitCoordFun M N k m hm, extSplitCoordFun_injective hm⟩

private lemma splitSubsetPair_orderEmb_left {M N k i : ℕ} (hi : i ≤ k)
    (J₀ : Fin (M.choose i * N.choose (k - i))) (a : Fin i) :
    (splitSubsetPair M N k i hi J₀).1.orderEmbOfFin (splitSubsetPair M N k i hi J₀).2
        ⟨a.1, by omega⟩ =
      Fin.castAdd N (((kSubsetEquiv i M).symm (finProdFinEquiv.symm J₀).1).1.orderEmbOfFin
        ((kSubsetEquiv i M).symm (finProdFinEquiv.symm J₀).1).2 a) :=
  (orderEmbOfFin_union_castAdd_natAdd (Nat.add_sub_of_le hi)
    ((kSubsetEquiv i M).symm (finProdFinEquiv.symm J₀).1).1
    ((kSubsetEquiv i M).symm (finProdFinEquiv.symm J₀).1).2
    ((kSubsetEquiv (k - i) N).symm (finProdFinEquiv.symm J₀).2).1
    ((kSubsetEquiv (k - i) N).symm (finProdFinEquiv.symm J₀).2).2
    (splitSubsetPair M N k i hi J₀).2).1 a

private lemma splitSubsetPair_orderEmb_right {M N k i : ℕ} (hi : i ≤ k)
    (J₀ : Fin (M.choose i * N.choose (k - i))) (b : Fin (k - i)) :
    (splitSubsetPair M N k i hi J₀).1.orderEmbOfFin (splitSubsetPair M N k i hi J₀).2
        ⟨i + b.1, by omega⟩ =
      Fin.natAdd M (((kSubsetEquiv (k - i) N).symm (finProdFinEquiv.symm J₀).2).1.orderEmbOfFin
        ((kSubsetEquiv (k - i) N).symm (finProdFinEquiv.symm J₀).2).2 b) :=
  (orderEmbOfFin_union_castAdd_natAdd (Nat.add_sub_of_le hi)
    ((kSubsetEquiv i M).symm (finProdFinEquiv.symm J₀).1).1
    ((kSubsetEquiv i M).symm (finProdFinEquiv.symm J₀).1).2
    ((kSubsetEquiv (k - i) N).symm (finProdFinEquiv.symm J₀).2).1
    ((kSubsetEquiv (k - i) N).symm (finProdFinEquiv.symm J₀).2).2
    (splitSubsetPair M N k i hi J₀).2).2 b

private lemma extFrame_blockSumFrame_split {a M b N k i j : ℕ} (hi : i ≤ k) (hj : j ≤ k)
    (u : finiteOrthonormalFrame ℂ a M) (v : finiteOrthonormalFrame ℂ b N)
    (I₀ : Fin (a.choose i * b.choose (k - i))) (J₀ : Fin (M.choose j * N.choose (k - j))) :
    (extFrame k (blockSumFrame u v)).1
        (kSubsetEquiv k (a + b) (splitSubsetPair a b k i hi I₀))
        (kSubsetEquiv k (M + N) (splitSubsetPair M N k j hj J₀)) =
      if h : i = j then
        (kronFrame (extFrame i u) (extFrame (k - i) v)).1 I₀ (cast (by subst h; rfl) J₀)
      else 0 := by
  simp only [extFrame_apply, compoundMatrix_apply, Equiv.symm_apply_apply]
  have hUR (r c : Fin k) (hr : r.1 < i) (hc : j ≤ c.1) :
      (Matrix.of (blockSumFrame u v).1).submatrix
          ((splitSubsetPair a b k i hi I₀).1.orderEmbOfFin (splitSubsetPair a b k i hi I₀).2)
          ((splitSubsetPair M N k j hj J₀).1.orderEmbOfFin (splitSubsetPair M N k j hj J₀).2)
          r c = 0 := by
    simp only [Matrix.submatrix_apply, Matrix.of_apply]
    have hrEq : r = ⟨(⟨r.1, hr⟩ : Fin i).1, by omega⟩ := Fin.ext rfl
    have hcEq : c = ⟨j + (⟨c.1 - j, by omega⟩ : Fin (k - j)).1, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hrEq, hcEq, splitSubsetPair_orderEmb_left hi I₀, splitSubsetPair_orderEmb_right hj J₀]
    simp only [blockSumFrame, Fin.addCases_left]
    exact Function.ExtendByZero.linearMap_apply_of_notMem_range ℂ _ (by
      rintro ⟨x, hx⟩; have := congrArg Fin.val hx; simp at this; omega)
  have hLL (r c : Fin k) (hr : i ≤ r.1) (hc : c.1 < j) :
      (Matrix.of (blockSumFrame u v).1).submatrix
          ((splitSubsetPair a b k i hi I₀).1.orderEmbOfFin (splitSubsetPair a b k i hi I₀).2)
          ((splitSubsetPair M N k j hj J₀).1.orderEmbOfFin (splitSubsetPair M N k j hj J₀).2)
          r c = 0 := by
    simp only [Matrix.submatrix_apply, Matrix.of_apply]
    have hrEq : r = ⟨i + (⟨r.1 - i, by omega⟩ : Fin (k - i)).1, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    have hcEq : c = ⟨(⟨c.1, hc⟩ : Fin j).1, by omega⟩ := Fin.ext rfl
    rw [hrEq, hcEq, splitSubsetPair_orderEmb_right hi I₀, splitSubsetPair_orderEmb_left hj J₀]
    simp only [blockSumFrame, Fin.addCases_right]
    exact Function.ExtendByZero.linearMap_apply_of_notMem_range ℂ _ (by
      rintro ⟨x, hx⟩; have := congrArg Fin.val hx; simp at this; omega)
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceDIte, cast_eq, kronFrame_apply, kronVec_apply, extFrame_apply,
      compoundMatrix_apply]
    refine det_of_block_match hi _
      ((Matrix.of u.1).submatrix
        (((kSubsetEquiv i a).symm (finProdFinEquiv.symm I₀).1).1.orderEmbOfFin
          ((kSubsetEquiv i a).symm (finProdFinEquiv.symm I₀).1).2)
        (((kSubsetEquiv i M).symm (finProdFinEquiv.symm J₀).1).1.orderEmbOfFin
          ((kSubsetEquiv i M).symm (finProdFinEquiv.symm J₀).1).2))
      ((Matrix.of v.1).submatrix
        (((kSubsetEquiv (k - i) b).symm (finProdFinEquiv.symm I₀).2).1.orderEmbOfFin
          ((kSubsetEquiv (k - i) b).symm (finProdFinEquiv.symm I₀).2).2)
        (((kSubsetEquiv (k - i) N).symm (finProdFinEquiv.symm J₀).2).1.orderEmbOfFin
          ((kSubsetEquiv (k - i) N).symm (finProdFinEquiv.symm J₀).2).2))
      (fun r c ↦ ?_) (fun r c ↦ ?_) hUR hLL
    · simp only [Matrix.submatrix_apply, Matrix.of_apply, splitSubsetPair_orderEmb_left,
        blockSumFrame, Fin.addCases_left]
      exact Function.ExtendByZero.linearMap_apply_of_injective ℂ (Fin.castAdd_injective M N) _ _
    · simp only [Matrix.submatrix_apply, Matrix.of_apply, splitSubsetPair_orderEmb_right,
        blockSumFrame, Fin.addCases_right]
      exact Function.ExtendByZero.linearMap_apply_of_injective ℂ (Fin.natAdd_injective N M) _ _
  · simp only [hij, ↓reduceDIte]
    exact det_eq_zero_of_block_mismatch hi hj hij _ hUR hLL

/-- **Whitney Exterior-Power Direct Sum**:
`⨁_{i=0}^k (⋀^i V ⊗ ⋀^{k-i} W) ↪ ⋀^k(V ⊕ W)` as a `GrassmannEmbed`
(`\label{thm:sct-wes-whitney-ext}`). -/
theorem grassmannEmbed_extPower_blockSum (a M b N k : ℕ) :
    GrassmannEmbed
      (fun p : finiteGrassmannian ℂ a M × finiteGrassmannian ℂ b N ↦
        extSplitGrassmann k (k + 1) p.1 p.2)
      (fun p : finiteGrassmannian ℂ a M × finiteGrassmannian ℂ b N ↦
        extPowerGrassmann k (blockSum p.1 p.2)) := by
  let ι := extSplitCoordEmb M N k (k + 1) le_rfl
  refine ⟨ι, fun ⟨V, W⟩ ↦ ?_⟩
  obtain ⟨u, rfl⟩ := frameSpan_toFullRankFrame_surjective V
  obtain ⟨v, rfl⟩ := frameSpan_toFullRankFrame_surjective W
  dsimp only
  rw [← frameSpan_blockSumFrame, extPowerGrassmann_frameSpan, ← frameSpan_extSplitFrame,
    ← frameSpan_embedFrame ι, coe_frameSpan, coe_frameSpan, coe_toFullRankFrame,
    coe_toFullRankFrame]
  have hRow : ∀ (m : ℕ) (hm : m ≤ k + 1) (r : Fin (extSplitRank a b k m)),
      ∃ I : Fin ((a + b).choose k),
        (embedFrame (extSplitCoordEmb M N k m hm) (extSplitFrame k m u v)).1 r =
          (extFrame k (blockSumFrame u v)).1 I := by
    intro m hm
    induction m with
    | zero => intro r; exact Fin.elim0 r
    | succ m ih =>
      intro r
      refine Fin.addCases (fun I₀ ↦ ?_) (fun r' ↦ ?_) r
      · refine ⟨kSubsetEquiv k (a + b) (splitSubsetPair a b k m (by omega) I₀), funext fun J ↦ ?_⟩
        obtain ⟨j, hj, J₀, rfl⟩ := exists_splitSubsetPair M N k J
        rw [extFrame_blockSumFrame_split (by omega) hj u v I₀ J₀]
        by_cases hmj : m = j
        · subst hmj
          have hJeq : kSubsetEquiv k (M + N) (splitSubsetPair M N k m (by omega) J₀) =
              extSplitCoordEmb M N k (m + 1) hm (Fin.castAdd _ J₀) :=
            (extSplitCoordFun_castAdd hm J₀).symm
          rw [hJeq]
          have hex := extendByZero_apply_of_mem (extSplitCoordEmb M N k (m + 1) hm)
            ((extSplitFrame k (m + 1) u v).1 (Fin.castAdd (extSplitRank a b k m) I₀))
            (Fin.castAdd (extSplitAmb M N k m) J₀)
          refine hex.trans ?_
          simp only [extSplitFrame, blockSumFrame, Fin.addCases_left, ↓reduceDIte, cast_eq]
          exact Function.ExtendByZero.linearMap_apply_of_injective ℂ
            (Fin.castAdd_injective _ _) _ _
        · simp only [hmj, ↓reduceDIte, embedFrame]
          by_cases hmem : kSubsetEquiv k (M + N) (splitSubsetPair M N k j hj J₀) ∈
              range (extSplitCoordEmb M N k (m + 1) hm)
          · rcases hmem with ⟨y, hy⟩
            rw [← hy, extendByZero_apply_of_mem]
            refine Fin.addCases (fun J' ↦ ?_) (fun y' ↦ ?_) y hy
            · intro h
              have h1 := congrArg (fun z ↦ (((kSubsetEquiv k (M + N)).symm z).1.filter
                fun w : Fin (M + N) ↦ w.1 < M).card) h
              change (((kSubsetEquiv k (M + N)).symm
                (extSplitCoordFun M N k (m + 1) hm (Fin.castAdd _ J'))).1.filter _).card = _ at h1
              rw [extSplitCoordFun_castAdd, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
                splitSubsetPair_filter_left, splitSubsetPair_filter_left] at h1
              exact absurd h1 hmj
            · intro _
              simp only [extSplitFrame, blockSumFrame, Fin.addCases_left]
              exact Function.ExtendByZero.linearMap_apply_of_notMem_range ℂ _ (by
                rintro ⟨x, hx⟩; have := congrArg Fin.val hx; simp at this; omega)
          · exact Function.ExtendByZero.linearMap_apply_of_notMem_range ℂ _ hmem
      · obtain ⟨I, hI⟩ := ih (by omega) r'
        refine ⟨I, funext fun J ↦ ?_⟩
        rw [← hI]
        simp only [embedFrame]
        by_cases hmem : J ∈ range (extSplitCoordEmb M N k (m + 1) hm)
        · rcases hmem with ⟨y, rfl⟩
          rw [extendByZero_apply_of_mem]
          refine Fin.addCases (fun J' ↦ ?_) (fun y' ↦ ?_) y
          · simp only [extSplitFrame, blockSumFrame, Fin.addCases_right]
            rw [Function.ExtendByZero.linearMap_apply_of_notMem_range ℂ _ (by
              rintro ⟨x, hx⟩; have := congrArg Fin.val hx; simp at this; omega)]
            symm
            exact Function.ExtendByZero.linearMap_apply_of_notMem_range ℂ _ (by
              rintro ⟨z, hz⟩
              have h1 := congrArg (fun w ↦ (((kSubsetEquiv k (M + N)).symm w).1.filter
                fun c : Fin (M + N) ↦ c.1 < M).card) hz
              change (((kSubsetEquiv k (M + N)).symm
                  (extSplitCoordFun M N k m _ z)).1.filter _).card =
                (((kSubsetEquiv k (M + N)).symm
                  (extSplitCoordFun M N k (m + 1) hm (Fin.castAdd _ J'))).1.filter _).card at h1
              rw [extSplitCoordFun_castAdd, Equiv.symm_apply_apply,
                splitSubsetPair_filter_left] at h1
              have hlt := extSplitCoordFun_filter_lt (M := M) (N := N) (k := k) (by omega) z
              omega)
          · have hNat : extSplitCoordEmb M N k (m + 1) hm (Fin.natAdd _ y') =
                extSplitCoordEmb M N k m (by omega) y' := extSplitCoordFun_natAdd hm y'
            rw [hNat, extendByZero_apply_of_mem]
            simp only [extSplitFrame, blockSumFrame, Fin.addCases_right]
            exact Function.ExtendByZero.linearMap_apply_of_injective ℂ
              (Fin.natAdd_injective _ _) _ _
        · rw [Function.ExtendByZero.linearMap_apply_of_notMem_range ℂ _ hmem]
          symm
          exact Function.ExtendByZero.linearMap_apply_of_notMem_range ℂ _ (fun ⟨z, hz⟩ ↦ hmem
            ⟨Fin.natAdd _ z, (extSplitCoordFun_natAdd hm z).trans hz⟩)
  have hsub : Submodule.span ℂ (range (embedFrame ι (extSplitFrame k (k + 1) u v)).1) ≤
      Submodule.span ℂ (range (extFrame k (blockSumFrame u v)).1) := by
    rw [Submodule.span_le]
    rintro _ ⟨r, rfl⟩
    obtain ⟨I, hI⟩ := hRow (k + 1) le_rfl r
    rw [hI]; exact Submodule.subset_span ⟨I, rfl⟩
  refine (Submodule.eq_of_le_of_finrank_eq hsub ?_).symm
  have h1 := (frameSpan (embedFrame ι (extSplitFrame k (k + 1) u v)).toFullRankFrame).2
  have h2 := (frameSpan (extFrame k (blockSumFrame u v)).toFullRankFrame).2
  rw [coe_frameSpan, coe_toFullRankFrame] at h1 h2
  rw [h1, h2, extSplitRank_full]

end WhitneyExteriorSum

/-! ### 2. Ground Witnesses and Sharpness -/

section GroundAndSharpness

/-- Ground witnesses and sharpness for `WhitneyExtSum`:
1. `extSplitRank 2 3 2 3 = 10 = (2 + 3).choose 2`;
2. `grassmannEmbed_extPower_blockSum 1 2 1 2 1` holds (`⋀¹(V ⊕ W) ≃ V ⊕ W`)
(`\label{prop:sct-wes-ground}`). -/
theorem ground_and_sharpness_whitneyExtSum :
    extSplitRank 2 3 2 3 = 10 ∧
      extSplitAmb 2 2 1 2 = 4 ∧
      GrassmannEmbed
        (fun p : finiteGrassmannian ℂ 1 2 × finiteGrassmannian ℂ 1 2 ↦
          extSplitGrassmann 1 2 p.1 p.2)
        (fun p : finiteGrassmannian ℂ 1 2 × finiteGrassmannian ℂ 1 2 ↦
          extPowerGrassmann 1 (blockSum p.1 p.2)) :=
  ⟨by decide, by decide, grassmannEmbed_extPower_blockSum 1 2 1 2 1⟩

end GroundAndSharpness

end PaperLib.NumberTheory.Iwasawa.SouleChernTower.WhitneyExtSum
