/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.AdamsPolyBundle
public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.GrassmannIsoHomotopy

import all PaperLib.NumberTheory.Iwasawa.SouleChernTower.AdamsPolyBundle
import all PaperLib.NumberTheory.Iwasawa.SouleChernTower.ComplexBottSpace
import all PaperLib.NumberTheory.Iwasawa.SouleChernTower.GrassmannIsoHomotopy
import all PaperLib.NumberTheory.Iwasawa.SouleChernTower.GrassmannLineChern
import Mathlib.Tactic.Ring

/-!
# Coordinate-Embedding Calculus for Direct Sum, Tensor, and Exterior Grassmannian Operations

Establishes the coordinate-bijection (`GrassmannEquiv`) and coordinate-embedding (`GrassmannEmbed`)
rigidity calculus on finite complex Grassmannians:

1. Commutativity, associativity, and functoriality of `blockSum` and `tensorGrassmann`, together
   with distributivity `A ⊗ (B ⊕ C) ≃ (A ⊗ B) ⊕ (A ⊗ C)` and unit laws `1 ⊗ A ≃ A`.
2. Identification `⋀¹ V ≃ V`, stabilization `V ⊕ ℂ ↪ buStep n V`, and Pascal's exterior-power
   stabilization `⋀^{m+1} V ⊕ ⋀^m V ↪ ⋀^{m+1}(buStep n V)` via compound-matrix minor expansion.
-/

public noncomputable section

open Matrix Module Set Topology TauCeti
open TauCeti.finiteGrassmannian TauCeti.finiteOrthonormalFrame
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.AdamsPolyBundle
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.ComplexBottSpace
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.GrassmannIsoHomotopy
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.GrassmannLineChern
open scoped BigOperators InnerProductSpace

namespace PaperLib.NumberTheory.Iwasawa.SouleChernTower.GrassmannTensorEmbed

/-! ### 1. Coordinate-Bijection and Exterior-Power Stabilization Calculus -/

section TensorExteriorEmbed

/-- Bidirectional coordinate bijection between Grassmannian-valued maps
(`\label{def:sct-gte-equiv}`). -/
def GrassmannEquiv {X : Type*} {r₁ N₁ r₂ N₂ : ℕ}
    (f : X → finiteGrassmannian ℂ r₁ N₁) (g : X → finiteGrassmannian ℂ r₂ N₂) : Prop :=
  ∃ e : Fin N₁ ≃ Fin N₂,
    ∀ x : X, (g x).1 = (f x).1.map (Function.ExtendByZero.linearMap ℂ ℂ e.toEmbedding)

theorem GrassmannEquiv.toEmbed {X : Type*} {r₁ N₁ r₂ N₂ : ℕ}
    {f : X → finiteGrassmannian ℂ r₁ N₁} {g : X → finiteGrassmannian ℂ r₂ N₂}
    (h : GrassmannEquiv f g) : GrassmannEmbed f g :=
  let ⟨e, he⟩ := h; ⟨e.toEmbedding, he⟩

theorem GrassmannEquiv.refl {X : Type*} {r N : ℕ} (f : X → finiteGrassmannian ℂ r N) :
    GrassmannEquiv f f :=
  ⟨Equiv.refl _, fun x ↦ by
    rw [show Function.ExtendByZero.linearMap ℂ ℂ (Equiv.refl (Fin N)).toEmbedding = LinearMap.id
      from LinearMap.ext fun v ↦ funext fun i ↦
        Function.ExtendByZero.linearMap_apply_of_injective ℂ Function.injective_id v i,
      Submodule.map_id]⟩

private lemma extendByZero_equiv_apply {N₁ N₂ : ℕ} (e : Fin N₁ ≃ Fin N₂) (v : Fin N₁ → ℂ)
    (j : Fin N₂) :
    Function.ExtendByZero.linearMap ℂ ℂ e.toEmbedding v j = v (e.symm j) := by
  have hj : j = e.toEmbedding (e.symm j) := (e.apply_symm_apply j).symm
  conv_lhs => rw [hj]
  exact Function.ExtendByZero.linearMap_apply_of_injective ℂ e.toEmbedding.injective v (e.symm j)

theorem GrassmannEquiv.symm {X : Type*} {r₁ N₁ r₂ N₂ : ℕ}
    {f : X → finiteGrassmannian ℂ r₁ N₁} {g : X → finiteGrassmannian ℂ r₂ N₂}
    (h : GrassmannEquiv f g) : GrassmannEquiv g f := by
  obtain ⟨e, he⟩ := h
  refine ⟨e.symm, fun x ↦ ?_⟩
  rw [he x, ← Submodule.map_comp]
  have hid : (Function.ExtendByZero.linearMap ℂ ℂ e.symm.toEmbedding).comp
      (Function.ExtendByZero.linearMap ℂ ℂ e.toEmbedding) = LinearMap.id :=
    LinearMap.ext fun v ↦ funext fun i ↦ by
      change Function.ExtendByZero.linearMap ℂ ℂ e.symm.toEmbedding
        (Function.ExtendByZero.linearMap ℂ ℂ e.toEmbedding v) i = v i
      rw [extendByZero_equiv_apply, extendByZero_equiv_apply, Equiv.symm_symm,
        Equiv.symm_apply_apply]
  rw [hid, Submodule.map_id]

theorem GrassmannEquiv.trans {X : Type*} {r₁ N₁ r₂ N₂ r₃ N₃ : ℕ}
    {f : X → finiteGrassmannian ℂ r₁ N₁} {g : X → finiteGrassmannian ℂ r₂ N₂}
    {h : X → finiteGrassmannian ℂ r₃ N₃}
    (h1 : GrassmannEquiv f g) (h2 : GrassmannEquiv g h) : GrassmannEquiv f h := by
  obtain ⟨e₁, he₁⟩ := h1
  obtain ⟨e₂, he₂⟩ := h2
  refine ⟨e₁.trans e₂, fun x ↦ ?_⟩
  rw [he₂ x, he₁ x, ← Submodule.map_comp]
  congr 1
  exact LinearMap.ext fun v ↦ funext fun k ↦ by
    change Function.ExtendByZero.linearMap ℂ ℂ e₂.toEmbedding
      (Function.ExtendByZero.linearMap ℂ ℂ e₁.toEmbedding v) k = _
    rw [extendByZero_equiv_apply, extendByZero_equiv_apply, extendByZero_equiv_apply]; rfl

private lemma extendByZero_apply_of_mem {N₁ N₂ : ℕ} (ι : Fin N₁ ↪ Fin N₂) (v : Fin N₁ → ℂ)
    (i : Fin N₁) :
    Function.ExtendByZero.linearMap ℂ ℂ ι v (ι i) = v i :=
  Function.ExtendByZero.linearMap_apply_of_injective ℂ ι.injective v i

theorem GrassmannEmbed.blockSum {X : Type*} {a₁ M₁ a₂ M₂ b₁ N₁ b₂ N₂ : ℕ}
    {f₁ : X → finiteGrassmannian ℂ a₁ M₁} {g₁ : X → finiteGrassmannian ℂ b₁ N₁}
    {f₂ : X → finiteGrassmannian ℂ a₂ M₂} {g₂ : X → finiteGrassmannian ℂ b₂ N₂}
    (h1 : GrassmannEmbed f₁ g₁) (h2 : GrassmannEmbed f₂ g₂) :
    GrassmannEmbed (fun x ↦ blockSum (f₁ x) (f₂ x)) (fun x ↦ blockSum (g₁ x) (g₂ x)) := by
  obtain ⟨ι₁, hι₁⟩ := h1
  obtain ⟨ι₂, hι₂⟩ := h2
  let ι : Fin (M₁ + M₂) ↪ Fin (N₁ + N₂) :=
    ⟨Fin.addCases (fun i ↦ Fin.castAdd N₂ (ι₁ i)) (fun j ↦ Fin.natAdd N₁ (ι₂ j)), by
      intro a b hab
      refine Fin.addCases (fun i₁ ↦ Fin.addCases (fun i₂ ↦ ?_) (fun j₂ ↦ ?_) b)
        (fun j₁ ↦ Fin.addCases (fun i₂ ↦ ?_) (fun j₂ ↦ ?_) b) a hab
      · simp only [Fin.addCases_left]; intro h
        exact congrArg (Fin.castAdd M₂) (ι₁.injective (Fin.castAdd_injective N₁ N₂ h))
      · simp only [Fin.addCases_left, Fin.addCases_right]; intro h
        have hv := congrArg Fin.val h; simp at hv; omega
      · simp only [Fin.addCases_left, Fin.addCases_right]; intro h
        have hv := congrArg Fin.val h; simp at hv; omega
      · simp only [Fin.addCases_right]; intro h
        exact congrArg (Fin.natAdd M₁) (ι₂.injective (Fin.natAdd_injective N₂ N₁ h))⟩
  have hιL (i : Fin M₁) : ι (Fin.castAdd M₂ i) = Fin.castAdd N₂ (ι₁ i) := by
    change Fin.addCases (motive := fun _ ↦ Fin (N₁ + N₂))
      (fun i ↦ Fin.castAdd N₂ (ι₁ i)) (fun j ↦ Fin.natAdd N₁ (ι₂ j)) (Fin.castAdd M₂ i) = _
    exact Fin.addCases_left i
  have hιR (j : Fin M₂) : ι (Fin.natAdd M₁ j) = Fin.natAdd N₁ (ι₂ j) := by
    change Fin.addCases (motive := fun _ ↦ Fin (N₁ + N₂))
      (fun i ↦ Fin.castAdd N₂ (ι₁ i)) (fun j ↦ Fin.natAdd N₁ (ι₂ j)) (Fin.natAdd M₁ j) = _
    exact Fin.addCases_right j
  have hMap (w : Fin (M₁ + M₂) → ℂ) :
      (fun i ↦ Function.ExtendByZero.linearMap ℂ ℂ ι w (Fin.castAdd N₂ i)) =
        Function.ExtendByZero.linearMap ℂ ℂ ι₁ (fun i ↦ w (Fin.castAdd M₂ i)) ∧
      (fun j ↦ Function.ExtendByZero.linearMap ℂ ℂ ι w (Fin.natAdd N₁ j)) =
        Function.ExtendByZero.linearMap ℂ ℂ ι₂ (fun j ↦ w (Fin.natAdd M₁ j)) := by
    constructor <;> funext k
    · by_cases hk : k ∈ range ι₁
      · rcases hk with ⟨i, rfl⟩
        rw [← hιL i, extendByZero_apply_of_mem, extendByZero_apply_of_mem]
      · have hnot : Fin.castAdd N₂ k ∉ range ι := by
          rintro ⟨u, hu⟩
          refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) u hu
          · rw [hιL]; intro h; exact hk ⟨i, Fin.castAdd_injective N₁ N₂ h⟩
          · rw [hιR]; intro h; have := congrArg Fin.val h; simp at this; omega
        rw [Function.ExtendByZero.linearMap_apply_of_notMem_range ℂ _ hnot,
          Function.ExtendByZero.linearMap_apply_of_notMem_range ℂ _ hk]
    · by_cases hk : k ∈ range ι₂
      · rcases hk with ⟨j, rfl⟩
        rw [← hιR j, extendByZero_apply_of_mem, extendByZero_apply_of_mem]
      · have hnot : Fin.natAdd N₁ k ∉ range ι := by
          rintro ⟨u, hu⟩
          refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) u hu
          · rw [hιL]; intro h; have := congrArg Fin.val h; simp at this; omega
          · rw [hιR]; intro h; exact hk ⟨j, Fin.natAdd_injective N₂ N₁ h⟩
        rw [Function.ExtendByZero.linearMap_apply_of_notMem_range ℂ _ hnot,
          Function.ExtendByZero.linearMap_apply_of_notMem_range ℂ _ hk]
  refine ⟨ι, fun x ↦ Submodule.ext fun v ↦ ?_⟩
  rw [mem_blockSum, hι₁ x, hι₂ x, Submodule.mem_map, Submodule.mem_map, Submodule.mem_map]
  constructor
  · rintro ⟨⟨w₁, hw₁, hw₁Eq⟩, ⟨w₂, hw₂, hw₂Eq⟩⟩
    refine ⟨Fin.addCases w₁ w₂, (mem_blockSum _ _ _).mpr ⟨by simpa, by simpa⟩, funext fun k ↦ ?_⟩
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
    · have h1' := congrFun (hMap (Fin.addCases w₁ w₂)).1 i
      have harg : (fun r ↦ Fin.addCases w₁ w₂ (Fin.castAdd M₂ r)) = w₁ :=
        funext fun r ↦ Fin.addCases_left r
      rw [harg] at h1'
      exact h1'.trans (congrFun hw₁Eq i)
    · have h2' := congrFun (hMap (Fin.addCases w₁ w₂)).2 j
      have harg : (fun r ↦ Fin.addCases w₁ w₂ (Fin.natAdd M₁ r)) = w₂ :=
        funext fun r ↦ Fin.addCases_right r
      rw [harg] at h2'
      exact h2'.trans (congrFun hw₂Eq j)
  · rintro ⟨w, hw, rfl⟩
    rw [mem_blockSum] at hw
    exact ⟨⟨_, hw.1, (hMap w).1.symm⟩, ⟨_, hw.2, (hMap w).2.symm⟩⟩

theorem GrassmannEquiv.blockSum {X : Type*} {a₁ M₁ a₂ M₂ b₁ N₁ b₂ N₂ : ℕ}
    {f₁ : X → finiteGrassmannian ℂ a₁ M₁} {g₁ : X → finiteGrassmannian ℂ b₁ N₁}
    {f₂ : X → finiteGrassmannian ℂ a₂ M₂} {g₂ : X → finiteGrassmannian ℂ b₂ N₂}
    (h1 : GrassmannEquiv f₁ g₁) (h2 : GrassmannEquiv f₂ g₂) :
    GrassmannEquiv (fun x ↦ blockSum (f₁ x) (f₂ x)) (fun x ↦ blockSum (g₁ x) (g₂ x)) := by
  obtain ⟨e₁, he₁⟩ := h1
  obtain ⟨e₂, he₂⟩ := h2
  let e : Fin (M₁ + M₂) ≃ Fin (N₁ + N₂) :=
    finSumFinEquiv.symm.trans ((Equiv.sumCongr e₁ e₂).trans finSumFinEquiv)
  refine ⟨e, fun x ↦ Submodule.ext fun v ↦ ?_⟩
  rw [mem_blockSum, he₁ x, he₂ x, Submodule.mem_map, Submodule.mem_map, Submodule.mem_map]
  constructor
  · rintro ⟨⟨w₁, hw₁, hw₁Eq⟩, ⟨w₂, hw₂, hw₂Eq⟩⟩
    refine ⟨Fin.addCases w₁ w₂, (mem_blockSum _ _ _).mpr ⟨by simpa, by simpa⟩, funext fun k ↦ ?_⟩
    rw [extendByZero_equiv_apply]
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
    · have := congrFun hw₁Eq i
      rw [extendByZero_equiv_apply] at this
      simpa [e] using this
    · have := congrFun hw₂Eq j
      rw [extendByZero_equiv_apply] at this
      simpa [e] using this
  · rintro ⟨w, hw, rfl⟩
    rw [mem_blockSum] at hw
    refine ⟨⟨_, hw.1, funext fun i ↦ ?_⟩, ⟨_, hw.2, funext fun j ↦ ?_⟩⟩
    · rw [extendByZero_equiv_apply, extendByZero_equiv_apply]; simp [e]
    · rw [extendByZero_equiv_apply, extendByZero_equiv_apply]; simp [e]

theorem grassmannEquiv_blockSum_comm {X : Type*} {a M b N : ℕ}
    (f : X → finiteGrassmannian ℂ a M) (g : X → finiteGrassmannian ℂ b N) :
    GrassmannEquiv (fun x ↦ blockSum (f x) (g x)) (fun x ↦ blockSum (g x) (f x)) := by
  let e : Fin (M + N) ≃ Fin (N + M) :=
    finSumFinEquiv.symm.trans ((Equiv.sumComm _ _).trans finSumFinEquiv)
  refine ⟨e, fun x ↦ Submodule.ext fun v ↦ ?_⟩
  rw [mem_blockSum, Submodule.mem_map]
  constructor
  · rintro ⟨hv1, hv2⟩
    refine ⟨fun k ↦ v (e k), (mem_blockSum _ _ _).mpr ⟨?_, ?_⟩, funext fun k ↦ ?_⟩
    · convert hv2 using 1; ext i; simp [e]
    · convert hv1 using 1; ext j; simp [e]
    · rw [extendByZero_equiv_apply, Equiv.apply_symm_apply]
  · rintro ⟨w, hw, rfl⟩
    rw [mem_blockSum] at hw
    refine ⟨?_, ?_⟩
    · convert hw.2 using 1; ext j; rw [extendByZero_equiv_apply]; simp [e]
    · convert hw.1 using 1; ext i; rw [extendByZero_equiv_apply]; simp [e]

theorem grassmannEquiv_blockSum_assoc {X : Type*} {a M b N c P : ℕ}
    (f : X → finiteGrassmannian ℂ a M) (g : X → finiteGrassmannian ℂ b N)
    (h : X → finiteGrassmannian ℂ c P) :
    GrassmannEquiv (fun x ↦ blockSum (blockSum (f x) (g x)) (h x))
      (fun x ↦ blockSum (f x) (blockSum (g x) (h x))) := by
  let e : Fin ((M + N) + P) ≃ Fin (M + (N + P)) :=
    (finSumFinEquiv.symm.trans (Equiv.sumCongr finSumFinEquiv.symm (Equiv.refl _))).trans
      ((Equiv.sumAssoc _ _ _).trans
        ((Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans finSumFinEquiv))
  refine ⟨e, fun x ↦ Submodule.ext fun v ↦ ?_⟩
  rw [mem_blockSum, mem_blockSum, Submodule.mem_map]
  constructor
  · rintro ⟨hv1, hv2, hv3⟩
    refine ⟨fun k ↦ v (e k), ?_, funext fun k ↦ ?_⟩
    · rw [mem_blockSum, mem_blockSum]
      exact ⟨⟨by convert hv1 using 1; ext i; simp [e],
        by convert hv2 using 1; ext j; simp [e]⟩,
        by convert hv3 using 1; ext k; simp [e]⟩
    · rw [extendByZero_equiv_apply, Equiv.apply_symm_apply]
  · rintro ⟨w, hw, rfl⟩
    rw [mem_blockSum, mem_blockSum] at hw
    refine ⟨by convert hw.1.1 using 1; ext i; rw [extendByZero_equiv_apply]; simp [e],
      by convert hw.1.2 using 1; ext j; rw [extendByZero_equiv_apply]; simp [e],
      by convert hw.2 using 1; ext k; rw [extendByZero_equiv_apply]; simp [e]⟩

theorem grassmannEquiv_blockSum_zero_right {X : Type*} {a M : ℕ}
    (f : X → finiteGrassmannian ℂ a M) (z : X → finiteGrassmannian ℂ 0 0) :
    GrassmannEquiv f (fun x ↦ blockSum (f x) (z x)) := by
  let e : Fin M ≃ Fin (M + 0) := finCongr (Nat.add_zero M).symm
  refine ⟨e, fun x ↦ Submodule.ext fun v ↦ ?_⟩
  rw [mem_blockSum, Submodule.mem_map]
  constructor
  · rintro ⟨hv1, _⟩
    refine ⟨fun i ↦ v (e i), by convert hv1 using 1; ext i; simp [e], funext fun k ↦ ?_⟩
    rw [extendByZero_equiv_apply, Equiv.apply_symm_apply]
  · rintro ⟨w, hw, rfl⟩
    refine ⟨by convert hw using 1; ext i; rw [extendByZero_equiv_apply]; simp [e], ?_⟩
    have h0 : (fun j : Fin 0 ↦ Function.ExtendByZero.linearMap ℂ ℂ e.toEmbedding w
        (Fin.natAdd M j)) = 0 := funext fun j ↦ Fin.elim0 j
    rw [h0]; exact Submodule.zero_mem _

/-- Orthonormal frame obtained by coordinate embedding `ι : Fin N₁ ↪ Fin N₂`. -/
private def embedFrame {r N₁ N₂ : ℕ} (ι : Fin N₁ ↪ Fin N₂)
    (f : finiteOrthonormalFrame ℂ r N₁) : finiteOrthonormalFrame ℂ r N₂ :=
  ⟨fun i ↦ Function.ExtendByZero.linearMap ℂ ℂ ι (f.1 i), by
    rw [orthonormal_iff_ite]; intro i j
    have horth := orthonormal_iff_ite.mp f.2 i j
    rw [PiLp.inner_apply] at horth ⊢
    rw [← horth]
    change ∑ k : Fin N₂, ⟪Function.ExtendByZero.linearMap ℂ ℂ ι (f.1 i) k,
        Function.ExtendByZero.linearMap ℂ ℂ ι (f.1 j) k⟫_ℂ =
      ∑ a : Fin N₁, ⟪f.1 i a, f.1 j a⟫_ℂ
    have hsum : ∑ k : Fin N₂, ⟪Function.ExtendByZero.linearMap ℂ ℂ ι (f.1 i) k,
          Function.ExtendByZero.linearMap ℂ ℂ ι (f.1 j) k⟫_ℂ =
        ∑ k ∈ Finset.univ.map ι, ⟪Function.ExtendByZero.linearMap ℂ ℂ ι (f.1 i) k,
          Function.ExtendByZero.linearMap ℂ ℂ ι (f.1 j) k⟫_ℂ := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ ?_
      have hnot : k ∉ range ι := fun ⟨a, ha⟩ ↦ hk (Finset.mem_map.mpr ⟨a, Finset.mem_univ a, ha⟩)
      simp [Function.ExtendByZero.linearMap_apply_of_notMem_range ℂ _ hnot]
    rw [hsum, Finset.sum_map]
    refine Finset.sum_congr rfl fun a _ ↦ by
      simp only [extendByZero_apply_of_mem]⟩

private lemma frameSpan_embedFrame {r N₁ N₂ : ℕ} (ι : Fin N₁ ↪ Fin N₂)
    (f : finiteOrthonormalFrame ℂ r N₁) :
    (frameSpan (embedFrame ι f).toFullRankFrame).1 =
      (frameSpan f.toFullRankFrame).1.map (Function.ExtendByZero.linearMap ℂ ℂ ι) := by
  rw [coe_frameSpan, coe_frameSpan, coe_toFullRankFrame, coe_toFullRankFrame, Submodule.map_span]
  congr 1; ext v; simp [embedFrame]

/-- Block direct sum of two orthonormal frames. -/
private def blockSumFrame {a M b N : ℕ} (f : finiteOrthonormalFrame ℂ a M)
    (g : finiteOrthonormalFrame ℂ b N) : finiteOrthonormalFrame ℂ (a + b) (M + N) :=
  ⟨Fin.addCases
      (fun i ↦ Function.ExtendByZero.linearMap ℂ ℂ (Fin.castAdd N) (f.1 i))
      (fun j ↦ Function.ExtendByZero.linearMap ℂ ℂ (Fin.natAdd M) (g.1 j)), by
    rw [orthonormal_iff_ite]; intro p q
    have hL (u : Fin M → ℂ) (k : Fin (M + N)) :
        Function.ExtendByZero.linearMap ℂ ℂ (Fin.castAdd N) u k =
          Fin.addCases u (fun _ ↦ 0) k := by
      refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
      · simp only [Fin.addCases_left]
        exact Function.ExtendByZero.linearMap_apply_of_injective ℂ (Fin.castAdd_injective M N) u i
      · simp only [Fin.addCases_right]
        exact Function.ExtendByZero.linearMap_apply_of_notMem_range ℂ u (by
          rintro ⟨i, hi⟩; have := congrArg Fin.val hi; simp at this; omega)
    have hR (u : Fin N → ℂ) (k : Fin (M + N)) :
        Function.ExtendByZero.linearMap ℂ ℂ (Fin.natAdd M) u k =
          Fin.addCases (fun _ ↦ 0) u k := by
      refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
      · simp only [Fin.addCases_left]
        exact Function.ExtendByZero.linearMap_apply_of_notMem_range ℂ u (by
          rintro ⟨j, hj⟩; have := congrArg Fin.val hj; simp at this; omega)
      · simp only [Fin.addCases_right]
        exact Function.ExtendByZero.linearMap_apply_of_injective ℂ (Fin.natAdd_injective N M) u j
    refine Fin.addCases (fun i₁ ↦ Fin.addCases (fun i₂ ↦ ?_) (fun j₂ ↦ ?_) q)
      (fun j₁ ↦ Fin.addCases (fun i₂ ↦ ?_) (fun j₂ ↦ ?_) q) p
    · simp only [Fin.addCases_left, PiLp.inner_apply, Fin.sum_univ_add, hL, Fin.addCases_right,
        inner_zero_right, Finset.sum_const_zero, add_zero]
      have h := orthonormal_iff_ite.mp f.2 i₁ i₂
      rw [PiLp.inner_apply] at h
      simpa only [(Fin.castAdd_injective a b).eq_iff] using h
    · simp only [Fin.addCases_left, Fin.addCases_right, PiLp.inner_apply, Fin.sum_univ_add,
        hL, hR, inner_zero_right, inner_zero_left, Finset.sum_const_zero, add_zero]
      symm; refine ite_eq_right_iff.mpr fun h ↦ ?_
      have := congrArg Fin.val h; simp at this; omega
    · simp only [Fin.addCases_left, Fin.addCases_right, PiLp.inner_apply, Fin.sum_univ_add,
        hL, hR, inner_zero_right, inner_zero_left, Finset.sum_const_zero, add_zero]
      symm; refine ite_eq_right_iff.mpr fun h ↦ ?_
      have := congrArg Fin.val h; simp at this; omega
    · simp only [Fin.addCases_right, PiLp.inner_apply, Fin.sum_univ_add, hR, Fin.addCases_left,
        inner_zero_right, Finset.sum_const_zero, zero_add]
      have h := orthonormal_iff_ite.mp g.2 j₁ j₂
      rw [PiLp.inner_apply] at h
      simpa only [(Fin.natAdd_injective b a).eq_iff] using h⟩

private lemma frameSpan_blockSumFrame {a M b N : ℕ} (f : finiteOrthonormalFrame ℂ a M)
    (g : finiteOrthonormalFrame ℂ b N) :
    frameSpan (blockSumFrame f g).toFullRankFrame =
      blockSum (frameSpan f.toFullRankFrame) (frameSpan g.toFullRankFrame) := by
  refine Subtype.ext <| Submodule.eq_of_le_of_finrank_eq ?_
    ((frameSpan _).2.trans (blockSum _ _).2.symm)
  rw [coe_frameSpan, coe_toFullRankFrame, Submodule.span_le]
  rintro _ ⟨k, rfl⟩
  rw [SetLike.mem_coe, mem_blockSum]
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
  · simp only [blockSumFrame, Fin.addCases_left]
    refine ⟨?_, ?_⟩
    · have h1 : (fun r ↦ Function.ExtendByZero.linearMap ℂ ℂ (Fin.castAdd N)
          (f.1 i) (Fin.castAdd N r)) = f.1 i :=
        funext fun r ↦ Function.ExtendByZero.linearMap_apply_of_injective ℂ
          (Fin.castAdd_injective M N) (f.1 i) r
      rw [h1, coe_frameSpan, coe_toFullRankFrame]; exact Submodule.subset_span ⟨i, rfl⟩
    · have h2 : (fun r ↦ Function.ExtendByZero.linearMap ℂ ℂ (Fin.castAdd N)
          (f.1 i) (Fin.natAdd M r)) = 0 :=
        funext fun r ↦ Function.ExtendByZero.linearMap_apply_of_notMem_range ℂ _ (by
          rintro ⟨u, hu⟩; have := congrArg Fin.val hu; simp at this; omega)
      rw [h2]; exact Submodule.zero_mem _
  · simp only [blockSumFrame, Fin.addCases_right]
    refine ⟨?_, ?_⟩
    · have h1 : (fun r ↦ Function.ExtendByZero.linearMap ℂ ℂ (Fin.natAdd M)
          (g.1 j) (Fin.castAdd N r)) = 0 :=
        funext fun r ↦ Function.ExtendByZero.linearMap_apply_of_notMem_range ℂ _ (by
          rintro ⟨u, hu⟩; have := congrArg Fin.val hu; simp at this; omega)
      rw [h1]; exact Submodule.zero_mem _
    · have h2 : (fun r ↦ Function.ExtendByZero.linearMap ℂ ℂ (Fin.natAdd M)
          (g.1 j) (Fin.natAdd M r)) = g.1 j :=
        funext fun r ↦ Function.ExtendByZero.linearMap_apply_of_injective ℂ
          (Fin.natAdd_injective N M) (g.1 j) r
      rw [h2, coe_frameSpan, coe_toFullRankFrame]; exact Submodule.subset_span ⟨j, rfl⟩

theorem GrassmannEmbed.tensor {X : Type*} {a₁ M₁ a₂ M₂ b₁ N₁ b₂ N₂ : ℕ}
    {f₁ : X → finiteGrassmannian ℂ a₁ M₁} {g₁ : X → finiteGrassmannian ℂ b₁ N₁}
    {f₂ : X → finiteGrassmannian ℂ a₂ M₂} {g₂ : X → finiteGrassmannian ℂ b₂ N₂}
    (h1 : GrassmannEmbed f₁ g₁) (h2 : GrassmannEmbed f₂ g₂) :
    GrassmannEmbed (fun x ↦ tensorGrassmann (f₁ x) (f₂ x))
      (fun x ↦ tensorGrassmann (g₁ x) (g₂ x)) := by
  obtain ⟨ι₁, hι₁⟩ := h1
  obtain ⟨ι₂, hι₂⟩ := h2
  let ι : Fin (M₁ * M₂) ↪ Fin (N₁ * N₂) :=
    ⟨fun k ↦ finProdFinEquiv (ι₁ (finProdFinEquiv.symm k).1, ι₂ (finProdFinEquiv.symm k).2),
      fun a b hab ↦ by
        have h := finProdFinEquiv.injective hab
        exact finProdFinEquiv.symm.injective
          (Prod.ext (ι₁.injective (congrArg Prod.fst h)) (ι₂.injective (congrArg Prod.snd h)))⟩
  refine ⟨ι, fun x ↦ ?_⟩
  obtain ⟨u₁, hu₁⟩ := frameSpan_toFullRankFrame_surjective (f₁ x)
  obtain ⟨u₂, hu₂⟩ := frameSpan_toFullRankFrame_surjective (f₂ x)
  have hg₁ : (g₁ x).1 = (frameSpan (embedFrame ι₁ u₁).toFullRankFrame).1 := by
    rw [hι₁ x, ← hu₁, frameSpan_embedFrame]
  have hg₂ : (g₂ x).1 = (frameSpan (embedFrame ι₂ u₂).toFullRankFrame).1 := by
    rw [hι₂ x, ← hu₂, frameSpan_embedFrame]
  have hr₁ : a₁ = b₁ := by
    have := congrArg (fun S : Submodule ℂ (Fin N₁ → ℂ) ↦ finrank ℂ S) hg₁
    rw [(g₁ x).2, (frameSpan _).2] at this; exact this.symm
  have hr₂ : a₂ = b₂ := by
    have := congrArg (fun S : Submodule ℂ (Fin N₂ → ℂ) ↦ finrank ℂ S) hg₂
    rw [(g₂ x).2, (frameSpan _).2] at this; exact this.symm
  subst hr₁; subst hr₂
  have hG1 : g₁ x = frameSpan (embedFrame ι₁ u₁).toFullRankFrame := Subtype.ext hg₁
  have hG2 : g₂ x = frameSpan (embedFrame ι₂ u₂).toFullRankFrame := Subtype.ext hg₂
  dsimp only
  rw [hG1, hG2, ← hu₁, ← hu₂, tensorGrassmann_frameSpan, tensorGrassmann_frameSpan,
    ← frameSpan_embedFrame ι]
  have hι (k₀ : Fin (M₁ * M₂)) :
      ι k₀ = finProdFinEquiv (ι₁ (finProdFinEquiv.symm k₀).1, ι₂ (finProdFinEquiv.symm k₀).2) := rfl
  congr 2; ext p k
  simp only [coe_toFullRankFrame, kronFrame_apply, embedFrame, kronVec_apply]
  by_cases hk : k ∈ range ι
  · rcases hk with ⟨k₀, rfl⟩
    rw [extendByZero_apply_of_mem, kronVec_apply, hι, Equiv.symm_apply_apply,
      extendByZero_apply_of_mem, extendByZero_apply_of_mem]
  · rw [Function.ExtendByZero.linearMap_apply_of_notMem_range ℂ _ hk]
    by_cases hk1 : (finProdFinEquiv.symm k).1 ∈ range ι₁
    · rcases hk1 with ⟨i, hi⟩
      have hk2 : (finProdFinEquiv.symm k).2 ∉ range ι₂ := fun ⟨j, hj⟩ ↦ hk
        ⟨finProdFinEquiv (i, j), by
          rw [hι, Equiv.symm_apply_apply, hi, hj, Prod.mk.eta, Equiv.apply_symm_apply]⟩
      rw [Function.ExtendByZero.linearMap_apply_of_notMem_range ℂ _ hk2, mul_zero]
    · rw [Function.ExtendByZero.linearMap_apply_of_notMem_range ℂ _ hk1, zero_mul]

theorem GrassmannEquiv.tensor {X : Type*} {a₁ M₁ a₂ M₂ b₁ N₁ b₂ N₂ : ℕ}
    {f₁ : X → finiteGrassmannian ℂ a₁ M₁} {g₁ : X → finiteGrassmannian ℂ b₁ N₁}
    {f₂ : X → finiteGrassmannian ℂ a₂ M₂} {g₂ : X → finiteGrassmannian ℂ b₂ N₂}
    (h1 : GrassmannEquiv f₁ g₁) (h2 : GrassmannEquiv f₂ g₂) :
    GrassmannEquiv (fun x ↦ tensorGrassmann (f₁ x) (f₂ x))
      (fun x ↦ tensorGrassmann (g₁ x) (g₂ x)) := by
  obtain ⟨e₁, he₁⟩ := h1
  obtain ⟨e₂, he₂⟩ := h2
  let e : Fin (M₁ * M₂) ≃ Fin (N₁ * N₂) :=
    finProdFinEquiv.symm.trans ((Equiv.prodCongr e₁ e₂).trans finProdFinEquiv)
  refine ⟨e, fun x ↦ ?_⟩
  obtain ⟨u₁, hu₁⟩ := frameSpan_toFullRankFrame_surjective (f₁ x)
  obtain ⟨u₂, hu₂⟩ := frameSpan_toFullRankFrame_surjective (f₂ x)
  have hg₁ : (g₁ x).1 = (frameSpan (embedFrame e₁.toEmbedding u₁).toFullRankFrame).1 := by
    rw [he₁ x, ← hu₁, frameSpan_embedFrame]
  have hg₂ : (g₂ x).1 = (frameSpan (embedFrame e₂.toEmbedding u₂).toFullRankFrame).1 := by
    rw [he₂ x, ← hu₂, frameSpan_embedFrame]
  have hr₁ : a₁ = b₁ := by
    have := congrArg (fun S : Submodule ℂ (Fin N₁ → ℂ) ↦ finrank ℂ S) hg₁
    rw [(g₁ x).2, (frameSpan _).2] at this; exact this.symm
  have hr₂ : a₂ = b₂ := by
    have := congrArg (fun S : Submodule ℂ (Fin N₂ → ℂ) ↦ finrank ℂ S) hg₂
    rw [(g₂ x).2, (frameSpan _).2] at this; exact this.symm
  subst hr₁; subst hr₂
  have hG1 : g₁ x = frameSpan (embedFrame e₁.toEmbedding u₁).toFullRankFrame := Subtype.ext hg₁
  have hG2 : g₂ x = frameSpan (embedFrame e₂.toEmbedding u₂).toFullRankFrame := Subtype.ext hg₂
  dsimp only
  rw [hG1, hG2, ← hu₁, ← hu₂, tensorGrassmann_frameSpan, tensorGrassmann_frameSpan,
    ← frameSpan_embedFrame e.toEmbedding]
  congr 2; ext p k
  simp only [coe_toFullRankFrame, kronFrame_apply, embedFrame, kronVec_apply,
    extendByZero_equiv_apply]
  simp [e]

theorem grassmannEquiv_tensor_comm {X : Type*} {a M b N : ℕ}
    (f : X → finiteGrassmannian ℂ a M) (g : X → finiteGrassmannian ℂ b N) :
    GrassmannEquiv (fun x ↦ tensorGrassmann (f x) (g x))
      (fun x ↦ tensorGrassmann (g x) (f x)) := by
  let e : Fin (M * N) ≃ Fin (N * M) :=
    finProdFinEquiv.symm.trans ((Equiv.prodComm _ _).trans finProdFinEquiv)
  refine ⟨e, fun x ↦ ?_⟩
  obtain ⟨u, hu⟩ := frameSpan_toFullRankFrame_surjective (f x)
  obtain ⟨v, hv⟩ := frameSpan_toFullRankFrame_surjective (g x)
  dsimp only
  rw [← hu, ← hv, tensorGrassmann_frameSpan, tensorGrassmann_frameSpan,
    ← frameSpan_embedFrame e.toEmbedding, coe_frameSpan, coe_frameSpan,
    coe_toFullRankFrame, coe_toFullRankFrame]
  congr 1; ext w; simp only [mem_range]
  let ep : Fin (b * a) ≃ Fin (a * b) :=
    finProdFinEquiv.symm.trans ((Equiv.prodComm _ _).trans finProdFinEquiv)
  constructor
  · rintro ⟨p, rfl⟩
    refine ⟨ep p, funext fun k ↦ ?_⟩
    simp only [embedFrame, extendByZero_equiv_apply, kronFrame_apply, kronVec_apply, e, ep]
    simp [mul_comm]
  · rintro ⟨q, rfl⟩
    refine ⟨ep.symm q, funext fun k ↦ ?_⟩
    simp only [embedFrame, extendByZero_equiv_apply, kronFrame_apply, kronVec_apply, e, ep]
    simp [mul_comm]

theorem grassmannEquiv_tensor_assoc {X : Type*} {a M b N c P : ℕ}
    (f : X → finiteGrassmannian ℂ a M) (g : X → finiteGrassmannian ℂ b N)
    (h : X → finiteGrassmannian ℂ c P) :
    GrassmannEquiv (fun x ↦ tensorGrassmann (tensorGrassmann (f x) (g x)) (h x))
      (fun x ↦ tensorGrassmann (f x) (tensorGrassmann (g x) (h x))) := by
  let e : Fin ((M * N) * P) ≃ Fin (M * (N * P)) :=
    (finProdFinEquiv.symm.trans (Equiv.prodCongr finProdFinEquiv.symm (Equiv.refl _))).trans
      ((Equiv.prodAssoc _ _ _).trans
        ((Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv))
  refine ⟨e, fun x ↦ ?_⟩
  obtain ⟨u, hu⟩ := frameSpan_toFullRankFrame_surjective (f x)
  obtain ⟨v, hv⟩ := frameSpan_toFullRankFrame_surjective (g x)
  obtain ⟨w, hw⟩ := frameSpan_toFullRankFrame_surjective (h x)
  dsimp only
  rw [← hu, ← hv, ← hw, tensorGrassmann_frameSpan, tensorGrassmann_frameSpan,
    tensorGrassmann_frameSpan, tensorGrassmann_frameSpan, ← frameSpan_embedFrame e.toEmbedding,
    coe_frameSpan, coe_frameSpan, coe_toFullRankFrame, coe_toFullRankFrame]
  congr 1; ext z; simp only [mem_range]
  let ep : Fin (a * (b * c)) ≃ Fin ((a * b) * c) :=
    (finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv.symm)).trans
      ((Equiv.prodAssoc _ _ _).symm.trans
        ((Equiv.prodCongr finProdFinEquiv (Equiv.refl _)).trans finProdFinEquiv))
  constructor
  · rintro ⟨p, rfl⟩
    refine ⟨ep p, funext fun k ↦ ?_⟩
    simp only [embedFrame, extendByZero_equiv_apply, kronFrame_apply, kronVec_apply, e, ep]
    simp [mul_assoc]
  · rintro ⟨q, rfl⟩
    refine ⟨ep.symm q, funext fun k ↦ ?_⟩
    simp only [embedFrame, extendByZero_equiv_apply, kronFrame_apply, kronVec_apply, e, ep]
    simp [mul_assoc]

theorem grassmannEquiv_tensor_one_left {X : Type*} {a M : ℕ}
    (u1 : X → finiteGrassmannian ℂ 1 1) (f : X → finiteGrassmannian ℂ a M) :
    GrassmannEquiv f (fun x ↦ tensorGrassmann (u1 x) (f x)) := by
  let e : Fin M ≃ Fin (1 * M) :=
    (Equiv.punitProd.{0, 0} (Fin M)).symm.trans
      ((Equiv.prodCongr (Equiv.ofUnique PUnit.{1} (Fin 1)) (Equiv.refl _)).trans finProdFinEquiv)
  let f1 : finiteOrthonormalFrame ℂ 1 1 :=
    ⟨fun _ _ ↦ 1, by
      rw [orthonormal_iff_ite]; intro i j; fin_cases i; fin_cases j
      change ⟪WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℂ)),
        WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℂ))⟫_ℂ = 1
      rw [PiLp.inner_apply]; simp⟩
  have hu1 (x : X) : u1 x = frameSpan f1.toFullRankFrame := by
    apply Subtype.ext; apply Submodule.eq_of_le_of_finrank_eq
    · intro v _; rw [coe_frameSpan, coe_toFullRankFrame]
      have hrng : range f1.1 = {f1.1 0} := by ext w; simp [Unique.exists_iff, eq_comm]
      rw [hrng, Submodule.mem_span_singleton]
      exact ⟨v 0, funext fun i ↦ by fin_cases i; simp [f1]⟩
    · rw [(u1 x).2, (frameSpan _).2]
  refine ⟨e, fun x ↦ ?_⟩
  obtain ⟨u, hu⟩ := frameSpan_toFullRankFrame_surjective (f x)
  dsimp only
  rw [hu1 x, ← hu, tensorGrassmann_frameSpan, ← frameSpan_embedFrame e.toEmbedding,
    coe_frameSpan, coe_frameSpan, coe_toFullRankFrame, coe_toFullRankFrame]
  congr 1; ext z; simp only [mem_range]
  let ep : Fin (1 * a) ≃ Fin a :=
    finProdFinEquiv.symm.trans
      ((Equiv.prodCongr (Equiv.ofUnique (Fin 1) PUnit.{1}) (Equiv.refl _)).trans
        (Equiv.punitProd.{0, 0} (Fin a)))
  constructor
  · rintro ⟨p, rfl⟩
    refine ⟨ep p, funext fun k ↦ ?_⟩
    simp only [embedFrame, extendByZero_equiv_apply, kronFrame_apply, kronVec_apply, f1, e, ep]
    simp
  · rintro ⟨q, rfl⟩
    refine ⟨ep.symm q, funext fun k ↦ ?_⟩
    simp only [embedFrame, extendByZero_equiv_apply, kronFrame_apply, kronVec_apply, f1, e, ep]
    simp

theorem grassmannEquiv_tensor_one_right {X : Type*} {a M : ℕ}
    (f : X → finiteGrassmannian ℂ a M) (u1 : X → finiteGrassmannian ℂ 1 1) :
    GrassmannEquiv f (fun x ↦ tensorGrassmann (f x) (u1 x)) :=
  (grassmannEquiv_tensor_one_left u1 f).trans (grassmannEquiv_tensor_comm u1 f)

theorem grassmannEquiv_tensor_blockSum_right {X : Type*} {a M b N c P : ℕ}
    (f : X → finiteGrassmannian ℂ a M) (g : X → finiteGrassmannian ℂ b N)
    (h : X → finiteGrassmannian ℂ c P) :
    GrassmannEquiv (fun x ↦ blockSum (tensorGrassmann (f x) (g x)) (tensorGrassmann (f x) (h x)))
      (fun x ↦ tensorGrassmann (f x) (blockSum (g x) (h x))) := by
  let e : Fin (M * N + M * P) ≃ Fin (M * (N + P)) :=
    (finSumFinEquiv.symm.trans (Equiv.sumCongr finProdFinEquiv.symm finProdFinEquiv.symm)).trans
      ((Equiv.prodSumDistrib (Fin M) (Fin N) (Fin P)).symm.trans
        ((Equiv.prodCongr (Equiv.refl _) finSumFinEquiv).trans finProdFinEquiv))
  let ep : Fin (a * (b + c)) ≃ Fin (a * b + a * c) :=
    (finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl _) finSumFinEquiv.symm)).trans
      ((Equiv.prodSumDistrib (Fin a) (Fin b) (Fin c)).trans
        ((Equiv.sumCongr finProdFinEquiv finProdFinEquiv).trans finSumFinEquiv))
  refine ⟨e, fun x ↦ ?_⟩
  obtain ⟨u, hu⟩ := frameSpan_toFullRankFrame_surjective (f x)
  obtain ⟨v, hv⟩ := frameSpan_toFullRankFrame_surjective (g x)
  obtain ⟨w, hw⟩ := frameSpan_toFullRankFrame_surjective (h x)
  dsimp only
  rw [← hu, ← hv, ← hw, ← frameSpan_blockSumFrame v w, tensorGrassmann_frameSpan,
    tensorGrassmann_frameSpan, tensorGrassmann_frameSpan, ← frameSpan_blockSumFrame,
    ← frameSpan_embedFrame e.toEmbedding, coe_frameSpan, coe_frameSpan,
    coe_toFullRankFrame, coe_toFullRankFrame]
  have hepL (i : Fin a) (b₀ : Fin b) :
      ep (finProdFinEquiv (i, Fin.castAdd c b₀)) =
        Fin.castAdd (a * c) (finProdFinEquiv (i, b₀)) := by
    simp [ep, Equiv.prodSumDistrib]
  have hepR (i : Fin a) (c₀ : Fin c) :
      ep (finProdFinEquiv (i, Fin.natAdd b c₀)) =
        Fin.natAdd (a * b) (finProdFinEquiv (i, c₀)) := by
    simp [ep, Equiv.prodSumDistrib]
  have heL (m : Fin M) (n₀ : Fin N) :
      e.symm (finProdFinEquiv (m, Fin.castAdd P n₀)) =
        Fin.castAdd (M * P) (finProdFinEquiv (m, n₀)) := by
    simp [e, Equiv.prodSumDistrib]
  have heR (m : Fin M) (p₀ : Fin P) :
      e.symm (finProdFinEquiv (m, Fin.natAdd N p₀)) =
        Fin.natAdd (M * N) (finProdFinEquiv (m, p₀)) := by
    simp [e, Equiv.prodSumDistrib]
  have hRow (p : Fin (a * (b + c))) :
      (kronFrame u (blockSumFrame v w)).1 p =
        (embedFrame e.toEmbedding (blockSumFrame (kronFrame u v) (kronFrame u w))).1 (ep p) := by
    ext k
    simp only [kronFrame_apply, kronVec_apply, embedFrame, extendByZero_equiv_apply]
    set i := (finProdFinEquiv.symm p).1
    set bc := (finProdFinEquiv.symm p).2
    set m := (finProdFinEquiv.symm k).1
    set np := (finProdFinEquiv.symm k).2
    have hkEq : k = finProdFinEquiv (m, np) := (Equiv.apply_symm_apply _ k).symm
    have hpEq : p = finProdFinEquiv (i, bc) := (Equiv.apply_symm_apply _ p).symm
    rw [hpEq, hkEq]
    refine Fin.addCases (fun b₀ ↦ ?_) (fun c₀ ↦ ?_) bc
    · refine Fin.addCases (fun n₀ ↦ ?_) (fun p₀ ↦ ?_) np
      · rw [hepL, heL]
        simp only [blockSumFrame, Fin.addCases_left,
          Function.ExtendByZero.linearMap_apply_of_injective ℂ (Fin.castAdd_injective N P),
          Function.ExtendByZero.linearMap_apply_of_injective ℂ
            (Fin.castAdd_injective (M * N) (M * P)),
          kronFrame_apply, kronVec_apply, Equiv.symm_apply_apply]
      · rw [hepL, heR]
        simp only [blockSumFrame, Fin.addCases_left]
        rw [Function.ExtendByZero.linearMap_apply_of_notMem_range ℂ _ (by
              rintro ⟨r, hr⟩; rw [Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd] at hr; omega),
            Function.ExtendByZero.linearMap_apply_of_notMem_range ℂ _ (by
              rintro ⟨r, hr⟩; rw [Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd] at hr; omega),
            mul_zero]
    · refine Fin.addCases (fun n₀ ↦ ?_) (fun p₀ ↦ ?_) np
      · rw [hepR, heL]
        simp only [blockSumFrame, Fin.addCases_right]
        rw [Function.ExtendByZero.linearMap_apply_of_notMem_range ℂ _ (by
              rintro ⟨r, hr⟩; rw [Fin.ext_iff, Fin.val_natAdd, Fin.val_castAdd] at hr; omega),
            Function.ExtendByZero.linearMap_apply_of_notMem_range ℂ _ (by
              rintro ⟨r, hr⟩
              have hlt := (finProdFinEquiv (m, n₀)).isLt
              rw [Fin.ext_iff, Fin.val_natAdd, Fin.val_castAdd] at hr; omega),
            mul_zero]
      · rw [hepR, heR]
        simp only [blockSumFrame, Fin.addCases_right,
          Function.ExtendByZero.linearMap_apply_of_injective ℂ (Fin.natAdd_injective P N),
          Function.ExtendByZero.linearMap_apply_of_injective ℂ
            (Fin.natAdd_injective (M * P) (M * N)),
          kronFrame_apply, kronVec_apply, Equiv.symm_apply_apply]
  congr 1; ext z; simp only [mem_range]
  exact ⟨fun ⟨p, hp⟩ ↦ ⟨ep p, (hRow p).symm.trans hp⟩,
    fun ⟨q, hq⟩ ↦ ⟨ep.symm q, (hRow (ep.symm q)).trans (by simpa using hq)⟩⟩

theorem grassmannEquiv_tensor_blockSum_left {X : Type*} {a M b N c P : ℕ}
    (f : X → finiteGrassmannian ℂ a M) (g : X → finiteGrassmannian ℂ b N)
    (h : X → finiteGrassmannian ℂ c P) :
    GrassmannEquiv (fun x ↦ blockSum (tensorGrassmann (f x) (h x)) (tensorGrassmann (g x) (h x)))
      (fun x ↦ tensorGrassmann (blockSum (f x) (g x)) (h x)) :=
  ((grassmannEquiv_tensor_comm f h).blockSum (grassmannEquiv_tensor_comm g h)).trans
    ((grassmannEquiv_tensor_blockSum_right h f g).trans (grassmannEquiv_tensor_comm h _))

theorem grassmannEquiv_extPower_one {r N : ℕ} :
    GrassmannEquiv (id : finiteGrassmannian ℂ r N → finiteGrassmannian ℂ r N)
      (extPowerGrassmann 1 (r := r) (N := N)) := by
  let e : Fin N ≃ Fin (N.choose 1) :=
    { toFun := fun j ↦ kSubsetEquiv 1 N ⟨{j}, Finset.card_singleton j⟩
      invFun := fun J ↦ ((kSubsetEquiv 1 N).symm J).1.orderEmbOfFin ((kSubsetEquiv 1 N).symm J).2 0
      left_inv := fun j ↦ by
        simp only [Equiv.symm_apply_apply]
        have hmem := Finset.orderEmbOfFin_mem ({j} : Finset (Fin N)) (Finset.card_singleton j) 0
        exact Finset.mem_singleton.mp hmem
      right_inv := fun J ↦ by
        apply (kSubsetEquiv 1 N).symm.injective
        apply Subtype.ext
        simp only [Equiv.symm_apply_apply]
        refine Finset.eq_of_subset_of_card_le ?_ (by rw [((kSubsetEquiv 1 N).symm J).2]; simp)
        intro x hx; rw [Finset.mem_singleton.mp hx]
        exact Finset.orderEmbOfFin_mem _ _ 0 }
  let er : Fin r ≃ Fin (r.choose 1) :=
    { toFun := fun i ↦ kSubsetEquiv 1 r ⟨{i}, Finset.card_singleton i⟩
      invFun := fun I ↦ ((kSubsetEquiv 1 r).symm I).1.orderEmbOfFin ((kSubsetEquiv 1 r).symm I).2 0
      left_inv := fun i ↦ by
        simp only [Equiv.symm_apply_apply]
        exact Finset.mem_singleton.mp (Finset.orderEmbOfFin_mem ({i} : Finset (Fin r))
          (Finset.card_singleton i) 0)
      right_inv := fun I ↦ by
        apply (kSubsetEquiv 1 r).symm.injective; apply Subtype.ext
        simp only [Equiv.symm_apply_apply]
        refine Finset.eq_of_subset_of_card_le ?_ (by rw [((kSubsetEquiv 1 r).symm I).2]; simp)
        intro x hx; rw [Finset.mem_singleton.mp hx]; exact Finset.orderEmbOfFin_mem _ _ 0 }
  refine ⟨e, fun V ↦ ?_⟩
  obtain ⟨u, rfl⟩ := frameSpan_toFullRankFrame_surjective V
  dsimp only [id_eq]
  rw [extPowerGrassmann_frameSpan, ← frameSpan_embedFrame e.toEmbedding,
    coe_frameSpan, coe_frameSpan, coe_toFullRankFrame, coe_toFullRankFrame]
  congr 1; ext z; simp only [mem_range]
  have hrow (I : Fin (r.choose 1)) : (extFrame 1 u).1 I =
      (embedFrame e.toEmbedding u).1 (er.symm I) := by
    ext J
    simp only [extFrame_apply, compoundMatrix_apply, embedFrame, extendByZero_equiv_apply,
      Matrix.det_fin_one, Matrix.submatrix_apply, Matrix.of_apply, e, er]; rfl
  exact ⟨fun ⟨I, hI⟩ ↦ ⟨er.symm I, (hrow I).symm.trans hI⟩,
    fun ⟨i, hi⟩ ↦ ⟨er i, (hrow (er i)).trans (by simpa using hi)⟩⟩

private def embMid (n : ℕ) : Fin (2 * n) ↪ Fin (2 * (n + 1)) :=
  ⟨fun j ↦ ⟨j.1 + 1, by omega⟩,
    fun _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩

private lemma embMid_val (n : ℕ) (j : Fin (2 * n)) : (embMid n j).1 = j.1 + 1 := rfl

private lemma embMid_ne_zero (n : ℕ) (j : Fin (2 * n)) : embMid n j ≠ 0 := fun h ↦ by
  have := congrArg Fin.val h; rw [embMid_val] at this; simp at this

private lemma embMid_ne_last (n : ℕ) (j : Fin (2 * n)) :
    embMid n j ≠ Fin.last (2 * n + 1) := fun h ↦ by
  have := congrArg Fin.val h; rw [embMid_val, Fin.val_last] at this; omega

private def buStepFrame (n : ℕ) (f : finiteOrthonormalFrame ℂ n (2 * n)) :
    finiteOrthonormalFrame ℂ (n + 1) (2 * (n + 1)) :=
  ⟨Fin.cons (Pi.single (0 : Fin (2 * (n + 1))) (1 : ℂ))
      (fun i ↦ Function.ExtendByZero.linearMap ℂ ℂ (embMid n) (f.1 i)), by
    rw [orthonormal_iff_ite]; intro i j
    refine Fin.cases (Fin.cases ?_ (fun j' ↦ ?_) j)
      (fun i' ↦ Fin.cases ?_ (fun j' ↦ ?_) j) i
    · simp
    · simp only [Fin.cons_zero, Fin.cons_succ, PiLp.inner_apply, Pi.single_apply]
      rw [Finset.sum_eq_single (0 : Fin (2 * (n + 1)))]
      · have h0 : (0 : Fin (2 * (n + 1))) ∉ range (embMid n) :=
          fun ⟨a, ha⟩ ↦ embMid_ne_zero n a ha
        simp [Function.ExtendByZero.linearMap_apply_of_notMem_range ℂ _ h0,
          (Fin.succ_ne_zero j').symm]
      · intro k _ hk0; simp [hk0]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [Fin.cons_zero, Fin.cons_succ, PiLp.inner_apply, Pi.single_apply]
      rw [Finset.sum_eq_single (0 : Fin (2 * (n + 1)))]
      · have h0 : (0 : Fin (2 * (n + 1))) ∉ range (embMid n) :=
          fun ⟨a, ha⟩ ↦ embMid_ne_zero n a ha
        simp [Function.ExtendByZero.linearMap_apply_of_notMem_range ℂ _ h0]
      · intro k _ hk0; simp [hk0]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [Fin.cons_succ]
      have h := orthonormal_iff_ite.mp (embedFrame (embMid n) f).2 i' j'
      simpa only [embedFrame, Fin.succ_inj] using h⟩

private lemma frameSpan_buStepFrame (n : ℕ) (f : finiteOrthonormalFrame ℂ n (2 * n)) :
    frameSpan (buStepFrame n f).toFullRankFrame = buStep n (frameSpan f.toFullRankFrame) := by
  refine Subtype.ext <| Submodule.eq_of_le_of_finrank_eq ?_
    ((frameSpan _).2.trans (buStep n _).2.symm)
  rw [coe_frameSpan, coe_toFullRankFrame, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  have hbu : buStep n (frameSpan f.toFullRankFrame) =
      ambientStabilization (rankStabilization (frameSpan f.toFullRankFrame)) := rfl
  rw [SetLike.mem_coe, hbu, mem_ambientStabilization, mem_rankStabilization]
  refine Fin.cases ?_ (fun i' ↦ ?_) i
  · simp only [buStepFrame, Fin.cons_zero]
    refine ⟨?_, ?_⟩
    · have h0 : Fin.tail (Fin.init (Pi.single (0 : Fin (2 * (n + 1))) (1 : ℂ))) = 0 :=
        funext fun k ↦ by
          change Pi.single (M := fun _ ↦ ℂ) (0 : Fin (2 * (n + 1))) (1 : ℂ) k.succ.castSucc = 0
          exact Pi.single_eq_of_ne (M := fun _ ↦ ℂ)
            (fun h ↦ by have := congrArg Fin.val h; simp at this) (1 : ℂ)
      rw [h0]; exact Submodule.zero_mem _
    · exact Pi.single_eq_of_ne (M := fun _ ↦ ℂ)
        (fun h ↦ by have := congrArg Fin.val h; simp at this) (1 : ℂ)
  · simp only [buStepFrame, Fin.cons_succ]
    refine ⟨?_, ?_⟩
    · have h1 : Fin.tail (Fin.init (Function.ExtendByZero.linearMap ℂ ℂ (embMid n) (f.1 i'))) =
          f.1 i' := funext fun k ↦ by
        simp only [Fin.tail, Fin.init]
        have hEq : (Fin.castSucc k.succ : Fin (2 * (n + 1))) = embMid n k :=
          Fin.ext (by rw [embMid_val]; simp)
        rw [hEq, extendByZero_apply_of_mem]
      rw [h1, coe_frameSpan, coe_toFullRankFrame]; exact Submodule.subset_span ⟨i', rfl⟩
    · exact Function.ExtendByZero.linearMap_apply_of_notMem_range ℂ _
        (fun ⟨k, hk⟩ ↦ embMid_ne_last n k hk)

theorem grassmannEmbed_buStep_blockSum_one (n : ℕ) :
    GrassmannEmbed (fun V : buStage n ↦ blockSum V (extMonomGrassmann [] V))
      (fun V : buStage n ↦ buStep n V) := by
  let ι : Fin (2 * n + extMonomAmb (2 * n) []) ↪ Fin (2 * (n + 1)) :=
    ⟨Fin.addCases (fun j ↦ embMid n j) (fun _ ↦ 0), by
      intro a b hab
      refine Fin.addCases (fun i₁ ↦ Fin.addCases (fun i₂ ↦ ?_) (fun j₂ ↦ ?_) b)
        (fun j₁ ↦ Fin.addCases (fun i₂ ↦ ?_) (fun j₂ ↦ ?_) b) a hab
      · simp only [Fin.addCases_left]; intro h
        exact congrArg (Fin.castAdd _) ((embMid n).injective h)
      · simp only [Fin.addCases_left, Fin.addCases_right]; intro h
        exact absurd h (embMid_ne_zero n i₁)
      · simp only [Fin.addCases_left, Fin.addCases_right]; intro h
        exact absurd h.symm (embMid_ne_zero n i₂)
      · intro _; congr 1; apply Fin.ext
        have h1 := j₁.isLt; have h2 := j₂.isLt; simp only [extMonomAmb_nil] at h1 h2; omega⟩
  have hιL (j : Fin (2 * n)) : ι (Fin.castAdd (extMonomAmb (2 * n) []) j) = embMid n j := by
    change Fin.addCases (motive := fun _ ↦ Fin (2 * (n + 1)))
      (fun j ↦ embMid n j) (fun _ ↦ 0) (Fin.castAdd (extMonomAmb (2 * n) []) j) = _
    exact Fin.addCases_left j
  have hιR (u : Fin (extMonomAmb (2 * n) [])) : ι (Fin.natAdd (2 * n) u) = 0 := by
    change Fin.addCases (motive := fun _ ↦ Fin (2 * (n + 1)))
      (fun j ↦ embMid n j) (fun _ ↦ 0) (Fin.natAdd (2 * n) u) = _
    exact Fin.addCases_right u
  let z0 : Fin (extMonomAmb (2 * n) []) := ⟨0, Nat.zero_lt_one⟩
  refine ⟨ι, fun V ↦ Submodule.ext fun v ↦ ?_⟩
  dsimp only
  have hbu : buStep n V = ambientStabilization (rankStabilization V) := rfl
  rw [hbu, mem_ambientStabilization, mem_rankStabilization, Submodule.mem_map]
  constructor
  · rintro ⟨hv1, hv2⟩
    refine ⟨Fin.addCases (Fin.tail (Fin.init v)) (fun _ ↦ v 0),
      (mem_blockSum _ _ _).mpr ⟨by simpa, trivial⟩, funext fun k ↦ ?_⟩
    by_cases hk0 : k.1 = 0
    · have hk : k = ι (Fin.natAdd (2 * n) z0) := by
        rw [hιR]; exact Fin.ext hk0
      rw [hk, extendByZero_apply_of_mem, Fin.addCases_right]
      congr 1; exact (hιR z0).symm
    · by_cases hkl : k.1 = 2 * n + 1
      · have hnot : k ∉ range ι := by
          rintro ⟨u, hu⟩
          refine Fin.addCases (fun j ↦ ?_) (fun r ↦ ?_) u hu
          · rw [hιL]; intro h
            have := congrArg Fin.val h; rw [embMid_val] at this; omega
          · rw [hιR]; intro h
            have := congrArg Fin.val h; simp at this; omega
        rw [Function.ExtendByZero.linearMap_apply_of_notMem_range ℂ _ hnot]
        exact (by convert hv2 using 2; exact Fin.ext (by simp [hkl]) : v k = 0).symm
      · let j : Fin (2 * n) := ⟨k.1 - 1, by omega⟩
        have hk : k = ι (Fin.castAdd (extMonomAmb (2 * n) []) j) := by
          rw [hιL]; apply Fin.ext; rw [embMid_val]; dsimp [j]; omega
        rw [hk, extendByZero_apply_of_mem, Fin.addCases_left]
        exact congrArg v (by
          rw [← hk]; exact Fin.ext (by dsimp [Fin.tail, Fin.init, j]; omega))
  · rintro ⟨w, hw, rfl⟩
    rw [mem_blockSum] at hw
    refine ⟨?_, ?_⟩
    · convert hw.1 using 1; ext j
      have hEq : (Fin.castSucc j.succ : Fin (2 * (n + 1))) =
          ι (Fin.castAdd (extMonomAmb (2 * n) []) j) := by
        rw [hιL]; apply Fin.ext; rw [embMid_val]; simp
      change Function.ExtendByZero.linearMap ℂ ℂ ι w (Fin.castSucc j.succ) =
        w (Fin.castAdd (extMonomAmb (2 * n) []) j)
      rw [hEq, extendByZero_apply_of_mem]
    · exact Function.ExtendByZero.linearMap_apply_of_notMem_range ℂ w (by
        rintro ⟨u, hu⟩
        refine Fin.addCases (fun j ↦ ?_) (fun r ↦ ?_) u hu
        · rw [hιL]; exact embMid_ne_last n j
        · rw [hιR]; intro h; have := congrArg Fin.val h; simp at this)

/-- Key Pascal decomposition of exterior powers under `buStep n`:
`⋀^{m+1}(V ⊕ ℂ) ≃ ⋀^{m+1} V ⊕ ⋀^m V` realized as a constant coordinate embedding
(`\label{lem:sct-apm-ext-pascal}`). -/
theorem grassmannEmbed_extPower_buStep (m n : ℕ) :
    GrassmannEmbed
      (fun V : buStage n ↦ blockSum (extPowerGrassmann (m + 1) V) (extPowerGrassmann m V))
      (fun V : buStage n ↦ extPowerGrassmann (m + 1) (buStep n V)) := by
  let embL : Fin ((2 * n).choose (m + 1)) ↪ Fin ((2 * (n + 1)).choose (m + 1)) :=
    ⟨fun J ↦ kSubsetEquiv (m + 1) (2 * (n + 1))
        ⟨((kSubsetEquiv (m + 1) (2 * n)).symm J).1.map (embMid n), by
          rw [Finset.card_map, ((kSubsetEquiv (m + 1) (2 * n)).symm J).2]⟩,
      fun J₁ J₂ h ↦ by
        have h1 := congrArg Subtype.val ((kSubsetEquiv (m + 1) (2 * (n + 1))).injective h)
        exact (kSubsetEquiv (m + 1) (2 * n)).symm.injective (Subtype.ext
          (Finset.map_injective (embMid n) h1))⟩
  let embR : Fin ((2 * n).choose m) ↪ Fin ((2 * (n + 1)).choose (m + 1)) :=
    ⟨fun J ↦ kSubsetEquiv (m + 1) (2 * (n + 1))
        ⟨insert 0 (((kSubsetEquiv m (2 * n)).symm J).1.map (embMid n)), by
          have h0 : (0 : Fin (2 * (n + 1))) ∉
              ((kSubsetEquiv m (2 * n)).symm J).1.map (embMid n) := by
            simp only [Finset.mem_map, not_exists, not_and]
            intro a _ h; exact embMid_ne_zero n a h
          rw [Finset.card_insert_of_notMem h0, Finset.card_map,
            ((kSubsetEquiv m (2 * n)).symm J).2]⟩,
      fun J₁ J₂ h ↦ by
        have h1 := congrArg Subtype.val ((kSubsetEquiv (m + 1) (2 * (n + 1))).injective h)
        have h01 : (0 : Fin (2 * (n + 1))) ∉
            ((kSubsetEquiv m (2 * n)).symm J₁).1.map (embMid n) := by
          simp only [Finset.mem_map, not_exists, not_and]
          intro a _ h'; exact embMid_ne_zero n a h'
        have h02 : (0 : Fin (2 * (n + 1))) ∉
            ((kSubsetEquiv m (2 * n)).symm J₂).1.map (embMid n) := by
          simp only [Finset.mem_map, not_exists, not_and]
          intro a _ h'; exact embMid_ne_zero n a h'
        have h2 := congrArg (fun s : Finset (Fin (2 * (n + 1))) ↦ s.erase 0) h1
        rw [Finset.erase_insert h01, Finset.erase_insert h02] at h2
        exact (kSubsetEquiv m (2 * n)).symm.injective (Subtype.ext
          (Finset.map_injective (embMid n) h2))⟩
  let ι : Fin ((2 * n).choose (m + 1) + (2 * n).choose m) ↪
      Fin ((2 * (n + 1)).choose (m + 1)) :=
    ⟨Fin.addCases embL embR, by
      intro a b hab
      refine Fin.addCases (fun i₁ ↦ Fin.addCases (fun i₂ ↦ ?_) (fun j₂ ↦ ?_) b)
        (fun j₁ ↦ Fin.addCases (fun i₂ ↦ ?_) (fun j₂ ↦ ?_) b) a hab
      · simp only [Fin.addCases_left]; intro h
        exact congrArg (Fin.castAdd _) (embL.injective h)
      · simp only [Fin.addCases_left, Fin.addCases_right]; intro h
        have h1 := congrArg Subtype.val ((kSubsetEquiv (m + 1) (2 * (n + 1))).injective h)
        dsimp only at h1
        have hmem : (0 : Fin (2 * (n + 1))) ∈
            ((kSubsetEquiv (m + 1) (2 * n)).symm i₁).1.map (embMid n) :=
          h1 ▸ Finset.mem_insert_self 0 _
        obtain ⟨x, _, hx⟩ := Finset.mem_map.mp hmem
        exact absurd hx (embMid_ne_zero n x)
      · simp only [Fin.addCases_left, Fin.addCases_right]; intro h
        have h1 := congrArg Subtype.val ((kSubsetEquiv (m + 1) (2 * (n + 1))).injective h)
        dsimp only at h1
        have hmem : (0 : Fin (2 * (n + 1))) ∈
            ((kSubsetEquiv (m + 1) (2 * n)).symm i₂).1.map (embMid n) :=
          h1.symm ▸ Finset.mem_insert_self 0 _
        obtain ⟨x, _, hx⟩ := Finset.mem_map.mp hmem
        exact absurd hx (embMid_ne_zero n x)
      · simp only [Fin.addCases_right]; intro h
        exact congrArg (Fin.natAdd _) (embR.injective h)⟩
  have hιL (J₀ : Fin ((2 * n).choose (m + 1))) :
      ι (Fin.castAdd ((2 * n).choose m) J₀) = embL J₀ := by
    change Fin.addCases (motive := fun _ ↦ Fin ((2 * (n + 1)).choose (m + 1)))
      (⇑embL) (⇑embR) (Fin.castAdd ((2 * n).choose m) J₀) = _
    exact Fin.addCases_left J₀
  have hιR (J₀ : Fin ((2 * n).choose m)) :
      ι (Fin.natAdd ((2 * n).choose (m + 1)) J₀) = embR J₀ := by
    change Fin.addCases (motive := fun _ ↦ Fin ((2 * (n + 1)).choose (m + 1)))
      (⇑embL) (⇑embR) (Fin.natAdd ((2 * n).choose (m + 1)) J₀) = _
    exact Fin.addCases_right J₀
  have hembL (J₀ : Fin ((2 * n).choose (m + 1))) :
      embL J₀ = kSubsetEquiv (m + 1) (2 * (n + 1))
        ⟨((kSubsetEquiv (m + 1) (2 * n)).symm J₀).1.map (embMid n), by
          rw [Finset.card_map, ((kSubsetEquiv (m + 1) (2 * n)).symm J₀).2]⟩ := rfl
  have hembR (J₀ : Fin ((2 * n).choose m)) :
      embR J₀ = kSubsetEquiv (m + 1) (2 * (n + 1))
        ⟨insert 0 (((kSubsetEquiv m (2 * n)).symm J₀).1.map (embMid n)), by
          have h0 : (0 : Fin (2 * (n + 1))) ∉
              ((kSubsetEquiv m (2 * n)).symm J₀).1.map (embMid n) := by
            simp only [Finset.mem_map, not_exists, not_and]
            intro a _ h; exact embMid_ne_zero n a h
          rw [Finset.card_insert_of_notMem h0, Finset.card_map,
            ((kSubsetEquiv m (2 * n)).symm J₀).2]⟩ := rfl
  -- Helper: order embedding of `s.map f` for a strict-mono `f`, and of `insert 0 (s.map f)`.
  have hord_map : ∀ {a b k : ℕ} (f : Fin a ↪o Fin b) (s : Finset (Fin a)) (hs : s.card = k)
      (hsm : (s.map f.toEmbedding).card = k) (t : Fin k),
      (s.map f.toEmbedding).orderEmbOfFin hsm t = f (s.orderEmbOfFin hs t) := by
    intro a b k f s hs hsm t
    let g : Fin k ↪o Fin b := (s.orderEmbOfFin hs).trans f
    have hmem : ∀ i : Fin k, g i ∈ s.map f.toEmbedding := fun i ↦
      Finset.mem_map.mpr ⟨s.orderEmbOfFin hs i, Finset.orderEmbOfFin_mem s hs i, rfl⟩
    have hEq := Finset.orderEmbOfFin_unique' hsm hmem
    exact congrArg (fun e : Fin k ↪o Fin b ↦ e t) hEq.symm
  have hord_ins : ∀ {a b k : ℕ} (f : Fin a ↪o Fin (b + 1)) (hf0 : ∀ x, (0 : Fin (b + 1)) < f x)
      (s : Finset (Fin a)) (hs : s.card = k)
      (hsm : (insert (0 : Fin (b + 1)) (s.map f.toEmbedding)).card = k + 1),
      (insert (0 : Fin (b + 1)) (s.map f.toEmbedding)).orderEmbOfFin hsm 0 = 0 ∧
      ∀ t : Fin k, (insert (0 : Fin (b + 1)) (s.map f.toEmbedding)).orderEmbOfFin hsm t.succ =
        f (s.orderEmbOfFin hs t) := by
    intro a b k f hf0 s hs hsm
    let g : Fin (k + 1) → Fin (b + 1) := Fin.cons 0 (fun t ↦ f (s.orderEmbOfFin hs t))
    have hgMono : StrictMono g := by
      intro i j hij
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩ <;>
        rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
      · exact absurd hij (lt_irrefl _)
      · simp only [g, Fin.cons_zero, Fin.cons_succ]; exact hf0 _
      · exact absurd hij (not_lt_of_ge (Fin.zero_le _))
      · simp only [g, Fin.cons_succ]
        exact f.strictMono ((s.orderEmbOfFin hs).strictMono (Fin.succ_lt_succ_iff.mp hij))
    let gO : Fin (k + 1) ↪o Fin (b + 1) := OrderEmbedding.ofStrictMono g hgMono
    have hmem : ∀ i : Fin (k + 1), gO i ∈ insert (0 : Fin (b + 1)) (s.map f.toEmbedding) := fun i ↦
      Fin.cases (by simp [gO, g]) (fun i' ↦ Finset.mem_insert_of_mem (Finset.mem_map.mpr
        ⟨s.orderEmbOfFin hs i', Finset.orderEmbOfFin_mem s hs i', rfl⟩)) i
    have hEq := Finset.orderEmbOfFin_unique' (f := gO) hsm hmem
    exact ⟨congrArg (fun e : Fin (k + 1) ↪o Fin (b + 1) ↦ e 0) hEq.symm,
      fun t ↦ congrArg (fun e : Fin (k + 1) ↪o Fin (b + 1) ↦ e t.succ) hEq.symm⟩
  let fMid : Fin (2 * n) ↪o Fin (2 * (n + 1)) :=
    OrderEmbedding.ofStrictMono (embMid n) (fun a b h ↦ by
      change a.1 + 1 < b.1 + 1; exact Nat.add_lt_add_right h 1)
  let fSucc : Fin n ↪o Fin (n + 1) :=
    OrderEmbedding.ofStrictMono Fin.succ (fun _ _ h ↦ Fin.succ_lt_succ_iff.mpr h)
  have hfMid (x : Fin (2 * n)) : fMid x = embMid n x := rfl
  have hfMidEmb : fMid.toEmbedding = embMid n := Function.Embedding.ext fun _ ↦ rfl
  have hfSucc (x : Fin n) : fSucc x = x.succ := rfl
  refine ⟨ι, fun V ↦ ?_⟩
  obtain ⟨u, rfl⟩ := frameSpan_toFullRankFrame_surjective V
  dsimp only
  rw [← frameSpan_buStepFrame n u, extPowerGrassmann_frameSpan, extPowerGrassmann_frameSpan,
    extPowerGrassmann_frameSpan, ← frameSpan_blockSumFrame, ← frameSpan_embedFrame ι,
    coe_frameSpan, coe_frameSpan, coe_toFullRankFrame, coe_toFullRankFrame]
  -- Show the range of `extFrame (m + 1) (buStepFrame n u)` equals the range of the embedded frame.
  have hRowL (I₀ : Fin (n.choose (m + 1))) :
      let I := kSubsetEquiv (m + 1) (n + 1)
        ⟨((kSubsetEquiv (m + 1) n).symm I₀).1.map fSucc.toEmbedding, by
          rw [Finset.card_map, ((kSubsetEquiv (m + 1) n).symm I₀).2]⟩
      (extFrame (m + 1) (buStepFrame n u)).1 I =
        (embedFrame ι (blockSumFrame (extFrame (m + 1) u) (extFrame m u))).1
          (Fin.castAdd _ I₀) := by
    intro I; ext J
    simp only [extFrame_apply, compoundMatrix_apply, embedFrame]
    set sI := (kSubsetEquiv (m + 1) n).symm I₀
    have hIord (a : Fin (m + 1)) :
        ((kSubsetEquiv (m + 1) (n + 1)).symm I).1.orderEmbOfFin
          ((kSubsetEquiv (m + 1) (n + 1)).symm I).2 a = (sI.1.orderEmbOfFin sI.2 a).succ := by
      have h1 := hord_map fSucc sI.1 sI.2 (by rw [Finset.card_map, sI.2]) a
      simpa only [I, Equiv.symm_apply_apply, hfSucc] using h1
    by_cases hJ : J ∈ range ι
    · rcases hJ with ⟨k, rfl⟩
      rw [extendByZero_apply_of_mem]
      refine Fin.addCases (fun J₀ ↦ ?_) (fun J₀ ↦ ?_) k
      · simp only [blockSumFrame, Fin.addCases_left,
          Function.ExtendByZero.linearMap_apply_of_injective ℂ (Fin.castAdd_injective _ _),
          extFrame_apply, compoundMatrix_apply]
        congr 1; ext a b
        simp only [Matrix.submatrix_apply, Matrix.of_apply, hIord a, buStepFrame, Fin.cons_succ]
        set t := (kSubsetEquiv (m + 1) (2 * (n + 1))).symm (ι (Fin.castAdd _ J₀))
        have hJord : t.1.orderEmbOfFin t.2 b = embMid n
            (((kSubsetEquiv (m + 1) (2 * n)).symm J₀).1.orderEmbOfFin
              ((kSubsetEquiv (m + 1) (2 * n)).symm J₀).2 b) := by
          have h1 := hord_map fMid ((kSubsetEquiv (m + 1) (2 * n)).symm J₀).1
            ((kSubsetEquiv (m + 1) (2 * n)).symm J₀).2
            (by rw [Finset.card_map, ((kSubsetEquiv (m + 1) (2 * n)).symm J₀).2]) b
          simpa only [t, hιL, hembL, Equiv.symm_apply_apply, hfMid, hfMidEmb] using h1
        rw [hJord, extendByZero_apply_of_mem]
      · simp only [blockSumFrame, Fin.addCases_left]
        rw [Function.ExtendByZero.linearMap_apply_of_notMem_range ℂ _ (by
          rintro ⟨r, hr⟩; have := congrArg Fin.val hr; simp at this; omega)]
        refine Matrix.det_eq_zero_of_column_eq_zero 0 fun a ↦ ?_
        simp only [Matrix.submatrix_apply, Matrix.of_apply, hIord a, buStepFrame, Fin.cons_succ]
        set t := (kSubsetEquiv (m + 1) (2 * (n + 1))).symm (ι (Fin.natAdd _ J₀))
        have hJ0 : t.1.orderEmbOfFin t.2 0 = 0 := by
          have h1 := (hord_ins fMid (fun x ↦ by change (0 : ℕ) < x.1 + 1; omega)
            ((kSubsetEquiv m (2 * n)).symm J₀).1 ((kSubsetEquiv m (2 * n)).symm J₀).2
            (by rw [Finset.card_insert_of_notMem (by
                  simp only [Finset.mem_map, not_exists, not_and]
                  intro x _ h; exact embMid_ne_zero n x h),
                Finset.card_map, ((kSubsetEquiv m (2 * n)).symm J₀).2])).1
          simpa only [t, hιR, hembR, Equiv.symm_apply_apply, hfMidEmb] using h1
        rw [hJ0]
        exact Function.ExtendByZero.linearMap_apply_of_notMem_range ℂ _ (by
          rintro ⟨x, hx⟩; exact embMid_ne_zero n x hx)
    · rw [Function.ExtendByZero.linearMap_apply_of_notMem_range ℂ _ hJ]
      set sJ := (kSubsetEquiv (m + 1) (2 * (n + 1))).symm J
      -- Since `J ∉ range ι`, either `0 ∈ sJ` or `last ∈ sJ`; either gives a zero column!
      have hex : ∃ b : Fin (m + 1), sJ.1.orderEmbOfFin sJ.2 b ∉ range (embMid n) := by
        by_contra hall; push Not at hall
        let sJ0 : Finset (Fin (2 * n)) := Finset.univ.image fun b : Fin (m + 1) ↦ (hall b).choose
        have hmap : sJ0.map (embMid n) = sJ.1 := by
          ext y; simp only [Finset.mem_map, sJ0, Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨x, ⟨b, rfl⟩, rfl⟩
            rw [(hall b).choose_spec]; exact Finset.orderEmbOfFin_mem sJ.1 sJ.2 b
          · intro hy
            let b := (sJ.1.orderIsoOfFin sJ.2).symm ⟨y, hy⟩
            have hb : sJ.1.orderEmbOfFin sJ.2 b = y :=
              congrArg Subtype.val ((sJ.1.orderIsoOfFin sJ.2).apply_symm_apply ⟨y, hy⟩)
            exact ⟨(hall b).choose, ⟨b, rfl⟩, (hall b).choose_spec.trans hb⟩
        have hcard : sJ0.card = m + 1 := by
          have := congrArg Finset.card hmap; rwa [Finset.card_map, sJ.2] at this
        apply hJ
        refine ⟨Fin.castAdd _ (kSubsetEquiv (m + 1) (2 * n) ⟨sJ0, hcard⟩), ?_⟩
        rw [hιL, hembL, Equiv.symm_apply_apply]
        have hsub : (⟨sJ0.map (embMid n), by rw [Finset.card_map, hcard]⟩ :
            {s : Finset (Fin (2 * (n + 1))) // s.card = m + 1}) = sJ := Subtype.ext hmap
        rw [hsub]; exact (kSubsetEquiv (m + 1) (2 * (n + 1))).apply_symm_apply J
      obtain ⟨b, hb⟩ := hex
      refine Matrix.det_eq_zero_of_column_eq_zero b fun a ↦ ?_
      simp only [Matrix.submatrix_apply, Matrix.of_apply, hIord a, buStepFrame, Fin.cons_succ]
      exact Function.ExtendByZero.linearMap_apply_of_notMem_range ℂ _ hb
  have hRowR (I₀ : Fin (n.choose m)) :
      let I := kSubsetEquiv (m + 1) (n + 1)
        ⟨insert 0 (((kSubsetEquiv m n).symm I₀).1.map fSucc.toEmbedding), by
          rw [Finset.card_insert_of_notMem (by
                simp only [Finset.mem_map, not_exists, not_and]
                intro x _ h; exact Fin.succ_ne_zero x h),
            Finset.card_map, ((kSubsetEquiv m n).symm I₀).2]⟩
      (extFrame (m + 1) (buStepFrame n u)).1 I =
        (embedFrame ι (blockSumFrame (extFrame (m + 1) u) (extFrame m u))).1
          (Fin.natAdd _ I₀) := by
    intro I; ext J
    simp only [extFrame_apply, compoundMatrix_apply, embedFrame]
    set sI := (kSubsetEquiv m n).symm I₀
    have hI01 := hord_ins fSucc (fun x ↦ Fin.succ_pos x) sI.1 sI.2
      (by rw [Finset.card_insert_of_notMem (by
            simp only [Finset.mem_map, not_exists, not_and]
            intro x _ h; exact Fin.succ_ne_zero x h),
        Finset.card_map, sI.2])
    have hI0 : ((kSubsetEquiv (m + 1) (n + 1)).symm I).1.orderEmbOfFin
        ((kSubsetEquiv (m + 1) (n + 1)).symm I).2 0 = 0 := by
      simpa only [I, Equiv.symm_apply_apply] using hI01.1
    have hIs (a : Fin m) : ((kSubsetEquiv (m + 1) (n + 1)).symm I).1.orderEmbOfFin
        ((kSubsetEquiv (m + 1) (n + 1)).symm I).2 a.succ = (sI.1.orderEmbOfFin sI.2 a).succ := by
      simpa only [I, Equiv.symm_apply_apply, hfSucc] using hI01.2 a
    by_cases hJ : J ∈ range ι
    · rcases hJ with ⟨k, rfl⟩
      rw [extendByZero_apply_of_mem]
      refine Fin.addCases (fun J₀ ↦ ?_) (fun J₀ ↦ ?_) k
      · simp only [blockSumFrame, Fin.addCases_right]
        rw [Function.ExtendByZero.linearMap_apply_of_notMem_range ℂ _ (by
          rintro ⟨r, hr⟩; have := congrArg Fin.val hr; simp at this; omega)]
        refine Matrix.det_eq_zero_of_row_eq_zero 0 fun b ↦ ?_
        simp only [Matrix.submatrix_apply, Matrix.of_apply, hI0, buStepFrame, Fin.cons_zero,
          Pi.single_apply]
        set t := (kSubsetEquiv (m + 1) (2 * (n + 1))).symm (ι (Fin.castAdd _ J₀))
        have hne0 : t.1.orderEmbOfFin t.2 b ≠ 0 := by
          intro h0
          have hmem := Finset.orderEmbOfFin_mem t.1 t.2 b
          rw [h0] at hmem
          simp only [t, hιL, hembL, Equiv.symm_apply_apply, Finset.mem_map] at hmem
          obtain ⟨x, _, hx⟩ := hmem
          exact embMid_ne_zero n x hx
        exact ite_eq_right_iff.mpr fun h ↦ absurd h hne0
      · simp only [blockSumFrame, Fin.addCases_right,
          Function.ExtendByZero.linearMap_apply_of_injective ℂ (Fin.natAdd_injective _ _),
          extFrame_apply, compoundMatrix_apply]
        set t := (kSubsetEquiv (m + 1) (2 * (n + 1))).symm (ι (Fin.natAdd _ J₀))
        have hJ01 := hord_ins fMid (fun x ↦ by change (0 : ℕ) < x.1 + 1; omega)
          ((kSubsetEquiv m (2 * n)).symm J₀).1 ((kSubsetEquiv m (2 * n)).symm J₀).2
          (by rw [Finset.card_insert_of_notMem (by
                simp only [Finset.mem_map, not_exists, not_and]
                intro x _ h; exact embMid_ne_zero n x h),
              Finset.card_map, ((kSubsetEquiv m (2 * n)).symm J₀).2])
        have hJ0 : t.1.orderEmbOfFin t.2 0 = 0 := by
          simpa only [t, hιR, hembR, Equiv.symm_apply_apply, hfMidEmb] using hJ01.1
        have hJs (b : Fin m) : t.1.orderEmbOfFin t.2 b.succ = embMid n
            (((kSubsetEquiv m (2 * n)).symm J₀).1.orderEmbOfFin
              ((kSubsetEquiv m (2 * n)).symm J₀).2 b) := by
          simpa only [t, hιR, hembR, Equiv.symm_apply_apply, hfMid, hfMidEmb] using hJ01.2 b
        rw [Matrix.det_succ_row_zero, Finset.sum_eq_single (0 : Fin (m + 1))]
        · simp only [Fin.val_zero, pow_zero, one_mul, Matrix.submatrix_apply, Matrix.of_apply,
            hI0, hJ0, buStepFrame, Fin.cons_zero, Pi.single_eq_same, one_mul]
          congr 1; ext a b
          simp only [Matrix.submatrix_apply, Matrix.of_apply, Fin.succAbove_zero, hIs a, hJs b,
            Fin.cons_succ, extendByZero_apply_of_mem]
          rfl
        · intro b _ hb0
          have hne0 : t.1.orderEmbOfFin t.2 b ≠ 0 := by
            obtain ⟨b', rfl⟩ := Fin.exists_succ_eq.mpr hb0
            rw [hJs b']; exact embMid_ne_zero n _
          simp only [Matrix.submatrix_apply, Matrix.of_apply, hI0, buStepFrame, Fin.cons_zero,
            Pi.single_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hne0, mul_zero, zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Function.ExtendByZero.linearMap_apply_of_notMem_range ℂ _ hJ]
      set sJ := (kSubsetEquiv (m + 1) (2 * (n + 1))).symm J
      by_cases h0J : (0 : Fin (2 * (n + 1))) ∈ sJ.1
      · -- Since `0 ∈ sJ.1` and `J ∉ range ι`, some non-zero element of `sJ.1` must be `last`!
        have hex : ∃ b : Fin (m + 1), sJ.1.orderEmbOfFin sJ.2 b ≠ 0 ∧
            sJ.1.orderEmbOfFin sJ.2 b ∉ range (embMid n) := by
          by_contra hall; push Not at hall
          have h0_at_0 : sJ.1.orderEmbOfFin sJ.2 0 = 0 := by
            let b := (sJ.1.orderIsoOfFin sJ.2).symm ⟨0, h0J⟩
            have hb : sJ.1.orderEmbOfFin sJ.2 b = 0 :=
              congrArg Subtype.val ((sJ.1.orderIsoOfFin sJ.2).apply_symm_apply ⟨0, h0J⟩)
            exact le_antisymm
              (hb ▸ (sJ.1.orderEmbOfFin sJ.2).monotone (Fin.zero_le b)) (Fin.zero_le _)
          have hall' (b : Fin m) : sJ.1.orderEmbOfFin sJ.2 b.succ ∈ range (embMid n) :=
            hall b.succ (by
              intro h; have h1 := (sJ.1.orderEmbOfFin sJ.2).injective (h.trans h0_at_0.symm)
              exact Fin.succ_ne_zero b h1)
          let sJ0 : Finset (Fin (2 * n)) := Finset.univ.image fun b : Fin m ↦ (hall' b).choose
          have hmap : insert (0 : Fin (2 * (n + 1))) (sJ0.map (embMid n)) = sJ.1 := by
            ext y; simp only [Finset.mem_insert, Finset.mem_map, sJ0, Finset.mem_image,
              Finset.mem_univ, true_and]
            constructor
            · rintro (rfl | ⟨x, ⟨b, rfl⟩, rfl⟩)
              · exact h0J
              · rw [(hall' b).choose_spec]; exact Finset.orderEmbOfFin_mem sJ.1 sJ.2 b.succ
            · intro hy
              by_cases hy0 : y = 0
              · exact Or.inl hy0
              · right
                let b := (sJ.1.orderIsoOfFin sJ.2).symm ⟨y, hy⟩
                have hb : sJ.1.orderEmbOfFin sJ.2 b = y :=
                  congrArg Subtype.val ((sJ.1.orderIsoOfFin sJ.2).apply_symm_apply ⟨y, hy⟩)
                have hb0 : b ≠ 0 := fun h ↦ hy0 (hb.symm.trans (h ▸ h0_at_0))
                obtain ⟨b', hb'⟩ := Fin.exists_succ_eq.mpr hb0
                rw [← hb'] at hb
                exact ⟨(hall' b').choose, ⟨b', rfl⟩, (hall' b').choose_spec.trans hb⟩
          have h0n : (0 : Fin (2 * (n + 1))) ∉ sJ0.map (embMid n) := by
            simp only [Finset.mem_map, not_exists, not_and]
            intro x _ hx; exact embMid_ne_zero n x hx
          have hcard : sJ0.card = m := by
            have := congrArg Finset.card hmap
            rw [Finset.card_insert_of_notMem h0n, Finset.card_map, sJ.2] at this; omega
          apply hJ
          refine ⟨Fin.natAdd _ (kSubsetEquiv m (2 * n) ⟨sJ0, hcard⟩), ?_⟩
          rw [hιR, hembR, Equiv.symm_apply_apply]
          have hsub : (⟨insert 0 (sJ0.map (embMid n)), by
              rw [Finset.card_insert_of_notMem h0n, Finset.card_map, hcard]⟩ :
              {s : Finset (Fin (2 * (n + 1))) // s.card = m + 1}) = sJ := Subtype.ext hmap
          rw [hsub]; exact (kSubsetEquiv (m + 1) (2 * (n + 1))).apply_symm_apply J
        obtain ⟨b, hb0, hbM⟩ := hex
        refine Matrix.det_eq_zero_of_column_eq_zero b fun a ↦ ?_
        simp only [Matrix.submatrix_apply, Matrix.of_apply]
        refine Fin.cases ?_ (fun a' ↦ ?_) a
        · simp only [hI0, buStepFrame, Fin.cons_zero, Pi.single_apply,
            ite_eq_right_iff.mpr fun h ↦ absurd h hb0]
        · simp only [hIs a', buStepFrame, Fin.cons_succ]
          exact Function.ExtendByZero.linearMap_apply_of_notMem_range ℂ _ hbM
      · refine Matrix.det_eq_zero_of_row_eq_zero 0 fun b ↦ ?_
        simp only [Matrix.submatrix_apply, Matrix.of_apply, hI0, buStepFrame, Fin.cons_zero,
          Pi.single_apply]
        exact ite_eq_right_iff.mpr fun h ↦ absurd (h ▸ Finset.orderEmbOfFin_mem sJ.1 sJ.2 b) h0J
  -- Conclude equality of spans from equality of generating sets.
  have hsub : Submodule.span ℂ (range (embedFrame ι
        (blockSumFrame (extFrame (m + 1) u) (extFrame m u))).1) ≤
      Submodule.span ℂ (range (extFrame (m + 1) (buStepFrame n u)).1) := by
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    refine Fin.addCases (fun I₀ ↦ ?_) (fun I₀ ↦ ?_) k
    · rw [← hRowL I₀]; exact Submodule.subset_span ⟨_, rfl⟩
    · rw [← hRowR I₀]; exact Submodule.subset_span ⟨_, rfl⟩
  refine (Submodule.eq_of_le_of_finrank_eq hsub ?_).symm
  have h1 := (frameSpan (embedFrame ι
    (blockSumFrame (extFrame (m + 1) u) (extFrame m u))).toFullRankFrame).2
  have h2 := (frameSpan (extFrame (m + 1) (buStepFrame n u)).toFullRankFrame).2
  rw [coe_frameSpan, coe_toFullRankFrame] at h1 h2
  rw [h1, h2, Nat.choose_succ_succ, add_comm]

end TensorExteriorEmbed

/-! ### 2. Ground Witnesses and Sharpness -/

section GroundAndSharpness

/-- Ground witnesses and sharpness for `GrassmannTensorEmbed`:
1. `GrassmannEquiv id (extPowerGrassmann 1)` holds on `buStage 1`;
2. `GrassmannEmbed` realizes Pascal stabilization `⋀¹ V ⊕ ⋀⁰ V ↪ ⋀¹(buStep 1 V)`;
3. Sharpness: ambient dimension `2 * (1 + 1) = 4 > 2 * 1 + 1 = 3` (strictly proper embedding)
(`\label{prop:sct-gte-ground}`). -/
theorem ground_and_sharpness_grassmannTensorEmbed :
    GrassmannEquiv (id : buStage 1 → buStage 1) (extPowerGrassmann 1 (r := 1) (N := 2)) ∧
      GrassmannEmbed (fun V : buStage 1 ↦ blockSum (extPowerGrassmann 1 V) (extPowerGrassmann 0 V))
        (fun V : buStage 1 ↦ extPowerGrassmann 1 (buStep 1 V)) ∧
      (2 * 1 + 1 < 2 * (1 + 1)) :=
  ⟨grassmannEquiv_extPower_one, grassmannEmbed_extPower_buStep 0 1, by omega⟩

end GroundAndSharpness

end PaperLib.NumberTheory.Iwasawa.SouleChernTower.GrassmannTensorEmbed
