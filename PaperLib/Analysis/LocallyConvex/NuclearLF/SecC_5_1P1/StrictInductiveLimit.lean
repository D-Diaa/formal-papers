/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.InductiveSeminorms

import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Strict Countable Locally Convex Inductive Limits

This module proves Schaefer's theorem on strict countable locally convex inductive limits
(Schaefer, *Topological Vector Spaces*, Ch. II, §6.4):

1. `Seminorm.extend_of_isInducing`: elementary infimal-convolution extension of a continuous
   seminorm along a linear topological embedding `j : E₁ →ₗ[𝕜] E₂` into a polynormable space
   over `𝕜` (`[RCLike 𝕜]`).
2. `StrictInductiveLimit.exists_continuous_seminorm_extension`: extension of any continuous
   seminorm from stage `E n₀` to the inductive limit `L` equipped with the final locally convex
   topology.
3. `StrictInductiveLimit.isEmbedding_inclusions`: every canonical inclusion `ι n₀ : E n₀ → L`
   is a topological embedding.
4. `StrictInductiveLimit.t2Space`: a strict countable inductive limit of Hausdorff locally convex
   spaces is Hausdorff.
5. `StrictInductiveLimit.isClosedEmbedding_inclusions`: if every bonding map `T n : E n → E (n + 1)`
   has closed range, then every canonical inclusion `ι n₀ : E n₀ → L` is a closed embedding.
-/

@[expose] public section

open Filter Set Topology TopologicalSpace
open scoped ComplexOrder NNReal

noncomputable section

/-- **Elementary seminorm extension along a topological embedding**: if `j : E₁ →ₗ[𝕜] E₂` is a
topology-inducing `𝕜`-linear map (`[RCLike 𝕜]`) into a polynormable space `E₂`, then every
continuous seminorm `p₁` on `E₁` extends to a continuous seminorm `p₂` on `E₂` satisfying
`p₂ ∘ j = p₁`. -/
theorem Seminorm.extend_of_isInducing {𝕜 E₁ E₂ : Type*} [RCLike 𝕜]
    [AddCommGroup E₁] [Module 𝕜 E₁] [TopologicalSpace E₁]
    [AddCommGroup E₂] [Module 𝕜 E₂] [TopologicalSpace E₂] [PolynormableSpace 𝕜 E₂]
    {j : E₁ →ₗ[𝕜] E₂} (hj : Topology.IsInducing j)
    {p₁ : Seminorm 𝕜 E₁} (hp₁ : Continuous p₁) :
    ∃ p₂ : Seminorm 𝕜 E₂, Continuous p₂ ∧ p₂.comp j = p₁ := by
  obtain ⟨q, hq_cont, hle⟩ := Seminorm.exists_le_comp_of_isInducing hp₁ hj
  let S (y : E₂) : Set ℝ := Set.range fun x : E₁ ↦ p₁ x + q (y - j x)
  have hne (y : E₂) : (S y).Nonempty := ⟨p₁ 0 + q (y - j 0), 0, rfl⟩
  have hbdd (y : E₂) : BddBelow (S y) := ⟨0, by rintro _ ⟨x, rfl⟩; positivity⟩
  have hval_le (y : E₂) (x : E₁) : sInf (S y) ≤ p₁ x + q (y - j x) :=
    csInf_le (hbdd y) ⟨x, rfl⟩
  have hval_nonneg (y : E₂) : 0 ≤ sInf (S y) :=
    le_csInf (hne y) (by rintro _ ⟨x, rfl⟩; positivity)
  have hval_le_q (y : E₂) : sInf (S y) ≤ q y := by
    simpa [map_zero, sub_zero] using hval_le y 0
  let p₂ : Seminorm 𝕜 E₂ :=
    { toFun y := sInf (S y)
      map_zero' := le_antisymm (by simpa using hval_le_q 0) (hval_nonneg 0)
      add_le' y₁ y₂ := by
        refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        obtain ⟨_, ⟨x₁, rfl⟩, hx₁⟩ := exists_lt_of_csInf_lt (hne y₁)
          (lt_add_of_pos_right _ (half_pos hε))
        obtain ⟨_, ⟨x₂, rfl⟩, hx₂⟩ := exists_lt_of_csInf_lt (hne y₂)
          (lt_add_of_pos_right _ (half_pos hε))
        have htri : p₁ (x₁ + x₂) + q ((y₁ + y₂) - j (x₁ + x₂)) ≤
            (p₁ x₁ + q (y₁ - j x₁)) + (p₁ x₂ + q (y₂ - j x₂)) := by
          have h1 : p₁ (x₁ + x₂) ≤ p₁ x₁ + p₁ x₂ := map_add_le_add p₁ x₁ x₂
          have h2 : q ((y₁ + y₂) - j (x₁ + x₂)) ≤ q (y₁ - j x₁) + q (y₂ - j x₂) := by
            have heq : (y₁ + y₂) - j (x₁ + x₂) = (y₁ - j x₁) + (y₂ - j x₂) := by
              rw [map_add]; abel
            rw [heq]
            exact map_add_le_add q _ _
          linarith
        linarith [hval_le (y₁ + y₂) (x₁ + x₂)]
      neg' y := by
        apply le_antisymm
        · refine le_csInf (hne y) ?_
          rintro _ ⟨x, rfl⟩
          have h1 := hval_le (-y) (-x)
          have heq : -y - j (-x) = -(y - j x) := by rw [map_neg]; abel
          rw [heq, map_neg_eq_map, map_neg_eq_map] at h1
          exact h1
        · refine le_csInf (hne (-y)) ?_
          rintro _ ⟨x, rfl⟩
          have h1 := hval_le y (-x)
          have heq : y - j (-x) = -(-y - j x) := by rw [map_neg]; abel
          rw [heq, map_neg_eq_map, map_neg_eq_map] at h1
          exact h1
      smul' c y := by
        by_cases hc : c = 0
        · subst hc
          simp only [zero_smul, norm_zero, zero_mul]
          exact le_antisymm (by simpa using hval_le_q 0) (hval_nonneg 0)
        · have hcpos : 0 < ‖c‖ := norm_pos_iff.2 hc
          apply le_antisymm
          · rw [← mul_le_mul_iff_right₀ (inv_pos.2 hcpos),
              ← mul_assoc, inv_mul_cancel₀ hcpos.ne', one_mul]
            refine le_csInf (hne y) ?_
            rintro _ ⟨x, rfl⟩
            have h1 := hval_le (c • y) (c • x)
            have heq : c • y - j (c • x) = c • (y - j x) := by rw [map_smul, smul_sub]
            rw [heq, map_smul_eq_mul, map_smul_eq_mul, ← mul_add] at h1
            exact (inv_mul_le_iff₀ hcpos).2 h1
          · refine le_csInf (hne (c • y)) ?_
            rintro _ ⟨x, rfl⟩
            have h1 := hval_le y (c⁻¹ • x)
            have heq : y - j (c⁻¹ • x) = c⁻¹ • (c • y - j x) := by
              rw [map_smul, smul_sub, inv_smul_smul₀ hc]
            rw [heq, map_smul_eq_mul, map_smul_eq_mul, norm_inv, ← mul_add] at h1
            exact (le_inv_mul_iff₀ hcpos).1 h1 }
  have hp₂_cont : Continuous p₂ := by
    have : IsTopologicalAddGroup E₂ :=
      (PolynormableSpace.withSeminorms 𝕜 E₂).isTopologicalAddGroup
    exact Seminorm.continuous_of_le hq_cont hval_le_q
  refine ⟨p₂, hp₂_cont, ?_⟩
  ext x
  change sInf (S (j x)) = p₁ x
  apply le_antisymm
  · simpa [sub_self, map_zero] using hval_le (j x) x
  · refine le_csInf (hne (j x)) ?_
    rintro _ ⟨z, rfl⟩
    have hsub : p₁ x - p₁ z ≤ p₁ (x - z) := by
      have := map_add_le_add p₁ (x - z) z
      rw [sub_add_cancel] at this
      linarith
    have hqsub : p₁ (x - z) ≤ q (j x - j z) := by
      simpa [Seminorm.comp_apply, map_sub] using hle (x - z)
    linarith

namespace StrictInductiveLimit

section Helpers

variable {𝕜 : Type*} [RCLike 𝕜] {E : ℕ → Type*}
  [∀ n, AddCommGroup (E n)] [∀ n, Module 𝕜 (E n)]

/-- Iterated composition `E m →ₗ[𝕜] E (m + d)` of bonding maps. -/
private def transAdd (T : ∀ n, E n →ₗ[𝕜] E (n + 1)) (m : ℕ) :
    ∀ d : ℕ, E m →ₗ[𝕜] E (m + d)
  | 0 => LinearMap.id
  | d + 1 => (T (m + d)).comp (transAdd T m d)

/-- Cast a linear map along an index equality on the codomain. -/
private def castCodomain {m n₁ n₂ : ℕ} (h : n₁ = n₂) (f : E m →ₗ[𝕜] E n₁) : E m →ₗ[𝕜] E n₂ :=
  h ▸ f

/-- Transition map `E m →ₗ[𝕜] E n` for `m ≤ n`, defined via `transAdd` and `Nat.add_sub_cancel'`. -/
private def trans {T : ∀ n, E n →ₗ[𝕜] E (n + 1)} {m n : ℕ} (h : m ≤ n) :
    E m →ₗ[𝕜] E n :=
  castCodomain (Nat.add_sub_cancel' h) (transAdd T m (n - m))

private theorem trans_refl {T : ∀ n, E n →ₗ[𝕜] E (n + 1)} (m : ℕ) :
    trans (T := T) (le_refl m) = LinearMap.id := by
  have heq : ∀ (k : ℕ) (hk : m + k = m),
      castCodomain (E := E) hk (transAdd T m k) = LinearMap.id := by
    intro k hk
    have hk0 : k = 0 := by omega
    subst hk0
    rfl
  exact heq (m - m) (Nat.add_sub_cancel' (le_refl m))

private theorem trans_step {T : ∀ n, E n →ₗ[𝕜] E (n + 1)} {m k : ℕ} (h : m ≤ k) :
    trans (T := T) (Nat.le_succ_of_le h) = (T k).comp (trans (T := T) h) := by
  have hgen : ∀ (d₁ d₂ : ℕ) (h1 : m + d₁ = k + 1) (h2 : m + d₂ = k),
      castCodomain (E := E) h1 (transAdd T m d₁) =
        (T k).comp (castCodomain (E := E) h2 (transAdd T m d₂)) := by
    intro d₁ d₂ h1 h2
    have hd : d₁ = d₂ + 1 := by omega
    subst hd
    subst h2
    rfl
  exact hgen (k + 1 - m) (k - m)
    (Nat.add_sub_cancel' (Nat.le_succ_of_le h)) (Nat.add_sub_cancel' h)

private theorem comp_trans {L : Type*} [AddCommGroup L] [Module 𝕜 L]
    {T : ∀ n, E n →ₗ[𝕜] E (n + 1)}
    (ι : ∀ n, E n →ₗ[𝕜] L) (hcompat : ∀ n, (ι (n + 1)).comp (T n) = ι n)
    {m n : ℕ} (h : m ≤ n) :
    (ι n).comp (trans (T := T) h) = ι m := by
  induction h with
  | refl => rw [trans_refl, LinearMap.comp_id]
  | @step k hk ih =>
    rw [trans_step hk, ← LinearMap.comp_assoc, hcompat k, ih]

variable [∀ n, TopologicalSpace (E n)]

private theorem continuous_trans {T : ∀ n, E n →ₗ[𝕜] E (n + 1)}
    (hT : ∀ n, Topology.IsInducing (T n)) {m n : ℕ} (h : m ≤ n) :
    Continuous (trans (T := T) h) := by
  induction h with
  | refl =>
    rw [trans_refl]
    exact continuous_id
  | @step k hk ih =>
    rw [trans_step hk]
    exact (hT k).continuous.comp ih

private theorem isClosed_range_trans {L : Type*} [AddCommGroup L] [Module 𝕜 L]
    {T : ∀ n, E n →ₗ[𝕜] E (n + 1)}
    (hT : ∀ n, Topology.IsInducing (T n))
    (hTclosed : ∀ n, IsClosed (Set.range (T n)))
    (ι : ∀ n, E n →ₗ[𝕜] L) (hcompat : ∀ n, (ι (n + 1)).comp (T n) = ι n)
    (hinj : ∀ n, Function.Injective (ι n))
    {m n : ℕ} (h : m ≤ n) :
    IsClosed (Set.range (trans (T := T) h)) := by
  induction h with
  | refl =>
    rw [trans_refl]
    have : Set.range (LinearMap.id : E m →ₗ[𝕜] E m) = Set.univ := Set.range_id
    rw [this]
    exact isClosed_univ
  | @step k hk ih =>
    have hTinj : Function.Injective (T k) := by
      intro u v huv
      apply hinj k
      have h1 := congrArg (fun f : E k →ₗ[𝕜] L ↦ f u) (hcompat k)
      have h2 := congrArg (fun f : E k →ₗ[𝕜] L ↦ f v) (hcompat k)
      simp only [LinearMap.comp_apply] at h1 h2
      rw [← h1, ← h2, huv]
    have hce : Topology.IsClosedEmbedding (T k) := ⟨⟨hT k, hTinj⟩, hTclosed k⟩
    rw [trans_step hk, LinearMap.coe_comp, Set.range_comp]
    exact hce.isClosedMap _ ih

end Helpers

variable {𝕜 : Type*} [RCLike 𝕜] {E : ℕ → Type*}
  [∀ n, AddCommGroup (E n)] [∀ n, Module 𝕜 (E n)] [∀ n, Module ℝ (E n)]
  [∀ n, IsScalarTower ℝ 𝕜 (E n)]
  [∀ n, TopologicalSpace (E n)] [∀ n, IsTopologicalAddGroup (E n)]
  [∀ n, ContinuousSMul 𝕜 (E n)] [∀ n, LocallyConvexSpace ℝ (E n)]
  {L : Type*} [AddCommGroup L] [Module 𝕜 L] [Module ℝ L] [IsScalarTower ℝ 𝕜 L]

/-- **Seminorm extension in a strict countable locally convex inductive limit**: every continuous
seminorm `p₀` on stage `E n₀` extends to a continuous seminorm `P` on the inductive limit `L`
equipped with the final locally convex topology. -/
theorem exists_continuous_seminorm_extension
    (T : ∀ n, E n →ₗ[𝕜] E (n + 1)) (hT : ∀ n, Topology.IsInducing (T n))
    (ι : ∀ n, E n →ₗ[𝕜] L) (hcompat : ∀ n, (ι (n + 1)).comp (T n) = ι n)
    (hinj : ∀ n, Function.Injective (ι n)) (hcover : ∀ y : L, ∃ n x, ι n x = y)
    (n₀ : ℕ) {p₀ : Seminorm 𝕜 (E n₀)} (hp₀ : Continuous p₀) :
    let _ := TauCeti.finalLocallyConvexTopology fun n ↦ (ι n).restrictScalars ℝ
    ∃ P : Seminorm 𝕜 L, Continuous P ∧ P.comp (ι n₀) = p₀ := by
  have hstep : ∀ (n : ℕ) (p : Seminorm 𝕜 (E n)), Continuous p →
      ∃ p' : Seminorm 𝕜 (E (n + 1)), Continuous p' ∧ p'.comp (T n) = p := by
    intro n p hp
    have : ContinuousSMul ℝ (E (n + 1)) := IsScalarTower.continuousSMul 𝕜
    let _ : LocallyConvexSpace 𝕜 (E (n + 1)) := LocallyConvexSpace.of_real
    let _ : PolynormableSpace 𝕜 (E (n + 1)) := LocallyConvexSpace.toPolynormableSpace
    exact Seminorm.extend_of_isInducing (hT n) hp
  let qPair : ∀ n : ℕ, { p : Seminorm 𝕜 (E n) // Continuous p } :=
    Nat.rec
      (if h : 0 ≤ n₀ then
        ⟨p₀.comp (trans (T := T) h), hp₀.comp (continuous_trans hT h)⟩
      else ⟨0, continuous_const⟩)
      (fun n ih ↦
        if h : n + 1 ≤ n₀ then
          ⟨p₀.comp (trans (T := T) h), hp₀.comp (continuous_trans hT h)⟩
        else
          ⟨(hstep n ih.1 ih.2).choose, (hstep n ih.1 ih.2).choose_spec.1⟩)
  have hq_le : ∀ (n : ℕ) (h : n ≤ n₀), (qPair n).1 = p₀.comp (trans (T := T) h) := by
    intro n h
    cases n with
    | zero => exact congrArg Subtype.val (dite_eq_left h)
    | succ k => exact congrArg Subtype.val (dite_eq_left h)
  have hq_n₀ : (qPair n₀).1 = p₀ := by
    rw [hq_le n₀ (le_refl n₀), trans_refl, Seminorm.comp_id]
  have hq_step : ∀ n : ℕ, (qPair (n + 1)).1.comp (T n) = (qPair n).1 := by
    intro n
    by_cases h : n + 1 ≤ n₀
    · rw [hq_le (n + 1) h, hq_le n (Nat.le_of_succ_le h)]
      ext x
      simp only [Seminorm.comp_apply]
      congr 1
      apply hinj n₀
      have h1 := congrArg (fun f : E (n + 1) →ₗ[𝕜] L ↦ f (T n x)) (comp_trans ι hcompat h)
      have h2 := congrArg (fun f : E n →ₗ[𝕜] L ↦ f x) (comp_trans ι hcompat (Nat.le_of_succ_le h))
      have h3 := congrArg (fun f : E n →ₗ[𝕜] L ↦ f x) (hcompat n)
      simp only [LinearMap.comp_apply] at h1 h2 h3
      rw [h1, h2, h3]
    · have hspec := (hstep n (qPair n).1 (qPair n).2).choose_spec.2
      have hval : (qPair (n + 1)).1 = (hstep n (qPair n).1 (qPair n).2).choose :=
        congrArg Subtype.val (dite_eq_right h)
      rw [hval]
      exact hspec
  have hq_trans : ∀ {m n : ℕ} (h : m ≤ n), (qPair n).1.comp (trans (T := T) h) = (qPair m).1 := by
    intro m n h
    induction h with
    | refl => rw [trans_refl, Seminorm.comp_id]
    | @step k hk ih =>
      ext x
      rw [Seminorm.comp_apply, trans_step hk, LinearMap.comp_apply]
      have h1 := congrArg (fun r : Seminorm 𝕜 _ ↦ r (trans (T := T) hk x)) (hq_step k)
      have h2 := congrArg (fun r : Seminorm 𝕜 _ ↦ r x) ih
      simpa [Seminorm.comp_apply] using h1.trans h2
  have hwelldef : ∀ {n m : ℕ} {x : E n} {y : E m},
      ι n x = ι m y → (qPair n).1 x = (qPair m).1 y := by
    intro n m x y hxy
    wlog hnm : n ≤ m generalizing n m x y
    · exact (this hxy.symm (le_of_not_ge hnm)).symm
    have htx : trans (T := T) hnm x = y := by
      apply hinj m
      have h1 := congrArg (fun f : E n →ₗ[𝕜] L ↦ f x) (comp_trans ι hcompat hnm)
      simpa [LinearMap.comp_apply, hxy] using h1
    rw [← htx]
    exact (congrArg (fun r : Seminorm 𝕜 _ ↦ r x) (hq_trans hnm)).symm
  have hpair : ∀ y₁ y₂ : L, ∃ (m : ℕ) (x₁ x₂ : E m), ι m x₁ = y₁ ∧ ι m x₂ = y₂ := by
    intro y₁ y₂
    obtain ⟨n₁, x₁, rfl⟩ := hcover y₁
    obtain ⟨n₂, x₂, rfl⟩ := hcover y₂
    let m := max n₁ n₂
    refine ⟨m, trans (T := T) (le_max_left n₁ n₂) x₁,
      trans (T := T) (le_max_right n₁ n₂) x₂, ?_, ?_⟩
    · exact congrArg (fun f : E n₁ →ₗ[𝕜] L ↦ f x₁) (comp_trans ι hcompat (le_max_left n₁ n₂))
    · exact congrArg (fun f : E n₂ →ₗ[𝕜] L ↦ f x₂) (comp_trans ι hcompat (le_max_right n₁ n₂))
  let Pval (y : L) : ℝ := (qPair (hcover y).choose).1 (hcover y).choose_spec.choose
  have hPval_eq : ∀ (n : ℕ) (x : E n), Pval (ι n x) = (qPair n).1 x := fun n x ↦
    hwelldef (hcover (ι n x)).choose_spec.choose_spec
  let P : Seminorm 𝕜 L :=
    { toFun := Pval
      map_zero' := by
        have h0 : (0 : L) = ι 0 0 := (map_zero (ι 0)).symm
        rw [h0, hPval_eq, map_zero]
      add_le' y₁ y₂ := by
        obtain ⟨m, x₁, x₂, rfl, rfl⟩ := hpair y₁ y₂
        rw [← map_add, hPval_eq, hPval_eq, hPval_eq]
        exact map_add_le_add (qPair m).1 x₁ x₂
      neg' y := by
        obtain ⟨m, x, rfl⟩ := hcover y
        rw [← map_neg, hPval_eq, hPval_eq, map_neg_eq_map]
      smul' c y := by
        obtain ⟨m, x, rfl⟩ := hcover y
        rw [← map_smul, hPval_eq, hPval_eq, map_smul_eq_mul] }
  have hP_comp : ∀ n : ℕ, P.comp (ι n) = (qPair n).1 := fun n ↦ by
    ext x
    exact hPval_eq n x
  refine ⟨P, ?_, ?_⟩
  · exact (TauCeti.FinalLocallyConvexTopology.continuous_seminorm_iff ι P).2 fun n ↦ by
      rw [hP_comp n]
      exact (qPair n).2
  · rw [hP_comp n₀, hq_n₀]

/-- Every step `E n₀` of a strict countable locally convex inductive limit embeds topologically
into the inductive limit `L`. -/
theorem isEmbedding_inclusions
    (T : ∀ n, E n →ₗ[𝕜] E (n + 1)) (hT : ∀ n, Topology.IsInducing (T n))
    (ι : ∀ n, E n →ₗ[𝕜] L) (hcompat : ∀ n, (ι (n + 1)).comp (T n) = ι n)
    (hinj : ∀ n, Function.Injective (ι n)) (hcover : ∀ y : L, ∃ n x, ι n x = y) (n₀ : ℕ) :
    @Topology.IsEmbedding (E n₀) L inferInstance
      (TauCeti.finalLocallyConvexTopology fun n ↦ (ι n).restrictScalars ℝ) (ι n₀) := by
  let tL := TauCeti.finalLocallyConvexTopology fun n ↦ (ι n).restrictScalars ℝ
  let _ : TopologicalSpace L := tL
  let _ : ContinuousSMul 𝕜 L := TauCeti.FinalLocallyConvexTopology.continuousSMul ι
  let _ : PolynormableSpace 𝕜 L := TauCeti.FinalLocallyConvexTopology.polynormableSpace ι
  have : ContinuousSMul ℝ (E n₀) := IsScalarTower.continuousSMul 𝕜
  let _ : LocallyConvexSpace 𝕜 (E n₀) := LocallyConvexSpace.of_real
  let _ : PolynormableSpace 𝕜 (E n₀) := LocallyConvexSpace.toPolynormableSpace
  have hcont : Continuous (ι n₀) :=
    TauCeti.FinalLocallyConvexTopology.continuous (fun n ↦ (ι n).restrictScalars ℝ) n₀
  have hind : Topology.IsInducing (ι n₀) := by
    rw [LinearMap.isInducing_iff_withSeminorms_comp (PolynormableSpace.withSeminorms 𝕜 L) (ι n₀)]
    refine (PolynormableSpace.withSeminorms 𝕜 (E n₀)).congr ?_ ?_
    · rintro ⟨P, hP⟩
      refine ⟨{⟨P.comp (ι n₀), hP.comp hcont⟩}, 1, ?_⟩
      intro x
      simp [SeminormFamily.comp_apply]
    · rintro ⟨p₀, hp₀⟩
      obtain ⟨P, hP, hPcomp⟩ :=
        exists_continuous_seminorm_extension T hT ι hcompat hinj hcover n₀ hp₀
      refine ⟨{⟨P, hP⟩}, 1, ?_⟩
      intro x
      have hx : P (ι n₀ x) = p₀ x := congrArg (fun r : Seminorm 𝕜 _ ↦ r x) hPcomp
      simp [SeminormFamily.comp_apply, hx]
  exact ⟨hind, hinj n₀⟩

/-- A strict countable locally convex inductive limit of Hausdorff spaces is Hausdorff. -/
theorem t2Space [∀ n, T2Space (E n)]
    (T : ∀ n, E n →ₗ[𝕜] E (n + 1)) (hT : ∀ n, Topology.IsInducing (T n))
    (ι : ∀ n, E n →ₗ[𝕜] L) (hcompat : ∀ n, (ι (n + 1)).comp (T n) = ι n)
    (hinj : ∀ n, Function.Injective (ι n)) (hcover : ∀ y : L, ∃ n x, ι n x = y) :
    @T2Space L (TauCeti.finalLocallyConvexTopology fun n ↦ (ι n).restrictScalars ℝ) := by
  let tL := TauCeti.finalLocallyConvexTopology fun n ↦ (ι n).restrictScalars ℝ
  let _ : TopologicalSpace L := tL
  let _ : ContinuousSMul 𝕜 L := TauCeti.FinalLocallyConvexTopology.continuousSMul ι
  let _ : PolynormableSpace 𝕜 L := TauCeti.FinalLocallyConvexTopology.polynormableSpace ι
  refine ⟨fun y₁ y₂ hne ↦ ?_⟩
  have hsub_ne : y₁ - y₂ ≠ 0 := sub_ne_zero.2 hne
  obtain ⟨n₀, x, hx⟩ := hcover (y₁ - y₂)
  have hx0 : x ≠ 0 := fun h0 ↦ hsub_ne (by rw [← hx, h0, map_zero])
  have : ContinuousSMul ℝ (E n₀) := IsScalarTower.continuousSMul 𝕜
  let _ : LocallyConvexSpace 𝕜 (E n₀) := LocallyConvexSpace.of_real
  obtain ⟨φ, hφ⟩ := RCLike.geometric_hahn_banach_point_point (𝕜 := 𝕜) hx0
  have hφx : φ x ≠ 0 := by
    intro h0
    rw [h0, map_zero, map_zero, map_zero] at hφ
    exact lt_irrefl (0 : ℝ) hφ
  let p₀ : Seminorm 𝕜 (E n₀) := (normSeminorm 𝕜 𝕜).comp φ.toLinearMap
  have hp₀ : Continuous p₀ := continuous_norm.comp φ.continuous
  obtain ⟨P, hP, hPcomp⟩ :=
    exists_continuous_seminorm_extension T hT ι hcompat hinj hcover n₀ hp₀
  have hPpos : 0 < P (y₁ - y₂) := by
    rw [← hx]
    have heq : P (ι n₀ x) = ‖φ x‖ := by
      simpa [p₀, Seminorm.comp_apply] using congrArg (fun r : Seminorm 𝕜 _ ↦ r x) hPcomp
    rw [heq]
    exact norm_pos_iff.2 hφx
  let r := P (y₁ - y₂) / 2
  have hr : 0 < r := half_pos hPpos
  let U₁ := {z : L | P (z - y₁) < r}
  let U₂ := {z : L | P (z - y₂) < r}
  have hU₁ : IsOpen U₁ := isOpen_lt (hP.comp (continuous_id.sub continuous_const)) continuous_const
  have hU₂ : IsOpen U₂ := isOpen_lt (hP.comp (continuous_id.sub continuous_const)) continuous_const
  refine ⟨U₁, U₂, hU₁, hU₂, by simpa [U₁, Set.mem_ofPred_eq] using hr,
    by simpa [U₂, Set.mem_ofPred_eq] using hr, ?_⟩
  rw [Set.disjoint_left]
  intro z hz₁ hz₂
  have htri : P (y₁ - y₂) ≤ P (z - y₁) + P (z - y₂) := by
    have heq : y₁ - y₂ = -(z - y₁) + (z - y₂) := by abel
    calc P (y₁ - y₂) = P (-(z - y₁) + (z - y₂)) := by rw [heq]
      _ ≤ P (-(z - y₁)) + P (z - y₂) := map_add_le_add P _ _
      _ = P (z - y₁) + P (z - y₂) := by rw [map_neg_eq_map]
  have h1 : P (z - y₁) < r := hz₁
  have h2 : P (z - y₂) < r := hz₂
  linarith [show 2 * r = P (y₁ - y₂) from by ring]

/-- If every bonding map `T n` of a strict countable locally convex inductive limit has closed
range, then every canonical inclusion `ι n₀ : E n₀ → L` is a closed topological embedding. -/
theorem isClosedEmbedding_inclusions
    (T : ∀ n, E n →ₗ[𝕜] E (n + 1)) (hT : ∀ n, Topology.IsInducing (T n))
    (hTclosed : ∀ n, IsClosed (Set.range (T n)))
    (ι : ∀ n, E n →ₗ[𝕜] L) (hcompat : ∀ n, (ι (n + 1)).comp (T n) = ι n)
    (hinj : ∀ n, Function.Injective (ι n)) (hcover : ∀ y : L, ∃ n x, ι n x = y) (n₀ : ℕ) :
    @Topology.IsClosedEmbedding (E n₀) L inferInstance
      (TauCeti.finalLocallyConvexTopology fun n ↦ (ι n).restrictScalars ℝ) (ι n₀) := by
  let tL := TauCeti.finalLocallyConvexTopology fun n ↦ (ι n).restrictScalars ℝ
  let _ : TopologicalSpace L := tL
  let _ : ContinuousSMul 𝕜 L := TauCeti.FinalLocallyConvexTopology.continuousSMul ι
  let _ : LocallyConvexSpace 𝕜 L := TauCeti.FinalLocallyConvexTopology.locallyConvexSpace ι
  refine ⟨isEmbedding_inclusions T hT ι hcompat hinj hcover n₀, ?_⟩
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro y hy
  obtain ⟨m, x, rfl⟩ := hcover y
  have hgt : n₀ ≤ m := by
    by_contra hlt
    have hm : m ≤ n₀ := le_of_not_ge hlt
    refine hy ⟨trans (T := T) hm x, ?_⟩
    exact congrArg (fun f : E m →ₗ[𝕜] L ↦ f x) (comp_trans ι hcompat hm)
  have hx_not : x ∉ (LinearMap.range (trans (T := T) hgt) : Set (E m)) := by
    rintro ⟨z, hz⟩
    refine hy ⟨z, ?_⟩
    have := congrArg (fun f : E n₀ →ₗ[𝕜] L ↦ f z) (comp_trans ι hcompat hgt)
    simpa [LinearMap.comp_apply, hz] using this.symm
  have hclosed_sub : IsClosed (LinearMap.range (trans (T := T) hgt) : Set (E m)) :=
    isClosed_range_trans hT hTclosed ι hcompat hinj hgt
  have : ContinuousSMul ℝ (E m) := IsScalarTower.continuousSMul 𝕜
  have hconv : Convex ℝ (LinearMap.range (trans (T := T) hgt) : Set (E m)) :=
    ((LinearMap.range (trans (T := T) hgt)).restrictScalars ℝ).convex
  obtain ⟨φ, u, hφ_x, hφ_sub⟩ :=
    RCLike.geometric_hahn_banach_point_closed (𝕜 := 𝕜) hconv hclosed_sub hx_not
  have hφ_zero : ∀ z : E n₀, φ (trans (T := T) hgt z) = 0 := by
    intro z
    by_contra hne
    let c : 𝕜 := ((u - 1 : ℝ) : 𝕜) * (φ (trans (T := T) hgt z))⁻¹
    have hmem : trans (T := T) hgt (c • z) ∈ (LinearMap.range (trans (T := T) hgt) : Set (E m)) :=
      ⟨c • z, rfl⟩
    have hlt := hφ_sub _ hmem
    have hval : φ (trans (T := T) hgt (c • z)) = ((u - 1 : ℝ) : 𝕜) := by
      rw [map_smul, map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hne, mul_one]
    rw [hval, RCLike.ofReal_re] at hlt
    linarith
  have hφ_ne : φ x ≠ 0 := by
    intro hx0
    have h0 : (0 : E m) ∈ (LinearMap.range (trans (T := T) hgt) : Set (E m)) := ⟨0, map_zero _⟩
    have hlt := hφ_sub 0 h0
    rw [map_zero, map_zero] at hlt
    rw [hx0, map_zero] at hφ_x
    linarith
  let pm : Seminorm 𝕜 (E m) := (normSeminorm 𝕜 𝕜).comp φ.toLinearMap
  have hpm_cont : Continuous pm := continuous_norm.comp φ.continuous
  obtain ⟨P, hP_cont, hP_comp⟩ :=
    exists_continuous_seminorm_extension T hT ι hcompat hinj hcover m hpm_cont
  have hPx_pos : 0 < P (ι m x) := by
    have heq : P (ι m x) = ‖φ x‖ := by
      simpa [pm, Seminorm.comp_apply] using congrArg (fun r : Seminorm 𝕜 _ ↦ r x) hP_comp
    rw [heq]
    exact norm_pos_iff.2 hφ_ne
  refine Filter.mem_of_superset
    ((isOpen_lt continuous_const hP_cont).mem_nhds hPx_pos) ?_
  rintro w hw ⟨z, rfl⟩
  have hPz : P (ι n₀ z) = 0 := by
    have h1 : ι n₀ z = ι m (trans (T := T) hgt z) :=
      (congrArg (fun f : E n₀ →ₗ[𝕜] L ↦ f z) (comp_trans ι hcompat hgt)).symm
    rw [h1]
    have h2 : P (ι m (trans (T := T) hgt z)) = ‖φ (trans (T := T) hgt z)‖ := by
      simpa [pm, Seminorm.comp_apply] using
        congrArg (fun r : Seminorm 𝕜 _ ↦ r (trans (T := T) hgt z)) hP_comp
    rw [h2, hφ_zero z, norm_zero]
  exact (lt_irrefl (0 : ℝ)) (hPz ▸ hw)

end StrictInductiveLimit
