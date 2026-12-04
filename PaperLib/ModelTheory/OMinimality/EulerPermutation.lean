/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.ModelTheory.OMinimality.EulerCharacteristic

import PaperLib.ModelTheory.OMinimality.EulerFubini
import PaperLib.ModelTheory.OMinimality.RealClosedField
import Mathlib.Topology.Order.IntermediateValue

/-!
# Coordinate Permutation Invariance and Closed Half-Space Vanishing of Euler Characteristic

This module establishes coordinate-swap invariance in `ℝ^2`, arbitrary coordinate permutation
invariance in `ℝ^n`, block-coordinate swap invariance across `ℝ^(m + d)` and `ℝ^(d + m)`, and
vanishing of `TauCeti.realSemialgebraicEulerChar` on every nondegenerate closed affine half-space.
All results are proved unconditionally under standard Lean axioms.

## Main results

* `FirstOrder.Language.realSemialgebraicEulerChar_swap_fin_two`: coordinate swap invariance on
  `ℝ^2`.
* `FirstOrder.Language.realSemialgebraicEulerChar_preimage_perm`: invariance of
  `TauCeti.realSemialgebraicEulerChar` under every coordinate permutation `Equiv.Perm (Fin n)`.
* `FirstOrder.Language.realSemialgebraicEulerChar_blockSwap`: invariance under swapping the `d`- and
  `m`-coordinate blocks between `ℝ^(m + d)` and `ℝ^(d + m)`.
* `FirstOrder.Language.realSemialgebraicEulerChar_halfspace_eq_zero`: every closed affine half-space
  `{w : Fin d → ℝ | ∑ i, u i * w i ≤ c}` with `u ≠ 0` has Euler characteristic `0`.

## References

* Lou van den Dries, *Tame Topology and O-Minimal Structures*, London Mathematical Society
  Lecture Note Series 248, Cambridge University Press, Cambridge, 1998, Chapter 4, §2,
  ISBN 0-521-59838-9.

## Tags

o-minimality, semialgebraic sets, Euler characteristic, coordinate permutation, affine half-space
-/

public section

namespace FirstOrder.Language

open FirstOrder MvPolynomial Set TauCeti Topology

section PermutationsAndHalfspaces

private lemma fin_one_eq_iff {a b : Fin 1 → ℝ} : a = b ↔ a 0 = b 0 :=
  ⟨fun h ↦ h ▸ rfl, fun h ↦ funext fun i ↦ Subsingleton.elim i 0 ▸ h⟩

private lemma fin_one_le_iff {a b : Fin 1 → ℝ} : a ≤ b ↔ a 0 ≤ b 0 := Unique.forall_iff

private lemma fin_one_lt_iff {a b : Fin 1 → ℝ} : a < b ↔ a 0 < b 0 := by
  rw [lt_iff_le_not_ge, lt_iff_le_not_ge, fin_one_le_iff, fin_one_le_iff]

private lemma fin_one_eta (v : Fin 1 → ℝ) : ![v 0] = v := by
  ext i; rw [Fin.eq_zero i]; rfl

private lemma isSemialgebraic_Iio_fin_one (b : Fin 1 → ℝ) : IsSemialgebraic (Set.Iio b) := by
  convert isSemialgebraic_eval_lt (X (0 : Fin 1)) (C (b 0)) using 1
  ext y; simp [Set.mem_Iio, fin_one_lt_iff]

private def swapFinTwo : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun z ↦ z ∘ Equiv.swap 0 1

private lemma swapFinTwo_zero (w : Fin 2 → ℝ) : swapFinTwo w 0 = w 1 := rfl

private lemma tail_swapFinTwo (w : Fin 2 → ℝ) : Fin.tail (swapFinTwo w) = ![w 0] := by
  ext i; rw [Fin.eq_zero i]; rfl

private lemma swapFinTwo_cons_zero (t : Fin 1 → ℝ) (y : Fin 1 → ℝ) :
    (swapFinTwo (Fin.cons (t 0) y)) 0 = y 0 := by simp [swapFinTwo]

private lemma tail_swapFinTwo_cons (t : Fin 1 → ℝ) (y : Fin 1 → ℝ) :
    Fin.tail (swapFinTwo (Fin.cons (t 0) y)) = t := by
  ext i; rw [Fin.eq_zero i]; simp [swapFinTwo, Fin.tail]

private lemma tail_eq_singleton_iff (z : Fin 2 → ℝ) (a : ℝ) :
    Fin.tail z = ![a] ↔ z 1 = a := by
  rw [fin_one_eq_iff]; rfl

private lemma isSemialgebraic_preimage_swapFinTwo {S : Set (Fin 2 → ℝ)} (hS : IsSemialgebraic S) :
    IsSemialgebraic (swapFinTwo ⁻¹' S) := hS.preimage_comp (Equiv.swap 0 1)

private lemma set_tail_singleton_eq {P : (Fin 1 → ℝ) → ℝ → Prop} (a : ℝ) :
    {z : Fin 2 → ℝ | Fin.tail z ∈ ({![a]} : Set (Fin 1 → ℝ)) ∧ P (Fin.tail z) (z 0)} =
      {z : Fin 2 → ℝ | z 1 = a ∧ P ![a] (z 0)} := by
  ext z
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, tail_eq_singleton_iff]
  exact ⟨fun ⟨h1, h0⟩ ↦ ⟨h1, by rwa [← (tail_eq_singleton_iff z a).mpr h1]⟩,
    fun ⟨h1, h0⟩ ↦ ⟨h1, by rwa [(tail_eq_singleton_iff z a).mpr h1]⟩⟩

private lemma set_tail_slice_eq_singleton {U : Set ℝ} {P : (Fin 1 → ℝ) → ℝ → Prop}
    {p : ℝ} (hpU : p ∈ U) :
    {z ∈ {z : Fin 2 → ℝ | Fin.tail z ∈ {v : Fin 1 → ℝ | v 0 ∈ U} ∧ P (Fin.tail z) (z 0)} |
        z 1 = p} =
      {z : Fin 2 → ℝ | z 1 = p ∧ P ![p] (z 0)} := by
  ext z
  simp only [Set.mem_ofPred_eq, Fin.tail]
  exact ⟨fun ⟨⟨_, h0⟩, h1⟩ ↦ ⟨h1, by rwa [← (tail_eq_singleton_iff z p).mpr h1]⟩,
    fun ⟨h1, h0⟩ ↦ ⟨⟨h1 ▸ hpU, by rwa [(tail_eq_singleton_iff z p).mpr h1]⟩, h1⟩⟩

private lemma set_tail_slice_eq_sub {U J : Set ℝ} (hJU : J ⊆ U)
    {P : (Fin 1 → ℝ) → ℝ → Prop} :
    {z ∈ {z : Fin 2 → ℝ | Fin.tail z ∈ {v : Fin 1 → ℝ | v 0 ∈ U} ∧ P (Fin.tail z) (z 0)} |
        z 1 ∈ J} =
      {z : Fin 2 → ℝ | Fin.tail z ∈ {v : Fin 1 → ℝ | v 0 ∈ J} ∧ P (Fin.tail z) (z 0)} := by
  ext z
  simp only [Set.mem_ofPred_eq, Fin.tail]
  exact ⟨fun ⟨⟨_, h0⟩, hJ'⟩ ↦ ⟨hJ', h0⟩, fun ⟨hJ', h0⟩ ↦ ⟨⟨hJU hJ', h0⟩, hJ'⟩⟩

private lemma isSemialgebraic_slice_mem {S₀ : Set (Fin 2 → ℝ)} (hS₀ : IsSemialgebraic S₀)
    {J : Set ℝ} (hBJ : IsSemialgebraic {v : Fin 1 → ℝ | v 0 ∈ J}) :
    IsSemialgebraic {z ∈ S₀ | z 1 ∈ J} := by
  have heq : {z ∈ S₀ | z 1 ∈ J} = S₀ ∩ Fin.tail ⁻¹' {v : Fin 1 → ℝ | v 0 ∈ J} := by
    ext z; simp [Fin.tail]
  exact heq ▸ hS₀.inter hBJ.preimage_tail

private lemma euler_preimage_eq_of_not_isSemialgebraic {n : ℕ} (e : Equiv.Perm (Fin n))
    {S : Set (Fin n → ℝ)} (hS : ¬ IsSemialgebraic S) :
    realSemialgebraicEulerChar ((fun z : Fin n → ℝ ↦ z ∘ e) ⁻¹' S) =
      realSemialgebraicEulerChar S := by
  rw [realSemialgebraicEulerChar_of_not_isSemialgebraic
      (fun h ↦ hS ((isSemialgebraic_preimage_comp_equiv e).mp h)),
    realSemialgebraicEulerChar_of_not_isSemialgebraic hS]

private lemma isOpenIntervalOrRay_image_strict {J : Set ℝ} (hJ : J.IsOpenIntervalOrRay)
    {f : ℝ → ℝ} (hcont : ContinuousOn f J) (hstr : StrictMonoOn f J ∨ StrictAntiOn f J) :
    (f '' J).IsOpenIntervalOrRay := by
  refine isOpenIntervalOrRay_of_isOpen_ordConnected (isOpen_iff_mem_nhds.mpr ?_) ⟨?_⟩
  · rintro _ ⟨x, hxJ, rfl⟩
    obtain ⟨a, b, ⟨hax, hxb⟩, hab⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hJ.isOpen.mem_nhds hxJ)
    let u := (a + x) / 2; let v := (x + b) / 2
    have huv : u < v := by dsimp [u, v]; linarith
    have hIcc_J : Set.Icc u v ⊆ J := fun w hw ↦
      hab ⟨by dsimp [u] at hw; linarith [hw.1], by dsimp [v] at hw; linarith [hw.2]⟩
    have hx_uv : u < x ∧ x < v := ⟨by dsimp [u]; linarith, by dsimp [v]; linarith⟩
    rcases hstr with hmono | hanti
    · exact Filter.mem_of_superset
        (isOpen_Ioo.mem_nhds ⟨hmono (hIcc_J ⟨le_rfl, huv.le⟩) hxJ hx_uv.1,
          hmono hxJ (hIcc_J ⟨huv.le, le_rfl⟩) hx_uv.2⟩)
        (Set.Ioo_subset_Icc_self.trans <|
          (intermediate_value_Icc huv.le (hcont.mono hIcc_J)).trans (Set.image_mono hIcc_J))
    · exact Filter.mem_of_superset
        (isOpen_Ioo.mem_nhds ⟨hanti hxJ (hIcc_J ⟨huv.le, le_rfl⟩) hx_uv.2,
          hanti (hIcc_J ⟨le_rfl, huv.le⟩) hxJ hx_uv.1⟩)
        (Set.Ioo_subset_Icc_self.trans <|
          (intermediate_value_Icc' huv.le (hcont.mono hIcc_J)).trans (Set.image_mono hIcc_J))
  · rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩ y ⟨hy₁, hy₂⟩
    rcases le_total x₁ x₂ with hle | hle
    · have hIcc : Set.Icc x₁ x₂ ⊆ J := hJ.ordConnected.out hx₁ hx₂
      rcases hstr with hmono | hanti
      · exact Set.image_mono hIcc (intermediate_value_Icc hle (hcont.mono hIcc) ⟨hy₁, hy₂⟩)
      · rcases hle.eq_or_lt with rfl | hlt
        · exact ⟨x₁, hx₁, le_antisymm hy₁ hy₂⟩
        · exact False.elim ((hy₁.trans hy₂).not_gt (hanti hx₁ hx₂ hlt))
    · have hIcc : Set.Icc x₂ x₁ ⊆ J := hJ.ordConnected.out hx₂ hx₁
      rcases hstr with hmono | hanti
      · rcases hle.eq_or_lt with rfl | hlt
        · exact ⟨x₂, hx₂, le_antisymm hy₁ hy₂⟩
        · exact False.elim ((hy₁.trans hy₂).not_gt (hmono hx₂ hx₁ hlt))
      · exact Set.image_mono hIcc (intermediate_value_Icc' hle (hcont.mono hIcc) ⟨hy₁, hy₂⟩)

private lemma euler_swap_of_monotonicityPartition {U : Set ℝ} {P : Set ℝ} {𝒥 : Set (Set ℝ)}
    {h : ℝ → ℝ} (hpart : Set.IsContinuousMonotonicityPartition h U P 𝒥)
    {S : Set (Fin 2 → ℝ)} (hS : IsSemialgebraic S) (hSU : ∀ z ∈ S, z 1 ∈ U)
    (hpt : ∀ p ∈ P,
      realSemialgebraicEulerChar (swapFinTwo ⁻¹' {z ∈ S | z 1 = p}) =
        realSemialgebraicEulerChar {z ∈ S | z 1 = p})
    (hint : ∀ J ∈ 𝒥,
      realSemialgebraicEulerChar (swapFinTwo ⁻¹' {z ∈ S | z 1 ∈ J}) =
        realSemialgebraicEulerChar {z ∈ S | z 1 ∈ J}) :
    realSemialgebraicEulerChar (swapFinTwo ⁻¹' S) = realSemialgebraicEulerChar S := by
  classical
  have hm := hpart.isMonotonicityPartition
  let Spt : ℝ → Set (Fin 2 → ℝ) := fun p ↦ {z ∈ S | z 1 = p}
  let Sint : Set ℝ → Set (Fin 2 → ℝ) := fun J ↦ {z ∈ S | z 1 ∈ J}
  have hSpt_semi : ∀ p ∈ hm.finite_points.toFinset, IsSemialgebraic (Spt p) := fun p _ ↦ by
    have heq : Spt p = S ∩ {z : Fin 2 → ℝ | eval z (X 1) = eval z (MvPolynomial.C p)} := by
      ext z; simp [Spt]
    exact heq ▸ hS.inter (isSemialgebraic_eval_eq (X 1) (MvPolynomial.C p))
  have hSint_semi : ∀ J ∈ hm.finite_intervals.toFinset, IsSemialgebraic (Sint J) := fun J hJf ↦ by
    have hJ : J ∈ 𝒥 := hm.finite_intervals.mem_toFinset.mp hJf
    have hBJ := (isSemialgebraic_and_euler_of_isOpenIntervalOrRay
      (hm.isOpenIntervalOrRay_of_mem hJ) (hm.nonempty_of_mem hJ)).1
    have heq : Sint J = S ∩ Fin.tail ⁻¹' {t : Fin 1 → ℝ | t 0 ∈ J} := by
      ext z; simp [Sint, Fin.tail]
    exact heq ▸ hS.inter hBJ.preimage_tail
  have hdisj_pt : (hm.finite_points.toFinset : Set ℝ).PairwiseDisjoint Spt :=
    fun p₁ _ p₂ _ hne ↦ Set.disjoint_left.mpr fun z hz₁ hz₂ ↦ hne (hz₁.2.symm.trans hz₂.2)
  have hdisj_int : (hm.finite_intervals.toFinset : Set (Set ℝ)).PairwiseDisjoint Sint :=
    fun J₁ hJ₁ J₂ hJ₂ hne ↦ Set.disjoint_left.mpr fun z hz₁ hz₂ ↦
      (hm.pairwiseDisjoint (hm.finite_intervals.mem_toFinset.mp hJ₁)
        (hm.finite_intervals.mem_toFinset.mp hJ₂) hne).le_bot ⟨hz₁.2, hz₂.2⟩
  have hdisj_cross : Disjoint (⋃ p ∈ hm.finite_points.toFinset, Spt p)
      (⋃ J ∈ hm.finite_intervals.toFinset, Sint J) :=
    Set.disjoint_iUnion₂_left.mpr fun p hp ↦ Set.disjoint_iUnion₂_right.mpr fun J hJ ↦
      Set.disjoint_left.mpr fun z hzp hzJ ↦ Set.disjoint_left.mp
        (hm.disjoint_of_mem (hm.finite_intervals.mem_toFinset.mp hJ)) hzJ.2
        (hzp.2 ▸ hm.finite_points.mem_toFinset.mp hp)
  have hS_decomp : S = (⋃ p ∈ hm.finite_points.toFinset, Spt p) ∪
      (⋃ J ∈ hm.finite_intervals.toFinset, Sint J) := by
    ext z
    simp only [Spt, Sint, Set.mem_union, Set.mem_iUnion, Finite.mem_toFinset, Set.mem_ofPred_eq]
    refine ⟨fun hz ↦ ?_, fun h ↦ h.elim (fun ⟨_, _, hz, _⟩ ↦ hz) fun ⟨_, _, hz, _⟩ ↦ hz⟩
    rcases (hm.eq_union ▸ hSU z hz : z 1 ∈ P ∪ ⋃₀ 𝒥) with hP | ⟨J, hJ, hzJ⟩
    exacts [Or.inl ⟨z 1, hP, hz, rfl⟩, Or.inr ⟨J, hJ, hz, hzJ⟩]
  have hswap_pt_semi : ∀ p ∈ hm.finite_points.toFinset, IsSemialgebraic (swapFinTwo ⁻¹' Spt p) :=
    fun p hp ↦ isSemialgebraic_preimage_swapFinTwo (hSpt_semi p hp)
  have hswap_int_semi : ∀ J ∈ hm.finite_intervals.toFinset,
      IsSemialgebraic (swapFinTwo ⁻¹' Sint J) :=
    fun J hJ ↦ isSemialgebraic_preimage_swapFinTwo (hSint_semi J hJ)
  have hswap_decomp : swapFinTwo ⁻¹' S =
      (⋃ p ∈ hm.finite_points.toFinset, swapFinTwo ⁻¹' Spt p) ∪
        (⋃ J ∈ hm.finite_intervals.toFinset, swapFinTwo ⁻¹' Sint J) := by
    conv_lhs => rw [hS_decomp]
    simp [Set.preimage_union]
  rw [hswap_decomp,
    (isSemialgebraic_biUnion_finset _ hswap_pt_semi).realSemialgebraicEulerChar_union_of_disjoint
      (isSemialgebraic_biUnion_finset _ hswap_int_semi) (by
        simpa [Set.preimage_iUnion₂] using hdisj_cross.preimage swapFinTwo),
    realSemialgebraicEulerChar_biUnion_finset _ hswap_pt_semi
      (fun p₁ hp₁ p₂ hp₂ hne ↦ (hdisj_pt hp₁ hp₂ hne).preimage swapFinTwo),
    realSemialgebraicEulerChar_biUnion_finset _ hswap_int_semi
      (fun J₁ hJ₁ J₂ hJ₂ hne ↦ (hdisj_int hJ₁ hJ₂ hne).preimage swapFinTwo)]
  conv_rhs =>
    rw [hS_decomp,
      (isSemialgebraic_biUnion_finset _ hSpt_semi).realSemialgebraicEulerChar_union_of_disjoint
        (isSemialgebraic_biUnion_finset _ hSint_semi) hdisj_cross,
      realSemialgebraicEulerChar_biUnion_finset _ hSpt_semi hdisj_pt,
      realSemialgebraicEulerChar_biUnion_finset _ hSint_semi hdisj_int]
  congr 1
  · exact Finset.sum_congr rfl fun p hp ↦ hpt p (hm.finite_points.mem_toFinset.mp hp)
  · exact Finset.sum_congr rfl fun J hJ ↦ hint J (hm.finite_intervals.mem_toFinset.mp hJ)

private lemma oneDim_cell_dichotomy {ι : Fin 1 → Bool} {B : Set (Fin 1 → ℝ)}
    (hB :
      let := Ring.compatibleRingOfRing ℝ; let := orderStructure ℝ
      (Language.ring.sum Language.order).IsTypedOMinimalCell ι B) :
    (∃ a : ℝ, B = {![a]}) ∨
      ∃ U : Set ℝ, U.Nonempty ∧ U.IsOpenIntervalOrRay ∧ B = {v : Fin 1 → ℝ | v 0 ∈ U} := by
  let := Ring.compatibleRingOfRing ℝ; let := orderStructure ℝ
  cases hB with
  | @sectionCell _ _ B₀ f hB₀ =>
    rw [isTypedOMinimalCell_zero_iff.mp hB₀]
    refine Or.inl ⟨f Fin.elim0, ?_⟩
    ext v; rw [Set.mem_singleton_iff, fin_one_eq_iff]
    simp [Subsingleton.elim (Fin.tail v) Fin.elim0]
  | @sectorUniv _ _ B₀ hB₀ =>
    rw [isTypedOMinimalCell_zero_iff.mp hB₀]
    exact Or.inr ⟨Set.univ, Set.univ_nonempty, .univ, by ext v; simp⟩
  | @sectorIio _ _ B₀ g hB₀ =>
    rw [isTypedOMinimalCell_zero_iff.mp hB₀]
    exact Or.inr ⟨Set.Iio (g Fin.elim0), exists_lt _, .Iio _, by
      ext v; simp [Subsingleton.elim (Fin.tail v) Fin.elim0]⟩
  | @sectorIoi _ _ B₀ f hB₀ =>
    rw [isTypedOMinimalCell_zero_iff.mp hB₀]
    exact Or.inr ⟨Set.Ioi (f Fin.elim0), exists_gt _, .Ioi _, by
      ext v; simp [Subsingleton.elim (Fin.tail v) Fin.elim0]⟩
  | @sectorIoo _ _ B₀ f g hB₀ _ _ _ _ hfib =>
    rw [isTypedOMinimalCell_zero_iff.mp hB₀]
    exact Or.inr ⟨Set.Ioo (f Fin.elim0) (g Fin.elim0),
      hfib Fin.elim0 (isTypedOMinimalCell_zero_iff.mp hB₀ ▸ Set.mem_univ _), .Ioo _ _, by
      ext v; simp [Subsingleton.elim (Fin.tail v) Fin.elim0]⟩

private lemma euler_swap_sectionCell {ι : Fin 1 → Bool} {B : Set (Fin 1 → ℝ)}
    {f : (Fin 1 → ℝ) → ℝ}
    (hB :
      let := Ring.compatibleRingOfRing ℝ; let := orderStructure ℝ
      (Language.ring.sum Language.order).IsTypedOMinimalCell ι B)
    (hf :
      let := Ring.compatibleRingOfRing ℝ; let := orderStructure ℝ
      (Set.univ : Set ℝ).DefinableFun (Language.ring.sum Language.order) f)
    (hcf : ContinuousOn f B) :
    let S₀ := {z : Fin 2 → ℝ | Fin.tail z ∈ B ∧ z 0 = f (Fin.tail z)}
    realSemialgebraicEulerChar (swapFinTwo ⁻¹' S₀) = realSemialgebraicEulerChar S₀ := by
  let := Ring.compatibleRingOfRing ℝ; let := orderStructure ℝ
  have : (Language.ring.sum Language.order).IsOMinimal ℝ := isOMinimal_real_orderedRing
  intro S₀
  have hS₀_semi : IsSemialgebraic S₀ :=
    (IsTypedOMinimalCell.sectionCell hB hf hcf).definable.isSemialgebraic
  have hpt_eq : ∀ p : ℝ,
      realSemialgebraicEulerChar (swapFinTwo ⁻¹' {z : Fin 2 → ℝ | z 1 = p ∧ z 0 = f ![p]}) =
        realSemialgebraicEulerChar {z : Fin 2 → ℝ | z 1 = p ∧ z 0 = f ![p]} := fun p ↦ by
    have h₁ : {z : Fin 2 → ℝ | z 1 = p ∧ z 0 = f ![p]} = {![f ![p], p]} := by
      ext z; simp [funext_iff, Fin.forall_fin_two, and_comm]
    have h₂ : swapFinTwo ⁻¹' {![f ![p], p]} = {![p, f ![p] ]} := by
      ext z; simp [swapFinTwo, funext_iff, Fin.forall_fin_two, and_comm]
    rw [h₁, h₂, realSemialgebraicEulerChar_singleton, realSemialgebraicEulerChar_singleton]
  -- Step 1: reduce over singleton vs. open-interval base cells via continuous monotonicity.
  rcases oneDim_cell_dichotomy hB with ⟨a, rfl⟩ | ⟨U, _, hU, hB_eq⟩
  · have hS₀ : S₀ = {z : Fin 2 → ℝ | z 1 = a ∧ z 0 = f ![a]} :=
      set_tail_singleton_eq (P := fun x y ↦ y = f x) a
    exact hS₀ ▸ hpt_eq a
  · let f₁ : ℝ → ℝ := fun x ↦ f ![x]
    have hf₁ : (Set.univ : Set ℝ).DefinableFun (Language.ring.sum Language.order)
        (fun v : Fin 1 → ℝ ↦ f₁ (v 0)) := by simpa [f₁, fin_one_eta] using hf
    obtain ⟨P, 𝒥, hpart⟩ := exists_isContinuousMonotonicityPartition_of_definableFun hf₁ hU
    refine euler_swap_of_monotonicityPartition hpart hS₀_semi
      (fun z hz ↦ by have h := hz.1; rw [hB_eq] at h; exact h)
      (fun p hp ↦ ?_) (fun J hJ ↦ ?_)
    -- Step 2a: point fibers over `p ∈ P`.
    · have hpU := hpart.isMonotonicityPartition.subset hp
      have heq : {z ∈ S₀ | z 1 = p} = {z : Fin 2 → ℝ | z 1 = p ∧ z 0 = f ![p]} := by
        simpa [S₀, hB_eq] using set_tail_slice_eq_singleton (P := fun x y ↦ y = f x) hpU
      exact heq ▸ hpt_eq p
    -- Step 2b: interval fibers over `J ∈ 𝒥` (constant vs. strictly monotone branch).
    · have hm := hpart.isMonotonicityPartition
      have hJne := hm.nonempty_of_mem hJ
      have hJopen := hm.isOpenIntervalOrRay_of_mem hJ
      let BJ : Set (Fin 1 → ℝ) := {v | v 0 ∈ J}
      obtain ⟨hBJ_semi, hBJ_euler⟩ := isSemialgebraic_and_euler_of_isOpenIntervalOrRay hJopen hJne
      let SJ : Set (Fin 2 → ℝ) := {z ∈ S₀ | z 1 ∈ J}
      have hSJ_eq : SJ = {z : Fin 2 → ℝ | Fin.tail z ∈ BJ ∧ z 0 = f (Fin.tail z)} := by
        simpa [SJ, S₀, hB_eq, BJ] using
          set_tail_slice_eq_sub (hm.subset_of_mem hJ) (P := fun x y ↦ y = f x)
      have hSJ_semi : IsSemialgebraic SJ := isSemialgebraic_slice_mem hS₀_semi hBJ_semi
      have hSJ_euler : realSemialgebraicEulerChar SJ = -1 := by
        rw [realSemialgebraicEulerChar_const_fiber_one hSJ_semi hBJ_semi
          (fun z hz ↦ by rw [hSJ_eq] at hz; exact hz.1) fun x hx ↦ by
            have hxJ : x ∈ BJ := hx
            have hfib : {t : Fin 1 → ℝ | Fin.cons (t 0) x ∈ SJ} = {![f x]} := by
              ext t; rw [Set.mem_ofPred_eq, hSJ_eq, Set.mem_singleton_iff, fin_one_eq_iff]
              simp [hxJ]
            rw [hfib, realSemialgebraicEulerChar_singleton], hBJ_euler, one_mul]
      rw [show {z ∈ S₀ | z 1 ∈ J} = SJ from rfl, hSJ_euler]
      rcases Set.isConstOrStrictMonoOn_iff.mp (hm.isConstOrStrictMonoOn_of_mem hJ) with
        ⟨c₀, hc₀⟩ | hstr
      · refine realSemialgebraicEulerChar_const_fiber_one
          (isSemialgebraic_preimage_swapFinTwo hSJ_semi) (isSemialgebraic_singleton ![c₀])
          ?_ ?_ |>.trans (by rw [realSemialgebraicEulerChar_singleton, mul_one])
        · intro w hw
          rw [Set.mem_singleton_iff, fin_one_eq_iff]
          have hw' : swapFinTwo w ∈ SJ := hw
          rw [hSJ_eq, Set.mem_ofPred_eq, swapFinTwo_zero, tail_swapFinTwo] at hw'
          exact hw'.2.trans (hc₀ (w 0) hw'.1)
        · intro y hy; rw [Set.mem_singleton_iff.mp hy]
          have hfib : {t : Fin 1 → ℝ | Fin.cons (t 0) ![c₀] ∈ swapFinTwo ⁻¹' SJ} = BJ := by
            ext t
            rw [Set.mem_ofPred_eq, Set.mem_preimage, hSJ_eq, Set.mem_ofPred_eq,
              tail_swapFinTwo_cons, swapFinTwo_cons_zero]
            exact ⟨fun h ↦ h.1, fun ht ↦
              ⟨ht, (hc₀ (t 0) ht).symm.trans (by simp [f₁, fin_one_eta])⟩⟩
          rw [hfib, hBJ_euler]
      · have hinj : Set.InjOn f₁ J := hstr.elim StrictMonoOn.injOn StrictAntiOn.injOn
        have hKopen := isOpenIntervalOrRay_image_strict hJopen (hpart.continuousOn_of_mem hJ) hstr
        obtain ⟨hBK_semi, hBK_euler⟩ :=
          isSemialgebraic_and_euler_of_isOpenIntervalOrRay hKopen (hJne.image f₁)
        refine realSemialgebraicEulerChar_const_fiber_one
          (isSemialgebraic_preimage_swapFinTwo hSJ_semi) hBK_semi ?_ ?_ |>.trans
          (by rw [hBK_euler, one_mul])
        · intro w hw
          have hw' : swapFinTwo w ∈ SJ := hw
          rw [hSJ_eq, Set.mem_ofPred_eq, swapFinTwo_zero, tail_swapFinTwo] at hw'
          exact ⟨w 0, hw'.1, hw'.2.symm⟩
        · rintro y ⟨x₀, hx₀J, hx₀y⟩
          have hfib : {t : Fin 1 → ℝ | Fin.cons (t 0) y ∈ swapFinTwo ⁻¹' SJ} = {![x₀]} := by
            ext t
            rw [Set.mem_ofPred_eq, Set.mem_preimage, hSJ_eq, Set.mem_ofPred_eq,
              tail_swapFinTwo_cons, swapFinTwo_cons_zero, Set.mem_singleton_iff, fin_one_eq_iff]
            refine ⟨fun ⟨htJ, hty⟩ ↦ hinj htJ hx₀J ?_, fun htx ↦ ?_⟩
            · exact (by simpa [f₁, fin_one_eta] using hty.symm : f₁ (t 0) = y 0).trans hx₀y.symm
            · simp only [Matrix.cons_val_zero] at htx; subst htx
              exact ⟨hx₀J, by simpa [f₁, fin_one_eta] using hx₀y.symm⟩
          rw [hfib, realSemialgebraicEulerChar_singleton]

private lemma euler_swap_sectorIio {ι : Fin 1 → Bool} {B : Set (Fin 1 → ℝ)}
    {g : (Fin 1 → ℝ) → ℝ}
    (hB :
      let := Ring.compatibleRingOfRing ℝ; let := orderStructure ℝ
      (Language.ring.sum Language.order).IsTypedOMinimalCell ι B)
    (hg :
      let := Ring.compatibleRingOfRing ℝ; let := orderStructure ℝ
      (Set.univ : Set ℝ).DefinableFun (Language.ring.sum Language.order) g)
    (hcg : ContinuousOn g B) :
    let S₀ := {z : Fin 2 → ℝ | Fin.tail z ∈ B ∧ z 0 < g (Fin.tail z)}
    realSemialgebraicEulerChar (swapFinTwo ⁻¹' S₀) = realSemialgebraicEulerChar S₀ := by
  let := Ring.compatibleRingOfRing ℝ; let := orderStructure ℝ
  have : (Language.ring.sum Language.order).IsOMinimal ℝ := isOMinimal_real_orderedRing
  intro S₀
  have hS₀_semi : IsSemialgebraic S₀ :=
    (IsTypedOMinimalCell.sectorIio hB hg hcg fun x _ ↦ exists_lt (g x)).definable.isSemialgebraic
  -- Step 1: swap invariance on vertical open-ray fibers `{z | z 1 = p ∧ z 0 < g ![p]}`.
  have hpt_lt : ∀ p : ℝ,
      realSemialgebraicEulerChar (swapFinTwo ⁻¹' {z : Fin 2 → ℝ | z 1 = p ∧ z 0 < g ![p]}) =
        realSemialgebraicEulerChar {z : Fin 2 → ℝ | z 1 = p ∧ z 0 < g ![p]} := fun p ↦ by
    let Sp : Set (Fin 2 → ℝ) := {z | z 1 = p ∧ z 0 < g ![p]}
    have hSp_semi : IsSemialgebraic Sp := by
      have heq : Sp = {z : Fin 2 → ℝ | eval z (X 1) = eval z (MvPolynomial.C p)} ∩
          {z : Fin 2 → ℝ | eval z (X 0) < eval z (MvPolynomial.C (g ![p]))} := by ext z; simp [Sp]
      exact heq ▸ (isSemialgebraic_eval_eq (X 1) (MvPolynomial.C p)).inter
        (isSemialgebraic_eval_lt (X 0) (MvPolynomial.C (g ![p])))
    have h₁ : realSemialgebraicEulerChar Sp = -1 := by
      refine realSemialgebraicEulerChar_const_fiber_one hSp_semi (isSemialgebraic_singleton ![p])
        (fun z hz ↦ by rw [Set.mem_singleton_iff, fin_one_eq_iff]; exact hz.1) (fun x hx ↦ ?_)
        |>.trans (by rw [realSemialgebraicEulerChar_singleton, mul_one])
      rw [Set.mem_singleton_iff.mp hx]
      have hfib : {t : Fin 1 → ℝ | Fin.cons (t 0) ![p] ∈ Sp} = Set.Iio ![g ![p] ] := by
        ext t; simp [Sp, Set.mem_Iio, fin_one_lt_iff]
      rw [hfib, realSemialgebraicEulerChar_Iio]
    have h₂ : realSemialgebraicEulerChar (swapFinTwo ⁻¹' Sp) = -1 := by
      refine realSemialgebraicEulerChar_const_fiber_one
        (isSemialgebraic_preimage_swapFinTwo hSp_semi) (isSemialgebraic_Iio_fin_one ![g ![p] ])
        (fun w hw ↦ by rw [Set.mem_Iio, fin_one_lt_iff]; exact hw.2) (fun y hy ↦ ?_)
        |>.trans (by rw [realSemialgebraicEulerChar_Iio, one_mul])
      have hy' : y 0 < g ![p] := fin_one_lt_iff.mp hy
      have hfib : {t : Fin 1 → ℝ | Fin.cons (t 0) y ∈ swapFinTwo ⁻¹' Sp} = {![p]} := by
        ext t; rw [Set.mem_singleton_iff, fin_one_eq_iff]; simp [Sp, swapFinTwo, hy']
      rw [hfib, realSemialgebraicEulerChar_singleton]
    exact h₂.trans h₁.symm
  -- Step 2: reduce over singleton vs. open-interval base cells via continuous monotonicity.
  rcases oneDim_cell_dichotomy hB with ⟨a, rfl⟩ | ⟨U, _, hU, hB_eq⟩
  · have hS₀ : S₀ = {z : Fin 2 → ℝ | z 1 = a ∧ z 0 < g ![a]} :=
      set_tail_singleton_eq (P := fun x y ↦ y < g x) a
    exact hS₀ ▸ hpt_lt a
  · let g₁ : ℝ → ℝ := fun x ↦ g ![x]
    have hg₁ : (Set.univ : Set ℝ).DefinableFun (Language.ring.sum Language.order)
        (fun v : Fin 1 → ℝ ↦ g₁ (v 0)) := by simpa [g₁, fin_one_eta] using hg
    obtain ⟨P, 𝒥, hpart⟩ := exists_isContinuousMonotonicityPartition_of_definableFun hg₁ hU
    refine euler_swap_of_monotonicityPartition hpart hS₀_semi
      (fun z hz ↦ by have h := hz.1; rw [hB_eq] at h; exact h)
      (fun p hp ↦ ?_) (fun J hJ ↦ ?_)
    · have hpU := hpart.isMonotonicityPartition.subset hp
      have heq : {z ∈ S₀ | z 1 = p} = {z : Fin 2 → ℝ | z 1 = p ∧ z 0 < g ![p]} := by
        simpa [S₀, hB_eq] using set_tail_slice_eq_singleton (P := fun x y ↦ y < g x) hpU
      exact heq ▸ hpt_lt p
    · have hm := hpart.isMonotonicityPartition
      have hJne := hm.nonempty_of_mem hJ
      have hJopen := hm.isOpenIntervalOrRay_of_mem hJ
      let BJ : Set (Fin 1 → ℝ) := {v | v 0 ∈ J}
      obtain ⟨hBJ_semi, hBJ_euler⟩ := isSemialgebraic_and_euler_of_isOpenIntervalOrRay hJopen hJne
      let SJ : Set (Fin 2 → ℝ) := {z ∈ S₀ | z 1 ∈ J}
      have hSJ_eq : SJ = {z : Fin 2 → ℝ | Fin.tail z ∈ BJ ∧ z 0 < g (Fin.tail z)} := by
        simpa [SJ, S₀, hB_eq, BJ] using
          set_tail_slice_eq_sub (hm.subset_of_mem hJ) (P := fun x y ↦ y < g x)
      have hSJ_semi : IsSemialgebraic SJ := isSemialgebraic_slice_mem hS₀_semi hBJ_semi
      have hSJ_euler : realSemialgebraicEulerChar SJ = 1 := by
        rw [realSemialgebraicEulerChar_const_fiber_one (c := -1) hSJ_semi hBJ_semi
          (fun z hz ↦ by rw [hSJ_eq] at hz; exact hz.1) fun x hx ↦ by
            have hxJ : x ∈ BJ := hx
            have hfib : {t : Fin 1 → ℝ | Fin.cons (t 0) x ∈ SJ} = Set.Iio ![g x] := by
              ext t; rw [Set.mem_ofPred_eq, hSJ_eq, Set.mem_Iio, fin_one_lt_iff]; simp [hxJ]
            rw [hfib, realSemialgebraicEulerChar_Iio], hBJ_euler]
        ring
      rw [show {z ∈ S₀ | z 1 ∈ J} = SJ from rfl, hSJ_euler]
      -- Step 3: compute Euler characteristic of swapped lower sector via horizontal fibers.
      let Y : Set ℝ := {y : ℝ | ∃ x ∈ J, y < g₁ x}
      have hY_props : Y.Nonempty ∧ Y.IsOpenIntervalOrRay := by
        by_cases hbdd : BddAbove (g₁ '' J)
        · have hY_eq : Y = Set.Iio (sSup (g₁ '' J)) := by
            ext y
            simp only [Y, Set.mem_ofPred_eq, Set.mem_Iio, lt_csSup_iff hbdd (hJne.image g₁),
              Set.mem_image, exists_exists_and_eq_and]
          exact hY_eq ▸ ⟨exists_lt _, .Iio _⟩
        · have hY_eq : Y = Set.univ := Set.eq_univ_of_forall fun y ↦ by
            obtain ⟨_, ⟨x, hx, rfl⟩, hyx⟩ := not_bddAbove_iff.mp hbdd y
            exact ⟨x, hx, hyx⟩
          exact hY_eq ▸ ⟨Set.univ_nonempty, .univ⟩
      obtain ⟨hBY_semi, hBY_euler⟩ :=
        isSemialgebraic_and_euler_of_isOpenIntervalOrRay hY_props.2 hY_props.1
      refine realSemialgebraicEulerChar_const_fiber_one (c := -1)
        (isSemialgebraic_preimage_swapFinTwo hSJ_semi) hBY_semi ?_ ?_ |>.trans
        (by rw [hBY_euler]; ring)
      · intro w hw
        have hw' : swapFinTwo w ∈ SJ := hw
        rw [hSJ_eq, Set.mem_ofPred_eq, swapFinTwo_zero, tail_swapFinTwo] at hw'
        exact ⟨w 0, hw'.1, hw'.2⟩
      · intro y hy
        let Fy : Set ℝ := {x ∈ J | y 0 < g₁ x}
        have hFy_open : IsOpen Fy := isOpen_iff_mem_nhds.mpr fun x ⟨hxJ, hgx⟩ ↦
          Filter.inter_mem (hJopen.isOpen.mem_nhds hxJ) <|
            ((hpart.continuousOn_of_mem hJ x hxJ).continuousAt
              (hJopen.isOpen.mem_nhds hxJ)).preimage_mem_nhds (isOpen_Ioi.mem_nhds hgx)
        have hFy_ord : Fy.OrdConnected := ⟨fun x₁ hx₁ x₂ hx₂ z hz ↦
          ⟨hJopen.ordConnected.out hx₁.1 hx₂.1 hz,
            (hm.isConstOrStrictMonoOn_of_mem hJ).monotoneOn_or_antitoneOn.elim
              (fun hmo ↦ hx₁.2.trans_le (hmo hx₁.1 (hJopen.ordConnected.out hx₁.1 hx₂.1 hz) hz.1))
              (fun han ↦ hx₂.2.trans_le (han (hJopen.ordConnected.out hx₁.1 hx₂.1 hz) hx₂.1 hz.2))⟩⟩
        have hfib : {t : Fin 1 → ℝ | Fin.cons (t 0) y ∈ swapFinTwo ⁻¹' SJ} =
            {t : Fin 1 → ℝ | t 0 ∈ Fy} := by
          ext t
          rw [Set.mem_ofPred_eq, Set.mem_preimage, hSJ_eq, Set.mem_ofPred_eq,
            tail_swapFinTwo_cons, swapFinTwo_cons_zero]
          exact ⟨fun ⟨htJ, hlt⟩ ↦ ⟨htJ, by simpa [g₁, fin_one_eta] using hlt⟩,
            fun ⟨htJ, hlt⟩ ↦ ⟨htJ, by simpa [g₁, fin_one_eta] using hlt⟩⟩
        rw [hfib, (isSemialgebraic_and_euler_of_isOpenIntervalOrRay
          (isOpenIntervalOrRay_of_isOpen_ordConnected hFy_open hFy_ord) hy).2]

private lemma euler_swap_sectorUniv {B : Set (Fin 1 → ℝ)} (hB_semi : IsSemialgebraic B) :
    realSemialgebraicEulerChar (swapFinTwo ⁻¹' {z : Fin 2 → ℝ | Fin.tail z ∈ B}) =
      realSemialgebraicEulerChar {z : Fin 2 → ℝ | Fin.tail z ∈ B} := by
  have h₁ : realSemialgebraicEulerChar {z : Fin 2 → ℝ | Fin.tail z ∈ B} =
      -realSemialgebraicEulerChar B := by
    refine realSemialgebraicEulerChar_const_fiber_one (c := -1) hB_semi.preimage_tail hB_semi
      (fun _ h ↦ h) (fun x hx ↦ ?_) |>.trans (by ring)
    have hfib : {t : Fin 1 → ℝ | (Fin.cons (t 0) x : Fin 2 → ℝ) ∈ Fin.tail ⁻¹' B} = Set.univ := by
      ext t; simp [hx]
    rw [hfib, realSemialgebraicEulerChar_univ]; rfl
  have h₂ : realSemialgebraicEulerChar (swapFinTwo ⁻¹' {z : Fin 2 → ℝ | Fin.tail z ∈ B}) =
      -realSemialgebraicEulerChar B := by
    refine realSemialgebraicEulerChar_const_fiber_one (c := realSemialgebraicEulerChar B)
      (isSemialgebraic_preimage_swapFinTwo hB_semi.preimage_tail) isSemialgebraic_univ
      (fun _ _ ↦ Set.mem_univ _) (fun y _ ↦ ?_) |>.trans
      (by rw [realSemialgebraicEulerChar_univ]; ring)
    have hfib : {t : Fin 1 → ℝ | Fin.cons (t 0) y ∈ swapFinTwo ⁻¹' (Fin.tail ⁻¹' B)} = B := by
      ext t
      rw [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_preimage, tail_swapFinTwo_cons]
    rw [hfib]
  exact h₂.trans h₁.symm

private lemma euler_swap_third_of_three {A B₁ B₂ B₃ : Set (Fin 2 → ℝ)}
    (hB₁ : IsSemialgebraic B₁) (hB₂ : IsSemialgebraic B₂) (hB₃ : IsSemialgebraic B₃)
    (hpart : A = (B₁ ∪ B₂) ∪ B₃) (hd₁ : Disjoint B₁ B₂) (hd₂ : Disjoint (B₁ ∪ B₂) B₃)
    (hA_eq : realSemialgebraicEulerChar (swapFinTwo ⁻¹' A) = realSemialgebraicEulerChar A)
    (h₁_eq : realSemialgebraicEulerChar (swapFinTwo ⁻¹' B₁) = realSemialgebraicEulerChar B₁)
    (h₂_eq : realSemialgebraicEulerChar (swapFinTwo ⁻¹' B₂) = realSemialgebraicEulerChar B₂) :
    realSemialgebraicEulerChar (swapFinTwo ⁻¹' B₃) = realSemialgebraicEulerChar B₃ := by
  have h_orig : realSemialgebraicEulerChar A =
      (realSemialgebraicEulerChar B₁ + realSemialgebraicEulerChar B₂) +
        realSemialgebraicEulerChar B₃ := by
    rw [hpart, (hB₁.union hB₂).realSemialgebraicEulerChar_union_of_disjoint hB₃ hd₂,
      hB₁.realSemialgebraicEulerChar_union_of_disjoint hB₂ hd₁]
  have h_swap : realSemialgebraicEulerChar (swapFinTwo ⁻¹' A) =
      (realSemialgebraicEulerChar (swapFinTwo ⁻¹' B₁) +
        realSemialgebraicEulerChar (swapFinTwo ⁻¹' B₂)) +
        realSemialgebraicEulerChar (swapFinTwo ⁻¹' B₃) := by
    have hpart_s : swapFinTwo ⁻¹' A =
        (swapFinTwo ⁻¹' B₁ ∪ swapFinTwo ⁻¹' B₂) ∪ swapFinTwo ⁻¹' B₃ := by rw [hpart]; rfl
    rw [hpart_s,
      ((isSemialgebraic_preimage_swapFinTwo hB₁).union
        (isSemialgebraic_preimage_swapFinTwo hB₂)).realSemialgebraicEulerChar_union_of_disjoint
        (isSemialgebraic_preimage_swapFinTwo hB₃) (hd₂.preimage swapFinTwo),
      (isSemialgebraic_preimage_swapFinTwo hB₁).realSemialgebraicEulerChar_union_of_disjoint
        (isSemialgebraic_preimage_swapFinTwo hB₂) (hd₁.preimage swapFinTwo)]
  linarith

/-- **2D coordinate swap invariance.** Swapping the two coordinates of `ℝ^2` preserves
`TauCeti.realSemialgebraicEulerChar`. -/
theorem realSemialgebraicEulerChar_swap_fin_two (S : Set (Fin 2 → ℝ)) :
    realSemialgebraicEulerChar ((fun z : Fin 2 → ℝ ↦ z ∘ Equiv.swap 0 1) ⁻¹' S) =
      realSemialgebraicEulerChar S := by
  classical
  let := Ring.compatibleRingOfRing ℝ; let := orderStructure ℝ
  by_cases hS : IsSemialgebraic S
  · obtain ⟨𝒞, h𝒞, hadap⟩ := hS.exists_isCAD_subset_or_disjoint
    let ℱ := h𝒞.finite.toFinset.filter (· ⊆ S)
    have hS_union : S = ⋃ E ∈ ℱ, E := by
      rw [← h𝒞.sUnion_sep_subset hadap, Set.sUnion_eq_biUnion]
      ext z; simp [ℱ, h𝒞.finite.mem_toFinset]
    have hE_semi : ∀ E ∈ ℱ, IsSemialgebraic E :=
      fun E hE ↦ h𝒞.isSemialgebraic (h𝒞.finite.mem_toFinset.mp (Finset.mem_filter.mp hE).1)
    have hdisj : (ℱ : Set (Set (Fin 2 → ℝ))).PairwiseDisjoint id :=
      fun E₁ h₁ E₂ h₂ hne ↦ h𝒞.isPartition.pairwiseDisjoint
        (h𝒞.finite.mem_toFinset.mp (Finset.mem_filter.mp h₁).1)
        (h𝒞.finite.mem_toFinset.mp (Finset.mem_filter.mp h₂).1) hne
    have hswap_union : swapFinTwo ⁻¹' S = ⋃ E ∈ ℱ, swapFinTwo ⁻¹' E := by
      conv_lhs => rw [hS_union]
      simp
    change realSemialgebraicEulerChar (swapFinTwo ⁻¹' S) = realSemialgebraicEulerChar S
    rw [hswap_union,
      realSemialgebraicEulerChar_biUnion_finset ℱ
        (fun E hE ↦ isSemialgebraic_preimage_swapFinTwo (hE_semi E hE))
        (fun E₁ h₁ E₂ h₂ hne ↦ (hdisj h₁ h₂ hne).preimage swapFinTwo)]
    conv_rhs => rw [hS_union, realSemialgebraicEulerChar_biUnion_finset ℱ hE_semi hdisj]
    refine Finset.sum_congr rfl fun E hEf ↦ ?_
    obtain ⟨κ, hE_typed⟩ := h𝒞.isOMinimalCellDecomp.isOMinimalCell
      (h𝒞.finite.mem_toFinset.mp (Finset.mem_filter.mp hEf).1)
    cases hE_typed with
    | sectionCell hB hf hcf => exact euler_swap_sectionCell hB hf hcf
    | sectorUniv hB _ => exact euler_swap_sectorUniv hB.definable.isSemialgebraic
    | sectorIio hB hg hcg _ => exact euler_swap_sectorIio hB hg hcg
    | @sectorIoi _ _ B f hB hf hcf _ =>
      refine euler_swap_third_of_three
        (IsTypedOMinimalCell.sectorIio hB hf hcf
          (fun x _ ↦ exists_lt (f x))).definable.isSemialgebraic
        (IsTypedOMinimalCell.sectionCell hB hf hcf).definable.isSemialgebraic
        (IsTypedOMinimalCell.sectorIoi hB hf hcf
          (fun x _ ↦ exists_gt (f x))).definable.isSemialgebraic
        (by
          ext z; simp only [Set.mem_union, Set.mem_ofPred_eq]
          exact ⟨fun hz ↦ (lt_trichotomy (z 0) (f (Fin.tail z))).elim
            (fun h ↦ Or.inl (Or.inl ⟨hz, h⟩)) fun h ↦ h.elim
              (fun h0 ↦ Or.inl (Or.inr ⟨hz, h0⟩)) fun hgt ↦ Or.inr ⟨hz, hgt⟩,
            fun h ↦ h.elim (fun h' ↦ h'.elim And.left And.left) And.left⟩)
        (Set.disjoint_left.mpr fun _ a b ↦ a.2.ne b.2)
        (Set.disjoint_left.mpr fun _ a b ↦
          a.elim (fun h ↦ (h.2.trans b.2).false) fun h ↦ (h.2 ▸ b.2).false)
        (euler_swap_sectorUniv hB.definable.isSemialgebraic)
        (euler_swap_sectorIio hB hf hcf) (euler_swap_sectionCell hB hf hcf)
    | @sectorIoo _ _ B f g hB hf hg hcf hcg hfib =>
      have hfg : ∀ x ∈ B, f x < g x := fun x hx ↦ let ⟨t, h1, h2⟩ := hfib x hx; h1.trans h2
      refine euler_swap_third_of_three
        (IsTypedOMinimalCell.sectorIio hB hf hcf
          (fun x _ ↦ exists_lt (f x))).definable.isSemialgebraic
        (IsTypedOMinimalCell.sectionCell hB hf hcf).definable.isSemialgebraic
        (IsTypedOMinimalCell.sectorIoo hB hf hg hcf hcg hfib).definable.isSemialgebraic
        (by
          ext z; simp only [Set.mem_union, Set.mem_ofPred_eq]
          refine ⟨fun ⟨hzB, hzg⟩ ↦ (lt_trichotomy (z 0) (f (Fin.tail z))).elim
            (fun h ↦ Or.inl (Or.inl ⟨hzB, h⟩)) fun h ↦ h.elim
              (fun h0 ↦ Or.inl (Or.inr ⟨hzB, h0⟩)) fun hgt ↦ Or.inr ⟨hzB, hgt, hzg⟩, ?_⟩
          rintro ((⟨hzB, hzf⟩ | ⟨hzB, hzf⟩) | ⟨hzB, _, hzg⟩)
          exacts [⟨hzB, hzf.trans (hfg _ hzB)⟩, ⟨hzB, hzf ▸ hfg _ hzB⟩, ⟨hzB, hzg⟩])
        (Set.disjoint_left.mpr fun _ a b ↦ a.2.ne b.2)
        (Set.disjoint_left.mpr fun _ a b ↦
          a.elim (fun h ↦ (h.2.trans b.2.1).false) fun h ↦ (h.2 ▸ b.2.1).false)
        (euler_swap_sectorIio hB hg hcg) (euler_swap_sectorIio hB hf hcf)
        (euler_swap_sectionCell hB hf hcf)
  · exact euler_preimage_eq_of_not_isSemialgebraic (Equiv.swap 0 1) hS

private lemma euler_preimage_swap01 {m : ℕ} (S : Set (Fin (m + 2) → ℝ)) :
    realSemialgebraicEulerChar ((fun z : Fin (m + 2) → ℝ ↦ z ∘ Equiv.swap 0 1) ⁻¹' S) =
      realSemialgebraicEulerChar S := by
  by_cases hS : IsSemialgebraic S
  -- Step 1: reindex `Fin (m + 2)` to `Fin (2 + m)` so the swap acts on the first block.
  · let c : Fin (m + 2) ≃ Fin (2 + m) := finCongr (Nat.add_comm m 2)
    let S' : Set (Fin (2 + m) → ℝ) := (fun w : Fin (2 + m) → ℝ ↦ w ∘ c) ⁻¹' S
    have hS' : IsSemialgebraic S' := hS.preimage_comp c
    have hc0 : c 0 = 0 := by ext; simp [c]
    have hc1 : c 1 = 1 := by
      ext
      simp only [c, finCongr_apply, Fin.val_cast, Fin.val_one',
        Nat.mod_eq_of_lt (by omega : 1 < m + 2), Nat.mod_eq_of_lt (by omega : 1 < 2 + m)]
    have hswap_eq : (fun w : Fin (2 + m) → ℝ ↦ w ∘ c) ⁻¹'
        ((fun z : Fin (m + 2) → ℝ ↦ z ∘ Equiv.swap 0 1) ⁻¹' S) =
        (fun w : Fin (2 + m) → ℝ ↦ w ∘ Equiv.swap 0 1) ⁻¹' S' := by
      ext w; simp only [S', Set.mem_preimage]
      have hfun : (w ∘ c) ∘ Equiv.swap 0 1 = (w ∘ Equiv.swap 0 1) ∘ c := by
        funext r
        have hr : c (Equiv.swap 0 1 r) = Equiv.swap 0 1 (c r) := by
          rcases eq_or_ne r 0 with rfl | hr0
          · rw [Equiv.swap_apply_left, hc1, hc0, Equiv.swap_apply_left]
          · rcases eq_or_ne r 1 with rfl | hr1
            · rw [Equiv.swap_apply_right, hc0, hc1, Equiv.swap_apply_right]
            · rw [Equiv.swap_apply_of_ne_of_ne hr0 hr1, Equiv.swap_apply_of_ne_of_ne
                (fun h ↦ hr0 (c.injective (h.trans hc0.symm)))
                (fun h ↦ hr1 (c.injective (h.trans hc1.symm)))]
        simp [Function.comp_apply, hr]
      rw [hfun]
    rw [← realSemialgebraicEulerChar_preimage_finCongr (Nat.add_comm m 2)
        ((fun z : Fin (m + 2) → ℝ ↦ z ∘ Equiv.swap 0 1) ⁻¹' S),
      ← realSemialgebraicEulerChar_preimage_finCongr (Nat.add_comm m 2) S, hswap_eq]
    -- Step 2: apply fiberwise Euler equality and 2D swap invariance over `ℝ^m`.
    refine realSemialgebraicEulerChar_eq_of_fiber_eq
      (hS'.preimage_comp (Equiv.swap 0 1)) hS' fun y ↦ ?_
    have hfib_eq : {x : Fin 2 → ℝ |
        Fin.append x y ∈ (fun w : Fin (2 + m) → ℝ ↦ w ∘ Equiv.swap 0 1) ⁻¹' S'} =
        (fun x : Fin 2 → ℝ ↦ x ∘ Equiv.swap 0 1) ⁻¹'
          {x : Fin 2 → ℝ | Fin.append x y ∈ S'} := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_preimage]
      have happ : (Fin.append x y) ∘ Equiv.swap 0 1 = Fin.append (x ∘ Equiv.swap 0 1) y := by
        have h_1 : Fin.castAdd m (1 : Fin 2) = 1 := by
          ext; simp only [Fin.val_castAdd, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < 2 + m)]
        funext r; refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) r
        · fin_cases i
          · have h0 : Equiv.swap (0 : Fin (2 + m)) 1 (Fin.castAdd m 0) = Fin.castAdd m 1 := by
              rw [show Fin.castAdd m (0 : Fin 2) = 0 from rfl, h_1, Equiv.swap_apply_left]
            simp [Function.comp_apply, h0]
          · have h1 : Equiv.swap (0 : Fin (2 + m)) 1 (Fin.castAdd m 1) = Fin.castAdd m 0 := by
              rw [show Fin.castAdd m (0 : Fin 2) = 0 from rfl, h_1, Equiv.swap_apply_right]
            simp [Function.comp_apply, h1]
        · have hj0 : Fin.natAdd 2 j ≠ 0 := fun h ↦ by have := congr_arg Fin.val h; simp at this
          have hj1 : Fin.natAdd 2 j ≠ 1 := fun h ↦ by
            have hv := congr_arg Fin.val h
            simp only [Fin.val_natAdd, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < 2 + m)] at hv
            omega
          simp [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hj0 hj1]
      rw [happ]
    rw [hfib_eq, realSemialgebraicEulerChar_swap_fin_two]
  · exact euler_preimage_eq_of_not_isSemialgebraic (Equiv.swap 0 1) hS

private def liftPermSucc {k : ℕ} (e' : Equiv.Perm (Fin k)) : Equiv.Perm (Fin (k + 1)) where
  toFun := Fin.cases 0 (fun i ↦ (e' i).succ)
  invFun := Fin.cases 0 (fun i ↦ (e'.symm i).succ)
  left_inv i := by cases i using Fin.cases <;> simp
  right_inv i := by cases i using Fin.cases <;> simp

private lemma euler_preimage_fix_zero {k : ℕ}
    (ih : ∀ (e' : Equiv.Perm (Fin k)) (B : Set (Fin k → ℝ)),
      realSemialgebraicEulerChar ((fun x : Fin k → ℝ ↦ x ∘ e') ⁻¹' B) =
        realSemialgebraicEulerChar B)
    (e : Equiv.Perm (Fin (k + 1))) (he0 : e 0 = 0) (S : Set (Fin (k + 1) → ℝ)) :
    realSemialgebraicEulerChar ((fun z : Fin (k + 1) → ℝ ↦ z ∘ e) ⁻¹' S) =
      realSemialgebraicEulerChar S := by
  classical
  -- Step 1: restrict `e` to the tail permutation `e' : Equiv.Perm (Fin k)`.
  have hsucc_ne : ∀ i : Fin k, e i.succ ≠ 0 :=
    fun i h ↦ Fin.succ_ne_zero i (e.injective (h.trans he0.symm))
  have hsymm0 : e.symm 0 = 0 := (Equiv.symm_apply_eq e).mpr he0.symm
  have hsymm_ne : ∀ i : Fin k, e.symm i.succ ≠ 0 :=
    fun i h ↦ Fin.succ_ne_zero i (e.symm.injective (h.trans hsymm0.symm))
  let e' : Equiv.Perm (Fin k) :=
    { toFun := fun i ↦ (e i.succ).pred (hsucc_ne i)
      invFun := fun i ↦ (e.symm i.succ).pred (hsymm_ne i)
      left_inv := fun i ↦ by simp
      right_inv := fun i ↦ by simp }
  have he_succ : ∀ i : Fin k, e i.succ = (e' i).succ :=
    fun i ↦ (Fin.succ_pred (e i.succ) (hsucc_ne i)).symm
  by_cases hS : IsSemialgebraic S
  -- Step 2: push a constant-fiber CAD of `S` back along `e'` and apply `ih`.
  · obtain ⟨ℬ, hℬ, c, hc, hS_sum⟩ := exists_isCAD_const_fiber_one hS
    have hcons_comp : ∀ (t : ℝ) (x : Fin k → ℝ), (Fin.cons t x) ∘ e = Fin.cons t (x ∘ e') := by
      intro t x; funext r; cases r using Fin.cases with
      | zero => simp [Function.comp_apply, he0]
      | succ i => simp [Function.comp_apply, he_succ]
    let S_pre := (fun z : Fin (k + 1) → ℝ ↦ z ∘ e) ⁻¹' S
    let SB : Set (Fin k → ℝ) → Set (Fin (k + 1) → ℝ) :=
      fun B ↦ {z ∈ S_pre | Fin.tail z ∈ (fun x : Fin k → ℝ ↦ x ∘ e') ⁻¹' B}
    have hSB_semi : ∀ B ∈ hℬ.finite.toFinset, IsSemialgebraic (SB B) := fun B hBf ↦
      (hS.preimage_comp e).inter
        (((hℬ.isSemialgebraic (hℬ.finite.mem_toFinset.mp hBf)).preimage_comp e').preimage_tail)
    have hSB_disj : (hℬ.finite.toFinset : Set (Set (Fin k → ℝ))).PairwiseDisjoint SB :=
      fun B₁ h₁ B₂ h₂ hne ↦ Set.disjoint_left.mpr fun z hz₁ hz₂ ↦
        (hℬ.isPartition.pairwiseDisjoint (hℬ.finite.mem_toFinset.mp h₁)
          (hℬ.finite.mem_toFinset.mp h₂) hne).le_bot ⟨hz₁.2, hz₂.2⟩
    have hSpre_eq : S_pre = ⋃ B ∈ hℬ.finite.toFinset, SB B := by
      ext z; simp only [SB, Set.mem_iUnion, Finite.mem_toFinset, Set.mem_ofPred_eq]
      refine ⟨fun hz ↦ ?_, fun ⟨_, _, hz, _⟩ ↦ hz⟩
      obtain ⟨B, hB, hxB⟩ :=
        Set.mem_sUnion.mp (hℬ.isPartition.sUnion_eq_univ ▸ Set.mem_univ (Fin.tail z ∘ e'))
      exact ⟨B, hB, hz, hxB⟩
    change realSemialgebraicEulerChar S_pre = realSemialgebraicEulerChar S
    rw [hSpre_eq, realSemialgebraicEulerChar_biUnion_finset _ hSB_semi hSB_disj, hS_sum]
    refine Finset.sum_congr rfl fun B hBf ↦ ?_
    have hB : B ∈ ℬ := hℬ.finite.mem_toFinset.mp hBf
    rw [realSemialgebraicEulerChar_const_fiber_one (hSB_semi B hBf)
      ((hℬ.isSemialgebraic hB).preimage_comp e') (fun _ hz ↦ hz.2) (fun x hx ↦ ?_), ih e' B]
    have hfib : {t : Fin 1 → ℝ | Fin.cons (t 0) x ∈ SB B} =
        {t : Fin 1 → ℝ | Fin.cons (t 0) (x ∘ e') ∈ S} := by
      ext t
      simp only [SB, S_pre, Set.mem_ofPred_eq, Set.mem_preimage, Fin.tail_cons]
      rw [hcons_comp]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hx⟩⟩
    rw [hfib, hc B hB (x ∘ e') hx]
  · exact euler_preimage_eq_of_not_isSemialgebraic e hS

/-- **Coordinate permutation invariance.** For every coordinate permutation `e : Equiv.Perm (Fin n)`
and every subset `S ⊆ ℝ^n`, pulling `S` back along `z ↦ z ∘ e` preserves
`TauCeti.realSemialgebraicEulerChar`. -/
theorem realSemialgebraicEulerChar_preimage_perm :
    ∀ {n : ℕ} (e : Equiv.Perm (Fin n)) (S : Set (Fin n → ℝ)),
      realSemialgebraicEulerChar ((fun z : Fin n → ℝ ↦ z ∘ e) ⁻¹' S) =
        realSemialgebraicEulerChar S
  | 0, e, S => by rw [Subsingleton.elim e (_root_.Equiv.refl _)]; rfl
  | 1, e, S => by rw [Subsingleton.elim e (_root_.Equiv.refl _)]; rfl
  | m + 2, e, S => by
    have ih : ∀ (e' : Equiv.Perm (Fin (m + 1))) (B : Set (Fin (m + 1) → ℝ)),
        realSemialgebraicEulerChar ((fun x : Fin (m + 1) → ℝ ↦ x ∘ e') ⁻¹' B) =
          realSemialgebraicEulerChar B :=
      fun e' B ↦ realSemialgebraicEulerChar_preimage_perm e' B
    cases h0 : e 0 using Fin.cases with
    | zero => exact euler_preimage_fix_zero ih e h0 S
    | succ i =>
      -- Factor `e` as `τ⁻¹ ∘ (0 1) ∘ ρ` with `τ⁻¹ 0 = 0` and `ρ 0 = 0`.
      let τ : Equiv.Perm (Fin (m + 2)) := liftPermSucc (Equiv.swap 0 i)
      let ρ : Equiv.Perm (Fin (m + 2)) := (e.trans τ).trans (Equiv.swap 0 1)
      have hτ0 : τ.symm 0 = 0 := rfl
      have hρ0 : ρ 0 = 0 := by
        have hτi : τ i.succ = 1 := by
          change ((Equiv.swap 0 i) i).succ = 1
          rw [Equiv.swap_apply_right]; rfl
        change Equiv.swap 0 1 (τ (e 0)) = 0
        rw [h0, hτi, Equiv.swap_apply_right]
      have he_eq : e = (ρ.trans (Equiv.swap 0 1)).trans τ.symm := by
        ext j; simp [ρ]
      have hpre : (fun z : Fin (m + 2) → ℝ ↦ z ∘ e) ⁻¹' S =
          (fun z ↦ z ∘ τ.symm) ⁻¹'
            ((fun z ↦ z ∘ Equiv.swap 0 1) ⁻¹' ((fun z ↦ z ∘ ρ) ⁻¹' S)) := by
        conv_lhs => rw [he_eq]
        ext z; simp [Function.comp_def]
      rw [hpre, euler_preimage_fix_zero ih τ.symm hτ0, euler_preimage_swap01,
        euler_preimage_fix_zero ih ρ hρ0]

/-- **Block coordinate swap invariance.** Swapping the `d`-block and `m`-block in `ℝ^(m + d)` and
`ℝ^(d + m)` preserves `TauCeti.realSemialgebraicEulerChar`. -/
theorem realSemialgebraicEulerChar_blockSwap {d m : ℕ} (S : Set (Fin (d + m) → ℝ)) :
    realSemialgebraicEulerChar
      {z : Fin (m + d) → ℝ |
        Fin.append (fun i ↦ z (Fin.natAdd m i)) (fun j ↦ z (Fin.castAdd d j)) ∈ S} =
      realSemialgebraicEulerChar S := by
  let e_flip : Fin (d + m) ≃ Fin (m + d) :=
    { toFun := Fin.addCases (Fin.natAdd m) (Fin.castAdd d)
      invFun := Fin.addCases (Fin.natAdd d) (Fin.castAdd m)
      left_inv := fun r ↦ by refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) r <;> simp
      right_inv := fun r ↦ by refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) r <;> simp }
  let p : Equiv.Perm (Fin (d + m)) := e_flip.trans (finCongr (Nat.add_comm m d))
  have happ : ∀ z : Fin (m + d) → ℝ,
      Fin.append (fun i ↦ z (Fin.natAdd m i)) (fun j ↦ z (Fin.castAdd d j)) = z ∘ e_flip := by
    intro z; funext r; refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) r <;> simp [e_flip]
  have hset : {z : Fin (m + d) → ℝ |
      Fin.append (fun i ↦ z (Fin.natAdd m i)) (fun j ↦ z (Fin.castAdd d j)) ∈ S} =
      (fun z : Fin (m + d) → ℝ ↦ z ∘ (finCongr (Nat.add_comm d m) : Fin (d + m) → Fin (m + d))) ⁻¹'
        ((fun w : Fin (d + m) → ℝ ↦ w ∘ p) ⁻¹' S) := by
    ext z; simp only [Set.mem_ofPred_eq, Set.mem_preimage, happ]
    have hcomp : (z ∘ (finCongr (Nat.add_comm d m) : Fin (d + m) → Fin (m + d))) ∘ p =
        z ∘ e_flip := by
      funext r; simp [p, Function.comp_apply]
    rw [hcomp]
  rw [hset, realSemialgebraicEulerChar_preimage_finCongr (Nat.add_comm d m),
    realSemialgebraicEulerChar_preimage_perm p]

/-- **Closed half-space vanishing.** Every closed affine half-space
`{w : Fin d → ℝ | ∑ i, u i * w i ≤ c}` with nonzero normal vector `u ≠ 0` has semialgebraic Euler
characteristic `0`. -/
theorem realSemialgebraicEulerChar_halfspace_eq_zero {d : ℕ} {u : Fin d → ℝ} (hu : u ≠ 0)
    (c : ℝ) :
    realSemialgebraicEulerChar {w : Fin d → ℝ | ∑ i : Fin d, u i * w i ≤ c} = 0 := by
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin d, u i₀ ≠ 0 := Function.ne_iff.mp hu
  cases d with
  | zero => exact Fin.elim0 i₀
  | succ m =>
    -- Step 1: swap a nonzero coordinate `i₀` to position `0`.
    let e : Equiv.Perm (Fin (m + 1)) := Equiv.swap 0 i₀
    let u' : Fin (m + 1) → ℝ := u ∘ e
    have hu'0 : u' 0 ≠ 0 := by simpa [u', e] using hi₀
    let H : Set (Fin (m + 1) → ℝ) := {w | ∑ i, u i * w i ≤ c}
    let H' : Set (Fin (m + 1) → ℝ) := {w | ∑ i, u' i * w i ≤ c}
    have hH'_eq : (fun w : Fin (m + 1) → ℝ ↦ w ∘ e) ⁻¹' H = H' := by
      ext w
      simp only [H, H', u', Set.mem_preimage, Set.mem_ofPred_eq, Function.comp_apply]
      have hsum : (∑ i : Fin (m + 1), u i * w (e i)) = ∑ j : Fin (m + 1), u (e j) * w j := by
        rw [← Equiv.sum_comp e (fun k ↦ u k * w (e k))]
        exact Finset.sum_congr rfl fun j _ ↦ by simp [e]
      rw [hsum]
    have hH'_semi : IsSemialgebraic H' := by
      convert isSemialgebraic_eval_le (∑ i : Fin (m + 1), MvPolynomial.C (u' i) * X i)
        (MvPolynomial.C c) using 1
      ext w; simp [H']
    change realSemialgebraicEulerChar H = 0
    rw [← realSemialgebraicEulerChar_preimage_perm e H, hH'_eq]
    -- Step 2: each vertical fiber of `H'` is a closed ray (`Ici`/`Iic`), so its Euler char is `0`.
    have hH'_fib : ∀ x : Fin m → ℝ,
        realSemialgebraicEulerChar {t : Fin 1 → ℝ | Fin.cons (t 0) x ∈ H'} = 0 := fun x ↦ by
      let Sx : ℝ := ∑ j : Fin m, u' j.succ * x j
      let r : ℝ := (c - Sx) / u' 0
      rcases lt_or_gt_of_ne hu'0 with hneg | hpos
      · have hfib : {t : Fin 1 → ℝ | Fin.cons (t 0) x ∈ H'} = Set.Ici ![r] := by
          ext t
          simp only [H', Set.mem_ofPred_eq, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
            Set.mem_Ici, fin_one_le_iff, Matrix.cons_val_zero]
          change u' 0 * t 0 + Sx ≤ c ↔ r ≤ t 0
          dsimp only [r]; rw [div_le_iff_of_neg hneg, mul_comm (t 0) (u' 0)]
          exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
        rw [hfib, realSemialgebraicEulerChar_Ici]
      · have hfib : {t : Fin 1 → ℝ | Fin.cons (t 0) x ∈ H'} = Set.Iic ![r] := by
          ext t
          simp only [H', Set.mem_ofPred_eq, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
            Set.mem_Iic, fin_one_le_iff, Matrix.cons_val_zero]
          change u' 0 * t 0 + Sx ≤ c ↔ t 0 ≤ r
          dsimp only [r]; rw [le_div_iff₀ hpos, mul_comm (t 0) (u' 0)]
          exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
        rw [hfib, realSemialgebraicEulerChar_Iic]
    rw [realSemialgebraicEulerChar_const_fiber_one hH'_semi isSemialgebraic_univ
      (fun _ _ ↦ Set.mem_univ _) (fun x _ ↦ hH'_fib x), zero_mul]

end PermutationsAndHalfspaces

end FirstOrder.Language
