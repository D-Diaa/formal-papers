/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.EmpiricalProcess.Shattering

import Mathlib.Analysis.Convex.Radon

/-!
# Vapnik–Chervonenkis Dimensions of Euclidean Orthants, Boxes, and Balls

Exact Vapnik–Chervonenkis dimension upper bounds, shattering sharpness lower-bound witnesses,
and countable rational pointwise indicator approximations for canonical geometric set families on
`EuclideanSpace ℝ (Fin d)` under standard Lean axioms.

## Main definitions

- `PaperLib.ProbabilityTheory.closedOrthants`: closed lower orthants
  `{x : ∀ j, x j ≤ t j}` in `EuclideanSpace ℝ (Fin d)`.
- `PaperLib.ProbabilityTheory.ordConnectedBoxes`: axis-aligned hyper-rectangles
  `{x : ∀ j, x j ∈ I j}` with each coordinate factor `I j` order-connected (`Set.OrdConnected`).
- `PaperLib.ProbabilityTheory.ratIocBoxes`: countable family of rational half-open boxes
  `∏ j, Set.Ioc (p j) (q j)`.
- `PaperLib.ProbabilityTheory.closedBalls`: family of Euclidean closed balls
  `Metric.closedBall c r`.
- `PaperLib.ProbabilityTheory.ratClosedBalls`: countable family of rational Euclidean closed balls.

## Main results

- `PaperLib.ProbabilityTheory.hasVCDimLe_closedOrthants`,
  `PaperLib.ProbabilityTheory.not_hasVCDimLe_closedOrthants_pred`: exact VC dimension `d` for
  closed lower orthants.
- `PaperLib.ProbabilityTheory.hasVCDimLe_ordConnectedBoxes`,
  `PaperLib.ProbabilityTheory.not_hasVCDimLe_ordConnectedBoxes_pred`,
  `PaperLib.ProbabilityTheory.exists_seq_ratIocBoxes_tendsto_indicator`: exact VC dimension `2 * d`
  for order-connected boxes and pointwise rational indicator approximation.
- `PaperLib.ProbabilityTheory.hasVCDimLe_closedBalls`,
  `PaperLib.ProbabilityTheory.not_hasVCDimLe_closedBalls_pred`,
  `PaperLib.ProbabilityTheory.exists_seq_ratClosedBalls_tendsto_indicator`: exact VC dimension
  `d + 1` for Euclidean closed balls via Radon's partition theorem (`Convex.radon_partition`) and
  pointwise rational indicator approximation.

## References

* R. S. Wenocur and R. M. Dudley, *Some special Vapnik–Chervonenkis classes*, Discrete Math.
  **33** (1981), no. 3, 313–318.
* M. Anthony and P. L. Bartlett, *Neural Network Learning: Theoretical Foundations*, Cambridge
  University Press, 1999.
* [R. Vershynin, *High-Dimensional Probability: An Introduction with Applications in Data
  Science*][vershynin2018high] (2018), Cambridge University Press, Ch. 8,
  doi:10.1017/9781108231596, ISBN 9781108415194.

## Tags

empirical process, Vapnik-Chervonenkis dimension, orthants, boxes, closed balls, Radon partition
-/

public section
noncomputable section

open Convex Filter MeasureTheory Metric Module Real Set
open _root_.ProbabilityTheory (HasVCDimLe)
open scoped BigOperators Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Closed Lower Orthants -/

section ClosedOrthants

/-- Family of closed lower orthants $\{x \in \mathbb{R}^d \mid \forall j, x_j \le t_j\}$ in
`EuclideanSpace ℝ (Fin d)`. -/
@[expose] def closedOrthants (d : ℕ) : Set (Set (EuclideanSpace ℝ (Fin d))) :=
  Set.range fun t : Fin d → ℝ ↦ {x | ∀ j, x j ≤ t j}

/-- Definitional expansion of `closedOrthants`. -/
lemma closedOrthants_def (d : ℕ) :
    closedOrthants d = Set.range fun t : Fin d → ℝ ↦ {x | ∀ j, x j ≤ t j} := rfl

/-- Membership characterization for `closedOrthants`. -/
@[grind =] theorem mem_closedOrthants_iff {d : ℕ} {C : Set (EuclideanSpace ℝ (Fin d))} :
    C ∈ closedOrthants d ↔ ∃ t : Fin d → ℝ, {x | ∀ j, x j ≤ t j} = C := Iff.rfl

/-- Every closed lower orthant `{x | ∀ j, x j ≤ t j}` belongs to `closedOrthants d`. -/
theorem closedOrthant_mem_closedOrthants {d : ℕ} (t : Fin d → ℝ) :
    {x : EuclideanSpace ℝ (Fin d) | ∀ j, x j ≤ t j} ∈ closedOrthants d :=
  ⟨t, rfl⟩

/-- Every set in `closedOrthants d` is Borel measurable. -/
theorem measurableSet_of_mem_closedOrthants {d : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin d))} (hC : C ∈ closedOrthants d) : MeasurableSet C := by
  obtain ⟨t, rfl⟩ := mem_closedOrthants_iff.mp hC
  have heq : {x : EuclideanSpace ℝ (Fin d) | ∀ j, x j ≤ t j} =
      ⋂ j : Fin d, (EuclideanSpace.proj j) ⁻¹' Set.Iic (t j) := by
    ext x; simp
  rw [heq]
  exact MeasurableSet.iInter fun j ↦
    measurableSet_Iic.preimage (EuclideanSpace.proj j).continuous.measurable

/-- **VC dimension bound for closed lower orthants**: `HasVCDimLe (closedOrthants d) d`. -/
theorem hasVCDimLe_closedOrthants (d : ℕ) : HasVCDimLe (closedOrthants d) d := by
  classical
  intro S hS hshat
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    obtain ⟨C, hC, hCEq⟩ := hshat (empty_subset (S : Set (EuclideanSpace ℝ (Fin 0))))
    obtain ⟨t, rfl⟩ := mem_closedOrthants_iff.mp hC
    have haS : a ∈ (S : Set (EuclideanSpace ℝ (Fin 0))) ∩ {x | ∀ j, x j ≤ t j} :=
      ⟨Finset.mem_coe.mpr ha, fun j ↦ Fin.elim0 j⟩
    rw [hCEq] at haS
    exact notMem_empty a haS
  · have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    let b : Fin d → EuclideanSpace ℝ (Fin d) := fun j ↦
      (S.exists_max_image (fun x ↦ x j) hSne).choose
    have hb_mem : ∀ j : Fin d, b j ∈ S := fun j ↦
      (S.exists_max_image (fun x ↦ x j) hSne).choose_spec.1
    have hb_max : ∀ j : Fin d, ∀ x ∈ S, x j ≤ b j j := fun j x hx ↦
      (S.exists_max_image (fun x ↦ x j) hSne).choose_spec.2 x hx
    let T : Finset (EuclideanSpace ℝ (Fin d)) := Finset.univ.image b
    have hT_sub : (T : Set (EuclideanSpace ℝ (Fin d))) ⊆ S := by
      intro x hx
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
      exact Finset.mem_coe.mpr (hb_mem j)
    have hT_card : T.card ≤ d := (Finset.card_image_le).trans (by simp)
    have h_not_sub : ¬ S ⊆ T := fun hsub ↦ by
      have hle := Finset.card_le_card hsub
      omega
    obtain ⟨z, hzS, hzT⟩ := Finset.not_subset.mp h_not_sub
    obtain ⟨C, hC, hCEq⟩ := hshat hT_sub
    obtain ⟨t, rfl⟩ := mem_closedOrthants_iff.mp hC
    have hz_in : ∀ j : Fin d, z j ≤ t j := fun j ↦ by
      have hbjT : b j ∈ (T : Set (EuclideanSpace ℝ (Fin d))) :=
        Finset.mem_coe.mpr (Finset.mem_image_of_mem b (Finset.mem_univ j))
      have hbjC : b j ∈ {x : EuclideanSpace ℝ (Fin d) | ∀ k, x k ≤ t k} :=
        (hCEq.symm ▸ hbjT).2
      exact (hb_max j z hzS).trans (hbjC j)
    have hz_inter : z ∈ (S : Set (EuclideanSpace ℝ (Fin d))) ∩ {x | ∀ j, x j ≤ t j} :=
      ⟨Finset.mem_coe.mpr hzS, hz_in⟩
    rw [hCEq] at hz_inter
    exact hzT (Finset.mem_coe.mp hz_inter)

/-- Sharpness witness for `closedOrthants`: for `d ≥ 1`, `closedOrthants d` shatters the $d$-element
standard-basis configuration $\{e_j : j \in \mathrm{Fin}\,d\}$, so it fails
`HasVCDimLe _ (d - 1)`. -/
theorem not_hasVCDimLe_closedOrthants_pred {d : ℕ} (hd : 1 ≤ d) :
    ¬ HasVCDimLe (closedOrthants d) (d - 1) := by
  classical
  let e : Fin d → EuclideanSpace ℝ (Fin d) := fun j ↦ EuclideanSpace.single j 1
  have he_inj : Function.Injective e := fun i j hij ↦ by
    have hval := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) hij
    by_cases h : i = j
    · exact h
    · simp only [e, PiLp.single_eq_same 2, PiLp.single_eq_of_ne 2 h] at hval
      norm_num at hval
  let S : Finset (EuclideanSpace ℝ (Fin d)) := Finset.univ.image e
  have hS_card : S.card = d - 1 + 1 := by
    rw [Finset.card_image_of_injective _ he_inj, Finset.card_univ, Fintype.card_fin]
    omega
  intro hvc
  refine hvc S hS_card fun T hT ↦ ?_
  let t : Fin d → ℝ := fun j ↦ if e j ∈ T then 1 else 0
  refine ⟨{x | ∀ k, x k ≤ t k}, ⟨t, rfl⟩, Subset.antisymm ?_ ?_⟩
  · rintro x ⟨hxS, hxle⟩
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hxS)
    by_contra hjT
    have hle := hxle j
    simp only [e, PiLp.single_eq_same 2, t] at hle
    by_cases hmem : EuclideanSpace.single j (1 : ℝ) ∈ T
    · exact hjT hmem
    · simp only [hmem, ↓reduceIte] at hle
      linarith
  · intro x hxT
    refine ⟨hT hxT, fun k ↦ ?_⟩
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp (hT hxT))
    by_cases hjk : j = k
    · subst hjk
      simp only [e, PiLp.single_eq_same 2, t, hxT, ↓reduceIte, le_refl]
    · have ht_nn : 0 ≤ t k := by dsimp [t]; split_ifs <;> norm_num
      simp only [e, PiLp.single_eq_of_ne 2 (Ne.symm hjk)]
      linarith

end ClosedOrthants

/-! ### 2. Order-Connected Axis-Aligned Hyper-Rectangles and Rational Approximations -/

section OrdConnectedBoxes

/-- Family of axis-aligned hyper-rectangles $\{x \in \mathbb{R}^d \mid \forall j, x_j \in I_j\}$
whose coordinate factors $I_j \subseteq \mathbb{R}$ are order-connected (`Set.OrdConnected`). This
includes all closed, open, and half-open boxes in $\mathbb{R}^d$. -/
@[expose] def ordConnectedBoxes (d : ℕ) : Set (Set (EuclideanSpace ℝ (Fin d))) :=
  { C | ∃ I : Fin d → Set ℝ, (∀ j, (I j).OrdConnected) ∧ C = {x | ∀ j, x j ∈ I j} }

/-- Definitional expansion of `ordConnectedBoxes`. -/
lemma ordConnectedBoxes_def (d : ℕ) :
    ordConnectedBoxes d =
      { C | ∃ I : Fin d → Set ℝ, (∀ j, (I j).OrdConnected) ∧ C = {x | ∀ j, x j ∈ I j} } := rfl

/-- Membership characterization for `ordConnectedBoxes`. -/
@[grind =] theorem mem_ordConnectedBoxes_iff {d : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin d))} :
    C ∈ ordConnectedBoxes d ↔
      ∃ I : Fin d → Set ℝ, (∀ j, (I j).OrdConnected) ∧ C = {x | ∀ j, x j ∈ I j} :=
  Iff.rfl

/-- Every closed box $\prod_j [a_j, b_j]$ belongs to `ordConnectedBoxes d`. -/
theorem mem_ordConnectedBoxes_Icc {d : ℕ} (a b : Fin d → ℝ) :
    {x : EuclideanSpace ℝ (Fin d) | ∀ j, x j ∈ Set.Icc (a j) (b j)} ∈ ordConnectedBoxes d :=
  ⟨fun j ↦ Set.Icc (a j) (b j), fun _ ↦ Set.ordConnected_Icc, rfl⟩

/-- Every left-open right-closed box $\prod_j (a_j, b_j]$ belongs to `ordConnectedBoxes d`. -/
theorem mem_ordConnectedBoxes_Ioc {d : ℕ} (a b : Fin d → ℝ) :
    {x : EuclideanSpace ℝ (Fin d) | ∀ j, x j ∈ Set.Ioc (a j) (b j)} ∈ ordConnectedBoxes d :=
  ⟨fun j ↦ Set.Ioc (a j) (b j), fun _ ↦ Set.ordConnected_Ioc, rfl⟩

/-- Every left-closed right-open box $\prod_j [a_j, b_j)$ belongs to `ordConnectedBoxes d`. -/
theorem mem_ordConnectedBoxes_Ico {d : ℕ} (a b : Fin d → ℝ) :
    {x : EuclideanSpace ℝ (Fin d) | ∀ j, x j ∈ Set.Ico (a j) (b j)} ∈ ordConnectedBoxes d :=
  ⟨fun j ↦ Set.Ico (a j) (b j), fun _ ↦ Set.ordConnected_Ico, rfl⟩

/-- Every open box $\prod_j (a_j, b_j)$ belongs to `ordConnectedBoxes d`. -/
theorem mem_ordConnectedBoxes_Ioo {d : ℕ} (a b : Fin d → ℝ) :
    {x : EuclideanSpace ℝ (Fin d) | ∀ j, x j ∈ Set.Ioo (a j) (b j)} ∈ ordConnectedBoxes d :=
  ⟨fun j ↦ Set.Ioo (a j) (b j), fun _ ↦ Set.ordConnected_Ioo, rfl⟩

/-- **VC dimension bound for axis-aligned boxes**: `HasVCDimLe (ordConnectedBoxes d) (2 * d)`. -/
theorem hasVCDimLe_ordConnectedBoxes (d : ℕ) : HasVCDimLe (ordConnectedBoxes d) (2 * d) := by
  classical
  intro S hS hshat
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    obtain ⟨C, hC, hCEq⟩ := hshat (empty_subset (S : Set (EuclideanSpace ℝ (Fin 0))))
    obtain ⟨I, _, rfl⟩ := mem_ordConnectedBoxes_iff.mp hC
    have haS : a ∈ (S : Set (EuclideanSpace ℝ (Fin 0))) ∩ {x | ∀ j, x j ∈ I j} :=
      ⟨Finset.mem_coe.mpr ha, fun j ↦ Fin.elim0 j⟩
    rw [hCEq] at haS
    exact notMem_empty a haS
  · have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    let a : Fin d → EuclideanSpace ℝ (Fin d) := fun j ↦
      (S.exists_min_image (fun x ↦ x j) hSne).choose
    let b : Fin d → EuclideanSpace ℝ (Fin d) := fun j ↦
      (S.exists_max_image (fun x ↦ x j) hSne).choose
    have ha_mem : ∀ j : Fin d, a j ∈ S := fun j ↦
      (S.exists_min_image (fun x ↦ x j) hSne).choose_spec.1
    have ha_min : ∀ j : Fin d, ∀ x ∈ S, a j j ≤ x j := fun j x hx ↦
      (S.exists_min_image (fun x ↦ x j) hSne).choose_spec.2 x hx
    have hb_mem : ∀ j : Fin d, b j ∈ S := fun j ↦
      (S.exists_max_image (fun x ↦ x j) hSne).choose_spec.1
    have hb_max : ∀ j : Fin d, ∀ x ∈ S, x j ≤ b j j := fun j x hx ↦
      (S.exists_max_image (fun x ↦ x j) hSne).choose_spec.2 x hx
    let T : Finset (EuclideanSpace ℝ (Fin d)) := Finset.univ.image a ∪ Finset.univ.image b
    have hT_sub : (T : Set (EuclideanSpace ℝ (Fin d))) ⊆ S := by
      intro x hx
      rcases Finset.mem_union.mp (Finset.mem_coe.mp hx) with hxa | hxb
      · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hxa
        exact Finset.mem_coe.mpr (ha_mem j)
      · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hxb
        exact Finset.mem_coe.mpr (hb_mem j)
    have hT_card : T.card ≤ 2 * d := by
      calc T.card ≤ (Finset.univ.image a).card + (Finset.univ.image b).card :=
            Finset.card_union_le _ _
        _ ≤ d + d := add_le_add
            ((Finset.card_image_le).trans (by simp))
            ((Finset.card_image_le).trans (by simp))
        _ = 2 * d := by omega
    have h_not_sub : ¬ S ⊆ T := fun hsub ↦ by
      have hle := Finset.card_le_card hsub
      omega
    obtain ⟨z, hzS, hzT⟩ := Finset.not_subset.mp h_not_sub
    obtain ⟨C, hC, hCEq⟩ := hshat hT_sub
    obtain ⟨I, hI_ord, rfl⟩ := mem_ordConnectedBoxes_iff.mp hC
    have hz_in : ∀ j : Fin d, z j ∈ I j := fun j ↦ by
      have hajT : a j ∈ (T : Set (EuclideanSpace ℝ (Fin d))) :=
        Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_image_of_mem a (Finset.mem_univ j)))
      have hbjT : b j ∈ (T : Set (EuclideanSpace ℝ (Fin d))) :=
        Finset.mem_coe.mpr
          (Finset.mem_union_right _ (Finset.mem_image_of_mem b (Finset.mem_univ j)))
      have hajC : a j j ∈ I j := ((hCEq.symm ▸ hajT).2) j
      have hbjC : b j j ∈ I j := ((hCEq.symm ▸ hbjT).2) j
      exact (hI_ord j).out hajC hbjC ⟨ha_min j z hzS, hb_max j z hzS⟩
    have hz_inter : z ∈ (S : Set (EuclideanSpace ℝ (Fin d))) ∩ {x | ∀ j, x j ∈ I j} :=
      ⟨Finset.mem_coe.mpr hzS, hz_in⟩
    rw [hCEq] at hz_inter
    exact hzT (Finset.mem_coe.mp hz_inter)

/-- Sharpness witness for `ordConnectedBoxes`: for `d ≥ 1`, `ordConnectedBoxes d` shatters the
$(2d)$-element signed basis configuration $\{\pm e_j : j \in \mathrm{Fin}\,d\}$, so it fails
`HasVCDimLe _ (2 * d - 1)`. -/
theorem not_hasVCDimLe_ordConnectedBoxes_pred {d : ℕ} (hd : 1 ≤ d) :
    ¬ HasVCDimLe (ordConnectedBoxes d) (2 * d - 1) := by
  classical
  let e : Fin d × Bool → EuclideanSpace ℝ (Fin d) := fun jb ↦
    EuclideanSpace.single jb.1 (if jb.2 then 1 else -1)
  have he_inj : Function.Injective e := fun ⟨i₁, b₁⟩ ⟨i₂, b₂⟩ hij ↦ by
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i₁) hij
    by_cases hi : i₁ = i₂
    · subst hi
      simp only [e, PiLp.single_eq_same 2] at h1
      cases b₁ <;> cases b₂ <;> simp_all <;> norm_num at h1
    · simp only [e, PiLp.single_eq_same 2, PiLp.single_eq_of_ne 2 hi] at h1
      cases b₁ <;> norm_num at h1
  let S : Finset (EuclideanSpace ℝ (Fin d)) := Finset.univ.image e
  have hS_card : S.card = 2 * d - 1 + 1 := by
    rw [Finset.card_image_of_injective _ he_inj, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_bool]
    omega
  intro hvc
  refine hvc S hS_card fun T hT ↦ ?_
  let a : Fin d → ℝ := fun j ↦ if e (j, false) ∈ T then -1 else -1 / 2
  let b : Fin d → ℝ := fun j ↦ if e (j, true) ∈ T then 1 else 1 / 2
  refine ⟨{x | ∀ j, x j ∈ Set.Icc (a j) (b j)}, mem_ordConnectedBoxes_Icc a b,
    Subset.antisymm ?_ ?_⟩
  · rintro x ⟨hxS, hxbox⟩
    obtain ⟨⟨j, sg⟩, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hxS)
    by_contra hmemT
    have hxj := hxbox j
    cases sg
    · simp only [e, Bool.false_eq_true, ↓reduceIte, PiLp.single_eq_same 2, Set.mem_Icc] at hxj
      have hne : EuclideanSpace.single j (-1 : ℝ) ∉ T := hmemT
      have ha_eq : a j = -1 / 2 := by dsimp [a, e]; simp [hne]
      linarith [hxj.1]
    · simp only [e, ↓reduceIte, PiLp.single_eq_same 2, Set.mem_Icc] at hxj
      have hne : EuclideanSpace.single j (1 : ℝ) ∉ T := hmemT
      have hb_eq : b j = 1 / 2 := by dsimp [b, e]; simp [hne]
      linarith [hxj.2]
  · intro x hxT
    refine ⟨hT hxT, fun k ↦ ?_⟩
    obtain ⟨⟨j, sg⟩, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp (hT hxT))
    by_cases hjk : j = k
    · subst hjk
      cases sg
      · have ha_eq : a j = -1 := by dsimp [a]; simp [hxT]
        have hb_ge : -1 ≤ b j := by dsimp [b]; split_ifs <;> norm_num
        simp only [e, Bool.false_eq_true, ↓reduceIte, PiLp.single_eq_same 2, Set.mem_Icc, ha_eq]
        exact ⟨le_rfl, hb_ge⟩
      · have ha_le : a j ≤ 1 := by dsimp [a]; split_ifs <;> norm_num
        have hb_eq : b j = 1 := by dsimp [b]; simp [hxT]
        simp only [e, ↓reduceIte, PiLp.single_eq_same 2, Set.mem_Icc, hb_eq]
        exact ⟨ha_le, le_rfl⟩
    · have ha_le : a k ≤ 0 := by dsimp [a]; split_ifs <;> norm_num
      have hb_ge : 0 ≤ b k := by dsimp [b]; split_ifs <;> norm_num
      simp only [e, PiLp.single_eq_of_ne 2 (Ne.symm hjk), Set.mem_Icc]
      exact ⟨ha_le, hb_ge⟩

/-- Countable family of axis-aligned half-open hyper-rectangles $\prod_j (p_j, q_j]$ with
rational endpoints $p, q : \mathrm{Fin}\,d \to \mathbb{Q}$. -/
@[expose] def ratIocBoxes (d : ℕ) : Set (Set (EuclideanSpace ℝ (Fin d))) :=
  Set.range fun pq : (Fin d → ℚ) × (Fin d → ℚ) ↦
    {x | ∀ j, x j ∈ Set.Ioc (pq.1 j : ℝ) (pq.2 j : ℝ)}

/-- Definitional expansion of `ratIocBoxes`. -/
lemma ratIocBoxes_def (d : ℕ) :
    ratIocBoxes d = Set.range fun pq : (Fin d → ℚ) × (Fin d → ℚ) ↦
      {x | ∀ j, x j ∈ Set.Ioc (pq.1 j : ℝ) (pq.2 j : ℝ)} := rfl

/-- Membership characterization for `ratIocBoxes`. -/
@[grind =] theorem mem_ratIocBoxes_iff {d : ℕ} {C : Set (EuclideanSpace ℝ (Fin d))} :
    C ∈ ratIocBoxes d ↔ ∃ pq : (Fin d → ℚ) × (Fin d → ℚ),
      {x | ∀ j, x j ∈ Set.Ioc (pq.1 j : ℝ) (pq.2 j : ℝ)} = C := Iff.rfl

/-- Every rational half-open box `{x | ∀ j, x j ∈ Set.Ioc (p j : ℝ) (q j : ℝ)}` belongs to
`ratIocBoxes d`. -/
theorem ratIocBox_mem_ratIocBoxes {d : ℕ} (p q : Fin d → ℚ) :
    {x : EuclideanSpace ℝ (Fin d) | ∀ j, x j ∈ Set.Ioc (p j : ℝ) (q j : ℝ)} ∈ ratIocBoxes d :=
  ⟨(p, q), rfl⟩

/-- Every rational half-open box lies in `ordConnectedBoxes d`. -/
theorem ratIocBoxes_subset_ordConnectedBoxes (d : ℕ) :
    ratIocBoxes d ⊆ ordConnectedBoxes d := by
  rintro _ ⟨pq, rfl⟩
  exact mem_ordConnectedBoxes_Ioc (fun j ↦ (pq.1 j : ℝ)) (fun j ↦ (pq.2 j : ℝ))

/-- `ratIocBoxes d` is countable. -/
theorem countable_ratIocBoxes (d : ℕ) : (ratIocBoxes d).Countable :=
  Set.countable_range _

/-- Every set in `ratIocBoxes d` is Borel measurable. -/
theorem measurableSet_of_mem_ratIocBoxes {d : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin d))} (hC : C ∈ ratIocBoxes d) : MeasurableSet C := by
  obtain ⟨pq, rfl⟩ := mem_ratIocBoxes_iff.mp hC
  have heq : {x : EuclideanSpace ℝ (Fin d) | ∀ j, x j ∈ Set.Ioc (pq.1 j : ℝ) (pq.2 j : ℝ)} =
      ⋂ j : Fin d, (EuclideanSpace.proj j) ⁻¹' Set.Ioc (pq.1 j : ℝ) (pq.2 j : ℝ) := by
    ext x; simp
  rw [heq]
  exact MeasurableSet.iInter fun j ↦
    measurableSet_Ioc.preimage (EuclideanSpace.proj j).continuous.measurable

private lemma inv_succ_lt_of_pos {k N : ℕ} (hkN : N ≤ k) {δ : ℝ} (hδ : 0 < δ)
    (hN : 1 / δ < (N : ℝ)) : 1 / ((k : ℝ) + 1) < δ := by
  have hk1 : 1 / δ < (k : ℝ) + 1 :=
    hN.trans_le (le_trans (Nat.cast_le.mpr hkN) (by linarith))
  exact (div_lt_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)).mpr
    (by have := (div_lt_iff₀ hδ).mp hk1; linarith)

private lemma exists_rat_lower_approx_of_nonempty {I : Set ℝ} (hIne : I.Nonempty) :
    ∃ p : ℕ → ℚ,
      (∀ r : ℝ, (∃ y ∈ I, y ≤ r) → ∀ᶠ k in atTop, (p k : ℝ) < r) ∧
      (∀ r : ℝ, (∀ y ∈ I, r < y) → ∀ᶠ k in atTop, r ≤ (p k : ℝ)) := by
  by_cases hbb : BddBelow I
  · let a : ℝ := sInf I
    by_cases ha : a ∈ I
    · have hp : ∀ k : ℕ, ∃ q : ℚ, a - 1 / ((k : ℝ) + 1) < (q : ℝ) ∧ (q : ℝ) < a :=
        fun k ↦ exists_rat_btwn (by linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity])
      refine ⟨fun k ↦ (hp k).choose, ?_, ?_⟩
      · rintro r ⟨y, hyI, hyr⟩
        exact Eventually.of_forall fun k ↦
          ((hp k).choose_spec.2).trans_le ((csInf_le hbb hyI).trans hyr)
      · intro r hr
        have hra : r < a := hr a ha
        obtain ⟨N, hN⟩ := exists_nat_gt (1 / (a - r))
        refine eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩
        have hinv := inv_succ_lt_of_pos hk (sub_pos.mpr hra) hN
        linarith [(hp k).choose_spec.1]
    · have hp : ∀ k : ℕ, ∃ q : ℚ, a < (q : ℝ) ∧ (q : ℝ) < a + 1 / ((k : ℝ) + 1) :=
        fun k ↦ exists_rat_btwn (by linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity])
      refine ⟨fun k ↦ (hp k).choose, ?_, ?_⟩
      · rintro r ⟨y, hyI, hyr⟩
        have hay : a < y := lt_of_le_of_ne (csInf_le hbb hyI) fun heq ↦ ha (heq ▸ hyI)
        obtain ⟨N, hN⟩ := exists_nat_gt (1 / (y - a))
        refine eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩
        have hinv := inv_succ_lt_of_pos hk (sub_pos.mpr hay) hN
        exact ((hp k).choose_spec.2).trans_le (by linarith)
      · intro r hr
        have hra : r ≤ a := le_csInf hIne fun y hy ↦ (hr y hy).le
        exact Eventually.of_forall fun k ↦ hra.trans ((hp k).choose_spec.1).le
  · refine ⟨fun k ↦ -(k : ℚ) - 1, ?_, ?_⟩
    · intro r _
      obtain ⟨N, hN⟩ := exists_nat_gt (-r)
      refine eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩
      push_cast
      have hkN : (N : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
      linarith
    · intro r hr
      obtain ⟨y, hyI, hyr⟩ := not_bddBelow_iff.mp hbb r
      exact absurd (hr y hyI) (not_lt.mpr hyr.le)

private lemma exists_rat_upper_approx_of_nonempty {I : Set ℝ} (hIne : I.Nonempty) :
    ∃ q : ℕ → ℚ,
      (∀ r : ℝ, (∃ z ∈ I, r ≤ z) → ∀ᶠ k in atTop, r ≤ (q k : ℝ)) ∧
      (∀ r : ℝ, (∀ z ∈ I, z < r) → ∀ᶠ k in atTop, (q k : ℝ) < r) := by
  by_cases hba : BddAbove I
  · let b : ℝ := sSup I
    by_cases hb : b ∈ I
    · have hq : ∀ k : ℕ, ∃ q : ℚ, b < (q : ℝ) ∧ (q : ℝ) < b + 1 / ((k : ℝ) + 1) :=
        fun k ↦ exists_rat_btwn (by linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity])
      refine ⟨fun k ↦ (hq k).choose, ?_, ?_⟩
      · rintro r ⟨z, hzI, hrz⟩
        exact Eventually.of_forall fun k ↦
          (hrz.trans (le_csSup hba hzI)).trans (hq k).choose_spec.1.le
      · intro r hr
        have hbr : b < r := hr b hb
        obtain ⟨N, hN⟩ := exists_nat_gt (1 / (r - b))
        refine eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩
        have hinv := inv_succ_lt_of_pos hk (sub_pos.mpr hbr) hN
        linarith [(hq k).choose_spec.2]
    · have hq : ∀ k : ℕ, ∃ q : ℚ, b - 1 / ((k : ℝ) + 1) < (q : ℝ) ∧ (q : ℝ) < b :=
        fun k ↦ exists_rat_btwn (by linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity])
      refine ⟨fun k ↦ (hq k).choose, ?_, ?_⟩
      · rintro r ⟨z, hzI, hrz⟩
        have hzb : z < b := lt_of_le_of_ne (le_csSup hba hzI) fun heq ↦ hb (heq ▸ hzI)
        obtain ⟨N, hN⟩ := exists_nat_gt (1 / (b - z))
        refine eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩
        have hinv := inv_succ_lt_of_pos hk (sub_pos.mpr hzb) hN
        exact le_of_lt (hrz.trans_lt (by linarith [(hq k).choose_spec.1]))
      · intro r hr
        have hbr : b ≤ r := csSup_le hIne fun z hz ↦ (hr z hz).le
        exact Eventually.of_forall fun k ↦ ((hq k).choose_spec.2).trans_le hbr
  · refine ⟨fun k ↦ (k : ℚ) + 1, ?_, ?_⟩
    · intro r _
      obtain ⟨N, hN⟩ := exists_nat_gt r
      refine eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩
      push_cast
      have hkN : (N : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
      linarith
    · intro r hr
      obtain ⟨z, hzI, hzr⟩ := not_bddAbove_iff.mp hba r
      exact absurd (hr z hzI) (not_lt.mpr hzr.le)

private lemma exists_rat_Ioc_seq_of_ordConnected {I : Set ℝ} (hI : I.OrdConnected) :
    ∃ (p q : ℕ → ℚ), ∀ r : ℝ,
      Tendsto (fun k ↦ (Set.Ioc (p k : ℝ) (q k : ℝ)).indicator (1 : ℝ → ℝ) r)
        atTop (𝓝 (I.indicator (1 : ℝ → ℝ) r)) := by
  rcases I.eq_empty_or_nonempty with rfl | hIne
  · exact ⟨fun _ ↦ 0, fun _ ↦ 0, fun r ↦ by simp⟩
  · obtain ⟨p, hp_in, hp_out⟩ := exists_rat_lower_approx_of_nonempty hIne
    obtain ⟨q, hq_in, hq_out⟩ := exists_rat_upper_approx_of_nonempty hIne
    refine ⟨p, q, fun r ↦ ?_⟩
    by_cases hr : r ∈ I
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [hp_in r ⟨r, hr, le_rfl⟩, hq_in r ⟨r, hr, le_rfl⟩] with k hpk hqk
      simp [Set.indicator_of_mem hr, Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨hpk, hqk⟩)]
    · refine tendsto_const_nhds.congr' ?_
      have h_ev_out : ∀ᶠ k in atTop, ¬ (r ∈ Set.Ioc (p k : ℝ) (q k : ℝ)) := by
        by_cases h_all_gt : ∀ y ∈ I, r < y
        · filter_upwards [hp_out r h_all_gt] with k hk
          exact fun ⟨h1, _⟩ ↦ not_lt.mpr hk h1
        · push Not at h_all_gt
          obtain ⟨y, hyI, hyr⟩ := h_all_gt
          have h_all_lt : ∀ z ∈ I, z < r := fun z hz ↦ by
            by_contra hrz
            exact hr (hI.out hyI hz ⟨hyr, not_lt.mp hrz⟩)
          filter_upwards [hq_out r h_all_lt] with k hk
          exact fun ⟨_, h2⟩ ↦ not_le.mpr hk h2
      filter_upwards [h_ev_out] with k hk
      simp [Set.indicator_of_notMem hr, Set.indicator_of_notMem hk]

/-- Every box in `ordConnectedBoxes d` is a pointwise indicator limit of a sequence in
`ratIocBoxes d`. -/
theorem exists_seq_ratIocBoxes_tendsto_indicator {d : ℕ} {C : Set (EuclideanSpace ℝ (Fin d))}
    (hC : C ∈ ordConnectedBoxes d) :
    ∃ u : ℕ → Set (EuclideanSpace ℝ (Fin d)), (∀ k, u k ∈ ratIocBoxes d) ∧
      ∀ x, Tendsto (fun k ↦ (u k).indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ) x)
        atTop (𝓝 (C.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ) x)) := by
  obtain ⟨I, hI_ord, rfl⟩ := mem_ordConnectedBoxes_iff.mp hC
  choose p q hpq using fun j : Fin d ↦ exists_rat_Ioc_seq_of_ordConnected (hI_ord j)
  refine ⟨fun k ↦ {x | ∀ j, x j ∈ Set.Ioc (p j k : ℝ) (q j k : ℝ)},
    fun k ↦ ⟨(fun j ↦ p j k, fun j ↦ q j k), rfl⟩, fun x ↦ ?_⟩
  have hprod : Tendsto (fun k ↦ ∏ j : Fin d,
      (Set.Ioc (p j k : ℝ) (q j k : ℝ)).indicator (1 : ℝ → ℝ) (x j))
      atTop (𝓝 (∏ j : Fin d, (I j).indicator (1 : ℝ → ℝ) (x j))) :=
    tendsto_finsetProd Finset.univ fun j _ ↦ hpq j (x j)
  have h_ind_eq (J : Fin d → Set ℝ) :
      {x : EuclideanSpace ℝ (Fin d) | ∀ j, x j ∈ J j}.indicator
        (1 : EuclideanSpace ℝ (Fin d) → ℝ) x =
        ∏ j : Fin d, (J j).indicator (1 : ℝ → ℝ) (x j) := by
    by_cases hx : ∀ j, x j ∈ J j
    · rw [Set.indicator_of_mem hx, Pi.one_apply]
      exact (Finset.prod_eq_one fun j _ ↦ (Set.indicator_of_mem (hx j) (1 : ℝ → ℝ)).trans rfl).symm
    · rw [Set.indicator_of_notMem hx]
      push Not at hx
      obtain ⟨j₀, hj₀⟩ := hx
      exact (Finset.prod_eq_zero (Finset.mem_univ j₀)
        ((Set.indicator_of_notMem hj₀ (1 : ℝ → ℝ)).trans rfl)).symm
  simpa only [h_ind_eq] using hprod

end OrdConnectedBoxes

/-! ### 3. Euclidean Closed Balls via Radon's Partition Theorem -/

section ClosedBalls

/-- Family of closed Euclidean balls $\overline{B}(c, r) \subseteq \mathbb{R}^d$ in
`EuclideanSpace ℝ (Fin d)`. -/
@[expose] def closedBalls (d : ℕ) : Set (Set (EuclideanSpace ℝ (Fin d))) :=
  { C | ∃ (c : EuclideanSpace ℝ (Fin d)) (r : ℝ), C = Metric.closedBall c r }

/-- Definitional expansion of `closedBalls`. -/
lemma closedBalls_def (d : ℕ) :
    closedBalls d = { C | ∃ (c : EuclideanSpace ℝ (Fin d)) (r : ℝ), C = Metric.closedBall c r } :=
  rfl

/-- Membership characterization for `closedBalls`. -/
@[grind =] theorem mem_closedBalls_iff {d : ℕ} {C : Set (EuclideanSpace ℝ (Fin d))} :
    C ∈ closedBalls d ↔ ∃ (c : EuclideanSpace ℝ (Fin d)) (r : ℝ), C = Metric.closedBall c r :=
  Iff.rfl

/-- Every closed ball `Metric.closedBall c r` belongs to `closedBalls d`. -/
theorem closedBall_mem_closedBalls {d : ℕ} (c : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    Metric.closedBall c r ∈ closedBalls d :=
  ⟨c, r, rfl⟩

/-- Every set in `closedBalls d` is Borel measurable. -/
theorem measurableSet_of_mem_closedBalls {d : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin d))} (hC : C ∈ closedBalls d) : MeasurableSet C := by
  obtain ⟨c, r, rfl⟩ := mem_closedBalls_iff.mp hC
  exact Metric.isClosed_closedBall.measurableSet

private lemma norm_sub_sq_sub_norm_sub_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (c₁ c₂ x : E) :
    ‖x - c₁‖ ^ 2 - ‖x - c₂‖ ^ 2 =
      2 * inner ℝ (c₂ - c₁) x + (‖c₁‖ ^ 2 - ‖c₂‖ ^ 2) := by
  rw [norm_sub_sq_real x c₁, norm_sub_sq_real x c₂, inner_sub_left, real_inner_comm c₁ x,
    real_inner_comm c₂ x]
  ring

private lemma euclidean_norm_sq_sub {d : ℕ} (x c : EuclideanSpace ℝ (Fin d)) :
    ‖x - c‖ ^ 2 = ∑ k : Fin d, (x k - c k) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [Real.norm_eq_abs, sq_abs, PiLp.sub_apply]

/-- **VC dimension bound for Euclidean closed balls**: `HasVCDimLe (closedBalls d) (d + 1)`, proved
unconditionally via Radon's partition theorem (`Convex.radon_partition`). -/
theorem hasVCDimLe_closedBalls (d : ℕ) : HasVCDimLe (closedBalls d) (d + 1) := by
  classical
  intro S hS hshat
  -- Step 1: Apply Radon's partition theorem to `S` (affine dependent since `finrank ℝ^d = d`).
  have h_not_ind : ¬ AffineIndependent ℝ (Subtype.val : S → EuclideanSpace ℝ (Fin d)) := by
    rw [← finrank_vectorSpan_le_iff_not_affineIndependent ℝ
      (Subtype.val : S → EuclideanSpace ℝ (Fin d)) (n := d)]
    · have hle := Submodule.finrank_le
        (vectorSpan ℝ (Set.range (Subtype.val : S → EuclideanSpace ℝ (Fin d))))
      simpa [finrank_euclideanSpace_fin] using hle
    · simp [hS]
  obtain ⟨I, p, hpI, hpIc⟩ := Convex.radon_partition h_not_ind
  let A : Set (EuclideanSpace ℝ (Fin d)) := Subtype.val '' (I : Set S)
  let B : Set (EuclideanSpace ℝ (Fin d)) := Subtype.val '' (I : Set S)ᶜ
  have hAS : A ⊆ (S : Set (EuclideanSpace ℝ (Fin d))) := by
    rintro _ ⟨x, _, rfl⟩; exact x.2
  have hBS : B ⊆ (S : Set (EuclideanSpace ℝ (Fin d))) := by
    rintro _ ⟨x, _, rfl⟩; exact x.2
  -- Step 2: Realize `A` and `B` as intersections of `S` with closed balls.
  obtain ⟨C₁, hC₁, hC₁Eq⟩ := hshat hAS
  obtain ⟨c₁, r₁, rfl⟩ := mem_closedBalls_iff.mp hC₁
  obtain ⟨C₂, hC₂, hC₂Eq⟩ := hshat hBS
  obtain ⟨c₂, r₂, rfl⟩ := mem_closedBalls_iff.mp hC₂
  have h_nonneg_A : ∀ a ∈ A, ‖a - c₁‖ ≤ r₁ ∧ r₂ < ‖a - c₂‖ := fun a haA ↦ by
    have ha1 : a ∈ (S : Set (EuclideanSpace ℝ (Fin d))) ∩ Metric.closedBall c₁ r₁ :=
      hC₁Eq.symm ▸ haA
    have ha2 : a ∉ (S : Set (EuclideanSpace ℝ (Fin d))) ∩ Metric.closedBall c₂ r₂ := by
      rw [hC₂Eq]
      rintro ⟨x, hx, rfl⟩
      obtain ⟨y, hy, hyx⟩ := haA
      exact hx (Subtype.ext hyx ▸ hy)
    refine ⟨Metric.mem_closedBall.mp ha1.2, ?_⟩
    rw [Set.mem_inter_iff, not_and, Metric.mem_closedBall, not_le] at ha2
    exact ha2 (hAS haA)
  have h_nonneg_B : ∀ b ∈ B, ‖b - c₂‖ ≤ r₂ ∧ r₁ < ‖b - c₁‖ := fun b hbB ↦ by
    have hb2 : b ∈ (S : Set (EuclideanSpace ℝ (Fin d))) ∩ Metric.closedBall c₂ r₂ :=
      hC₂Eq.symm ▸ hbB
    have hb1 : b ∉ (S : Set (EuclideanSpace ℝ (Fin d))) ∩ Metric.closedBall c₁ r₁ := by
      rw [hC₁Eq]
      rintro ⟨x, hx, rfl⟩
      obtain ⟨y, hy, hyx⟩ := hbB
      exact hy (Subtype.ext hyx ▸ hx)
    refine ⟨Metric.mem_closedBall.mp hb2.2, ?_⟩
    rw [Set.mem_inter_iff, not_and, Metric.mem_closedBall, not_le] at hb1
    exact hb1 (hBS hbB)
  have hr₁_nn : 0 ≤ r₁ := by
    obtain ⟨x, hx⟩ : (I : Set S).Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty.mp hemp, Set.image_empty, convexHull_empty] at hpI
      exact hpI
    exact (norm_nonneg _).trans (h_nonneg_A x.1 ⟨x, hx, rfl⟩).1
  have hr₂_nn : 0 ≤ r₂ := by
    obtain ⟨x, hx⟩ : (I : Set S)ᶜ.Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty.mp hemp, Set.image_empty, convexHull_empty] at hpIc
      exact hpIc
    exact (norm_nonneg _).trans (h_nonneg_B x.1 ⟨x, hx, rfl⟩).1
  -- Step 3: Separate `A` and `B` by the affine squared-distance difference functional `L`.
  let lin : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ :=
    { toFun := fun v ↦ 2 * inner ℝ (c₂ - c₁) v
      map_add' := fun x y ↦ by rw [inner_add_right, mul_add]
      map_smul' := fun r x ↦ by simp [inner_smul_right]; ring }
  let L : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ :=
    { toFun := fun x ↦ ‖x - c₁‖ ^ 2 - ‖x - c₂‖ ^ 2
      linear := lin
      map_vadd' := fun p v ↦ by
        change ‖(v + p) - c₁‖ ^ 2 - ‖(v + p) - c₂‖ ^ 2 =
          2 * inner ℝ (c₂ - c₁) v + (‖p - c₁‖ ^ 2 - ‖p - c₂‖ ^ 2)
        rw [norm_sub_sq_sub_norm_sub_sq, norm_sub_sq_sub_norm_sub_sq, inner_add_right]
        ring }
  have hL_apply : ∀ x, L x = ‖x - c₁‖ ^ 2 - ‖x - c₂‖ ^ 2 := fun _ ↦ rfl
  have hA_lt : A ⊆ L ⁻¹' Set.Iio (r₁ ^ 2 - r₂ ^ 2) := fun a ha ↦ by
    obtain ⟨h1, h2⟩ := h_nonneg_A a ha
    have hsq1 : ‖a - c₁‖ ^ 2 ≤ r₁ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    have hsq2 : r₂ ^ 2 < ‖a - c₂‖ ^ 2 := pow_lt_pow_left₀ h2 hr₂_nn (by decide)
    change L a < r₁ ^ 2 - r₂ ^ 2
    rw [hL_apply]
    linarith
  have hB_gt : B ⊆ L ⁻¹' Set.Ioi (r₁ ^ 2 - r₂ ^ 2) := fun b hb ↦ by
    obtain ⟨h2, h1⟩ := h_nonneg_B b hb
    have hsq2 : ‖b - c₂‖ ^ 2 ≤ r₂ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    have hsq1 : r₁ ^ 2 < ‖b - c₁‖ ^ 2 := pow_lt_pow_left₀ h1 hr₁_nn (by decide)
    change r₁ ^ 2 - r₂ ^ 2 < L b
    rw [hL_apply]
    linarith
  have hp_lt : L p < r₁ ^ 2 - r₂ ^ 2 :=
    (convexHull_min hA_lt ((convex_Iio _).affine_preimage L) hpI)
  have hp_gt : r₁ ^ 2 - r₂ ^ 2 < L p :=
    (convexHull_min hB_gt ((convex_Ioi _).affine_preimage L) hpIc)
  linarith

private lemma sum_ite_single_apply {d : ℕ} (P : Fin d → Prop) [DecidablePred P] (a : ℝ)
    (k : Fin d) :
    (∑ j : Fin d,
      if P j then EuclideanSpace.single j a else (0 : EuclideanSpace ℝ (Fin d))) k =
      if P k then a else 0 := by
  simp only [WithLp.ofLp_sum, Finset.sum_apply]
  rw [Finset.sum_eq_single k (fun l _ hlk ↦ by
    split_ifs with hl
    · change (EuclideanSpace.single l a).ofLp k = 0
      rw [PiLp.ofLp_single, Pi.single_eq_of_ne hlk.symm]
    · rfl) (by simp)]
  split_ifs with hk
  · change (EuclideanSpace.single k a).ofLp k = a
    rw [PiLp.ofLp_single, Pi.single_eq_same]
  · rfl

/-- Sharpness witness for `closedBalls`: `closedBalls d` shatters the $(d + 1)$-element
configuration $\{0\} \cup \{e_j : j \in \mathrm{Fin}\,d\}$, so it fails `HasVCDimLe _ d`. -/
theorem not_hasVCDimLe_closedBalls_pred (d : ℕ) : ¬ HasVCDimLe (closedBalls d) d := by
  classical
  -- Step 1: Construct the `(d + 1)`-element configuration `{0} ∪ {e_j}`.
  let e : Option (Fin d) → EuclideanSpace ℝ (Fin d)
    | none => 0
    | some j => EuclideanSpace.single j 1
  have he_inj : Function.Injective e := fun x y hxy ↦ by
    cases x with
    | none =>
      cases y with
      | none => rfl
      | some j =>
        have h := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v j) hxy
        simp [e] at h
    | some i =>
      cases y with
      | none =>
        have h := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) hxy
        simp [e] at h
      | some j =>
        by_cases hij : i = j
        · rw [hij]
        · have h := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) hxy
          change (EuclideanSpace.single i (1 : ℝ)).ofLp i =
            (EuclideanSpace.single j (1 : ℝ)).ofLp i at h
          rw [PiLp.ofLp_single, PiLp.ofLp_single, Pi.single_eq_same, Pi.single_eq_of_ne hij] at h
          norm_num at h
  let S : Finset (EuclideanSpace ℝ (Fin d)) := Finset.univ.image e
  have hS_card : S.card = d + 1 := by
    rw [Finset.card_image_of_injective _ he_inj, Finset.card_univ]
    simp
  intro hvc
  refine hvc S hS_card fun T hT ↦ ?_
  -- Step 2: Realize any subset `T ⊆ S` as `S ∩ closedBall c √m`, splitting on `0 ∈ T`.
  by_cases h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ T
  · let c : EuclideanSpace ℝ (Fin d) := ∑ j : Fin d,
      if e (some j) ∈ T then EuclideanSpace.single j (1 / 2 : ℝ) else 0
    let m : ℝ := ∑ j : Fin d, if e (some j) ∈ T then (1 / 4 : ℝ) else 0
    have hck : ∀ k, c k = if e (some k) ∈ T then (1 / 2 : ℝ) else 0 := fun k ↦
      sum_ite_single_apply (fun j ↦ e (some j) ∈ T) (1 / 2) k
    refine ⟨Metric.closedBall c √m, ⟨c, √m, rfl⟩, Subset.antisymm ?_ ?_⟩
    · rintro x ⟨hxS, hxball⟩
      obtain ⟨o, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hxS)
      cases o with
      | none => exact h0
      | some j =>
        by_contra hjT
        have hdist : ‖e (some j) - c‖ ^ 2 ≤ m := by
          have hd := Metric.mem_closedBall.mp hxball
          have := pow_le_pow_left₀ dist_nonneg hd 2
          rwa [dist_eq_norm, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ by positivity)] at this
        have hsum_eq : ∑ k : Fin d, (e (some j) k - c k) ^ 2 = m + 1 := by
          rw [show m = ∑ k : Fin d, (if e (some k) ∈ T then (1 / 4 : ℝ) else 0) from rfl]
          have heq_j : (e (some j) j - c j) ^ 2 =
              (if e (some j) ∈ T then (1 / 4 : ℝ) else 0) + 1 := by
            simp [e, hck j, hjT]
          have heq_k : ∀ k : Fin d, k ≠ j →
              (e (some j) k - c k) ^ 2 = (if e (some k) ∈ T then (1 / 4 : ℝ) else 0) :=
            fun k hkj ↦ by
              simp only [e, PiLp.single_eq_of_ne 2 hkj, hck k]
              split_ifs <;> norm_num
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
            ← Finset.add_sum_erase _ (fun k ↦ (if e (some k) ∈ T then (1 / 4 : ℝ) else 0))
              (Finset.mem_univ j), heq_j]
          have hrest : ∑ k ∈ Finset.univ.erase j, (e (some j) k - c k) ^ 2 =
              ∑ k ∈ Finset.univ.erase j, if e (some k) ∈ T then (1 / 4 : ℝ) else 0 :=
            Finset.sum_congr rfl fun k hk ↦ heq_k k (Finset.ne_of_mem_erase hk)
          rw [hrest]
          ring
        rw [euclidean_norm_sq_sub] at hdist
        linarith
    · intro x hxT
      refine ⟨hT hxT, Metric.mem_closedBall.mpr ?_⟩
      obtain ⟨o, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp (hT hxT))
      rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _)]
      refine Real.sqrt_le_sqrt ?_
      rw [euclidean_norm_sq_sub]
      cases o with
      | none =>
        refine Finset.sum_le_sum fun k _ ↦ ?_
        simp only [e, PiLp.zero_apply, zero_sub, neg_sq, hck k]
        split_ifs <;> norm_num
      | some j =>
        refine Finset.sum_le_sum fun k _ ↦ ?_
        by_cases hjk : j = k
        · subst hjk
          simp [e, hck j, hxT]
          norm_num
        · simp only [e, PiLp.single_eq_of_ne 2 (Ne.symm hjk), hck k]
          split_ifs <;> norm_num
  · let c : EuclideanSpace ℝ (Fin d) := ∑ j : Fin d,
      if e (some j) ∈ T then EuclideanSpace.single j 1 else 0
    let m : ℝ := (∑ j : Fin d, if e (some j) ∈ T then (1 : ℝ) else 0) - 1
    have hck : ∀ k, c k = if e (some k) ∈ T then (1 : ℝ) else 0 := fun k ↦
      sum_ite_single_apply (fun j ↦ e (some j) ∈ T) 1 k
    rcases (T : Set (EuclideanSpace ℝ (Fin d))).eq_empty_or_nonempty with hTe | ⟨x₀, hx₀⟩
    · refine ⟨Metric.closedBall 0 (-1), ⟨0, -1, rfl⟩, ?_⟩
      simp [hTe]
    · have hx₀_some : ∃ j₀ : Fin d, x₀ = e (some j₀) := by
        obtain ⟨o, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp (hT hx₀))
        cases o with
        | none => exact absurd hx₀ h0
        | some j₀ => exact ⟨j₀, rfl⟩
      obtain ⟨j₀, rfl⟩ := hx₀_some
      have hm_nn : 0 ≤ m := by
        have hle := Finset.single_le_sum
          (f := fun j : Fin d ↦ if e (some j) ∈ T then (1 : ℝ) else 0)
          (fun _ _ ↦ by split_ifs <;> norm_num) (Finset.mem_univ j₀)
        simp only [hx₀, ↓reduceIte] at hle
        dsimp [m]; linarith
      refine ⟨Metric.closedBall c √m, ⟨c, √m, rfl⟩, Subset.antisymm ?_ ?_⟩
      · rintro x ⟨hxS, hxball⟩
        obtain ⟨o, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hxS)
        have hdist : ‖e o - c‖ ^ 2 ≤ m := by
          have hd := Metric.mem_closedBall.mp hxball
          have := pow_le_pow_left₀ dist_nonneg hd 2
          rwa [dist_eq_norm, Real.sq_sqrt hm_nn] at this
        cases o with
        | none =>
          have heq0 : ‖e none - c‖ ^ 2 = m + 1 := by
            rw [euclidean_norm_sq_sub]
            dsimp [m]
            have hsum0 : ∑ k : Fin d, ((e none) k - c k) ^ 2 =
                ∑ k : Fin d, if e (some k) ∈ T then (1 : ℝ) else 0 :=
              Finset.sum_congr rfl fun k _ ↦ by
                simp only [e, PiLp.zero_apply, zero_sub, neg_sq, hck k]
                split_ifs <;> norm_num
            rw [hsum0]
            ring
          linarith
        | some j =>
          by_contra hjT
          have heq_j : ‖e (some j) - c‖ ^ 2 = m + 2 := by
            rw [euclidean_norm_sq_sub]
            have h1 : (e (some j) j - c j) ^ 2 =
                (if e (some j) ∈ T then (1 : ℝ) else 0) + 1 := by
              simp [e, hck j, hjT]
            have h2 : ∀ k : Fin d, k ≠ j →
                (e (some j) k - c k) ^ 2 = (if e (some k) ∈ T then (1 : ℝ) else 0) :=
              fun k hkj ↦ by
                simp only [e, PiLp.single_eq_of_ne 2 hkj, hck k]
                split_ifs <;> norm_num
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), h1,
              Finset.sum_congr rfl fun k hk ↦ h2 k (Finset.ne_of_mem_erase hk)]
            dsimp [m]
            rw [← Finset.add_sum_erase _ (fun k ↦ if e (some k) ∈ T then (1 : ℝ) else 0)
              (Finset.mem_univ j)]
            simp only [hjT, ↓reduceIte]
            ring
          linarith
      · intro x hxT
        refine ⟨hT hxT, Metric.mem_closedBall.mpr ?_⟩
        obtain ⟨o, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp (hT hxT))
        cases o with
        | none => exact absurd hxT h0
        | some j =>
          rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _)]
          refine Real.sqrt_le_sqrt ?_
          rw [euclidean_norm_sq_sub, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
          have hj_term : (e (some j) j - c j) ^ 2 = 0 := by simp [e, hck j, hxT]
          have hk_term : ∀ k ∈ Finset.univ.erase j,
              (e (some j) k - c k) ^ 2 = if e (some k) ∈ T then (1 : ℝ) else 0 := fun k hk ↦ by
            simp only [e, PiLp.single_eq_of_ne 2 (Finset.ne_of_mem_erase hk), hck k]
            split_ifs <;> norm_num
          rw [hj_term, zero_add, Finset.sum_congr rfl hk_term]
          dsimp [m]
          rw [← Finset.add_sum_erase _ (fun k ↦ if e (some k) ∈ T then (1 : ℝ) else 0)
            (Finset.mem_univ j)]
          simp only [hxT, ↓reduceIte]
          ring_nf; exact le_rfl

/-- Countable family of Euclidean closed balls with rational center coordinates and rational
radii. -/
@[expose] def ratClosedBalls (d : ℕ) : Set (Set (EuclideanSpace ℝ (Fin d))) :=
  Set.range fun p : (Fin d → ℚ) × ℚ ↦
    Metric.closedBall ((MeasurableEquiv.toLp 2 (Fin d → ℝ)) (fun j ↦ (p.1 j : ℝ))) (p.2 : ℝ)

/-- Definitional expansion of `ratClosedBalls`. -/
lemma ratClosedBalls_def (d : ℕ) :
    ratClosedBalls d = Set.range fun p : (Fin d → ℚ) × ℚ ↦
      Metric.closedBall ((MeasurableEquiv.toLp 2 (Fin d → ℝ)) (fun j ↦ (p.1 j : ℝ))) (p.2 : ℝ) :=
  rfl

/-- Membership characterization for `ratClosedBalls`. -/
@[grind =] theorem mem_ratClosedBalls_iff {d : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin d))} :
    C ∈ ratClosedBalls d ↔ ∃ p : (Fin d → ℚ) × ℚ,
      Metric.closedBall ((MeasurableEquiv.toLp 2 (Fin d → ℝ)) (fun j ↦ (p.1 j : ℝ))) (p.2 : ℝ) =
        C := Iff.rfl

/-- Every rational Euclidean closed ball belongs to `ratClosedBalls d`. -/
theorem ratClosedBall_mem_ratClosedBalls {d : ℕ} (q : Fin d → ℚ) (r : ℚ) :
    Metric.closedBall ((MeasurableEquiv.toLp 2 (Fin d → ℝ)) (fun j ↦ (q j : ℝ))) (r : ℝ) ∈
      ratClosedBalls d :=
  ⟨(q, r), rfl⟩

/-- Every rational closed ball lies in `closedBalls d`. -/
theorem ratClosedBalls_subset_closedBalls (d : ℕ) : ratClosedBalls d ⊆ closedBalls d := by
  rintro _ ⟨p, rfl⟩
  exact ⟨_, _, rfl⟩

/-- `ratClosedBalls d` is countable. -/
theorem countable_ratClosedBalls (d : ℕ) : (ratClosedBalls d).Countable :=
  Set.countable_range _

/-- Every set in `ratClosedBalls d` is Borel measurable. -/
theorem measurableSet_of_mem_ratClosedBalls {d : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin d))} (hC : C ∈ ratClosedBalls d) : MeasurableSet C :=
  measurableSet_of_mem_closedBalls (ratClosedBalls_subset_closedBalls d hC)

/-- Every Euclidean closed ball in `closedBalls d` is a pointwise indicator limit of a sequence in
`ratClosedBalls d`. -/
theorem exists_seq_ratClosedBalls_tendsto_indicator {d : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin d))} (hC : C ∈ closedBalls d) :
    ∃ u : ℕ → Set (EuclideanSpace ℝ (Fin d)), (∀ k, u k ∈ ratClosedBalls d) ∧
      ∀ x, Tendsto (fun k ↦ (u k).indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ) x)
        atTop (𝓝 (C.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ) x)) := by
  obtain ⟨c, r, rfl⟩ := mem_closedBalls_iff.mp hC
  by_cases hr : r < 0
  · refine ⟨fun _ ↦ Metric.closedBall 0 (-1 : ℚ), fun _ ↦ ⟨(0, -1), by simp⟩, fun x ↦ ?_⟩
    simp [hr]
  · push Not at hr
    -- Step 1: Approximate the center `c` by rational vectors `c_k` within `1 / (k + 1)`.
    let eps : ℕ → ℝ := fun k ↦ 1 / (((k : ℝ) + 1) * ((d : ℝ) + 1))
    have hc_rat : ∀ k : ℕ, ∃ q : Fin d → ℚ, ∀ j, |(q j : ℝ) - c j| < eps k := fun k ↦ by
      have heps : 0 < eps k := by positivity
      choose q hq using fun j : Fin d ↦ exists_rat_btwn (by linarith : c j - eps k < c j + eps k)
      exact ⟨q, fun j ↦ abs_lt.mpr ⟨by linarith [(hq j).1], by linarith [(hq j).2]⟩⟩
    let q : ℕ → Fin d → ℚ := fun k ↦ (hc_rat k).choose
    let c_k : ℕ → EuclideanSpace ℝ (Fin d) := fun k ↦
      (MeasurableEquiv.toLp 2 (Fin d → ℝ)) (fun j ↦ (q k j : ℝ))
    have hdist_c : ∀ k : ℕ, dist (c_k k) c ≤ 1 / ((k : ℝ) + 1) := fun k ↦ by
      rw [EuclideanSpace.dist_eq]
      have hsum : ∑ j : Fin d, dist ((c_k k) j) (c j) ^ 2 ≤ (1 / ((k : ℝ) + 1)) ^ 2 := by
        calc ∑ j : Fin d, dist ((c_k k) j) (c j) ^ 2
            ≤ ∑ _j : Fin d, (eps k) ^ 2 := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              have hj : |(q k j : ℝ) - c j| < eps k := (hc_rat k).choose_spec j
              rw [Real.dist_eq]
              exact pow_le_pow_left₀ (abs_nonneg _) (by simpa [c_k] using hj.le) 2
          _ = (d : ℝ) * (eps k) ^ 2 := by simp
          _ ≤ (1 / ((k : ℝ) + 1)) ^ 2 := by
              dsimp [eps]
              have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
              rw [div_pow, mul_pow, div_pow, one_pow, mul_one_div,
                div_le_div_iff₀ (by positivity) (sq_pos_of_pos hk)]
              have hle : (d : ℝ) ≤ ((d : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) d]
              nlinarith [sq_pos_of_pos hk]
      exact (Real.sqrt_le_sqrt hsum).trans_eq (Real.sqrt_sq (by positivity))
    -- Step 2: Choose rational radii `rk` strictly above `r + dist (c_k k) c` and check convergence.
    have hr_rat : ∀ k : ℕ, ∃ rk : ℚ,
        r + dist (c_k k) c < (rk : ℝ) ∧ (rk : ℝ) < r + dist (c_k k) c + 1 / ((k : ℝ) + 1) :=
      fun k ↦ exists_rat_btwn (by linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity])
    let rk : ℕ → ℚ := fun k ↦ (hr_rat k).choose
    refine ⟨fun k ↦ Metric.closedBall (c_k k) (rk k : ℝ),
      fun k ↦ ⟨(q k, rk k), rfl⟩, fun x ↦ ?_⟩
    by_cases hx : x ∈ Metric.closedBall c r
    · refine tendsto_const_nhds.congr' (Eventually.of_forall fun k ↦ ?_)
      have hx_in : x ∈ Metric.closedBall (c_k k) (rk k : ℝ) := by
        rw [Metric.mem_closedBall] at hx ⊢
        exact le_trans (dist_triangle x c (c_k k)) (by
          rw [dist_comm c (c_k k)]
          linarith [(hr_rat k).choose_spec.1])
      simp [Set.indicator_of_mem hx, Set.indicator_of_mem hx_in]
    · have hgt : r < dist x c := not_le.mp (by simpa [Metric.mem_closedBall] using hx)
      obtain ⟨N, hN⟩ := exists_nat_gt (3 / (dist x c - r))
      refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩)
      have h1k : 3 / ((k : ℝ) + 1) = 3 * (1 / ((k : ℝ) + 1)) := by ring
      have h3 : 3 / ((k : ℝ) + 1) < dist x c - r := by
        have h1 : 1 / ((k : ℝ) + 1) < (dist x c - r) / 3 :=
          inv_succ_lt_of_pos hk (div_pos (sub_pos.mpr hgt) (by norm_num))
            (by simpa [div_div] using hN)
        linarith
      have hx_out : x ∉ Metric.closedBall (c_k k) (rk k : ℝ) := by
        rw [Metric.mem_closedBall, not_le]
        have htri : dist x c ≤ dist x (c_k k) + dist (c_k k) c := dist_triangle x (c_k k) c
        linarith [(hr_rat k).choose_spec.2, hdist_c k]
      simp [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx_out]

end ClosedBalls

end PaperLib.ProbabilityTheory
