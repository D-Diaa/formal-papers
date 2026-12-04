/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.EmpiricalProcess.NonIIDVC
public import Mathlib.Combinatorics.SetFamily.Shatter
public import Mathlib.Order.Interval.Set.OrdConnected

import PaperLib.Combinatorics.SetFamily.HausslerPacking
import PaperLib.Probability.EmpiricalProcess.Chaining
import PaperLib.Statistics.HighDimensional.SubgaussianProcess
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Sort

/-!
# Dimension-Free VC Empirical Process Chaining and Finite Unions of Intervals

This module establishes two unconditional results under standard Lean axioms:

1. **Vapnik--Chervonenkis dimension of finite unions of real intervals**: using Mathlib's
   `Set.OrdConnected` on `ℝ`, defines `unionOrdConnectedClass m` as the family of subsets of `ℝ`
   expressible as a union of at most `m` order-connected sets, proves the sharp upper bound
   `HasVCDimLe (unionOrdConnectedClass m) (2 * m)` via alternating subsets and the pigeonhole
   principle, and proves sharpness by shattering every `(2 * m)`-element finite set in `ℝ`
   (hence `¬ HasVCDimLe (unionOrdConnectedClass m) (2 * m - 1)` for `1 ≤ m`).
2. **Dimension-free / logarithm-free VC empirical process chaining**: bridges `HasVCDimLe 𝒞 d` to
   `Finset.vcDim` of `tupleTrace 𝒞 x`, applies Haussler's packing lemma at dyadic radii
   $r_k = 2^{-k}$ ($1 \le k \le K$) with exact finite-sample termination (`dist A (π_K A) = 0`),
   and chains the normalized empirical Rademacher process via Pisier's finite sub-Gaussian maximal
   inequality to prove
   $\widehat{\mathfrak{R}}_x^{\mathrm{abs}}(\mathcal{I}_{\mathcal{C}}) \le
   \frac{35}{4}\sqrt{d / |\kappa|}$ for $1 \le d$ without any $\log |\kappa|$ factor. Combining
   with heterogeneous Gini--VC symmetrization yields the dimension-free expected discrepancy
   bounds $\frac{35}{2}\sqrt{d / |\kappa|} \le 10\sqrt{5 d / |\kappa|}$ and the unnormalized sum
   bound $10\sqrt{5 |\kappa| d}$ under arbitrary independent product laws `Measure.pi P`.

## Main definitions

- `ProbabilityTheory.unionOrdConnectedClass`: family of subsets of `ℝ` expressible as a union of
  at most `m` order-connected sets.

## Main results

- `ProbabilityTheory.hasVCDimLe_unionOrdConnectedClass`,
  `ProbabilityTheory.shattersSet_unionOrdConnectedClass`,
  `ProbabilityTheory.not_hasVCDimLe_unionOrdConnectedClass_pred`: exact VC dimension `2 * m` for
  finite unions of order-connected subsets of `ℝ`.
- `ProbabilityTheory.exists_dyadic_net_of_vcDim_le`: Haussler dyadic-scale internal net bound.
- `ProbabilityTheory.HasVCDimLe.absEmpiricalRademacherComplexity_indicatorClass_le_baraud`,
  `ProbabilityTheory.HasVCDimLe.absEmpiricalRademacherComplexity_indicatorClass_le_inv_sqrt_zero`:
  dimension-free, logarithm-free empirical Rademacher complexity bounds.
- `ProbabilityTheory.HasVCDimLe.integral_nonIIDSupDiscrepancy_indicatorClass_le_sqrt_div`,
  `ProbabilityTheory.HasVCDimLe.integral_nonIIDSupDiscrepancy_indicatorClass_le_baraud`,
  `ProbabilityTheory.HasVCDimLe.integral_sSup_abs_sum_indicator_sub_le_baraud`: dimension-free
  non-i.i.d. expected discrepancy bounds under arbitrary independent product measures.

## References

* [R. Vershynin, *High-Dimensional Probability: An Introduction with Applications in Data
  Science*][vershynin2018high] (2018), Cambridge Series in Statistical and Probabilistic Mathematics
  47, Ch. 8, doi:10.1017/9781108231596, ISBN 9781108415194.
* A. W. van der Vaart and J. A. Wellner, *Weak Convergence and Empirical Processes: With
  Applications to Statistics* (1996), Springer Series in Statistics, Ch. 2.6,
  doi:10.1007/978-1-4757-2545-2, ISBN 0-387-94640-3.
* S. Boucheron, G. Lugosi, and P. Massart, *Concentration Inequalities: A Nonasymptotic Theory of
  Independence* (2013), Oxford University Press, Ch. 13,
  doi:10.1093/acprof:oso/9780199535255.001.0001, ISBN 978-0-19-953525-5.

## Tags

empirical process, Vapnik-Chervonenkis dimension, chaining, Haussler packing, Rademacher complexity
-/

public section
noncomputable section

open MeasureTheory Real Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory

namespace ProbabilityTheory

/-! ### 1. VC Dimension of Finite Unions of Order-Connected Subsets of `ℝ` -/

section UnionOrdConnected

/-- Family of subsets of $\mathbb{R}$ expressible as a union of at most $m$ order-connected sets
(intervals, rays, singletons, or $\mathbb{R}$). -/
@[expose] def unionOrdConnectedClass (m : ℕ) : Set (Set ℝ) :=
  {C : Set ℝ | ∃ k ≤ m, ∃ I : Fin k → Set ℝ, (∀ j, Set.OrdConnected (I j)) ∧ C = ⋃ j, I j}

/-- Definitional expansion of `unionOrdConnectedClass`. -/
lemma unionOrdConnectedClass_def (m : ℕ) :
    unionOrdConnectedClass m =
      {C : Set ℝ | ∃ k ≤ m, ∃ I : Fin k → Set ℝ, (∀ j, Set.OrdConnected (I j)) ∧ C = ⋃ j, I j} :=
  rfl

/-- Membership characterization for `unionOrdConnectedClass`. -/
theorem mem_unionOrdConnectedClass_iff {m : ℕ} {C : Set ℝ} :
    C ∈ unionOrdConnectedClass m ↔
      ∃ k ≤ m, ∃ I : Fin k → Set ℝ, (∀ j, Set.OrdConnected (I j)) ∧ C = ⋃ j, I j := Iff.rfl

/-- The empty set belongs to `unionOrdConnectedClass m` for every $m \in \mathbb{N}$. -/
theorem empty_mem_unionOrdConnectedClass (m : ℕ) : (∅ : Set ℝ) ∈ unionOrdConnectedClass m :=
  ⟨0, Nat.zero_le m, Fin.elim0, fun j ↦ Fin.elim0 j, by simp⟩

/-- For $m = 0$, `unionOrdConnectedClass 0` consists solely of $\emptyset$. -/
@[simp, grind =] theorem unionOrdConnectedClass_zero :
    unionOrdConnectedClass 0 = {(∅ : Set ℝ)} := by
  ext C
  simp only [mem_unionOrdConnectedClass_iff, Nat.le_zero, mem_singleton_iff]
  refine ⟨?_, fun h ↦ h ▸ ⟨0, rfl, Fin.elim0, fun j ↦ Fin.elim0 j, by simp⟩⟩
  rintro ⟨k, rfl, I, _, rfl⟩; simp

/-- Monotonicity of `unionOrdConnectedClass` in $m$. -/
theorem unionOrdConnectedClass_mono {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    unionOrdConnectedClass m₁ ⊆ unionOrdConnectedClass m₂ := by
  rintro C ⟨k, hk, I, hI, rfl⟩; exact ⟨k, hk.trans h, I, hI, rfl⟩

/-- Every order-connected set belongs to `unionOrdConnectedClass m` whenever $1 \le m$. -/
theorem ordConnected_mem_unionOrdConnectedClass {m : ℕ} (hm : 1 ≤ m) {I : Set ℝ}
    (hI : Set.OrdConnected I) : I ∈ unionOrdConnectedClass m :=
  ⟨1, hm, fun _ ↦ I, fun _ ↦ hI, (Set.iUnion_const I).symm⟩

/-- **VC dimension bound for finite unions of real intervals**: for every
$m \in \mathbb{N}$, `unionOrdConnectedClass m` has VC dimension at most $2 m$. -/
theorem hasVCDimLe_unionOrdConnectedClass (m : ℕ) :
    HasVCDimLe (unionOrdConnectedClass m) (2 * m) := by
  intro S hcard hshat
  let x : Fin (2 * m + 1) ↪o ℝ := S.orderEmbOfFin hcard
  let evenIdx : Fin (m + 1) → Fin (2 * m + 1) := fun j ↦ ⟨2 * j.val, by omega⟩
  let T : Set ℝ := Set.range fun j : Fin (m + 1) ↦ x (evenIdx j)
  have hTS : T ⊆ (S : Set ℝ) := by
    rintro _ ⟨j, rfl⟩; exact Finset.orderEmbOfFin_mem S hcard (evenIdx j)
  obtain ⟨C, hCmem, hSC⟩ := hshat hTS
  obtain ⟨k, hkm, I, hI, rfl⟩ := mem_unionOrdConnectedClass_iff.mp hCmem
  have hex : ∀ j : Fin (m + 1), ∃ i : Fin k, x (evenIdx j) ∈ I i := fun j ↦
    Set.mem_iUnion.mp ((hSC.symm ▸ ⟨j, rfl⟩ : x (evenIdx j) ∈ (S : Set ℝ) ∩ ⋃ i, I i).2)
  choose f hf using hex
  have hlt_card : Fintype.card (Fin k) < Fintype.card (Fin (m + 1)) := by
    simp only [Fintype.card_fin]; omega
  obtain ⟨j₁, j₂, hjne, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hlt_card
  have hcontra : ∀ a b : Fin (m + 1), a < b → f a = f b → False := fun a b hab hfab ↦ by
    let mid : Fin (2 * m + 1) := ⟨2 * a.val + 1, by omega⟩
    have hlt1 : evenIdx a < mid := by
      change (evenIdx a).val < mid.val; dsimp [evenIdx, mid]; omega
    have hlt2 : mid < evenIdx b := by
      have : a.val < b.val := hab
      change mid.val < (evenIdx b).val; dsimp [evenIdx, mid]; omega
    have hmem_mid : x mid ∈ I (f a) :=
      (hI (f a)).out (hf a) (hfab ▸ hf b) ⟨(x.strictMono hlt1).le, (x.strictMono hlt2).le⟩
    have hmid_in_T : x mid ∈ T := by
      rw [← hSC]
      exact ⟨Finset.orderEmbOfFin_mem S hcard mid, Set.mem_iUnion.mpr ⟨f a, hmem_mid⟩⟩
    obtain ⟨j, hj⟩ := hmid_in_T
    have hval := congrArg Fin.val (x.injective hj)
    dsimp [evenIdx, mid] at hval; omega
  rcases lt_or_gt_of_ne hjne with hlt | hgt
  · exact hcontra j₁ j₂ hlt hfeq
  · exact hcontra j₂ j₁ hgt hfeq.symm

private lemma card_fin_filter_lt {n c : ℕ} (hc : c ≤ n) :
    (Finset.univ.filter fun idx : Fin n ↦ idx.val < c).card = c := by
  have hmap : (Finset.univ.filter fun idx : Fin n ↦ idx.val < c) =
      (Finset.range c).attach.map
        ⟨fun t ↦ ⟨t.1, lt_of_lt_of_le (Finset.mem_range.mp t.2) hc⟩,
         fun _ _ h ↦ Subtype.ext (Fin.mk.inj h)⟩ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Finset.mem_attach]
    exact ⟨fun hi ↦ ⟨⟨i.val, Finset.mem_range.mpr hi⟩, rfl⟩,
      fun ⟨t, ht⟩ ↦ ht ▸ Finset.mem_range.mp t.2⟩
  rw [hmap, Finset.card_map, Finset.card_attach, Finset.card_range]

private lemma compl_finset_mem_unionOrdConnectedClass (B : Finset ℝ) {m : ℕ} (hB : B.card < m) :
    (B : Set ℝ)ᶜ ∈ unionOrdConnectedClass m := by
  classical
  let x : Fin B.card ↪o ℝ := B.orderEmbOfFin rfl
  let k : ℕ := B.card + 1
  let I : Fin k → Set ℝ := fun j ↦
    if hB0 : B.card = 0 then Set.univ
    else if hj0 : j.val = 0 then Set.Iio (x ⟨0, Nat.pos_of_ne_zero hB0⟩)
    else if hjlast : j.val = B.card then Set.Ioi (x ⟨B.card - 1, by omega⟩)
    else Set.Ioo (x ⟨j.val - 1, by omega⟩) (x ⟨j.val, by omega⟩)
  refine ⟨k, hB, I, fun j ↦ by
    dsimp only [I]; split_ifs
    exacts [Set.ordConnected_univ, Set.ordConnected_Iio, Set.ordConnected_Ioi,
      Set.ordConnected_Ioo], ?_⟩
  ext y
  simp only [Set.mem_compl_iff, Finset.mem_coe, Set.mem_iUnion]
  by_cases hB0 : B.card = 0
  · have hBemp : B = ∅ := Finset.card_eq_zero.mp hB0; simp [I, hBemp, k]
  · have hBpos : 0 < B.card := Nat.pos_of_ne_zero hB0
    refine ⟨fun hyB ↦ ?_, fun ⟨j, hj⟩ hyB ↦ ?_⟩
    · let L : Finset (Fin B.card) := Finset.univ.filter fun idx ↦ x idx < y
      have hLcard : L.card ≤ B.card := by simpa using Finset.card_le_univ L
      have hnot_eq : ∀ idx : Fin B.card, x idx ≠ y := fun idx heq ↦
        hyB (heq ▸ Finset.orderEmbOfFin_mem B rfl idx)
      let cL : ℕ := L.card
      let L0 : Finset (Fin B.card) := Finset.univ.filter fun idx : Fin B.card ↦ idx.val < cL
      have hL_eq : L = L0 := by
        by_contra hne
        have hnot_sub : ¬ (L ⊆ L0) := fun hsub ↦
          hne (Finset.eq_of_subset_of_card_le hsub (card_fin_filter_lt hLcard).le)
        rw [Finset.not_subset] at hnot_sub
        obtain ⟨b, hbL, hbnot⟩ := hnot_sub
        simp only [L0, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hbnot
        have hsub_b : (Finset.univ.filter fun idx : Fin B.card ↦ idx.val < b.val + 1) ⊆ L :=
          fun a ha ↦ by
            have hab : a ≤ b := Fin.le_iff_val_le_val.mpr
              (Nat.lt_succ_iff.mp (Finset.mem_filter.mp ha).2)
            exact Finset.mem_filter.mpr
              ⟨Finset.mem_univ a, lt_of_le_of_lt (x.monotone hab) (Finset.mem_filter.mp hbL).2⟩
        have hcard_b := (card_fin_filter_lt (by omega : b.val + 1 ≤ B.card)).symm.trans_le
          (Finset.card_le_card hsub_b)
        omega
      have hL_iff : ∀ idx : Fin B.card, idx ∈ L ↔ idx.val < cL := fun idx ↦ by
        rw [hL_eq]; simp [L0]
      refine ⟨⟨cL, by omega⟩, ?_⟩
      dsimp only [I]
      rw [dite_eq_right_of_eq_false (eq_false hB0)]
      split_ifs with h0 hlast
      · have hnot : (⟨0, hBpos⟩ : Fin B.card) ∉ L := by
          rw [hL_iff]; change ¬ (0 < cL); omega
        simp only [L, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
        exact Set.mem_Iio.mpr (lt_of_le_of_ne hnot (hnot_eq _).symm)
      · have hmem : (⟨B.card - 1, by omega⟩ : Fin B.card) ∈ L := by
          rw [hL_iff]; change B.card - 1 < cL; omega
        exact Set.mem_Ioi.mpr (Finset.mem_filter.mp hmem).2
      · have hmem : (⟨cL - 1, by omega⟩ : Fin B.card) ∈ L := by
          rw [hL_iff]; change cL - 1 < cL; omega
        have hnot : (⟨cL, by omega⟩ : Fin B.card) ∉ L := by
          rw [hL_iff]; change ¬ (cL < cL); omega
        simp only [L, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hmem hnot
        exact Set.mem_Ioo.mpr ⟨hmem, lt_of_le_of_ne hnot (hnot_eq _).symm⟩
    · have hy_range : y ∈ Set.range x := by
        rw [Finset.range_orderEmbOfFin]; exact Finset.mem_coe.mpr hyB
      obtain ⟨idx, rfl⟩ := hy_range
      dsimp only [I] at hj
      rw [dite_eq_right_of_eq_false (eq_false hB0)] at hj
      split_ifs at hj with hj0 hjlast
      · have : idx.val < 0 := x.strictMono.lt_iff_lt.mp (Set.mem_Iio.mp hj); omega
      · have : B.card - 1 < idx.val := x.strictMono.lt_iff_lt.mp (Set.mem_Ioi.mp hj); omega
      · obtain ⟨h1, h2⟩ := Set.mem_Ioo.mp hj
        have hlt1 : j.val - 1 < idx.val := x.strictMono.lt_iff_lt.mp h1
        have hlt2 : idx.val < j.val := x.strictMono.lt_iff_lt.mp h2
        omega

/-- **Sharpness of the VC dimension bound**: every finite set $S \subseteq \mathbb{R}$ of
cardinality $2 m$ is shattered by `unionOrdConnectedClass m`. -/
theorem shattersSet_unionOrdConnectedClass (m : ℕ) (S : Finset ℝ) (hcard : S.card = 2 * m) :
    ShattersSet (unionOrdConnectedClass m) (S : Set ℝ) := by
  classical
  intro T hTS
  let A : Finset ℝ := S.filter fun a ↦ a ∈ T
  have hAS : A ⊆ S := Finset.filter_subset _ S
  have hAcoe : (A : Set ℝ) = T := by
    ext a; simp only [A, Finset.coe_filter, Set.mem_ofPred_eq]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hTS h, h⟩⟩
  by_cases hAc : A.card ≤ m
  · let e : Fin A.card ≃ A := A.equivFin.symm
    refine ⟨(A : Set ℝ), ⟨A.card, hAc, fun j ↦ {(e j : ℝ)},
      fun _ ↦ Set.ordConnected_singleton, ?_⟩, by rw [hAcoe, Set.inter_eq_right.mpr hTS]⟩
    ext a
    simp only [Finset.mem_coe, Set.mem_iUnion, Set.mem_singleton_iff]
    exact ⟨fun ha ↦ ⟨e.symm ⟨a, ha⟩, by simp⟩, fun ⟨j, hj⟩ ↦ hj ▸ (e j).2⟩
  · push Not at hAc
    let B : Finset ℝ := S \ A
    have hBcard : B.card < m := by
      have h1 : B.card + A.card = S.card := Finset.card_sdiff_add_card_eq_card hAS; omega
    refine ⟨(B : Set ℝ)ᶜ, compl_finset_mem_unionOrdConnectedClass B hBcard, ?_⟩
    rw [← hAcoe]; ext y
    simp only [Set.mem_inter_iff, Finset.mem_coe, Set.mem_compl_iff, B, Finset.mem_sdiff]
    exact ⟨fun ⟨hyS, hnot⟩ ↦ by_contra fun hyA ↦ hnot ⟨hyS, hyA⟩,
      fun hyA ↦ ⟨hAS hyA, fun h ↦ h.2 hyA⟩⟩

/-- For every $m \ge 1$, `unionOrdConnectedClass m` does not have VC dimension at most $2 m - 1$. -/
theorem not_hasVCDimLe_unionOrdConnectedClass_pred {m : ℕ} (hm : 1 ≤ m) :
    ¬ HasVCDimLe (unionOrdConnectedClass m) (2 * m - 1) := by
  intro hvc
  let S : Finset ℝ := (Finset.range (2 * m)).map ⟨Nat.cast, Nat.cast_injective⟩
  have hScard : S.card = 2 * m := by simp [S]
  exact hvc S (by omega) (shattersSet_unionOrdConnectedClass m S hScard)

end UnionOrdConnected

/-! ### 2. Haussler Dyadic Nets and Elementary Chaining Numerics -/

section HausslerDyadicNet

private lemma vcDim_tupleTrace_le {α κ : Type*} [Fintype κ] [DecidableEq κ]
    {𝒞 : Set (Set α)} {d : ℕ} (hvc : HasVCDimLe 𝒞 d) (x : κ → α) :
    (tupleTrace 𝒞 x).vcDim ≤ d := by
  classical
  rw [Finset.vcDim]
  refine Finset.sup_le fun I hI ↦ ?_
  by_contra! hgt
  have hshat : (tupleTrace 𝒞 x).Shatters I := Finset.mem_shatterer.mp hI
  have hinj : Set.InjOn x (I : Set κ) := fun i hi j hj hxeq ↦ by
    by_contra hij
    obtain ⟨A, hA, hIA⟩ := hshat (Finset.singleton_subset_iff.mpr (Finset.mem_coe.mp hi))
    obtain ⟨C, _, hC⟩ := mem_tupleTrace_iff.mp hA
    have hiA : i ∈ A := (Finset.mem_inter.mp (hIA.symm ▸ Finset.mem_singleton_self i)).2
    have hjI : j ∈ I ∩ A := Finset.mem_inter.mpr
      ⟨Finset.mem_coe.mp hj, (hC j).mpr (hxeq ▸ (hC i).mp hiA)⟩
    rw [hIA, Finset.mem_singleton] at hjI; exact hij hjI.symm
  have hshatS : ShattersSet 𝒞 ((I.image x : Finset α) : Set α) := fun T hT ↦ by
    obtain ⟨A, hA, hIA⟩ := hshat (Finset.filter_subset (fun k ↦ x k ∈ T) I)
    obtain ⟨C, hC, hCiff⟩ := mem_tupleTrace_iff.mp hA
    refine ⟨C, hC, Subset.antisymm ?_ ?_⟩
    · rintro y ⟨hyS, hyC⟩
      obtain ⟨k, hkI, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hyS)
      have hkIA : k ∈ I ∩ A := Finset.mem_inter.mpr ⟨hkI, (hCiff k).mpr hyC⟩
      rw [hIA] at hkIA; exact (Finset.mem_filter.mp hkIA).2
    · intro y hyT
      obtain ⟨k, hkI, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp (hT hyT))
      have hkJ : k ∈ I ∩ A := hIA.symm ▸ Finset.mem_filter.mpr ⟨hkI, hyT⟩
      exact ⟨hT hyT, (hCiff k).mp (Finset.mem_inter.mp hkJ).2⟩
  exact hasVCDimLe_iff_forall_card_gt.mp hvc (I.image x)
    ((Finset.card_image_of_injOn hinj).symm ▸ hgt) hshatS

/-- **Haussler dyadic-scale internal net bound**: for any nonempty finite family
$\mathcal{A} \subseteq \mathcal{P}(\kappa)$ with $\mathrm{vcDim}(\mathcal{A}) \le d$ and radius
$r \in (0, 1]$, there exists a nonempty internal net $\mathcal{N} \subseteq \mathcal{A}$ such that
every $A \in \mathcal{A}$ lies within Hamming distance $r^2 |\kappa|$ of some $B \in \mathcal{N}$
and $|\mathcal{N}| \le e (d + 1) (2 e / r^2)^d$. -/
theorem exists_dyadic_net_of_vcDim_le {κ : Type*} [Fintype κ] [Nonempty κ] [DecidableEq κ]
    {𝒜 : Finset (Finset κ)} (h𝒜 : 𝒜.Nonempty) {d : ℕ} (hvc : 𝒜.vcDim ≤ d) {r : ℝ}
    (hr_pos : 0 < r) (hr_le : r ≤ 1) :
    ∃ 𝒩 : Finset (Finset κ), 𝒩.Nonempty ∧ 𝒩 ⊆ 𝒜 ∧
      (∀ A ∈ 𝒜, ∃ B ∈ 𝒩, ((symmDiff A B).card : ℝ) ≤ r ^ 2 * Fintype.card κ) ∧
      (𝒩.card : ℝ) ≤ Real.exp 1 * (d + 1) * (2 * Real.exp 1 / r ^ 2) ^ d := by
  have hcard_pos : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.mpr Fintype.card_pos
  let s : ℝ := r ^ 2 * Fintype.card κ
  have hs_pos : 0 < s := mul_pos (sq_pos_of_pos hr_pos) hcard_pos
  have hs_le : s ≤ 2 * Real.exp 1 * ((Finset.univ : Finset κ).card : ℝ) := by
    have hr2_le : r ^ 2 ≤ 1 := by nlinarith
    have hexp : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
    simp only [Finset.card_univ, s]; nlinarith
  obtain ⟨𝒩, h𝒩𝒜, h𝒩sep, h𝒩cov⟩ :=
    Finset.exists_subset_isHammingSeparated_forall_exists_card_symmDiff_le 𝒜 hs_pos
  have h𝒩ne : 𝒩.Nonempty := let ⟨A, hA⟩ := h𝒜; let ⟨B, hB, _⟩ := h𝒩cov A hA; ⟨B, hB⟩
  have hcard_haussler := h𝒩sep.card_le_haussler
    (fun A _ ↦ Finset.mem_powerset.mpr (Finset.subset_univ A))
    ((Finset.vcDim_mono h𝒩𝒜).trans hvc) hs_pos hs_le
  have hsimp : 2 * Real.exp 1 * ((Finset.univ : Finset κ).card : ℝ) / s =
      2 * Real.exp 1 / r ^ 2 := by
    simp only [Finset.card_univ, s]; field_simp [hcard_pos.ne', hr_pos.ne']
  rw [hsimp] at hcard_haussler
  exact ⟨𝒩, h𝒩ne, h𝒩𝒜, h𝒩cov, hcard_haussler⟩

private lemma log_nat_add_one_le_mul_log_two (d : ℕ) :
    Real.log ((d : ℝ) + 1) ≤ (d : ℝ) * Real.log 2 := by
  calc Real.log ((d : ℝ) + 1) ≤ Real.log ((2 : ℝ) ^ d) :=
        Real.log_le_log (by positivity) (by exact_mod_cast Nat.lt_two_pow_self (n := d))
    _ = (d : ℝ) * Real.log 2 := Real.log_pow 2 d

private lemma log_two_mul_haussler_le {d k : ℕ} (hd : 1 ≤ d) {m : ℝ} (hm_pos : 0 < m)
    (hm_le : m ≤ Real.exp 1 * (d + 1) * (2 * Real.exp 1 / ((2 : ℝ) ^ (-(k : ℤ))) ^ 2) ^ d) :
    2 * Real.log (2 * m) ≤ (d : ℝ) * (9 + 3 * (k : ℝ)) := by
  have hd_ge : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hbase_eq : 2 * Real.exp 1 / ((2 : ℝ) ^ (-(k : ℤ))) ^ 2 =
      Real.exp 1 * (2 : ℝ) ^ (2 * k + 1) := by
    rw [← zpow_natCast ((2 : ℝ) ^ (-(k : ℤ))) 2, ← zpow_mul, div_eq_mul_inv, ← zpow_neg,
      show -(-(k : ℤ) * (2 : ℕ)) = ((2 * k : ℕ) : ℤ) by push_cast; ring, zpow_natCast, pow_succ]
    ring
  rw [hbase_eq] at hm_le
  have hlog_le : Real.log (2 * m) ≤
      Real.log (2 * (Real.exp 1 * (d + 1) * (Real.exp 1 * (2 : ℝ) ^ (2 * k + 1)) ^ d)) :=
    Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_left hm_le zero_le_two)
  have hexp_ne : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
  have hd1_ne : (d : ℝ) + 1 ≠ 0 := by positivity
  have h2pow_ne : (2 : ℝ) ^ (2 * k + 1) ≠ 0 := by positivity
  have hterm_ne : (Real.exp 1 * (2 : ℝ) ^ (2 * k + 1)) ^ d ≠ 0 := by positivity
  have hexpand :
      Real.log (2 * (Real.exp 1 * (d + 1) * (Real.exp 1 * (2 : ℝ) ^ (2 * k + 1)) ^ d)) =
        Real.log 2 + 1 + Real.log ((d : ℝ) + 1) +
          (d : ℝ) * (1 + ((2 * k + 1 : ℕ) : ℝ) * Real.log 2) := by
    rw [Real.log_mul two_ne_zero (by positivity), Real.log_mul (by positivity) hterm_ne,
      Real.log_mul hexp_ne hd1_ne, Real.log_exp, Real.log_pow,
      Real.log_mul hexp_ne h2pow_ne, Real.log_exp, Real.log_pow]
    ring
  have hlogd := log_nat_add_one_le_mul_log_two d
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_lt : Real.log 2 < 7 / 10 := lt_trans Real.log_two_lt_d9 (by norm_num)
  rw [hexpand] at hlog_le; push_cast at hlog_le
  have hstep1 : Real.log (2 * m) ≤ (d : ℝ) * (2 + (2 * (k : ℝ) + 3) * Real.log 2) := by nlinarith
  have hstep2 : 2 * (2 + (2 * (k : ℝ) + 3) * Real.log 2) ≤ 9 + 3 * (k : ℝ) := by
    nlinarith [Nat.cast_nonneg (α := ℝ) k]
  nlinarith

private lemma sqrt_nine_add_three_mul_le (k : ℕ) :
    √(9 + 3 * (k : ℝ)) ≤ 25 / 8 + 3 / 8 * (k : ℝ) := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have hsq : (25 / 8 + 3 / 8 * (k : ℝ)) ^ 2 - (9 + 3 * (k : ℝ)) =
      (3 / 8 * (k : ℝ) - 7 / 8) ^ 2 := by ring
  linarith [hsq, sq_nonneg (3 / 8 * (k : ℝ) - 7 / 8)]

private lemma sum_Icc_two_pow_neg_pred_le (K : ℕ) :
    ∑ k ∈ Finset.Icc 1 K, (2 : ℝ) ^ (-((k - 1 : ℕ) : ℤ)) ≤ 2 := by
  have hbij : ∑ k ∈ Finset.Icc 1 K, (2 : ℝ) ^ (-((k - 1 : ℕ) : ℤ)) =
      ∑ j ∈ Finset.range K, ((1 / 2 : ℝ)) ^ j :=
    Finset.sum_bij (fun k _ ↦ k - 1)
      (fun k hk ↦ Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hk; omega))
      (fun k₁ hk₁ k₂ hk₂ heq ↦ by rw [Finset.mem_Icc] at hk₁ hk₂; omega)
      (fun j hj ↦ ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at hj; omega⟩,
        by omega⟩)
      (fun k _ ↦ by rw [zpow_neg, zpow_natCast, one_div, inv_pow])
  rw [hbij, geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
  have hpow_nn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ K := by positivity
  have hrew : ((1 / 2 : ℝ) ^ K - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ K := by ring
  linarith

private lemma sum_Icc_nat_mul_two_pow_neg_pred_le (K : ℕ) :
    ∑ k ∈ Finset.Icc 1 K, (k : ℝ) * (2 : ℝ) ^ (-((k - 1 : ℕ) : ℤ)) ≤ 4 := by
  have hsum : ∀ n : ℕ, 1 ≤ n →
      ∑ k ∈ Finset.Icc 1 n, (k : ℝ) * (2 : ℝ) ^ (-((k - 1 : ℕ) : ℤ)) =
        4 - ((n : ℝ) + 2) * (1 / 2 : ℝ) ^ (n - 1) := by
    intro n hn
    induction n with
    | zero => omega
    | succ m ih =>
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · norm_num
      · have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp : m + 1 ∉ Finset.Icc 1 m), ih hm]
        simp only [Nat.add_sub_cancel]
        have hpow_m : (2 : ℝ) ^ (-(m : ℤ)) = (1 / 2 : ℝ) ^ m := by
          rw [zpow_neg, zpow_natCast, one_div, inv_pow]
        have hpow_pred : (1 / 2 : ℝ) ^ m = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (m - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ]
          ring
        rw [hpow_m, hpow_pred]; push_cast; ring
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · simp
  · rw [hsum K hK]
    have hnn : 0 ≤ ((K : ℝ) + 2) * (1 / 2 : ℝ) ^ (K - 1) := by positivity
    linarith

private lemma chaining_series_le (K : ℕ) {d : ℕ} :
    ∑ k ∈ Finset.Icc 1 K,
        (2 : ℝ) ^ (-((k - 1 : ℕ) : ℤ)) * √((d : ℝ) * (9 + 3 * (k : ℝ))) ≤
      (31 / 4 : ℝ) * √(d : ℝ) := by
  have h1 : ∑ k ∈ Finset.Icc 1 K,
      (2 : ℝ) ^ (-((k - 1 : ℕ) : ℤ)) * √((d : ℝ) * (9 + 3 * (k : ℝ))) ≤
      (25 / 8 * ∑ k ∈ Finset.Icc 1 K, (2 : ℝ) ^ (-((k - 1 : ℕ) : ℤ)) +
        3 / 8 * ∑ k ∈ Finset.Icc 1 K, (k : ℝ) * (2 : ℝ) ^ (-((k - 1 : ℕ) : ℤ))) * √(d : ℝ) := by
    rw [add_mul, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [Real.sqrt_mul (Nat.cast_nonneg d)]
    have hmul : (2 : ℝ) ^ (-((k - 1 : ℕ) : ℤ)) * (√(d : ℝ) * √(9 + 3 * (k : ℝ))) ≤
        (2 : ℝ) ^ (-((k - 1 : ℕ) : ℤ)) * (√(d : ℝ) * (25 / 8 + 3 / 8 * (k : ℝ))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (sqrt_nine_add_three_mul_le k) (Real.sqrt_nonneg _))
        (by positivity)
    linarith
  have h2 := sum_Icc_two_pow_neg_pred_le K
  have h3 := sum_Icc_nat_mul_two_pow_neg_pred_le K
  have hsd_nn : (0 : ℝ) ≤ √(d : ℝ) := Real.sqrt_nonneg _
  nlinarith

end HausslerDyadicNet

/-! ### 3. Exact-Termination Dyadic Tree Chaining for VC Indicator Classes -/

section VCChaining

private lemma normalizedRademacher_indicator_sub_hasSubgaussianMGF {κ : Type*} [Fintype κ]
    [DecidableEq κ] (A B : Finset κ) :
    HasSubgaussianMGF
      (fun ε : κ → ℝ ↦
        (√(Fintype.card κ : ℝ))⁻¹ *
          ∑ i : κ, ε i * ((if i ∈ A then (1 : ℝ) else 0) - (if i ∈ B then (1 : ℝ) else 0)))
      ((Real.toNNReal (√(((symmDiff A B).card : ℝ) / Fintype.card κ))) ^ 2)
      (Measure.pi fun _ : κ ↦ TauCeti.Probability.rademacherMeasure) := by
  let fA : κ → ℝ := fun i ↦ if i ∈ A then 1 else 0
  let fB : κ → ℝ := fun i ↦ if i ∈ B then 1 else 0
  have hsub := (isSubgaussianIncrementProcess_normalizedRademacherProcess
    (x := id (α := κ))).hasSubgaussianMGF_sub (toEmpiricalL2 id fA) (toEmpiricalL2 id fB)
  have hdist : empiricalL2Dist (id : κ → κ) fA fB =
      √(((symmDiff A B).card : ℝ) / Fintype.card κ) := by
    rw [empiricalL2Dist_def, empiricalExpectation_def]; congr 1
    have hsum : ∑ i : κ, (fA (id i) - fB (id i)) ^ 2 = ((symmDiff A B).card : ℝ) := by
      have hterm : ∀ i : κ, (fA (id i) - fB (id i)) ^ 2 =
          if i ∈ symmDiff A B then (1 : ℝ) else 0 := fun i ↦ by
        by_cases hA : i ∈ A <;> by_cases hB : i ∈ B <;>
          simp [fA, fB, Finset.mem_symmDiff, hA, hB]
      simp_rw [hterm, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [hsum, div_eq_inv_mul]
  have hpar : ((1 * nndist (toEmpiricalL2 id fA) (toEmpiricalL2 id fB)) ^ 2 : ℝ≥0) =
      (Real.toNNReal (√(((symmDiff A B).card : ℝ) / Fintype.card κ))) ^ 2 := by
    apply NNReal.coe_injective; push_cast
    rw [one_mul, dist_toEmpiricalL2, hdist, Real.coe_toNNReal _ (Real.sqrt_nonneg _)]
  rw [hpar] at hsub
  refine hsub.congr (ae_of_all _ fun ε ↦ ?_)
  dsimp only
  rw [toEmpiricalL2_symm_apply, toEmpiricalL2_symm_apply, toEmpiricalL2_apply, toEmpiricalL2_apply,
    normalizedRademacherProcess_def, normalizedRademacherProcess_def, ← mul_sub,
    ← Finset.sum_sub_distrib]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [id_eq, fA, fB, ← mul_sub]

private lemma normalizedRademacher_indicator_hasSubgaussianMGF {κ : Type*} [Fintype κ]
    [Nonempty κ] [DecidableEq κ] (A : Finset κ) :
    HasSubgaussianMGF
      (fun ε : κ → ℝ ↦
        (√(Fintype.card κ : ℝ))⁻¹ * ∑ i : κ, ε i * (if i ∈ A then (1 : ℝ) else 0))
      1 (Measure.pi fun _ : κ ↦ TauCeti.Probability.rademacherMeasure) := by
  have h0 := normalizedRademacher_indicator_sub_hasSubgaussianMGF A ∅
  have hle : (Real.toNNReal (√(((symmDiff A ∅).card : ℝ) / Fintype.card κ))) ^ 2 ≤ 1 := by
    rw [← NNReal.coe_le_coe]; push_cast
    rw [Real.coe_toNNReal _ (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity)]
    exact (div_le_one (Nat.cast_pos.mpr Fintype.card_pos)).mpr
      (Nat.cast_le.mpr (Finset.card_le_univ _))
  refine (h0.mono hle).congr (ae_of_all _ fun ε ↦ ?_); simp

private lemma integral_abs_le_one_of_hasSubgaussianMGF_one {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : HasSubgaussianMGF X 1 μ) :
    ∫ ω, |X ω| ∂μ ≤ 1 := by
  have hint_sq : Integrable (fun ω ↦ X ω ^ 2) μ := (hX.memLp 2).integrable_sq
  have hint_rhs : Integrable (fun ω ↦ ((1 : ℝ) + X ω ^ 2) / 2) μ :=
    ((integrable_const (1 : ℝ)).add hint_sq).div_const 2
  have hle : ∫ ω, |X ω| ∂μ ≤ ∫ ω, ((1 : ℝ) + X ω ^ 2) / 2 ∂μ :=
    integral_mono hX.integrable.abs hint_rhs fun ω ↦ by
      nlinarith [sq_nonneg (|X ω| - 1), sq_abs (X ω)]
  have hrhs : ∫ ω, ((1 : ℝ) + X ω ^ 2) / 2 ∂μ = (1 + ∫ ω, X ω ^ 2 ∂μ) / 2 := by
    rw [integral_div, integral_add (integrable_const 1) hint_sq, integral_const, probReal_univ,
      one_smul]
  have hsq : ∫ ω, X ω ^ 2 ∂μ ≤ 1 := by simpa using hX.integral_sq_le
  linarith

private lemma exists_exact_dyadic_chain_tree {κ : Type*} [Fintype κ] [Nonempty κ] [DecidableEq κ]
    {𝒜 : Finset (Finset κ)} {A₀ : Finset κ} (hA₀ : A₀ ∈ 𝒜) {d : ℕ} (hvc : 𝒜.vcDim ≤ d) :
    ∃ (K : ℕ) (𝒩 : ℕ → Finset (Finset κ)) (parent : ℕ → Finset κ → Finset κ)
      (proj : ℕ → Finset κ → Finset κ),
      (∀ k, (𝒩 k).Nonempty) ∧
      (∀ k, 1 ≤ k → ((𝒩 k).card : ℝ) ≤ Real.exp 1 * (d + 1) *
        (2 * Real.exp 1 / ((2 : ℝ) ^ (-(k : ℤ))) ^ 2) ^ d) ∧
      (∀ k, ∀ u ∈ 𝒩 k, ((symmDiff u (parent k u)).card : ℝ) ≤
        ((2 : ℝ) ^ (-((k - 1 : ℕ) : ℤ))) ^ 2 * Fintype.card κ) ∧
      (∀ A ∈ 𝒜, proj K A = A ∧ proj 0 A = A₀ ∧
        (∀ k, k ≤ K → proj k A ∈ 𝒩 k) ∧
        (∀ k, 1 ≤ k → k ≤ K → proj (k - 1) A = parent k (proj k A))) := by
  have h𝒜' : 𝒜.Nonempty := ⟨A₀, hA₀⟩
  obtain ⟨K, hK⟩ := exists_nat_gt (Fintype.card κ : ℝ)
  have hr_term : ((2 : ℝ) ^ (-(K : ℤ))) ^ 2 * (Fintype.card κ : ℝ) < 1 := by
    have hK_lt : (Fintype.card κ : ℝ) < (2 : ℝ) ^ K :=
      hK.trans (by exact_mod_cast Nat.lt_two_pow_self (n := K))
    have h2K_ge : (1 : ℝ) ≤ (2 : ℝ) ^ K := one_le_pow₀ (by norm_num)
    rw [zpow_neg, zpow_natCast, inv_pow, inv_mul_lt_iff₀ (by positivity)]; nlinarith
  have hnet_ex : ∀ k : ℕ, 1 ≤ k →
      ∃ 𝒩 : Finset (Finset κ), 𝒩.Nonempty ∧ 𝒩 ⊆ 𝒜 ∧
        (∀ A ∈ 𝒜, ∃ B ∈ 𝒩, ((symmDiff A B).card : ℝ) ≤
          ((2 : ℝ) ^ (-(k : ℤ))) ^ 2 * Fintype.card κ) ∧
        (𝒩.card : ℝ) ≤ Real.exp 1 * (d + 1) *
          (2 * Real.exp 1 / ((2 : ℝ) ^ (-(k : ℤ))) ^ 2) ^ d := fun k _ ↦
    exists_dyadic_net_of_vcDim_le h𝒜' hvc (zpow_pos zero_lt_two _)
      (by rw [zpow_neg, zpow_natCast]; exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num)))
  let 𝒩 : ℕ → Finset (Finset κ) := fun k ↦
    if hk : 1 ≤ k then Classical.choose (hnet_ex k hk) else {A₀}
  have h𝒩_ne (k : ℕ) : (𝒩 k).Nonempty := by
    by_cases hk : 1 ≤ k
    · simp only [𝒩, dite_eq_left_of_eq_true (eq_true hk)]
      exact (Classical.choose_spec (hnet_ex k hk)).1
    · simp only [𝒩, dite_eq_right_of_eq_false (eq_false hk)]; exact Finset.singleton_nonempty A₀
  have h𝒩_sub (k : ℕ) : 𝒩 k ⊆ 𝒜 := by
    by_cases hk : 1 ≤ k
    · simp only [𝒩, dite_eq_left_of_eq_true (eq_true hk)]
      exact (Classical.choose_spec (hnet_ex k hk)).2.1
    · simp only [𝒩, dite_eq_right_of_eq_false (eq_false hk)]
      exact Finset.singleton_subset_iff.mpr hA₀
  have h𝒩_cov : ∀ k : ℕ, ∀ A ∈ 𝒜, ∃ B ∈ 𝒩 k,
      ((symmDiff A B).card : ℝ) ≤ ((2 : ℝ) ^ (-(k : ℤ))) ^ 2 * Fintype.card κ := fun k A hA ↦ by
    by_cases hk : 1 ≤ k
    · simp only [𝒩, dite_eq_left_of_eq_true (eq_true hk)]
      exact (Classical.choose_spec (hnet_ex k hk)).2.2.1 A hA
    · have hk0 : k = 0 := by omega
      subst hk0; refine ⟨A₀, by simp [𝒩], ?_⟩
      simp only [CharP.cast_eq_zero, neg_zero, zpow_zero, one_pow, one_mul]
      exact Nat.cast_le.mpr (Finset.card_le_univ _)
  have h𝒩_card (k : ℕ) (hk : 1 ≤ k) :
      ((𝒩 k).card : ℝ) ≤ Real.exp 1 * (d + 1) *
        (2 * Real.exp 1 / ((2 : ℝ) ^ (-(k : ℤ))) ^ 2) ^ d := by
    simp only [𝒩, dite_eq_left_of_eq_true (eq_true hk)]
    exact (Classical.choose_spec (hnet_ex k hk)).2.2.2
  have hparent_ex : ∀ (k : ℕ) (u : Finset κ), ∃ v : Finset κ,
      u ∈ 𝒩 k → v ∈ 𝒩 (k - 1) ∧
        ((symmDiff u v).card : ℝ) ≤ ((2 : ℝ) ^ (-((k - 1 : ℕ) : ℤ))) ^ 2 * Fintype.card κ :=
    fun k u ↦ by
      by_cases hu : u ∈ 𝒩 k
      · obtain ⟨v, hv, hdist⟩ := h𝒩_cov (k - 1) u (h𝒩_sub k hu)
        exact ⟨v, fun _ ↦ ⟨hv, hdist⟩⟩
      · exact ⟨A₀, fun h ↦ (hu h).elim⟩
  choose parent hparent using hparent_ex
  have hπK_eq : ∀ A ∈ 𝒜, A ∈ 𝒩 K := fun A hA ↦ by
    obtain ⟨B, hB, hdist⟩ := h𝒩_cov K A hA
    have hcard_lt : (symmDiff A B).card < 1 := by exact_mod_cast hdist.trans_lt hr_term
    have hAB : A = B := symmDiff_eq_bot.mp (Finset.card_eq_zero.mp (by omega))
    exact hAB ▸ hB
  let chainStep : ℕ → Finset κ → Finset κ := fun m A ↦
    Nat.rec A (fun j prev ↦ parent (K - j) prev) m
  have hchainStep_mem : ∀ m ≤ K, ∀ A ∈ 𝒜, chainStep m A ∈ 𝒩 (K - m) := by
    intro m hm A hA
    induction m with
    | zero => simpa [chainStep] using hπK_eq A hA
    | succ j ih =>
      have hprev := ih (by omega)
      rw [show K - (j + 1) = (K - j) - 1 by omega]
      exact (hparent (K - j) (chainStep j A) hprev).1
  let proj : ℕ → Finset κ → Finset κ := fun k A ↦ chainStep (K - k) A
  refine ⟨K, 𝒩, parent, proj, h𝒩_ne, h𝒩_card, fun k u hu ↦ (hparent k u hu).2, fun A hA ↦ ?_⟩
  refine ⟨by simp [proj, chainStep], ?_, fun k hk ↦ ?_, fun k hk1 hkK ↦ ?_⟩
  · have hmem : proj 0 A ∈ 𝒩 0 := by simpa [proj] using hchainStep_mem K le_rfl A hA
    have h𝒩0 : 𝒩 0 = {A₀} := by simp [𝒩]
    rw [h𝒩0, Finset.mem_singleton] at hmem
    exact hmem
  · have := hchainStep_mem (K - k) (Nat.sub_le K k) A hA
    rwa [Nat.sub_sub_self hk] at this
  · dsimp only [proj]
    rw [show K - (k - 1) = (K - k) + 1 by omega]
    change parent (K - (K - k)) (chainStep (K - k) A) = parent k (chainStep (K - k) A)
    rw [Nat.sub_sub_self hkK]

private lemma integral_sup'_abs_normalizedRademacher_finset_le {κ : Type*} [Fintype κ]
    [Nonempty κ] [DecidableEq κ] {𝒜 : Finset (Finset κ)} (h𝒜 : 𝒜.Nonempty) {d : ℕ}
    (hd : 1 ≤ d) (hvc : 𝒜.vcDim ≤ d) :
    ∫ ε, 𝒜.sup' h𝒜 (fun A ↦
        |(√(Fintype.card κ : ℝ))⁻¹ * ∑ i : κ, ε i * (if i ∈ A then (1 : ℝ) else 0)|)
      ∂(Measure.pi fun _ : κ ↦ TauCeti.Probability.rademacherMeasure) ≤
      (35 / 4 : ℝ) * √(d : ℝ) := by
  let μ : Measure (κ → ℝ) := Measure.pi fun _ : κ ↦ TauCeti.Probability.rademacherMeasure
  let Z : Finset κ → (κ → ℝ) → ℝ := fun A ε ↦
    (√(Fintype.card κ : ℝ))⁻¹ * ∑ i : κ, ε i * (if i ∈ A then (1 : ℝ) else 0)
  have hZ_sub (A B : Finset κ) :
      HasSubgaussianMGF (fun ε ↦ Z A ε - Z B ε)
        ((Real.toNNReal (√(((symmDiff A B).card : ℝ) / Fintype.card κ))) ^ 2) μ :=
    (normalizedRademacher_indicator_sub_hasSubgaussianMGF A B).congr (ae_of_all _ fun ε ↦ by
      simp only [Z, ← mul_sub, ← Finset.sum_sub_distrib, ← mul_sub])
  have hZ_one (A : Finset κ) : HasSubgaussianMGF (Z A) 1 μ :=
    normalizedRademacher_indicator_hasSubgaussianMGF A
  obtain ⟨A₀, hA₀⟩ := h𝒜
  have h𝒜' : 𝒜.Nonempty := ⟨A₀, hA₀⟩
  have hcard_pos : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.mpr Fintype.card_pos
  -- Step 1: Build the exact-termination dyadic chaining tree and telescope pointwise.
  obtain ⟨K, 𝒩, parent, proj, h𝒩_ne, h𝒩_card, hparent_dist, hproj⟩ :=
    exists_exact_dyadic_chain_tree hA₀ hvc
  have hpt_bound : ∀ ε : κ → ℝ,
      𝒜.sup' h𝒜' (fun A ↦ |Z A ε|) ≤
        |Z A₀ ε| +
          ∑ k ∈ Finset.Icc 1 K,
            (𝒩 k).sup' (h𝒩_ne k) (fun u ↦ |Z u ε - Z (parent k u) ε|) := fun ε ↦ by
    refine Finset.sup'_le h𝒜' _ fun A hA ↦ ?_
    obtain ⟨hπK, hπ0, hπmem, hπpar⟩ := hproj A hA
    have htel : Z A ε - Z A₀ ε =
        ∑ k ∈ Finset.Icc 1 K, (Z (proj k A) ε - Z (proj (k - 1) A) ε) := by
      have hbij : ∑ k ∈ Finset.Icc 1 K, (Z (proj k A) ε - Z (proj (k - 1) A) ε) =
          ∑ j ∈ Finset.range K, (Z (proj (j + 1) A) ε - Z (proj j A) ε) :=
        Finset.sum_bij (fun k _ ↦ k - 1)
          (fun k hk ↦ Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hk; omega))
          (fun k₁ hk₁ k₂ hk₂ h ↦ by rw [Finset.mem_Icc] at hk₁ hk₂; omega)
          (fun j hj ↦ ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at hj; omega⟩,
            by omega⟩)
          (fun k hk ↦ by rw [Finset.mem_Icc] at hk; rw [show k - 1 + 1 = k by omega])
      rw [hbij, Finset.sum_range_sub (fun j ↦ Z (proj j A) ε) K, hπK, hπ0]
    have habs_le : |Z A ε| ≤ |Z A₀ ε| + |Z A ε - Z A₀ ε| := by
      simpa [add_comm] using abs_add_le (Z A₀ ε) (Z A ε - Z A₀ ε)
    refine habs_le.trans (add_le_add_right ?_ _)
    rw [htel]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
    obtain ⟨hk1, hkK⟩ := Finset.mem_Icc.mp hk
    rw [hπpar k hk1 hkK]
    exact Finset.le_sup' (fun u ↦ |Z u ε - Z (parent k u) ε|) (hπmem k hkK)
  -- Step 2: Establish levelwise sub-Gaussian increment parameters and integrate.
  have hlevel_sg (k : ℕ) : ∀ u ∈ 𝒩 k,
      HasSubgaussianMGF (fun ε ↦ Z u ε - Z (parent k u) ε)
        ((Real.toNNReal ((2 : ℝ) ^ (-((k - 1 : ℕ) : ℤ)))) ^ 2) μ := fun u hu ↦ by
    refine (hZ_sub u (parent k u)).mono ?_
    rw [← NNReal.coe_le_coe]; push_cast
    rw [Real.coe_toNNReal _ (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity),
      Real.coe_toNNReal _ (by positivity)]
    exact (div_le_iff₀ hcard_pos).mpr (hparent_dist k u hu)
  have hint_lhs : Integrable (fun ε ↦ 𝒜.sup' h𝒜' (fun A ↦ |Z A ε|)) μ :=
    integrable_sup'_abs_of_hasSubgaussianMGF h𝒜' (fun A _ ↦ hZ_one A)
  have hint_level (k : ℕ) :
      Integrable (fun ε ↦ (𝒩 k).sup' (h𝒩_ne k) (fun u ↦ |Z u ε - Z (parent k u) ε|)) μ :=
    integrable_sup'_abs_of_hasSubgaussianMGF (h𝒩_ne k) (hlevel_sg k)
  have hint_rhs :
      Integrable (fun ε ↦ |Z A₀ ε| +
        ∑ k ∈ Finset.Icc 1 K,
          (𝒩 k).sup' (h𝒩_ne k) (fun u ↦ |Z u ε - Z (parent k u) ε|)) μ :=
    (hZ_one A₀).integrable.abs.add (integrable_finsetSum _ fun k _ ↦ hint_level k)
  have hint_le : ∫ ε, 𝒜.sup' h𝒜' (fun A ↦ |Z A ε|) ∂μ ≤
      ∫ ε, (|Z A₀ ε| +
        ∑ k ∈ Finset.Icc 1 K,
          (𝒩 k).sup' (h𝒩_ne k) (fun u ↦ |Z u ε - Z (parent k u) ε|)) ∂μ :=
    integral_mono hint_lhs hint_rhs hpt_bound
  rw [integral_add (hZ_one A₀).integrable.abs (integrable_finsetSum _ fun k _ ↦ hint_level k),
    integral_finsetSum _ fun k _ ↦ hint_level k] at hint_le
  -- Step 3: Apply Pisier's maximal inequality per scale and sum the geometric-linear series.
  have hbase : ∫ ε, |Z A₀ ε| ∂μ ≤ 1 := integral_abs_le_one_of_hasSubgaussianMGF_one (hZ_one A₀)
  have hsum_le :
      ∑ k ∈ Finset.Icc 1 K,
          ∫ ε, (𝒩 k).sup' (h𝒩_ne k) (fun u ↦ |Z u ε - Z (parent k u) ε|) ∂μ ≤
        ∑ k ∈ Finset.Icc 1 K,
          (2 : ℝ) ^ (-((k - 1 : ℕ) : ℤ)) * √((d : ℝ) * (9 + 3 * (k : ℝ))) := by
    refine Finset.sum_le_sum fun k hk ↦ ?_
    obtain ⟨hk1, _⟩ := Finset.mem_Icc.mp hk
    refine (integral_sup'_abs_le_sqrt_of_hasSubgaussianMGF (h𝒩_ne k) (hlevel_sg k)).trans ?_
    have hpow_nn : (0 : ℝ) ≤ (2 : ℝ) ^ (-((k - 1 : ℕ) : ℤ)) := by positivity
    have hlog := log_two_mul_haussler_le hd (k := k)
      (Nat.cast_pos.mpr (h𝒩_ne k).card_pos) (h𝒩_card k hk1)
    have hrew : 2 * (((Real.toNNReal ((2 : ℝ) ^ (-((k - 1 : ℕ) : ℤ)))) ^ 2 : ℝ≥0) : ℝ) *
        Real.log (2 * ((𝒩 k).card : ℝ)) =
        ((2 : ℝ) ^ (-((k - 1 : ℕ) : ℤ))) ^ 2 * (2 * Real.log (2 * ((𝒩 k).card : ℝ))) := by
      push_cast; rw [Real.coe_toNNReal _ hpow_nn]; ring
    rw [hrew, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hpow_nn]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hlog) hpow_nn
  have hseries := chaining_series_le K (d := d)
  have h1_le_sqrt : (1 : ℝ) ≤ √(d : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg d)]
    exact_mod_cast (by omega : 1 ^ 2 ≤ d)
  linarith

private lemma abs_inv_card_sum_indicator_eq {α κ : Type*} [Fintype κ] [Nonempty κ] [DecidableEq κ]
    (x : κ → α) (ε : κ → ℤˣ) {C : Set α} {A : Finset κ} (hCA : ∀ i : κ, i ∈ A ↔ x i ∈ C) :
    |(Fintype.card κ : ℝ)⁻¹ * ∑ i : κ, ((ε i : ℤ) : ℝ) * C.indicator (1 : α → ℝ) (x i)| =
      (√(Fintype.card κ : ℝ))⁻¹ *
        |(√(Fintype.card κ : ℝ))⁻¹ *
          ∑ i : κ, ((ε i : ℤ) : ℝ) * (if i ∈ A then (1 : ℝ) else 0)| := by
  have hcard_pos : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.mpr Fintype.card_pos
  have hnn : (0 : ℝ) ≤ (√(Fintype.card κ : ℝ))⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
  rw [← abs_of_nonneg hnn, ← abs_mul, abs_of_nonneg hnn, ← mul_assoc, ← mul_inv,
    Real.mul_self_sqrt hcard_pos.le]
  congr 2; refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : x i ∈ C
  · simp [hi, (hCA i).mpr hi]
  · have hnot : i ∉ A := fun h ↦ hi ((hCA i).mp h)
    simp [hi, hnot]

/-- **Dimension-free / logarithm-free VC empirical Rademacher complexity bound**
(Talagrand--Haussler chaining): if `HasVCDimLe 𝒞 d` with $1 \le d$, then for every nonempty
finite sample $x : \kappa \to \alpha$,
$\widehat{\mathfrak{R}}_x^{\mathrm{abs}}(\mathcal{I}_{\mathcal{C}}) \le
\frac{35}{4}\sqrt{d / |\kappa|}$. -/
theorem HasVCDimLe.absEmpiricalRademacherComplexity_indicatorClass_le_baraud
    {α κ : Type*} [Fintype κ] [Nonempty κ] {𝒞 : Set (Set α)} {d : ℕ}
    (hvc : HasVCDimLe 𝒞 d) (hd : 1 ≤ d) (x : κ → α) :
    absEmpiricalRademacherComplexity (indicatorClass 𝒞) x ≤
      (35 / 4 : ℝ) * √((d : ℝ) / Fintype.card κ) := by
  classical
  rcases 𝒞.eq_empty_or_nonempty with rfl | h𝒞
  · rw [indicatorClass_empty, absEmpiricalRademacherComplexity_empty]; positivity
  let 𝒜 : Finset (Finset κ) := tupleTrace 𝒞 x
  have h𝒜 : 𝒜.Nonempty := tupleTrace_nonempty_iff.mpr h𝒞
  have hrad_eq : absEmpiricalRademacherComplexity (indicatorClass 𝒞) x =
      (√(Fintype.card κ : ℝ))⁻¹ *
        ∫ ε, 𝒜.sup' h𝒜 (fun A ↦
          |(√(Fintype.card κ : ℝ))⁻¹ * ∑ i : κ, ε i * (if i ∈ A then (1 : ℝ) else 0)|)
        ∂(Measure.pi fun _ : κ ↦ TauCeti.Probability.rademacherMeasure) := by
    have hbr := integral_pi_rademacherMeasure_eq_expect (κ := κ) (fun ε ↦
      𝒜.sup' h𝒜 (fun A ↦
        |(√(Fintype.card κ : ℝ))⁻¹ * ∑ i : κ, ε i * (if i ∈ A then (1 : ℝ) else 0)|))
    dsimp only at hbr
    rw [hbr, absEmpiricalRademacherComplexity_def, Finset.mul_expect]
    refine Finset.expect_congr rfl fun ε _ ↦ ?_
    have hnn : (0 : ℝ) ≤ (√(Fintype.card κ : ℝ))⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
    rw [Finset.mul₀_sup' hnn _ 𝒜 h𝒜, Finset.sup'_eq_csSup_image]
    congr 1; ext y
    simp only [Set.mem_image, Finset.mem_coe, mem_indicatorClass_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨C, hC, rfl⟩, rfl⟩
      exact ⟨Finset.univ.filter fun i : κ ↦ x i ∈ C, filter_mem_tupleTrace hC x,
        (abs_inv_card_sum_indicator_eq x ε (fun i ↦ by simp)).symm⟩
    · rintro ⟨A, hA, rfl⟩
      obtain ⟨C, hC, hCA⟩ := mem_tupleTrace_iff.mp hA
      exact ⟨C.indicator (1 : α → ℝ), ⟨C, hC, rfl⟩, abs_inv_card_sum_indicator_eq x ε hCA⟩
  rw [hrad_eq]
  have hchain := integral_sup'_abs_normalizedRademacher_finset_le h𝒜 hd (vcDim_tupleTrace_le hvc x)
  calc (√(Fintype.card κ : ℝ))⁻¹ *
        ∫ ε, 𝒜.sup' h𝒜 (fun A ↦
          |(√(Fintype.card κ : ℝ))⁻¹ * ∑ i : κ, ε i * (if i ∈ A then (1 : ℝ) else 0)|)
        ∂(Measure.pi fun _ : κ ↦ TauCeti.Probability.rademacherMeasure)
      ≤ (√(Fintype.card κ : ℝ))⁻¹ * ((35 / 4 : ℝ) * √(d : ℝ)) :=
        mul_le_mul_of_nonneg_left hchain (inv_nonneg.mpr (Real.sqrt_nonneg _))
    _ = (35 / 4 : ℝ) * √((d : ℝ) / Fintype.card κ) := by
        rw [Real.sqrt_div (Nat.cast_nonneg d), div_eq_mul_inv]; ring

/-- Edge case $d = 0$: if `HasVCDimLe 𝒞 0`, then `tupleTrace 𝒞 x` has cardinality at most $1$ and
$\widehat{\mathfrak{R}}_x^{\mathrm{abs}}(\mathcal{I}_{\mathcal{C}}) \le
1 / \sqrt{|\kappa|}$. -/
theorem HasVCDimLe.absEmpiricalRademacherComplexity_indicatorClass_le_inv_sqrt_zero
    {α κ : Type*} [Fintype κ] [Nonempty κ] {𝒞 : Set (Set α)} (hvc : HasVCDimLe 𝒞 0) (x : κ → α) :
    absEmpiricalRademacherComplexity (indicatorClass 𝒞) x ≤ (√(Fintype.card κ : ℝ))⁻¹ := by
  classical
  rcases 𝒞.eq_empty_or_nonempty with rfl | h𝒞
  · rw [indicatorClass_empty, absEmpiricalRademacherComplexity_empty]; positivity
  let 𝒜 : Finset (Finset κ) := tupleTrace 𝒞 x
  have h𝒜 : 𝒜.Nonempty := tupleTrace_nonempty_iff.mpr h𝒞
  have hcard1 : 𝒜.card ≤ 1 := by simpa using hvc.card_tupleTrace_le_add_one_pow x
  obtain ⟨A₀, hA₀eq⟩ := Finset.card_eq_one.mp (le_antisymm hcard1 (Finset.one_le_card.mpr h𝒜))
  have hrad_eq : absEmpiricalRademacherComplexity (indicatorClass 𝒞) x =
      (√(Fintype.card κ : ℝ))⁻¹ *
        ∫ ε, |(√(Fintype.card κ : ℝ))⁻¹ * ∑ i : κ, ε i * (if i ∈ A₀ then (1 : ℝ) else 0)|
        ∂(Measure.pi fun _ : κ ↦ TauCeti.Probability.rademacherMeasure) := by
    have hbr := integral_pi_rademacherMeasure_eq_expect (κ := κ) (fun ε ↦
      |(√(Fintype.card κ : ℝ))⁻¹ * ∑ i : κ, ε i * (if i ∈ A₀ then (1 : ℝ) else 0)|)
    dsimp only at hbr
    rw [hbr, absEmpiricalRademacherComplexity_def, Finset.mul_expect]
    refine Finset.expect_congr rfl fun ε _ ↦ ?_
    have himg : (fun f : α → ℝ ↦
        |(Fintype.card κ : ℝ)⁻¹ * ∑ i : κ, ((ε i : ℤ) : ℝ) * f (x i)|) '' indicatorClass 𝒞 =
        {(√(Fintype.card κ : ℝ))⁻¹ *
          |(√(Fintype.card κ : ℝ))⁻¹ *
            ∑ i : κ, ((ε i : ℤ) : ℝ) * (if i ∈ A₀ then (1 : ℝ) else 0)|} := by
      ext y; simp only [Set.mem_image, mem_indicatorClass_iff, Set.mem_singleton_iff]
      refine ⟨?_, ?_⟩
      · rintro ⟨_, ⟨C, hC, rfl⟩, rfl⟩
        have hmemA : Finset.univ.filter (fun i : κ ↦ x i ∈ C) = A₀ := by
          have h : Finset.univ.filter (fun i : κ ↦ x i ∈ C) ∈ 𝒜 := filter_mem_tupleTrace hC x
          rwa [hA₀eq, Finset.mem_singleton] at h
        exact abs_inv_card_sum_indicator_eq x ε (fun i ↦ by rw [← hmemA]; simp)
      · rintro rfl
        obtain ⟨C, hC, hCA⟩ := mem_tupleTrace_iff.mp (hA₀eq.symm ▸ Finset.mem_singleton_self A₀)
        exact ⟨C.indicator (1 : α → ℝ), ⟨C, hC, rfl⟩, abs_inv_card_sum_indicator_eq x ε hCA⟩
    rw [himg, csSup_singleton]
  rw [hrad_eq]
  have h1 := integral_abs_le_one_of_hasSubgaussianMGF_one
    (normalizedRademacher_indicator_hasSubgaussianMGF A₀)
  calc (√(Fintype.card κ : ℝ))⁻¹ *
        ∫ ε, |(√(Fintype.card κ : ℝ))⁻¹ * ∑ i : κ, ε i * (if i ∈ A₀ then (1 : ℝ) else 0)|
        ∂(Measure.pi fun _ : κ ↦ TauCeti.Probability.rademacherMeasure)
      ≤ (√(Fintype.card κ : ℝ))⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (Real.sqrt_nonneg _))
    _ = (√(Fintype.card κ : ℝ))⁻¹ := mul_one _

end VCChaining

/-! ### 4. Dimension-Free Non-i.i.d. Expected Discrepancy and Baraud's Bound -/

section NonIIDExpectationBounds

variable {α κ : Type*} [MeasurableSpace α] [Fintype κ] [Nonempty κ]

/-- **Dimension-free heterogeneous VC expected uniform discrepancy bound**: for any independent
coordinate probability laws `P : κ → Measure α` and countable measurable VC class `𝒞` with
`HasVCDimLe 𝒞 d` ($1 \le d$),
$\mathbb{E}_{\bigotimes_i P_i}[\|\hat{P}_X - \bar{P}\|_{\mathcal{I}_{\mathcal{C}}}] \le
\frac{35}{2}\sqrt{d / |\kappa|}$. -/
theorem HasVCDimLe.integral_nonIIDSupDiscrepancy_indicatorClass_le_sqrt_div
    (P : κ → Measure α) [∀ i, IsProbabilityMeasure (P i)]
    {𝒞 : Set (Set α)} {d : ℕ} (hvc : HasVCDimLe 𝒞 d) (hd : 1 ≤ d)
    (hcount : 𝒞.Countable) (hmeas : ∀ C ∈ 𝒞, MeasurableSet C) :
    ∫ x : κ → α, nonIIDSupDiscrepancy (indicatorClass 𝒞) P x ∂Measure.pi P ≤
      (35 / 2 : ℝ) * √((d : ℝ) / Fintype.card κ) := by
  have hsym := integral_nonIIDSupDiscrepancy_le_two_mul_of_bdd P hcount.indicatorClass
    (fun _ hf ↦ measurable_of_mem_indicatorClass hmeas hf) zero_le_one
    (fun _ hf a ↦ abs_le_one_of_mem_indicatorClass hf a)
  have hint : Integrable (absEmpiricalRademacherComplexity (indicatorClass 𝒞)) (Measure.pi P) :=
    (integrable_const (1 : ℝ)).mono'
      (measurable_absEmpiricalRademacherComplexity hcount.indicatorClass
        fun _ hf ↦ measurable_of_mem_indicatorClass hmeas hf).aestronglyMeasurable
      (ae_of_all _ fun x ↦
        (Real.norm_of_nonneg (absEmpiricalRademacherComplexity_nonneg _ x)).trans_le
          (absEmpiricalRademacherComplexity_le_of_bdd zero_le_one
            fun _ hf i ↦ abs_le_one_of_mem_indicatorClass hf (x i)))
  have hmean : ∫ x : κ → α, absEmpiricalRademacherComplexity (indicatorClass 𝒞) x ∂Measure.pi P ≤
      (35 / 4 : ℝ) * √((d : ℝ) / Fintype.card κ) := by
    refine (integral_mono hint (integrable_const _)
      fun x ↦ hvc.absEmpiricalRademacherComplexity_indicatorClass_le_baraud hd x).trans_eq ?_
    rw [integral_const, probReal_univ, one_smul]
  linarith

/-- **Baraud's dimension-free VC expected uniform discrepancy bound** (normalized form): for any
independent coordinate probability laws `P : κ → Measure α` and countable measurable VC class `𝒞`
with `HasVCDimLe 𝒞 d` ($1 \le d$),
$\mathbb{E}_{\bigotimes_i P_i}[\|\hat{P}_X - \bar{P}\|_{\mathcal{I}_{\mathcal{C}}}] \le
10 \sqrt{5 d / |\kappa|}$. -/
theorem HasVCDimLe.integral_nonIIDSupDiscrepancy_indicatorClass_le_baraud
    (P : κ → Measure α) [∀ i, IsProbabilityMeasure (P i)]
    {𝒞 : Set (Set α)} {d : ℕ} (hvc : HasVCDimLe 𝒞 d) (hd : 1 ≤ d)
    (hcount : 𝒞.Countable) (hmeas : ∀ C ∈ 𝒞, MeasurableSet C) :
    ∫ x : κ → α, nonIIDSupDiscrepancy (indicatorClass 𝒞) P x ∂Measure.pi P ≤
      10 * √(5 * (d : ℝ) / Fintype.card κ) := by
  refine (hvc.integral_nonIIDSupDiscrepancy_indicatorClass_le_sqrt_div P hd hcount hmeas).trans ?_
  have hconst : (35 / 2 : ℝ) ≤ 10 * √5 := by
    have hsq : (35 / 2 : ℝ) ^ 2 ≤ (10 * √5) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg (5 : ℝ)]
  have hsqrt_eq : 10 * √(5 * (d : ℝ) / Fintype.card κ) =
      (10 * √5) * √((d : ℝ) / Fintype.card κ) := by
    rw [mul_div_assoc, Real.sqrt_mul (by norm_num), mul_assoc]
  rw [hsqrt_eq]
  exact mul_le_mul_of_nonneg_right hconst (Real.sqrt_nonneg _)

/-- **Baraud's dimension-free VC expected unnormalized sum discrepancy bound**: for any independent
coordinate probability laws `P : κ → Measure α` and countable measurable VC class `𝒞` with
`HasVCDimLe 𝒞 d` ($1 \le d$),
$\mathbb{E}_{\bigotimes_i P_i}\bigl[\sup_{C \in \mathcal{C}}
\bigl|\sum_{i \in \kappa} (\mathbf{1}_C(X_i) - P_i(C))\bigr|\bigr] \le
10 \sqrt{5 |\kappa| d}$. -/
theorem HasVCDimLe.integral_sSup_abs_sum_indicator_sub_le_baraud
    (P : κ → Measure α) [∀ i, IsProbabilityMeasure (P i)]
    {𝒞 : Set (Set α)} {d : ℕ} (hvc : HasVCDimLe 𝒞 d) (hd : 1 ≤ d)
    (hcount : 𝒞.Countable) (hmeas : ∀ C ∈ 𝒞, MeasurableSet C) :
    ∫ x : κ → α,
        sSup ((fun C : Set α ↦
          |∑ i : κ, (C.indicator (1 : α → ℝ) (x i) - (P i).real C)|) '' 𝒞)
      ∂Measure.pi P ≤
      10 * √(5 * (Fintype.card κ : ℝ) * (d : ℝ)) := by
  have hcard_pos : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.mpr Fintype.card_pos
  have hrew : (fun x : κ → α ↦
      sSup ((fun C : Set α ↦
        |∑ i : κ, (C.indicator (1 : α → ℝ) (x i) - (P i).real C)|) '' 𝒞)) =
      fun x : κ → α ↦
        (Fintype.card κ : ℝ) * nonIIDSupDiscrepancy (indicatorClass 𝒞) P x :=
    funext fun x ↦ (card_mul_nonIIDSupDiscrepancy_indicatorClass hmeas P x).symm
  rw [hrew, integral_const_mul]
  have hbar := hvc.integral_nonIIDSupDiscrepancy_indicatorClass_le_baraud P hd hcount hmeas
  calc (Fintype.card κ : ℝ) *
        ∫ x : κ → α, nonIIDSupDiscrepancy (indicatorClass 𝒞) P x ∂Measure.pi P
      ≤ (Fintype.card κ : ℝ) * (10 * √(5 * (d : ℝ) / Fintype.card κ)) :=
        mul_le_mul_of_nonneg_left hbar hcard_pos.le
    _ = 10 * √(5 * (Fintype.card κ : ℝ) * (d : ℝ)) := by
        rw [mul_left_comm]; congr 1
        conv_lhs => arg 1; rw [← Real.sqrt_sq hcard_pos.le]
        rw [← Real.sqrt_mul (sq_nonneg _)]; congr 1; field_simp [hcard_pos.ne']

end NonIIDExpectationBounds

end ProbabilityTheory
