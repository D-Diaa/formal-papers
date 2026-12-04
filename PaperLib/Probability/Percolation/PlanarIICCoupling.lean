/-
Copyright (c) 2026 PaperLib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PaperLib Contributors
-/
module

public import PaperLib.Probability.Percolation.PlanarIICDoeblin
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Constructions.KolmogorovExtension

/-!
# Geometric Scale Contraction and Kolmogorov Extension for the Planar Critical IIC

This module iterates the uniform Doeblin minorization of `wiringKernel` from
`PaperLib.Probability.Percolation.PlanarIICDoeblin` across concentric hexagonal shells to prove:

1. **Geometric total-variation contraction** (`finTV_condWiringLaw_le_pow` and
   `finTV_condCylLaw_le_condWiringLaw`) on finite-box cylinder distributions conditioned on
   `originReachOutside Target`.
2. **Polynomial total-variation coupling** (`finTV_condCylLaw_shearedBox_le` and
   `finTV_triangularIIC_shearedBox_le`) with exponent
   `iicTVExponent = -Real.log (1 - doeblinDelta) / Real.log 16 > 0` and zero multiplicative
   prefactor for all `10 < r` and `100 * r < R`.
3. **Existence of Kesten's planar critical IIC measure** (`triangularIICMeasure`) via Kolmogorov
   extension (`MeasureTheory.projectiveLimit`), satisfying `IsProbabilityMeasure`,
   `triangularIICMeasure (triangularLatticeGraph.siteInfClusterEvent 0) = 1`, and cylinder
   convergence (`tendsto_cond_cyl_triangularIIC`).

## References

- H. Kesten, *The incipient infinite cluster in two-dimensional percolation*, Probab. Theory
  Related Fields **73** (1986), no. 3, 369–403.
- C. Garban, G. Pete, and O. Schramm, *Pivotal, cluster, and interface measures for critical
  planar percolation*, J. Amer. Math. Soc. **26** (2013), no. 4, 939–1024, Proposition 5.2.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory SimpleGraph Topology
open scoped ENNReal

namespace PaperLib

/-! ### Section 1: Geometric Scale Contraction and Data-Processing Bounds -/

section ScaleContractionAndKolmogorovIIC

private lemma tendsto_finset_sum_real {ι : Type*} {α : Type*} {l : Filter α}
    (s : Finset ι) {f : ι → α → ℝ} {a : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact tendsto_const_nhds
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Concentric hexagonal box `innerHexBox (4 ^ k * m)` at dyadic-quad scale `k`. -/
def scaleHexBox (m k : ℕ) : Finset (ℤ × ℤ) :=
  innerHexBox (4 ^ k * m)

lemma scaleHexBox_zero (m : ℕ) : scaleHexBox m 0 = innerHexBox m := by
  simp [scaleHexBox]

lemma scaleHexBox_succ (m k : ℕ) : scaleHexBox m (k + 1) = scaleHexBox (4 * m) k := by
  simp only [scaleHexBox, pow_succ]
  congr 1
  ring

lemma outerHexBox_eq_scaleHexBox_one (m : ℕ) : outerHexBox m = scaleHexBox m 1 := by
  simp only [outerHexBox_def, scaleHexBox, innerHexBox_def, pow_one]
  congr 1
  omega

/-- **Geometric TV contraction across `K` concentric shells**: for `m ≥ 12` and any two outer
targets containing `scaleHexBox m K`, the conditional wiring laws on `innerHexBox m` differ in
total variation by at most `(1 - doeblinDelta) ^ K`. -/
theorem finTV_condWiringLaw_le_pow (K : ℕ) :
    ∀ {m : ℕ}, 12 ≤ m → ∀ {Target₁ Target₂ : Finset (ℤ × ℤ)},
      scaleHexBox m K ⊆ Target₁ → scaleHexBox m K ⊆ Target₂ →
      finTV (condWiringLaw (innerHexBox m) Target₁) (condWiringLaw (innerHexBox m) Target₂) ≤
        (1 - doeblinDelta) ^ K := by
  induction K with
  | zero =>
    intro m _ Target₁ Target₂ h1 h2
    rw [pow_zero]
    rw [scaleHexBox_zero] at h1 h2
    exact finTV_le_one (condWiringLaw_nonneg _ _) (sum_condWiringLaw (zero_mem_innerHexBox m) h1)
      (condWiringLaw_nonneg _ _) (sum_condWiringLaw (zero_mem_innerHexBox m) h2)
  | succ K ih =>
    intro m hm Target₁ Target₂ h1 h2
    have hm1 : 1 ≤ m := by omega
    have h4m : 12 ≤ 4 * m := by omega
    rw [scaleHexBox_succ] at h1 h2
    have h4sub : innerHexBox (4 * m) ⊆ scaleHexBox (4 * m) K := by
      intro p hp
      simp only [scaleHexBox, innerHexBox_def, mem_hexBall_iff, sub_zero] at hp ⊢
      have hpow : 1 ≤ 4 ^ K := Nat.one_le_pow K 4 (by norm_num)
      have hmul : 4 * m ≤ 4 ^ K * (4 * m) := Nat.le_mul_of_pos_left _ (by omega)
      omega
    have heq_box : outerHexBox m = innerHexBox (4 * m) := by
      rw [outerHexBox_eq_scaleHexBox_one, scaleHexBox_succ, scaleHexBox_zero]
    have houter1 : outerHexBox m ⊆ Target₁ := by
      rw [heq_box]
      exact h4sub.trans h1
    have houter2 : outerHexBox m ⊆ Target₂ := by
      rw [heq_box]
      exact h4sub.trans h2
    obtain ⟨φ, hφ_le, hφ_sum⟩ := wiringKernel_doeblin hm
    have hstep_tv :
        finTV (condWiringLaw (innerHexBox m) Target₁) (condWiringLaw (innerHexBox m) Target₂) ≤
          (1 - doeblinDelta) *
            finTV (condWiringLaw (outerHexBox m) Target₁)
              (condWiringLaw (outerHexBox m) Target₂) := by
      have hp : condWiringLaw (innerHexBox m) Target₁ =
          fun M₁ ↦ ∑ M₂, condWiringLaw (outerHexBox m) Target₁ M₂ * wiringKernel m M₂ M₁ :=
        funext (condWiringLaw_step hm1 houter1)
      have hq : condWiringLaw (innerHexBox m) Target₂ =
          fun M₁ ↦ ∑ M₂, condWiringLaw (outerHexBox m) Target₂ M₂ * wiringKernel m M₂ M₁ :=
        funext (condWiringLaw_step hm1 houter2)
      rw [hp, hq]
      have hdoeb := finTV_kernel_doeblin_le
        (sum_condWiringLaw (innerHexBox_subset_outerHexBox (zero_mem_innerHexBox m)) houter1)
        (sum_condWiringLaw (innerHexBox_subset_outerHexBox (zero_mem_innerHexBox m)) houter2)
        (sum_wiringKernel hm1) hφ_le
      exact hdoeb.trans (mul_le_mul_of_nonneg_right (sub_le_sub_left hφ_sum 1) (finTV_nonneg _ _))
    have hih : finTV (condWiringLaw (outerHexBox m) Target₁)
        (condWiringLaw (outerHexBox m) Target₂) ≤ (1 - doeblinDelta) ^ K := by
      rw [heq_box]
      exact ih h4m h1 h2
    have h1d : 0 ≤ 1 - doeblinDelta := sub_nonneg.mpr doeblinDelta_lt_one.le
    calc finTV (condWiringLaw (innerHexBox m) Target₁) (condWiringLaw (innerHexBox m) Target₂)
        ≤ (1 - doeblinDelta) *
            finTV (condWiringLaw (outerHexBox m) Target₁)
              (condWiringLaw (outerHexBox m) Target₂) := hstep_tv
      _ ≤ (1 - doeblinDelta) * (1 - doeblinDelta) ^ K :=
            mul_le_mul_of_nonneg_left hih h1d
      _ = (1 - doeblinDelta) ^ (K + 1) := by ring

/-- Conditional finite-cylinder probability mass function on `J : Finset (ℤ × ℤ)` given
`originReachOutside Target`. -/
def condCylLaw (J Target : Finset (ℤ × ℤ)) (x : ↥J → Bool) : ℝ :=
  critProb ({σ | (fun p : ↥J ↦ σ p.1) = x} ∩ originReachOutside Target) /
    critProb (originReachOutside Target)

lemma condCylLaw_def (J Target : Finset (ℤ × ℤ)) (x : ↥J → Bool) :
    condCylLaw J Target x =
      critProb ({σ | (fun p : ↥J ↦ σ p.1) = x} ∩ originReachOutside Target) /
        critProb (originReachOutside Target) := by rfl

lemma condCylLaw_nonneg (J Target : Finset (ℤ × ℤ)) (x : ↥J → Bool) :
    0 ≤ condCylLaw J Target x :=
  div_nonneg (critProb_nonneg _) (critProb_nonneg _)

lemma dependsOnlyOn_cylEq (J : Finset (ℤ × ℤ)) (x : ↥J → Bool) :
    DependsOnlyOn J {σ : (ℤ × ℤ) → Bool | (fun p : ↥J ↦ σ p.1) = x} := by
  intro σ₁ σ₂ heq
  simp only [Set.mem_ofPred_eq]
  have hfun : (fun p : ↥J ↦ σ₁ p.1) = (fun p : ↥J ↦ σ₂ p.1) := funext fun p ↦ heq p.1 p.2
  rw [hfun]

lemma measurableSet_cylEq (J : Finset (ℤ × ℤ)) (x : ↥J → Bool) :
    MeasurableSet {σ : (ℤ × ℤ) → Bool | (fun p : ↥J ↦ σ p.1) = x} :=
  measurableSet_of_dependsOnlyOn (dependsOnlyOn_cylEq J x)

lemma sum_condCylLaw {J Target : Finset (ℤ × ℤ)} (h0T : (0, 0) ∈ Target) :
    ∑ x : ↥J → Bool, condCylLaw J Target x = 1 := by
  have hZ : 0 < critProb (originReachOutside Target) := critProb_originReachOutside_pos h0T
  have hdisj : Pairwise (Function.onFun Disjoint fun x : ↥J → Bool ↦
      {σ | (fun p : ↥J ↦ σ p.1) = x} ∩ originReachOutside Target) := by
    intro a b hne
    rw [Function.onFun, Set.disjoint_left]
    rintro σ ⟨h1, _⟩ ⟨h2, _⟩
    exact hne (h1.symm.trans h2)
  have hunion : (⋃ x : ↥J → Bool,
      {σ | (fun p : ↥J ↦ σ p.1) = x} ∩ originReachOutside Target) =
      originReachOutside Target := by
    ext σ
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨fun p ↦ σ p.1, rfl, h⟩⟩
  have hsum : ∑ x : ↥J → Bool,
      critProb ({σ | (fun p : ↥J ↦ σ p.1) = x} ∩ originReachOutside Target) =
      critProb (originReachOutside Target) := by
    conv_rhs => rw [← hunion]
    exact (critProb_iUnion_fintype hdisj (fun x ↦
      (measurableSet_cylEq J x).inter (measurableSet_originReachOutside Target h0T))).symm
  simp only [condCylLaw, ← Finset.sum_div, hsum, div_self hZ.ne']

/-- Marginalization consistency of `condCylLaw` from `J₂` to `J₁ ⊆ J₂`. -/
lemma condCylLaw_restrict {J₁ J₂ Target : Finset (ℤ × ℤ)} (h₁₂ : J₁ ⊆ J₂)
    (h0T : (0, 0) ∈ Target) (x : ↥J₁ → Bool) :
    condCylLaw J₁ Target x =
      ∑ y ∈ Finset.univ.filter
          (fun y : ↥J₂ → Bool ↦ Finset.restrict₂ (π := fun _ ↦ Bool) h₁₂ y = x),
        condCylLaw J₂ Target y := by
  classical
  let S := Finset.univ.filter
    (fun y : ↥J₂ → Bool ↦ Finset.restrict₂ (π := fun _ ↦ Bool) h₁₂ y = x)
  have hdisj : Set.PairwiseDisjoint (S : Set (↥J₂ → Bool)) (fun y ↦
      {σ | (fun p : ↥J₂ ↦ σ p.1) = y} ∩ originReachOutside Target) := by
    intro a _ b _ hne
    rw [Function.onFun, Set.disjoint_left]
    rintro σ ⟨h1, _⟩ ⟨h2, _⟩
    exact hne (h1.symm.trans h2)
  have hunion : (⋃ y ∈ S, {σ | (fun p : ↥J₂ ↦ σ p.1) = y} ∩ originReachOutside Target) =
      {σ | (fun p : ↥J₁ ↦ σ p.1) = x} ∩ originReachOutside Target := by
    ext σ
    simp only [S, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨y, hy, rfl, hT⟩
      exact ⟨hy, hT⟩
    · rintro ⟨hx, hT⟩
      exact ⟨fun p ↦ σ p.1, hx, rfl, hT⟩
  have hsum : ∑ y ∈ S, critProb ({σ | (fun p : ↥J₂ ↦ σ p.1) = y} ∩ originReachOutside Target) =
      critProb ({σ | (fun p : ↥J₁ ↦ σ p.1) = x} ∩ originReachOutside Target) := by
    conv_rhs => rw [← hunion]
    exact (critProb_biUnion_finset S _ hdisj (fun y _ ↦
      (measurableSet_cylEq J₂ y).inter (measurableSet_originReachOutside Target h0T))).symm
  simp only [condCylLaw, ← Finset.sum_div]
  exact congrArg (· / critProb (originReachOutside Target)) hsum.symm

/-- **Data-processing inequality**: for `(0, 0) ∈ B`, `J ⊆ B`, `B ⊆ Target₁`, `B ⊆ Target₂`,
`finTV (condCylLaw J Target₁) (condCylLaw J Target₂) ≤
  finTV (condWiringLaw B Target₁) (condWiringLaw B Target₂)`. -/
theorem finTV_condCylLaw_le_condWiringLaw {J B Target₁ Target₂ : Finset (ℤ × ℤ)}
    (h0B : (0, 0) ∈ B) (hJB : J ⊆ B) (hBT₁ : B ⊆ Target₁) (hBT₂ : B ⊆ Target₂) :
    finTV (condCylLaw J Target₁) (condCylLaw J Target₂) ≤
      finTV (condWiringLaw B Target₁) (condWiringLaw B Target₂) := by
  classical
  let L : WiringState B → (↥B → Bool) → ℝ := fun M y ↦
    if critProb (reachWithWiring B M) = 0 then
      if y = fun _ ↦ true then 1 else 0
    else
      critProb ({σ | (fun p : ↥B ↦ σ p.1) = y} ∩ reachWithWiring B M) /
        critProb (reachWithWiring B M)
  have hL_nonneg : ∀ M y, 0 ≤ L M y := fun M y ↦ by
    dsimp only [L]
    split_ifs
    · exact zero_le_one
    · exact le_rfl
    · exact div_nonneg (critProb_nonneg _) (critProb_nonneg _)
  have hL_sum : ∀ M, ∑ y : ↥B → Bool, L M y = 1 := fun M ↦ by
    dsimp only [L]
    split_ifs with h0
    · simp
    · have hpos : 0 < critProb (reachWithWiring B M) :=
        lt_of_le_of_ne (critProb_nonneg _) (Ne.symm h0)
      have hdisj : Pairwise (Function.onFun Disjoint fun y : ↥B → Bool ↦
          {σ | (fun p : ↥B ↦ σ p.1) = y} ∩ reachWithWiring B M) := by
        intro a b hne
        rw [Function.onFun, Set.disjoint_left]
        rintro σ ⟨h1, _⟩ ⟨h2, _⟩
        exact hne (h1.symm.trans h2)
      have hunion : (⋃ y : ↥B → Bool,
          {σ | (fun p : ↥B ↦ σ p.1) = y} ∩ reachWithWiring B M) = reachWithWiring B M := by
        ext σ
        simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
        exact ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨fun p ↦ σ p.1, rfl, h⟩⟩
      have hsum : ∑ y : ↥B → Bool,
          critProb ({σ | (fun p : ↥B ↦ σ p.1) = y} ∩ reachWithWiring B M) =
          critProb (reachWithWiring B M) := by
        conv_rhs => rw [← hunion]
        exact (critProb_iUnion_fintype hdisj (fun y ↦
          (measurableSet_cylEq B y).inter (measurableSet_reachWithWiring B M))).symm
      rw [← Finset.sum_div, hsum, div_self hpos.ne']
  have hfact : ∀ Target : Finset (ℤ × ℤ), B ⊆ Target → ∀ y : ↥B → Bool,
      condCylLaw B Target y = ∑ M : WiringState B, condWiringLaw B Target M * L M y := by
    intro Target hBT y
    have hdisj_BZ : Disjoint B (extZone B Target) := by
      rw [extZone_def]
      exact Finset.disjoint_sdiff
    have hdisj_M : Pairwise (Function.onFun Disjoint fun M : WiringState B ↦
        {σ | extWiring B Target σ = M} ∩
          ({σ | (fun p : ↥B ↦ σ p.1) = y} ∩ reachWithWiring B M)) := by
      intro a b hne
      rw [Function.onFun, Set.disjoint_left]
      rintro σ ⟨h1, _⟩ ⟨h2, _⟩
      exact hne (h1.symm.trans h2)
    have hunion : (⋃ M : WiringState B,
        {σ | extWiring B Target σ = M} ∩
          ({σ | (fun p : ↥B ↦ σ p.1) = y} ∩ reachWithWiring B M)) =
        {σ | (fun p : ↥B ↦ σ p.1) = y} ∩ originReachOutside Target := by
      ext σ
      simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨M, rfl, hy, hr⟩
        exact ⟨hy, (mem_originReachOutside_iff_reachWithWiring h0B hBT σ).mpr hr⟩
      · rintro ⟨hy, hT⟩
        exact ⟨extWiring B Target σ, rfl, hy,
          (mem_originReachOutside_iff_reachWithWiring h0B hBT σ).mp hT⟩
    have hdep_yM : ∀ M, DependsOnlyOn B
        ({σ | (fun p : ↥B ↦ σ p.1) = y} ∩ reachWithWiring B M) := fun M σ₁ σ₂ heq ↦ by
      simp only [Set.mem_inter_iff]
      rw [dependsOnlyOn_cylEq B y σ₁ σ₂ heq, dependsOnlyOn_reachWithWiring B M σ₁ σ₂ heq]
    have hsum_num :
        critProb ({σ | (fun p : ↥B ↦ σ p.1) = y} ∩ originReachOutside Target) =
        ∑ M : WiringState B,
          critProb {σ | extWiring B Target σ = M} *
            critProb ({σ | (fun p : ↥B ↦ σ p.1) = y} ∩ reachWithWiring B M) := by
      rw [← hunion, critProb_iUnion_fintype hdisj_M (fun M ↦
        (measurableSet_extWiring_eq B Target M).inter
          ((measurableSet_cylEq B y).inter (measurableSet_reachWithWiring B M)))]
      refine Finset.sum_congr rfl fun M _ ↦ ?_
      exact critProb_inter_eq_mul_of_disjoint hdisj_BZ.symm
        (dependsOnlyOn_extWiring_eq B Target M) (hdep_yM M)
    have hterm : ∀ M : WiringState B,
        condWiringLaw B Target M * L M y =
          (critProb {σ | extWiring B Target σ = M} *
            critProb ({σ | (fun p : ↥B ↦ σ p.1) = y} ∩ reachWithWiring B M)) /
              critProb (originReachOutside Target) := by
      intro M
      have hP : critProb ({σ | extWiring B Target σ = M} ∩ reachWithWiring B M) =
          critProb {σ | extWiring B Target σ = M} * critProb (reachWithWiring B M) :=
        critProb_inter_eq_mul_of_disjoint hdisj_BZ.symm
          (dependsOnlyOn_extWiring_eq B Target M) (dependsOnlyOn_reachWithWiring B M)
      rw [condWiringLaw_def, hP]
      dsimp only [L]
      by_cases h0 : critProb (reachWithWiring B M) = 0
      · simp only [h0, ↓reduceIte, mul_zero, zero_div, zero_mul]
        have hle : critProb ({σ | (fun p : ↥B ↦ σ p.1) = y} ∩ reachWithWiring B M) ≤ 0 :=
          (critProb_mono Set.inter_subset_right).trans_eq h0
        have heq0 : critProb ({σ | (fun p : ↥B ↦ σ p.1) = y} ∩ reachWithWiring B M) = 0 :=
          le_antisymm hle (critProb_nonneg _)
        rw [heq0, mul_zero, zero_div]
      · simp only [h0, ↓reduceIte]
        field_simp [h0]
    rw [Finset.sum_congr rfl fun M _ ↦ hterm M, ← Finset.sum_div, ← hsum_num]
    rfl
  have hB_le : finTV (condCylLaw B Target₁) (condCylLaw B Target₂) ≤
      finTV (condWiringLaw B Target₁) (condWiringLaw B Target₂) := by
    have hp : condCylLaw B Target₁ =
        fun y ↦ ∑ M, condWiringLaw B Target₁ M * L M y := funext (hfact Target₁ hBT₁)
    have hq : condCylLaw B Target₂ =
        fun y ↦ ∑ M, condWiringLaw B Target₂ M * L M y := funext (hfact Target₂ hBT₂)
    rw [hp, hq]
    exact finTV_kernel_le (sum_condWiringLaw h0B hBT₁) (sum_condWiringLaw h0B hBT₂)
      hL_nonneg hL_sum
  have hJ_le : finTV (condCylLaw J Target₁) (condCylLaw J Target₂) ≤
      finTV (condCylLaw B Target₁) (condCylLaw B Target₂) := by
    have hp : condCylLaw J Target₁ =
        fun x ↦ ∑ y ∈ Finset.univ.filter
            (fun y : ↥B → Bool ↦ Finset.restrict₂ (π := fun _ ↦ Bool) hJB y = x),
          condCylLaw B Target₁ y :=
      funext (condCylLaw_restrict hJB (hBT₁ h0B))
    have hq : condCylLaw J Target₂ =
        fun x ↦ ∑ y ∈ Finset.univ.filter
            (fun y : ↥B → Bool ↦ Finset.restrict₂ (π := fun _ ↦ Bool) hJB y = x),
          condCylLaw B Target₂ y :=
      funext (condCylLaw_restrict hJB (hBT₂ h0B))
    rw [hp, hq]
    exact finTV_pushforward_le (Finset.restrict₂ (π := fun _ ↦ Bool) hJB)
      (sum_condCylLaw (hBT₁ h0B)) (sum_condCylLaw (hBT₂ h0B))
  exact hJ_le.trans hB_le

/-- Sheared parallelogram box `shearedBox r = {(a + b, b) | -r ≤ a < r, -r ≤ b < r}` on
`triangularLatticeGraph`, image of `triParallelogramBox 0 r` under the shear isomorphism. -/
def shearedBox (r : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Ico (-(r : ℤ)) (r : ℤ) ×ˢ Finset.Ico (-(r : ℤ)) (r : ℤ)).image
    fun p ↦ (p.1 + p.2, p.2)

@[simp]
lemma mem_shearedBox_iff {r : ℕ} {q : ℤ × ℤ} :
    q ∈ shearedBox r ↔
      (-(r : ℤ) ≤ q.1 - q.2 ∧ q.1 - q.2 < (r : ℤ)) ∧
        (-(r : ℤ) ≤ q.2 ∧ q.2 < (r : ℤ)) := by
  simp only [shearedBox, Finset.mem_image, Finset.mem_product, Finset.mem_Ico]
  constructor
  · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, hEq⟩
    have h1 : a + b = q.1 := congrArg Prod.fst hEq
    have h2 : b = q.2 := congrArg Prod.snd hEq
    omega
  · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    exact ⟨(q.1 - q.2, q.2), ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, Prod.ext (by dsimp; omega) rfl⟩

lemma zero_mem_shearedBox {r : ℕ} (hr : 1 ≤ r) : (0, 0) ∈ shearedBox r := by
  rw [mem_shearedBox_iff]
  dsimp
  omega

lemma shearedBox_mono {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) : shearedBox r₁ ⊆ shearedBox r₂ := by
  intro q hq
  rw [mem_shearedBox_iff] at hq ⊢
  omega

lemma shearedBox_subset_innerHexBox (r : ℕ) : shearedBox r ⊆ innerHexBox (r + 1) := by
  intro q hq
  rw [mem_shearedBox_iff] at hq
  simp only [innerHexBox_def, mem_hexBall_iff, sub_zero, hexNorm_eq_max]
  omega

lemma hexBall_subset_shearedBox {R : ℕ} (hR : 1 ≤ R) : hexBall 0 (R - 1) ⊆ shearedBox R := by
  intro q hq
  simp only [mem_hexBall_iff, sub_zero, hexNorm_eq_max] at hq
  rw [mem_shearedBox_iff]
  omega

/-- Strictly positive polynomial TV decay exponent `c = -log(1 - δ) / log 16`. -/
def iicTVExponent : ℝ :=
  -Real.log (1 - doeblinDelta) / Real.log 16

lemma iicTVExponent_pos : 0 < iicTVExponent := by
  unfold iicTVExponent
  have h1d_pos : 0 < 1 - doeblinDelta := sub_pos.mpr doeblinDelta_lt_one
  have h1d_lt : 1 - doeblinDelta < 1 := by linarith [doeblinDelta_pos]
  have hlog_neg : Real.log (1 - doeblinDelta) < 0 := Real.log_neg h1d_pos h1d_lt
  have hlog16_pos : 0 < Real.log 16 := Real.log_pos (by norm_num)
  exact div_pos (neg_pos.mpr hlog_neg) hlog16_pos

/-- **Polynomial total-variation bound between two finite scales** (`10 < r`, `100 * r < R₁ ≤ R₂`):
for every `J ⊆ shearedBox r`,
`finTV (condCylLaw J (shearedBox R₁)) (condCylLaw J (shearedBox R₂)) ≤ (r / R₁) ^ iicTVExponent`. -/
theorem finTV_condCylLaw_shearedBox_le {J : Finset (ℤ × ℤ)} {r R₁ R₂ : ℕ}
    (hr : 10 < r) (hR₁ : 100 * r < R₁) (hR₁₂ : R₁ ≤ R₂) (hJr : J ⊆ shearedBox r) :
    finTV (condCylLaw J (shearedBox R₁)) (condCylLaw J (shearedBox R₂)) ≤
      ((r : ℝ) / (R₁ : ℝ)) ^ iicTVExponent := by
  let m : ℕ := r + 1
  have hm : 12 ≤ m := by omega
  let K : ℕ := Nat.log 4 (R₁ / (2 * m))
  have hq_ge : 16 ≤ R₁ / (2 * m) := by
    have : 16 * (2 * m) ≤ R₁ := by omega
    exact (Nat.le_div_iff_mul_le (by omega)).mpr this
  have hK_ge2 : 2 ≤ K := by
    have h42 : 4 ^ 2 ≤ R₁ / (2 * m) := by simpa using hq_ge
    exact (Nat.le_log_iff_pow_le (by norm_num) (by omega)).mpr h42
  have h4K_le : 4 ^ K ≤ R₁ / (2 * m) := Nat.pow_log_le_self 4 (by omega)
  have h2m4K_le : 2 * (4 ^ K * m) ≤ R₁ := by
    have := (Nat.le_div_iff_mul_le (by omega)).mp h4K_le
    linarith
  have hscale_sub1 : scaleHexBox m K ⊆ shearedBox R₁ := by
    refine Finset.Subset.trans ?_ (hexBall_subset_shearedBox (by omega))
    intro p hp
    simp only [scaleHexBox, innerHexBox_def, mem_hexBall_iff, sub_zero] at hp ⊢
    omega
  have hscale_sub2 : scaleHexBox m K ⊆ shearedBox R₂ :=
    hscale_sub1.trans (shearedBox_mono hR₁₂)
  have hJB : J ⊆ innerHexBox m := hJr.trans (shearedBox_subset_innerHexBox r)
  have hB_sub1 : innerHexBox m ⊆ shearedBox R₁ := by
    refine Finset.Subset.trans ?_ hscale_sub1
    intro p hp
    simp only [scaleHexBox, innerHexBox_def, mem_hexBall_iff, sub_zero] at hp ⊢
    have hpow : 1 ≤ 4 ^ K := Nat.one_le_pow K 4 (by norm_num)
    have hmul : m ≤ 4 ^ K * m := Nat.le_mul_of_pos_left m (by omega)
    omega
  have hB_sub2 : innerHexBox m ⊆ shearedBox R₂ := hB_sub1.trans (shearedBox_mono hR₁₂)
  have htv_pow : finTV (condCylLaw J (shearedBox R₁)) (condCylLaw J (shearedBox R₂)) ≤
      (1 - doeblinDelta) ^ K :=
    (finTV_condCylLaw_le_condWiringLaw (zero_mem_innerHexBox m) hJB hB_sub1 hB_sub2).trans
      (finTV_condWiringLaw_le_pow K hm hscale_sub1 hscale_sub2)
  have hlt_pow : R₁ / (2 * m) < 4 ^ (K + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have hR₁_lt_nat : R₁ < 16 ^ K * r := by
    have hdiv_lt : R₁ < 2 * m * 4 ^ (K + 1) := by
      have h1 : R₁ / (2 * m) + 1 ≤ 4 ^ (K + 1) := hlt_pow
      have h2 : R₁ < (R₁ / (2 * m) + 1) * (2 * m) := by
        have := Nat.div_add_mod R₁ (2 * m)
        have hmod := Nat.mod_lt R₁ (by omega : 0 < 2 * m)
        nlinarith
      nlinarith
    have h4K_ge16 : 16 ≤ 4 ^ K := by
      calc 16 = 4 ^ 2 := by norm_num
        _ ≤ 4 ^ K := Nat.pow_le_pow_right (by norm_num) hK_ge2
    have h16K : 16 ^ K = 4 ^ K * 4 ^ K := by
      rw [← mul_pow]; norm_num
    have h8m : 8 * m < 16 * r := by omega
    calc R₁ < 2 * m * 4 ^ (K + 1) := hdiv_lt
      _ = 8 * m * 4 ^ K := by rw [pow_succ]; ring
      _ < 16 * r * 4 ^ K := Nat.mul_lt_mul_of_pos_right h8m (Nat.pow_pos (by norm_num))
      _ ≤ 4 ^ K * r * 4 ^ K :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right r h4K_ge16)
      _ = 16 ^ K * r := by rw [h16K]; ring
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hR₁_pos : (0 : ℝ) < (R₁ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hratio_lt : (R₁ : ℝ) / (r : ℝ) < (16 : ℝ) ^ K := by
    rw [div_lt_iff₀ hr_pos]
    exact_mod_cast hR₁_lt_nat
  have hlog16_pos : (0 : ℝ) < Real.log 16 := Real.log_pos (by norm_num)
  have hlog_div_le : Real.log ((R₁ : ℝ) / (r : ℝ)) / Real.log 16 ≤ (K : ℝ) := by
    rw [div_le_iff₀ hlog16_pos]
    have h1 : Real.log ((R₁ : ℝ) / (r : ℝ)) ≤ Real.log ((16 : ℝ) ^ K) :=
      Real.log_le_log (div_pos hR₁_pos hr_pos) hratio_lt.le
    rwa [Real.log_pow] at h1
  have h1d_pos : 0 < 1 - doeblinDelta := sub_pos.mpr doeblinDelta_lt_one
  have h1d_lt : 1 - doeblinDelta < 1 := by linarith [doeblinDelta_pos]
  have hlog1d_neg : Real.log (1 - doeblinDelta) < 0 := Real.log_neg h1d_pos h1d_lt
  have hpow_le : (1 - doeblinDelta) ^ K ≤ ((r : ℝ) / (R₁ : ℝ)) ^ iicTVExponent := by
    rw [← Real.rpow_natCast (1 - doeblinDelta) K, Real.rpow_def_of_pos h1d_pos,
      Real.rpow_def_of_pos (div_pos hr_pos hR₁_pos)]
    refine Real.exp_le_exp.mpr ?_
    have hlog_inv : Real.log ((r : ℝ) / (R₁ : ℝ)) = -Real.log ((R₁ : ℝ) / (r : ℝ)) := by
      rw [Real.log_div hr_pos.ne' hR₁_pos.ne', Real.log_div hR₁_pos.ne' hr_pos.ne']
      ring
    rw [hlog_inv]
    unfold iicTVExponent
    have hexp_eq :
        -Real.log ((R₁ : ℝ) / (r : ℝ)) * (-Real.log (1 - doeblinDelta) / Real.log 16) =
        Real.log (1 - doeblinDelta) * (Real.log ((R₁ : ℝ) / (r : ℝ)) / Real.log 16) := by
      ring
    rw [hexp_eq]
    exact mul_le_mul_of_nonpos_left hlog_div_le hlog1d_neg.le
  exact htv_pow.trans hpow_le

/-- Pointwise Cauchy convergence of `N ↦ condCylLaw J (shearedBox N) x`. -/
lemma cauchySeq_condCylLaw (J : Finset (ℤ × ℤ)) (x : ↥J → Bool) :
    CauchySeq (fun N : ℕ ↦ condCylLaw J (shearedBox N) x) := by
  let r : ℕ := max 11 (J.sup hexNorm + 1)
  have hr : 10 < r := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hJr : J ⊆ shearedBox r := by
    refine Finset.Subset.trans ?_ (hexBall_subset_shearedBox (by omega))
    intro p hp
    simp only [mem_hexBall_iff, sub_zero]
    have h1 : hexNorm p ≤ J.sup hexNorm := Finset.le_sup hp
    have h2 : J.sup hexNorm + 1 ≤ r := le_max_right _ _
    omega
  have htend : Tendsto (fun N : ℕ ↦ 2 * ((r : ℝ) / (N : ℝ)) ^ iicTVExponent) atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ ↦ (r : ℝ) / (N : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun N : ℕ ↦ ((r : ℝ) / (N : ℝ)) ^ iicTVExponent) atTop (𝓝 0) := by
      have hc := (Real.continuousAt_rpow_const (0 : ℝ) iicTVExponent
        (Or.inr iicTVExponent_pos.le)).tendsto
      rw [Real.zero_rpow iicTVExponent_pos.ne'] at hc
      exact hc.comp h1
    simpa using h2.const_mul (2 : ℝ)
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨M₀, hM₀⟩ := (Metric.tendsto_atTop.mp htend) ε hε
  refine ⟨max (100 * r + 1) M₀, fun m hm n hn ↦ ?_⟩
  wlog hmn : m ≤ n generalizing m n
  · rw [_root_.dist_comm]
    exact this n hn m hm (le_of_not_ge hmn)
  have hm_r : 100 * r < m := lt_of_lt_of_le (by omega) ((le_max_left _ _).trans hm)
  have hm_M₀ : M₀ ≤ m := (le_max_right _ _).trans hm
  have htv := finTV_condCylLaw_shearedBox_le hr hm_r hmn hJr
  have hdiff : |condCylLaw J (shearedBox m) x - condCylLaw J (shearedBox n) x| ≤
      2 * finTV (condCylLaw J (shearedBox m)) (condCylLaw J (shearedBox n)) := by
    rw [finTV_def]
    have hle : |condCylLaw J (shearedBox m) x - condCylLaw J (shearedBox n) x| ≤
        ∑ y : ↥J → Bool, |condCylLaw J (shearedBox m) y - condCylLaw J (shearedBox n) y| :=
      Finset.single_le_sum
        (f := fun y : ↥J → Bool ↦ |condCylLaw J (shearedBox m) y - condCylLaw J (shearedBox n) y|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ x)
    linarith
  have hbound : 2 * ((r : ℝ) / (m : ℝ)) ^ iicTVExponent < ε := by
    have hdist := hM₀ m hm_M₀
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdist
    exact hdist
  rw [Real.dist_eq]
  linarith

/-- Limiting finite-box cylinder probability weight on `J : Finset (ℤ × ℤ)`. -/
def limCylWeight (J : Finset (ℤ × ℤ)) (x : ↥J → Bool) : ℝ :=
  limUnder atTop (fun N : ℕ ↦ condCylLaw J (shearedBox N) x)

lemma tendsto_condCylLaw (J : Finset (ℤ × ℤ)) (x : ↥J → Bool) :
    Tendsto (fun N : ℕ ↦ condCylLaw J (shearedBox N) x) atTop (𝓝 (limCylWeight J x)) :=
  (cauchySeq_condCylLaw J x).tendsto_limUnder

lemma limCylWeight_nonneg (J : Finset (ℤ × ℤ)) (x : ↥J → Bool) :
    0 ≤ limCylWeight J x :=
  ge_of_tendsto' (tendsto_condCylLaw J x) fun N ↦ condCylLaw_nonneg J (shearedBox N) x

lemma sum_limCylWeight (J : Finset (ℤ × ℤ)) :
    ∑ x : ↥J → Bool, limCylWeight J x = 1 := by
  have h1 : Tendsto (fun N : ℕ ↦ ∑ x : ↥J → Bool, condCylLaw J (shearedBox N) x) atTop
      (𝓝 (∑ x : ↥J → Bool, limCylWeight J x)) :=
    tendsto_finset_sum_real Finset.univ fun x _ ↦ tendsto_condCylLaw J x
  have h2 : Tendsto (fun N : ℕ ↦ ∑ x : ↥J → Bool, condCylLaw J (shearedBox N) x) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    exact (sum_condCylLaw (zero_mem_shearedBox hN)).symm
  exact tendsto_nhds_unique h1 h2

lemma limCylWeight_restrict {J₁ J₂ : Finset (ℤ × ℤ)} (h₁₂ : J₁ ⊆ J₂) (x : ↥J₁ → Bool) :
    limCylWeight J₁ x =
      ∑ y ∈ Finset.univ.filter
          (fun y : ↥J₂ → Bool ↦ Finset.restrict₂ (π := fun _ ↦ Bool) h₁₂ y = x),
        limCylWeight J₂ y := by
  classical
  have h1 := tendsto_condCylLaw J₁ x
  let S := Finset.univ.filter
    (fun y : ↥J₂ → Bool ↦ Finset.restrict₂ (π := fun _ ↦ Bool) h₁₂ y = x)
  have h2 : Tendsto (fun N : ℕ ↦ ∑ y ∈ S, condCylLaw J₂ (shearedBox N) y) atTop
      (𝓝 (∑ y ∈ S, limCylWeight J₂ y)) :=
    tendsto_finset_sum_real S fun y _ ↦ tendsto_condCylLaw J₂ y
  have h2' : Tendsto (fun N : ℕ ↦ condCylLaw J₁ (shearedBox N) x) atTop
      (𝓝 (∑ y ∈ S, limCylWeight J₂ y)) := by
    refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    exact (condCylLaw_restrict h₁₂ (zero_mem_shearedBox hN) x).symm
  exact tendsto_nhds_unique h1 h2'

/-- Discrete finite-box IIC marginal measure on `↥J → Bool`. -/
def iicMarginal (J : Finset (ℤ × ℤ)) : Measure (↥J → Bool) :=
  Measure.sum fun x : ↥J → Bool ↦ ENNReal.ofReal (limCylWeight J x) • Measure.dirac x

lemma iicMarginal_apply_singleton (J : Finset (ℤ × ℤ)) (x : ↥J → Bool) :
    iicMarginal J {x} = ENNReal.ofReal (limCylWeight J x) := by
  classical
  unfold iicMarginal
  rw [Measure.sum_apply _ (measurableSet_singleton x), tsum_fintype]
  simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton x),
    Set.indicator_singleton]
  rw [Finset.sum_eq_single x]
  · simp
  · intro y _ hy
    simp [Ne.symm hy]
  · intro hx
    exact (hx (Finset.mem_univ x)).elim

lemma iicMarginal_apply_set (J : Finset (ℤ × ℤ)) (s : Set (↥J → Bool)) :
    iicMarginal J s = ∑ x ∈ s.toFinite.toFinset, ENNReal.ofReal (limCylWeight J x) := by
  classical
  have hunion : s = ⋃ x ∈ s.toFinite.toFinset, ({x} : Set (↥J → Bool)) := by
    ext x
    simp
  conv_lhs => rw [hunion]
  rw [measure_biUnion_finset (fun a _ b _ hne ↦ by simp [hne])
    (fun a _ ↦ measurableSet_singleton a)]
  exact Finset.sum_congr rfl fun x _ ↦ iicMarginal_apply_singleton J x

lemma iicMarginal_real_apply_set (J : Finset (ℤ × ℤ)) (s : Set (↥J → Bool)) :
    (iicMarginal J).real s = ∑ x ∈ s.toFinite.toFinset, limCylWeight J x := by
  rw [Measure.real, iicMarginal_apply_set,
    ← ENNReal.ofReal_sum_of_nonneg fun x _ ↦ limCylWeight_nonneg J x,
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun x _ ↦ limCylWeight_nonneg J x)]

instance instIsProbabilityMeasureIICMarginal (J : Finset (ℤ × ℤ)) :
    IsProbabilityMeasure (iicMarginal J) := by
  refine ⟨?_⟩
  rw [iicMarginal_apply_set]
  have hfin : (Set.univ : Set (↥J → Bool)).toFinite.toFinset = Finset.univ := by
    ext x; simp
  rw [hfin, ← ENNReal.ofReal_sum_of_nonneg fun x _ ↦ limCylWeight_nonneg J x, sum_limCylWeight,
    ENNReal.ofReal_one]

lemma isProjectiveMeasureFamily_iicMarginal :
    MeasureTheory.IsProjectiveMeasureFamily (α := fun _ : ℤ × ℤ ↦ Bool) iicMarginal := by
  classical
  intro I J hJI
  ext s hs
  rw [Measure.map_apply (Finset.measurable_restrict₂ (X := fun _ ↦ Bool) hJI) hs,
    iicMarginal_apply_set, iicMarginal_apply_set]
  have hpart : (Finset.restrict₂ (π := fun _ ↦ Bool) hJI ⁻¹' s).toFinite.toFinset =
      (s.toFinite.toFinset).biUnion fun x ↦
        Finset.univ.filter fun y : ↥I → Bool ↦ Finset.restrict₂ (π := fun _ ↦ Bool) hJI y = x := by
    ext y
    simp
  rw [hpart, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [limCylWeight_restrict hJI x,
      ENNReal.ofReal_sum_of_nonneg fun y _ ↦ limCylWeight_nonneg I y]
  · intro a _ b _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro y hy1 hy2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy1 hy2
    exact hne (hy1.symm.trans hy2)

/-- **Kesten's planar critical IIC measure on `SimpleGraph.triangularLatticeGraph`**, constructed
unconditionally via Kolmogorov extension of the Doeblin-contracted finite-box limit marginals. -/
def triangularIICMeasure : Measure ((ℤ × ℤ) → Bool) :=
  MeasureTheory.projectiveLimit iicMarginal isProjectiveMeasureFamily_iicMarginal

instance instIsProbabilityMeasureTriangularIIC : IsProbabilityMeasure triangularIICMeasure :=
  MeasureTheory.isProbabilityMeasure_projectiveLimit isProjectiveMeasureFamily_iicMarginal

lemma triangularIICMeasure_map_restrict (J : Finset (ℤ × ℤ)) :
    triangularIICMeasure.map (Finset.restrict (π := fun _ ↦ Bool) J) = iicMarginal J :=
  MeasureTheory.isProjectiveLimit_projectiveLimit isProjectiveMeasureFamily_iicMarginal J

lemma triangularIICMeasure_real_cyl (J : Finset (ℤ × ℤ)) (E : Set (↥J → Bool)) :
    triangularIICMeasure.real (Finset.restrict (π := fun _ ↦ Bool) J ⁻¹' E) =
      ∑ x ∈ E.toFinite.toFinset, limCylWeight J x := by
  have hmeas : MeasurableSet E := MeasurableSet.of_discrete
  have h1 : triangularIICMeasure (Finset.restrict (π := fun _ ↦ Bool) J ⁻¹' E) =
      iicMarginal J E := by
    rw [← triangularIICMeasure_map_restrict J,
      Measure.map_apply (Finset.measurable_restrict (X := fun _ ↦ Bool) J) hmeas]
  rw [Measure.real, h1, ← Measure.real_def, iicMarginal_real_apply_set]

/-- Convergence of conditioned critical percolation cylinder probabilities to
`triangularIICMeasure` for every finite box `J` and cylinder event `E`. -/
theorem tendsto_cond_cyl_triangularIIC (J : Finset (ℤ × ℤ)) (E : Set (↥J → Bool)) :
    Tendsto
      (fun N : ℕ ↦
        critProb ((Finset.restrict (π := fun _ ↦ Bool) J ⁻¹' E) ∩
            originReachOutside (shearedBox N)) /
          critProb (originReachOutside (shearedBox N)))
      atTop (𝓝 (triangularIICMeasure.real (Finset.restrict (π := fun _ ↦ Bool) J ⁻¹' E))) := by
  classical
  rw [triangularIICMeasure_real_cyl]
  have hsum_tend : Tendsto (fun N : ℕ ↦
      ∑ x ∈ E.toFinite.toFinset, condCylLaw J (shearedBox N) x) atTop
      (𝓝 (∑ x ∈ E.toFinite.toFinset, limCylWeight J x)) :=
    tendsto_finset_sum_real _ fun x _ ↦ tendsto_condCylLaw J x
  refine hsum_tend.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have h0N : (0, 0) ∈ shearedBox N := zero_mem_shearedBox hN
  have hdisj : Set.PairwiseDisjoint (E.toFinite.toFinset : Set (↥J → Bool)) (fun x ↦
      {σ | (fun p : ↥J ↦ σ p.1) = x} ∩ originReachOutside (shearedBox N)) := by
    intro a _ b _ hne
    rw [Function.onFun, Set.disjoint_left]
    rintro σ ⟨h1, _⟩ ⟨h2, _⟩
    exact hne (h1.symm.trans h2)
  have hunion : (⋃ x ∈ E.toFinite.toFinset,
      {σ | (fun p : ↥J ↦ σ p.1) = x} ∩ originReachOutside (shearedBox N)) =
      (Finset.restrict (π := fun _ ↦ Bool) J ⁻¹' E) ∩ originReachOutside (shearedBox N) := by
    ext σ
    simp only [Set.mem_iUnion, Set.Finite.mem_toFinset, Set.mem_inter_iff, Set.mem_ofPred_eq,
      Set.mem_preimage]
    constructor
    · rintro ⟨x, hx, rfl, hT⟩
      exact ⟨hx, hT⟩
    · rintro ⟨hE, hT⟩
      exact ⟨Finset.restrict J σ, hE, rfl, hT⟩
  have hsum : ∑ x ∈ E.toFinite.toFinset,
      critProb ({σ | (fun p : ↥J ↦ σ p.1) = x} ∩ originReachOutside (shearedBox N)) =
      critProb ((Finset.restrict (π := fun _ ↦ Bool) J ⁻¹' E) ∩
        originReachOutside (shearedBox N)) := by
    conv_rhs => rw [← hunion]
    exact (critProb_biUnion_finset _ _ hdisj (fun x _ ↦
      (measurableSet_cylEq J x).inter (measurableSet_originReachOutside _ h0N))).symm
  simp only [condCylLaw, ← Finset.sum_div, hsum]

/-- `triangularIICMeasure` assigns full probability `1` to the infinite cluster event
`{σ | (siteCluster σ 0).Infinite}`. -/
theorem triangularIICMeasure_siteInfClusterEvent :
    triangularIICMeasure (triangularLatticeGraph.siteInfClusterEvent 0) = 1 := by
  classical
  have hinter : triangularLatticeGraph.siteInfClusterEvent (0 : ℤ × ℤ) =
      ⋂ n : ℕ, originReachOutside (shearedBox (n + 1)) := by
    ext σ
    simp only [SimpleGraph.mem_siteInfClusterEvent, Set.mem_iInter, originReachOutside_def,
      Set.mem_ofPred_eq]
    constructor
    · intro hinf n
      by_contra h
      push Not at h
      exact hinf ((shearedBox (n + 1)).finite_toSet.subset fun y hy ↦ by
        by_contra hnot; exact h y hnot hy)
    · intro hall hfin
      let F : Finset (ℤ × ℤ) := hfin.toFinset
      let n : ℕ := F.sup hexNorm + 1
      obtain ⟨y, hyNot, hyC⟩ := hall n
      have hyF : y ∈ F := hfin.mem_toFinset.mpr hyC
      have hyHex : y ∈ hexBall 0 (n - 1) := by
        simp only [mem_hexBall_iff, sub_zero]
        have := Finset.le_sup (f := hexNorm) hyF
        omega
      exact hyNot (shearedBox_mono (by omega : n ≤ n + 1)
        (hexBall_subset_shearedBox (by omega) hyHex))
  have heach : ∀ n : ℕ, triangularIICMeasure (originReachOutside (shearedBox (n + 1))) = 1 := by
    intro n
    let S : Finset (ℤ × ℤ) := shearedBox (n + 1) ∪ triExtBdry (shearedBox (n + 1))
    let E : Set (↥S → Bool) :=
      {x | ∃ σ : (ℤ × ℤ) → Bool,
        Finset.restrict (π := fun _ ↦ Bool) S σ = x ∧ σ ∈ originReachOutside (shearedBox (n + 1))}
    have hpre : originReachOutside (shearedBox (n + 1)) =
        Finset.restrict (π := fun _ ↦ Bool) S ⁻¹' E := by
      ext σ
      simp only [Set.mem_preimage, E, Set.mem_ofPred_eq]
      constructor
      · intro h
        exact ⟨σ, rfl, h⟩
      · rintro ⟨τ, hτ, hmem⟩
        exact (dependsOnlyOn_originReachOutside _ (zero_mem_shearedBox (by omega)) τ σ
          (fun p hp ↦ congrFun hτ ⟨p, hp⟩)).mp hmem
    have hreal1 : triangularIICMeasure.real (originReachOutside (shearedBox (n + 1))) = 1 := by
      rw [hpre]
      have ht1 := tendsto_cond_cyl_triangularIIC S E
      have ht2 : Tendsto (fun N : ℕ ↦
          critProb ((Finset.restrict (π := fun _ ↦ Bool) S ⁻¹' E) ∩
              originReachOutside (shearedBox N)) /
            critProb (originReachOutside (shearedBox N))) atTop (𝓝 1) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop (n + 1)] with N hN
        have hsub :
            originReachOutside (shearedBox N) ⊆ originReachOutside (shearedBox (n + 1)) := by
          intro σ hσ
          rw [originReachOutside_def] at hσ ⊢
          obtain ⟨y, hyNot, hyC⟩ := hσ
          exact ⟨y, fun hy ↦ hyNot (shearedBox_mono hN hy), hyC⟩
        rw [← hpre, Set.inter_eq_right.mpr hsub,
          div_self (critProb_originReachOutside_pos (zero_mem_shearedBox (by omega))).ne']
      exact tendsto_nhds_unique ht1 ht2
    rw [Measure.real] at hreal1
    exact (ENNReal.toReal_eq_one_iff _).mp hreal1
  rw [hinter]
  have hcompl : triangularIICMeasure (⋂ n : ℕ, originReachOutside (shearedBox (n + 1)))ᶜ = 0 := by
    rw [Set.compl_iInter]
    refine measure_iUnion_null fun n ↦ ?_
    have hmeas := measurableSet_originReachOutside _ (zero_mem_shearedBox (Nat.succ_pos n))
    rw [measure_compl hmeas (measure_ne_top _ _), measure_univ, heach n, tsub_self]
  have hmeas_inter : MeasurableSet (⋂ n : ℕ, originReachOutside (shearedBox (n + 1))) :=
    MeasurableSet.iInter fun n ↦
      measurableSet_originReachOutside _ (zero_mem_shearedBox (Nat.succ_pos n))
  have hadd := measure_add_measure_compl hmeas_inter (μ := triangularIICMeasure)
  rw [hcompl, add_zero, measure_univ] at hadd
  exact hadd

/-- **Garban–Pete–Schramm polynomial total-variation coupling on `triangularLatticeGraph`**:
for all `10 < r` and `100 * r < R`,
`finTV (limCylWeight (shearedBox r)) (condCylLaw (shearedBox r) (shearedBox R)) ≤
  ((r : ℝ) / (R : ℝ)) ^ iicTVExponent`. -/
theorem finTV_triangularIIC_shearedBox_le {r R : ℕ} (hr : 10 < r) (hR : 100 * r < R) :
    finTV (limCylWeight (shearedBox r)) (condCylLaw (shearedBox r) (shearedBox R)) ≤
      ((r : ℝ) / (R : ℝ)) ^ iicTVExponent := by
  have htend : Tendsto
      (fun N : ℕ ↦ finTV (condCylLaw (shearedBox r) (shearedBox N))
        (condCylLaw (shearedBox r) (shearedBox R))) atTop
      (𝓝 (finTV (limCylWeight (shearedBox r)) (condCylLaw (shearedBox r) (shearedBox R)))) := by
    simp only [finTV_def]
    refine (tendsto_finset_sum_real Finset.univ fun x _ ↦ ?_).const_mul (1 / 2 : ℝ)
    exact ((tendsto_condCylLaw (shearedBox r) x).sub tendsto_const_nhds).abs
  refine le_of_tendsto htend ?_
  filter_upwards [eventually_ge_atTop R] with N hRN
  have hsym : finTV (condCylLaw (shearedBox r) (shearedBox N))
      (condCylLaw (shearedBox r) (shearedBox R)) =
      finTV (condCylLaw (shearedBox r) (shearedBox R))
        (condCylLaw (shearedBox r) (shearedBox N)) := by
    simp only [finTV_def]
    congr 1
    exact Finset.sum_congr rfl fun x _ ↦ abs_sub_comm _ _
  rw [hsym]
  exact finTV_condCylLaw_shearedBox_le hr hR hRN Finset.Subset.rfl

end ScaleContractionAndKolmogorovIIC

end PaperLib
