/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.EmpiricalProcess.EmpiricalLpCovering
public import PaperLib.Probability.EmpiricalProcess.FatShattering
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import PaperLib.Probability.Concentration.Hoeffding
import PaperLib.Probability.EmpiricalProcess.Shattering
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Powerset
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sample-Size-Independent Empirical $L_1$ Covering Bounds via Fat-Shattering Dimension

This module establishes the sample-size-independent and dimension-logarithm-free empirical $L_1$
packing and internal covering upper bound for uniformly bounded function classes of finite
scale-sensitive fat-shattering dimension (Alon, Ben-David, Cesa-Bianchi, and Haussler 1997;
Bartlett and Long 1998; Anthony and Bartlett 1999):
\[
  \mathcal{N}_1(\eta, \mathcal{F}, x) \le \mathcal{M}_1(\eta, \mathcal{F}, x)
  \le \exp\!\left(6\,\mathrm{fat}_\gamma(\mathcal{F})\,\ln^2\!\left(\frac{16}{\eta - 2\gamma}
  \right)\right) < \infty
\]
for every $\mathcal{F} \subseteq [0, 1]^\alpha$, $\eta \in (0, 1]$, $\gamma \in (0, \eta / 2)$,
and finite sample $x : \mathrm{Fin}\,n \to \alpha$, together with the affine-rescaled form on
arbitrary compact intervals $[a, b]$.

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `PaperLib.ProbabilityTheory.IsPartialThresholdAssign`,
  `PaperLib.ProbabilityTheory.GridFatShatters`,
  `PaperLib.ProbabilityTheory.gridShatterFamily` — partial threshold assignments $R \subseteq U
  \times G$ and the grid-restricted $\gamma$-fat-shattered family $\mathrm{Sh}_G(F, \gamma)$.
* `PaperLib.ProbabilityTheory.uniformGrid` — interior uniform threshold grid
  $G_K = \{(k + 1)/(K + 1) : 0 \le k < K\} \subseteq (0, 1)$.
* `PaperLib.ProbabilityTheory.IsInternalEmpL1Cover`,
  `PaperLib.ProbabilityTheory.internalEmpL1CoveringNumber`,
  `PaperLib.ProbabilityTheory.IsEmpL1Separated`,
  `PaperLib.ProbabilityTheory.empL1PackingNumber` — internal empirical $L_1$ $\eta$-covering and
  $\eta$-packing numbers without measurability hypotheses.

## Main results

* `PaperLib.ProbabilityTheory.card_gridShatterFamily_le`: shattering-count upper bound
  $\sum_{j=0}^d \binom{|U|}{j}|G|^j$ under $\mathrm{fat}_\gamma(F) \le d$.
* `PaperLib.ProbabilityTheory.card_gridShatterFamily_add_le`: Pajor's inequality for
  grid-restricted fat-shattering.
* `PaperLib.ProbabilityTheory.exists_split_of_empL1Separated`,
  `PaperLib.ProbabilityTheory.rpow_le_card_gridShatterFamily`: average pair-splitting in empirical
  $L_1$ and polynomial lower bound $|\mathrm{Sh}_{G_K}(F, \gamma)| \ge |F|^\lambda$.
* `PaperLib.ProbabilityTheory.exists_subsample_empL1Separated`: Hoeffding coordinate subsampling for
  empirical $L_1$ separation.
* `PaperLib.ProbabilityTheory.internalEmpL1CoveringNumber_le_exp_of_fatShatteringDim`,
  `PaperLib.ProbabilityTheory.empL1PackingNumber_le_exp_of_fatShatteringDim`,
  `PaperLib.ProbabilityTheory.internalEmpL1CoveringNumber_Icc_le_exp`: sample-size-independent
  empirical $L_1$ covering and packing bounds on $[0, 1]$ and $[a, b]$.

## References

* A. Pajor, *Sous-espaces $\ell_1^n$ des espaces de Banach*, Hermann, Paris, 1985
  (`ISBN:2-7056-6021-6`).
* M. Anthony and P. L. Bartlett, *Neural Network Learning: Theoretical Foundations*, Cambridge
  University Press, 1999 (`doi:10.1017/cbo9780511624216`).
* P. L. Bartlett and P. M. Long, *Prediction, learning, uniform convergence, and scale-sensitive
  dimensions*, J. Comput. System Sci. **56** (1998), no. 2, 174–190
  (`doi:10.1006/jcss.1997.1557`).
* N. Alon, S. Ben-David, N. Cesa-Bianchi, and D. Haussler, *Scale-sensitive dimensions, uniform
  convergence, and learnability*, J. ACM **44** (1997), no. 4, 615–631.
* W. Hoeffding, *Probability inequalities for sums of bounded random variables*, J. Amer. Statist.
  Assoc. **58** (1963), no. 301, 13–30 (`doi:10.1080/01621459.1963.10500830`).
-/

public section

noncomputable section

open MeasureTheory Real Set ProbabilityTheory
open scoped BigOperators ENNReal NNReal ProbabilityTheory

namespace PaperLib.ProbabilityTheory

/-! ### 1. Grid-Restricted Shattering Sets and Pajor's Lemma -/

section GridPajor

/-- A finite relation $R \subseteq U \times \mathbb{R}$ is a partial threshold assignment over $G$
if every threshold belongs to $G$ and each $u \in U$ appears with at most one threshold in $R$. -/
@[expose] def IsPartialThresholdAssign {U : Type*} (G : Finset ℝ) (R : Finset (U × ℝ)) : Prop :=
  (∀ p ∈ R, p.snd ∈ G) ∧ ∀ u t₁ t₂, (u, t₁) ∈ R → (u, t₂) ∈ R → t₁ = t₂

/-- Definitional expansion of `IsPartialThresholdAssign`. -/
lemma isPartialThresholdAssign_def {U : Type*} (G : Finset ℝ) (R : Finset (U × ℝ)) :
    IsPartialThresholdAssign G R =
      ((∀ p ∈ R, p.snd ∈ G) ∧ ∀ u t₁ t₂, (u, t₁) ∈ R → (u, t₂) ∈ R → t₁ = t₂) := rfl

/-- Characterization of `IsPartialThresholdAssign`. -/
theorem isPartialThresholdAssign_iff {U : Type*} {G : Finset ℝ} {R : Finset (U × ℝ)} :
    IsPartialThresholdAssign G R ↔
      (∀ p ∈ R, p.snd ∈ G) ∧ ∀ u t₁ t₂, (u, t₁) ∈ R → (u, t₂) ∈ R → t₁ = t₂ := Iff.rfl

/-- A finite function class $F \subseteq \mathbb{R}^U$ $\gamma$-fat-shatters a relation
$R \subseteq U \times \mathbb{R}$ if every sign labeling on $R$ is realized with margin $\gamma$. -/
@[expose] def GridFatShatters {U : Type*} (F : Finset (U → ℝ)) (γ : ℝ) (R : Finset (U × ℝ)) :
    Prop :=
  ∀ y : R → ℤˣ, ∃ f ∈ F, ∀ p : R, γ ≤ ((y p : ℤ) : ℝ) * (f p.val.fst - p.val.snd)

/-- Definitional expansion of `GridFatShatters`. -/
lemma gridFatShatters_def {U : Type*} (F : Finset (U → ℝ)) (γ : ℝ) (R : Finset (U × ℝ)) :
    GridFatShatters F γ R =
      (∀ y : R → ℤˣ, ∃ f ∈ F, ∀ p : R, γ ≤ ((y p : ℤ) : ℝ) * (f p.val.fst - p.val.snd)) := rfl

/-- Characterization of `GridFatShatters`. -/
theorem gridFatShatters_iff {U : Type*} {F : Finset (U → ℝ)} {γ : ℝ} {R : Finset (U × ℝ)} :
    GridFatShatters F γ R ↔
      ∀ y : R → ℤˣ, ∃ f ∈ F, ∀ p : R, γ ≤ ((y p : ℤ) : ℝ) * (f p.val.fst - p.val.snd) := Iff.rfl

/-- Grid-restricted shattering family $\mathrm{Sh}_G(F, \gamma)$ consisting of all partial
threshold assignments $R \subseteq U \times G$ that are $\gamma$-fat-shattered by $F$. -/
@[expose] def gridShatterFamily {U : Type*} [Fintype U] (F : Finset (U → ℝ))
    (G : Finset ℝ) (γ : ℝ) : Finset (Finset (U × ℝ)) :=
  @Finset.filter (Finset (U × ℝ)) (fun R ↦ IsPartialThresholdAssign G R ∧ GridFatShatters F γ R)
    (Classical.decPred _) (Finset.univ (α := U) ×ˢ G).powerset

/-- Definitional expansion of `gridShatterFamily`. -/
lemma gridShatterFamily_def {U : Type*} [Fintype U] (F : Finset (U → ℝ))
    (G : Finset ℝ) (γ : ℝ) :
    gridShatterFamily F G γ =
      @Finset.filter (Finset (U × ℝ))
        (fun R ↦ IsPartialThresholdAssign G R ∧ GridFatShatters F γ R)
        (Classical.decPred _) (Finset.univ (α := U) ×ˢ G).powerset := rfl

/-- Membership characterization for `gridShatterFamily`. -/
theorem mem_gridShatterFamily_iff {U : Type*} [Fintype U]
    {F : Finset (U → ℝ)} {G : Finset ℝ} {γ : ℝ} {R : Finset (U × ℝ)} :
    R ∈ gridShatterFamily F G γ ↔ IsPartialThresholdAssign G R ∧ GridFatShatters F γ R := by
  dsimp only [gridShatterFamily]
  rw [@Finset.mem_filter _ _ (Classical.decPred _), Finset.mem_powerset]
  exact ⟨And.right, fun ⟨hPart, hShat⟩ ↦
    ⟨fun p hp ↦ Finset.mem_product.mpr ⟨Finset.mem_univ p.fst, hPart.left p hp⟩, hPart, hShat⟩⟩

/-- Monotonicity of `gridShatterFamily` under $F_1 \subseteq F_2$. -/
theorem gridShatterFamily_mono {U : Type*} [Fintype U]
    {F₁ F₂ : Finset (U → ℝ)} (hsub : F₁ ⊆ F₂) (G : Finset ℝ) (γ : ℝ) :
    gridShatterFamily F₁ G γ ⊆ gridShatterFamily F₂ G γ := by
  intro R hR
  rw [mem_gridShatterFamily_iff] at hR ⊢
  rcases hR with ⟨hPart, hShat⟩
  exact ⟨hPart, fun y ↦ let ⟨f, hf, hfy⟩ := hShat y; ⟨f, hsub hf, hfy⟩⟩

/-- If $\mathrm{fat}_\gamma(F) \le d$, then every $R \in \mathrm{Sh}_G(F, \gamma)$ satisfies
$|R| \le d$. -/
theorem card_le_of_mem_gridShatterFamily {U : Type*} [Fintype U]
    {F : Finset (U → ℝ)} {G : Finset ℝ} {γ : ℝ} {d : ℕ}
    (hdim : fatShatteringDim γ (F : Set (U → ℝ)) ≤ (d : ℕ∞))
    {R : Finset (U × ℝ)} (hR : R ∈ gridShatterFamily F G γ) : R.card ≤ d := by
  classical
  rw [mem_gridShatterFamily_iff] at hR
  rcases hR with ⟨⟨_, hUniq⟩, hShat⟩
  let A : Finset U := R.image Prod.fst
  have hInj : (R : Set (U × ℝ)).InjOn Prod.fst := fun p₁ hp₁ p₂ hp₂ hEq ↦
    Prod.ext hEq (hUniq p₁.fst p₁.snd p₂.snd hp₁ (hEq ▸ hp₂))
  have hCard : A.card = R.card := Finset.card_image_of_injOn hInj
  have htOf : ∀ u : A, ∃ t : ℝ, (u.val, t) ∈ R := fun u ↦ by
    rcases Finset.mem_image.mp u.property with ⟨p, hpR, hpu⟩
    exact ⟨p.snd, hpu ▸ hpR⟩
  let r : A → ℝ := fun u ↦ (htOf u).choose
  have hAShat : FatShatters (F : Set (U → ℝ)) γ A := by
    refine ⟨r, fun yA ↦ ?_⟩
    rcases hShat (fun p ↦ yA ⟨p.val.fst, Finset.mem_image_of_mem Prod.fst p.property⟩) with
      ⟨f, hf, hfy⟩
    exact ⟨f, Finset.mem_coe.mpr hf, fun u ↦
      hfy ⟨(u.val, r u), (htOf u).choose_spec⟩⟩
  have hLe := (le_fatShatteringDim_of_fatShatters hAShat).trans hdim
  rw [hCard, Nat.cast_le] at hLe
  exact hLe

/-- Shattering-count upper bound: if $\mathrm{fat}_\gamma(F) \le d$, then
$|\mathrm{Sh}_G(F, \gamma)| \le \sum_{j=0}^d \binom{|U|}{j} |G|^j$. -/
theorem card_gridShatterFamily_le {U : Type*} [Fintype U]
    {F : Finset (U → ℝ)} {G : Finset ℝ} {γ : ℝ} {d : ℕ}
    (hdim : fatShatteringDim γ (F : Set (U → ℝ)) ≤ (d : ℕ∞)) :
    (gridShatterFamily F G γ).card ≤
      ∑ j ∈ Finset.range (d + 1), (Fintype.card U).choose j * G.card ^ j := by
  classical
  let enc : Finset (U × ℝ) → (U → Option G) := fun R u ↦
    if h : ∃ t ∈ G, (u, t) ∈ R then some ⟨h.choose, h.choose_spec.left⟩ else none
  let supp : (U → Option G) → Finset U := fun φ ↦ Finset.univ.filter fun u ↦ (φ u).isSome
  let tgt : Finset (U → Option G) := Finset.univ.filter fun φ ↦ (supp φ).card ≤ d
  have hTgtCard : tgt.card =
      ∑ j ∈ Finset.range (d + 1), (Fintype.card U).choose j * G.card ^ j := by
    let doms : Finset (Finset U) := Finset.univ.filter fun A : Finset U ↦ A.card ≤ d
    have hFibSum : tgt.card = ∑ A ∈ doms, (tgt.filter fun φ ↦ supp φ = A).card := by
      have hMaps : ∀ φ ∈ tgt, supp φ ∈ doms := fun φ hφ ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hφ).right⟩
      simpa only [Finset.card_eq_sum_ones] using
        (Finset.sum_fiberwise_of_maps_to (s := tgt) (t := doms) (g := supp)
          (f := fun _ ↦ (1 : ℕ)) hMaps).symm
    have hFibCard : ∀ A ∈ doms, (tgt.filter fun φ ↦ supp φ = A).card = G.card ^ A.card := by
      intro A hA
      have hACard : A.card ≤ d := (Finset.mem_filter.mp hA).right
      let toFn : (A → G) → (U → Option G) := fun ψ u ↦
        if hu : u ∈ A then some (ψ ⟨u, hu⟩) else none
      have hInj : Function.Injective toFn := fun ψ₁ ψ₂ hEq ↦ by
        funext ⟨u, hu⟩
        have hApp := congrFun hEq u
        simp only [toFn, dite_eq_left_of_eq_true (eq_true hu), Option.some.injEq] at hApp
        exact hApp
      have hImageEq : (Finset.univ : Finset (A → G)).image toFn =
          tgt.filter fun φ ↦ supp φ = A := by
        ext φ
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
        refine ⟨?_, ?_⟩
        · rintro ⟨ψ, rfl⟩
          have hSuppEq : supp (toFn ψ) = A := by
            ext u; simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, toFn]
            by_cases hu : u ∈ A <;> simp [hu]
          refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hSuppEq⟩
          rw [hSuppEq]
          exact hACard
        · rintro ⟨_, hSuppEq⟩
          refine ⟨fun u ↦ ?_, funext fun u ↦ ?_⟩
          · have huSupp : u.val ∈ supp φ := by rw [hSuppEq]; exact u.property
            exact Option.get _ (Finset.mem_filter.mp huSupp).right
          by_cases hu : u ∈ A
          · simp only [toFn, dite_eq_left_of_eq_true (eq_true hu)]
            exact Option.some_get _
          · have huNot : u ∉ supp φ := hSuppEq ▸ hu
            simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and] at huNot
            cases hφu : φ u with
            | none => simp [toFn, hu]
            | some _ => simp [hφu] at huNot
      rw [← hImageEq, Finset.card_image_of_injective _ hInj, Finset.card_univ, Fintype.card_fun,
        Fintype.card_coe, Fintype.card_coe]
    rw [hFibSum, Finset.sum_congr rfl hFibCard]
    have hDomPow : doms = (Finset.range (d + 1)).biUnion
        fun j ↦ (Finset.univ : Finset U).powersetCard j := by
      ext A
      simp only [doms, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_range, Finset.mem_powersetCard]
      exact ⟨fun hle ↦ ⟨A.card, Nat.lt_succ_of_le hle, Finset.subset_univ A, rfl⟩,
        fun ⟨_, hj, _, hcard⟩ ↦ by omega⟩
    rw [hDomPow, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_congr rfl fun A hA ↦ by rw [(Finset.mem_powersetCard.mp hA).right],
        Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, smul_eq_mul]
    · intro j₁ _ j₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro A h1 h2
      exact hne ((Finset.mem_powersetCard.mp h1).right.symm.trans
        (Finset.mem_powersetCard.mp h2).right)
  rw [← hTgtCard]
  refine Finset.card_le_card_of_injOn enc ?_ ?_
  · intro R hR
    simp only [tgt, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    have hSuppSub : supp (enc R) ⊆ R.image Prod.fst := fun u hu ↦ by
      have hSome := (Finset.mem_filter.mp hu).right
      by_cases hex : ∃ t ∈ G, (u, t) ∈ R
      · rcases hex with ⟨t, _, htR⟩; exact Finset.mem_image.mpr ⟨(u, t), htR, rfl⟩
      · simp [enc, hex] at hSome
    exact (Finset.card_le_card hSuppSub).trans
      (Finset.card_image_le.trans (card_le_of_mem_gridShatterFamily hdim hR))
  · intro R₁ hR₁ R₂ hR₂ hEq
    have hSub : ∀ R R', IsPartialThresholdAssign G R → enc R = enc R' → R ⊆ R' := by
      rintro R R' ⟨hMemG, hUniq⟩ hEnc ⟨u, t⟩ hpR
      have hex₁ : ∃ t' ∈ G, (u, t') ∈ R := ⟨t, hMemG (u, t) hpR, hpR⟩
      have hApp := congrFun hEnc u
      simp only [enc, dite_eq_left_of_eq_true (eq_true hex₁)] at hApp
      by_cases hex₂ : ∃ t' ∈ G, (u, t') ∈ R'
      · simp only [dite_eq_left_of_eq_true (eq_true hex₂), Option.some.injEq] at hApp
        have htEq : hex₁.choose = hex₂.choose := congrArg Subtype.val hApp
        rw [hUniq u t hex₁.choose hpR hex₁.choose_spec.right, htEq]
        exact hex₂.choose_spec.right
      · simp [hex₂] at hApp
    exact Finset.Subset.antisymm
      (hSub R₁ R₂ (mem_gridShatterFamily_iff.mp (Finset.mem_coe.mp hR₁)).left hEq)
      (hSub R₂ R₁ (mem_gridShatterFamily_iff.mp (Finset.mem_coe.mp hR₂)).left hEq.symm)

/-- When $F$ is nonempty, $\emptyset \in \mathrm{Sh}_G(F, \gamma)$. -/
theorem empty_mem_gridShatterFamily {U : Type*} [Fintype U]
    {F : Finset (U → ℝ)} (hF : F.Nonempty) (G : Finset ℝ) (γ : ℝ) :
    ∅ ∈ gridShatterFamily F G γ := by
  rw [mem_gridShatterFamily_iff]
  refine ⟨⟨fun _ hp ↦ False.elim (Finset.notMem_empty _ hp),
    fun _ _ _ h ↦ False.elim (Finset.notMem_empty _ h)⟩, fun _ ↦ ?_⟩
  rcases hF with ⟨f, hf⟩
  exact ⟨f, hf, fun p ↦ False.elim (Finset.notMem_empty _ p.property)⟩

/-- When $F$ is nonempty, $|\mathrm{Sh}_G(F, \gamma)| \ge 1$. -/
theorem one_le_card_gridShatterFamily {U : Type*} [Fintype U]
    {F : Finset (U → ℝ)} (hF : F.Nonempty) (G : Finset ℝ) (γ : ℝ) :
    1 ≤ (gridShatterFamily F G γ).card :=
  Finset.card_pos.mpr ⟨∅, empty_mem_gridShatterFamily hF G γ⟩

/-- **Pajor's inequality for grid-restricted fat-shattering**: if $F_1, F_2 \subseteq F$ are
separated at coordinate $u_0 \in U$ and threshold $g_0 \in G$ by margin $\gamma > 0$, then
$|\mathrm{Sh}_G(F, \gamma)| \ge |\mathrm{Sh}_G(F_1, \gamma)| + |\mathrm{Sh}_G(F_2, \gamma)|$. -/
theorem card_gridShatterFamily_add_le {U : Type*} [Fintype U]
    {F F₁ F₂ : Finset (U → ℝ)} {G : Finset ℝ} {γ : ℝ} (hγ : 0 < γ)
    (hF₁ : F₁ ⊆ F) (hF₂ : F₂ ⊆ F) {u₀ : U} {g₀ : ℝ} (hg₀ : g₀ ∈ G)
    (hsep₁ : ∀ f ∈ F₁, g₀ + γ ≤ f u₀) (hsep₂ : ∀ f ∈ F₂, f u₀ ≤ g₀ - γ) :
    (gridShatterFamily F₁ G γ).card + (gridShatterFamily F₂ G γ).card ≤
      (gridShatterFamily F G γ).card := by
  classical
  let 𝒮 := gridShatterFamily F G γ
  let 𝒮₁ := gridShatterFamily F₁ G γ
  let 𝒮₂ := gridShatterFamily F₂ G γ
  have hSubUnion : 𝒮₁ ∪ 𝒮₂ ⊆ 𝒮 := Finset.union_subset
    (gridShatterFamily_mono hF₁ G γ) (gridShatterFamily_mono hF₂ G γ)
  have hu₀Not : ∀ R ∈ 𝒮₁ ∩ 𝒮₂, ∀ t : ℝ, (u₀, t) ∉ R := by
    intro R hR t hut
    rw [Finset.mem_inter, mem_gridShatterFamily_iff, mem_gridShatterFamily_iff] at hR
    rcases hR.left.right (fun p ↦ if p.val = (u₀, t) then -1 else 1) with ⟨f₁, hf₁, hfy₁⟩
    rcases hR.right.right (fun p ↦ if p.val = (u₀, t) then 1 else -1) with ⟨f₂, hf₂, hfy₂⟩
    have h1 := hfy₁ ⟨(u₀, t), hut⟩; have h2 := hfy₂ ⟨(u₀, t), hut⟩
    simp only [↓reduceIte, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul,
      one_mul] at h1 h2
    linarith [hsep₁ f₁ hf₁, hsep₂ f₂ hf₂]
  let Φ : Finset (U × ℝ) → Finset (U × ℝ) := insert (u₀, g₀)
  let ℐ := (𝒮₁ ∩ 𝒮₂).image Φ
  have hPhiInj : ((𝒮₁ ∩ 𝒮₂ : Finset _) : Set _).InjOn Φ := fun R₁ hR₁ R₂ hR₂ hEq ↦ by
    simpa only [Φ, Finset.erase_insert (hu₀Not R₁ hR₁ g₀),
      Finset.erase_insert (hu₀Not R₂ hR₂ g₀)] using congrArg (fun S ↦ S.erase (u₀, g₀)) hEq
  have hImgSub : ℐ ⊆ 𝒮 := by
    intro S hS
    rcases Finset.mem_image.mp hS with ⟨R, hR, rfl⟩
    have hR₁ := mem_gridShatterFamily_iff.mp (Finset.mem_inter.mp hR).left
    have hR₂ := mem_gridShatterFamily_iff.mp (Finset.mem_inter.mp hR).right
    rw [mem_gridShatterFamily_iff]
    refine ⟨⟨fun p hp ↦ (Finset.mem_insert.mp hp).elim (fun h ↦ h ▸ hg₀) (hR₁.left.left p),
      fun u t₁ t₂ h₁ h₂ ↦ ?_⟩, fun y ↦ ?_⟩
    · rcases Finset.mem_insert.mp h₁ with h1eq | h1R <;>
        rcases Finset.mem_insert.mp h₂ with h2eq | h2R
      · exact (Prod.mk.inj h1eq).right.trans (Prod.mk.inj h2eq).right.symm
      · exact False.elim (hu₀Not R hR t₂ ((Prod.mk.inj h1eq).left ▸ h2R))
      · exact False.elim (hu₀Not R hR t₁ ((Prod.mk.inj h2eq).left ▸ h1R))
      · exact hR₁.left.right u t₁ t₂ h1R h2R
    · have hMem : (u₀, g₀) ∈ Φ R := Finset.mem_insert_self _ _
      rcases Int.units_eq_one_or (y ⟨(u₀, g₀), hMem⟩) with hy | hy
      · rcases hR₁.right (fun p ↦ y ⟨p.val, Finset.mem_insert_of_mem p.property⟩) with ⟨f, hf, hfy⟩
        exact ⟨f, hF₁ hf, fun p ↦ (Finset.mem_insert.mp p.property).elim
          (fun hpEq ↦ by
            rw [show p = ⟨(u₀, g₀), hMem⟩ from Subtype.ext hpEq, hy]
            simp only [Units.val_one, Int.cast_one, one_mul]; linarith [hsep₁ f hf])
          (fun hpR ↦ hfy ⟨p.val, hpR⟩)⟩
      · rcases hR₂.right (fun p ↦ y ⟨p.val, Finset.mem_insert_of_mem p.property⟩) with ⟨f, hf, hfy⟩
        exact ⟨f, hF₂ hf, fun p ↦ (Finset.mem_insert.mp p.property).elim
          (fun hpEq ↦ by
            rw [show p = ⟨(u₀, g₀), hMem⟩ from Subtype.ext hpEq, hy]
            simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul]
            linarith [hsep₂ f hf])
          (fun hpR ↦ hfy ⟨p.val, hpR⟩)⟩
  have hDisj : Disjoint (𝒮₁ ∪ 𝒮₂) ℐ := by
    rw [Finset.disjoint_left]
    intro S hSU hSI
    rcases Finset.mem_image.mp hSI with ⟨R, _, rfl⟩
    have hMem : (u₀, g₀) ∈ Φ R := Finset.mem_insert_self _ _
    rcases Finset.mem_union.mp hSU with hS₁ | hS₂
    · rcases (mem_gridShatterFamily_iff.mp hS₁).right (fun _ ↦ -1) with ⟨f, hf, hfy⟩
      have hLine := hfy ⟨(u₀, g₀), hMem⟩; simp at hLine; linarith [hsep₁ f hf]
    · rcases (mem_gridShatterFamily_iff.mp hS₂).right (fun _ ↦ 1) with ⟨f, hf, hfy⟩
      have hLine := hfy ⟨(u₀, g₀), hMem⟩; simp at hLine; linarith [hsep₂ f hf]
  rw [(Finset.card_union_add_card_inter 𝒮₁ 𝒮₂).symm, ← Finset.card_image_of_injOn hPhiInj,
    ← Finset.card_union_of_disjoint hDisj]
  exact Finset.card_le_card (Finset.union_subset hSubUnion hImgSub)

end GridPajor

/-! ### 2. Empirical $L_1$-Separation Splitting and Power Lower Bound -/

section L1SplitAndPower

/-- Interior uniform threshold grid $G_K \coloneqq \{(k + 1) / (K + 1) : 0 \le k < K\} \subseteq
(0, 1)$. -/
@[expose] def uniformGrid (K : ℕ) : Finset ℝ :=
  (Finset.range K).image fun k : ℕ ↦ ((k : ℝ) + 1) / ((K : ℝ) + 1)

/-- Definitional expansion of `uniformGrid`. -/
lemma uniformGrid_def (K : ℕ) :
    uniformGrid K = (Finset.range K).image fun k : ℕ ↦ ((k : ℝ) + 1) / ((K : ℝ) + 1) := rfl

/-- Membership characterization for `uniformGrid`. -/
theorem mem_uniformGrid_iff {K : ℕ} {t : ℝ} :
    t ∈ uniformGrid K ↔ ∃ k < K, ((k : ℝ) + 1) / ((K : ℝ) + 1) = t := by
  simp only [uniformGrid_def, Finset.mem_image, Finset.mem_range]

/-- Cardinality of `uniformGrid K` equals `K`. -/
@[simp, grind =] theorem card_uniformGrid (K : ℕ) : (uniformGrid K).card = K := by
  rw [uniformGrid_def, Finset.card_image_of_injective _ (fun k₁ k₂ hEq ↦ by
    have hDen : ((K : ℝ) + 1) ≠ 0 := by positivity
    exact Nat.cast_injective (add_right_cancel ((div_left_inj₀ hDen).mp hEq))), Finset.card_range]

/-- Every element of `uniformGrid K` lies in the open unit interval $(0, 1)$. -/
theorem uniformGrid_mem_Ioo {K : ℕ} {t : ℝ} (ht : t ∈ uniformGrid K) :
    t ∈ Set.Ioo (0 : ℝ) 1 := by
  rcases mem_uniformGrid_iff.mp ht with ⟨k, hk, rfl⟩
  have hk' : (k : ℝ) + 1 < (K : ℝ) + 1 := by exact_mod_cast Nat.succ_lt_succ hk
  exact ⟨by positivity, (div_lt_one (by positivity)).mpr hk'⟩

private lemma card_filter_uniformGrid_Ico (K : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) :
    ((K : ℝ) + 1) * (b - a) - 1 ≤
      (((Finset.range K).filter fun k : ℕ ↦
        a ≤ ((k : ℝ) + 1) / ((K : ℝ) + 1) ∧ ((k : ℝ) + 1) / ((K : ℝ) + 1) < b).card : ℝ) := by
  by_cases hab : a < b
  · let L : ℕ := max 1 (Nat.ceil (((K : ℝ) + 1) * a))
    let R : ℕ := Nat.ceil (((K : ℝ) + 1) * b)
    have hDenPos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
    have hLUpper : (L : ℝ) ≤ ((K : ℝ) + 1) * a + 1 := by
      by_cases hL1 : Nat.ceil (((K : ℝ) + 1) * a) ≤ 1
      · rw [show L = 1 from max_eq_left hL1, Nat.cast_one]; linarith [mul_nonneg hDenPos.le ha]
      · rw [show L = Nat.ceil (((K : ℝ) + 1) * a) from max_eq_right (le_of_not_ge hL1)]
        exact (Nat.ceil_lt_add_one (mul_nonneg hDenPos.le ha)).le
    have hRLower : ((K : ℝ) + 1) * b ≤ (R : ℝ) := Nat.le_ceil _
    have hSub : (Finset.Ico L R).image (· - 1) ⊆ (Finset.range K).filter fun k : ℕ ↦
        a ≤ ((k : ℝ) + 1) / ((K : ℝ) + 1) ∧ ((k : ℝ) + 1) / ((K : ℝ) + 1) < b := by
      intro k hk
      rcases Finset.mem_image.mp hk with ⟨j, hj, rfl⟩
      rcases Finset.mem_Ico.mp hj with ⟨hjL, hjR⟩
      have hjGe1 : 1 ≤ j := (le_max_left 1 _).trans hjL
      have hRLeb : R ≤ K + 1 := Nat.ceil_le.mpr (by
        exact_mod_cast (mul_le_mul_of_nonneg_left hb hDenPos.le).trans_eq (mul_one _))
      have hjk : ((j - 1 : ℕ) : ℝ) + 1 = (j : ℝ) := by rw [Nat.cast_sub hjGe1]; ring
      simp only [Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, ?_, ?_⟩
      · rw [hjk, le_div_iff₀ hDenPos, mul_comm]
        exact (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right 1 _).trans hjL))
      · rw [hjk, div_lt_iff₀ hDenPos, mul_comm]; exact Nat.lt_ceil.mp hjR
    have hInj : ((Finset.Ico L R : Finset ℕ) : Set ℕ).InjOn (· - 1) := by
      intro j₁ hj₁ j₂ hj₂ hEq
      have h1 : 1 ≤ j₁ := (le_max_left 1 _).trans (Finset.mem_Ico.mp hj₁).left
      have h2 : 1 ≤ j₂ := (le_max_left 1 _).trans (Finset.mem_Ico.mp hj₂).left
      dsimp only at hEq; omega
    have hCardGe : (R - L : ℕ) ≤ ((Finset.range K).filter fun k : ℕ ↦
        a ≤ ((k : ℝ) + 1) / ((K : ℝ) + 1) ∧ ((k : ℝ) + 1) / ((K : ℝ) + 1) < b).card := by
      rw [← Nat.card_Ico L R, ← Finset.card_image_of_injOn hInj]; exact Finset.card_le_card hSub
    have hCardReal : (R : ℝ) - (L : ℝ) ≤ ((R - L : ℕ) : ℝ) := by
      rcases le_or_gt L R with hLR | hRL
      · rw [Nat.cast_sub hLR]
      · exact (by linarith [show (R : ℝ) < (L : ℝ) from Nat.cast_lt.mpr hRL] :
          (R : ℝ) - (L : ℝ) ≤ 0).trans (Nat.cast_nonneg _)
    have hCastLe : ((R - L : ℕ) : ℝ) ≤ (((Finset.range K).filter fun k : ℕ ↦
        a ≤ ((k : ℝ) + 1) / ((K : ℝ) + 1) ∧ ((k : ℝ) + 1) / ((K : ℝ) + 1) < b).card : ℝ) :=
      Nat.cast_le.mpr hCardGe
    linarith [show ((K : ℝ) + 1) * (b - a) = ((K : ℝ) + 1) * b - ((K : ℝ) + 1) * a by ring]
  · have hNeg : ((K : ℝ) + 1) * (b - a) - 1 ≤ 0 := by
      have := mul_nonpos_of_nonneg_of_nonpos (by positivity : (0 : ℝ) ≤ (K : ℝ) + 1)
        (sub_nonpos.mpr (le_of_not_gt hab))
      linarith
    exact hNeg.trans (Nat.cast_nonneg _)

/-- **Average pair-splitting in empirical $L_1$**: if $F \subseteq [0, 1]^U$ ($U$ finite nonempty,
$|F| = M \ge 2$) is $\eta$-separated in $d_{1, U}$ with $\eta \in (0, 1]$, $\gamma \in (0, \eta/2)$,
$\delta = \eta - 2\gamma$, and $K = \lceil 2 / \delta \rceil_+$, then there exist $u^* \in U$ and
$g^* \in G_K$ splitting $F$ into $F_1, F_2$ with $|F_1| \cdot |F_2| \ge (\delta / 8) M^2$. -/
theorem exists_split_of_empL1Separated {U : Type*} [Fintype U] [Nonempty U]
    {F : Finset (U → ℝ)} {η γ : ℝ} (hM : 2 ≤ F.card) (_hη0 : 0 < η) (_hη1 : η ≤ 1)
    (hγ0 : 0 < γ) (hγlt : γ < η / 2) (hbdd : ∀ f ∈ F, ∀ u, f u ∈ Set.Icc (0 : ℝ) 1)
    (hsep : ∀ f ∈ F, ∀ g ∈ F, f ≠ g → η ≤ (Fintype.card U : ℝ)⁻¹ * ∑ u : U, |f u - g u|) :
    let δ : ℝ := η - 2 * γ
    let K : ℕ := Nat.ceil (2 / δ)
    ∃ uStar : U, ∃ gStar ∈ uniformGrid K,
      let F₁ : Finset (U → ℝ) := F.filter fun f ↦ gStar + γ ≤ f uStar
      let F₂ : Finset (U → ℝ) := F.filter fun f ↦ f uStar ≤ gStar - γ
      (δ / 8) * (F.card : ℝ) ^ 2 ≤ (F₁.card : ℝ) * (F₂.card : ℝ) ∧
        1 ≤ F₁.card ∧ F₁.card < F.card ∧ 1 ≤ F₂.card ∧ F₂.card < F.card := by
  classical
  intro δ K
  have hδPos : 0 < δ := by dsimp [δ]; linarith
  have hKPos : 0 < K := Nat.ceil_pos.mpr (by positivity)
  let tOf : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1) / ((K : ℝ) + 1)
  let Lcnt : U → ℕ → ℕ := fun u k ↦ (F.filter fun f ↦ f u ≤ tOf k - γ).card
  let Rcnt : U → ℕ → ℕ := fun u k ↦ (F.filter fun f ↦ tOf k + γ ≤ f u).card
  have hPairAtU : ∀ u : U,
      ∑ f ∈ F, ∑ g ∈ F, (if f = g then (0 : ℝ) else
        ((K : ℝ) + 1) * (|f u - g u| - 2 * γ) - 1) ≤
        2 * ∑ k ∈ Finset.range K, (Lcnt u k : ℝ) * (Rcnt u k : ℝ) := by
    intro u
    let ind : (U → ℝ) → (U → ℝ) → ℕ → ℝ := fun f g k ↦
      if min (f u) (g u) + γ ≤ tOf k ∧ tOf k < max (f u) (g u) - γ then 1 else 0
    have hSingle : ∀ f ∈ F, ∀ g ∈ F, f ≠ g →
        ((K : ℝ) + 1) * (|f u - g u| - 2 * γ) - 1 ≤ ∑ k ∈ Finset.range K, ind f g k := by
      intro f hf g hg _
      by_cases hGap : 2 * γ < |f u - g u|
      · have hMinMax : max (f u) (g u) - min (f u) (g u) = |f u - g u| := by
          rcases le_total (f u) (g u) with hfg | hgf
          · rw [max_eq_right hfg, min_eq_left hfg, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hfg)]
          · rw [max_eq_left hgf, min_eq_right hgf, abs_of_nonneg (sub_nonneg.mpr hgf)]
        have ha : 0 ≤ min (f u) (g u) + γ := by
          linarith [le_min (hbdd f hf u).left (hbdd g hg u).left]
        have hb : max (f u) (g u) - γ ≤ 1 := by
          linarith [max_le (hbdd f hf u).right (hbdd g hg u).right]
        have hCnt := card_filter_uniformGrid_Ico K ha hb
        have hIndEq : ∑ k ∈ Finset.range K, ind f g k =
            (((Finset.range K).filter fun k : ℕ ↦
              min (f u) (g u) + γ ≤ ((k : ℝ) + 1) / ((K : ℝ) + 1) ∧
                ((k : ℝ) + 1) / ((K : ℝ) + 1) < max (f u) (g u) - γ).card : ℝ) := by
          simp only [ind, Finset.sum_boole, tOf]
        rw [show |f u - g u| - 2 * γ = max (f u) (g u) - γ - (min (f u) (g u) + γ) by linarith,
          hIndEq]
        exact hCnt
      · have hLe : ((K : ℝ) + 1) * (|f u - g u| - 2 * γ) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr (le_of_not_gt hGap))
        have hSumNN : 0 ≤ ∑ k ∈ Finset.range K, ind f g k :=
          Finset.sum_nonneg fun _ _ ↦ by dsimp [ind]; positivity
        linarith
    have hStep1 :
        ∑ f ∈ F, ∑ g ∈ F, (if f = g then (0 : ℝ) else
          ((K : ℝ) + 1) * (|f u - g u| - 2 * γ) - 1) ≤
          ∑ k ∈ Finset.range K, ∑ f ∈ F, ∑ g ∈ F, (if f = g then (0 : ℝ) else ind f g k) := by
      have hA : ∑ f ∈ F, ∑ g ∈ F,
            (if f = g then (0 : ℝ) else ((K : ℝ) + 1) * (|f u - g u| - 2 * γ) - 1) ≤
          ∑ f ∈ F, ∑ g ∈ F, (if f = g then (0 : ℝ) else ∑ k ∈ Finset.range K, ind f g k) :=
        Finset.sum_le_sum fun f hf ↦ Finset.sum_le_sum fun g hg ↦ by
          by_cases hfg : f = g
          · simp [hfg]
          · simp only [hfg]; exact hSingle f hf g hg hfg
      refine hA.trans_eq ?_
      have hPush : ∑ f ∈ F, ∑ g ∈ F, (if f = g then (0 : ℝ) else ∑ k ∈ Finset.range K, ind f g k) =
          ∑ f ∈ F, ∑ g ∈ F, ∑ k ∈ Finset.range K, (if f = g then (0 : ℝ) else ind f g k) :=
        Finset.sum_congr rfl fun f _ ↦ Finset.sum_congr rfl fun g _ ↦ by
          by_cases hfg : f = g <;> simp [hfg]
      rw [hPush, Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
    refine hStep1.trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    let Fl := F.filter fun f ↦ f u ≤ tOf k - γ
    let Fr := F.filter fun f ↦ tOf k + γ ≤ f u
    have hBoundK : ∑ f ∈ F, ∑ g ∈ F, (if f = g then (0 : ℝ) else ind f g k) ≤
        ∑ f ∈ F, ∑ g ∈ F, ((if f ∈ Fl ∧ g ∈ Fr then (1 : ℝ) else 0) +
          (if g ∈ Fl ∧ f ∈ Fr then (1 : ℝ) else 0)) := by
      refine Finset.sum_le_sum fun f hf ↦ Finset.sum_le_sum fun g hg ↦ ?_
      by_cases hfg : f = g
      · simp only [hfg, ↓reduceIte]; positivity
      · simp only [hfg, ↓reduceIte, ind]
        by_cases hCond : min (f u) (g u) + γ ≤ tOf k ∧ tOf k < max (f u) (g u) - γ
        · simp only [hCond]
          rcases le_total (f u) (g u) with hle | hge
          · have hfFl : f ∈ Fl := Finset.mem_filter.mpr ⟨hf, by
              have := hCond.left; rw [min_eq_left hle] at this; linarith⟩
            have hgFr : g ∈ Fr := Finset.mem_filter.mpr ⟨hg, by
              have := hCond.right; rw [max_eq_right hle] at this; linarith⟩
            simp only [hfFl, hgFr, and_self, ↓reduceIte]
            exact le_add_of_nonneg_right (by positivity)
          · have hgFl : g ∈ Fl := Finset.mem_filter.mpr ⟨hg, by
              have := hCond.left; rw [min_eq_right hge] at this; linarith⟩
            have hfFr : f ∈ Fr := Finset.mem_filter.mpr ⟨hf, by
              have := hCond.right; rw [max_eq_left hge] at this; linarith⟩
            simp only [hgFl, hfFr, and_self, ↓reduceIte]
            exact le_add_of_nonneg_left (by positivity)
        · simp only [hCond, ↓reduceIte]; positivity
    refine hBoundK.trans_eq ?_
    simp only [Finset.sum_add_distrib]
    have hHalf : ∀ a b : Finset (U → ℝ),
        ∑ f ∈ F, ∑ g ∈ F, (if f ∈ a ∧ g ∈ b then (1 : ℝ) else 0) =
          ((F ∩ a).card : ℝ) * ((F ∩ b).card : ℝ) := fun a b ↦ by
      have hRow : ∀ f ∈ F, ∑ g ∈ F, (if f ∈ a ∧ g ∈ b then (1 : ℝ) else 0) =
          if f ∈ a then ((F ∩ b).card : ℝ) else 0 := fun f _ ↦ by
        by_cases hfa : f ∈ a
        · simp [hfa]
        · simp [hfa]
      rw [Finset.sum_congr rfl hRow, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
        Finset.filter_mem_eq_inter]
    have hFlEq : F ∩ Fl = Fl := Finset.inter_eq_right.mpr (Finset.filter_subset _ _)
    have hFrEq : F ∩ Fr = Fr := Finset.inter_eq_right.mpr (Finset.filter_subset _ _)
    rw [hHalf Fl Fr, Finset.sum_comm, hHalf Fl Fr, hFlEq, hFrEq]
    dsimp only [Lcnt, Rcnt, Fl, Fr]
    ring
  have hGlobal :
      (F.card : ℝ) * ((F.card : ℝ) - 1) * (Fintype.card U : ℝ) * (((K : ℝ) + 1) * δ - 1) ≤
        2 * ∑ u : U, ∑ k ∈ Finset.range K, (Lcnt u k : ℝ) * (Rcnt u k : ℝ) := by
    have hSumU := Finset.sum_le_sum (s := (Finset.univ : Finset U)) fun u _ ↦ hPairAtU u
    rw [← Finset.mul_sum] at hSumU
    have hLhsSwap :
        ∑ u : U, ∑ f ∈ F, ∑ g ∈ F, (if f = g then (0 : ℝ) else
          ((K : ℝ) + 1) * (|f u - g u| - 2 * γ) - 1) =
          ∑ f ∈ F, ∑ g ∈ F, (if f = g then (0 : ℝ) else
            ((K : ℝ) + 1) * ((∑ u : U, |f u - g u|) - (Fintype.card U : ℝ) * (2 * γ)) -
              (Fintype.card U : ℝ)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun f _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      by_cases hfg : f = g
      · simp [hfg]
      · simp only [hfg, ↓reduceIte, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul, ← Finset.mul_sum]
        ring
    have hSepLower :
        (F.card : ℝ) * ((F.card : ℝ) - 1) * (Fintype.card U : ℝ) * (((K : ℝ) + 1) * δ - 1) ≤
          ∑ f ∈ F, ∑ g ∈ F, (if f = g then (0 : ℝ) else
            ((K : ℝ) + 1) * ((∑ u : U, |f u - g u|) - (Fintype.card U : ℝ) * (2 * γ)) -
              (Fintype.card U : ℝ)) := by
      have hTerm : ∀ f ∈ F, ∀ g ∈ F,
          (if f = g then (0 : ℝ) else (Fintype.card U : ℝ) * (((K : ℝ) + 1) * δ - 1)) ≤
            (if f = g then (0 : ℝ) else
              ((K : ℝ) + 1) * ((∑ u : U, |f u - g u|) - (Fintype.card U : ℝ) * (2 * γ)) -
                (Fintype.card U : ℝ)) := by
        intro f hf g hg
        by_cases hfg : f = g
        · simp [hfg]
        · simp only [hfg, ↓reduceIte]
          have hSumDist : (Fintype.card U : ℝ) * η ≤ ∑ u : U, |f u - g u| := by
            have hUCastPos : (0 : ℝ) < (Fintype.card U : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
            have := hsep f hf g hg hfg
            rwa [← div_eq_inv_mul, le_div_iff₀' hUCastPos] at this
          have hExpand : (Fintype.card U : ℝ) * (((K : ℝ) + 1) * δ - 1) =
              ((K : ℝ) + 1) * ((Fintype.card U : ℝ) * η - (Fintype.card U : ℝ) * (2 * γ)) -
                (Fintype.card U : ℝ) := by dsimp only [δ]; ring
          rw [hExpand]
          gcongr
      have hCountOff :
          ∑ f ∈ F, ∑ g ∈ F,
            (if f = g then (0 : ℝ) else (Fintype.card U : ℝ) * (((K : ℝ) + 1) * δ - 1)) =
              (F.card : ℝ) * ((F.card : ℝ) - 1) * (Fintype.card U : ℝ) *
                (((K : ℝ) + 1) * δ - 1) := by
        have hRow : ∀ f ∈ F, ∑ g ∈ F, (if f = g then (0 : ℝ) else
            (Fintype.card U : ℝ) * (((K : ℝ) + 1) * δ - 1)) =
            ((F.card : ℝ) - 1) * ((Fintype.card U : ℝ) * (((K : ℝ) + 1) * δ - 1)) := by
          intro f hf
          rw [← Finset.add_sum_erase F _ hf]
          simp only [↓reduceIte, zero_add]
          have hErase : ∑ g ∈ F.erase f, (if f = g then (0 : ℝ) else
              (Fintype.card U : ℝ) * (((K : ℝ) + 1) * δ - 1)) =
              ∑ _g ∈ F.erase f, (Fintype.card U : ℝ) * (((K : ℝ) + 1) * δ - 1) :=
            Finset.sum_congr rfl fun g hg ↦ by
              split_ifs with h
              · exact absurd h.symm (Finset.mem_erase.mp hg).left
              · rfl
          rw [hErase, Finset.sum_const, Finset.card_erase_of_mem hf, nsmul_eq_mul,
            Nat.cast_sub (by omega : 1 ≤ F.card), Nat.cast_one]
        rw [Finset.sum_congr rfl hRow, Finset.sum_const, nsmul_eq_mul]
        ring
      exact hCountOff.symm.le.trans (Finset.sum_le_sum fun f hf ↦ Finset.sum_le_sum fun g hg ↦
        hTerm f hf g hg)
    exact hSepLower.trans (hLhsSwap.symm.trans_le hSumU)
  have hKδ : 2 ≤ (K : ℝ) * δ := (div_le_iff₀ hδPos).mp (Nat.le_ceil (2 / δ))
  have hLinear : (K : ℝ) * (δ / 2) ≤ ((K : ℝ) + 1) * δ - 1 := by linarith
  have hMHalf : (F.card : ℝ) / 2 ≤ (F.card : ℝ) - 1 := by
    linarith [show (2 : ℝ) ≤ (F.card : ℝ) by exact_mod_cast hM]
  have hAvgLe : (Fintype.card U : ℝ) * (K : ℝ) * ((δ / 8) * (F.card : ℝ) ^ 2) ≤
      ∑ u : U, ∑ k ∈ Finset.range K, (Lcnt u k : ℝ) * (Rcnt u k : ℝ) := by
    have hNonneg1 : 0 ≤ (F.card : ℝ) - 1 := by
      linarith [show (2 : ℝ) ≤ (F.card : ℝ) by exact_mod_cast hM]
    have hNonneg2 : 0 ≤ ((K : ℝ) + 1) * δ - 1 :=
      le_trans (by positivity) hLinear
    have h1 : (F.card : ℝ) * ((F.card : ℝ) / 2) * (Fintype.card U : ℝ) * ((K : ℝ) * (δ / 2)) ≤
        (F.card : ℝ) * ((F.card : ℝ) - 1) * (Fintype.card U : ℝ) * (((K : ℝ) + 1) * δ - 1) := by
      gcongr
    linarith [h1.trans hGlobal]
  have hExists : ∃ uStar ∈ (Finset.univ : Finset U), ∃ kStar ∈ Finset.range K,
      (δ / 8) * (F.card : ℝ) ^ 2 ≤ (Lcnt uStar kStar : ℝ) * (Rcnt uStar kStar : ℝ) := by
    by_contra hAllLt
    push Not at hAllLt
    have hSumStrict : ∑ u : U, ∑ k ∈ Finset.range K, (Lcnt u k : ℝ) * (Rcnt u k : ℝ) <
        ∑ _u : U, ∑ _k ∈ Finset.range K, ((δ / 8) * (F.card : ℝ) ^ 2) :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun u hu ↦
        Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr hKPos.ne') fun k hk ↦
          hAllLt u hu k hk
    have hConstSum : ∑ _u : U, ∑ _k ∈ Finset.range K, ((δ / 8) * (F.card : ℝ) ^ 2) =
        (Fintype.card U : ℝ) * (K : ℝ) * ((δ / 8) * (F.card : ℝ) ^ 2) := by
      simp [Finset.sum_const, nsmul_eq_mul]; ring
    linarith
  rcases hExists with ⟨uStar, _, kStar, hkStar, hProdGe⟩
  let gStar : ℝ := tOf kStar
  let F₁ : Finset (U → ℝ) := F.filter fun f ↦ gStar + γ ≤ f uStar
  let F₂ : Finset (U → ℝ) := F.filter fun f ↦ f uStar ≤ gStar - γ
  have hF₁Eq : F₁.card = Rcnt uStar kStar := rfl
  have hF₂Eq : F₂.card = Lcnt uStar kStar := rfl
  have hProdPos : (0 : ℝ) < (F₁.card : ℝ) * (F₂.card : ℝ) := by
    rw [hF₁Eq, hF₂Eq, mul_comm (Rcnt uStar kStar : ℝ)]
    exact (by positivity : (0 : ℝ) < (δ / 8) * (F.card : ℝ) ^ 2).trans_le hProdGe
  have hF₁Pos : 1 ≤ F₁.card := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [h0, Nat.cast_zero, zero_mul] at hProdPos; exact lt_irrefl 0 hProdPos
  have hF₂Pos : 1 ≤ F₂.card := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [h0, Nat.cast_zero, mul_zero] at hProdPos; exact lt_irrefl 0 hProdPos
  have hDisj : Disjoint F₁ F₂ := by
    rw [Finset.disjoint_left]
    intro f hf₁ hf₂
    linarith [(Finset.mem_filter.mp hf₁).right, (Finset.mem_filter.mp hf₂).right]
  have hSumLe : F₁.card + F₂.card ≤ F.card := by
    rw [← Finset.card_union_of_disjoint hDisj]
    exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _)
      (Finset.filter_subset _ _))
  refine ⟨uStar, gStar, mem_uniformGrid_iff.mpr ⟨kStar, Finset.mem_range.mp hkStar, rfl⟩,
    ?_, hF₁Pos, Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hF₂Pos) hSumLe, hF₂Pos,
    Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_left hF₁Pos) hSumLe⟩
  rw [hF₁Eq, hF₂Eq, mul_comm (Rcnt uStar kStar : ℝ)]
  exact hProdGe

/-- **Power lower bound on grid-restricted shattered pairs**: under the hypotheses of
`exists_split_of_empL1Separated` (for any cardinality $M \ge 1$) with $\lambda \coloneqq 2 /
\log_2(8 / (\eta - 2\gamma))$, $|\mathrm{Sh}_{G_K}(F, \gamma)| \ge |F|^\lambda$. -/
theorem rpow_le_card_gridShatterFamily {U : Type*} [Fintype U] [Nonempty U]
    {F : Finset (U → ℝ)} {η γ : ℝ} (hF : 1 ≤ F.card) (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hγ0 : 0 < γ) (hγlt : γ < η / 2) (hbdd : ∀ f ∈ F, ∀ u, f u ∈ Set.Icc (0 : ℝ) 1)
    (hsep : ∀ f ∈ F, ∀ g ∈ F, f ≠ g → η ≤ (Fintype.card U : ℝ)⁻¹ * ∑ u : U, |f u - g u|) :
    (F.card : ℝ) ^ (2 / Real.logb 2 (8 / (η - 2 * γ))) ≤
      ((gridShatterFamily F (uniformGrid (Nat.ceil (2 / (η - 2 * γ)))) γ).card : ℝ) := by
  let δ : ℝ := η - 2 * γ
  let K : ℕ := Nat.ceil (2 / δ)
  let lam : ℝ := 2 / Real.logb 2 (8 / δ)
  have hδPos : 0 < δ := by dsimp [δ]; linarith
  have hRatioGt : 8 < 8 / δ := (lt_div_iff₀ hδPos).mpr (by linarith)
  have hBaseHalf : (δ / 8) ^ (lam / 2) = (1 / 2 : ℝ) := by
    have hInv : δ / 8 = (8 / δ)⁻¹ := by field_simp
    rw [hInv, Real.rpow_def_of_pos (by positivity), Real.log_inv]
    have hExpArg : (-(Real.log (8 / δ))) * (lam / 2) = Real.log (1 / 2) := by
      have hLogRatioNe : Real.log (8 / δ) ≠ 0 := (Real.log_pos (by linarith)).ne'
      have hLogb : Real.logb 2 (8 / δ) = Real.log (8 / δ) / Real.log 2 := rfl
      dsimp only [lam]
      rw [hLogb, one_div, Real.log_inv]
      field_simp
    rw [hExpArg, Real.exp_log (by norm_num)]
  have hInd : ∀ M : ℕ, 1 ≤ M → ∀ F' : Finset (U → ℝ), F'.card = M →
      (∀ f ∈ F', ∀ u, f u ∈ Set.Icc (0 : ℝ) 1) →
      (∀ f ∈ F', ∀ g ∈ F', f ≠ g → η ≤ (Fintype.card U : ℝ)⁻¹ * ∑ u : U, |f u - g u|) →
      (M : ℝ) ^ lam ≤ ((gridShatterFamily F' (uniformGrid K) γ).card : ℝ) := by
    intro M
    induction M using Nat.strong_induction_on with
    | ind M ih =>
      intro hMGe1 F' hCardF' hBddF' hSepF'
      by_cases hM1 : M = 1
      · subst hM1
        rw [Nat.cast_one, Real.one_rpow]
        exact_mod_cast one_le_card_gridShatterFamily
          (Finset.card_pos.mp (by omega)) (uniformGrid K) γ
      · have hMGe2 : 2 ≤ F'.card := by omega
        rcases exists_split_of_empL1Separated hMGe2 hη0 hη1 hγ0 hγlt hBddF' hSepF' with
          ⟨uStar, gStar, hgStarMem, hProdGe, hF₁Pos, hF₁Lt, hF₂Pos, hF₂Lt⟩
        let F₁ := F'.filter fun f ↦ gStar + γ ≤ f uStar
        let F₂ := F'.filter fun f ↦ f uStar ≤ gStar - γ
        have hF₁Sub : F₁ ⊆ F' := Finset.filter_subset _ _
        have hF₂Sub : F₂ ⊆ F' := Finset.filter_subset _ _
        have hIH₁ := ih F₁.card (hCardF' ▸ hF₁Lt) hF₁Pos F₁ rfl
          (fun f hf ↦ hBddF' f (hF₁Sub hf))
          (fun f hf g hg ↦ hSepF' f (hF₁Sub hf) g (hF₁Sub hg))
        have hIH₂ := ih F₂.card (hCardF' ▸ hF₂Lt) hF₂Pos F₂ rfl
          (fun f hf ↦ hBddF' f (hF₂Sub hf))
          (fun f hf g hg ↦ hSepF' f (hF₂Sub hf) g (hF₂Sub hg))
        have hPajor : ((gridShatterFamily F₁ (uniformGrid K) γ).card : ℝ) +
            ((gridShatterFamily F₂ (uniformGrid K) γ).card : ℝ) ≤
              ((gridShatterFamily F' (uniformGrid K) γ).card : ℝ) := by
          exact_mod_cast card_gridShatterFamily_add_le hγ0 hF₁Sub hF₂Sub hgStarMem
            (fun f hf ↦ (Finset.mem_filter.mp hf).right)
            (fun f hf ↦ (Finset.mem_filter.mp hf).right)
        have hAMGM : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → 2 * Real.sqrt (a * b) ≤ a + b := fun a b ha hb ↦ by
          have hSq : 0 ≤ (Real.sqrt a - Real.sqrt b) ^ 2 := sq_nonneg _
          rw [sub_sq, Real.sq_sqrt ha, Real.sq_sqrt hb] at hSq
          have hMulAssoc : 2 * Real.sqrt (a * b) = 2 * Real.sqrt a * Real.sqrt b := by
            rw [Real.sqrt_mul ha]; ring
          linarith
        have hLog2Pos : 0 < Real.logb 2 (8 / δ) := Real.logb_pos (by norm_num) (by linarith)
        have hLamPos : 0 < lam := by dsimp [lam]; positivity
        have hSqrtProd : Real.sqrt ((F₁.card : ℝ) ^ lam * (F₂.card : ℝ) ^ lam) =
            ((F₁.card : ℝ) * (F₂.card : ℝ)) ^ (lam / 2) := by
          rw [Real.sqrt_eq_rpow, ← Real.mul_rpow (by positivity) (by positivity),
            ← Real.rpow_mul (by positivity)]
          ring_nf
        have hLowerProd : (δ / 8 * (F'.card : ℝ) ^ 2) ^ (lam / 2) ≤
            ((F₁.card : ℝ) * (F₂.card : ℝ)) ^ (lam / 2) :=
          Real.rpow_le_rpow (by positivity) hProdGe (by positivity)
        have hSplitPow : (δ / 8 * (F'.card : ℝ) ^ 2) ^ (lam / 2) =
            (δ / 8) ^ (lam / 2) * (F'.card : ℝ) ^ lam := by
          rw [Real.mul_rpow (by positivity) (by positivity),
            ← Real.rpow_natCast (F'.card : ℝ) 2, ← Real.rpow_mul (by positivity)]
          ring_nf
        have hMGoal : (M : ℝ) ^ lam = 2 * ((δ / 8 * (F'.card : ℝ) ^ 2) ^ (lam / 2)) := by
          rw [hSplitPow, hBaseHalf, hCardF']
          ring
        calc
          (M : ℝ) ^ lam = 2 * ((δ / 8 * (F'.card : ℝ) ^ 2) ^ (lam / 2)) := hMGoal
          _ ≤ 2 * ((F₁.card : ℝ) * (F₂.card : ℝ)) ^ (lam / 2) := by linarith
          _ = 2 * Real.sqrt ((F₁.card : ℝ) ^ lam * (F₂.card : ℝ) ^ lam) := by rw [hSqrtProd]
          _ ≤ (F₁.card : ℝ) ^ lam + (F₂.card : ℝ) ^ lam :=
            hAMGM ((F₁.card : ℝ) ^ lam) ((F₂.card : ℝ) ^ lam)
              (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
          _ ≤ ((gridShatterFamily F₁ (uniformGrid K) γ).card : ℝ) +
                ((gridShatterFamily F₂ (uniformGrid K) γ).card : ℝ) := add_le_add hIH₁ hIH₂
          _ ≤ ((gridShatterFamily F' (uniformGrid K) γ).card : ℝ) := hPajor
  exact hInd F.card hF F rfl hbdd hsep

end L1SplitAndPower

/-! ### 3. Internal Empirical $L_1$ Covering/Packing and Haussler Subsampling -/

section InternalCoveringAndSubsampling

variable {α : Type*}

/-- Internal empirical $L_1$ $\eta$-cover of $\mathcal{F}$ on $x : \mathrm{Fin}\,n \to \alpha$:
a finite subset $C \subseteq \mathcal{F}$ such that every $f \in \mathcal{F}$ has $d_{1, x}(f, g)
< \eta$ for some $g \in C$. -/
@[expose] def IsInternalEmpL1Cover (η : ℝ) {n : ℕ} (ℱ : Set (α → ℝ)) (x : Fin n → α)
    (C : Finset (α → ℝ)) : Prop :=
  (∀ g ∈ C, g ∈ ℱ) ∧ ∀ f ∈ ℱ, ∃ g ∈ C, empLpDist 1 x f g < η

/-- Definitional expansion of `IsInternalEmpL1Cover`. -/
lemma isInternalEmpL1Cover_def (η : ℝ) {n : ℕ} (ℱ : Set (α → ℝ)) (x : Fin n → α)
    (C : Finset (α → ℝ)) :
    IsInternalEmpL1Cover η ℱ x C =
      ((∀ g ∈ C, g ∈ ℱ) ∧ ∀ f ∈ ℱ, ∃ g ∈ C, empLpDist 1 x f g < η) := rfl

/-- Characterization of `IsInternalEmpL1Cover`. -/
theorem isInternalEmpL1Cover_iff {η : ℝ} {n : ℕ} {ℱ : Set (α → ℝ)} {x : Fin n → α}
    {C : Finset (α → ℝ)} :
    IsInternalEmpL1Cover η ℱ x C ↔
      (∀ g ∈ C, g ∈ ℱ) ∧ ∀ f ∈ ℱ, ∃ g ∈ C, empLpDist 1 x f g < η := Iff.rfl

/-- Every internal empirical $L_1$ cover is in particular a strict empirical $L_1$ cover. -/
theorem IsInternalEmpL1Cover.toIsEmpLpCover {η : ℝ} {n : ℕ} {ℱ : Set (α → ℝ)} {x : Fin n → α}
    {C : Finset (α → ℝ)} (hC : IsInternalEmpL1Cover η ℱ x C) :
    IsEmpLpCover 1 η ℱ x C := hC.right

/-- Internal empirical $L_1$ $\eta$-covering number $\mathcal{N}_1(\eta, \mathcal{F}, x) \in
\mathbb{N}_\infty$. -/
@[expose] def internalEmpL1CoveringNumber (η : ℝ) {n : ℕ} (ℱ : Set (α → ℝ)) (x : Fin n → α) : ℕ∞ :=
  ⨅ (C : Finset (α → ℝ)) (_ : IsInternalEmpL1Cover η ℱ x C), (C.card : ℕ∞)

/-- Definitional expansion of `internalEmpL1CoveringNumber`. -/
lemma internalEmpL1CoveringNumber_def (η : ℝ) {n : ℕ} (ℱ : Set (α → ℝ)) (x : Fin n → α) :
    internalEmpL1CoveringNumber η ℱ x =
      ⨅ (C : Finset (α → ℝ)) (_ : IsInternalEmpL1Cover η ℱ x C), (C.card : ℕ∞) := rfl

/-- Any internal empirical $L_1$ $\eta$-cover witnesses `internalEmpL1CoveringNumber η ℱ x ≤
C.card`. -/
theorem IsInternalEmpL1Cover.internalEmpL1CoveringNumber_le_card {η : ℝ} {n : ℕ}
    {ℱ : Set (α → ℝ)} {x : Fin n → α} {C : Finset (α → ℝ)} (hC : IsInternalEmpL1Cover η ℱ x C) :
    internalEmpL1CoveringNumber η ℱ x ≤ (C.card : ℕ∞) :=
  iInf₂_le C hC

/-- The strict empirical $L_1$ covering number is bounded above by the internal empirical $L_1$
covering number. -/
theorem empLpCoveringNumber_one_le_internalEmpL1CoveringNumber (η : ℝ) {n : ℕ}
    (ℱ : Set (α → ℝ)) (x : Fin n → α) :
    empLpCoveringNumber 1 η ℱ x ≤ internalEmpL1CoveringNumber η ℱ x :=
  le_iInf₂ fun _ hC ↦ hC.toIsEmpLpCover.empLpCoveringNumber_le_card

/-- Internal empirical $L_1$ covering number of the empty class is $0$. -/
@[simp, grind =] theorem internalEmpL1CoveringNumber_empty (η : ℝ) {n : ℕ} (x : Fin n → α) :
    internalEmpL1CoveringNumber η (∅ : Set (α → ℝ)) x = 0 := by
  rw [← le_zero_iff]
  exact iInf₂_le (∅ : Finset (α → ℝ)) ⟨fun _ h ↦ False.elim (Finset.notMem_empty _ h),
    fun _ hf ↦ False.elim hf⟩

/-- Internal empirical $L_1$ $\eta$-separated finite subset $P \subseteq \mathcal{F}$. -/
@[expose] def IsEmpL1Separated (η : ℝ) {n : ℕ} (ℱ : Set (α → ℝ)) (x : Fin n → α)
    (P : Finset (α → ℝ)) : Prop :=
  (∀ f ∈ P, f ∈ ℱ) ∧ ∀ f ∈ P, ∀ g ∈ P, f ≠ g → η ≤ empLpDist 1 x f g

/-- Definitional expansion of `IsEmpL1Separated`. -/
lemma isEmpL1Separated_def (η : ℝ) {n : ℕ} (ℱ : Set (α → ℝ)) (x : Fin n → α)
    (P : Finset (α → ℝ)) :
    IsEmpL1Separated η ℱ x P =
      ((∀ f ∈ P, f ∈ ℱ) ∧ ∀ f ∈ P, ∀ g ∈ P, f ≠ g → η ≤ empLpDist 1 x f g) := rfl

/-- Characterization of `IsEmpL1Separated`. -/
theorem isEmpL1Separated_iff {η : ℝ} {n : ℕ} {ℱ : Set (α → ℝ)} {x : Fin n → α}
    {P : Finset (α → ℝ)} :
    IsEmpL1Separated η ℱ x P ↔
      (∀ f ∈ P, f ∈ ℱ) ∧ ∀ f ∈ P, ∀ g ∈ P, f ≠ g → η ≤ empLpDist 1 x f g := Iff.rfl

/-- Empirical $L_1$ $\eta$-packing number $\mathcal{M}_1(\eta, \mathcal{F}, x) \in
\mathbb{N}_\infty$. -/
@[expose] def empL1PackingNumber (η : ℝ) {n : ℕ} (ℱ : Set (α → ℝ)) (x : Fin n → α) : ℕ∞ :=
  ⨆ (P : Finset (α → ℝ)) (_ : IsEmpL1Separated η ℱ x P), (P.card : ℕ∞)

/-- Definitional expansion of `empL1PackingNumber`. -/
lemma empL1PackingNumber_def (η : ℝ) {n : ℕ} (ℱ : Set (α → ℝ)) (x : Fin n → α) :
    empL1PackingNumber η ℱ x =
      ⨆ (P : Finset (α → ℝ)) (_ : IsEmpL1Separated η ℱ x P), (P.card : ℕ∞) := rfl

/-- Any internal $\eta$-separated subset witnesses `P.card ≤ empL1PackingNumber η ℱ x`. -/
theorem IsEmpL1Separated.card_le_empL1PackingNumber {η : ℝ} {n : ℕ} {ℱ : Set (α → ℝ)}
    {x : Fin n → α} {P : Finset (α → ℝ)} (hP : IsEmpL1Separated η ℱ x P) :
    (P.card : ℕ∞) ≤ empL1PackingNumber η ℱ x :=
  le_iSup_of_le P (le_iSup (fun _ : IsEmpL1Separated η ℱ x P ↦ (P.card : ℕ∞)) hP)

/-- Packing-to-covering comparison $\mathcal{N}_1(\eta, \mathcal{F}, x) \le \mathcal{M}_1(\eta,
\mathcal{F}, x)$ for every $\eta > 0$. -/
theorem internalEmpL1CoveringNumber_le_empL1PackingNumber {η : ℝ} (hη : 0 < η) {n : ℕ}
    (ℱ : Set (α → ℝ)) (x : Fin n → α) :
    internalEmpL1CoveringNumber η ℱ x ≤ empL1PackingNumber η ℱ x := by
  classical
  by_cases hTop : empL1PackingNumber η ℱ x = ⊤
  · rw [hTop]
    exact le_top
  lift empL1PackingNumber η ℱ x to ℕ using hTop with M₀ hM₀
  by_cases hM0 : M₀ = 0
  · subst hM0
    have hEmpty : ℱ = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro f hf
      have hSing : IsEmpL1Separated η ℱ x {f} := ⟨fun g hg ↦ by
        rw [Finset.mem_singleton.mp hg]; exact hf, fun g₁ hg₁ g₂ hg₂ hne ↦ by
        exfalso; exact hne ((Finset.mem_singleton.mp hg₁).trans (Finset.mem_singleton.mp hg₂).symm)⟩
      have hLe := hSing.card_le_empL1PackingNumber
      rw [Finset.card_singleton, ← hM₀] at hLe
      exact absurd hLe (by decide)
    rw [hEmpty, internalEmpL1CoveringNumber_empty]
    exact bot_le
  have hLt : ((M₀ - 1 : ℕ) : ℕ∞) < empL1PackingNumber η ℱ x := by
    rw [← hM₀, Nat.cast_lt]
    omega
  rw [empL1PackingNumber_def, lt_iSup_iff] at hLt
  rcases hLt with ⟨P₀, hP₀Gt⟩
  rw [lt_iSup_iff] at hP₀Gt
  rcases hP₀Gt with ⟨hP₀Sep, hP₀Gt⟩
  have hP₀Le : (P₀.card : ℕ∞) ≤ (M₀ : ℕ∞) := hM₀ ▸ hP₀Sep.card_le_empL1PackingNumber
  have hP₀Card : P₀.card = M₀ := by
    rw [Nat.cast_lt] at hP₀Gt
    rw [Nat.cast_le] at hP₀Le
    omega
  have hCov : IsInternalEmpL1Cover η ℱ x P₀ := by
    refine ⟨hP₀Sep.left, fun f hf ↦ ?_⟩
    by_cases hfP₀ : f ∈ P₀
    · exact ⟨f, hfP₀, by simpa only [empLpDist_self (by norm_num : (0 : ℝ) < 1)] using hη⟩
    · by_contra hNo
      push Not at hNo
      have hInsSep : IsEmpL1Separated η ℱ x (insert f P₀) := by
        refine ⟨fun g hg ↦ ?_, fun g₁ hg₁ g₂ hg₂ hne ↦ ?_⟩
        · rcases Finset.mem_insert.mp hg with rfl | hgP₀
          · exact hf
          · exact hP₀Sep.left g hgP₀
        · rcases Finset.mem_insert.mp hg₁ with rfl | hg₁P₀ <;>
            rcases Finset.mem_insert.mp hg₂ with rfl | hg₂P₀
          · exact absurd rfl hne
          · exact hNo g₂ hg₂P₀
          · rw [empLpDist_comm]
            exact hNo g₁ hg₁P₀
          · exact hP₀Sep.right g₁ hg₁P₀ g₂ hg₂P₀ hne
      have hCardIns : (insert f P₀).card = M₀ + 1 := by
        rw [Finset.card_insert_of_notMem hfP₀, hP₀Card]
      have hLe := hInsSep.card_le_empL1PackingNumber
      rw [hCardIns, ← hM₀, Nat.cast_le] at hLe
      omega
  calc
    internalEmpL1CoveringNumber η ℱ x ≤ (P₀.card : ℕ∞) := hCov.internalEmpL1CoveringNumber_le_card
    _ = (M₀ : ℕ∞) := by rw [hP₀Card]

private lemma subsample_single_pair_prob_le {α : Type*} {n r' : ℕ} (hnNe0 : n ≠ 0)
    (hrPos : 0 < r') (x : Fin n → α) {P : Finset (α → ℝ)} {η γ : ℝ}
    (hM : 2 ≤ P.card) (hΔ : 0 ≤ η - 2 * γ)
    (hbdd : ∀ f ∈ P, ∀ a, f a ∈ Set.Icc (0 : ℝ) 1)
    (hsep : ∀ f ∈ P, ∀ g ∈ P, f ≠ g → η ≤ empLpDist 1 x f g)
    (hrGeLog : 4 * Real.log (P.card : ℝ) ≤ (r' : ℝ) * (η - 2 * γ) ^ 2)
    {f g : α → ℝ} (hf : f ∈ P) (hg : g ∈ P) (hne : f ≠ g) :
    (Measure.pi (fun _ : Fin r' ↦ (((n : ℝ≥0∞)⁻¹) • Measure.count : Measure (Fin n)))).real
      {z : Fin r' → Fin n | empLpDist 1 (x ∘ z) f g < (η + 2 * γ) / 2} ≤
        (P.card : ℝ) ^ (-2 : ℤ) := by
  let Δ : ℝ := η - 2 * γ
  let η' : ℝ := (η + 2 * γ) / 2
  have hrNe0 : r' ≠ 0 := hrPos.ne'
  let μn : Measure (Fin n) := ((n : ℝ≥0∞)⁻¹) • Measure.count
  have : IsProbabilityMeasure μn := ⟨by
    simp [μn, Measure.count_univ, ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hnNe0)
      (ENNReal.natCast_ne_top n)]⟩
  let μProd : Measure (Fin r' → Fin n) := Measure.pi fun _ : Fin r' ↦ μn
  let hfgFun : Fin n → ℝ := fun i ↦ |f (x i) - g (x i)|
  let Z : Fin r' → (Fin r' → Fin n) → ℝ := fun t z ↦ hfgFun (z t)
  have hfgMeas : Measurable hfgFun := Measurable.of_discrete
  have hIndep : iIndepFun Z μProd := iIndepFun_pi fun _ ↦ hfgMeas.aemeasurable
  have hMeasZ : ∀ t : Fin r', AEMeasurable (Z t) μProd := fun t ↦
    (hfgMeas.comp (measurable_pi_apply t)).aemeasurable
  have hMemZ : ∀ t : Fin r', ∀ᵐ z ∂μProd, Z t z ∈ Set.Icc (0 : ℝ) 1 := fun t ↦ ae_of_all _ fun z ↦
    ⟨abs_nonneg _, abs_sub_le_iff.mpr ⟨by linarith [(hbdd f hf (x (z t))).right,
      (hbdd g hg (x (z t))).left], by linarith [(hbdd g hg (x (z t))).right,
      (hbdd f hf (x (z t))).left]⟩⟩
  have hExpZ : ∀ t : Fin r', ∫ z', Z t z' ∂μProd = empLpDist 1 x f g := fun t ↦ by
    have hMap := (measurePreserving_eval (fun _ : Fin r' ↦ μn) t).map_eq
    have hIntMap : ∫ z', Z t z' ∂μProd = ∫ i, hfgFun i ∂(Measure.map (Function.eval t) μProd) :=
      (integral_map (μ := μProd) (φ := Function.eval t) (f := hfgFun)
        (measurable_pi_apply t).aemeasurable hfgMeas.aestronglyMeasurable).symm
    rw [hIntMap, hMap, integral_fintype (μ := μn) Integrable.of_finite, empLpDist_of_ne_zero hnNe0]
    simp only [Real.rpow_one, inv_one]
    have hWt : ∀ i : Fin n, μn.real {i} = (n : ℝ)⁻¹ := fun i ↦ by
      rw [Measure.real_def, show μn {i} = (n : ℝ≥0∞)⁻¹ by simp [μn],
        ENNReal.toReal_inv, ENNReal.toReal_natCast]
    rw [Finset.sum_congr rfl fun i _ ↦ by rw [hWt i, smul_eq_mul], ← Finset.mul_sum]
  have hSubEvent : {z : Fin r' → Fin n | empLpDist 1 (x ∘ z) f g < η'} ⊆
      {z : Fin r' → Fin n | (r' : ℝ)⁻¹ * ∑ t : Fin r', (Z t z - ∫ z', Z t z' ∂μProd) ≤
        -(Δ / 2)} := by
    intro z hz
    change empLpDist 1 (x ∘ z) f g < η' at hz
    change (r' : ℝ)⁻¹ * ∑ t : Fin r', (Z t z - ∫ z', Z t z' ∂μProd) ≤ -(Δ / 2)
    rw [empLpDist_of_ne_zero hrNe0] at hz
    simp only [Real.rpow_one, inv_one, Function.comp_apply] at hz
    have hrNeReal : (r' : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hrNe0
    have hAvgEq : (r' : ℝ)⁻¹ * ∑ t : Fin r', (Z t z - ∫ z', Z t z' ∂μProd) =
        (r' : ℝ)⁻¹ * ∑ t : Fin r', |f (x (z t)) - g (x (z t))| - empLpDist 1 x f g := by
      simp only [hExpZ, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
        mul_sub]
      rw [← mul_assoc, inv_mul_cancel₀ hrNeReal, one_mul]
    have hExpGe : η ≤ empLpDist 1 x f g := hsep f hf g hg hne
    have hη'Eq : η' = η - Δ / 2 := by dsimp [η', Δ]; ring
    linarith
  have hHoeff := hoeffding_empiricalMean_le_neg_le (t := Δ / 2) hIndep hMeasZ hMemZ
    (by norm_num : (0 : ℝ) ≤ 1) (by dsimp [Δ]; linarith)
  have hMono := measureReal_mono (μ := μProd) hSubEvent (measure_ne_top μProd _)
  have hMRealGe2 : (2 : ℝ) ≤ (P.card : ℝ) := by exact_mod_cast hM
  have hMPos : (0 : ℝ) < (P.card : ℝ) := by linarith
  have hExpBound : Real.exp (-2 * (r' : ℝ) * (Δ / 2) ^ 2 / (1 - 0) ^ 2) ≤
      (P.card : ℝ) ^ (-2 : ℤ) := by
    have hArgLe : -2 * (r' : ℝ) * (Δ / 2) ^ 2 / (1 - 0) ^ 2 ≤
        Real.log (P.card : ℝ) * ((-2 : ℤ) : ℝ) := by
      rw [show -2 * (r' : ℝ) * (Δ / 2) ^ 2 / (1 - 0) ^ 2 = -((r' : ℝ) * Δ ^ 2) / 2 by ring]
      norm_num
      dsimp only [Δ] at hrGeLog ⊢
      linarith
    calc
      Real.exp (-2 * (r' : ℝ) * (Δ / 2) ^ 2 / (1 - 0) ^ 2) ≤
          Real.exp (Real.log (P.card : ℝ) * ((-2 : ℤ) : ℝ)) := Real.exp_le_exp.mpr hArgLe
      _ = (P.card : ℝ) ^ (-2 : ℤ) := by rw [← Real.rpow_def_of_pos hMPos, Real.rpow_intCast]
  exact (hMono.trans hHoeff).trans hExpBound

private lemma subsample_exists_of_ge {α : Type*} {n r' : ℕ} (hnNe0 : n ≠ 0) (hrPos : 0 < r')
    (x : Fin n → α) {P : Finset (α → ℝ)} {η γ : ℝ} (hM : 2 ≤ P.card) (hΔ : 0 ≤ η - 2 * γ)
    (hbdd : ∀ f ∈ P, ∀ a, f a ∈ Set.Icc (0 : ℝ) 1)
    (hsep : ∀ f ∈ P, ∀ g ∈ P, f ≠ g → η ≤ empLpDist 1 x f g)
    (hrGeLog : 4 * Real.log (P.card : ℝ) ≤ (r' : ℝ) * (η - 2 * γ) ^ 2) :
    ∃ z : Fin r' → Fin n, ∀ f ∈ P, ∀ g ∈ P, f ≠ g → (η + 2 * γ) / 2 ≤ empLpDist 1 (x ∘ z) f g := by
  classical
  let η' : ℝ := (η + 2 * γ) / 2
  let μn : Measure (Fin n) := ((n : ℝ≥0∞)⁻¹) • Measure.count
  have : IsProbabilityMeasure μn := ⟨by
    simp [μn, Measure.count_univ, ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hnNe0)
      (ENNReal.natCast_ne_top n)]⟩
  let μProd : Measure (Fin r' → Fin n) := Measure.pi fun _ : Fin r' ↦ μn
  have hSinglePair : ∀ q ∈ P.offDiag,
      μProd.real {z : Fin r' → Fin n | empLpDist 1 (x ∘ z) q.fst q.snd < η'} ≤
        (P.card : ℝ) ^ (-2 : ℤ) := by
    intro q hq
    exact subsample_single_pair_prob_le hnNe0 hrPos x hM hΔ hbdd hsep hrGeLog
      (Finset.mem_offDiag.mp hq).left (Finset.mem_offDiag.mp hq).right.left
      (Finset.mem_offDiag.mp hq).right.right
  let badSet : Set (Fin r' → Fin n) :=
    ⋃ q ∈ P.offDiag, {z : Fin r' → Fin n | empLpDist 1 (x ∘ z) q.fst q.snd < η'}
  have hBadLtOne : μProd.real badSet < 1 := by
    have hUnionLe := measureReal_biUnion_finset_le (μ := μProd) P.offDiag
      (fun q ↦ {z : Fin r' → Fin n | empLpDist 1 (x ∘ z) q.fst q.snd < η'})
    have hSumLe : ∑ q ∈ P.offDiag, μProd.real {z | empLpDist 1 (x ∘ z) q.fst q.snd < η'} ≤
        (P.offDiag.card : ℝ) * (P.card : ℝ) ^ (-2 : ℤ) := by
      refine (Finset.sum_le_sum hSinglePair).trans_eq ?_
      rw [Finset.sum_const, nsmul_eq_mul]
    have hOffLt : (P.offDiag.card : ℝ) * (P.card : ℝ) ^ (-2 : ℤ) < 1 := by
      have hNatLt : P.offDiag.card < P.card ^ 2 := by
        rw [Finset.offDiag_card, sq]
        exact Nat.sub_lt (Nat.mul_pos (by omega) (by omega)) (by omega)
      have hRealLt : (P.offDiag.card : ℝ) < (P.card : ℝ) ^ 2 := by exact_mod_cast hNatLt
      have hSqPos : (0 : ℝ) < (P.card : ℝ) ^ 2 :=
        sq_pos_of_pos (by exact_mod_cast (by omega : 0 < P.card))
      rw [zpow_neg, show ((P.card : ℝ) ^ (2 : ℤ)) = (P.card : ℝ) ^ 2 by norm_cast,
        ← div_eq_mul_inv, div_lt_one hSqPos]
      exact hRealLt
    exact hUnionLe.trans_lt (hSumLe.trans_lt hOffLt)
  have hCompNe : (badSetᶜ).Nonempty := by
    by_contra hEmpty
    rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hEmpty
    rw [hEmpty, probReal_univ] at hBadLtOne
    exact lt_irrefl 1 hBadLtOne
  rcases hCompNe with ⟨z, hz⟩
  refine ⟨z, fun f hf g hg hne ↦ ?_⟩
  by_contra hLt
  push Not at hLt
  have hmem : z ∈ {z' : Fin r' → Fin n | empLpDist 1 (x ∘ z') (f, g).fst (f, g).snd < η'} :=
    hLt
  exact hz (Set.mem_biUnion (x := (f, g)) (Finset.mem_offDiag.mpr ⟨hf, hg, hne⟩) hmem)

/-- **Hoeffding coordinate subsampling for empirical $L_1$ separation**: any finite
$\eta$-separated subset $P \subseteq [0, 1]^\alpha$ of cardinality $M \ge 2$ on sample $x :
\mathrm{Fin}\,n \to \alpha$ admits a coordinate subsample $z : \mathrm{Fin}\,r \to
\mathrm{Fin}\,n$ of length $r = \lceil 4 \ln M / (\eta - 2\gamma)^2 \rceil_+$ on which $P$
remains $((\eta + 2\gamma) / 2)$-separated in $d_{1, x \circ z}$. -/
theorem exists_subsample_empL1Separated {n : ℕ} (hn : 1 ≤ n) (x : Fin n → α)
    {P : Finset (α → ℝ)} {η γ : ℝ} (hM : 2 ≤ P.card) (_hη0 : 0 < η) (hη1 : η ≤ 1)
    (hγ0 : 0 < γ) (hγlt : γ < η / 2) (hbdd : ∀ f ∈ P, ∀ a, f a ∈ Set.Icc (0 : ℝ) 1)
    (hsep : ∀ f ∈ P, ∀ g ∈ P, f ≠ g → η ≤ empLpDist 1 x f g) :
    let Δ : ℝ := η - 2 * γ
    let η' : ℝ := (η + 2 * γ) / 2
    let r : ℕ := Nat.ceil (4 * Real.log (P.card : ℝ) / Δ ^ 2)
    ∃ z : Fin r → Fin n, ∀ f ∈ P, ∀ g ∈ P, f ≠ g → η' ≤ empLpDist 1 (x ∘ z) f g := by
  intro Δ η' r
  have hΔPos : 0 < Δ := by dsimp [Δ]; linarith
  have hMRealGe2 : (2 : ℝ) ≤ (P.card : ℝ) := by exact_mod_cast hM
  have hLogPos : 0 < Real.log (P.card : ℝ) := Real.log_pos (by linarith)
  exact subsample_exists_of_ge (by omega) (Nat.ceil_pos.mpr (by positivity)) x hM hΔPos.le hbdd hsep
    ((div_le_iff₀ (by positivity)).mp (Nat.le_ceil _))

private lemma two_div_three_lt_log_two : (2 : ℝ) / 3 < Real.log 2 := by
  have hExp1 : Real.exp 1 < 2.8 := Real.exp_one_lt_d9.trans (by norm_num)
  have hPow3 : (Real.exp ((2 : ℝ) / 3)) ^ 3 < 2 ^ 3 := by
    rw [← Real.exp_nat_mul, show ((3 : ℕ) : ℝ) * ((2 : ℝ) / 3) = ((2 : ℕ) : ℝ) * 1 by norm_num,
      Real.exp_nat_mul]
    nlinarith [Real.exp_pos 1]
  have hExpFrac : Real.exp ((2 : ℝ) / 3) < 2 := by
    by_contra hGe
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) (le_of_not_gt hGe) 3
    linarith
  exact (Real.lt_log_iff_exp_lt (by norm_num)).mpr hExpFrac

/-- **Bartlett–Long–ABCH sample-size-independent empirical $L_1$ packing bound**: for every
$\mathcal{F} \subseteq [0, 1]^\alpha$, $\eta \in (0, 1]$, $\gamma \in (0, \eta / 2)$ with
$\mathrm{fat}_\gamma(\mathcal{F}) \le d$, and $x : \mathrm{Fin}\,n \to \alpha$,
$\mathcal{M}_1(\eta, \mathcal{F}, x) \le \exp\bigl(6 d \ln^2(16 / (\eta - 2\gamma))\bigr)$. -/
theorem empL1PackingNumber_le_exp_of_fatShatteringDim {n : ℕ} {ℱ : Set (α → ℝ)} {η γ : ℝ} {d : ℕ}
    (hη0 : 0 < η) (hη1 : η ≤ 1) (hγ0 : 0 < γ) (hγlt : γ < η / 2)
    (hbdd : ∀ f ∈ ℱ, ∀ a, f a ∈ Set.Icc (0 : ℝ) 1)
    (hdim : fatShatteringDim γ ℱ ≤ (d : ℕ∞)) (x : Fin n → α) :
    (empL1PackingNumber η ℱ x : ℝ≥0∞) ≤
      ENNReal.ofReal (Real.exp (6 * (d : ℝ) * (Real.log (16 / (η - 2 * γ))) ^ 2)) := by
  classical
  let Δ : ℝ := η - 2 * γ
  have hΔPos : 0 < Δ := by dsimp [Δ]; linarith
  have hΔLt : Δ < 1 := by dsimp [Δ]; linarith
  let Bcov : ℝ := Real.exp (6 * (d : ℝ) * (Real.log (16 / Δ)) ^ 2)
  have hBcovGe1 : 1 ≤ Bcov := Real.one_le_exp (by positivity)
  have hNatLe : ∀ P : Finset (α → ℝ), IsEmpL1Separated η ℱ x P → (P.card : ℝ) ≤ Bcov := by
    intro P hPSep
    by_cases hPLe1 : P.card ≤ 1
    · exact (by exact_mod_cast hPLe1 : (P.card : ℝ) ≤ 1).trans hBcovGe1
    have hPGe2 : 2 ≤ P.card := by omega
    by_cases hn0 : n = 0
    · subst hn0
      exfalso
      rcases Finset.one_lt_card.mp (by omega : 1 < P.card) with ⟨f, hf, g, hg, hne⟩
      have hDist := hPSep.right f hf g hg hne
      rw [empLpDist_zero_sample] at hDist
      linarith
    have hn1 : 1 ≤ n := by omega
    let η' : ℝ := (η + 2 * γ) / 2
    let r : ℕ := Nat.ceil (4 * Real.log (P.card : ℝ) / Δ ^ 2)
    rcases exists_subsample_empL1Separated hn1 x hPGe2 hη0 hη1 hγ0 hγlt
      (fun f hf ↦ hbdd f (hPSep.left f hf)) hPSep.right with ⟨z, hzSep⟩
    have hMRealGe2 : (2 : ℝ) ≤ (P.card : ℝ) := by exact_mod_cast hPGe2
    have hLogPos : 0 < Real.log (P.card : ℝ) := Real.log_pos (by linarith)
    have hrPos : 0 < r := Nat.ceil_pos.mpr (by positivity)
    have instNE : Nonempty (Fin r) := Fin.pos_iff_nonempty.mp hrPos
    let restr : (α → ℝ) → (Fin r → ℝ) := fun f t ↦ f (x (z t))
    have hRestrInj : (P : Set (α → ℝ)).InjOn restr := fun f hf g hg hEq ↦ by
      by_contra hne
      have hDist := hzSep f hf g hg hne
      have hη'Pos : 0 < η' := by dsimp [η']; linarith
      have hZero : empLpDist 1 (x ∘ z) f g = 0 := by
        rw [empLpDist_of_ne_zero hrPos.ne']
        simp only [Function.comp_apply, Real.rpow_one, inv_one]
        have hTerm0 : ∀ t : Fin r, |f (x (z t)) - g (x (z t))| = 0 := fun t ↦ by
          have ht := congrFun hEq t; dsimp only [restr] at ht; rw [ht, sub_self, abs_zero]
        simp [hTerm0]
      linarith
    let F : Finset (Fin r → ℝ) := P.image restr
    have hFCard : F.card = P.card := Finset.card_image_of_injOn hRestrInj
    have hFBdd : ∀ f ∈ F, ∀ t : Fin r, f t ∈ Set.Icc (0 : ℝ) 1 := by
      rintro f hf t; rcases Finset.mem_image.mp hf with ⟨g, hg, rfl⟩
      exact hbdd g (hPSep.left g hg) (x (z t))
    have hFSep : ∀ f ∈ F, ∀ g ∈ F, f ≠ g →
        η' ≤ (Fintype.card (Fin r) : ℝ)⁻¹ * ∑ t : Fin r, |f t - g t| := by
      rintro f hf g hg hne
      rcases Finset.mem_image.mp hf with ⟨f₀, hf₀, rfl⟩
      rcases Finset.mem_image.mp hg with ⟨g₀, hg₀, rfl⟩
      have hDist := hzSep f₀ hf₀ g₀ hg₀ (fun h ↦ hne (congrArg restr h))
      rw [empLpDist_of_ne_zero hrPos.ne'] at hDist
      simpa only [Fintype.card_fin, Function.comp_apply, Real.rpow_one, inv_one] using hDist
    have hFDim : fatShatteringDim γ (F : Set (Fin r → ℝ)) ≤ (d : ℕ∞) := by
      refine (fatShatteringDim_le_iff.mpr fun A hA ↦ ?_).trans hdim
      rcases hA with ⟨rA, hrA⟩
      have hInjMap : (A : Set (Fin r)).InjOn (fun t ↦ x (z t)) := fun t₁ ht₁ t₂ ht₂ hEq ↦ by
        by_contra hNe
        have hAux : ∀ b₁ b₂ : A, b₁ ≠ b₂ → x (z b₁.val) = x (z b₂.val) → rA b₁ ≤ rA b₂ → False :=
          fun b₁ b₂ hbNe hbEq hrle ↦ by
            rcases hrA (fun a ↦ if a = b₁ then -1 else 1) with ⟨f, hfF, hfa⟩
            rcases Finset.mem_image.mp (Finset.mem_coe.mp hfF) with ⟨g, _, rfl⟩
            have h1 := hfa b₁; have h2 := hfa b₂
            simp only [↓reduceIte, hbNe.symm, Units.val_neg, Units.val_one, Int.cast_neg,
              Int.cast_one, neg_mul, one_mul, restr] at h1 h2
            rw [hbEq] at h1; linarith
        have haNe : (⟨t₁, ht₁⟩ : A) ≠ ⟨t₂, ht₂⟩ := fun h ↦ hNe (congrArg Subtype.val h)
        rcases le_total (rA ⟨t₁, ht₁⟩) (rA ⟨t₂, ht₂⟩) with hrle | hrle
        · exact hAux ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩ haNe hEq hrle
        · exact hAux ⟨t₂, ht₂⟩ ⟨t₁, ht₁⟩ haNe.symm hEq.symm hrle
      let S : Finset α := A.image (fun t ↦ x (z t))
      have hPre : ∀ a : S, ∃ t : A, x (z t.val) = a.val := fun a ↦ by
        rcases Finset.mem_image.mp (show a.val ∈ S from a.property) with ⟨t, htA, hta⟩
        exact ⟨⟨t, htA⟩, hta⟩
      let tOf : S → A := fun a ↦ (hPre a).choose
      have htOf : ∀ a : S, x (z (tOf a).val) = a.val := fun a ↦ (hPre a).choose_spec
      have hSShat : FatShatters ℱ γ S := by
        refine ⟨fun a ↦ rA (tOf a), fun yS ↦ ?_⟩
        rcases hrA (fun t ↦ yS ⟨x (z t.val),
            Finset.mem_image_of_mem (fun s ↦ x (z s)) t.property⟩) with ⟨f, hfF, hfa⟩
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hfF) with ⟨g, hgP, rfl⟩
        refine ⟨g, hPSep.left g hgP, fun a ↦ ?_⟩
        have hSub : (⟨x (z (tOf a).val),
            Finset.mem_image_of_mem (fun s ↦ x (z s)) (tOf a).property⟩ : S) = a :=
          Subtype.ext (htOf a)
        have hLine := hfa (tOf a)
        dsimp only [restr] at hLine; rw [hSub, htOf a] at hLine; exact hLine
      rw [← Finset.card_image_of_injOn hInjMap]
      exact le_fatShatteringDim_of_fatShatters hSShat
    have hη'0 : 0 < η' := by dsimp [η']; linarith
    have hη'1 : η' ≤ 1 := by dsimp [η']; linarith
    have hγlt' : γ < η' / 2 := by dsimp [η']; linarith
    have hδ'Eq : η' - 2 * γ = Δ / 2 := by dsimp [η', Δ]; ring
    let K : ℕ := Nat.ceil (2 / (Δ / 2))
    have hPowLower := rpow_le_card_gridShatterFamily (by omega : 1 ≤ F.card) hη'0 hη'1 hγ0 hγlt'
      hFBdd hFSep
    rw [hFCard, hδ'Eq] at hPowLower
    have hCountUpper := card_gridShatterFamily_le (G := uniformGrid K) hFDim
    rw [Fintype.card_fin, card_uniformGrid] at hCountUpper
    have hChain := hPowLower.trans (by exact_mod_cast hCountUpper :
      ((gridShatterFamily F (uniformGrid K) γ).card : ℝ) ≤
        ∑ j ∈ Finset.range (d + 1), (r.choose j : ℝ) * (K : ℝ) ^ j)
    rw [show 8 / (Δ / 2) = 16 / Δ by field_simp; ring] at hChain
    let L : ℝ := Real.log (16 / Δ)
    have h16Gt : (16 : ℝ) < 16 / Δ := (lt_div_iff₀ hΔPos).mpr (by linarith)
    have hLGt2 : 2 < L := by
      have hExp2 : Real.exp 2 < 16 := by
        rw [show Real.exp (2 : ℝ) = (Real.exp 1) ^ 2 by rw [← Real.exp_nat_mul]; norm_num]
        have h1 : Real.exp 1 < 2.8 := Real.exp_one_lt_d9.trans (by norm_num)
        nlinarith [h1, Real.exp_pos 1]
      exact (Real.lt_log_iff_exp_lt (by positivity)).mpr (hExp2.trans h16Gt)
    by_cases hd0 : d = 0
    · subst hd0
      exfalso
      simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, Nat.choose_zero_right,
        Nat.cast_one, pow_zero, mul_one] at hChain
      have : 0 < Real.logb 2 (16 / Δ) := Real.logb_pos (by norm_num) (by linarith)
      have hGt1 : 1 < (P.card : ℝ) ^ (2 / Real.logb 2 (16 / Δ)) :=
        Real.one_lt_rpow (by linarith) (by positivity)
      linarith
    have hdPos : 1 ≤ d := by omega
    by_cases hrLeD : r ≤ d
    · have hLnLe : Real.log (P.card : ℝ) ≤ (d : ℝ) := by
        have hDivLe : Real.log (P.card : ℝ) ≤ 4 * Real.log (P.card : ℝ) / Δ ^ 2 := by
          have hΔSqLt4 : Δ ^ 2 ≤ 4 := by nlinarith
          rw [le_div_iff₀ (by positivity)]
          nlinarith [hΔSqLt4, hLogPos]
        exact (hDivLe.trans (Nat.le_ceil _)).trans (by exact_mod_cast hrLeD)
      have hExpArg : (d : ℝ) ≤ 6 * (d : ℝ) * L ^ 2 := by
        have hL2 : (4 : ℝ) ≤ L ^ 2 := by nlinarith
        nlinarith [hL2, Nat.cast_nonneg (α := ℝ) d]
      exact (Real.exp_log (by positivity)).symm.trans_le (Real.exp_le_exp.mpr (hLnLe.trans hExpArg))
    · have hrGtD : d < r := lt_of_not_ge hrLeD
      have hKGe1 : 1 ≤ (K : ℝ) := by exact_mod_cast Nat.ceil_pos.mpr (by positivity)
      have hBinomCollapse : ∑ j ∈ Finset.range (d + 1), (r.choose j : ℝ) * (K : ℝ) ^ j ≤
          (K : ℝ) ^ d * ∑ j ∈ Finset.range (d + 1), (r.choose j : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j hj ↦ ?_
        rw [mul_comm ((K : ℝ) ^ d)]
        have hjLe : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hKGe1 hjLe) (Nat.cast_nonneg _)
      have hSauer := sum_choose_le_exp_mul_div_pow hdPos hrGtD.le
      have hrUpper : (r : ℝ) < 6 * Real.log (P.card : ℝ) / Δ ^ 2 := by
        have hLn2 := two_div_three_lt_log_two.trans_le (Real.log_le_log (by norm_num) hMRealGe2)
        have hDen : Δ ^ 2 < 1 := by nlinarith
        have h4LnGt2 : 2 < 4 * Real.log (P.card : ℝ) / Δ ^ 2 :=
          (lt_div_iff₀ (by positivity)).mpr (by nlinarith [hDen, hLn2])
        have hrCeil : (r : ℝ) < 4 * Real.log (P.card : ℝ) / Δ ^ 2 + 1 :=
          Nat.ceil_lt_add_one (by positivity)
        linarith [show 4 * Real.log (P.card : ℝ) / Δ ^ 2 +
          (4 * Real.log (P.card : ℝ) / Δ ^ 2) / 2 = 6 * Real.log (P.card : ℝ) / Δ ^ 2 by ring]
      have hKUpper : (K : ℝ) ≤ 5 / Δ := by
        have hCeilLt : (K : ℝ) < 4 / Δ + 1 := by
          have hCeil : (K : ℝ) < 2 / (Δ / 2) + 1 :=
            Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 / (Δ / 2))
          have hEq : 2 / (Δ / 2) = 4 / Δ := by field_simp; ring
          linarith
        have h1Le : (1 : ℝ) ≤ 1 / Δ := (le_div_iff₀ hΔPos).mpr (by linarith)
        linarith [show 4 / Δ + 1 / Δ = 5 / Δ by ring]
      let u : ℝ := Real.log (P.card : ℝ) / (d : ℝ)
      have huPos : 0 < u := by positivity
      have hMainPow : (P.card : ℝ) ^ (2 / Real.logb 2 (16 / Δ)) ≤ (90 / Δ ^ 3 * u) ^ d := by
        have hProd : Real.exp 1 * (r : ℝ) * (K : ℝ) ≤
            3 * (6 * Real.log (P.card : ℝ) / Δ ^ 2) * (5 / Δ) :=
          mul_le_mul (mul_le_mul (Real.exp_one_lt_d9.trans (by norm_num)).le hrUpper.le
            (by positivity) (by positivity)) hKUpper (by positivity) (by positivity)
        have hBaseLe : Real.exp 1 * (r : ℝ) * (K : ℝ) / (d : ℝ) ≤ 90 / Δ ^ 3 * u := by
          refine (div_le_div_of_nonneg_right hProd (by positivity)).trans_eq ?_
          dsimp only [u]; field_simp; norm_num
        have hPowMul : (K : ℝ) ^ d * (Real.exp 1 * (r : ℝ) / (d : ℝ)) ^ d =
            (Real.exp 1 * (r : ℝ) * (K : ℝ) / (d : ℝ)) ^ d := by rw [← mul_pow]; congr 1; ring
        exact hChain.trans (hBinomCollapse.trans ((mul_le_mul_of_nonneg_left hSauer
          (by positivity)).trans (hPowMul.le.trans (pow_le_pow_left₀ (by positivity) hBaseLe d))))
      have hLogMain : (2 * Real.log 2 / L) * u ≤ 3 * L + Real.log u := by
        have hLogStep := Real.log_le_log (by positivity) hMainPow
        have hLogb : Real.logb 2 (16 / Δ) = Real.log (16 / Δ) / Real.log 2 := rfl
        rw [Real.log_rpow (by positivity), Real.log_pow, hLogb] at hLogStep
        have hDivD := div_le_div_of_nonneg_right hLogStep (by positivity : 0 ≤ (d : ℝ))
        have hdNe : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hLhsEq : (2 / (L / Real.log 2) * Real.log (P.card : ℝ)) / (d : ℝ) =
            (2 * Real.log 2 / L) * u := by dsimp only [L, u]; field_simp
        have hRhsEq : ((d : ℝ) * Real.log (90 / Δ ^ 3 * u)) / (d : ℝ) =
            Real.log (90 / Δ ^ 3 * u) := by field_simp
        rw [hLhsEq, hRhsEq, Real.log_mul (by positivity) (by positivity)] at hDivD
        have h90 : Real.log (90 / Δ ^ 3) ≤ 3 * L := by
          have hLe : 90 / Δ ^ 3 ≤ (16 / Δ) ^ 3 := by
            rw [div_pow]; exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
          simpa only [Real.log_pow, Nat.cast_ofNat] using Real.log_le_log (by positivity) hLe
        linarith
      have hLogU : Real.log u ≤ (Real.log 2 / L) * u + L := by
        let a : ℝ := L / Real.log 2
        have haPos : 0 < a := div_pos (by linarith) (two_div_three_lt_log_two.trans' (by norm_num))
        have hLogDiv := Real.log_le_sub_one_of_pos (div_pos huPos haPos)
        rw [Real.log_div huPos.ne' haPos.ne'] at hLogDiv
        have hLogALe : Real.log a ≤ L := by
          have hLogLTan : Real.log L ≤ L - 1 := Real.log_le_sub_one_of_pos (by linarith)
          have hNegLog2 : -Real.log (Real.log 2) ≤ 1 := by
            have hExpNeg1 : Real.exp (-1 : ℝ) < 2 / 3 := by
              rw [Real.exp_neg]
              linarith [inv_strictAnti₀ (by norm_num)
                (Real.exp_one_gt_d9.trans' (by norm_num : (2.5 : ℝ) < _))]
            linarith [(Real.lt_log_iff_exp_lt (two_div_three_lt_log_two.trans' (by norm_num))).mpr
              (hExpNeg1.trans two_div_three_lt_log_two)]
          rw [Real.log_div (by linarith) (two_div_three_lt_log_two.trans' (by norm_num)).ne']
          linarith
        have hDivEq : u / a = (Real.log 2 / L) * u := by dsimp only [a]; field_simp
        linarith
      have huBound : u ≤ 6 * L ^ 2 := by
        rw [show (2 * Real.log 2 / L) * u = 2 * ((Real.log 2 / L) * u) by ring] at hLogMain
        have hStep : (Real.log 2 / L) * u ≤ 4 * L := by linarith
        have hLog2Pos : 0 < Real.log 2 := two_div_three_lt_log_two.trans' (by norm_num)
        have hULt : u ≤ (4 / Real.log 2) * L ^ 2 := by
          have hMul := mul_le_mul_of_nonneg_left hStep (by positivity : 0 ≤ L / Real.log 2)
          have hLNe : L ≠ 0 := (by linarith : 0 < L).ne'
          have hLog2Ne : Real.log 2 ≠ 0 := hLog2Pos.ne'
          have hLhs : L / Real.log 2 * ((Real.log 2 / L) * u) = u := by field_simp
          rwa [hLhs, show L / Real.log 2 * (4 * L) = 4 / Real.log 2 * L ^ 2 by ring] at hMul
        have hFourDiv : 4 / Real.log 2 < 6 :=
          (div_lt_iff₀ hLog2Pos).mpr (by linarith [two_div_three_lt_log_two])
        exact hULt.trans (mul_le_mul_of_nonneg_right hFourDiv.le (sq_nonneg L))
      have hLnBound : Real.log (P.card : ℝ) ≤ 6 * (d : ℝ) * L ^ 2 := by
        have hMul := mul_le_mul_of_nonneg_left huBound (Nat.cast_nonneg d)
        have hdNe : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        rw [show (d : ℝ) * u = Real.log (P.card : ℝ) by dsimp only [u]; field_simp] at hMul
        linarith
      exact (Real.exp_log (by positivity)).symm.trans_le (Real.exp_le_exp.mpr hLnBound)
  have hPackFloor : empL1PackingNumber η ℱ x ≤ (Nat.floor Bcov : ℕ∞) := by
    rw [empL1PackingNumber_def, iSup₂_le_iff]
    intro P hPSep
    exact Nat.cast_le.mpr (Nat.le_floor (hNatLe P hPSep))
  have hToENN : (empL1PackingNumber η ℱ x : ℝ≥0∞) ≤ ENNReal.ofReal ((Nat.floor Bcov : ℕ) : ℝ) := by
    rw [ENNReal.ofReal_natCast]; exact_mod_cast hPackFloor
  exact hToENN.trans (ENNReal.ofReal_le_ofReal (Nat.floor_le (by positivity)))

/-- **Bartlett–Long–ABCH sample-size-independent empirical $L_1$ covering bound**: for every
$\mathcal{F} \subseteq [0, 1]^\alpha$, $\eta \in (0, 1]$, $\gamma \in (0, \eta / 2)$ with
$\mathrm{fat}_\gamma(\mathcal{F}) \le d$, and $x : \mathrm{Fin}\,n \to \alpha$,
$\mathcal{N}_1(\eta, \mathcal{F}, x) \le \mathcal{M}_1(\eta, \mathcal{F}, x) \le
\exp\bigl(6 d \ln^2(16 / (\eta - 2\gamma))\bigr) < \infty$. -/
theorem internalEmpL1CoveringNumber_le_exp_of_fatShatteringDim {n : ℕ} {ℱ : Set (α → ℝ)}
    {η γ : ℝ} {d : ℕ} (hη0 : 0 < η) (hη1 : η ≤ 1) (hγ0 : 0 < γ) (hγlt : γ < η / 2)
    (hbdd : ∀ f ∈ ℱ, ∀ a, f a ∈ Set.Icc (0 : ℝ) 1)
    (hdim : fatShatteringDim γ ℱ ≤ (d : ℕ∞)) (x : Fin n → α) :
    (internalEmpL1CoveringNumber η ℱ x : ℝ≥0∞) ≤
      ENNReal.ofReal (Real.exp (6 * (d : ℝ) * (Real.log (16 / (η - 2 * γ))) ^ 2)) :=
  ((by exact_mod_cast internalEmpL1CoveringNumber_le_empL1PackingNumber hη0 ℱ x :
      (internalEmpL1CoveringNumber η ℱ x : ℝ≥0∞) ≤ (empL1PackingNumber η ℱ x : ℝ≥0∞))).trans
    (empL1PackingNumber_le_exp_of_fatShatteringDim hη0 hη1 hγ0 hγlt hbdd hdim x)

/-- Affine rescaling to arbitrary compact intervals $[a, b]$ ($W = b - a > 0$): when $\eta > W$ and
$\mathcal{F}$ is nonempty, $\mathcal{M}_1(\eta, \mathcal{F}, x) \le 1$; when $\eta \in (0, W]$ and
$\gamma \in (0, \eta / 2)$ with $\mathrm{fat}_\gamma(\mathcal{F}) \le d$,
$\mathcal{M}_1(\eta, \mathcal{F}, x) \le \exp(6 d \ln^2(16 W / (\eta - 2\gamma)))$. -/
theorem empL1PackingNumber_Icc_le_exp {n : ℕ} {ℱ : Set (α → ℝ)} {a b η γ : ℝ} {d : ℕ}
    (hab : a < b) (hη0 : 0 < η) (hηle : η ≤ b - a) (hγ0 : 0 < γ) (hγlt : γ < η / 2)
    (hbdd : ∀ f ∈ ℱ, ∀ u, f u ∈ Set.Icc a b)
    (hdim : fatShatteringDim γ ℱ ≤ (d : ℕ∞)) (x : Fin n → α) :
    (empL1PackingNumber η ℱ x : ℝ≥0∞) ≤
      ENNReal.ofReal (Real.exp (6 * (d : ℝ) * (Real.log (16 * (b - a) / (η - 2 * γ))) ^ 2)) := by
  classical
  let W : ℝ := b - a
  have hWPos : 0 < W := sub_pos.mpr hab
  let scale : (α → ℝ) → (α → ℝ) := fun f u ↦ (f u - a) / W
  let ℱ' : Set (α → ℝ) := scale '' ℱ
  have hScaleInj : Function.Injective scale := fun f g hEq ↦ by
    funext u
    have hSub := (div_left_inj₀ hWPos.ne').mp (by simpa only [scale] using congrFun hEq u)
    linarith
  have hℱ'Bdd : ∀ g ∈ ℱ', ∀ u, g u ∈ Set.Icc (0 : ℝ) 1 := by
    rintro g ⟨f, hf, rfl⟩ u
    have hfMem := hbdd f hf u
    exact ⟨div_nonneg (sub_nonneg.mpr hfMem.left) hWPos.le,
      (div_le_one hWPos).mpr (by linarith [hfMem.right])⟩
  have hℱ'Dim : fatShatteringDim (γ / W) ℱ' ≤ (d : ℕ∞) := by
    refine (fatShatteringDim_le_iff.mpr fun S hS ↦ ?_).trans hdim
    rcases hS with ⟨r', hr'⟩
    refine le_fatShatteringDim_of_fatShatters ⟨fun u ↦ a + W * r' u, fun y ↦ ?_⟩
    rcases hr' y with ⟨g, ⟨f, hf, rfl⟩, hfu⟩
    refine ⟨f, hf, fun u ↦ ?_⟩
    have hLine := hfu u
    have hEq : scale f u.val - r' u = (f u.val - (a + W * r' u)) / W := by
      dsimp only [scale]; field_simp; ring
    have hMul := mul_le_mul_of_nonneg_left (hEq ▸ hLine) hWPos.le
    have hEq2 : W * (((y u : ℤ) : ℝ) * ((f u.val - (a + W * r' u)) / W)) =
        ((y u : ℤ) : ℝ) * (f u.val - (a + W * r' u)) := by field_simp
    have hLhs : W * (γ / W) = γ := mul_div_cancel₀ _ hWPos.ne'
    change γ ≤ ((y u : ℤ) : ℝ) * (f u.val - (a + W * r' u))
    linarith [hMul, hEq2, hLhs]
  have hPackLe : empL1PackingNumber η ℱ x ≤ empL1PackingNumber (η / W) ℱ' x := by
    rw [empL1PackingNumber_def, iSup₂_le_iff]
    intro P hPSep
    let P' : Finset (α → ℝ) := P.image scale
    have hP'Sep : IsEmpL1Separated (η / W) ℱ' x P' := by
      refine ⟨?_, ?_⟩
      · rintro g hg
        rcases Finset.mem_image.mp hg with ⟨f, hf, rfl⟩
        exact ⟨f, hPSep.left f hf, rfl⟩
      · rintro g₁ hg₁ g₂ hg₂ hne
        rcases Finset.mem_image.mp hg₁ with ⟨f, hf, rfl⟩
        rcases Finset.mem_image.mp hg₂ with ⟨g, hg, rfl⟩
        have hDist := hPSep.right f hf g hg (fun h ↦ hne (congrArg scale h))
        have hScaleDist : empLpDist 1 x (scale f) (scale g) = empLpDist 1 x f g / W := by
          by_cases hn0 : n = 0
          · subst hn0; simp [empLpDist_zero_sample]
          · rw [empLpDist_of_ne_zero hn0, empLpDist_of_ne_zero hn0]
            simp only [Real.rpow_one, inv_one, scale]
            have hAbs : ∀ i : Fin n, |(f (x i) - a) / W - (g (x i) - a) / W| =
                |f (x i) - g (x i)| / W := fun i ↦ by
              rw [show (f (x i) - a) / W - (g (x i) - a) / W = (f (x i) - g (x i)) / W by ring,
                abs_div, abs_of_pos hWPos]
            simp only [hAbs, ← Finset.sum_div]
            ring
        rw [hScaleDist]
        exact div_le_div_of_nonneg_right hDist hWPos.le
    have hCardEq : P.card = P'.card := (Finset.card_image_of_injective P hScaleInj).symm
    rw [hCardEq]
    exact hP'Sep.card_le_empL1PackingNumber
  have hBound' := empL1PackingNumber_le_exp_of_fatShatteringDim (div_pos hη0 hWPos)
    ((div_le_one hWPos).mpr hηle) (div_pos hγ0 hWPos)
    (by rw [div_div, mul_comm W 2, ← div_div]; exact div_lt_div_of_pos_right hγlt hWPos)
    hℱ'Bdd hℱ'Dim x
  rw [show 16 / (η / W - 2 * (γ / W)) = 16 * W / (η - 2 * γ) by field_simp] at hBound'
  exact ((by exact_mod_cast hPackLe :
    (empL1PackingNumber η ℱ x : ℝ≥0∞) ≤ (empL1PackingNumber (η / W) ℱ' x : ℝ≥0∞))).trans hBound'

/-- Trivial packing bound $\mathcal{M}_1(\eta, \mathcal{F}, x) \le 1$ when $\mathcal{F} \subseteq
[a, b]^\alpha$ and $\eta > b - a$. -/
theorem empL1PackingNumber_Icc_le_one_of_lt {n : ℕ} {ℱ : Set (α → ℝ)} {a b η : ℝ}
    (hwidth : b - a < η) (hbdd : ∀ f ∈ ℱ, ∀ u, f u ∈ Set.Icc a b) (x : Fin n → α) :
    empL1PackingNumber η ℱ x ≤ 1 := by
  rw [empL1PackingNumber_def, iSup₂_le_iff]; intro P hPSep; rw [← Nat.cast_one, Nat.cast_le]
  by_contra hBig
  rcases Finset.one_lt_card.mp (by omega : 1 < P.card) with ⟨f, hf, g, hg, hne⟩
  have hDist := hPSep.right f hf g hg hne
  by_cases hE : IsEmpty α
  · exact hne (funext fun u ↦ IsEmpty.elim hE u)
  · rcases not_isEmpty_iff.mp hE with ⟨u₀⟩
    have hWNonneg : 0 ≤ b - a := by
      linarith [(hbdd f (hPSep.left f hf) u₀).left, (hbdd f (hPSep.left f hf) u₀).right]
    have hLeW : empLpDist 1 x f g ≤ b - a := by
      by_cases hn0 : n = 0
      · subst hn0; rw [empLpDist_zero_sample]; exact hWNonneg
      · exact empLpDist_le_of_forall_le one_pos hWNonneg fun i ↦
          abs_sub_le_iff.mpr ⟨by linarith [(hbdd f (hPSep.left f hf) (x i)).right,
            (hbdd g (hPSep.left g hg) (x i)).left], by linarith
            [(hbdd g (hPSep.left g hg) (x i)).right, (hbdd f (hPSep.left f hf) (x i)).left]⟩
    linarith

/-- Affine-rescaled internal empirical $L_1$ covering bound on arbitrary compact intervals $[a, b]$.
-/
theorem internalEmpL1CoveringNumber_Icc_le_exp {n : ℕ} {ℱ : Set (α → ℝ)} {a b η γ : ℝ} {d : ℕ}
    (hab : a < b) (hη0 : 0 < η) (hηle : η ≤ b - a) (hγ0 : 0 < γ) (hγlt : γ < η / 2)
    (hbdd : ∀ f ∈ ℱ, ∀ u, f u ∈ Set.Icc a b)
    (hdim : fatShatteringDim γ ℱ ≤ (d : ℕ∞)) (x : Fin n → α) :
    (internalEmpL1CoveringNumber η ℱ x : ℝ≥0∞) ≤
      ENNReal.ofReal (Real.exp (6 * (d : ℝ) * (Real.log (16 * (b - a) / (η - 2 * γ))) ^ 2)) :=
  ((by exact_mod_cast internalEmpL1CoveringNumber_le_empL1PackingNumber hη0 ℱ x :
      (internalEmpL1CoveringNumber η ℱ x : ℝ≥0∞) ≤ (empL1PackingNumber η ℱ x : ℝ≥0∞))).trans
    (empL1PackingNumber_Icc_le_exp hab hη0 hηle hγ0 hγlt hbdd hdim x)

example :
    ∃ (ℱ : Set (Bool → ℝ)), (∀ f ∈ ℱ, ∀ u, f u ∈ Set.Icc (0 : ℝ) 1) ∧
      (fatShatteringDim (1 / 4 : ℝ) ℱ ≤ (0 : ℕ∞)) ∧
      (internalEmpL1CoveringNumber (1 : ℝ) ℱ (fun _ : Fin 2 ↦ true) : ℝ≥0∞) ≤ 1 := by
  refine ⟨{fun _ ↦ (0 : ℝ)}, fun f hf _ ↦ by simp only [Set.mem_singleton_iff] at hf; simp [hf],
    by rw [fatShatteringDim_singleton_of_pos _ (by norm_num)], ?_⟩
  have hB := internalEmpL1CoveringNumber_le_exp_of_fatShatteringDim (n := 2)
    (ℱ := ({fun _ ↦ (0 : ℝ)} : Set (Bool → ℝ))) (η := 1) (γ := 1 / 4) (d := 0)
    one_pos le_rfl (by norm_num) (by norm_num)
    (fun f hf _ ↦ by simp only [Set.mem_singleton_iff] at hf; simp [hf])
    (by rw [fatShatteringDim_singleton_of_pos _ (by norm_num), Nat.cast_zero]) (fun _ ↦ true)
  simpa only [Nat.cast_zero, mul_zero, zero_mul, Real.exp_zero, ENNReal.ofReal_one] using hB

end InternalCoveringAndSubsampling

end PaperLib.ProbabilityTheory
