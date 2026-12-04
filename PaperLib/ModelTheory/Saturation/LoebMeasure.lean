/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.MeasureTheory.Measure.PremeasureCompletion.Basic
public import PaperLib.ModelTheory.Saturation.NonstandardExtension
public import PaperLib.ModelTheory.Saturation.TopologicalMonad

import Mathlib.Order.Filter.FilterProduct
import PaperLib.ModelTheory.Saturation.SIntegrability
import TauCeti.MeasureTheory.Measure.AddContent.Basic

/-!
# Loeb Measure, S-Measurability, and the Henson–Wattenberg Theorem

Given an ultrafilter $\mathcal{U}$ on an index set $I$ and an additive content
$\mu : \mathcal{A} \to [0, \infty]$ on a set algebra $\mathcal{A} \subseteq \mathcal{P}(X)$ with
$\mu(X) < \infty$, this module constructs the Loeb premeasure ${}^\circ({}^*\mu)$ on the algebra
${}^*\mathcal{A}$ of internal subsets of $X^I / \mathcal{U}$ belonging $\mathcal{U}$-almost
everywhere to $\mathcal{A}$, proves countable additivity and $\sigma$-subadditivity of
${}^\circ({}^*\mu)$ via countable saturation (`Ultrafilter.IsDirectedSaturated U ℕ X`), extends
it via Carathéodory extension to the Loeb measure `PaperLib.Ultrafilter.loebMeasure` on the
generated Loeb $\sigma$-algebra `PaperLib.Ultrafilter.loebMeasurableSpace`, restricts to the
S-measurable $\sigma$-algebra `PaperLib.Ultrafilter.sMeasurableSpace` as
`PaperLib.Ultrafilter.sMeasure`, and proves the Henson–Wattenberg characterization of S-measurable
sets for countably additive finite measures.

All results are proved under standard Lean axioms.

## Main definitions

- `PaperLib.Ultrafilter.starConstAlgebra`, `PaperLib.Ultrafilter.starInternalAlgebra`: the external
  algebras $\mathcal{A}_0 = \{{}^*B \mid B \in \mathcal{A}\}$ and ${}^*\mathcal{A}$ on
  $X^I / \mathcal{U}$.
- `PaperLib.Ultrafilter.sMeasurableSpace`, `PaperLib.Ultrafilter.loebMeasurableSpace`: the
  $\sigma$-algebras $\mathcal{A}_S = \sigma(\mathcal{A}_0)$ and
  $\mathcal{A}_L = \sigma({}^*\mathcal{A})$ with $\mathcal{A}_S \le \mathcal{A}_L$.
- `PaperLib.Ultrafilter.loebPremeasure`: the real-to-ENNReal standard-part content
  ${}^\circ({}^*\mu)$ on ${}^*\mathcal{A}$.
- `PaperLib.Ultrafilter.loebMeasure`, `PaperLib.Ultrafilter.sMeasure`: the Carathéodory Loeb
  measure $\mu_L$ and its restriction to $\mathcal{A}_S$.

## Main results

- `PaperLib.Ultrafilter.isSetAlgebra_starConstAlgebra`,
  `PaperLib.Ultrafilter.isSetAlgebra_starInternalAlgebra`,
  `PaperLib.Ultrafilter.sMeasurableSpace_le_loebMeasurableSpace`: algebra and $\sigma$-algebra
  inclusion properties.
- `PaperLib.Ultrafilter.isSigmaSubadditive_loebPremeasure`: $\sigma$-subadditivity of
  ${}^\circ({}^*\mu)$ under countable saturation.
- `PaperLib.Ultrafilter.loebMeasure_starSet`, `PaperLib.Ultrafilter.loebMeasure_biInter_starSet`,
  `PaperLib.Ultrafilter.isFiniteMeasure_loebMeasure`,
  `PaperLib.Ultrafilter.isProbabilityMeasure_loebMeasure`: agreement of $\mu_L$ with $\mu$ on
  star-sets and finite intersections, plus finiteness and probability instances.
- `PaperLib.Ultrafilter.hensonWattenberg_sMeasurable`,
  `PaperLib.Ultrafilter.loebMeasure_eq_preimage_const`,
  `PaperLib.Ultrafilter.loebMeasure_eq_iInf_starSet`,
  `PaperLib.Ultrafilter.loebMeasure_eq_iSup_starSet`: the Henson–Wattenberg (1981) theorem equating
  $\mu_L(A)$, outer/inner star approximations, and $\mu(A \cap X)$ for every $A \in \mathcal{A}_S$.

## References

- P. A. Loeb, *Conversion from Nonstandard to Standard Measure Spaces and Applications in
  Probability Theory*, Trans. Amer. Math. Soc. 211 (1975), 113–122,
  `doi:10.1090/s0002-9947-1975-0390154-8`.
- C. W. Henson and F. Wattenberg, *Egoroff's theorem and the distribution of standard points in a
  nonstandard model*, Proc. Amer. Math. Soc. 81 (1981), 455–462,
  `doi:10.1090/s0002-9939-1981-0597662-3`.
- N. J. Cutland, *Nonstandard Measure Theory and its Applications*, Bull. London Math. Soc. 15
  (1983), 529–589, `doi:10.1112/blms/15.6.529`.
- N. J. Cutland, *Loeb Measures in Practice: Recent Advances*, Lecture Notes in Mathematics,
  Springer, 2000, `doi:10.1007/b76881`.
- R. Goldblatt, *Lectures on the Hyperreals*, Graduate Texts in Mathematics, Springer, 1998,
  `doi:10.1007/978-1-4612-0615-6`.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace PaperLib.Ultrafilter

open _root_.Ultrafilter

universe u v

/-! ### 1. Standard-Star and Internal Set Algebras on `Filter.Germ` -/

section Algebras

variable {I : Type u} (U : Ultrafilter I) {X : Type v}

private lemma internalSet_toSet_empty :
    InternalSet.toSet U (Germ.ofFun fun _ : I ↦ (∅ : Set X)) = ∅ := by
  have hemp : ((∅ : Set X) : InternalSet U X) = Germ.ofFun fun _ : I ↦ (∅ : Set X) := rfl
  rw [← hemp, InternalSet.toSet_const, U.starSet_empty]

private lemma internalSet_toSet_compl (A : InternalSet U X) (S : I → Set X)
    (hA : A = Germ.ofFun S) :
    (InternalSet.toSet U A)ᶜ = InternalSet.toSet U (Germ.ofFun fun i ↦ (S i)ᶜ) := by
  subst hA
  ext x
  refine Germ.inductionOn x fun f ↦ ?_
  simp only [Set.mem_compl_iff, InternalSet.mem_toSet_iff, internalMem_coe]
  exact Ultrafilter.eventually_not.symm

private lemma internalSet_toSet_union (S T : I → Set X) :
    InternalSet.toSet U (Germ.ofFun S) ∪ InternalSet.toSet U (Germ.ofFun T) =
      InternalSet.toSet U (Germ.ofFun fun i ↦ S i ∪ T i) := by
  ext x
  refine Germ.inductionOn x fun f ↦ ?_
  simp only [Set.mem_union, InternalSet.mem_toSet_iff, internalMem_coe]
  exact Ultrafilter.eventually_or.symm

private lemma internalSet_toSet_sdiff (S T : I → Set X) :
    InternalSet.toSet U (Germ.ofFun S) \ InternalSet.toSet U (Germ.ofFun T) =
      InternalSet.toSet U (Germ.ofFun fun i ↦ S i \ T i) := by
  ext x
  refine Germ.inductionOn x fun f ↦ ?_
  simp only [Set.mem_sdiff, InternalSet.mem_toSet_iff, internalMem_coe, Filter.eventually_and,
    Ultrafilter.eventually_not]

private lemma internalSet_toSet_biUnion {ι : Type*} (F : Finset ι) (S : ι → I → Set X) :
    (⋃ k ∈ F, InternalSet.toSet U (Germ.ofFun (S k))) =
      InternalSet.toSet U (Germ.ofFun fun i ↦ ⋃ k ∈ F, S k i) := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, Set.iUnion_false, Set.iUnion_empty]
    exact (internalSet_toSet_empty U).symm
  | insert a F _ha ih =>
    simp_rw [Finset.set_biUnion_insert]
    rw [ih, internalSet_toSet_union]

private lemma internalSet_toSet_injective :
    Function.Injective (InternalSet.toSet U (α := X)) := by
  intro A B hAB
  exact InternalSet.ext fun x ↦ by
    have hx := Set.ext_iff.mp hAB x
    simpa [InternalSet.mem_toSet_iff] using hx

/-- The algebra $\mathcal{A}_0 = \{{}^*B \mid B \in \mathcal{A}\}$ of external star-images of
elements of $\mathcal{A}$. -/
@[expose] def starConstAlgebra (𝒜 : Set (Set X)) : Set (Set (Germ (U : Filter I) X)) :=
  U.starSet '' 𝒜

/-- Unfolding equality for `PaperLib.Ultrafilter.starConstAlgebra`. -/
lemma starConstAlgebra_def (𝒜 : Set (Set X)) :
    starConstAlgebra U 𝒜 = U.starSet '' 𝒜 := rfl

/-- Characterization of membership in `PaperLib.Ultrafilter.starConstAlgebra`. -/
@[grind =]
lemma mem_starConstAlgebra_iff {𝒜 : Set (Set X)} {E : Set (Germ (U : Filter I) X)} :
    E ∈ starConstAlgebra U 𝒜 ↔ ∃ B ∈ 𝒜, U.starSet B = E := Iff.rfl

/-- Every set $B \in \mathcal{A}$ has constant star-extension ${}^*B \in \mathcal{A}_0$. -/
lemma starSet_mem_starConstAlgebra {𝒜 : Set (Set X)} {B : Set X} (hB : B ∈ 𝒜) :
    U.starSet B ∈ starConstAlgebra U 𝒜 := ⟨B, hB, rfl⟩

/-- If $\mathcal{A}$ is an algebra of sets on $X$, then $\mathcal{A}_0$ is an algebra of sets
on $X^I / \mathcal{U}$. -/
theorem isSetAlgebra_starConstAlgebra {𝒜 : Set (Set X)} (h𝒜 : IsSetAlgebra 𝒜) :
    IsSetAlgebra (starConstAlgebra U 𝒜) where
  empty_mem := ⟨∅, h𝒜.empty_mem, U.starSet_empty⟩
  compl_mem := by
    rintro _ ⟨B, hB, rfl⟩
    exact ⟨Bᶜ, h𝒜.compl_mem hB, U.starSet_compl B⟩
  union_mem := by
    rintro _ _ ⟨B₁, hB₁, rfl⟩ ⟨B₂, hB₂, rfl⟩
    exact ⟨B₁ ∪ B₂, h𝒜.union_mem hB₁ hB₂, U.starSet_union B₁ B₂⟩

/-- The algebra ${}^*\mathcal{A}$ of external views of internal subsets $(S_i)_{i \in I}$ with
$S_i \in \mathcal{A}$ for $\mathcal{U}$-almost all $i$. -/
@[expose] def starInternalAlgebra (𝒜 : Set (Set X)) : Set (Set (Germ (U : Filter I) X)) :=
  {E | ∃ S : I → Set X, (∀ᶠ i in (U : Filter I), S i ∈ 𝒜) ∧
    InternalSet.toSet U (Germ.ofFun S) = E}

/-- Unfolding equality for `PaperLib.Ultrafilter.starInternalAlgebra`. -/
lemma starInternalAlgebra_def (𝒜 : Set (Set X)) :
    starInternalAlgebra U 𝒜 = {E | ∃ S : I → Set X, (∀ᶠ i in (U : Filter I), S i ∈ 𝒜) ∧
      InternalSet.toSet U (Germ.ofFun S) = E} := rfl

/-- Characterization of membership in `PaperLib.Ultrafilter.starInternalAlgebra`. -/
@[grind =]
lemma mem_starInternalAlgebra_iff {𝒜 : Set (Set X)} {E : Set (Germ (U : Filter I) X)} :
    E ∈ starInternalAlgebra U 𝒜 ↔ ∃ S : I → Set X, (∀ᶠ i in (U : Filter I), S i ∈ 𝒜) ∧
      InternalSet.toSet U (Germ.ofFun S) = E := Iff.rfl

/-- Every constant star-extension ${}^*B$ ($B \in \mathcal{A}$) belongs to ${}^*\mathcal{A}$. -/
lemma starSet_mem_starInternalAlgebra {𝒜 : Set (Set X)} {B : Set X} (hB : B ∈ 𝒜) :
    U.starSet B ∈ starInternalAlgebra U 𝒜 :=
  ⟨fun _ ↦ B, Eventually.of_forall (fun _ ↦ hB), InternalSet.toSet_const U B⟩

/-- The constant star algebra $\mathcal{A}_0$ is contained in ${}^*\mathcal{A}$. -/
theorem starConstAlgebra_subset_starInternalAlgebra (𝒜 : Set (Set X)) :
    starConstAlgebra U 𝒜 ⊆ starInternalAlgebra U 𝒜 := by
  rintro _ ⟨B, hB, rfl⟩
  exact starSet_mem_starInternalAlgebra U hB

/-- If $\mathcal{A}$ is an algebra of sets on $X$, then ${}^*\mathcal{A}$ is an algebra of sets
on $X^I / \mathcal{U}$. -/
theorem isSetAlgebra_starInternalAlgebra {𝒜 : Set (Set X)} (h𝒜 : IsSetAlgebra 𝒜) :
    IsSetAlgebra (starInternalAlgebra U 𝒜) where
  empty_mem :=
    ⟨fun _ ↦ ∅, Eventually.of_forall (fun _ ↦ h𝒜.empty_mem), internalSet_toSet_empty U⟩
  compl_mem := by
    rintro _ ⟨S, hS, rfl⟩
    refine ⟨fun i ↦ (S i)ᶜ, hS.mono fun _ hi ↦ h𝒜.compl_mem hi, ?_⟩
    exact (internalSet_toSet_compl U (Germ.ofFun S) S rfl).symm
  union_mem := by
    rintro _ _ ⟨S, hS, rfl⟩ ⟨T, hT, rfl⟩
    refine ⟨fun i ↦ S i ∪ T i, (hS.and hT).mono fun _ ⟨h1, h2⟩ ↦ h𝒜.union_mem h1 h2, ?_⟩
    exact (internalSet_toSet_union U S T).symm

/-- The $\sigma$-algebra $\mathcal{A}_S$ of S-measurable subsets of $X^I / \mathcal{U}$, generated
by $\mathcal{A}_0 = \{{}^*B \mid B \in \mathcal{A}\}$. -/
@[expose, instance_reducible]
def sMeasurableSpace (𝒜 : Set (Set X)) : MeasurableSpace (Germ (U : Filter I) X) :=
  MeasurableSpace.generateFrom (starConstAlgebra U 𝒜)

/-- Unfolding equality for `PaperLib.Ultrafilter.sMeasurableSpace`. -/
lemma sMeasurableSpace_def (𝒜 : Set (Set X)) :
    sMeasurableSpace U 𝒜 = MeasurableSpace.generateFrom (starConstAlgebra U 𝒜) := rfl

/-- The Loeb $\sigma$-algebra $\mathcal{A}_L$ on $X^I / \mathcal{U}$, generated by the internal
algebra ${}^*\mathcal{A}$. -/
@[expose, instance_reducible]
def loebMeasurableSpace (𝒜 : Set (Set X)) : MeasurableSpace (Germ (U : Filter I) X) :=
  MeasurableSpace.generateFrom (starInternalAlgebra U 𝒜)

/-- Unfolding equality for `PaperLib.Ultrafilter.loebMeasurableSpace`. -/
lemma loebMeasurableSpace_def (𝒜 : Set (Set X)) :
    loebMeasurableSpace U 𝒜 = MeasurableSpace.generateFrom (starInternalAlgebra U 𝒜) := rfl

/-- Every set in ${}^*\mathcal{A}$ is measurable in `PaperLib.Ultrafilter.loebMeasurableSpace`. -/
lemma measurableSet_of_mem_starInternalAlgebra {𝒜 : Set (Set X)} {E : Set (Germ (U : Filter I) X)}
    (hE : E ∈ starInternalAlgebra U 𝒜) :
    MeasurableSet[loebMeasurableSpace U 𝒜] E :=
  MeasurableSpace.measurableSet_generateFrom hE

/-- Every constant star-extension ${}^*B$ ($B \in \mathcal{A}$) is S-measurable. -/
lemma measurableSet_starSet_sMeasurableSpace {𝒜 : Set (Set X)} {B : Set X} (hB : B ∈ 𝒜) :
    MeasurableSet[sMeasurableSpace U 𝒜] (U.starSet B) :=
  MeasurableSpace.measurableSet_generateFrom (starSet_mem_starConstAlgebra U hB)

/-- Every constant star-extension ${}^*B$ ($B \in \mathcal{A}$) is Loeb measurable. -/
lemma measurableSet_starSet_loebMeasurableSpace {𝒜 : Set (Set X)} {B : Set X} (hB : B ∈ 𝒜) :
    MeasurableSet[loebMeasurableSpace U 𝒜] (U.starSet B) :=
  measurableSet_of_mem_starInternalAlgebra U (starSet_mem_starInternalAlgebra U hB)

/-- Every S-measurable set is Loeb measurable: $\mathcal{A}_S \le \mathcal{A}_L$. -/
theorem sMeasurableSpace_le_loebMeasurableSpace (𝒜 : Set (Set X)) :
    sMeasurableSpace U 𝒜 ≤ loebMeasurableSpace U 𝒜 :=
  MeasurableSpace.generateFrom_mono (starConstAlgebra_subset_starInternalAlgebra U 𝒜)

end Algebras

/-! ### 2. Loeb Premeasure and Carathéodory Loeb Measure -/

section LoebConstruction

variable {I : Type u} (U : Ultrafilter I) {X : Type v}

private lemma germ_toReal_mem_nearstandard {𝒜 : Set (Set X)} (h𝒜 : IsSetAlgebra 𝒜)
    (μ : AddContent ℝ≥0∞ 𝒜) (hμ_fin : μ Set.univ ≠ ∞) {S : I → Set X}
    (hS : ∀ᶠ i in (U : Filter I), S i ∈ 𝒜) :
    (Germ.ofFun fun i ↦ (μ (S i)).toReal) ∈ U.nearstandard ℝ := by
  refine mem_nearstandard_real_of_le U (a := 0) (b := (μ Set.univ).toReal) ?_ ?_
  · exact Germ.coe_le.mpr (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)
  · refine Germ.coe_le.mpr (hS.mono fun i hi ↦ ?_)
    exact ENNReal.toReal_mono hμ_fin
      (addContent_mono h𝒜.isSetRing.isSetSemiring hi h𝒜.univ_mem (Set.subset_univ _))

private noncomputable def loebPremeasureVal {𝒜 : Set (Set X)} (μ : AddContent ℝ≥0∞ 𝒜)
    (S : I → Set X) : ℝ≥0∞ :=
  ENNReal.ofReal (U.st (Germ.ofFun fun i ↦ (μ (S i)).toReal))

private lemma loebPremeasureVal_congr {𝒜 : Set (Set X)} (μ : AddContent ℝ≥0∞ 𝒜) {S T : I → Set X}
    (hEq : InternalSet.toSet U (Germ.ofFun S) = InternalSet.toSet U (Germ.ofFun T)) :
    loebPremeasureVal U μ S = loebPremeasureVal U μ T := by
  have hGerm : (Germ.ofFun S : InternalSet U X) = Germ.ofFun T :=
    internalSet_toSet_injective U hEq
  have hEv : S =ᶠ[↑U] T := Germ.coe_eq.mp hGerm
  have hReal : (Germ.ofFun fun i ↦ (μ (S i)).toReal) =
      (Germ.ofFun fun i ↦ (μ (T i)).toReal : Germ (U : Filter I) ℝ) :=
    Germ.coe_eq.mpr (hEv.mono fun i hi ↦ by dsimp only; rw [hi])
  simp only [loebPremeasureVal, hReal]

private noncomputable def loebPremeasureAux {𝒜 : Set (Set X)} (μ : AddContent ℝ≥0∞ 𝒜)
    (E : Set (Germ (U : Filter I) X)) : ℝ≥0∞ := by
  classical
  exact if h : ∃ S : I → Set X, (∀ᶠ i in (U : Filter I), S i ∈ 𝒜) ∧
      InternalSet.toSet U (Germ.ofFun S) = E
    then loebPremeasureVal U μ h.choose
    else 0

private lemma loebPremeasureAux_eq {𝒜 : Set (Set X)} (μ : AddContent ℝ≥0∞ 𝒜)
    {S : I → Set X} (hS : ∀ᶠ i in (U : Filter I), S i ∈ 𝒜)
    {E : Set (Germ (U : Filter I) X)} (hE : InternalSet.toSet U (Germ.ofFun S) = E) :
    loebPremeasureAux U μ E = loebPremeasureVal U μ S := by
  classical
  have hex : ∃ T : I → Set X, (∀ᶠ i in (U : Filter I), T i ∈ 𝒜) ∧
      InternalSet.toSet U (Germ.ofFun T) = E := ⟨S, hS, hE⟩
  rw [loebPremeasureAux, dite_eq_left_of_eq_true (eq_true hex)]
  exact loebPremeasureVal_congr U μ (hex.choose_spec.2.trans hE.symm)

private lemma st_loebPremeasure_nonneg {𝒜 : Set (Set X)} (h𝒜 : IsSetAlgebra 𝒜)
    (μ : AddContent ℝ≥0∞ 𝒜) (hμ_fin : μ Set.univ ≠ ∞) {S : I → Set X}
    (hS : ∀ᶠ i in (U : Filter I), S i ∈ 𝒜) :
    0 ≤ U.st (Germ.ofFun fun i ↦ (μ (S i)).toReal) :=
  st_nonneg U (Germ.coe_le.mpr (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg))
    (germ_toReal_mem_nearstandard U h𝒜 μ hμ_fin hS)

/-- The standard-part finitely additive premeasure ${}^\circ({}^*\mu)$ on the algebra
${}^*\mathcal{A}$ (`PaperLib.Ultrafilter.starInternalAlgebra`). -/
noncomputable def loebPremeasure {𝒜 : Set (Set X)} (h𝒜 : IsSetAlgebra 𝒜)
    (μ : AddContent ℝ≥0∞ 𝒜) (hμ_fin : μ Set.univ ≠ ∞) :
    AddContent ℝ≥0∞ (starInternalAlgebra U 𝒜) :=
  (isSetAlgebra_starInternalAlgebra U h𝒜).isSetRing.addContent_of_union
    (loebPremeasureAux U μ)
    (by
      rw [loebPremeasureAux_eq U μ (Eventually.of_forall fun _ ↦ h𝒜.empty_mem)
        (internalSet_toSet_empty U), loebPremeasureVal]
      have hz : (Germ.ofFun fun _ : I ↦ (μ ∅).toReal) = (0 : Germ (U : Filter I) ℝ) := by
        simp only [addContent_empty, ENNReal.toReal_zero]; rfl
      rw [hz, st_zero, ENNReal.ofReal_zero])
    (by
      rintro E₁ E₂ ⟨S, hS, rfl⟩ ⟨T, hT, rfl⟩ hdisj
      have hdisj_i : ∀ᶠ i in (U : Filter I), Disjoint (S i) (T i) := by
        have hInt : InternalSet.toSet U (Germ.ofFun fun i ↦ S i ∩ T i) = ∅ := by
          ext x
          refine Germ.inductionOn x fun f ↦ ?_
          simp only [InternalSet.mem_toSet_iff, internalMem_coe, Set.mem_inter_iff,
            Filter.eventually_and, Set.mem_empty_iff_false, iff_false, not_and]
          intro h1 h2
          exact Set.disjoint_left.mp hdisj
            ((InternalSet.mem_toSet_iff.mpr (internalMem_coe.mpr h1)))
            ((InternalSet.mem_toSet_iff.mpr (internalMem_coe.mpr h2)))
        have hGerm : (Germ.ofFun fun i ↦ S i ∩ T i) = (Germ.ofFun fun _ ↦ (∅ : Set X) :
            InternalSet U X) :=
          internalSet_toSet_injective U (hInt.trans (internalSet_toSet_empty U).symm)
        exact (Germ.coe_eq.mp hGerm).mono fun i hi ↦ Set.disjoint_iff_inter_eq_empty.mpr hi
      have hU_mem : ∀ᶠ i in (U : Filter I), S i ∪ T i ∈ 𝒜 :=
        (hS.and hT).mono fun _ ⟨h1, h2⟩ ↦ h𝒜.union_mem h1 h2
      rw [loebPremeasureAux_eq U μ hS rfl, loebPremeasureAux_eq U μ hT rfl,
        loebPremeasureAux_eq U μ hU_mem (internalSet_toSet_union U S T).symm]
      simp only [loebPremeasureVal]
      have hSum_eq : (Germ.ofFun fun i ↦ (μ (S i ∪ T i)).toReal : Germ (U : Filter I) ℝ) =
          (Germ.ofFun fun i ↦ (μ (S i)).toReal : Germ (U : Filter I) ℝ) +
            (Germ.ofFun fun i ↦ (μ (T i)).toReal : Germ (U : Filter I) ℝ) := by
        rw [← Germ.coe_add]
        refine Germ.coe_eq.mpr (((hS.and hT).and hdisj_i).mono fun i ⟨⟨hSi, hTi⟩, hdi⟩ ↦ ?_)
        simp only [Pi.add_apply]
        rw [addContent_union h𝒜.isSetRing hSi hTi hdi, ENNReal.toReal_add]
        · exact ne_top_of_le_ne_top hμ_fin
            (addContent_mono h𝒜.isSetRing.isSetSemiring hSi h𝒜.univ_mem (Set.subset_univ _))
        · exact ne_top_of_le_ne_top hμ_fin
            (addContent_mono h𝒜.isSetRing.isSetSemiring hTi h𝒜.univ_mem (Set.subset_univ _))
      have hnsS := germ_toReal_mem_nearstandard U h𝒜 μ hμ_fin hS
      have hnsT := germ_toReal_mem_nearstandard U h𝒜 μ hμ_fin hT
      have hnnS := st_loebPremeasure_nonneg U h𝒜 μ hμ_fin hS
      have hnnT := st_loebPremeasure_nonneg U h𝒜 μ hμ_fin hT
      rw [hSum_eq, st_add U hnsS hnsT, ENNReal.ofReal_add hnnS hnnT])

/-- Evaluating `PaperLib.Ultrafilter.loebPremeasure` on an internal representative `(S i)` with
`S i ∈ 𝒜` eventually along `U`. -/
theorem loebPremeasure_apply_ofFun {𝒜 : Set (Set X)} (h𝒜 : IsSetAlgebra 𝒜)
    (μ : AddContent ℝ≥0∞ 𝒜) (hμ_fin : μ Set.univ ≠ ∞) {S : I → Set X}
    (hS : ∀ᶠ i in (U : Filter I), S i ∈ 𝒜) :
    loebPremeasure U h𝒜 μ hμ_fin (InternalSet.toSet U (Germ.ofFun S)) =
      ENNReal.ofReal (U.st (Germ.ofFun fun i ↦ (μ (S i)).toReal)) := by
  change loebPremeasureAux U μ (InternalSet.toSet U (Germ.ofFun S)) =
    loebPremeasureVal U μ S
  exact loebPremeasureAux_eq U μ hS rfl

/-- On every constant star-extension ${}^*B$ with $B \in \mathcal{A}$,
`PaperLib.Ultrafilter.loebPremeasure` agrees with $\mu(B)$. -/
@[simp, grind =]
theorem loebPremeasure_starSet {𝒜 : Set (Set X)} (h𝒜 : IsSetAlgebra 𝒜)
    (μ : AddContent ℝ≥0∞ 𝒜) (hμ_fin : μ Set.univ ≠ ∞) {B : Set X} (hB : B ∈ 𝒜) :
    loebPremeasure U h𝒜 μ hμ_fin (U.starSet B) = μ B := by
  rw [← InternalSet.toSet_const U B]
  change loebPremeasure U h𝒜 μ hμ_fin (InternalSet.toSet U (Germ.ofFun fun _ ↦ B)) = μ B
  rw [loebPremeasure_apply_ofFun U h𝒜 μ hμ_fin (Eventually.of_forall fun _ ↦ hB)]
  have hconst : (Germ.ofFun fun _ : I ↦ (μ B).toReal) =
      (((μ B).toReal : ℝ) : Germ (U : Filter I) ℝ) := rfl
  rw [hconst, st_const]
  exact ENNReal.ofReal_toReal (ne_top_of_le_ne_top hμ_fin
    (addContent_mono h𝒜.isSetRing.isSetSemiring hB h𝒜.univ_mem (Set.subset_univ _)))

private lemma germ_sum_toReal_mem_nearstandard {𝒜 : Set (Set X)} (h𝒜 : IsSetAlgebra 𝒜)
    (μ : AddContent ℝ≥0∞ 𝒜) (hμ_fin : μ Set.univ ≠ ∞) (T : ℕ → I → Set X) (s : Finset ℕ)
    (hs : ∀ k ∈ s, ∀ᶠ i in (U : Filter I), T k i ∈ 𝒜) :
    (∑ k ∈ s, (Germ.ofFun fun i ↦ (μ (T k i)).toReal : Germ (U : Filter I) ℝ)) ∈
      U.nearstandard ℝ ∧
    U.st (∑ k ∈ s, (Germ.ofFun fun i ↦ (μ (T k i)).toReal : Germ (U : Filter I) ℝ)) =
      ∑ k ∈ s, U.st (Germ.ofFun fun i ↦ (μ (T k i)).toReal) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨const_mem_nearstandard U 0, st_zero U⟩
  | insert a s ha ih =>
    have ha' : ∀ᶠ i in (U : Filter I), T a i ∈ 𝒜 := hs a (Finset.mem_insert_self a s)
    have hs' : ∀ k ∈ s, ∀ᶠ i in (U : Filter I), T k i ∈ 𝒜 :=
      fun k hk ↦ hs k (Finset.mem_insert_of_mem hk)
    obtain ⟨hns_s, hst_s⟩ := ih hs'
    have hns_a := germ_toReal_mem_nearstandard U h𝒜 μ hμ_fin ha'
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ⟨(U.nearstandardSubgroup ℝ).add_mem hns_a hns_s, by rw [st_add U hns_a hns_s, hst_s]⟩

/-- Under countable saturation (`Ultrafilter.IsDirectedSaturated U ℕ X`),
`PaperLib.Ultrafilter.loebPremeasure` is $\sigma$-subadditive on ${}^*\mathcal{A}$. -/
theorem isSigmaSubadditive_loebPremeasure {𝒜 : Set (Set X)} (h𝒜 : IsSetAlgebra 𝒜)
    (μ : AddContent ℝ≥0∞ 𝒜) (hμ_fin : μ Set.univ ≠ ∞)
    (hsat : U.IsDirectedSaturated ℕ X) :
    (loebPremeasure U h𝒜 μ hμ_fin).IsSigmaSubadditive := by
  intro E hE hEU
  rcases hEU with ⟨S, hS, hSE⟩
  -- Step 1: Extract internal representatives `T n` of `E n` and form the nested remainder chain
  -- `C n = S \ ⋃ k < n, T k`, which has empty intersection on `Germ U X`.
  have hE_rep : ∀ n : ℕ, ∃ Sₙ : I → Set X, (∀ᶠ i in (U : Filter I), Sₙ i ∈ 𝒜) ∧
      InternalSet.toSet U (Germ.ofFun Sₙ) = E n := fun n ↦ hE n
  choose T hT hTE using hE_rep
  let C : ℕ → InternalSet U X :=
    fun n ↦ Germ.ofFun fun i ↦ S i \ ⋃ k ∈ Finset.range n, T k i
  have hno_common : ¬ ∃ x : Germ (U : Filter I) X, ∀ n : ℕ, InternalMem U x (C n) := by
    rintro ⟨x, hx⟩
    have hxS : x ∈ InternalSet.toSet U (Germ.ofFun S) := by
      have hx0 : InternalMem U x
          (Germ.ofFun fun i ↦ S i \ ⋃ k ∈ Finset.range 0, T k i) := hx 0
      refine InternalSet.mem_toSet_iff.mpr (Germ.inductionOn x (fun f hf ↦ ?_) hx0)
      exact internalMem_coe.mpr ((internalMem_coe.mp hf).mono fun _ hi ↦ hi.1)
    have hxS' : x ∈ ⋃ n, E n := hSE ▸ hxS
    rcases Set.mem_iUnion.mp hxS' with ⟨n, hxn⟩
    have hx_sub : x ∈ InternalSet.toSet U (C (n + 1)) := InternalSet.mem_toSet_iff.mpr (hx (n + 1))
    have hC_eq : InternalSet.toSet U (C (n + 1)) =
        InternalSet.toSet U (Germ.ofFun S) \ ⋃ k ∈ Finset.range (n + 1), E k := by
      rw [← internalSet_toSet_sdiff]
      congr 1
      rw [← internalSet_toSet_biUnion]
      simp_rw [hTE]
    rw [hC_eq, Set.mem_sdiff] at hx_sub
    exact hx_sub.2 (Set.mem_biUnion (Finset.mem_range.mpr (Nat.lt_succ_self n)) hxn)
  -- Step 2: By countable saturation, some finite stage `C N` is empty, giving `S ⊆ ⋃ k < N, T k`
  -- `U`-almost everywhere.
  have hnotFIP : ¬ HasInternalFIP U C := fun hFIP ↦ hno_common (hsat C hFIP)
  rw [hasInternalFIP_iff] at hnotFIP
  push Not at hnotFIP
  rcases hnotFIP with ⟨F, hF⟩
  let N : ℕ := F.sup id + 1
  have hCN_empty : ∀ x : Germ (U : Filter I) X, ¬ InternalMem U x (C N) := fun x hxN ↦ by
    obtain ⟨n, hnF, hnot⟩ := hF x
    apply hnot
    have hn_lt : n < N := Nat.lt_succ_of_le (Finset.le_sup (f := id) hnF)
    revert hxN
    refine Germ.inductionOn x fun f hf ↦ ?_
    exact internalMem_coe.mpr ((internalMem_coe.mp hf).mono fun i ⟨hiS, hiU⟩ ↦
      ⟨hiS, fun hmem ↦ by
        rcases Set.mem_iUnion₂.mp hmem with ⟨k, hk, hxk⟩
        have hk_lt : k < N := (Finset.mem_range.mp hk).trans hn_lt
        exact hiU (Set.mem_biUnion (Finset.mem_range.mpr hk_lt) hxk)⟩)
  have hCN_bot : C N = Germ.ofFun (fun _ ↦ (∅ : Set X)) := by
    refine InternalSet.ext fun x ↦ ⟨fun hx ↦ (hCN_empty x hx).elim, fun hx ↦ ?_⟩
    exfalso
    exact not_internalMem_bot (U := U) x hx
  have hsub_ev : ∀ᶠ i in (U : Filter I), S i ⊆ ⋃ k ∈ Finset.range N, T k i :=
    (Germ.coe_eq.mp hCN_bot).mono fun i hi ↦ Set.sdiff_eq_empty.mp hi
  have hmem_range : ∀ᶠ i in (U : Filter I), ∀ k ∈ Finset.range N, T k i ∈ 𝒜 :=
    Filter.eventually_all_finset (Finset.range N) |>.mpr fun k _ ↦ hT k
  -- Step 3: Compare real germs coordinatewise via finite subadditivity of `μ` and apply `U.st`.
  have hle_germ : (Germ.ofFun fun i ↦ (μ (S i)).toReal) ≤
      ∑ k ∈ Finset.range N, (Germ.ofFun fun i ↦ (μ (T k i)).toReal : Germ (U : Filter I) ℝ) := by
    have hsum_coe : (∑ k ∈ Finset.range N,
        (Germ.ofFun fun i ↦ (μ (T k i)).toReal : Germ (U : Filter I) ℝ)) =
        Germ.ofFun (fun i ↦ ∑ k ∈ Finset.range N, (μ (T k i)).toReal) := by
      induction Finset.range N using Finset.induction_on with
      | empty => simp; rfl
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, ih, ← Germ.coe_add]
        refine Germ.coe_eq.mpr (Eventually.of_forall fun i ↦ ?_)
        simp only [Pi.add_apply, Finset.sum_insert ha]
    rw [hsum_coe]
    refine Germ.coe_le.mpr (((hS.and hmem_range).and hsub_ev).mono fun i ⟨⟨hSi, hTi⟩, hsub⟩ ↦ ?_)
    have hfin_k : ∀ k ∈ Finset.range N, μ (T k i) ≠ ∞ := fun k hk ↦
      ne_top_of_le_ne_top hμ_fin
        (addContent_mono h𝒜.isSetRing.isSetSemiring (hTi k hk) h𝒜.univ_mem (Set.subset_univ _))
    have hμ_le : μ (S i) ≤ ∑ k ∈ Finset.range N, μ (T k i) := by
      have hU_mem : (⋃ k ∈ Finset.range N, T k i) ∈ 𝒜 := h𝒜.biUnion_mem _ hTi
      exact (addContent_mono h𝒜.isSetRing.isSetSemiring hSi hU_mem hsub).trans
        (addContent_biUnion_le h𝒜.isSetRing hTi)
    have htoReal : (μ (S i)).toReal ≤ (∑ k ∈ Finset.range N, μ (T k i)).toReal :=
      ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr hfin_k) hμ_le
    rwa [ENNReal.toReal_sum hfin_k] at htoReal
  obtain ⟨hns_fin, hst_fin⟩ :=
    germ_sum_toReal_mem_nearstandard U h𝒜 μ hμ_fin T (Finset.range N) fun k _ ↦ hT k
  have hst_le : U.st (Germ.ofFun fun i ↦ (μ (S i)).toReal) ≤
      ∑ k ∈ Finset.range N, U.st (Germ.ofFun fun i ↦ (μ (T k i)).toReal) := by
    rw [← hst_fin]
    exact st_mono U hle_germ (germ_toReal_mem_nearstandard U h𝒜 μ hμ_fin hS) hns_fin
  -- Step 4: Convert back to `ℝ≥0∞` and bound the finite partial sum by the infinite series.
  rw [← hSE, loebPremeasure_apply_ofFun U h𝒜 μ hμ_fin hS]
  calc ENNReal.ofReal (U.st (Germ.ofFun fun i ↦ (μ (S i)).toReal))
      ≤ ENNReal.ofReal (∑ k ∈ Finset.range N,
          U.st (Germ.ofFun fun i ↦ (μ (T k i)).toReal)) := ENNReal.ofReal_le_ofReal hst_le
    _ = ∑ k ∈ Finset.range N,
          ENNReal.ofReal (U.st (Germ.ofFun fun i ↦ (μ (T k i)).toReal)) :=
        ENNReal.ofReal_sum_of_nonneg fun k _ ↦ st_loebPremeasure_nonneg U h𝒜 μ hμ_fin (hT k)
    _ = ∑ k ∈ Finset.range N, loebPremeasure U h𝒜 μ hμ_fin (E k) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← hTE k, loebPremeasure_apply_ofFun U h𝒜 μ hμ_fin (hT k)]
    _ ≤ ∑' k, loebPremeasure U h𝒜 μ hμ_fin (E k) := sum_le_tsum (Finset.range N)

/-- The Carathéodory Loeb measure $\mu_L$ on `(Germ U.toFilter X, loebMeasurableSpace U 𝒜)`
constructed from a finite additive content $\mu$ on an algebra $\mathcal{A}$ via countable
saturation. -/
@[expose] noncomputable def loebMeasure {𝒜 : Set (Set X)} (h𝒜 : IsSetAlgebra 𝒜)
    (μ : AddContent ℝ≥0∞ 𝒜) (hμ_fin : μ Set.univ ≠ ∞)
    (hsat : U.IsDirectedSaturated ℕ X) :
    @Measure (Germ (U : Filter I) X) (loebMeasurableSpace U 𝒜) :=
  @AddContent.measure _ _ (loebMeasurableSpace U 𝒜) (loebPremeasure U h𝒜 μ hμ_fin)
    (isSetAlgebra_starInternalAlgebra U h𝒜).isSetRing.isSetSemiring le_rfl
    (isSigmaSubadditive_loebPremeasure U h𝒜 μ hμ_fin hsat)

/-- Unfolding equality for `PaperLib.Ultrafilter.loebMeasure`. -/
lemma loebMeasure_def {𝒜 : Set (Set X)} (h𝒜 : IsSetAlgebra 𝒜)
    (μ : AddContent ℝ≥0∞ 𝒜) (hμ_fin : μ Set.univ ≠ ∞) (hsat : U.IsDirectedSaturated ℕ X) :
    loebMeasure U h𝒜 μ hμ_fin hsat =
      @AddContent.measure _ _ (loebMeasurableSpace U 𝒜) (loebPremeasure U h𝒜 μ hμ_fin)
        (isSetAlgebra_starInternalAlgebra U h𝒜).isSetRing.isSetSemiring le_rfl
        (isSigmaSubadditive_loebPremeasure U h𝒜 μ hμ_fin hsat) :=
  rfl

/-- On every internal set $E \in {}^*\mathcal{A}$, `PaperLib.Ultrafilter.loebMeasure` equals
`PaperLib.Ultrafilter.loebPremeasure`. -/
@[simp, grind =]
theorem loebMeasure_apply_of_mem_starInternalAlgebra {𝒜 : Set (Set X)} (h𝒜 : IsSetAlgebra 𝒜)
    (μ : AddContent ℝ≥0∞ 𝒜) (hμ_fin : μ Set.univ ≠ ∞) (hsat : U.IsDirectedSaturated ℕ X)
    {E : Set (Germ (U : Filter I) X)} (hE : E ∈ starInternalAlgebra U 𝒜) :
    loebMeasure U h𝒜 μ hμ_fin hsat E = loebPremeasure U h𝒜 μ hμ_fin E :=
  (loebPremeasure U h𝒜 μ hμ_fin).measure_eq (mα := loebMeasurableSpace U 𝒜)
    (isSetAlgebra_starInternalAlgebra U h𝒜).isSetRing.isSetSemiring rfl
    (isSigmaSubadditive_loebPremeasure U h𝒜 μ hμ_fin hsat) hE

/-- On every constant star-extension ${}^*B$ ($B \in \mathcal{A}$),
`PaperLib.Ultrafilter.loebMeasure` agrees with $\mu(B)$. -/
@[simp, grind =]
theorem loebMeasure_starSet {𝒜 : Set (Set X)} (h𝒜 : IsSetAlgebra 𝒜)
    (μ : AddContent ℝ≥0∞ 𝒜) (hμ_fin : μ Set.univ ≠ ∞) (hsat : U.IsDirectedSaturated ℕ X)
    {B : Set X} (hB : B ∈ 𝒜) :
    loebMeasure U h𝒜 μ hμ_fin hsat (U.starSet B) = μ B := by
  rw [loebMeasure_apply_of_mem_starInternalAlgebra U h𝒜 μ hμ_fin hsat
    (starSet_mem_starInternalAlgebra U hB), loebPremeasure_starSet U h𝒜 μ hμ_fin hB]

/-- On finite intersections of constant star-extensions $\bigcap_{n \in J} {}^*B_n$,
`PaperLib.Ultrafilter.loebMeasure` agrees with $\mu\bigl(\bigcap_{n \in J} B_n\bigr)$. -/
theorem loebMeasure_biInter_starSet {𝒜 : Set (Set X)} (h𝒜 : IsSetAlgebra 𝒜)
    (μ : AddContent ℝ≥0∞ 𝒜) (hμ_fin : μ Set.univ ≠ ∞) (hsat : U.IsDirectedSaturated ℕ X)
    {ι : Type*} (J : Finset ι) {B : ι → Set X} (hB : ∀ i ∈ J, B i ∈ 𝒜) :
    loebMeasure U h𝒜 μ hμ_fin hsat (⋂ i ∈ J, U.starSet (B i)) = μ (⋂ i ∈ J, B i) := by
  rw [← U.starSet_biInter_finset J B]
  exact loebMeasure_starSet U h𝒜 μ hμ_fin hsat (h𝒜.biInter_mem J hB)

/-- The total mass of `PaperLib.Ultrafilter.loebMeasure` equals $\mu(X)$. -/
@[simp]
theorem loebMeasure_univ {𝒜 : Set (Set X)} (h𝒜 : IsSetAlgebra 𝒜)
    (μ : AddContent ℝ≥0∞ 𝒜) (hμ_fin : μ Set.univ ≠ ∞) (hsat : U.IsDirectedSaturated ℕ X) :
    loebMeasure U h𝒜 μ hμ_fin hsat Set.univ = μ Set.univ := by
  rw [← U.starSet_univ]
  exact loebMeasure_starSet U h𝒜 μ hμ_fin hsat h𝒜.univ_mem

/-- `PaperLib.Ultrafilter.loebMeasure` is a finite measure on
`PaperLib.Ultrafilter.loebMeasurableSpace`. -/
theorem isFiniteMeasure_loebMeasure {𝒜 : Set (Set X)} (h𝒜 : IsSetAlgebra 𝒜)
    (μ : AddContent ℝ≥0∞ 𝒜) (hμ_fin : μ Set.univ ≠ ∞) (hsat : U.IsDirectedSaturated ℕ X) :
    @IsFiniteMeasure (Germ (U : Filter I) X) (loebMeasurableSpace U 𝒜)
      (loebMeasure U h𝒜 μ hμ_fin hsat) :=
  @IsFiniteMeasure.mk _ (loebMeasurableSpace U 𝒜) _
    (by rw [loebMeasure_univ]; exact hμ_fin.lt_top)

/-- Whenever $\mu(X) = 1$, `PaperLib.Ultrafilter.loebMeasure` is a probability measure on
`PaperLib.Ultrafilter.loebMeasurableSpace`. -/
theorem isProbabilityMeasure_loebMeasure {𝒜 : Set (Set X)} (h𝒜 : IsSetAlgebra 𝒜)
    (μ : AddContent ℝ≥0∞ 𝒜) (hμ_one : μ Set.univ = 1) (hsat : U.IsDirectedSaturated ℕ X) :
    @IsProbabilityMeasure (Germ (U : Filter I) X) (loebMeasurableSpace U 𝒜)
      (loebMeasure U h𝒜 μ (by rw [hμ_one]; exact ENNReal.one_ne_top) hsat) :=
  @IsProbabilityMeasure.mk _ (loebMeasurableSpace U 𝒜) _
    (by rw [loebMeasure_univ, hμ_one])

/-- The S-measure obtained by restricting `PaperLib.Ultrafilter.loebMeasure` to
`PaperLib.Ultrafilter.sMeasurableSpace`. -/
@[expose] noncomputable def sMeasure {𝒜 : Set (Set X)} (h𝒜 : IsSetAlgebra 𝒜)
    (μ : AddContent ℝ≥0∞ 𝒜) (hμ_fin : μ Set.univ ≠ ∞)
    (hsat : U.IsDirectedSaturated ℕ X) :
    @Measure (Germ (U : Filter I) X) (sMeasurableSpace U 𝒜) :=
  @Measure.trim _ (sMeasurableSpace U 𝒜) (loebMeasurableSpace U 𝒜)
    (loebMeasure U h𝒜 μ hμ_fin hsat) (sMeasurableSpace_le_loebMeasurableSpace U 𝒜)

/-- Unfolding equality for `PaperLib.Ultrafilter.sMeasure`. -/
lemma sMeasure_def {𝒜 : Set (Set X)} (h𝒜 : IsSetAlgebra 𝒜)
    (μ : AddContent ℝ≥0∞ 𝒜) (hμ_fin : μ Set.univ ≠ ∞) (hsat : U.IsDirectedSaturated ℕ X) :
    sMeasure U h𝒜 μ hμ_fin hsat =
      @Measure.trim _ (sMeasurableSpace U 𝒜) (loebMeasurableSpace U 𝒜)
        (loebMeasure U h𝒜 μ hμ_fin hsat) (sMeasurableSpace_le_loebMeasurableSpace U 𝒜) :=
  rfl

/-- On every S-measurable set, `PaperLib.Ultrafilter.sMeasure` agrees with
`PaperLib.Ultrafilter.loebMeasure`. -/
theorem sMeasure_apply_of_measurableSet {𝒜 : Set (Set X)} (h𝒜 : IsSetAlgebra 𝒜)
    (μ : AddContent ℝ≥0∞ 𝒜) (hμ_fin : μ Set.univ ≠ ∞) (hsat : U.IsDirectedSaturated ℕ X)
    {A : Set (Germ (U : Filter I) X)} (hA : MeasurableSet[sMeasurableSpace U 𝒜] A) :
    sMeasure U h𝒜 μ hμ_fin hsat A = loebMeasure U h𝒜 μ hμ_fin hsat A :=
  @trim_measurableSet_eq _ (sMeasurableSpace U 𝒜) (loebMeasurableSpace U 𝒜)
    (loebMeasure U h𝒜 μ hμ_fin hsat) A (sMeasurableSpace_le_loebMeasurableSpace U 𝒜) hA

end LoebConstruction

/-! ### 3. The Henson–Wattenberg Theorem on S-Measurable Sets -/

section HensonWattenberg

variable {I : Type u} (U : Ultrafilter I) {X : Type v} [MeasurableSpace X]

/-- The standard trace $A \cap X := \{x \in X \mid {}^*x \in A\}$ of every S-measurable set
$A \in \mathcal{A}_S$ is measurable in $(X, \mathcal{A})$. -/
theorem measurableSet_preimage_const_of_sMeasurable {A : Set (Germ (U : Filter I) X)}
    (hA : MeasurableSet[sMeasurableSpace U {s : Set X | MeasurableSet s}] A) :
    MeasurableSet {x : X | (x : Germ (U : Filter I) X) ∈ A} := by
  induction A, hA using MeasurableSpace.generateFrom_induction with
  | hC B hB _ =>
    rcases hB with ⟨S, hS, rfl⟩
    simpa [U.const_mem_starSet] using hS
  | empty => simp
  | compl t _ ih => exact ih.compl
  | iUnion f _ ih =>
    have heq : {x : X | (x : Germ (U : Filter I) X) ∈ ⋃ n, f n} =
        ⋃ n, {x : X | (x : Germ (U : Filter I) X) ∈ f n} := by
      ext x; simp
    rw [heq]
    exact MeasurableSet.iUnion ih

private lemma measure_tendsto_union_range {μ : Measure X} [IsFiniteMeasure μ]
    (B : ℕ → Set X) (hB : ∀ n, MeasurableSet (B n)) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ N : ℕ, μ ((⋃ n, B n) \ (⋃ n ∈ Finset.range N, B n)) < ε := by
  let U_fin : ℕ → Set X := fun N ↦ ⋃ n ∈ Finset.range N, B n
  have hU_mono : Monotone U_fin := fun _ _ hmn _ hx ↦ by
    rcases Set.mem_iUnion₂.mp hx with ⟨k, hk, hxk⟩
    exact Set.mem_iUnion₂.mpr ⟨k, Finset.mem_range.mpr ((Finset.mem_range.mp hk).trans_le hmn), hxk⟩
  have hU_meas : ∀ N, MeasurableSet (U_fin N) :=
    fun N ↦ Finset.measurableSet_biUnion _ fun k _ ↦ hB k
  have hdiff_tendsto :
      Tendsto (fun N ↦ μ ((⋃ n, B n) \ U_fin N)) atTop (𝓝 0) := by
    let R : ℕ → Set X := fun N ↦ (⋃ n, B n) \ U_fin N
    have hR_anti : Antitone R := fun m n hmn x ⟨hx1, hx2⟩ ↦
      ⟨hx1, fun hmem ↦ hx2 (hU_mono hmn hmem)⟩
    have hR_meas : ∀ N, MeasurableSet (R N) :=
      fun N ↦ (MeasurableSet.iUnion hB).diff (hU_meas N)
    have hR_inter : (⋂ N, R N) = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
      have hx0 := (Set.mem_iInter.mp hx 0).1
      rcases Set.mem_iUnion.mp hx0 with ⟨k, hxk⟩
      exact (Set.mem_iInter.mp hx (k + 1)).2
        (Set.mem_iUnion₂.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_self k), hxk⟩)
    simpa [R, hR_inter, Function.comp_def] using MeasureTheory.tendsto_measure_iInter_atTop
      (fun N ↦ (hR_meas N).nullMeasurableSet) hR_anti
      ⟨0, measure_ne_top μ _⟩
  exact (hdiff_tendsto.eventually (gt_mem_nhds hε)).exists

private lemma tsum_half_pow_succ_ennreal :
    (∑' n : ℕ, ((1 / 2 : ℝ≥0∞) ^ (n + 1))) = 1 := by
  have htsum : (∑' n : ℕ, ((1 / 2 : ℝ≥0∞) ^ n)) = 2 := by
    rw [ENNReal.tsum_geometric, show (1 : ℝ≥0∞) - 1 / 2 = 2⁻¹ by norm_num, inv_inv]
  calc (∑' n : ℕ, ((1 / 2 : ℝ≥0∞) ^ (n + 1)))
      = ∑' n : ℕ, (1 / 2 : ℝ≥0∞) * (1 / 2) ^ n := tsum_congr fun n ↦ pow_succ' _ n
    _ = (1 / 2 : ℝ≥0∞) * ∑' n : ℕ, (1 / 2 : ℝ≥0∞) ^ n := ENNReal.tsum_mul_left
    _ = (1 / 2 : ℝ≥0∞) * 2 := by rw [htsum]
    _ = 1 := by
        rw [one_div]
        exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

/-- Inner and outer star approximation for S-measurable sets: every $A \in \mathcal{A}_S$ is
sandwiched between ${}^*B_1 \subseteq A \subseteq {}^*B_2$ with
$\mu(B_2 \setminus B_1) < \varepsilon$. -/
theorem exists_starSet_subset_subset_starSet_of_sMeasurable (μ : Measure X) [IsFiniteMeasure μ]
    {A : Set (Germ (U : Filter I) X)}
    (hA : MeasurableSet[sMeasurableSpace U {s : Set X | MeasurableSet s}] A)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ B₁ B₂ : Set X, MeasurableSet B₁ ∧ MeasurableSet B₂ ∧
      U.starSet B₁ ⊆ A ∧ A ⊆ U.starSet B₂ ∧ μ (B₂ \ B₁) < ε := by
  -- Step 1: Collect sets admitting an `ε`-tight measurable star-sandwich for all `ε > 0` into a
  -- `MeasurableSpace` `mS` on `Germ U X`.
  let S : Set (Set (Germ (U : Filter I) X)) :=
    {E | ∀ ε : ℝ≥0∞, 0 < ε → ∃ B₁ B₂ : Set X, MeasurableSet B₁ ∧ MeasurableSet B₂ ∧
      U.starSet B₁ ⊆ E ∧ E ⊆ U.starSet B₂ ∧ μ (B₂ \ B₁) < ε}
  let mS : MeasurableSpace (Germ (U : Filter I) X) :=
    { MeasurableSet' := (· ∈ S)
      measurableSet_empty := fun ε hε ↦ ⟨∅, ∅, MeasurableSet.empty, MeasurableSet.empty,
        by simp [U.starSet_empty], by simp [U.starSet_empty], by simpa⟩
      measurableSet_compl := fun E hE ε hε ↦ by
        obtain ⟨B₁, B₂, hB₁, hB₂, h1, h2, hμ⟩ := hE ε hε
        refine ⟨B₂ᶜ, B₁ᶜ, hB₂.compl, hB₁.compl, ?_, ?_, ?_⟩
        · rw [U.starSet_compl]; exact Set.compl_subset_compl.mpr h2
        · rw [U.starSet_compl]; exact Set.compl_subset_compl.mpr h1
        · rwa [show B₁ᶜ \ B₂ᶜ = B₂ \ B₁ by ext x; simp [and_comm]]
      measurableSet_iUnion := fun E hE ε hε ↦ by
        rcases eq_or_ne ε ∞ with rfl | hε_top
        · exact ⟨∅, Set.univ, MeasurableSet.empty, MeasurableSet.univ,
            by simp [U.starSet_empty], by simp [U.starSet_univ], measure_lt_top μ _⟩
        -- Step 2: For countable unions and finite `ε`, allocate `δ n = (ε / 2) * 2^(-(n + 1))`
        -- per piece and truncate the inner union at `N` using continuity of `μ` from above.
        · let δ : ℕ → ℝ≥0∞ := fun n ↦ (ε / 2) * (1 / 2) ^ (n + 1)
          have hδ_pos : ∀ n, 0 < δ n := fun n ↦ by
            have h1 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
            have h2 : (0 : ℝ≥0∞) < (1 / 2 : ℝ≥0∞) ^ (n + 1) := by
              rw [one_div]; exact ENNReal.pow_pos (by norm_num) _
            exact ENNReal.mul_pos h1.ne' h2.ne'
          have hch : ∀ n : ℕ, ∃ B₁ B₂ : Set X, MeasurableSet B₁ ∧ MeasurableSet B₂ ∧
              U.starSet B₁ ⊆ E n ∧ E n ⊆ U.starSet B₂ ∧ μ (B₂ \ B₁) < δ n :=
            fun n ↦ hE n (δ n) (hδ_pos n)
          choose B₁ B₂ hB₁ hB₂ hsub₁ hsub₂ hμ_step using hch
          have hhalf_pos : 0 < ε / 2 := ENNReal.half_pos hε.ne'
          obtain ⟨N, hN⟩ := measure_tendsto_union_range (μ := μ) B₁ hB₁ hhalf_pos
          let F₁ : Set X := ⋃ n ∈ Finset.range N, B₁ n
          let F₂ : Set X := ⋃ n, B₂ n
          refine ⟨F₁, F₂, Finset.measurableSet_biUnion _ fun n _ ↦ hB₁ n,
            MeasurableSet.iUnion hB₂, ?_, ?_, ?_⟩
          · intro x hx
            rw [U.starSet_biUnion_finset] at hx
            rcases Set.mem_iUnion₂.mp hx with ⟨n, _, hxn⟩
            exact Set.mem_iUnion.mpr ⟨n, hsub₁ n hxn⟩
          · intro x hx
            rcases Set.mem_iUnion.mp hx with ⟨n, hxn⟩
            exact U.starSet_mono (Set.subset_iUnion B₂ n) (hsub₂ n hxn)
          · have hcov : F₂ \ F₁ ⊆ (⋃ n, (B₂ n \ B₁ n)) ∪ ((⋃ n, B₁ n) \ F₁) := by
              intro x ⟨hx2, hx1⟩
              rcases Set.mem_iUnion.mp hx2 with ⟨n, hxn2⟩
              by_cases hxn1 : x ∈ B₁ n
              · exact Or.inr ⟨Set.mem_iUnion.mpr ⟨n, hxn1⟩, hx1⟩
              · exact Or.inl (Set.mem_iUnion.mpr ⟨n, hxn2, hxn1⟩)
            have hsum_le : ∑' n : ℕ, δ n = ε / 2 := by
              calc (∑' n : ℕ, δ n)
                  = (ε / 2) * ∑' n : ℕ, (1 / 2 : ℝ≥0∞) ^ (n + 1) := by
                    simp only [δ, ENNReal.tsum_mul_left]
                _ = ε / 2 := by rw [tsum_half_pow_succ_ennreal, mul_one]
            have hsum_lt : (∑' n : ℕ, μ (B₂ n \ B₁ n)) < ε / 2 := by
              have hsum_δ : (∑' n : ℕ, δ n) ≠ ∞ := by
                rw [hsum_le]
                exact ENNReal.div_ne_top hε_top (by norm_num)
              have hsum_lhs : (∑' n : ℕ, μ (B₂ n \ B₁ n)) ≠ ∞ :=
                ne_top_of_le_ne_top hsum_δ (tsum_le_tsum fun n ↦ (hμ_step n).le)
              have hstrict : (∑' n : ℕ, μ (B₂ n \ B₁ n)) < ∑' n : ℕ, δ n :=
                ENNReal.tsum_lt_tsum hsum_lhs (fun n ↦ (hμ_step n).le) (hμ_step 0)
              rwa [hsum_le] at hstrict
            calc μ (F₂ \ F₁)
                ≤ μ ((⋃ n, (B₂ n \ B₁ n)) ∪ ((⋃ n, B₁ n) \ F₁)) := measure_mono hcov
              _ ≤ μ (⋃ n, (B₂ n \ B₁ n)) + μ ((⋃ n, B₁ n) \ F₁) := measure_union_le _ _
              _ ≤ (∑' n : ℕ, μ (B₂ n \ B₁ n)) + μ ((⋃ n, B₁ n) \ F₁) :=
                  add_le_add (measure_iUnion_le _) le_rfl
              _ < ε / 2 + ε / 2 := ENNReal.add_lt_add hsum_lt hN
              _ = ε := ENNReal.add_halves ε }
  -- Step 3: Every generator `U.starSet B` lies in `mS` trivially with `B₁ = B₂ = B`.
  have hle : sMeasurableSpace U {s : Set X | MeasurableSet s} ≤ mS := by
    rw [sMeasurableSpace_def, MeasurableSpace.generateFrom_le_iff]
    rintro _ ⟨B, hB, rfl⟩ ε hε
    exact ⟨B, B, hB, hB, Subset.rfl, Subset.rfl, by simpa⟩
  exact hle A hA ε hε

private lemma measure_le_loebMeasure_of_starSet_subset (μ : Measure X) [IsFiniteMeasure μ]
    (hsat : U.IsDirectedSaturated ℕ X) {A : Set (Germ (U : Filter I) X)}
    {B : Set X} (hB : MeasurableSet B) (hBA : U.starSet B ⊆ A) :
    μ B ≤ loebMeasure U isSetAlgebra_measurableSet (PaperLib.MeasureTheory.Measure.toAddContent μ)
      (measure_ne_top μ Set.univ) hsat A := by
  rw [← PaperLib.MeasureTheory.Measure.toAddContent_apply μ B,
    ← loebMeasure_starSet U isSetAlgebra_measurableSet
      (PaperLib.MeasureTheory.Measure.toAddContent μ) (measure_ne_top μ Set.univ) hsat hB]
  exact measure_mono hBA

private lemma loebMeasure_le_measure_of_subset_starSet (μ : Measure X) [IsFiniteMeasure μ]
    (hsat : U.IsDirectedSaturated ℕ X) {A : Set (Germ (U : Filter I) X)}
    {B : Set X} (hB : MeasurableSet B) (hAB : A ⊆ U.starSet B) :
    loebMeasure U isSetAlgebra_measurableSet (PaperLib.MeasureTheory.Measure.toAddContent μ)
      (measure_ne_top μ Set.univ) hsat A ≤ μ B := by
  rw [← PaperLib.MeasureTheory.Measure.toAddContent_apply μ B,
    ← loebMeasure_starSet U isSetAlgebra_measurableSet
      (PaperLib.MeasureTheory.Measure.toAddContent μ) (measure_ne_top μ Set.univ) hsat hB]
  exact measure_mono hAB

private lemma measure_le_add_of_sdiff_lt (μ : Measure X) {B₁ B₂ : Set X} {ε : ℝ≥0∞}
    (hμ_diff : μ (B₂ \ B₁) < ε) :
    μ B₂ ≤ μ B₁ + ε := by
  calc μ B₂ ≤ μ (B₁ ∪ (B₂ \ B₁)) :=
        measure_mono fun x hx ↦ (Classical.em (x ∈ B₁)).elim Or.inl fun hn ↦ Or.inr ⟨hx, hn⟩
    _ ≤ μ B₁ + μ (B₂ \ B₁) := measure_union_le _ _
    _ ≤ μ B₁ + ε := add_le_add le_rfl hμ_diff.le

/-- **Henson–Wattenberg (1981), trace equality**: for a countably additive finite measure
`μ : Measure X` and any S-measurable set $A \in \mathcal{A}_S$,
$\mu_L(A) = \mu(A \cap X)$. -/
theorem loebMeasure_eq_preimage_const (μ : Measure X) [IsFiniteMeasure μ]
    (hsat : U.IsDirectedSaturated ℕ X) {A : Set (Germ (U : Filter I) X)}
    (hA : MeasurableSet[sMeasurableSpace U {s : Set X | MeasurableSet s}] A) :
    loebMeasure U isSetAlgebra_measurableSet (PaperLib.MeasureTheory.Measure.toAddContent μ)
        (measure_ne_top μ Set.univ) hsat A =
      μ {x : X | (x : Germ (U : Filter I) X) ∈ A} := by
  let μL := loebMeasure U isSetAlgebra_measurableSet
    (PaperLib.MeasureTheory.Measure.toAddContent μ) (measure_ne_top μ Set.univ) hsat
  let T : Set X := {x : X | (x : Germ (U : Filter I) X) ∈ A}
  have h_gap : ∀ ε : ℝ≥0∞, 0 < ε → μL A ≤ μ T + ε ∧ μ T ≤ μL A + ε := fun ε hε ↦ by
    obtain ⟨B₁, B₂, hB₁, hB₂, h1, h2, hμ_diff⟩ :=
      exists_starSet_subset_subset_starSet_of_sMeasurable U μ hA hε
    have hL₁ : μ B₁ ≤ μL A := measure_le_loebMeasure_of_starSet_subset U μ hsat hB₁ h1
    have hL₂ : μL A ≤ μ B₂ := loebMeasure_le_measure_of_subset_starSet U μ hsat hB₂ h2
    have hX₁ : μ B₁ ≤ μ T := measure_mono fun _ hx ↦ h1 ((U.const_mem_starSet).mpr hx)
    have hX₂ : μ T ≤ μ B₂ := measure_mono fun _ hx ↦ (U.const_mem_starSet).mp (h2 hx)
    have hB_le : μ B₂ ≤ μ B₁ + ε := measure_le_add_of_sdiff_lt μ hμ_diff
    exact ⟨hL₂.trans (hB_le.trans (add_le_add hX₁ le_rfl)),
      hX₂.trans (hB_le.trans (add_le_add hL₁ le_rfl))⟩
  have h1 : μL A ≤ μ T := ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ (h_gap (ε : ℝ≥0∞)
    (by exact_mod_cast hε)).1
  have h2 : μ T ≤ μL A := ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ (h_gap (ε : ℝ≥0∞)
    (by exact_mod_cast hε)).2
  exact le_antisymm h1 h2

/-- **Henson–Wattenberg (1981), outer star approximation**: for every $A \in \mathcal{A}_S$,
$\mu_L(A) = \inf\{\mu(B) \mid A \subseteq {}^*B,\; B \in \mathcal{A}\}$. -/
theorem loebMeasure_eq_iInf_starSet (μ : Measure X) [IsFiniteMeasure μ]
    (hsat : U.IsDirectedSaturated ℕ X) {A : Set (Germ (U : Filter I) X)}
    (hA : MeasurableSet[sMeasurableSpace U {s : Set X | MeasurableSet s}] A) :
    loebMeasure U isSetAlgebra_measurableSet (PaperLib.MeasureTheory.Measure.toAddContent μ)
        (measure_ne_top μ Set.univ) hsat A =
      ⨅ (B : Set X) (_ : MeasurableSet B) (_ : A ⊆ U.starSet B), μ B := by
  let μL := loebMeasure U isSetAlgebra_measurableSet
    (PaperLib.MeasureTheory.Measure.toAddContent μ) (measure_ne_top μ Set.univ) hsat
  refine le_antisymm ?_ ?_
  · refine le_iInf fun _ ↦ le_iInf fun hB ↦ le_iInf fun hAB ↦
      loebMeasure_le_measure_of_subset_starSet U μ hsat hB hAB
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    obtain ⟨B₁, B₂, hB₁, hB₂, h1, h2, hμ_diff⟩ :=
      exists_starSet_subset_subset_starSet_of_sMeasurable U μ hA
        (by exact_mod_cast hε : (0 : ℝ≥0∞) < ε)
    have hL₁ : μ B₁ ≤ μL A := measure_le_loebMeasure_of_starSet_subset U μ hsat hB₁ h1
    have hinf_le : (⨅ (B : Set X) (_ : MeasurableSet B) (_ : A ⊆ U.starSet B), μ B) ≤ μ B₂ :=
      iInf_le_of_le B₂ (iInf_le_of_le hB₂ (iInf_le_of_le h2 le_rfl))
    exact hinf_le.trans ((measure_le_add_of_sdiff_lt μ hμ_diff).trans (add_le_add hL₁ le_rfl))

/-- **Henson–Wattenberg (1981), inner star approximation**: for every $A \in \mathcal{A}_S$,
$\mu_L(A) = \sup\{\mu(B) \mid {}^*B \subseteq A,\; B \in \mathcal{A}\}$. -/
theorem loebMeasure_eq_iSup_starSet (μ : Measure X) [IsFiniteMeasure μ]
    (hsat : U.IsDirectedSaturated ℕ X) {A : Set (Germ (U : Filter I) X)}
    (hA : MeasurableSet[sMeasurableSpace U {s : Set X | MeasurableSet s}] A) :
    loebMeasure U isSetAlgebra_measurableSet (PaperLib.MeasureTheory.Measure.toAddContent μ)
        (measure_ne_top μ Set.univ) hsat A =
      ⨆ (B : Set X) (_ : MeasurableSet B) (_ : U.starSet B ⊆ A), μ B := by
  let μL := loebMeasure U isSetAlgebra_measurableSet
    (PaperLib.MeasureTheory.Measure.toAddContent μ) (measure_ne_top μ Set.univ) hsat
  refine le_antisymm ?_ ?_
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    obtain ⟨B₁, B₂, hB₁, hB₂, h1, h2, hμ_diff⟩ :=
      exists_starSet_subset_subset_starSet_of_sMeasurable U μ hA
        (by exact_mod_cast hε : (0 : ℝ≥0∞) < ε)
    have hL₂ : μL A ≤ μ B₂ := loebMeasure_le_measure_of_subset_starSet U μ hsat hB₂ h2
    have hB₁_le : μ B₁ ≤ ⨆ (B : Set X) (_ : MeasurableSet B) (_ : U.starSet B ⊆ A), μ B :=
      le_iSup_of_le B₁ (le_iSup_of_le hB₁ (le_iSup_of_le h1 le_rfl))
    exact hL₂.trans ((measure_le_add_of_sdiff_lt μ hμ_diff).trans (add_le_add hB₁_le le_rfl))
  · refine iSup_le fun _ ↦ iSup_le fun hB ↦ iSup_le fun hBA ↦
      measure_le_loebMeasure_of_starSet_subset U μ hsat hB hBA

/-- **Henson–Wattenberg Theorem (1981)**: for every S-measurable set $A \in \mathcal{A}_S$ of a
countably additive finite measure space $(X, \mathcal{A}, \mu)$,
$\mu_L(A) = \inf\{\mu(B) : A \subseteq {}^*B,\, B \in \mathcal{A}\}
= \sup\{\mu(B) : {}^*B \subseteq A,\, B \in \mathcal{A}\} = \mu(A \cap X)$. -/
theorem hensonWattenberg_sMeasurable (μ : Measure X) [IsFiniteMeasure μ]
    (hsat : U.IsDirectedSaturated ℕ X) {A : Set (Germ (U : Filter I) X)}
    (hA : MeasurableSet[sMeasurableSpace U {s : Set X | MeasurableSet s}] A) :
    loebMeasure U isSetAlgebra_measurableSet (PaperLib.MeasureTheory.Measure.toAddContent μ)
          (measure_ne_top μ Set.univ) hsat A =
        ⨅ (B : Set X) (_ : MeasurableSet B) (_ : A ⊆ U.starSet B), μ B ∧
      loebMeasure U isSetAlgebra_measurableSet (PaperLib.MeasureTheory.Measure.toAddContent μ)
          (measure_ne_top μ Set.univ) hsat A =
        ⨆ (B : Set X) (_ : MeasurableSet B) (_ : U.starSet B ⊆ A), μ B ∧
      loebMeasure U isSetAlgebra_measurableSet (PaperLib.MeasureTheory.Measure.toAddContent μ)
          (measure_ne_top μ Set.univ) hsat A =
        μ {x : X | (x : Germ (U : Filter I) X) ∈ A} :=
  ⟨loebMeasure_eq_iInf_starSet U μ hsat hA, loebMeasure_eq_iSup_starSet U μ hsat hA,
    loebMeasure_eq_preimage_const U μ hsat hA⟩

/-- Corollary of the Henson–Wattenberg theorem: if an S-measurable set $A \in \mathcal{A}_S$
contains every standard point ${}^*x$ ($x \in X$), then $\mu_L(A) = \mu(X)$ and for every
$r < \mu(X)$ there exists $B \in \mathcal{A}$ with ${}^*B \subseteq A$ and $r < \mu(B)$. -/
theorem exists_starSet_subset_lt_of_sMeasurable_univ (μ : Measure X) [IsFiniteMeasure μ]
    (hsat : U.IsDirectedSaturated ℕ X) {A : Set (Germ (U : Filter I) X)}
    (hA : MeasurableSet[sMeasurableSpace U {s : Set X | MeasurableSet s}] A)
    (hstd : ∀ x : X, (x : Germ (U : Filter I) X) ∈ A)
    {r : ℝ≥0∞} (hr : r < μ Set.univ) :
    ∃ B : Set X, MeasurableSet B ∧ U.starSet B ⊆ A ∧ r < μ B := by
  have htrace : {x : X | (x : Germ (U : Filter I) X) ∈ A} = Set.univ :=
    Set.eq_univ_of_forall hstd
  have hsup : r < ⨆ (B : Set X) (_ : MeasurableSet B) (_ : U.starSet B ⊆ A), μ B := by
    rw [← loebMeasure_eq_iSup_starSet U μ hsat hA, loebMeasure_eq_preimage_const U μ hsat hA,
      htrace]
    exact hr
  rcases lt_iSup_iff.mp hsup with ⟨B, hB⟩
  rcases lt_iSup_iff.mp hB with ⟨hBm, hBA⟩
  rcases lt_iSup_iff.mp hBA with ⟨hsub, hμ⟩
  exact ⟨B, hBm, hsub, hμ⟩

end HensonWattenberg

/-! ### 4. Concrete Witnesses on `[0, 1]` and Finitely Additive Probability Content on `ℕ` -/

section Witnesses

/-- Non-vacuity witness for Loeb and S-measures on `ℝ` restricted to `[0, 1]` over `hyperfilter ℕ`,
together with an explicit non-star S-measurable union $\bigcup_n {}^*[0, 1 - 1/(n+1)]$ of measure
$1$ and strictly positive standard-trace approximation. -/
theorem exists_sMeasurable_lebesgue_unit_interval :
    let ν : Measure ℝ := (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)
    let U : Ultrafilter ℕ := hyperfilter ℕ
    let hsat : U.IsDirectedSaturated ℕ ℝ :=
      isDirectedSaturated_nat_of_le_cofinite hyperfilter_le_cofinite ℝ
    let A : Set (Germ (U : Filter ℕ) ℝ) :=
      ⋃ n : ℕ, U.starSet (Set.Icc (0 : ℝ) (1 - 1 / ((n : ℝ) + 1)))
    MeasurableSet[sMeasurableSpace U {s : Set ℝ | MeasurableSet s}] A ∧
      loebMeasure U isSetAlgebra_measurableSet (PaperLib.MeasureTheory.Measure.toAddContent ν)
        (measure_ne_top ν Set.univ) hsat A = 1 ∧
      sMeasure U isSetAlgebra_measurableSet (PaperLib.MeasureTheory.Measure.toAddContent ν)
        (measure_ne_top ν Set.univ) hsat A = 1 := by
  let ν : Measure ℝ := (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)
  have : IsFiniteMeasure ν := ⟨by simp [ν]⟩
  let U : Ultrafilter ℕ := hyperfilter ℕ
  let hsat : U.IsDirectedSaturated ℕ ℝ :=
    isDirectedSaturated_nat_of_le_cofinite hyperfilter_le_cofinite ℝ
  let B : ℕ → Set ℝ := fun n ↦ Set.Icc (0 : ℝ) (1 - 1 / ((n : ℝ) + 1))
  let A : Set (Germ (U : Filter ℕ) ℝ) := ⋃ n : ℕ, U.starSet (B n)
  have hB_meas : ∀ n : ℕ, MeasurableSet (B n) := fun _ ↦ measurableSet_Icc
  have hA_meas : MeasurableSet[sMeasurableSpace U {s : Set ℝ | MeasurableSet s}] A :=
    MeasurableSet.iUnion fun n ↦ measurableSet_starSet_sMeasurableSpace U (hB_meas n)
  have htrace : {x : ℝ | (x : Germ (U : Filter ℕ) ℝ) ∈ A} = Set.Ico (0 : ℝ) 1 := by
    ext x
    simp only [Set.mem_ofPred_eq, A, Set.mem_iUnion, U.const_mem_starSet, B, Set.mem_Icc,
      Set.mem_Ico]
    constructor
    · rintro ⟨n, hx0, hxn⟩
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      exact ⟨hx0, by linarith⟩
    · rintro ⟨hx0, hx1⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hx1)
      exact ⟨n, hx0, by linarith⟩
  have hν_trace : ν {x : ℝ | (x : Germ (U : Filter ℕ) ℝ) ∈ A} = 1 := by
    rw [htrace]
    have hsub : Set.Ico (0 : ℝ) 1 ∩ Set.Icc (0 : ℝ) 1 = Set.Ico (0 : ℝ) 1 :=
      Set.inter_eq_left.mpr Set.Ico_subset_Icc_self
    simp [ν, Measure.restrict_apply measurableSet_Ico, hsub, Real.volume_Ico]
  refine ⟨hA_meas, ?_, ?_⟩
  · rw [loebMeasure_eq_preimage_const U ν hsat hA_meas, hν_trace]
  · rw [sMeasure_apply_of_measurableSet U isSetAlgebra_measurableSet
      (PaperLib.MeasureTheory.Measure.toAddContent ν) (measure_ne_top ν Set.univ) hsat hA_meas,
      loebMeasure_eq_preimage_const U ν hsat hA_meas, hν_trace]

/-- Non-vacuity witness on a purely finitely additive probability content on `ℕ`: the Loeb
measure of `hyperfilter ℕ`'s `0`-`1` finitely additive content is a genuine countably additive
probability measure agreeing with the original content on all star-extensions. -/
theorem exists_loebMeasure_purelyFinitelyAdditive_nat :
    let hUniv : IsSetAlgebra (Set.univ : Set (Set ℕ)) :=
      ⟨Set.mem_univ _, fun _ _ ↦ Set.mem_univ _, fun _ _ _ _ ↦ Set.mem_univ _⟩
    ∃ (μ : AddContent ℝ≥0∞ (Set.univ : Set (Set ℕ))) (hfin : μ Set.univ ≠ ∞),
      μ Set.univ = 1 ∧ (∀ n : ℕ, μ {n} = 0) ∧
        let U : Ultrafilter ℕ := hyperfilter ℕ
        let hsat : U.IsDirectedSaturated ℕ ℕ :=
          isDirectedSaturated_nat_of_le_cofinite hyperfilter_le_cofinite ℕ
        @IsProbabilityMeasure (Germ (U : Filter ℕ) ℕ)
          (loebMeasurableSpace U Set.univ)
          (loebMeasure U hUniv μ hfin hsat) ∧
        ∀ S : Set ℕ, loebMeasure U hUniv μ hfin hsat (U.starSet S) = μ S := by
  classical
  let hUniv : IsSetAlgebra (Set.univ : Set (Set ℕ)) :=
    ⟨Set.mem_univ _, fun _ _ ↦ Set.mem_univ _, fun _ _ _ _ ↦ Set.mem_univ _⟩
  let U₀ : Ultrafilter ℕ := hyperfilter ℕ
  let f : Set ℕ → ℝ≥0∞ := fun s ↦ if s ∈ U₀ then 1 else 0
  let μ : AddContent ℝ≥0∞ (Set.univ : Set (Set ℕ)) :=
    isSetRing_univ.addContent_of_union f (by simp [f]) (fun {s t} _ _ hst ↦ by
      by_cases hs : s ∈ U₀ <;> by_cases ht : t ∈ U₀
      · exfalso
        have hinter : s ∩ t ∈ U₀ := Filter.inter_mem hs ht
        rw [hst.inter_eq] at hinter
        exact U₀.empty_notMem hinter
      all_goals simp [f, hs, ht, show s ∪ t ∈ U₀ ↔ s ∈ U₀ ∨ t ∈ U₀ from Ultrafilter.union_mem_iff])
  have hμ_univ : μ Set.univ = 1 := by
    change (if Set.univ ∈ U₀ then (1 : ℝ≥0∞) else 0) = 1
    exact ite_eq_left_iff.mpr fun h ↦ absurd U₀.univ_mem h
  have hμ_fin : μ Set.univ ≠ ∞ := by rw [hμ_univ]; exact ENNReal.one_ne_top
  have hμ_sing : ∀ n : ℕ, μ {n} = 0 := fun n ↦ by
    change (if ({n} : Set ℕ) ∈ U₀ then (1 : ℝ≥0∞) else 0) = 0
    exact ite_eq_right_iff.mpr fun h ↦
      absurd h (Filter.notMem_hyperfilter_of_finite (Set.finite_singleton n))
  let hsat : U₀.IsDirectedSaturated ℕ ℕ :=
    isDirectedSaturated_nat_of_le_cofinite hyperfilter_le_cofinite ℕ
  refine ⟨μ, hμ_fin, hμ_univ, hμ_sing, ?_, fun S ↦ ?_⟩
  · exact isProbabilityMeasure_loebMeasure U₀ hUniv μ hμ_univ hsat
  · exact loebMeasure_starSet U₀ hUniv μ hμ_fin hsat (Set.mem_univ S)

end Witnesses

end PaperLib.Ultrafilter
