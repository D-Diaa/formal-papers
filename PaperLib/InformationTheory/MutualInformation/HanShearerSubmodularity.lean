/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.Entropy.Polymatroid
public import PaperLib.InformationTheory.Entropy.Conditional
public import PaperLib.InformationTheory.Entropy.Shannon

/-!
# Han's Inequality, Shearer's Lemma, and Entropic Submodularity

Coordinate-subset joint Shannon entropy on discrete probability mass functions without ambient
measurable-space structure, Fujishige's three entropic polymatroid axioms with the exact
conditional mutual information submodularity identity, Han's monotone decreasing normalized
slice-entropy inequality, the Chung–Graham–Frankl–Shearer fractional-covering entropy lemma, and
combinatorial and fractional Loomis–Whitney projection bounds.

## Main definitions

* `PaperLib.InformationTheory.MutualInfoChain.pmfSubsetEntropy`,
  `PaperLib.InformationTheory.MutualInfoChain.coordSubsetEntropy`: product-law and
  coordinate-subset joint Shannon entropies.
* `PaperLib.InformationTheory.MutualInfoChain.normalizedSliceEntropy`: normalized $k$-slice
  average entropy.

## Main results

* `PaperLib.InformationTheory.MutualInfoChain.coordSubsetEntropy_eq_subsetEntropyReal`,
  `PaperLib.InformationTheory.MutualInfoChain.coordSubsetEntropy_eq_subsetEntropyRVReal`:
  measure-theoretic bridges.
* `PaperLib.InformationTheory.MutualInfoChain.subsetEntropy_empty`,
  `PaperLib.InformationTheory.MutualInfoChain.subsetEntropy_mono`,
  `PaperLib.InformationTheory.MutualInfoChain.subsetEntropy_union_add_inter_eq`,
  `PaperLib.InformationTheory.MutualInfoChain.subsetEntropy_submodular`,
  `PaperLib.InformationTheory.MutualInfoChain.subsetEntropy_isPolymatroid_submodular`:
  Fujishige's entropic polymatroid axioms and exact conditional mutual information identity.
* `PaperLib.InformationTheory.MutualInfoChain.hanInequality_step`,
  `PaperLib.InformationTheory.MutualInfoChain.hanInequality_normalized_subsetEntropy`,
  `PaperLib.InformationTheory.MutualInfoChain.hanInequality_univ_le_leaveOneOut`: Han's
  normalized slice-entropy inequalities.
* `PaperLib.InformationTheory.MutualInfoChain.shearerWeightedEntropy_le`,
  `PaperLib.InformationTheory.MutualInfoChain.shearerUniformEntropy_le_div`,
  `PaperLib.InformationTheory.MutualInfoChain.shearerEntropyLemma_and_loomisWhitney`: Shearer's
  fractional-cover entropy lemma and Loomis–Whitney projection bounds.

## Implementation notes

All results are proved under standard Lean axioms by bridging `coordSubsetEntropy` to
`InformationTheory.subsetEntropyReal`, `InformationTheory.IsPolymatroidRank`, and
`InformationTheory.condMutualInfoRVReal` via discrete measurable-space structures on the finite
coordinate alphabets.

## References

* T. S. Han, *Nonnegative entropy measures of multivariate symmetric correlations* (1978),
  *Information and Control* 36, no. 2, 133–156, doi:10.1016/s0019-9958(78)90275-9.
* S. Fujishige, *Polymatroidal dependence structure of a set of random variables* (1978),
  *Information and Control* 39, no. 1, 55–72, doi:10.1016/s0019-9958(78)91063-x.
* F. R. K. Chung, R. L. Graham, P. Frankl, and J. B. Shearer, *Some intersection theorems for
  ordered sets and graphs* (1986), *Journal of Combinatorial Theory, Series A* 43, no. 1, 23–37,
  doi:10.1016/0097-3165(86)90019-1.
* T. M. Cover and J. A. Thomas, *Elements of Information Theory* (2006), 2nd ed.,
  Wiley-Interscience, Hoboken, NJ, doi:10.1002/047174882x, ISBN 978-0-471-24195-9.
* I. Csiszár and J. Körner, *Information Theory: Coding Theorems for Discrete Memoryless Systems*
  (2011), 2nd ed., Cambridge University Press, ISBN 978-0-521-19681-9.
-/

public section

noncomputable section

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory InformationTheory

namespace PaperLib.InformationTheory.MutualInfoChain

/-! ### Joint-entropy set functions on probability mass functions and random variables -/

section SubsetEntropyDefs

private lemma pmfShannonEntropyReal_fintype_congr {Y : Type*} (inst₁ inst₂ : Fintype Y)
    (p : PMF Y) :
    @pmfShannonEntropyReal Y inst₁ p = @pmfShannonEntropyReal Y inst₂ p := by
  rw [@pmfShannonEntropyReal_def Y inst₁, @pmfShannonEntropyReal_def Y inst₂]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext y
  simp [@Finset.mem_univ Y inst₁, @Finset.mem_univ Y inst₂]

private lemma measurable_finset_restrict {I : Type*} {X : I → Type*}
    [∀ i, MeasurableSpace (X i)] (S : Finset I) :
    Measurable (S.restrict : (∀ i : I, X i) → (∀ i : S, X i)) :=
  measurable_pi_iff.mpr fun (i : ↥S) ↦ measurable_pi_apply i.1

/-- Real-valued joint Shannon entropy `H(X_S)` of the coordinate projection
`S.restrict : (∀ i : I, X i) → (∀ i : S, X i)` under a probability mass function `p` on the
product space `∀ i : I, X i`. -/
@[expose] def pmfSubsetEntropy {I : Type*} {X : I → Type*} [∀ i, Fintype (X i)]
    (p : PMF (∀ i : I, X i)) (S : Finset I) : ℝ := by
  classical exact pmfShannonEntropyReal (p.map S.restrict)

/-- Definitional unfolding of `pmfSubsetEntropy`. -/
lemma pmfSubsetEntropy_def {I : Type*} {X : I → Type*} [∀ i, Fintype (X i)]
    (p : PMF (∀ i : I, X i)) (S : Finset I) :
    pmfSubsetEntropy p S = by classical exact pmfShannonEntropyReal (p.map S.restrict) := rfl

/-- When `[DecidableEq I]` is in scope, `pmfSubsetEntropy p S` equals
`pmfShannonEntropyReal (p.map S.restrict)`. -/
theorem pmfSubsetEntropy_eq_pmfShannonEntropyReal {I : Type*} [DecidableEq I] {X : I → Type*}
    [∀ i, Fintype (X i)] (p : PMF (∀ i : I, X i)) (S : Finset I) :
    pmfSubsetEntropy p S = pmfShannonEntropyReal (p.map S.restrict) := by
  rw [pmfSubsetEntropy_def]
  exact pmfShannonEntropyReal_fintype_congr _ _ (p.map S.restrict)

/-- Bridge from `pmfSubsetEntropy` to measure-theoretic `subsetEntropyReal`. -/
theorem pmfSubsetEntropy_eq_subsetEntropyReal {I : Type*} {X : I → Type*}
    [∀ i, Fintype (X i)] [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSingletonClass (X i)]
    (p : PMF (∀ i : I, X i)) (S : Finset I) :
    pmfSubsetEntropy p S = subsetEntropyReal p.toMeasure S := by
  classical
  rw [pmfSubsetEntropy_eq_pmfShannonEntropyReal, subsetEntropyReal_eq_shannonEntropyReal,
    PMF.toMeasure_map _ p (measurable_finset_restrict S), shannonEntropyReal_toMeasure]

/-- Nonnegativity of `pmfSubsetEntropy`. -/
theorem pmfSubsetEntropy_nonneg {I : Type*} {X : I → Type*} [∀ i, Fintype (X i)]
    (p : PMF (∀ i : I, X i)) (S : Finset I) : 0 ≤ pmfSubsetEntropy p S := by
  classical
  rw [pmfSubsetEntropy_eq_pmfShannonEntropyReal]
  exact pmfShannonEntropyReal_nonneg _

/-- Joint Shannon entropy of the empty coordinate subset vanishes. -/
@[simp, grind =] theorem pmfSubsetEntropy_empty {I : Type*} {X : I → Type*} [∀ i, Fintype (X i)]
    (p : PMF (∀ i : I, X i)) : pmfSubsetEntropy p ∅ = 0 := by
  classical
  let _ : ∀ i, MeasurableSpace (X i) := fun _ ↦ ⊤
  have _ : ∀ i, MeasurableSingletonClass (X i) := fun _ ↦ ⟨fun _ ↦ trivial⟩
  rw [pmfSubsetEntropy_eq_subsetEntropyReal, subsetEntropyReal_empty]

/-- On a finite index type `I`, `pmfSubsetEntropy p Finset.univ` equals
`pmfShannonEntropyReal p`. -/
@[simp, grind =] theorem pmfSubsetEntropy_univ {I : Type*} [DecidableEq I] [Fintype I]
    {X : I → Type*} [∀ i, Fintype (X i)] (p : PMF (∀ i : I, X i)) :
    pmfSubsetEntropy p Finset.univ = pmfShannonEntropyReal p := by
  rw [pmfSubsetEntropy_eq_pmfShannonEntropyReal]
  have hinj : Function.Injective ((Finset.univ : Finset I).restrict (π := X)) := by
    intro f g h
    funext i
    exact congrFun h ⟨i, Finset.mem_univ i⟩
  exact pmfShannonEntropyReal_map_of_injective p hinj

/-- Real-valued joint Shannon entropy `H(U_S)` of the coordinate tuple `(U_i)_{i ∈ S}` under a
probability mass function `P : PMF Ω`, defined directly without ambient measurable-space
assumptions on `Ω`. -/
@[expose] def coordSubsetEntropy {Ω I : Type*} {X : I → Type*} [∀ i, Fintype (X i)]
    (P : PMF Ω) (U : ∀ i : I, Ω → X i) (S : Finset I) : ℝ := by
  classical exact pmfShannonEntropyReal (P.map fun ω (i : S) ↦ U i.1 ω)

/-- Definitional unfolding of `coordSubsetEntropy`. -/
lemma coordSubsetEntropy_def {Ω I : Type*} {X : I → Type*} [∀ i, Fintype (X i)]
    (P : PMF Ω) (U : ∀ i : I, Ω → X i) (S : Finset I) :
    coordSubsetEntropy P U S =
      by classical exact pmfShannonEntropyReal (P.map fun ω (i : S) ↦ U i.1 ω) := rfl

/-- When `[DecidableEq I]` is in scope, `coordSubsetEntropy P U S` equals
`pmfShannonEntropyReal (P.map fun ω (i : S) ↦ U i.1 ω)`. -/
theorem coordSubsetEntropy_eq_pmfShannonEntropyReal {Ω I : Type*} [DecidableEq I]
    {X : I → Type*} [∀ i, Fintype (X i)] (P : PMF Ω) (U : ∀ i : I, Ω → X i) (S : Finset I) :
    coordSubsetEntropy P U S = pmfShannonEntropyReal (P.map fun ω (i : S) ↦ U i.1 ω) := by
  rw [coordSubsetEntropy_def]
  exact pmfShannonEntropyReal_fintype_congr _ _ _

/-- `coordSubsetEntropy P U S` equals `pmfSubsetEntropy` of the joint pushforward law
`P.map fun ω i ↦ U i ω`. -/
theorem coordSubsetEntropy_eq_pmfSubsetEntropy_map {Ω I : Type*} {X : I → Type*}
    [∀ i, Fintype (X i)] (P : PMF Ω) (U : ∀ i : I, Ω → X i) (S : Finset I) :
    coordSubsetEntropy P U S = pmfSubsetEntropy (P.map fun ω i ↦ U i ω) S := by
  classical
  rw [coordSubsetEntropy_eq_pmfShannonEntropyReal, pmfSubsetEntropy_eq_pmfShannonEntropyReal,
    PMF.map_comp]
  rfl

/-- Bridge from `coordSubsetEntropy` to `InformationTheory.subsetEntropyReal` on the joint law
`(P.map fun ω i ↦ U i ω).toMeasure`. -/
theorem coordSubsetEntropy_eq_subsetEntropyReal {Ω I : Type*} {X : I → Type*}
    [∀ i, Fintype (X i)] [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSingletonClass (X i)]
    (P : PMF Ω) (U : ∀ i : I, Ω → X i) (S : Finset I) :
    coordSubsetEntropy P U S = subsetEntropyReal (P.map fun ω i ↦ U i ω).toMeasure S := by
  rw [coordSubsetEntropy_eq_pmfSubsetEntropy_map, pmfSubsetEntropy_eq_subsetEntropyReal]

/-- Bridge from `coordSubsetEntropy` to `InformationTheory.subsetEntropyRVReal` for measurable
random variables `U` under `P.toMeasure`. -/
theorem coordSubsetEntropy_eq_subsetEntropyRVReal {Ω I : Type*} [MeasurableSpace Ω]
    {X : I → Type*} [∀ i, Fintype (X i)] [∀ i, MeasurableSpace (X i)]
    [∀ i, MeasurableSingletonClass (X i)] (P : PMF Ω) {U : ∀ i : I, Ω → X i}
    (hU : ∀ i, Measurable (U i)) (S : Finset I) :
    coordSubsetEntropy P U S = subsetEntropyRVReal U P.toMeasure S := by
  rw [coordSubsetEntropy_eq_subsetEntropyReal, subsetEntropyRVReal_eq_subsetEntropyReal_map hU,
    PMF.toMeasure_map _ P (measurable_pi_iff.mpr hU)]

/-- Nonnegativity of `coordSubsetEntropy`. -/
theorem coordSubsetEntropy_nonneg {Ω I : Type*} {X : I → Type*} [∀ i, Fintype (X i)]
    (P : PMF Ω) (U : ∀ i : I, Ω → X i) (S : Finset I) : 0 ≤ coordSubsetEntropy P U S := by
  rw [coordSubsetEntropy_eq_pmfSubsetEntropy_map]
  exact pmfSubsetEntropy_nonneg _ S

/-- Joint Shannon entropy of the empty coordinate subset vanishes. -/
@[simp, grind =] theorem coordSubsetEntropy_empty {Ω I : Type*} {X : I → Type*}
    [∀ i, Fintype (X i)] (P : PMF Ω) (U : ∀ i : I, Ω → X i) :
    coordSubsetEntropy P U ∅ = 0 := by
  rw [coordSubsetEntropy_eq_pmfSubsetEntropy_map, pmfSubsetEntropy_empty]

/-- On a finite index type `I`, `coordSubsetEntropy P U Finset.univ` equals the joint Shannon
entropy `pmfShannonEntropyReal (P.map fun ω i ↦ U i ω)`. -/
@[simp, grind =] theorem coordSubsetEntropy_univ {Ω I : Type*} [DecidableEq I] [Fintype I]
    {X : I → Type*} [∀ i, Fintype (X i)] (P : PMF Ω) (U : ∀ i : I, Ω → X i) :
    coordSubsetEntropy P U Finset.univ = pmfShannonEntropyReal (P.map fun ω i ↦ U i ω) := by
  rw [coordSubsetEntropy_eq_pmfSubsetEntropy_map, pmfSubsetEntropy_univ]

/-- Singleton coordinate subset entropy equals the marginal entropy
`pmfShannonEntropyReal (P.map (U i))`. -/
theorem coordSubsetEntropy_singleton {Ω I : Type*} {X : I → Type*} [∀ i, Fintype (X i)]
    (P : PMF Ω) (U : ∀ i : I, Ω → X i) (i : I) :
    coordSubsetEntropy P U {i} = pmfShannonEntropyReal (P.map (U i)) := by
  classical
  rw [coordSubsetEntropy_eq_pmfShannonEntropyReal]
  let e : (∀ j : ({i} : Finset I), X j) → X i := fun f ↦ f ⟨i, Finset.mem_singleton_self i⟩
  have he_inj : Function.Injective e := by
    intro f g h
    funext ⟨j, hj⟩
    rcases Finset.mem_singleton.mp hj with rfl
    exact h
  have hmap : (P.map fun ω (j : ({i} : Finset I)) ↦ U j.1 ω).map e = P.map (U i) := by
    rw [PMF.map_comp]
    rfl
  rw [← pmfShannonEntropyReal_map_of_injective _ he_inj, hmap]

end SubsetEntropyDefs

/-! ### Fujishige's three entropic polymatroid axioms -/

section FujishigePolymatroid

/-- Normalization axiom of entropic polymatroids: `H(U_∅) = 0`. -/
theorem subsetEntropy_empty {Ω I : Type*} {X : I → Type*} [∀ i, Fintype (X i)]
    (P : PMF Ω) (U : ∀ i : I, Ω → X i) : coordSubsetEntropy P U ∅ = 0 :=
  coordSubsetEntropy_empty P U

/-- Monotonicity axiom of entropic polymatroids: `S ⊆ T → H(U_S) ≤ H(U_T)`. -/
theorem subsetEntropy_mono {Ω I : Type*} {X : I → Type*} [∀ i, Fintype (X i)]
    (P : PMF Ω) (U : ∀ i : I, Ω → X i) {S T : Finset I} (hST : S ⊆ T) :
    coordSubsetEntropy P U S ≤ coordSubsetEntropy P U T := by
  let _ : ∀ i, MeasurableSpace (X i) := fun _ ↦ ⊤
  have _ : ∀ i, MeasurableSingletonClass (X i) := fun _ ↦ ⟨fun _ ↦ trivial⟩
  rw [coordSubsetEntropy_eq_subsetEntropyReal, coordSubsetEntropy_eq_subsetEntropyReal]
  exact subsetEntropyReal_mono _ hST

private def unionTripleEquiv {I : Type*} [DecidableEq I] {X : I → Type*} (S T : Finset I) :
    ((∀ i : ↥(S \ T), X i) × (∀ i : ↥(T \ S), X i)) × (∀ i : ↥(S ∩ T), X i) ≃
      (∀ i : ↥(S ∪ T), X i) where
  toFun x i :=
    if hS : i.1 ∈ S then
      if hT : i.1 ∈ T then x.2 ⟨i.1, Finset.mem_inter.mpr ⟨hS, hT⟩⟩
      else x.1.1 ⟨i.1, Finset.mem_sdiff.mpr ⟨hS, hT⟩⟩
    else x.1.2 ⟨i.1, Finset.mem_sdiff.mpr ⟨(Finset.mem_union.mp i.2).resolve_left hS, hS⟩⟩
  invFun f :=
    ((fun i ↦ f ⟨i.1, Finset.mem_union_left T (Finset.mem_sdiff.mp i.2).1⟩,
      fun i ↦ f ⟨i.1, Finset.mem_union_right S (Finset.mem_sdiff.mp i.2).1⟩),
     fun i ↦ f ⟨i.1, Finset.mem_union_left T (Finset.mem_inter.mp i.2).1⟩)
  left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ by
    ext1
    · ext1
      · ext ⟨i, hi⟩; obtain ⟨hS, hT⟩ := Finset.mem_sdiff.mp hi; simp [hS, hT]
      · ext ⟨i, hi⟩; simp [(Finset.mem_sdiff.mp hi).2]
    · ext ⟨i, hi⟩; obtain ⟨hS, hT⟩ := Finset.mem_inter.mp hi; simp [hS, hT]
  right_inv f := by
    ext ⟨i, _⟩
    by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;> simp [hS, hT]

private def sdiffInterPairEquiv {I : Type*} [DecidableEq I] {X : I → Type*} (S T : Finset I) :
    (∀ i : ↥(S \ T), X i) × (∀ i : ↥(S ∩ T), X i) ≃ (∀ i : ↥S, X i) where
  toFun x i :=
    if hT : i.1 ∈ T then x.2 ⟨i.1, Finset.mem_inter.mpr ⟨i.2, hT⟩⟩
    else x.1 ⟨i.1, Finset.mem_sdiff.mpr ⟨i.2, hT⟩⟩
  invFun f :=
    (fun i ↦ f ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩,
     fun i ↦ f ⟨i.1, (Finset.mem_inter.mp i.2).1⟩)
  left_inv := fun ⟨_, _⟩ ↦ by
    ext1
    · ext ⟨i, hi⟩; simp [(Finset.mem_sdiff.mp hi).2]
    · ext ⟨i, hi⟩; simp [(Finset.mem_inter.mp hi).2]
  right_inv f := by
    ext ⟨i, _⟩
    by_cases hT : i ∈ T <;> simp [hT]

/-- **Exact conditional mutual information submodularity identity**: for measurable coordinate
random variables `U` under `P : PMF Ω` and finite coordinate subsets `S, T : Finset I`,
`H(U_S) + H(U_T) - H(U_{S ∪ T}) - H(U_{S ∩ T}) = I(U_{S \ T}; U_{T \ S} | U_{S ∩ T})`. -/
theorem subsetEntropy_union_add_inter_eq {Ω I : Type*} [MeasurableSpace Ω] [DecidableEq I]
    {X : I → Type*} [∀ i, Fintype (X i)] [∀ i, MeasurableSpace (X i)]
    [∀ i, MeasurableSingletonClass (X i)] (P : PMF Ω) {U : ∀ i : I, Ω → X i}
    (hU : ∀ i, Measurable (U i)) (S T : Finset I) :
    coordSubsetEntropy P U S + coordSubsetEntropy P U T -
        coordSubsetEntropy P U (S ∪ T) - coordSubsetEntropy P U (S ∩ T) =
      condMutualInfoRVReal
        (fun ω (i : ↥(S \ T)) ↦ U i.1 ω)
        (fun ω (i : ↥(T \ S)) ↦ U i.1 ω)
        (fun ω (i : ↥(S ∩ T)) ↦ U i.1 ω)
        P.toMeasure := by
  let fS : Ω → ∀ i : ↥(S \ T), X i := fun ω i ↦ U i.1 ω
  let fT : Ω → ∀ i : ↥(T \ S), X i := fun ω i ↦ U i.1 ω
  let fI : Ω → ∀ i : ↥(S ∩ T), X i := fun ω i ↦ U i.1 ω
  have hfS : Measurable fS := measurable_pi_iff.mpr fun i ↦ hU i.1
  have hfT : Measurable fT := measurable_pi_iff.mpr fun i ↦ hU i.1
  have hfI : Measurable fI := measurable_pi_iff.mpr fun i ↦ hU i.1
  rw [condMutualInfoRVReal_eq_joint hfS.aemeasurable hfT.aemeasurable hfI.aemeasurable]
  have hS_eq : coordSubsetEntropy P U S =
    shannonEntropyRVReal (fun ω ↦ (fS ω, fI ω)) P.toMeasure := by
    rw [coordSubsetEntropy_eq_subsetEntropyRVReal P hU S,
      subsetEntropyRVReal_eq_shannonEntropyRVReal]
    let eS : (∀ i : ↥(S \ T), X i) × (∀ i : ↥(S ∩ T), X i) ≃ᵐ (∀ i : ↥S, X i) :=
      ⟨sdiffInterPairEquiv S T, Measurable.of_discrete, Measurable.of_discrete⟩
    have hcomp : (fun ω (i : ↥S) ↦ U i.1 ω) = eS ∘ (fun ω ↦ (fS ω, fI ω)) := by
      funext ω; ext ⟨i, hi⟩
      change U i ω = if i ∈ T then U i ω else U i ω
      split_ifs <;> rfl
    rw [hcomp]
    exact shannonEntropyRVReal_comp_equiv eS (hfS.prodMk hfI).aemeasurable
  have hT_eq : coordSubsetEntropy P U T =
    shannonEntropyRVReal (fun ω ↦ (fT ω, fI ω)) P.toMeasure := by
    rw [coordSubsetEntropy_eq_subsetEntropyRVReal P hU T,
      subsetEntropyRVReal_eq_shannonEntropyRVReal]
    let eInter : (∀ i : ↥(S ∩ T), X i) ≃ (∀ i : ↥(T ∩ S), X i) :=
      { toFun := fun g i ↦ g ⟨i.1, Finset.inter_comm T S ▸ i.2⟩
        invFun := fun g i ↦ g ⟨i.1, Finset.inter_comm S T ▸ i.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    let eT : (∀ i : ↥(T \ S), X i) × (∀ i : ↥(S ∩ T), X i) ≃ᵐ (∀ i : ↥T, X i) :=
      ⟨(Equiv.prodCongr (Equiv.refl _) eInter).trans (sdiffInterPairEquiv T S),
        Measurable.of_discrete, Measurable.of_discrete⟩
    have hcomp : (fun ω (i : ↥T) ↦ U i.1 ω) = eT ∘ (fun ω ↦ (fT ω, fI ω)) := by
      funext ω; ext ⟨i, hi⟩
      change U i ω = if i ∈ S then U i ω else U i ω
      split_ifs <;> rfl
    rw [hcomp]
    exact shannonEntropyRVReal_comp_equiv eT (hfT.prodMk hfI).aemeasurable
  have hU_eq : coordSubsetEntropy P U (S ∪ T) =
      shannonEntropyRVReal (fun ω ↦ ((fS ω, fT ω), fI ω)) P.toMeasure := by
    rw [coordSubsetEntropy_eq_subsetEntropyRVReal P hU (S ∪ T),
      subsetEntropyRVReal_eq_shannonEntropyRVReal]
    let eU : ((∀ i : ↥(S \ T), X i) × (∀ i : ↥(T \ S), X i)) × (∀ i : ↥(S ∩ T), X i) ≃ᵐ
        (∀ i : ↥(S ∪ T), X i) :=
      ⟨unionTripleEquiv S T, Measurable.of_discrete, Measurable.of_discrete⟩
    have hcomp : (fun ω (i : ↥(S ∪ T)) ↦ U i.1 ω) = eU ∘ (fun ω ↦ ((fS ω, fT ω), fI ω)) := by
      funext ω; ext ⟨i, hi⟩
      change U i ω = if i ∈ S then (if i ∈ T then U i ω else U i ω) else U i ω
      split_ifs <;> rfl
    rw [hcomp]
    exact shannonEntropyRVReal_comp_equiv eU ((hfS.prodMk hfT).prodMk hfI).aemeasurable
  have hI_eq : coordSubsetEntropy P U (S ∩ T) = shannonEntropyRVReal fI P.toMeasure := by
    rw [coordSubsetEntropy_eq_subsetEntropyRVReal P hU (S ∩ T),
      subsetEntropyRVReal_eq_shannonEntropyRVReal]
  rw [hS_eq, hT_eq, hU_eq, hI_eq]

/-- Submodularity (strong subadditivity) of coordinate-subset joint Shannon entropy:
`H(U_{S ∪ T}) + H(U_{S ∩ T}) ≤ H(U_S) + H(U_T)`. -/
theorem subsetEntropy_submodular {Ω I : Type*} [DecidableEq I] {X : I → Type*}
    [∀ i, Fintype (X i)] (P : PMF Ω) (U : ∀ i : I, Ω → X i) (S T : Finset I) :
    coordSubsetEntropy P U (S ∪ T) + coordSubsetEntropy P U (S ∩ T) ≤
      coordSubsetEntropy P U S + coordSubsetEntropy P U T := by
  let _ : ∀ i, MeasurableSpace (X i) := fun _ ↦ ⊤
  have _ : ∀ i, MeasurableSingletonClass (X i) := fun _ ↦ ⟨fun _ ↦ trivial⟩
  rw [coordSubsetEntropy_eq_subsetEntropyReal, coordSubsetEntropy_eq_subsetEntropyReal,
    coordSubsetEntropy_eq_subsetEntropyReal, coordSubsetEntropy_eq_subsetEntropyReal]
  exact subsetEntropyReal_submodular _ S T

/-- Fujishige's entropic polymatroid theorem for `pmfSubsetEntropy`. -/
theorem isPolymatroidRank_pmfSubsetEntropy {I : Type*} [DecidableEq I] {X : I → Type*}
    [∀ i, Fintype (X i)] (p : PMF (∀ i : I, X i)) :
    IsPolymatroidRank (pmfSubsetEntropy p) := by
  let _ : ∀ i, MeasurableSpace (X i) := fun _ ↦ ⊤
  have _ : ∀ i, MeasurableSingletonClass (X i) := fun _ ↦ ⟨fun _ ↦ trivial⟩
  have heq : pmfSubsetEntropy p = subsetEntropyReal p.toMeasure :=
    funext fun S ↦ pmfSubsetEntropy_eq_subsetEntropyReal p S
  rw [heq]
  exact isPolymatroidRank_subsetEntropyReal p.toMeasure

/-- Fujishige's entropic polymatroid theorem for `coordSubsetEntropy`. -/
theorem isPolymatroidRank_coordSubsetEntropy {Ω I : Type*} [DecidableEq I] {X : I → Type*}
    [∀ i, Fintype (X i)] (P : PMF Ω) (U : ∀ i : I, Ω → X i) :
    IsPolymatroidRank (coordSubsetEntropy P U) :=
  ⟨subsetEntropy_empty P U, fun _ _ hST ↦ subsetEntropy_mono P U hST,
    subsetEntropy_submodular P U⟩

/-- **Fujishige's Three Entropic Polymatroid Axioms**: the coordinate-subset joint Shannon entropy
`coordSubsetEntropy P U` is a polymatroid rank function, satisfying normalization on `∅`,
monotonicity under subset inclusion, and submodularity. -/
theorem subsetEntropy_isPolymatroid_submodular {Ω I : Type*} [DecidableEq I] {X : I → Type*}
    [∀ i, Fintype (X i)] (P : PMF Ω) (U : ∀ i : I, Ω → X i) :
    IsPolymatroidRank (coordSubsetEntropy P U) ∧
      coordSubsetEntropy P U ∅ = 0 ∧
      Monotone (coordSubsetEntropy P U) ∧
      ∀ S T : Finset I,
        coordSubsetEntropy P U (S ∪ T) + coordSubsetEntropy P U (S ∩ T) ≤
          coordSubsetEntropy P U S + coordSubsetEntropy P U T := by
  have hpoly := isPolymatroidRank_coordSubsetEntropy P U
  exact ⟨hpoly, hpoly.map_empty, hpoly.mono, hpoly.submodular⟩

end FujishigePolymatroid

/-! ### Han's monotone decreasing normalized slice-entropy inequality -/

section HanInequality

/-- Normalized $k$-slice average joint entropy
`\overline{H}_k(U) = \binom{|I|}{k}^{-1} \sum_{|S| = k} H(U_S) / k`. -/
@[expose] def normalizedSliceEntropy {Ω I : Type*} [Fintype I] {X : I → Type*}
    [∀ i, Fintype (X i)] (P : PMF Ω) (U : ∀ i : I, Ω → X i) (k : ℕ) : ℝ :=
  polymatroidSubsetAvg (coordSubsetEntropy P U) k

/-- Definitional unfolding of `normalizedSliceEntropy`. -/
lemma normalizedSliceEntropy_def {Ω I : Type*} [Fintype I] {X : I → Type*} [∀ i, Fintype (X i)]
    (P : PMF Ω) (U : ∀ i : I, Ω → X i) (k : ℕ) :
    normalizedSliceEntropy P U k = polymatroidSubsetAvg (coordSubsetEntropy P U) k := rfl

/-- Explicit binomial-average formula for `normalizedSliceEntropy`. -/
theorem normalizedSliceEntropy_eq_div {Ω I : Type*} [Fintype I] {X : I → Type*}
    [∀ i, Fintype (X i)] (P : PMF Ω) (U : ∀ i : I, Ω → X i) (k : ℕ) :
    normalizedSliceEntropy P U k =
      (∑ S ∈ (Finset.univ : Finset I).powersetCard k,
          coordSubsetEntropy P U S / (k : ℝ)) /
        (Nat.choose (Fintype.card I) k : ℝ) :=
  rfl

/-- At `k = |I|`, `normalizedSliceEntropy P U |I|` equals `H(U_I) / |I|`. -/
@[simp, grind =] theorem normalizedSliceEntropy_card {Ω I : Type*} [Fintype I] {X : I → Type*}
    [∀ i, Fintype (X i)] (P : PMF Ω) (U : ∀ i : I, Ω → X i) :
    normalizedSliceEntropy P U (Fintype.card I) =
      coordSubsetEntropy P U Finset.univ / (Fintype.card I : ℝ) :=
  polymatroidSubsetAvg_card (coordSubsetEntropy P U)

/-- At `k = 1`, `normalizedSliceEntropy P U 1` equals the average marginal entropy
`(∑ i : I, H(U_{i})) / |I|`. -/
theorem normalizedSliceEntropy_one {Ω I : Type*} [Fintype I] {X : I → Type*}
    [∀ i, Fintype (X i)] (P : PMF Ω) (U : ∀ i : I, Ω → X i) :
    normalizedSliceEntropy P U 1 =
      (∑ i : I, coordSubsetEntropy P U {i}) / (Fintype.card I : ℝ) := by
  classical
  rw [normalizedSliceEntropy_eq_div, Nat.choose_one_right]
  congr 1
  simp only [Nat.cast_one, div_one]
  symm
  refine Finset.sum_nbij (fun i : I ↦ ({i} : Finset I)) ?_ ?_ ?_ ?_
  · intro i _
    simp
  · intro i _ j _ h
    exact Finset.singleton_injective h
  · intro S hS
    obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp (Finset.mem_powersetCard.mp hS).2
    exact ⟨i, Finset.mem_univ i, rfl⟩
  · intro _ _
    rfl

/-- At `k = |I| - 1` (for `1 ≤ |I|`), `normalizedSliceEntropy P U (|I| - 1)` equals the average
normalized leave-one-out entropy. -/
theorem normalizedSliceEntropy_card_pred {Ω I : Type*} [Fintype I] [DecidableEq I]
    (hI : 1 ≤ Fintype.card I) {X : I → Type*} [∀ i, Fintype (X i)]
    (P : PMF Ω) (U : ∀ i : I, Ω → X i) :
    normalizedSliceEntropy P U (Fintype.card I - 1) =
      (∑ i : I, coordSubsetEntropy P U (Finset.univ.erase i) /
          ((Fintype.card I - 1 : ℕ) : ℝ)) /
        (Fintype.card I : ℝ) := by
  rw [normalizedSliceEntropy_eq_div]
  have hch : Nat.choose (Fintype.card I) (Fintype.card I - 1) = Fintype.card I := by
    rw [← Nat.choose_symm (Nat.sub_le (Fintype.card I) 1), Nat.sub_sub_self hI,
      Nat.choose_one_right]
  rw [hch]
  congr 1
  symm
  refine Finset.sum_nbij (fun i : I ↦ Finset.univ.erase i) ?_ ?_ ?_ ?_
  · intro i _
    rw [Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ _, by rw [Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ]⟩
  · intro i _ j _ hij
    dsimp only at hij
    by_contra hne
    have hi : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i⟩
    rw [← hij] at hi
    exact (Finset.notMem_erase i Finset.univ) hi
  · intro S hS
    have hcard := (Finset.mem_powersetCard.mp hS).2
    have hcomp_card : (Finset.univ \ S).card = 1 := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hcard]
      omega
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hcomp_card
    refine ⟨i, Finset.mem_univ i, ?_⟩
    ext j
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    have hj : j ∈ Finset.univ \ S ↔ j = i := by rw [hi, Finset.mem_singleton]
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hj
    tauto
  · intro _ _
    rfl

/-- **Han's one-step inequality**: for `1 ≤ k < |I|`,
`normalizedSliceEntropy P U (k + 1) ≤ normalizedSliceEntropy P U k`. -/
theorem hanInequality_step {Ω I : Type*} [Fintype I] {X : I → Type*} [∀ i, Fintype (X i)]
    (P : PMF Ω) (U : ∀ i : I, Ω → X i) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k < Fintype.card I) :
    normalizedSliceEntropy P U (k + 1) ≤ normalizedSliceEntropy P U k := by
  classical
  exact (isPolymatroidRank_coordSubsetEntropy P U).polymatroidSubsetAvg_succ_le hk1 hkn

/-- **Han's Monotone Decreasing Normalized Slice-Entropy Inequality**: for `1 ≤ j ≤ k ≤ |I|`,
`normalizedSliceEntropy P U k ≤ normalizedSliceEntropy P U j`. -/
theorem hanInequality_normalized_subsetEntropy {Ω I : Type*} [Fintype I] {X : I → Type*}
    [∀ i, Fintype (X i)] (P : PMF Ω) (U : ∀ i : I, Ω → X i) {j k : ℕ}
    (hj1 : 1 ≤ j) (hjk : j ≤ k) (hkn : k ≤ Fintype.card I) :
    normalizedSliceEntropy P U k ≤ normalizedSliceEntropy P U j := by
  classical
  exact (isPolymatroidRank_coordSubsetEntropy P U).polymatroidSubsetAvg_anti hj1 hjk hkn

/-- Leave-one-out entropic Han inequality:
`(|I| - 1) * H(U_I) ≤ ∑ i : I, H(U_{I \ {i}})`. -/
theorem card_pred_mul_coordSubsetEntropy_univ_le_sum_erase {Ω I : Type*} [Fintype I]
    [DecidableEq I] {X : I → Type*} [∀ i, Fintype (X i)] (P : PMF Ω) (U : ∀ i : I, Ω → X i) :
    ((Fintype.card I - 1 : ℕ) : ℝ) * coordSubsetEntropy P U Finset.univ ≤
      ∑ i : I, coordSubsetEntropy P U (Finset.univ.erase i) :=
  (isPolymatroidRank_coordSubsetEntropy P U).card_pred_mul_univ_le_sum_erase

/-- Full-to-leave-one-out corollary of Han's inequality: for `2 ≤ |I|`,
`H(U_I) / |I| ≤ (∑ i : I, H(U_{I \ {i}}) / (|I| - 1)) / |I|`. -/
theorem hanInequality_univ_le_leaveOneOut {Ω I : Type*} [Fintype I] [DecidableEq I]
    (hI : 2 ≤ Fintype.card I) {X : I → Type*} [∀ i, Fintype (X i)]
    (P : PMF Ω) (U : ∀ i : I, Ω → X i) :
    coordSubsetEntropy P U Finset.univ / (Fintype.card I : ℝ) ≤
      (∑ i : I, coordSubsetEntropy P U (Finset.univ.erase i) /
          ((Fintype.card I - 1 : ℕ) : ℝ)) /
        (Fintype.card I : ℝ) := by
  have h := hanInequality_normalized_subsetEntropy P U (j := Fintype.card I - 1)
    (k := Fintype.card I) (by omega) (Nat.sub_le _ _) le_rfl
  rwa [normalizedSliceEntropy_card, normalizedSliceEntropy_card_pred (by omega)] at h

/-- Subadditivity of coordinate joint Shannon entropy: `H(U_I) ≤ ∑ i : I, H(U_{i})`. -/
theorem coordSubsetEntropy_univ_le_sum_singleton {Ω I : Type*} [Fintype I] {X : I → Type*}
    [∀ i, Fintype (X i)] (P : PMF Ω) (U : ∀ i : I, Ω → X i) :
    coordSubsetEntropy P U Finset.univ ≤ ∑ i : I, coordSubsetEntropy P U {i} := by
  rcases Nat.eq_zero_or_pos (Fintype.card I) with h0 | hpos
  · have : IsEmpty I := Fintype.card_eq_zero_iff.mp h0
    simp
  · have h := hanInequality_normalized_subsetEntropy P U (j := 1) (k := Fintype.card I)
      le_rfl hpos le_rfl
    rw [normalizedSliceEntropy_card, normalizedSliceEntropy_one] at h
    have hcard_pos : (0 : ℝ) < (Fintype.card I : ℝ) := Nat.cast_pos.mpr hpos
    exact (div_le_div_iff_of_pos_right hcard_pos).mp h

end HanInequality

/-! ### Chung–Graham–Frankl–Shearer fractional-cover lemma and Loomis–Whitney -/

section ShearerAndLoomisWhitney

/-- **Chung–Graham–Frankl–Shearer Weighted Fractional-Cover Entropy Lemma**: for any finite family
`(F a)_{a ∈ s}` of coordinate subsets and nonnegative weights `w a ≥ 0` satisfying the fractional
cover condition `k ≤ ∑_{a ∈ s : i ∈ F a} w a` for every `i : I`,
`k * H(U_I) ≤ ∑ a ∈ s, w a * H(U_{F a})`. -/
theorem shearerWeightedEntropy_le {Ω I α : Type*} [Fintype I] [DecidableEq I] {X : I → Type*}
    [∀ i, Fintype (X i)] (P : PMF Ω) (U : ∀ i : I, Ω → X i) (s : Finset α) (F : α → Finset I)
    {w : α → ℝ} (hw : ∀ a ∈ s, 0 ≤ w a) {k : ℝ}
    (hcov : ∀ i : I, k ≤ ∑ a ∈ s with i ∈ F a, w a) :
    k * coordSubsetEntropy P U Finset.univ ≤
      ∑ a ∈ s, w a * coordSubsetEntropy P U (F a) :=
  (isPolymatroidRank_coordSubsetEntropy P U).mul_univ_le_sum_mul s F hw hcov

/-- Uniform $k$-cover specialization of Shearer's entropy lemma (multiplicative form):
`(k : ℝ) * H(U_I) ≤ ∑ a ∈ s, H(U_{F a})`. -/
theorem shearerUniformEntropy_mul_le {Ω I α : Type*} [Fintype I] [DecidableEq I] {X : I → Type*}
    [∀ i, Fintype (X i)] (P : PMF Ω) (U : ∀ i : I, Ω → X i) (s : Finset α) (F : α → Finset I)
    {k : ℕ} (hcov : ∀ i : I, k ≤ (s.filter fun a ↦ i ∈ F a).card) :
    (k : ℝ) * coordSubsetEntropy P U Finset.univ ≤
      ∑ a ∈ s, coordSubsetEntropy P U (F a) :=
  (isPolymatroidRank_coordSubsetEntropy P U).natCast_mul_univ_le_sum s F hcov

/-- Uniform $k$-cover specialization of Shearer's entropy lemma (normalized form): for `0 < k`,
`H(U_I) ≤ (∑ a ∈ s, H(U_{F a})) / k`. -/
theorem shearerUniformEntropy_le_div {Ω I α : Type*} [Fintype I] [DecidableEq I] {X : I → Type*}
    [∀ i, Fintype (X i)] (P : PMF Ω) (U : ∀ i : I, Ω → X i) (s : Finset α) (F : α → Finset I)
    {k : ℕ} (hk : 0 < k) (hcov : ∀ i : I, k ≤ (s.filter fun a ↦ i ∈ F a).card) :
    coordSubsetEntropy P U Finset.univ ≤
      (∑ a ∈ s, coordSubsetEntropy P U (F a)) / (k : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  rw [le_div_iff₀ hk_pos, mul_comm]
  exact shearerUniformEntropy_mul_le P U s F hcov

/-- **Fractional Hypergraph Loomis–Whitney Projection Inequality**: for any finite set
`A : Finset (∀ i : I, X i)` and fractional `k`-cover `(F a, w a)` with `0 < k`,
`(|A| : ℝ) ^ k ≤ ∏ a ∈ s, (|π_{F a}(A)| : ℝ) ^ (w a)`. -/
theorem fractionalLoomisWhitney_card_le {I α : Type*} [Finite I] [DecidableEq I] {X : I → Type*}
    [∀ i, DecidableEq (X i)] (A : Finset (∀ i : I, X i)) (s : Finset α) (F : α → Finset I)
    {w : α → ℝ} (hw : ∀ a ∈ s, 0 ≤ w a) {k : ℝ} (hk : 0 < k)
    (hcov : ∀ i : I, k ≤ ∑ a ∈ s with i ∈ F a, w a) :
    (A.card : ℝ) ^ k ≤ ∏ a ∈ s, ((A.image (F a).restrict).card : ℝ) ^ w a :=
  card_rpow_le_prod_card_image_restrict_rpow A s F hw hk hcov

/-- **Classical Loomis–Whitney Projection Inequality**: for `2 ≤ |I|` and any finite subset
`A : Finset (∀ i : I, X i)`, `|A| ^ (|I| - 1) ≤ ∏ i : I, |π_{I \ {i}}(A)|`. -/
theorem loomisWhitney_card_pow_pred_le {I : Type*} [Fintype I] [DecidableEq I]
    (hI : 2 ≤ Fintype.card I) {X : I → Type*} [∀ i, DecidableEq (X i)]
    (A : Finset (∀ i : I, X i)) :
    A.card ^ (Fintype.card I - 1) ≤
      ∏ i : I, (A.image (Finset.univ.erase i).restrict).card :=
  card_pow_pred_le_prod_card_image_erase hI A

/-- **Chung–Graham–Frankl–Shearer Fractional-Cover Entropy Lemma and Loomis–Whitney Inequalities**:
bundles the weighted and uniform Shearer fractional-cover entropy inequalities together with the
fractional hypergraph and classical Loomis–Whitney combinatorial projection bounds. -/
theorem shearerEntropyLemma_and_loomisWhitney {Ω I α : Type*} [Fintype I] [DecidableEq I]
    (hI : 2 ≤ Fintype.card I) {X : I → Type*} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    (P : PMF Ω) (U : ∀ i : I, Ω → X i) (A : Finset (∀ i : I, X i)) :
    (∀ (s : Finset α) (F : α → Finset I) {w : α → ℝ},
      (∀ a ∈ s, 0 ≤ w a) → ∀ {k : ℝ}, (∀ i : I, k ≤ ∑ a ∈ s with i ∈ F a, w a) →
        k * coordSubsetEntropy P U Finset.univ ≤
          ∑ a ∈ s, w a * coordSubsetEntropy P U (F a)) ∧
    (∀ (s : Finset α) (F : α → Finset I) {k : ℕ},
      0 < k → (∀ i : I, k ≤ (s.filter fun a ↦ i ∈ F a).card) →
        coordSubsetEntropy P U Finset.univ ≤
          (∑ a ∈ s, coordSubsetEntropy P U (F a)) / (k : ℝ)) ∧
    (∀ (s : Finset α) (F : α → Finset I) {w : α → ℝ},
      (∀ a ∈ s, 0 ≤ w a) → ∀ {k : ℝ}, 0 < k → (∀ i : I, k ≤ ∑ a ∈ s with i ∈ F a, w a) →
        (A.card : ℝ) ^ k ≤ ∏ a ∈ s, ((A.image (F a).restrict).card : ℝ) ^ w a) ∧
    (A.card ^ (Fintype.card I - 1) ≤
        ∏ i : I, (A.image (Finset.univ.erase i).restrict).card) :=
  ⟨fun s F {_} hw {_} hcov ↦ shearerWeightedEntropy_le P U s F hw hcov,
   fun s F {_} hk hcov ↦ shearerUniformEntropy_le_div P U s F hk hcov,
   fun s F {_} hw {_} hk hcov ↦ fractionalLoomisWhitney_card_le A s F hw hk hcov,
   loomisWhitney_card_pow_pred_le hI A⟩

end ShearerAndLoomisWhitney

/-! ### Non-vacuity and sharpness witnesses on `Fin 3 → Bool` -/

section Witnesses

private def xorTriple : Bool × Bool → (Fin 3 → Bool)
  | (a, _), 0 => a
  | (_, b), 1 => b
  | (a, b), 2 => xor a b

private lemma xorTriple_injective : Function.Injective xorTriple := by
  rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
  have h0 : a₁ = a₂ := congrFun h 0
  have h1 : b₁ = b₂ := congrFun h 1
  simp [h0, h1]

private lemma xorTriple_pair_injective (S : Finset (Fin 3)) (hS : S.card = 2) :
    Function.Injective (fun x : Bool × Bool ↦ S.restrict (xorTriple x)) := by
  have hS_cases : S = {0, 1} ∨ S = {0, 2} ∨ S = {1, 2} := by
    revert S hS
    decide
  rcases hS_cases with rfl | rfl | rfl
  · rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
    have h0 : a₁ = a₂ := congrFun h ⟨0, by decide⟩
    have h1 : b₁ = b₂ := congrFun h ⟨1, by decide⟩
    simp [h0, h1]
  · rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
    have h0 : a₁ = a₂ := congrFun h ⟨0, by decide⟩
    have h2 : xor a₁ b₁ = xor a₂ b₂ := congrFun h ⟨2, by decide⟩
    subst h0
    have h1 : b₁ = b₂ := by cases a₁ <;> cases b₁ <;> cases b₂ <;> simp_all
    simp [h1]
  · rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
    have h1 : b₁ = b₂ := congrFun h ⟨1, by decide⟩
    have h2 : xor a₁ b₁ = xor a₂ b₂ := congrFun h ⟨2, by decide⟩
    subst h1
    have h0 : a₁ = a₂ := by cases a₁ <;> cases a₂ <;> cases b₁ <;> simp_all
    simp [h0]

private lemma xorTriple_marginal_uniform (i : Fin 3) :
    (PMF.uniformFintype (Bool × Bool)).map (fun x ↦ xorTriple x i) = PMF.uniformFintype Bool := by
  ext b
  rw [PMF.map_apply, tsum_fintype, PMF.uniformFintype_apply]
  have hcard4 : (Fintype.card (Bool × Bool) : ℝ≥0∞) = 4 := by norm_num
  have hcard2 : (Fintype.card Bool : ℝ≥0∞) = 2 := by norm_num
  simp only [PMF.uniformFintype_apply, hcard4, hcard2]
  have hcongr : (∑ x : Bool × Bool, @ite ℝ≥0∞ (b = xorTriple x i)
        (Classical.propDecidable _) (4 : ℝ≥0∞)⁻¹ 0) =
      ∑ a : Bool × Bool, if b = xorTriple a i then (4 : ℝ≥0∞)⁻¹ else 0 :=
    Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> rfl
  rw [hcongr]
  calc
    (∑ a : Bool × Bool, if b = xorTriple a i then (4 : ℝ≥0∞)⁻¹ else 0)
      = (2 : ℝ≥0∞) * (4 : ℝ≥0∞)⁻¹ := by
          fin_cases i <;> cases b <;>
            simp [Fintype.sum_prod_type, xorTriple, two_mul]
    _ = (2 : ℝ≥0∞)⁻¹ := by
          have h4 : (4 : ℝ≥0∞) = 2 * 2 := by norm_num
          rw [h4, ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), ← mul_assoc,
            ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]

/-- **Non-vacuity and sharpness witnesses on `Fin 3 → Bool`**:
1. The uniform XOR parity distribution `(X₀, X₁, X₀ ⊕ X₁)` on `Fin 3 → Bool` satisfies
   `IsPolymatroidRank`, exhibits strict submodularity with exact conditional mutual information
   `I(X₀; X₁ | X₂) = log 2 > 0`, and exhibits strict Han slice-average decrease
   `normalizedSliceEntropy P U 3 < normalizedSliceEntropy P U 2`.
2. The full cube attains exact Loomis–Whitney equality while the 2-element diagonal exhibits
   strict Loomis–Whitney inequality. -/
private theorem exists_hanShearer_witness :
    (∃ (P : PMF (Fin 3 → Bool)) (U : Fin 3 → (Fin 3 → Bool) → Bool),
      IsPolymatroidRank (coordSubsetEntropy P U) ∧
      condMutualInfoRVReal (U 0) (U 1) (U 2) P.toMeasure = Real.log 2 ∧
      0 < Real.log 2 ∧
      coordSubsetEntropy P U ({0, 2} ∪ {1, 2}) + coordSubsetEntropy P U ({0, 2} ∩ {1, 2}) <
        coordSubsetEntropy P U {0, 2} + coordSubsetEntropy P U {1, 2} ∧
      normalizedSliceEntropy P U 3 < normalizedSliceEntropy P U 2) ∧
    (∃ A : Finset (Fin 3 → Bool), A.Nonempty ∧
      A.card ^ (Fintype.card (Fin 3) - 1) =
        ∏ i : Fin 3, (A.image (Finset.univ.erase i).restrict).card) ∧
    (∃ A : Finset (Fin 3 → Bool),
      A.card ^ (Fintype.card (Fin 3) - 1) <
        ∏ i : Fin 3, (A.image (Finset.univ.erase i).restrict).card) := by
  refine ⟨?_, exists_fin_three_bool_loomis_whitney_eq,
    exists_fin_three_bool_loomis_whitney_strict⟩
  let u2 : PMF (Bool × Bool) := PMF.uniformFintype (Bool × Bool)
  let P : PMF (Fin 3 → Bool) := u2.map xorTriple
  let U : Fin 3 → (Fin 3 → Bool) → Bool := fun i ω ↦ ω i
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hu2_ent : pmfShannonEntropyReal u2 = 2 * Real.log 2 := by
    rw [(pmfShannonEntropyReal_eq_log_card_iff u2).mpr rfl]
    have h4 : (Fintype.card (Bool × Bool) : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [h4, Real.log_pow]
    norm_num
  have hH_univ : coordSubsetEntropy P U Finset.univ = 2 * Real.log 2 := by
    rw [coordSubsetEntropy_univ]
    have hmap : P.map (fun ω i ↦ U i ω) = u2.map xorTriple := by
      change P.map id = P
      exact PMF.map_id P
    rw [hmap, pmfShannonEntropyReal_map_of_injective u2 xorTriple_injective, hu2_ent]
  have hH_pair : ∀ S : Finset (Fin 3), S.card = 2 →
      coordSubsetEntropy P U S = 2 * Real.log 2 := fun S hS ↦ by
    rw [coordSubsetEntropy_eq_pmfShannonEntropyReal]
    have hmap : P.map (fun ω (i : S) ↦ U i.1 ω) =
        u2.map (fun x : Bool × Bool ↦ S.restrict (xorTriple x)) := by
      simp only [P, U, PMF.map_comp]
      rfl
    rw [hmap, pmfShannonEntropyReal_map_of_injective u2 (xorTriple_pair_injective S hS), hu2_ent]
  have hH_single : ∀ i : Fin 3, coordSubsetEntropy P U {i} = Real.log 2 := fun i ↦ by
    rw [coordSubsetEntropy_singleton]
    have hmap : P.map (U i) = u2.map (fun x ↦ xorTriple x i) := by
      simp only [P, U, PMF.map_comp]
      rfl
    rw [hmap, xorTriple_marginal_uniform i,
      (pmfShannonEntropyReal_eq_log_card_iff (PMF.uniformFintype Bool)).mpr rfl]
    norm_num
  have hunion_eq : ({0, 2} ∪ {1, 2} : Finset (Fin 3)) = Finset.univ := by decide
  have hinter_eq : ({0, 2} ∩ {1, 2} : Finset (Fin 3)) = {2} := by decide
  have hsdiffL : ({0, 2} \ {1, 2} : Finset (Fin 3)) = {0} := by decide
  have hsdiffR : ({1, 2} \ {0, 2} : Finset (Fin 3)) = {1} := by decide
  have hsub_val :
      coordSubsetEntropy P U {0, 2} + coordSubsetEntropy P U {1, 2} -
        coordSubsetEntropy P U ({0, 2} ∪ {1, 2}) - coordSubsetEntropy P U ({0, 2} ∩ {1, 2}) =
      Real.log 2 := by
    rw [hunion_eq, hinter_eq, hH_pair {0, 2} (by decide), hH_pair {1, 2} (by decide),
      hH_univ, hH_single 2]
    ring
  have hU_meas : ∀ i : Fin 3, Measurable (U i) := fun i ↦ measurable_pi_apply i
  have hcmi : condMutualInfoRVReal (U 0) (U 1) (U 2) P.toMeasure = Real.log 2 := by
    have hEq := subsetEntropy_union_add_inter_eq P hU_meas {0, 2} {1, 2}
    rw [hsub_val] at hEq
    have h0 : (fun ω (i : ↥({0, 2} \ {1, 2} : Finset (Fin 3))) ↦ U i.1 ω) =
        (fun b : Bool ↦ fun _ : ↥({0, 2} \ {1, 2} : Finset (Fin 3)) ↦ b) ∘ U 0 := by
      funext ω; ext ⟨i, hi⟩
      have hi0 : i = 0 := by rw [hsdiffL] at hi; exact Finset.mem_singleton.mp hi
      subst hi0; rfl
    have h1 : (fun ω (i : ↥({1, 2} \ {0, 2} : Finset (Fin 3))) ↦ U i.1 ω) =
        (fun b : Bool ↦ fun _ : ↥({1, 2} \ {0, 2} : Finset (Fin 3)) ↦ b) ∘ U 1 := by
      funext ω; ext ⟨i, hi⟩
      have hi1 : i = 1 := by rw [hsdiffR] at hi; exact Finset.mem_singleton.mp hi
      subst hi1; rfl
    have h2 : (fun ω (i : ↥({0, 2} ∩ {1, 2} : Finset (Fin 3))) ↦ U i.1 ω) =
        (fun b : Bool ↦ fun _ : ↥({0, 2} ∩ {1, 2} : Finset (Fin 3)) ↦ b) ∘ U 2 := by
      funext ω; ext ⟨i, hi⟩
      have hi2 : i = 2 := by rw [hinter_eq] at hi; exact Finset.mem_singleton.mp hi
      subst hi2; rfl
    let e0 : Bool ≃ᵐ (∀ _ : ↥({0, 2} \ {1, 2} : Finset (Fin 3)), Bool) :=
      ⟨{ toFun := fun b _ ↦ b
         invFun := fun f ↦ f ⟨0, by decide⟩
         left_inv := fun _ ↦ rfl
         right_inv := fun f ↦ by
           ext ⟨i, hi⟩
           have hi0 : i = 0 := by rw [hsdiffL] at hi; exact Finset.mem_singleton.mp hi
           subst hi0; rfl },
        Measurable.of_discrete, Measurable.of_discrete⟩
    let e1 : Bool ≃ᵐ (∀ _ : ↥({1, 2} \ {0, 2} : Finset (Fin 3)), Bool) :=
      ⟨{ toFun := fun b _ ↦ b
         invFun := fun f ↦ f ⟨1, by decide⟩
         left_inv := fun _ ↦ rfl
         right_inv := fun f ↦ by
           ext ⟨i, hi⟩
           have hi1 : i = 1 := by rw [hsdiffR] at hi; exact Finset.mem_singleton.mp hi
           subst hi1; rfl },
        Measurable.of_discrete, Measurable.of_discrete⟩
    let e2 : Bool ≃ᵐ (∀ _ : ↥({0, 2} ∩ {1, 2} : Finset (Fin 3)), Bool) :=
      ⟨{ toFun := fun b _ ↦ b
         invFun := fun f ↦ f ⟨2, by decide⟩
         left_inv := fun _ ↦ rfl
         right_inv := fun f ↦ by
           ext ⟨i, hi⟩
           have hi2 : i = 2 := by rw [hinter_eq] at hi; exact Finset.mem_singleton.mp hi
           subst hi2; rfl },
        Measurable.of_discrete, Measurable.of_discrete⟩
    rw [h0, h1, h2, condMutualInfoRVReal_def] at hEq
    have hA : condEntropyRVReal (e0 ∘ U 0) (e2 ∘ U 2) P.toMeasure =
        condEntropyRVReal (U 0) (U 2) P.toMeasure := by
      rw [condEntropyRVReal_comp_equiv_left e0 (hU_meas 0).aemeasurable
            (e2.measurable.comp (hU_meas 2)).aemeasurable,
        condEntropyRVReal_comp_equiv_right e2 (hU_meas 0).aemeasurable (hU_meas 2).aemeasurable]
    have hB : condEntropyRVReal (e1 ∘ U 1) (e2 ∘ U 2) P.toMeasure =
        condEntropyRVReal (U 1) (U 2) P.toMeasure := by
      rw [condEntropyRVReal_comp_equiv_left e1 (hU_meas 1).aemeasurable
            (e2.measurable.comp (hU_meas 2)).aemeasurable,
        condEntropyRVReal_comp_equiv_right e2 (hU_meas 1).aemeasurable (hU_meas 2).aemeasurable]
    let e01 : (Bool × Bool) ≃ᵐ
        ((∀ _ : ↥({0, 2} \ {1, 2} : Finset (Fin 3)), Bool) ×
          (∀ _ : ↥({1, 2} \ {0, 2} : Finset (Fin 3)), Bool)) :=
      e0.prodCongr e1
    have hAB : condEntropyRVReal (fun ω ↦ ((e0 ∘ U 0) ω, (e1 ∘ U 1) ω)) (e2 ∘ U 2) P.toMeasure =
        condEntropyRVReal (fun ω ↦ (U 0 ω, U 1 ω)) (U 2) P.toMeasure := by
      change condEntropyRVReal (e01 ∘ fun ω ↦ (U 0 ω, U 1 ω)) (e2 ∘ U 2) P.toMeasure = _
      rw [condEntropyRVReal_comp_equiv_left e01 ((hU_meas 0).prodMk (hU_meas 1)).aemeasurable
            (e2.measurable.comp (hU_meas 2)).aemeasurable,
        condEntropyRVReal_comp_equiv_right e2 ((hU_meas 0).prodMk (hU_meas 1)).aemeasurable
          (hU_meas 2).aemeasurable]
    change Real.log 2 =
        condEntropyRVReal (e0 ∘ U 0) (e2 ∘ U 2) P.toMeasure +
          condEntropyRVReal (e1 ∘ U 1) (e2 ∘ U 2) P.toMeasure -
          condEntropyRVReal (fun ω ↦ ((e0 ∘ U 0) ω, (e1 ∘ U 1) ω)) (e2 ∘ U 2) P.toMeasure at hEq
    rw [hA, hB, hAB, ← condMutualInfoRVReal_def] at hEq
    exact hEq.symm
  have hslice3 : normalizedSliceEntropy P U 3 = 2 * Real.log 2 / 3 := by
    simpa [hH_univ] using normalizedSliceEntropy_card P U
  have hslice2 : normalizedSliceEntropy P U 2 = Real.log 2 := by
    rw [normalizedSliceEntropy_eq_div]
    simp only [Nat.cast_ofNat]
    have hsum2 : ∑ S ∈ (Finset.univ : Finset (Fin 3)).powersetCard 2,
        coordSubsetEntropy P U S / (2 : ℝ) =
        ∑ _S ∈ (Finset.univ : Finset (Fin 3)).powersetCard 2, Real.log 2 := by
      refine Finset.sum_congr rfl fun S hS ↦ ?_
      rw [hH_pair S (Finset.mem_powersetCard.mp hS).2]
      ring
    rw [hsum2, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, nsmul_eq_mul]
    have hch : (Nat.choose (Fintype.card (Fin 3)) 2 : ℝ) = 3 := by norm_num
    rw [hch]
    ring
  refine ⟨P, U, isPolymatroidRank_coordSubsetEntropy P U, hcmi, hlog2_pos, ?_, ?_⟩
  · linarith
  · rw [hslice3, hslice2]
    linarith

end Witnesses

end PaperLib.InformationTheory.MutualInfoChain

end
