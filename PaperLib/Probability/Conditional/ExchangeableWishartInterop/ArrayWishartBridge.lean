module

public import PaperLib.Probability.Exchangeability.BaireWeakTopology
public import PaperLib.Probability.RandomMatrix.WishartMoments
public import TauCeti.Probability.Distributions.Wishart.Bartlett
public import TauCeti.Probability.Exchangeability.Arrays.Dissociated
public import TauCeti.Probability.Exchangeability.ConditionallyIID.Basic

import PaperLib.Probability.Exchangeability.HewittSavage
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.MeasureTheory.Group.Convolution
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.Probability.IdentDistrib
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Moments.Covariance
import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.LinearAlgebra.Matrix.PosDef.Rank
import TauCeti.MeasureTheory.Measure.SymmetricMatrix.Congruence
import TauCeti.Probability.Distributions.Wishart.Agreement
import TauCeti.Probability.Distributions.Wishart.Congruence
import TauCeti.Probability.Distributions.Wishart.Determinant
import TauCeti.Probability.Distributions.Wishart.Diagonal
import TauCeti.Probability.Distributions.Wishart.LowDimension
import TauCeti.Probability.Distributions.Wishart.Marginal
import TauCeti.Probability.Exchangeability.Arrays.DeFinetti
import TauCeti.Probability.Exchangeability.FullyExchangeable

/-!
# Exchangeable Random Arrays, Hewitt–Savage Mixing, and Wishart Congruence–Moment Bridges

Under standard Lean axioms, this module establishes a cross-stack interoperability bridge
connecting exchangeable and dissociated random arrays in `TauCeti`, compact Hausdorff
Hewitt–Savage Baire weak mixing measures in `PaperLib.Probability.Exchangeability.HewittSavage`,
and Gaussian-Gram / nonsingular Wishart laws, Bartlett decompositions, linear congruence
equivariance, and exact first- and second-order trace and operator-norm moments across
`TauCeti.Probability.Distributions.Wishart.*` and
`PaperLib.Probability.RandomMatrix.WishartMoments`.

## Main results

### Part 1: Exchangeable Arrays, De Finetti Disintegration, and Hewitt–Savage Baire Mixing
- `PaperLib.Probability.ExchangeableWishart.separateExchangeable_rowCol_deFinetti`:
  for a separately exchangeable random array on a standard Borel space under a finite measure,
  simultaneously establishes row and column exchangeability, conditional i.i.d. row and column
  disintegrations, and existence of permutation-invariant directing random measures.
- `PaperLib.Probability.ExchangeableWishart.separateExchangeable_rowCol_baireWeak_mixing` and
  `PaperLib.Probability.ExchangeableWishart.jointlyExchangeable_diag_baireWeak_mixing`:
  connects separate and joint array exchangeability on compact Hausdorff spaces with unique
  Hewitt–Savage Baire weak mixing measures for row processes, column processes, individual rows
  and columns, and diagonal processes.
- `PaperLib.Probability.ExchangeableWishart.jointlyExchangeable_arrayBlockPair_deFinetti` and
  `PaperLib.Probability.ExchangeableWishart.jointlyExchangeable_arrayBlock_baireWeak_mixing`:
  disintegration and Hewitt–Savage mixing on disjoint rectangular cross-blocks of jointly
  exchangeable arrays.

### Part 2: Dissociated Arrays and Disjoint Block-Pair Independence
- `dissociatedArray_blockPair_indep`:
  for a jointly dissociated array and disjoint injections `e, f : ℕ → ℕ`, proves separate
  dissociation of `arrayBlockPair X e f`, arbitrary disjoint index-block independence, and
  pairwise entry independence for distinct rows and columns.
- `dissociatedArray_evenOdd_blockPair_indep`,
  `dissociatedArray_diag_indep_and_symm_zeroOne`,
  `separatelyExchangeable_dissociated_iff_jointly`, and
  `dissociatedArray_map_values_functorial`.

### Part 3: Wishart Congruence Equivariance, Bartlett Cholesky, and Convolution Transport
- `wishartGram_congruence_equivariance`:
  unifies deterministic Gram congruence, distributional `wishartGramMeasure` congruence, and
  simultaneous agreement with `nonsingularWishartMeasure` congruence for invertible `C`.
- `nonsingularWishart_fullRowRank_congruence`,
  `wishartGram_bartlett_cholesky_bridge`,
  `wishartGram_bartlett_of_le`, and
  `wishartGram_conv_congruence`.

### Part 4: Wishart First- and Second-Order Trace Moments, Covariances, and Operator-Norm Bounds
- `nonsingularWishart_mean_trace_cov`:
  complete first- and second-order moment and covariance package (matrix mean, trace mean,
  bilinear trace covariance, trace variance, and entrywise covariance).
- `nonsingularWishart_trace_secondMoment_opNorm_bridge`,
  `wishartGram_mean_trace_opNorm_of_posDef`, and
  `nonsingularWishart_congruence_trace_moments`.
-/

noncomputable section

public section

open MeasureTheory ProbabilityTheory PaperLib.ProbabilityTheory
open Matrix Set TauCeti TauCeti.Probability
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder

namespace PaperLib.Probability.ExchangeableWishart

/-! ## Section 1: Exchangeable Arrays, De Finetti Disintegration, and Baire Weak Mixing -/

section ExchangeableArrays

variable {α Ω : Type*} [MeasurableSpace α] [MeasurableSpace Ω]

/-- **De Finetti row–column disintegration and mixing-law invariance for separately exchangeable
arrays.** For a separately exchangeable random array `X : ℕ × ℕ → Ω → α` valued in a standard
Borel space under a finite measure `μ`, both the row process `arrayRow X` and the column process
`arrayCol X` are exchangeable and conditionally i.i.d., and admit directing random measures whose
laws are invariant under arbitrary permutations of the complementary axis. -/
theorem separateExchangeable_rowCol_deFinetti [StandardBorelSpace α]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : ℕ × ℕ → Ω → α}
    (h : SeparatelyExchangeable μ X) (hX : ∀ p, AEMeasurable (X p) μ) :
    (Exchangeable μ (arrayRow X) ∧ Exchangeable μ (arrayCol X)) ∧
      (ConditionallyIID μ (arrayRow X) ∧ ConditionallyIID μ (arrayCol X)) ∧
      (∃ ν : Ω → ProbabilityMeasure (ℕ → α), ConditionallyIIDWith μ (arrayRow X) ν ∧
        ∀ τ : Equiv.Perm ℕ,
          μ.map (fun ω ↦ (ν ω).map (fun x : ℕ → α ↦ fun k ↦ x (τ k))) = μ.map ν) ∧
      (∃ ν : Ω → ProbabilityMeasure (ℕ → α), ConditionallyIIDWith μ (arrayCol X) ν ∧
        ∀ σ : Equiv.Perm ℕ,
          μ.map (fun ω ↦ (ν ω).map (fun x : ℕ → α ↦ fun k ↦ x (σ k))) = μ.map ν) :=
  ⟨⟨h.exchangeable_arrayRow hX, h.exchangeable_arrayCol hX⟩,
    ⟨h.conditionallyIID_arrayRow hX, h.conditionallyIID_arrayCol hX⟩,
    h.exists_directing_arrayRow_mixingLaw_invariant hX,
    h.exists_directing_arrayCol_mixingLaw_invariant hX⟩

/-- **De Finetti row–column disintegration on disjoint cross-blocks of jointly exchangeable
arrays.** For a jointly exchangeable random array `X` on a standard Borel space and injections
`e, f : ℕ → ℕ` with disjoint ranges, the oriented pair block `arrayBlockPair X e f` is separately
exchangeable, both its row and column processes are conditionally i.i.d., and the single-entry
rectangular block `arrayBlock X e f` has conditionally i.i.d. rows. -/
theorem jointlyExchangeable_arrayBlockPair_deFinetti [StandardBorelSpace α]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : ℕ × ℕ → Ω → α}
    (h : JointlyExchangeable μ X) (hX : ∀ p, AEMeasurable (X p) μ)
    {e f : ℕ → ℕ} (he : Function.Injective e) (hf : Function.Injective f)
    (hd : Disjoint (Set.range e) (Set.range f)) :
    SeparatelyExchangeable μ (arrayBlockPair X e f) ∧
      ConditionallyIID μ (arrayRow (arrayBlockPair X e f)) ∧
      ConditionallyIID μ (arrayCol (arrayBlockPair X e f)) ∧
      ConditionallyIID μ (arrayRow (arrayBlock X e f)) := by
  have hsep := h.separatelyExchangeable_arrayBlockPair hX he hf hd
  exact ⟨hsep, h.conditionallyIID_arrayRow_arrayBlockPair hX he hf hd,
    hsep.conditionallyIID_arrayCol (aemeasurable_arrayBlockPair hX),
    h.conditionallyIID_arrayRow_arrayBlock hX he hf hd⟩

/-- **Hewitt–Savage Baire weak mixing bridge for separately exchangeable compact-Hausdorff
arrays.** Let `S` be a compact Hausdorff space and `X : ℕ × ℕ → Ω → S` a separately exchangeable
array of Baire-measurable random variables under a probability measure `P`. Using the product
Baire identity `baire (ℕ → S) = ⨂_{ℕ} baire S`, both the row process `arrayRow X` and the column
process `arrayCol X` admit unique Baire weak mixing measures on `ProbabilityMeasure (ℕ → S)`, and
every individual row `j ↦ X (i, j)` and column `i ↦ X (i, j)` admits a unique Baire weak mixing
measure on `ProbabilityMeasure S`. -/
theorem separateExchangeable_rowCol_baireWeak_mixing
    {S : Type*} [TopologicalSpace S] [CompactSpace S] [T2Space S]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ × ℕ → Ω → S) (hX_meas : ∀ p, @Measurable Ω S _ (TauCeti.baire S) (X p))
    (hX_exch : @SeparatelyExchangeable S Ω (TauCeti.baire S) _ P X) :
    (∃! μ : @Measure (@ProbabilityMeasure (ℕ → S) (TauCeti.baire (ℕ → S)))
        (baireWeakMeasurableSpace (ℕ → S)),
      @IsProbabilityMeasure _ (baireWeakMeasurableSpace (ℕ → S)) μ ∧
        ∀ k : ℕ, @prefixLaw Ω (ℕ → S) _ (TauCeti.baire (ℕ → S)) P (arrayRow X) k =
          baireWeakMixture μ k) ∧
    (∃! μ : @Measure (@ProbabilityMeasure (ℕ → S) (TauCeti.baire (ℕ → S)))
        (baireWeakMeasurableSpace (ℕ → S)),
      @IsProbabilityMeasure _ (baireWeakMeasurableSpace (ℕ → S)) μ ∧
        ∀ k : ℕ, @prefixLaw Ω (ℕ → S) _ (TauCeti.baire (ℕ → S)) P (arrayCol X) k =
          baireWeakMixture μ k) ∧
    (∀ i : ℕ, ∃! μ : @Measure (@ProbabilityMeasure S (TauCeti.baire S))
        (baireWeakMeasurableSpace S),
      @IsProbabilityMeasure _ (baireWeakMeasurableSpace S) μ ∧
        ∀ k : ℕ, @prefixLaw Ω S _ (TauCeti.baire S) P (fun j ↦ X (i, j)) k =
          baireWeakMixture μ k) ∧
    (∀ j : ℕ, ∃! μ : @Measure (@ProbabilityMeasure S (TauCeti.baire S))
        (baireWeakMeasurableSpace S),
      @IsProbabilityMeasure _ (baireWeakMeasurableSpace S) μ ∧
        ∀ k : ℕ, @prefixLaw Ω S _ (TauCeti.baire S) P (fun i ↦ X (i, j)) k =
          baireWeakMixture μ k) := by
  let : MeasurableSpace S := TauCeti.baire S
  have hmPi : @TauCeti.baire (ℕ → S) Pi.topologicalSpace =
      @MeasurableSpace.pi ℕ (fun _ ↦ S) (fun _ ↦ TauCeti.baire S) :=
    baire_pi_eq_pi_baire S
  have hX_ae : ∀ p, AEMeasurable (X p) P := fun p ↦ (hX_meas p).aemeasurable
  have hrow_meas : ∀ i, @Measurable Ω (ℕ → S) _ (TauCeti.baire (ℕ → S)) (arrayRow X i) := by
    intro i
    rw [hmPi]
    refine Measurable.of_eval fun j ↦ ?_
    simpa only [arrayRow_apply] using hX_meas (i, j)
  have hcol_meas : ∀ j, @Measurable Ω (ℕ → S) _ (TauCeti.baire (ℕ → S)) (arrayCol X j) := by
    intro j
    rw [hmPi]
    refine Measurable.of_eval fun i ↦ ?_
    simpa only [arrayCol_apply] using hX_meas (i, j)
  have hrow_exch : @Exchangeable Ω (ℕ → S) _ (TauCeti.baire (ℕ → S)) P (arrayRow X) := by
    rw [hmPi]
    exact hX_exch.exchangeable_arrayRow hX_ae
  have hcol_exch : @Exchangeable Ω (ℕ → S) _ (TauCeti.baire (ℕ → S)) P (arrayCol X) := by
    rw [hmPi]
    exact hX_exch.exchangeable_arrayCol hX_ae
  refine ⟨existsUnique_baireWeak_mixingMeasure_of_exchangeable P (arrayRow X) hrow_meas hrow_exch,
    existsUnique_baireWeak_mixingMeasure_of_exchangeable P (arrayCol X) hcol_meas hcol_exch,
    fun i ↦ existsUnique_baireWeak_mixingMeasure_of_exchangeable P (fun j ↦ X (i, j))
      (fun j ↦ hX_meas (i, j))
      ((hX_exch.fullyExchangeable_row hX_ae i).exchangeable fun j ↦ hX_ae (i, j)),
    fun j ↦ existsUnique_baireWeak_mixingMeasure_of_exchangeable P (fun i ↦ X (i, j))
      (fun i ↦ hX_meas (i, j))
      ((hX_exch.fullyExchangeable_col hX_ae j).exchangeable fun i ↦ hX_ae (i, j))⟩

/-- **Hewitt–Savage Baire weak mixing bridge for the diagonal of a jointly exchangeable array.**
For a jointly exchangeable Baire-measurable array `X : ℕ × ℕ → Ω → S` valued in a compact
Hausdorff space `S`, the diagonal process `arrayDiag X` admits a unique Baire weak mixing
measure on `ProbabilityMeasure S`. -/
theorem jointlyExchangeable_diag_baireWeak_mixing
    {S : Type*} [TopologicalSpace S] [CompactSpace S] [T2Space S]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ × ℕ → Ω → S) (hX_meas : ∀ p, @Measurable Ω S _ (TauCeti.baire S) (X p))
    (hX_exch : @JointlyExchangeable S Ω (TauCeti.baire S) _ P X) :
    ∃! μ : @Measure (@ProbabilityMeasure S (TauCeti.baire S)) (baireWeakMeasurableSpace S),
      @IsProbabilityMeasure _ (baireWeakMeasurableSpace S) μ ∧
        ∀ k : ℕ, @prefixLaw Ω S _ (TauCeti.baire S) P (arrayDiag X) k =
          baireWeakMixture μ k := by
  let : MeasurableSpace S := TauCeti.baire S
  exact existsUnique_baireWeak_mixingMeasure_of_exchangeable P (arrayDiag X)
    (fun i ↦ by simpa only [arrayDiag_apply] using hX_meas (i, i))
    (hX_exch.exchangeable_arrayDiag fun p ↦ (hX_meas p).aemeasurable)

/-- **Hewitt–Savage Baire weak mixing bridge on disjoint rectangular blocks of jointly
exchangeable arrays.** On a compact Hausdorff space `S`, every rectangular block `arrayBlock X e f`
along disjoint injections `e, f` of a jointly exchangeable Baire-measurable array admits unique
Baire weak mixing measures for both its row and column processes. -/
theorem jointlyExchangeable_arrayBlock_baireWeak_mixing
    {S : Type*} [TopologicalSpace S] [CompactSpace S] [T2Space S]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ × ℕ → Ω → S) (hX_meas : ∀ p, @Measurable Ω S _ (TauCeti.baire S) (X p))
    (hX_exch : @JointlyExchangeable S Ω (TauCeti.baire S) _ P X)
    {e f : ℕ → ℕ} (he : Function.Injective e) (hf : Function.Injective f)
    (hd : Disjoint (Set.range e) (Set.range f)) :
    (∃! μ : @Measure (@ProbabilityMeasure (ℕ → S) (TauCeti.baire (ℕ → S)))
        (baireWeakMeasurableSpace (ℕ → S)),
      @IsProbabilityMeasure _ (baireWeakMeasurableSpace (ℕ → S)) μ ∧
        ∀ k : ℕ, @prefixLaw Ω (ℕ → S) _ (TauCeti.baire (ℕ → S)) P
            (arrayRow (arrayBlock X e f)) k = baireWeakMixture μ k) ∧
    (∃! μ : @Measure (@ProbabilityMeasure (ℕ → S) (TauCeti.baire (ℕ → S)))
        (baireWeakMeasurableSpace (ℕ → S)),
      @IsProbabilityMeasure _ (baireWeakMeasurableSpace (ℕ → S)) μ ∧
        ∀ k : ℕ, @prefixLaw Ω (ℕ → S) _ (TauCeti.baire (ℕ → S)) P
            (arrayCol (arrayBlock X e f)) k = baireWeakMixture μ k) := by
  let : MeasurableSpace S := TauCeti.baire S
  have hsep : SeparatelyExchangeable P (arrayBlock X e f) :=
    hX_exch.separatelyExchangeable_arrayBlock (fun p ↦ (hX_meas p).aemeasurable) he hf hd
  have hbm : ∀ p, @Measurable Ω S _ (TauCeti.baire S) (arrayBlock X e f p) :=
    fun p ↦ by simpa only [arrayBlock_apply] using hX_meas (e p.1, f p.2)
  have hmix := separateExchangeable_rowCol_baireWeak_mixing P (arrayBlock X e f) hbm hsep
  exact ⟨hmix.1, hmix.2.1⟩

/-- **Concrete i.i.d. array non-vacuity witness for Hewitt–Savage Baire weak mixing.**
For any compact Hausdorff space `S` and Baire probability measure `Q` on `S`, the coordinate
array `X (i, j) x := x (i, j)` under the product measure `Q^{\otimes (ℕ × ℕ)}` is
Baire-measurable and separately exchangeable, and every fixed row `j ↦ X (i, j)` has the Dirac
point mass `δ_Q` as its Baire weak mixing measure. -/
private theorem separateExchangeable_infinitePi_baireWeak_witness
    {S : Type*} [TopologicalSpace S] [CompactSpace S] [T2Space S]
    (Q : @ProbabilityMeasure S (TauCeti.baire S)) :
    let : MeasurableSpace S := TauCeti.baire S
    let P : Measure (ℕ × ℕ → S) := Measure.infinitePi fun _ : ℕ × ℕ ↦ (Q : Measure S)
    let X : ℕ × ℕ → (ℕ × ℕ → S) → S := fun p x ↦ x p
    (∀ p, Measurable (X p)) ∧
      SeparatelyExchangeable P X ∧
      (∀ i k : ℕ, prefixLaw P (fun j ↦ X (i, j)) k =
        baireWeakMixture (@Measure.dirac _ (baireWeakMeasurableSpace S) Q) k) := by
  let : MeasurableSpace S := TauCeti.baire S
  let P : Measure (ℕ × ℕ → S) := Measure.infinitePi fun _ : ℕ × ℕ ↦ (Q : Measure S)
  let X : ℕ × ℕ → (ℕ × ℕ → S) → S := fun p x ↦ x p
  have hmeas : ∀ p, Measurable (X p) := fun p ↦ measurable_pi_apply p
  have hindep : iIndepFun X P :=
    iIndepFun_infinitePi (P := fun _ : ℕ × ℕ ↦ (Q : Measure S)) (X := fun _ ↦ id)
      (fun _ ↦ measurable_id)
  have hident : ∀ p : ℕ × ℕ, IdentDistrib (X p) (X (0, 0)) P P := by
    intro p
    refine ⟨(hmeas p).aemeasurable, (hmeas (0, 0)).aemeasurable, ?_⟩
    rw [(measurePreserving_eval_infinitePi (fun _ : ℕ × ℕ ↦ (Q : Measure S)) p).map_eq,
      (measurePreserving_eval_infinitePi (fun _ : ℕ × ℕ ↦ (Q : Measure S)) (0, 0)).map_eq]
  have hsep : SeparatelyExchangeable P X :=
    separatelyExchangeable_of_iIndepFun_identDistrib hindep hident
  refine ⟨hmeas, hsep, fun i k ↦ ?_⟩
  have hrow_law : P.map (fun x (j : ℕ) ↦ x (i, j)) =
      Measure.infinitePi (fun _ : ℕ ↦ (Q : Measure S)) := by
    have hinj : Function.Injective (fun j : ℕ ↦ (i, j)) := fun _ _ h ↦ (Prod.mk.inj h).2
    simpa only [Function.comp_def] using
      Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ × ℕ ↦ (Q : Measure S)) hinj
  have hbase := (baireWeak_mixingMeasure_infinitePi Q).2.2 k
  rw [← hbase]
  simp only [prefixLaw_def, blockLaw_def]
  have hm1 : Measurable (fun y : ℕ → S ↦ fun m : Fin k ↦ y m.1) :=
    Measurable.of_eval fun m ↦ measurable_pi_apply m.1
  have hm2 : Measurable (fun x : ℕ × ℕ → S ↦ fun j : ℕ ↦ x (i, j)) :=
    Measurable.of_eval fun j ↦ measurable_pi_apply (i, j)
  have hmap := Measure.map_map hm1 hm2 (μ := P)
  rw [hrow_law] at hmap
  simpa only [Function.comp_def, X] using hmap.symm

/-- **Concrete separation witness between joint and separate exchangeability.**
Under the Dirac probability measure on `PUnit`, the diagonal indicator array
`diagIndicatorArray PUnit` is jointly exchangeable, yet neither separately exchangeable nor
row-fully exchangeable. -/
private theorem jointlyExchangeable_not_separatelyExchangeable_witness :
    JointlyExchangeable (Measure.dirac () : Measure PUnit) (diagIndicatorArray PUnit) ∧
      ¬ SeparatelyExchangeable (Measure.dirac () : Measure PUnit) (diagIndicatorArray PUnit) ∧
      ¬ FullyExchangeable (Measure.dirac () : Measure PUnit)
        (arrayRow (diagIndicatorArray PUnit)) :=
  ⟨jointlyExchangeable_diagIndicatorArray (Measure.dirac ()),
    not_separatelyExchangeable_diagIndicatorArray (Measure.dirac ()),
    not_fullyExchangeable_arrayRow_diagIndicatorArray (Measure.dirac ())⟩

end ExchangeableArrays

/-! ## Section 2: Dissociated Arrays and Disjoint Block-Pair Independence -/

section DissociatedArrays

variable {α β Ω : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace Ω]

/-- **Disjoint cross-block independence for jointly dissociated arrays.** For a jointly
dissociated array `X : ℕ × ℕ → Ω → α` and injections `e, f : ℕ → ℕ` with disjoint ranges,
the oriented pair block `arrayBlockPair X e f` is separately dissociated, satisfies independence
across arbitrary disjoint row- and column-index reindexings, and has independent entries whenever
both row and column indices differ. -/
theorem dissociatedArray_blockPair_indep {μ : Measure Ω} {X : ℕ × ℕ → Ω → α}
    (h : JointlyDissociated μ X) {e f : ℕ → ℕ}
    (he : Function.Injective e) (hf : Function.Injective f)
    (hd : Disjoint (Set.range e) (Set.range f)) :
    SeparatelyDissociated μ (arrayBlockPair X e f) ∧
      (∀ e₁ f₁ e₂ f₂ : ℕ → ℕ,
        Disjoint (Set.range e₁) (Set.range e₂) →
        Disjoint (Set.range f₁) (Set.range f₂) →
        IndepFun
          (fun ω (p : ℕ × ℕ) ↦ arrayBlockPair X e f (e₁ p.1, f₁ p.2) ω)
          (fun ω (p : ℕ × ℕ) ↦ arrayBlockPair X e f (e₂ p.1, f₂ p.2) ω) μ) ∧
      (∀ {i j i' j' : ℕ}, i ≠ i' → j ≠ j' →
        IndepFun (arrayBlockPair X e f (i, j)) (arrayBlockPair X e f (i', j')) μ) := by
  have hsep : SeparatelyDissociated μ (arrayBlockPair X e f) :=
    h.separatelyDissociated_arrayBlockPair he hf hd
  refine ⟨hsep, fun e₁ f₁ e₂ f₂ he₁₂ hf₁₂ ↦
      separatelyDissociated_iff.mp hsep e₁ f₁ e₂ f₂ he₁₂ hf₁₂,
    fun hi hj ↦ hsep.indepFun_apply hi hj⟩

/-- **Canonical even–odd cross-block independence for jointly dissociated arrays.**
Specializes `dissociatedArray_blockPair_indep` to `e i = 2 * i` and `f j = 2 * j + 1`, and
simultaneously records separate dissociation of the single-entry even–odd block. -/
theorem dissociatedArray_evenOdd_blockPair_indep {μ : Measure Ω} {X : ℕ × ℕ → Ω → α}
    (h : JointlyDissociated μ X) :
    SeparatelyDissociated μ (arrayBlockPair X (fun i ↦ 2 * i) (fun j ↦ 2 * j + 1)) ∧
      SeparatelyDissociated μ (arrayBlock X (fun i ↦ 2 * i) (fun j ↦ 2 * j + 1)) ∧
      (∀ {i j i' j' : ℕ}, i ≠ i' → j ≠ j' →
        IndepFun
          (arrayBlockPair X (fun a ↦ 2 * a) (fun b ↦ 2 * b + 1) (i, j))
          (arrayBlockPair X (fun a ↦ 2 * a) (fun b ↦ 2 * b + 1) (i', j')) μ) := by
  have hpair := h.separatelyDissociated_arrayBlockPair_evenOdd
  exact ⟨hpair, h.separatelyDissociated_arrayBlock_evenOdd,
    fun hi hj ↦ hpair.indepFun_apply hi hj⟩

/-- **Diagonal independence and symmetric 0–1 law for separately dissociated arrays.**
Under a finite measure `μ`, every separately dissociated array is jointly dissociated, has
pairwise independent diagonal entries `arrayDiag X i`, and satisfies a 0–1 law for every
off-diagonal entry invariant under transposition `X (j, i) = X (i, j)`. -/
theorem dissociatedArray_diag_indep_and_symm_zeroOne {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : ℕ × ℕ → Ω → α} (h : SeparatelyDissociated μ X) :
    JointlyDissociated μ X ∧
      (∀ {i i' : ℕ}, i ≠ i' → IndepFun (arrayDiag X i) (arrayDiag X i') μ) ∧
      (∀ {i j : ℕ}, i ≠ j → X (j, i) = X (i, j) →
        ∀ {s : Set α}, MeasurableSet s → μ (X (i, j) ⁻¹' s) = 0 ∨ μ (X (i, j) ⁻¹' s) = 1) :=
  ⟨h.jointlyDissociated, fun {_ _} hi ↦ h.jointlyDissociated.indepFun_arrayDiag hi,
    fun {_ _} hij hsymm {_} hs ↦ h.measure_preimage_eq_zero_or_one_of_symm hij hsymm hs⟩

/-- **Equivalence of separate and joint dissociation under separate exchangeability.**
For a separately exchangeable finite measure `ρ` on array path space `ℕ × ℕ → α`, separate
dissociation and joint dissociation of the coordinate array are equivalent, and either condition
yields pairwise independence of diagonal coordinates and separate dissociation of all disjoint
cross-block pair subarrays. -/
theorem separatelyExchangeable_dissociated_iff_jointly {ρ : Measure (ℕ × ℕ → α)}
    [IsFiniteMeasure ρ]
    (hρ : SeparatelyExchangeable ρ (fun p x ↦ x p)) :
    (SeparatelyDissociated ρ (fun p x ↦ x p) ↔ JointlyDissociated ρ (fun p x ↦ x p)) ∧
      (JointlyDissociated ρ (fun p x ↦ x p) →
        ∀ {i i' : ℕ}, i ≠ i' →
          IndepFun (arrayDiag (fun p (x : ℕ × ℕ → α) ↦ x p) i)
            (arrayDiag (fun p (x : ℕ × ℕ → α) ↦ x p) i') ρ) ∧
      (JointlyDissociated ρ (fun p x ↦ x p) →
        ∀ {e f : ℕ → ℕ}, Function.Injective e → Function.Injective f →
          Disjoint (Set.range e) (Set.range f) →
          SeparatelyDissociated ρ (arrayBlockPair (fun p (x : ℕ × ℕ → α) ↦ x p) e f)) :=
  ⟨hρ.separatelyDissociated_iff_jointlyDissociated,
    fun hd {_ _} hi ↦ hd.indepFun_arrayDiag hi,
    fun hd {_ _} he hf hdisj ↦ hd.separatelyDissociated_arrayBlockPair he hf hdisj⟩

/-- **Functoriality of dissociation under measurable post-composition.**
Applying any measurable map `g : α → β` entrywise preserves both separate and joint
dissociation, as well as invariance along arbitrary injective block selections. -/
theorem dissociatedArray_map_values_functorial {μ : Measure Ω} {X : ℕ × ℕ → Ω → α}
    {g : α → β} (hg : Measurable g) :
    (SeparatelyDissociated μ X → SeparatelyDissociated μ (fun p ω ↦ g (X p ω))) ∧
      (JointlyDissociated μ X → JointlyDissociated μ (fun p ω ↦ g (X p ω))) ∧
      (∀ {e f : ℕ → ℕ}, Function.Injective e → Function.Injective f →
        SeparatelyDissociated μ X →
        SeparatelyDissociated μ (arrayBlock (fun p ω ↦ g (X p ω)) e f)) :=
  ⟨fun h ↦ h.map_values hg, fun h ↦ h.map_values hg,
    fun {_ _} he hf h ↦ (h.map_values hg).arrayBlock he hf⟩

/-- **Concrete product-array witness for simultaneous exchangeability and dissociation.**
For any probability measure `ν` on a measurable space `α`, the coordinate array `X p x := x p`
under `Measure.infinitePi (fun _ : ℕ × ℕ ↦ ν)` is simultaneously separately exchangeable,
jointly exchangeable, separately dissociated, and jointly dissociated. -/
private theorem infinitePi_separatelyExchangeable_and_dissociated_witness
    (ν : Measure α) [IsProbabilityMeasure ν] :
    let P : Measure (ℕ × ℕ → α) := Measure.infinitePi fun _ : ℕ × ℕ ↦ ν
    let X : ℕ × ℕ → (ℕ × ℕ → α) → α := fun p x ↦ x p
    SeparatelyExchangeable P X ∧ JointlyExchangeable P X ∧
      SeparatelyDissociated P X ∧ JointlyDissociated P X := by
  let P : Measure (ℕ × ℕ → α) := Measure.infinitePi fun _ : ℕ × ℕ ↦ ν
  let X : ℕ × ℕ → (ℕ × ℕ → α) → α := fun p x ↦ x p
  have hmeas : ∀ p, Measurable (X p) := fun p ↦ measurable_pi_apply p
  have hindep : iIndepFun X P :=
    iIndepFun_infinitePi (P := fun _ : ℕ × ℕ ↦ ν) (X := fun _ ↦ id) (fun _ ↦ measurable_id)
  have hident : ∀ p : ℕ × ℕ, IdentDistrib (X p) (X (0, 0)) P P := by
    intro p
    refine ⟨(hmeas p).aemeasurable, (hmeas (0, 0)).aemeasurable, ?_⟩
    rw [(measurePreserving_eval_infinitePi (fun _ : ℕ × ℕ ↦ ν) p).map_eq,
      (measurePreserving_eval_infinitePi (fun _ : ℕ × ℕ ↦ ν) (0, 0)).map_eq]
  have hsepEx : SeparatelyExchangeable P X :=
    separatelyExchangeable_of_iIndepFun_identDistrib hindep hident
  have hsepDis : SeparatelyDissociated P X := separatelyDissociated_of_iIndepFun hindep hmeas
  exact ⟨hsepEx, hsepEx.jointlyExchangeable, hsepDis, hsepDis.jointlyDissociated⟩

end DissociatedArrays

/-! ## Section 3: Wishart Congruence Equivariance, Bartlett Cholesky, and Convolution Bridge -/

section WishartCongruenceBartlett

/-- Helper: positive definiteness is preserved under invertible congruence `C * S * Cᵀ`. -/
private lemma posDef_mul_mul_transpose_of_det_ne_zero {p : ℕ}
    {S C : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef) (hC : C.det ≠ 0) :
    (C * S * Cᵀ).PosDef := by
  have hinj : Function.Injective C.vecMul := by
    intro v w hvw
    have hmul := congrArg (fun u ↦ u ᵥ* C⁻¹) hvw
    simpa only [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv C (isUnit_iff_ne_zero.2 hC),
      Matrix.vecMul_one] using hmul
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hS.mul_mul_conjTranspose_same hinj

/-- Helper: `p ≤ ν` implies `(p : ℝ) - 1 < (ν : ℝ)`. -/
private lemma sub_one_lt_natCast_of_le {p ν : ℕ} (hp : p ≤ ν) : (p : ℝ) - 1 < (ν : ℝ) := by
  have hpR : (p : ℝ) ≤ (ν : ℝ) := by exact_mod_cast hp
  linarith

/-- **Wishart Gaussian-Gram congruence equivariance and nonsingular agreement bridge.**
Unifies:
1. deterministic Gram congruence under any linear map `M : Matrix (Fin q) (Fin p) ℝ`,
2. distributional congruence `(wishartGramMeasure ν S).map (symmetricCongruenceLinearMap M) =
   wishartGramMeasure ν (M * S * Mᵀ)` for any positive-semidefinite scale `S`,
3. for positive-definite `S`, integer degree `ν ≥ p`, and invertible `C : Matrix (Fin p) (Fin p) ℝ`,
   simultaneous agreement of `wishartGramMeasure ν S` with `nonsingularWishartMeasure (ν : ℝ) S`
   and equivariance under `Matrix.symmetricCongruenceLinearMap C`. -/
theorem wishartGram_congruence_equivariance {p q ν : ℕ} {ι : Type*} [Fintype ι]
    (M : Matrix (Fin q) (Fin p) ℝ) (X : ι → EuclideanSpace ℝ (Fin p))
    (S : Matrix (Fin p) (Fin p) ℝ) :
    wishartGram (fun r ↦ Matrix.toEuclideanLin M (X r)) =
        Matrix.symmetricCongruenceLinearMap M (wishartGram X) ∧
      (S.PosSemidef →
        (wishartGramMeasure ν S).map (Matrix.symmetricCongruenceLinearMap M) =
          wishartGramMeasure ν (M * S * Mᵀ)) ∧
      (S.PosDef → p ≤ ν → ∀ {C : Matrix (Fin p) (Fin p) ℝ}, C.det ≠ 0 →
        wishartGramMeasure ν S = nonsingularWishartMeasure (ν : ℝ) S ∧
        (wishartGramMeasure ν S).map (Matrix.symmetricCongruenceLinearMap C) =
          nonsingularWishartMeasure (ν : ℝ) (C * S * Cᵀ) ∧
        (nonsingularWishartMeasure (ν : ℝ) S).map (Matrix.symmetricCongruenceLinearMap C) =
          nonsingularWishartMeasure (ν : ℝ) (C * S * Cᵀ)) := by
  refine ⟨wishartGram_toEuclideanLin M X,
    fun hS ↦ map_symmetricCongruenceLinearMap_wishartGramMeasure ν M hS,
    fun hS hp {_} hC ↦ ?_⟩
  have hagree := wishartGramMeasure_eq_nonsingularWishartMeasure hS hp
  have hns := map_symmetricCongruenceLinearMap_nonsingularWishartMeasure_of_det_ne_zero
    (ν : ℝ) S hC
  exact ⟨hagree, by rw [hagree, hns], hns⟩

/-- **Rectangular full-row-rank congruence for nonsingular Wishart laws.**
If `M : Matrix (Fin q) (Fin p) ℝ` has full row rank `M.rank = q`, `S` is positive definite,
and `(p : ℝ) - 1 < n`, then `M * S * Mᵀ` is positive definite and pushing
`nonsingularWishartMeasure n S` forward by `symmetricCongruenceLinearMap M` yields
`nonsingularWishartMeasure n (M * S * Mᵀ)`, functorial under composition `N * M`. -/
theorem nonsingularWishart_fullRowRank_congruence {p q : ℕ} {n : ℝ}
    {S : Matrix (Fin p) (Fin p) ℝ} (M : Matrix (Fin q) (Fin p) ℝ)
    (hM : M.rank = q) (hS : S.PosDef) (hn : (p : ℝ) - 1 < n) :
    (M * S * Mᵀ).PosDef ∧
      (nonsingularWishartMeasure n S).map (Matrix.symmetricCongruenceLinearMap M) =
        nonsingularWishartMeasure n (M * S * Mᵀ) := by
  have hpos : (M * S * Mᵀ).PosDef := by
    have hcard : M.rank = Fintype.card (Fin q) := by simpa only [Fintype.card_fin] using hM
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.PosDef.mul_mul_conjTranspose_same_iff_rank_eq_card hS M).2 hcard
  exact ⟨hpos, map_symmetricCongruenceLinearMap_nonsingularWishartMeasure M hM hS hn⟩

/-- **Bartlett Cholesky bridge for nonsingular Wishart laws.**
For positive-definite `S : Matrix (Fin p) (Fin p) ℝ` and `(p : ℝ) - 1 < n`, the nonsingular
Wishart law `nonsingularWishartMeasure n S` equals the congruence pushforward by `CFC.sqrt S`
of the Gram image of independent Bartlett coordinates, where diagonal coordinates square to
`chiSquaredMeasure (n - i)` and strictly lower-triangular coordinates are standard Gaussian.
Additionally, every diagonal entry `(W)_{ii}` follows `S i i * χ²(n)` and `det W` follows
`S.det * ∏ i, χ²(n - i)`. -/
theorem wishartGram_bartlett_cholesky_bridge {p : ℕ} {n : ℝ}
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef) (hn : (p : ℝ) - 1 < n) :
    nonsingularWishartMeasure n S =
        ((Measure.pi (bartlettCoordinateMeasure (p := p) n)).map (lowerTriangleGram p)).map
          (Matrix.symmetricCongruenceLinearMap (CFC.sqrt S)) ∧
      CFC.sqrt S * (CFC.sqrt S)ᵀ = S ∧
      (∀ ij : lowerTriangle p, ij.1.1 = ij.1.2 →
        (bartlettCoordinateMeasure n ij).map (fun t ↦ t ^ 2) =
          chiSquaredMeasure (n - ij.1.1)) ∧
      (∀ ij : lowerTriangle p, ij.1.1 ≠ ij.1.2 →
        bartlettCoordinateMeasure n ij = gaussianReal 0 1) ∧
      (∀ i : Fin p,
        (nonsingularWishartMeasure n S).map
            (fun A : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
              (A : Matrix (Fin p) (Fin p) ℝ) i i) =
          (chiSquaredMeasure n).map (S i i * ·)) ∧
      ((nonsingularWishartMeasure n S).map
          (fun A : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
            (A : Matrix (Fin p) (Fin p) ℝ).det) =
        (Measure.pi (fun i : Fin p ↦ chiSquaredMeasure (n - i.1))).map
          (fun x ↦ S.det * ∏ i : Fin p, x i)) := by
  refine ⟨?_, hS.posSemidef.sqrt_mul_transpose_sqrt,
    fun ij h ↦ map_sq_bartlettCoordinateMeasure_of_eq hn h,
    fun ij h ↦ bartlettCoordinateMeasure_of_ne n h,
    fun i ↦ map_coe_apply_nonsingularWishartMeasure hS hn i,
    map_det_nonsingularWishartMeasure hS hn⟩
  rw [nonsingularWishartMeasure_eq_map_sqrt n hS,
    nonsingularWishartMeasure_one_eq_map_lowerTriangleGram hn]

/-- **Bartlett Cholesky and diagonal χ² bridge for integer-degree Gaussian-Gram Wishart laws.**
When `S.PosDef` and `p ≤ ν`, `wishartGramMeasure ν S` coincides with the congruence pushforward
by `CFC.sqrt S` of the Bartlett Gram law at degree `(ν : ℝ)`, is supported almost surely on
positive-definite matrices, and has diagonal marginals `(chiSquaredMeasure ν).map (S i i * ·)`. -/
theorem wishartGram_bartlett_of_le {p ν : ℕ}
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef) (hp : p ≤ ν) :
    wishartGramMeasure ν S =
        ((Measure.pi (bartlettCoordinateMeasure (p := p) (ν : ℝ))).map (lowerTriangleGram p)).map
          (Matrix.symmetricCongruenceLinearMap (CFC.sqrt S)) ∧
      (∀ᵐ A : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ∂wishartGramMeasure ν S,
        (A : Matrix (Fin p) (Fin p) ℝ).PosDef) ∧
      (∀ i : Fin p,
        (wishartGramMeasure ν S).map
            (fun A : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
              (A : Matrix (Fin p) (Fin p) ℝ) i i) =
          (chiSquaredMeasure ν).map (S i i * ·)) := by
  have hn : (p : ℝ) - 1 < (ν : ℝ) := sub_one_lt_natCast_of_le hp
  refine ⟨?_, ae_posDef_wishartGramMeasure hS hp,
    fun i ↦ map_coe_apply_wishartGramMeasure ν hS.posSemidef i⟩
  rw [wishartGramMeasure_eq_nonsingularWishartMeasure hS hp,
    nonsingularWishartMeasure_eq_map_sqrt (ν : ℝ) hS,
    nonsingularWishartMeasure_one_eq_map_lowerTriangleGram hn]

/-- **Convolution additivity transported under linear congruence for Wishart Gram laws.**
For positive-semidefinite `S`, degrees `ν₁, ν₂ : ℕ`, and any `M : Matrix (Fin q) (Fin p) ℝ`,
convolution of `wishartGramMeasure ν₁ S` and `wishartGramMeasure ν₂ S` equals
`wishartGramMeasure (ν₁ + ν₂) S`, and commutes with pushforward along
`Matrix.symmetricCongruenceLinearMap M`. Moreover, congruence is functorial under matrix
multiplication `N * M` and preserves the identity matrix `1`. -/
theorem wishartGram_conv_congruence {p q r : ℕ} (ν₁ ν₂ : ℕ)
    (M : Matrix (Fin q) (Fin p) ℝ) (N : Matrix (Fin r) (Fin q) ℝ)
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef) :
    wishartGramMeasure ν₁ S ∗ wishartGramMeasure ν₂ S = wishartGramMeasure (ν₁ + ν₂) S ∧
      (wishartGramMeasure ν₁ S ∗ wishartGramMeasure ν₂ S).map
          (Matrix.symmetricCongruenceLinearMap M) =
        wishartGramMeasure ν₁ (M * S * Mᵀ) ∗ wishartGramMeasure ν₂ (M * S * Mᵀ) ∧
      (wishartGramMeasure ν₁ S ∗ wishartGramMeasure ν₂ S).map
          (Matrix.symmetricCongruenceLinearMap M) =
        wishartGramMeasure (ν₁ + ν₂) (M * S * Mᵀ) ∧
      ((wishartGramMeasure ν₁ S).map (Matrix.symmetricCongruenceLinearMap M)).map
          (Matrix.symmetricCongruenceLinearMap N) =
        wishartGramMeasure ν₁ ((N * M) * S * (N * M)ᵀ) := by
  have hconv : wishartGramMeasure ν₁ S ∗ wishartGramMeasure ν₂ S =
      wishartGramMeasure (ν₁ + ν₂) S :=
    wishartGramMeasure_conv_wishartGramMeasure ν₁ ν₂ S
  have hmap_sum : (wishartGramMeasure ν₁ S ∗ wishartGramMeasure ν₂ S).map
      (Matrix.symmetricCongruenceLinearMap M) = wishartGramMeasure (ν₁ + ν₂) (M * S * Mᵀ) := by
    rw [hconv, map_symmetricCongruenceLinearMap_wishartGramMeasure (ν₁ + ν₂) M hS]
  have hmap_conv : (wishartGramMeasure ν₁ S ∗ wishartGramMeasure ν₂ S).map
      (Matrix.symmetricCongruenceLinearMap M) =
      wishartGramMeasure ν₁ (M * S * Mᵀ) ∗ wishartGramMeasure ν₂ (M * S * Mᵀ) := by
    rw [hmap_sum, wishartGramMeasure_conv_wishartGramMeasure ν₁ ν₂ (M * S * Mᵀ)]
  have hcomp : ((wishartGramMeasure ν₁ S).map (Matrix.symmetricCongruenceLinearMap M)).map
      (Matrix.symmetricCongruenceLinearMap N) =
      wishartGramMeasure ν₁ ((N * M) * S * (N * M)ᵀ) := by
    have hM_meas : Measurable (Matrix.symmetricCongruenceLinearMap M) :=
      (Matrix.symmetricCongruenceLinearMap M).continuous_of_finiteDimensional.measurable
    have hN_meas : Measurable (Matrix.symmetricCongruenceLinearMap N) :=
      (Matrix.symmetricCongruenceLinearMap N).continuous_of_finiteDimensional.measurable
    rw [Measure.map_map hN_meas hM_meas, ← LinearMap.coe_comp,
      ← Matrix.symmetricCongruenceLinearMap_mul N M,
      map_symmetricCongruenceLinearMap_wishartGramMeasure ν₁ (N * M) hS]
  exact ⟨hconv, hmap_conv, hmap_sum, hcomp⟩

/-- **One-dimensional Wishart–chi-squared compatibility witness.**
At dimension `p = 1`, both `wishartGramMeasure ν S` and `nonsingularWishartMeasure n S` push
forward under `symmetricFinOneEquiv` to the rescaled chi-squared law `(chiSquaredMeasure _).map
(S 0 0 * ·)`. -/
theorem wishart_finOne_chiSquared_bridge (ν : ℕ) {n : ℝ} (hn : 0 < n)
    {S : Matrix (Fin 1) (Fin 1) ℝ} (hS : 0 < S 0 0) :
    (wishartGramMeasure ν S).map symmetricFinOneEquiv =
        (chiSquaredMeasure ν).map (S 0 0 * ·) ∧
      (nonsingularWishartMeasure n S).map symmetricFinOneEquiv =
        (chiSquaredMeasure n).map (S 0 0 * ·) :=
  ⟨map_symmetricFinOneEquiv_wishartGramMeasure ν hS.le,
    map_symmetricFinOneEquiv_nonsingularWishartMeasure hn hS⟩

end WishartCongruenceBartlett

/-! ## Section 4: Nonsingular & Gram Wishart Moments, Covariances, and Operator-Norm Bounds -/

section WishartMomentsBridge

/-- **Complete first- and second-order moment and covariance package for nonsingular Wishart
laws.** For `S : Matrix (Fin p) (Fin p) ℝ` with `S.PosDef` and `(p : ℝ) - 1 < n`, proves
simultaneously:
1. matrix mean `∫ A, A ∂nonsingularWishartMeasure n S = n • S`,
2. symmetric trace linear expectation `∫ A, (Θ * A).trace = n * (Θ * S).trace`,
3. trace bilinear covariance `cov[tr(Θ A), tr(Φ A)] = 2 * n * (Θ * S * Φ * S).trace`,
4. trace variance `Var[tr(Θ A)] = 2 * n * (Θ * S * Θ * S).trace`, and
5. entrywise covariance `cov[A_{ij}, A_{kl}] = n * (S i k * S j l + S i l * S j k)`. -/
theorem nonsingularWishart_mean_trace_cov {p : ℕ} {n : ℝ}
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef) (hn : (p : ℝ) - 1 < n) :
    (∫ A : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ), A ∂nonsingularWishartMeasure n S =
        n • (⟨S, Matrix.isHermitian_iff_isSelfAdjoint.1 hS.isHermitian⟩ :
          selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ))) ∧
      (∀ Θ : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ),
        ∫ A : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ),
            ((Θ : Matrix (Fin p) (Fin p) ℝ) * (A : Matrix (Fin p) (Fin p) ℝ)).trace
          ∂nonsingularWishartMeasure n S =
          n * ((Θ : Matrix (Fin p) (Fin p) ℝ) * S).trace) ∧
      (∀ Θ Φ : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ),
        cov[fun A : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
              ((Θ : Matrix (Fin p) (Fin p) ℝ) * (A : Matrix (Fin p) (Fin p) ℝ)).trace,
            fun A : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
              ((Φ : Matrix (Fin p) (Fin p) ℝ) * (A : Matrix (Fin p) (Fin p) ℝ)).trace;
            nonsingularWishartMeasure n S] =
          2 * n * (((Θ : Matrix (Fin p) (Fin p) ℝ) * S *
            (Φ : Matrix (Fin p) (Fin p) ℝ) * S).trace)) ∧
      (∀ Θ : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ),
        Var[fun A : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
              ((Θ : Matrix (Fin p) (Fin p) ℝ) * (A : Matrix (Fin p) (Fin p) ℝ)).trace;
            nonsingularWishartMeasure n S] =
          2 * n * (((Θ : Matrix (Fin p) (Fin p) ℝ) * S *
            (Θ : Matrix (Fin p) (Fin p) ℝ) * S).trace)) ∧
      (∀ i j k l : Fin p,
        cov[fun A : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
              (A : Matrix (Fin p) (Fin p) ℝ) i j,
            fun A : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
              (A : Matrix (Fin p) (Fin p) ℝ) k l;
            nonsingularWishartMeasure n S] =
          n * (S i k * S j l + S i l * S j k)) :=
  ⟨integral_id_nonsingularWishartMeasure hS hn,
    fun Θ ↦ integral_trace_mul_nonsingularWishartMeasure hS hn Θ,
    fun Θ Φ ↦ covariance_trace_mul_nonsingularWishartMeasure hS hn Θ Φ,
    fun Θ ↦ variance_trace_mul_nonsingularWishartMeasure hS hn Θ,
    fun i j k l ↦ covariance_coe_apply_nonsingularWishartMeasure hS hn i j k l⟩

/-- **Trace second-moment, Letac–Massam, and Euclidean operator-norm bridge for nonsingular
Wishart laws.** Combines `TauCeti.Probability.Distributions.Wishart.Moments` with
`PaperLib.Probability.RandomMatrix.WishartMoments` to prove simultaneously:
1. `E[tr(W)] = n * tr(S)`,
2. `Var[tr(W)] = 2 * n * tr(S²)`,
3. `E[tr(W)²] = n² * tr(S)² + 2 * n * tr(S²)`,
4. Letac–Massam `E[tr(W²)] = n * tr(S)² + n * (n + 1) * tr(S²)`,
5. `E[‖W‖₂] ≤ n * tr(S)`, and
6. `E[‖W‖₂²] ≤ n * (n + 2) * tr(S)²`. -/
theorem nonsingularWishart_trace_secondMoment_opNorm_bridge {p : ℕ} {n : ℝ}
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef) (hn : (p : ℝ) - 1 < n) :
    (∫ W : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ),
        (W : Matrix (Fin p) (Fin p) ℝ).trace ∂nonsingularWishartMeasure n S = n * S.trace) ∧
      (Var[fun W : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
          (W : Matrix (Fin p) (Fin p) ℝ).trace; nonsingularWishartMeasure n S] =
        2 * n * (S * S).trace) ∧
      (∫ W : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ),
          ((W : Matrix (Fin p) (Fin p) ℝ).trace) ^ 2 ∂nonsingularWishartMeasure n S =
        n ^ 2 * S.trace ^ 2 + 2 * n * (S * S).trace) ∧
      (∫ W : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ),
          ((W : Matrix (Fin p) (Fin p) ℝ) * (W : Matrix (Fin p) (Fin p) ℝ)).trace
            ∂nonsingularWishartMeasure n S =
        n * S.trace ^ 2 + n * (n + 1) * (S * S).trace) ∧
      (∫ W : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ),
          ‖(W : Matrix (Fin p) (Fin p) ℝ)‖ ∂nonsingularWishartMeasure n S ≤ n * S.trace) ∧
      (∫ W : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ),
          ‖(W : Matrix (Fin p) (Fin p) ℝ)‖ ^ 2 ∂nonsingularWishartMeasure n S ≤
        n * (n + 2) * S.trace ^ 2) := by
  have := isProbabilityMeasure_nonsingularWishartMeasure hS hn
  let oneSym : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) :=
    ⟨1, IsSelfAdjoint.one (Matrix (Fin p) (Fin p) ℝ)⟩
  have hmean :
      ∫ W : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ),
          (W : Matrix (Fin p) (Fin p) ℝ).trace ∂nonsingularWishartMeasure n S = n * S.trace := by
    simpa only [oneSym, Submodule.coe_mk, one_mul] using
      integral_trace_mul_nonsingularWishartMeasure hS hn oneSym
  have hvar :
      Var[fun W : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
          (W : Matrix (Fin p) (Fin p) ℝ).trace; nonsingularWishartMeasure n S] =
        2 * n * (S * S).trace := by
    simpa only [oneSym, Submodule.coe_mk, one_mul, mul_one] using
      variance_trace_mul_nonsingularWishartMeasure hS hn oneSym
  have hmem2 :
      MemLp (fun W : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
        (W : Matrix (Fin p) (Fin p) ℝ).trace) 2 (nonsingularWishartMeasure n S) := by
    simpa only [oneSym, Submodule.coe_mk, one_mul, ENNReal.coe_ofNat] using
      memLp_trace_mul_nonsingularWishartMeasure oneSym S n 2
  have hsq :
      ∫ W : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ),
          ((W : Matrix (Fin p) (Fin p) ℝ).trace) ^ 2 ∂nonsingularWishartMeasure n S =
        n ^ 2 * S.trace ^ 2 + 2 * n * (S * S).trace := by
    have hsub := variance_eq_sub hmem2
    simp only [Pi.pow_apply] at hsub
    rw [hvar, hmean] at hsub
    linarith [show (n * S.trace) ^ 2 = n ^ 2 * S.trace ^ 2 by ring]
  exact ⟨hmean, hvar, hsq,
    integral_trace_sq_nonsingularWishartMeasure hS hn,
    integral_l2_opNorm_nonsingularWishartMeasure_le hS hn,
    integral_l2_opNorm_sq_nonsingularWishartMeasure_le hS hn⟩

/-- **Transport of exact trace moments, covariances, and operator-norm bounds to Gaussian-Gram
Wishart laws.** When `S.PosDef` and `p ≤ ν`, all exact trace moments, covariances, Letac–Massam
identities, and Euclidean operator-norm bounds hold verbatim for `wishartGramMeasure ν S`. -/
theorem wishartGram_mean_trace_opNorm_of_posDef {p ν : ℕ}
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef) (hp : p ≤ ν) :
    (∫ A : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ), A ∂wishartGramMeasure ν S =
        (ν : ℝ) • (⟨S, Matrix.isHermitian_iff_isSelfAdjoint.1 hS.isHermitian⟩ :
          selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ))) ∧
      (∫ W : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ),
          (W : Matrix (Fin p) (Fin p) ℝ).trace ∂wishartGramMeasure ν S = (ν : ℝ) * S.trace) ∧
      (Var[fun W : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
          (W : Matrix (Fin p) (Fin p) ℝ).trace; wishartGramMeasure ν S] =
        2 * (ν : ℝ) * (S * S).trace) ∧
      (∫ W : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ),
          ((W : Matrix (Fin p) (Fin p) ℝ).trace) ^ 2 ∂wishartGramMeasure ν S =
        (ν : ℝ) ^ 2 * S.trace ^ 2 + 2 * (ν : ℝ) * (S * S).trace) ∧
      (∫ W : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ),
          ((W : Matrix (Fin p) (Fin p) ℝ) * (W : Matrix (Fin p) (Fin p) ℝ)).trace
            ∂wishartGramMeasure ν S =
        (ν : ℝ) * S.trace ^ 2 + (ν : ℝ) * ((ν : ℝ) + 1) * (S * S).trace) ∧
      (∫ W : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ),
          ‖(W : Matrix (Fin p) (Fin p) ℝ)‖ ∂wishartGramMeasure ν S ≤ (ν : ℝ) * S.trace) ∧
      (∫ W : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ),
          ‖(W : Matrix (Fin p) (Fin p) ℝ)‖ ^ 2 ∂wishartGramMeasure ν S ≤
        (ν : ℝ) * ((ν : ℝ) + 2) * S.trace ^ 2) ∧
      (∀ i j k l : Fin p,
        cov[fun A : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
              (A : Matrix (Fin p) (Fin p) ℝ) i j,
            fun A : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
              (A : Matrix (Fin p) (Fin p) ℝ) k l;
            wishartGramMeasure ν S] =
          (ν : ℝ) * (S i k * S j l + S i l * S j k)) := by
  have hn : (p : ℝ) - 1 < (ν : ℝ) := sub_one_lt_natCast_of_le hp
  have hagree := wishartGramMeasure_eq_nonsingularWishartMeasure hS hp
  rw [hagree]
  have h1 := nonsingularWishart_mean_trace_cov hS hn
  have h2 := nonsingularWishart_trace_secondMoment_opNorm_bridge hS hn
  exact ⟨h1.1, h2.1, h2.2.1, h2.2.2.1, h2.2.2.2.1, h2.2.2.2.2.1, h2.2.2.2.2.2, h1.2.2.2.2⟩

/-- **Congruence-transported trace moments, covariances, and operator-norm bounds for nonsingular
Wishart laws.** For `S.PosDef`, `(p : ℝ) - 1 < n`, and any invertible `C : Matrix (Fin p) (Fin p) ℝ`
(`C.det ≠ 0`), computes exact `E[tr(C W Cᵀ)]`, `Var[tr(C W Cᵀ)]`, bilinear trace covariance
`cov[tr(Θ C W Cᵀ), tr(Φ C W Cᵀ)]`, Letac–Massam `E[tr((C W Cᵀ)²)]`, and operator-norm bounds
`E[‖C W Cᵀ‖]` and `E[‖C W Cᵀ‖²]` directly under `nonsingularWishartMeasure n S`. -/
theorem nonsingularWishart_congruence_trace_moments {p : ℕ} {n : ℝ}
    {S C : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef) (hn : (p : ℝ) - 1 < n) (hC : C.det ≠ 0) :
    (∫ W : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ),
        (C * (W : Matrix (Fin p) (Fin p) ℝ) * Cᵀ).trace ∂nonsingularWishartMeasure n S =
      n * (C * S * Cᵀ).trace) ∧
      (Var[fun W : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
          (C * (W : Matrix (Fin p) (Fin p) ℝ) * Cᵀ).trace; nonsingularWishartMeasure n S] =
        2 * n * ((C * S * Cᵀ) * (C * S * Cᵀ)).trace) ∧
      (∀ Θ Φ : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ),
        cov[fun W : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
              ((Θ : Matrix (Fin p) (Fin p) ℝ) *
                (C * (W : Matrix (Fin p) (Fin p) ℝ) * Cᵀ)).trace,
            fun W : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
              ((Φ : Matrix (Fin p) (Fin p) ℝ) *
                (C * (W : Matrix (Fin p) (Fin p) ℝ) * Cᵀ)).trace;
            nonsingularWishartMeasure n S] =
          2 * n * ((Θ : Matrix (Fin p) (Fin p) ℝ) * (C * S * Cᵀ) *
            (Φ : Matrix (Fin p) (Fin p) ℝ) * (C * S * Cᵀ)).trace) ∧
      (∫ W : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ),
          ((C * (W : Matrix (Fin p) (Fin p) ℝ) * Cᵀ) *
            (C * (W : Matrix (Fin p) (Fin p) ℝ) * Cᵀ)).trace ∂nonsingularWishartMeasure n S =
        n * (C * S * Cᵀ).trace ^ 2 + n * (n + 1) * ((C * S * Cᵀ) * (C * S * Cᵀ)).trace) ∧
      (∫ W : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ),
          ‖C * (W : Matrix (Fin p) (Fin p) ℝ) * Cᵀ‖ ∂nonsingularWishartMeasure n S ≤
        n * (C * S * Cᵀ).trace) ∧
      (∫ W : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ),
          ‖C * (W : Matrix (Fin p) (Fin p) ℝ) * Cᵀ‖ ^ 2 ∂nonsingularWishartMeasure n S ≤
        n * (n + 2) * (C * S * Cᵀ).trace ^ 2) := by
  have hCSC : (C * S * Cᵀ).PosDef := posDef_mul_mul_transpose_of_det_ne_zero hS hC
  have hmap : (nonsingularWishartMeasure n S).map (Matrix.symmetricCongruenceLinearMap C) =
      nonsingularWishartMeasure n (C * S * Cᵀ) :=
    map_symmetricCongruenceLinearMap_nonsingularWishartMeasure_of_det_ne_zero n S hC
  have hC_cont : Continuous (Matrix.symmetricCongruenceLinearMap C) :=
    (Matrix.symmetricCongruenceLinearMap C).continuous_of_finiteDimensional
  have hC_meas : Measurable (Matrix.symmetricCongruenceLinearMap C) := hC_cont.measurable
  have htr_cont : Continuous (fun A : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
      (A : Matrix (Fin p) (Fin p) ℝ).trace) :=
    (Matrix.traceLinearMap (Fin p) ℝ ℝ).continuous_of_finiteDimensional.comp continuous_subtype_val
  have htr2_cont : Continuous (fun A : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
      ((A : Matrix (Fin p) (Fin p) ℝ) * (A : Matrix (Fin p) (Fin p) ℝ)).trace) :=
    (Matrix.traceLinearMap (Fin p) ℝ ℝ).continuous_of_finiteDimensional.comp
      (continuous_subtype_val.mul continuous_subtype_val)
  have hnorm_cont : Continuous (fun A : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
      ‖(A : Matrix (Fin p) (Fin p) ℝ)‖) :=
    continuous_norm.comp continuous_subtype_val
  have hCSC_mom := nonsingularWishart_trace_secondMoment_opNorm_bridge hCSC hn
  have h1 : ∫ W : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ),
      (C * (W : Matrix (Fin p) (Fin p) ℝ) * Cᵀ).trace ∂nonsingularWishartMeasure n S =
      n * (C * S * Cᵀ).trace := by
    have hpull := integral_map hC_meas.aemeasurable htr_cont.aestronglyMeasurable
      (μ := nonsingularWishartMeasure n S)
    rw [hmap] at hpull
    simpa only [Matrix.coe_symmetricCongruenceLinearMap_apply] using hpull.symm.trans hCSC_mom.1
  have h2 : Var[fun W : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
      (C * (W : Matrix (Fin p) (Fin p) ℝ) * Cᵀ).trace; nonsingularWishartMeasure n S] =
      2 * n * ((C * S * Cᵀ) * (C * S * Cᵀ)).trace := by
    have hv := variance_map (μ := nonsingularWishartMeasure n S)
      (X := fun A : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
        (A : Matrix (Fin p) (Fin p) ℝ).trace)
      (Y := Matrix.symmetricCongruenceLinearMap C)
      htr_cont.measurable.aemeasurable hC_meas.aemeasurable
    rw [hmap] at hv
    have hcomp :
        ((fun A : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
            (A : Matrix (Fin p) (Fin p) ℝ).trace) ∘ Matrix.symmetricCongruenceLinearMap C) =
        fun W : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
          (C * (W : Matrix (Fin p) (Fin p) ℝ) * Cᵀ).trace := by
      funext W
      simp only [Function.comp_apply, Matrix.coe_symmetricCongruenceLinearMap_apply]
    rw [hcomp] at hv
    exact hv.symm.trans hCSC_mom.2.1
  have hcov : ∀ Θ Φ : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ),
      cov[fun W : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
            ((Θ : Matrix (Fin p) (Fin p) ℝ) *
              (C * (W : Matrix (Fin p) (Fin p) ℝ) * Cᵀ)).trace,
          fun W : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
            ((Φ : Matrix (Fin p) (Fin p) ℝ) *
              (C * (W : Matrix (Fin p) (Fin p) ℝ) * Cᵀ)).trace;
          nonsingularWishartMeasure n S] =
        2 * n * ((Θ : Matrix (Fin p) (Fin p) ℝ) * (C * S * Cᵀ) *
          (Φ : Matrix (Fin p) (Fin p) ℝ) * (C * S * Cᵀ)).trace := by
    intro Θ Φ
    have hΘ_cont : Continuous (fun A : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
        ((Θ : Matrix (Fin p) (Fin p) ℝ) * (A : Matrix (Fin p) (Fin p) ℝ)).trace) :=
      (Matrix.traceLinearMap (Fin p) ℝ ℝ).continuous_of_finiteDimensional.comp
        (continuous_const.mul continuous_subtype_val)
    have hΦ_cont : Continuous (fun A : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
        ((Φ : Matrix (Fin p) (Fin p) ℝ) * (A : Matrix (Fin p) (Fin p) ℝ)).trace) :=
      (Matrix.traceLinearMap (Fin p) ℝ ℝ).continuous_of_finiteDimensional.comp
        (continuous_const.mul continuous_subtype_val)
    have hcm := covariance_map_fun (μ := nonsingularWishartMeasure n S)
      (Z := Matrix.symmetricCongruenceLinearMap C)
      hΘ_cont.aestronglyMeasurable hΦ_cont.aestronglyMeasurable hC_meas.aemeasurable
    rw [hmap] at hcm
    simpa only [Matrix.coe_symmetricCongruenceLinearMap_apply] using
      hcm.symm.trans (covariance_trace_mul_nonsingularWishartMeasure hCSC hn Θ Φ)
  have h3 : ∫ W : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ),
      ((C * (W : Matrix (Fin p) (Fin p) ℝ) * Cᵀ) *
        (C * (W : Matrix (Fin p) (Fin p) ℝ) * Cᵀ)).trace ∂nonsingularWishartMeasure n S =
      n * (C * S * Cᵀ).trace ^ 2 + n * (n + 1) * ((C * S * Cᵀ) * (C * S * Cᵀ)).trace := by
    have hpull := integral_map hC_meas.aemeasurable htr2_cont.aestronglyMeasurable
      (μ := nonsingularWishartMeasure n S)
    rw [hmap] at hpull
    simpa only [Matrix.coe_symmetricCongruenceLinearMap_apply] using
      hpull.symm.trans hCSC_mom.2.2.2.1
  have h4 : ∫ W : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ),
      ‖C * (W : Matrix (Fin p) (Fin p) ℝ) * Cᵀ‖ ∂nonsingularWishartMeasure n S ≤
      n * (C * S * Cᵀ).trace := by
    have hpull := integral_map hC_meas.aemeasurable hnorm_cont.aestronglyMeasurable
      (μ := nonsingularWishartMeasure n S)
    rw [hmap] at hpull
    have heq :
        ∫ W : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ),
          ‖C * (W : Matrix (Fin p) (Fin p) ℝ) * Cᵀ‖ ∂nonsingularWishartMeasure n S =
        ∫ A : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ),
          ‖(A : Matrix (Fin p) (Fin p) ℝ)‖ ∂nonsingularWishartMeasure n (C * S * Cᵀ) := by
      simpa only [Matrix.coe_symmetricCongruenceLinearMap_apply] using hpull.symm
    exact heq.trans_le hCSC_mom.2.2.2.2.1
  have h5 : ∫ W : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ),
      ‖C * (W : Matrix (Fin p) (Fin p) ℝ) * Cᵀ‖ ^ 2 ∂nonsingularWishartMeasure n S ≤
      n * (n + 2) * (C * S * Cᵀ).trace ^ 2 := by
    have hpull := integral_map hC_meas.aemeasurable (hnorm_cont.pow 2).aestronglyMeasurable
      (μ := nonsingularWishartMeasure n S)
    rw [hmap] at hpull
    have heq :
        ∫ W : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ),
          ‖C * (W : Matrix (Fin p) (Fin p) ℝ) * Cᵀ‖ ^ 2 ∂nonsingularWishartMeasure n S =
        ∫ A : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ),
          ‖(A : Matrix (Fin p) (Fin p) ℝ)‖ ^ 2 ∂nonsingularWishartMeasure n (C * S * Cᵀ) := by
      simpa only [Pi.pow_apply, Matrix.coe_symmetricCongruenceLinearMap_apply] using hpull.symm
    exact heq.trans_le hCSC_mom.2.2.2.2.2
  exact ⟨h1, h2, hcov, h3, h4, h5⟩

/-- **Concrete numerical non-vacuity witness (`p = 2`, `n = 3`, `S = I₂`).**
Verifies exact numerical identities and operator-norm bounds for the standard `2 × 2` Wishart law
`W_2(3, I_2)`:
- `E[tr(W)] = 6`,
- `Var[tr(W)] = 12`,
- `E[tr(W)²] = 48`,
- `E[tr(W²)] = 36`,
- `E[‖W‖₂] ≤ 6`,
- `E[‖W‖₂²] ≤ 60`, and
- `wishartGramMeasure 3 I₂ = nonsingularWishartMeasure 3 I₂`. -/
private theorem nonsingularWishart_finTwo_identity_witness :
    let S : Matrix (Fin 2) (Fin 2) ℝ := 1
    (∫ W : selfAdjoint.submodule ℝ (Matrix (Fin 2) (Fin 2) ℝ),
        (W : Matrix (Fin 2) (Fin 2) ℝ).trace ∂nonsingularWishartMeasure (3 : ℝ) S = 6) ∧
      (Var[fun W : selfAdjoint.submodule ℝ (Matrix (Fin 2) (Fin 2) ℝ) ↦
          (W : Matrix (Fin 2) (Fin 2) ℝ).trace; nonsingularWishartMeasure (3 : ℝ) S] = 12) ∧
      (∫ W : selfAdjoint.submodule ℝ (Matrix (Fin 2) (Fin 2) ℝ),
          ((W : Matrix (Fin 2) (Fin 2) ℝ).trace) ^ 2
            ∂nonsingularWishartMeasure (3 : ℝ) S = 48) ∧
      (∫ W : selfAdjoint.submodule ℝ (Matrix (Fin 2) (Fin 2) ℝ),
          ((W : Matrix (Fin 2) (Fin 2) ℝ) * (W : Matrix (Fin 2) (Fin 2) ℝ)).trace
            ∂nonsingularWishartMeasure (3 : ℝ) S = 36) ∧
      (∫ W : selfAdjoint.submodule ℝ (Matrix (Fin 2) (Fin 2) ℝ),
          ‖(W : Matrix (Fin 2) (Fin 2) ℝ)‖ ∂nonsingularWishartMeasure (3 : ℝ) S ≤ 6) ∧
      (∫ W : selfAdjoint.submodule ℝ (Matrix (Fin 2) (Fin 2) ℝ),
          ‖(W : Matrix (Fin 2) (Fin 2) ℝ)‖ ^ 2 ∂nonsingularWishartMeasure (3 : ℝ) S ≤ 60) ∧
      wishartGramMeasure 3 S = nonsingularWishartMeasure (3 : ℝ) S := by
  have hS : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef := Matrix.PosDef.one
  have hn : ((2 : ℕ) : ℝ) - 1 < (3 : ℝ) := by norm_num
  have htr : (1 : Matrix (Fin 2) (Fin 2) ℝ).trace = 2 := by
    simp only [Matrix.trace_one, Fintype.card_fin, Nat.cast_ofNat]
  have htr2 : ((1 : Matrix (Fin 2) (Fin 2) ℝ) * (1 : Matrix (Fin 2) (Fin 2) ℝ)).trace = 2 := by
    rw [one_mul, htr]
  have hbridge := nonsingularWishart_trace_secondMoment_opNorm_bridge hS hn
  have hagree : wishartGramMeasure 3 (1 : Matrix (Fin 2) (Fin 2) ℝ) =
      nonsingularWishartMeasure (3 : ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    simpa using wishartGramMeasure_eq_nonsingularWishartMeasure hS (by decide : 2 ≤ 3)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hagree⟩
  · rw [hbridge.1, htr]; norm_num
  · rw [hbridge.2.1, htr2]; norm_num
  · rw [hbridge.2.2.1, htr, htr2]; norm_num
  · rw [hbridge.2.2.2.1, htr, htr2]; norm_num
  · exact hbridge.2.2.2.2.1.trans_eq (by rw [htr]; norm_num)
  · exact hbridge.2.2.2.2.2.trans_eq (by rw [htr]; norm_num)

end WishartMomentsBridge

end PaperLib.Probability.ExchangeableWishart
