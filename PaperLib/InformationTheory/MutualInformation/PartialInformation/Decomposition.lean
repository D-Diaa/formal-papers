module

public import PaperLib.InformationTheory.MutualInformation.PartialInformation.CommonInfo

/-!
# Trivariate Partial Information Decomposition and Bottleneck Channels

Trivariate partial information decomposition (PID) atoms—unique information, synergistic
information, total correlation, co-information (intersection information), and external
information—together with joint mutual information and joint entropy decompositions, target-symmetry
transfer under Gács–Körner common information and Gács–Körner tightness, direct vanishing laws,
and minimal-sufficient deterministic bottleneck channel theorems.

## Main definitions

- `PaperLib.InformationTheory.uniqueInfo`,
  `PaperLib.InformationTheory.synergisticInfo`,
  `PaperLib.InformationTheory.totalCorrelation`,
  `PaperLib.InformationTheory.coInformation`,
  `PaperLib.InformationTheory.externalInfo`,
  `PaperLib.InformationTheory.TripleCodomain`: trivariate PID atoms, multivariate total
  correlation, co-information, external information, and 3-way dependent codomain family.

## Main results

- `PaperLib.InformationTheory.uniqueInfo_add_red`,
  `PaperLib.InformationTheory.uniqueInfo_nonneg_of_le`,
  `PaperLib.InformationTheory.uniqueInfo_le_mutualInfoRV`,
  `PaperLib.InformationTheory.uniqueInfo_comm`: unique information laws.
- `PaperLib.InformationTheory.synergisticInfo_add_uniqueInfo`,
  `PaperLib.InformationTheory.synergisticInfo_add_red_add_uniqueInfo`,
  `PaperLib.InformationTheory.synergisticInfo_eq_red_sub_coInformation`,
  `PaperLib.InformationTheory.synergisticInfo_swap_left`,
  `PaperLib.InformationTheory.synergisticInfo_swap_target_left`,
  `PaperLib.InformationTheory.synergisticInfo_swap_target_right`: synergy decompositions and
  symmetries.
- `PaperLib.InformationTheory.coInformation_eq_mutualInfoRV_sub_condMutualInfoRVReal`,
  `PaperLib.InformationTheory.coInformation_perm`,
  `PaperLib.InformationTheory.externalInfo_nonneg`,
  `PaperLib.InformationTheory.externalInfo_le_shannonEntropyRVReal`: co-information permutation
  symmetry and external information bounds.
- `PaperLib.InformationTheory.uniqueInfo_gacsKornerCommonInfo_symm`,
  `PaperLib.InformationTheory.synergisticInfo_gacsKornerCommonInfo_perm`,
  `PaperLib.InformationTheory.setIntersectionRed_erase_fin3_eq_of_isGacsKornerTight`,
  `PaperLib.InformationTheory.uniqueInfo_setIntersectionRed_symm_of_isGacsKornerTight`,
  `PaperLib.InformationTheory.synergisticInfo_setIntersectionRed_perm_of_isGacsKornerTight`:
  target-symmetry transfer under Gács–Körner common information and tightness.
- `PaperLib.InformationTheory.shannonEntropyRVReal_triple_eq_pid`,
  `PaperLib.InformationTheory.totalCorrelation_eq_pid`,
  `PaperLib.InformationTheory.coInformation_eq_pid`: trivariate joint entropy, total
  correlation, and co-information decompositions.
- `PaperLib.InformationTheory.eq_zero_of_mutualInfoRV_eq_zero`,
  `PaperLib.InformationTheory.eq_zero_of_condEntropyRVReal_eq_zero`,
  `PaperLib.InformationTheory.detRefines_of_condMutualInfoRVReal_eq_zero`,
  `PaperLib.InformationTheory.shannonEntropyRVReal_bottleneck_eq_mutualInfoRV`,
  `PaperLib.InformationTheory.shannonEntropyRVReal_discarded_eq_condEntropyRVReal`,
  `PaperLib.InformationTheory.shannonEntropyRVReal_stacked_bottleneck_eq_gacsKornerCommonInfo`:
  direct vanishing laws and minimal-sufficient deterministic bottleneck theorems.

## References

- P. L. Williams and R. D. Beer, *Nonnegative Decomposition of Multivariate Information* (2010),
  arXiv:1004.2515, doi:10.48550/arxiv.1004.2515.
- S. Watanabe, *Information Theoretical Analysis of Multivariate Correlation* (1960), *IBM Journal
  of Research and Development* 4, no. 1, 66–82, doi:10.1147/rd.41.0066.
- W. J. McGill, *Multivariate Information Transmission* (1954), *Psychometrika* 19, no. 2,
  97–116, doi:10.1007/bf02289159.
- A. P. Dawid, *Conditional Independence in Statistical Theory* (1979), *Journal of the Royal
  Statistical Society Series B* 41, no. 1, 1–31, doi:10.1111/j.2517-6161.1979.tb01052.x.
- T. M. Cover and J. A. Thomas, *Elements of Information Theory* (2006), 2nd ed.,
  Wiley-Interscience, Hoboken, NJ, doi:10.1002/047174882x, ISBN 978-0-471-24195-9.
- I. Csiszár and J. Körner, *Information Theory: Coding Theorems for Discrete Memoryless Systems*
  (2011), 2nd ed., Cambridge University Press, ISBN 978-0-521-19681-9.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set InformationTheory

namespace PaperLib.InformationTheory

section UniqueDefinitions

variable {Ω α₁ α₂ β : Type*} [MeasurableSpace Ω]
  [MeasurableSpace α₁] [MeasurableSpace α₂] [MeasurableSpace β]

/-- Unique information $\mathrm{Un}_{\mathrm{Red}}(Y; X_1 \mid X_2; P) =
I_{P,\mathbb{R}}(X_1; Y) - \mathrm{Red}$ from $X_1$ to target $Y$ given redundancy `red`. -/
@[expose] def uniqueInfo (P : Measure Ω) (Y : Ω → β) (X₁ : Ω → α₁) (red : ℝ) : ℝ :=
  (mutualInfoRV X₁ Y P).toReal - red

/-- Definitional unfolding of `uniqueInfo`. -/
lemma uniqueInfo_def (P : Measure Ω) (Y : Ω → β) (X₁ : Ω → α₁) (red : ℝ) :
    uniqueInfo P Y X₁ red = (mutualInfoRV X₁ Y P).toReal - red := by rfl

/-- Adding redundancy back to unique information recovers pairwise mutual information. -/
@[simp]
lemma uniqueInfo_add_red (P : Measure Ω) (Y : Ω → β) (X₁ : Ω → α₁) (red : ℝ) :
    uniqueInfo P Y X₁ red + red = (mutualInfoRV X₁ Y P).toReal := by
  rw [uniqueInfo_def]; ring

/-- Unique information is nonnegative whenever `red ≤ I_{P,ℝ}(X₁; Y)`. -/
lemma uniqueInfo_nonneg_of_le (P : Measure Ω) (Y : Ω → β) (X₁ : Ω → α₁) {red : ℝ}
    (hred : red ≤ (mutualInfoRV X₁ Y P).toReal) :
    0 ≤ uniqueInfo P Y X₁ red := by
  rw [uniqueInfo_def]; linarith

/-- Unique information is bounded above by $I_{P,\mathbb{R}}(X_1; Y)$ whenever `0 ≤ red`. -/
lemma uniqueInfo_le_mutualInfoRV (P : Measure Ω) (Y : Ω → β) (X₁ : Ω → α₁) {red : ℝ}
    (hred : 0 ≤ red) :
    uniqueInfo P Y X₁ red ≤ (mutualInfoRV X₁ Y P).toReal := by
  rw [uniqueInfo_def]; linarith

/-- **Unique-information symmetry** under target-symmetric redundancy: when
$\mathrm{Red}(X_1; X_2, X_3) = \mathrm{Red}(X_2; X_1, X_3)$,
$\mathrm{Un}(X_1; X_2) = \mathrm{Un}(X_2; X_1)$. -/
theorem uniqueInfo_comm
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X₁ : Ω → α₁} {X₂ : Ω → α₂}
    (hX₁ : Measurable X₁) (hX₂ : Measurable X₂)
    {red₁₂ red₂₁ : ℝ} (hred : red₁₂ = red₂₁) :
    uniqueInfo P X₁ X₂ red₁₂ = uniqueInfo P X₂ X₁ red₂₁ := by
  rw [uniqueInfo_def, uniqueInfo_def, mutualInfoRV_comm hX₂.aemeasurable hX₁.aemeasurable, hred]

end UniqueDefinitions

section PidDefinitions

variable {Ω α₁ α₂ α₃ β ι : Type*} [MeasurableSpace Ω]
  [Fintype α₁] [Fintype α₂] [Fintype α₃] [Fintype β]
  [MeasurableSpace α₁] [MeasurableSpace α₂] [MeasurableSpace α₃] [MeasurableSpace β]

/-- Synergistic information
$\mathrm{Syn}_{\mathrm{Red}}(Y; X_1, X_2; P) =
H_{P,\mathbb{R}}(Y \mid X_2) - H_{P,\mathbb{R}}(Y \mid (X_1, X_2)) -
\mathrm{Un}_{\mathrm{Red}}(Y; X_1 \mid X_2; P)$. -/
@[expose] def synergisticInfo (P : Measure Ω) (Y : Ω → β) (X₁ : Ω → α₁) (X₂ : Ω → α₂)
    (red : ℝ) : ℝ :=
  condEntropyRVReal Y X₂ P - condEntropyRVReal Y (fun ω ↦ (X₁ ω, X₂ ω)) P -
    uniqueInfo P Y X₁ red

/-- Definitional unfolding of `synergisticInfo`. -/
lemma synergisticInfo_def
    (P : Measure Ω) (Y : Ω → β) (X₁ : Ω → α₁) (X₂ : Ω → α₂) (red : ℝ) :
    synergisticInfo P Y X₁ X₂ red =
      condEntropyRVReal Y X₂ P - condEntropyRVReal Y (fun ω ↦ (X₁ ω, X₂ ω)) P -
        uniqueInfo P Y X₁ red := by rfl

/-- Sum of synergistic and unique information equals conditional mutual information
$H_{P,\mathbb{R}}(Y \mid X_2) - H_{P,\mathbb{R}}(Y \mid (X_1, X_2))$. -/
theorem synergisticInfo_add_uniqueInfo
    (P : Measure Ω) (Y : Ω → β) (X₁ : Ω → α₁) (X₂ : Ω → α₂) (red : ℝ) :
    synergisticInfo P Y X₁ X₂ red + uniqueInfo P Y X₁ red =
      condEntropyRVReal Y X₂ P - condEntropyRVReal Y (fun ω ↦ (X₁ ω, X₂ ω)) P := by
  rw [synergisticInfo_def]; ring

/-- Trivariate total correlation
$\mathrm{TC}_P(X_1, X_2, X_3) = H_{P,\mathbb{R}}(X_1) + H_{P,\mathbb{R}}(X_2) +
H_{P,\mathbb{R}}(X_3) - H_{P,\mathbb{R}}(X_1, (X_2, X_3))$. -/
@[expose] def totalCorrelation (P : Measure Ω) (X₁ : Ω → α₁) (X₂ : Ω → α₂) (X₃ : Ω → α₃) : ℝ :=
  shannonEntropyRVReal X₁ P + shannonEntropyRVReal X₂ P + shannonEntropyRVReal X₃ P -
    shannonEntropyRVReal (fun ω ↦ (X₁ ω, (X₂ ω, X₃ ω))) P

/-- Definitional unfolding of `totalCorrelation`. -/
lemma totalCorrelation_def (P : Measure Ω) (X₁ : Ω → α₁) (X₂ : Ω → α₂) (X₃ : Ω → α₃) :
    totalCorrelation P X₁ X₂ X₃ =
      shannonEntropyRVReal X₁ P + shannonEntropyRVReal X₂ P + shannonEntropyRVReal X₃ P -
        shannonEntropyRVReal (fun ω ↦ (X₁ ω, (X₂ ω, X₃ ω))) P := by rfl

/-- Trivariate co-information (intersection information)
$\mathrm{CoI}_P(X_1, X_2, X_3) = H_{P,\mathbb{R}}(X_1, (X_2, X_3)) +
\sum_{i=1}^3 H_{P,\mathbb{R}}(X_i) - \sum_{1 \le i < j \le 3} H_{P,\mathbb{R}}(X_i, X_j)$. -/
@[expose] def coInformation (P : Measure Ω) (X₁ : Ω → α₁) (X₂ : Ω → α₂) (X₃ : Ω → α₃) : ℝ :=
  shannonEntropyRVReal (fun ω ↦ (X₁ ω, (X₂ ω, X₃ ω))) P +
    shannonEntropyRVReal X₁ P + shannonEntropyRVReal X₂ P + shannonEntropyRVReal X₃ P -
    shannonEntropyRVReal (fun ω ↦ (X₁ ω, X₂ ω)) P -
    shannonEntropyRVReal (fun ω ↦ (X₁ ω, X₃ ω)) P -
    shannonEntropyRVReal (fun ω ↦ (X₂ ω, X₃ ω)) P

/-- Definitional unfolding of `coInformation`. -/
lemma coInformation_def (P : Measure Ω) (X₁ : Ω → α₁) (X₂ : Ω → α₂) (X₃ : Ω → α₃) :
    coInformation P X₁ X₂ X₃ =
      shannonEntropyRVReal (fun ω ↦ (X₁ ω, (X₂ ω, X₃ ω))) P +
        shannonEntropyRVReal X₁ P + shannonEntropyRVReal X₂ P + shannonEntropyRVReal X₃ P -
        shannonEntropyRVReal (fun ω ↦ (X₁ ω, X₂ ω)) P -
        shannonEntropyRVReal (fun ω ↦ (X₁ ω, X₃ ω)) P -
        shannonEntropyRVReal (fun ω ↦ (X₂ ω, X₃ ω)) P := by rfl

/-- External information $\mathrm{Ext}_P(Y \mid X) = H_{P,\mathbb{R}}(Y \mid X)$ of a variable $Y$
relative to a finite family $X = (X_i)_{i \in \iota}$ of system variables. -/
@[expose] def externalInfo [Fintype ι] [DecidableEq ι] {δ : ι → Type*}
    [∀ i, Fintype (δ i)] [∀ i, MeasurableSpace (δ i)]
    (P : Measure Ω) (Y : Ω → β) (X : Π i : ι, Ω → δ i) : ℝ :=
  condEntropyRVReal Y (fun ω i ↦ X i ω) P

/-- Definitional unfolding of `externalInfo`. -/
lemma externalInfo_def [Fintype ι] [DecidableEq ι] {δ : ι → Type*}
    [∀ i, Fintype (δ i)] [∀ i, MeasurableSpace (δ i)]
    (P : Measure Ω) (Y : Ω → β) (X : Π i : ι, Ω → δ i) :
    externalInfo P Y X = condEntropyRVReal Y (fun ω i ↦ X i ω) P := by rfl

end PidDefinitions

section ExternalInfoUpper

variable {Ω β ι : Type*} [MeasurableSpace Ω] [Fintype β] [MeasurableSpace β]
  [MeasurableSingletonClass β] [Fintype ι] [DecidableEq ι] {δ : ι → Type*}
  [∀ i, Fintype (δ i)] [∀ i, MeasurableSpace (δ i)] [∀ i, MeasurableSingletonClass (δ i)]

/-- External information is nonnegative on probability spaces. -/
lemma externalInfo_nonneg
    (P : Measure Ω) [IsProbabilityMeasure P] (Y : Ω → β) (X : Π i : ι, Ω → δ i) :
    0 ≤ externalInfo P Y X :=
  condEntropyRVReal_nonneg _ _ P

/-- External information is bounded above by the marginal Shannon entropy $H_{P,\mathbb{R}}(Y)$. -/
lemma externalInfo_le_shannonEntropyRVReal
    (P : Measure Ω) [IsProbabilityMeasure P]
    {Y : Ω → β} {X : Π i : ι, Ω → δ i} (hY : Measurable Y) (hX : ∀ i, Measurable (X i)) :
    externalInfo P Y X ≤ shannonEntropyRVReal Y P :=
  condEntropyRVReal_le_shannonEntropyRVReal hY.aemeasurable
    (AEMeasurable.of_eval fun i ↦ (hX i).aemeasurable)

end ExternalInfoUpper

section PidIdentitiesAndSymmetry

variable {Ω α₁ α₂ α₃ β : Type*} [MeasurableSpace Ω]
  [Fintype α₁] [Fintype α₂] [Fintype α₃] [Fintype β]
  [MeasurableSpace α₁] [MeasurableSpace α₂] [MeasurableSpace α₃] [MeasurableSpace β]
  [MeasurableSingletonClass α₁] [MeasurableSingletonClass α₂] [MeasurableSingletonClass α₃]
  [MeasurableSingletonClass β]

private lemma shannonEntropyRVReal_triple_assoc
    {P : Measure Ω}
    {X₁ : Ω → α₁} {X₂ : Ω → α₂} {X₃ : Ω → α₃}
    (hX₁ : Measurable X₁) (hX₂ : Measurable X₂) (hX₃ : Measurable X₃) :
    shannonEntropyRVReal (fun ω ↦ (X₁ ω, (X₂ ω, X₃ ω))) P =
      shannonEntropyRVReal (fun ω ↦ ((X₁ ω, X₂ ω), X₃ ω)) P := by
  change _ = shannonEntropyRVReal (MeasurableEquiv.prodAssoc.symm ∘
    fun ω ↦ (X₁ ω, (X₂ ω, X₃ ω))) P
  exact (shannonEntropyRVReal_comp_equiv MeasurableEquiv.prodAssoc.symm
    (hX₁.prodMk (hX₂.prodMk hX₃)).aemeasurable).symm

/-- **Joint mutual information decomposition**: for source-symmetric redundancy values
`red₁₂ = red₂₁`, the four PID atoms sum to $I_{P,\mathbb{R}}(Y; (X_1, X_2))$. -/
theorem synergisticInfo_add_red_add_uniqueInfo
    {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → β} {X₁ : Ω → α₁} {X₂ : Ω → α₂}
    (hY : Measurable Y) (hX₁ : Measurable X₁) (hX₂ : Measurable X₂)
    {red₁₂ red₂₁ : ℝ} (hred : red₁₂ = red₂₁) :
    synergisticInfo P Y X₁ X₂ red₁₂ + red₁₂ +
      uniqueInfo P Y X₁ red₁₂ + uniqueInfo P Y X₂ red₂₁ =
      (mutualInfoRV Y (fun ω ↦ (X₁ ω, X₂ ω)) P).toReal := by
  have hmi2 : (mutualInfoRV X₂ Y P).toReal =
      shannonEntropyRVReal Y P - condEntropyRVReal Y X₂ P := by
    rw [mutualInfoRV_comm hX₂.aemeasurable hY.aemeasurable,
      toReal_mutualInfoRV_eq_sub_condEntropyRVReal hY.aemeasurable hX₂.aemeasurable]
  have hmi12 : (mutualInfoRV Y (fun ω ↦ (X₁ ω, X₂ ω)) P).toReal =
      shannonEntropyRVReal Y P - condEntropyRVReal Y (fun ω ↦ (X₁ ω, X₂ ω)) P :=
    toReal_mutualInfoRV_eq_sub_condEntropyRVReal hY.aemeasurable (hX₁.prodMk hX₂).aemeasurable
  rw [synergisticInfo_def, uniqueInfo_def, uniqueInfo_def, hmi2, hmi12, hred]
  ring

/-- **Co-information identity**:
$\mathrm{Syn}_{\mathrm{Red}}(X_3; X_1, X_2; P) = \mathrm{Red} - \mathrm{CoI}_P(X_1, X_2, X_3)$. -/
theorem synergisticInfo_eq_red_sub_coInformation
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X₁ : Ω → α₁} {X₂ : Ω → α₂} {X₃ : Ω → α₃}
    (hX₁ : Measurable X₁) (hX₂ : Measurable X₂) (hX₃ : Measurable X₃) (red : ℝ) :
    synergisticInfo P X₃ X₁ X₂ red = red - coInformation P X₁ X₂ X₃ := by
  have h123 : shannonEntropyRVReal (fun ω ↦ (X₁ ω, (X₂ ω, X₃ ω))) P =
      shannonEntropyRVReal (fun ω ↦ (X₁ ω, X₂ ω)) P +
        condEntropyRVReal X₃ (fun ω ↦ (X₁ ω, X₂ ω)) P := by
    rw [shannonEntropyRVReal_triple_assoc hX₁ hX₂ hX₃,
      shannonEntropyRVReal_prod_eq_left (hX₁.prodMk hX₂).aemeasurable hX₃.aemeasurable]
  have h23 : shannonEntropyRVReal (fun ω ↦ (X₂ ω, X₃ ω)) P =
      shannonEntropyRVReal X₂ P + condEntropyRVReal X₃ X₂ P :=
    shannonEntropyRVReal_prod_eq_left hX₂.aemeasurable hX₃.aemeasurable
  have hmi13 : (mutualInfoRV X₁ X₃ P).toReal =
      shannonEntropyRVReal X₁ P + shannonEntropyRVReal X₃ P -
        shannonEntropyRVReal (fun ω ↦ (X₁ ω, X₃ ω)) P :=
    toReal_mutualInfoRV_eq_add_sub_joint hX₁.aemeasurable hX₃.aemeasurable
  rw [synergisticInfo_def, uniqueInfo_def, coInformation_def, h123, h23, hmi13]
  ring

/-- Expresses co-information as
$I_{P,\mathbb{R}}(X_1; X_2) - I_{P,\mathbb{R}}(X_1; X_2 \mid X_3)$. -/
theorem coInformation_eq_mutualInfoRV_sub_condMutualInfoRVReal
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X₁ : Ω → α₁} {X₂ : Ω → α₂} {X₃ : Ω → α₃}
    (hX₁ : Measurable X₁) (hX₂ : Measurable X₂) (hX₃ : Measurable X₃) :
    coInformation P X₁ X₂ X₃ =
      (mutualInfoRV X₁ X₂ P).toReal - condMutualInfoRVReal X₁ X₂ X₃ P := by
  have hmi12 : (mutualInfoRV X₁ X₂ P).toReal =
      shannonEntropyRVReal X₁ P + shannonEntropyRVReal X₂ P -
        shannonEntropyRVReal (fun ω ↦ (X₁ ω, X₂ ω)) P :=
    toReal_mutualInfoRV_eq_add_sub_joint hX₁.aemeasurable hX₂.aemeasurable
  have hcmi : condMutualInfoRVReal X₁ X₂ X₃ P =
      shannonEntropyRVReal (fun ω ↦ (X₁ ω, X₃ ω)) P +
        shannonEntropyRVReal (fun ω ↦ (X₂ ω, X₃ ω)) P -
        shannonEntropyRVReal (fun ω ↦ (X₁ ω, (X₂ ω, X₃ ω))) P -
        shannonEntropyRVReal X₃ P := by
    rw [condMutualInfoRVReal_eq_joint hX₁.aemeasurable hX₂.aemeasurable hX₃.aemeasurable,
      shannonEntropyRVReal_triple_assoc hX₁ hX₂ hX₃]
  rw [coInformation_def, hmi12, hcmi]
  ring

/-- Co-information is invariant under swapping its first two variables. -/
theorem coInformation_swap_left
    {P : Measure Ω}
    {X₁ : Ω → α₁} {X₂ : Ω → α₂} {X₃ : Ω → α₃}
    (hX₁ : Measurable X₁) (hX₂ : Measurable X₂) (hX₃ : Measurable X₃) :
    coInformation P X₂ X₁ X₃ = coInformation P X₁ X₂ X₃ := by
  let eTriple : α₁ × (α₂ × α₃) ≃ᵐ α₂ × (α₁ × α₃) :=
    ⟨(Equiv.prodAssoc α₁ α₂ α₃).symm.trans
      (((Equiv.prodComm α₁ α₂).prodCongr (Equiv.refl α₃)).trans (Equiv.prodAssoc α₂ α₁ α₃)),
      Measurable.of_discrete, Measurable.of_discrete⟩
  have h123 : shannonEntropyRVReal (fun ω ↦ (X₂ ω, (X₁ ω, X₃ ω))) P =
      shannonEntropyRVReal (fun ω ↦ (X₁ ω, (X₂ ω, X₃ ω))) P := by
    change shannonEntropyRVReal (eTriple ∘ fun ω ↦ (X₁ ω, (X₂ ω, X₃ ω))) P = _
    exact shannonEntropyRVReal_comp_equiv eTriple (hX₁.prodMk (hX₂.prodMk hX₃)).aemeasurable
  have h12 : shannonEntropyRVReal (fun ω ↦ (X₂ ω, X₁ ω)) P =
      shannonEntropyRVReal (fun ω ↦ (X₁ ω, X₂ ω)) P := by
    change shannonEntropyRVReal (MeasurableEquiv.prodComm ∘ fun ω ↦ (X₁ ω, X₂ ω)) P = _
    exact shannonEntropyRVReal_comp_equiv MeasurableEquiv.prodComm (hX₁.prodMk hX₂).aemeasurable
  rw [coInformation_def, coInformation_def, h123, h12]
  ring

/-- Co-information is invariant under swapping its last two variables. -/
theorem coInformation_swap_right
    {P : Measure Ω}
    {X₁ : Ω → α₁} {X₂ : Ω → α₂} {X₃ : Ω → α₃}
    (hX₁ : Measurable X₁) (hX₂ : Measurable X₂) (hX₃ : Measurable X₃) :
    coInformation P X₁ X₃ X₂ = coInformation P X₁ X₂ X₃ := by
  let eTriple : α₁ × (α₂ × α₃) ≃ᵐ α₁ × (α₃ × α₂) :=
    (MeasurableEquiv.refl α₁).prodCongr MeasurableEquiv.prodComm
  have h123 : shannonEntropyRVReal (fun ω ↦ (X₁ ω, (X₃ ω, X₂ ω))) P =
      shannonEntropyRVReal (fun ω ↦ (X₁ ω, (X₂ ω, X₃ ω))) P := by
    change shannonEntropyRVReal (eTriple ∘ fun ω ↦ (X₁ ω, (X₂ ω, X₃ ω))) P = _
    exact shannonEntropyRVReal_comp_equiv eTriple (hX₁.prodMk (hX₂.prodMk hX₃)).aemeasurable
  have h23 : shannonEntropyRVReal (fun ω ↦ (X₃ ω, X₂ ω)) P =
      shannonEntropyRVReal (fun ω ↦ (X₂ ω, X₃ ω)) P := by
    change shannonEntropyRVReal (MeasurableEquiv.prodComm ∘ fun ω ↦ (X₂ ω, X₃ ω)) P = _
    exact shannonEntropyRVReal_comp_equiv MeasurableEquiv.prodComm (hX₂.prodMk hX₃).aemeasurable
  rw [coInformation_def, coInformation_def, h123, h23]
  ring

/-- Co-information is invariant under cyclic permutation of its three variables. -/
theorem coInformation_cycle
    {P : Measure Ω}
    {X₁ : Ω → α₁} {X₂ : Ω → α₂} {X₃ : Ω → α₃}
    (hX₁ : Measurable X₁) (hX₂ : Measurable X₂) (hX₃ : Measurable X₃) :
    coInformation P X₂ X₃ X₁ = coInformation P X₁ X₂ X₃ :=
  (coInformation_swap_right hX₂ hX₁ hX₃).trans (coInformation_swap_left hX₁ hX₂ hX₃)

private lemma shannonEntropyRVReal_pair_self
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → α₁} (hX : Measurable X) :
    shannonEntropyRVReal (fun ω ↦ (X ω, X ω)) P = shannonEntropyRVReal X P := by
  have hid : condEntropyRVReal X X P = 0 :=
    condEntropyRVReal_comp_self (g := id) measurable_id hX.aemeasurable
  rw [shannonEntropyRVReal_prod_eq_left hX.aemeasurable hX.aemeasurable, hid, add_zero]

/-- Co-information is invariant under arbitrary permutations `σ : Equiv.Perm (Fin 3)` of a
dependent 3-variable family. -/
theorem coInformation_perm
    {P : Measure Ω} [IsProbabilityMeasure P]
    {δ : Fin 3 → Type*} [∀ i, Fintype (δ i)] [∀ i, MeasurableSpace (δ i)]
    [∀ i, MeasurableSingletonClass (δ i)]
    {X : Π i : Fin 3, Ω → δ i} (hX : ∀ i, Measurable (X i)) (σ : Equiv.Perm (Fin 3)) :
    coInformation P (X (σ 0)) (X (σ 1)) (X (σ 2)) =
      coInformation P (X 0) (X 1) (X 2) := by
  have hmem3 : ∀ i : Fin 3, i = σ 0 ∨ i = σ 1 ∨ i = σ 2 := fun i ↦ by
    have h := (σ.apply_symm_apply i).symm
    rcases Fin.eq_zero_or_eq_succ (σ.symm i) with h0 | ⟨j, hj⟩
    · exact Or.inl (h.trans (congrArg σ h0))
    · fin_cases j
      · exact Or.inr (Or.inl (h.trans (congrArg σ hj)))
      · exact Or.inr (Or.inr (h.trans (congrArg σ hj)))
  let f : (Π i : Fin 3, δ i) → δ (σ 0) × (δ (σ 1) × δ (σ 2)) :=
    fun v ↦ (v (σ 0), (v (σ 1), v (σ 2)))
  let g : δ (σ 0) × (δ (σ 1) × δ (σ 2)) → Π i : Fin 3, δ i := fun w i ↦
    if h0 : i = σ 0 then h0 ▸ w.1
    else if h1 : i = σ 1 then h1 ▸ w.2.1
    else
      have h2 : i = σ 2 := ((hmem3 i).resolve_left h0).resolve_left h1
      h2 ▸ w.2.2
  have hfg : Function.LeftInverse g f := fun v ↦ by
    ext i
    dsimp [f, g]
    split_ifs with h0 h1
    · subst h0; rfl
    · subst h1; rfl
    · have h2 : i = σ 2 := ((hmem3 i).resolve_left h0).resolve_left h1
      subst h2; rfl
  have hgf : Function.RightInverse g f := fun w ↦ by
    rcases w with ⟨w0, w1, w2⟩
    dsimp [f, g]
    have h01 : σ 1 ≠ σ 0 := σ.injective.ne (by decide)
    have h02 : σ 2 ≠ σ 0 := σ.injective.ne (by decide)
    have h12 : σ 2 ≠ σ 1 := σ.injective.ne (by decide)
    ext1
    · simp
    · ext1 <;> simp [h01, h02, h12]
  let eTriple : (Π i : Fin 3, δ i) ≃ᵐ δ (σ 0) × (δ (σ 1) × δ (σ 2)) :=
    ⟨⟨f, g, hfg, hgf⟩, Measurable.of_discrete, Measurable.of_discrete⟩
  have hXev : AEMeasurable (fun ω i ↦ X i ω) P :=
    AEMeasurable.of_eval fun i ↦ (hX i).aemeasurable
  have hjoint : shannonEntropyRVReal (fun ω ↦ (X (σ 0) ω, (X (σ 1) ω, X (σ 2) ω))) P =
      shannonEntropyRVReal (fun ω i ↦ X i ω) P := by
    change shannonEntropyRVReal (eTriple ∘ fun ω i ↦ X i ω) P = _
    exact shannonEntropyRVReal_comp_equiv eTriple hXev
  have hjoint0 : shannonEntropyRVReal (fun ω ↦ (X 0 ω, (X 1 ω, X 2 ω))) P =
      shannonEntropyRVReal (fun ω i ↦ X i ω) P := by
    let e0 : (Π i : Fin 3, δ i) ≃ᵐ δ 0 × (δ 1 × δ 2) :=
      ⟨⟨fun v ↦ (v 0, (v 1, v 2)),
        fun w i ↦ match i with | ⟨0, _⟩ => w.1 | ⟨1, _⟩ => w.2.1 | ⟨2, _⟩ => w.2.2,
        fun v ↦ by ext i; fin_cases i <;> rfl,
        fun ⟨w0, w1, w2⟩ ↦ rfl⟩,
        Measurable.of_discrete, Measurable.of_discrete⟩
    change shannonEntropyRVReal (e0 ∘ fun ω i ↦ X i ω) P = _
    exact shannonEntropyRVReal_comp_equiv e0 hXev
  have hmarg :
      shannonEntropyRVReal (X (σ 0)) P + shannonEntropyRVReal (X (σ 1)) P +
        shannonEntropyRVReal (X (σ 2)) P =
      shannonEntropyRVReal (X 0) P + shannonEntropyRVReal (X 1) P +
        shannonEntropyRVReal (X 2) P := by
    have hsum := Fintype.sum_equiv σ
      (fun i : Fin 3 ↦ shannonEntropyRVReal (X (σ i)) P)
      (fun i : Fin 3 ↦ shannonEntropyRVReal (X i) P) fun _ ↦ rfl
    simpa only [Fin.sum_univ_three, Fin.isValue, add_assoc] using hsum
  let pairH : Fin 3 → Fin 3 → ℝ := fun i j ↦
    shannonEntropyRVReal (fun ω ↦ (X i ω, X j ω)) P
  have hpair_symm : ∀ i j : Fin 3, pairH i j = pairH j i := fun i j ↦ by
    change shannonEntropyRVReal (MeasurableEquiv.prodComm ∘ fun ω ↦ (X j ω, X i ω)) P = _
    exact shannonEntropyRVReal_comp_equiv MeasurableEquiv.prodComm
      ((hX j).prodMk (hX i)).aemeasurable
  have hpair_sum :
      (∑ i : Fin 3, ∑ j : Fin 3, pairH (σ i) (σ j)) = ∑ i : Fin 3, ∑ j : Fin 3, pairH i j := by
    rw [Fintype.sum_equiv σ
      (fun i ↦ ∑ j : Fin 3, pairH (σ i) (σ j))
      (fun i ↦ ∑ j : Fin 3, pairH i (σ j)) fun _ ↦ rfl]
    exact Finset.sum_congr rfl fun i _ ↦
      Fintype.sum_equiv σ (fun j ↦ pairH i (σ j)) (fun j ↦ pairH i j) fun _ ↦ rfl
  simp only [Fin.sum_univ_three, Fin.isValue] at hpair_sum
  have hdiagσ :
      pairH (σ 0) (σ 0) + pairH (σ 1) (σ 1) + pairH (σ 2) (σ 2) =
      shannonEntropyRVReal (X (σ 0)) P + shannonEntropyRVReal (X (σ 1)) P +
        shannonEntropyRVReal (X (σ 2)) P := by
    simp only [pairH, shannonEntropyRVReal_pair_self (hX _)]
  have hdiag0 :
      pairH 0 0 + pairH 1 1 + pairH 2 2 =
      shannonEntropyRVReal (X 0) P + shannonEntropyRVReal (X 1) P +
        shannonEntropyRVReal (X 2) P := by
    simp only [pairH, shannonEntropyRVReal_pair_self (hX _)]
  have hpair3 :
      pairH (σ 0) (σ 1) + pairH (σ 0) (σ 2) + pairH (σ 1) (σ 2) =
      pairH 0 1 + pairH 0 2 + pairH 1 2 := by
    have h10 := hpair_symm (σ 1) (σ 0)
    have h20 := hpair_symm (σ 2) (σ 0)
    have h21 := hpair_symm (σ 2) (σ 1)
    have h01 := hpair_symm 1 0
    have h02 := hpair_symm 2 0
    have h12 := hpair_symm 2 1
    linarith
  rw [coInformation_def, coInformation_def, hjoint, hjoint0]
  change shannonEntropyRVReal (fun ω i ↦ X i ω) P +
      shannonEntropyRVReal (X (σ 0)) P + shannonEntropyRVReal (X (σ 1)) P +
      shannonEntropyRVReal (X (σ 2)) P -
      pairH (σ 0) (σ 1) - pairH (σ 0) (σ 2) - pairH (σ 1) (σ 2) =
    shannonEntropyRVReal (fun ω i ↦ X i ω) P +
      shannonEntropyRVReal (X 0) P + shannonEntropyRVReal (X 1) P +
      shannonEntropyRVReal (X 2) P -
      pairH 0 1 - pairH 0 2 - pairH 1 2
  linarith

/-- Synergistic information is invariant under swapping its two source variables. -/
theorem synergisticInfo_swap_left
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X₁ : Ω → α₁} {X₂ : Ω → α₂} {X₃ : Ω → α₃}
    (hX₁ : Measurable X₁) (hX₂ : Measurable X₂) (hX₃ : Measurable X₃) (red : ℝ) :
    synergisticInfo P X₃ X₂ X₁ red = synergisticInfo P X₃ X₁ X₂ red := by
  rw [synergisticInfo_eq_red_sub_coInformation hX₂ hX₁ hX₃ red,
    synergisticInfo_eq_red_sub_coInformation hX₁ hX₂ hX₃ red,
    coInformation_swap_left hX₁ hX₂ hX₃]

/-- Synergistic information is invariant under swapping the target with the first source when the
common redundancy value `red` is preserved. -/
theorem synergisticInfo_swap_target_left
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X₁ : Ω → α₁} {X₂ : Ω → α₂} {X₃ : Ω → α₃}
    (hX₁ : Measurable X₁) (hX₂ : Measurable X₂) (hX₃ : Measurable X₃) (red : ℝ) :
    synergisticInfo P X₁ X₃ X₂ red = synergisticInfo P X₃ X₁ X₂ red := by
  rw [synergisticInfo_eq_red_sub_coInformation hX₃ hX₂ hX₁ red,
    synergisticInfo_eq_red_sub_coInformation hX₁ hX₂ hX₃ red,
    ← coInformation_cycle hX₃ hX₂ hX₁, coInformation_swap_left hX₁ hX₂ hX₃]

/-- Synergistic information is invariant under swapping the target with the second source when the
common redundancy value `red` is preserved. -/
theorem synergisticInfo_swap_target_right
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X₁ : Ω → α₁} {X₂ : Ω → α₂} {X₃ : Ω → α₃}
    (hX₁ : Measurable X₁) (hX₂ : Measurable X₂) (hX₃ : Measurable X₃) (red : ℝ) :
    synergisticInfo P X₂ X₁ X₃ red = synergisticInfo P X₃ X₁ X₂ red := by
  rw [synergisticInfo_eq_red_sub_coInformation hX₁ hX₃ hX₂ red,
    synergisticInfo_eq_red_sub_coInformation hX₁ hX₂ hX₃ red,
    coInformation_swap_right hX₁ hX₂ hX₃]

/-- Target-inclusive Gács–Körner common information yields symmetric unique information across any
pair of variables in a 3-variable system. -/
theorem uniqueInfo_gacsKornerCommonInfo_symm
    {P : Measure Ω} [IsProbabilityMeasure P]
    {δ : Fin 3 → Type*} [∀ i, Fintype (δ i)] [∀ i, MeasurableSpace (δ i)]
    {X : Π i : Fin 3, Ω → δ i} (hX : ∀ i, Measurable (X i)) (i j : Fin 3) :
    uniqueInfo P (X i) (X j) (gacsKornerCommonInfo P X) =
      uniqueInfo P (X j) (X i) (gacsKornerCommonInfo P X) :=
  uniqueInfo_comm (hX i) (hX j) rfl

/-- Target-inclusive Gács–Körner common information yields permutation-invariant synergistic
information across all permutations `σ : Equiv.Perm (Fin 3)`. -/
theorem synergisticInfo_gacsKornerCommonInfo_perm
    {P : Measure Ω} [IsProbabilityMeasure P]
    {δ : Fin 3 → Type*} [∀ i, Fintype (δ i)] [∀ i, MeasurableSpace (δ i)]
    [∀ i, MeasurableSingletonClass (δ i)]
    {X : Π i : Fin 3, Ω → δ i} (hX : ∀ i, Measurable (X i)) (σ : Equiv.Perm (Fin 3)) :
    synergisticInfo P (X (σ 2)) (X (σ 0)) (X (σ 1)) (gacsKornerCommonInfo P X) =
      synergisticInfo P (X 2) (X 0) (X 1) (gacsKornerCommonInfo P X) := by
  rw [synergisticInfo_eq_red_sub_coInformation (hX (σ 0)) (hX (σ 1)) (hX (σ 2)),
    synergisticInfo_eq_red_sub_coInformation (hX 0) (hX 1) (hX 2),
    coInformation_perm hX σ]

/-- Under Gács–Körner tightness, target-excluded set-intersection redundancy is independent of
which variable $X_i$ is chosen as target. -/
theorem setIntersectionRed_erase_fin3_eq_of_isGacsKornerTight
    {δ : Fin 3 → Type*} [∀ i, Fintype (δ i)] [∀ i, MeasurableSpace (δ i)]
    {P : Measure Ω} {X : Π i : Fin 3, Ω → δ i}
    (hTight : IsGacsKornerTight P X) (i₁ i₂ : Fin 3) :
    setIntersectionRed P (fun j : {j : Fin 3 // j ≠ i₁} ↦ X j.1) (X i₁) =
      setIntersectionRed P (fun j : {j : Fin 3 // j ≠ i₂} ↦ X j.1) (X i₂) :=
  (setIntersectionRed_erase_eq_of_isGacsKornerTight hTight i₁).trans
    (setIntersectionRed_erase_eq_of_isGacsKornerTight hTight i₂).symm

/-- Under Gács–Körner tightness, target-excluded unique information is symmetric between any pair
of system variables. -/
theorem uniqueInfo_setIntersectionRed_symm_of_isGacsKornerTight
    {P : Measure Ω} [IsProbabilityMeasure P]
    {δ : Fin 3 → Type*} [∀ i, Fintype (δ i)] [∀ i, MeasurableSpace (δ i)]
    {X : Π i : Fin 3, Ω → δ i} (hX : ∀ i, Measurable (X i))
    (hTight : IsGacsKornerTight P X) (i j : Fin 3) :
    uniqueInfo P (X i) (X j)
        (setIntersectionRed P (fun k : {k : Fin 3 // k ≠ i} ↦ X k.1) (X i)) =
      uniqueInfo P (X j) (X i)
        (setIntersectionRed P (fun k : {k : Fin 3 // k ≠ j} ↦ X k.1) (X j)) :=
  uniqueInfo_comm (hX i) (hX j) (setIntersectionRed_erase_fin3_eq_of_isGacsKornerTight hTight i j)

/-- Under Gács–Körner tightness, target-excluded synergistic information is invariant under all
permutations `σ : Equiv.Perm (Fin 3)`. -/
theorem synergisticInfo_setIntersectionRed_perm_of_isGacsKornerTight
    {P : Measure Ω} [IsProbabilityMeasure P]
    {δ : Fin 3 → Type*} [∀ i, Fintype (δ i)] [∀ i, MeasurableSpace (δ i)]
    [∀ i, MeasurableSingletonClass (δ i)]
    {X : Π i : Fin 3, Ω → δ i} (hX : ∀ i, Measurable (X i))
    (hTight : IsGacsKornerTight P X) (σ : Equiv.Perm (Fin 3)) :
    synergisticInfo P (X (σ 2)) (X (σ 0)) (X (σ 1))
        (setIntersectionRed P (fun k : {k : Fin 3 // k ≠ σ 2} ↦ X k.1) (X (σ 2))) =
      synergisticInfo P (X 2) (X 0) (X 1)
        (setIntersectionRed P (fun k : {k : Fin 3 // k ≠ 2} ↦ X k.1) (X 2)) := by
  rw [setIntersectionRed_erase_fin3_eq_of_isGacsKornerTight hTight (σ 2) 2,
    synergisticInfo_eq_red_sub_coInformation (hX (σ 0)) (hX (σ 1)) (hX (σ 2)),
    synergisticInfo_eq_red_sub_coInformation (hX 0) (hX 1) (hX 2),
    coInformation_perm hX σ]

/-- **Joint entropy decomposition** for a trivariate system with common redundancy `red`:
$H(X_1, X_2, X_3) = \mathrm{Ext}_1 + \mathrm{Ext}_2 + \mathrm{Ext}_3 +
\mathrm{Un}_{12} + \mathrm{Un}_{13} + \mathrm{Un}_{23} + 2\,\mathrm{Syn} + \mathrm{Red}$. -/
theorem shannonEntropyRVReal_triple_eq_pid
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X₁ : Ω → α₁} {X₂ : Ω → α₂} {X₃ : Ω → α₃}
    (hX₁ : Measurable X₁) (hX₂ : Measurable X₂) (hX₃ : Measurable X₃) (red : ℝ) :
    shannonEntropyRVReal (fun ω ↦ (X₁ ω, (X₂ ω, X₃ ω))) P =
      condEntropyRVReal X₁ (fun ω ↦ (X₂ ω, X₃ ω)) P +
        condEntropyRVReal X₂ (fun ω ↦ (X₁ ω, X₃ ω)) P +
        condEntropyRVReal X₃ (fun ω ↦ (X₁ ω, X₂ ω)) P +
        uniqueInfo P X₁ X₂ red + uniqueInfo P X₁ X₃ red + uniqueInfo P X₂ X₃ red +
        2 * synergisticInfo P X₃ X₁ X₂ red + red := by
  have hext₁ : shannonEntropyRVReal (fun ω ↦ (X₁ ω, (X₂ ω, X₃ ω))) P =
      shannonEntropyRVReal (fun ω ↦ (X₂ ω, X₃ ω)) P +
        condEntropyRVReal X₁ (fun ω ↦ (X₂ ω, X₃ ω)) P :=
    shannonEntropyRVReal_prod_eq_right hX₁.aemeasurable (hX₂.prodMk hX₃).aemeasurable
  have h123_2 : shannonEntropyRVReal (fun ω ↦ (X₂ ω, (X₁ ω, X₃ ω))) P =
      shannonEntropyRVReal (fun ω ↦ (X₁ ω, (X₂ ω, X₃ ω))) P := by
    let e : α₁ × (α₂ × α₃) ≃ᵐ α₂ × (α₁ × α₃) :=
      ⟨(Equiv.prodAssoc α₁ α₂ α₃).symm.trans
        (((Equiv.prodComm α₁ α₂).prodCongr (Equiv.refl α₃)).trans (Equiv.prodAssoc α₂ α₁ α₃)),
        Measurable.of_discrete, Measurable.of_discrete⟩
    change shannonEntropyRVReal (e ∘ fun ω ↦ (X₁ ω, (X₂ ω, X₃ ω))) P = _
    exact shannonEntropyRVReal_comp_equiv e (hX₁.prodMk (hX₂.prodMk hX₃)).aemeasurable
  have hext₂ : shannonEntropyRVReal (fun ω ↦ (X₁ ω, (X₂ ω, X₃ ω))) P =
      shannonEntropyRVReal (fun ω ↦ (X₁ ω, X₃ ω)) P +
        condEntropyRVReal X₂ (fun ω ↦ (X₁ ω, X₃ ω)) P := by
    rw [← h123_2]
    exact shannonEntropyRVReal_prod_eq_right hX₂.aemeasurable (hX₁.prodMk hX₃).aemeasurable
  have hext₃ : shannonEntropyRVReal (fun ω ↦ (X₁ ω, (X₂ ω, X₃ ω))) P =
      shannonEntropyRVReal (fun ω ↦ (X₁ ω, X₂ ω)) P +
        condEntropyRVReal X₃ (fun ω ↦ (X₁ ω, X₂ ω)) P := by
    rw [shannonEntropyRVReal_triple_assoc hX₁ hX₂ hX₃]
    exact shannonEntropyRVReal_prod_eq_left (hX₁.prodMk hX₂).aemeasurable hX₃.aemeasurable
  have hun₁₂ : uniqueInfo P X₁ X₂ red =
      shannonEntropyRVReal X₁ P + shannonEntropyRVReal X₂ P -
        shannonEntropyRVReal (fun ω ↦ (X₁ ω, X₂ ω)) P - red := by
    rw [uniqueInfo_def, toReal_mutualInfoRV_eq_add_sub_joint hX₂.aemeasurable hX₁.aemeasurable,
      show shannonEntropyRVReal (fun ω ↦ (X₂ ω, X₁ ω)) P =
        shannonEntropyRVReal (fun ω ↦ (X₁ ω, X₂ ω)) P from by
        change shannonEntropyRVReal (MeasurableEquiv.prodComm ∘ fun ω ↦ (X₁ ω, X₂ ω)) P = _
        exact shannonEntropyRVReal_comp_equiv MeasurableEquiv.prodComm
          (hX₁.prodMk hX₂).aemeasurable]
    ring
  have hun₁₃ : uniqueInfo P X₁ X₃ red =
      shannonEntropyRVReal X₁ P + shannonEntropyRVReal X₃ P -
        shannonEntropyRVReal (fun ω ↦ (X₁ ω, X₃ ω)) P - red := by
    rw [uniqueInfo_def, toReal_mutualInfoRV_eq_add_sub_joint hX₃.aemeasurable hX₁.aemeasurable,
      show shannonEntropyRVReal (fun ω ↦ (X₃ ω, X₁ ω)) P =
        shannonEntropyRVReal (fun ω ↦ (X₁ ω, X₃ ω)) P from by
        change shannonEntropyRVReal (MeasurableEquiv.prodComm ∘ fun ω ↦ (X₁ ω, X₃ ω)) P = _
        exact shannonEntropyRVReal_comp_equiv MeasurableEquiv.prodComm
          (hX₁.prodMk hX₃).aemeasurable]
    ring
  have hun₂₃ : uniqueInfo P X₂ X₃ red =
      shannonEntropyRVReal X₂ P + shannonEntropyRVReal X₃ P -
        shannonEntropyRVReal (fun ω ↦ (X₂ ω, X₃ ω)) P - red := by
    rw [uniqueInfo_def, toReal_mutualInfoRV_eq_add_sub_joint hX₃.aemeasurable hX₂.aemeasurable,
      show shannonEntropyRVReal (fun ω ↦ (X₃ ω, X₂ ω)) P =
        shannonEntropyRVReal (fun ω ↦ (X₂ ω, X₃ ω)) P from by
        change shannonEntropyRVReal (MeasurableEquiv.prodComm ∘ fun ω ↦ (X₂ ω, X₃ ω)) P = _
        exact shannonEntropyRVReal_comp_equiv MeasurableEquiv.prodComm
          (hX₂.prodMk hX₃).aemeasurable]
    ring
  have hsyn : synergisticInfo P X₃ X₁ X₂ red = red - coInformation P X₁ X₂ X₃ :=
    synergisticInfo_eq_red_sub_coInformation hX₁ hX₂ hX₃ red
  rw [hun₁₂, hun₁₃, hun₂₃, hsyn, coInformation_def]
  linarith

/-- **Total correlation decomposition** for a trivariate system with common redundancy `red`:
$\mathrm{TC}_P(X_1, X_2, X_3) =
\mathrm{Un}_{12} + \mathrm{Un}_{13} + \mathrm{Un}_{23} + \mathrm{Syn} + 2\,\mathrm{Red}$. -/
theorem totalCorrelation_eq_pid
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X₁ : Ω → α₁} {X₂ : Ω → α₂} {X₃ : Ω → α₃}
    (hX₁ : Measurable X₁) (hX₂ : Measurable X₂) (hX₃ : Measurable X₃) (red : ℝ) :
    totalCorrelation P X₁ X₂ X₃ =
      uniqueInfo P X₁ X₂ red + uniqueInfo P X₁ X₃ red + uniqueInfo P X₂ X₃ red +
        synergisticInfo P X₃ X₁ X₂ red + 2 * red := by
  have hun₁₂ : uniqueInfo P X₁ X₂ red =
      shannonEntropyRVReal X₁ P + shannonEntropyRVReal X₂ P -
        shannonEntropyRVReal (fun ω ↦ (X₁ ω, X₂ ω)) P - red := by
    rw [uniqueInfo_def, toReal_mutualInfoRV_eq_add_sub_joint hX₂.aemeasurable hX₁.aemeasurable,
      show shannonEntropyRVReal (fun ω ↦ (X₂ ω, X₁ ω)) P =
        shannonEntropyRVReal (fun ω ↦ (X₁ ω, X₂ ω)) P from by
        change shannonEntropyRVReal (MeasurableEquiv.prodComm ∘ fun ω ↦ (X₁ ω, X₂ ω)) P = _
        exact shannonEntropyRVReal_comp_equiv MeasurableEquiv.prodComm
          (hX₁.prodMk hX₂).aemeasurable]
    ring
  have hun₁₃ : uniqueInfo P X₁ X₃ red =
      shannonEntropyRVReal X₁ P + shannonEntropyRVReal X₃ P -
        shannonEntropyRVReal (fun ω ↦ (X₁ ω, X₃ ω)) P - red := by
    rw [uniqueInfo_def, toReal_mutualInfoRV_eq_add_sub_joint hX₃.aemeasurable hX₁.aemeasurable,
      show shannonEntropyRVReal (fun ω ↦ (X₃ ω, X₁ ω)) P =
        shannonEntropyRVReal (fun ω ↦ (X₁ ω, X₃ ω)) P from by
        change shannonEntropyRVReal (MeasurableEquiv.prodComm ∘ fun ω ↦ (X₁ ω, X₃ ω)) P = _
        exact shannonEntropyRVReal_comp_equiv MeasurableEquiv.prodComm
          (hX₁.prodMk hX₃).aemeasurable]
    ring
  have hun₂₃ : uniqueInfo P X₂ X₃ red =
      shannonEntropyRVReal X₂ P + shannonEntropyRVReal X₃ P -
        shannonEntropyRVReal (fun ω ↦ (X₂ ω, X₃ ω)) P - red := by
    rw [uniqueInfo_def, toReal_mutualInfoRV_eq_add_sub_joint hX₃.aemeasurable hX₂.aemeasurable,
      show shannonEntropyRVReal (fun ω ↦ (X₃ ω, X₂ ω)) P =
        shannonEntropyRVReal (fun ω ↦ (X₂ ω, X₃ ω)) P from by
        change shannonEntropyRVReal (MeasurableEquiv.prodComm ∘ fun ω ↦ (X₂ ω, X₃ ω)) P = _
        exact shannonEntropyRVReal_comp_equiv MeasurableEquiv.prodComm
          (hX₂.prodMk hX₃).aemeasurable]
    ring
  rw [totalCorrelation_def, hun₁₂, hun₁₃, hun₂₃,
    synergisticInfo_eq_red_sub_coInformation hX₁ hX₂ hX₃ red, coInformation_def]
  ring

/-- **Intersection information (co-information) decomposition**:
$\mathrm{CoI}_P(X_1, X_2, X_3) = \mathrm{Red} - \mathrm{Syn}$. -/
theorem coInformation_eq_pid
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X₁ : Ω → α₁} {X₂ : Ω → α₂} {X₃ : Ω → α₃}
    (hX₁ : Measurable X₁) (hX₂ : Measurable X₂) (hX₃ : Measurable X₃) (red : ℝ) :
    coInformation P X₁ X₂ X₃ = red - synergisticInfo P X₃ X₁ X₂ red := by
  rw [synergisticInfo_eq_red_sub_coInformation hX₁ hX₂ hX₃ red]; ring

end PidIdentitiesAndSymmetry

section DirectVanishing

variable {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]

/-- **Direct vanishing under zero mutual information**: when $I_{P,\mathbb{R}}(X_1; Y) = 0$ and
both `red` and `uniqueInfo P Y X₁ red` are nonnegative, both vanish. -/
theorem eq_zero_of_mutualInfoRV_eq_zero
    (P : Measure Ω) (Y : Ω → β) (X₁ : Ω → α) (red : ℝ)
    (hmi : (mutualInfoRV X₁ Y P).toReal = 0)
    (hred : 0 ≤ red) (hun : 0 ≤ uniqueInfo P Y X₁ red) :
    red = 0 ∧ uniqueInfo P Y X₁ red = 0 := by
  have hsum := uniqueInfo_add_red P Y X₁ red
  rw [hmi] at hsum
  exact ⟨by linarith, by linarith⟩

end DirectVanishing

section DirectAndBottleneck

variable {Ω α β γ δ : Type*} [MeasurableSpace Ω]
  [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
  [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]
  [MeasurableSingletonClass α] [MeasurableSingletonClass β]
  [MeasurableSingletonClass γ] [MeasurableSingletonClass δ]

/-- **Direct vanishing under zero conditional entropy**: when $H_{P,\mathbb{R}}(Y \mid X_2) = 0$ and
both `synergisticInfo P Y X₁ X₂ red` and `uniqueInfo P Y X₁ red` are nonnegative, both vanish. -/
theorem eq_zero_of_condEntropyRVReal_eq_zero
    {P : Measure Ω} [IsProbabilityMeasure P]
    (Y : Ω → β) (X₁ : Ω → α) (X₂ : Ω → γ) (red : ℝ)
    (hcond : condEntropyRVReal Y X₂ P = 0)
    (hsyn : 0 ≤ synergisticInfo P Y X₁ X₂ red)
    (hun : 0 ≤ uniqueInfo P Y X₁ red) :
    synergisticInfo P Y X₁ X₂ red = 0 ∧ uniqueInfo P Y X₁ red = 0 := by
  have hsum := synergisticInfo_add_uniqueInfo P Y X₁ X₂ red
  have hnn : 0 ≤ condEntropyRVReal Y (fun ω ↦ (X₁ ω, X₂ ω)) P :=
    condEntropyRVReal_nonneg _ _ P
  rw [hcond, zero_sub] at hsum
  exact ⟨by linarith, by linarith⟩

private lemma measureReal_eq_sum_fiber_of_measurable
    {P : Measure Ω} [IsFiniteMeasure P]
    {f : Ω → δ} (hf : Measurable f) {S : Set Ω} (hS : MeasurableSet S) :
    P.real S = ∑ d : δ, P.real (f ⁻¹' {d} ∩ S) := by
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset δ) fun d : δ ↦ f ⁻¹' {d} ∩ S := by
    intro d₁ _ d₂ _ hne
    refine Set.disjoint_left.2 fun ω h1 h2 ↦ hne ?_
    exact (Set.mem_singleton_iff.1 h1.1).symm.trans (Set.mem_singleton_iff.1 h2.1)
  have hunion : (⋃ d ∈ (Finset.univ : Finset δ), f ⁻¹' {d} ∩ S) = S := by
    ext ω
    simp
  conv_lhs => rw [← hunion]
  exact measureReal_biUnion_finset hdisj
    (fun d _ ↦ (hf (measurableSet_singleton d)).inter hS) (fun d _ ↦ measure_ne_top P _)

private lemma measureReal_inter_eq_zero_of_detRefines
    {P : Measure Ω} [IsProbabilityMeasure P]
    {Q : Ω → δ} {C : Ω → α}
    (hQ : Measurable Q) (hC : Measurable C) (hQC : detRefines P Q C)
    {q₀ : δ} {c : α} (hpos : 0 < P.real (Q ⁻¹' {q₀} ∩ C ⁻¹' {c}))
    {q : δ} (hq : q ≠ q₀) :
    P.real (Q ⁻¹' {q} ∩ C ⁻¹' {c}) = 0 := by
  classical
  have hC_ne : P.real (C ⁻¹' {c}) ≠ 0 := by
    have hle : P.real (Q ⁻¹' {q₀} ∩ C ⁻¹' {c}) ≤ P.real (C ⁻¹' {c}) :=
      measureReal_mono Set.inter_subset_right
    linarith
  obtain ⟨qc, hqc⟩ :=
    (condEntropyRVReal_eq_zero_iff_measureReal hQ.aemeasurable hC.aemeasurable).1
      ((detRefines_iff P Q C).1 hQC) c hC_ne
  have hsum : P.real (C ⁻¹' {c}) = ∑ q' : δ, P.real (Q ⁻¹' {q'} ∩ C ⁻¹' {c}) :=
    measureReal_eq_sum_fiber_of_measurable hQ (hC (measurableSet_singleton c))
  have hvanish : ∀ q' : δ, q' ≠ qc → P.real (Q ⁻¹' {q'} ∩ C ⁻¹' {c}) = 0 := fun q' hq' ↦ by
    have hle : P.real (Q ⁻¹' {q'} ∩ C ⁻¹' {c}) + P.real (Q ⁻¹' {qc} ∩ C ⁻¹' {c}) ≤
        ∑ q'' : δ, P.real (Q ⁻¹' {q''} ∩ C ⁻¹' {c}) := by
      rw [← Finset.add_sum_erase Finset.univ (fun q'' ↦ P.real (Q ⁻¹' {q''} ∩ C ⁻¹' {c}))
        (Finset.mem_univ q')]
      have hsingle : P.real (Q ⁻¹' {qc} ∩ C ⁻¹' {c}) ≤
          ∑ q'' ∈ Finset.univ.erase q', P.real (Q ⁻¹' {q''} ∩ C ⁻¹' {c}) :=
        Finset.single_le_sum (f := fun q'' ↦ P.real (Q ⁻¹' {q''} ∩ C ⁻¹' {c}))
          (fun _ _ ↦ measureReal_nonneg) (Finset.mem_erase.2 ⟨hq'.symm, Finset.mem_univ qc⟩)
      linarith
    have hnn : 0 ≤ P.real (Q ⁻¹' {q'} ∩ C ⁻¹' {c}) := measureReal_nonneg
    linarith
  have hq0_eq : q₀ = qc := by
    by_contra hne
    linarith [hvanish q₀ hne]
  exact hvanish q (hq0_eq ▸ hq)

/-- **Conditional-independence common-information bottleneck**: whenever
$I_{P,\mathbb{R}}(A; B \mid W) = 0$, any finite-valued variable $Q$ that deterministically refines
both $A$ and $B$ also deterministically refines $W$. -/
theorem detRefines_of_condMutualInfoRVReal_eq_zero
    {P : Measure Ω} [IsProbabilityMeasure P]
    {Q : Ω → δ} {A : Ω → α} {B : Ω → β} {W : Ω → γ}
    (hQ : Measurable Q) (hA : Measurable A) (hB : Measurable B) (hW : Measurable W)
    (hQA : detRefines P Q A) (hQB : detRefines P Q B)
    (hcmi : condMutualInfoRVReal A B W P = 0) :
    detRefines P Q W := by
  classical
  rw [detRefines_iff,
    condEntropyRVReal_eq_zero_iff_measureReal hQ.aemeasurable hW.aemeasurable]
  intro w hw_ne
  have hw_pos : 0 < P.real (W ⁻¹' {w}) :=
    lt_of_le_of_ne measureReal_nonneg (Ne.symm hw_ne)
  have hsum_QW : P.real (W ⁻¹' {w}) = ∑ q : δ, P.real (Q ⁻¹' {q} ∩ W ⁻¹' {w}) :=
    measureReal_eq_sum_fiber_of_measurable hQ (hW (measurableSet_singleton w))
  have hex_q₀ : ∃ q₀ : δ, 0 < P.real (Q ⁻¹' {q₀} ∩ W ⁻¹' {w}) := by
    by_contra hnone
    push Not at hnone
    have hzero : ∀ q ∈ (Finset.univ : Finset δ), P.real (Q ⁻¹' {q} ∩ W ⁻¹' {w}) = 0 :=
      fun q _ ↦ le_antisymm (hnone q) measureReal_nonneg
    linarith [Finset.sum_eq_zero hzero]
  obtain ⟨q₀, hq₀_pos⟩ := hex_q₀
  have hsum_AQW : P.real (Q ⁻¹' {q₀} ∩ W ⁻¹' {w}) =
      ∑ a : α, P.real (A ⁻¹' {a} ∩ (Q ⁻¹' {q₀} ∩ W ⁻¹' {w})) :=
    measureReal_eq_sum_fiber_of_measurable hA
      ((hQ (measurableSet_singleton q₀)).inter (hW (measurableSet_singleton w)))
  have hex_a₀ : ∃ a₀ : α, 0 < P.real (A ⁻¹' {a₀} ∩ (Q ⁻¹' {q₀} ∩ W ⁻¹' {w})) := by
    by_contra hnone
    push Not at hnone
    have hzero : ∀ a ∈ (Finset.univ : Finset α),
        P.real (A ⁻¹' {a} ∩ (Q ⁻¹' {q₀} ∩ W ⁻¹' {w})) = 0 :=
      fun a _ ↦ le_antisymm (hnone a) measureReal_nonneg
    linarith [Finset.sum_eq_zero hzero]
  obtain ⟨a₀, ha₀_pos⟩ := hex_a₀
  have hQA₀_sub : A ⁻¹' {a₀} ∩ (Q ⁻¹' {q₀} ∩ W ⁻¹' {w}) ⊆ Q ⁻¹' {q₀} ∩ A ⁻¹' {a₀} :=
    fun ω hω ↦ ⟨hω.2.1, hω.1⟩
  have hQA₀_pos : 0 < P.real (Q ⁻¹' {q₀} ∩ A ⁻¹' {a₀}) :=
    lt_of_lt_of_le ha₀_pos (measureReal_mono hQA₀_sub)
  have hAW₀_sub : A ⁻¹' {a₀} ∩ (Q ⁻¹' {q₀} ∩ W ⁻¹' {w}) ⊆ A ⁻¹' {a₀} ∩ W ⁻¹' {w} :=
    fun ω hω ↦ ⟨hω.1, hω.2.2⟩
  have hAW₀_pos : 0 < P.real (A ⁻¹' {a₀} ∩ W ⁻¹' {w}) :=
    lt_of_lt_of_le ha₀_pos (measureReal_mono hAW₀_sub)
  have hcmi_iff :=
    (condMutualInfoRVReal_eq_zero_iff hA.aemeasurable hB.aemeasurable hW.aemeasurable).1 hcmi
  have h_off : ∀ q : δ, q ≠ q₀ → P.real (Q ⁻¹' {q} ∩ W ⁻¹' {w}) = 0 := fun q hq ↦ by
    rw [measureReal_eq_sum_fiber_of_measurable hB
      ((hQ (measurableSet_singleton q)).inter (hW (measurableSet_singleton w)))]
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    by_cases hb : P.real (B ⁻¹' {b} ∩ W ⁻¹' {w}) = 0
    · have hsub : B ⁻¹' {b} ∩ (Q ⁻¹' {q} ∩ W ⁻¹' {w}) ⊆ B ⁻¹' {b} ∩ W ⁻¹' {w} :=
        fun ω hω ↦ ⟨hω.1, hω.2.2⟩
      exact le_antisymm ((measureReal_mono hsub).trans_eq hb) measureReal_nonneg
    · have hb_pos : 0 < P.real (B ⁻¹' {b} ∩ W ⁻¹' {w}) :=
        lt_of_le_of_ne measureReal_nonneg (Ne.symm hb)
      have hABW_pos : 0 < P.real (A ⁻¹' {a₀} ∩ (B ⁻¹' {b} ∩ W ⁻¹' {w})) := by
        have hid := hcmi_iff a₀ b w
        have hprod_pos : 0 < P.real (A ⁻¹' {a₀} ∩ W ⁻¹' {w}) * P.real (B ⁻¹' {b} ∩ W ⁻¹' {w}) :=
          mul_pos hAW₀_pos hb_pos
        rw [← hid] at hprod_pos
        exact pos_of_mul_pos_left hprod_pos measureReal_nonneg
      have hsum_QABW : P.real (A ⁻¹' {a₀} ∩ (B ⁻¹' {b} ∩ W ⁻¹' {w})) =
          ∑ q' : δ, P.real (Q ⁻¹' {q'} ∩ (A ⁻¹' {a₀} ∩ (B ⁻¹' {b} ∩ W ⁻¹' {w}))) :=
        measureReal_eq_sum_fiber_of_measurable hQ
          ((hA (measurableSet_singleton a₀)).inter
            ((hB (measurableSet_singleton b)).inter (hW (measurableSet_singleton w))))
      have hex_q₁ : ∃ q₁ : δ,
          0 < P.real (Q ⁻¹' {q₁} ∩ (A ⁻¹' {a₀} ∩ (B ⁻¹' {b} ∩ W ⁻¹' {w}))) := by
        by_contra hnone
        push Not at hnone
        have hzero : ∀ q' ∈ (Finset.univ : Finset δ),
            P.real (Q ⁻¹' {q'} ∩ (A ⁻¹' {a₀} ∩ (B ⁻¹' {b} ∩ W ⁻¹' {w}))) = 0 :=
          fun q' _ ↦ le_antisymm (hnone q') measureReal_nonneg
        linarith [Finset.sum_eq_zero hzero]
      obtain ⟨q₁, hq₁_pos⟩ := hex_q₁
      have hq₁_eq : q₁ = q₀ := by
        by_contra hne
        have hsub : Q ⁻¹' {q₁} ∩ (A ⁻¹' {a₀} ∩ (B ⁻¹' {b} ∩ W ⁻¹' {w})) ⊆
            Q ⁻¹' {q₁} ∩ A ⁻¹' {a₀} := fun ω hω ↦ ⟨hω.1, hω.2.1⟩
        have hle := measureReal_mono (μ := P) hsub
        have hz := measureReal_inter_eq_zero_of_detRefines hQ hA hQA hQA₀_pos hne
        linarith
      have hQB₀_pos : 0 < P.real (Q ⁻¹' {q₀} ∩ B ⁻¹' {b}) := by
        rw [← hq₁_eq]
        have hsub : Q ⁻¹' {q₁} ∩ (A ⁻¹' {a₀} ∩ (B ⁻¹' {b} ∩ W ⁻¹' {w})) ⊆
            Q ⁻¹' {q₁} ∩ B ⁻¹' {b} := fun ω hω ↦ ⟨hω.1, hω.2.2.1⟩
        exact lt_of_lt_of_le hq₁_pos (measureReal_mono hsub)
      have hQB_zero := measureReal_inter_eq_zero_of_detRefines hQ hB hQB hQB₀_pos hq
      have hsub : B ⁻¹' {b} ∩ (Q ⁻¹' {q} ∩ W ⁻¹' {w}) ⊆ Q ⁻¹' {q} ∩ B ⁻¹' {b} :=
        fun ω hω ↦ ⟨hω.2.1, hω.1⟩
      exact le_antisymm ((measureReal_mono hsub).trans_eq hQB_zero) measureReal_nonneg
  refine ⟨q₀, ?_⟩
  rw [hsum_QW, ← Finset.add_sum_erase Finset.univ (fun q ↦ P.real (Q ⁻¹' {q} ∩ W ⁻¹' {w}))
    (Finset.mem_univ q₀),
    Finset.sum_eq_zero fun q hq ↦ h_off q (Finset.mem_erase.1 hq).1, add_zero]

private lemma condEntropyRVReal_eq_of_comp_condMutualInfoRVReal_eq_zero
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → α} {Y : Ω → β} {π : α → γ}
    (hX : Measurable X) (hY : Measurable Y)
    (hcmi : condMutualInfoRVReal X Y (π ∘ X) P = 0) :
    condEntropyRVReal Y (π ∘ X) P = condEntropyRVReal Y X P := by
  have hπ : Measurable π := Measurable.of_discrete
  have hW : Measurable (π ∘ X) := hπ.comp hX
  have hcmi' : condEntropyRVReal Y (π ∘ X) P -
      condEntropyRVReal Y (fun ω ↦ (X ω, (π ∘ X) ω)) P = 0 := by
    rw [← condMutualInfoRVReal_eq_cond_sub hY.aemeasurable hX.aemeasurable hW.aemeasurable,
      condMutualInfoRVReal_comm hY.aemeasurable hX.aemeasurable hW.aemeasurable]
    exact hcmi
  have h1 := condEntropyRVReal_prod_left (P := P) hW.aemeasurable hY.aemeasurable hX.aemeasurable
  have h2 := condEntropyRVReal_prod_left (P := P) hY.aemeasurable hW.aemeasurable hX.aemeasurable
  have hW_YX : condEntropyRVReal (π ∘ X) (fun ω ↦ (Y ω, X ω)) P = 0 := by
    change condEntropyRVReal ((π ∘ Prod.snd) ∘ fun ω ↦ (Y ω, X ω)) (fun ω ↦ (Y ω, X ω)) P = 0
    exact condEntropyRVReal_comp_self (hπ.comp measurable_snd) (hY.prodMk hX).aemeasurable
  have hWX : condEntropyRVReal (π ∘ X) X P = 0 :=
    condEntropyRVReal_comp_self hπ hX.aemeasurable
  have hswapL : condEntropyRVReal (fun ω ↦ (Y ω, (π ∘ X) ω)) X P =
      condEntropyRVReal (fun ω ↦ ((π ∘ X) ω, Y ω)) X P := by
    change condEntropyRVReal (MeasurableEquiv.prodComm ∘ fun ω ↦ ((π ∘ X) ω, Y ω)) X P = _
    exact condEntropyRVReal_comp_equiv_left MeasurableEquiv.prodComm
      (hW.prodMk hY).aemeasurable hX.aemeasurable
  have hswapR : condEntropyRVReal Y (fun ω ↦ ((π ∘ X) ω, X ω)) P =
      condEntropyRVReal Y (fun ω ↦ (X ω, (π ∘ X) ω)) P := by
    change condEntropyRVReal Y (MeasurableEquiv.prodComm ∘ fun ω ↦ (X ω, (π ∘ X) ω)) P = _
    exact condEntropyRVReal_comp_equiv_right MeasurableEquiv.prodComm
      hY.aemeasurable (hX.prodMk hW).aemeasurable
  rw [hW_YX, add_zero] at h1
  rw [hWX, zero_add, hswapR] at h2
  rw [hswapL, h1] at h2
  rw [← h2] at hcmi'
  exact sub_eq_zero.1 hcmi'

/-- **Minimal-sufficient bottleneck mutual information**: if $W = \pi \circ X$ satisfies
$I_{P,\mathbb{R}}(X; Y \mid W) = 0$ and $H_{P,\mathbb{R}}(W \mid Y) = 0$, then
$H_{P,\mathbb{R}}(W) = I_{P,\mathbb{R}}(X; Y)$. -/
theorem shannonEntropyRVReal_bottleneck_eq_mutualInfoRV
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → α} {Y : Ω → β} (π : α → γ)
    (hX : Measurable X) (hY : Measurable Y)
    (hSuff : condMutualInfoRVReal X Y (π ∘ X) P = 0)
    (hMin : detRefines P (π ∘ X) Y) :
    shannonEntropyRVReal (π ∘ X) P = (mutualInfoRV X Y P).toReal := by
  let W : Ω → γ := π ∘ X
  have hW : Measurable W := Measurable.of_discrete.comp hX
  have hcond : condEntropyRVReal Y W P = condEntropyRVReal Y X P :=
    condEntropyRVReal_eq_of_comp_condMutualInfoRVReal_eq_zero hX hY hSuff
  have hmi_WY : (mutualInfoRV W Y P).toReal = (mutualInfoRV X Y P).toReal := by
    rw [mutualInfoRV_comm hW.aemeasurable hY.aemeasurable,
      mutualInfoRV_comm hX.aemeasurable hY.aemeasurable,
      toReal_mutualInfoRV_eq_sub_condEntropyRVReal hY.aemeasurable hW.aemeasurable,
      toReal_mutualInfoRV_eq_sub_condEntropyRVReal hY.aemeasurable hX.aemeasurable, hcond]
  rw [← hmi_WY, toReal_mutualInfoRV_eq_shannonEntropyRVReal_of_detRefines hW hY hMin]

/-- **Bottleneck discarded-noise entropy**: when a bijection $\psi : \alpha \xrightarrow{\sim}
\delta \times \gamma$ splits $X$ into $(U, W) = \psi \circ X$ with $U \perp_P W$,
$I_{P,\mathbb{R}}(X; Y \mid W) = 0$, and $H_{P,\mathbb{R}}(W \mid Y) = 0$, the discarded component
satisfies $H_{P,\mathbb{R}}(U) = H_{P,\mathbb{R}}(X \mid Y)$. -/
theorem shannonEntropyRVReal_discarded_eq_condEntropyRVReal
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → α} {Y : Ω → β} (ψ : α ≃ δ × γ)
    (hX : Measurable X) (hY : Measurable Y)
    (hSuff : condMutualInfoRVReal X Y (Prod.snd ∘ ψ ∘ X) P = 0)
    (hMin : detRefines P (Prod.snd ∘ ψ ∘ X) Y)
    (hIndep : (Prod.fst ∘ ψ ∘ X) ⟂ᵢ[P] (Prod.snd ∘ ψ ∘ X)) :
    shannonEntropyRVReal (Prod.fst ∘ ψ ∘ X) P = condEntropyRVReal X Y P := by
  let U : Ω → δ := Prod.fst ∘ ψ ∘ X
  let W : Ω → γ := Prod.snd ∘ ψ ∘ X
  have hU : Measurable U := Measurable.of_discrete.comp (Measurable.of_discrete.comp hX)
  have hW : Measurable W := Measurable.of_discrete.comp (Measurable.of_discrete.comp hX)
  let e : α ≃ᵐ δ × γ := ⟨ψ, Measurable.of_discrete, Measurable.of_discrete⟩
  have hHX : shannonEntropyRVReal X P = shannonEntropyRVReal U P + shannonEntropyRVReal W P := by
    have heq : shannonEntropyRVReal (e ∘ X) P = shannonEntropyRVReal X P :=
      shannonEntropyRVReal_comp_equiv e hX.aemeasurable
    have hpair : (e ∘ X) = fun ω ↦ (U ω, W ω) := by
      funext ω; ext <;> rfl
    rw [← heq, hpair, (shannonEntropyRVReal_prod_eq_add_iff hU.aemeasurable hW.aemeasurable).2
      hIndep]
  have hHW : shannonEntropyRVReal W P = (mutualInfoRV X Y P).toReal :=
    shannonEntropyRVReal_bottleneck_eq_mutualInfoRV (Prod.snd ∘ ψ) hX hY hSuff hMin
  have hmi : (mutualInfoRV X Y P).toReal = shannonEntropyRVReal X P - condEntropyRVReal X Y P :=
    toReal_mutualInfoRV_eq_sub_condEntropyRVReal hX.aemeasurable hY.aemeasurable
  linarith

end DirectAndBottleneck

section StackedBottleneck

universe u v

/-- Three-way dependent codomain family indexing `(α, β, η)` over `Fin 3`. -/
@[expose] def TripleCodomain (α β η : Type v) : Fin 3 → Type v
  | ⟨0, _⟩ => α
  | ⟨1, _⟩ => β
  | ⟨2, _⟩ => η

/-- `Fintype` instance for `TripleCodomain`. -/
instance instFintypeTripleCodomain {α β η : Type v}
    [Fintype α] [Fintype β] [Fintype η] (i : Fin 3) :
    Fintype (TripleCodomain α β η i) :=
  match i with
  | ⟨0, _⟩ => inferInstanceAs (Fintype α)
  | ⟨1, _⟩ => inferInstanceAs (Fintype β)
  | ⟨2, _⟩ => inferInstanceAs (Fintype η)

/-- `MeasurableSpace` instance for `TripleCodomain`. -/
instance instMeasurableSpaceTripleCodomain {α β η : Type v}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace η] (i : Fin 3) :
    MeasurableSpace (TripleCodomain α β η i) :=
  match i with
  | ⟨0, _⟩ => inferInstanceAs (MeasurableSpace α)
  | ⟨1, _⟩ => inferInstanceAs (MeasurableSpace β)
  | ⟨2, _⟩ => inferInstanceAs (MeasurableSpace η)

/-- `MeasurableSingletonClass` instance for `TripleCodomain`. -/
instance instMeasurableSingletonClassTripleCodomain {α β η : Type v}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace η]
    [MeasurableSingletonClass α] [MeasurableSingletonClass β] [MeasurableSingletonClass η]
    (i : Fin 3) :
    MeasurableSingletonClass (TripleCodomain α β η i) :=
  match i with
  | ⟨0, _⟩ => inferInstanceAs (MeasurableSingletonClass α)
  | ⟨1, _⟩ => inferInstanceAs (MeasurableSingletonClass β)
  | ⟨2, _⟩ => inferInstanceAs (MeasurableSingletonClass η)

variable {Ω : Type u} [MeasurableSpace Ω]
  {α β γ δ η : Type v}
  [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] [Fintype η]
  [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
  [MeasurableSpace δ] [MeasurableSpace η]
  [MeasurableSingletonClass α] [MeasurableSingletonClass β] [MeasurableSingletonClass γ]
  [MeasurableSingletonClass δ] [MeasurableSingletonClass η]

/-- **Two-stage stacked bottleneck common information**: if $W = \pi \circ X$ is minimal-sufficient
for $Y$ given $X$ and $W' = \pi' \circ W$ is minimal-sufficient for $Z$ given $W$, then
$H_{P,\mathbb{R}}(W') = C_{\mathrm{GK}}(X, Y, Z; P)$. -/
theorem shannonEntropyRVReal_stacked_bottleneck_eq_gacsKornerCommonInfo
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → α} {Y : Ω → β} {Z : Ω → η}
    (π : α → γ) (π' : γ → δ)
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z)
    (hSuff₁ : condMutualInfoRVReal X Y (π ∘ X) P = 0)
    (hMin₁ : detRefines P (π ∘ X) Y)
    (hSuff₂ : condMutualInfoRVReal (π ∘ X) Z (π' ∘ π ∘ X) P = 0)
    (hMin₂ : detRefines P (π' ∘ π ∘ X) Z) :
    let fam : Π i : Fin 3, Ω → TripleCodomain α β η i :=
      fun i ↦ match i with | ⟨0, _⟩ => X | ⟨1, _⟩ => Y | ⟨2, _⟩ => Z
    shannonEntropyRVReal (π' ∘ π ∘ X) P = gacsKornerCommonInfo P fam := by
  intro fam
  let W : Ω → γ := π ∘ X
  let W' : Ω → δ := π' ∘ W
  have hW : Measurable W := Measurable.of_discrete.comp hX
  have hW' : Measurable W' := Measurable.of_discrete.comp hW
  have hfam : ∀ i : Fin 3, Measurable (fam i) := fun i ↦ by
    fin_cases i
    · exact hX
    · exact hY
    · exact hZ
  have hW'W : detRefines P W' W :=
    detRefines_comp_self (g := π') Measurable.of_discrete hW.aemeasurable
  have hWX : detRefines P W X :=
    detRefines_comp_self (g := π) Measurable.of_discrete hX.aemeasurable
  have hW'X : detRefines P W' X :=
    detRefines_trans hW'.aemeasurable hW.aemeasurable hX.aemeasurable hW'W hWX
  have hW'Y : detRefines P W' Y :=
    detRefines_trans hW'.aemeasurable hW.aemeasurable hY.aemeasurable hW'W hMin₁
  have hW'_fam : ∀ i : Fin 3, detRefines P W' (fam i) := fun i ↦ by
    fin_cases i
    · exact hW'X
    · exact hW'Y
    · exact hMin₂
  refine le_antisymm (le_gacsKornerCommonInfo_of_detRefines P hfam hW' hW'_fam) ?_
  rw [gacsKornerCommonInfo_def]
  refine Real.sSup_le (fun r ⟨k, Q, hQ, hQX, hr⟩ ↦ ?_)
    (ENNReal.toReal_nonneg.trans_eq
      (toReal_mutualInfoRV_eq_shannonEntropyRVReal_of_detRefines hW' hW'
        (detRefines_refl hW'.aemeasurable)))
  have hQW : detRefines P Q W :=
    detRefines_of_condMutualInfoRVReal_eq_zero hQ hX hY hW (hQX 0) (hQX 1) hSuff₁
  have hQW' : detRefines P Q W' :=
    detRefines_of_condMutualInfoRVReal_eq_zero hQ hW hZ hW' hQW (hQX 2) hSuff₂
  rw [hr, ← toReal_mutualInfoRV_eq_shannonEntropyRVReal_of_detRefines hQ hW' hQW',
    ← toReal_mutualInfoRV_eq_shannonEntropyRVReal_of_detRefines hW' hW'
      (detRefines_refl hW'.aemeasurable)]
  exact toReal_mutualInfoRV_le_of_detRefines hQ.aemeasurable hW'.aemeasurable
    hW'.aemeasurable hQW'

end StackedBottleneck

end PaperLib.InformationTheory

end
