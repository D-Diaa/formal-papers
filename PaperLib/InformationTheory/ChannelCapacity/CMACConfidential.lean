module

public import PaperLib.InformationTheory.Entropy.Conditional
public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.InformationTheory.Entropy.SourceCoding
public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Cognitive Multiple-Access Channel with Confidential Messages: Definitions and Basic Properties

Operational block codes, induced joint distributions, average block decoding error, equivocation
leakage rate, operational secrecy rate region, and the single-letter Liang–Poor achievable secrecy
region for the discrete memoryless Cognitive Multiple-Access Channel with Confidential Messages
(CMAC-CM), together with unconditional base-case and hypothesis-sharpness witnesses proved under
standard Lean axioms.

## Main declarations

- `InformationTheory.CMACTransitionKernel`, `InformationTheory.CMACBlockCode`,
  `CMACBlockCode.jointPMF`, `CMACBlockCode.jointMeasure`, `CMACBlockCode.avgBlockError`,
  `CMACBlockCode.secrecyLeakageRate`.
- `InformationTheory.IsAchievableCMACRatePair`, `InformationTheory.operationalCMACSecrecyRegion`,
  `isClosed_operationalCMACSecrecyRegion`, `zero_mem_operationalCMACSecrecyRegion`,
  `operationalCMACSecrecyRegion_downward`.
- `InformationTheory.cmacSingleLetterPMF`, `cmacSingleLetterMeasure`, `cmacSingleLetterRegion`.
- `InformationTheory.cmacNoiselessBool`, `log_two_pair_mem_cmac_noiseless_bool`,
  `cmacFullEavesBool`, `eq_zero_of_mem_operationalCMACSecrecyRegion_fullEavesBool`,
  `not_mem_operationalCMACSecrecyRegion_fullEavesBool`.
-/

public section
noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

namespace InformationTheory

private lemma tsum_ite_and_eq {α : Type*} {P : Prop} [Decidable P] [DecidableEq α]
    (a : α) (f : α → ℝ≥0∞) :
    (∑' x : α, if P ∧ a = x then f x else 0) = if P then f a else 0 := by
  by_cases hP : P <;> simp [hP, tsum_ite_eq']

private lemma tsum_mul_ite_and_eq {α : Type*} {P : Prop} [Decidable P] [DecidableEq α]
    (a : α) (f c : α → ℝ≥0∞) :
    (∑' x : α, f x * if P ∧ a = x then c x else 0) = if P then f a * c a else 0 := by
  by_cases hP : P
  · simp_rw [show ∀ x : α, f x * (if P ∧ a = x then c x else 0) = if a = x then f a * c a else 0
      from fun x ↦ by split_ifs <;> simp_all, tsum_ite_eq']
    simp [hP]
  · simp [hP]

private lemma tsum_mul_ite_eq {α : Type*} [DecidableEq α] (a : α) (f c : α → ℝ≥0∞) :
    (∑' x : α, f x * if a = x then c x else 0) = f a * c a := by
  simp_rw [show ∀ x : α, f x * (if a = x then c x else 0) = if a = x then f a * c a else 0
    from fun x ↦ by split_ifs <;> simp_all, tsum_ite_eq']

private lemma pmf_map_const {α β : Type*} (p : PMF α) (b : β) : p.map (fun _ ↦ b) = PMF.pure b := by
  classical
  ext y; rw [PMF.map_apply, PMF.pure_apply]
  by_cases h : y = b
  · subst h; simp [p.tsum_coe]
  · simp [h]

private lemma pmf_bind_const {α β : Type*} (p : PMF α) (q : PMF β) : p.bind (fun _ ↦ q) = q := by
  ext y; rw [PMF.bind_apply, ENNReal.tsum_mul_right, p.tsum_coe, one_mul]

private lemma pmf_pi_pure {ι : Type*} [Fintype ι] {α : ι → Type*} (f : ∀ i, α i) :
    PMF.pi (fun i ↦ PMF.pure (f i)) = PMF.pure f := by
  classical
  ext g; rw [PMF.pi_apply, PMF.pure_apply]
  by_cases h : g = f
  · subst h; simp
  · simp only [h, ↓reduceIte]
    obtain ⟨i₀, hi₀⟩ : ∃ i, g i ≠ f i := by by_contra hall; push Not at hall; exact h (funext hall)
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [PMF.pure_apply, hi₀])

private lemma pmf_uniformFintype_prod_bind {α β : Type*} [Fintype α] [Nonempty α]
    [Fintype β] [Nonempty β] :
    (PMF.uniformFintype α).bind (fun a ↦ (PMF.uniformFintype β).map (fun b ↦ (a, b))) =
      PMF.uniformFintype (α × β) := by
  classical
  ext ⟨a, b⟩
  rw [PMF.bind_apply, PMF.uniformFintype_apply, Fintype.card_prod, Nat.cast_mul,
    ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
      (Or.inl (ENNReal.natCast_ne_top _))]
  simp only [PMF.uniformFintype_apply, PMF.map_apply,
    show ∀ (a' : α) (b' : β), ((a, b) = (a', b')) ↔ (a = a' ∧ b = b') by simp,
    tsum_ite_and_eq, tsum_mul_ite_eq]

private lemma shannonEntropyReal_uniformFintype {α : Type*} [Fintype α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α] :
    shannonEntropyReal (PMF.uniformFintype α).toMeasure = Real.log (Fintype.card α) :=
  (shannonEntropyReal_eq_log_card_iff _).2 fun x ↦ by
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), PMF.uniformFintype_apply]

/-! ### Stochastic Block Codes and Induced Joint Distributions -/

/-- Transition probability kernel of a discrete memoryless Cognitive Multiple-Access Channel with
Confidential Messages (CMAC-CM) with input alphabets `X₁, X₂` and output alphabets `Y, Y₂`. -/
abbrev CMACTransitionKernel (X₁ X₂ Y Y₂ : Type*) : Type _ :=
  X₁ × X₂ → PMF (Y × Y₂)

/-- Stochastic `(n, M₀, M₁)` block code for a discrete memoryless Cognitive Multiple-Access
Channel with Confidential Messages (CMAC-CM) from `X₁ × X₂` to `Y × Y₂`. -/
@[ext]
structure CMACBlockCode (X₁ X₂ Y Y₂ : Type*) (n M₀ M₁ : ℕ) where
  /-- Stochastic encoder for User 1 mapping `(w₀, w₁)` to a distribution on `Fin n → X₁`. -/
  enc₁ : Fin M₀ → Fin M₁ → PMF (Fin n → X₁)
  /-- Stochastic encoder for User 2 mapping `w₀` to a distribution on `Fin n → X₂`. -/
  enc₂ : Fin M₀ → PMF (Fin n → X₂)
  /-- Deterministic destination decoder mapping `Fin n → Y` to a message pair estimate. -/
  dec : (Fin n → Y) → Fin M₀ × Fin M₁

section JointDistribution
variable {X₁ X₂ Y Y₂ : Type*} {n M₀ M₁ : ℕ}

/-- Joint PMF of `(W₀, W₁, X₁^n, X₂^n, Y^n, Y₂^n)` induced by independent uniform messages
`W₀ ~ Unif(Fin M₀)`, `W₁ ~ Unif(Fin M₁)`, stochastic encoders `C.enc₁`, `C.enc₂`, and
`PMF.pi (fun i ↦ W (x₁ i, x₂ i))`. -/
def CMACBlockCode.jointPMF (C : CMACBlockCode X₁ X₂ Y Y₂ n M₀ M₁)
    (W : X₁ × X₂ → PMF (Y × Y₂)) (hM₀ : 0 < M₀) (hM₁ : 0 < M₁) :
    PMF (Fin M₀ × Fin M₁ × (Fin n → X₁) × (Fin n → X₂) × (Fin n → Y) × (Fin n → Y₂)) :=
  let _ : Nonempty (Fin M₀) := Fin.pos_iff_nonempty.mp hM₀
  let _ : Nonempty (Fin M₁) := Fin.pos_iff_nonempty.mp hM₁
  (PMF.uniformFintype (Fin M₀)).bind fun w₀ ↦ (PMF.uniformFintype (Fin M₁)).bind fun w₁ ↦
    (C.enc₁ w₀ w₁).bind fun x₁ ↦ (C.enc₂ w₀).bind fun x₂ ↦
      (PMF.pi (fun i ↦ W (x₁ i, x₂ i))).map fun yy₂ ↦
        (w₀, w₁, x₁, x₂, fun i ↦ (yy₂ i).1, fun i ↦ (yy₂ i).2)

/-- Definitional unfolding of `CMACBlockCode.jointPMF`. -/
lemma CMACBlockCode.jointPMF_def (C : CMACBlockCode X₁ X₂ Y Y₂ n M₀ M₁)
    (W : X₁ × X₂ → PMF (Y × Y₂)) (hM₀ : 0 < M₀) (hM₁ : 0 < M₁) :
    C.jointPMF W hM₀ hM₁ =
      let _ : Nonempty (Fin M₀) := Fin.pos_iff_nonempty.mp hM₀
      let _ : Nonempty (Fin M₁) := Fin.pos_iff_nonempty.mp hM₁
      (PMF.uniformFintype (Fin M₀)).bind fun w₀ ↦ (PMF.uniformFintype (Fin M₁)).bind fun w₁ ↦
        (C.enc₁ w₀ w₁).bind fun x₁ ↦ (C.enc₂ w₀).bind fun x₂ ↦
          (PMF.pi (fun i ↦ W (x₁ i, x₂ i))).map fun yy₂ ↦
            (w₀, w₁, x₁, x₂, fun i ↦ (yy₂ i).1, fun i ↦ (yy₂ i).2) := by rfl

/-- Pointwise mass formula for `CMACBlockCode.jointPMF`. -/
@[simp]
theorem CMACBlockCode.jointPMF_apply (C : CMACBlockCode X₁ X₂ Y Y₂ n M₀ M₁)
    (W : X₁ × X₂ → PMF (Y × Y₂)) (hM₀ : 0 < M₀) (hM₁ : 0 < M₁)
    (z : Fin M₀ × Fin M₁ × (Fin n → X₁) × (Fin n → X₂) × (Fin n → Y) × (Fin n → Y₂)) :
    C.jointPMF W hM₀ hM₁ z = (M₀ : ℝ≥0∞)⁻¹ * (M₁ : ℝ≥0∞)⁻¹ *
      C.enc₁ z.1 z.2.1 z.2.2.1 * C.enc₂ z.1 z.2.2.2.1 *
      ∏ i : Fin n, W (z.2.2.1 i, z.2.2.2.1 i) (z.2.2.2.2.1 i, z.2.2.2.2.2 i) := by
  classical
  rcases z with ⟨w₀, w₁, x₁, x₂, y, y₂⟩
  let _ : Nonempty (Fin M₀) := Fin.pos_iff_nonempty.mp hM₀
  let _ : Nonempty (Fin M₁) := Fin.pos_iff_nonempty.mp hM₁
  rw [CMACBlockCode.jointPMF_def]
  simp only [PMF.bind_apply, PMF.map_apply, PMF.uniformFintype_apply, Fintype.card_fin]
  have heq : ∀ (a₀ : Fin M₀) (a₁ : Fin M₁) (b₁ : Fin n → X₁) (b₂ : Fin n → X₂)
      (yy₂ : Fin n → Y × Y₂),
      ((w₀, w₁, x₁, x₂, y, y₂) = (a₀, a₁, b₁, b₂, fun i ↦ (yy₂ i).1, fun i ↦ (yy₂ i).2)) ↔
      (((w₀ = a₀ ∧ w₁ = a₁) ∧ x₁ = b₁) ∧ x₂ = b₂) ∧ (fun i ↦ (y i, y₂ i)) = yy₂ :=
    fun a₀ a₁ b₁ b₂ yy₂ ↦ ⟨fun h ↦ ⟨⟨⟨⟨congrArg Prod.fst h, congrArg (fun t ↦ t.2.1) h⟩,
      congrArg (fun t ↦ t.2.2.1) h⟩, congrArg (fun t ↦ t.2.2.2.1) h⟩, funext fun i ↦
      Prod.ext (congrFun (congrArg (fun t ↦ t.2.2.2.2.1) h) i)
        (congrFun (congrArg (fun t ↦ t.2.2.2.2.2) h) i)⟩,
      fun ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩ ↦ rfl⟩
  simp only [heq, tsum_ite_and_eq, tsum_mul_ite_and_eq, tsum_mul_ite_eq,
    PMF.pi_apply]; ring

section MeasureAndMetrics
variable [MeasurableSpace X₁] [MeasurableSpace X₂] [MeasurableSpace Y] [MeasurableSpace Y₂]
  (C : CMACBlockCode X₁ X₂ Y Y₂ n M₀ M₁) (W : X₁ × X₂ → PMF (Y × Y₂))
  (hM₀ : 0 < M₀) (hM₁ : 0 < M₁)

/-- Joint probability measure of `(W₀, W₁, X₁^n, X₂^n, Y^n, Y₂^n)` for a CMAC-CM code `C`. -/
def CMACBlockCode.jointMeasure :
    Measure (Fin M₀ × Fin M₁ × (Fin n → X₁) × (Fin n → X₂) × (Fin n → Y) × (Fin n → Y₂)) :=
  (C.jointPMF W hM₀ hM₁).toMeasure

/-- Definitional unfolding of `CMACBlockCode.jointMeasure`. -/
lemma CMACBlockCode.jointMeasure_def :
    C.jointMeasure W hM₀ hM₁ = (C.jointPMF W hM₀ hM₁).toMeasure := by rfl

/-- The joint measure induced by any CMAC-CM block code is a probability measure. -/
instance instIsProbabilityMeasureCMACJointMeasure :
    IsProbabilityMeasure (C.jointMeasure W hM₀ hM₁) := by
  rw [CMACBlockCode.jointMeasure_def]; infer_instance

/-- Average block decoding error probability `P[C.dec(Y^n) ≠ (W₀, W₁)]` for a CMAC-CM code. -/
def CMACBlockCode.avgBlockError : ℝ :=
  (C.jointMeasure W hM₀ hM₁).real {ω | C.dec ω.2.2.2.2.1 ≠ (ω.1, ω.2.1)}

/-- Definitional unfolding of `CMACBlockCode.avgBlockError`. -/
lemma CMACBlockCode.avgBlockError_def :
    C.avgBlockError W hM₀ hM₁ =
      (C.jointMeasure W hM₀ hM₁).real {ω | C.dec ω.2.2.2.2.1 ≠ (ω.1, ω.2.1)} := by rfl

/-- The average block decoding error probability of a CMAC-CM code is nonnegative. -/
theorem CMACBlockCode.avgBlockError_nonneg : 0 ≤ C.avgBlockError W hM₀ hM₁ := by
  rw [CMACBlockCode.avgBlockError_def]; exact measureReal_nonneg

/-- The average block decoding error probability of a CMAC-CM code is at most `1`. -/
theorem CMACBlockCode.avgBlockError_le_one : C.avgBlockError W hM₀ hM₁ ≤ 1 := by
  rw [CMACBlockCode.avgBlockError_def]; exact measureReal_le_one

/-- Normalized secrecy leakage rate `I(W₁; Y₂^n, X₂^n, W₀) / n` (in nats per channel use). -/
def CMACBlockCode.secrecyLeakageRate : ℝ :=
  (mutualInfoRV (fun ω ↦ ω.2.1) (fun ω ↦ (ω.2.2.2.2.2, ω.2.2.2.1, ω.1))
    (C.jointMeasure W hM₀ hM₁)).toReal / (n : ℝ)

/-- Definitional unfolding of `CMACBlockCode.secrecyLeakageRate`. -/
lemma CMACBlockCode.secrecyLeakageRate_def :
    C.secrecyLeakageRate W hM₀ hM₁ =
      (mutualInfoRV (fun ω ↦ ω.2.1) (fun ω ↦ (ω.2.2.2.2.2, ω.2.2.2.1, ω.1))
        (C.jointMeasure W hM₀ hM₁)).toReal / (n : ℝ) := by rfl

/-- The normalized secrecy leakage rate of a CMAC-CM code is nonnegative. -/
theorem CMACBlockCode.secrecyLeakageRate_nonneg : 0 ≤ C.secrecyLeakageRate W hM₀ hM₁ := by
  rw [CMACBlockCode.secrecyLeakageRate_def]
  exact div_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg n)

end MeasureAndMetrics
end JointDistribution

/-! ### Operational Secrecy Rate Region -/

section OperationalRegion
variable {X₁ X₂ Y Y₂ : Type*}
  [MeasurableSpace X₁] [MeasurableSpace X₂] [MeasurableSpace Y] [MeasurableSpace Y₂]

/-- A rate pair `(R₀, R₁)` (in nats per channel use) is achievable for the CMAC-CM `W` if
`R₀, R₁ ≥ 0` and for every `ε > 0` and sufficiently large `n` there is a stochastic CMAC-CM code
with rates at least `R₀ - ε` and `R₁ - ε`, average error at most `ε`, and leakage rate at most
`ε`. -/
def IsAchievableCMACRatePair (W : X₁ × X₂ → PMF (Y × Y₂)) (R₀ R₁ : ℝ) : Prop :=
  0 ≤ R₀ ∧ 0 ≤ R₁ ∧ ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n →
    ∃ (M₀ M₁ : ℕ) (hM₀ : 0 < M₀) (hM₁ : 0 < M₁) (C : CMACBlockCode X₁ X₂ Y Y₂ n M₀ M₁),
      R₀ - ε ≤ Real.log (M₀ : ℝ) / (n : ℝ) ∧ R₁ - ε ≤ Real.log (M₁ : ℝ) / (n : ℝ) ∧
      C.avgBlockError W hM₀ hM₁ ≤ ε ∧ C.secrecyLeakageRate W hM₀ hM₁ ≤ ε

/-- Definitional unfolding of `IsAchievableCMACRatePair`. -/
lemma isAchievableCMACRatePair_def (W : X₁ × X₂ → PMF (Y × Y₂)) (R₀ R₁ : ℝ) :
    IsAchievableCMACRatePair W R₀ R₁ =
      (0 ≤ R₀ ∧ 0 ≤ R₁ ∧ ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n →
        ∃ (M₀ M₁ : ℕ) (hM₀ : 0 < M₀) (hM₁ : 0 < M₁) (C : CMACBlockCode X₁ X₂ Y Y₂ n M₀ M₁),
          R₀ - ε ≤ Real.log (M₀ : ℝ) / (n : ℝ) ∧ R₁ - ε ≤ Real.log (M₁ : ℝ) / (n : ℝ) ∧
          C.avgBlockError W hM₀ hM₁ ≤ ε ∧ C.secrecyLeakageRate W hM₀ hM₁ ≤ ε) := by rfl

/-- Equivalence characterization of `IsAchievableCMACRatePair`. -/
@[simp]
theorem isAchievableCMACRatePair_iff {W : X₁ × X₂ → PMF (Y × Y₂)} {R₀ R₁ : ℝ} :
    IsAchievableCMACRatePair W R₀ R₁ ↔
      0 ≤ R₀ ∧ 0 ≤ R₁ ∧ ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n →
        ∃ (M₀ M₁ : ℕ) (hM₀ : 0 < M₀) (hM₁ : 0 < M₁) (C : CMACBlockCode X₁ X₂ Y Y₂ n M₀ M₁),
          R₀ - ε ≤ Real.log (M₀ : ℝ) / (n : ℝ) ∧ R₁ - ε ≤ Real.log (M₁ : ℝ) / (n : ℝ) ∧
          C.avgBlockError W hM₀ hM₁ ≤ ε ∧ C.secrecyLeakageRate W hM₀ hM₁ ≤ ε := by rfl

/-- Operational secrecy capacity region of a CMAC-CM `W`. -/
def operationalCMACSecrecyRegion (W : X₁ × X₂ → PMF (Y × Y₂)) : Set (ℝ × ℝ) :=
  {R | IsAchievableCMACRatePair W R.1 R.2}

/-- Definitional unfolding of `operationalCMACSecrecyRegion`. -/
lemma operationalCMACSecrecyRegion_def (W : X₁ × X₂ → PMF (Y × Y₂)) :
    operationalCMACSecrecyRegion W = {R | IsAchievableCMACRatePair W R.1 R.2} := by rfl

/-- Membership characterization of `operationalCMACSecrecyRegion`. -/
@[simp]
theorem mem_operationalCMACSecrecyRegion_iff {W : X₁ × X₂ → PMF (Y × Y₂)}
    {R : ℝ × ℝ} : R ∈ operationalCMACSecrecyRegion W ↔ IsAchievableCMACRatePair W R.1 R.2 := by rfl

/-- The operational secrecy rate region of any CMAC-CM is closed in `ℝ × ℝ`. -/
theorem isClosed_operationalCMACSecrecyRegion (W : X₁ × X₂ → PMF (Y × Y₂)) :
    IsClosed (operationalCMACSecrecyRegion W) := by
  rw [← closure_subset_iff_isClosed]; intro R hR
  have hsub : operationalCMACSecrecyRegion W ⊆ Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ) := fun _ h ↦
    ⟨h.1, h.2.1⟩
  have hnonneg := (isClosed_Ici.prod isClosed_Ici).closure_subset_iff.mpr hsub hR
  refine ⟨hnonneg.1, hnonneg.2, fun ε hε ↦ ?_⟩
  obtain ⟨R', hR'mem, hdist⟩ := Metric.mem_closure_iff.mp hR (ε / 2) (half_pos hε)
  obtain ⟨N, hN, hcode⟩ := hR'mem.2.2 (ε / 2) (half_pos hε)
  refine ⟨N, hN, fun n hn ↦ ?_⟩
  obtain ⟨M₀, M₁, hM₀, hM₁, C, hr₀, hr₁, herr, hsec⟩ := hcode n hn
  have hdist₁ := (abs_sub_lt_iff.mp ((le_max_left _ _).trans_lt hdist)).1
  have hdist₂ := (abs_sub_lt_iff.mp ((le_max_right _ _).trans_lt hdist)).1
  exact ⟨M₀, M₁, hM₀, hM₁, C, by linarith, by linarith,
    herr.trans (by linarith), hsec.trans (by linarith)⟩

/-- The zero rate pair `(0, 0)` belongs to `operationalCMACSecrecyRegion W` whenever both input
alphabets are nonempty. -/
theorem zero_mem_operationalCMACSecrecyRegion [Nonempty X₁] [Nonempty X₂]
    (W : X₁ × X₂ → PMF (Y × Y₂)) :
    ((0 : ℝ), (0 : ℝ)) ∈ operationalCMACSecrecyRegion W := by
  obtain ⟨x₁₀⟩ := ‹Nonempty X₁›; obtain ⟨x₂₀⟩ := ‹Nonempty X₂›
  refine ⟨le_rfl, le_rfl, fun ε hε ↦ ⟨1, Nat.one_pos, fun n _ ↦ ?_⟩⟩
  let Ω := Fin 1 × Fin 1 × (Fin n → X₁) × (Fin n → X₂) × (Fin n → Y) × (Fin n → Y₂)
  let C : CMACBlockCode X₁ X₂ Y Y₂ n 1 1 :=
    { enc₁ := fun _ _ ↦ PMF.pure (fun _ ↦ x₁₀), enc₂ := fun _ ↦ PMF.pure (fun _ ↦ x₂₀),
      dec := fun _ ↦ (0, 0) }
  refine ⟨1, 1, Nat.one_pos, Nat.one_pos, C, by simp; linarith, by simp; linarith, ?_, ?_⟩
  · rw [CMACBlockCode.avgBlockError_def,
      show {ω : Ω | C.dec ω.2.2.2.2.1 ≠ (ω.1, ω.2.1)} = ∅ by
        ext ω; simp [C, Subsingleton.elim ω.1 (0 : Fin 1), Subsingleton.elim ω.2.1 (0 : Fin 1)],
      measureReal_empty]; exact hε.le
  · rw [CMACBlockCode.secrecyLeakageRate_def]
    have hX : Measurable (fun ω : Ω ↦ ω.2.1) := measurable_fst.comp measurable_snd
    have hY : Measurable (fun ω : Ω ↦ (ω.2.2.2.2.2, ω.2.2.2.1, ω.1)) :=
      ((measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
        measurable_snd)))).prodMk
        ((measurable_fst.comp (measurable_snd.comp (measurable_snd.comp
          measurable_snd))).prodMk measurable_fst))
    have hmi : mutualInfoRV (fun ω : Ω ↦ ω.2.1) (fun ω ↦ (ω.2.2.2.2.2, ω.2.2.2.1, ω.1))
        (C.jointMeasure W Nat.one_pos Nat.one_pos) = 0 := by
      rw [mutualInfoRV_eq_zero_iff_indepFun hX.aemeasurable hY.aemeasurable,
        show (fun ω : Ω ↦ ω.2.1) = fun _ ↦ (0 : Fin 1) from funext fun ω ↦ Subsingleton.elim _ _]
      exact indepFun_const_left (0 : Fin 1) _
    rw [hmi]; simp [hε.le]

/-- The operational secrecy rate region is downward closed in the nonnegative quadrant. -/
theorem operationalCMACSecrecyRegion_downward {W : X₁ × X₂ → PMF (Y × Y₂)}
    {R₀ R₁ r₀ r₁ : ℝ} (hR : (R₀, R₁) ∈ operationalCMACSecrecyRegion W)
    (hr₀ : 0 ≤ r₀) (h0 : r₀ ≤ R₀) (hr₁ : 0 ≤ r₁) (h1 : r₁ ≤ R₁) :
    (r₀, r₁) ∈ operationalCMACSecrecyRegion W := by
  refine ⟨hr₀, hr₁, fun ε hε ↦ ?_⟩
  obtain ⟨N, hN, hcode⟩ := hR.2.2 ε hε
  refine ⟨N, hN, fun n hn ↦ ?_⟩
  obtain ⟨M₀, M₁, hM₀, hM₁, C, hr₀', hr₁', herr, hsec⟩ := hcode n hn
  exact ⟨M₀, M₁, hM₀, hM₁, C, by linarith, by linarith, herr, hsec⟩

end OperationalRegion

/-! ### Single-Letter Liang–Poor Achievable Secrecy Region -/

section SingleLetterRegion
variable {Q U X₁ X₂ Y Y₂ : Type*}

/-- Single-letter joint PMF `p(q, x₂) p(u | q) p(x₁ | u) W(y, y₂ | x₁, x₂)` on
`Q × U × X₁ × X₂ × Y × Y₂`. -/
def cmacSingleLetterPMF (pQX₂ : PMF (Q × X₂)) (pU : Q → PMF U) (pX₁ : U → PMF X₁)
    (W : X₁ × X₂ → PMF (Y × Y₂)) : PMF (Q × U × X₁ × X₂ × Y × Y₂) :=
  pQX₂.bind fun qx₂ ↦ (pU qx₂.1).bind fun u ↦ (pX₁ u).bind fun x₁ ↦
    (W (x₁, qx₂.2)).map fun yy₂ ↦ (qx₂.1, u, x₁, qx₂.2, yy₂.1, yy₂.2)

/-- Definitional unfolding of `cmacSingleLetterPMF`. -/
lemma cmacSingleLetterPMF_def (pQX₂ : PMF (Q × X₂)) (pU : Q → PMF U) (pX₁ : U → PMF X₁)
    (W : X₁ × X₂ → PMF (Y × Y₂)) :
    cmacSingleLetterPMF pQX₂ pU pX₁ W =
      pQX₂.bind fun qx₂ ↦ (pU qx₂.1).bind fun u ↦ (pX₁ u).bind fun x₁ ↦
        (W (x₁, qx₂.2)).map fun yy₂ ↦ (qx₂.1, u, x₁, qx₂.2, yy₂.1, yy₂.2) := by rfl

/-- Pointwise mass formula for `cmacSingleLetterPMF`. -/
@[simp]
theorem cmacSingleLetterPMF_apply (pQX₂ : PMF (Q × X₂)) (pU : Q → PMF U) (pX₁ : U → PMF X₁)
    (W : X₁ × X₂ → PMF (Y × Y₂)) (z : Q × U × X₁ × X₂ × Y × Y₂) :
    cmacSingleLetterPMF pQX₂ pU pX₁ W z =
      pQX₂ (z.1, z.2.2.2.1) * pU z.1 z.2.1 * pX₁ z.2.1 z.2.2.1 *
        W (z.2.2.1, z.2.2.2.1) (z.2.2.2.2.1, z.2.2.2.2.2) := by
  classical
  rcases z with ⟨q, u, x₁, x₂, y, y₂⟩
  rw [cmacSingleLetterPMF_def]; simp only [PMF.bind_apply, PMF.map_apply]
  have heq : ∀ (qx₂ : Q × X₂) (u' : U) (x₁' : X₁) (yy₂ : Y × Y₂),
      ((q, u, x₁, x₂, y, y₂) = (qx₂.1, u', x₁', qx₂.2, yy₂.1, yy₂.2)) ↔
      (((q, x₂) = qx₂ ∧ u = u') ∧ x₁ = x₁') ∧ (y, y₂) = yy₂ := by
    rintro ⟨q', x₂'⟩ u' x₁' ⟨y', y₂'⟩; simp [and_assoc]; tauto
  simp only [heq, tsum_ite_and_eq, tsum_mul_ite_and_eq, tsum_mul_ite_eq]; ring

section SingleLetterMeasure
variable [MeasurableSpace Q] [MeasurableSpace U] [MeasurableSpace X₁]
  [MeasurableSpace X₂] [MeasurableSpace Y] [MeasurableSpace Y₂]
  (pQX₂ : PMF (Q × X₂)) (pU : Q → PMF U) (pX₁ : U → PMF X₁)
  (W : X₁ × X₂ → PMF (Y × Y₂))

/-- Single-letter probability measure associated with `cmacSingleLetterPMF`. -/
def cmacSingleLetterMeasure : Measure (Q × U × X₁ × X₂ × Y × Y₂) :=
  (cmacSingleLetterPMF pQX₂ pU pX₁ W).toMeasure

/-- Definitional unfolding of `cmacSingleLetterMeasure`. -/
lemma cmacSingleLetterMeasure_def :
    cmacSingleLetterMeasure pQX₂ pU pX₁ W =
      (cmacSingleLetterPMF pQX₂ pU pX₁ W).toMeasure := by rfl

/-- The single-letter CMAC-CM joint measure is a probability measure. -/
instance instIsProbabilityMeasureCMACSingleLetterMeasure :
    IsProbabilityMeasure (cmacSingleLetterMeasure pQX₂ pU pX₁ W) := by
  rw [cmacSingleLetterMeasure_def]; infer_instance

end SingleLetterMeasure
end SingleLetterRegion

universe u in
/-- Single-letter Liang–Poor achievable secrecy region for a discrete memoryless CMAC-CM `W`. -/
def cmacSingleLetterRegion {X₁ X₂ Y Y₂ : Type u} [Fintype X₂] [Fintype Y] [Fintype Y₂]
    [MeasurableSpace X₁] [MeasurableSpace X₂] [MeasurableSpace Y] [MeasurableSpace Y₂]
    (W : X₁ × X₂ → PMF (Y × Y₂)) : Set (ℝ × ℝ) :=
  {R : ℝ × ℝ | 0 ≤ R.1 ∧ 0 ≤ R.2 ∧
    ∃ (Q U : Type u) (_ : Fintype Q) (_ : Fintype U)
      (_ : MeasurableSpace Q) (_ : MeasurableSingletonClass Q)
      (_ : MeasurableSpace U) (_ : MeasurableSingletonClass U)
      (pQX₂ : PMF (Q × X₂)) (pU : Q → PMF U) (pX₁ : U → PMF X₁),
      let P := cmacSingleLetterMeasure pQX₂ pU pX₁ W
      R.2 ≤ condMutualInfoRVReal (fun ω ↦ ω.2.1) (fun ω ↦ ω.2.2.2.2.1)
              (fun ω ↦ (ω.2.2.2.1, ω.1)) P -
            condMutualInfoRVReal (fun ω ↦ ω.2.1) (fun ω ↦ ω.2.2.2.2.2)
              (fun ω ↦ (ω.2.2.2.1, ω.1)) P ∧
      R.1 + R.2 ≤ (mutualInfoRV (fun ω ↦ (ω.2.1, ω.2.2.2.1, ω.1))
              (fun ω ↦ ω.2.2.2.2.1) P).toReal -
            condMutualInfoRVReal (fun ω ↦ ω.2.1) (fun ω ↦ ω.2.2.2.2.2)
              (fun ω ↦ (ω.2.2.2.1, ω.1)) P}

universe u in
/-- Definitional unfolding of `cmacSingleLetterRegion`. -/
lemma cmacSingleLetterRegion_def {X₁ X₂ Y Y₂ : Type u} [Fintype X₂] [Fintype Y] [Fintype Y₂]
    [MeasurableSpace X₁] [MeasurableSpace X₂] [MeasurableSpace Y] [MeasurableSpace Y₂]
    (W : X₁ × X₂ → PMF (Y × Y₂)) :
    cmacSingleLetterRegion W =
      {R : ℝ × ℝ | 0 ≤ R.1 ∧ 0 ≤ R.2 ∧
        ∃ (Q U : Type u) (_ : Fintype Q) (_ : Fintype U)
          (_ : MeasurableSpace Q) (_ : MeasurableSingletonClass Q)
          (_ : MeasurableSpace U) (_ : MeasurableSingletonClass U)
          (pQX₂ : PMF (Q × X₂)) (pU : Q → PMF U) (pX₁ : U → PMF X₁),
          let P := cmacSingleLetterMeasure pQX₂ pU pX₁ W
          R.2 ≤ condMutualInfoRVReal (fun ω ↦ ω.2.1) (fun ω ↦ ω.2.2.2.2.1)
                  (fun ω ↦ (ω.2.2.2.1, ω.1)) P -
                condMutualInfoRVReal (fun ω ↦ ω.2.1) (fun ω ↦ ω.2.2.2.2.2)
                  (fun ω ↦ (ω.2.2.2.1, ω.1)) P ∧
          R.1 + R.2 ≤ (mutualInfoRV (fun ω ↦ (ω.2.1, ω.2.2.2.1, ω.1))
                  (fun ω ↦ ω.2.2.2.2.1) P).toReal -
                condMutualInfoRVReal (fun ω ↦ ω.2.1) (fun ω ↦ ω.2.2.2.2.2)
                  (fun ω ↦ (ω.2.2.2.1, ω.1)) P} := by rfl

/-! ### Unconditional Base-Case and Sharpness Witnesses -/

section Witnesses

/-- Noiseless binary CMAC-CM in which the destination observes `(x₁, x₂)` noiselessly while
User 2 observes only its own input `x₂`. -/
def cmacNoiselessBool : Bool × Bool → PMF ((Bool × Bool) × Bool) :=
  fun x ↦ PMF.pure (x, x.2)

/-- Definitional unfolding of `cmacNoiselessBool`. -/
lemma cmacNoiselessBool_def :
    cmacNoiselessBool = fun x : Bool × Bool ↦ PMF.pure (x, x.2) := by rfl

/-- Evaluating `cmacNoiselessBool` at `(x₁, x₂)`. -/
@[simp]
theorem cmacNoiselessBool_apply (x : Bool × Bool) :
    cmacNoiselessBool x = PMF.pure (x, x.2) := by rfl

private lemma pmf_uniformFintype_prod_toMeasure {α β : Type*} [Fintype α] [Nonempty α]
    [Fintype β] [Nonempty β] [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β] :
    (PMF.uniformFintype (α × β)).toMeasure =
      (PMF.uniformFintype α).toMeasure.prod (PMF.uniformFintype β).toMeasure := by
  refine Measure.ext_of_singleton fun ⟨a, b⟩ ↦ ?_
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), PMF.uniformFintype_apply,
    ← Set.singleton_prod_singleton, Measure.prod_prod,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.uniformFintype_apply, PMF.uniformFintype_apply, Fintype.card_prod, Nat.cast_mul,
    ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
      (Or.inl (ENNReal.natCast_ne_top _))]

/-- Nontrivial base case: for the noiseless binary CMAC-CM `cmacNoiselessBool`, the full-rate
pair `(log 2, log 2)` lies in both the single-letter region and the operational secrecy region. -/
theorem log_two_pair_mem_cmac_noiseless_bool :
    (Real.log 2, Real.log 2) ∈ cmacSingleLetterRegion cmacNoiselessBool ∧
    (Real.log 2, Real.log 2) ∈ operationalCMACSecrecyRegion cmacNoiselessBool := by
  have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  constructor
  · rw [cmacSingleLetterRegion_def]
    let pQX₂ : PMF (Unit × Bool) := (PMF.uniformFintype Bool).map fun x₂ ↦ ((), x₂)
    let pU : Unit → PMF Bool := fun _ ↦ PMF.uniformFintype Bool
    let pX₁ : Bool → PMF Bool := fun u ↦ PMF.pure u
    refine ⟨hlog2_nn, hlog2_nn, Unit, Bool, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, pQX₂, pU, pX₁, ?_⟩
    let P := cmacSingleLetterMeasure pQX₂ pU pX₁ cmacNoiselessBool
    let f : Bool × Bool → Unit × Bool × Bool × Bool × (Bool × Bool) × Bool :=
      fun p ↦ ((), p.2, p.2, p.1, (p.2, p.1), p.1)
    let Q₀ : Measure (Bool × Bool) := (PMF.uniformFintype (Bool × Bool)).toMeasure
    have hP : P = Q₀.map f := by
      have hpmf : cmacSingleLetterPMF pQX₂ pU pX₁ cmacNoiselessBool =
          (PMF.uniformFintype (Bool × Bool)).map f := by
        rw [cmacSingleLetterPMF_def, ← pmf_uniformFintype_prod_bind]
        simp only [pQX₂, pU, pX₁, cmacNoiselessBool_apply, PMF.bind_map, PMF.pure_bind,
          PMF.pure_map, PMF.map_bind, PMF.map_comp, Function.comp_def, f]; congr 1
      dsimp only [P, Q₀]
      rw [cmacSingleLetterMeasure_def, hpmf, ← PMF.toMeasure_map f _ (measurable_of_countable f)]
    have hmap_comp : ∀ {α : Type} [MeasurableSpace α] (g : _ → α), P.map g = Q₀.map (g ∘ f) :=
      fun g ↦ by rw [hP, Measure.map_map (measurable_of_countable g) (measurable_of_countable f)]
    have hQswap : Q₀.map (fun p : Bool × Bool ↦ (p.2, p.1)) = Q₀ := by
      dsimp only [Q₀]; rw [pmf_uniformFintype_prod_toMeasure]; exact Measure.prod_swap
    have hae : ∀ {α : Type} [MeasurableSpace α] (g : _ → α), AEMeasurable g P := fun g ↦
      (measurable_of_countable g).aemeasurable
    have hI_leak : condMutualInfoRVReal (fun ω ↦ ω.2.1) (fun ω ↦ ω.2.2.2.2.2)
        (fun ω ↦ (ω.2.2.2.1, ω.1)) P = 0 := by
      have hcomm := condMutualInfoRVReal_comm (P := P) (U := fun ω ↦ ω.2.1)
        (V := fun ω ↦ ω.2.2.2.2.2) (W := fun ω ↦ (ω.2.2.2.1, ω.1)) (hae _) (hae _) (hae _)
      have hsub := condMutualInfoRVReal_eq_cond_sub (P := P) (U := fun ω ↦ ω.2.2.2.2.2)
        (V := fun ω ↦ ω.2.1) (W := fun ω ↦ (ω.2.2.2.1, ω.1)) (hae _) (hae _) (hae _)
      have hH0 : condEntropyRVReal (fun ω ↦ ω.2.2.2.2.2) (fun ω ↦ (ω.2.2.2.1, ω.1)) P = 0 := by
        rw [condEntropyRVReal_def, hmap_comp, ← condEntropyRVReal_def]
        exact condEntropyRVReal_comp_self (g := Prod.fst) (V := fun p : Bool × Bool ↦ (p.1, ()))
          measurable_fst (measurable_of_countable _).aemeasurable
      have hnn1 := condMutualInfoRVReal_nonneg (P := P) (U := fun ω ↦ ω.2.1)
        (V := fun ω ↦ ω.2.2.2.2.2) (W := fun ω ↦ (ω.2.2.2.1, ω.1)) (hae _) (hae _) (hae _)
      linarith [condEntropyRVReal_nonneg (fun ω ↦ ω.2.2.2.2.2)
        (fun ω ↦ (ω.2.1, (ω.2.2.2.1, ω.1))) P]
    have hI_sec : condMutualInfoRVReal (fun ω ↦ ω.2.1) (fun ω ↦ ω.2.2.2.2.1)
        (fun ω ↦ (ω.2.2.2.1, ω.1)) P = Real.log 2 := by
      rw [condMutualInfoRVReal_eq_cond_sub (hae _) (hae _) (hae _)]
      have hH1 : condEntropyRVReal (fun ω ↦ ω.2.1) (fun ω ↦ (ω.2.2.2.1, ω.1)) P = Real.log 2 := by
        rw [condEntropyRVReal_def, hmap_comp]
        change condEntropyRVReal Prod.snd
          ((MeasurableEquiv.prodPUnit (α := Bool)).symm ∘ Prod.fst) Q₀ = Real.log 2
        rw [condEntropyRVReal_comp_equiv_right (MeasurableEquiv.prodPUnit (α := Bool)).symm
          measurable_snd.aemeasurable measurable_fst.aemeasurable, condEntropyRVReal_def, hQswap]
        dsimp only [Q₀]
        rw [pmf_uniformFintype_prod_toMeasure, condEntropyReal_prod,
          shannonEntropyReal_uniformFintype, Fintype.card_bool]; norm_num
      have hH2 : condEntropyRVReal (fun ω ↦ ω.2.1)
          (fun ω ↦ (ω.2.2.2.2.1, (ω.2.2.2.1, ω.1))) P = 0 := by
        rw [condEntropyRVReal_def, hmap_comp, ← condEntropyRVReal_def]
        exact condEntropyRVReal_comp_self (g := fun z : (Bool × Bool) × (Bool × Unit) ↦ z.1.1)
          (V := fun p : Bool × Bool ↦ ((p.2, p.1), (p.1, ())))
          (measurable_of_countable _) (measurable_of_countable _).aemeasurable
      rw [hH1, hH2, sub_zero]
    have hI_sum : (mutualInfoRV (fun ω ↦ (ω.2.1, ω.2.2.2.1, ω.1))
        (fun ω ↦ ω.2.2.2.2.1) P).toReal = 2 * Real.log 2 := by
      rw [mutualInfoRV_comm (hae _) (hae _),
        toReal_mutualInfoRV_eq_sub_condEntropyRVReal (hae _) (hae _)]
      have hHY : shannonEntropyRVReal (fun ω ↦ ω.2.2.2.2.1) P = 2 * Real.log 2 := by
        rw [shannonEntropyRVReal_def, hmap_comp,
          show ((fun ω ↦ ω.2.2.2.2.1) ∘ f) = fun p : Bool × Bool ↦ (p.2, p.1) from rfl, hQswap]
        dsimp only [Q₀]; rw [shannonEntropyReal_uniformFintype,
          show ((Fintype.card (Bool × Bool) : ℕ) : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num,
          Real.log_pow]; norm_num
      have hHcond : condEntropyRVReal (fun ω ↦ ω.2.2.2.2.1)
          (fun ω ↦ (ω.2.1, ω.2.2.2.1, ω.1)) P = 0 := by
        rw [condEntropyRVReal_def, hmap_comp, ← condEntropyRVReal_def]
        exact condEntropyRVReal_comp_self (g := fun z : Bool × Bool × Unit ↦ (z.1, z.2.1))
          (V := fun p : Bool × Bool ↦ (p.2, p.1, ()))
          (measurable_of_countable _) (measurable_of_countable _).aemeasurable
      rw [hHY, hHcond, sub_zero]
    dsimp only [P] at hI_leak hI_sec hI_sum ⊢; exact ⟨by linarith, by linarith⟩
  · refine ⟨hlog2_nn, hlog2_nn, fun ε hε ↦ ⟨1, Nat.one_pos, fun n hn ↦ ?_⟩⟩
    have hMpos : 0 < 2 ^ n := pow_pos (by norm_num) n
    let e : Fin (2 ^ n) ≃ (Fin n → Bool) := Fintype.equivOfCardEq (by simp)
    let C : CMACBlockCode Bool Bool (Bool × Bool) Bool n (2 ^ n) (2 ^ n) :=
      { enc₁ := fun _ w₁ ↦ PMF.pure (e w₁), enc₂ := fun w₀ ↦ PMF.pure (e w₀),
        dec := fun y ↦ (e.symm (fun i ↦ (y i).2), e.symm (fun i ↦ (y i).1)) }
    have hrate : Real.log ((2 ^ n : ℕ) : ℝ) / (n : ℝ) = Real.log 2 := by
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow,
        mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (by omega))]
    let g : Fin (2 ^ n) × Fin (2 ^ n) → Fin (2 ^ n) × Fin (2 ^ n) × (Fin n → Bool) ×
        (Fin n → Bool) × (Fin n → Bool × Bool) × (Fin n → Bool) :=
      fun p ↦ (p.1, p.2, e p.2, e p.1, fun i ↦ (e p.2 i, e p.1 i), e p.1)
    let _ : Nonempty (Fin (2 ^ n)) := Fin.pos_iff_nonempty.mp hMpos
    have hP : C.jointMeasure cmacNoiselessBool hMpos hMpos =
        (PMF.uniformFintype (Fin (2 ^ n) × Fin (2 ^ n))).toMeasure.map g := by
      have hpmf : C.jointPMF cmacNoiselessBool hMpos hMpos =
          (PMF.uniformFintype (Fin (2 ^ n) × Fin (2 ^ n))).map g := by
        rw [CMACBlockCode.jointPMF_def, ← pmf_uniformFintype_prod_bind]
        simp only [C, cmacNoiselessBool_apply, pmf_pi_pure, PMF.pure_bind,
          PMF.pure_map, PMF.map_bind, PMF.map_comp, Function.comp_def, g]; congr 1
      rw [CMACBlockCode.jointMeasure_def, hpmf, ← PMF.toMeasure_map g _ (measurable_of_countable g)]
    refine ⟨2 ^ n, 2 ^ n, hMpos, hMpos, C, by linarith, by linarith, ?_, ?_⟩
    · rw [CMACBlockCode.avgBlockError_def, hP, Measure.real,
        Measure.map_apply (measurable_of_countable g) (MeasurableSet.of_discrete),
        show g ⁻¹' {ω | C.dec ω.2.2.2.2.1 ≠ (ω.1, ω.2.1)} = ∅ by ext ⟨w₀, w₁⟩; simp [g, C],
        measure_empty, ENNReal.toReal_zero]; exact hε.le
    · rw [CMACBlockCode.secrecyLeakageRate_def]
      have hmi : mutualInfoRV (fun ω ↦ ω.2.1) (fun ω ↦ (ω.2.2.2.2.2, ω.2.2.2.1, ω.1))
          (C.jointMeasure cmacNoiselessBool hMpos hMpos) = 0 := by
        rw [mutualInfoRV_def, hP, Measure.map_map (measurable_of_countable _)
          (measurable_of_countable g), pmf_uniformFintype_prod_toMeasure]
        let μ₀ := (PMF.uniformFintype (Fin (2 ^ n))).toMeasure
        let h₂ : Fin (2 ^ n) → (Fin n → Bool) × (Fin n → Bool) × Fin (2 ^ n) :=
          fun w₀ ↦ (e w₀, e w₀, w₀)
        change mutualInfo ((μ₀.prod μ₀).map ((Prod.map id h₂) ∘ Prod.swap)) = 0
        rw [← Measure.map_map (measurable_id.prodMap (measurable_of_countable h₂)) measurable_swap,
          Measure.prod_swap,
          ← Measure.map_prod_map μ₀ μ₀ measurable_id (measurable_of_countable h₂),
          Measure.map_id, mutualInfo_prod]
      rw [hmi]; simp [hε.le]

/-- Full-eavesdropper binary CMAC-CM in which User 2 observes the exact same noiseless output
`Y₂ = Y = (x₁, x₂)` as the destination. -/
def cmacFullEavesBool : Bool × Bool → PMF ((Bool × Bool) × (Bool × Bool)) :=
  fun x ↦ PMF.pure (x, x)

/-- Definitional unfolding of `cmacFullEavesBool`. -/
lemma cmacFullEavesBool_def :
    cmacFullEavesBool = fun x : Bool × Bool ↦ PMF.pure (x, x) := by rfl

/-- Evaluating `cmacFullEavesBool` at `(x₁, x₂)`. -/
@[simp]
theorem cmacFullEavesBool_apply (x : Bool × Bool) :
    cmacFullEavesBool x = PMF.pure (x, x) := by rfl

private lemma cmacJointPMF_map_w₁ {X₁ X₂ Y Y₂ : Type*} {n M₀ M₁ : ℕ}
    (C : CMACBlockCode X₁ X₂ Y Y₂ n M₀ M₁) (W : X₁ × X₂ → PMF (Y × Y₂))
    (hM₀ : 0 < M₀) (hM₁ : 0 < M₁) :
    let _ : Nonempty (Fin M₁) := Fin.pos_iff_nonempty.mp hM₁
    (C.jointPMF W hM₀ hM₁).map (fun ω ↦ ω.2.1) = PMF.uniformFintype (Fin M₁) := by
  let _ : Nonempty (Fin M₀) := Fin.pos_iff_nonempty.mp hM₀
  let _ : Nonempty (Fin M₁) := Fin.pos_iff_nonempty.mp hM₁
  rw [CMACBlockCode.jointPMF_def]
  simp only [PMF.map_bind, PMF.map_comp, Function.comp_def, pmf_map_const, pmf_bind_const,
    PMF.bind_pure]

/-- Hypothesis-sharpness converse: for the full-eavesdropper channel `cmacFullEavesBool` where
`Y₂ = Y`, every operationally achievable CMAC-CM rate pair has zero confidential rate `R₁ = 0`. -/
theorem eq_zero_of_mem_operationalCMACSecrecyRegion_fullEavesBool {R : ℝ × ℝ}
    (hR : R ∈ operationalCMACSecrecyRegion cmacFullEavesBool) : R.2 = 0 := by
  by_contra hne
  have hpos : 0 < R.2 := lt_of_le_of_ne hR.2.1 (Ne.symm hne)
  let ε : ℝ := min (R.2 / 8) (1 / 4)
  have hε_pos : 0 < ε := lt_min (by linarith) (by norm_num)
  have hε_le_R : ε ≤ R.2 / 8 := min_le_left _ _
  have hε_le_quarter : ε ≤ 1 / 4 := min_le_right _ _
  obtain ⟨N, hN, hcode⟩ := hR.2.2 ε hε_pos
  let n : ℕ := max N (Nat.ceil (1 / ε) + 1)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hN (le_max_left _ _))
  obtain ⟨M₀, M₁, hM₀, hM₁, C, _, hrate₁, herr, hsec⟩ := hcode n (le_max_left _ _)
  have hlog2_div_le : Real.log 2 / (n : ℝ) ≤ ε := by
    have hlog2_le : Real.log 2 ≤ 1 :=
      (Real.log_le_log (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)])).trans_eq
        (Real.log_exp 1)
    have hceil : 1 / ε ≤ (n : ℝ) := (Nat.le_ceil (1 / ε)).trans
      (by exact_mod_cast le_trans (Nat.le_succ _) (le_max_right N _))
    exact (div_le_div_of_nonneg_right hlog2_le hn_pos.le).trans
      ((div_le_iff₀ hn_pos).mpr (by linarith [(div_le_iff₀ hε_pos).mp hceil]))
  have hkey : (1 - ε) * (Real.log (M₁ : ℝ) / (n : ℝ)) ≤ ε + Real.log 2 / (n : ℝ) := by
    by_cases hM₁_two : 2 ≤ M₁
    · let Ω := Fin M₀ × Fin M₁ × (Fin n → Bool) × (Fin n → Bool) ×
        (Fin n → Bool × Bool) × (Fin n → Bool × Bool)
      let P : Measure Ω := C.jointMeasure cmacFullEavesBool hM₀ hM₁
      let W₁ : Ω → Fin M₁ := fun ω ↦ ω.2.1
      let E : Ω → (Fin n → Bool × Bool) × (Fin n → Bool) × Fin M₀ :=
        fun ω ↦ (ω.2.2.2.2.2, ω.2.2.2.1, ω.1)
      let gHat : (Fin n → Bool × Bool) × (Fin n → Bool) × Fin M₀ → Fin M₁ := fun e ↦ (C.dec e.1).2
      have hnull : P {ω : Ω | ω.2.2.2.2.2 ≠ ω.2.2.2.2.1} = 0 := by
        dsimp only [P]
        rw [CMACBlockCode.jointMeasure_def, PMF.toMeasure_apply _ MeasurableSet.of_discrete]
        refine tsum_eq_zero_iff.mpr fun z ↦ ?_
        by_cases hz : z.2.2.2.2.2 ≠ z.2.2.2.2.1
        · rw [Set.indicator_of_mem hz, CMACBlockCode.jointPMF_apply]
          obtain ⟨i₀, hi₀⟩ : ∃ i : Fin n, z.2.2.2.2.2 i ≠ z.2.2.2.2.1 i := by
            by_contra hall; push Not at hall; exact hz (funext hall)
          have hprod0 : (∏ i : Fin n, cmacFullEavesBool (z.2.2.1 i, z.2.2.2.1 i)
              (z.2.2.2.2.1 i, z.2.2.2.2.2 i)) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ i₀) (by
              simp only [cmacFullEavesBool_apply, PMF.pure_apply, ite_eq_right_iff]
              exact fun h' ↦ absurd ((congrArg Prod.snd h').trans (congrArg Prod.fst h').symm) hi₀)
          rw [hprod0, mul_zero]
        · rw [Set.indicator_of_notMem hz]
      have hpe_le : P.real {ω : Ω | gHat (E ω) ≠ W₁ ω} ≤
          C.avgBlockError cmacFullEavesBool hM₀ hM₁ := by
        rw [CMACBlockCode.avgBlockError_def]
        have hsub : {ω : Ω | gHat (E ω) ≠ W₁ ω} ⊆
            {ω : Ω | C.dec ω.2.2.2.2.1 ≠ (ω.1, ω.2.1)} ∪
              {ω : Ω | ω.2.2.2.2.2 ≠ ω.2.2.2.2.1} := by
          intro ω hω; by_cases heq : ω.2.2.2.2.2 = ω.2.2.2.2.1
          · left; intro hdec; apply hω; dsimp only [gHat, E, W₁]; rw [heq, hdec]
          · exact Or.inr heq
        exact ENNReal.toReal_mono (measure_ne_top _ _)
          ((measure_mono hsub).trans ((measure_union_le _ _).trans (by rw [hnull, add_zero])))
      have hH_W₁ : shannonEntropyRVReal W₁ P = Real.log (M₁ : ℝ) := by
        let _ : Nonempty (Fin M₁) := Fin.pos_iff_nonempty.mp hM₁
        rw [shannonEntropyRVReal_def, show P.map W₁ = (PMF.uniformFintype (Fin M₁)).toMeasure by
          dsimp only [P]
          rw [CMACBlockCode.jointMeasure_def, PMF.toMeasure_map W₁ _ (measurable_of_countable W₁),
            cmacJointPMF_map_w₁], shannonEntropyReal_uniformFintype, Fintype.card_fin]
      have hfano := condEntropyRVReal_sub_log_two_le_mul_error (P := P) (U := W₁) (V := E)
        (gHat := gHat) (by simpa using hM₁_two) (measurable_of_countable W₁).aemeasurable
        (measurable_of_countable E).aemeasurable (measurable_of_countable gHat)
      have hM₁_real : (2 : ℝ) ≤ (M₁ : ℝ) := by exact_mod_cast hM₁_two
      have hcond_le : condEntropyRVReal W₁ E P ≤ Real.log 2 + ε * Real.log (M₁ : ℝ) := by
        have h1 : P.real {ω | gHat (E ω) ≠ W₁ ω} * Real.log ((Fintype.card (Fin M₁) : ℝ) - 1) ≤
            ε * Real.log (M₁ : ℝ) := by
          rw [Fintype.card_fin]
          exact (mul_le_mul_of_nonneg_right (hpe_le.trans herr)
              (Real.log_nonneg (by linarith))).trans
            (mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) (by linarith)) hε_pos.le)
        linarith
      have hmi_eq :
          (mutualInfoRV W₁ E P).toReal = Real.log (M₁ : ℝ) - condEntropyRVReal W₁ E P :=
        (toReal_mutualInfoRV_eq_sub_condEntropyRVReal (measurable_of_countable W₁).aemeasurable
          (measurable_of_countable E).aemeasurable).trans (by rw [hH_W₁])
      have hdiv : Real.log (M₁ : ℝ) / (n : ℝ) ≤
          C.secrecyLeakageRate cmacFullEavesBool hM₀ hM₁ +
            Real.log 2 / (n : ℝ) + ε * (Real.log (M₁ : ℝ) / (n : ℝ)) := by
        rw [CMACBlockCode.secrecyLeakageRate_def]
        simpa only [add_div, mul_div_assoc] using
          div_le_div_of_nonneg_right (by linarith : Real.log (M₁ : ℝ) ≤
            (mutualInfoRV W₁ E P).toReal + Real.log 2 + ε * Real.log (M₁ : ℝ)) hn_pos.le
      linarith
    · have hM₁_eq : M₁ = 1 := by omega
      subst hM₁_eq; simp only [Nat.cast_one, Real.log_one, zero_div, mul_zero]
      exact add_nonneg hε_pos.le (div_nonneg (Real.log_nonneg (by norm_num)) hn_pos.le)
  have h1 : (1 - ε) * (R.2 - ε) ≤ (1 - ε) * (Real.log (M₁ : ℝ) / (n : ℝ)) :=
    mul_le_mul_of_nonneg_left hrate₁ (by linarith)
  nlinarith

/-- Hypothesis-sharpness corollary: `(0, log 2)` is not operationally achievable on the
full-eavesdropper channel `cmacFullEavesBool`, showing that the `- I(U; Y₂ | X₂, Q)` secrecy
penalty cannot be dropped from the Liang–Poor single-letter region. -/
theorem not_mem_operationalCMACSecrecyRegion_fullEavesBool :
    ((0 : ℝ), Real.log 2) ∉ operationalCMACSecrecyRegion cmacFullEavesBool := fun hmem ↦
  (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
    (eq_zero_of_mem_operationalCMACSecrecyRegion_fullEavesBool hmem)

end Witnesses

end InformationTheory
