module

public import PaperLib.Probability.BranchingProcess.VaryingEnvironment

/-!
# Absorption Times, Derivative Bridges, and Limit Theorems for Varying-Environment Branching

This module builds on `PaperLib.Probability.BranchingProcess.VaryingEnvironment` to develop
absorption times in $\mathbb{N} \cup \{\infty\}$, derivative-at-$1$ mean bridges, martingale
convergence, the Church--Lindvall almost-sure stabilization theorem, and concrete witnesses.

## Main declarations

- `ProbabilityTheory.absorptionZeroTime`, `ProbabilityTheory.absorptionGraveyardTime`,
  `ProbabilityTheory.absorptionTime`, `ProbabilityTheory.absorptionZeroTime_le_natCast_iff`,
  `ProbabilityTheory.absorptionGraveyardTime_le_natCast_iff`,
  `ProbabilityTheory.measurable_absorptionZeroTime`,
  `ProbabilityTheory.measurable_absorptionGraveyardTime`,
  `ProbabilityTheory.measurable_absorptionTime`.
- `ProbabilityTheory.absorptionZeroTime_le_natCast_ae`,
  `ProbabilityTheory.absorptionGraveyardTime_le_natCast_ae`,
  `ProbabilityTheory.natCast_lt_absorptionTime_ae`,
  `ProbabilityTheory.measureReal_absorptionZeroTime_lt_top`,
  `ProbabilityTheory.measureReal_absorptionGraveyardTime_lt_top`,
  `ProbabilityTheory.measureReal_absorptionTime_lt_top`.
- `ProbabilityTheory.setIntegral_getD_eq_of_tendsto_deriv`,
  `ProbabilityTheory.not_integrable_getD_of_tendsto_top`.
- `ProbabilityTheory.ae_tendsto_div_prod_offspringMean`,
  `ProbabilityTheory.ae_tendsto_of_summable_one_sub_singleton_one`.
- `ProbabilityTheory.defectiveBinaryMeasure`,
  `ProbabilityTheory.ae_eq_some_one_gwVaryingEnv_dirac_one`,
  `ProbabilityTheory.measureReal_absorption_defectiveBinaryMeasure`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal MeasureTheory NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

private lemma measurableSet_eval (n : ℕ) (p : Option ℕ → Prop) :
    MeasurableSet {x : ℕ → Option ℕ | p (x n)} :=
  (measurable_pi_apply n) (.of_discrete : MeasurableSet {y : Option ℕ | p y})

private lemma measurable_getD_nat : Measurable (fun y : Option ℕ ↦ (y.getD 0 : ℝ)) :=
  measurable_of_countable _

private lemma measurable_getD_enat : Measurable (fun y : Option ℕ ↦ (y.getD 0 : ℝ≥0∞)) :=
  measurable_of_countable _

private lemma measurable_getD_pow (s : ℝ) : Measurable (fun y : Option ℕ ↦ s ^ (y.getD 0)) :=
  measurable_of_countable _

private lemma ae_iff_transfer {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {P₀ : Measure (ℕ → Option ℕ)} {Z : ℕ → Ω → Option ℕ}
    (hZ : HasLaw (fun ω n ↦ Z n ω) P₀ P) {p : (ℕ → Option ℕ) → Prop}
    (hp : MeasurableSet {x | p x}) (hp0 : ∀ᵐ x ∂P₀, p x) : ∀ᵐ ω ∂P, p (fun n ↦ Z n ω) := by
  rw [ae_iff, show {ω | ¬p (fun n ↦ Z n ω)} = (fun ω n ↦ Z n ω) ⁻¹' {x | p x}ᶜ from rfl,
    ← Measure.map_apply_of_aemeasurable hZ.aemeasurable hp.compl, hZ.map_eq]
  exact ae_iff.mp hp0

/-! ### 1. Absorption times in `ℕ∞` and mean derivative bridges at `s = 1` -/

section AbsorptionTimes

/-- First hitting time (in `ℕ∞`) of the zero population state `some 0` for a process
`Z : ℕ → Ω → Option ℕ`. Returns `⊤` if `some 0` is never hit. -/
def absorptionZeroTime {Ω : Type*} (Z : ℕ → Ω → Option ℕ) (ω : Ω) : ℕ∞ :=
  ⨅ (n : ℕ) (_ : Z n ω = some 0), (n : ℕ∞)

/-- Definitional unfolding of `ProbabilityTheory.absorptionZeroTime`. -/
theorem absorptionZeroTime_def {Ω : Type*} (Z : ℕ → Ω → Option ℕ) (ω : Ω) :
    absorptionZeroTime Z ω = ⨅ (n : ℕ) (_ : Z n ω = some 0), (n : ℕ∞) := rfl

/-- First hitting time (in `ℕ∞`) of the cemetery state `none` for a process
`Z : ℕ → Ω → Option ℕ`. Returns `⊤` if `none` is never hit. -/
def absorptionGraveyardTime {Ω : Type*} (Z : ℕ → Ω → Option ℕ) (ω : Ω) : ℕ∞ :=
  ⨅ (n : ℕ) (_ : Z n ω = none), (n : ℕ∞)

/-- Definitional unfolding of `ProbabilityTheory.absorptionGraveyardTime`. -/
theorem absorptionGraveyardTime_def {Ω : Type*} (Z : ℕ → Ω → Option ℕ) (ω : Ω) :
    absorptionGraveyardTime Z ω = ⨅ (n : ℕ) (_ : Z n ω = none), (n : ℕ∞) := rfl

/-- Combined absorption time (in `ℕ∞`) into `{some 0, none}` for a process
`Z : ℕ → Ω → Option ℕ`. -/
def absorptionTime {Ω : Type*} (Z : ℕ → Ω → Option ℕ) (ω : Ω) : ℕ∞ :=
  min (absorptionZeroTime Z ω) (absorptionGraveyardTime Z ω)

/-- Definitional unfolding of `ProbabilityTheory.absorptionTime`. -/
theorem absorptionTime_def {Ω : Type*} (Z : ℕ → Ω → Option ℕ) (ω : Ω) :
    absorptionTime Z ω = min (absorptionZeroTime Z ω) (absorptionGraveyardTime Z ω) := rfl

private lemma iInf_natCast_le_iff (P : ℕ → Prop) (n : ℕ) :
    (⨅ (m : ℕ) (_ : P m), (m : ℕ∞)) ≤ (n : ℕ∞) ↔ ∃ m ≤ n, P m := by
  constructor
  · intro hle
    by_contra hno
    push Not at hno
    have hge : ((n + 1 : ℕ) : ℕ∞) ≤ ⨅ (m : ℕ) (_ : P m), (m : ℕ∞) :=
      le_iInf₂ fun m hm ↦ Nat.cast_le.mpr (Nat.succ_le_of_lt (lt_of_not_ge fun h ↦ hno m h hm))
    exact Nat.not_succ_le_self n (Nat.cast_le.mp (hge.trans hle))
  · rintro ⟨m, hm, hPm⟩
    exact iInf₂_le_of_le m hPm (Nat.cast_le.mpr hm)

/-- Deterministic characterization of `absorptionZeroTime Z ω ≤ n`. -/
theorem absorptionZeroTime_le_natCast_iff {Ω : Type*} (Z : ℕ → Ω → Option ℕ) (ω : Ω) (n : ℕ) :
    absorptionZeroTime Z ω ≤ (n : ℕ∞) ↔ ∃ m ≤ n, Z m ω = some 0 :=
  iInf_natCast_le_iff (fun m ↦ Z m ω = some 0) n

/-- Deterministic characterization of `absorptionGraveyardTime Z ω ≤ n`. -/
theorem absorptionGraveyardTime_le_natCast_iff {Ω : Type*} (Z : ℕ → Ω → Option ℕ) (ω : Ω)
    (n : ℕ) :
    absorptionGraveyardTime Z ω ≤ (n : ℕ∞) ↔ ∃ m ≤ n, Z m ω = none :=
  iInf_natCast_le_iff (fun m ↦ Z m ω = none) n

private lemma measurable_enat_of_forall_le {Ω : Type*} [MeasurableSpace Ω] {f : Ω → ℕ∞}
    (hf : ∀ n : ℕ, MeasurableSet {ω | f ω ≤ (n : ℕ∞)}) : Measurable f := by
  intro s _
  rw [← Set.biUnion_preimage_singleton]
  refine MeasurableSet.biUnion s.to_countable fun a _ ↦ ?_
  cases a with
  | top =>
    have heq : f ⁻¹' {⊤} = (⋃ n : ℕ, {ω | f ω ≤ (n : ℕ∞)})ᶜ := by
      ext ω; simp only [mem_preimage, mem_singleton_iff, mem_compl_iff, mem_iUnion, mem_ofPred_eq,
        not_exists]
      refine ⟨fun h n hle ↦ ENat.top_ne_natCast n (top_unique (h ▸ hle)).symm, fun hno ↦
        eq_top_iff.mpr (le_of_not_gt fun hlt ↦ ?_)⟩
      obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hlt.ne
      exact hno n hn.symm.le
    rw [heq]; exact (MeasurableSet.iUnion hf).compl
  | coe n =>
    cases n with
    | zero =>
      rw [show f ⁻¹' {((0 : ℕ) : ℕ∞)} = {ω | f ω ≤ (0 : ℕ∞)} from by ext ω; simp]
      exact hf 0
    | succ n =>
      have heq : f ⁻¹' {((n + 1 : ℕ) : ℕ∞)} =
          {ω | f ω ≤ ((n + 1 : ℕ) : ℕ∞)} \ {ω | f ω ≤ (n : ℕ∞)} := by
        ext ω; simp only [mem_preimage, mem_singleton_iff, Set.mem_sdiff]
        refine ⟨fun h ↦ by
          change f ω ≤ ↑(n + 1) ∧ ¬f ω ≤ ↑n
          rw [h]
          exact ⟨le_rfl, fun hle ↦ Nat.not_succ_le_self n (Nat.cast_le.mp hle)⟩,
          fun ⟨hle, hgt⟩ ↦ ?_⟩
        change f ω ≤ ↑(n + 1) at hle; change ¬f ω ≤ ↑n at hgt
        cases hω : f ω with
        | top => rw [hω] at hle; exact absurd (top_unique hle).symm (ENat.top_ne_natCast _)
        | coe k =>
          rw [hω, Nat.cast_le] at hle hgt
          have : k = n + 1 := by omega
          subst this; rfl
      rw [heq]; exact (hf (n + 1)).diff (hf n)

/-- Measurability of `ProbabilityTheory.absorptionZeroTime` when every coordinate `Z n` is
measurable. -/
theorem measurable_absorptionZeroTime {Ω : Type*} [MeasurableSpace Ω] {Z : ℕ → Ω → Option ℕ}
    (hZ : ∀ n, Measurable (Z n)) : Measurable (absorptionZeroTime Z) := by
  refine measurable_enat_of_forall_le fun n ↦ ?_
  rw [show {ω | absorptionZeroTime Z ω ≤ (n : ℕ∞)} = ⋃ m ≤ n, {ω | Z m ω = some 0} from by
    ext ω; simp [absorptionZeroTime_le_natCast_iff]]
  exact MeasurableSet.biUnion (Set.to_countable _) fun m _ ↦
    (hZ m) (measurableSet_singleton (some 0))

/-- Measurability of `ProbabilityTheory.absorptionGraveyardTime` when every coordinate `Z n` is
measurable. -/
theorem measurable_absorptionGraveyardTime {Ω : Type*} [MeasurableSpace Ω] {Z : ℕ → Ω → Option ℕ}
    (hZ : ∀ n, Measurable (Z n)) : Measurable (absorptionGraveyardTime Z) := by
  refine measurable_enat_of_forall_le fun n ↦ ?_
  rw [show {ω | absorptionGraveyardTime Z ω ≤ (n : ℕ∞)} = ⋃ m ≤ n, {ω | Z m ω = none} from by
    ext ω; simp [absorptionGraveyardTime_le_natCast_iff]]
  exact MeasurableSet.biUnion (Set.to_countable _) fun m _ ↦ (hZ m) Option.measurableSet_none

/-- Measurability of `ProbabilityTheory.absorptionTime` when every coordinate `Z n` is measurable.
-/
theorem measurable_absorptionTime {Ω : Type*} [MeasurableSpace Ω] {Z : ℕ → Ω → Option ℕ}
    (hZ : ∀ n, Measurable (Z n)) : Measurable (absorptionTime Z) :=
  (measurable_of_countable (f := fun p : ℕ∞ × ℕ∞ ↦ min p.1 p.2)).comp
    ((measurable_absorptionZeroTime hZ).prodMk (measurable_absorptionGraveyardTime hZ))

private lemma tendsto_one_sub_inv_nhdsLT :
    Tendsto (fun m : ℕ ↦ (1 : ℝ) - 1 / ((m : ℝ) + 2)) atTop (𝓝[<] 1) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
    (Eventually.of_forall fun m ↦ ?_)
  · simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (x := (2 : ℝ)))))
  · change 1 - 1 / ((m : ℝ) + 2) < 1
    have : (0 : ℝ) < 1 / ((m : ℝ) + 2) := by positivity
    linarith

private lemma one_sub_inv_mem_Ioo (m : ℕ) : (1 : ℝ) - 1 / ((m : ℝ) + 2) ∈ Ioo (0 : ℝ) 1 := by
  have h1 : (0 : ℝ) < 1 / ((m : ℝ) + 2) := by positivity
  have h2 : 1 / ((m : ℝ) + 2) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) m])
  exact ⟨by linarith, by linarith⟩

private lemma measureReal_lt_top_of_tendsto_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℕ∞} {g : ℕ → ℝ} {L : ℝ}
    (hae : ∀ n : ℕ, P.real {ω | f ω ≤ (n : ℕ∞)} = g n) (hlim : Tendsto g atTop (𝓝 L)) :
    P.real {ω | f ω < ⊤} = L := by
  have hunion : {ω | f ω < ⊤} = ⋃ n : ℕ, {ω | f ω ≤ (n : ℕ∞)} := by
    ext ω; simp only [mem_ofPred_eq, mem_iUnion]
    refine ⟨fun hlt ↦ ?_, fun ⟨n, hn⟩ ↦ hn.trans_lt (ENat.natCast_lt_top n)⟩
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hlt.ne; exact ⟨n, hn.symm.le⟩
  have hmono : Monotone fun n : ℕ ↦ {ω | f ω ≤ (n : ℕ∞)} := fun _ _ hmn ω hω ↦
    (mem_ofPred_eq.mp hω).trans (Nat.cast_le.mpr hmn)
  have ht_real : Tendsto (fun n : ℕ ↦ P.real {ω | f ω ≤ (n : ℕ∞)}) atTop
      (𝓝 (P.real {ω | f ω < ⊤})) := by
    rw [hunion]; exact (ENNReal.continuousAt_toReal (measure_ne_top P _)).tendsto.comp
      (tendsto_measure_iUnion_atTop hmono)
  exact tendsto_nhds_unique (by simpa only [hae] using ht_real) hlim

private lemma tendsto_lintegral_getD_eq (μs : ℕ → Measure ℕ) [∀ n, IsSubProbOffspring (μs n)]
    (n : ℕ) :
    Tendsto (fun m : ℕ ↦ ENNReal.ofReal
      ((compPGF (fun k ↦ TauCeti.Probability.pgf id (μs k)) n 1 -
          compPGF (fun k ↦ TauCeti.Probability.pgf id (μs k)) n (1 - 1 / ((m : ℝ) + 2))) /
        (1 - (1 - 1 / ((m : ℝ) + 2)))))
      atTop (𝓝 (∫⁻ x in {x : ℕ → Option ℕ | x n ≠ none}, ((x n).getD 0 : ℝ≥0∞)
        ∂(gwVaryingEnvLaw μs (some 1)))) := by
  let μR := (gwVaryingEnvLaw μs (some 1)).restrict {x : ℕ → Option ℕ | x n ≠ none}
  let u : ℕ → ℝ := fun m ↦ 1 - 1 / ((m : ℝ) + 2)
  have hu_mono : Monotone u := fun m₁ m₂ hm ↦ by
    have : 1 / ((m₂ : ℝ) + 2) ≤ 1 / ((m₁ : ℝ) + 2) :=
      one_div_le_one_div_of_le (by positivity) (by gcongr)
    dsimp only [u]; linarith
  have hu_lim : Tendsto u atTop (𝓝 (1 : ℝ)) :=
    tendsto_nhds_of_tendsto_nhdsWithin tendsto_one_sub_inv_nhdsLT
  let g : ℕ → (ℕ → Option ℕ) → ℝ≥0∞ :=
    fun m x ↦ ENNReal.ofReal (∑ j ∈ Finset.range ((x n).getD 0), (u m) ^ j)
  have hg_meas : ∀ m, AEMeasurable (g m) μR := fun m ↦
    (ENNReal.measurable_ofReal.comp ((measurable_of_countable (f := fun y : Option ℕ ↦
      ∑ j ∈ Finset.range (y.getD 0), (u m) ^ j)).comp (measurable_pi_apply n))).aemeasurable
  have hg_mono : ∀ᵐ x ∂μR, Monotone (fun m ↦ g m x) := ae_of_all _ fun x m₁ m₂ hm ↦
    ENNReal.ofReal_le_ofReal (Finset.sum_le_sum fun j _ ↦
      pow_le_pow_left₀ (one_sub_inv_mem_Ioo m₁).1.le (hu_mono hm) j)
  have hg_lim : ∀ᵐ x ∂μR, Tendsto (fun m ↦ g m x) atTop (𝓝 (((x n).getD 0 : ℝ≥0∞))) := by
    refine ae_of_all _ fun x ↦ ?_
    have hsum : Tendsto (fun m ↦ ∑ j ∈ Finset.range ((x n).getD 0), (u m) ^ j) atTop
        (𝓝 (((x n).getD 0 : ℝ))) := by
      induction (x n).getD 0 with
      | zero => simp
      | succ k ih => simpa [Finset.sum_range_succ, Nat.cast_add] using ih.add (hu_lim.pow k)
    simpa only [g, u, Function.comp_def, ENNReal.ofReal_natCast] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp hsum
  have heq_int : ∀ m : ℕ, ∫⁻ x, g m x ∂μR = ENNReal.ofReal
      ((compPGF (fun k ↦ TauCeti.Probability.pgf id (μs k)) n 1 -
        compPGF (fun k ↦ TauCeti.Probability.pgf id (μs k)) n (u m)) / (1 - u m)) := by
    intro m; have hum := one_sub_inv_mem_Ioo m
    have hsum_eq : ∀ x : ℕ → Option ℕ, ∑ j ∈ Finset.range ((x n).getD 0), (u m) ^ j =
        (1 - (u m) ^ ((x n).getD 0)) / (1 - u m) := fun x ↦ by
      rw [geom_sum_eq hum.2.ne, ← neg_div_neg_eq, neg_sub, neg_sub]
    have hpow_int : Integrable (fun x : ℕ → Option ℕ ↦ (u m) ^ ((x n).getD 0)) μR :=
      (integrable_const (1 : ℝ)).mono'
        ((measurable_getD_pow (u m)).comp (measurable_pi_apply n)).aestronglyMeasurable
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_of_nonneg (pow_nonneg hum.1.le _)]; exact pow_le_one₀ hum.1.le hum.2.le)
    have hint_sum : Integrable (fun x ↦ ∑ j ∈ Finset.range ((x n).getD 0), (u m) ^ j) μR := by
      simp_rw [hsum_eq]; exact ((integrable_const (1 : ℝ)).sub hpow_int).div_const _
    rw [← ofReal_integral_eq_lintegral_ofReal hint_sum
      (Eventually.of_forall fun x ↦ Finset.sum_nonneg fun j _ ↦ pow_nonneg hum.1.le j)]
    congr 1; simp_rw [hsum_eq, integral_div, integral_sub (integrable_const (1 : ℝ)) hpow_int]
    rw [show ∫ _ : ℕ → Option ℕ, (1 : ℝ) ∂μR =
          compPGF (fun k ↦ TauCeti.Probability.pgf id (μs k)) n 1 from by
        simpa [μR] using setIntegral_pow_gwVaryingEnvLaw μs n ⟨by norm_num, le_rfl⟩,
      setIntegral_pow_gwVaryingEnvLaw μs n ⟨by linarith [hum.1], hum.2.le⟩]
  simpa only [heq_int] using lintegral_tendsto_of_tendsto_of_monotone hg_meas hg_mono hg_lim

private lemma absorption_le_natCast_ae_of_mono {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : ℕ → Ω → Option ℕ} (a : Option ℕ)
    (hmono : ∀ m n, m ≤ n → ∀ᵐ ω ∂P, Z m ω = a → Z n ω = a) (n : ℕ) :
    ∀ᵐ ω ∂P, (⨅ (m : ℕ) (_ : Z m ω = a), (m : ℕ∞)) ≤ (n : ℕ∞) ↔ Z n ω = a := by
  have hall : ∀ᵐ ω ∂P, ∀ m ≤ n, Z m ω = a → Z n ω = a := by
    rw [ae_all_iff]; intro m
    by_cases hm : m ≤ n
    · filter_upwards [hmono m n hm] with ω hω _ using hω
    · exact ae_of_all _ fun _ h ↦ absurd h hm
  filter_upwards [hall] with ω hω
  rw [iInf_natCast_le_iff]
  exact ⟨fun ⟨m, hm, hzm⟩ ↦ hω m hm hzm, fun hn ↦ ⟨n, le_rfl, hn⟩⟩

section AbsorptionLaws

variable {μs : ℕ → Measure ℕ} [∀ n, IsSubProbOffspring (μs n)]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {Z : ℕ → Ω → Option ℕ} (hZ : HasLaw (fun ω n ↦ Z n ω) (gwVaryingEnvLaw μs (some 1)) P)

include hZ

/-- Almost-sure equivalence between `absorptionZeroTime Z ω ≤ n` and `Z n ω = some 0`. -/
theorem absorptionZeroTime_le_natCast_ae (n : ℕ) :
    ∀ᵐ ω ∂P, absorptionZeroTime Z ω ≤ (n : ℕ∞) ↔ Z n ω = some 0 :=
  absorption_le_natCast_ae_of_mono (some 0) (fun _ _ h ↦ ae_eq_some_zero_of_le hZ h) n

/-- Almost-sure equivalence between `absorptionGraveyardTime Z ω ≤ n` and `Z n ω = none`. -/
theorem absorptionGraveyardTime_le_natCast_ae (n : ℕ) :
    ∀ᵐ ω ∂P, absorptionGraveyardTime Z ω ≤ (n : ℕ∞) ↔ Z n ω = none :=
  absorption_le_natCast_ae_of_mono none (fun _ _ h ↦ ae_eq_none_of_le hZ h) n

/-- Almost-sure equivalence between `n < absorptionTime Z ω` and survival
`∃ k ≥ 1, Z n ω = some k`. -/
theorem natCast_lt_absorptionTime_ae (n : ℕ) :
    ∀ᵐ ω ∂P, (n : ℕ∞) < absorptionTime Z ω ↔ ∃ k ≥ 1, Z n ω = some k := by
  filter_upwards [absorptionZeroTime_le_natCast_ae hZ n,
    absorptionGraveyardTime_le_natCast_ae hZ n] with ω h0 hΔ
  rw [absorptionTime_def, ← not_le, min_le_iff, h0, hΔ]
  cases hz : Z n ω with | none => simp | some k => cases k <;> simp

end AbsorptionLaws

section AbsorptionLimitProbabilities

variable {μs : ℕ → Measure ℕ} [∀ n, IsSubProbOffspring (μs n)]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Z : ℕ → Ω → Option ℕ} (hZ : HasLaw (fun ω n ↦ Z n ω) (gwVaryingEnvLaw μs (some 1)) P)

include hZ

/-- Asymptotic probability of eventual absorption at `some 0`: if
`compPGF (fun k ↦ TauCeti.Probability.pgf id (μs k)) n 0 → q`, then
$P_{\mathbb{R}}(\{\tau_0 < \infty\}) = q$. -/
theorem measureReal_absorptionZeroTime_lt_top {q : ℝ}
    (hq : Tendsto (fun n ↦ compPGF (fun k ↦ TauCeti.Probability.pgf id (μs k)) n 0)
      atTop (𝓝 q)) :
    P.real {ω | absorptionZeroTime Z ω < ⊤} = q := by
  refine measureReal_lt_top_of_tendsto_le (fun n ↦ ?_) hq
  have hae : ({ω | absorptionZeroTime Z ω ≤ (n : ℕ∞)} : Set Ω) =ᵐ[P] {ω | Z n ω = some 0} := by
    filter_upwards [absorptionZeroTime_le_natCast_ae hZ n] with ω hω
    simpa [Set.mem_ofPred_eq] using hω
  rw [measureReal_congr hae, measureReal_eq_some_zero_gwVaryingEnv hZ n]

/-- Asymptotic probability of eventual absorption at the cemetery state `none`: if
`1 - compPGF (fun k ↦ TauCeti.Probability.pgf id (μs k)) n 1 → qΔ`, then
$P_{\mathbb{R}}(\{\tau_\Delta < \infty\}) = q_\Delta$. -/
theorem measureReal_absorptionGraveyardTime_lt_top {qΔ : ℝ}
    (hqΔ : Tendsto (fun n ↦ 1 - compPGF (fun k ↦ TauCeti.Probability.pgf id (μs k)) n 1)
      atTop (𝓝 qΔ)) :
    P.real {ω | absorptionGraveyardTime Z ω < ⊤} = qΔ := by
  refine measureReal_lt_top_of_tendsto_le (fun n ↦ ?_) hqΔ
  have hae : ({ω | absorptionGraveyardTime Z ω ≤ (n : ℕ∞)} : Set Ω) =ᵐ[P]
      {ω | Z n ω = none} := by
    filter_upwards [absorptionGraveyardTime_le_natCast_ae hZ n] with ω hω
    simpa [Set.mem_ofPred_eq] using hω
  rw [measureReal_congr hae, measureReal_eq_none_gwVaryingEnv hZ n]

/-- Asymptotic probability of eventual absorption into `{some 0, none}`: if
`compPGF ... n 0 → q` and `1 - compPGF ... n 1 → qΔ`, then
$P_{\mathbb{R}}(\{\tau_{\mathrm{abs}} < \infty\}) = q + q_\Delta$. -/
theorem measureReal_absorptionTime_lt_top {q qΔ : ℝ}
    (hq : Tendsto (fun n ↦ compPGF (fun k ↦ TauCeti.Probability.pgf id (μs k)) n 0)
      atTop (𝓝 q))
    (hqΔ : Tendsto (fun n ↦ 1 - compPGF (fun k ↦ TauCeti.Probability.pgf id (μs k)) n 1)
      atTop (𝓝 qΔ)) :
    P.real {ω | absorptionTime Z ω < ⊤} = q + qΔ := by
  refine measureReal_lt_top_of_tendsto_le (fun n ↦ ?_) (hq.add hqΔ)
  have hae : ({ω | absorptionTime Z ω ≤ (n : ℕ∞)} : Set Ω) =ᵐ[P]
      {ω | Z n ω = some 0 ∨ Z n ω = none} := by
    filter_upwards [absorptionZeroTime_le_natCast_ae hZ n,
      absorptionGraveyardTime_le_natCast_ae hZ n] with ω h0 hΔ
    simp only [absorptionTime_def, min_le_iff, h0, hΔ]
  have hdisj : Disjoint ({some 0} : Set (Option ℕ)) {none} := by simp
  rw [measureReal_congr hae,
    (hasLaw_eval hZ n).measureReal_eq (p := fun y ↦ y = some 0 ∨ y = none) .of_discrete,
    show {y : Option ℕ | y = some 0 ∨ y = none} = ({some 0} : Set (Option ℕ)) ∪ {none} from rfl,
    measureReal_union hdisj Option.measurableSet_none,
    show ({some 0} : Set (Option ℕ)) = {y | y = some 0} from rfl,
    ← (hasLaw_eval hZ n).measureReal_eq (p := fun y : Option ℕ ↦ y = some 0)
      (measurableSet_singleton (some 0)),
    show ({none} : Set (Option ℕ)) = {y | y = none} from rfl,
    ← (hasLaw_eval hZ n).measureReal_eq (p := fun y : Option ℕ ↦ y = none)
      Option.measurableSet_none]
  exact congrArg₂ (· + ·) (measureReal_eq_some_zero_gwVaryingEnv hZ n)
    (measureReal_eq_none_gwVaryingEnv hZ n)

end AbsorptionLimitProbabilities

section AbsorptionMeanBridges

variable {μs : ℕ → Measure ℕ} [∀ n, IsSubProbOffspring (μs n)]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {Z : ℕ → Ω → Option ℕ} (hZ : HasLaw (fun ω n ↦ Z n ω) (gwVaryingEnvLaw μs (some 1)) P)

include hZ

private lemma restrict_hasLaw_ne_none (n : ℕ) :
    HasLaw (fun ω k ↦ Z k ω)
      ((gwVaryingEnvLaw μs (some 1)).restrict {x : ℕ → Option ℕ | x n ≠ none})
      (P.restrict {ω | Z n ω ≠ none}) :=
  ⟨hZ.aemeasurable.mono_ac Measure.restrict_le_self.absolutelyContinuous, by
    rw [show {ω | Z n ω ≠ none} = (fun ω k ↦ Z k ω) ⁻¹' {x : ℕ → Option ℕ | x n ≠ none} from rfl,
      ← Measure.restrict_map_of_aemeasurable hZ.aemeasurable (measurableSet_eval n (· ≠ none)),
      hZ.map_eq]⟩

/-- Mean derivative bridge at $s = 1$: if the difference quotient
$(F_n(1) - F_n(s)) / (1 - s)$ tends to $d \in \mathbb{R}$ as $s \to 1^-$, then
$Z_n.\mathrm{getD}\; 0$ is integrable on $\{Z_n \ne \Delta\}$ and
$\int_{\{Z_n \ne \Delta\}} Z_n.\mathrm{getD}\; 0\,\mathrm{d}P = d$. -/
theorem setIntegral_getD_eq_of_tendsto_deriv (n : ℕ) {d : ℝ}
    (hd : Tendsto (fun s ↦ (compPGF (fun k ↦ TauCeti.Probability.pgf id (μs k)) n 1 -
        compPGF (fun k ↦ TauCeti.Probability.pgf id (μs k)) n s) / (1 - s)) (𝓝[<] 1) (𝓝 d)) :
    Integrable (fun ω ↦ ((Z n ω).getD 0 : ℝ)) (P.restrict {ω | Z n ω ≠ none}) ∧
      ∫ ω in {ω | Z n ω ≠ none}, ((Z n ω).getD 0 : ℝ) ∂P = d := by
  have hlint := tendsto_nhds_unique (tendsto_lintegral_getD_eq μs n)
    (ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hd.comp tendsto_one_sub_inv_nhdsLT))
  have hd_nn : 0 ≤ d := by
    refine ge_of_tendsto (hd.comp tendsto_one_sub_inv_nhdsLT) (Eventually.of_forall fun m ↦ ?_)
    have hum := one_sub_inv_mem_Ioo m; dsimp only [Function.comp_apply]
    rw [show compPGF (fun k ↦ TauCeti.Probability.pgf id (μs k)) n 1 =
        ∫ _ in {x : ℕ → Option ℕ | x n ≠ none}, (1 : ℝ) ∂(gwVaryingEnvLaw μs (some 1)) from by
        simpa using (setIntegral_pow_gwVaryingEnvLaw μs n ⟨by norm_num, le_rfl⟩).symm,
      (setIntegral_pow_gwVaryingEnvLaw μs n ⟨by linarith [hum.1], hum.2.le⟩).symm]
    refine div_nonneg (sub_nonneg.mpr (setIntegral_mono_on ?_
      (integrable_const (1 : ℝ)).integrableOn (measurableSet_eval n (· ≠ none))
      fun x _ ↦ pow_le_one₀ hum.1.le hum.2.le)) (sub_pos.mpr hum.2).le
    exact ((integrable_const (1 : ℝ)).mono'
      ((measurable_getD_pow _).comp (measurable_pi_apply n)).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by
        dsimp only [Function.comp_apply]; rw [Real.norm_of_nonneg (pow_nonneg hum.1.le _)]
        exact pow_le_one₀ hum.1.le hum.2.le)).integrableOn
  have hae_m : AEStronglyMeasurable (fun x : ℕ → Option ℕ ↦ ((x n).getD 0 : ℝ))
      ((gwVaryingEnvLaw μs (some 1)).restrict {x : ℕ → Option ℕ | x n ≠ none}) :=
    (measurable_getD_nat.comp (measurable_pi_apply n)).aestronglyMeasurable
  have hint₀ : Integrable (fun x : ℕ → Option ℕ ↦ ((x n).getD 0 : ℝ))
      ((gwVaryingEnvLaw μs (some 1)).restrict {x : ℕ → Option ℕ | x n ≠ none}) := by
    refine ⟨hae_m, ?_⟩
    rw [HasFiniteIntegral, show (fun x : ℕ → Option ℕ ↦ ‖((x n).getD 0 : ℝ)‖ₑ) =
        fun x ↦ ((x n).getD 0 : ℝ≥0∞) from by
      ext x; rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Nat.cast_nonneg _),
        ENNReal.ofReal_natCast], hlint]
    exact ENNReal.ofReal_lt_top
  refine ⟨(restrict_hasLaw_ne_none hZ n).integrable_comp hint₀, ?_⟩
  change ∫ ω, ((fun x : ℕ → Option ℕ ↦ ((x n).getD 0 : ℝ)) ∘ (fun ω k ↦ Z k ω)) ω
    ∂(P.restrict {ω | Z n ω ≠ none}) = d
  rw [(restrict_hasLaw_ne_none hZ n).integral_comp hae_m]
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ ↦ Nat.cast_nonneg _) hd_nn).mp (by
    rw [ofReal_integral_eq_lintegral_ofReal hint₀ (Eventually.of_forall fun _ ↦ Nat.cast_nonneg _)]
    simpa only [ENNReal.ofReal_natCast] using hlint)

/-- Infinite-mean criterion at $s = 1$: if $(F_n(1) - F_n(s)) / (1 - s) \to +\infty$ as
$s \to 1^-$, then $Z_n.\mathrm{getD}\; 0$ is not integrable on $\{Z_n \ne \Delta\}$ and its
extended Lebesgue integral equals $\infty$. -/
theorem not_integrable_getD_of_tendsto_top (n : ℕ)
    (htop : Tendsto (fun s ↦ (compPGF (fun k ↦ TauCeti.Probability.pgf id (μs k)) n 1 -
        compPGF (fun k ↦ TauCeti.Probability.pgf id (μs k)) n s) / (1 - s)) (𝓝[<] 1) atTop) :
    ¬ Integrable (fun ω ↦ ((Z n ω).getD 0 : ℝ)) (P.restrict {ω | Z n ω ≠ none}) ∧
      ∫⁻ ω in {ω | Z n ω ≠ none}, ((Z n ω).getD 0 : ℝ≥0∞) ∂P = ⊤ := by
  have hd_u : Tendsto (fun m : ℕ ↦ ENNReal.ofReal
      ((compPGF (fun k ↦ TauCeti.Probability.pgf id (μs k)) n 1 -
          compPGF (fun k ↦ TauCeti.Probability.pgf id (μs k)) n (1 - 1 / ((m : ℝ) + 2))) /
        (1 - (1 - 1 / ((m : ℝ) + 2))))) atTop (𝓝 ⊤) := by
    rw [ENNReal.tendsto_nhds_top_iff_nat]; intro N
    filter_upwards [(htop.comp tendsto_one_sub_inv_nhdsLT).eventually (eventually_gt_atTop (N : ℝ))]
      with m hm
    rw [← ENNReal.ofReal_natCast]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (Nat.cast_nonneg N)).mpr hm
  have hlint_P : ∫⁻ ω in {ω | Z n ω ≠ none}, ((Z n ω).getD 0 : ℝ≥0∞) ∂P = ⊤ := by
    have hm_enat : AEMeasurable (fun x : ℕ → Option ℕ ↦ ((x n).getD 0 : ℝ≥0∞))
        ((gwVaryingEnvLaw μs (some 1)).restrict {x : ℕ → Option ℕ | x n ≠ none}) :=
      (measurable_getD_enat.comp (measurable_pi_apply n)).aemeasurable
    rw [(restrict_hasLaw_ne_none hZ n).lintegral_comp hm_enat]
    exact tendsto_nhds_unique (tendsto_lintegral_getD_eq μs n) hd_u
  refine ⟨fun hint ↦ ?_, hlint_P⟩
  have hfin := hint.hasFiniteIntegral
  rw [HasFiniteIntegral, show (fun ω ↦ ‖((Z n ω).getD 0 : ℝ)‖ₑ) =
      fun ω ↦ ((Z n ω).getD 0 : ℝ≥0∞) from by
    ext ω; rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Nat.cast_nonneg _),
      ENNReal.ofReal_natCast], hlint_P] at hfin
  exact lt_irrefl (⊤ : ℝ≥0∞) hfin

end AbsorptionMeanBridges

end AbsorptionTimes

/-! ### 2. Martingale convergence and Church–Lindvall almost-sure convergence -/

section Convergence

private lemma lintegral_getD_gwDefectiveKernel_prob (μ : Measure ℕ) [hμ : HasFiniteOffspringMean μ]
    (y : Option ℕ) :
    ∫⁻ z : Option ℕ, (z.getD 0 : ℝ≥0∞) ∂gwDefectiveKernel μ y =
      ENNReal.ofReal (offspringMean μ) * (y.getD 0 : ℝ≥0∞) := by
  cases y with
  | none => rw [gwDefectiveKernel_none, lintegral_dirac]; simp
  | some k =>
    have hprob := hμ.toIsProbabilityMeasure
    have hker : gwDefectiveKernel μ (some k) = (μ.convolutionPower k).map Option.some := by
      rw [gwDefectiveKernel_some, hprob.measure_univ, one_pow, tsub_self, zero_smul, add_zero]
    rw [hker, MeasureTheory.lintegral_map measurable_getD_enat Option.measurable_some]
    simp only [Option.getD_some]
    have hint_k : Integrable (fun j : ℕ ↦ (j : ℝ)) (μ.convolutionPower k) :=
      (instHasFiniteOffspringMeanConvolutionPower μ k).integrable_natCast
    have hof : ENNReal.ofReal (∫ j : ℕ, (j : ℝ) ∂μ.convolutionPower k) =
        ∫⁻ j : ℕ, (j : ℝ≥0∞) ∂μ.convolutionPower k := by
      rw [ofReal_integral_eq_lintegral_ofReal hint_k
        (Eventually.of_forall fun _ ↦ Nat.cast_nonneg _)]
      simp only [ENNReal.ofReal_natCast]
    rw [← hof, ← offspringMean_def, offspringMean_convolutionPower, mul_comm,
      ENNReal.ofReal_mul (offspringMean_nonneg _), ENNReal.ofReal_natCast]

private lemma integrable_getD_gwVaryingEnvLaw (μs : ℕ → Measure ℕ)
    [∀ k, HasFiniteOffspringMean (μs k)] (n : ℕ) :
    Integrable (fun x : ℕ → Option ℕ ↦ ((x n).getD 0 : ℝ)) (gwVaryingEnvLaw μs (some 1)) ∧
      ∫ x : ℕ → Option ℕ, ((x n).getD 0 : ℝ) ∂(gwVaryingEnvLaw μs (some 1)) =
        ∏ k ∈ Finset.range n, offspringMean (μs k) := by
  let P₀ := gwVaryingEnvLaw μs (some 1)
  have hlint : ∀ m, ∫⁻ y : Option ℕ, (y.getD 0 : ℝ≥0∞) ∂(P₀.map (fun x ↦ x m)) =
      ENNReal.ofReal (∏ k ∈ Finset.range m, offspringMean (μs k)) := by
    intro m; induction m with
    | zero => rw [gwVaryingEnvLaw_map_zero, lintegral_dirac]; simp
    | succ m ih =>
      rw [gwVaryingEnvLaw_map_succ]
      change ∫⁻ y : Option ℕ, (y.getD 0 : ℝ≥0∞)
          ∂(Measure.bind (P₀.map (fun x ↦ x m)) (gwDefectiveKernel (μs m))) = _
      rw [Measure.lintegral_bind (gwDefectiveKernel (μs m)).measurable.aemeasurable
        measurable_getD_enat.aemeasurable]
      simp_rw [lintegral_getD_gwDefectiveKernel_prob,
        lintegral_const_mul _ measurable_getD_enat, ih,
        ← ENNReal.ofReal_mul (offspringMean_nonneg _), Finset.prod_range_succ, mul_comm]
  have hint : Integrable (fun x : ℕ → Option ℕ ↦ ((x n).getD 0 : ℝ)) P₀ := by
    refine ⟨(measurable_getD_nat.comp (measurable_pi_apply n)).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, show (fun x : ℕ → Option ℕ ↦ ‖((x n).getD 0 : ℝ)‖ₑ) =
        fun x ↦ ((x n).getD 0 : ℝ≥0∞) from by
      ext x
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Nat.cast_nonneg _), ENNReal.ofReal_natCast],
      ← MeasureTheory.lintegral_map measurable_getD_enat (measurable_pi_apply n), hlint n]
    exact ENNReal.ofReal_lt_top
  refine ⟨hint, ?_⟩
  have hof : ENNReal.ofReal (∫ x, ((x n).getD 0 : ℝ) ∂P₀) =
      ENNReal.ofReal (∏ k ∈ Finset.range n, offspringMean (μs k)) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ ↦ Nat.cast_nonneg _),
      show (fun x : ℕ → Option ℕ ↦ ENNReal.ofReal ((x n).getD 0 : ℝ)) =
        fun x ↦ ((x n).getD 0 : ℝ≥0∞) from by ext x; simp [ENNReal.ofReal_natCast],
      ← MeasureTheory.lintegral_map measurable_getD_enat (measurable_pi_apply n)]
    exact hlint n
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ ↦ Nat.cast_nonneg _)
    (Finset.prod_nonneg fun k _ ↦ offspringMean_nonneg (μs k))).mp hof

private lemma ofReal_setIntegral_frestrictLe {μs : ℕ → Measure ℕ}
    [∀ k, HasFiniteOffspringMean (μs k)] (n : ℕ) {B : Set (Π _ : Finset.Iic n, Option ℕ)}
    (hBm : MeasurableSet B) (f : (ℕ → Option ℕ) → ℝ)
    (hf : Integrable f (gwVaryingEnvLaw μs (some 1))) (hnn : ∀ x, 0 ≤ f x) :
    ENNReal.ofReal (∫ x in Preorder.frestrictLe n ⁻¹' B, f x ∂(gwVaryingEnvLaw μs (some 1))) =
      ∫⁻ x, (B.indicator 1 (Preorder.frestrictLe n x)) * ENNReal.ofReal (f x)
        ∂(gwVaryingEnvLaw μs (some 1)) := by
  rw [ofReal_integral_eq_lintegral_ofReal hf.integrableOn (Eventually.of_forall hnn),
    ← lintegral_indicator ((Preorder.measurable_frestrictLe n) hBm)]
  refine lintegral_congr fun x ↦ ?_; by_cases hx : Preorder.frestrictLe n x ∈ B <;> simp [hx]

private lemma step_setIntegral_getD (μs : ℕ → Measure ℕ) [∀ k, HasFiniteOffspringMean (μs k)]
    (n : ℕ) {B : Set (Π _ : Finset.Iic n, Option ℕ)} (hBm : MeasurableSet B) :
    ∫ x in Preorder.frestrictLe n ⁻¹' B, ((x (n + 1)).getD 0 : ℝ)
      ∂(gwVaryingEnvLaw μs (some 1)) =
      offspringMean (μs n) *
        ∫ x in Preorder.frestrictLe n ⁻¹' B, ((x n).getD 0 : ℝ)
          ∂(gwVaryingEnvLaw μs (some 1)) := by
  let P₀ := gwVaryingEnvLaw μs (some 1)
  have hof_lhs := ofReal_setIntegral_frestrictLe n hBm (fun x ↦ ((x (n + 1)).getD 0 : ℝ))
    (integrable_getD_gwVaryingEnvLaw μs (n + 1)).1 (fun _ ↦ Nat.cast_nonneg _)
  have hof_rhs := ofReal_setIntegral_frestrictLe n hBm
    (fun x ↦ offspringMean (μs n) * ((x n).getD 0 : ℝ))
    ((integrable_getD_gwVaryingEnvLaw μs n).1.const_mul _)
    (fun _ ↦ mul_nonneg (offspringMean_nonneg _) (Nat.cast_nonneg _))
  rw [integral_const_mul] at hof_rhs; simp only [ENNReal.ofReal_natCast] at hof_lhs
  conv_rhs at hof_rhs =>
    simp only [ENNReal.ofReal_mul (offspringMean_nonneg _), ENNReal.ofReal_natCast]
  have hcomp_prod := Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
    (X := fun _ ↦ Option ℕ) (μ₀ := Measure.dirac (some 1)) (κ := gwVaryingEnvKernel μs) (a := n)
  rw [← gwVaryingEnvLaw_def] at hcomp_prod
  have hfm1 : Measurable (fun p : (Π _ : Finset.Iic n, Option ℕ) × Option ℕ ↦
      B.indicator 1 p.1 * (p.2.getD 0 : ℝ≥0∞)) :=
    ((measurable_one.indicator hBm).comp measurable_fst).mul
      (measurable_getD_enat.comp measurable_snd)
  have hfm2 : Measurable (fun u : Π _ : Finset.Iic n, Option ℕ ↦ B.indicator 1 u *
      (ENNReal.ofReal (offspringMean (μs n)) * ((u ⟨n, Finset.mem_Iic.2 le_rfl⟩).getD 0 : ℝ≥0∞))) :=
    ((measurable_one.indicator hBm).comp measurable_id).mul
      (measurable_const.mul (measurable_getD_enat.comp (measurable_pi_apply _)))
  have hl := MeasureTheory.lintegral_map (μ := P₀) hfm1
    ((Preorder.measurable_frestrictLe n).prodMk (measurable_pi_apply (n + 1)))
  rw [← hcomp_prod, Measure.lintegral_compProd hfm1] at hl
  have hinner : ∀ u : Π _ : Finset.Iic n, Option ℕ,
      ∫⁻ y : Option ℕ, B.indicator 1 u * (y.getD 0 : ℝ≥0∞) ∂(gwVaryingEnvKernel μs n u) =
        B.indicator 1 u * (ENNReal.ofReal (offspringMean (μs n)) *
          ((u ⟨n, Finset.mem_Iic.2 le_rfl⟩).getD 0 : ℝ≥0∞)) := fun u ↦ by
    rw [lintegral_const_mul _ measurable_getD_enat, gwVaryingEnvKernel_apply,
      lintegral_getD_gwDefectiveKernel_prob]
  simp_rw [hinner] at hl
  have hlint_lhs := hl.symm.trans (MeasureTheory.lintegral_map (μ := P₀) hfm2
    (Preorder.measurable_frestrictLe n))
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ ↦ Nat.cast_nonneg _)
    (mul_nonneg (offspringMean_nonneg _) (integral_nonneg fun _ ↦ Nat.cast_nonneg _))).mp
    (hof_lhs.trans (hlint_lhs.trans hof_rhs.symm))

private lemma martingale_div_prod_offspringMean (μs : ℕ → Measure ℕ)
    [∀ k, HasFiniteOffspringMean (μs k)] (hpos : ∀ k, 0 < offspringMean (μs k)) :
    Martingale
      (fun n (x : ℕ → Option ℕ) ↦ ((x n).getD 0 : ℝ) / ∏ k ∈ Finset.range n, offspringMean (μs k))
      (Filtration.piLE (X := fun _ : ℕ ↦ Option ℕ)) (gwVaryingEnvLaw μs (some 1)) := by
  let denom : ℕ → ℝ := fun n ↦ ∏ k ∈ Finset.range n, offspringMean (μs k)
  have hdenom_pos : ∀ n, 0 < denom n := fun n ↦ Finset.prod_pos fun k _ ↦ hpos k
  have hadp : StronglyAdapted (Filtration.piLE (X := fun _ : ℕ ↦ Option ℕ))
      (fun n x ↦ ((x n).getD 0 : ℝ) / denom n) := fun n ↦ by
    have hxn : Measurable[(Filtration.piLE (X := fun _ : ℕ ↦ Option ℕ)) n]
        (fun x : ℕ → Option ℕ ↦ x n) := by
      rw [show (fun x : ℕ → Option ℕ ↦ x n) = (fun u : Π _ : Set.Iic n, Option ℕ ↦
          u ⟨n, Set.mem_Iic.2 le_rfl⟩) ∘ Preorder.restrictLe n from rfl]
      exact (measurable_pi_apply _).comp (comap_measurable _)
    exact ((measurable_getD_nat.comp hxn).div_const _).stronglyMeasurable
  refine martingale_of_setIntegral_eq_succ hadp
    (fun n ↦ (integrable_getD_gwVaryingEnvLaw μs n).1.div_const _) fun n s hs ↦ ?_
  rw [Filtration.piLE_eq_comap_frestrictLe] at hs; obtain ⟨B, hBm, rfl⟩ := hs
  simp only [integral_div]; rw [step_setIntegral_getD μs n hBm, Finset.prod_range_succ]
  have hmn_ne : offspringMean (μs n) ≠ 0 := (hpos n).ne'
  have hdn_ne : (∏ k ∈ Finset.range n, offspringMean (μs k)) ≠ 0 := (hdenom_pos n).ne'
  field_simp [hmn_ne, hdn_ne]

private lemma ae_tendsto_div_prod_offspringMean_canonical (μs : ℕ → Measure ℕ)
    [∀ k, HasFiniteOffspringMean (μs k)] (hpos : ∀ k, 0 < offspringMean (μs k)) :
    ∃ W₀ : (ℕ → Option ℕ) → ℝ, Measurable W₀ ∧ (∀ x, 0 ≤ W₀ x) ∧
      Integrable W₀ (gwVaryingEnvLaw μs (some 1)) ∧
      ∀ᵐ x ∂(gwVaryingEnvLaw μs (some 1)), Tendsto
        (fun n ↦ ((x n).getD 0 : ℝ) / ∏ k ∈ Finset.range n, offspringMean (μs k))
        atTop (𝓝 (W₀ x)) := by
  let P₀ := gwVaryingEnvLaw μs (some 1)
  let ℱ : Filtration ℕ MeasurableSpace.pi := Filtration.piLE (X := fun _ : ℕ ↦ Option ℕ)
  let denom : ℕ → ℝ := fun n ↦ ∏ k ∈ Finset.range n, offspringMean (μs k)
  let M : ℕ → (ℕ → Option ℕ) → ℝ := fun n x ↦ ((x n).getD 0 : ℝ) / denom n
  have hdenom_pos : ∀ n, 0 < denom n := fun n ↦ Finset.prod_pos fun k _ ↦ hpos k
  have hmart : Martingale M ℱ P₀ := martingale_div_prod_offspringMean μs hpos
  have hbdd : ∀ n, eLpNorm ((-M) n) 1 P₀ ≤ ((1 : ℝ≥0) : ℝ≥0∞) := fun n ↦ by
    rw [Pi.neg_apply, eLpNorm_neg,
      eLpNorm_one_eq_lintegral_eNorm (hmart.integrable n).aestronglyMeasurable]
    have hnn : ∀ x, 0 ≤ M n x := fun x ↦ div_nonneg (Nat.cast_nonneg _) (hdenom_pos n).le
    rw [lintegral_congr fun x ↦ Real.eNorm_eq_ofReal (hnn x),
      ← ofReal_integral_eq_lintegral_ofReal (hmart.integrable n) (Eventually.of_forall hnn),
      show ∫ x, M n x ∂P₀ = 1 from by
        dsimp only [M]
        rw [integral_div, (integrable_getD_gwVaryingEnvLaw μs n).2, div_self (hdenom_pos n).ne'],
      ENNReal.ofReal_one, ENNReal.coe_one]
  have hbdd' : ⨆ n, eLpNorm ((-M) n) 1 P₀ < ∞ := (iSup_le hbdd).trans_lt (by simp)
  have hae_neg := hmart.neg.submartingale.ae_tendsto_limitProcess hbdd'
  have hmem_neg := hmart.neg.submartingale.memLp_limitProcess hbdd'
  let W₀ : (ℕ → Option ℕ) → ℝ := fun x ↦ max 0 (-ℱ.limitProcess (-M) P₀ x)
  have hW₀_ae_eq : W₀ =ᵐ[P₀] -ℱ.limitProcess (-M) P₀ := by
    filter_upwards [hae_neg] with x hx
    have hlim_le : ℱ.limitProcess (-M) P₀ x ≤ 0 := le_of_tendsto hx (Eventually.of_forall fun n ↦ by
      simp only [Pi.neg_apply, neg_nonpos]; exact div_nonneg (Nat.cast_nonneg _) (hdenom_pos n).le)
    simp [W₀, max_eq_right (neg_nonneg.mpr hlim_le)]
  refine ⟨W₀, measurable_const.max (ℱ.stronglyMeasurable_limit_process'.measurable.neg),
    fun x ↦ le_max_left 0 _, (memLp_one_iff_integrable.mp hmem_neg).neg.congr hW₀_ae_eq.symm, ?_⟩
  filter_upwards [hae_neg, hW₀_ae_eq] with x hx hweq
  simpa only [neg_neg] using (show Tendsto (fun n ↦ -M n x) atTop (𝓝 (-W₀ x)) from by
    simpa only [Pi.neg_apply, hweq, neg_neg] using hx).neg

/-- Almost-sure martingale convergence of the normalized population size: when every offspring law
$\mu_k$ has finite positive offspring mean $m(\mu_k) > 0$,
$Z_n.\mathrm{getD}\; 0 / \prod_{k < n} m(\mu_k)$ converges almost surely to an integrable
nonnegative random variable $W$. -/
theorem ae_tendsto_div_prod_offspringMean {μs : ℕ → Measure ℕ}
    [∀ k, HasFiniteOffspringMean (μs k)] (hpos : ∀ k, 0 < offspringMean (μs k))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : ℕ → Ω → Option ℕ} (hZ : HasLaw (fun ω n ↦ Z n ω) (gwVaryingEnvLaw μs (some 1)) P) :
    ∃ W : Ω → ℝ, AEMeasurable W P ∧ (∀ ω, 0 ≤ W ω) ∧ Integrable W P ∧
      ∀ᵐ ω ∂P, Tendsto
        (fun n ↦ ((Z n ω).getD 0 : ℝ) / ∏ k ∈ Finset.range n, offspringMean (μs k))
        atTop (𝓝 (W ω)) := by
  obtain ⟨W₀, hW₀_meas, hW₀_nn, hW₀_int, hW₀_tendsto⟩ :=
    ae_tendsto_div_prod_offspringMean_canonical μs hpos
  let f : ℕ → (ℕ → Option ℕ) → ℝ :=
    fun n x ↦ ((x n).getD 0 : ℝ) / ∏ k ∈ Finset.range n, offspringMean (μs k)
  have hf_meas : ∀ n, Measurable (f n) := fun n ↦
    (measurable_getD_nat.comp (measurable_pi_apply n)).div_const _
  refine ⟨fun ω ↦ W₀ (fun n ↦ Z n ω), hW₀_meas.comp_aemeasurable hZ.aemeasurable,
    fun ω ↦ hW₀_nn _, hZ.integrable_comp hW₀_int, ?_⟩
  exact ae_iff_transfer hZ (p := fun x ↦ Tendsto (fun n ↦ f n x) atTop (𝓝 (W₀ x)))
    (measurableSet_tendsto_fun hf_meas hW₀_meas) hW₀_tendsto

private lemma measure_limsup_eq_zero_of_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {s : ℕ → Set Ω} {b : ℕ → ℝ} (hb_nn : ∀ n, 0 ≤ b n)
    (hb_sum : Summable b) (hle : ∀ n, P.real (s n) ≤ b n) :
    P (Filter.limsup s atTop) = 0 := by
  refine measure_limsup_atTop_eq_zero ?_
  have hle_enn : ∀ n, P (s n) ≤ ENNReal.ofReal (b n) := fun n ↦ by
    rw [← ENNReal.ofReal_toReal (measure_ne_top P (s n))]
    exact ENNReal.ofReal_le_ofReal (hle n)
  have htsum_le : ∑' n, P (s n) ≤ ENNReal.ofReal (∑' n, b n) :=
    (tsum_le_tsum hle_enn).trans_eq (ENNReal.ofReal_tsum_of_nonneg hb_nn hb_sum).symm
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top htsum_le

private lemma exists_ae_trichotomy_gwVaryingEnvLaw (μs : ℕ → Measure ℕ)
    [∀ n, IsSubProbOffspring (μs n)] (hsumm : Summable (fun n ↦ 1 - (μs n).real {1})) :
    ∀ᵐ x ∂(gwVaryingEnvLaw μs (some 1)),
      (∃ N : ℕ, ∀ n ≥ N, x n = x N) ∨
        ((∀ n, x n ≠ none) ∧ Tendsto (fun n ↦ (x n).getD 0) atTop atTop) := by
  let P₀ := gwVaryingEnvLaw μs (some 1); have hZ₀ : HasLaw (fun x n ↦ x n) P₀ P₀ := HasLaw.id
  have hbc : ∀ M : ℕ, ∀ᵐ x ∂P₀, ∃ N : ℕ, ∀ n ≥ N,
      ∀ k, 1 ≤ k → k ≤ M → x n = some k → x (n + 1) = x n := by
    intro M
    let B : ℕ → Set (ℕ → Option ℕ) :=
      fun n ↦ {x | (∃ k, 1 ≤ k ∧ k ≤ M ∧ x n = some k) ∧ x (n + 1) ≠ x n}
    have hnn : ∀ n, 0 ≤ (M : ℝ) * (1 - (μs n).real {1}) := fun n ↦ by
      have hp1 : (μs n).real {1} ≤ 1 := by
        rw [Measure.real, ← ENNReal.toReal_one]
        exact ENNReal.toReal_mono ENNReal.one_ne_top
          ((measure_mono (subset_univ {1})).trans IsSubProbOffspring.univ_le_one)
      exact mul_nonneg (Nat.cast_nonneg M) (sub_nonneg.mpr hp1)
    have hnot : ∀ᵐ x ∂P₀, x ∉ Filter.limsup B atTop := ae_iff.mpr (by
      simpa using measure_limsup_eq_zero_of_bound hnn (hsumm.mul_left (M : ℝ))
        (fun n ↦ measureReal_ne_of_pos_le hZ₀ n M))
    filter_upwards [hnot] with x hx
    rw [Filter.limsup_eq_iInf_iSup_of_nat] at hx
    simp only [B, Set.iSup_eq_iUnion, Set.iInf_eq_iInter, mem_iInter, mem_iUnion,
      mem_ofPred_eq, not_exists, not_forall, not_and, not_not] at hx
    obtain ⟨N, hN⟩ := hx; exact ⟨N, fun n hn k hk1 hkM hxk ↦ hN n hn ⟨k, hk1, hkM, hxk⟩⟩
  have habs_le : ∀ a : Option ℕ, (∀ m n : ℕ, m ≤ n → ∀ᵐ x ∂P₀, x m = a → x n = a) →
      ∀ᵐ x ∂P₀, ∀ m n : ℕ, m ≤ n → x m = a → x n = a := fun a ha ↦ by
    rw [ae_all_iff]; intro m; rw [ae_all_iff]; intro n
    by_cases hmn : m ≤ n
    · filter_upwards [ha m n hmn] with x hx _ using hx
    · exact ae_of_all _ fun _ h ↦ absurd h hmn
  filter_upwards [habs_le (some 0) (fun _ _ h ↦ ae_eq_some_zero_of_le hZ₀ h),
    habs_le none (fun _ _ h ↦ ae_eq_none_of_le hZ₀ h), ae_all_iff.mpr hbc] with x hx0 hxΔ hxbc
  by_cases hnone : ∃ n, x n = none
  · obtain ⟨N, hN⟩ := hnone; exact Or.inl ⟨N, fun n hn ↦ (hxΔ N n hn hN).trans hN.symm⟩
  · by_cases hzero : ∃ n, x n = some 0
    · obtain ⟨N, hN⟩ := hzero; exact Or.inl ⟨N, fun n hn ↦ (hx0 N n hn hN).trans hN.symm⟩
    · have hpos : ∀ n, ∃ k ≥ 1, x n = some k := fun n ↦ by
        cases hx : x n with
        | none => exact absurd ⟨n, hx⟩ hnone
        | some k => cases k with | zero => exact absurd ⟨n, hx⟩ hzero | succ k =>
          exact ⟨k + 1, by omega, rfl⟩
      by_cases htend : Tendsto (fun n ↦ (x n).getD 0) atTop atTop
      · exact Or.inr ⟨fun n hn ↦ hnone ⟨n, hn⟩, htend⟩
      · rw [tendsto_atTop_atTop] at htend; push Not at htend
        obtain ⟨M, hM⟩ := htend; obtain ⟨N, hN⟩ := hxbc M; obtain ⟨n₀, hn₀_ge, hn₀_lt⟩ := hM N
        obtain ⟨k₀, hk₀1, hxn₀⟩ := hpos n₀
        have hk₀M : k₀ ≤ M := by rw [hxn₀, Option.getD_some] at hn₀_lt; omega
        have hconst : ∀ m, x (n₀ + m) = some k₀ := fun m ↦ by
          induction m with
          | zero => simpa using hxn₀
          | succ m ih => rw [← add_assoc, hN (n₀ + m) (by omega) k₀ hk₀1 hk₀M ih, ih]
        refine Or.inl ⟨n₀, fun n hn ↦ ?_⟩
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn; rw [hconst m, hxn₀]

private noncomputable def limitOption (x : ℕ → Option ℕ) : Option ℕ :=
  have := Classical.propDecidable
  if h : ∃ N : ℕ, ∀ n ≥ N, x n = x N then x (Nat.find h) else none

private lemma measurable_limitOption : Measurable limitOption := by
  classical
  have hsome : ∀ k : ℕ, limitOption ⁻¹' {some k} =
      ⋃ N : ℕ, ⋂ n ≥ N, {x : ℕ → Option ℕ | x n = some k} := fun k ↦ by
    ext x; simp only [mem_preimage, mem_singleton_iff, mem_iUnion, mem_iInter, mem_ofPred_eq,
      limitOption]
    refine ⟨fun hx ↦ ?_, fun ⟨N, hN⟩ ↦ ?_⟩
    · by_cases h : ∃ N : ℕ, ∀ n ≥ N, x n = x N
      · rw [dite_eq_left h] at hx; exact ⟨Nat.find h, fun n hn ↦ (Nat.find_spec h n hn).trans hx⟩
      · rw [dite_eq_right h] at hx; cases hx
    · have h : ∃ N : ℕ, ∀ n ≥ N, x n = x N := ⟨N, fun n hn ↦ (hN n hn).trans (hN N le_rfl).symm⟩
      rw [dite_eq_left h]
      exact (Nat.find_spec h (max (Nat.find h) N) (le_max_left _ _)).symm.trans
        (hN (max (Nat.find h) N) (le_max_right _ _))
  have hsome_m : ∀ k, MeasurableSet (limitOption ⁻¹' {some k}) := fun k ↦ by
    rw [hsome k]
    exact MeasurableSet.iUnion fun N ↦ MeasurableSet.biInter (Set.to_countable _) fun n _ ↦
      measurableSet_eval n (· = some k)
  intro s _; rw [← Set.biUnion_preimage_singleton]
  refine MeasurableSet.biUnion s.to_countable fun y _ ↦ ?_
  cases y with
  | some k => exact hsome_m k
  | none =>
    rw [show limitOption ⁻¹' {none} = (⋃ k : ℕ, limitOption ⁻¹' {some k})ᶜ from by
      ext x; cases hx : limitOption x <;> simp [hx]]
    exact (MeasurableSet.iUnion hsome_m).compl

private lemma limitOption_ev_eq {x : ℕ → Option ℕ} (hx : ∃ N : ℕ, ∀ n ≥ N, x n = x N) :
    ∃ N : ℕ, ∀ n ≥ N, x n = limitOption x := by
  classical
  exact ⟨Nat.find hx, fun n hn ↦ by
    simp only [limitOption, dite_eq_left hx]; exact Nat.find_spec hx n hn⟩

private lemma tendsto_integral_unit_bound {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f : ℕ → α → ℝ} {g : α → ℝ} (hf : ∀ n, AEStronglyMeasurable (f n) μ)
    (hb : ∀ n, ∀ᵐ x ∂μ, ‖f n x‖ ≤ (1 : ℝ))
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x))) :
    Tendsto (fun n ↦ ∫ x, f n x ∂μ) atTop (𝓝 (∫ x, g x ∂μ)) :=
  tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) hf (integrable_const 1) hb hlim

private lemma norm_indicator_pow_le_one {S : Set (ℕ → Option ℕ)} {s : ℝ} (hs0 : 0 ≤ s)
    (hs1 : s ≤ 1) (f : (ℕ → Option ℕ) → Option ℕ) (x : ℕ → Option ℕ) :
    ‖S.indicator (fun y ↦ s ^ ((f y).getD 0)) x‖ ≤ (1 : ℝ) := by
  by_cases hx : x ∈ S
  · rw [indicator_of_mem hx, Real.norm_of_nonneg (pow_nonneg hs0 _)]
    exact pow_le_one₀ hs0 hs1
  · rw [indicator_of_notMem hx, norm_zero]; exact zero_le_one

private lemma eventually_indicator_eq_of_limitOption {x : ℕ → Option ℕ}
    (hx : ∃ N : ℕ, ∀ n ≥ N, x n = x N) (f : Option ℕ → ℝ) :
    ∀ᶠ n in atTop, ({y : ℕ → Option ℕ | y n ≠ none}).indicator (fun y ↦ f (y n)) x =
      ({y : ℕ → Option ℕ | limitOption y ≠ none}).indicator (fun y ↦ f (limitOption y)) x := by
  obtain ⟨N, hN⟩ := limitOption_ev_eq hx
  filter_upwards [eventually_ge_atTop N] with n hn
  simp only [indicator_apply, mem_ofPred_eq, hN n hn]

private lemma ae_tendsto_of_summable_canonical (μs : ℕ → Measure ℕ)
    [∀ n, IsSubProbOffspring (μs n)] (hsumm : Summable (fun n ↦ 1 - (μs n).real {1}))
    {F_inf : ℝ → ℝ} {L : ℝ}
    (hF : ∀ s ∈ Ico (0 : ℝ) 1, Tendsto
      (fun n ↦ compPGF (fun k ↦ TauCeti.Probability.pgf id (μs k)) n s) atTop (𝓝 (F_inf s)))
    (hF1 : Tendsto (fun n ↦ compPGF (fun k ↦ TauCeti.Probability.pgf id (μs k)) n 1)
      atTop (𝓝 L))
    (hFinf : Tendsto F_inf (𝓝[<] 1) (𝓝 L)) :
    (∀ᵐ x ∂(gwVaryingEnvLaw μs (some 1)), ∃ N, ∀ n ≥ N, x n = limitOption x) ∧
      (gwVaryingEnvLaw μs (some 1)).real {x | limitOption x = none} = 1 - L ∧
      (gwVaryingEnvLaw μs (some 1)).real {x | limitOption x ≠ none} = L ∧
      ∀ s ∈ Ico (0 : ℝ) 1,
        ∫ x in {x | limitOption x ≠ none}, s ^ ((limitOption x).getD 0)
          ∂(gwVaryingEnvLaw μs (some 1)) = F_inf s := by
  classical
  let P₀ := gwVaryingEnvLaw μs (some 1)
  have hZ₀ : HasLaw (fun x n ↦ x n) P₀ P₀ := HasLaw.id
  let A_conv : Set (ℕ → Option ℕ) := {x | ∃ N : ℕ, ∀ n ≥ N, x n = x N}
  let A_div : Set (ℕ → Option ℕ) :=
    {x | (∀ n, x n ≠ none) ∧ Tendsto (fun n ↦ (x n).getD 0) atTop atTop}
  have hA_conv_m : MeasurableSet A_conv := by
    rw [show A_conv = ⋃ N : ℕ, ⋂ n ≥ N, {x : ℕ → Option ℕ | x n = x N} from by ext x; simp [A_conv]]
    exact MeasurableSet.iUnion fun N ↦ MeasurableSet.biInter (Set.to_countable _) fun n _ ↦
      measurableSet_eq_fun (measurable_pi_apply n) (measurable_pi_apply N)
  have hA_div_m : MeasurableSet A_div := by
    have hm1 : MeasurableSet {x : ℕ → Option ℕ | ∀ n, x n ≠ none} := by
      rw [show {x : ℕ → Option ℕ | ∀ n, x n ≠ none} = ⋂ n : ℕ, {x | x n ≠ none} from by ext x; simp]
      exact MeasurableSet.iInter fun n ↦ measurableSet_eval n (· ≠ none)
    have hm2 : MeasurableSet {x : ℕ → Option ℕ | Tendsto (fun n ↦ (x n).getD 0) atTop atTop} := by
      rw [show {x : ℕ → Option ℕ | Tendsto (fun n ↦ (x n).getD 0) atTop atTop} =
          ⋂ M : ℕ, ⋃ N : ℕ, ⋂ n ≥ N, {x : ℕ → Option ℕ | M ≤ (x n).getD 0} from by
        ext x; simp only [tendsto_atTop_atTop, mem_ofPred_eq, mem_iInter, mem_iUnion]]
      exact MeasurableSet.iInter fun M ↦ MeasurableSet.iUnion fun N ↦
        MeasurableSet.biInter (Set.to_countable _) fun n _ ↦ measurableSet_eval n (M ≤ ·.getD 0)
    exact hm1.inter hm2
  have htri : ∀ᵐ x ∂P₀, x ∈ A_conv ∪ A_div := exists_ae_trichotomy_gwVaryingEnvLaw μs hsumm
  let A_alive : Set (ℕ → Option ℕ) := A_conv ∩ {x | limitOption x ≠ none}
  have hA_alive_m : MeasurableSet A_alive := hA_conv_m.inter
    (measurable_limitOption (.of_discrete : MeasurableSet {y : Option ℕ | y ≠ none}))
  have hdisj_alive : Disjoint A_alive A_div := by
    rw [Set.disjoint_left]; rintro x ⟨hconv, _⟩ ⟨_, htend⟩
    obtain ⟨N, hN⟩ := limitOption_ev_eq hconv
    obtain ⟨M, hM⟩ := tendsto_atTop_atTop.mp htend ((limitOption x).getD 0 + 1)
    have hm := hM (max M N) (le_max_left _ _); rw [hN (max M N) (le_max_right _ _)] at hm; omega
  have hL_eq : L = P₀.real A_alive + P₀.real A_div := by
    let φ : ℕ → (ℕ → Option ℕ) → ℝ := fun n x ↦ ({x : ℕ → Option ℕ | x n ≠ none}).indicator 1 x
    let φlim : (ℕ → Option ℕ) → ℝ := (A_alive ∪ A_div).indicator 1
    have hdct := tendsto_integral_unit_bound (μ := P₀) (f := φ) (g := φlim)
      (fun n ↦ ((measurable_const.indicator (measurableSet_eval n (· ≠ none))) :
        Measurable (φ n)).aestronglyMeasurable)
      (fun n ↦ Eventually.of_forall fun x ↦ by
        dsimp only [φ]; by_cases hx : x n ≠ none <;> simp [hx])
      (by
        filter_upwards [htri] with x hx
        rcases hx with hx | hx
        · have heq := eventually_indicator_eq_of_limitOption hx (fun _ ↦ (1 : ℝ))
          have hmem : x ∈ A_alive ∪ A_div ↔ limitOption x ≠ none := by
            refine ⟨fun h ↦ h.elim (fun h1 ↦ h1.2) (fun h2 h0 ↦ ?_),
              fun hne ↦ Or.inl ⟨hx, hne⟩⟩
            obtain ⟨N, hN⟩ := limitOption_ev_eq hx; exact h2.1 N ((hN N le_rfl).trans h0)
          refine tendsto_const_nhds.congr' (heq.mono fun n hn ↦ ?_)
          dsimp only [φ, φlim]
          change (A_alive ∪ A_div).indicator (fun _ ↦ (1 : ℝ)) x =
            ({y : ℕ → Option ℕ | y n ≠ none}).indicator (fun _ ↦ (1 : ℝ)) x
          rw [hn]; by_cases hne : limitOption x ≠ none
          · simp [hmem.mpr hne, hne]
          · simp [mt hmem.mp hne, hne]
        · refine tendsto_const_nhds.congr fun n ↦ ?_
          dsimp only [φ, φlim]; rw [indicator_of_mem (Or.inr hx : x ∈ A_alive ∪ A_div),
            indicator_of_mem (hx.1 n : x ∈ {x : ℕ → Option ℕ | x n ≠ none})])
    simp_rw [show ∀ n, ∫ x, φ n x ∂P₀ = compPGF (fun k ↦ TauCeti.Probability.pgf id (μs k)) n 1
      from fun n ↦ by dsimp only [φ]; rw [integral_indicator_one (measurableSet_eval n (· ≠ none))]
                      exact measureReal_ne_none_gwVaryingEnv hZ₀ n,
      show ∫ x, φlim x ∂P₀ = P₀.real A_alive + P₀.real A_div from by
        dsimp only [φlim]; rw [integral_indicator_one (hA_alive_m.union hA_div_m),
          measureReal_union hdisj_alive hA_div_m]] at hdct
    exact tendsto_nhds_unique hF1 hdct
  have hFinf_eq : ∀ s ∈ Ioo (0 : ℝ) 1,
      F_inf s = ∫ x in A_alive, s ^ ((limitOption x).getD 0) ∂P₀ := by
    intro s hs
    let ψ : ℕ → (ℕ → Option ℕ) → ℝ :=
      fun n x ↦ ({x : ℕ → Option ℕ | x n ≠ none}).indicator (fun x ↦ s ^ ((x n).getD 0)) x
    let ψlim : (ℕ → Option ℕ) → ℝ := A_alive.indicator fun x ↦ s ^ ((limitOption x).getD 0)
    have hdct := tendsto_integral_unit_bound (μ := P₀) (f := ψ) (g := ψlim)
      (fun n ↦ (((measurable_getD_pow s).comp (measurable_pi_apply n)).indicator
        (measurableSet_eval n (· ≠ none))).aestronglyMeasurable)
      (fun n ↦ Eventually.of_forall fun x ↦ norm_indicator_pow_le_one hs.1.le hs.2.le (· n) x)
      (by
        filter_upwards [htri] with x hx
        rcases hx with hx | hx
        · refine tendsto_const_nhds.congr' ((eventually_indicator_eq_of_limitOption hx
            (fun y ↦ s ^ (y.getD 0))).mono fun n hn ↦ ?_)
          dsimp only [ψ, ψlim] at hn ⊢; rw [hn]
          by_cases hne : limitOption x ≠ none <;> simp [A_alive, hx, hne]
        · dsimp only [ψlim]; rw [indicator_of_notMem (fun h ↦ hdisj_alive.notMem_of_mem_right hx h)]
          exact ((tendsto_pow_atTop_nhds_zero_of_lt_one hs.1.le hs.2).comp hx.2).congr fun n ↦ by
            dsimp only [ψ, Function.comp_apply]
            rw [indicator_of_mem (hx.1 n : x ∈ {x : ℕ → Option ℕ | x n ≠ none})])
    simp_rw [show ∀ n, ∫ x, ψ n x ∂P₀ = compPGF (fun k ↦ TauCeti.Probability.pgf id (μs k)) n s
      from fun n ↦ by dsimp only [ψ]; rw [integral_indicator (measurableSet_eval n (· ≠ none))]
                      exact setIntegral_pow_gwVaryingEnvLaw μs n ⟨by linarith [hs.1], hs.2.le⟩,
      show ∫ x, ψlim x ∂P₀ = ∫ x in A_alive, s ^ ((limitOption x).getD 0) ∂P₀ from
        integral_indicator hA_alive_m] at hdct
    exact tendsto_nhds_unique (hF s ⟨hs.1.le, hs.2⟩) hdct
  have hL_alive : P₀.real A_alive = L := by
    let u : ℕ → ℝ := fun m ↦ 1 - 1 / ((m : ℝ) + 2)
    have h2 : Tendsto (fun m ↦ ∫ x in A_alive, (u m) ^ ((limitOption x).getD 0) ∂P₀)
        atTop (𝓝 (P₀.real A_alive)) := by
      simpa [measureReal_restrict_apply hA_alive_m] using tendsto_integral_unit_bound
        (μ := P₀.restrict A_alive) (f := fun m x ↦ (u m) ^ ((limitOption x).getD 0))
        (g := fun _ ↦ (1 : ℝ))
        (fun m ↦ ((measurable_getD_pow (u m)).comp measurable_limitOption).aestronglyMeasurable)
        (fun m ↦ Eventually.of_forall fun x ↦ by
          have hum := one_sub_inv_mem_Ioo m
          rw [Real.norm_of_nonneg (pow_nonneg hum.1.le _)]; exact pow_le_one₀ hum.1.le hum.2.le)
        (Eventually.of_forall fun x ↦ by
          simpa [u] using (tendsto_nhds_of_tendsto_nhdsWithin tendsto_one_sub_inv_nhdsLT).pow
            ((limitOption x).getD 0))
    exact (tendsto_nhds_unique (hFinf.comp tendsto_one_sub_inv_nhdsLT)
      (h2.congr fun m ↦ (hFinf_eq (u m) (one_sub_inv_mem_Ioo m)).symm)).symm
  have hdiv_null : P₀ A_div = 0 := by
    have h0 : P₀.real A_div = 0 := by linarith [hL_eq, hL_alive]
    rw [Measure.real, ENNReal.toReal_eq_zero_iff] at h0
    exact h0.elim id fun htop ↦ absurd htop (measure_ne_top P₀ A_div)
  have hae_conv : ∀ᵐ x ∂P₀, x ∈ A_conv := by
    have hnot_div : ∀ᵐ x ∂P₀, x ∉ A_div := ae_iff.mpr (by simpa using hdiv_null)
    filter_upwards [htri, hnot_div] with x hx hnd; exact hx.elim id fun h ↦ absurd h hnd
  have hae_ev₀ : ∀ᵐ x ∂P₀, ∃ N, ∀ n ≥ N, x n = limitOption x :=
    hae_conv.mono fun _ hx ↦ limitOption_ev_eq hx
  have hae_alive_eq : (A_alive : Set (ℕ → Option ℕ)) =ᵐ[P₀] {x | limitOption x ≠ none} := by
    rw [Filter.eventuallyEqSet_iff]
    filter_upwards [hae_conv] with x hx; exact ⟨fun h ↦ h.2, fun h ↦ ⟨hx, h⟩⟩
  have hne_m : MeasurableSet {x : ℕ → Option ℕ | limitOption x ≠ none} :=
    measurable_limitOption (.of_discrete : MeasurableSet {y : Option ℕ | y ≠ none})
  have hne_none₀ : P₀.real {x | limitOption x ≠ none} = L := by
    rw [← measureReal_congr hae_alive_eq, hL_alive]
  have hnone₀ : P₀.real {x | limitOption x = none} = 1 - L := by
    rw [show {x : ℕ → Option ℕ | limitOption x = none} = {x : ℕ → Option ℕ | limitOption x ≠ none}ᶜ
        from by ext x; simp, probReal_compl_eq_one_sub hne_m, hne_none₀]
  refine ⟨hae_ev₀, hnone₀, hne_none₀, fun s hs ↦ ?_⟩
  rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
  · let φ : ℕ → (ℕ → Option ℕ) → ℝ :=
      fun n x ↦ ({x : ℕ → Option ℕ | x n ≠ none}).indicator (fun x ↦ (0 : ℝ) ^ ((x n).getD 0)) x
    let φlim : (ℕ → Option ℕ) → ℝ := ({x : ℕ → Option ℕ | limitOption x ≠ none}).indicator
      (fun x ↦ (0 : ℝ) ^ ((limitOption x).getD 0))
    have hdct := tendsto_integral_unit_bound (μ := P₀) (f := φ) (g := φlim)
      (fun n ↦ (((measurable_getD_pow 0).comp (measurable_pi_apply n)).indicator
        (measurableSet_eval n (· ≠ none))).aestronglyMeasurable)
      (fun n ↦ Eventually.of_forall fun x ↦ norm_indicator_pow_le_one le_rfl zero_le_one (· n) x)
      (by filter_upwards [hae_conv] with x hx
          exact tendsto_const_nhds.congr' ((eventually_indicator_eq_of_limitOption hx
            (fun y ↦ (0 : ℝ) ^ (y.getD 0))).mono fun n hn ↦ hn.symm))
    rw [show (fun n ↦ ∫ x, φ n x ∂P₀) = fun n ↦
          compPGF (fun k ↦ TauCeti.Probability.pgf id (μs k)) n 0 from funext fun n ↦ by
        dsimp only [φ]; rw [integral_indicator (measurableSet_eval n (· ≠ none))]
        exact setIntegral_pow_gwVaryingEnvLaw μs n ⟨by norm_num, zero_le_one⟩,
      show ∫ x, φlim x ∂P₀ =
        ∫ x in {x | limitOption x ≠ none}, (0 : ℝ) ^ ((limitOption x).getD 0) ∂P₀ from
        integral_indicator hne_m] at hdct
    exact tendsto_nhds_unique hdct (hF 0 ⟨le_rfl, zero_lt_one⟩)
  · rw [← Measure.restrict_congr_set hae_alive_eq, ← hFinf_eq s ⟨hs_pos, hs.2⟩]

/-- Church–Lindvall almost-sure convergence theorem: if $\sum_{n=0}^\infty (1 -
\mu_{n,\mathbb{R}}(\{1\})) < \infty$, $F_n(s) \to F_\infty(s)$ for $s \in [0, 1)$,
$F_n(1) \to L$, and $\lim_{s \to 1^-} F_\infty(s) = L$, then $Z_n(\omega)$ stabilizes eventually
almost surely to a measurable limit $Z_\infty(\omega) \in \mathrm{Option}\;\mathbb{N}$ with
$P_{\mathbb{R}}(\{Z_\infty = \Delta\}) = 1 - L$, $P_{\mathbb{R}}(\{Z_\infty \ne \Delta\}) = L$,
and $\int_{\{Z_\infty \ne \Delta\}} s^{Z_\infty.\mathrm{getD}\; 0}\,\mathrm{d}P = F_\infty(s)$
for all $s \in [0, 1)$. -/
theorem ae_tendsto_of_summable_one_sub_singleton_one {μs : ℕ → Measure ℕ}
    [∀ n, IsSubProbOffspring (μs n)] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : ℕ → Ω → Option ℕ} (hZ : HasLaw (fun ω n ↦ Z n ω) (gwVaryingEnvLaw μs (some 1)) P)
    (hsumm : Summable (fun n ↦ 1 - (μs n).real {1}))
    {F_inf : ℝ → ℝ} {L : ℝ}
    (hF : ∀ s ∈ Ico (0 : ℝ) 1, Tendsto
      (fun n ↦ compPGF (fun k ↦ TauCeti.Probability.pgf id (μs k)) n s) atTop (𝓝 (F_inf s)))
    (hF1 : Tendsto (fun n ↦ compPGF (fun k ↦ TauCeti.Probability.pgf id (μs k)) n 1)
      atTop (𝓝 L))
    (hFinf : Tendsto F_inf (𝓝[<] 1) (𝓝 L)) :
    ∃ Z_inf : Ω → Option ℕ, Measurable Z_inf ∧
      (∀ᵐ ω ∂P, ∃ N, ∀ n ≥ N, Z n ω = Z_inf ω) ∧
      P.real {ω | Z_inf ω = none} = 1 - L ∧
      P.real {ω | Z_inf ω ≠ none} = L ∧
      ∀ s ∈ Ico (0 : ℝ) 1,
        ∫ ω in {ω | Z_inf ω ≠ none}, s ^ ((Z_inf ω).getD 0) ∂P = F_inf s := by
  obtain ⟨hae_ev₀, hnone₀, hne_none₀, hint₀⟩ :=
    ae_tendsto_of_summable_canonical μs hsumm hF hF1 hFinf
  let Φ : Ω → (ℕ → Option ℕ) := fun ω n ↦ Z n ω
  let Φ' : Ω → (ℕ → Option ℕ) := hZ.aemeasurable.mk Φ
  have hΦ'_meas : Measurable Φ' := hZ.aemeasurable.measurable_mk
  have hΦ_ae : Φ =ᵐ[P] Φ' := hZ.aemeasurable.ae_eq_mk
  have hΦ'_law : HasLaw Φ' (gwVaryingEnvLaw μs (some 1)) P := hZ.congr hΦ_ae.symm
  let Z_inf : Ω → Option ℕ := limitOption ∘ Φ'
  have hne_m : MeasurableSet {x : ℕ → Option ℕ | limitOption x ≠ none} :=
    measurable_limitOption (.of_discrete : MeasurableSet {y : Option ℕ | y ≠ none})
  have hA_ev_m : MeasurableSet {x : ℕ → Option ℕ | ∃ N, ∀ n ≥ N, x n = limitOption x} := by
    rw [show {x : ℕ → Option ℕ | ∃ N, ∀ n ≥ N, x n = limitOption x} =
        ⋃ N : ℕ, ⋂ n ≥ N, {x : ℕ → Option ℕ | x n = limitOption x} from by ext x; simp]
    exact MeasurableSet.iUnion fun N ↦ MeasurableSet.biInter (Set.to_countable _) fun n _ ↦
      measurableSet_eq_fun (measurable_pi_apply n) measurable_limitOption
  refine ⟨Z_inf, measurable_limitOption.comp hΦ'_meas, ?_, ?_, ?_, ?_⟩
  · filter_upwards [ae_iff_transfer hZ hA_ev_m hae_ev₀, hΦ_ae] with ω ⟨N, hN⟩ hω
    exact ⟨N, fun n hn ↦ (hN n hn).trans (congrArg limitOption hω)⟩
  · dsimp only [Z_inf, Function.comp_apply]
    rw [hΦ'_law.measureReal_eq (p := fun x ↦ limitOption x = none)
      (measurable_limitOption Option.measurableSet_none), hnone₀]
  · dsimp only [Z_inf, Function.comp_apply]
    rw [hΦ'_law.measureReal_eq (p := fun x ↦ limitOption x ≠ none) hne_m, hne_none₀]
  · intro s hs
    have hres : HasLaw Φ' ((gwVaryingEnvLaw μs (some 1)).restrict {x | limitOption x ≠ none})
        (P.restrict {ω | Z_inf ω ≠ none}) := by
      refine ⟨hΦ'_meas.aemeasurable.mono_ac Measure.restrict_le_self.absolutelyContinuous, ?_⟩
      rw [show {ω | Z_inf ω ≠ none} = Φ' ⁻¹' {x | limitOption x ≠ none} from rfl,
        ← Measure.restrict_map_of_aemeasurable hΦ'_meas.aemeasurable hne_m, hΦ'_law.map_eq]
    rw [← hint₀ s hs]
    change ∫ ω, ((fun x : ℕ → Option ℕ ↦ s ^ ((limitOption x).getD 0)) ∘ Φ') ω
      ∂(P.restrict {ω | Z_inf ω ≠ none}) =
      ∫ x in {x | limitOption x ≠ none}, s ^ ((limitOption x).getD 0)
        ∂(gwVaryingEnvLaw μs (some 1))
    exact hres.integral_comp (f := fun x : ℕ → Option ℕ ↦ s ^ ((limitOption x).getD 0))
      ((measurable_getD_pow s).comp measurable_limitOption).aestronglyMeasurable

end Convergence

/-! ### 3. Concrete non-vacuity and separating witnesses -/

section Witnesses

/-- Strictly sub-probabilistic binary offspring measure $\frac{1}{2}\delta_0 + \frac{1}{4}\delta_2$
on $\mathbb{N}$ with total mass $3 / 4 < 1$. -/
def defectiveBinaryMeasure : Measure ℕ :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 4 : ℝ≥0∞) • Measure.dirac 2

/-- Definitional unfolding of `ProbabilityTheory.defectiveBinaryMeasure`. -/
theorem defectiveBinaryMeasure_def :
    defectiveBinaryMeasure = (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 4 : ℝ≥0∞) • Measure.dirac 2 :=
  rfl

/-- Evaluation of `ProbabilityTheory.defectiveBinaryMeasure` on a set $A \subseteq \mathbb{N}$. -/
@[simp, grind =]
theorem defectiveBinaryMeasure_apply (A : Set ℕ) :
    defectiveBinaryMeasure A =
      (1 / 2 : ℝ≥0∞) * A.indicator 1 0 + (1 / 4 : ℝ≥0∞) * A.indicator 1 2 := by
  simp [defectiveBinaryMeasure_def]

/-- `ProbabilityTheory.defectiveBinaryMeasure` is a sub-probability offspring law. -/
instance instIsSubProbOffspringDefectiveBinaryMeasure :
    IsSubProbOffspring defectiveBinaryMeasure where
  univ_le_one := by
    rw [defectiveBinaryMeasure_apply]
    simp only [indicator_univ, Pi.one_apply, mul_one]
    rw [← ENNReal.toReal_le_toReal (by norm_num) (by norm_num),
      ENNReal.toReal_add (by norm_num) (by norm_num)]
    norm_num

/-- `ProbabilityTheory.defectiveBinaryMeasure` is not a probability measure (its total mass is
$3 / 4 < 1$). -/
theorem not_isProbabilityMeasure_defectiveBinaryMeasure :
    ¬ IsProbabilityMeasure defectiveBinaryMeasure := by
  intro h
  have hu : defectiveBinaryMeasure Set.univ = 1 := h.measure_univ
  rw [defectiveBinaryMeasure_apply] at hu
  simp only [indicator_univ, Pi.one_apply, mul_one] at hu
  have hreal := congrArg ENNReal.toReal hu
  rw [ENNReal.toReal_add (by norm_num) (by norm_num),
    show ((1 / 2 : ℝ≥0∞)).toReal = 1 / 2 by norm_num,
    show ((1 / 4 : ℝ≥0∞)).toReal = 1 / 4 by norm_num] at hreal
  norm_num at hreal

/-- Probability generating function of `ProbabilityTheory.defectiveBinaryMeasure`:
$G_{\mu_{\mathrm{def}}}(s) = \frac{1}{2} + \frac{1}{4} s^2$ for all $s \in \mathbb{R}$. -/
@[simp, grind =]
theorem pgf_defectiveBinaryMeasure (s : ℝ) :
    TauCeti.Probability.pgf id defectiveBinaryMeasure s = 1 / 2 + (1 / 4) * s ^ 2 := by
  have hi0 : Integrable (fun k : ℕ ↦ s ^ (id k)) ((1 / 2 : ℝ≥0∞) • Measure.dirac 0) :=
    (integrable_dirac (by simp)).smul_measure (by norm_num)
  have hi2 : Integrable (fun k : ℕ ↦ s ^ (id k)) ((1 / 4 : ℝ≥0∞) • Measure.dirac 2) :=
    (integrable_dirac (by simp)).smul_measure (by norm_num)
  rw [TauCeti.Probability.pgf_def, defectiveBinaryMeasure_def, integral_add_measure hi0 hi2]
  simp only [integral_smul_measure, integral_dirac, id_eq, pow_zero, pow_two]
  norm_num

/-- Deterministic persistence witness under $\mu_n \equiv \delta_1$: the generating-function
composition is the identity, the path stays at `some 1` almost surely at every generation,
`absorptionTime` is almost surely $\infty$, and both the martingale limit $W = 1$ and the
Church–Lindvall limit $Z_\infty \equiv \mathrm{some}\; 1$ hold. -/
theorem ae_eq_some_one_gwVaryingEnv_dirac_one :
    let μs : ℕ → Measure ℕ := fun _ ↦ Measure.dirac 1
    let P := gwVaryingEnvLaw μs (some 1)
    let Z : ℕ → (ℕ → Option ℕ) → Option ℕ := fun n x ↦ x n
    (∀ k, HasFiniteOffspringMean (μs k) ∧ offspringMean (μs k) = 1) ∧
    (∀ n s, compPGF (fun k ↦ TauCeti.Probability.pgf id (μs k)) n s = s) ∧
    (∀ᵐ x ∂P, ∀ n, Z n x = some 1) ∧
    P.real {x | absorptionTime Z x < ⊤} = 0 ∧
    (∃ W : (ℕ → Option ℕ) → ℝ, AEMeasurable W P ∧ (∀ x, 0 ≤ W x) ∧ Integrable W P ∧
      ∀ᵐ x ∂P, Tendsto
        (fun n ↦ ((Z n x).getD 0 : ℝ) / ∏ k ∈ Finset.range n, offspringMean (μs k))
        atTop (𝓝 (W x))) ∧
    (∃ Z_inf : (ℕ → Option ℕ) → Option ℕ, Measurable Z_inf ∧
      (∀ᵐ x ∂P, ∃ N, ∀ n ≥ N, Z n x = Z_inf x) ∧
      P.real {x | Z_inf x = none} = 0 ∧
      P.real {x | Z_inf x ≠ none} = 1 ∧
      ∀ s ∈ Ico (0 : ℝ) 1, ∫ x in {x | Z_inf x ≠ none}, s ^ ((Z_inf x).getD 0) ∂P = s) := by
  intro μs P Z
  have hmean : ∀ k, HasFiniteOffspringMean (μs k) ∧ offspringMean (μs k) = 1 := fun k ↦
    ⟨inferInstance, by dsimp only [μs]; rw [offspringMean_dirac]; norm_num⟩
  have hcomp : ∀ n s, compPGF (fun k ↦ TauCeti.Probability.pgf id (μs k)) n s = s := fun n s ↦ by
    induction n generalizing s with
    | zero => simp
    | succ n ih => rw [compPGF_succ, show TauCeti.Probability.pgf id (μs n) s = s from by
        simp [μs, TauCeti.Probability.pgf_def], ih]
  have hZ : HasLaw (fun x n ↦ Z n x) (gwVaryingEnvLaw μs (some 1)) P := HasLaw.id
  have hae_all : ∀ᵐ x ∂P, ∀ n, Z n x = some 1 := by
    rw [ae_all_iff]; intro n; induction n with
    | zero =>
      rw [ae_iff, show {x : ℕ → Option ℕ | ¬ Z 0 x = some 1} =
          (fun x ↦ x 0) ⁻¹' ({some 1} : Set (Option ℕ))ᶜ from rfl,
        ← Measure.map_apply (measurable_pi_apply 0) .of_discrete, gwVaryingEnvLaw_map_zero]; simp
    | succ n ih =>
      have hstep : ∀ᵐ x ∂P, x n = some 1 → x (n + 1) = some 1 := by
        refine ae_eq_step_of_dirac μs (some 1) n ?_
        rw [gwDefectiveKernel_some]; simp [μs, Measure.map_dirac' Option.measurable_some]
      filter_upwards [ih, hstep] with x hxn hxstep using hxstep hxn
  refine ⟨hmean, hcomp, hae_all, by
    rw [measureReal_absorptionTime_lt_top hZ (by simpa only [hcomp] using tendsto_const_nhds)
      (by simpa only [hcomp, sub_self] using tendsto_const_nhds)]; norm_num,
    ae_tendsto_div_prod_offspringMean (μs := μs) (fun k ↦ by rw [(hmean k).2]; norm_num) hZ, ?_⟩
  obtain ⟨Z_inf, hZm, hae_ev, hnone, hne_none, hpgf_eq⟩ :=
    ae_tendsto_of_summable_one_sub_singleton_one hZ (by simp [μs]) (F_inf := id) (L := 1)
      (fun s _ ↦ by simpa only [hcomp, id_eq] using tendsto_const_nhds)
      (by simpa only [hcomp] using tendsto_const_nhds) (tendsto_id.mono_left nhdsWithin_le_nhds)
  exact ⟨Z_inf, hZm, hae_ev, by simpa using hnone, hne_none, hpgf_eq⟩

private lemma tendsto_defectiveBinary_iter {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun n ↦ compPGF (fun _ ↦ TauCeti.Probability.pgf id defectiveBinaryMeasure) n s)
      atTop (𝓝 (2 - Real.sqrt 2)) := by
  let f : ℝ → ℝ := fun x ↦ 1 / 2 + (1 / 4) * x ^ 2; let q : ℝ := 2 - Real.sqrt 2
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrt_gt : 1 < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hsqrt_lt : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hq_mem : q ∈ Icc (0 : ℝ) 1 := ⟨by dsimp only [q]; linarith, by dsimp only [q]; linarith⟩
  have hfq : f q = q := by dsimp only [f, q]; nlinarith [hsq2]
  have hf_mem : ∀ {x : ℝ}, x ∈ Icc (0 : ℝ) 1 → f x ∈ Icc (0 : ℝ) 1 := fun {x} hx ↦
    ⟨by dsimp only [f]; positivity, by dsimp only [f]; nlinarith [hx.1, hx.2]⟩
  have hf_contr : ∀ {x : ℝ}, x ∈ Icc (0 : ℝ) 1 → |f x - q| ≤ (1 / 2) * |x - q| := fun {x} hx ↦ by
    rw [show f x - q = ((1 / 4 : ℝ) * (x + q)) * (x - q) from by
        nth_rw 1 [← hfq]; dsimp only [f]; ring,
      abs_mul]
    have habs_le : |(1 / 4 : ℝ) * (x + q)| ≤ 1 / 2 := by
      rw [abs_of_nonneg (by dsimp only [q]; linarith [hx.1, hq_mem.1])]; linarith [hx.2, hq_mem.2]
    exact mul_le_mul_of_nonneg_right habs_le (abs_nonneg _)
  have hiter : ∀ n x, compPGF (fun _ ↦ TauCeti.Probability.pgf id defectiveBinaryMeasure) n x =
      f^[n] x := fun n x ↦ by
    induction n generalizing x with
    | zero => simp
    | succ n ih => rw [compPGF_succ, Function.iterate_succ_apply]; simp [f, ih]
  have hbound : ∀ n, |f^[n] s - q| ≤ (1 / 2 : ℝ) ^ n * |s - q| := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      have hmem_n : f^[n] s ∈ Icc (0 : ℝ) 1 := by
        clear ih; induction n with
        | zero => simpa using hs
        | succ m ihm => rw [Function.iterate_succ_apply']; exact hf_mem ihm
      rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
      exact (hf_contr hmem_n).trans (mul_le_mul_of_nonneg_left ih (by norm_num))
  have hlim0 : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n * |s - q|) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).mul_const |s - q|
  simp_rw [hiter]; rw [tendsto_iff_norm_sub_tendsto_zero]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim0
    (fun _ ↦ norm_nonneg _) (fun n ↦ by simpa [Real.norm_eq_abs] using hbound n)

/-- Defective binary witness under $\mu_n \equiv \frac{1}{2}\delta_0 + \frac{1}{4}\delta_2$:
strict sub-probability (non-probability law), non-summable $1 - \mu_{\mathbb{R}}(\{1\})$,
exact generation-$1$ masses and mean $1 / 2$ via the derivative-at-$1$ bridge, and asymptotic
absorption probabilities $\tau_0 < \infty$ with probability $2 - \sqrt{2}$, $\tau_\Delta < \infty$
with probability $\sqrt{2} - 1$, and total absorption probability $1$. -/
theorem measureReal_absorption_defectiveBinaryMeasure :
    let μs : ℕ → Measure ℕ := fun _ ↦ defectiveBinaryMeasure
    let P := gwVaryingEnvLaw μs (some 1)
    let Z : ℕ → (ℕ → Option ℕ) → Option ℕ := fun n x ↦ x n
    ¬ IsProbabilityMeasure defectiveBinaryMeasure ∧
    ¬ Summable (fun n : ℕ ↦ 1 - (μs n).real {1}) ∧
    P.real {x | Z 1 x = some 0} = 1 / 2 ∧
    P.real {x | Z 1 x = none} = 1 / 4 ∧
    P.real {x | ∃ k ≥ 1, Z 1 x = some k} = 1 / 4 ∧
    (Integrable (fun x ↦ ((Z 1 x).getD 0 : ℝ)) (P.restrict {x | Z 1 x ≠ none}) ∧
      ∫ x in {x | Z 1 x ≠ none}, ((Z 1 x).getD 0 : ℝ) ∂P = 1 / 2) ∧
    P.real {x | absorptionZeroTime Z x < ⊤} = 2 - Real.sqrt 2 ∧
    P.real {x | absorptionGraveyardTime Z x < ⊤} = Real.sqrt 2 - 1 ∧
    P.real {x | absorptionTime Z x < ⊤} = 1 := by
  intro μs P Z
  have hZ : HasLaw (fun x n ↦ Z n x) (gwVaryingEnvLaw μs (some 1)) P := HasLaw.id
  have hnot_summ : ¬ Summable (fun n : ℕ ↦ 1 - (μs n).real {1}) := by
    have h0 : defectiveBinaryMeasure.real {1} = 0 := by
      simp [Measure.real, defectiveBinaryMeasure_apply]
    simp only [μs, h0, sub_zero]
    exact fun h ↦ one_ne_zero
      (tendsto_nhds_unique (tendsto_const_nhds (x := (1 : ℝ))) h.tendsto_atTop_zero)
  have hcomp1 : ∀ s : ℝ, compPGF (fun k ↦ TauCeti.Probability.pgf id (μs k)) 1 s =
      1 / 2 + (1 / 4) * s ^ 2 := fun s ↦ by simp [μs]
  have hderiv1 : Tendsto (fun s ↦
      (compPGF (fun k ↦ TauCeti.Probability.pgf id (μs k)) 1 1 -
        compPGF (fun k ↦ TauCeti.Probability.pgf id (μs k)) 1 s) / (1 - s))
      (𝓝[<] 1) (𝓝 (1 / 2 : ℝ)) := by
    have heq : (fun s : ℝ ↦ (compPGF (fun k ↦ TauCeti.Probability.pgf id (μs k)) 1 1 -
        compPGF (fun k ↦ TauCeti.Probability.pgf id (μs k)) 1 s) / (1 - s))
        =ᶠ[𝓝[<] 1] fun s ↦ (1 + s) / 4 := by
      filter_upwards [self_mem_nhdsWithin] with s hs
      rw [hcomp1 1, hcomp1 s]; field_simp [sub_ne_zero.mpr (ne_of_gt hs)]; ring
    have hlim : Tendsto (fun s : ℝ ↦ (1 + s) / 4) (𝓝[<] 1) (𝓝 ((1 + 1) / 4)) :=
      (tendsto_const_nhds.add (tendsto_id'.2 nhdsWithin_le_nhds)).div_const 4
    norm_num at hlim; exact hlim.congr' heq.symm.eventually
  have hq0 := tendsto_defectiveBinary_iter (s := 0) ⟨le_rfl, zero_le_one⟩
  have hq1 : Tendsto (fun n ↦ 1 - compPGF (fun k ↦ TauCeti.Probability.pgf id (μs k)) n 1)
      atTop (𝓝 (Real.sqrt 2 - 1)) := by
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_defectiveBinary_iter (s := 1) ⟨zero_le_one, le_rfl⟩)
    convert h1 using 2; ring
  refine ⟨not_isProbabilityMeasure_defectiveBinaryMeasure, hnot_summ,
    by rw [measureReal_eq_some_zero_gwVaryingEnv hZ 1, hcomp1]; norm_num,
    by rw [measureReal_eq_none_gwVaryingEnv hZ 1, hcomp1]; norm_num,
    by rw [measureReal_pos_gwVaryingEnv hZ 1, hcomp1, hcomp1]; norm_num,
    setIntegral_getD_eq_of_tendsto_deriv hZ 1 hderiv1,
    measureReal_absorptionZeroTime_lt_top hZ hq0,
    measureReal_absorptionGraveyardTime_lt_top hZ hq1, ?_⟩
  rw [measureReal_absorptionTime_lt_top hZ hq0 hq1]; ring

end Witnesses

end ProbabilityTheory
