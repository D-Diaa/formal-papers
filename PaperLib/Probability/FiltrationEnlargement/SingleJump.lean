module

public import PaperLib.Probability.FiltrationEnlargement.DefaultTime
public import PaperLib.Probability.Martingale.Representation
public import PaperLib.Probability.StochasticProcess.PredictableStopping
public import Mathlib.MeasureTheory.Measure.Stieltjes
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.ProductMeasure

import PaperLib.Probability.Martingale.DoobMeyer.DoleansDade
import PaperLib.Probability.Martingale.Semimartingale.PredictableVanishing

/-!
# Single-Jump Default Filtrations, Volterra Survival Uniqueness, and Jacod Law Uniqueness

Predictable structure and martingale-problem uniqueness for `defaultFiltration hτ`: pre-default
constancy and Dellacherie IV-107, strict-simplex factorial bound and Stieltjes–Volterra survival
uniqueness, Jacod law uniqueness, compensator/EMM uniqueness, and Cantor vs. constant witnesses.

## Main declarations

* `measurableSet_defaultFiltration_inter_gt`, `isInitialSigmaTrivial_defaultFiltration_zero`,
  `defaultFiltration_eq_generateFrom_le`,
  `exists_deterministic_set_eq_on_Ioc_le_of_predictable_defaultFiltration`,
  `exists_deterministic_fun_eq_on_Ioc_le_of_isPredictable_defaultFiltration`,
  `exists_const_of_isPredictableStoppingTime_defaultFiltration`,
  `exists_ae_eq_const_of_isPredictableStoppingTime_defaultTime`.
* `pi_strictMono_Ioc_mul_factorial_le`, `eq_of_stieltjes_volterra_survival`,
  `truncatedStieltjes`, `isFiniteMeasure_truncatedStieltjes`,
  `measure_eq_on_defaultFiltration_of_compensator_eq`.
* `ae_eq_compensator_of_martingale_compensatedDefault`,
  `measure_eq_on_defaultFiltration_of_mem_equivMartingaleMeasures`.
* `cantorCoinMeasure`, `cantorMap`, `cantorMap_le_one`, `injective_cantorMap`,
  `measurable_cantorMap`, `noAtoms_map_cantorMap`, `mutuallySingular_map_cantorMap_volume`,
  `not_absolutelyContinuous_map_cantorMap_volume`, `not_isPredictableStoppingTime_cantorMap`,
  `isPredictableStoppingTime_const_one_defaultFiltration`,
  `compensatedDefaultProcess_const_one_eq_zero`.
-/

@[expose] public section

noncomputable section

open Filter MeasurableSpace ProbabilityTheory Set TopologicalSpace
open scoped NNReal ENNReal Topology

namespace MeasureTheory

open PaperLib.Probability PaperLib.ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-! ### 1. Pre-default constancy of `defaultFiltration` and predictable processes -/

/-- Every event `E` measurable at time `s` in `defaultFiltration hτ` is trivial on the pre-default
set `{ω | s < τ ω}`: either `E ∩ {ω | s < τ ω} = ∅` or `{ω | s < τ ω} ⊆ E`. -/
theorem measurableSet_defaultFiltration_inter_gt {τ : Ω → ℝ≥0} (hτ : Measurable τ) (s : ℝ≥0)
    {E : Set Ω} (hE : MeasurableSet[defaultFiltration hτ s] E) :
    E ∩ {ω | s < τ ω} = ∅ ∨ {ω | s < τ ω} ⊆ E := by
  let A : Set Ω := {ω | s < τ ω}
  let m : MeasurableSpace Ω :=
    { MeasurableSet' := fun S ↦ S ∩ A = ∅ ∨ A ⊆ S
      measurableSet_empty := Or.inl (empty_inter A)
      measurableSet_compl := fun _ hS ↦ hS.elim
        (fun h ↦ Or.inr fun ω hω hωS ↦ (Set.eq_empty_iff_forall_notMem.mp h) ω ⟨hωS, hω⟩)
        (fun h ↦ Or.inl (Set.eq_empty_iff_forall_notMem.mpr fun ω ⟨hωS, hωA⟩ ↦ hωS (h hωA)))
      measurableSet_iUnion := fun f hf ↦ by
        by_cases hex : ∃ n, A ⊆ f n
        · obtain ⟨n, hn⟩ := hex; exact Or.inr (hn.trans (subset_iUnion f n))
        · push Not at hex
          exact Or.inl (by rw [iUnion_inter]; exact iUnion_eq_empty.mpr fun n ↦
            (hf n).resolve_right (hex n)) }
  exact (show defaultFiltration hτ s ≤ m from by
    rw [defaultFiltration_apply]; refine iSup₂_le fun u hus _ ⟨B, _, hEq⟩ ↦ ?_; subst hEq
    by_cases h0 : (0 : ℝ) ∈ B
    · exact Or.inr fun ω hω ↦ by
        change defaultIndicator τ u ω ∈ B; rwa [defaultIndicator_of_lt (lt_of_le_of_lt hus hω)]
    · exact Or.inl (Set.eq_empty_iff_forall_notMem.mpr fun ω ⟨hmem, hω⟩ ↦ by
        change defaultIndicator τ u ω ∈ B at hmem
        rw [defaultIndicator_of_lt (lt_of_le_of_lt hus hω)] at hmem; exact h0 hmem)) E hE

/-- If `P {ω | τ ω = 0} = 0`, then the initial σ-algebra `defaultFiltration hτ 0` is `P`-trivial. -/
theorem isInitialSigmaTrivial_defaultFiltration_zero {τ : Ω → ℝ≥0} (hτ : Measurable τ)
    {P : Measure Ω} (hτ0 : P {ω | τ ω = 0} = 0) :
    IsInitialSigmaTrivial (defaultFiltration hτ 0) P := fun E hE ↦
  (measurableSet_defaultFiltration_inter_gt hτ 0 hE).elim
    (fun hdisj ↦ Or.inl (measure_mono_null (fun ω hω ↦ by
      by_contra hne; exact Set.eq_empty_iff_forall_notMem.mp hdisj ω
        ⟨hω, (pos_iff_ne_zero (a := τ ω)).mpr hne⟩) hτ0))
    (fun hsub ↦ Or.inr (measure_mono_null (fun ω hω ↦ by
      by_contra hne; exact hω (hsub ((pos_iff_ne_zero (a := τ ω)).mpr hne))) hτ0))

/-- Every `(defaultFiltration hτ).predictable`-measurable set `S` coincides on
`{(t, ω) | 0 < t ∧ t ≤ τ ω}` with a deterministic Borel set `D : Set ℝ≥0`. -/
theorem exists_deterministic_set_eq_on_Ioc_le_of_predictable_defaultFiltration
    {τ : Ω → ℝ≥0} (hτ : Measurable τ) {S : Set (ℝ≥0 × Ω)}
    (hS : MeasurableSet[(defaultFiltration hτ).predictable] S) :
    ∃ D : Set ℝ≥0, MeasurableSet D ∧
      ∀ (t : ℝ≥0) (ω : Ω), 0 < t → t ≤ τ ω → ((t, ω) ∈ S ↔ t ∈ D) := by
  let m : MeasurableSpace (ℝ≥0 × Ω) :=
    { MeasurableSet' := fun U ↦ ∃ D : Set ℝ≥0, MeasurableSet D ∧
        ∀ (t : ℝ≥0) (ω : Ω), 0 < t → t ≤ τ ω → ((t, ω) ∈ U ↔ t ∈ D)
      measurableSet_empty := ⟨∅, MeasurableSet.empty, fun _ _ _ _ ↦ Iff.rfl⟩
      measurableSet_compl := fun _ ⟨D, hD, hiff⟩ ↦
        ⟨Dᶜ, hD.compl, fun t ω ht hle ↦ not_congr (hiff t ω ht hle)⟩
      measurableSet_iUnion := fun _ hf ↦ by
        choose D hD hiff using hf
        exact ⟨⋃ n, D n, MeasurableSet.iUnion hD, fun t ω ht hle ↦ by
          simpa only [mem_iUnion] using exists_congr fun n ↦ hiff n t ω ht hle⟩ }
  exact (show (defaultFiltration hτ).predictable ≤ m from
    measurableSpace_le_predictable_of_measurableSet
      (fun _ _ ↦ ⟨∅, MeasurableSet.empty, fun _ _ ht _ ↦ by simp [ne_of_gt ht]⟩)
      (fun s _ hA ↦ (measurableSet_defaultFiltration_inter_gt hτ s hA).elim
        (fun hdisj ↦ ⟨∅, MeasurableSet.empty, fun t ω _ hle ↦ by
          simp only [mem_prod, mem_Ioi, mem_empty_iff_false, iff_false, not_and]
          exact fun hst hωA ↦ Set.eq_empty_iff_forall_notMem.mp hdisj ω
            ⟨hωA, lt_of_lt_of_le hst hle⟩⟩)
        (fun hsub ↦ ⟨Ioi s, measurableSet_Ioi, fun t ω _ hle ↦ by
          simp only [mem_prod, mem_Ioi, and_iff_left_iff_imp]
          exact fun hst ↦ hsub (lt_of_lt_of_le hst hle)⟩))) S hS

private lemma iInf_rat_lt_eq_coe (x : ℝ) :
    (⨅ q : ℚ, if x < (q : ℝ) then ((q : ℝ) : EReal) else ⊤) = (x : EReal) := by
  refine le_antisymm ?_ (le_iInf fun q ↦ by
    split_ifs with hq; exacts [EReal.coe_le_coe_iff.mpr hq.le, le_top])
  by_contra! hlt; let f : ℚ → EReal := fun q ↦ if x < (q : ℝ) then ((q : ℝ) : EReal) else ⊤
  cases hv : ⨅ q : ℚ, f q with
  | bot => exact not_lt_bot (hv ▸ hlt)
  | top =>
    obtain ⟨q, hxq⟩ := exists_rat_gt x
    exact not_lt_of_ge (hv ▸ (iInf_le f q).trans_eq (by simp [f, hxq])) (EReal.coe_lt_top (q : ℝ))
  | coe r =>
    obtain ⟨q, hxq, hqr⟩ := exists_rat_btwn (EReal.coe_lt_coe_iff.mp (hv ▸ hlt))
    exact not_lt_of_ge (hv ▸ (iInf_le f q).trans_eq (by simp [f, hxq]))
      (EReal.coe_lt_coe_iff.mpr hqr)

/-- Every `(defaultFiltration hτ)`-predictable real process `Y` coincides on
`{(t, ω) | 0 < t ∧ t ≤ τ ω}` with a deterministic Borel-measurable function `y : ℝ≥0 → ℝ`. -/
theorem exists_deterministic_fun_eq_on_Ioc_le_of_isPredictable_defaultFiltration
    {τ : Ω → ℝ≥0} (hτ : Measurable τ) {Y : ℝ≥0 → Ω → ℝ}
    (hY : (defaultFiltration hτ).IsPredictable Y) :
    ∃ y : ℝ≥0 → ℝ, Measurable y ∧
      ∀ (t : ℝ≥0) (ω : Ω), 0 < t → t ≤ τ ω → Y t ω = y t := by
  classical
  choose D hD hiff using fun q : ℚ ↦ by
    simpa only [mem_preimage, Function.uncurry_apply_pair, mem_Iio] using
      exists_deterministic_set_eq_on_Ioc_le_of_predictable_defaultFiltration hτ
        (hY (measurableSet_Iio (a := (q : ℝ))))
  let yExt : ℝ≥0 → EReal := fun t ↦ ⨅ q : ℚ, if t ∈ D q then ((q : ℝ) : EReal) else ⊤
  refine ⟨fun t ↦ (yExt t).toReal,
    (Measurable.iInf fun q ↦ Measurable.ite (hD q) measurable_const measurable_const).ereal_toReal,
    fun t ω ht hle ↦ ?_⟩
  dsimp only; rw [show yExt t = ((Y t ω : ℝ) : EReal) from by
    dsimp only [yExt]
    rw [show (fun q : ℚ ↦ if t ∈ D q then ((q : ℝ) : EReal) else ⊤) =
        fun q : ℚ ↦ if Y t ω < (q : ℝ) then ((q : ℝ) : EReal) else ⊤ from
      funext fun q ↦ by simp only [hiff q t ω ht hle], iInf_rat_lt_eq_coe], EReal.toReal_coe]

/-- **Dellacherie IV-107 constancy for predictable stopping times on `defaultFiltration hτ`**:
every `(defaultFiltration hτ)`-predictable stopping time `σ` is constant on
`{ω | 0 < τ ω ∧ σ ω ≤ τ ω}`. -/
theorem exists_const_of_isPredictableStoppingTime_defaultFiltration
    {τ : Ω → ℝ≥0} (hτ : Measurable τ) {σ : Ω → WithTop ℝ≥0}
    (hσ : IsPredictableStoppingTime (defaultFiltration hτ) σ) :
    ∃ c : WithTop ℝ≥0, ∀ ω, 0 < τ ω → σ ω ≤ (τ ω : WithTop ℝ≥0) → σ ω = c := by
  obtain ⟨D, _, hD⟩ := exists_deterministic_set_eq_on_Ioc_le_of_predictable_defaultFiltration hτ hσ
  let c : WithTop ℝ≥0 := sInf ((fun t : ℝ≥0 ↦ (t : WithTop ℝ≥0)) '' (D ∩ Ioi 0))
  refine ⟨c, fun ω hpos hle ↦ ?_⟩
  cases hσω : σ ω with
  | top => exact absurd (hσω ▸ hle) (not_le_of_gt (WithTop.coe_lt_top (τ ω)))
  | coe s =>
    have hsτ : s ≤ τ ω := WithTop.coe_le_coe.mp (hσω ▸ hle)
    refine le_antisymm (le_sInf fun _ ⟨t, ⟨htD, ht0⟩, hEq⟩ ↦ hEq ▸ by
      by_cases htτ : t ≤ τ ω
      · simpa only [mem_stochasticIntervalIci, hσω] using (hD t ω ht0 htτ).mpr htD
      · exact WithTop.coe_le_coe.mpr (hsτ.trans (le_of_not_ge htτ))) ?_
    by_cases hs0 : 0 < s
    · exact sInf_le ⟨s, ⟨(hD s ω hs0 hsτ).mp (by rw [mem_stochasticIntervalIci, hσω]), hs0⟩, rfl⟩
    · have hs_eq : s = 0 := nonpos_iff_eq_zero.mp (le_of_not_gt hs0); subst hs_eq
      have hcle (t : ℝ≥0) (ht0 : 0 < t) (htτ : t ≤ τ ω) : c ≤ (t : WithTop ℝ≥0) := sInf_le ⟨t,
        ⟨(hD t ω ht0 htτ).mp
          (by rw [mem_stochasticIntervalIci, hσω]; exact WithTop.coe_le_coe.mpr zero_le), ht0⟩, rfl⟩
      by_contra! hcpos
      cases hc : c with
      | top => exact absurd (hc ▸ hcle (τ ω) hpos le_rfl) (not_le_of_gt (WithTop.coe_lt_top (τ ω)))
      | coe r =>
        have hrpos : 0 < r := WithTop.coe_lt_coe.mp (hc ▸ hcpos)
        exact not_lt_of_ge (WithTop.coe_le_coe.mp (hc ▸
          hcle (min (r / 2) (τ ω)) (lt_min (half_pos hrpos) hpos) (min_le_right _ _)))
          ((min_le_left _ _).trans_lt (NNReal.half_lt_self hrpos.ne'))

/-- If `P {ω | τ ω = 0} = 0` and `τ` itself is a predictable stopping time for its own natural
filtration `defaultFiltration hτ`, then `τ` is `P`-almost surely constant. -/
theorem exists_ae_eq_const_of_isPredictableStoppingTime_defaultTime
    {τ : Ω → ℝ≥0} (hτ : Measurable τ) {P : Measure Ω} (hτ0 : P {ω | τ ω = 0} = 0)
    (hpred : IsPredictableStoppingTime (defaultFiltration hτ) (fun ω ↦ (τ ω : WithTop ℝ≥0))) :
    ∃ c : ℝ≥0, ∀ᵐ ω ∂P, τ ω = c := by
  obtain ⟨c', hc'⟩ := exists_const_of_isPredictableStoppingTime_defaultFiltration hτ hpred
  by_cases hex : ∃ ω₀, 0 < τ ω₀
  · obtain ⟨ω₀, hω₀⟩ := hex
    exact ⟨τ ω₀, (ae_iff.mpr (by simpa only [not_not] using hτ0)).mono fun ω hω ↦
      WithTop.coe_injective ((hc' ω (pos_iff_ne_zero.mpr hω) le_rfl).trans
        (hc' ω₀ hω₀ le_rfl).symm)⟩
  · push Not at hex; exact ⟨0, .of_forall fun ω ↦ nonpos_iff_eq_zero.mp (hex ω)⟩

/-! ### 2. Strict-simplex product-measure bound and Stieltjes–Volterra survival uniqueness -/

private lemma strictMono_perm_eq_one {n : ℕ} {σ : Equiv.Perm (Fin n)} (hσ : StrictMono σ) :
    σ = 1 := by
  have hge (f : Fin n → Fin n) (hf : StrictMono f) : ∀ i : Fin n, i ≤ f i := fun ⟨k, hk⟩ ↦ by
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (Nat.lt_of_succ_lt hk))
        (hf (Nat.lt_succ_self k)))
  have hsymm : StrictMono σ.symm := fun _ _ hij ↦ by
    by_contra! hle; exact not_lt_of_ge (hσ.monotone hle) (by simpa using hij)
  exact Equiv.ext fun i ↦ le_antisymm (by simpa using hge σ.symm hsymm (σ i)) (hge σ hσ i)

private lemma measurableSet_strictMono_Ioc (n : ℕ) (a b : ℝ) :
    MeasurableSet {x : Fin n → ℝ | (∀ i, x i ∈ Ioc a b) ∧ StrictMono x} := by
  rw [show {x : Fin n → ℝ | (∀ i, x i ∈ Ioc a b) ∧ StrictMono x} =
      (Set.univ.pi fun _ : Fin n ↦ Ioc a b) ∩
        ⋂ (i : Fin n) (j : Fin n) (_ : i < j), {x : Fin n → ℝ | x i < x j} by
    ext x; simp only [mem_ofPred_eq, mem_inter_iff, mem_univ_pi, mem_iInter, StrictMono]]
  exact (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc).inter (MeasurableSet.iInter fun i ↦
    MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j))

/-- **Strict-simplex product-measure factorial bound**: for any σ-finite Borel measure `μ` on `ℝ`,
`n : ℕ`, and `a b : ℝ`, the `n`-fold product measure of the strict simplex in `(a, b]^n` multiplied
by `n!` is bounded by `μ (Ioc a b) ^ n`. -/
theorem pi_strictMono_Ioc_mul_factorial_le (μ : Measure ℝ) [SigmaFinite μ] (n : ℕ) (a b : ℝ) :
    (Measure.pi fun _ : Fin n ↦ μ)
        {x : Fin n → ℝ | (∀ i, x i ∈ Ioc a b) ∧ StrictMono x} * (Nat.factorial n : ℝ≥0∞) ≤
      μ (Ioc a b) ^ n := by
  let S₀ : Set (Fin n → ℝ) := {x | (∀ i, x i ∈ Ioc a b) ∧ StrictMono x}
  let S (σ : Equiv.Perm (Fin n)) : Set (Fin n → ℝ) :=
    {x | (∀ i, x i ∈ Ioc a b) ∧ StrictMono (x ∘ σ)}
  have hS₀_meas : MeasurableSet S₀ := measurableSet_strictMono_Ioc n a b
  have hS_pre (σ : Equiv.Perm (Fin n)) :
      S σ = (MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ ℝ) σ.symm) ⁻¹' S₀ := by
    ext x
    have hfun : (MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ ℝ) σ.symm) x = x ∘ σ :=
      funext fun i ↦ by simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
    simp only [S, S₀, mem_preimage, mem_ofPred_eq, hfun]
    exact and_congr ⟨fun h i ↦ h (σ i), fun h i ↦ by simpa using h (σ.symm i)⟩ Iff.rfl
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Equiv.Perm (Fin n)))) S := by
    intro σ₁ _ σ₂ _ hne; refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ hne ?_
    have hone : σ₁.symm * σ₂ = 1 := strictMono_perm_eq_one fun _ _ hij ↦ hx₁.2.lt_iff_lt.mp <| by
      simpa only [Function.comp_apply, Equiv.Perm.coe_mul, Equiv.apply_symm_apply] using hx₂.2 hij
    exact Equiv.ext fun i ↦ by
      simpa only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.apply_symm_apply,
        Equiv.Perm.one_apply] using (congrArg (fun τ : Equiv.Perm (Fin n) ↦ σ₁ (τ i)) hone).symm
  calc (Measure.pi fun _ : Fin n ↦ μ) S₀ * (Nat.factorial n : ℝ≥0∞)
      = ∑ σ : Equiv.Perm (Fin n), (Measure.pi fun _ : Fin n ↦ μ) (S σ) := by
        rw [show (Measure.pi fun _ : Fin n ↦ μ) S₀ * (Nat.factorial n : ℝ≥0∞) =
            ∑ _σ : Equiv.Perm (Fin n), (Measure.pi fun _ : Fin n ↦ μ) S₀ by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
            mul_comm]]
        exact Finset.sum_congr rfl fun σ _ ↦ (hS_pre σ ▸
          (measurePreserving_piCongrLeft (fun _ : Fin n ↦ μ) σ.symm).measure_preimage
            hS₀_meas.nullMeasurableSet).symm
    _ = (Measure.pi fun _ : Fin n ↦ μ) (⋃ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))), S σ) :=
        (measure_biUnion_finset hdisj fun σ _ ↦ hS_pre σ ▸
          (MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ ℝ) σ.symm).measurable hS₀_meas).symm
    _ ≤ (Measure.pi fun _ : Fin n ↦ μ) (Set.univ.pi fun _ : Fin n ↦ Ioc a b) :=
        measure_mono (iUnion₂_subset fun _ _ _ hx i _ ↦ hx.1 i)
    _ = μ (Ioc a b) ^ n := by
        rw [Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private def strictSimplexIoc (μ : Measure ℝ) (n : ℕ) (t : ℝ) : ℝ≥0∞ :=
  (Measure.pi fun _ : Fin n ↦ μ) {x : Fin n → ℝ | (∀ i, x i ∈ Ioc 0 t) ∧ StrictMono x}

private def strictSimplexIoo (μ : Measure ℝ) (n : ℕ) (t : ℝ) : ℝ≥0∞ :=
  (Measure.pi fun _ : Fin n ↦ μ) {x : Fin n → ℝ | (∀ i, x i ∈ Ioo 0 t) ∧ StrictMono x}

private lemma strictSimplexIoo_le_pow (μ : Measure ℝ) [SigmaFinite μ] (n : ℕ) {u T : ℝ}
    (huT : u ≤ T) : strictSimplexIoo μ n u ≤ μ (Ioc 0 T) ^ n :=
  (measure_mono (s := {x : Fin n → ℝ | (∀ i, x i ∈ Ioo 0 u) ∧ StrictMono x})
    (t := Set.univ.pi fun _ : Fin n ↦ Ioc 0 T) fun _ ⟨hx, _⟩ i _ ↦
      ⟨(hx i).1, (hx i).2.le.trans huT⟩).trans_eq <| by
        rw [Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private lemma strictSimplexIoc_succ (μ : Measure ℝ) [SigmaFinite μ] (n : ℕ) (t : ℝ) :
    strictSimplexIoc μ (n + 1) t = ∫⁻ u in Ioc 0 t, strictSimplexIoo μ n u ∂μ := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) (Fin.last n)
  let S : Set (Fin (n + 1) → ℝ) := {x | (∀ i, x i ∈ Ioc 0 t) ∧ StrictMono x}
  let P : Set (ℝ × (Fin n → ℝ)) :=
    {p | p.1 ∈ Ioc 0 t ∧ (∀ i : Fin n, p.2 i ∈ Ioo 0 p.1) ∧ StrictMono p.2}
  have hpre : e ⁻¹' P = S := by
    ext x
    have he : e x = (x (Fin.last n), fun j : Fin n ↦ x j.castSucc) := Prod.ext rfl (funext fun j ↦
      by change x ((Fin.last n).succAbove j) = x j.castSucc; rw [Fin.succAbove_last])
    simp only [mem_preimage, P, S, mem_ofPred_eq, he]
    refine ⟨fun ⟨hlast, hlt, hmono⟩ ↦
      ⟨fun i ↦ Fin.lastCases hlast (fun j ↦ ⟨(hlt j).1, (hlt j).2.le.trans hlast.2⟩) i,
       fun i j ↦ Fin.lastCases
        (Fin.lastCases (fun h ↦ absurd h (lt_irrefl _)) (fun i' _ ↦ (hlt i').2) i)
        (fun j' ↦ Fin.lastCases (fun h ↦ absurd h (not_lt_of_ge (Fin.le_last _)))
          (fun i' h' ↦ hmono (Fin.castSucc_lt_castSucc_iff.mp h')) i) j⟩,
      fun ⟨hx, hmono⟩ ↦ ⟨hx (Fin.last n), fun j ↦ ⟨(hx j.castSucc).1, hmono j.castSucc_lt_last⟩,
        fun i j hij ↦ hmono (Fin.castSucc_lt_castSucc_iff.mpr hij)⟩⟩
  have hP_meas : MeasurableSet P := (show P = e '' S by rw [← hpre, e.image_preimage]) ▸
    e.measurableSet_image.mpr (measurableSet_strictMono_Ioc (n + 1) 0 t)
  rw [show strictSimplexIoc μ (n + 1) t = (Measure.pi fun _ : Fin (n + 1) ↦ μ) (e ⁻¹' P) by
      rw [hpre]; rfl,
    (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ μ) (Fin.last n)).measure_preimage
      hP_meas.nullMeasurableSet,
    Measure.prod_apply hP_meas, ← lintegral_indicator measurableSet_Ioc]
  refine lintegral_congr fun u ↦ ?_
  by_cases hu : u ∈ Ioc 0 t
  · rw [Set.indicator_of_mem hu]; congr 1; ext y; exact ⟨fun h ↦ h.2, fun h ↦ ⟨hu, h⟩⟩
  · rw [Set.indicator_of_notMem hu,
      show Prod.mk u ⁻¹' P = ∅ from Set.eq_empty_iff_forall_notMem.mpr fun _ hy ↦ hu hy.1,
      measure_empty]

/-- **Stieltjes–Volterra survival uniqueness**: if `μ` is a finite Borel measure on `ℝ` and
`S₁, S₂ : ℝ → ℝ` are bounded on `[0, T]`, possess left limits on `(0, T]`, agree at `0`, and
satisfy the linear Stieltjes–Volterra integral equation
`Sᵢ t = Sᵢ 0 - ∫ u in Ioc 0 t, Function.leftLim Sᵢ u ∂μ` on `[0, T]`, then `S₁` and `S₂` coincide
on `[0, T]`. -/
theorem eq_of_stieltjes_volterra_survival {μ : Measure ℝ} [IsFiniteMeasure μ] {T : ℝ}
    {S₁ S₂ : ℝ → ℝ}
    (hS₁_bdd : ∃ M₁ : ℝ, ∀ t ∈ Icc 0 T, |S₁ t| ≤ M₁)
    (hS₂_bdd : ∃ M₂ : ℝ, ∀ t ∈ Icc 0 T, |S₂ t| ≤ M₂)
    (hS₁_left : ∀ u ∈ Ioc 0 T, ∃ l : ℝ, Tendsto S₁ (𝓝[<] u) (𝓝 l))
    (hS₂_left : ∀ u ∈ Ioc 0 T, ∃ l : ℝ, Tendsto S₂ (𝓝[<] u) (𝓝 l))
    (h0 : S₁ 0 = S₂ 0)
    (hS₁_int : IntegrableOn (Function.leftLim S₁) (Ioc 0 T) μ)
    (hS₂_int : IntegrableOn (Function.leftLim S₂) (Ioc 0 T) μ)
    (hS₁_eq : ∀ t ∈ Icc 0 T, S₁ t = S₁ 0 - ∫ u in Ioc 0 t, Function.leftLim S₁ u ∂μ)
    (hS₂_eq : ∀ t ∈ Icc 0 T, S₂ t = S₂ 0 - ∫ u in Ioc 0 t, Function.leftLim S₂ u ∂μ) :
    ∀ t ∈ Icc 0 T, S₁ t = S₂ t := by
  obtain ⟨M₁, hM₁⟩ := hS₁_bdd; obtain ⟨M₂, hM₂⟩ := hS₂_bdd
  let M : ℝ := max (M₁ + M₂) 0; have hM_nn : 0 ≤ M := le_max_right _ _
  let D : ℝ → ℝ := fun t ↦ S₁ t - S₂ t
  have hD_lt (u : ℝ) (hu : u ∈ Ioc 0 T) :
      Tendsto D (𝓝[<] u) (𝓝 (Function.leftLim S₁ u - Function.leftLim S₂ u)) :=
    (tendsto_leftLim_of_tendsto (hS₁_left u hu)).sub (tendsto_leftLim_of_tendsto (hS₂_left u hu))
  have hD_leq (u : ℝ) (hu : u ∈ Ioc 0 T) :
      Function.leftLim D u = Function.leftLim S₁ u - Function.leftLim S₂ u :=
    leftLim_eq_of_tendsto (hD_lt u hu)
  have hD_abs_int : IntegrableOn (fun u ↦ |Function.leftLim D u|) (Ioc 0 T) μ :=
    IntegrableOn.congr_fun (hS₁_int.sub hS₂_int).norm
      (fun u hu ↦ by simp only [Real.norm_eq_abs, Pi.sub_apply, hD_leq u hu]) measurableSet_Ioc
  have hIoo_meas (n : ℕ) : Measurable (strictSimplexIoo μ n) := Monotone.measurable fun _ _ hab ↦
    measure_mono fun _ ⟨hx, hm⟩ ↦ ⟨fun i ↦ ⟨(hx i).1, lt_of_lt_of_le (hx i).2 hab⟩, hm⟩
  have hbound : ∀ n : ℕ, ∀ t ∈ Icc 0 T, |D t| ≤ M * (strictSimplexIoc μ n t).toReal := fun n ↦ by
    induction n with
    | zero =>
      intro t ht
      rw [show strictSimplexIoc μ 0 t = 1 by
        rw [strictSimplexIoc, show {x : Fin 0 → ℝ | (∀ i, x i ∈ Ioc 0 t) ∧ StrictMono x} = univ by
          ext; simp [StrictMono], Measure.pi_univ]; simp, ENNReal.toReal_one, mul_one]
      exact ((abs_sub _ _).trans (add_le_add (hM₁ t ht) (hM₂ t ht))).trans (le_max_left _ _)
    | succ n ih =>
      intro t ht; have hsub : Ioc 0 t ⊆ Ioc 0 T := Ioc_subset_Ioc_right ht.2
      have hfin_u : ∀ u ∈ Ioc 0 t, strictSimplexIoo μ n u < ⊤ := fun u hu ↦
        lt_top_iff_ne_top.mpr (ne_top_of_le_ne_top (ENNReal.pow_ne_top (measure_ne_top μ _))
          (strictSimplexIoo_le_pow μ n (hsub hu).2))
      calc |D t| = |-(∫ u in Ioc 0 t, Function.leftLim D u ∂μ)| := by
            congr 1; dsimp only [D]; rw [hS₁_eq t ht, hS₂_eq t ht, h0,
              setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ hD_leq u (hsub hu),
              integral_sub (hS₁_int.mono_set hsub) (hS₂_int.mono_set hsub)]; ring
        _ ≤ ∫ u in Ioc 0 t, |Function.leftLim D u| ∂μ :=
            (abs_neg _).trans_le abs_integral_le_integral_abs
        _ ≤ ∫ u in Ioc 0 t, M * (strictSimplexIoo μ n u).toReal ∂μ :=
            setIntegral_mono_on (hD_abs_int.mono_set hsub)
              ((IntegrableOn.of_bound (measure_lt_top μ (Ioc 0 t))
                (hIoo_meas n).ennreal_toReal.aestronglyMeasurable ((μ (Ioc 0 T)).toReal ^ n) <| by
                  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
                  rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg, ← ENNReal.toReal_pow]
                  exact ENNReal.toReal_mono (ENNReal.pow_ne_top (measure_ne_top μ _))
                    (strictSimplexIoo_le_pow μ n (hsub hu).2)).const_mul M)
              measurableSet_Ioc fun u hu ↦
                le_of_tendsto (by rw [hD_leq u (hsub hu)]; exact (hD_lt u (hsub hu)).abs) <| by
                  filter_upwards [Ioo_mem_nhdsLT hu.1] with s hs
                  exact (ih s ⟨hs.1.le, hs.2.le.trans (hsub hu).2⟩).trans <|
                    mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (hfin_u u hu).ne <|
                      measure_mono fun _ ⟨hx, hm⟩ ↦
                        ⟨fun i ↦ ⟨(hx i).1, lt_of_le_of_lt (hx i).2 hs.2⟩, hm⟩) hM_nn
        _ = M * (strictSimplexIoc μ (n + 1) t).toReal := by
            rw [integral_const_mul, integral_toReal (hIoo_meas n).aemeasurable
              ((ae_restrict_mem measurableSet_Ioc).mono hfin_u), strictSimplexIoc_succ]
  refine fun t ht ↦ sub_eq_zero.mp (abs_nonpos_iff.mp (ge_of_tendsto
    (by simpa only [mul_zero] using
      ((Real.summable_pow_div_factorial (μ (Ioc 0 T)).toReal).tendsto_atTop_zero).const_mul M)
    (.of_forall fun n ↦ ?_)))
  have htoReal := ENNReal.toReal_mono (ENNReal.pow_ne_top (measure_ne_top μ _)) <|
    (pi_strictMono_Ioc_mul_factorial_le μ n 0 t).trans
      (pow_le_pow_left' (measure_mono (Ioc_subset_Ioc_right ht.2)) n)
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_pow] at htoReal
  exact (hbound n t ht).trans (mul_le_mul_of_nonneg_left
    ((le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos n))).mpr htoReal) hM_nn)

/-! ### 3. Jacod law uniqueness on `defaultFiltration` -/

private lemma integrable_defaultIndicator {τ : Ω → ℝ≥0} (hτ : Measurable τ)
    {Q : Measure Ω} [IsFiniteMeasure Q] (t : ℝ≥0) : Integrable (defaultIndicator τ t) Q :=
  Integrable.of_bound (stronglyMeasurable_defaultIndicator hτ t).aestronglyMeasurable 1
    (.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (defaultIndicator_nonneg τ t ω)]
      exact defaultIndicator_le_one τ t ω)

/-- At horizon `T`, `defaultFiltration hτ T` is generated by the sublevel events `{τ ≤ s}` for
`s ≤ T`. -/
lemma defaultFiltration_eq_generateFrom_le {τ : Ω → ℝ≥0} (hτ : Measurable τ) (T : ℝ≥0) :
    defaultFiltration hτ T =
      MeasurableSpace.generateFrom {E : Set Ω | ∃ s ≤ T, E = {ω | τ ω ≤ s}} :=
  le_antisymm (by
    rw [defaultFiltration_apply]; refine iSup₂_le fun s hsT ↦ ?_
    exact (show Measurable[MeasurableSpace.generateFrom
        {E : Set Ω | ∃ u ≤ T, E = {ω | τ ω ≤ u}}] (defaultIndicator τ s) from
      defaultIndicator_eq_indicator τ s ▸ (measurable_const (a := (1 : ℝ))).indicator
        (MeasurableSpace.measurableSet_generateFrom ⟨s, hsT, rfl⟩)).comap_le)
    (MeasurableSpace.generateFrom_le fun _ ⟨s, hsT, hEq⟩ ↦
      hEq ▸ (defaultFiltration hτ).mono hsT _ (measurableSet_defaultFiltration_le hτ s))

private lemma tendsto_measureReal_Ioi_leftLim {τ : Ω → ℝ≥0} (hτ : Measurable τ)
    {Q : Measure Ω} [IsFiniteMeasure Q] (u : ℝ) :
    Tendsto (fun x : ℝ ↦ Q.real {ω | x < (τ ω : ℝ)}) (𝓝[<] u)
      (𝓝 (Q.real {ω | u ≤ (τ ω : ℝ)})) := by
  have hanti : Antitone (fun x : ℝ ↦ Q.real {ω | x < (τ ω : ℝ)}) :=
    fun _ _ hxy ↦ measureReal_mono fun _ hω ↦ lt_of_le_of_lt hxy hω
  let seq (n : ℕ) : ℝ := u - 1 / (n + 1 : ℝ)
  have hseq_lt (n : ℕ) : seq n < u := sub_lt_self u (by positivity)
  have hseq_nhds : Tendsto seq atTop (𝓝 u) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := u)).sub
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hQ_tendsto : Tendsto (fun n ↦ Q {ω | seq n < (τ ω : ℝ)}) atTop
      (𝓝 (Q {ω | u ≤ (τ ω : ℝ)})) :=
    (show (⋂ n : ℕ, {ω | seq n < (τ ω : ℝ)}) = {ω | u ≤ (τ ω : ℝ)} by
      ext ω; simp only [mem_iInter, mem_ofPred_eq]
      exact ⟨fun h ↦ le_of_tendsto hseq_nhds (.of_forall fun n ↦ (h n).le),
        fun h n ↦ lt_of_lt_of_le (hseq_lt n) h⟩) ▸ tendsto_measure_iInter_atTop
    (fun _ ↦ (measurableSet_lt measurable_const
      (NNReal.continuous_coe.measurable.comp hτ)).nullMeasurableSet)
    (fun _ _ hij _ hω ↦ lt_of_le_of_lt
      (sub_le_sub_left (one_div_le_one_div_of_le (by positivity) (by gcongr)) u) hω)
    ⟨0, measure_ne_top Q _⟩
  rw [measureReal_def, ← tendsto_nhds_unique ((hanti.tendsto_leftLim u).comp
      (tendsto_nhdsWithin_iff.mpr ⟨hseq_nhds, .of_forall hseq_lt⟩))
    ((ENNReal.tendsto_toReal (measure_ne_top Q _)).comp hQ_tendsto)]
  exact hanti.tendsto_leftLim u

/-- `StieltjesFunction ℝ` induced by truncating a monotone right-continuous `g : ℝ≥0 → ℝ` to
`[0, s]` via `x ↦ g (min x.toNNReal s)`. -/
def truncatedStieltjes (g : ℝ≥0 → ℝ) (hg_mono : Monotone g)
    (hg_rc : IsRightContinuous g) (s : ℝ≥0) : StieltjesFunction ℝ where
  toFun x := g (min x.toNNReal s)
  mono' := fun _ _ hxy ↦ hg_mono (min_le_min_right s (Real.toNNReal_mono hxy))
  right_continuous' := fun x ↦
    ContinuousWithinAt.comp (f := fun y : ℝ ↦ min y.toNNReal s) (g := g)
      (continuousWithinAt_Ioi_iff_Ici.mp (hg_rc (min x.toNNReal s)))
      (continuous_real_toNNReal.min continuous_const).continuousWithinAt
      fun _ hy ↦ min_le_min_right s (Real.toNNReal_mono hy)

/-- Pointwise evaluation of `truncatedStieltjes`. -/
@[simp, grind =]
theorem truncatedStieltjes_apply (g : ℝ≥0 → ℝ) (hg_mono : Monotone g)
    (hg_rc : IsRightContinuous g) (s : ℝ≥0) (x : ℝ) :
    truncatedStieltjes g hg_mono hg_rc s x = g (min x.toNNReal s) := rfl

/-- The Lebesgue–Stieltjes measure of `truncatedStieltjes g hg_mono hg_rc s` is finite. -/
lemma isFiniteMeasure_truncatedStieltjes (g : ℝ≥0 → ℝ) (hg_mono : Monotone g)
    (hg_rc : IsRightContinuous g) (s : ℝ≥0) :
    IsFiniteMeasure (truncatedStieltjes g hg_mono hg_rc s).measure := ⟨by
  rw [(truncatedStieltjes g hg_mono hg_rc s).measure_univ
    (tendsto_const_nhds (x := g 0) |>.congr' <| by
      filter_upwards [eventually_le_atBot (0 : ℝ)] with x hx
      change g 0 = g (min x.toNNReal s); rw [Real.toNNReal_of_nonpos hx, min_eq_left zero_le])
    (tendsto_const_nhds (x := g s) |>.congr' <| by
      filter_upwards [eventually_ge_atTop (s : ℝ)] with x hx
      change g s = g (min x.toNNReal s)
      rw [min_eq_right (Real.le_toNNReal_iff_coe_le (s.coe_nonneg.trans hx) |>.mpr hx)])]
  exact ENNReal.ofReal_lt_top⟩

private lemma survival_stieltjes_volterra_eq {τ : Ω → ℝ≥0} (hτ : Measurable τ)
    {Q : Measure Ω} [IsProbabilityMeasure Q] {T s : ℝ≥0} (hsT : s ≤ T)
    {A : ℝ≥0 → Ω → ℝ} {a : ℝ≥0 → ℝ} (ha0 : a 0 = 0) (ha_mono : Monotone a)
    (ha_rc : IsRightContinuous a)
    (hA_eq : ∀ (t : ℝ≥0) (ω : Ω), min t (τ ω) ≤ s → A (min t (τ ω)) ω = a (min t (τ ω)))
    (hM : Martingale (fun t ω ↦ compensatedDefaultProcess τ A (min t T) ω)
      (defaultFiltration hτ) Q) :
    let μ := (truncatedStieltjes a ha_mono ha_rc s).measure
    ∀ t ∈ Icc (0 : ℝ) (s : ℝ),
      Q.real {ω | t < (τ ω : ℝ)} =
        Q.real {ω | (0 : ℝ) < (τ ω : ℝ)} -
          ∫ u in Ioc (0 : ℝ) t, Function.leftLim (fun x ↦ Q.real {ω | x < (τ ω : ℝ)}) u ∂μ := by
  intro μ t ht
  have : IsFiniteMeasure μ := isFiniteMeasure_truncatedStieltjes a ha_mono ha_rc s
  let r : ℝ≥0 := t.toNNReal; have hr_coe : (r : ℝ) = t := Real.coe_toNNReal t ht.1
  have hrs : r ≤ s := Real.toNNReal_le_iff_le_coe.mpr ht.2
  have hset_int := hM.setIntegral_eq (zero_le : (0 : ℝ≥0) ≤ r) MeasurableSet.univ
  simp only [Measure.restrict_univ, min_eq_left (zero_le : (0 : ℝ≥0) ≤ T),
    min_eq_left (hrs.trans hsT)] at hset_int
  have ha_meas : Measurable (fun ω ↦ a (min r (τ ω))) :=
    ha_mono.measurable.comp (measurable_const.min hτ)
  have ha_nn (ω : Ω) : 0 ≤ a (min r (τ ω)) := ha0 ▸ ha_mono zero_le
  rw [show (fun ω ↦ compensatedDefaultProcess τ A r ω) =
        fun ω ↦ defaultIndicator τ r ω - a (min r (τ ω)) from funext fun ω ↦ by
      rw [compensatedDefaultProcess_def, hA_eq r ω ((min_le_left r (τ ω)).trans hrs)],
    show (fun ω ↦ compensatedDefaultProcess τ A 0 ω) = fun ω ↦ defaultIndicator τ 0 ω from
      funext fun ω ↦ by
        rw [compensatedDefaultProcess_zero, show A 0 ω = a 0 from by
          simpa only [min_eq_left (zero_le : (0 : ℝ≥0) ≤ τ ω)] using hA_eq 0 ω (by simp),
          ha0, sub_zero],
    integral_sub (integrable_defaultIndicator hτ r)
      (Integrable.of_bound ha_meas.aestronglyMeasurable (a s) (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (ha_nn ω)]
        exact ha_mono ((min_le_left r (τ ω)).trans hrs)))] at hset_int
  have hH_eval (v : ℝ≥0) :
      ∫ ω, defaultIndicator τ v ω ∂Q = 1 - Q.real {ω | (v : ℝ) < (τ ω : ℝ)} := by
    have hmv : MeasurableSet {ω | τ ω ≤ v} := hτ measurableSet_Iic
    rw [defaultIndicator_eq_indicator, integral_indicator_const (1 : ℝ) hmv, smul_eq_mul, mul_one,
      show {ω | (v : ℝ) < (τ ω : ℝ)} = {ω | τ ω ≤ v}ᶜ by ext; simp [not_le],
      probReal_compl_eq_one_sub hmv]; ring
  let K : Ω → ℝ → ℝ≥0∞ :=
    fun ω u ↦ ({p : Ω × ℝ | p.2 ≤ (τ p.1 : ℝ)}).indicator (fun _ ↦ (1 : ℝ≥0∞)) (ω, u)
  have hK_meas : Measurable (Function.uncurry K) := measurable_const.indicator
    (measurableSet_le measurable_snd
      (NNReal.continuous_coe.measurable.comp (hτ.comp measurable_fst)))
  have hμ_r (ω : Ω) : ENNReal.ofReal (a (min r (τ ω))) = ∫⁻ u in Ioc (0 : ℝ) t, K ω u ∂μ := by
    rw [show ENNReal.ofReal (a (min r (τ ω))) = μ (Ioc (0 : ℝ) ((min r (τ ω) : ℝ≥0) : ℝ)) from by
        rw [(truncatedStieltjes a ha_mono ha_rc s).measure_Ioc 0 _]
        change _ = ENNReal.ofReal (a (min ((min r (τ ω) : ℝ≥0) : ℝ).toNNReal s) -
          a (min (0 : ℝ).toNNReal s))
        rw [Real.toNNReal_coe, min_eq_left ((min_le_left r (τ ω)).trans hrs), Real.toNNReal_zero,
          min_eq_left zero_le, ha0, sub_zero],
      show K ω = (Iic (τ ω : ℝ)).indicator (fun _ ↦ (1 : ℝ≥0∞)) by
        ext u; by_cases h : u ≤ (τ ω : ℝ) <;> simp [K, h],
      lintegral_indicator_const measurableSet_Iic 1, one_mul,
      Measure.restrict_apply measurableSet_Iic,
      show Iic (τ ω : ℝ) ∩ Ioc (0 : ℝ) t = Ioc (0 : ℝ) ((min r (τ ω) : ℝ≥0) : ℝ) by
        ext u; simp only [mem_inter_iff, mem_Iic, mem_Ioc, NNReal.coe_min, hr_coe,
          le_min_iff]; tauto]
  have htonelli : ∫ ω, a (min r (τ ω)) ∂Q =
      ∫ u in Ioc (0 : ℝ) t, Function.leftLim (fun x ↦ Q.real {ω | x < (τ ω : ℝ)}) u ∂μ := by
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall ha_nn) ha_meas.aestronglyMeasurable,
      show ∫⁻ ω, ENNReal.ofReal (a (min r (τ ω))) ∂Q =
          ∫⁻ u in Ioc (0 : ℝ) t, Q {ω | u ≤ (τ ω : ℝ)} ∂μ from by
        simp_rw [hμ_r]; rw [lintegral_lintegral_swap hK_meas.aemeasurable]
        refine lintegral_congr fun u ↦ ?_
        have hm2 : MeasurableSet {ω : Ω | u ≤ (τ ω : ℝ)} :=
          measurableSet_le measurable_const (NNReal.continuous_coe.measurable.comp hτ)
        rw [show (fun ω ↦ K ω u) = {ω : Ω | u ≤ (τ ω : ℝ)}.indicator (fun _ ↦ (1 : ℝ≥0∞)) by
            ext ω; by_cases h : u ≤ (τ ω : ℝ) <;> simp [K, h],
          lintegral_indicator_const hm2 1, one_mul],
      ← integral_toReal ((show Antitone (fun u : ℝ ↦ Q {ω | u ≤ (τ ω : ℝ)}) from
        fun _ _ huv ↦ measure_mono fun _ hω ↦ huv.trans hω).measurable.aemeasurable)
        (.of_forall fun _ ↦ measure_lt_top Q _)]
    exact setIntegral_congr_fun measurableSet_Ioc fun u _ ↦
      (leftLim_eq_of_tendsto (tendsto_measureReal_Ioi_leftLim hτ u)).symm
  have h1 := hH_eval r; have h0 := hH_eval 0; simp only [NNReal.coe_zero] at h0
  rw [← hr_coe] at htonelli ⊢; linarith

/-- **Jacod law uniqueness on `defaultFiltration hτ`**: if two probability measures `P` and `P'`
agree on `defaultFiltration hτ 0` and share a `(defaultFiltration hτ)`-predictable, pathwise
monotone, right-continuous compensator `A` (with `A 0 = 0`) making
`compensatedDefaultProcess τ A (min · T)` both a `P`-martingale and a `P'`-martingale, then
`P` and `P'` agree on `defaultFiltration hτ T` without any boundedness assumption on `A`. -/
theorem measure_eq_on_defaultFiltration_of_compensator_eq
    {τ : Ω → ℝ≥0} (hτ : Measurable τ) {P P' : Measure Ω}
    [IsProbabilityMeasure P] [IsProbabilityMeasure P'] {T : ℝ≥0}
    (h0 : ∀ E, MeasurableSet[defaultFiltration hτ 0] E → P E = P' E)
    {A : ℝ≥0 → Ω → ℝ} (hA_pred : (defaultFiltration hτ).IsPredictable A)
    (hA0 : ∀ ω, A 0 ω = 0) (hA_mono : ∀ ω, Monotone (fun t ↦ A t ω))
    (hA_rc : ∀ ω, IsRightContinuous (fun t ↦ A t ω))
    (hMP : Martingale (fun t ω ↦ compensatedDefaultProcess τ A (min t T) ω)
      (defaultFiltration hτ) P)
    (hMP' : Martingale (fun t ω ↦ compensatedDefaultProcess τ A (min t T) ω)
      (defaultFiltration hτ) P') :
    ∀ E, MeasurableSet[defaultFiltration hτ T] E → P E = P' E := by
  obtain ⟨a₀, _, ha₀⟩ :=
    exists_deterministic_fun_eq_on_Ioc_le_of_isPredictable_defaultFiltration hτ hA_pred
  have hA_det (t : ℝ≥0) (ω : Ω) (hle : t ≤ τ ω) : A t ω = if t = 0 then 0 else a₀ t := by
    by_cases ht0 : t = 0
    · subst ht0; simp [hA0 ω]
    · simp only [ht0, ↓reduceIte]; exact ha₀ t ω (pos_iff_ne_zero.mpr ht0) hle
  have hsurv_eq : ∀ s ≤ T, P {ω | s < τ ω} = P' {ω | s < τ ω} := fun s hsT ↦ by
    by_cases hex : ∃ ω₀ : Ω, s < τ ω₀
    · obtain ⟨ω₀, hω₀⟩ := hex
      have ha_eq (t : ℝ≥0) (ω : Ω) (hle : min t (τ ω) ≤ s) :
          A (min t (τ ω)) ω = A (min t (τ ω)) ω₀ := by
        rw [hA_det _ ω (min_le_right _ _), hA_det _ ω₀ (hle.trans hω₀.le)]
      let μ := (truncatedStieltjes (fun t ↦ A t ω₀) (hA_mono ω₀) (hA_rc ω₀) s).measure
      have : IsFiniteMeasure μ := isFiniteMeasure_truncatedStieltjes _ (hA_mono ω₀) (hA_rc ω₀) s
      have hS_int (Q : Measure Ω) [IsProbabilityMeasure Q] :
          IntegrableOn (Function.leftLim fun x ↦ Q.real {ω | x < (τ ω : ℝ)}) (Ioc 0 (s : ℝ)) μ :=
        IntegrableOn.of_bound (measure_lt_top μ _) (Antitone.measurable fun x y hxy ↦ by
          rw [leftLim_eq_of_tendsto (tendsto_measureReal_Ioi_leftLim hτ x),
            leftLim_eq_of_tendsto (tendsto_measureReal_Ioi_leftLim hτ y)]
          exact measureReal_mono fun _ hω ↦ hxy.trans hω).aestronglyMeasurable 1 (.of_forall fun u ↦
            by rw [leftLim_eq_of_tendsto (tendsto_measureReal_Ioi_leftLim hτ u), Real.norm_eq_abs,
              abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
      have hbdd (Q : Measure Ω) [IsProbabilityMeasure Q] :
          ∃ M : ℝ, ∀ t ∈ Icc (0 : ℝ) (s : ℝ), |Q.real {ω | t < (τ ω : ℝ)}| ≤ M :=
        ⟨1, fun _ _ ↦ by rw [abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one⟩
      have hS_eq := eq_of_stieltjes_volterra_survival (μ := μ) (T := (s : ℝ))
        (hbdd P) (hbdd P') (fun u _ ↦ ⟨_, tendsto_measureReal_Ioi_leftLim hτ u⟩)
        (fun u _ ↦ ⟨_, tendsto_measureReal_Ioi_leftLim hτ u⟩)
        (by rw [show {ω | (0 : ℝ) < (τ ω : ℝ)} = {ω | (0 : ℝ≥0) < τ ω} by
              ext; simp [NNReal.coe_pos]]
            simp only [measureReal_def, h0 _ ((show {ω | (0 : ℝ≥0) < τ ω} = {ω | τ ω ≤ 0}ᶜ by
              ext; simp [pos_iff_ne_zero]) ▸ (measurableSet_defaultFiltration_le hτ 0).compl)])
        (hS_int P) (hS_int P')
        (survival_stieltjes_volterra_eq hτ hsT (hA0 ω₀) (hA_mono ω₀) (hA_rc ω₀) ha_eq hMP)
        (survival_stieltjes_volterra_eq hτ hsT (hA0 ω₀) (hA_mono ω₀) (hA_rc ω₀) ha_eq hMP')
        (s : ℝ) ⟨s.coe_nonneg, le_rfl⟩
      rw [show {ω | s < τ ω} = {ω | (s : ℝ) < (τ ω : ℝ)} by ext; simp [NNReal.coe_lt_coe]]
      exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top P _) (measure_ne_top P' _)).mp hS_eq
    · push Not at hex
      rw [show {ω | s < τ ω} = ∅ from Set.eq_empty_iff_forall_notMem.mpr fun ω hω ↦
          not_lt_of_ge (hex ω) hω, measure_empty, measure_empty]
  exact MeasurableSpace.induction_on_inter (m := defaultFiltration hτ T)
    (C := fun S _ ↦ P S = P' S) (defaultFiltration_eq_generateFrom_le hτ T)
    (by rintro _ ⟨s₁, hs₁, rfl⟩ _ ⟨s₂, _, rfl⟩ _
        exact ⟨min s₁ s₂, min_le_of_left_le hs₁, by ext; simp [le_min_iff]⟩) (by simp)
    (by rintro _ ⟨s, hsT, rfl⟩; have hm : MeasurableSet {ω | s < τ ω} := hτ measurableSet_Ioi
        rw [show {ω | τ ω ≤ s} = {ω | s < τ ω}ᶜ by ext; simp [not_lt],
          prob_compl_eq_one_sub hm, prob_compl_eq_one_sub hm, hsurv_eq s hsT])
    (fun S hS hEq ↦ by rw [prob_compl_eq_one_sub ((defaultFiltration hτ).le T S hS),
      prob_compl_eq_one_sub ((defaultFiltration hτ).le T S hS), hEq])
    (fun f hdisj hf hEq ↦ by
      rw [measure_iUnion hdisj fun n ↦ (defaultFiltration hτ).le T _ (hf n),
        measure_iUnion hdisj fun n ↦ (defaultFiltration hτ).le T _ (hf n)]; exact tsum_congr hEq)

/-! ### 4. Compensator uniqueness and EMM uniqueness -/

private lemma eVariationOn_Icc_eq_dyadic {f : ℝ≥0 → ℝ} (hf : IsRightContinuous f) (T : ℝ≥0) :
    let φ : Set.Icc (0 : ℝ) 1 → ℝ≥0 := fun u ↦ ⟨u.1 * (T : ℝ), mul_nonneg u.2.1 T.coe_nonneg⟩
    eVariationOn f (Icc 0 T) = ⨆ m : ℕ, ∑ k : Fin (2 ^ m),
      edist (f (φ (dyadicPoint m k.succ))) (f (φ (dyadicPoint m k.castSucc))) := by
  intro φ
  have hφ_mono : Monotone φ := fun _ _ hab ↦
    Subtype.mk_le_mk.mpr (mul_le_mul_of_nonneg_right hab T.coe_nonneg)
  have hφ_rc : _root_.IsRightContinuous (f ∘ φ) := fun u ↦
    ((continuousWithinAt_Ioi_iff_Ici.mp (hf (φ u))).comp
      ((continuous_subtype_val.mul continuous_const).subtype_mk _).continuousWithinAt
      fun _ hy ↦ hφ_mono hy).mono Ioi_subset_Ici_self
  rw [show eVariationOn f (Icc 0 T) = eVariationOn (f ∘ φ) univ from le_antisymm (by
    by_cases hT : T = 0
    · subst hT; rw [Icc_self (0 : ℝ≥0), eVariationOn.subsingleton _ subsingleton_singleton]
      exact bot_le
    · have hTpos : (0 : ℝ) < (T : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hT)
      let ψ : ℝ≥0 → Set.Icc (0 : ℝ) 1 := fun t ↦ ⟨min 1 ((t : ℝ) / (T : ℝ)),
        ⟨le_min zero_le_one (div_nonneg t.coe_nonneg hTpos.le), min_le_left _ _⟩⟩
      rw [eVariationOn.congr (g := (f ∘ φ) ∘ ψ) fun t ht ↦ by
        congr 1; apply Subtype.ext; change (t : ℝ) = min 1 ((t : ℝ) / (T : ℝ)) * (T : ℝ)
        rw [min_eq_right ((div_le_one hTpos).mpr (NNReal.coe_le_coe.mpr ht.2)),
          div_mul_cancel₀ _ hTpos.ne']]
      exact eVariationOn.comp_le_of_monotoneOn (f ∘ φ) ψ (fun _ _ _ _ hab ↦ Subtype.mk_le_mk.mpr
        (min_le_min_left 1 (div_le_div_of_nonneg_right hab hTpos.le))) fun _ _ ↦ mem_univ _)
    (eVariationOn.comp_le_of_monotoneOn f φ (hφ_mono.monotoneOn _) fun u _ ↦
      ⟨zero_le, by change u.1 * (T : ℝ) ≤ (T : ℝ); nlinarith [u.2.2, T.coe_nonneg]⟩),
    eVariationOn_univ_eq_iSup_dyadic hφ_rc]; rfl

/-- **Compensator uniqueness for `defaultIndicator τ`**: if `A` and `A'` are two strongly
predictable, càdlàg, pathwise monotone processes starting at `0` and constant after `τ` whose
compensated default processes stopped at `T` are both `(ℱ, Q)`-martingales, then `A t =ᵐ[Q] A' t`
for every `t ∈ [0, T]`. -/
theorem ae_eq_compensator_of_martingale_compensatedDefault
    {ℱ : Filtration ℝ≥0 mΩ} {Q : Measure Ω} [IsFiniteMeasure Q]
    {τ : Ω → ℝ≥0} (hτ : Measurable τ) {T : ℝ≥0} {A A' : ℝ≥0 → Ω → ℝ}
    (hA_pred : IsStronglyPredictable ℱ A) (hA'_pred : IsStronglyPredictable ℱ A')
    (hA0 : A 0 =ᵐ[Q] 0) (hA'0 : A' 0 =ᵐ[Q] 0)
    (hA_mono : ∀ ω, Monotone (fun t ↦ A t ω)) (hA'_mono : ∀ ω, Monotone (fun t ↦ A' t ω))
    (hA_cadlag : ∀ ω, IsCadlag (fun t ↦ A t ω)) (hA'_cadlag : ∀ ω, IsCadlag (fun t ↦ A' t ω))
    (hA_const : ∀ t ω, τ ω ≤ t → A t ω = A (τ ω) ω)
    (hA'_const : ∀ t ω, τ ω ≤ t → A' t ω = A' (τ ω) ω)
    (hM : Martingale (fun t ω ↦ compensatedDefaultProcess τ A (min t T) ω) ℱ Q)
    (hM' : Martingale (fun t ω ↦ compensatedDefaultProcess τ A' (min t T) ω) ℱ Q) :
    ∀ t ∈ Icc 0 T, A t =ᵐ[Q] A' t := by
  have hstop (B : ℝ≥0 → Ω → ℝ) (hB : ∀ t ω, τ ω ≤ t → B t ω = B (τ ω) ω) (t : ℝ≥0) (ω : Ω) :
      B (min t (τ ω)) ω = B t ω :=
    (le_total t (τ ω)).elim (fun h ↦ by rw [min_eq_left h])
      (fun h ↦ by rw [min_eq_right h, hB t ω h])
  let D : ℝ≥0 → Ω → ℝ := fun t ω ↦ A' t ω - A t ω
  have hD_mart : Martingale (fun t ω ↦ D (min t T) ω) ℱ Q :=
    (show (fun t ω ↦ D (min t T) ω) = (fun t ω ↦ compensatedDefaultProcess τ A (min t T) ω) -
        (fun t ω ↦ compensatedDefaultProcess τ A' (min t T) ω) by
      ext t ω; simp only [D, Pi.sub_apply, compensatedDefaultProcess_def,
        hstop A hA_const, hstop A' hA'_const]; ring) ▸ hM.sub hM'
  have hD_pred : IsStronglyPredictable ℱ D :=
    (show D = fun t ω ↦ A' t ω + (-1 : ℝ) * A t ω by ext; simp [D]; ring) ▸
      hA'_pred.add (hA_pred.const_mul (-1 : ℝ))
  have hD_cadlag (ω : Ω) : IsCadlag (fun t ↦ D t ω) :=
    ⟨fun t ↦ ((hA'_cadlag ω).isRightContinuous t).sub ((hA_cadlag ω).isRightContinuous t),
      fun t ↦ ⟨Function.leftLim (fun s ↦ A' s ω) t - Function.leftLim (fun s ↦ A s ω) t,
        ((hA'_cadlag ω).tendsto_nhdsLT_leftLim t).sub ((hA_cadlag ω).tendsto_nhdsLT_leftLim t)⟩⟩
  have hD_evar (ω : Ω) : eVariationOn (fun t ↦ D t ω) (Icc 0 T) ≤
      ENNReal.ofReal (A' T ω - A' 0 ω) + ENNReal.ofReal (A T ω - A 0 ω) := by
    have hev (B : ℝ≥0 → Ω → ℝ) (hB : ∀ ω, Monotone (fun t ↦ B t ω)) :
        eVariationOn (fun t ↦ B t ω) (Icc 0 T) = ENNReal.ofReal (B T ω - B 0 ω) := by
      simpa only [univ_inter] using
        ((hB ω).monotoneOn univ).eVariationOn_eq (mem_univ 0) (mem_univ T)
    rw [show (fun t ↦ D t ω) = (fun t ↦ A' t ω) + (fun t ↦ -A t ω) by ext; simp [D, sub_eq_add_neg],
      ← hev A' hA'_mono, ← hev A hA_mono,
      ← show eVariationOn (fun t ↦ -A t ω) (Icc 0 T) = eVariationOn (fun t ↦ A t ω) (Icc 0 T) by
        simp only [eVariationOn, edist_neg_neg]]
    exact eVariationOn.add_le
  have hB_int (B : ℝ≥0 → Ω → ℝ) (hBc : ∀ t ω, τ ω ≤ t → B t ω = B (τ ω) ω)
      (hBM : Martingale (fun t ω ↦ compensatedDefaultProcess τ B (min t T) ω) ℱ Q)
      (t : ℝ≥0) (ht : t ≤ T) : Integrable (B t) Q :=
    (show B t = fun ω ↦ defaultIndicator τ t ω - compensatedDefaultProcess τ B (min t T) ω by
      ext ω; simp only [min_eq_left ht, compensatedDefaultProcess_def, hstop B hBc]; ring) ▸
      (integrable_defaultIndicator hτ t).sub (hBM.integrable t)
  have hD_tv_meas :
      Measurable (fun ω ↦ PaperLib.MeasureTheory.totalVariationProcess D 0 T ω) := by
    let φ : Set.Icc (0 : ℝ) 1 → ℝ≥0 := fun u ↦ ⟨u.1 * (T : ℝ), mul_nonneg u.2.1 T.coe_nonneg⟩
    rw [show (fun ω ↦ PaperLib.MeasureTheory.totalVariationProcess D 0 T ω) = fun ω ↦
        (⨆ m : ℕ, ∑ k : Fin (2 ^ m),
          edist (D (φ (dyadicPoint m k.succ)) ω) (D (φ (dyadicPoint m k.castSucc)) ω)).toReal from
      funext fun ω ↦ by
        rw [PaperLib.MeasureTheory.totalVariationProcess_eq_toReal_eVariationOn D zero_le ω,
          eVariationOn_Icc_eq_dyadic (hD_cadlag ω).isRightContinuous T]]
    exact (Measurable.iSup fun m ↦ Finset.measurable_sum Finset.univ fun k _ ↦
      (((hD_pred.stronglyAdapted _).mono (ℱ.le _)).measurable).edist
        (((hD_pred.stronglyAdapted _).mono (ℱ.le _)).measurable)).ennreal_toReal
  have hne_top (ω : Ω) : ENNReal.ofReal (A' T ω - A' 0 ω) + ENNReal.ofReal (A T ω - A 0 ω) ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩
  exact fun t ht ↦ (ae_eq_zero_of_martingale_of_isStronglyPredictable_bv_Icc hD_mart hD_pred
    (by filter_upwards [hA0, hA'0] with ω h1 h2; simp only [D, Pi.zero_apply] at h1 h2 ⊢; linarith)
    hD_cadlag (fun ω ↦ ne_top_of_le_ne_top (hne_top ω) (hD_evar ω))
    ((((hB_int A' hA'_const hM' T le_rfl).sub (hB_int A' hA'_const hM' 0 zero_le)).add
      ((hB_int A hA_const hM T le_rfl).sub (hB_int A hA_const hM 0 zero_le))).mono'
      hD_tv_meas.aestronglyMeasurable (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs,
          abs_of_nonneg (PaperLib.MeasureTheory.totalVariationProcess_nonneg D zero_le ω),
          PaperLib.MeasureTheory.totalVariationProcess_eq_toReal_eVariationOn D zero_le ω]
        exact (ENNReal.toReal_mono (hne_top ω) (hD_evar ω)).trans_eq (by
          rw [ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
            ENNReal.toReal_ofReal (sub_nonneg.mpr (hA'_mono ω zero_le)),
            ENNReal.toReal_ofReal (sub_nonneg.mpr (hA_mono ω zero_le))]; rfl))) ht).mono
    fun _ hω ↦ (sub_eq_zero.mp hω).symm

/-- **EMM uniqueness on `defaultFiltration hτ`**: if `P {ω | τ ω = 0} = 0`, `A` is a
`(defaultFiltration hτ)`-predictable, pathwise monotone, right-continuous compensator starting at
`0` making `compensatedDefaultProcess τ A (min · T)` a `(defaultFiltration hτ, P)`-martingale, then
every equivalent martingale measure `Q ∈ equivMartingaleMeasures (defaultFiltration hτ) P ...`
coincides with `P` on `defaultFiltration hτ T`. -/
theorem measure_eq_on_defaultFiltration_of_mem_equivMartingaleMeasures
    {τ : Ω → ℝ≥0} (hτ : Measurable τ) {P Q : Measure Ω} [IsProbabilityMeasure P] {T : ℝ≥0}
    (hτ0 : P {ω | τ ω = 0} = 0) {A : ℝ≥0 → Ω → ℝ}
    (hA_pred : (defaultFiltration hτ).IsPredictable A) (hA0 : ∀ ω, A 0 ω = 0)
    (hA_mono : ∀ ω, Monotone (fun t ↦ A t ω)) (hA_rc : ∀ ω, IsRightContinuous (fun t ↦ A t ω))
    (hMP : Martingale (fun t ω ↦ compensatedDefaultProcess τ A (min t T) ω)
      (defaultFiltration hτ) P)
    (hQ : Q ∈ equivMartingaleMeasures (defaultFiltration hτ) P
      (fun _ : Unit ↦ fun t ω ↦ compensatedDefaultProcess τ A (min t T) ω)) :
    ∀ E, MeasurableSet[defaultFiltration hτ T] E → Q E = P E := by
  obtain ⟨_, hQP, _, hMQ⟩ := hQ
  refine measure_eq_on_defaultFiltration_of_compensator_eq hτ (fun E hE ↦ ?_)
    hA_pred hA0 hA_mono hA_rc (hMQ ()) hMP
  rcases isInitialSigmaTrivial_defaultFiltration_zero hτ hτ0 E hE with hPE0 | hPEc0
  · rw [hQP hPE0, hPE0]
  · rw [(prob_compl_eq_zero_iff ((defaultFiltration hτ).le 0 E hE)).mp (hQP hPEc0),
      (prob_compl_eq_zero_iff ((defaultFiltration hτ).le 0 E hE)).mp hPEc0]

/-! ### 5. Non-vacuity and sharpness witnesses: Cantor singular-continuous time and constant time -/

/-- Infinite product of fair Bernoulli coin flips on `ℕ → Bool`. -/
def cantorCoinMeasure : Measure (ℕ → Bool) :=
  Measure.infinitePi fun _ : ℕ ↦ bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩

/-- Definitional expansion of `cantorCoinMeasure`. -/
theorem cantorCoinMeasure_def :
    cantorCoinMeasure = Measure.infinitePi
      fun _ : ℕ ↦ bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩ := rfl

/-- `cantorCoinMeasure` is a probability measure on `ℕ → Bool`. -/
instance isProbabilityMeasure_cantorCoinMeasure : IsProbabilityMeasure cantorCoinMeasure := by
  rw [cantorCoinMeasure_def]; infer_instance

private lemma fairCoin_singleton (b : Bool) :
    bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩ {b} = (1 / 2 : ℝ≥0∞) := by
  let halfNN : ℝ≥0 := ⟨(1 : ℝ) / 2, by norm_num⟩
  have hhalf : (halfNN : ℝ≥0∞) = (1 / 2 : ℝ≥0∞) := by
    rw [one_div, show (2 : ℝ≥0∞) = ((2 : ℝ≥0) : ℝ≥0∞) by norm_num,
      ← ENNReal.coe_inv (by norm_num : (2 : ℝ≥0) ≠ 0)]
    exact congrArg _ (NNReal.eq (by change (1 : ℝ) / 2 = ((2 : ℝ≥0)⁻¹ : ℝ); norm_num))
  cases b <;> rw [bernoulliMeasure_apply _ (measurableSet_singleton _)]
  · simp only [mem_singleton_iff, Bool.true_eq_false, ↓reduceIte, unitInterval.symm,
      unitInterval.toNNReal]
    exact (show (⟨1 - (1 : ℝ) / 2, by norm_num⟩ : ℝ≥0) = halfNN from
      NNReal.eq (by norm_num [halfNN])) ▸ hhalf
  · simpa only [mem_singleton_iff, ↓reduceIte, Bool.false_eq_true,
      unitInterval.toNNReal] using hhalf

/-- Ternary Cantor map `ω ↦ ∑' n, (if ω n then 2 / 3^(n+1) else 0)` from coin-flip sequences
`ℕ → Bool` into `ℝ≥0`. -/
def cantorMap (ω : ℕ → Bool) : ℝ≥0 :=
  ∑' n : ℕ, if ω n then (2 : ℝ≥0) / (3 : ℝ≥0) ^ (n + 1) else 0

/-- Definitional expansion of `cantorMap`. -/
theorem cantorMap_def (ω : ℕ → Bool) :
    cantorMap ω = ∑' n : ℕ, if ω n then (2 : ℝ≥0) / (3 : ℝ≥0) ^ (n + 1) else 0 := rfl

/-- The all-`false` sequence maps to `0` under `cantorMap`. -/
@[simp, grind =]
theorem cantorMap_const_false : cantorMap (fun _ ↦ false) = 0 := by simp [cantorMap_def]

private lemma summable_cantorTop_real : Summable (fun n : ℕ ↦ (2 : ℝ) / (3 : ℝ) ^ (n + 1)) :=
  ((summable_geometric_of_lt_one (r := (1 : ℝ) / 3) (by positivity) (by norm_num)).mul_left
    ((2 : ℝ) / 3)).congr fun n ↦ by rw [pow_succ', one_div, inv_pow]; ring

private lemma summable_cantorTerm_real (ω : ℕ → Bool) :
    Summable (fun n : ℕ ↦ if ω n then (2 : ℝ) / (3 : ℝ) ^ (n + 1) else 0) :=
  Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
    (fun _ ↦ by split_ifs; exacts [le_rfl, by positivity]) summable_cantorTop_real

private lemma coe_cantorMap (ω : ℕ → Bool) :
    (cantorMap ω : ℝ) = ∑' n : ℕ, if ω n then (2 : ℝ) / (3 : ℝ) ^ (n + 1) else 0 := by
  rw [cantorMap_def, NNReal.coe_tsum]; exact tsum_congr fun _ ↦ by split_ifs <;> simp

private lemma cantorTail_le (ω : ℕ → Bool) (N : ℕ) :
    ∑' k : ℕ, (if ω (k + N) then (2 : ℝ) / (3 : ℝ) ^ (k + N + 1) else 0) ≤
      (1 : ℝ) / (3 : ℝ) ^ N :=
  (((summable_cantorTerm_real ω).comp_injective (add_left_injective N)).tsum_le_tsum
    (fun _ ↦ by dsimp only [Function.comp_def]; split_ifs; exacts [le_rfl, by positivity])
    (summable_cantorTop_real.comp_injective (add_left_injective N))).trans_eq <| by
    dsimp only [Function.comp_def]
    rw [show (fun k : ℕ ↦ (2 : ℝ) / (3 : ℝ) ^ (k + N + 1)) =
        fun k : ℕ ↦ ((2 : ℝ) / (3 : ℝ) ^ (N + 1)) * ((1 : ℝ) / 3) ^ k from funext fun k ↦ by
          rw [show k + N + 1 = (N + 1) + k by omega, pow_add, one_div, inv_pow]; ring,
      tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (by norm_num), pow_succ]
    field_simp; ring

/-- Every value of `cantorMap` lies in `[0, 1]`. -/
theorem cantorMap_le_one (ω : ℕ → Bool) : cantorMap ω ≤ 1 := by
  rw [← NNReal.coe_le_coe, NNReal.coe_one, coe_cantorMap]
  simpa only [add_zero, pow_zero, div_one] using cantorTail_le ω 0

/-- The ternary Cantor map `cantorMap` is injective on `ℕ → Bool`. -/
theorem injective_cantorMap : Function.Injective cantorMap := by
  classical
  intro ω₁ ω₂ hEq; by_contra hne
  have hex : ∃ n : ℕ, ω₁ n ≠ ω₂ n := by by_contra! hall; exact hne (funext hall)
  let N : ℕ := Nat.find hex
  have hlt : ∀ k < N, ω₁ k = ω₂ k := fun k hk ↦ by by_contra h; exact Nat.find_min hex hk h
  have hdiff (u v : ℕ → Bool) (hpre : ∀ k < N, u k = v k) (huN : u N = false) (hvN : v N = true) :
      (cantorMap u : ℝ) < (cantorMap v : ℝ) := by
    rw [coe_cantorMap, coe_cantorMap,
      ← (summable_cantorTerm_real u).sum_add_tsum_nat_add (N + 1),
      ← (summable_cantorTerm_real v).sum_add_tsum_nat_add (N + 1),
      Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_congr rfl fun i hi ↦ by rw [hpre i (Finset.mem_range.mp hi)], huN, hvN]
    simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
    have hv : 0 ≤ ∑' k : ℕ, (if v (k + (N + 1)) then (2 : ℝ) / 3 ^ (k + (N + 1) + 1) else 0) :=
      tsum_nonneg fun _ ↦ by split_ifs <;> positivity
    linarith [cantorTail_le u (N + 1), show (0 : ℝ) < (1 : ℝ) / (3 : ℝ) ^ (N + 1) by positivity,
      show (2 : ℝ) / (3 : ℝ) ^ (N + 1) = (1 : ℝ) / 3 ^ (N + 1) + 1 / 3 ^ (N + 1) by ring]
  have hreal : (cantorMap ω₁ : ℝ) = (cantorMap ω₂ : ℝ) := congrArg NNReal.toReal hEq
  cases h1 : ω₁ N <;> cases h2 : ω₂ N
  · exact Nat.find_spec hex (h1.trans h2.symm)
  · exact absurd hreal (ne_of_lt (hdiff ω₁ ω₂ hlt h1 h2))
  · exact absurd hreal.symm (ne_of_lt (hdiff ω₂ ω₁ (fun k hk ↦ (hlt k hk).symm) h2 h1))
  · exact Nat.find_spec hex (h1.trans h2.symm)

/-- The ternary Cantor map `cantorMap` is Borel measurable. -/
theorem measurable_cantorMap : Measurable cantorMap :=
  measurable_of_tendsto_metrizable
    (f := fun N ω ↦ ∑ n ∈ Finset.range N, if ω n then (2 : ℝ≥0) / 3 ^ (n + 1) else 0)
    (fun N ↦ Finset.measurable_sum (Finset.range N) fun n _ ↦
      Measurable.ite (measurableSet_eq_fun (measurable_pi_apply n) measurable_const)
        measurable_const measurable_const)
    (tendsto_pi_nhds.mpr fun ω ↦ (NNReal.summable_coe.mp
      ((summable_cantorTerm_real ω).congr fun _ ↦ by split_ifs <;> simp)).hasSum.tendsto_sum_nat)

/-- The Cantor distribution has no atoms: every value `c : ℝ≥0` is hit with probability `0`. -/
theorem noAtoms_map_cantorMap (c : ℝ≥0) : cantorCoinMeasure {ω | cantorMap ω = c} = 0 := by
  by_cases hex : ∃ ω₀ : ℕ → Bool, cantorMap ω₀ = c
  · obtain ⟨ω₀, rfl⟩ := hex
    rw [show {ω | cantorMap ω = cantorMap ω₀} = {ω₀} from ext fun _ ↦ injective_cantorMap.eq_iff]
    exact le_antisymm (ge_of_tendsto (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (r := 1 / 2)
        (by rw [ENNReal.div_lt_iff (Or.inl (by norm_num)) (Or.inl (by norm_num))]; norm_num))
      (.of_forall fun N ↦ (measure_mono (t := (Finset.range N : Set ℕ).pi fun i ↦ {ω₀ i})
        fun ω hω i _ ↦ by subst hω; rfl).trans_eq <| by
          rw [cantorCoinMeasure_def, Measure.infinitePi_pi _ fun _ _ ↦ measurableSet_singleton _,
            Finset.prod_congr rfl fun _ _ ↦ fairCoin_singleton _, Finset.prod_const,
            Finset.card_range])) bot_le
  · push Not at hex
    rw [show {ω | cantorMap ω = c} = ∅ from eq_empty_iff_forall_notMem.mpr hex, measure_empty]

/-- The pushforward of `cantorCoinMeasure` under `cantorMap` into `ℝ` is mutually singular with
Lebesgue measure `volume`. -/
theorem mutuallySingular_map_cantorMap_volume :
    Measure.MutuallySingular
      (cantorCoinMeasure.map (fun ω ↦ (cantorMap ω : ℝ))) (volume : Measure ℝ) := by
  let pref (N : ℕ) (b : Fin N → Bool) : ℝ :=
    ∑ i : Fin N, if b i then (2 : ℝ) / (3 : ℝ) ^ (i.1 + 1) else 0
  let K : Set ℝ := ⋂ N : ℕ, ⋃ b : Fin N → Bool, Icc (pref N b) (pref N b + (1 : ℝ) / (3 : ℝ) ^ N)
  have hK : MeasurableSet K := .iInter fun _ ↦ .iUnion fun _ ↦ measurableSet_Icc
  refine ⟨Kᶜ, hK.compl, ?_, ?_⟩
  · rw [Measure.map_apply (f := fun ω ↦ (cantorMap ω : ℝ))
        (NNReal.continuous_coe.measurable.comp measurable_cantorMap) hK.compl,
      show (fun ω ↦ (cantorMap ω : ℝ)) ⁻¹' Kᶜ = ∅ from
      eq_empty_iff_forall_notMem.mpr fun ω hω ↦ hω <| mem_iInter.mpr fun N ↦
        mem_iUnion.mpr ⟨fun i : Fin N ↦ ω i.1, by
          dsimp only; rw [coe_cantorMap, ← (summable_cantorTerm_real ω).sum_add_tsum_nat_add N,
            show pref N (fun i : Fin N ↦ ω i.1) =
                ∑ i ∈ Finset.range N, if ω i then (2 : ℝ) / (3 : ℝ) ^ (i + 1) else 0 from
              Fin.sum_univ_eq_sum_range (fun i ↦ if ω i then (2 : ℝ) / 3 ^ (i + 1) else 0) N]
          exact ⟨le_add_of_nonneg_right (tsum_nonneg fun _ ↦ by split_ifs <;> positivity),
            add_le_add le_rfl (cantorTail_le ω N)⟩⟩, measure_empty]
  · rw [compl_compl]
    exact le_antisymm (ge_of_tendsto (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (r := 2 / 3)
        (by rw [ENNReal.div_lt_iff (Or.inl (by norm_num)) (Or.inl (by norm_num))]; norm_num))
      (.of_forall fun N ↦ (measure_mono (iInter_subset _ N)).trans <|
        (measure_iUnion_fintype_le _ _).trans_eq <| by
          rw [Finset.sum_congr rfl fun _ _ ↦ by rw [Real.volume_Icc, add_sub_cancel_left],
            Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
            Fintype.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_natCast (2 ^ N),
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
            show (((2 ^ N : ℕ) : ℝ) * ((1 : ℝ) / (3 : ℝ) ^ N)) = ((2 : ℝ) / 3) ^ N by
              rw [Nat.cast_pow, Nat.cast_ofNat, div_pow]; ring,
            ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_div_of_pos (by norm_num)]
          norm_num)) bot_le

/-- The Cantor distribution is not absolutely continuous with respect to Lebesgue measure. -/
theorem not_absolutelyContinuous_map_cantorMap_volume :
    ¬ (cantorCoinMeasure.map (fun ω ↦ (cantorMap ω : ℝ))) ≪ (volume : Measure ℝ) := fun hac ↦ by
  have h1 : (cantorCoinMeasure.map (fun ω ↦ (cantorMap ω : ℝ))) univ = 1 := by
    rw [Measure.map_apply (f := fun ω ↦ (cantorMap ω : ℝ))
      (NNReal.continuous_coe.measurable.comp measurable_cantorMap) MeasurableSet.univ,
      preimage_univ, measure_univ]
  rw [Measure.eq_zero_of_absolutelyContinuous_of_mutuallySingular hac
    mutuallySingular_map_cantorMap_volume] at h1; simp at h1

/-- Because the Cantor distribution has no atoms, `cantorMap` is not a predictable stopping time
for its own natural filtration `defaultFiltration measurable_cantorMap`. -/
theorem not_isPredictableStoppingTime_cantorMap :
    ¬ IsPredictableStoppingTime (defaultFiltration measurable_cantorMap)
        (fun ω ↦ (cantorMap ω : WithTop ℝ≥0)) := fun hpred ↦ by
  obtain ⟨c, hc⟩ := exists_ae_eq_const_of_isPredictableStoppingTime_defaultTime
    measurable_cantorMap (noAtoms_map_cantorMap 0) hpred
  exact zero_ne_one <| (noAtoms_map_cantorMap c).symm.trans <|
    (prob_compl_eq_zero_iff (measurableSet_eq_fun measurable_cantorMap measurable_const)).mp
      (ae_iff.mp hc)

/-- **Deterministic constant time witness**: the constant random time `τ ≡ 1` on any measurable
space is a predictable stopping time for `defaultFiltration measurable_const`. -/
theorem isPredictableStoppingTime_const_one_defaultFiltration :
    IsPredictableStoppingTime
      (defaultFiltration (measurable_const : Measurable fun _ : Ω ↦ (1 : ℝ≥0)))
      (fun _ : Ω ↦ ((1 : ℝ≥0) : WithTop ℝ≥0)) :=
  (isAnnouncedStoppingTime_const_nnreal _ 1).isPredictableStoppingTime

/-- For the deterministic constant time `τ ≡ 1`, choosing the compensator `A = defaultIndicator τ`
yields an identically vanishing compensated default process. -/
theorem compensatedDefaultProcess_const_one_eq_zero :
    compensatedDefaultProcess (fun _ : Ω ↦ (1 : ℝ≥0))
      (defaultIndicator (fun _ : Ω ↦ (1 : ℝ≥0))) = 0 := by
  ext t ω; rw [compensatedDefaultProcess_def]
  rcases le_total (1 : ℝ≥0) t with h | h
  · rw [min_eq_right h, defaultIndicator_of_le (τ := fun _ : Ω ↦ (1 : ℝ≥0)) h,
      defaultIndicator_of_le (τ := fun _ : Ω ↦ (1 : ℝ≥0)) le_rfl, sub_self]; rfl
  · rw [min_eq_left h, sub_self]; rfl

end MeasureTheory
