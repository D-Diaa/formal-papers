module

public import PaperLib.Probability.InteractingParticle.ExclusionStirring
public import PaperLib.Probability.FunctionalLimit.ConfigBorel
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Topology.UniformSpace.Compact

/-!
# Càdlàg Graphical Exclusion Path, Canonical Law, and Finite-Volume Convergence

Constructs the càdlàg graphical exclusion path `exclusionGraphicalPath` and its canonical
stationary probability law `exclusionGraphicalLaw` on `SkorokhodIcc T (S → Bool)`, establishes
single-time Bernoulli stationarity and the almost-sure single-bond jump structure, and proves
uniform finite-volume convergence of continuous observables, Dynkin martingales, and predictable
quadratic variations along `truncRate c (F n) → c` under standard Lean axioms.

## Main definitions

* `PaperLib.ProbabilityTheory.exclusionGraphicalPath`: càdlàg graphical exclusion path on
  `SkorokhodIcc T (S → Bool)`.
* `PaperLib.ProbabilityTheory.exclusionGraphicalLaw`: canonical stationary probability law of the
  symmetric exclusion process on `SkorokhodIcc T (S → Bool)`.

## Main results

* `PaperLib.ProbabilityTheory.measurable_exclusionGraphicalPath`: Borel measurability of the
  graphical exclusion path on countable site spaces.
* `PaperLib.ProbabilityTheory.map_eval_exclusionGraphicalLaw`: single-time Bernoulli stationarity
  of `exclusionGraphicalLaw`.
* `PaperLib.ProbabilityTheory.ae_jump_swapCoord_exclusionGraphicalLaw`: almost-sure single-bond
  jump structure of `exclusionGraphicalLaw`.
* `PaperLib.ProbabilityTheory.tendstoUniformly_continuous_exclusionGraphicalPath_truncRate`,
  `PaperLib.ProbabilityTheory.tendsto_exclusionDynkinMartingale_truncRate`,
  `PaperLib.ProbabilityTheory.tendsto_exclusionQuadVar_truncRate`: uniform finite-volume
  convergence of continuous observables, Dynkin martingales, and predictable quadratic variations.

## References

* T. E. Harris, *Additive set-valued Markov processes and graphical methods*, Ann. Probab. 6
  (1978), no. 3, 355–378. DOI: `10.1214/aop/1176995523`.
* T. M. Liggett, *Interacting Particle Systems*, Grundlehren der mathematischen Wissenschaften 276,
  Springer-Verlag, New York, 1985, Chapters I and VIII. ISBN: `978-0-387-96069-2`.
-/

public section
noncomputable section

open Filter MeasureTheory Set ProbabilityTheory
open scoped ENNReal NNReal Topology Uniformity

namespace PaperLib.ProbabilityTheory
variable {S : Type*}

private lemma dite_pos' {α : Sort*} {P : Prop} {d : Decidable P} (h : P) (f : P → α)
    (g : ¬ P → α) : @dite α P d f g = f h := by
  cases d with | isTrue _ => rfl | isFalse h' => exact absurd h h'

private lemma dite_neg' {α : Sort*} {P : Prop} {d : Decidable P} (h : ¬ P) (f : P → α)
    (g : ¬ P → α) : @dite α P d f g = g h := by
  cases d with | isTrue h' => exact absurd h' h | isFalse _ => rfl

/-! ### Part 1: Càdlàg Graphical Path, Canonical Law, Stationarity, and Single-Bond Jumps -/
section GraphicalPathAndLaw

private lemma isCadlag_stirBwd {c : S → S → ℝ} {T : ℝ} {ω : ExclusionClockSample S}
    (hω : GoodClocksOn c T ω) (η₀ : S → Bool) :
    IsCadlag (fun (t : Set.Icc (0 : ℝ) T) (x : S) ↦ η₀ (stirBwd c 0 (t : ℝ) ω x)) :=
  isCadlag_config_iff.mpr fun x ↦
    ⟨fun t ↦ tendsto_const_nhds.congr' <|
        (stirBwd_eventually_nhdsGT hω x t).mono fun _ hu ↦ by simp [hu],
     fun t ↦ ⟨η₀ (stirBwdStrict c 0 (t : ℝ) ω x), tendsto_const_nhds.congr' <|
        (stirBwd_eventually_nhdsLT hω x t).mono fun _ hu ↦ by simp [hu]⟩⟩

/-- Càdlàg graphical path `t ↦ (x ↦ η₀ (stirBwd c 0 t ω x))` on `GoodClocksOn c T ω`, and the
constant path `η₀` otherwise. -/
def exclusionGraphicalPath {T : ℝ} (c : S → S → ℝ)
    (p : (S → Bool) × ExclusionClockSample S) : SkorokhodIcc T (S → Bool) :=
  @dite (SkorokhodIcc T (S → Bool)) (GoodClocksOn c T p.2) (Classical.propDecidable _)
    (fun hω ↦ ⟨fun t x ↦ p.1 (stirBwd c 0 (t : ℝ) p.2 x), isCadlag_stirBwd hω p.1⟩)
    (fun _ ↦ SkorokhodIcc.const p.1)

/-- Pointwise evaluation of `exclusionGraphicalPath` on locally good clocks. -/
theorem exclusionGraphicalPath_apply_of_goodClocksOn {T : ℝ} (c : S → S → ℝ)
    (η₀ : S → Bool) {ω : ExclusionClockSample S} (hω : GoodClocksOn c T ω)
    (t : Set.Icc (0 : ℝ) T) (x : S) :
    exclusionGraphicalPath c (η₀, ω) t x = η₀ (stirBwd c 0 (t : ℝ) ω x) := by
  rw [exclusionGraphicalPath, dite_pos' hω]; rfl

/-- Pointwise evaluation of `exclusionGraphicalPath` on `exclusionGoodClocks c`. -/
theorem exclusionGraphicalPath_apply {T : ℝ} (c : S → S → ℝ) (η₀ : S → Bool)
    {ω : ExclusionClockSample S} (hω : ω ∈ exclusionGoodClocks c)
    (t : Set.Icc (0 : ℝ) T) (x : S) :
    exclusionGraphicalPath c (η₀, ω) t x = η₀ (stirBwd c 0 (t : ℝ) ω x) :=
  exclusionGraphicalPath_apply_of_goodClocksOn c η₀
    (goodClocksOn_of_mem_exclusionGoodClocks hω T) t x

/-- At time `0`, `exclusionGraphicalPath` recovers the initial configuration `η₀`. -/
@[simp] theorem exclusionGraphicalPath_zero {T : ℝ} (hT : 0 ≤ T) (c : S → S → ℝ)
    (η₀ : S → Bool) (ω : ExclusionClockSample S) :
    exclusionGraphicalPath c (η₀, ω) ⟨0, le_rfl, hT⟩ = η₀ := by
  by_cases hω : GoodClocksOn c T ω
  · ext x; rw [exclusionGraphicalPath_apply_of_goodClocksOn c η₀ hω, stirBwd_self]
  · rw [exclusionGraphicalPath, dite_neg' hω]; rfl

/-- Left limit of `exclusionGraphicalPath` at `t` on locally good clocks. -/
theorem tendsto_exclusionGraphicalPath_nhdsLT {T : ℝ} (c : S → S → ℝ)
    (η₀ : S → Bool) {ω : ExclusionClockSample S} (hω : GoodClocksOn c T ω)
    (t : Set.Icc (0 : ℝ) T) :
    Tendsto (fun s ↦ exclusionGraphicalPath c (η₀, ω) s) (𝓝[<] t)
      (𝓝 (fun x ↦ η₀ (stirBwdStrict c 0 (t : ℝ) ω x))) :=
  tendsto_pi_nhds.mpr fun x ↦ tendsto_const_nhds.congr' <|
    (stirBwd_eventually_nhdsLT hω x t).mono fun s hs ↦ by
      dsimp only
      rw [exclusionGraphicalPath_apply_of_goodClocksOn c η₀ hω, hs]

/-- Borel measurability of `exclusionGraphicalPath` on countable site spaces (`T > 0`). -/
theorem measurable_exclusionGraphicalPath [Countable S] {T : ℝ} (hT : 0 < T) (c : S → S → ℝ) :
    Measurable (exclusionGraphicalPath (T := T) c) :=
  SkorokhodIcc.measurable_config_of_eval hT fun t x ↦ measurable_to_countable' fun b ↦ by
    have heq : {p : (S → Bool) × ExclusionClockSample S |
        exclusionGraphicalPath (T := T) c p t x = b} =
        ((Set.univ ×ˢ {ω | GoodClocksOn c T ω}) ∩
          ⋃ y : S, ({η : S → Bool | η y = b} ×ˢ {ω | stirBwd c 0 (t : ℝ) ω x = y})) ∪
        ((Set.univ ×ˢ {ω | GoodClocksOn c T ω}ᶜ) ∩
          ({η : S → Bool | η x = b} ×ˢ Set.univ)) := by
      ext ⟨η₀, ω⟩
      simp only [Set.mem_ofPred, Set.mem_union, Set.mem_inter_iff, Set.mem_prod, Set.mem_univ,
        true_and, and_true, Set.mem_iUnion, Set.mem_compl_iff]
      by_cases hω : GoodClocksOn c T ω
      · simp only [hω, not_true_eq_false, false_and, or_false, true_and,
          exclusionGraphicalPath_apply_of_goodClocksOn c η₀ hω]
        exact ⟨fun h ↦ ⟨_, h, rfl⟩, fun ⟨_, hy, heq⟩ ↦ heq ▸ hy⟩
      · rw [exclusionGraphicalPath, dite_neg' hω]; simp [hω]
    change MeasurableSet {p : (S → Bool) × ExclusionClockSample S |
      exclusionGraphicalPath (T := T) c p t x = b}
    rw [heq]
    exact ((MeasurableSet.univ.prod (measurableSet_goodClocksOn c T)).inter
      (MeasurableSet.iUnion fun y ↦ (measurable_pi_apply y (measurableSet_singleton b)).prod
        (measurableSet_stirBwd_eq c 0 (t : ℝ) x y))).union
      ((MeasurableSet.univ.prod (measurableSet_goodClocksOn c T).compl).inter
        ((measurable_pi_apply x (measurableSet_singleton b)).prod MeasurableSet.univ))

/-- Canonical stationary probability law of the symmetric exclusion process on `SkorokhodIcc`. -/
def exclusionGraphicalLaw [Countable S] {T : ℝ} (hT : 0 < T) (b : unitInterval) (c : S → S → ℝ) :
    ProbabilityMeasure (SkorokhodIcc T (S → Bool)) :=
  ⟨((bernoulliHomMeasure S b).prod (exclusionClockMeasure S)).map
      (exclusionGraphicalPath (T := T) c),
    (Measure.isProbabilityMeasure_map_iff
      (measurable_exclusionGraphicalPath hT c).aemeasurable).mpr inferInstance⟩

/-- Underlying measure of `exclusionGraphicalLaw`. -/
theorem exclusionGraphicalLaw_toMeasure [Countable S] {T : ℝ} (hT : 0 < T) (b : unitInterval)
    (c : S → S → ℝ) : (exclusionGraphicalLaw hT b c).toMeasure =
      ((bernoulliHomMeasure S b).prod (exclusionClockMeasure S)).map
        (exclusionGraphicalPath (T := T) c) := by
  rw [exclusionGraphicalLaw]; rfl

private lemma measurable_eval_config_Icc [Countable S] {T : ℝ} (hT : 0 < T)
    (t : Set.Icc (0 : ℝ) T) : Measurable (fun X : SkorokhodIcc T (S → Bool) ↦ X t) := by
  rw [measurable_iff_comap_le,
    show (SkorokhodIcc.instMeasurableSpace : MeasurableSpace (SkorokhodIcc T (S → Bool))) =
      SkorokhodIcc.cylindricalMeasurableSpace T (S → Bool) from
      SkorokhodIcc.instMeasurableSpace_eq_cylindricalMeasurableSpace_config hT,
    SkorokhodIcc.cylindricalMeasurableSpace_def]
  exact le_iSup (fun s : Set.Icc (0 : ℝ) T ↦
    MeasurableSpace.comap (fun X : SkorokhodIcc T (S → Bool) ↦ X s) inferInstance) t

/-- **Single-time Bernoulli stationarity**: every single-time marginal of `exclusionGraphicalLaw`
equals `bernoulliHomMeasure S b`. -/
theorem map_eval_exclusionGraphicalLaw [Countable S] {T : ℝ} (hT : 0 < T) (b : unitInterval)
    (c : S → S → ℝ) (t : Set.Icc (0 : ℝ) T) :
    (exclusionGraphicalLaw hT b c).toMeasure.map (fun X ↦ X t) = bernoulliHomMeasure S b := by
  rw [exclusionGraphicalLaw_toMeasure,
    Measure.map_map (measurable_eval_config_Icc hT t) (measurable_exclusionGraphicalPath hT c)]
  ext A hA
  have hcomp : Measurable ((fun X : SkorokhodIcc T (S → Bool) ↦ X t) ∘
      exclusionGraphicalPath (T := T) c) :=
    (measurable_eval_config_Icc hT t).comp (measurable_exclusionGraphicalPath hT c)
  rw [Measure.map_apply hcomp hA, Measure.prod_apply_symm (hcomp hA)]
  have hslice : ∀ ω : ExclusionClockSample S, bernoulliHomMeasure S b
      ((fun η₀ ↦ (η₀, ω)) ⁻¹' (((fun X ↦ X t) ∘ exclusionGraphicalPath (T := T) c) ⁻¹' A)) =
      bernoulliHomMeasure S b A := by
    intro ω
    change bernoulliHomMeasure S b
      ((fun η₀ ↦ exclusionGraphicalPath c (η₀, ω) t) ⁻¹' A) = bernoulliHomMeasure S b A
    by_cases hω : GoodClocksOn c T ω
    · let e : S ≃ S :=
        Equiv.ofBijective (stirBwd c 0 (t : ℝ) ω) (bijective_stirBwd c 0 (t : ℝ) ω)
      have hφ : (fun η₀ : S → Bool ↦ exclusionGraphicalPath c (η₀, ω) t) =
          MeasurableEquiv.piCongrLeft (fun _ : S ↦ Bool) e.symm := by
        ext η₀ x
        rw [exclusionGraphicalPath_apply_of_goodClocksOn c η₀ hω,
          MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
        simp [e]
      rw [hφ,
        ← Measure.map_apply (MeasurableEquiv.piCongrLeft (fun _ : S ↦ Bool) e.symm).measurable hA,
        bernoulliHomMeasure_def, map_piCongrLeft_bernoulliProdMeasure (fun _ : S ↦ b) e.symm]
    · have hφ : (fun η₀ : S → Bool ↦ exclusionGraphicalPath c (η₀, ω) t) = id := by
        ext η₀ x; rw [exclusionGraphicalPath, dite_neg' hω]; rfl
      rw [hφ]; rfl
  simp_rw [hslice, lintegral_const, measure_univ, mul_one]

private def ratIcc {T : ℝ} (hT : 0 ≤ T) : Option ℚ → Set.Icc (0 : ℝ) T
  | none => ⟨T, hT, le_rfl⟩
  | some q => clampTimeIcc hT (q : ℝ)

private lemma exists_ratIcc_btwn {T : ℝ} (hT : 0 ≤ T) {u v : ℝ} (hu : 0 ≤ u) (huv : u < v)
    (hv : v ≤ T) : ∃ r : Option ℚ, u < (ratIcc hT r : ℝ) ∧ (ratIcc hT r : ℝ) < v := by
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn huv
  refine ⟨some q, ?_, ?_⟩ <;>
    simp [ratIcc, clampTimeIcc_of_mem hT ⟨hu.trans hq1.le, hq2.le.trans hv⟩, hq1, hq2]

private lemma measurableSet_singleBondJump [Countable S] {T : ℝ} (hT : 0 < T) :
    MeasurableSet {X : SkorokhodIcc T (S → Bool) |
      ∀ (t : Set.Icc (0 : ℝ) T) (η_minus : S → Bool), (0 : ℝ) < (t : ℝ) →
        Tendsto (fun s ↦ X s) (𝓝[<] t) (𝓝 η_minus) →
          X t = η_minus ∨ ∃ u v : S, X t = swapCoord u v η_minus} := by
  classical
  let d := ratIcc hT.le
  let ev (r : Option ℚ) (z : S) (c : Bool) : Set (SkorokhodIcc T (S → Bool)) :=
    {X | X (d r) z = c}
  have hev : ∀ r z c, MeasurableSet (ev r z c) := fun r z c ↦
    ((measurable_pi_apply z).comp (measurable_eval_config_Icc hT (d r))) (measurableSet_singleton c)
  let win (x : S) (a b : Option ℚ) (X : SkorokhodIcc T (S → Bool)) : Prop :=
    (d a : ℝ) < (d b : ℝ) ∧ X (d a) x ≠ X (d b) x ∧
    ∀ r₁ r₂ : Option ℚ, d a ≤ d r₁ → d r₁ ≤ d r₂ → d r₂ ≤ d b →
      (X (d r₁) x = X (d a) x ∨ X (d r₂) x = X (d b) x)
  let hL (x : S) (a b : Option ℚ) (y : S) (c : Bool) (X : SkorokhodIcc T (S → Bool)) : Prop :=
    ∃ q : Option ℚ, d a ≤ d q ∧ d q ≤ d b ∧ X (d q) x = X (d a) x ∧
      ∀ r : Option ℚ, d q ≤ d r → d r ≤ d b → X (d r) x = X (d a) x → X (d r) y = c
  let hR (x : S) (a b : Option ℚ) (y : S) (c : Bool) (X : SkorokhodIcc T (S → Bool)) : Prop :=
    ∃ q : Option ℚ, d a ≤ d q ∧ d q ≤ d b ∧ X (d q) x = X (d b) x ∧
      ∀ r : Option ℚ, d a ≤ d r → d r ≤ d q → X (d r) x = X (d b) x → X (d r) y = c
  have hm_eq : ∀ r₁ r₂ z,
      MeasurableSet {X : SkorokhodIcc T (S → Bool) | X (d r₁) z = X (d r₂) z} :=
    fun r₁ r₂ z ↦ measurableSet_eq_fun
      ((measurable_pi_apply z).comp (measurable_eval_config_Icc hT (d r₁)))
      ((measurable_pi_apply z).comp (measurable_eval_config_Icc hT (d r₂)))
  have hm_win : ∀ x a b, MeasurableSet {X | win x a b X} := fun x a b ↦ by
    rw [show {X | win x a b X} = {X | (d a : ℝ) < (d b : ℝ)} ∩ {X | X (d a) x ≠ X (d b) x} ∩
        ⋂ r₁, ⋂ r₂, ⋂ _ : d a ≤ d r₁ ∧ d r₁ ≤ d r₂ ∧ d r₂ ≤ d b,
          ({X | X (d r₁) x = X (d a) x} ∪ {X | X (d r₂) x = X (d b) x}) by
      ext X
      simp only [win, Set.mem_ofPred, Set.mem_inter_iff, Set.mem_iInter, Set.mem_union]
      exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, h2⟩, fun r₁ r₂ ⟨ha, h12, hb⟩ ↦ h3 r₁ r₂ ha h12 hb⟩,
        fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1, h2, fun r₁ r₂ ha h12 hb ↦ h3 r₁ r₂ ⟨ha, h12, hb⟩⟩⟩]
    exact ((MeasurableSet.const _).inter (hm_eq a b x).compl).inter
      (MeasurableSet.iInter fun r₁ ↦ MeasurableSet.iInter fun r₂ ↦ MeasurableSet.iInter fun _ ↦
        (hm_eq r₁ a x).union (hm_eq r₂ b x))
  have hm_hL : ∀ x a b y c, MeasurableSet {X | hL x a b y c X} := fun x a b y c ↦ by
    rw [show {X | hL x a b y c X} = ⋃ q, ({X | d a ≤ d q ∧ d q ≤ d b} ∩
        {X | X (d q) x = X (d a) x} ∩ ⋂ r, ⋂ _ : d q ≤ d r ∧ d r ≤ d b,
          ({X | X (d r) x = X (d a) x}ᶜ ∪ ev r y c)) by
      ext X; simp only [hL, Set.mem_ofPred, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_iInter,
        Set.mem_union, Set.mem_compl_iff, ev]
      exact exists_congr fun q ↦ ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨⟨⟨h1, h2⟩, h3⟩, fun r ⟨hr1, hr2⟩ ↦
        or_iff_not_imp_left.mpr fun hne ↦ h4 r hr1 hr2 (not_not.mp hne)⟩,
        fun ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ ↦ ⟨h1, h2, h3, fun r hr1 hr2 he ↦
          (h4 r ⟨hr1, hr2⟩).resolve_left (not_not.mpr he)⟩⟩]
    exact MeasurableSet.iUnion fun q ↦ ((MeasurableSet.const _).inter (hm_eq q a x)).inter
      (MeasurableSet.iInter fun r ↦ MeasurableSet.iInter fun _ ↦
        (hm_eq r a x).compl.union (hev r y c))
  have hm_hR : ∀ x a b y c, MeasurableSet {X | hR x a b y c X} := fun x a b y c ↦ by
    rw [show {X | hR x a b y c X} = ⋃ q, ({X | d a ≤ d q ∧ d q ≤ d b} ∩
        {X | X (d q) x = X (d b) x} ∩ ⋂ r, ⋂ _ : d a ≤ d r ∧ d r ≤ d q,
          ({X | X (d r) x = X (d b) x}ᶜ ∪ ev r y c)) by
      ext X; simp only [hR, Set.mem_ofPred, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_iInter,
        Set.mem_union, Set.mem_compl_iff, ev]
      exact exists_congr fun q ↦ ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨⟨⟨h1, h2⟩, h3⟩, fun r ⟨hr1, hr2⟩ ↦
        or_iff_not_imp_left.mpr fun hne ↦ h4 r hr1 hr2 (not_not.mp hne)⟩,
        fun ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ ↦ ⟨h1, h2, h3, fun r hr1 hr2 he ↦
          (h4 r ⟨hr1, hr2⟩).resolve_left (not_not.mpr he)⟩⟩]
    exact MeasurableSet.iUnion fun q ↦ ((MeasurableSet.const _).inter (hm_eq q b x)).inter
      (MeasurableSet.iInter fun r ↦ MeasurableSet.iInter fun _ ↦
        (hm_eq r b x).compl.union (hev r y c))
  suffices hcompl : {X : SkorokhodIcc T (S → Bool) |
      ∀ (t : Set.Icc (0 : ℝ) T) (η_minus : S → Bool), (0 : ℝ) < (t : ℝ) →
        Tendsto (fun s ↦ X s) (𝓝[<] t) (𝓝 η_minus) →
          X t = η_minus ∨ ∃ u v : S, X t = swapCoord u v η_minus}ᶜ =
      ⋃ x : S, ⋃ a : Option ℚ, ⋃ b : Option ℚ, ({X | win x a b X} ∩
        ⋂ v : S, ⋃ y : S, ⋃ c₁ : Bool, ⋃ c₂ : Bool, ⋃ _ : c₁ ≠ c₂,
          ({X | hR x a b y c₁ X} ∩ {X | hL x a b (Equiv.swap x v y) c₂ X})) by
    rw [← compl_compl {X : SkorokhodIcc T (S → Bool) | _}, hcompl]
    exact (MeasurableSet.iUnion fun x ↦ MeasurableSet.iUnion fun a ↦ MeasurableSet.iUnion fun b ↦
      (hm_win x a b).inter (MeasurableSet.iInter fun v ↦ MeasurableSet.iUnion fun y ↦
        MeasurableSet.iUnion fun c₁ ↦ MeasurableSet.iUnion fun c₂ ↦ MeasurableSet.iUnion fun _ ↦
          (hm_hR x a b y c₁).inter (hm_hL x a b (Equiv.swap x v y) c₂))).compl
  ext X
  simp only [Set.mem_compl_iff, Set.mem_ofPred, not_forall, Set.mem_iUnion, Set.mem_iInter,
    Set.mem_inter_iff]
  constructor
  · rintro ⟨t, η_minus, ht0, htend, hbad⟩
    have hne : X t ≠ η_minus := fun h ↦ hbad (Or.inl h)
    obtain ⟨x, hx⟩ : ∃ x : S, X t x ≠ η_minus x := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    have hrc : ∀ᶠ u in 𝓝[>] t, X u x = X t x :=
      ((tendsto_pi_nhds.mp (X.isRightContinuous t) x).eventually
        ((isOpen_discrete {X t x}).mem_nhds rfl))
    have hlc : ∀ᶠ u in 𝓝[<] t, X u x = η_minus x :=
      ((tendsto_pi_nhds.mp htend x).eventually ((isOpen_discrete {η_minus x}).mem_nhds rfl))
    rcases (Metric.mem_nhdsWithin_iff.mp hlc) with ⟨δ₁, hδ₁, hB₁⟩
    obtain ⟨a, ha1, ha2⟩ := exists_ratIcc_btwn hT.le (le_max_left 0 ((t : ℝ) - δ₁))
      (max_lt ht0 (by linarith)) t.2.2
    have hda_lt : d a < t := ha2
    have hda_eq : ∀ u : Set.Icc (0 : ℝ) T, d a ≤ u → u < t → X u x = η_minus x := fun u hu1 hu2 ↦
      hB₁ ⟨by
        rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq,
          abs_of_neg (sub_neg.mpr (Subtype.coe_lt_coe.mpr hu2))]
        linarith [le_max_right (0 : ℝ) ((t : ℝ) - δ₁), Subtype.coe_le_coe.mpr hu1], hu2⟩
    have hXda : X (d a) x = η_minus x := hda_eq (d a) le_rfl hda_lt
    obtain ⟨b, hb_ge, hdb_eq⟩ : ∃ b : Option ℚ, t ≤ d b ∧
        ∀ u : Set.Icc (0 : ℝ) T, t ≤ u → u ≤ d b → X u x = X t x := by
      rcases t.2.2.eq_or_lt with htT | htT
      · refine ⟨none, le_of_eq (Subtype.ext htT), fun u hu1 hu2 ↦ ?_⟩
        have hut : u = t := le_antisymm
          (Subtype.coe_le_coe.mp ((Subtype.coe_le_coe.mpr hu2).trans_eq htT.symm)) hu1
        rw [hut]
      · rcases (Metric.mem_nhdsWithin_iff.mp hrc) with ⟨δ₂, hδ₂, hB₂⟩
        obtain ⟨b, hb1, hb2⟩ := exists_ratIcc_btwn hT.le t.2.1
          (lt_min htT (lt_add_of_pos_right (t : ℝ) hδ₂)) (min_le_left _ _)
        refine ⟨b, le_of_lt hb1, fun u hu1 hu2 ↦ ?_⟩
        rcases hu1.eq_or_lt with rfl | hu1'
        · rfl
        · exact hB₂ ⟨by
            rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq,
              abs_of_pos (sub_pos.mpr (Subtype.coe_lt_coe.mpr hu1'))]
            linarith [min_le_right T ((t : ℝ) + δ₂), Subtype.coe_le_coe.mpr hu2], hu1'⟩
    have hXdb : X (d b) x = X t x := hdb_eq (d b) hb_ge le_rfl
    refine ⟨x, a, b, ⟨hda_lt.trans_le hb_ge, by rw [hXda, hXdb]; exact hx.symm,
      fun r₁ r₂ hr1 hr12 hr2 ↦ ?_⟩, fun v ↦ ?_⟩
    · by_cases h1t : d r₁ < t
      · exact Or.inl ((hda_eq (d r₁) hr1 h1t).trans hXda.symm)
      · exact Or.inr ((hdb_eq (d r₂) ((not_lt.mp h1t).trans hr12) hr2).trans hXdb.symm)
    · have hneq_sw : X t ≠ swapCoord x v η_minus := fun h ↦ hbad (Or.inr ⟨x, v, h⟩)
      obtain ⟨y, hy⟩ : ∃ y : S, X t y ≠ η_minus (Equiv.swap x v y) := by
        by_contra hall; push Not at hall
        exact hneq_sw (funext fun z ↦ by rw [swapCoord_def]; exact hall z)
      refine ⟨y, X t y, η_minus (Equiv.swap x v y), hy, ?_, ?_⟩
      · rcases hb_ge.eq_or_lt with rfl | htb
        · refine ⟨b, (hda_lt.trans_le le_rfl).le, le_rfl, rfl, fun r hr1 hr2 hrx ↦ ?_⟩
          have hr_ge : d b ≤ d r := by
            by_contra hlt
            exact hx (hXdb.symm.trans (hrx.symm.trans (hda_eq (d r) hr1 (not_le.mp hlt))))
          rw [le_antisymm hr2 hr_ge]
        · rcases Metric.mem_nhdsWithin_iff.mp
              ((tendsto_pi_nhds.mp (X.isRightContinuous t) y).eventually
              ((isOpen_discrete {X t y}).mem_nhds rfl)) with ⟨δ, hδ, hB⟩
          obtain ⟨q, hq1, hq2⟩ := exists_ratIcc_btwn hT.le t.2.1
            (lt_min htb (lt_add_of_pos_right (t : ℝ) hδ)) ((min_le_left _ _).trans (d b).2.2)
          refine ⟨q, (hda_lt.trans hq1).le, (hq2.trans_le (min_le_left _ _)).le,
            (hdb_eq (d q) hq1.le (hq2.trans_le (min_le_left _ _)).le).trans hXdb.symm,
            fun r hr1 hr2 hrx ↦ ?_⟩
          have htr : t ≤ d r := by
            by_contra hlt
            exact hx (hXdb.symm.trans (hrx.symm.trans (hda_eq (d r) hr1 (not_le.mp hlt))))
          rcases htr.eq_or_lt with hteq | htlt
          · rw [← hteq]
          · exact hB ⟨by
              rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq,
                abs_of_pos (sub_pos.mpr (Subtype.coe_lt_coe.mpr htlt))]
              linarith [min_le_right (d b : ℝ) ((t : ℝ) + δ), Subtype.coe_le_coe.mpr hr2], htlt⟩
      · rcases Metric.mem_nhdsWithin_iff.mp
            ((tendsto_pi_nhds.mp htend (Equiv.swap x v y)).eventually
            ((isOpen_discrete {η_minus (Equiv.swap x v y)}).mem_nhds rfl)) with ⟨δ, hδ, hB⟩
        obtain ⟨q, hq1, hq2⟩ := exists_ratIcc_btwn hT.le
          (le_max_left 0 (max (d a : ℝ) ((t : ℝ) - δ)))
          (max_lt ht0 (max_lt hda_lt (by linarith))) t.2.2
        have haq : d a ≤ d q := (le_max_left (d a : ℝ) _).trans ((le_max_right 0 _).trans hq1.le)
        refine ⟨q, haq, (hq2.trans_le hb_ge).le, (hda_eq (d q) haq hq2).trans hXda.symm,
          fun r hr1 hr2 hrx ↦ ?_⟩
        have hrt : d r < t := by
          by_contra hge; exact hx ((hdb_eq (d r) (not_lt.mp hge) hr2).symm.trans (hrx.trans hXda))
        exact hB ⟨by
          rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq,
            abs_of_neg (sub_neg.mpr (Subtype.coe_lt_coe.mpr hrt))]
          linarith [le_max_right (d a : ℝ) ((t : ℝ) - δ),
            le_max_right (0 : ℝ) (max (d a : ℝ) ((t : ℝ) - δ)), hq1,
            Subtype.coe_le_coe.mpr hr1], hrt⟩
  · rintro ⟨x, a, b, ⟨hab, hXab, hmono⟩, hbad⟩
    let A : Set ℝ := {u | (d a : ℝ) ≤ u ∧ u ≤ (d b : ℝ) ∧ X (clampTimeIcc hT.le u) x = X (d a) x}
    have hA_ne : A.Nonempty := ⟨(d a : ℝ), le_rfl, hab.le, by simp [d]⟩
    have hA_bdd : BddAbove A := ⟨(d b : ℝ), fun _ hu ↦ hu.2.1⟩
    set t₀ := sSup A
    have hda_lt_t₀ : (d a : ℝ) < t₀ := by
      rcases Metric.mem_nhdsWithin_iff.mp
          ((tendsto_pi_nhds.mp (X.isRightContinuous (d a)) x).eventually
          ((isOpen_discrete {X (d a) x}).mem_nhds rfl)) with ⟨δ, hδ, hB⟩
      set u := (d a : ℝ) + min (δ / 2) (((d b : ℝ) - (d a : ℝ)) / 2)
      have hu1 : (d a : ℝ) < u := by
        dsimp [u]; linarith [lt_min (half_pos hδ) (half_pos (sub_pos.mpr hab))]
      have hu2 : u ≤ (d b : ℝ) := by
        dsimp [u]; linarith [min_le_right (δ / 2) (((d b : ℝ) - (d a : ℝ)) / 2)]
      have huA : u ∈ A := ⟨hu1.le, hu2, by
        have hcl : clampTimeIcc hT.le u = ⟨u, (d a).2.1.trans hu1.le, hu2.trans (d b).2.2⟩ :=
          clampTimeIcc_of_mem hT.le ⟨(d a).2.1.trans hu1.le, hu2.trans (d b).2.2⟩
        rw [hcl]
        exact hB ⟨by
          rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_of_pos (sub_pos.mpr hu1)]
          dsimp [u]; linarith [min_le_left (δ / 2) (((d b : ℝ) - (d a : ℝ)) / 2)], hu1⟩⟩
      exact hu1.trans_le (le_csSup hA_bdd huA)
    have ht₀_le : t₀ ≤ (d b : ℝ) := csSup_le hA_ne fun _ hu ↦ hu.2.1
    let t : Set.Icc (0 : ℝ) T := ⟨t₀, (d a).2.1.trans hda_lt_t₀.le, ht₀_le.trans (d b).2.2⟩
    have hrat_lt : ∀ r : Option ℚ, d a ≤ d r → d r < t → X (d r) x = X (d a) x := fun r hr1 hr2 ↦ by
      obtain ⟨u, huA, hru⟩ := exists_lt_of_lt_csSup hA_ne hr2
      have hub : u < (d b : ℝ) :=
        huA.2.1.lt_of_ne fun heq ↦ hXab (by simpa [heq] using huA.2.2.symm)
      rcases Metric.mem_nhdsWithin_iff.mp
          ((tendsto_pi_nhds.mp (X.isRightContinuous (clampTimeIcc hT.le u)) x).eventually
          ((isOpen_discrete {X (clampTimeIcc hT.le u) x}).mem_nhds rfl)) with ⟨δ, hδ, hB⟩
      have hu_mem : u ∈ Set.Icc (0 : ℝ) T := ⟨(d a).2.1.trans huA.1, huA.2.1.trans (d b).2.2⟩
      obtain ⟨r₂, hr2_1, hr2_2⟩ := exists_ratIcc_btwn hT.le hu_mem.1
        (lt_min hub (lt_add_of_pos_right u hδ)) ((min_le_left _ _).trans (d b).2.2)
      have hXr2 : X (d r₂) x = X (d a) x := (hB ⟨by
        rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, clampTimeIcc_of_mem hT.le hu_mem]
        dsimp; rw [abs_of_pos (sub_pos.mpr hr2_1)]; linarith [min_le_right (d b : ℝ) (u + δ)],
        Subtype.coe_lt_coe.mp
          (by rw [clampTimeIcc_of_mem hT.le hu_mem]; exact hr2_1)⟩).trans huA.2.2
      exact (hmono r r₂ hr1 (hru.trans hr2_1).le
        (hr2_2.trans_le (min_le_left _ _)).le).resolve_right (fun h ↦ hXab (hXr2.symm.trans h))
    have hrat_ge : ∀ r : Option ℚ, t ≤ d r → d r ≤ d b → X (d r) x = X (d b) x := fun r hr1 hr2 ↦ by
      have hgt : ∀ u : Set.Icc (0 : ℝ) T, t < u → u ≤ d b → X u x = X (d b) x := fun u hu1 hu2 ↦ by
        have hnotA : (u : ℝ) ∉ A := fun h ↦ not_le.mpr hu1 (le_csSup hA_bdd h)
        have hne_a : X u x ≠ X (d a) x :=
          fun heq ↦ hnotA ⟨(hda_lt_t₀.trans hu1).le, hu2, by simpa using heq⟩
        cases h1 : X u x <;> cases h2 : X (d a) x <;> cases h3 : X (d b) x <;> simp_all
      rcases hr1.eq_or_lt with hteq | htlt
      · rcases hr2.eq_or_lt with hbeq | hblt
        · rw [hbeq]
        · rcases Metric.mem_nhdsWithin_iff.mp
              ((tendsto_pi_nhds.mp (X.isRightContinuous (d r)) x).eventually
              ((isOpen_discrete {X (d r) x}).mem_nhds rfl)) with ⟨δ, hδ, hB⟩
          obtain ⟨q, hq1, hq2⟩ := exists_ratIcc_btwn hT.le (d r).2.1
            (lt_min hblt (lt_add_of_pos_right (d r : ℝ) hδ)) ((min_le_left _ _).trans (d b).2.2)
          exact (hB ⟨by
            rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_of_pos (sub_pos.mpr hq1)]
            linarith [min_le_right (d b : ℝ) ((d r : ℝ) + δ)], hq1⟩).symm.trans
            (hgt (d q) (hteq ▸ hq1) (hq2.trans_le (min_le_left _ _)).le)
      · exact hgt (d r) htlt hr2
    obtain ⟨η_minus, htend⟩ := X.isCadlag.2 t
    refine ⟨t, η_minus, (d a).2.1.trans_lt hda_lt_t₀, htend, ?_⟩
    have hXt_x : X t x = X (d b) x := by
      rcases ht₀_le.eq_or_lt with hteq | htlt
      · rw [show t = d b from Subtype.ext hteq]
      · rcases Metric.mem_nhdsWithin_iff.mp
            ((tendsto_pi_nhds.mp (X.isRightContinuous t) x).eventually
            ((isOpen_discrete {X t x}).mem_nhds rfl)) with ⟨δ, hδ, hB⟩
        obtain ⟨q, hq1, hq2⟩ := exists_ratIcc_btwn hT.le t.2.1
          (lt_min htlt (lt_add_of_pos_right (t : ℝ) hδ)) ((min_le_left _ _).trans (d b).2.2)
        exact (hB ⟨by
          rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_of_pos (sub_pos.mpr hq1)]
          linarith [min_le_right (d b : ℝ) ((t : ℝ) + δ)], hq1⟩).symm.trans
          (hrat_ge q hq1.le (hq2.trans_le (min_le_left _ _)).le)
    have hη_x : η_minus x = X (d a) x := by
      rcases Metric.mem_nhdsWithin_iff.mp ((tendsto_pi_nhds.mp htend x).eventually
        ((isOpen_discrete {η_minus x}).mem_nhds rfl)) with ⟨δ, hδ, hB⟩
      obtain ⟨q, hq1, hq2⟩ := exists_ratIcc_btwn hT.le (le_max_left 0 (max (d a : ℝ) (t₀ - δ)))
        (max_lt ((d a).2.1.trans_lt hda_lt_t₀) (max_lt hda_lt_t₀ (by linarith))) t.2.2
      have haq : d a ≤ d q := (le_max_left (d a : ℝ) _).trans ((le_max_right 0 _).trans hq1.le)
      exact (hB ⟨by
        rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_of_neg (sub_neg.mpr hq2)]
        linarith [le_max_right (d a : ℝ) (t₀ - δ),
          le_max_right (0 : ℝ) (max (d a : ℝ) (t₀ - δ)), hq1], hq2⟩).symm.trans
        (hrat_lt q haq hq2)
    have hR_imp : ∀ y c, hR x a b y c X → X t y = c := fun y c ⟨q, hq1, hq2, hqx, hqr⟩ ↦ by
      have htq : t ≤ d q := by
        by_contra hlt; exact hXab ((hrat_lt q hq1 (not_le.mp hlt)).symm.trans hqx)
      rcases htq.eq_or_lt with hteq | htlt
      · exact hteq ▸ hqr q hq1 le_rfl hqx
      · rcases Metric.mem_nhdsWithin_iff.mp
            ((tendsto_pi_nhds.mp (X.isRightContinuous t) y).eventually
            ((isOpen_discrete {X t y}).mem_nhds rfl)) with ⟨δ, hδ, hB⟩
        obtain ⟨r, hr1, hr2⟩ := exists_ratIcc_btwn hT.le t.2.1
          (lt_min htlt (lt_add_of_pos_right (t : ℝ) hδ)) ((min_le_left _ _).trans (d q).2.2)
        exact (hB ⟨by
          rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_of_pos (sub_pos.mpr hr1)]
          linarith [min_le_right (d q : ℝ) ((t : ℝ) + δ)], hr1⟩).symm.trans
          (hqr r (hda_lt_t₀.trans hr1).le (hr2.trans_le (min_le_left _ _)).le
            (hrat_ge r hr1.le ((hr2.trans_le (min_le_left _ _)).le.trans hq2)))
    have hL_imp : ∀ y c, hL x a b y c X → η_minus y = c := fun y c ⟨q, hq1, hq2, hqx, hqr⟩ ↦ by
      have hqt : d q < t := by
        by_contra hge; exact hXab (hqx.symm.trans (hrat_ge q (not_lt.mp hge) hq2))
      rcases Metric.mem_nhdsWithin_iff.mp ((tendsto_pi_nhds.mp htend y).eventually
        ((isOpen_discrete {η_minus y}).mem_nhds rfl)) with ⟨δ, hδ, hB⟩
      obtain ⟨r, hr1, hr2⟩ := exists_ratIcc_btwn hT.le (le_max_left 0 (max (d q : ℝ) (t₀ - δ)))
        (max_lt ((d a).2.1.trans_lt hda_lt_t₀) (max_lt hqt (by linarith))) t.2.2
      have hqr_le : d q ≤ d r := (le_max_left (d q : ℝ) _).trans ((le_max_right 0 _).trans hr1.le)
      exact (hB ⟨by
        rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_of_neg (sub_neg.mpr hr2)]
        linarith [le_max_right (d q : ℝ) (t₀ - δ),
          le_max_right (0 : ℝ) (max (d q : ℝ) (t₀ - δ)), hr1], hr2⟩).symm.trans
        (hqr r hqr_le (hr2.le.trans ht₀_le) (hrat_lt r (hq1.trans hqr_le) hr2))
    rintro (heq | ⟨u, v, heq⟩)
    · exact hXab (hη_x.symm.trans ((congrFun heq x).symm.trans hXt_x))
    · have hxu_or_xv : x = u ∨ x = v := by
        by_contra hne; push Not at hne
        exact hXab (hη_x.symm.trans ((swapCoord_of_ne η_minus hne.1 hne.2).symm.trans
          ((congrFun heq x).symm.trans hXt_x)))
      have hsw : ∃ v' : S, X t = swapCoord x v' η_minus := by
        rcases hxu_or_xv with rfl | rfl
        · exact ⟨v, heq⟩
        · exact ⟨u, heq.trans (swapCoord_comm u x η_minus)⟩
      obtain ⟨v', hv'⟩ := hsw
      obtain ⟨y, c₁, c₂, hcne, hc1, hc2⟩ := hbad v'
      have hvy : X t y = η_minus (Equiv.swap x v' y) := by
        rw [hv', swapCoord_def]; rfl
      exact hcne ((hR_imp y c₁ hc1).symm.trans (hvy.trans (hL_imp _ c₂ hc2)))

/-- **Almost-sure single-bond jump structure**: almost surely under `exclusionGraphicalLaw`, every
discontinuity of `X` at `t > 0` is a single-bond coordinate swap. -/
theorem ae_jump_swapCoord_exclusionGraphicalLaw [Countable S] {T : ℝ} (hT : 0 < T)
    (b : unitInterval) {c : S → S → ℝ} (hc : IsSymmetricExclusionRate c) :
    ∀ᵐ X ∂(exclusionGraphicalLaw hT b c).toMeasure,
      ∀ (t : Set.Icc (0 : ℝ) T) (η_minus : S → Bool), (0 : ℝ) < (t : ℝ) →
        Tendsto (fun s ↦ X s) (𝓝[<] t) (𝓝 η_minus) →
          X t = η_minus ∨ ∃ u v : S, X t = swapCoord u v η_minus := by
  rw [exclusionGraphicalLaw_toMeasure,
    ae_map_iff (measurable_exclusionGraphicalPath hT c).aemeasurable
      (measurableSet_singleBondJump hT)]
  have hae_good : ∀ᵐ p : (S → Bool) × ExclusionClockSample S
      ∂(bernoulliHomMeasure S b).prod (exclusionClockMeasure S), p.2 ∈ exclusionGoodClocks c :=
    QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd (ae_mem_exclusionGoodClocks hc)
  filter_upwards [hae_good] with ⟨η₀, ω⟩ hω_glob t η_minus ht htend
  have hω := goodClocksOn_of_mem_exclusionGoodClocks hω_glob T
  have : (𝓝[<] t).NeBot := nhdsLT_icc_neBot_of_pos ht
  have hη : η_minus = fun x ↦ η₀ (stirBwdStrict c 0 (t : ℝ) ω x) :=
    tendsto_nhds_unique htend (tendsto_exclusionGraphicalPath_nhdsLT c η₀ hω t)
  rcases stirBwd_jump_eq_or_swap hω ht t.2.2 with hsame | ⟨u, v, hsw⟩
  · refine Or.inl (funext fun x ↦ ?_)
    rw [exclusionGraphicalPath_apply_of_goodClocksOn c η₀ hω, hη, hsame x]
  · refine Or.inr ⟨u, v, funext fun x ↦ ?_⟩
    rw [exclusionGraphicalPath_apply_of_goodClocksOn c η₀ hω, hη, hsw x, swapCoord_def]
    rfl

end GraphicalPathAndLaw

/-! ### Part 2: Uniform Finite-Volume Convergence of Continuous Observables and Dynkin Maps -/
section FiniteVolumeConvergence

/-- Uniform convergence on `[0, T]` of continuous observables along `truncRate c (F n) → c`. -/
theorem tendstoUniformly_continuous_exclusionGraphicalPath_truncRate {c : S → S → ℝ}
    {F : ℕ → Finset S} (hmono : Monotone F) (hexh : ∀ x : S, ∃ n, x ∈ F n) {T : ℝ}
    (η₀ : S → Bool) {ω : ExclusionClockSample S} (hω : ω ∈ exclusionGoodClocks c)
    {f : (S → Bool) → ℝ} (hf : Continuous f) :
    TendstoUniformly
      (fun n (t : Set.Icc (0 : ℝ) T) ↦ f (exclusionGraphicalPath (truncRate c (F n)) (η₀, ω) t))
      (fun t ↦ f (exclusionGraphicalPath c (η₀, ω) t)) atTop := by
  classical
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  have huc := CompactSpace.uniformContinuous_of_continuous hf
  have hent : {p : (S → Bool) × (S → Bool) | dist (f p.1) (f p.2) < ε} ∈ 𝓤 (S → Bool) :=
    huc (Metric.dist_mem_uniformity hε)
  rw [Pi.uniformity, Filter.mem_iInf] at hent
  rcases hent with ⟨G, hGfin, U, hU, hsub⟩
  have hG : ∃ G₀ : Finset S, ∀ η₁ η₂ : S → Bool, (∀ x ∈ G₀, η₁ x = η₂ x) →
      dist (f η₁) (f η₂) < ε := by
    refine ⟨hGfin.toFinset, fun η₁ η₂ heq ↦ ?_⟩
    change (η₁, η₂) ∈ {p : (S → Bool) × (S → Bool) | dist (f p.1) (f p.2) < ε}
    rw [hsub, Set.mem_iInter]
    rintro ⟨x, hx⟩
    have hxU := hU ⟨x, hx⟩
    rw [Filter.mem_comap] at hxU
    rcases hxU with ⟨V, hV, hVsub⟩
    exact hVsub (by
      change (η₁ x, η₂ x) ∈ V
      rw [heq x (hGfin.mem_toFinset.mpr hx)]
      exact refl_mem_uniformity hV)
  obtain ⟨G₀, hG₀⟩ := hG
  choose Nx hNx using fun x : S ↦ exists_stabilize_stirBwd_truncRate hmono hexh hω x (T := T)
  refine Filter.eventually_atTop.mpr ⟨G₀.sup Nx, fun n hn t ↦ hG₀ _ _ fun x hx ↦ ?_⟩
  rw [exclusionGraphicalPath_apply c η₀ hω,
    exclusionGraphicalPath_apply (truncRate c (F n)) η₀
      (exclusionGoodClocks_subset_truncRate c (F n) hω),
    hNx x n ((Finset.le_sup hx).trans hn) (t : ℝ) t.2]

/-- Pointwise convergence of continuous observables along `truncRate c (F n) → c`. -/
theorem tendsto_continuous_exclusionGraphicalPath_truncRate {c : S → S → ℝ}
    {F : ℕ → Finset S} (hmono : Monotone F) (hexh : ∀ x : S, ∃ n, x ∈ F n) {T : ℝ}
    (η₀ : S → Bool) {ω : ExclusionClockSample S} (hω : ω ∈ exclusionGoodClocks c)
    {f : (S → Bool) → ℝ} (hf : Continuous f) (t : Set.Icc (0 : ℝ) T) :
    Tendsto (fun n ↦ f (exclusionGraphicalPath (truncRate c (F n)) (η₀, ω) t)) atTop
      (𝓝 (f (exclusionGraphicalPath c (η₀, ω) t))) :=
  (tendstoUniformly_continuous_exclusionGraphicalPath_truncRate hmono hexh η₀ hω hf).tendsto_at t

private lemma measurable_clamp_exclusionGraphicalPath {T : ℝ} (hT : 0 ≤ T) (c : S → S → ℝ)
    (η₀ : S → Bool) {ω : ExclusionClockSample S} (hω : GoodClocksOn c T ω) :
    Measurable fun s : ℝ ↦ exclusionGraphicalPath c (η₀, ω) (clampTimeIcc hT s) := by
  refine measurable_pi_iff.mpr fun x ↦ measurable_to_countable' fun b ↦ ?_
  let A : Set ℝ := {s : ℝ | exclusionGraphicalPath c (η₀, ω) (clampTimeIcc hT s) x = b}
  let E : Set ℝ := (Prod.snd '' {q : (S × S) × ℝ |
    IsIncidentTo q.1 x ∧ 0 < q.2 ∧ q.2 ≤ T ∧ HasExclusionRing c q.1 q.2 ω}) ∪ {0, T}
  have hω' := hω
  rw [goodClocksOn_def] at hω'
  have hEfin : E.Finite := ((hω'.2.1 x).image Prod.snd).union (Set.toFinite _)
  have hopen : IsOpen (A ∩ Eᶜ) := Metric.isOpen_iff.mpr fun s ⟨hsA, hsE⟩ ↦ by
    obtain ⟨δ, hδ, hB⟩ := Metric.isOpen_iff.mp hEfin.isClosed.isOpen_compl s hsE
    by_cases h0 : s < 0
    · refine ⟨min δ (-s), lt_min hδ (neg_pos.mpr h0), fun u hu ↦
        ⟨?_, hB (Metric.ball_subset_ball (min_le_left _ _) hu)⟩⟩
      have hu0 : u < 0 := by
        rw [Metric.mem_ball, Real.dist_eq] at hu
        linarith [(abs_lt.mp (hu.trans_le (min_le_right _ _))).2]
      have hcl : clampTimeIcc hT u = clampTimeIcc hT s := Subtype.ext (by
        simp [coe_clampTimeIcc, min_eq_right (hu0.le.trans hT), min_eq_right (h0.le.trans hT),
          max_eq_left hu0.le, max_eq_left h0.le])
      simpa [A, hcl] using hsA
    · by_cases hT' : T < s
      · refine ⟨min δ (s - T), lt_min hδ (sub_pos.mpr hT'), fun u hu ↦
          ⟨?_, hB (Metric.ball_subset_ball (min_le_left _ _) hu)⟩⟩
        have huT : T < u := by
          rw [Metric.mem_ball, Real.dist_eq] at hu
          linarith [(abs_lt.mp (hu.trans_le (min_le_right _ _))).1]
        have hcl : clampTimeIcc hT u = clampTimeIcc hT s := Subtype.ext (by
          simp [coe_clampTimeIcc, min_eq_left huT.le, min_eq_left hT'.le, max_eq_right hT])
        simpa [A, hcl] using hsA
      · have hs0 : 0 < s := (not_lt.mp h0).lt_of_ne' fun h ↦ hsE (Or.inr (Or.inl h))
        have hsT : s < T := (not_lt.mp hT').lt_of_ne fun h ↦ hsE (Or.inr (Or.inr h))
        refine ⟨min δ (min s (T - s)), lt_min hδ (lt_min hs0 (sub_pos.mpr hsT)), fun u hu ↦
          ⟨?_, hB (Metric.ball_subset_ball (min_le_left _ _) hu)⟩⟩
        rw [Metric.mem_ball, Real.dist_eq] at hu
        have hu_abs := abs_lt.mp (hu.trans_le (min_le_right _ _))
        have hu0 : 0 < u := by linarith [min_le_left s (T - s)]
        have huT : u < T := by linarith [min_le_right s (T - s)]
        have hno_ring : ∀ a b' : ℝ, min s u ≤ a → b' ≤ max s u → a ≤ b' →
            ∀ p τ, a < τ → τ ≤ b' → IsIncidentTo p x → ¬ HasExclusionRing c p τ ω :=
          fun a b' ha hb' _ p τ h1 h2 hi hr ↦
            hB (show τ ∈ Metric.ball s δ by
              rw [Metric.mem_ball, Real.dist_eq]
              have hsu : |u - s| < δ := hu.trans_le (min_le_left _ _)
              have h1' : min s u < τ := ha.trans_lt h1
              have h2' : τ ≤ max s u := h2.trans hb'
              rcases le_total s u with hle | hle
              · rw [min_eq_left hle] at h1'; rw [max_eq_right hle] at h2'
                rw [abs_of_pos (sub_pos.mpr h1')]
                rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hsu; linarith
              · rw [min_eq_right hle] at h1'; rw [max_eq_left hle] at h2'
                rw [abs_of_nonpos (sub_nonpos.mpr h2')]
                rw [abs_of_nonpos (sub_nonpos.mpr hle)] at hsu; linarith)
              (Or.inl ⟨(p, τ), ⟨hi, (lt_min hs0 hu0).trans (ha.trans_lt h1),
                (h2.trans hb').trans (max_le hsT.le huT.le), hr⟩, rfl⟩)
        have hst_eq : stirBwd c 0 u ω x = stirBwd c 0 s ω x := by
          rcases le_total s u with hle | hle
          · rw [stirBwd_cocycle_of_goodClocksOn (hω.mono huT.le) le_rfl hs0.le hle x,
              stirBwd_eq_of_no_ring (hno_ring s u (min_le_left _ _) (le_max_right _ _) hle)]
          · rw [stirBwd_cocycle_of_goodClocksOn (hω.mono hsT.le) le_rfl hu0.le hle x,
              stirBwd_eq_of_no_ring (hno_ring u s (min_le_right _ _) (le_max_left _ _) hle)]
        simp only [A, Set.mem_ofPred, exclusionGraphicalPath_apply_of_goodClocksOn c η₀ hω,
          coe_clampTimeIcc, min_eq_right huT.le, max_eq_right hu0.le, min_eq_right hsT.le,
          max_eq_right hs0.le] at hsA ⊢
        rwa [hst_eq]
  change MeasurableSet A
  rw [show A = (A ∩ Eᶜ) ∪ (A ∩ E) from
    (Set.inter_union_compl A E).symm.trans (by rw [Set.union_comm])]
  exact hopen.measurableSet.union (hEfin.subset Set.inter_subset_right).measurableSet

private lemma countable_of_exhaustion {F : ℕ → Finset S} (hexh : ∀ x : S, ∃ n, x ∈ F n) :
    Countable S :=
  Set.countable_univ_iff.mp <| (Set.countable_iUnion fun n ↦ (F n).countable_toSet).mono
    fun x _ ↦ let ⟨n, hn⟩ := hexh x; Set.mem_iUnion.mpr ⟨n, hn⟩

/-- Convergence of the Dynkin martingale functional along `truncRate c (F n) → c`. -/
theorem tendsto_exclusionDynkinMartingale_truncRate {c : S → S → ℝ}
    (hc : IsSymmetricExclusionRate c) {F : ℕ → Finset S} (hmono : Monotone F)
    (hexh : ∀ x : S, ∃ n, x ∈ F n) {T : ℝ} (hT : 0 ≤ T) (b : ℝ) {w : S → ℝ} (hw : Summable w)
    (η₀ : S → Bool) {ω : ExclusionClockSample S} (hω : ω ∈ exclusionGoodClocks c)
    (t : Set.Icc (0 : ℝ) T) :
    Tendsto (fun n ↦ exclusionDynkinMartingale hT (truncRate c (F n)) b w t
        (exclusionGraphicalPath (truncRate c (F n)) (η₀, ω))) atTop
      (𝓝 (exclusionDynkinMartingale hT c b w t (exclusionGraphicalPath c (η₀, ω)))) := by
  have : Countable S := countable_of_exhaustion hexh
  simp_rw [exclusionDynkinMartingale_def, intervalIntegral.integral_of_le t.2.1]
  refine ((tendsto_continuous_exclusionGraphicalPath_truncRate hmono hexh η₀ hω
      (continuous_exclusionField hw) t).sub
    (tendsto_continuous_exclusionGraphicalPath_truncRate hmono hexh η₀ hω
      (continuous_exclusionField hw) ⟨0, le_rfl, hT⟩)).sub ?_
  have hprod := summable_prod_rate_mul_abs_sub hc hw
  let C : ℝ := (1 + |b|) * ∑' p : S × S, c p.1 p.2 * |w p.2 - w p.1|
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ C) (fun n ↦ ?_)
    (integrableOn_const (hs := measure_Ioc_lt_top.ne)) (fun n ↦ .of_forall fun s ↦ ?_)
    (.of_forall fun s ↦ ?_)
  · exact ((measurable_exclusionField (summable_exclusionDriftWeight
      (isSymmetricExclusionRate_truncRate hc (F n)) hw)).comp
      (measurable_clamp_exclusionGraphicalPath hT (truncRate c (F n)) η₀
        (goodClocksOn_truncRate
          (goodClocksOn_of_mem_exclusionGoodClocks hω T) (F n)))).aestronglyMeasurable
  · rw [Real.norm_eq_abs]
    have hcn := isSymmetricExclusionRate_truncRate hc (F n)
    refine (abs_exclusionField_le (summable_exclusionDriftWeight hcn hw) _).trans
      (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have hle_row : ∀ x : S, |exclusionDriftWeight (truncRate c (F n)) w x| ≤
        ∑' y : S, c x y * |w y - w x| := fun x ↦ by
      rw [exclusionDriftWeight_def, ← Real.norm_eq_abs]
      refine (norm_tsum_le_tsum_norm (summable_rate_mul_sub hcn hw x).norm).trans
        (Summable.tsum_le_tsum (fun y ↦ ?_) (summable_rate_mul_sub hcn hw x).norm
          (hprod.prod_factor x))
      classical
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hcn.nonneg x y)]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      by_cases h : x ∈ F n ∧ y ∈ F n <;> simp [truncRate_def, h, hc.nonneg x y]
    exact (Summable.tsum_le_tsum hle_row (summable_exclusionDriftWeight hcn hw).abs
      hprod.prod).trans_eq (hprod.tsum_prod' fun x ↦ hprod.prod_factor x).symm
  · simp_rw [exclusionField_def]
    refine tendsto_tsum_of_dominated_convergence
      (bound := fun x ↦ (1 + |b|) * ∑' y, c x y * |w y - w x|)
      (hprod.prod.mul_left (1 + |b|)) (fun x ↦ ?_) (Eventually.of_forall fun n x ↦ ?_)
    · have hdrift : Tendsto (fun n ↦ exclusionDriftWeight (truncRate c (F n)) w x) atTop
          (𝓝 (exclusionDriftWeight c w x)) := by
        simp_rw [exclusionDriftWeight_def]
        refine tendsto_tsum_of_dominated_convergence (hprod.prod_factor x) (fun y ↦ ?_)
          (Eventually.of_forall fun n y ↦ ?_)
        · obtain ⟨nx, hnx⟩ := hexh x; obtain ⟨ny, hny⟩ := hexh y
          refine tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨max nx ny, fun n hn ↦ ?_⟩)
          classical
          have hmem : x ∈ F n ∧ y ∈ F n :=
            ⟨hmono ((le_max_left _ _).trans hn) hnx, hmono ((le_max_right _ _).trans hn) hny⟩
          simp [truncRate_def, hmem]
        · classical
          have hcn := isSymmetricExclusionRate_truncRate hc (F n)
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hcn.nonneg x y)]
          refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          by_cases h : x ∈ F n ∧ y ∈ F n <;> simp [truncRate_def, h, hc.nonneg x y]
      have hocc : Tendsto (fun n ↦ occInd (exclusionGraphicalPath (truncRate c (F n)) (η₀, ω)
            (clampTimeIcc hT s) x) - b) atTop
          (𝓝 (occInd (exclusionGraphicalPath c (η₀, ω) (clampTimeIcc hT s) x) - b)) := by
        obtain ⟨N, hN⟩ := exists_stabilize_stirBwd_truncRate hmono hexh hω x (T := T)
        refine tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)
        dsimp only
        rw [exclusionGraphicalPath_apply (truncRate c (F n)) η₀
            (exclusionGoodClocks_subset_truncRate c (F n) hω),
          exclusionGraphicalPath_apply c η₀ hω, hN n hn _ (clampTimeIcc hT s).2]
      exact hdrift.mul hocc
    · have hcn := isSymmetricExclusionRate_truncRate hc (F n)
      rw [Real.norm_eq_abs, abs_mul, mul_comm (1 + |b|)]
      refine mul_le_mul ?_ ?_ (abs_nonneg _)
        (tsum_nonneg fun y ↦ mul_nonneg (hc.nonneg x y) (abs_nonneg _))
      · rw [exclusionDriftWeight_def, ← Real.norm_eq_abs]
        refine (norm_tsum_le_tsum_norm (summable_rate_mul_sub hcn hw x).norm).trans
          (Summable.tsum_le_tsum (fun y ↦ ?_) (summable_rate_mul_sub hcn hw x).norm
            (hprod.prod_factor x))
        classical
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hcn.nonneg x y)]
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        by_cases h : x ∈ F n ∧ y ∈ F n <;> simp [truncRate_def, h, hc.nonneg x y]
      · cases exclusionGraphicalPath (truncRate c (F n)) (η₀, ω) (clampTimeIcc hT s) x <;>
          simp only [occInd_true, occInd_false, zero_sub, abs_neg]
        · linarith
        · exact (abs_sub 1 b).trans (by simp)

/-- Convergence of the predictable quadratic-variation functional along `truncRate c (F n) → c`. -/
theorem tendsto_exclusionQuadVar_truncRate {c : S → S → ℝ}
    (hc : IsSymmetricExclusionRate c) {F : ℕ → Finset S} (hmono : Monotone F)
    (hexh : ∀ x : S, ∃ n, x ∈ F n) {T : ℝ} (hT : 0 ≤ T) {w : S → ℝ} (hw : Summable w)
    (η₀ : S → Bool) {ω : ExclusionClockSample S} (hω : ω ∈ exclusionGoodClocks c)
    (t : Set.Icc (0 : ℝ) T) :
    Tendsto (fun n ↦ exclusionQuadVar hT (truncRate c (F n)) w t
        (exclusionGraphicalPath (truncRate c (F n)) (η₀, ω))) atTop
      (𝓝 (exclusionQuadVar hT c w t (exclusionGraphicalPath c (η₀, ω)))) := by
  have : Countable S := countable_of_exhaustion hexh
  have hw2 := summable_sq_of_summable hw
  have hprod := summable_prod_rate_mul_sub_sq hc hw2
  simp_rw [exclusionQuadVar_def, intervalIntegral.integral_of_le t.2.1]
  let C : ℝ := (1 / 2 : ℝ) * ∑' p : S × S, c p.1 p.2 * (w p.2 - w p.1) ^ 2
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ C) (fun n ↦ ?_)
    (integrableOn_const (hs := measure_Ioc_lt_top.ne)) (fun n ↦ .of_forall fun s ↦ ?_)
    (.of_forall fun s ↦ ?_)
  · exact ((measurable_exclusionCarreDuChamp
      (isSymmetricExclusionRate_truncRate hc (F n)) hw2).comp
      (measurable_clamp_exclusionGraphicalPath hT (truncRate c (F n)) η₀
        (goodClocksOn_truncRate
          (goodClocksOn_of_mem_exclusionGoodClocks hω T) (F n)))).aestronglyMeasurable
  · have hcn := isSymmetricExclusionRate_truncRate hc (F n)
    rw [Real.norm_eq_abs, abs_of_nonneg (exclusionCarreDuChamp_nonneg hcn.nonneg w _)]
    refine (exclusionCarreDuChamp_le hcn hw2 _).trans
      (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    have hpn := summable_prod_rate_mul_sub_sq hcn hw2
    rw [← hpn.tsum_prod' fun x ↦ hpn.prod_factor x]
    refine Summable.tsum_le_tsum (fun p ↦ ?_) hpn hprod
    classical
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    by_cases h : p.1 ∈ F n ∧ p.2 ∈ F n <;> simp [truncRate_def, h, hc.nonneg p.1 p.2]
  · have hrew : ∀ (c' : S → S → ℝ) (hc' : IsSymmetricExclusionRate c') (η : S → Bool),
        exclusionCarreDuChamp c' w η = (1 / 2 : ℝ) * ∑' p : S × S,
          c' p.1 p.2 * ((w p.2 - w p.1) ^ 2 * (occInd (η p.2) - occInd (η p.1)) ^ 2) :=
      fun c' hc' η ↦ by
        have hs : Summable (fun p : S × S ↦
            c' p.1 p.2 * ((w p.2 - w p.1) ^ 2 * (occInd (η p.2) - occInd (η p.1)) ^ 2)) :=
          Summable.of_nonneg_of_le
            (fun p ↦ mul_nonneg (hc'.nonneg _ _) (mul_nonneg (sq_nonneg _) (sq_nonneg _)))
            (fun p ↦ by
              rw [← mul_assoc]
              have hsq : (occInd (η p.2) - occInd (η p.1)) ^ 2 ≤ 1 := by
                cases η p.2 <;> cases η p.1 <;> norm_num
              exact (mul_le_mul_of_nonneg_left hsq
                (mul_nonneg (hc'.nonneg _ _) (sq_nonneg _))).trans_eq (mul_one _))
            (summable_prod_rate_mul_sub_sq hc' hw2)
        rw [exclusionCarreDuChamp_def, hs.tsum_prod' fun x ↦ hs.prod_factor x]
    have hrew_n : ∀ n, exclusionCarreDuChamp (truncRate c (F n)) w
        (exclusionGraphicalPath (truncRate c (F n)) (η₀, ω) (clampTimeIcc hT s)) =
        (1 / 2 : ℝ) * ∑' p : S × S, truncRate c (F n) p.1 p.2 * ((w p.2 - w p.1) ^ 2 *
          (occInd (exclusionGraphicalPath (truncRate c (F n)) (η₀, ω)
              (clampTimeIcc hT s) p.2) -
           occInd (exclusionGraphicalPath (truncRate c (F n)) (η₀, ω)
              (clampTimeIcc hT s) p.1)) ^ 2) :=
      fun n ↦ hrew (truncRate c (F n)) (isSymmetricExclusionRate_truncRate hc (F n)) _
    simp_rw [hrew_n, hrew c hc _]
    refine tendsto_const_nhds.mul (tendsto_tsum_of_dominated_convergence hprod (fun p ↦ ?_)
      (Eventually.of_forall fun n p ↦ ?_))
    · obtain ⟨n1, hn1⟩ := hexh p.1; obtain ⟨n2, hn2⟩ := hexh p.2
      obtain ⟨N1, hN1⟩ := exists_stabilize_stirBwd_truncRate hmono hexh hω p.1 (T := T)
      obtain ⟨N2, hN2⟩ := exists_stabilize_stirBwd_truncRate hmono hexh hω p.2 (T := T)
      refine tendsto_const_nhds.congr'
        (Filter.eventually_atTop.mpr ⟨max (max n1 n2) (max N1 N2), fun n hn ↦ ?_⟩)
      classical
      have hmem : p.1 ∈ F n ∧ p.2 ∈ F n :=
        ⟨hmono ((le_max_left _ _).trans ((le_max_left _ _).trans hn)) hn1,
         hmono ((le_max_right _ _).trans ((le_max_left _ _).trans hn)) hn2⟩
      simp only [truncRate_def, hmem, and_self, ↓reduceIte,
        exclusionGraphicalPath_apply (truncRate c (F n)) η₀
          (exclusionGoodClocks_subset_truncRate c (F n) hω),
        exclusionGraphicalPath_apply c η₀ hω,
        hN1 n ((le_max_left _ _).trans ((le_max_right _ _).trans hn)) _ (clampTimeIcc hT s).2,
        hN2 n ((le_max_right _ _).trans ((le_max_right _ _).trans hn)) _ (clampTimeIcc hT s).2]
    · classical
      have hcn := isSymmetricExclusionRate_truncRate hc (F n)
      rw [Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (hcn.nonneg _ _) (mul_nonneg (sq_nonneg _) (sq_nonneg _))),
        ← mul_assoc]
      have hsq : (occInd (exclusionGraphicalPath (truncRate c (F n)) (η₀,
        ω) (clampTimeIcc hT s) p.2) -
          occInd (exclusionGraphicalPath (truncRate c (F n)) (η₀,
            ω) (clampTimeIcc hT s) p.1)) ^ 2 ≤ 1 := by
        cases exclusionGraphicalPath (truncRate c (F n)) (η₀, ω) (clampTimeIcc hT s) p.2 <;>
          cases exclusionGraphicalPath (truncRate c (F n)) (η₀,
            ω) (clampTimeIcc hT s) p.1 <;> norm_num
      refine (mul_le_mul_of_nonneg_left hsq (mul_nonneg (hcn.nonneg _ _) (sq_nonneg _))).trans ?_
      rw [mul_one]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      by_cases h : p.1 ∈ F n ∧ p.2 ∈ F n <;> simp [truncRate_def, h, hc.nonneg p.1 p.2]

end FiniteVolumeConvergence
end PaperLib.ProbabilityTheory
end
