module

public import PaperLib.Probability.MarkovProcess.MatrixUniformization
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Jump-Path Measure and Duhamel Recursion for Finite-State CTMCs

Constructs the ordered time simplex on `(0, T)`, the canonical jump-path space
`ProbabilityTheory.CTMCJumpPath S` with its sigma-finite Lebesgue–counting reference measure
`ProbabilityTheory.ctmcPathRefMeasure S`, extended jump times and inter-arrival summation-by-parts,
the jump-state admissibility predicate `ProbabilityTheory.JumpStatesAdmissible`, the finite-state
continuous-time Markov chain (CTMC) path density `ProbabilityTheory.ctmcPathDensity`, and the
length-stratified path mass `ProbabilityTheory.ctmcLengthMass` together with its exact Duhamel
recursion and closed-form zero- and one-jump formulas.

All theorems are proved under standard Lean axioms.

## Main declarations

* Ordered time simplex: `ProbabilityTheory.orderedTimeSimplex`,
  `ProbabilityTheory.orderedTimeSimplex_def`, `ProbabilityTheory.mem_orderedTimeSimplex_iff`,
  `ProbabilityTheory.orderedTimeSimplex_zero`, `ProbabilityTheory.measurableSet_orderedTimeSimplex`,
  `ProbabilityTheory.integral_orderedTimeSimplex_zero`,
  `ProbabilityTheory.integral_orderedTimeSimplex_succ`,
  `ProbabilityTheory.volume_real_orderedTimeSimplex`,
  `ProbabilityTheory.volume_orderedTimeSimplex`.
* Jump-path space and reference measure: `ProbabilityTheory.CTMCJumpPath`,
  `ProbabilityTheory.ctmcPathRefMeasure`, `ProbabilityTheory.ctmcPathRefMeasure_def`,
  `ProbabilityTheory.instSigmaFiniteCtmcPathRefMeasure`,
  `ProbabilityTheory.lintegral_ctmcPathRefMeasure`,
  `ProbabilityTheory.integral_ctmcPathRefMeasure`.
* Extended jump times and inter-arrival summation-by-parts:
  `ProbabilityTheory.extendedJumpTime`, `ProbabilityTheory.extendedJumpTime_def`,
  `ProbabilityTheory.extendedJumpTime_zero`, `ProbabilityTheory.extendedJumpTime_last`,
  `ProbabilityTheory.extendedJumpTime_castSucc_succ`,
  `ProbabilityTheory.jumpInterArrival`, `ProbabilityTheory.jumpInterArrival_def`,
  `ProbabilityTheory.sum_jumpInterArrival`, `ProbabilityTheory.jumpInterArrival_pos`,
  `ProbabilityTheory.jumpInterArrival_nonneg`,
  `ProbabilityTheory.neg_sum_jumpInterArrival_mul_eq`.
* Path density and length-stratified mass:
  `ProbabilityTheory.JumpStatesAdmissible`, `ProbabilityTheory.jumpStatesAdmissible_def`,
  `ProbabilityTheory.jumpStatesAdmissible_zero_iff`,
  `ProbabilityTheory.jumpStatesAdmissible_one_iff`,
  `ProbabilityTheory.ctmcPathDensity`, `ProbabilityTheory.ctmcPathDensity_def`,
  `ProbabilityTheory.ctmcPathDensity_nonneg`,
  `ProbabilityTheory.ctmcPathDensity_eq_prod_mul_exp_sum`,
  `ProbabilityTheory.ctmcPathDensity_eq_zero_of_notMem_orderedTimeSimplex`,
  `ProbabilityTheory.measurable_ctmcPathDensity`,
  `ProbabilityTheory.integrableOn_ctmcPathDensity_slice`,
  `ProbabilityTheory.integrable_ctmcPathDensity_slice`,
  `ProbabilityTheory.ctmcLengthMass`, `ProbabilityTheory.ctmcLengthMass_def`,
  `ProbabilityTheory.ctmcLengthMass_eq_integral_prod`,
  `ProbabilityTheory.ctmcLengthMass_zero`, `ProbabilityTheory.ctmcLengthMass_one`,
  `ProbabilityTheory.ctmcLengthMass_nonneg`, `ProbabilityTheory.ctmcLengthMass_succ`.
-/

public section

universe u

open MeasureTheory Finset Filter
open scoped ENNReal Matrix Topology

namespace ProbabilityTheory

/-! ### 1. Ordered Time Simplex on `(0, T)` -/

section OrderedTimeSimplex

/-- The open ordered time simplex `{t : Fin m → ℝ | 0 < t 0 < ... < t (m - 1) < T}` of
strictly increasing `m`-tuples of jump times in `(0, T)`. -/
def orderedTimeSimplex (T : ℝ) (m : ℕ) : Set (Fin m → ℝ) :=
  {t | (∀ i, 0 < t i ∧ t i < T) ∧ StrictMono t}

/-- Definitional unfolding of `orderedTimeSimplex`. -/
theorem orderedTimeSimplex_def (T : ℝ) (m : ℕ) :
    orderedTimeSimplex T m = {t | (∀ i, 0 < t i ∧ t i < T) ∧ StrictMono t} := by rfl

/-- Membership characterization for `orderedTimeSimplex`. -/
@[simp]
theorem mem_orderedTimeSimplex_iff {T : ℝ} {m : ℕ} {t : Fin m → ℝ} :
    t ∈ orderedTimeSimplex T m ↔ (∀ i, 0 < t i ∧ t i < T) ∧ StrictMono t := by rfl

/-- The `0`-dimensional ordered time simplex is the entire singleton space `Fin 0 → ℝ`. -/
@[simp]
theorem orderedTimeSimplex_zero (T : ℝ) : orderedTimeSimplex T 0 = Set.univ := by
  ext t
  simp only [mem_orderedTimeSimplex_iff, Set.mem_univ, iff_true]
  exact ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩

/-- `orderedTimeSimplex T m` is open, hence measurable in `Fin m → ℝ`. -/
theorem measurableSet_orderedTimeSimplex (T : ℝ) (m : ℕ) :
    MeasurableSet (orderedTimeSimplex T m) := by
  have heq : orderedTimeSimplex T m =
      (⋂ i : Fin m, {t : Fin m → ℝ | 0 < t i} ∩ {t : Fin m → ℝ | t i < T}) ∩
        ⋂ (i : Fin m) (j : Fin m), {t : Fin m → ℝ | i < j → t i < t j} := by
    ext t
    simp only [mem_orderedTimeSimplex_iff, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    rfl
  rw [heq]
  refine MeasurableSet.inter ?_ ?_
  · refine MeasurableSet.iInter fun i ↦ MeasurableSet.inter ?_ ?_
    · exact measurableSet_lt measurable_const (measurable_pi_apply i)
    · exact measurableSet_lt (measurable_pi_apply i) measurable_const
  · refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ ?_
    by_cases hij : i < j
    · simp only [hij, forall_true_left]
      exact measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j)
    · simp only [hij, IsEmpty.forall_iff, Set.ofPred_true, MeasurableSet.univ]

private lemma mem_orderedTimeSimplex_finSnoc_iff {T s : ℝ} {m : ℕ} {t' : Fin m → ℝ} :
    Fin.snoc (α := fun _ ↦ ℝ) t' s ∈ orderedTimeSimplex T (m + 1) ↔
      s ∈ Set.Ioo (0 : ℝ) T ∧ t' ∈ orderedTimeSimplex s m := by
  constructor
  · intro h
    have hs : s ∈ Set.Ioo (0 : ℝ) T := by
      simpa [Fin.snoc_last] using h.1 (Fin.last m)
    refine ⟨hs, fun i ↦ ⟨?_, ?_⟩, fun i j hij ↦ ?_⟩
    · simpa [Fin.snoc_castSucc] using (h.1 i.castSucc).1
    · have hlt := h.2 (Fin.castSucc_lt_last i)
      simpa [Fin.snoc_castSucc, Fin.snoc_last] using hlt
    · have hlt := h.2 (Fin.castSucc_lt_castSucc_iff.mpr hij)
      simpa [Fin.snoc_castSucc] using hlt
  · rintro ⟨hs, ht'⟩
    refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · refine Fin.lastCases ?_ (fun k ↦ ?_) i
      · simpa [Fin.snoc_last] using hs
      · simp only [Fin.snoc_castSucc]
        exact ⟨(ht'.1 k).1, (ht'.1 k).2.trans hs.2⟩
    · induction j using Fin.lastCases with
      | last =>
        induction i using Fin.lastCases with
        | last => exact (lt_irrefl _ hij).elim
        | cast k => simpa [Fin.snoc_castSucc, Fin.snoc_last] using (ht'.1 k).2
      | cast l =>
        induction i using Fin.lastCases with
        | last => exact (not_lt.mpr (Fin.le_last _) hij).elim
        | cast k =>
          have hkl : k < l := Fin.castSucc_lt_castSucc_iff.mp hij
          simpa [Fin.snoc_castSucc] using ht'.2 hkl

private lemma orderedTimeSimplex_subset_Icc_pi (T : ℝ) (m : ℕ) :
    orderedTimeSimplex T m ⊆ Set.univ.pi (fun _ : Fin m ↦ Set.Icc (0 : ℝ) (max T 0)) := by
  intro t ht i _
  exact ⟨(ht.1 i).1.le, (ht.1 i).2.le.trans (le_max_left T 0)⟩

private lemma volume_orderedTimeSimplex_lt_top (T : ℝ) (m : ℕ) :
    volume (orderedTimeSimplex T m) < ⊤ := by
  have hcomp : IsCompact (Set.univ.pi (fun _ : Fin m ↦ Set.Icc (0 : ℝ) (max T 0))) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  exact (measure_mono (orderedTimeSimplex_subset_Icc_pi T m)).trans_lt hcomp.measure_lt_top

/-- Base-dimension (`m = 0`) integral over `orderedTimeSimplex T 0`. -/
theorem integral_orderedTimeSimplex_zero (T : ℝ) (f : (Fin 0 → ℝ) → ℝ) :
    ∫ t in orderedTimeSimplex T 0, f t = f Fin.elim0 := by
  rw [orderedTimeSimplex_zero, Measure.restrict_univ]
  have hsub : f = fun _ ↦ f Fin.elim0 := by
    ext t
    congr 1
    exact Subsingleton.elim _ _
  rw [hsub, integral_const, measureReal_def, MeasureTheory.volume_pi, Measure.pi_empty_univ]
  simp

/-- **Peeling Fubini identity on `orderedTimeSimplex T (m + 1)`**: integrating an `IntegrableOn`
function over `0 < t 0 < ... < t m < T` peels off the final coordinate `s = t m ∈ (0, T)`. -/
theorem integral_orderedTimeSimplex_succ {T : ℝ} (hT : 0 ≤ T) {m : ℕ}
    {f : (Fin (m + 1) → ℝ) → ℝ} (hf : IntegrableOn f (orderedTimeSimplex T (m + 1))) :
    ∫ t in orderedTimeSimplex T (m + 1), f t =
      ∫ s in (0 : ℝ)..T, ∫ t' in orderedTimeSimplex s m, f (Fin.snoc (α := fun _ ↦ ℝ) t' s) := by
  let e : ℝ × (Fin m → ℝ) ≃ᵐ (Fin (m + 1) → ℝ) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) (Fin.last m)).symm
  have he_apply : ∀ s : ℝ, ∀ t' : Fin m → ℝ, e (s, t') = Fin.snoc (α := fun _ ↦ ℝ) t' s :=
    fun s t' ↦ by
      ext i
      refine Fin.lastCases ?_ (fun k ↦ ?_) i
      · simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
      · simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
  have hmp : MeasurePreserving e (volume.prod volume) volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) (Fin.last m)).symm
  let A : Set (ℝ × (Fin m → ℝ)) := e ⁻¹' orderedTimeSimplex T (m + 1)
  have hA_meas : MeasurableSet A :=
    (measurableSet_orderedTimeSimplex T (m + 1)).preimage e.measurable
  have hfA : IntegrableOn (fun p ↦ f (e p)) A (volume.prod volume) :=
    (hmp.integrableOn_comp_preimage e.measurableEmbedding).mpr hf
  have hpull : ∫ t in orderedTimeSimplex T (m + 1), f t =
      ∫ p in A, f (e p) ∂(volume.prod volume) :=
    (hmp.setIntegral_preimage_emb e.measurableEmbedding f (orderedTimeSimplex T (m + 1))).symm
  have hint : Integrable (A.indicator (fun p ↦ f (e p))) (volume.prod volume) :=
    hfA.integrable_indicator hA_meas
  rw [hpull, ← integral_indicator hA_meas, integral_prod _ hint]
  have hslice : ∀ s : ℝ,
      (∫ t', A.indicator (fun p ↦ f (e p)) (s, t')) =
        (Set.Ioo (0 : ℝ) T).indicator
          (fun s ↦ ∫ t' in orderedTimeSimplex s m, f (Fin.snoc (α := fun _ ↦ ℝ) t' s)) s :=
    fun s ↦ by
      by_cases hs : s ∈ Set.Ioo (0 : ℝ) T
      · have hfun : (fun t' ↦ A.indicator (fun p ↦ f (e p)) (s, t')) =
            (orderedTimeSimplex s m).indicator (fun t' ↦ f (Fin.snoc (α := fun _ ↦ ℝ) t' s)) := by
          ext t'
          have hmem : (s, t') ∈ A ↔ t' ∈ orderedTimeSimplex s m := by
            change e (s, t') ∈ orderedTimeSimplex T (m + 1) ↔ _
            rw [he_apply s t', mem_orderedTimeSimplex_finSnoc_iff]
            exact ⟨fun h ↦ h.2, fun h ↦ ⟨hs, h⟩⟩
          by_cases ht' : t' ∈ orderedTimeSimplex s m
          · simp [ht', hmem.mpr ht', he_apply]
          · simp [ht', mt hmem.mp ht']
        rw [hfun, integral_indicator (measurableSet_orderedTimeSimplex s m),
          Set.indicator_of_mem hs]
      · have hzero : ∀ t' : Fin m → ℝ, A.indicator (fun p ↦ f (e p)) (s, t') = 0 := fun t' ↦ by
          have hnotA : (s, t') ∉ A := fun hm ↦ by
            change e (s, t') ∈ orderedTimeSimplex T (m + 1) at hm
            rw [he_apply s t', mem_orderedTimeSimplex_finSnoc_iff] at hm
            exact hs hm.1
          simp [hnotA]
        simp_rw [hzero]
        rw [integral_zero, Set.indicator_of_notMem hs]
  simp_rw [hslice]
  rw [integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hT]

/-- Exact Lebesgue real volume of `orderedTimeSimplex T m`: `T ^ m / m!`. -/
theorem volume_real_orderedTimeSimplex {T : ℝ} (hT : 0 ≤ T) (m : ℕ) :
    volume.real (orderedTimeSimplex T m) = T ^ m / (m.factorial : ℝ) := by
  induction m generalizing T with
  | zero =>
    rw [orderedTimeSimplex_zero, measureReal_def, MeasureTheory.volume_pi, Measure.pi_empty_univ]
    simp
  | succ m hm =>
    have hconst : ∫ _ in orderedTimeSimplex T (m + 1), (1 : ℝ) =
        volume.real (orderedTimeSimplex T (m + 1)) := by simp
    have hint : IntegrableOn (fun _ : Fin (m + 1) → ℝ ↦ (1 : ℝ))
        (orderedTimeSimplex T (m + 1)) :=
      integrableOn_const (volume_orderedTimeSimplex_lt_top T (m + 1)).ne
    have hrec := integral_orderedTimeSimplex_succ hT hint
    rw [hconst] at hrec
    rw [hrec]
    have hcongr : ∀ s ∈ Set.uIcc (0 : ℝ) T,
        (∫ _ in orderedTimeSimplex s m, (1 : ℝ)) = s ^ m / (m.factorial : ℝ) := by
      intro s hs
      rw [Set.uIcc_of_le hT] at hs
      simpa using hm hs.1
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_div, integral_pow]
    simp only [zero_pow (Nat.succ_ne_zero m), sub_zero, Nat.factorial_succ, Nat.cast_mul,
      Nat.cast_add, Nat.cast_one]
    field_simp

/-- Exact Lebesgue volume of `orderedTimeSimplex T m`: `ENNReal.ofReal (T ^ m / m!)`. -/
theorem volume_orderedTimeSimplex {T : ℝ} (hT : 0 ≤ T) (m : ℕ) :
    volume (orderedTimeSimplex T m) = ENNReal.ofReal (T ^ m / (m.factorial : ℝ)) := by
  rw [← ENNReal.ofReal_toReal (volume_orderedTimeSimplex_lt_top T m).ne, ← measureReal_def,
    volume_real_orderedTimeSimplex hT m]

end OrderedTimeSimplex

/-! ### 2. Jump-Path Space and Reference Measure -/

section PathSpace

/-- The jump-path space of a continuous-time Markov chain on state space `S`: a path consists of
a jump count `m : ℕ`, jump times `t : Fin m → ℝ`, and post-jump states `z : Fin m → S`. -/
abbrev CTMCJumpPath (S : Type u) : Type u :=
  Σ m : ℕ, (Fin m → ℝ) × (Fin m → S)

private lemma measurable_sigmaMk {α : Type*} {β : α → Type*} [∀ a, MeasurableSpace (β a)]
    (a : α) : Measurable (Sigma.mk a : β a → Sigma β) :=
  fun _ hs ↦ MeasurableSpace.measurableSet_iInf.mp hs a

private lemma measurableEmbedding_sigmaMk {α : Type*} {β : α → Type*} [∀ a, MeasurableSpace (β a)]
    (a : α) : MeasurableEmbedding (Sigma.mk a : β a → Sigma β) where
  injective := sigma_mk_injective
  measurable := measurable_sigmaMk a
  measurableSet_image' := fun s hs ↦ by
    refine MeasurableSpace.measurableSet_iInf.mpr fun b ↦ ?_
    change MeasurableSet (Sigma.mk b ⁻¹' (Sigma.mk a '' s))
    by_cases hba : b = a
    · subst hba
      rwa [Set.preimage_image_eq _ sigma_mk_injective]
    · have hempty : Sigma.mk b ⁻¹' (Sigma.mk a '' s) = ∅ := by
        ext x
        simp only [Set.mem_preimage, Set.mem_image, Set.mem_empty_iff_false, iff_false, not_exists,
          not_and]
        intro y _ hy
        exact hba (congrArg Sigma.fst hy).symm
      rw [hempty]
      exact MeasurableSet.empty

private lemma measurable_from_sigma {α γ : Type*} {β : α → Type*} [∀ a, MeasurableSpace (β a)]
    [MeasurableSpace γ] {f : Sigma β → γ} (hf : ∀ a, Measurable fun x ↦ f ⟨a, x⟩) :
    Measurable f :=
  fun _ hs ↦ MeasurableSpace.measurableSet_iInf.mpr fun a ↦ hf a hs

/-- The canonical Lebesgue–counting reference measure on `CTMCJumpPath S`, summing
`volume × Measure.count` across all jump counts `m : ℕ`. -/
noncomputable def ctmcPathRefMeasure (S : Type u) [MeasurableSpace S] :
    Measure (CTMCJumpPath S) :=
  Measure.sum fun m : ℕ ↦
    ((volume : Measure (Fin m → ℝ)).prod (Measure.count : Measure (Fin m → S))).map (Sigma.mk m)

/-- Definitional unfolding of `ctmcPathRefMeasure`. -/
theorem ctmcPathRefMeasure_def (S : Type u) [MeasurableSpace S] :
    ctmcPathRefMeasure S =
      Measure.sum fun m : ℕ ↦
        ((volume : Measure (Fin m → ℝ)).prod (Measure.count : Measure (Fin m → S))).map
          (Sigma.mk m) := by rfl

private lemma ctmcPathRefMeasure_apply_sigma_image {S : Type u} [MeasurableSpace S]
    (m : ℕ) {A : Set ((Fin m → ℝ) × (Fin m → S))} (hA : MeasurableSet A) :
    ctmcPathRefMeasure S ((Sigma.mk m : _ → CTMCJumpPath S) '' A) =
      ((volume : Measure (Fin m → ℝ)).prod (Measure.count : Measure (Fin m → S))) A := by
  have himg : MeasurableSet ((Sigma.mk m : _ → CTMCJumpPath S) '' A) :=
    (measurableEmbedding_sigmaMk m).measurableSet_image.mpr hA
  rw [ctmcPathRefMeasure_def, Measure.sum_apply _ himg, tsum_eq_single m]
  · rw [Measure.map_apply (measurable_sigmaMk m) himg,
      Set.preimage_image_eq _ sigma_mk_injective]
  · intro k hkm
    rw [Measure.map_apply (measurable_sigmaMk k) himg]
    have hempty : (Sigma.mk k : _ → CTMCJumpPath S) ⁻¹'
        ((Sigma.mk m : _ → CTMCJumpPath S) '' A) = ∅ := by
      ext p
      simp only [Set.mem_preimage, Set.mem_image, Set.mem_empty_iff_false, iff_false, not_exists,
        not_and]
      intro q _ hq
      exact hkm (congrArg Sigma.fst hq).symm
    rw [hempty, measure_empty]

/-- On any countable discrete measurable state space `S`, `ctmcPathRefMeasure S` is sigma-finite. -/
instance instSigmaFiniteCtmcPathRefMeasure {S : Type u} [MeasurableSpace S]
    [DiscreteMeasurableSpace S] [Countable S] : SigmaFinite (ctmcPathRefMeasure S) := by
  let μ : (m : ℕ) → Measure ((Fin m → ℝ) × (Fin m → S)) := fun m ↦
    (volume : Measure (Fin m → ℝ)).prod (Measure.count : Measure (Fin m → S))
  have _ : ∀ m : ℕ, SigmaFinite (μ m) := fun _ ↦ inferInstance
  let fss : (m : ℕ) → (μ m).FiniteSpanningSetsIn {s | MeasurableSet s} := fun m ↦
    (μ m).toFiniteSpanningSetsIn
  refine ⟨⟨{
    set := fun n ↦ (Sigma.mk n.unpair.1 : _ → CTMCJumpPath S) '' (fss n.unpair.1).set n.unpair.2
    set_mem := fun _ ↦ trivial
    finite := fun n ↦ by
      rw [ctmcPathRefMeasure_apply_sigma_image _ ((fss n.unpair.1).set_mem n.unpair.2)]
      exact (fss n.unpair.1).finite n.unpair.2
    spanning := by
      ext ⟨m, p⟩
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      have hp : p ∈ ⋃ k, (fss m).set k := by rw [(fss m).spanning]; trivial
      rcases Set.mem_iUnion.mp hp with ⟨k, hk⟩
      refine ⟨Nat.pair m k, ?_⟩
      generalize hab : (Nat.pair m k).unpair = ab
      rw [Nat.unpair_pair] at hab
      subst hab
      exact ⟨p, hk, rfl⟩
  }⟩⟩

/-- Lebesgue integral decomposition with respect to `ctmcPathRefMeasure S`. -/
theorem lintegral_ctmcPathRefMeasure {S : Type u} [Fintype S] [MeasurableSpace S]
    [DiscreteMeasurableSpace S] {f : CTMCJumpPath S → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ P, f P ∂(ctmcPathRefMeasure S) =
      ∑' m : ℕ, ∑ z : Fin m → S, ∫⁻ t, f ⟨m, t, z⟩ := by
  rw [ctmcPathRefMeasure_def, lintegral_sum_measure]
  congr 1
  ext m
  rw [(measurableEmbedding_sigmaMk m).lintegral_map]
  have hfm : Measurable (fun p : (Fin m → ℝ) × (Fin m → S) ↦ f ⟨m, p⟩) :=
    hf.comp (measurable_sigmaMk m)
  rw [lintegral_prod_symm _ hfm.aemeasurable, lintegral_count, tsum_fintype]

/-- Bochner integral decomposition with respect to `ctmcPathRefMeasure S`. -/
theorem integral_ctmcPathRefMeasure {S : Type u} [Fintype S] [MeasurableSpace S]
    [DiscreteMeasurableSpace S] {f : CTMCJumpPath S → ℝ}
    (hf : Integrable f (ctmcPathRefMeasure S)) :
    ∫ P, f P ∂(ctmcPathRefMeasure S) =
      ∑' m : ℕ, ∑ z : Fin m → S, ∫ t, f ⟨m, t, z⟩ := by
  rw [ctmcPathRefMeasure_def] at hf ⊢
  rw [integral_sum_measure hf]
  congr 1
  ext m
  have hfm_map : Integrable f
      (((volume : Measure (Fin m → ℝ)).prod (Measure.count : Measure (Fin m → S))).map
        (Sigma.mk m)) :=
    hf.mono_measure (Measure.le_sum (fun k : ℕ ↦
      ((volume : Measure (Fin k → ℝ)).prod (Measure.count : Measure (Fin k → S))).map
        (Sigma.mk k)) m)
  have hfm : Integrable (fun p : (Fin m → ℝ) × (Fin m → S) ↦ f ⟨m, p⟩)
      ((volume : Measure (Fin m → ℝ)).prod (Measure.count : Measure (Fin m → S))) :=
    (measurableEmbedding_sigmaMk m).integrable_map_iff.mp hfm_map
  rw [(measurableEmbedding_sigmaMk m).integral_map, integral_prod_symm _ hfm, integral_count]

end PathSpace

/-! ### 3. Extended Jump Times, Inter-Arrival Times, and Summation-by-Parts -/

section InterArrival

/-- Extended jump-time sequence `(0, t 0, ..., t (m - 1), T) : Fin (m + 2) → ℝ` obtained by
prepending `0` and appending `T` to `t : Fin m → ℝ`. -/
def extendedJumpTime (T : ℝ) {m : ℕ} (t : Fin m → ℝ) : Fin (m + 2) → ℝ :=
  Fin.cons (α := fun _ ↦ ℝ) 0 (Fin.snoc (α := fun _ ↦ ℝ) t T)

/-- Definitional unfolding of `extendedJumpTime`. -/
theorem extendedJumpTime_def (T : ℝ) {m : ℕ} (t : Fin m → ℝ) :
    extendedJumpTime T t = Fin.cons (α := fun _ ↦ ℝ) 0 (Fin.snoc (α := fun _ ↦ ℝ) t T) := by rfl

/-- The initial extended jump time is `0`. -/
@[simp]
theorem extendedJumpTime_zero (T : ℝ) {m : ℕ} (t : Fin m → ℝ) :
    extendedJumpTime T t 0 = 0 := by rfl

/-- The terminal extended jump time is `T`. -/
@[simp]
theorem extendedJumpTime_last (T : ℝ) {m : ℕ} (t : Fin m → ℝ) :
    extendedJumpTime T t (Fin.last (m + 1)) = T := by
  rw [extendedJumpTime_def, ← Fin.succ_last, Fin.cons_succ, Fin.snoc_last]

/-- Interior extended jump times recover the jump times `t j`. -/
@[simp]
theorem extendedJumpTime_castSucc_succ (T : ℝ) {m : ℕ} (t : Fin m → ℝ) (j : Fin m) :
    extendedJumpTime T t j.castSucc.succ = t j := by
  rw [extendedJumpTime_def, Fin.cons_succ, Fin.snoc_castSucc]

/-- The `j`-th inter-arrival (sojourn) duration between consecutive extended jump times. -/
def jumpInterArrival (T : ℝ) {m : ℕ} (t : Fin m → ℝ) (j : Fin (m + 1)) : ℝ :=
  extendedJumpTime T t j.succ - extendedJumpTime T t j.castSucc

/-- Definitional unfolding of `jumpInterArrival`. -/
theorem jumpInterArrival_def (T : ℝ) {m : ℕ} (t : Fin m → ℝ) (j : Fin (m + 1)) :
    jumpInterArrival T t j =
      extendedJumpTime T t j.succ - extendedJumpTime T t j.castSucc := by rfl

private lemma fin_sum_telescoping : ∀ {n : ℕ} (g : Fin (n + 1) → ℝ),
    ∑ j : Fin n, (g j.succ - g j.castSucc) = g (Fin.last n) - g 0
  | 0, g => by simp
  | n + 1, g => by
    rw [Fin.sum_univ_castSucc]
    have hprev : ∑ i : Fin n, (g i.castSucc.succ - g i.castSucc.castSucc) =
        g (Fin.last n).castSucc - g (0 : Fin (n + 1)).castSucc := by
      have h := fin_sum_telescoping (fun i : Fin (n + 1) ↦ g i.castSucc)
      refine Eq.trans ?_ h
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [show i.castSucc.succ = i.succ.castSucc by ext; simp]
    rw [hprev]
    simp only [Fin.castSucc_zero, Fin.succ_last]
    ring

/-- The inter-arrival times over `[0, T]` telescope to the total horizon `T`. -/
theorem sum_jumpInterArrival (T : ℝ) {m : ℕ} (t : Fin m → ℝ) :
    ∑ j : Fin (m + 1), jumpInterArrival T t j = T := by
  simp only [jumpInterArrival_def]
  rw [fin_sum_telescoping, extendedJumpTime_last, extendedJumpTime_zero, sub_zero]

private lemma strictMono_extendedJumpTime {T : ℝ} (hT : 0 < T) {m : ℕ} {t : Fin m → ℝ}
    (ht : t ∈ orderedTimeSimplex T m) : StrictMono (extendedJumpTime T t) := by
  rw [extendedJumpTime_def]
  have hsnoc_pos : ∀ i : Fin (m + 1), 0 < Fin.snoc (α := fun _ ↦ ℝ) t T i := fun i ↦ by
    refine Fin.lastCases ?_ (fun k ↦ ?_) i
    · simpa [Fin.snoc_last] using hT
    · simpa [Fin.snoc_castSucc] using (ht.1 k).1
  have hsnoc_mono : StrictMono (Fin.snoc (α := fun _ ↦ ℝ) t T) := by
    intro i j hij
    induction j using Fin.lastCases with
    | last =>
      induction i using Fin.lastCases with
      | last => exact (lt_irrefl _ hij).elim
      | cast k => simpa [Fin.snoc_castSucc, Fin.snoc_last] using (ht.1 k).2
    | cast l =>
      induction i using Fin.lastCases with
      | last => exact (not_lt.mpr (Fin.le_last _) hij).elim
      | cast k => simpa [Fin.snoc_castSucc] using ht.2 (Fin.castSucc_lt_castSucc_iff.mp hij)
  intro i j hij
  induction i using Fin.cases with
  | zero =>
    induction j using Fin.cases with
    | zero => exact (lt_irrefl _ hij).elim
    | succ l => simpa [Fin.cons_zero, Fin.cons_succ] using hsnoc_pos l
  | succ k =>
    induction j using Fin.cases with
    | zero => exact (not_lt.mpr (Fin.zero_le _) hij).elim
    | succ l => simpa [Fin.cons_succ] using hsnoc_mono (Fin.succ_lt_succ_iff.mp hij)

/-- Every inter-arrival time on `orderedTimeSimplex T m` is strictly positive when `0 < T`. -/
theorem jumpInterArrival_pos {T : ℝ} (hT : 0 < T) {m : ℕ} {t : Fin m → ℝ}
    (ht : t ∈ orderedTimeSimplex T m) (j : Fin (m + 1)) :
    0 < jumpInterArrival T t j := by
  rw [jumpInterArrival_def, sub_pos]
  exact strictMono_extendedJumpTime hT ht (Fin.castSucc_lt_succ (i := j))

/-- Every inter-arrival time on `orderedTimeSimplex T m` is nonnegative when `0 ≤ T`. -/
theorem jumpInterArrival_nonneg {T : ℝ} (hT : 0 ≤ T) {m : ℕ} {t : Fin m → ℝ}
    (ht : t ∈ orderedTimeSimplex T m) (j : Fin (m + 1)) :
    0 ≤ jumpInterArrival T t j := by
  rcases hT.eq_or_lt with rfl | hpos
  · cases m with
    | zero =>
      fin_cases j
      change 0 ≤ jumpInterArrival 0 t 0
      rw [jumpInterArrival_def]
      have h0 : (0 : Fin 1).succ = Fin.last 1 := rfl
      have h1 : (0 : Fin 1).castSucc = 0 := rfl
      rw [h0, h1, extendedJumpTime_last, extendedJumpTime_zero, sub_self]
    | succ m =>
      have h0 := ht.1 0
      linarith [h0.1, h0.2]
  · exact (jumpInterArrival_pos hpos ht j).le

/-- **Discrete summation-by-parts for sojourn integrals**: rewrites the negative sojourn-weighted
sum `-∑ j, Δt_j f(s_j)` in terms of the jump times `t_j` and endpoint value `f(s_m)`. -/
theorem neg_sum_jumpInterArrival_mul_eq {S : Type u} (T : ℝ) (f : S → ℝ) (x : S)
    {m : ℕ} (t : Fin m → ℝ) (z : Fin m → S) :
    -∑ j : Fin (m + 1), jumpInterArrival T t j * f (Fin.cons (α := fun _ ↦ S) x z j) =
      (∑ j : Fin m, t j * (f (Fin.cons (α := fun _ ↦ S) x z j.succ) -
          f (Fin.cons (α := fun _ ↦ S) x z j.castSucc))) -
        T * f (Fin.cons (α := fun _ ↦ S) x z (Fin.last m)) := by
  let s : Fin (m + 1) → S := Fin.cons (α := fun _ ↦ S) x z
  have hexp : -∑ j : Fin (m + 1), jumpInterArrival T t j * f (s j) =
      (∑ j : Fin (m + 1), extendedJumpTime T t j.castSucc * f (s j)) -
        ∑ j : Fin (m + 1), extendedJumpTime T t j.succ * f (s j) := by
    simp only [jumpInterArrival_def, sub_mul, Finset.sum_sub_distrib, neg_sub]
  change -∑ j : Fin (m + 1), jumpInterArrival T t j * f (s j) =
    (∑ j : Fin m, t j * (f (s j.succ) - f (s j.castSucc))) - T * f (s (Fin.last m))
  rw [hexp]
  have h1 : ∑ j : Fin (m + 1), extendedJumpTime T t j.castSucc * f (s j) =
      ∑ j : Fin m, t j * f (s j.succ) := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.castSucc_zero, extendedJumpTime_zero, zero_mul, zero_add]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show j.succ.castSucc = j.castSucc.succ by ext; simp, extendedJumpTime_castSucc_succ]
  have h2 : ∑ j : Fin (m + 1), extendedJumpTime T t j.succ * f (s j) =
      (∑ j : Fin m, t j * f (s j.castSucc)) + T * f (s (Fin.last m)) := by
    rw [Fin.sum_univ_castSucc]
    congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [extendedJumpTime_castSucc_succ]
    · rw [Fin.succ_last, extendedJumpTime_last]
  rw [h1, h2]
  simp only [mul_sub, Finset.sum_sub_distrib]
  ring

private lemma extendedJumpTime_snoc_castSucc (T s : ℝ) {m : ℕ} (t' : Fin m → ℝ)
    (i : Fin (m + 2)) :
    extendedJumpTime T (Fin.snoc (α := fun _ ↦ ℝ) t' s) i.castSucc =
      extendedJumpTime s t' i := by
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simp
  · refine Fin.lastCases ?_ (fun k ↦ ?_) j
    · have h : (Fin.last m).succ.castSucc = (Fin.last m).castSucc.succ := by ext; simp
      rw [h, extendedJumpTime_castSucc_succ, Fin.snoc_last, Fin.succ_last, extendedJumpTime_last]
    · have h1 : k.castSucc.succ.castSucc = k.castSucc.castSucc.succ := by ext; simp
      rw [h1, extendedJumpTime_castSucc_succ, Fin.snoc_castSucc, extendedJumpTime_castSucc_succ]

private lemma jumpInterArrival_snoc_castSucc (T s : ℝ) {m : ℕ} (t' : Fin m → ℝ)
    (k : Fin (m + 1)) :
    jumpInterArrival T (Fin.snoc (α := fun _ ↦ ℝ) t' s) k.castSucc =
      jumpInterArrival s t' k := by
  rw [jumpInterArrival_def, jumpInterArrival_def]
  have h1 : k.castSucc.succ = k.succ.castSucc := by ext; simp
  rw [h1, extendedJumpTime_snoc_castSucc, extendedJumpTime_snoc_castSucc]

private lemma jumpInterArrival_snoc_last (T s : ℝ) {m : ℕ} (t' : Fin m → ℝ) :
    jumpInterArrival T (Fin.snoc (α := fun _ ↦ ℝ) t' s) (Fin.last (m + 1)) = T - s := by
  rw [jumpInterArrival_def, Fin.succ_last, extendedJumpTime_last]
  have h : (Fin.last (m + 1)).castSucc = (Fin.last m).castSucc.succ := by ext; simp
  rw [h, extendedJumpTime_castSucc_succ, Fin.snoc_last]

private lemma finCons_finSnoc_castSucc {S : Type u} (x y : S) {m : ℕ} (z' : Fin m → S)
    (k : Fin (m + 1)) :
    Fin.cons (α := fun _ ↦ S) x (Fin.snoc (α := fun _ ↦ S) z' y) k.castSucc =
      Fin.cons (α := fun _ ↦ S) x z' k := by
  refine Fin.cases ?_ (fun j ↦ ?_) k
  · simp
  · have h : j.succ.castSucc = j.castSucc.succ := by ext; simp
    rw [h, Fin.cons_succ, Fin.cons_succ, Fin.snoc_castSucc]

private lemma finCons_finSnoc_last {S : Type u} (x y : S) {m : ℕ} (z' : Fin m → S) :
    Fin.cons (α := fun _ ↦ S) x (Fin.snoc (α := fun _ ↦ S) z' y) (Fin.last (m + 1)) = y := by
  rw [← Fin.succ_last, Fin.cons_succ, Fin.snoc_last]

end InterArrival

/-! ### 4. Path Density and Length-Stratified Mass -/

section PathDensity

variable {S : Type u}

/-- A post-jump state sequence `z : Fin m → S` is admissible from `x` to `y` if every consecutive
pair in `Fin.cons x z` is distinct (no self-jumps) and the final state is `y`. -/
def JumpStatesAdmissible (x y : S) {m : ℕ} (z : Fin m → S) : Prop :=
  (∀ j : Fin m,
      Fin.cons (α := fun _ ↦ S) x z j.succ ≠ Fin.cons (α := fun _ ↦ S) x z j.castSucc) ∧
    Fin.cons (α := fun _ ↦ S) x z (Fin.last m) = y

/-- Definitional unfolding of `JumpStatesAdmissible`. -/
theorem jumpStatesAdmissible_def (x y : S) {m : ℕ} (z : Fin m → S) :
    JumpStatesAdmissible x y z ↔
      (∀ j : Fin m,
          Fin.cons (α := fun _ ↦ S) x z j.succ ≠ Fin.cons (α := fun _ ↦ S) x z j.castSucc) ∧
        Fin.cons (α := fun _ ↦ S) x z (Fin.last m) = y := by rfl

/-- Zero-jump state admissibility reduces to equality of endpoints. -/
@[simp]
theorem jumpStatesAdmissible_zero_iff (x y : S) (z : Fin 0 → S) :
    JumpStatesAdmissible x y z ↔ x = y := by
  simp [jumpStatesAdmissible_def]

/-- Single-jump state admissibility characterizes the single post-jump state. -/
theorem jumpStatesAdmissible_one_iff (x y : S) (z : Fin 1 → S) :
    JumpStatesAdmissible x y z ↔ z 0 ≠ x ∧ z 0 = y := by
  rw [jumpStatesAdmissible_def]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · simpa using h1 0
    · simpa [Fin.last] using h2
  · rintro ⟨h1, h2⟩
    refine ⟨fun j ↦ ?_, ?_⟩
    · fin_cases j
      simpa using h1
    · simpa [Fin.last] using h2

private lemma jumpStatesAdmissible_snoc_iff (x y w : S) {m : ℕ} (z' : Fin m → S) :
    JumpStatesAdmissible x y (Fin.snoc (α := fun _ ↦ S) z' w) ↔
      w = y ∧ y ≠ Fin.cons (α := fun _ ↦ S) x z' (Fin.last m) ∧
        JumpStatesAdmissible x (Fin.cons (α := fun _ ↦ S) x z' (Fin.last m)) z' := by
  rw [jumpStatesAdmissible_def, jumpStatesAdmissible_def]
  constructor
  · rintro ⟨hjump, hlast⟩
    have hwy : w = y := by simpa [finCons_finSnoc_last] using hlast
    subst hwy
    refine ⟨rfl, ?_, fun k ↦ ?_, rfl⟩
    · have h := hjump (Fin.last m)
      rw [Fin.succ_last, finCons_finSnoc_last, finCons_finSnoc_castSucc] at h
      exact h
    · have h := hjump k.castSucc
      have hk : k.castSucc.succ = k.succ.castSucc := by ext; simp
      rw [hk, finCons_finSnoc_castSucc, finCons_finSnoc_castSucc] at h
      exact h
  · rintro ⟨rfl, hne, hjump, _⟩
    refine ⟨fun j ↦ ?_, finCons_finSnoc_last x w z'⟩
    refine Fin.lastCases ?_ (fun k ↦ ?_) j
    · rw [Fin.succ_last, finCons_finSnoc_last, finCons_finSnoc_castSucc]
      exact hne
    · have hk : k.castSucc.succ = k.succ.castSucc := by ext; simp
      rw [hk, finCons_finSnoc_castSucc, finCons_finSnoc_castSucc]
      exact hjump k

variable [Fintype S] [DecidableEq S]

/-- The unnormalized CTMC jump-path density with respect to `ctmcPathRefMeasure S` for generator
`Q`, horizon `T`, initial state `x`, and terminal state `y`. -/
noncomputable def ctmcPathDensity (Q : Matrix S S ℝ) (T : ℝ) (x y : S)
    (P : CTMCJumpPath S) : ℝ := by
  classical
  exact if P.2.1 ∈ orderedTimeSimplex T P.1 ∧ JumpStatesAdmissible x y P.2.2 then
    (∏ j : Fin P.1,
      Q (Fin.cons (α := fun _ ↦ S) x P.2.2 j.castSucc)
        (Fin.cons (α := fun _ ↦ S) x P.2.2 j.succ)) *
      Real.exp (-∑ j : Fin (P.1 + 1),
        jumpInterArrival T P.2.1 j *
          Matrix.departureRate Q (Fin.cons (α := fun _ ↦ S) x P.2.2 j))
  else 0

/-- Definitional unfolding of `ctmcPathDensity`. -/
theorem ctmcPathDensity_def (Q : Matrix S S ℝ) (T : ℝ) (x y : S) (P : CTMCJumpPath S) :
    ctmcPathDensity Q T x y P =
      (by
        classical
        exact if P.2.1 ∈ orderedTimeSimplex T P.1 ∧ JumpStatesAdmissible x y P.2.2 then
          (∏ j : Fin P.1,
            Q (Fin.cons (α := fun _ ↦ S) x P.2.2 j.castSucc)
              (Fin.cons (α := fun _ ↦ S) x P.2.2 j.succ)) *
            Real.exp (-∑ j : Fin (P.1 + 1),
              jumpInterArrival T P.2.1 j *
                Matrix.departureRate Q (Fin.cons (α := fun _ ↦ S) x P.2.2 j))
        else 0) := by rfl

/-- The path density vanishes whenever the jump-time tuple lies outside `orderedTimeSimplex T m`. -/
theorem ctmcPathDensity_eq_zero_of_notMem_orderedTimeSimplex (Q : Matrix S S ℝ) (T : ℝ) (x y : S)
    {m : ℕ} {t : Fin m → ℝ} (ht : t ∉ orderedTimeSimplex T m) (z : Fin m → S) :
    ctmcPathDensity Q T x y ⟨m, t, z⟩ = 0 := by
  rw [ctmcPathDensity_def]
  simp only [ht, false_and, ↓reduceIte]

/-- When `Q` is a Markov generator, the CTMC path density is everywhere nonnegative. -/
theorem ctmcPathDensity_nonneg {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator)
    (T : ℝ) (x y : S) (P : CTMCJumpPath S) :
    0 ≤ ctmcPathDensity Q T x y P := by
  rw [ctmcPathDensity_def]
  split_ifs with h
  · refine mul_nonneg (Finset.prod_nonneg fun j _ ↦ ?_) (Real.exp_pos _).le
    exact hQ.offDiag (h.2.1 j).symm
  · exact le_rfl

/-- Summation-by-parts form of `ctmcPathDensity` on admissible paths inside
`orderedTimeSimplex T m`. -/
theorem ctmcPathDensity_eq_prod_mul_exp_sum (Q : Matrix S S ℝ) (T : ℝ) (x y : S)
    {m : ℕ} {t : Fin m → ℝ} {z : Fin m → S}
    (ht : t ∈ orderedTimeSimplex T m) (hz : JumpStatesAdmissible x y z) :
    ctmcPathDensity Q T x y ⟨m, t, z⟩ =
      (∏ j : Fin m,
        Q (Fin.cons (α := fun _ ↦ S) x z j.castSucc) (Fin.cons (α := fun _ ↦ S) x z j.succ)) *
        Real.exp ((∑ j : Fin m, t j *
          (Matrix.departureRate Q (Fin.cons (α := fun _ ↦ S) x z j.succ) -
            Matrix.departureRate Q (Fin.cons (α := fun _ ↦ S) x z j.castSucc))) -
          T * Matrix.departureRate Q y) := by
  rw [ctmcPathDensity_def]
  simp only [ht, hz, and_self, ↓reduceIte]
  rw [neg_sum_jumpInterArrival_mul_eq T (Matrix.departureRate Q) x t z, hz.2]

private lemma continuous_ctmcPathDensity_raw (Q : Matrix S S ℝ) (T : ℝ) (x : S)
    (m : ℕ) (z : Fin m → S) :
    Continuous fun t : Fin m → ℝ ↦
      (∏ j : Fin m,
        Q (Fin.cons (α := fun _ ↦ S) x z j.castSucc) (Fin.cons (α := fun _ ↦ S) x z j.succ)) *
        Real.exp (-∑ j : Fin (m + 1),
          jumpInterArrival T t j * Matrix.departureRate Q (Fin.cons (α := fun _ ↦ S) x z j)) := by
  have hext : ∀ i : Fin (m + 2), Continuous fun t : Fin m → ℝ ↦ extendedJumpTime T t i := fun i ↦ by
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simpa [extendedJumpTime_zero] using continuous_const
    · refine Fin.lastCases ?_ (fun k ↦ ?_) j
      · simpa [Fin.succ_last, extendedJumpTime_last] using continuous_const
      · simpa [extendedJumpTime_castSucc_succ] using continuous_apply k
  refine continuous_const.mul (Real.continuous_exp.comp (Continuous.neg ?_))
  refine continuous_finsetSum _ fun j _ ↦ ?_
  exact ((hext j.succ).sub (hext j.castSucc)).mul continuous_const

/-- `ctmcPathDensity Q T x y` is measurable on `CTMCJumpPath S` for discrete measurable `S`. -/
theorem measurable_ctmcPathDensity [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (Q : Matrix S S ℝ) (T : ℝ) (x y : S) :
    Measurable (ctmcPathDensity Q T x y) := by
  classical
  refine measurable_from_sigma fun m ↦ ?_
  have hmeas_set : MeasurableSet
      {p : (Fin m → ℝ) × (Fin m → S) |
        p.1 ∈ orderedTimeSimplex T m ∧ JumpStatesAdmissible x y p.2} :=
    ((measurableSet_orderedTimeSimplex T m).preimage measurable_fst).inter
      ((MeasurableSet.of_discrete
        (s := {z : Fin m → S | JumpStatesAdmissible x y z})).preimage measurable_snd)
  have hmeas_body : Measurable fun p : (Fin m → ℝ) × (Fin m → S) ↦
      (∏ j : Fin m,
        Q (Fin.cons (α := fun _ ↦ S) x p.2 j.castSucc)
          (Fin.cons (α := fun _ ↦ S) x p.2 j.succ)) *
        Real.exp (-∑ j : Fin (m + 1),
          jumpInterArrival T p.1 j *
            Matrix.departureRate Q (Fin.cons (α := fun _ ↦ S) x p.2 j)) := by
    have hsum : (fun p : (Fin m → ℝ) × (Fin m → S) ↦
        (∏ j : Fin m,
          Q (Fin.cons (α := fun _ ↦ S) x p.2 j.castSucc)
            (Fin.cons (α := fun _ ↦ S) x p.2 j.succ)) *
          Real.exp (-∑ j : Fin (m + 1),
            jumpInterArrival T p.1 j *
              Matrix.departureRate Q (Fin.cons (α := fun _ ↦ S) x p.2 j))) =
        fun p ↦ ∑ z : Fin m → S,
          if p.2 = z then
            (∏ j : Fin m,
              Q (Fin.cons (α := fun _ ↦ S) x z j.castSucc)
                (Fin.cons (α := fun _ ↦ S) x z j.succ)) *
              Real.exp (-∑ j : Fin (m + 1),
                jumpInterArrival T p.1 j *
                  Matrix.departureRate Q (Fin.cons (α := fun _ ↦ S) x z j))
          else 0 := by
      ext ⟨t, z⟩
      simp
    rw [hsum]
    refine Finset.measurable_sum Finset.univ fun z _ ↦ ?_
    exact Measurable.ite
      ((MeasurableSet.of_discrete (s := {z})).preimage measurable_snd)
      ((continuous_ctmcPathDensity_raw Q T x m z).measurable.comp measurable_fst)
      measurable_const
  change Measurable fun p : (Fin m → ℝ) × (Fin m → S) ↦ ctmcPathDensity Q T x y ⟨m, p⟩
  have hfun : (fun p : (Fin m → ℝ) × (Fin m → S) ↦ ctmcPathDensity Q T x y ⟨m, p⟩) =
      fun p ↦ if p.1 ∈ orderedTimeSimplex T m ∧ JumpStatesAdmissible x y p.2 then
        (∏ j : Fin m,
          Q (Fin.cons (α := fun _ ↦ S) x p.2 j.castSucc)
            (Fin.cons (α := fun _ ↦ S) x p.2 j.succ)) *
          Real.exp (-∑ j : Fin (m + 1),
            jumpInterArrival T p.1 j *
              Matrix.departureRate Q (Fin.cons (α := fun _ ↦ S) x p.2 j))
      else 0 := by
    ext p
    rw [ctmcPathDensity_def]
  rw [hfun]
  exact Measurable.ite hmeas_set hmeas_body measurable_const

/-- For each fixed jump count `m` and state sequence `z`, the slice `t ↦ ctmcPathDensity Q T x y
⟨m, t, z⟩` is integrable on `orderedTimeSimplex T m`. -/
theorem integrableOn_ctmcPathDensity_slice (Q : Matrix S S ℝ) (T : ℝ) (x y : S)
    (m : ℕ) (z : Fin m → S) :
    IntegrableOn (fun t : Fin m → ℝ ↦ ctmcPathDensity Q T x y ⟨m, t, z⟩)
      (orderedTimeSimplex T m) := by
  by_cases hz : JumpStatesAdmissible x y z
  · have heq : Set.EqOn (fun t : Fin m → ℝ ↦ ctmcPathDensity Q T x y ⟨m, t, z⟩)
        (fun t : Fin m → ℝ ↦
          (∏ j : Fin m,
            Q (Fin.cons (α := fun _ ↦ S) x z j.castSucc)
              (Fin.cons (α := fun _ ↦ S) x z j.succ)) *
            Real.exp (-∑ j : Fin (m + 1),
              jumpInterArrival T t j *
                Matrix.departureRate Q (Fin.cons (α := fun _ ↦ S) x z j)))
        (orderedTimeSimplex T m) := fun t ht ↦ by
      dsimp only
      rw [ctmcPathDensity_def]
      simp only [ht, hz, and_self, ↓reduceIte]
    refine IntegrableOn.congr_fun ?_ heq.symm (measurableSet_orderedTimeSimplex T m)
    have hcomp : IsCompact (Set.univ.pi (fun _ : Fin m ↦ Set.Icc (0 : ℝ) (max T 0))) :=
      isCompact_univ_pi fun _ ↦ isCompact_Icc
    exact ((continuous_ctmcPathDensity_raw Q T x m z).continuousOn.integrableOn_compact
      hcomp).mono_set (orderedTimeSimplex_subset_Icc_pi T m)
  · have hzero : Set.EqOn (fun t : Fin m → ℝ ↦ ctmcPathDensity Q T x y ⟨m, t, z⟩)
        (fun _ ↦ (0 : ℝ)) (orderedTimeSimplex T m) := fun t _ ↦ by
      dsimp only
      rw [ctmcPathDensity_def]
      simp only [hz, and_false, ↓reduceIte]
    exact integrableOn_zero.congr_fun hzero.symm (measurableSet_orderedTimeSimplex T m)

/-- For each fixed jump count `m` and state sequence `z`, the slice `t ↦ ctmcPathDensity Q T x y
⟨m, t, z⟩` is globally integrable on `Fin m → ℝ`. -/
theorem integrable_ctmcPathDensity_slice (Q : Matrix S S ℝ) (T : ℝ) (x y : S)
    (m : ℕ) (z : Fin m → S) :
    Integrable (fun t : Fin m → ℝ ↦ ctmcPathDensity Q T x y ⟨m, t, z⟩) := by
  have hind : (fun t : Fin m → ℝ ↦ ctmcPathDensity Q T x y ⟨m, t, z⟩) =
      (orderedTimeSimplex T m).indicator
        (fun t : Fin m → ℝ ↦ ctmcPathDensity Q T x y ⟨m, t, z⟩) := by
    ext t
    by_cases ht : t ∈ orderedTimeSimplex T m
    · simp [ht]
    · simp only [Set.indicator_of_notMem ht]
      exact ctmcPathDensity_eq_zero_of_notMem_orderedTimeSimplex Q T x y ht z
  rw [hind]
  exact (integrableOn_ctmcPathDensity_slice Q T x y m z).integrable_indicator
    (measurableSet_orderedTimeSimplex T m)

/-- The `m`-jump length-stratified path mass from `x` to `y` over `[0, T]`. -/
noncomputable def ctmcLengthMass (Q : Matrix S S ℝ) (T : ℝ) (x y : S) (m : ℕ) : ℝ :=
  ∑ z : Fin m → S, ∫ t in orderedTimeSimplex T m, ctmcPathDensity Q T x y ⟨m, t, z⟩

/-- Definitional unfolding of `ctmcLengthMass`. -/
theorem ctmcLengthMass_def (Q : Matrix S S ℝ) (T : ℝ) (x y : S) (m : ℕ) :
    ctmcLengthMass Q T x y m =
      ∑ z : Fin m → S, ∫ t in orderedTimeSimplex T m, ctmcPathDensity Q T x y ⟨m, t, z⟩ := by rfl

/-- `ctmcLengthMass Q T x y m` equals the `m`-th fiber integral against `volume × Measure.count`. -/
theorem ctmcLengthMass_eq_integral_prod [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (Q : Matrix S S ℝ) (T : ℝ) (x y : S) (m : ℕ) :
    ctmcLengthMass Q T x y m =
      ∫ p, ctmcPathDensity Q T x y ⟨m, p⟩
        ∂((volume : Measure (Fin m → ℝ)).prod (Measure.count : Measure (Fin m → S))) := by
  have hslice_eq : ∀ z : Fin m → S,
      (∫ t in orderedTimeSimplex T m, ctmcPathDensity Q T x y ⟨m, t, z⟩) =
        ∫ t, ctmcPathDensity Q T x y ⟨m, t, z⟩ := fun z ↦ by
    rw [← integral_indicator (measurableSet_orderedTimeSimplex T m)]
    congr 1
    ext t
    by_cases ht : t ∈ orderedTimeSimplex T m
    · simp [ht]
    · simp only [Set.indicator_of_notMem ht]
      exact (ctmcPathDensity_eq_zero_of_notMem_orderedTimeSimplex Q T x y ht z).symm
  have hint_prod : Integrable (fun p : (Fin m → ℝ) × (Fin m → S) ↦
      ctmcPathDensity Q T x y ⟨m, p⟩)
      ((volume : Measure (Fin m → ℝ)).prod (Measure.count : Measure (Fin m → S))) := by
    have hmeas : AEStronglyMeasurable
        (fun p : (Fin m → ℝ) × (Fin m → S) ↦ ctmcPathDensity Q T x y ⟨m, p⟩)
        ((volume : Measure (Fin m → ℝ)).prod (Measure.count : Measure (Fin m → S))) :=
      ((measurable_ctmcPathDensity Q T x y).comp (measurable_sigmaMk m)).aestronglyMeasurable
    rw [integrable_prod_iff' hmeas]
    refine ⟨Filter.Eventually.of_forall fun z ↦ integrable_ctmcPathDensity_slice Q T x y m z, ?_⟩
    exact Integrable.of_finite
  rw [integral_prod_symm _ hint_prod, integral_count, ctmcLengthMass_def]
  exact Finset.sum_congr rfl fun z _ ↦ hslice_eq z

/-- Zero-jump mass: `exp (-T * departureRate Q x)` when `x = y` and `0` otherwise. -/
theorem ctmcLengthMass_zero (Q : Matrix S S ℝ) (T : ℝ) (x y : S) :
    ctmcLengthMass Q T x y 0 =
      if x = y then Real.exp (-T * Matrix.departureRate Q x) else 0 := by
  rw [ctmcLengthMass_def]
  have huniv : (Finset.univ : Finset (Fin 0 → S)) = {Fin.elim0} := by
    ext z
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    exact Subsingleton.elim z Fin.elim0
  rw [huniv, Finset.sum_singleton, integral_orderedTimeSimplex_zero, ctmcPathDensity_def]
  simp only [orderedTimeSimplex_zero, Set.mem_univ, jumpStatesAdmissible_zero_iff, true_and,
    Finset.univ_eq_empty, Finset.prod_empty, one_mul]
  split_ifs with hxy
  · have h0 : jumpInterArrival T Fin.elim0 0 = T := by
      have hlast : (0 : Fin 1).succ = Fin.last 1 := rfl
      have hfirst : (0 : Fin 1).castSucc = 0 := rfl
      rw [jumpInterArrival_def, hlast, hfirst, extendedJumpTime_last, extendedJumpTime_zero,
        sub_zero]
    rw [Fin.sum_univ_one, h0]
    simp [neg_mul]
  · rfl

/-- Nonnegativity of `ctmcLengthMass` for a Markov generator `Q`. -/
theorem ctmcLengthMass_nonneg {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator)
    (T : ℝ) (x y : S) (m : ℕ) :
    0 ≤ ctmcLengthMass Q T x y m := by
  rw [ctmcLengthMass_def]
  refine Finset.sum_nonneg fun z _ ↦ ?_
  exact setIntegral_nonneg (measurableSet_orderedTimeSimplex T m) fun t _ ↦
    ctmcPathDensity_nonneg hQ T x y ⟨m, t, z⟩

/-- **Duhamel recursion** for the `(m + 1)`-jump length-stratified mass when `0 ≤ T`. -/
theorem ctmcLengthMass_succ (Q : Matrix S S ℝ) {T : ℝ} (hT : 0 ≤ T) (x y : S) (m : ℕ) :
    ctmcLengthMass Q T x y (m + 1) =
      ∫ s in (0 : ℝ)..T,
        ∑ u ∈ Finset.univ.erase y,
          ctmcLengthMass Q s x u m * Q u y *
            Real.exp (-(T - s) * Matrix.departureRate Q y) := by
  rw [ctmcLengthMass_def]
  have hpeel : ∀ z : Fin (m + 1) → S,
      (∫ t in orderedTimeSimplex T (m + 1), ctmcPathDensity Q T x y ⟨m + 1, t, z⟩) =
        ∫ s in (0 : ℝ)..T,
          ∫ t' in orderedTimeSimplex s m,
            ctmcPathDensity Q T x y ⟨m + 1, Fin.snoc (α := fun _ ↦ ℝ) t' s, z⟩ :=
    fun z ↦ integral_orderedTimeSimplex_succ hT
      (integrableOn_ctmcPathDensity_slice Q T x y (m + 1) z)
  simp_rw [hpeel]
  have hint_slice : ∀ z : Fin (m + 1) → S,
      IntervalIntegrable
        (fun s ↦ ∫ t' in orderedTimeSimplex s m,
          ctmcPathDensity Q T x y ⟨m + 1, Fin.snoc (α := fun _ ↦ ℝ) t' s, z⟩) volume 0 T := by
    intro z
    let e : ℝ × (Fin m → ℝ) ≃ᵐ (Fin (m + 1) → ℝ) :=
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) (Fin.last m)).symm
    have he_apply : ∀ s : ℝ, ∀ t' : Fin m → ℝ, e (s, t') = Fin.snoc (α := fun _ ↦ ℝ) t' s :=
      fun s t' ↦ by
        ext i
        refine Fin.lastCases ?_ (fun k ↦ ?_) i
        · simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
        · simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
    have hmp : MeasurePreserving e (volume.prod volume) volume :=
      (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) (Fin.last m)).symm
    let A : Set (ℝ × (Fin m → ℝ)) := e ⁻¹' orderedTimeSimplex T (m + 1)
    have hA_meas : MeasurableSet A :=
      (measurableSet_orderedTimeSimplex T (m + 1)).preimage e.measurable
    have hfA : Integrable (A.indicator fun p ↦ ctmcPathDensity Q T x y ⟨m + 1, e p, z⟩)
        (volume.prod volume) :=
      ((hmp.integrableOn_comp_preimage e.measurableEmbedding).mpr
        (integrableOn_ctmcPathDensity_slice Q T x y (m + 1) z)).integrable_indicator hA_meas
    have hint_outer : Integrable
        (fun s ↦ ∫ t', A.indicator (fun p ↦ ctmcPathDensity Q T x y ⟨m + 1, e p, z⟩) (s, t')) :=
      hfA.integral_prod_left
    have hcongr_Ioo : Set.EqOn
        (fun s ↦ ∫ t' in orderedTimeSimplex s m,
          ctmcPathDensity Q T x y ⟨m + 1, Fin.snoc (α := fun _ ↦ ℝ) t' s, z⟩)
        (fun s ↦ ∫ t', A.indicator (fun p ↦ ctmcPathDensity Q T x y ⟨m + 1, e p, z⟩) (s, t'))
        (Set.Ioo (0 : ℝ) T) := by
      intro s hs
      dsimp only
      rw [← integral_indicator (measurableSet_orderedTimeSimplex s m)]
      congr 1
      ext t'
      have hmem : (s, t') ∈ A ↔ t' ∈ orderedTimeSimplex s m := by
        change e (s, t') ∈ orderedTimeSimplex T (m + 1) ↔ _
        rw [he_apply s t', mem_orderedTimeSimplex_finSnoc_iff]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨hs, h⟩⟩
      by_cases ht' : t' ∈ orderedTimeSimplex s m
      · simp [ht', hmem.mpr ht', he_apply]
      · simp [ht', mt hmem.mp ht']
    have hint_Ioo : IntegrableOn
        (fun s ↦ ∫ t' in orderedTimeSimplex s m,
          ctmcPathDensity Q T x y ⟨m + 1, Fin.snoc (α := fun _ ↦ ℝ) t' s, z⟩)
        (Set.Ioo (0 : ℝ) T) :=
      hint_outer.integrableOn.congr_fun hcongr_Ioo.symm measurableSet_Ioo
    have hint_Ioc : IntegrableOn
        (fun s ↦ ∫ t' in orderedTimeSimplex s m,
          ctmcPathDensity Q T x y ⟨m + 1, Fin.snoc (α := fun _ ↦ ℝ) t' s, z⟩)
        (Set.Ioc (0 : ℝ) T) := by
      rw [IntegrableOn, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      exact hint_Ioo
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr hint_Ioc
  rw [← intervalIntegral.integral_finsetSum fun z _ ↦ hint_slice z]
  have hIoo : ∫ s in (0 : ℝ)..T,
      ∑ z : Fin (m + 1) → S,
        ∫ t' in orderedTimeSimplex s m,
          ctmcPathDensity Q T x y ⟨m + 1, Fin.snoc (α := fun _ ↦ ℝ) t' s, z⟩ =
      ∫ s in Set.Ioo (0 : ℝ) T,
        ∑ z : Fin (m + 1) → S,
          ∫ t' in orderedTimeSimplex s m,
            ctmcPathDensity Q T x y ⟨m + 1, Fin.snoc (α := fun _ ↦ ℝ) t' s, z⟩ := by
    rw [intervalIntegral.integral_of_le hT, integral_Ioc_eq_integral_Ioo]
  have hIoo_rhs : ∫ s in (0 : ℝ)..T,
      ∑ u ∈ Finset.univ.erase y,
        ctmcLengthMass Q s x u m * Q u y *
          Real.exp (-(T - s) * Matrix.departureRate Q y) =
      ∫ s in Set.Ioo (0 : ℝ) T,
        ∑ u ∈ Finset.univ.erase y,
          ctmcLengthMass Q s x u m * Q u y *
            Real.exp (-(T - s) * Matrix.departureRate Q y) := by
    rw [intervalIntegral.integral_of_le hT, integral_Ioc_eq_integral_Ioo]
  rw [hIoo, hIoo_rhs]
  refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
  let eS : (Fin m → S) × S ≃ (Fin (m + 1) → S) :=
    { toFun := fun p ↦ Fin.snoc (α := fun _ ↦ S) p.1 p.2
      invFun := fun z ↦ (Fin.init z, z (Fin.last m))
      left_inv := fun ⟨z', w⟩ ↦ by
        ext i
        · simp [Fin.init]
        · simp
      right_inv := fun z ↦ Fin.snoc_init_self z }
  rw [← Fintype.sum_equiv eS
    (fun p ↦ ∫ t' in orderedTimeSimplex s m,
      ctmcPathDensity Q T x y
        ⟨m + 1, Fin.snoc (α := fun _ ↦ ℝ) t' s, Fin.snoc (α := fun _ ↦ S) p.1 p.2⟩)
    _ (fun _ ↦ rfl), Fintype.sum_prod_type_right]
  have hcollapse : ∀ w : S, w ≠ y →
      ∑ z' : Fin m → S,
        ∫ t' in orderedTimeSimplex s m,
          ctmcPathDensity Q T x y
            ⟨m + 1, Fin.snoc (α := fun _ ↦ ℝ) t' s, Fin.snoc (α := fun _ ↦ S) z' w⟩ = 0 := by
    intro w hwy
    refine Finset.sum_eq_zero fun z' _ ↦ ?_
    refine setIntegral_eq_zero_of_forall_eq_zero fun t' _ ↦ ?_
    rw [ctmcPathDensity_def]
    have hnot : ¬(Fin.snoc (α := fun _ ↦ ℝ) t' s ∈ orderedTimeSimplex T (m + 1) ∧
        JumpStatesAdmissible x y (Fin.snoc (α := fun _ ↦ S) z' w)) := by
      rintro ⟨_, hv⟩
      exact hwy ((jumpStatesAdmissible_snoc_iff x y w z').mp hv).1
    simp only [hnot, ↓reduceIte]
  rw [Finset.sum_eq_single y (fun w _ hwy ↦ hcollapse w hwy)
    (fun hy ↦ (hy (Finset.mem_univ y)).elim)]
  have hfactor : ∀ z' : Fin m → S,
      (∫ t' in orderedTimeSimplex s m,
        ctmcPathDensity Q T x y
          ⟨m + 1, Fin.snoc (α := fun _ ↦ ℝ) t' s, Fin.snoc (α := fun _ ↦ S) z' y⟩) =
      ∑ u ∈ Finset.univ.erase y,
        (∫ t' in orderedTimeSimplex s m, ctmcPathDensity Q s x u ⟨m, t', z'⟩) *
          Q u y * Real.exp (-(T - s) * Matrix.departureRate Q y) := by
    intro z'
    set u₀ : S := Fin.cons (α := fun _ ↦ S) x z' (Fin.last m)
    by_cases hu₀ : u₀ = y
    · have hlhs : (∫ t' in orderedTimeSimplex s m,
          ctmcPathDensity Q T x y
            ⟨m + 1, Fin.snoc (α := fun _ ↦ ℝ) t' s, Fin.snoc (α := fun _ ↦ S) z' y⟩) = 0 := by
        refine setIntegral_eq_zero_of_forall_eq_zero fun t' _ ↦ ?_
        rw [ctmcPathDensity_def]
        have hnot : ¬(Fin.snoc (α := fun _ ↦ ℝ) t' s ∈ orderedTimeSimplex T (m + 1) ∧
            JumpStatesAdmissible x y (Fin.snoc (α := fun _ ↦ S) z' y)) := by
          rintro ⟨_, hv⟩
          exact ((jumpStatesAdmissible_snoc_iff x y y z').mp hv).2.1 hu₀.symm
        simp only [hnot, ↓reduceIte]
      have hrhs : ∑ u ∈ Finset.univ.erase y,
          (∫ t' in orderedTimeSimplex s m, ctmcPathDensity Q s x u ⟨m, t', z'⟩) *
            Q u y * Real.exp (-(T - s) * Matrix.departureRate Q y) = 0 := by
        refine Finset.sum_eq_zero fun u hu ↦ ?_
        have huy : u ≠ y := Finset.ne_of_mem_erase hu
        have h0 : (∫ t' in orderedTimeSimplex s m, ctmcPathDensity Q s x u ⟨m, t', z'⟩) = 0 := by
          refine setIntegral_eq_zero_of_forall_eq_zero fun t' _ ↦ ?_
          rw [ctmcPathDensity_def]
          have hnot : ¬(t' ∈ orderedTimeSimplex s m ∧ JumpStatesAdmissible x u z') := by
            rintro ⟨_, hv⟩
            exact huy (hv.2.symm.trans hu₀)
          simp only [hnot, ↓reduceIte]
        simp [h0]
      rw [hlhs, hrhs]
    · have hu₀_mem : u₀ ∈ Finset.univ.erase y := Finset.mem_erase.mpr ⟨hu₀, Finset.mem_univ _⟩
      rw [Finset.sum_eq_single u₀]
      · rw [← integral_mul_const, ← integral_mul_const]
        refine setIntegral_congr_fun (measurableSet_orderedTimeSimplex s m) fun t' ht' ↦ ?_
        have hsnoc_mem : Fin.snoc (α := fun _ ↦ ℝ) t' s ∈ orderedTimeSimplex T (m + 1) :=
          mem_orderedTimeSimplex_finSnoc_iff.mpr ⟨hs, ht'⟩
        by_cases hv : JumpStatesAdmissible x u₀ z'
        · have hv_snoc : JumpStatesAdmissible x y (Fin.snoc (α := fun _ ↦ S) z' y) :=
            (jumpStatesAdmissible_snoc_iff x y y z').mpr ⟨rfl, Ne.symm hu₀, hv⟩
          rw [ctmcPathDensity_def, ctmcPathDensity_def]
          simp only [hsnoc_mem, hv_snoc, ht', hv, and_self, ↓reduceIte]
          have hprod : (∏ j : Fin (m + 1),
              Q (Fin.cons (α := fun _ ↦ S) x (Fin.snoc (α := fun _ ↦ S) z' y) j.castSucc)
                (Fin.cons (α := fun _ ↦ S) x (Fin.snoc (α := fun _ ↦ S) z' y) j.succ)) =
              (∏ k : Fin m,
                Q (Fin.cons (α := fun _ ↦ S) x z' k.castSucc)
                  (Fin.cons (α := fun _ ↦ S) x z' k.succ)) * Q u₀ y := by
            rw [Fin.prod_univ_castSucc]
            congr 1
            · refine Finset.prod_congr rfl fun k _ ↦ ?_
              have hk : k.castSucc.succ = k.succ.castSucc := by ext; simp
              rw [hk, finCons_finSnoc_castSucc, finCons_finSnoc_castSucc]
            · rw [Fin.succ_last, finCons_finSnoc_castSucc, finCons_finSnoc_last]
          have hsum : (∑ j : Fin (m + 2),
              jumpInterArrival T (Fin.snoc (α := fun _ ↦ ℝ) t' s) j *
                Matrix.departureRate Q
                  (Fin.cons (α := fun _ ↦ S) x (Fin.snoc (α := fun _ ↦ S) z' y) j)) =
              (∑ k : Fin (m + 1),
                jumpInterArrival s t' k *
                  Matrix.departureRate Q (Fin.cons (α := fun _ ↦ S) x z' k)) +
              (T - s) * Matrix.departureRate Q y := by
            rw [Fin.sum_univ_castSucc]
            congr 1
            · refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [jumpInterArrival_snoc_castSucc, finCons_finSnoc_castSucc]
            · rw [jumpInterArrival_snoc_last, finCons_finSnoc_last]
          rw [hprod, hsum, neg_add, Real.exp_add, ← neg_mul]
          ring
        · have hv_not : ¬JumpStatesAdmissible x y (Fin.snoc (α := fun _ ↦ S) z' y) := fun h ↦
            hv ((jumpStatesAdmissible_snoc_iff x y y z').mp h).2.2
          rw [ctmcPathDensity_def, ctmcPathDensity_def]
          simp only [hv_not, hv, and_false, ↓reduceIte, zero_mul]
      · intro u _ huu₀
        have h0 : (∫ t' in orderedTimeSimplex s m, ctmcPathDensity Q s x u ⟨m, t', z'⟩) = 0 := by
          refine setIntegral_eq_zero_of_forall_eq_zero fun t' _ ↦ ?_
          rw [ctmcPathDensity_def]
          have hnot : ¬(t' ∈ orderedTimeSimplex s m ∧ JumpStatesAdmissible x u z') := by
            rintro ⟨_, hv⟩
            exact huu₀ hv.2.symm
          simp only [hnot, ↓reduceIte]
        simp [h0]
      · intro hnot
        exact (hnot hu₀_mem).elim
  simp_rw [hfactor]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [ctmcLengthMass_def, Finset.sum_mul, Finset.sum_mul]

/-- Closed-form single-jump mass `ctmcLengthMass Q T x y 1` for `0 ≤ T` and `x ≠ y`. -/
theorem ctmcLengthMass_one (Q : Matrix S S ℝ) {T : ℝ} (hT : 0 ≤ T) {x y : S} (hxy : x ≠ y) :
    ctmcLengthMass Q T x y 1 =
      if Matrix.departureRate Q x = Matrix.departureRate Q y then
        T * Q x y * Real.exp (-T * Matrix.departureRate Q y)
      else
        Q x y * (Real.exp (-T * Matrix.departureRate Q y) -
          Real.exp (-T * Matrix.departureRate Q x)) /
          (Matrix.departureRate Q x - Matrix.departureRate Q y) := by
  rw [ctmcLengthMass_succ Q hT x y 0]
  have hsum : ∀ s : ℝ,
      (∑ u ∈ Finset.univ.erase y,
        ctmcLengthMass Q s x u 0 * Q u y *
          Real.exp (-(T - s) * Matrix.departureRate Q y)) =
      Q x y * Real.exp (-T * Matrix.departureRate Q y) *
        Real.exp (s * (Matrix.departureRate Q y - Matrix.departureRate Q x)) := by
    intro s
    rw [Finset.sum_eq_single x]
    · rw [ctmcLengthMass_zero]
      simp only [↓reduceIte]
      have hexp : Real.exp (-s * Matrix.departureRate Q x) *
          Real.exp (-(T - s) * Matrix.departureRate Q y) =
          Real.exp (-T * Matrix.departureRate Q y) *
            Real.exp (s * (Matrix.departureRate Q y - Matrix.departureRate Q x)) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      calc Real.exp (-s * Matrix.departureRate Q x) * Q x y *
            Real.exp (-(T - s) * Matrix.departureRate Q y)
          = Q x y * (Real.exp (-s * Matrix.departureRate Q x) *
              Real.exp (-(T - s) * Matrix.departureRate Q y)) := by ring
        _ = Q x y * (Real.exp (-T * Matrix.departureRate Q y) *
              Real.exp (s * (Matrix.departureRate Q y - Matrix.departureRate Q x))) := by rw [hexp]
        _ = Q x y * Real.exp (-T * Matrix.departureRate Q y) *
              Real.exp (s * (Matrix.departureRate Q y - Matrix.departureRate Q x)) := by ring
    · intro u _ hux
      rw [ctmcLengthMass_zero]
      simp only [hux.symm, ↓reduceIte, zero_mul]
    · intro hx
      exact (hx (Finset.mem_erase.mpr ⟨hxy, Finset.mem_univ x⟩)).elim
  simp_rw [hsum]
  rw [intervalIntegral.integral_const_mul]
  set dx := Matrix.departureRate Q x
  set dy := Matrix.departureRate Q y
  split_ifs with hdeq
  · rw [hdeq, sub_self]
    simp only [mul_zero, Real.exp_zero, intervalIntegral.integral_const, smul_eq_mul, sub_zero,
      mul_one]
    ring
  · have hne : dy - dx ≠ 0 := sub_ne_zero.mpr (Ne.symm hdeq)
    have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) T,
        HasDerivAt (fun u ↦ Real.exp (u * (dy - dx)) / (dy - dx))
          (Real.exp (s * (dy - dx))) s := fun s _ ↦ by
      have h1 : HasDerivAt (fun u ↦ u * (dy - dx)) (dy - dx) s := by
        simpa using (hasDerivAt_id s).mul_const (dy - dx)
      have h2 := h1.exp.div_const (dy - dx)
      simpa [mul_div_cancel_right₀ _ hne] using h2
    have hint : IntervalIntegrable (fun s ↦ Real.exp (s * (dy - dx))) volume 0 T :=
      (Real.continuous_exp.comp (continuous_id.mul continuous_const)).intervalIntegrable 0 T
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp only [zero_mul, Real.exp_zero]
    have hcombine : Real.exp (-T * dy) * Real.exp (T * (dy - dx)) = Real.exp (-T * dx) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hne' : dx - dy ≠ 0 := sub_ne_zero.mpr hdeq
    calc Q x y * Real.exp (-T * dy) *
          (Real.exp (T * (dy - dx)) / (dy - dx) - 1 / (dy - dx))
        = Q x y * (Real.exp (-T * dy) * Real.exp (T * (dy - dx)) - Real.exp (-T * dy)) /
            (dy - dx) := by ring
      _ = Q x y * (Real.exp (-T * dx) - Real.exp (-T * dy)) / (dy - dx) := by rw [hcombine]
      _ = Q x y * (Real.exp (-T * dy) - Real.exp (-T * dx)) / (dx - dy) := by
          rw [div_eq_div_iff hne hne']
          ring

end PathDensity

end ProbabilityTheory
