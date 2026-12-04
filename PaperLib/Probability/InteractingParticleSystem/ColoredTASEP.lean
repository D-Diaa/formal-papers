module

public import PaperLib.Probability.ContactProcessPhaseTransition.TimeReversal
public import PaperLib.Probability.InteractingParticleSystem.HeckeSorting
public import Mathlib.Probability.IdentDistrib

import Mathlib.Data.List.Sort
import Mathlib.Probability.Independence.InfinitePi

/-!
# Continuous-Time Colored TASEP, Silent-Bond Graphical Construction, and Dualities

This module constructs the continuous-time multi-species (colored) totally asymmetric simple
exclusion process (`ProbabilityTheory.coloredTASEP`) and its rainbow permutation realization
(`ProbabilityTheory.rainbowTASEP`) on the infinite integer lattice $\mathbb{Z}$ from the canonical
Poisson graphical probability space `(ContactGraphicalSample ℤ, contactGraphicalMeasure ℤ)` under
standard Lean axioms:

1. **Silent bonds, stream independence, and the almost-sure good graphical event**:
   `ProbabilityTheory.IsSilentBond` records that bond $(x, x + 1)$ has no Poisson clock ring in
   $(0, t]$, occurring with exact probability $e^{-t}$ for $t \ge 0$. Using mutual independence of
   the bond streams $\omega(\mathrm{inl}\,x)$
   (`ProbabilityTheory.iIndepFun_inl_contactGraphicalMeasure`), we prove that
   `ProbabilityTheory.goodBondSample` holds almost surely: all inter-arrivals are strictly positive
   and non-explosive, no mark lands at $t$, all mark times across $\mathbb{Z} \times \mathbb{N}$
   are pairwise distinct, and infinitely many silent bonds occur to both the left and right of
   every site.
2. **Time-ordered finite-interval bond words and window restriction**:
   `ProbabilityTheory.intervalBondWord` extracts the chronological bond word in $(0, t]$ inside an
   open bond interval $(b_L, b_R)$, satisfies preimage measurability, and restricts compatibly to
   sub-intervals on `goodBondSample t`.
3. **Continuous-time `coloredTASEP` and `rainbowTASEP`**:
   localized via silent bonds using `ProbabilityTheory.heckeWordDesc`, well-defined independently
   of the silent window (`ProbabilityTheory.coloredTASEP_eq_heckeWordDesc`), measurable,
   bijectivity-preserving, and equivariant under monotone/antitone relabelings and spatial shifts.
4. **Amir–Angel–Valkó color-position symmetry and particle-hole reflection duality**:
   combining `ProbabilityTheory.measurePreserving_timeRevSample` with word-reversal inversion
   (`ProbabilityTheory.rainbowPermWord_symm_neg`) yields color-position distributional symmetry
   (`ProbabilityTheory.identDistrib_rainbowTASEP_colorPosition`), while spatial bond reflection
   $x \mapsto -x - 1$ yields particle-hole duality
   (`ProbabilityTheory.identDistrib_rainbowTASEP_particleHole`).

## Main declarations

* `ProbabilityTheory.IsSilentBond`, `ProbabilityTheory.measurableSet_isSilentBond`,
  `ProbabilityTheory.contactGraphicalMeasure_real_isSilentBond`,
  `ProbabilityTheory.iIndepFun_inl_contactGraphicalMeasure`,
  `ProbabilityTheory.goodBondSample`, `ProbabilityTheory.measurableSet_goodBondSample`,
  `ProbabilityTheory.ae_mem_goodBondSample`.
* `ProbabilityTheory.intervalBondWord`, `ProbabilityTheory.measurableSet_intervalBondWord_eq`,
  `ProbabilityTheory.measurable_comp_intervalBondWord`,
  `ProbabilityTheory.intervalBondWord_filter_Ioo`,
  `ProbabilityTheory.intervalBondWord_truncateSample`,
  `ProbabilityTheory.intervalBondWord_add_eq_append`, `ProbabilityTheory.ae_intervalBondWord_add`.
* `ProbabilityTheory.coloredTASEP`, `ProbabilityTheory.coloredTASEP_of_nonpos`,
  `ProbabilityTheory.coloredTASEP_eq_heckeWordDesc`,
  `ProbabilityTheory.measurable_coloredTASEP_apply`, `ProbabilityTheory.measurable_coloredTASEP`,
  `ProbabilityTheory.bijective_coloredTASEP`, `ProbabilityTheory.comp_coloredTASEP_of_strictMono`,
  `ProbabilityTheory.comp_coloredTASEP_of_strictAnti`, `ProbabilityTheory.coloredTASEP_comap_add`.
* `ProbabilityTheory.rainbowTASEP`, `ProbabilityTheory.isSilentBond_timeRevSample_iff`,
  `ProbabilityTheory.intervalBondWord_timeRevSample`,
  `ProbabilityTheory.identDistrib_rainbowTASEP_colorPosition`,
  `ProbabilityTheory.identDistrib_rainbowTASEP_particleHole`,
  `ProbabilityTheory.identDistrib_rainbowTASEP_symm_particleHole`.
-/

public section
noncomputable section

open Filter MeasureTheory TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### Silent bonds, stream independence, and the good graphical sample event -/

/-- Bond $(x, x + 1)$ is silent up to horizon $t$ if its unit-rate Poisson clock stream
$\omega(\mathrm{inl}\,x)$ has no arrival in $(0, t]$. -/
def IsSilentBond (t : ℝ) (x : ℤ) (ω : ContactGraphicalSample ℤ) : Prop :=
  ∀ n : ℕ, ¬ (0 < recoveryArrival x n ω ∧ recoveryArrival x n ω ≤ t)

theorem isSilentBond_def (t : ℝ) (x : ℤ) (ω : ContactGraphicalSample ℤ) :
    IsSilentBond t x ω = ∀ n : ℕ, ¬ (0 < recoveryArrival x n ω ∧ recoveryArrival x n ω ≤ t) := by
  rfl

@[simp, grind =] theorem isSilentBond_iff {t : ℝ} {x : ℤ} {ω : ContactGraphicalSample ℤ} :
    IsSilentBond t x ω ↔ ∀ n : ℕ, ¬ (0 < recoveryArrival x n ω ∧ recoveryArrival x n ω ≤ t) := by
  rfl

/-- Every bond is silent on nonpositive horizons $t \le 0$. -/
theorem isSilentBond_of_nonpos {t : ℝ} (ht : t ≤ 0) (x : ℤ) (ω : ContactGraphicalSample ℤ) :
    IsSilentBond t x ω := fun _ ⟨hpos, hle⟩ ↦ by linarith

/-- The silent-bond event `{ω | IsSilentBond t x ω}` is measurable. -/
theorem measurableSet_isSilentBond (t : ℝ) (x : ℤ) :
    MeasurableSet {ω | IsSilentBond t x ω} := by
  have h_eq : {ω | IsSilentBond t x ω} =
      ⋂ n : ℕ, ({ω : ContactGraphicalSample ℤ | 0 < recoveryArrival x n ω} ∩
        {ω | recoveryArrival x n ω ≤ t})ᶜ := by
    ext ω
    simp only [isSilentBond_iff, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_compl_iff,
      Set.mem_inter_iff]
  rw [h_eq]
  exact MeasurableSet.iInter fun n ↦
    ((measurableSet_lt measurable_const (measurable_recoveryArrival x n)).inter
      (measurableSet_le (measurable_recoveryArrival x n) measurable_const)).compl

private def IsSilentStream (t : ℝ) (w : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, ¬ (0 < streamArrival 1 n w ∧ streamArrival 1 n w ≤ t)

private lemma measurableSet_isSilentStream (t : ℝ) :
    MeasurableSet {w | IsSilentStream t w} := by
  have h_eq : {w | IsSilentStream t w} =
      ⋂ n : ℕ, ({w : ℕ → ℝ | 0 < streamArrival 1 n w} ∩ {w | streamArrival 1 n w ≤ t})ᶜ := by
    ext w
    simp only [IsSilentStream, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_compl_iff,
      Set.mem_inter_iff]
  rw [h_eq]
  exact MeasurableSet.iInter fun n ↦
    ((measurableSet_lt measurable_const (measurable_streamArrival 1 n)).inter
      (measurableSet_le (measurable_streamArrival 1 n) measurable_const)).compl

private lemma isSilentBond_iff_stream (t : ℝ) (x : ℤ) (ω : ContactGraphicalSample ℤ) :
    IsSilentBond t x ω ↔ IsSilentStream t (ω (.inl x)) := by
  simp [isSilentBond_iff, IsSilentStream, recoveryArrival_def]

private lemma poissonStreamMeasure_real_isSilentStream {t : ℝ} (ht : 0 ≤ t) :
    poissonStreamMeasure.real {w | IsSilentStream t w} = Real.exp (-t) := by
  have hae : ({w | IsSilentStream t w} : Set (ℕ → ℝ)) =ᵐ[poissonStreamMeasure]
      {w | 1 * t < max (w 0) 0} := by
    filter_upwards [ae_pos_poissonStreamMeasure] with w hw
    refine ⟨fun hs ↦ ?_, fun hgt n ⟨_, hle⟩ ↦ ?_⟩
    · have h0 : 0 < streamArrival 1 0 w := by
        rw [streamArrival_def, ite_eq_left_iff.mpr fun h ↦ absurd one_pos h,
          streamPartialSum_succ, streamPartialSum_zero, zero_add, div_one, max_eq_left (hw 0).le]
        exact hw 0
      have hnle : ¬ streamArrival 1 0 w ≤ t := fun hle ↦ hs 0 ⟨h0, hle⟩
      rw [streamArrival_def, ite_eq_left_iff.mpr fun h ↦ absurd one_pos h,
        streamPartialSum_succ, streamPartialSum_zero, zero_add, div_one] at hnle
      linarith
    · have h1 : streamArrival 1 0 w ≤ streamArrival 1 n w :=
        monotone_streamArrival 1 w (Nat.zero_le n)
      rw [streamArrival_def, ite_eq_left_iff.mpr fun h ↦ absurd one_pos h,
        streamPartialSum_succ, streamPartialSum_zero, zero_add, div_one] at h1
      linarith
  rw [measureReal_congr hae]
  simpa using poissonStreamMeasure_real_noMark one_pos ht

/-- For $t \ge 0$, a fixed bond $x \in \mathbb{Z}$ is silent on $(0, t]$ with probability
$e^{-t}$ under `contactGraphicalMeasure ℤ`. -/
theorem contactGraphicalMeasure_real_isSilentBond {t : ℝ} (ht : 0 ≤ t) (x : ℤ) :
    (contactGraphicalMeasure ℤ).real {ω | IsSilentBond t x ω} = Real.exp (-t) := by
  let proj : ContactGraphicalSample ℤ → (ℕ → ℝ) := fun ω ↦ ω (Sum.inl x)
  have hpre : {ω | IsSilentBond t x ω} = proj ⁻¹' {w | IsSilentStream t w} := by
    ext ω; exact isSilentBond_iff_stream t x ω
  have hmap : (contactGraphicalMeasure ℤ).map proj = poissonStreamMeasure := by
    rw [contactGraphicalMeasure_def, Measure.infinitePi_map_eval]
  have happ := Measure.map_apply (μ := contactGraphicalMeasure ℤ)
    (measurable_pi_apply (Sum.inl x)) (measurableSet_isSilentStream t)
  rw [hpre, Measure.real_def, ← happ, hmap, ← Measure.real_def]
  exact poissonStreamMeasure_real_isSilentStream ht

/-- The bond clock streams `ω ↦ ω (.inl x)` across $x \in \mathbb{Z}$ are mutually independent
under `contactGraphicalMeasure ℤ`. -/
theorem iIndepFun_inl_contactGraphicalMeasure :
    iIndepFun (fun (x : ℤ) (ω : ContactGraphicalSample ℤ) ↦ ω (.inl x))
      (contactGraphicalMeasure ℤ) := by
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map fun x ↦ measurable_pi_apply (Sum.inl x)]
  rw [contactGraphicalMeasure_def, Measure.map_infinitePi_infinitePi_of_inj Sum.inl_injective]
  congr 1; ext x; rw [Measure.infinitePi_map_eval]

private lemma ae_ne_of_inl_null {x₁ x₂ : ℤ} (hne : x₁ ≠ x₂) (n₁ n₂ : ℕ) :
    ∀ᵐ ω ∂(contactGraphicalMeasure ℤ),
      recoveryArrival x₁ n₁ ω ≠ recoveryArrival x₂ n₂ ω := by
  have hidx : (Sum.inl x₁ : ContactStreamIndex ℤ) ≠ Sum.inl x₂ := fun h ↦ hne (Sum.inl.inj h)
  let S : Set ((ℕ → ℝ) × (ℕ → ℝ)) := {p | streamArrival 1 n₁ p.1 = streamArrival 1 n₂ p.2}
  have hS : MeasurableSet S := measurableSet_eq_fun
    ((measurable_streamArrival 1 n₁).comp measurable_fst)
    ((measurable_streamArrival 1 n₂).comp measurable_snd)
  let proj : ContactGraphicalSample ℤ → (ℕ → ℝ) × (ℕ → ℝ) :=
    fun ω ↦ (ω (Sum.inl x₁), ω (Sum.inl x₂))
  have hproj : Measurable proj :=
    (measurable_pi_apply (Sum.inl x₁)).prodMk (measurable_pi_apply (Sum.inl x₂))
  rw [ae_iff, show {ω : ContactGraphicalSample ℤ | ¬ recoveryArrival x₁ n₁ ω ≠
      recoveryArrival x₂ n₂ ω} = proj ⁻¹' S from by ext ω; simp [S, proj, recoveryArrival_def],
    ← Measure.map_apply hproj hS, contactGraphicalMeasure_def,
    Measure.infinitePi_map_eval_prod hidx, Measure.prod_apply hS]
  refine (lintegral_eq_zero_iff (measurable_measure_prodMk_left hS)).mpr (ae_of_all _ fun w₁ ↦ ?_)
  dsimp only [Pi.zero_apply]
  rw [show Prod.mk w₁ ⁻¹' S = {w₂ | streamArrival 1 n₂ w₂ = streamArrival 1 n₁ w₁} from by
    ext w₂; simp [S, eq_comm]]
  exact poissonStreamMeasure_streamArrival_eq_zero one_pos n₂ (streamArrival 1 n₁ w₁)

private lemma measure_forall_not_isSilentBond_eq_zero {t : ℝ} (ht : 0 ≤ t) (a : ℤ)
    (dir : ℤ) (hdir : dir = 1 ∨ dir = -1) :
    contactGraphicalMeasure ℤ {ω | ∀ k : ℕ, ¬ IsSilentBond t (a + dir * (k : ℤ)) ω} = 0 := by
  classical
  let A : Set (ℕ → ℝ) := {w | ¬ IsSilentStream t w}
  have hA : MeasurableSet A := (measurableSet_isSilentStream t).compl
  have hprob : poissonStreamMeasure A = ENNReal.ofReal (1 - Real.exp (-t)) := by
    have h1 := prob_compl_eq_one_sub (μ := poissonStreamMeasure) (measurableSet_isSilentStream t)
    have hreal : poissonStreamMeasure {w | IsSilentStream t w} =
        ENNReal.ofReal (Real.exp (-t)) := by
      rw [← poissonStreamMeasure_real_isSilentStream ht, Measure.real_def,
        ENNReal.ofReal_toReal (measure_ne_top _ _)]
    rw [show A = {w | IsSilentStream t w}ᶜ from rfl, h1, hreal,
      ← ENNReal.ofReal_one, ENNReal.ofReal_sub _ (Real.exp_nonneg _)]
  let idx (k : ℕ) : ContactStreamIndex ℤ := .inl (a + dir * (k : ℤ))
  have hinj : Function.Injective idx := fun k₁ k₂ h ↦ by
    have h' : a + dir * (k₁ : ℤ) = a + dir * (k₂ : ℤ) := Sum.inl.inj h
    rcases hdir with rfl | rfl <;> omega
  have h0 : 0 ≤ 1 - Real.exp (-t) := by
    have : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith
  have hbound (N : ℕ) :
      contactGraphicalMeasure ℤ {ω | ∀ k : ℕ, ¬ IsSilentBond t (a + dir * (k : ℤ)) ω} ≤
        ENNReal.ofReal ((1 - Real.exp (-t)) ^ N) := by
    let s : Finset (ContactStreamIndex ℤ) := (Finset.range N).image idx
    have hcard : s.card = N := (Finset.card_image_of_injective _ hinj).trans (Finset.card_range N)
    have hsub : {ω | ∀ k : ℕ, ¬ IsSilentBond t (a + dir * (k : ℤ)) ω} ⊆
        (s : Set (ContactStreamIndex ℤ)).pi fun _ ↦ A := fun ω hω i hi ↦ by
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hi
      exact (isSilentBond_iff_stream t _ ω).not.mp (hω k)
    refine (measure_mono hsub).trans ?_
    rw [contactGraphicalMeasure_def, Measure.infinitePi_pi _ fun _ _ ↦ hA]
    simp only [Finset.prod_const, hcard, hprob, ENNReal.ofReal_pow h0, le_rfl]
  have htend : Tendsto (fun N : ℕ ↦ ENNReal.ofReal ((1 - Real.exp (-t)) ^ N)) atTop (𝓝 0) := by
    have h1 : 1 - Real.exp (-t) < 1 := by linarith [Real.exp_pos (-t)]
    simpa using ENNReal.tendsto_ofReal (tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1)
  exact nonpos_iff_eq_zero.mp (ge_of_tendsto htend (Filter.Eventually.of_forall hbound))

/-- Good graphical samples at horizon $t$: every bond stream has strictly positive, non-explosive
inter-arrivals, no arrival occurs exactly at $t$, all arrival times across $\mathbb{Z} \times
\mathbb{N}$ are pairwise distinct, and silent bonds exist strictly left and weakly right of every
site $a \in \mathbb{Z}$. -/
def goodBondSample (t : ℝ) : Set (ContactGraphicalSample ℤ) :=
  {ω | (∀ x : ℤ, (∀ k : ℕ, 0 < ω (.inl x) k) ∧
        Tendsto (fun n ↦ arrival streamNNReal n (ω (.inl x))) atTop atTop) ∧
      (∀ (x : ℤ) (n : ℕ), recoveryArrival x n ω ≠ t) ∧
      (∀ (x₁ x₂ : ℤ) (n₁ n₂ : ℕ), (x₁, n₁) ≠ (x₂, n₂) →
        recoveryArrival x₁ n₁ ω ≠ recoveryArrival x₂ n₂ ω) ∧
      (∀ a : ℤ, (∃ bL < a, IsSilentBond t bL ω) ∧ (∃ bR ≥ a, IsSilentBond t bR ω))}

theorem goodBondSample_def (t : ℝ) :
    goodBondSample t =
      {ω | (∀ x : ℤ, (∀ k : ℕ, 0 < ω (.inl x) k) ∧
            Tendsto (fun n ↦ arrival streamNNReal n (ω (.inl x))) atTop atTop) ∧
          (∀ (x : ℤ) (n : ℕ), recoveryArrival x n ω ≠ t) ∧
          (∀ (x₁ x₂ : ℤ) (n₁ n₂ : ℕ), (x₁, n₁) ≠ (x₂, n₂) →
            recoveryArrival x₁ n₁ ω ≠ recoveryArrival x₂ n₂ ω) ∧
          (∀ a : ℤ, (∃ bL < a, IsSilentBond t bL ω) ∧ (∃ bR ≥ a, IsSilentBond t bR ω))} := by rfl

theorem mem_goodBondSample_iff {t : ℝ} {ω : ContactGraphicalSample ℤ} :
    ω ∈ goodBondSample t ↔
      (∀ x : ℤ, (∀ k : ℕ, 0 < ω (.inl x) k) ∧
        Tendsto (fun n ↦ arrival streamNNReal n (ω (.inl x))) atTop atTop) ∧
      (∀ (x : ℤ) (n : ℕ), recoveryArrival x n ω ≠ t) ∧
      (∀ (x₁ x₂ : ℤ) (n₁ n₂ : ℕ), (x₁, n₁) ≠ (x₂, n₂) →
        recoveryArrival x₁ n₁ ω ≠ recoveryArrival x₂ n₂ ω) ∧
      (∀ a : ℤ, (∃ bL < a, IsSilentBond t bL ω) ∧ (∃ bR ≥ a, IsSilentBond t bR ω)) := by
  rfl

private lemma tendsto_arrival_iff_nat (w : ℕ → ℝ) :
    Tendsto (fun n ↦ arrival streamNNReal n w) atTop atTop ↔
      ∀ M : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → (M : ℝ) ≤ streamPartialSum n w := by
  rw [Filter.tendsto_atTop_atTop]
  constructor
  · intro h M; obtain ⟨N, hN⟩ := h (M : ℝ≥0)
    exact ⟨N, fun n hn ↦ by
      rw [← arrival_streamNNReal_eq_streamPartialSum]; exact_mod_cast hN n hn⟩
  · intro h b; obtain ⟨M, hM⟩ := exists_nat_ge (b : ℝ); obtain ⟨N, hN⟩ := h M
    exact ⟨N, fun n hn ↦ by
      rw [← NNReal.coe_le_coe, arrival_streamNNReal_eq_streamPartialSum]
      exact hM.trans (hN n hn)⟩

/-- `goodBondSample t` is a measurable event in `ContactGraphicalSample ℤ`. -/
theorem measurableSet_goodBondSample (t : ℝ) : MeasurableSet (goodBondSample t) := by
  rw [goodBondSample_def]
  have h1 : MeasurableSet {ω : ContactGraphicalSample ℤ |
      ∀ x : ℤ, (∀ k : ℕ, 0 < ω (.inl x) k) ∧
        Tendsto (fun n ↦ arrival streamNNReal n (ω (.inl x))) atTop atTop} := by
    have heq : {ω : ContactGraphicalSample ℤ |
        ∀ x : ℤ, (∀ k : ℕ, 0 < ω (.inl x) k) ∧
          Tendsto (fun n ↦ arrival streamNNReal n (ω (.inl x))) atTop atTop} =
        ⋂ x : ℤ, (⋂ k : ℕ, {ω | 0 < ω (.inl x) k}) ∩
          (⋂ M : ℕ, ⋃ N : ℕ, ⋂ (n : ℕ) (_ : N ≤ n),
            {ω | (M : ℝ) ≤ streamPartialSum n (ω (.inl x))}) := by
      ext ω; simp [tendsto_arrival_iff_nat]
    rw [heq]
    refine MeasurableSet.iInter fun x ↦ (MeasurableSet.iInter fun k ↦
      measurableSet_lt (f := fun _ ↦ (0 : ℝ))
        (g := fun ω : ContactGraphicalSample ℤ ↦ ω (.inl x) k) measurable_const
        ((measurable_pi_apply k).comp (measurable_pi_apply (Sum.inl x)))).inter ?_
    exact MeasurableSet.iInter fun M ↦ MeasurableSet.iUnion fun N ↦
      MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun _ ↦
        measurableSet_le (f := fun _ ↦ (M : ℝ))
          (g := fun ω : ContactGraphicalSample ℤ ↦ streamPartialSum n (ω (.inl x)))
          measurable_const ((measurable_streamPartialSum n).comp (measurable_pi_apply (Sum.inl x)))
  have h2 : MeasurableSet {ω : ContactGraphicalSample ℤ |
      ∀ (x : ℤ) (n : ℕ), recoveryArrival x n ω ≠ t} := by
    have heq : {ω : ContactGraphicalSample ℤ | ∀ (x : ℤ) (n : ℕ), recoveryArrival x n ω ≠ t} =
        ⋂ (x : ℤ) (n : ℕ), {ω | recoveryArrival x n ω = t}ᶜ := by ext ω; simp
    rw [heq]
    exact MeasurableSet.iInter fun x ↦ MeasurableSet.iInter fun n ↦
      (measurableSet_eq_fun (measurable_recoveryArrival x n) measurable_const).compl
  have h3 : MeasurableSet {ω : ContactGraphicalSample ℤ |
      ∀ (x₁ x₂ : ℤ) (n₁ n₂ : ℕ), (x₁, n₁) ≠ (x₂, n₂) →
        recoveryArrival x₁ n₁ ω ≠ recoveryArrival x₂ n₂ ω} := by
    have heq : {ω : ContactGraphicalSample ℤ |
        ∀ (x₁ x₂ : ℤ) (n₁ n₂ : ℕ), (x₁, n₁) ≠ (x₂, n₂) →
          recoveryArrival x₁ n₁ ω ≠ recoveryArrival x₂ n₂ ω} =
        ⋂ (p₁ : ℤ × ℕ) (p₂ : ℤ × ℕ) (_ : p₁ ≠ p₂),
          {ω | recoveryArrival p₁.1 p₁.2 ω = recoveryArrival p₂.1 p₂.2 ω}ᶜ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_compl_iff, Prod.forall]
      exact ⟨fun h x₁ n₁ x₂ n₂ hne ↦ h x₁ x₂ n₁ n₂ hne,
        fun h x₁ x₂ n₁ n₂ hne ↦ h x₁ n₁ x₂ n₂ hne⟩
    rw [heq]
    exact MeasurableSet.iInter fun p₁ ↦ MeasurableSet.iInter fun p₂ ↦
      MeasurableSet.iInter fun _ ↦ (measurableSet_eq_fun
        (measurable_recoveryArrival p₁.1 p₁.2) (measurable_recoveryArrival p₂.1 p₂.2)).compl
  have h4 : MeasurableSet {ω : ContactGraphicalSample ℤ |
      ∀ a : ℤ, (∃ bL < a, IsSilentBond t bL ω) ∧ (∃ bR ≥ a, IsSilentBond t bR ω)} := by
    have heq : {ω : ContactGraphicalSample ℤ |
        ∀ a : ℤ, (∃ bL < a, IsSilentBond t bL ω) ∧ (∃ bR ≥ a, IsSilentBond t bR ω)} =
        ⋂ a : ℤ, (⋃ (bL : ℤ) (_ : bL < a), {ω | IsSilentBond t bL ω}) ∩
          (⋃ (bR : ℤ) (_ : a ≤ bR), {ω | IsSilentBond t bR ω}) := by
      ext ω; simp [ge_iff_le]
    rw [heq]
    exact MeasurableSet.iInter fun a ↦
      (MeasurableSet.iUnion fun bL ↦ MeasurableSet.iUnion fun _ ↦
        measurableSet_isSilentBond t bL).inter
      (MeasurableSet.iUnion fun bR ↦ MeasurableSet.iUnion fun _ ↦
        measurableSet_isSilentBond t bR)
  exact h1.inter (h2.inter (h3.inter h4))

private lemma recoveryArrival_strictMono_of_pos {ω : ContactGraphicalSample ℤ} {x : ℤ}
    (hpos : ∀ k : ℕ, 0 < ω (.inl x) k) :
    StrictMono fun n : ℕ ↦ recoveryArrival x n ω := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  simp only [recoveryArrival_def, streamArrival_def, one_pos, ↓reduceIte, div_one,
    streamPartialSum_succ (n + 1), max_eq_left (hpos (n + 1)).le]
  linarith [hpos (n + 1)]

/-- Almost every graphical sample belongs to `goodBondSample t`. -/
theorem ae_mem_goodBondSample (t : ℝ) :
    ∀ᵐ ω ∂(contactGraphicalMeasure ℤ), ω ∈ goodBondSample t := by
  have h1 : ∀ᵐ ω ∂(contactGraphicalMeasure ℤ),
      ∀ x : ℤ, (∀ k : ℕ, 0 < ω (.inl x) k) ∧
        Tendsto (fun n ↦ arrival streamNNReal n (ω (.inl x))) atTop atTop :=
    (ae_mem_goodGraphicalSet (V := ℤ)).mono fun ω hω x ↦ hω (.inl x)
  have h2 : ∀ᵐ ω ∂(contactGraphicalMeasure ℤ),
      ∀ (x : ℤ) (n : ℕ), recoveryArrival x n ω ≠ t :=
    ae_all_iff.mpr fun x ↦ ae_all_iff.mpr fun n ↦ by
      rw [ae_iff, show {ω : ContactGraphicalSample ℤ | ¬ recoveryArrival x n ω ≠ t} =
          (fun ω : ContactGraphicalSample ℤ ↦ ω (Sum.inl x)) ⁻¹'
            (streamArrival 1 n ⁻¹' {t}) from by ext; simp [recoveryArrival_def],
        ← Measure.map_apply (measurable_pi_apply (Sum.inl x))
          (measurable_streamArrival 1 n (measurableSet_singleton t)),
        contactGraphicalMeasure_def, Measure.infinitePi_map_eval]
      exact poissonStreamMeasure_streamArrival_eq_zero one_pos n t
  have h3_off : ∀ᵐ ω ∂(contactGraphicalMeasure ℤ),
      ∀ (x₁ x₂ : ℤ) (n₁ n₂ : ℕ), x₁ ≠ x₂ →
        recoveryArrival x₁ n₁ ω ≠ recoveryArrival x₂ n₂ ω :=
    ae_all_iff.mpr fun x₁ ↦ ae_all_iff.mpr fun x₂ ↦ ae_all_iff.mpr fun n₁ ↦
      ae_all_iff.mpr fun n₂ ↦ by
        by_cases hx : x₁ = x₂
        · exact ae_of_all _ fun _ hne ↦ absurd hx hne
        · exact (ae_ne_of_inl_null hx n₁ n₂).mono fun _ h _ ↦ h
  have h4 : ∀ᵐ ω ∂(contactGraphicalMeasure ℤ),
      ∀ a : ℤ, (∃ bL < a, IsSilentBond t bL ω) ∧ (∃ bR ≥ a, IsSilentBond t bR ω) := by
    by_cases ht : 0 ≤ t
    · refine ae_all_iff.mpr fun a ↦ ?_
      have hL : ∀ᵐ ω ∂(contactGraphicalMeasure ℤ), ∃ bL < a, IsSilentBond t bL ω := by
        rw [ae_iff]
        refine measure_mono_null ?_
          (measure_forall_not_isSilentBond_eq_zero ht (a - 1) (-1) (Or.inr rfl))
        intro ω hω k hs
        exact hω ⟨a - 1 + -1 * (k : ℤ), by omega, hs⟩
      have hR : ∀ᵐ ω ∂(contactGraphicalMeasure ℤ), ∃ bR ≥ a, IsSilentBond t bR ω := by
        rw [ae_iff]
        refine measure_mono_null ?_
          (measure_forall_not_isSilentBond_eq_zero ht a 1 (Or.inl rfl))
        intro ω hω k hs
        exact hω ⟨a + 1 * (k : ℤ), by omega, hs⟩
      exact hL.and hR
    · exact ae_of_all _ fun ω a ↦
        ⟨⟨a - 1, by omega, isSilentBond_of_nonpos (by linarith) _ ω⟩,
         ⟨a, le_rfl, isSilentBond_of_nonpos (by linarith) _ ω⟩⟩
  filter_upwards [h1, h2, h3_off, h4] with ω h1ω h2ω h3ω h4ω
  refine mem_goodBondSample_iff.mpr ⟨h1ω, h2ω, fun x₁ x₂ n₁ n₂ hne ↦ ?_, h4ω⟩
  by_cases hx : x₁ = x₂
  · subst hx
    exact (recoveryArrival_strictMono_of_pos (h1ω x₁).1).injective.ne fun h ↦ hne (congrArg _ h)
  · exact h3ω x₁ x₂ n₁ n₂ hx

/-! ### Finite-interval chronological bond words -/

private def bondRangeList (bL bR : ℤ) : List ℤ :=
  (List.range (bR - bL - 1).toNat).map fun k : ℕ ↦ bL + 1 + (k : ℤ)

private lemma mem_bondRangeList_iff {bL bR x : ℤ} :
    x ∈ bondRangeList bL bR ↔ bL < x ∧ x < bR := by
  simp only [bondRangeList, List.mem_map, List.mem_range]
  exact ⟨fun ⟨k, _, h⟩ ↦ by omega, fun _ ↦ ⟨(x - (bL + 1)).toNat, by omega, by omega⟩⟩

private lemma nodup_bondRangeList (bL bR : ℤ) : (bondRangeList bL bR).Nodup :=
  List.nodup_range.map fun _ _ h ↦ by omega

private def pairRel (p q : ℝ × ℤ) : Prop := p.1 < q.1 ∨ p.1 = q.1 ∧ p.2 ≤ q.2

private instance instColoredTASEPTotalPairRel : Std.Total pairRel where
  total p q := by
    rcases lt_trichotomy p.1 q.1 with h | h | h
    · exact Or.inl (Or.inl h)
    · exact (le_total p.2 q.2).elim (fun h2 ↦ Or.inl (Or.inr ⟨h, h2⟩))
        (fun h2 ↦ Or.inr (Or.inr ⟨h.symm, h2⟩))
    · exact Or.inr (Or.inl h)

private instance instColoredTASEPIsTransPairRel : IsTrans (ℝ × ℤ) pairRel where
  trans _ _ _ hab hbc := by
    rcases hab with h1 | ⟨e1, h2⟩ <;> rcases hbc with h3 | ⟨e3, h4⟩
    · exact Or.inl (h1.trans h3)
    · exact Or.inl (e3 ▸ h1)
    · exact Or.inl (e1.symm ▸ h3)
    · exact Or.inr ⟨e1.trans e3, h2.trans h4⟩

private instance instColoredTASEPAntisymmPairRel : Std.Antisymm pairRel where
  antisymm _ _ hab hba := by
    rcases hab with h1 | ⟨e1, h2⟩ <;> rcases hba with h3 | ⟨e3, h4⟩
    · exact False.elim (lt_asymm h1 h3)
    · exact False.elim (ne_of_lt h1 e3.symm)
    · exact False.elim (ne_of_lt h3 e1.symm)
    · exact Prod.ext e1 (le_antisymm h2 h4)

private noncomputable instance instColoredTASEPDecidablePairRel : DecidableRel pairRel :=
  fun p q ↦ inferInstanceAs (Decidable (p.1 < q.1 ∨ p.1 = q.1 ∧ p.2 ≤ q.2))

private def rawIntervalBondPairs (bL bR : ℤ) (t : ℝ)
    (ω : ContactGraphicalSample ℤ) : List (ℝ × ℤ) :=
  (bondRangeList bL bR).flatMap fun x ↦
    ((List.range ⌊(renewalCount streamNNReal (Real.toNNReal t) (ω (.inl x))).toReal⌋₊).map fun n ↦
      (recoveryArrival x n ω, x)).filter fun p ↦ decide (0 < p.1 ∧ p.1 ≤ t)

private def sortedIntervalBondPairs (bL bR : ℤ) (t : ℝ)
    (ω : ContactGraphicalSample ℤ) : List (ℝ × ℤ) :=
  (rawIntervalBondPairs bL bR t ω).mergeSort fun p q ↦ decide (pairRel p q)

/-- Time-ordered sequence of active bonds $x \in (b_L, b_R) \cap \mathbb{Z}$ whose Poisson clocks
ring during $(0, t]$, sorted in increasing order of arrival times. -/
def intervalBondWord (bL bR : ℤ) (t : ℝ) (ω : ContactGraphicalSample ℤ) : List ℤ :=
  (sortedIntervalBondPairs bL bR t ω).map Prod.snd

theorem intervalBondWord_def (bL bR : ℤ) (t : ℝ) (ω : ContactGraphicalSample ℤ) :
    intervalBondWord bL bR t ω =
      (((List.range (bR - bL - 1).toNat).map fun k : ℕ ↦ bL + 1 + (k : ℤ)).flatMap (fun x ↦
        ((List.range ⌊(renewalCount streamNNReal (Real.toNNReal t) (ω (.inl x))).toReal⌋₊).map
          fun n ↦ (recoveryArrival x n ω, x)).filter fun p ↦ decide (0 < p.1 ∧ p.1 ≤ t))
        |>.mergeSort fun p q ↦ decide (p.1 < q.1 ∨ p.1 = q.1 ∧ p.2 ≤ q.2)).map Prod.snd := by
  simp only [intervalBondWord, sortedIntervalBondPairs, rawIntervalBondPairs, bondRangeList,
    pairRel]
  congr 2

/-- On nonpositive horizons $t \le 0$, `intervalBondWord` is the empty word. -/
@[simp, grind =] theorem intervalBondWord_of_nonpos {t : ℝ} (ht : t ≤ 0) (bL bR : ℤ)
    (ω : ContactGraphicalSample ℤ) : intervalBondWord bL bR t ω = [] := by
  have hraw : rawIntervalBondPairs bL bR t ω = [] := by
    rw [rawIntervalBondPairs, List.flatMap_eq_nil_iff]
    intro x _; rw [List.filter_eq_nil_iff]; intro p _
    simp only [decide_eq_true_eq, not_and]; intro hp; linarith
  simp [intervalBondWord, sortedIntervalBondPairs, hraw]

section ListMeasurability

private def idxRel {Ω : Type*} {m : ℕ} (f : Fin m → Ω → ℝ) (c : Fin m → ℤ) (ω : Ω)
    (a b : Fin m) : Prop :=
  pairRel (f a ω, c a) (f b ω, c b)

private noncomputable instance instColoredTASEPDecidableIdxRel {Ω : Type*} {m : ℕ}
    (f : Fin m → Ω → ℝ) (c : Fin m → ℤ) (ω : Ω) : DecidableRel (idxRel f c ω) :=
  fun a b ↦ inferInstanceAs (Decidable (pairRel (f a ω, c a) (f b ω, c b)))

private lemma measurableSet_idxRel {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    {f : Fin m → Ω → ℝ} (hf : ∀ i, Measurable (f i)) (c : Fin m → ℤ) (a b : Fin m) :
    MeasurableSet {ω | idxRel f c ω a b} := by
  have heq : {ω | idxRel f c ω a b} =
      {ω | f a ω < f b ω} ∪ ({ω | f a ω = f b ω} ∩ {ω | c a ≤ c b}) := by
    ext ω; simp [idxRel, pairRel]
  rw [heq]
  exact (measurableSet_lt (hf a) (hf b)).union
    ((measurableSet_eq_fun (hf a) (hf b)).inter (MeasurableSet.const _))

private lemma orderedInsert_idx_map {Ω : Type*} {m : ℕ} (f : Fin m → Ω → ℝ) (c : Fin m → ℤ)
    (ω : Ω) (a : Fin m) (L : List (Fin m)) :
    (List.orderedInsert (idxRel f c ω) a L).map (fun i ↦ (f i ω, c i)) =
      List.orderedInsert pairRel (f a ω, c a) (L.map fun i ↦ (f i ω, c i)) := by
  induction L with
  | nil => simp
  | cons b tl ih =>
    rw [List.map_cons, List.orderedInsert_cons, List.orderedInsert_cons]
    by_cases h : idxRel f c ω a b
    · have hp : pairRel (f a ω, c a) (f b ω, c b) := h
      rw [ite_eq_left_iff.mpr fun hn ↦ absurd h hn,
        ite_eq_left_iff.mpr fun hn ↦ absurd hp hn, List.map_cons, List.map_cons]
    · have hp : ¬ pairRel (f a ω, c a) (f b ω, c b) := h
      rw [ite_eq_right_iff.mpr fun hy ↦ absurd hy h,
        ite_eq_right_iff.mpr fun hy ↦ absurd hy hp, List.map_cons, ih]

private lemma insertionSort_idx_map {Ω : Type*} {m : ℕ} (f : Fin m → Ω → ℝ) (c : Fin m → ℤ)
    (ω : Ω) (L : List (Fin m)) :
    (List.insertionSort (idxRel f c ω) L).map (fun i ↦ (f i ω, c i)) =
      List.insertionSort pairRel (L.map fun i ↦ (f i ω, c i)) := by
  induction L with
  | nil => simp
  | cons a tl ih =>
    rw [List.map_cons, List.insertionSort_cons, List.insertionSort_cons, ← ih,
      orderedInsert_idx_map]

private lemma measurableSet_orderedInsert_idx_eq {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    {f : Fin m → Ω → ℝ} (hf : ∀ i, Measurable (f i)) (c : Fin m → ℤ) (a : Fin m)
    (L out : List (Fin m)) :
    MeasurableSet {ω | List.orderedInsert (idxRel f c ω) a L = out} := by
  induction L generalizing out with
  | nil => simp only [List.orderedInsert_nil]; exact MeasurableSet.const _
  | cons b tl ih =>
    have heq : {ω | List.orderedInsert (idxRel f c ω) a (b :: tl) = out} =
        ({ω | idxRel f c ω a b} ∩ {ω | a :: b :: tl = out}) ∪
          ⋃ (tl' : List (Fin m)) (_ : b :: tl' = out),
            {ω | idxRel f c ω a b}ᶜ ∩ {ω | List.orderedInsert (idxRel f c ω) a tl = tl'} := by
      ext ω
      simp only [Set.mem_ofPred_eq, List.orderedInsert_cons, Set.mem_union, Set.mem_inter_iff,
        Set.mem_iUnion, Set.mem_compl_iff, exists_prop]
      by_cases h : idxRel f c ω a b
      · simp [h]
      · simp only [h, ↓reduceIte, false_and, not_false_eq_true, true_and, false_or]
        exact ⟨fun hout ↦ ⟨_, hout, rfl⟩, fun ⟨_, hout, htl⟩ ↦ htl ▸ hout⟩
    rw [heq]
    exact ((measurableSet_idxRel hf c a b).inter (MeasurableSet.const _)).union
      (MeasurableSet.iUnion fun tl' ↦ MeasurableSet.iUnion fun _ ↦
        (measurableSet_idxRel hf c a b).compl.inter (ih tl'))

private lemma measurableSet_insertionSort_idx_eq {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    {f : Fin m → Ω → ℝ} (hf : ∀ i, Measurable (f i)) (c : Fin m → ℤ) (L out : List (Fin m)) :
    MeasurableSet {ω | List.insertionSort (idxRel f c ω) L = out} := by
  induction L generalizing out with
  | nil => simp only [List.insertionSort_nil]; exact MeasurableSet.const _
  | cons a tl ih =>
    have heq : {ω | List.insertionSort (idxRel f c ω) (a :: tl) = out} =
        ⋃ tl' : List (Fin m), {ω | List.insertionSort (idxRel f c ω) tl = tl'} ∩
          {ω | List.orderedInsert (idxRel f c ω) a tl' = out} := by
      ext ω; simp [List.insertionSort_cons]
    rw [heq]
    exact MeasurableSet.iUnion fun tl' ↦
      (ih tl').inter (measurableSet_orderedInsert_idx_eq hf c a tl' out)

private lemma measurableSet_filter_idx_eq {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    {f : Fin m → Ω → ℝ} (hf : ∀ i, Measurable (f i)) (t : ℝ) (L out : List (Fin m)) :
    MeasurableSet {ω | L.filter (fun i ↦ decide (0 < f i ω ∧ f i ω ≤ t)) = out} := by
  induction L generalizing out with
  | nil => simp only [List.filter_nil]; exact MeasurableSet.const _
  | cons a tl ih =>
    let Sin : Set Ω := {ω | 0 < f a ω} ∩ {ω | f a ω ≤ t}
    have hSin : MeasurableSet Sin :=
      (measurableSet_lt measurable_const (hf a)).inter (measurableSet_le (hf a) measurable_const)
    have heq : {ω | (a :: tl).filter (fun i ↦ decide (0 < f i ω ∧ f i ω ≤ t)) = out} =
        ⋃ tl' : List (Fin m),
          {ω | tl.filter (fun i ↦ decide (0 < f i ω ∧ f i ω ≤ t)) = tl'} ∩
            ((Sin ∩ {ω | a :: tl' = out}) ∪ (Sinᶜ ∩ {ω | tl' = out})) := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_union,
        Set.mem_compl_iff, Sin]
      by_cases ha : 0 < f a ω ∧ f a ω ≤ t
      · rw [List.filter_cons_of_pos (p := fun i ↦ decide (0 < f i ω ∧ f i ω ≤ t))
          (decide_eq_true ha)]
        simp only [ha, and_self, true_and, not_true_eq_false, false_and, or_false]
        exact ⟨fun h ↦ ⟨_, rfl, h⟩, fun ⟨_, h1, h2⟩ ↦ h1 ▸ h2⟩
      · rw [List.filter_cons_of_neg (p := fun i ↦ decide (0 < f i ω ∧ f i ω ≤ t))
          (by simpa using ha)]
        simp only [show ¬ (0 < f a ω ∧ f a ω ≤ t) from ha, false_and, not_false_eq_true,
          true_and, false_or]
        exact ⟨fun h ↦ ⟨_, rfl, h⟩, fun ⟨_, h1, h2⟩ ↦ h1 ▸ h2⟩
    rw [heq]
    exact MeasurableSet.iUnion fun tl' ↦ (ih tl').inter
      ((hSin.inter (MeasurableSet.const _)).union (hSin.compl.inter (MeasurableSet.const _)))

private lemma measurableSet_mergeSort_snd_of_fixed (t : ℝ)
    (A : List ((ContactGraphicalSample ℤ → ℝ) × ℤ)) (hA : ∀ q ∈ A, Measurable q.1)
    (w : List ℤ) :
    MeasurableSet {ω | ((((A.map fun q ↦ (q.1 ω, q.2)).filter
      fun p ↦ decide (0 < p.1 ∧ p.1 ≤ t)).mergeSort
      fun p q ↦ decide (pairRel p q)).map Prod.snd) = w} := by
  let m := A.length
  let f (i : Fin m) : ContactGraphicalSample ℤ → ℝ := (A.get i).1
  let c (i : Fin m) : ℤ := (A.get i).2
  have hf : ∀ i, Measurable (f i) := fun i ↦ hA (A.get i) (List.get_mem A i)
  have hval (ω : ContactGraphicalSample ℤ) :
      ((((A.map fun q ↦ (q.1 ω, q.2)).filter fun p ↦ decide (0 < p.1 ∧ p.1 ≤ t)).mergeSort
        fun p q ↦ decide (pairRel p q)).map Prod.snd) =
        (List.insertionSort (idxRel f c ω)
          ((List.finRange m).filter fun i ↦ decide (0 < f i ω ∧ f i ω ≤ t))).map c := by
    conv_lhs => rw [(List.map_get_finRange A).symm]
    rw [List.map_map, List.filter_map, List.mergeSort_eq_insertionSort (r := pairRel)]
    change ((List.insertionSort pairRel
      (((List.finRange m).filter fun i ↦ decide (0 < f i ω ∧ f i ω ≤ t)).map
        fun i ↦ (f i ω, c i))).map Prod.snd) = _
    rw [← insertionSort_idx_map, List.map_map]; rfl
  have heq : {ω | ((((A.map fun q ↦ (q.1 ω, q.2)).filter
      fun p ↦ decide (0 < p.1 ∧ p.1 ≤ t)).mergeSort
      fun p q ↦ decide (pairRel p q)).map Prod.snd) = w} =
      ⋃ (idx₁ : List (Fin m)) (idx₂ : List (Fin m)) (_ : idx₂.map c = w),
        {ω | (List.finRange m).filter (fun i ↦ decide (0 < f i ω ∧ f i ω ≤ t)) = idx₁} ∩
          {ω | List.insertionSort (idxRel f c ω) idx₁ = idx₂} := by
    ext ω
    simp only [Set.mem_ofPred_eq, hval ω, Set.mem_iUnion, Set.mem_inter_iff, exists_prop]
    exact ⟨fun hw ↦ ⟨_, _, hw, rfl, rfl⟩, fun ⟨_, _, hw, h1, h2⟩ ↦ h1 ▸ h2 ▸ hw⟩
  rw [heq]
  exact MeasurableSet.iUnion fun idx₁ ↦ MeasurableSet.iUnion fun idx₂ ↦
    MeasurableSet.iUnion fun _ ↦
      (measurableSet_filter_idx_eq hf t (List.finRange m) idx₁).inter
        (measurableSet_insertionSort_idx_eq hf c idx₁ idx₂)

/-- For every fixed bond word $w \in \mathrm{List}\,\mathbb{Z}$, the fiber
`{ω | intervalBondWord bL bR t ω = w}` is a measurable event. -/
theorem measurableSet_intervalBondWord_eq (bL bR : ℤ) (t : ℝ) (w : List ℤ) :
    MeasurableSet {ω | intervalBondWord bL bR t ω = w} := by
  let xs := bondRangeList bL bR
  let cnt (x : ℤ) (ω : ContactGraphicalSample ℤ) : ℕ :=
    ⌊(renewalCount streamNNReal (Real.toNNReal t) (ω (.inl x))).toReal⌋₊
  let slice (cs : Fin xs.length → ℕ) : Set (ContactGraphicalSample ℤ) :=
    ⋂ i : Fin xs.length, {ω | cnt (xs.get i) ω = cs i}
  have hslice_meas (cs : Fin xs.length → ℕ) : MeasurableSet (slice cs) :=
    MeasurableSet.iInter fun i ↦ measurableSet_eq_fun
      ((Nat.measurable_floor.comp
        (measurable_renewalCount measurable_streamNNReal (Real.toNNReal t)).ennreal_toReal).comp
          (measurable_pi_apply (Sum.inl (xs.get i)))) measurable_const
  let symList (cs : Fin xs.length → ℕ) : List ((ContactGraphicalSample ℤ → ℝ) × ℤ) :=
    (List.finRange xs.length).flatMap fun i ↦
      (List.range (cs i)).map fun n ↦ (recoveryArrival (xs.get i) n, xs.get i)
  have hsym_meas (cs : Fin xs.length → ℕ) : ∀ q ∈ symList cs, Measurable q.1 := fun q hq ↦ by
    obtain ⟨i, _, hq'⟩ := List.mem_flatMap.mp hq
    obtain ⟨n, _, rfl⟩ := List.mem_map.mp hq'
    exact measurable_recoveryArrival (xs.get i) n
  have hraw_eq (cs : Fin xs.length → ℕ) {ω : ContactGraphicalSample ℤ} (hω : ω ∈ slice cs) :
      rawIntervalBondPairs bL bR t ω =
        ((symList cs).map fun q ↦ (q.1 ω, q.2)).filter fun p ↦ decide (0 < p.1 ∧ p.1 ≤ t) := by
    change (xs.flatMap fun x ↦
      ((List.range (cnt x ω)).map fun n ↦
        (recoveryArrival x n ω, x)).filter fun p ↦ decide (0 < p.1 ∧ p.1 ≤ t)) = _
    conv_lhs => rw [(List.map_get_finRange xs).symm, List.flatMap_map]
    dsimp only [symList]; rw [List.map_flatMap, List.filter_flatMap]
    refine List.flatMap_congr fun i _ ↦ ?_
    rw [Set.mem_iInter.mp hω i, List.map_map]; rfl
  have hdecomp : {ω | intervalBondWord bL bR t ω = w} =
      ⋃ cs : Fin xs.length → ℕ, slice cs ∩
        {ω | ((((symList cs).map fun q ↦ (q.1 ω, q.2)).filter
          fun p ↦ decide (0 < p.1 ∧ p.1 ≤ t)).mergeSort
          fun p q ↦ decide (pairRel p q)).map Prod.snd = w} := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
    refine ⟨fun hw ↦ ⟨_, Set.mem_iInter.mpr fun _ ↦ rfl, ?_⟩, fun ⟨cs, hω, hw⟩ ↦ ?_⟩
    · simpa only [intervalBondWord, sortedIntervalBondPairs,
        hraw_eq _ (Set.mem_iInter.mpr fun _ ↦ rfl)] using hw
    · simpa only [intervalBondWord, sortedIntervalBondPairs, hraw_eq cs hω] using hw
  rw [hdecomp]
  exact MeasurableSet.iUnion fun cs ↦
    (hslice_meas cs).inter (measurableSet_mergeSort_snd_of_fixed t (symList cs) (hsym_meas cs) w)

/-- Post-composing `intervalBondWord bL bR t` with any map into a measurable space yields a
measurable random variable. -/
theorem measurable_comp_intervalBondWord {β : Type*} [MeasurableSpace β] (bL bR : ℤ) (t : ℝ)
    (g : List ℤ → β) : Measurable fun ω ↦ g (intervalBondWord bL bR t ω) := fun S _ ↦ by
  have heq : (fun ω ↦ g (intervalBondWord bL bR t ω)) ⁻¹' S =
      ⋃ (w : List ℤ) (_ : g w ∈ S), {ω | intervalBondWord bL bR t ω = w} := by ext ω; simp
  rw [heq]
  exact MeasurableSet.iUnion fun w ↦ MeasurableSet.iUnion fun _ ↦
    measurableSet_intervalBondWord_eq bL bR t w

end ListMeasurability

/-! ### Sorting characterization and window restriction on `goodBondSample` -/

private lemma eq_of_pairwise_fst_lt {L₁ L₂ : List (ℝ × ℤ)}
    (h₁ : L₁.Pairwise fun p q ↦ p.1 < q.1) (h₂ : L₂.Pairwise fun p q ↦ p.1 < q.1)
    (hmem : ∀ p, p ∈ L₁ ↔ p ∈ L₂) : L₁ = L₂ := by
  have hnodup₁ : L₁.Nodup := h₁.imp fun h ↦ by rintro rfl; exact lt_irrefl _ h
  have hnodup₂ : L₂.Nodup := h₂.imp fun h ↦ by rintro rfl; exact lt_irrefl _ h
  exact List.Perm.eq_of_pairwise (fun _ _ _ _ hab hba ↦ False.elim (lt_asymm hab hba)) h₁ h₂
    ((List.perm_ext_iff_of_nodup hnodup₁ hnodup₂).mpr hmem)

private lemma arrival_in_Ioc_iff_lt_streamCount {t : ℝ} (ht : 0 ≤ t)
    {ω : ContactGraphicalSample ℤ} (hω : ω ∈ goodBondSample t) (x : ℤ) (n : ℕ) :
    (0 < recoveryArrival x n ω ∧ recoveryArrival x n ω ≤ t) ↔
      n < streamCount (Real.toNNReal t) (ω (.inl x)) := by
  obtain ⟨h1, _⟩ := mem_goodBondSample_iff.mp hω
  have hpos := (h1 x).1; have htend := (h1 x).2
  have h0 : 0 < recoveryArrival x n ω := by
    have h00 : 0 < recoveryArrival x 0 ω := by
      simp [recoveryArrival_def, streamArrival_def, streamPartialSum_succ,
        max_eq_left (hpos 0).le, hpos 0]
    exact h00.trans_le (monotone_streamArrival 1 (ω (.inl x)) (Nat.zero_le n))
  have ht_coe : ((Real.toNNReal t : ℝ≥0) : ℝ) = t := Real.coe_toNNReal t ht
  constructor
  · rintro ⟨_, hle⟩
    by_contra hge
    have hlt := lt_streamPartialSum_of_streamCount_lt htend (Real.toNNReal t)
      (k := n + 1) (by omega)
    have harr : recoveryArrival x n ω = streamPartialSum (n + 1) (ω (.inl x)) := by
      simp [recoveryArrival_def, streamArrival_def]
    linarith
  · intro hlt
    have hle := streamPartialSum_le_of_le_streamCount htend (Real.toNNReal t)
      (k := n + 1) (by omega)
    rw [ht_coe] at hle
    exact ⟨h0, by simpa [recoveryArrival_def, streamArrival_def] using hle⟩

private lemma mem_sortedIntervalBondPairs_iff {t : ℝ} (ht : 0 ≤ t)
    {ω : ContactGraphicalSample ℤ} (hω : ω ∈ goodBondSample t) (bL bR : ℤ) (p : ℝ × ℤ) :
    p ∈ sortedIntervalBondPairs bL bR t ω ↔
      bL < p.2 ∧ p.2 < bR ∧ 0 < p.1 ∧ p.1 ≤ t ∧ ∃ n : ℕ, recoveryArrival p.2 n ω = p.1 := by
  rw [sortedIntervalBondPairs, List.mem_mergeSort, rawIntervalBondPairs, List.mem_flatMap]
  constructor
  · rintro ⟨x, hx, hp⟩
    rw [List.mem_filter, List.mem_map, decide_eq_true_eq] at hp
    obtain ⟨⟨n, _, rfl⟩, hpos, hle⟩ := hp
    obtain ⟨hxL, hxR⟩ := mem_bondRangeList_iff.mp hx
    exact ⟨hxL, hxR, hpos, hle, n, rfl⟩
  · rintro ⟨hxL, hxR, hpos, hle, n, hn⟩
    refine ⟨p.2, mem_bondRangeList_iff.mpr ⟨hxL, hxR⟩, ?_⟩
    rw [List.mem_filter, List.mem_map, decide_eq_true_eq]
    have htoNat : ⌊(renewalCount streamNNReal (Real.toNNReal t) (ω (.inl p.2))).toReal⌋₊ =
        streamCount (Real.toNNReal t) (ω (.inl p.2)) := by
      rw [← natCast_renewalCountNat ((mem_goodBondSample_iff.mp hω).1 p.2).2,
        ENNReal.toReal_natCast, Nat.floor_natCast]; rfl
    rw [htoNat]
    exact ⟨⟨n, List.mem_range.mpr
      ((arrival_in_Ioc_iff_lt_streamCount ht hω p.2 n).mp ⟨hn ▸ hpos, hn ▸ hle⟩),
      Prod.ext hn rfl⟩, hpos, hle⟩

private lemma pairwise_fst_lt_sortedIntervalBondPairs {t : ℝ} {ω : ContactGraphicalSample ℤ}
    (hω : ω ∈ goodBondSample t) (bL bR : ℤ) :
    (sortedIntervalBondPairs bL bR t ω).Pairwise fun p q ↦ p.1 < q.1 := by
  obtain ⟨_, _, hdist, _⟩ := mem_goodBondSample_iff.mp hω
  have hraw_ne : (rawIntervalBondPairs bL bR t ω).Pairwise fun p q ↦ p.1 ≠ q.1 := by
    rw [rawIntervalBondPairs, List.pairwise_flatMap]
    refine ⟨fun x _ ↦ (List.Pairwise.filter _ <| List.pairwise_map.mpr <|
      List.nodup_range.imp fun hne ↦ hdist x x _ _ fun h ↦ hne (Prod.mk.inj h).2), ?_⟩
    refine (nodup_bondRangeList bL bR).imp fun {x₁ x₂} hne p₁ hp₁ p₂ hp₂ ↦ ?_
    rw [List.mem_filter, List.mem_map] at hp₁ hp₂
    obtain ⟨⟨n₁, _, rfl⟩, _⟩ := hp₁; obtain ⟨⟨n₂, _, rfl⟩, _⟩ := hp₂
    exact hdist x₁ x₂ n₁ n₂ fun h ↦ hne (Prod.mk.inj h).1
  have hperm := List.mergeSort_perm (rawIntervalBondPairs bL bR t ω)
    (fun p q ↦ decide (pairRel p q))
  exact List.Pairwise.imp₂
    (fun _ _ hr hne ↦ hr.elim id fun ⟨heq, _⟩ ↦ absurd heq hne)
    (List.pairwise_mergeSort' pairRel (rawIntervalBondPairs bL bR t ω))
    ((hperm.pairwise_iff fun h ↦ Ne.symm h).mpr hraw_ne)

/-- Every bond appearing in `intervalBondWord bL bR t ω` lies strictly inside $(b_L, b_R)$ and is
not silent on $(0, t]$. -/
theorem mem_intervalBondWord_imp {bL bR x : ℤ} {t : ℝ} {ω : ContactGraphicalSample ℤ}
    (hx : x ∈ intervalBondWord bL bR t ω) :
    bL < x ∧ x < bR ∧ ¬ IsSilentBond t x ω := by
  rw [intervalBondWord, List.mem_map] at hx
  obtain ⟨p, hp, rfl⟩ := hx
  rw [sortedIntervalBondPairs, List.mem_mergeSort, rawIntervalBondPairs, List.mem_flatMap] at hp
  obtain ⟨y, hy, hp'⟩ := hp
  rw [List.mem_filter, List.mem_map, decide_eq_true_eq] at hp'
  obtain ⟨⟨n, _, rfl⟩, hpos, hle⟩ := hp'
  exact ⟨(mem_bondRangeList_iff.mp hy).1, (mem_bondRangeList_iff.mp hy).2,
    fun hs ↦ hs n ⟨hpos, hle⟩⟩

theorem not_mem_intervalBondWord_of_isSilentBond {t : ℝ} {x : ℤ} {ω : ContactGraphicalSample ℤ}
    (hs : IsSilentBond t x ω) (bL bR : ℤ) :
    x ∉ intervalBondWord bL bR t ω := fun hx ↦ (mem_intervalBondWord_imp hx).2.2 hs

/-- Window restriction compatibility: on `goodBondSample t` ($t \ge 0$), filtering the bond word of
a larger interval $(b_L', b_R')$ to $(b_L, b_R) \subseteq (b_L', b_R')$ yields
`intervalBondWord bL bR t ω`. -/
theorem intervalBondWord_filter_Ioo {t : ℝ} (ht : 0 ≤ t) {ω : ContactGraphicalSample ℤ}
    (hω : ω ∈ goodBondSample t) {bL' bL bR bR' : ℤ} (hL : bL' ≤ bL) (hR : bR ≤ bR') :
    (intervalBondWord bL' bR' t ω).filter (fun x ↦ decide (bL < x ∧ x < bR)) =
      intervalBondWord bL bR t ω := by
  have hpairs : (sortedIntervalBondPairs bL' bR' t ω).filter
      (fun p ↦ decide (bL < p.2 ∧ p.2 < bR)) = sortedIntervalBondPairs bL bR t ω := by
    refine eq_of_pairwise_fst_lt
      ((pairwise_fst_lt_sortedIntervalBondPairs hω bL' bR').filter _)
      (pairwise_fst_lt_sortedIntervalBondPairs hω bL bR) fun p ↦ ?_
    rw [List.mem_filter, decide_eq_true_eq, mem_sortedIntervalBondPairs_iff ht hω,
      mem_sortedIntervalBondPairs_iff ht hω]
    exact ⟨fun ⟨⟨_, _, h1, h2, h3⟩, hL', hR'⟩ ↦ ⟨hL', hR', h1, h2, h3⟩,
      fun ⟨hL', hR', h1, h2, h3⟩ ↦ ⟨⟨by omega, by omega, h1, h2, h3⟩, hL', hR'⟩⟩
  rw [intervalBondWord, intervalBondWord, ← hpairs, List.filter_map]; rfl

private lemma renewalCount_truncateStream_eq {u : ℝ≥0} {w : ℕ → ℝ}
    (hw : Tendsto (fun n ↦ arrival streamNNReal n w) atTop atTop) :
    renewalCount streamNNReal u (truncateStream u w) = renewalCount streamNNReal u w := by
  have hrc : renewalCount streamNNReal u (truncateStream u w) = (streamCount u w : ℝ≥0∞) := by
    rw [renewalCount_eq_natCast_iff, ← NNReal.coe_le_coe, ← NNReal.coe_lt_coe,
      arrival_streamNNReal_eq_streamPartialSum, arrival_streamNNReal_eq_streamPartialSum,
      streamPartialSum_truncateStream_of_lt u w le_rfl]
    exact ⟨streamPartialSum_le_of_le_streamCount hw u le_rfl,
      lt_streamPartialSum_truncateStream_of_ge u w le_rfl⟩
  rw [hrc, ← natCast_renewalCountNat hw]; rfl

/-- Past-truncating `ω` at horizon $s$ leaves `intervalBondWord bL bR s` unchanged on
`goodBondSample s`. -/
theorem intervalBondWord_truncateSample (s : ℝ) {ω : ContactGraphicalSample ℤ}
    (hω : ω ∈ goodBondSample s) (bL bR : ℤ) :
    intervalBondWord bL bR s (truncateSample 1 (Real.toNNReal s) ω) =
      intervalBondWord bL bR s ω := by
  obtain ⟨h1, _⟩ := mem_goodBondSample_iff.mp hω
  let u := Real.toNNReal s
  have hraw : rawIntervalBondPairs bL bR s (truncateSample 1 u ω) =
      rawIntervalBondPairs bL bR s ω := by
    refine List.flatMap_congr fun x _ ↦ ?_
    rw [truncateSample_inl, renewalCount_truncateStream_eq (h1 x).2]
    refine congrArg (List.filter _) (List.map_congr_left fun n hn ↦ ?_)
    have hn_lt : n < streamCount u (ω (.inl x)) := by
      have hfl : ⌊(renewalCount streamNNReal u (ω (.inl x))).toReal⌋₊ =
          streamCount u (ω (.inl x)) := by
        rw [← natCast_renewalCountNat (h1 x).2, ENNReal.toReal_natCast, Nat.floor_natCast]; rfl
      exact hfl ▸ List.mem_range.mp hn
    congr 1
    simp only [recoveryArrival_def, truncateSample_inl, streamArrival_def, one_pos, ↓reduceIte,
      div_one]
    exact streamPartialSum_truncateStream_of_lt u (ω (.inl x)) (by omega)
  simp [intervalBondWord, sortedIntervalBondPairs, hraw, u]

/-- Deterministic Markov time-concatenation of `intervalBondWord` across `[0, s]` and
`(s, s + h]`. -/
theorem intervalBondWord_add_eq_append {s h : ℝ} (hs : 0 ≤ s) (hh : 0 ≤ h)
    {ω : ContactGraphicalSample ℤ} (hω_s : ω ∈ goodBondSample s)
    (hω_sh : ω ∈ goodBondSample (s + h))
    (hω_shift : timeShiftSample 1 (Real.toNNReal s) ω ∈ goodBondSample h) (bL bR : ℤ) :
    intervalBondWord bL bR (s + h) ω =
      intervalBondWord bL bR s ω ++
        intervalBondWord bL bR h (timeShiftSample 1 (Real.toNNReal s) ω) := by
  obtain ⟨h1_s, h2_s, _, _⟩ := mem_goodBondSample_iff.mp hω_s
  let u := Real.toNNReal s
  have hu : (u : ℝ) = s := Real.coe_toNNReal s hs
  have hpairs : sortedIntervalBondPairs bL bR (s + h) ω =
      sortedIntervalBondPairs bL bR s ω ++
        (sortedIntervalBondPairs bL bR h (timeShiftSample 1 u ω)).map fun q ↦ (s + q.1, q.2) := by
    refine eq_of_pairwise_fst_lt (pairwise_fst_lt_sortedIntervalBondPairs hω_sh bL bR) ?_ fun p ↦ ?_
    · rw [List.pairwise_append]
      refine ⟨pairwise_fst_lt_sortedIntervalBondPairs hω_s bL bR,
        List.pairwise_map.mpr ((pairwise_fst_lt_sortedIntervalBondPairs hω_shift bL bR).imp
          fun hlt ↦ by linarith), fun p hp q' hq' ↦ ?_⟩
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hq'
      have hp_le := ((mem_sortedIntervalBondPairs_iff hs hω_s bL bR p).mp hp).2.2.2.1
      have hq_pos := ((mem_sortedIntervalBondPairs_iff hh hω_shift bL bR q).mp hq).2.2.1
      linarith
    · rw [mem_sortedIntervalBondPairs_iff (add_nonneg hs hh) hω_sh, List.mem_append, List.mem_map]
      have hshift_iff (x : ℤ) {τ : ℝ} (hτ : 0 ≤ τ) :
          (∃ n, recoveryArrival x n (timeShiftSample 1 u ω) = τ) ↔
            ∃ m, recoveryArrival x m ω = s + τ := by
        have hno : ∀ n, streamArrival 1 n (ω (.inl x)) ≠ (u : ℝ) := fun n ↦ by
          simpa [hu, recoveryArrival_def] using h2_s x n
        simpa [recoveryArrival_def, timeShiftSample_inl, hu] using
          mem_range_streamArrival_shiftStream_iff (h1_s x).2 one_pos u hno hτ
      constructor
      · rintro ⟨hpL, hpR, hp_pos, hp_le, m, hm⟩
        by_cases hps : p.1 ≤ s
        · exact Or.inl ((mem_sortedIntervalBondPairs_iff hs hω_s bL bR p).mpr
            ⟨hpL, hpR, hp_pos, hps, m, hm⟩)
        · exact Or.inr ⟨(p.1 - s, p.2), (mem_sortedIntervalBondPairs_iff hh hω_shift bL bR _).mpr
            ⟨hpL, hpR, by linarith, by linarith,
              (hshift_iff p.2 (by linarith)).mpr ⟨m, by linarith⟩⟩, Prod.ext (by ring) rfl⟩
      · rintro (hp1 | ⟨q, hq, rfl⟩)
        · obtain ⟨hpL, hpR, hp_pos, _, m, hm⟩ :=
            (mem_sortedIntervalBondPairs_iff hs hω_s bL bR p).mp hp1
          exact ⟨hpL, hpR, hp_pos, by linarith, m, hm⟩
        · obtain ⟨hqL, hqR, hq_pos, _, n, hn⟩ :=
            (mem_sortedIntervalBondPairs_iff hh hω_shift bL bR q).mp hq
          obtain ⟨m, hm⟩ := (hshift_iff q.2 hq_pos.le).mp ⟨n, hn⟩
          exact ⟨hqL, hqR, by linarith, by linarith, m, hm⟩
  simp only [intervalBondWord, hpairs, List.map_append, List.map_map]; rfl

/-- Almost-sure past-future decomposition of `intervalBondWord` into independent `truncateSample`
and `timeShiftSample` bond words for $s, h \ge 0$. -/
theorem ae_intervalBondWord_add {s h : ℝ} (hs : 0 ≤ s) (hh : 0 ≤ h) :
    ∀ᵐ ω ∂(contactGraphicalMeasure ℤ), ∀ bL bR : ℤ,
      intervalBondWord bL bR (s + h) ω =
        intervalBondWord bL bR s (truncateSample 1 (Real.toNNReal s) ω) ++
          intervalBondWord bL bR h (timeShiftSample 1 (Real.toNNReal s) ω) := by
  filter_upwards [ae_mem_goodBondSample s, ae_mem_goodBondSample (s + h),
    (measurePreserving_timeShiftSample (V := ℤ) 1 (Real.toNNReal s)).quasiMeasurePreserving.ae
      (ae_mem_goodBondSample h)] with ω hω_s hω_sh hω_shift bL bR
  rw [intervalBondWord_truncateSample s hω_s,
    intervalBondWord_add_eq_append hs hh hω_s hω_sh hω_shift]

/-! ### Continuous-time `coloredTASEP`, any-silent-window characterization, and symmetries -/

/-- Continuous-time colored TASEP configuration at horizon $t \in \mathbb{R}$ from initial
configuration $\eta_0 : \mathbb{Z} \to \alpha$, constructed graphically on `goodBondSample t` by
applying `heckeWordDesc` between surrounding silent bonds. -/
def coloredTASEP {α : Type*} [LinearOrder α] (t : ℝ) (η₀ : ℤ → α)
    (ω : ContactGraphicalSample ℤ) (z : ℤ) : α :=
  @dite _ (0 < t ∧ ω ∈ goodBondSample t) (Classical.propDecidable _)
    (fun h ↦ heckeWordDesc
      (intervalBondWord
        (Classical.choose ((mem_goodBondSample_iff.mp h.2).2.2.2 z).1)
        (Classical.choose ((mem_goodBondSample_iff.mp h.2).2.2.2 z).2) t ω) η₀ z)
    (fun _ ↦ η₀ z)

private lemma coloredTASEP_apply_of_pos {α : Type*} [LinearOrder α] {t : ℝ} (ht : 0 < t)
    {ω : ContactGraphicalSample ℤ} (hω : ω ∈ goodBondSample t) (η₀ : ℤ → α) (z : ℤ) :
    coloredTASEP t η₀ ω z =
      heckeWordDesc
        (intervalBondWord
          (Classical.choose ((mem_goodBondSample_iff.mp hω).2.2.2 z).1)
          (Classical.choose ((mem_goodBondSample_iff.mp hω).2.2.2 z).2) t ω) η₀ z := by
  unfold coloredTASEP
  rw [dite_eq_left_of_eq_true (eq_true ⟨ht, hω⟩)]

private lemma coloredTASEP_apply_of_not {α : Type*} [LinearOrder α] {t : ℝ}
    {ω : ContactGraphicalSample ℤ} (h : ¬ (0 < t ∧ ω ∈ goodBondSample t)) (η₀ : ℤ → α) (z : ℤ) :
    coloredTASEP t η₀ ω z = η₀ z := by
  unfold coloredTASEP
  rw [dite_eq_right_of_eq_false (eq_false h)]

/-- On nonpositive horizons $t \le 0$, `coloredTASEP t η₀ ω` equals the initial configuration
$\eta_0$. -/
@[simp, grind =] theorem coloredTASEP_of_nonpos {α : Type*} [LinearOrder α] {t : ℝ} (ht : t ≤ 0)
    (η₀ : ℤ → α) (ω : ContactGraphicalSample ℤ) :
    coloredTASEP t η₀ ω = η₀ :=
  funext fun z ↦ coloredTASEP_apply_of_not (fun ⟨h, _⟩ ↦ by linarith) η₀ z

/-- Any-silent-window characterization: for $t \ge 0$, $\omega \in \mathrm{goodBondSample}\,t$,
and any silent bonds $b_L, b_R$ with $z \in (b_L, b_R] \cap \mathbb{Z}$, `coloredTASEP t η₀ ω z`
agrees with descending $0$-Hecke sorting along `intervalBondWord bL bR t ω`. -/
theorem coloredTASEP_eq_heckeWordDesc {α : Type*} [LinearOrder α] {t : ℝ} (ht : 0 ≤ t)
    {ω : ContactGraphicalSample ℤ} (hω : ω ∈ goodBondSample t) {bL bR : ℤ}
    (hbL : IsSilentBond t bL ω) (hbR : IsSilentBond t bR ω) (η₀ : ℤ → α) {z : ℤ}
    (hz : z ∈ Set.Ioc bL bR) :
    coloredTASEP t η₀ ω z = heckeWordDesc (intervalBondWord bL bR t ω) η₀ z := by
  rcases eq_or_lt_of_le ht with rfl | hpos
  · simp
  · rw [coloredTASEP_apply_of_pos hpos hω]
    set bL₀ := Classical.choose ((mem_goodBondSample_iff.mp hω).2.2.2 z).1
    set bR₀ := Classical.choose ((mem_goodBondSample_iff.mp hω).2.2.2 z).2
    have hbL₀_spec := Classical.choose_spec ((mem_goodBondSample_iff.mp hω).2.2.2 z).1
    have hbR₀_spec := Classical.choose_spec ((mem_goodBondSample_iff.mp hω).2.2.2 z).2
    let BL := min bL bL₀
    let BR := max bR bR₀
    have h1 : heckeWordDesc (intervalBondWord BL BR t ω) η₀ z =
        heckeWordDesc (intervalBondWord bL bR t ω) η₀ z := by
      rw [heckeWordDesc_filter_Ioo_of_mem_Ioc
          (not_mem_intervalBondWord_of_isSilentBond hbL BL BR)
          (not_mem_intervalBondWord_of_isSilentBond hbR BL BR) η₀ hz,
        intervalBondWord_filter_Ioo ht hω (min_le_left _ _) (le_max_left _ _)]
    have h2 : heckeWordDesc (intervalBondWord BL BR t ω) η₀ z =
        heckeWordDesc (intervalBondWord bL₀ bR₀ t ω) η₀ z := by
      rw [heckeWordDesc_filter_Ioo_of_mem_Ioc
          (not_mem_intervalBondWord_of_isSilentBond hbL₀_spec.2 BL BR)
          (not_mem_intervalBondWord_of_isSilentBond hbR₀_spec.2 BL BR) η₀
            ⟨hbL₀_spec.1, hbR₀_spec.1⟩,
        intervalBondWord_filter_Ioo ht hω (min_le_right _ _) (le_max_right _ _)]
    exact h2.symm.trans h1

/-- Pointwise measurability of `coloredTASEP` at any site $z \in \mathbb{Z}$. -/
theorem measurable_coloredTASEP_apply {α : Type*} [LinearOrder α] [MeasurableSpace α]
    (t : ℝ) (η₀ : ℤ → α) (z : ℤ) :
    Measurable fun ω ↦ coloredTASEP t η₀ ω z := by
  classical
  by_cases ht : t ≤ 0
  · rw [show (fun ω ↦ coloredTASEP t η₀ ω z) = fun _ ↦ η₀ z from
      funext fun ω ↦ congrFun (coloredTASEP_of_nonpos ht η₀ ω) z]
    exact measurable_const
  · have hpos : 0 < t := not_le.mp ht
    intro S hS
    let E (p : ℤ × ℤ) : Set (ContactGraphicalSample ℤ) :=
      goodBondSample t ∩ {ω | IsSilentBond t p.1 ω} ∩ {ω | IsSilentBond t p.2 ω}
    have hE (p : ℤ × ℤ) : MeasurableSet (E p) :=
      ((measurableSet_goodBondSample t).inter (measurableSet_isSilentBond t p.1)).inter
        (measurableSet_isSilentBond t p.2)
    have hpre : (fun ω ↦ coloredTASEP t η₀ ω z) ⁻¹' S =
        ((goodBondSample t)ᶜ ∩ {ω | η₀ z ∈ S}) ∪
          ⋃ (p : ℤ × ℤ) (_ : p.1 < z ∧ z ≤ p.2),
            E p ∩ (fun ω ↦ heckeWordDesc (intervalBondWord p.1 p.2 t ω) η₀ z) ⁻¹' S := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff,
        Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
      by_cases hω : ω ∈ goodBondSample t
      · simp only [hω, not_true_eq_false, false_and, false_or]
        constructor
        · intro hval
          obtain ⟨bL, hbL_lt, hbL⟩ := ((mem_goodBondSample_iff.mp hω).2.2.2 z).1
          obtain ⟨bR, hbR_ge, hbR⟩ := ((mem_goodBondSample_iff.mp hω).2.2.2 z).2
          refine ⟨(bL, bR), ⟨hbL_lt, hbR_ge⟩, ⟨⟨hω, hbL⟩, hbR⟩, ?_⟩
          rwa [← coloredTASEP_eq_heckeWordDesc hpos.le hω hbL hbR η₀ ⟨hbL_lt, hbR_ge⟩]
        · rintro ⟨p, ⟨hp1, hp2⟩, ⟨⟨_, hbL⟩, hbR⟩, hval⟩
          rwa [coloredTASEP_eq_heckeWordDesc hpos.le hω hbL hbR η₀ ⟨hp1, hp2⟩]
      · rw [coloredTASEP_apply_of_not fun ⟨_, h⟩ ↦ hω h]
        simp only [hω, not_false_eq_true, true_and]
        exact ⟨Or.inl, fun h ↦ h.elim id fun ⟨_, _, ⟨⟨hg, _⟩, _⟩, _⟩ ↦ absurd hg hω⟩
    rw [hpre]
    refine ((measurableSet_goodBondSample t).compl.inter (MeasurableSet.const _)).union ?_
    exact MeasurableSet.iUnion fun p ↦ MeasurableSet.iUnion fun _ ↦
      (hE p).inter (measurable_comp_intervalBondWord p.1 p.2 t
        (fun w ↦ heckeWordDesc w η₀ z) hS)

/-- Joint product measurability of `coloredTASEP t η₀` into $\mathbb{Z} \to \alpha$. -/
theorem measurable_coloredTASEP {α : Type*} [LinearOrder α] [MeasurableSpace α]
    (t : ℝ) (η₀ : ℤ → α) :
    Measurable (coloredTASEP t η₀) :=
  measurable_pi_iff.mpr (measurable_coloredTASEP_apply t η₀)

private lemma heckeWordDesc_intervalBondWord_outside {α : Type*} [LinearOrder α]
    (bL bR : ℤ) (t : ℝ) (ω : ContactGraphicalSample ℤ) (η₀ : ℤ → α) {u : ℤ}
    (hu : u ∉ Set.Ioc bL bR) :
    heckeWordDesc (intervalBondWord bL bR t ω) η₀ u = η₀ u := by
  have hall : ∀ x ∈ intervalBondWord bL bR t ω, u ≠ x ∧ u ≠ x + 1 := fun x hx ↦ by
    obtain ⟨hL, hR, _⟩ := mem_intervalBondWord_imp hx
    rw [Set.mem_Ioc, not_and_or] at hu
    rcases hu with huL | huR <;> exact ⟨by omega, by omega⟩
  suffices ∀ w : List ℤ, (∀ x ∈ w, u ≠ x ∧ u ≠ x + 1) → heckeWordDesc w η₀ u = η₀ u from
    this _ hall
  intro w hw
  induction w generalizing η₀ with
  | nil => simp
  | cons x ws ih =>
    have hx := hw x List.mem_cons_self
    rw [heckeWordDesc_cons, ih _ fun y hy ↦ hw y (List.mem_cons_of_mem x hy),
      heckeDescStep_of_ne η₀ hx.1 hx.2]

/-- `coloredTASEP` preserves bijectivity of the initial configuration $\eta_0$ for every $t$ and
every graphical sample $\omega$. -/
theorem bijective_coloredTASEP {α : Type*} [LinearOrder α] (t : ℝ) {η₀ : ℤ → α}
    (hη₀ : Function.Bijective η₀) (ω : ContactGraphicalSample ℤ) :
    Function.Bijective (coloredTASEP t η₀ ω) := by
  by_cases h : 0 < t ∧ ω ∈ goodBondSample t
  · obtain ⟨hpos, hω⟩ := h
    have hsil := (mem_goodBondSample_iff.mp hω).2.2.2
    constructor
    · intro z₁ z₂ heq
      obtain ⟨bL, hbL_lt, hbL⟩ := (hsil (min z₁ z₂)).1
      obtain ⟨bR, hbR_ge, hbR⟩ := (hsil (max z₁ z₂)).2
      rw [coloredTASEP_eq_heckeWordDesc hpos.le hω hbL hbR η₀ ⟨by omega, by omega⟩,
        coloredTASEP_eq_heckeWordDesc hpos.le hω hbL hbR η₀ ⟨by omega, by omega⟩] at heq
      exact (bijective_heckeWordDesc _ hη₀).1 heq
    · intro a
      obtain ⟨y, rfl⟩ := hη₀.2 a
      obtain ⟨bL, hbL_lt, hbL⟩ := (hsil y).1
      obtain ⟨bR, hbR_ge, hbR⟩ := (hsil y).2
      obtain ⟨z, hz_eq⟩ := (bijective_heckeWordDesc (intervalBondWord bL bR t ω) hη₀).2 (η₀ y)
      have hz_in : z ∈ Set.Ioc bL bR := by
        by_contra hz_out
        rw [heckeWordDesc_intervalBondWord_outside bL bR t ω η₀ hz_out] at hz_eq
        exact hz_out (hη₀.1 hz_eq ▸ ⟨hbL_lt, hbR_ge⟩)
      exact ⟨z, (coloredTASEP_eq_heckeWordDesc hpos.le hω hbL hbR η₀ hz_in).trans hz_eq⟩
  · rwa [show coloredTASEP t η₀ ω = η₀ from funext (coloredTASEP_apply_of_not h η₀)]

/-- Strictly monotone relabeling equivariance of `coloredTASEP`. -/
theorem comp_coloredTASEP_of_strictMono {α β : Type*} [LinearOrder α] [LinearOrder β]
    {f : α → β} (hf : StrictMono f) (t : ℝ) (η₀ : ℤ → α) (ω : ContactGraphicalSample ℤ) :
    f ∘ coloredTASEP t η₀ ω = coloredTASEP t (f ∘ η₀) ω := by
  ext z
  by_cases h : 0 < t ∧ ω ∈ goodBondSample t
  · simp only [Function.comp_apply, coloredTASEP_apply_of_pos h.1 h.2]
    exact congrFun (comp_heckeWordDesc_of_strictMono hf _ η₀) z
  · simp [coloredTASEP_apply_of_not h]

/-- Strictly antitone relabeling equivariance of `coloredTASEP` (at any silent window). -/
theorem comp_coloredTASEP_of_strictAnti {α β : Type*} [LinearOrder α] [LinearOrder β]
    {f : α → β} (hf : StrictAnti f) {t : ℝ} (ht : 0 ≤ t) {ω : ContactGraphicalSample ℤ}
    (hω : ω ∈ goodBondSample t) {bL bR : ℤ} (hbL : IsSilentBond t bL ω)
    (hbR : IsSilentBond t bR ω) (η₀ : ℤ → α) {z : ℤ} (hz : z ∈ Set.Ioc bL bR) :
    f (coloredTASEP t η₀ ω z) =
      heckeWordAsc (intervalBondWord bL bR t ω) (f ∘ η₀) z := by
  rw [coloredTASEP_eq_heckeWordDesc ht hω hbL hbR η₀ hz]
  exact congrFun (comp_heckeWordDesc_of_strictAnti hf _ η₀) z

/-- Spatial translation equivariance of `coloredTASEP` under `comapGraphicalSample (· + c)`. -/
theorem coloredTASEP_comap_add {α : Type*} [LinearOrder α] (t : ℝ) (c : ℤ) (η₀ : ℤ → α)
    (ω : ContactGraphicalSample ℤ) (y : ℤ) :
    coloredTASEP t (fun z ↦ η₀ (z + c)) (comapGraphicalSample (· + c) ω) y =
      coloredTASEP t η₀ ω (y + c) := by
  let ω' := comapGraphicalSample (· + c) ω
  have hsil : ∀ x : ℤ, IsSilentBond t x ω' ↔ IsSilentBond t (x + c) ω := fun x ↦ by
    simp [isSilentBond_iff, recoveryArrival_def, ω']
  have hgood : ω' ∈ goodBondSample t ↔ ω ∈ goodBondSample t := by
    rw [mem_goodBondSample_iff, mem_goodBondSample_iff]
    refine ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨fun x ↦ by simpa [ω'] using h1 (x - c),
      fun x n ↦ by simpa [recoveryArrival_def, ω'] using h2 (x - c) n,
      fun x₁ x₂ n₁ n₂ hne ↦ by
        simpa [recoveryArrival_def, ω'] using
          h3 (x₁ - c) (x₂ - c) n₁ n₂ fun h ↦ hne <| Prod.ext
            (by have := (Prod.mk.inj h).1; omega) (Prod.mk.inj h).2,
      fun a ↦ ?_⟩,
      fun ⟨h1, h2, h3, h4⟩ ↦ ⟨fun x ↦ by simpa [ω'] using h1 (x + c),
        fun x n ↦ by simpa [recoveryArrival_def, ω'] using h2 (x + c) n,
        fun x₁ x₂ n₁ n₂ hne ↦ by
          simpa [recoveryArrival_def, ω'] using
            h3 (x₁ + c) (x₂ + c) n₁ n₂ fun h ↦ hne <| Prod.ext
              (by have := (Prod.mk.inj h).1; omega) (Prod.mk.inj h).2,
        fun a ↦ ?_⟩⟩
    · obtain ⟨bL, _, hbL2⟩ := (h4 (a - c)).1; obtain ⟨bR, _, hbR2⟩ := (h4 (a - c)).2
      exact ⟨⟨bL + c, by omega, (hsil bL).mp hbL2⟩, ⟨bR + c, by omega, (hsil bR).mp hbR2⟩⟩
    · obtain ⟨bL, _, hbL2⟩ := (h4 (a + c)).1; obtain ⟨bR, _, hbR2⟩ := (h4 (a + c)).2
      exact ⟨⟨bL - c, by omega, (hsil (bL - c)).mpr (by simpa using hbL2)⟩,
        ⟨bR - c, by omega, (hsil (bR - c)).mpr (by simpa using hbR2)⟩⟩
  by_cases h : 0 < t ∧ ω ∈ goodBondSample t
  · obtain ⟨hpos, hω⟩ := h
    have hω' : ω' ∈ goodBondSample t := hgood.mpr hω
    obtain ⟨bL, hbL_lt, hbL⟩ := ((mem_goodBondSample_iff.mp hω').2.2.2 y).1
    obtain ⟨bR, hbR_ge, hbR⟩ := ((mem_goodBondSample_iff.mp hω').2.2.2 y).2
    have hword : (intervalBondWord bL bR t ω').map (· + c) =
        intervalBondWord (bL + c) (bR + c) t ω := by
      have hpairs : (sortedIntervalBondPairs bL bR t ω').map (fun p ↦ (p.1, p.2 + c)) =
          sortedIntervalBondPairs (bL + c) (bR + c) t ω := by
        refine eq_of_pairwise_fst_lt (List.pairwise_map.mpr
            (pairwise_fst_lt_sortedIntervalBondPairs hω' bL bR))
          (pairwise_fst_lt_sortedIntervalBondPairs hω (bL + c) (bR + c)) fun p ↦ ?_
        rw [List.mem_map, mem_sortedIntervalBondPairs_iff hpos.le hω]
        constructor
        · rintro ⟨q, hq, rfl⟩
          obtain ⟨hqL, hqR, hq1, hq2, n, hn⟩ :=
            (mem_sortedIntervalBondPairs_iff hpos.le hω' bL bR q).mp hq
          exact ⟨by omega, by omega, hq1, hq2, n, by simpa [recoveryArrival_def, ω'] using hn⟩
        · rintro ⟨hpL, hpR, hp1, hp2, n, hn⟩
          refine ⟨(p.1, p.2 - c), (mem_sortedIntervalBondPairs_iff hpos.le hω' bL bR _).mpr
            ⟨by omega, by omega, hp1, hp2, n, ?_⟩, Prod.ext rfl (by omega)⟩
          simpa [recoveryArrival_def, ω'] using hn
      rw [intervalBondWord, intervalBondWord, ← hpairs, List.map_map, List.map_map]; rfl
    rw [coloredTASEP_eq_heckeWordDesc hpos.le hω' hbL hbR _ ⟨hbL_lt, hbR_ge⟩,
      coloredTASEP_eq_heckeWordDesc hpos.le hω ((hsil bL).mp hbL) ((hsil bR).mp hbR) _
        ⟨by omega, by omega⟩, ← hword]
    simpa [sub_add_cancel] using
      (heckeWordDesc_map_add_apply (intervalBondWord bL bR t ω') c (fun z ↦ η₀ (z + c)) y).symm
  · rw [coloredTASEP_apply_of_not (fun ⟨ht, hg⟩ ↦ h ⟨ht, hgood.mp hg⟩),
      coloredTASEP_apply_of_not h]

/-! ### Rainbow TASEP, Amir–Angel–Valkó color-position symmetry, and particle-hole duality -/

theorem bijective_rainbowConfig : Function.Bijective rainbowConfig := by
  rw [rainbowConfig_def]; exact (Equiv.neg ℤ).bijective

/-- Continuous-time rainbow TASEP permutation on $\mathbb{Z}$ starting from $x \mapsto -x$. -/
def rainbowTASEP (t : ℝ) (ω : ContactGraphicalSample ℤ) : Equiv.Perm ℤ :=
  Equiv.ofBijective (coloredTASEP t rainbowConfig ω)
    (bijective_coloredTASEP t bijective_rainbowConfig ω)

theorem rainbowTASEP_def (t : ℝ) (ω : ContactGraphicalSample ℤ) :
    rainbowTASEP t ω = Equiv.ofBijective (coloredTASEP t rainbowConfig ω)
      (bijective_coloredTASEP t bijective_rainbowConfig ω) := by rfl

@[simp, grind =] theorem coe_rainbowTASEP (t : ℝ) (ω : ContactGraphicalSample ℤ) :
    ⇑(rainbowTASEP t ω) = coloredTASEP t rainbowConfig ω := by rfl

theorem rainbowTASEP_apply (t : ℝ) (ω : ContactGraphicalSample ℤ) (z : ℤ) :
    rainbowTASEP t ω z = coloredTASEP t rainbowConfig ω z := by rfl

private lemma streamPartialSum_timeRevStream_lt_local {u : ℝ≥0} {w : ℕ → ℝ}
    (hpos : ∀ k, 0 < w k) (htend : Tendsto (fun k ↦ arrival streamNNReal k w) atTop atTop)
    (hno : ∀ k, streamPartialSum (k + 1) w ≠ (u : ℝ)) {j : ℕ} (hj : j < streamCount u w) :
    streamPartialSum (j + 1) (timeRevStream u w) =
      (u : ℝ) - streamPartialSum (streamCount u w - j) w := by
  obtain ⟨m, hm⟩ : ∃ m, streamCount u w = m + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
  have hlt_u : streamPartialSum (m + 1) w < (u : ℝ) :=
    lt_of_le_of_ne (streamPartialSum_le_of_le_streamCount htend u (by omega)) (hno m)
  have hsum_w : ∀ k, ∑ i ∈ Finset.range k, w i = streamPartialSum k w := fun k ↦
    Finset.sum_congr rfl fun i _ ↦ (max_eq_left (hpos i).le).symm
  induction j with
  | zero =>
    have h0 : timeRevStream u w 0 = (u : ℝ) - streamPartialSum (m + 1) w := by
      simp [timeRevStream_def, hm, hsum_w]
    rw [streamPartialSum_succ, streamPartialSum_zero, zero_add, h0,
      max_eq_left (sub_nonneg.mpr hlt_u.le), hm, Nat.sub_zero]
  | succ j ih =>
    have hstep : timeRevStream u w (j + 1) = w (m - j) := by
      simp only [timeRevStream_def, hm, Nat.succ_ne_zero, ↓reduceIte, show j + 1 < m + 1 by omega]
      congr 1; omega
    rw [streamPartialSum_succ (j + 1), ih (by omega), hstep, max_eq_left (hpos (m - j)).le,
      show streamCount u w - j = (m - j) + 1 by omega,
      show streamCount u w - (j + 1) = m - j by omega,
      streamPartialSum_succ (m - j), max_eq_left (hpos (m - j)).le]; ring

private lemma lt_streamPartialSum_timeRevStream_ge_local {u : ℝ≥0} {w : ℕ → ℝ}
    (hpos : ∀ k, 0 < w k) (htend : Tendsto (fun k ↦ arrival streamNNReal k w) atTop atTop)
    (hno : ∀ k, streamPartialSum (k + 1) w ≠ (u : ℝ)) {j : ℕ} (hj : streamCount u w ≤ j) :
    (u : ℝ) < streamPartialSum (j + 1) (timeRevStream u w) := by
  refine lt_of_lt_of_le ?_
    (monotone_streamPartialSum (timeRevStream u w) (Nat.add_le_add_right hj 1))
  cases hn : streamCount u w with
  | zero =>
    have h0 : timeRevStream u w 0 = w 0 := by simp [timeRevStream_def, hn]
    simpa [streamPartialSum_succ, h0] using
      lt_streamPartialSum_of_streamCount_lt htend u (k := 1) (by omega)
  | succ m =>
    have hgt := lt_streamPartialSum_of_streamCount_lt htend u (k := m + 2) (by omega)
    have hprev : streamPartialSum (m + 1) (timeRevStream u w) = (u : ℝ) - w 0 := by
      simpa [show streamCount u w - m = 1 by omega, streamPartialSum_succ,
        max_eq_left (hpos 0).le] using
        streamPartialSum_timeRevStream_lt_local hpos htend hno (j := m) (by omega)
    have hsum_w : ∑ i ∈ Finset.range (m + 2), w i = streamPartialSum (m + 2) w :=
      Finset.sum_congr rfl fun i _ ↦ (max_eq_left (hpos i).le).symm
    have hlast : timeRevStream u w (m + 1) = w 0 + streamPartialSum (m + 2) w - (u : ℝ) := by
      simp [timeRevStream_def, hn, hsum_w]
    have hlast_pos : 0 < timeRevStream u w (m + 1) := by linarith [hpos 0]
    change (u : ℝ) < streamPartialSum (m + 1 + 1) (timeRevStream u w)
    rw [streamPartialSum_succ (m + 1), hprev, max_eq_left hlast_pos.le, hlast]; linarith

private lemma recoveryArrival_eq_streamPartialSum (x : ℤ) (n : ℕ)
    (ω : ContactGraphicalSample ℤ) :
    recoveryArrival x n ω = streamPartialSum (n + 1) (ω (.inl x)) := by
  rw [recoveryArrival_def, streamArrival_def, ite_eq_left_iff.mpr fun h ↦ absurd one_pos h,
    div_one]

/-- Time reversal `timeRevSample 1 t` preserves silent bonds on `goodBondSample t` ($t \ge 0$). -/
theorem isSilentBond_timeRevSample_iff {t : ℝ} (ht : 0 ≤ t) {ω : ContactGraphicalSample ℤ}
    (hω : ω ∈ goodBondSample t) (b : ℤ) :
    IsSilentBond t b (timeRevSample 1 t ω) ↔ IsSilentBond t b ω := by
  obtain ⟨h1, h2, _, _⟩ := mem_goodBondSample_iff.mp hω
  let u := Real.toNNReal t
  have hu : (u : ℝ) = t := Real.coe_toNNReal t ht
  have hpos := (h1 b).1; have htend := (h1 b).2
  have hno : ∀ k, streamPartialSum (k + 1) (ω (.inl b)) ≠ (u : ℝ) := fun k ↦ by
    simpa [hu, recoveryArrival_eq_streamPartialSum] using h2 b k
  constructor
  · intro hrev n ⟨hn_pos, hn_le⟩
    have hn_lt : n < streamCount u (ω (.inl b)) :=
      (arrival_in_Ioc_iff_lt_streamCount ht hω b n).mp ⟨hn_pos, hn_le⟩
    let j := streamCount u (ω (.inl b)) - 1 - n
    have hsum := streamPartialSum_timeRevStream_lt_local hpos htend hno (j := j) (by omega)
    rw [show streamCount u (ω (.inl b)) - j = n + 1 by omega, hu] at hsum
    have harr_lt_t : recoveryArrival b n ω < t := lt_of_le_of_ne hn_le (h2 b n)
    have hrev_j : recoveryArrival b j (timeRevSample 1 t ω) = t - recoveryArrival b n ω := by
      rw [recoveryArrival_eq_streamPartialSum, timeRevSample_inl,
        recoveryArrival_eq_streamPartialSum, hsum]
    exact hrev j ⟨by linarith, by linarith⟩
  · intro hsil j ⟨hj_pos, hj_le⟩
    by_cases hj_lt : j < streamCount u (ω (.inl b))
    · exact hsil 0 ((arrival_in_Ioc_iff_lt_streamCount ht hω b 0).mpr (Nat.zero_lt_of_lt hj_lt))
    · have hgt := lt_streamPartialSum_timeRevStream_ge_local hpos htend hno (not_lt.mp hj_lt)
      rw [hu, ← timeRevSample_inl 1 t ω b, ← recoveryArrival_eq_streamPartialSum] at hgt
      linarith

/-- Time reversal `timeRevSample 1 t` reverses the chronological bond word `intervalBondWord` on
`goodBondSample t` ($t \ge 0$). -/
theorem intervalBondWord_timeRevSample {t : ℝ} (ht : 0 ≤ t) {ω : ContactGraphicalSample ℤ}
    (hω : ω ∈ goodBondSample t) (hω' : timeRevSample 1 t ω ∈ goodBondSample t) (bL bR : ℤ) :
    intervalBondWord bL bR t (timeRevSample 1 t ω) =
      (intervalBondWord bL bR t ω).reverse := by
  obtain ⟨h1, h2, _, _⟩ := mem_goodBondSample_iff.mp hω
  obtain ⟨_, h2', _, _⟩ := mem_goodBondSample_iff.mp hω'
  let u := Real.toNNReal t
  have hu : (u : ℝ) = t := Real.coe_toNNReal t ht
  have hpairs : sortedIntervalBondPairs bL bR t (timeRevSample 1 t ω) =
      ((sortedIntervalBondPairs bL bR t ω).reverse).map fun p ↦ (t - p.1, p.2) := by
    refine eq_of_pairwise_fst_lt
      (pairwise_fst_lt_sortedIntervalBondPairs hω' bL bR) ?_ fun p ↦ ?_
    · rw [List.pairwise_map, List.pairwise_reverse]
      exact (pairwise_fst_lt_sortedIntervalBondPairs hω bL bR).imp fun h ↦ by linarith
    · rw [mem_sortedIntervalBondPairs_iff ht hω', List.mem_map]
      constructor
      · rintro ⟨hpL, hpR, hp_pos, hp_le, j, hj⟩
        have hpos := (h1 p.2).1; have htend := (h1 p.2).2
        have hno : ∀ k, streamPartialSum (k + 1) (ω (.inl p.2)) ≠ (u : ℝ) := fun k ↦ by
          simpa [hu, recoveryArrival_eq_streamPartialSum] using h2 p.2 k
        have hj_lt : j < streamCount u (ω (.inl p.2)) := by
          by_contra hge
          have hgt := lt_streamPartialSum_timeRevStream_ge_local hpos htend hno (not_lt.mp hge)
          rw [hu, ← timeRevSample_inl 1 t ω p.2, ← recoveryArrival_eq_streamPartialSum] at hgt
          linarith
        have hsum := streamPartialSum_timeRevStream_lt_local hpos htend hno hj_lt
        let n := streamCount u (ω (.inl p.2)) - 1 - j
        rw [show streamCount u (ω (.inl p.2)) - j = n + 1 by omega, hu] at hsum
        have hp_lt_t : p.1 < t := lt_of_le_of_ne hp_le (hj ▸ h2' p.2 j)
        have hn_eq : recoveryArrival p.2 n ω = t - p.1 := by
          rw [recoveryArrival_eq_streamPartialSum, timeRevSample_inl, hsum] at hj
          rw [recoveryArrival_eq_streamPartialSum]; linarith
        exact ⟨(t - p.1, p.2), List.mem_reverse.mpr
          ((mem_sortedIntervalBondPairs_iff ht hω bL bR _).mpr
            ⟨hpL, hpR, by linarith, by linarith, n, hn_eq⟩), Prod.ext (by ring) rfl⟩
      · rintro ⟨q, hq, rfl⟩
        obtain ⟨hqL, hqR, hq_pos, hq_le, n, hn⟩ :=
          (mem_sortedIntervalBondPairs_iff ht hω bL bR q).mp (List.mem_reverse.mp hq)
        have hq_lt_t : q.1 < t := lt_of_le_of_ne hq_le (hn ▸ h2 q.2 n)
        have hpos := (h1 q.2).1; have htend := (h1 q.2).2
        have hno : ∀ k, streamPartialSum (k + 1) (ω (.inl q.2)) ≠ (u : ℝ) := fun k ↦ by
          simpa [hu, recoveryArrival_eq_streamPartialSum] using h2 q.2 k
        have hn_lt : n < streamCount u (ω (.inl q.2)) :=
          (arrival_in_Ioc_iff_lt_streamCount ht hω q.2 n).mp ⟨hn ▸ hq_pos, hn ▸ hq_le⟩
        let j := streamCount u (ω (.inl q.2)) - 1 - n
        have hsum := streamPartialSum_timeRevStream_lt_local hpos htend hno (j := j) (by omega)
        rw [show streamCount u (ω (.inl q.2)) - j = n + 1 by omega, hu] at hsum
        have hj_eq : recoveryArrival q.2 j (timeRevSample 1 t ω) = t - q.1 := by
          rw [recoveryArrival_eq_streamPartialSum, timeRevSample_inl, hsum,
            ← recoveryArrival_eq_streamPartialSum, hn]
        exact ⟨hqL, hqR, by linarith, by linarith, j, hj_eq⟩
  rw [intervalBondWord, intervalBondWord, hpairs, List.map_map, ← List.map_reverse]; rfl

private lemma measurable_rainbowTASEP_symm_apply (t : ℝ) (y : ℤ) :
    Measurable fun ω ↦ (rainbowTASEP t ω).symm y := by
  intro S _
  have heq : (fun ω ↦ (rainbowTASEP t ω).symm y) ⁻¹' S =
      ⋃ (z : ℤ) (_ : z ∈ S), (fun ω ↦ rainbowTASEP t ω z) ⁻¹' {y} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_singleton_iff, exists_prop]
    exact ⟨fun h ↦ ⟨(rainbowTASEP t ω).symm y, h, (rainbowTASEP t ω).apply_symm_apply y⟩,
      fun ⟨z, hz, heq⟩ ↦ by rwa [← heq, (rainbowTASEP t ω).symm_apply_apply]⟩
  rw [heq]
  exact MeasurableSet.iUnion fun z ↦ MeasurableSet.iUnion fun _ ↦
    measurable_coloredTASEP_apply t rainbowConfig z (measurableSet_singleton y)

private lemma identDistrib_comp_measurePreserving {Ω β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace β] {μ : Measure Ω} {g : Ω → Ω} (hmp : MeasurePreserving g μ μ)
    {F : Ω → β} (hF : Measurable F) :
    IdentDistrib (F ∘ g) F μ μ :=
  ⟨(hF.comp hmp.measurable).aemeasurable, hF.aemeasurable,
    by rw [← Measure.map_map hF hmp.measurable, hmp.map_eq]⟩

/-- **Amir–Angel–Valkó Color-Position Symmetry**: for $t \ge 0$, the joint negated label field
`x ↦ -(rainbowTASEP t ω x)` has the exact same law on $\mathbb{Z} \to \mathbb{Z}$ as the inverse
position field `x ↦ (rainbowTASEP t ω).symm (-x)`. -/
theorem identDistrib_rainbowTASEP_colorPosition {t : ℝ} (ht : 0 ≤ t) :
    IdentDistrib (fun ω (x : ℤ) ↦ -(rainbowTASEP t ω x))
      (fun ω (x : ℤ) ↦ (rainbowTASEP t ω).symm (-x))
      (contactGraphicalMeasure ℤ) (contactGraphicalMeasure ℤ) := by
  let F (ω : ContactGraphicalSample ℤ) : ℤ → ℤ := fun x ↦ -(rainbowTASEP t ω x)
  let G (ω : ContactGraphicalSample ℤ) : ℤ → ℤ := fun x ↦ (rainbowTASEP t ω).symm (-x)
  have hF : Measurable F := measurable_pi_iff.mpr fun x ↦
    measurable_neg.comp (measurable_coloredTASEP_apply t rainbowConfig x)
  have hmp := measurePreserving_timeRevSample (V := ℤ) 1 t
  have hid_rev := identDistrib_comp_measurePreserving hmp hF
  have hae : (F ∘ timeRevSample 1 t) =ᵐ[contactGraphicalMeasure ℤ] G := by
    filter_upwards [ae_mem_goodBondSample t,
      hmp.quasiMeasurePreserving.ae (ae_mem_goodBondSample t)] with ω hω hω'
    ext x
    obtain ⟨bL, hbL_lt, hbL⟩ := ((mem_goodBondSample_iff.mp hω).2.2.2 x).1
    obtain ⟨bR, hbR_ge, hbR⟩ := ((mem_goodBondSample_iff.mp hω).2.2.2 x).2
    have hx : x ∈ Set.Ioc bL bR := ⟨hbL_lt, hbR_ge⟩
    let w := intervalBondWord bL bR t ω
    have hbL' := (isSilentBond_timeRevSample_iff ht hω bL).mpr hbL
    have hbR' := (isSilentBond_timeRevSample_iff ht hω bR).mpr hbR
    have hLHS : F (timeRevSample 1 t ω) x = -(rainbowPermWord w.reverse x) := by
      simp only [F, rainbowTASEP_apply]
      rw [coloredTASEP_eq_heckeWordDesc ht hω' hbL' hbR' rainbowConfig hx,
        intervalBondWord_timeRevSample ht hω hω' bL bR, ← coe_rainbowPermWord_eq_rainbowConfig]
    let z := (rainbowPermWord w).symm (-x)
    have hz_in : z ∈ Set.Ioc bL bR := by
      by_contra hz_out
      have happ : rainbowPermWord w z = -x := (rainbowPermWord w).apply_symm_apply (-x)
      rw [show rainbowPermWord w z = heckeWordDesc w rainbowConfig z from
          congrFun (coe_rainbowPermWord_eq_rainbowConfig w) z,
        heckeWordDesc_intervalBondWord_outside bL bR t ω rainbowConfig hz_out,
        rainbowConfig_apply] at happ
      exact hz_out ((neg_inj.mp happ) ▸ hx)
    have hRHS : G ω x = z := by
      refine (rainbowTASEP t ω).injective ?_
      dsimp only [G]
      rw [(rainbowTASEP t ω).apply_symm_apply, rainbowTASEP_apply,
        coloredTASEP_eq_heckeWordDesc ht hω hbL hbR rainbowConfig hz_in,
        ← congrFun (coe_rainbowPermWord_eq_rainbowConfig w) z]
      exact ((rainbowPermWord w).apply_symm_apply (-x)).symm
    dsimp only [Function.comp_apply]
    rw [hLHS, hRHS, ← rainbowPermWord_symm_neg]
  exact hid_rev.symm.trans (IdentDistrib.of_ae_eq (hF.comp hmp.measurable).aemeasurable hae)

private lemma heckeDescStep_reflect {α : Type*} [AddCommGroup α] [LinearOrder α]
    [IsOrderedAddMonoid α] (x : ℤ) (η : ℤ → α) :
    heckeDescStep (-x - 1) (fun z ↦ -η (-z)) = fun z ↦ -(heckeDescStep x η (-z)) := by
  ext z
  have hcond : -(η (-(-x - 1 + 1))) < -(η (-(-x - 1))) ↔ η (x + 1) < η x := by
    rw [show -(-x - 1 + 1) = x by omega, show -(-x - 1) = x + 1 by omega, neg_lt_neg_iff]
  rw [heckeDescStep_apply, heckeDescStep_apply]
  by_cases hlt : η (x + 1) < η x
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd (hcond.mpr hlt) h,
      ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
    by_cases hzx : z = -x - 1
    · subst hzx
      rw [bondSwap_self, show -(-x - 1) = x + 1 by omega, bondSwap_add_one,
        show -(-x - 1 + 1) = x by omega]
    · by_cases hzx1 : z = -x - 1 + 1
      · subst hzx1
        rw [bondSwap_add_one, show -(-x - 1 + 1) = x by omega, bondSwap_self,
          show -(-x - 1) = x + 1 by omega]
      · rw [bondSwap_of_ne _ hzx hzx1, bondSwap_of_ne _ (by omega) (by omega)]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd (hcond.mp h) hlt,
      ite_eq_right_iff.mpr fun h ↦ absurd h hlt]

private lemma heckeWordDesc_map_reflect {α : Type*} [AddCommGroup α] [LinearOrder α]
    [IsOrderedAddMonoid α] (w : List ℤ) (η : ℤ → α) :
    heckeWordDesc (w.map fun x ↦ -x - 1) (fun z ↦ -η (-z)) =
      fun z ↦ -(heckeWordDesc w η (-z)) := by
  induction w generalizing η with
  | nil => simp
  | cons x ws ih => simp [heckeDescStep_reflect, ih]

private lemma rainbowTASEP_comap_reflect {t : ℝ} (ht : 0 ≤ t) {ω : ContactGraphicalSample ℤ}
    (hω : ω ∈ goodBondSample t) (x : ℤ) :
    rainbowTASEP t (comapGraphicalSample (fun u : ℤ ↦ -u - 1) ω) x = -(rainbowTASEP t ω (-x)) := by
  obtain ⟨h1, h2, h3, h4⟩ := mem_goodBondSample_iff.mp hω
  let φ (u : ℤ) : ℤ := -u - 1; let ω' := comapGraphicalSample φ ω
  have hsil : ∀ b : ℤ, IsSilentBond t b ω' ↔ IsSilentBond t (-b - 1) ω := fun b ↦ by
    simp [isSilentBond_iff, recoveryArrival_def, ω', φ]
  have hω' : ω' ∈ goodBondSample t := by
    refine mem_goodBondSample_iff.mpr ⟨fun b ↦ by simpa [ω', φ] using h1 (-b - 1),
      fun b n ↦ by simpa [recoveryArrival_def, ω', φ] using h2 (-b - 1) n,
      fun b₁ b₂ n₁ n₂ hne ↦ by
        simpa [recoveryArrival_def, ω', φ] using h3 (-b₁ - 1) (-b₂ - 1) n₁ n₂ fun h ↦ hne <|
          Prod.ext (by have := (Prod.mk.inj h).1; omega) (Prod.mk.inj h).2, fun a ↦ ?_⟩
    obtain ⟨bR, _, hbR2⟩ := (h4 (-a)).2; obtain ⟨bL, _, hbL2⟩ := (h4 (-a)).1
    exact ⟨⟨-bR - 1, by omega, (hsil (-bR - 1)).mpr (by simpa using hbR2)⟩,
      ⟨-bL - 1, by omega, (hsil (-bL - 1)).mpr (by simpa using hbL2)⟩⟩
  rcases eq_or_lt_of_le ht with rfl | hpos
  · simp [rainbowConfig_apply]
  · obtain ⟨bL, hbL_lt, hbL⟩ := (h4 (-x - 1)).1; obtain ⟨bR, hbR_ge, hbR⟩ := (h4 (-x)).2
    have hword : intervalBondWord (-bR - 1) (-bL - 1) t ω' =
        (intervalBondWord bL bR t ω).map fun u ↦ -u - 1 := by
      have hpairs : sortedIntervalBondPairs (-bR - 1) (-bL - 1) t ω' =
          (sortedIntervalBondPairs bL bR t ω).map fun p ↦ (p.1, -p.2 - 1) := by
        refine eq_of_pairwise_fst_lt
          (pairwise_fst_lt_sortedIntervalBondPairs hω' (-bR - 1) (-bL - 1))
          (List.pairwise_map.mpr (pairwise_fst_lt_sortedIntervalBondPairs hω bL bR)) fun p ↦ ?_
        rw [mem_sortedIntervalBondPairs_iff ht hω', List.mem_map]
        refine ⟨fun ⟨hpL, hpR, hp1, hp2, n, hn⟩ ↦ ⟨(p.1, -p.2 - 1),
          (mem_sortedIntervalBondPairs_iff ht hω bL bR _).mpr ⟨by omega, by omega, hp1, hp2, n,
            by simpa [recoveryArrival_def, ω', φ] using hn⟩, Prod.ext rfl (by omega)⟩, ?_⟩
        rintro ⟨q, hq, rfl⟩
        obtain ⟨_, _, hq1, hq2, n, hn⟩ := (mem_sortedIntervalBondPairs_iff ht hω bL bR q).mp hq
        exact ⟨by omega, by omega, hq1, hq2, n, by simpa [recoveryArrival_def, ω', φ] using hn⟩
      simp only [intervalBondWord, hpairs, List.map_map]; rfl
    have hbL' : IsSilentBond t (-bR - 1) ω' := (hsil (-bR - 1)).mpr (by simpa using hbR)
    have hbR' : IsSilentBond t (-bL - 1) ω' := (hsil (-bL - 1)).mpr (by simpa using hbL)
    have hrb : (fun z : ℤ ↦ -rainbowConfig (-z)) = rainbowConfig := by ext z; simp
    rw [rainbowTASEP_apply, rainbowTASEP_apply,
      coloredTASEP_eq_heckeWordDesc ht hω' hbL' hbR' rainbowConfig ⟨by omega, by omega⟩,
      coloredTASEP_eq_heckeWordDesc ht hω hbL hbR rainbowConfig ⟨by omega, hbR_ge⟩, hword, ← hrb,
      heckeWordDesc_map_reflect, hrb]

/-- **Particle-Hole Reflection Duality**: for $t \ge 0$, reflecting both sites and species signs
via `x ↦ -(rainbowTASEP t ω (-x))` preserves the joint law of `rainbowTASEP t` on
$\mathbb{Z} \to \mathbb{Z}$. -/
theorem identDistrib_rainbowTASEP_particleHole {t : ℝ} (ht : 0 ≤ t) :
    IdentDistrib (fun ω (x : ℤ) ↦ -(rainbowTASEP t ω (-x)))
      (fun ω (x : ℤ) ↦ rainbowTASEP t ω x)
      (contactGraphicalMeasure ℤ) (contactGraphicalMeasure ℤ) := by
  let φ (u : ℤ) : ℤ := -u - 1
  have hmp := measurePreserving_comapGraphicalSample (V := ℤ) (f := φ) fun u v h ↦ by
    dsimp [φ] at h; omega
  have hid := identDistrib_comp_measurePreserving hmp (measurable_coloredTASEP t rainbowConfig)
  have hae : (fun ω (x : ℤ) ↦ -(rainbowTASEP t ω (-x))) =ᵐ[contactGraphicalMeasure ℤ]
      ((fun ω (x : ℤ) ↦ rainbowTASEP t ω x) ∘ comapGraphicalSample φ) := by
    filter_upwards [ae_mem_goodBondSample t] with ω hω
    exact funext fun x ↦ (rainbowTASEP_comap_reflect ht hω x).symm
  exact (IdentDistrib.of_ae_eq (measurable_pi_iff.mpr fun x ↦ measurable_neg.comp
    (measurable_coloredTASEP_apply t rainbowConfig (-x))).aemeasurable hae).trans hid

/-- Inverse-position form of particle-hole reflection duality: for $t \ge 0$,
`x ↦ -((rainbowTASEP t ω).symm (-x))` has the same joint law as `x ↦ (rainbowTASEP t ω).symm x`. -/
theorem identDistrib_rainbowTASEP_symm_particleHole {t : ℝ} (ht : 0 ≤ t) :
    IdentDistrib (fun ω (x : ℤ) ↦ -((rainbowTASEP t ω).symm (-x)))
      (fun ω (x : ℤ) ↦ (rainbowTASEP t ω).symm x)
      (contactGraphicalMeasure ℤ) (contactGraphicalMeasure ℤ) := by
  let φ (u : ℤ) : ℤ := -u - 1
  have hmp := measurePreserving_comapGraphicalSample (V := ℤ) (f := φ) fun u v h ↦ by
    dsimp [φ] at h; omega
  have hid := identDistrib_comp_measurePreserving hmp
    (measurable_pi_iff.mpr (measurable_rainbowTASEP_symm_apply t))
  have hae : (fun ω (x : ℤ) ↦ -((rainbowTASEP t ω).symm (-x))) =ᵐ[contactGraphicalMeasure ℤ]
      ((fun ω (x : ℤ) ↦ (rainbowTASEP t ω).symm x) ∘ comapGraphicalSample φ) := by
    filter_upwards [ae_mem_goodBondSample t] with ω hω; ext x; dsimp only [Function.comp_apply]
    refine (rainbowTASEP t (comapGraphicalSample φ ω)).injective ?_
    rw [(rainbowTASEP t (comapGraphicalSample φ ω)).apply_symm_apply,
      rainbowTASEP_comap_reflect ht hω, neg_neg, (rainbowTASEP t ω).apply_symm_apply, neg_neg]
  exact (IdentDistrib.of_ae_eq (measurable_pi_iff.mpr fun x ↦ measurable_neg.comp
    (measurable_rainbowTASEP_symm_apply t (-x))).aemeasurable hae).trans hid

end ProbabilityTheory
