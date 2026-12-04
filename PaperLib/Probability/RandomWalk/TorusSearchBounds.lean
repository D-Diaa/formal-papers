module

public import PaperLib.Geometry.Euclidean.PeriodicTorus
public import PaperLib.Probability.RandomWalk.IntermittentSearch

import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Probability.Independence.InfinitePi

/-!
# Exit-Ball Epochs and Volume Lower Bounds for Torus Random Walks

Recursive exit-ball epochs, an epoch-based tiling search lower bound for three-dimensional
additive torus random walks, and a volume-ratio hitting-step lower bound on
`PeriodicTorus (Fin 3) L`.

## Main declarations

- `ProbabilityTheory.exitBallEpoch`, `ProbabilityTheory.exitBallEpoch_def`,
  `ProbabilityTheory.exitBallEpoch_zero`, `ProbabilityTheory.exitBallEpoch_succ`
- `ProbabilityTheory.meanDetectionTime_additivePath_ge_of_packing`
- `ProbabilityTheory.meanDetectionStep_ge_volume_ratio`
- `ProbabilityTheory.exists_torusSearchBounds_witness`
-/

public section

noncomputable section

open EuclideanGeometry Function MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal Pointwise

namespace ProbabilityTheory

/-! ### 1. Shared Independence Helpers -/

section Helpers

private lemma lintegral_finset_sum_aemeas {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ≥0∞} (hf : ∀ i ∈ s, AEMeasurable (f i) P) :
    ∫⁻ ω, ∑ i ∈ s, f i ω ∂P = ∑ i ∈ s, ∫⁻ ω, f i ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [lintegral_add_left' (hf a (Finset.mem_insert_self a s)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma lintegral_indicator_mul_of_indepFun
    {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure α}
    {X : Ω → α} {Z : Ω → β} (hX : HasLaw X μ P) (hZ : Measurable Z) (hXZ : IndepFun X Z P)
    {D : Set α} (hD : MeasurableSet D) {φ : β → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ ω, D.indicator 1 (X ω) * φ (Z ω) ∂P = μ D * ∫⁻ ω, φ (Z ω) ∂P := by
  have hmap : P.map (fun ω ↦ (X ω, Z ω)) = μ.prod (P.map Z) :=
    hX.map_eq ▸ (indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hZ.aemeasurable).mp hXZ
  have hfn : Measurable (fun p : α × β ↦ D.indicator (1 : α → ℝ≥0∞) p.1 * φ p.2) :=
    ((measurable_const.indicator hD).comp measurable_fst).mul (hφ.comp measurable_snd)
  calc ∫⁻ ω, D.indicator 1 (X ω) * φ (Z ω) ∂P
      = ∫⁻ p, D.indicator 1 p.1 * φ p.2 ∂(μ.prod (P.map Z)) := by
        rw [← hmap, lintegral_map' hfn.aemeasurable (hX.aemeasurable.prodMk hZ.aemeasurable)]
    _ = ∫⁻ u, (∫⁻ z, D.indicator 1 u * φ z ∂(P.map Z)) ∂μ := lintegral_prod _ hfn.aemeasurable
    _ = (∫⁻ u, D.indicator 1 u ∂μ) * ∫⁻ z, φ z ∂(P.map Z) := by
        simp_rw [lintegral_const_mul _ hφ, lintegral_mul_const _ (measurable_one.indicator hD)]
    _ = μ D * ∫⁻ ω, φ (Z ω) ∂P := by rw [lintegral_indicator_one hD, lintegral_map hφ hZ]

private lemma sum_mul_lintegral_le_of_disjoint_indepFun
    {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure α}
    {X : Ω → α} {Z : Ω → β} (hX : HasLaw X μ P) (hZ : Measurable Z) (hXZ : IndepFun X Z P)
    {M : ℕ} {D : Fin M → Set α} (hD_meas : ∀ j, MeasurableSet (D j))
    (hD_disj : Pairwise (Disjoint on D)) {φ : Fin M → β → ℝ≥0∞} (hφ : ∀ j, Measurable (φ j))
    {g : Ω → ℝ≥0∞} (hpt : ∀ j ω, X ω ∈ D j → φ j (Z ω) ≤ g ω) :
    ∑ j : Fin M, μ (D j) * ∫⁻ ω, φ j (Z ω) ∂P ≤ ∫⁻ ω, g ω ∂P := by
  calc ∑ j : Fin M, μ (D j) * ∫⁻ ω, φ j (Z ω) ∂P
      = ∑ j : Fin M, ∫⁻ ω, (D j).indicator 1 (X ω) * φ j (Z ω) ∂P :=
        Finset.sum_congr rfl fun j _ ↦
          (lintegral_indicator_mul_of_indepFun hX hZ hXZ (hD_meas j) (hφ j)).symm
    _ = ∫⁻ ω, (∑ j : Fin M, (D j).indicator 1 (X ω) * φ j (Z ω)) ∂P :=
        (lintegral_finset_sum_aemeas _ fun j _ ↦
          ((measurable_one.indicator (hD_meas j)).comp_aemeasurable hX.aemeasurable).mul
            ((hφ j).comp hZ).aemeasurable).symm
    _ ≤ ∫⁻ ω, g ω ∂P := lintegral_mono fun ω ↦ by
        by_cases hex : ∃ j : Fin M, X ω ∈ D j
        · rcases hex with ⟨j₀, hj₀⟩
          rw [Finset.sum_eq_single j₀]
          · simpa [Set.indicator_of_mem hj₀] using hpt j₀ ω hj₀
          · intro j _ hjne
            simp [Set.indicator_of_notMem (Set.disjoint_left.mp (hD_disj hjne.symm) hj₀)]
          · intro h; exact absurd (Finset.mem_univ j₀) h
        · push Not at hex; simp [Set.indicator_of_notMem (hex _)]

end Helpers

/-! ### 2. Epoch-Based Exit-Time Tiling Bound and Volume Hitting-Step Bound -/

section EpochAndVolumeBounds

/-- Recursive exit-ball epochs of a trajectory `y : ℕ → S` at radius `g`: `exitBallEpoch y g 0 = 0`,
and `exitBallEpoch y g (k + 1)` advances from `m = exitBallEpoch y g k` by the first exit time of
the shifted trajectory from the open `g`-ball around `y m` (remaining `⊤` if already `⊤`). -/
def exitBallEpoch {S : Type*} [PseudoMetricSpace S] (y : ℕ → S) (g : ℝ) : ℕ → WithTop ℕ
  | 0 => 0
  | k + 1 => match exitBallEpoch y g k with
    | ⊤ => ⊤ | (m : ℕ) => (m : WithTop ℕ) + exitBallStep (fun n _ ↦ y (m + n)) g ()

/-- Definitional expansion of `ProbabilityTheory.exitBallEpoch`. -/
theorem exitBallEpoch_def {S : Type*} [PseudoMetricSpace S] (y : ℕ → S) (g : ℝ) :
    exitBallEpoch y g = fun k ↦ Nat.rec 0 (fun _ prev ↦ match prev with
      | ⊤ => ⊤ | (m : ℕ) => (m : WithTop ℕ) + exitBallStep (fun n _ ↦ y (m + n)) g ()) k := by
  funext k; induction k with | zero => rfl | succ k ih => simp only [exitBallEpoch, ih]; rfl

@[simp] theorem exitBallEpoch_zero {S : Type*} [PseudoMetricSpace S] (y : ℕ → S) (g : ℝ) :
    exitBallEpoch y g 0 = 0 := by rfl

@[simp] theorem exitBallEpoch_succ {S : Type*} [PseudoMetricSpace S] (y : ℕ → S) (g : ℝ) (k : ℕ) :
    exitBallEpoch y g (k + 1) = match exitBallEpoch y g k with
      | ⊤ => ⊤ | (m : ℕ) => (m : WithTop ℕ) + exitBallStep (fun n _ ↦ y (m + n)) g () := by rfl

private lemma exitBallEpoch_succ_of_eq_nat {S : Type*} [PseudoMetricSpace S] (y : ℕ → S) (g : ℝ)
    {k m : ℕ} (h : exitBallEpoch y g k = (m : WithTop ℕ)) :
    exitBallEpoch y g (k + 1) = (m : WithTop ℕ) + exitBallStep (fun n _ ↦ y (m + n)) g () := by
  rw [exitBallEpoch_succ, h, ← WithTop.coe_natCast]; rfl

private lemma exitBallEpoch_succ_of_eq_top {S : Type*} [PseudoMetricSpace S] (y : ℕ → S) (g : ℝ)
    {k : ℕ} (h : exitBallEpoch y g k = ⊤) : exitBallEpoch y g (k + 1) = ⊤ := by
  rw [exitBallEpoch_succ, h]

private lemma exists_epoch_interval {S : Type*} [PseudoMetricSpace S] (y : ℕ → S) (g : ℝ)
    {K : ℕ} {t : WithTop ℕ} (ht : t < exitBallEpoch y g K) :
    ∃ k : Fin K, exitBallEpoch y g k.1 ≤ t ∧ t < exitBallEpoch y g (k.1 + 1) := by
  induction K with
  | zero => simp at ht
  | succ K ih =>
    by_cases hlt : t < exitBallEpoch y g K
    · obtain ⟨k, h1, h2⟩ := ih hlt; exact ⟨k.castSucc, h1, h2⟩
    · exact ⟨Fin.last K, le_of_not_gt hlt, ht⟩

private lemma card_lt_epoch_le {S : Type*} [PseudoMetricSpace S] {M : ℕ} (U : Fin M → Set S)
    {g : ℝ} (hsep : ∀ i j, i ≠ j → ∀ x ∈ U i, ∀ y ∈ U j, 2 * g ≤ dist x y)
    (y : ℕ → S) (K : ℕ) :
    (Finset.univ.filter fun j : Fin M ↦
      detectionStep (fun m _ ↦ y m) (U j) () < exitBallEpoch y g K).card ≤ K := by
  classical
  let A := Finset.univ.filter fun j : Fin M ↦
    detectionStep (fun m _ ↦ y m) (U j) () < exitBallEpoch y g K
  have hmem : ∀ j ∈ A, ∃ k : Fin K,
      exitBallEpoch y g k.1 ≤ detectionStep (fun m _ ↦ y m) (U j) () ∧
      detectionStep (fun m _ ↦ y m) (U j) () < exitBallEpoch y g (k.1 + 1) := fun j hj ↦
    exists_epoch_interval y g (Finset.mem_filter.mp hj).2
  choose f hf₁ hf₂ using hmem
  have hinj : ∀ j₁ (h₁ : j₁ ∈ A) j₂ (h₂ : j₂ ∈ A), f j₁ h₁ = f j₂ h₂ → j₁ = j₂ := by
    intro j₁ h₁ j₂ h₂ hfeq; by_contra hne; set k := f j₁ h₁
    cases hτ₁ : detectionStep (fun m _ ↦ y m) (U j₁) () with
    | top => exact not_top_lt (hτ₁ ▸ hf₂ j₁ h₁)
    | coe m₁ =>
      cases hτ₂ : detectionStep (fun m _ ↦ y m) (U j₂) () with
      | top => exact not_top_lt (hτ₂ ▸ hfeq ▸ hf₂ j₂ h₂)
      | coe m₂ =>
        cases hk : exitBallEpoch y g k.1 with
        | top =>
          exact WithTop.coe_ne_top
            (WithTop.top_le_iff.mp (by have h := hf₁ j₁ h₁; rwa [hk, hτ₁] at h))
        | coe a =>
          have hdist_lt : ∀ (m : ℕ), (a : WithTop ℕ) ≤ (m : WithTop ℕ) →
              (m : WithTop ℕ) < (a : WithTop ℕ) + exitBallStep (fun n _ ↦ y (a + n)) g () →
              dist (y m) (y a) < g := fun m ham hlt ↦ by
            have ham' : a ≤ m := Nat.cast_le.mp ham
            have hlt' : ((m - a : ℕ) : WithTop ℕ) <
                exitBallStep (fun n _ ↦ y (a + n)) g () := by
              cases hstep : exitBallStep (fun n _ ↦ y (a + n)) g () with
              | top => exact WithTop.coe_lt_top _
              | coe r =>
                rw [hstep] at hlt
                change (m : WithTop ℕ) < (a : WithTop ℕ) + (r : WithTop ℕ) at hlt
                rw [← Nat.cast_add, Nat.cast_lt] at hlt
                exact Nat.cast_lt.mpr (Nat.sub_lt_left_of_lt_add ham' hlt)
            by_contra hge; push Not at hge
            exact not_lt_of_ge ((exitBallStep_le_iff _ _ _ _).mpr
              ⟨m - a, le_rfl, by simpa [Nat.add_sub_of_le ham'] using hge⟩) hlt'
          have hsucc : exitBallEpoch y g (k.1 + 1) =
              (a : WithTop ℕ) + exitBallStep (fun n _ ↦ y (a + n)) g () := by
            rw [exitBallEpoch_succ, hk]
          have hd₁ : dist (y m₁) (y a) < g := hdist_lt m₁
            (by have h := hf₁ j₁ h₁; rwa [hk, hτ₁] at h)
            (by have h := hf₂ j₁ h₁; rwa [hsucc, hτ₁] at h)
          have hd₂ : dist (y m₂) (y a) < g := hdist_lt m₂
            (by have h := hfeq ▸ hf₁ j₂ h₂; rwa [hk, hτ₂] at h)
            (by have h := hfeq ▸ hf₂ j₂ h₂; rwa [hsucc, hτ₂] at h)
          have hy_mem : ∀ (j : Fin M) (m : ℕ),
              detectionStep (fun n _ ↦ y n) (U j) () = WithTop.some m → y m ∈ U j := by
            intro j m hτ
            have hm := detectionStep_mem_set_of_ne_top (X := fun n _ ↦ y n) (A := U j) (ω := ())
              (by rw [hτ]; exact WithTop.coe_ne_top)
            rwa [hτ] at hm
          linarith [hsep j₁ j₂ hne _ (hy_mem j₁ m₁ hτ₁) _ (hy_mem j₂ m₂ hτ₂),
            dist_triangle_right (y m₁) (y m₂) (y a)]
  by_cases hK : K = 0
  · subst hK; exact (congrArg Finset.card (by ext j; simp [A] : A = ∅)).trans_le (by simp)
  · refine (Finset.card_le_card_of_injOn
      (f := fun j ↦ if hj : j ∈ A then f j hj else ⟨0, Nat.pos_of_ne_zero hK⟩) (s := A)
      (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _) fun j₁ h₁ j₂ h₂ h ↦ ?_).trans_eq (by simp)
    simp only [Finset.mem_coe] at h₁ h₂; dsimp only at h; split_ifs at h; exact hinj j₁ h₁ j₂ h₂ h

private lemma exists_prefix_set_epochSeq (L g : ℝ) (_hg : 0 < g) :
    ∀ k m : ℕ, ∃ S : Set (Fin m → EuclideanSpace ℝ (Fin 3)), MeasurableSet S ∧
      {v : ℕ → EuclideanSpace ℝ (Fin 3) |
        exitBallEpoch (fun n ↦ periodicTorusMk L (additivePath 0 v n)) g k = (m : WithTop ℕ)} =
        (fun v (i : Fin m) ↦ v i) ⁻¹' S := by
  intro k; induction k with
  | zero =>
    intro m; cases m with
    | zero => exact ⟨Set.univ, MeasurableSet.univ, by ext v; simp⟩
    | succ m =>
      refine ⟨∅, MeasurableSet.empty, ?_⟩
      ext v; simp only [Set.mem_ofPred_eq, exitBallEpoch_zero, Set.preimage_empty,
        Set.mem_empty_iff_false, iff_false]
      exact fun h ↦ Nat.succ_ne_zero m (Nat.cast_injective h.symm)
  | succ k ih =>
    intro m
    let disp : ℕ → ℕ → (Fin m → EuclideanSpace ℝ (Fin 3)) → ℝ := fun a j w ↦
      dist (periodicTorusMk L (∑ s ∈ Finset.range j,
        if h : a + s < m then w ⟨a + s, h⟩ else 0)) 0
    have hdisp_meas : ∀ a j, Measurable (disp a j) := fun a j ↦
      ((measurable_periodicTorusMk L).comp (Finset.measurable_sum _ fun s _ ↦ by
        by_cases h : a + s < m
        · convert measurable_pi_apply (⟨a + s, h⟩ : Fin m) using 1; ext w; split_ifs; rfl
        · convert measurable_const (a := (0 : EuclideanSpace ℝ (Fin 3))) using 1
          ext w; split_ifs; rfl)).dist measurable_const
    have hdisp_eq : ∀ (v : ℕ → EuclideanSpace ℝ (Fin 3)) (a j : ℕ), a + j ≤ m →
        disp a j (fun i ↦ v i) = dist (periodicTorusMk L (additivePath 0 v (a + j)))
          (periodicTorusMk L (additivePath 0 v a)) := fun v a j haj ↦ by
      dsimp [disp]; rw [dist_eq_norm, dist_eq_norm, sub_zero, ← periodicTorusMk_sub]
      congr 2; simp only [additivePath_def, zero_add]
      rw [← Finset.sum_range_add_sum_Ico _ (Nat.le_add_right a j), add_sub_cancel_left,
        Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
      exact Finset.sum_congr rfl fun s hs ↦ by
        have hlt : a + s < m := by have := Finset.mem_range.mp hs; omega
        simp [hlt]
    choose Sa hSa_meas hSa_eq using fun a : Fin (m + 1) ↦ ih a.1
    let restr : (a : Fin (m + 1)) → (Fin m → EuclideanSpace ℝ (Fin 3)) →
        (Fin a.1 → EuclideanSpace ℝ (Fin 3)) :=
      fun a w i ↦ w ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_of_lt_succ a.2)⟩
    have hrestr_meas : ∀ a, Measurable (restr a) := fun _ ↦
      Measurable.of_eval fun _ ↦ measurable_pi_apply _
    let S : Set (Fin m → EuclideanSpace ℝ (Fin 3)) := ⋃ a : Fin (m + 1), (restr a ⁻¹' Sa a) ∩
      (⋂ j ∈ Finset.range (m - a.1), disp a.1 j ⁻¹' Set.Iio g) ∩
      (disp a.1 (m - a.1) ⁻¹' Set.Ici g)
    have hS_meas : MeasurableSet S := MeasurableSet.iUnion fun a ↦
      (((hSa_meas a).preimage (hrestr_meas a)).inter
        (Finset.measurableSet_biInter _ fun j _ ↦
          measurableSet_Iio.preimage (hdisp_meas a.1 j))).inter
        (measurableSet_Ici.preimage (hdisp_meas a.1 (m - a.1)))
    refine ⟨S, hS_meas, ?_⟩; ext v
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, S, Set.mem_iUnion, Set.mem_inter_iff,
      Set.mem_iInter, Finset.mem_range, Set.mem_Iio, Set.mem_Ici]
    constructor
    · intro h
      cases hk : exitBallEpoch (fun n ↦ periodicTorusMk L (additivePath 0 v n)) g k with
      | top => rw [exitBallEpoch_succ_of_eq_top _ _ hk] at h; exact absurd h WithTop.top_ne_coe
      | coe a =>
        rw [exitBallEpoch_succ_of_eq_nat _ _ hk] at h
        have ha_le : a ≤ m := Nat.cast_le.mp (h ▸ le_self_add)
        refine ⟨⟨a, Nat.lt_succ_of_le ha_le⟩, ⟨?_, ?_⟩, ?_⟩
        · have hv : v ∈ (fun v (i : Fin a) ↦ v i) ⁻¹' Sa ⟨a, Nat.lt_succ_of_le ha_le⟩ := by
            rw [← hSa_eq ⟨a, Nat.lt_succ_of_le ha_le⟩]; exact hk
          exact hv
        · intro j hj; dsimp only at hj; rw [hdisp_eq v a j (by omega)]
          by_contra hge; push Not at hge
          have hle : exitBallStep (fun n _ ↦ periodicTorusMk L (additivePath 0 v (a + n))) g () ≤
              (j : WithTop ℕ) := (exitBallStep_le_iff _ _ _ _).mpr ⟨j, le_rfl, by simpa using hge⟩
          have hsum_le : (a : WithTop ℕ) +
              exitBallStep (fun n _ ↦ periodicTorusMk L (additivePath 0 v (a + n))) g () ≤
              ((a + j : ℕ) : WithTop ℕ) := by rw [Nat.cast_add]; exact add_le_add le_rfl hle
          rw [h, Nat.cast_le] at hsum_le; omega
        · rw [hdisp_eq v a (m - a) (by omega)]
          cases hstep :
              exitBallStep (fun n _ ↦ periodicTorusMk L (additivePath 0 v (a + n))) g () with
          | top => rw [hstep, WithTop.add_top] at h; exact absurd h WithTop.top_ne_coe
          | coe r =>
            rw [hstep] at h
            change (a : WithTop ℕ) + (r : WithTop ℕ) = (m : WithTop ℕ) at h
            rw [← Nat.cast_add, Nat.cast_inj] at h
            have hm := detectionStep_mem_set_of_ne_top
              (X := fun n _ ↦ dist (periodicTorusMk L (additivePath 0 v (a + n)))
                (periodicTorusMk L (additivePath 0 v (a + 0))))
              (A := Set.Ici g) (ω := ())
              (by rw [← exitBallStep_eq_detectionStep, hstep]; exact WithTop.coe_ne_top)
            rw [← exitBallStep_eq_detectionStep, hstep] at hm
            dsimp only [WithTop.untopA] at hm
            rw [WithTop.untopD_coe] at hm
            have hm' : g ≤ dist (periodicTorusMk L (additivePath 0 v (a + r)))
                (periodicTorusMk L (additivePath 0 v a)) := by simpa using hm
            rwa [show m - a = r by omega]
    · rintro ⟨a, ⟨h1, h2⟩, h3⟩
      have hk : exitBallEpoch (fun n ↦ periodicTorusMk L (additivePath 0 v n)) g k =
          (a.1 : WithTop ℕ) := by
        have hv : v ∈ (fun v (i : Fin a.1) ↦ v i) ⁻¹' Sa a := h1; rwa [← hSa_eq a] at hv
      rw [exitBallEpoch_succ_of_eq_nat _ _ hk]
      have hstep_eq : exitBallStep (fun n _ ↦ periodicTorusMk L (additivePath 0 v (a.1 + n))) g () =
          ((m - a.1 : ℕ) : WithTop ℕ) := by
        apply le_antisymm
        · exact (exitBallStep_le_iff _ _ _ _).mpr
            ⟨m - a.1, le_rfl, by simpa [hdisp_eq v a.1 (m - a.1) (by omega)] using h3⟩
        · by_contra hlt; push Not at hlt; rw [exitBallStep_lt_iff] at hlt
          rcases hlt with ⟨j, hj, hdist⟩
          have hlt2 := h2 j hj; rw [hdisp_eq v a.1 j (by omega)] at hlt2
          simp only [add_zero] at hdist; linarith
      rw [hstep_eq, ← Nat.cast_add, Nat.add_sub_of_le (Nat.le_of_lt_succ a.2)]

private lemma lintegral_detectionTime_epoch_ge
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {L : ℝ}
    {V : ℕ → Ω → EuclideanSpace ℝ (Fin 3)} (hV_meas : ∀ s, Measurable (V s))
    {ν : Measure (EuclideanSpace ℝ (Fin 3))} (hV_law : ∀ s, HasLaw (V s) ν P)
    (hV_indep : iIndepFun V P) {c : EuclideanSpace ℝ (Fin 3) → ℝ≥0∞} (hc : Measurable c)
    {g : ℝ} (hg : 0 < g) (K : ℕ) :
    (K : ℝ≥0∞) * meanDetectionTime P (fun s ω ↦ c (V s ω))
        (exitBallStep (fun m ω ↦ periodicTorusMk L (additivePath 0 (fun s ↦ V s ω) m)) g) ≤
      ∫⁻ ω, detectionTime (fun s ω ↦ c (V s ω))
        (fun ω ↦ exitBallEpoch
          (fun m ↦ periodicTorusMk L (additivePath 0 (fun s ↦ V s ω) m)) g K) ω ∂P := by
  let Y : ℕ → Ω → PeriodicTorus (Fin 3) L := fun m ω ↦
    periodicTorusMk L (additivePath 0 (fun s ↦ V s ω) m)
  let cost : ℕ → Ω → ℝ≥0∞ := fun s ω ↦ c (V s ω)
  let σ : ℕ → Ω → WithTop ℕ := fun k ω ↦ exitBallEpoch (fun m ↦ Y m ω) g k
  have hcost_meas : ∀ s, Measurable (cost s) := fun s ↦ hc.comp (hV_meas s)
  have hσ_eq_meas : ∀ k (m : ℕ), MeasurableSet {ω | σ k ω = (m : WithTop ℕ)} := fun k m ↦ by
    obtain ⟨S, hS, hSeq⟩ := exists_prefix_set_epochSeq L g hg k m
    have hpre : {ω | σ k ω = (m : WithTop ℕ)} = (fun ω (i : Fin m) ↦ V i ω) ⁻¹' S := by
      ext ω; change (fun s ↦ V s ω) ∈ {v | exitBallEpoch (fun n ↦ periodicTorusMk L
        (additivePath 0 v n)) g k = (m : WithTop ℕ)} ↔ _; rw [hSeq]; rfl
    rw [hpre]; exact hS.preimage (Measurable.of_eval fun i ↦ hV_meas i.1)
  have hunion_eq : ∀ k, (⋃ m : ℕ, {ω | σ k ω = (m : WithTop ℕ)}) = {ω | σ k ω = ⊤}ᶜ := fun k ↦ by
    ext ω; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_compl_iff]
    exact ⟨fun ⟨m, hm⟩ h ↦ WithTop.top_ne_coe (h ▸ hm), fun h ↦ by
      cases hσ : σ k ω with | top => exact absurd hσ h | coe m => exact ⟨m, rfl⟩⟩
  have hσ_top_meas : ∀ k, MeasurableSet {ω | σ k ω = ⊤} := fun k ↦ by
    rw [show {ω | σ k ω = ⊤} = (⋃ m : ℕ, {ω | σ k ω = (m : WithTop ℕ)})ᶜ by
      rw [hunion_eq k, compl_compl]]
    exact (MeasurableSet.iUnion (hσ_eq_meas k)).compl
  have hσ_meas : ∀ k, Measurable (σ k) := fun k s _ ↦ by
    rw [show σ k ⁻¹' s = ⋃ x ∈ s, σ k ⁻¹' {x} by ext ω; simp]
    refine MeasurableSet.biUnion (Set.to_countable s) fun x _ ↦ ?_
    cases x with | top => exact hσ_top_meas k | coe m => convert hσ_eq_meas k m using 1; ext ω; simp
  let tailCost : (ℕ → EuclideanSpace ℝ (Fin 3)) → ℝ≥0∞ := fun v ↦
    detectionTime (fun s (w : ℕ → EuclideanSpace ℝ (Fin 3)) ↦ c (w s))
      (exitBallStep (fun n (w : ℕ → EuclideanSpace ℝ (Fin 3)) ↦
        periodicTorusMk L (additivePath 0 w n)) g) v
  have htail_meas : Measurable tailCost :=
    measurable_detectionTime (fun s ↦ hc.comp (measurable_pi_apply s))
      (measurable_exitBallStep (fun n ↦ (measurable_periodicTorusMk L).comp <| by
        simp only [additivePath_def, zero_add]
        exact Finset.measurable_sum _ fun s _ ↦ measurable_pi_apply s) g)
  have hν_prob : IsProbabilityMeasure ν :=
    (hV_law 0).map_eq ▸ (Measure.isProbabilityMeasure_map_iff (hV_meas 0).aemeasurable).mpr
      inferInstance
  have hshift_law : ∀ m : ℕ, ∫⁻ ω, tailCost (fun s ↦ V (m + s) ω) ∂P =
      meanDetectionTime P cost (exitBallStep Y g) := fun m ↦ by
    have hmap0 : P.map (fun ω s ↦ V s ω) = Measure.infinitePi (μ := fun _ ↦ ν) := by
      rw [(iIndepFun_iff_map_fun_eq_infinitePi_map hV_meas).mp hV_indep]
      congr 1; funext s; exact (hV_law s).map_eq
    have hmapm : P.map (fun ω s ↦ V (m + s) ω) = Measure.infinitePi (μ := fun _ ↦ ν) := by
      rw [(iIndepFun_iff_map_fun_eq_infinitePi_map (fun s ↦ hV_meas (m + s))).mp
        (hV_indep.precomp (add_right_injective m))]
      congr 1; funext s; exact (hV_law (m + s)).map_eq
    calc ∫⁻ ω, tailCost (fun s ↦ V (m + s) ω) ∂P
        = ∫⁻ v, tailCost v ∂(P.map (fun ω s ↦ V (m + s) ω)) :=
          (lintegral_map htail_meas (Measurable.of_eval fun s ↦ hV_meas (m + s))).symm
      _ = ∫⁻ ω, tailCost (fun s ↦ V s ω) ∂P := by
          rw [hmapm, ← hmap0, lintegral_map htail_meas (Measurable.of_eval hV_meas)]
      _ = meanDetectionTime P cost (exitBallStep Y g) := by
          rw [meanDetectionTime_def]; refine lintegral_congr fun ω ↦ ?_
          simp only [tailCost, detectionTime_def, exitBallStep_apply, elapsedStepSum_def, cost, Y]
          rfl
  induction K with
  | zero => simp
  | succ k ih =>
    by_cases htop : P {ω | σ k ω = ⊤} ≠ 0
    · have hinf : ∫⁻ ω, detectionTime cost (σ (k + 1)) ω ∂P = ⊤ := by
        rw [← top_le_iff]
        calc ⊤ = ∫⁻ _ in {ω | σ k ω = ⊤}, (⊤ : ℝ≥0∞) ∂P := by
              rw [setLIntegral_const, ENNReal.top_mul htop]
          _ ≤ ∫⁻ ω in {ω | σ k ω = ⊤}, detectionTime cost (σ (k + 1)) ω ∂P :=
              setLIntegral_mono' (hσ_top_meas k) fun ω hω ↦ by
                rw [detectionTime_top cost (exitBallEpoch_succ_of_eq_top _ _ hω)]
          _ ≤ ∫⁻ ω, detectionTime cost (σ (k + 1)) ω ∂P := setLIntegral_le_lintegral _ _
      rw [hinf]; exact le_top
    · push Not at htop
      have hdisj : Pairwise (Disjoint on fun m : ℕ ↦ {ω | σ k ω = (m : WithTop ℕ)}) :=
        fun m₁ m₂ hne ↦ Set.disjoint_left.mpr fun ω h₁ h₂ ↦
          hne (Nat.cast_injective (h₁.symm.trans h₂))
      have hsum_prob : ∑' m : ℕ, P {ω | σ k ω = (m : WithTop ℕ)} = 1 := by
        rw [← measure_iUnion hdisj (hσ_eq_meas k), hunion_eq k,
          prob_compl_eq_one_sub (hσ_top_meas k), htop, tsub_zero]
      have hsplit : ∀ (m : ℕ) (ω : Ω), σ k ω = (m : WithTop ℕ) →
          detectionTime cost (σ (k + 1)) ω =
            detectionTime cost (σ k) ω + tailCost (fun s ↦ V (m + s) ω) := fun m ω hm ↦ by
        have hdist : ∀ n : ℕ, dist (Y (m + n) ω) (Y (m + 0) ω) =
            dist (periodicTorusMk L (additivePath 0 (fun s ↦ V (m + s) ω) n))
              (periodicTorusMk L (additivePath 0 (fun s ↦ V (m + s) ω) 0)) := fun n ↦ by
          rw [dist_eq_norm, dist_eq_norm, ← periodicTorusMk_sub, ← periodicTorusMk_sub]
          congr 2; simp only [additivePath_def, zero_add, add_zero, Finset.range_zero,
            Finset.sum_empty, sub_zero]
          rw [← Finset.sum_range_add_sum_Ico _ (Nat.le_add_right m n), add_sub_cancel_left,
            Finset.sum_Ico_eq_sum_range]; simp
        have hstep_eq : exitBallStep (fun n _ ↦ Y (m + n) ω) g () =
            exitBallStep (fun n (w : ℕ → EuclideanSpace ℝ (Fin 3)) ↦
              periodicTorusMk L (additivePath 0 w n)) g (fun s ↦ V (m + s) ω) := by
          simp only [exitBallStep_apply, hdist]; rfl
        have hsucc : σ (k + 1) ω = (m : WithTop ℕ) +
            exitBallStep (fun n (w : ℕ → EuclideanSpace ℝ (Fin 3)) ↦
              periodicTorusMk L (additivePath 0 w n)) g (fun s ↦ V (m + s) ω) := by
          dsimp only [σ]
          rw [exitBallEpoch_succ_of_eq_nat _ _ hm, hstep_eq]
        dsimp only [tailCost]
        cases hr : exitBallStep (fun n (w : ℕ → EuclideanSpace ℝ (Fin 3)) ↦
            periodicTorusMk L (additivePath 0 w n)) g (fun s ↦ V (m + s) ω) with
        | top =>
          rw [hr, WithTop.add_top] at hsucc
          rw [detectionTime_top cost hsucc, detectionTime_top (fun s w ↦ c (w s)) hr, add_top]
        | coe r =>
          have hsucc' : σ (k + 1) ω = ((m + r : ℕ) : WithTop ℕ) := by
            rw [hsucc, hr]; exact (Nat.cast_add m r).symm
          rw [detectionTime_coe cost hsucc', detectionTime_coe cost hm,
            detectionTime_coe (fun s w ↦ c (w s)) hr,
            elapsedStepSum_def, elapsedStepSum_def, elapsedStepSum_def, Finset.sum_range_add]
      have hterm : ∀ m : ℕ,
          ∫⁻ ω in {ω | σ k ω = (m : WithTop ℕ)}, tailCost (fun s ↦ V (m + s) ω) ∂P =
            P {ω | σ k ω = (m : WithTop ℕ)} * meanDetectionTime P cost (exitBallStep Y g) := by
        intro m; obtain ⟨S, hS, hSeq⟩ := exists_prefix_set_epochSeq L g hg k m
        have hpre : {ω | σ k ω = (m : WithTop ℕ)} = (fun ω (i : Fin m) ↦ V i ω) ⁻¹' S := by
          ext ω; change (fun s ↦ V s ω) ∈ {v | exitBallEpoch (fun n ↦ periodicTorusMk L
            (additivePath 0 v n)) g k = (m : WithTop ℕ)} ↔ _; rw [hSeq]; rfl
        have hdisjST : Disjoint (Set.Iio m) (Set.Ici m) := Set.disjoint_left.mpr fun n h1 h2 ↦ by
          simp only [Set.mem_Iio, Set.mem_Ici] at h1 h2; omega
        have hind : IndepFun (fun ω (i : Fin m) ↦ V i ω) (fun ω (s : ℕ) ↦ V (m + s) ω) P :=
          (hV_indep.indepFun_set (Set.Iio m) (Set.Ici m) hdisjST hV_meas).comp
            (Measurable.of_eval fun (i : Fin m) ↦ measurable_pi_apply (⟨i.1, i.2⟩ : Set.Iio m))
            (Measurable.of_eval fun (s : ℕ) ↦
              measurable_pi_apply (⟨m + s, Nat.le_add_right m s⟩ : Set.Ici m))
        have hpref_meas : Measurable (fun ω (i : Fin m) ↦ V i ω) :=
          Measurable.of_eval fun i ↦ hV_meas i.1
        have : IsProbabilityMeasure (P.map (fun ω (i : Fin m) ↦ V i ω)) :=
          (Measure.isProbabilityMeasure_map_iff hpref_meas.aemeasurable).mpr inferInstance
        have h1 := lintegral_indicator_mul_of_indepFun ⟨hpref_meas.aemeasurable, rfl⟩
          (Measurable.of_eval fun s ↦ hV_meas (m + s)) hind hS htail_meas
        rw [Measure.map_apply hpref_meas hS, ← hpre, hshift_law m] at h1
        rw [← h1, ← lintegral_indicator (hσ_eq_meas k m)]
        refine lintegral_congr fun ω ↦ ?_
        have hmem : (fun i : Fin m ↦ V i ω) ∈ S ↔ ω ∈ {ω | σ k ω = (m : WithTop ℕ)} := by
          rw [hpre]; rfl
        by_cases hω : ω ∈ {ω | σ k ω = (m : WithTop ℕ)}
        · simp [Set.indicator_of_mem hω, Set.indicator_of_mem (hmem.mpr hω)]
        · simp [Set.indicator_of_notMem hω, Set.indicator_of_notMem (mt hmem.mp hω)]
      have hunion_ae : ∀ f : Ω → ℝ≥0∞,
          ∫⁻ ω, f ω ∂P = ∑' m : ℕ, ∫⁻ ω in {ω | σ k ω = (m : WithTop ℕ)}, f ω ∂P := fun f ↦ by
        rw [← lintegral_iUnion (hσ_eq_meas k) hdisj, hunion_eq k,
          ← lintegral_add_compl f (hσ_top_meas k), setLIntegral_measure_zero _ _ htop, zero_add]
      calc ((k + 1 : ℕ) : ℝ≥0∞) * meanDetectionTime P cost (exitBallStep Y g)
          = (k : ℝ≥0∞) * meanDetectionTime P cost (exitBallStep Y g) +
              1 * meanDetectionTime P cost (exitBallStep Y g) := by
            rw [Nat.cast_add, Nat.cast_one, add_mul]
        _ ≤ ∫⁻ ω, detectionTime cost (σ k) ω ∂P + (∑' m : ℕ, P {ω | σ k ω = (m : WithTop ℕ)}) *
              meanDetectionTime P cost (exitBallStep Y g) := by
            rw [hsum_prob]; exact add_le_add ih le_rfl
        _ = (∑' m : ℕ, ∫⁻ ω in {ω | σ k ω = (m : WithTop ℕ)}, detectionTime cost (σ k) ω ∂P) +
              (∑' m : ℕ, ∫⁻ ω in {ω | σ k ω = (m : WithTop ℕ)},
                tailCost (fun s ↦ V (m + s) ω) ∂P) := by
            rw [hunion_ae, ← ENNReal.tsum_mul_right]
            congr 1; exact tsum_congr fun m ↦ (hterm m).symm
        _ = ∑' m : ℕ, ∫⁻ ω in {ω | σ k ω = (m : WithTop ℕ)},
              detectionTime cost (σ (k + 1)) ω ∂P := by
            rw [← tsum_add]; refine tsum_congr fun m ↦ ?_
            rw [← lintegral_add_left (measurable_detectionTime hcost_meas (hσ_meas k))]
            exact setLIntegral_congr_fun (hσ_eq_meas k m) fun ω hω ↦ (hsplit m ω hω).symm
        _ = ∫⁻ ω, detectionTime cost (σ (k + 1)) ω ∂P := (hunion_ae _).symm

/-- Epoch-based exit-time tiling lower bound for additive torus random walks: if `M` measurable
sets `U j` are pairwise separated by at least `2 g > 0` and contain shift regions `C j ⊆ U j` of
uniform probability at least `p₀` with `u ∈ C j → u +ᵥ A ⊆ U j`, then the mean detection time of
`A` is at least `((M - M / 2) * p₀) * (M / 2) * meanDetectionTime P cost (exitBallStep X g)`. -/
theorem meanDetectionTime_additivePath_ge_of_packing
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {L : ℝ} [Fact (0 < L)]
    {x₀ : Ω → PeriodicTorus (Fin 3) L} (hx₀ : HasLaw x₀ (periodicTorusUniform (Fin 3) L) P)
    {V : ℕ → Ω → EuclideanSpace ℝ (Fin 3)} (hV_meas : ∀ s, Measurable (V s))
    {ν : Measure (EuclideanSpace ℝ (Fin 3))} (hV_law : ∀ s, HasLaw (V s) ν P)
    (hV_indep : iIndepFun V P) (hx₀V : IndepFun x₀ (fun ω s ↦ V s ω) P)
    {c : EuclideanSpace ℝ (Fin 3) → ℝ≥0∞} (hc : Measurable c)
    {M : ℕ} {U C : Fin M → Set (PeriodicTorus (Fin 3) L)} {A : Set (PeriodicTorus (Fin 3) L)}
    {g p₀ : ℝ} (hg : 0 < g)
    (hU_meas : ∀ j, MeasurableSet (U j)) (hC_meas : ∀ j, MeasurableSet (C j))
    (hCU : ∀ j, C j ⊆ U j)
    (hC_prob : ∀ j, ENNReal.ofReal p₀ ≤ periodicTorusUniform (Fin 3) L (C j))
    (hsep : ∀ j₁ j₂, j₁ ≠ j₂ → ∀ x ∈ U j₁, ∀ y ∈ U j₂, 2 * g ≤ dist x y)
    (hshift : ∀ j, ∀ u ∈ C j, u +ᵥ A ⊆ U j) :
    ENNReal.ofReal (((M - M / 2 : ℕ) : ℝ) * p₀) * ((M / 2 : ℕ) : ℝ≥0∞) *
        meanDetectionTime P (fun s ω ↦ c (V s ω))
          (exitBallStep (fun m ω ↦
            x₀ ω + periodicTorusMk L (additivePath 0 (fun s ↦ V s ω) m)) g) ≤
      meanDetectionTime P (fun s ω ↦ c (V s ω))
        (detectionStep (fun m ω ↦
          x₀ ω + periodicTorusMk L (additivePath 0 (fun s ↦ V s ω) m)) A) := by
  let Y : ℕ → Ω → PeriodicTorus (Fin 3) L := fun m ω ↦
    periodicTorusMk L (additivePath 0 (fun s ↦ V s ω) m)
  let cost : ℕ → Ω → ℝ≥0∞ := fun s ω ↦ c (V s ω)
  have hexit_eq : exitBallStep (fun m ω ↦ x₀ ω + Y m ω) g = exitBallStep Y g := by
    funext ω; simp only [exitBallStep_apply, dist_add_left]
  let D : Fin M → Set (PeriodicTorus (Fin 3) L) := fun j ↦ -(C j)
  have hD_meas : ∀ j, MeasurableSet (D j) := fun j ↦ (hC_meas j).neg
  have hD_disj : Pairwise (Disjoint on D) := fun j₁ j₂ hne ↦ by
    change Disjoint (D j₁) (D j₂); rw [Set.disjoint_left]; intro p hp₁ hp₂
    have h1 := hsep j₁ j₂ hne (-p) (hCU j₁ hp₁) (-p) (hCU j₂ hp₂)
    rw [dist_self] at h1; linarith
  let φ : Fin M → (ℕ → EuclideanSpace ℝ (Fin 3)) → ℝ≥0∞ := fun j v ↦
    detectionTime (fun s (w : ℕ → EuclideanSpace ℝ (Fin 3)) ↦ c (w s))
      (detectionStep (fun m (w : ℕ → EuclideanSpace ℝ (Fin 3)) ↦
        periodicTorusMk L (additivePath 0 w m)) (U j)) v
  have hφ_meas : ∀ j, Measurable (φ j) := fun j ↦
    measurable_detectionTime (fun s ↦ hc.comp (measurable_pi_apply s))
      (measurable_detectionStep (fun m ↦ (measurable_periodicTorusMk L).comp <| by
        simp only [additivePath_def, zero_add]
        exact Finset.measurable_sum _ fun s _ ↦ measurable_pi_apply s) (hU_meas j))
  have hφ_eq : ∀ j ω, φ j (fun s ↦ V s ω) = detectionTime cost (detectionStep Y (U j)) ω := by
    intro _ _
    simp only [φ, detectionTime_def, detectionStep_apply, elapsedStepSum_def, cost, Y]
    rfl
  have hpt : ∀ j ω, x₀ ω ∈ D j → φ j (fun s ↦ V s ω) ≤
      detectionTime cost (detectionStep (fun m ω ↦ x₀ ω + Y m ω) A) ω := fun j ω hj ↦ by
    rw [hφ_eq]; refine detectionTime_mono_right cost ?_
    cases hτ : detectionStep (fun m ω ↦ x₀ ω + Y m ω) A ω with
    | top => exact le_top
    | coe m =>
      change detectionStep Y (U j) ω ≤ (m : WithTop ℕ)
      rw [detectionStep_le_iff]; refine ⟨m, le_rfl, ?_⟩
      have hm := detectionStep_mem_set_of_ne_top (X := fun m ω ↦ x₀ ω + Y m ω) (A := A) (ω := ω)
        (by rw [hτ]; exact WithTop.coe_ne_top)
      rw [hτ] at hm; exact hshift j (-x₀ ω) hj ⟨x₀ ω + Y m ω, hm, by simp [vadd_eq_add]⟩
  have hsum_epoch : ∀ ω : Ω,
      ((M - M / 2 : ℕ) : ℝ≥0∞) * detectionTime cost
        (fun ω ↦ exitBallEpoch (fun m ↦ Y m ω) g (M / 2)) ω ≤
      ∑ j : Fin M, φ j (fun s ↦ V s ω) := fun ω ↦ by
    classical
    let Bset := Finset.univ.filter fun j : Fin M ↦
      exitBallEpoch (fun m ↦ Y m ω) g (M / 2) ≤ detectionStep (fun m _ ↦ Y m ω) (U j) ()
    have hlt_le := card_lt_epoch_le U hsep (fun m ↦ Y m ω) (M / 2)
    have hcard_ge : M - M / 2 ≤ Bset.card := by
      have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin M)))
        (p := fun j ↦ detectionStep (fun m _ ↦ Y m ω) (U j) () <
          exitBallEpoch (fun m ↦ Y m ω) g (M / 2))
      rw [show (Finset.univ.filter fun j : Fin M ↦ ¬ detectionStep (fun m _ ↦ Y m ω) (U j) () <
          exitBallEpoch (fun m ↦ Y m ω) g (M / 2)) = Bset by ext j; simp [Bset],
        Finset.card_fin] at htot; omega
    calc ((M - M / 2 : ℕ) : ℝ≥0∞) *
            detectionTime cost (fun ω ↦ exitBallEpoch (fun m ↦ Y m ω) g (M / 2)) ω
        ≤ ∑ _ ∈ Bset,
            detectionTime cost (fun ω ↦ exitBallEpoch (fun m ↦ Y m ω) g (M / 2)) ω := by
          simp only [Finset.sum_const, nsmul_eq_mul]; gcongr
      _ ≤ ∑ j ∈ Bset, φ j (fun s ↦ V s ω) := Finset.sum_le_sum fun j hj ↦ by
          rw [hφ_eq]; refine detectionTime_mono_right cost ?_
          simpa only [detectionStep_apply, hittingAfter] using (Finset.mem_filter.mp hj).2
      _ ≤ ∑ j : Fin M, φ j (fun s ↦ V s ω) := Finset.sum_le_univ_sum_of_nonneg fun _ ↦ bot_le
  have hV_all : Measurable (fun ω s ↦ V s ω) := Measurable.of_eval hV_meas
  rw [hexit_eq, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  calc ((M - M / 2 : ℕ) : ℝ≥0∞) * ENNReal.ofReal p₀ * ((M / 2 : ℕ) : ℝ≥0∞) *
          meanDetectionTime P cost (exitBallStep Y g)
      = ENNReal.ofReal p₀ * (((M - M / 2 : ℕ) : ℝ≥0∞) *
          (((M / 2 : ℕ) : ℝ≥0∞) * meanDetectionTime P cost (exitBallStep Y g))) := by ring
    _ ≤ ENNReal.ofReal p₀ * ∫⁻ ω, ((M - M / 2 : ℕ) : ℝ≥0∞) *
          detectionTime cost (fun ω ↦ exitBallEpoch (fun m ↦ Y m ω) g (M / 2)) ω ∂P := by
        rw [lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _)]
        gcongr; exact lintegral_detectionTime_epoch_ge hV_meas hV_law hV_indep hc hg (M / 2)
    _ ≤ ENNReal.ofReal p₀ * ∫⁻ ω, (∑ j : Fin M, φ j (fun s ↦ V s ω)) ∂P := by
        gcongr with ω; exact hsum_epoch ω
    _ = ∑ j : Fin M, ENNReal.ofReal p₀ * ∫⁻ ω, φ j (fun s ↦ V s ω) ∂P := by
        rw [lintegral_finset_sum_aemeas _ (f := fun j ω ↦ φ j (fun s ↦ V s ω))
          fun j _ ↦ ((hφ_meas j).comp hV_all).aemeasurable, Finset.mul_sum]
    _ ≤ ∑ j : Fin M, periodicTorusUniform (Fin 3) L (D j) * ∫⁻ ω, φ j (fun s ↦ V s ω) ∂P :=
        Finset.sum_le_sum fun j _ ↦ by
          gcongr; rw [show periodicTorusUniform (Fin 3) L (D j) =
            periodicTorusUniform (Fin 3) L (C j) by rw [periodicTorusUniform_neg_eq]]
          exact hC_prob j
    _ ≤ meanDetectionTime P cost (detectionStep (fun m ω ↦ x₀ ω + Y m ω) A) := by
        rw [meanDetectionTime_def]
        exact sum_mul_lintegral_le_of_disjoint_indepFun hx₀ hV_all hx₀V hD_meas hD_disj hφ_meas hpt

/-- Volume hitting-step lower bound: for any translation-invariant search process `X m = x₀ + Y m`
on `PeriodicTorus (Fin 3) L` with uniform independent start `x₀` and measurable target `A` of
positive torus volume `V`, the mean detection step is at least `⌊L ^ 3 / (2 V)⌋ / 2`. -/
theorem meanDetectionStep_ge_volume_ratio
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {L : ℝ} [Fact (0 < L)]
    {x₀ : Ω → PeriodicTorus (Fin 3) L} {Y : ℕ → Ω → PeriodicTorus (Fin 3) L}
    (hx₀ : HasLaw x₀ (periodicTorusUniform (Fin 3) L) P)
    (hY : ∀ m, Measurable (Y m)) (hindep : IndepFun x₀ (fun ω m ↦ Y m ω) P)
    {A : Set (PeriodicTorus (Fin 3) L)} (hA : MeasurableSet A)
    (hV : 0 < (periodicTorusVolume (Fin 3) L).real A) :
    ENNReal.ofReal
        ((Nat.floor (L ^ 3 / (2 * (periodicTorusVolume (Fin 3) L).real A)) : ℝ) / 2) ≤
      meanDetectionStep P (fun m ω ↦ x₀ ω + Y m ω) A := by
  have hLpos : 0 < L := Fact.out
  let V : ℝ := (periodicTorusVolume (Fin 3) L).real A
  let N : ℕ := Nat.floor (L ^ 3 / (2 * V))
  have hY_meas : Measurable (fun ω m ↦ Y m ω) := Measurable.of_eval hY
  have : IsProbabilityMeasure (P.map (fun ω m ↦ Y m ω)) :=
    (Measure.isProbabilityMeasure_map_iff hY_meas.aemeasurable).mpr inferInstance
  have hmap : P.map (fun ω ↦ (x₀ ω, fun m ↦ Y m ω)) =
      (periodicTorusUniform (Fin 3) L).prod (P.map (fun ω m ↦ Y m ω)) :=
    hx₀.map_eq ▸ (indepFun_iff_map_prod_eq_prod_map_map hx₀.aemeasurable hY_meas.aemeasurable).mp
      hindep
  have hprobA : periodicTorusUniform (Fin 3) L A = ENNReal.ofReal (V / L ^ 3) := by
    have hvol_eq : periodicTorusVolume (Fin 3) L A =
        ENNReal.ofReal (L ^ 3) * periodicTorusUniform (Fin 3) L A := by
      rw [periodicTorusVolume_eq_smul_periodicTorusUniform]; simp
    rw [← ENNReal.mul_right_inj (ENNReal.ofReal_pos.mpr (pow_pos hLpos 3)).ne'
      ENNReal.ofReal_ne_top, ← hvol_eq, ← ENNReal.ofReal_toReal (measure_ne_top _ _),
      ← ENNReal.ofReal_mul (pow_pos hLpos 3).le, mul_div_cancel₀ _ (pow_pos hLpos 3).ne']; rfl
  let E : ℕ → Set (PeriodicTorus (Fin 3) L × (ℕ → PeriodicTorus (Fin 3) L)) := fun k ↦
    {p | ∀ j < k + 1, p.1 + p.2 j ∉ A}
  have hE_meas : ∀ k, MeasurableSet (E k) := fun k ↦ by
    rw [show E k = ⋂ j ∈ Finset.range (k + 1),
      (fun p : PeriodicTorus (Fin 3) L × (ℕ → PeriodicTorus (Fin 3) L) ↦
        p.1 + p.2 j) ⁻¹' Aᶜ by ext p; simp [E]]
    exact Finset.measurableSet_biInter _ fun j _ ↦
      hA.compl.preimage (measurable_fst.add ((measurable_pi_apply j).comp measurable_snd))
  have hstep : ∀ k < N, ENNReal.ofReal (1 / 2 : ℝ) ≤
      ∫⁻ ω, (E k).indicator 1 (x₀ ω, fun m ↦ Y m ω) ∂P := fun k hk ↦ by
    have hslice : ∀ y : ℕ → PeriodicTorus (Fin 3) L, ENNReal.ofReal (1 / 2 : ℝ) ≤
        periodicTorusUniform (Fin 3) L ((fun u ↦ (u, y)) ⁻¹' E k) := fun y ↦ by
      have hcompl : ((fun u ↦ (u, y)) ⁻¹' E k)ᶜ =
          ⋃ j ∈ Finset.range (k + 1), (-(y j)) +ᵥ A := by
        ext u; simp only [Set.mem_compl_iff, Set.mem_preimage, E, Set.mem_ofPred_eq, Set.mem_iUnion,
          Finset.mem_range, Set.mem_vadd_set, vadd_eq_add]; push Not
        exact ⟨fun ⟨j, hj, h⟩ ↦ ⟨j, hj, u + y j, h, by abel⟩,
          fun ⟨j, hj, a, ha, h⟩ ↦ ⟨j, hj, by rwa [show u + y j = a by rw [← h]; abel]⟩⟩
      have hle_half : periodicTorusUniform (Fin 3) L ((fun u ↦ (u, y)) ⁻¹' E k)ᶜ ≤
          ENNReal.ofReal (1 / 2 : ℝ) := by
        rw [hcompl]
        calc periodicTorusUniform (Fin 3) L (⋃ j ∈ Finset.range (k + 1), (-(y j)) +ᵥ A)
            ≤ ∑ j ∈ Finset.range (k + 1), periodicTorusUniform (Fin 3) L ((-(y j)) +ᵥ A) :=
              measure_biUnion_finset_le _ _
          _ = ((k + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (V / L ^ 3) := by simp [hprobA]
          _ = ENNReal.ofReal (((k + 1 : ℕ) : ℝ) * (V / L ^ 3)) := by
              rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          _ ≤ ENNReal.ofReal (1 / 2 : ℝ) := ENNReal.ofReal_le_ofReal <| by
              have hkN : ((k + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hk
              have hN : (N : ℝ) ≤ L ^ 3 / (2 * V) := Nat.floor_le (by positivity)
              have hVne : V ≠ 0 := hV.ne'
              have hmul := mul_le_mul_of_nonneg_right (hkN.trans hN)
                (by positivity : 0 ≤ V / L ^ 3)
              have hid : (L ^ 3 / (2 * V)) * (V / L ^ 3) = 1 / 2 := by
                field_simp [hVne, hLpos.ne']
              linarith
      have hms : MeasurableSet ((fun u ↦ (u, y)) ⁻¹' E k) :=
        (hE_meas k).preimage (measurable_id.prodMk (measurable_const (a := y)))
      have h1 : ENNReal.ofReal (1 / 2 : ℝ) + ENNReal.ofReal (1 / 2 : ℝ) = 1 := by
        rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
      exact ENNReal.le_of_add_le_add_right (measure_ne_top _ _) <| by
        rw [measure_add_measure_compl hms, measure_univ, ← h1]; exact add_le_add le_rfl hle_half
    have hint_eq : ∫⁻ ω, (E k).indicator 1 (x₀ ω, fun m ↦ Y m ω) ∂P =
        ((periodicTorusUniform (Fin 3) L).prod (P.map (fun ω m ↦ Y m ω))) (E k) := by
      rw [← lintegral_indicator_one (hE_meas k), ← hmap,
        lintegral_map' (measurable_one.indicator (hE_meas k)).aemeasurable
          (hx₀.aemeasurable.prodMk hY_meas.aemeasurable)]
    rw [hint_eq, Measure.prod_apply_symm (hE_meas k)]
    calc ENNReal.ofReal (1 / 2 : ℝ)
        = ∫⁻ _, ENNReal.ofReal (1 / 2 : ℝ) ∂(P.map (fun ω m ↦ Y m ω)) := by
          rw [lintegral_const, measure_univ, mul_one]
      _ ≤ _ := lintegral_mono hslice
  have hpt : ∀ ω : Ω, ∑ k ∈ Finset.range N, (E k).indicator 1 (x₀ ω, fun m ↦ Y m ω) ≤
      ENat.toENNReal (detectionStep (fun m ω ↦ x₀ ω + Y m ω) A ω) := fun ω ↦ by
    cases hτ : detectionStep (fun m ω ↦ x₀ ω + Y m ω) A ω with
    | top => change _ ≤ ENat.toENNReal (⊤ : ℕ∞); rw [ENat.toENNReal_top]; exact le_top
    | coe m =>
      have hle : ∀ k, (E k).indicator (fun _ ↦ (1 : ℝ≥0∞)) (x₀ ω, fun j ↦ Y j ω) ≤
          if k < m then 1 else 0 := fun k ↦ by
        by_cases hk : (x₀ ω, fun j ↦ Y j ω) ∈ E k
        · rw [Set.indicator_of_mem hk]
          have hkm : k < m := by
            by_contra hge; push Not at hge
            obtain ⟨j, hj, hmem⟩ := (detectionStep_le_iff _ A ω m).mp (by rw [hτ]; exact le_rfl)
            exact hk j (by omega) hmem
          simp [hkm]
        · rw [Set.indicator_of_notMem hk]; exact bot_le
      calc ∑ k ∈ Finset.range N, (E k).indicator 1 (x₀ ω, fun j ↦ Y j ω)
          ≤ ∑ k ∈ Finset.range N, (if k < m then (1 : ℝ≥0∞) else 0) :=
            Finset.sum_le_sum fun k _ ↦ hle k
        _ = ((Finset.range N).filter (· < m)).card := by simp
        _ ≤ (Finset.range m).card := by
            exact_mod_cast Finset.card_le_card fun k hk ↦
              Finset.mem_range.mpr (Finset.mem_filter.mp hk).2
        _ = ENat.toENNReal (WithTop.some m) := by
            rw [Finset.card_range, show (WithTop.some m : ℕ∞) = (m : ℕ∞) from rfl,
              ENat.toENNReal_coe]
  rw [meanDetectionStep_def]
  calc ENNReal.ofReal ((N : ℝ) / 2)
      = ∑ _ ∈ Finset.range N, ENNReal.ofReal (1 / 2 : ℝ) := by
        simp [← ENNReal.ofReal_natCast, div_eq_mul_inv]
    _ ≤ ∑ k ∈ Finset.range N, ∫⁻ ω, (E k).indicator 1 (x₀ ω, fun m ↦ Y m ω) ∂P :=
        Finset.sum_le_sum fun k hk ↦ hstep k (Finset.mem_range.mp hk)
    _ = ∫⁻ ω, (∑ k ∈ Finset.range N, (E k).indicator 1 (x₀ ω, fun m ↦ Y m ω)) ∂P :=
        (lintegral_finset_sum_aemeas _ fun k _ ↦
          (measurable_one.indicator (hE_meas k)).comp_aemeasurable
            (hx₀.aemeasurable.prodMk hY_meas.aemeasurable)).symm
    _ ≤ _ := lintegral_mono hpt

end EpochAndVolumeBounds

/-! ### 3. Concrete Non-Vacuity Witnesses -/

section Witnesses

private def unitGridPoint4 (m : ℕ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![-(4 : ℝ) / 2 + ((m % 4 : ℕ) : ℝ) + 1 / 2,
    -(4 : ℝ) / 2 + (((m / 4) % 4 : ℕ) : ℝ) + 1 / 2,
    -(4 : ℝ) / 2 + (((m / 16) % 4 : ℕ) : ℝ) + 1 / 2]

private lemma exists_unitGridPoint4_approx {u : EuclideanSpace ℝ (Fin 3)}
    (hu : ∀ a : Fin 3, u a ∈ Set.Ioc (-(4 : ℝ) / 2) ((4 : ℝ) / 2)) :
    ∃ m < 64, ∀ a : Fin 3, |unitGridPoint4 m a - u a| ≤ 1 / 2 := by
  let i : Fin 3 → ℕ := fun a ↦ min 3 (Nat.floor (u a + 2))
  have hi : ∀ a : Fin 3, i a < 4 := fun a ↦
    lt_of_le_of_lt (Nat.min_le_left _ _) (by norm_num)
  let m : ℕ := i 0 + 4 * (i 1 + 4 * i 2)
  have hm_lt : m < 64 := by
    have h0 := hi 0; have h1 := hi 1; have h2 := hi 2; dsimp [m]; omega
  have hm0 : m % 4 = i 0 := by have h0 := hi 0; dsimp [m]; omega
  have hm1 : (m / 4) % 4 = i 1 := by have h0 := hi 0; have h1 := hi 1; dsimp [m]; omega
  have hm2 : (m / 16) % 4 = i 2 := by
    have h0 := hi 0; have h1 := hi 1; have h2 := hi 2; dsimp [m]; omega
  have hcoord : ∀ a : Fin 3, |-(4 : ℝ) / 2 + (i a : ℝ) + 1 / 2 - u a| ≤ 1 / 2 := fun a ↦ by
    have hlo := (hu a).1; have hhi := (hu a).2
    let q : ℝ := u a + 2
    have hq0 : 0 < q := by dsimp [q]; linarith
    have hq4 : q ≤ 4 := by dsimp [q]; linarith
    rw [show -(4 : ℝ) / 2 + (i a : ℝ) + 1 / 2 - u a = (i a : ℝ) + 1 / 2 - q by dsimp [q]; ring]
    by_cases hlt : q < 4
    · have hfl_lt : Nat.floor q < 4 := (Nat.floor_lt hq0.le).mpr hlt
      have hia : i a = Nat.floor q := by dsimp [i, q] at hfl_lt ⊢; exact min_eq_right (by omega)
      rw [hia, abs_le]
      have h1 := Nat.floor_le hq0.le; have h2 := Nat.lt_floor_add_one q
      exact ⟨by linarith, by linarith⟩
    · have hqeq : q = 4 := le_antisymm hq4 (le_of_not_gt hlt)
      have hfl : Nat.floor q = 4 := by rw [hqeq]; exact Nat.floor_natCast 4
      have hia : i a = 3 := by
        dsimp [i]; change min 3 (Nat.floor q) = 3; rw [hfl]; norm_num
      rw [hia, hqeq]; norm_num
  refine ⟨m, hm_lt, fun a ↦ ?_⟩
  fin_cases a
  · simpa [unitGridPoint4, hm0] using hcoord 0
  · simpa [unitGridPoint4, hm1] using hcoord 1
  · simpa [unitGridPoint4, hm2] using hcoord 2

private lemma one_le_dist_unitGridPoint4_succ (s : ℕ) :
    let _ : Fact (0 < (4 : ℝ)) := ⟨by norm_num⟩
    (1 : ℝ) ≤ dist (periodicTorusMk 4 (unitGridPoint4 s))
      (periodicTorusMk 4 (unitGridPoint4 (s + 1))) := by
  intro _
  have hle : ‖((unitGridPoint4 (s + 1) 0 - unitGridPoint4 s 0 : ℝ) : AddCircle (4 : ℝ))‖ ≤
      dist (periodicTorusMk 4 (unitGridPoint4 s))
        (periodicTorusMk 4 (unitGridPoint4 (s + 1))) := by
    rw [dist_comm, dist_eq_norm, ← periodicTorusMk_sub]
    simpa [periodicTorusMk_apply] using
      PiLp.norm_apply_le (periodicTorusMk 4 (unitGridPoint4 (s + 1) - unitGridPoint4 s)) 0
  have hnorm1 : ‖((1 : ℝ) : AddCircle (4 : ℝ))‖ = 1 := by
    rw [(AddCircle.norm_coe_eq_abs_iff (4 : ℝ) (by norm_num)).mpr (by norm_num)]
    norm_num
  have hdiff_coe : ((unitGridPoint4 (s + 1) 0 - unitGridPoint4 s 0 : ℝ) : AddCircle (4 : ℝ)) =
      ((1 : ℝ) : AddCircle (4 : ℝ)) := by
    have hval : unitGridPoint4 (s + 1) 0 - unitGridPoint4 s 0 =
        (((s + 1) % 4 : ℕ) : ℝ) - ((s % 4 : ℕ) : ℝ) := by
      simp [unitGridPoint4]
    rw [hval]
    have hr : s % 4 < 4 := Nat.mod_lt s (by norm_num)
    by_cases hlt : s % 4 + 1 < 4
    · have hmod : (s + 1) % 4 = s % 4 + 1 := by omega
      rw [hmod, Nat.cast_add, Nat.cast_one, add_sub_cancel_left]
    · have heq : s % 4 = 3 := by omega
      have hmod : (s + 1) % 4 = 0 := by omega
      rw [hmod, heq, QuotientAddGroup.eq]
      refine ⟨1, ?_⟩
      norm_num
  rw [hdiff_coe, hnorm1] at hle
  exact hle

private lemma volume_cube_fin3 {a b : ℝ} (hab : a ≤ b) :
    (volume : Measure (EuclideanSpace ℝ (Fin 3)))
      {x | ∀ i : Fin 3, x i ∈ Set.Icc a b} = ENNReal.ofReal ((b - a) ^ 3) := by
  have hset : {x : EuclideanSpace ℝ (Fin 3) | ∀ i : Fin 3, x i ∈ Set.Icc a b} =
      WithLp.ofLp ⁻¹' Set.univ.pi (fun _ : Fin 3 ↦ Set.Icc a b) := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_univ_pi]
  rw [hset, (PiLp.volume_preserving_ofLp (Fin 3)).measure_preimage
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).nullMeasurableSet]
  change (Measure.pi fun _ : Fin 3 ↦ (volume : Measure ℝ)) _ = _
  rw [Measure.pi_pi]
  simp [Real.volume_Icc, ENNReal.ofReal_pow (sub_nonneg.mpr hab)]

private lemma dist_torus4_twoBalls_ge_one :
    let _ : Fact (0 < (4 : ℝ)) := ⟨by norm_num⟩
    let center : Fin 2 → EuclideanSpace ℝ (Fin 3) :=
      fun j ↦ WithLp.toLp 2 ![if j = 0 then (-1 : ℝ) else 1, 0, 0]
    ∀ j₁ j₂ : Fin 2, j₁ ≠ j₂ →
      ∀ x ∈ Metric.closedBall (center j₁) (1 / 2),
      ∀ y ∈ Metric.closedBall (center j₂) (1 / 2),
      (1 : ℝ) ≤ dist (periodicTorusMk 4 x) (periodicTorusMk 4 y) := by
  intro _ center j₁ j₂ hne x hx y hy
  have hkey : ∀ (u v : EuclideanSpace ℝ (Fin 3)),
      u ∈ Metric.closedBall (center 0) (1 / 2) →
      v ∈ Metric.closedBall (center 1) (1 / 2) →
      (1 : ℝ) ≤ dist (periodicTorusMk 4 u) (periodicTorusMk 4 v) := fun u v hu hv ↦ by
    have hu0 : |u 0 - (-1)| ≤ 1 / 2 := by
      have h1 : ‖u - center 0‖ ≤ 1 / 2 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hu
      have h2 := (PiLp.norm_apply_le (u - center 0) 0).trans h1
      simpa [center, Real.norm_eq_abs] using h2
    have hv0 : |v 0 - 1| ≤ 1 / 2 := by
      have h1 : ‖v - center 1‖ ≤ 1 / 2 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hv
      have h2 := (PiLp.norm_apply_le (v - center 1) 0).trans h1
      simpa [center, Real.norm_eq_abs] using h2
    rcases abs_le.mp hu0 with ⟨hu_lo, hu_hi⟩
    rcases abs_le.mp hv0 with ⟨hv_lo, hv_hi⟩
    have hle : ‖((v 0 - u 0 : ℝ) : AddCircle (4 : ℝ))‖ ≤
        dist (periodicTorusMk 4 u) (periodicTorusMk 4 v) := by
      rw [dist_comm, dist_eq_norm, ← periodicTorusMk_sub]
      simpa [periodicTorusMk_apply] using PiLp.norm_apply_le (periodicTorusMk 4 (v - u)) 0
    have hnorm : (1 : ℝ) ≤ ‖((v 0 - u 0 : ℝ) : AddCircle (4 : ℝ))‖ := by
      by_cases h2 : v 0 - u 0 ≤ 2
      · have habs : |v 0 - u 0| ≤ |(4 : ℝ)| / 2 := by
          rw [abs_of_nonneg (by linarith)]; norm_num; linarith
        rw [(AddCircle.norm_coe_eq_abs_iff (4 : ℝ) (by norm_num)).mpr habs,
          abs_of_nonneg (by linarith)]
        linarith
      · have hcoe : ((v 0 - u 0 : ℝ) : AddCircle (4 : ℝ)) =
            ((v 0 - u 0 - 4 : ℝ) : AddCircle (4 : ℝ)) := by
          rw [QuotientAddGroup.eq]; exact ⟨-1, by simp; ring⟩
        have habs : |v 0 - u 0 - 4| ≤ |(4 : ℝ)| / 2 := by
          rw [abs_of_neg (by linarith)]; norm_num; linarith
        rw [hcoe, (AddCircle.norm_coe_eq_abs_iff (4 : ℝ) (by norm_num)).mpr habs,
          abs_of_neg (by linarith)]
        linarith
    exact hnorm.trans hle
  fin_cases j₁ <;> fin_cases j₂
  · exact absurd rfl hne
  · exact hkey x y hx hy
  · rw [dist_comm]; exact hkey y x hy hx
  · exact absurd rfl hne

private lemma infinitePi_avoid_pow {A : Set (PeriodicTorus (Fin 3) 4)} (hA : MeasurableSet A)
    (x : PeriodicTorus (Fin 3) 4) (k : ℕ) :
    let _ : Fact (0 < (4 : ℝ)) := ⟨by norm_num⟩
    Measure.infinitePi (fun _ : ℕ ↦ periodicTorusUniform (Fin 3) 4)
      {y : ℕ → PeriodicTorus (Fin 3) 4 |
        ∀ j < k, x + ∑ s ∈ Finset.range (j + 1), y s ∉ A} =
      (periodicTorusUniform (Fin 3) 4 Aᶜ) ^ k := by
  intro _
  let μ : Measure (PeriodicTorus (Fin 3) 4) := periodicTorusUniform (Fin 3) 4
  let q : Measure (ℕ → PeriodicTorus (Fin 3) 4) := Measure.infinitePi fun _ : ℕ ↦ μ
  have hq_indep : iIndepFun (fun s (y : ℕ → PeriodicTorus (Fin 3) 4) ↦ y s) q := by
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map (fun s ↦ measurable_pi_apply s)]
    rw [show (fun (y : ℕ → PeriodicTorus (Fin 3) 4) s ↦ y s) = id from rfl, Measure.map_id]
    dsimp only [q]
    congr 1; funext s; exact (Measure.infinitePi_map_eval (fun _ : ℕ ↦ μ) s).symm
  induction k with
  | zero =>
    have huniv : {y : ℕ → PeriodicTorus (Fin 3) 4 |
        ∀ j < 0, x + ∑ s ∈ Finset.range (j + 1), y s ∉ A} = Set.univ := by ext y; simp
    rw [huniv, pow_zero, measure_univ]
  | succ k ih =>
    let pref : (ℕ → PeriodicTorus (Fin 3) 4) → (Fin k → PeriodicTorus (Fin 3) 4) :=
      fun y i ↦ y i.1
    have hpref_meas : Measurable pref := Measurable.of_eval fun i ↦ measurable_pi_apply i.1
    have hdisj : Disjoint (Set.Iio k) ({k} : Set ℕ) :=
      Set.disjoint_singleton_right.mpr (by simp)
    have hind : IndepFun pref (fun y ↦ y k) q :=
      (hq_indep.indepFun_set (Set.Iio k) {k} hdisj (fun s ↦ measurable_pi_apply s)).comp
        (Measurable.of_eval fun (i : Fin k) ↦ measurable_pi_apply (⟨i.1, i.2⟩ : Set.Iio k))
        (measurable_pi_apply (⟨k, rfl⟩ : ({k} : Set ℕ)))
    have hmap : q.map (fun y ↦ (pref y, y k)) = (q.map pref).prod μ := by
      have h1 := (indepFun_iff_map_prod_eq_prod_map_map hpref_meas.aemeasurable
        (measurable_pi_apply k).aemeasurable).mp hind
      rwa [Measure.infinitePi_map_eval (fun _ : ℕ ↦ μ) k] at h1
    let Spref : Set (Fin k → PeriodicTorus (Fin 3) 4) :=
      {p | ∀ j : Fin k, x + ∑ s ∈ Finset.range (j.1 + 1),
        (if h : s < k then p ⟨s, h⟩ else 0) ∉ A}
    let S : Set ((Fin k → PeriodicTorus (Fin 3) 4) × PeriodicTorus (Fin 3) 4) :=
      {p | p.1 ∈ Spref ∧ (x + ∑ i : Fin k, p.1 i) + p.2 ∉ A}
    have hSpref_meas : MeasurableSet Spref := by
      have heq : Spref = ⋂ j : Fin k,
          (fun p : Fin k → PeriodicTorus (Fin 3) 4 ↦
            x + ∑ s ∈ Finset.range (j.1 + 1), if h : s < k then p ⟨s, h⟩ else 0) ⁻¹' Aᶜ := by
        ext p; simp [Spref]
      rw [heq]
      refine MeasurableSet.iInter fun j ↦ hA.compl.preimage <|
        measurable_const.add (Finset.measurable_sum _ fun s _ ↦ ?_)
      by_cases hs : s < k
      · convert measurable_pi_apply (⟨s, hs⟩ : Fin k) using 1; ext p; simp [hs]
      · convert measurable_const (a := (0 : PeriodicTorus (Fin 3) 4)) using 1; ext p; simp [hs]
    have hS_meas : MeasurableSet S :=
      (hSpref_meas.preimage measurable_fst).inter <|
        hA.compl.preimage <|
          (measurable_const.add
            (Finset.measurable_sum _ fun i _ ↦ (measurable_pi_apply i).comp measurable_fst)).add
            measurable_snd
    have hpre_pref : pref ⁻¹' Spref =
        {y : ℕ → PeriodicTorus (Fin 3) 4 |
          ∀ j < k, x + ∑ s ∈ Finset.range (j + 1), y s ∉ A} := by
      ext y; simp only [Set.mem_preimage, Spref, Set.mem_ofPred_eq]
      constructor
      · intro h j hj
        have h1 := h ⟨j, hj⟩
        convert h1 using 2; congr 1
        refine Finset.sum_congr rfl fun s hs ↦ ?_
        have hsk : s < k := lt_of_lt_of_le (Finset.mem_range.mp hs) (Nat.succ_le_of_lt hj)
        simp [pref, hsk]
      · intro h j
        have h1 := h j.1 j.2
        convert h1 using 2; congr 1
        refine Finset.sum_congr rfl fun s hs ↦ ?_
        have hsk : s < k := lt_of_lt_of_le (Finset.mem_range.mp hs) (Nat.succ_le_of_lt j.2)
        simp [pref, hsk]
    have hpre_S : (fun y ↦ (pref y, y k)) ⁻¹' S =
        {y : ℕ → PeriodicTorus (Fin 3) 4 |
          ∀ j < k + 1, x + ∑ s ∈ Finset.range (j + 1), y s ∉ A} := by
      ext y
      simp only [Set.mem_preimage, S, Set.mem_ofPred_eq]
      have hlast : (x + ∑ i : Fin k, pref y i) + y k =
          x + ∑ s ∈ Finset.range (k + 1), y s := by
        rw [Fin.sum_univ_eq_sum_range (fun s ↦ y s) k, Finset.sum_range_succ, add_assoc]
      have hpref_iff : pref y ∈ Spref ↔
          ∀ j < k, x + ∑ s ∈ Finset.range (j + 1), y s ∉ A := by
        change y ∈ pref ⁻¹' Spref ↔ _; rw [hpre_pref]; rfl
      rw [hpref_iff, hlast]
      constructor
      · rintro ⟨h1, h2⟩ j hj
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
        · exact h1 j hlt
        · exact h2
      · intro h
        exact ⟨fun j hj ↦ h j (Nat.lt_succ_of_lt hj), h k (Nat.lt_succ_self k)⟩
    have : IsProbabilityMeasure (q.map pref) :=
      (Measure.isProbabilityMeasure_map_iff hpref_meas.aemeasurable).mpr inferInstance
    calc q {y : ℕ → PeriodicTorus (Fin 3) 4 |
            ∀ j < k + 1, x + ∑ s ∈ Finset.range (j + 1), y s ∉ A}
        = q ((fun y ↦ (pref y, y k)) ⁻¹' S) := by rw [hpre_S]
      _ = ((q.map pref).prod μ) S := by
          rw [← hmap, Measure.map_apply (hpref_meas.prodMk (measurable_pi_apply k)) hS_meas]
      _ = ∫⁻ p, μ (Prod.mk p ⁻¹' S) ∂(q.map pref) := Measure.prod_apply hS_meas
      _ = ∫⁻ p, Spref.indicator (fun _ ↦ μ Aᶜ) p ∂(q.map pref) := by
          refine lintegral_congr fun p ↦ ?_
          by_cases hp : p ∈ Spref
          · rw [Set.indicator_of_mem hp]
            have hslice : Prod.mk p ⁻¹' S = (-(x + ∑ i : Fin k, p i)) +ᵥ Aᶜ := by
              ext w
              simp only [Set.mem_preimage, S, Set.mem_ofPred_eq, hp, true_and, Set.mem_vadd_set,
                Set.mem_compl_iff, vadd_eq_add]
              exact ⟨fun hw ↦ ⟨(x + ∑ i : Fin k, p i) + w, hw, by abel⟩,
                fun ⟨a, ha, hwa⟩ ↦ by rwa [show (x + ∑ i : Fin k, p i) + w = a by
                  rw [← hwa]; abel]⟩
            rw [hslice, periodicTorusUniform_vadd_eq]
          · rw [Set.indicator_of_notMem hp]
            have hslice : Prod.mk p ⁻¹' S = ∅ := by ext w; simp [S, hp]
            rw [hslice, measure_empty]
      _ = μ Aᶜ * (q.map pref) Spref := lintegral_indicator_const hSpref_meas _
      _ = μ Aᶜ * (μ Aᶜ) ^ k := by
          rw [Measure.map_apply hpref_meas hSpref_meas, hpre_pref, ih]
      _ = (μ Aᶜ) ^ (k + 1) := by rw [pow_succ']

/-- Concrete non-vacuity witness under standard Lean axioms instantiating:
1. `exitBallEpoch` on a unit-step real trajectory;
2. `meanDetectionStep_ge_volume_ratio` on the concrete proper target
   `periodicTorusMk 4 '' Metric.closedBall 0 1` in `PeriodicTorus (Fin 3) 4` with a genuinely
   moving deterministic periodic grid scan having strictly positive lower bound and finite mean
   detection step; and
3. all hypotheses of `meanDetectionTime_additivePath_ge_of_packing` on a non-degenerate i.i.d.
   uniform-increment additive walk on `PeriodicTorus (Fin 3) 4` with strictly positive step-norm
   cost, `M = 2` separated regions, strictly positive lower bound, and finite mean detection time.
-/
theorem exists_torusSearchBounds_witness :
    let _ : Fact (0 < (4 : ℝ)) := ⟨by norm_num⟩
    exitBallEpoch (fun n : ℕ ↦ (n : ℝ)) 1 1 = (1 : WithTop ℕ) ∧
    (let A : Set (PeriodicTorus (Fin 3) 4) :=
        periodicTorusMk 4 '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1;
      A ≠ Set.univ ∧ MeasurableSet A ∧
      0 < (periodicTorusVolume (Fin 3) 4).real A ∧
      0 < ENNReal.ofReal ((Nat.floor ((4 : ℝ) ^ 3 /
        (2 * (periodicTorusVolume (Fin 3) 4).real A)) : ℝ) / 2) ∧
      ∃ Y : ℕ → PeriodicTorus (Fin 3) 4 → PeriodicTorus (Fin 3) 4,
        (∀ m, Measurable (Y m)) ∧
        IndepFun (id : PeriodicTorus (Fin 3) 4 → PeriodicTorus (Fin 3) 4)
          (fun x m ↦ Y m x) (periodicTorusUniform (Fin 3) 4) ∧
        (∀ s x, (1 : ℝ) ≤ dist (x + Y s x) (x + Y (s + 1) x)) ∧
        ENNReal.ofReal ((Nat.floor ((4 : ℝ) ^ 3 /
          (2 * (periodicTorusVolume (Fin 3) 4).real A)) : ℝ) / 2) ≤
          meanDetectionStep (periodicTorusUniform (Fin 3) 4) (fun m x ↦ x + Y m x) A ∧
        meanDetectionStep (periodicTorusUniform (Fin 3) 4) (fun m x ↦ x + Y m x) A < ⊤) ∧
    (let μ : Measure (PeriodicTorus (Fin 3) 4) := periodicTorusUniform (Fin 3) 4;
      let P : Measure (PeriodicTorus (Fin 3) 4 × (ℕ → PeriodicTorus (Fin 3) 4)) :=
        μ.prod (Measure.infinitePi fun _ : ℕ ↦ μ);
      let x₀ : PeriodicTorus (Fin 3) 4 × (ℕ → PeriodicTorus (Fin 3) 4) →
          PeriodicTorus (Fin 3) 4 := Prod.fst;
      let V : ℕ → PeriodicTorus (Fin 3) 4 × (ℕ → PeriodicTorus (Fin 3) 4) →
          EuclideanSpace ℝ (Fin 3) := fun s ω ↦ periodicTorusLift 4 (ω.2 s);
      let ν : Measure (EuclideanSpace ℝ (Fin 3)) := μ.map (periodicTorusLift 4);
      let c : EuclideanSpace ℝ (Fin 3) → ℝ≥0∞ := fun v ↦ ENNReal.ofReal ‖v‖;
      let center : Fin 2 → EuclideanSpace ℝ (Fin 3) :=
        fun j ↦ WithLp.toLp 2 ![if j = 0 then (-1 : ℝ) else 1, 0, 0];
      let A : Set (PeriodicTorus (Fin 3) 4) :=
        periodicTorusMk 4 '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) (1 / 4);
      let C : Fin 2 → Set (PeriodicTorus (Fin 3) 4) :=
        fun j ↦ periodicTorusMk 4 '' Metric.closedBall (center j) (1 / 4);
      let U : Fin 2 → Set (PeriodicTorus (Fin 3) 4) :=
        fun j ↦ periodicTorusMk 4 '' Metric.closedBall (center j) (1 / 2);
      let X : ℕ → PeriodicTorus (Fin 3) 4 × (ℕ → PeriodicTorus (Fin 3) 4) →
          PeriodicTorus (Fin 3) 4 :=
        fun m ω ↦ x₀ ω + periodicTorusMk 4 (additivePath 0 (fun s ↦ V s ω) m);
      HasLaw x₀ μ P ∧
      (∀ s, Measurable (V s)) ∧
      (∀ s, HasLaw (V s) ν P) ∧
      iIndepFun V P ∧
      IndepFun x₀ (fun ω s ↦ V s ω) P ∧
      Measurable c ∧
      (∀ j, MeasurableSet (U j)) ∧
      (∀ j, MeasurableSet (C j)) ∧
      (∀ j, C j ⊆ U j) ∧
      (∀ j, ENNReal.ofReal (1 / 4096 : ℝ) ≤ μ (C j)) ∧
      (∀ j₁ j₂, j₁ ≠ j₂ → ∀ p ∈ U j₁, ∀ q ∈ U j₂, 2 * (1 / 2 : ℝ) ≤ dist p q) ∧
      (∀ j, ∀ u ∈ C j, u +ᵥ A ⊆ U j) ∧
      0 < ENNReal.ofReal (((2 - 2 / 2 : ℕ) : ℝ) * (1 / 4096 : ℝ)) * ((2 / 2 : ℕ) : ℝ≥0∞) *
        meanDetectionTime P (fun s ω ↦ c (V s ω)) (exitBallStep X (1 / 2)) ∧
      ENNReal.ofReal (((2 - 2 / 2 : ℕ) : ℝ) * (1 / 4096 : ℝ)) * ((2 / 2 : ℕ) : ℝ≥0∞) *
        meanDetectionTime P (fun s ω ↦ c (V s ω)) (exitBallStep X (1 / 2)) ≤
        meanDetectionTime P (fun s ω ↦ c (V s ω)) (detectionStep X A) ∧
      meanDetectionTime P (fun s ω ↦ c (V s ω)) (detectionStep X A) < ⊤) := by
  let _ : Fact (0 < (4 : ℝ)) := ⟨by norm_num⟩
  -- Part 1: exitBallEpoch on unit-step real trajectory
  have hepoch : exitBallEpoch (fun n : ℕ ↦ (n : ℝ)) 1 1 = (1 : WithTop ℕ) := by
    rw [exitBallEpoch_succ, exitBallEpoch_zero]
    change (0 : WithTop ℕ) + exitBallStep (fun n _ ↦ ((0 + n : ℕ) : ℝ)) 1 () = 1
    rw [zero_add]; refine le_antisymm ((exitBallStep_le_iff _ _ _ _).mpr ⟨1, le_rfl, by simp⟩) ?_
    by_contra hlt; push Not at hlt
    rw [show (1 : WithTop ℕ) = ((1 : ℕ) : WithTop ℕ) from rfl, exitBallStep_lt_iff] at hlt
    rcases hlt with ⟨j, hj, hdist⟩; obtain rfl : j = 0 := by omega
    simp at hdist; linarith
  -- Part 2: volume-ratio witness on concrete proper target with moving periodic grid scan
  let B₁ : Set (EuclideanSpace ℝ (Fin 3)) := Metric.closedBall 0 1
  let A₁ : Set (PeriodicTorus (Fin 3) 4) := periodicTorusMk 4 '' B₁
  have hB₁_sub : B₁ ⊆ {x | ∀ a : Fin 3, x a ∈ Set.Ioc (-4 / 2 : ℝ) (4 / 2)} := fun x hx a ↦ by
    rcases abs_le.mp ((PiLp.norm_apply_le x a).trans
      (by simpa [B₁, Metric.mem_closedBall, dist_zero_right] using hx)) with ⟨hlo, hhi⟩
    exact ⟨by linarith, by linarith⟩
  have hA₁_meas : MeasurableSet A₁ :=
    ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1).image
      (continuous_periodicTorusMk 4)).isClosed.measurableSet
  have hV₁_eq : periodicTorusVolume (Fin 3) 4 A₁ = volume B₁ :=
    periodicTorusVolume_image_periodicTorusMk_eq (L := 4) hB₁_sub
  have hV₁_pos : 0 < (periodicTorusVolume (Fin 3) 4).real A₁ := by
    rw [measureReal_def, hV₁_eq]
    exact ENNReal.toReal_pos
      ((Metric.measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin 3)) zero_lt_one).trans_le
        (measure_mono Metric.ball_subset_closedBall)).ne'
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1).measure_lt_top.ne
  have hV₁_le : (periodicTorusVolume (Fin 3) 4).real A₁ ≤ 8 := by
    have hsub : B₁ ⊆ {x : EuclideanSpace ℝ (Fin 3) | ∀ a : Fin 3, x a ∈ Set.Icc (-1) 1} :=
      fun x hx a ↦ abs_le.mp ((PiLp.norm_apply_le x a).trans
        (by simpa [B₁, Metric.mem_closedBall, dist_zero_right] using hx))
    have hle : volume B₁ ≤ ENNReal.ofReal 8 :=
      (measure_mono hsub).trans <| by
        rw [volume_cube_fin3 (a := -1) (b := 1) (by norm_num)]
        exact le_of_eq (by congr 1; norm_num)
    rw [measureReal_def, hV₁_eq]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq (by norm_num)
  have hA₁_ne : A₁ ≠ Set.univ := fun heq ↦ by
    have huniv : (periodicTorusVolume (Fin 3) 4).real Set.univ = 64 := by
      rw [periodicTorusVolume_real_univ]; norm_num
    rw [heq, huniv] at hV₁_le; linarith
  have hfl₁_pos : 0 < ENNReal.ofReal ((Nat.floor ((4 : ℝ) ^ 3 /
      (2 * (periodicTorusVolume (Fin 3) 4).real A₁)) : ℝ) / 2) := by
    have hge1 : (1 : ℝ) ≤ (4 : ℝ) ^ 3 / (2 * (periodicTorusVolume (Fin 3) 4).real A₁) := by
      rw [le_div_iff₀ (by linarith)]; linarith
    have hfl1 : 1 ≤ Nat.floor ((4 : ℝ) ^ 3 / (2 * (periodicTorusVolume (Fin 3) 4).real A₁)) :=
      Nat.le_floor (by simpa using hge1)
    have hfl_real : (1 : ℝ) ≤
        (Nat.floor ((4 : ℝ) ^ 3 / (2 * (periodicTorusVolume (Fin 3) 4).real A₁)) : ℝ) := by
      exact_mod_cast hfl1
    exact ENNReal.ofReal_pos.mpr (by linarith)
  let Y₁ : ℕ → PeriodicTorus (Fin 3) 4 → PeriodicTorus (Fin 3) 4 :=
    fun m _ ↦ periodicTorusMk 4 (unitGridPoint4 m)
  have hY₁_meas : ∀ m, Measurable (Y₁ m) := fun _ ↦ measurable_const
  have hY₁_indep : IndepFun (id : PeriodicTorus (Fin 3) 4 → PeriodicTorus (Fin 3) 4)
      (fun x m ↦ Y₁ m x) (periodicTorusUniform (Fin 3) 4) :=
    indepFun_const_right id (fun m ↦ periodicTorusMk 4 (unitGridPoint4 m))
  have hY₁_move : ∀ s x, (1 : ℝ) ≤ dist (x + Y₁ s x) (x + Y₁ (s + 1) x) := fun s x ↦ by
    simpa [Y₁, dist_add_left] using one_le_dist_unitGridPoint4_succ s
  have hvol_lb := meanDetectionStep_ge_volume_ratio
    (P := periodicTorusUniform (Fin 3) 4) (x₀ := id) (Y := Y₁)
    ⟨aemeasurable_id, Measure.map_id⟩ hY₁_meas hY₁_indep hA₁_meas hV₁_pos
  have hvol_fin : meanDetectionStep (periodicTorusUniform (Fin 3) 4)
      (fun m x ↦ x + Y₁ m x) A₁ < ⊤ := by
    have hhit : ∀ x : PeriodicTorus (Fin 3) 4,
        detectionStep (fun m x ↦ x + Y₁ m x) A₁ x ≤ (64 : ℕ) := fun x ↦ by
      rw [detectionStep_le_iff]
      let u : EuclideanSpace ℝ (Fin 3) := periodicTorusLift 4 (-x)
      have hu : ∀ a : Fin 3, u a ∈ Set.Ioc (-(4 : ℝ) / 2) ((4 : ℝ) / 2) := fun a ↦
        periodicTorusLift_mem_Ioc (L := 4) (-x) a
      obtain ⟨m, hm_lt, hm_approx⟩ := exists_unitGridPoint4_approx hu
      refine ⟨m, hm_lt.le, unitGridPoint4 m - u, ?_, ?_⟩
      · rw [Metric.mem_closedBall, dist_zero_right]
        have hsq : ‖unitGridPoint4 m - u‖ ^ 2 ≤ 1 ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          have hsum : ∑ a : Fin 3, ‖(unitGridPoint4 m - u) a‖ ^ 2 ≤
              ∑ _ : Fin 3, (1 / 2 : ℝ) ^ 2 := Finset.sum_le_sum fun a _ ↦ by
            rw [PiLp.sub_apply, Real.norm_eq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hm_approx a) 2
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            Nat.cast_ofNat] at hsum
          linarith
        nlinarith [norm_nonneg (unitGridPoint4 m - u)]
      · rw [periodicTorusMk_sub, periodicTorusMk_periodicTorusLift, sub_neg_eq_add, add_comm]
    rw [meanDetectionStep_def]
    have hpt : ∀ x, ENat.toENNReal (detectionStep (fun m x ↦ x + Y₁ m x) A₁ x) ≤ (64 : ℝ≥0∞) :=
      fun x ↦ (ENat.toENNReal_le.mpr (hhit x)).trans_eq (ENat.toENNReal_coe 64)
    refine (lintegral_mono hpt).trans_lt ?_
    rw [lintegral_const, measure_univ, mul_one]
    exact ENNReal.natCast_lt_top 64
  -- Part 3: full 12-hypothesis i.i.d. additive-walk packing witness on PeriodicTorus (Fin 3) 4
  let μ : Measure (PeriodicTorus (Fin 3) 4) := periodicTorusUniform (Fin 3) 4
  let q : Measure (ℕ → PeriodicTorus (Fin 3) 4) := Measure.infinitePi fun _ : ℕ ↦ μ
  let P : Measure (PeriodicTorus (Fin 3) 4 × (ℕ → PeriodicTorus (Fin 3) 4)) := μ.prod q
  let x₀ : PeriodicTorus (Fin 3) 4 × (ℕ → PeriodicTorus (Fin 3) 4) →
      PeriodicTorus (Fin 3) 4 := Prod.fst
  let V : ℕ → PeriodicTorus (Fin 3) 4 × (ℕ → PeriodicTorus (Fin 3) 4) →
      EuclideanSpace ℝ (Fin 3) := fun s ω ↦ periodicTorusLift 4 (ω.2 s)
  let ν : Measure (EuclideanSpace ℝ (Fin 3)) := μ.map (periodicTorusLift 4)
  let c : EuclideanSpace ℝ (Fin 3) → ℝ≥0∞ := fun v ↦ ENNReal.ofReal ‖v‖
  let center : Fin 2 → EuclideanSpace ℝ (Fin 3) :=
    fun j ↦ WithLp.toLp 2 ![if j = 0 then (-1 : ℝ) else 1, 0, 0]
  let A : Set (PeriodicTorus (Fin 3) 4) :=
    periodicTorusMk 4 '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) (1 / 4)
  let C : Fin 2 → Set (PeriodicTorus (Fin 3) 4) :=
    fun j ↦ periodicTorusMk 4 '' Metric.closedBall (center j) (1 / 4)
  let U : Fin 2 → Set (PeriodicTorus (Fin 3) 4) :=
    fun j ↦ periodicTorusMk 4 '' Metric.closedBall (center j) (1 / 2)
  let X : ℕ → PeriodicTorus (Fin 3) 4 × (ℕ → PeriodicTorus (Fin 3) 4) →
      PeriodicTorus (Fin 3) 4 :=
    fun m ω ↦ x₀ ω + periodicTorusMk 4 (additivePath 0 (fun s ↦ V s ω) m)
  have hlift_meas : Measurable (periodicTorusLift (ι := Fin 3) 4) :=
    measurable_periodicTorusLift 4
  have hmap_fst : P.map Prod.fst = μ := by simp [P, Measure.map_fst_prod]
  have hmap_snd : P.map Prod.snd = q := by simp [P, Measure.map_snd_prod]
  have hx₀ : HasLaw x₀ μ P := ⟨measurable_fst.aemeasurable, hmap_fst⟩
  have hV_meas : ∀ s, Measurable (V s) := fun s ↦
    hlift_meas.comp ((measurable_pi_apply s).comp measurable_snd)
  have hcoord_map : ∀ s, P.map (fun ω ↦ ω.2 s) = μ := fun s ↦ by
    rw [show (fun ω : PeriodicTorus (Fin 3) 4 × (ℕ → PeriodicTorus (Fin 3) 4) ↦ ω.2 s) =
      (fun y : ℕ → PeriodicTorus (Fin 3) 4 ↦ y s) ∘ Prod.snd from rfl,
      ← Measure.map_map (measurable_pi_apply s) measurable_snd, hmap_snd,
      Measure.infinitePi_map_eval]
  have hV_law : ∀ s, HasLaw (V s) ν P := fun s ↦
    ⟨(hV_meas s).aemeasurable, by
      change P.map ((periodicTorusLift 4) ∘ fun ω ↦ ω.2 s) = μ.map (periodicTorusLift 4)
      rw [← Measure.map_map hlift_meas
        ((measurable_pi_apply s).comp measurable_snd), hcoord_map s]⟩
  have hcoord_indep : iIndepFun (fun s (ω : PeriodicTorus (Fin 3) 4 ×
      (ℕ → PeriodicTorus (Fin 3) 4)) ↦ ω.2 s) P := by
    have hm : ∀ s, Measurable (fun ω : PeriodicTorus (Fin 3) 4 ×
        (ℕ → PeriodicTorus (Fin 3) 4) ↦ ω.2 s) :=
      fun s ↦ (measurable_pi_apply s).comp measurable_snd
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map hm]
    change P.map Prod.snd = Measure.infinitePi fun s ↦ P.map (fun ω ↦ ω.2 s)
    rw [hmap_snd]; dsimp only [q]; congr 1; funext s; exact (hcoord_map s).symm
  have hV_indep : iIndepFun V P :=
    hcoord_indep.comp (fun _ ↦ periodicTorusLift 4) (fun _ ↦ hlift_meas)
  have hind_fst_snd : IndepFun (Prod.fst : PeriodicTorus (Fin 3) 4 ×
      (ℕ → PeriodicTorus (Fin 3) 4) → PeriodicTorus (Fin 3) 4) Prod.snd P := by
    rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
      measurable_snd.aemeasurable, hmap_fst, hmap_snd]
    exact Measure.map_id
  have hx₀V : IndepFun x₀ (fun ω s ↦ V s ω) P :=
    hind_fst_snd.comp measurable_id
      (Measurable.of_eval fun s ↦ hlift_meas.comp (measurable_pi_apply s))
  have hc : Measurable c := ENNReal.measurable_ofReal.comp measurable_norm
  have hU_meas : ∀ j, MeasurableSet (U j) := fun j ↦
    ((isCompact_closedBall (center j) (1 / 2)).image
      (continuous_periodicTorusMk 4)).isClosed.measurableSet
  have hC_meas : ∀ j, MeasurableSet (C j) := fun j ↦
    ((isCompact_closedBall (center j) (1 / 4)).image
      (continuous_periodicTorusMk 4)).isClosed.measurableSet
  have hA_meas : MeasurableSet A :=
    ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) (1 / 4)).image
      (continuous_periodicTorusMk 4)).isClosed.measurableSet
  have hCU : ∀ j, C j ⊆ U j := fun j ↦
    Set.image_mono (Metric.closedBall_subset_closedBall (by norm_num))
  have hA_prob : ENNReal.ofReal (1 / 4096 : ℝ) ≤ μ A := by
    have hbox_sub : {x : EuclideanSpace ℝ (Fin 3) | ∀ a : Fin 3, x a ∈ Set.Icc (-1 / 8) (1 / 8)} ⊆
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) (1 / 4) := fun x hx ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      have hsq : ‖x‖ ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        have hsum : ∑ a : Fin 3, ‖x a‖ ^ 2 ≤ ∑ _ : Fin 3, (1 / 8 : ℝ) ^ 2 :=
          Finset.sum_le_sum fun a _ ↦ by
            rw [Real.norm_eq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _)
              (abs_le.mpr ⟨by linarith [(hx a).1], (hx a).2⟩) 2
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_ofNat] at hsum
        linarith
      nlinarith [norm_nonneg x]
    have hball_sub : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) (1 / 4) ⊆
        {x | ∀ a : Fin 3, x a ∈ Set.Ioc (-4 / 2 : ℝ) (4 / 2)} := fun x hx a ↦ by
      rcases abs_le.mp ((PiLp.norm_apply_le x a).trans
        (by simpa [Metric.mem_closedBall, dist_zero_right] using hx)) with ⟨hlo, hhi⟩
      exact ⟨by linarith, by linarith⟩
    have hvol_ge : ENNReal.ofReal (1 / 64 : ℝ) ≤ periodicTorusVolume (Fin 3) 4 A := by
      rw [periodicTorusVolume_image_periodicTorusMk_eq (L := 4) hball_sub]
      refine (le_of_eq ?_).trans (measure_mono hbox_sub)
      rw [volume_cube_fin3 (a := -1 / 8) (b := 1 / 8) (by norm_num)]
      congr 1; norm_num
    have hvol_eq : periodicTorusVolume (Fin 3) 4 A = ENNReal.ofReal 64 * μ A := by
      rw [periodicTorusVolume_eq_smul_periodicTorusUniform]; simp [μ]; norm_num
    rw [hvol_eq] at hvol_ge
    refine (ENNReal.mul_le_mul_iff_right
      (ENNReal.ofReal_pos.mpr (by norm_num : (0 : ℝ) < 64)).ne' ENNReal.ofReal_ne_top).mp ?_
    calc ENNReal.ofReal 64 * ENNReal.ofReal (1 / 4096 : ℝ)
        = ENNReal.ofReal (1 / 64 : ℝ) := by
          rw [← ENNReal.ofReal_mul (by norm_num)]; congr 1; norm_num
      _ ≤ ENNReal.ofReal 64 * μ A := hvol_ge
  have hC_prob : ∀ j, ENNReal.ofReal (1 / 4096 : ℝ) ≤ μ (C j) := fun j ↦ by
    have hCj_eq : C j = periodicTorusMk 4 (center j) +ᵥ A := by
      ext p
      simp only [C, A, Set.mem_image, Set.mem_vadd_set, vadd_eq_add]
      constructor
      · rintro ⟨x, hx, rfl⟩
        refine ⟨periodicTorusMk 4 (x - center j), ⟨x - center j, ?_, rfl⟩, ?_⟩
        · simpa [Metric.mem_closedBall, dist_eq_norm] using hx
        · rw [← periodicTorusMk_add]; congr 1; abel
      · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
        refine ⟨center j + y, ?_, by rw [periodicTorusMk_add]⟩
        simpa [Metric.mem_closedBall, dist_eq_norm] using hy
    rw [hCj_eq, periodicTorusUniform_vadd_eq]; exact hA_prob
  have hsep : ∀ j₁ j₂, j₁ ≠ j₂ → ∀ p ∈ U j₁, ∀ q ∈ U j₂, 2 * (1 / 2 : ℝ) ≤ dist p q := by
    rintro j₁ j₂ hne _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    have h1 := dist_torus4_twoBalls_ge_one j₁ j₂ hne x hx y hy
    linarith
  have hshift : ∀ j, ∀ u ∈ C j, u +ᵥ A ⊆ U j := by
    rintro j _ ⟨x, hx, rfl⟩ _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    refine ⟨x + y, ?_, by simp [vadd_eq_add, periodicTorusMk_add]⟩
    rw [Metric.mem_closedBall, dist_eq_norm] at hx hy ⊢
    rw [sub_zero] at hy
    calc ‖x + y - center j‖ = ‖(x - center j) + y‖ := by congr 1; abel
      _ ≤ ‖x - center j‖ + ‖y‖ := norm_add_le _ _
      _ ≤ 1 / 4 + 1 / 4 := add_le_add hx hy
      _ = 1 / 2 := by norm_num
  have hpack_lb := meanDetectionTime_additivePath_ge_of_packing
    hx₀ hV_meas hV_law hV_indep hx₀V hc (g := 1 / 2) (p₀ := 1 / 4096) (by norm_num)
    hU_meas hC_meas hCU hC_prob hsep hshift
  have hexit_pos : 0 < meanDetectionTime P (fun s ω ↦ c (V s ω)) (exitBallStep X (1 / 2)) := by
    have hge_c0 : ∀ ω, c (V 0 ω) ≤
        detectionTime (fun s ω ↦ c (V s ω)) (exitBallStep X (1 / 2)) ω := fun ω ↦ by
      have h1 : (1 : WithTop ℕ) ≤ exitBallStep X (1 / 2) ω :=
        one_le_exitBallStep_of_pos X (by norm_num) ω
      cases hτ : exitBallStep X (1 / 2) ω with
      | top => rw [detectionTime_top _ hτ]; exact le_top
      | coe m =>
        rw [hτ] at h1
        have hm1 : 1 ≤ m := WithTop.coe_le_coe.mp (show ((1 : ℕ) : WithTop ℕ) ≤ m from h1)
        rw [detectionTime_coe _ hτ, elapsedStepSum_def]
        exact Finset.single_le_sum (f := fun s ↦ c (V s ω)) (fun _ _ ↦ bot_le)
          (Finset.mem_range.mpr (by omega))
    have hc0_pos : 0 < ∫⁻ ω, c (V 0 ω) ∂P := by
      let S₁ : Set (PeriodicTorus (Fin 3) 4) :=
        periodicTorusMk 4 '' Metric.closedBall (center 1) (1 / 4)
      have hS₁_meas : MeasurableSet S₁ := hC_meas 1
      have hS₁_pos : 0 < μ S₁ := (ENNReal.ofReal_pos.mpr (by norm_num)).trans_le (hC_prob 1)
      have hnorm_ge : ∀ p ∈ S₁, ENNReal.ofReal (1 / 2 : ℝ) ≤ c (periodicTorusLift 4 p) := by
        rintro _ ⟨x, hx, rfl⟩
        have hx_box : ∀ a : Fin 3, x a ∈ Set.Ioc (-4 / 2 : ℝ) (4 / 2) := fun a ↦ by
          have h1 : ‖x - center 1‖ ≤ 1 / 4 := by
            simpa [Metric.mem_closedBall, dist_eq_norm] using hx
          have h2 := (PiLp.norm_apply_le (x - center 1) a).trans h1
          fin_cases a <;>
          · simp only [PiLp.sub_apply, center, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
              Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Real.norm_eq_abs,
              one_ne_zero, ↓reduceIte] at h2 ⊢
            rcases abs_le.mp h2 with ⟨hlo, hhi⟩
            exact ⟨by linarith, by linarith⟩
        rw [periodicTorusLift_periodicTorusMk hx_box]
        have hx0 : 1 / 2 ≤ ‖x‖ := by
          have h1 : ‖x - center 1‖ ≤ 1 / 4 := by
            simpa [Metric.mem_closedBall, dist_eq_norm] using hx
          have h2 := (PiLp.norm_apply_le (x - center 1) 0).trans h1
          simp only [PiLp.sub_apply, center, Matrix.cons_val_zero, Real.norm_eq_abs,
            one_ne_zero, ↓reduceIte] at h2
          have hx0_lo : 1 / 2 ≤ x 0 := by linarith [(abs_le.mp h2).1]
          exact hx0_lo.trans ((le_abs_self (x 0)).trans (by
            simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x 0))
        exact ENNReal.ofReal_le_ofReal hx0
      have hint_eq : ∫⁻ ω, c (V 0 ω) ∂P = ∫⁻ p, c (periodicTorusLift 4 p) ∂μ := by
        rw [← hcoord_map 0]
        exact (lintegral_map (hc.comp hlift_meas)
          ((measurable_pi_apply 0).comp measurable_snd)).symm
      rw [hint_eq]
      calc (0 : ℝ≥0∞) < ENNReal.ofReal (1 / 2 : ℝ) * μ S₁ :=
            ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by norm_num)).ne' hS₁_pos.ne'
        _ = ∫⁻ _ in S₁, ENNReal.ofReal (1 / 2 : ℝ) ∂μ := by rw [setLIntegral_const]
        _ ≤ ∫⁻ p in S₁, c (periodicTorusLift 4 p) ∂μ := setLIntegral_mono' hS₁_meas hnorm_ge
        _ ≤ ∫⁻ p, c (periodicTorusLift 4 p) ∂μ := setLIntegral_le_lintegral _ _
    rw [meanDetectionTime_def]
    exact hc0_pos.trans_le (lintegral_mono hge_c0)
  have hpack_lhs_pos : 0 < ENNReal.ofReal (((2 - 2 / 2 : ℕ) : ℝ) * (1 / 4096 : ℝ)) *
      ((2 / 2 : ℕ) : ℝ≥0∞) *
      meanDetectionTime P (fun s ω ↦ c (V s ω)) (exitBallStep X (1 / 2)) := by
    have hc1 : (0 : ℝ≥0∞) < ENNReal.ofReal (((2 - 2 / 2 : ℕ) : ℝ) * (1 / 4096 : ℝ)) :=
      ENNReal.ofReal_pos.mpr (by norm_num)
    have hc2 : (0 : ℝ≥0∞) < ((2 / 2 : ℕ) : ℝ≥0∞) := by norm_num
    exact ENNReal.mul_pos (ENNReal.mul_pos hc1.ne' hc2.ne').ne' hexit_pos.ne'
  have hpack_fin : meanDetectionTime P (fun s ω ↦ c (V s ω)) (detectionStep X A) < ⊤ := by
    have hX_eq : ∀ m ω, X m ω = ω.1 + ∑ s ∈ Finset.range m, ω.2 s := fun m ω ↦ by
      dsimp only [X, x₀, V]
      rw [additivePath_def, zero_add]
      have hmk_sum : ∀ n, periodicTorusMk 4 (∑ s ∈ Finset.range n, periodicTorusLift 4 (ω.2 s)) =
          ∑ s ∈ Finset.range n, ω.2 s := fun n ↦ by
        induction n with
        | zero => simp [periodicTorusMk_zero]
        | succ n ih =>
          rw [Finset.sum_range_succ, periodicTorusMk_add, ih,
            periodicTorusMk_periodicTorusLift, Finset.sum_range_succ]
      rw [hmk_sum m]
    have hX_meas : ∀ m, Measurable (X m) := fun m ↦ by
      have : X m = fun ω ↦ ω.1 + ∑ s ∈ Finset.range m, ω.2 s := funext (hX_eq m)
      rw [this]
      exact measurable_fst.add
        (Finset.measurable_sum _ fun s _ ↦ (measurable_pi_apply s).comp measurable_snd)
    have hc_le : ∀ s ω, c (V s ω) ≤ ENNReal.ofReal 4 := fun s ω ↦ by
      refine ENNReal.ofReal_le_ofReal ?_
      have hsq : ‖V s ω‖ ^ 2 ≤ 4 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        have hsum : ∑ a : Fin 3, ‖(V s ω) a‖ ^ 2 ≤ ∑ _ : Fin 3, (2 : ℝ) ^ 2 :=
          Finset.sum_le_sum fun a _ ↦ by
            have hmem := periodicTorusLift_mem_Ioc (L := 4) (ω.2 s) a
            rw [Real.norm_eq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _)
              (abs_le.mpr ⟨by linarith [hmem.1], by linarith [hmem.2]⟩) 2
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_ofNat] at hsum
        linarith
      nlinarith [norm_nonneg (V s ω)]
    have htail_le : ∀ k : ℕ, P {ω | (k : WithTop ℕ) < detectionStep X A ω} ≤ (μ Aᶜ) ^ k :=
      fun k ↦ by
        let E : Set (PeriodicTorus (Fin 3) 4 × (ℕ → PeriodicTorus (Fin 3) 4)) :=
          {ω | ∀ j < k, ω.1 + ∑ s ∈ Finset.range (j + 1), ω.2 s ∉ A}
        have hsub : {ω | (k : WithTop ℕ) < detectionStep X A ω} ⊆ E := fun ω hω j hj ↦ by
          have hlt : ((j + 1 : ℕ) : WithTop ℕ) ≤ (k : WithTop ℕ) := by exact_mod_cast hj
          have hmem := notMem_of_lt_detectionStep (lt_of_le_of_lt hlt hω)
          rwa [hX_eq (j + 1) ω] at hmem
        have hE_meas : MeasurableSet E := by
          have heq : E = ⋂ j ∈ Finset.range k,
              (fun ω : PeriodicTorus (Fin 3) 4 × (ℕ → PeriodicTorus (Fin 3) 4) ↦
                ω.1 + ∑ s ∈ Finset.range (j + 1), ω.2 s) ⁻¹' Aᶜ := by
            ext ω; simp [E]
          rw [heq]
          exact Finset.measurableSet_biInter _ fun j _ ↦ hA_meas.compl.preimage <|
            measurable_fst.add
              (Finset.measurable_sum _ fun s _ ↦ (measurable_pi_apply s).comp measurable_snd)
        refine (measure_mono hsub).trans_eq ?_
        rw [Measure.prod_apply hE_meas]
        have hslice : ∀ x, q (Prod.mk x ⁻¹' E) = (μ Aᶜ) ^ k := fun x ↦
          infinitePi_avoid_pow hA_meas x k
        simp_rw [hslice]; rw [lintegral_const, measure_univ, mul_one]
    have hstep_lt : meanDetectionStep P X A < ⊤ := by
      rw [meanDetectionStep_eq_tsum_measure_gt P hX_meas hA_meas]
      calc ∑' k : ℕ, P {ω | (k : WithTop ℕ) < detectionStep X A ω}
          ≤ ∑' k : ℕ, (μ Aᶜ) ^ k := tsum_le_tsum htail_le
        _ = (1 - μ Aᶜ)⁻¹ := ENNReal.tsum_geometric _
        _ < ⊤ := by
            rw [ENNReal.inv_lt_top]
            have h1 : μ A + μ Aᶜ = 1 := by
              rw [measure_add_measure_compl hA_meas, measure_univ]
            have hsub_eq : 1 - μ Aᶜ = μ A := by
              rw [← h1, ENNReal.add_sub_cancel_right (measure_ne_top _ _)]
            rw [hsub_eq]
            exact (ENNReal.ofReal_pos.mpr (by norm_num)).trans_le hA_prob
    calc meanDetectionTime P (fun s ω ↦ c (V s ω)) (detectionStep X A)
        ≤ ENNReal.ofReal 4 * ∫⁻ ω, ENat.toENNReal (detectionStep X A ω) ∂P :=
          meanDetectionTime_le_mul_lintegral_toENNReal_of_pos P
            (measurable_detectionStep hX_meas hA_meas)
            (ENNReal.ofReal_pos.mpr (by norm_num)) hc_le
      _ = ENNReal.ofReal 4 * meanDetectionStep P X A := by rw [meanDetectionStep_def]
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hstep_lt
  exact ⟨hepoch,
    ⟨hA₁_ne, hA₁_meas, hV₁_pos, hfl₁_pos, Y₁, hY₁_meas, hY₁_indep, hY₁_move, hvol_lb, hvol_fin⟩,
    ⟨hx₀, hV_meas, hV_law, hV_indep, hx₀V, hc, hU_meas, hC_meas, hCU, hC_prob, hsep, hshift,
      hpack_lhs_pos, hpack_lb, hpack_fin⟩⟩

end Witnesses
end ProbabilityTheory

