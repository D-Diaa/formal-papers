module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Basic
public import TauCeti.MeasureTheory.Function.SchwarzRearrangement

import PaperLib.MeasureTheory.Function.RieszRearrangement
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.MeasureTheory.Measure.AtomlessStandardBorel.Transport

/-!
# Newtonian Potential Symmetrization and Weighted $L^p$ Rearrangement Bounds

Unconditional proofs under standard Lean axioms of Schwarz symmetrization inequalities for
Newtonian potentials on finite-dimensional real inner product spaces and Euclidean spaces
$\mathbb{R}^n$ ($n \ge 3$):

1. **Power commutation and radial self-rearrangement**:
   `schwarzRearrangement_rpow`, `schwarzRearrangement_eq_of_radial_antitone_ennreal`,
   `schwarzRearrangement_norm_rpow_neg_ae`, and `schwarzRearrangement_newtonianKernel_ae`.
2. **Bathtub principle and ball-integral concentration**:
   `lintegral_ball_schwarzRearrangement_eq_iSup`,
   `exists_measurableSet_lintegral_eq_ball_schwarzRearrangement`, and
   `lintegral_ball_schwarzRearrangement_newtonianPotential_le` via the $n$-dimensional Riesz
   rearrangement inequality.
3. **Hardy–Littlewood–Pólya majorization and weighted $L^p$ potential symmetrization**:
   `lintegral_mul_le_of_radial_antitone_of_ball_le` and
   `lintegral_norm_rpow_neg_mul_newtonianPotential_rpow_le`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TauCeti Topology
open scoped ENNReal

namespace PaperLib.MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ### Helper lemmas on balls, layer-cake representation, and atomless volume -/

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma exists_norm_eq [Nontrivial E] {r : ℝ} (hr : 0 ≤ r) : ∃ x : E, ‖x‖ = r := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  refine ⟨(r / ‖v‖) • v, ?_⟩
  rw [norm_smul, Real.norm_of_nonneg (div_nonneg hr hvn.le), div_mul_cancel₀ _ hvn.ne']

private lemma volume_singleton_zero [Nontrivial E] :
    (volume : Measure E) ({0} : Set E) = 0 := by
  simp

private lemma volume_ball_strictMono [Nontrivial E] {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (h : r₁ < r₂) :
    (volume : Measure E) (Metric.ball (0 : E) r₁) <
      (volume : Measure E) (Metric.ball (0 : E) r₂) := by
  let U : Set E := Metric.ball (0 : E) r₂ \ Metric.closedBall (0 : E) r₁
  have hU_open : IsOpen U := Metric.isOpen_ball.sdiff Metric.isClosed_closedBall
  have hU_ne : U.Nonempty := by
    obtain ⟨x, hx⟩ := exists_norm_eq (E := E) (r := (r₁ + r₂) / 2) (by linarith)
    refine ⟨x, ?_, ?_⟩
    · simp only [Metric.mem_ball, dist_zero_right, hx]; linarith
    · simp only [Metric.mem_closedBall, dist_zero_right, hx, not_le]; linarith
  have hU_pos : 0 < (volume : Measure E) U := hU_open.measure_pos volume hU_ne
  have hdisj : Disjoint (Metric.closedBall (0 : E) r₁) U := disjoint_sdiff_self_right
  have hsub : Metric.closedBall (0 : E) r₁ ∪ U ⊆ Metric.ball (0 : E) r₂ := by
    refine Set.union_subset ?_ Set.sdiff_subset
    exact Metric.closedBall_subset_ball h
  have hcb_eq : (volume : Measure E) (Metric.closedBall (0 : E) r₁) =
      (volume : Measure E) (Metric.ball (0 : E) r₁) :=
    Measure.addHaar_closedBall_eq_addHaar_ball volume (0 : E) r₁
  calc (volume : Measure E) (Metric.ball (0 : E) r₁)
      < (volume : Measure E) (Metric.ball (0 : E) r₁) + (volume : Measure E) U :=
        ENNReal.lt_add_right measure_ball_lt_top.ne hU_pos.ne'
    _ = (volume : Measure E) (Metric.closedBall (0 : E) r₁) + (volume : Measure E) U := by
        rw [hcb_eq]
    _ = (volume : Measure E) (Metric.closedBall (0 : E) r₁ ∪ U) := by
        rw [measure_union hdisj hU_open.measurableSet]
    _ ≤ (volume : Measure E) (Metric.ball (0 : E) r₂) := measure_mono hsub

private lemma exists_subset_volume_eq [Nontrivial E] {s : Set E} (hs : MeasurableSet s)
    {t : ℝ≥0∞} (ht : t ≤ (volume : Measure E) s) :
    ∃ B, MeasurableSet B ∧ B ⊆ s ∧ (volume : Measure E) B = t := by
  have : NullSingletonClass (volume : Measure E) := ⟨fun x ↦ by simp⟩
  by_cases hs_top : (volume : Measure E) s = ∞
  · rcases eq_or_lt_of_le (le_top : t ≤ ∞) with rfl | ht_lt
    · exact ⟨s, hs, Subset.rfl, hs_top⟩
    · have hmono : Monotone fun k : ℕ ↦ s ∩ Metric.ball (0 : E) (k : ℝ) := fun m n hmn ↦
        Set.inter_subset_inter_right s (Metric.ball_subset_ball (Nat.cast_le.2 hmn))
      have hunion : (⋃ k : ℕ, s ∩ Metric.ball (0 : E) (k : ℝ)) = s := by
        ext x
        simp only [Set.mem_iUnion, Set.mem_inter_iff, Metric.mem_ball, dist_zero_right]
        refine ⟨fun ⟨_, hx, _⟩ ↦ hx, fun hx ↦ ?_⟩
        obtain ⟨k, hk⟩ := exists_nat_gt ‖x‖
        exact ⟨k, hx, hk⟩
      have hsup : (⨆ k : ℕ, (volume : Measure E) (s ∩ Metric.ball (0 : E) (k : ℝ))) = ∞ := by
        rw [← hmono.measure_iUnion, hunion, hs_top]
      have hlt : t < ⨆ k : ℕ, (volume : Measure E) (s ∩ Metric.ball (0 : E) (k : ℝ)) := by
        rw [hsup]; exact ht_lt
      obtain ⟨k, hk⟩ := lt_iSup_iff.1 hlt
      have hfin : (volume : Measure E) (s ∩ Metric.ball (0 : E) (k : ℝ)) ≠ ∞ :=
        ((measure_mono Set.inter_subset_right).trans_lt measure_ball_lt_top).ne
      obtain ⟨B, hBsub, hBm, hBvol⟩ :=
        Measure.exists_subset_measure_eq_of_nullSingleton (volume : Measure E)
          (hs.inter measurableSet_ball) hfin hk.le
      exact ⟨B, hBm, hBsub.trans Set.inter_subset_left, hBvol⟩
  · obtain ⟨B, hBsub, hBm, hBvol⟩ :=
      Measure.exists_subset_measure_eq_of_nullSingleton (volume : Measure E) hs hs_top ht
    exact ⟨B, hBm, hBsub, hBvol⟩

private lemma volume_univ_eq_top [Nontrivial E] : (volume : Measure E) Set.univ = ⊤ := by
  rw [eq_top_iff]
  have hpos : 0 < (volume : Measure E) (Metric.ball (0 : E) 1) :=
    Metric.measure_ball_pos volume 0 one_pos
  have hd : Module.finrank ℝ E ≠ 0 := Module.finrank_pos.ne'
  have hsup : ⨆ k : ℕ, ENNReal.ofReal ((k : ℝ) ^ Module.finrank ℝ E) = ⊤ := by
    rw [eq_top_iff, ← ENNReal.iSup_natCast]
    refine iSup_mono fun k ↦ ?_
    rw [← ENNReal.ofReal_natCast]
    refine ENNReal.ofReal_le_ofReal ?_
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · exact le_self_pow₀ (by exact_mod_cast hk) hd
  calc (⊤ : ℝ≥0∞) = (⨆ k : ℕ, ENNReal.ofReal ((k : ℝ) ^ Module.finrank ℝ E)) *
        (volume : Measure E) (Metric.ball (0 : E) 1) := by
        rw [hsup, ENNReal.top_mul hpos.ne']
    _ = ⨆ k : ℕ, ENNReal.ofReal ((k : ℝ) ^ Module.finrank ℝ E) *
        (volume : Measure E) (Metric.ball (0 : E) 1) := ENNReal.iSup_mul _ _
    _ = ⨆ k : ℕ, (volume : Measure E) (Metric.ball (0 : E) (k : ℝ)) :=
        iSup_congr fun k ↦ (Measure.addHaar_ball volume (0 : E) (Nat.cast_nonneg k)).symm
    _ ≤ (volume : Measure E) Set.univ := iSup_le fun _ ↦ measure_mono (Set.subset_univ _)

private lemma ennreal_eq_lintegral_indicator (a : ℝ≥0∞) :
    a = ∫⁻ t : ℝ in Set.Ioi 0, if ENNReal.ofReal t < a then (1 : ℝ≥0∞) else 0 := by
  by_cases ha0 : a = 0
  · simp [ha0]
  by_cases haT : a = ⊤
  · subst haT
    simp
  have hpos : 0 < a.toReal := ENNReal.toReal_pos ha0 haT
  have hset : {t : ℝ | ENNReal.ofReal t < a} ∩ Set.Ioi 0 = Set.Ioo 0 a.toReal := by
    ext t
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ioi, Set.mem_Ioo]
    constructor
    · rintro ⟨ht, ht0⟩
      exact ⟨ht0, (ENNReal.ofReal_lt_iff_lt_toReal ht0.le haT).mp ht⟩
    · rintro ⟨ht0, hta⟩
      exact ⟨(ENNReal.ofReal_lt_iff_lt_toReal ht0.le haT).mpr hta, ht0⟩
  have hmeas : MeasurableSet {t : ℝ | ENNReal.ofReal t < a} :=
    measurableSet_lt ENNReal.measurable_ofReal measurable_const
  calc a = ENNReal.ofReal a.toReal := (ENNReal.ofReal_toReal haT).symm
    _ = ENNReal.ofReal (a.toReal - 0) := by rw [sub_zero]
    _ = volume (Set.Ioo (0 : ℝ) a.toReal) := by rw [Real.volume_Ioo]
    _ = volume ({t : ℝ | ENNReal.ofReal t < a} ∩ Set.Ioi 0) := by rw [hset]
    _ = (volume.restrict (Set.Ioi (0 : ℝ))) {t : ℝ | ENNReal.ofReal t < a} := by
        rw [Measure.restrict_apply hmeas]
    _ = ∫⁻ t : ℝ in Set.Ioi 0, ({s : ℝ | ENNReal.ofReal s < a}).indicator 1 t := by
        rw [lintegral_indicator_one hmeas]
    _ = ∫⁻ t : ℝ in Set.Ioi 0, if ENNReal.ofReal t < a then (1 : ℝ≥0∞) else 0 := by
        refine lintegral_congr fun t ↦ ?_
        by_cases ht : ENNReal.ofReal t < a <;> simp [ht]

private lemma lintegral_mul_eq_layerCake {Φ F : E → ℝ≥0∞}
    (hΦ : Measurable Φ) (hF : Measurable F) :
    ∫⁻ x : E, Φ x * F x =
      ∫⁻ t : ℝ in Set.Ioi 0, ∫⁻ x in {y : E | ENNReal.ofReal t < Φ y}, F x := by
  let S : Set (ℝ × E) := {p : ℝ × E | ENNReal.ofReal p.1 < Φ p.2}
  have hS : MeasurableSet S :=
    measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_fst) (hΦ.comp measurable_snd)
  have hmeas : Measurable (fun p : ℝ × E ↦
      (if ENNReal.ofReal p.1 < Φ p.2 then (1 : ℝ≥0∞) else 0) * F p.2) := by
    refine Measurable.mul ?_ (hF.comp measurable_snd)
    exact Measurable.ite hS measurable_const measurable_const
  calc ∫⁻ x : E, Φ x * F x
      = ∫⁻ x : E, (∫⁻ t : ℝ in Set.Ioi 0,
          if ENNReal.ofReal t < Φ x then (1 : ℝ≥0∞) else 0) * F x := by
        refine lintegral_congr fun x ↦ ?_
        rw [← ennreal_eq_lintegral_indicator (Φ x)]
    _ = ∫⁻ x : E, ∫⁻ t : ℝ in Set.Ioi 0,
          (if ENNReal.ofReal t < Φ x then (1 : ℝ≥0∞) else 0) * F x := by
        refine lintegral_congr fun x ↦ ?_
        rw [lintegral_mul_const _ ?_]
        exact Measurable.ite (measurableSet_lt ENNReal.measurable_ofReal measurable_const)
          measurable_const measurable_const
    _ = ∫⁻ t : ℝ in Set.Ioi 0, ∫⁻ x : E,
          (if ENNReal.ofReal t < Φ x then (1 : ℝ≥0∞) else 0) * F x := by
        exact (lintegral_lintegral_swap hmeas.aemeasurable).symm
    _ = ∫⁻ t : ℝ in Set.Ioi 0, ∫⁻ x in {y : E | ENNReal.ofReal t < Φ y}, F x := by
        refine lintegral_congr fun t ↦ ?_
        have hSt : MeasurableSet {y : E | ENNReal.ofReal t < Φ y} :=
          measurableSet_lt measurable_const hΦ
        rw [← lintegral_indicator hSt]
        refine lintegral_congr fun x ↦ ?_
        by_cases hx : ENNReal.ofReal t < Φ x <;> simp [hx]

private lemma lintegral_eq_layerCake_ennreal {f : E → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x : E, f x = ∫⁻ t : ℝ in Set.Ioi 0, volume {y : E | ENNReal.ofReal t < f y} := by
  have h := lintegral_mul_eq_layerCake (E := E) hf (measurable_const (a := (1 : ℝ≥0∞)))
  simpa only [mul_one, setLIntegral_one] using h

private lemma schwarzRearrangement_indicator_eq_ball [Nontrivial E] {A : Set E} {r : ℝ}
    (hA : (volume : Measure E) A = volume (Metric.ball (0 : E) r)) :
    TauCeti.schwarzRearrangement (volume : Measure E) (A.indicator 1) =
      (Metric.ball (0 : E) r).indicator 1 := by
  have hind := TauCeti.schwarzRearrangement_indicator (volume : Measure E) A 1
  change TauCeti.schwarzRearrangement (volume : Measure E) (A.indicator fun _ ↦ 1) =
    (Metric.ball (0 : E) r).indicator fun _ ↦ 1
  rw [hind, hA]
  congr 1
  ext x
  simp only [Set.mem_ofPred_eq, Metric.mem_ball, dist_zero_right]
  constructor
  · intro hlt
    by_contra hle
    push Not at hle
    have hsub : Metric.ball (0 : E) r ⊆ Metric.ball (0 : E) ‖x‖ := Metric.ball_subset_ball hle
    exact hlt.not_ge (measure_mono hsub)
  · intro hlt
    exact volume_ball_strictMono (norm_nonneg x) hlt

private lemma measurable_newtonianKernel (n : ℕ) :
    Measurable (TauCeti.newtonianKernel n) := by
  have hfun : TauCeti.newtonianKernel n = fun x ↦
      ((n : ℝ) * ((n : ℝ) - 2) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1))⁻¹ *
        ‖x‖ ^ (2 - (n : ℝ)) :=
    funext (TauCeti.newtonianKernel_def n)
  rw [hfun]
  exact measurable_const.mul (measurable_norm.pow_const _)

/-! ### Part 1: Schwarz Rearrangement Identities -/

/-- Schwarz rearrangement commutes with positive real powers on `ℝ≥0∞`. -/
theorem schwarzRearrangement_rpow (f : E → ℝ≥0∞) {p : ℝ} (hp : 0 < p) (x : E) :
    TauCeti.schwarzRearrangement (volume : Measure E) (fun y ↦ f y ^ p) x =
      (TauCeti.schwarzRearrangement (volume : Measure E) f x) ^ p := by
  refine eq_of_forall_lt_iff fun t ↦ ?_
  have hiff : ∀ a : ℝ≥0∞, t < a ^ p ↔ t ^ p⁻¹ < a := by
    intro a
    constructor
    · intro h
      have h1 := ENNReal.rpow_lt_rpow h (inv_pos.mpr hp)
      rwa [ENNReal.rpow_rpow_inv hp.ne'] at h1
    · intro h
      have h1 := ENNReal.rpow_lt_rpow h hp
      rwa [ENNReal.rpow_inv_rpow hp.ne'] at h1
  rw [hiff, TauCeti.lt_schwarzRearrangement_iff, TauCeti.lt_schwarzRearrangement_iff]
  have hset : {y : E | t < f y ^ p} = {y : E | t ^ p⁻¹ < f y} := by
    ext y; exact hiff (f y)
  rw [hset]

/-- Any radially nonincreasing `ℝ≥0∞`-valued function on `E \ {0}` that is continuous away from
the origin is almost everywhere equal to its own Schwarz rearrangement. -/
theorem schwarzRearrangement_eq_of_radial_antitone_ennreal [Nontrivial E] {F : E → ℝ≥0∞}
    (hF_anti : ∀ x y : E, 0 < ‖x‖ → ‖x‖ ≤ ‖y‖ → F y ≤ F x)
    (hF_cont : ∀ x : E, x ≠ 0 → ContinuousAt F x) :
    TauCeti.schwarzRearrangement (volume : Measure E) F =ᵐ[volume] F := by
  have hne0 : ∀ᵐ x ∂(volume : Measure E), x ≠ 0 := by
    rw [ae_iff]
    simp
  filter_upwards [hne0] with x hx
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  refine eq_of_forall_lt_iff fun t ↦ ?_
  rw [TauCeti.lt_schwarzRearrangement_iff]
  constructor
  · intro hlt
    have hnot_sub : ¬ ({y : E | t < F y} ⊆ Metric.closedBall (0 : E) ‖x‖) := by
      intro hsub
      have hcb : (volume : Measure E) (Metric.closedBall (0 : E) ‖x‖) =
          volume (Metric.ball (0 : E) ‖x‖) :=
        Measure.addHaar_closedBall_eq_addHaar_ball volume (0 : E) ‖x‖
      exact hlt.not_ge ((measure_mono hsub).trans hcb.le)
    rw [Set.not_subset] at hnot_sub
    obtain ⟨y, hyF, hyB⟩ := hnot_sub
    simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hyB
    exact lt_of_lt_of_le hyF (hF_anti x y hx_pos hyB.le)
  · intro ht
    have hnhds : {y : E | t < F y} ∈ 𝓝 x :=
      (hF_cont x hx).preimage_mem_nhds (isOpen_Ioi.mem_nhds ht)
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp hnhds
    let U : Set E := Metric.ball x δ \ Metric.closedBall (0 : E) ‖x‖
    have hU_open : IsOpen U := Metric.isOpen_ball.sdiff Metric.isClosed_closedBall
    have hU_ne : U.Nonempty := by
      refine ⟨(1 + δ / (2 * ‖x‖)) • x, ?_, ?_⟩
      · simp only [Metric.mem_ball, dist_eq_norm]
        have hsub_eq : (1 + δ / (2 * ‖x‖)) • x - x = (δ / (2 * ‖x‖)) • x := by
          rw [add_smul, one_smul, add_sub_cancel_left]
        rw [hsub_eq, norm_smul, Real.norm_of_nonneg (by positivity)]
        have hmul : δ / (2 * ‖x‖) * ‖x‖ = δ / 2 := by field_simp
        linarith
      · simp only [Metric.mem_closedBall, dist_zero_right, not_le, norm_smul]
        rw [Real.norm_of_nonneg (by positivity)]
        have hmul : (1 + δ / (2 * ‖x‖)) * ‖x‖ = ‖x‖ + δ / 2 := by field_simp
        linarith
    have hU_pos : 0 < (volume : Measure E) U := hU_open.measure_pos volume hU_ne
    have hB_sub : Metric.ball (0 : E) ‖x‖ \ {0} ⊆ {y : E | t < F y} := by
      rintro y ⟨hyB, hy0⟩
      simp only [Metric.mem_ball, dist_zero_right] at hyB
      have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
      exact lt_of_lt_of_le ht (hF_anti y x hy_pos hyB.le)
    have hU_sub : U ⊆ {y : E | t < F y} := Set.sdiff_subset.trans hδ_sub
    have hdisj : Disjoint (Metric.ball (0 : E) ‖x‖ \ {0}) U := by
      refine Set.disjoint_left.mpr fun y hy1 hy2 ↦ hy2.2 ?_
      exact Metric.ball_subset_closedBall hy1.1
    have hB_diff : (volume : Measure E) (Metric.ball (0 : E) ‖x‖ \ {0}) =
        volume (Metric.ball (0 : E) ‖x‖) :=
      measure_sdiff_null volume_singleton_zero
    calc (volume : Measure E) (Metric.ball (0 : E) ‖x‖)
        < volume (Metric.ball (0 : E) ‖x‖) + volume U :=
          ENNReal.lt_add_right measure_ball_lt_top.ne hU_pos.ne'
      _ = volume (Metric.ball (0 : E) ‖x‖ \ {0}) + volume U := by rw [hB_diff]
      _ = volume ((Metric.ball (0 : E) ‖x‖ \ {0}) ∪ U) := by
          rw [measure_union hdisj hU_open.measurableSet]
      _ ≤ volume {y : E | t < F y} := measure_mono (Set.union_subset hB_sub hU_sub)

/-- For `b > 0`, the radial power weight `x ↦ ‖x‖ ^ (-b)` equals its own Schwarz rearrangement
almost everywhere. -/
theorem schwarzRearrangement_norm_rpow_neg_ae [Nontrivial E] {b : ℝ} (hb : 0 < b) :
    TauCeti.schwarzRearrangement (volume : Measure E)
      (fun x : E ↦ ENNReal.ofReal (‖x‖ ^ (-b))) =ᵐ[volume]
      fun x : E ↦ ENNReal.ofReal (‖x‖ ^ (-b)) := by
  refine schwarzRearrangement_eq_of_radial_antitone_ennreal ?_ ?_
  · intro x y hx hxy
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos hx hxy (by linarith))
  · intro x hx
    exact ENNReal.continuous_ofReal.continuousAt.comp
      ((Real.continuousAt_rpow_const ‖x‖ (-b)
        (Or.inl (norm_ne_zero_iff.mpr hx))).comp continuous_norm.continuousAt)

/-- In dimension `n ≥ 3`, the Newtonian kernel equals its own Schwarz rearrangement almost
everywhere. -/
theorem schwarzRearrangement_newtonianKernel_ae {n : ℕ} (hn : 3 ≤ n) :
    TauCeti.schwarzRearrangement (volume : Measure (EuclideanSpace ℝ (Fin n)))
      (fun x ↦ ENNReal.ofReal (TauCeti.newtonianKernel n x)) =ᵐ[volume]
      fun x ↦ ENNReal.ofReal (TauCeti.newtonianKernel n x) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  refine schwarzRearrangement_eq_of_radial_antitone_ennreal ?_ ?_
  · intro x y hx hxy
    apply ENNReal.ofReal_le_ofReal
    rcases eq_or_lt_of_le hxy with heq | hlt
    · simp only [TauCeti.newtonianKernel_def, heq, le_refl]
    · exact (TauCeti.newtonianKernel_lt_newtonianKernel_of_norm_lt n (by omega)
        (norm_pos_iff.mp hx) hlt).le
  · intro x hx
    exact ENNReal.continuous_ofReal.continuousAt.comp
      (TauCeti.contDiffAt_newtonianKernel n hx).continuousAt

/-! ### Part 2: Bathtub Principle & Riesz Mass Concentration -/

private lemma volume_ball_le_setOf_lt_of_lt_biInf [Nontrivial E] {g : E → ℝ≥0∞}
    {r : ℝ} (hr : 0 < r) {s : ℝ≥0∞}
    (hs : s < ⨅ x ∈ Metric.ball (0 : E) r, TauCeti.schwarzRearrangement (volume : Measure E) g x) :
    (volume : Measure E) (Metric.ball (0 : E) r) ≤ volume {y : E | s < g y} := by
  have hrad : ∀ k : ℕ,
      (volume : Measure E) (Metric.ball (0 : E) (r * (1 - 1 / ((k : ℝ) + 2)))) ≤
        volume {y : E | s < g y} := by
    intro k
    have hk_pos : 0 < r * (1 - 1 / ((k : ℝ) + 2)) := by
      apply mul_pos hr
      rw [sub_pos, div_lt_one (by positivity)]
      linarith
    have hk_lt : r * (1 - 1 / ((k : ℝ) + 2)) < r := by
      have : 1 - 1 / ((k : ℝ) + 2) < 1 := by
        rw [sub_lt_self_iff]; positivity
      nlinarith
    obtain ⟨x, hx⟩ := exists_norm_eq (E := E) hk_pos.le
    have hxB : x ∈ Metric.ball (0 : E) r := by
      simp only [Metric.mem_ball, dist_zero_right, hx]; exact hk_lt
    have hsx : s < TauCeti.schwarzRearrangement (volume : Measure E) g x :=
      lt_of_lt_of_le hs (biInf_le _ hxB)
    rw [TauCeti.lt_schwarzRearrangement_iff, hx] at hsx
    exact hsx.le
  have hunion : Metric.ball (0 : E) r =
      ⋃ k : ℕ, Metric.ball (0 : E) (r * (1 - 1 / ((k : ℝ) + 2))) := by
    ext x
    simp only [Metric.mem_ball, dist_zero_right, Set.mem_iUnion]
    constructor
    · intro hx
      have hpos : 0 < r - ‖x‖ := sub_pos.mpr hx
      obtain ⟨k, hk⟩ := exists_nat_gt (r / (r - ‖x‖))
      refine ⟨k, ?_⟩
      have hk2 : r / (r - ‖x‖) < (k : ℝ) + 2 := by linarith
      have hdiv : r / ((k : ℝ) + 2) < r - ‖x‖ := (div_lt_iff₀ (by positivity)).mpr <| by
        have := (div_lt_iff₀ hpos).mp hk2
        linarith
      have hmul : r * (1 - 1 / ((k : ℝ) + 2)) = r - r / ((k : ℝ) + 2) := by ring
      linarith
    · rintro ⟨k, hx⟩
      have : 1 - 1 / ((k : ℝ) + 2) < 1 := by rw [sub_lt_self_iff]; positivity
      nlinarith
  have hmono : Monotone (fun k : ℕ ↦ Metric.ball (0 : E) (r * (1 - 1 / ((k : ℝ) + 2)))) := by
    intro a b hab
    refine Metric.ball_subset_ball (mul_le_mul_of_nonneg_left ?_ hr.le)
    refine sub_le_sub_left ?_ 1
    exact one_div_le_one_div_of_le (by positivity) (by gcongr)
  rw [hunion, hmono.measure_iUnion]
  exact iSup_le hrad

private lemma exists_set_lintegral_top_of_forall_ge [Nontrivial E] {g : E → ℝ≥0∞}
    (hg : Measurable g) {V : ℝ≥0∞} (hV_pos : 0 < V) (hV_lt : V < ⊤)
    (hlarge : ∀ n : ℕ, V ≤ (volume : Measure E) {y : E | (n : ℝ≥0∞) < g y}) :
    ∃ A : Set E, MeasurableSet A ∧ (volume : Measure E) A = V ∧ ∫⁻ x in A, g x = ⊤ := by
  have step : ∀ (k : ℕ) (S : Set E), MeasurableSet S →
      (volume : Measure E) S ≤ V * (1 - (2⁻¹ : ℝ≥0∞) ^ k) →
      ∃ B : Set E, MeasurableSet B ∧ Disjoint B S ∧
        (∀ x ∈ B, ((2 ^ (k + 1) : ℕ) : ℝ≥0∞) < g x) ∧
        (volume : Measure E) B = V * (2⁻¹ : ℝ≥0∞) ^ (k + 1) := by
    intro k S hS hSV
    let E_k : Set E := {y : E | ((2 ^ (k + 1) : ℕ) : ℝ≥0∞) < g y} \ S
    have hEk_meas : MeasurableSet E_k :=
      (measurableSet_lt measurable_const hg).diff hS
    have hhalf_le : (2⁻¹ : ℝ≥0∞) ≤ 1 := ENNReal.inv_le_one.mpr one_le_two
    have hpow_le_one : (2⁻¹ : ℝ≥0∞) ^ k ≤ 1 := pow_le_one₀ zero_le hhalf_le
    have hsum : V * (1 - (2⁻¹ : ℝ≥0∞) ^ k) + V * (2⁻¹ : ℝ≥0∞) ^ k = V := by
      rw [← mul_add, tsub_add_cancel_of_le hpow_le_one, mul_one]
    have hV_le : V ≤ volume E_k + volume S := by
      calc V ≤ volume {y : E | ((2 ^ (k + 1) : ℕ) : ℝ≥0∞) < g y} := hlarge (2 ^ (k + 1))
        _ ≤ volume (E_k ∪ S) := measure_mono (Set.subset_sdiff_union _ _)
        _ ≤ volume E_k + volume S := measure_union_le _ _
    have hS_ne : volume S ≠ ⊤ :=
      ((hSV.trans (mul_le_of_le_one_right zero_le tsub_le_self)).trans_lt hV_lt).ne
    have hEk_ge : V * (2⁻¹ : ℝ≥0∞) ^ k ≤ volume E_k := by
      have h1 : volume S + V * (2⁻¹ : ℝ≥0∞) ^ k ≤ volume E_k + volume S := by
        calc volume S + V * (2⁻¹ : ℝ≥0∞) ^ k
            ≤ V * (1 - (2⁻¹ : ℝ≥0∞) ^ k) + V * (2⁻¹ : ℝ≥0∞) ^ k := add_le_add_left hSV _
          _ = V := hsum
          _ ≤ volume E_k + volume S := hV_le
      rw [add_comm (volume E_k)] at h1
      exact ENNReal.le_of_add_le_add_left hS_ne h1
    have hpow_le : (2⁻¹ : ℝ≥0∞) ^ (k + 1) ≤ (2⁻¹ : ℝ≥0∞) ^ k := by
      rw [pow_succ]
      exact mul_le_of_le_one_right zero_le hhalf_le
    have ht_le : V * (2⁻¹ : ℝ≥0∞) ^ (k + 1) ≤ volume E_k :=
      (mul_le_mul_right hpow_le V).trans hEk_ge
    obtain ⟨B, hB_meas, hB_sub, hB_vol⟩ :=
      exists_subset_volume_eq hEk_meas ht_le
    refine ⟨B, hB_meas, Set.disjoint_left.mpr fun x hxB hxS ↦ (hB_sub hxB).2 hxS,
      fun x hxB ↦ (hB_sub hxB).1, hB_vol⟩
  have hstep_sum : ∀ m : ℕ,
      (1 - (2⁻¹ : ℝ≥0∞) ^ m) + (2⁻¹ : ℝ≥0∞) ^ (m + 1) = 1 - (2⁻¹ : ℝ≥0∞) ^ (m + 1) := by
    intro m
    have h1 : (2⁻¹ : ℝ≥0∞) ^ (m + 1) + (2⁻¹ : ℝ≥0∞) ^ (m + 1) = (2⁻¹ : ℝ≥0∞) ^ m := by
      rw [← two_mul, pow_succ', ← mul_assoc]
      have h2 : (2 : ℝ≥0∞) * 2⁻¹ = 1 :=
        ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top
      rw [h2, one_mul]
    have hhalf_le : (2⁻¹ : ℝ≥0∞) ≤ 1 := ENNReal.inv_le_one.mpr one_le_two
    have hle1 : (2⁻¹ : ℝ≥0∞) ^ m ≤ 1 := pow_le_one₀ zero_le hhalf_le
    have hle2 : (2⁻¹ : ℝ≥0∞) ^ (m + 1) ≤ 1 := pow_le_one₀ zero_le hhalf_le
    have hne : (2⁻¹ : ℝ≥0∞) ^ (m + 1) ≠ ⊤ :=
      ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr two_ne_zero)
    exact (ENNReal.add_left_inj hne).mp (by
      rw [tsub_add_cancel_of_le hle2, add_assoc, h1, tsub_add_cancel_of_le hle1])
  let U : (k : ℕ) →
      { S : Set E // MeasurableSet S ∧ (volume : Measure E) S ≤ V * (1 - (2⁻¹ : ℝ≥0∞) ^ k) } :=
    Nat.rec
      ⟨∅, MeasurableSet.empty, by simp⟩
      fun k prev ↦
        let B := Classical.choose (step k prev.1 prev.2.1 prev.2.2)
        have hB := Classical.choose_spec (step k prev.1 prev.2.1 prev.2.2)
        ⟨prev.1 ∪ B, prev.2.1.union hB.1, by
          calc volume (prev.1 ∪ B) ≤ volume prev.1 + volume B := measure_union_le _ _
            _ ≤ V * (1 - (2⁻¹ : ℝ≥0∞) ^ k) + V * (2⁻¹ : ℝ≥0∞) ^ (k + 1) := by
                rw [hB.2.2.2]; exact add_le_add_left prev.2.2 _
            _ = V * (1 - (2⁻¹ : ℝ≥0∞) ^ (k + 1)) := by rw [← mul_add, hstep_sum k]⟩
  let A_seq : ℕ → Set E := fun k ↦ Classical.choose (step k (U k).1 (U k).2.1 (U k).2.2)
  have hA_spec : ∀ k, MeasurableSet (A_seq k) ∧ Disjoint (A_seq k) (U k).1 ∧
      (∀ x ∈ A_seq k, ((2 ^ (k + 1) : ℕ) : ℝ≥0∞) < g x) ∧
      (volume : Measure E) (A_seq k) = V * (2⁻¹ : ℝ≥0∞) ^ (k + 1) :=
    fun k ↦ Classical.choose_spec (step k (U k).1 (U k).2.1 (U k).2.2)
  have hU_succ : ∀ k, (U (k + 1)).1 = (U k).1 ∪ A_seq k := fun _ ↦ rfl
  have hU_mono : Monotone (fun k ↦ (U k).1) := monotone_nat_of_le_succ fun k ↦ by
    rw [hU_succ k]; exact Set.subset_union_left
  have hA_sub_U : ∀ k, A_seq k ⊆ (U (k + 1)).1 := fun k ↦ by
    rw [hU_succ k]; exact Set.subset_union_right
  have hA_meas : ∀ k, MeasurableSet (A_seq k) := fun k ↦ (hA_spec k).1
  have hA_disj : Pairwise (Function.onFun Disjoint A_seq) := by
    intro i j hij
    change Disjoint (A_seq i) (A_seq j)
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact ((hA_spec j).2.1.mono_right ((hA_sub_U i).trans (hU_mono hlt))).symm
    · exact (hA_spec i).2.1.mono_right ((hA_sub_U j).trans (hU_mono hgt))
  have hA_gt : ∀ k, ∀ x ∈ A_seq k, ((2 ^ (k + 1) : ℕ) : ℝ≥0∞) < g x := fun k ↦ (hA_spec k).2.2.1
  have hA_vol : ∀ k, (volume : Measure E) (A_seq k) = V * (2⁻¹ : ℝ≥0∞) ^ (k + 1) :=
    fun k ↦ (hA_spec k).2.2.2
  refine ⟨⋃ k, A_seq k, MeasurableSet.iUnion hA_meas, ?_, ?_⟩
  · rw [measure_iUnion hA_disj hA_meas]
    simp only [hA_vol, ENNReal.tsum_mul_left]
    have htsum : ∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ (k + 1) = 1 := by
      have hgeom : ∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ k = (1 - 2⁻¹)⁻¹ := ENNReal.tsum_geometric 2⁻¹
      have hshift : ∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ (k + 1) = 2⁻¹ * ∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ k := by
        simp_rw [pow_succ', ENNReal.tsum_mul_left]
      rw [hshift, hgeom]
      have hhalf : (1 : ℝ≥0∞) - 2⁻¹ = 2⁻¹ := by
        have h1 : (2⁻¹ : ℝ≥0∞) + 2⁻¹ = 1 := by
          rw [← two_mul]
          exact ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top
        exact ENNReal.sub_eq_of_eq_add (ENNReal.inv_ne_top.mpr two_ne_zero) h1.symm
      rw [hhalf]
      exact ENNReal.mul_inv_cancel (ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top)
        (ENNReal.inv_ne_top.mpr two_ne_zero)
    rw [htsum, mul_one]
  · rw [lintegral_iUnion hA_meas hA_disj]
    have hterm : ∀ k : ℕ, V ≤ ∫⁻ x in A_seq k, g x := by
      intro k
      calc V = V * ((2 ^ (k + 1) : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ (k + 1)) := by
            rw [← mul_pow, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_pow,
              mul_one]
        _ = ((2 ^ (k + 1) : ℕ) : ℝ≥0∞) * (V * (2⁻¹ : ℝ≥0∞) ^ (k + 1)) := by
            push_cast; ring
        _ = ((2 ^ (k + 1) : ℕ) : ℝ≥0∞) * volume (A_seq k) := by rw [hA_vol]
        _ = ∫⁻ _ in A_seq k, ((2 ^ (k + 1) : ℕ) : ℝ≥0∞) := by rw [setLIntegral_const]
        _ ≤ ∫⁻ x in A_seq k, g x := setLIntegral_mono' (hA_meas k) fun x hx ↦ (hA_gt k x hx).le
    rw [eq_top_iff]
    calc (⊤ : ℝ≥0∞) = ∑' _ : ℕ, V := (ENNReal.tsum_const_eq_top_of_ne_zero hV_pos.ne').symm
      _ ≤ ∑' k : ℕ, ∫⁻ x in A_seq k, g x := tsum_le_tsum hterm

private lemma lintegral_tsub_schwarzRearrangement {g : E → ℝ≥0∞} (hg : Measurable g)
    {t₀ : ℝ≥0∞} (ht₀ : t₀ ≠ ⊤) :
    ∫⁻ x : E, (TauCeti.schwarzRearrangement (volume : Measure E) g x - t₀) =
      ∫⁻ x : E, (g x - t₀) := by
  have hgS : Measurable (TauCeti.schwarzRearrangement (volume : Measure E) g) :=
    TauCeti.measurable_schwarzRearrangement volume g
  have h1m : Measurable (fun x : E ↦
      TauCeti.schwarzRearrangement (volume : Measure E) g x - t₀) := hgS.sub measurable_const
  have h2m : Measurable (fun x : E ↦ g x - t₀) := hg.sub measurable_const
  rw [lintegral_eq_layerCake_ennreal h1m, lintegral_eq_layerCake_ennreal h2m]
  refine lintegral_congr fun t ↦ ?_
  have hiff : ∀ a : ℝ≥0∞, ENNReal.ofReal t < a - t₀ ↔ ENNReal.ofReal t + t₀ < a := by
    intro a
    constructor
    · intro h
      have hle : t₀ ≤ a := by
        by_contra hlt
        push Not at hlt
        rw [tsub_eq_zero_of_le hlt.le] at h
        exact not_lt_zero h
      calc ENNReal.ofReal t + t₀ < (a - t₀) + t₀ := ENNReal.add_lt_add_right ht₀ h
        _ = a := tsub_add_cancel_of_le hle
    · intro h
      have hle : t₀ ≤ a := (le_add_self).trans h.le
      rw [← tsub_add_cancel_of_le hle] at h
      exact (ENNReal.add_lt_add_iff_right ht₀).mp h
  have h1 : {y : E | ENNReal.ofReal t < TauCeti.schwarzRearrangement volume g y - t₀} =
      {y : E | ENNReal.ofReal t + t₀ < TauCeti.schwarzRearrangement volume g y} := by
    ext y; exact hiff _
  have h2 : {y : E | ENNReal.ofReal t < g y - t₀} =
      {y : E | ENNReal.ofReal t + t₀ < g y} := by
    ext y; exact hiff _
  rw [h1, h2, TauCeti.addHaar_setOf_lt_schwarzRearrangement]

private lemma schwarzRearrangement_le_biInf_of_ball_lt {g : E → ℝ≥0∞} {r : ℝ}
    {x : E} (hx : r < ‖x‖) :
    TauCeti.schwarzRearrangement (volume : Measure E) g x ≤
      ⨅ y ∈ Metric.ball (0 : E) r, TauCeti.schwarzRearrangement (volume : Measure E) g y := by
  refine le_iInf₂ fun y hy ↦ ?_
  simp only [Metric.mem_ball, dist_zero_right] at hy
  exact TauCeti.schwarzRearrangement_le_of_norm_le volume g (hy.le.trans hx.le)

private lemma volume_setOf_biInf_lt_le_ball [Nontrivial E] (g : E → ℝ≥0∞) (r : ℝ) :
    (volume : Measure E)
      {x : E | (⨅ y ∈ Metric.ball (0 : E) r,
        TauCeti.schwarzRearrangement (volume : Measure E) g y) < g x} ≤
      volume (Metric.ball (0 : E) r) := by
  let gS := TauCeti.schwarzRearrangement (volume : Measure E) g
  let t₀ : ℝ≥0∞ := ⨅ y ∈ Metric.ball (0 : E) r, gS y
  rw [← TauCeti.addHaar_setOf_lt_schwarzRearrangement (μ := (volume : Measure E))]
  have hsub : {x : E | t₀ < gS x} ⊆ Metric.closedBall (0 : E) r := by
    intro x hx
    simp only [Metric.mem_closedBall, dist_zero_right]
    by_contra hlt
    push Not at hlt
    exact hx.not_ge (schwarzRearrangement_le_biInf_of_ball_lt hlt)
  have hcb : (volume : Measure E) (Metric.closedBall (0 : E) r) = volume (Metric.ball (0 : E) r) :=
    Measure.addHaar_closedBall_eq_addHaar_ball volume (0 : E) r
  exact (measure_mono hsub).trans hcb.le

private lemma setLIntegral_ball_schwarzRearrangement_eq_add_tsub [Nontrivial E]
    {g : E → ℝ≥0∞} (hg : Measurable g) {r : ℝ}
    (ht₀_top : (⨅ y ∈ Metric.ball (0 : E) r,
      TauCeti.schwarzRearrangement (volume : Measure E) g y) ≠ ⊤) :
    ∫⁻ x in Metric.ball (0 : E) r, TauCeti.schwarzRearrangement (volume : Measure E) g x =
      (⨅ y ∈ Metric.ball (0 : E) r, TauCeti.schwarzRearrangement (volume : Measure E) g y) *
        volume (Metric.ball (0 : E) r) +
      ∫⁻ x : E, (g x - ⨅ y ∈ Metric.ball (0 : E) r,
        TauCeti.schwarzRearrangement (volume : Measure E) g y) := by
  let gS := TauCeti.schwarzRearrangement (volume : Measure E) g
  let t₀ : ℝ≥0∞ := ⨅ y ∈ Metric.ball (0 : E) r, gS y
  have hB_add : ∫⁻ x in Metric.ball (0 : E) r, gS x =
      ∫⁻ x in Metric.ball (0 : E) r, (t₀ + (gS x - t₀)) :=
    setLIntegral_congr_fun Metric.isOpen_ball.measurableSet fun x hx ↦
      (add_tsub_cancel_of_le (biInf_le gS hx)).symm
  have hsub_B : ∫⁻ x in Metric.ball (0 : E) r, (gS x - t₀) = ∫⁻ x : E, (gS x - t₀) := by
    have hae : (fun x ↦ gS x - t₀) =ᵐ[volume]
        (Metric.ball (0 : E) r).indicator (fun x ↦ gS x - t₀) := by
      have hsphere : ∀ᵐ x ∂(volume : Measure E), x ∉ Metric.sphere (0 : E) r := by
        rw [ae_iff]
        simp only [not_not, Set.ofPred_mem_eq]
        exact Measure.addHaar_sphere volume 0 r
      filter_upwards [hsphere] with x hx
      by_cases hxB : x ∈ Metric.ball (0 : E) r
      · simp [hxB]
      · simp only [Set.indicator_of_notMem hxB]
        simp only [Metric.mem_ball, dist_zero_right, not_lt] at hxB
        simp only [Metric.mem_sphere, dist_zero_right] at hx
        exact tsub_eq_zero_of_le
          (schwarzRearrangement_le_biInf_of_ball_lt (lt_of_le_of_ne hxB (Ne.symm hx)))
    rw [← lintegral_indicator Metric.isOpen_ball.measurableSet, lintegral_congr_ae hae]
  rw [hB_add, lintegral_add_left measurable_const, setLIntegral_const, hsub_B,
    lintegral_tsub_schwarzRearrangement hg ht₀_top]

private lemma lintegral_ball_le_iSup_of_biInf_eq_zero [Nontrivial E] {g' : E → ℝ≥0∞}
    (hg'_meas : Measurable g') {r : ℝ}
    (hset_le : (volume : Measure E) {x : E | 0 < g' x} ≤ volume (Metric.ball (0 : E) r)) :
    ∫⁻ x : E, g' x ≤
      ⨆ (A : Set E) (_ : MeasurableSet A)
        (_ : (volume : Measure E) A = volume (Metric.ball (0 : E) r)),
        ∫⁻ x in A, g' x := by
  let V : ℝ≥0∞ := volume (Metric.ball (0 : E) r)
  have hE0_meas : MeasurableSet {x : E | g' x = 0} :=
    measurableSet_eq_fun hg'_meas measurable_const
  have hV_le : V - volume {x : E | 0 < g' x} ≤ volume {x : E | g' x = 0} := by
    have huniv : {x : E | 0 < g' x} ∪ {x : E | g' x = 0} = Set.univ := by
      ext x; simp [pos_iff_ne_zero, em']
    have hle_top : V ≤ volume {x : E | 0 < g' x} + volume {x : E | g' x = 0} := by
      calc V ≤ ⊤ := le_top
        _ = volume Set.univ := volume_univ_eq_top.symm
        _ = volume ({x : E | 0 < g' x} ∪ {x : E | g' x = 0}) := by rw [huniv]
        _ ≤ _ := measure_union_le _ _
    exact tsub_le_iff_left.mpr hle_top
  obtain ⟨S, hS_meas, hS_sub, hS_vol⟩ := exists_subset_volume_eq hE0_meas hV_le
  let A : Set E := {x : E | 0 < g' x} ∪ S
  have hpos_meas : MeasurableSet {x : E | 0 < g' x} :=
    measurableSet_lt measurable_const hg'_meas
  have hA_meas : MeasurableSet A := hpos_meas.union hS_meas
  have hdisj : Disjoint {x : E | 0 < g' x} S :=
    Set.disjoint_left.mpr fun x hx1 hx2 ↦ (ne_of_gt hx1) (hS_sub hx2)
  have hA_vol : (volume : Measure E) A = volume (Metric.ball (0 : E) r) := by
    rw [measure_union hdisj hS_meas, hS_vol, add_tsub_cancel_of_le hset_le]
  have hA_int : ∫⁻ x : E, g' x = ∫⁻ x in A, g' x := by
    rw [← lintegral_indicator hA_meas]
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : x ∈ A
    · simp only [Set.indicator_of_mem hx]
    · simp only [Set.indicator_of_notMem hx]
      have hnot : ¬ (0 < g' x) := fun h ↦ hx (Or.inl h)
      exact nonpos_iff_eq_zero.mp (not_lt.mp hnot)
  rw [hA_int]
  exact le_iSup₂_of_le A hA_meas
    (le_iSup (fun _ : (volume : Measure E) A = volume (Metric.ball (0 : E) r) ↦
      ∫⁻ x in A, g' x) hA_vol)

private lemma lintegral_ball_le_iSup_of_biInf_pos [Nontrivial E] {g' : E → ℝ≥0∞}
    (hg'_meas : Measurable g') {r : ℝ} (hr : 0 < r)
    (ht₀_zero : (⨅ x ∈ Metric.ball (0 : E) r,
      TauCeti.schwarzRearrangement (volume : Measure E) g' x) ≠ 0)
    (ht₀_top : (⨅ x ∈ Metric.ball (0 : E) r,
      TauCeti.schwarzRearrangement (volume : Measure E) g' x) ≠ ⊤) :
    (⨅ x ∈ Metric.ball (0 : E) r, TauCeti.schwarzRearrangement (volume : Measure E) g' x) *
        volume (Metric.ball (0 : E) r) +
      ∫⁻ x : E, (g' x - ⨅ x ∈ Metric.ball (0 : E) r,
        TauCeti.schwarzRearrangement (volume : Measure E) g' x) ≤
      ⨆ (A : Set E) (_ : MeasurableSet A)
        (_ : (volume : Measure E) A = volume (Metric.ball (0 : E) r)),
        ∫⁻ x in A, g' x := by
  let V : ℝ≥0∞ := volume (Metric.ball (0 : E) r)
  let t₀ : ℝ≥0∞ :=
    ⨅ x ∈ Metric.ball (0 : E) r, TauCeti.schwarzRearrangement (volume : Measure E) g' x
  have ht₀_pos : 0 < t₀ := pos_iff_ne_zero.mpr ht₀_zero
  have hset_le : volume {x : E | t₀ < g' x} ≤ V := volume_setOf_biInf_lt_le_ball g' r
  have hstep : ∀ s : ℝ≥0∞, s < t₀ →
      s * V + ∫⁻ x : E, (g' x - t₀) ≤
        ⨆ (A : Set E) (_ : MeasurableSet A) (_ : volume A = V), ∫⁻ x in A, g' x := by
    intro s hs
    have hs_large : V ≤ volume {x : E | s < g' x} := volume_ball_le_setOf_lt_of_lt_biInf hr hs
    let D : Set E := {x : E | s < g' x} \ {x : E | t₀ < g' x}
    have hgt_meas : MeasurableSet {x : E | t₀ < g' x} :=
      measurableSet_lt measurable_const hg'_meas
    have hD_meas : MeasurableSet D :=
      (measurableSet_lt measurable_const hg'_meas).diff hgt_meas
    have hsub_le : V - volume {x : E | t₀ < g' x} ≤ volume D := by
      have hle : V ≤ volume {x : E | t₀ < g' x} + volume D := by
        calc V ≤ volume {x : E | s < g' x} := hs_large
          _ ≤ volume ({x : E | t₀ < g' x} ∪ D) :=
            measure_mono fun x hx ↦ if h : t₀ < g' x then Or.inl h else Or.inr ⟨hx, h⟩
          _ ≤ _ := measure_union_le _ _
      exact tsub_le_iff_left.mpr hle
    obtain ⟨S, hS_meas, hS_sub, hS_vol⟩ := exists_subset_volume_eq hD_meas hsub_le
    let A : Set E := {x : E | t₀ < g' x} ∪ S
    have hdisj : Disjoint {x : E | t₀ < g' x} S :=
      Set.disjoint_left.mpr fun x hx1 hx2 ↦ (hS_sub hx2).2 hx1
    have hA_vol : volume A = V := by
      rw [measure_union hdisj hS_meas, hS_vol, add_tsub_cancel_of_le hset_le]
    have hA_meas : MeasurableSet A := hgt_meas.union hS_meas
    have hA_int : s * V + ∫⁻ x : E, (g' x - t₀) ≤ ∫⁻ x in A, g' x := by
      have hsub_eq : ∫⁻ x : E, (g' x - t₀) = ∫⁻ x in A, (g' x - t₀) := by
        rw [← lintegral_indicator hA_meas]
        refine lintegral_congr fun x ↦ ?_
        by_cases hx : x ∈ A
        · simp [hx]
        · simp only [Set.indicator_of_notMem hx]
          have hnot : ¬ (t₀ < g' x) := fun h ↦ hx (Or.inl h)
          exact tsub_eq_zero_of_le (not_lt.mp hnot)
      rw [hsub_eq, ← hA_vol, ← setLIntegral_const, ← lintegral_add_left measurable_const]
      refine setLIntegral_mono' hA_meas fun x hx ↦ ?_
      rcases hx with hxgt | hxS
      · calc s + (g' x - t₀) ≤ t₀ + (g' x - t₀) := add_le_add_left hs.le _
          _ = g' x := add_tsub_cancel_of_le (le_of_lt hxgt)
      · have hle : g' x ≤ t₀ := not_lt.mp (hS_sub hxS).2
        rw [tsub_eq_zero_of_le hle, add_zero]
        exact (hS_sub hxS).1.le
    exact hA_int.trans (le_iSup₂_of_le A hA_meas
      (le_iSup (fun _ : (volume : Measure E) A = V ↦ ∫⁻ x in A, g' x) hA_vol))
  have hsup_t₀ : t₀ = ⨆ s : {s : ℝ≥0∞ // s < t₀}, (s : ℝ≥0∞) := by
    refine le_antisymm ?_ (iSup_le fun s ↦ s.2.le)
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    by_cases hle : t₀ ≤ ε
    · exact hle.trans le_add_self
    · push Not at hle
      let s := t₀ - ε
      have hs_lt : s < t₀ := ENNReal.sub_lt_self ht₀_top ht₀_zero hε.ne'
      have hcancel : s + ε = t₀ := tsub_add_cancel_of_le hle.le
      calc t₀ = s + ε := hcancel.symm
        _ ≤ (⨆ u : {u : ℝ≥0∞ // u < t₀}, (u : ℝ≥0∞)) + ε :=
          add_le_add_left
            (le_iSup (fun u : {u : ℝ≥0∞ // u < t₀} ↦ (u : ℝ≥0∞)) ⟨s, hs_lt⟩) ε
  have : Nonempty {s : ℝ≥0∞ // s < t₀} := ⟨⟨0, ht₀_pos⟩⟩
  calc t₀ * V + ∫⁻ x : E, (g' x - t₀)
      = (⨆ s : {s : ℝ≥0∞ // s < t₀}, (s : ℝ≥0∞)) * V + ∫⁻ x : E, (g' x - t₀) := by rw [← hsup_t₀]
    _ = (⨆ s : {s : ℝ≥0∞ // s < t₀}, (s : ℝ≥0∞) * V) + ∫⁻ x : E, (g' x - t₀) := by
        rw [ENNReal.iSup_mul]
    _ = ⨆ s : {s : ℝ≥0∞ // s < t₀}, ((s : ℝ≥0∞) * V + ∫⁻ x : E, (g' x - t₀)) := by
        rw [ENNReal.iSup_add]
    _ ≤ _ := iSup_le fun s ↦ hstep s.1 s.2

/-- **Bathtub supremum identity**: on any nontrivial finite-dimensional real inner product space,
the integral of the Schwarz rearrangement of an a.e.-measurable function `g : E → ℝ≥0∞` over a
ball `B(0, r)` equals the supremum of `∫⁻ x in A, g x` over all measurable sets `A` with
`volume A = volume (ball 0 r)`. -/
theorem lintegral_ball_schwarzRearrangement_eq_iSup [Nontrivial E] {g : E → ℝ≥0∞}
    (hg_meas : AEMeasurable g volume) {r : ℝ} (hr : 0 < r) :
    ∫⁻ x in Metric.ball (0 : E) r, TauCeti.schwarzRearrangement (volume : Measure E) g x =
      ⨆ (A : Set E) (_ : MeasurableSet A)
        (_ : (volume : Measure E) A = volume (Metric.ball (0 : E) r)),
        ∫⁻ x in A, g x := by
  let g' := hg_meas.mk g
  have hg'_meas : Measurable g' := hg_meas.measurable_mk
  have hg_eq : g =ᵐ[volume] g' := hg_meas.ae_eq_mk
  have hgS_eq : TauCeti.schwarzRearrangement (volume : Measure E) g =
      TauCeti.schwarzRearrangement (volume : Measure E) g' :=
    TauCeti.schwarzRearrangement_congr_ae volume hg_eq
  have hRHS_eq :
      (⨆ (A : Set E) (_ : MeasurableSet A)
        (_ : (volume : Measure E) A = volume (Metric.ball (0 : E) r)), ∫⁻ x in A, g x) =
      (⨆ (A : Set E) (_ : MeasurableSet A)
        (_ : (volume : Measure E) A = volume (Metric.ball (0 : E) r)), ∫⁻ x in A, g' x) := by
    refine iSup_congr fun A ↦ iSup_congr fun _ ↦ iSup_congr fun _ ↦ ?_
    exact lintegral_congr_ae (ae_restrict_of_ae hg_eq)
  rw [hgS_eq, hRHS_eq]
  let B : Set E := Metric.ball (0 : E) r
  let V : ℝ≥0∞ := volume B
  let gS := TauCeti.schwarzRearrangement (volume : Measure E) g'
  have hV_pos : 0 < V := Metric.measure_ball_pos volume 0 hr
  have hV_lt : V < ⊤ := measure_ball_lt_top
  refine le_antisymm ?_ ?_
  · let t₀ : ℝ≥0∞ := ⨅ x ∈ B, gS x
    by_cases ht₀_top : t₀ = ⊤
    · have hlarge : ∀ n : ℕ, V ≤ volume {y : E | (n : ℝ≥0∞) < g' y} := fun n ↦
        volume_ball_le_setOf_lt_of_lt_biInf hr
          (show (n : ℝ≥0∞) < t₀ by rw [ht₀_top]; exact ENNReal.natCast_lt_top n)
      obtain ⟨A, hA_meas, hA_vol, hA_int⟩ :=
        exists_set_lintegral_top_of_forall_ge hg'_meas hV_pos hV_lt hlarge
      calc ∫⁻ x in B, gS x ≤ ⊤ := le_top
        _ = ∫⁻ x in A, g' x := hA_int.symm
        _ ≤ _ := le_iSup₂_of_le A hA_meas
            (le_iSup (fun _ : (volume : Measure E) A = volume (Metric.ball (0 : E) r) ↦
              ∫⁻ x in A, g' x) hA_vol)
    · rw [setLIntegral_ball_schwarzRearrangement_eq_add_tsub hg'_meas ht₀_top]
      by_cases ht₀_zero : t₀ = 0
      · have hset_le : volume {x : E | 0 < g' x} ≤ V := by
          have := volume_setOf_biInf_lt_le_ball g' r
          rwa [show (⨅ y ∈ Metric.ball (0 : E) r, gS y) = 0 from ht₀_zero] at this
        change t₀ * V + ∫⁻ x : E, (g' x - t₀) ≤ _
        rw [ht₀_zero]
        simp only [zero_mul, zero_add, tsub_zero]
        exact lintegral_ball_le_iSup_of_biInf_eq_zero hg'_meas hset_le
      · exact lintegral_ball_le_iSup_of_biInf_pos hg'_meas hr ht₀_zero ht₀_top
  · refine iSup₂_le fun A hA_meas ↦ iSup_le fun hA_vol ↦ ?_
    have hind : ∫⁻ x in A, g' x = ∫⁻ x : E, A.indicator 1 x * g' x := by
      rw [← lintegral_indicator hA_meas]
      refine lintegral_congr fun x ↦ ?_
      by_cases hx : x ∈ A
      · simp only [Set.indicator_of_mem hx, Pi.one_apply, one_mul]
      · simp only [Set.indicator_of_notMem hx, zero_mul]
    have hindB : ∫⁻ x in B, gS x = ∫⁻ x : E, B.indicator 1 x * gS x := by
      have hB_meas : MeasurableSet B := Metric.isOpen_ball.measurableSet
      rw [← lintegral_indicator hB_meas]
      refine lintegral_congr fun x ↦ ?_
      by_cases hx : x ∈ B
      · simp only [Set.indicator_of_mem hx, Pi.one_apply, one_mul]
      · simp only [Set.indicator_of_notMem hx, zero_mul]
    rw [hind, hindB]
    have hA_ind : AEMeasurable (A.indicator (1 : E → ℝ≥0∞)) volume :=
      (measurable_const.indicator hA_meas).aemeasurable
    have hHL := TauCeti.lintegral_mul_le_lintegral_schwarzRearrangement_mul
      (μ := (volume : Measure E)) hA_ind hg'_meas.aemeasurable
    rwa [schwarzRearrangement_indicator_eq_ball hA_vol] at hHL

private lemma volume_ball_le_setOf_biInf_le [Nontrivial E] {g' : E → ℝ≥0∞}
    (hg'_meas : Measurable g')
    (hg'_vanish : ∀ t : ℝ≥0∞, 0 < t → (volume : Measure E) {x | t < g' x} ≠ ⊤)
    {r : ℝ} (hr : 0 < r)
    (ht₀_top : (⨅ x ∈ Metric.ball (0 : E) r,
      TauCeti.schwarzRearrangement (volume : Measure E) g' x) ≠ ⊤) :
    (volume : Measure E) (Metric.ball (0 : E) r) ≤
      volume {x : E | (⨅ y ∈ Metric.ball (0 : E) r,
        TauCeti.schwarzRearrangement (volume : Measure E) g' y) ≤ g' x} := by
  let t₀ : ℝ≥0∞ := ⨅ x ∈ Metric.ball (0 : E) r,
    TauCeti.schwarzRearrangement (volume : Measure E) g' x
  by_cases ht₀_zero : t₀ = 0
  · change (volume : Measure E) (Metric.ball (0 : E) r) ≤ volume {x : E | t₀ ≤ g' x}
    rw [ht₀_zero]
    have : {x : E | (0 : ℝ≥0∞) ≤ g' x} = Set.univ := by ext x; simp
    rw [this, volume_univ_eq_top]
    exact le_top
  · have ht₀_pos : 0 < t₀.toReal := ENNReal.toReal_pos ht₀_zero ht₀_top
    let s : ℕ → ℝ≥0∞ := fun k ↦ ENNReal.ofReal (t₀.toReal * (1 - 1 / ((k : ℝ) + 2)))
    have hs_pos : ∀ k, 0 < s k := fun k ↦ by
      refine ENNReal.ofReal_pos.mpr (mul_pos ht₀_pos ?_)
      rw [sub_pos, div_lt_one (by positivity)]; linarith
    have hs_lt : ∀ k, s k < t₀ := fun k ↦ by
      rw [ENNReal.ofReal_lt_iff_lt_toReal (by
        refine mul_nonneg ht₀_pos.le ?_
        rw [sub_nonneg, div_le_one (by positivity)]; linarith) ht₀_top]
      have : 1 - 1 / ((k : ℝ) + 2) < 1 := by rw [sub_lt_self_iff]; positivity
      nlinarith
    have hInter : {x : E | t₀ ≤ g' x} = ⋂ k : ℕ, {x : E | s k < g' x} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      constructor
      · intro hx k; exact lt_of_lt_of_le (hs_lt k) hx
      · intro hx
        by_contra hlt
        push Not at hlt
        have hgx_ne : g' x ≠ ⊤ := ne_top_of_le_ne_top ht₀_top hlt.le
        have hlt_real : (g' x).toReal < t₀.toReal := ENNReal.toReal_strict_mono ht₀_top hlt
        have hdiff : 0 < t₀.toReal - (g' x).toReal := sub_pos.mpr hlt_real
        obtain ⟨k, hk⟩ := exists_nat_gt (t₀.toReal / (t₀.toReal - (g' x).toReal))
        have hk2 : t₀.toReal / (t₀.toReal - (g' x).toReal) < (k : ℝ) + 2 := by linarith
        have hdiv : t₀.toReal / ((k : ℝ) + 2) < t₀.toReal - (g' x).toReal :=
          (div_lt_iff₀ (by positivity)).mpr <| by
            have := (div_lt_iff₀ hdiff).mp hk2
            linarith
        have hmul : t₀.toReal * (1 - 1 / ((k : ℝ) + 2)) =
            t₀.toReal - t₀.toReal / ((k : ℝ) + 2) := by ring
        have hgx_lt : (g' x).toReal < t₀.toReal * (1 - 1 / ((k : ℝ) + 2)) := by linarith
        have hpos_k : 0 < t₀.toReal * (1 - 1 / ((k : ℝ) + 2)) :=
          ENNReal.ofReal_pos.mp (hs_pos k)
        have hsk : g' x < s k := by
          rw [← ENNReal.ofReal_toReal hgx_ne]
          exact (ENNReal.ofReal_lt_ofReal_iff hpos_k).mpr hgx_lt
        exact (hx k).asymm hsk
    have hanti : Antitone (fun k : ℕ ↦ {x : E | s k < g' x}) := by
      intro a b hab x hx
      change s b < g' x at hx
      change s a < g' x
      refine lt_of_le_of_lt ?_ hx
      apply ENNReal.ofReal_le_ofReal
      refine mul_le_mul_of_nonneg_left ?_ ht₀_pos.le
      refine sub_le_sub_left ?_ 1
      exact one_div_le_one_div_of_le (by positivity) (by gcongr)
    change (volume : Measure E) (Metric.ball (0 : E) r) ≤ volume {x : E | t₀ ≤ g' x}
    rw [hInter, hanti.measure_iInter
      (fun k ↦ (measurableSet_lt measurable_const hg'_meas).nullMeasurableSet)
      ⟨0, hg'_vanish (s 0) (hs_pos 0)⟩]
    exact le_iInf fun k ↦ volume_ball_le_setOf_lt_of_lt_biInf hr (hs_lt k)

/-- **Bathtub attainment theorem**: if `g : E → ℝ≥0∞` is a.e.-measurable and vanishes at infinity
in measure (`∀ t > 0, volume {x | t < g x} ≠ ⊤`), then for every `r > 0` there exists a
measurable set `A` with `volume A = volume (ball 0 r)` attaining
`∫⁻ x in ball 0 r, g^* x = ∫⁻ x in A, g x`. -/
theorem exists_measurableSet_lintegral_eq_ball_schwarzRearrangement [Nontrivial E]
    {g : E → ℝ≥0∞} (hg_meas : AEMeasurable g volume)
    (hg_vanish : ∀ t : ℝ≥0∞, 0 < t → (volume : Measure E) {x | t < g x} ≠ ⊤)
    {r : ℝ} (hr : 0 < r) :
    ∃ A : Set E, MeasurableSet A ∧
      (volume : Measure E) A = volume (Metric.ball (0 : E) r) ∧
      ∫⁻ x in Metric.ball (0 : E) r, TauCeti.schwarzRearrangement (volume : Measure E) g x =
        ∫⁻ x in A, g x := by
  let g' := hg_meas.mk g
  have hg'_meas : Measurable g' := hg_meas.measurable_mk
  have hg_eq : g =ᵐ[volume] g' := hg_meas.ae_eq_mk
  have hgS_eq : TauCeti.schwarzRearrangement (volume : Measure E) g =
      TauCeti.schwarzRearrangement (volume : Measure E) g' :=
    TauCeti.schwarzRearrangement_congr_ae volume hg_eq
  have hg'_vanish : ∀ t : ℝ≥0∞, 0 < t → (volume : Measure E) {x | t < g' x} ≠ ⊤ := by
    intro t ht
    have heq : {x : E | t < g x} =ᵐ[volume] {x : E | t < g' x} :=
      hg_eq.mono fun x hx ↦ by simp [hx]
    rw [← measure_congr heq]
    exact hg_vanish t ht
  let B : Set E := Metric.ball (0 : E) r
  let V : ℝ≥0∞ := volume B
  let gS := TauCeti.schwarzRearrangement (volume : Measure E) g'
  have hV_pos : 0 < V := Metric.measure_ball_pos volume 0 hr
  have hV_lt : V < ⊤ := measure_ball_lt_top
  let t₀ : ℝ≥0∞ := ⨅ x ∈ B, gS x
  by_cases ht₀_top : t₀ = ⊤
  · have hlarge : ∀ n : ℕ, V ≤ volume {y : E | (n : ℝ≥0∞) < g' y} := fun n ↦
      volume_ball_le_setOf_lt_of_lt_biInf hr
        (show (n : ℝ≥0∞) < t₀ by rw [ht₀_top]; exact ENNReal.natCast_lt_top n)
    obtain ⟨A, hA_meas, hA_vol, hA_int⟩ :=
      exists_set_lintegral_top_of_forall_ge hg'_meas hV_pos hV_lt hlarge
    refine ⟨A, hA_meas, hA_vol, ?_⟩
    rw [hgS_eq, lintegral_congr_ae (ae_restrict_of_ae hg_eq), hA_int]
    have hB_top : ∀ x ∈ B, gS x = ⊤ := fun x hx ↦
      top_le_iff.mp (ht₀_top ▸ (biInf_le gS hx : t₀ ≤ gS x))
    rw [setLIntegral_congr_fun Metric.isOpen_ball.measurableSet hB_top, setLIntegral_const,
      ENNReal.top_mul hV_pos.ne']
  · have hset_le : volume {x : E | t₀ < g' x} ≤ V := volume_setOf_biInf_lt_le_ball g' r
    have hle_set : V ≤ volume {x : E | t₀ ≤ g' x} :=
      volume_ball_le_setOf_biInf_le hg'_meas hg'_vanish hr ht₀_top
    have hEq_meas : MeasurableSet {x : E | g' x = t₀} :=
      measurableSet_eq_fun hg'_meas measurable_const
    have hgt_meas : MeasurableSet {x : E | t₀ < g' x} :=
      measurableSet_lt measurable_const hg'_meas
    have hV_sub : V - volume {x : E | t₀ < g' x} ≤ volume {x : E | g' x = t₀} := by
      have hunion : {x : E | t₀ ≤ g' x} = {x : E | t₀ < g' x} ∪ {x : E | g' x = t₀} := by
        ext x; simp [le_iff_lt_or_eq, eq_comm]
      have hle : V ≤ volume {x : E | t₀ < g' x} + volume {x : E | g' x = t₀} := by
        calc V ≤ volume {x : E | t₀ ≤ g' x} := hle_set
          _ = volume ({x : E | t₀ < g' x} ∪ {x : E | g' x = t₀}) := by rw [hunion]
          _ ≤ _ := measure_union_le _ _
      exact tsub_le_iff_left.mpr hle
    obtain ⟨S, hS_meas, hS_sub, hS_vol⟩ := exists_subset_volume_eq hEq_meas hV_sub
    let A : Set E := {x : E | t₀ < g' x} ∪ S
    have hdisj : Disjoint {x : E | t₀ < g' x} S :=
      Set.disjoint_left.mpr fun x hx1 hx2 ↦ (ne_of_gt hx1) (hS_sub hx2)
    have hA_meas : MeasurableSet A := hgt_meas.union hS_meas
    have hA_vol : volume A = V := by
      rw [measure_union hdisj hS_meas, hS_vol, add_tsub_cancel_of_le hset_le]
    refine ⟨A, hA_meas, hA_vol, ?_⟩
    rw [hgS_eq, lintegral_congr_ae (ae_restrict_of_ae hg_eq),
      setLIntegral_ball_schwarzRearrangement_eq_add_tsub hg'_meas ht₀_top]
    have hA_add : ∫⁻ x in A, g' x = t₀ * V + ∫⁻ x : E, (g' x - t₀) := by
      have h1 : ∫⁻ x in A, g' x = ∫⁻ x in A, (t₀ + (g' x - t₀)) := by
        refine setLIntegral_congr_fun hA_meas fun x hx ↦ ?_
        rcases hx with hxgt | hxS
        · exact (add_tsub_cancel_of_le (le_of_lt hxgt)).symm
        · exact (add_tsub_cancel_of_le (le_of_eq (hS_sub hxS).symm)).symm
      have h2 : ∫⁻ x in A, (g' x - t₀) = ∫⁻ x : E, (g' x - t₀) := by
        rw [← lintegral_indicator hA_meas]
        refine lintegral_congr fun x ↦ ?_
        by_cases hx : x ∈ A
        · simp [hx]
        · simp only [Set.indicator_of_notMem hx]
          have hnot : ¬ (t₀ < g' x) := fun h ↦ hx (Or.inl h)
          exact (tsub_eq_zero_of_le (not_lt.mp hnot)).symm
      rw [h1, lintegral_add_left measurable_const, setLIntegral_const, hA_vol, h2]
    exact hA_add.symm

/-- **Riesz mass concentration for Newtonian potentials**: in dimension `n ≥ 3`, the ball
integral of the Schwarz rearrangement of the Newtonian potential `G_n * h` is bounded above by
the ball integral of the Newtonian potential `G_n * h^*` of the Schwarz rearrangement of `h`. -/
theorem lintegral_ball_schwarzRearrangement_newtonianPotential_le {n : ℕ} (hn : 3 ≤ n)
    {h : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hh_meas : AEMeasurable h volume)
    {r : ℝ} (hr : 0 < r) :
    ∫⁻ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r,
      TauCeti.schwarzRearrangement volume
        (fun z ↦ ∫⁻ y, ENNReal.ofReal (TauCeti.newtonianKernel n (z - y)) * h y) x ≤
    ∫⁻ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r,
      ∫⁻ y, ENNReal.ofReal (TauCeti.newtonianKernel n (x - y)) *
        TauCeti.schwarzRearrangement volume h y := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let G : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ :=
    fun x ↦ ENNReal.ofReal (TauCeti.newtonianKernel n x)
  have hG_meas : Measurable G := ENNReal.measurable_ofReal.comp (measurable_newtonianKernel n)
  let h' := hh_meas.mk h
  have hh'_meas : Measurable h' := hh_meas.measurable_mk
  have hg_eq : (fun z ↦ ∫⁻ y, G (z - y) * h y) = (fun z ↦ ∫⁻ y, G (z - y) * h' y) := by
    ext z
    refine lintegral_congr_ae ?_
    filter_upwards [hh_meas.ae_eq_mk] with y hy
    rw [hy]
  have hg_meas : Measurable (fun z ↦ ∫⁻ y, G (z - y) * h y) := by
    rw [hg_eq]
    have hprod : Measurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        G (p.1 - p.2) * h' p.2) :=
      (hG_meas.comp measurable_sub).mul (hh'_meas.comp measurable_snd)
    exact hprod.lintegral_prod_right'
  rw [lintegral_ball_schwarzRearrangement_eq_iSup hg_meas.aemeasurable hr]
  refine iSup₂_le fun A hA_meas ↦ iSup_le fun hA_vol ↦ ?_
  have hLHS : ∫⁻ x in A, ∫⁻ y, G (x - y) * h y =
      ∫⁻ x, ∫⁻ y, A.indicator 1 x * G (x - y) * h y := by
    rw [← lintegral_indicator hA_meas]
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : x ∈ A
    · simp [hx]
    · simp [hx]
  have hRHS : ∫⁻ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r,
        ∫⁻ y, G (x - y) * TauCeti.schwarzRearrangement volume h y =
      ∫⁻ x, ∫⁻ y, (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r).indicator 1 x *
        TauCeti.schwarzRearrangement volume G (x - y) *
        TauCeti.schwarzRearrangement volume h y := by
    rw [← lintegral_indicator Metric.isOpen_ball.measurableSet]
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r
    · simp only [Set.indicator_of_mem hx, Pi.one_apply, one_mul]
      refine lintegral_congr_ae ?_
      have hG_ae : TauCeti.schwarzRearrangement volume G =ᵐ[volume] G :=
        schwarzRearrangement_newtonianKernel_ae hn
      have hshift := (Measure.measurePreserving_sub_left
        (volume : Measure (EuclideanSpace ℝ (Fin n))) x).quasiMeasurePreserving.ae_eq_comp hG_ae
      filter_upwards [hshift] with y hy
      simp only [Function.comp_apply] at hy
      rw [hy]
    · simp [hx]
  rw [hLHS, hRHS, ← schwarzRearrangement_indicator_eq_ball hA_vol]
  exact lintegral_riesz_le_schwarzRearrangement
    (measurable_const.indicator hA_meas).aemeasurable hG_meas.aemeasurable hh_meas

/-! ### Part 3: Hardy–Littlewood–Pólya Majorization & Weighted $L^p$ Symmetrization -/

/-- **Hardy–Littlewood–Pólya radial majorization**: if `∫_{B(0, r)} F ≤ ∫_{B(0, r)} H` for every
`r > 0` and `Φ : E → ℝ≥0∞` is measurable and radially nonincreasing away from the origin, then
`∫ Φ * F ≤ ∫ Φ * H`. -/
theorem lintegral_mul_le_of_radial_antitone_of_ball_le [Nontrivial E]
    {F H Φ : E → ℝ≥0∞} (hF : AEMeasurable F volume) (hH : AEMeasurable H volume)
    (hΦ_meas : Measurable Φ)
    (hΦ_anti : ∀ x y : E, 0 < ‖x‖ → ‖x‖ ≤ ‖y‖ → Φ y ≤ Φ x)
    (hball : ∀ r : ℝ, 0 < r →
      ∫⁻ x in Metric.ball (0 : E) r, F x ≤ ∫⁻ x in Metric.ball (0 : E) r, H x) :
    ∫⁻ x, Φ x * F x ≤ ∫⁻ x, Φ x * H x := by
  let F' := hF.mk F
  let H' := hH.mk H
  have hFeq : (∫⁻ x, Φ x * F x) = ∫⁻ x, Φ x * F' x := by
    refine lintegral_congr_ae ?_
    filter_upwards [hF.ae_eq_mk] with x hx; rw [hx]
  have hHeq : (∫⁻ x, Φ x * H x) = ∫⁻ x, Φ x * H' x := by
    refine lintegral_congr_ae ?_
    filter_upwards [hH.ae_eq_mk] with x hx; rw [hx]
  have hball' : ∀ r : ℝ, 0 < r →
      ∫⁻ x in Metric.ball (0 : E) r, F' x ≤ ∫⁻ x in Metric.ball (0 : E) r, H' x := by
    intro r hr
    rw [← lintegral_congr_ae (ae_restrict_of_ae hF.ae_eq_mk),
      ← lintegral_congr_ae (ae_restrict_of_ae hH.ae_eq_mk)]
    exact hball r hr
  rw [hFeq, hHeq, lintegral_mul_eq_layerCake hΦ_meas hF.measurable_mk,
    lintegral_mul_eq_layerCake hΦ_meas hH.measurable_mk]
  refine setLIntegral_mono' measurableSet_Ioi fun t _ ↦ ?_
  let S : Set E := {y : E | ENNReal.ofReal t < Φ y}
  let A : Set ℝ := (fun y : E ↦ ‖y‖) '' (S \ {0})
  by_cases hA_empty : A = ∅
  · have hS_sub : S ⊆ ({0} : Set E) := by
      intro x hx
      by_contra hx0
      have : ‖x‖ ∈ A := ⟨x, ⟨hx, hx0⟩, rfl⟩
      rw [hA_empty] at this
      exact this
    have hS_null : volume S = 0 :=
      measure_mono_null hS_sub volume_singleton_zero
    rw [setLIntegral_measure_zero S F' hS_null]
    exact zero_le
  · have hA_ne : A.Nonempty := Set.nonempty_iff_ne_empty.mpr hA_empty
    by_cases hA_bdd : BddAbove A
    · let R : ℝ := sSup A
      have hR_pos : 0 < R := by
        obtain ⟨r0, y, ⟨_, hy0⟩, rfl⟩ := hA_ne
        exact lt_of_lt_of_le (norm_pos_iff.mpr hy0) (le_csSup hA_bdd ⟨y, ⟨by assumption, hy0⟩, rfl⟩)
      have hS_ae : S =ᵐ[volume] Metric.ball (0 : E) R := by
        have hnull : (volume : Measure E) (({0} : Set E) ∪ Metric.sphere (0 : E) R) = 0 :=
          measure_union_null volume_singleton_zero (Measure.addHaar_sphere volume 0 R)
        have hcompl : ∀ᵐ x ∂(volume : Measure E), x ∉ ({0} : Set E) ∪ Metric.sphere (0 : E) R := by
          rw [ae_iff]
          simp only [not_not, Set.ofPred_mem_eq]
          exact hnull
        filter_upwards [hcompl] with x hx
        simp only [Set.mem_union, Set.mem_singleton_iff, Metric.mem_sphere, dist_zero_right,
          not_or] at hx
        have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx.1
        simp only [S, Set.mem_ofPred_eq, Metric.mem_ball, dist_zero_right]
        constructor
        · intro hxS
          have hle : ‖x‖ ≤ R := le_csSup hA_bdd ⟨x, ⟨hxS, hx.1⟩, rfl⟩
          exact lt_of_le_of_ne hle hx.2
        · intro hxR
          obtain ⟨r', ⟨y, ⟨hyS, hy0⟩, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup hA_ne hxR
          exact lt_of_lt_of_le hyS (hΦ_anti x y hx_pos hlt.le)
      rw [setLIntegral_congr hS_ae, setLIntegral_congr hS_ae]
      exact hball' R hR_pos
    · have hS_ae : S =ᵐ[volume] Set.univ := by
        have hne0 : ∀ᵐ x ∂(volume : Measure E), x ≠ 0 := by
          rw [ae_iff]
          simp
        filter_upwards [hne0] with x hx
        simp only [S, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        rw [not_bddAbove_iff] at hA_bdd
        obtain ⟨r', ⟨y, ⟨hyS, _⟩, rfl⟩, hlt⟩ := hA_bdd ‖x‖
        exact lt_of_lt_of_le hyS (hΦ_anti x y (norm_pos_iff.mpr hx) hlt.le)
      rw [setLIntegral_congr hS_ae, setLIntegral_congr hS_ae, setLIntegral_univ, setLIntegral_univ]
      have hF_iSup : ∫⁻ x : E, F' x =
          ⨆ k : ℕ, ∫⁻ x in Metric.ball (0 : E) ((k : ℝ) + 1), F' x := by
        have hmono : Monotone (fun k : ℕ ↦ (Metric.ball (0 : E) ((k : ℝ) + 1)).indicator F') := by
          intro a b hab x
          by_cases hx : x ∈ Metric.ball (0 : E) ((a : ℝ) + 1)
          · have hxb : x ∈ Metric.ball (0 : E) ((b : ℝ) + 1) :=
              Metric.ball_subset_ball (by gcongr) hx
            simp [hx, hxb]
          · simp [hx]
        have hpt : (fun x : E ↦ ⨆ k : ℕ, (Metric.ball (0 : E) ((k : ℝ) + 1)).indicator F' x) =
            F' := by
          ext x
          refine le_antisymm (iSup_le fun k ↦ Set.indicator_le_self _ _ x) ?_
          obtain ⟨k, hk⟩ := exists_nat_gt ‖x‖
          have hx : x ∈ Metric.ball (0 : E) ((k : ℝ) + 1) := by
            simp only [Metric.mem_ball, dist_zero_right]; linarith
          exact le_iSup_of_le k (by simp [hx])
        conv_lhs => rw [← hpt]
        rw [lintegral_iSup
          (fun k ↦ hF.measurable_mk.indicator Metric.isOpen_ball.measurableSet) hmono]
        exact iSup_congr fun k ↦ lintegral_indicator Metric.isOpen_ball.measurableSet F'
      have hH_iSup : ∫⁻ x : E, H' x =
          ⨆ k : ℕ, ∫⁻ x in Metric.ball (0 : E) ((k : ℝ) + 1), H' x := by
        have hmono : Monotone (fun k : ℕ ↦ (Metric.ball (0 : E) ((k : ℝ) + 1)).indicator H') := by
          intro a b hab x
          by_cases hx : x ∈ Metric.ball (0 : E) ((a : ℝ) + 1)
          · have hxb : x ∈ Metric.ball (0 : E) ((b : ℝ) + 1) :=
              Metric.ball_subset_ball (by gcongr) hx
            simp [hx, hxb]
          · simp [hx]
        have hpt : (fun x : E ↦ ⨆ k : ℕ, (Metric.ball (0 : E) ((k : ℝ) + 1)).indicator H' x) =
            H' := by
          ext x
          refine le_antisymm (iSup_le fun k ↦ Set.indicator_le_self _ _ x) ?_
          obtain ⟨k, hk⟩ := exists_nat_gt ‖x‖
          have hx : x ∈ Metric.ball (0 : E) ((k : ℝ) + 1) := by
            simp only [Metric.mem_ball, dist_zero_right]; linarith
          exact le_iSup_of_le k (by simp [hx])
        conv_lhs => rw [← hpt]
        rw [lintegral_iSup
          (fun k ↦ hH.measurable_mk.indicator Metric.isOpen_ball.measurableSet) hmono]
        exact iSup_congr fun k ↦ lintegral_indicator Metric.isOpen_ball.measurableSet H'
      rw [hF_iSup, hH_iSup]
      exact iSup_mono fun k ↦ hball' ((k : ℝ) + 1) (by positivity)

private lemma lintegral_trunc_mul_rpow_le_of_ball_le [Nontrivial E]
    {w gS u : E → ℝ≥0∞} (hw_meas : Measurable w) (hgS_meas : Measurable gS)
    (hu_meas : Measurable u)
    (hw_anti : ∀ x y : E, 0 < ‖x‖ → ‖x‖ ≤ ‖y‖ → w y ≤ w x)
    (hgS_anti : ∀ x y : E, ‖x‖ ≤ ‖y‖ → gS y ≤ gS x)
    (hball : ∀ r : ℝ, 0 < r →
      ∫⁻ x in Metric.ball (0 : E) r, gS x ≤ ∫⁻ x in Metric.ball (0 : E) r, u x)
    {p : ℝ} (hp : 1 < p) (k : ℕ) :
    ∫⁻ x : E, min (w x) (k : ℝ≥0∞) *
        ((Metric.ball (0 : E) (k : ℝ)).indicator (fun z ↦ min (gS z) (k : ℝ≥0∞)) x) ^ p ≤
      ∫⁻ x : E, w x * u x ^ p := by
  have hp_pos : 0 < p := by linarith
  have hp1_pos : 0 < p - 1 := sub_pos.mpr hp
  let q : ℝ := p / (p - 1)
  have hq_pos : 0 < q := div_pos hp_pos hp1_pos
  have hpq : q.HolderConjugate p := by
    rw [Real.holderConjugate_iff]
    refine ⟨?_, ?_⟩
    · rw [lt_div_iff₀ hp1_pos]; linarith
    · simp only [q]; field_simp; ring
  have hexp : 1 / q + 1 / p = 1 := by
    simpa only [one_div] using hpq.inv_add_inv_eq_one
  let wk : E → ℝ≥0∞ := fun x ↦ min (w x) (k : ℝ≥0∞)
  let hk : E → ℝ≥0∞ := fun x ↦
    (Metric.ball (0 : E) (k : ℝ)).indicator (fun z ↦ min (gS z) (k : ℝ≥0∞)) x
  let Φk : E → ℝ≥0∞ := fun x ↦ wk x * hk x ^ (p - 1)
  have hwk_meas : Measurable wk := hw_meas.min measurable_const
  have hhk_meas : Measurable hk :=
    (hgS_meas.min measurable_const).indicator Metric.isOpen_ball.measurableSet
  have hΦk_meas : Measurable Φk := hwk_meas.mul (hhk_meas.pow_const (p - 1))
  have hΦk_anti : ∀ x y : E, 0 < ‖x‖ → ‖x‖ ≤ ‖y‖ → Φk y ≤ Φk x := by
    intro x y hx hxy
    refine mul_le_mul' (min_le_min_right _ (hw_anti x y hx hxy)) ?_
    refine ENNReal.rpow_le_rpow ?_ hp1_pos.le
    by_cases hyB : y ∈ Metric.ball (0 : E) (k : ℝ)
    · have hxB : x ∈ Metric.ball (0 : E) (k : ℝ) := by
        simp only [Metric.mem_ball, dist_zero_right] at hyB ⊢
        exact lt_of_le_of_lt hxy hyB
      simp only [hk, Set.indicator_of_mem hyB, Set.indicator_of_mem hxB]
      exact min_le_min_right _ (hgS_anti x y hxy)
    · simp only [hk, Set.indicator_of_notMem hyB, zero_le]
  have hpow_split : ∀ x, wk x * hk x ^ p = Φk x * hk x := by
    intro x
    dsimp only [Φk]
    rw [mul_assoc]
    congr 1
    have hhk_lt : hk x ≠ ⊤ := by
      by_cases hx : x ∈ Metric.ball (0 : E) (k : ℝ)
      · simp only [hk, Set.indicator_of_mem hx]
        exact ne_top_of_le_ne_top (ENNReal.natCast_ne_top k) (min_le_right _ _)
      · simp [hk, hx]
    by_cases h0 : hk x = 0
    · rw [h0, ENNReal.zero_rpow_of_pos hp_pos, ENNReal.zero_rpow_of_pos hp1_pos, mul_zero]
    · conv_rhs => rhs; rw [← ENNReal.rpow_one (hk x)]
      rw [← ENNReal.rpow_add _ _ h0 hhk_lt, sub_add_cancel]
  have hhk_le : ∀ x, hk x ≤ gS x := by
    intro x
    by_cases hx : x ∈ Metric.ball (0 : E) (k : ℝ)
    · simp only [hk, Set.indicator_of_mem hx]; exact min_le_left _ _
    · simp [hk, hx]
  let Ik : ℝ≥0∞ := ∫⁻ x, wk x * hk x ^ p
  have hIk_le_u : Ik ≤ ∫⁻ x, Φk x * u x := by
    calc Ik = ∫⁻ x, Φk x * hk x := lintegral_congr hpow_split
      _ ≤ ∫⁻ x, Φk x * gS x := lintegral_mono fun x ↦ mul_le_mul_right (hhk_le x) _
      _ ≤ ∫⁻ x, Φk x * u x :=
        lintegral_mul_le_of_radial_antitone_of_ball_le hgS_meas.aemeasurable hu_meas.aemeasurable
          hΦk_meas hΦk_anti hball
  have hHolder : ∫⁻ x, Φk x * u x ≤ Ik ^ (1 / q) * (∫⁻ x, wk x * u x ^ p) ^ (1 / p) := by
    let f1 : E → ℝ≥0∞ := fun x ↦ wk x ^ (1 / q) * hk x ^ (p - 1)
    let f2 : E → ℝ≥0∞ := fun x ↦ wk x ^ (1 / p) * u x
    have hf1_meas : Measurable f1 := (hwk_meas.pow_const _).mul (hhk_meas.pow_const _)
    have hf2_meas : Measurable f2 := (hwk_meas.pow_const _).mul hu_meas
    have hprod : ∀ x, Φk x * u x = f1 x * f2 x := by
      intro x
      dsimp only [Φk, f1, f2]
      have hwk_ne : wk x ≠ ⊤ :=
        ne_top_of_le_ne_top (ENNReal.natCast_ne_top k) (min_le_right _ _)
      by_cases h0 : wk x = 0
      · rw [h0, ENNReal.zero_rpow_of_pos (one_div_pos.mpr hq_pos),
          ENNReal.zero_rpow_of_pos (one_div_pos.mpr hp_pos), zero_mul, zero_mul, zero_mul]
      · calc wk x * hk x ^ (p - 1) * u x
            = (wk x ^ (1 / q) * wk x ^ (1 / p)) * hk x ^ (p - 1) * u x := by
              rw [← ENNReal.rpow_add _ _ h0 hwk_ne, hexp, ENNReal.rpow_one]
          _ = (wk x ^ (1 / q) * hk x ^ (p - 1)) * (wk x ^ (1 / p) * u x) := by ring
    have hf1_pow : ∀ x, f1 x ^ q = wk x * hk x ^ p := by
      intro x
      dsimp only [f1]
      rw [ENNReal.mul_rpow_of_nonneg _ _ hq_pos.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
      have h1 : (1 / q) * q = 1 := one_div_mul_cancel hq_pos.ne'
      have h2 : (p - 1) * q = p := by
        dsimp only [q]; exact mul_div_cancel₀ p hp1_pos.ne'
      rw [h1, h2, ENNReal.rpow_one]
    have hf2_pow : ∀ x, f2 x ^ p = wk x * u x ^ p := by
      intro x
      dsimp only [f2]
      rw [ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le, ← ENNReal.rpow_mul]
      rw [one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one]
    calc ∫⁻ x, Φk x * u x = ∫⁻ x, (f1 * f2) x := lintegral_congr hprod
      _ ≤ (∫⁻ x, f1 x ^ q) ^ (1 / q) * (∫⁻ x, f2 x ^ p) ^ (1 / p) :=
        ENNReal.lintegral_mul_le_Lp_mul_Lq volume hpq hf1_meas.aemeasurable hf2_meas.aemeasurable
      _ = Ik ^ (1 / q) * (∫⁻ x, wk x * u x ^ p) ^ (1 / p) := by
        simp only [Ik, hf1_pow, hf2_pow]
  have hIk_fin : Ik ≠ ⊤ := by
    have hle : Ik ≤ ∫⁻ _ in Metric.ball (0 : E) (k : ℝ), (k : ℝ≥0∞) * (k : ℝ≥0∞) ^ p := by
      rw [← lintegral_indicator Metric.isOpen_ball.measurableSet]
      refine lintegral_mono fun x ↦ ?_
      by_cases hx : x ∈ Metric.ball (0 : E) (k : ℝ)
      · simp only [Set.indicator_of_mem hx, wk, hk]
        exact mul_le_mul' (min_le_right _ _)
          (ENNReal.rpow_le_rpow (min_le_right _ _) hp_pos.le)
      · simp [hk, hx, ENNReal.zero_rpow_of_pos hp_pos]
    refine ne_top_of_le_ne_top ?_ hle
    rw [setLIntegral_const]
    exact ENNReal.mul_ne_top
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top k)
        (ENNReal.rpow_ne_top_of_nonneg hp_pos.le (ENNReal.natCast_ne_top k)))
      measure_ball_lt_top.ne
  have hIk_le : Ik ≤ ∫⁻ x, wk x * u x ^ p := by
    by_cases hIk0 : Ik = 0
    · rw [hIk0]; exact zero_le
    · have hIq_ne0 : Ik ^ (1 / q) ≠ 0 :=
        (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hIk0) hIk_fin).ne'
      have hIq_neT : Ik ^ (1 / q) ≠ ⊤ :=
        ENNReal.rpow_ne_top_of_nonneg (one_div_nonneg.mpr hq_pos.le) hIk_fin
      have hsplit : Ik = Ik ^ (1 / q) * Ik ^ (1 / p) := by
        rw [← ENNReal.rpow_add _ _ hIk0 hIk_fin, hexp, ENNReal.rpow_one]
      have hcancel : Ik ^ (1 / p) ≤ (∫⁻ x, wk x * u x ^ p) ^ (1 / p) := by
        refine (ENNReal.mul_le_mul_iff_right hIq_ne0 hIq_neT).mp ?_
        rw [← hsplit]
        exact hIk_le_u.trans hHolder
      have hrpow := ENNReal.rpow_le_rpow hcancel hp_pos.le
      rwa [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne',
        ENNReal.rpow_one, ENNReal.rpow_one] at hrpow
  exact hIk_le.trans (lintegral_mono fun x ↦ mul_le_mul_left (min_le_left _ _) _)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma iSup_trunc_mul_rpow_eq (w gS : E → ℝ≥0∞) {p : ℝ} (hp_pos : 0 < p) (x : E) :
    (⨆ k : ℕ, min (w x) (k : ℝ≥0∞) *
      ((Metric.ball (0 : E) (k : ℝ)).indicator (fun z ↦ min (gS z) (k : ℝ≥0∞)) x) ^ p) =
      w x * gS x ^ p := by
  let wk : ℕ → ℝ≥0∞ := fun k ↦ min (w x) (k : ℝ≥0∞)
  let hk : ℕ → ℝ≥0∞ := fun k ↦
    (Metric.ball (0 : E) (k : ℝ)).indicator (fun z ↦ min (gS z) (k : ℝ≥0∞)) x
  have hwk_sup : ⨆ k : ℕ, wk k = w x := by
    refine le_antisymm (iSup_le fun k ↦ min_le_left _ _) ?_
    by_cases hwT : w x = ⊤
    · rw [hwT, ← ENNReal.iSup_natCast]
      exact iSup_mono fun k ↦ by simp [wk, hwT]
    · obtain ⟨k, hk⟩ := exists_nat_gt (w x).toReal
      refine le_iSup_of_le k ?_
      rw [le_min_iff]
      refine ⟨le_rfl, ?_⟩
      rw [← ENNReal.ofReal_toReal hwT, ← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal hk.le
  have hhk_sup : ⨆ k : ℕ, hk k = gS x := by
    refine le_antisymm (iSup_le fun k ↦ ?_) ?_
    · by_cases hx : x ∈ Metric.ball (0 : E) (k : ℝ)
      · simp only [hk, Set.indicator_of_mem hx]; exact min_le_left _ _
      · simp [hk, hx]
    · by_cases hgT : gS x = ⊤
      · rw [hgT]
        obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
        have : ⨆ k : ℕ, ((k + N : ℕ) : ℝ≥0∞) = ⊤ := by
          rw [eq_top_iff, ← ENNReal.iSup_natCast]
          exact iSup_mono fun k ↦ Nat.cast_le.mpr (Nat.le_add_right k N)
        rw [← this]
        refine iSup_le fun k ↦ le_iSup_of_le (k + N) ?_
        have hx : x ∈ Metric.ball (0 : E) ((k + N : ℕ) : ℝ) := by
          simp only [Metric.mem_ball, dist_zero_right, Nat.cast_add]; linarith
        simp only [hk, Set.indicator_of_mem hx, hgT, le_min_iff, le_top, le_rfl, and_self]
      · obtain ⟨N, hN⟩ := exists_nat_gt (max ‖x‖ (gS x).toReal)
        refine le_iSup_of_le N ?_
        have hx : x ∈ Metric.ball (0 : E) (N : ℝ) := by
          simp only [Metric.mem_ball, dist_zero_right]
          exact (le_max_left _ _).trans_lt hN
        simp only [hk, Set.indicator_of_mem hx, le_min_iff]
        refine ⟨le_rfl, ?_⟩
        rw [← ENNReal.ofReal_toReal hgT, ← ENNReal.ofReal_natCast]
        exact ENNReal.ofReal_le_ofReal ((le_max_right _ _).trans_lt hN).le
  have hhk_pow_sup : ⨆ k : ℕ, hk k ^ p = gS x ^ p := by
    have hcont : Continuous (fun t : ℝ≥0∞ ↦ t ^ p) := ENNReal.continuous_rpow_const
    have hmono_hk : Monotone hk := by
      intro a b hab
      by_cases hx : x ∈ Metric.ball (0 : E) (a : ℝ)
      · have hxb : x ∈ Metric.ball (0 : E) (b : ℝ) :=
          Metric.ball_subset_ball (Nat.cast_le.mpr hab) hx
        simp only [hk, Set.indicator_of_mem hx, Set.indicator_of_mem hxb]
        exact min_le_min_left _ (Nat.cast_le.mpr hab)
      · simp [hk, hx]
    have htend : Tendsto hk atTop (𝓝 (gS x)) := by
      rw [← hhk_sup]; exact tendsto_atTop_iSup hmono_hk
    have htend_p : Tendsto (fun k : ℕ ↦ hk k ^ p) atTop (𝓝 (gS x ^ p)) :=
      (hcont.tendsto _).comp htend
    exact tendsto_nhds_unique (tendsto_atTop_iSup (fun a b hab ↦
      ENNReal.rpow_le_rpow (hmono_hk hab) hp_pos.le)) htend_p
  refine le_antisymm ?_ ?_
  · exact iSup_le fun k ↦ mul_le_mul' (min_le_left _ _)
      (ENNReal.rpow_le_rpow (by
        by_cases hx : x ∈ Metric.ball (0 : E) (k : ℝ)
        · simp only [Set.indicator_of_mem hx]; exact min_le_left _ _
        · simp [hx]) hp_pos.le)
  · conv_lhs => rw [← hwk_sup, ← hhk_pow_sup]
    rw [ENNReal.iSup_mul]
    refine iSup_le fun k₁ ↦ ?_
    rw [ENNReal.mul_iSup]
    refine iSup_le fun k₂ ↦ ?_
    let k := max k₁ k₂
    refine le_iSup_of_le k ?_
    refine mul_le_mul' (min_le_min_left _ (Nat.cast_le.mpr (le_max_left _ _))) ?_
    refine ENNReal.rpow_le_rpow ?_ hp_pos.le
    by_cases hx : x ∈ Metric.ball (0 : E) (k₂ : ℝ)
    · have hxk : x ∈ Metric.ball (0 : E) (k : ℝ) :=
        Metric.ball_subset_ball (Nat.cast_le.mpr (le_max_right _ _)) hx
      simp only [hk, Set.indicator_of_mem hx, Set.indicator_of_mem hxk]
      exact min_le_min_left _ (Nat.cast_le.mpr (le_max_right _ _))
    · simp [hk, hx]

/-- **Weighted $L^p$ Newtonian potential symmetrization inequality**: for `n ≥ 3`, `b > 0`,
`p > 1`, and any nonnegative a.e.-measurable function `h` on `ℝ^n`, replacing `h` by its Schwarz
rearrangement `h^*` does not decrease the weighted $L^p$ norm of its Newtonian potential against
the radial power weight `‖x‖ ^ (-b)`. -/
theorem lintegral_norm_rpow_neg_mul_newtonianPotential_rpow_le {n : ℕ} (hn : 3 ≤ n)
    {b p : ℝ} (hb : 0 < b) (hp : 1 < p)
    {h : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hh_meas : AEMeasurable h volume) :
    ∫⁻ x, ENNReal.ofReal (‖x‖ ^ (-b)) *
      (∫⁻ y, ENNReal.ofReal (TauCeti.newtonianKernel n (x - y)) * h y) ^ p ≤
    ∫⁻ x, ENNReal.ofReal (‖x‖ ^ (-b)) *
      (∫⁻ y, ENNReal.ofReal (TauCeti.newtonianKernel n (x - y)) *
        TauCeti.schwarzRearrangement volume h y) ^ p := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let G : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ :=
    fun x ↦ ENNReal.ofReal (TauCeti.newtonianKernel n x)
  have hG_meas : Measurable G := ENNReal.measurable_ofReal.comp (measurable_newtonianKernel n)
  let h' := hh_meas.mk h
  have hh'_meas : Measurable h' := hh_meas.measurable_mk
  let g : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := fun x ↦ ∫⁻ y, G (x - y) * h y
  let gS : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := TauCeti.schwarzRearrangement volume g
  let u : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ :=
    fun x ↦ ∫⁻ y, G (x - y) * TauCeti.schwarzRearrangement volume h y
  let w : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (‖x‖ ^ (-b))
  have hg_meas : Measurable g := by
    have hEq : g = fun x ↦ ∫⁻ y, G (x - y) * h' y := by
      ext x
      exact lintegral_congr_ae (hh_meas.ae_eq_mk.mono fun y hy ↦ by dsimp only; rw [hy])
    rw [hEq]
    exact ((hG_meas.comp measurable_sub).mul (hh'_meas.comp measurable_snd)).lintegral_prod_right'
  have hu_meas : Measurable u :=
    ((hG_meas.comp measurable_sub).mul
      ((TauCeti.measurable_schwarzRearrangement volume h).comp
        measurable_snd)).lintegral_prod_right'
  have hw_meas : Measurable w :=
    ENNReal.measurable_ofReal.comp (measurable_norm.pow_const (-b))
  have hgS_meas : Measurable gS := TauCeti.measurable_schwarzRearrangement volume g
  have hp_pos : 0 < p := by linarith
  have hStepA : ∫⁻ x, w x * g x ^ p ≤ ∫⁻ x, w x * gS x ^ p := by
    have hHL := TauCeti.lintegral_mul_le_lintegral_schwarzRearrangement_mul
      (μ := (volume : Measure (EuclideanSpace ℝ (Fin n))))
      hw_meas.aemeasurable (hg_meas.pow_const p).aemeasurable
    refine hHL.trans_eq ?_
    refine lintegral_congr_ae ?_
    filter_upwards [schwarzRearrangement_norm_rpow_neg_ae
      (E := EuclideanSpace ℝ (Fin n)) hb] with x hx
    rw [hx, schwarzRearrangement_rpow g hp_pos x]
  have hStepB : ∫⁻ x, w x * gS x ^ p ≤ ∫⁻ x, w x * u x ^ p := by
    let fk : ℕ → EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := fun k x ↦
      min (w x) (k : ℝ≥0∞) *
        ((Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (k : ℝ)).indicator
          (fun z ↦ min (gS z) (k : ℝ≥0∞)) x) ^ p
    have hmono : Monotone fk := by
      intro a b hab x
      refine mul_le_mul' (min_le_min_left _ (Nat.cast_le.mpr hab)) ?_
      refine ENNReal.rpow_le_rpow ?_ hp_pos.le
      by_cases hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (a : ℝ)
      · have hxb : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (b : ℝ) :=
          Metric.ball_subset_ball (Nat.cast_le.mpr hab) hx
        simp only [Set.indicator_of_mem hx, Set.indicator_of_mem hxb]
        exact min_le_min_left _ (Nat.cast_le.mpr hab)
      · simp [hx]
    have hmeas_k : ∀ k : ℕ, Measurable (fk k) := fun k ↦
      (hw_meas.min measurable_const).mul
        (((hgS_meas.min measurable_const).indicator Metric.isOpen_ball.measurableSet).pow_const p)
    have hsup_eq : (fun x ↦ ⨆ k : ℕ, fk k x) = fun x ↦ w x * gS x ^ p :=
      funext fun x ↦ iSup_trunc_mul_rpow_eq w gS hp_pos x
    rw [← hsup_eq, lintegral_iSup hmeas_k hmono]
    refine iSup_le fun k ↦ lintegral_trunc_mul_rpow_le_of_ball_le hw_meas hgS_meas hu_meas
      (fun x y hx hxy ↦ ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos hx hxy (by linarith)))
      (fun x y hxy ↦ TauCeti.schwarzRearrangement_le_of_norm_le volume g hxy)
      (fun r hr ↦ lintegral_ball_schwarzRearrangement_newtonianPotential_le hn hh_meas hr) hp k
  exact hStepA.trans hStepB

end PaperLib.MeasureTheory

end
