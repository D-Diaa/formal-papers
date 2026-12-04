module

public import PaperLib.Analysis.QuantitativeRectifiability.RieszPotentialCarleson
public import PaperLib.Analysis.QuantitativeRectifiability.RieszNewtonianKernel
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Wide-Shell Packing and Weighted Prokhorov ADR Compactness

This file proves:
1. Wide-shell Carleson packing (`wideShellSet`, `wideShellEnergy`, `sum_measure_badWideShell_le`)
   and exact scale invariance of `wideShellEnergy` under `rescaleMeasure`.
2. Weighted Prokhorov weak-* compactness for locally `(n, C)`-ADR measure sequences
   (`IsLocalADRMeasureWith`, `exists_subseq_weak_adr_limit`), yielding a global `(n, 4^n C)`-ADR
   limit `(μ_inf, E_inf)`, local Hausdorff convergence, and `infDist` convergence.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace MeasureTheory

variable {n : ℕ}

section WideShellPacking

/-- Wide off-set shell around `(x, r)` with outer radius `20 * 10^L * r` and inner distance
`10^{-M} * r` from `E`. -/
def wideShellSet (E : Set (EuclideanSpace ℝ (Fin (n + 1))))
    (x : EuclideanSpace ℝ (Fin (n + 1))) (r : ℝ) (L M : ℕ) :
    Set (EuclideanSpace ℝ (Fin (n + 1))) :=
  {z | z ∈ Metric.ball x (20 * (10 : ℝ) ^ L * r) ∧ tenScale M * r ≤ Metric.infDist z E}

@[simp] lemma mem_wideShellSet_iff {E : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {x z : EuclideanSpace ℝ (Fin (n + 1))} {r : ℝ} {L M : ℕ} :
    z ∈ wideShellSet E x r L M ↔
      z ∈ Metric.ball x (20 * (10 : ℝ) ^ L * r) ∧ tenScale M * r ≤ Metric.infDist z E :=
  Iff.rfl

/-- Scale-invariant wide-shell Riesz gradient square-function energy around `(x, r)`. -/
noncomputable def wideShellEnergy (n : ℕ) (E : Set (EuclideanSpace ℝ (Fin (n + 1))))
    (x : EuclideanSpace ℝ (Fin (n + 1))) (r : ℝ) (L M : ℕ) : ℝ :=
  r ^ (-(n : ℝ)) *
    (∫⁻ z in wideShellSet E x r L M,
      ENNReal.ofReal (Metric.infDist z E *
        ‖rieszFieldGrad n (μH[n].restrict E) z‖ ^ 2) ∂volume).toReal

lemma wideShellEnergy_nonneg (E : Set (EuclideanSpace ℝ (Fin (n + 1))))
    (x : EuclideanSpace ℝ (Fin (n + 1))) {r : ℝ} (hr : 0 < r) (L M : ℕ) :
    0 ≤ wideShellEnergy n E x r L M :=
  mul_nonneg (Real.rpow_nonneg hr.le _) ENNReal.toReal_nonneg

lemma measurableSet_wideShellSet (E : Set (EuclideanSpace ℝ (Fin (n + 1))))
    (x : EuclideanSpace ℝ (Fin (n + 1))) (r : ℝ) (L M : ℕ) :
    MeasurableSet (wideShellSet E x r L M) :=
  measurableSet_ball.inter
    (measurableSet_le measurable_const (Metric.continuous_infDist_pt E).measurable)

/-- Bounded overlap of wide shells across a `NetHierarchy`: every point `z` belongs to
`wideShellSet E x (10^{-k}) L M` for at most `(L + M + 3) * (40 * 10^L + 1)^(n+1)` pairs. -/
lemma sum_indicator_wideShellSet_le {K E : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (H : NetHierarchy K) (hKE : K ⊆ E) (L M K_max : ℕ)
    (z : EuclideanSpace ℝ (Fin (n + 1))) :
    ∑ k ∈ Finset.range K_max, ∑ x ∈ H.net k,
        (wideShellSet E x (tenScale k) L M).indicator (fun _ ↦ (1 : ℝ≥0∞)) z ≤
      ENNReal.ofReal (((L : ℝ) + (M : ℝ) + 3) * (40 * (10 : ℝ) ^ L + 1) ^ (n + 1)) := by
  by_cases hz : 0 < Metric.infDist z E
  · let activeK : Finset ℕ := (Finset.range K_max).filter fun k ↦
      @Decidable.decide
        (tenScale M * tenScale k ≤ Metric.infDist z E ∧
          Metric.infDist z E < 20 * (10 : ℝ) ^ L * tenScale k) (Classical.propDecidable _)
    have hinner : ∀ k ∈ Finset.range K_max,
        ∑ x ∈ H.net k,
            (wideShellSet E x (tenScale k) L M).indicator (fun _ ↦ (1 : ℝ≥0∞)) z ≤
          if k ∈ activeK then ENNReal.ofReal ((40 * (10 : ℝ) ^ L + 1) ^ (n + 1)) else 0 := by
      intro k hkL
      by_cases hkA : k ∈ activeK
      · simp only [hkA, ↓reduceIte]
        let nearX : Finset (EuclideanSpace ℝ (Fin (n + 1))) :=
          (H.net k).filter fun x ↦
            @Decidable.decide (z ∈ wideShellSet E x (tenScale k) L M)
              (Classical.propDecidable _)
        have hsum_eq : ∑ x ∈ H.net k,
            (wideShellSet E x (tenScale k) L M).indicator (fun _ ↦ (1 : ℝ≥0∞)) z =
            (nearX.card : ℝ≥0∞) := by
          have hind_ite : ∀ x ∈ H.net k,
              (wideShellSet E x (tenScale k) L M).indicator (fun _ ↦ (1 : ℝ≥0∞)) z =
              if @Decidable.decide (z ∈ wideShellSet E x (tenScale k) L M)
                  (Classical.propDecidable _) = true then (1 : ℝ≥0∞) else 0 := by
            intro x _
            by_cases hm : z ∈ wideShellSet E x (tenScale k) L M <;> simp [hm]
          rw [Finset.sum_congr rfl hind_ite, ← Finset.sum_filter]
          simp [nearX]
        rw [hsum_eq, ← ENNReal.ofReal_natCast]
        refine ENNReal.ofReal_le_ofReal ?_
        have hsub : (↑nearX : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆
            Metric.closedBall z (20 * (10 : ℝ) ^ L * tenScale k) := by
          intro x hx
          have hx' : z ∈ wideShellSet E x (tenScale k) L M := by
            simpa [nearX] using (Finset.mem_filter.mp hx).2
          rw [Metric.mem_closedBall, dist_comm]
          exact (Metric.mem_ball.mp hx'.1).le
        have hsep : ∀ a ∈ nearX, ∀ b ∈ nearX, a ≠ b → tenScale k ≤ dist a b :=
          fun a ha b hb ↦
            H.separated k a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1
        have hcard := card_le_of_separated_subset_closedBall
          (by have := tenScale_pos k; positivity) (tenScale_pos k) hsub hsep
        refine hcard.trans_eq ?_
        congr 1; field_simp [(tenScale_pos k).ne']; ring
      · simp only [hkA, ↓reduceIte]
        refine (Finset.sum_eq_zero fun x hx ↦ ?_).le
        by_cases hm : z ∈ wideShellSet E x (tenScale k) L M
        · exfalso
          apply hkA
          refine Finset.mem_filter.mpr ⟨hkL, ?_⟩
          have hinf_lt : Metric.infDist z E < 20 * (10 : ℝ) ^ L * tenScale k := by
            calc Metric.infDist z E
                ≤ dist z x := Metric.infDist_le_dist_of_mem (hKE (H.subset k hx))
              _ < 20 * (10 : ℝ) ^ L * tenScale k := Metric.mem_ball.mp hm.1
          simp [hm.2, hinf_lt]
        · simp [hm]
    have hcard_K : activeK.card ≤ L + M + 3 := by
      by_cases hne : activeK.Nonempty
      · let kmin := activeK.min' hne
        have hkmin : kmin ∈ activeK := Finset.min'_mem activeK hne
        have hmin_cond : tenScale M * tenScale kmin ≤ Metric.infDist z E ∧
            Metric.infDist z E < 20 * (10 : ℝ) ^ L * tenScale kmin := by
          simpa [activeK] using (Finset.mem_filter.mp hkmin).2
        have hsub_Ico : activeK ⊆ Finset.Ico kmin (kmin + (L + M + 3)) := by
          intro k hk
          refine Finset.mem_Ico.mpr ⟨Finset.min'_le activeK k hk, ?_⟩
          have hk_cond : tenScale M * tenScale k ≤ Metric.infDist z E ∧
              Metric.infDist z E < 20 * (10 : ℝ) ^ L * tenScale k := by
            simpa [activeK] using (Finset.mem_filter.mp hk).2
          by_contra hge
          push Not at hge
          have hpow : tenScale k ≤ tenScale (kmin + (L + M + 3)) := dyadicScale_antitone hge
          have h10 : (10 : ℝ) ^ L * tenScale L = 1 := by
            rw [dyadicScale_eq_pow, one_div, inv_pow, mul_inv_cancel₀ (by positivity)]
          have hexp : (10 : ℝ) ^ L * tenScale (kmin + (L + M + 3)) =
              tenScale M * tenScale kmin / 1000 := by
            rw [show kmin + (L + M + 3) = L + (M + kmin) + 3 by omega,
              tenScale_succ, tenScale_succ, tenScale_succ, dyadicScale_add,
              dyadicScale_add]
            have : (10 : ℝ) ^ L *
                (tenScale L * (tenScale M * tenScale kmin) / 10 / 10 / 10) =
                ((10 : ℝ) ^ L * tenScale L) *
                  (tenScale M * tenScale kmin) / 1000 := by
              ring
            rw [this, h10, one_mul]
          have hpos : 0 < tenScale M * tenScale kmin :=
            mul_pos (tenScale_pos M) (tenScale_pos kmin)
          have hle1 : 20 * (10 : ℝ) ^ L * tenScale k ≤
              20 * ((10 : ℝ) ^ L * tenScale (kmin + (L + M + 3))) := by
            have : 0 ≤ (10 : ℝ) ^ L := by positivity
            nlinarith
          rw [hexp] at hle1
          linarith
        exact (Finset.card_le_card hsub_Ico).trans (by simp)
      · simp [Finset.not_nonempty_iff_eq_empty.mp hne]
    calc ∑ k ∈ Finset.range K_max, ∑ x ∈ H.net k,
          (wideShellSet E x (tenScale k) L M).indicator (fun _ ↦ (1 : ℝ≥0∞)) z
        ≤ ∑ k ∈ Finset.range K_max,
            if k ∈ activeK then ENNReal.ofReal ((40 * (10 : ℝ) ^ L + 1) ^ (n + 1)) else 0 :=
          Finset.sum_le_sum hinner
      _ = (activeK.card : ℝ≥0∞) * ENNReal.ofReal ((40 * (10 : ℝ) ^ L + 1) ^ (n + 1)) := by
          rw [← Finset.sum_filter]
          have hfilt : (Finset.range K_max).filter (fun k ↦ k ∈ activeK) = activeK := by
            ext k
            simp only [Finset.mem_filter, and_iff_right_iff_imp]
            intro hk; exact (Finset.mem_filter.mp hk).1
          rw [hfilt, Finset.sum_const, nsmul_eq_mul]
      _ ≤ ENNReal.ofReal ((L : ℝ) + (M : ℝ) + 3) *
            ENNReal.ofReal ((40 * (10 : ℝ) ^ L + 1) ^ (n + 1)) := by
          gcongr
          rw [← ENNReal.ofReal_natCast]
          exact ENNReal.ofReal_le_ofReal (by exact_mod_cast hcard_K)
      _ = ENNReal.ofReal (((L : ℝ) + (M : ℝ) + 3) * (40 * (10 : ℝ) ^ L + 1) ^ (n + 1)) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
  · have h0 : Metric.infDist z E = 0 := le_antisymm (not_lt.mp hz) Metric.infDist_nonneg
    have hzero : ∀ k ∈ Finset.range K_max, ∀ x ∈ H.net k,
        (wideShellSet E x (tenScale k) L M).indicator (fun _ ↦ (1 : ℝ≥0∞)) z = 0 := by
      intro k _ x _
      have hnot : z ∉ wideShellSet E x (tenScale k) L M := by
        intro hm
        have hpos : 0 < tenScale M * tenScale k :=
          mul_pos (tenScale_pos M) (tenScale_pos k)
        linarith [hm.2]
      simp [hnot]
    rw [Finset.sum_eq_zero fun k hk ↦ Finset.sum_eq_zero fun x hx ↦ hzero k hk x hx]
    exact zero_le

/-- Explicit Carleson packing bound for bad wide-shell cubes inside `closedBall 0 4`. -/
noncomputable def wideShellPackConst (n : ℕ) (C C_Riesz η : ℝ) (L M : ℕ) : ℝ :=
  C * (2 : ℝ) ^ n / η * (((L : ℝ) + (M : ℝ) + 3) * (40 * (10 : ℝ) ^ L + 1) ^ (n + 1)) *
    (2 * C_Riesz * ((5 : ℝ) ^ (n + 1) * (2 : ℝ) ^ n * C * (4 : ℝ) ^ n) +
      2 * (((n : ℝ) + 2) * (4 / 3 : ℝ) ^ (n + 1) *
        (2 * (2 : ℝ) ^ n * ((5 : ℝ) ^ (n + 1) * (2 : ℝ) ^ n * C) / 4)) ^ 2 *
        (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)).toReal) *
    (20 * (10 : ℝ) ^ L + 4) ^ n

lemma wideShellPackConst_nonneg {C C_Riesz η : ℝ} (hC : 0 < C) (hCR : 0 < C_Riesz)
    (hη : 0 < η) (L M : ℕ) : 0 ≤ wideShellPackConst n C C_Riesz η L M := by
  dsimp only [wideShellPackConst]; positivity

/-- Carleson packing of bad wide-shell cubes inside `closedBall 0 4` for arbitrary `(L, M, η)`. -/
lemma sum_measure_badWideShell_le {C C_Riesz η : ℝ} (hn : 1 ≤ n) (hC_Riesz : 0 < C_Riesz)
    (hη : 0 < η) {E : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hE : IsADRegularSetWith n C E) (h0E : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈ E)
    (hdiam : ENNReal.ofReal 2 ≤ Metric.ediam E)
    (hRiesz : ∀ ⦃f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ⦄,
      MemLp f 2 (μH[n].restrict E) →
      ∫⁻ x in Eᶜ,
          ENNReal.ofReal (Metric.infDist x E *
            ‖fderiv ℝ (vectorRieszLayerPotential n E f) x‖ ^ 2) ∂volume ≤
        ENNReal.ofReal C_Riesz * ∫⁻ y in E, ENNReal.ofReal (f y ^ 2) ∂μH[n])
    {K : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hK : K = E ∩ Metric.closedBall 0 4)
    (H : NetHierarchy K) (L M K_max : ℕ) :
    ∑ k ∈ Finset.range K_max,
      ∑ x ∈ (H.net k).filter (fun x ↦
        @Decidable.decide (‖x‖ ≤ 3 ∧ η < wideShellEnergy n E x (tenScale k) L M)
          (Classical.propDecidable _)),
        μH[n] (H.cube k x) ≤
      ENNReal.ofReal (wideShellPackConst n C C_Riesz η L M) := by
  have hC : 0 < C := hE.pos_constant
  set R_big : ℝ := 20 * (10 : ℝ) ^ L + 4
  have hR_big : 0 < R_big := by positivity
  set g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ≥0∞ := fun z ↦
    ENNReal.ofReal (Metric.infDist z E * ‖rieszFieldGrad n (μH[n].restrict E) z‖ ^ 2)
  let badNet : ℕ → Finset (EuclideanSpace ℝ (Fin (n + 1))) := fun k ↦
    (H.net k).filter fun x ↦
      @Decidable.decide (‖x‖ ≤ 3 ∧ η < wideShellEnergy n E x (tenScale k) L M)
        (Classical.propDecidable _)
  have hshell_sub : ∀ k (x : EuclideanSpace ℝ (Fin (n + 1))), ‖x‖ ≤ 3 →
      wideShellSet E x (tenScale k) L M ⊆ Metric.ball 0 R_big ∩ Eᶜ := by
    intro k x hx3 z ⟨hzB, hzinf⟩
    have hsc : tenScale k ≤ 1 := by
      simpa [dyadicScale_zero] using dyadicScale_antitone (Nat.zero_le k)
    refine ⟨Metric.mem_ball.mpr ?_, ?_⟩
    · rw [dist_zero_right]
      have hd : dist z x < 20 * (10 : ℝ) ^ L * tenScale k := Metric.mem_ball.mp hzB
      have htri : ‖z‖ ≤ ‖x‖ + dist z x := by
        simpa [dist_eq_norm, norm_sub_rev] using norm_le_norm_add_norm_sub' z x
      have h1 : 20 * (10 : ℝ) ^ L * tenScale k ≤ 20 * (10 : ℝ) ^ L := by
        have : 0 ≤ 20 * (10 : ℝ) ^ L := by positivity
        nlinarith
      linarith
    · intro hzE
      have h0 : Metric.infDist z E = 0 := Metric.infDist_zero_of_mem hzE
      have hpos : 0 < tenScale M * tenScale k :=
        mul_pos (tenScale_pos M) (tenScale_pos k)
      linarith
  have hcarl := carleson_rieszFieldGrad_of_rieszBound hn hC_Riesz hE hRiesz h0E hR_big
  have hbad_term : ∀ k ∈ Finset.range K_max, ∀ x ∈ badNet k,
      μH[n] (H.cube k x) ≤
        ENNReal.ofReal (C * (2 : ℝ) ^ n / η) *
          ∫⁻ z in wideShellSet E x (tenScale k) L M, g z ∂volume := by
    intro k _ x hx
    obtain ⟨hx_net, hx_cond⟩ := Finset.mem_filter.mp hx
    have hcond : ‖x‖ ≤ 3 ∧ η < wideShellEnergy n E x (tenScale k) L M := by
      simpa using hx_cond
    have hupper := (H.hausdorffMeasure_cube_bounds hE hK hdiam k hx_net hcond.1).2
    have hsc_pos : 0 < tenScale k := tenScale_pos k
    have hscn_pos : 0 < (tenScale k) ^ n := pow_pos hsc_pos n
    have hshell_fin : (∫⁻ z in wideShellSet E x (tenScale k) L M, g z ∂volume) ≠ ⊤ :=
      ((lintegral_mono_set (hshell_sub k x hcond.1)).trans hcarl).trans_lt
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top) |>.ne
    have hreal_gt : η * (tenScale k) ^ n <
        (∫⁻ z in wideShellSet E x (tenScale k) L M, g z ∂volume).toReal := by
      have hEgt := hcond.2
      dsimp only [wideShellEnergy] at hEgt
      rw [Real.rpow_neg hsc_pos.le, Real.rpow_natCast] at hEgt
      have hmul := mul_lt_mul_of_pos_right hEgt hscn_pos
      have hcancel :
          ((tenScale k) ^ n)⁻¹ *
            (∫⁻ z in wideShellSet E x (tenScale k) L M, g z ∂volume).toReal *
            (tenScale k) ^ n =
          (∫⁻ z in wideShellSet E x (tenScale k) L M, g z ∂volume).toReal := by
        field_simp [hscn_pos.ne']
      exact hmul.trans_eq hcancel
    have hrn_le : (tenScale k) ^ n ≤
        η⁻¹ * (∫⁻ z in wideShellSet E x (tenScale k) L M, g z ∂volume).toReal := by
      have := mul_le_mul_of_nonneg_left hreal_gt.le (inv_nonneg.mpr hη.le)
      rwa [← mul_assoc, inv_mul_cancel₀ hη.ne', one_mul] at this
    calc μH[n] (H.cube k x)
        ≤ ENNReal.ofReal (C * (2 * tenScale k) ^ n) := hupper
      _ = ENNReal.ofReal (C * (2 : ℝ) ^ n * (tenScale k) ^ n) := by rw [mul_pow]; ring_nf
      _ ≤ ENNReal.ofReal (C * (2 : ℝ) ^ n *
            (η⁻¹ * (∫⁻ z in wideShellSet E x (tenScale k) L M, g z ∂volume).toReal)) := by
          exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hrn_le (by positivity))
      _ = ENNReal.ofReal (C * (2 : ℝ) ^ n / η) *
            ENNReal.ofReal (∫⁻ z in wideShellSet E x (tenScale k) L M, g z ∂volume).toReal := by
          rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
      _ = ENNReal.ofReal (C * (2 : ℝ) ^ n / η) *
            ∫⁻ z in wideShellSet E x (tenScale k) L M, g z ∂volume := by
          rw [ENNReal.ofReal_toReal hshell_fin]
  have hsum_le :
      ∑ k ∈ Finset.range K_max, ∑ x ∈ badNet k, μH[n] (H.cube k x) ≤
        ENNReal.ofReal (C * (2 : ℝ) ^ n / η) *
          ∑ k ∈ Finset.range K_max, ∑ x ∈ badNet k,
            ∫⁻ z in wideShellSet E x (tenScale k) L M, g z ∂volume := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun x hx ↦ hbad_term k hk x hx
  have hKE : K ⊆ E := by rw [hK]; exact Set.inter_subset_left
  have hoverlap :
      ∑ k ∈ Finset.range K_max, ∑ x ∈ badNet k,
          ∫⁻ z in wideShellSet E x (tenScale k) L M, g z ∂volume ≤
        ENNReal.ofReal (((L : ℝ) + (M : ℝ) + 3) * (40 * (10 : ℝ) ^ L + 1) ^ (n + 1)) *
          ∫⁻ z in Metric.ball 0 R_big ∩ Eᶜ, g z ∂volume := by
    have hind_eq : ∀ k (x : EuclideanSpace ℝ (Fin (n + 1))), x ∈ badNet k →
        ∫⁻ z in wideShellSet E x (tenScale k) L M, g z ∂volume =
          ∫⁻ z in Metric.ball 0 R_big ∩ Eᶜ,
            (wideShellSet E x (tenScale k) L M).indicator (fun _ ↦ (1 : ℝ≥0∞)) z * g z
              ∂volume := by
      intro k x hx
      have hx3 : ‖x‖ ≤ 3 := (by simpa using (Finset.mem_filter.mp hx).2 : ‖x‖ ≤ 3 ∧ _).1
      rw [← lintegral_indicator (measurableSet_wideShellSet E x (tenScale k) L M),
        ← lintegral_indicator (measurableSet_ball.inter hE.isClosed.isOpen_compl.measurableSet)]
      refine lintegral_congr fun z ↦ ?_
      by_cases hm : z ∈ wideShellSet E x (tenScale k) L M
      · rw [Set.indicator_of_mem hm, Set.indicator_of_mem (hshell_sub k x hx3 hm),
          Set.indicator_of_mem hm, one_mul]
      · by_cases hb : z ∈ Metric.ball 0 R_big ∩ Eᶜ
        · rw [Set.indicator_of_notMem hm, Set.indicator_of_mem hb,
            Set.indicator_of_notMem hm, zero_mul]
        · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem hb]
    have hg_meas : AEMeasurable g (volume.restrict (Metric.ball 0 R_big ∩ Eᶜ)) := by
      have hfg_cont : ContinuousOn (rieszFieldGrad n (μH[n].restrict E)) Eᶜ := fun w hw ↦ by
        obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp hE.isClosed.isOpen_compl w hw
        have hzero : (μH[n].restrict E) (Metric.ball w δ) = 0 := by
          have hdisj : Metric.ball w δ ∩ E = ∅ :=
            Set.eq_empty_iff_forall_notMem.mpr fun z ⟨hzB, hzE⟩ ↦ hsub hzB hzE
          rw [Measure.restrict_apply measurableSet_ball, hdisj, measure_empty]
        exact (continuousAt_rieszFieldGrad
          (hE.hasUpperGrowth_restrict hn) hδ hzero).continuousWithinAt
      have hg_cont : ContinuousOn g (Metric.ball 0 R_big ∩ Eᶜ) :=
        ENNReal.continuous_ofReal.comp_continuousOn
          ((Metric.continuous_infDist_pt E).continuousOn.mul
            (((hfg_cont.mono Set.inter_subset_right).norm).pow 2))
      exact hg_cont.aemeasurable
        (measurableSet_ball.inter hE.isClosed.isOpen_compl.measurableSet)
    have hterm_meas : ∀ k x,
        AEMeasurable (fun z ↦
          (wideShellSet E x (tenScale k) L M).indicator (fun _ ↦ (1 : ℝ≥0∞)) z * g z)
          (volume.restrict (Metric.ball 0 R_big ∩ Eᶜ)) := fun k x ↦
      (measurable_const.indicator
        (measurableSet_wideShellSet E x (tenScale k) L M)).aemeasurable.mul hg_meas
    calc ∑ k ∈ Finset.range K_max, ∑ x ∈ badNet k,
            ∫⁻ z in wideShellSet E x (tenScale k) L M, g z ∂volume
        = ∑ k ∈ Finset.range K_max, ∑ x ∈ badNet k,
            ∫⁻ z in Metric.ball 0 R_big ∩ Eᶜ,
              (wideShellSet E x (tenScale k) L M).indicator (fun _ ↦ (1 : ℝ≥0∞)) z * g z
                ∂volume :=
          Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun x hx ↦ hind_eq k x hx
      _ = ∫⁻ z in Metric.ball 0 R_big ∩ Eᶜ,
            (∑ k ∈ Finset.range K_max, ∑ x ∈ badNet k,
              (wideShellSet E x (tenScale k) L M).indicator (fun _ ↦ (1 : ℝ≥0∞)) z) * g z
              ∂volume := by
          simp_rw [Finset.sum_mul]
          rw [lintegral_finsetSum' _ (fun k _ ↦
            Finset.aemeasurable_fun_sum _ (fun x _ ↦ hterm_meas k x))]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [lintegral_finsetSum' _ (fun x _ ↦ hterm_meas k x)]
      _ ≤ ∫⁻ z in Metric.ball 0 R_big ∩ Eᶜ,
            ENNReal.ofReal (((L : ℝ) + (M : ℝ) + 3) * (40 * (10 : ℝ) ^ L + 1) ^ (n + 1)) * g z
              ∂volume := by
          refine lintegral_mono fun z ↦ mul_le_mul_left ?_ (g z)
          calc ∑ k ∈ Finset.range K_max, ∑ x ∈ badNet k,
                  (wideShellSet E x (tenScale k) L M).indicator (fun _ ↦ (1 : ℝ≥0∞)) z
              ≤ ∑ k ∈ Finset.range K_max, ∑ x ∈ H.net k,
                  (wideShellSet E x (tenScale k) L M).indicator (fun _ ↦ (1 : ℝ≥0∞)) z :=
                Finset.sum_le_sum fun k _ ↦
                  Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
            _ ≤ ENNReal.ofReal (((L : ℝ) + (M : ℝ) + 3) * (40 * (10 : ℝ) ^ L + 1) ^ (n + 1)) :=
                sum_indicator_wideShellSet_le H hKE L M K_max z
      _ = ENNReal.ofReal (((L : ℝ) + (M : ℝ) + 3) * (40 * (10 : ℝ) ^ L + 1) ^ (n + 1)) *
            ∫⁻ z in Metric.ball 0 R_big ∩ Eᶜ, g z ∂volume :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  calc ∑ k ∈ Finset.range K_max, ∑ x ∈ badNet k, μH[n] (H.cube k x)
      ≤ ENNReal.ofReal (C * (2 : ℝ) ^ n / η) *
          (ENNReal.ofReal (((L : ℝ) + (M : ℝ) + 3) * (40 * (10 : ℝ) ^ L + 1) ^ (n + 1)) *
            ∫⁻ z in Metric.ball 0 R_big ∩ Eᶜ, g z ∂volume) :=
        hsum_le.trans (mul_le_mul_right hoverlap _)
    _ ≤ ENNReal.ofReal (C * (2 : ℝ) ^ n / η) *
          (ENNReal.ofReal (((L : ℝ) + (M : ℝ) + 3) * (40 * (10 : ℝ) ^ L + 1) ^ (n + 1)) *
            (ENNReal.ofReal
              (2 * C_Riesz * ((5 : ℝ) ^ (n + 1) * (2 : ℝ) ^ n * C * (4 : ℝ) ^ n) +
                2 * (((n : ℝ) + 2) * (4 / 3 : ℝ) ^ (n + 1) *
                  (2 * (2 : ℝ) ^ n * ((5 : ℝ) ^ (n + 1) * (2 : ℝ) ^ n * C) / 4)) ^ 2 *
                  (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)).toReal) *
              ENNReal.ofReal (R_big ^ n))) := by
        gcongr
    _ = ENNReal.ofReal (wideShellPackConst n C C_Riesz η L M) := by
        dsimp only [wideShellPackConst, R_big]
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring

/-- Exact scale invariance of `wideShellEnergy` under translation and dilation. -/
lemma wideShellEnergy_rescale (E : Set (EuclideanSpace ℝ (Fin (n + 1))))
    (x₀ : EuclideanSpace ℝ (Fin (n + 1))) {r : ℝ} (hr : 0 < r) (L M : ℕ) :
    let E' : Set (EuclideanSpace ℝ (Fin (n + 1))) := (fun y ↦ r⁻¹ • (y - x₀)) '' E
    let μ' : Measure (EuclideanSpace ℝ (Fin (n + 1))) :=
      rescaleMeasure n x₀ r (μH[n].restrict E)
    wideShellEnergy n E x₀ r L M =
      (∫⁻ w in wideShellSet E' 0 1 L M,
        ENNReal.ofReal (Metric.infDist w E' * ‖rieszFieldGrad n μ' w‖ ^ 2) ∂volume).toReal := by
  intro E' μ'
  have hinf_scale : ∀ w : EuclideanSpace ℝ (Fin (n + 1)),
      Metric.infDist (x₀ + r • w) E = r * Metric.infDist w E' := fun w ↦ by
    by_cases hEne : E.Nonempty
    · have hE'ne : E'.Nonempty := hEne.image _
      have hdist_eq : ∀ y : EuclideanSpace ℝ (Fin (n + 1)),
          dist (x₀ + r • w) y = r * dist w (r⁻¹ • (y - x₀)) := fun y ↦ by
        rw [dist_eq_norm, dist_eq_norm]
        have hsub : x₀ + r • w - y = r • (w - r⁻¹ • (y - x₀)) := by
          rw [smul_sub, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]; abel
        rw [hsub, norm_smul, Real.norm_of_nonneg hr.le]
      refine le_antisymm ?_ ?_
      · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        obtain ⟨u, huE', hu_lt⟩ := (Metric.infDist_lt_iff hE'ne).mp
          (lt_add_of_pos_right (Metric.infDist w E') (div_pos hε hr))
        obtain ⟨y, hyE, rfl⟩ := huE'
        calc Metric.infDist (x₀ + r • w) E ≤ dist (x₀ + r • w) y :=
              Metric.infDist_le_dist_of_mem hyE
          _ = r * dist w (r⁻¹ • (y - x₀)) := hdist_eq y
          _ ≤ r * (Metric.infDist w E' + ε / r) := mul_le_mul_of_nonneg_left hu_lt.le hr.le
          _ = r * Metric.infDist w E' + ε := by field_simp [hr.ne']
      · rw [← le_div_iff₀' hr]
        refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        obtain ⟨y, hyE, hy_lt⟩ := (Metric.infDist_lt_iff hEne).mp
          (lt_add_of_pos_right (Metric.infDist (x₀ + r • w) E) (mul_pos hr hε))
        have huE' : r⁻¹ • (y - x₀) ∈ E' := ⟨y, hyE, rfl⟩
        calc Metric.infDist w E' ≤ dist w (r⁻¹ • (y - x₀)) := Metric.infDist_le_dist_of_mem huE'
          _ = dist (x₀ + r • w) y / r := by rw [hdist_eq y]; field_simp [hr.ne']
          _ ≤ (Metric.infDist (x₀ + r • w) E + r * ε) / r :=
              div_le_div_of_nonneg_right hy_lt.le hr.le
          _ = Metric.infDist (x₀ + r • w) E / r + ε := by field_simp [hr.ne']
    · have hE0 : E = ∅ := Set.not_nonempty_iff_eq_empty.mp hEne
      have hE'0 : E' = ∅ := by simp [E', hE0]
      simp [hE0, hE'0]
  let T : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) := fun w ↦ x₀ + r • w
  have hT_pre : T ⁻¹' wideShellSet E x₀ r L M = wideShellSet E' 0 1 L M := by
    ext w
    simp only [Set.mem_preimage, mem_wideShellSet_iff, Metric.mem_ball, dist_eq_norm,
      sub_zero, mul_one, T, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le,
      hinf_scale w]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by nlinarith, by nlinarith⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by nlinarith, by nlinarith⟩
  have hmap_vol : Measure.map T volume =
      ENNReal.ofReal (r ^ (-((n : ℝ) + 1))) •
        (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) := by
    have hsmul : Measure.map (fun w : EuclideanSpace ℝ (Fin (n + 1)) ↦ r • w) volume =
        ENNReal.ofReal |(r ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))))⁻¹| •
          (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) :=
      Measure.map_addHaar_smul volume hr.ne'
    have hcomp : T = (fun z ↦ x₀ + z) ∘ (fun w ↦ r • w) := rfl
    rw [hcomp, ← Measure.map_map (measurable_const_add x₀) (measurable_const_smul r),
      hsmul, Measure.map_smul, map_add_left_eq_self]
    · congr 2
      rw [finrank_euclideanSpace_fin, abs_of_pos (inv_pos.mpr (pow_pos hr _)),
        ← Real.rpow_natCast, ← Real.rpow_neg hr.le]
      push_cast; rfl
    · exact (measurable_const_add x₀).aemeasurable
  have hT_emb : MeasurableEmbedding T :=
    { injective := fun a b hab ↦ smul_right_injective _ hr.ne' (add_left_cancel hab)
      measurable := measurable_const.add (measurable_id.const_smul r)
      measurableSet_image' := fun s hs ↦ by
        let e : EuclideanSpace ℝ (Fin (n + 1)) ≃ᵐ EuclideanSpace ℝ (Fin (n + 1)) :=
          { toFun := T
            invFun := fun y ↦ r⁻¹ • (y - x₀)
            left_inv := fun w ↦ by simp [T, smul_smul, inv_mul_cancel₀ hr.ne']
            right_inv := fun y ↦ by simp [T, smul_smul, mul_inv_cancel₀ hr.ne']
            measurable_toFun := measurable_const.add (measurable_id.const_smul r)
            measurable_invFun := (measurable_id.sub measurable_const).const_smul r⁻¹ }
        exact e.measurableSet_image.mpr hs }
  have hlin : ∫⁻ z in wideShellSet E x₀ r L M,
        ENNReal.ofReal (Metric.infDist z E * ‖rieszFieldGrad n (μH[n].restrict E) z‖ ^ 2) ∂volume =
      ENNReal.ofReal (r ^ (n : ℝ)) * ∫⁻ w in wideShellSet E' 0 1 L M,
        ENNReal.ofReal (Metric.infDist w E' * ‖rieszFieldGrad n μ' w‖ ^ 2) ∂volume := by
    rw [← lintegral_indicator (measurableSet_wideShellSet E x₀ r L M)]
    have hmap_int := hT_emb.lintegral_map (μ := volume)
      ((wideShellSet E x₀ r L M).indicator fun z ↦
        ENNReal.ofReal (Metric.infDist z E * ‖rieszFieldGrad n (μH[n].restrict E) z‖ ^ 2))
    rw [hmap_vol, lintegral_smul_measure, smul_eq_mul] at hmap_int
    have hmul := congr_arg (ENNReal.ofReal (r ^ ((n : ℝ) + 1)) * ·) hmap_int
    simp only [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _),
      ← Real.rpow_add hr, add_neg_cancel, Real.rpow_zero, ENNReal.ofReal_one, one_mul] at hmul
    rw [hmul, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_indicator (measurableSet_wideShellSet E' 0 1 L M),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun w ↦ ?_
    have hmem_iff : T w ∈ wideShellSet E x₀ r L M ↔ w ∈ wideShellSet E' 0 1 L M := by
      rw [← Set.mem_preimage, hT_pre]
    by_cases hw : w ∈ wideShellSet E' 0 1 L M
    · rw [Set.indicator_of_mem (hmem_iff.mpr hw), Set.indicator_of_mem hw,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _),
        ← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _)]
      congr 1
      have hg : ‖rieszFieldGrad n μ' w‖ = r * ‖rieszFieldGrad n (μH[n].restrict E) (T w)‖ := by
        dsimp only [μ', T]
        rw [rieszFieldGrad_rescaleMeasure x₀ hr (μH[n].restrict E) w, norm_smul,
          Real.norm_of_nonneg hr.le]
      rw [hinf_scale w, hg]
      have hpow : r ^ ((n : ℝ) + 1) = r ^ (n : ℝ) * r := by rw [Real.rpow_add hr, Real.rpow_one]
      rw [hpow]; ring
    · rw [Set.indicator_of_notMem (mt hmem_iff.mp hw), Set.indicator_of_notMem hw, mul_zero,
        mul_zero]
  dsimp only [wideShellEnergy]
  rw [hlin, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg hr.le _), ← mul_assoc,
    ← Real.rpow_add hr, neg_add_cancel, Real.rpow_zero, one_mul]

end WideShellPacking

section LocalADRCompactness

lemma HasUpperGrowth.isLocallyFiniteMeasure {A : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))} (hμ : HasUpperGrowth n A μ) :
    IsLocallyFiniteMeasure μ :=
  ⟨fun x ↦ ⟨Metric.ball x 1, Metric.ball_mem_nhds x one_pos,
    (hμ.2 x 1 one_pos).trans_lt ENNReal.ofReal_lt_top⟩⟩

/-- A measure `μ` supported on a closed set `E` with `0 ∈ E` is locally `(n, C)`-ADR up to scale
`R_max`: lower bound holds on `0 < r ≤ R_max` and upper bound holds globally for all `r > 0`. -/
def IsLocalADRMeasureWith (n : ℕ) (C R_max : ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin (n + 1))))
    (E : Set (EuclideanSpace ℝ (Fin (n + 1)))) : Prop :=
  0 < C ∧ 0 < R_max ∧ IsClosed E ∧ (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈ E ∧ μ Eᶜ = 0 ∧
    (∀ x ∈ E, ∀ r : ℝ, 0 < r → r ≤ R_max →
      ENNReal.ofReal (C⁻¹ * r ^ n) ≤ μ (Metric.ball x r)) ∧
    (∀ x ∈ E, ∀ r : ℝ, 0 < r → μ (Metric.ball x r) ≤ ENNReal.ofReal (C * r ^ n))

lemma IsLocalADRMeasureWith.C_pos {C R_max : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))}
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (h : IsLocalADRMeasureWith n C R_max μ E) :
    0 < C := h.1

lemma IsLocalADRMeasureWith.isClosed {C R_max : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))}
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (h : IsLocalADRMeasureWith n C R_max μ E) :
    IsClosed E := h.2.2.1

lemma IsLocalADRMeasureWith.zero_mem {C R_max : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))}
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (h : IsLocalADRMeasureWith n C R_max μ E) :
    (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈ E := h.2.2.2.1

lemma IsLocalADRMeasureWith.measure_compl {C R_max : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))}
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (h : IsLocalADRMeasureWith n C R_max μ E) :
    μ Eᶜ = 0 := h.2.2.2.2.1

lemma IsLocalADRMeasureWith.hasUpperGrowth {C R_max : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))}
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (h : IsLocalADRMeasureWith n C R_max μ E) :
    HasUpperGrowth n ((2 : ℝ) ^ n * C) μ := by
  refine ⟨by have := h.C_pos; positivity, fun x r hr ↦ ?_⟩
  by_cases hne : (Metric.ball x r ∩ E).Nonempty
  · obtain ⟨y, hyB, hyE⟩ := hne
    have hsub : Metric.ball x r ∩ E ⊆ Metric.ball y (2 * r) := fun z ⟨hzB, _⟩ ↦ by
      rw [Metric.mem_ball] at hyB hzB ⊢
      linarith [dist_triangle_right z y x]
    calc μ (Metric.ball x r)
        = μ (Metric.ball x r ∩ E) + μ (Metric.ball x r \ E) := by
            rw [← measure_union (disjoint_sdiff_self_right.mono_left inter_subset_right)
              (measurableSet_ball.diff h.isClosed.measurableSet), inter_union_sdiff]
      _ = μ (Metric.ball x r ∩ E) := by
            rw [measure_mono_null (Set.sdiff_subset_compl (Metric.ball x r) E) h.measure_compl,
              add_zero]
      _ ≤ μ (Metric.ball y (2 * r)) := measure_mono hsub
      _ ≤ ENNReal.ofReal (C * (2 * r) ^ n) := h.2.2.2.2.2.2 y hyE (2 * r) (by positivity)
      _ = ENNReal.ofReal ((2 : ℝ) ^ n * C * r ^ n) := by congr 1; ring
  · have hsub : Metric.ball x r ⊆ Eᶜ := fun z hz hzE ↦ hne ⟨z, hz, hzE⟩
    rw [measure_mono_null hsub h.measure_compl]; exact bot_le

/-- Rescaling an `(n, C)`-AD-regular set `E` around `(x₀, r)` with `R_max * r ≤ ediam E` produces
a locally `(n, C_loc)`-ADR measure up to scale `R_max`. -/
lemma isLocalADRMeasureWith_rescale {C R_max : ℝ} (hn : 1 ≤ n) (hR_max : 0 < R_max)
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hE : IsADRegularSetWith n C E)
    {x₀ : EuclideanSpace ℝ (Fin (n + 1))} (hx₀ : x₀ ∈ E) {r : ℝ} (hr : 0 < r)
    (hdiam : ENNReal.ofReal (R_max * r) ≤ Metric.ediam E) :
    IsLocalADRMeasureWith n ((5 : ℝ) ^ (n + 1) * (2 : ℝ) ^ n * C) R_max
      (rescaleMeasure n x₀ r (μH[n].restrict E))
      ((fun y ↦ r⁻¹ • (y - x₀)) '' E) := by
  have hC : 0 < C := hE.pos_constant
  set C_g : ℝ := (5 : ℝ) ^ (n + 1) * (2 : ℝ) ^ n * C
  have hC_le : C ≤ C_g := by
    dsimp only [C_g]
    have h1 : (1 : ℝ) ≤ (5 : ℝ) ^ (n + 1) := one_le_pow₀ (by norm_num)
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    have h12 : (1 : ℝ) ≤ (5 : ℝ) ^ (n + 1) * (2 : ℝ) ^ n := one_le_mul_of_one_le_of_one_le h1 h2
    nlinarith
  let e : EuclideanSpace ℝ (Fin (n + 1)) ≃ₜ EuclideanSpace ℝ (Fin (n + 1)) :=
    { toFun := fun y ↦ r⁻¹ • (y - x₀)
      invFun := fun w ↦ x₀ + r • w
      left_inv := fun y ↦ by simp [smul_smul, mul_inv_cancel₀ hr.ne']
      right_inv := fun w ↦ by simp [smul_smul, inv_mul_cancel₀ hr.ne']
      continuous_toFun := (continuous_id.sub continuous_const).const_smul r⁻¹
      continuous_invFun := continuous_const.add (continuous_id.const_smul r) }
  have hmeas_ball : ∀ (w : EuclideanSpace ℝ (Fin (n + 1))) (ρ : ℝ),
      rescaleMeasure n x₀ r (μH[n].restrict E) (Metric.ball w ρ) =
        ENNReal.ofReal (r ^ (-(n : ℝ))) *
          (μH[n].restrict E) (Metric.ball (x₀ + r • w) (r * ρ)) := fun w ρ ↦
    rescaleMeasure_ball x₀ hr (μH[n].restrict E) w ρ
  refine ⟨by positivity, hR_max, e.isClosed_image.mpr hE.isClosed, ⟨x₀, hx₀, by simp⟩, ?_, ?_, ?_⟩
  · have hcomp_m : MeasurableSet (((fun y ↦ r⁻¹ • (y - x₀)) '' E)ᶜ) :=
      (e.isClosed_image.mpr hE.isClosed).isOpen_compl.measurableSet
    rw [rescaleMeasure_apply x₀ hr (μH[n].restrict E) hcomp_m]
    have himg : (fun y ↦ x₀ + r • y) '' ((fun y ↦ r⁻¹ • (y - x₀)) '' E)ᶜ = Eᶜ := by
      ext y; simp only [Set.mem_image, Set.mem_compl_iff]
      constructor
      · rintro ⟨w, hw, rfl⟩ hmem
        exact hw ⟨x₀ + r • w, hmem, by simp [smul_smul, inv_mul_cancel₀ hr.ne']⟩
      · intro hy
        refine ⟨r⁻¹ • (y - x₀), fun ⟨z, hzE, hz⟩ ↦ ?_, by
          simp [smul_smul, mul_inv_cancel₀ hr.ne']⟩
        have hEq : z = y := e.injective hz
        exact hy (hEq ▸ hzE)
    rw [himg, Measure.restrict_apply hE.isClosed.isOpen_compl.measurableSet, Set.compl_inter_self,
      measure_empty, mul_zero]
  · intro w hw ρ hρ hρ_le
    obtain ⟨y, hyE, rfl⟩ := hw
    have hy_eq : x₀ + r • (r⁻¹ • (y - x₀)) = y := by
      rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]; abel
    rw [hmeas_ball, hy_eq, Measure.restrict_apply measurableSet_ball]
    have hrρ_le : ENNReal.ofReal (r * ρ) ≤ Metric.ediam E :=
      (ENNReal.ofReal_le_ofReal (by nlinarith)).trans hdiam
    have hlo := hE.lower_bound hyE (mul_pos hr hρ) hrρ_le
    have hinv_le : C_g⁻¹ ≤ C⁻¹ := inv_anti₀ hC hC_le
    calc ENNReal.ofReal (C_g⁻¹ * ρ ^ n)
        ≤ ENNReal.ofReal (C⁻¹ * ρ ^ n) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hinv_le (by positivity))
      _ = ENNReal.ofReal (r ^ (-(n : ℝ))) * ENNReal.ofReal (C⁻¹ * (r * ρ) ^ n) := by
          rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _)]
          congr 1
          rw [mul_pow, Real.rpow_neg hr.le, Real.rpow_natCast]
          field_simp [hr.ne']
      _ ≤ ENNReal.ofReal (r ^ (-(n : ℝ))) * μH[n] (Metric.ball y (r * ρ) ∩ E) := by
          gcongr; rwa [Set.inter_comm]
  · intro w _ ρ hρ
    rw [hmeas_ball]
    have hup := (hE.hasUpperGrowth_restrict hn).2 (x₀ + r • w) (r * ρ) (mul_pos hr hρ)
    calc ENNReal.ofReal (r ^ (-(n : ℝ))) *
            (μH[n].restrict E) (Metric.ball (x₀ + r • w) (r * ρ))
        ≤ ENNReal.ofReal (r ^ (-(n : ℝ))) * ENNReal.ofReal (C_g * (r * ρ) ^ n) := by gcongr
      _ = ENNReal.ofReal (C_g * ρ ^ n) := by
          rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _)]
          congr 1
          rw [mul_pow, Real.rpow_neg hr.le, Real.rpow_natCast]
          field_simp [hr.ne']

/-- Strictly positive integrable weight `(1 + ‖x‖^2)^{-(n+1)}` for one-shot Prokhorov compactness
of `n`-dimensional ADR measures in `ℝ^{n+1}`. -/
noncomputable def adrWeight (n : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
  (1 + ‖x‖ ^ 2) ^ (-((n : ℝ) + 1))

lemma adrWeight_pos (n : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) : 0 < adrWeight n x :=
  Real.rpow_pos_of_pos (by positivity) _

lemma adrWeight_le_one (n : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) : adrWeight n x ≤ 1 := by
  dsimp only [adrWeight]
  have hge : (1 : ℝ) ≤ 1 + ‖x‖ ^ 2 := by nlinarith [sq_nonneg ‖x‖]
  rw [Real.rpow_neg (by positivity)]
  exact inv_le_one_of_one_le₀ (Real.one_le_rpow hge (by positivity))

lemma continuous_adrWeight (n : ℕ) : Continuous (adrWeight n) :=
  (continuous_const.add (continuous_norm.pow 2)).rpow_const fun x ↦
    Or.inl (by positivity : (1 + ‖x‖ ^ 2 : ℝ) ≠ 0)

lemma adrWeight_mul_inv (n : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    adrWeight n x * (1 + ‖x‖ ^ 2) ^ (n + 1) = 1 := by
  dsimp only [adrWeight]
  have hpos : (0 : ℝ) < 1 + ‖x‖ ^ 2 := by positivity
  rw [Real.rpow_neg hpos.le, ← Real.rpow_natCast (1 + ‖x‖ ^ 2) (n + 1)]
  push_cast
  exact inv_mul_cancel₀ (Real.rpow_pos_of_pos hpos _).ne'

/-- Uniform total-mass and tail bounds for the weighted measure `adrWeight n · μ`. -/
lemma weighted_mass_and_tail_bounds {C R_max : ℝ} (hR1 : 1 ≤ R_max)
    {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))}
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hloc : IsLocalADRMeasureWith n C R_max μ E) :
    let ν := μ.withDensity (fun x ↦ ENNReal.ofReal (adrWeight n x))
    ENNReal.ofReal ((2 : ℝ) ^ (-(n + 1 : ℝ)) * C⁻¹) ≤ ν Set.univ ∧
    ν Set.univ ≤ ENNReal.ofReal (C + 2 * (2 : ℝ) ^ n * ((2 : ℝ) ^ n * C)) ∧
    ∀ R : ℝ, 1 ≤ R →
      ν (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) R)ᶜ ≤
        ENNReal.ofReal (2 * (2 : ℝ) ^ n * ((2 : ℝ) ^ n * C) * R⁻¹) := by
  intro ν
  have hC : 0 < C := hloc.C_pos
  have hμ : HasUpperGrowth n ((2 : ℝ) ^ n * C) μ := hloc.hasUpperGrowth
  have hw_meas : Measurable (fun x ↦ ENNReal.ofReal (adrWeight n x)) :=
    ENNReal.measurable_ofReal.comp (continuous_adrWeight n).measurable
  have htail : ∀ R : ℝ, 1 ≤ R →
      ν (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R)ᶜ ≤
        ENNReal.ofReal (2 * (2 : ℝ) ^ n * ((2 : ℝ) ^ n * C) * R⁻¹) := fun R hR ↦ by
    rw [withDensity_apply _ measurableSet_ball.compl]
    have hpt : ∀ y ∈ (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R)ᶜ,
        ENNReal.ofReal (adrWeight n y) ≤
          ENNReal.ofReal (‖(0 : EuclideanSpace ℝ (Fin (n + 1))) - y‖ ^ (-(n : ℝ) - 1)) := by
      intro y hy
      rw [Set.mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] at hy
      have hy1 : 1 ≤ ‖y‖ := hR.trans hy
      refine ENNReal.ofReal_le_ofReal ?_
      rw [zero_sub, norm_neg]
      dsimp only [adrWeight]
      have h1 : ‖y‖ ≤ 1 + ‖y‖ ^ 2 := by nlinarith [sq_nonneg (‖y‖ - 1)]
      rw [show -(n : ℝ) - 1 = -((n : ℝ) + 1) by ring, Real.rpow_neg (by positivity),
        Real.rpow_neg (by positivity)]
      exact inv_anti₀ (Real.rpow_pos_of_pos (by linarith) _)
        (Real.rpow_le_rpow (by linarith) h1 (by positivity))
    calc ∫⁻ y in (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R)ᶜ,
            ENNReal.ofReal (adrWeight n y) ∂μ
        ≤ ∫⁻ y in (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R)ᶜ,
            ENNReal.ofReal (‖(0 : EuclideanSpace ℝ (Fin (n + 1))) - y‖ ^ (-(n : ℝ) - 1)) ∂μ :=
          setLIntegral_mono' measurableSet_ball.compl hpt
      _ ≤ ENNReal.ofReal (2 * (2 : ℝ) ^ n * ((2 : ℝ) ^ n * C) * R⁻¹) :=
          setLIntegral_rpow_neg_succ_le hμ 0 (by linarith)
  refine ⟨?_, ?_, fun R hR ↦ (measure_mono (Set.compl_subset_compl.mpr
    Metric.ball_subset_closedBall)).trans (htail R hR)⟩
  · calc ENNReal.ofReal ((2 : ℝ) ^ (-(n + 1 : ℝ)) * C⁻¹)
        = ENNReal.ofReal ((2 : ℝ) ^ (-((n : ℝ) + 1))) * ENNReal.ofReal (C⁻¹ * (1 : ℝ) ^ n) := by
            rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _)]; congr 1
            rw [one_pow, mul_one]
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (-((n : ℝ) + 1))) * μ (Metric.ball 0 1) := by
            gcongr; exact hloc.2.2.2.2.2.1 0 hloc.zero_mem 1 one_pos hR1
      _ = ∫⁻ _ in Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
            ENNReal.ofReal ((2 : ℝ) ^ (-((n : ℝ) + 1))) ∂μ := by
            rw [setLIntegral_const]
      _ ≤ ∫⁻ x in Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
            ENNReal.ofReal (adrWeight n x) ∂μ := by
            refine setLIntegral_mono' measurableSet_ball fun x hx ↦ ENNReal.ofReal_le_ofReal ?_
            rw [Metric.mem_ball, dist_zero_right] at hx
            dsimp only [adrWeight]
            have hx_pos : (0 : ℝ) < 1 + ‖x‖ ^ 2 := by positivity
            have hle2 : 1 + ‖x‖ ^ 2 ≤ (2 : ℝ) := by nlinarith [norm_nonneg x]
            rw [Real.rpow_neg hx_pos.le, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
            exact inv_anti₀ (Real.rpow_pos_of_pos hx_pos _)
              (Real.rpow_le_rpow hx_pos.le hle2 (by positivity))
      _ = ν (Metric.ball 0 1) := (withDensity_apply _ measurableSet_ball).symm
      _ ≤ ν Set.univ := measure_mono (Set.subset_univ _)
  · have hsplit : ν Set.univ = ν (Metric.ball 0 1) + ν (Metric.ball 0 1)ᶜ := by
      rw [← measure_union disjoint_compl_right measurableSet_ball.compl, Set.union_compl_self]
    rw [hsplit]
    have hball : ν (Metric.ball 0 1) ≤ ENNReal.ofReal C := by
      rw [withDensity_apply _ measurableSet_ball]
      calc ∫⁻ x in Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
              ENNReal.ofReal (adrWeight n x) ∂μ
          ≤ ∫⁻ _ in Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, (1 : ℝ≥0∞) ∂μ :=
            setLIntegral_mono' measurableSet_ball fun x _ ↦
              (ENNReal.ofReal_le_ofReal (adrWeight_le_one n x)).trans_eq ENNReal.ofReal_one
        _ = μ (Metric.ball 0 1) := by rw [setLIntegral_const, one_mul]
        _ ≤ ENNReal.ofReal (C * (1 : ℝ) ^ n) := hloc.2.2.2.2.2.2 0 hloc.zero_mem 1 one_pos
        _ = ENNReal.ofReal C := by rw [one_pow, mul_one]
    have h1 := htail 1 le_rfl
    rw [inv_one, mul_one] at h1
    exact (add_le_add hball h1).trans_eq (ENNReal.ofReal_add hC.le (by positivity)).symm

/-- Continuous radial cutoff `0 ≤ χ ≤ 1` equal to `1` on `closedBall x r` and `0` outside
`ball x (r + δ)` (elementary piecewise-linear construction). -/
noncomputable def radialCutoff (x : EuclideanSpace ℝ (Fin (n + 1))) (r δ : ℝ) :
    EuclideanSpace ℝ (Fin (n + 1)) → ℝ :=
  fun y ↦ max 0 (min 1 ((r + δ - dist y x) / δ))

lemma continuous_radialCutoff (x : EuclideanSpace ℝ (Fin (n + 1))) (r δ : ℝ) :
    Continuous (radialCutoff x r δ) :=
  continuous_const.max (continuous_const.min
    (((continuous_const.sub (continuous_id.dist continuous_const)).div_const δ)))

lemma radialCutoff_nonneg (x : EuclideanSpace ℝ (Fin (n + 1))) (r δ : ℝ) (y) :
    0 ≤ radialCutoff x r δ y := le_max_left _ _

lemma radialCutoff_le_one (x : EuclideanSpace ℝ (Fin (n + 1))) (r δ : ℝ) (y) :
    radialCutoff x r δ y ≤ 1 := max_le zero_le_one (min_le_left _ _)

lemma radialCutoff_eq_one_of_mem_closedBall {x y : EuclideanSpace ℝ (Fin (n + 1))}
    {r δ : ℝ} (hδ : 0 < δ) (hy : y ∈ Metric.closedBall x r) :
    radialCutoff x r δ y = 1 := by
  rw [Metric.mem_closedBall] at hy
  have hge : 1 ≤ (r + δ - dist y x) / δ := (one_le_div hδ).mpr (by linarith)
  simp [radialCutoff, min_eq_left hge]

lemma radialCutoff_eq_zero_of_notMem_ball {x y : EuclideanSpace ℝ (Fin (n + 1))}
    {r δ : ℝ} (hδ : 0 < δ) (hy : y ∉ Metric.ball x (r + δ)) :
    radialCutoff x r δ y = 0 := by
  rw [Metric.mem_ball, not_lt] at hy
  have hle : (r + δ - dist y x) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
  simp [radialCutoff, min_eq_right (hle.trans zero_le_one), max_eq_left hle]

lemma hasCompactSupport_radialCutoff (x : EuclideanSpace ℝ (Fin (n + 1))) {r δ : ℝ}
    (hδ : 0 < δ) : HasCompactSupport (radialCutoff x r δ) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x (r + δ)) fun y hy ↦
    Metric.ball_subset_closedBall (by
      by_contra hnot
      exact hy (radialCutoff_eq_zero_of_notMem_ball hδ hnot))

/-- **One-shot weighted Prokhorov weak-* compactness for locally `(n, C)`-ADR sequences**:
given `(μ_k, E_k)` with `IsLocalADRMeasureWith n C (R k) (μ k) (E k)` and `1 ≤ R k → ∞`,
there exists a strictly increasing subsequence `φ`, a Radon measure `μ_inf`, and a closed set
`E_inf` with `0 ∈ E_inf` and `IsADRMeasureWith n (4^n C) μ_inf E_inf` with weak-* convergence on
`C_c(ℝ^{n+1})`, local Hausdorff convergence on every `closedBall 0 ρ`, and pointwise `infDist`
convergence. -/
theorem exists_subseq_weak_adr_limit {C : ℝ}
    {R : ℕ → ℝ} (hR1 : ∀ k, 1 ≤ R k) (hR_top : Tendsto R atTop atTop)
    {μ : ℕ → Measure (EuclideanSpace ℝ (Fin (n + 1)))}
    {E : ℕ → Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hloc : ∀ k, IsLocalADRMeasureWith n C (R k) (μ k) (E k)) :
    ∃ (φ : ℕ → ℕ) (μ_inf : Measure (EuclideanSpace ℝ (Fin (n + 1))))
      (E_inf : Set (EuclideanSpace ℝ (Fin (n + 1)))),
      StrictMono φ ∧
      (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈ E_inf ∧
      IsADRMeasureWith n ((4 : ℝ) ^ n * C) μ_inf E_inf ∧
      (∀ f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ, Continuous f → HasCompactSupport f →
        Tendsto (fun j ↦ ∫ x, f x ∂μ (φ j)) atTop (𝓝 (∫ x, f x ∂μ_inf))) ∧
      (∀ ρ > 0, ∀ δ > 0, ∀ᶠ j in atTop,
        E_inf ∩ Metric.closedBall 0 ρ ⊆ Metric.thickening δ (E (φ j)) ∧
        E (φ j) ∩ Metric.closedBall 0 ρ ⊆ Metric.thickening δ E_inf) ∧
      (∀ z : EuclideanSpace ℝ (Fin (n + 1)),
        Tendsto (fun j ↦ Metric.infDist z (E (φ j))) atTop (𝓝 (Metric.infDist z E_inf))) := by
  have hC : 0 < C := (hloc 0).C_pos
  set m_lo : ℝ := (2 : ℝ) ^ (-(n + 1 : ℝ)) * C⁻¹
  set m_hi : ℝ := C + 2 * (2 : ℝ) ^ n * ((2 : ℝ) ^ n * C)
  have hm_lo_pos : 0 < m_lo := by dsimp only [m_lo]; positivity
  let ν : ℕ → Measure (EuclideanSpace ℝ (Fin (n + 1))) :=
    fun k ↦ (μ k).withDensity (fun x ↦ ENNReal.ofReal (adrWeight n x))
  let m : ℕ → ℝ := fun k ↦ (ν k Set.univ).toReal
  have hm_bds : ∀ k, m_lo ≤ m k ∧ m k ≤ m_hi ∧ ν k Set.univ ≠ ⊤ := fun k ↦ by
    obtain ⟨h1, h2, _⟩ := weighted_mass_and_tail_bounds (hR1 k) (hloc k)
    have hfin : ν k Set.univ ≠ ⊤ := (h2.trans_lt ENNReal.ofReal_lt_top).ne
    refine ⟨?_, ?_, hfin⟩
    · have := ENNReal.toReal_mono hfin h1
      rwa [ENNReal.toReal_ofReal hm_lo_pos.le] at this
    · have := ENNReal.toReal_mono ENNReal.ofReal_ne_top h2
      rwa [ENNReal.toReal_ofReal (by positivity)] at this
  have hm_pos : ∀ k, 0 < m k := fun k ↦ hm_lo_pos.trans_le (hm_bds k).1
  let P : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin (n + 1))) := fun k ↦
    ⟨ENNReal.ofReal (m k)⁻¹ • ν k, ⟨by
      rw [smul_apply, smul_eq_mul, ← ENNReal.ofReal_toReal (hm_bds k).2.2,
        ← ENNReal.ofReal_mul (inv_nonneg.mpr (hm_pos k).le),
        inv_mul_cancel₀ (hm_pos k).ne', ENNReal.ofReal_one]⟩⟩
  have htight : IsTightMeasureSet {((q : ProbabilityMeasure (EuclideanSpace ℝ (Fin (n + 1)))) :
      Measure (EuclideanSpace ℝ (Fin (n + 1)))) | q ∈ Set.range P} := by
    refine isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr fun ε hε ↦ ?_
    by_cases htop : ε = ⊤
    · subst htop; exact ⟨∅, isCompact_empty, fun _ _ ↦ le_top⟩
    have hε_pos : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' htop
    set C_tail : ℝ := 2 * (2 : ℝ) ^ n * ((2 : ℝ) ^ n * C)
    set R0 : ℝ := max 1 (m_lo⁻¹ * C_tail / ε.toReal + 1)
    refine ⟨Metric.closedBall 0 R0, isCompact_closedBall 0 R0, ?_⟩
    rintro _ ⟨q, ⟨k, rfl⟩, rfl⟩
    have hR0_ge1 : 1 ≤ R0 := le_max_left _ _
    have hR0_pos : 0 < R0 := by linarith
    have ht := (weighted_mass_and_tail_bounds (hR1 k) (hloc k)).2.2 R0 hR0_ge1
    change (ENNReal.ofReal (m k)⁻¹ • ν k) (Metric.closedBall 0 R0)ᶜ ≤ ε
    rw [smul_apply, smul_eq_mul]
    calc ENNReal.ofReal (m k)⁻¹ * ν k (Metric.closedBall 0 R0)ᶜ
        ≤ ENNReal.ofReal (m k)⁻¹ * ENNReal.ofReal (C_tail * R0⁻¹) := by gcongr
      _ = ENNReal.ofReal ((m k)⁻¹ * C_tail * R0⁻¹) := by
          rw [← ENNReal.ofReal_mul (inv_nonneg.mpr (hm_pos k).le)]; congr 1; ring
      _ ≤ ENNReal.ofReal ε.toReal := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hmk : (m k)⁻¹ ≤ m_lo⁻¹ := inv_anti₀ hm_lo_pos (hm_bds k).1
          have h1 : (m k)⁻¹ * C_tail ≤ m_lo⁻¹ * C_tail :=
            mul_le_mul_of_nonneg_right hmk (by positivity)
          have h2 : m_lo⁻¹ * C_tail / ε.toReal ≤ R0 :=
            (le_add_of_nonneg_right zero_le_one).trans (le_max_right _ _)
          have h3 : m_lo⁻¹ * C_tail ≤ ε.toReal * R0 := by
            rw [div_le_iff₀ hε_pos] at h2; linarith
          calc (m k)⁻¹ * C_tail * R0⁻¹ ≤ m_lo⁻¹ * C_tail * R0⁻¹ :=
                mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr hR0_pos.le)
            _ ≤ (ε.toReal * R0) * R0⁻¹ :=
                mul_le_mul_of_nonneg_right h3 (inv_nonneg.mpr hR0_pos.le)
            _ = ε.toReal := by field_simp [hR0_pos.ne']
      _ = ε := ENNReal.ofReal_toReal htop
  have hcompP : IsCompact (closure (Set.range P)) :=
    isCompact_closure_of_isTightMeasureSet htight
  obtain ⟨P_inf, _, φ₁, hφ₁_mono, hP_lim₁⟩ :=
    hcompP.tendsto_subseq (fun k ↦ subset_closure ⟨k, rfl⟩)
  obtain ⟨m_inf, hm_mem, φ₂, hφ₂_mono, hm_lim⟩ :=
    (isCompact_Icc (a := m_lo) (b := m_hi)).tendsto_subseq
      (fun j ↦ ⟨(hm_bds (φ₁ j)).1, (hm_bds (φ₁ j)).2.1⟩)
  let φ : ℕ → ℕ := φ₁ ∘ φ₂
  have hφ_mono : StrictMono φ := hφ₁_mono.comp hφ₂_mono
  have hP_lim : Tendsto (fun j ↦ P (φ j)) atTop (𝓝 P_inf) := hP_lim₁.comp hφ₂_mono.tendsto_atTop
  have hm_inf_pos : 0 < m_inf := hm_lo_pos.trans_le hm_mem.1
  let μ_inf : Measure (EuclideanSpace ℝ (Fin (n + 1))) :=
    (ENNReal.ofReal m_inf • (P_inf : Measure (EuclideanSpace ℝ (Fin (n + 1))))).withDensity
      (fun x ↦ ENNReal.ofReal ((1 + ‖x‖ ^ 2) ^ (n + 1)))
  let E_inf : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
    {x | ∀ r > 0, 0 < μ_inf (Metric.ball x r)}
  -- Weak-* convergence on `C_c(ℝ^{n+1})`
  have hweak : ∀ f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ, Continuous f → HasCompactSupport f →
      Tendsto (fun j ↦ ∫ x, f x ∂μ (φ j)) atTop (𝓝 (∫ x, f x ∂μ_inf)) := by
    intro f hf_cont hf_cs
    let gfun : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun x ↦ f x * (1 + ‖x‖ ^ 2) ^ (n + 1)
    have hg_cont : Continuous gfun :=
      hf_cont.mul ((continuous_const.add (continuous_norm.pow 2)).pow (n + 1))
    have hg_cs : HasCompactSupport gfun := hf_cs.mul_right
    obtain ⟨M_g, hM_g⟩ := hg_cs.isCompact.exists_bound_of_continuousOn hg_cont.continuousOn
    have hM_nn : 0 ≤ max M_g 0 := le_max_right _ _
    have hg_bd : ∀ x, ‖gfun x‖ ≤ max M_g 0 := fun x ↦ by
      by_cases hx : x ∈ tsupport gfun
      · exact (hM_g x hx).trans (le_max_left _ _)
      · have h0 : gfun x = 0 := image_eq_zero_of_notMem_tsupport hx
        rw [h0, norm_zero]; exact hM_nn
    let g_bcf : BoundedContinuousFunction (EuclideanSpace ℝ (Fin (n + 1))) ℝ :=
      BoundedContinuousFunction.mkOfBound ⟨gfun, hg_cont⟩ (2 * max M_g 0) fun x y ↦ by
        rw [dist_eq_norm]
        calc ‖gfun x - gfun y‖ ≤ ‖gfun x‖ + ‖gfun y‖ := norm_sub_le _ _
          _ ≤ max M_g 0 + max M_g 0 := add_le_add (hg_bd x) (hg_bd y)
          _ = 2 * max M_g 0 := by ring
    have hg_lim := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hP_lim) g_bcf
    have hident_k : ∀ j, ∫ x, f x ∂μ (φ j) = m (φ j) * ∫ x, g_bcf x ∂(P (φ j) : Measure _) := by
      intro j
      change _ = m (φ j) * ∫ x, gfun x ∂(ENNReal.ofReal (m (φ j))⁻¹ • ν (φ j))
      rw [integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr (hm_pos (φ j)).le),
        smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (hm_pos (φ j)).ne', one_mul]
      dsimp only [ν]
      have hmeas_w : Measurable (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦
          ENNReal.ofReal (adrWeight n x)) :=
        ENNReal.measurable_ofReal.comp (continuous_adrWeight n).measurable
      rw [integral_withDensity_eq_integral_toReal_smul hmeas_w
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) gfun]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only [gfun]
      rw [ENNReal.toReal_ofReal (adrWeight_pos n x).le, smul_eq_mul]
      have h1 := adrWeight_mul_inv n x
      calc f x = 1 * f x := (one_mul _).symm
        _ = (adrWeight n x * (1 + ‖x‖ ^ 2) ^ (n + 1)) * f x := by rw [h1]
        _ = adrWeight n x * (f x * (1 + ‖x‖ ^ 2) ^ (n + 1)) := by ring
    have hident_inf : ∫ x, f x ∂μ_inf = m_inf * ∫ x, g_bcf x ∂(P_inf : Measure _) := by
      dsimp only [μ_inf]
      have hmeas_inv : Measurable (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦
          ENNReal.ofReal ((1 + ‖x‖ ^ 2) ^ (n + 1))) :=
        ENNReal.measurable_ofReal.comp
          ((continuous_const.add (continuous_norm.pow 2)).pow (n + 1)).measurable
      rw [integral_withDensity_eq_integral_toReal_smul hmeas_inv
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) f,
        integral_smul_measure, ENNReal.toReal_ofReal hm_inf_pos.le, smul_eq_mul]
      congr 1
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      change (ENNReal.ofReal ((1 + ‖x‖ ^ 2) ^ (n + 1))).toReal • f x = gfun x
      rw [ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
      dsimp only [gfun]; ring
    simp_rw [hident_k, hident_inf]
    exact hm_lim.mul hg_lim
  -- Equivalence of null sets between `μ_inf` and `P_inf`
  have hnull_iff : ∀ s : Set (EuclideanSpace ℝ (Fin (n + 1))), MeasurableSet s →
      (μ_inf s = 0 ↔ (P_inf : Measure _) s = 0) := fun s hs ↦ by
    dsimp only [μ_inf]
    have hmeas_inv : Measurable (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦
        ENNReal.ofReal ((1 + ‖x‖ ^ 2) ^ (n + 1))) :=
      ENNReal.measurable_ofReal.comp
        ((continuous_const.add (continuous_norm.pow 2)).pow (n + 1)).measurable
    rw [withDensity_apply _ hs, setLIntegral_eq_zero_iff hs hmeas_inv]
    have hpos_ae : ∀ x : EuclideanSpace ℝ (Fin (n + 1)),
        ENNReal.ofReal ((1 + ‖x‖ ^ 2) ^ (n + 1)) ≠ 0 := fun x ↦
      (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    constructor
    · intro h
      have h0 : (ENNReal.ofReal m_inf • (P_inf : Measure _)) s = 0 :=
        measure_mono_null (fun x (hx : x ∈ s) ↦
          show ¬ (x ∈ s → ENNReal.ofReal ((1 + ‖x‖ ^ 2) ^ (n + 1)) = 0) from
            fun h_imp ↦ hpos_ae x (h_imp hx)) (ae_iff.mp h)
      rw [smul_apply, smul_eq_mul, mul_eq_zero] at h0
      exact h0.resolve_left (ENNReal.ofReal_pos.mpr hm_inf_pos).ne'
    · intro h
      have h0 : (ENNReal.ofReal m_inf • (P_inf : Measure _)) s = 0 := by
        rw [smul_apply, smul_eq_mul, h, mul_zero]
      rw [ae_iff]
      refine measure_mono_null (fun x hx ↦ ?_) h0
      by_contra hxs
      exact hx fun h' ↦ (hxs h').elim
  -- Step 1: `E_inf` is closed and `μ_inf E_infᶜ = 0`
  have hE_closed : IsClosed E_inf := by
    rw [← isOpen_compl_iff, Metric.isOpen_iff]
    intro x hx
    have hzero : ∃ r > 0, μ_inf (Metric.ball x r) = 0 := by
      by_contra hall; push Not at hall
      exact hx fun r hr ↦ pos_iff_ne_zero.mpr (hall r hr)
    obtain ⟨r, hr, hball0⟩ := hzero
    refine ⟨r / 2, half_pos hr, fun y hy hyE ↦ ?_⟩
    have hsub : Metric.ball y (r / 2) ⊆ Metric.ball x r := fun z hz ↦ by
      rw [Metric.mem_ball] at hy hz ⊢; linarith [dist_triangle z y x]
    exact (hyE (r / 2) (half_pos hr)).ne' (measure_mono_null hsub hball0)
  have hμ_compl : μ_inf E_infᶜ = 0 := by
    have hopen : IsOpen E_infᶜ := hE_closed.isOpen_compl
    have hcov : ∀ x ∈ E_infᶜ, ∃ r > 0, Metric.ball x r ⊆ E_infᶜ ∧ μ_inf (Metric.ball x r) = 0 := by
      intro x hx
      have hzero : ∃ r > 0, μ_inf (Metric.ball x r) = 0 := by
        by_contra hall; push Not at hall
        exact hx fun r hr ↦ pos_iff_ne_zero.mpr (hall r hr)
      obtain ⟨r, hr, hball0⟩ := hzero
      obtain ⟨r', hr', hsub'⟩ := Metric.isOpen_iff.mp hopen x hx
      refine ⟨min r r', lt_min hr hr',
        (Metric.ball_subset_ball (min_le_right _ _)).trans hsub',
        measure_mono_null (Metric.ball_subset_ball (min_le_left _ _)) hball0⟩
    choose r hr hsub hnull using fun x : {y // y ∈ E_infᶜ} ↦ hcov x.1 x.2
    have hEq : E_infᶜ = ⋃ x : {y // y ∈ E_infᶜ}, Metric.ball x.1 (r x) := by
      ext y; simp only [Set.mem_iUnion]
      exact ⟨fun hy ↦ ⟨⟨y, hy⟩, Metric.mem_ball_self (hr ⟨y, hy⟩)⟩, fun ⟨x, hx⟩ ↦ hsub x hx⟩
    obtain ⟨s, hs_cnt, hs_eq⟩ := TopologicalSpace.isOpen_iUnion_countable
      (fun x : {y // y ∈ E_infᶜ} ↦ Metric.ball x.1 (r x)) (fun _ ↦ Metric.isOpen_ball)
    rw [hEq, ← hs_eq]
    exact (measure_biUnion_null_iff hs_cnt).mpr fun x _ ↦ hnull x
  -- Step 2: global upper bound `μ_inf (ball x r) ≤ (2^n C) r^n` for all `x, r > 0`
  have hupper : ∀ (x : EuclideanSpace ℝ (Fin (n + 1))) (r : ℝ), 0 < r →
      μ_inf (Metric.ball x r) ≤ ENNReal.ofReal ((2 : ℝ) ^ n * C * r ^ n) := fun x r hr ↦ by
    have hrho : ∀ ρ : ℝ, 0 < ρ → ρ < r →
        μ_inf (Metric.closedBall x ρ) ≤ ENNReal.ofReal ((2 : ℝ) ^ n * C * r ^ n) := by
      intro ρ hρ hρr
      set δ : ℝ := r - ρ
      have hδ : 0 < δ := sub_pos.mpr hρr
      let χ := radialCutoff x ρ δ
      have hχ_lim := hweak χ (continuous_radialCutoff x ρ δ) (hasCompactSupport_radialCutoff x hδ)
      have hle_k : ∀ j, ∫ y, χ y ∂μ (φ j) ≤ (2 : ℝ) ^ n * C * r ^ n := fun j ↦ by
        let _ := (hloc (φ j)).hasUpperGrowth.isLocallyFiniteMeasure
        have hχ_int : Integrable χ (μ (φ j)) :=
          (continuous_radialCutoff x ρ δ).integrable_of_hasCompactSupport
            (hasCompactSupport_radialCutoff x hδ)
        have hind_int : Integrable ((Metric.ball x r).indicator (fun _ ↦ (1 : ℝ))) (μ (φ j)) :=
          (integrableOn_const (C := (1 : ℝ))
            (hs := (((hloc (φ j)).hasUpperGrowth.2 x r hr).trans_lt
              ENNReal.ofReal_lt_top).ne)).integrable_indicator measurableSet_ball
        have hpt : χ ≤ (Metric.ball x r).indicator (fun _ ↦ (1 : ℝ)) := fun y ↦ by
          by_cases hy : y ∈ Metric.ball x r
          · rw [Set.indicator_of_mem hy]; exact radialCutoff_le_one x ρ δ y
          · rw [Set.indicator_of_notMem hy]
            have hy' : y ∉ Metric.ball x (ρ + δ) := by simpa [δ] using hy
            exact (radialCutoff_eq_zero_of_notMem_ball hδ hy').le
        calc ∫ y, χ y ∂μ (φ j)
            ≤ ∫ y, (Metric.ball x r).indicator (fun _ ↦ (1 : ℝ)) y ∂μ (φ j) :=
              integral_mono hχ_int hind_int hpt
          _ = (μ (φ j)).real (Metric.ball x r) := by
              rw [integral_indicator_const _ measurableSet_ball, smul_eq_mul, mul_one]
          _ ≤ (2 : ℝ) ^ n * C * r ^ n := by
              have h1 := (hloc (φ j)).hasUpperGrowth.2 x r hr
              have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
              rwa [ENNReal.toReal_ofReal (by positivity)] at h2
      have hlim_le : ∫ y, χ y ∂μ_inf ≤ (2 : ℝ) ^ n * C * r ^ n :=
        le_of_tendsto hχ_lim (Eventually.of_forall hle_k)
      have hfin_cb : μ_inf (Metric.closedBall x ρ) < ⊤ := by
        dsimp only [μ_inf]
        rw [withDensity_apply _ measurableSet_closedBall]
        have hbd : ∀ y ∈ Metric.closedBall x ρ,
            ENNReal.ofReal ((1 + ‖y‖ ^ 2) ^ (n + 1)) ≤
              ENNReal.ofReal ((1 + (‖x‖ + ρ) ^ 2) ^ (n + 1)) := fun y hy ↦ by
          rw [Metric.mem_closedBall, dist_eq_norm] at hy
          have hyn : ‖y‖ ≤ ‖x‖ + ρ := by
            calc ‖y‖ ≤ ‖y - x‖ + ‖x‖ := by
                  simpa [sub_add_cancel] using norm_add_le (y - x) x
              _ ≤ ‖x‖ + ρ := by linarith
          refine ENNReal.ofReal_le_ofReal ?_
          exact pow_le_pow_left₀ (by positivity) (by nlinarith [norm_nonneg y, norm_nonneg x]) _
        calc ∫⁻ y in Metric.closedBall x ρ, ENNReal.ofReal ((1 + ‖y‖ ^ 2) ^ (n + 1))
                ∂(ENNReal.ofReal m_inf • (P_inf : Measure _))
            ≤ ∫⁻ _ in Metric.closedBall x ρ,
                ENNReal.ofReal ((1 + (‖x‖ + ρ) ^ 2) ^ (n + 1))
                ∂(ENNReal.ofReal m_inf • (P_inf : Measure _)) :=
              setLIntegral_mono' measurableSet_closedBall hbd
          _ = ENNReal.ofReal ((1 + (‖x‖ + ρ) ^ 2) ^ (n + 1)) *
                (ENNReal.ofReal m_inf * (P_inf : Measure _) (Metric.closedBall x ρ)) := by
              rw [setLIntegral_const, smul_apply, smul_eq_mul]
          _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
              (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _))
      have hχ_ge : μ_inf (Metric.closedBall x ρ) ≤ ENNReal.ofReal (∫ y, χ y ∂μ_inf) := by
        have hχ_int : Integrable χ μ_inf := by
          have hball_fin : μ_inf (Metric.closedBall x (ρ + δ)) < ⊤ := by
            dsimp only [μ_inf]
            rw [withDensity_apply _ measurableSet_closedBall]
            have hbd : ∀ y ∈ Metric.closedBall x (ρ + δ),
                ENNReal.ofReal ((1 + ‖y‖ ^ 2) ^ (n + 1)) ≤
                  ENNReal.ofReal ((1 + (‖x‖ + (ρ + δ)) ^ 2) ^ (n + 1)) := fun y hy ↦ by
              rw [Metric.mem_closedBall, dist_eq_norm] at hy
              have hyn : ‖y‖ ≤ ‖x‖ + (ρ + δ) := by
                calc ‖y‖ ≤ ‖y - x‖ + ‖x‖ := by
                      simpa [sub_add_cancel] using norm_add_le (y - x) x
                  _ ≤ ‖x‖ + (ρ + δ) := by linarith
              refine ENNReal.ofReal_le_ofReal ?_
              exact pow_le_pow_left₀ (by positivity)
                (by nlinarith [norm_nonneg y, norm_nonneg x]) _
            calc ∫⁻ y in Metric.closedBall x (ρ + δ), ENNReal.ofReal ((1 + ‖y‖ ^ 2) ^ (n + 1))
                    ∂(ENNReal.ofReal m_inf • (P_inf : Measure _))
                ≤ ∫⁻ _ in Metric.closedBall x (ρ + δ),
                    ENNReal.ofReal ((1 + (‖x‖ + (ρ + δ)) ^ 2) ^ (n + 1))
                    ∂(ENNReal.ofReal m_inf • (P_inf : Measure _)) :=
                  setLIntegral_mono' measurableSet_closedBall hbd
              _ = ENNReal.ofReal ((1 + (‖x‖ + (ρ + δ)) ^ 2) ^ (n + 1)) *
                    (ENNReal.ofReal m_inf *
                      (P_inf : Measure _) (Metric.closedBall x (ρ + δ))) := by
                  rw [setLIntegral_const, smul_apply, smul_eq_mul]
              _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
                  (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _))
          refine Integrable.mono'
            ((integrableOn_const (C := (1 : ℝ)) (hs := hball_fin.ne)).integrable_indicator
              measurableSet_closedBall)
            (continuous_radialCutoff x ρ δ).aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
          rw [Real.norm_of_nonneg (radialCutoff_nonneg x ρ δ y)]
          by_cases hy : y ∈ Metric.closedBall x (ρ + δ)
          · rw [Set.indicator_of_mem hy]; exact radialCutoff_le_one x ρ δ y
          · rw [Set.indicator_of_notMem hy]
            exact (radialCutoff_eq_zero_of_notMem_ball hδ
              (fun h ↦ hy (Metric.ball_subset_closedBall h))).le
        have hind_int : Integrable ((Metric.closedBall x ρ).indicator (fun _ ↦ (1 : ℝ))) μ_inf :=
          (integrableOn_const (C := (1 : ℝ)) (hs := hfin_cb.ne)).integrable_indicator
            measurableSet_closedBall
        have hle_int := integral_mono hind_int hχ_int fun y ↦ by
          by_cases hy : y ∈ Metric.closedBall x ρ
          · rw [Set.indicator_of_mem hy]; exact (radialCutoff_eq_one_of_mem_closedBall hδ hy).ge
          · rw [Set.indicator_of_notMem hy]; exact radialCutoff_nonneg x ρ δ y
        rw [integral_indicator_const _ measurableSet_closedBall, smul_eq_mul, mul_one] at hle_int
        rw [← ENNReal.ofReal_toReal hfin_cb.ne]
        exact ENNReal.ofReal_le_ofReal hle_int
      exact hχ_ge.trans (ENNReal.ofReal_le_ofReal hlim_le)
    have hunion :
        Metric.ball x r = ⋃ m : ℕ, Metric.closedBall x (r * (1 - 1 / ((m : ℝ) + 2))) := by
      ext y; simp only [Metric.mem_ball, Set.mem_iUnion, Metric.mem_closedBall]
      constructor
      · intro hy
        obtain ⟨m, hm⟩ := exists_nat_gt (r / (r - dist y x))
        refine ⟨m, ?_⟩
        have hpos : 0 < r - dist y x := sub_pos.mpr hy
        have hgt : r / (r - dist y x) < (m : ℝ) + 2 := by linarith
        rw [div_lt_iff₀ hpos] at hgt
        have hm2 : (0 : ℝ) < (m : ℝ) + 2 := by positivity
        have : r / ((m : ℝ) + 2) < r - dist y x := (div_lt_iff₀ hm2).mpr (by linarith)
        have hrew : r * (1 - 1 / ((m : ℝ) + 2)) = r - r / ((m : ℝ) + 2) := by ring
        linarith
      · rintro ⟨m, hm⟩
        have hm2 : (0 : ℝ) < (m : ℝ) + 2 := by positivity
        have : 0 < r / ((m : ℝ) + 2) := div_pos hr hm2
        have hrew : r * (1 - 1 / ((m : ℝ) + 2)) = r - r / ((m : ℝ) + 2) := by ring
        linarith
    rw [hunion]
    have hmono : Monotone fun m : ℕ ↦ Metric.closedBall x (r * (1 - 1 / ((m : ℝ) + 2))) :=
      fun a b hab ↦ Metric.closedBall_subset_closedBall (by
        refine mul_le_mul_of_nonneg_left (sub_le_sub_left ?_ 1) hr.le
        exact one_div_le_one_div_of_le (by positivity)
          (by exact_mod_cast Nat.add_le_add_right hab 2))
    refine le_of_tendsto (tendsto_measure_iUnion_atTop hmono) (Eventually.of_forall fun m ↦ ?_)
    exact hrho (r * (1 - 1 / ((m : ℝ) + 2)))
      (mul_pos hr (by
        have hlt1 : (1 : ℝ) / ((m : ℝ) + 2) < 1 := by
          rw [div_lt_one (by positivity)]; linarith
        linarith))
      (by have : 0 < r / ((m : ℝ) + 2) := div_pos hr (by positivity)
          have : r * (1 - 1 / ((m : ℝ) + 2)) = r - r / ((m : ℝ) + 2) := by ring
          linarith)
  -- Step 3: cluster points of `E (φ j)` lie in `E_inf` with lower bound `(4^n C)⁻¹ r^n`
  have hcluster_in : ∀ (x : EuclideanSpace ℝ (Fin (n + 1))) (r : ℝ), 0 < r →
      (∀ δ > 0, ∃ᶠ j in atTop, (Metric.ball x δ ∩ E (φ j)).Nonempty) →
      ENNReal.ofReal (((4 : ℝ) ^ n * C)⁻¹ * r ^ n) ≤ μ_inf (Metric.ball x r) := by
    intro x r hr hfreq
    let χ := radialCutoff x (r / 2) (r / 2)
    have hr2 : 0 < r / 2 := half_pos hr
    have hχ_lim := hweak χ (continuous_radialCutoff x (r / 2) (r / 2))
      (hasCompactSupport_radialCutoff x hr2)
    have hR_ev : ∀ᶠ j in atTop, r / 4 ≤ R (φ j) :=
      (hR_top.comp hφ_mono.tendsto_atTop).eventually_ge_atTop (r / 4)
    have hfreq_val : ∃ᶠ j in atTop, ((4 : ℝ) ^ n * C)⁻¹ * r ^ n ≤ ∫ y, χ y ∂μ (φ j) := by
      refine ((hfreq (r / 4) (by positivity)).and_eventually hR_ev).mono ?_
      rintro j ⟨⟨y, hyB, hyE⟩, hRj⟩
      let _ := (hloc (φ j)).hasUpperGrowth.isLocallyFiniteMeasure
      have hχ_int : Integrable χ (μ (φ j)) :=
        (continuous_radialCutoff x (r / 2) (r / 2)).integrable_of_hasCompactSupport
          (hasCompactSupport_radialCutoff x hr2)
      have hsub_cb : Metric.ball y (r / 4) ⊆ Metric.closedBall x (r / 2) := fun z hz ↦ by
        rw [Metric.mem_closedBall]; rw [Metric.mem_ball] at hyB hz
        linarith [dist_triangle z y x]
      have hfin_b : μ (φ j) (Metric.ball y (r / 4)) ≠ ⊤ :=
        (((hloc (φ j)).hasUpperGrowth.2 y (r / 4)
          (by positivity)).trans_lt ENNReal.ofReal_lt_top).ne
      have hind_int : Integrable ((Metric.ball y (r / 4)).indicator (fun _ ↦ (1 : ℝ))) (μ (φ j)) :=
        (integrableOn_const (C := (1 : ℝ)) (hs := hfin_b)).integrable_indicator measurableSet_ball
      have hle_int := integral_mono hind_int hχ_int fun z ↦ by
        by_cases hz : z ∈ Metric.ball y (r / 4)
        · rw [Set.indicator_of_mem hz]
          exact (radialCutoff_eq_one_of_mem_closedBall hr2 (hsub_cb hz)).ge
        · rw [Set.indicator_of_notMem hz]; exact radialCutoff_nonneg x (r / 2) (r / 2) z
      rw [integral_indicator_const _ measurableSet_ball, smul_eq_mul, mul_one] at hle_int
      have hlo := (hloc (φ j)).2.2.2.2.2.1 y hyE (r / 4) (by positivity) hRj
      have hlo_real := ENNReal.toReal_mono hfin_b hlo
      rw [ENNReal.toReal_ofReal (by positivity)] at hlo_real
      have heq : C⁻¹ * (r / 4) ^ n = ((4 : ℝ) ^ n * C)⁻¹ * r ^ n := by
        rw [div_pow, mul_inv]; ring
      rw [Measure.real_def] at hle_int
      linarith
    have hlim_ge : ((4 : ℝ) ^ n * C)⁻¹ * r ^ n ≤ ∫ y, χ y ∂μ_inf := by
      have hneg := le_of_tendsto_of_frequently hχ_lim.neg (hfreq_val.mono fun j hj ↦ neg_le_neg hj)
      linarith
    have hfin_ball : μ_inf (Metric.ball x r) < ⊤ :=
      (hupper x r hr).trans_lt ENNReal.ofReal_lt_top
    have hχ_le : ∫ y, χ y ∂μ_inf ≤ μ_inf.real (Metric.ball x r) := by
      have hind_int : Integrable ((Metric.ball x r).indicator (fun _ ↦ (1 : ℝ))) μ_inf :=
        (integrableOn_const (C := (1 : ℝ)) (hs := hfin_ball.ne)).integrable_indicator
          measurableSet_ball
      have hχ_int : Integrable χ μ_inf := by
        refine Integrable.mono' hind_int
          (continuous_radialCutoff x (r / 2) (r / 2)).aestronglyMeasurable
          (ae_of_all _ fun y ↦ ?_)
        rw [Real.norm_of_nonneg (radialCutoff_nonneg x (r / 2) (r / 2) y)]
        by_cases hy : y ∈ Metric.ball x r
        · rw [Set.indicator_of_mem hy]; exact radialCutoff_le_one x (r / 2) (r / 2) y
        · rw [Set.indicator_of_notMem hy]
          have hy' : y ∉ Metric.ball x (r / 2 + r / 2) := by simpa [add_halves] using hy
          exact (radialCutoff_eq_zero_of_notMem_ball hr2 hy').le
      have hle := integral_mono hχ_int hind_int fun y ↦ by
        by_cases hy : y ∈ Metric.ball x r
        · rw [Set.indicator_of_mem hy]; exact radialCutoff_le_one x (r / 2) (r / 2) y
        · rw [Set.indicator_of_notMem hy]
          have hy' : y ∉ Metric.ball x (r / 2 + r / 2) := by simpa [add_halves] using hy
          exact (radialCutoff_eq_zero_of_notMem_ball hr2 hy').le
      rwa [integral_indicator_const _ measurableSet_ball, smul_eq_mul, mul_one] at hle
    rw [← ENNReal.ofReal_toReal hfin_ball.ne]
    exact ENNReal.ofReal_le_ofReal (hlim_ge.trans hχ_le)
  -- Step 4: every `x ∈ E_inf` eventually has `E (φ j)` points in `ball x δ`
  have hmem_ev : ∀ x ∈ E_inf, ∀ δ > 0, ∀ᶠ j in atTop, (Metric.ball x δ ∩ E (φ j)).Nonempty := by
    intro x hx δ hδ
    have hP_pos : 0 < (P_inf : Measure _) (Metric.ball x δ) := by
      by_contra hle; push Not at hle
      have h0 : (P_inf : Measure _) (Metric.ball x δ) = 0 := le_antisymm hle bot_le
      exact (hx δ hδ).ne' ((hnull_iff _ measurableSet_ball).mpr h0)
    have hliminf := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hP_lim
      (Metric.isOpen_ball (x := x) (ε := δ))
    have hlt : (0 : ℝ≥0∞) < atTop.liminf (fun j ↦ (P (φ j) : Measure _) (Metric.ball x δ)) :=
      hP_pos.trans_le hliminf
    filter_upwards [eventually_lt_of_lt_liminf hlt] with j hj
    by_contra hemp
    have hsub : Metric.ball x δ ⊆ (E (φ j))ᶜ := fun y hy hyE ↦ hemp ⟨y, hy, hyE⟩
    have hμ0 : μ (φ j) (Metric.ball x δ) = 0 := measure_mono_null hsub (hloc (φ j)).measure_compl
    have hP0 : (P (φ j) : Measure _) (Metric.ball x δ) = 0 := by
      change (ENNReal.ofReal (m (φ j))⁻¹ • ν (φ j)) (Metric.ball x δ) = 0
      rw [smul_apply, smul_eq_mul, withDensity_apply _ measurableSet_ball,
        Measure.restrict_eq_zero.mpr hμ0, lintegral_zero_measure, mul_zero]
    exact hj.ne' hP0
  have h0_in : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈ E_inf := fun r hr ↦ by
    have hge := hcluster_in 0 r hr fun δ hδ ↦ Frequently.of_forall fun j ↦
      ⟨0, Metric.mem_ball_self hδ, (hloc (φ j)).zero_mem⟩
    exact (ENNReal.ofReal_pos.mpr (by positivity)).trans_le hge
  have hADR_inf : IsADRMeasureWith n ((4 : ℝ) ^ n * C) μ_inf E_inf := by
    refine ⟨by positivity, hE_closed, ⟨0, h0_in⟩, hμ_compl, fun x hx r hr ↦ ⟨?_, ?_⟩⟩
    · exact hcluster_in x r hr fun δ hδ ↦ (hmem_ev x hx δ hδ).frequently
    · refine (hupper x r hr).trans (ENNReal.ofReal_le_ofReal ?_)
      have h24 : (2 : ℝ) ^ n ≤ (4 : ℝ) ^ n := pow_le_pow_left₀ (by norm_num) (by norm_num) n
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h24 hC.le)
        (pow_nonneg hr.le n)
  -- Step 5: local Hausdorff convergence
  have hhaus : ∀ ρ > 0, ∀ δ > 0, ∀ᶠ j in atTop,
      E_inf ∩ Metric.closedBall 0 ρ ⊆ Metric.thickening δ (E (φ j)) ∧
      E (φ j) ∩ Metric.closedBall 0 ρ ⊆ Metric.thickening δ E_inf := by
    intro ρ hρ δ hδ
    have h1 : ∀ᶠ j in atTop, E_inf ∩ Metric.closedBall 0 ρ ⊆ Metric.thickening δ (E (φ j)) := by
      have hcomp : IsCompact (E_inf ∩ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) ρ) :=
        (isCompact_closedBall 0 ρ).inter_left hE_closed
      obtain ⟨F, hF_sub, hF_cov⟩ := hcomp.elim_nhds_subcover
        (fun x ↦ Metric.ball x (δ / 2)) (fun x _ ↦ Metric.ball_mem_nhds x (half_pos hδ))
      have hev_all : ∀ᶠ j in atTop, ∀ x ∈ F, (Metric.ball x (δ / 2) ∩ E (φ j)).Nonempty :=
        (Filter.eventually_all_finset F).mpr fun x hx ↦
          hmem_ev x (hF_sub x hx).1 (δ / 2) (half_pos hδ)
      filter_upwards [hev_all] with j hj y hy
      have hy_u := hF_cov hy
      simp only [Set.mem_iUnion] at hy_u
      obtain ⟨x, hxF, hyx⟩ := hy_u
      obtain ⟨z, hzx, hzE⟩ := hj x hxF
      rw [Metric.mem_thickening_iff]
      refine ⟨z, hzE, ?_⟩
      rw [Metric.mem_ball] at hyx hzx
      linarith [dist_triangle_right y z x]
    have h2 : ∀ᶠ j in atTop, E (φ j) ∩ Metric.closedBall 0 ρ ⊆ Metric.thickening δ E_inf := by
      by_contra hnot
      have hfreq : ∃ᶠ j in atTop,
          ∃ y ∈ E (φ j) ∩ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) ρ,
            y ∉ Metric.thickening δ E_inf := by
        intro hev; apply hnot
        filter_upwards [hev] with j hj y hy
        by_contra hny; exact hj ⟨y, hy, hny⟩
      obtain ⟨ψ, hψ_mono, hψ_ex⟩ := Filter.extraction_of_frequently_atTop hfreq
      choose y hy_mem hy_not using hψ_ex
      obtain ⟨y₀, _, χ, hχ_mono, hy_lim⟩ :=
        (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) ρ).tendsto_subseq
          (fun m ↦ (hy_mem m).2)
      have hy₀_in : y₀ ∈ E_inf := fun r hr ↦ by
        have hge := hcluster_in y₀ r hr fun δ' hδ' ↦ by
          rw [Filter.frequently_atTop]
          intro N
          obtain ⟨M, hM⟩ :=
            (hy_lim.eventually (Metric.ball_mem_nhds y₀ hδ')).exists_forall_of_atTop
          let m := max M N
          refine ⟨ψ (χ m), ?_, y (χ m), hM m (le_max_left _ _), (hy_mem (χ m)).1⟩
          exact le_trans (le_max_right M N) ((hχ_mono.id_le m).trans (hψ_mono.id_le (χ m)))
        exact (ENNReal.ofReal_pos.mpr (by positivity)).trans_le hge
      obtain ⟨m, hm⟩ := (hy_lim.eventually (Metric.ball_mem_nhds y₀ hδ)).exists
      exact hy_not (χ m) (Metric.mem_thickening_iff.mpr ⟨y₀, hy₀_in, hm⟩)
    exact h1.and h2
  -- Step 6: pointwise `infDist` convergence from local Hausdorff convergence
  have hinf : ∀ z : EuclideanSpace ℝ (Fin (n + 1)),
      Tendsto (fun j ↦ Metric.infDist z (E (φ j))) atTop (𝓝 (Metric.infDist z E_inf)) := by
    intro z
    rw [Metric.tendsto_atTop]
    intro ε hε
    set ρ : ℝ := 2 * ‖z‖ + 2
    have hρ : 0 < ρ := by positivity
    obtain ⟨N, hN⟩ := (hhaus ρ hρ (ε / 2) (half_pos hε)).exists_forall_of_atTop
    refine ⟨N, fun j hj ↦ ?_⟩
    obtain ⟨hsub1, hsub2⟩ := hN j hj
    have hinf_inf_le : Metric.infDist z E_inf ≤ ‖z‖ := by
      simpa [dist_zero_right] using Metric.infDist_le_dist_of_mem (x := z) h0_in
    have hinf_j_le : Metric.infDist z (E (φ j)) ≤ ‖z‖ := by
      simpa [dist_zero_right] using Metric.infDist_le_dist_of_mem (x := z) (hloc (φ j)).zero_mem
    have hle1 : Metric.infDist z (E (φ j)) ≤ Metric.infDist z E_inf + ε / 2 := by
      refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
      obtain ⟨y, hyE, hy_lt⟩ := (Metric.infDist_lt_iff ⟨0, h0_in⟩).mp
        (lt_add_of_pos_right (Metric.infDist z E_inf) (lt_min hδ one_pos))
      have hy_cb : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) ρ := by
        rw [Metric.mem_closedBall, dist_zero_right]
        have htri : ‖y‖ ≤ ‖z‖ + dist z y := by
          simpa [dist_eq_norm, norm_sub_rev] using norm_le_norm_add_norm_sub' y z
        linarith [min_le_right δ 1]
      obtain ⟨w, hwE, hwy⟩ := Metric.mem_thickening_iff.mp (hsub1 ⟨hyE, hy_cb⟩)
      calc Metric.infDist z (E (φ j)) ≤ dist z w := Metric.infDist_le_dist_of_mem hwE
        _ ≤ dist z y + dist y w := dist_triangle z y w
        _ ≤ (Metric.infDist z E_inf + min δ 1) + ε / 2 := add_le_add hy_lt.le hwy.le
        _ ≤ Metric.infDist z E_inf + ε / 2 + δ := by linarith [min_le_left δ 1]
    have hle2 : Metric.infDist z E_inf ≤ Metric.infDist z (E (φ j)) + ε / 2 := by
      refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
      obtain ⟨y, hyE, hy_lt⟩ := (Metric.infDist_lt_iff ⟨0, (hloc (φ j)).zero_mem⟩).mp
        (lt_add_of_pos_right (Metric.infDist z (E (φ j))) (lt_min hδ one_pos))
      have hy_cb : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) ρ := by
        rw [Metric.mem_closedBall, dist_zero_right]
        have htri : ‖y‖ ≤ ‖z‖ + dist z y := by
          simpa [dist_eq_norm, norm_sub_rev] using norm_le_norm_add_norm_sub' y z
        linarith [min_le_right δ 1]
      obtain ⟨w, hwE, hwy⟩ := Metric.mem_thickening_iff.mp (hsub2 ⟨hyE, hy_cb⟩)
      calc Metric.infDist z E_inf ≤ dist z w := Metric.infDist_le_dist_of_mem hwE
        _ ≤ dist z y + dist y w := dist_triangle z y w
        _ ≤ (Metric.infDist z (E (φ j)) + min δ 1) + ε / 2 := add_le_add hy_lt.le hwy.le
        _ ≤ Metric.infDist z (E (φ j)) + ε / 2 + δ := by linarith [min_le_left δ 1]
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩
  exact ⟨φ, μ_inf, E_inf, hφ_mono, h0_in, hADR_inf, hweak, hhaus, hinf⟩

end LocalADRCompactness

end MeasureTheory

