module

public import PaperLib.Probability.StochasticCalculus.ItoProcess
public import PaperLib.Probability.StochasticDifferentialEquation.Milstein

import PaperLib.Probability.StochasticCalculus.ItoFormula.ItoProcess
import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.FourthMoment
import PaperLib.Probability.StochasticDifferentialEquation.MilsteinIntegrability
import PaperLib.Probability.StochasticDifferentialEquation.MilsteinResidual
import Mathlib.Analysis.ODE.DiscreteGronwall
import TauCeti.Probability.Martingale.MaximalInequality.L2

/-!
# Uniform Strong Order-$1$ Convergence for the Milstein Scheme

Establishes explicit step-independent $L^2$ and $L^4$ strong order-$1$ convergence constants
(`ProbabilityTheory.milsteinStrongErrorConst`, `ProbabilityTheory.milsteinStrongFourthErrorConst`)
and proves uniform maximal mean-square and fourth-moment $O(h^2)$ / $O(h^4)$ error bounds for
the one-dimensional Milstein scheme (`ProbabilityTheory.milsteinGrid`) against autonomous
$C_b^2(\mathbb{R})$ Brownian Itô SDE solutions under standard Lean axioms.

## Main declarations

* `ProbabilityTheory.milsteinStrongErrorConst`
* `ProbabilityTheory.milsteinStrongErrorConst_def`
* `ProbabilityTheory.milsteinStrongErrorConst_apply`
* `ProbabilityTheory.milsteinStrongErrorConst_nonneg`
* `ProbabilityTheory.milsteinStrongFourthErrorConst`
* `ProbabilityTheory.milsteinStrongFourthErrorConst_def`
* `ProbabilityTheory.milsteinStrongFourthErrorConst_apply`
* `ProbabilityTheory.milsteinStrongFourthErrorConst_nonneg`
* `ProbabilityTheory.integral_partialSups_milsteinGrid_sub_sq_le`
* `ProbabilityTheory.integral_partialSups_milsteinGrid_sub_pow_four_le`
-/

public section

open Filter MeasureTheory PaperLib.ProbabilityTheory ProbabilityTheory Set TauCeti TauCeti.Finance
  TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

section StrongOrderHelpers

private lemma sum_gronwall_le {N : ℕ} {u : ℕ → ℝ} {A B : ℝ}
    (hu_nn : ∀ m ≤ N, 0 ≤ u m) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hstep : ∀ m ≤ N, u m ≤ A * (∑ k ∈ Finset.range m, u k) + B) :
    u N ≤ B * (1 + (N : ℝ) * A * Real.exp ((N : ℝ) * A)) := by
  let u' : ℕ → ℝ := fun k ↦ if k ≤ N then u k else 0
  let S : ℕ → ℝ := fun m ↦ ∑ k ∈ Finset.range m, u' k
  have hS_nn (m : ℕ) : 0 ≤ S m := Finset.sum_nonneg fun k _ ↦ by
    dsimp [u']; split_ifs with hk <;> [exact hu_nn k hk; exact le_rfl]
  have hS_eq (m : ℕ) (hm : m ≤ N) : S m = ∑ k ∈ Finset.range m, u k :=
    Finset.sum_congr rfl fun k hk ↦ by
      have : k ≤ N := (Finset.mem_range.mp hk).le.trans hm; dsimp [u']; split_ifs; rfl
  have hrec (m : ℕ) (_ : 0 ≤ m) : S (m + 1) ≤ (1 + A) * S m + B := by
    rw [show S (m + 1) = S m + u' m from Finset.sum_range_succ _ m]
    dsimp [u']; split_ifs with hm
    · have h1 := hstep m hm; rw [← hS_eq m hm] at h1; linarith
    · nlinarith [hS_nn m]
  have hSN := discrete_gronwall (n₀ := 0) (u := S) (c := fun _ ↦ A) (b := fun _ ↦ B)
    (by simp [S]) hrec (fun _ _ ↦ hA) (fun _ _ ↦ hB) (Nat.zero_le N)
  rw [show S 0 = 0 by simp [S], zero_add] at hSN
  simp only [Nat.Ico_zero_eq_range, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hSN
  have huN := hstep N le_rfl; rw [← hS_eq N le_rfl] at huN
  linarith [mul_le_mul_of_nonneg_left hSN hA]

private lemma partialSups_sq_eq (x : ℕ → ℝ) (m : ℕ) :
    partialSups (fun n ↦ (x n) ^ 2) m = (partialSups (fun n ↦ |x n|) m) ^ 2 := by
  rw [partialSups_apply, partialSups_apply]
  refine le_antisymm (Finset.sup'_le _ _ fun n hn ↦ ?_) ?_
  · simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg (x n)) (Finset.le_sup' (fun k ↦ |x k|) hn) 2
  · obtain ⟨n, hn, hmax⟩ := Finset.exists_mem_eq_sup' Finset.nonempty_Iic (fun k ↦ |x k|)
    rw [hmax, sq_abs]; exact Finset.le_sup' (fun k ↦ (x k) ^ 2) hn

private lemma partialSups_pow_four_eq (x : ℕ → ℝ) (m : ℕ) :
    partialSups (fun n ↦ (x n) ^ 4) m = (partialSups (fun n ↦ (x n) ^ 2) m) ^ 2 := by
  have h := partialSups_sq_eq (fun n ↦ (x n) ^ 2) m
  have habs : (fun n ↦ |(x n) ^ 2|) = fun n ↦ (x n) ^ 2 :=
    funext fun _ ↦ abs_of_nonneg (sq_nonneg _)
  rw [habs, show (fun n ↦ ((x n) ^ 2) ^ 2) = fun n ↦ (x n) ^ 4 from funext fun _ ↦ by ring] at h
  exact h

private lemma integrable_partialSups_of_nonneg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : ℕ → Ω → ℝ} (hnn : ∀ n ω, 0 ≤ f n ω) (m : ℕ) (hint : ∀ n ≤ m, Integrable (f n) P) :
    Integrable (fun ω ↦ partialSups (fun n ↦ f n ω) m) P := by
  have hm : AEStronglyMeasurable (fun ω ↦ partialSups (fun n ↦ f n ω) m) P := by
    induction m with
    | zero =>
      simpa [show (fun ω ↦ partialSups (fun n ↦ f n ω) 0) = f 0 from
        funext fun _ ↦ partialSups_zero _] using (hint 0 le_rfl).aestronglyMeasurable
    | succ k ih =>
      simp_rw [show ∀ ω, partialSups (fun n ↦ f n ω) (k + 1) =
        partialSups (fun n ↦ f n ω) k ⊔ f (k + 1) ω from fun _ ↦ partialSups_succ _ k]
      exact (ih fun n hn ↦ hint n (hn.trans (Nat.le_succ k))).sup
        (hint (k + 1) le_rfl).aestronglyMeasurable
  refine (integrable_finsetSum (Finset.range (m + 1)) fun n hn ↦
    hint n (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))).mono' hm (.of_forall fun ω ↦ ?_)
  have hps_nn : 0 ≤ partialSups (fun n ↦ f n ω) m :=
    (hnn 0 ω).trans (le_partialSups_of_le (fun n ↦ f n ω) (Nat.zero_le m))
  rw [Real.norm_of_nonneg hps_nn, partialSups_eq_sup'_range]
  exact Finset.sup'_le _ _ fun n hn ↦ Finset.single_le_sum (fun j _ ↦ hnn j ω) hn

private lemma integrable_pow_four_of_memLp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℝ} (hf : MemLp f 4 P) : Integrable (fun ω ↦ (f ω) ^ 4) P :=
  (hf.integrable_norm_pow (by norm_num : (4 : ℕ) ≠ 0)).congr
    (.of_forall fun _ ↦ by dsimp only; rw [Real.norm_eq_abs, Even.pow_abs (by decide)])

private lemma discreteFiltration_itoIntegral_martingale {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W H : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hH : BrownianIntegrable ℱ P H) (h : ℝ≥0) :
    let 𝒢 : Filtration ℕ mΩ :=
      ⟨fun k ↦ ℱ (k • h), fun _ _ hij ↦ ℱ.mono (nsmul_le_nsmul_left zero_le hij),
        fun k ↦ ℱ.le (k • h)⟩
    Martingale (fun k ω ↦ hW.itoIntegral H (k • h) ω) 𝒢 P := by
  intro 𝒢; have hM := hW.martingale_itoIntegral hc hH
  exact ⟨fun k ↦ hM.1 (k • h), fun _ _ hij ↦ hM.condExp_ae_eq (nsmul_le_nsmul_left zero_le hij)⟩

private lemma integral_partialSups_sq_itoIntegral_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W H : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hH : BrownianIntegrable ℱ P H) (h : ℝ≥0) (m : ℕ) :
    ∫ ω, partialSups (fun n ↦ (hW.itoIntegral H (n • h) ω) ^ 2) m ∂P ≤
      4 * ∫ p, (H p.1 p.2) ^ 2 ∂((timeMeasure (m • h)).prod P) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hdoob :=
    (discreteFiltration_itoIntegral_martingale hW hc hH h).integral_sq_partialSups_norm_le
      m (hW.memLp_itoIntegral hc hH (m • h))
  rw [← hW.integral_sq_itoIntegral hc hH (m • h)]
  refine (le_of_eq ?_).trans (hdoob.trans_eq ?_)
  · refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    dsimp only; rw [partialSups_sq_eq, partialSups_apply, partialSups_apply, Finset.sup'_apply]
    simp only [Real.norm_eq_abs]
  · exact congrArg (4 * ·) (integral_congr_ae (.of_forall fun _ ↦ by simp [Real.norm_eq_abs]))

private lemma integral_partialSups_pow_four_itoIntegral_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W H : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hH : BrownianIntegrable ℱ P H) (h : ℝ≥0) (m : ℕ)
    (hQ2 : Integrable (fun ω ↦ (itoQuadVar H (m • h) ω) ^ 2) P) :
    ∫ ω, partialSups (fun n ↦ (hW.itoIntegral H (n • h) ω) ^ 4) m ∂P ≤
      144 * ∫ ω, (itoQuadVar H (m • h) ω) ^ 2 ∂P := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let 𝒢 : Filtration ℕ mΩ :=
    ⟨fun k ↦ ℱ (k • h), fun _ _ hij ↦ ℱ.mono (nsmul_le_nsmul_left zero_le hij),
      fun k ↦ ℱ.le (k • h)⟩
  let f : ℕ → Ω → ℝ := fun k ω ↦ (hW.itoIntegral H ((min k m) • h) ω) ^ 2
  have hQ0 : itoQuadVar H 0 = 0 := funext fun ω ↦ itoQuadVar_zero_time H ω
  have h0_ae := hW.itoIntegral_zero_ae_eq hc hH
  have hQ_pqv := hW.isPredictableQuadVar_itoIntegral hc hH
  have hQt_int (t : ℝ≥0) (htm : t ≤ m • h) :
      Integrable (fun ω ↦ (itoQuadVar H t ω - itoQuadVar H 0 ω) ^ 2) P := by
    have haesm := (((hQ_pqv.integrable t).sub (hQ_pqv.integrable 0)).aestronglyMeasurable).pow 2
    refine hQ2.mono' haesm
      ((ae_monotone_itoQuadVar hH.locallyBrownianIntegrable).mono fun ω hmono ↦ ?_)
    rw [hQ0, Pi.zero_apply, sub_zero, Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (itoQuadVar_nonneg H t ω) (hmono htm) 2
  have hfk_lp2 (k : ℕ) : MemLp (f k) 2 P := by
    let t := (min k m) • h
    have ht_sm : StronglyMeasurable (hW.itoIntegral H t) :=
      ((hW.isStronglyPredictable_itoIntegral hc hH).stronglyAdapted t).mono (ℱ.le t)
    have ht4 : MemLp (hW.itoIntegral H t) 4 P :=
      (hW.memLp_four_itoIntegral_sub hc hH (zero_le : (0 : ℝ≥0) ≤ t)
        (hQt_int t (nsmul_le_nsmul_left zero_le (min_le_right k m)))).congr_norm
        ht_sm.aestronglyMeasurable (h0_ae.mono fun ω h0 ↦ by
          change ‖hW.itoIntegral H t ω - hW.itoIntegral H 0 ω‖ = ‖hW.itoIntegral H t ω‖
          rw [h0, Pi.zero_apply, sub_zero])
    exact (memLp_two_iff_integrable_sq (ht_sm.pow 2).aestronglyMeasurable).mpr
      ((ht4.integrable_norm_pow (by norm_num : (4 : ℕ) ≠ 0)).congr
        (.of_forall fun _ ↦ by dsimp [f, t]; rw [← pow_mul, Even.pow_abs (by decide)]))
  have hMsq := hW.martingale_sq_itoIntegral_sub_itoQuadVar hc hH
  have hsub : Submartingale f 𝒢 P := by
    refine ⟨fun k ↦ (((hW.isStronglyPredictable_itoIntegral hc hH).stronglyAdapted
      ((min k m) • h)).pow 2).mono (ℱ.mono (nsmul_le_nsmul_left zero_le (min_le_left k m))),
      fun i j hij ↦ ?_, fun k ↦ (hfk_lp2 k).integrable one_le_two⟩
    by_cases him : m ≤ i
    · have heq : f j = f i := by
        ext ω; dsimp [f]; rw [min_eq_right him, min_eq_right (him.trans hij)]
      have hsm : StronglyMeasurable[𝒢 i] (f i) :=
        (((hW.isStronglyPredictable_itoIntegral hc hH).stronglyAdapted
          ((min i m) • h)).pow 2).mono (ℱ.mono (nsmul_le_nsmul_left zero_le (min_le_left i m)))
      rw [heq, condExp_of_stronglyMeasurable (𝒢.le i) hsm ((hfk_lp2 i).integrable one_le_two)]
    · push Not at him
      have hmin_i : min i m = i := min_eq_left him.le
      have hij_t : i • h ≤ (min j m) • h :=
        hmin_i ▸ nsmul_le_nsmul_left zero_le (min_le_min_right m hij)
      have hle_fj : (fun ω ↦ hW.itoIntegral H ((min j m) • h) ω ^ 2 -
            itoQuadVar H ((min j m) • h) ω) ≤ᵐ[P]
          fun ω ↦ f j ω - itoQuadVar H (i • h) ω :=
        (ae_monotone_itoQuadVar hH.locallyBrownianIntegrable).mono fun ω hmono ↦ by
          dsimp [f]; linarith [hmono hij_t]
      have hce_le := condExp_mono (m := ℱ (i • h)) (hMsq.integrable _)
        (((hfk_lp2 j).integrable one_le_two).sub (hQ_pqv.integrable _)) hle_fj
      have hQi_ce := condExp_of_stronglyMeasurable (ℱ.le _)
        ((isStronglyPredictable_itoQuadVar hH.isStronglyPredictable).stronglyAdapted (i • h))
        (hQ_pqv.integrable _)
      filter_upwards [hMsq.condExp_ae_eq hij_t, hce_le,
        condExp_sub ((hfk_lp2 j).integrable one_le_two) (hQ_pqv.integrable _) (ℱ (i • h))]
        with ω hm1 hle hsub_ce
      have hfi : f i ω = hW.itoIntegral H (i • h) ω ^ 2 := by dsimp [f]; rw [hmin_i]
      rw [hsub_ce, Pi.sub_apply, hQi_ce] at hle
      change f i ω ≤ P[f j | ℱ (i • h)] ω; linarith [hm1, hfi]
  have hdoob := hsub.integral_sq_partialSups_le (fun _ ↦ .of_forall fun _ ↦ sq_nonneg _) m
    (hfk_lp2 m)
  have hps_eq (ω : Ω) : partialSups (fun n ↦ (hW.itoIntegral H (n • h) ω) ^ 4) m =
      (partialSups f m ω) ^ 2 := by
    rw [partialSups_pow_four_eq, partialSups_apply, partialSups_apply, Finset.sup'_apply]
    congr 1; exact Finset.sup'_congr Finset.nonempty_Iic rfl fun n hn ↦ by
      dsimp only [f]; rw [min_eq_left (Finset.mem_Iic.mp hn)]
  have hbdg := hW.integral_pow_four_itoIntegral_sub_le hc hH (zero_le : (0 : ℝ≥0) ≤ m • h)
    (hQt_int (m • h) le_rfl)
  simp only [itoQuadVar_zero_time, sub_zero] at hbdg
  have hfm_eq : ∫ ω, (f m ω) ^ 2 ∂P =
      ∫ ω, (hW.itoIntegral H (m • h) ω - hW.itoIntegral H 0 ω) ^ 4 ∂P :=
    integral_congr_ae (h0_ae.mono fun ω h0 ↦ by
      dsimp [f]; rw [min_self, h0, Pi.zero_apply, sub_zero]; ring)
  calc ∫ ω, partialSups (fun n ↦ (hW.itoIntegral H (n • h) ω) ^ 4) m ∂P
      = ∫ ω, (partialSups f m ω) ^ 2 ∂P := integral_congr_ae (.of_forall hps_eq)
    _ ≤ 4 * ∫ ω, (f m ω) ^ 2 ∂P := hdoob
    _ = 4 * ∫ ω, (hW.itoIntegral H (m • h) ω - hW.itoIntegral H 0 ω) ^ 4 ∂P := by rw [hfm_eq]
    _ ≤ 4 * (36 * ∫ ω, (itoQuadVar H (m • h) ω) ^ 2 ∂P) :=
      mul_le_mul_of_nonneg_left hbdg (by positivity)
    _ = 144 * ∫ ω, (itoQuadVar H (m • h) ω) ^ 2 ∂P := by ring

end StrongOrderHelpers

section StrongOrderL2L4

/-- Explicit constant $C_2(M, T) \ge 0$ governing the uniform mean-square strong order-$1$
convergence bound for `ProbabilityTheory.milsteinGrid`. -/
noncomputable def milsteinStrongErrorConst (M : ℝ) (T : ℝ≥0) : ℝ :=
  let m := |M|
  let K₂ := 5 * (m ^ 2 + 4 * m ^ 4 * (T : ℝ))
  let R₂ := 5 * (m ^ 4 * (1 + m) ^ 2 + m ^ 4 + 8 * m ^ 6 * (1 + (T : ℝ)))
  let A₂ := 3 * m ^ 2 * (T : ℝ) + 12 * K₂
  let B₂ := 3 * (T : ℝ) ^ 2 * m ^ 4 * (1 + m) ^ 2 + 12 * (T : ℝ) * R₂
  B₂ * (1 + (T : ℝ) * A₂ * Real.exp ((T : ℝ) * A₂))

/-- Unapplied definitional equality for `ProbabilityTheory.milsteinStrongErrorConst`. -/
theorem milsteinStrongErrorConst_def :
    milsteinStrongErrorConst = fun (M : ℝ) (T : ℝ≥0) ↦
      let m := |M|
      let K₂ := 5 * (m ^ 2 + 4 * m ^ 4 * (T : ℝ))
      let R₂ := 5 * (m ^ 4 * (1 + m) ^ 2 + m ^ 4 + 8 * m ^ 6 * (1 + (T : ℝ)))
      let A₂ := 3 * m ^ 2 * (T : ℝ) + 12 * K₂
      let B₂ := 3 * (T : ℝ) ^ 2 * m ^ 4 * (1 + m) ^ 2 + 12 * (T : ℝ) * R₂
      B₂ * (1 + (T : ℝ) * A₂ * Real.exp ((T : ℝ) * A₂)) := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.milsteinStrongErrorConst`. -/
@[simp, grind =]
theorem milsteinStrongErrorConst_apply (M : ℝ) (T : ℝ≥0) :
    milsteinStrongErrorConst M T =
      let m := |M|
      let K₂ := 5 * (m ^ 2 + 4 * m ^ 4 * (T : ℝ))
      let R₂ := 5 * (m ^ 4 * (1 + m) ^ 2 + m ^ 4 + 8 * m ^ 6 * (1 + (T : ℝ)))
      let A₂ := 3 * m ^ 2 * (T : ℝ) + 12 * K₂
      let B₂ := 3 * (T : ℝ) ^ 2 * m ^ 4 * (1 + m) ^ 2 + 12 * (T : ℝ) * R₂
      B₂ * (1 + (T : ℝ) * A₂ * Real.exp ((T : ℝ) * A₂)) := by rfl

/-- Non-negativity of `ProbabilityTheory.milsteinStrongErrorConst`. -/
theorem milsteinStrongErrorConst_nonneg (M : ℝ) (T : ℝ≥0) :
    0 ≤ milsteinStrongErrorConst M T := by
  rw [milsteinStrongErrorConst_apply]; positivity

/-- Explicit constant $C_4(M, T) \ge 0$ governing the uniform fourth-moment strong order-$1$
convergence bound for `ProbabilityTheory.milsteinGrid`. -/
noncomputable def milsteinStrongFourthErrorConst (M : ℝ) (T : ℝ≥0) : ℝ :=
  let m := |M|
  let K₄ := 125 * (m ^ 4 + 48 * m ^ 8 * (T : ℝ) ^ 2)
  let R₄ := 125 * (m ^ 8 * (1 + m) ^ 4 + m ^ 8 + 4608 * m ^ 12 * ((T : ℝ) ^ 2 + 36))
  let A₄ := 27 * m ^ 4 * (T : ℝ) ^ 3 + 3888 * (T : ℝ) * K₄
  let B₄ := 27 * (T : ℝ) ^ 4 * m ^ 8 * (1 + m) ^ 4 + 3888 * (T : ℝ) ^ 2 * R₄
  B₄ * (1 + (T : ℝ) * A₄ * Real.exp ((T : ℝ) * A₄))

/-- Unapplied definitional equality for `ProbabilityTheory.milsteinStrongFourthErrorConst`. -/
theorem milsteinStrongFourthErrorConst_def :
    milsteinStrongFourthErrorConst = fun (M : ℝ) (T : ℝ≥0) ↦
      let m := |M|
      let K₄ := 125 * (m ^ 4 + 48 * m ^ 8 * (T : ℝ) ^ 2)
      let R₄ := 125 * (m ^ 8 * (1 + m) ^ 4 + m ^ 8 + 4608 * m ^ 12 * ((T : ℝ) ^ 2 + 36))
      let A₄ := 27 * m ^ 4 * (T : ℝ) ^ 3 + 3888 * (T : ℝ) * K₄
      let B₄ := 27 * (T : ℝ) ^ 4 * m ^ 8 * (1 + m) ^ 4 + 3888 * (T : ℝ) ^ 2 * R₄
      B₄ * (1 + (T : ℝ) * A₄ * Real.exp ((T : ℝ) * A₄)) := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.milsteinStrongFourthErrorConst`. -/
@[simp, grind =]
theorem milsteinStrongFourthErrorConst_apply (M : ℝ) (T : ℝ≥0) :
    milsteinStrongFourthErrorConst M T =
      let m := |M|
      let K₄ := 125 * (m ^ 4 + 48 * m ^ 8 * (T : ℝ) ^ 2)
      let R₄ := 125 * (m ^ 8 * (1 + m) ^ 4 + m ^ 8 + 4608 * m ^ 12 * ((T : ℝ) ^ 2 + 36))
      let A₄ := 27 * m ^ 4 * (T : ℝ) ^ 3 + 3888 * (T : ℝ) * K₄
      let B₄ := 27 * (T : ℝ) ^ 4 * m ^ 8 * (1 + m) ^ 4 + 3888 * (T : ℝ) ^ 2 * R₄
      B₄ * (1 + (T : ℝ) * A₄ * Real.exp ((T : ℝ) * A₄)) := by rfl

/-- Non-negativity of `ProbabilityTheory.milsteinStrongFourthErrorConst`. -/
theorem milsteinStrongFourthErrorConst_nonneg (M : ℝ) (T : ℝ≥0) :
    0 ≤ milsteinStrongFourthErrorConst M T := by
  rw [milsteinStrongFourthErrorConst_apply]; positivity

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W Y : ℝ≥0 → Ω → ℝ} {Y₀ : Ω → ℝ}

private lemma sq_sum_three_le (a b c : ℝ) : (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (b - c)]

private lemma pow_four_sum_three_le (a b c : ℝ) :
    (a + b + c) ^ 4 ≤ 27 * (a ^ 4 + b ^ 4 + c ^ 4) := by
  have h1 := pow_le_pow_left₀ (sq_nonneg _) (sq_sum_three_le a b c) 2
  have h2 := sq_sum_three_le (a ^ 2) (b ^ 2) (c ^ 2)
  linarith [show ((a + b + c) ^ 2) ^ 2 = (a + b + c) ^ 4 by ring,
    show (3 * (a ^ 2 + b ^ 2 + c ^ 2)) ^ 2 = 9 * (a ^ 2 + b ^ 2 + c ^ 2) ^ 2 by ring,
    show (a ^ 2) ^ 2 + (b ^ 2) ^ 2 + (c ^ 2) ^ 2 = a ^ 4 + b ^ 4 + c ^ 4 by ring]

private lemma sq_sum_range_le (n : ℕ) (x : ℕ → ℝ) :
    (∑ k ∈ Finset.range n, x k) ^ 2 ≤ (n : ℝ) * ∑ k ∈ Finset.range n, (x k) ^ 2 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]; push_cast
    rcases eq_or_ne m 0 with rfl | hm
    · simp
    · have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
      have hmul := mul_le_mul_of_nonneg_left ih hm_pos.le
      nlinarith [sq_nonneg ((∑ k ∈ Finset.range m, x k) - (m : ℝ) * x m)]

private lemma pow_four_sum_range_le (n : ℕ) (x : ℕ → ℝ) :
    (∑ k ∈ Finset.range n, x k) ^ 4 ≤ (n : ℝ) ^ 3 * ∑ k ∈ Finset.range n, (x k) ^ 4 := by
  have h1 := pow_le_pow_left₀ (sq_nonneg _) (sq_sum_range_le n x) 2
  have h2 := mul_le_mul_of_nonneg_left (sq_sum_range_le n (fun k ↦ (x k) ^ 2)) (sq_nonneg (n : ℝ))
  simp_rw [show ∀ k, ((x k) ^ 2) ^ 2 = (x k) ^ 4 from fun _ ↦ by ring] at h2
  linarith [show ((∑ k ∈ Finset.range n, x k) ^ 2) ^ 2 = (∑ k ∈ Finset.range n, x k) ^ 4 by ring,
    show ((n : ℝ) * ∑ k ∈ Finset.range n, (x k) ^ 2) ^ 2 =
      (n : ℝ) ^ 2 * (∑ k ∈ Finset.range n, (x k) ^ 2) ^ 2 by ring,
    show (n : ℝ) ^ 2 * ((n : ℝ) * ∑ k ∈ Finset.range n, (x k) ^ 4) =
      (n : ℝ) ^ 3 * ∑ k ∈ Finset.range n, (x k) ^ 4 by ring]

/-- **Uniform mean-square strong order-$1$ convergence of the Milstein scheme**: for an
autonomous Brownian Itô SDE solution with $C_b^2(\mathbb{R})$ drift and diffusion bounded with
their first two derivatives by `M ≥ 0`, and any grid horizon `(N : ℝ) * (h : ℝ) ≤ T`,
$\mathbb{E}[\max_{n \le N} |Y^{\mathrm{Mil}}_n - Y_{nh}|^2] \le C_2(M, T)\,h^2$. -/
theorem integral_partialSups_milsteinGrid_sub_sq_le (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {μ b : ℝ → ℝ}
    (hY : IsBrownianItoProcess hW Y₀ (fun s ω ↦ μ (Y s ω)) (fun s ω ↦ b (Y s ω)) Y)
    (hμ : ContDiff ℝ 2 μ) (hb : ContDiff ℝ 2 b) {M : ℝ} (hM : 0 ≤ M)
    (hμ₀ : ∀ x, |μ x| ≤ M) (hμ₁ : ∀ x, |deriv μ x| ≤ M) (hμ₂ : ∀ x, |deriv (deriv μ) x| ≤ M)
    (hb₀ : ∀ x, |b x| ≤ M) (hb₁ : ∀ x, |deriv b x| ≤ M) (hb₂ : ∀ x, |deriv (deriv b) x| ≤ M)
    {T h : ℝ≥0} {N : ℕ} (hNh : (N : ℝ) * (h : ℝ) ≤ T) :
    ∫ ω, partialSups (fun n ↦
      (milsteinGrid μ b (deriv b) (fun k ↦ k • h) W Y₀ n ω - Y (n • h) ω) ^ 2) N ∂P ≤
      milsteinStrongErrorConst M T * (h : ℝ) ^ 2 := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  rcases Nat.eq_zero_or_pos N with rfl | hN1
  · have h0 : ∫ ω, partialSups (fun n ↦
        (milsteinGrid μ b (deriv b) (fun k ↦ k • h) W Y₀ n ω - Y (n • h) ω) ^ 2) 0 ∂P = 0 := by
      refine integral_eq_zero_of_ae ((hY.zero_ae_eq hc).mono fun ω hY0 ↦ ?_)
      dsimp only; rw [Pi.zero_apply, partialSups_zero, zero_smul, milsteinGrid_zero, hY0,
        sub_self, zero_pow two_ne_zero]
    rw [h0]; exact mul_nonneg (milsteinStrongErrorConst_nonneg M T) (sq_nonneg _)
  · obtain ⟨hind, _⟩ := isItoProcess_canonical_autonomous hW hc hY hμ hb hμ₀ hb₀
    obtain ⟨Ψ, hΨ_bi, hpt_ae, hL2_Ψ, _⟩ :=
      exists_milsteinGrid_error_residual hW hc hY hμ hb hM hμ₀ hμ₁ hμ₂ hb₀ hb₁ hb₂ hN1 hNh
    let Y' := hW.itoProcess Y₀ (fun s ω ↦ μ (Y s ω)) (fun s ω ↦ b (Y s ω))
    let e : ℕ → Ω → ℝ := fun n ω ↦
      milsteinGrid μ b (deriv b) (fun k ↦ k • h) W Y₀ n ω - Y' (n • h) ω
    let S₂ : ℕ → Ω → ℝ := fun m ω ↦ partialSups (fun n ↦ (e n ω) ^ 2) m
    have hS₂_ae (m : ℕ) : S₂ m =ᵐ[P] fun ω ↦ partialSups (fun n ↦
        (milsteinGrid μ b (deriv b) (fun k ↦ k • h) W Y₀ n ω - Y (n • h) ω) ^ 2) m :=
      hind.mono fun ω hYY' ↦ congrArg (partialSups · m) <| funext fun n ↦ by
        dsimp only [e, Y']; rw [hYY' (n • h)]
    have hS₂_int (m : ℕ) : Integrable (S₂ m) P :=
      (integrable_partialSups_milsteinGrid_sub_sq hW hc hY hμ hb hM hμ₀ hb₀ hb₁ h m).congr
        (hS₂_ae m).symm
    let u : ℕ → ℝ := fun m ↦ ∫ ω, S₂ m ω ∂P
    have hu_nn (m : ℕ) (_ : m ≤ N) : 0 ≤ u m := integral_nonneg fun ω ↦
      (sq_nonneg (e 0 ω)).trans (le_partialSups_of_le (fun j ↦ (e j ω) ^ 2) (Nat.zero_le m))
    let K₂ := 5 * (M ^ 2 + 4 * M ^ 4 * (T : ℝ))
    let R₂ := 5 * (M ^ 4 * (1 + M) ^ 2 + M ^ 4 + 8 * M ^ 6 * (1 + (T : ℝ)))
    let A₂ := 3 * M ^ 2 * (T : ℝ) + 12 * K₂
    let B₂ := 3 * (T : ℝ) ^ 2 * M ^ 4 * (1 + M) ^ 2 + 12 * (T : ℝ) * R₂
    have hrec (m : ℕ) (hm : m ≤ N) :
        u m ≤ (A₂ * (h : ℝ)) * (∑ k ∈ Finset.range m, u k) + B₂ * (h : ℝ) ^ 2 := by
      let P_Ψ : Ω → ℝ := fun ω ↦ partialSups (fun n ↦ (hW.itoIntegral Ψ (n • h) ω) ^ 2) m
      have hPΨ_int : Integrable P_Ψ P :=
        integrable_partialSups_of_nonneg (fun _ _ ↦ sq_nonneg _) m fun n _ ↦
          (hW.memLp_itoIntegral hc hΨ_bi (n • h)).integrable_sq
      have hdom_int : Integrable (fun ω ↦
          3 * M ^ 2 * (T : ℝ) * (h : ℝ) * (∑ k ∈ Finset.range m, S₂ k ω) +
            3 * (T : ℝ) ^ 2 * M ^ 4 * (1 + M) ^ 2 * (h : ℝ) ^ 2 + 3 * P_Ψ ω) P :=
        (((integrable_finsetSum _ fun k _ ↦ hS₂_int k).const_mul _).add
          (integrable_const _)).add (hPΨ_int.const_mul 3)
      have hpt_S₂ : ∀ᵐ ω ∂P, S₂ m ω ≤
          3 * M ^ 2 * (T : ℝ) * (h : ℝ) * (∑ k ∈ Finset.range m, S₂ k ω) +
            3 * (T : ℝ) ^ 2 * M ^ 4 * (1 + M) ^ 2 * (h : ℝ) ^ 2 + 3 * P_Ψ ω :=
        hpt_ae.mono fun ω hω ↦ by
          dsimp only [S₂]; rw [partialSups_apply]
          refine Finset.sup'_le _ _ fun n hn ↦ ?_
          have hnm : n ≤ m := Finset.mem_Iic.mp hn
          have hnN : n ≤ N := hnm.trans hm
          have hnh : (n : ℝ) * (h : ℝ) ≤ T :=
            (mul_le_mul_of_nonneg_right (by exact_mod_cast hnN) (NNReal.coe_nonneg h)).trans hNh
          have hsq := (pow_le_pow_left₀ (abs_nonneg _) (hω n hnN) 2).trans
            (sq_sum_three_le _ _ _)
          rw [sq_abs, sq_abs] at hsq
          have hsum_cs : (M * (h : ℝ) * ∑ k ∈ Finset.range n, |e k ω|) ^ 2 ≤
              M ^ 2 * (T : ℝ) * (h : ℝ) * ∑ k ∈ Finset.range m, S₂ k ω := by
            have hcs := sq_sum_range_le n fun k ↦ |e k ω|
            simp_rw [sq_abs] at hcs
            have hsub_sum : ∑ k ∈ Finset.range n, (e k ω) ^ 2 ≤
                ∑ k ∈ Finset.range m, S₂ k ω :=
              (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hnm)
                fun _ _ _ ↦ sq_nonneg _).trans
                (Finset.sum_le_sum fun k _ ↦ le_partialSups_of_le (fun j ↦ (e j ω) ^ 2) le_rfl)
            calc (M * (h : ℝ) * ∑ k ∈ Finset.range n, |e k ω|) ^ 2
                = M ^ 2 * (h : ℝ) ^ 2 * (∑ k ∈ Finset.range n, |e k ω|) ^ 2 := by ring
              _ ≤ M ^ 2 * (h : ℝ) ^ 2 * ((n : ℝ) * ∑ k ∈ Finset.range m, S₂ k ω) :=
                  mul_le_mul_of_nonneg_left
                    (hcs.trans (mul_le_mul_of_nonneg_left hsub_sum (Nat.cast_nonneg n)))
                    (by positivity)
              _ = M ^ 2 * ((n : ℝ) * (h : ℝ)) * (h : ℝ) * ∑ k ∈ Finset.range m, S₂ k ω := by ring
              _ ≤ M ^ 2 * (T : ℝ) * (h : ℝ) * ∑ k ∈ Finset.range m, S₂ k ω :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_left hnh (sq_nonneg M)) (NNReal.coe_nonneg h))
                    (Finset.sum_nonneg fun k _ ↦
                      (sq_nonneg (e 0 ω)).trans
                        (le_partialSups_of_le (fun j ↦ (e j ω) ^ 2) (Nat.zero_le k)))
          have hdr2 : ((n : ℝ) * (M ^ 2 * (1 + M)) * (h : ℝ) ^ 2) ^ 2 ≤
              (T : ℝ) ^ 2 * M ^ 4 * (1 + M) ^ 2 * (h : ℝ) ^ 2 := by
            have hnh2 : ((n : ℝ) * (h : ℝ)) ^ 2 ≤ (T : ℝ) ^ 2 :=
              pow_le_pow_left₀ (by positivity) hnh 2
            calc ((n : ℝ) * (M ^ 2 * (1 + M)) * (h : ℝ) ^ 2) ^ 2
                = ((n : ℝ) * (h : ℝ)) ^ 2 * (M ^ 4 * (1 + M) ^ 2 * (h : ℝ) ^ 2) := by ring
              _ ≤ (T : ℝ) ^ 2 * (M ^ 4 * (1 + M) ^ 2 * (h : ℝ) ^ 2) :=
                  mul_le_mul_of_nonneg_right hnh2 (by positivity)
              _ = (T : ℝ) ^ 2 * M ^ 4 * (1 + M) ^ 2 * (h : ℝ) ^ 2 := by ring
          have hito_le : (hW.itoIntegral Ψ (n • h) ω) ^ 2 ≤ P_Ψ ω :=
            le_partialSups_of_le (fun j ↦ (hW.itoIntegral Ψ (j • h) ω) ^ 2) hnm
          linarith
      have hint_le := integral_mono_ae (hS₂_int m) hdom_int hpt_S₂
      rw [integral_add (f := fun ω ↦ 3 * M ^ 2 * ↑T * ↑h * ∑ k ∈ Finset.range m, S₂ k ω +
            3 * ↑T ^ 2 * M ^ 4 * (1 + M) ^ 2 * ↑h ^ 2)
          (((integrable_finsetSum _ fun k _ ↦ hS₂_int k).const_mul _).add
            (integrable_const _)) (hPΨ_int.const_mul 3),
        integral_add (f := fun ω ↦ 3 * M ^ 2 * ↑T * ↑h * ∑ k ∈ Finset.range m, S₂ k ω)
          ((integrable_finsetSum _ fun k _ ↦ hS₂_int k).const_mul _)
          (integrable_const _),
        integral_const_mul, integral_finsetSum _ fun k _ ↦ hS₂_int k,
        integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul] at hint_le
      have hdoob := (integral_partialSups_sq_itoIntegral_le hW hc hΨ_bi h m).trans
        (mul_le_mul_of_nonneg_left (hL2_Ψ m hm) (by positivity))
      have hek_le_u : ∑ k ∈ Finset.range m, ∫ ω, (e k ω) ^ 2 ∂P ≤
          ∑ k ∈ Finset.range m, u k :=
        Finset.sum_le_sum fun k hk ↦ by
          have hek_int : Integrable (fun ω ↦ (e k ω) ^ 2) P :=
            ((memLp_four_milsteinGrid_sub hW hc hY hμ hb hM hμ₀ hb₀ hb₁ h k).ae_eq
              (hind.mono fun ω hω ↦ by dsimp [e, Y']; rw [← hω (k • h)]) |>.mono_exponent
                (by norm_num)).integrable_sq
          exact integral_mono hek_int (hS₂_int k) fun ω ↦
            le_partialSups_of_le (fun j ↦ (e j ω) ^ 2) le_rfl
      have hK₂_le := mul_le_mul_of_nonneg_left hek_le_u (show 0 ≤ K₂ * (h : ℝ) by positivity)
      dsimp only [u, A₂, B₂] at hint_le ⊢
      linarith
    have hgron := sum_gronwall_le hu_nn (show 0 ≤ A₂ * (h : ℝ) by positivity)
      (show 0 ≤ B₂ * (h : ℝ) ^ 2 by positivity) hrec
    rw [← integral_congr_ae (hS₂_ae N)]
    refine hgron.trans ?_
    rw [milsteinStrongErrorConst_apply, abs_of_nonneg hM]
    have hNA : (N : ℝ) * (A₂ * (h : ℝ)) ≤ (T : ℝ) * A₂ := by
      calc (N : ℝ) * (A₂ * (h : ℝ)) = ((N : ℝ) * (h : ℝ)) * A₂ := by ring
        _ ≤ (T : ℝ) * A₂ := mul_le_mul_of_nonneg_right hNh (by positivity)
    have hexp : Real.exp ((N : ℝ) * (A₂ * (h : ℝ))) ≤ Real.exp ((T : ℝ) * A₂) :=
      Real.exp_le_exp.mpr hNA
    have hfac : 1 + (N : ℝ) * (A₂ * (h : ℝ)) * Real.exp ((N : ℝ) * (A₂ * (h : ℝ))) ≤
        1 + (T : ℝ) * A₂ * Real.exp ((T : ℝ) * A₂) := by
      linarith [mul_le_mul hNA hexp (Real.exp_pos _).le (by positivity)]
    calc B₂ * (h : ℝ) ^ 2 * (1 + (N : ℝ) * (A₂ * (h : ℝ)) * Real.exp ((N : ℝ) * (A₂ * (h : ℝ))))
        ≤ B₂ * (h : ℝ) ^ 2 * (1 + (T : ℝ) * A₂ * Real.exp ((T : ℝ) * A₂)) :=
          mul_le_mul_of_nonneg_left hfac (by positivity)
      _ = B₂ * (1 + (T : ℝ) * A₂ * Real.exp ((T : ℝ) * A₂)) * (h : ℝ) ^ 2 := by ring

/-- **Uniform fourth-moment strong order-$1$ convergence of the Milstein scheme**: for an
autonomous Brownian Itô SDE solution with $C_b^2(\mathbb{R})$ drift and diffusion bounded with
their first two derivatives by `M ≥ 0`, and any grid horizon `(N : ℝ) * (h : ℝ) ≤ T`,
$\mathbb{E}[\max_{n \le N} |Y^{\mathrm{Mil}}_n - Y_{nh}|^4] \le C_4(M, T)\,h^4$. -/
theorem integral_partialSups_milsteinGrid_sub_pow_four_le (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {μ b : ℝ → ℝ}
    (hY : IsBrownianItoProcess hW Y₀ (fun s ω ↦ μ (Y s ω)) (fun s ω ↦ b (Y s ω)) Y)
    (hμ : ContDiff ℝ 2 μ) (hb : ContDiff ℝ 2 b) {M : ℝ} (hM : 0 ≤ M)
    (hμ₀ : ∀ x, |μ x| ≤ M) (hμ₁ : ∀ x, |deriv μ x| ≤ M) (hμ₂ : ∀ x, |deriv (deriv μ) x| ≤ M)
    (hb₀ : ∀ x, |b x| ≤ M) (hb₁ : ∀ x, |deriv b x| ≤ M) (hb₂ : ∀ x, |deriv (deriv b) x| ≤ M)
    {T h : ℝ≥0} {N : ℕ} (hNh : (N : ℝ) * (h : ℝ) ≤ T) :
    ∫ ω, partialSups (fun n ↦
      (milsteinGrid μ b (deriv b) (fun k ↦ k • h) W Y₀ n ω - Y (n • h) ω) ^ 4) N ∂P ≤
      milsteinStrongFourthErrorConst M T * (h : ℝ) ^ 4 := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  rcases Nat.eq_zero_or_pos N with rfl | hN1
  · have h0 : ∫ ω, partialSups (fun n ↦
        (milsteinGrid μ b (deriv b) (fun k ↦ k • h) W Y₀ n ω - Y (n • h) ω) ^ 4) 0 ∂P = 0 := by
      refine integral_eq_zero_of_ae ((hY.zero_ae_eq hc).mono fun ω hY0 ↦ ?_)
      dsimp only; rw [partialSups_zero, zero_smul, milsteinGrid_zero, hY0, sub_self]
      norm_num
    rw [h0]; exact mul_nonneg (milsteinStrongFourthErrorConst_nonneg M T) (by positivity)
  · obtain ⟨hind, _⟩ := isItoProcess_canonical_autonomous hW hc hY hμ hb hμ₀ hb₀
    obtain ⟨Ψ, hΨ_bi, hpt_ae, _, hL4_Ψ⟩ :=
      exists_milsteinGrid_error_residual hW hc hY hμ hb hM hμ₀ hμ₁ hμ₂ hb₀ hb₁ hb₂ hN1 hNh
    let Y' := hW.itoProcess Y₀ (fun s ω ↦ μ (Y s ω)) (fun s ω ↦ b (Y s ω))
    let e : ℕ → Ω → ℝ := fun n ω ↦
      milsteinGrid μ b (deriv b) (fun k ↦ k • h) W Y₀ n ω - Y' (n • h) ω
    let S₄ : ℕ → Ω → ℝ := fun m ω ↦ partialSups (fun n ↦ (e n ω) ^ 4) m
    have hS₄_ae (m : ℕ) : S₄ m =ᵐ[P] fun ω ↦ partialSups (fun n ↦
        (milsteinGrid μ b (deriv b) (fun k ↦ k • h) W Y₀ n ω - Y (n • h) ω) ^ 4) m :=
      hind.mono fun ω hYY' ↦ congrArg (partialSups · m) <| funext fun n ↦ by
        dsimp only [e, Y']; rw [hYY' (n • h)]
    have hS₄_int (m : ℕ) : Integrable (S₄ m) P :=
      (integrable_partialSups_milsteinGrid_sub_pow_four hW hc hY hμ hb hM hμ₀ hb₀ hb₁ h m).congr
        (hS₄_ae m).symm
    let u : ℕ → ℝ := fun m ↦ ∫ ω, S₄ m ω ∂P
    have hu_nn (m : ℕ) (_ : m ≤ N) : 0 ≤ u m := integral_nonneg fun ω ↦
      (by positivity : (0 : ℝ) ≤ (e 0 ω) ^ 4).trans
        (le_partialSups_of_le (fun j ↦ (e j ω) ^ 4) (Nat.zero_le m))
    let K₄ := 125 * (M ^ 4 + 48 * M ^ 8 * (T : ℝ) ^ 2)
    let R₄ := 125 * (M ^ 8 * (1 + M) ^ 4 + M ^ 8 + 4608 * M ^ 12 * ((T : ℝ) ^ 2 + 36))
    let A₄ := 27 * M ^ 4 * (T : ℝ) ^ 3 + 3888 * (T : ℝ) * K₄
    let B₄ := 27 * (T : ℝ) ^ 4 * M ^ 8 * (1 + M) ^ 4 + 3888 * (T : ℝ) ^ 2 * R₄
    have hrec (m : ℕ) (hm : m ≤ N) :
        u m ≤ (A₄ * (h : ℝ)) * (∑ k ∈ Finset.range m, u k) + B₄ * (h : ℝ) ^ 4 := by
      obtain ⟨hQm_int, hQm_le⟩ := hL4_Ψ m hm
      let P_Ψ : Ω → ℝ := fun ω ↦ partialSups (fun n ↦ (hW.itoIntegral Ψ (n • h) ω) ^ 4) m
      have hPΨ_int : Integrable P_Ψ P := by
        refine integrable_partialSups_of_nonneg (fun _ _ ↦ by positivity) m fun n hn ↦ ?_
        have hQn_int : Integrable (fun ω ↦ (itoQuadVar Ψ (n • h) ω - itoQuadVar Ψ 0 ω) ^ 2) P := by
          have hQ_pqv := hW.isPredictableQuadVar_itoIntegral hc hΨ_bi
          refine hQm_int.mono'
            ((((hQ_pqv.integrable (n • h)).sub (hQ_pqv.integrable 0)).aestronglyMeasurable).pow 2)
            ((ae_monotone_itoQuadVar hΨ_bi.locallyBrownianIntegrable).mono fun ω hmono ↦ ?_)
          rw [itoQuadVar_zero_time, sub_zero, Real.norm_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (itoQuadVar_nonneg Ψ (n • h) ω)
            (hmono (nsmul_le_nsmul_left zero_le hn)) 2
        have hsub4 := hW.memLp_four_itoIntegral_sub hc hΨ_bi (zero_le : 0 ≤ n • h) hQn_int
        exact integrable_pow_four_of_memLp (hsub4.congr_norm
          (((hW.isStronglyPredictable_itoIntegral hc hΨ_bi).stronglyAdapted (n • h)).mono
            (ℱ.le _)).aestronglyMeasurable
          ((hW.itoIntegral_zero_ae_eq hc hΨ_bi).mono fun ω h0 ↦ by
            change ‖hW.itoIntegral Ψ (n • h) ω - hW.itoIntegral Ψ 0 ω‖ = _
            rw [h0, Pi.zero_apply, sub_zero]))
      have hdom_int : Integrable (fun ω ↦
          27 * M ^ 4 * (T : ℝ) ^ 3 * (h : ℝ) * (∑ k ∈ Finset.range m, S₄ k ω) +
            27 * (T : ℝ) ^ 4 * M ^ 8 * (1 + M) ^ 4 * (h : ℝ) ^ 4 + 27 * P_Ψ ω) P :=
        (((integrable_finsetSum _ fun k _ ↦ hS₄_int k).const_mul _).add
          (integrable_const _)).add (hPΨ_int.const_mul 27)
      have hpt_S₄ : ∀ᵐ ω ∂P, S₄ m ω ≤
          27 * M ^ 4 * (T : ℝ) ^ 3 * (h : ℝ) * (∑ k ∈ Finset.range m, S₄ k ω) +
            27 * (T : ℝ) ^ 4 * M ^ 8 * (1 + M) ^ 4 * (h : ℝ) ^ 4 + 27 * P_Ψ ω :=
        hpt_ae.mono fun ω hω ↦ by
          dsimp only [S₄]; rw [partialSups_apply]
          refine Finset.sup'_le _ _ fun n hn ↦ ?_
          have hnm : n ≤ m := Finset.mem_Iic.mp hn
          have hnN : n ≤ N := hnm.trans hm
          have hnh : (n : ℝ) * (h : ℝ) ≤ T :=
            (mul_le_mul_of_nonneg_right (by exact_mod_cast hnN) (NNReal.coe_nonneg h)).trans hNh
          have hp4 := (pow_le_pow_left₀ (abs_nonneg _) (hω n hnN) 4).trans
            (pow_four_sum_three_le _ _ _)
          rw [Even.pow_abs (by decide : Even 4), Even.pow_abs (by decide : Even 4)] at hp4
          have hsum_cs : (M * (h : ℝ) * ∑ k ∈ Finset.range n, |e k ω|) ^ 4 ≤
              M ^ 4 * (T : ℝ) ^ 3 * (h : ℝ) * ∑ k ∈ Finset.range m, S₄ k ω := by
            have hcs := pow_four_sum_range_le n fun k ↦ |e k ω|
            simp_rw [Even.pow_abs (by decide : Even 4)] at hcs
            have hsub_sum : ∑ k ∈ Finset.range n, (e k ω) ^ 4 ≤
                ∑ k ∈ Finset.range m, S₄ k ω :=
              (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hnm)
                fun _ _ _ ↦ by positivity).trans
                (Finset.sum_le_sum fun k _ ↦ le_partialSups_of_le (fun j ↦ (e j ω) ^ 4) le_rfl)
            have hnh3 : ((n : ℝ) * (h : ℝ)) ^ 3 ≤ (T : ℝ) ^ 3 :=
              pow_le_pow_left₀ (by positivity) hnh 3
            calc (M * (h : ℝ) * ∑ k ∈ Finset.range n, |e k ω|) ^ 4
                = M ^ 4 * (h : ℝ) ^ 4 * (∑ k ∈ Finset.range n, |e k ω|) ^ 4 := by ring
              _ ≤ M ^ 4 * (h : ℝ) ^ 4 * ((n : ℝ) ^ 3 * ∑ k ∈ Finset.range m, S₄ k ω) :=
                  mul_le_mul_of_nonneg_left
                    (hcs.trans (mul_le_mul_of_nonneg_left hsub_sum (by positivity)))
                    (by positivity)
              _ = M ^ 4 * ((n : ℝ) * (h : ℝ)) ^ 3 * (h : ℝ) * ∑ k ∈ Finset.range m, S₄ k ω := by
                  ring
              _ ≤ M ^ 4 * (T : ℝ) ^ 3 * (h : ℝ) * ∑ k ∈ Finset.range m, S₄ k ω :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_left hnh3 (by positivity)) (NNReal.coe_nonneg h))
                    (Finset.sum_nonneg fun k _ ↦
                      (by positivity : (0 : ℝ) ≤ (e 0 ω) ^ 4).trans
                        (le_partialSups_of_le (fun j ↦ (e j ω) ^ 4) (Nat.zero_le k)))
          have hdr4 : ((n : ℝ) * (M ^ 2 * (1 + M)) * (h : ℝ) ^ 2) ^ 4 ≤
              (T : ℝ) ^ 4 * M ^ 8 * (1 + M) ^ 4 * (h : ℝ) ^ 4 := by
            have hnh4 : ((n : ℝ) * (h : ℝ)) ^ 4 ≤ (T : ℝ) ^ 4 :=
              pow_le_pow_left₀ (by positivity) hnh 4
            calc ((n : ℝ) * (M ^ 2 * (1 + M)) * (h : ℝ) ^ 2) ^ 4
                = ((n : ℝ) * (h : ℝ)) ^ 4 * (M ^ 8 * (1 + M) ^ 4 * (h : ℝ) ^ 4) := by ring
              _ ≤ (T : ℝ) ^ 4 * (M ^ 8 * (1 + M) ^ 4 * (h : ℝ) ^ 4) :=
                  mul_le_mul_of_nonneg_right hnh4 (by positivity)
              _ = (T : ℝ) ^ 4 * M ^ 8 * (1 + M) ^ 4 * (h : ℝ) ^ 4 := by ring
          have hito_le : (hW.itoIntegral Ψ (n • h) ω) ^ 4 ≤ P_Ψ ω :=
            le_partialSups_of_le (fun j ↦ (hW.itoIntegral Ψ (j • h) ω) ^ 4) hnm
          linarith
      have hint_le := integral_mono_ae (hS₄_int m) hdom_int hpt_S₄
      rw [integral_add (f := fun ω ↦ 27 * M ^ 4 * ↑T ^ 3 * ↑h * ∑ k ∈ Finset.range m, S₄ k ω +
            27 * ↑T ^ 4 * M ^ 8 * (1 + M) ^ 4 * ↑h ^ 4)
          (((integrable_finsetSum _ fun k _ ↦ hS₄_int k).const_mul _).add
            (integrable_const _)) (hPΨ_int.const_mul 27),
        integral_add (f := fun ω ↦ 27 * M ^ 4 * ↑T ^ 3 * ↑h * ∑ k ∈ Finset.range m, S₄ k ω)
          ((integrable_finsetSum _ fun k _ ↦ hS₄_int k).const_mul _)
          (integrable_const _),
        integral_const_mul, integral_finsetSum _ fun k _ ↦ hS₄_int k,
        integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul] at hint_le
      have hdoob := (integral_partialSups_pow_four_itoIntegral_le hW hc hΨ_bi h m hQm_int).trans
        (mul_le_mul_of_nonneg_left hQm_le (by positivity))
      have hek_le_u : ∑ k ∈ Finset.range m, ∫ ω, (e k ω) ^ 4 ∂P ≤
          ∑ k ∈ Finset.range m, u k :=
        Finset.sum_le_sum fun k _ ↦ by
          have hek_int : Integrable (fun ω ↦ (e k ω) ^ 4) P :=
            integrable_pow_four_of_memLp
              ((memLp_four_milsteinGrid_sub hW hc hY hμ hb hM hμ₀ hb₀ hb₁ h k).ae_eq
                (hind.mono fun ω hω ↦ by dsimp [e, Y']; rw [← hω (k • h)]))
          exact integral_mono hek_int (hS₄_int k) fun ω ↦
            le_partialSups_of_le (fun j ↦ (e j ω) ^ 4) le_rfl
      have hK₄_le := mul_le_mul_of_nonneg_left hek_le_u
        (show 0 ≤ (T : ℝ) * K₄ * (h : ℝ) by positivity)
      dsimp only [u, A₄, B₄] at hint_le ⊢
      linarith
    have hgron := sum_gronwall_le hu_nn (show 0 ≤ A₄ * (h : ℝ) by positivity)
      (show 0 ≤ B₄ * (h : ℝ) ^ 4 by positivity) hrec
    rw [← integral_congr_ae (hS₄_ae N)]
    refine hgron.trans ?_
    rw [milsteinStrongFourthErrorConst_apply, abs_of_nonneg hM]
    have hNA : (N : ℝ) * (A₄ * (h : ℝ)) ≤ (T : ℝ) * A₄ := by
      calc (N : ℝ) * (A₄ * (h : ℝ)) = ((N : ℝ) * (h : ℝ)) * A₄ := by ring
        _ ≤ (T : ℝ) * A₄ := mul_le_mul_of_nonneg_right hNh (by positivity)
    have hexp : Real.exp ((N : ℝ) * (A₄ * (h : ℝ))) ≤ Real.exp ((T : ℝ) * A₄) :=
      Real.exp_le_exp.mpr hNA
    have hfac : 1 + (N : ℝ) * (A₄ * (h : ℝ)) * Real.exp ((N : ℝ) * (A₄ * (h : ℝ))) ≤
        1 + (T : ℝ) * A₄ * Real.exp ((T : ℝ) * A₄) := by
      linarith [mul_le_mul hNA hexp (Real.exp_pos _).le (by positivity)]
    calc B₄ * (h : ℝ) ^ 4 * (1 + (N : ℝ) * (A₄ * (h : ℝ)) * Real.exp ((N : ℝ) * (A₄ * (h : ℝ))))
        ≤ B₄ * (h : ℝ) ^ 4 * (1 + (T : ℝ) * A₄ * Real.exp ((T : ℝ) * A₄)) :=
          mul_le_mul_of_nonneg_left hfac (by positivity)
      _ = B₄ * (1 + (T : ℝ) * A₄ * Real.exp ((T : ℝ) * A₄)) * (h : ℝ) ^ 4 := by ring

end StrongOrderL2L4

end ProbabilityTheory

end
