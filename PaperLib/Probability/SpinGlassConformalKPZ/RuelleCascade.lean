module

public import PaperLib.Probability.SpinGlassConformalKPZ.ParisiFunctional
public import PaperLib.Probability.SpinGlassConformalKPZ.RuelleLaplace
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def

import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Probability.Distributions.Gaussian.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Ruelle Tree Parisi Evaluation, Leaf Decomposition, and Gaussian Covariance

Connects `cascadeExp` and `ruelle_log_ratio_iteratedLim` to `parisiCascade` and
`parisiDiscreteFunctional`, splits `RuelleState k B` into independent Pareto weight and Gaussian
subspaces `RuelleWeightState k B × RuelleGaussState k B`, decomposes `ruelleTreeZ` over leaves
`RuelleLeaf k B`, and proves equality in law between leaf Gaussian fields and the canonical
ultrametric Gaussian vector determined solely by `meetDepth`.
-/

@[expose] public section

open MeasureTheory Filter Finset Set
open scoped Topology ENNReal

namespace ProbabilityTheory

/-! ### Exact evaluation of `cascadeExp` at Parisi step parameters -/

section CascadeParisi

/-- Standard Parisi Gaussian increment `β * √(q_{r+1} - q_r)`. -/
noncomputable def parisiInc (β : ℝ) {k : ℕ} (q : Fin (k + 1) → ℝ) (r : Fin k) : ℝ :=
  β * √(q r.succ - q r.castSucc)

lemma parisiInc_def (β : ℝ) {k : ℕ} (q : Fin (k + 1) → ℝ) (r : Fin k) :
    parisiInc β q r = β * √(q r.succ - q r.castSucc) := rfl

/-- Squared-overlap Parisi Gaussian increment `β * √((q_{r+1}^2 - q_r^2) / 2)`. -/
noncomputable def parisiRadInc (β : ℝ) {k : ℕ} (q : Fin (k + 1) → ℝ) (r : Fin k) : ℝ :=
  β * √((q r.succ ^ 2 - q r.castSucc ^ 2) / 2)

lemma parisiRadInc_def (β : ℝ) {k : ℕ} (q : Fin (k + 1) → ℝ) (r : Fin k) :
    parisiRadInc β q r = β * √((q r.succ ^ 2 - q r.castSucc ^ 2) / 2) := rfl

@[simp]
lemma cascadeExp_succ {k : ℕ} (m a : Fin (k + 1) → ℝ) (G : ℝ → ℝ) (x : ℝ) :
    cascadeExp m a G x =
      (∫ z : ℝ, (cascadeExp (fun r ↦ m r.succ) (fun r ↦ a r.succ) G (x + a 0 * z)) ^ (m 0)
        ∂gaussianReal 0 1) ^ (1 / m 0) := rfl

lemma cascadeExp_pos {k : ℕ} (m a : Fin k → ℝ) {G : ℝ → ℝ} {A C : ℝ}
    (hm : ∀ r : Fin k, 0 < m r ∧ m r ≤ 1) (hG : AdmissibleLeaf G A C) (x : ℝ) :
    0 < cascadeExp m a G x := by
  obtain ⟨_, hcas⟩ := admissibleLeaf_cascadeExp m a G hm hG
  exact admissibleLeaf_pos hcas x

lemma cascadeExp_const_mul {k : ℕ} :
    ∀ (m a : Fin k → ℝ) (c : ℝ) {G : ℝ → ℝ} {A C : ℝ},
      0 < c → (∀ r : Fin k, 0 < m r ∧ m r ≤ 1) → AdmissibleLeaf G A C → ∀ x : ℝ,
      cascadeExp m a (fun y ↦ c * G y) x = c * cascadeExp m a G x := by
  induction k with
  | zero => intro _ _ c _ _ _ _ _ _ x; simp [cascadeExp_zero]
  | succ k ih =>
    intro m a c G A C hc hm hG x
    have hm0 : 0 < m 0 := (hm 0).1
    have hsub (y : ℝ) :
        cascadeExp (fun r ↦ m r.succ) (fun r ↦ a r.succ) (fun u ↦ c * G u) y =
          c * cascadeExp (fun r ↦ m r.succ) (fun r ↦ a r.succ) G y :=
      ih _ _ c hc (fun r ↦ hm r.succ) hG y
    rw [cascadeExp_succ, cascadeExp_succ]
    have hfn :
        (fun z : ℝ ↦
            (cascadeExp (fun r ↦ m r.succ) (fun r ↦ a r.succ)
              (fun u ↦ c * G u) (x + a 0 * z)) ^ (m 0)) =
          fun z : ℝ ↦ c ^ (m 0) *
            (cascadeExp (fun r ↦ m r.succ) (fun r ↦ a r.succ) G (x + a 0 * z)) ^ (m 0) := by
      ext z
      have hpos := cascadeExp_pos (fun r ↦ m r.succ) (fun r ↦ a r.succ)
        (fun r ↦ hm r.succ) hG (x + a 0 * z)
      rw [hsub, Real.mul_rpow hc.le hpos.le]
    rw [hfn, integral_const_mul]
    have hG_sub_pos :
        0 < ∫ z : ℝ,
          (cascadeExp (fun r ↦ m r.succ) (fun r ↦ a r.succ) G (x + a 0 * z)) ^ (m 0)
            ∂gaussianReal 0 1 := by
      obtain ⟨_, hcas⟩ := admissibleLeaf_cascadeExp (fun r ↦ m r.succ) (fun r ↦ a r.succ)
        G (fun r ↦ hm r.succ) hG
      set φ := cascadeExp (fun r ↦ m r.succ) (fun r ↦ a r.succ) G
      have hpos_z (z : ℝ) : 0 < (φ (x + a 0 * z)) ^ (m 0) :=
        Real.rpow_pos_of_pos (admissibleLeaf_pos hcas _) _
      have hcas_pos := cascadeExp_pos m a hm hG x
      by_contra hle
      push Not at hle
      have h0 : ∫ z : ℝ, (φ (x + a 0 * z)) ^ (m 0) ∂gaussianReal 0 1 = 0 :=
        le_antisymm hle (integral_nonneg fun z ↦ (hpos_z z).le)
      rw [cascadeExp_succ, h0, Real.zero_rpow (div_ne_zero one_ne_zero hm0.ne')] at hcas_pos
      exact lt_irrefl 0 hcas_pos
    rw [Real.mul_rpow (Real.rpow_nonneg hc.le _) hG_sub_pos.le,
      ← Real.rpow_mul hc.le, mul_one_div_cancel hm0.ne', Real.rpow_one]

lemma admissibleLeaf_cosh : AdmissibleLeaf Real.cosh 0 1 := by
  refine ⟨Real.continuous_cosh, zero_le_one, fun y ↦ ⟨?_, ?_⟩⟩
  · have hy : Real.exp (-|y|) ≤ Real.exp 0 := Real.exp_le_exp.mpr (by linarith [abs_nonneg y])
    simpa only [neg_zero, zero_sub, one_mul] using
      hy.trans (Real.exp_zero.symm ▸ Real.one_le_cosh y)
  · rw [zero_add, one_mul, Real.cosh_eq]
    have h1 : Real.exp y ≤ Real.exp |y| := Real.exp_le_exp.mpr (le_abs_self y)
    have h2 : Real.exp (-y) ≤ Real.exp |y| := Real.exp_le_exp.mpr (neg_le_abs y)
    linarith

lemma admissibleLeaf_two_cosh : AdmissibleLeaf (fun y ↦ 2 * Real.cosh y) (Real.log 2) 1 := by
  refine ⟨continuous_const.mul Real.continuous_cosh, zero_le_one, fun y ↦ ⟨?_, ?_⟩⟩
  · have h1 : Real.exp (-Real.log 2 - 1 * |y|) ≤ 2 * (1 : ℝ) := by
      have hexp : Real.exp (-Real.log 2 - 1 * |y|) = (2 : ℝ)⁻¹ * Real.exp (-|y|) := by
        rw [sub_eq_add_neg, Real.exp_add, Real.exp_neg, Real.exp_log two_pos, one_mul]
      rw [hexp]
      have he : Real.exp (-|y|) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [abs_nonneg y])
      linarith
    exact h1.trans (mul_le_mul_of_nonneg_left (Real.one_le_cosh y) (by positivity))
  · have he : 2 * Real.cosh y ≤ 2 * Real.exp |y| :=
      (mul_le_mul_of_nonneg_left (admissibleLeaf_cosh.2.2 y).2 (by positivity)).trans_eq
        (by simp)
    have hrew : Real.exp (Real.log 2 + 1 * |y|) = 2 * Real.exp |y| := by
      rw [Real.exp_add, Real.exp_log two_pos, one_mul]
    exact he.trans_eq hrew.symm

lemma admissibleLeaf_one : AdmissibleLeaf (fun _ : ℝ ↦ (1 : ℝ)) 0 0 := by
  refine ⟨continuous_const, le_rfl, fun _ ↦ ⟨?_, ?_⟩⟩ <;> simp

lemma admissibleLeaf_exp : AdmissibleLeaf Real.exp 0 1 := by
  refine ⟨Real.continuous_exp, zero_le_one, fun y ↦ ⟨?_, ?_⟩⟩
  · rw [neg_zero, zero_sub, one_mul]
    exact Real.exp_le_exp.mpr (by linarith [neg_abs_le y])
  · rw [zero_add, one_mul]
    exact Real.exp_le_exp.mpr (le_abs_self y)

theorem log_cascadeExp_parisiInc_cosh :
    ∀ {k : ℕ} (β : ℝ) (m : Fin k → ℝ) (q : Fin (k + 1) → ℝ),
      (∀ r : Fin k, 0 < m r ∧ m r ≤ 1) →
      ∀ x : ℝ, Real.log (cascadeExp m (parisiInc β q) Real.cosh x) = parisiCascade β k m q x
  | 0, _, _, _, _, x => by rw [cascadeExp_zero, parisiCascade_zero]
  | k + 1, β, m, q, hm, x => by
    have hm0 : 0 < m 0 := (hm 0).1
    let m' : Fin k → ℝ := fun r ↦ m r.succ
    let q' : Fin (k + 1) → ℝ := fun r ↦ q r.succ
    have hm' : ∀ r : Fin k, 0 < m' r ∧ m' r ≤ 1 := fun r ↦ hm r.succ
    have hsub (y : ℝ) :
        cascadeExp m' (parisiInc β q') Real.cosh y = Real.exp (parisiCascade β k m' q' y) := by
      have hpos := cascadeExp_pos m' (parisiInc β q') hm' admissibleLeaf_cosh y
      rw [← log_cascadeExp_parisiInc_cosh β m' q' hm' y, Real.exp_log hpos]
    have hfn :
        (fun z : ℝ ↦
            (cascadeExp m' (fun r ↦ parisiInc β q r.succ) Real.cosh
              (x + parisiInc β q 0 * z)) ^ (m 0)) =
          fun z : ℝ ↦
            Real.exp (m 0 * parisiCascade β k m' q' (x + β * √(q 1 - q 0) * z)) := by
      ext z
      have heq_inc : (fun r ↦ parisiInc β q r.succ) = parisiInc β q' := rfl
      have h0_inc : parisiInc β q 0 = β * √(q 1 - q 0) := rfl
      rw [heq_inc, h0_inc, hsub, ← Real.exp_mul, mul_comm _ (m 0)]
    have hcas_pos := cascadeExp_pos m (parisiInc β q) hm admissibleLeaf_cosh x
    have hint_pos :
        0 < ∫ z : ℝ,
          Real.exp (m 0 * parisiCascade β k m' q' (x + β * √(q 1 - q 0) * z))
            ∂gaussianReal 0 1 := by
      by_contra hle
      push Not at hle
      have h0 :
          ∫ z : ℝ, Real.exp (m 0 * parisiCascade β k m' q' (x + β * √(q 1 - q 0) * z))
            ∂gaussianReal 0 1 = 0 :=
        le_antisymm hle (integral_nonneg fun z ↦ (Real.exp_pos _).le)
      rw [cascadeExp_succ, hfn, h0, Real.zero_rpow (div_ne_zero one_ne_zero hm0.ne')] at hcas_pos
      exact lt_irrefl 0 hcas_pos
    rw [cascadeExp_succ, hfn, Real.log_rpow hint_pos, parisiCascade_succ,
      parisiStep_of_ne_zero β hm0.ne', parisiLogMoment_def, one_div]

theorem cascadeExp_parisiInc_two_cosh {k : ℕ} (β : ℝ) {m : Fin k → ℝ}
    (q : Fin (k + 1) → ℝ) (hm : ∀ r : Fin k, 0 < m r ∧ m r ≤ 1) (x : ℝ) :
    cascadeExp m (parisiInc β q) (fun y ↦ 2 * Real.cosh y) x =
      2 * Real.exp (parisiCascade β k m q x) := by
  rw [cascadeExp_const_mul m (parisiInc β q) 2 two_pos hm admissibleLeaf_cosh x]
  have hpos := cascadeExp_pos m (parisiInc β q) hm admissibleLeaf_cosh x
  rw [← Real.exp_log hpos, log_cascadeExp_parisiInc_cosh β m q hm x]

theorem cascadeExp_exp_eq :
    ∀ {k : ℕ} (m a : Fin k → ℝ), (∀ r : Fin k, 0 < m r ∧ m r ≤ 1) → ∀ x : ℝ,
      cascadeExp m a Real.exp x = Real.exp (x + (1 / 2 : ℝ) * ∑ i : Fin k, m i * a i ^ 2)
  | 0, _, _, _, x => by simp [cascadeExp_zero]
  | k + 1, m, a, hm, x => by
    have hm0 : 0 < m 0 := (hm 0).1
    let m' : Fin k → ℝ := fun r ↦ m r.succ
    let a' : Fin k → ℝ := fun r ↦ a r.succ
    have hsub (y : ℝ) :
        cascadeExp m' a' Real.exp y =
          Real.exp (y + (1 / 2 : ℝ) * ∑ i : Fin k, m' i * a' i ^ 2) :=
      cascadeExp_exp_eq m' a' (fun r ↦ hm r.succ) y
    set S' : ℝ := (1 / 2 : ℝ) * ∑ i : Fin k, m' i * a' i ^ 2
    have hfn :
        (fun z : ℝ ↦ (cascadeExp m' a' Real.exp (x + a 0 * z)) ^ (m 0)) =
          fun z : ℝ ↦ Real.exp (m 0 * (x + S')) * Real.exp ((m 0 * a 0) * z) := by
      ext z
      rw [hsub, ← Real.exp_mul, ← Real.exp_add]
      congr 1; ring
    have hmgf : (∫ z : ℝ, Real.exp ((m 0 * a 0) * z) ∂gaussianReal 0 1) =
        Real.exp ((m 0 * a 0) ^ 2 / 2) := by
      simpa [mgf] using congrFun (mgf_id_gaussianReal (μ := 0) (v := 1)) (m 0 * a 0)
    rw [cascadeExp_succ, hfn, integral_const_mul, hmgf, ← Real.exp_add,
      ← Real.exp_mul, Fin.sum_univ_succ]
    congr 1
    dsimp only [S', m', a']
    field_simp [hm0.ne']
    ring

theorem cascadeExp_parisiRadInc_exp {k : ℕ} (β : ℝ) {m : Fin k → ℝ}
    {q : Fin (k + 1) → ℝ} (hm : ∀ r : Fin k, 0 < m r ∧ m r ≤ 1)
    (hq : Monotone q) (hq0 : 0 ≤ q 0) :
    cascadeExp m (parisiRadInc β q) Real.exp 0 =
      Real.exp ((β ^ 2 / 4) * ∑ i : Fin k, m i * (q i.succ ^ 2 - q i.castSucc ^ 2)) := by
  rw [cascadeExp_exp_eq m (parisiRadInc β q) hm 0, zero_add]
  congr 1
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h1 : 0 ≤ q i.castSucc := hq0.trans (hq (Fin.zero_le _))
  have h2 : q i.castSucc ≤ q i.succ := hq (Fin.castSucc_le_succ i)
  have hnn : 0 ≤ (q i.succ ^ 2 - q i.castSucc ^ 2) / 2 := by nlinarith
  dsimp only [parisiRadInc]
  rw [mul_pow, Real.sq_sqrt hnn]
  ring

private lemma cascadeExp_one_eq :
    ∀ {k : ℕ} (m a : Fin k → ℝ), (∀ r : Fin k, 0 < m r ∧ m r ≤ 1) → ∀ x : ℝ,
      cascadeExp m a (fun _ ↦ (1 : ℝ)) x = 1
  | 0, _, _, _, _ => by simp [cascadeExp_zero]
  | _ + 1, m, a, hm, x => by
    rw [cascadeExp_succ]
    have hinner (z : ℝ) :
        (cascadeExp (fun r ↦ m r.succ) (fun r ↦ a r.succ)
          (fun _ ↦ (1 : ℝ)) (x + a 0 * z)) ^ (m 0) = 1 := by
      rw [cascadeExp_one_eq _ _ (fun r ↦ hm r.succ) _, Real.one_rpow]
    simp_rw [hinner]
    rw [integral_const, probReal_univ, one_smul, Real.one_rpow]

theorem ruelle_parisi_iteratedLim (β h : ℝ) {k : ℕ} {m : Fin k → ℝ}
    {q : Fin (k + 1) → ℝ} (hm : StrictRuelleWeights m) (hq : Monotone q) (hq0 : 0 ≤ q 0) :
    IteratedLim k
      (fun B ↦ ∫ ω : RuelleState k B,
          ((Real.log (ruelleTreeZ m (parisiInc β q) B (fun y ↦ 2 * Real.cosh y) h ω) -
              Real.log (ruelleTreeZ m (parisiInc β q) B (fun _ ↦ 1) h ω)) -
            (Real.log (ruelleTreeZ m (parisiRadInc β q) B Real.exp 0 ω) -
              Real.log (ruelleTreeZ m (parisiRadInc β q) B (fun _ ↦ 1) 0 ω)))
        ∂ruelleMeasure k B)
      (parisiDiscreteFunctional β h k m q) := by
  have hm_nn : ∀ r : Fin k, 0 < m r ∧ m r ≤ 1 := fun r ↦ ⟨(hm.1 r).1, (hm.1 r).2.le⟩
  have h1 := ruelle_log_ratio_iteratedLim m (parisiInc β q) hm
    admissibleLeaf_two_cosh admissibleLeaf_one h
  have h2 := ruelle_log_ratio_iteratedLim m (parisiRadInc β q) hm
    admissibleLeaf_exp admissibleLeaf_one 0
  have hL1 :
      Real.log (cascadeExp m (parisiInc β q) (fun y ↦ 2 * Real.cosh y) h) -
          Real.log (cascadeExp m (parisiInc β q) (fun _ ↦ 1) h) =
        Real.log 2 + parisiCascade β k m q h := by
    rw [cascadeExp_parisiInc_two_cosh β q hm_nn h, cascadeExp_one_eq m _ hm_nn h,
      Real.log_one, sub_zero, Real.log_mul two_ne_zero (Real.exp_pos _).ne', Real.log_exp]
  have hL2 :
      Real.log (cascadeExp m (parisiRadInc β q) Real.exp 0) -
          Real.log (cascadeExp m (parisiRadInc β q) (fun _ ↦ 1) 0) =
        (β ^ 2 / 4) * ∑ i : Fin k, m i * (q i.succ ^ 2 - q i.castSucc ^ 2) := by
    rw [cascadeExp_parisiRadInc_exp β hm_nn hq hq0, cascadeExp_one_eq m _ hm_nn 0,
      Real.log_one, sub_zero, Real.log_exp]
  have hsub := iteratedLim_sub h1 h2
  rw [hL1, hL2, ← parisiDiscreteFunctional_def] at hsub
  refine iteratedLim_congr (fun B hB ↦ ?_) hsub
  have hi1 := integrable_log_ruelleTreeZ m (parisiInc β q) B admissibleLeaf_two_cosh hB h
  have hi2 := integrable_log_ruelleTreeZ m (parisiInc β q) B admissibleLeaf_one hB h
  have hi3 := integrable_log_ruelleTreeZ m (parisiRadInc β q) B admissibleLeaf_exp hB 0
  have hi4 := integrable_log_ruelleTreeZ m (parisiRadInc β q) B admissibleLeaf_one hB 0
  exact (integral_sub (hi1.sub hi2) (hi3.sub hi4)).symm

end CascadeParisi

/-! ### Weight/Gaussian state splitting and leaf decomposition -/

section LeafDecomposition

/-- Recursive Pareto-weight state space of a `k`-level Ruelle tree. -/
abbrev RuelleWeightState : (k : ℕ) → (Fin k → ℕ) → Type
  | 0, _ => Unit
  | k + 1, B => Fin (B 0) → ℝ × RuelleWeightState k (B ∘ Fin.succ)

/-- Recursive Gaussian-increment state space of a `k`-level Ruelle tree. -/
abbrev RuelleGaussState : (k : ℕ) → (Fin k → ℕ) → Type
  | 0, _ => Unit
  | k + 1, B => Fin (B 0) → ℝ × RuelleGaussState k (B ∘ Fin.succ)

instance instMeasurableSpaceRuelleWeightState :
    ∀ {k : ℕ} (B : Fin k → ℕ), MeasurableSpace (RuelleWeightState k B)
  | 0, _ => inferInstanceAs (MeasurableSpace Unit)
  | _ + 1, B =>
    @MeasurableSpace.pi _ _ fun _ ↦
      @Prod.instMeasurableSpace _ _ _ (instMeasurableSpaceRuelleWeightState (B ∘ Fin.succ))

instance instMeasurableSpaceRuelleGaussState :
    ∀ {k : ℕ} (B : Fin k → ℕ), MeasurableSpace (RuelleGaussState k B)
  | 0, _ => inferInstanceAs (MeasurableSpace Unit)
  | _ + 1, B =>
    @MeasurableSpace.pi _ _ fun _ ↦
      @Prod.instMeasurableSpace _ _ _ (instMeasurableSpaceRuelleGaussState (B ∘ Fin.succ))

/-- Product probability measure on `RuelleWeightState k B`. -/
noncomputable def ruelleWeightMeasure :
    (k : ℕ) → (B : Fin k → ℕ) → Measure (RuelleWeightState k B)
  | 0, _ => Measure.dirac ()
  | k + 1, B =>
    Measure.pi fun _ : Fin (B 0) ↦
      unitIntervalMeasure.prod (ruelleWeightMeasure k (B ∘ Fin.succ))

/-- Product probability measure on `RuelleGaussState k B`. -/
noncomputable def ruelleGaussMeasure :
    (k : ℕ) → (B : Fin k → ℕ) → Measure (RuelleGaussState k B)
  | 0, _ => Measure.dirac ()
  | k + 1, B =>
    Measure.pi fun _ : Fin (B 0) ↦
      (gaussianReal 0 1).prod (ruelleGaussMeasure k (B ∘ Fin.succ))

instance instIsProbabilityMeasureRuelleWeightMeasure :
    ∀ (k : ℕ) (B : Fin k → ℕ), IsProbabilityMeasure (ruelleWeightMeasure k B)
  | 0, _ => Measure.dirac.isProbabilityMeasure
  | k + 1, B =>
    let μ₀ := unitIntervalMeasure.prod (ruelleWeightMeasure k (B ∘ Fin.succ))
    have hsub : IsProbabilityMeasure (ruelleWeightMeasure k (B ∘ Fin.succ)) :=
      instIsProbabilityMeasureRuelleWeightMeasure k (B ∘ Fin.succ)
    have hprod : IsProbabilityMeasure μ₀ :=
      @Measure.prod.instIsProbabilityMeasure _ _ _ _ _ _
        instIsProbabilityMeasureUnitIntervalMeasure hsub
    @Measure.pi.instIsProbabilityMeasure _ _ _ _ (fun _ : Fin (B 0) ↦ μ₀) (fun _ ↦ hprod)

instance instIsProbabilityMeasureRuelleGaussMeasure :
    ∀ (k : ℕ) (B : Fin k → ℕ), IsProbabilityMeasure (ruelleGaussMeasure k B)
  | 0, _ => Measure.dirac.isProbabilityMeasure
  | k + 1, B =>
    let μ₀ := (gaussianReal 0 1).prod (ruelleGaussMeasure k (B ∘ Fin.succ))
    have hsub : IsProbabilityMeasure (ruelleGaussMeasure k (B ∘ Fin.succ)) :=
      instIsProbabilityMeasureRuelleGaussMeasure k (B ∘ Fin.succ)
    have hprod : IsProbabilityMeasure μ₀ :=
      @Measure.prod.instIsProbabilityMeasure _ _ _ _ _ _ inferInstance hsub
    @Measure.pi.instIsProbabilityMeasure _ _ _ _ (fun _ : Fin (B 0) ↦ μ₀) (fun _ ↦ hprod)

/-- Weight projection from `RuelleState k B`. -/
def stateWeight : ∀ {k : ℕ} {B : Fin k → ℕ}, RuelleState k B → RuelleWeightState k B
  | 0, _, _ => ()
  | _ + 1, _, ω => fun i ↦ ((ω i).1, stateWeight (ω i).2.2)

/-- Gaussian projection from `RuelleState k B`. -/
def stateGauss : ∀ {k : ℕ} {B : Fin k → ℕ}, RuelleState k B → RuelleGaussState k B
  | 0, _, _ => ()
  | _ + 1, _, ω => fun i ↦ ((ω i).2.1, stateGauss (ω i).2.2)

/-- Inverse recombination of `RuelleWeightState k B × RuelleGaussState k B` into
`RuelleState k B`. -/
def ruelleStateCombine :
    ∀ {k : ℕ} {B : Fin k → ℕ},
      RuelleWeightState k B × RuelleGaussState k B → RuelleState k B
  | 0, _, _ => ()
  | _ + 1, _, ⟨ωW, ωG⟩ =>
    fun i ↦ ((ωW i).1, (ωG i).1, ruelleStateCombine ((ωW i).2, (ωG i).2))

@[simp]
lemma stateWeight_ruelleStateCombine :
    ∀ {k : ℕ} {B : Fin k → ℕ} (p : RuelleWeightState k B × RuelleGaussState k B),
      stateWeight (ruelleStateCombine p) = p.1
  | 0, _, ⟨(), _⟩ => rfl
  | _ + 1, _, ⟨ωW, ωG⟩ => by
    funext i
    exact Prod.ext rfl (stateWeight_ruelleStateCombine ((ωW i).2, (ωG i).2))

@[simp]
lemma stateGauss_ruelleStateCombine :
    ∀ {k : ℕ} {B : Fin k → ℕ} (p : RuelleWeightState k B × RuelleGaussState k B),
      stateGauss (ruelleStateCombine p) = p.2
  | 0, _, ⟨_, ()⟩ => rfl
  | _ + 1, _, ⟨ωW, ωG⟩ => by
    funext i
    exact Prod.ext rfl (stateGauss_ruelleStateCombine ((ωW i).2, (ωG i).2))

@[simp]
lemma ruelleStateCombine_stateWeight_stateGauss :
    ∀ {k : ℕ} {B : Fin k → ℕ} (ω : RuelleState k B),
      ruelleStateCombine (stateWeight ω, stateGauss ω) = ω
  | 0, _, () => rfl
  | _ + 1, _, ω => by
    funext i
    exact Prod.ext rfl (Prod.ext rfl (ruelleStateCombine_stateWeight_stateGauss (ω i).2.2))

@[fun_prop]
lemma measurable_stateWeight :
    ∀ {k : ℕ} (B : Fin k → ℕ), Measurable (stateWeight (k := k) (B := B))
  | 0, _ => measurable_const
  | _ + 1, B =>
    measurable_pi_iff.mpr fun i ↦
      (measurable_fst.comp (measurable_pi_apply i)).prodMk
        ((measurable_stateWeight (B ∘ Fin.succ)).comp
          (measurable_snd.comp (measurable_snd.comp (measurable_pi_apply i))))

@[fun_prop]
lemma measurable_stateGauss :
    ∀ {k : ℕ} (B : Fin k → ℕ), Measurable (stateGauss (k := k) (B := B))
  | 0, _ => measurable_const
  | _ + 1, B =>
    measurable_pi_iff.mpr fun i ↦
      (measurable_fst.comp (measurable_snd.comp (measurable_pi_apply i))).prodMk
        ((measurable_stateGauss (B ∘ Fin.succ)).comp
          (measurable_snd.comp (measurable_snd.comp (measurable_pi_apply i))))

@[fun_prop]
lemma measurable_ruelleStateCombine :
    ∀ {k : ℕ} (B : Fin k → ℕ), Measurable (ruelleStateCombine (k := k) (B := B))
  | 0, _ => measurable_const
  | _ + 1, B =>
    measurable_pi_iff.mpr fun i ↦
      (measurable_fst.comp ((measurable_pi_apply i).comp measurable_fst)).prodMk
        ((measurable_fst.comp ((measurable_pi_apply i).comp measurable_snd)).prodMk
          ((measurable_ruelleStateCombine (B ∘ Fin.succ)).comp
            ((measurable_snd.comp ((measurable_pi_apply i).comp measurable_fst)).prodMk
              (measurable_snd.comp ((measurable_pi_apply i).comp measurable_snd)))))

/-- Measurable equivalence splitting `RuelleState k B` into Pareto weights and Gaussians. -/
def ruelleStateSplit (k : ℕ) (B : Fin k → ℕ) :
    RuelleState k B ≃ᵐ RuelleWeightState k B × RuelleGaussState k B where
  toFun ω := (stateWeight ω, stateGauss ω)
  invFun := ruelleStateCombine
  left_inv := ruelleStateCombine_stateWeight_stateGauss
  right_inv p := Prod.ext (stateWeight_ruelleStateCombine p) (stateGauss_ruelleStateCombine p)
  measurable_toFun := (measurable_stateWeight B).prodMk (measurable_stateGauss B)
  measurable_invFun := measurable_ruelleStateCombine B

theorem measurePreserving_ruelleStateSplit :
    ∀ (k : ℕ) (B : Fin k → ℕ),
      MeasurePreserving (ruelleStateSplit k B) (ruelleMeasure k B)
        ((ruelleWeightMeasure k B).prod (ruelleGaussMeasure k B))
  | 0, B => by
    refine ⟨(ruelleStateSplit 0 B).measurable, ?_⟩
    exact Measure.ext fun s hs ↦ by
      rw [MeasurableEquiv.map_apply]
      change (Measure.dirac () : Measure (RuelleState 0 B)) (⇑(ruelleStateSplit 0 B) ⁻¹' s) =
        ((Measure.dirac () : Measure (RuelleWeightState 0 B)).prod
          (Measure.dirac () : Measure (RuelleGaussState 0 B))) s
      rw [Measure.dirac_prod_dirac,
        Measure.dirac_apply' _ (hs.preimage (ruelleStateSplit 0 B).measurable),
        Measure.dirac_apply' _ hs]
      rfl
  | k + 1, B => by
    have ih := measurePreserving_ruelleStateSplit k (B ∘ Fin.succ)
    let f₀ : ℝ × ℝ × RuelleState k (B ∘ Fin.succ) →
        (ℝ × RuelleWeightState k (B ∘ Fin.succ)) ×
        (ℝ × RuelleGaussState k (B ∘ Fin.succ)) :=
      fun x ↦ ((x.1, stateWeight x.2.2), (x.2.1, stateGauss x.2.2))
    let μ₁ : Measure ℝ := unitIntervalMeasure
    let μ₂ : Measure ℝ := gaussianReal 0 1
    let μ₃ : Measure (RuelleWeightState k (B ∘ Fin.succ)) :=
      ruelleWeightMeasure k (B ∘ Fin.succ)
    let μ₄ : Measure (RuelleGaussState k (B ∘ Fin.succ)) :=
      ruelleGaussMeasure k (B ∘ Fin.succ)
    let μW₀ := μ₁.prod μ₃
    let μG₀ := μ₂.prod μ₄
    have hm1 : MeasurePreserving
        (fun x : ℝ × ℝ × RuelleState k (B ∘ Fin.succ) ↦
          (x.1, (x.2.1, ruelleStateSplit k (B ∘ Fin.succ) x.2.2)))
        (μ₁.prod (μ₂.prod (ruelleMeasure k (B ∘ Fin.succ))))
        (μ₁.prod (μ₂.prod (μ₃.prod μ₄))) :=
      (MeasurePreserving.id _).prod ((MeasurePreserving.id _).prod ih)
    let e : (ℝ × ℝ × (RuelleWeightState k (B ∘ Fin.succ) ×
          RuelleGaussState k (B ∘ Fin.succ))) ≃ᵐ
        ((ℝ × RuelleWeightState k (B ∘ Fin.succ)) ×
          (ℝ × RuelleGaussState k (B ∘ Fin.succ))) :=
      { toFun y := ((y.1, y.2.2.1), (y.2.1, y.2.2.2))
        invFun z := (z.1.1, z.2.1, (z.1.2, z.2.2))
        left_inv y := by rcases y with ⟨a, b, c, d⟩; rfl
        right_inv z := by rcases z with ⟨⟨a, c⟩, ⟨b, d⟩⟩; rfl
        measurable_toFun :=
          (measurable_fst.prodMk (measurable_fst.comp (measurable_snd.comp measurable_snd))).prodMk
            ((measurable_fst.comp measurable_snd).prodMk
              (measurable_snd.comp (measurable_snd.comp measurable_snd)))
        measurable_invFun :=
          (measurable_fst.comp measurable_fst).prodMk
            ((measurable_fst.comp measurable_snd).prodMk
              ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))) }
    have hm2 :
        MeasurePreserving e (μ₁.prod (μ₂.prod (μ₃.prod μ₄))) (μW₀.prod μG₀) := by
      classical
      refine ⟨e.measurable, ?_⟩
      refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
      rw [MeasurableEquiv.map_apply]
      have hst : MeasurableSet (e ⁻¹' (s ×ˢ t)) := (hs.prod ht).preimage e.measurable
      rw [Measure.prod_apply hst]
      have hp1 (a : ℝ) : MeasurableSet (Prod.mk a ⁻¹' (e ⁻¹' (s ×ˢ t))) :=
        hst.preimage measurable_prodMk_left
      have hp2 (a b : ℝ) :
          MeasurableSet (Prod.mk b ⁻¹' (Prod.mk a ⁻¹' (e ⁻¹' (s ×ˢ t)))) :=
        (hp1 a).preimage measurable_prodMk_left
      have h_outer (a : ℝ) :
          (μ₂.prod (μ₃.prod μ₄)) (Prod.mk a ⁻¹' (e ⁻¹' (s ×ˢ t))) =
            μ₃ (Prod.mk a ⁻¹' s) * μG₀ t := by
        rw [Measure.prod_apply (hp1 a)]
        have h_inner (b : ℝ) :
            (μ₃.prod μ₄) (Prod.mk b ⁻¹' (Prod.mk a ⁻¹' (e ⁻¹' (s ×ˢ t)))) =
              μ₃ (Prod.mk a ⁻¹' s) * μ₄ (Prod.mk b ⁻¹' t) := by
          rw [Measure.prod_apply (hp2 a b)]
          have hset (c : RuelleWeightState k (B ∘ Fin.succ)) :
              Prod.mk c ⁻¹' (Prod.mk b ⁻¹' (Prod.mk a ⁻¹' (e ⁻¹' (s ×ˢ t)))) =
                if (a, c) ∈ s then Prod.mk b ⁻¹' t else ∅ := by
            ext d
            by_cases hac : (a, c) ∈ s
            · simp only [Set.mem_preimage, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk,
                Set.mem_prod, e, hac, true_and, ↓reduceIte]
            · simp only [Set.mem_preimage, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk,
                Set.mem_prod, e, hac, false_and, ↓reduceIte, Set.mem_empty_iff_false]
          have hμset (c : RuelleWeightState k (B ∘ Fin.succ)) :
              μ₄ (if (a, c) ∈ s then Prod.mk b ⁻¹' t else ∅) =
                if (a, c) ∈ s then μ₄ (Prod.mk b ⁻¹' t) else 0 := by
            split_ifs <;> simp
          simp_rw [hset, hμset]
          have hmeas_c : MeasurableSet (Prod.mk a ⁻¹' s) := hs.preimage measurable_prodMk_left
          calc ∫⁻ c, (if (a, c) ∈ s then μ₄ (Prod.mk b ⁻¹' t) else 0) ∂μ₃
              = ∫⁻ c, (Prod.mk a ⁻¹' s).indicator
                  (fun _ ↦ μ₄ (Prod.mk b ⁻¹' t)) c ∂μ₃ := rfl
            _ = μ₃ (Prod.mk a ⁻¹' s) * μ₄ (Prod.mk b ⁻¹' t) := by
                rw [lintegral_indicator hmeas_c, lintegral_const,
                  Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, mul_comm]
        calc ∫⁻ b, (μ₃.prod μ₄)
              (Prod.mk b ⁻¹' (Prod.mk a ⁻¹' (e ⁻¹' (s ×ˢ t)))) ∂μ₂
            = ∫⁻ b, μ₃ (Prod.mk a ⁻¹' s) * μ₄ (Prod.mk b ⁻¹' t) ∂μ₂ := by
              congr 1; ext b; exact h_inner b
          _ = μ₃ (Prod.mk a ⁻¹' s) * μG₀ t := by
              rw [lintegral_const_mul _ (measurable_measure_prodMk_left ht)]
              congr 1
              exact (Measure.prod_apply ht).symm
      calc ∫⁻ a, (μ₂.prod (μ₃.prod μ₄))
            (Prod.mk a ⁻¹' (e ⁻¹' (s ×ˢ t))) ∂μ₁
          = ∫⁻ a, μ₃ (Prod.mk a ⁻¹' s) * μG₀ t ∂μ₁ := by
            congr 1; ext a; exact h_outer a
        _ = μW₀ s * μG₀ t := by
            rw [lintegral_mul_const _ (measurable_measure_prodMk_left hs)]
            congr 1
            exact (Measure.prod_apply hs).symm
    have hmp₀ : MeasurePreserving f₀
        (μ₁.prod (μ₂.prod (ruelleMeasure k (B ∘ Fin.succ)))) (μW₀.prod μG₀) :=
      hm2.comp hm1
    have hpi := measurePreserving_pi _ _ (fun _ : Fin (B 0) ↦ hmp₀)
    have hsplit := measurePreserving_arrowProdEquivProdArrow
      (ℝ × RuelleWeightState k (B ∘ Fin.succ)) (ℝ × RuelleGaussState k (B ∘ Fin.succ))
      (Fin (B 0)) (fun _ ↦ μW₀) (fun _ ↦ μG₀)
    exact hsplit.comp hpi

lemma measurePreserving_stateWeight (k : ℕ) (B : Fin k → ℕ) :
    MeasurePreserving (stateWeight (k := k) (B := B))
      (ruelleMeasure k B) (ruelleWeightMeasure k B) :=
  (measurePreserving_fst (μ := ruelleWeightMeasure k B) (ν := ruelleGaussMeasure k B)).comp
    (measurePreserving_ruelleStateSplit k B)

lemma measurePreserving_stateGauss (k : ℕ) (B : Fin k → ℕ) :
    MeasurePreserving (stateGauss (k := k) (B := B))
      (ruelleMeasure k B) (ruelleGaussMeasure k B) :=
  (measurePreserving_snd (μ := ruelleWeightMeasure k B) (ν := ruelleGaussMeasure k B)).comp
    (measurePreserving_ruelleStateSplit k B)

/-- Leaf path in a `k`-level Ruelle tree with branching `B`. -/
def RuelleLeaf : (k : ℕ) → (Fin k → ℕ) → Type
  | 0, _ => Unit
  | k + 1, B => Fin (B 0) × RuelleLeaf k (B ∘ Fin.succ)

instance instFintypeRuelleLeaf : ∀ {k : ℕ} (B : Fin k → ℕ), Fintype (RuelleLeaf k B)
  | 0, _ => inferInstanceAs (Fintype Unit)
  | _ + 1, B => @instFintypeProd _ _ _ (instFintypeRuelleLeaf (B ∘ Fin.succ))

instance instDecidableEqRuelleLeaf : ∀ {k : ℕ} (B : Fin k → ℕ), DecidableEq (RuelleLeaf k B)
  | 0, _ => inferInstanceAs (DecidableEq Unit)
  | _ + 1, B => @instDecidableEqProd _ _ _ (instDecidableEqRuelleLeaf (B ∘ Fin.succ))

/-- Unnormalized Pareto leaf weight along path `α : RuelleLeaf k B`. -/
noncomputable def leafWeight :
    ∀ {k : ℕ}, (Fin k → ℝ) → (B : Fin k → ℕ) →
      RuelleWeightState k B → RuelleLeaf k B → ℝ
  | 0, _, _, _, _ => 1
  | _ + 1, m, B, ωW, α =>
    paretoWeight (m 0) (B 0) (ωW α.1).1 *
      leafWeight (fun r ↦ m r.succ) (B ∘ Fin.succ) (ωW α.1).2 α.2

@[simp]
lemma leafWeight_zero (m : Fin 0 → ℝ) (B : Fin 0 → ℕ) (ωW : RuelleWeightState 0 B)
    (α : RuelleLeaf 0 B) : leafWeight m B ωW α = 1 := rfl

@[simp]
lemma leafWeight_succ {k : ℕ} (m : Fin (k + 1) → ℝ) (B : Fin (k + 1) → ℕ)
    (ωW : RuelleWeightState (k + 1) B) (α : RuelleLeaf (k + 1) B) :
    leafWeight m B ωW α =
      paretoWeight (m 0) (B 0) (ωW α.1).1 *
        leafWeight (fun r ↦ m r.succ) (B ∘ Fin.succ) (ωW α.1).2 α.2 := rfl

/-- Standard Gaussian coordinate along path `α` at depth `r`. -/
def leafGaussCoord :
    ∀ {k : ℕ} {B : Fin k → ℕ}, RuelleGaussState k B → RuelleLeaf k B → Fin k → ℝ
  | 0, _, _, _, r => Fin.elim0 r
  | _ + 1, _, ωG, α, r =>
    Fin.cases (ωG α.1).1 (fun r' ↦ leafGaussCoord (ωG α.1).2 α.2 r') r

/-- Weighted Gaussian field at leaf `α` with increments `a`. -/
def leafField {k : ℕ} {B : Fin k → ℕ} (a : Fin k → ℝ) (ωG : RuelleGaussState k B)
    (α : RuelleLeaf k B) : ℝ :=
  ∑ r : Fin k, a r * leafGaussCoord ωG α r

@[simp]
lemma leafField_zero {B : Fin 0 → ℕ} (a : Fin 0 → ℝ) (ωG : RuelleGaussState 0 B)
    (α : RuelleLeaf 0 B) : leafField a ωG α = 0 := by simp [leafField]

@[simp]
lemma leafField_succ {k : ℕ} {B : Fin (k + 1) → ℕ} (a : Fin (k + 1) → ℝ)
    (ωG : RuelleGaussState (k + 1) B) (α : RuelleLeaf (k + 1) B) :
    leafField a ωG α =
      a 0 * (ωG α.1).1 + leafField (fun r ↦ a r.succ) (ωG α.1).2 α.2 := by
  simp [leafField, Fin.sum_univ_succ, leafGaussCoord]

/-- Total unnormalized Ruelle cascade weight `Z = ∑ α, leafWeight m B ωW α`. -/
noncomputable def ruelleTotalZ {k : ℕ} (m : Fin k → ℝ) (B : Fin k → ℕ)
    (ωW : RuelleWeightState k B) : ℝ :=
  ∑ α : RuelleLeaf k B, leafWeight m B ωW α

lemma ruelleTotalZ_def {k : ℕ} (m : Fin k → ℝ) (B : Fin k → ℕ)
    (ωW : RuelleWeightState k B) :
    ruelleTotalZ m B ωW = ∑ α : RuelleLeaf k B, leafWeight m B ωW α := rfl

theorem ruelleTreeZ_eq_sum_leafWeight :
    ∀ {k : ℕ} (m a : Fin k → ℝ) (B : Fin k → ℕ) (G : ℝ → ℝ) (x : ℝ)
      (ω : RuelleState k B),
      ruelleTreeZ m a B G x ω =
        ∑ α : RuelleLeaf k B,
          leafWeight m B (stateWeight ω) α * G (x + leafField a (stateGauss ω) α)
  | 0, m, a, B, G, x, ω => by
    rw [ruelleTreeZ_zero]
    have h1 : ∀ α : RuelleLeaf 0 B,
        leafWeight m B (stateWeight ω) α * G (x + leafField a (stateGauss ω) α) = G x :=
      fun _ ↦ by rw [leafWeight_zero, leafField_zero, one_mul, add_zero]
    have hsum : (∑ α : RuelleLeaf 0 B,
        leafWeight m B (stateWeight ω) α * G (x + leafField a (stateGauss ω) α)) =
        ∑ _ : Unit, G x :=
      Finset.sum_congr rfl fun α _ ↦ h1 α
    rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_unit, one_smul]
  | k + 1, m, a, B, G, x, ω => by
    change ∑ i : Fin (B 0), paretoWeight (m 0) (B 0) (ω i).1 *
        ruelleTreeZ (fun r ↦ m r.succ) (fun r ↦ a r.succ) (B ∘ Fin.succ) G
          (x + a 0 * (ω i).2.1) (ω i).2.2 = _
    have hsub (i : Fin (B 0)) :
        ruelleTreeZ (fun r ↦ m r.succ) (fun r ↦ a r.succ) (B ∘ Fin.succ) G
          (x + a 0 * (ω i).2.1) (ω i).2.2 =
          ∑ β : RuelleLeaf k (B ∘ Fin.succ),
            leafWeight (fun r ↦ m r.succ) (B ∘ Fin.succ) (stateWeight (ω i).2.2) β *
              G (x + a 0 * (ω i).2.1 +
                leafField (fun r ↦ a r.succ) (stateGauss (ω i).2.2) β) :=
      ruelleTreeZ_eq_sum_leafWeight (fun r ↦ m r.succ) (fun r ↦ a r.succ)
        (B ∘ Fin.succ) G (x + a 0 * (ω i).2.1) (ω i).2.2
    simp_rw [hsub, Finset.mul_sum]
    rw [show (∑ α : RuelleLeaf (k + 1) B,
          leafWeight m B (stateWeight ω) α * G (x + leafField a (stateGauss ω) α)) =
        ∑ i : Fin (B 0), ∑ β : RuelleLeaf k (B ∘ Fin.succ),
          leafWeight m B (stateWeight ω) (i, β) *
            G (x + leafField a (stateGauss ω) (i, β)) from Fintype.sum_prod_type _]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
    let α : RuelleLeaf (k + 1) B := (i, β)
    change paretoWeight (m 0) (B 0) (ω i).1 *
        (leafWeight (fun r ↦ m r.succ) (B ∘ Fin.succ) (stateWeight (ω i).2.2) β *
          G (x + a 0 * (ω i).2.1 +
            leafField (fun r ↦ a r.succ) (stateGauss (ω i).2.2) β)) =
      leafWeight m B (stateWeight ω) α * G (x + leafField a (stateGauss ω) α)
    rw [leafWeight_succ, leafField_succ]
    change paretoWeight (m 0) (B 0) (ω i).1 *
        (leafWeight (fun r ↦ m r.succ) (B ∘ Fin.succ) (stateWeight (ω i).2.2) β *
          G (x + a 0 * (ω i).2.1 +
            leafField (fun r ↦ a r.succ) (stateGauss (ω i).2.2) β)) =
      (paretoWeight (m 0) (B 0) (ω i).1 *
        leafWeight (fun r ↦ m r.succ) (B ∘ Fin.succ) (stateWeight (ω i).2.2) β) *
        G (x + (a 0 * (ω i).2.1 +
          leafField (fun r ↦ a r.succ) (stateGauss (ω i).2.2) β))
    ring_nf

lemma ruelleTreeZ_const_one {k : ℕ} (m a : Fin k → ℝ) (B : Fin k → ℕ) (x : ℝ)
    (ω : RuelleState k B) :
    ruelleTreeZ m a B (fun _ ↦ 1) x ω = ruelleTotalZ m B (stateWeight ω) := by
  simp [ruelleTreeZ_eq_sum_leafWeight, ruelleTotalZ]

/-- Shared ancestor depth (`0 .. k`) of two leaves `α, β : RuelleLeaf k B`. -/
def meetDepth :
    ∀ {k : ℕ} {B : Fin k → ℕ}, RuelleLeaf k B → RuelleLeaf k B → Fin (k + 1)
  | 0, _, _, _ => 0
  | _ + 1, _, α, β => if α.1 = β.1 then (meetDepth α.2 β.2).succ else 0

@[simp]
lemma meetDepth_zero {B : Fin 0 → ℕ} (α β : RuelleLeaf 0 B) : meetDepth α β = 0 := rfl

@[simp]
lemma meetDepth_succ {k : ℕ} {B : Fin (k + 1) → ℕ} (α β : RuelleLeaf (k + 1) B) :
    meetDepth α β = if α.1 = β.1 then (meetDepth α.2 β.2).succ else 0 := rfl

@[simp]
lemma meetDepth_self :
    ∀ {k : ℕ} {B : Fin k → ℕ} (α : RuelleLeaf k B), meetDepth α α = Fin.last k
  | 0, _, _ => rfl
  | _ + 1, _, α => by
    change (if α.1 = α.1 then (meetDepth α.2 α.2).succ else 0) = Fin.last _
    simp only [↓reduceIte, meetDepth_self α.2, Fin.succ_last]

lemma meetDepth_symm :
    ∀ {k : ℕ} {B : Fin k → ℕ} (α β : RuelleLeaf k B), meetDepth α β = meetDepth β α
  | 0, _, _, _ => rfl
  | _ + 1, _, α, β => by
    unfold meetDepth
    by_cases h : α.1 = β.1
    · simp only [h, ↓reduceIte]
      rw [meetDepth_symm α.2 β.2]
    · simp only [h, Ne.symm h, ↓reduceIte]

lemma min_meetDepth_le :
    ∀ {k : ℕ} {B : Fin k → ℕ} (α γ β : RuelleLeaf k B),
      min (meetDepth α γ) (meetDepth γ β) ≤ meetDepth α β
  | 0, _, _, _, _ => le_rfl
  | _ + 1, _, α, γ, β => by
    by_cases h1 : α.1 = γ.1
    · by_cases h2 : γ.1 = β.1
      · have h3 : α.1 = β.1 := h1.trans h2
        simp only [meetDepth, h1, h2, ↓reduceIte]
        have ih := min_meetDepth_le α.2 γ.2 β.2
        simpa [min_def] using by
          split_ifs at ih ⊢ <;> simp [Fin.succ_le_succ_iff] at ih ⊢ <;> omega
      · simp [meetDepth, h1, h2]
    · simp [meetDepth, h1]

end LeafDecomposition

/-! ### Gaussian law equality by covariance & canonical ultrametric Gaussian vector -/

section GaussianLawEq

/-- Two centered jointly Gaussian random vectors into `V → ℝ` with identical pairwise covariance
matrices have identical pushforward distributions. -/
theorem measure_map_eq_of_hasGaussianLaw_of_cov_eq
    {Ω₁ Ω₂ V : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [Finite V]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    {X : Ω₁ → (V → ℝ)} {Y : Ω₂ → (V → ℝ)}
    (hX : HasGaussianLaw X P₁) (hY : HasGaussianLaw Y P₂)
    (hEX : ∀ v, ∫ ω, X ω v ∂P₁ = 0) (hEY : ∀ v, ∫ ω, Y ω v ∂P₂ = 0)
    (hcov : ∀ u v, cov[fun ω ↦ X ω u, fun ω ↦ X ω v; P₁] =
      cov[fun ω ↦ Y ω u, fun ω ↦ Y ω v; P₂]) :
    P₁.map X = P₂.map Y := by
  rcases nonempty_fintype V with ⟨_⟩
  classical
  have hP₁ := hX.isProbabilityMeasure
  have hP₂ := hY.isProbabilityMeasure
  refine Measure.ext_of_charFunDual (funext fun L : StrongDual ℝ (V → ℝ) ↦ ?_)
  rw [hX.charFunDual_map_eq_fun L, hY.charFunDual_map_eq_fun L]
  let c : V → ℝ := fun v ↦ L (Pi.single v 1)
  have hL_eq (z : V → ℝ) : L z = ∑ v : V, c v * z v := by
    have hz : z = ∑ v : V, z v • Pi.single v (1 : ℝ) := by
      ext u
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hz, map_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  have hL_X : (fun ω ↦ L (X ω)) = fun ω ↦ ∑ v : V, c v * X ω v :=
    funext fun ω ↦ hL_eq (X ω)
  have hL_Y : (fun ω ↦ L (Y ω)) = fun ω ↦ ∑ v : V, c v * Y ω v :=
    funext fun ω ↦ hL_eq (Y ω)
  have hintX (v : V) : Integrable (fun ω ↦ c v * X ω v) P₁ :=
    ((hX.eval v).integrable).const_mul (c v)
  have hintY (v : V) : Integrable (fun ω ↦ c v * Y ω v) P₂ :=
    ((hY.eval v).integrable).const_mul (c v)
  have hmemX (v : V) : MemLp (fun ω ↦ c v * X ω v) 2 P₁ :=
    ((hX.eval v).memLp_two).const_mul (c v)
  have hmemY (v : V) : MemLp (fun ω ↦ c v * Y ω v) 2 P₂ :=
    ((hY.eval v).memLp_two).const_mul (c v)
  have hmX : ∫ ω, L (X ω) ∂P₁ = 0 := by
    rw [hL_X, integral_finsetSum _ fun v _ ↦ hintX v]
    simp [integral_const_mul, hEX]
  have hmY : ∫ ω, L (Y ω) ∂P₂ = 0 := by
    rw [hL_Y, integral_finsetSum _ fun v _ ↦ hintY v]
    simp [integral_const_mul, hEY]
  have hvX : Var[fun ω ↦ L (X ω); P₁] =
      ∑ u : V, ∑ v : V, c u * c v * cov[fun ω ↦ X ω u, fun ω ↦ X ω v; P₁] := by
    have hae : AEMeasurable (fun ω ↦ L (X ω)) P₁ :=
      L.continuous.measurable.comp_aemeasurable hX.aemeasurable
    rw [← covariance_self hae, hL_X,
      covariance_fun_sum_fun_sum (fun u ↦ hmemX u) (fun v ↦ hmemX v)]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    rw [covariance_const_mul_left, covariance_const_mul_right]
    ring
  have hvY : Var[fun ω ↦ L (Y ω); P₂] =
      ∑ u : V, ∑ v : V, c u * c v * cov[fun ω ↦ Y ω u, fun ω ↦ Y ω v; P₂] := by
    have hae : AEMeasurable (fun ω ↦ L (Y ω)) P₂ :=
      L.continuous.measurable.comp_aemeasurable hY.aemeasurable
    rw [← covariance_self hae, hL_Y,
      covariance_fun_sum_fun_sum (fun u ↦ hmemY u) (fun v ↦ hmemY v)]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    rw [covariance_const_mul_left, covariance_const_mul_right]
    ring
  have hv_eq : Var[fun ω ↦ L (X ω); P₁] = Var[fun ω ↦ L (Y ω); P₂] := by
    rw [hvX, hvY]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by rw [hcov u v]
  rw [hmX, hmY, hv_eq]

private lemma measurable_leafGaussCoord :
    ∀ {k : ℕ} (B : Fin k → ℕ) (α : RuelleLeaf k B) (r : Fin k),
      Measurable (fun ωG : RuelleGaussState k B ↦ leafGaussCoord ωG α r)
  | 0, _, _, r => Fin.elim0 r
  | _ + 1, B, α, r => by
    refine Fin.cases ?_ ?_ r
    · exact measurable_fst.comp (measurable_pi_apply α.1)
    · intro r'
      exact (measurable_leafGaussCoord (B ∘ Fin.succ) α.2 r').comp
        (measurable_snd.comp (measurable_pi_apply α.1))

@[fun_prop]
lemma measurable_leafField {k : ℕ} (B : Fin k → ℕ) (a : Fin k → ℝ) (α : RuelleLeaf k B) :
    Measurable (fun ωG : RuelleGaussState k B ↦ leafField a ωG α) :=
  Finset.measurable_sum Finset.univ fun r _ ↦
    measurable_const.mul (measurable_leafGaussCoord B α r)

lemma hasGaussianLaw_leafField {V : Type*} [Finite V] :
    ∀ {k : ℕ} {B : Fin k → ℕ} (a : Fin k → ℝ) (α : V → RuelleLeaf k B),
      HasGaussianLaw (fun ωG (v : V) ↦ leafField a ωG (α v)) (ruelleGaussMeasure k B)
  | 0, B, a, α => by
    rcases nonempty_fintype V with ⟨_⟩
    have heq : (fun ωG : RuelleGaussState 0 B ↦ fun v : V ↦ leafField a ωG (α v)) =
        fun _ _ ↦ (0 : ℝ) :=
      funext fun _ ↦ funext fun _ ↦ leafField_zero _ _ _
    rw [heq]
    refine ⟨(measurable_pi_iff.mpr fun _ ↦ measurable_const).aemeasurable, ?_⟩
    have hmap : (ruelleGaussMeasure 0 B).map (fun _ (v : V) ↦ (0 : ℝ)) =
        Measure.dirac (0 : V → ℝ) := by
      have hzero :
          (fun _ : RuelleGaussState 0 B ↦ fun _ : V ↦ (0 : ℝ)) =
            fun _ ↦ (0 : V → ℝ) := rfl
      rw [hzero, ruelleGaussMeasure, Measure.map_const, measure_univ, one_smul]
    rw [hmap]
    infer_instance
  | k + 1, B, a, α => by
    rcases nonempty_fintype V with ⟨_⟩
    classical
    let μ₀ : Measure (ℝ × RuelleGaussState k (B ∘ Fin.succ)) :=
      (gaussianReal 0 1).prod (ruelleGaussMeasure k (B ∘ Fin.succ))
    have hind : iIndepFun (fun (i : Fin (B 0)) (ωG : RuelleGaussState (k + 1) B) ↦ ωG i)
        (ruelleGaussMeasure (k + 1) B) :=
      iIndepFun_pi (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)
    let term : Fin (B 0) → (RuelleGaussState (k + 1) B) → (V → ℝ) := fun i ωG v ↦
      if (α v).1 = i then
        a 0 * (ωG i).1 + leafField (fun r ↦ a r.succ) (ωG i).2 (α v).2
      else 0
    have hsum : (fun ωG (v : V) ↦ leafField a ωG (α v)) =
        fun ωG ↦ ∑ i : Fin (B 0), term i ωG := by
      ext ωG v
      rw [leafField_succ, Finset.sum_apply, Finset.sum_eq_single (α v).1]
      · simp [term]
      · intro i _ hi
        simp [term, Ne.symm hi]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    have hterm_gauss (i : Fin (B 0)) :
        HasGaussianLaw (term i) (ruelleGaussMeasure (k + 1) B) := by
      let f_pair : (ℝ × RuelleGaussState k (B ∘ Fin.succ)) → ℝ × (V → ℝ) :=
        fun p ↦ (p.1, fun v ↦ leafField (fun r ↦ a r.succ) p.2 (α v).2)
      have hp1 :
          HasGaussianLaw (fun p : ℝ × RuelleGaussState k (B ∘ Fin.succ) ↦ p.1) μ₀ := by
        refine ⟨measurable_fst.aemeasurable, ?_⟩
        rw [show (fun p : ℝ × RuelleGaussState k (B ∘ Fin.succ) ↦ p.1) = Prod.fst from rfl,
          Measure.map_fst_prod, measure_univ, one_smul]
        infer_instance
      have hp2 : HasGaussianLaw
          (fun p : ℝ × RuelleGaussState k (B ∘ Fin.succ) ↦
            fun v : V ↦ leafField (fun r ↦ a r.succ) p.2 (α v).2) μ₀ := by
        have ih := hasGaussianLaw_leafField (B := B ∘ Fin.succ)
          (fun r ↦ a r.succ) (fun v ↦ (α v).2)
        have hmeas_leaf : Measurable
            (fun ωG' : RuelleGaussState k (B ∘ Fin.succ) ↦
              fun v : V ↦ leafField (fun r ↦ a r.succ) ωG' (α v).2) :=
          measurable_pi_iff.mpr fun v ↦ measurable_leafField _ _ _
        refine ⟨(hmeas_leaf.comp measurable_snd).aemeasurable, ?_⟩
        have hcomp :
            (fun p : ℝ × RuelleGaussState k (B ∘ Fin.succ) ↦
              fun v : V ↦ leafField (fun r ↦ a r.succ) p.2 (α v).2) =
            (fun ωG' (v : V) ↦ leafField (fun r ↦ a r.succ) ωG' (α v).2) ∘ Prod.snd := rfl
        rw [hcomp, ← Measure.map_map hmeas_leaf measurable_snd,
          Measure.map_snd_prod, measure_univ, one_smul]
        exact ih.isGaussian_map
      have hp_indep : IndepFun
          (fun p : ℝ × RuelleGaussState k (B ∘ Fin.succ) ↦ p.1)
          (fun p : ℝ × RuelleGaussState k (B ∘ Fin.succ) ↦
            fun v : V ↦ leafField (fun r ↦ a r.succ) p.2 (α v).2) μ₀ :=
        indepFun_prod measurable_id (measurable_pi_iff.mpr fun v ↦ measurable_leafField _ _ _)
      have hpair_μ₀ : HasGaussianLaw f_pair μ₀ := hp_indep.hasGaussianLaw hp1 hp2
      let L : ℝ × (V → ℝ) →L[ℝ] (V → ℝ) :=
        { toFun q v := if (α v).1 = i then a 0 * q.1 + q.2 v else 0
          map_add' q₁ q₂ := by
            ext v
            by_cases hv : (α v).1 = i
            · simp [hv]; ring
            · simp [hv]
          map_smul' c q := by
            ext v
            by_cases hv : (α v).1 = i
            · simp [hv]; ring
            · simp [hv]
          cont := continuous_pi fun v ↦ by
            by_cases hv : (α v).1 = i
            · simp only [hv, ↓reduceIte]
              exact (continuous_const.mul continuous_fst).add
                ((continuous_apply v).comp continuous_snd)
            · simp only [hv, ↓reduceIte]; exact continuous_const }
      have hL_eval : HasGaussianLaw (fun p ↦ L (f_pair p)) μ₀ := hpair_μ₀.map_fun L
      have hmp := measurePreserving_eval (fun _ : Fin (B 0) ↦ μ₀) i
      have heq_map : (ruelleGaussMeasure (k + 1) B).map (term i) =
          μ₀.map (fun p ↦ L (f_pair p)) := by
        have hcomp :
            term i = (fun p ↦ L (f_pair p)) ∘ Function.eval i := rfl
        have hmf : Measurable
            (fun p : ℝ × RuelleGaussState k (B ∘ Fin.succ) ↦ L (f_pair p)) :=
          L.continuous.measurable.comp
            (measurable_fst.prodMk (measurable_pi_iff.mpr fun v ↦
              (measurable_leafField _ _ _).comp measurable_snd))
        rw [hcomp, ← Measure.map_map hmf (measurable_pi_apply i)]
        have hmap_eval : (ruelleGaussMeasure (k + 1) B).map (Function.eval i) = μ₀ := hmp.map_eq
        rw [hmap_eval]
      have hterm_meas : Measurable (term i) :=
        (L.continuous.measurable.comp
          (measurable_fst.prodMk (measurable_pi_iff.mpr fun v ↦
            (measurable_leafField _ _ _).comp measurable_snd))).comp (measurable_pi_apply i)
      refine ⟨hterm_meas.aemeasurable, ?_⟩
      rw [heq_map]
      exact hL_eval.isGaussian_map
    have hind_term : iIndepFun term (ruelleGaussMeasure (k + 1) B) := by
      have hmeas_fn : ∀ i : Fin (B 0),
          Measurable (fun p : ℝ × RuelleGaussState k (B ∘ Fin.succ) ↦
            fun v : V ↦ if (α v).1 = i then
              a 0 * p.1 + leafField (fun r ↦ a r.succ) p.2 (α v).2 else 0) := fun i ↦
        measurable_pi_iff.mpr fun v ↦ by
          by_cases hv : (α v).1 = i
          · simp only [hv, ↓reduceIte]
            exact (measurable_const.mul measurable_fst).add
              ((measurable_leafField _ _ _).comp measurable_snd)
          · simp only [hv, ↓reduceIte]; exact measurable_const
      exact hind.comp _ hmeas_fn
    have hsum_gauss : HasGaussianLaw (fun ωG ↦ ∑ i : Fin (B 0), term i ωG)
        (ruelleGaussMeasure (k + 1) B) :=
      (hind_term.hasGaussianLaw hterm_gauss).fun_sum
    exact hsum_gauss.congr (ae_of_all _ fun ωG ↦ (congrFun hsum ωG).symm)

lemma integral_leafField {k : ℕ} {B : Fin k → ℕ} (a : Fin k → ℝ) (α : RuelleLeaf k B) :
    ∫ ωG, leafField a ωG α ∂ruelleGaussMeasure k B = 0 := by
  induction k with
  | zero => simp [leafField]
  | succ k ih =>
    let μ₀ : Measure (ℝ × RuelleGaussState k (B ∘ Fin.succ)) :=
      (gaussianReal 0 1).prod (ruelleGaussMeasure k (B ∘ Fin.succ))
    have hmp := measurePreserving_eval (fun _ : Fin (B 0) ↦ μ₀) α.1
    let fn : ℝ × RuelleGaussState k (B ∘ Fin.succ) → ℝ :=
      fun p ↦ a 0 * p.1 + leafField (fun r ↦ a r.succ) p.2 α.2
    have hm_f : Measurable fn :=
      (measurable_const.mul measurable_fst).add
        ((measurable_leafField _ _ _).comp measurable_snd)
    have hf_eq : (fun ωG : RuelleGaussState (k + 1) B ↦ leafField a ωG α) =
        fn ∘ Function.eval α.1 := funext fun ωG ↦ leafField_succ a ωG α
    have hint_eq :
        ∫ ωG : RuelleGaussState (k + 1) B, fn (ωG α.1) ∂ruelleGaussMeasure (k + 1) B =
          ∫ p, fn p ∂((ruelleGaussMeasure (k + 1) B).map (Function.eval α.1)) :=
      (integral_map (measurable_pi_apply α.1).aemeasurable hm_f.aestronglyMeasurable).symm
    have hmap_eval : (ruelleGaussMeasure (k + 1) B).map (Function.eval α.1) = μ₀ := hmp.map_eq
    rw [hf_eq]
    change ∫ ωG : RuelleGaussState (k + 1) B, fn (ωG α.1) ∂ruelleGaussMeasure (k + 1) B = 0
    rw [hint_eq, hmap_eval]
    have hp1 :
        Integrable (fun p : ℝ × RuelleGaussState k (B ∘ Fin.succ) ↦ a 0 * p.1) μ₀ := by
      have hm := (memLp_id_gaussianReal' (μ := 0) (v := 1) 2 (by simp)).comp_measurePreserving
        (measurePreserving_fst (μ := gaussianReal 0 1)
          (ν := ruelleGaussMeasure k (B ∘ Fin.succ)))
      exact (hm.integrable (by simp)).const_mul (a 0)
    have hp2 : Integrable
        (fun p : ℝ × RuelleGaussState k (B ∘ Fin.succ) ↦
          leafField (fun r ↦ a r.succ) p.2 α.2) μ₀ := by
      have hg := (hasGaussianLaw_leafField (V := Unit)
        (B := B ∘ Fin.succ) (fun r ↦ a r.succ) (fun _ ↦ α.2)).eval ()
      exact (hg.memLp_two.comp_measurePreserving
        (measurePreserving_snd (μ := gaussianReal 0 1)
          (ν := ruelleGaussMeasure k (B ∘ Fin.succ)))).integrable (by simp)
    have hi1 : (∫ p : ℝ × RuelleGaussState k (B ∘ Fin.succ), a 0 * p.1 ∂μ₀) = 0 := by
      rw [integral_const_mul,
        ← integral_map (φ := Prod.fst) (f := fun z : ℝ ↦ z)
          measurable_fst.aemeasurable continuous_id.aestronglyMeasurable,
        measurePreserving_fst.map_eq, integral_id_gaussianReal, mul_zero]
    have hi2 :
        (∫ p : ℝ × RuelleGaussState k (B ∘ Fin.succ),
          leafField (fun r ↦ a r.succ) p.2 α.2 ∂μ₀) = 0 := by
      rw [← integral_map measurable_snd.aemeasurable
        (measurable_leafField _ _ _).aestronglyMeasurable,
        measurePreserving_snd.map_eq, ih]
    exact (integral_add hp1 hp2).trans (by rw [hi1, hi2, add_zero])

theorem covariance_leafField {k : ℕ} {B : Fin k → ℕ} (a b : Fin k → ℝ)
    (α β : RuelleLeaf k B) :
    cov[fun ωG ↦ leafField a ωG α, fun ωG ↦ leafField b ωG β; ruelleGaussMeasure k B] =
      ∑ r : Fin k, if (r : ℕ) < (meetDepth α β : ℕ) then a r * b r else 0 := by
  induction k with
  | zero =>
    rw [show (fun ωG : RuelleGaussState 0 B ↦ leafField a ωG α) = fun _ ↦ 0 from
        funext fun _ ↦ leafField_zero _ _ _,
      show (fun ωG : RuelleGaussState 0 B ↦ leafField b ωG β) = fun _ ↦ 0 from
        funext fun _ ↦ leafField_zero _ _ _]
    simp [covariance]
  | succ k ih =>
    let μ₀ : Measure (ℝ × RuelleGaussState k (B ∘ Fin.succ)) :=
      (gaussianReal 0 1).prod (ruelleGaussMeasure k (B ∘ Fin.succ))
    by_cases h0 : α.1 = β.1
    · have hmp := measurePreserving_eval (fun _ : Fin (B 0) ↦ μ₀) α.1
      let fa : ℝ × RuelleGaussState k (B ∘ Fin.succ) → ℝ :=
        fun p ↦ a 0 * p.1 + leafField (fun r ↦ a r.succ) p.2 α.2
      let fb : ℝ × RuelleGaussState k (B ∘ Fin.succ) → ℝ :=
        fun p ↦ b 0 * p.1 + leafField (fun r ↦ b r.succ) p.2 β.2
      have hfa : (fun ωG : RuelleGaussState (k + 1) B ↦ leafField a ωG α) =
          fa ∘ Function.eval α.1 := funext fun ωG ↦ leafField_succ a ωG α
      have hfb : (fun ωG : RuelleGaussState (k + 1) B ↦ leafField b ωG β) =
          fb ∘ Function.eval α.1 := funext fun ωG ↦ by
        dsimp [fa, fb, Function.comp]
        rw [leafField_succ, h0]
      have hm_fa : Measurable fa :=
        (measurable_const.mul measurable_fst).add
          ((measurable_leafField _ _ _).comp measurable_snd)
      have hm_fb : Measurable fb :=
        (measurable_const.mul measurable_fst).add
          ((measurable_leafField _ _ _).comp measurable_snd)
      have hcov_map :
          cov[fa, fb; (ruelleGaussMeasure (k + 1) B).map (Function.eval α.1)] =
            cov[fa ∘ Function.eval α.1, fb ∘ Function.eval α.1;
              ruelleGaussMeasure (k + 1) B] :=
        covariance_map hm_fa.aestronglyMeasurable hm_fb.aestronglyMeasurable
          (measurable_pi_apply α.1).aemeasurable
      have hmap_eval : (ruelleGaussMeasure (k + 1) B).map (Function.eval α.1) = μ₀ := hmp.map_eq
      rw [hfa, hfb, ← hcov_map, hmap_eval]
      have hmem_z : MemLp (fun p : ℝ × RuelleGaussState k (B ∘ Fin.succ) ↦ p.1) 2 μ₀ :=
        (memLp_id_gaussianReal' (μ := 0) (v := 1) 2 (by simp)).comp_measurePreserving
          measurePreserving_fst
      have hmem_za : MemLp
          (fun p : ℝ × RuelleGaussState k (B ∘ Fin.succ) ↦ a 0 * p.1) 2 μ₀ :=
        hmem_z.const_mul (a 0)
      have hmem_zb : MemLp
          (fun p : ℝ × RuelleGaussState k (B ∘ Fin.succ) ↦ b 0 * p.1) 2 μ₀ :=
        hmem_z.const_mul (b 0)
      have hmem_ta : MemLp (fun p : ℝ × RuelleGaussState k (B ∘ Fin.succ) ↦
          leafField (fun r ↦ a r.succ) p.2 α.2) 2 μ₀ :=
        ((hasGaussianLaw_leafField (V := Unit) (B := B ∘ Fin.succ)
          (fun r ↦ a r.succ) (fun _ ↦ α.2)).eval ()).memLp_two.comp_measurePreserving
          measurePreserving_snd
      have hmem_tb : MemLp (fun p : ℝ × RuelleGaussState k (B ∘ Fin.succ) ↦
          leafField (fun r ↦ b r.succ) p.2 β.2) 2 μ₀ :=
        ((hasGaussianLaw_leafField (V := Unit) (B := B ∘ Fin.succ)
          (fun r ↦ b r.succ) (fun _ ↦ β.2)).eval ()).memLp_two.comp_measurePreserving
          measurePreserving_snd
      change cov[(fun p ↦ a 0 * p.1) + (fun p ↦ leafField (fun r ↦ a r.succ) p.2 α.2),
          (fun p ↦ b 0 * p.1) + (fun p ↦ leafField (fun r ↦ b r.succ) p.2 β.2); μ₀] = _
      rw [covariance_add_left hmem_za hmem_ta (hmem_zb.add hmem_tb),
        covariance_add_right hmem_za hmem_zb hmem_tb,
        covariance_add_right hmem_ta hmem_zb hmem_tb]
      have hind_ab :
          IndepFun (fun p : ℝ × RuelleGaussState k (B ∘ Fin.succ) ↦ a 0 * p.1)
            (fun p ↦ leafField (fun r ↦ b r.succ) p.2 β.2) μ₀ :=
        indepFun_prod (measurable_const.mul measurable_id) (measurable_leafField _ _ _)
      have hind_ba :
          IndepFun (fun p : ℝ × RuelleGaussState k (B ∘ Fin.succ) ↦
              leafField (fun r ↦ a r.succ) p.2 α.2)
            (fun p ↦ b 0 * p.1) μ₀ :=
        (indepFun_prod (measurable_const.mul measurable_id) (measurable_leafField _ _ _)).symm
      have hc01 : cov[fun p ↦ a 0 * p.1,
          fun p : ℝ × RuelleGaussState k (B ∘ Fin.succ) ↦
            leafField (fun r ↦ b r.succ) p.2 β.2; μ₀] = 0 :=
        hind_ab.covariance_eq_zero hmem_za hmem_tb
      have hc10 : cov[fun p : ℝ × RuelleGaussState k (B ∘ Fin.succ) ↦
            leafField (fun r ↦ a r.succ) p.2 α.2,
          fun p ↦ b 0 * p.1; μ₀] = 0 :=
        hind_ba.covariance_eq_zero hmem_ta hmem_zb
      have hc00 : cov[fun p : ℝ × RuelleGaussState k (B ∘ Fin.succ) ↦ a 0 * p.1,
          fun p ↦ b 0 * p.1; μ₀] = a 0 * b 0 := by
        have hc : cov[id, id; μ₀.map Prod.fst] =
            cov[fun p : ℝ × RuelleGaussState k (B ∘ Fin.succ) ↦ p.1,
              fun p ↦ p.1; μ₀] :=
          covariance_map continuous_id.aestronglyMeasurable continuous_id.aestronglyMeasurable
            measurable_fst.aemeasurable
        rw [measurePreserving_fst.map_eq, covariance_self aemeasurable_id,
          variance_id_gaussianReal, NNReal.coe_one] at hc
        rw [covariance_const_mul_left, covariance_const_mul_right, ← hc, mul_one]
      have hc11 : cov[fun p : ℝ × RuelleGaussState k (B ∘ Fin.succ) ↦
            leafField (fun r ↦ a r.succ) p.2 α.2,
          fun p ↦ leafField (fun r ↦ b r.succ) p.2 β.2; μ₀] =
          ∑ r : Fin k,
            if (r : ℕ) < (meetDepth α.2 β.2 : ℕ) then a r.succ * b r.succ else 0 := by
        have hc : cov[fun ωG ↦ leafField (fun r ↦ a r.succ) ωG α.2,
              fun ωG ↦ leafField (fun r ↦ b r.succ) ωG β.2; μ₀.map Prod.snd] =
            cov[fun p : ℝ × RuelleGaussState k (B ∘ Fin.succ) ↦
                leafField (fun r ↦ a r.succ) p.2 α.2,
              fun p ↦ leafField (fun r ↦ b r.succ) p.2 β.2; μ₀] :=
          covariance_map (measurable_leafField _ _ _).aestronglyMeasurable
            (measurable_leafField _ _ _).aestronglyMeasurable measurable_snd.aemeasurable
        rw [measurePreserving_snd.map_eq] at hc
        rw [← hc]
        exact ih (fun r ↦ a r.succ) (fun r ↦ b r.succ) α.2 β.2
      rw [hc01, hc10, hc00, hc11, add_zero, zero_add, Fin.sum_univ_succ]
      simp only [meetDepth, h0, ↓reduceIte, Fin.val_zero, Fin.val_succ, Nat.zero_lt_succ,
        Nat.succ_lt_succ_iff]
    · have hind : iIndepFun (fun (i : Fin (B 0)) (ωG : RuelleGaussState (k + 1) B) ↦ ωG i)
          (ruelleGaussMeasure (k + 1) B) :=
        iIndepFun_pi (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)
      have hind_pair : IndepFun
          (fun ωG : RuelleGaussState (k + 1) B ↦ leafField a ωG α)
          (fun ωG : RuelleGaussState (k + 1) B ↦ leafField b ωG β)
          (ruelleGaussMeasure (k + 1) B) := by
        have hma : Measurable (fun p : ℝ × RuelleGaussState k (B ∘ Fin.succ) ↦
            a 0 * p.1 + leafField (fun r ↦ a r.succ) p.2 α.2) :=
          (measurable_const.mul measurable_fst).add
            ((measurable_leafField _ _ _).comp measurable_snd)
        have hmb : Measurable (fun p : ℝ × RuelleGaussState k (B ∘ Fin.succ) ↦
            b 0 * p.1 + leafField (fun r ↦ b r.succ) p.2 β.2) :=
          (measurable_const.mul measurable_fst).add
            ((measurable_leafField _ _ _).comp measurable_snd)
        rw [show (fun ωG : RuelleGaussState (k + 1) B ↦ leafField a ωG α) =
            (fun p : ℝ × RuelleGaussState k (B ∘ Fin.succ) ↦
              a 0 * p.1 + leafField (fun r ↦ a r.succ) p.2 α.2) ∘
              fun ωG ↦ ωG α.1 from funext fun ωG ↦ leafField_succ a ωG α,
          show (fun ωG : RuelleGaussState (k + 1) B ↦ leafField b ωG β) =
            (fun p : ℝ × RuelleGaussState k (B ∘ Fin.succ) ↦
              b 0 * p.1 + leafField (fun r ↦ b r.succ) p.2 β.2) ∘
              fun ωG ↦ ωG β.1 from funext fun ωG ↦ leafField_succ b ωG β]
        exact (hind.indepFun h0).comp hma hmb
      have hma : MemLp (fun ωG : RuelleGaussState (k + 1) B ↦ leafField a ωG α) 2
          (ruelleGaussMeasure (k + 1) B) :=
        ((hasGaussianLaw_leafField (V := Unit) (B := B) a (fun _ ↦ α)).eval ()).memLp_two
      have hmb : MemLp (fun ωG : RuelleGaussState (k + 1) B ↦ leafField b ωG β) 2
          (ruelleGaussMeasure (k + 1) B) :=
        ((hasGaussianLaw_leafField (V := Unit) (B := B) b (fun _ ↦ β)).eval ()).memLp_two
      rw [hind_pair.covariance_eq_zero hma hmb]
      simp [meetDepth, h0]

/-- Canonical representative of `v : V` in its depth-`> r` equivalence class for
ultrametric `d`. -/
def canonRep {k : ℕ} {V : Type*} [Fintype V] [LinearOrder V]
    (d : V → V → Fin (k + 1)) (r : Fin k) (v : V) : V :=
  let S := Finset.univ.filter fun u : V ↦ (r : ℕ) < (d u v : ℕ)
  if h : S.Nonempty then S.min' h else v

lemma canonRep_eq_iff {k : ℕ} {V : Type*} [Fintype V] [LinearOrder V]
    {d : V → V → Fin (k + 1)} (hd_symm : ∀ u v, d u v = d v u)
    (hd_diag : ∀ u, d u u = Fin.last k)
    (hd_ultra : ∀ u w v, min (d u w) (d w v) ≤ d u v)
    (r : Fin k) (u v : V) :
    canonRep d r u = canonRep d r v ↔ (r : ℕ) < (d u v : ℕ) := by
  let S : V → Finset V := fun x ↦ Finset.univ.filter fun w : V ↦ (r : ℕ) < (d w x : ℕ)
  have hx_mem (x : V) : x ∈ S x := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, hd_diag x, Fin.val_last]
    exact r.isLt
  have hS_ne (x : V) : (S x).Nonempty := ⟨x, hx_mem x⟩
  have hmin_mem (x : V) : canonRep d r x ∈ S x := by
    dsimp only [canonRep]
    split_ifs with h
    · exact Finset.min'_mem (S x) h
    · exact absurd (hS_ne x) h
  constructor
  · intro heq
    have hu_mem : canonRep d r u ∈ S u := hmin_mem u
    have hv_mem : canonRep d r u ∈ S v := heq ▸ hmin_mem v
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hu_mem hv_mem
    have huc : (r : ℕ) < (d u (canonRep d r u) : ℕ) := by
      simpa only [hd_symm u (canonRep d r u)] using hu_mem
    have hmin : (r : ℕ) < (min (d u (canonRep d r u)) (d (canonRep d r u) v) : ℕ) := by
      rw [min_def]; split_ifs <;> assumption
    exact lt_of_lt_of_le hmin (hd_ultra u (canonRep d r u) v)
  · intro huv
    have hS_eq : S u = S v := by
      ext w
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hwu
        have hmin : (r : ℕ) < (min (d w u) (d u v) : ℕ) := by
          rw [min_def]; split_ifs <;> assumption
        exact lt_of_lt_of_le hmin (hd_ultra w u v)
      · intro hwv
        have hvu : (r : ℕ) < (d v u : ℕ) := by rwa [hd_symm v u]
        have hmin : (r : ℕ) < (min (d w v) (d v u) : ℕ) := by
          rw [min_def]; split_ifs <;> assumption
        exact lt_of_lt_of_le hmin (hd_ultra w v u)
    dsimp only [canonRep]
    change (if h : (S u).Nonempty then (S u).min' h else u) =
      if h : (S v).Nonempty then (S v).min' h else v
    simp_rw [hS_eq]
    split_ifs with h
    · rfl
    · exact absurd (hS_ne v) h

/-- Standard i.i.d. Gaussian measure on `Fin k × V → ℝ`. -/
noncomputable def gaussVecMeasure (k : ℕ) (V : Type*) [Fintype V] :
    Measure (Fin k × V → ℝ) :=
  Measure.pi fun _ ↦ gaussianReal 0 1

instance instIsProbabilityMeasureGaussVecMeasure (k : ℕ) (V : Type*) [Fintype V] :
    IsProbabilityMeasure (gaussVecMeasure k V) := by
  dsimp only [gaussVecMeasure]
  infer_instance

/-- Canonical ultrametric Gaussian vector generated from i.i.d. standard normals `g`. -/
def ultrametricGaussVector {k : ℕ} {V : Type*} [Fintype V] [LinearOrder V]
    (d : V → V → Fin (k + 1)) (a : Fin k → ℝ) (g : Fin k × V → ℝ) (v : V) : ℝ :=
  ∑ r : Fin k, a r * g (r, canonRep d r v)

@[fun_prop]
lemma measurable_ultrametricGaussVector {k : ℕ} {V : Type*} [Fintype V] [LinearOrder V]
    (d : V → V → Fin (k + 1)) (a : Fin k → ℝ) :
    Measurable (ultrametricGaussVector d a) :=
  measurable_pi_iff.mpr fun v ↦
    Finset.measurable_sum Finset.univ fun r _ ↦
      measurable_const.mul (measurable_pi_apply (r, canonRep d r v))

lemma hasGaussianLaw_ultrametricGaussVector {k : ℕ} {V : Type*} [Fintype V] [LinearOrder V]
    (d : V → V → Fin (k + 1)) (a : Fin k → ℝ) :
    HasGaussianLaw (ultrametricGaussVector d a) (gaussVecMeasure k V) := by
  have hind : iIndepFun (fun (p : Fin k × V) (g : Fin k × V → ℝ) ↦ g p)
      (gaussVecMeasure k V) :=
    iIndepFun_pi (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)
  have hcoord (p : Fin k × V) :
      HasGaussianLaw (fun g : Fin k × V → ℝ ↦ g p) (gaussVecMeasure k V) := by
    refine ⟨(measurable_pi_apply p).aemeasurable, ?_⟩
    have hmp : (gaussVecMeasure k V).map (Function.eval p) = gaussianReal 0 1 :=
      (measurePreserving_eval (fun _ : Fin k × V ↦ gaussianReal 0 1) p).map_eq
    change IsGaussian ((gaussVecMeasure k V).map (Function.eval p))
    rw [hmp]
    infer_instance
  have hg : HasGaussianLaw (fun g : Fin k × V → ℝ ↦ g) (gaussVecMeasure k V) :=
    hind.hasGaussianLaw hcoord
  let L : (Fin k × V → ℝ) →L[ℝ] (V → ℝ) :=
    { toFun := ultrametricGaussVector d a
      map_add' g₁ g₂ := by
        ext v; simp [ultrametricGaussVector, mul_add, Finset.sum_add_distrib]
      map_smul' c g := by
        ext v
        simp only [ultrametricGaussVector, Finset.mul_sum, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply]
        refine Finset.sum_congr rfl fun r _ ↦ by ring
      cont := continuous_pi fun v ↦
        continuous_finsetSum Finset.univ fun r _ ↦
          continuous_const.mul (continuous_apply (r, canonRep d r v)) }
  exact hg.map_fun L

lemma integral_ultrametricGaussVector {k : ℕ} {V : Type*} [Fintype V] [LinearOrder V]
    (d : V → V → Fin (k + 1)) (a : Fin k → ℝ) (v : V) :
    ∫ g, ultrametricGaussVector d a g v ∂gaussVecMeasure k V = 0 := by
  have hint (r : Fin k) : Integrable (fun g : Fin k × V → ℝ ↦ a r * g (r, canonRep d r v))
      (gaussVecMeasure k V) := by
    have hmp := measurePreserving_eval (fun _ : Fin k × V ↦ gaussianReal 0 1)
      (r, canonRep d r v)
    have hm := (memLp_id_gaussianReal' (μ := 0) (v := 1) 2 (by simp)).comp_measurePreserving hmp
    exact (hm.integrable (by simp)).const_mul (a r)
  simp_rw [ultrametricGaussVector, integral_finsetSum _ fun r _ ↦ hint r, integral_const_mul]
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  have hmp := measurePreserving_eval (fun _ : Fin k × V ↦ gaussianReal 0 1) (r, canonRep d r v)
  have hint_eq :
      ∫ z : ℝ, z ∂((gaussVecMeasure k V).map (Function.eval (r, canonRep d r v))) =
        ∫ g : Fin k × V → ℝ, g (r, canonRep d r v) ∂gaussVecMeasure k V :=
    integral_map (μ := gaussVecMeasure k V) (φ := Function.eval (r, canonRep d r v))
      (f := fun z : ℝ ↦ z) (measurable_pi_apply _).aemeasurable
      continuous_id.aestronglyMeasurable
  have hmap : (gaussVecMeasure k V).map (Function.eval (r, canonRep d r v)) = gaussianReal 0 1 :=
    hmp.map_eq
  rw [← hint_eq, hmap, integral_id_gaussianReal, mul_zero]

lemma covariance_ultrametricGaussVector {k : ℕ} {V : Type*} [Fintype V] [LinearOrder V]
    {d : V → V → Fin (k + 1)} (hd_symm : ∀ u v, d u v = d v u)
    (hd_diag : ∀ u, d u u = Fin.last k) (hd_ultra : ∀ u w v, min (d u w) (d w v) ≤ d u v)
    (a b : Fin k → ℝ) (u v : V) :
    cov[fun g ↦ ultrametricGaussVector d a g u,
        fun g ↦ ultrametricGaussVector d b g v; gaussVecMeasure k V] =
      ∑ r : Fin k, if (r : ℕ) < (d u v : ℕ) then a r * b r else 0 := by
  have hmem (c : Fin k → ℝ) (w : V) (r : Fin k) :
      MemLp (fun g : Fin k × V → ℝ ↦ c r * g (r, canonRep d r w)) 2 (gaussVecMeasure k V) :=
    ((memLp_id_gaussianReal' (μ := 0) (v := 1) 2 (by simp)).comp_measurePreserving
      (measurePreserving_eval (fun _ : Fin k × V ↦ gaussianReal 0 1)
        (r, canonRep d r w))).const_mul _
  simp_rw [ultrametricGaussVector]
  rw [covariance_fun_sum_fun_sum (fun r ↦ hmem a u r) (fun s ↦ hmem b v s)]
  have hind : iIndepFun (fun (p : Fin k × V) (g : Fin k × V → ℝ) ↦ g p)
      (gaussVecMeasure k V) :=
    iIndepFun_pi (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  by_cases huv : (r : ℕ) < (d u v : ℕ)
  · simp only [huv, ↓reduceIte]
    have hcanon : canonRep d r u = canonRep d r v :=
      (canonRep_eq_iff hd_symm hd_diag hd_ultra r u v).mpr huv
    rw [Finset.sum_eq_single r]
    · have hmap :
          (gaussVecMeasure k V).map (Function.eval (r, canonRep d r v)) = gaussianReal 0 1 :=
        (measurePreserving_eval (fun _ : Fin k × V ↦ gaussianReal 0 1)
          (r, canonRep d r v)).map_eq
      rw [hcanon, covariance_const_mul_left, covariance_const_mul_right,
        show (fun g : Fin k × V → ℝ ↦ g (r, canonRep d r v)) =
          id ∘ Function.eval (r, canonRep d r v) from rfl,
        ← covariance_map aemeasurable_id.aestronglyMeasurable
          aemeasurable_id.aestronglyMeasurable (measurable_pi_apply _).aemeasurable,
        hmap, covariance_self aemeasurable_id, variance_id_gaussianReal, NNReal.coe_one,
        mul_one]
    · intro s _ hsr
      have hne : (r, canonRep d r u) ≠ (s, canonRep d s v) := by
        intro h; exact hsr (congrArg Prod.fst h).symm
      rw [covariance_const_mul_left, covariance_const_mul_right,
        (hind.indepFun hne).covariance_eq_zero
          ((memLp_id_gaussianReal' (μ := 0) (v := 1) 2 (by simp)).comp_measurePreserving
            (measurePreserving_eval _ _))
          ((memLp_id_gaussianReal' (μ := 0) (v := 1) 2 (by simp)).comp_measurePreserving
            (measurePreserving_eval _ _)),
        mul_zero, mul_zero]
    · intro hmem; exact absurd (Finset.mem_univ r) hmem
  · simp only [huv, ↓reduceIte]
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    have hne : (r, canonRep d r u) ≠ (s, canonRep d s v) := by
      intro heq
      have hrs : r = s := congrArg Prod.fst heq
      subst hrs
      have hc : canonRep d r u = canonRep d r v := congrArg Prod.snd heq
      exact huv ((canonRep_eq_iff hd_symm hd_diag hd_ultra r u v).mp hc)
    rw [covariance_const_mul_left, covariance_const_mul_right,
      (hind.indepFun hne).covariance_eq_zero
        ((memLp_id_gaussianReal' (μ := 0) (v := 1) 2 (by simp)).comp_measurePreserving
          (measurePreserving_eval _ _))
        ((memLp_id_gaussianReal' (μ := 0) (v := 1) 2 (by simp)).comp_measurePreserving
          (measurePreserving_eval _ _)),
      mul_zero, mul_zero]

theorem map_leafField_eq_map_ultrametricGaussVector
    {k : ℕ} {B : Fin k → ℕ} {V : Type*} [Fintype V] [LinearOrder V]
    (a : Fin k → ℝ) (α : V → RuelleLeaf k B) :
    (ruelleGaussMeasure k B).map (fun ωG (v : V) ↦ leafField a ωG (α v)) =
      (gaussVecMeasure k V).map
        (ultrametricGaussVector (fun u v ↦ meetDepth (α u) (α v)) a) := by
  let d : V → V → Fin (k + 1) := fun u v ↦ meetDepth (α u) (α v)
  refine measure_map_eq_of_hasGaussianLaw_of_cov_eq
    (hasGaussianLaw_leafField a α)
    (hasGaussianLaw_ultrametricGaussVector d a)
    (fun v ↦ integral_leafField a (α v))
    (fun v ↦ integral_ultrametricGaussVector d a v)
    (fun u v ↦ ?_)
  rw [covariance_leafField, covariance_ultrametricGaussVector
    (fun x y ↦ meetDepth_symm (α x) (α y))
    (fun x ↦ meetDepth_self (α x))
    (fun x z y ↦ min_meetDepth_le (α x) (α z) (α y))]

end GaussianLawEq

end ProbabilityTheory
