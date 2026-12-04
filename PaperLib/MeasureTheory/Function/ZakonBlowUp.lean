module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.ContDiff.GlueHalfLine

/-!
# One-Sided Blow-Up Sets, Zakon's Almost-Uniform Blow-Up Theorem, and Moving-Curve Cutoffs

General measure-theoretic and $C^1$ cutoff tools for functions blowing up along a curve:

1. **One-sided blow-up sets and reciprocals**: `MeasureTheory.blowUpSetOn`,
   `MeasureTheory.posBlowUpSetOn`, `MeasureTheory.blowUpSetIoo`, `MeasureTheory.blowUpSetIcc`,
   `MeasureTheory.posBlowUpSetIoo`, `MeasureTheory.posBlowUpSetIcc`,
   `MeasureTheory.tendsto_inv_nhdsGT_zero_iff_of_pos`,
   `MeasureTheory.tendsto_one_add_abs_inv_nhdsGT_zero_iff`.
2. **Measurability and Zakon's almost-uniform blow-up theorem**:
   `MeasureTheory.blowUpSetOn_eq_iInter_iUnion_rat`,
   `MeasureTheory.measurableSet_blowUpSetOn_of_continuousOn_right`,
   `MeasureTheory.blowUpSetOn_eq_iInter_iUnion_nat`, `MeasureTheory.zakon_almost_uniform_blowUpOn`,
   `MeasureTheory.zakon_almost_uniform_posBlowUpOn`, `MeasureTheory.zakon_almost_uniform_blowUpIoo`,
   `MeasureTheory.zakon_almost_uniform_posBlowUpIoo`, plus blow-up/boundedness/sharpness witnesses.
3. **Asymmetric $C^1$ cutoff spline and moving-curve Fubini bounds**: `MeasureTheory.cutoffSpline`,
   `MeasureTheory.cutoffSplineDeriv`, `MeasureTheory.asymmetricMovingCutoff`,
   `MeasureTheory.contDiff_cutoffSpline`, `MeasureTheory.contDiff_asymmetricMovingCutoff`,
   `MeasureTheory.hasDerivAt_asymmetricMovingCutoff_comp_sub`,
   `MeasureTheory.integral_Ioo_split_at`, `MeasureTheory.integral_Icc_Ioo_split_at_curve`,
   `MeasureTheory.moving_curve_fubini_lower_bound`,
   `MeasureTheory.moving_curve_fubini_upper_bound`.
-/

@[expose] public noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal

namespace MeasureTheory

/-! ### 1. One-Sided Right-Limit Blow-Up Sets and Reciprocal Transformations -/

section BlowUpSets

variable {α : Type*}

/-- Subset of `s` on which `y ↦ |f t y|` tends to `+∞` as `y → 0⁺`. -/
def blowUpSetOn (s : Set α) (f : α → ℝ → ℝ) : Set α :=
  {t ∈ s | Tendsto (fun y ↦ |f t y|) (𝓝[>] 0) atTop}

/-- Subset of `s` on which `y ↦ f t y` tends to `+∞` as `y → 0⁺`. -/
def posBlowUpSetOn (s : Set α) (f : α → ℝ → ℝ) : Set α :=
  {t ∈ s | Tendsto (f t) (𝓝[>] 0) atTop}

/-- Subset of `Set.Ioo a b` on which `y ↦ |f t y|` tends to `+∞` as `y → 0⁺`. -/
def blowUpSetIoo (a b : ℝ) (f : ℝ → ℝ → ℝ) : Set ℝ := blowUpSetOn (Ioo a b) f

/-- Subset of `Set.Icc a b` on which `y ↦ |f t y|` tends to `+∞` as `y → 0⁺`. -/
def blowUpSetIcc (a b : ℝ) (f : ℝ → ℝ → ℝ) : Set ℝ := blowUpSetOn (Icc a b) f

/-- Subset of `Set.Ioo a b` on which `y ↦ f t y` tends to `+∞` as `y → 0⁺`. -/
def posBlowUpSetIoo (a b : ℝ) (f : ℝ → ℝ → ℝ) : Set ℝ := posBlowUpSetOn (Ioo a b) f

/-- Subset of `Set.Icc a b` on which `y ↦ f t y` tends to `+∞` as `y → 0⁺`. -/
def posBlowUpSetIcc (a b : ℝ) (f : ℝ → ℝ → ℝ) : Set ℝ := posBlowUpSetOn (Icc a b) f

@[simp, grind =] theorem mem_blowUpSetOn_iff {s : Set α} {f : α → ℝ → ℝ} {t : α} :
    t ∈ blowUpSetOn s f ↔ t ∈ s ∧ Tendsto (fun y ↦ |f t y|) (𝓝[>] 0) atTop := Iff.rfl

@[simp, grind =] theorem mem_posBlowUpSetOn_iff {s : Set α} {f : α → ℝ → ℝ} {t : α} :
    t ∈ posBlowUpSetOn s f ↔ t ∈ s ∧ Tendsto (f t) (𝓝[>] 0) atTop := Iff.rfl

@[simp, grind =] theorem mem_blowUpSetIoo_iff {a b : ℝ} {f : ℝ → ℝ → ℝ} {t : ℝ} :
    t ∈ blowUpSetIoo a b f ↔ t ∈ Ioo a b ∧ Tendsto (fun y ↦ |f t y|) (𝓝[>] 0) atTop := Iff.rfl

@[simp, grind =] theorem mem_blowUpSetIcc_iff {a b : ℝ} {f : ℝ → ℝ → ℝ} {t : ℝ} :
    t ∈ blowUpSetIcc a b f ↔ t ∈ Icc a b ∧ Tendsto (fun y ↦ |f t y|) (𝓝[>] 0) atTop := Iff.rfl

@[simp, grind =] theorem mem_posBlowUpSetIoo_iff {a b : ℝ} {f : ℝ → ℝ → ℝ} {t : ℝ} :
    t ∈ posBlowUpSetIoo a b f ↔ t ∈ Ioo a b ∧ Tendsto (f t) (𝓝[>] 0) atTop := Iff.rfl

@[simp, grind =] theorem mem_posBlowUpSetIcc_iff {a b : ℝ} {f : ℝ → ℝ → ℝ} {t : ℝ} :
    t ∈ posBlowUpSetIcc a b f ↔ t ∈ Icc a b ∧ Tendsto (f t) (𝓝[>] 0) atTop := Iff.rfl

theorem posBlowUpSetOn_subset_blowUpSetOn (s : Set α) (f : α → ℝ → ℝ) :
    posBlowUpSetOn s f ⊆ blowUpSetOn s f := fun _ ht ↦
  ⟨ht.1, tendsto_atTop_mono (fun _ ↦ le_abs_self _) ht.2⟩

theorem blowUpSetOn_eq_posBlowUpSetOn_of_nonneg {s : Set α} {f : α → ℝ → ℝ}
    (hf : ∀ t ∈ s, ∀ᶠ y in 𝓝[>] 0, 0 ≤ f t y) : blowUpSetOn s f = posBlowUpSetOn s f :=
  Set.ext fun t ↦ ⟨fun ht ↦ ⟨ht.1, ht.2.congr' ((hf t ht.1).mono fun _ hy ↦ abs_of_nonneg hy)⟩,
    fun ht ↦ posBlowUpSetOn_subset_blowUpSetOn s f ht⟩

/-- For eventually strictly positive `g : ℝ → ℝ` as `y → 0⁺`, `g y → +∞` iff `(g y)⁻¹ → 0`.
Positivity guards against Lean's totalized `0⁻¹ = 0`. -/
theorem tendsto_inv_nhdsGT_zero_iff_of_pos {g : ℝ → ℝ} (hg : ∀ᶠ y in 𝓝[>] 0, 0 < g y) :
    Tendsto g (𝓝[>] 0) atTop ↔ Tendsto (fun y ↦ (g y)⁻¹) (𝓝[>] 0) (𝓝 0) := by
  refine ⟨fun h ↦ tendsto_inv_atTop_zero.comp h, fun h ↦ tendsto_atTop.2 fun b ↦ ?_⟩
  filter_upwards [hg, h.eventually (Metric.ball_mem_nhds 0 (show 0 < (max b 1)⁻¹ by positivity))]
    with y hy_pos hy_ball
  rw [Real.dist_eq, sub_zero, abs_of_pos (inv_pos.2 hy_pos)] at hy_ball
  exact (le_max_left b 1).trans ((inv_lt_inv₀ hy_pos (by positivity)).1 hy_ball).le

/-- Unconditional reciprocal characterization of `|g y| → +∞` via `(1 + |g y|)⁻¹ → 0`. -/
theorem tendsto_one_add_abs_inv_nhdsGT_zero_iff {g : ℝ → ℝ} :
    Tendsto (fun y ↦ |g y|) (𝓝[>] 0) atTop ↔
      Tendsto (fun y ↦ (1 + |g y|)⁻¹) (𝓝[>] 0) (𝓝 0) := by
  rw [← tendsto_inv_nhdsGT_zero_iff_of_pos
    (Eventually.of_forall fun _ ↦ add_pos_of_pos_of_nonneg one_pos (abs_nonneg _))]
  exact ⟨fun h ↦ tendsto_const_nhds.add_atTop h, fun h ↦
    (h.atTop_add (tendsto_const_nhds (x := (-1 : ℝ)))).congr fun _ ↦ add_neg_cancel_comm 1 _⟩

/-- Unconditional reciprocal characterization of `g y → +∞` via `(1 + max (g y) 0)⁻¹ → 0`. -/
theorem tendsto_one_add_max_inv_nhdsGT_zero_iff {g : ℝ → ℝ} :
    Tendsto g (𝓝[>] 0) atTop ↔ Tendsto (fun y ↦ (1 + max (g y) 0)⁻¹) (𝓝[>] 0) (𝓝 0) := by
  rw [← tendsto_inv_nhdsGT_zero_iff_of_pos
    (Eventually.of_forall fun _ ↦ add_pos_of_pos_of_nonneg one_pos (le_max_right _ _))]
  refine ⟨fun h ↦ tendsto_const_nhds.add_atTop (tendsto_atTop_mono (fun _ ↦ le_max_left _ _) h),
    fun h ↦ tendsto_atTop.2 fun b ↦ ?_⟩
  filter_upwards [tendsto_atTop.1 h (max (b + 1) 2)] with y hy
  rcases lt_or_ge (g y) 0 with hlt | hge
  · rw [max_eq_right hlt.le] at hy; linarith [le_max_right (b + 1) 2]
  · rw [max_eq_left hge] at hy; linarith [le_max_left (b + 1) 2]

end BlowUpSets

/-! ### 2. Measurability and Zakon's Almost-Uniform Blow-Up Theorem -/

section ZakonBlowUp

private lemma forall_rat_Ioo_le_iff_continuousOn {h : ℝ → ℝ} {γ δ M : ℝ}
    (hδγ : δ ≤ γ) (hh : ContinuousOn h (Ioo 0 γ)) :
    (∀ q : ℚ, (q : ℝ) ∈ Ioo 0 δ → M ≤ h q) ↔ ∀ y ∈ Ioo 0 δ, M ≤ h y := by
  refine ⟨fun hq y hy ↦ ?_, fun hy q hq ↦ hy q hq⟩
  by_contra! hlt
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 <| Filter.inter_mem
    ((hh.continuousAt (Ioo_mem_nhds hy.1 (hy.2.trans_le hδγ))).preimage_mem_nhds
      (Iio_mem_nhds hlt)) (Ioo_mem_nhds hy.1 hy.2)
  obtain ⟨q, hqy, hq_lt⟩ := exists_rat_btwn (lt_add_of_pos_right y (half_pos hε))
  have hqb : (q : ℝ) ∈ Metric.ball y ε := by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.2 hqy)]; linarith
  exact absurd (hq q (hball hqb).2) (not_le_of_gt (hball hqb).1)

private lemma tendsto_nhdsGT_zero_atTop_iff_rat {g : ℝ → ℝ} {γ : ℝ} (hγ : 0 < γ)
    (hg : ContinuousOn g (Ioo 0 γ)) :
    Tendsto g (𝓝[>] 0) atTop ↔
      ∀ m : ℕ, ∃ n : ℕ, ∀ q : ℚ, (q : ℝ) ∈ Ioo 0 (γ / ((n : ℝ) + 2)) → (m : ℝ) ≤ g q := by
  refine ⟨fun h m ↦ ?_, fun h ↦ tendsto_atTop.2 fun B ↦ ?_⟩
  · obtain ⟨ε, hε, hU⟩ := Metric.eventually_nhds_iff.1
      (eventually_nhdsWithin_iff.1 (h.eventually (eventually_ge_atTop (m : ℝ))))
    obtain ⟨n, hn⟩ := exists_nat_gt (γ / min ε γ)
    refine ⟨n, fun q hq ↦ hU ?_ hq.1⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos hq.1]
    exact (hq.2.trans ((div_lt_iff₀ (by positivity)).2 <| by
      nlinarith [(div_lt_iff₀ (lt_min hε hγ)).1 hn, lt_min hε hγ])).trans_le (min_le_left _ _)
  · obtain ⟨m, hm⟩ := exists_nat_ge B; obtain ⟨n, hn⟩ := h m
    filter_upwards [Ioo_mem_nhdsGT (show 0 < γ / ((n : ℝ) + 2) by positivity)] with y hy
    exact hm.trans ((forall_rat_Ioo_le_iff_continuousOn (div_le_self hγ.le (by linarith)) hg).1
      hn y hy)

/-- Countable rational representation for `MeasureTheory.blowUpSetOn` under right-continuity. -/
theorem blowUpSetOn_eq_iInter_iUnion_rat {α : Type*} (s : Set α) (f : α → ℝ → ℝ) {γ : ℝ}
    (hγ : 0 < γ) (hf : ∀ t ∈ s, ContinuousOn (f t) (Ioo 0 γ)) :
    blowUpSetOn s f = s ∩ ⋂ m : ℕ, ⋃ n : ℕ,
      ⋂ q : {q : ℚ // (q : ℝ) ∈ Ioo 0 (γ / ((n : ℝ) + 2))}, {t : α | (m : ℝ) ≤ |f t q|} := by
  ext t
  simp only [mem_blowUpSetOn_iff, mem_inter_iff, mem_iInter, mem_iUnion, mem_ofPred_eq,
    Subtype.forall, and_congr_right_iff]
  exact fun ht ↦ tendsto_nhdsGT_zero_atTop_iff_rat hγ (hf t ht).abs

/-- Measurability of `MeasureTheory.blowUpSetOn` under right-continuity on `(0, γ)` and
measurability at rational heights. -/
theorem measurableSet_blowUpSetOn_of_continuousOn_right {α : Type*} [MeasurableSpace α]
    {s : Set α} {f : α → ℝ → ℝ} {γ : ℝ} (hγ : 0 < γ) (hsm : MeasurableSet s)
    (hf_cont : ∀ t ∈ s, ContinuousOn (f t) (Ioo 0 γ))
    (hf_meas : ∀ q : ℚ, (q : ℝ) ∈ Ioo 0 γ → Measurable (fun t ↦ f t q)) :
    MeasurableSet (blowUpSetOn s f) := by
  rw [blowUpSetOn_eq_iInter_iUnion_rat s f hγ hf_cont]
  exact hsm.inter (.iInter fun _ ↦ .iUnion fun _ ↦ .iInter fun q ↦ measurableSet_le measurable_const
    (hf_meas q.1 ⟨q.2.1, q.2.2.trans_le (div_le_self hγ.le (by linarith))⟩).norm)

/-- Sequential characterization of `MeasureTheory.blowUpSetOn` when `|f t y|` has a one-sided
extended real limit as `y → 0⁺`. -/
theorem blowUpSetOn_eq_iInter_iUnion_nat {α : Type*} (s : Set α) (f : α → ℝ → ℝ) {γ : ℝ}
    (hγ : 0 < γ)
    (hlim : ∀ t ∈ s, ∃ L : EReal, Tendsto (fun y ↦ ((|f t y| : ℝ) : EReal)) (𝓝[>] 0) (𝓝 L)) :
    blowUpSetOn s f =
      s ∩ ⋂ m : ℕ, ⋃ N : ℕ, ⋂ n ≥ N, {t : α | (m : ℝ) ≤ |f t (γ / ((n : ℝ) + 2))|} := by
  ext t
  simp only [mem_blowUpSetOn_iff, mem_inter_iff, mem_iInter, mem_iUnion, mem_ofPred_eq,
    and_congr_right_iff]
  intro ht
  have hseq : Tendsto (fun n : ℕ ↦ γ / ((n : ℝ) + 2)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨(tendsto_const_nhds (x := γ)).div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds),
      Eventually.of_forall fun _ ↦ div_pos hγ (by positivity)⟩
  refine ⟨fun h m ↦ eventually_atTop.1 ((h.comp hseq).eventually (eventually_ge_atTop (m : ℝ))),
    fun h ↦ ?_⟩
  obtain ⟨L, hL⟩ := hlim t ht
  have hL_top : L = ⊤ := by
    by_contra hne
    obtain ⟨r, hr_gt, -⟩ := EReal.exists_between_coe_real (lt_top_iff_ne_top.2 hne)
    obtain ⟨m, hm⟩ := exists_nat_ge r; obtain ⟨N, hN⟩ := h m
    have hle : ((m : ℝ) : EReal) ≤ L := ge_of_tendsto (hL.comp hseq)
      (eventually_atTop.2 ⟨N, fun n hn ↦ EReal.coe_le_coe_iff.2 (hN n hn)⟩)
    exact absurd (EReal.coe_lt_coe_iff.1 (hle.trans_lt hr_gt)) (not_lt_of_ge hm)
  subst hL_top
  exact tendsto_atTop.2 fun B ↦ (hL.eventually (Ioi_mem_nhds (EReal.coe_lt_top B))).mono fun _ hy ↦
    (EReal.coe_lt_coe_iff.1 hy).le

private noncomputable def ratSupEnv {α : Type*} (G : α → ℝ → ℝ) (γ : ℝ) (n : ℕ) (t : α) : ℝ :=
  (⨆ q : {q : ℚ // (q : ℝ) ∈ Ioo 0 (γ / ((n : ℝ) + 2))}, ENNReal.ofReal (G t q)).toReal

private lemma zakon_almost_uniform_aux {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {S : Set α} {h G : α → ℝ → ℝ} {γ : ℝ} {η : ℝ≥0∞} (hγ : 0 < γ) (hη : 0 < η)
    (hSm : NullMeasurableSet S μ) (hSfin : μ S ≠ ⊤)
    (hh_cont : ∀ t ∈ S, ContinuousOn (h t) (Ioo 0 γ))
    (hh_meas : ∀ q : ℚ, (q : ℝ) ∈ Ioo 0 γ → AEMeasurable (fun t ↦ h t q) (μ.restrict S))
    (hG_pos : ∀ t y, 0 < G t y) (hG_le : ∀ t y, G t y ≤ 1)
    (hG_cont : ∀ t ∈ S, ContinuousOn (G t) (Ioo 0 γ))
    (hG_meas : ∀ q : ℚ, (q : ℝ) ∈ Ioo 0 γ → AEMeasurable (fun t ↦ G t q) (μ.restrict S))
    (hE_tend : ∀ t ∈ S, Tendsto (h t) (𝓝[>] 0) atTop → Tendsto (G t) (𝓝[>] 0) (𝓝 0)) :
    let E := {t ∈ S | Tendsto (h t) (𝓝[>] 0) atTop}
    ∃ A ⊆ E, MeasurableSet A ∧ μ (E \ A) < η ∧
      ∀ m : ℕ, ∃ δ > 0, ∀ t ∈ A, ∀ y ∈ Ioo 0 δ, G t y ≤ ((m : ℝ) + 2)⁻¹ := by
  intro E
  have hEm : NullMeasurableSet E μ := by
    have heq : E = (⋂ m : ℕ, ⋃ n : ℕ, ⋂ q : {q : ℚ // (q : ℝ) ∈ Ioo 0 (γ / ((n : ℝ) + 2))},
        {t : α | (m : ℝ) ≤ h t q}) ∩ S := by
      ext t; simp only [E, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_iUnion, Subtype.forall,
        and_comm]
      exact and_congr_right fun ht ↦ tendsto_nhdsGT_zero_atTop_iff_rat hγ (hh_cont t ht)
    rw [heq, ← nullMeasurableSet_restrict hSm]
    exact .iInter fun _ ↦ .iUnion fun _ ↦ .iInter fun q ↦
      (hh_meas q.1 ⟨q.2.1, q.2.2.trans_le (div_le_self hγ.le (by linarith))⟩).nullMeasurable
        measurableSet_Ici
  have hM_nn : ∀ n t, 0 ≤ ratSupEnv G γ n t := fun _ _ ↦ ENNReal.toReal_nonneg
  have hM_meas : ∀ n, AEMeasurable (ratSupEnv G γ n) (μ.restrict S) := fun n ↦
    (AEMeasurable.iSup fun q : {q : ℚ // (q : ℝ) ∈ Ioo 0 (γ / ((n : ℝ) + 2))} ↦
      (hG_meas q.1 ⟨q.2.1, q.2.2.trans_le (div_le_self hγ.le (by linarith))⟩).ennreal_ofReal
    ).ennreal_toReal
  have hM_tend : ∀ t ∈ E, Tendsto (fun n ↦ ratSupEnv G γ n t) atTop (𝓝 0) := fun t ht ↦ by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨r, hr, hU⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1
      ((hE_tend t ht.1 ht.2).eventually (Metric.ball_mem_nhds 0 (half_pos hε))))
    obtain ⟨N, hN⟩ := exists_nat_gt (γ / min r γ)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hδr : γ / ((n : ℝ) + 2) < r := ((div_lt_iff₀ (by positivity)).2 <| by
      nlinarith [(div_lt_iff₀ (lt_min hr hγ)).1 hN, lt_min hr hγ,
        (Nat.cast_le.2 hn : (N : ℝ) ≤ n)]).trans_le (min_le_left _ _)
    have hsup : (⨆ q : {q : ℚ // (q : ℝ) ∈ Ioo 0 (γ / ((n : ℝ) + 2))},
        ENNReal.ofReal (G t q)) ≤ ENNReal.ofReal (ε / 2) := iSup_le fun q ↦
      ENNReal.ofReal_le_ofReal <| by
        have hqb := hU (by rw [Real.dist_eq, sub_zero, abs_of_pos q.2.1]; exact q.2.2.trans hδr)
          q.2.1
        rw [Real.dist_eq, sub_zero, abs_of_pos (hG_pos t q.1)] at hqb; exact hqb.le
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hM_nn n t)]; unfold ratSupEnv
    linarith [(ENNReal.toReal_mono ENNReal.ofReal_ne_top hsup).trans_eq
      (ENNReal.toReal_ofReal (half_pos hε).le)]
  obtain ⟨E₀, hE₀E, hE₀m, hE₀ae⟩ := hEm.exists_measurable_subset_ae_eq
  let η' : ℝ≥0∞ := min (η / 2) 1
  have hη'_lt : η' < η := by
    rcases eq_or_ne η ⊤ with rfl | hne
    · exact (min_le_right _ _).trans_lt ENNReal.one_lt_top
    · exact (min_le_left _ _).trans_lt (ENNReal.half_lt_self hη.ne' hne)
  obtain ⟨T, hTE₀, hTm, hT_le, hTunif⟩ := tendstoUniformlyOn_of_ae_tendsto_of_aemeasurable_edist
    (fun n ↦ (hM_meas n).edist aemeasurable_const) hE₀m.nullMeasurableSet
    (by rw [Measure.restrict_apply hE₀m]
        exact ne_top_of_le_ne_top hSfin (measure_mono Set.inter_subset_right))
    (Eventually.of_forall fun t ht ↦ hM_tend t (hE₀E ht))
    (lt_min (ENNReal.half_pos hη.ne') zero_lt_one)
  obtain ⟨A, hA_sub, hAm, hA_ae⟩ :=
    (hE₀m.nullMeasurableSet.diff hTm).exists_measurable_subset_ae_eq
  have hAE : A ⊆ E := hA_sub.trans sdiff_subset |>.trans hE₀E
  have hES : E ⊆ S := fun _ ht ↦ ht.1
  refine ⟨A, hAE, hAm, lt_of_le_of_lt ?_ hη'_lt, fun m ↦ ?_⟩
  · have hcov : E \ A ⊆ (E \ E₀) ∪ T ∪ ((E₀ \ T) \ A) := fun t ht ↦ by
      by_cases htE₀ : t ∈ E₀
      · by_cases htT : t ∈ T
        · exact Or.inl (Or.inr htT)
        · exact Or.inr ⟨⟨htE₀, htT⟩, ht.2⟩
      · exact Or.inl (Or.inl ⟨ht.1, htE₀⟩)
    have hT_eq : μ T ≤ η' := by
      rwa [Measure.restrict_eq_self μ (hTE₀.trans (hE₀E.trans hES))] at hT_le
    have hdiff_zero : μ ((E₀ \ T) \ A) = 0 := by
      rw [← Measure.restrict_eq_self μ (sdiff_subset.trans sdiff_subset |>.trans (hE₀E.trans hES))]
      exact (ae_eq_set.1 hA_ae).2
    calc μ (E \ A) ≤ μ ((E \ E₀) ∪ T ∪ ((E₀ \ T) \ A)) := measure_mono hcov
      _ ≤ μ (E \ E₀) + μ T + μ ((E₀ \ T) \ A) :=
        (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
      _ ≤ 0 + η' + 0 := by
        rw [(ae_eq_set.1 hE₀ae).2, hdiff_zero]; exact add_le_add (add_le_add le_rfl hT_eq) le_rfl
      _ = η' := by simp
  · obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (Metric.tendstoUniformlyOn_iff.1 hTunif
      ((m : ℝ) + 2)⁻¹ (by positivity))
    refine ⟨γ / ((N₀ : ℝ) + 2), by positivity, fun t ht y hy ↦ ?_⟩
    have h_rat : ∀ q : ℚ, (q : ℝ) ∈ Ioo 0 (γ / ((N₀ : ℝ) + 2)) →
        -((m : ℝ) + 2)⁻¹ ≤ -G t q := fun q hq ↦ by
      have hdist := hN₀ N₀ le_rfl t (hA_sub ht)
      rw [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg (hM_nn N₀ t)] at hdist
      have hG_le_M : G t q ≤ ratSupEnv G γ N₀ t := by
        simpa [ratSupEnv, ENNReal.toReal_ofReal (hG_pos t q).le] using ENNReal.toReal_mono
          (ne_top_of_le_ne_top ENNReal.one_ne_top
            (iSup_le fun q' : {q' : ℚ // (q' : ℝ) ∈ Ioo 0 (γ / ((N₀ : ℝ) + 2))} ↦
              ENNReal.ofReal_le_one.2 (hG_le t (q'.1 : ℝ))))
          (le_iSup (fun q' : {q' : ℚ // (q' : ℝ) ∈ Ioo 0 (γ / ((N₀ : ℝ) + 2))} ↦
            ENNReal.ofReal (G t q')) ⟨q, hq⟩)
      linarith
    linarith [(forall_rat_Ioo_le_iff_continuousOn (h := fun z ↦ -G t z)
      (div_le_self hγ.le (by linarith)) (hG_cont t (hES (hAE ht))).neg).1 h_rat y hy]

/-- **Zakon's almost-uniform blow-up theorem**: on a finite-measure null-measurable set `S`,
for every `η > 0` there is a measurable subset `A ⊆ blowUpSetOn S f` with
`μ (blowUpSetOn S f \ A) < η` such that `|f t y|` blows up uniformly over `t ∈ A` as `y → 0⁺`. -/
theorem zakon_almost_uniform_blowUpOn {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {S : Set α} {f : α → ℝ → ℝ} {γ : ℝ} {η : ℝ≥0∞} (hγ : 0 < γ) (hη : 0 < η)
    (hSm : NullMeasurableSet S μ) (hSfin : μ S ≠ ⊤)
    (hf_cont : ∀ t ∈ S, ContinuousOn (f t) (Ioo 0 γ))
    (hf_meas : ∀ q : ℚ, (q : ℝ) ∈ Ioo 0 γ → AEMeasurable (fun t ↦ f t q) (μ.restrict S)) :
    ∃ A ⊆ blowUpSetOn S f, MeasurableSet A ∧ μ (blowUpSetOn S f \ A) < η ∧
      ∀ m : ℕ, ∃ δ > 0, ∀ t ∈ A, ∀ y ∈ Ioo 0 δ, (m : ℝ) < |f t y| := by
  obtain ⟨A, hAE, hAm, hμ, hunif⟩ := zakon_almost_uniform_aux hγ hη hSm hSfin
    (fun t ht ↦ (hf_cont t ht).abs) (fun q hq ↦ (hf_meas q hq).norm)
    (fun t y ↦ inv_pos.2 (add_pos_of_pos_of_nonneg one_pos (abs_nonneg (f t y))))
    (fun t y ↦ inv_le_one_of_one_le₀ (by linarith [abs_nonneg (f t y)]))
    (fun t ht ↦ ((hf_cont t ht).abs.const_add 1).inv₀ fun y _ ↦
      (add_pos_of_pos_of_nonneg one_pos (abs_nonneg (f t y))).ne')
    (fun q hq ↦ ((hf_meas q hq).norm.const_add 1).inv)
    (fun _ _ ht ↦ tendsto_one_add_abs_inv_nhdsGT_zero_iff.1 ht)
  refine ⟨A, hAE, hAm, hμ, fun m ↦ ?_⟩
  obtain ⟨δ, hδ, hm⟩ := hunif m
  refine ⟨δ, hδ, fun t ht y hy ↦ ?_⟩
  have h1 := hm t ht y hy
  rw [inv_le_inv₀ (add_pos_of_pos_of_nonneg one_pos (abs_nonneg _)) (by positivity)] at h1; linarith

/-- Positive-valued variant of `MeasureTheory.zakon_almost_uniform_blowUpOn`. -/
theorem zakon_almost_uniform_posBlowUpOn {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {S : Set α} {f : α → ℝ → ℝ} {γ : ℝ} {η : ℝ≥0∞} (hγ : 0 < γ) (hη : 0 < η)
    (hSm : NullMeasurableSet S μ) (hSfin : μ S ≠ ⊤)
    (hf_cont : ∀ t ∈ S, ContinuousOn (f t) (Ioo 0 γ))
    (hf_meas : ∀ q : ℚ, (q : ℝ) ∈ Ioo 0 γ → AEMeasurable (fun t ↦ f t q) (μ.restrict S)) :
    ∃ A ⊆ posBlowUpSetOn S f, MeasurableSet A ∧ μ (posBlowUpSetOn S f \ A) < η ∧
      ∀ m : ℕ, ∃ δ > 0, ∀ t ∈ A, ∀ y ∈ Ioo 0 δ, (m : ℝ) < f t y := by
  obtain ⟨A, hAE, hAm, hμ, hunif⟩ := zakon_almost_uniform_aux hγ hη hSm hSfin hf_cont hf_meas
    (fun t y ↦ inv_pos.2 (add_pos_of_pos_of_nonneg one_pos (le_max_right (f t y) 0)))
    (fun t y ↦ inv_le_one_of_one_le₀ (by linarith [le_max_right (f t y) 0]))
    (fun t ht ↦ (((hf_cont t ht).sup continuousOn_const).const_add 1).inv₀ fun y _ ↦
      (add_pos_of_pos_of_nonneg one_pos (le_max_right (f t y) 0)).ne')
    (fun q hq ↦ (((hf_meas q hq).sup aemeasurable_const).const_add 1).inv)
    (fun _ _ ht ↦ tendsto_one_add_max_inv_nhdsGT_zero_iff.1 ht)
  refine ⟨A, hAE, hAm, hμ, fun m ↦ ?_⟩
  obtain ⟨δ, hδ, hm⟩ := hunif m
  refine ⟨δ, hδ, fun t ht y hy ↦ ?_⟩
  have h1 := hm t ht y hy
  rw [inv_le_inv₀ (add_pos_of_pos_of_nonneg one_pos (le_max_right _ 0)) (by positivity)] at h1
  rcases lt_or_ge (f t y) 0 with hlt | hge
  · rw [max_eq_right hlt.le] at h1; linarith
  · rw [max_eq_left hge] at h1; linarith

/-- Interval specialization of Zakon's theorem on `Ioo a b`. -/
theorem zakon_almost_uniform_blowUpIoo {a b γ : ℝ} {η : ℝ≥0∞} {f : ℝ → ℝ → ℝ}
    (hγ : 0 < γ) (hη : 0 < η) (hf_right : ∀ t ∈ Ioo a b, ContinuousOn (f t) (Ioo 0 γ))
    (hf_left : ∀ q : ℚ, (q : ℝ) ∈ Ioo 0 γ → ContinuousOn (fun t ↦ f t q) (Ioo a b)) :
    ∃ A ⊆ blowUpSetIoo a b f, MeasurableSet A ∧ volume (blowUpSetIoo a b f \ A) < η ∧
      ∀ m : ℕ, ∃ δ > 0, ∀ t ∈ A, ∀ y ∈ Ioo 0 δ, (m : ℝ) < |f t y| :=
  zakon_almost_uniform_blowUpOn hγ hη measurableSet_Ioo.nullMeasurableSet
    (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top) hf_right
    fun q hq ↦ (hf_left q hq).aemeasurable measurableSet_Ioo

/-- Positive interval specialization of Zakon's theorem on `Ioo a b`. -/
theorem zakon_almost_uniform_posBlowUpIoo {a b γ : ℝ} {η : ℝ≥0∞} {f : ℝ → ℝ → ℝ}
    (hγ : 0 < γ) (hη : 0 < η) (hf_right : ∀ t ∈ Ioo a b, ContinuousOn (f t) (Ioo 0 γ))
    (hf_left : ∀ q : ℚ, (q : ℝ) ∈ Ioo 0 γ → ContinuousOn (fun t ↦ f t q) (Ioo a b)) :
    ∃ A ⊆ posBlowUpSetIoo a b f, MeasurableSet A ∧ volume (posBlowUpSetIoo a b f \ A) < η ∧
      ∀ m : ℕ, ∃ δ > 0, ∀ t ∈ A, ∀ y ∈ Ioo 0 δ, (m : ℝ) < f t y :=
  zakon_almost_uniform_posBlowUpOn hγ hη measurableSet_Ioo.nullMeasurableSet
    (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top) hf_right
    fun q hq ↦ (hf_left q hq).aemeasurable measurableSet_Ioo

/-- Non-vacuity witness: `f t y = y⁻¹` blows up positively on all of `(0, 1)`. -/
theorem posBlowUpSetIoo_inv_eq : posBlowUpSetIoo 0 1 (fun _ y ↦ y⁻¹) = Ioo 0 1 :=
  Set.ext fun _ ↦ ⟨fun ht ↦ ht.1, fun ht ↦ ⟨ht, tendsto_inv_nhdsGT_zero⟩⟩

/-- Failure witness: a constant function has empty blow-up set. -/
theorem blowUpSetIoo_const_eq_empty (a b c : ℝ) : blowUpSetIoo a b (fun _ _ ↦ c) = ∅ := by
  ext t; simp only [mem_blowUpSetIoo_iff, mem_empty_iff_false, iff_false, not_and]
  intro _ h
  obtain ⟨_, hy⟩ := ((h.eventually (eventually_gt_atTop |c|)).and (Ioo_mem_nhdsGT one_pos)).exists
  exact absurd hy.1 (not_lt_of_ge le_rfl)

/-- Sharpness witness: `f t y = t / y` blows up on `(0, 1)`, yet admits no uniform `δ > 0`
without removing an exceptional set near `t = 0`. -/
theorem posBlowUpSetIoo_div_eq_and_not_uniform :
    posBlowUpSetIoo 0 1 (fun t y ↦ t / y) = Ioo 0 1 ∧
      ¬ ∃ δ > 0, ∀ t ∈ Ioo 0 1, ∀ y ∈ Ioo 0 δ, (1 : ℝ) < t / y := by
  refine ⟨Set.ext fun t ↦ ⟨fun ht ↦ ht.1, fun ht ↦ ⟨ht, by
      simpa only [div_eq_mul_inv] using
        Filter.Tendsto.const_mul_atTop ht.1 tendsto_inv_nhdsGT_zero⟩⟩, ?_⟩
  rintro ⟨δ, hδ, h⟩
  let y : ℝ := min (δ / 2) (1 / 2)
  have hy : y ∈ Ioo 0 δ :=
    ⟨lt_min (half_pos hδ) (by positivity), (min_le_left _ _).trans_lt (half_lt_self hδ)⟩
  have hlt := h (y / 2) ⟨half_pos hy.1, (half_lt_self hy.1).trans_le
    ((min_le_right _ _).trans (by norm_num))⟩ y hy
  have heq : (y / 2) / y = 1 / 2 := by field_simp [hy.1.ne']
  linarith

end ZakonBlowUp

/-! ### 3. Asymmetric $C^1$ Cutoff Spline and Moving-Curve Fubini Bounds -/

section CutoffFubini

/-- Piecewise cubic/linear antitone $C^1$ spline equal to `1` on `(-∞, 1 / 8]`, linear with slope
`-3 / 2` on `[1 / 4, 3 / 4]`, and `0` on `[7 / 8, ∞)`. -/
def cutoffSpline (x : ℝ) : ℝ :=
  if x ≤ 1 / 8 then 1
  else if x ≤ 1 / 4 then 1 - (8 * x - 1) ^ 2 * (3 - (8 * x - 1)) / 16
  else if x ≤ 3 / 4 then 5 / 4 - 3 / 2 * x
  else if x ≤ 7 / 8 then (7 - 8 * x) ^ 2 * (3 - (7 - 8 * x)) / 16
  else 0

/-- Explicit derivative of `MeasureTheory.cutoffSpline`. -/
def cutoffSplineDeriv (x : ℝ) : ℝ :=
  if x ≤ 1 / 8 then 0
  else if x ≤ 1 / 4 then -3 * (8 * x - 1) + 3 / 2 * (8 * x - 1) ^ 2
  else if x ≤ 3 / 4 then -(3 / 2)
  else if x ≤ 7 / 8 then -3 * (7 - 8 * x) + 3 / 2 * (7 - 8 * x) ^ 2
  else 0

@[grind =] theorem cutoffSpline_eq_one_of_le {x : ℝ} (hx : x ≤ 1 / 8) :
    cutoffSpline x = 1 := by simp only [cutoffSpline, hx, ↓reduceIte]

@[simp, grind =] theorem cutoffSpline_eq_zero_of_ge {x : ℝ} (hx : 7 / 8 ≤ x) :
    cutoffSpline x = 0 := by
  unfold cutoffSpline; rcases eq_or_lt_of_le hx with rfl | hgt
  · norm_num
  · simp only [show ¬x ≤ 1 / 8 by linarith, show ¬x ≤ 1 / 4 by linarith,
      show ¬x ≤ 3 / 4 by linarith, hgt.not_ge, ↓reduceIte]

private lemma hasDerivAt_eq {f g : ℝ → ℝ} {f' g' x : ℝ} (h : HasDerivAt f f' x)
    (hf : ∀ s, g s = f s) (hf' : f' = g') : HasDerivAt g g' x :=
  (h.congr_of_eventuallyEq (Eventually.of_forall hf)).congr_deriv hf'

private lemma hasDerivAt_if_le (a : ℝ) {f g f' g' : ℝ → ℝ}
    (hf : ∀ t, HasDerivAt f (f' t) t) (hg : ∀ t, HasDerivAt g (g' t) t)
    (h₀ : f a = g a) (h₁ : f' a = g' a) (t : ℝ) :
    HasDerivAt (fun x ↦ if x ≤ a then f x else g x) (if t ≤ a then f' t else g' t) t := by
  have hglue := TauCeti.hasDerivAt_if_nonneg
    (f' := fun u ↦ -f' (a - u)) (g' := fun u ↦ -g' (a - u))
    (fun u ↦ hasDerivAt_eq ((hf (a - u)).comp u ((hasDerivAt_id u).const_sub a))
      (fun _ ↦ rfl) (by ring))
    (fun u ↦ hasDerivAt_eq ((hg (a - u)).comp u ((hasDerivAt_id u).const_sub a))
      (fun _ ↦ rfl) (by ring))
    (by simpa using h₀) (by simpa using congrArg Neg.neg h₁) (a - t)
  refine hasDerivAt_eq (hglue.comp t ((hasDerivAt_id t).const_sub a))
    (fun x ↦ by simp only [Function.comp_def, sub_sub_cancel, sub_nonneg]) ?_
  by_cases hta : t ≤ a
  · simp only [sub_nonneg, ite_eq_left hta, sub_sub_cancel]; ring
  · simp only [sub_nonneg, ite_eq_right hta, sub_sub_cancel]; ring

theorem hasDerivAt_cutoffSpline (x : ℝ) : HasDerivAt cutoffSpline (cutoffSplineDeriv x) x := by
  have hp₁ : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ 1 - (8 * s - 1) ^ 2 * (3 - (8 * s - 1)) / 16)
      (-3 * (8 * t - 1) + 3 / 2 * (8 * t - 1) ^ 2) t := fun t ↦ by
    have hu : HasDerivAt (fun s : ℝ ↦ 8 * s - 1) 8 t :=
      hasDerivAt_eq (((hasDerivAt_id t).const_mul 8).sub_const 1) (fun _ ↦ rfl) (by ring)
    exact hasDerivAt_eq ((hasDerivAt_const t 1).sub
      (((hu.pow 2).mul ((hasDerivAt_const t 3).sub hu)).div_const 16))
      (fun _ ↦ rfl) (by dsimp; ring)
  have hp₂ : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ 5 / 4 - 3 / 2 * s) (-(3 / 2)) t := fun t ↦
    hasDerivAt_eq ((hasDerivAt_const t (5 / 4)).sub ((hasDerivAt_id t).const_mul (3 / 2)))
      (fun _ ↦ rfl) (by ring)
  have hp₃ : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ (7 - 8 * s) ^ 2 * (3 - (7 - 8 * s)) / 16)
      (-3 * (7 - 8 * t) + 3 / 2 * (7 - 8 * t) ^ 2) t := fun t ↦ by
    have hv : HasDerivAt (fun s : ℝ ↦ 7 - 8 * s) (-8) t :=
      hasDerivAt_eq ((hasDerivAt_const t 7).sub ((hasDerivAt_id t).const_mul 8))
        (fun _ ↦ rfl) (by ring)
    exact hasDerivAt_eq (((hv.pow 2).mul ((hasDerivAt_const t 3).sub hv)).div_const 16)
      (fun _ ↦ rfl) (by dsimp; ring)
  exact hasDerivAt_if_le (1 / 8) (fun t ↦ hasDerivAt_const t 1)
    (hasDerivAt_if_le (1 / 4) hp₁ (hasDerivAt_if_le (3 / 4) hp₂
      (hasDerivAt_if_le (7 / 8) hp₃ (fun t ↦ hasDerivAt_const t 0) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num)) (by norm_num) (by norm_num)) (by norm_num) (by norm_num) x

private lemma continuous_if_le {a : ℝ} {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (heq : f a = g a) : Continuous (fun t ↦ if t ≤ a then f t else g t) :=
  hf.if (fun t ht ↦ by
    have : t = a := by simpa [show {x : ℝ | x ≤ a} = Iic a from rfl, frontier_Iic] using ht
    subst t; exact heq) hg

private lemma continuous_cutoffSplineDeriv : Continuous cutoffSplineDeriv :=
  continuous_if_le continuous_const (continuous_if_le (by fun_prop)
    (continuous_if_le continuous_const (continuous_if_le (by fun_prop) continuous_const
      (by norm_num)) (by norm_num)) (by norm_num)) (by norm_num)

/-- `MeasureTheory.cutoffSpline` is continuously differentiable on `ℝ`. -/
theorem contDiff_cutoffSpline : ContDiff ℝ 1 cutoffSpline :=
  contDiff_one_iff_deriv.2 ⟨fun x ↦ (hasDerivAt_cutoffSpline x).differentiableAt,
    by simpa only [show deriv cutoffSpline = cutoffSplineDeriv from
      funext fun x ↦ (hasDerivAt_cutoffSpline x).deriv] using continuous_cutoffSplineDeriv⟩

private lemma cutoffSplineDeriv_mem_Icc (x : ℝ) : cutoffSplineDeriv x ∈ Icc (-(3 / 2)) 0 := by
  have hquad : ∀ u ∈ Icc (0 : ℝ) 1, -3 * u + 3 / 2 * u ^ 2 ∈ Icc (-(3 / 2)) 0 := fun u hu ↦
    ⟨by nlinarith [sq_nonneg (1 - u), hu.1, hu.2], by nlinarith [hu.1, hu.2]⟩
  unfold cutoffSplineDeriv; split_ifs
  · exact ⟨by norm_num, le_rfl⟩
  · exact hquad (8 * x - 1) ⟨by linarith, by linarith⟩
  · exact ⟨le_rfl, by norm_num⟩
  · exact hquad (7 - 8 * x) ⟨by linarith, by linarith⟩
  · exact ⟨by norm_num, le_rfl⟩

theorem deriv_cutoffSpline_eq_of_mem_Icc {x : ℝ} (hx : x ∈ Icc (1 / 4) (3 / 4)) :
    deriv cutoffSpline x = -(3 / 2) := by
  rw [(hasDerivAt_cutoffSpline x).deriv]; unfold cutoffSplineDeriv
  rcases eq_or_lt_of_le hx.1 with rfl | hlt
  · norm_num
  · simp only [show ¬x ≤ 1 / 8 by linarith [hx.1], hlt.not_ge, hx.2, ↓reduceIte]

theorem deriv_cutoffSpline_mem_Icc (x : ℝ) : deriv cutoffSpline x ∈ Icc (-(3 / 2)) 0 :=
  (hasDerivAt_cutoffSpline x).deriv ▸ cutoffSplineDeriv_mem_Icc x

theorem antitone_cutoffSpline : Antitone cutoffSpline :=
  antitone_of_deriv_nonpos (fun x ↦ (hasDerivAt_cutoffSpline x).differentiableAt)
    fun x ↦ (deriv_cutoffSpline_mem_Icc x).2

theorem cutoffSpline_mem_Icc (x : ℝ) : cutoffSpline x ∈ Icc 0 1 :=
  ⟨(le_total x (7 / 8)).elim
      (fun hx ↦ (cutoffSpline_eq_zero_of_ge le_rfl).symm.trans_le (antitone_cutoffSpline hx))
      (fun hx ↦ (cutoffSpline_eq_zero_of_ge hx).ge),
   (le_total (1 / 8) x).elim
      (fun hx ↦ (antitone_cutoffSpline hx).trans_eq (cutoffSpline_eq_one_of_le le_rfl))
      (fun hx ↦ (cutoffSpline_eq_one_of_le hx).le)⟩

/-- Asymmetric $C^1$ moving cutoff centered at `0` with left width `δ` and right width `γ`. -/
def asymmetricMovingCutoff (δ γ x : ℝ) : ℝ :=
  if x ≤ 0 then cutoffSpline (-x / δ) else cutoffSpline (x / γ)

theorem asymmetricMovingCutoff_mem_Icc (δ γ x : ℝ) : asymmetricMovingCutoff δ γ x ∈ Icc 0 1 := by
  unfold asymmetricMovingCutoff; split_ifs <;> exact cutoffSpline_mem_Icc _

theorem asymmetricMovingCutoff_eq_one_of_mem_Icc {δ γ x : ℝ} (hδ : 0 < δ) (hγ : 0 < γ)
    (hx : x ∈ Icc (-(δ / 8)) (γ / 8)) : asymmetricMovingCutoff δ γ x = 1 := by
  unfold asymmetricMovingCutoff; split_ifs
  · exact cutoffSpline_eq_one_of_le ((div_le_iff₀ hδ).2 (by linarith [hx.1]))
  · exact cutoffSpline_eq_one_of_le ((div_le_iff₀ hγ).2 (by linarith [hx.2]))

theorem asymmetricMovingCutoff_eq_zero_of_le {δ γ x : ℝ} (hδ : 0 < δ) (hx : x ≤ -(7 * δ / 8)) :
    asymmetricMovingCutoff δ γ x = 0 := by
  simp only [asymmetricMovingCutoff, show x ≤ 0 by linarith, ↓reduceIte]
  exact cutoffSpline_eq_zero_of_ge ((le_div_iff₀ hδ).2 (by linarith))

theorem asymmetricMovingCutoff_eq_zero_of_ge {δ γ x : ℝ} (hγ : 0 < γ) (hx : 7 * γ / 8 ≤ x) :
    asymmetricMovingCutoff δ γ x = 0 := by
  simp only [asymmetricMovingCutoff, show ¬x ≤ 0 by linarith, ↓reduceIte]
  exact cutoffSpline_eq_zero_of_ge ((le_div_iff₀ hγ).2 (by linarith))

theorem support_asymmetricMovingCutoff_subset {δ γ : ℝ} (hδ : 0 < δ) (hγ : 0 < γ) :
    Function.support (asymmetricMovingCutoff δ γ) ⊆ Ioo (-δ) γ := fun x hx ↦ by
  by_contra hnot; rw [mem_Ioo, not_and_or, not_lt, not_lt] at hnot
  rcases hnot with hle | hge
  · exact hx (asymmetricMovingCutoff_eq_zero_of_le hδ (by linarith))
  · exact hx (asymmetricMovingCutoff_eq_zero_of_ge hγ (by linarith))

theorem hasDerivAt_asymmetricMovingCutoff (δ γ x : ℝ) :
    HasDerivAt (asymmetricMovingCutoff δ γ)
      (if x ≤ 0 then -(cutoffSplineDeriv (-x / δ) / δ) else cutoffSplineDeriv (x / γ) / γ) x := by
  have hL : ∀ t, HasDerivAt (fun s ↦ cutoffSpline (-s / δ))
      (-(cutoffSplineDeriv (-t / δ) / δ)) t := fun t ↦ by
    have hs : HasDerivAt (fun s : ℝ ↦ -s / δ) (-(1 / δ)) t :=
      hasDerivAt_eq (((hasDerivAt_id t).neg).div_const δ) (fun _ ↦ rfl) (by ring)
    exact hasDerivAt_eq ((hasDerivAt_cutoffSpline (-t / δ)).comp t hs) (fun _ ↦ rfl) (by ring)
  have hR : ∀ t, HasDerivAt (fun s ↦ cutoffSpline (s / γ)) (cutoffSplineDeriv (t / γ) / γ) t :=
    fun t ↦ by
      have hs : HasDerivAt (fun s : ℝ ↦ s / γ) (1 / γ) t :=
        hasDerivAt_eq ((hasDerivAt_id t).div_const γ) (fun _ ↦ rfl) (by ring)
      exact hasDerivAt_eq ((hasDerivAt_cutoffSpline (t / γ)).comp t hs) (fun _ ↦ rfl) (by ring)
  exact hasDerivAt_if_le 0 hL hR (by simp) (by simp [cutoffSplineDeriv]) x

/-- `MeasureTheory.asymmetricMovingCutoff δ γ` is `C¹` on `ℝ` for any `δ, γ : ℝ`. -/
theorem contDiff_asymmetricMovingCutoff (δ γ : ℝ) : ContDiff ℝ 1 (asymmetricMovingCutoff δ γ) := by
  refine contDiff_one_iff_deriv.2
    ⟨fun x ↦ (hasDerivAt_asymmetricMovingCutoff δ γ x).differentiableAt, ?_⟩
  rw [show deriv (asymmetricMovingCutoff δ γ) = fun x ↦
      if x ≤ 0 then -(cutoffSplineDeriv (-x / δ) / δ) else cutoffSplineDeriv (x / γ) / γ from
    funext fun x ↦ (hasDerivAt_asymmetricMovingCutoff δ γ x).deriv]
  exact continuous_if_le
    ((continuous_cutoffSplineDeriv.comp (continuous_neg.div_const δ)).div_const δ).neg
    ((continuous_cutoffSplineDeriv.comp (continuous_id.div_const γ)).div_const γ)
    (by simp [cutoffSplineDeriv])

theorem deriv_asymmetricMovingCutoff_of_mem_left {δ γ x : ℝ} (hδ : 0 < δ)
    (hx : x ∈ Icc (-(3 * δ / 4)) (-(δ / 4))) :
    deriv (asymmetricMovingCutoff δ γ) x = 3 / (2 * δ) := by
  rw [(hasDerivAt_asymmetricMovingCutoff δ γ x).deriv]
  have hc := deriv_cutoffSpline_eq_of_mem_Icc
    (show -x / δ ∈ Icc (1 / 4) (3 / 4) from
      ⟨(le_div_iff₀ hδ).2 (by linarith [hx.2]), (div_le_iff₀ hδ).2 (by linarith [hx.1])⟩)
  rw [(hasDerivAt_cutoffSpline (-x / δ)).deriv] at hc
  simp only [show x ≤ 0 by linarith [hx.2], ↓reduceIte, hc]; field_simp [hδ.ne']

theorem deriv_asymmetricMovingCutoff_mem_Icc_left {δ γ x : ℝ} (hδ : 0 < δ) (hx : x ≤ 0) :
    deriv (asymmetricMovingCutoff δ γ) x ∈ Icc 0 (3 / (2 * δ)) := by
  rw [(hasDerivAt_asymmetricMovingCutoff δ γ x).deriv, ite_eq_left hx]
  have hc := cutoffSplineDeriv_mem_Icc (-x / δ)
  refine ⟨neg_nonneg.2 (div_nonpos_of_nonpos_of_nonneg hc.2 hδ.le), ?_⟩
  rw [← neg_div, div_le_iff₀ hδ]
  linarith [hc.1, show 3 / (2 * δ) * δ = 3 / 2 by field_simp [hδ.ne']]

theorem deriv_asymmetricMovingCutoff_mem_Icc_right {δ γ x : ℝ} (hγ : 0 < γ) (hx : 0 ≤ x) :
    deriv (asymmetricMovingCutoff δ γ) x ∈ Icc (-(3 / (2 * γ))) 0 := by
  rw [(hasDerivAt_asymmetricMovingCutoff δ γ x).deriv]
  rcases eq_or_lt_of_le hx with rfl | hpos
  · simp only [le_refl, ↓reduceIte, neg_zero, zero_div, show cutoffSplineDeriv 0 = 0 by
      simp [cutoffSplineDeriv], mem_Icc, and_true]; exact neg_nonpos.2 (by positivity)
  · rw [ite_eq_right hpos.not_ge]
    have hc := cutoffSplineDeriv_mem_Icc (x / γ)
    refine ⟨?_, div_nonpos_of_nonpos_of_nonneg hc.2 hγ.le⟩
    rw [le_div_iff₀ hγ]
    linarith [hc.1, show -(3 / (2 * γ)) * γ = -(3 / 2) by field_simp [hγ.ne']]

theorem abs_deriv_asymmetricMovingCutoff_le {δ γ : ℝ} (hδ : 0 < δ) (hγ : 0 < γ) (x : ℝ) :
    |deriv (asymmetricMovingCutoff δ γ) x| ≤ max (3 / (2 * δ)) (3 / (2 * γ)) := by
  rcases le_total x 0 with hx | hx
  · have hm := deriv_asymmetricMovingCutoff_mem_Icc_left (γ := γ) hδ hx
    rw [abs_of_nonneg hm.1]; exact hm.2.trans (le_max_left _ _)
  · have hm := deriv_asymmetricMovingCutoff_mem_Icc_right (δ := δ) hγ hx
    rw [abs_of_nonpos hm.2]; exact (neg_le.2 (by linarith [hm.1])).trans (le_max_right _ _)

/-- Chain-rule derivative of `t ↦ asymmetricMovingCutoff δ γ (x - X t)` along a curve `X`. -/
theorem hasDerivAt_asymmetricMovingCutoff_comp_sub {δ γ x t X' : ℝ} {X : ℝ → ℝ}
    (hX : HasDerivAt X X' t) :
    HasDerivAt (fun s ↦ asymmetricMovingCutoff δ γ (x - X s))
      (-(deriv (asymmetricMovingCutoff δ γ) (x - X t) * X')) t := by
  have h1 := hasDerivAt_asymmetricMovingCutoff δ γ (x - X t)
  rw [← h1.deriv] at h1
  exact hasDerivAt_eq (h1.comp t (hX.const_sub x)) (fun _ ↦ rfl) (by ring)

/-- $C^1$ regularity of `t ↦ asymmetricMovingCutoff δ γ (x - X t)` for a $C^1$ curve `X`. -/
theorem contDiffOn_asymmetricMovingCutoff_comp_sub {δ γ x : ℝ} {X : ℝ → ℝ} {s : Set ℝ}
    (hX : ContDiffOn ℝ 1 X s) :
    ContDiffOn ℝ 1 (fun t ↦ asymmetricMovingCutoff δ γ (x - X t)) s :=
  (contDiff_asymmetricMovingCutoff δ γ).comp_contDiffOn (contDiffOn_const.sub hX)

/-- Splitting a Lebesgue integral over `(c, d)` at an interior point `x₀ ∈ [c, d]`. -/
theorem integral_Ioo_split_at {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h : ℝ → E} {c x₀ d : ℝ} (hc : c ≤ x₀) (hd : x₀ ≤ d) (hh : IntegrableOn h (Ioo c d)) :
    ∫ x in Ioo c d, h x = (∫ x in Ioo c x₀, h x) + ∫ x in Ioo x₀ d, h x := by
  have hae : Ioo c d =ᵐ[volume] Ioo c x₀ ∪ Ioo x₀ d := ae_eq_set.2
    ⟨measure_mono_null (fun x ⟨h1, h2⟩ ↦ by
        simp only [mem_union, mem_Ioo, not_or, not_and_or, not_lt] at h2
        rcases lt_trichotomy x x₀ with hlt | rfl | hgt
        · rcases h2.1 with _ | _ <;> linarith [h1.1]
        · rfl
        · rcases h2.2 with _ | _ <;> linarith [h1.2]) Real.volume_singleton,
      by rw [show (Ioo c x₀ ∪ Ioo x₀ d) \ Ioo c d = ∅ from sdiff_eq_empty.2
        (union_subset (Ioo_subset_Ioo_right hd) (Ioo_subset_Ioo_left hc)), measure_empty]⟩
  rw [setIntegral_congr_set hae, setIntegral_union
    (disjoint_left.2 fun _ h1 h2 ↦ by linarith [h1.2, h2.1]) measurableSet_Ioo
    (hh.mono_set (Ioo_subset_Ioo_right hd)) (hh.mono_set (Ioo_subset_Ioo_left hc))]

/-- Splitting an iterated integral over `[a, b] × (c, d)` along a curve `X(t) ∈ [c, d]`. -/
theorem integral_Icc_Ioo_split_at_curve {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → ℝ → E} {X : ℝ → ℝ} {a b c d : ℝ}
    (hX_meas : AEMeasurable X (volume.restrict (Icc a b)))
    (hg : IntegrableOn (Function.uncurry g) (Icc a b ×ˢ Ioo c d))
    (hX_mem : ∀ t ∈ Icc a b, X t ∈ Icc c d) :
    ∫ t in Icc a b, ∫ x in Ioo c d, g t x =
      (∫ t in Icc a b, ∫ x in Ioo c (X t), g t x) +
        ∫ t in Icc a b, ∫ x in Ioo (X t) d, g t x := by
  let Xm := hX_meas.mk X
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hg
  have hint : ∀ (P : ℝ → ℝ → Prop) (J : ℝ → Set ℝ),
      MeasurableSet {z : ℝ × ℝ | P (Xm z.1) z.2} → (∀ y, MeasurableSet {x | P y x}) →
      (∀ t ∈ Icc a b, Ioo c d ∩ {x | P (X t) x} = J (X t)) →
      Integrable (fun t ↦ ∫ x in J (X t), g t x) (volume.restrict (Icc a b)) :=
    fun P J hSm hJm hJeq ↦ ((hg.indicator hSm).integral_prod_left).congr <| by
      filter_upwards [ae_restrict_mem measurableSet_Icc, hX_meas.ae_eq_mk] with t ht hXt
      have hXt' : X t = Xm t := hXt
      rw [← (show ∫ x in Ioo c d, {x | P (X t) x}.indicator (g t) x = ∫ x in J (X t), g t x
        from by rw [setIntegral_indicator (hJm (X t)), hJeq t ht])]
      exact setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ by
        by_cases hP : P (X t) x
        · have hPm : P (Xm t) x := hXt' ▸ hP
          simp only [Set.indicator_of_mem (show (t, x) ∈ {z | P (Xm z.1) z.2} from hPm),
            Set.indicator_of_mem (show x ∈ {x | P (X t) x} from hP), Function.uncurry]
        · have hPm : ¬P (Xm t) x := hXt' ▸ hP
          simp only [Set.indicator_of_notMem (show (t, x) ∉ {z | P (Xm z.1) z.2} from hPm),
            Set.indicator_of_notMem (show x ∉ {x | P (X t) x} from hP)]
  rw [← integral_add
    (hint (fun y x ↦ x < y) (fun y ↦ Ioo c y)
      (measurableSet_lt measurable_snd (hX_meas.measurable_mk.comp measurable_fst))
      (fun _ ↦ measurableSet_Iio) fun t ht ↦ by
        rw [show {x | x < X t} = Iio (X t) from rfl, Ioo_inter_Iio, min_eq_right (hX_mem t ht).2])
    (hint (fun y x ↦ y < x) (fun y ↦ Ioo y d)
      (measurableSet_lt (hX_meas.measurable_mk.comp measurable_fst) measurable_snd)
      (fun _ ↦ measurableSet_Ioi) fun t ht ↦ by
        rw [show {x | X t < x} = Ioi (X t) from rfl, Ioo_inter_Ioi, max_eq_right (hX_mem t ht).1])]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc, hg.prod_right_ae] with t ht hgt
  exact integral_Ioo_split_at (hX_mem t ht).1 (hX_mem t ht).2 hgt

/-- Moving-curve Fubini lower bound on `[a, b] × (c, d)` along an increasing curve `X' ≥ σ > 0`. -/
theorem moving_curve_fubini_lower_bound {f : ℝ → ℝ → ℝ} {X X' : ℝ → ℝ} {A : Set ℝ}
    {a b c d δ γ σ m : ℝ} (hδ : 0 < δ) (hγ : 0 < γ) (hσ : 0 < σ)
    (hX_meas : AEMeasurable X (volume.restrict (Icc a b)))
    (hX'_meas : AEMeasurable X' (volume.restrict (Icc a b)))
    (hX_mem : ∀ t ∈ Icc a b, c ≤ X t - 3 * δ / 4 ∧ X t ≤ d)
    (hX'_lb : ∀ t ∈ Icc a b, σ ≤ X' t) (hX'_ub : ∃ M, ∀ t ∈ Icc a b, X' t ≤ M)
    (hf_int : IntegrableOn (Function.uncurry f) (Icc a b ×ˢ Ioo c d))
    (hf_nonneg : ∀ t ∈ Icc a b, ∀ x ∈ Ioo c d, 0 ≤ f t x)
    (hA : A ⊆ Icc a b) (hAm : MeasurableSet A)
    (hf_lb : ∀ t ∈ A, ∀ y ∈ Ioo (δ / 4) (3 * δ / 4), m ≤ f t (X t - y)) :
    3 / 4 * σ * m * (volume A).toReal ≤
      ∫ t in Icc a b, X' t *
        ∫ x in Ioo c (X t), f t x * deriv (asymmetricMovingCutoff δ γ) (x - X t) := by
  obtain ⟨M, hM_ub⟩ := hX'_ub
  let M₀ : ℝ := max M 0; let K : ℝ := max (3 / (2 * δ)) (3 / (2 * γ))
  let Xm := hX_meas.mk X; let X'm := hX'_meas.mk X'
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hf_int
  have hK_nn : 0 ≤ K := le_trans (by positivity) (le_max_left _ _)
  have hint_lhs : Integrable (fun t ↦ X' t *
      ∫ x in Ioo c (X t), f t x * deriv (asymmetricMovingCutoff δ γ) (x - X t))
      (volume.restrict (Icc a b)) := by
    let G₁ : ℝ × ℝ → ℝ := {z : ℝ × ℝ | z.2 < Xm z.1}.indicator fun z ↦
      X'm z.1 * (f z.1 z.2 * deriv (asymmetricMovingCutoff δ γ) (z.2 - Xm z.1))
    have hG₁_int : Integrable G₁
        ((volume.restrict (Icc a b)).prod (volume.restrict (Ioo c d))) := by
      refine (hf_int.norm.const_mul (M₀ * K)).mono'
        (((hX'_meas.measurable_mk.comp measurable_fst).aestronglyMeasurable.mul
          (hf_int.aestronglyMeasurable.mul
            (((contDiff_asymmetricMovingCutoff δ γ).continuous_deriv le_rfl).measurable.comp
              (measurable_snd.sub (hX_meas.measurable_mk.comp measurable_fst))
            ).aestronglyMeasurable)).indicator
          (measurableSet_lt measurable_snd (hX_meas.measurable_mk.comp measurable_fst))) ?_
      filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := volume.restrict (Icc a b))
        (ν := volume.restrict (Ioo c d))).ae
          ((ae_restrict_mem measurableSet_Icc).and hX'_meas.ae_eq_mk)] with z ⟨hz, hzX'⟩
      have hzX'' : X' z.1 = X'm z.1 := hzX'; dsimp only [G₁]
      by_cases hzs : z.2 < Xm z.1
      · rw [Set.indicator_of_mem hzs, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, ← hzX'']
        have hX'_abs : |X' z.1| ≤ M₀ := by
          rw [abs_of_nonneg (hσ.le.trans (hX'_lb z.1 hz))]
          exact (hM_ub z.1 hz).trans (le_max_left _ _)
        calc |X' z.1| * (|f z.1 z.2| * |deriv (asymmetricMovingCutoff δ γ) (z.2 - Xm z.1)|)
            ≤ M₀ * (|f z.1 z.2| * K) := mul_le_mul hX'_abs (mul_le_mul_of_nonneg_left
              (abs_deriv_asymmetricMovingCutoff_le hδ hγ _) (abs_nonneg _)) (by positivity)
              (le_max_right M 0)
          _ = M₀ * K * |Function.uncurry f z| := by dsimp [Function.uncurry]; ring
      · rw [Set.indicator_of_notMem hzs, norm_zero]
        exact mul_nonneg (mul_nonneg (le_max_right M 0) hK_nn) (norm_nonneg _)
    refine hG₁_int.integral_prod_left.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc, hX_meas.ae_eq_mk, hX'_meas.ae_eq_mk] with
      t ht hXt hX't
    have hXt' : X t = Xm t := hXt; have hX't' : X' t = X'm t := hX't
    rw [← (show ∫ x in Ioo c d, (Iio (X t)).indicator (fun x ↦
        X' t * (f t x * deriv (asymmetricMovingCutoff δ γ) (x - X t))) x =
        X' t * ∫ x in Ioo c (X t), f t x * deriv (asymmetricMovingCutoff δ γ) (x - X t) from by
          rw [setIntegral_indicator measurableSet_Iio, Ioo_inter_Iio,
            min_eq_right (hX_mem t ht).2, integral_const_mul])]
    exact setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ by
      simp only [G₁, Set.indicator, mem_ofPred_eq, mem_Iio, ← hXt', ← hX't']
  have h_ptwise : ∀ᵐ t ∂volume.restrict (Icc a b),
      (A.indicator (fun _ ↦ 3 / 4 * σ * m) t) ≤
        X' t * ∫ x in Ioo c (X t), f t x * deriv (asymmetricMovingCutoff δ γ) (x - X t) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hf_int.prod_right_ae] with t ht hft
    have hL_sub : Ioo c (X t) ⊆ Ioo c d := Ioo_subset_Ioo_right (hX_mem t ht).2
    have hft_L : IntegrableOn (f t) (Ioo c (X t)) := IntegrableOn.mono_set hft hL_sub
    have hnn_int : 0 ≤ᵐ[volume.restrict (Ioo c (X t))]
        fun x ↦ f t x * deriv (asymmetricMovingCutoff δ γ) (x - X t) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      exact mul_nonneg (hf_nonneg t ht x (hL_sub hx))
        (deriv_asymmetricMovingCutoff_mem_Icc_left (γ := γ) hδ (sub_nonpos.2 hx.2.le)).1
    by_cases htA : t ∈ A
    · rw [Set.indicator_of_mem htA]
      let J := Ioo (X t - 3 * δ / 4) (X t - δ / 4)
      have hJ_sub : J ⊆ Ioo c (X t) := Ioo_subset_Ioo (hX_mem t ht).1 (by linarith)
      have hint_t : IntegrableOn (fun x ↦ f t x * deriv (asymmetricMovingCutoff δ γ) (x - X t))
          (Ioo c (X t)) := by
        refine (hft_L.norm.const_mul K).mono' (hft_L.aestronglyMeasurable.mul
          ((((contDiff_asymmetricMovingCutoff δ γ).continuous_deriv le_rfl).comp
            (continuous_id.sub continuous_const)).continuousOn.aestronglyMeasurable
            measurableSet_Ioo)) ?_
        filter_upwards with x
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm K]
        exact mul_le_mul_of_nonneg_left (abs_deriv_asymmetricMovingCutoff_le hδ hγ _) (abs_nonneg _)
      have h1 := setIntegral_mono_set hint_t hnn_int hJ_sub.eventuallySubset
      have h2 : ∫ x in J, f t x * deriv (asymmetricMovingCutoff δ γ) (x - X t) =
          3 / (2 * δ) * ∫ x in J, f t x := by
        rw [← integral_const_mul]
        exact setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ by
          rw [deriv_asymmetricMovingCutoff_of_mem_left (γ := γ) hδ
            ⟨by linarith [hx.1], by linarith [hx.2]⟩, mul_comm]
      have hJ_int : IntegrableOn (f t) J := IntegrableOn.mono_set hft (hJ_sub.trans hL_sub)
      have hm_le := setIntegral_mono_on
        (integrableOn_const (C := m) (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top))
        hJ_int measurableSet_Ioo fun x hx ↦ by
          simpa only [sub_sub_cancel] using
            hf_lb t htA (X t - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
      have h_const : ∫ _ in J, m = δ / 2 * m := by
        rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioo,
          ENNReal.toReal_ofReal (by linarith)]; ring
      have hJ_nn : 0 ≤ ∫ x in J, f t x := setIntegral_nonneg measurableSet_Ioo
        fun x hx ↦ hf_nonneg t ht x (hL_sub (hJ_sub hx))
      calc 3 / 4 * σ * m = σ * (3 / (2 * δ) * (δ / 2 * m)) := by field_simp [hδ.ne']; ring
        _ ≤ σ * (3 / (2 * δ) * ∫ x in J, f t x) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h_const ▸ hm_le) (by positivity))
              hσ.le
        _ ≤ X' t * (3 / (2 * δ) * ∫ x in J, f t x) :=
            mul_le_mul_of_nonneg_right (hX'_lb t ht) (by positivity)
        _ ≤ X' t * ∫ x in Ioo c (X t), f t x * deriv (asymmetricMovingCutoff δ γ) (x - X t) :=
            mul_le_mul_of_nonneg_left (h2 ▸ h1) (hσ.le.trans (hX'_lb t ht))
    · rw [Set.indicator_of_notMem htA]
      exact mul_nonneg (hσ.le.trans (hX'_lb t ht)) (integral_nonneg_of_ae hnn_int)
  calc 3 / 4 * σ * m * (volume A).toReal
      = ∫ t in Icc a b, A.indicator (fun _ ↦ 3 / 4 * σ * m) t := by
        rw [setIntegral_indicator hAm, inter_eq_right.2 hA, setIntegral_const, smul_eq_mul,
          Measure.real_def, mul_comm]
    _ ≤ ∫ t in Icc a b, X' t *
          ∫ x in Ioo c (X t), f t x * deriv (asymmetricMovingCutoff δ γ) (x - X t) :=
        integral_mono_ae
          ((integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)).indicator
            hAm) hint_lhs h_ptwise

/-- Moving-curve Fubini upper bound on `[a, b] × (c, d)` over the right half `(X(t), d)`. -/
theorem moving_curve_fubini_upper_bound {f : ℝ → ℝ → ℝ} {X X' : ℝ → ℝ}
    {a b c d δ γ M : ℝ} (hγ : 0 < γ) (hM : 0 ≤ M)
    (hX_mem : ∀ t ∈ Icc a b, X t ∈ Icc c d) (hX'_ub : ∀ t ∈ Icc a b, |X' t| ≤ M)
    (hf_int : IntegrableOn (Function.uncurry f) (Icc a b ×ˢ Ioo c d)) :
    |∫ t in Icc a b, X' t *
        ∫ x in Ioo (X t) d, f t x * deriv (asymmetricMovingCutoff δ γ) (x - X t)| ≤
      3 * M / (2 * γ) * ∫ z in Icc a b ×ˢ Ioo c d, |f z.1 z.2| := by
  have hf_abs_on : IntegrableOn (fun z : ℝ × ℝ ↦ |f z.1 z.2|) (Icc a b ×ˢ Ioo c d) := hf_int.norm
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hf_int
  have h_ptwise : ∀ᵐ t ∂volume.restrict (Icc a b),
      ‖X' t * ∫ x in Ioo (X t) d, f t x * deriv (asymmetricMovingCutoff δ γ) (x - X t)‖ ≤
        3 * M / (2 * γ) * ∫ x in Ioo c d, |f t x| := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hf_int.prod_right_ae] with t ht hft
    have hR_sub : Ioo (X t) d ⊆ Ioo c d := Ioo_subset_Ioo_left (hX_mem t ht).1
    have h1 : ‖∫ x in Ioo (X t) d, f t x * deriv (asymmetricMovingCutoff δ γ) (x - X t)‖ ≤
        ∫ x in Ioo (X t) d, 3 / (2 * γ) * |f t x| := by
      refine norm_integral_le_of_norm_le
        ((IntegrableOn.mono_set hft hR_sub).norm.const_mul (3 / (2 * γ))) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      have hd_mem := deriv_asymmetricMovingCutoff_mem_Icc_right (δ := δ) hγ (sub_nonneg.2 hx.1.le)
      rw [Real.norm_eq_abs, abs_mul]
      have hd_abs : |deriv (asymmetricMovingCutoff δ γ) (x - X t)| ≤ 3 / (2 * γ) := by
        rw [abs_of_nonpos hd_mem.2]; linarith [hd_mem.1]
      simpa [mul_comm] using mul_le_mul_of_nonneg_left hd_abs (abs_nonneg (f t x))
    have hnorm : ‖∫ x in Ioo (X t) d, f t x * deriv (asymmetricMovingCutoff δ γ) (x - X t)‖ ≤
        3 / (2 * γ) * ∫ x in Ioo c d, |f t x| := h1.trans <| by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (setIntegral_mono_set hft.norm
        (Eventually.of_forall fun _ ↦ abs_nonneg _) hR_sub.eventuallySubset) (by positivity)
    rw [Real.norm_eq_abs, abs_mul]
    calc |X' t| * |∫ x in Ioo (X t) d, f t x * deriv (asymmetricMovingCutoff δ γ) (x - X t)|
        ≤ M * (3 / (2 * γ) * ∫ x in Ioo c d, |f t x|) :=
          mul_le_mul (hX'_ub t ht) hnorm (abs_nonneg _) hM
      _ = 3 * M / (2 * γ) * ∫ x in Ioo c d, |f t x| := by ring
  calc |∫ t in Icc a b, X' t *
          ∫ x in Ioo (X t) d, f t x * deriv (asymmetricMovingCutoff δ γ) (x - X t)|
      ≤ ∫ t in Icc a b, 3 * M / (2 * γ) * ∫ x in Ioo c d, |f t x| :=
        norm_integral_le_of_norm_le (hf_int.norm.integral_prod_left.const_mul (3 * M / (2 * γ)))
          h_ptwise
    _ = 3 * M / (2 * γ) * ∫ z in Icc a b ×ˢ Ioo c d, |f z.1 z.2| := by
        rw [integral_const_mul, Measure.volume_eq_prod,
          ← setIntegral_prod (fun z : ℝ × ℝ ↦ |f z.1 z.2|)
            (by rwa [Measure.volume_eq_prod] at hf_abs_on)]

end CutoffFubini

end MeasureTheory
