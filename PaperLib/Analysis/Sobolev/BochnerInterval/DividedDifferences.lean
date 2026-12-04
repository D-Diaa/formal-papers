module

public import PaperLib.Analysis.Sobolev.BochnerInterval.Basic

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Bochner--Sobolev Divided Differences and Steklov Bounds

Iterated backward grid divided differences `BochnerSobolev.bochnerGridBackwardDiff`, continuous-time
Steklov moving-average identities and $L^2$ contraction bounds, and sharp constant-`1` $L^2$ bounds
for $k$-th grid backward differences on bounded intervals and on $T$-periodic grids (without any
$k \le M$ restriction).

## Main declarations

* `BochnerSobolev.bochnerGridBackwardDiff`, `BochnerSobolev.bochnerGridBackwardDiff_zero`,
  `BochnerSobolev.bochnerGridBackwardDiff_succ`, `BochnerSobolev.compCLM_bochnerGridBackwardDiff`:
  iterated backward grid divided differences of step `τ`.
* `BochnerSobolev.IsBochnerHm.norm_bochnerGridBackwardDiff_le`,
  `BochnerSobolev.IsBochnerHm.norm_bochnerGridBackwardDiff_le_sqrt_mul`,
  `BochnerSobolev.IsBochnerHm.sqrt_sum_sq_bochnerGridBackwardDiff_le`: sharp window and full-grid
  constant-`1` $L^2$ bounds on `[a, b]`.
* `BochnerSobolev.IsPeriodicBochnerHm.sqrt_sum_sq_bochnerGridBackwardDiff_le`: sharp constant-`1`
  full $T$-periodic grid $L^2$ bound without any `k ≤ M` restriction.
-/

public section

noncomputable section

open Filter MeasureTheory Set TauCeti TopologicalSpace intervalIntegral
open scoped ContDiff ENNReal Interval Topology

namespace BochnerSobolev

section DividedDifferences

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Iterated backward grid divided differences of step `τ`:
`bochnerGridBackwardDiff τ 0 f = f` and
`bochnerGridBackwardDiff τ (k + 1) f n =`
`τ⁻¹ • (bochnerGridBackwardDiff τ k f n - bochnerGridBackwardDiff τ k f (n - 1))`. -/
def bochnerGridBackwardDiff (τ : ℝ) : ℕ → (ℤ → X) → ℤ → X
  | 0, f => f
  | k + 1, f =>
      fun n ↦ τ⁻¹ • (bochnerGridBackwardDiff τ k f n - bochnerGridBackwardDiff τ k f (n - 1))

/-- Definitional unfolding of `bochnerGridBackwardDiff` at `0`. -/
@[simp, grind =]
theorem bochnerGridBackwardDiff_zero (τ : ℝ) (f : ℤ → X) :
    bochnerGridBackwardDiff τ 0 f = f := by
  rfl

/-- Definitional unfolding of `bochnerGridBackwardDiff` at `k + 1`. -/
@[simp, grind =]
theorem bochnerGridBackwardDiff_succ (τ : ℝ) (k : ℕ) (f : ℤ → X) (n : ℤ) :
    bochnerGridBackwardDiff τ (k + 1) f n =
      τ⁻¹ • (bochnerGridBackwardDiff τ k f n - bochnerGridBackwardDiff τ k f (n - 1)) := by
  rfl

/-- Commutation of `bochnerGridBackwardDiff` with a continuous linear map `L : X →L[ℝ] Y`. -/
theorem compCLM_bochnerGridBackwardDiff {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (L : X →L[ℝ] Y) (τ : ℝ) (k : ℕ) (f : ℤ → X) (n : ℤ) :
    L (bochnerGridBackwardDiff τ k f n) =
      bochnerGridBackwardDiff τ k (fun j ↦ L (f j)) n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp [map_smul, map_sub, ih]

private def timeBackwardDiff (τ : ℝ) : ℕ → (ℝ → X) → ℝ → X
  | 0, w => w
  | k + 1, w => fun t ↦ τ⁻¹ • (timeBackwardDiff τ k w t - timeBackwardDiff τ k w (t - τ))

private lemma bochnerGridBackwardDiff_eq_timeBackwardDiff (τ a : ℝ) (k : ℕ) (w : ℝ → X) (n : ℤ) :
    bochnerGridBackwardDiff τ k (fun j : ℤ ↦ w (a + (j : ℝ) * τ)) n =
      timeBackwardDiff τ k w (a + (n : ℝ) * τ) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    simp only [bochnerGridBackwardDiff_succ, timeBackwardDiff]
    rw [ih n, ih (n - 1)]
    have hshift : a + ((n - 1 : ℤ) : ℝ) * τ = a + (n : ℝ) * τ - τ := by push_cast; ring
    rw [hshift]

private def steklovAvg (τ : ℝ) (h : ℝ → X) (t : ℝ) : X :=
  τ⁻¹ • ∫ s in (t - τ)..t, h s

private lemma steklovAvg_congr_ae {τ p q : ℝ} (hτ : 0 < τ) {h₁ h₂ : ℝ → X}
    (hae : h₁ =ᵐ[volume.restrict (Ioo p q)] h₂) {t : ℝ} (ht : t ∈ Icc (p + τ) q) :
    steklovAvg τ h₁ t = steklovAvg τ h₂ t := by
  simp only [steklovAvg]
  congr 1
  rw [intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_of_le (by linarith),
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  exact integral_congr_ae (ae_restrict_of_ae_restrict_of_subset
    (Ioo_subset_Ioo (by linarith [ht.1]) ht.2) hae)

private lemma steklovAvg_iter_congr_ae {τ : ℝ} (hτ : 0 < τ) :
    ∀ j : ℕ, ∀ {p q : ℝ} {g₁ g₂ : ℝ → X},
      g₁ =ᵐ[volume.restrict (Ioo p q)] g₂ →
      EqOn ((steklovAvg τ)^[j + 1] g₁) ((steklovAvg τ)^[j + 1] g₂)
        (Icc (p + ((j + 1 : ℕ) : ℝ) * τ) q)
  | 0, _, _, _, _, hae, _, ht =>
      steklovAvg_congr_ae hτ hae ⟨by simpa using ht.1, ht.2⟩
  | j + 1, p, q, g₁, g₂, hae, t, ht => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have ih := steklovAvg_iter_congr_ae hτ j (p := p) (q := q) hae
    have hae' : (steklovAvg τ)^[j + 1] g₁ =ᵐ[volume.restrict (Ioo (p + ((j + 1 : ℕ) : ℝ) * τ) q)]
        (steklovAvg τ)^[j + 1] g₂ :=
      ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ ih (Ioo_subset_Icc_self hs)
    have ht' : t ∈ Icc (p + ((j + 1 : ℕ) : ℝ) * τ + τ) q :=
      ⟨by push_cast at ht ⊢; linarith [ht.1], ht.2⟩
    simpa [Function.iterate_succ_apply'] using steklovAvg_congr_ae hτ hae' ht'

private lemma steklovAvg_iter_congr_eqOn {τ : ℝ} (hτ : 0 < τ) :
    ∀ j : ℕ, ∀ {p q : ℝ} {g₁ g₂ : ℝ → X},
      EqOn g₁ g₂ (Icc p q) →
      EqOn ((steklovAvg τ)^[j] g₁) ((steklovAvg τ)^[j] g₂) (Icc (p + (j : ℝ) * τ) q)
  | 0, _, _, _, _, hEq, _, ht => by
    simp only [Nat.cast_zero, zero_mul, add_zero] at ht
    exact hEq ht
  | j + 1, p, q, g₁, g₂, hEq, t, ht =>
    steklovAvg_iter_congr_ae hτ j
      (ae_restrict_of_forall_mem measurableSet_Ioo fun _ hs ↦ hEq (Ioo_subset_Icc_self hs)) ht

private lemma continuousOn_steklovAvg {τ p q : ℝ} (hτ : 0 < τ) (hpq : p + τ ≤ q)
    {h : ℝ → X} (hmem : MemLp h 2 (volume.restrict (Ioo p q))) :
    ContinuousOn (steklovAvg τ h) (Icc (p + τ) q) := by
  have : Fact (volume (Ioo p q) < ⊤) := ⟨measure_Ioo_lt_top⟩
  have hint : IntervalIntegrable h volume p q :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith)).2 (hmem.integrable one_le_two)
  have hprim : ContinuousOn (fun x ↦ ∫ s in p..x, h s) (Icc p q) := by
    simpa [uIcc_of_le (by linarith : p ≤ q)] using
      continuousOn_primitive_interval' hint left_mem_uIcc
  have hdiff : ContinuousOn (fun t ↦ τ⁻¹ • ((∫ s in p..t, h s) - ∫ s in p..(t - τ), h s))
      (Icc (p + τ) q) := by
    have hsub : ContinuousOn (fun t : ℝ ↦ t - τ) (Icc (p + τ) q) :=
      (continuous_id.sub continuous_const).continuousOn
    exact ((hprim.mono (Icc_subset_Icc (by linarith) le_rfl)).sub
      (hprim.comp hsub fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩)).const_smul τ⁻¹
  refine hdiff.congr fun t ht ↦ ?_
  simp only [steklovAvg]
  congr 1
  have hp_mem : p ∈ uIcc p q := left_mem_uIcc
  have ht_mem : t ∈ uIcc p q := by rw [uIcc_of_le (by linarith)]; exact ⟨by linarith [ht.1], ht.2⟩
  have hts_mem : t - τ ∈ uIcc p q := by
    rw [uIcc_of_le (by linarith)]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  exact (integral_interval_sub_left (hint.mono_set (uIcc_subset_uIcc hp_mem ht_mem))
    (hint.mono_set (uIcc_subset_uIcc hp_mem hts_mem))).symm

private lemma timeBackwardDiff_one_steklovAvg {τ p q : ℝ} (hτ : 0 < τ)
    {g : ℝ → X} (hg : ContinuousOn g (Icc p q)) {t : ℝ}
    (ht : t ∈ Icc (p + 2 * τ) q) :
    timeBackwardDiff τ 1 (steklovAvg τ g) t = steklovAvg τ (timeBackwardDiff τ 1 g) t := by
  simp only [timeBackwardDiff, steklovAvg]
  have hint1 : IntervalIntegrable g volume (t - τ) t :=
    (hg.mono (Icc_subset_Icc (by linarith [ht.1]) ht.2)).intervalIntegrable_of_Icc (by linarith)
  have hint2 : IntervalIntegrable (fun s ↦ g (s - τ)) volume (t - τ) t := by
    have hsub : ContinuousOn (fun s : ℝ ↦ s - τ) (Icc (t - τ) t) :=
      (continuous_id.sub continuous_const).continuousOn
    exact (hg.comp hsub fun s hs ↦
      ⟨by linarith [hs.1, ht.1], by linarith [hs.2, ht.2]⟩).intervalIntegrable_of_Icc (by linarith)
  have hshift : ∫ s in (t - τ - τ)..(t - τ), g s = ∫ s in (t - τ)..t, g (s - τ) :=
    (intervalIntegral.integral_comp_sub_right g τ).symm
  rw [hshift, ← smul_sub, ← intervalIntegral.integral_sub hint1 hint2,
    ← intervalIntegral.integral_smul]

private lemma timeBackwardDiff_one_steklovAvg_iter {τ : ℝ} (hτ : 0 < τ) :
    ∀ j : ℕ, ∀ {p q : ℝ} {g : ℝ → X},
      p + ((j : ℝ) + 1) * τ ≤ q →
      ContinuousOn g (Icc p q) →
      EqOn (timeBackwardDiff τ 1 ((steklovAvg τ)^[j] g))
        ((steklovAvg τ)^[j] (timeBackwardDiff τ 1 g)) (Icc (p + ((j : ℝ) + 1) * τ) q)
  | 0, _, _, _, _, _, _, _ => rfl
  | j + 1, p, q, g, hpq, hg, t, ht => by
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    have hpq' : p + τ ≤ q := by push_cast at hpq; nlinarith [Nat.cast_nonneg (α := ℝ) j]
    have hg1 : ContinuousOn (steklovAvg τ g) (Icc (p + τ) q) :=
      continuousOn_steklovAvg hτ hpq' (memLp_two_Ioo_of_continuousOn_Icc hg)
    have ht' : t ∈ Icc ((p + τ) + ((j : ℝ) + 1) * τ) q := by
      push_cast at ht; exact ⟨by linarith [ht.1], ht.2⟩
    rw [timeBackwardDiff_one_steklovAvg_iter hτ j (by push_cast at hpq ⊢; linarith) hg1 ht']
    exact steklovAvg_iter_congr_eqOn hτ j (p := p + 2 * τ) (q := q)
      (fun _ hs ↦ timeBackwardDiff_one_steklovAvg hτ hg hs)
      ⟨by push_cast at ht ⊢; linarith [ht.1], ht.2⟩

private lemma timeBackwardDiff_eq_steklovAvg_iter {τ p q : ℝ} (hτ : 0 < τ) {k : ℕ}
    (hpq : p + (k : ℝ) * τ ≤ q) {u : ℝ → X} (hu : IsBochnerHm k p q u) (hp_lt_q : p < q) :
    ∀ j ≤ k, EqOn (timeBackwardDiff τ j u)
      ((steklovAvg τ)^[j] (bochnerTimeDeriv j p q u)) (Icc (p + (j : ℝ) * τ) q) := by
  intro j
  induction j with
  | zero => intro _ t _; simp [timeBackwardDiff]
  | succ j ih =>
    intro hj1 t ht
    have : CompleteSpace X :=
      (hu.hasWeakLineDerivOn_bochnerTimeDeriv hp_lt_q (k := 0) (by omega)).completeSpace
    have ihj := ih (by omega)
    have ht1 : t ∈ Icc (p + (j : ℝ) * τ) q := ⟨by push_cast at ht; linarith [ht.1], ht.2⟩
    have ht2 : t - τ ∈ Icc (p + (j : ℝ) * τ) q :=
      ⟨by push_cast at ht; linarith [ht.1], by linarith [ht.2]⟩
    change τ⁻¹ • (timeBackwardDiff τ j u t - timeBackwardDiff τ j u (t - τ)) = _
    rw [ihj ht1, ihj ht2]
    change timeBackwardDiff τ 1 ((steklovAvg τ)^[j] (bochnerTimeDeriv j p q u)) t = _
    have hj_lt : j < k := Nat.lt_of_succ_le hj1
    have hpq_j : p + ((j : ℝ) + 1) * τ ≤ q := by
      have h1 : (j : ℝ) + 1 ≤ k := by exact_mod_cast hj1
      nlinarith
    have ht' : t ∈ Icc (p + ((j : ℝ) + 1) * τ) q := by push_cast at ht; exact ht
    have hcomm := timeBackwardDiff_one_steklovAvg_iter hτ j hpq_j
      (hu.continuousOn_bochnerTimeDeriv hp_lt_q hj_lt) ht'
    rw [hcomm, Function.iterate_succ_apply]
    refine steklovAvg_iter_congr_eqOn hτ j (p := p + τ) (q := q) (fun s hs ↦ ?_)
      ⟨by push_cast at ht; linarith [ht.1], ht.2⟩
    simp only [timeBackwardDiff, steklovAvg]
    rw [hu.bochnerTimeDeriv_sub_eq_intervalIntegral hp_lt_q hj_lt
      ⟨by linarith [hs.1], by linarith [hs.2]⟩ ⟨by linarith [hs.1], hs.2⟩]

omit [NormedSpace ℝ X] in
/-- Cauchy--Schwarz inequality for scalar integrals over `(p, q)`. -/
lemma sq_setIntegral_mul_le {p q : ℝ} {w g : ℝ → ℝ}
    (hw_cont : ContinuousOn w (Icc p q)) (hg : IntegrableOn g (Ioo p q) volume)
    (hg2 : IntegrableOn (fun t ↦ g t ^ 2) (Ioo p q) volume)
    (hw_pos : 0 < ∫ t in Ioo p q, w t ^ 2) :
    (∫ t in Ioo p q, w t * g t) ^ 2 ≤
      (∫ t in Ioo p q, w t ^ 2) * ∫ t in Ioo p q, g t ^ 2 := by
  set W : ℝ := ∫ t in Ioo p q, w t ^ 2
  set G : ℝ := ∫ t in Ioo p q, g t ^ 2
  set P : ℝ := ∫ t in Ioo p q, w t * g t
  set lam : ℝ := P / W
  have hw2 : IntegrableOn (fun t ↦ w t ^ 2) (Ioo p q) volume :=
    ((hw_cont.pow 2).integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hwg : IntegrableOn (fun t ↦ w t * g t) (Ioo p q) volume := by
    have hwg_Icc : IntegrableOn (fun t ↦ g t * w t) (Icc p q) volume :=
      ((integrableOn_Icc_iff_integrableOn_Ioo).2 hg).mul_continuousOn hw_cont isCompact_Icc
    simpa [mul_comm] using hwg_Icc.mono_set Ioo_subset_Icc_self
  have hnonneg : 0 ≤ ∫ t in Ioo p q, (g t - lam * w t) ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
  have hlin : (fun t ↦ (g t - lam * w t) ^ 2) =
      fun t ↦ (g t ^ 2 - (2 * lam) * (w t * g t)) + lam ^ 2 * w t ^ 2 := by funext t; ring
  have hsub : IntegrableOn (fun t ↦ g t ^ 2 - (2 * lam) * (w t * g t)) (Ioo p q) volume :=
    hg2.sub (hwg.const_mul (2 * lam))
  rw [hlin, integral_add hsub (hw2.const_mul (lam ^ 2)),
    integral_sub hg2 (hwg.const_mul (2 * lam)), MeasureTheory.integral_const_mul,
    MeasureTheory.integral_const_mul] at hnonneg
  have hquad : 0 ≤ W * (G - 2 * lam * P + lam ^ 2 * W) := mul_nonneg hw_pos.le hnonneg
  have hident : W * (G - 2 * lam * P + lam ^ 2 * W) = W * G - P ^ 2 := by
    dsimp only [lam]; field_simp [hw_pos.ne']; ring
  linarith

private lemma norm_sq_steklovAvg_le {τ p q : ℝ} (hτ : 0 < τ) {h : ℝ → X}
    (hmem : MemLp h 2 (volume.restrict (Ioo p q))) {t : ℝ} (ht : t ∈ Icc (p + τ) q) :
    ‖steklovAvg τ h t‖ ^ 2 ≤ τ⁻¹ * ∫ s in Ioo (t - τ) t, ‖h s‖ ^ 2 := by
  have : Fact (volume (Ioo (t - τ) t) < ⊤) := ⟨measure_Ioo_lt_top⟩
  have hsub : Ioo (t - τ) t ⊆ Ioo p q := Ioo_subset_Ioo (by linarith [ht.1]) ht.2
  have hmem_sub : MemLp h 2 (volume.restrict (Ioo (t - τ) t)) :=
    hmem.mono_measure (Measure.restrict_mono hsub le_rfl)
  have hint_norm : IntegrableOn (fun s ↦ ‖h s‖) (Ioo (t - τ) t) volume :=
    (hmem_sub.integrable one_le_two).norm
  have hint_sq : IntegrableOn (fun s ↦ ‖h s‖ ^ 2) (Ioo (t - τ) t) volume :=
    (memLp_two_iff_integrable_sq_norm hmem_sub.aestronglyMeasurable).1 hmem_sub
  have hw_eq : ∫ _ in Ioo (t - τ) t, (1 : ℝ) ^ 2 = τ := by
    simpa [Real.volume_Ioo] using ENNReal.toReal_ofReal hτ.le
  have hcs := sq_setIntegral_mul_le (p := t - τ) (q := t) (w := fun _ ↦ 1) (g := fun s ↦ ‖h s‖)
    continuousOn_const hint_norm hint_sq (by rw [hw_eq]; exact hτ)
  simp only [one_pow, one_mul] at hcs
  have hw_eq1 : ∫ _ in Ioo (t - τ) t, (1 : ℝ) = τ := by simpa using hw_eq
  rw [hw_eq1] at hcs
  have hnorm_le : ‖steklovAvg τ h t‖ ≤ τ⁻¹ * ∫ s in Ioo (t - τ) t, ‖h s‖ := by
    rw [steklovAvg, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hτ),
      intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo]
    exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (inv_nonneg.2 hτ.le)
  have hsq_le : ‖steklovAvg τ h t‖ ^ 2 ≤ (τ⁻¹ * ∫ s in Ioo (t - τ) t, ‖h s‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
  calc
    ‖steklovAvg τ h t‖ ^ 2 ≤ τ⁻¹ ^ 2 * (∫ s in Ioo (t - τ) t, ‖h s‖) ^ 2 := by
      rwa [mul_pow] at hsq_le
    _ ≤ τ⁻¹ ^ 2 * (τ * ∫ s in Ioo (t - τ) t, ‖h s‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
    _ = τ⁻¹ * ∫ s in Ioo (t - τ) t, ‖h s‖ ^ 2 := by field_simp [hτ.ne']

private lemma setIntegral_norm_sq_steklovAvg_le_diff {τ c d : ℝ} (hτ : 0 < τ)
    (hcd : c ≤ d) {f : ℝ → X} (hmem : MemLp f 2 (volume.restrict (Ioo (c - τ) d))) :
    let G : ℝ → ℝ := fun x ↦ ∫ s in (c - τ)..x, ‖f s‖ ^ 2
    ∫ t in Ioo c d, ‖steklovAvg τ f t‖ ^ 2 ≤
      τ⁻¹ * ((∫ t in (d - τ)..d, G t) - ∫ t in (c - τ)..c, G t) := by
  intro G
  have hg_int : IntegrableOn (fun s ↦ ‖f s‖ ^ 2) (Ioo (c - τ) d) volume :=
    (memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).1 hmem
  have hg_ivl : IntervalIntegrable (fun s ↦ ‖f s‖ ^ 2) volume (c - τ) d :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith)).2 hg_int
  have hG_cont : ContinuousOn G (Icc (c - τ) d) := by
    simpa [G, uIcc_of_le (by linarith : c - τ ≤ d)] using
      continuousOn_primitive_interval' hg_ivl left_mem_uIcc
  have hS_cont : ContinuousOn (steklovAvg τ f) (Icc c d) := by
    have hs := continuousOn_steklovAvg hτ (p := c - τ) (q := d) (by linarith) hmem
    rwa [sub_add_cancel] at hs
  have hS_int : IntegrableOn (fun t ↦ ‖steklovAvg τ f t‖ ^ 2) (Ioo c d) volume :=
    ((hS_cont.norm.pow 2).integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hdiff_cont : ContinuousOn (fun t ↦ τ⁻¹ * (G t - G (t - τ))) (Icc c d) := by
    have hsub : ContinuousOn (fun t : ℝ ↦ t - τ) (Icc c d) :=
      (continuous_id.sub continuous_const).continuousOn
    exact ((hG_cont.mono (Icc_subset_Icc (by linarith) le_rfl)).sub
      (hG_cont.comp hsub fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩)).const_smul τ⁻¹
  have hpt : ∀ t ∈ Ioo c d, ‖steklovAvg τ f t‖ ^ 2 ≤ τ⁻¹ * (G t - G (t - τ)) := fun t ht ↦ by
    have h1 := norm_sq_steklovAvg_le hτ hmem (t := t)
      (by rw [sub_add_cancel]; exact ⟨ht.1.le, ht.2.le⟩)
    have hc_mem : c - τ ∈ uIcc (c - τ) d := left_mem_uIcc
    have ht_mem : t ∈ uIcc (c - τ) d := by
      rw [uIcc_of_le (by linarith)]; exact ⟨by linarith [ht.1], ht.2.le⟩
    have hts_mem : t - τ ∈ uIcc (c - τ) d := by
      rw [uIcc_of_le (by linarith)]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hGsub : ∫ s in Ioo (t - τ) t, ‖f s‖ ^ 2 = G t - G (t - τ) := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith)]
      exact (integral_interval_sub_left (hg_ivl.mono_set (uIcc_subset_uIcc hc_mem ht_mem))
        (hg_ivl.mono_set (uIcc_subset_uIcc hc_mem hts_mem))).symm
    rwa [hGsub] at h1
  have hmono := setIntegral_mono_on hS_int
    ((hdiff_cont.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self)
    measurableSet_Ioo hpt
  have hG_ivl : ∀ x₁ ∈ Icc (c - τ) d, ∀ x₂ ∈ Icc (c - τ) d, IntervalIntegrable G volume x₁ x₂ :=
    fun x₁ hx₁ x₂ hx₂ ↦ (hG_cont.mono (uIcc_subset_Icc hx₁ hx₂)).intervalIntegrable
  have h1m : c - τ ∈ Icc (c - τ) d := ⟨le_rfl, by linarith⟩
  have h2m : c ∈ Icc (c - τ) d := ⟨by linarith, by linarith⟩
  have h4m : d ∈ Icc (c - τ) d := ⟨by linarith, le_rfl⟩
  have hGshift : IntervalIntegrable (fun t ↦ G (t - τ)) volume c d := by
    have hcont_shift : ContinuousOn (fun t ↦ G (t - τ)) (Icc c d) :=
      hG_cont.comp (continuousOn_id.sub continuousOn_const) fun t ht ↦
        ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact hcont_shift.intervalIntegrable_of_Icc hcd
  have hcalc : ∫ t in Ioo c d, τ⁻¹ * (G t - G (t - τ)) =
      τ⁻¹ * ((∫ t in (d - τ)..d, G t) - ∫ t in (c - τ)..c, G t) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hcd,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (hG_ivl c h2m d h4m) hGshift,
      intervalIntegral.integral_comp_sub_right G τ]
    congr 1
    have hadj1 := integral_add_adjacent_intervals (hG_ivl (c - τ) h1m c h2m) (hG_ivl c h2m d h4m)
    have hI_cd := hG_ivl (c - τ) h1m (d - τ) ⟨by linarith, by linarith⟩
    have hI_dd := hG_ivl (d - τ) ⟨by linarith, by linarith⟩ d h4m
    have hadj2 := integral_add_adjacent_intervals hI_cd hI_dd
    linarith
  exact hcalc ▸ hmono

private lemma setIntegral_norm_sq_steklovAvg_le {τ c d : ℝ} (hτ : 0 < τ)
    (hcd : c + τ ≤ d) {h : ℝ → X} (hmem : MemLp h 2 (volume.restrict (Ioo c d))) :
    ∫ t in Ioo (c + τ) d, ‖steklovAvg τ h t‖ ^ 2 ≤ ∫ s in Ioo c d, ‖h s‖ ^ 2 := by
  have hmem' : MemLp h 2 (volume.restrict (Ioo ((c + τ) - τ) d)) := by simpa using hmem
  have hdiff := setIntegral_norm_sq_steklovAvg_le_diff hτ (c := c + τ) (d := d) hcd hmem'
  simp only [add_sub_cancel_right] at hdiff
  have hg_int : IntegrableOn (fun s ↦ ‖h s‖ ^ 2) (Ioo c d) volume :=
    (memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).1 hmem
  have hg_ivl : IntervalIntegrable (fun s ↦ ‖h s‖ ^ 2) volume c d :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith)).2 hg_int
  set G : ℝ → ℝ := fun x ↦ ∫ s in c..x, ‖h s‖ ^ 2
  have hG_cont : ContinuousOn G (Icc c d) := by
    simpa [G, uIcc_of_le (by linarith : c ≤ d)] using
      continuousOn_primitive_interval' hg_ivl left_mem_uIcc
  have hG_nonneg : 0 ≤ ∫ t in c..(c + τ), G t :=
    intervalIntegral.integral_nonneg (by linarith : c ≤ c + τ) fun t ht ↦
      intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ sq_nonneg _
  have hG_upper : ∫ t in (d - τ)..d, G t ≤ τ * G d := by
    have hle : ∀ t ∈ Icc (d - τ) d, G t ≤ G d := fun t ht ↦ by
      have ht_cd : t ∈ uIcc c d := by
        rw [uIcc_of_le (by linarith)]; exact ⟨by linarith [ht.1], ht.2⟩
      have hadj := integral_add_adjacent_intervals
        (hg_ivl.mono_set (uIcc_subset_uIcc left_mem_uIcc ht_cd))
        (hg_ivl.mono_set (uIcc_subset_uIcc ht_cd right_mem_uIcc))
      have hrem : 0 ≤ ∫ s in t..d, ‖h s‖ ^ 2 :=
        intervalIntegral.integral_nonneg ht.2 fun _ _ ↦ sq_nonneg _
      linarith
    have hG_ivl_sub : IntervalIntegrable G volume (d - τ) d :=
      (hG_cont.mono (by
        rw [uIcc_of_le (by linarith : d - τ ≤ d)]
        exact Icc_subset_Icc (by linarith) le_rfl)).intervalIntegrable
    calc
      ∫ t in (d - τ)..d, G t ≤ ∫ _ in (d - τ)..d, G d :=
        intervalIntegral.integral_mono_on (by linarith) hG_ivl_sub intervalIntegrable_const hle
      _ = τ * G d := by simp [intervalIntegral.integral_const, smul_eq_mul]
  have hGd : G d = ∫ s in Ioo c d, ‖h s‖ ^ 2 := by
    simp only [G, intervalIntegral.integral_of_le (by linarith : c ≤ d),
      integral_Ioc_eq_integral_Ioo]
  calc
    ∫ t in Ioo (c + τ) d, ‖steklovAvg τ h t‖ ^ 2
        ≤ τ⁻¹ * ((∫ t in (d - τ)..d, G t) - ∫ t in c..(c + τ), G t) := hdiff
    _ ≤ τ⁻¹ * (τ * G d - 0) :=
      mul_le_mul_of_nonneg_left (sub_le_sub hG_upper hG_nonneg) (inv_nonneg.2 hτ.le)
    _ = ∫ s in Ioo c d, ‖h s‖ ^ 2 := by
      rw [sub_zero, ← mul_assoc, inv_mul_cancel₀ hτ.ne', one_mul, hGd]

private lemma setIntegral_norm_sq_steklovAvg_iter_le {τ : ℝ} (hτ : 0 < τ) :
    ∀ m : ℕ, ∀ {c d : ℝ} {h : ℝ → X},
      c + (m : ℝ) * τ ≤ d →
      MemLp h 2 (volume.restrict (Ioo c d)) →
      MemLp ((steklovAvg τ)^[m] h) 2 (volume.restrict (Ioo (c + (m : ℝ) * τ) d)) ∧
        ∫ t in Ioo (c + (m : ℝ) * τ) d, ‖(steklovAvg τ)^[m] h t‖ ^ 2 ≤
          ∫ s in Ioo c d, ‖h s‖ ^ 2
  | 0, _, _, _, _, hmem => ⟨by simpa using hmem, by simp⟩
  | m + 1, c, d, h, hcd, hmem => by
    rw [Function.iterate_succ_apply']
    obtain ⟨hmem_m, hint_m⟩ := setIntegral_norm_sq_steklovAvg_iter_le hτ m
      (c := c) (d := d) (by push_cast at hcd; linarith) hmem
    have hcd_m : (c + (m : ℝ) * τ) + τ ≤ d := by push_cast at hcd; linarith
    have heq : (c + (m : ℝ) * τ) + τ = c + ((m + 1 : ℕ) : ℝ) * τ := by push_cast; ring
    have hcont : ContinuousOn (steklovAvg τ ((steklovAvg τ)^[m] h))
        (Icc (c + ((m + 1 : ℕ) : ℝ) * τ) d) := by
      have hc := continuousOn_steklovAvg hτ hcd_m hmem_m
      rwa [heq] at hc
    refine ⟨memLp_two_Ioo_of_continuousOn_Icc hcont, ?_⟩
    have hstep := setIntegral_norm_sq_steklovAvg_le hτ hcd_m hmem_m
    rw [heq] at hstep
    exact hstep.trans hint_m

private lemma periodic_steklovAvg_iter_bound {T τ : ℝ} (hT : 0 < T)
    (hτ : 0 < τ) :
    ∀ m : ℕ, ∀ {h : ℝ → X},
      Function.Periodic h T →
      MemLp h 2 (volume.restrict (Ioo 0 T)) →
      Function.Periodic ((steklovAvg τ)^[m] h) T ∧
        MemLp ((steklovAvg τ)^[m] h) 2 (volume.restrict (Ioo 0 T)) ∧
        ∫ t in Ioo 0 T, ‖(steklovAvg τ)^[m] h t‖ ^ 2 ≤ ∫ s in Ioo 0 T, ‖h s‖ ^ 2
  | 0, _, hper, hmem => ⟨hper, hmem, le_rfl⟩
  | m + 1, h, hper, hmem => by
    rw [Function.iterate_succ_apply']
    obtain ⟨hper_m, hmem_m, hint_m⟩ := periodic_steklovAvg_iter_bound hT hτ m hper hmem
    set f : ℝ → X := (steklovAvg τ)^[m] h
    have hf_per_out : Function.Periodic (steklovAvg τ f) T := fun t ↦ by
      simp only [steklovAvg]
      congr 1
      have h1 : t + T - τ = (t - τ) + T := by ring
      rw [h1, ← intervalIntegral.integral_comp_add_right]
      exact intervalIntegral.integral_congr fun s _ ↦ hper_m s
    have hf_mem_big : MemLp f 2 (volume.restrict (Ioo (-τ) T)) :=
      periodic_memLp_two_Ioo hT hper_m hmem_m (by linarith)
    have hf_cont : ContinuousOn (steklovAvg τ f) (Icc 0 T) := by
      have hc := continuousOn_steklovAvg hτ (p := -τ) (q := T) (by linarith) hf_mem_big
      rwa [neg_add_cancel] at hc
    refine ⟨hf_per_out, memLp_two_Ioo_of_continuousOn_Icc hf_cont, ?_⟩
    have hdiff := setIntegral_norm_sq_steklovAvg_le_diff hτ (c := 0) (d := T) hT.le
      (by simpa using hf_mem_big)
    simp only [zero_sub] at hdiff
    have hg_per : Function.Periodic (fun s ↦ ‖f s‖ ^ 2) T := fun s ↦ by simp [hper_m s]
    have hg_0T : IntervalIntegrable (fun s ↦ ‖f s‖ ^ 2) volume 0 T :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).2
        ((memLp_two_iff_integrable_sq_norm hmem_m.aestronglyMeasurable).1 hmem_m)
    have hg_all : ∀ s₁ s₂, IntervalIntegrable (fun s ↦ ‖f s‖ ^ 2) volume s₁ s₂ :=
      hg_per.intervalIntegrable₀ hT.ne' hg_0T
    set G : ℝ → ℝ := fun x ↦ ∫ s in (-τ)..x, ‖f s‖ ^ 2
    have hG_cont : ContinuousOn G (Icc (-τ) (T + τ)) := by
      have hz : (-τ : ℝ) ∈ uIcc (-τ) (T + τ) := left_mem_uIcc
      simpa [G, uIcc_of_le (by linarith : -τ ≤ T + τ)] using
        continuousOn_primitive_interval' (hg_all (-τ) (T + τ)) hz
    have hGshiftT : IntervalIntegrable (fun t ↦ G (t + T)) volume (-τ) 0 := by
      have hcont_s : ContinuousOn (fun t ↦ G (t + T)) (Icc (-τ) 0) :=
        hG_cont.comp (continuousOn_id.add continuousOn_const) fun t ht ↦
          ⟨by linarith [ht.1], by linarith [ht.2]⟩
      exact hcont_s.intervalIntegrable_of_Icc (by linarith)
    have hG0 : IntervalIntegrable G volume (-τ) 0 :=
      (hG_cont.mono (by
        rw [uIcc_of_le (by linarith : -τ ≤ 0)]
        exact Icc_subset_Icc_right (by linarith))).intervalIntegrable
    have hcompT : ∫ t in (-τ)..0, G (t + T) = ∫ t in (T - τ)..T, G t := by
      simp [sub_eq_add_neg, add_comm]
    have hperiod_const : ∀ t : ℝ, G (t + T) - G t = ∫ s in 0..T, ‖f s‖ ^ 2 := fun t ↦ by
      dsimp only [G]
      rw [integral_interval_sub_left (hg_all (-τ) (t + T)) (hg_all (-τ) t)]
      simpa using hg_per.intervalIntegral_add_eq t 0
    have hcalc : τ⁻¹ * ((∫ t in (T - τ)..T, G t) - ∫ t in (-τ)..0, G t) =
        ∫ s in Ioo 0 T, ‖f s‖ ^ 2 := by
      rw [← hcompT, ← intervalIntegral.integral_sub hGshiftT hG0]
      simp_rw [hperiod_const, intervalIntegral.integral_const, sub_neg_eq_add, zero_add,
        smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hτ.ne', one_mul,
        intervalIntegral.integral_of_le hT.le, integral_Ioc_eq_integral_Ioo]
    exact (hcalc ▸ hdiff).trans hint_m

/-- Additivity of `∫ s in Ioo (a + (n-1)τ) (a + nτ), g s` over `n ∈ Finset.Icc k M`. -/
lemma sum_Icc_setIntegral_Ioo {a τ : ℝ} (hτ : 0 ≤ τ) {g : ℝ → ℝ} {k M : ℕ}
    (hk : 1 ≤ k)
    (hg : IntegrableOn g (Ioo (a + ((k - 1 : ℕ) : ℝ) * τ) (a + (M : ℝ) * τ)) volume) :
    ∑ n ∈ Finset.Icc k M, ∫ s in Ioo (a + ((n - 1 : ℕ) : ℝ) * τ) (a + (n : ℝ) * τ), g s =
      if k ≤ M then ∫ s in Ioo (a + ((k - 1 : ℕ) : ℝ) * τ) (a + (M : ℝ) * τ), g s else 0 := by
  induction M with
  | zero =>
    have hk0 : ¬ k ≤ 0 := by omega
    rw [Finset.Icc_eq_empty hk0, Finset.sum_empty]
    simp [hk0]
  | succ M ih =>
    by_cases hkM1 : k ≤ M + 1
    · rcases eq_or_lt_of_le hkM1 with rfl | hkM
      · simp
      · have hkM_le : k ≤ M := by omega
        have hkm1 : ((k - 1 : ℕ) : ℝ) ≤ M := by exact_mod_cast (by omega : k - 1 ≤ M)
        have hsub1 : Ioo (a + ((k - 1 : ℕ) : ℝ) * τ) (a + (M : ℝ) * τ) ⊆
            Ioo (a + ((k - 1 : ℕ) : ℝ) * τ) (a + ((M + 1 : ℕ) : ℝ) * τ) :=
          Ioo_subset_Ioo_right (by push_cast; nlinarith)
        have hsub2 : Ioo (a + (M : ℝ) * τ) (a + ((M + 1 : ℕ) : ℝ) * τ) ⊆
            Ioo (a + ((k - 1 : ℕ) : ℝ) * τ) (a + ((M + 1 : ℕ) : ℝ) * τ) :=
          Ioo_subset_Ioo_left (by nlinarith)
        have h_rec := ih (hg.mono_set hsub1)
        simp only [hkM_le, ↓reduceIte] at h_rec
        simp only [hkM1, ↓reduceIte]
        rw [Finset.sum_Icc_succ_top hkM1, h_rec, Nat.add_sub_cancel]
        have hivl1 : IntervalIntegrable g volume
            (a + ((k - 1 : ℕ) : ℝ) * τ) (a + (M : ℝ) * τ) :=
          (intervalIntegrable_iff_integrableOn_Ioo_of_le (by nlinarith)).2 (hg.mono_set hsub1)
        have hivl2 : IntervalIntegrable g volume
            (a + (M : ℝ) * τ) (a + ((M + 1 : ℕ) : ℝ) * τ) :=
          (intervalIntegrable_iff_integrableOn_Ioo_of_le (by push_cast; nlinarith)).2
            (hg.mono_set hsub2)
        have hle3 : a + ((k - 1 : ℕ) : ℝ) * τ ≤ a + ((M + 1 : ℕ) : ℝ) * τ := by
          push_cast; nlinarith
        rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
          ← integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le (by nlinarith),
          ← intervalIntegral.integral_of_le (by push_cast; nlinarith),
          ← intervalIntegral.integral_of_le hle3]
        exact integral_add_adjacent_intervals hivl1 hivl2
    · rw [Finset.Icc_eq_empty hkM1, Finset.sum_empty]
      simp [hkM1]

/-- **Sharp window `L^2` bound for `k`-th grid backward differences.** -/
theorem IsBochnerHm.norm_bochnerGridBackwardDiff_le {a b : ℝ} {M k n : ℕ} {u : ℝ → X}
    (hab : a < b) (hM : 0 < M) (hu : IsBochnerHm k a b u) (hk : 1 ≤ k) (hkn : k ≤ n)
    (hnM : n ≤ M) :
    let τ := (b - a) / M
    let u_grid := fun j : ℤ ↦ u (a + j * τ)
    ‖bochnerGridBackwardDiff τ k u_grid (n : ℤ)‖ ≤
      (1 / Real.sqrt τ) *
        bochnerHmNorm 0 (a + ((n - k : ℕ) : ℝ) * τ) (a + (n : ℝ) * τ)
          (bochnerTimeDeriv k a b u) := by
  intro τ u_grid
  have : CompleteSpace X :=
    (hu.hasWeakLineDerivOn_bochnerTimeDeriv hab (k := 0) (by omega)).completeSpace
  have hτ : 0 < τ := div_pos (sub_pos.2 hab) (Nat.cast_pos.2 hM)
  set p : ℝ := a + ((n - k : ℕ) : ℝ) * τ
  set q : ℝ := a + (n : ℝ) * τ
  have hpq_eq : p + (k : ℝ) * τ = q := by
    dsimp only [p, q]
    have hsub : ((n - k : ℕ) : ℝ) + k = n := by exact_mod_cast Nat.sub_add_cancel hkn
    nlinarith
  have ha_le_p : a ≤ p := le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hτ.le)
  have hq_le_b : q ≤ b := by
    have hn_le : (n : ℝ) * τ ≤ (M : ℝ) * τ := mul_le_mul_of_nonneg_right (Nat.cast_le.2 hnM) hτ.le
    have hMτ : (M : ℝ) * τ = b - a := mul_div_cancel₀ (b - a) (Nat.cast_ne_zero.2 hM.ne')
    dsimp only [q]; linarith
  have hMτ : a + (M : ℝ) * τ = b := by
    dsimp only [τ]; rw [mul_div_cancel₀ (b - a) (Nat.cast_ne_zero.2 hM.ne')]; ring
  have hrepr : bochnerGridBackwardDiff τ k u_grid (n : ℤ) =
      (steklovAvg τ)^[k] (bochnerTimeDeriv k a b u) q := by
    rw [bochnerGridBackwardDiff_eq_timeBackwardDiff, Int.cast_natCast]
    exact timeBackwardDiff_eq_steklovAvg_iter hτ
      (by
        rw [← hMτ]
        exact add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (hkn.trans hnM)) hτ.le) a)
      hu hab k le_rfl (x := q)
      ⟨add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hkn) hτ.le) a, hq_le_b⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk)
  rw [Function.iterate_succ_apply'] at hrepr
  have hmem_pq : MemLp (bochnerTimeDeriv (j + 1) a b u) 2 (volume.restrict (Ioo p q)) :=
    (hu.memLp_bochnerTimeDeriv hab le_rfl).mono_measure
      (Measure.restrict_mono (Ioo_subset_Ioo ha_le_p hq_le_b) le_rfl)
  obtain ⟨hmem_j, hint_j⟩ := setIntegral_norm_sq_steklovAvg_iter_le hτ j
    (c := p) (d := q) (by push_cast at hpq_eq; linarith) hmem_pq
  have hout := norm_sq_steklovAvg_le hτ hmem_j ⟨by push_cast at hpq_eq; linarith, le_rfl⟩
  have hq_sub : q - τ = p + (j : ℝ) * τ := by push_cast at hpq_eq; linarith
  rw [hq_sub] at hout
  have hsq : ‖bochnerGridBackwardDiff τ (j + 1) u_grid (n : ℤ)‖ ^ 2 ≤
      ((1 / Real.sqrt τ) * bochnerHmNorm 0 p q (bochnerTimeDeriv (j + 1) a b u)) ^ 2 := by
    rw [hrepr, mul_pow, one_div, inv_pow, Real.sq_sqrt hτ.le, sq_bochnerHmNorm_zero]
    exact hout.trans (mul_le_mul_of_nonneg_left hint_j (inv_nonneg.2 hτ.le))
  have hrhs : 0 ≤ (1 / Real.sqrt τ) * bochnerHmNorm 0 p q (bochnerTimeDeriv (j + 1) a b u) :=
    mul_nonneg (one_div_nonneg.2 (Real.sqrt_nonneg _)) (bochnerHmNorm_nonneg _ _ _ _)
  rwa [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq hrhs, Real.sqrt_le_sqrt_iff (sq_nonneg _)]

/-- Window `L^2` bound for `k`-th grid backward differences with factor `√k / √τ`. -/
theorem IsBochnerHm.norm_bochnerGridBackwardDiff_le_sqrt_mul {a b : ℝ} {M k n : ℕ} {u : ℝ → X}
    (hab : a < b) (hM : 0 < M) (hu : IsBochnerHm k a b u) (hk : 1 ≤ k) (hkn : k ≤ n)
    (hnM : n ≤ M) :
    let τ := (b - a) / M
    let u_grid := fun j : ℤ ↦ u (a + j * τ)
    ‖bochnerGridBackwardDiff τ k u_grid (n : ℤ)‖ ≤
      (Real.sqrt k / Real.sqrt τ) *
        bochnerHmNorm 0 (a + ((n - k : ℕ) : ℝ) * τ) (a + (n : ℝ) * τ)
          (bochnerTimeDeriv k a b u) := by
  intro τ u_grid
  have h1 : (1 : ℝ) ≤ Real.sqrt k := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (Nat.one_le_cast.2 hk)
  refine (hu.norm_bochnerGridBackwardDiff_le hab hM hk hkn hnM).trans ?_
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right h1 (Real.sqrt_nonneg τ))
    (bochnerHmNorm_nonneg _ _ _ _)

/-- **Sharp constant-`1` full non-periodic grid `L^2` bound.** -/
theorem IsBochnerHm.sqrt_sum_sq_bochnerGridBackwardDiff_le {a b : ℝ} {M k : ℕ} {u : ℝ → X}
    (hab : a < b) (hu : IsBochnerHm k a b u) (hk : 1 ≤ k) (hkM : k ≤ M) :
    let τ := (b - a) / M
    let u_grid := fun j : ℤ ↦ u (a + j * τ)
    Real.sqrt (τ * ∑ n ∈ Finset.Icc k M, ‖bochnerGridBackwardDiff τ k u_grid (n : ℤ)‖ ^ 2) ≤
      bochnerHmNorm 0 a b (bochnerTimeDeriv k a b u) := by
  intro τ u_grid
  have : CompleteSpace X :=
    (hu.hasWeakLineDerivOn_bochnerTimeDeriv hab (k := 0) (by omega)).completeSpace
  have hM : 0 < M := lt_of_lt_of_le (by omega) hkM
  have hτ : 0 < τ := div_pos (sub_pos.2 hab) (Nat.cast_pos.2 hM)
  have hMτ : a + (M : ℝ) * τ = b := by
    dsimp only [τ]; rw [mul_div_cancel₀ (b - a) (Nat.cast_ne_zero.2 hM.ne')]; ring
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk)
  have haj_le_b : a + (j : ℝ) * τ ≤ b := by
    rw [← hMτ]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (by omega)) hτ.le) a
  obtain ⟨hmem_j, hint_j⟩ := setIntegral_norm_sq_steklovAvg_iter_le hτ j
    (c := a) (d := b) haj_le_b (hu.memLp_bochnerTimeDeriv hab le_rfl)
  rw [bochnerHmNorm_zero]
  refine Real.sqrt_le_sqrt ?_
  rw [Finset.mul_sum]
  have hterm : ∀ n ∈ Finset.Icc (j + 1) M,
      τ * ‖bochnerGridBackwardDiff τ (j + 1) u_grid (n : ℤ)‖ ^ 2 ≤
        ∫ s in Ioo (a + ((n - 1 : ℕ) : ℝ) * τ) (a + (n : ℝ) * τ),
          ‖(steklovAvg τ)^[j] (bochnerTimeDeriv (j + 1) a b u) s‖ ^ 2 := by
    intro n hn
    obtain ⟨hn_lo, hn_hi⟩ := Finset.mem_Icc.1 hn
    have hrepr : bochnerGridBackwardDiff τ (j + 1) u_grid (n : ℤ) =
        steklovAvg τ ((steklovAvg τ)^[j] (bochnerTimeDeriv (j + 1) a b u)) (a + (n : ℝ) * τ) := by
      rw [bochnerGridBackwardDiff_eq_timeBackwardDiff, Int.cast_natCast,
        ← Function.iterate_succ_apply' (steklovAvg τ) j]
      have h1 : a + ((j + 1 : ℕ) : ℝ) * τ ≤ b := by
        rw [← hMτ]
        exact add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hkM) hτ.le) a
      have h2 : a + ((j + 1 : ℕ) : ℝ) * τ ≤ a + (n : ℝ) * τ :=
        add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hn_lo) hτ.le) a
      have h3 : a + (n : ℝ) * τ ≤ b := by
        rw [← hMτ]
        exact add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hn_hi) hτ.le) a
      exact timeBackwardDiff_eq_steklovAvg_iter hτ h1 hu hab (j + 1) le_rfl
        (x := a + (n : ℝ) * τ) ⟨h2, h3⟩
    have hn_mem : a + (n : ℝ) * τ ∈ Icc ((a + (j : ℝ) * τ) + τ) b := by
      refine ⟨?_, ?_⟩
      · have hjn : (j : ℝ) + 1 ≤ n := by exact_mod_cast hn_lo
        nlinarith
      · rw [← hMτ]
        exact add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hn_hi) hτ.le) a
    have hout := norm_sq_steklovAvg_le hτ hmem_j hn_mem
    have hnsub : a + (n : ℝ) * τ - τ = a + ((n - 1 : ℕ) : ℝ) * τ := by
      have hn1_r : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
      rw [hn1_r]; ring
    rw [hnsub] at hout
    rw [hrepr]
    calc
      τ * ‖steklovAvg τ ((steklovAvg τ)^[j] (bochnerTimeDeriv (j + 1) a b u)) (a + (n : ℝ) * τ)‖ ^ 2
          ≤ τ * (τ⁻¹ * ∫ s in Ioo (a + ((n - 1 : ℕ) : ℝ) * τ) (a + (n : ℝ) * τ),
              ‖(steklovAvg τ)^[j] (bochnerTimeDeriv (j + 1) a b u) s‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hout hτ.le
      _ = ∫ s in Ioo (a + ((n - 1 : ℕ) : ℝ) * τ) (a + (n : ℝ) * τ),
            ‖(steklovAvg τ)^[j] (bochnerTimeDeriv (j + 1) a b u) s‖ ^ 2 := by
        rw [← mul_assoc, mul_inv_cancel₀ hτ.ne', one_mul]
  have hg_int : IntegrableOn
      (fun s ↦ ‖(steklovAvg τ)^[j] (bochnerTimeDeriv (j + 1) a b u) s‖ ^ 2)
      (Ioo (a + (((j + 1) - 1 : ℕ) : ℝ) * τ) (a + (M : ℝ) * τ)) volume := by
    rw [Nat.add_sub_cancel, hMτ]
    exact (memLp_two_iff_integrable_sq_norm hmem_j.aestronglyMeasurable).1 hmem_j
  calc
    ∑ n ∈ Finset.Icc (j + 1) M, τ * ‖bochnerGridBackwardDiff τ (j + 1) u_grid (n : ℤ)‖ ^ 2
        ≤ ∑ n ∈ Finset.Icc (j + 1) M,
            ∫ s in Ioo (a + ((n - 1 : ℕ) : ℝ) * τ) (a + (n : ℝ) * τ),
              ‖(steklovAvg τ)^[j] (bochnerTimeDeriv (j + 1) a b u) s‖ ^ 2 :=
      Finset.sum_le_sum hterm
    _ = ∫ s in Ioo (a + (j : ℝ) * τ) b,
          ‖(steklovAvg τ)^[j] (bochnerTimeDeriv (j + 1) a b u) s‖ ^ 2 := by
      have h := sum_Icc_setIntegral_Ioo hτ.le hk hg_int
      simp only [hkM, ↓reduceIte, hMτ] at h
      exact h
    _ ≤ ∫ s in Ioo a b, ‖bochnerTimeDeriv (j + 1) a b u s‖ ^ 2 := hint_j

private lemma periodic_deriv_ae_eq_wrap [CompleteSpace X] {T A : ℝ} (hT : 0 < T) (hAT : A < T)
    {k : ℕ} (hk : 1 ≤ k) {u : ℝ → X} (hu : IsPeriodicBochnerHm k T u) :
    let wrap : ℝ → ℝ := fun t ↦ T * Int.fract (t / T)
    bochnerTimeDeriv k A T u =ᵐ[volume.restrict (Ioo A T)]
      fun t ↦ bochnerTimeDeriv k 0 T u (wrap t) := by
  intro wrap
  have hu0T : IsBochnerHm k 0 T u := hu.isBochnerHm hT
  have huAT : IsBochnerHm k A T u := hu.isBochnerHm hAT
  have hshift_ae : ∀ z : ℤ,
      bochnerTimeDeriv k A T u =ᵐ[
        volume.restrict (Ioo A T ∩ Ioo ((z : ℝ) * T) (((z : ℝ) + 1) * T))]
        fun t ↦ bochnerTimeDeriv k 0 T u (wrap t) := by
    intro z
    rcases le_or_gt (min T (((z : ℝ) + 1) * T)) (max A ((z : ℝ) * T)) with hle | hlt
    · rw [Ioo_inter_Ioo, Ioo_eq_empty_of_le hle]; simp [EventuallyEq]
    · set p := max A ((z : ℝ) * T)
      set q := min T (((z : ℝ) + 1) * T)
      have hpq_shift : p - (z : ℝ) * T < q - (z : ℝ) * T := by linarith
      have hd0T := isBochnerJet_bochnerTimeDeriv hT hu0T
      have hsub_0T : ∀ t ∈ Icc p q, t - (z : ℝ) * T ∈ Icc 0 T := fun t ht ↦
        ⟨by linarith [ht.1, le_max_right A ((z : ℝ) * T)],
          by linarith [ht.2, min_le_right T (((z : ℝ) + 1) * T)]⟩
      have hjet_pq : IsBochnerJet k p q u
          (fun m t ↦ bochnerTimeDeriv m 0 T u (t - (z : ℝ) * T)) := by
        rw [isBochnerJet_def]
        refine ⟨fun hm0 ↦ absurd hm0 (by omega),
          fun _ ↦ ⟨(huAT.mono_Icc (le_max_left _ _) (min_le_left _ _)).continuousOn hk,
            fun t _ ↦ by simpa [bochnerTimeDeriv_zero] using hu.periodic.sub_int_mul_eq z (x := t)⟩,
          fun m hm ↦ ⟨?_, ?_⟩, fun m hm ↦ ?_⟩
        · have hcont : ContinuousOn (bochnerTimeDeriv m 0 T u) (Icc 0 T) := by
            rw [isBochnerJet_def] at hd0T
            exact (hd0T.2.2.1 m hm).1
          exact hcont.comp (continuous_id.sub continuous_const).continuousOn hsub_0T
        · have : Fact (volume (Ioo 0 T) < ⊤) := ⟨measure_Ioo_lt_top⟩
          have hivl0T : IntervalIntegrable (bochnerTimeDeriv (m + 1) 0 T u) volume
              (p - (z : ℝ) * T) (q - (z : ℝ) * T) :=
            ((intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).2
              ((hu0T.memLp_bochnerTimeDeriv hT hm).integrable one_le_two)).mono_set (by
              rw [uIcc_of_le hpq_shift.le, uIcc_of_le hT.le]
              exact fun s hs ↦ ⟨by linarith [hs.1, le_max_right A ((z : ℝ) * T)],
                by linarith [hs.2, min_le_right T (((z : ℝ) + 1) * T)]⟩)
          have hm_intpq : IntegrableOn (fun r ↦ bochnerTimeDeriv (m + 1) 0 T u
              (r - (z : ℝ) * T)) (Ioo p q) volume :=
            (intervalIntegrable_iff_integrableOn_Ioo_of_le hlt.le).1
              (by simpa using hivl0T.comp_sub_right ((z : ℝ) * T) eNorm_ne_top)
          have hprim := (hasWeakLineDerivOn_const (μ := volume) (Ω := ⟨Ioo p q, isOpen_Ioo⟩)
            (v := 1) (bochnerTimeDeriv m 0 T u (p - (z : ℝ) * T))).add
            (hasWeakLineDerivOn_intervalIntegral_left hm_intpq)
          refine (hprim.congr_ae ?_).congr_ae_deriv (EventuallyEq.of_eq (zero_add _))
          refine ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ ?_
          simp only [Pi.add_apply]
          rw [intervalIntegral.integral_comp_sub_right,
            ← hu0T.bochnerTimeDeriv_sub_eq_intervalIntegral hT hm
              (hsub_0T p ⟨le_rfl, hlt.le⟩) (hsub_0T t (Ioo_subset_Icc_self ht))]
          abel
        · have hm_per : Function.Periodic (fun t ↦ bochnerTimeDeriv m 0 T u (wrap t)) T :=
            fun t ↦ by simp [wrap, add_div, div_self hT.ne', Int.fract_add_one]
          have hm_mem0T : MemLp (fun t ↦ bochnerTimeDeriv m 0 T u (wrap t)) 2
              (volume.restrict (Ioo 0 T)) :=
            (hu0T.memLp_bochnerTimeDeriv hT hm).ae_eq
              (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ by
                simp [wrap, Int.fract_eq_self.2 ⟨div_nonneg ht.1.le hT.le, (div_lt_one hT).2 ht.2⟩,
                  mul_div_cancel₀ t hT.ne'])
          refine (periodic_memLp_two_Ioo hT hm_per hm_mem0T hlt.le).ae_eq
            (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ ?_)
          have hwt : wrap t = t - (z : ℝ) * T := by
            have hdiv : t / T = (t - (z : ℝ) * T) / T + z := by field_simp [hT.ne']; ring
            have h0 : 0 ≤ (t - (z : ℝ) * T) / T :=
              div_nonneg (by linarith [ht.1, le_max_right A ((z : ℝ) * T)]) hT.le
            have h1 : (t - (z : ℝ) * T) / T < 1 :=
              (div_lt_one hT).2 (by linarith [ht.2, min_le_right T (((z : ℝ) + 1) * T)])
            simp only [wrap, hdiv, Int.fract_add_intCast, Int.fract_eq_self.2 ⟨h0, h1⟩]
            exact mul_div_cancel₀ _ hT.ne'
          simp [hwt]
      have hae1 := huAT.ae_eq_bochnerTimeDeriv_mono_Icc (le_max_left _ _) hlt (min_le_left _ _)
        le_rfl
      have hae2 := ae_eq_bochnerTimeDeriv_of_jet hlt hjet_pq le_rfl
      rw [Ioo_inter_Ioo]
      filter_upwards [hae1.symm.trans hae2, ae_restrict_mem measurableSet_Ioo] with t ht ht_mem
      rw [ht]
      have hdiv : t / T = (t - (z : ℝ) * T) / T + z := by field_simp [hT.ne']; ring
      have h0 : 0 ≤ (t - (z : ℝ) * T) / T :=
        div_nonneg (by linarith [ht_mem.1, le_max_right A ((z : ℝ) * T)]) hT.le
      have h1 : (t - (z : ℝ) * T) / T < 1 :=
        (div_lt_one hT).2 (by linarith [ht_mem.2, min_le_right T (((z : ℝ) + 1) * T)])
      have hwt : wrap t = t - (z : ℝ) * T := by
        simp only [wrap, hdiv, Int.fract_add_intCast, Int.fract_eq_self.2 ⟨h0, h1⟩]
        exact mul_div_cancel₀ _ hT.ne'
      simp [hwt]
  have hgrid_null : volume (Set.range fun z : ℤ ↦ (z : ℝ) * T) = 0 :=
    (countable_range _).measure_zero volume
  have hae_union : ∀ᵐ t ∂volume, t ∈ Ioo A T →
      (∃ z : ℤ, t ∈ Ioo ((z : ℝ) * T) (((z : ℝ) + 1) * T)) := by
    filter_upwards [compl_mem_ae_iff.2 hgrid_null] with t ht _
    refine ⟨⌊t / T⌋, ?_, (div_lt_iff₀ hT).1 (Int.lt_floor_add_one (t / T))⟩
    exact lt_of_le_of_ne ((le_div_iff₀ hT).1 (Int.floor_le (t / T)))
      fun heq ↦ ht ⟨⌊t / T⌋, heq⟩
  have hall : ∀ᵐ t ∂volume, ∀ z : ℤ,
      t ∈ Ioo A T ∩ Ioo ((z : ℝ) * T) (((z : ℝ) + 1) * T) →
        bochnerTimeDeriv k A T u t = bochnerTimeDeriv k 0 T u (wrap t) :=
    ae_all_iff.2 fun z ↦ (ae_restrict_iff' (measurableSet_Ioo.inter measurableSet_Ioo)).1
      (hshift_ae z)
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [hae_union, hall] with t hcov hz htAT
  obtain ⟨z, htz⟩ := hcov htAT
  exact hz z ⟨htAT, htz⟩

/-- **Sharp constant-`1` full `T`-periodic grid `L^2` bound (without any `k ≤ M` restriction).** -/
theorem IsPeriodicBochnerHm.sqrt_sum_sq_bochnerGridBackwardDiff_le {T : ℝ} {M k : ℕ}
    {u : ℝ → X} (hu : IsPeriodicBochnerHm k T u) (hM : 0 < M) (hk : 1 ≤ k) :
    let τ := T / M
    let u_grid := fun j : ℤ ↦ u (j * τ)
    Real.sqrt (τ * ∑ n ∈ Finset.Icc 1 M, ‖bochnerGridBackwardDiff τ k u_grid (n : ℤ)‖ ^ 2) ≤
      bochnerHmNorm 0 0 T (bochnerTimeDeriv k 0 T u) := by
  intro τ u_grid
  have hT : 0 < T := hu.pos
  have hu0T : IsBochnerHm k 0 T u := hu.isBochnerHm hT
  have : CompleteSpace X :=
    (hu0T.hasWeakLineDerivOn_bochnerTimeDeriv hT (k := 0) (by omega)).completeSpace
  have hτ : 0 < τ := div_pos hT (Nat.cast_pos.2 hM)
  have hMτ : (M : ℝ) * τ = T := mul_div_cancel₀ T (Nat.cast_ne_zero.2 hM.ne')
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk)
  let wrap : ℝ → ℝ := fun t ↦ T * Int.fract (t / T)
  let h : ℝ → X := fun t ↦ bochnerTimeDeriv (j + 1) 0 T u (wrap t)
  have hh_per : Function.Periodic h T := fun t ↦ by
    simp [h, wrap, add_div, div_self hT.ne', Int.fract_add_one]
  have hh_Ioo : EqOn h (bochnerTimeDeriv (j + 1) 0 T u) (Ioo 0 T) := fun t ht ↦ by
    simp [h, wrap, Int.fract_eq_self.2 ⟨div_nonneg ht.1.le hT.le, (div_lt_one hT).2 ht.2⟩,
      mul_div_cancel₀ t hT.ne']
  have hh_mem : MemLp h 2 (volume.restrict (Ioo 0 T)) :=
    (hu0T.memLp_bochnerTimeDeriv hT le_rfl).ae_eq
      (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ (hh_Ioo ht).symm)
  set A : ℝ := -(((j + 1 : ℕ) : ℝ) * τ)
  have hAT : A < T := by
    have hpos : 0 < ((j + 1 : ℕ) : ℝ) * τ := mul_pos (Nat.cast_pos.2 (by omega)) hτ; linarith
  have huAT : IsBochnerHm (j + 1) A T u := hu.isBochnerHm hAT
  have hh_ae_AT : bochnerTimeDeriv (j + 1) A T u =ᵐ[volume.restrict (Ioo A T)] h :=
    periodic_deriv_ae_eq_wrap hT hAT hk hu
  obtain ⟨hper_j, hmem_j, hint_j⟩ := periodic_steklovAvg_iter_bound hT hτ j hh_per hh_mem
  have hmem_j_neg : MemLp ((steklovAvg τ)^[j] h) 2 (volume.restrict (Ioo (-τ) T)) :=
    periodic_memLp_two_Ioo hT hper_j hmem_j (by linarith)
  rw [bochnerHmNorm_zero]
  refine Real.sqrt_le_sqrt ?_
  rw [Finset.mul_sum]
  have hterm : ∀ n ∈ Finset.Icc 1 M,
      τ * ‖bochnerGridBackwardDiff τ (j + 1) u_grid (n : ℤ)‖ ^ 2 ≤
        ∫ s in Ioo (0 + ((n - 1 : ℕ) : ℝ) * τ) (0 + (n : ℝ) * τ),
          ‖(steklovAvg τ)^[j] h s‖ ^ 2 := by
    intro n hn
    obtain ⟨hn_lo, hn_hi⟩ := Finset.mem_Icc.1 hn
    have hgrid_eq : u_grid = fun m : ℤ ↦ u (0 + (m : ℝ) * τ) := by funext m; simp [u_grid]
    have hrepr : bochnerGridBackwardDiff τ (j + 1) u_grid (n : ℤ) =
        steklovAvg τ ((steklovAvg τ)^[j] h) ((n : ℝ) * τ) := by
      rw [hgrid_eq, bochnerGridBackwardDiff_eq_timeBackwardDiff, zero_add, Int.cast_natCast]
      have h1 := timeBackwardDiff_eq_steklovAvg_iter hτ
        (p := A) (q := T) (by dsimp only [A]; linarith) huAT hAT (j + 1) le_rfl
        (x := (n : ℝ) * τ) ⟨by dsimp only [A]; nlinarith,
          by rw [← hMτ]; exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 hn_hi) hτ.le⟩
      rw [h1, ← Function.iterate_succ_apply' (steklovAvg τ) j]
      refine steklovAvg_iter_congr_ae hτ j hh_ae_AT ⟨by dsimp only [A]; nlinarith,
        by rw [← hMτ]; exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 hn_hi) hτ.le⟩
    have hn_mem : (n : ℝ) * τ ∈ Icc ((-τ) + τ) T := by
      rw [neg_add_cancel]
      exact ⟨mul_nonneg (Nat.cast_nonneg _) hτ.le,
        by rw [← hMτ]; exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 hn_hi) hτ.le⟩
    have hout := norm_sq_steklovAvg_le hτ hmem_j_neg hn_mem
    have hnsub : (n : ℝ) * τ - τ = 0 + ((n - 1 : ℕ) : ℝ) * τ := by
      have hn1_r : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn_lo, Nat.cast_one]
      rw [hn1_r]; ring
    have hns : (n : ℝ) * τ = 0 + (n : ℝ) * τ := (zero_add _).symm
    rw [hnsub] at hout
    conv_rhs at hout => rw [hns]
    rw [hrepr]
    calc
      τ * ‖steklovAvg τ ((steklovAvg τ)^[j] h) ((n : ℝ) * τ)‖ ^ 2
          ≤ τ * (τ⁻¹ * ∫ s in Ioo (0 + ((n - 1 : ℕ) : ℝ) * τ) (0 + (n : ℝ) * τ),
              ‖(steklovAvg τ)^[j] h s‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hout hτ.le
      _ = ∫ s in Ioo (0 + ((n - 1 : ℕ) : ℝ) * τ) (0 + (n : ℝ) * τ),
            ‖(steklovAvg τ)^[j] h s‖ ^ 2 := by
        rw [← mul_assoc, mul_inv_cancel₀ hτ.ne', one_mul]
  have hg_int : IntegrableOn (fun s ↦ ‖(steklovAvg τ)^[j] h s‖ ^ 2)
      (Ioo (0 + ((1 - 1 : ℕ) : ℝ) * τ) (0 + (M : ℝ) * τ)) volume := by
    simp only [Nat.sub_self, CharP.cast_eq_zero, zero_mul, zero_add, hMτ]
    exact (memLp_two_iff_integrable_sq_norm hmem_j.aestronglyMeasurable).1 hmem_j
  calc
    ∑ n ∈ Finset.Icc 1 M, τ * ‖bochnerGridBackwardDiff τ (j + 1) u_grid (n : ℤ)‖ ^ 2
        ≤ ∑ n ∈ Finset.Icc 1 M,
            ∫ s in Ioo (0 + ((n - 1 : ℕ) : ℝ) * τ) (0 + (n : ℝ) * τ),
              ‖(steklovAvg τ)^[j] h s‖ ^ 2 :=
      Finset.sum_le_sum hterm
    _ = ∫ s in Ioo 0 T, ‖(steklovAvg τ)^[j] h s‖ ^ 2 := by
      have h := sum_Icc_setIntegral_Ioo hτ.le (le_refl 1) hg_int
      have h1M : 1 ≤ M := hM
      simp only [h1M, ↓reduceIte, Nat.sub_self, CharP.cast_eq_zero, zero_mul, hMτ] at h
      simpa using h
    _ ≤ ∫ s in Ioo 0 T, ‖h s‖ ^ 2 := hint_j
    _ = ∫ s in Ioo 0 T, ‖bochnerTimeDeriv (j + 1) 0 T u s‖ ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      rw [hh_Ioo ht]

end DividedDifferences

end BochnerSobolev
