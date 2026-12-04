module

public import PaperLib.Dynamics.NilfactorGowers.ContPolyCurve

import PaperLib.Dynamics.NilfactorGowers.WeylLogBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Short-Step Littlewood–Paley Piece Bounds on $\mathbb{R}^d$

This module provides the level-$l$ continuous short-step definitions (`shortLeft`, `shortRight`,
`shortStepAvg`, `shortGap`) together with:

1. Pointwise $\ell^2 \le \ell^1$ domination by dyadic `contPolyAvg d (2 ^ (k + 1))` and the
   uniform $L^q(\mathbb{R}^d)$ piece bound `exists_shortStep_gaussDiff_sq_lq_le` ($1 < q < \infty$,
   $q \neq 2$).
2. Joint $L^2$ multiplier square-sum decay and the exponentially decaying $L^2(\mathbb{R}^d)$
   piece bound `exists_shortStep_gaussDiff_sq_two_le`.
3. Almost-everywhere subadditivity `shortStep_gaussDiff_piece_subadd` for Marcinkiewicz
   interpolation in `ContPolyShort`.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal BigOperators Topology

open MeasureTheory.ContinuousPolyVar MeasureTheory.IonescuWainger MeasureTheory.MajorArcApprox
  MeasureTheory.WeylPrimeArcs PaperLib.Dynamics.NilfactorGowers

namespace MeasureTheory.ContPolyCurve

public section

/-! ### 1. Short-Step Definitions, Pointwise Domination, and Uniform $L^q$ Piece Bounds -/

/-- Left endpoint $2^k + j 2^{k-l}$ of the $j$-th level-$l$ short-step interval. -/
def shortLeft (k l j : ℕ) : ℝ :=
  ((2 ^ k + j * 2 ^ (k - l) : ℕ) : ℝ)

theorem shortLeft_def (k l j : ℕ) :
    shortLeft k l j = ((2 ^ k + j * 2 ^ (k - l) : ℕ) : ℝ) := by rfl

/-- Right endpoint $2^k + (j+1) 2^{k-l}$ of the $j$-th level-$l$ short-step interval. -/
def shortRight (k l j : ℕ) : ℝ :=
  ((2 ^ k + (j + 1) * 2 ^ (k - l) : ℕ) : ℝ)

theorem shortRight_def (k l j : ℕ) :
    shortRight k l j = ((2 ^ k + (j + 1) * 2 ^ (k - l) : ℕ) : ℝ) := by rfl

/-- Level-$l$ short-step difference of `contPolyAvg` at scale $k$ and subinterval $j$. -/
noncomputable def shortStepAvg (d k l j : ℕ) (H : (Fin d → ℝ) → ℂ)
    (x : Fin d → ℝ) : ℂ :=
  contPolyAvg d (shortRight k l j) H x - contPolyAvg d (shortLeft k l j) H x

theorem shortStepAvg_apply (d k l j : ℕ) (H : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) :
    shortStepAvg d k l j H x =
      contPolyAvg d (shortRight k l j) H x - contPolyAvg d (shortLeft k l j) H x := by rfl

private noncomputable def shortStepMult (d k l j : ℕ) (ξ : Fin d → ℝ) : ℂ :=
  contPolyMult d (shortRight k l j) ξ - contPolyMult d (shortLeft k l j) ξ

/-- Distance from a Littlewood–Paley shift $m \in \mathbb{Z}$ to the window $[-dl, 0]$. -/
def shortGap (d l : ℕ) (m : ℤ) : ℕ :=
  if 0 ≤ m then m.natAbs
  else if -((d * l : ℕ) : ℤ) ≤ m then 0
  else m.natAbs - d * l

theorem shortGap_def (d l : ℕ) (m : ℤ) :
    shortGap d l m =
      if 0 ≤ m then m.natAbs
      else if -((d * l : ℕ) : ℤ) ≤ m then 0 else m.natAbs - d * l := by rfl

@[simp]
theorem shortLeft_zero (k l : ℕ) : shortLeft k l 0 = (2 : ℝ) ^ k := by
  rw [shortLeft_def]; simp

@[simp]
theorem shortStepAvg_zero (d k l j : ℕ) (x : Fin d → ℝ) : shortStepAvg d k l j 0 x = 0 := by
  rw [shortStepAvg_apply, contPolyAvg_apply, contPolyAvg_apply]
  simp

@[simp]
theorem shortGap_zero (d l : ℕ) : shortGap d l 0 = 0 := by
  rw [shortGap_def]; simp

private lemma shortLeft_ge {k l j : ℕ} : (2 : ℝ) ^ k ≤ shortLeft k l j := by
  dsimp only [shortLeft]; push_cast
  have h : (0 : ℝ) ≤ (j : ℝ) * (2 : ℝ) ^ (k - l) := by positivity
  linarith

private lemma shortLeft_pos (k l j : ℕ) : 0 < shortLeft k l j :=
  lt_of_lt_of_le (by positivity) shortLeft_ge

private lemma shortLeft_le_shortRight (k l j : ℕ) : shortLeft k l j ≤ shortRight k l j := by
  dsimp only [shortLeft, shortRight]; push_cast
  nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (k - l) by positivity]

private lemma shortRight_pos (k l j : ℕ) : 0 < shortRight k l j :=
  (shortLeft_pos k l j).trans_le (shortLeft_le_shortRight k l j)

private lemma shortRight_sub_shortLeft (k l j : ℕ) :
    shortRight k l j - shortLeft k l j = (2 : ℝ) ^ (k - l) := by
  dsimp only [shortLeft, shortRight]; push_cast; ring

private lemma shortRight_le {k l j : ℕ} (hlk : l ≤ k) (hj : j < 2 ^ l) :
    shortRight k l j ≤ (2 : ℝ) ^ (k + 1) := by
  dsimp only [shortRight]
  have hnat : 2 ^ k + (j + 1) * 2 ^ (k - l) ≤ 2 ^ (k + 1) := by
    have hmul : (j + 1) * 2 ^ (k - l) ≤ 2 ^ l * 2 ^ (k - l) := Nat.mul_le_mul_right _ hj
    have hpow : 2 ^ l * 2 ^ (k - l) = 2 ^ k := by rw [← pow_add, Nat.add_sub_of_le hlk]
    have h2k : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ, mul_two]
    omega
  exact_mod_cast hnat

private lemma shortRatio_le {k l j : ℕ} (hlk : l ≤ k) :
    (shortRight k l j - shortLeft k l j) / shortRight k l j ≤ (2 : ℝ) ^ (-(l : ℝ)) := by
  rw [shortRight_sub_shortLeft]
  have hge : (2 : ℝ) ^ k ≤ shortRight k l j := shortLeft_ge.trans (shortLeft_le_shortRight k l j)
  refine (div_le_div_of_nonneg_left (by positivity) (by positivity) hge).trans_eq ?_
  rw [← Real.rpow_natCast (2 : ℝ) (k - l), ← Real.rpow_natCast (2 : ℝ) k,
    ← Real.rpow_sub two_pos, Nat.cast_sub hlk]
  congr 1; ring

theorem measurable_shortStepAvg (d k l j : ℕ) {H : (Fin d → ℝ) → ℂ} (hH : Measurable H) :
    Measurable (shortStepAvg d k l j H) :=
  (measurable_contPolyAvg d _ hH).sub (measurable_contPolyAvg d _ hH)

theorem flat_sum_sq_eq {l K : ℕ} (f : ℕ → ℕ → ℝ) :
    ∑ k ∈ Finset.Ico l (l + K), ∑ j ∈ Finset.range (2 ^ l), f k j =
      ∑ a : Fin (K * 2 ^ l), f (l + a.1 / 2 ^ l) (a.1 % 2 ^ l) := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · simp
  have h2l : 0 < 2 ^ l := by positivity
  have hIco : ∑ k ∈ Finset.Ico l (l + K), ∑ j ∈ Finset.range (2 ^ l), f k j =
      ∑ i ∈ Finset.range K, ∑ j ∈ Finset.range (2 ^ l), f (l + i) j := by
    refine (Finset.sum_nbij (fun i : ℕ ↦ l + i) ?_ ?_ ?_ ?_).symm
    · intro i hi; rw [Finset.mem_range] at hi; rw [Finset.mem_Ico]; omega
    · intro a _ b _ hab; dsimp only at hab; omega
    · intro k hk; rw [Finset.mem_coe, Finset.mem_Ico] at hk
      exact ⟨k - l, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by dsimp only; omega⟩
    · intro _ _; rfl
  rw [hIco, ← Finset.sum_product']
  refine Finset.sum_nbij'
    (fun p : ℕ × ℕ ↦
      if h : p.1 < K ∧ p.2 < 2 ^ l then
        ⟨p.1 * 2 ^ l + p.2, lt_of_lt_of_le (by
          calc p.1 * 2 ^ l + p.2 < p.1 * 2 ^ l + 2 ^ l := Nat.add_lt_add_left h.2 _
            _ = (p.1 + 1) * 2 ^ l := by ring) (Nat.mul_le_mul_right _ h.1)⟩
      else ⟨0, Nat.mul_pos hK h2l⟩)
    (fun a : Fin (K * 2 ^ l) ↦ (a.1 / 2 ^ l, a.1 % 2 ^ l))
    ?_ ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro a _; exact Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul h2l).mpr a.2),
       Finset.mem_range.mpr (Nat.mod_lt _ h2l)⟩
  · intro p hp
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
    split_ifs
    have hdiv : (p.1 * 2 ^ l + p.2) / 2 ^ l = p.1 := by
      rw [add_comm, Nat.add_mul_div_right _ _ h2l, Nat.div_eq_of_lt hp.2, zero_add]
    have hmod : (p.1 * 2 ^ l + p.2) % 2 ^ l = p.2 := by
      rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hp.2]
    exact Prod.ext hdiv hmod
  · intro a _
    have hcond : a.1 / 2 ^ l < K ∧ a.1 % 2 ^ l < 2 ^ l :=
      ⟨(Nat.div_lt_iff_lt_mul h2l).mpr a.2, Nat.mod_lt _ h2l⟩
    dsimp only; split_ifs
    exact Fin.ext (Nat.div_add_mod' a.1 (2 ^ l))
  · intro p hp
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
    split_ifs
    have hdiv : (p.1 * 2 ^ l + p.2) / 2 ^ l = p.1 := by
      rw [add_comm, Nat.add_mul_div_right _ _ h2l, Nat.div_eq_of_lt hp.2, zero_add]
    have hmod : (p.1 * 2 ^ l + p.2) % 2 ^ l = p.2 := by
      rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hp.2]
    rw [hdiv, hmod]

private lemma sqrt_sum_sq_le_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    Real.sqrt (∑ i ∈ s, f i ^ 2) ≤ ∑ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    have ha : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hs : ∀ i ∈ s, 0 ≤ f i := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsum_nn : 0 ≤ ∑ i ∈ s, f i := Finset.sum_nonneg hs
    rw [Finset.sum_insert has, Finset.sum_insert has, Real.sqrt_le_left (add_nonneg ha hsum_nn)]
    have hih := ih hs; rw [Real.sqrt_le_left hsum_nn] at hih; nlinarith

theorem eLpNorm_sqrt_sum_le_sum {d : ℕ} {ι : Type*} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (s : Finset ι) (f : ι → (Fin d → ℝ) → ℂ) (hf : ∀ i, Measurable (f i)) :
    eLpNorm (fun x ↦ Real.sqrt (∑ i ∈ s, ‖f i x‖ ^ 2)) p volume ≤
      ∑ i ∈ s, eLpNorm (f i) p volume := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.sum_insert has]
    have hpt : ∀ x : Fin d → ℝ,
        ‖Real.sqrt (∑ b ∈ insert a s, ‖f b x‖ ^ 2)‖ₑ ≤
        ‖‖f a x‖ + Real.sqrt (∑ b ∈ s, ‖f b x‖ ^ 2)‖ₑ := fun x ↦ by
      rw [← ofReal_norm, ← ofReal_norm, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [Finset.sum_insert has,
        Real.sqrt_le_left (add_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))]
      have hsq : Real.sqrt (∑ b ∈ s, ‖f b x‖ ^ 2) ^ 2 = ∑ b ∈ s, ‖f b x‖ ^ 2 :=
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      nlinarith [norm_nonneg (f a x), Real.sqrt_nonneg (∑ b ∈ s, ‖f b x‖ ^ 2)]
    have hm : Measurable fun x ↦ Real.sqrt (∑ b ∈ insert a s, ‖f b x‖ ^ 2) :=
      Real.continuous_sqrt.measurable.comp
        (Finset.measurable_sum _ fun b _ ↦ (hf b).norm.pow_const 2)
    calc eLpNorm (fun x ↦ Real.sqrt (∑ b ∈ insert a s, ‖f b x‖ ^ 2)) p volume
        ≤ eLpNorm (fun x ↦ ‖f a x‖ + Real.sqrt (∑ b ∈ s, ‖f b x‖ ^ 2)) p volume :=
          eLpNorm_mono_eNorm hm.aestronglyMeasurable hpt
      _ ≤ eLpNorm (fun x ↦ ‖f a x‖) p volume +
            eLpNorm (fun x ↦ Real.sqrt (∑ b ∈ s, ‖f b x‖ ^ 2)) p volume :=
          eLpNorm_add_le (f := fun x ↦ ‖f a x‖)
            (g := fun x ↦ Real.sqrt (∑ b ∈ s, ‖f b x‖ ^ 2)) hp
      _ ≤ eLpNorm (f a) p volume + ∑ b ∈ s, eLpNorm (f b) p volume := by
          rw [eLpNorm_norm _ (hf a).aestronglyMeasurable]; exact add_le_add_right ih _

private lemma ae_intervalIntegrable_polyCurve {d : ℕ} {q : ℝ} (hq1 : 1 < q) {T : ℝ} (hT : 0 < T)
    {H : (Fin d → ℝ) → ℂ} (hH : Measurable H) (hHLp : MemLp H (ENNReal.ofReal q) volume) :
    ∀ᵐ x : Fin d → ℝ ∂volume,
      IntervalIntegrable (fun v : ℝ ↦ H (fun i ↦ x i + v ^ (i.1 + 1))) volume 0 T := by
  have hq0 : 0 < q := by linarith
  have hH_fin : ∫⁻ y : Fin d → ℝ, ‖H y‖ₑ ^ q < ⊤ := by
    have hlt := hHLp.eLpNorm_lt_top
    rw [eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.mpr hq0).ne' ENNReal.ofReal_ne_top
      hH.aestronglyMeasurable, eLpNorm'_eq_lintegral_eNorm, ENNReal.toReal_ofReal hq0.le] at hlt
    exact (ENNReal.rpow_lt_top_iff_of_pos (one_div_pos.mpr hq0)).mp hlt
  have hmeas_prod : Measurable fun p : (Fin d → ℝ) × ℝ ↦
      ‖H (fun i ↦ p.1 i + (T * p.2) ^ (i.1 + 1))‖ₑ ^ q :=
    (hH.comp (measurable_pi_iff.mpr fun i ↦
      (measurable_pi_apply i |>.comp measurable_fst).add
        ((measurable_const.mul measurable_snd).pow_const (i.1 + 1)))).eNorm.pow_const q
  have hton : ∫⁻ x : Fin d → ℝ,
      ∫⁻ u in Ioc (0 : ℝ) 1, ‖H (fun i ↦ x i + (T * u) ^ (i.1 + 1))‖ₑ ^ q < ⊤ := by
    rw [lintegral_lintegral_swap hmeas_prod.aemeasurable]
    have hinner : ∀ u : ℝ,
        ∫⁻ x : Fin d → ℝ, ‖H (fun i ↦ x i + (T * u) ^ (i.1 + 1))‖ₑ ^ q =
          ∫⁻ y : Fin d → ℝ, ‖H y‖ₑ ^ q := fun u ↦
      (measurePreserving_add_right (volume : Measure (Fin d → ℝ))
        (fun i : Fin d ↦ (T * u) ^ (i.1 + 1))).lintegral_comp_emb
        (measurableEmbedding_addRight _) (fun y ↦ ‖H y‖ₑ ^ q)
    simp_rw [hinner]
    rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc]
    norm_num; exact hH_fin
  filter_upwards [ae_lt_top (hmeas_prod.lintegral_prod_right') hton.ne] with x hx
  have hmeas_u : Measurable fun u : ℝ ↦ H (fun i ↦ x i + (T * u) ^ (i.1 + 1)) :=
    hH.comp (measurable_pi_iff.mpr fun i ↦
      measurable_const.add ((measurable_const.mul measurable_id).pow_const (i.1 + 1)))
  have hmem : MemLp (fun u : ℝ ↦ H (fun i ↦ x i + (T * u) ^ (i.1 + 1)))
      (ENNReal.ofReal q) (volume.restrict (Ioc (0 : ℝ) 1)) :=
    memLp_iff.mpr (by
      rw [eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.mpr hq0).ne' ENNReal.ofReal_ne_top
        hmeas_u.aestronglyMeasurable, eLpNorm'_eq_lintegral_eNorm, ENNReal.toReal_ofReal hq0.le]
      exact ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hq0.le) hx.ne)
  have hint_u : IntervalIntegrable (fun u : ℝ ↦ H (fun i ↦ x i + (T * u) ^ (i.1 + 1)))
      volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact hmem.integrable (ENNReal.one_lt_ofReal.mpr hq1).le
  simpa [hT.ne'] using hint_u.comp_mul_left (c := T⁻¹)

private lemma ae_sum_shortStepAvg_le {d k l : ℕ} (hlk : l ≤ k) {q : ℝ} (hq1 : 1 < q)
    {H : (Fin d → ℝ) → ℂ} (hH : Measurable H) (hHLp : MemLp H (ENNReal.ofReal q) volume) :
    ∀ᵐ x : Fin d → ℝ ∂volume,
      Real.sqrt (∑ j ∈ Finset.range (2 ^ l), ‖shortStepAvg d k l j H x‖ ^ 2) ≤
        4 * ‖convAvg (contPolyMeasure d (k + 1)) (fun u ↦ (‖H u‖ : ℂ)) x‖ := by
  set T : ℝ := (2 : ℝ) ^ (k + 1)
  have hT : 0 < T := by positivity
  have h2k_le_T : (2 : ℝ) ^ k ≤ T := by
    dsimp only [T]; rw [pow_succ]; linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ k by positivity]
  filter_upwards [ae_intervalIntegrable_polyCurve hq1 hT hH hHLp] with x hI
  let f : ℝ → ℂ := fun v ↦ H (fun i ↦ x i + v ^ (i.1 + 1))
  have hchange : ∀ r : ℝ, 0 < r →
      contPolyAvg d r H x = ((r : ℂ)⁻¹) * ∫ v in (0 : ℝ)..r, f v := fun r hr ↦ by
    have hsub := intervalIntegral.integral_comp_mul_left (f := f) (a := (0 : ℝ)) (b := 1) hr.ne'
    simp only [mul_zero, mul_one] at hsub
    rw [contPolyAvg_apply]
    simpa only [f, Complex.real_smul, Complex.ofReal_inv] using hsub
  have hI_sub : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ T → IntervalIntegrable f volume a b :=
    fun ha hab hb ↦ hI.mono_set (by
      rw [uIcc_of_le hab, uIcc_of_le hT.le]; exact Icc_subset_Icc ha hb)
  have hstep : ∀ j ∈ Finset.range (2 ^ l),
      ‖shortStepAvg d k l j H x‖ ≤
        (2 : ℝ) ^ (-(l : ℝ)) * ((2 : ℝ) ^ k)⁻¹ * (∫ v in (0 : ℝ)..T, ‖f v‖) +
        ((2 : ℝ) ^ k)⁻¹ * ∫ v in (shortLeft k l j)..(shortRight k l j), ‖f v‖ := fun j hj ↦ by
    rw [Finset.mem_range] at hj
    set s := shortLeft k l j; set t := shortRight k l j
    have hs0 : 0 < s := shortLeft_pos k l j
    have hst : s ≤ t := shortLeft_le_shortRight k l j
    have ht0 : 0 < t := shortRight_pos k l j
    have htT : t ≤ T := shortRight_le hlk hj
    have hdecomp : shortStepAvg d k l j H x =
        (((t : ℂ)⁻¹) - ((s : ℂ)⁻¹)) * (∫ v in (0 : ℝ)..s, f v) +
        ((t : ℂ)⁻¹) * (∫ v in s..t, f v) := by
      dsimp only [shortStepAvg]
      rw [hchange t ht0, hchange s hs0,
        ← intervalIntegral.integral_add_adjacent_intervals
          (hI_sub le_rfl hs0.le (hst.trans htT)) (hI_sub hs0.le hst htT)]
      ring
    rw [hdecomp]
    have hnorm1 : ‖(((t : ℂ)⁻¹) - ((s : ℂ)⁻¹)) * (∫ v in (0 : ℝ)..s, f v)‖ ≤
        (2 : ℝ) ^ (-(l : ℝ)) * ((2 : ℝ) ^ k)⁻¹ * ∫ v in (0 : ℝ)..T, ‖f v‖ := by
      rw [norm_mul]
      have hcoef : ‖((t : ℂ)⁻¹) - ((s : ℂ)⁻¹)‖ ≤ (2 : ℝ) ^ (-(l : ℝ)) * ((2 : ℝ) ^ k)⁻¹ := by
        rw [show ((t : ℂ)⁻¹) - ((s : ℂ)⁻¹) = (((t⁻¹ - s⁻¹ : ℝ) : ℂ)) by push_cast; rfl,
          Complex.norm_real, Real.norm_eq_abs, abs_sub_comm,
          abs_of_nonneg (sub_nonneg.mpr (inv_anti₀ hs0 hst)),
          show s⁻¹ - t⁻¹ = ((t - s) / t) * s⁻¹ by field_simp [hs0.ne', ht0.ne']]
        exact mul_le_mul (shortRatio_le hlk) (inv_anti₀ (by positivity) shortLeft_ge)
          (inv_nonneg.mpr hs0.le) (by positivity)
      have hint1 : ‖∫ v in (0 : ℝ)..s, f v‖ ≤ ∫ v in (0 : ℝ)..T, ‖f v‖ := by
        have hnn : 0 ≤ ∫ v in s..T, ‖f v‖ :=
          intervalIntegral.integral_nonneg (hst.trans htT) (fun v _ ↦ norm_nonneg (f v))
        calc ‖∫ v in (0 : ℝ)..s, f v‖
            ≤ ∫ v in (0 : ℝ)..s, ‖f v‖ := intervalIntegral.norm_integral_le_integral_norm hs0.le
          _ ≤ ∫ v in (0 : ℝ)..T, ‖f v‖ := by
              rw [← intervalIntegral.integral_add_adjacent_intervals
                (hI_sub le_rfl hs0.le (hst.trans htT)).norm
                (hI_sub hs0.le (hst.trans htT) le_rfl).norm]
              linarith
      exact mul_le_mul hcoef hint1 (norm_nonneg _) (by positivity)
    have hnorm2 : ‖((t : ℂ)⁻¹) * (∫ v in s..t, f v)‖ ≤
        ((2 : ℝ) ^ k)⁻¹ * ∫ v in s..t, ‖f v‖ := by
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg ht0.le]
      exact mul_le_mul (inv_anti₀ (by positivity) (shortLeft_ge.trans hst))
        (intervalIntegral.norm_integral_le_integral_norm hst) (norm_nonneg _) (by positivity)
    exact (norm_add_le _ _).trans (add_le_add hnorm1 hnorm2)
  have hsum_adj : ∀ N : ℕ, N ≤ 2 ^ l →
      ∑ j ∈ Finset.range N, ∫ v in (shortLeft k l j)..(shortRight k l j), ‖f v‖ =
        ∫ v in ((2 : ℝ) ^ k)..((2 : ℝ) ^ k + (N : ℝ) * (2 : ℝ) ^ (k - l)), ‖f v‖ := by
    intro N hN
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih (Nat.le_of_succ_le hN)]
      have hleft : shortLeft k l N = (2 : ℝ) ^ k + (N : ℝ) * (2 : ℝ) ^ (k - l) := by
        dsimp only [shortLeft]; push_cast; rfl
      have hright : shortRight k l N = (2 : ℝ) ^ k + ((N + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (k - l) := by
        dsimp only [shortRight]; push_cast; rfl
      rw [hleft, hright]
      have h1 : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ k + (N : ℝ) * (2 : ℝ) ^ (k - l) := by
        have : (0 : ℝ) ≤ (N : ℝ) * (2 : ℝ) ^ (k - l) := by positivity
        linarith
      have h2 : (2 : ℝ) ^ k + (N : ℝ) * (2 : ℝ) ^ (k - l) ≤
          (2 : ℝ) ^ k + ((N + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (k - l) := by
        rw [← hleft, ← hright]; exact shortLeft_le_shortRight k l N
      have h3 : (2 : ℝ) ^ k + ((N + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (k - l) ≤ T := by
        rw [← hright]; exact shortRight_le hlk hN
      exact intervalIntegral.integral_add_adjacent_intervals
        (hI_sub (by positivity) h1 (h2.trans h3)).norm (hI_sub (by positivity) h2 h3).norm
  have hsum_tail : ∑ j ∈ Finset.range (2 ^ l),
      ∫ v in (shortLeft k l j)..(shortRight k l j), ‖f v‖ ≤ ∫ v in (0 : ℝ)..T, ‖f v‖ := by
    rw [hsum_adj (2 ^ l) le_rfl]
    have htop : (2 : ℝ) ^ k + ((2 ^ l : ℕ) : ℝ) * (2 : ℝ) ^ (k - l) = T := by
      dsimp only [T]; push_cast
      rw [← pow_add, Nat.add_sub_of_le hlk, pow_succ, mul_two]
    rw [htop, ← intervalIntegral.integral_add_adjacent_intervals
      (hI_sub le_rfl (by positivity) h2k_le_T).norm
      (hI_sub (by positivity) h2k_le_T le_rfl).norm]
    have hnn : 0 ≤ ∫ v in (0 : ℝ)..((2 : ℝ) ^ k), ‖f v‖ :=
      intervalIntegral.integral_nonneg (by positivity) (fun v _ ↦ norm_nonneg (f v))
    linarith
  have hsum_le : ∑ j ∈ Finset.range (2 ^ l), ‖shortStepAvg d k l j H x‖ ≤
      4 * (T⁻¹ * ∫ v in (0 : ℝ)..T, ‖f v‖) := by
    calc ∑ j ∈ Finset.range (2 ^ l), ‖shortStepAvg d k l j H x‖
        ≤ ∑ j ∈ Finset.range (2 ^ l),
            ((2 : ℝ) ^ (-(l : ℝ)) * ((2 : ℝ) ^ k)⁻¹ * (∫ v in (0 : ℝ)..T, ‖f v‖) +
             ((2 : ℝ) ^ k)⁻¹ * ∫ v in (shortLeft k l j)..(shortRight k l j), ‖f v‖) :=
          Finset.sum_le_sum hstep
      _ = ((2 ^ l : ℕ) : ℝ) *
            ((2 : ℝ) ^ (-(l : ℝ)) * ((2 : ℝ) ^ k)⁻¹ * (∫ v in (0 : ℝ)..T, ‖f v‖)) +
          ((2 : ℝ) ^ k)⁻¹ *
            ∑ j ∈ Finset.range (2 ^ l), ∫ v in (shortLeft k l j)..(shortRight k l j), ‖f v‖ := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            ← Finset.mul_sum]
      _ ≤ ((2 : ℝ) ^ k)⁻¹ * (∫ v in (0 : ℝ)..T, ‖f v‖) +
          ((2 : ℝ) ^ k)⁻¹ * (∫ v in (0 : ℝ)..T, ‖f v‖) := by
          have hpow1 : ((2 ^ l : ℕ) : ℝ) * (2 : ℝ) ^ (-(l : ℝ)) = 1 := by
            push_cast; rw [← Real.rpow_natCast, ← Real.rpow_add two_pos]; simp
          rw [← mul_assoc, ← mul_assoc, hpow1, one_mul]
          exact add_le_add_right (mul_le_mul_of_nonneg_left hsum_tail (by positivity)) _
      _ = 4 * (T⁻¹ * ∫ v in (0 : ℝ)..T, ‖f v‖) := by
          dsimp only [T]; rw [pow_succ]; field_simp; ring
  have havg_eq : T⁻¹ * ∫ v in (0 : ℝ)..T, ‖f v‖ =
      ‖convAvg (contPolyMeasure d (k + 1)) (fun u ↦ (‖H u‖ : ℂ)) x‖ := by
    rw [convAvg_contPolyMeasure (F := fun u ↦ (‖H u‖ : ℂ))
        (Complex.continuous_ofReal.measurable.comp hH.norm) x, contPolyAvg_apply]
    have hsub := intervalIntegral.integral_comp_mul_left (f := fun v : ℝ ↦ ‖f v‖)
      (a := (0 : ℝ)) (b := 1) hT.ne'
    simp only [mul_zero, mul_one, smul_eq_mul] at hsub
    have hof : (∫ s in (0 : ℝ)..1,
          (‖H (fun j ↦ x j + ((2 : ℝ) ^ (k + 1) * s) ^ (j.1 + 1))‖ : ℂ)) =
        ((∫ s in (0 : ℝ)..1,
          ‖H (fun j ↦ x j + ((2 : ℝ) ^ (k + 1) * s) ^ (j.1 + 1))‖ : ℝ) : ℂ) :=
      intervalIntegral.integral_ofReal
    rw [hof, Complex.norm_real,
      Real.norm_of_nonneg (intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ norm_nonneg _)]
    exact hsub.symm
  rw [← havg_eq]
  exact (sqrt_sum_sq_le_sum _ _ fun _ _ ↦ norm_nonneg _).trans hsum_le

theorem exists_shortStep_gaussDiff_sq_lq_le {d : ℕ} (hd : 1 ≤ d)
    {q : ℝ} (hq1 : 1 < q) (hq2 : q ≠ 2) :
    ∃ M : ℝ, 0 < M ∧ ∀ (l K : ℕ) (m : ℤ) (g : (Fin d → ℝ) → ℂ), Measurable g →
      MemLp g (ENNReal.ofReal q) volume →
      eLpNorm (fun x ↦ Real.sqrt (∑ k ∈ Finset.Ico l (l + K), ∑ j ∈ Finset.range (2 ^ l),
          ‖shortStepAvg d k l j (gaussDiff d ((k : ℤ) + m) g) x‖ ^ 2))
        (ENNReal.ofReal q) volume ≤
        ENNReal.ofReal M * eLpNorm g (ENNReal.ofReal q) volume := by
  have hq0 : 0 < q := by linarith
  have hq_gt1 : (1 : ℝ≥0∞) < ENNReal.ofReal q := ENNReal.one_lt_ofReal.mpr hq1
  obtain ⟨Clp, hClp⟩ := exists_gaussDiff_sq_le (d := d) hq_gt1 ENNReal.ofReal_ne_top
  have hvec : ∃ Cv : ℝ≥0, ∀ (N : ℕ) (h : Fin N → (Fin d → ℝ) → ℂ),
      (∀ i, Measurable (h i)) → (∀ i, MemLp (h i) (ENNReal.ofReal q) volume) →
      eLpNorm (fun x ↦ Real.sqrt (∑ i : Fin N,
          ‖convAvg (contPolyMeasure d i.1) (h i) x‖ ^ 2))
        (ENNReal.ofReal q) volume ≤
        ENNReal.ofReal (Real.sqrt (Cv : ℝ)) *
          eLpNorm (fun x ↦ Real.sqrt (∑ i : Fin N, ‖h i x‖ ^ 2)) (ENNReal.ofReal q) volume := by
    rcases lt_or_gt_of_ne hq2 with hlt2 | hgt2
    · have hs1 : 1 < q / (2 - q) := by rw [one_lt_div (by linarith)]; linarith
      obtain ⟨Cmax, hmax⟩ := exists_contPolyMaximal_le hd
        (ENNReal.one_lt_ofReal.mpr hs1) ENNReal.ofReal_ne_top
      refine ⟨Cmax, fun N h hh_m hh_Lp ↦ ?_⟩
      exact @eLpNorm_sq_convAvg_le_of_convMax_lt_two d (contPolyMeasure d)
        (fun i ↦ isProbabilityMeasure_contPolyMeasure d i) q hq1 hlt2 Cmax
        (fun w hw ↦ by
          have heq : convMax (contPolyMeasure d) w = contPolyMaximal d w :=
            funext (convMax_contPolyMeasure hw)
          rw [heq]; exact hmax w hw) N h hh_m hh_Lp
    · have hs1 : 1 < q / (q - 2) := by rw [one_lt_div (by linarith)]; linarith
      obtain ⟨Cmax, hmax⟩ := exists_contPolyMaximal_le hd
        (ENNReal.one_lt_ofReal.mpr hs1) ENNReal.ofReal_ne_top
      refine ⟨Cmax, fun N h hh_m hh_Lp ↦ ?_⟩
      exact @eLpNorm_sq_convAvg_le_of_convMax_gt_two d (contPolyMeasure d)
        (fun i ↦ isProbabilityMeasure_contPolyMeasure d i) q hgt2 Cmax
        (fun w hw ↦ by
          have heq : convMax (contPolyMeasure d) w = contPolyMaximal d w :=
            funext (convMax_contPolyMeasure hw)
          rw [heq]; exact hmax w hw) N h hh_m hh_Lp
  obtain ⟨Cv, hCv⟩ := hvec
  set M : ℝ := 4 * Real.sqrt (Cv : ℝ) * (Clp : ℝ) + 1
  refine ⟨M, by dsimp only [M]; positivity, fun l K m g hg hgLp ↦ ?_⟩
  let h : Fin K → (Fin d → ℝ) → ℂ :=
    fun i u ↦ (‖gaussDiff d (((l + i.1 : ℕ) : ℤ) + m) g u‖ : ℂ)
  have hh_m : ∀ i, Measurable (h i) := fun i ↦
    Complex.continuous_ofReal.measurable.comp (measurable_gaussDiff _ hg).norm
  have hgd_Lp : ∀ i : Fin K, MemLp (gaussDiff d (((l + i.1 : ℕ) : ℤ) + m) g)
      (ENNReal.ofReal q) volume := fun i ↦
    memLp_iff.mpr (lt_of_le_of_lt
      (eLpNorm_gaussDiff_le _ hq_gt1.le ENNReal.ofReal_ne_top hg)
      (ENNReal.mul_lt_top ENNReal.ofNat_lt_top hgLp.eLpNorm_lt_top))
  have hh_Lp : ∀ i : Fin K, MemLp (h i) (ENNReal.ofReal q) volume := fun i ↦
    memLp_iff.mpr (by
      have heq : eLpNorm (h i) (ENNReal.ofReal q) volume =
          eLpNorm (gaussDiff d (((l + i.1 : ℕ) : ℤ) + m) g) (ENNReal.ofReal q) volume := by
        rw [eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.mpr hq0).ne' ENNReal.ofReal_ne_top
            (hh_m i).aestronglyMeasurable,
          eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.mpr hq0).ne' ENNReal.ofReal_ne_top
            (measurable_gaussDiff _ hg).aestronglyMeasurable,
          eLpNorm'_eq_lintegral_eNorm, eLpNorm'_eq_lintegral_eNorm]
        congr 1; refine lintegral_congr fun u ↦ ?_
        dsimp only [h]; rw [← ofReal_norm, ← ofReal_norm, Complex.norm_real,
          Real.norm_of_nonneg (norm_nonneg _)]
      rw [heq]; exact (hgd_Lp i).eLpNorm_lt_top)
  let hPad : Fin (l + K + 1) → (Fin d → ℝ) → ℂ := fun r u ↦
    if hr : l + 1 ≤ r.1 then h ⟨r.1 - (l + 1), by omega⟩ u else 0
  have hhPad_m : ∀ r, Measurable (hPad r) := fun r ↦ by
    dsimp only [hPad]; split_ifs with hr
    · exact hh_m ⟨r.1 - (l + 1), by omega⟩
    · exact measurable_const
  have hhPad_Lp : ∀ r, MemLp (hPad r) (ENNReal.ofReal q) volume := fun r ↦ by
    dsimp only [hPad]; split_ifs with hr
    · exact hh_Lp ⟨r.1 - (l + 1), by omega⟩
    · exact MemLp.zero
  have hpad_sum_avg : ∀ x : Fin d → ℝ,
      ∑ i : Fin K, ‖convAvg (contPolyMeasure d (l + i.1 + 1)) (h i) x‖ ^ 2 =
      ∑ r : Fin (l + K + 1), ‖convAvg (contPolyMeasure d r.1) (hPad r) x‖ ^ 2 := fun x ↦ by
    have hzero : ∀ r : Fin (l + K + 1), ¬ l + 1 ≤ r.1 →
        ‖convAvg (contPolyMeasure d r.1) (hPad r) x‖ ^ 2 = 0 := fun r hr ↦ by
      have h0 : hPad r = 0 := funext fun u ↦ by dsimp only [hPad]; split_ifs; rfl
      rw [h0, convAvg_zero, norm_zero, zero_pow two_ne_zero]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r : Fin (l + K + 1) ↦ l + 1 ≤ r.1)]
    have hrest : ∑ r ∈ Finset.univ.filter (fun r : Fin (l + K + 1) ↦ ¬ l + 1 ≤ r.1),
        ‖convAvg (contPolyMeasure d r.1) (hPad r) x‖ ^ 2 = 0 :=
      Finset.sum_eq_zero fun r hr ↦ hzero r (Finset.mem_filter.mp hr).2
    rw [hrest, add_zero]
    refine Finset.sum_nbij (fun i : Fin K ↦ ⟨l + i.1 + 1, by omega⟩) ?_ ?_ ?_ ?_
    · intro i _; rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, by dsimp only; omega⟩
    · intro a _ b _ hab; exact Fin.ext (by have := congrArg Fin.val hab; dsimp only at this; omega)
    · intro r hr; rw [Finset.mem_coe, Finset.mem_filter] at hr
      refine ⟨⟨r.1 - (l + 1), by omega⟩, Finset.mem_coe.mpr (Finset.mem_univ _),
        Fin.ext (by dsimp only; omega)⟩
    · intro i _
      have heq : hPad ⟨l + i.1 + 1, by omega⟩ = h i := funext fun u ↦ by
        dsimp only [hPad]; split_ifs with h1
        · congr 1; exact Fin.ext (by dsimp only; omega)
        · exact absurd (by omega) h1
      dsimp only; rw [heq]
  have hpad_sum_h : ∀ x : Fin d → ℝ,
      ∑ r : Fin (l + K + 1), ‖hPad r x‖ ^ 2 = ∑ i : Fin K, ‖h i x‖ ^ 2 := fun x ↦ by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r : Fin (l + K + 1) ↦ l + 1 ≤ r.1)]
    have hrest : ∑ r ∈ Finset.univ.filter (fun r : Fin (l + K + 1) ↦ ¬ l + 1 ≤ r.1),
        ‖hPad r x‖ ^ 2 = 0 := Finset.sum_eq_zero fun r hr ↦ by
      dsimp only [hPad]; split_ifs with h1
      · exact absurd h1 (Finset.mem_filter.mp hr).2
      · rw [norm_zero, zero_pow two_ne_zero]
    rw [hrest, add_zero]
    refine (Finset.sum_nbij (fun i : Fin K ↦ ⟨l + i.1 + 1, by omega⟩) ?_ ?_ ?_ ?_).symm
    · intro i _; rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, by dsimp only; omega⟩
    · intro a _ b _ hab; exact Fin.ext (by have := congrArg Fin.val hab; dsimp only at this; omega)
    · intro r hr; rw [Finset.mem_coe, Finset.mem_filter] at hr
      refine ⟨⟨r.1 - (l + 1), by omega⟩, Finset.mem_coe.mpr (Finset.mem_univ _),
        Fin.ext (by dsimp only; omega)⟩
    · intro i _; dsimp only [hPad]; split_ifs with h1
      · congr 2; exact congrArg (fun a ↦ h a x) (Fin.ext (by dsimp only; omega))
      · exact absurd (by omega) h1
  have hae_i : ∀ i : Fin K, ∀ᵐ x : Fin d → ℝ ∂volume,
      Real.sqrt (∑ j ∈ Finset.range (2 ^ l),
        ‖shortStepAvg d (l + i.1) l j (gaussDiff d (((l + i.1 : ℕ) : ℤ) + m) g) x‖ ^ 2) ≤
      4 * ‖convAvg (contPolyMeasure d (l + i.1 + 1)) (h i) x‖ := fun i ↦
    ae_sum_shortStepAvg_le (by omega) hq1 (measurable_gaussDiff _ hg) (hgd_Lp i)
  have hmeas_lhs : Measurable fun x ↦ Real.sqrt (∑ k ∈ Finset.Ico l (l + K),
      ∑ j ∈ Finset.range (2 ^ l), ‖shortStepAvg d k l j (gaussDiff d ((k : ℤ) + m) g) x‖ ^ 2) :=
    Real.continuous_sqrt.measurable.comp (Finset.measurable_sum _ fun k _ ↦
      Finset.measurable_sum _ fun j _ ↦
        (measurable_shortStepAvg d k l j (measurable_gaussDiff _ hg)).norm.pow_const 2)
  have hae_tot : ∀ᵐ x : Fin d → ℝ ∂volume,
      ‖Real.sqrt (∑ k ∈ Finset.Ico l (l + K), ∑ j ∈ Finset.range (2 ^ l),
          ‖shortStepAvg d k l j (gaussDiff d ((k : ℤ) + m) g) x‖ ^ 2)‖ₑ ≤
      ‖(4 : ℝ) * Real.sqrt (∑ i : Fin K,
          ‖convAvg (contPolyMeasure d (l + i.1 + 1)) (h i) x‖ ^ 2)‖ₑ := by
    filter_upwards [ae_all_iff.mpr hae_i] with x hx
    rw [← ofReal_norm, ← ofReal_norm, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.norm_of_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))]
    refine ENNReal.ofReal_le_ofReal ?_
    have hIco : ∑ k ∈ Finset.Ico l (l + K), ∑ j ∈ Finset.range (2 ^ l),
          ‖shortStepAvg d k l j (gaussDiff d ((k : ℤ) + m) g) x‖ ^ 2 =
        ∑ i : Fin K, ∑ j ∈ Finset.range (2 ^ l),
          ‖shortStepAvg d (l + i.1) l j (gaussDiff d (((l + i.1 : ℕ) : ℤ) + m) g) x‖ ^ 2 := by
      rw [Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ ∑ j ∈ Finset.range (2 ^ l),
        ‖shortStepAvg d (l + i) l j (gaussDiff d (((l + i : ℕ) : ℤ) + m) g) x‖ ^ 2)]
      refine (Finset.sum_nbij (fun i : ℕ ↦ l + i) ?_ ?_ ?_ ?_).symm
      · intro i hi; rw [Finset.mem_range] at hi; rw [Finset.mem_Ico]; omega
      · intro a _ b _ hab; dsimp only at hab; omega
      · intro k hk; rw [Finset.mem_coe, Finset.mem_Ico] at hk
        exact ⟨k - l, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by dsimp only; omega⟩
      · intro _ _; rfl
    rw [hIco]
    have hsq_le : ∑ i : Fin K, ∑ j ∈ Finset.range (2 ^ l),
          ‖shortStepAvg d (l + i.1) l j (gaussDiff d (((l + i.1 : ℕ) : ℤ) + m) g) x‖ ^ 2 ≤
        (4 : ℝ) ^ 2 * ∑ i : Fin K, ‖convAvg (contPolyMeasure d (l + i.1 + 1)) (h i) x‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hi := hx i
      rw [Real.sqrt_le_left (mul_nonneg (by norm_num) (norm_nonneg _)), mul_pow] at hi
      exact hi
    calc Real.sqrt (∑ i : Fin K, ∑ j ∈ Finset.range (2 ^ l),
            ‖shortStepAvg d (l + i.1) l j (gaussDiff d (((l + i.1 : ℕ) : ℤ) + m) g) x‖ ^ 2)
        ≤ Real.sqrt ((4 : ℝ) ^ 2 * ∑ i : Fin K,
            ‖convAvg (contPolyMeasure d (l + i.1 + 1)) (h i) x‖ ^ 2) := Real.sqrt_le_sqrt hsq_le
      _ = 4 * Real.sqrt (∑ i : Fin K, ‖convAvg (contPolyMeasure d (l + i.1 + 1)) (h i) x‖ ^ 2) := by
          rw [Real.sqrt_mul (sq_nonneg 4), Real.sqrt_sq (by norm_num)]
  let S : Finset ℤ := Finset.univ.image (fun i : Fin K ↦ ((l + i.1 : ℕ) : ℤ) + m)
  have hS_eq : ∀ x : Fin d → ℝ,
      ∑ i : Fin K, ‖h i x‖ ^ 2 = ∑ r ∈ S, ‖gaussDiff d r g x‖ ^ 2 := fun x ↦ by
    have hinj : Set.InjOn (fun i : Fin K ↦ ((l + i.1 : ℕ) : ℤ) + m)
        (Finset.univ : Finset (Fin K)) := by
      intro a _ b _ hab
      have h1 : ((l + a.1 : ℕ) : ℤ) = ((l + b.1 : ℕ) : ℤ) := add_right_cancel hab
      have h2 : l + a.1 = l + b.1 := Int.ofNat.inj h1
      exact Fin.ext (by omega)
    rw [Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [h]; rw [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
  calc eLpNorm (fun x ↦ Real.sqrt (∑ k ∈ Finset.Ico l (l + K), ∑ j ∈ Finset.range (2 ^ l),
          ‖shortStepAvg d k l j (gaussDiff d ((k : ℤ) + m) g) x‖ ^ 2))
        (ENNReal.ofReal q) volume
      ≤ eLpNorm (fun x ↦ (4 : ℝ) * Real.sqrt (∑ i : Fin K,
          ‖convAvg (contPolyMeasure d (l + i.1 + 1)) (h i) x‖ ^ 2))
        (ENNReal.ofReal q) volume :=
        eLpNorm_mono_eNorm_ae hmeas_lhs.aestronglyMeasurable hae_tot
    _ = ENNReal.ofReal 4 * eLpNorm (fun x ↦ Real.sqrt (∑ r : Fin (l + K + 1),
          ‖convAvg (contPolyMeasure d r.1) (hPad r) x‖ ^ 2))
        (ENNReal.ofReal q) volume := by
        simp_rw [hpad_sum_avg]
        have hsm : (fun x ↦ (4 : ℝ) * Real.sqrt (∑ r : Fin (l + K + 1),
            ‖convAvg (contPolyMeasure d r.1) (hPad r) x‖ ^ 2)) =
            (4 : ℝ) • fun x ↦ Real.sqrt (∑ r : Fin (l + K + 1),
            ‖convAvg (contPolyMeasure d r.1) (hPad r) x‖ ^ 2) := rfl
        rw [hsm, eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg (by norm_num)]
    _ ≤ ENNReal.ofReal 4 * (ENNReal.ofReal (Real.sqrt (Cv : ℝ)) *
          eLpNorm (fun x ↦ Real.sqrt (∑ r : Fin (l + K + 1), ‖hPad r x‖ ^ 2))
            (ENNReal.ofReal q) volume) :=
        mul_le_mul_right (hCv (l + K + 1) hPad hhPad_m hhPad_Lp) _
    _ ≤ ENNReal.ofReal 4 * (ENNReal.ofReal (Real.sqrt (Cv : ℝ)) *
          ((Clp : ℝ≥0∞) * eLpNorm g (ENNReal.ofReal q) volume)) := by
        simp_rw [hpad_sum_h, hS_eq]
        exact mul_le_mul_right (mul_le_mul_right (hClp S g hg hgLp) _) _
    _ = ENNReal.ofReal (4 * Real.sqrt (Cv : ℝ) * (Clp : ℝ)) *
          eLpNorm g (ENNReal.ofReal q) volume := by
        rw [← ENNReal.ofReal_coe_nnreal, ← mul_assoc, ← mul_assoc,
          ← ENNReal.ofReal_mul (by norm_num),
          ← ENNReal.ofReal_mul (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))]
    _ ≤ ENNReal.ofReal M * eLpNorm g (ENNReal.ofReal q) volume :=
        mul_le_mul_left (ENNReal.ofReal_le_ofReal (by dsimp only [M]; linarith)) _

/-! ### 2. Joint $L^2$ Multiplier Square-Sum Decay and $L^2$ Piece Bound -/

private noncomputable def freqSum (d : ℕ) (r : ℤ) (ξ : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, anisoScaleZ i r * |ξ i|

private lemma freqSum_nonneg (d : ℕ) (r : ℤ) (ξ : Fin d → ℝ) : 0 ≤ freqSum d r ξ :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg (anisoScaleZ_pos i r).le (abs_nonneg _)

private lemma anisoScaleZ_le_of_le {d : ℕ} (i : Fin d) {r₁ r₂ : ℤ} (h : r₁ ≤ r₂) :
    anisoScaleZ i r₁ ≤ anisoScaleZ i r₂ := by
  rw [anisoScaleZ_def, anisoScaleZ_def]
  exact zpow_le_zpow_right₀ (by norm_num) (mul_le_mul_of_nonneg_right h (by positivity))

private lemma mul_freqSum_le_of_le {d : ℕ} {r₁ r₂ : ℤ} (h : r₁ ≤ r₂) (ξ : Fin d → ℝ) :
    (2 : ℝ) ^ (r₂ - r₁) * freqSum d r₁ ξ ≤ freqSum d r₂ ξ := by
  rw [freqSum, freqSum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  rw [anisoScaleZ_def, anisoScaleZ_def]
  rw [← zpow_add₀ two_ne_zero]
  refine zpow_le_zpow_right₀ (by norm_num) ?_
  have hi : (1 : ℤ) ≤ ((i.1 + 1 : ℕ) : ℤ) := by omega
  nlinarith

private lemma norm_gaussDiffMult_eq_sub (d : ℕ) (r : ℤ) (ξ : Fin d → ℝ) :
    ‖gaussDiffMult d r ξ‖ =
      Real.exp (-Real.pi * ∑ i : Fin d, (anisoScaleZ i (r - 1) * ξ i) ^ 2) -
      Real.exp (-Real.pi * ∑ i : Fin d, (anisoScaleZ i r * ξ i) ^ 2) := by
  have hreal : gaussDiffMult d r ξ =
      ((Real.exp (-Real.pi * ∑ i : Fin d, (anisoScaleZ i (r - 1) * ξ i) ^ 2) -
        Real.exp (-Real.pi * ∑ i : Fin d, (anisoScaleZ i r * ξ i) ^ 2) : ℝ) : ℂ) := by
    rw [gaussDiffMult_apply]; exact (Complex.ofReal_sub _ _).symm
  have hQmono : ∑ i : Fin d, (anisoScaleZ i (r - 1) * ξ i) ^ 2 ≤
      ∑ i : Fin d, (anisoScaleZ i r * ξ i) ^ 2 := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [mul_pow, mul_pow]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (anisoScaleZ_pos _ _).le (anisoScaleZ_le_of_le i (by omega)) 2)
      (sq_nonneg _)
  rw [hreal, Complex.norm_real,
    Real.norm_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])))]

private lemma exists_shortStep_gaussDiff_sq_sum_le {d : ℕ} (hd : 1 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (l K : ℕ) (m : ℤ) (ξ : Fin d → ℝ),
      ∑ k ∈ Finset.Ico l (l + K), ∑ j ∈ Finset.range (2 ^ l),
        ‖shortStepMult d k l j ξ * gaussDiffMult d ((k : ℤ) + m) ξ‖ ^ 2 ≤
        C * (2 : ℝ) ^ (-(l : ℝ)) * ((2 : ℝ) ^ (-(1 / (d : ℝ)))) ^ shortGap d l m := by
  obtain ⟨Cosc, hCosc, hdec⟩ := exists_poly_stdExp_integral_decay d hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  set C₁ : ℝ := 2 * Real.pi * (d : ℝ) * (2 : ℝ) ^ d
  have hC₁_pos : 0 < C₁ := by dsimp only [C₁]; positivity
  set C : ℝ := max (max (C₁ ^ 2) (16 * (d : ℝ) / Real.pi)) (max (4 * Real.pi) (4 * Cosc ^ 2))
  have hC_pos : 0 < C := lt_of_lt_of_le (by positivity) ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨C, hC_pos, fun l K m ξ ↦ ?_⟩
  have hfreq_def : ∀ r : ℤ, freqSum d r ξ = ∑ i : Fin d, anisoScaleZ i r * |ξ i| := fun _ ↦ rfl
  have hpoly_dec : ∀ r : ℝ, 0 ≤ r →
      ‖contPolyMult d r ξ‖ ≤
        Cosc * (1 + ∑ i : Fin d, r ^ (i.1 + 1) * |ξ i|) ^ (-(1 / (d : ℝ))) := fun r hr ↦ by
    let c : Fin d → ℝ := fun i ↦ r ^ (i.1 + 1) * ξ i
    have heq : contPolyMult d r ξ =
        ∫ s in (0 : ℝ)..1, CircleMethod.stdExp (∑ i : Fin d, c i * s ^ (i.1 + 1)) := by
      rw [contPolyMult_apply]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [CircleMethod.stdExp_def]; congr 1; congr 1; congr 1
      exact Finset.sum_congr rfl fun i _ ↦ by dsimp only [c]; rw [mul_pow]; ring
    have hsum_c : ∑ i : Fin d, |c i| = ∑ i : Fin d, r ^ (i.1 + 1) * |ξ i| :=
      Finset.sum_congr rfl fun i _ ↦ by
        dsimp only [c]; rw [abs_mul, abs_of_nonneg (pow_nonneg hr _)]
    rw [heq, ← hsum_c]; exact hdec c
  have h2l_inv : ((2 ^ l : ℕ) : ℝ) * (2 : ℝ) ^ (-(l : ℝ)) = 1 := by
    push_cast; rw [← Real.rpow_natCast, ← Real.rpow_add two_pos]; simp
  have hSk_B1 : ∀ k : ℕ, l ≤ k →
      ∑ j ∈ Finset.range (2 ^ l), ‖shortStepMult d k l j ξ‖ ^ 2 ≤ 4 * (2 : ℝ) ^ (-(l : ℝ)) := by
    intro k hlk
    calc ∑ j ∈ Finset.range (2 ^ l), ‖shortStepMult d k l j ξ‖ ^ 2
        ≤ ∑ _j ∈ Finset.range (2 ^ l), (2 * (2 : ℝ) ^ (-(l : ℝ))) ^ 2 :=
          Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ (norm_nonneg _)
            ((norm_contPolyMult_sub_le_ratio d (shortLeft_pos k l j)
              (shortLeft_le_shortRight k l j) ξ).trans
              (mul_le_mul_of_nonneg_left (shortRatio_le hlk) zero_le_two)) 2
      _ = ((2 ^ l : ℕ) : ℝ) * (4 * ((2 : ℝ) ^ (-(l : ℝ))) ^ 2) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_pow]; norm_num
      _ = 4 * (2 : ℝ) ^ (-(l : ℝ)) := by
          rw [sq]; linear_combination 4 * (2 : ℝ) ^ (-(l : ℝ)) * h2l_inv
  have hSk_B2 : ∀ k : ℕ, l ≤ k →
      ∑ j ∈ Finset.range (2 ^ l), ‖shortStepMult d k l j ξ‖ ^ 2 ≤
        C₁ ^ 2 * (2 : ℝ) ^ (-(l : ℝ)) * freqSum d (k : ℤ) ξ ^ 2 := by
    intro k hlk
    have hterm : ∀ j ∈ Finset.range (2 ^ l),
        ‖shortStepMult d k l j ξ‖ ≤ C₁ * (2 : ℝ) ^ (-(l : ℝ)) * freqSum d (k : ℤ) ξ := by
      intro j hj; rw [Finset.mem_range] at hj
      have hsum_le : ∑ i : Fin d, ((i.1 + 1 : ℕ) : ℝ) * shortRight k l j ^ (i.1 + 1) * |ξ i| ≤
          (d : ℝ) * (2 : ℝ) ^ d * freqSum d (k : ℤ) ξ := by
        rw [hfreq_def, Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hi_le : ((i.1 + 1 : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast i.2
        have hpow_le : shortRight k l j ^ (i.1 + 1) ≤ (2 : ℝ) ^ d * anisoScaleZ i (k : ℤ) := by
          have h1 : shortRight k l j ^ (i.1 + 1) ≤ ((2 : ℝ) ^ (k + 1)) ^ (i.1 + 1) :=
            pow_le_pow_left₀ (shortRight_pos k l j).le (shortRight_le hlk hj) _
          have h2 : ((2 : ℝ) ^ (k + 1)) ^ (i.1 + 1) =
              (2 : ℝ) ^ (i.1 + 1) * anisoScaleZ i (k : ℤ) := by
            rw [anisoScaleZ_def]
            rw [← pow_mul, ← zpow_natCast (2 : ℝ) ((k + 1) * (i.1 + 1)),
              ← zpow_natCast (2 : ℝ) (i.1 + 1), ← zpow_add₀ two_ne_zero]
            congr 1; push_cast; ring
          exact h1.trans (h2.le.trans (mul_le_mul_of_nonneg_right
            (pow_le_pow_right₀ (by norm_num) i.2) (anisoScaleZ_pos i k).le))
        calc ((i.1 + 1 : ℕ) : ℝ) * shortRight k l j ^ (i.1 + 1) * |ξ i|
            ≤ (d : ℝ) * ((2 : ℝ) ^ d * anisoScaleZ i (k : ℤ)) * |ξ i| :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul hi_le hpow_le (pow_nonneg (shortRight_pos k l j).le _) hd_pos.le)
                (abs_nonneg _)
          _ = (d : ℝ) * (2 : ℝ) ^ d * (anisoScaleZ i (k : ℤ) * |ξ i|) := by ring
      calc ‖shortStepMult d k l j ξ‖
          ≤ 2 * Real.pi * (2 : ℝ) ^ (-(l : ℝ)) *
              ((d : ℝ) * (2 : ℝ) ^ d * freqSum d (k : ℤ) ξ) :=
            (norm_contPolyMult_sub_le_small d (shortLeft_pos k l j)
              (shortLeft_le_shortRight k l j) ξ).trans
              (mul_le_mul (mul_le_mul_of_nonneg_left (shortRatio_le hlk) (by positivity))
                hsum_le (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
                  (pow_nonneg (shortRight_pos k l j).le _)) (abs_nonneg _)) (by positivity))
        _ = C₁ * (2 : ℝ) ^ (-(l : ℝ)) * freqSum d (k : ℤ) ξ := by dsimp only [C₁]; ring
    calc ∑ j ∈ Finset.range (2 ^ l), ‖shortStepMult d k l j ξ‖ ^ 2
        ≤ ∑ _j ∈ Finset.range (2 ^ l),
            (C₁ * (2 : ℝ) ^ (-(l : ℝ)) * freqSum d (k : ℤ) ξ) ^ 2 :=
          Finset.sum_le_sum fun j hj ↦ pow_le_pow_left₀ (norm_nonneg _) (hterm j hj) 2
      _ = ((2 ^ l : ℕ) : ℝ) *
            (C₁ ^ 2 * ((2 : ℝ) ^ (-(l : ℝ))) ^ 2 * freqSum d (k : ℤ) ξ ^ 2) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_pow, mul_pow]
      _ = C₁ ^ 2 * (2 : ℝ) ^ (-(l : ℝ)) * freqSum d (k : ℤ) ξ ^ 2 := by
          rw [sq]
          linear_combination C₁ ^ 2 * (2 : ℝ) ^ (-(l : ℝ)) * freqSum d (k : ℤ) ξ ^ 2 * h2l_inv
  have hSk_B3 : ∀ k : ℕ,
      ∑ j ∈ Finset.range (2 ^ l), ‖shortStepMult d k l j ξ‖ ^ 2 ≤
        4 * Cosc ^ 2 * (2 : ℝ) ^ (l : ℝ) *
          (1 + freqSum d (k : ℤ) ξ) ^ (-(2 / (d : ℝ))) := fun k ↦ by
    have hbound_r : ∀ r : ℝ, (2 : ℝ) ^ k ≤ r →
        ‖contPolyMult d r ξ‖ ≤ Cosc * (1 + freqSum d (k : ℤ) ξ) ^ (-(1 / (d : ℝ))) :=
      fun r hr ↦ by
        have hsum_ge : freqSum d (k : ℤ) ξ ≤ ∑ i : Fin d, r ^ (i.1 + 1) * |ξ i| := by
          rw [hfreq_def]
          refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          have hsc : anisoScaleZ i (k : ℤ) = ((2 : ℝ) ^ k) ^ (i.1 + 1) := by
            rw [anisoScaleZ_def, ← zpow_natCast ((2 : ℝ) ^ k), ← zpow_natCast (2 : ℝ) k,
              ← zpow_mul]
          rw [hsc]; exact pow_le_pow_left₀ (by positivity) hr _
        exact (hpoly_dec r (le_trans (by positivity) hr)).trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos (by linarith [freqSum_nonneg d (k : ℤ) ξ])
            (by linarith) (neg_nonpos.mpr (by positivity))) hCosc.le)
    calc ∑ j ∈ Finset.range (2 ^ l), ‖shortStepMult d k l j ξ‖ ^ 2
        ≤ ∑ _j ∈ Finset.range (2 ^ l),
            (2 * Cosc * (1 + freqSum d (k : ℤ) ξ) ^ (-(1 / (d : ℝ)))) ^ 2 :=
          Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ (norm_nonneg _)
            ((norm_sub_le _ _).trans (by
              have h1 := hbound_r (shortRight k l j)
                (shortLeft_ge.trans (shortLeft_le_shortRight k l j))
              have h2 := hbound_r (shortLeft k l j) shortLeft_ge; linarith)) 2
      _ = ((2 ^ l : ℕ) : ℝ) * (4 * Cosc ^ 2 *
            ((1 + freqSum d (k : ℤ) ξ) ^ (-(1 / (d : ℝ)))) ^ 2) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_pow, mul_pow]; norm_num
      _ = 4 * Cosc ^ 2 * (2 : ℝ) ^ (l : ℝ) *
            (1 + freqSum d (k : ℤ) ξ) ^ (-(2 / (d : ℝ))) := by
          have hrp : ((1 + freqSum d (k : ℤ) ξ) ^ (-(1 / (d : ℝ)))) ^ 2 =
              (1 + freqSum d (k : ℤ) ξ) ^ (-(2 / (d : ℝ))) := by
            rw [← Real.rpow_natCast,
              ← Real.rpow_mul (by linarith [freqSum_nonneg d (k : ℤ) ξ])]
            congr 1; push_cast; ring
          rw [hrp]; push_cast; rw [Real.rpow_natCast]; ring
  have h2pow_le : ∀ n : ℕ, (2 : ℝ) ^ (-(n : ℝ)) ≤ ((2 : ℝ) ^ (-(1 / (d : ℝ)))) ^ n := fun n ↦ by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(1 / (d : ℝ)))), ← Real.rpow_mul (by norm_num)]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) ?_
    have hle : (1 / (d : ℝ)) * (n : ℝ) ≤ (n : ℝ) := by
      calc (1 / (d : ℝ)) * (n : ℝ) ≤ 1 * (n : ℝ) :=
            mul_le_mul_of_nonneg_right (div_le_one_of_le₀ hd1 hd_pos.le) (Nat.cast_nonneg n)
        _ = (n : ℝ) := one_mul _
    linarith
  have hC4 : (4 : ℝ) ≤ C :=
    (show (4 : ℝ) ≤ 4 * Real.pi by nlinarith [Real.pi_gt_three]).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  have hpt : ∀ k : ℕ, l ≤ k →
      (∑ j ∈ Finset.range (2 ^ l), ‖shortStepMult d k l j ξ‖ ^ 2) *
          ‖gaussDiffMult d ((k : ℤ) + m) ξ‖ ≤
        C * (2 : ℝ) ^ (-(l : ℝ)) * ((2 : ℝ) ^ (-(1 / (d : ℝ)))) ^ shortGap d l m := by
    intro k hlk
    have hpsi1 : ‖gaussDiffMult d ((k : ℤ) + m) ξ‖ ≤ 1 := norm_gaussDiffMult_le_one d _ ξ
    have hSk_nn : 0 ≤ ∑ j ∈ Finset.range (2 ^ l), ‖shortStepMult d k l j ξ‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    by_cases hm0 : 0 ≤ m
    · lift m to ℕ using hm0
      rw [show shortGap d l (m : ℤ) = m by simp [shortGap]]
      by_cases ha : freqSum d (k : ℤ) ξ ≤ (2 : ℝ) ^ (-((m : ℝ) / 2))
      · have hsq : freqSum d (k : ℤ) ξ ^ 2 ≤ (2 : ℝ) ^ (-(m : ℝ)) :=
          (pow_le_pow_left₀ (freqSum_nonneg d _ ξ) ha 2).trans_eq (by
            rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]; congr 1; push_cast; ring)
        calc (∑ j ∈ Finset.range (2 ^ l), ‖shortStepMult d k l j ξ‖ ^ 2) *
              ‖gaussDiffMult d ((k : ℤ) + (m : ℤ)) ξ‖
            ≤ (∑ j ∈ Finset.range (2 ^ l), ‖shortStepMult d k l j ξ‖ ^ 2) * 1 :=
              mul_le_mul_of_nonneg_left hpsi1 hSk_nn
          _ ≤ C₁ ^ 2 * (2 : ℝ) ^ (-(l : ℝ)) * (2 : ℝ) ^ (-(m : ℝ)) := by
              rw [mul_one]
              exact (hSk_B2 k hlk).trans (mul_le_mul_of_nonneg_left hsq (by positivity))
          _ ≤ C * (2 : ℝ) ^ (-(l : ℝ)) * ((2 : ℝ) ^ (-(1 / (d : ℝ)))) ^ m :=
              mul_le_mul (mul_le_mul_of_nonneg_right
                ((le_max_left _ _).trans (le_max_left _ _)) (by positivity))
                (h2pow_le m) (by positivity) (by positivity)
      · rcases Nat.eq_zero_or_pos m with rfl | hm_pos
        · simp only [Nat.cast_zero, pow_zero, mul_one]
          exact (mul_le_mul (hSk_B1 k hlk) hpsi1 (norm_nonneg _) (by positivity)).trans
            (by rw [mul_one]; exact mul_le_mul_of_nonneg_right hC4 (by positivity))
        · push Not at ha
          have hscale : (2 : ℝ) ^ ((m : ℝ) / 2 - 1) ≤ freqSum d ((k : ℤ) + (m : ℤ) - 1) ξ := by
            have h1 := mul_freqSum_le_of_le (by omega : (k : ℤ) ≤ (k : ℤ) + (m : ℤ) - 1) ξ
            have hexp : (2 : ℝ) ^ (((k : ℤ) + (m : ℤ) - 1) - (k : ℤ)) =
                (2 : ℝ) ^ ((m : ℝ) - 1) := by
              rw [show (k : ℤ) + (m : ℤ) - 1 - (k : ℤ) = (m : ℤ) - 1 by ring, ← Real.rpow_intCast]
              push_cast; rfl
            rw [hexp] at h1
            calc (2 : ℝ) ^ ((m : ℝ) / 2 - 1)
                = (2 : ℝ) ^ ((m : ℝ) - 1) * (2 : ℝ) ^ (-((m : ℝ) / 2)) := by
                  rw [← Real.rpow_add two_pos]; congr 1; ring
              _ ≤ (2 : ℝ) ^ ((m : ℝ) - 1) * freqSum d (k : ℤ) ξ :=
                  mul_le_mul_of_nonneg_left ha.le (by positivity)
              _ ≤ freqSum d ((k : ℤ) + (m : ℤ) - 1) ξ := h1
          set Q : ℝ := ∑ i : Fin d, (anisoScaleZ i ((k : ℤ) + (m : ℤ) - 1) * ξ i) ^ 2
          have hcs : freqSum d ((k : ℤ) + (m : ℤ) - 1) ξ ^ 2 ≤ (d : ℝ) * Q := by
            rw [hfreq_def]
            have hsq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d))
              (fun _ ↦ (1 : ℝ)) (fun i ↦ anisoScaleZ i ((k : ℤ) + (m : ℤ) - 1) * |ξ i|)
            simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, mul_one] at hsq
            refine hsq.trans_eq ?_
            congr 1; exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_pow, sq_abs, ← mul_pow]
          have hQ_ge : (2 : ℝ) ^ ((m : ℝ) - 2) / (d : ℝ) ≤ Q := by
            rw [div_le_iff₀ hd_pos, mul_comm]
            calc (2 : ℝ) ^ ((m : ℝ) - 2)
                = ((2 : ℝ) ^ ((m : ℝ) / 2 - 1)) ^ 2 := by
                  rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]; congr 1; push_cast; ring
              _ ≤ freqSum d ((k : ℤ) + (m : ℤ) - 1) ξ ^ 2 :=
                  pow_le_pow_left₀ (by positivity) hscale 2
              _ ≤ (d : ℝ) * Q := hcs
          have hQ_pos : 0 < Q := lt_of_lt_of_le (by positivity) hQ_ge
          have hpsi_le : ‖gaussDiffMult d ((k : ℤ) + (m : ℤ)) ξ‖ ≤
              4 * (d : ℝ) / Real.pi * (2 : ℝ) ^ (-(m : ℝ)) := by
            rw [norm_gaussDiffMult_eq_sub]
            have hexp_le : Real.exp (-Real.pi * Q) ≤ (Real.pi * Q)⁻¹ := by
              rw [show -Real.pi * Q = -(Real.pi * Q) by ring, Real.exp_neg,
                inv_le_inv₀ (Real.exp_pos _) (mul_pos Real.pi_pos hQ_pos)]
              linarith [Real.add_one_le_exp (Real.pi * Q)]
            have h2m : (2 : ℝ) ^ ((m : ℝ) - 2) = (2 : ℝ) ^ (m : ℝ) / 4 := by
              rw [Real.rpow_sub two_pos]; norm_num
            have h2m_ne : (2 : ℝ) ^ (m : ℝ) ≠ 0 := (Real.rpow_pos_of_pos two_pos (m : ℝ)).ne'
            calc Real.exp (-Real.pi * Q) -
                    Real.exp (-Real.pi * ∑ i : Fin d, (anisoScaleZ i ((k : ℤ) + (m : ℤ)) * ξ i) ^ 2)
                ≤ Real.exp (-Real.pi * Q) := sub_le_self _ (Real.exp_nonneg _)
              _ ≤ (Real.pi * Q)⁻¹ := hexp_le
              _ ≤ (Real.pi * ((2 : ℝ) ^ ((m : ℝ) - 2) / (d : ℝ)))⁻¹ :=
                  inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left hQ_ge Real.pi_pos.le)
              _ = 4 * (d : ℝ) / Real.pi * (2 : ℝ) ^ (-(m : ℝ)) := by
                  rw [h2m, Real.rpow_neg two_pos.le]
                  field_simp [Real.pi_pos.ne', hd_pos.ne', h2m_ne]
          calc (∑ j ∈ Finset.range (2 ^ l), ‖shortStepMult d k l j ξ‖ ^ 2) *
                ‖gaussDiffMult d ((k : ℤ) + (m : ℤ)) ξ‖
              ≤ (4 * (2 : ℝ) ^ (-(l : ℝ))) * (4 * (d : ℝ) / Real.pi * (2 : ℝ) ^ (-(m : ℝ))) :=
                mul_le_mul (hSk_B1 k hlk) hpsi_le (norm_nonneg _) (by positivity)
            _ = (16 * (d : ℝ) / Real.pi) * (2 : ℝ) ^ (-(l : ℝ)) * (2 : ℝ) ^ (-(m : ℝ)) := by ring
            _ ≤ C * (2 : ℝ) ^ (-(l : ℝ)) * ((2 : ℝ) ^ (-(1 / (d : ℝ)))) ^ m :=
                mul_le_mul (mul_le_mul_of_nonneg_right
                  ((le_max_right _ _).trans (le_max_left _ _)) (by positivity))
                  (h2pow_le m) (by positivity) (by positivity)
    · push Not at hm0
      by_cases hmid : -((d * l : ℕ) : ℤ) ≤ m
      · rw [show shortGap d l m = 0 by unfold shortGap; split_ifs <;> omega, pow_zero, mul_one]
        exact (mul_le_mul (hSk_B1 k hlk) hpsi1 (norm_nonneg _) (by positivity)).trans
          (by rw [mul_one]; exact mul_le_mul_of_nonneg_right hC4 (by positivity))
      · push Not at hmid
        set n : ℕ := m.natAbs; set t : ℕ := n - d * l
        rw [show shortGap d l m = t by unfold shortGap; split_ifs <;> omega]
        have hn_eq : (n : ℝ) = (d : ℝ) * (l : ℝ) + (t : ℝ) := by
          have : n = d * l + t := by omega
          exact_mod_cast this
        by_cases ha : freqSum d (k : ℤ) ξ ≤ (2 : ℝ) ^ ((n : ℝ) - (t : ℝ) / 2)
        · have ha_shift : freqSum d ((k : ℤ) + m) ξ ≤ (2 : ℝ) ^ (-((t : ℝ) / 2)) := by
            have h1 := mul_freqSum_le_of_le (by omega : (k : ℤ) + m ≤ (k : ℤ)) ξ
            have hexp : (2 : ℝ) ^ ((k : ℤ) - ((k : ℤ) + m)) = (2 : ℝ) ^ (n : ℝ) := by
              rw [show (k : ℤ) - ((k : ℤ) + m) = (n : ℤ) by omega, ← Real.rpow_intCast]
              push_cast; rfl
            rw [hexp] at h1
            have hdiv : freqSum d ((k : ℤ) + m) ξ ≤
                freqSum d (k : ℤ) ξ / (2 : ℝ) ^ (n : ℝ) :=
              (le_div_iff₀ (by positivity)).mpr (by rwa [mul_comm])
            calc freqSum d ((k : ℤ) + m) ξ
                ≤ (2 : ℝ) ^ ((n : ℝ) - (t : ℝ) / 2) / (2 : ℝ) ^ (n : ℝ) :=
                  hdiv.trans (div_le_div_of_nonneg_right ha (by positivity))
              _ = (2 : ℝ) ^ (-((t : ℝ) / 2)) := by
                  rw [← Real.rpow_sub two_pos]; congr 1; ring
          have hpsi_le : ‖gaussDiffMult d ((k : ℤ) + m) ξ‖ ≤ Real.pi * (2 : ℝ) ^ (-(t : ℝ)) := by
            set Q : ℝ := ∑ i : Fin d, (anisoScaleZ i ((k : ℤ) + m) * ξ i) ^ 2
            have hQ_le : Q ≤ freqSum d ((k : ℤ) + m) ξ ^ 2 := by
              rw [hfreq_def]
              have h1 := Finset.sum_le_sum (s := Finset.univ)
                (f := fun i : Fin d ↦ (anisoScaleZ i ((k : ℤ) + m) * |ξ i|) ^ 2)
                (g := fun i : Fin d ↦ (anisoScaleZ i ((k : ℤ) + m) * |ξ i|) *
                    ∑ j : Fin d, anisoScaleZ j ((k : ℤ) + m) * |ξ j|) fun i _ ↦ by
                have hnn : ∀ j : Fin d, 0 ≤ anisoScaleZ j ((k : ℤ) + m) * |ξ j| :=
                  fun j ↦ mul_nonneg (anisoScaleZ_pos _ _).le (abs_nonneg _)
                rw [sq]
                exact mul_le_mul_of_nonneg_left
                  (Finset.single_le_sum (fun j _ ↦ hnn j) (Finset.mem_univ i)) (hnn i)
              rw [← Finset.sum_mul, ← sq] at h1
              simpa only [Q, mul_pow, sq_abs] using h1
            rw [norm_gaussDiffMult_eq_sub]
            have hexp1 : Real.exp (-Real.pi *
                ∑ i : Fin d, (anisoScaleZ i ((k : ℤ) + m - 1) * ξ i) ^ 2) ≤ 1 := by
              rw [Real.exp_le_one_iff]
              have : 0 ≤ ∑ i : Fin d, (anisoScaleZ i ((k : ℤ) + m - 1) * ξ i) ^ 2 :=
                Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
              nlinarith [Real.pi_pos]
            calc Real.exp (-Real.pi * ∑ i : Fin d, (anisoScaleZ i ((k : ℤ) + m - 1) * ξ i) ^ 2) -
                    Real.exp (-Real.pi * Q)
                ≤ 1 - Real.exp (-Real.pi * Q) := by linarith
              _ ≤ Real.pi * Q := by linarith [Real.add_one_le_exp (-Real.pi * Q)]
              _ ≤ Real.pi * freqSum d ((k : ℤ) + m) ξ ^ 2 :=
                  mul_le_mul_of_nonneg_left hQ_le Real.pi_pos.le
              _ ≤ Real.pi * ((2 : ℝ) ^ (-((t : ℝ) / 2))) ^ 2 :=
                  mul_le_mul_of_nonneg_left
                    (pow_le_pow_left₀ (freqSum_nonneg d _ ξ) ha_shift 2) Real.pi_pos.le
              _ = Real.pi * (2 : ℝ) ^ (-(t : ℝ)) := by
                  congr 1; rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]
                  congr 1; push_cast; ring
          calc (∑ j ∈ Finset.range (2 ^ l), ‖shortStepMult d k l j ξ‖ ^ 2) *
                ‖gaussDiffMult d ((k : ℤ) + m) ξ‖
              ≤ (4 * (2 : ℝ) ^ (-(l : ℝ))) * (Real.pi * (2 : ℝ) ^ (-(t : ℝ))) :=
                mul_le_mul (hSk_B1 k hlk) hpsi_le (norm_nonneg _) (by positivity)
            _ = (4 * Real.pi) * (2 : ℝ) ^ (-(l : ℝ)) * (2 : ℝ) ^ (-(t : ℝ)) := by ring
            _ ≤ C * (2 : ℝ) ^ (-(l : ℝ)) * ((2 : ℝ) ^ (-(1 / (d : ℝ)))) ^ t :=
                mul_le_mul (mul_le_mul_of_nonneg_right
                  ((le_max_left _ _).trans (le_max_right _ _)) (by positivity))
                  (h2pow_le t) (by positivity) (by positivity)
        · push Not at ha
          have hrp : (1 + freqSum d (k : ℤ) ξ) ^ (-(2 / (d : ℝ))) ≤
              (2 : ℝ) ^ (-2 * (l : ℝ)) * ((2 : ℝ) ^ (-(1 / (d : ℝ)))) ^ t := by
            calc (1 + freqSum d (k : ℤ) ξ) ^ (-(2 / (d : ℝ)))
                ≤ ((2 : ℝ) ^ ((n : ℝ) - (t : ℝ) / 2)) ^ (-(2 / (d : ℝ))) :=
                  Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith)
                    (neg_nonpos.mpr (by positivity))
              _ = (2 : ℝ) ^ (((n : ℝ) - (t : ℝ) / 2) * (-(2 / (d : ℝ)))) :=
                  (Real.rpow_mul two_pos.le _ _).symm
              _ = (2 : ℝ) ^ (-2 * (l : ℝ) + (-(1 / (d : ℝ))) * (t : ℝ)) := by
                  congr 1; rw [hn_eq]; field_simp [hd_pos.ne']; ring
              _ = (2 : ℝ) ^ (-2 * (l : ℝ)) * ((2 : ℝ) ^ (-(1 / (d : ℝ)))) ^ t := by
                  rw [Real.rpow_add two_pos, ← Real.rpow_natCast ((2 : ℝ) ^ (-(1 / (d : ℝ)))),
                    ← Real.rpow_mul two_pos.le]
          have h2l_eq : (2 : ℝ) ^ (l : ℝ) * (2 : ℝ) ^ (-2 * (l : ℝ)) = (2 : ℝ) ^ (-(l : ℝ)) := by
            rw [← Real.rpow_add two_pos]; congr 1; ring
          calc (∑ j ∈ Finset.range (2 ^ l), ‖shortStepMult d k l j ξ‖ ^ 2) *
                ‖gaussDiffMult d ((k : ℤ) + m) ξ‖
              ≤ (∑ j ∈ Finset.range (2 ^ l), ‖shortStepMult d k l j ξ‖ ^ 2) * 1 :=
                mul_le_mul_of_nonneg_left hpsi1 hSk_nn
            _ ≤ 4 * Cosc ^ 2 * (2 : ℝ) ^ (l : ℝ) *
                  ((2 : ℝ) ^ (-2 * (l : ℝ)) * ((2 : ℝ) ^ (-(1 / (d : ℝ)))) ^ t) := by
                rw [mul_one]
                exact (hSk_B3 k).trans (mul_le_mul_of_nonneg_left hrp (by positivity))
            _ = (4 * Cosc ^ 2) * (2 : ℝ) ^ (-(l : ℝ)) * ((2 : ℝ) ^ (-(1 / (d : ℝ)))) ^ t := by
                rw [mul_assoc (4 * Cosc ^ 2), ← mul_assoc ((2 : ℝ) ^ (l : ℝ)), h2l_eq]; ring
            _ ≤ C * (2 : ℝ) ^ (-(l : ℝ)) * ((2 : ℝ) ^ (-(1 / (d : ℝ)))) ^ t :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _))
                    (by positivity)) (by positivity)
  have hsum_psi : ∑ k ∈ Finset.Ico l (l + K), ‖gaussDiffMult d ((k : ℤ) + m) ξ‖ ≤ 1 := by
    have hshift : ∑ k ∈ Finset.Ico l (l + K), ‖gaussDiffMult d ((k : ℤ) + m) ξ‖ =
        ∑ i ∈ Finset.range K, ‖gaussDiffMult d ((i : ℤ) + ((l : ℤ) + m)) ξ‖ := by
      refine (Finset.sum_nbij (fun i : ℕ ↦ l + i) ?_ ?_ ?_ ?_).symm
      · intro i hi; rw [Finset.mem_range] at hi; rw [Finset.mem_Ico]; omega
      · intro a _ b _ hab; dsimp only at hab; omega
      · intro k hk; rw [Finset.mem_coe, Finset.mem_Ico] at hk
        exact ⟨k - l, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by dsimp only; omega⟩
      · intro i _; push_cast; congr 2; ring
    rw [hshift]; exact sum_norm_gaussDiffMult_le_one d K ((l : ℤ) + m) ξ
  calc ∑ k ∈ Finset.Ico l (l + K), ∑ j ∈ Finset.range (2 ^ l),
          ‖shortStepMult d k l j ξ * gaussDiffMult d ((k : ℤ) + m) ξ‖ ^ 2
      = ∑ k ∈ Finset.Ico l (l + K),
          ((∑ j ∈ Finset.range (2 ^ l), ‖shortStepMult d k l j ξ‖ ^ 2) *
            ‖gaussDiffMult d ((k : ℤ) + m) ξ‖) * ‖gaussDiffMult d ((k : ℤ) + m) ξ‖ := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [mul_assoc, ← sq, Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [norm_mul, mul_pow]
    _ ≤ ∑ k ∈ Finset.Ico l (l + K),
          (C * (2 : ℝ) ^ (-(l : ℝ)) * ((2 : ℝ) ^ (-(1 / (d : ℝ)))) ^ shortGap d l m) *
            ‖gaussDiffMult d ((k : ℤ) + m) ξ‖ :=
        Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_right
          (hpt k (Finset.mem_Ico.mp hk).1) (norm_nonneg _)
    _ = (C * (2 : ℝ) ^ (-(l : ℝ)) * ((2 : ℝ) ^ (-(1 / (d : ℝ)))) ^ shortGap d l m) *
          ∑ k ∈ Finset.Ico l (l + K), ‖gaussDiffMult d ((k : ℤ) + m) ξ‖ :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ C * (2 : ℝ) ^ (-(l : ℝ)) * ((2 : ℝ) ^ (-(1 / (d : ℝ)))) ^ shortGap d l m :=
        mul_le_of_le_one_right (by positivity) hsum_psi

private lemma shortStepAvg_gaussDiff_add_ae {d k l j : ℕ} (r : ℤ)
    {p₀ p₁ : ℝ≥0∞} (hp₀ : 1 ≤ p₀) (hp₀t : p₀ ≠ ⊤) (hp₁ : 1 ≤ p₁) (hp₁t : p₁ ≠ ⊤)
    {g₁ g₂ : (Fin d → ℝ) → ℂ} (hg₁ : Measurable g₁) (hg₂ : Measurable g₂)
    (hL₁ : MemLp g₁ p₀ volume) (hL₂ : MemLp g₂ p₁ volume) :
    ∀ᵐ x : Fin d → ℝ ∂volume,
      shortStepAvg d k l j (gaussDiff d r (g₁ + g₂)) x =
        shortStepAvg d k l j (gaussDiff d r g₁) x + shortStepAvg d k l j (gaussDiff d r g₂) x := by
  have hp₀0 : p₀ ≠ 0 := (zero_lt_one.trans_le hp₀).ne'
  have hgd_add : ∀ᵐ u : Fin d → ℝ,
      gaussDiff d r (g₁ + g₂) u = gaussDiff d r g₁ u + gaussDiff d r g₂ u := by
    have h1 := anisoGaussAvgZ_add_ae_of_memLp d (r - 1) hp₀ hp₀t hp₁ hp₁t hg₁ hg₂ hL₁ hL₂
    have h2 := anisoGaussAvgZ_add_ae_of_memLp d r hp₀ hp₀t hp₁ hp₁t hg₁ hg₂ hL₁ hL₂
    filter_upwards [h1, h2] with u hu1 hu2
    simp only [gaussDiff_apply, Pi.add_apply] at hu1 hu2 ⊢
    rw [hu1, hu2]; ring
  have hgd₁_Lp : MemLp (gaussDiff d r g₁) p₀ volume :=
    memLp_iff.mpr (lt_of_le_of_lt (eLpNorm_gaussDiff_le r hp₀ hp₀t hg₁)
      (ENNReal.mul_lt_top ENNReal.ofNat_lt_top hL₁.eLpNorm_lt_top))
  have hgd₂_Lp : MemLp (gaussDiff d r g₂) p₁ volume :=
    memLp_iff.mpr (lt_of_le_of_lt (eLpNorm_gaussDiff_le r hp₁ hp₁t hg₂)
      (ENNReal.mul_lt_top ENNReal.ofNat_lt_top hL₂.eLpNorm_lt_top))
  have hdiff0_m : Measurable (gaussDiff d r (g₁ + g₂) - (gaussDiff d r g₁ + gaussDiff d r g₂)) :=
    (measurable_gaussDiff r (hg₁.add hg₂)).sub
      ((measurable_gaussDiff r hg₁).add (measurable_gaussDiff r hg₂))
  have h0 : eLpNorm (gaussDiff d r (g₁ + g₂) - (gaussDiff d r g₁ + gaussDiff d r g₂))
      p₀ volume = 0 := by
    rw [eLpNorm_eq_zero_iff hp₀0]
    filter_upwards [hgd_add] with u hu
    simp only [Pi.sub_apply, Pi.add_apply, Pi.zero_apply, hu, sub_self]
  have hcpa : ∀ t : ℝ, ∀ᵐ x : Fin d → ℝ,
      contPolyAvg d t (gaussDiff d r (g₁ + g₂)) x =
        contPolyAvg d t (gaussDiff d r g₁) x + contPolyAvg d t (gaussDiff d r g₂) x := fun t ↦ by
    have hdiff0 : eLpNorm (contPolyAvg d t
        (gaussDiff d r (g₁ + g₂) - (gaussDiff d r g₁ + gaussDiff d r g₂))) p₀ volume = 0 := by
      have hle := eLpNorm_contPolyAvg_le d t hp₀ hp₀t hdiff0_m
      rw [h0] at hle; exact le_antisymm hle zero_le
    have hzero := (eLpNorm_eq_zero_iff hp₀0).mp hdiff0
    have hlin1 := contPolyAvg_add_ae d t hp₀ hp₀t hp₀ hp₀t hdiff0_m (measurable_gaussDiff r hg₁)
      (memLp_iff.mpr (by rw [h0]; exact ENNReal.zero_lt_top)) hgd₁_Lp
    have hlin2 := contPolyAvg_add_ae d t hp₀ hp₀t hp₁ hp₁t
      (hdiff0_m.add (measurable_gaussDiff r hg₁))
      (measurable_gaussDiff r hg₂)
      ((memLp_iff.mpr (by rw [h0]; exact ENNReal.zero_lt_top)).add hgd₁_Lp) hgd₂_Lp
    have hsum_eq : (gaussDiff d r (g₁ + g₂) - (gaussDiff d r g₁ + gaussDiff d r g₂) +
        gaussDiff d r g₁) + gaussDiff d r g₂ = gaussDiff d r (g₁ + g₂) := by
      ext u; simp only [Pi.add_apply, Pi.sub_apply]; ring
    filter_upwards [hzero, hlin1, hlin2] with x hx0 hxl1 hxl2
    rw [hsum_eq] at hxl2
    simp only [Pi.add_apply, Pi.zero_apply] at hxl1 hxl2 hx0
    rw [hxl2, hxl1, hx0, zero_add]
  filter_upwards [hcpa (shortRight k l j), hcpa (shortLeft k l j)] with x h1 h2
  dsimp only [shortStepAvg]; rw [h1, h2]; ring

theorem exists_shortStep_gaussDiff_sq_two_le {d : ℕ} (hd : 1 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (l K : ℕ) (m : ℤ) (F : (Fin d → ℝ) → ℂ), Measurable F → MemLp F 2 volume →
      eLpNorm (fun x ↦ Real.sqrt (∑ k ∈ Finset.Ico l (l + K), ∑ j ∈ Finset.range (2 ^ l),
          ‖shortStepAvg d k l j (gaussDiff d ((k : ℤ) + m) F) x‖ ^ 2)) 2 volume ≤
        ENNReal.ofReal (Real.sqrt (C * (2 : ℝ) ^ (-(l : ℝ)) *
          ((2 : ℝ) ^ (-(1 / (d : ℝ)))) ^ shortGap d l m)) * eLpNorm F 2 volume := by
  obtain ⟨C₀, hC₀, hsum⟩ := exists_shortStep_gaussDiff_sq_sum_le hd
  refine ⟨C₀, hC₀, fun l K m F hF hFLp ↦ ?_⟩
  set B : ℝ := C₀ * (2 : ℝ) ^ (-(l : ℝ)) * ((2 : ℝ) ^ (-(1 / (d : ℝ)))) ^ shortGap d l m
  have hB : 0 ≤ B := by positivity
  set N : ℕ := K * 2 ^ l
  let kIdx : Fin N → ℕ := fun a ↦ l + a.1 / 2 ^ l
  let jIdx : Fin N → ℕ := fun a ↦ a.1 % 2 ^ l
  let piece : Fin N → ((Fin d → ℝ) → ℂ) → (Fin d → ℝ) → ℂ :=
    fun a g x ↦ shortStepAvg d (kIdx a) l (jIdx a) (gaussDiff d (((kIdx a : ℕ) : ℤ) + m) g) x
  let S : ((Fin d → ℝ) → ℂ) → (Fin d → ℝ) → ℝ :=
    fun g x ↦ Real.sqrt (∑ a : Fin N, ‖piece a g x‖ ^ 2)
  have hS_eq : ∀ g x,
      Real.sqrt (∑ k ∈ Finset.Ico l (l + K), ∑ j ∈ Finset.range (2 ^ l),
        ‖shortStepAvg d k l j (gaussDiff d ((k : ℤ) + m) g) x‖ ^ 2) = S g x := fun g x ↦ by
    dsimp only [S, piece, kIdx, jIdx]; rw [flat_sum_sq_eq (l := l) (K := K)]
  simp_rw [hS_eq]
  have hpiece_m : ∀ (a : Fin N) {g : (Fin d → ℝ) → ℂ}, Measurable g → Measurable (piece a g) :=
    fun a {_} hg ↦ measurable_shortStepAvg d _ _ _ (measurable_gaussDiff _ hg)
  have hS_smooth : ∀ G : (Fin d → ℝ) → ℂ, Continuous G → Integrable G volume →
      Integrable (contFourier G) volume →
      eLpNorm (S G) 2 volume ≤ ENNReal.ofReal (Real.sqrt B) * eLpNorm G 2 volume := by
    intro G hGc hGi hGfi
    let mm : Fin N → (Fin d → ℝ) → ℂ := fun a ξ ↦
      shortStepMult d (kIdx a) l (jIdx a) ξ * gaussDiffMult d (((kIdx a : ℕ) : ℤ) + m) ξ
    have hmm_m : ∀ a : Fin N, Measurable (mm a) := fun a ↦ by
      simp only [mm, gaussDiffMult_apply]
      exact (((continuous_contPolyMult d _).sub (continuous_contPolyMult d _)).mul
        ((continuous_anisoGaussMultZ d _).sub (continuous_anisoGaussMultZ d _))).measurable
    have hmm_sum : ∀ ξ : Fin d → ℝ, ∑ a : Fin N, ‖mm a ξ‖ ^ 2 ≤ B := fun ξ ↦ by
      dsimp only [mm, kIdx, jIdx]
      rw [← flat_sum_sq_eq (l := l) (K := K) (f := fun k j ↦
        ‖shortStepMult d k l j ξ * gaussDiffMult d ((k : ℤ) + m) ξ‖ ^ 2)]
      exact hsum l K m ξ
    have hcm_eq : ∀ (a : Fin N) (x : Fin d → ℝ), contMult (mm a) G x = piece a G x := by
      intro a x
      set r : ℤ := ((kIdx a : ℕ) : ℤ) + m
      let H : (Fin d → ℝ) → ℂ := gaussDiff d r G
      have hH_eq : H = fun y ↦ anisoGaussAvgZ d (r - 1) G y - anisoGaussAvgZ d r G y :=
        funext (gaussDiff_apply d r G)
      have hMG : ∀ y : Fin d → ℝ, ‖G y‖ ≤ ∫ ξ : Fin d → ℝ, ‖contFourier G ξ‖ := fun y ↦ by
        rw [← contFourierInv_contFourier_eq hGc hGi hGfi y]
        calc ‖contFourierInv (contFourier G) y‖
            = ‖∫ ξ : Fin d → ℝ, contFourier G ξ * Complex.exp (2 * Real.pi * Complex.I *
                ∑ i : Fin d, (y i : ℂ) * (ξ i : ℂ))‖ := rfl
          _ ≤ ∫ ξ : Fin d → ℝ, ‖contFourier G ξ * Complex.exp (2 * Real.pi * Complex.I *
                ∑ i : Fin d, (y i : ℂ) * (ξ i : ℂ))‖ := norm_integral_le_integral_norm _
          _ = ∫ ξ : Fin d → ℝ, ‖contFourier G ξ‖ := integral_congr_ae (ae_of_all _ fun ξ ↦ by
              have h1 := norm_exp_pi_I_sum 2 y ξ
              norm_num at h1; dsimp only; rw [norm_mul, h1, mul_one])
      set MG : ℝ := ∫ ξ : Fin d → ℝ, ‖contFourier G ξ‖
      have hga_cont : ∀ s : ℤ, Continuous (anisoGaussAvgZ d s G) := fun s ↦
        continuous_of_dominated (bound := fun y : Fin d → ℝ ↦ anisoGaussKernelZ d s y * MG)
          (fun _ ↦ ((Complex.continuous_ofReal.comp (continuous_anisoGaussKernelZ d s)).mul
            (hGc.comp (continuous_const.add continuous_id))).aestronglyMeasurable)
          (fun _ ↦ ae_of_all _ fun u ↦ by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (anisoGaussKernelZ_nonneg d s u)]
            exact mul_le_mul_of_nonneg_left (hMG _) (anisoGaussKernelZ_nonneg d s u))
          ((integrable_anisoGaussKernelZ d s).mul_const MG)
          (ae_of_all _ fun _ ↦ continuous_const.mul (hGc.comp (continuous_id.add continuous_const)))
      have hga_int : ∀ s : ℤ, Integrable (anisoGaussAvgZ d s G) volume := fun s ↦ by
        refine ⟨(hga_cont s).aestronglyMeasurable, ?_⟩
        rw [HasFiniteIntegral]
        have hle := lintegral_enorm_anisoGaussAvgZ_rpow_le d s le_rfl hGc.measurable
        simp only [ENNReal.rpow_one] at hle
        exact lt_of_le_of_lt hle hGi.2
      have hH_cont : Continuous H := hH_eq.symm ▸ (hga_cont (r - 1)).sub (hga_cont r)
      have hH_int : Integrable H volume := hH_eq.symm ▸ (hga_int (r - 1)).sub (hga_int r)
      have hH_cf : ∀ ξ : Fin d → ℝ, contFourier H ξ = gaussDiffMult d r ξ * contFourier G ξ := by
        intro ξ
        have hgi : ∀ s : ℤ, Integrable (fun y : Fin d → ℝ ↦ anisoGaussAvgZ d s G y *
            Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin d, (y i : ℂ) * (ξ i : ℂ))) volume :=
          fun s ↦ (hga_int s).norm.mono'
            ((hga_cont s).aestronglyMeasurable.mul (by fun_prop : Continuous fun y : Fin d → ℝ ↦
              Complex.exp (-2 * Real.pi * Complex.I *
                ∑ i : Fin d, (y i : ℂ) * (ξ i : ℂ))).aestronglyMeasurable)
            (ae_of_all _ fun y ↦ by
              have h1 := norm_exp_pi_I_sum (-2) y ξ; norm_num at h1
              rw [norm_mul, show (-2 : ℂ) * Real.pi * Complex.I *
                  ∑ i : Fin d, (y i : ℂ) * (ξ i : ℂ) =
                -(2 * Real.pi * Complex.I * ∑ i : Fin d, (y i : ℂ) * (ξ i : ℂ)) by ring,
                h1, mul_one])
        have hsub : contFourier H ξ =
            contFourier (anisoGaussAvgZ d (r - 1) G) ξ - contFourier (anisoGaussAvgZ d r G) ξ := by
          change (∫ y : Fin d → ℝ,
              H y *
                Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin d, (y i : ℂ) * (ξ i : ℂ))) =
            (∫ y : Fin d → ℝ, anisoGaussAvgZ d (r - 1) G y *
                Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin d, (y i : ℂ) * (ξ i : ℂ))) -
            (∫ y : Fin d → ℝ, anisoGaussAvgZ d r G y *
                Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin d, (y i : ℂ) * (ξ i : ℂ)))
          simp_rw [hH_eq]
          exact (integral_congr_ae (ae_of_all _ fun y ↦ sub_mul _ _ _)).trans
            (integral_sub (hgi (r - 1)) (hgi r))
        rw [hsub, contFourier_anisoGaussAvgZ (r - 1) hGi ξ, contFourier_anisoGaussAvgZ r hGi ξ,
          gaussDiffMult_apply, sub_mul]
      have hH_fint : Integrable (contFourier H) volume :=
        hGfi.norm.mono' (continuous_contFourier hH_int).aestronglyMeasurable
          (ae_of_all _ fun ξ ↦ by
            rw [hH_cf ξ, norm_mul]
            exact mul_le_of_le_one_left (norm_nonneg _) (norm_gaussDiffMult_le_one d r ξ))
      have hexp_c : Continuous fun ξ : Fin d → ℝ ↦
          Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ)) := by
        fun_prop
      have hint_t : ∀ t : ℝ, Integrable (fun ξ ↦ contPolyMult d t ξ * contFourier H ξ *
          Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ))) volume :=
        fun t ↦ hH_fint.norm.mono'
          (((continuous_contPolyMult d t).aestronglyMeasurable.mul
            hH_fint.aestronglyMeasurable).mul hexp_c.aestronglyMeasurable)
          (ae_of_all _ fun ξ ↦ by
            have hn := norm_exp_pi_I_sum 2 x ξ
            norm_num at hn; rw [norm_mul, norm_mul, hn, mul_one]
            exact mul_le_of_le_one_left (norm_nonneg _) (norm_contPolyMult_le_one d t ξ))
      have hsub_cm : contMult (mm a) G x =
          contMult (contPolyMult d (shortRight (kIdx a) l (jIdx a))) H x -
            contMult (contPolyMult d (shortLeft (kIdx a) l (jIdx a))) H x := by
        change (∫ ξ : Fin d → ℝ,
            (contPolyMult d (shortRight (kIdx a) l (jIdx a)) ξ -
              contPolyMult d (shortLeft (kIdx a) l (jIdx a)) ξ) *
              gaussDiffMult d r ξ * contFourier G ξ *
              Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ))) =
          (∫ ξ : Fin d → ℝ, contPolyMult d (shortRight (kIdx a) l (jIdx a)) ξ * contFourier H ξ *
              Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ))) -
          (∫ ξ : Fin d → ℝ, contPolyMult d (shortLeft (kIdx a) l (jIdx a)) ξ * contFourier H ξ *
              Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ)))
        refine (integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)).trans
          (integral_sub (hint_t _) (hint_t _))
        rw [hH_cf ξ]; ring
      rw [hsub_cm, contMult_contPolyMult_eq_contPolyAvg _ hH_cont hH_int hH_fint x,
        contMult_contPolyMult_eq_contPolyAvg _ hH_cont hH_int hH_fint x]; rfl
    have hbd := eLpNorm_sq_contMult_two_le mm hmm_m hB hmm_sum hGc hGi hGfi
    simpa only [S, hcm_eq] using hbd
  refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
  have hscale_ne : (ENNReal.ofReal (Real.sqrt B) + 4 * (N : ℝ≥0∞) + 1) ≠ 0 := by positivity
  have hscale_top : (ENNReal.ofReal (Real.sqrt B) + 4 * (N : ℝ≥0∞) + 1) ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,
      ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.natCast_ne_top N)⟩, ENNReal.one_ne_top⟩
  set ε : ℝ≥0∞ := (δ : ℝ≥0∞) / (ENNReal.ofReal (Real.sqrt B) + 4 * (N : ℝ≥0∞) + 1)
  have hε : ε ≠ 0 := (ENNReal.div_pos (ENNReal.coe_pos.mpr hδ).ne' hscale_top).ne'
  obtain ⟨G, hGc, hGi, hGfi, hFG⟩ :=
    exists_smooth_fourier_approx (by norm_num : (1 : ℝ≥0∞) < 2) ENNReal.ofNat_ne_top hFLp hε
  have hG_Lp : MemLp G 2 volume :=
    memLp_of_continuous_integrable_fourier hGc hGi hGfi (by norm_num)
  have hae : ∀ a : Fin N, ∀ᵐ x : Fin d → ℝ, piece a F x = piece a (F - G) x + piece a G x := by
    intro a
    have h := shortStepAvg_gaussDiff_add_ae (k := kIdx a) (l := l) (j := jIdx a)
      (((kIdx a : ℕ) : ℤ) + m) (by norm_num) ENNReal.ofNat_ne_top (by norm_num) ENNReal.ofNat_ne_top
      (hF.sub hGc.measurable) hGc.measurable (hFLp.sub hG_Lp) hG_Lp
    have heq : (F - G) + G = F := by ext u; simp
    filter_upwards [h] with x hx; rwa [heq] at hx
  have htri : eLpNorm (S F) 2 volume ≤ eLpNorm (S (F - G)) 2 volume + eLpNorm (S G) 2 volume := by
    have hae_all : ∀ᵐ x : Fin d → ℝ,
        S F x = Real.sqrt (∑ a : Fin N, ‖piece a (F - G) x + piece a G x‖ ^ 2) := by
      filter_upwards [ae_all_iff.mpr hae] with x hx
      dsimp only [S]; congr 1; exact Finset.sum_congr rfl fun a _ ↦ by rw [hx a]
    rw [eLpNorm_congr_ae hae_all]
    exact eLpNorm_sq_add_le (by norm_num) (fun a ↦ hpiece_m a (hF.sub hGc.measurable))
      (fun a ↦ hpiece_m a hGc.measurable)
  have herr : eLpNorm (S (F - G)) 2 volume ≤ 4 * (N : ℝ≥0∞) * eLpNorm (F - G) 2 volume := by
    calc eLpNorm (S (F - G)) 2 volume
        ≤ ∑ a : Fin N, eLpNorm (piece a (F - G)) 2 volume :=
          eLpNorm_sqrt_sum_le_sum (by norm_num) Finset.univ (fun a ↦ piece a (F - G))
            (fun a ↦ hpiece_m a (hF.sub hGc.measurable))
      _ ≤ ∑ _a : Fin N, (4 * eLpNorm (F - G) 2 volume) := Finset.sum_le_sum fun a _ ↦ by
          calc eLpNorm (piece a (F - G)) 2 volume
              ≤ eLpNorm (contPolyAvg d (shortRight (kIdx a) l (jIdx a))
                  (gaussDiff d (((kIdx a : ℕ) : ℤ) + m) (F - G))) 2 volume +
                eLpNorm (contPolyAvg d (shortLeft (kIdx a) l (jIdx a))
                  (gaussDiff d (((kIdx a : ℕ) : ℤ) + m) (F - G))) 2 volume :=
                eLpNorm_sub_le (by norm_num)
            _ ≤ eLpNorm (gaussDiff d (((kIdx a : ℕ) : ℤ) + m) (F - G)) 2 volume +
                eLpNorm (gaussDiff d (((kIdx a : ℕ) : ℤ) + m) (F - G)) 2 volume :=
                add_le_add (eLpNorm_contPolyAvg_le d _ (by norm_num) ENNReal.ofNat_ne_top
                    (measurable_gaussDiff _ (hF.sub hGc.measurable)))
                  (eLpNorm_contPolyAvg_le d _ (by norm_num) ENNReal.ofNat_ne_top
                    (measurable_gaussDiff _ (hF.sub hGc.measurable)))
            _ = 2 * eLpNorm (gaussDiff d (((kIdx a : ℕ) : ℤ) + m) (F - G)) 2 volume :=
                (two_mul _).symm
            _ ≤ 2 * (2 * eLpNorm (F - G) 2 volume) :=
                mul_le_mul_right (eLpNorm_gaussDiff_le _ (by norm_num) ENNReal.ofNat_ne_top
                  (hF.sub hGc.measurable)) 2
            _ = 4 * eLpNorm (F - G) 2 volume := by rw [← mul_assoc]; norm_num
      _ = 4 * (N : ℝ≥0∞) * eLpNorm (F - G) 2 volume := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hG_le : eLpNorm G 2 volume ≤ eLpNorm F 2 volume + eLpNorm (F - G) 2 volume := by
    have heq : G = F + (-(F - G)) := by ext u; simp
    calc eLpNorm G 2 volume = eLpNorm (F + (-(F - G))) 2 volume :=
          congrArg (fun u ↦ eLpNorm u 2 volume) heq
      _ ≤ eLpNorm F 2 volume + eLpNorm (-(F - G)) 2 volume := eLpNorm_add_le (by norm_num)
      _ = eLpNorm F 2 volume + eLpNorm (F - G) 2 volume := by rw [eLpNorm_neg]
  have hmul_eps : (ENNReal.ofReal (Real.sqrt B) + 4 * (N : ℝ≥0∞)) * ε ≤ (δ : ℝ≥0∞) :=
    (mul_le_mul_left le_self_add ε).trans_eq (ENNReal.mul_div_cancel hscale_ne hscale_top)
  calc eLpNorm (S F) 2 volume
      ≤ eLpNorm (S (F - G)) 2 volume + eLpNorm (S G) 2 volume := htri
    _ ≤ 4 * (N : ℝ≥0∞) * ε + ENNReal.ofReal (Real.sqrt B) * (eLpNorm F 2 volume + ε) :=
        add_le_add (herr.trans (mul_le_mul_right hFG _))
          ((hS_smooth G hGc hGi hGfi).trans
            (mul_le_mul_right (hG_le.trans (add_le_add_right hFG _)) _))
    _ = ENNReal.ofReal (Real.sqrt B) * eLpNorm F 2 volume +
          (ENNReal.ofReal (Real.sqrt B) + 4 * (N : ℝ≥0∞)) * ε := by rw [mul_add]; ring
    _ ≤ ENNReal.ofReal (Real.sqrt B) * eLpNorm F 2 volume + (δ : ℝ≥0∞) :=
        add_le_add_right hmul_eps _

/-! ### 3. Piece-by-Piece Interpolation Across All $1 < p < \infty$ -/

theorem shortStep_gaussDiff_piece_subadd {d l K : ℕ} (m : ℤ)
    {p₀ p₁ : ℝ} (hp₀ : 1 < p₀) (hp₁ : 1 < p₁) {g₁ g₂ : (Fin d → ℝ) → ℂ}
    (hg₁ : Measurable g₁) (hg₂ : Measurable g₂)
    (hL₁ : MemLp g₁ (ENNReal.ofReal p₀) volume) (hL₂ : MemLp g₂ (ENNReal.ofReal p₁) volume) :
    (fun x ↦ ENNReal.ofReal (Real.sqrt (∑ k ∈ Finset.Ico l (l + K), ∑ j ∈ Finset.range (2 ^ l),
        ‖shortStepAvg d k l j (gaussDiff d ((k : ℤ) + m) (g₁ + g₂)) x‖ ^ 2))) ≤ᵐ[volume]
    (fun x ↦ ENNReal.ofReal (Real.sqrt (∑ k ∈ Finset.Ico l (l + K), ∑ j ∈ Finset.range (2 ^ l),
        ‖shortStepAvg d k l j (gaussDiff d ((k : ℤ) + m) g₁) x‖ ^ 2))) +
    (fun x ↦ ENNReal.ofReal (Real.sqrt (∑ k ∈ Finset.Ico l (l + K), ∑ j ∈ Finset.range (2 ^ l),
        ‖shortStepAvg d k l j (gaussDiff d ((k : ℤ) + m) g₂) x‖ ^ 2))) := by
  set N : ℕ := K * 2 ^ l
  let kIdx : Fin N → ℕ := fun a ↦ l + a.1 / 2 ^ l
  let jIdx : Fin N → ℕ := fun a ↦ a.1 % 2 ^ l
  have hae_a : ∀ a : Fin N, ∀ᵐ x : Fin d → ℝ,
      shortStepAvg d (kIdx a) l (jIdx a) (gaussDiff d (((kIdx a : ℕ) : ℤ) + m) (g₁ + g₂)) x =
      shortStepAvg d (kIdx a) l (jIdx a) (gaussDiff d (((kIdx a : ℕ) : ℤ) + m) g₁) x +
      shortStepAvg d (kIdx a) l (jIdx a) (gaussDiff d (((kIdx a : ℕ) : ℤ) + m) g₂) x := fun a ↦
    shortStepAvg_gaussDiff_add_ae _ (ENNReal.one_lt_ofReal.mpr hp₀).le ENNReal.ofReal_ne_top
      (ENNReal.one_lt_ofReal.mpr hp₁).le ENNReal.ofReal_ne_top hg₁ hg₂ hL₁ hL₂
  filter_upwards [ae_all_iff.mpr hae_a] with x hx
  rw [Pi.add_apply, ← ENNReal.ofReal_add (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [flat_sum_sq_eq (l := l) (K := K), flat_sum_sq_eq (l := l) (K := K),
    flat_sum_sq_eq (l := l) (K := K)]
  let u : Fin N → ℂ := fun a ↦
    shortStepAvg d (kIdx a) l (jIdx a) (gaussDiff d (((kIdx a : ℕ) : ℤ) + m) g₁) x
  let v : Fin N → ℂ := fun a ↦
    shortStepAvg d (kIdx a) l (jIdx a) (gaussDiff d (((kIdx a : ℕ) : ℤ) + m) g₂) x
  have hsum : ∑ a : Fin N,
        ‖shortStepAvg d (kIdx a) l (jIdx a)
          (gaussDiff d (((kIdx a : ℕ) : ℤ) + m) (g₁ + g₂)) x‖ ^ 2 =
      ∑ a : Fin N, ‖u a + v a‖ ^ 2 :=
    Finset.sum_congr rfl fun a _ ↦ by rw [hx a]
  change Real.sqrt (∑ a : Fin N,
      ‖shortStepAvg d (kIdx a) l (jIdx a)
        (gaussDiff d (((kIdx a : ℕ) : ℤ) + m) (g₁ + g₂)) x‖ ^ 2) ≤
    Real.sqrt (∑ a : Fin N, ‖u a‖ ^ 2) + Real.sqrt (∑ a : Fin N, ‖v a‖ ^ 2)
  rw [hsum]; exact sqrt_sum_add_sq_le u v

end

end MeasureTheory.ContPolyCurve
