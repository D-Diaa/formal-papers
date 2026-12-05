module

public import PaperLib.Probability.StochasticGeometry.GraphDistanceStretch.Corridor

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# DMPP Graph-Distance Stretch in Planar Random Geometric Graphs

The Díaz–Mitsche–Perarnau–Pérez-Giménez (DMPP) upper bound on graph-distance versus
Euclidean-distance stretch for planar random geometric graphs on $[-\sqrt{n}/2, \sqrt{n}/2]^2$
at connection radius $r(n) \gg \sqrt{\log n}$, together with finite-sample tail bounds and
explicit complete-graph witnesses.

## Main declarations

- `ProbabilityTheory.dmppGamma`, `ProbabilityTheory.dmppGamma_def`,
  `ProbabilityTheory.le_dmppGamma_left`, `ProbabilityTheory.le_dmppGamma_mid`,
  `ProbabilityTheory.le_dmppGamma_right`, `ProbabilityTheory.dmppGamma_pos`.
- `ProbabilityTheory.measureReal_dmpp_stretch_eq_one_of_le_radius`,
  `ProbabilityTheory.measureReal_dmpp_stretch_fin_two`,
  `ProbabilityTheory.one_sub_le_measureReal_dmpp_graph_dist_stretch`,
  `ProbabilityTheory.tendsto_measureReal_dmpp_graph_dist_stretch`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Finset Filter
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace ProbabilityTheory

/-! ### 1. DMPP stretch factor and parameter inequalities -/

section DmppParameters

/-- The Díaz–Mitsche–Perarnau–Pérez-Giménez (DMPP) stretch factor
$\gamma(n, r, d) = \max\bigl(3000\,(r\log n / (r + d))^{2/3},\;
4 \cdot 10^6\,(\log n)^2 / r^{8/3},\; 1000\bigr)$. -/
def dmppGamma (n : ℕ) (r d : ℝ) : ℝ :=
  max (3000 * (r * Real.log n / (r + d)) ^ ((2 : ℝ) / 3))
    (max (4 * 10 ^ 6 * (Real.log n) ^ 2 / r ^ ((8 : ℝ) / 3)) 1000)

/-- Definitional unfolding of `ProbabilityTheory.dmppGamma`. -/
theorem dmppGamma_def (n : ℕ) (r d : ℝ) :
    dmppGamma n r d =
      max (3000 * (r * Real.log n / (r + d)) ^ ((2 : ℝ) / 3))
        (max (4 * 10 ^ 6 * (Real.log n) ^ 2 / r ^ ((8 : ℝ) / 3)) 1000) := by rfl

theorem le_dmppGamma_left (n : ℕ) (r d : ℝ) :
    3000 * (r * Real.log n / (r + d)) ^ ((2 : ℝ) / 3) ≤ dmppGamma n r d :=
  le_max_left _ _

theorem le_dmppGamma_mid (n : ℕ) (r d : ℝ) :
    4 * 10 ^ 6 * (Real.log n) ^ 2 / r ^ ((8 : ℝ) / 3) ≤ dmppGamma n r d :=
  (le_max_left _ _).trans (le_max_right _ _)

theorem le_dmppGamma_right (n : ℕ) (r d : ℝ) : 1000 ≤ dmppGamma n r d :=
  (le_max_right _ _).trans (le_max_right _ _)

theorem dmppGamma_pos (n : ℕ) (r d : ℝ) : 0 < dmppGamma n r d :=
  lt_of_lt_of_le (by norm_num) (le_dmppGamma_right n r d)

private def dmppDelta (n : ℕ) (r d : ℝ) : ℝ :=
  max (16 * r ^ (-(1 : ℝ) / 3))
    (max (16 * (r * Real.log n / (r + d)) ^ ((2 : ℝ) / 3) * r ^ (-(1 : ℝ) / 3))
      (10000 * (Real.log n) ^ 2 / r ^ 3))

private lemma one_le_log_of_hundred_le {n : ℕ} (hn : 100 ≤ n) : 1 ≤ Real.log n := by
  have h100 : (Real.exp 1 : ℝ) ≤ (n : ℝ) := by
    have : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
    have : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  exact (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1) h100)

private lemma dmppDelta_pos {n : ℕ} {r d : ℝ} (hr : 0 < r) : 0 < dmppDelta n r d :=
  lt_of_lt_of_le (by positivity) (le_max_left _ _)

private lemma dmppDelta_le_div_thousand {n : ℕ} {r d : ℝ} (hn : 100 ≤ n) (hr : 0 < r) (hd : 0 ≤ d)
    (hlog : Real.sqrt (Real.log n) / r ≤ 1 / 2000) :
    dmppDelta n r d ≤ r / 1000 := by
  have hlog1 : 1 ≤ Real.log n := one_le_log_of_hundred_le hn
  have hsqrt1 : 1 ≤ Real.sqrt (Real.log n) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hlog1
  have hr2000 : 2000 ≤ r := by linarith [(div_le_iff₀ hr).mp hlog]
  have hsq_ratio : Real.log n / r ^ 2 ≤ (1 / 2000 : ℝ) ^ 2 := by
    have hsq := pow_le_pow_left₀ (by positivity) hlog 2
    rwa [div_pow, Real.sq_sqrt (by linarith)] at hsq
  have h4' : (Real.log n) ^ 2 ≤ (1 / 2000 : ℝ) ^ 4 * r ^ 4 := by
    have hpow := pow_le_pow_left₀ (by positivity) hsq_ratio 2
    rw [show (Real.log n / r ^ 2) ^ 2 = (Real.log n) ^ 2 / r ^ 4 by ring,
      show ((1 / 2000 : ℝ) ^ 2) ^ 2 = (1 / 2000 : ℝ) ^ 4 by norm_num] at hpow
    exact (div_le_iff₀ (by positivity)).mp hpow
  have hcube_le : ∀ {x y : ℝ}, 0 ≤ x → 0 ≤ y → x ^ 3 ≤ y ^ 3 → x ≤ y := fun {x y} _ hy h3 ↦ by
    by_contra hlt; push Not at hlt
    linarith [pow_lt_pow_left₀ hlt hy (by norm_num : 3 ≠ 0)]
  refine max_le ?_ (max_le ?_ ?_)
  · refine hcube_le (by positivity) (by positivity) ?_
    rw [mul_pow, ← Real.rpow_natCast (r ^ (-(1 : ℝ) / 3)) 3, ← Real.rpow_mul hr.le]; norm_num
    rw [Real.rpow_neg_one, div_pow, mul_inv_le_iff₀ hr]
    have : (2000 : ℝ) ^ 4 ≤ r ^ 4 := pow_le_pow_left₀ (by norm_num) hr2000 4
    nlinarith
  · have hfrac : r * Real.log n / (r + d) ≤ Real.log n := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    refine (by gcongr : 16 * (r * Real.log n / (r + d)) ^ ((2 : ℝ) / 3) * r ^ (-(1 : ℝ) / 3) ≤
        16 * (Real.log n) ^ ((2 : ℝ) / 3) * r ^ (-(1 : ℝ) / 3)).trans
      (hcube_le (by positivity) (by positivity) ?_)
    rw [mul_pow, mul_pow, ← Real.rpow_natCast ((Real.log n) ^ ((2 : ℝ) / 3)) 3,
      ← Real.rpow_mul (by linarith), ← Real.rpow_natCast (r ^ (-(1 : ℝ) / 3)) 3,
      ← Real.rpow_mul hr.le]; norm_num
    rw [Real.rpow_neg_one, div_pow, mul_inv_le_iff₀ hr]; nlinarith
  · rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith

private lemma sixty_mul_dmppDelta_div_le_dmppGamma {n : ℕ} {r d : ℝ}
    (hn : 1 ≤ n) (hr : 0 < r) (hd : 0 ≤ d) :
    60 * (dmppDelta n r d / r) ≤ dmppGamma n r d * r ^ (-(4 : ℝ) / 3) := by
  have hlog0 : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  rw [mul_div_assoc', div_le_iff₀ hr,
    show dmppGamma n r d * r ^ (-(4 : ℝ) / 3) * r = dmppGamma n r d * r ^ (-(1 : ℝ) / 3) by
      rw [mul_assoc, ← Real.rpow_add_one hr.ne']; congr 2; norm_num]
  unfold dmppDelta
  rw [mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 60),
    mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 60)]
  refine max_le ?_ (max_le ?_ ?_)
  · calc 60 * (16 * r ^ (-(1 : ℝ) / 3)) = 960 * r ^ (-(1 : ℝ) / 3) := by ring
      _ ≤ 1000 * r ^ (-(1 : ℝ) / 3) := by gcongr; norm_num
      _ ≤ dmppGamma n r d * r ^ (-(1 : ℝ) / 3) := by gcongr; exact le_dmppGamma_right n r d
  · have : 0 ≤ (r * Real.log n / (r + d)) ^ ((2 : ℝ) / 3) := by positivity
    calc 60 * (16 * (r * Real.log n / (r + d)) ^ ((2 : ℝ) / 3) * r ^ (-(1 : ℝ) / 3))
        = (960 * (r * Real.log n / (r + d)) ^ ((2 : ℝ) / 3)) * r ^ (-(1 : ℝ) / 3) := by ring
      _ ≤ (3000 * (r * Real.log n / (r + d)) ^ ((2 : ℝ) / 3)) * r ^ (-(1 : ℝ) / 3) := by
          gcongr; norm_num
      _ ≤ dmppGamma n r d * r ^ (-(1 : ℝ) / 3) := by gcongr; exact le_dmppGamma_left n r d
  · have h3 : 10000 * (Real.log n) ^ 2 / r ^ 3 =
        10000 * (Real.log n) ^ 2 / r ^ ((8 : ℝ) / 3) * r ^ (-(1 : ℝ) / 3) := by
      have hpow : r ^ ((8 : ℝ) / 3) = r ^ 3 * r ^ (-(1 : ℝ) / 3) := by
        rw [← Real.rpow_natCast r 3, ← Real.rpow_add hr]; congr 1; norm_num
      rw [div_mul_eq_mul_div, div_eq_div_iff (by positivity) (by positivity), hpow]; ring
    rw [h3]
    calc 60 * (10000 * (Real.log n) ^ 2 / r ^ ((8 : ℝ) / 3) * r ^ (-(1 : ℝ) / 3))
        = (600000 * (Real.log n) ^ 2 / r ^ ((8 : ℝ) / 3)) * r ^ (-(1 : ℝ) / 3) := by ring
      _ ≤ (4 * 10 ^ 6 * (Real.log n) ^ 2 / r ^ ((8 : ℝ) / 3)) * r ^ (-(1 : ℝ) / 3) := by
          gcongr; norm_num
      _ ≤ dmppGamma n r d * r ^ (-(1 : ℝ) / 3) := by gcongr; exact le_dmppGamma_mid n r d

private lemma sliceArea_ge_of_cube_le {r δ c : ℝ} (hr : 0 < r) (hδ0 : 0 < δ)
    (hcube : c ^ 2 ≤ 4 * r * δ ^ 3) :
    c ≤ 4 * δ * (Real.sqrt (r * δ) / 2) := by
  have hrhs : (4 * δ * (Real.sqrt (r * δ) / 2)) ^ 2 = 4 * r * δ ^ 3 := by
    rw [show 4 * δ * (Real.sqrt (r * δ) / 2) = 2 * δ * Real.sqrt (r * δ) by ring,
      mul_pow, Real.sq_sqrt (by positivity)]; ring
  nlinarith [show 0 ≤ 4 * δ * (Real.sqrt (r * δ) / 2) by positivity]

private lemma sliceArea_ge_const {n : ℕ} {r d : ℝ} (hr : 0 < r) :
    128 ≤ 4 * dmppDelta n r d * (Real.sqrt (r * dmppDelta n r d) / 2) := by
  refine sliceArea_ge_of_cube_le hr (dmppDelta_pos hr) ?_
  have h1 : 16 * r ^ (-(1 : ℝ) / 3) ≤ dmppDelta n r d := le_max_left _ _
  have h3 := pow_le_pow_left₀ (by positivity) h1 3
  rw [mul_pow, ← Real.rpow_natCast (r ^ (-(1 : ℝ) / 3)) 3, ← Real.rpow_mul hr.le] at h3
  norm_num at h3; rw [Real.rpow_neg_one] at h3
  have hmul := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 4 * r)
  have hval : 4 * r * (4096 * r⁻¹) = 128 ^ 2 := by field_simp [hr.ne']; norm_num
  linarith

private lemma sliceArea_ge_log_term {n : ℕ} {r d : ℝ} (hn : 100 ≤ n) (hr : 0 < r) (hd : 0 ≤ d) :
    128 * (r * Real.log n / (r + d)) ≤
      4 * dmppDelta n r d * (Real.sqrt (r * dmppDelta n r d) / 2) := by
  have hlog0 : 0 ≤ Real.log n := le_trans zero_le_one (one_le_log_of_hundred_le hn)
  refine sliceArea_ge_of_cube_le hr (dmppDelta_pos hr) ?_
  have h3 := pow_le_pow_left₀ (by positivity)
    ((le_max_left _ _).trans (le_max_right _ _) :
      16 * (r * Real.log n / (r + d)) ^ ((2 : ℝ) / 3) * r ^ (-(1 : ℝ) / 3) ≤ dmppDelta n r d) 3
  rw [mul_pow, mul_pow, ← Real.rpow_natCast ((r * Real.log n / (r + d)) ^ ((2 : ℝ) / 3)) 3,
    ← Real.rpow_mul (by positivity), ← Real.rpow_natCast (r ^ (-(1 : ℝ) / 3)) 3,
    ← Real.rpow_mul hr.le] at h3
  norm_num at h3; rw [Real.rpow_neg_one] at h3
  have hmul := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 4 * r)
  have hval : 4 * r * (4096 * (r * Real.log n / (r + d)) ^ 2 * r⁻¹) =
      (128 * (r * Real.log n / (r + d))) ^ 2 := by field_simp [hr.ne']; ring
  linarith

end DmppParameters

/-! ### 2. Two-coordinate conditioning and bad-event bounds -/

section BadEvents

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

private def rot90S (e : Plane) : Plane :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![-e 1, e 0]

private lemma inner_eq_coords (p q : Plane) : ⟪p, q⟫ = p 0 * q 0 + p 1 * q 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp only [RCLike.inner_apply, conj_trivial]; ring

private lemma dist_sq_coords (p q : Plane) :
    dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [dist_eq_norm, EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

private lemma dist_sq_orthonormal {e : Plane} (he : ‖e‖ = 1) (p q : Plane) :
    dist p q ^ 2 = ⟪p - q, e⟫ ^ 2 + ⟪p - q, rot90S e⟫ ^ 2 := by
  have he2 : e 0 ^ 2 + e 1 ^ 2 = 1 := by
    have h := dist_sq_coords e 0
    simp only [dist_zero_right, he, one_pow, PiLp.zero_apply, sub_zero] at h
    exact h.symm
  rw [dist_sq_coords, inner_eq_coords, inner_eq_coords]
  change (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 =
    ((p 0 - q 0) * e 0 + (p 1 - q 1) * e 1) ^ 2 +
    ((p 0 - q 0) * (-e 1) + (p 1 - q 1) * e 0) ^ 2
  linear_combination -((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2) * he2

private def squareSet (L : ℝ) : Set Plane :=
  {p : Plane | p 0 ∈ Set.Icc (-(L / 2)) (L / 2) ∧ p 1 ∈ Set.Icc (-(L / 2)) (L / 2)}

private lemma dist_le_sqrt_two_mul_of_mem_square {L : ℝ} {x y : Plane} (hL : 0 ≤ L)
    (hx : x ∈ squareSet L) (hy : y ∈ squareSet L) : dist x y ≤ Real.sqrt 2 * L := by
  have hx0 := hx.1; have hy0 := hy.1; have hx1 := hx.2; have hy1 := hy.2
  rw [Set.mem_Icc] at hx0 hy0 hx1 hy1
  have hsq : dist x y ^ 2 ≤ (Real.sqrt 2 * L) ^ 2 := by
    rw [dist_sq_coords, mul_pow, Real.sq_sqrt (by norm_num)]; nlinarith
  nlinarith [dist_nonneg (x := x) (y := y), mul_nonneg (Real.sqrt_nonneg 2) hL]

private abbrev piPair {n : ℕ} (u v : Fin n) :=
  MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n ↦ Plane) (fun w ↦ w ≠ u ∧ w ≠ v)

private lemma piPair_symm_u {n : ℕ} (u v : Fin n) (y' : {w : Fin n // w ≠ u ∧ w ≠ v} → Plane)
    (z : {w : Fin n // ¬ (w ≠ u ∧ w ≠ v)} → Plane) :
    (piPair u v).symm (y', z) u = z ⟨u, by simp⟩ := by
  simp [piPair, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd]

private lemma piPair_symm_v {n : ℕ} (u v : Fin n) (y' : {w : Fin n // w ≠ u ∧ w ≠ v} → Plane)
    (z : {w : Fin n // ¬ (w ≠ u ∧ w ≠ v)} → Plane) :
    (piPair u v).symm (y', z) v = z ⟨v, by simp⟩ := by
  simp [piPair, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd]

private lemma piPair_symm_rest {n : ℕ} (u v : Fin n) (y' : {w : Fin n // w ≠ u ∧ w ≠ v} → Plane)
    (z : {w : Fin n // ¬ (w ≠ u ∧ w ≠ v)} → Plane) {w : Fin n} (hwu : w ≠ u) (hwv : w ≠ v) :
    (piPair u v).symm (y', z) w = y' ⟨w, hwu, hwv⟩ := by
  simp [piPair, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, hwu, hwv]

private lemma exp_neg_nat_mul_log {n : ℕ} (hn : 0 < n) (k : ℕ) :
    Real.exp (-((k : ℝ) * Real.log n)) = ((n : ℝ) ^ k)⁻¹ := by
  rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by positivity)]

private lemma measureReal_le_of_two_coord_fiber {n : ℕ} {L c : ℝ} (hL : 0 < L) (hc : 0 ≤ c)
    (u v : Fin n) {E : Set (Fin n → Plane)} (hE : MeasurableSet E)
    (hfiber : ∀ z : {w : Fin n // ¬ (w ≠ u ∧ w ≠ v)} → Plane,
      z ⟨u, by simp⟩ ∈ squareSet L → z ⟨v, by simp⟩ ∈ squareSet L →
      (uniformSampleMeasure {w : Fin n // w ≠ u ∧ w ≠ v} (uniformSquareMeasure L)).real
        {y | (piPair u v).symm (y, z) ∈ E} ≤ c) :
    (uniformSampleMeasure (Fin n) (uniformSquareMeasure L)).real E ≤ c := by
  have : IsProbabilityMeasure (uniformSquareMeasure L) :=
    isProbabilityMeasure_uniformSquareMeasure hL
  let p : Fin n → Prop := fun w ↦ w ≠ u ∧ w ≠ v
  let ν := uniformSquareMeasure L
  have hae_eval : ∀ w : {w : Fin n // ¬ p w},
      ∀ᵐ z ∂(Measure.pi fun _ : {w : Fin n // ¬ p w} ↦ ν), z w ∈ squareSet L := fun w ↦
    (measurePreserving_eval (fun _ : {w : Fin n // ¬ p w} ↦ ν) w).quasiMeasurePreserving.ae
      (uniformSquareMeasure_ae_mem_square L)
  rw [measureReal_def, uniformSampleMeasure_def,
    Measure.pi_apply_eq_lintegral_piEquivPiSubtypeProd_symm _ p hE]
  have hle : ∫⁻ z, Measure.pi (fun _ : {w : Fin n // p w} ↦ ν)
        {y | (piPair u v).symm (y, z) ∈ E} ∂Measure.pi (fun _ : {w : Fin n // ¬ p w} ↦ ν) ≤
      ∫⁻ _z, ENNReal.ofReal c ∂Measure.pi (fun _ : {w : Fin n // ¬ p w} ↦ ν) := by
    refine lintegral_mono_ae ?_
    filter_upwards [hae_eval ⟨u, by simp [p]⟩, hae_eval ⟨v, by simp [p]⟩] with z hzu hzv
    have hf := hfiber z hzu hzv
    rw [measureReal_def, uniformSampleMeasure_def] at hf
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
    exact ENNReal.ofReal_le_ofReal hf
  rw [lintegral_const, measure_univ, mul_one] at hle
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq (ENNReal.toReal_ofReal hc)

private lemma card_subtype_ne_pair {n : ℕ} {u v : Fin n} (huv : u ≠ v) :
    Fintype.card {w : Fin n // w ≠ u ∧ w ≠ v} = n - 2 := by
  have heq : Finset.univ.filter (fun w : Fin n ↦ w ≠ u ∧ w ≠ v) =
      Finset.univ \ ({u, v} : Finset (Fin n)) := by ext w; simp
  rw [Fintype.card_subtype, heq, Finset.card_sdiff_of_subset (Finset.subset_univ _),
    Finset.card_univ, Fintype.card_fin, Finset.card_pair huv]

private lemma measureReal_forall_not_mem_rest_le_exp {n : ℕ} (hn : 4 ≤ n)
    {u v : Fin n} (huv : u ≠ v) {U : Set Plane} (hU : MeasurableSet U)
    (hU_sub : U ⊆ squareSet (Real.sqrt n)) :
    (uniformSampleMeasure {w : Fin n // w ≠ u ∧ w ≠ v} (uniformSquareMeasure (Real.sqrt n))).real
      {Ψ' | ∀ w, Ψ' w ∉ U} ≤ Real.exp (-(volume : Measure Plane).real U / 2) := by
  have hL : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by positivity)
  have : IsProbabilityMeasure (uniformSquareMeasure (Real.sqrt n)) :=
    isProbabilityMeasure_uniformSquareMeasure hL
  rw [measureReal_forall_not_mem_uniformSample (uniformSquareMeasure (Real.sqrt n)) hU,
    card_subtype_ne_pair huv]
  set p := (uniformSquareMeasure (Real.sqrt n)).real U
  have hp_eq : p = (volume : Measure Plane).real U / (n : ℝ) := by
    dsimp only [p]; rw [uniformSquareMeasure_real_apply hL hU, Real.sq_sqrt (Nat.cast_nonneg n)]
    change (volume : Measure Plane).real (U ∩ squareSet (Real.sqrt n)) / (n : ℝ) = _
    rw [Set.inter_eq_left.mpr hU_sub]
  calc (1 - p) ^ (n - 2)
      ≤ (Real.exp (-p)) ^ (n - 2) :=
        pow_le_pow_left₀ (sub_nonneg.mpr measureReal_le_one)
          (by linarith [Real.add_one_le_exp (-p)]) (n - 2)
    _ = Real.exp (-(((n - 2 : ℕ) : ℝ) * p)) := by rw [← Real.exp_nat_mul]; ring_nf
    _ ≤ Real.exp (-(volume : Measure Plane).real U / 2) := by
        apply Real.exp_le_exp.mpr; rw [hp_eq]
        have hratio : (1 : ℝ) / 2 ≤ ((n - 2 : ℕ) : ℝ) / (n : ℝ) := by
          rw [div_le_div_iff₀ (by norm_num) (by positivity)]
          have : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := Nat.cast_sub (by omega)
          have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          linarith
        have := mul_le_mul_of_nonneg_right hratio (measureReal_nonneg (μ := volume) (s := U))
        linarith [show ((n - 2 : ℕ) : ℝ) * ((volume : Measure Plane).real U / (n : ℝ)) =
          ((n - 2 : ℕ) : ℝ) / (n : ℝ) * (volume : Measure Plane).real U by ring]

private def unitDir (x y : Plane) : Plane := (dist x y)⁻¹ • (y - x)

private lemma unitDir_norm {x y : Plane} (hd : 0 < dist x y) : ‖unitDir x y‖ = 1 := by
  rw [unitDir, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd.le), ← dist_eq_norm,
    dist_comm y x, inv_mul_cancel₀ hd.ne']

private lemma inner_sub_unitDir {x y q : Plane} (hd : 0 < dist x y) :
    ⟪q - y, unitDir x y⟫ = ⟪q - x, unitDir x y⟫ - dist x y := by
  have hyx : y - x = dist x y • unitDir x y := by
    rw [unitDir, smul_smul, mul_inv_cancel₀ hd.ne', one_smul]
  rw [show q - y = (q - x) - (y - x) by abel, inner_sub_left, hyx, inner_smul_left,
    real_inner_self_eq_norm_sq, unitDir_norm hd]; simp

private lemma inner_sub_rot90S_unitDir {x y q : Plane} (hd : 0 < dist x y) :
    ⟪q - y, rot90S (unitDir x y)⟫ = ⟪q - x, rot90S (unitDir x y)⟫ := by
  have hyx : y - x = dist x y • unitDir x y := by
    rw [unitDir, smul_smul, mul_inv_cancel₀ hd.ne', one_smul]
  have horth : ⟪unitDir x y, rot90S (unitDir x y)⟫ = 0 := by
    rw [inner_eq_coords]
    change unitDir x y 0 * -(unitDir x y 1) + unitDir x y 1 * unitDir x y 0 = 0; ring
  rw [show q - y = (q - x) - (y - x) by abel, inner_sub_left, hyx, inner_smul_left, horth]; simp

private def bridgeBox (x y : Plane) (r : ℝ) : Set Plane :=
  orientedRect x (unitDir x y) (squareCorridorSign x (unitDir x y) (dist x y / 2))
    (dist x y / 2 - r / 8) (dist x y / 2 + r / 8) 0 (r / 8)

private lemma dist_le_of_mem_bridgeBox {x y q : Plane} {r : ℝ} (hr : 0 < r)
    (hd1 : r < dist x y) (hd2 : dist x y ≤ 3 / 2 * r) (hq : q ∈ bridgeBox x y r) :
    dist q x ≤ r ∧ dist q y ≤ r := by
  have hd : 0 < dist x y := hr.trans hd1
  have he := unitDir_norm hd
  set σ := squareCorridorSign x (unitDir x y) (dist x y / 2)
  have hσ_abs : |σ| = 1 := by
    rcases squareCorridorSign_eq_one_or_neg_one x (unitDir x y) (dist x y / 2) with h | h <;>
      simp [σ, h]
  rw [bridgeBox, mem_orientedRect_iff] at hq
  rcases hq with ⟨hs, ht⟩; rw [Set.mem_Ico] at hs; rw [Set.mem_Icc] at ht
  change 0 ≤ σ * ⟪q - x, rot90S (unitDir x y)⟫ ∧ σ * ⟪q - x, rot90S (unitDir x y)⟫ ≤ r / 8 at ht
  have habs_t : |⟪q - x, rot90S (unitDir x y)⟫| ≤ r / 8 := by
    have h1 : |σ * ⟪q - x, rot90S (unitDir x y)⟫| ≤ r / 8 := by
      rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
    rwa [abs_mul, hσ_abs, one_mul] at h1
  have ht2 : ⟪q - x, rot90S (unitDir x y)⟫ ^ 2 ≤ (r / 8) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) habs_t 2
  refine ⟨le_of_sq_le_sq ?_ hr.le, le_of_sq_le_sq ?_ hr.le⟩
  · rw [dist_sq_orthonormal he q x]
    have : ⟪q - x, unitDir x y⟫ ^ 2 ≤ (7 / 8 * r) ^ 2 := by nlinarith
    nlinarith
  · rw [dist_sq_orthonormal he q y, inner_sub_unitDir hd, inner_sub_rot90S_unitDir hd]
    have : (⟪q - x, unitDir x y⟫ - dist x y) ^ 2 ≤ (7 / 8 * r) ^ 2 := by nlinarith
    nlinarith

private def badBridge (n : ℕ) (r : ℝ) (u v : Fin n) : Set (Fin n → Plane) :=
  {Ψ | r < dist (Ψ u) (Ψ v) ∧ dist (Ψ u) (Ψ v) ≤ 3 / 2 * r ∧
    ∀ w : Fin n, w ≠ u → w ≠ v → Ψ w ∉ bridgeBox (Ψ u) (Ψ v) r}

private lemma measurableSet_badBridge (n : ℕ) (r : ℝ) (u v : Fin n) :
    MeasurableSet (badBridge n r u v) := by
  have hu : Measurable fun Ψ : Fin n → Plane ↦ Ψ u := measurable_pi_apply u
  have hv : Measurable fun Ψ : Fin n → Plane ↦ Ψ v := measurable_pi_apply v
  have hd : Measurable fun Ψ : Fin n → Plane ↦ dist (Ψ u) (Ψ v) := by fun_prop
  have he : Measurable fun Ψ : Fin n → Plane ↦ unitDir (Ψ u) (Ψ v) := by unfold unitDir; fun_prop
  have hmem : ∀ w : Fin n, MeasurableSet {Ψ : Fin n → Plane | Ψ w ∈ bridgeBox (Ψ u) (Ψ v) r} :=
    fun w ↦ measurable_mem_orientedRect hu he (measurable_pi_apply w)
      (measurable_squareCorridorSign hu he (by fun_prop))
      (by fun_prop) (by fun_prop) measurable_const measurable_const
  have heq : badBridge n r u v =
      ({Ψ | r < dist (Ψ u) (Ψ v)} ∩ {Ψ | dist (Ψ u) (Ψ v) ≤ 3 / 2 * r}) ∩
      ⋂ (w : Fin n) (_ : w ≠ u) (_ : w ≠ v), {Ψ | Ψ w ∈ bridgeBox (Ψ u) (Ψ v) r}ᶜ := by
    ext Ψ; simp [badBridge, and_assoc]
  rw [heq]
  exact ((measurableSet_lt measurable_const hd).inter (measurableSet_le hd measurable_const)).inter
    (MeasurableSet.iInter fun w ↦ MeasurableSet.iInter fun _ ↦
      MeasurableSet.iInter fun _ ↦ (hmem w).compl)

private lemma measureReal_badBridge_le {n : ℕ} {r : ℝ} (hn : 100 ≤ n) (hr : 0 < r)
    (hr_lt : r < Real.sqrt (2 * n)) (hlog : Real.sqrt (Real.log n) / r ≤ 1 / 2000)
    {u v : Fin n} (huv : u ≠ v) :
    (uniformSampleMeasure (Fin n) (uniformSquareMeasure (Real.sqrt n))).real
      (badBridge n r u v) ≤ ((n : ℝ) ^ 5)⁻¹ := by
  have hL : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by positivity)
  refine measureReal_le_of_two_coord_fiber hL (by positivity) u v
    (measurableSet_badBridge n r u v) ?_
  intro z hzu hzv
  let x := z ⟨u, by simp⟩; let y := z ⟨v, by simp⟩
  by_cases hcond : r < dist x y ∧ dist x y ≤ 3 / 2 * r
  · have hd : 0 < dist x y := hr.trans hcond.1
    have hsub : bridgeBox x y r ⊆ squareSet (Real.sqrt n) := by
      have : Real.sqrt 2 ≤ 2 := by nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
      have : Real.sqrt (2 * (n : ℝ)) = Real.sqrt 2 * Real.sqrt n := Real.sqrt_mul (by norm_num) n
      have hmid : (dist x y / 2 - r / 8 + (dist x y / 2 + r / 8)) / 2 = dist x y / 2 := by ring
      have hsub' := orientedRect_subset_square_of_squareCorridorSign hzu hzv hd (a := 3 / 8 * r)
        (s₁ := dist x y / 2 - r / 8) (s₂ := dist x y / 2 + r / 8) (w := r / 8)
        (by linarith [hcond.1]) (by linarith [hcond.2]) (by positivity)
        (by rw [le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))]; nlinarith)
        (by nlinarith [Real.sqrt_nonneg n])
      rwa [hmid] at hsub'
    have hvol : (volume : Measure Plane).real (bridgeBox x y r) = r ^ 2 / 32 := by
      rw [measureReal_def, bridgeBox, volume_orientedRect x (unitDir_norm hd)
        (squareCorridorSign_eq_one_or_neg_one _ _ _) (by linarith),
        ENNReal.toReal_ofReal (by nlinarith)]; ring
    have hset_eq : {y' | (piPair u v).symm (y', z) ∈ badBridge n r u v} =
        {y' | ∀ w, y' w ∉ bridgeBox x y r} := by
      ext y'; simp only [Set.mem_ofPred_eq, badBridge, piPair_symm_u, piPair_symm_v]
      refine ⟨fun ⟨_, _, h⟩ w ↦ ?_, fun h ↦ ⟨hcond.1, hcond.2, fun w hwu hwv ↦ ?_⟩⟩
      · rw [← piPair_symm_rest u v y' z w.2.1 w.2.2]; exact h w.1 w.2.1 w.2.2
      · rw [piPair_symm_rest u v y' z hwu hwv]; exact h ⟨w, hwu, hwv⟩
    rw [hset_eq]
    have hexp := measureReal_forall_not_mem_rest_le_exp (by omega) huv
      (measurableSet_orientedRect _ _ _ _ _ _ _) hsub
    change _ ≤ Real.exp (-(volume : Measure Plane).real (bridgeBox x y r) / 2) at hexp
    rw [hvol] at hexp
    have harea : 10 * Real.log n ≤ r ^ 2 / 32 := by
      have hlog0 : 0 ≤ Real.log n := le_trans zero_le_one (one_le_log_of_hundred_le hn)
      have hsq := pow_le_pow_left₀ (by positivity) hlog 2
      rw [div_pow, Real.sq_sqrt hlog0] at hsq
      have h1 := (div_le_iff₀ (sq_pos_of_pos hr)).mp hsq; nlinarith
    calc _ ≤ Real.exp (-(r ^ 2 / 32) / 2) := hexp
      _ ≤ Real.exp (-((5 : ℕ) * Real.log n)) := Real.exp_le_exp.mpr (by push_cast; linarith)
      _ = ((n : ℝ) ^ 5)⁻¹ := exp_neg_nat_mul_log (by omega) 5
  · have hemp : {y' | (piPair u v).symm (y', z) ∈ badBridge n r u v} = ∅ := by
      ext y'; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, badBridge,
        piPair_symm_u, piPair_symm_v]; exact fun ⟨h1, h2, _⟩ ↦ hcond ⟨h1, h2⟩
    rw [hemp, measureReal_empty]; positivity

private def sliceB (n : ℕ) (r d : ℝ) : ℝ := 4 * dmppDelta n r d

private def sliceW (n : ℕ) (r d : ℝ) : ℝ := Real.sqrt (r * dmppDelta n r d) / 2

private def sliceLstep (n : ℕ) (r d : ℝ) : ℕ := ⌊r / sliceB n r d⌋₊ - 2

private def sliceH (n : ℕ) (r d : ℝ) : ℕ := sliceLstep n r d / 2

private def sliceTmax (n : ℕ) (r d : ℝ) : ℕ := ⌊(d - r / 4) / sliceB n r d⌋₊ - 1

private def sliceS0 (r d : ℝ) : ℕ := ⌈d / r⌉₊

private def sliceBox (x y : Plane) (n : ℕ) (r : ℝ) (t : ℕ) : Set Plane :=
  let d := dist x y; let b := sliceB n r d
  orientedRect x (unitDir x y) (squareCorridorSign x (unitDir x y) (((t : ℝ) + 1 / 2) * b))
    ((t : ℝ) * b) (((t : ℝ) + 1) * b) 0 (sliceW n r d)

private lemma sliceParams_bounds {n : ℕ} {r d : ℝ} (hn : 100 ≤ n) (hr : 0 < r)
    (hr_lt : r < Real.sqrt (2 * n)) (hlog : Real.sqrt (Real.log n) / r ≤ 1 / 2000)
    (hd1 : 3 / 2 * r < d) (hd2 : d ≤ Real.sqrt (2 * n)) :
    let b := sliceB n r d; let w := sliceW n r d
    let Lstep := sliceLstep n r d; let H := sliceH n r d
    let Tmax := sliceTmax n r d; let S0 := sliceS0 r d
    0 < b ∧ b ≤ r / 250 ∧ 0 ≤ w ∧ w ≤ r / 60 ∧ 248 ≤ Lstep ∧ 124 ≤ H ∧
    Lstep ≤ Tmax ∧ Tmax + 1 ≤ n ∧ 2 ≤ S0 ∧ Tmax + S0 < (2 * S0 - 1) * Lstep ∧
    (Lstep + 1 : ℝ) * b ≤ r - b ∧ r - 3 * b < (Lstep : ℝ) * b ∧
    16 * Real.log n ≤ (H : ℝ) * (b * w) := by
  have hd0 : 0 ≤ d := by linarith
  have hd_sub_nn : 0 ≤ d - r / 4 := by linarith
  have hδ0 : 0 < dmppDelta n r d := dmppDelta_pos hr
  have hδ_le : dmppDelta n r d ≤ r / 1000 := dmppDelta_le_div_thousand hn hr hd0 hlog
  have hb0 : 0 < sliceB n r d := by unfold sliceB; positivity
  have hb_le : sliceB n r d ≤ r / 250 := by unfold sliceB; linarith
  have hw0 : 0 ≤ sliceW n r d := by unfold sliceW; positivity
  have hw_le : sliceW n r d ≤ r / 60 := by
    unfold sliceW
    have := Real.sqrt_le_sqrt (show r * dmppDelta n r d ≤ (r / 30) ^ 2 by nlinarith)
    rw [Real.sqrt_sq (by positivity)] at this; linarith
  have hrb250 : 250 ≤ r / sliceB n r d := (le_div_iff₀ hb0).mpr (by linarith)
  have hfl_ge : 250 ≤ ⌊r / sliceB n r d⌋₊ := Nat.le_floor hrb250
  have hL248 : 248 ≤ sliceLstep n r d := by unfold sliceLstep; omega
  have hH124 : 124 ≤ sliceH n r d := by unfold sliceH; omega
  have hfl_le : (⌊r / sliceB n r d⌋₊ : ℝ) ≤ r / sliceB n r d := Nat.floor_le (by positivity)
  have hfl_gt : r / sliceB n r d - 1 < (⌊r / sliceB n r d⌋₊ : ℝ) := by
    linarith [Nat.lt_floor_add_one (r / sliceB n r d)]
  have hLcast : (sliceLstep n r d : ℝ) = (⌊r / sliceB n r d⌋₊ : ℝ) - 2 := by
    unfold sliceLstep; exact Nat.cast_sub (by omega)
  have hL_hi : (sliceLstep n r d + 1 : ℝ) * sliceB n r d ≤ r - sliceB n r d := by
    have := mul_le_mul_of_nonneg_right (show (sliceLstep n r d + 1 : ℝ) ≤ r / sliceB n r d - 1 by
      linarith) hb0.le
    rwa [sub_mul, div_mul_cancel₀ _ hb0.ne', one_mul] at this
  have hL_lo : r - 3 * sliceB n r d < (sliceLstep n r d : ℝ) * sliceB n r d := by
    have := mul_lt_mul_of_pos_right (show r / sliceB n r d - 3 < (sliceLstep n r d : ℝ) by
      linarith) hb0
    rwa [sub_mul, div_mul_cancel₀ _ hb0.ne'] at this
  have hLT : sliceLstep n r d ≤ sliceTmax n r d := by
    have h1 : r / sliceB n r d + 1 ≤ (d - r / 4) / sliceB n r d := by
      rw [← sub_nonneg]; field_simp [hb0.ne']; linarith
    have h2 : ⌊r / sliceB n r d⌋₊ + 1 ≤ ⌊(d - r / 4) / sliceB n r d⌋₊ := by
      rw [← Nat.floor_add_one (by positivity)]; exact Nat.floor_mono h1
    unfold sliceLstep sliceTmax; omega
  have hTmax_le : sliceTmax n r d + 1 ≤ n := by
    have hr1 : 1 ≤ r := by
      have hsq1 : 1 ≤ Real.sqrt (Real.log n) := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (one_le_log_of_hundred_le hn)
      linarith [(div_le_iff₀ hr).mp hlog]
    have hr13 : r ^ ((1 : ℝ) / 3) ≤ r :=
      (Real.rpow_le_rpow_of_exponent_le hr1 (by norm_num)).trans_eq (Real.rpow_one r)
    have hb_ge : 64 / Real.sqrt (2 * n) ≤ sliceB n r d := by
      have h1 : 16 * r ^ (-(1 : ℝ) / 3) ≤ dmppDelta n r d := le_max_left _ _
      have h2 : r ^ (-(1 : ℝ) / 3) = (r ^ ((1 : ℝ) / 3))⁻¹ := by
        rw [show (-(1 : ℝ) / 3) = -((1 : ℝ) / 3) by ring, Real.rpow_neg hr.le]
      have h3 : (Real.sqrt (2 * n))⁻¹ ≤ (r ^ ((1 : ℝ) / 3))⁻¹ :=
        inv_anti₀ (by positivity) (hr13.trans hr_lt.le)
      unfold sliceB; rw [div_eq_mul_inv]; rw [h2] at h1; linarith
    have hdiv : (d - r / 4) / sliceB n r d ≤ (n : ℝ) / 32 := by
      rw [div_le_iff₀ hb0]
      have h1 := mul_le_mul_of_nonneg_left hb_ge (by positivity : (0 : ℝ) ≤ (n : ℝ) / 32)
      have h3 : Real.sqrt (2 * n) ≤ (n : ℝ) / 32 * (64 / Real.sqrt (2 * n)) := by
        rw [mul_div_assoc', le_div_iff₀ (Real.sqrt_pos.mpr (by positivity)),
          Real.mul_self_sqrt (by positivity)]; linarith
      linarith
    have hfl_le' : ⌊(d - r / 4) / sliceB n r d⌋₊ ≤ n - 1 := Nat.floor_le_of_le <| by
      have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ n)]; norm_num
      have hn100 : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    unfold sliceTmax; omega
  have hS0_ge : 2 ≤ sliceS0 r d := by
    unfold sliceS0
    have : 1 < ⌈d / r⌉₊ := Nat.lt_ceil.mpr (by simpa using (one_lt_div hr).mpr (by linarith))
    omega
  have hMbound : sliceTmax n r d + sliceS0 r d < (2 * sliceS0 r d - 1) * sliceLstep n r d := by
    have hT_real : (sliceTmax n r d : ℝ) ≤ d / sliceB n r d := by
      unfold sliceTmax
      calc ((⌊(d - r / 4) / sliceB n r d⌋₊ - 1 : ℕ) : ℝ)
          ≤ (⌊(d - r / 4) / sliceB n r d⌋₊ : ℝ) := by exact_mod_cast Nat.sub_le _ 1
        _ ≤ (d - r / 4) / sliceB n r d := Nat.floor_le (div_nonneg hd_sub_nn hb0.le)
        _ ≤ d / sliceB n r d := by gcongr; linarith
    have hdb : d / sliceB n r d ≤ (sliceS0 r d : ℝ) * (r / sliceB n r d) := by
      rw [show d / sliceB n r d = (d / r) * (r / sliceB n r d) by field_simp [hr.ne', hb0.ne']]
      exact mul_le_mul_of_nonneg_right (Nat.le_ceil (d / r)) (by positivity)
    have hL248' : (248 : ℝ) ≤ (sliceLstep n r d : ℝ) := by exact_mod_cast hL248
    have hS0' : (2 : ℝ) ≤ (sliceS0 r d : ℝ) := by exact_mod_cast hS0_ge
    have hreal : (sliceTmax n r d + sliceS0 r d : ℝ) <
        ((2 * sliceS0 r d - 1 : ℕ) : ℝ) * (sliceLstep n r d : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ 2 * sliceS0 r d)]; push_cast; nlinarith
    exact_mod_cast hreal
  have hgap_area : 16 * Real.log n ≤ (sliceH n r d : ℝ) * (sliceB n r d * sliceW n r d) := by
    have hH_ge : (r / sliceB n r d) / 3 ≤ (sliceH n r d : ℝ) := by
      have : (sliceLstep n r d : ℝ) ≤ 2 * (sliceH n r d : ℝ) + 1 := by
        exact_mod_cast (by unfold sliceH; omega : sliceLstep n r d ≤ 2 * sliceH n r d + 1)
      linarith
    have hδ3 : 10000 * (Real.log n) ^ 2 / r ^ 3 ≤ dmppDelta n r d :=
      (le_max_right _ _).trans (le_max_right _ _)
    have hlog0 : 0 ≤ Real.log n := le_trans zero_le_one (one_le_log_of_hundred_le hn)
    have hsqrt_ge : 100 * Real.log n / r ≤ Real.sqrt (r * dmppDelta n r d) := by
      have hsq : (100 * Real.log n / r) ^ 2 ≤ r * dmppDelta n r d := by
        have hmul := mul_le_mul_of_nonneg_left hδ3 hr.le
        have heq : r * (10000 * (Real.log n) ^ 2 / r ^ 3) = (100 * Real.log n / r) ^ 2 := by
          field_simp [hr.ne']; ring
        linarith
      exact (Real.sqrt_sq (by positivity)).symm.trans_le (Real.sqrt_le_sqrt hsq)
    calc 16 * Real.log n ≤ (50 / 3 : ℝ) * Real.log n := by linarith
      _ = r / 6 * (100 * Real.log n / r) := by field_simp [hr.ne']; ring
      _ ≤ r / 6 * Real.sqrt (r * dmppDelta n r d) :=
          mul_le_mul_of_nonneg_left hsqrt_ge (by positivity)
      _ = ((r / sliceB n r d) / 3) * (sliceB n r d * sliceW n r d) := by
          unfold sliceW; field_simp [hb0.ne']; ring
      _ ≤ (sliceH n r d : ℝ) * (sliceB n r d * sliceW n r d) :=
          mul_le_mul_of_nonneg_right hH_ge (by positivity)
  exact ⟨hb0, hb_le, hw0, hw_le, hL248, hH124, hLT, hTmax_le, hS0_ge, hMbound,
    hL_hi, hL_lo, hgap_area⟩

private lemma sliceBox_subset_square {n : ℕ} {r : ℝ} {x y : Plane} (hn : 100 ≤ n) (hr : 0 < r)
    (hr_lt : r < Real.sqrt (2 * n)) (hlog : Real.sqrt (Real.log n) / r ≤ 1 / 2000)
    (hx : x ∈ squareSet (Real.sqrt n)) (hy : y ∈ squareSet (Real.sqrt n))
    (hd1 : 3 / 2 * r < dist x y) {t : ℕ}
    (ht1 : sliceH n r (dist x y) ≤ t) (ht2 : t ≤ sliceTmax n r (dist x y)) :
    sliceBox x y n r t ⊆ squareSet (Real.sqrt n) := by
  have hd2 : dist x y ≤ Real.sqrt (2 * n) := by
    rw [Real.sqrt_mul (by norm_num)]
    exact dist_le_sqrt_two_mul_of_mem_square (Real.sqrt_nonneg n) hx hy
  obtain ⟨hb0, hb_le, hw0, hw_le, _, _, _, _, _, _, _, hL_lo, _⟩ :=
    sliceParams_bounds hn hr hr_lt hlog hd1 hd2
  have hd : 0 < dist x y := by linarith
  have hmid : (((t : ℝ) * sliceB n r (dist x y)) + (((t : ℝ) + 1) * sliceB n r (dist x y))) / 2 =
      ((t : ℝ) + 1 / 2) * sliceB n r (dist x y) := by ring
  rw [sliceBox, ← hmid]
  refine orientedRect_subset_square_of_squareCorridorSign hx hy hd (a := r / 4) ?_ ?_ hw0 ?_ ?_
  · have : (sliceLstep n r (dist x y) : ℝ) ≤ 2 * (sliceH n r (dist x y) : ℝ) + 1 := by
      exact_mod_cast (by unfold sliceH; omega :
        sliceLstep n r (dist x y) ≤ 2 * sliceH n r (dist x y) + 1)
    have : (sliceH n r (dist x y) : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht1
    nlinarith
  · have hfl : (⌊(dist x y - r / 4) / sliceB n r (dist x y)⌋₊ : ℝ) ≤
        (dist x y - r / 4) / sliceB n r (dist x y) := Nat.floor_le (div_nonneg (by linarith) hb0.le)
    have hpos : 1 ≤ ⌊(dist x y - r / 4) / sliceB n r (dist x y)⌋₊ :=
      Nat.le_floor ((le_div_iff₀ hb0).mpr (by linarith))
    have ht2' : (t : ℝ) + 1 ≤ (⌊(dist x y - r / 4) / sliceB n r (dist x y)⌋₊ : ℝ) := by
      exact_mod_cast (by unfold sliceTmax at ht2; omega :
        t + 1 ≤ ⌊(dist x y - r / 4) / sliceB n r (dist x y)⌋₊)
    have := mul_le_mul_of_nonneg_right (ht2'.trans hfl) hb0.le
    rwa [div_mul_cancel₀ _ hb0.ne'] at this
  · rw [le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
    have : Real.sqrt 2 ≤ 2 := by nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
    nlinarith
  · rw [show (((t : ℝ) + 1) * sliceB n r (dist x y) - (t : ℝ) * sliceB n r (dist x y)) / 2 =
        sliceB n r (dist x y) / 2 by ring]
    have : Real.sqrt 2 ≤ 2 := by nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
    have : Real.sqrt (2 * (n : ℝ)) = Real.sqrt 2 * Real.sqrt n := Real.sqrt_mul (by norm_num) n
    nlinarith [Real.sqrt_nonneg n]

private lemma volume_biUnion_sliceBox {n : ℕ} {r : ℝ} {x y : Plane} (hr : 0 < r)
    (hd : 0 < dist x y) (s : Finset ℕ) :
    (volume : Measure Plane).real (⋃ t ∈ s, sliceBox x y n r t) =
      (s.card : ℝ) * (sliceB n r (dist x y) * sliceW n r (dist x y)) := by
  have hb0 : 0 < sliceB n r (dist x y) := mul_pos (by norm_num) (dmppDelta_pos hr)
  have hw0 : 0 ≤ sliceW n r (dist x y) := by unfold sliceW; positivity
  have hdisj : Set.PairwiseDisjoint (s : Set ℕ) fun t ↦ sliceBox x y n r t := by
    intro t₁ _ t₂ _ hne
    refine orientedRect_disjoint_of_disjoint_Ico x (unitDir x y) ?_
    rw [Set.disjoint_left]; intro a ha1 ha2; rw [Set.mem_Ico] at ha1 ha2
    rcases lt_or_gt_of_ne hne with h | h
    · have : (t₁ : ℝ) + 1 ≤ (t₂ : ℝ) := by exact_mod_cast h
      nlinarith [mul_le_mul_of_nonneg_right this hb0.le]
    · have : (t₂ : ℝ) + 1 ≤ (t₁ : ℝ) := by exact_mod_cast h
      nlinarith [mul_le_mul_of_nonneg_right this hb0.le]
  rw [measureReal_def,
    measure_biUnion_finset hdisj (fun _ _ ↦ measurableSet_orientedRect _ _ _ _ _ _ _)]
  have hvol : ∀ t : ℕ, (volume : Measure Plane) (sliceBox x y n r t) =
      ENNReal.ofReal (sliceB n r (dist x y) * sliceW n r (dist x y)) := fun t ↦ by
    rw [sliceBox, volume_orientedRect x (unitDir_norm hd)
      (squareCorridorSign_eq_one_or_neg_one _ _ _) (by linarith)]
    congr 1; ring
  simp_rw [hvol, Finset.sum_const, nsmul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (mul_nonneg hb0.le hw0)]

private lemma measurable_sliceParams {n : ℕ} {r : ℝ} {u v : Fin n} :
    Measurable (fun Ψ : Fin n → Plane ↦ dmppDelta n r (dist (Ψ u) (Ψ v))) ∧
    Measurable (fun Ψ : Fin n → Plane ↦ sliceB n r (dist (Ψ u) (Ψ v))) ∧
    Measurable (fun Ψ : Fin n → Plane ↦ sliceW n r (dist (Ψ u) (Ψ v))) ∧
    Measurable (fun Ψ : Fin n → Plane ↦ sliceLstep n r (dist (Ψ u) (Ψ v))) ∧
    Measurable (fun Ψ : Fin n → Plane ↦ sliceH n r (dist (Ψ u) (Ψ v))) ∧
    Measurable (fun Ψ : Fin n → Plane ↦ sliceTmax n r (dist (Ψ u) (Ψ v))) ∧
    Measurable (fun Ψ : Fin n → Plane ↦ sliceS0 r (dist (Ψ u) (Ψ v))) := by
  have hd : Measurable fun Ψ : Fin n → Plane ↦ dist (Ψ u) (Ψ v) := by fun_prop
  have hδ : Measurable fun Ψ : Fin n → Plane ↦ dmppDelta n r (dist (Ψ u) (Ψ v)) := by
    unfold dmppDelta
    refine Measurable.max measurable_const (Measurable.max ?_ measurable_const)
    exact (measurable_const.mul ((by fun_prop : Measurable fun Ψ : Fin n → Plane ↦
      r * Real.log n / (r + dist (Ψ u) (Ψ v))).pow_const _)).mul measurable_const
  have hb : Measurable fun Ψ : Fin n → Plane ↦ sliceB n r (dist (Ψ u) (Ψ v)) :=
    measurable_const.mul hδ
  have hw : Measurable fun Ψ : Fin n → Plane ↦ sliceW n r (dist (Ψ u) (Ψ v)) :=
    (Real.continuous_sqrt.measurable.comp (measurable_const.mul hδ)).div_const 2
  have hfl : Measurable (Nat.floor : ℝ → ℕ) := Monotone.measurable fun _ _ h ↦ Nat.floor_mono h
  have hcl : Measurable (Nat.ceil : ℝ → ℕ) := Monotone.measurable fun _ _ h ↦ Nat.ceil_mono h
  have hL : Measurable fun Ψ : Fin n → Plane ↦ sliceLstep n r (dist (Ψ u) (Ψ v)) :=
    (measurable_from_top (f := fun k : ℕ ↦ k - 2)).comp (hfl.comp (measurable_const.div hb))
  exact ⟨hδ, hb, hw, hL, (measurable_from_top (f := fun k : ℕ ↦ k / 2)).comp hL,
    (measurable_from_top (f := fun k : ℕ ↦ k - 1)).comp
      (hfl.comp ((hd.sub measurable_const).div hb)),
    hcl.comp (hd.div_const r)⟩

private lemma measurableSet_mem_sliceBox (n : ℕ) (r : ℝ) (u v w : Fin n) (t : ℕ) :
    MeasurableSet {Ψ : Fin n → Plane | Ψ w ∈ sliceBox (Ψ u) (Ψ v) n r t} := by
  obtain ⟨_, hb, hw, _, _, _, _⟩ := measurable_sliceParams (n := n) (r := r) (u := u) (v := v)
  have hu : Measurable fun Ψ : Fin n → Plane ↦ Ψ u := measurable_pi_apply u
  have hv : Measurable fun Ψ : Fin n → Plane ↦ Ψ v := measurable_pi_apply v
  have he : Measurable fun Ψ : Fin n → Plane ↦ unitDir (Ψ u) (Ψ v) := by unfold unitDir; fun_prop
  exact measurable_mem_orientedRect hu he (measurable_pi_apply w)
    (measurable_squareCorridorSign hu he (hb.const_mul ((t : ℝ) + 1 / 2)))
    (hb.const_mul (t : ℝ)) (hb.const_mul ((t : ℝ) + 1)) measurable_const hw

private def badGap (n : ℕ) (r : ℝ) (u v : Fin n) : Set (Fin n → Plane) :=
  {Ψ | 3 / 2 * r < dist (Ψ u) (Ψ v) ∧
    ∃ i : ℕ, sliceH n r (dist (Ψ u) (Ψ v)) ≤ i ∧
      i + sliceH n r (dist (Ψ u) (Ψ v)) ≤ sliceTmax n r (dist (Ψ u) (Ψ v)) + 1 ∧
      ∀ t : ℕ, i ≤ t → t < i + sliceH n r (dist (Ψ u) (Ψ v)) →
        ∀ w : Fin n, w ≠ u → w ≠ v → Ψ w ∉ sliceBox (Ψ u) (Ψ v) n r t}

private lemma measurableSet_badGap (n : ℕ) (r : ℝ) (u v : Fin n) :
    MeasurableSet (badGap n r u v) := by
  obtain ⟨_, _, _, _, hH, hT, _⟩ := measurable_sliceParams (n := n) (r := r) (u := u) (v := v)
  have hd : Measurable fun Ψ : Fin n → Plane ↦ dist (Ψ u) (Ψ v) := by fun_prop
  have heq : badGap n r u v =
      {Ψ | 3 / 2 * r < dist (Ψ u) (Ψ v)} ∩
      ⋃ i : ℕ, ({Ψ | sliceH n r (dist (Ψ u) (Ψ v)) ≤ i} ∩
        {Ψ | i + sliceH n r (dist (Ψ u) (Ψ v)) ≤ sliceTmax n r (dist (Ψ u) (Ψ v)) + 1}) ∩
        ⋂ t : ℕ, (({Ψ | i ≤ t} ∩ {Ψ | t < i + sliceH n r (dist (Ψ u) (Ψ v))})ᶜ ∪
          ⋂ (w : Fin n) (_ : w ≠ u) (_ : w ≠ v),
            {Ψ | Ψ w ∈ sliceBox (Ψ u) (Ψ v) n r t}ᶜ) := by
    ext Ψ
    simp only [badGap, Set.mem_inter_iff, Set.mem_iUnion, Set.mem_iInter, Set.mem_union,
      Set.mem_compl_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hd', i, hi1, hi2, hall⟩
      refine ⟨hd', i, ⟨hi1, hi2⟩, fun t ↦ ?_⟩
      by_cases ht : i ≤ t ∧ t < i + sliceH n r (dist (Ψ u) (Ψ v))
      · exact Or.inr fun w hwu hwv ↦ hall t ht.1 ht.2 w hwu hwv
      · exact Or.inl ht
    · rintro ⟨hd', i, ⟨hi1, hi2⟩, hall⟩
      refine ⟨hd', i, hi1, hi2, fun t ht1 ht2 w hwu hwv ↦ ?_⟩
      exact (hall t).elim (fun h ↦ absurd ⟨ht1, ht2⟩ h) (fun h ↦ h w hwu hwv)
  rw [heq]
  refine (measurableSet_lt measurable_const hd).inter (MeasurableSet.iUnion fun i ↦
    ((measurableSet_le hH measurable_const).inter
      (measurableSet_le (hH.const_add i) (hT.add_const 1))).inter (MeasurableSet.iInter fun t ↦
        ((MeasurableSet.const (i ≤ t)).inter
          (measurableSet_lt measurable_const (hH.const_add i))).compl.union
        (MeasurableSet.iInter fun w ↦ MeasurableSet.iInter fun _ ↦
          MeasurableSet.iInter fun _ ↦ (measurableSet_mem_sliceBox n r u v w t).compl)))

private lemma measureReal_badGap_le {n : ℕ} {r : ℝ} (hn : 100 ≤ n) (hr : 0 < r)
    (hr_lt : r < Real.sqrt (2 * n)) (hlog : Real.sqrt (Real.log n) / r ≤ 1 / 2000)
    {u v : Fin n} (huv : u ≠ v) :
    (uniformSampleMeasure (Fin n) (uniformSquareMeasure (Real.sqrt n))).real
      (badGap n r u v) ≤ (n : ℝ) * ((n : ℝ) ^ 8)⁻¹ := by
  have hL : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by positivity)
  have : IsProbabilityMeasure (uniformSquareMeasure (Real.sqrt n)) :=
    isProbabilityMeasure_uniformSquareMeasure hL
  refine measureReal_le_of_two_coord_fiber hL (by positivity) u v
    (measurableSet_badGap n r u v) ?_
  intro z hzu hzv
  let x := z ⟨u, by simp⟩; let y := z ⟨v, by simp⟩
  by_cases hd1 : 3 / 2 * r < dist x y
  · have hd2 : dist x y ≤ Real.sqrt (2 * n) := by
      rw [Real.sqrt_mul (by norm_num)]
      exact dist_le_sqrt_two_mul_of_mem_square (Real.sqrt_nonneg n) hzu hzv
    have hd0 : 0 < dist x y := by linarith
    obtain ⟨_, _, _, _, _, _, _, hTmax_le, _, _, _, _, hgap_area⟩ :=
      sliceParams_bounds hn hr hr_lt hlog hd1 hd2
    set H := sliceH n r (dist x y); set Tmax := sliceTmax n r (dist x y)
    let μRest := uniformSampleMeasure {w : Fin n // w ≠ u ∧ w ≠ v}
      (uniformSquareMeasure (Real.sqrt n))
    let Iset := (Finset.range (Tmax + 1)).filter fun i ↦ H ≤ i ∧ i + H ≤ Tmax + 1
    have hsub : {y' | (piPair u v).symm (y', z) ∈ badGap n r u v} ⊆
        ⋃ i ∈ Iset, {y' | ∀ w, y' w ∉ ⋃ t ∈ Finset.Ico i (i + H), sliceBox x y n r t} := by
      intro y' hy'; simp only [Set.mem_ofPred_eq, badGap, piPair_symm_u, piPair_symm_v] at hy'
      obtain ⟨_, i, hi1, hi2, hall⟩ := hy'
      change H ≤ i at hi1; change i + H ≤ Tmax + 1 at hi2
      refine Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hi1, hi2⟩) ?_
      intro w hw_mem; rw [Set.mem_iUnion₂] at hw_mem
      obtain ⟨t, ht, hwt⟩ := hw_mem; rw [Finset.mem_Ico] at ht
      rw [← piPair_symm_rest u v y' z w.2.1 w.2.2] at hwt
      exact hall t ht.1 ht.2 w.1 w.2.1 w.2.2 hwt
    calc μRest.real _ ≤ μRest.real (⋃ i ∈ Iset,
          {y' | ∀ w, y' w ∉ ⋃ t ∈ Finset.Ico i (i + H), sliceBox x y n r t}) :=
          measureReal_mono hsub (measure_ne_top _ _)
      _ ≤ ∑ i ∈ Iset, μRest.real
          {y' | ∀ w, y' w ∉ ⋃ t ∈ Finset.Ico i (i + H), sliceBox x y n r t} :=
          measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _i ∈ Iset, ((n : ℝ) ^ 8)⁻¹ := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have ⟨_, hi1, hi2⟩ := Finset.mem_filter.mp hi
          have hU_meas : MeasurableSet (⋃ t ∈ Finset.Ico i (i + H), sliceBox x y n r t) :=
            Finset.measurableSet_biUnion _ fun _ _ ↦ measurableSet_orientedRect _ _ _ _ _ _ _
          have hU_sub : (⋃ t ∈ Finset.Ico i (i + H), sliceBox x y n r t) ⊆
              squareSet (Real.sqrt n) := Set.iUnion₂_subset fun t ht ↦ by
            rw [Finset.mem_Ico] at ht
            exact sliceBox_subset_square hn hr hr_lt hlog hzu hzv hd1
              (hi1.trans ht.1) (by change t ≤ Tmax; omega)
          have hvol := volume_biUnion_sliceBox (n := n) hr hd0 (Finset.Ico i (i + H))
          rw [Nat.card_Ico, Nat.add_sub_cancel_left] at hvol
          calc _ ≤ Real.exp (-(volume : Measure Plane).real
                (⋃ t ∈ Finset.Ico i (i + H), sliceBox x y n r t) / 2) :=
                measureReal_forall_not_mem_rest_le_exp (by omega) huv hU_meas hU_sub
            _ ≤ Real.exp (-((8 : ℕ) * Real.log n)) := by
                rw [hvol]; exact Real.exp_le_exp.mpr (by push_cast; linarith)
            _ = ((n : ℝ) ^ 8)⁻¹ := exp_neg_nat_mul_log (by omega) 8
      _ = (Iset.card : ℝ) * ((n : ℝ) ^ 8)⁻¹ := by simp
      _ ≤ (n : ℝ) * ((n : ℝ) ^ 8)⁻¹ := by
          gcongr
          exact_mod_cast ((Finset.card_filter_le _ _).trans (by simp)).trans hTmax_le
  · have hemp : {y' | (piPair u v).symm (y', z) ∈ badGap n r u v} = ∅ := by
      ext y'; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, badGap,
        piPair_symm_u, piPair_symm_v]; exact fun ⟨h1, _⟩ ↦ hd1 h1
    rw [hemp, measureReal_empty]; positivity

private def badSum (n : ℕ) (r : ℝ) (u v : Fin n) : Set (Fin n → Plane) :=
  {Ψ | 3 / 2 * r < dist (Ψ u) (Ψ v) ∧
    ∃ (m' : ℕ) (k' : Fin m' → ℕ),
      1 ≤ m' ∧ m' ≤ 2 * sliceS0 r (dist (Ψ u) (Ψ v)) ∧
      (∀ j : Fin m', k' j + 1 ≤ sliceH n r (dist (Ψ u) (Ψ v))) ∧
      (∑ j : Fin m', k' j = sliceS0 r (dist (Ψ u) (Ψ v))) ∧
      (∀ j : Fin m', greedyStepStart (sliceLstep n r (dist (Ψ u) (Ψ v))) k' j +
        sliceLstep n r (dist (Ψ u) (Ψ v)) ≤ sliceTmax n r (dist (Ψ u) (Ψ v))) ∧
      (∀ j : Fin m', ∀ t : ℕ,
        greedyStepStart (sliceLstep n r (dist (Ψ u) (Ψ v))) k' j +
          sliceLstep n r (dist (Ψ u) (Ψ v)) - k' j < t →
        t ≤ greedyStepStart (sliceLstep n r (dist (Ψ u) (Ψ v))) k' j +
          sliceLstep n r (dist (Ψ u) (Ψ v)) →
        ∀ w : Fin n, w ≠ u → w ≠ v → Ψ w ∉ sliceBox (Ψ u) (Ψ v) n r t)}

private lemma measurableSet_badSum (n : ℕ) (r : ℝ) (u v : Fin n) :
    MeasurableSet (badSum n r u v) := by
  obtain ⟨_, _, _, hL, hH, hT, hS⟩ := measurable_sliceParams (n := n) (r := r) (u := u) (v := v)
  have hd : Measurable fun Ψ : Fin n → Plane ↦ dist (Ψ u) (Ψ v) := by fun_prop
  have heq : badSum n r u v =
      {Ψ | 3 / 2 * r < dist (Ψ u) (Ψ v)} ∩
      ⋃ (m' : ℕ) (k' : Fin m' → ℕ),
        ({Ψ | 1 ≤ m'} ∩ {Ψ | m' ≤ 2 * sliceS0 r (dist (Ψ u) (Ψ v))}) ∩
        ((⋂ j : Fin m', {Ψ | k' j + 1 ≤ sliceH n r (dist (Ψ u) (Ψ v))}) ∩
          {Ψ | ∑ j : Fin m', k' j = sliceS0 r (dist (Ψ u) (Ψ v))}) ∩
        (⋂ j : Fin m', {Ψ | greedyStepStart (sliceLstep n r (dist (Ψ u) (Ψ v))) k' j +
          sliceLstep n r (dist (Ψ u) (Ψ v)) ≤ sliceTmax n r (dist (Ψ u) (Ψ v))}) ∩
        (⋂ (j : Fin m') (t : ℕ),
          ({Ψ | greedyStepStart (sliceLstep n r (dist (Ψ u) (Ψ v))) k' j +
              sliceLstep n r (dist (Ψ u) (Ψ v)) - k' j < t} ∩
            {Ψ | t ≤ greedyStepStart (sliceLstep n r (dist (Ψ u) (Ψ v))) k' j +
              sliceLstep n r (dist (Ψ u) (Ψ v))})ᶜ ∪
          ⋂ (w : Fin n) (_ : w ≠ u) (_ : w ≠ v),
            {Ψ | Ψ w ∈ sliceBox (Ψ u) (Ψ v) n r t}ᶜ) := by
    ext Ψ
    simp only [badSum, Set.mem_inter_iff, Set.mem_iUnion, Set.mem_iInter, Set.mem_union,
      Set.mem_compl_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hd', m', k', h1, h2, h3, h4, h5, h6⟩
      refine ⟨hd', m', k', ⟨⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, h5⟩, fun j t ↦ ?_⟩⟩
      by_cases ht : greedyStepStart (sliceLstep n r (dist (Ψ u) (Ψ v))) k' j +
          sliceLstep n r (dist (Ψ u) (Ψ v)) - k' j < t ∧
          t ≤ greedyStepStart (sliceLstep n r (dist (Ψ u) (Ψ v))) k' j +
            sliceLstep n r (dist (Ψ u) (Ψ v))
      · exact Or.inr fun w hwu hwv ↦ h6 j t ht.1 ht.2 w hwu hwv
      · exact Or.inl ht
    · rintro ⟨hd', m', k', ⟨⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, h5⟩, h6⟩⟩
      refine ⟨hd', m', k', h1, h2, h3, h4, h5, fun j t ht1 ht2 w hwu hwv ↦ ?_⟩
      exact (h6 j t).elim (fun h ↦ absurd ⟨ht1, ht2⟩ h) (fun h ↦ h w hwu hwv)
  rw [heq]
  refine (measurableSet_lt measurable_const hd).inter
    (MeasurableSet.iUnion fun m' ↦ MeasurableSet.iUnion fun k' ↦ ?_)
  let mc (c : ℕ) : Measurable (fun _ : Fin n → Plane ↦ c) := measurable_const
  let ms (j : Fin m') := (measurable_from_top (f := fun L : ℕ ↦ greedyStepStart L k' j + L)).comp hL
  let ml (j : Fin m') :=
    (measurable_from_top (f := fun L : ℕ ↦ greedyStepStart L k' j + L - k' j)).comp hL
  refine ((((MeasurableSet.const (1 ≤ m')).inter (measurableSet_le (mc m') (hS.const_mul 2))).inter
    ((MeasurableSet.iInter fun j : Fin m' ↦ measurableSet_le (mc (k' j + 1)) hH).inter
      (measurableSet_eq_fun (mc (∑ j : Fin m', k' j)) hS))).inter
    (MeasurableSet.iInter fun j : Fin m' ↦ measurableSet_le (ms j) hT)).inter
    (MeasurableSet.iInter fun j : Fin m' ↦ MeasurableSet.iInter fun t : ℕ ↦
      ((measurableSet_lt (ml j) (mc t)).inter (measurableSet_le (mc t) (ms j))).compl.union
        (MeasurableSet.iInter fun w : Fin n ↦ MeasurableSet.iInter fun _ : w ≠ u ↦
          MeasurableSet.iInter fun _ : w ≠ v ↦ (measurableSet_mem_sliceBox n r u v w t).compl))

private lemma measureReal_badSum_le {n : ℕ} {r : ℝ} (hn : 100 ≤ n) (hr : 0 < r)
    (hr_lt : r < Real.sqrt (2 * n)) (hlog : Real.sqrt (Real.log n) / r ≤ 1 / 2000)
    {u v : Fin n} (huv : u ≠ v) :
    (uniformSampleMeasure (Fin n) (uniformSquareMeasure (Real.sqrt n))).real
      (badSum n r u v) ≤ ((n : ℝ) ^ 16)⁻¹ := by
  have hL : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by positivity)
  have : IsProbabilityMeasure (uniformSquareMeasure (Real.sqrt n)) :=
    isProbabilityMeasure_uniformSquareMeasure hL
  refine measureReal_le_of_two_coord_fiber hL (by positivity) u v
    (measurableSet_badSum n r u v) ?_
  intro z hzu hzv
  let x := z ⟨u, by simp⟩; let y := z ⟨v, by simp⟩
  by_cases hd1 : 3 / 2 * r < dist x y
  · have hd0 : 0 < dist x y := by linarith
    set d := dist x y; set Lstep := sliceLstep n r d; set H := sliceH n r d
    set Tmax := sliceTmax n r d; set S0 := sliceS0 r d
    let μRest := uniformSampleMeasure {w : Fin n // w ≠ u ∧ w ≠ v}
      (uniformSquareMeasure (Real.sqrt n))
    let valid (m' : ℕ) : Finset (Fin m' → Fin (S0 + 1)) :=
      Finset.univ.filter fun k ↦
        (∀ j : Fin m', (k j).1 + 1 ≤ H) ∧ (∑ j : Fin m', (k j).1 = S0) ∧
        (∀ j : Fin m', greedyStepStart Lstep (fun i ↦ (k i).1) j + Lstep ≤ Tmax)
    let boxUnion (m' : ℕ) (k : Fin m' → Fin (S0 + 1)) : Set Plane :=
      ⋃ t ∈ (Finset.univ.biUnion fun j : Fin m' ↦
        Finset.Ioc (greedyStepStart Lstep (fun i ↦ (k i).1) j + Lstep - (k j).1)
          (greedyStepStart Lstep (fun i ↦ (k i).1) j + Lstep)), sliceBox x y n r t
    have hsub : {y' | (piPair u v).symm (y', z) ∈ badSum n r u v} ⊆
        ⋃ m' ∈ Finset.Icc 1 (2 * S0), ⋃ k ∈ valid m', {y' | ∀ w, y' w ∉ boxUnion m' k} := by
      intro y' hy'; simp only [Set.mem_ofPred_eq, badSum, piPair_symm_u, piPair_symm_v] at hy'
      obtain ⟨_, m', k', hm1, hm2, hkH, hksum, hkbd, hkempty⟩ := hy'
      have hkle : ∀ j : Fin m', k' j < S0 + 1 := fun j ↦
        Nat.lt_succ_of_le ((Finset.single_le_sum (f := k') (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ j)).trans hksum.le)
      let kf : Fin m' → Fin (S0 + 1) := fun j ↦ ⟨k' j, hkle j⟩
      have hk_eq : (fun i : Fin m' ↦ (kf i).1) = k' := rfl
      refine Set.mem_biUnion (Finset.mem_Icc.mpr ⟨hm1, hm2⟩)
        (Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ kf, hkH, hksum, by
          simpa only [hk_eq] using hkbd⟩) ?_)
      intro w hw_mem; rw [Set.mem_iUnion₂] at hw_mem
      obtain ⟨t, ht, hwt⟩ := hw_mem; rw [Finset.mem_biUnion] at ht
      obtain ⟨j, _, ht⟩ := ht; rw [Finset.mem_Ioc] at ht
      rw [← piPair_symm_rest u v y' z w.2.1 w.2.2] at hwt
      exact hkempty j t ht.1 ht.2 w.1 w.2.1 w.2.2 hwt
    have hsingle : ∀ m' ∈ Finset.Icc 1 (2 * S0), ∀ k ∈ valid m',
        μRest.real {y' | ∀ w, y' w ∉ boxUnion m' k} ≤
          Real.exp (-(32 * (S0 : ℝ) + 16 * Real.log n)) := fun m' _ k hk ↦ by
      obtain ⟨_, hkH, hksum, hkbd⟩ := Finset.mem_filter.mp hk
      obtain ⟨hcard, hmem_bd⟩ :=
        card_disjoint_empty_boxes (Nat.mul_div_le Lstep 2) (fun i ↦ (k i).1) hkH hksum hkbd
      have hU_meas : MeasurableSet (boxUnion m' k) :=
        Finset.measurableSet_biUnion _ fun _ _ ↦ measurableSet_orientedRect _ _ _ _ _ _ _
      have hU_sub : boxUnion m' k ⊆ squareSet (Real.sqrt n) := Set.iUnion₂_subset fun t ht ↦
        sliceBox_subset_square hn hr hr_lt hlog hzu hzv hd1 (hmem_bd t ht).1 (hmem_bd t ht).2
      have hvol := volume_biUnion_sliceBox (n := n) hr hd0
        (Finset.univ.biUnion fun j : Fin m' ↦
          Finset.Ioc (greedyStepStart Lstep (fun i ↦ (k i).1) j + Lstep - (k j).1)
            (greedyStepStart Lstep (fun i ↦ (k i).1) j + Lstep))
      rw [hcard] at hvol
      have ha1 : 128 ≤ sliceB n r d * sliceW n r d := sliceArea_ge_const hr
      have ha2 : 128 * (r * Real.log n / (r + d)) ≤ sliceB n r d * sliceW n r d :=
        sliceArea_ge_log_term hn hr hd0.le
      have havg : 64 + 64 * (r * Real.log n / (r + d)) ≤ sliceB n r d * sliceW n r d := by linarith
      have hS0_frac : 1 / 2 * Real.log n ≤ (S0 : ℝ) * (r * Real.log n / (r + d)) := by
        have hlog0 : 0 ≤ Real.log n := le_trans zero_le_one (one_le_log_of_hundred_le hn)
        have h1 : 1 / 2 ≤ d / (r + d) := by
          rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
        calc 1 / 2 * Real.log n ≤ d / (r + d) * Real.log n := mul_le_mul_of_nonneg_right h1 hlog0
          _ = (d / r) * (r * Real.log n / (r + d)) := by
              field_simp [hr.ne', (show r + d ≠ 0 by linarith)]
          _ ≤ (S0 : ℝ) * (r * Real.log n / (r + d)) :=
              mul_le_mul_of_nonneg_right (Nat.le_ceil (d / r)) (by positivity)
      have hexp_bd : 32 * (S0 : ℝ) + 16 * Real.log n ≤
          (volume : Measure Plane).real (boxUnion m' k) / 2 := by
        rw [hvol]; have := mul_le_mul_of_nonneg_left havg (Nat.cast_nonneg S0); linarith
      exact (measureReal_forall_not_mem_rest_le_exp (by omega) huv hU_meas hU_sub).trans
        (Real.exp_le_exp.mpr (by linarith))
    have hcomb : (2 * (S0 : ℝ)) * (2 : ℝ) ^ (3 * S0) * Real.exp (-(32 * (S0 : ℝ))) ≤ 1 := by
      have h2S : 2 * (S0 : ℝ) ≤ Real.exp (2 * (S0 : ℝ)) := by
        linarith [Real.add_one_le_exp (2 * (S0 : ℝ))]
      have hlog2 : Real.log 2 ≤ 1 :=
        (Real.log_le_log (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)])).trans_eq
          (Real.log_exp 1)
      have h2pow : (2 : ℝ) ^ (3 * S0) ≤ Real.exp (3 * (S0 : ℝ)) := by
        calc (2 : ℝ) ^ (3 * S0) = Real.exp ((3 * S0 : ℕ) * Real.log 2) := by
              rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
          _ ≤ Real.exp (3 * (S0 : ℝ)) := by
              apply Real.exp_le_exp.mpr; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) S0]
      calc (2 * (S0 : ℝ)) * (2 : ℝ) ^ (3 * S0) * Real.exp (-(32 * (S0 : ℝ)))
          ≤ Real.exp (2 * (S0 : ℝ)) * Real.exp (3 * (S0 : ℝ)) * Real.exp (-(32 * (S0 : ℝ))) := by
            gcongr
        _ = Real.exp (-(27 * (S0 : ℝ))) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp 0 := Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α := ℝ) S0])
        _ = 1 := Real.exp_zero
    calc μRest.real _ ≤ μRest.real (⋃ m' ∈ Finset.Icc 1 (2 * S0),
          ⋃ k ∈ valid m', {y' | ∀ w, y' w ∉ boxUnion m' k}) :=
          measureReal_mono hsub (measure_ne_top _ _)
      _ ≤ ∑ m' ∈ Finset.Icc 1 (2 * S0), μRest.real
          (⋃ k ∈ valid m', {y' | ∀ w, y' w ∉ boxUnion m' k}) := measureReal_biUnion_finset_le _ _
      _ ≤ ∑ m' ∈ Finset.Icc 1 (2 * S0),
          ∑ k ∈ valid m', μRest.real {y' | ∀ w, y' w ∉ boxUnion m' k} :=
          Finset.sum_le_sum fun m' _ ↦ measureReal_biUnion_finset_le _ _
      _ ≤ ∑ m' ∈ Finset.Icc 1 (2 * S0),
          ((2 : ℝ) ^ (3 * S0) * Real.exp (-(32 * (S0 : ℝ) + 16 * Real.log n))) := by
          refine Finset.sum_le_sum fun m' hm' ↦ ?_
          calc ∑ k ∈ valid m', μRest.real {y' | ∀ w, y' w ∉ boxUnion m' k}
              ≤ ∑ _k ∈ valid m', Real.exp (-(32 * (S0 : ℝ) + 16 * Real.log n)) :=
                Finset.sum_le_sum fun k hk ↦ hsingle m' hm' k hk
            _ = ((valid m').card : ℝ) * Real.exp (-(32 * (S0 : ℝ) + 16 * Real.log n)) := by simp
            _ ≤ (2 : ℝ) ^ (3 * S0) * Real.exp (-(32 * (S0 : ℝ) + 16 * Real.log n)) := by
                gcongr
                have hcard_le : (valid m').card ≤ 2 ^ (S0 + m') :=
                  (Finset.card_le_card fun k hk ↦ by
                    rw [Finset.mem_filter] at hk ⊢; exact ⟨hk.1, hk.2.2.1⟩).trans
                    (card_tuples_sum_eq_le m' S0)
                have hm2 : m' ≤ 2 * S0 := (Finset.mem_Icc.mp hm').2
                exact_mod_cast hcard_le.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
      _ = ((Finset.Icc 1 (2 * S0)).card : ℝ) *
          ((2 : ℝ) ^ (3 * S0) * Real.exp (-(32 * (S0 : ℝ) + 16 * Real.log n))) := by simp
      _ = ((2 * (S0 : ℝ)) * (2 : ℝ) ^ (3 * S0) * Real.exp (-(32 * (S0 : ℝ)))) *
          Real.exp (-((16 : ℕ) * Real.log n)) := by
          rw [Nat.card_Icc, show 2 * S0 + 1 - 1 = 2 * S0 by omega]
          push_cast; rw [show -(32 * (S0 : ℝ) + 16 * Real.log n) =
            -(32 * (S0 : ℝ)) + -((16 : ℝ) * Real.log n) by ring, Real.exp_add]; ring
      _ ≤ 1 * Real.exp (-((16 : ℕ) * Real.log n)) := by gcongr
      _ = ((n : ℝ) ^ 16)⁻¹ := by rw [one_mul]; exact exp_neg_nat_mul_log (by omega) 16
  · have hemp : {y' | (piPair u v).symm (y', z) ∈ badSum n r u v} = ∅ := by
      ext y'; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, badSum,
        piPair_symm_u, piPair_symm_v]; exact fun ⟨h1, _⟩ ↦ hd1 h1
    rw [hemp, measureReal_empty]; positivity

end BadEvents

/-! ### 3. Deterministic routing, finite-sample theorem, witness, and DMPP Theorem 1.1 -/

section MainTheorems

private lemma exists_walk_length_le_one {V : Type*} (Ψ : V → Plane) {r : ℝ} {a b : V}
    (hab : dist (Ψ a) (Ψ b) ≤ r) :
    ∃ p : (SimpleGraph.geometricGraph Ψ r).Walk a b, p.length ≤ 1 := by
  by_cases h : a = b
  · subst h; exact ⟨SimpleGraph.Walk.nil, Nat.zero_le 1⟩
  · have hadj : (SimpleGraph.geometricGraph Ψ r).Adj a b :=
      (SimpleGraph.geometricGraph_adj Ψ r a b).mpr ⟨h, hab⟩
    exact ⟨SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil, le_rfl⟩

private lemma exists_walk_of_chain {V : Type*} (Ψ : V → Plane) {r : ℝ} {m : ℕ}
    (z : Fin (m + 1) → V)
    (hstep : ∀ j : Fin m, dist (Ψ (z j.castSucc)) (Ψ (z j.succ)) ≤ r) :
    ∃ p : (SimpleGraph.geometricGraph Ψ r).Walk (z 0) (z (Fin.last m)), p.length ≤ m := by
  induction m with
  | zero => exact ⟨SimpleGraph.Walk.nil, le_rfl⟩
  | succ m ih =>
    obtain ⟨p, hp⟩ := ih (fun j ↦ z j.castSucc) (fun j ↦ hstep j.castSucc)
    obtain ⟨q, hq⟩ := exists_walk_length_le_one Ψ (hstep (Fin.last m))
    have h0 : Fin.castSucc (0 : Fin (m + 1)) = (0 : Fin (m + 2)) := rfl
    have hlast : (Fin.last m).succ = Fin.last (m + 1) := rfl
    refine ⟨(p.append q).copy (by rw [h0]) (by rw [hlast]), ?_⟩
    rw [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_append]; omega

private lemma sliceBox_coords {n : ℕ} {r : ℝ} {x y q : Plane} {t : ℕ}
    (hq : q ∈ sliceBox x y n r t) :
    (t : ℝ) * sliceB n r (dist x y) ≤ ⟪q - x, unitDir x y⟫ ∧
    ⟪q - x, unitDir x y⟫ < ((t : ℝ) + 1) * sliceB n r (dist x y) ∧
    |⟪q - x, rot90S (unitDir x y)⟫| ≤ sliceW n r (dist x y) := by
  rw [sliceBox, mem_orientedRect_iff] at hq
  rcases hq with ⟨hs, ht⟩; rw [Set.mem_Ico] at hs; rw [Set.mem_Icc] at ht
  set σ := squareCorridorSign x (unitDir x y) (((t : ℝ) + 1 / 2) * sliceB n r (dist x y))
  change 0 ≤ σ * ⟪q - x, rot90S (unitDir x y)⟫ ∧
    σ * ⟪q - x, rot90S (unitDir x y)⟫ ≤ sliceW n r (dist x y) at ht
  have hσ_abs : |σ| = 1 := by
    rcases squareCorridorSign_eq_one_or_neg_one x (unitDir x y)
      (((t : ℝ) + 1 / 2) * sliceB n r (dist x y)) with h | h <;> simp [σ, h]
  have habs : |⟪q - x, rot90S (unitDir x y)⟫| ≤ sliceW n r (dist x y) := by
    have h1 : |σ * ⟪q - x, rot90S (unitDir x y)⟫| ≤ sliceW n r (dist x y) := by
      rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
    rwa [abs_mul, hσ_abs, one_mul] at h1
  exact ⟨hs.1, hs.2, habs⟩

private lemma sliceBox_step_dist_le {n : ℕ} {r : ℝ} {x y p q : Plane} (hr : 0 < r)
    (hd : 0 < dist x y) (hδ_le : dmppDelta n r (dist x y) ≤ r / 1000)
    (hL_hi : ((sliceLstep n r (dist x y) : ℝ) + 1) * sliceB n r (dist x y) ≤
      r - sliceB n r (dist x y))
    {a b_idx : ℕ} (hab1 : a + 1 ≤ b_idx) (hab2 : b_idx ≤ a + sliceLstep n r (dist x y))
    (hp : a = 0 ∧ p = x ∨ p ∈ sliceBox x y n r a) (hq : q ∈ sliceBox x y n r b_idx) :
    dist p q ≤ r := by
  set d := dist x y; set δ := dmppDelta n r d; set b := sliceB n r d; set w := sliceW n r d
  set Lstep := sliceLstep n r d; set e := unitDir x y
  have hδ0 : 0 < δ := dmppDelta_pos hr
  have hb0 : 0 < b := by unfold b sliceB; positivity
  have hw0 : 0 ≤ w := by unfold w sliceW; positivity
  have h2w_sq : (2 * w) ^ 2 = r * δ := by
    unfold w sliceW
    rw [show 2 * (Real.sqrt (r * δ) / 2) = Real.sqrt (r * δ) by ring, Real.sq_sqrt (by positivity)]
  have hpyth : (r - b) ^ 2 + (2 * w) ^ 2 ≤ r ^ 2 := by rw [h2w_sq]; unfold b sliceB; nlinarith
  obtain ⟨hs1, hs2, ht2⟩ := sliceBox_coords hq
  change (b_idx : ℝ) * b ≤ ⟪q - x, e⟫ at hs1
  change ⟪q - x, e⟫ < ((b_idx : ℝ) + 1) * b at hs2
  change |⟪q - x, rot90S e⟫| ≤ w at ht2
  have hdist_sq : dist p q ^ 2 ≤ (r - b) ^ 2 + (2 * w) ^ 2 := by
    rw [dist_comm, dist_sq_orthonormal (unitDir_norm hd) q p,
      show q - p = (q - x) - (p - x) by abel,
      inner_sub_left (q - x) (p - x) e, inner_sub_left (q - x) (p - x) (rot90S e)]
    rcases hp with ⟨ha0, hpx⟩ | hp_mem
    · rw [hpx, sub_self, inner_zero_left, inner_zero_left, sub_zero, sub_zero]
      have hhi : ((b_idx : ℝ) + 1) * b ≤ r - b := by
        have : (b_idx : ℝ) + 1 ≤ (Lstep : ℝ) + 1 := by
          exact_mod_cast (by omega : b_idx + 1 ≤ Lstep + 1)
        nlinarith
      have h1 : ⟪q - x, e⟫ ^ 2 ≤ (r - b) ^ 2 := by
        have : 0 ≤ ⟪q - x, e⟫ := le_trans (mul_nonneg (Nat.cast_nonneg _) hb0.le) hs1; nlinarith
      have h2 : ⟪q - x, rot90S e⟫ ^ 2 ≤ (2 * w) ^ 2 := by
        rw [← sq_abs]; nlinarith [abs_nonneg ⟪q - x, rot90S e⟫]
      linarith
    · obtain ⟨hs1', hs2', ht2'⟩ := sliceBox_coords hp_mem
      change (a : ℝ) * b ≤ ⟪p - x, e⟫ at hs1'
      change ⟪p - x, e⟫ < ((a : ℝ) + 1) * b at hs2'
      change |⟪p - x, rot90S e⟫| ≤ w at ht2'
      have hdiff_lo : 0 ≤ ⟪q - x, e⟫ - ⟪p - x, e⟫ := by
        have hle : (a : ℝ) + 1 ≤ (b_idx : ℝ) := by exact_mod_cast hab1
        nlinarith
      have hdiff_hi : ⟪q - x, e⟫ - ⟪p - x, e⟫ ≤ r - b := by
        have hle : (b_idx : ℝ) + 1 ≤ (a : ℝ) + (Lstep : ℝ) + 1 := by
          exact_mod_cast (by omega : b_idx + 1 ≤ a + Lstep + 1)
        nlinarith
      have h1 : (⟪q - x, e⟫ - ⟪p - x, e⟫) ^ 2 ≤ (r - b) ^ 2 := by nlinarith
      have h2 : (⟪q - x, rot90S e⟫ - ⟪p - x, rot90S e⟫) ^ 2 ≤ (2 * w) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _)
          (by linarith [abs_sub ⟪q - x, rot90S e⟫ ⟪p - x, rot90S e⟫]) 2
      linarith
  nlinarith [dist_nonneg (x := p) (y := q)]

private lemma tail_bridge_step {n m : ℕ} {r d δ sm tm : ℝ} (hr : 0 < r)
    (hd : 0 < d) (hr_lt : r < d) (hδ0 : 0 < δ) (hδ_le : δ ≤ r / 1000)
    (hsm_lt : sm < d) (hshort : (m : ℝ) * r - sm < 48 * (d / r) * δ)
    (hlast_gt : r ^ 2 < (d - sm) ^ 2 + tm ^ 2) (htm_le : |tm| ≤ Real.sqrt (r * δ) / 2)
    (hgamma : 60 * (δ / r) ≤ dmppGamma n r d * r ^ (-(4 : ℝ) / 3)) :
    m + 2 ≤ ⌈d / r * (1 + dmppGamma n r d * r ^ (-(4 : ℝ) / 3))⌉₊ := by
  have htm2 : tm ^ 2 ≤ r * δ / 4 := by
    have hw2 : (Real.sqrt (r * δ) / 2) ^ 2 = r * δ / 4 := by
      rw [div_pow, Real.sq_sqrt (by positivity)]; ring
    rw [← sq_abs, ← hw2]; exact pow_le_pow_left₀ (abs_nonneg _) htm_le 2
  have hsq2 : (r - δ / 4) ^ 2 < (d - sm) ^ 2 := by
    have : (r - δ / 4) ^ 2 = r ^ 2 - r * δ / 2 + (δ / 4) ^ 2 := by ring
    have : (δ / 4) ^ 2 ≤ r * δ / 4 := by
      calc (δ / 4) ^ 2 = (δ / 4) * (δ / 4) := sq _
        _ ≤ r * (δ / 4) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = r * δ / 4 := by ring
    linarith
  have hd_sub_gt : r - δ / 4 < d - sm := by
    by_contra hle; push Not at hle
    exact not_lt_of_ge (pow_le_pow_left₀ (sub_nonneg.mpr hsm_lt.le) hle 2) hsq2
  have hdr1 : 1 < d / r := (one_lt_div hr).mpr hr_lt
  have hδ_lt : δ < (d / r) * δ := by simpa [one_mul] using mul_lt_mul_of_pos_right hdr1 hδ0
  have h1 : ((m : ℝ) + 1) * r < d + 49 * (d / r) * δ := by linarith
  have h2 : (m + 1 : ℝ) < d / r * (1 + 49 * (δ / r)) := by
    rw [show d / r * (1 + 49 * (δ / r)) = (d + 49 * (d / r) * δ) / r by field_simp [hr.ne']]
    exact (lt_div_iff₀ hr).mpr h1
  have h3 : (m + 1 : ℝ) < d / r * (1 + dmppGamma n r d * r ^ (-(4 : ℝ) / 3)) :=
    lt_of_lt_of_le h2 (mul_le_mul_of_nonneg_left
      (by linarith [div_nonneg hδ0.le hr.le, hgamma]) (by positivity))
  have : m + 1 < ⌈d / r * (1 + dmppGamma n r d * r ^ (-(4 : ℝ) / 3))⌉₊ :=
    Nat.lt_ceil.mpr (by exact_mod_cast h3)
  omega

private lemma good_implies_stretch {n : ℕ} {r : ℝ} (hn : 100 ≤ n) (hr : 0 < r)
    (hr_lt : r < Real.sqrt (2 * n)) (hlog : Real.sqrt (Real.log n) / r ≤ 1 / 2000)
    {Ψ : Fin n → Plane}
    (hsq : ∀ u : Fin n, Ψ u ∈ squareSet (Real.sqrt n))
    (hinj : Function.Injective Ψ)
    (hBridge : ∀ u v : Fin n, u ≠ v → Ψ ∉ badBridge n r u v)
    (hGap : ∀ u v : Fin n, u ≠ v → Ψ ∉ badGap n r u v)
    (hSum : ∀ u v : Fin n, u ≠ v → Ψ ∉ badSum n r u v)
    (u v : Fin n) :
    (SimpleGraph.geometricGraph Ψ r).Reachable u v ∧
    (SimpleGraph.geometricGraph Ψ r).dist u v ≤
      ⌈dist (Ψ u) (Ψ v) / r *
        (1 + dmppGamma n r (dist (Ψ u) (Ψ v)) * r ^ (-(4 : ℝ) / 3))⌉₊ := by
  set d := dist (Ψ u) (Ψ v)
  set rhs := d / r * (1 + dmppGamma n r d * r ^ (-(4 : ℝ) / 3))
  have hγ_pos : 0 < dmppGamma n r d := dmppGamma_pos n r d
  have h1_lt : 1 < 1 + dmppGamma n r d * r ^ (-(4 : ℝ) / 3) := by
    linarith [show 0 < dmppGamma n r d * r ^ (-(4 : ℝ) / 3) by positivity]
  by_cases huv : u = v
  · subst huv; exact ⟨SimpleGraph.Reachable.refl u, by simp⟩
  have hd_pos : 0 < d := dist_pos.mpr fun h ↦ huv (hinj h)
  by_cases hdr : d ≤ r
  · obtain ⟨p, hp⟩ := exists_walk_length_le_one Ψ hdr
    exact ⟨⟨p⟩, (SimpleGraph.dist_le p).trans
      (hp.trans (Nat.succ_le_of_lt (Nat.ceil_pos.mpr (by positivity))))⟩
  push Not at hdr
  by_cases hd32 : d ≤ 3 / 2 * r
  · have hnb := hBridge u v huv
    simp only [badBridge, Set.mem_ofPred_eq, not_and, not_forall, Classical.not_not] at hnb
    obtain ⟨w, _, _, hw_mem⟩ := hnb hdr hd32
    obtain ⟨h1, h2⟩ := dist_le_of_mem_bridgeBox hr hdr hd32 hw_mem
    obtain ⟨p1, hp1⟩ := exists_walk_length_le_one Ψ (by rwa [dist_comm] : dist (Ψ u) (Ψ w) ≤ r)
    obtain ⟨p2, hp2⟩ := exists_walk_length_le_one Ψ h2
    have hrhs1 : 1 < rhs := by
      have : 1 < d / r := (one_lt_div hr).mpr hdr; dsimp only [rhs]; nlinarith
    have : 1 < ⌈rhs⌉₊ := Nat.lt_ceil.mpr (by simpa using hrhs1)
    exact ⟨⟨p1.append p2⟩, (SimpleGraph.dist_le (p1.append p2)).trans
      (by rw [SimpleGraph.Walk.length_append]; omega)⟩
  push Not at hd32
  have hd2 : d ≤ Real.sqrt (2 * n) := by
    rw [Real.sqrt_mul (by norm_num)]
    exact dist_le_sqrt_two_mul_of_mem_square (Real.sqrt_nonneg n) (hsq u) (hsq v)
  obtain ⟨hb0, hb_le, hw0, hw_le, hL248, hH124, hLT, _, hS0_ge, hMbound, hL_hi, hL_lo, _⟩ :=
    sliceParams_bounds hn hr hr_lt hlog hd32 hd2
  set x := Ψ u; set y := Ψ v; set e := unitDir x y
  set δ := dmppDelta n r d; set b := sliceB n r d; set w := sliceW n r d
  set Lstep := sliceLstep n r d; set H := sliceH n r d
  set Tmax := sliceTmax n r d; set S0 := sliceS0 r d
  have hδ0 : 0 < δ := dmppDelta_pos hr
  have hδ_le : δ ≤ r / 1000 := dmppDelta_le_div_thousand hn hr hd_pos.le hlog
  have hNoGap : ∀ i : ℕ, Lstep / 2 ≤ i → i + Lstep / 2 ≤ Tmax + 1 →
      ∃ t, i ≤ t ∧ t < i + Lstep / 2 ∧
        ∃ z : Fin n, z ≠ u ∧ z ≠ v ∧ Ψ z ∈ sliceBox x y n r t := by
    intro i hi1 hi2; by_contra hnone; push Not at hnone
    exact hGap u v huv ⟨hd32, i, hi1, hi2, hnone⟩
  have hNoSum : ¬ ∃ (m' : ℕ) (k' : Fin m' → ℕ),
      1 ≤ m' ∧ m' ≤ 2 * S0 ∧ (∀ j : Fin m', k' j + 1 ≤ Lstep / 2) ∧
      (∑ j : Fin m', k' j = S0) ∧
      (∀ j : Fin m', greedyStepStart Lstep k' j + Lstep ≤ Tmax) ∧
      (∀ j : Fin m', ∀ t : ℕ,
        greedyStepStart Lstep k' j + Lstep - k' j < t →
        t ≤ greedyStepStart Lstep k' j + Lstep →
        ¬ ∃ z : Fin n, z ≠ u ∧ z ≠ v ∧ Ψ z ∈ sliceBox x y n r t) := by
    rintro ⟨m', k', h1, h2, h3, h4, h5, h6⟩
    exact hSum u v huv ⟨hd32, m', k', h1, h2, h3, h4, h5, fun j t ht1 ht2 z hzu hzv hmem ↦
      h6 j t ht1 ht2 ⟨z, hzu, hzv, hmem⟩⟩
  obtain ⟨m, seq, hm_pos, hseq0, hocc, hseq_step, hstop, hseq_le, hshort⟩ :=
    exists_greedy_chain_of_no_gap_no_sum (by omega) hLT (by omega) hMbound _ hNoGap hNoSum
  choose zf hzf_u hzf_v hzf_mem using hocc
  let z : Fin (m + 1) → Fin n := Fin.cons u zf
  have hz_mem : ∀ j : Fin m, Ψ (z j.succ) ∈ sliceBox x y n r (seq j.succ) := fun j ↦ hzf_mem j
  have he_norm : ‖e‖ = 1 := unitDir_norm hd_pos
  have hstep_r : ∀ j : Fin m, dist (Ψ (z j.castSucc)) (Ψ (z j.succ)) ≤ r := fun j ↦ by
    refine sliceBox_step_dist_le hr hd_pos hδ_le hL_hi (hseq_step j).1 (hseq_step j).2 ?_ (hz_mem j)
    by_cases hj0 : j.1 = 0
    · left; have hj_eq : j.castSucc = 0 := Fin.ext hj0
      exact ⟨by rw [hj_eq]; exact hseq0, by rw [hj_eq]; rfl⟩
    · right; let jPrev : Fin m := ⟨j.1 - 1, by omega⟩
      have hj_eq : j.castSucc = jPrev.succ := Fin.ext (by dsimp [jPrev]; omega)
      rw [hj_eq]; exact hz_mem jPrev
  obtain ⟨pMain, hpMain⟩ := exists_walk_of_chain Ψ z hstep_r
  let jLast : Fin m := ⟨m - 1, by omega⟩
  have hlast_eq : Fin.last m = jLast.succ := Fin.ext (by dsimp [jLast]; omega)
  let zm := z (Fin.last m)
  have hzm_eq : zm = z jLast.succ := by dsimp [zm]; rw [hlast_eq]
  have hzm_ne_v : zm ≠ v := by rw [hzm_eq]; exact hzf_v jLast
  have hzm_mem : Ψ zm ∈ sliceBox x y n r (seq (Fin.last m)) := by
    rw [hzm_eq, hlast_eq]; exact hz_mem jLast
  have ⟨hsm_lo, hsm_hi, htm_abs⟩ := sliceBox_coords hzm_mem
  let sm := ⟪Ψ zm - x, e⟫; let tm := ⟪Ψ zm - x, rot90S e⟫
  have hm_le_2S0 : m ≤ 2 * S0 := by
    have : m < 2 * S0 - 1 := Nat.lt_of_mul_lt_mul_right (lt_trans (by omega) hMbound); omega
  have hS0_lt : (S0 : ℝ) < d / r + 1 := Nat.ceil_lt_add_one (by positivity)
  have hshort_real : (m : ℝ) * r - sm < 48 * (d / r) * δ := by
    have hshort' : (m : ℝ) * (Lstep : ℝ) < (seq (Fin.last m) : ℝ) + (S0 : ℝ) := by
      exact_mod_cast hshort
    have hmul_b : (m : ℝ) * ((Lstep : ℝ) * b) < (seq (Fin.last m) : ℝ) * b + (S0 : ℝ) * b := by
      nlinarith
    have hmr_sub : (m : ℝ) * r - (seq (Fin.last m) : ℝ) * b < (3 * (m : ℝ) + (S0 : ℝ)) * b := by
      nlinarith [Nat.cast_nonneg (α := ℝ) m]
    have h3mS0 : 3 * (m : ℝ) + (S0 : ℝ) ≤ 12 * (d / r) := by
      have : (m : ℝ) ≤ 2 * (S0 : ℝ) := by exact_mod_cast hm_le_2S0
      have : 3 / 2 < d / r := (lt_div_iff₀ hr).mpr (by linarith)
      nlinarith
    have hb_eq : b = 4 * δ := rfl
    nlinarith
  have hfl_pos : 1 ≤ ⌊(d - r / 4) / b⌋₊ := Nat.le_floor ((le_div_iff₀ hb0).mpr (by linarith))
  have hsm_lt_d : sm < d := by
    have hfl : (⌊(d - r / 4) / b⌋₊ : ℝ) ≤ (d - r / 4) / b :=
      Nat.floor_le (div_nonneg (by linarith) hb0.le)
    have hT1 : (seq (Fin.last m) : ℝ) + 1 ≤ (⌊(d - r / 4) / b⌋₊ : ℝ) := by
      have : Tmax = ⌊(d - r / 4) / b⌋₊ - 1 := rfl
      exact_mod_cast (by omega : seq (Fin.last m) + 1 ≤ ⌊(d - r / 4) / b⌋₊)
    have := mul_le_mul_of_nonneg_right (hT1.trans hfl) hb0.le
    rw [div_mul_cancel₀ _ hb0.ne'] at this; linarith
  have hgamma_ge := sixty_mul_dmppDelta_div_le_dmppGamma (by omega : 1 ≤ n) hr hd_pos.le
  by_cases hlast_adj : dist (Ψ zm) y ≤ r
  · obtain ⟨pEnd, hpEnd⟩ := exists_walk_length_le_one Ψ hlast_adj
    have hm_lt : (m : ℝ) < rhs := by
      have h2 : (m : ℝ) < d / r * (1 + 48 * (δ / r)) := by
        rw [show d / r * (1 + 48 * (δ / r)) = (d + 48 * (d / r) * δ) / r by field_simp [hr.ne']]
        exact (lt_div_iff₀ hr).mpr (by linarith)
      exact lt_of_lt_of_le h2
        (mul_le_mul_of_nonneg_left (by linarith [div_nonneg hδ0.le hr.le]) (by positivity))
    have hm1_le : m + 1 ≤ ⌈rhs⌉₊ := Nat.succ_le_of_lt (Nat.lt_ceil.mpr hm_lt)
    exact ⟨⟨pMain.append pEnd⟩, (SimpleGraph.dist_le (pMain.append pEnd)).trans
      (by rw [SimpleGraph.Walk.length_append]; omega)⟩
  · push Not at hlast_adj
    have hd_sub_sm : d - sm < 5 / 4 * r := by
      have hfl_gt : (d - r / 4) / b - 1 < (⌊(d - r / 4) / b⌋₊ : ℝ) := by
        linarith [Nat.lt_floor_add_one ((d - r / 4) / b)]
      have hstop' : (⌊(d - r / 4) / b⌋₊ : ℝ) ≤ (seq (Fin.last m) : ℝ) + (Lstep : ℝ) := by
        have : Tmax = ⌊(d - r / 4) / b⌋₊ - 1 := rfl
        exact_mod_cast (by omega : ⌊(d - r / 4) / b⌋₊ ≤ seq (Fin.last m) + Lstep)
      have hmul := mul_lt_mul_of_pos_right (lt_of_lt_of_le hfl_gt hstop') hb0
      rw [sub_mul, div_mul_cancel₀ _ hb0.ne', one_mul, add_mul] at hmul; linarith
    have hdist_zm_le : dist (Ψ zm) y ≤ 3 / 2 * r := by
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [dist_sq_orthonormal he_norm (Ψ zm) y, inner_sub_unitDir hd_pos,
        inner_sub_rot90S_unitDir hd_pos]
      have htm2 : tm ^ 2 ≤ (r / 60) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (htm_abs.trans hw_le) 2
      have hsm2 : (sm - d) ^ 2 ≤ (5 / 4 * r) ^ 2 := by
        rw [show (sm - d) ^ 2 = (d - sm) ^ 2 by ring]
        exact pow_le_pow_left₀ (by linarith) hd_sub_sm.le 2
      have hnum : (5 / 4 * r) ^ 2 + (r / 60) ^ 2 ≤ (3 / 2 * r) ^ 2 := by
        calc (5 / 4 * r) ^ 2 + (r / 60) ^ 2 = (2813 / 1800 : ℝ) * r ^ 2 := by ring
          _ ≤ (9 / 4 : ℝ) * r ^ 2 := mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg r)
          _ = (3 / 2 * r) ^ 2 := by ring
      exact (add_le_add hsm2 htm2).trans hnum
    have hnb := hBridge zm v hzm_ne_v
    simp only [badBridge, Set.mem_ofPred_eq, not_and, not_forall, Classical.not_not] at hnb
    obtain ⟨wEnd, _, _, hw_mem⟩ := hnb hlast_adj hdist_zm_le
    obtain ⟨h1, h2⟩ := dist_le_of_mem_bridgeBox hr hlast_adj hdist_zm_le hw_mem
    obtain ⟨p1, hp1⟩ := exists_walk_length_le_one Ψ (by rwa [dist_comm] : dist (Ψ zm) (Ψ wEnd) ≤ r)
    obtain ⟨p2, hp2⟩ := exists_walk_length_le_one Ψ h2
    have hlast_sq : r ^ 2 < (d - sm) ^ 2 + tm ^ 2 := by
      have h := dist_sq_orthonormal he_norm (Ψ zm) y
      rw [inner_sub_unitDir hd_pos, inner_sub_rot90S_unitDir hd_pos] at h
      have : r ^ 2 < dist (Ψ zm) y ^ 2 := pow_lt_pow_left₀ hlast_adj hr.le (by norm_num)
      have : (sm - d) ^ 2 = (d - sm) ^ 2 := by ring
      linarith
    have hm2_le : m + 2 ≤ ⌈rhs⌉₊ :=
      tail_bridge_step hr hd_pos hdr hδ0 hδ_le hsm_lt_d hshort_real hlast_sq htm_abs hgamma_ge
    exact ⟨⟨pMain.append (p1.append p2)⟩,
      (SimpleGraph.dist_le (pMain.append (p1.append p2))).trans
      (by rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_append]; omega)⟩

private lemma ae_all_mem_squareSet {n : ℕ} (hn : 0 < n) :
    ∀ᵐ Ψ ∂uniformSampleMeasure (Fin n) (uniformSquareMeasure (Real.sqrt n)),
      ∀ u : Fin n, Ψ u ∈ squareSet (Real.sqrt n) := by
  have : IsProbabilityMeasure (uniformSquareMeasure (Real.sqrt n)) :=
    isProbabilityMeasure_uniformSquareMeasure (Real.sqrt_pos.mpr (by positivity))
  rw [ae_all_iff]; intro u
  exact (measurePreserving_eval_uniformSampleMeasure (uniformSquareMeasure (Real.sqrt n)) u
    ).quasiMeasurePreserving.ae (uniformSquareMeasure_ae_mem_square (Real.sqrt n))

/-- **Complete-graph regime**: when $r \ge \sqrt{2 n}$ ($n \ge 1$), every pair of vertices in
$[-\sqrt{n}/2, \sqrt{n}/2]^2$ lies within distance $r$, so the DMPP stretch bound holds with
exact probability $1$. -/
theorem measureReal_dmpp_stretch_eq_one_of_le_radius {n : ℕ} {r : ℝ}
    (hn : 0 < n) (hr : Real.sqrt (2 * n) ≤ r) :
    (uniformSampleMeasure (Fin n) (uniformSquareMeasure (Real.sqrt n))).real
      {Ψ : Fin n → EuclideanSpace ℝ (Fin 2) |
        ∀ u v : Fin n,
          (SimpleGraph.geometricGraph Ψ r).Reachable u v ∧
          (SimpleGraph.geometricGraph Ψ r).dist u v ≤
            ⌈dist (Ψ u) (Ψ v) / r *
              (1 + dmppGamma n r (dist (Ψ u) (Ψ v)) * r ^ (-(4 : ℝ) / 3))⌉₊} = 1 := by
  have hL : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by positivity)
  have hr_pos : 0 < r := lt_of_lt_of_le (Real.sqrt_pos.mpr (by positivity)) hr
  have : IsProbabilityMeasure (uniformSquareMeasure (Real.sqrt n)) :=
    isProbabilityMeasure_uniformSquareMeasure hL
  have hcongr : ({Ψ : Fin n → Plane |
        ∀ u v : Fin n,
          (SimpleGraph.geometricGraph Ψ r).Reachable u v ∧
          (SimpleGraph.geometricGraph Ψ r).dist u v ≤
            ⌈dist (Ψ u) (Ψ v) / r *
              (1 + dmppGamma n r (dist (Ψ u) (Ψ v)) * r ^ (-(4 : ℝ) / 3))⌉₊} :
      Set (Fin n → Plane)) =ᵐ[uniformSampleMeasure (Fin n) (uniformSquareMeasure (Real.sqrt n))]
      Set.univ := by
    filter_upwards [ae_all_mem_squareSet hn, ae_injective_uniformSquareMeasure (ι := Fin n) hL]
      with Ψ hΨ_sq hΨ_inj
    refine iff_of_true (fun u v ↦ ?_) trivial
    by_cases huv : u = v
    · subst huv; exact ⟨SimpleGraph.Reachable.refl u, by simp⟩
    · have hd_pos : 0 < dist (Ψ u) (Ψ v) := dist_pos.mpr fun h ↦ huv (hΨ_inj h)
      have hd_le : dist (Ψ u) (Ψ v) ≤ r :=
        ((dist_le_sqrt_two_mul_of_mem_square hL.le (hΨ_sq u) (hΨ_sq v)).trans_eq
          (Real.sqrt_mul (by norm_num) n).symm).trans hr
      obtain ⟨p, hp⟩ := exists_walk_length_le_one Ψ hd_le
      have hγ : 0 < dmppGamma n r (dist (Ψ u) (Ψ v)) := dmppGamma_pos n r _
      exact ⟨⟨p⟩, (SimpleGraph.dist_le p).trans
        (hp.trans (Nat.succ_le_of_lt (Nat.ceil_pos.mpr (by positivity))))⟩
  rw [measureReal_congr hcongr, probReal_univ]

/-- Nontrivial finite witness on `Fin 2` at radius `2 = √(2 · 2)`: the DMPP stretch event holds
with probability `1`. -/
theorem measureReal_dmpp_stretch_fin_two :
    (uniformSampleMeasure (Fin 2) (uniformSquareMeasure (Real.sqrt 2))).real
      {Ψ : Fin 2 → EuclideanSpace ℝ (Fin 2) |
        ∀ u v : Fin 2,
          (SimpleGraph.geometricGraph Ψ 2).Reachable u v ∧
          (SimpleGraph.geometricGraph Ψ 2).dist u v ≤
            ⌈dist (Ψ u) (Ψ v) / 2 *
              (1 + dmppGamma 2 2 (dist (Ψ u) (Ψ v)) * (2 : ℝ) ^ (-(4 : ℝ) / 3))⌉₊} = 1 :=
  measureReal_dmpp_stretch_eq_one_of_le_radius (n := 2) (r := 2) (by norm_num) (by
    rw [show (2 : ℝ) * (2 : ℕ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)])

/-- **Finite-sample DMPP graph-distance stretch bound**: for all $n \ge 100$ and $r > 0$ with
$\sqrt{\log n}/r \le 1/2000$, the DMPP stretch bound holds simultaneously for all vertex pairs
with probability at least $1 - 3/n$. -/
theorem one_sub_le_measureReal_dmpp_graph_dist_stretch {n : ℕ} {r : ℝ}
    (hn : 100 ≤ n) (hr : 0 < r) (hlog : Real.sqrt (Real.log n) / r ≤ 1 / 2000) :
    1 - 3 / (n : ℝ) ≤
      (uniformSampleMeasure (Fin n) (uniformSquareMeasure (Real.sqrt n))).real
        {Ψ : Fin n → EuclideanSpace ℝ (Fin 2) |
          ∀ u v : Fin n,
            (SimpleGraph.geometricGraph Ψ r).Reachable u v ∧
            (SimpleGraph.geometricGraph Ψ r).dist u v ≤
              ⌈dist (Ψ u) (Ψ v) / r *
                (1 + dmppGamma n r (dist (Ψ u) (Ψ v)) * r ^ (-(4 : ℝ) / 3))⌉₊} := by
  by_cases hreg : Real.sqrt (2 * n) ≤ r
  · rw [measureReal_dmpp_stretch_eq_one_of_le_radius (by omega) hreg]
    linarith [show 0 ≤ 3 / (n : ℝ) by positivity]
  push Not at hreg
  have hL : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by positivity)
  have : IsProbabilityMeasure (uniformSquareMeasure (Real.sqrt n)) :=
    isProbabilityMeasure_uniformSquareMeasure hL
  let μ := uniformSampleMeasure (Fin n) (uniformSquareMeasure (Real.sqrt n))
  let pairs : Finset (Fin n × Fin n) := Finset.univ.filter fun p ↦ p.1 ≠ p.2
  let EBridge : Set (Fin n → Plane) := ⋃ p ∈ pairs, badBridge n r p.1 p.2
  let EGap : Set (Fin n → Plane) := ⋃ p ∈ pairs, badGap n r p.1 p.2
  let ESum : Set (Fin n → Plane) := ⋃ p ∈ pairs, badSum n r p.1 p.2
  let badAll : Set (Fin n → Plane) := (EBridge ∪ EGap) ∪ ESum
  have hbadAll_meas : MeasurableSet badAll :=
    ((Finset.measurableSet_biUnion _ fun p _ ↦ measurableSet_badBridge n r p.1 p.2).union
      (Finset.measurableSet_biUnion _ fun p _ ↦ measurableSet_badGap n r p.1 p.2)).union
      (Finset.measurableSet_biUnion _ fun p _ ↦ measurableSet_badSum n r p.1 p.2)
  have hpairs_card : (pairs.card : ℝ) ≤ (n : ℝ) ^ 2 := by
    have : pairs.card ≤ n * n :=
      (Finset.card_filter_le _ _).trans (by simp [Fintype.card_prod, Fintype.card_fin])
    exact_mod_cast (by simpa [sq] using this : pairs.card ≤ n ^ 2)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hpair_bd : ∀ (f : Fin n → Fin n → Set (Fin n → Plane)) (c : ℝ),
      0 ≤ c → (∀ p ∈ pairs, μ.real (f p.1 p.2) ≤ c) → (n : ℝ) ^ 2 * c ≤ 1 / (n : ℝ) →
      μ.real (⋃ p ∈ pairs, f p.1 p.2) ≤ 1 / (n : ℝ) := fun f c hc hpt htot ↦
    calc μ.real (⋃ p ∈ pairs, f p.1 p.2)
        ≤ ∑ p ∈ pairs, μ.real (f p.1 p.2) := measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _p ∈ pairs, c := Finset.sum_le_sum hpt
      _ = (pairs.card : ℝ) * c := by simp
      _ ≤ (n : ℝ) ^ 2 * c := by gcongr
      _ ≤ 1 / (n : ℝ) := htot
  have hbr_bd : μ.real EBridge ≤ 1 / (n : ℝ) :=
    hpair_bd (badBridge n r) ((n : ℝ) ^ 5)⁻¹ (by positivity)
      (fun p hp ↦ measureReal_badBridge_le hn hr hreg hlog (Finset.mem_filter.mp hp).2) <| by
        rw [div_eq_mul_inv, one_mul, mul_inv_le_iff₀ (pow_pos hn_pos 5)]
        have : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 4 := pow_le_pow_right₀ hn1 (by norm_num)
        have : (n : ℝ)⁻¹ * (n : ℝ) ^ 5 = (n : ℝ) ^ 4 := by field_simp [hn_pos.ne']
        linarith
  have hgap_bd : μ.real EGap ≤ 1 / (n : ℝ) :=
    hpair_bd (badGap n r) ((n : ℝ) * ((n : ℝ) ^ 8)⁻¹) (by positivity)
      (fun p hp ↦ measureReal_badGap_le hn hr hreg hlog (Finset.mem_filter.mp hp).2) <| by
        rw [div_eq_mul_inv, one_mul, ← mul_assoc, mul_inv_le_iff₀ (pow_pos hn_pos 8)]
        have : (n : ℝ) ^ 3 ≤ (n : ℝ) ^ 7 := pow_le_pow_right₀ hn1 (by norm_num)
        have : (n : ℝ)⁻¹ * (n : ℝ) ^ 8 = (n : ℝ) ^ 7 := by field_simp [hn_pos.ne']
        nlinarith
  have hsum_bd : μ.real ESum ≤ 1 / (n : ℝ) :=
    hpair_bd (badSum n r) ((n : ℝ) ^ 16)⁻¹ (by positivity)
      (fun p hp ↦ measureReal_badSum_le hn hr hreg hlog (Finset.mem_filter.mp hp).2) <| by
        rw [div_eq_mul_inv, one_mul, mul_inv_le_iff₀ (pow_pos hn_pos 16)]
        have : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 15 := pow_le_pow_right₀ hn1 (by norm_num)
        have : (n : ℝ)⁻¹ * (n : ℝ) ^ 16 = (n : ℝ) ^ 15 := by field_simp [hn_pos.ne']
        linarith
  have hbad_le : μ.real badAll ≤ 3 / (n : ℝ) := by
    have h1 := measureReal_union_le (μ := μ) (EBridge ∪ EGap) ESum
    have h2 := measureReal_union_le (μ := μ) EBridge EGap
    have : 1 / (n : ℝ) + 1 / (n : ℝ) + 1 / (n : ℝ) = 3 / (n : ℝ) := by ring
    linarith
  let good0 : Set (Fin n → Plane) :=
    {Ψ | (∀ u : Fin n, Ψ u ∈ squareSet (Real.sqrt n)) ∧ Function.Injective Ψ}
  have hsub_target : good0 ∩ badAllᶜ ⊆
      {Ψ : Fin n → Plane |
        ∀ u v : Fin n,
          (SimpleGraph.geometricGraph Ψ r).Reachable u v ∧
          (SimpleGraph.geometricGraph Ψ r).dist u v ≤
            ⌈dist (Ψ u) (Ψ v) / r *
              (1 + dmppGamma n r (dist (Ψ u) (Ψ v)) * r ^ (-(4 : ℝ) / 3))⌉₊} := by
    rintro Ψ ⟨⟨hsq', hinj'⟩, hnbad⟩ u v
    exact good_implies_stretch hn hr hreg hlog hsq' hinj'
      (fun a b hab h ↦ hnbad <| Or.inl <| Or.inl <|
        Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ (a, b), hab⟩) h)
      (fun a b hab h ↦ hnbad <| Or.inl <| Or.inr <|
        Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ (a, b), hab⟩) h)
      (fun a b hab h ↦ hnbad <| Or.inr <|
        Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ (a, b), hab⟩) h) u v
  have hcongr : (good0 ∩ badAllᶜ : Set (Fin n → Plane)) =ᵐ[μ] badAllᶜ := by
    filter_upwards [ae_all_mem_squareSet (by omega : 0 < n),
      ae_injective_uniformSquareMeasure (ι := Fin n) hL] with Ψ h1 h2; simp [good0, h1, h2]
  calc 1 - 3 / (n : ℝ) ≤ 1 - μ.real badAll := by linarith
    _ = μ.real badAllᶜ := (probReal_compl_eq_one_sub hbadAll_meas).symm
    _ = μ.real (good0 ∩ badAllᶜ) := (measureReal_congr hcongr).symm
    _ ≤ μ.real _ := measureReal_mono hsub_target

/-- **Díaz–Mitsche–Perarnau–Pérez-Giménez (DMPP) graph-distance stretch theorem**: for any
radius sequence $r(n) > 0$ with $\sqrt{\log n} / r(n) \to 0$, the planar random geometric graph
on $n$ i.i.d.\ uniform vertices in $[-\sqrt{n}/2, \sqrt{n}/2]^2$ satisfies simultaneously for all
pairs $u, v$, with probability tending to $1$, that $u$ and $v$ are connected and
$\mathrm{dist}_G(u, v) \le \lceil (\|x_u - x_v\| / r(n))(1 + \gamma(n, r(n), \|x_u - x_v\|)
r(n)^{-4/3}) \rceil$. -/
theorem tendsto_measureReal_dmpp_graph_dist_stretch {r : ℕ → ℝ}
    (hr_pos : ∀ᶠ n in Filter.atTop, 0 < r n)
    (hr_lim : Filter.Tendsto (fun n : ℕ ↦ Real.sqrt (Real.log n) / r n)
      Filter.atTop (nhds 0)) :
    Filter.Tendsto
      (fun n : ℕ ↦ (uniformSampleMeasure (Fin n) (uniformSquareMeasure (Real.sqrt n))).real
        {Ψ : Fin n → EuclideanSpace ℝ (Fin 2) |
          ∀ u v : Fin n,
            (SimpleGraph.geometricGraph Ψ (r n)).Reachable u v ∧
            (SimpleGraph.geometricGraph Ψ (r n)).dist u v ≤
              ⌈dist (Ψ u) (Ψ v) / r n *
                (1 + dmppGamma n (r n) (dist (Ψ u) (Ψ v)) * (r n) ^ (-(4 : ℝ) / 3))⌉₊})
      Filter.atTop (nhds 1) := by
  have hlo : Filter.Tendsto (fun n : ℕ ↦ 1 - 3 / (n : ℝ)) Filter.atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_const_div_atTop_nhds_zero_nat 3)
  have hsmall : ∀ᶠ n : ℕ in Filter.atTop, Real.sqrt (Real.log n) / r n ≤ 1 / 2000 :=
    hr_lim.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2000))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 100, hr_pos, hsmall] with n hn hrp hs
    exact one_sub_le_measureReal_dmpp_graph_dist_stretch hn hrp hs
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hL : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by positivity)
    have : IsProbabilityMeasure (uniformSquareMeasure (Real.sqrt n)) :=
      isProbabilityMeasure_uniformSquareMeasure hL
    exact measureReal_le_one

end MainTheorems

end ProbabilityTheory
