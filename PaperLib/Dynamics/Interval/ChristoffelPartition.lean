module

public import PaperLib.Dynamics.Interval.ChristoffelGapMap

import Mathlib.Data.Finset.Sort
import Mathlib.Topology.Order.Compact

/-!
# Christoffel Symbolic Dynamics and Half-Line Covering for Riccati–Möbius Gap Maps

This module develops the symbolic dynamics and half-line regime decomposition for the
threshold-switched scalar Riccati–Möbius gap map $T_z(x) = \varphi_1(x)$ ($x > z$) and
$\varphi_0(x) = x + 1$ ($x \le z$) for $\theta > 0$ on $[0, \infty)$:

1. **Rational rotation plateau characterization**: for coprime $a, b \ge 1$ with central word
   $p = \mathrm{centralWord}\,a\,b$, we prove
   $\rho(T_z) = b / (a + b) \iff z \in [y_{01p}, y_{10p}]$, together with exact diagonal periodic
   itineraries (`Dynamics.riccati_diagonal_itinerary_of_mem_christoffelInterval`), global eventual
   periodicity (`Dynamics.riccati_eventually_periodic_of_mem_christoffelInterval`), and tail
   coalescence at the exceptional right endpoint
   (`Dynamics.riccati_exceptional_itinerary_at_one_zero_christoffel`).
2. **Irrational rotation characterization & half-line covering**: irrational
   $\rho(T_z) \in (0, 1)$ forces `Dynamics.IsRiccatiSturmianPoint`, yielding the covering
   `Dynamics.riccati_halfLine_partition` of $[0, \infty)$ by $[0, y_1)$, $\{y_1\}$, Christoffel
   intervals $[y_{01p}, y_{10p})$, exceptional right endpoints $\{y_{10p}\}$, and Sturmian points,
   together with separation at $y_1$.
3. **Examples and separation lemmas**: small Christoffel central words (`[]`, `[false]`,
   `[false, true, false]`), non-centrality of `[true, false]`, and non-membership of $y_1$ in
   Christoffel intervals and Sturmian points.

## Main declarations

- `Dynamics.riccatiRotNum_eq_div_iff_mem_Icc`
- `Dynamics.riccati_diagonal_itinerary_of_mem_christoffelInterval`
- `Dynamics.riccati_eventually_periodic_of_mem_christoffelInterval`
- `Dynamics.riccati_exceptional_itinerary_at_one_zero_christoffel`
- `Dynamics.riccati_halfLine_partition`
- `Dynamics.isChristoffelCentralWord_nil`, `Dynamics.isChristoffelCentralWord_false`,
  `Dynamics.isChristoffelCentralWord_false_true_false`,
  `Dynamics.not_isChristoffelCentralWord_true_false`,
  `Dynamics.not_mem_christoffelInterval_active_fixedPt`,
  `Dynamics.not_isRiccatiSturmianPoint_active_fixedPt`
-/

public section

namespace Dynamics

open Filter Function Set
open scoped Topology

/-! ### 1. Exact Plateau Characterization $\rho(T_z) = b / (a + b) \iff z \in [y_{01p}, y_{10p}]$ -/

section RationalPlateau

private lemma upperChristoffel_eq_rotate_lower {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hcop : Nat.Coprime a b) :
    ∃ k, List.upperChristoffel a b = (List.lowerChristoffel a b).rotate k := by
  obtain ⟨k, hk⟩ := List.isCyclicShift_lowerChristoffel_zero_one_central ha hb hcop
  refine ⟨k + 1, ?_⟩
  rw [← List.rotate_rotate, ← hk, List.upperChristoffel_eq_true_append_central_append_false ha hb
    hcop]
  simp

private lemma actCount_lower_periodic_of_eq_b {θ z : ℝ} (hθ : 0 < θ)
    (hz : riccatiFixedPt θ [true] < z) {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hcop : Nat.Coprime a b) (hrot : riccatiRotNum θ z = (b : ℝ) / (a + b : ℝ))
    (hb_eq : riccatiActCount θ z (riccatiActive θ z) (a + b) = b) :
    ∀ t : ℕ, thresholdAction riccatiPassive (riccatiActive θ) z (riccatiActive θ z) t =
      List.periodicWord (List.lowerChristoffel a b)
        (by intro h; have := congrArg List.length h; simp at this; omega) t := by
  have hpos : 0 < a + b := by omega
  have hab_pos : (0 : ℝ) < (a + b : ℝ) := by positivity
  have hmul_eq : ∀ k : ℕ, riccatiActCount θ z (riccatiActive θ z) (k * (a + b)) = k * b := by
    intro k
    rcases eq_or_ne k 0 with rfl | hk0
    · simp [riccatiActCount_def]
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
      have hlo := (riccatiActCount_lower_mul_bounds hθ hz k (a + b)).1
      rw [hb_eq] at hlo
      have hhi := (riccatiRotNum_lower_bounds hθ hz (n := k * (a + b)) (by nlinarith)).1
      rw [hrot] at hhi
      have hhi' : (riccatiActCount θ z (riccatiActive θ z) (k * (a + b)) : ℝ) ≤ (k * b : ℕ) := by
        have hcalc : ((k * (a + b) : ℕ) : ℝ) * ((b : ℝ) / (a + b : ℝ)) = (k * b : ℕ) := by
          push_cast; field_simp [hab_pos.ne']
        linarith
      have hhi_nat : riccatiActCount θ z (riccatiActive θ z) (k * (a + b)) ≤ k * b := by
        exact_mod_cast hhi'
      omega
  have hcnt_all : ∀ n : ℕ, riccatiActCount θ z (riccatiActive θ z) n = (n * b) / (a + b) := by
    intro n
    by_cases hdvd : (a + b) ∣ n
    · obtain ⟨k, rfl⟩ := hdvd
      rw [Nat.mul_comm (a + b) k, hmul_eq k, Nat.mul_assoc, Nat.mul_comm (a + b) b,
        ← Nat.mul_assoc, Nat.mul_div_cancel _ hpos]
    · exact actCount_lower_eq_div_of_rotNum_eq hθ hz ha hb hcop hrot hdvd
  intro t
  rw [thresholdAction_eq_decide_actCount_gt, hcnt_all (t + 1), hcnt_all t, List.periodicWord_def]
  set q := t / (a + b)
  set r := t % (a + b)
  have hr : r < a + b := Nat.mod_lt t hpos
  have ht : t = q * (a + b) + r := (Nat.div_add_mod t (a + b)).symm.trans (by rw [Nat.mul_comm])
  have hlen : (List.lowerChristoffel a b).length = a + b := List.length_lowerChristoffel a b
  have hget : (List.lowerChristoffel a b)[t % (List.lowerChristoffel a b).length]'(Nat.mod_lt _
      (by simpa [hlen] using hpos)) =
      decide (((r + 1) * b) / (a + b) > (r * b) / (a + b)) := by
    simpa only [hlen] using List.getElem_lowerChristoffel a b (i := r) hr
  rw [hget, ht]
  have h1 : ((q * (a + b) + r) * b) / (a + b) = q * b + (r * b) / (a + b) := by
    rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (a + b) b, ← Nat.mul_assoc,
      Nat.mul_comm (q * b) (a + b), Nat.mul_add_div hpos]
  have h2 : ((q * (a + b) + r + 1) * b) / (a + b) = q * b + ((r + 1) * b) / (a + b) := by
    rw [show q * (a + b) + r + 1 = q * (a + b) + (r + 1) by omega, Nat.add_mul, Nat.mul_assoc,
      Nat.mul_comm (a + b) b, ← Nat.mul_assoc, Nat.mul_comm (q * b) (a + b), Nat.mul_add_div hpos]
  rw [h1, h2]; congr 1; exact propext (by omega)

private lemma actCount_upper_periodic_of_eq_b {θ z : ℝ} (hθ : 0 < θ)
    (hz : riccatiFixedPt θ [true] < z) {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hcop : Nat.Coprime a b) (hrot : riccatiRotNum θ z = (b : ℝ) / (a + b : ℝ))
    (hb_eq : riccatiActCount θ z (z + 1) (a + b) = b) :
    ∀ t : ℕ, thresholdAction riccatiPassive (riccatiActive θ) z (z + 1) t =
      List.periodicWord (List.upperChristoffel a b)
        (by intro h; have := congrArg List.length h; simp at this; omega) t := by
  have hpos : 0 < a + b := by omega
  have hab_pos : (0 : ℝ) < (a + b : ℝ) := by positivity
  have hmul_eq : ∀ k : ℕ, riccatiActCount θ z (z + 1) (k * (a + b)) = k * b := by
    intro k
    rcases eq_or_ne k 0 with rfl | hk0
    · simp [riccatiActCount_def]
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
      have hhi := (riccatiActCount_upper_mul_bounds hθ hz k (a + b) hk1).2
      rw [hb_eq] at hhi
      have hlo := (riccatiRotNum_upper_bounds hθ hz (n := k * (a + b)) (by nlinarith)).2
      rw [hrot] at hlo
      have hlo' : ((k * b : ℕ) : ℝ) ≤ (riccatiActCount θ z (z + 1) (k * (a + b)) : ℝ) := by
        have hcalc : ((k * (a + b) : ℕ) : ℝ) * ((b : ℝ) / (a + b : ℝ)) = (k * b : ℕ) := by
          push_cast; field_simp [hab_pos.ne']
        linarith
      have hlo_nat : k * b ≤ riccatiActCount θ z (z + 1) (k * (a + b)) := by exact_mod_cast hlo'
      omega
  have hcnt_all : ∀ n : ℕ, riccatiActCount θ z (z + 1) n =
      if (a + b) ∣ n then (n * b) / (a + b) else (n * b) / (a + b) + 1 := by
    intro n
    by_cases hdvd : (a + b) ∣ n
    · simp only [hdvd, ↓reduceIte]
      obtain ⟨k, rfl⟩ := hdvd
      rw [Nat.mul_comm (a + b) k, hmul_eq k, Nat.mul_assoc, Nat.mul_comm (a + b) b,
        ← Nat.mul_assoc, Nat.mul_div_cancel _ hpos]
    · simp only [hdvd, ↓reduceIte]
      exact actCount_upper_eq_div_add_one_of_rotNum_eq hθ hz ha hb hcop hrot hdvd
  intro t
  rw [thresholdAction_eq_decide_actCount_gt, hcnt_all (t + 1), hcnt_all t, List.periodicWord_def]
  set q := t / (a + b)
  set r := t % (a + b)
  have hr : r < a + b := Nat.mod_lt t hpos
  have ht : t = q * (a + b) + r := (Nat.div_add_mod t (a + b)).symm.trans (by rw [Nat.mul_comm])
  have hlen : (List.upperChristoffel a b).length = a + b := List.length_upperChristoffel a b
  have hup : List.upperChristoffel a b = true :: List.centralWord a b ++ [false] :=
    List.upperChristoffel_eq_true_append_central_append_false ha hb hcop
  have h1 : ((q * (a + b) + r) * b) / (a + b) = q * b + (r * b) / (a + b) := by
    rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (a + b) b, ← Nat.mul_assoc,
      Nat.mul_comm (q * b) (a + b), Nat.mul_add_div hpos]
  have h2 : ((q * (a + b) + r + 1) * b) / (a + b) = q * b + ((r + 1) * b) / (a + b) := by
    rw [show q * (a + b) + r + 1 = q * (a + b) + (r + 1) by omega, Nat.add_mul, Nat.mul_assoc,
      Nat.mul_comm (a + b) b, ← Nat.mul_assoc, Nat.mul_comm (q * b) (a + b), Nat.mul_add_div hpos]
  have hget : (List.upperChristoffel a b)[t % (List.upperChristoffel a b).length]'(Nat.mod_lt _
      (by simpa [hlen] using hpos)) =
      (true :: List.centralWord a b ++ [false])[r]'(by simp [List.length_centralWord]; omega) := by
    have hlen_r : (true :: List.centralWord a b ++ [false]).length = a + b := by
      rw [← hup, hlen]
    simp only [hup, hlen_r]; rfl
  rw [hget]
  by_cases hr0 : r = 0
  · have hd0 : (a + b) ∣ t := ⟨q, by rw [ht, hr0, add_zero, Nat.mul_comm]⟩
    have hd1 : ¬ (a + b) ∣ (t + 1) := fun h ↦ by
      have : (a + b) ∣ 1 := (Nat.dvd_add_right hd0).mp h
      have := Nat.le_of_dvd (by omega) this; omega
    simp only [hd0, hd1, ↓reduceIte, hr0, List.cons_append, List.getElem_cons_zero]
    rw [ht, h1, h2, hr0]; simp
  · by_cases hrl : r = a + b - 1
    · have hd0 : ¬ (a + b) ∣ t := fun h ↦ by
        have hmod : t % (a + b) = 0 := Nat.mod_eq_zero_of_dvd h; omega
      have hd1 : (a + b) ∣ (t + 1) := ⟨q + 1, by
        have hmul : (a + b) * (q + 1) = q * (a + b) + (a + b) := by ring
        omega⟩
      simp only [hd0, hd1, ↓reduceIte]
      have hrhs : (true :: List.centralWord a b ++ [false])[r]'(by
          simp [List.length_centralWord]; omega) = false := by
        have hlen_c : (true :: List.centralWord a b).length = a + b - 1 := by
          simp [List.length_centralWord]; omega
        rw [List.getElem_append_right (by omega : (true :: List.centralWord a b).length ≤ r)]
        simp [hlen_c, hrl]
      rw [hrhs, ht, h1, h2, hrl, show a + b - 1 + 1 = a + b by omega,
        Nat.mul_div_cancel_left b hpos, pred_mul_div_add ha hb]
      exact decide_eq_false (by omega)
    · have hd0 : ¬ (a + b) ∣ t := fun h ↦ by
        have hmod : t % (a + b) = 0 := Nat.mod_eq_zero_of_dvd h; omega
      have hd1 : ¬ (a + b) ∣ (t + 1) := fun h ↦ by
        have hmod : (t + 1) % (a + b) = 0 := Nat.mod_eq_zero_of_dvd h
        have : (t + 1) % (a + b) = r + 1 := by
          rw [ht, show q * (a + b) + r + 1 = (r + 1) + (a + b) * q by ring,
            Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
        omega
      simp only [hd0, hd1, ↓reduceIte]
      have hmid : r - 1 < (List.centralWord a b).length := by simp [List.length_centralWord]; omega
      have hrhs : (true :: List.centralWord a b ++ [false])[r]'(by
          simp [List.length_centralWord]; omega) = (List.centralWord a b)[r - 1]'hmid := by
        rw [List.getElem_append_left (by simp [List.length_centralWord]; omega)]
        obtain ⟨s, hs⟩ := Nat.exists_eq_succ_of_ne_zero hr0
        simp [hs]
      rw [hrhs, List.getElem_centralWord a b (by simpa [List.length_centralWord] using hmid),
        show r - 1 + 2 = r + 1 by omega, show r - 1 + 1 = r by omega, ht, h1, h2]
      congr 1; exact propext (by omega)

private lemma mem_Icc_of_rotNum_eq_div {θ z : ℝ} (hθ : 0 < θ)
    (hz : riccatiFixedPt θ [true] < z) {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hcop : Nat.Coprime a b) (hrot : riccatiRotNum θ z = (b : ℝ) / (a + b : ℝ)) :
    z ∈ Icc (riccatiFixedPt θ (false :: true :: List.centralWord a b))
      (riccatiFixedPt θ (true :: false :: List.centralWord a b)) := by
  have hpos : 0 < a + b := by omega
  have hab_pos : (0 : ℝ) < (a + b : ℝ) := by positivity
  have hφ1_lt : riccatiActive θ z < z := riccatiActive_lt_self_of_fixedPt_lt hθ hz
  have hmem0 : riccatiActive θ z ∈ Icc (riccatiActive θ z) (z + 1) := ⟨le_rfl, by linarith⟩
  have hmem1 : z + 1 ∈ Icc (riccatiActive θ z) (z + 1) := ⟨by linarith, le_rfl⟩
  have hlo_b := riccatiRotNum_lower_bounds hθ hz (n := a + b) (by omega)
  have hhi_b := riccatiRotNum_upper_bounds hθ hz (n := a + b) (by omega)
  have hmul_b : ((a + b : ℕ) : ℝ) * ((b : ℝ) / (a + b : ℝ)) = (b : ℝ) := by
    push_cast; field_simp [hab_pos.ne']
  rw [hrot, hmul_b] at hlo_b hhi_b
  have hlo1 : riccatiActCount θ z (riccatiActive θ z) (a + b) ≤ b := by exact_mod_cast hlo_b.1
  have hlo2 : b ≤ riccatiActCount θ z (riccatiActive θ z) (a + b) + 1 := by exact_mod_cast hlo_b.2
  have hhi1 : riccatiActCount θ z (z + 1) (a + b) ≤ b + 1 := by
    have : (riccatiActCount θ z (z + 1) (a + b) : ℝ) ≤ (b + 1 : ℕ) := by push_cast; linarith
    exact_mod_cast this
  have hhi2 : b ≤ riccatiActCount θ z (z + 1) (a + b) := by exact_mod_cast hhi_b.2
  have hcmp := (riccatiActCount_mono_and_bound hθ hz hmem0 hmem1 (by linarith) (a + b)).2
  have hcases : riccatiActCount θ z (riccatiActive θ z) (a + b) = b ∨
      riccatiActCount θ z (z + 1) (a + b) = b := by omega
  have hconv : ∀ (u₀ : ℝ) (v : List Bool), 0 ≤ u₀ → 1 ≤ v.count true → (hv_len : v.length = a + b) →
      (∀ t : ℕ, thresholdAction riccatiPassive (riccatiActive θ) z u₀ t =
        List.periodicWord v (by intro h; rw [h] at hv_len; simp at hv_len; omega) t) →
      ∀ j : ℕ, (v[j % v.length]'(Nat.mod_lt _ (by omega)) = false →
          riccatiFixedPt θ (v.rotate j) ≤ z) ∧
        (v[j % v.length]'(Nat.mod_lt _ (by omega)) = true →
          z ≤ riccatiFixedPt θ (v.rotate j)) := by
    intro u₀ v hu₀ hv_cnt hv_len hper j
    have hv_pos : 0 < v.length := by omega
    have hstep : ∀ s : ℕ, thresholdOrbit riccatiPassive (riccatiActive θ) z u₀ (0 + s + 1) =
        riccatiBranch θ (v[s % v.length]'(Nat.mod_lt s hv_pos))
          (thresholdOrbit riccatiPassive (riccatiActive θ) z u₀ (0 + s)) := fun s ↦ by
      rw [zero_add, thresholdOrbit_succ]
      have ha_s := hper s
      rw [List.periodicWord_def] at ha_s
      cases hval : v[s % v.length]'(Nat.mod_lt s hv_pos)
      · rw [hval, thresholdAction_eq_false_iff] at ha_s
        rw [thresholdStep_of_le ha_s, riccatiBranch_false]
      · rw [hval, thresholdAction_eq_true_iff] at ha_s
        rw [thresholdStep_of_gt ha_s, riccatiBranch_true]
    have hdec := abs_sub_riccatiFixedPt_rotate_le hθ hv_cnt (T := 0) (by simpa using hu₀) hstep
    have hlim : Tendsto (fun k : ℕ ↦
        thresholdOrbit riccatiPassive (riccatiActive θ) z u₀ (k * v.length + j))
        atTop (𝓝 (riccatiFixedPt θ (v.rotate j))) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hq1 : 1 / (θ + 1) ^ 2 < 1 := by rw [div_lt_one (by nlinarith)]; nlinarith
      have h0 : Tendsto (fun k : ℕ ↦
          |thresholdOrbit riccatiPassive (riccatiActive θ) z u₀ 0 - riccatiFixedPt θ v| *
            (1 / (θ + 1) ^ 2) ^ k) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hq1).const_mul _
      obtain ⟨N, hN⟩ := (h0.eventually (gt_mem_nhds hε)).exists_forall_of_atTop
      refine ⟨N, fun k hk ↦ ?_⟩
      have hds := hdec (k * v.length + j)
      have hrot_eq : v.rotate (k * v.length + j) = v.rotate j := by
        rw [add_comm, ← List.rotate_rotate, mul_comm k v.length]
        have hlen_r : (v.rotate j).length = v.length := List.length_rotate v j
        rw [← hlen_r, List.rotate_length_mul]
      have hdiv_ge : k ≤ (k * v.length + j) / v.length := by
        rw [Nat.mul_comm, Nat.mul_add_div hv_pos]; exact Nat.le_add_right _ _
      have hpow_le : (1 / (θ + 1) ^ 2) ^ ((k * v.length + j) / v.length) ≤
          (1 / (θ + 1) ^ 2) ^ k :=
        pow_le_pow_of_le_one (by positivity) hq1.le hdiv_ge
      rw [zero_add, hrot_eq] at hds
      rw [Real.dist_eq]
      exact (hds.trans (mul_le_mul_of_nonneg_left hpow_le (abs_nonneg _))).trans_lt (hN k hk)
    constructor
    · intro hfalse
      refine le_of_tendsto hlim (Eventually.of_forall fun k ↦ ?_)
      rw [← thresholdAction_eq_false_iff riccatiPassive (riccatiActive θ), hper,
        List.periodicWord_def]
      simpa [Nat.mul_add_mod_self_right] using hfalse
    · intro htrue
      refine ge_of_tendsto hlim (Eventually.of_forall fun k ↦ ?_)
      exact ((thresholdAction_eq_true_iff riccatiPassive (riccatiActive θ) z u₀ _).mp <| by
        rw [hper, List.periodicWord_def]; simpa [Nat.mul_add_mod_self_right] using htrue).le
  have hz_nn : 0 ≤ z := (riccatiFixedPt_nonneg θ [true]).trans hz.le
  rcases hcases with hb_lo | hb_hi
  · have hper := actCount_lower_periodic_of_eq_b hθ hz ha hb hcop hrot hb_lo
    have hcv := hconv (riccatiActive θ z) (List.lowerChristoffel a b)
      (riccatiActive_nonneg hθ hz_nn)
      (by rw [← List.countTrue_def, List.countTrue_lowerChristoffel hpos]; omega)
      (List.length_lowerChristoffel a b) hper
    obtain ⟨k₀, hk₀⟩ := List.isCyclicShift_lowerChristoffel_zero_one_central ha hb hcop
    have hk₁ := List.isCyclicShift_lowerChristoffel_one_zero_central ha hb
    have hf0 : (List.lowerChristoffel a b)[k₀ % (List.lowerChristoffel a b).length]'(Nat.mod_lt _
        (by rw [List.length_lowerChristoffel]; omega)) = false := by
      have h0 := List.getElem_rotate (List.lowerChristoffel a b) k₀ 0
        (by rw [List.length_rotate, List.length_lowerChristoffel]; omega)
      simp only [zero_add] at h0; rw [← h0]; simp [← hk₀]
    have ht1 : (List.lowerChristoffel a b)[(a + b - 1) % (List.lowerChristoffel a b).length]'(
        Nat.mod_lt _ (by rw [List.length_lowerChristoffel]; omega)) = true := by
      have h0 := List.getElem_rotate (List.lowerChristoffel a b) (a + b - 1) 0
        (by rw [List.length_rotate, List.length_lowerChristoffel]; omega)
      simp only [zero_add] at h0; rw [← h0]; simp [← hk₁]
    exact ⟨hk₀ ▸ (hcv k₀).1 hf0, hk₁ ▸ (hcv (a + b - 1)).2 ht1⟩
  · have hper := actCount_upper_periodic_of_eq_b hθ hz ha hb hcop hrot hb_hi
    have hcv := hconv (z + 1) (List.upperChristoffel a b) (by linarith)
      (by rw [← List.countTrue_def, List.countTrue_upperChristoffel hpos]; omega)
      (List.length_upperChristoffel a b) hper
    obtain ⟨ku, hku⟩ := upperChristoffel_eq_rotate_lower ha hb hcop
    obtain ⟨k₀, hk₀⟩ := List.isCyclicShift_lowerChristoffel_zero_one_central ha hb hcop
    have hk₁ := List.isCyclicShift_lowerChristoffel_one_zero_central ha hb
    have hrot_u : ∀ j, ∃ m, (List.lowerChristoffel a b).rotate j =
        (List.upperChristoffel a b).rotate m := fun j ↦ by
      refine ⟨(a + b - ku % (a + b)) + j, ?_⟩
      rw [hku, List.rotate_rotate]
      have hlen : (List.lowerChristoffel a b).length = a + b := List.length_lowerChristoffel a b
      rw [← List.rotate_mod _ j, ← List.rotate_mod _ (ku + _), hlen]
      congr 1
      have hlt : ku % (a + b) < a + b := Nat.mod_lt _ hpos
      have heq : ku % (a + b) + (a + b - ku % (a + b) + j) = (a + b) + j := by omega
      have hsum : ku + (a + b - ku % (a + b) + j) = j + (a + b) * (ku / (a + b) + 1) := by
        have := Nat.div_add_mod ku (a + b); linarith
      rw [hsum, Nat.add_mul_mod_self_left]
    obtain ⟨m₀, hm₀⟩ := hrot_u k₀
    obtain ⟨m₁, hm₁⟩ := hrot_u (a + b - 1)
    rw [← hk₀] at hm₀; rw [← hk₁] at hm₁
    have hf0 : (List.upperChristoffel a b)[m₀ % (List.upperChristoffel a b).length]'(Nat.mod_lt _
        (by rw [List.length_upperChristoffel]; omega)) = false := by
      have h0 := List.getElem_rotate (List.upperChristoffel a b) m₀ 0
        (by rw [List.length_rotate, List.length_upperChristoffel]; omega)
      simp only [zero_add] at h0; rw [← h0]; simp [← hm₀]
    have ht1 : (List.upperChristoffel a b)[m₁ % (List.upperChristoffel a b).length]'(Nat.mod_lt _
        (by rw [List.length_upperChristoffel]; omega)) = true := by
      have h0 := List.getElem_rotate (List.upperChristoffel a b) m₁ 0
        (by rw [List.length_rotate, List.length_upperChristoffel]; omega)
      simp only [zero_add] at h0; rw [← h0]; simp [← hm₁]
    exact ⟨hm₀ ▸ (hcv m₀).1 hf0, hm₁ ▸ (hcv m₁).2 ht1⟩

private lemma thresholdOrbit_upper_ne_threshold {θ z : ℝ} (hθ : 0 < θ)
    (hz : riccatiFixedPt θ [true] < z) {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hcop : Nat.Coprime a b) (hrot : riccatiRotNum θ z = (b : ℝ) / (a + b : ℝ))
    {j : ℕ} (hj : j < a + b - 1) :
    thresholdOrbit riccatiPassive (riccatiActive θ) z (z + 1) j ≠ z := by
  intro heq
  rcases eq_or_ne j 0 with rfl | hj0
  · simp at heq
  · have hper_orb : thresholdOrbit riccatiPassive (riccatiActive θ) z (z + 1) (j + 1) = z + 1 := by
      rw [thresholdOrbit_succ, heq, thresholdStep_of_le le_rfl, riccatiPassive_apply]
    have hmul_orb : ∀ m : ℕ,
        thresholdOrbit riccatiPassive (riccatiActive θ) z (z + 1) (m * (j + 1)) = z + 1 := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Nat.succ_mul, thresholdOrbit_def, add_comm, Function.iterate_add_apply,
          ← thresholdOrbit_def, ← thresholdOrbit_def, ih, hper_orb]
    set c := riccatiActCount θ z (z + 1) (j + 1)
    have hmul_cnt : ∀ m : ℕ, riccatiActCount θ z (z + 1) (m * (j + 1)) = m * c := by
      intro m
      induction m with
      | zero => simp [riccatiActCount_def]
      | succ m ih => rw [Nat.succ_mul, riccatiActCount_add, ih, hmul_orb m, Nat.succ_mul]
    have hrot_eq : riccatiRotNum θ z = (c : ℝ) / (j + 1 : ℝ) := by
      apply le_antisymm
      · have hhi := (riccatiRotNum_upper_bounds hθ hz (n := j + 1) (by omega)).2
        rw [le_div_iff₀ (by positivity)]; push_cast at hhi; linarith
      · by_contra hlt; push Not at hlt
        obtain ⟨M, hM⟩ := exists_nat_gt (1 / ((c : ℝ) / (j + 1 : ℝ) - riccatiRotNum θ z))
        have hlo := (riccatiRotNum_upper_bounds hθ hz (n := (M + 1) * (j + 1)) (by nlinarith)).1
        rw [hmul_cnt (M + 1)] at hlo
        have hdiff : 0 < (c : ℝ) / (j + 1 : ℝ) - riccatiRotNum θ z := by linarith
        have hM1 : 1 < ((M + 1 : ℕ) : ℝ) * ((c : ℝ) / (j + 1 : ℝ) - riccatiRotNum θ z) := by
          have := (div_lt_iff₀ hdiff).mp hM
          have : (M : ℝ) < (M + 1 : ℕ) := by exact_mod_cast Nat.lt_succ_self M
          nlinarith
        have hj1 : (0 : ℝ) < (j + 1 : ℝ) := by positivity
        have hM1' : 1 < (((M + 1) * (j + 1) : ℕ) : ℝ) *
            ((c : ℝ) / (j + 1 : ℝ) - riccatiRotNum θ z) := by
          have hge : ((M + 1 : ℕ) : ℝ) ≤ (((M + 1) * (j + 1) : ℕ) : ℝ) := by
            exact_mod_cast (by nlinarith : M + 1 ≤ (M + 1) * (j + 1))
          nlinarith
        have hmul_c : (((M + 1) * (j + 1) : ℕ) : ℝ) * ((c : ℝ) / (j + 1 : ℝ)) =
            (((M + 1) * c : ℕ) : ℝ) := by push_cast; field_simp [hj1.ne']
        nlinarith
    rw [hrot] at hrot_eq
    have hcross : b * (j + 1) = c * (a + b) := by
      have hab_ne : (a + b : ℝ) ≠ 0 := by positivity
      have hj1_ne : (j + 1 : ℝ) ≠ 0 := by positivity
      have hr : (b : ℝ) * (j + 1 : ℝ) = (c : ℝ) * (a + b : ℝ) := by
        field_simp [hab_ne, hj1_ne] at hrot_eq; linarith
      exact_mod_cast hr
    have hcop' : Nat.Coprime (a + b) b := by simpa [Nat.coprime_add_self_left] using hcop
    have hdvd : (a + b) ∣ (j + 1) := hcop'.dvd_of_dvd_mul_left ⟨c, by linarith⟩
    have := Nat.le_of_dvd (by omega) hdvd
    omega

private lemma zero_one_central_eq_rotate_of_mod_eq {a b j : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hcop : Nat.Coprime a b) (hjb : ((j + 1) * b) % (a + b) = a + b - 1) :
    false :: true :: List.centralWord a b = (List.lowerChristoffel a b).rotate j := by
  have hpos : 0 < a + b := by omega
  have hletter : ∀ m : ℕ,
      decide (((m + 1) * b) / (a + b) > (m * b) / (a + b)) = decide (a ≤ (m * b) % (a + b)) := by
    intro m
    have hdiv := Nat.div_add_mod (m * b) (a + b)
    have hstep : (m + 1) * b = (a + b) * ((m * b) / (a + b)) + ((m * b) % (a + b) + b) := by
      linarith
    rw [hstep, Nat.mul_add_div hpos]; congr 1
    exact propext ⟨fun h ↦ by
      have hge := (Nat.div_pos_iff.mp (by omega : 0 < ((m * b) % (a + b) + b) / (a + b))).2
      omega,
      fun h ↦ by have := Nat.div_pos (by omega : a + b ≤ (m * b) % (a + b) + b) hpos; omega⟩
  refine List.ext_getElem (by simp [List.length_centralWord]; omega) fun i hi _ ↦ ?_
  rw [List.getElem_rotate]
  have hget : (List.lowerChristoffel a b)[(i + j) % (List.lowerChristoffel a b).length]'(
      Nat.mod_lt _ (by simp [List.length_lowerChristoffel]; omega)) =
      decide ((((i + j) % (a + b) + 1) * b) / (a + b) >
        (((i + j) % (a + b)) * b) / (a + b)) := by
    simpa only [List.length_lowerChristoffel] using
      List.getElem_lowerChristoffel a b (i := (i + j) % (a + b)) (Nat.mod_lt _ hpos)
  rw [hget, hletter, Nat.mod_mul_mod]
  cases i with
  | zero =>
    simp only [Nat.zero_add, List.getElem_cons_zero]
    have hlt : (j * b) % (a + b) < a + b := Nat.mod_lt _ hpos
    have hmod2 : ((j * b) % (a + b) + b) % (a + b) = a + b - 1 := by
      simpa [Nat.succ_mul, Nat.mod_add_mod] using hjb
    have hj_mod : (j * b) % (a + b) = a - 1 := by
      by_cases hcmp : (j * b) % (a + b) + b < a + b
      · rw [Nat.mod_eq_of_lt hcmp] at hmod2; omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hmod2; omega
    rw [hj_mod]; exact (decide_eq_false (by omega)).symm
  | succ i' =>
    cases i' with
    | zero =>
      simp only [List.getElem_cons_succ, List.getElem_cons_zero, Nat.add_comm 1 j, hjb]
      exact (decide_eq_true (by omega)).symm
    | succ r =>
      have hr : r < a + b - 2 := by simp [List.length_centralWord] at hi; omega
      simp only [List.getElem_cons_succ]
      rw [List.getElem_centralWord a b hr, hletter (r + 1)]
      set s := ((r + 1) * b) % (a + b)
      have hs_lt : s < a + b := Nat.mod_lt _ hpos
      have hs_pos : 0 < s := Nat.pos_of_ne_zero fun hs0 ↦
        not_dvd_mul_of_coprime_nat hcop (k := r + 1) (fun h ↦ by
          have := Nat.le_of_dvd (by omega) h; omega) (Nat.dvd_of_mod_eq_zero hs0)
      have hs_ne_a : s ≠ a := fun hsa ↦
        not_dvd_mul_of_coprime_nat hcop (k := r + 2) (fun h ↦ by
          have := Nat.le_of_dvd (by omega) h; omega) <|
          Nat.dvd_of_mod_eq_zero <| by
            rw [show (r + 2) * b = (r + 1) * b + b by ring, ← Nat.mod_add_mod,
              show ((r + 1) * b) % (a + b) = s from rfl, hsa, Nat.mod_self]
      have hmod_r : ((r + 2 + j) * b) % (a + b) = s - 1 := by
        rw [show (r + 2 + j) * b = (r + 1) * b + (j + 1) * b by ring, Nat.add_mod, hjb]
        change (s + (a + b - 1)) % (a + b) = s - 1
        rw [show s + (a + b - 1) = (s - 1) + (a + b) by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      rw [hmod_r]; congr 1; exact propext (by omega)

private lemma thresholdOrbit_lower_ne_threshold {θ z : ℝ} (hθ : 0 < θ)
    (hz : riccatiFixedPt θ [true] < z) {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hcop : Nat.Coprime a b) (hrot : riccatiRotNum θ z = (b : ℝ) / (a + b : ℝ))
    {j : ℕ} (hj : j < a + b - 1) :
    thresholdOrbit riccatiPassive (riccatiActive θ) z (riccatiActive θ z) j ≠ z := by
  intro heq
  have hz_mem := mem_Icc_of_rotNum_eq_div hθ hz ha hb hcop hrot
  have hz_nn : 0 ≤ z := (riccatiFixedPt_nonneg θ [true]).trans hz.le
  rcases eq_or_ne j 0 with rfl | hj0
  · simp only [thresholdOrbit_zero] at heq
    linarith [riccatiActive_lt_self_of_fixedPt_lt hθ hz]
  · have hhit : thresholdOrbit riccatiPassive (riccatiActive θ) z (riccatiActive θ z) (j + 1) =
        z + 1 := by
      rw [thresholdOrbit_succ, heq, thresholdStep_of_le le_rfl, riccatiPassive_apply]
    have hpos : 0 < a + b := by omega
    have hcop' : Nat.Coprime b (a + b) := by simpa [Nat.coprime_add_self_right] using hcop.symm
    have hmod_top : ((j + 1) * b) % (a + b) = a + b - 1 := by
      by_contra hne
      have hndvd_m : ¬ (a + b) ∣ (j + 1) := fun h ↦ by have := Nat.le_of_dvd (by omega) h; omega
      have hm_lt : ((j + 1) * b) % (a + b) < a + b - 1 := by
        have := Nat.mod_lt ((j + 1) * b) hpos; omega
      set x : ℤ := Nat.gcdA b (a + b) % (a + b : ℤ)
      have hx_nn : 0 ≤ x := Int.emod_nonneg _ (by omega)
      have hx_lt : x < (a + b : ℤ) := Int.emod_lt_of_pos _ (by omega)
      set k := x.toNat
      have hk_lt : k < a + b := by omega
      have hbez : (b : ℤ) * Nat.gcdA b (a + b) + (a + b : ℤ) * Nat.gcdB b (a + b) = 1 := by
        have := Nat.gcd_eq_gcd_ab b (a + b); rw [hcop'.gcd_eq_one] at this; push_cast at this
        linarith
      have hkb : (k * b) % (a + b) = 1 := by
        have h1 : (x * (b : ℤ)) % (a + b : ℤ) = 1 := by
          rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod,
            show Nat.gcdA b (a + b) * (b : ℤ) = 1 + (a + b : ℤ) * (-Nat.gcdB b (a + b)) by
              linarith,
            Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
        have hcast : (((k * b) % (a + b) : ℕ) : ℤ) = (x * (b : ℤ)) % (a + b : ℤ) := by
          rw [Int.natCast_emod, Int.natCast_mul, Int.toNat_of_nonneg hx_nn, Int.natCast_add]
        omega
      have hk_ndvd : ¬ (a + b) ∣ k := fun h ↦ by
        have : (k * b) % (a + b) = 0 := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left h b)
        omega
      have hmk_ndvd : ¬ (a + b) ∣ (j + 1 + k) := fun h ↦ by
        have h0 : ((j + 1 + k) * b) % (a + b) = 0 :=
          Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left h b)
        rw [Nat.add_mul, Nat.add_mod, hkb, Nat.mod_eq_of_lt (by omega)] at h0
        omega
      have hadd := riccatiActCount_add θ z (riccatiActive θ z) (j + 1) k
      rw [hhit, actCount_lower_eq_div_of_rotNum_eq hθ hz ha hb hcop hrot hmk_ndvd,
        actCount_lower_eq_div_of_rotNum_eq hθ hz ha hb hcop hrot hndvd_m,
        actCount_upper_eq_div_add_one_of_rotNum_eq hθ hz ha hb hcop hrot hk_ndvd] at hadd
      have hdiv_m := Nat.div_add_mod ((j + 1) * b) (a + b)
      have hdiv_k := Nat.div_add_mod (k * b) (a + b)
      have hdiv_mk := Nat.div_add_mod ((j + 1 + k) * b) (a + b)
      have hsum : (j + 1 + k) * b = (j + 1) * b + k * b := by ring
      have hrem_mk : ((j + 1 + k) * b) % (a + b) = ((j + 1) * b) % (a + b) + 1 := by
        rw [hsum, Nat.add_mod, hkb, Nat.mod_eq_of_lt (by omega)]
      nlinarith
    set w := List.lowerChristoffel a b
    set p := List.centralWord a b
    have hw_len : w.length = a + b := List.length_lowerChristoffel a b
    have hrot_j : false :: true :: p = w.rotate j :=
      zero_one_central_eq_rotate_of_mod_eq ha hb hcop hmod_top
    set u := w.take j
    set v := w.drop j
    have hv_eq : v ++ u = false :: true :: p := by
      rw [hrot_j, List.rotate_eq_drop_append_take (by rw [hw_len]; omega)]
    have hv_len : 2 ≤ v.length := by simp [v, hw_len]; omega
    have hv_ne : v ≠ [] := by intro h; rw [h] at hv_len; simp at hv_len
    have hv_last : v.getLast hv_ne = true := by
      have hw_eq := List.lowerChristoffel_eq_false_append_central_append_true ha hb
      have hlast_w : w.getLast (by intro h; rw [h] at hw_len; simp at hw_len; omega) = true := by
        simp [w, hw_eq]
      exact (List.getLast_drop _).trans hlast_w
    obtain ⟨s, hs⟩ : ∃ s, v = false :: (s ++ [true]) := by
      obtain ⟨hd, tl, hvc⟩ := List.exists_cons_of_ne_nil hv_ne
      have hhd : hd = false := by
        rw [hvc, List.cons_append] at hv_eq
        exact (List.cons.inj hv_eq).1
      have htl_ne : tl ≠ [] := by intro h; rw [hvc, h] at hv_len; simp at hv_len
      have htl_last : tl.getLast htl_ne = true := by
        have := hv_last
        simp only [hvc, List.getLast_cons htl_ne] at this
        exact this
      refine ⟨tl.dropLast, ?_⟩
      rw [hvc, hhd]
      congr 1
      rw [← htl_last, List.dropLast_append_getLast htl_ne]
    have h1p : true :: p = s ++ (true :: u) := by
      rw [hs, List.cons_append, List.append_assoc, List.singleton_append] at hv_eq
      exact (List.cons.inj hv_eq).2.symm
    have hs_len : s.length < a + b - 1 := by
      have hp_len : p.length = a + b - 2 := List.length_centralWord a b
      have hlen1 := congrArg List.length h1p
      simp only [List.length_cons, List.length_append, List.length_take, hw_len, u] at hlen1
      omega
    have hact_s : ∀ i (hi : i < s.length),
        thresholdAction riccatiPassive (riccatiActive θ) z (z + 1) i = s[i]'hi := fun i hi ↦ by
      rw [first_actions_upper_of_rotNum_eq hθ hz ha hb hcop hrot (by omega)]
      have heq_get : (true :: p)[i]'(by simp [p, List.length_centralWord]; omega) =
          (s ++ true :: u)[i]'(by rw [← h1p]; simp [p, List.length_centralWord]; omega) := by
        simp only [h1p]
      exact heq_get.trans (List.getElem_append_left hi)
    have horb_s : thresholdOrbit riccatiPassive (riccatiActive θ) z (z + 1) s.length =
        riccatiWord θ (false :: s) z := by
      rw [riccatiWord_cons, riccatiBranch_false, riccatiPassive_apply]
      exact thresholdOrbit_eq_riccatiWord_of_actions hact_s
    have hgt_s : z < riccatiWord θ (false :: s) z := by
      rw [← horb_s, ← thresholdAction_eq_true_iff,
        first_actions_upper_of_rotNum_eq hθ hz ha hb hcop hrot hs_len]
      have heq_get : (true :: p)[s.length]'(by simp [p, List.length_centralWord]; omega) =
          (s ++ true :: u)[s.length]'(by rw [← h1p]; simp [p, List.length_centralWord]; omega) := by
        simp only [h1p]
      rw [heq_get, List.getElem_append_right le_rfl]; simp
    have hu_eq : riccatiWord θ (true :: u) z = z := by
      rw [riccatiWord_cons, riccatiBranch_true]
      have hu_len : u.length = j := by simp [u, hw_len]; omega
      have horb_u : thresholdOrbit riccatiPassive (riccatiActive θ) z (riccatiActive θ z) u.length =
          riccatiWord θ u (riccatiActive θ z) := by
        refine thresholdOrbit_eq_riccatiWord_of_actions fun i hi ↦ ?_
        rw [first_actions_lower_of_rotNum_eq hθ hz ha hb hcop hrot (by omega)]
        have hw_eq := List.lowerChristoffel_eq_false_append_central_append_true ha hb
        simp only [u, List.getElem_take, w, hw_eq]
        rw [List.getElem_append_left (by simp [List.length_centralWord]; omega)]
      rw [← horb_u, hu_len, heq]
    have h01p_gt : z < riccatiWord θ (false :: true :: p) z := by
      have hword : false :: true :: p = (false :: s) ++ (true :: u) := by
        rw [List.cons_append, h1p]
      rw [hword, riccatiWord_append]
      have hstrict := riccatiWord_strictMonoOn hθ (true :: u) hz_nn
        (riccatiWord_nonneg hθ (false :: s) hz_nn) hgt_s
      rwa [hu_eq] at hstrict
    have hlt_01p : z < riccatiFixedPt θ (false :: true :: p) :=
      (riccatiWord_gt_self_iff_lt_fixedPt hθ (by simp) hz_nn).mp h01p_gt
    linarith [hz_mem.1]

/-- **Exact rational rotation plateau theorem**: for $\theta > 0$ and coprime $a, b \ge 1$ with
central word $p = \mathrm{centralWord}\,a\,b$, a threshold $z > y_1$ has rotation number
$\rho(T_z) = b / (a + b)$ if and only if $z \in [y_{01p}, y_{10p}]$. -/
theorem riccatiRotNum_eq_div_iff_mem_Icc {θ z : ℝ} (hθ : 0 < θ)
    (hz : riccatiFixedPt θ [true] < z) {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hcop : Nat.Coprime a b) :
    riccatiRotNum θ z = (b : ℝ) / (a + b : ℝ) ↔
      z ∈ Icc (riccatiFixedPt θ (false :: true :: List.centralWord a b))
        (riccatiFixedPt θ (true :: false :: List.centralWord a b)) := by
  refine ⟨mem_Icc_of_rotNum_eq_div hθ hz ha hb hcop, fun hmem ↦ ?_⟩
  set p := List.centralWord a b
  set yL := riccatiFixedPt θ (false :: true :: p)
  set yR := riccatiFixedPt θ (true :: false :: p)
  set S : Set ℝ := {w | riccatiFixedPt θ [true] < w ∧ riccatiRotNum θ w = (b : ℝ) / (a + b : ℝ)}
  have hS_ne : S.Nonempty := by
    have hα0 : (0 : ℝ) < (b : ℝ) / (a + b : ℝ) := by positivity
    have hα1 : (b : ℝ) / (a + b : ℝ) < 1 := by
      rw [div_lt_one (by positivity)]; exact_mod_cast (by omega : b < a + b)
    obtain ⟨w, hw, hrot⟩ := exists_riccatiRotNum_eq hθ hα0 hα1
    exact ⟨w, hw, hrot⟩
  have hS_sub : S ⊆ Icc yL yR := fun w hw ↦ mem_Icc_of_rotNum_eq_div hθ hw.1 ha hb hcop hw.2
  have hS_bddBelow : BddBelow S := ⟨yL, fun w hw ↦ (hS_sub hw).1⟩
  have hS_bddAbove : BddAbove S := ⟨yR, fun w hw ↦ (hS_sub hw).2⟩
  have hS_closed : IsClosed S := by
    have hcont : ContinuousOn (riccatiRotNum θ) (Icc yL yR) :=
      (continuousOn_riccatiRotNum hθ).mono fun w hw ↦
        (riccatiFixedPt_active_lt_zero_one_cons hθ p).trans_le hw.1
    have hpre : IsClosed {w ∈ Icc yL yR | riccatiRotNum θ w = (b : ℝ) / (a + b : ℝ)} :=
      hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
    convert hpre using 1
    ext w
    exact ⟨fun hw ↦ ⟨hS_sub hw, hw.2⟩, fun hw ↦
      ⟨(riccatiFixedPt_active_lt_zero_one_cons hθ p).trans_le hw.1.1, hw.2⟩⟩
  set zL := sInf S
  set zR := sSup S
  have hzL_mem : zL ∈ S := hS_closed.csInf_mem hS_ne hS_bddBelow
  have hzR_mem : zR ∈ S := hS_closed.csSup_mem hS_ne hS_bddAbove
  have hndvd : ¬ (a + b) ∣ (a + b - 1) := fun h ↦ by have := Nat.le_of_dvd (by omega) h; omega
  have hzL_eq : zL = yL := by
    apply le_antisymm _ (hS_sub hzL_mem).1
    by_contra hgt; push Not at hgt
    have hzL_nn : 0 ≤ zL := (riccatiFixedPt_nonneg θ [true]).trans hzL_mem.1.le
    have hlast_lt :
        thresholdOrbit riccatiPassive (riccatiActive θ) zL (zL + 1) (a + b - 1) < zL := by
      rw [thresholdOrbit_upper_pred_eq hθ hzL_mem.1 ha hb hcop hzL_mem.2]
      exact (riccatiWord_lt_self_iff_fixedPt_lt hθ (by simp) hzL_nn).mpr hgt
    have havoid : ∀ j < a + b,
        thresholdOrbit riccatiPassive (riccatiActive θ) zL (zL + 1) j ≠ zL := fun j hj ↦ by
      rcases Nat.lt_or_eq_of_le (Nat.le_pred_of_lt hj) with hlt | rfl
      · exact thresholdOrbit_upper_ne_threshold hθ hzL_mem.1 ha hb hcop hzL_mem.2 hlt
      · exact hlast_lt.ne
    obtain ⟨δ, hδ_pos, hcnt_eq⟩ := locally_const_actCount_of_avoid_init hθ
      (u := fun w ↦ w + 1) (by fun_prop) (by linarith) havoid
    set w := max ((riccatiFixedPt θ [true] + zL) / 2) (zL - δ / 2) with hw_def
    have hw_lt : w < zL := by rw [hw_def]; exact max_lt (by linarith [hzL_mem.1]) (by linarith)
    have hw_gt : riccatiFixedPt θ [true] < w := by
      rw [hw_def]; exact lt_of_lt_of_le (by linarith [hzL_mem.1]) (le_max_left _ _)
    have hw_dist : |w - zL| < δ := by
      rw [abs_lt]; constructor
      · linarith [hw_def ▸ le_max_right ((riccatiFixedPt θ [true] + zL) / 2) (zL - δ / 2)]
      · linarith
    have hcnt_zL : riccatiActCount θ zL (zL + 1) (a + b) = b := by
      rw [show a + b = (a + b - 1) + 1 by omega, riccatiActCount_def, List.prefixCount_succ,
        ← riccatiActCount_def,
        actCount_upper_eq_div_add_one_of_rotNum_eq hθ hzL_mem.1 ha hb hcop hzL_mem.2 hndvd,
        (thresholdAction_eq_false_iff _ _ _ _ _).mpr hlast_lt.le, pred_mul_div_add ha hb]
      simp; omega
    have hcnt_w : riccatiActCount θ w (w + 1) (a + b) = b := (hcnt_eq w hw_dist).trans hcnt_zL
    have hhi_w := (riccatiRotNum_upper_bounds hθ hw_gt (n := a + b) (by omega)).2
    rw [hcnt_w] at hhi_w
    have hrot_le : riccatiRotNum θ w ≤ (b : ℝ) / (a + b : ℝ) := by
      rw [le_div_iff₀ (by positivity)]; push_cast at hhi_w; linarith
    have hrot_ge : (b : ℝ) / (a + b : ℝ) ≤ riccatiRotNum θ w := by
      rw [← hzL_mem.2]; exact riccatiRotNum_antitone hθ hw_gt hzL_mem.1 hw_lt.le
    exact absurd (csInf_le hS_bddBelow ⟨hw_gt, le_antisymm hrot_le hrot_ge⟩) (not_le.mpr hw_lt)
  have hzR_eq : zR = yR := by
    apply le_antisymm (hS_sub hzR_mem).2
    by_contra hlt; push Not at hlt
    have hzR_nn : 0 ≤ zR := (riccatiFixedPt_nonneg θ [true]).trans hzR_mem.1.le
    have hlast_gt : zR < thresholdOrbit riccatiPassive (riccatiActive θ) zR
        (riccatiActive θ zR) (a + b - 1) := by
      rw [thresholdOrbit_lower_pred_eq hθ hzR_mem.1 ha hb hcop hzR_mem.2]
      exact (riccatiWord_gt_self_iff_lt_fixedPt hθ (by simp) hzR_nn).mpr hlt
    have havoid : ∀ j < a + b,
        thresholdOrbit riccatiPassive (riccatiActive θ) zR (riccatiActive θ zR) j ≠ zR :=
      fun j hj ↦ by
        rcases Nat.lt_or_eq_of_le (Nat.le_pred_of_lt hj) with hlt' | rfl
        · exact thresholdOrbit_lower_ne_threshold hθ hzR_mem.1 ha hb hcop hzR_mem.2 hlt'
        · exact hlast_gt.ne'
    have hcont_act : ContinuousAt (riccatiActive θ) zR := by
      have hden : θ * (zR + 1) + 1 ≠ 0 := by nlinarith
      change ContinuousAt (fun y ↦ (y + 1) / (θ * (y + 1) + 1)) zR
      fun_prop (disch := assumption)
    obtain ⟨δ, hδ_pos, hcnt_eq⟩ := locally_const_actCount_of_avoid_init hθ
      hcont_act (riccatiActive_nonneg hθ hzR_nn) havoid
    set w := zR + δ / 2 with hw_def
    have hw_gt_zR : zR < w := by rw [hw_def]; linarith
    have hw_gt : riccatiFixedPt θ [true] < w := hzR_mem.1.trans hw_gt_zR
    have hw_dist : |w - zR| < δ := by rw [hw_def, abs_lt]; constructor <;> linarith
    have hcnt_zR : riccatiActCount θ zR (riccatiActive θ zR) (a + b) = b := by
      rw [show a + b = (a + b - 1) + 1 by omega, riccatiActCount_def, List.prefixCount_succ,
        ← riccatiActCount_def,
        actCount_lower_eq_div_of_rotNum_eq hθ hzR_mem.1 ha hb hcop hzR_mem.2 hndvd,
        (thresholdAction_eq_true_iff _ _ _ _ _).mpr hlast_gt, pred_mul_div_add ha hb]
      simp; omega
    have hcnt_w : riccatiActCount θ w (riccatiActive θ w) (a + b) = b :=
      (hcnt_eq w hw_dist).trans hcnt_zR
    have hlo_w := (riccatiRotNum_lower_bounds hθ hw_gt (n := a + b) (by omega)).1
    rw [hcnt_w] at hlo_w
    have hrot_ge : (b : ℝ) / (a + b : ℝ) ≤ riccatiRotNum θ w := by
      rw [div_le_iff₀ (by positivity)]; push_cast at hlo_w; linarith
    have hrot_le : riccatiRotNum θ w ≤ (b : ℝ) / (a + b : ℝ) := by
      rw [← hzR_mem.2]; exact riccatiRotNum_antitone hθ hzR_mem.1 hw_gt hw_gt_zR.le
    exact absurd (le_csSup hS_bddAbove ⟨hw_gt, le_antisymm hrot_le hrot_ge⟩) (not_le.mpr hw_gt_zR)
  have h1 : riccatiRotNum θ z ≤ (b : ℝ) / (a + b : ℝ) := by
    rw [← hzL_mem.2]; exact riccatiRotNum_antitone hθ hzL_mem.1 hz (hzL_eq ▸ hmem.1)
  have h2 : (b : ℝ) / (a + b : ℝ) ≤ riccatiRotNum θ z := by
    rw [← hzR_mem.2]; exact riccatiRotNum_antitone hθ hz hzR_mem.1 (hzR_eq ▸ hmem.2)
  exact le_antisymm h1 h2

end RationalPlateau

/-! ### 2. Main Theorems: Symbolic Dynamics and Half-Line Covering -/

section DanceSilanderTheorems

/-- Exact diagonal periodic itineraries on Christoffel intervals: for $\theta > 0$, any
Christoffel central word $p$, and $x \in [y_{01p}, y_{10p})$, the threshold itineraries from
$\varphi_1(x)$ and $\varphi_0(x)$ at threshold $x$ are strictly periodic with generating words
`false :: p ++ [true]` (`0p1`) and `true :: p ++ [false]` (`1p0`) respectively. -/
theorem riccati_diagonal_itinerary_of_mem_christoffelInterval {θ x : ℝ} {p : List Bool}
    (hθ : 0 < θ) (hp : IsChristoffelCentralWord p) (hx : x ∈ christoffelInterval θ p) :
    (∀ t : ℕ, thresholdAction riccatiPassive (riccatiActive θ) x (riccatiActive θ x) t =
      List.periodicWord (false :: p ++ [true]) (List.cons_ne_nil _ _) t) ∧
    (∀ t : ℕ, thresholdAction riccatiPassive (riccatiActive θ) x (riccatiPassive x) t =
      List.periodicWord (true :: p ++ [false]) (List.cons_ne_nil _ _) t) := by
  obtain ⟨a, b, ha, hb, hcop, rfl⟩ := hp
  have hx_gt : riccatiFixedPt θ [true] < x :=
    (riccatiFixedPt_active_lt_zero_one_cons hθ _).trans_le hx.1
  have hx_nn : 0 ≤ x := (riccatiFixedPt_nonneg θ [true]).trans hx_gt.le
  have hrot : riccatiRotNum θ x = (b : ℝ) / (a + b : ℝ) :=
    (riccatiRotNum_eq_div_iff_mem_Icc hθ hx_gt ha hb hcop).mpr ⟨hx.1, hx.2.le⟩
  have hndvd : ¬ (a + b) ∣ (a + b - 1) := fun h ↦ by have := Nat.le_of_dvd (by omega) h; omega
  have hb_lo : riccatiActCount θ x (riccatiActive θ x) (a + b) = b := by
    rw [show a + b = (a + b - 1) + 1 by omega, riccatiActCount_def, List.prefixCount_succ,
      ← riccatiActCount_def, actCount_lower_eq_div_of_rotNum_eq hθ hx_gt ha hb hcop hrot hndvd,
      pred_mul_div_add ha hb]
    have hgt : x < thresholdOrbit riccatiPassive (riccatiActive θ) x (riccatiActive θ x)
        (a + b - 1) := by
      rw [thresholdOrbit_lower_pred_eq hθ hx_gt ha hb hcop hrot]
      exact (riccatiWord_gt_self_iff_lt_fixedPt hθ (by simp) hx_nn).mpr hx.2
    rw [(thresholdAction_eq_true_iff _ _ _ _ _).mpr hgt]; simp; omega
  have hb_hi : riccatiActCount θ x (x + 1) (a + b) = b := by
    rw [show a + b = (a + b - 1) + 1 by omega, riccatiActCount_def, List.prefixCount_succ,
      ← riccatiActCount_def,
      actCount_upper_eq_div_add_one_of_rotNum_eq hθ hx_gt ha hb hcop hrot hndvd,
      pred_mul_div_add ha hb]
    have hle : thresholdOrbit riccatiPassive (riccatiActive θ) x (x + 1) (a + b - 1) ≤ x := by
      rw [thresholdOrbit_upper_pred_eq hθ hx_gt ha hb hcop hrot]
      by_contra hgt; push Not at hgt
      linarith [(riccatiWord_gt_self_iff_lt_fixedPt hθ (by simp) hx_nn).mp hgt, hx.1]
    rw [(thresholdAction_eq_false_iff _ _ _ _ _).mpr hle]; simp; omega
  have hlo := actCount_lower_periodic_of_eq_b hθ hx_gt ha hb hcop hrot hb_lo
  have hhi := actCount_upper_periodic_of_eq_b hθ hx_gt ha hb hcop hrot hb_hi
  have hw0 : List.lowerChristoffel a b = false :: List.centralWord a b ++ [true] :=
    List.lowerChristoffel_eq_false_append_central_append_true ha hb
  have hw1 : List.upperChristoffel a b = true :: List.centralWord a b ++ [false] :=
    List.upperChristoffel_eq_true_append_central_append_false ha hb hcop
  refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
  · rw [hlo t]; simp only [List.periodicWord_def, hw0]
  · rw [riccatiPassive_apply, hhi t]; simp only [List.periodicWord_def, hw1]

private lemma word_eq_rotate_lowerChristoffel_of_balanced {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (v : List Bool) (hlen : v.length = a + b) (hcnt : v.count true = b)
    (hbal : ∀ s n : ℕ, (n * b) / (a + b) ≤
      List.prefixCount (fun t ↦ List.periodicWord v
        (by intro h; rw [h] at hlen; simp at hlen; omega) (s + t)) n) :
    ∃ j : ℕ, v = (List.lowerChristoffel a b).rotate j := by
  have hpos : 0 < a + b := by omega
  have hv_ne : v ≠ [] := by intro h; rw [h] at hlen; simp at hlen; omega
  set u := List.periodicWord v hv_ne with hu_def
  let f : ℕ → ℤ := fun k ↦ ((a + b : ℕ) : ℤ) * (List.prefixCount u k : ℤ) - (k : ℤ) * (b : ℤ)
  have hf_per : ∀ k : ℕ, f (k + (a + b)) = f k := fun k ↦ by
    dsimp only [f]
    have hadd : List.prefixCount u (k + (a + b)) = List.prefixCount u k + b := by
      rw [List.prefixCount_eq_sum, Finset.sum_range_add, ← List.prefixCount_eq_sum]
      congr 1
      have hshift : ∑ i ∈ Finset.range (a + b), (if u (k + i) then 1 else 0) =
          List.prefixCount (List.periodicWord (v.rotate k)
            (by simpa [List.rotate_eq_nil_iff] using hv_ne)) (v.rotate k).length := by
        rw [List.prefixCount_eq_sum, List.length_rotate, hlen]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [List.periodicWord_rotate, add_comm i k, hu_def]
      rw [hshift, List.prefixCount_periodicWord_length, List.countTrue_rotate, List.countTrue_def,
        hcnt]
    rw [hadd]; push_cast; ring
  have hf_mod : ∀ k : ℕ, f k = f (k % (a + b)) := fun k ↦ by
    have hq : ∀ q r, f (r + q * (a + b)) = f r := fun q r ↦ by
      induction q with
      | zero => simp
      | succ q ih =>
        rw [show r + (q + 1) * (a + b) = (r + q * (a + b)) + (a + b) by ring, hf_per, ih]
    simpa [show k % (a + b) + k / (a + b) * (a + b) = k by
      have := Nat.div_add_mod k (a + b); linarith [Nat.mul_comm (a + b) (k / (a + b))]] using
      hq (k / (a + b)) (k % (a + b))
  obtain ⟨k₀, hk₀_mem, hk₀_max⟩ := Finset.exists_max_image (Finset.range (a + b)) f
    (Finset.nonempty_range_iff.mpr hpos.ne')
  have hk₀_lt : k₀ < a + b := Finset.mem_range.mp hk₀_mem
  have hle_all : ∀ n : ℕ, f (k₀ + n) ≤ f k₀ := fun n ↦ by
    rw [hf_mod (k₀ + n)]; exact hk₀_max _ (Finset.mem_range.mpr (Nat.mod_lt _ hpos))
  have hpref_shift : ∀ n : ℕ,
      List.prefixCount (fun t ↦ u (k₀ + t)) n = (n * b) / (a + b) := fun n ↦ by
    have hadd : List.prefixCount u (k₀ + n) =
        List.prefixCount u k₀ + List.prefixCount (fun t ↦ u (k₀ + t)) n := by
      rw [List.prefixCount_eq_sum, Finset.sum_range_add, ← List.prefixCount_eq_sum,
        ← List.prefixCount_eq_sum]
    have hle := hle_all n
    dsimp only [f] at hle
    rw [hadd] at hle
    have hhi_z : ((a + b : ℕ) : ℤ) * (List.prefixCount (fun t ↦ u (k₀ + t)) n : ℤ) ≤
        (n : ℤ) * (b : ℤ) := by
      push_cast at hle ⊢; linarith
    have hhi_nat : List.prefixCount (fun t ↦ u (k₀ + t)) n ≤ (n * b) / (a + b) := by
      rw [Nat.le_div_iff_mul_le hpos]
      have : List.prefixCount (fun t ↦ u (k₀ + t)) n * (a + b) ≤ n * b := by
        zify; push_cast at hhi_z; linarith
      exact this
    exact le_antisymm hhi_nat (hbal k₀ n)
  have hrot_eq : v.rotate k₀ = List.lowerChristoffel a b := by
    refine List.ext_getElem (by simp [hlen]) fun i hi _ ↦ ?_
    have hiN : i < a + b := by simpa [hlen] using hi
    rw [List.getElem_lowerChristoffel a b hiN]
    have hget : (v.rotate k₀)[i]'hi = u (k₀ + i) := by
      rw [List.getElem_rotate, hu_def, List.periodicWord_def, add_comm k₀ i]
    rw [hget]
    have hsucc : List.prefixCount (fun t ↦ u (k₀ + t)) (i + 1) =
        List.prefixCount (fun t ↦ u (k₀ + t)) i + if u (k₀ + i) then 1 else 0 :=
      List.prefixCount_succ _ i
    rw [hpref_shift (i + 1), hpref_shift i] at hsucc
    cases hval : u (k₀ + i)
    · rw [hval] at hsucc; simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hsucc
      exact (decide_eq_false (by omega)).symm
    · rw [hval] at hsucc; simp only [↓reduceIte] at hsucc
      exact (decide_eq_true (by omega)).symm
  refine ⟨a + b - k₀, ?_⟩
  rw [← hrot_eq, List.rotate_rotate, Nat.add_sub_cancel' hk₀_lt.le, ← hlen, List.rotate_length]

/-- For any trapped point `u₀` whose `(a + b)`-step active count is identically `b` along every
block `k * (a + b)`, the iterates `xk k = T_z^{k(a+b)}(u₀)` are monotone or antitone and therefore
the prefix active counts `riccatiActCount θ z (xk k) r` (`r ≤ a + b`) stabilize for `k ≥ K`. -/
private lemma exists_eventually_const_block_actCount {θ z u₀ : ℝ} (hθ : 0 < θ)
    (hz_gt : riccatiFixedPt θ [true] < z) (hu₀ : u₀ ∈ Icc (riccatiActive θ z) (z + 1))
    {a b : ℕ} (hcnt_u_mul : ∀ k : ℕ, riccatiActCount θ z u₀ (k * (a + b)) = k * b) :
    ∃ K : ℕ, ∀ r ≤ a + b, ∀ k ≥ K,
      riccatiActCount θ z (thresholdOrbit riccatiPassive (riccatiActive θ) z u₀ (k * (a + b))) r =
        riccatiActCount θ z
          (thresholdOrbit riccatiPassive (riccatiActive θ) z u₀ (K * (a + b))) r := by
  let xk : ℕ → ℝ := fun k ↦ thresholdOrbit riccatiPassive (riccatiActive θ) z u₀ (k * (a + b))
  have hxk_mem : ∀ k : ℕ, xk k ∈ Icc (riccatiActive θ z) (z + 1) := fun k ↦
    thresholdOrbit_mem_trap hθ hz_gt hu₀ (k * (a + b))
  have hxk_cnt : ∀ k : ℕ, riccatiActCount θ z (xk k) (a + b) = b := fun k ↦ by
    have hadd := riccatiActCount_add θ z u₀ (k * (a + b)) (a + b)
    rw [← Nat.succ_mul, hcnt_u_mul (k + 1), hcnt_u_mul k, Nat.succ_mul] at hadd
    change riccatiActCount θ z (thresholdOrbit riccatiPassive (riccatiActive θ) z u₀
      (k * (a + b))) (a + b) = b
    omega
  have hxk_step : ∀ k : ℕ,
      (liftStep θ z)^[a + b] (toLex ((0 : ℤ), xk k)) = toLex ((b : ℤ), xk (k + 1)) := fun k ↦ by
    rw [liftStep_iterate_eq]
    have horb_step : thresholdOrbit riccatiPassive (riccatiActive θ) z (xk k) (a + b) =
        xk (k + 1) := by
      simp only [xk, thresholdOrbit_def, ← Function.iterate_add_apply,
        add_comm (a + b) (k * (a + b)), ← Nat.succ_mul]
    rw [← riccatiActCount_def, hxk_cnt k, zero_add, horb_step]
  have hmono_or_anti : Monotone xk ∨ Antitone xk := by
    rcases le_total (xk 0) (xk 1) with hle | hge
    · left
      refine monotone_nat_of_le_succ fun k ↦ ?_
      induction k with
      | zero => exact hle
      | succ k ih =>
        have hstep_le : (liftStep θ z)^[a + b] (toLex ((0 : ℤ), xk k)) ≤
            (liftStep θ z)^[a + b] (toLex ((0 : ℤ), xk (k + 1))) := by
          rcases eq_or_lt_of_le ih with heq | hlt
          · rw [heq]
          · exact (liftStep_iterate_strictMono_trap hθ hz_gt
              (p := toLex ((0 : ℤ), xk k)) (q := toLex ((0 : ℤ), xk (k + 1)))
              (hxk_mem k) (hxk_mem (k + 1)) (Prod.Lex.lt_iff.mpr (Or.inr ⟨rfl, hlt⟩)) (a + b)).le
        rw [hxk_step k, hxk_step (k + 1), Prod.Lex.le_iff] at hstep_le
        exact hstep_le.elim (fun h ↦ absurd h (lt_irrefl _)) (fun h ↦ h.2)
    · right
      refine antitone_nat_of_succ_le fun k ↦ ?_
      induction k with
      | zero => exact hge
      | succ k ih =>
        have hstep_le : (liftStep θ z)^[a + b] (toLex ((0 : ℤ), xk (k + 1))) ≤
            (liftStep θ z)^[a + b] (toLex ((0 : ℤ), xk k)) := by
          rcases eq_or_lt_of_le ih with heq | hlt
          · rw [heq]
          · exact (liftStep_iterate_strictMono_trap hθ hz_gt
              (p := toLex ((0 : ℤ), xk (k + 1))) (q := toLex ((0 : ℤ), xk k))
              (hxk_mem (k + 1)) (hxk_mem k) (Prod.Lex.lt_iff.mpr (Or.inr ⟨rfl, hlt⟩)) (a + b)).le
        rw [hxk_step (k + 1), hxk_step k, Prod.Lex.le_iff] at hstep_le
        exact hstep_le.elim (fun h ↦ absurd h (lt_irrefl _)) (fun h ↦ h.2)
  have hconst_r : ∀ r ≤ a + b, ∃ K : ℕ, ∀ k ≥ K,
      riccatiActCount θ z (xk k) r = riccatiActCount θ z (xk K) r := fun r _ ↦ by
    rcases hmono_or_anti with hmono | hanti
    · have hc_mono : Monotone (fun k ↦ riccatiActCount θ z (xk k) r) := fun k₁ k₂ h12 ↦
        (riccatiActCount_mono_and_bound hθ hz_gt (hxk_mem k₁) (hxk_mem k₂) (hmono h12) r).1
      have hne : (Set.range fun k ↦ riccatiActCount θ z (xk k) r).Nonempty := ⟨_, 0, rfl⟩
      have hbdd : BddAbove (Set.range fun k ↦ riccatiActCount θ z (xk k) r) :=
        ⟨r, by rintro _ ⟨k, rfl⟩; exact List.prefixCount_le _ _⟩
      obtain ⟨K, hK⟩ := Nat.sSup_mem hne hbdd
      refine ⟨K, fun k hk ↦ le_antisymm ?_ (hc_mono hk)⟩
      calc riccatiActCount θ z (xk k) r
          ≤ sSup (Set.range fun j ↦ riccatiActCount θ z (xk j) r) := le_csSup hbdd ⟨k, rfl⟩
        _ = riccatiActCount θ z (xk K) r := hK.symm
    · have hc_anti : Antitone (fun k ↦ riccatiActCount θ z (xk k) r) := fun k₁ k₂ h12 ↦
        (riccatiActCount_mono_and_bound hθ hz_gt (hxk_mem k₂) (hxk_mem k₁) (hanti h12) r).1
      classical
      have hex : ∃ m, ∃ k, riccatiActCount θ z (xk k) r = m := ⟨_, 0, rfl⟩
      obtain ⟨K, hK⟩ := Nat.find_spec hex
      refine ⟨K, fun k hk ↦ le_antisymm (hc_anti hk) ?_⟩
      rw [hK]; exact Nat.find_min' hex ⟨k, rfl⟩
  choose Kf hKf using hconst_r
  refine ⟨Finset.sup (Finset.range (a + b + 1)) (fun r ↦ if hr : r ≤ a + b then Kf r hr else 0),
    fun r hr k hk ↦ ?_⟩
  have hr_le : Kf r hr ≤ Finset.sup (Finset.range (a + b + 1))
      (fun r ↦ if hr : r ≤ a + b then Kf r hr else 0) := by
    have hmem : r ∈ Finset.range (a + b + 1) := Finset.mem_range.mpr (by omega)
    have hle := Finset.le_sup (f := fun r ↦ if hr : r ≤ a + b then Kf r hr else 0) hmem
    simpa [hr] using hle
  exact (hKf r hr k (hr_le.trans hk)).trans (hKf r hr _ hr_le).symm

/-- Global eventual periodicity on Christoffel intervals: for $\theta > 0$, any Christoffel central
word $p$, any threshold $z \in [y_{01p}, y_{10p})$, and any initial state $x \ge 0$, the threshold
itinerary is eventually periodic and equal to a cyclic shift of `false :: p ++ [true]` (`0p1`). -/
theorem riccati_eventually_periodic_of_mem_christoffelInterval {θ z x : ℝ} {p : List Bool}
    (hθ : 0 < θ) (hp : IsChristoffelCentralWord p) (hz : z ∈ christoffelInterval θ p)
    (hx : 0 ≤ x) :
    ∃ (T j : ℕ), ∀ s : ℕ,
      thresholdAction riccatiPassive (riccatiActive θ) z x (T + s) =
        ((false :: p ++ [true]).rotate j)[s % (p.length + 2)]'(by
          simp only [List.length_rotate, List.length_cons, List.length_append, List.length_nil]
          exact Nat.mod_lt s (by omega)) := by
  obtain ⟨a, b, ha, hb, hcop, rfl⟩ := hp
  have hz_gt : riccatiFixedPt θ [true] < z :=
    (riccatiFixedPt_active_lt_zero_one_cons hθ _).trans_le hz.1
  have hpos : 0 < a + b := by omega
  obtain ⟨T₀, hT₀⟩ := exists_thresholdOrbit_mem_trap hθ hz_gt hx
  set u₀ := thresholdOrbit riccatiPassive (riccatiActive θ) z x T₀
  have hdiag := riccati_diagonal_itinerary_of_mem_christoffelInterval hθ
    ⟨a, b, ha, hb, hcop, rfl⟩ hz
  have hrot : riccatiRotNum θ z = (b : ℝ) / (a + b : ℝ) :=
    (riccatiRotNum_eq_div_iff_mem_Icc hθ hz_gt ha hb hcop).mpr ⟨hz.1, hz.2.le⟩
  have hφ1_lt : riccatiActive θ z < z := riccatiActive_lt_self_of_fixedPt_lt hθ hz_gt
  have hmem0 : riccatiActive θ z ∈ Icc (riccatiActive θ z) (z + 1) := ⟨le_rfl, by linarith⟩
  have hmem1 : z + 1 ∈ Icc (riccatiActive θ z) (z + 1) := ⟨by linarith, le_rfl⟩
  have hw0 : List.lowerChristoffel a b = false :: List.centralWord a b ++ [true] :=
    List.lowerChristoffel_eq_false_append_central_append_true ha hb
  have hw1 : List.upperChristoffel a b = true :: List.centralWord a b ++ [false] :=
    List.upperChristoffel_eq_true_append_central_append_false ha hb hcop
  have hcnt_lo_mul : ∀ k : ℕ, riccatiActCount θ z (riccatiActive θ z) (k * (a + b)) = k * b := by
    intro k
    have hact_eq : thresholdAction riccatiPassive (riccatiActive θ) z (riccatiActive θ z) =
        List.periodicWord (false :: List.centralWord a b ++ [true]) (List.cons_ne_nil _ _) :=
      funext hdiag.1
    have hlen_w : (false :: List.centralWord a b ++ [true]).length = a + b := by
      rw [← hw0, List.length_lowerChristoffel]
    rw [riccatiActCount_def, hact_eq, ← hlen_w, List.prefixCount_periodicWord_mul_length, ← hw0,
      List.countTrue_lowerChristoffel hpos]
  have hcnt_hi_mul : ∀ k : ℕ, riccatiActCount θ z (z + 1) (k * (a + b)) = k * b := by
    intro k
    have hact_eq : thresholdAction riccatiPassive (riccatiActive θ) z (z + 1) =
        List.periodicWord (true :: List.centralWord a b ++ [false]) (List.cons_ne_nil _ _) :=
      funext fun t ↦ by simpa [riccatiPassive_apply] using hdiag.2 t
    have hlen_w : (true :: List.centralWord a b ++ [false]).length = a + b := by
      rw [← hw1, List.length_upperChristoffel]
    rw [riccatiActCount_def, hact_eq, ← hlen_w, List.prefixCount_periodicWord_mul_length, ← hw1,
      List.countTrue_upperChristoffel hpos]
  have hcnt_u_mul : ∀ k : ℕ, riccatiActCount θ z u₀ (k * (a + b)) = k * b := fun k ↦ by
    have h1 := (riccatiActCount_mono_and_bound hθ hz_gt hmem0 hT₀ hT₀.1 (k * (a + b))).1
    have h2 := (riccatiActCount_mono_and_bound hθ hz_gt hT₀ hmem1 hT₀.2 (k * (a + b))).1
    rw [hcnt_lo_mul k] at h1; rw [hcnt_hi_mul k] at h2; omega
  let xk : ℕ → ℝ := fun k ↦ thresholdOrbit riccatiPassive (riccatiActive θ) z u₀ (k * (a + b))
  have hxk_mem : ∀ k : ℕ, xk k ∈ Icc (riccatiActive θ z) (z + 1) := fun k ↦
    thresholdOrbit_mem_trap hθ hz_gt hT₀ (k * (a + b))
  have hxk_cnt : ∀ k : ℕ, riccatiActCount θ z (xk k) (a + b) = b := fun k ↦ by
    have hadd := riccatiActCount_add θ z u₀ (k * (a + b)) (a + b)
    rw [← Nat.succ_mul, hcnt_u_mul (k + 1), hcnt_u_mul k, Nat.succ_mul] at hadd
    change riccatiActCount θ z (thresholdOrbit riccatiPassive (riccatiActive θ) z u₀
      (k * (a + b))) (a + b) = b
    omega
  obtain ⟨K, hK⟩ := exists_eventually_const_block_actCount hθ hz_gt hT₀ hcnt_u_mul
  set v : List Bool := List.ofFn fun i : Fin (a + b) ↦
    thresholdAction riccatiPassive (riccatiActive θ) z (xk K) i.1
  have hv_len : v.length = a + b := by simp [v]
  have hv_ne : v ≠ [] := by intro h; rw [h] at hv_len; simp at hv_len; omega
  have hper_xk : ∀ s : ℕ, thresholdAction riccatiPassive (riccatiActive θ) z (xk K) s =
      List.periodicWord v hv_ne s := by
    intro s
    set q := s / (a + b)
    set r := s % (a + b)
    have hr : r < a + b := Nat.mod_lt s hpos
    have hs : s = q * (a + b) + r :=
      (Nat.div_add_mod s (a + b)).symm.trans (by rw [Nat.mul_comm])
    have horb_q : thresholdOrbit riccatiPassive (riccatiActive θ) z (xk K) (q * (a + b) + r) =
        thresholdOrbit riccatiPassive (riccatiActive θ) z (xk (K + q)) r := by
      simp only [xk, thresholdOrbit_def, ← Function.iterate_add_apply]
      congr 1; ring
    have hact_q : thresholdAction riccatiPassive (riccatiActive θ) z (xk K) s =
        thresholdAction riccatiPassive (riccatiActive θ) z (xk (K + q)) r := by
      rw [hs, thresholdAction_def, thresholdAction_def, horb_q]
    have hK1 := hK (r + 1) hr (K + q) (Nat.le_add_right K q)
    have hK0 := hK r hr.le (K + q) (Nat.le_add_right K q)
    rw [hact_q, thresholdAction_eq_decide_actCount_gt, show xk (K + q) =
      thresholdOrbit riccatiPassive (riccatiActive θ) z u₀ ((K + q) * (a + b)) from rfl,
      hK1, hK0, ← thresholdAction_eq_decide_actCount_gt, List.periodicWord_def]
    simp only [v, List.length_ofFn, List.getElem_ofFn, r]; rfl
  have hv_cnt : v.count true = b := by
    change riccatiActCount θ z (xk K) (a + b) = b
    exact hxk_cnt K
  have hv_bal : ∀ s n : ℕ, (n * b) / (a + b) ≤
      List.prefixCount (fun t ↦ List.periodicWord v hv_ne (s + t)) n := fun s n ↦ by
    have hmem_s : thresholdOrbit riccatiPassive (riccatiActive θ) z (xk K) s ∈
        Icc (riccatiActive θ z) (z + 1) := thresholdOrbit_mem_trap hθ hz_gt (hxk_mem K) s
    have hlo_s := (riccatiActCount_mono_and_bound hθ hz_gt hmem0 hmem_s hmem_s.1 n).1
    have hcnt_lo_n : riccatiActCount θ z (riccatiActive θ z) n = (n * b) / (a + b) := by
      by_cases hdvd : (a + b) ∣ n
      · obtain ⟨k, rfl⟩ := hdvd
        rw [Nat.mul_comm (a + b) k, hcnt_lo_mul k, Nat.mul_assoc, Nat.mul_comm (a + b) b,
          ← Nat.mul_assoc, Nat.mul_div_cancel _ hpos]
      · exact actCount_lower_eq_div_of_rotNum_eq hθ hz_gt ha hb hcop hrot hdvd
    rw [hcnt_lo_n] at hlo_s
    refine hlo_s.trans_eq ?_
    rw [riccatiActCount_def, List.prefixCount_eq_sum, List.prefixCount_eq_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have horb_si : thresholdOrbit riccatiPassive (riccatiActive θ) z
        (thresholdOrbit riccatiPassive (riccatiActive θ) z (xk K) s) i =
        thresholdOrbit riccatiPassive (riccatiActive θ) z (xk K) (s + i) := by
      simp only [thresholdOrbit_def, add_comm s i, Function.iterate_add_apply]
    have hact_si : thresholdAction riccatiPassive (riccatiActive θ) z
        (thresholdOrbit riccatiPassive (riccatiActive θ) z (xk K) s) i =
        List.periodicWord v hv_ne (s + i) := by
      rw [← hper_xk (s + i), thresholdAction_def, thresholdAction_def, horb_si]
    rw [hact_si]
  obtain ⟨j, hj⟩ := word_eq_rotate_lowerChristoffel_of_balanced ha hb v hv_len hv_cnt hv_bal
  refine ⟨T₀ + K * (a + b), j, fun s ↦ ?_⟩
  have horb_T : thresholdOrbit riccatiPassive (riccatiActive θ) z x (T₀ + K * (a + b) + s) =
      thresholdOrbit riccatiPassive (riccatiActive θ) z (xk K) s := by
    simp only [xk, u₀, thresholdOrbit_def, ← Function.iterate_add_apply]
    congr 1; ring
  have hact_T : thresholdAction riccatiPassive (riccatiActive θ) z x (T₀ + K * (a + b) + s) =
      thresholdAction riccatiPassive (riccatiActive θ) z (xk K) s := by
    simp only [thresholdAction_def, horb_T]
  rw [hact_T, hper_xk s, List.periodicWord_def]
  have hlen_p : (List.centralWord a b).length + 2 = a + b := by
    simp [List.length_centralWord]; omega
  simp only [hj, hw0, List.length_rotate, List.length_cons, List.length_append, List.length_nil,
    hlen_p]

/-- Exceptional right-endpoint tail coalescence: for $\theta > 0$ and any Christoffel central word
$p$, at the right endpoint $x = y_{10p}$, the threshold itineraries from $\varphi_1(x)$ and
$\varphi_0(x)$ start with `false` and `true` respectively, and then agree at every subsequent
step `k + 1`. -/
theorem riccati_exceptional_itinerary_at_one_zero_christoffel {θ : ℝ} {p : List Bool}
    (hθ : 0 < θ) (hp : IsChristoffelCentralWord p) :
    let x := riccatiFixedPt θ (true :: false :: p)
    thresholdAction riccatiPassive (riccatiActive θ) x (riccatiActive θ x) 0 = false ∧
    thresholdAction riccatiPassive (riccatiActive θ) x (riccatiPassive x) 0 = true ∧
    ∀ k : ℕ,
      thresholdAction riccatiPassive (riccatiActive θ) x (riccatiActive θ x) (k + 1) =
        thresholdAction riccatiPassive (riccatiActive θ) x (riccatiPassive x) (k + 1) := by
  obtain ⟨a, b, ha, hb, hcop, rfl⟩ := hp
  intro x
  have hpos : 0 < a + b := by omega
  have hx_gt : riccatiFixedPt θ [true] < x :=
    (riccatiFixedPt_active_lt_zero_one_cons hθ _).trans
      (riccatiFixedPt_zero_one_lt_one_zero hθ _)
  have hx_nn : 0 ≤ x := (riccatiFixedPt_nonneg θ [true]).trans hx_gt.le
  have hrot : riccatiRotNum θ x = (b : ℝ) / (a + b : ℝ) :=
    (riccatiRotNum_eq_div_iff_mem_Icc hθ hx_gt ha hb hcop).mpr
      ⟨(riccatiFixedPt_zero_one_lt_one_zero hθ _).le, le_rfl⟩
  have hndvd : ¬ (a + b) ∣ (a + b - 1) := fun h ↦ by have := Nat.le_of_dvd (by omega) h; omega
  have hhit :
      thresholdOrbit riccatiPassive (riccatiActive θ) x (riccatiActive θ x) (a + b - 1) = x := by
    rw [thresholdOrbit_lower_pred_eq hθ hx_gt ha hb hcop hrot]
    exact riccatiWord_riccatiFixedPt hθ (by simp)
  have hcoalesce : thresholdOrbit riccatiPassive (riccatiActive θ) x (riccatiActive θ x) (a + b) =
      x + 1 := by
    rw [show a + b = (a + b - 1) + 1 by omega, thresholdOrbit_succ, hhit,
      thresholdStep_of_le le_rfl, riccatiPassive_apply]
  have hb_hi : riccatiActCount θ x (x + 1) (a + b) = b := by
    rw [show a + b = (a + b - 1) + 1 by omega, riccatiActCount_def, List.prefixCount_succ,
      ← riccatiActCount_def,
      actCount_upper_eq_div_add_one_of_rotNum_eq hθ hx_gt ha hb hcop hrot hndvd,
      pred_mul_div_add ha hb]
    have hlt : thresholdOrbit riccatiPassive (riccatiActive θ) x (x + 1) (a + b - 1) < x := by
      rw [thresholdOrbit_upper_pred_eq hθ hx_gt ha hb hcop hrot]
      exact (riccatiWord_lt_self_iff_fixedPt_lt hθ (by simp) hx_nn).mpr
        (riccatiFixedPt_zero_one_lt_one_zero hθ _)
    rw [(thresholdAction_eq_false_iff _ _ _ _ _).mpr hlt.le]; simp; omega
  have hhi := actCount_upper_periodic_of_eq_b hθ hx_gt ha hb hcop hrot hb_hi
  have hw1 : List.upperChristoffel a b = true :: List.centralWord a b ++ [false] :=
    List.upperChristoffel_eq_true_append_central_append_false ha hb hcop
  have hhi_per : ∀ t : ℕ, thresholdAction riccatiPassive (riccatiActive θ) x (x + 1) (t + (a + b)) =
      thresholdAction riccatiPassive (riccatiActive θ) x (x + 1) t := fun t ↦ by
    rw [hhi, hhi]
    have hlen_u : (List.upperChristoffel a b).length = a + b := List.length_upperChristoffel a b
    simpa [hlen_u] using List.periodicWord_add_length (List.upperChristoffel a b)
      (by intro h; rw [h] at hlen_u; simp at hlen_u; omega) t
  refine ⟨?_, ?_, fun k ↦ ?_⟩
  · rw [thresholdAction_eq_false_iff, thresholdOrbit_zero]
    exact (riccatiActive_lt_self_of_fixedPt_lt hθ hx_gt).le
  · rw [thresholdAction_eq_true_iff, thresholdOrbit_zero, riccatiPassive_apply]; linarith
  · rw [riccatiPassive_apply]
    by_cases hk : k < a + b - 2
    · rw [first_actions_lower_of_rotNum_eq hθ hx_gt ha hb hcop hrot (by omega),
        first_actions_upper_of_rotNum_eq hθ hx_gt ha hb hcop hrot (by omega)]
      simp only [List.getElem_cons_succ]
    · by_cases hkeq : k = a + b - 2
      · subst hkeq
        have h1 : thresholdAction riccatiPassive (riccatiActive θ) x (riccatiActive θ x)
            (a + b - 2 + 1) = false := by
          rw [show a + b - 2 + 1 = a + b - 1 by omega, thresholdAction_eq_false_iff, hhit]
        have h2 : thresholdAction riccatiPassive (riccatiActive θ) x (x + 1) (a + b - 2 + 1) =
            false := by
          rw [show a + b - 2 + 1 = a + b - 1 by omega, hhi, List.periodicWord_def]
          have hlen_r : (true :: List.centralWord a b ++ [false]).length = a + b := by
            rw [← hw1, List.length_upperChristoffel]
          have hget : (List.upperChristoffel a b)[(a + b - 1) %
                (List.upperChristoffel a b).length]'(
              Nat.mod_lt _ (by rw [List.length_upperChristoffel]; omega)) =
              (true :: List.centralWord a b ++ [false])[a + b - 1]'(by omega) := by
            simp only [hw1, hlen_r, Nat.mod_eq_of_lt (by omega : a + b - 1 < a + b)]
          rw [hget]
          have hlen_c : (true :: List.centralWord a b).length = a + b - 1 := by
            simp [List.length_centralWord]; omega
          rw [List.getElem_append_right hlen_c.le]; simp [hlen_c]
        rw [h1, h2]
      · set m := k + 1 - (a + b)
        have hkm : k + 1 = (a + b) + m := by omega
        have horb_m : thresholdOrbit riccatiPassive (riccatiActive θ) x (riccatiActive θ x)
            ((a + b) + m) = thresholdOrbit riccatiPassive (riccatiActive θ) x (x + 1) m := by
          rw [thresholdOrbit_def, add_comm (a + b) m, Function.iterate_add_apply,
            ← thresholdOrbit_def, ← thresholdOrbit_def, hcoalesce]
        rw [hkm, thresholdAction_def, horb_m, ← thresholdAction_def, add_comm (a + b) m, hhi_per m]

private lemma isRiccatiSturmianPoint_of_irrational_rotNum {θ x : ℝ} (hθ : 0 < θ)
    (hx : riccatiFixedPt θ [true] < x) (hirr : Irrational (riccatiRotNum θ x)) :
    IsRiccatiSturmianPoint θ x := by
  set α := riccatiRotNum θ x
  have hx_nn : 0 ≤ x := (riccatiFixedPt_nonneg θ [true]).trans hx.le
  have hα_mem : α ∈ Ioo (0 : ℝ) 1 := riccatiRotNum_mem_Ioo hθ hx
  have hcnt_lo : ∀ n : ℕ, (riccatiActCount θ x (riccatiActive θ x) n : ℤ) = ⌊(n : ℝ) * α⌋ := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [riccatiActCount_def]
    · have hb := riccatiRotNum_lower_bounds hθ hx (by omega : 1 ≤ n)
      have hne : (n : ℝ) * α ≠ ((riccatiActCount θ x (riccatiActive θ x) n + 1 : ℕ) : ℝ) := by
        intro heq
        have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
        exact hirr ⟨((riccatiActCount θ x (riccatiActive θ x) n + 1 : ℕ) : ℚ) / (n : ℚ), by
          push_cast at heq ⊢; field_simp [hn_ne]; linarith⟩
      have hlt : (n : ℝ) * α < ((riccatiActCount θ x (riccatiActive θ x) n : ℤ) + 1 : ℝ) := by
        push_cast at hne ⊢
        exact lt_of_le_of_ne hb.2 hne
      exact (Int.floor_eq_iff.mpr ⟨by exact_mod_cast hb.1, hlt⟩).symm
  have hcnt_hi : ∀ n : ℕ, 1 ≤ n →
      (riccatiActCount θ x (x + 1) n : ℤ) = ⌊(n : ℝ) * α⌋ + 1 := by
    intro n hn
    have hb := riccatiRotNum_upper_bounds hθ hx hn
    have hne : (n : ℝ) * α ≠ (riccatiActCount θ x (x + 1) n : ℝ) := by
      intro heq
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      exact hirr ⟨(riccatiActCount θ x (x + 1) n : ℚ) / (n : ℚ), by
        push_cast; field_simp [hn_ne]; linarith⟩
    have hpos_cnt : 1 ≤ riccatiActCount θ x (x + 1) n := by
      by_contra h0
      have hz0 : riccatiActCount θ x (x + 1) n = 0 := by omega
      rw [hz0, Nat.cast_zero] at hb
      have : (0 : ℝ) < (n : ℝ) * α := mul_pos (Nat.cast_pos.mpr hn) hα_mem.1
      linarith
    have hlt : (n : ℝ) * α < (riccatiActCount θ x (x + 1) n : ℝ) := lt_of_le_of_ne hb.2 hne
    have hfl : ⌊(n : ℝ) * α⌋ = (riccatiActCount θ x (x + 1) n : ℤ) - 1 :=
      Int.floor_eq_iff.mpr ⟨by push_cast; linarith [hb.1], by push_cast; linarith⟩
    omega
  refine ⟨hx_nn, α, hirr, hα_mem.1, hα_mem.2, ?_, ?_, fun k ↦ ?_, fun k ↦ ?_⟩
  · rw [thresholdAction_eq_false_iff, thresholdOrbit_zero]
    exact (riccatiActive_lt_self_of_fixedPt_lt hθ hx).le
  · rw [thresholdAction_eq_true_iff, thresholdOrbit_zero, riccatiPassive_apply]; linarith
  · rw [thresholdAction_eq_decide_actCount_gt, List.characteristicSturmian_def,
      List.lowerSturmian_def]
    have h1 := hcnt_lo (k + 1 + 1)
    have h2 := hcnt_lo (k + 1)
    congr 1; exact propext (by omega)
  · rw [riccatiPassive_apply, thresholdAction_eq_decide_actCount_gt,
      List.characteristicSturmian_def, List.lowerSturmian_def]
    have h1 := hcnt_hi (k + 1 + 1) (by omega)
    have h2 := hcnt_hi (k + 1) (by omega)
    congr 1; exact propext (by omega)

/-- Complete half-line partition for the scalar Riccati–Möbius gap map: for $\theta > 0$, every
$x \ge 0$ lies in $[0, y_1)$, $\{y_1\}$, a Christoffel interval $[y_{01p}, y_{10p})$, an
exceptional right endpoint $\{y_{10p}\}$, or is a Sturmian point. -/
theorem riccati_halfLine_partition {θ x : ℝ} (hθ : 0 < θ) (hx : 0 ≤ x) :
    x ∈ Ico 0 (riccatiFixedPt θ [true]) ∨
    x = riccatiFixedPt θ [true] ∨
    (∃ p : List Bool, IsChristoffelCentralWord p ∧
      (x ∈ christoffelInterval θ p ∨ x = riccatiFixedPt θ (true :: false :: p))) ∨
    IsRiccatiSturmianPoint θ x := by
  rcases lt_trichotomy x (riccatiFixedPt θ [true]) with hlt | heq | hgt
  · exact Or.inl ⟨hx, hlt⟩
  · exact Or.inr (Or.inl heq)
  · by_cases hirr : Irrational (riccatiRotNum θ x)
    · exact Or.inr (Or.inr (Or.inr (isRiccatiSturmianPoint_of_irrational_rotNum hθ hgt hirr)))
    · rw [Irrational, not_not] at hirr
      obtain ⟨q, hq⟩ := hirr
      have hmem := riccatiRotNum_mem_Ioo hθ hgt
      rw [← hq] at hmem
      have hq0 : (0 : ℚ) < q := by exact_mod_cast hmem.1
      have hq1 : q < 1 := by exact_mod_cast hmem.2
      have hnum_pos : 0 < q.num := Rat.num_pos.mpr hq0
      have hden_pos : 0 < q.den := q.pos
      have hnum_lt_den : q.num.toNat < q.den := by
        have hlt_q : (q.num : ℚ) / (q.den : ℚ) < 1 := by simpa [Rat.num_div_den] using hq1
        have hlt_z : (q.num : ℚ) < (q.den : ℚ) := (div_lt_one (by positivity)).mp hlt_q
        have hlt_int : q.num < (q.den : ℤ) := by exact_mod_cast hlt_z
        omega
      set b := q.num.toNat
      set a := q.den - b
      have ha : 1 ≤ a := by omega
      have hb : 1 ≤ b := by omega
      have hcop : Nat.Coprime a b := by
        have hred : Nat.Coprime b q.den := by
          have hb_eq : q.num.natAbs = b := by omega
          simpa [hb_eq] using q.reduced
        have hsum : a + b = q.den := by omega
        have hcop_ba : Nat.Coprime b (a + b) := hsum.symm ▸ hred
        simpa [Nat.coprime_add_self_right] using hcop_ba.symm
      have hrot_eq : riccatiRotNum θ x = (b : ℝ) / (a + b : ℝ) := by
        rw [← hq, Rat.cast_def]
        have hnum_eq : (q.num : ℝ) = (b : ℝ) := by
          exact_mod_cast (Int.toNat_of_nonneg hnum_pos.le).symm
        have hden_eq : (q.den : ℝ) = (a + b : ℝ) := by
          exact_mod_cast (show q.den = a + b by omega)
        rw [hnum_eq, hden_eq]
      have hx_Icc := (riccatiRotNum_eq_div_iff_mem_Icc hθ hgt ha hb hcop).mp hrot_eq
      refine Or.inr (Or.inr (Or.inl ⟨List.centralWord a b, ⟨a, b, ha, hb, hcop, rfl⟩, ?_⟩))
      rcases eq_or_lt_of_le hx_Icc.2 with hEq | hLt
      · exact Or.inr hEq
      · exact Or.inl ⟨hx_Icc.1, hLt⟩

end DanceSilanderTheorems

/-! ### 3. Concrete Nontrivial Positive and Negative Witnesses -/

section ConcreteWitnesses

/-- Positive witness: `[] = centralWord 1 1` is a Christoffel central word. -/
theorem isChristoffelCentralWord_nil : IsChristoffelCentralWord [] :=
  ⟨1, 1, le_rfl, le_rfl, by decide, by decide⟩

/-- Positive witness: `[false] = centralWord 2 1` is a Christoffel central word. -/
theorem isChristoffelCentralWord_false : IsChristoffelCentralWord [false] :=
  ⟨2, 1, by omega, le_rfl, by decide, by decide⟩

/-- Positive witness: `[false, true, false] = centralWord 3 2` is a Christoffel central word. -/
theorem isChristoffelCentralWord_false_true_false :
    IsChristoffelCentralWord [false, true, false] :=
  ⟨3, 2, by omega, by omega, by decide, by decide⟩

/-- Negative witness: `[true, false]` is not a palindrome, hence not a Christoffel central word. -/
theorem not_isChristoffelCentralWord_true_false : ¬ IsChristoffelCentralWord [true, false] := by
  rintro ⟨a, b, ha, hb, hcop, heq⟩
  have hrev := List.centralWord_reverse ha hb hcop
  rw [← heq] at hrev
  exact absurd hrev (by decide)

/-- Negative witness: the all-active fixed point $y_1$ never belongs to any Christoffel interval
$I_p = [y_{01p}, y_{10p})$. -/
theorem not_mem_christoffelInterval_active_fixedPt {θ : ℝ} (hθ : 0 < θ) (p : List Bool) :
    riccatiFixedPt θ [true] ∉ christoffelInterval θ p := fun h ↦
  not_lt_of_ge h.1 (riccatiFixedPt_active_lt_zero_one_cons hθ p)

/-- Negative witness: the all-active fixed point $y_1$ is never a Sturmian threshold point, since
its positive-time itinerary from $\varphi_0(y_1)$ is identically `true`, contradicting irrational
slope $\alpha \in (0, 1)$. -/
theorem not_isRiccatiSturmianPoint_active_fixedPt {θ : ℝ} (hθ : 0 < θ) :
    ¬ IsRiccatiSturmianPoint θ (riccatiFixedPt θ [true]) := by
  rintro ⟨_, α, _, hα0, hα1, _, _, _, hpass⟩
  have hall : ∀ k : ℕ, List.characteristicSturmian α k = true := fun k ↦ by
    rw [← hpass k]
    exact riccati_thresholdAction_at_fixedPt_passive hθ (k + 1)
  have hcnt : ∀ n : ℕ, List.prefixCount (List.lowerSturmian α) (n + 1) = n := fun n ↦ by
    induction n with
    | zero =>
      rw [List.prefixCount_succ, List.prefixCount_zero, List.lowerSturmian_zero hα0.le hα1]; simp
    | succ n ih =>
      rw [List.prefixCount_succ, ih, ← List.characteristicSturmian_def, hall n]; simp
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / (1 - α))
  have hfl := List.prefixCount_lowerSturmian hα0.le hα1 (N + 2)
  rw [hcnt (N + 1)] at hfl
  have hle : ((N + 1 : ℕ) : ℝ) ≤ ((N + 2 : ℕ) : ℝ) * α := by
    have := Int.floor_le (((N + 2 : ℕ) : ℝ) * α)
    rw [← hfl] at this; exact_mod_cast this
  have h1 : 1 < (N : ℝ) * (1 - α) := (div_lt_iff₀ (show 0 < 1 - α by linarith)).mp hN
  push_cast at hle
  nlinarith

end ConcreteWitnesses

end Dynamics
