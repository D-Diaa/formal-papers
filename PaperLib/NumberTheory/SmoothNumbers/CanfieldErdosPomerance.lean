module

public import PaperLib.NumberTheory.SmoothNumbers.Rankin

import PaperLib.NumberTheory.EulerProduct.MeisselMertens
import PaperLib.NumberTheory.SmoothNumbers.DivisorTotient
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The Canfield–Erdős–Pomerance Smooth Counting Asymptotic

This module proves the unconditional smooth counting asymptotic of de Bruijn (1951) and Canfield,
Erdős, and Pomerance (1983, *J. Number Theory* **17**, 1–28): for every fixed $\alpha > 1$,
uniformly as $u \to \infty$ with $y \ge 2$ and $(\log(y^u))^\alpha \le y$ (equivalently $x = y^u$
with $u \to \infty$, $y \ge 2$, and $(\log x)^\alpha \le y$),
$$\Psi(y^u, y) = |\mathcal{S}(y^u, y)| = \frac{y^u}{u^{(1 + o(1)) u}}.$$

The proof is completely elementary and self-contained on top of Rankin's Euler-product upper bound
and quantitative Mertens estimates:
* **Uniform lower bound (`Nat.exists_card_smoothUpToReal_rpow_ge_cep`)**: for every
  $\varepsilon > 0$, choosing $s = (1 + \min(\varepsilon / 2, 1 / 2))^{-1}$ and using Mertens's
  second theorem to bound $\sum_{y^s < p \le y} p^{-1}$ from below, an induction on
  $m \in \mathbb{N}$ over intervals $u \in [0, 1 + m s]$ via prime-divisor fiber counting gives
  $y^u / u^{(1 + \varepsilon) u} \le |\mathcal{S}(y^u, y)|$ for all $u \ge u_0$ and $y \ge Y_0$.
* **Uniform upper bound (`Nat.exists_card_smoothUpToReal_rpow_le_cep`)**: for every $\alpha > 1$ and
  $\varepsilon > 0$, bootstrapping $(\log(y^u))^\alpha \le y$ to $\alpha \log u \le \log y$, the
  regime $\log y \le 8 u \log u$ is handled by Rankin's Euler product at
  $\sigma = 1 - (1 - \eta)\frac{\log u}{\log y}$ split at $y^{1 / L}$, while the regime
  $\log y > 8 u \log u$ is proved by Chebyshev–Hildebrand logarithmic weighting and strong induction
  on $\lfloor y^u \rfloor_+$.
* **Two-sided and filter asymptotic forms (`Nat.exists_card_smoothUpToReal_cep`,
  `Nat.tendsto_log_div_card_smoothUpToReal_cep`)**: combining both bounds yields the uniform
  two-sided power estimate and the filter limit
  $\frac{\log(x_i / |\mathcal{S}(x_i, y_i)|)}{u_i \log u_i} \to 1$.

## Main declarations

- `Nat.exists_card_smoothUpToReal_rpow_ge_cep`: uniform lower bound
  $y^u / u^{(1 + \varepsilon) u} \le |\mathcal{S}(y^u, y)|$ for $u \ge u_0$ and $y \ge Y_0$
- `Nat.exists_card_smoothUpToReal_rpow_le_cep`: uniform upper bound
  $|\mathcal{S}(y^u, y)| \le y^u / u^{(1 - \varepsilon) u}$ for $u \ge u_0$, $y \ge 2$, and
  $(\log(y^u))^\alpha \le y$
- `Nat.exists_card_smoothUpToReal_cep`: combined two-sided uniform power-form asymptotic
- `Nat.tendsto_log_div_card_smoothUpToReal_cep`: general filter asymptotic
  $\log(x_i / |\mathcal{S}(x_i, y_i)|) / (u_i \log u_i) \to 1$
-/

public section

open Filter Finset
open scoped Topology

namespace Nat

/-! ### Uniform Canfield–Erdős–Pomerance Lower Bound -/

section LowerBound

private lemma primesLE_sdiff_eq_Ioc_filter_prime (a b : ℕ) :
    Nat.primesLE b \ Nat.primesLE a = (Finset.Ioc a b).filter Nat.Prime := by
  ext p; simp only [Finset.mem_sdiff, Nat.mem_primesLE, Finset.mem_filter, Finset.mem_Ioc]
  by_cases hp : p.Prime <;> [ (simp only [hp, and_true]; omega); simp [hp] ]

private lemma sum_Ioc_prime_inv_ge_log_div_sub {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    Real.log (Real.log b / Real.log a) - 30 / Real.log a ≤
      ∑ p ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, (p : ℝ)⁻¹ := by
  have hb : 2 ≤ b := ha.trans hab
  have hla : 0 < Real.log a := Real.log_pos (one_lt_two.trans_le ha)
  have hlb : 0 < Real.log b := Real.log_pos (one_lt_two.trans_le hb)
  have hsub : Nat.primesLE ⌊a⌋₊ ⊆ Nat.primesLE ⌊b⌋₊ := fun _ hp ↦
    Nat.mem_primesLE.mpr ⟨(Nat.mem_primesLE.mp hp).1.trans (Nat.floor_mono hab),
      (Nat.mem_primesLE.mp hp).2⟩
  have hm_eq : (∑ p ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, (p : ℝ)⁻¹) =
      EulerProduct.mertensSecondSum b - EulerProduct.mertensSecondSum a := by
    simp_rw [← one_div]
    rw [EulerProduct.mertensSecondSum_eq b, EulerProduct.mertensSecondSum_eq a,
      ← Finset.sum_sdiff hsub, primesLE_sdiff_eq_Ioc_filter_prime]; ring
  rw [hm_eq, Real.log_div hlb.ne' hla.ne']
  have h1 := (abs_le.mp
    (EulerProduct.abs_mertensSecondSum_sub_log_log_sub_meisselMertensConstant_le hb)).1
  have h2 := (abs_le.mp
    (EulerProduct.abs_mertensSecondSum_sub_log_log_sub_meisselMertensConstant_le ha)).2
  have hdiv : 15 / Real.log b ≤ 15 / Real.log a :=
    div_le_div_of_nonneg_left (by norm_num) hla (Real.log_le_log (by linarith) hab)
  linarith [show 30 / Real.log a = 15 / Real.log a + 15 / Real.log a by ring]

private noncomputable def cepLowerCoeff (s c : ℝ) (m : ℕ) : ℝ :=
  (1 / 2 : ℝ) * (s * c) ^ m * ∏ j ∈ Finset.range m, (1 + ((j : ℝ) + 1) * s)⁻¹

private lemma cepLowerCoeff_zero (s c : ℝ) : cepLowerCoeff s c 0 = 1 / 2 := by simp [cepLowerCoeff]

private lemma cepLowerCoeff_succ (s c : ℝ) (m : ℕ) :
    cepLowerCoeff s c (m + 1) =
      cepLowerCoeff s c m * (s * c / (1 + ((m : ℝ) + 1) * s)) := by
  dsimp [cepLowerCoeff]; rw [pow_succ, Finset.prod_range_succ, div_eq_mul_inv]; ring

private lemma cepLowerCoeff_pos {s c : ℝ} (hs : 0 < s) (hc : 0 < c) (m : ℕ) :
    0 < cepLowerCoeff s c m :=
  mul_pos (mul_pos (by norm_num) (pow_pos (mul_pos hs hc) m))
    (Finset.prod_pos fun _ _ ↦ inv_pos.mpr (by positivity))

private lemma cepLowerCoeff_succ_le {s c : ℝ} (hs : 0 < s) (hc : 0 < c) (hsc : s * c ≤ 1)
    (m : ℕ) : cepLowerCoeff s c (m + 1) ≤ cepLowerCoeff s c m := by
  rw [cepLowerCoeff_succ]
  have hden : 1 ≤ 1 + ((m : ℝ) + 1) * s := le_add_of_nonneg_right (by positivity)
  exact mul_le_of_le_one_right (cepLowerCoeff_pos hs hc m).le
    ((div_le_one (by positivity)).mpr (hsc.trans hden))

private lemma card_smoothUpToReal_div_le_filter_dvd {X y : ℝ} {p : ℕ} (hp : p.Prime)
    (hpy : (p : ℝ) ≤ y) :
    (Nat.smoothUpToReal (X / (p : ℝ)) y).card ≤
      ((Nat.smoothUpToReal X y).filter (p ∣ ·)).card := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hsub : (Nat.smoothUpToReal (X / (p : ℝ)) y).image (p * ·) ⊆
      (Nat.smoothUpToReal X y).filter (p ∣ ·) := by
    intro n hn
    rcases Finset.mem_image.mp hn with ⟨d, hd, rfl⟩
    rcases Nat.mem_smoothUpToReal_iff_prime_dvd.mp hd with ⟨hd1, hdX, hdp⟩
    refine Finset.mem_filter.mpr ⟨Nat.mem_smoothUpToReal_iff_prime_dvd.mpr
      ⟨Nat.mul_pos hp.pos hd1, by rw [Nat.cast_mul]; exact (le_div_iff₀' hp_pos).mp hdX, ?_⟩,
      dvd_mul_right p d⟩
    intro q hq hq_dvd
    rcases hq.dvd_mul.mp hq_dvd with hqp | hqd
    · exact ((Nat.prime_dvd_prime_iff_eq hq hp).mp hqp) ▸ hpy
    · exact hdp q hq hqd
  calc (Nat.smoothUpToReal (X / (p : ℝ)) y).card
      = ((Nat.smoothUpToReal (X / (p : ℝ)) y).image (p * ·)).card :=
        (Finset.card_image_of_injective _ (mul_right_injective₀ hp.ne_zero)).symm
    _ ≤ ((Nat.smoothUpToReal X y).filter (p ∣ ·)).card := Finset.card_le_card hsub

private lemma card_filter_dvd_prime_Ioc_le {s y u B : ℝ} (hs : 0 < s) (hys : 2 ≤ y ^ s)
    (hy1 : 1 < y) (huB : u ≤ B) {n : ℕ} (hn : n ∈ Nat.smoothUpToReal (y ^ u) y) :
    ((((Finset.Ioc ⌊y ^ s⌋₊ ⌊y⌋₊).filter Nat.Prime).filter (· ∣ n)).card : ℝ) ≤ B / s := by
  set Q := ((Finset.Ioc ⌊y ^ s⌋₊ ⌊y⌋₊).filter Nat.Prime).filter (· ∣ n)
  rcases Nat.mem_smoothUpToReal_iff_prime_dvd.mp hn with ⟨hn1, hnu, _⟩
  have hy0 : 0 < y := zero_lt_one.trans hy1
  have hQ_sub : Q ⊆ n.primeFactors := fun p hp ↦ by
    rcases Finset.mem_filter.mp hp with ⟨hpP, hpn⟩
    exact Nat.mem_primeFactors.mpr ⟨(Finset.mem_filter.mp hpP).2, hpn, by omega⟩
  have hprod_dvd : (∏ p ∈ Q, p) ∣ n :=
    (Finset.prod_dvd_prod_of_subset Q n.primeFactors id hQ_sub).trans (Nat.prod_primeFactors_dvd n)
  have hprod_le : ∏ p ∈ Q, (p : ℝ) ≤ y ^ B := by
    calc ∏ p ∈ Q, (p : ℝ) = ((∏ p ∈ Q, p : ℕ) : ℝ) := (Nat.cast_prod _ _).symm
      _ ≤ (n : ℝ) := by exact_mod_cast Nat.le_of_dvd hn1 hprod_dvd
      _ ≤ y ^ B := hnu.trans (Real.rpow_le_rpow_of_exponent_le hy1.le huB)
  have hpow_le : y ^ (s * (Q.card : ℝ)) ≤ ∏ p ∈ Q, (p : ℝ) := by
    have heq : y ^ (s * (Q.card : ℝ)) = ∏ _p ∈ Q, y ^ s := by
      rw [Finset.prod_const, ← Real.rpow_natCast (y ^ s), ← Real.rpow_mul hy0.le]
    rw [heq]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun p hp ↦ ?_
    have hpI := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
    exact ((Nat.floor_lt (by linarith)).mp (Finset.mem_Ioc.mp hpI).1).le
  exact (le_div_iff₀' hs).mpr ((Real.rpow_le_rpow_left_iff hy1).mp (hpow_le.trans hprod_le))

private lemma cepLowerCoeff_mul_rpow_le_card_smoothUpToReal {s c y : ℝ}
    (hs0 : 0 < s) (hc0 : 0 < c) (hsc : s * c ≤ 1) (hy4 : 4 ≤ y) (hys2 : 2 ≤ y ^ s)
    (hsum_p : c ≤ ∑ p ∈ (Finset.Ioc ⌊y ^ s⌋₊ ⌊y⌋₊).filter Nat.Prime, (p : ℝ)⁻¹) :
    ∀ (m : ℕ) {u : ℝ}, 0 ≤ u → u ≤ 1 + (m : ℝ) * s →
      cepLowerCoeff s c m * y ^ u ≤ ((Nat.smoothUpToReal (y ^ u) y).card : ℝ) := by
  have hy1 : 1 < y := by linarith
  have hy0 : 0 < y := by linarith
  have hlogy : 0 < Real.log y := Real.log_pos hy1
  intro m
  induction m with
  | zero =>
    intro u hu0 hu1
    rw [Nat.cast_zero, zero_mul, add_zero] at hu1
    rw [cepLowerCoeff_zero]
    have hyu1 : 1 ≤ y ^ u := Real.one_le_rpow hy1.le hu0
    have hyu_le_y : y ^ u ≤ y := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hy1.le hu1
    have hsub : Finset.Icc 1 ⌊y ^ u⌋₊ ⊆ Nat.smoothUpToReal (y ^ u) y := fun d hd ↦ by
      rcases Finset.mem_Icc.mp hd with ⟨hd1, hd_fl⟩
      refine Nat.mem_smoothUpToReal.mpr ⟨⟨hd1, hd_fl⟩, fun p hp ↦ ?_⟩
      have hpd : p ≤ d := Nat.le_of_dvd hd1 (Nat.dvd_of_mem_primeFactors hp)
      exact ((Nat.cast_le.mpr (hpd.trans hd_fl)).trans (Nat.floor_le (by positivity))).trans
        hyu_le_y
    have hfl1 : (1 : ℝ) ≤ (⌊y ^ u⌋₊ : ℝ) := by exact_mod_cast (Nat.one_le_floor_iff _).mpr hyu1
    have hfl_ge : (1 / 2 : ℝ) * y ^ u ≤ (⌊y ^ u⌋₊ : ℝ) := by
      linarith [Nat.lt_floor_add_one (y ^ u)]
    calc (1 / 2 : ℝ) * y ^ u ≤ (⌊y ^ u⌋₊ : ℝ) := hfl_ge
      _ = ((Finset.Icc 1 ⌊y ^ u⌋₊).card : ℝ) := by rw [Nat.card_Icc]; simp
      _ ≤ ((Nat.smoothUpToReal (y ^ u) y).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
  | succ m ih =>
    intro u hu0 hu_succ
    by_cases hu_prev : u ≤ 1 + (m : ℝ) * s
    · exact (mul_le_mul_of_nonneg_right (cepLowerCoeff_succ_le hs0 hc0 hsc m)
        (Real.rpow_nonneg hy0.le u)).trans (ih hu0 hu_prev)
    · push Not at hu_prev
      set P := (Finset.Ioc ⌊y ^ s⌋₊ ⌊y⌋₊).filter Nat.Prime
      set B : ℝ := 1 + ((m + 1 : ℕ) : ℝ) * s
      have hB_pos : 0 < B := by positivity
      have hp_step : ∀ p ∈ P, cepLowerCoeff s c m * y ^ u * (p : ℝ)⁻¹ ≤
          ((Nat.smoothUpToReal (y ^ u / (p : ℝ)) y).card : ℝ) := by
        intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hpI, hp_pr⟩
        have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp_pr.pos
        have hp_gt : y ^ s < (p : ℝ) := (Nat.floor_lt (by linarith)).mp (Finset.mem_Ioc.mp hpI).1
        have hp_le : (p : ℝ) ≤ y := (Nat.le_floor_iff hy0.le).mp (Finset.mem_Ioc.mp hpI).2
        have hrat_gt : s < Real.log (p : ℝ) / Real.log y := by
          have hlt := Real.log_lt_log (by linarith) hp_gt
          rw [Real.log_rpow hy0] at hlt
          exact (lt_div_iff₀ hlogy).mpr hlt
        have hrat_le : Real.log (p : ℝ) / Real.log y ≤ 1 :=
          (div_le_one hlogy).mpr (Real.log_le_log hp_pos hp_le)
        set vp : ℝ := u - Real.log (p : ℝ) / Real.log y
        have hvp0 : 0 ≤ vp := by
          have hms : 0 ≤ (m : ℝ) * s := by positivity
          dsimp [vp]; linarith
        have hvp_le : vp ≤ 1 + (m : ℝ) * s := by
          have huB : u ≤ 1 + ((m : ℝ) + 1) * s := by
            simpa [B, add_mul] using hu_succ
          dsimp [vp]; linarith
        have hy_vp : y ^ vp = y ^ u / (p : ℝ) := by
          rw [Real.rpow_def_of_pos hy0, Real.rpow_def_of_pos hy0]
          have hexp : Real.log y * vp = Real.log y * u - Real.log (p : ℝ) := by
            dsimp [vp]; field_simp [hlogy.ne']
          rw [hexp, Real.exp_sub, Real.exp_log hp_pos]
        simpa only [hy_vp, div_eq_mul_inv, mul_assoc] using ih hvp0 hvp_le
      have hsum_lo : cepLowerCoeff s c m * c * y ^ u ≤
          ∑ p ∈ P, ((Nat.smoothUpToReal (y ^ u / (p : ℝ)) y).card : ℝ) := by
        calc cepLowerCoeff s c m * c * y ^ u = cepLowerCoeff s c m * y ^ u * c := by ring
          _ ≤ cepLowerCoeff s c m * y ^ u * ∑ p ∈ P, (p : ℝ)⁻¹ :=
              mul_le_mul_of_nonneg_left hsum_p
                (mul_nonneg (cepLowerCoeff_pos hs0 hc0 m).le (Real.rpow_nonneg hy0.le u))
          _ = ∑ p ∈ P, cepLowerCoeff s c m * y ^ u * (p : ℝ)⁻¹ := Finset.mul_sum _ _ _
          _ ≤ ∑ p ∈ P, ((Nat.smoothUpToReal (y ^ u / (p : ℝ)) y).card : ℝ) :=
              Finset.sum_le_sum hp_step
      have hsum_hi : (∑ p ∈ P, ((Nat.smoothUpToReal (y ^ u / (p : ℝ)) y).card : ℝ)) ≤
          (B / s) * ((Nat.smoothUpToReal (y ^ u) y).card : ℝ) := by
        calc (∑ p ∈ P, ((Nat.smoothUpToReal (y ^ u / (p : ℝ)) y).card : ℝ))
            ≤ ∑ p ∈ P, (((Nat.smoothUpToReal (y ^ u) y).filter (p ∣ ·)).card : ℝ) := by
              refine Finset.sum_le_sum fun p hp ↦ ?_
              rcases Finset.mem_filter.mp hp with ⟨hpI, hp_pr⟩
              exact_mod_cast card_smoothUpToReal_div_le_filter_dvd hp_pr
                ((Nat.le_floor_iff hy0.le).mp (Finset.mem_Ioc.mp hpI).2)
          _ = ∑ p ∈ P, ∑ n ∈ Nat.smoothUpToReal (y ^ u) y, (if p ∣ n then (1 : ℝ) else 0) :=
              Finset.sum_congr rfl fun _ _ ↦ by
                rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          _ = ∑ n ∈ Nat.smoothUpToReal (y ^ u) y, ((P.filter (· ∣ n)).card : ℝ) := by
              rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ by
                rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          _ ≤ ∑ _n ∈ Nat.smoothUpToReal (y ^ u) y, (B / s) :=
              Finset.sum_le_sum fun _ hn ↦ card_filter_dvd_prime_Ioc_le hs0 hys2 hy1 hu_succ hn
          _ = (B / s) * ((Nat.smoothUpToReal (y ^ u) y).card : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      have hB_eq : B = 1 + ((m : ℝ) + 1) * s := by dsimp [B]; push_cast; ring
      rw [cepLowerCoeff_succ]
      calc cepLowerCoeff s c m * (s * c / (1 + ((m : ℝ) + 1) * s)) * y ^ u
          = (s / B) * (cepLowerCoeff s c m * c * y ^ u) := by rw [hB_eq]; field_simp [hB_pos.ne']
        _ ≤ (s / B) * ((B / s) * ((Nat.smoothUpToReal (y ^ u) y).card : ℝ)) :=
            mul_le_mul_of_nonneg_left (hsum_lo.trans hsum_hi) (_root_.div_nonneg hs0.le hB_pos.le)
        _ = ((Nat.smoothUpToReal (y ^ u) y).card : ℝ) := by field_simp [hs0.ne', hB_pos.ne']

/-- **Uniform Canfield–Erdős–Pomerance lower bound**: for every $\varepsilon > 0$, there exist
$u_0 \ge 2$ and $Y_0 \ge 2$ such that for all real $u \ge u_0$ and $y \ge Y_0$,
$$\frac{y^u}{u^{(1 + \varepsilon) u}} \le |\mathcal{S}(y^u, y)|.$$ -/
theorem exists_card_smoothUpToReal_rpow_ge_cep {ε : ℝ} (hε : 0 < ε) :
    ∃ u₀ ≥ 2, ∃ Y₀ ≥ 2, ∀ {u y : ℝ}, u₀ ≤ u → Y₀ ≤ y →
      y ^ u / u ^ ((1 + ε) * u) ≤ ((Nat.smoothUpToReal (y ^ u) y).card : ℝ) := by
  set ε' : ℝ := min (ε / 2) (1 / 2)
  have hε'_pos : 0 < ε' := lt_min (half_pos hε) (by norm_num)
  have hε'_le_half : ε' ≤ ε / 2 := min_le_left _ _
  set s : ℝ := (1 + ε')⁻¹
  have hs_pos : 0 < s := inv_pos.mpr (by linarith)
  have hs_lt1 : s < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hs_inv : 1 / s = 1 + ε' := by dsimp [s]; rw [one_div, inv_inv]
  set c : ℝ := (1 / 2 : ℝ) * Real.log (1 / s)
  have hc_pos : 0 < c := mul_pos (by norm_num) (Real.log_pos (by rw [hs_inv]; linarith))
  have hsc_le1 : s * c ≤ 1 := by
    have hm := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by positivity : 0 < 1 / s))
      hs_pos.le
    rw [mul_sub, mul_one_div_cancel hs_pos.ne', mul_one] at hm
    dsimp [c]; linarith
  set L₀ : ℝ := max 2 (30 / c)
  set Y₀ : ℝ := max 4 (Real.exp (L₀ / s))
  set A : ℝ := 2 / (s * c)
  have hA_gt1 : 1 < A := (one_lt_div (mul_pos hs_pos hc_pos)).mpr (by linarith)
  set u₀ : ℝ := max 2 (Real.exp ((2 / ε) * (1 + (1 + ε') * Real.log A)))
  refine ⟨u₀, le_max_left _ _, Y₀, by linarith [le_max_left 4 (Real.exp (L₀ / s))],
    fun {u y} hu hy ↦ ?_⟩
  have hu2 : 2 ≤ u := (le_max_left _ _).trans hu
  have hu_pos : 0 < u := by linarith
  have hy4 : 4 ≤ y := (le_max_left _ _).trans hy
  have hy_pos : 0 < y := by linarith
  have hslogy_ge : L₀ ≤ s * Real.log y := by
    have hlog := Real.log_le_log (Real.exp_pos _) ((le_max_right _ _).trans hy)
    rw [Real.log_exp] at hlog
    exact (div_le_iff₀' hs_pos).mp hlog
  have hys2 : 2 ≤ y ^ s := by
    rw [Real.rpow_def_of_pos hy_pos, mul_comm]
    exact (by linarith [Real.add_one_le_exp (2 : ℝ)] : (2 : ℝ) ≤ Real.exp 2).trans
      (Real.exp_le_exp.mpr ((le_max_left 2 _).trans hslogy_ge))
  have hsum_p : c ≤ ∑ p ∈ (Finset.Ioc ⌊y ^ s⌋₊ ⌊y⌋₊).filter Nat.Prime, (p : ℝ)⁻¹ := by
    have hys_le_y : y ^ s ≤ y := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by linarith) hs_lt1.le
    have hm := sum_Ioc_prime_inv_ge_log_div_sub hys2 hys_le_y
    have hlog_ys : Real.log (y ^ s) = s * Real.log y := Real.log_rpow hy_pos s
    have hlogy_pos : 0 < Real.log y := Real.log_pos (by linarith)
    have hdiv_eq : Real.log y / Real.log (y ^ s) = 1 / s := by
      rw [hlog_ys]; field_simp [hs_pos.ne', hlogy_pos.ne']
    have h30_le : 30 / (s * Real.log y) ≤ c := by
      have h30c : 30 / c ≤ s * Real.log y := (le_max_right 2 (30 / c)).trans hslogy_ge
      exact (div_le_iff₀ (by positivity)).mpr
        (((div_le_iff₀ hc_pos).mp h30c).trans_eq (mul_comm _ _))
    rw [hdiv_eq, hlog_ys] at hm
    dsimp [c] at h30_le ⊢
    linarith
  set m : ℕ := ⌈(u - 1) / s⌉₊
  have hu_le_ms : u ≤ 1 + (m : ℝ) * s := by
    linarith [(div_le_iff₀ hs_pos).mp (Nat.le_ceil ((u - 1) / s))]
  have hm_lt_add : (m : ℝ) < (u - 1) / s + 1 :=
    Nat.ceil_lt_add_one (_root_.div_nonneg (by linarith) hs_pos.le)
  have hm_le_u : (m : ℝ) ≤ (1 + ε') * u := by
    have h1 : (u - 1) / s + 1 = (1 + ε') * u - ε' := by rw [div_eq_mul_one_div, hs_inv]; ring
    linarith
  have h1ms_le : 1 + (m : ℝ) * s ≤ 2 * u := by
    have hm' : (m : ℝ) * s < u - 1 + s := by
      simpa [add_mul, hs_pos.ne'] using mul_lt_mul_of_pos_right hm_lt_add hs_pos
    linarith
  have hB_ge : (1 / 2 : ℝ) * (A * u) ^ (-(1 + ε') * u) ≤ cepLowerCoeff s c m := by
    have hAu_gt1 : 1 < A * u := by nlinarith
    have hprod_ge : ((2 * u)⁻¹) ^ m ≤ ∏ j ∈ Finset.range m, (1 + ((j : ℝ) + 1) * s)⁻¹ := by
      have hconst : ((2 * u)⁻¹) ^ m = ∏ _j ∈ Finset.range m, (2 * u)⁻¹ := by
        rw [Finset.prod_const, Finset.card_range]
      rw [hconst]
      refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun j hj ↦ ?_
      have hj_le : (j : ℝ) + 1 ≤ (m : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hj)
      exact inv_anti₀ (by positivity) (by nlinarith [mul_le_mul_of_nonneg_right hj_le hs_pos.le])
    have hstep1 : (1 / 2 : ℝ) * (A * u) ^ (-(m : ℝ)) ≤ cepLowerCoeff s c m := by
      have hpow_eq : (A * u) ^ (-(m : ℝ)) = (s * c) ^ m * ((2 * u)⁻¹) ^ m := by
        rw [Real.rpow_neg (by positivity), Real.rpow_natCast, ← inv_pow, ← mul_pow]
        congr 1; dsimp [A]; field_simp [hs_pos.ne', hc_pos.ne', hu_pos.ne']
      dsimp [cepLowerCoeff]; rw [hpow_eq, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left hprod_ge (by positivity)
    exact (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hAu_gt1.le (by linarith)) (by positivity)).trans hstep1
  have hrpow_le : u ^ (-(1 + ε) * u) ≤ (1 / 2 : ℝ) * (A * u) ^ (-(1 + ε') * u) := by
    have hlogu_ge : (2 / ε) * (1 + (1 + ε') * Real.log A) ≤ Real.log u := by
      simpa using Real.log_le_log (Real.exp_pos _) ((le_max_right _ _).trans hu)
    have hlin : 1 + (1 + ε') * Real.log A ≤ (ε / 2) * Real.log u := by
      have hm := mul_le_mul_of_nonneg_left hlogu_ge (half_pos hε).le
      have hcancel : (ε / 2) * ((2 / ε) * (1 + (1 + ε') * Real.log A)) =
          1 + (1 + ε') * Real.log A := by field_simp [hε.ne']
      linarith
    have hlog2_lt : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
    have hlog_ineq : -(1 + ε) * u * Real.log u ≤
        -Real.log 2 - (1 + ε') * u * (Real.log A + Real.log u) := by
      have hgap : (ε / 2) * Real.log u ≤ (ε - ε') * Real.log u :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.log_pos (by linarith)).le
      nlinarith [mul_le_mul_of_nonneg_left hlin hu_pos.le,
        mul_le_mul_of_nonneg_left hgap hu_pos.le]
    have hlhs : u ^ (-(1 + ε) * u) = Real.exp (-(1 + ε) * u * Real.log u) := by
      rw [Real.rpow_def_of_pos hu_pos]; ring_nf
    have hrhs : (1 / 2 : ℝ) * (A * u) ^ (-(1 + ε') * u) =
        Real.exp (-Real.log 2 - (1 + ε') * u * (Real.log A + Real.log u)) := by
      have hhalf : (1 / 2 : ℝ) = Real.exp (-Real.log 2) := by
        rw [Real.exp_neg, Real.exp_log two_pos, one_div]
      rw [hhalf, Real.rpow_def_of_pos (by positivity), ← Real.exp_add,
        Real.log_mul (by positivity) hu_pos.ne']
      congr 1; ring
    rw [hlhs, hrhs]; exact Real.exp_le_exp.mpr hlog_ineq
  have hmain := cepLowerCoeff_mul_rpow_le_card_smoothUpToReal hs_pos hc_pos hsc_le1
    hy4 hys2 hsum_p m hu_pos.le hu_le_ms
  rw [div_eq_mul_inv, ← Real.rpow_neg hu_pos.le, ← neg_mul, mul_comm]
  exact (mul_le_mul_of_nonneg_right (hrpow_le.trans hB_ge) (Real.rpow_nonneg hy_pos.le u)).trans
    hmain

end LowerBound

/-! ### Uniform Canfield–Erdős–Pomerance Upper Bound -/

section UpperBound

private lemma card_smoothUpToReal_le_self {X : ℝ} (hX : 0 ≤ X) (y : ℝ) :
    ((Nat.smoothUpToReal X y).card : ℝ) ≤ X := by
  have hsub : Nat.smoothUpToReal X y ⊆ Finset.Icc 1 ⌊X⌋₊ := fun _ hd ↦
    (Nat.mem_smoothUpToReal.mp hd).1 |> Finset.mem_Icc.mpr
  calc ((Nat.smoothUpToReal X y).card : ℝ)
      ≤ ((Finset.Icc 1 ⌊X⌋₊).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
    _ = (⌊X⌋₊ : ℝ) := by rw [Nat.card_Icc]; simp
    _ ≤ X := Nat.floor_le hX

private lemma bootstrap_log_rpow_le {α u y : ℝ} (hα : 1 < α) (hu : 8 ≤ u) (hy : 2 ≤ y)
    (hxy : (Real.log (y ^ u)) ^ α ≤ y) :
    3 ≤ y ∧ 1 < Real.log y ∧ α * Real.log u ≤ Real.log y := by
  have hy_pos : 0 < y := by linarith
  have hu_pos : 0 < u := by linarith
  have hlog2 : (0.69 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlogy_ge : Real.log 2 ≤ Real.log y := Real.log_le_log two_pos hy
  have hlog_yu : 3 < Real.log (y ^ u) := by rw [Real.log_rpow hy_pos]; nlinarith
  have hy3 : 3 ≤ y := by
    calc (3 : ℝ) = (3 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 3).symm
      _ ≤ (3 : ℝ) ^ α := Real.rpow_le_rpow_of_exponent_le (by norm_num) hα.le
      _ ≤ (Real.log (y ^ u)) ^ α := Real.rpow_le_rpow (by norm_num) hlog_yu.le (by linarith)
      _ ≤ y := hxy
  have hlogy_gt1 : 1 < Real.log y := by
    simpa using Real.log_lt_log (Real.exp_pos 1)
      ((by linarith [Real.exp_one_lt_d9] : Real.exp 1 < 3).trans_le hy3)
  have hu_le_log : u ≤ Real.log (y ^ u) := by rw [Real.log_rpow hy_pos]; nlinarith
  have hua_le_y : u ^ α ≤ y := (Real.rpow_le_rpow hu_pos.le hu_le_log (by linarith)).trans hxy
  exact ⟨hy3, hlogy_gt1, by
    simpa [Real.log_rpow hu_pos] using Real.log_le_log (Real.rpow_pos_of_pos hu_pos α) hua_le_y⟩

private lemma sum_primesLE_rpow_neg_le_cep {y u L : ℝ} (hy3 : 3 ≤ y) (hu8 : 8 ≤ u)
    (hL_pos : 0 < L) (hL_le : L ≤ Real.log u) (hlogy_hi : Real.log y ≤ 8 * u * Real.log u) :
    ∑ p ∈ Nat.primesLE ⌊y⌋₊, (p : ℝ) ^ (-(1 - L / Real.log y)) ≤ 15 * u := by
  have hy_pos : 0 < y := by linarith
  have hu_pos : 0 < u := by linarith
  have hlogy_gt1 : 1 < Real.log y := by
    simpa using Real.log_lt_log (Real.exp_pos 1)
      ((by linarith [Real.exp_one_lt_d9] : Real.exp 1 < 3).trans_le hy3)
  have hlogy_pos : 0 < Real.log y := zero_lt_one.trans hlogy_gt1
  set σ : ℝ := 1 - L / Real.log y
  have hsmall_le : ∑ p ∈ (Nat.primesLE ⌊y⌋₊).filter (fun p : ℕ ↦ (p : ℝ) ≤ y ^ (1 / L)),
      (p : ℝ) ^ (-σ) ≤ 3 * Real.log (Real.log y) + 18 := by
    calc ∑ p ∈ (Nat.primesLE ⌊y⌋₊).filter (fun p : ℕ ↦ (p : ℝ) ≤ y ^ (1 / L)), (p : ℝ) ^ (-σ)
        ≤ ∑ p ∈ (Nat.primesLE ⌊y⌋₊).filter (fun p : ℕ ↦ (p : ℝ) ≤ y ^ (1 / L)),
            3 * (p : ℝ)⁻¹ := by
          refine Finset.sum_le_sum fun p hp ↦ ?_
          rcases Finset.mem_filter.mp hp with ⟨hp_mem, hp_le⟩
          have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Nat.prime_of_mem_primesLE hp_mem).pos
          have hlogp_le : Real.log (p : ℝ) ≤ Real.log y / L :=
            (Real.log_le_log hp_pos hp_le).trans_eq
              (by rw [Real.log_rpow hy_pos, one_div_mul_eq_div])
          have hexp_p : (p : ℝ) ^ (1 - σ) ≤ 3 := by
            rw [Real.rpow_def_of_pos hp_pos, show 1 - σ = L / Real.log y by dsimp [σ]; ring]
            have hm := mul_le_mul_of_nonneg_right hlogp_le
              (_root_.div_nonneg hL_pos.le hlogy_pos.le)
            rw [div_mul_div_cancel₀ hL_pos.ne', div_self hlogy_pos.ne'] at hm
            exact (Real.exp_le_exp.mpr hm).trans (by linarith [Real.exp_one_lt_d9])
          have hsplit_p : (p : ℝ) ^ (-σ) = (p : ℝ) ^ (1 - σ) * (p : ℝ)⁻¹ := by
            rw [← Real.rpow_neg_one (p : ℝ), ← Real.rpow_add hp_pos]; congr 1; ring
          rw [hsplit_p]; exact mul_le_mul_of_nonneg_right hexp_p (by positivity)
      _ ≤ ∑ p ∈ Nat.primesLE ⌊y⌋₊, 3 * (p : ℝ)⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ by positivity
      _ = 3 * ∑ p ∈ Nat.primesLE ⌊y⌋₊, (p : ℝ)⁻¹ := (Finset.mul_sum _ _ _).symm
      _ ≤ 3 * (Real.log (Real.log y) + 6) :=
          mul_le_mul_of_nonneg_left (Nat.sum_primesLE_floor_inv_le (by linarith)) (by norm_num)
      _ = 3 * Real.log (Real.log y) + 18 := by ring
  have hlarge_le : ∑ p ∈ (Nat.primesLE ⌊y⌋₊).filter (fun p : ℕ ↦ ¬ (p : ℝ) ≤ y ^ (1 / L)),
      (p : ℝ) ^ (-σ) ≤ 3 * u := by
    calc ∑ p ∈ (Nat.primesLE ⌊y⌋₊).filter (fun p : ℕ ↦ ¬ (p : ℝ) ≤ y ^ (1 / L)), (p : ℝ) ^ (-σ)
        ≤ ∑ p ∈ (Nat.primesLE ⌊y⌋₊).filter (fun p : ℕ ↦ ¬ (p : ℝ) ≤ y ^ (1 / L)),
            (Real.exp L / Real.log y) * (Real.log (p : ℝ) / (p : ℝ)) := by
          refine Finset.sum_le_sum fun p hp ↦ ?_
          rcases Finset.mem_filter.mp hp with ⟨hp_mem, hp_gt⟩
          push Not at hp_gt
          have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Nat.prime_of_mem_primesLE hp_mem).pos
          have hp_le_y : (p : ℝ) ≤ y :=
            (Nat.le_floor_iff hy_pos.le).mp (Nat.le_of_mem_primesLE hp_mem)
          have hlogp_gt : Real.log y / L < Real.log (p : ℝ) := by
            have h := Real.log_lt_log (Real.rpow_pos_of_pos hy_pos _) hp_gt
            rwa [Real.log_rpow hy_pos, one_div_mul_eq_div] at h
          have hlogp_le : Real.log (p : ℝ) ≤ Real.log y := Real.log_le_log hp_pos hp_le_y
          have hlogp_pos : 0 < Real.log (p : ℝ) :=
            Real.log_pos (by exact_mod_cast (Nat.prime_of_mem_primesLE hp_mem).one_lt)
          set w : ℝ := (L / Real.log y) * Real.log (p : ℝ)
          have hw_gt1 : 1 < w := by
            have h1 : (L / Real.log y) * (Real.log y / L) = 1 := by
              field_simp [hL_pos.ne', hlogy_pos.ne']
            exact h1 ▸ mul_lt_mul_of_pos_left hlogp_gt (_root_.div_pos hL_pos hlogy_pos)
          have hw_pos : 0 < w := zero_lt_one.trans hw_gt1
          have hw_le_L : w ≤ L := by
            have hm := mul_le_mul_of_nonneg_left hlogp_le (_root_.div_nonneg hL_pos.le hlogy_pos.le)
            rwa [div_mul_cancel₀ _ hlogy_pos.ne'] at hm
          have hexp_ratio : Real.exp w / w ≤ Real.exp L / L := by
            rw [div_le_div_iff₀ hw_pos hL_pos]
            have h1 : 1 + (L - w) ≤ Real.exp (L - w) := by linarith [Real.add_one_le_exp (L - w)]
            have h3 : Real.exp w * L ≤ Real.exp w * (w * Real.exp (L - w)) :=
              mul_le_mul_of_nonneg_left
                ((by nlinarith : L ≤ w * (1 + (L - w))).trans
                  (mul_le_mul_of_nonneg_left h1 hw_pos.le)) (Real.exp_pos w).le
            have hexp_add : Real.exp w * (w * Real.exp (L - w)) = Real.exp L * w := by
              rw [mul_left_comm (Real.exp w), ← Real.exp_add, add_sub_cancel, mul_comm]
            linarith
          have hp_eq : (p : ℝ) ^ (-σ) =
              (Real.exp w / w) * ((L / Real.log y) * (Real.log (p : ℝ) / (p : ℝ))) := by
            have hrpow : (p : ℝ) ^ (1 - σ) = Real.exp w := by
              rw [Real.rpow_def_of_pos hp_pos, show 1 - σ = L / Real.log y by dsimp [σ]; ring,
                mul_comm]
            have hsplit : (p : ℝ) ^ (-σ) = (p : ℝ) ^ (1 - σ) / (p : ℝ) := by
              rw [div_eq_mul_inv, ← Real.rpow_neg_one (p : ℝ), ← Real.rpow_add hp_pos]
              congr 1; ring
            rw [hsplit, hrpow]; dsimp [w]
            field_simp [hw_pos.ne', hL_pos.ne', hlogy_pos.ne', hlogp_pos.ne', hp_pos.ne']
          rw [hp_eq]
          refine (mul_le_mul_of_nonneg_right hexp_ratio (by positivity)).trans_eq ?_
          field_simp [hL_pos.ne', hlogy_pos.ne', hp_pos.ne']
      _ ≤ ∑ p ∈ Nat.primesLE ⌊y⌋₊,
            (Real.exp L / Real.log y) * (Real.log (p : ℝ) / (p : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ by positivity
      _ = (Real.exp L / Real.log y) * ∑ p ∈ Nat.primesLE ⌊y⌋₊, Real.log (p : ℝ) / (p : ℝ) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (Real.exp L / Real.log y) * (3 * Real.log y) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hfy1 : 1 ≤ ⌊y⌋₊ := (Nat.one_le_floor_iff y).mpr (by linarith)
          linarith [Nat.sum_primesLE_log_div_le hfy1,
            Real.log_le_log (by positivity : (0 : ℝ) < ⌊y⌋₊) (Nat.floor_le hy_pos.le)]
      _ = 3 * Real.exp L := by field_simp [hlogy_pos.ne']
      _ ≤ 3 * u := by
          have hexpL_le : Real.exp L ≤ u :=
            (Real.exp_le_exp.mpr hL_le).trans_eq (Real.exp_log hu_pos)
          linarith
  have hlog_logy_le : Real.log (Real.log y) ≤ 3 * u := by
    have hlogu_le_u : Real.log u ≤ u := by linarith [Real.log_le_sub_one_of_pos hu_pos]
    have hlogy_u3 : Real.log y ≤ u ^ (3 : ℕ) := by
      have h8u2 : 8 * u * Real.log u ≤ 8 * u * u := by nlinarith
      have hu3 : 8 * u * u ≤ u ^ (3 : ℕ) := by
        rw [show u ^ (3 : ℕ) = u * (u * u) by ring]
        nlinarith [mul_nonneg hu_pos.le hu_pos.le]
      exact hlogy_hi.trans (h8u2.trans hu3)
    have hll := Real.log_le_log hlogy_pos hlogy_u3
    rw [Real.log_pow] at hll; push_cast at hll; linarith
  have hsplit := (Finset.sum_filter_add_sum_filter_not (Nat.primesLE ⌊y⌋₊)
    (fun p : ℕ ↦ (p : ℝ) ≤ y ^ (1 / L)) (fun p : ℕ ↦ (p : ℝ) ^ (-σ))).symm
  linarith

private lemma card_smoothUpToReal_le_of_log_le {α ε' u y : ℝ} (hα : 1 < α)
    (hε'0 : 0 < ε') (hε'1 : ε' ≤ 1 / 2)
    (hu : max 8 (Real.exp (30 * (1 - (2 : ℝ) ^ (-(1 - 1 / α)))⁻¹ / ε')) ≤ u)
    (hy : 2 ≤ y) (hxy : (Real.log (y ^ u)) ^ α ≤ y)
    (hlogy_hi : Real.log y ≤ 8 * u * Real.log u) :
    ((Nat.smoothUpToReal (y ^ u) y).card : ℝ) ≤ y ^ u / u ^ ((1 - ε') * u) := by
  have hu8 : 8 ≤ u := (le_max_left _ _).trans hu
  have hu_pos : 0 < u := by linarith
  have hα_pos : 0 < α := zero_lt_one.trans hα
  obtain ⟨hy3, hlogy_gt1, hlogy_lo⟩ := bootstrap_log_rpow_le hα hu8 hy hxy
  have hy_pos : 0 < y := by linarith
  have hlogy_pos : 0 < Real.log y := zero_lt_one.trans hlogy_gt1
  have hlogu_pos : 0 < Real.log u := Real.log_pos (by linarith)
  set η : ℝ := min (ε' / 2) ((α - 1) / (2 * α))
  have hη_pos : 0 < η :=
    lt_min (half_pos hε'0) (_root_.div_pos (sub_pos.mpr hα) (mul_pos two_pos hα_pos))
  have hη_le_half : η ≤ ε' / 2 := min_le_left _ _
  have hη_lt1 : η < 1 := (hη_le_half.trans (by linarith : ε' / 2 ≤ 1 / 4)).trans_lt (by norm_num)
  set σ₀ : ℝ := 1 - 1 / α
  have hσ₀_pos : 0 < σ₀ := sub_pos.mpr ((div_lt_one hα_pos).mpr hα)
  set K : ℝ := (1 - (2 : ℝ) ^ (-σ₀))⁻¹
  have h2_lt1 : (2 : ℝ) ^ (-σ₀) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have hK_pos : 0 < K := inv_pos.mpr (sub_pos.mpr h2_lt1)
  set L : ℝ := (1 - η) * Real.log u
  have hL_pos : 0 < L := mul_pos (by linarith) hlogu_pos
  set σ : ℝ := 1 - L / Real.log y
  have hσ_ge : σ₀ ≤ σ := by
    have hdiv_le : L / Real.log y ≤ 1 / α := by
      rw [div_le_div_iff₀ hlogy_pos hα_pos]
      have h1 : (1 - η) * (α * Real.log u) ≤ α * Real.log u :=
        mul_le_of_le_one_left (mul_nonneg hα_pos.le hlogu_pos.le) (by linarith)
      dsimp [L]; linarith
    dsimp [σ, σ₀]; linarith
  have hσ_pos : 0 < σ := hσ₀_pos.trans_le hσ_ge
  have hprod_le : ∏ p ∈ Nat.primesLE ⌊y⌋₊, (1 - (p : ℝ) ^ (-σ))⁻¹ ≤
      Real.exp (K * ∑ p ∈ Nat.primesLE ⌊y⌋₊, (p : ℝ) ^ (-σ)) := by
    rw [Finset.mul_sum, Real.exp_sum]
    refine Finset.prod_le_prod₀ (fun p hp ↦ ?_) (fun p hp ↦ ?_)
    · have hp1 : (1 : ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_lt
      exact inv_nonneg.mpr (sub_nonneg.mpr
        (Real.rpow_lt_one_of_one_lt_of_neg hp1 (by linarith)).le)
    · have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).two_le
      set x := (p : ℝ) ^ (-σ)
      have hx_le : x ≤ (2 : ℝ) ^ (-σ₀) :=
        (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)).trans
          (Real.rpow_le_rpow_of_nonpos two_pos hp2 (by linarith))
      have h1x_pos : 0 < 1 - x := by linarith
      have halg : (1 - x)⁻¹ ≤ 1 + K * x := by
        have hdiv_le : x / (1 - x) ≤ K * x := by
          rw [div_eq_inv_mul]
          exact mul_le_mul_of_nonneg_right (inv_anti₀ (sub_pos.mpr h2_lt1) (by linarith))
            (by positivity)
        have hid : (1 - x)⁻¹ = 1 + x / (1 - x) := by field_simp [h1x_pos.ne']; ring
        linarith
      exact halg.trans (by linarith [Real.add_one_le_exp (K * x)])
  have hsum_all : ∑ p ∈ Nat.primesLE ⌊y⌋₊, (p : ℝ) ^ (-σ) ≤ 15 * u :=
    sum_primesLE_rpow_neg_le_cep hy3 hu8 hL_pos (by dsimp [L]; nlinarith) hlogy_hi
  have h15Ku : 15 * K * u ≤ (ε' - η) * u * Real.log u := by
    have hlogu_ge : 30 * K / ε' ≤ Real.log u := by
      simpa using Real.log_le_log (Real.exp_pos _) ((le_max_right _ _).trans hu)
    have h15K_le : 15 * K ≤ (ε' / 2) * Real.log u := by
      have hm := mul_le_mul_of_nonneg_left hlogu_ge (half_pos hε'0).le
      have hc : (ε' / 2) * (30 * K / ε') = 15 * K := by field_simp [hε'0.ne']; ring
      linarith
    have hgap : (ε' / 2) * Real.log u ≤ (ε' - η) * Real.log u :=
      mul_le_mul_of_nonneg_right (by linarith) hlogu_pos.le
    nlinarith [h15K_le.trans hgap]
  have hyu_σ : (y ^ u) ^ σ = y ^ u * Real.exp (-(1 - η) * u * Real.log u) := by
    rw [← Real.rpow_mul hy_pos.le, show u * σ = u + u * (σ - 1) by ring, Real.rpow_add hy_pos]
    congr 1; rw [Real.rpow_def_of_pos hy_pos]
    congr 1; dsimp [σ, L]; field_simp [hlogy_pos.ne']; ring
  calc ((Nat.smoothUpToReal (y ^ u) y).card : ℝ)
      ≤ (y ^ u) ^ σ * ∏ p ∈ Nat.primesLE ⌊y⌋₊, (1 - (p : ℝ) ^ (-σ))⁻¹ :=
        Nat.card_smoothUpToReal_le (Real.rpow_nonneg hy_pos.le u) hy_pos.le hσ_pos
    _ ≤ (y ^ u) ^ σ * Real.exp (K * (15 * u)) :=
        mul_le_mul_of_nonneg_left
          (hprod_le.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsum_all hK_pos.le)))
          (by positivity)
    _ = y ^ u * Real.exp (-(1 - η) * u * Real.log u + 15 * K * u) := by
        rw [hyu_σ, mul_assoc, ← Real.exp_add]; congr 2; ring
    _ ≤ y ^ u * Real.exp (-(1 - ε') * u * Real.log u) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith))
          (Real.rpow_nonneg hy_pos.le u)
    _ = y ^ u / u ^ ((1 - ε') * u) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg hu_pos.le, Real.rpow_def_of_pos hu_pos]
        congr 2; ring

private noncomputable def cepDecay (η U₁ v : ℝ) : ℝ :=
  if v ≤ U₁ then 1 else Real.exp (-(1 - η) * (v * Real.log v - U₁ * Real.log U₁))

private lemma cepDecay_pos (η U₁ v : ℝ) : 0 < cepDecay η U₁ v := by
  dsimp [cepDecay]; split_ifs <;> [exact zero_lt_one; exact Real.exp_pos _]

private lemma mul_log_mono {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    a * Real.log a ≤ b * Real.log b := by
  have ha0 : 0 < a := zero_lt_one.trans_le ha
  calc a * Real.log a ≤ b * Real.log a := mul_le_mul_of_nonneg_right hab (Real.log_nonneg ha)
    _ ≤ b * Real.log b := mul_le_mul_of_nonneg_left (Real.log_le_log ha0 hab) (ha0.le.trans hab)

private lemma cepDecay_antitone {η U₁ : ℝ} (hη : η < 1) (hU₁ : 1 ≤ U₁) :
    Antitone (cepDecay η U₁) := by
  intro a b hab
  dsimp [cepDecay]
  split_ifs with hbU haU haU
  · exact le_rfl
  · exact False.elim (haU (hab.trans hbU))
  · push Not at hbU
    exact Real.exp_le_one_iff.mpr (by nlinarith [mul_log_mono hU₁ hbU.le])
  · push Not at hbU haU
    exact Real.exp_le_exp.mpr (by nlinarith [mul_log_mono (hU₁.trans haU.le) hab])

private lemma exp_neg_mul_log_le_cepDecay {η U₁ v : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hU₁ : 1 ≤ U₁) (hv : 1 ≤ v) :
    Real.exp (-v * Real.log v) ≤ cepDecay η U₁ v := by
  dsimp [cepDecay]
  split_ifs with hvU
  · exact Real.exp_le_one_iff.mpr (by nlinarith [Real.log_nonneg hv])
  · apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ U₁) (Real.log_nonneg hU₁),
      mul_nonneg (by linarith : (0 : ℝ) ≤ v) (Real.log_nonneg hv)]

private lemma cepDecay_sub_one_le {η U₁ u : ℝ} (hη0 : 0 ≤ η) (hη1 : η < 1)
    (hU₁ : 8 ≤ U₁) (hu : U₁ < u) :
    cepDecay η U₁ (u - 1) ≤ 3 * u ^ (1 - η) * cepDecay η U₁ u := by
  have hu8 : 8 < u := hU₁.trans_lt hu
  have hu_pos : 0 < u := by linarith
  have hu1_pos : 0 < u - 1 := by linarith
  have hdiff_le : u * Real.log u - (u - 1) * Real.log (u - 1) ≤ Real.log u + 1 := by
    have hsplit : u * Real.log u - (u - 1) * Real.log (u - 1) =
        Real.log u + (u - 1) * Real.log (u / (u - 1)) := by
      rw [Real.log_div hu_pos.ne' hu1_pos.ne']; ring
    have hlog_div : Real.log (u / (u - 1)) ≤ 1 / (u - 1) := by
      have h := Real.log_le_sub_one_of_pos (_root_.div_pos hu_pos hu1_pos)
      have hsub : u / (u - 1) - 1 = 1 / (u - 1) := by field_simp [hu1_pos.ne']; ring
      linarith
    have hm := mul_le_mul_of_nonneg_left hlog_div hu1_pos.le
    rw [mul_one_div_cancel hu1_pos.ne'] at hm
    linarith
  have hfu : cepDecay η U₁ u = Real.exp (-(1 - η) * (u * Real.log u - U₁ * Real.log U₁)) := by
    dsimp [cepDecay]; exact ite_eq_right (not_le.mpr hu)
  have hratio : cepDecay η U₁ (u - 1) ≤
      Real.exp ((1 - η) * (Real.log u + 1)) * cepDecay η U₁ u := by
    rw [hfu, ← Real.exp_add]; dsimp [cepDecay]
    split_ifs with hu1_le
    · have hm := mul_log_mono (by linarith) hu1_le
      simpa using Real.one_le_exp (show 0 ≤ (1 - η) * (Real.log u + 1) +
        -(1 - η) * (u * Real.log u - U₁ * Real.log U₁) by nlinarith)
    · exact Real.exp_le_exp.mpr (by nlinarith)
  have hexp_bound : Real.exp ((1 - η) * (Real.log u + 1)) ≤ 3 * u ^ (1 - η) := by
    calc Real.exp ((1 - η) * (Real.log u + 1))
        ≤ Real.exp (1 + (1 - η) * Real.log u) :=
          Real.exp_le_exp.mpr (by nlinarith [Real.log_pos (by linarith : 1 < u)])
      _ = Real.exp 1 * u ^ (1 - η) := by
          rw [Real.exp_add, Real.rpow_def_of_pos hu_pos, mul_comm (Real.log u)]
      _ ≤ 3 * u ^ (1 - η) :=
          mul_le_mul_of_nonneg_right (by linarith [Real.exp_one_lt_d9]) (by positivity)
  exact hratio.trans (mul_le_mul_of_nonneg_right hexp_bound (cepDecay_pos η U₁ u).le)

private lemma log_nat_eq_sum_primesLE_smooth {X y : ℝ} (hy : 0 ≤ y) {n : ℕ}
    (hn : n ∈ Nat.smoothUpToReal X y) :
    Real.log (n : ℝ) =
      ∑ p ∈ Nat.primesLE ⌊y⌋₊, ∑ j ∈ Finset.Icc 1 (p.log ⌊X⌋₊),
        if p ^ j ∣ n then Real.log (p : ℝ) else 0 := by
  rcases Nat.mem_smoothUpToReal.mp hn with ⟨⟨hn1, hnX⟩, hnp⟩
  have hn0 : n ≠ 0 := by omega
  have hfac_eq : (n : ℝ) = ∏ p ∈ n.primeFactors, (p : ℝ) ^ (n.factorization p) := by
    have hnat : (∏ p ∈ n.primeFactors, p ^ (n.factorization p)) = n := by
      simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hn0
    exact_mod_cast hnat.symm
  have hlog_pf : Real.log (n : ℝ) =
      ∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * Real.log (p : ℝ) := by
    rw [hfac_eq, Real.log_prod]
    · exact Finset.sum_congr rfl fun p _ ↦ Real.log_pow (p : ℝ) (n.factorization p)
    · exact fun p hp ↦
        pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero)
  have hpf_sub : n.primeFactors ⊆ Nat.primesLE ⌊y⌋₊ := fun p hp ↦
    Nat.mem_primesLE.mpr ⟨(Nat.le_floor_iff hy).mpr (hnp p hp), Nat.prime_of_mem_primeFactors hp⟩
  have hlog_py : Real.log (n : ℝ) =
      ∑ p ∈ Nat.primesLE ⌊y⌋₊, (n.factorization p : ℝ) * Real.log (p : ℝ) := by
    rw [hlog_pf]
    refine Finset.sum_subset hpf_sub fun p _ hp_not ↦ ?_
    have hz : n.factorization p = 0 :=
      Finsupp.notMem_support_iff.mp (by simpa [Nat.support_factorization] using hp_not)
    simp [hz]
  rw [hlog_py]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hp_pr : p.Prime := Nat.prime_of_mem_primesLE hp
  set k := n.factorization p
  have hk_le : k ≤ p.log ⌊X⌋₊ :=
    Nat.le_log_of_pow_le hp_pr.one_lt ((Nat.le_of_dvd hn1 (Nat.ordProj_dvd n p)).trans hnX)
  have hflt : (Finset.Icc 1 (p.log ⌊X⌋₊)).filter (fun j ↦ p ^ j ∣ n) = Finset.Icc 1 k := by
    ext j; simp only [Finset.mem_filter, Finset.mem_Icc, hp_pr.pow_dvd_iff_le_factorization hn0]
    omega
  rw [← Finset.sum_filter, hflt, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]

private lemma card_filter_dvd_smoothUpToReal_le {X y : ℝ} {d : ℕ} (hd : 1 ≤ d) :
    ((Nat.smoothUpToReal X y).filter (d ∣ ·)).card ≤
      (Nat.smoothUpToReal (X / (d : ℝ)) y).card := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hsub : (Nat.smoothUpToReal X y).filter (d ∣ ·) ⊆
      (Nat.smoothUpToReal (X / (d : ℝ)) y).image (d * ·) := fun n hn ↦ by
    rcases Finset.mem_filter.mp hn with ⟨hnS, m, rfl⟩
    rcases Nat.mem_smoothUpToReal_iff_prime_dvd.mp hnS with ⟨hn1, hnX, hnp⟩
    have hm1 : 1 ≤ m := Nat.pos_of_ne_zero fun hm0 ↦ by subst hm0; simp at hn1
    exact Finset.mem_image.mpr ⟨m, Nat.mem_smoothUpToReal_iff_prime_dvd.mpr
      ⟨hm1, by rw [le_div_iff₀' hd_pos, ← Nat.cast_mul]; exact hnX,
        fun q hq hqm ↦ hnp q hq (dvd_mul_of_dvd_right hqm d)⟩, rfl⟩
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

private lemma sum_Icc_two_rpow_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (J : ℕ) :
    ∑ j ∈ Finset.Icc 2 J, r ^ j ≤ r ^ 2 / (1 - r) := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  rcases lt_or_ge J 2 with hJ | hJ
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; positivity
  · have htel : ∀ k ≥ 2, (1 - r) * ∑ j ∈ Finset.Icc 2 k, r ^ j = r ^ 2 - r ^ (k + 1) := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => rw [Finset.Icc_self, Finset.sum_singleton]; ring
      | succ m hm ihm => rw [Finset.sum_Icc_succ_top (by omega), mul_add, ihm]; ring
    rw [le_div_iff₀ h1r, mul_comm, htel J hJ]
    linarith [pow_nonneg hr0 (J + 1)]

private lemma sum_primesLE_higher_powers_log_div_le (M J : ℕ) :
    ∑ p ∈ Nat.primesLE M, ∑ j ∈ Finset.Icc 2 J, Real.log (p : ℝ) / (p : ℝ) ^ j ≤ 4 := by
  have hsub : Nat.primesLE M ⊆ Finset.Icc 2 M := fun p hp ↦
    Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primesLE hp).two_le, Nat.le_of_mem_primesLE hp⟩
  calc ∑ p ∈ Nat.primesLE M, ∑ j ∈ Finset.Icc 2 J, Real.log (p : ℝ) / (p : ℝ) ^ j
      ≤ ∑ p ∈ Nat.primesLE M, 2 / ((p : ℝ) * Real.sqrt p) := by
        refine Finset.sum_le_sum fun p hp ↦ ?_
        have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).two_le
        have hp_pos : (0 : ℝ) < p := by linarith
        have hgeom : ∑ j ∈ Finset.Icc 2 J, ((p : ℝ)⁻¹) ^ j ≤ 2 / (p : ℝ) ^ 2 := by
          have hr1 : (p : ℝ)⁻¹ ≤ 1 / 2 :=
            (inv_anti₀ two_pos hp2).trans_eq (one_div (2 : ℝ)).symm
          calc ∑ j ∈ Finset.Icc 2 J, ((p : ℝ)⁻¹) ^ j
              ≤ ((p : ℝ)⁻¹) ^ 2 / (1 - (p : ℝ)⁻¹) :=
                sum_Icc_two_rpow_le (by positivity) (by linarith) J
            _ ≤ ((p : ℝ)⁻¹) ^ 2 / (1 / 2) :=
                div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
            _ = 2 / (p : ℝ) ^ 2 := by rw [inv_pow]; ring
        have hlog_sqrt : Real.log (p : ℝ) ≤ Real.sqrt p := by
          have hsq : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp_pos
          have h1 := Real.log_le_sub_one_of_pos (half_pos hsq)
          rw [Real.log_div hsq.ne' two_ne_zero, Real.log_sqrt hp_pos.le] at h1
          linarith [Real.log_two_lt_d9]
        have hrew : (∑ j ∈ Finset.Icc 2 J, Real.log (p : ℝ) / (p : ℝ) ^ j) =
            Real.log (p : ℝ) * ∑ j ∈ Finset.Icc 2 J, ((p : ℝ)⁻¹) ^ j := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [inv_pow, div_eq_mul_inv]
        rw [hrew]
        calc Real.log (p : ℝ) * ∑ j ∈ Finset.Icc 2 J, ((p : ℝ)⁻¹) ^ j
            ≤ Real.sqrt p * (2 / (p : ℝ) ^ 2) :=
              mul_le_mul hlog_sqrt hgeom (Finset.sum_nonneg fun _ _ ↦ by positivity)
                (Real.sqrt_nonneg _)
          _ = 2 / ((p : ℝ) * Real.sqrt p) := by
              have hsq : Real.sqrt p * Real.sqrt p = (p : ℝ) := Real.mul_self_sqrt hp_pos.le
              have hsq_ne : Real.sqrt p ≠ 0 := (Real.sqrt_pos.mpr hp_pos).ne'
              field_simp [hp_pos.ne', hsq_ne]; nlinarith
    _ ≤ ∑ m ∈ Finset.Icc 2 M, 2 / ((m : ℝ) * Real.sqrt m) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
    _ = 2 * ∑ m ∈ Finset.Icc 2 M, 1 / ((m : ℝ) * Real.sqrt m) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ 4 := by linarith [Real.sum_Icc_two_inv_mul_sqrt_le M]

private lemma sum_primesLE_le_floor_log_div_le {y : ℝ} (hy3 : 3 ≤ y) (hlogy6 : 6 ≤ Real.log y)
    (N : ℕ) :
    ∑ p ∈ Nat.primesLE ⌊y⌋₊,
        ∑ j ∈ (Finset.Icc 1 (p.log N)).filter (fun j ↦ p ^ j ≤ ⌊y⌋₊),
          Real.log (p : ℝ) / (p : ℝ) ^ j ≤
      2 * Real.log y := by
  set Jmax : ℕ := Nat.log 2 N
  have hsplit_j : ∀ p ∈ Nat.primesLE ⌊y⌋₊,
      ∑ j ∈ (Finset.Icc 1 (p.log N)).filter (fun j ↦ p ^ j ≤ ⌊y⌋₊),
        Real.log (p : ℝ) / (p : ℝ) ^ j ≤
      Real.log (p : ℝ) / (p : ℝ) + ∑ j ∈ Finset.Icc 2 Jmax, Real.log (p : ℝ) / (p : ℝ) ^ j := by
    intro p hp
    have hsub_ins : (Finset.Icc 1 (p.log N)).filter (fun j ↦ p ^ j ≤ ⌊y⌋₊) ⊆
        insert 1 (Finset.Icc 2 Jmax) := fun j hj ↦ by
      rcases Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1 with ⟨hj1, hj_hi⟩
      have hj_J := hj_hi.trans (Nat.log_anti_left one_lt_two (Nat.prime_of_mem_primesLE hp).two_le)
      rw [Finset.mem_insert, Finset.mem_Icc]; omega
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub_ins fun _ _ _ ↦
      div_nonneg (Real.log_natCast_nonneg p) (by positivity)).trans_eq ?_
    rw [Finset.sum_insert (by simp), pow_one]
  have hfy1 : 1 ≤ ⌊y⌋₊ := (Nat.one_le_floor_iff y).mpr (by linarith)
  have hlog_fy : Real.log (⌊y⌋₊ : ℝ) ≤ Real.log y :=
    Real.log_le_log (by positivity) (Nat.floor_le (by linarith))
  calc ∑ p ∈ Nat.primesLE ⌊y⌋₊,
          ∑ j ∈ (Finset.Icc 1 (p.log N)).filter (fun j ↦ p ^ j ≤ ⌊y⌋₊),
            Real.log (p : ℝ) / (p : ℝ) ^ j
      ≤ (∑ p ∈ Nat.primesLE ⌊y⌋₊, Real.log (p : ℝ) / (p : ℝ)) +
          ∑ p ∈ Nat.primesLE ⌊y⌋₊, ∑ j ∈ Finset.Icc 2 Jmax, Real.log (p : ℝ) / (p : ℝ) ^ j :=
        (Finset.sum_le_sum hsplit_j).trans_eq Finset.sum_add_distrib
    _ ≤ (Real.log (⌊y⌋₊ : ℝ) + 2) + 4 :=
        _root_.add_le_add (Nat.sum_primesLE_log_div_le hfy1)
          (sum_primesLE_higher_powers_log_div_le ⌊y⌋₊ Jmax)
    _ ≤ 2 * Real.log y := by linarith

private lemma sum_primesLE_gt_floor_log_div_le {y : ℝ} (hy : 2 ≤ y) (J : ℕ) :
    ∑ p ∈ Nat.primesLE ⌊y⌋₊,
        ∑ j ∈ (Finset.Icc 1 J).filter (fun j ↦ ¬ p ^ j ≤ ⌊y⌋₊),
          Real.log (p : ℝ) / (p : ℝ) ^ j ≤
      6 * y ^ (-(1 / 4 : ℝ)) * Real.log y := by
  have hy_pos : 0 < y := by linarith
  have hlogy_nn : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
  have h2_34 : (2 : ℝ) ^ (-(3 / 4 : ℝ)) ≤ 2 / 3 := by
    have h4 : (3 / 2 : ℝ) ^ (4 : ℕ) ≤ ((2 : ℝ) ^ (3 / 4 : ℝ)) ^ (4 : ℕ) := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (3 / 4 : ℝ)) 4, ← Real.rpow_mul two_pos.le]; norm_num
    rw [Real.rpow_neg two_pos.le]
    simpa [one_div] using inv_anti₀ (by norm_num : (0 : ℝ) < 3 / 2)
      (le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (by positivity) h4)
  have hsub_p : Nat.primesLE ⌊y⌋₊ ⊆ Finset.Icc 2 ⌊y⌋₊ := fun p hp ↦
    Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primesLE hp).two_le, Nat.le_of_mem_primesLE hp⟩
  calc ∑ p ∈ Nat.primesLE ⌊y⌋₊,
          ∑ j ∈ (Finset.Icc 1 J).filter (fun j ↦ ¬ p ^ j ≤ ⌊y⌋₊),
            Real.log (p : ℝ) / (p : ℝ) ^ j
      ≤ ∑ p ∈ Nat.primesLE ⌊y⌋₊,
          y ^ (-(1 / 4 : ℝ)) * Real.log y * (3 / ((p : ℝ) * Real.sqrt p)) := by
        refine Finset.sum_le_sum fun p hp ↦ ?_
        have hp_le_fy : p ≤ ⌊y⌋₊ := Nat.le_of_mem_primesLE hp
        have hp_le_y : (p : ℝ) ≤ y := (Nat.le_floor_iff hy_pos.le).mp hp_le_fy
        have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).two_le
        have hp_pos : (0 : ℝ) < p := by linarith
        have hlogp_le : Real.log (p : ℝ) ≤ Real.log y := Real.log_le_log hp_pos hp_le_y
        set r : ℝ := (p : ℝ) ^ (-(3 / 4 : ℝ))
        have hr_le : r ≤ 2 / 3 :=
          (Real.rpow_le_rpow_of_nonpos two_pos hp2 (by norm_num)).trans h2_34
        have hterm : ∀ j ∈ (Finset.Icc 1 J).filter (fun j ↦ ¬ p ^ j ≤ ⌊y⌋₊),
            Real.log (p : ℝ) / (p : ℝ) ^ j ≤ y ^ (-(1 / 4 : ℝ)) * Real.log y * r ^ j := by
          intro j hj
          have hj_gt := (Finset.mem_filter.mp hj).2; push Not at hj_gt
          have hy_lt_pj : y < (p : ℝ) ^ j := by
            have h1 : (⌊y⌋₊ : ℝ) + 1 ≤ ((p ^ j : ℕ) : ℝ) := by
              exact_mod_cast Nat.succ_le_of_lt hj_gt
            simpa [Nat.cast_pow] using (Nat.lt_floor_add_one y).trans_le h1
          have hy_rpow : (p : ℝ) ^ (-(1 / 4 : ℝ) * (j : ℝ)) ≤ y ^ (-(1 / 4 : ℝ)) := by
            have h1 := Real.rpow_le_rpow_of_nonpos hy_pos hy_lt_pj.le
              (by norm_num : -(1 / 4 : ℝ) ≤ 0)
            rwa [← Real.rpow_natCast (p : ℝ) j, ← Real.rpow_mul hp_pos.le, mul_comm] at h1
          have hpj_inv : ((p : ℝ) ^ j)⁻¹ = (p : ℝ) ^ (-(1 / 4 : ℝ) * (j : ℝ)) * r ^ j := by
            dsimp [r]
            rw [← Real.rpow_natCast ((p : ℝ) ^ (-(3 / 4 : ℝ))) j, ← Real.rpow_mul hp_pos.le,
              ← Real.rpow_add hp_pos, ← Real.rpow_natCast (p : ℝ) j, ← Real.rpow_neg hp_pos.le]
            congr 1; ring
          rw [div_eq_mul_inv, hpj_inv]
          calc Real.log (p : ℝ) * ((p : ℝ) ^ (-(1 / 4 : ℝ) * (j : ℝ)) * r ^ j)
              = (Real.log (p : ℝ) * (p : ℝ) ^ (-(1 / 4 : ℝ) * (j : ℝ))) * r ^ j := by ring
            _ ≤ (Real.log y * y ^ (-(1 / 4 : ℝ))) * r ^ j :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul hlogp_le hy_rpow (by positivity) hlogy_nn) (by positivity)
            _ = y ^ (-(1 / 4 : ℝ)) * Real.log y * r ^ j := by ring
        have hflt_sub : (Finset.Icc 1 J).filter (fun j ↦ ¬ p ^ j ≤ ⌊y⌋₊) ⊆ Finset.Icc 2 J :=
          fun j hj ↦ by
            rcases Finset.mem_filter.mp hj with ⟨hjI, hj_gt⟩
            rcases Finset.mem_Icc.mp hjI with ⟨hj1, hjJ⟩
            have hj_ne1 : j ≠ 1 := fun h1 ↦ by subst h1; exact hj_gt (by simpa using hp_le_fy)
            exact Finset.mem_Icc.mpr ⟨by omega, hjJ⟩
        have hgeom_r : ∑ j ∈ Finset.Icc 2 J, r ^ j ≤ 3 / ((p : ℝ) * Real.sqrt p) := by
          have hr_sq : r ^ 2 = 1 / ((p : ℝ) * Real.sqrt p) := by
            dsimp [r]
            rw [← Real.rpow_natCast ((p : ℝ) ^ (-(3 / 4 : ℝ))) 2, ← Real.rpow_mul hp_pos.le,
              show -(3 / 4 : ℝ) * (2 : ℕ) = -(3 / 2 : ℝ) by norm_num,
              Real.rpow_neg hp_pos.le, one_div, Real.sqrt_eq_rpow]
            congr 1
            rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hp_pos, Real.rpow_one]
          calc ∑ j ∈ Finset.Icc 2 J, r ^ j
              ≤ r ^ 2 / (1 - r) := sum_Icc_two_rpow_le (by positivity) (by linarith) J
            _ ≤ r ^ 2 / (1 / 3) :=
                div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
            _ = 3 / ((p : ℝ) * Real.sqrt p) := by rw [hr_sq]; ring
        calc ∑ j ∈ (Finset.Icc 1 J).filter (fun j ↦ ¬ p ^ j ≤ ⌊y⌋₊), Real.log (p : ℝ) / (p : ℝ) ^ j
            ≤ ∑ j ∈ (Finset.Icc 1 J).filter (fun j ↦ ¬ p ^ j ≤ ⌊y⌋₊),
                y ^ (-(1 / 4 : ℝ)) * Real.log y * r ^ j := Finset.sum_le_sum hterm
          _ ≤ ∑ j ∈ Finset.Icc 2 J, y ^ (-(1 / 4 : ℝ)) * Real.log y * r ^ j :=
              Finset.sum_le_sum_of_subset_of_nonneg hflt_sub fun _ _ _ ↦ by positivity
          _ = y ^ (-(1 / 4 : ℝ)) * Real.log y * ∑ j ∈ Finset.Icc 2 J, r ^ j :=
              (Finset.mul_sum _ _ _).symm
          _ ≤ y ^ (-(1 / 4 : ℝ)) * Real.log y * (3 / ((p : ℝ) * Real.sqrt p)) :=
              mul_le_mul_of_nonneg_left hgeom_r (by positivity)
    _ ≤ ∑ m ∈ Finset.Icc 2 ⌊y⌋₊,
          y ^ (-(1 / 4 : ℝ)) * Real.log y * (3 / ((m : ℝ) * Real.sqrt m)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub_p fun _ _ _ ↦ by positivity
    _ = y ^ (-(1 / 4 : ℝ)) * Real.log y * 3 *
          ∑ m ∈ Finset.Icc 2 ⌊y⌋₊, 1 / ((m : ℝ) * Real.sqrt m) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ y ^ (-(1 / 4 : ℝ)) * Real.log y * 3 * 2 :=
        mul_le_mul_of_nonneg_left (Real.sum_Icc_two_inv_mul_sqrt_le ⌊y⌋₊) (by positivity)
    _ = 6 * y ^ (-(1 / 4 : ℝ)) * Real.log y := by ring

private lemma rpow_neg_quarter_le_cepDecay {η U₁ y u : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 4)
    (hU₁ : 8 ≤ U₁) (hy_pos : 0 < y) (hu : U₁ < u) (hlogy : 8 * u * Real.log u < Real.log y) :
    y ^ (-(1 / 4 : ℝ)) ≤ (1 / 4 : ℝ) * cepDecay η U₁ u := by
  have hu8 : 8 < u := hU₁.trans_lt hu
  have hlogu_gt1 : 1 < Real.log u := by
    simpa using Real.log_lt_log (Real.exp_pos 1)
      ((by linarith [Real.exp_one_lt_d9] : Real.exp 1 < 3).trans (by linarith))
  have hexp_le : y ^ (-(1 / 4 : ℝ)) ≤ Real.exp (-2 * u * Real.log u) := by
    rw [Real.rpow_def_of_pos hy_pos]; exact Real.exp_le_exp.mpr (by linarith)
  have hsplit_exp : Real.exp (-2 * u * Real.log u) =
      Real.exp (-u * Real.log u) * Real.exp (-u * Real.log u) := by
    rw [← Real.exp_add]; congr 1; ring
  have hsmall_exp : Real.exp (-u * Real.log u) ≤ 1 / 4 := by
    have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hexp2 : (4 : ℝ) ≤ Real.exp 2 := by
      calc (4 : ℝ) ≤ Real.exp 1 * Real.exp 1 := by nlinarith
        _ = Real.exp 2 := by rw [← Real.exp_add]; norm_num
    rw [one_div]
    exact (Real.exp_le_exp.mpr (by nlinarith : -u * Real.log u ≤ -2)).trans
      (Real.exp_neg 2 ▸ inv_anti₀ (by norm_num) hexp2)
  exact (hsplit_exp ▸ hexp_le).trans (mul_le_mul hsmall_exp
    (exp_neg_mul_log_le_cepDecay hη0.le (by linarith) (by linarith) (by linarith))
    (Real.exp_pos _).le (by norm_num))

private lemma sum_log_smoothUpToReal_le_sum_card {X y : ℝ} (hy : 0 ≤ y) :
    ∑ n ∈ Nat.smoothUpToReal X y, Real.log (n : ℝ) ≤
      ∑ p ∈ Nat.primesLE ⌊y⌋₊, ∑ j ∈ Finset.Icc 1 (p.log ⌊X⌋₊),
        Real.log (p : ℝ) * ((Nat.smoothUpToReal (X / (p : ℝ) ^ j) y).card : ℝ) := by
  calc ∑ n ∈ Nat.smoothUpToReal X y, Real.log (n : ℝ)
      = ∑ n ∈ Nat.smoothUpToReal X y, ∑ p ∈ Nat.primesLE ⌊y⌋₊, ∑ j ∈ Finset.Icc 1 (p.log ⌊X⌋₊),
          (if p ^ j ∣ n then Real.log (p : ℝ) else 0) :=
        Finset.sum_congr rfl fun _ hn ↦ log_nat_eq_sum_primesLE_smooth hy hn
    _ = ∑ p ∈ Nat.primesLE ⌊y⌋₊, ∑ j ∈ Finset.Icc 1 (p.log ⌊X⌋₊),
          Real.log (p : ℝ) * (((Nat.smoothUpToReal X y).filter (p ^ j ∣ ·)).card : ℝ) := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ p ∈ Nat.primesLE ⌊y⌋₊, ∑ j ∈ Finset.Icc 1 (p.log ⌊X⌋₊),
          Real.log (p : ℝ) * ((Nat.smoothUpToReal (X / (p : ℝ) ^ j) y).card : ℝ) := by
        refine Finset.sum_le_sum fun p hp ↦ Finset.sum_le_sum fun j _ ↦ ?_
        have hle := card_filter_dvd_smoothUpToReal_le (X := X) (y := y)
          (Nat.one_le_pow j p (Nat.prime_of_mem_primesLE hp).pos)
        rw [Nat.cast_pow] at hle
        exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hle) (Real.log_natCast_nonneg p)

private lemma sum_primesLE_gt_floor_card_le {X y u : ℝ} (hX : 0 ≤ X) (hy3 : 3 ≤ y)
    (hu8 : 8 < u) :
    ∑ p ∈ Nat.primesLE ⌊y⌋₊,
        ∑ j ∈ (Finset.Icc 1 (p.log ⌊X⌋₊)).filter (fun j ↦ ¬ p ^ j ≤ ⌊y⌋₊),
          Real.log (p : ℝ) * ((Nat.smoothUpToReal (X / (p : ℝ) ^ j) y).card : ℝ) ≤
      (3 / 4 : ℝ) * u * Real.log y * (y ^ (-(1 / 4 : ℝ)) * X) := by
  have hy_pos : 0 < y := by linarith
  have hlogy_pos : 0 < Real.log y := Real.log_pos (by linarith)
  set Jmax : ℕ := Nat.log 2 ⌊X⌋₊
  calc ∑ p ∈ Nat.primesLE ⌊y⌋₊,
          ∑ j ∈ (Finset.Icc 1 (p.log ⌊X⌋₊)).filter (fun j ↦ ¬ p ^ j ≤ ⌊y⌋₊),
            Real.log (p : ℝ) * ((Nat.smoothUpToReal (X / (p : ℝ) ^ j) y).card : ℝ)
      ≤ ∑ p ∈ Nat.primesLE ⌊y⌋₊,
          ∑ j ∈ (Finset.Icc 1 Jmax).filter (fun j ↦ ¬ p ^ j ≤ ⌊y⌋₊),
            X * (Real.log (p : ℝ) / (p : ℝ) ^ j) := by
        refine Finset.sum_le_sum fun p hp ↦ ?_
        have hsub_J : (Finset.Icc 1 (p.log ⌊X⌋₊)).filter (fun j ↦ ¬ p ^ j ≤ ⌊y⌋₊) ⊆
            (Finset.Icc 1 Jmax).filter (fun j ↦ ¬ p ^ j ≤ ⌊y⌋₊) :=
          Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right
            (Nat.log_anti_left one_lt_two (Nat.prime_of_mem_primesLE hp).two_le))
        refine (Finset.sum_le_sum fun j _ ↦ ?_).trans
          (Finset.sum_le_sum_of_subset_of_nonneg hsub_J fun _ _ _ ↦
            mul_nonneg hX (div_nonneg (Real.log_natCast_nonneg p) (by positivity)))
        exact (mul_le_mul_of_nonneg_left (card_smoothUpToReal_le_self (by positivity) y)
          (Real.log_natCast_nonneg p)).trans_eq (by ring)
    _ = X * ∑ p ∈ Nat.primesLE ⌊y⌋₊,
          ∑ j ∈ (Finset.Icc 1 Jmax).filter (fun j ↦ ¬ p ^ j ≤ ⌊y⌋₊),
            Real.log (p : ℝ) / (p : ℝ) ^ j := by simp_rw [← Finset.mul_sum]
    _ ≤ X * (6 * y ^ (-(1 / 4 : ℝ)) * Real.log y) :=
        mul_le_mul_of_nonneg_left (sum_primesLE_gt_floor_log_div_le (by linarith) Jmax) hX
    _ ≤ (3 / 4 : ℝ) * u * Real.log y * (y ^ (-(1 / 4 : ℝ)) * X) := by
        have h6u : (6 : ℝ) ≤ (3 / 4 : ℝ) * u := by linarith
        have hw_nn : 0 ≤ Real.log y * (y ^ (-(1 / 4 : ℝ)) * X) :=
          mul_nonneg hlogy_pos.le (mul_nonneg (Real.rpow_nonneg hy_pos.le _) hX)
        have hm := mul_le_mul_of_nonneg_right h6u hw_nn
        linarith

private lemma card_smoothUpToReal_le_cepDecay {η y : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 4)
    (hy3 : 3 ≤ y) :
    let U₁ : ℝ := max 8 ((32 : ℝ) ^ (1 / η))
    ∀ (N : ℕ) {u : ℝ}, 0 ≤ u → ⌊y ^ u⌋₊ = N → (U₁ < u → 8 * u * Real.log u < Real.log y) →
      ((Nat.smoothUpToReal (y ^ u) y).card : ℝ) ≤ cepDecay η U₁ u * y ^ u := by
  intro U₁
  have hU₁_ge8 : 8 ≤ U₁ := le_max_left _ _
  have hU₁_ge1 : 1 ≤ U₁ := by linarith
  have hy1 : 1 < y := by linarith
  have hy_pos : 0 < y := by linarith
  have hlogy_gt1 : 1 < Real.log y := by
    simpa using Real.log_lt_log (Real.exp_pos 1)
      ((by linarith [Real.exp_one_lt_d9] : Real.exp 1 < 3).trans_le hy3)
  have hlogy_pos : 0 < Real.log y := zero_lt_one.trans hlogy_gt1
  intro N
  induction N using Nat.strongRecOn with
  | ind N ih =>
    intro u hu0 hfl hcond
    by_cases hu_le : u ≤ U₁
    · rw [show cepDecay η U₁ u = 1 from ite_eq_left hu_le, one_mul]
      exact card_smoothUpToReal_le_self (Real.rpow_nonneg hy_pos.le u) y
    · push Not at hu_le
      have hlogy_gt : 8 * u * Real.log u < Real.log y := hcond hu_le
      have hu8 : 8 < u := hU₁_ge8.trans_lt hu_le
      have hu_pos : 0 < u := by linarith
      have hlogu_gt1 : 1 < Real.log u := by
        simpa using Real.log_lt_log (Real.exp_pos 1)
          ((by linarith [Real.exp_one_lt_d9] : Real.exp 1 < 3).trans (by linarith))
      set x : ℝ := y ^ u
      have hx_ge1 : 1 ≤ x := Real.one_le_rpow hy1.le hu0
      have hx_pos : 0 < x := zero_lt_one.trans_le hx_ge1
      set S := Nat.smoothUpToReal x y
      set S_lo := S.filter (fun n : ℕ ↦ (n : ℝ) ≤ y ^ ((3 / 4 : ℝ) * u))
      set S_hi := S.filter (fun n : ℕ ↦ ¬ (n : ℝ) ≤ y ^ ((3 / 4 : ℝ) * u))
      have hpart : (S.card : ℝ) = (S_lo.card : ℝ) + (S_hi.card : ℝ) := by
        exact_mod_cast (Finset.card_filter_add_card_filter_not (s := S)
          (fun n : ℕ ↦ (n : ℝ) ≤ y ^ ((3 / 4 : ℝ) * u))).symm
      have hy_quarter_le : y ^ (-(1 / 4 : ℝ)) ≤ (1 / 4 : ℝ) * cepDecay η U₁ u :=
        rpow_neg_quarter_le_cepDecay hη0 hη1 hU₁_ge8 hy_pos hu_le hlogy_gt
      have hS_lo_le : (S_lo.card : ℝ) ≤ (1 / 4 : ℝ) * cepDecay η U₁ u * x := by
        have hsub : S_lo ⊆ Finset.Icc 1 ⌊y ^ ((3 / 4 : ℝ) * u)⌋₊ := fun n hn ↦ by
          rcases Finset.mem_filter.mp hn with ⟨hnS, hn_le⟩
          exact Finset.mem_Icc.mpr ⟨(Nat.mem_smoothUpToReal.mp hnS).1.1,
            (Nat.le_floor_iff (by positivity)).mpr hn_le⟩
        have hy_34 : y ^ ((3 / 4 : ℝ) * u) ≤ y ^ (-(1 / 4 : ℝ)) * x := by
          rw [show y ^ ((3 / 4 : ℝ) * u) = y ^ (-(1 / 4 : ℝ) * u) * x by
            dsimp [x]; rw [← Real.rpow_add hy_pos]; congr 1; ring]
          exact mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow_of_exponent_le hy1.le (by linarith)) hx_pos.le
        calc (S_lo.card : ℝ)
            ≤ ((Finset.Icc 1 ⌊y ^ ((3 / 4 : ℝ) * u)⌋₊).card : ℝ) := by
              exact_mod_cast Finset.card_le_card hsub
          _ = (⌊y ^ ((3 / 4 : ℝ) * u)⌋₊ : ℝ) := by rw [Nat.card_Icc]; simp
          _ ≤ (1 / 4 : ℝ) * cepDecay η U₁ u * x :=
              (Nat.floor_le (by positivity)).trans
                (hy_34.trans (mul_le_mul_of_nonneg_right hy_quarter_le hx_pos.le))
      have hlog_sum_ge : (3 / 4 : ℝ) * u * Real.log y * (S_hi.card : ℝ) ≤
          ∑ n ∈ S, Real.log (n : ℝ) := by
        calc (3 / 4 : ℝ) * u * Real.log y * (S_hi.card : ℝ)
            = ∑ _n ∈ S_hi, (3 / 4 : ℝ) * u * Real.log y := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
          _ ≤ ∑ n ∈ S_hi, Real.log (n : ℝ) := Finset.sum_le_sum fun n hn ↦ by
              have hn_gt := (Finset.mem_filter.mp hn).2; push Not at hn_gt
              simpa [Real.log_rpow hy_pos, mul_assoc] using
                (Real.log_lt_log (by positivity) hn_gt).le
          _ ≤ ∑ n ∈ S, Real.log (n : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun n hn _ ↦
                Real.log_nonneg (Nat.one_le_cast.mpr (Nat.mem_smoothUpToReal.mp hn).1.1)
      have hpart_I : ∑ p ∈ Nat.primesLE ⌊y⌋₊,
          ∑ j ∈ (Finset.Icc 1 (p.log ⌊x⌋₊)).filter (fun j ↦ p ^ j ≤ ⌊y⌋₊),
            Real.log (p : ℝ) * ((Nat.smoothUpToReal (x / (p : ℝ) ^ j) y).card : ℝ) ≤
          (3 / 4 : ℝ) * u * Real.log y * ((1 / 4 : ℝ) * cepDecay η U₁ u * x) := by
        have hterm_I : ∀ p ∈ Nat.primesLE ⌊y⌋₊,
            ∀ j ∈ (Finset.Icc 1 (p.log ⌊x⌋₊)).filter (fun j ↦ p ^ j ≤ ⌊y⌋₊),
              ((Nat.smoothUpToReal (x / (p : ℝ) ^ j) y).card : ℝ) ≤
                cepDecay η U₁ (u - 1) * (x / (p : ℝ) ^ j) := by
          intro p hp j hj
          have hp_pr := Nat.prime_of_mem_primesLE hp
          rcases Finset.mem_filter.mp hj with ⟨hjI, hpj_le_fy⟩
          have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hjI).1
          have hpj_ge2 : (2 : ℝ) ≤ (p : ℝ) ^ j := by
            exact_mod_cast le_trans hp_pr.two_le (Nat.le_self_pow (by omega) p)
          have hpj_pos : (0 : ℝ) < (p : ℝ) ^ j := by linarith
          have hpj_le_y : (p : ℝ) ^ j ≤ y := by
            simpa [Nat.cast_pow] using
              (Nat.cast_le.mpr hpj_le_fy).trans (Nat.floor_le hy_pos.le)
          set v : ℝ := u - Real.log ((p : ℝ) ^ j) / Real.log y
          have hrat_pos : 0 < Real.log ((p : ℝ) ^ j) / Real.log y :=
            _root_.div_pos (Real.log_pos (by linarith)) hlogy_pos
          have hrat_le1 : Real.log ((p : ℝ) ^ j) / Real.log y ≤ 1 :=
            (div_le_one hlogy_pos).mpr (Real.log_le_log hpj_pos hpj_le_y)
          have hv_ge : u - 1 ≤ v := by dsimp [v]; linarith
          have hv_lt : v < u := by dsimp [v]; linarith
          have hyv_eq : y ^ v = x / (p : ℝ) ^ j := by
            dsimp [x, v]; rw [Real.rpow_def_of_pos hy_pos, Real.rpow_def_of_pos hy_pos]
            have hexp : Real.log y * (u - Real.log ((p : ℝ) ^ j) / Real.log y) =
                Real.log y * u - Real.log ((p : ℝ) ^ j) := by field_simp [hlogy_pos.ne']
            rw [hexp, Real.exp_sub, Real.exp_log hpj_pos]
          have hfl_lt : ⌊y ^ v⌋₊ < N := by
            rw [← hfl, hyv_eq]
            have h1 : x / (p : ℝ) ^ j ≤ x / 2 :=
              div_le_div_of_nonneg_left hx_pos.le two_pos hpj_ge2
            have h3 : (1 : ℝ) ≤ (⌊x⌋₊ : ℝ) := by
              exact_mod_cast (Nat.one_le_floor_iff x).mpr hx_ge1
            exact (Nat.floor_lt (by positivity)).mpr
              (by linarith [Nat.lt_floor_add_one x])
          have hv_cond : U₁ < v → 8 * v * Real.log v < Real.log y := fun hvU ↦ by
            linarith [mul_log_mono (hU₁_ge1.trans hvU.le) hv_lt.le]
          have hih := ih ⌊y ^ v⌋₊ hfl_lt (by linarith) rfl hv_cond
          rw [hyv_eq] at hih
          exact hih.trans (mul_le_mul_of_nonneg_right
            (cepDecay_antitone (by linarith) hU₁_ge1 hv_ge) (by positivity))
        have hu_eta : 32 ≤ u ^ η := by
          have hU_ge : (32 : ℝ) ^ (1 / η) ≤ u := ((le_max_right _ _).trans_lt hu_le).le
          calc (32 : ℝ) = ((32 : ℝ) ^ (1 / η)) ^ η := by
                rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hη0.ne', Real.rpow_one]
            _ ≤ u ^ η := Real.rpow_le_rpow (by positivity) hU_ge hη0.le
        have hu_1m : u ^ (1 - η) ≤ (1 / 32 : ℝ) * u := by
          have hprod : u ^ (1 - η) * u ^ η = u := by
            rw [← Real.rpow_add hu_pos, sub_add_cancel, Real.rpow_one]
          linarith [mul_le_mul_of_nonneg_left hu_eta (Real.rpow_nonneg hu_pos.le (1 - η))]
        calc ∑ p ∈ Nat.primesLE ⌊y⌋₊,
                ∑ j ∈ (Finset.Icc 1 (p.log ⌊x⌋₊)).filter (fun j ↦ p ^ j ≤ ⌊y⌋₊),
                  Real.log (p : ℝ) * ((Nat.smoothUpToReal (x / (p : ℝ) ^ j) y).card : ℝ)
            ≤ ∑ p ∈ Nat.primesLE ⌊y⌋₊,
                ∑ j ∈ (Finset.Icc 1 (p.log ⌊x⌋₊)).filter (fun j ↦ p ^ j ≤ ⌊y⌋₊),
                  cepDecay η U₁ (u - 1) * x * (Real.log (p : ℝ) / (p : ℝ) ^ j) :=
              Finset.sum_le_sum fun p hp ↦ Finset.sum_le_sum fun j hj ↦
                (mul_le_mul_of_nonneg_left (hterm_I p hp j hj)
                  (Real.log_natCast_nonneg p)).trans_eq (by ring)
          _ = cepDecay η U₁ (u - 1) * x * ∑ p ∈ Nat.primesLE ⌊y⌋₊,
                ∑ j ∈ (Finset.Icc 1 (p.log ⌊x⌋₊)).filter (fun j ↦ p ^ j ≤ ⌊y⌋₊),
                  Real.log (p : ℝ) / (p : ℝ) ^ j := by simp_rw [← Finset.mul_sum]
          _ ≤ (3 * u ^ (1 - η) * cepDecay η U₁ u) * x * (2 * Real.log y) :=
              mul_le_mul
                (mul_le_mul_of_nonneg_right
                  (cepDecay_sub_one_le hη0.le (by linarith) hU₁_ge8 hu_le) hx_pos.le)
                (sum_primesLE_le_floor_log_div_le hy3 (by nlinarith) ⌊x⌋₊)
                (Finset.sum_nonneg fun p _ ↦ Finset.sum_nonneg fun _ _ ↦
                  div_nonneg (Real.log_natCast_nonneg p) (by positivity))
                (mul_nonneg (mul_nonneg (by positivity) (cepDecay_pos η U₁ u).le) hx_pos.le)
          _ = 6 * Real.log y * cepDecay η U₁ u * x * u ^ (1 - η) := by ring
          _ ≤ 6 * Real.log y * cepDecay η U₁ u * x * ((1 / 32 : ℝ) * u) :=
              mul_le_mul_of_nonneg_left hu_1m
                (mul_nonneg (mul_nonneg (by positivity) (cepDecay_pos η U₁ u).le) hx_pos.le)
          _ = (3 / 4 : ℝ) * u * Real.log y * ((1 / 4 : ℝ) * cepDecay η U₁ u * x) := by ring
      have hpart_II : ∑ p ∈ Nat.primesLE ⌊y⌋₊,
          ∑ j ∈ (Finset.Icc 1 (p.log ⌊x⌋₊)).filter (fun j ↦ ¬ p ^ j ≤ ⌊y⌋₊),
            Real.log (p : ℝ) * ((Nat.smoothUpToReal (x / (p : ℝ) ^ j) y).card : ℝ) ≤
          (3 / 4 : ℝ) * u * Real.log y * ((1 / 4 : ℝ) * cepDecay η U₁ u * x) :=
        (sum_primesLE_gt_floor_card_le hx_pos.le hy3 hu8).trans
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hy_quarter_le hx_pos.le)
            (by positivity))
      have hsplit_all : ∑ p ∈ Nat.primesLE ⌊y⌋₊, ∑ j ∈ Finset.Icc 1 (p.log ⌊x⌋₊),
            Real.log (p : ℝ) * ((Nat.smoothUpToReal (x / (p : ℝ) ^ j) y).card : ℝ) =
          (∑ p ∈ Nat.primesLE ⌊y⌋₊,
              ∑ j ∈ (Finset.Icc 1 (p.log ⌊x⌋₊)).filter (fun j ↦ p ^ j ≤ ⌊y⌋₊),
                Real.log (p : ℝ) * ((Nat.smoothUpToReal (x / (p : ℝ) ^ j) y).card : ℝ)) +
            ∑ p ∈ Nat.primesLE ⌊y⌋₊,
              ∑ j ∈ (Finset.Icc 1 (p.log ⌊x⌋₊)).filter (fun j ↦ ¬ p ^ j ≤ ⌊y⌋₊),
                Real.log (p : ℝ) * ((Nat.smoothUpToReal (x / (p : ℝ) ^ j) y).card : ℝ) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_filter_add_sum_filter_not _ _ _).symm
      have hS_hi_mul : (3 / 4 : ℝ) * u * Real.log y * (S_hi.card : ℝ) ≤
          (3 / 4 : ℝ) * u * Real.log y * ((1 / 2 : ℝ) * cepDecay η U₁ u * x) := by
        linarith [hlog_sum_ge.trans ((sum_log_smoothUpToReal_le_sum_card hy_pos.le).trans_eq
          hsplit_all), hpart_I, hpart_II]
      have hS_hi_le : (S_hi.card : ℝ) ≤ (1 / 2 : ℝ) * cepDecay η U₁ u * x :=
        le_of_mul_le_mul_left hS_hi_mul (by positivity)
      linarith [mul_pos (cepDecay_pos η U₁ u) hx_pos]

/-- **Uniform Canfield–Erdős–Pomerance upper bound**: for every $\alpha > 1$ and $\varepsilon > 0$,
there exists $u_0 \ge 2$ such that for all real $u \ge u_0$ and $y \ge 2$ satisfying
$(\log(y^u))^\alpha \le y$,
$$|\mathcal{S}(y^u, y)| \le \frac{y^u}{u^{(1 - \varepsilon) u}}.$$ -/
theorem exists_card_smoothUpToReal_rpow_le_cep {α ε : ℝ} (hα : 1 < α) (hε : 0 < ε) :
    ∃ u₀ ≥ 2, ∀ {u y : ℝ}, u₀ ≤ u → 2 ≤ y → (Real.log (y ^ u)) ^ α ≤ y →
      ((Nat.smoothUpToReal (y ^ u) y).card : ℝ) ≤ y ^ u / u ^ ((1 - ε) * u) := by
  have hα_pos : 0 < α := zero_lt_one.trans hα
  set ε' : ℝ := min (ε / 2) (1 / 2)
  have hε'_pos : 0 < ε' := lt_min (half_pos hε) (by norm_num)
  have hε'_le_half : ε' ≤ 1 / 2 := min_le_right _ _
  have hε'_le_eps : ε' ≤ ε / 2 := min_le_left _ _
  set η : ℝ := min (ε' / 2) ((α - 1) / (2 * α))
  have hη_pos : 0 < η :=
    lt_min (half_pos hε'_pos) (_root_.div_pos (sub_pos.mpr hα) (mul_pos two_pos hα_pos))
  have hη_le_eps' : η ≤ ε' / 2 := min_le_left _ _
  have hη_le_qtr : η ≤ 1 / 4 := hη_le_eps'.trans (by linarith)
  set K : ℝ := (1 - (2 : ℝ) ^ (-(1 - 1 / α)))⁻¹
  set U_c1 : ℝ := max 8 (Real.exp (30 * K / ε'))
  set U₁ : ℝ := max 8 ((32 : ℝ) ^ (1 / η))
  set U_c2 : ℝ := max (U₁ + 1) (2 * U₁ * Real.log U₁ / ε')
  set u₀ : ℝ := max U_c1 U_c2
  have hU_c1_ge8 : 8 ≤ U_c1 := le_max_left _ _
  refine ⟨u₀, by linarith [le_max_left U_c1 U_c2], fun {u y} hu hy hxy ↦ ?_⟩
  have hu_c1 : U_c1 ≤ u := (le_max_left _ _).trans hu
  have hu_c2 : U_c2 ≤ u := (le_max_right _ _).trans hu
  have hu8 : 8 ≤ u := hU_c1_ge8.trans hu_c1
  have hu1 : 1 < u := by linarith
  have hu_pos : 0 < u := by linarith
  have hy_pos : 0 < y := by linarith
  have hmon_div : y ^ u / u ^ ((1 - ε') * u) ≤ y ^ u / u ^ ((1 - ε) * u) :=
    div_le_div_of_nonneg_left (Real.rpow_nonneg hy_pos.le u) (Real.rpow_pos_of_pos hu_pos _)
      (Real.rpow_le_rpow_of_exponent_le hu1.le (by nlinarith))
  by_cases hlogy : Real.log y ≤ 8 * u * Real.log u
  · exact (card_smoothUpToReal_le_of_log_le hα hε'_pos hε'_le_half hu_c1 hy hxy hlogy).trans
      hmon_div
  · push Not at hlogy
    obtain ⟨hy3, _, _⟩ := bootstrap_log_rpow_le hα hu8 hy hxy
    have hu_gt_U₁ : U₁ < u := by linarith [le_max_left (U₁ + 1) (2 * U₁ * Real.log U₁ / ε')]
    have hdecay := card_smoothUpToReal_le_cepDecay hη_pos hη_le_qtr hy3 ⌊y ^ u⌋₊ hu_pos.le rfl
      (fun _ ↦ hlogy)
    have hf_le : cepDecay η U₁ u ≤ u ^ (-(1 - ε') * u) := by
      have hfu : cepDecay η U₁ u =
          Real.exp (-(1 - η) * (u * Real.log u - U₁ * Real.log U₁)) :=
        ite_eq_right (not_le.mpr hu_gt_U₁)
      rw [hfu, Real.rpow_def_of_pos hu_pos]
      apply Real.exp_le_exp.mpr
      have hU₁_ge8 : 8 ≤ U₁ := le_max_left _ _
      have hlogu_gt1 : 1 < Real.log u := by
        simpa using Real.log_lt_log (Real.exp_pos 1)
          ((by linarith [Real.exp_one_lt_d9] : Real.exp 1 < 3).trans (by linarith))
      have h1 : 2 * U₁ * Real.log U₁ ≤ ε' * u :=
        (div_le_iff₀' hε'_pos).mp ((le_max_right _ _).trans hu_c2)
      have h2 : (1 - η) * (U₁ * Real.log U₁) ≤ U₁ * Real.log U₁ :=
        mul_le_of_le_one_left (mul_nonneg (by linarith) (Real.log_nonneg (by linarith)))
          (by linarith)
      have h3 : U₁ * Real.log U₁ ≤ (ε' / 2) * u * Real.log u := by
        linarith [le_mul_of_one_le_right (by positivity : 0 ≤ (ε' / 2) * u) hlogu_gt1.le]
      have h4 : (ε' / 2) * u * Real.log u ≤ (ε' - η) * u * Real.log u :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hu_pos.le)
          (zero_lt_one.trans hlogu_gt1).le
      linarith
    have hdiv_eq : cepDecay η U₁ u * y ^ u ≤ y ^ u / u ^ ((1 - ε') * u) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg hu_pos.le, ← neg_mul, mul_comm (y ^ u)]
      exact mul_le_mul_of_nonneg_right hf_le (Real.rpow_nonneg hy_pos.le u)
    exact (hdecay.trans hdiv_eq).trans hmon_div

end UpperBound

/-! ### Combined Two-Sided Estimate and Filter Asymptotic -/

section CombinedAndFilterAsymptotic

/-- **Canfield–Erdős–Pomerance two-sided smooth counting estimate**: for every $\alpha > 1$ and
$\varepsilon > 0$, there exists $u_0 \ge 2$ such that for all real $u \ge u_0$ and $y \ge 2$
satisfying $(\log(y^u))^\alpha \le y$,
$$\frac{y^u}{u^{(1 + \varepsilon) u}} \le |\mathcal{S}(y^u, y)|
  \le \frac{y^u}{u^{(1 - \varepsilon) u}}.$$ -/
theorem exists_card_smoothUpToReal_cep {α ε : ℝ} (hα : 1 < α) (hε : 0 < ε) :
    ∃ u₀ ≥ 2, ∀ {u y : ℝ}, u₀ ≤ u → 2 ≤ y → (Real.log (y ^ u)) ^ α ≤ y →
      y ^ u / u ^ ((1 + ε) * u) ≤ ((Nat.smoothUpToReal (y ^ u) y).card : ℝ) ∧
        ((Nat.smoothUpToReal (y ^ u) y).card : ℝ) ≤ y ^ u / u ^ ((1 - ε) * u) := by
  obtain ⟨u₁, hu₁, Y₀, hY₀, hge⟩ := exists_card_smoothUpToReal_rpow_ge_cep hε
  obtain ⟨u₂, _, hle⟩ := exists_card_smoothUpToReal_rpow_le_cep hα hε
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  set u₀ : ℝ := max (max u₁ u₂) ((Y₀ + 1) / Real.log 2)
  refine ⟨u₀, le_trans hu₁ ((le_max_left _ _).trans (le_max_left _ _)),
    fun {u y} hu hy hxy ↦ ⟨?_, hle (((le_max_right _ _).trans (le_max_left _ _)).trans hu) hy hxy⟩⟩
  have hu₁' : u₁ ≤ u := ((le_max_left _ _).trans (le_max_left _ _)).trans hu
  have huY : (Y₀ + 1) / Real.log 2 ≤ u := (le_max_right _ _).trans hu
  have hlog_yu : Y₀ + 1 ≤ Real.log (y ^ u) := by
    have hu_pos : 0 < u := lt_of_lt_of_le (by linarith) hu₁'
    rw [Real.log_rpow (by linarith : 0 < y)]
    calc Y₀ + 1 ≤ u * Real.log 2 := (div_le_iff₀ hlog2_pos).mp huY
      _ ≤ u * Real.log y := mul_le_mul_of_nonneg_left (Real.log_le_log two_pos hy) hu_pos.le
  have hY₀_le_y : Y₀ ≤ y := by
    have hgt1 : 1 ≤ Real.log (y ^ u) := by linarith
    calc Y₀ ≤ Real.log (y ^ u) := by linarith
      _ = (Real.log (y ^ u)) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (Real.log (y ^ u)) ^ α := Real.rpow_le_rpow_of_exponent_le hgt1 hα.le
      _ ≤ y := hxy
  exact hge hu₁' hY₀_le_y

/-- **Canfield–Erdős–Pomerance filter asymptotic**: along any filter $l$ on $\iota$, for any
$\alpha > 1$ and functions $x, y, u : \iota \to \mathbb{R}$ satisfying $u \to \infty$, eventually
$2 \le y_i$, eventually $x_i = y_i^{u_i}$, and eventually $(\log x_i)^\alpha \le y_i$,
$$\lim_l \frac{\log(x_i / |\mathcal{S}(x_i, y_i)|)}{u_i \log u_i} = 1.$$ -/
theorem tendsto_log_div_card_smoothUpToReal_cep {ι : Type*} {l : Filter ι} {α : ℝ}
    {x y u : ι → ℝ} (hα : 1 < α) (hu : Tendsto u l atTop)
    (hy : ∀ᶠ i in l, 2 ≤ y i) (hx : ∀ᶠ i in l, x i = y i ^ u i)
    (hxy : ∀ᶠ i in l, (Real.log (x i)) ^ α ≤ y i) :
    Tendsto
      (fun i ↦
        Real.log (x i / ((Nat.smoothUpToReal (x i) (y i)).card : ℝ)) /
          (u i * Real.log (u i)))
      l (𝓝 1) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨u₀, hu₀, hcep⟩ := exists_card_smoothUpToReal_cep hα (half_pos hε)
  filter_upwards [hu.eventually_ge_atTop u₀, hy, hx, hxy] with i hui hyi hxi hxyi
  have hu2 : 2 ≤ u i := hu₀.trans hui
  have hui_pos : 0 < u i := by linarith
  have hyi_pos : 0 < y i := by linarith
  have hlog_ui_pos : 0 < Real.log (u i) := Real.log_pos (by linarith)
  have hulog_pos : 0 < u i * Real.log (u i) := mul_pos hui_pos hlog_ui_pos
  obtain ⟨hlo, hhi⟩ := hcep hui hyi (hxi ▸ hxyi)
  set S : ℝ := ((Nat.smoothUpToReal (y i ^ u i) (y i)).card : ℝ)
  have hyu_pos : 0 < y i ^ u i := Real.rpow_pos_of_pos hyi_pos (u i)
  have hS_pos : 0 < S :=
    lt_of_lt_of_le (_root_.div_pos hyu_pos (Real.rpow_pos_of_pos hui_pos _)) hlo
  have hratio_lo : (u i) ^ ((1 - ε / 2) * u i) ≤ y i ^ u i / S :=
    (le_div_iff₀ hS_pos).mpr ((le_div_iff₀' (Real.rpow_pos_of_pos hui_pos _)).mp hhi)
  have hratio_hi : y i ^ u i / S ≤ (u i) ^ ((1 + ε / 2) * u i) :=
    (div_le_iff₀ hS_pos).mpr ((div_le_iff₀' (Real.rpow_pos_of_pos hui_pos _)).mp hlo)
  have hlog_lo : (1 - ε / 2) * (u i * Real.log (u i)) ≤ Real.log (y i ^ u i / S) := by
    have h := Real.log_le_log (Real.rpow_pos_of_pos hui_pos _) hratio_lo
    rwa [Real.log_rpow hui_pos, mul_assoc] at h
  have hlog_hi : Real.log (y i ^ u i / S) ≤ (1 + ε / 2) * (u i * Real.log (u i)) := by
    have h := Real.log_le_log (_root_.div_pos hyu_pos hS_pos) hratio_hi
    rwa [Real.log_rpow hui_pos, mul_assoc] at h
  have hdiv_lo : 1 - ε / 2 ≤ Real.log (y i ^ u i / S) / (u i * Real.log (u i)) :=
    (le_div_iff₀ hulog_pos).mpr hlog_lo
  have hdiv_hi : Real.log (y i ^ u i / S) / (u i * Real.log (u i)) ≤ 1 + ε / 2 :=
    (div_le_iff₀ hulog_pos).mpr hlog_hi
  rw [hxi, Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

end CombinedAndFilterAsymptotic

end Nat
