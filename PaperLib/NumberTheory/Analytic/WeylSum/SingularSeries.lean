module

public import PaperLib.NumberTheory.Analytic.WeylSum.CompleteModSum

import Mathlib.Analysis.PSeries
import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.FieldTheory.ChevalleyWarning
import Mathlib.NumberTheory.EulerProduct.Basic

/-!
# Waring and Generalized Waring Singular Series

This module develops the standard Lean axioms arithmetic and analytic theory of the generalized
Waring singular
series $\mathfrak{S}_c(N) = \sum_{q=1}^\infty A_c(q, N)$ and its standard specialization
$\mathfrak{S}_{d,k}(N)$: uniform term bounds and absolute convergence for $d \ge 2^k + 1$,
quantitative truncation tail bounds and global upper bounds, exact identification of prime-power
partial sums with normalized modular solution counts, Euler product factorization into nonnegative
local factors $\chi_N(p)$, uniform prime-tail lower bounds via Weierstrass product estimates,
general and sharp Hensel lifting for diagonal power congruences, and uniform dimension-free
two-sided bounds $a^d \le \mathfrak{S}(N) \le A$ for both standard and generalized Waring problems.

## Main declarations

- `CircleMethod.genWaringSingularSeries`, `CircleMethod.genWaringSingularSeries_def`,
  `CircleMethod.waringSingularSeries`, `CircleMethod.waringSingularSeries_def`,
  `CircleMethod.genWaringLocalFactor`, `CircleMethod.genWaringLocalFactor_def`,
  `CircleMethod.waringLocalFactor`, `CircleMethod.waringLocalFactor_def`,
  `CircleMethod.genWaringModSolCount`, `CircleMethod.genWaringModSolCount_def`.
- `CircleMethod.exists_norm_genWaringRamanujanSum_le`,
  `CircleMethod.summable_norm_genWaringRamanujanSum`,
  `CircleMethod.summable_genWaringRamanujanSum`,
  `CircleMethod.genWaringSingularSeries_im_eq_zero`,
  `CircleMethod.waringSingularSeries_im_eq_zero`,
  `CircleMethod.exists_genWaringSingularSeries_tail_le`,
  `CircleMethod.exists_genWaringSingularSeries_upper_bound`,
  `CircleMethod.waringSingularSeries_re_le`.
- `CircleMethod.sum_genWaringRamanujanSum_prime_pow_eq_modSolCount`,
  `CircleMethod.genWaringLocalFactor_im_eq_zero`,
  `CircleMethod.genWaringLocalFactor_nonneg`,
  `CircleMethod.tendsto_modSolCount_div_pow_genWaringLocalFactor`,
  `CircleMethod.tendsto_prod_genWaringLocalFactor`,
  `CircleMethod.genWaringSingularSeries_eq_tprod_localFactor`,
  `CircleMethod.exists_prime_threshold_prod_localFactor_ge_half`.
- `CircleMethod.le_genWaringLocalFactor_re_of_hensel_sol`,
  `CircleMethod.le_genWaringLocalFactor_re_of_sharp_hensel_sol`.
-/

public section

namespace CircleMethod

/-! ### 1. Definitions and basic API -/

/-- Generalized Waring singular series
$\mathfrak{S}_c(N) = \sum_{q=1}^\infty A_c(q, N)$ (indexed over `ℕ`, since $A_c(0, N) = 0$). -/
noncomputable def genWaringSingularSeries {d : ℕ} (c : Fin d → ℕ) (k N : ℕ) : ℂ :=
  ∑' q : ℕ, genWaringRamanujanSum c k q N

/-- Definitional equality for `CircleMethod.genWaringSingularSeries`. -/
theorem genWaringSingularSeries_def {d : ℕ} (c : Fin d → ℕ) (k N : ℕ) :
    genWaringSingularSeries c k N = ∑' q : ℕ, genWaringRamanujanSum c k q N := by rfl

/-- Standard Waring singular series $\mathfrak{S}_{d, k}(N) = \mathfrak{S}_{(1,\dots,1)}(N)$. -/
noncomputable def waringSingularSeries (d k N : ℕ) : ℂ :=
  genWaringSingularSeries (fun _ : Fin d ↦ 1) k N

/-- Definitional equality for `CircleMethod.waringSingularSeries`. -/
theorem waringSingularSeries_def (d k N : ℕ) :
    waringSingularSeries d k N = genWaringSingularSeries (fun _ : Fin d ↦ 1) k N := by rfl

/-- Generalized Waring local factor at $p$:
$\chi_N(p) = \sum_{h=0}^\infty A_c(p^h, N)$. -/
noncomputable def genWaringLocalFactor {d : ℕ} (c : Fin d → ℕ) (k p N : ℕ) : ℂ :=
  ∑' h : ℕ, genWaringRamanujanSum c k (p ^ h) N

/-- Definitional equality for `CircleMethod.genWaringLocalFactor`. -/
theorem genWaringLocalFactor_def {d : ℕ} (c : Fin d → ℕ) (k p N : ℕ) :
    genWaringLocalFactor c k p N = ∑' h : ℕ, genWaringRamanujanSum c k (p ^ h) N := by rfl

/-- Standard Waring local factor at $p$:
$\chi_{d, k, N}(p) = \sum_{h=0}^\infty A_{(1,\dots,1)}(p^h, N)$. -/
noncomputable def waringLocalFactor (d k p N : ℕ) : ℂ :=
  genWaringLocalFactor (fun _ : Fin d ↦ 1) k p N

/-- Definitional equality for `CircleMethod.waringLocalFactor`. -/
theorem waringLocalFactor_def (d k p N : ℕ) :
    waringLocalFactor d k p N = genWaringLocalFactor (fun _ : Fin d ↦ 1) k p N := by rfl

/-- Number of modular solutions $M_c(q, N) = \#\{x \in (\mathbb{Z}/q\mathbb{Z})^d :
\sum_{i=1}^d c_i x_i^k \equiv N \pmod{q}\}$. -/
def genWaringModSolCount {d : ℕ} (c : Fin d → ℕ) (k q N : ℕ) [NeZero q] : ℕ :=
  ((Finset.univ : Finset (Fin d → ZMod q)).filter fun x ↦
    ∑ i, (c i : ZMod q) * x i ^ k = (N : ZMod q)).card

/-- Definitional equality for `CircleMethod.genWaringModSolCount`. -/
theorem genWaringModSolCount_def {d : ℕ} (c : Fin d → ℕ) (k q N : ℕ) [NeZero q] :
    genWaringModSolCount c k q N =
      ((Finset.univ : Finset (Fin d → ZMod q)).filter fun x ↦
        ∑ i, (c i : ZMod q) * x i ^ k = (N : ZMod q)).card := by rfl

@[simp, grind =]
theorem genWaringLocalFactor_zero {d : ℕ} (c : Fin d → ℕ) (k N : ℕ) :
    genWaringLocalFactor c k 0 N = 1 := by
  rw [genWaringLocalFactor_def, tsum_eq_single 0]
  · simp
  · intro h hh; simp [zero_pow hh]

@[simp, grind =]
theorem waringLocalFactor_zero (d k N : ℕ) : waringLocalFactor d k 0 N = 1 := by
  simp [waringLocalFactor_def]

@[simp, grind =]
theorem genWaringModSolCount_one {d : ℕ} (c : Fin d → ℕ) (k N : ℕ) :
    genWaringModSolCount c k 1 N = 1 := by
  rw [genWaringModSolCount_def]
  have h : (Finset.univ.filter fun x : Fin d → ZMod 1 ↦
      ∑ i, (c i : ZMod 1) * x i ^ k = (N : ZMod 1)) = Finset.univ := by
    ext x; simp [Subsingleton.elim (∑ i, (c i : ZMod 1) * x i ^ k) (N : ZMod 1)]
  rw [h, Finset.card_univ, Fintype.card_fun, ZMod.card, one_pow]

/-! ### 2. Uniform term bound, absolute convergence, reality, and tail bound -/

private lemma five_mul_le_two_mul_two_pow_add_one {k : ℕ} (hk : 2 ≤ k) :
    5 * k ≤ 2 * (2 ^ k + 1) := by
  induction k, hk using Nat.le_induction with
  | base => omega
  | succ m hm ih =>
    have : 4 ≤ 2 ^ m := (by norm_num : 4 = 2 ^ 2) ▸ Nat.pow_le_pow_right (by omega) hm
    have : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ]; ring
    omega

private lemma exponent_two_pow_add_one_le {k : ℕ} (hk : 2 ≤ k) :
    1 - ((2 ^ k + 1 : ℕ) : ℝ) * (9 / (10 * (k : ℝ))) ≤ -(11 / 10 : ℝ) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hpowR : 5 * (k : ℝ) ≤ 2 * ((2 ^ k + 1 : ℕ) : ℝ) := by
    exact_mod_cast five_mul_le_two_mul_two_pow_add_one hk
  have hfrac : (9 / 4 : ℝ) ≤ ((2 ^ k + 1 : ℕ) : ℝ) * (9 / (10 * (k : ℝ))) := by
    rw [show ((2 ^ k + 1 : ℕ) : ℝ) * (9 / (10 * (k : ℝ))) =
        (9 * ((2 ^ k + 1 : ℕ) : ℝ)) / (10 * (k : ℝ)) by ring,
      div_le_div_iff₀ (by positivity : (0 : ℝ) < 4) (by positivity)]
    linarith
  linarith

private lemma norm_genWaringRamanujanSum_le_of_factor_bound {d : ℕ} (c : Fin d → ℕ)
    (k q N m : ℕ) (hm : m ≤ d) (hq : 1 ≤ q) (B : ℝ) (hB : 0 ≤ B)
    (hfactor : ∀ i : Fin d, i.val < m → ∀ a : ℕ, Nat.Coprime a q →
      ‖gaussPowerSum k q ((c i : ℤ) * a)‖ ≤ B) :
    ‖genWaringRamanujanSum c k q N‖ ≤ (q : ℝ) * B ^ m := by
  let S : Finset (Fin d) := Finset.univ.filter fun i : Fin d ↦ i.val < m
  have hS_card : S.card = m := by
    rw [Finset.card_nbij (fun i : Fin d ↦ i.val)
      (fun i hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2) (fun _ _ _ _ h ↦ Fin.ext h)
      (fun n hn ↦ ⟨⟨n, lt_of_lt_of_le (Finset.mem_range.mp hn) hm⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hn⟩, rfl⟩), Finset.card_range]
  have hcard : ((Finset.Icc 1 q).filter (Nat.Coprime · q)).card ≤ q :=
    (Finset.card_filter_le _ _).trans_eq (by rw [Nat.card_Icc]; omega)
  rw [genWaringRamanujanSum_def]
  calc ‖∑ a ∈ (Finset.Icc 1 q).filter (Nat.Coprime · q),
          (∏ i, gaussPowerSum k q ((c i : ℤ) * a)) * stdExp (-((N : ℝ) * a / q))‖
      ≤ ∑ a ∈ (Finset.Icc 1 q).filter (Nat.Coprime · q),
          ‖(∏ i, gaussPowerSum k q ((c i : ℤ) * a)) * stdExp (-((N : ℝ) * a / q))‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _a ∈ (Finset.Icc 1 q).filter (Nat.Coprime · q), B ^ m := by
        refine Finset.sum_le_sum fun a ha ↦ ?_
        have hcop := (Finset.mem_filter.mp ha).2
        rw [norm_mul, norm_stdExp, mul_one, norm_prod, ← Finset.prod_mul_prod_compl S]
        have hcompl : ∏ i ∈ Sᶜ, ‖gaussPowerSum k q ((c i : ℤ) * a)‖ ≤ 1 :=
          Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) (fun i _ ↦ norm_gaussPowerSum_le_one k q _)
        have hS_le : ∏ i ∈ S, ‖gaussPowerSum k q ((c i : ℤ) * a)‖ ≤ B ^ m := by
          have h1 : ∏ i ∈ S, ‖gaussPowerSum k q ((c i : ℤ) * a)‖ ≤ ∏ _i ∈ S, B :=
            Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i hi ↦
              hfactor i (Finset.mem_filter.mp hi).2 a hcop
          simpa [Finset.prod_const, hS_card] using h1
        exact (mul_le_mul_of_nonneg_left hcompl
          (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)).trans (by simpa using hS_le)
    _ ≤ (q : ℝ) * B ^ m := by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (pow_nonneg hB m)

/-- Uniform term bound for generalized Waring--Ramanujan sums: for $k \ge 2$ and $c_{\max} \ge 1$,
there exists $C > 0$ depending only on $k$ and $c_{\max}$ such that for all $d \ge 2^k + 1$,
all $c : \mathrm{Fin}\, d \to \mathbb{N}$ with $1 \le c_i \le c_{\max}$, all $N \in \mathbb{N}$,
and all $q \ge 1$, $|A_c(q, N)| \le C q^{-11/10}$. -/
theorem exists_norm_genWaringRamanujanSum_le {k cMax : ℕ} (hk : 2 ≤ k) (hcMax : 1 ≤ cMax) :
    ∃ C > 0, ∀ {d : ℕ} (c : Fin d → ℕ) (N q : ℕ), 2 ^ k + 1 ≤ d →
      (∀ i, 1 ≤ c i ∧ c i ≤ cMax) → 1 ≤ q →
      ‖genWaringRamanujanSum c k q N‖ ≤ C * (q : ℝ) ^ (-(11 / 10 : ℝ)) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  obtain ⟨C₀, hC₀_pos, hC₀⟩ :=
    exists_norm_gaussPowerSum_le hk (by positivity : (0 : ℝ) < 1 / (10 * k))
  set m : ℕ := 2 ^ k + 1
  set C₁ : ℝ := max C₀ 1
  have hcMax_pos : (0 : ℝ) < cMax := Nat.cast_pos.mpr hcMax
  set B₀ : ℝ := C₁ * (cMax : ℝ) ^ (9 / (10 * (k : ℝ)))
  refine ⟨B₀ ^ m, by positivity, fun {d} c N q hd hc hq ↦ ?_⟩
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hexp_eq : 1 / (10 * (k : ℝ)) - 1 / (k : ℝ) = -(9 / (10 * (k : ℝ))) := by
    field_simp [hk_pos.ne']; ring
  have hfactor : ∀ (i : Fin d) (a : ℕ), Nat.Coprime a q →
      ‖gaussPowerSum k q ((c i : ℤ) * a)‖ ≤ B₀ * (q : ℝ) ^ (-(9 / (10 * (k : ℝ)))) := by
    intro i a hcop
    set g : ℕ := Nat.gcd (c i) q
    have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_right _ hq
    have hg_le : g ≤ cMax := (Nat.gcd_le_left q (hc i).1).trans (hc i).2
    set q' : ℕ := q / g
    have hq'_mul : g * q' = q := Nat.mul_div_cancel' (Nat.gcd_dvd_right (c i) q)
    have hq'_pos : 1 ≤ q' := Nat.div_pos (Nat.le_of_dvd hq (Nat.gcd_dvd_right (c i) q)) hg_pos
    set c' : ℕ := c i / g
    have hc'_mul : g * c' = c i := Nat.mul_div_cancel' (Nat.gcd_dvd_left (c i) q)
    have hcancel : gaussPowerSum k q ((c i : ℤ) * a) = gaussPowerSum k q' ((c' : ℤ) * a) := by
      conv_lhs => rw [← hq'_mul, ← hc'_mul]
      rw [show (((g * c' : ℕ) : ℤ) * a) = (g : ℤ) * ((c' : ℤ) * a) by push_cast; ring]
      exact gaussPowerSum_mul_cancel k hg_pos hq'_pos ((c' : ℤ) * a)
    have hcop_prod : IsCoprime ((c' : ℤ) * a) (q' : ℤ) := by
      have h1 := Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right (c i) hq)
      have hc'q' : Nat.Coprime c' q' := by simpa [g, c', q'] using h1
      have hnat : Nat.Coprime (c' * a) q' :=
        hc'q'.mul_left (hcop.coprime_dvd_right (hq'_mul ▸ dvd_mul_left q' g))
      simpa [Nat.cast_mul] using Nat.isCoprime_iff_coprime.mpr hnat
    have hbound := hC₀ q' ((c' : ℤ) * a) hq'_pos hcop_prod
    rw [← hcancel, hexp_eq] at hbound
    have hq'_ge : (q : ℝ) / (cMax : ℝ) ≤ (q' : ℝ) := by
      rw [div_le_iff₀ hcMax_pos]
      exact_mod_cast (by calc q = q' * g := hq'_mul.symm.trans (mul_comm g q')
        _ ≤ q' * cMax := Nat.mul_le_mul_left q' hg_le)
    have hrpow_le : (q' : ℝ) ^ (-(9 / (10 * (k : ℝ)))) ≤
        ((q : ℝ) / (cMax : ℝ)) ^ (-(9 / (10 * (k : ℝ)))) :=
      Real.rpow_le_rpow_of_nonpos (div_pos hq_pos hcMax_pos) hq'_ge (neg_nonpos.mpr (by positivity))
    have hdiv_rpow : ((q : ℝ) / (cMax : ℝ)) ^ (-(9 / (10 * (k : ℝ)))) =
        (cMax : ℝ) ^ (9 / (10 * (k : ℝ))) * (q : ℝ) ^ (-(9 / (10 * (k : ℝ)))) := by
      rw [Real.div_rpow hq_pos.le hcMax_pos.le, div_eq_mul_inv,
        Real.rpow_neg hcMax_pos.le, inv_inv, mul_comm]
    calc ‖gaussPowerSum k q ((c i : ℤ) * a)‖
        ≤ C₀ * (q' : ℝ) ^ (-(9 / (10 * (k : ℝ)))) := hbound
      _ ≤ C₁ * (q' : ℝ) ^ (-(9 / (10 * (k : ℝ)))) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      _ ≤ C₁ * ((cMax : ℝ) ^ (9 / (10 * (k : ℝ))) * (q : ℝ) ^ (-(9 / (10 * (k : ℝ))))) := by
          rw [← hdiv_rpow]; exact mul_le_mul_of_nonneg_left hrpow_le (by positivity)
      _ = B₀ * (q : ℝ) ^ (-(9 / (10 * (k : ℝ)))) := by dsimp [B₀]; ring
  have hmain := norm_genWaringRamanujanSum_le_of_factor_bound c k q N m hd hq
    (B₀ * (q : ℝ) ^ (-(9 / (10 * (k : ℝ))))) (by positivity) (fun i _ a hcop ↦ hfactor i a hcop)
  rw [mul_pow, ← Real.rpow_natCast ((q : ℝ) ^ _), ← Real.rpow_mul hq_pos.le] at hmain
  calc ‖genWaringRamanujanSum c k q N‖
      ≤ (q : ℝ) * (B₀ ^ m * (q : ℝ) ^ (-(9 / (10 * (k : ℝ))) * (m : ℝ))) := hmain
    _ = B₀ ^ m * (q : ℝ) ^ (1 - (m : ℝ) * (9 / (10 * (k : ℝ)))) := by
        rw [show (q : ℝ) * (B₀ ^ m * (q : ℝ) ^ (-(9 / (10 * (k : ℝ))) * (m : ℝ))) =
            B₀ ^ m * ((q : ℝ) ^ (1 : ℝ) * (q : ℝ) ^ (-(9 / (10 * (k : ℝ))) * (m : ℝ))) by
          rw [Real.rpow_one]; ring, ← Real.rpow_add hq_pos]
        congr 2; ring
    _ ≤ B₀ ^ m * (q : ℝ) ^ (-(11 / 10 : ℝ)) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hq1 (exponent_two_pow_add_one_le hk)) (by positivity)

/-- Absolute summability of the generalized Waring singular series for $k \ge 2$,
$d \ge 2^k + 1$, and positive coefficients $c_i \ge 1$. -/
theorem summable_norm_genWaringRamanujanSum {d k : ℕ} {c : Fin d → ℕ} (hk : 2 ≤ k)
    (hd : 2 ^ k + 1 ≤ d) (hc : ∀ i, 1 ≤ c i) (N : ℕ) :
    Summable fun q : ℕ ↦ ‖genWaringRamanujanSum c k q N‖ := by
  let cMax : ℕ := Finset.univ.sup c + 1
  have hc_bdd : ∀ i, 1 ≤ c i ∧ c i ≤ cMax := fun i ↦
    ⟨hc i, (Finset.le_sup (Finset.mem_univ i)).trans (Nat.le_succ _)⟩
  obtain ⟨C, hC_pos, hC⟩ := exists_norm_genWaringRamanujanSum_le hk (by omega : 1 ≤ cMax)
  have hps : Summable fun q : ℕ ↦ C * (q : ℝ) ^ (-(11 / 10 : ℝ)) := by
    have h1 : Summable fun q : ℕ ↦ ((q : ℝ) ^ (11 / 10 : ℝ))⁻¹ :=
      Real.summable_nat_rpow_inv.mpr (by norm_num)
    exact (h1.mul_left C).congr fun q ↦ by rw [Real.rpow_neg (Nat.cast_nonneg q)]
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun q ↦ ?_) hps
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  · exact hC c N q hd hc_bdd (Nat.pos_of_ne_zero hq)

/-- Summability of the generalized Waring singular series for $k \ge 2$, $d \ge 2^k + 1$,
and positive coefficients $c_i \ge 1$. -/
theorem summable_genWaringRamanujanSum {d k : ℕ} {c : Fin d → ℕ} (hk : 2 ≤ k)
    (hd : 2 ^ k + 1 ≤ d) (hc : ∀ i, 1 ≤ c i) (N : ℕ) :
    Summable fun q : ℕ ↦ genWaringRamanujanSum c k q N :=
  (summable_norm_genWaringRamanujanSum hk hd hc N).of_norm

/-- The generalized Waring singular series is real (its imaginary part vanishes). -/
theorem genWaringSingularSeries_im_eq_zero {d : ℕ} (c : Fin d → ℕ) (k N : ℕ) :
    (genWaringSingularSeries c k N).im = 0 := by
  by_cases hsum : Summable fun q : ℕ ↦ genWaringRamanujanSum c k q N
  · rw [genWaringSingularSeries_def, Complex.im_tsum hsum]
    simp [genWaringRamanujanSum_im_eq_zero]
  · rw [genWaringSingularSeries_def, tsum_eq_zero_of_not_summable hsum, Complex.zero_im]

/-- The standard Waring singular series is real (its imaginary part vanishes). -/
theorem waringSingularSeries_im_eq_zero (d k N : ℕ) :
    (waringSingularSeries d k N).im = 0 :=
  genWaringSingularSeries_im_eq_zero _ k N

private lemma tsum_nat_add_rpow_neg_le {α : ℝ} (hα : 0 < α) (Q : ℕ) (hQ : 1 ≤ Q) :
    ∑' n : ℕ, ((Q + 1 + n : ℕ) : ℝ) ^ (-(1 + α)) ≤ (1 / α) * (Q : ℝ) ^ (-α) := by
  have hQ_pos : (0 : ℝ) < Q := Nat.cast_pos.mpr hQ
  have hstep : ∀ n : ℕ, ((Q + 1 + n : ℕ) : ℝ) ^ (-(1 + α)) ≤
      (1 / α) * (((Q + n : ℕ) : ℝ) ^ (-α) - ((Q + 1 + n : ℕ) : ℝ) ^ (-α)) := by
    intro n
    have ha_pos : (0 : ℝ) < (Q + n : ℕ) := Nat.cast_pos.mpr (by omega)
    have hdiff : ((Q + 1 + n : ℕ) : ℝ) - ((Q + n : ℕ) : ℝ) = 1 := by push_cast; ring
    have hderiv : ∀ x ∈ Set.Icc ((Q + n : ℕ) : ℝ) ((Q + 1 + n : ℕ) : ℝ),
        HasDerivAt (fun t : ℝ ↦ -(1 / α) * t ^ (-α)) (x ^ (-(1 + α))) x := fun x hx ↦ by
      have hx_pos : 0 < x := lt_of_lt_of_le ha_pos hx.1
      have hd := (Real.hasDerivAt_rpow_const (Or.inl hx_pos.ne') (p := -α)).const_mul (-(1 / α))
      convert hd using 1
      rw [show -α - 1 = -(1 + α) by ring]
      field_simp [hα.ne']
    obtain ⟨ξ, hξ, hmvt⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ -(1 / α) * t ^ (-α))
      (fun x ↦ x ^ (-(1 + α))) (by push_cast; linarith)
      (fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ hderiv x ⟨hx.1.le, hx.2.le⟩)
    rw [hdiff, div_one] at hmvt
    have hmono : ((Q + 1 + n : ℕ) : ℝ) ^ (-(1 + α)) ≤ ξ ^ (-(1 + α)) :=
      Real.rpow_le_rpow_of_nonpos (lt_trans ha_pos hξ.1) hξ.2.le (by linarith)
    linarith
  have hsum_lhs : Summable fun n : ℕ ↦ ((Q + 1 + n : ℕ) : ℝ) ^ (-(1 + α)) := by
    have h1 : Summable fun m : ℕ ↦ ((m : ℝ) ^ (1 + α))⁻¹ :=
      Real.summable_nat_rpow_inv.mpr (by linarith)
    exact ((summable_nat_add_iff (Q + 1)).mpr h1).congr fun n ↦ by
      rw [Real.rpow_neg (Nat.cast_nonneg _), add_comm n (Q + 1)]
  have htel : Filter.Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N,
      (1 / α) * (((Q + n : ℕ) : ℝ) ^ (-α) - ((Q + 1 + n : ℕ) : ℝ) ^ (-α)))
      Filter.atTop (nhds ((1 / α) * (Q : ℝ) ^ (-α))) := by
    have hsimp : ∀ N : ℕ, ∑ n ∈ Finset.range N,
        (1 / α) * (((Q + n : ℕ) : ℝ) ^ (-α) - ((Q + 1 + n : ℕ) : ℝ) ^ (-α)) =
        (1 / α) * ((Q : ℝ) ^ (-α) - ((Q + N : ℕ) : ℝ) ^ (-α)) := fun N ↦ by
      rw [← Finset.mul_sum]; congr 1
      induction N with
      | zero => simp
      | succ N ih => rw [Finset.sum_range_succ, ih, show Q + 1 + N = Q + (N + 1) by omega]; ring
    simp_rw [hsimp]
    have hzero : Filter.Tendsto (fun N : ℕ ↦ ((Q + N : ℕ) : ℝ) ^ (-α)) Filter.atTop (nhds 0) := by
      have hnat : Filter.Tendsto (fun N : ℕ ↦ ((Q + N : ℕ) : ℝ)) Filter.atTop Filter.atTop :=
        Filter.tendsto_atTop_mono (fun N ↦ by exact_mod_cast Nat.le_add_left N Q)
          tendsto_natCast_atTop_atTop
      exact (tendsto_rpow_neg_atTop hα).comp hnat
    simpa using (tendsto_const_nhds.sub hzero).const_mul (1 / α)
  exact le_of_tendsto_of_tendsto hsum_lhs.hasSum.tendsto_sum_nat htel
    (Filter.Eventually.of_forall fun N ↦ Finset.sum_le_sum fun n _ ↦ hstep n)

/-- Quantitative truncation tail bound for the generalized Waring singular series: for $k \ge 2$
and $c_{\max} \ge 1$, there exists $C > 0$ depending only on $k$ and $c_{\max}$ such that for all
$d \ge 2^k + 1$, $1 \le c_i \le c_{\max}$, $N \in \mathbb{N}$, and $Q \ge 1$,
$|\mathfrak{S}_c(N) - \sum_{q=1}^Q A_c(q, N)| \le C Q^{-1/10}$. -/
theorem exists_genWaringSingularSeries_tail_le {k cMax : ℕ} (hk : 2 ≤ k) (hcMax : 1 ≤ cMax) :
    ∃ C > 0, ∀ {d : ℕ} (c : Fin d → ℕ) (N Q : ℕ), 2 ^ k + 1 ≤ d →
      (∀ i, 1 ≤ c i ∧ c i ≤ cMax) → 1 ≤ Q →
      ‖genWaringSingularSeries c k N - ∑ q ∈ Finset.Icc 1 Q, genWaringRamanujanSum c k q N‖ ≤
        C * (Q : ℝ) ^ (-(1 / 10 : ℝ)) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_norm_genWaringRamanujanSum_le hk hcMax
  refine ⟨10 * C₀, by positivity, fun {d} c N Q hd hc hQ ↦ ?_⟩
  have hsum := summable_genWaringRamanujanSum hk hd (fun i ↦ (hc i).1) N
  have hsum_norm := summable_norm_genWaringRamanujanSum hk hd (fun i ↦ (hc i).1) N
  have hsplit := (hsum.sum_add_tsum_nat_add (Q + 1)).symm
  have hrange : ∑ q ∈ Finset.range (Q + 1), genWaringRamanujanSum c k q N =
      ∑ q ∈ Finset.Icc 1 Q, genWaringRamanujanSum c k q N := by
    rw [Finset.sum_range_succ', genWaringRamanujanSum_zero_mod, add_zero]
    refine Finset.sum_nbij (fun a ↦ a + 1)
      (fun a ha ↦ Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp ha; omega⟩)
      (fun a₁ _ a₂ _ h ↦ by dsimp at h; omega)
      (fun b hb ↦ ⟨b - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hb; omega),
        by have := Finset.mem_Icc.mp hb; dsimp; omega⟩)
      (fun _ _ ↦ rfl)
  rw [genWaringSingularSeries_def, hsplit, hrange, add_sub_cancel_left]
  have hsum_rpow : Summable fun n : ℕ ↦ C₀ * ((Q + 1 + n : ℕ) : ℝ) ^ (-(11 / 10 : ℝ)) := by
    have h1 : Summable fun m : ℕ ↦ ((m : ℝ) ^ (11 / 10 : ℝ))⁻¹ :=
      Real.summable_nat_rpow_inv.mpr (by norm_num)
    exact (((summable_nat_add_iff (Q + 1)).mpr h1).mul_left C₀).congr fun n ↦ by
      rw [Real.rpow_neg (Nat.cast_nonneg _), add_comm n (Q + 1)]
  have htail := tsum_nat_add_rpow_neg_le (by norm_num : (0 : ℝ) < 1 / 10) Q hQ
  rw [show -(1 + (1 / 10 : ℝ)) = -(11 / 10 : ℝ) by norm_num,
    show (1 / (1 / 10 : ℝ)) = (10 : ℝ) by norm_num] at htail
  calc ‖∑' n : ℕ, genWaringRamanujanSum c k (n + (Q + 1)) N‖
      ≤ ∑' n : ℕ, ‖genWaringRamanujanSum c k (n + (Q + 1)) N‖ :=
        norm_tsum_le_tsum_norm ((summable_nat_add_iff (Q + 1)).mpr hsum_norm)
    _ ≤ ∑' n : ℕ, C₀ * ((Q + 1 + n : ℕ) : ℝ) ^ (-(11 / 10 : ℝ)) :=
        Summable.tsum_le_tsum
          (fun n ↦ by rw [add_comm (Q + 1) n]; exact hC₀ c N (n + (Q + 1)) hd hc (by omega))
          ((summable_nat_add_iff (Q + 1)).mpr hsum_norm) hsum_rpow
    _ = C₀ * ∑' n : ℕ, ((Q + 1 + n : ℕ) : ℝ) ^ (-(11 / 10 : ℝ)) := tsum_mul_left
    _ ≤ C₀ * (10 * (Q : ℝ) ^ (-(1 / 10 : ℝ))) := mul_le_mul_of_nonneg_left htail hC₀_pos.le
    _ = 10 * C₀ * (Q : ℝ) ^ (-(1 / 10 : ℝ)) := by ring

/-- Uniform dimension-free upper bound for the generalized Waring singular series: for $k \ge 2$
and $c_{\max} \ge 1$, there exists $A > 0$ depending only on $k$ and $c_{\max}$ such that
$|\mathfrak{S}_c(N)| \le A$ for all $d \ge 2^k + 1$, $1 \le c_i \le c_{\max}$,
and $N \in \mathbb{N}$. -/
theorem exists_genWaringSingularSeries_upper_bound {k cMax : ℕ} (hk : 2 ≤ k)
    (hcMax : 1 ≤ cMax) :
    ∃ A > 0, ∀ {d : ℕ} (c : Fin d → ℕ) (N : ℕ), 2 ^ k + 1 ≤ d →
      (∀ i, 1 ≤ c i ∧ c i ≤ cMax) → ‖genWaringSingularSeries c k N‖ ≤ A := by
  obtain ⟨C, hC_pos, hC⟩ := exists_genWaringSingularSeries_tail_le hk hcMax
  refine ⟨1 + C, by positivity, fun {d} c N hd hc ↦ ?_⟩
  have h1 := hC c N 1 hd hc le_rfl
  simp only [Finset.Icc_self, Finset.sum_singleton, genWaringRamanujanSum_one, Nat.cast_one,
    Real.one_rpow, mul_one] at h1
  calc ‖genWaringSingularSeries c k N‖
      = ‖1 + (genWaringSingularSeries c k N - 1)‖ := by ring_nf
    _ ≤ ‖(1 : ℂ)‖ + ‖genWaringSingularSeries c k N - 1‖ := norm_add_le _ _
    _ ≤ 1 + C := by rw [norm_one]; linarith

/-- Uniform dimension-free real-part upper bound for the standard Waring singular series. -/
theorem waringSingularSeries_re_le {k : ℕ} (hk : 2 ≤ k) :
    ∃ A > 0, ∀ (d N : ℕ), 2 ^ k + 1 ≤ d → (waringSingularSeries d k N).re ≤ A := by
  obtain ⟨A, hA_pos, hA⟩ := exists_genWaringSingularSeries_upper_bound hk le_rfl
  refine ⟨A, hA_pos, fun d N hd ↦ ?_⟩
  exact (Complex.re_le_norm _).trans (hA (fun _ : Fin d ↦ 1) N hd (fun _ ↦ ⟨le_rfl, le_rfl⟩))

/-! ### 3. Partial-sum congruence count identity, Euler product, and prime-tail bound -/

private lemma sum_stdAddChar_zmod_eq_ite {q : ℕ} [NeZero q] (z : ZMod q) :
    (∑ b : ZMod q, (ZMod.stdAddChar (b * z) : ℂ)) = if z = 0 then (q : ℂ) else 0 := by
  by_cases hz : z = 0
  · subst hz; simp
  · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hz h))]
    have hne : (ZMod.stdAddChar (N := q)).mulShift z ≠ 1 := by
      intro h1
      have hval := congrArg (fun ψ : AddChar (ZMod q) ℂ ↦ ψ 1) h1
      simp only [AddChar.mulShift_apply, one_apply] at hval
      rw [mul_one, ← (ZMod.stdAddChar (N := q)).map_zero_eq_one] at hval
      exact hz (ZMod.injective_stdAddChar hval)
    simpa [AddChar.mulShift_apply, mul_comm] using AddChar.sum_eq_zero_of_ne_one hne

private lemma modSolCount_eq_sum_zmod {d : ℕ} (c : Fin d → ℕ) (k q N : ℕ) [NeZero q] :
    (genWaringModSolCount c k q N : ℂ) =
      (q : ℂ) ^ d * (q : ℂ)⁻¹ *
        ∑ b : ZMod q, (∏ i : Fin d, gaussPowerSum k q ((c i : ℤ) * (b.val : ℤ))) *
          (ZMod.stdAddChar (-(b * (N : ZMod q))) : ℂ) := by
  have hq0 : q ≠ 0 := NeZero.ne q
  have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq0
  have hcard : (genWaringModSolCount c k q N : ℂ) =
      ∑ x : Fin d → ZMod q,
        if ∑ i, (c i : ZMod q) * x i ^ k - (N : ZMod q) = 0 then (1 : ℂ) else 0 := by
    rw [genWaringModSolCount_def, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases h : ∑ i, (c i : ZMod q) * x i ^ k = (N : ZMod q)
    · simp [h]
    · simp [h, sub_eq_zero]
  rw [hcard]
  have hstep1 :
      (∑ x : Fin d → ZMod q,
          if ∑ i, (c i : ZMod q) * x i ^ k - (N : ZMod q) = 0 then (1 : ℂ) else 0) =
      (q : ℂ)⁻¹ * ∑ b : ZMod q,
        (∑ x : Fin d → ZMod q,
          (ZMod.stdAddChar (b * (∑ i, (c i : ZMod q) * x i ^ k - (N : ZMod q))) : ℂ)) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [sum_stdAddChar_zmod_eq_ite]
    split_ifs <;> simp [hqC]
  rw [hstep1]
  have hstep2 : ∀ b : ZMod q,
      (∑ x : Fin d → ZMod q,
          (ZMod.stdAddChar (b * (∑ i, (c i : ZMod q) * x i ^ k - (N : ZMod q))) : ℂ)) =
      (q : ℂ) ^ d * (∏ i : Fin d, gaussPowerSum k q ((c i : ℤ) * (b.val : ℤ))) *
        (ZMod.stdAddChar (-(b * (N : ZMod q))) : ℂ) := by
    intro b
    have hadd_sum : ∀ (s : Finset (Fin d)) (g : Fin d → ZMod q),
        (ZMod.stdAddChar (∑ i ∈ s, g i) : ℂ) = ∏ i ∈ s, (ZMod.stdAddChar (g i) : ℂ) := by
      intro s g
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert i s hi ih =>
        rw [Finset.sum_insert hi, Finset.prod_insert hi, AddChar.map_add_eq_mul, ih]
    have hprod_sum :
        (∑ x : Fin d → ZMod q,
            (ZMod.stdAddChar (b * (∑ i, (c i : ZMod q) * x i ^ k - (N : ZMod q))) : ℂ)) =
        (∑ x : Fin d → ZMod q,
            ∏ i : Fin d, (ZMod.stdAddChar (b * ((c i : ZMod q) * x i ^ k)) : ℂ)) *
          (ZMod.stdAddChar (-(b * (N : ZMod q))) : ℂ) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [mul_sub, sub_eq_add_neg, AddChar.map_add_eq_mul, Finset.mul_sum, hadd_sum]
    rw [hprod_sum, ← Fintype.prod_sum
      (fun i (r : ZMod q) ↦ (ZMod.stdAddChar (b * ((c i : ZMod q) * r ^ k)) : ℂ))]
    congr 1
    rw [show (q : ℂ) ^ d = ∏ _i : Fin d, (q : ℂ) by simp, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [gaussPowerSum_def, ← mul_assoc, mul_inv_cancel₀ hqC, one_mul, completeModSum_eq_sum_zmod]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    congr 1
    rw [Int.cast_mul, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val]
    ring
  simp_rw [hstep2, mul_assoc]
  rw [← Finset.mul_sum]
  ring

/-- Partial-sum congruence count identity: for every prime $p$, $d \ge 1$, and $H \in \mathbb{N}$,
$\sum_{h=0}^H A_c(p^h, N) = M_c(p^H, N) / (p^H)^{d - 1}$. -/
theorem sum_genWaringRamanujanSum_prime_pow_eq_modSolCount {d : ℕ} (c : Fin d → ℕ)
    {k p : ℕ} (hp : p.Prime) (hd : 1 ≤ d) (N H : ℕ) [NeZero (p ^ H)] :
    (∑ h ∈ Finset.range (H + 1), genWaringRamanujanSum c k (p ^ h) N) =
      ((genWaringModSolCount c k (p ^ H) N : ℝ) / ((p ^ H : ℕ) : ℝ) ^ (d - 1) : ℂ) := by
  have hpH_pos : 1 ≤ p ^ H := Nat.one_le_pow H p hp.pos
  have hpH_C : ((p ^ H : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpow_d : ((p ^ H : ℕ) : ℂ) ^ d * ((p ^ H : ℕ) : ℂ)⁻¹ = ((p ^ H : ℕ) : ℂ) ^ (d - 1) := by
    rw [← pow_sub_one_mul (by omega : d ≠ 0), mul_assoc, mul_inv_cancel₀ hpH_C, mul_one]
  have hmod := modSolCount_eq_sum_zmod c k (p ^ H) N
  rw [hpow_d] at hmod
  suffices hsum :
      (∑ h ∈ Finset.range (H + 1), genWaringRamanujanSum c k (p ^ h) N) =
      ∑ b : ZMod (p ^ H), (∏ i : Fin d, gaussPowerSum k (p ^ H) ((c i : ℤ) * (b.val : ℤ))) *
        (ZMod.stdAddChar (-(b * (N : ZMod (p ^ H)))) : ℂ) by
    rw [hsum]
    have hrhs : ((genWaringModSolCount c k (p ^ H) N : ℝ) / ((p ^ H : ℕ) : ℝ) ^ (d - 1) : ℂ) =
        (genWaringModSolCount c k (p ^ H) N : ℂ) / ((p ^ H : ℕ) : ℂ) ^ (d - 1) := by
      push_cast; rfl
    rw [hrhs, hmod, mul_div_cancel_left₀ _ (pow_ne_zero _ hpH_C)]
  let f : ZMod (p ^ H) → ℂ := fun b ↦
    (∏ i : Fin d, gaussPowerSum k (p ^ H) ((c i : ℤ) * (b.val : ℤ))) *
      (ZMod.stdAddChar (-(b * (N : ZMod (p ^ H)))) : ℂ)
  let Φ : (h : ℕ) → ℕ → ZMod (p ^ H) := fun h a ↦ ((p ^ (H - h) * a : ℕ) : ZMod (p ^ H))
  have hpart :
      (∑ h ∈ Finset.range (H + 1),
          ∑ a ∈ (Finset.Icc 1 (p ^ h)).filter (Nat.Coprime · (p ^ h)), f (Φ h a)) =
      ∑ b : ZMod (p ^ H), f b := by
    rw [show (∑ h ∈ Finset.range (H + 1),
          ∑ a ∈ (Finset.Icc 1 (p ^ h)).filter (Nat.Coprime · (p ^ h)), f (Φ h a)) =
        ∑ x ∈ (Finset.range (H + 1)).sigma
          (fun h ↦ (Finset.Icc 1 (p ^ h)).filter (Nat.Coprime · (p ^ h))), f (Φ x.1 x.2) by
      rw [Finset.sum_sigma']]
    refine Finset.sum_nbij (fun x : Σ h : ℕ, ℕ ↦ Φ x.1 x.2)
      (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ (fun _ _ ↦ rfl)
    · intro x₁ hx₁ x₂ hx₂ heq
      rw [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range, Finset.mem_filter,
        Finset.mem_Icc] at hx₁ hx₂
      have heq_mod : p ^ (H - x₁.1) * x₁.2 ≡ p ^ (H - x₂.1) * x₂.2 [MOD p ^ H] :=
        (ZMod.natCast_eq_natCast_iff _ _ _).mp heq
      have hgcd₁ : Nat.gcd (p ^ (H - x₁.1) * x₁.2) (p ^ H) = p ^ (H - x₁.1) := by
        rw [show p ^ H = p ^ (H - x₁.1) * p ^ x₁.1 by rw [← pow_add, Nat.sub_add_cancel (by omega)],
          Nat.gcd_mul_left, hx₁.2.2.gcd_eq_one, mul_one]
      have hgcd₂ : Nat.gcd (p ^ (H - x₂.1) * x₂.2) (p ^ H) = p ^ (H - x₂.1) := by
        rw [show p ^ H = p ^ (H - x₂.1) * p ^ x₂.1 by rw [← pow_add, Nat.sub_add_cancel (by omega)],
          Nat.gcd_mul_left, hx₂.2.2.gcd_eq_one, mul_one]
      have hgcd_eq : p ^ (H - x₁.1) = p ^ (H - x₂.1) := by
        rw [← hgcd₁, ← hgcd₂, Nat.ModEq.gcd_eq heq_mod]
      have hh_eq : x₁.1 = x₂.1 := by
        have hsub_eq := Nat.pow_right_injective hp.two_le hgcd_eq
        omega
      rcases x₁ with ⟨h₁, a₁⟩; rcases x₂ with ⟨h₂, a₂⟩; dsimp at hh_eq; subst hh_eq
      have hdvd : ((p ^ H : ℕ) : ℤ) ∣
          ((p ^ (H - h₁) * a₁ : ℕ) : ℤ) - ((p ^ (H - h₁) * a₂ : ℕ) : ℤ) := by
        have hZ := (Int.natCast_modEq_iff.mpr heq_mod).symm
        simpa [sub_eq_add_neg] using Int.modEq_iff_dvd.mp hZ
      have hdvd' : ((p ^ h₁ : ℕ) : ℤ) ∣ (a₁ : ℤ) - (a₂ : ℤ) := by
        have hlt : h₁ ≤ H := Nat.lt_succ_iff.mp hx₁.1
        have hmul : ((p ^ (H - h₁) : ℕ) : ℤ) * ((p ^ h₁ : ℕ) : ℤ) = ((p ^ H : ℕ) : ℤ) := by
          exact_mod_cast (by rw [← pow_add, Nat.sub_add_cancel hlt] :
            p ^ (H - h₁) * p ^ h₁ = p ^ H)
        rw [← hmul] at hdvd
        push_cast at hdvd
        rw [← mul_sub] at hdvd
        have hpos : ((p ^ (H - h₁) : ℕ) : ℤ) ≠ 0 := by
          exact_mod_cast (pow_ne_zero (H - h₁) hp.ne_zero)
        exact Int.dvd_of_mul_dvd_mul_left hpos hdvd
      have ha_mod : a₁ ≡ a₂ [MOD p ^ h₁] :=
        Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr hdvd').symm
      have ha₁_le : a₁ ≤ p ^ h₁ := hx₁.2.1.2
      have ha₂_le : a₂ ≤ p ^ h₁ := hx₂.2.1.2
      have ha₁_pos : 1 ≤ a₁ := hx₁.2.1.1
      have ha₂_pos : 1 ≤ a₂ := hx₂.2.1.1
      have ha_eq : a₁ = a₂ := by
        by_cases h1 : a₁ = p ^ h₁ <;> by_cases h2 : a₂ = p ^ h₁
        · omega
        · rw [h1, Nat.ModEq, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at ha_mod; omega
        · rw [h2, Nat.ModEq, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at ha_mod; omega
        · rw [Nat.ModEq, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at ha_mod
          exact ha_mod
      subst ha_eq; rfl
    · intro b _
      set m : ℕ := if b.val = 0 then p ^ H else b.val
      have hm_pos : 1 ≤ m := by dsimp [m]; split_ifs with h0 <;> omega
      have hm_le : m ≤ p ^ H := by
        dsimp [m]; split_ifs with h0
        · exact le_rfl
        · exact (ZMod.val_lt b).le
      have hm_cast : (m : ZMod (p ^ H)) = b := by
        dsimp [m]; split_ifs with h0
        · rw [ZMod.natCast_self]; exact (ZMod.val_eq_zero b).mp h0 |>.symm
        · exact ZMod.natCast_zmod_val b
      set g : ℕ := Nat.gcd m (p ^ H)
      obtain ⟨e, he_le, hg_eq⟩ := (Nat.dvd_prime_pow hp).mp (Nat.gcd_dvd_right m (p ^ H))
      set h : ℕ := H - e
      set a : ℕ := m / g
      have ha_mul : g * a = m := Nat.mul_div_cancel' (Nat.gcd_dvd_left m (p ^ H))
      have ha_pos : 1 ≤ a := Nat.div_pos (Nat.le_of_dvd hm_pos (Nat.gcd_dvd_left m (p ^ H)))
        (Nat.gcd_pos_of_pos_right m hpH_pos)
      have ha_le : a ≤ p ^ h := Nat.le_of_mul_le_mul_left
        (by rw [ha_mul, hg_eq, ← pow_add, show e + h = H by omega]; exact hm_le)
        (Nat.gcd_pos_of_pos_right m hpH_pos)
      have ha_cop : Nat.Coprime a (p ^ h) := by
        have h1 := Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right m hpH_pos)
        have hdiv : p ^ H / g = p ^ h := by
          dsimp [g]
          rw [hg_eq, show p ^ H = p ^ e * p ^ h by rw [← pow_add, show e + h = H by omega],
            Nat.mul_div_cancel_left _ (pow_pos hp.pos e)]
        simpa [g, a, hdiv] using h1
      exact ⟨⟨h, a⟩, by
        rw [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range, Finset.mem_filter, Finset.mem_Icc]
        exact ⟨Nat.lt_succ_of_le (Nat.sub_le H e), ⟨ha_pos, ha_le⟩, ha_cop⟩,
        by dsimp [Φ]; rw [show H - h = e by omega, ← hg_eq, ha_mul, hm_cast]⟩
  rw [← hpart]
  refine Finset.sum_congr rfl fun h hh ↦ ?_
  have hh_le : h ≤ H := Nat.lt_succ_iff.mp (Finset.mem_range.mp hh)
  rw [genWaringRamanujanSum_def]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  dsimp only [f, Φ]
  have hmul_pow : p ^ (H - h) * p ^ h = p ^ H := by rw [← pow_add, Nat.sub_add_cancel hh_le]
  have hval_mod : ((((p ^ (H - h) * a : ℕ) : ZMod (p ^ H)).val : ℤ)) ≡
      ((p ^ (H - h) : ℕ) : ℤ) * (a : ℤ) [ZMOD ((p ^ H : ℕ) : ℤ)] := by
    rw [← ZMod.intCast_eq_intCast_iff]; simp
  have hprod_eq :
      (∏ i : Fin d, gaussPowerSum k (p ^ H) ((c i : ℤ) * ((((p ^ (H - h) * a : ℕ) :
          ZMod (p ^ H)).val : ℤ)))) =
      ∏ i : Fin d, gaussPowerSum k (p ^ h) ((c i : ℤ) * (a : ℤ)) := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [gaussPowerSum_congr ((Int.ModEq.refl _).mul hval_mod),
      show (c i : ℤ) * (((p ^ (H - h) : ℕ) : ℤ) * (a : ℤ)) =
        ((p ^ (H - h) : ℕ) : ℤ) * ((c i : ℤ) * (a : ℤ)) by ring,
      ← hmul_pow]
    exact gaussPowerSum_mul_cancel k (Nat.one_le_pow _ p hp.pos) (Nat.one_le_pow _ p hp.pos) _
  have hexp_eq :
      (ZMod.stdAddChar (-(((p ^ (H - h) * a : ℕ) : ZMod (p ^ H)) * (N : ZMod (p ^ H)))) : ℂ) =
      stdExp (-((N : ℝ) * (a : ℝ) / ((p ^ h : ℕ) : ℝ))) := by
    have hpHh_R : ((p ^ (H - h) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero _ hp.ne_zero)
    have hph_R : ((p ^ h : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero _ hp.ne_zero)
    have hmul_R : ((p ^ (H - h) : ℕ) : ℝ) * ((p ^ h : ℕ) : ℝ) = ((p ^ H : ℕ) : ℝ) := by
      exact_mod_cast hmul_pow
    rw [show -((N : ℝ) * (a : ℝ) / ((p ^ h : ℕ) : ℝ)) =
        (((-(N * (p ^ (H - h) * a) : ℤ) : ℤ) : ℝ) / ((p ^ H : ℕ) : ℝ)) by
      rw [← hmul_R]; push_cast
      rw [neg_div]
      congr 1
      have hdiv : ((N : ℝ) * (a : ℝ)) / ((p : ℝ) ^ h) =
          ((p : ℝ) ^ (H - h) * ((N : ℝ) * (a : ℝ))) / ((p : ℝ) ^ (H - h) * (p : ℝ) ^ h) :=
        (mul_div_mul_left _ _ (by exact_mod_cast hpHh_R)).symm
      rw [hdiv]; ring_nf, stdExp_div_eq_stdAddChar]
    congr 1; push_cast; ring
  rw [hprod_eq, hexp_eq]

/-- Summability of the prime-power terms defining the generalized Waring local factor at a prime
$p$, for $k \ge 2$, $d \ge 2^k + 1$, and positive coefficients $c_i \ge 1$. -/
theorem summable_genWaringRamanujanSum_prime_pow {d k p : ℕ} {c : Fin d → ℕ}
    (hp : p.Prime) (hk : 2 ≤ k) (hd : 2 ^ k + 1 ≤ d) (hc : ∀ i, 1 ≤ c i) (N : ℕ) :
    Summable fun h : ℕ ↦ genWaringRamanujanSum c k (p ^ h) N :=
  (summable_genWaringRamanujanSum hk hd hc N).comp_injective (Nat.pow_right_injective hp.two_le)

/-- The generalized Waring local factor is real (its imaginary part vanishes). -/
theorem genWaringLocalFactor_im_eq_zero {d : ℕ} (c : Fin d → ℕ) (k p N : ℕ) :
    (genWaringLocalFactor c k p N).im = 0 := by
  by_cases hsum : Summable fun h : ℕ ↦ genWaringRamanujanSum c k (p ^ h) N
  · rw [genWaringLocalFactor_def, Complex.im_tsum hsum]
    simp [genWaringRamanujanSum_im_eq_zero]
  · rw [genWaringLocalFactor_def, tsum_eq_zero_of_not_summable hsum, Complex.zero_im]

/-- Convergence of the normalized prime-power modular solution counts
$M_c(p^H, N) / (p^H)^{d - 1}$ to the real part of the local factor $\chi_N(p)$ as $H \to \infty$. -/
theorem tendsto_modSolCount_div_pow_genWaringLocalFactor {d k p : ℕ} {c : Fin d → ℕ}
    (hp : p.Prime) (hk : 2 ≤ k) (hd : 2 ^ k + 1 ≤ d) (hc : ∀ i, 1 ≤ c i) (N : ℕ) :
    Filter.Tendsto
      (fun H : ℕ ↦
        have : NeZero (p ^ H) := ⟨pow_ne_zero H hp.ne_zero⟩
        (genWaringModSolCount c k (p ^ H) N : ℝ) / ((p ^ H : ℕ) : ℝ) ^ (d - 1))
      Filter.atTop (nhds (genWaringLocalFactor c k p N).re) := by
  have hd1 : 1 ≤ d := by
    have : 1 ≤ 2 ^ k + 1 := Nat.le_add_left 1 (2 ^ k)
    omega
  have hsum := summable_genWaringRamanujanSum_prime_pow hp hk hd hc N
  have htend : Filter.Tendsto
      (fun H : ℕ ↦ (∑ h ∈ Finset.range (H + 1), genWaringRamanujanSum c k (p ^ h) N).re)
      Filter.atTop (nhds (genWaringLocalFactor c k p N).re) := by
    rw [genWaringLocalFactor_def]
    exact (Complex.continuous_re.continuousAt.tendsto.comp hsum.hasSum.tendsto_sum_nat).comp
      (Filter.tendsto_add_atTop_nat 1)
  refine htend.congr fun H ↦ ?_
  have : NeZero (p ^ H) := ⟨pow_ne_zero H hp.ne_zero⟩
  rw [sum_genWaringRamanujanSum_prime_pow_eq_modSolCount c hp hd1 N H]
  norm_cast

/-- Nonnegativity of the real part of the generalized Waring local factor at every prime $p$. -/
theorem genWaringLocalFactor_nonneg {d k p : ℕ} {c : Fin d → ℕ}
    (hp : p.Prime) (hk : 2 ≤ k) (hd : 2 ^ k + 1 ≤ d) (hc : ∀ i, 1 ≤ c i) (N : ℕ) :
    0 ≤ (genWaringLocalFactor c k p N).re :=
  ge_of_tendsto' (tendsto_modSolCount_div_pow_genWaringLocalFactor hp hk hd hc N) fun _ ↦ by
    positivity

/-- Euler product factorization of the generalized Waring singular series as the limit of finite
prime products $\prod_{p < P} \mathrm{Re}(\chi_N(p)) \to \mathrm{Re}(\mathfrak{S}_c(N))$. -/
theorem tendsto_prod_genWaringLocalFactor {d k : ℕ} {c : Fin d → ℕ}
    (hk : 2 ≤ k) (hd : 2 ^ k + 1 ≤ d) (hc : ∀ i, 1 ≤ c i) (N : ℕ) :
    Filter.Tendsto
      (fun P : ℕ ↦ ∏ p ∈ (Finset.range P).filter Nat.Prime, (genWaringLocalFactor c k p N).re)
      Filter.atTop (nhds (genWaringSingularSeries c k N).re) := by
  have hmul : ∀ {m n : ℕ}, Nat.Coprime m n →
      genWaringRamanujanSum c k (m * n) N =
        genWaringRamanujanSum c k m N * genWaringRamanujanSum c k n N := by
    intro m n hcop
    rcases eq_or_ne m 0 with rfl | hm
    · simp
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    exact genWaringRamanujanSum_mul_of_coprime c (by omega) (Nat.pos_of_ne_zero hm)
      (Nat.pos_of_ne_zero hn) hcop N
  have hep := EulerProduct.eulerProduct (genWaringRamanujanSum_one c k N) hmul
    (summable_norm_genWaringRamanujanSum hk hd hc N) (genWaringRamanujanSum_zero_mod c k N)
  have hre := Complex.continuous_re.continuousAt.tendsto.comp hep
  refine hre.congr fun P ↦ ?_
  dsimp only [Function.comp_apply]
  have hpb : P.primesBelow = (Finset.range P).filter Nat.Prime := rfl
  rw [hpb]
  have hprod_real :
      (∏ p ∈ (Finset.range P).filter Nat.Prime, genWaringLocalFactor c k p N) =
      ((∏ p ∈ (Finset.range P).filter Nat.Prime, (genWaringLocalFactor c k p N).re : ℝ) : ℂ) := by
    rw [Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    apply Complex.ext
    · simp
    · simp [genWaringLocalFactor_im_eq_zero]
  have hre_prod := congrArg Complex.re hprod_real
  rw [Complex.ofReal_re] at hre_prod
  simpa [genWaringLocalFactor_def] using hre_prod

/-- `tprod` form of the Euler product factorization for the generalized Waring singular series:
$\prod'_{p \text{ prime}} \chi_N(p) = \mathfrak{S}_c(N)$. -/
theorem genWaringSingularSeries_eq_tprod_localFactor {d k : ℕ} {c : Fin d → ℕ}
    (hk : 2 ≤ k) (hd : 2 ^ k + 1 ≤ d) (hc : ∀ i, 1 ≤ c i) (N : ℕ) :
    ∏' p : Nat.Primes, genWaringLocalFactor c k p N = genWaringSingularSeries c k N := by
  have hmul : ∀ {m n : ℕ}, Nat.Coprime m n →
      genWaringRamanujanSum c k (m * n) N =
        genWaringRamanujanSum c k m N * genWaringRamanujanSum c k n N := by
    intro m n hcop
    rcases eq_or_ne m 0 with rfl | hm
    · simp
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    exact genWaringRamanujanSum_mul_of_coprime c (by omega) (Nat.pos_of_ne_zero hm)
      (Nat.pos_of_ne_zero hn) hcop N
  simpa [genWaringLocalFactor_def, genWaringSingularSeries_def] using
    EulerProduct.eulerProduct_tprod (genWaringRamanujanSum_one c k N) hmul
      (summable_norm_genWaringRamanujanSum hk hd hc N) (genWaringRamanujanSum_zero_mod c k N)

private lemma one_sub_sum_le_prod_one_sub {ι : Type*} (s : Finset ι) (u : ι → ℝ)
    (hu0 : ∀ x ∈ s, 0 ≤ u x) (hu1 : ∀ x ∈ s, u x ≤ 1) :
    1 - ∑ x ∈ s, u x ≤ ∏ x ∈ s, (1 - u x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have ha0 : 0 ≤ u a := hu0 a (Finset.mem_insert_self a s)
    have ha1 : u a ≤ 1 := hu1 a (Finset.mem_insert_self a s)
    have hih := ih (fun x hx ↦ hu0 x (Finset.mem_insert_of_mem hx))
      (fun x hx ↦ hu1 x (Finset.mem_insert_of_mem hx))
    have hs0 : 0 ≤ ∑ x ∈ s, u x :=
      Finset.sum_nonneg fun x hx ↦ hu0 x (Finset.mem_insert_of_mem hx)
    have hprod_ge : (1 - u a) * (1 - ∑ x ∈ s, u x) ≤ (1 - u a) * ∏ x ∈ s, (1 - u x) :=
      mul_le_mul_of_nonneg_left hih (by linarith)
    nlinarith [mul_nonneg ha0 hs0]

private lemma norm_genWaringRamanujanSum_prime_pow_tail_le {k cMax : ℕ} (hk : 2 ≤ k)
    {d : ℕ} {c : Fin d → ℕ} (hd : 2 ^ k + 1 ≤ d)
    (hc : ∀ i, 1 ≤ c i ∧ c i ≤ cMax) {p : ℕ} (hp : p.Prime)
    (hp_gt : max k cMax < p) (N : ℕ) :
    ∑' n : ℕ, ‖genWaringRamanujanSum c k (p ^ (n + 1)) N‖ ≤
      ((k : ℝ) ^ (2 ^ k + 1) * 2 + 2) * (p : ℝ) ^ (-(3 / 2 : ℝ)) := by
  have hpk : ¬ p ∣ k := Nat.not_dvd_of_pos_of_lt (by omega) (lt_of_le_of_lt (le_max_left _ _) hp_gt)
  have hpc : ∀ i, ¬ p ∣ c i := fun i ↦
    Nat.not_dvd_of_pos_of_lt (hc i).1
      (lt_of_le_of_lt ((hc i).2.trans (le_max_right _ _)) hp_gt)
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_le
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  set s : ℕ := 2 ^ k + 1
  have hs_ge5 : 5 ≤ s := by
    have : 4 ≤ 2 ^ k := (by norm_num : 4 = 2 ^ 2) ▸ Nat.pow_le_pow_right (by omega) hk
    omega
  have hs_pow_k : 5 * k ≤ 2 * s := five_mul_le_two_mul_two_pow_add_one hk
  have hnot_dvd : ∀ (l : ℕ), 1 ≤ l → ∀ (i : Fin d) (a : ℕ), Nat.Coprime a (p ^ l) →
      ¬ (p : ℤ) ∣ (c i : ℤ) * (a : ℤ) := fun l hl i a hcop hdvd ↦ by
    rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hdvd with h1 | h2
    · exact hpc i (Int.natCast_dvd_natCast.mp h1)
    · have hpa : p ∣ Nat.gcd a (p ^ l) :=
        Nat.dvd_gcd (Int.natCast_dvd_natCast.mp h2) (dvd_pow_self p (by omega))
      rw [hcop.gcd_eq_one] at hpa; exact hp.not_dvd_one hpa
  have hterm_single : ∀ l : ℕ, 1 ≤ l →
      ‖genWaringRamanujanSum c k (p ^ l) N‖ ≤
        (if l % k = 1 then (k : ℝ) ^ s else 1) *
          (p : ℝ) ^ (-(3 / 2 : ℝ)) * ((p : ℝ)⁻¹) ^ (l - 1) := by
    intro l hl
    have hpl_pos : 1 ≤ p ^ l := Nat.one_le_pow l p hp.pos
    split_ifs with hmod
    · set m : ℕ := l / k
      have hl_eq : l = m * k + 1 := by
        have hdiv := Nat.div_add_mod l k
        rw [hmod, mul_comm] at hdiv
        exact hdiv.symm
      have h1 := norm_genWaringRamanujanSum_le_of_factor_bound c k (p ^ l) N s hd hpl_pos
        ((k : ℝ) * (p : ℝ) ^ (-((m : ℝ) + 1 / 2))) (by positivity) fun i _ a hcop ↦ by
          rw [hl_eq]
          exact (norm_gaussPowerSum_prime_pow_mul_add_one_le_of_not_dvd hp hk hpk m
            (hnot_dvd l hl i a hcop)).trans
            (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le k 1) (by positivity))
      refine h1.trans ?_
      rw [mul_pow, ← Real.rpow_natCast ((p : ℝ) ^ _), ← Real.rpow_mul hp_pos.le,
        Nat.cast_pow, ← Real.rpow_natCast (p : ℝ) l,
        show (p : ℝ) ^ (l : ℝ) * ((k : ℝ) ^ s *
            (p : ℝ) ^ (-((m : ℝ) + 1 / 2) * (s : ℝ))) =
          (k : ℝ) ^ s * ((p : ℝ) ^ (l : ℝ) *
            (p : ℝ) ^ (-((m : ℝ) + 1 / 2) * (s : ℝ))) by ring,
        ← Real.rpow_add hp_pos, ← Real.rpow_neg_one (p : ℝ),
        ← Real.rpow_natCast ((p : ℝ) ^ (-1 : ℝ)), ← Real.rpow_mul hp_pos.le,
        mul_assoc, ← Real.rpow_add hp_pos]
      refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hp1 ?_) (by positivity)
      have hlR : (l : ℝ) = (m : ℝ) * (k : ℝ) + 1 := by exact_mod_cast hl_eq
      have hlsubR : ((l - 1 : ℕ) : ℝ) = (m : ℝ) * (k : ℝ) := by
        rw [hl_eq, Nat.add_sub_cancel]; push_cast; ring
      have hs5R : (5 : ℝ) ≤ s := by exact_mod_cast hs_ge5
      have hk2R : (2 : ℝ) ≤ k := by exact_mod_cast hk
      have hs_pow_kR : 5 * (k : ℝ) ≤ 2 * (s : ℝ) := by exact_mod_cast hs_pow_k
      have hm_nn : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      have hmk_le : (m : ℝ) * (k : ℝ) ≤ (m : ℝ) * (s : ℝ) :=
        mul_le_mul_of_nonneg_left (by nlinarith) hm_nn
      rw [hlR, hlsubR]
      nlinarith [mul_nonneg hm_nn (show (0 : ℝ) ≤ s - k by nlinarith)]
    · have hl2 : 2 ≤ l := by
        by_contra hlt; have : l = 1 := by omega
        rw [this, Nat.mod_eq_of_lt (by omega : 1 < k)] at hmod; exact hmod rfl
      have h1 := norm_genWaringRamanujanSum_le_of_factor_bound c k (p ^ l) N s hd hpl_pos
        (((p ^ l : ℕ) : ℝ) ^ (-(1 / (k : ℝ)))) (by positivity) fun i _ a hcop ↦
          norm_gaussPowerSum_prime_pow_le_rpow_of_not_dvd hp hk hpk hl2 hmod
            (hnot_dvd l hl i a hcop)
      refine h1.trans ?_
      rw [one_mul, ← Real.rpow_natCast (((p ^ l : ℕ) : ℝ) ^ _),
        ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ ((p ^ l : ℕ) : ℝ)),
        Nat.cast_pow, ← Real.rpow_natCast (p : ℝ) l, ← Real.rpow_mul hp_pos.le,
        ← Real.rpow_add hp_pos, ← Real.rpow_neg_one (p : ℝ),
        ← Real.rpow_natCast ((p : ℝ) ^ (-1 : ℝ)), ← Real.rpow_mul hp_pos.le,
        ← Real.rpow_add hp_pos]
      refine Real.rpow_le_rpow_of_exponent_le hp1 ?_
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
      have hl2R : (2 : ℝ) ≤ l := by exact_mod_cast hl2
      have hlsubR : ((l - 1 : ℕ) : ℝ) = (l : ℝ) - 1 := by
        rw [Nat.cast_sub hl]; simp
      have hs_pow_kR : 5 * (k : ℝ) ≤ 2 * (s : ℝ) := by exact_mod_cast hs_pow_k
      have hratio : (5 / 2 : ℝ) ≤ (s : ℝ) / (k : ℝ) := by
        rw [div_le_div_iff₀ two_pos hk_pos]; linarith
      have hl_nn : (0 : ℝ) ≤ l := Nat.cast_nonneg l
      have hmul_ratio : (5 / 2 : ℝ) * (l : ℝ) ≤ (l : ℝ) * ((s : ℝ) / (k : ℝ)) := by
        nlinarith
      rw [hlsubR,
        show (l : ℝ) * (-(1 / (k : ℝ)) * (s : ℝ)) = -((l : ℝ) * ((s : ℝ) / (k : ℝ))) by ring]
      linarith
  have hsum_norm : Summable fun n : ℕ ↦ ‖genWaringRamanujanSum c k (p ^ (n + 1)) N‖ := by
    have h0 := (summable_norm_genWaringRamanujanSum hk hd (fun i ↦ (hc i).1) N).comp_injective
      (Nat.pow_right_injective hp.two_le)
    exact (summable_nat_add_iff 1).mpr h0 |>.congr fun _ ↦ rfl
  have hgeom : Summable fun n : ℕ ↦ ((p : ℝ)⁻¹) ^ n :=
    summable_geometric_of_lt_one (by positivity)
      (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt))
  have hdom : Summable fun n : ℕ ↦
      ((k : ℝ) ^ s * (p : ℝ) ^ (-(3 / 2 : ℝ))) * ((p : ℝ)⁻¹) ^ n :=
    hgeom.mul_left _
  have hle_dom : ∀ n : ℕ, ‖genWaringRamanujanSum c k (p ^ (n + 1)) N‖ ≤
      ((k : ℝ) ^ s * (p : ℝ) ^ (-(3 / 2 : ℝ))) * ((p : ℝ)⁻¹) ^ n := by
    intro n
    have ht := hterm_single (n + 1) (by omega)
    rw [Nat.add_sub_cancel] at ht
    refine ht.trans ?_
    refine mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ?_ (by positivity)) (by positivity)
    split_ifs
    · exact le_rfl
    · exact one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ k))
  have htsum_geom : ∑' n : ℕ, ((p : ℝ)⁻¹) ^ n ≤ 2 := by
    rw [tsum_geometric_of_lt_one (by positivity)
      (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt))]
    have hinv_le : (p : ℝ)⁻¹ ≤ 1 / 2 := by
      rw [inv_eq_one_div, div_le_div_iff₀ hp_pos two_pos]; linarith
    have hpos_den : (0 : ℝ) < 1 - (p : ℝ)⁻¹ := by linarith
    exact (inv_le_of_inv_le₀ two_pos (by linarith)).trans (by norm_num)
  calc ∑' n : ℕ, ‖genWaringRamanujanSum c k (p ^ (n + 1)) N‖
      ≤ ∑' n : ℕ, ((k : ℝ) ^ s * (p : ℝ) ^ (-(3 / 2 : ℝ))) * ((p : ℝ)⁻¹) ^ n :=
        Summable.tsum_le_tsum hle_dom hsum_norm hdom
    _ = ((k : ℝ) ^ s * (p : ℝ) ^ (-(3 / 2 : ℝ))) * ∑' n : ℕ, ((p : ℝ)⁻¹) ^ n :=
        tsum_mul_left
    _ ≤ ((k : ℝ) ^ s * (p : ℝ) ^ (-(3 / 2 : ℝ))) * 2 :=
        mul_le_mul_of_nonneg_left htsum_geom (by positivity)
    _ ≤ ((k : ℝ) ^ s * 2 + 2) * (p : ℝ) ^ (-(3 / 2 : ℝ)) := by
        have : 0 ≤ (p : ℝ) ^ (-(3 / 2 : ℝ)) := by positivity
        linarith

/-- Uniform Euler-product prime tail lower bound: for $k \ge 2$ and $c_{\max} \ge 1$, there exists
a threshold $p_0 \ge 2$ depending only on $k$ and $c_{\max}$ such that for all $d \ge 2^k + 1$,
$1 \le c_i \le c_{\max}$, $N \in \mathbb{N}$, and $P \ge p_0$,
$\prod_{p_0 \le p < P,\ p \text{ prime}} \mathrm{Re}(\chi_N(p)) \ge 1/2$. -/
theorem exists_prime_threshold_prod_localFactor_ge_half {k cMax : ℕ} (hk : 2 ≤ k)
    (_hcMax : 1 ≤ cMax) :
    ∃ p₀ : ℕ, 2 ≤ p₀ ∧ ∀ {d : ℕ} (c : Fin d → ℕ) (N P : ℕ), 2 ^ k + 1 ≤ d →
      (∀ i, 1 ≤ c i ∧ c i ≤ cMax) → p₀ ≤ P →
      (1 / 2 : ℝ) ≤
        ∏ p ∈ ((Finset.range P).filter Nat.Prime).filter (p₀ ≤ ·),
          (genWaringLocalFactor c k p N).re := by
  set B : ℝ := (k : ℝ) ^ (2 ^ k + 1) * 2 + 2
  have hB_pos : 0 < B := by positivity
  set p₀ : ℕ := max (max k cMax + 1) (Nat.ceil ((6 * B) ^ 2) + 2)
  have hp₀_ge2 : 2 ≤ p₀ := by
    have : 2 ≤ Nat.ceil ((6 * B) ^ 2) + 2 := by omega
    exact this.trans (le_max_right _ _)
  have hp₀_gt : max k cMax < p₀ := lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have hp₀_sqrt : 6 * B ≤ (p₀ : ℝ) ^ (1 / 2 : ℝ) := by
    have hsq : (6 * B) ^ 2 ≤ (p₀ : ℝ) := by
      calc (6 * B) ^ 2 ≤ (Nat.ceil ((6 * B) ^ 2) : ℝ) := Nat.le_ceil _
        _ ≤ ((Nat.ceil ((6 * B) ^ 2) + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega :
            Nat.ceil ((6 * B) ^ 2) ≤ Nat.ceil ((6 * B) ^ 2) + 2)
        _ ≤ (p₀ : ℝ) := by exact_mod_cast le_max_right (max k cMax + 1) _
    have h1 := Real.rpow_le_rpow (by positivity) hsq (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [← Real.rpow_natCast (6 * B) 2, ← Real.rpow_mul (by positivity)] at h1
    simpa using h1
  refine ⟨p₀, hp₀_ge2, fun {d} c N P hd hc hP ↦ ?_⟩
  let S : Finset ℕ := ((Finset.range P).filter Nat.Prime).filter (p₀ ≤ ·)
  let u : ℕ → ℝ := fun p ↦ B * (p : ℝ) ^ (-(3 / 2 : ℝ))
  have hsum_u_le : ∑ p ∈ S, u p ≤ 1 / 2 := by
    have hsub : S ⊆ (Finset.range P).image (fun n ↦ p₀ + n) := by
      intro p hp
      have hp_mem := Finset.mem_filter.mp hp
      have hp_lt := Finset.mem_range.mp (Finset.mem_filter.mp hp_mem.1).1
      exact Finset.mem_image.mpr ⟨p - p₀, Finset.mem_range.mpr (by omega), by omega⟩
    have hsum_rpow : Summable fun n : ℕ ↦ ((p₀ + n : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := by
      have h1 : Summable fun r : ℕ ↦ ((r : ℝ) ^ (3 / 2 : ℝ))⁻¹ :=
        Real.summable_nat_rpow_inv.mpr (by norm_num)
      exact ((summable_nat_add_iff p₀).mpr h1).congr fun n ↦ by
        rw [Real.rpow_neg (Nat.cast_nonneg _), add_comm n p₀]
    have h1 : ∑ p ∈ S, u p ≤ B * ∑' n : ℕ, ((p₀ + n : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := by
      calc ∑ p ∈ S, u p
          ≤ ∑ p ∈ (Finset.range P).image (fun n ↦ p₀ + n), u p :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by dsimp [u]; positivity
        _ = ∑ n ∈ Finset.range P, B * ((p₀ + n : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := by
            rw [Finset.sum_image fun _ _ _ _ h ↦ by omega]
        _ = B * ∑ n ∈ Finset.range P, ((p₀ + n : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := by
            rw [← Finset.mul_sum]
        _ ≤ B * ∑' n : ℕ, ((p₀ + n : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left
              (hsum_rpow.sum_le_tsum (Finset.range P) fun _ _ ↦ by positivity) hB_pos.le
    refine h1.trans ?_
    have htail : ∑' n : ℕ, ((p₀ + n : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) ≤
        3 * (p₀ : ℝ) ^ (-(1 / 2 : ℝ)) := by
      have h0 : Summable fun n : ℕ ↦ ((p₀ + n : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := hsum_rpow
      have h1 := tsum_nat_add_rpow_neg_le (by norm_num : (0 : ℝ) < 1 / 2) p₀ (by omega)
      rw [show -(1 + (1 / 2 : ℝ)) = -(3 / 2 : ℝ) by norm_num,
        show (1 / (1 / 2 : ℝ)) = (2 : ℝ) by norm_num] at h1
      have hm_rpow : ((p₀ + 0 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) ≤ (p₀ : ℝ) ^ (-(1 / 2 : ℝ)) := by
        rw [add_zero]
        exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ p₀)) (by norm_num)
      have hshift_eq : (∑' n : ℕ, ((p₀ + (n + 1) : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) =
          ∑' n : ℕ, ((p₀ + 1 + n : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) :=
        tsum_congr fun n ↦ by congr 2; omega
      rw [h0.tsum_eq_zero_add, hshift_eq]
      linarith
    have hp₀_pos : (0 : ℝ) < (p₀ : ℝ) ^ (1 / 2 : ℝ) := by positivity
    calc B * ∑' n : ℕ, ((p₀ + n : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))
        ≤ B * (3 * (p₀ : ℝ) ^ (-(1 / 2 : ℝ))) := mul_le_mul_of_nonneg_left htail hB_pos.le
      _ = (3 * B) / (p₀ : ℝ) ^ (1 / 2 : ℝ) := by
          rw [Real.rpow_neg (by positivity), div_eq_mul_inv]; ring
      _ ≤ 1 / 2 := by
          rw [div_le_div_iff₀ hp₀_pos two_pos]; linarith
  have hloc_ge : ∀ p ∈ S, 1 - u p ≤ (genWaringLocalFactor c k p N).re := by
    intro p hpS
    have hp_mem := Finset.mem_filter.mp hpS
    have hp_prime : p.Prime := (Finset.mem_filter.mp hp_mem.1).2
    have hp_ge : p₀ ≤ p := hp_mem.2
    have hsum := summable_genWaringRamanujanSum_prime_pow hp_prime hk hd (fun i ↦ (hc i).1) N
    have hsum_norm : Summable fun n : ℕ ↦ ‖genWaringRamanujanSum c k (p ^ (n + 1)) N‖ := by
      have h0 := (summable_norm_genWaringRamanujanSum hk hd (fun i ↦ (hc i).1) N).comp_injective
        (Nat.pow_right_injective hp_prime.two_le)
      exact ((summable_nat_add_iff 1).mpr h0).congr fun _ ↦ rfl
    have hdiff : genWaringLocalFactor c k p N - 1 =
        ∑' n : ℕ, genWaringRamanujanSum c k (p ^ (n + 1)) N := by
      rw [genWaringLocalFactor_def, hsum.tsum_eq_zero_add, pow_zero, genWaringRamanujanSum_one,
        add_sub_cancel_left]
    have hnorm_diff : ‖genWaringLocalFactor c k p N - 1‖ ≤ u p := by
      rw [hdiff]
      exact (norm_tsum_le_tsum_norm hsum_norm).trans
        (norm_genWaringRamanujanSum_prime_pow_tail_le hk hd hc hp_prime
          (lt_of_lt_of_le hp₀_gt hp_ge) N)
    have hre_diff : 1 - (genWaringLocalFactor c k p N).re ≤ ‖genWaringLocalFactor c k p N - 1‖ := by
      have h1 : (-(genWaringLocalFactor c k p N - 1)).re ≤ ‖-(genWaringLocalFactor c k p N - 1)‖ :=
        Complex.re_le_norm _
      rw [norm_neg] at h1
      simpa using h1
    linarith
  have hu0 : ∀ p ∈ S, 0 ≤ u p := fun _ _ ↦ by dsimp [u]; positivity
  have hu1 : ∀ p ∈ S, u p ≤ 1 := fun p hpS ↦ by
    have hle : u p ≤ ∑ q ∈ S, u q := Finset.single_le_sum hu0 hpS
    linarith
  have hone_sub_nn : ∀ p ∈ S, 0 ≤ 1 - u p := fun p hpS ↦ by linarith [hu1 p hpS]
  calc (1 / 2 : ℝ) ≤ 1 - ∑ p ∈ S, u p := by linarith
    _ ≤ ∏ p ∈ S, (1 - u p) := one_sub_sum_le_prod_one_sub S u hu0 hu1
    _ ≤ ∏ p ∈ S, (genWaringLocalFactor c k p N).re :=
        Finset.prod_le_prod₀ hone_sub_nn hloc_ge

/-! ### 4. Hensel lifting and uniform two-sided bounds for Waring singular series -/

private lemma genWaringModSolCount_ge_pow_sub_of_lift {d k p : ℕ} {c : Fin d → ℕ}
    (hp : p.Prime) (N m H : ℕ) (hmH : m ≤ H) (i₀ : Fin d) (x : Fin d → ℕ)
    (hlift : ∀ (z : Fin d → ZMod (p ^ H)),
      (∀ i, i ≠ i₀ → (z i).val ≡ x i [MOD p ^ m]) →
      ∃ a : ZMod (p ^ H),
        (∑ i, (c i : ZMod (p ^ H)) * (Function.update z i₀ a i) ^ k) = (N : ZMod (p ^ H))) :
    have : NeZero (p ^ H) := ⟨pow_ne_zero H hp.ne_zero⟩
    (p ^ (H - m)) ^ (d - 1) ≤ genWaringModSolCount c k (p ^ H) N := by
  have : NeZero (p ^ H) := ⟨pow_ne_zero H hp.ne_zero⟩
  have hpm_pos : 0 < p ^ m := pow_pos hp.pos m
  have hpHm_pos : 0 < p ^ (H - m) := pow_pos hp.pos (H - m)
  have : NeZero (p ^ (H - m)) := ⟨hpHm_pos.ne'⟩
  let zOf : ({i : Fin d // i ≠ i₀} → ZMod (p ^ (H - m))) → Fin d → ZMod (p ^ H) :=
    fun t i ↦ if h : i = i₀ then 0 else ((x i + p ^ m * (t ⟨i, h⟩).val : ℕ) : ZMod (p ^ H))
  have hzOf : ∀ t i, i ≠ i₀ → (zOf t i).val ≡ x i [MOD p ^ m] := fun t i hi ↦ by
    have hz_eq : zOf t i = ((x i + p ^ m * (t ⟨i, hi⟩).val : ℕ) : ZMod (p ^ H)) := by
      dsimp [zOf]; split_ifs with h0
      · exact absurd h0 hi
      · rfl
    rw [hz_eq]
    have h1 : (((x i + p ^ m * (t ⟨i, hi⟩).val : ℕ) : ZMod (p ^ H)).val) ≡
        x i + p ^ m * (t ⟨i, hi⟩).val [MOD p ^ H] := by
      rw [← ZMod.natCast_eq_natCast_iff]; simp
    exact (h1.of_dvd (Nat.pow_dvd_pow p hmH)).trans (by rw [Nat.ModEq, Nat.add_mul_mod_self_left])
  let ι : ({i : Fin d // i ≠ i₀} → ZMod (p ^ (H - m))) → (Fin d → ZMod (p ^ H)) := fun t ↦
    Function.update (zOf t) i₀ (Classical.choose (hlift (zOf t) (hzOf t)))
  have hι_mem : ∀ t, ι t ∈ (Finset.univ.filter fun w : Fin d → ZMod (p ^ H) ↦
      ∑ i, (c i : ZMod (p ^ H)) * w i ^ k = (N : ZMod (p ^ H))) := fun t ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Classical.choose_spec (hlift (zOf t) (hzOf t))⟩
  have hι_inj : Function.Injective ι := by
    intro t₁ t₂ heq
    ext ⟨i, hi⟩
    have hi_eq := congrFun heq i
    dsimp [ι, zOf] at hi_eq
    rw [Function.update_of_ne hi, Function.update_of_ne hi] at hi_eq
    split_ifs at hi_eq with h0
    · exact absurd h0 hi
    · have hmod : x i + p ^ m * (t₁ ⟨i, hi⟩).val ≡ x i + p ^ m * (t₂ ⟨i, hi⟩).val [MOD p ^ H] :=
        (ZMod.natCast_eq_natCast_iff _ _ _).mp hi_eq
      have hdvd : ((p ^ H : ℕ) : ℤ) ∣
          ((p ^ m : ℕ) : ℤ) * (((t₁ ⟨i, hi⟩).val : ℤ) - ((t₂ ⟨i, hi⟩).val : ℤ)) := by
        have hZ := Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr hmod.symm)
        have hsub : ((p ^ m : ℕ) : ℤ) * (((t₁ ⟨i, hi⟩).val : ℤ) - ((t₂ ⟨i, hi⟩).val : ℤ)) =
            ((x i + p ^ m * (t₁ ⟨i, hi⟩).val : ℕ) : ℤ) -
              ((x i + p ^ m * (t₂ ⟨i, hi⟩).val : ℕ) : ℤ) := by
          push_cast; ring
        rwa [hsub]
      have hmul : ((p ^ m : ℕ) : ℤ) * ((p ^ (H - m) : ℕ) : ℤ) = ((p ^ H : ℕ) : ℤ) := by
        exact_mod_cast (by rw [← pow_add, Nat.add_sub_cancel' hmH] : p ^ m * p ^ (H - m) = p ^ H)
      rw [← hmul] at hdvd
      have hdvd' : ((p ^ (H - m) : ℕ) : ℤ) ∣
          (((t₁ ⟨i, hi⟩).val : ℤ) - ((t₂ ⟨i, hi⟩).val : ℤ)) :=
        Int.dvd_of_mul_dvd_mul_left (by exact_mod_cast hpm_pos.ne') hdvd
      have hmod' : (t₁ ⟨i, hi⟩).val ≡ (t₂ ⟨i, hi⟩).val [MOD p ^ (H - m)] :=
        (Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr hdvd')).symm
      rw [Nat.ModEq, Nat.mod_eq_of_lt (ZMod.val_lt _), Nat.mod_eq_of_lt (ZMod.val_lt _)] at hmod'
      exact ZMod.val_injective _ hmod'
  have hcard_dom : Fintype.card ({i : Fin d // i ≠ i₀} → ZMod (p ^ (H - m))) =
      (p ^ (H - m)) ^ (d - 1) := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_subtype_compl, Fintype.card_fin,
      Fintype.card_unique]
  change (p ^ (H - m)) ^ (d - 1) ≤ _
  rw [← hcard_dom, genWaringModSolCount]
  calc Fintype.card ({i : Fin d // i ≠ i₀} → ZMod (p ^ (H - m)))
      = (Finset.univ : Finset ({i : Fin d // i ≠ i₀} → ZMod (p ^ (H - m)))).card :=
        (Finset.card_univ).symm
    _ ≤ ((Finset.univ.filter fun w : Fin d → ZMod (p ^ H) ↦
          ∑ i, (c i : ZMod (p ^ H)) * w i ^ k = (N : ZMod (p ^ H)))).card :=
        Finset.card_le_card_of_injOn ι (fun t _ ↦ hι_mem t) (fun t₁ _ t₂ _ h ↦ hι_inj h)

private lemma localFactor_re_ge_of_pow_sub {d k p : ℕ} {c : Fin d → ℕ}
    (hp : p.Prime) (hk : 2 ≤ k) (hd : 2 ^ k + 1 ≤ d) (hc : ∀ i, 1 ≤ c i) (N m : ℕ)
    (hm_sol : ∀ H, m ≤ H →
      have : NeZero (p ^ H) := ⟨pow_ne_zero H hp.ne_zero⟩
      (p ^ (H - m)) ^ (d - 1) ≤ genWaringModSolCount c k (p ^ H) N) :
    (p : ℝ) ^ (-((m : ℝ) * ((d - 1 : ℕ) : ℝ))) ≤ (genWaringLocalFactor c k p N).re := by
  have htend := tendsto_modSolCount_div_pow_genWaringLocalFactor hp hk hd hc N
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  refine ge_of_tendsto htend ?_
  filter_upwards [Filter.eventually_ge_atTop m] with H hH
  have : NeZero (p ^ H) := ⟨pow_ne_zero H hp.ne_zero⟩
  have hcnt : ((p ^ (H - m) : ℕ) : ℝ) ^ (d - 1) ≤ (genWaringModSolCount c k (p ^ H) N : ℝ) := by
    exact_mod_cast hm_sol H hH
  have hdiv : ((p ^ (H - m) : ℕ) : ℝ) ^ (d - 1) / ((p ^ H : ℕ) : ℝ) ^ (d - 1) =
      (p : ℝ) ^ (-((m : ℝ) * ((d - 1 : ℕ) : ℝ))) := by
    rw [← div_pow, Nat.cast_pow, Nat.cast_pow,
      show (p : ℝ) ^ H = (p : ℝ) ^ (H - m) * (p : ℝ) ^ m by
        rw [← pow_add, Nat.sub_add_cancel hH],
      div_mul_eq_div_div, div_self (pow_ne_zero _ hp_pos.ne'), one_div, inv_pow,
      ← pow_mul, ← Real.rpow_natCast (p : ℝ), Real.rpow_neg hp_pos.le]
    congr 1; push_cast; ring
  calc (p : ℝ) ^ (-((m : ℝ) * ((d - 1 : ℕ) : ℝ)))
      = ((p ^ (H - m) : ℕ) : ℝ) ^ (d - 1) / ((p ^ H : ℕ) : ℝ) ^ (d - 1) := hdiv.symm
    _ ≤ (genWaringModSolCount c k (p ^ H) N : ℝ) / ((p ^ H : ℕ) : ℝ) ^ (d - 1) :=
        div_le_div_of_nonneg_right hcnt (by positivity)

private lemma solve_linear_mod_prime {p : ℕ} (hp : p.Prime) (u r : ℕ) (hu : ¬ p ∣ u) :
    ∃ t : ℕ, t < p ∧ (r + u * t) % p = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  let uZ : ZMod p := (u : ZMod p)
  have hu0 : uZ ≠ 0 := fun h0 ↦ hu ((ZMod.natCast_eq_zero_iff u p).mp h0)
  let tZ : ZMod p := -(r : ZMod p) * uZ⁻¹
  refine ⟨tZ.val, ZMod.val_lt tZ, ?_⟩
  rw [← Nat.dvd_iff_mod_eq_zero, ← ZMod.natCast_eq_zero_iff]
  push_cast; rw [ZMod.natCast_zmod_val]; simp only [tZ]
  rw [mul_left_comm, mul_inv_cancel₀ hu0, mul_one, add_neg_cancel]

private lemma binom_taylor_modEq {k c₀ a t p s h : ℕ} (hk : 2 ≤ k)
    (htail : ∀ j ∈ Finset.range (k - 1),
      p ^ (h + 1) ∣ c₀ * (a ^ (k - (j + 2)) * (t * p ^ s) ^ (j + 2) * k.choose (j + 2))) :
    c₀ * (a + t * p ^ s) ^ k ≡
      c₀ * a ^ k + (k * c₀ * a ^ (k - 1)) * t * p ^ s [MOD p ^ (h + 1)] := by
  have hsplit : (a + t * p ^ s) ^ k =
      ∑ j ∈ Finset.range (k + 1), a ^ (k - j) * (t * p ^ s) ^ j * k.choose j := by
    rw [add_comm a (t * p ^ s), add_pow]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Nat.cast_id]
    ring
  rw [hsplit, Finset.mul_sum, show k + 1 = (k - 1) + 1 + 1 by omega, Finset.sum_range_succ',
    Finset.sum_range_succ']
  simp only [pow_zero, Nat.sub_zero, mul_one, Nat.choose_zero_right]
  have h1term : c₀ * (a ^ (k - (0 + 1)) * (t * p ^ s) ^ (0 + 1) * k.choose (0 + 1)) =
      (k * c₀ * a ^ (k - 1)) * t * p ^ s := by
    simp only [Nat.choose_one_right, pow_one, zero_add]; ring
  obtain ⟨M, hM⟩ := Finset.dvd_sum htail
  have hsum_shift : (∑ x ∈ Finset.range (k - 1),
        c₀ * (a ^ (k - (x + 1 + 1)) * (t * p ^ s) ^ (x + 1 + 1) * k.choose (x + 1 + 1))) =
      p ^ (h + 1) * M := by
    simpa [Nat.add_assoc] using hM
  rw [hsum_shift, h1term,
    show p ^ (h + 1) * M + (k * c₀ * a ^ (k - 1)) * t * p ^ s + c₀ * a ^ k =
      c₀ * a ^ k + (k * c₀ * a ^ (k - 1)) * t * p ^ s + p ^ (h + 1) * M by ring,
    Nat.ModEq, Nat.add_mul_mod_self_left]

private lemma hensel_congr_step {d k p : ℕ} {c : Fin d → ℕ} (hp : p.Prime)
    (zN : Fin d → ℕ) (i₀ : Fin d) (N h s a v : ℕ) (hvs : v + s = h)
    (hcong : (∑ i, c i * (Function.update zN i₀ a i) ^ k) ≡ N [MOD p ^ h])
    (hu_dvd : p ^ v ∣ k * c i₀ * a ^ (k - 1)) (hu_ndvd : ¬ p ^ (v + 1) ∣ k * c i₀ * a ^ (k - 1))
    (hbinom : ∀ t : ℕ, c i₀ * (a + t * p ^ s) ^ k ≡
      c i₀ * a ^ k + (k * c i₀ * a ^ (k - 1)) * t * p ^ s [MOD p ^ (h + 1)]) :
    ∃ t : ℕ, t < p ∧
      (∑ i, c i * (Function.update zN i₀ (a + t * p ^ s) i) ^ k) ≡ N [MOD p ^ (h + 1)] := by
  set u : ℕ := (k * c i₀ * a ^ (k - 1)) / p ^ v
  have hu_mul : p ^ v * u = k * c i₀ * a ^ (k - 1) := Nat.mul_div_cancel' hu_dvd
  have hu_ndvd' : ¬ p ∣ u := fun hdvd ↦
    hu_ndvd (by rw [← hu_mul, pow_succ]; exact Nat.mul_dvd_mul_left (p ^ v) hdvd)
  set S₀ : ℕ := ∑ i, c i * (Function.update zN i₀ a i) ^ k
  obtain ⟨q₀, hq₀⟩ : ((p ^ h : ℕ) : ℤ) ∣ (S₀ : ℤ) - (N : ℤ) :=
    Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr hcong.symm)
  obtain ⟨t, ht_lt, ht_mod⟩ := solve_linear_mod_prime hp u (q₀ % (p : ℤ)).toNat hu_ndvd'
  refine ⟨t, ht_lt, ?_⟩
  have hdiff_sum :
      (∑ i, c i * (Function.update zN i₀ (a + t * p ^ s) i) ^ k) + c i₀ * a ^ k =
      S₀ + c i₀ * (a + t * p ^ s) ^ k := by
    have hs1 := Finset.add_sum_erase Finset.univ
      (fun i ↦ c i * (Function.update zN i₀ (a + t * p ^ s) i) ^ k) (Finset.mem_univ i₀)
    have hs2 := Finset.add_sum_erase Finset.univ
      (fun i ↦ c i * (Function.update zN i₀ a i) ^ k) (Finset.mem_univ i₀)
    have hrest : (∑ i ∈ Finset.univ.erase i₀,
          c i * (Function.update zN i₀ (a + t * p ^ s) i) ^ k) =
        ∑ i ∈ Finset.univ.erase i₀, c i * (Function.update zN i₀ a i) ^ k :=
      Finset.sum_congr rfl fun i hi ↦ by simp [Function.update_of_ne (Finset.mem_erase.mp hi).1]
    simp only [Function.update_self] at hs1 hs2; dsimp [S₀]; linarith
  have hu_eq : (k * c i₀ * a ^ (k - 1)) * t * p ^ s = u * t * p ^ h := by
    rw [← hu_mul, show (p ^ v * u) * t * p ^ s = u * t * (p ^ v * p ^ s) by ring, ← pow_add, hvs]
  have h2 := (ZMod.natCast_eq_natCast_iff _ _ _).mpr
    ((Nat.ModEq.refl S₀).add ((hbinom t).trans (by rw [hu_eq])))
  rw [← hdiff_sum] at h2
  have hp_dvd_q : (p : ℤ) ∣ q₀ + (u : ℤ) * (t : ℤ) := by
    have hp_Z : (p : ℤ) ∣ ((q₀ % (p : ℤ)).toNat : ℤ) + (u : ℤ) * (t : ℤ) :=
      Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mod_eq_zero ht_mod)
    rw [Int.toNat_of_nonneg (Int.emod_nonneg q₀ (by exact_mod_cast hp.pos.ne'))] at hp_Z
    have hdiv_q : (p : ℤ) ∣ q₀ - q₀ % (p : ℤ) :=
      ⟨q₀ / (p : ℤ), by linarith [Int.mul_ediv_add_emod q₀ p]⟩
    have hadd := hdiv_q.add hp_Z
    rwa [show q₀ - q₀ % (p : ℤ) + (q₀ % (p : ℤ) + (u : ℤ) * (t : ℤ)) =
      q₀ + (u : ℤ) * (t : ℤ) by ring] at hadd
  obtain ⟨w, hw⟩ := hp_dvd_q
  rw [← ZMod.natCast_eq_natCast_iff]
  have hZ3 : ((∑ i, c i * Function.update zN i₀ (a + t * p ^ s) i ^ k : ℕ) :
        ZMod (p ^ (h + 1))) + ((c i₀ : ZMod (p ^ (h + 1))) * (a : ZMod (p ^ (h + 1))) ^ k) =
      ((S₀ + u * t * p ^ h : ℕ) : ZMod (p ^ (h + 1))) +
        ((c i₀ : ZMod (p ^ (h + 1))) * (a : ZMod (p ^ (h + 1))) ^ k) := by
    push_cast at h2 ⊢; linear_combination h2
  rw [add_right_cancel hZ3, ← sub_eq_zero]
  have hq₀' := congrArg (Int.cast : ℤ → ZMod (p ^ (h + 1))) hq₀
  push_cast at hq₀' ⊢
  rw [add_sub_right_comm, hq₀',
    show (p : ZMod (p ^ (h + 1))) ^ h * (q₀ : ZMod (p ^ (h + 1))) +
        (u : ZMod (p ^ (h + 1))) * (t : ZMod (p ^ (h + 1))) * (p : ZMod (p ^ (h + 1))) ^ h =
      ((q₀ + (u : ℤ) * (t : ℤ) : ℤ) : ZMod (p ^ (h + 1))) * (p : ZMod (p ^ (h + 1))) ^ h by
      push_cast; ring,
    hw, Int.cast_mul, Int.cast_natCast,
    show ((p : ZMod (p ^ (h + 1))) * (w : ZMod (p ^ (h + 1)))) * (p : ZMod (p ^ (h + 1))) ^ h =
      (w : ZMod (p ^ (h + 1))) * (((p ^ (h + 1) : ℕ) : ZMod (p ^ (h + 1)))) by
      push_cast; rw [pow_succ']; ring,
    ZMod.natCast_self, mul_zero]

private lemma localFactor_re_ge_of_hensel_invariant {d k p : ℕ} {c : Fin d → ℕ}
    (hp : p.Prime) (hk : 2 ≤ k) (hd : 2 ^ k + 1 ≤ d) (hc : ∀ i, 1 ≤ c i) (N m : ℕ)
    (i₀ : Fin d) (x : Fin d → ℕ) (P : ℕ → Prop) (hinit : P (x i₀))
    (hsol : (∑ i, c i * x i ^ k) ≡ N [MOD p ^ m])
    (hstep : ∀ zN : Fin d → ℕ, ∀ h a : ℕ, m ≤ h → P a →
      (∑ i, c i * (Function.update zN i₀ a i) ^ k) ≡ N [MOD p ^ h] →
      ∃ a' : ℕ, P a' ∧
        (∑ i, c i * (Function.update zN i₀ a' i) ^ k) ≡ N [MOD p ^ (h + 1)]) :
    (p : ℝ) ^ (-((m : ℝ) * ((d - 1 : ℕ) : ℝ))) ≤ (genWaringLocalFactor c k p N).re := by
  refine localFactor_re_ge_of_pow_sub hp hk hd hc N m fun H hH ↦ ?_
  have : NeZero (p ^ H) := ⟨pow_ne_zero H hp.ne_zero⟩
  refine genWaringModSolCount_ge_pow_sub_of_lift hp N m H hH i₀ x fun z hz ↦ ?_
  let zN : Fin d → ℕ := fun i ↦ (z i).val
  have hbase : P (x i₀) ∧ (∑ i, c i * (Function.update zN i₀ (x i₀) i) ^ k) ≡ N [MOD p ^ m] := by
    refine ⟨hinit, Nat.ModEq.trans ?_ hsol⟩
    rw [← ZMod.natCast_eq_natCast_iff]; push_cast
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : i = i₀
    · subst hi; simp
    · simp only [Function.update_of_ne hi]
      rw [(ZMod.natCast_eq_natCast_iff _ _ _).mpr (hz i hi)]
  have hind : ∀ j : ℕ, m + j ≤ H → ∃ a : ℕ, P a ∧
      (∑ i, c i * (Function.update zN i₀ a i) ^ k) ≡ N [MOD p ^ (m + j)] := by
    intro j
    induction j with
    | zero => intro _; exact ⟨x i₀, by simpa using hbase⟩
    | succ j ih =>
      intro hjH; obtain ⟨a, haP, hcong⟩ := ih (by omega)
      exact hstep zN (m + j) a (by omega) haP hcong
  obtain ⟨a, _, ha_cong⟩ := hind (H - m) (by omega)
  rw [Nat.add_sub_cancel' hH] at ha_cong
  refine ⟨(a : ZMod (p ^ H)), Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
    (by have hZ := (ZMod.natCast_eq_natCast_iff _ _ _).mpr ha_cong; push_cast at hZ; exact hZ)⟩
  by_cases hi : i = i₀
  · subst hi; simp
  · simp [zN, Function.update_of_ne hi]

/-- General Hensel lifting lower bound for diagonal power congruences: if $p$ is prime, $k \ge 2$,
$d \ge 2^k + 1$, $c_i \ge 1$, $x_{i_0} \ne 0$, and $v = v_p(k c_{i_0} x_{i_0}^{k-1})$ satisfies
$\sum_{i=1}^d c_i x_i^k \equiv N \pmod{p^{2v + 1}}$, then
$\mathrm{Re}(\chi_N(p)) \ge p^{-(2v + 1)(d - 1)}$. -/
theorem le_genWaringLocalFactor_re_of_hensel_sol {d k p : ℕ} {c : Fin d → ℕ}
    (hp : p.Prime) (hk : 2 ≤ k) (hd : 2 ^ k + 1 ≤ d) (hc : ∀ i, 1 ≤ c i) (N : ℕ)
    (i₀ : Fin d) (x : Fin d → ℕ) (_hx₀ : x i₀ ≠ 0)
    (hsol : (∑ i, c i * x i ^ k) ≡
      N [MOD p ^ (2 * (k * c i₀ * x i₀ ^ (k - 1)).factorization p + 1)]) :
    let v := (k * c i₀ * x i₀ ^ (k - 1)).factorization p
    (p : ℝ) ^ (-(((2 * v + 1 : ℕ) : ℝ) * ((d - 1 : ℕ) : ℝ))) ≤
      (genWaringLocalFactor c k p N).re := by
  intro v
  have hderiv_ne : k * c i₀ * x i₀ ^ (k - 1) ≠ 0 := by have := hc i₀; positivity
  have hvp_deriv : p ^ v ∣ k * c i₀ * x i₀ ^ (k - 1) ∧
      ¬ p ^ (v + 1) ∣ k * c i₀ * x i₀ ^ (k - 1) :=
    ⟨Nat.ordProj_dvd _ p, Nat.pow_succ_factorization_not_dvd hderiv_ne hp⟩
  refine localFactor_re_ge_of_hensel_invariant hp hk hd hc N (2 * v + 1) i₀ x
    (fun a ↦ a ≡ x i₀ [MOD p ^ (v + 1)]) (Nat.ModEq.refl _) hsol fun zN h a hmh ha_mod hcong ↦ ?_
  have h2shift : h + 1 ≤ 2 * (h - v) := by omega
  have hvh : v + (h - v) = h := by omega
  have hv1_le : v + 1 ≤ h - v := by omega
  have hpow_binom : ∀ t : ℕ, c i₀ * (a + t * p ^ (h - v)) ^ k ≡
      c i₀ * a ^ k + (k * c i₀ * a ^ (k - 1)) * t * p ^ (h - v) [MOD p ^ (h + 1)] :=
    fun t ↦ binom_taylor_modEq hk fun j _ ↦ by
      have hpow_dvd : p ^ (h + 1) ∣ (p ^ (h - v)) ^ (j + 2) :=
        (Nat.pow_dvd_pow p h2shift).trans
          ((pow_mul' p 2 (h - v)).symm ▸ Nat.pow_dvd_pow _ (by omega))
      rw [mul_pow]
      refine hpow_dvd.trans ?_
      rw [show c i₀ * (a ^ (k - (j + 2)) * (t ^ (j + 2) * (p ^ (h - v)) ^ (j + 2)) *
            k.choose (j + 2)) =
          (p ^ (h - v)) ^ (j + 2) *
            (c i₀ * a ^ (k - (j + 2)) * t ^ (j + 2) * k.choose (j + 2)) by ring]
      exact dvd_mul_right _ _
  have hderiv_congr : k * c i₀ * a ^ (k - 1) ≡ k * c i₀ * x i₀ ^ (k - 1) [MOD p ^ (v + 1)] :=
    (Nat.ModEq.refl _).mul (ha_mod.pow (k - 1))
  have hderiv_dvd : p ^ v ∣ k * c i₀ * a ^ (k - 1) := by
    rw [Nat.dvd_iff_mod_eq_zero, hderiv_congr.of_dvd (Nat.pow_dvd_pow p (Nat.le_succ v))]
    exact Nat.dvd_iff_mod_eq_zero.mp hvp_deriv.1
  have hderiv_ndvd : ¬ p ^ (v + 1) ∣ k * c i₀ * a ^ (k - 1) := fun hdvd ↦ by
    rw [Nat.dvd_iff_mod_eq_zero, hderiv_congr, ← Nat.dvd_iff_mod_eq_zero] at hdvd
    exact hvp_deriv.2 hdvd
  obtain ⟨t, _, ht⟩ := hensel_congr_step hp zN i₀ N h (h - v) a v hvh hcong hderiv_dvd
    hderiv_ndvd hpow_binom
  refine ⟨a + t * p ^ (h - v), ?_, ht⟩
  exact Nat.ModEq.trans (by
    obtain ⟨w, hw⟩ := dvd_mul_of_dvd_right (Nat.pow_dvd_pow p hv1_le) t
    rw [hw, Nat.ModEq, Nat.add_mul_mod_self_left]) ha_mod

private lemma factorization_mul_choose_ge {p k j : ℕ} (hk : 2 ≤ k) (hj2 : 2 ≤ j) (hjk : j ≤ k) :
    k.factorization p ≤ (j * k.choose j).factorization p := by
  have hk_pos : 0 < k := by omega
  have hj_pos : 0 < j := by omega
  have h1 : j * k.choose j = k * (k - 1).choose (j - 1) := by
    have h := Nat.add_one_mul_choose_eq (k - 1) (j - 1)
    rw [Nat.sub_add_cancel hk_pos, Nat.sub_add_cancel hj_pos] at h
    linarith [mul_comm (k.choose j) j]
  have hch_pos : 0 < (k - 1).choose (j - 1) := Nat.choose_pos (Nat.sub_le_sub_right hjk 1)
  rw [h1, Nat.factorization_mul hk_pos.ne' hch_pos.ne', Finsupp.add_apply]
  exact Nat.le_add_right _ _

private lemma padic_val_choose_term_ge {p k j s : ℕ} (hp : p.Prime) (hk : 2 ≤ k)
    (hj2 : 2 ≤ j) (hjk : j ≤ k) (hs : (if p = 2 then 2 else 1) ≤ s) :
    (j * s) ≥ k.factorization p - (k.choose j).factorization p + s + 1 := by
  have h_le : k.factorization p - (k.choose j).factorization p ≤ j.factorization p := by
    have h := factorization_mul_choose_ge (p := p) hk hj2 hjk
    rw [Nat.factorization_mul (by omega : j ≠ 0) (Nat.choose_pos hjk).ne', Finsupp.add_apply] at h
    omega
  have hj_pow : p ^ j.factorization p ≤ j := Nat.ordProj_le p (by omega : j ≠ 0)
  have hmain : j.factorization p + 1 ≤ (j - 1) * s := by
    set r := j.factorization p
    by_cases hp2 : p = 2
    · subst hp2
      have hbound : r + 1 ≤ 2 * (j - 1) := by
        rcases eq_or_ne r 0 with hr0 | hr0
        · omega
        · have hnat : ∀ n : ℕ, 1 ≤ n → n + 1 ≤ 2 * (2 ^ n - 1) := fun n hn ↦ by
            induction n, hn using Nat.le_induction with
            | base => norm_num
            | succ m hm ih =>
              have := Nat.le_self_pow (by omega : m ≠ 0) 2
              have : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ]; ring
              omega
          exact (hnat r (Nat.one_le_iff_ne_zero.mpr hr0)).trans
            (Nat.mul_le_mul_left 2 (Nat.sub_le_sub_right hj_pow 1))
      nlinarith [show 2 ≤ s by simpa using hs]
    · have hp3 : 3 ≤ p := by have := hp.two_le; omega
      have hr_le : r + 1 ≤ j - 1 := by
        rcases eq_or_ne r 0 with hr0 | hr0
        · omega
        · have hnat : ∀ n : ℕ, 1 ≤ n → n + 2 ≤ 3 ^ n := fun n hn ↦ by
            induction n, hn using Nat.le_induction with
            | base => norm_num
            | succ m hm ih =>
              have := Nat.le_self_pow (by omega : m ≠ 0) 3
              have : 3 ^ (m + 1) = 3 * 3 ^ m := by rw [pow_succ]; ring
              omega
          have := hnat r (Nat.one_le_iff_ne_zero.mpr hr0)
          have := Nat.pow_le_pow_left hp3 r
          omega
      nlinarith [show 1 ≤ s by simpa [hp2] using hs]
  have hj_mul : j * s = s + (j - 1) * s := by
    have h1 : j = 1 + (j - 1) := by omega
    conv_lhs => rw [h1, Nat.add_mul, one_mul]
  omega

private lemma sharp_hensel_step {d k p : ℕ} {c : Fin d → ℕ} (i₀ : Fin d)
    (hp : p.Prime) (hk : 2 ≤ k) (hc₀ : 1 ≤ c i₀) (zN : Fin d → ℕ) (N h a : ℕ)
    (hmh : (c i₀).factorization p + (if p = 2 then k.factorization p + 2 else
      k.factorization p + 1) ≤ h)
    (ha_ndvd : ¬ p ∣ a)
    (hcong : (∑ i, c i * (Function.update zN i₀ a i) ^ k) ≡ N [MOD p ^ h]) :
    ∃ a' : ℕ, ¬ p ∣ a' ∧
      (∑ i, c i * (Function.update zN i₀ a' i) ^ k) ≡ N [MOD p ^ (h + 1)] := by
  set v₀ := (c i₀).factorization p
  set τ := k.factorization p
  have hc₀_pos : c i₀ ≠ 0 := by omega
  have hvp_c : p ^ v₀ ∣ c i₀ ∧ ¬ p ^ (v₀ + 1) ∣ c i₀ :=
    ⟨Nat.ordProj_dvd _ p, Nat.pow_succ_factorization_not_dvd hc₀_pos hp⟩
  have hk_pos : k ≠ 0 := by omega
  have hvp_k : p ^ τ ∣ k ∧ ¬ p ^ (τ + 1) ∣ k :=
    ⟨Nat.ordProj_dvd _ p, Nat.pow_succ_factorization_not_dvd hk_pos hp⟩
  have hvp_prod : p ^ (v₀ + τ) ∣ k * c i₀ ∧ ¬ p ^ (v₀ + τ + 1) ∣ k * c i₀ := by
    refine ⟨by rw [pow_add, mul_comm]; exact Nat.mul_dvd_mul hvp_k.1 hvp_c.1, fun h ↦ ?_⟩
    have hfac : (k * c i₀).factorization p = τ + v₀ := by
      rw [Nat.factorization_mul hk_pos hc₀_pos, Finsupp.add_apply]
    have hle := (Nat.factorization_le_iff_dvd (pow_ne_zero _ hp.ne_zero)
      (mul_ne_zero hk_pos hc₀_pos)).mpr h p
    rw [hp.factorization_pow, Finsupp.single_eq_same, hfac] at hle; omega
  set s : ℕ := h - v₀ - τ
  have hs_ge : (if p = 2 then 2 else 1) ≤ s := by dsimp [s] at hmh ⊢; split_ifs at hmh ⊢ <;> omega
  have hs_pos : s ≠ 0 := by split_ifs at hs_ge <;> omega
  have h_eq : v₀ + τ + s = h := by dsimp [s] at hmh ⊢; split_ifs at hmh ⊢ <;> omega
  have hpow_binom : ∀ t : ℕ, c i₀ * (a + t * p ^ s) ^ k ≡
      c i₀ * a ^ k + (k * c i₀ * a ^ (k - 1)) * t * p ^ s [MOD p ^ (h + 1)] :=
    fun t ↦ binom_taylor_modEq hk fun j hj ↦ by
      have hj_lt : j + 2 ≤ k := by have := Finset.mem_range.mp hj; omega
      have hexp := padic_val_choose_term_ge hp hk (by omega : 2 ≤ j + 2) hj_lt hs_ge
      have hch_dvd : p ^ ((k.choose (j + 2)).factorization p) ∣ k.choose (j + 2) :=
        Nat.ordProj_dvd _ p
      refine (Nat.pow_dvd_pow p (by omega :
        h + 1 ≤ v₀ + (k.choose (j + 2)).factorization p + (j + 2) * s)).trans ?_
      rw [pow_add, pow_add, mul_pow, ← pow_mul, mul_comm s (j + 2),
        show c i₀ * (a ^ (k - (j + 2)) * (t ^ (j + 2) * p ^ ((j + 2) * s)) *
            k.choose (j + 2)) =
          (c i₀ * k.choose (j + 2) * p ^ ((j + 2) * s)) *
            (a ^ (k - (j + 2)) * t ^ (j + 2)) by ring]
      exact dvd_mul_of_dvd_left (mul_dvd_mul (mul_dvd_mul hvp_c.1 hch_dvd) (dvd_refl _)) _
  have ha_pow_ndvd : ¬ p ∣ a ^ (k - 1) := fun h ↦ ha_ndvd (hp.dvd_of_dvd_pow h)
  have hderiv_ndvd : ¬ p ^ (v₀ + τ + 1) ∣ k * c i₀ * a ^ (k - 1) := fun hdvd ↦
    hvp_prod.2 (((hp.coprime_iff_not_dvd.mpr ha_pow_ndvd).pow_left _).dvd_of_dvd_mul_right hdvd)
  obtain ⟨t, _, ht⟩ := hensel_congr_step hp zN i₀ N h s a (v₀ + τ) h_eq hcong
    (dvd_mul_of_dvd_left hvp_prod.1 _) hderiv_ndvd hpow_binom
  exact ⟨a + t * p ^ s, fun hpa ↦
    ha_ndvd ((Nat.dvd_add_left (dvd_mul_of_dvd_right (dvd_pow_self p hs_pos) t)).mp hpa), ht⟩

/-- Sharp Hensel lifting lower bound when $p \nmid x_{i_0}$: letting $\tau = v_p(k)$,
$\gamma = \tau + 2$ if $p = 2$ and $\tau + 1$ otherwise, and $v_0 = v_p(c_{i_0})$, if
$\sum_{i=1}^d c_i x_i^k \equiv N \pmod{p^{v_0 + \gamma}}$ and $p \nmid x_{i_0}$, then
$\mathrm{Re}(\chi_N(p)) \ge p^{-(v_0 + \gamma)(d - 1)}$. -/
theorem le_genWaringLocalFactor_re_of_sharp_hensel_sol {d k p : ℕ} {c : Fin d → ℕ}
    (hp : p.Prime) (hk : 2 ≤ k) (hd : 2 ^ k + 1 ≤ d) (hc : ∀ i, 1 ≤ c i) (N : ℕ)
    (i₀ : Fin d) (x : Fin d → ℕ) (hx₀ : ¬ p ∣ x i₀)
    (hsol : (∑ i, c i * x i ^ k) ≡
      N [MOD p ^ ((c i₀).factorization p + if p = 2 then k.factorization p + 2 else
        k.factorization p + 1)]) :
    let m := (c i₀).factorization p + if p = 2 then k.factorization p + 2 else
      k.factorization p + 1
    (p : ℝ) ^ (-((m : ℝ) * ((d - 1 : ℕ) : ℝ))) ≤ (genWaringLocalFactor c k p N).re := by
  intro m
  exact localFactor_re_ge_of_hensel_invariant hp hk hd hc N m i₀ x (fun a ↦ ¬ p ∣ a) hx₀ hsol
    fun zN h a hmh ha_ndvd hcong ↦ sharp_hensel_step i₀ hp hk (hc i₀) zN N h a hmh ha_ndvd hcong


end CircleMethod
