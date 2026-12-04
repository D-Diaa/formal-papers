module

public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.NumberTheory.Analytic.FareyArcs.Basic
import PaperLib.NumberTheory.ExponentialSum.WeylInequality
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.DiophantineApproximation.Basic

/-!
# Major-Arc Approximation and Simultaneous Diophantine Reduction for Polynomial Weyl Sums

Major-arc Euler--Maclaurin approximation and simultaneous Diophantine reduction for Weyl sums.

## Main declarations

- `CircleMethod.symPolyExpSum`, `CircleMethod.norm_symPolyExpSum_sub_majorApprox_le`,
  `CircleMethod.weylSimExp`, `CircleMethod.exists_simultaneous_rat_approx_of_polyExpSum_large`,
  `CircleMethod.exists_simultaneous_rat_approx_of_symPolyExpSum_large`.
-/

@[expose] public section

namespace CircleMethod

/-- Symmetric polynomial Weyl sum $\sum_{x = -P}^P e(\sum_{k=1}^K \alpha_k x^k)$ on $[-P, P]$. -/
noncomputable def symPolyExpSum (K P : ℕ) (α : Fin K → ℝ) : ℂ :=
  ∑ x ∈ Finset.Icc (-(P : ℤ)) (P : ℤ), stdExp (∑ k : Fin K, α k * (x : ℝ) ^ (k.val + 1))

/-- Definitional equality for `CircleMethod.symPolyExpSum`. -/
theorem symPolyExpSum_def (K P : ℕ) (α : Fin K → ℝ) :
    symPolyExpSum K P α =
      ∑ x ∈ Finset.Icc (-(P : ℤ)) (P : ℤ), stdExp (∑ k : Fin K, α k * (x : ℝ) ^ (k.val + 1)) := rfl

/-- Continuity of `CircleMethod.symPolyExpSum K P` in the frequency vector `α : Fin K → ℝ`. -/
@[fun_prop]
theorem continuous_symPolyExpSum (K P : ℕ) : Continuous (symPolyExpSum K P) := by
  rw [show symPolyExpSum K P = fun α ↦ ∑ x ∈ Finset.Icc (-(P : ℤ)) (P : ℤ),
    stdExp (∑ k : Fin K, α k * (x : ℝ) ^ (k.val + 1)) from funext (symPolyExpSum_def K P)]
  fun_prop

/-- Trivial upper bound $\lvert\mathrm{symPolyExpSum}(K, P, \alpha)\rvert \le 2 P + 1$. -/
theorem norm_symPolyExpSum_le (K P : ℕ) (α : Fin K → ℝ) :
    ‖symPolyExpSum K P α‖ ≤ 2 * (P : ℝ) + 1 := by
  rw [symPolyExpSum_def]
  have h1 : ‖∑ x ∈ Finset.Icc (-(P : ℤ)) (P : ℤ),
      stdExp (∑ k : Fin K, α k * (x : ℝ) ^ (k.val + 1))‖ ≤
      ((Finset.Icc (-(P : ℤ)) (P : ℤ)).card : ℝ) := (norm_sum_le _ _).trans (by simp)
  refine h1.trans_eq ?_
  rw [Int.card_Icc, show ((P : ℤ) + 1 - -(P : ℤ)).toNat = 2 * P + 1 by omega]; push_cast; ring

/-- Coordinatewise $1$-periodicity of `CircleMethod.symPolyExpSum` in each frequency $\alpha_k$. -/
theorem symPolyExpSum_periodic (K P : ℕ) (α : Fin K → ℝ) (k₀ : Fin K) :
    symPolyExpSum K P (Function.update α k₀ (α k₀ + 1)) = symPolyExpSum K P α := by
  simp only [symPolyExpSum_def]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hsum : (∑ k : Fin K, Function.update α k₀ (α k₀ + 1) k * (x : ℝ) ^ (k.val + 1)) =
      (∑ k : Fin K, α k * (x : ℝ) ^ (k.val + 1)) + ((x ^ (k₀.val + 1) : ℤ) : ℝ) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₀), ← Finset.add_sum_erase _
      (fun k : Fin K ↦ α k * (x : ℝ) ^ (k.val + 1)) (Finset.mem_univ k₀),
      Function.update_self, Finset.sum_congr rfl fun k hk ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]]
    push_cast; ring
  rw [hsum, stdExp_add_intCast]

private lemma abs_pow_sub_pow_le_signed {x y B : ℝ}
    (hx : |x| ≤ B) (hy : |y| ≤ B) (n : ℕ) :
    |x ^ n - y ^ n| ≤ (n : ℝ) * B ^ (n - 1) * |x - y| := by
  have hB0 : 0 ≤ B := (abs_nonneg x).trans hx
  induction n with
  | zero => simp
  | succ n ih =>
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · have hB_pow : B * B ^ (n - 1) = B ^ n := by
        simpa [Nat.sub_add_cancel (Nat.pos_of_ne_zero hn0)] using (pow_succ' B (n - 1)).symm
      rw [show x ^ (n + 1) - y ^ (n + 1) = x * (x ^ n - y ^ n) + (x - y) * y ^ n by ring]
      have hyn : |y ^ n| ≤ B ^ n := (abs_pow y n).symm ▸ pow_le_pow_left₀ (abs_nonneg y) hy n
      have htri : |x * (x ^ n - y ^ n) + (x - y) * y ^ n| ≤
          |x| * |x ^ n - y ^ n| + |x - y| * |y ^ n| := by
        rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      exact htri.trans ((add_le_add (mul_le_mul hx ih (abs_nonneg _) hB0)
        (mul_le_mul_of_nonneg_left hyn (abs_nonneg _))).trans_eq (by
          rw [show B * ((n : ℝ) * B ^ (n - 1) * |x - y|) + |x - y| * B ^ n =
            ((n : ℝ) * (B * B ^ (n - 1)) + B ^ n) * |x - y| by ring, hB_pow]
          push_cast; ring))

private lemma stdExp_poly_div_add_block {K q : ℕ} (a : Fin K → ℤ) (β : Fin K → ℝ)
    (base : ℤ) (u : ℕ) :
    stdExp (∑ k : Fin K, ((a k : ℝ) / q + β k) * (((base + (u : ℤ)) : ℤ) : ℝ) ^ (k.val + 1)) =
      stdExp ((∑ k : Fin K, (a k : ℝ) * ((base + (u : ℤ) : ℤ) : ℝ) ^ (k.val + 1)) / (q : ℝ)) *
        stdExp (∑ k : Fin K, β k * (((base + (u : ℤ)) : ℤ) : ℝ) ^ (k.val + 1)) := by
  rw [← stdExp_add]; congr 1; rw [Finset.sum_div, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma stdExp_completeSum_shift {K q : ℕ} (hq : 1 ≤ q) (a : Fin K → ℤ) (base : ℤ) :
    ∑ u ∈ Finset.range q,
        stdExp ((∑ k : Fin K, (a k : ℝ) * (((base + (u : ℤ)) : ℤ) : ℝ) ^ (k.val + 1)) / (q : ℝ)) =
      ∑ u ∈ Finset.range q,
        stdExp ((∑ k : Fin K, (a k : ℝ) * (u : ℝ) ^ (k.val + 1)) / (q : ℝ)) := by
  have hq0 : (0 : ℤ) < q := by omega
  have hqR_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let φ : ℕ → ℕ := fun u ↦ ((base + (u : ℤ)) % (q : ℤ)).toNat
  refine Finset.sum_nbij φ (fun _ _ ↦ Finset.mem_range.mpr
    ((Int.toNat_lt (Int.emod_nonneg _ hq0.ne')).mpr (Int.emod_lt_of_pos _ hq0))) ?_ ?_ ?_
  · intro u₁ hu₁ u₂ hu₂ heq
    rw [Finset.mem_coe, Finset.mem_range] at hu₁ hu₂
    have h1 := Int.toNat_of_nonneg (Int.emod_nonneg (base + (u₁ : ℤ)) hq0.ne')
    have h2 := Int.toNat_of_nonneg (Int.emod_nonneg (base + (u₂ : ℤ)) hq0.ne')
    have hmod : (base + (u₁ : ℤ)) % (q : ℤ) = (base + (u₂ : ℤ)) % (q : ℤ) := by
      dsimp [φ] at heq; omega
    have hsub := Int.ModEq.dvd (Int.ModEq.symm hmod)
    rw [show (base + (u₁ : ℤ)) - (base + (u₂ : ℤ)) = (u₁ : ℤ) - (u₂ : ℤ) by ring] at hsub
    rcases hsub with ⟨t, ht⟩
    have hlt : |(u₁ : ℤ) - (u₂ : ℤ)| < q := abs_lt.mpr (by omega)
    have ht0 : t = 0 := by
      by_contra ht_ne; have := Int.one_le_abs ht_ne
      rw [ht, abs_mul, abs_of_nonneg (Int.natCast_nonneg q)] at hlt; nlinarith
    rw [ht0, mul_zero] at ht; omega
  · intro r hr
    rw [Finset.mem_coe, Finset.mem_range] at hr; rw [Set.mem_image]
    let u : ℕ := (((r : ℤ) - base) % (q : ℤ)).toNat
    refine ⟨u, Finset.mem_coe.mpr (Finset.mem_range.mpr
      ((Int.toNat_lt (Int.emod_nonneg _ hq0.ne')).mpr (Int.emod_lt_of_pos _ hq0))), ?_⟩
    have hu_eq : (u : ℤ) = ((r : ℤ) - base) % (q : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ hq0.ne')
    have hmod : (base + (u : ℤ)) % (q : ℤ) = (r : ℤ) := by
      rw [hu_eq, Int.add_emod, Int.emod_emod, ← Int.add_emod,
        show base + ((r : ℤ) - base) = (r : ℤ) by ring,
        Int.emod_eq_of_lt (Int.natCast_nonneg r) (by omega)]
    dsimp [φ]; rw [hmod, Int.toNat_natCast]
  · intro u _
    have hmod : (base + (u : ℤ)) ≡ ((φ u : ℕ) : ℤ) [ZMOD (q : ℤ)] := by
      rw [show ((φ u : ℕ) : ℤ) = (base + (u : ℤ)) % (q : ℤ) from
        Int.toNat_of_nonneg (Int.emod_nonneg _ hq0.ne')]
      exact (Int.mod_modEq _ _).symm
    rcases Finset.dvd_sum (s := Finset.univ) (fun k : Fin K ↦ fun _ ↦
      dvd_mul_of_dvd_right (Int.ModEq.dvd (hmod.pow (k.val + 1)).symm) (a k)) with ⟨t, ht⟩
    have htR : ∑ k : Fin K, (a k : ℝ) * ((((base + (u : ℤ)) : ℤ) : ℝ) ^ (k.val + 1) -
        ((φ u : ℕ) : ℝ) ^ (k.val + 1)) = (q : ℝ) * (t : ℝ) := by exact_mod_cast ht
    have hdiff : (∑ k : Fin K, (a k : ℝ) * (((base + (u : ℤ)) : ℤ) : ℝ) ^ (k.val + 1)) -
        (∑ k : Fin K, (a k : ℝ) * ((φ u : ℕ) : ℝ) ^ (k.val + 1)) = (q : ℝ) * (t : ℝ) := by
      rw [← Finset.sum_sub_distrib]; simpa only [mul_sub] using htR
    rw [show (∑ k : Fin K, (a k : ℝ) * (((base + (u : ℤ)) : ℤ) : ℝ) ^ (k.val + 1)) / (q : ℝ) =
      (∑ k : Fin K, (a k : ℝ) * ((φ u : ℕ) : ℝ) ^ (k.val + 1)) / (q : ℝ) + (t : ℝ) by
        rw [show (∑ k : Fin K, (a k : ℝ) * (((base + (u : ℤ)) : ℤ) : ℝ) ^ (k.val + 1)) =
          (∑ k : Fin K, (a k : ℝ) * ((φ u : ℕ) : ℝ) ^ (k.val + 1)) + (q : ℝ) * (t : ℝ) by
            linarith, add_div, mul_div_cancel_left₀ _ hqR_ne], stdExp_add_intCast]

private lemma intervalIntegral_blocks_from (a₀ : ℝ) (q L : ℕ) {f : ℝ → ℂ} (hf : Continuous f) :
    ∫ z in a₀..(a₀ + ((L * q : ℕ) : ℝ)), f z =
      ∑ j ∈ Finset.range L,
        ∫ z in (a₀ + ((j * q : ℕ) : ℝ))..(a₀ + (((j + 1) * q : ℕ) : ℝ)), f z := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ, ← ih]
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)).symm

private lemma sum_Ico_blocks_int (a₀ : ℤ) (q L : ℕ) (f : ℤ → ℂ) :
    ∑ x ∈ Finset.Ico a₀ (a₀ + (L * q : ℕ)), f x =
      ∑ j ∈ Finset.range L, ∑ u ∈ Finset.range q, f (a₀ + (j * q : ℕ) + (u : ℤ)) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ, ← ih]
    have hmul : (((L + 1) * q : ℕ) : ℤ) = ((L * q : ℕ) : ℤ) + (q : ℤ) := by
      exact_mod_cast Nat.succ_mul L q
    rw [show Finset.Ico a₀ (a₀ + ((L + 1) * q : ℕ)) = Finset.Ico a₀ (a₀ + (L * q : ℕ)) ∪
          Finset.Ico (a₀ + (L * q : ℕ)) (a₀ + ((L + 1) * q : ℕ)) by
        ext x; simp only [Finset.mem_Ico, Finset.mem_union]; omega,
      Finset.sum_union (Finset.disjoint_left.mpr fun _ h₁ h₂ ↦ by
        rw [Finset.mem_Ico] at h₁ h₂; omega)]
    exact congrArg (_ + ·) ((Finset.sum_nbij (fun u : ℕ ↦ a₀ + (L * q : ℕ) + (u : ℤ))
      (fun u hu ↦ by rw [Finset.mem_range] at hu; rw [Finset.mem_Ico]; omega)
      (fun _ _ _ _ heq ↦ by dsimp only at heq; omega)
      (fun x hx ↦ ⟨(x - (a₀ + (L * q : ℕ))).toNat, Finset.mem_coe.mpr (Finset.mem_range.mpr
        (by rw [Finset.mem_coe, Finset.mem_Ico] at hx; omega)),
        by dsimp only; rw [Finset.mem_coe, Finset.mem_Ico] at hx; omega⟩)
      fun _ _ ↦ rfl).symm)

private lemma norm_poly_major_cell_le {K P q : ℕ} (hq : 1 ≤ q) (a : Fin K → ℤ) (β : Fin K → ℝ)
    (base : ℤ) (hbase_lo : -(P : ℤ) ≤ base) (hbase_hi : base + (q : ℤ) ≤ (P : ℤ))
    {u : ℕ} (hu : u < q) :
    ‖stdExp ((∑ k : Fin K, (a k : ℝ) * (((base + (u : ℤ)) : ℤ) : ℝ) ^ (k.val + 1)) / (q : ℝ)) *
        stdExp (∑ k : Fin K, β k * (((base + (u : ℤ)) : ℤ) : ℝ) ^ (k.val + 1)) -
      (q : ℂ)⁻¹ *
        stdExp ((∑ k : Fin K, (a k : ℝ) * (((base + (u : ℤ)) : ℤ) : ℝ) ^ (k.val + 1)) / (q : ℝ)) *
        ∫ z in (base : ℝ)..((base : ℝ) + (q : ℝ)),
          stdExp (∑ k : Fin K, β k * z ^ (k.val + 1))‖ ≤
      2 * Real.pi * (q : ℝ) * ∑ k : Fin K, (k.val + 1 : ℝ) * |β k| * (P : ℝ) ^ k.val := by
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hqC_ne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let φ : ℝ → ℂ := fun z ↦ stdExp (∑ k : Fin K, β k * z ^ (k.val + 1))
  have hφ_cont : Continuous φ := by dsimp [φ]; fun_prop
  set m : ℤ := base + (u : ℤ)
  set c : ℂ := stdExp ((∑ k : Fin K, (a k : ℝ) * (m : ℝ) ^ (k.val + 1)) / (q : ℝ))
  have hlen : ((base : ℝ) + (q : ℝ)) - (base : ℝ) = (q : ℝ) := by ring
  have hconst_int : φ (m : ℝ) =
      (q : ℂ)⁻¹ * ∫ _z in (base : ℝ)..((base : ℝ) + (q : ℝ)), φ (m : ℝ) := by
    rw [intervalIntegral.integral_const, hlen, Complex.real_smul, Complex.ofReal_natCast,
      ← mul_assoc, inv_mul_cancel₀ hqC_ne, one_mul]
  have hrew : c * φ (m : ℝ) - (q : ℂ)⁻¹ * c * ∫ z in (base : ℝ)..((base : ℝ) + (q : ℝ)), φ z =
      (q : ℂ)⁻¹ * c * ∫ z in (base : ℝ)..((base : ℝ) + (q : ℝ)), (φ (m : ℝ) - φ z) := by
    nth_rw 1 [hconst_int]; rw [intervalIntegral.integral_sub intervalIntegrable_const
      (hφ_cont.intervalIntegrable _ _)]; ring
  change ‖c * φ (m : ℝ) - (q : ℂ)⁻¹ * c * ∫ z in (base : ℝ)..((base : ℝ) + (q : ℝ)), φ z‖ ≤ _
  rw [hrew, norm_mul, norm_mul, norm_inv, Complex.norm_natCast, norm_stdExp, mul_one]
  have hle : (base : ℝ) ≤ (base : ℝ) + (q : ℝ) := by linarith
  have hm_abs : |(m : ℝ)| ≤ (P : ℝ) :=
    abs_le.mpr ⟨by exact_mod_cast (by omega : -(P : ℤ) ≤ m),
      by exact_mod_cast (by omega : m ≤ (P : ℤ))⟩
  have hpt : ∀ z ∈ Set.uIoc (base : ℝ) ((base : ℝ) + (q : ℝ)),
      ‖φ (m : ℝ) - φ z‖ ≤
        2 * Real.pi * (q : ℝ) * ∑ k : Fin K, (k.val + 1 : ℝ) * |β k| * (P : ℝ) ^ k.val := by
    intro z hz; rw [Set.uIoc_of_le hle] at hz
    have hlo : -((P : ℝ)) ≤ (base : ℝ) := by exact_mod_cast hbase_lo
    have hhi : (base : ℝ) + (q : ℝ) ≤ (P : ℝ) := by exact_mod_cast hbase_hi
    have hz_abs : |z| ≤ (P : ℝ) := abs_le.mpr ⟨by linarith [hz.1], by linarith [hz.2]⟩
    have hm_lo : (base : ℝ) ≤ (m : ℝ) := by
      dsimp [m]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) u]
    have hm_hi : (m : ℝ) ≤ (base : ℝ) + (q : ℝ) := by
      dsimp [m]; push_cast; linarith [show (u : ℝ) ≤ q by exact_mod_cast hu.le]
    have hdiff : |(m : ℝ) - z| ≤ (q : ℝ) := abs_le.mpr ⟨by linarith [hz.2], by linarith [hz.1]⟩
    have hpoly : |(∑ k : Fin K, β k * (m : ℝ) ^ (k.val + 1)) -
        (∑ k : Fin K, β k * z ^ (k.val + 1))| ≤
        (q : ℝ) * ∑ k : Fin K, (k.val + 1 : ℝ) * |β k| * (P : ℝ) ^ k.val := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
      rw [← mul_sub, abs_mul]
      have hpow := abs_pow_sub_pow_le_signed hm_abs hz_abs (k.val + 1)
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at hpow
      exact (mul_le_mul_of_nonneg_left (hpow.trans (mul_le_mul_of_nonneg_left hdiff
        (by positivity))) (abs_nonneg _)).trans_eq (by ring)
    exact (norm_stdExp_sub_stdExp_le _ _).trans
      ((mul_le_mul_of_nonneg_left hpoly (by positivity)).trans_eq (by ring))
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  rw [abs_of_nonneg (sub_nonneg.mpr hle), hlen] at hint
  exact (mul_le_mul_of_nonneg_left hint (by positivity)).trans_eq (by field_simp [hq_pos.ne'])

/-- Degree-$K$ major-arc Euler--Maclaurin approximation on $[-P, P]$: for $q \ge 1$,
$a : \mathrm{Fin}\,K \to \mathbb{Z}$, and $\beta : \mathrm{Fin}\,K \to \mathbb{R}$,
`symPolyExpSum K P (a / q + β)` is within $q (3 + 4\pi \sum_{k=1}^K k |\beta_k| P^k)$ of
$q^{-1} S(q; a) \int_{-P}^P e(\sum \beta_k z^k)\, dz$. -/
theorem norm_symPolyExpSum_sub_majorApprox_le {K P q : ℕ} (hq : 1 ≤ q)
    (a : Fin K → ℤ) (β : Fin K → ℝ) :
    ‖symPolyExpSum K P (fun k ↦ (a k : ℝ) / q + β k) -
        (q : ℂ)⁻¹ * (∑ u ∈ Finset.range q,
            stdExp ((∑ k : Fin K, (a k : ℝ) * (u : ℝ) ^ (k.val + 1)) / (q : ℝ))) *
          (∫ z in (-(P : ℝ))..(P : ℝ), stdExp (∑ k : Fin K, β k * z ^ (k.val + 1)))‖ ≤
      (q : ℝ) *
        (3 + 4 * Real.pi * ∑ k : Fin K, (k.val + 1 : ℝ) * |β k| * (P : ℝ) ^ (k.val + 1)) := by
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  let S : ℂ := ∑ u ∈ Finset.range q,
    stdExp ((∑ k : Fin K, (a k : ℝ) * (u : ℝ) ^ (k.val + 1)) / (q : ℝ))
  let φ : ℝ → ℂ := fun z ↦ stdExp (∑ k : Fin K, β k * z ^ (k.val + 1))
  have hφ_cont : Continuous φ := by dsimp [φ]; fun_prop
  set L : ℕ := (2 * P) / q; have hLq_le : L * q ≤ 2 * P := Nat.div_mul_le_self (2 * P) q
  have hrem_lt : 2 * P - L * q < q := by
    have hmod := Nat.mod_lt (2 * P) hq; have hdiv := Nat.div_add_mod (2 * P) q
    have hcomm : q * ((2 * P) / q) = L * q := Nat.mul_comm q L; omega
  have hsum_split : symPolyExpSum K P (fun k ↦ (a k : ℝ) / q + β k) =
      (∑ j ∈ Finset.range L, ∑ u ∈ Finset.range q,
        stdExp ((∑ k : Fin K, (a k : ℝ) * (((-(P : ℤ) + (j * q : ℕ) + (u : ℤ)) : ℤ) : ℝ) ^
          (k.val + 1)) / (q : ℝ)) * φ (((-(P : ℤ) + (j * q : ℕ) + (u : ℤ)) : ℤ) : ℝ)) +
      ∑ x ∈ Finset.Icc (-(P : ℤ) + (L * q : ℕ)) (P : ℤ),
        stdExp (∑ k : Fin K, ((a k : ℝ) / q + β k) * (x : ℝ) ^ (k.val + 1)) := by
    rw [symPolyExpSum_def]
    have hunion : Finset.Icc (-(P : ℤ)) (P : ℤ) =
        Finset.Ico (-(P : ℤ)) (-(P : ℤ) + (L * q : ℕ)) ∪
          Finset.Icc (-(P : ℤ) + (L * q : ℕ)) (P : ℤ) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.Ico (-(P : ℤ)) (-(P : ℤ) + (L * q : ℕ)))
        (Finset.Icc (-(P : ℤ) + (L * q : ℕ)) (P : ℤ)) :=
      Finset.disjoint_left.mpr fun _ h₁ h₂ ↦ by
        rw [Finset.mem_Ico] at h₁; rw [Finset.mem_Icc] at h₂; omega
    rw [hunion, Finset.sum_union hdisj, sum_Ico_blocks_int (-(P : ℤ)) q L]
    exact congrArg (· + _) (Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun u _ ↦
      stdExp_poly_div_add_block a β (-(P : ℤ) + (j * q : ℕ)) u)
  have hint_split : (q : ℂ)⁻¹ * S * (∫ z in (-(P : ℝ))..(P : ℝ), φ z) =
      (∑ j ∈ Finset.range L, ∑ u ∈ Finset.range q,
        (q : ℂ)⁻¹ *
          stdExp ((∑ k : Fin K, (a k : ℝ) * (((-(P : ℤ) + (j * q : ℕ) + (u : ℤ)) : ℤ) : ℝ) ^
            (k.val + 1)) / (q : ℝ)) *
          ∫ z in ((-(P : ℤ) + (j * q : ℕ) : ℤ) : ℝ)..
              (((-(P : ℤ) + (j * q : ℕ) : ℤ) : ℝ) + (q : ℝ)), φ z) +
      (q : ℂ)⁻¹ * S * ∫ z in (-(P : ℝ) + ((L * q : ℕ) : ℝ))..(P : ℝ), φ z := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (b := -(P : ℝ) + ((L * q : ℕ) : ℝ)) (hφ_cont.intervalIntegrable _ _)
      (hφ_cont.intervalIntegrable _ _), mul_add,
      intervalIntegral_blocks_from (-(P : ℝ)) q L hφ_cont, Finset.mul_sum]
    refine congrArg (· + _) (Finset.sum_congr rfl fun j _ ↦ ?_)
    have hS_shift := (stdExp_completeSum_shift hq a (-(P : ℤ) + (j * q : ℕ))).symm
    have ha_eq : -(P : ℝ) + ((j * q : ℕ) : ℝ) = ((-(P : ℤ) + (j * q : ℕ) : ℤ) : ℝ) := by
      push_cast; ring
    have hb_eq : -(P : ℝ) + (((j + 1) * q : ℕ) : ℝ) =
        (((-(P : ℤ) + (j * q : ℕ) : ℤ) : ℝ) + (q : ℝ)) := by push_cast; ring
    rw [ha_eq, hb_eq, show S = _ from hS_shift, Finset.mul_sum, Finset.sum_mul]
  let M_err : ℂ := ∑ j ∈ Finset.range L, ∑ u ∈ Finset.range q,
    (stdExp ((∑ k : Fin K, (a k : ℝ) * (((-(P : ℤ) + (j * q : ℕ) + (u : ℤ)) : ℤ) : ℝ) ^
        (k.val + 1)) / (q : ℝ)) * φ (((-(P : ℤ) + (j * q : ℕ) + (u : ℤ)) : ℤ) : ℝ) -
      (q : ℂ)⁻¹ * stdExp ((∑ k : Fin K, (a k : ℝ) *
        (((-(P : ℤ) + (j * q : ℕ) + (u : ℤ)) : ℤ) : ℝ) ^ (k.val + 1)) / (q : ℝ)) *
        ∫ z in ((-(P : ℤ) + (j * q : ℕ) : ℤ) : ℝ)..
            (((-(P : ℤ) + (j * q : ℕ) : ℤ) : ℝ) + (q : ℝ)), φ z)
  let R₁ : ℂ := ∑ x ∈ Finset.Icc (-(P : ℤ) + (L * q : ℕ)) (P : ℤ),
    stdExp (∑ k : Fin K, ((a k : ℝ) / q + β k) * (x : ℝ) ^ (k.val + 1))
  let R₂ : ℂ := (q : ℂ)⁻¹ * S * ∫ z in (-(P : ℝ) + ((L * q : ℕ) : ℝ))..(P : ℝ), φ z
  have hdiff : symPolyExpSum K P (fun k ↦ (a k : ℝ) / q + β k) -
      (q : ℂ)⁻¹ * S * (∫ z in (-(P : ℝ))..(P : ℝ), φ z) = M_err + R₁ - R₂ := by
    rw [hsum_split, hint_split]; dsimp [M_err, R₁, R₂]; simp only [Finset.sum_sub_distrib]; ring
  have hR₁ : ‖R₁‖ ≤ 2 * (q : ℝ) := by
    have hcard : (Finset.Icc (-(P : ℤ) + (L * q : ℕ)) (P : ℤ)).card ≤ q := by
      rw [Int.card_Icc]; omega
    have h1 : ‖R₁‖ ≤ ((Finset.Icc (-(P : ℤ) + (L * q : ℕ)) (P : ℤ)).card : ℝ) :=
      (norm_sum_le _ _).trans (by simp)
    exact h1.trans ((by exact_mod_cast hcard : _ ≤ (q : ℝ)).trans (by linarith))
  have hR₂ : ‖R₂‖ ≤ (q : ℝ) := by
    have hS_le : ‖S‖ ≤ (q : ℝ) := (norm_sum_le _ _).trans (by simp)
    have hmod_le : ‖(q : ℂ)⁻¹ * S‖ ≤ 1 := by
      rw [norm_mul, norm_inv, Complex.norm_natCast]
      exact (mul_le_mul_of_nonneg_left hS_le (by positivity)).trans_eq (inv_mul_cancel₀ hq_pos.ne')
    have hint_le : ‖∫ z in (-(P : ℝ) + ((L * q : ℕ) : ℝ))..(P : ℝ), φ z‖ ≤ (q : ℝ) := by
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (C := 1)
        (a := -(P : ℝ) + ((L * q : ℕ) : ℝ)) (b := (P : ℝ)) (f := φ) fun _ _ ↦ (norm_stdExp _).le
      have hleR : -(P : ℝ) + ((L * q : ℕ) : ℝ) ≤ (P : ℝ) := by
        have : ((L * q : ℕ) : ℝ) ≤ 2 * (P : ℝ) := by exact_mod_cast hLq_le
        linarith
      have hsubR : (P : ℝ) - (-(P : ℝ) + ((L * q : ℕ) : ℝ)) ≤ (q : ℝ) := by
        have : ((2 * P - L * q : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast hrem_lt.le
        rw [Nat.cast_sub hLq_le, Nat.cast_mul, Nat.cast_ofNat] at this; linarith
      rw [abs_of_nonneg (sub_nonneg.mpr hleR)] at h1; linarith
    exact (norm_mul _ _).trans_le
      ((mul_le_mul hmod_le hint_le (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
  have hM : ‖M_err‖ ≤
      (q : ℝ) * (4 * Real.pi * ∑ k : Fin K, (k.val + 1 : ℝ) * |β k| * (P : ℝ) ^ (k.val + 1)) := by
    set C_cell : ℝ := 2 * Real.pi * (q : ℝ) *
      ∑ k : Fin K, (k.val + 1 : ℝ) * |β k| * (P : ℝ) ^ k.val
    have hsum1 : ‖M_err‖ ≤ ((L * q : ℕ) : ℝ) * C_cell := by
      have h1 : ‖M_err‖ ≤ ∑ _j ∈ Finset.range L, ∑ _u ∈ Finset.range q, C_cell :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj ↦
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun u hu ↦ by
            rw [Finset.mem_range] at hj hu
            have hnat : j * q + q ≤ 2 * P := by
              have := (Nat.mul_le_mul_right q hj).trans hLq_le; linarith
            have hZ : ((j * q : ℕ) : ℤ) + (q : ℤ) ≤ 2 * (P : ℤ) := by exact_mod_cast hnat
            exact norm_poly_major_cell_le hq a β (-(P : ℤ) + (j * q : ℕ)) (by omega)
              (by omega) hu))
      exact h1.trans_eq (by simp [mul_assoc])
    have hC_nn : 0 ≤ C_cell :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity)
    have hLqR : ((L * q : ℕ) : ℝ) ≤ 2 * (P : ℝ) := by exact_mod_cast hLq_le
    refine (hsum1.trans (mul_le_mul_of_nonneg_right hLqR hC_nn)).trans_eq ?_
    dsimp [C_cell]
    rw [show (2 * (P : ℝ)) * (2 * Real.pi * (q : ℝ) *
        ∑ k : Fin K, (k.val + 1 : ℝ) * |β k| * (P : ℝ) ^ k.val) =
        (q : ℝ) * (4 * Real.pi *
          ((P : ℝ) * ∑ k : Fin K, (k.val + 1 : ℝ) * |β k| * (P : ℝ) ^ k.val)) by ring,
      Finset.mul_sum]
    exact congrArg (fun x ↦ (q : ℝ) * (4 * Real.pi * x))
      (Finset.sum_congr rfl fun _ _ ↦ by rw [pow_succ]; ring)
  change ‖symPolyExpSum K P (fun k ↦ (a k : ℝ) / q + β k) -
    (q : ℂ)⁻¹ * S * (∫ z in (-(P : ℝ))..(P : ℝ), φ z)‖ ≤ _; rw [hdiff]
  exact ((norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
    ((add_le_add (add_le_add hM hR₁) hR₂).trans_eq (by ring))

/-- Recursive simultaneous Weyl exponent (`weylSimExp 0 = 1`, `weylSimExp 1 = 1`, and for $K \ge 1$,
`weylSimExp (K + 1) = (3 * K + 3) * (2 ^ (K + 1) + 1) * weylSimExp K + 2 ^ (K + 2)`). -/
def weylSimExp : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | K + 2 => (3 * (K + 1) + 3) * (2 ^ (K + 2) + 1) * weylSimExp (K + 1) + 2 ^ (K + 3)

/-- Positivity of `CircleMethod.weylSimExp`. -/
theorem weylSimExp_pos : ∀ K : ℕ, 1 ≤ weylSimExp K
  | 0 => le_rfl
  | 1 => le_rfl
  | K + 2 => by rw [weylSimExp]; have := Nat.one_le_two_pow (n := K + 3); omega

private lemma weylSimExp_step (K : ℕ) (hK : 1 ≤ K) :
    weylSimExp (K + 1) = (3 * K + 3) * (2 ^ (K + 1) + 1) * weylSimExp K + 2 ^ (K + 2) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hK; rw [show 1 + m = m + 1 by omega, weylSimExp]

private lemma poly_of_fin_eval {K : ℕ} (α : Fin K → ℝ) :
    ∃ P : Polynomial ℝ, P.natDegree ≤ K ∧ (∀ k : Fin K, P.coeff (k.val + 1) = α k) ∧
      ∀ x : ℝ, P.eval x = ∑ k : Fin K, α k * x ^ (k.val + 1) := by
  let P : Polynomial ℝ := ∑ k : Fin K, Polynomial.C (α k) * Polynomial.X ^ (k.val + 1)
  refine ⟨P, (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun k _ ↦
      (Polynomial.natDegree_C_mul_X_pow_le (α k) (k.val + 1)).trans (by omega)),
    fun k ↦ ?_, fun x ↦ ?_⟩
  · have hsum : P.coeff (k.val + 1) =
        ∑ j : Fin K, (Polynomial.C (α j) * Polynomial.X ^ (j.val + 1)).coeff (k.val + 1) := by
      dsimp [P]; exact Finset.induction_on (Finset.univ : Finset (Fin K)) (by simp)
        fun a s ha ih ↦ by rw [Finset.sum_insert ha, Polynomial.coeff_add, ih, Finset.sum_insert ha]
    rw [hsum, Finset.sum_eq_single k (fun j _ hjk ↦ by
      have : k.val + 1 ≠ j.val + 1 := fun h ↦ hjk (Fin.ext (by omega))
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right_iff.mpr (by omega),
        mul_zero]) (fun hk ↦ absurd (Finset.mem_univ k) hk)]
    simp
  · have hsum : P.eval x =
        ∑ k : Fin K, (Polynomial.C (α k) * Polynomial.X ^ (k.val + 1)).eval x := by
      dsimp [P]; exact Finset.induction_on (Finset.univ : Finset (Fin K)) (by simp)
        fun a s ha ih ↦ by rw [Finset.sum_insert ha, Polynomial.eval_add, ih, Finset.sum_insert ha]
    rw [hsum]; simp

private lemma abel_summation_stdExp_bound (M : ℕ) (f : ℕ → ℂ) (g : ℕ → ℂ) :
    ‖∑ y ∈ Finset.range M, f y * g y‖ ≤
      (‖g (M - 1)‖ + ∑ y ∈ Finset.range (M - 1), ‖g (y + 1) - g y‖) *
        (Finset.range (M + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos M)⟩
          (fun m ↦ ‖∑ y ∈ Finset.range m, f y‖) := by
  let S : ℕ → ℂ := fun m ↦ ∑ y ∈ Finset.range m, f y
  let Mmax : ℝ := (Finset.range (M + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos M)⟩
    (fun m ↦ ‖S m‖)
  have hMmax_le : ∀ m ≤ M, ‖S m‖ ≤ Mmax := fun m hm ↦
    Finset.le_sup' (fun m ↦ ‖S m‖) (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))
  cases M with
  | zero =>
    have hMmax_nn : 0 ≤ Mmax := (norm_nonneg (S 0)).trans (hMmax_le 0 le_rfl)
    simp only [Finset.range_zero, Finset.sum_empty, norm_zero]; positivity
  | succ M =>
    have hident : ∑ y ∈ Finset.range (M + 1), f y * g y =
        S (M + 1) * g M - ∑ y ∈ Finset.range M, S (y + 1) * (g (y + 1) - g y) := by
      clear hMmax_le Mmax
      induction M with
      | zero => simp [S]
      | succ M ih =>
        rw [Finset.sum_range_succ, ih, Finset.sum_range_succ,
          show S (M + 2) = S (M + 1) + f (M + 1) from Finset.sum_range_succ f (M + 1)]; ring
    have h1 : ‖S (M + 1) * g M‖ ≤ ‖g M‖ * Mmax := by
      rw [norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left (hMmax_le (M + 1) le_rfl) (norm_nonneg _)
    have h2 : ‖∑ y ∈ Finset.range M, S (y + 1) * (g (y + 1) - g y)‖ ≤
        (∑ y ∈ Finset.range M, ‖g (y + 1) - g y‖) * Mmax := by
      rw [Finset.sum_mul]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun y hy ↦ by
        rw [norm_mul, mul_comm]
        exact mul_le_mul_of_nonneg_left
          (hMmax_le (y + 1) (Nat.succ_le_succ (Finset.mem_range.mp hy).le)) (norm_nonneg _))
    rw [hident]
    exact (norm_sub_le _ _).trans ((add_le_add h1 h2).trans_eq (by
      change ‖g M‖ * Mmax + (∑ y ∈ Finset.range M, ‖g (y + 1) - g y‖) * Mmax =
        (‖g M‖ + ∑ y ∈ Finset.range M, ‖g (y + 1) - g y‖) * Mmax; ring))

private lemma sum_Ico_nat_eq_sum_range_residues {N q : ℕ} (hq : 1 ≤ q) (F : ℕ → ℂ) :
    ∑ x ∈ Finset.range N, F x =
      ∑ r ∈ Finset.range q, ∑ y ∈ Finset.range ((N + q - 1 - r) / q), F (q * y + r) := by
  have hlen : ∀ r < q, ∀ y, q * y + r < N ↔ y < (N + q - 1 - r) / q := fun r hr y ↦ by
    constructor
    · intro h
      have : y * q = q * y := Nat.mul_comm y q
      have hdiv := Nat.div_le_div_right (c := q) (by omega : y * q + q ≤ N + q - 1 - r)
      rw [show y * q + q = (y + 1) * q by ring, Nat.mul_div_cancel _ hq] at hdiv; omega
    · intro h
      have h1 : (y + 1) * q ≤ N + q - 1 - r :=
        (Nat.mul_le_mul_right q h).trans (Nat.div_mul_le_self _ q)
      have : (y + 1) * q = q * y + q := by ring
      omega
  rw [← Finset.sum_sigma (Finset.range q) (fun r ↦ Finset.range ((N + q - 1 - r) / q))
    (fun p ↦ F (q * p.2 + p.1))]
  refine (Finset.sum_nbij (fun p : Σ _ : ℕ, ℕ ↦ q * p.2 + p.1) ?_ ?_ ?_ fun _ _ ↦ rfl).symm
  · intro p hp; rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range] at hp
    rw [Finset.mem_range]; exact (hlen p.1 hp.1 p.2).mpr hp.2
  · intro p₁ hp₁ p₂ hp₂ heq
    rw [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range, Finset.mem_range] at hp₁ hp₂
    dsimp only at heq
    have hr : p₁.1 = p₂.1 := by
      have h1 : (q * p₁.2 + p₁.1) % q = p₁.1 := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hp₁.1]
      have h2 : (q * p₂.2 + p₂.1) % q = p₂.1 := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hp₂.1]
      rw [← h1, heq, h2]
    exact Sigma.ext hr (heq_of_eq (Nat.eq_of_mul_eq_mul_left hq (by omega)))
  · intro x hx; rw [Finset.mem_coe, Finset.mem_range] at hx; rw [Set.mem_image]
    have hr := Nat.mod_lt x hq; have hdiv := Nat.div_add_mod x q
    exact ⟨⟨x % q, x / q⟩, Finset.mem_coe.mpr (Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr hr,
      Finset.mem_range.mpr ((hlen (x % q) hr (x / q)).mp (by omega))⟩), hdiv⟩

private lemma poly_expand_linear_shift {K : ℕ} (α : Fin K → ℝ) (q r : ℕ) :
    ∃ (c₀ : ℝ) (α' : Fin K → ℝ),
      (∀ j : Fin K, α' j = (q : ℝ) ^ (j.val + 1) *
        ∑ k ∈ Finset.univ.filter (fun k : Fin K ↦ j.val ≤ k.val),
          ((k.val + 1).choose (j.val + 1) : ℝ) * α k * (r : ℝ) ^ (k.val - j.val)) ∧
      ∀ y : ℝ, ∑ k : Fin K, α k * ((q : ℝ) * y + (r : ℝ)) ^ (k.val + 1) =
        c₀ + ∑ j : Fin K, α' j * y ^ (j.val + 1) := by
  refine ⟨∑ k : Fin K, α k * (r : ℝ) ^ (k.val + 1), fun j ↦ (q : ℝ) ^ (j.val + 1) *
    ∑ k ∈ Finset.univ.filter (fun k : Fin K ↦ j.val ≤ k.val),
      ((k.val + 1).choose (j.val + 1) : ℝ) * α k * (r : ℝ) ^ (k.val - j.val),
    fun _ ↦ rfl, fun y ↦ ?_⟩
  have hexp : ∀ k : Fin K, α k * ((q : ℝ) * y + (r : ℝ)) ^ (k.val + 1) =
      α k * (r : ℝ) ^ (k.val + 1) + ∑ j : Fin K, if j.val ≤ k.val then
        α k * (((k.val + 1).choose (j.val + 1) : ℝ) * ((q : ℝ) * y) ^ (j.val + 1) *
          (r : ℝ) ^ (k.val - j.val)) else 0 := fun k ↦ by
    rw [add_pow, Finset.sum_range_succ', Nat.sub_zero, pow_zero, one_mul, Nat.choose_zero_right,
      Nat.cast_one, mul_one, mul_add, add_comm, Finset.mul_sum]
    have hfilt : (Finset.univ.filter (fun j : Fin K ↦ j.val ≤ k.val)) =
        (Finset.range (k.val + 1)).attach.image (fun m ↦
          ⟨m.1, Nat.lt_of_lt_of_le (Finset.mem_range.mp m.2) (Nat.succ_le_of_lt k.isLt)⟩) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach, true_and, Subtype.exists, Finset.mem_range]
      exact ⟨fun hj ↦ ⟨j.val, Nat.lt_succ_of_le hj, Fin.ext rfl⟩,
        fun ⟨_, hm, h⟩ ↦ h ▸ Nat.lt_succ_iff.mp hm⟩
    refine congrArg (α k * (r : ℝ) ^ (k.val + 1) + ·) ?_
    rw [← Finset.sum_filter, hfilt,
      Finset.sum_image (fun _ _ _ _ h ↦ Subtype.ext (congrArg Fin.val h)),
      ← Finset.sum_attach (Finset.range (k.val + 1))]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp only [Nat.add_sub_add_right]; ring
  rw [Finset.sum_congr rfl fun k _ ↦ hexp k, Finset.sum_add_distrib, Finset.sum_comm]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [← Finset.sum_filter]; dsimp only
  rw [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [mul_pow]; ring

private lemma distInt_natMul_le (m : ℕ) (x : ℝ) :
    Real.distInt ((m : ℝ) * x) ≤ (m : ℝ) * Real.distInt x := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_succ, add_mul, one_mul]; exact (Real.distInt_add_le _ _).trans (by linarith)

private lemma distInt_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    Real.distInt (∑ i ∈ s, f i) ≤ ∑ i ∈ s, Real.distInt (f i) := by
  classical
  exact Finset.induction_on s (by simp) fun a s ha ih ↦ by
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (Real.distInt_add_le _ _).trans (add_le_add le_rfl ih)

private lemma unwind_triangular_distInt {K : ℕ} (α : Fin K → ℝ) (q₀ q₁ r : ℕ) (hq₀ : 1 ≤ q₀)
    {M N : ℝ} (hM : 0 < M) (hN : 1 ≤ N) (hMN : M ≤ N) (hr : (r : ℝ) ≤ (q₀ : ℝ))
    (hq₀N : (q₀ : ℝ) ≤ N) {E : ℝ} (hE : 0 ≤ E)
    (happrox : ∀ j : Fin K,
      Real.distInt ((q₁ : ℝ) * ((q₀ : ℝ) ^ (j.val + 1) *
        ∑ k ∈ Finset.univ.filter (fun k : Fin K ↦ j.val ≤ k.val),
          ((k.val + 1).choose (j.val + 1) : ℝ) * α k * (r : ℝ) ^ (k.val - j.val))) ≤
        E * M ^ (-((j.val + 1 : ℕ) : ℝ))) :
    ∀ j : Fin K,
      Real.distInt (((q₁ * q₀ ^ K : ℕ) : ℝ) * α j) ≤
        ((K + 1) ^ K * (2 : ℝ) ^ (K * K)) * (q₀ : ℝ) ^ K *
          (N / M) ^ K * E * N ^ (-((j.val + 1 : ℕ) : ℝ)) := by
  have hN_pos : 0 < N := lt_of_lt_of_le zero_lt_one hN
  have hNM_ge1 : 1 ≤ N / M := (one_le_div hM).mpr hMN
  have hq₀_ge1 : (1 : ℝ) ≤ q₀ := by exact_mod_cast hq₀
  have hrpow_M : ∀ j : Fin K, M ^ (-((j.val + 1 : ℕ) : ℝ)) =
      (N / M) ^ (j.val + 1) * N ^ (-((j.val + 1 : ℕ) : ℝ)) := fun j ↦ by
    rw [Real.rpow_neg hM.le, Real.rpow_neg hN_pos.le, Real.rpow_natCast, Real.rpow_natCast,
      div_pow]; field_simp [hM.ne', hN_pos.ne']
  have hrec : ∀ t : ℕ, ∀ j : Fin K, K - 1 - j.val ≤ t →
      Real.distInt (((q₁ * q₀ ^ K : ℕ) : ℝ) * α j) ≤
        (((K + 1 : ℝ) * (2 : ℝ) ^ K) ^ t) * (q₀ : ℝ) ^ K *
          (N / M) ^ K * E * N ^ (-((j.val + 1 : ℕ) : ℝ)) := by
    intro t; induction t with
    | zero =>
      intro j hj
      have hfilt : Finset.univ.filter (fun k : Fin K ↦ j.val ≤ k.val) = {j} := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun hk ↦ Fin.ext (by omega), fun h ↦ h ▸ le_rfl⟩
      have h0 := happrox j
      rw [hfilt, Finset.sum_singleton, Nat.sub_self, pow_zero, mul_one, Nat.choose_self,
        Nat.cast_one, one_mul] at h0
      rw [show ((q₁ * q₀ ^ K : ℕ) : ℝ) * α j = (q₁ : ℝ) * ((q₀ : ℝ) ^ (j.val + 1) * α j) by
        push_cast; rw [congrArg (fun m : ℕ ↦ (q₀ : ℝ) ^ m) (by omega : K = j.val + 1)]; ring]
      have h0' : Real.distInt ((q₁ : ℝ) * ((q₀ : ℝ) ^ (j.val + 1) * α j)) ≤
          (N / M) ^ (j.val + 1) * (E * N ^ (-((j.val + 1 : ℕ) : ℝ))) :=
        h0.trans_eq (by rw [hrpow_M j]; ring)
      have hmul : (N / M) ^ (j.val + 1) ≤ (q₀ : ℝ) ^ K * (N / M) ^ K :=
        (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hq₀_ge1)).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hNM_ge1 j.isLt) (by positivity))
      rw [pow_zero, one_mul]
      exact h0'.trans ((mul_le_mul_of_nonneg_right hmul (by positivity)).trans_eq (by ring))
    | succ t ih =>
      intro j hj; have hK_ge : j.val + 1 ≤ K := j.isLt
      have hsplit : ∑ k ∈ Finset.univ.filter (fun k : Fin K ↦ j.val ≤ k.val),
          ((k.val + 1).choose (j.val + 1) : ℝ) * α k * (r : ℝ) ^ (k.val - j.val) =
          α j + ∑ k ∈ Finset.univ.filter (fun k : Fin K ↦ j.val < k.val),
            ((k.val + 1).choose (j.val + 1) : ℝ) * α k * (r : ℝ) ^ (k.val - j.val) := by
        rw [← Finset.add_sum_erase _ _
          (by simp : j ∈ Finset.univ.filter (fun k : Fin K ↦ j.val ≤ k.val))]
        refine congrArg₂ (· + ·) (by simp) (Finset.sum_congr ?_ fun _ _ ↦ rfl)
        ext k; simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨hne, hle⟩ ↦ lt_of_le_of_ne hle (fun h ↦ hne (Fin.ext h.symm)),
          fun hlt ↦ ⟨fun h ↦ (ne_of_gt hlt) (congrArg Fin.val h), hlt.le⟩⟩
      let S_j : ℝ := (q₁ : ℝ) * ((q₀ : ℝ) ^ (j.val + 1) *
        ∑ k ∈ Finset.univ.filter (fun k : Fin K ↦ j.val ≤ k.val),
          ((k.val + 1).choose (j.val + 1) : ℝ) * α k * (r : ℝ) ^ (k.val - j.val))
      have hident : ((q₁ * q₀ ^ K : ℕ) : ℝ) * α j =
          ((q₀ ^ (K - (j.val + 1)) : ℕ) : ℝ) * S_j -
          ∑ k ∈ Finset.univ.filter (fun k : Fin K ↦ j.val < k.val),
            (((k.val + 1).choose (j.val + 1) * r ^ (k.val - j.val) : ℕ) : ℝ) *
              (((q₁ * q₀ ^ K : ℕ) : ℝ) * α k) := by
        dsimp [S_j]
        rw [hsplit, mul_add, mul_add, mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        have hpow : (q₀ : ℝ) ^ (K - (j.val + 1)) * (q₀ : ℝ) ^ (j.val + 1) = (q₀ : ℝ) ^ K := by
          rw [← pow_add, Nat.sub_add_cancel hK_ge]
        have htail : ∑ k ∈ Finset.univ.filter (fun k : Fin K ↦ j.val < k.val),
            ((q₀ ^ (K - (j.val + 1)) : ℕ) : ℝ) * ((q₁ : ℝ) * ((q₀ : ℝ) ^ (j.val + 1) *
              (((k.val + 1).choose (j.val + 1) : ℝ) * α k * (r : ℝ) ^ (k.val - j.val)))) =
            ∑ k ∈ Finset.univ.filter (fun k : Fin K ↦ j.val < k.val),
              (((k.val + 1).choose (j.val + 1) * r ^ (k.val - j.val) : ℕ) : ℝ) *
                (((q₁ * q₀ ^ K : ℕ) : ℝ) * α k) :=
          Finset.sum_congr rfl fun _ _ ↦ by push_cast; rw [← hpow]; ring
        rw [show ((q₀ ^ (K - (j.val + 1)) : ℕ) : ℝ) * ((q₁ : ℝ) * ((q₀ : ℝ) ^ (j.val + 1) * α j)) =
            ((q₁ * q₀ ^ K : ℕ) : ℝ) * α j by push_cast; rw [← hpow]; ring, htail,
          add_sub_cancel_right]
      have htri : Real.distInt (((q₁ * q₀ ^ K : ℕ) : ℝ) * α j) ≤
          Real.distInt (((q₀ ^ (K - (j.val + 1)) : ℕ) : ℝ) * S_j) +
          Real.distInt (∑ k ∈ Finset.univ.filter (fun k : Fin K ↦ j.val < k.val),
            (((k.val + 1).choose (j.val + 1) * r ^ (k.val - j.val) : ℕ) : ℝ) *
              (((q₁ * q₀ ^ K : ℕ) : ℝ) * α k)) := by
        rw [hident, sub_eq_add_neg]
        exact (Real.distInt_add_le _ _).trans_eq (by rw [Real.distInt_neg])
      set B_t : ℝ := (((K + 1 : ℝ) * (2 : ℝ) ^ K) ^ t) * (q₀ : ℝ) ^ K * (N / M) ^ K * E
      have hterm1 : Real.distInt (((q₀ ^ (K - (j.val + 1)) : ℕ) : ℝ) * S_j) ≤
          B_t * N ^ (-((j.val + 1 : ℕ) : ℝ)) := by
        have hq_le : ((q₀ ^ (K - (j.val + 1)) : ℕ) : ℝ) ≤ (q₀ : ℝ) ^ K := by
          rw [Nat.cast_pow]; exact pow_le_pow_right₀ hq₀_ge1 (Nat.sub_le K (j.val + 1))
        have hpow_ge1 : (1 : ℝ) ≤ ((K + 1 : ℝ) * (2 : ℝ) ^ K) ^ t :=
          one_le_pow₀ (one_le_mul_of_one_le_of_one_le (by linarith [Nat.cast_nonneg (α := ℝ) K])
            (one_le_pow₀ one_le_two))
        have hcoef : ((q₀ ^ (K - (j.val + 1)) : ℕ) : ℝ) * (N / M) ^ (j.val + 1) * E ≤ B_t :=
          mul_le_mul_of_nonneg_right ((mul_le_mul hq_le (pow_le_pow_right₀ hNM_ge1 hK_ge)
            (by positivity) (by positivity)).trans
            ((le_mul_of_one_le_left (by positivity) hpow_ge1).trans_eq (by ring))) hE
        exact (((distInt_natMul_le (q₀ ^ (K - (j.val + 1))) S_j).trans
          (mul_le_mul_of_nonneg_left (happrox j) (Nat.cast_nonneg _))).trans_eq
          (by rw [hrpow_M j]; ring)).trans (mul_le_mul_of_nonneg_right hcoef (by positivity))
      have hterm2 : Real.distInt (∑ k ∈ Finset.univ.filter (fun k : Fin K ↦ j.val < k.val),
            (((k.val + 1).choose (j.val + 1) * r ^ (k.val - j.val) : ℕ) : ℝ) *
              (((q₁ * q₀ ^ K : ℕ) : ℝ) * α k)) ≤
          (K : ℝ) * (2 : ℝ) ^ K * B_t * N ^ (-((j.val + 1 : ℕ) : ℝ)) := by
        refine (distInt_sum_le _ _).trans ?_
        have heach : ∀ k ∈ Finset.univ.filter (fun k : Fin K ↦ j.val < k.val),
            Real.distInt ((((k.val + 1).choose (j.val + 1) * r ^ (k.val - j.val) : ℕ) : ℝ) *
                (((q₁ * q₀ ^ K : ℕ) : ℝ) * α k)) ≤
              (2 : ℝ) ^ K * B_t * N ^ (-((j.val + 1 : ℕ) : ℝ)) := fun k hk ↦ by
          rw [Finset.mem_filter] at hk
          have hchoose : ((k.val + 1).choose (j.val + 1) : ℝ) ≤ (2 : ℝ) ^ K := by
            exact_mod_cast (Nat.choose_le_two_pow _ _).trans
              (Nat.pow_le_pow_right (by omega) k.isLt)
          have hr_pow : (r : ℝ) ^ (k.val - j.val) ≤ N ^ (k.val - j.val) :=
            pow_le_pow_left₀ (Nat.cast_nonneg r) (hr.trans hq₀N) _
          have hrpow_N : N ^ (k.val - j.val) * N ^ (-((k.val + 1 : ℕ) : ℝ)) =
              N ^ (-((j.val + 1 : ℕ) : ℝ)) := by
            rw [← Real.rpow_natCast N (k.val - j.val), ← Real.rpow_add hN_pos]
            congr 1; rw [Nat.cast_sub hk.2.le]; push_cast; ring
          refine (distInt_natMul_le _ _).trans ?_; rw [Nat.cast_mul, Nat.cast_pow]
          exact (mul_le_mul (mul_le_mul hchoose hr_pow (by positivity) (by positivity))
            (ih k (by omega)) (Real.distInt_nonneg _) (by positivity)).trans_eq (by
              rw [show (2 : ℝ) ^ K * N ^ (k.val - j.val) *
                (B_t * N ^ (-((k.val + 1 : ℕ) : ℝ))) = (2 : ℝ) ^ K * B_t *
                  (N ^ (k.val - j.val) * N ^ (-((k.val + 1 : ℕ) : ℝ))) by ring, hrpow_N])
        have hcard : ((Finset.univ.filter (fun k : Fin K ↦ j.val < k.val)).card : ℝ) ≤ (K : ℝ) := by
          simpa using (by exact_mod_cast Finset.card_filter_le (Finset.univ : Finset (Fin K)) _ :
            ((Finset.univ.filter (fun k : Fin K ↦ j.val < k.val)).card : ℝ) ≤
              ((Finset.univ : Finset (Fin K)).card : ℝ))
        exact ((Finset.sum_le_sum heach).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])).trans
          ((mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq (by ring))
      have hcomb : 1 + (K : ℝ) * (2 : ℝ) ^ K ≤ (K + 1 : ℝ) * (2 : ℝ) ^ K := by
        nlinarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := K), Nat.cast_nonneg (α := ℝ) K]
      refine (htri.trans (add_le_add hterm1 hterm2)).trans ?_
      rw [show B_t * N ^ (-((j.val + 1 : ℕ) : ℝ)) +
          (K : ℝ) * (2 : ℝ) ^ K * B_t * N ^ (-((j.val + 1 : ℕ) : ℝ)) =
          (1 + (K : ℝ) * (2 : ℝ) ^ K) * (B_t * N ^ (-((j.val + 1 : ℕ) : ℝ))) by ring]
      exact (mul_le_mul_of_nonneg_right hcomb (by positivity)).trans_eq
        (by dsimp [B_t]; rw [pow_succ']; ring)
  exact fun j ↦ (hrec K j (by omega)).trans_eq (by rw [mul_pow, ← pow_mul])

private lemma dirichlet_rat_approx (α : ℝ) {H : ℕ} (hH : 1 ≤ H) :
    ∃ (q : ℕ) (a : ℤ), 1 ≤ q ∧ q ≤ H ∧ Nat.Coprime a.natAbs q ∧
      |α - (a : ℝ) / (q : ℝ)| ≤ 1 / ((q : ℝ) * (H : ℝ)) := by
  obtain ⟨r, hr_approx, hr_den⟩ := Real.exists_rat_abs_sub_le_and_den_le α hH
  refine ⟨r.den, r.num, r.pos, hr_den, r.reduced, ?_⟩
  rw [← (by exact_mod_cast (Rat.num_div_den r).symm : (r : ℝ) = (r.num : ℝ) / (r.den : ℝ))]
  exact hr_approx.trans (one_div_le_one_div_of_le (by positivity) (by
    have := Nat.cast_pos (α := ℝ).mpr r.pos; have := Nat.cast_nonneg (α := ℝ) H; nlinarith))

private lemma exists_simultaneous_rat_approx_one {δ₀ σ c : ℝ} (hδ₀ : 0 < δ₀) (hσ : 0 < σ)
    (hc : 0 < c) :
    ∃ C > 0, ∀ (N : ℕ) (Q : ℝ) (α : Fin 1 → ℝ), 1 ≤ N → (N : ℝ) ^ δ₀ ≤ Q → Q ≤ (N : ℝ) →
      c * (N : ℝ) * Q ^ (-σ) < ‖∑ x ∈ Finset.Ico (0 : ℤ) (N : ℤ),
        stdExp (∑ k : Fin 1, α k * (x : ℝ) ^ (k.val + 1))‖ →
      ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ C * Q ^ ((weylSimExp 1 : ℝ) * σ) ∧
        ∀ k : Fin 1, Real.distInt ((q : ℝ) * α k) ≤
          C * Q ^ ((weylSimExp 1 : ℝ) * σ) * (N : ℝ) ^ (-((k.val + 1 : ℕ) : ℝ)) := by
  refine ⟨max 1 c⁻¹, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun N Q α hN hQlo _ hlarge ↦ ?_⟩
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hQ_ge1 : 1 ≤ Q := (Real.one_le_rpow (by exact_mod_cast hN) hδ₀.le).trans hQlo
  have hQ_pos : 0 < Q := lt_of_lt_of_le zero_lt_one hQ_ge1
  have hsum_eq : ∑ x ∈ Finset.Ico (0 : ℤ) (N : ℤ),
      stdExp (∑ k : Fin 1, α k * (x : ℝ) ^ (k.val + 1)) =
      ∑ x ∈ Finset.Ico (0 : ℤ) (N : ℤ), stdExp (α 0 * (x : ℝ) + 0) :=
    Finset.sum_congr rfl fun _ _ ↦ by simp
  rw [hsum_eq] at hlarge
  have hlt_lin := hlarge.trans_le
    (CircleMethod.norm_sum_Ico_stdExp_linear_le_linearExpBound (a := 0) (b := (N : ℤ))
      (N := N) (by omega) (α 0) 0)
  refine ⟨1, le_rfl, by simp only [Nat.cast_one, weylSimExp, one_mul]; exact
    one_le_mul_of_one_le_of_one_le (le_max_left _ _) (Real.one_le_rpow hQ_ge1 hσ.le), fun k ↦ ?_⟩
  rw [Fin.eq_zero k]
  simp only [Nat.cast_one, one_mul, weylSimExp, Fin.val_zero, zero_add, Real.rpow_neg hN_pos.le,
    Real.rpow_one]
  by_cases h0 : Real.distInt (α 0) = 0
  · rw [h0]; positivity
  · have hpos : 0 < Real.distInt (α 0) := lt_of_le_of_ne (Real.distInt_nonneg (α 0)) (Ne.symm h0)
    have hne : ‖(α 0 : UnitAddCircle)‖ ≠ 0 := by
      rw [← Real.distInt_eq_norm_unitAddCircle]; exact hpos.ne'
    rw [Real.linearExpBound_ne_zero N hne, ← Real.distInt_eq_norm_unitAddCircle] at hlt_lin
    have hmul := (lt_div_iff₀ (mul_pos zero_lt_two hpos)).mp (hlt_lin.trans_le (min_le_right _ _))
    have hpos_den : 0 < c * (N : ℝ) * Q ^ (-σ) := by positivity
    have h1 : Real.distInt (α 0) ≤ 1 / (c * (N : ℝ) * Q ^ (-σ)) :=
      (le_div_iff₀ hpos_den).mpr (by nlinarith [hpos, hpos_den])
    have h2 : Real.distInt (α 0) ≤ c⁻¹ * Q ^ σ * (N : ℝ)⁻¹ := h1.trans_eq (by
      rw [Real.rpow_neg hQ_pos.le]
      field_simp [hc.ne', hN_pos.ne', (Real.rpow_pos_of_pos hQ_pos σ).ne'])
    exact h2.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right 1 c⁻¹) (by positivity)) (by positivity))

private lemma stdExp_pow_mod_const (a₀ : ℤ) {q₀ : ℕ} (hq₀ : 1 ≤ q₀) (d y r : ℕ) :
    stdExp ((a₀ : ℝ) / (q₀ : ℝ) * (((q₀ * y + r : ℕ) : ℝ) ^ d)) =
      stdExp ((a₀ : ℝ) * (r : ℝ) ^ d / (q₀ : ℝ)) := by
  have hmod : ((q₀ * y + r : ℕ) : ℤ) ≡ (r : ℤ) [ZMOD (q₀ : ℤ)] :=
    Int.modEq_iff_dvd.mpr ⟨-(y : ℤ), by push_cast; ring⟩
  rcases Int.modEq_iff_dvd.mp (hmod.pow d) with ⟨t, ht⟩
  have hqR : (q₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpow : (((q₀ * y + r : ℕ) : ℝ) ^ d) = (r : ℝ) ^ d - (q₀ : ℝ) * (t : ℝ) := by
    have : (r : ℝ) ^ d - (((q₀ * y + r : ℕ) : ℝ) ^ d) = (q₀ : ℝ) * (t : ℝ) := by exact_mod_cast ht
    linarith
  rw [show (a₀ : ℝ) / (q₀ : ℝ) * (((q₀ * y + r : ℕ) : ℝ) ^ d) =
      (a₀ : ℝ) * (r : ℝ) ^ d / (q₀ : ℝ) - ((a₀ * t : ℤ) : ℝ) by
        rw [hpow]; push_cast; field_simp [hqR],
    stdExp_sub_intCast]

private lemma sum_Ico_int_eq_sum_range_nat (N : ℕ) (f : ℝ → ℂ) :
    ∑ x ∈ Finset.Ico (0 : ℤ) (N : ℤ), f (x : ℝ) = ∑ x ∈ Finset.range N, f (x : ℝ) :=
  (Finset.sum_nbij (Nat.cast : ℕ → ℤ)
    (fun _ hx ↦ Finset.mem_Ico.mpr (by rw [Finset.mem_range] at hx; omega))
    (fun _ _ _ _ h ↦ Int.ofNat.inj h)
    (fun z hz ↦ ⟨z.toNat, Finset.mem_coe.mpr (Finset.mem_range.mpr
      (by rw [Finset.mem_coe, Finset.mem_Ico] at hz; omega)),
      Int.toNat_of_nonneg (Finset.mem_Ico.mp (Finset.mem_coe.mp hz)).1⟩)
    fun _ _ ↦ by simp).symm

private lemma weyl_top_coeff_approx {d N : ℕ} (hd : 2 ≤ d) (hN : 1 ≤ N)
    {Q δ₀ σ c : ℝ} (hδ₀ : 0 < δ₀) (hσ : 0 < σ) (hc : 0 < c)
    (hQlo : (N : ℝ) ^ δ₀ ≤ Q) (α : Fin d → ℝ)
    (hlarge : c * (N : ℝ) * Q ^ (-σ) < ‖∑ x ∈ Finset.Ico (0 : ℤ) (N : ℤ),
      stdExp (∑ k : Fin d, α k * (x : ℝ) ^ (k.val + 1))‖)
    {B₀ : ℝ}
    (hB₀_eq : B₀ = (6 * PaperLib.Polynomial.weylConst d (δ₀ * σ / 4) / c) ^ (2 ^ (d - 1)))
    (hB₀_ge1 : 1 ≤ B₀) (hN_gt4 : (4 : ℝ) < N)
    (hB₀_Q_lt : B₀ * Q ^ ((2 : ℝ) ^ d * σ) ≤ (N : ℝ) ^ (3 / 4 : ℝ)) :
    ∃ (q₀ : ℕ) (a₀ : ℤ), 1 ≤ q₀ ∧ (q₀ : ℝ) ≤ B₀ * Q ^ ((2 : ℝ) ^ d * σ) ∧
      |α ⟨d - 1, by omega⟩ - (a₀ : ℝ) / (q₀ : ℝ)| ≤
        2 * B₀ * Q ^ ((2 : ℝ) ^ d * σ) / ((q₀ : ℝ) * (N : ℝ) ^ d) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN_ge1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hQ_ge1 : 1 ≤ Q := (Real.one_le_rpow hN_ge1 hδ₀.le).trans hQlo
  have hQ_pos : 0 < Q := lt_of_lt_of_le zero_lt_one hQ_ge1
  set ε : ℝ := δ₀ * σ / 4
  set W : ℝ := PaperLib.Polynomial.weylConst d ε
  have hW_pos : 0 < W := PaperLib.Polynomial.weylConst_pos d ε
  set Wc : ℝ := W / c; have hWc_pos : 0 < Wc := div_pos hW_pos hc
  set σ_hi : ℝ := (2 : ℝ) ^ d * σ
  have hB₀_pos : 0 < B₀ := lt_of_lt_of_le zero_lt_one hB₀_ge1
  set H_real : ℝ := (N : ℝ) ^ d / (B₀ * Q ^ σ_hi)
  have hH_ge2 : 2 ≤ H_real := by
    have h2le : (2 : ℝ) ≤ (N : ℝ) ^ (5 / 4 : ℝ) :=
      (by rw [Real.rpow_one]; linarith : (2 : ℝ) ≤ (N : ℝ) ^ (1 : ℝ)).trans
        (Real.rpow_le_rpow_of_exponent_le hN_ge1 (by norm_num))
    have hNd : (N : ℝ) ^ (3 / 4 : ℝ) * 2 ≤ (N : ℝ) ^ d := by
      have h1 : (N : ℝ) ^ (3 / 4 : ℝ) * 2 ≤ (N : ℝ) ^ (2 : ℝ) :=
        (mul_le_mul_of_nonneg_left h2le (by positivity)).trans_eq
          (by rw [← Real.rpow_add hN_pos]; norm_num)
      exact h1.trans ((Real.rpow_le_rpow_of_exponent_le hN_ge1 (by exact_mod_cast hd)).trans_eq
        (Real.rpow_natCast _ d))
    rw [le_div_iff₀ (by positivity)]; linarith
  set H : ℕ := ⌊H_real⌋₊
  have hH_pos : 1 ≤ H := Nat.floor_pos.mpr (by linarith)
  have hH_le : (H : ℝ) ≤ H_real := Nat.floor_le (by linarith)
  have hH_ge_half : H_real / 2 ≤ (H : ℝ) := by linarith [Nat.lt_floor_add_one H_real]
  let kTop : Fin d := ⟨d - 1, by omega⟩
  obtain ⟨q₀, a₀, hq₀_pos, hq₀_le_H, hcop₀, hap₀⟩ := dirichlet_rat_approx (α kTop) hH_pos
  have hq₀R_pos : (0 : ℝ) < q₀ := Nat.cast_pos.mpr hq₀_pos
  have hap₀_sq : |α kTop - (a₀ : ℝ) / (q₀ : ℝ)| ≤ 1 / (q₀ : ℝ) ^ 2 :=
    hap₀.trans (one_div_le_one_div_of_le (by positivity) (by
      rw [sq]; exact mul_le_mul_of_nonneg_left (by exact_mod_cast hq₀_le_H) hq₀R_pos.le))
  obtain ⟨Ppoly, hPdeg, hPcoeff, hPeval⟩ := poly_of_fin_eval α
  have hPtop : Ppoly.coeff d = α kTop := by
    simpa [kTop, Nat.sub_add_cancel (by omega : 1 ≤ d)] using hPcoeff kTop
  have hweyl := PaperLib.Polynomial.norm_sum_stdExp_le_weylConst hd hN hPdeg hq₀_pos hcop₀
    (hPtop.symm ▸ hap₀_sq) (by positivity : 0 < ε)
  have hsum_poly : ∑ j ∈ Finset.Ico (0 : ℤ) (N : ℤ), CircleMethod.stdExp (Ppoly.eval (j : ℝ)) =
      ∑ x ∈ Finset.Ico (0 : ℤ) (N : ℤ), stdExp (∑ k : Fin d, α k * (x : ℝ) ^ (k.val + 1)) :=
    Finset.sum_congr rfl fun _ _ ↦ by rw [hPeval]
  rw [hsum_poly] at hweyl
  have hNε_le : (N : ℝ) ^ ε ≤ Q ^ (σ / 4) := by
    rw [show (N : ℝ) ^ ε = ((N : ℝ) ^ δ₀) ^ (σ / 4) by
      rw [← Real.rpow_mul hN_pos.le]; congr 1; dsimp [ε]; ring]
    exact Real.rpow_le_rpow (by positivity) hQlo (by positivity)
  set S_br : ℝ := 1 / (q₀ : ℝ) + 1 / (N : ℝ) + (q₀ : ℝ) / (N : ℝ) ^ d
  have hQ_br : Q ^ (-σ) < Wc * Q ^ (σ / 4) * S_br ^ (1 / (2 : ℝ) ^ (d - 1)) := by
    have hrew : (c * (N : ℝ)) * (Wc * Q ^ (σ / 4)) = W * (N : ℝ) * Q ^ (σ / 4) := by
      dsimp [Wc]; field_simp [hc.ne']
    have h1 : (c * (N : ℝ)) * Q ^ (-σ) <
        W * (N : ℝ) * Q ^ (σ / 4) * S_br ^ (1 / (2 : ℝ) ^ (d - 1)) :=
      ((hlarge.trans_le hweyl).trans_eq
        (by rw [Real.rpow_add hN_pos, Real.rpow_one]; ring)).trans_le
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hNε_le (by positivity))
          (by positivity))
    exact lt_of_mul_lt_mul_left (h1.trans_eq (by rw [← hrew, mul_assoc])) (by positivity)
  set E_br : ℝ := Wc⁻¹ ^ (2 ^ (d - 1)) * Q ^ (-((5 / 4 : ℝ) * (2 : ℝ) ^ (d - 1) * σ))
  have hbr_lower : E_br < S_br := by
    have hmul : Wc * Q ^ (σ / 4) * (Wc⁻¹ * Q ^ (-(5 / 4 : ℝ) * σ)) = Q ^ (-σ) := by
      rw [show Wc * Q ^ (σ / 4) * (Wc⁻¹ * Q ^ (-(5 / 4 : ℝ) * σ)) =
        (Wc * Wc⁻¹) * (Q ^ (σ / 4) * Q ^ (-(5 / 4 : ℝ) * σ)) by ring,
        mul_inv_cancel₀ hWc_pos.ne', one_mul, ← Real.rpow_add hQ_pos]; congr 1; ring
    have hpow := pow_lt_pow_left₀ (lt_of_mul_lt_mul_left (hmul.symm ▸ hQ_br) (by positivity))
      (by positivity) (Nat.ne_of_gt (Nat.two_pow_pos (d - 1)))
    rw [show (Wc⁻¹ * Q ^ (-(5 / 4 : ℝ) * σ)) ^ (2 ^ (d - 1)) = E_br by
        dsimp [E_br]; rw [mul_pow, ← Real.rpow_natCast (Q ^ _), ← Real.rpow_mul hQ_pos.le]
        congr 2; push_cast; ring,
      show (S_br ^ (1 / (2 : ℝ) ^ (d - 1))) ^ (2 ^ (d - 1)) = S_br by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by dsimp [S_br]; positivity),
          show (1 / (2 : ℝ) ^ (d - 1)) * ((2 ^ (d - 1) : ℕ) : ℝ) = 1 by push_cast; field_simp,
          Real.rpow_one]] at hpow
    exact hpow
  have hQ_exp_cmp : (5 / 4 : ℝ) * (2 : ℝ) ^ (d - 1) * σ ≤ σ_hi := by
    have h2d : (2 : ℝ) ^ d = 2 * (2 : ℝ) ^ (d - 1) := by
      rw [← pow_succ', show d - 1 + 1 = d by omega]
    dsimp [σ_hi]; rw [h2d]; linarith [show (0 : ℝ) < (2 : ℝ) ^ (d - 1) * σ by positivity]
  have h3Wc_le : 3 * Wc ^ (2 ^ (d - 1)) ≤ B₀ := by
    rw [hB₀_eq, show 6 * W / c = 6 * Wc by dsimp [Wc]; ring, mul_pow]
    have := le_self_pow₀ (by norm_num : (1 : ℝ) ≤ 6) (Nat.ne_of_gt (Nat.two_pow_pos (d - 1)))
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hB₀_Q_inv : 1 / (B₀ * Q ^ σ_hi) ≤ (1 / 3 : ℝ) * E_br := by
    have h1 := one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_right h3Wc_le (by positivity : 0 ≤ Q ^ σ_hi))
    have h2 : 1 / (3 * Wc ^ (2 ^ (d - 1)) * Q ^ σ_hi) =
        (1 / 3 : ℝ) * Wc⁻¹ ^ (2 ^ (d - 1)) * Q ^ (-σ_hi) := by
      rw [Real.rpow_neg hQ_pos.le, inv_pow]
      field_simp [hWc_pos.ne', (Real.rpow_pos_of_pos hQ_pos σ_hi).ne']
    have h3 : (1 / 3 : ℝ) * Wc⁻¹ ^ (2 ^ (d - 1)) * Q ^ (-σ_hi) ≤
        (1 / 3 : ℝ) * Wc⁻¹ ^ (2 ^ (d - 1)) * Q ^ (-((5 / 4 : ℝ) * (2 : ℝ) ^ (d - 1) * σ)) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hQ_ge1 (by linarith))
        (by positivity)
    exact (h1.trans_eq h2).trans (h3.trans_eq (by dsimp [E_br]; ring))
  have hterm_qNd : (q₀ : ℝ) / (N : ℝ) ^ d ≤ (1 / 3 : ℝ) * E_br :=
    ((div_le_iff₀ (by positivity)).mpr
      (((by exact_mod_cast hq₀_le_H : (q₀ : ℝ) ≤ (H : ℝ)).trans hH_le).trans_eq (by ring))).trans
      hB₀_Q_inv
  have hterm_1N : 1 / (N : ℝ) ≤ (1 / 3 : ℝ) * E_br :=
    (one_div_le_one_div_of_le (by positivity) (hB₀_Q_lt.trans (by
      conv_rhs => rw [← Real.rpow_one (N : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le hN_ge1 (by norm_num)))).trans hB₀_Q_inv
  have hq₀_inv_gt : (1 / 3 : ℝ) * E_br < 1 / (q₀ : ℝ) := by dsimp [S_br] at hbr_lower; linarith
  have hq₀_le : (q₀ : ℝ) ≤ B₀ * Q ^ σ_hi := by
    have hinv := (one_div_lt_one_div (by positivity : (0 : ℝ) < 1 / (q₀ : ℝ))
      (by dsimp [E_br]; positivity)).mpr hq₀_inv_gt
    rw [one_div_one_div, show 1 / ((1 / 3 : ℝ) * E_br) =
      3 * Wc ^ (2 ^ (d - 1)) * Q ^ ((5 / 4 : ℝ) * (2 : ℝ) ^ (d - 1) * σ) by
      dsimp [E_br]; rw [Real.rpow_neg hQ_pos.le, inv_pow]
      field_simp [hWc_pos.ne', (Real.rpow_pos_of_pos hQ_pos _).ne']] at hinv
    exact hinv.le.trans (mul_le_mul h3Wc_le
      (Real.rpow_le_rpow_of_exponent_le hQ_ge1 hQ_exp_cmp) (by positivity) (by positivity))
  refine ⟨q₀, a₀, hq₀_pos, hq₀_le, hap₀.trans ((one_div_le_one_div_of_le (by positivity)
    (mul_le_mul_of_nonneg_left hH_ge_half hq₀R_pos.le)).trans_eq ?_)⟩
  dsimp [H_real]
  field_simp [hq₀R_pos.ne', hB₀_pos.ne', (Real.rpow_pos_of_pos hQ_pos σ_hi).ne', hN_pos.ne']

private lemma exists_residue_abel_subinterval {K N q₀ : ℕ} (hN : 1 ≤ N) (hq₀ : 1 ≤ q₀)
    {Q σ σ_hi c B₀ B_var : ℝ} (hQ_ge1 : 1 ≤ Q) (hσ_hi_nn : 0 ≤ σ_hi) (hc : 0 < c)
    (hB₀_pos : 0 < B₀) (hB_var_eq : B_var = 1 + 4 * Real.pi * ((K + 1 : ℕ) : ℝ) * B₀)
    (a₀ : ℤ) (α : Fin (K + 1) → ℝ)
    (hγTop_le : |α (Fin.last K) - (a₀ : ℝ) / (q₀ : ℝ)| ≤
      2 * B₀ * Q ^ σ_hi / ((q₀ : ℝ) * (N : ℝ) ^ (K + 1)))
    (hlarge : c * (N : ℝ) * Q ^ (-σ) < ‖∑ x ∈ Finset.Ico (0 : ℤ) (N : ℤ),
      stdExp (∑ k : Fin (K + 1), α k * (x : ℝ) ^ (k.val + 1))‖) :
    ∃ (r₀ m₀ : ℕ), r₀ < q₀ ∧ m₀ ≤ (N + q₀ - 1 - r₀) / q₀ ∧
      c * (N : ℝ) / ((q₀ : ℝ) * B_var) * Q ^ (-(σ_hi + σ)) <
        ‖∑ y ∈ Finset.range m₀,
          stdExp (∑ k : Fin K, α k.castSucc * (((q₀ * y + r₀ : ℕ) : ℝ)) ^ (k.val + 1))‖ := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hQ_pos : 0 < Q := lt_of_lt_of_le zero_lt_one hQ_ge1
  have hq₀R_pos : (0 : ℝ) < q₀ := Nat.cast_pos.mpr hq₀
  have hB_var_pos : 0 < B_var := by
    rw [hB_var_eq]; linarith [show 0 ≤ 4 * Real.pi * ((K + 1 : ℕ) : ℝ) * B₀ by positivity]
  set γTop : ℝ := α (Fin.last K) - (a₀ : ℝ) / (q₀ : ℝ)
  have hsum_split : ∑ x ∈ Finset.Ico (0 : ℤ) (N : ℤ),
      stdExp (∑ k : Fin (K + 1), α k * (x : ℝ) ^ (k.val + 1)) =
      ∑ r ∈ Finset.range q₀, stdExp ((a₀ : ℝ) * (r : ℝ) ^ (K + 1) / (q₀ : ℝ)) *
        ∑ y ∈ Finset.range ((N + q₀ - 1 - r) / q₀),
          stdExp (∑ k : Fin K, α k.castSucc * (((q₀ * y + r : ℕ) : ℝ)) ^ (k.val + 1)) *
          stdExp (γTop * (((q₀ * y + r : ℕ) : ℝ)) ^ (K + 1)) := by
    rw [sum_Ico_int_eq_sum_range_nat N (fun z ↦ stdExp (∑ k : Fin (K + 1), α k * z ^ (k.val + 1))),
      sum_Ico_nat_eq_sum_range_residues hq₀]
    refine Finset.sum_congr rfl fun r _ ↦ by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [show ∑ k : Fin (K + 1), α k * (((q₀ * y + r : ℕ) : ℝ)) ^ (k.val + 1) =
          ((a₀ : ℝ) / (q₀ : ℝ) * (((q₀ * y + r : ℕ) : ℝ)) ^ (K + 1)) +
          ((∑ k : Fin K, α k.castSucc * (((q₀ * y + r : ℕ) : ℝ)) ^ (k.val + 1)) +
            γTop * (((q₀ * y + r : ℕ) : ℝ)) ^ (K + 1)) by
          rw [Fin.sum_univ_castSucc]; dsimp [γTop]; ring,
        stdExp_add, stdExp_add, stdExp_pow_mod_const a₀ hq₀ (K + 1) y r]
  have hex_r : ∃ r ∈ Finset.range q₀,
      c * (N : ℝ) / (q₀ : ℝ) * Q ^ (-σ) <
        ‖∑ y ∈ Finset.range ((N + q₀ - 1 - r) / q₀),
          stdExp (∑ k : Fin K, α k.castSucc * (((q₀ * y + r : ℕ) : ℝ)) ^ (k.val + 1)) *
          stdExp (γTop * (((q₀ * y + r : ℕ) : ℝ)) ^ (K + 1))‖ := by
    by_contra! hall
    have hle : ‖∑ x ∈ Finset.Ico (0 : ℤ) (N : ℤ),
        stdExp (∑ k : Fin (K + 1), α k * (x : ℝ) ^ (k.val + 1))‖ ≤ c * (N : ℝ) * Q ^ (-σ) := by
      rw [hsum_split]
      have h1 : ‖∑ r ∈ Finset.range q₀, stdExp ((a₀ : ℝ) * (r : ℝ) ^ (K + 1) / (q₀ : ℝ)) *
          ∑ y ∈ Finset.range ((N + q₀ - 1 - r) / q₀),
            stdExp (∑ k : Fin K, α k.castSucc * (((q₀ * y + r : ℕ) : ℝ)) ^ (k.val + 1)) *
            stdExp (γTop * (((q₀ * y + r : ℕ) : ℝ)) ^ (K + 1))‖ ≤
          ∑ _r ∈ Finset.range q₀, (c * (N : ℝ) / (q₀ : ℝ) * Q ^ (-σ)) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun r hr ↦ by
          rw [norm_mul, norm_stdExp, one_mul]; exact hall r hr)
      refine h1.trans_eq ?_
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp [hq₀R_pos.ne']
    linarith
  obtain ⟨r₀, hr₀_mem, hr₀_large⟩ := hex_r
  have hr₀_lt : r₀ < q₀ := Finset.mem_range.mp hr₀_mem
  set M_tot : ℕ := (N + q₀ - 1 - r₀) / q₀
  let f_y : ℕ → ℂ := fun y ↦
    stdExp (∑ k : Fin K, α k.castSucc * (((q₀ * y + r₀ : ℕ) : ℝ)) ^ (k.val + 1))
  let g_y : ℕ → ℂ := fun y ↦ stdExp (γTop * (((q₀ * y + r₀ : ℕ) : ℝ)) ^ (K + 1))
  have hvar : ‖g_y (M_tot - 1)‖ + ∑ y ∈ Finset.range (M_tot - 1), ‖g_y (y + 1) - g_y y‖ ≤
      B_var * Q ^ σ_hi := by
    rw [show ‖g_y (M_tot - 1)‖ = 1 from norm_stdExp _]
    have hstep_diff : ∀ y ∈ Finset.range (M_tot - 1),
        ‖g_y (y + 1) - g_y y‖ ≤
          2 * Real.pi * |γTop| * ((K + 1 : ℕ) : ℝ) * (N : ℝ) ^ K * (q₀ : ℝ) := fun y hy ↦ by
      rw [Finset.mem_range] at hy
      have hbound_x : ∀ z < M_tot, q₀ * z + r₀ ≤ N := fun z hz ↦ by
        have h1 : (z + 1) * q₀ ≤ N + q₀ - 1 - r₀ :=
          (Nat.mul_le_mul_right q₀ hz).trans (Nat.div_mul_le_self _ q₀)
        have h2 : (z + 1) * q₀ = q₀ * z + q₀ := by ring
        omega
      have hx1 : |(((q₀ * (y + 1) + r₀ : ℕ) : ℝ))| ≤ (N : ℝ) := by
        rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast hbound_x (y + 1) (by omega)
      have hx0 : |(((q₀ * y + r₀ : ℕ) : ℝ))| ≤ (N : ℝ) := by
        rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast hbound_x y (by omega)
      have hdiff_x : |(((q₀ * (y + 1) + r₀ : ℕ) : ℝ)) - (((q₀ * y + r₀ : ℕ) : ℝ))| = (q₀ : ℝ) := by
        rw [show (((q₀ * (y + 1) + r₀ : ℕ) : ℝ)) - (((q₀ * y + r₀ : ℕ) : ℝ)) = (q₀ : ℝ) by
          push_cast; ring, abs_of_pos hq₀R_pos]
      have hpow := abs_pow_sub_pow_le_signed hx1 hx0 (K + 1)
      rw [hdiff_x, Nat.add_sub_cancel] at hpow
      refine (norm_stdExp_sub_stdExp_le _ _).trans ?_; rw [← mul_sub, abs_mul]
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow (abs_nonneg _))
        (by positivity)).trans_eq (by ring)
    have hM_sub_le : ((M_tot - 1 : ℕ) : ℝ) ≤ (N : ℝ) / (q₀ : ℝ) := by
      cases hMt : M_tot with
      | zero => simp only [zero_tsub, CharP.cast_eq_zero]; positivity
      | succ m =>
        have : (m + 1) * q₀ ≤ N + q₀ - 1 - r₀ := hMt ▸ Nat.div_mul_le_self _ q₀
        have : (m + 1) * q₀ = m * q₀ + q₀ := by ring
        simp only [Nat.add_sub_cancel]
        exact (le_div_iff₀ hq₀R_pos).mpr (by exact_mod_cast (by omega : m * q₀ ≤ N))
    have hsum_diff : ∑ y ∈ Finset.range (M_tot - 1), ‖g_y (y + 1) - g_y y‖ ≤
        4 * Real.pi * ((K + 1 : ℕ) : ℝ) * B₀ * Q ^ σ_hi := by
      refine ((Finset.sum_le_sum hstep_diff).trans_eq
        (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])).trans ?_
      have hNd : (N : ℝ) * (N : ℝ) ^ K = (N : ℝ) ^ (K + 1) := (pow_succ' (N : ℝ) K).symm
      have hN_pow_ne : (N : ℝ) ^ (K + 1) ≠ 0 := pow_ne_zero (K + 1) hN_pos.ne'
      have hgamma : 2 * Real.pi * |γTop| * ((K + 1 : ℕ) : ℝ) * (N : ℝ) ^ K * (q₀ : ℝ) ≤
          2 * Real.pi * (2 * B₀ * Q ^ σ_hi / ((q₀ : ℝ) * (N : ℝ) ^ (K + 1))) *
            ((K + 1 : ℕ) : ℝ) * (N : ℝ) ^ K * (q₀ : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hγTop_le (by positivity))
          (Nat.cast_nonneg _)) (by positivity)) hq₀R_pos.le
      have hle1 := mul_le_mul hM_sub_le hgamma (by positivity) (by positivity)
      have hq₀1 : (1 : ℝ) ≤ (q₀ : ℝ) := by exact_mod_cast hq₀
      have hle2 : ((M_tot - 1 : ℕ) : ℝ) *
          (2 * Real.pi * |γTop| * ((K + 1 : ℕ) : ℝ) * (N : ℝ) ^ K * (q₀ : ℝ)) ≤
          4 * Real.pi * ((K + 1 : ℕ) : ℝ) * B₀ * Q ^ σ_hi / (q₀ : ℝ) := by
        refine hle1.trans_eq ?_
        rw [show (N : ℝ) / (q₀ : ℝ) *
            (2 * Real.pi * (2 * B₀ * Q ^ σ_hi / ((q₀ : ℝ) * (N : ℝ) ^ (K + 1))) *
              ((K + 1 : ℕ) : ℝ) * (N : ℝ) ^ K * (q₀ : ℝ)) =
            4 * Real.pi * ((K + 1 : ℕ) : ℝ) * B₀ * Q ^ σ_hi * ((N : ℝ) * (N : ℝ) ^ K) /
              ((q₀ : ℝ) * (N : ℝ) ^ (K + 1)) by field_simp [hq₀R_pos.ne', hN_pow_ne]; ring, hNd]
        field_simp [hq₀R_pos.ne', hN_pow_ne]
      exact hle2.trans (div_le_self (by positivity) hq₀1)
    rw [hB_var_eq]; linarith [Real.one_le_rpow hQ_ge1 hσ_hi_nn]
  obtain ⟨m₀, hm₀_mem, hm₀_eq⟩ := Finset.exists_mem_eq_sup'
    ⟨0, Finset.mem_range.mpr (Nat.succ_pos M_tot)⟩ (fun m ↦ ‖∑ y ∈ Finset.range m, f_y y‖)
  refine ⟨r₀, m₀, hr₀_lt, Nat.lt_succ_iff.mp (Finset.mem_range.mp hm₀_mem), ?_⟩
  have h1 : c * (N : ℝ) / (q₀ : ℝ) * Q ^ (-σ) <
      (B_var * Q ^ σ_hi) * ‖∑ y ∈ Finset.range m₀, f_y y‖ := by
    have h2 := abel_summation_stdExp_bound M_tot f_y g_y; rw [hm₀_eq] at h2
    exact (hr₀_large.trans_le h2).trans_le (mul_le_mul_of_nonneg_right hvar (norm_nonneg _))
  have hrew : (B_var * Q ^ σ_hi) * (c * (N : ℝ) / ((q₀ : ℝ) * B_var) * Q ^ (-(σ_hi + σ))) =
      c * (N : ℝ) / (q₀ : ℝ) * Q ^ (-σ) := by
    rw [show (B_var * Q ^ σ_hi) * (c * (N : ℝ) / ((q₀ : ℝ) * B_var) * Q ^ (-(σ_hi + σ))) =
      (B_var / B_var) * (c * (N : ℝ) / (q₀ : ℝ)) * (Q ^ σ_hi * Q ^ (-(σ_hi + σ))) by ring,
      div_self hB_var_pos.ne', one_mul, ← Real.rpow_add hQ_pos]; congr 2; ring
  rw [← hrew] at h1; exact lt_of_mul_lt_mul_left h1 (by positivity)

private lemma le_rpow_of_thresh {A N Q δ₀ α : ℝ} (hA : 0 ≤ A) (hN : 0 < N)
    (hδ₀ : 0 < δ₀) (hα : 0 < α) (hQlo : N ^ δ₀ ≤ Q) (hT : A ^ (1 / (δ₀ * α)) < N) :
    A ≤ Q ^ α := by
  have h1 := Real.rpow_lt_rpow (Real.rpow_nonneg hA _) hT (mul_pos hδ₀ hα)
  rw [← Real.rpow_mul hA, one_div_mul_cancel (mul_pos hδ₀ hα).ne', Real.rpow_one] at h1
  exact h1.le.trans (by
    rw [show N ^ (δ₀ * α) = (N ^ δ₀) ^ α by rw [← Real.rpow_mul hN.le]]
    exact Real.rpow_le_rpow (by positivity) hQlo hα.le)

private lemma small_scale_rat_approx {K N : ℕ} {Q N₀ C A σ : ℝ} (hN : 1 ≤ N)
    (hQ : 1 ≤ Q) (hN₀ : 1 ≤ N₀) (hA : 0 ≤ A) (hσ : 0 ≤ σ) (hNle : (N : ℝ) ≤ N₀)
    (hC : N₀ ^ K ≤ C) (α : Fin K → ℝ) :
    ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ C * Q ^ (A * σ) ∧
      ∀ k : Fin K, Real.distInt ((q : ℝ) * α k) ≤
        C * Q ^ (A * σ) * (N : ℝ) ^ (-((k.val + 1 : ℕ) : ℝ)) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hQpow : 1 ≤ Q ^ (A * σ) := Real.one_le_rpow hQ (by positivity)
  have hC1 : 1 ≤ C := (one_le_pow₀ hN₀).trans hC
  refine ⟨1, le_rfl, by simpa using one_le_mul_of_one_le_of_one_le hC1 hQpow, fun k ↦ ?_⟩
  have hrhs : 1 ≤ C * Q ^ (A * σ) * (N : ℝ) ^ (-((k.val + 1 : ℕ) : ℝ)) := by
    rw [Real.rpow_neg hN_pos.le, Real.rpow_natCast, ← div_eq_mul_inv, one_le_div (by positivity)]
    exact (((pow_le_pow_left₀ hN_pos.le hNle _).trans (pow_le_pow_right₀ hN₀ k.isLt)).trans
      hC).trans (le_mul_of_one_le_right (by linarith) hQpow)
  simpa using ((Real.distInt_le_half _).trans (by norm_num : (1 / 2 : ℝ) ≤ 1)).trans hrhs

private lemma weylSimExp_ineqs {K : ℕ} (hK : 1 ≤ K) :
    2 * 2 ^ (K + 1) + 1 ≤ weylSimExp (K + 1) ∧
    K * 2 ^ (K + 1) + K * (2 ^ (K + 1) + (2 ^ (K + 1) + 1)) +
      2 * weylSimExp K * (2 ^ (K + 1) + 1) ≤ weylSimExp (K + 1) := by
  rw [weylSimExp_step K hK]
  have hAK := weylSimExp_pos K; have h2d : 2 ^ (K + 2) = 2 * 2 ^ (K + 1) := by rw [pow_succ']
  have h1 := Nat.le_mul_of_pos_right (3 * K * (2 ^ (K + 1) + 1)) hAK
  have h2 : (3 * K + 3) * (2 ^ (K + 1) + 1) * weylSimExp K =
      3 * K * (2 ^ (K + 1) + 1) * weylSimExp K + 3 * (2 ^ (K + 1) + 1) * weylSimExp K := by ring
  have h3 : K * 2 ^ (K + 1) + K * (2 ^ (K + 1) + (2 ^ (K + 1) + 1)) ≤
      3 * K * (2 ^ (K + 1) + 1) := by
    have : 3 * K * (2 ^ (K + 1) + 1) =
        K * 2 ^ (K + 1) + K * (2 ^ (K + 1) + (2 ^ (K + 1) + 1)) + 2 * K := by ring
    omega
  have h4 : 2 * weylSimExp K * (2 ^ (K + 1) + 1) ≤ 3 * (2 ^ (K + 1) + 1) * weylSimExp K := by
    have : 3 * (2 ^ (K + 1) + 1) * weylSimExp K =
        2 * weylSimExp K * (2 ^ (K + 1) + 1) + (2 ^ (K + 1) + 1) * weylSimExp K := by ring
    omega
  have hmul : 1 * (2 ^ (K + 1) + 1) * 1 ≤ (3 * K + 3) * (2 ^ (K + 1) + 1) * weylSimExp K :=
    Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) hAK
  exact ⟨by omega,
    (Nat.add_le_add (h3.trans h1) h4).trans (by rw [← h2]; exact Nat.le_add_right _ _)⟩

private lemma exists_simultaneous_rat_approx_of_polyExpSum_large_scaled {K : ℕ} (hK : 1 ≤ K)
    {δ₀ σ c : ℝ} (hδ₀ : 0 < δ₀) (hσ : 0 < σ) (hc : 0 < c) (hc1 : c ≤ 1)
    (hσA : (weylSimExp K : ℝ) * σ < 1 / 4) :
    ∃ C > 0, ∀ (N : ℕ) (Q : ℝ) (α : Fin K → ℝ), 1 ≤ N → (N : ℝ) ^ δ₀ ≤ Q → Q ≤ (N : ℝ) →
      c * (N : ℝ) * Q ^ (-σ) < ‖∑ x ∈ Finset.Ico (0 : ℤ) (N : ℤ),
        stdExp (∑ k : Fin K, α k * (x : ℝ) ^ (k.val + 1))‖ →
      ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ C * Q ^ ((weylSimExp K : ℝ) * σ) ∧
        ∀ k : Fin K, Real.distInt ((q : ℝ) * α k) ≤
          C * Q ^ ((weylSimExp K : ℝ) * σ) * (N : ℝ) ^ (-((k.val + 1 : ℕ) : ℝ)) := by
  induction K, hK using Nat.le_induction generalizing δ₀ σ c with
  | base => exact exists_simultaneous_rat_approx_one hδ₀ hσ hc
  | succ K hK ih =>
    set d : ℕ := K + 1; have hd2 : 2 ≤ d := by omega
    have hstepR : (weylSimExp d : ℝ) =
        ((3 * K + 3 : ℕ) : ℝ) * ((2 : ℝ) ^ d + 1) * (weylSimExp K : ℝ) + (2 : ℝ) ^ (d + 1) := by
      exact_mod_cast weylSimExp_step K hK
    set σ_hi : ℝ := (2 : ℝ) ^ d * σ; set σ' : ℝ := ((2 : ℝ) ^ d + 1) * σ; set σ_ih : ℝ := 2 * σ'
    have hσ'_pos : 0 < σ' := by dsimp [σ']; positivity
    have hσ_ih_pos : 0 < σ_ih := by dsimp [σ_ih]; positivity
    have hA_K_ge1 : (1 : ℝ) ≤ (weylSimExp K : ℝ) := by exact_mod_cast weylSimExp_pos K
    have hσ_ih_A : (weylSimExp K : ℝ) * σ_ih < 1 / 4 := by
      have hK3 : (2 : ℝ) ≤ ((3 * K + 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ 3 * K + 3)
      have h1 : (weylSimExp K : ℝ) * σ_ih ≤
          ((3 * K + 3 : ℕ) : ℝ) * ((2 : ℝ) ^ d + 1) * (weylSimExp K : ℝ) * σ := by
        dsimp [σ_ih, σ']
        nlinarith [mul_pos hσ (by positivity : (0 : ℝ) < ((2 : ℝ) ^ d + 1) * (weylSimExp K : ℝ))]
      nlinarith [hstepR, show (0 : ℝ) < (2 : ℝ) ^ (d + 1) * σ by positivity]
    obtain ⟨C_ih, hC_ih_pos, hIH⟩ := ih (half_pos hδ₀) hσ_ih_pos zero_lt_one le_rfl hσ_ih_A
    set W : ℝ := PaperLib.Polynomial.weylConst d (δ₀ * σ / 4)
    have hW_ge1 : 1 ≤ W := PaperLib.Polynomial.one_le_weylConst d (δ₀ * σ / 4)
    set B₀ : ℝ := (6 * W / c) ^ (2 ^ (d - 1))
    have hB₀_ge1 : 1 ≤ B₀ := one_le_pow₀ ((one_le_div hc).mpr (by linarith))
    have hB₀_pos : 0 < B₀ := lt_of_lt_of_le zero_lt_one hB₀_ge1
    set B_var : ℝ := 1 + 4 * Real.pi * (d : ℝ) * B₀
    have hB_var_ge1 : 1 ≤ B_var := by
      dsimp [B_var]; linarith [show 0 ≤ 4 * Real.pi * (d : ℝ) * B₀ by positivity]
    have hB_var_pos : 0 < B_var := lt_of_lt_of_le zero_lt_one hB_var_ge1
    set Bc : ℝ := B_var / c
    have hBc_ge1 : 1 ≤ Bc := (one_le_div hc).mpr (by linarith)
    have hBc_pos : 0 < Bc := lt_of_lt_of_le zero_lt_one hBc_ge1
    set T₁ : ℝ := (2 * Bc * (B₀ * Bc)) ^ (1 / (δ₀ * (σ' / 2)))
    set T₂ : ℝ := (B₀ * Bc) ^ (1 / (δ₀ * (1 / 4 : ℝ)))
    set T₄ : ℝ := (4 * B₀) ^ (2 : ℝ); set N₀ : ℝ := max (max T₁ T₂) (max T₄ 4)
    have hN₀_ge4 : 4 ≤ N₀ := (le_max_right T₄ 4).trans (le_max_right _ _)
    set C_unwind : ℝ := ((K + 1) ^ K * (2 : ℝ) ^ (K * K)) * B₀ ^ K * (Bc * B₀) ^ K * C_ih
    set C_big : ℝ := max (max (max (C_ih * B₀ ^ K) C_unwind) (2 * C_ih * B₀ ^ K)) (N₀ ^ d)
    have hC_big_pos : 0 < C_big :=
      lt_of_lt_of_le (by positivity : (0 : ℝ) < N₀ ^ d) (le_max_right _ _)
    refine ⟨C_big, hC_big_pos, fun N Q α hN hQlo hQhi hlarge ↦ ?_⟩
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hN_ge1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hQ_ge1 : 1 ≤ Q := (Real.one_le_rpow hN_ge1 hδ₀.le).trans hQlo
    have hQ_pos : 0 < Q := lt_of_lt_of_le zero_lt_one hQ_ge1
    by_cases hN_small : (N : ℝ) ≤ N₀
    · exact small_scale_rat_approx hN hQ_ge1 (by linarith) (Nat.cast_nonneg _) hσ.le hN_small
        (le_max_right _ _) α
    push Not at hN_small
    have hN_gt4 : (4 : ℝ) < N := lt_of_le_of_lt hN₀_ge4 hN_small
    have hN_gtT₁ : T₁ < N := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) hN_small
    have hN_gtT₂ : T₂ < N := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) hN_small
    have hN_gtT₄ : T₄ < N := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hN_small
    have hσ_sum_lt : σ_hi + σ' < 1 / 4 := by
      have h1 := mul_le_mul_of_nonneg_right
        (by exact_mod_cast (weylSimExp_ineqs hK).1 : (2 * (2 : ℝ) ^ d + 1) ≤ (weylSimExp d : ℝ))
        hσ.le
      have : σ_hi + σ' = (2 * (2 : ℝ) ^ d + 1) * σ := by dsimp [σ_hi, σ']; ring
      linarith
    have hB₀_Q_lt : B₀ * Q ^ σ_hi ≤ (N : ℝ) ^ (3 / 4 : ℝ) := by
      have hQ_pow : Q ^ σ_hi ≤ (N : ℝ) ^ (1 / 4 : ℝ) :=
        (Real.rpow_le_rpow hQ_pos.le hQhi (by dsimp [σ_hi]; positivity)).trans
          (Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith))
      have hB₀_lt : B₀ ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
        have := Real.rpow_lt_rpow (by positivity) hN_gtT₄ (by norm_num : (0 : ℝ) < 1 / 2)
        rw [← Real.rpow_mul (by positivity), show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num,
          Real.rpow_one] at this; linarith
      exact (mul_le_mul hB₀_lt hQ_pow (by positivity) (by positivity)).trans_eq
        (by rw [← Real.rpow_add hN_pos]; norm_num)
    obtain ⟨q₀, a₀, hq₀_pos, hq₀_le, hγTop_le⟩ :=
      weyl_top_coeff_approx hd2 hN hδ₀ hσ hc hQlo α hlarge rfl hB₀_ge1 hN_gt4 hB₀_Q_lt
    have hq₀R_pos : (0 : ℝ) < q₀ := Nat.cast_pos.mpr hq₀_pos
    obtain ⟨r₀, m₀, hr₀_lt, hm₀_le, hmax_large⟩ :=
      exists_residue_abel_subinterval hN hq₀_pos hQ_ge1 (by positivity) hc hB₀_pos
        rfl a₀ α hγTop_le hlarge
    have hmax_Bc : (N : ℝ) / ((q₀ : ℝ) * Bc) * Q ^ (-σ') <
        ‖∑ y ∈ Finset.range m₀,
          stdExp (∑ k : Fin K, α k.castSucc * (((q₀ * y + r₀ : ℕ) : ℝ)) ^ (k.val + 1))‖ := by
      have h1 : (N : ℝ) / ((q₀ : ℝ) * Bc) = c * (N : ℝ) / ((q₀ : ℝ) * B_var) := by
        dsimp [Bc]; field_simp [hc.ne', hq₀R_pos.ne', hB_var_pos.ne']
      rwa [h1, ← (by dsimp [σ_hi, σ']; ring : σ_hi + σ = σ')]
    have hm₀_pos_real : (N : ℝ) / ((q₀ : ℝ) * Bc) * Q ^ (-σ') < (m₀ : ℝ) :=
      hmax_Bc.trans_le ((norm_sum_le _ _).trans (by simp))
    have hm₀_pos : 1 ≤ m₀ := by
      by_contra h0; rw [show m₀ = 0 by omega, Nat.cast_zero] at hm₀_pos_real
      linarith [show 0 < (N : ℝ) / ((q₀ : ℝ) * Bc) * Q ^ (-σ') by positivity]
    have hm₀_posR : (0 : ℝ) < (m₀ : ℝ) := Nat.cast_pos.mpr hm₀_pos
    have hm₀_le_N : (m₀ : ℝ) ≤ (N : ℝ) := by
      have : N ≤ N * q₀ := Nat.le_mul_of_pos_right N hq₀_pos
      have : (N + 1) * q₀ = N * q₀ + q₀ := by ring
      have hlt : N + q₀ - 1 - r₀ < (N + 1) * q₀ := by omega
      exact_mod_cast hm₀_le.trans (Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hq₀_pos).mpr hlt))
    have hq₀_le_N : (q₀ : ℝ) ≤ (N : ℝ) := hq₀_le.trans (hB₀_Q_lt.trans (by
      conv_rhs => rw [← Real.rpow_one (N : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le hN_ge1 (by norm_num)))
    have hm₀_le_2Nq : (m₀ : ℝ) ≤ 2 * ((N : ℝ) / (q₀ : ℝ)) := by
      have hreal : (((N + q₀ - 1 - r₀) / q₀ : ℕ) : ℝ) ≤ (N : ℝ) / (q₀ : ℝ) + 1 :=
        ((le_div_iff₀ hq₀R_pos).mpr (by exact_mod_cast
          (Nat.div_mul_le_self (N + q₀ - 1 - r₀) q₀).trans (by omega) :
            (((N + q₀ - 1 - r₀) / q₀ : ℕ) : ℝ) * (q₀ : ℝ) ≤ (N : ℝ) + (q₀ : ℝ))).trans_eq
          (by field_simp [hq₀R_pos.ne'])
      have h1 : (1 : ℝ) ≤ (N : ℝ) / (q₀ : ℝ) := (one_le_div hq₀R_pos).mpr hq₀_le_N
      have : (m₀ : ℝ) ≤ (((N + q₀ - 1 - r₀) / q₀ : ℕ) : ℝ) := by exact_mod_cast hm₀_le
      linarith
    have hN_div_m₀ : (N : ℝ) / (m₀ : ℝ) ≤ Bc * B₀ * Q ^ (σ_hi + σ') := by
      have h1 : (N : ℝ) / (Bc * B₀ * Q ^ (σ_hi + σ')) < (m₀ : ℝ) := by
        rw [show (N : ℝ) / (Bc * B₀ * Q ^ (σ_hi + σ')) =
          (N : ℝ) / (Bc * B₀ * Q ^ σ_hi) * Q ^ (-σ') by
          rw [Real.rpow_add hQ_pos, Real.rpow_neg hQ_pos.le]
          field_simp [hBc_pos.ne', hB₀_pos.ne',
            (Real.rpow_pos_of_pos hQ_pos σ_hi).ne', (Real.rpow_pos_of_pos hQ_pos σ').ne']]
        exact (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hN_pos.le (by positivity)
          ((mul_le_mul_of_nonneg_right hq₀_le hBc_pos.le).trans_eq (by ring)))
          (by positivity)).trans_lt hm₀_pos_real
      rw [div_le_iff₀ hm₀_posR]; linarith [(div_lt_iff₀ (by positivity)).mp h1]
    have hB₀Bc_le_Q : B₀ * Bc ≤ Q ^ (1 / 4 : ℝ) :=
      le_rpow_of_thresh (by positivity) hN_pos hδ₀ (by norm_num) hQlo hN_gtT₂
    have hm₀_ge_34 : (B₀ * Bc)⁻¹ * Q ^ (3 / 4 : ℝ) ≤ (m₀ : ℝ) := by
      have h1 : (Q / (B₀ * Bc)) * Q ^ (-(σ_hi + σ')) ≤ (m₀ : ℝ) := by
        rw [show (Q / (B₀ * Bc)) * Q ^ (-(σ_hi + σ')) = Q / (Bc * B₀ * Q ^ (σ_hi + σ')) by
          rw [Real.rpow_neg hQ_pos.le]
          field_simp [hB₀_pos.ne', hBc_pos.ne', (Real.rpow_pos_of_pos hQ_pos _).ne']]
        exact (div_le_div_of_nonneg_right hQhi (by positivity)).trans
          ((div_le_iff₀ (by positivity)).mpr (by linarith [(div_le_iff₀ hm₀_posR).mp hN_div_m₀]))
      have hQ34 : Q ^ (3 / 4 : ℝ) = Q * Q ^ (-(1 / 4 : ℝ)) := by
        rw [show Q * Q ^ (-(1 / 4 : ℝ)) = Q ^ (1 : ℝ) * Q ^ (-(1 / 4 : ℝ)) by rw [Real.rpow_one],
          ← Real.rpow_add hQ_pos]; norm_num
      exact ((by rw [hQ34]; ring :
        (B₀ * Bc)⁻¹ * Q ^ (3 / 4 : ℝ) = (Q / (B₀ * Bc)) * Q ^ (-(1 / 4 : ℝ))).trans_le
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hQ_ge1 (by linarith))
          (by positivity))).trans h1
    set Q_ih : ℝ := min Q (m₀ : ℝ)
    have hQ_ih_ge_34 : (B₀ * Bc)⁻¹ * Q ^ (3 / 4 : ℝ) ≤ Q_ih := by
      refine le_min ?_ hm₀_ge_34
      have h1 : (B₀ * Bc)⁻¹ * Q ^ (3 / 4 : ℝ) ≤ 1 * Q ^ (1 : ℝ) :=
        mul_le_mul (inv_le_one_of_one_le₀ (one_le_mul_of_one_le_of_one_le hB₀_ge1 hBc_ge1))
          (Real.rpow_le_rpow_of_exponent_le hQ_ge1 (by norm_num)) (by positivity) zero_le_one
      exact h1.trans_eq (by rw [one_mul, Real.rpow_one])
    have hQ_ih_ge_Qhalf : Q ^ (1 / 2 : ℝ) ≤ Q_ih := by
      refine (le_trans ?_ hQ_ih_ge_34)
      rw [show (B₀ * Bc)⁻¹ * Q ^ (3 / 4 : ℝ) = Q ^ (3 / 4 : ℝ) / (B₀ * Bc) by ring,
        le_div_iff₀ (by positivity)]
      exact (mul_le_mul_of_nonneg_left hB₀Bc_le_Q (by positivity)).trans_eq
        (by rw [← Real.rpow_add hQ_pos]; norm_num)
    have hQ_ih_ge1 : 1 ≤ Q_ih := (Real.one_le_rpow hQ_ge1 (by norm_num)).trans hQ_ih_ge_Qhalf
    have hQ_ih_pos : 0 < Q_ih := lt_of_lt_of_le zero_lt_one hQ_ih_ge1
    have hQ_ih_lo : (m₀ : ℝ) ^ (δ₀ / 2) ≤ Q_ih :=
      ((Real.rpow_le_rpow hm₀_posR.le hm₀_le_N (by positivity)).trans (by
        rw [show (N : ℝ) ^ (δ₀ / 2) = ((N : ℝ) ^ δ₀) ^ (1 / 2 : ℝ) by
          rw [← Real.rpow_mul hN_pos.le]; congr 1; ring]
        exact Real.rpow_le_rpow (by positivity) hQlo (by norm_num))).trans hQ_ih_ge_Qhalf
    have hQ_ih_rpow : 2 * Bc * Q ^ σ' ≤ Q_ih ^ σ_ih := by
      have h2Bc_Q := le_rpow_of_thresh (by positivity) hN_pos hδ₀ (half_pos hσ'_pos) hQlo hN_gtT₁
      have hBB_rpow : (B₀ * Bc)⁻¹ ≤ (B₀ * Bc) ^ (-σ_ih) := by
        have := mul_le_mul_of_nonneg_right hA_K_ge1 hσ_ih_pos.le
        rw [← Real.rpow_neg_one (B₀ * Bc)]
        exact Real.rpow_le_rpow_of_exponent_le
          (one_le_mul_of_one_le_of_one_le hB₀_ge1 hBc_ge1) (by linarith)
      refine (((by field_simp [hB₀_pos.ne', hBc_pos.ne'] :
          2 * Bc * Q ^ σ' = (B₀ * Bc)⁻¹ * (2 * Bc * (B₀ * Bc)) * Q ^ σ').trans_le
        (mul_le_mul_of_nonneg_right (mul_le_mul hBB_rpow h2Bc_Q (by positivity) (by positivity))
          (by positivity))).trans_eq ?_).trans
        (Real.rpow_le_rpow (by positivity) hQ_ih_ge_34 hσ_ih_pos.le)
      rw [mul_assoc, ← Real.rpow_add hQ_pos]
      conv_rhs =>
        rw [Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow (by positivity),
          ← Real.rpow_neg (by positivity), ← Real.rpow_mul hQ_pos.le]
      congr 2; dsimp [σ_ih]; ring
    let αLow : Fin K → ℝ := fun k ↦ α k.castSucc
    obtain ⟨c₀, αLow', hαLow'_def, hαLow'_eval⟩ := poly_expand_linear_shift αLow q₀ r₀
    have hIH_large : 1 * (m₀ : ℝ) * Q_ih ^ (-σ_ih) <
        ‖∑ x ∈ Finset.Ico (0 : ℤ) (m₀ : ℤ),
          stdExp (∑ k : Fin K, αLow' k * (x : ℝ) ^ (k.val + 1))‖ := by
      have hnorm_shift : ‖∑ y ∈ Finset.range m₀,
            stdExp (∑ k : Fin K, αLow k * (((q₀ * y + r₀ : ℕ) : ℝ)) ^ (k.val + 1))‖ =
          ‖∑ x ∈ Finset.Ico (0 : ℤ) (m₀ : ℤ),
            stdExp (∑ k : Fin K, αLow' k * (x : ℝ) ^ (k.val + 1))‖ := by
        rw [sum_Ico_int_eq_sum_range_nat m₀
          (fun z ↦ stdExp (∑ k : Fin K, αLow' k * z ^ (k.val + 1)))]
        rw [show ∑ y ∈ Finset.range m₀,
              stdExp (∑ k : Fin K, αLow k * (((q₀ * y + r₀ : ℕ) : ℝ)) ^ (k.val + 1)) =
            stdExp c₀ * ∑ y ∈ Finset.range m₀,
              stdExp (∑ k : Fin K, αLow' k * (y : ℝ) ^ (k.val + 1)) by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ ↦ ?_
            rw [show (((q₀ * y + r₀ : ℕ) : ℝ)) = (q₀ : ℝ) * (y : ℝ) + (r₀ : ℝ) by push_cast; ring,
              hαLow'_eval (y : ℝ), stdExp_add],
          norm_mul, norm_stdExp, one_mul]
      rw [one_mul, ← hnorm_shift]
      have h1 : (m₀ : ℝ) / (2 * Bc) ≤ (N : ℝ) / ((q₀ : ℝ) * Bc) :=
        (div_le_div_of_nonneg_right hm₀_le_2Nq (by positivity)).trans_eq
          (by field_simp [hq₀R_pos.ne', hBc_pos.ne'])
      have h2 : Q_ih ^ (-σ_ih) ≤ (2 * Bc)⁻¹ * Q ^ (-σ') := by
        rw [Real.rpow_neg hQ_ih_pos.le, Real.rpow_neg hQ_pos.le, ← mul_inv (2 * Bc) (Q ^ σ')]
        exact inv_anti₀ (by positivity) hQ_ih_rpow
      exact (((mul_le_mul_of_nonneg_left h2 hm₀_posR.le).trans_eq
        (by rw [div_eq_mul_inv]; ring)).trans
        (mul_le_mul_of_nonneg_right h1 (by positivity))).trans_lt hmax_Bc
    obtain ⟨q₁, hq₁_pos, hq₁_le, hq₁_approx⟩ :=
      hIH m₀ Q_ih αLow' hm₀_pos hQ_ih_lo (min_le_right _ _) hIH_large
    have hQ_ih_pow_le := Real.rpow_le_rpow hQ_ih_pos.le (min_le_left Q (m₀ : ℝ))
      (by positivity : 0 ≤ (weylSimExp K : ℝ) * σ_ih)
    set E_ih : ℝ := C_ih * Q ^ ((weylSimExp K : ℝ) * σ_ih)
    have hq₁_le_Q : (q₁ : ℝ) ≤ E_ih :=
      hq₁_le.trans (mul_le_mul_of_nonneg_left hQ_ih_pow_le hC_ih_pos.le)
    have hunwind := unwind_triangular_distInt (E := E_ih) αLow q₀ q₁ r₀ hq₀_pos hm₀_posR hN_ge1
      hm₀_le_N (by exact_mod_cast hr₀_lt.le) hq₀_le_N (by positivity) fun j ↦ by
        have hj := hq₁_approx j; rw [hαLow'_def j] at hj
        exact hj.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hQ_ih_pow_le hC_ih_pos.le) (by positivity))
    have hexp_le : (K : ℝ) * σ_hi + (K : ℝ) * (σ_hi + σ') + (weylSimExp K : ℝ) * σ_ih ≤
        (weylSimExp d : ℝ) * σ := by
      have h1 := mul_le_mul_of_nonneg_right (by exact_mod_cast (weylSimExp_ineqs hK).2 :
        ((K : ℝ) * (2 : ℝ) ^ d + (K : ℝ) * ((2 : ℝ) ^ d + ((2 : ℝ) ^ d + 1)) +
          2 * (weylSimExp K : ℝ) * ((2 : ℝ) ^ d + 1)) ≤ (weylSimExp d : ℝ)) hσ.le
      have : (K : ℝ) * σ_hi + (K : ℝ) * (σ_hi + σ') + (weylSimExp K : ℝ) * σ_ih =
          ((K : ℝ) * (2 : ℝ) ^ d + (K : ℝ) * ((2 : ℝ) ^ d + ((2 : ℝ) ^ d + 1)) +
            2 * (weylSimExp K : ℝ) * ((2 : ℝ) ^ d + 1)) * σ := by dsimp [σ_hi, σ', σ_ih]; ring
      linarith
    have hexp_q_le : (weylSimExp K : ℝ) * σ_ih + (K : ℝ) * σ_hi ≤ (weylSimExp d : ℝ) * σ := by
      linarith [show 0 ≤ (K : ℝ) * (σ_hi + σ') by positivity]
    have hq₀K : (q₀ : ℝ) ^ K ≤ B₀ ^ K * Q ^ ((K : ℝ) * σ_hi) :=
      (pow_le_pow_left₀ hq₀R_pos.le hq₀_le K).trans_eq (by
        rw [mul_pow, ← Real.rpow_natCast (Q ^ σ_hi) K, ← Real.rpow_mul hQ_pos.le, mul_comm σ_hi])
    refine ⟨q₁ * q₀ ^ K, Nat.mul_pos hq₁_pos (Nat.pow_pos hq₀_pos), ?_, fun k ↦ ?_⟩
    · rw [Nat.cast_mul, Nat.cast_pow]
      exact ((mul_le_mul hq₁_le_Q hq₀K (by positivity) (by positivity)).trans_eq (by
        rw [show (C_ih * Q ^ ((weylSimExp K : ℝ) * σ_ih)) * (B₀ ^ K * Q ^ ((K : ℝ) * σ_hi)) =
          (C_ih * B₀ ^ K) * (Q ^ ((weylSimExp K : ℝ) * σ_ih) * Q ^ ((K : ℝ) * σ_hi)) by ring,
          ← Real.rpow_add hQ_pos])).trans
        (mul_le_mul (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _))
          (Real.rpow_le_rpow_of_exponent_le hQ_ge1 hexp_q_le) (by positivity) hC_big_pos.le)
    · refine Fin.lastCases ?_ (fun j ↦ ?_) k
      · rw [show (Fin.last K).val + 1 = d from rfl]
        have hq_split : ((q₁ * q₀ ^ K : ℕ) : ℝ) * α (Fin.last K) =
            ((q₁ * q₀ ^ (K - 1) : ℕ) : ℝ) * ((q₀ : ℝ) * α (Fin.last K)) := by
          rw [show q₀ ^ K = q₀ ^ (K - 1) * q₀ by rw [← pow_succ, Nat.sub_add_cancel hK]]
          push_cast; ring
        have hdist_top : Real.distInt ((q₀ : ℝ) * α (Fin.last K)) ≤
            2 * B₀ * Q ^ σ_hi * (N : ℝ) ^ (-(d : ℝ)) := by
          have hγ : |α (Fin.last K) - (a₀ : ℝ) / (q₀ : ℝ)| ≤
              2 * B₀ * Q ^ σ_hi / ((q₀ : ℝ) * (N : ℝ) ^ d) := by
            simpa only [show Fin.last K = (⟨d - 1, by omega⟩ : Fin d) from
              Fin.ext (by simp [d])] using hγTop_le
          exact ((Real.distInt_le_abs_sub_int _ a₀).trans_eq (by
            rw [show (q₀ : ℝ) * α (Fin.last K) - (a₀ : ℝ) =
              (q₀ : ℝ) * (α (Fin.last K) - (a₀ : ℝ) / (q₀ : ℝ)) by field_simp [hq₀R_pos.ne'],
              abs_mul, abs_of_pos hq₀R_pos])).trans
            ((mul_le_mul_of_nonneg_left hγ hq₀R_pos.le).trans_eq (by
              rw [Real.rpow_neg hN_pos.le, Real.rpow_natCast]
              field_simp [hq₀R_pos.ne', pow_ne_zero d hN_pos.ne']))
        have hq₀_pred : (q₀ : ℝ) ^ (K - 1) ≤ B₀ ^ (K - 1) * Q ^ (((K - 1 : ℕ) : ℝ) * σ_hi) :=
          (pow_le_pow_left₀ hq₀R_pos.le hq₀_le (K - 1)).trans_eq (by
            rw [mul_pow, ← Real.rpow_natCast (Q ^ σ_hi), ← Real.rpow_mul hQ_pos.le, mul_comm σ_hi])
        have hq_pref : ((q₁ * q₀ ^ (K - 1) : ℕ) : ℝ) * (2 * B₀ * Q ^ σ_hi) ≤
            (2 * C_ih * B₀ ^ K) * Q ^ ((weylSimExp K : ℝ) * σ_ih + (K : ℝ) * σ_hi) := by
          rw [Nat.cast_mul, Nat.cast_pow]
          have hB₀_K : B₀ ^ (K - 1) * B₀ = B₀ ^ K := by rw [← pow_succ, Nat.sub_add_cancel hK]
          have hK_exp : ((K - 1 : ℕ) : ℝ) * σ_hi + σ_hi = (K : ℝ) * σ_hi := by
            rw [Nat.cast_sub hK, Nat.cast_one]; ring
          exact (mul_le_mul_of_nonneg_right
            (mul_le_mul hq₁_le_Q hq₀_pred (by positivity) (by positivity))
            (by positivity)).trans_eq (by
              rw [show (C_ih * Q ^ ((weylSimExp K : ℝ) * σ_ih)) *
                  (B₀ ^ (K - 1) * Q ^ (((K - 1 : ℕ) : ℝ) * σ_hi)) * (2 * B₀ * Q ^ σ_hi) =
                (2 * C_ih * (B₀ ^ (K - 1) * B₀)) * (Q ^ ((weylSimExp K : ℝ) * σ_ih) *
                  (Q ^ (((K - 1 : ℕ) : ℝ) * σ_hi) * Q ^ σ_hi)) by ring,
                hB₀_K, ← Real.rpow_add hQ_pos, hK_exp, ← Real.rpow_add hQ_pos])
        rw [hq_split]
        exact ((distInt_natMul_le _ _).trans (by
          rw [← mul_assoc]; exact (mul_le_mul_of_nonneg_left hdist_top (Nat.cast_nonneg _)).trans_eq
            (by ring))).trans ((mul_le_mul_of_nonneg_right hq_pref (by positivity)).trans
            (mul_le_mul_of_nonneg_right (mul_le_mul ((le_max_right _ _).trans (le_max_left _ _))
              (Real.rpow_le_rpow_of_exponent_le hQ_ge1 hexp_q_le) (by positivity) hC_big_pos.le)
              (by positivity)))
      · rw [Fin.val_castSucc j]
        have hNMK : ((N : ℝ) / (m₀ : ℝ)) ^ K ≤ (Bc * B₀) ^ K * Q ^ ((K : ℝ) * (σ_hi + σ')) :=
          (pow_le_pow_left₀ (by positivity) hN_div_m₀ K).trans_eq (by
            rw [mul_pow, ← Real.rpow_natCast (Q ^ (σ_hi + σ')) K, ← Real.rpow_mul hQ_pos.le,
              mul_comm (σ_hi + σ')])
        exact (hunwind j).trans (mul_le_mul_of_nonneg_right
          (((mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hq₀K (by positivity))
            hNMK (by positivity) (by positivity)) (by positivity)).trans_eq (by
              dsimp [C_unwind, E_ih]; rw [Real.rpow_add hQ_pos, Real.rpow_add hQ_pos]; ring)).trans
            (mul_le_mul (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _))
              (Real.rpow_le_rpow_of_exponent_le hQ_ge1 hexp_le) (by positivity) hC_big_pos.le))
          (by positivity))

/-- Simultaneous Diophantine reduction from a large one-sided degree-$K$ Weyl sum ($K \ge 1$,
$\delta_0, \sigma > 0$, $\mathrm{weylSimExp}(K)\,\sigma < 1/4$): for $N \ge 1$ and
$Q \in [N^{\delta_0}, N]$, $|\sum_{x=0}^{N-1} e(\sum_{k=1}^K \alpha_k x^k)| > N Q^{-\sigma}$ yields
$1 \le q \le C Q^{\mathrm{weylSimExp}(K)\,\sigma}$ with
$\|q \alpha_k\| \le C Q^{\mathrm{weylSimExp}(K)\,\sigma} N^{-k}$. -/
theorem exists_simultaneous_rat_approx_of_polyExpSum_large {K : ℕ} (hK : 1 ≤ K)
    {δ₀ σ : ℝ} (hδ₀ : 0 < δ₀) (hσ : 0 < σ) (hσA : (weylSimExp K : ℝ) * σ < 1 / 4) :
    ∃ C > 0, ∀ (N : ℕ) (Q : ℝ) (α : Fin K → ℝ), 1 ≤ N → (N : ℝ) ^ δ₀ ≤ Q → Q ≤ (N : ℝ) →
      (N : ℝ) * Q ^ (-σ) < ‖∑ x ∈ Finset.Ico (0 : ℤ) (N : ℤ),
        stdExp (∑ k : Fin K, α k * (x : ℝ) ^ (k.val + 1))‖ →
      ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ C * Q ^ ((weylSimExp K : ℝ) * σ) ∧
        ∀ k : Fin K, Real.distInt ((q : ℝ) * α k) ≤
          C * Q ^ ((weylSimExp K : ℝ) * σ) * (N : ℝ) ^ (-((k.val + 1 : ℕ) : ℝ)) := by
  obtain ⟨C, hC, hmain⟩ :=
    exists_simultaneous_rat_approx_of_polyExpSum_large_scaled hK hδ₀ hσ zero_lt_one le_rfl hσA
  exact ⟨C, hC, fun N Q α hN hQlo hQhi hlarge ↦ hmain N Q α hN hQlo hQhi (by rwa [one_mul])⟩

private lemma symPolyExpSum_eq_add_neg (K P : ℕ) (α : Fin K → ℝ) :
    symPolyExpSum K P α =
      (∑ x ∈ Finset.Ico (0 : ℤ) ((P + 1 : ℕ) : ℤ),
        stdExp (∑ k : Fin K, α k * (x : ℝ) ^ (k.val + 1))) +
      (∑ x ∈ Finset.Ico (0 : ℤ) ((P + 1 : ℕ) : ℤ),
        stdExp (∑ k : Fin K, ((-1 : ℝ) ^ (k.val + 1) * α k) * (x : ℝ) ^ (k.val + 1))) - 1 := by
  rw [symPolyExpSum_def, show Finset.Icc (-(P : ℤ)) (P : ℤ) =
      Finset.Ico (-(P : ℤ)) 0 ∪ Finset.Ico (0 : ℤ) ((P + 1 : ℕ) : ℤ) by
    ext x; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico]; omega,
    Finset.sum_union (Finset.disjoint_left.mpr fun _ h₁ h₂ ↦ by
      rw [Finset.mem_Ico] at h₁ h₂; omega)]
  have hneg_sum : ∑ x ∈ Finset.Ico (-(P : ℤ)) 0,
      stdExp (∑ k : Fin K, α k * (x : ℝ) ^ (k.val + 1)) =
      (∑ x ∈ Finset.Ico (0 : ℤ) ((P + 1 : ℕ) : ℤ),
        stdExp (∑ k : Fin K, ((-1 : ℝ) ^ (k.val + 1) * α k) * (x : ℝ) ^ (k.val + 1))) - 1 := by
    rw [show ∑ x ∈ Finset.Ico (0 : ℤ) ((P + 1 : ℕ) : ℤ),
          stdExp (∑ k : Fin K, ((-1 : ℝ) ^ (k.val + 1) * α k) * (x : ℝ) ^ (k.val + 1)) =
        1 + ∑ x ∈ Finset.Ico (1 : ℤ) ((P + 1 : ℕ) : ℤ),
          stdExp (∑ k : Fin K, ((-1 : ℝ) ^ (k.val + 1) * α k) * (x : ℝ) ^ (k.val + 1)) by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_Ico.mpr (by omega) : (0 : ℤ) ∈ _),
          show stdExp (∑ k : Fin K, ((-1 : ℝ) ^ (k.val + 1) * α k) *
            ((0 : ℤ) : ℝ) ^ (k.val + 1)) = 1 by simp [zero_pow (Nat.succ_ne_zero _)]]
        exact congrArg (1 + ·) (Finset.sum_congr
          (by ext x; simp only [Finset.mem_erase, Finset.mem_Ico]; omega) fun _ _ ↦ rfl),
      add_sub_cancel_left]
    refine Finset.sum_nbij (fun x : ℤ ↦ -x) (fun x hx ↦ by rw [Finset.mem_Ico] at hx ⊢; omega)
      (fun _ _ _ _ h ↦ by dsimp only at h; omega)
      (fun y hy ↦ ⟨-y, Finset.mem_coe.mpr (Finset.mem_Ico.mpr (by
        rw [Finset.mem_coe, Finset.mem_Ico] at hy; omega)), neg_neg y⟩) fun x _ ↦
      congrArg stdExp (Finset.sum_congr rfl fun k _ ↦ by
        rw [Int.cast_neg, show (-x : ℝ) = (-1 : ℝ) * (x : ℝ) by ring, mul_pow,
          show ((-1 : ℝ) ^ (k.val + 1) * α k) * ((-1 : ℝ) ^ (k.val + 1) * (x : ℝ) ^ (k.val + 1)) =
            (((-1 : ℝ) * (-1 : ℝ)) ^ (k.val + 1)) * (α k * (x : ℝ) ^ (k.val + 1)) by
              rw [mul_pow]; ring]; norm_num)
  rw [hneg_sum]; ring

/-- Simultaneous Diophantine reduction from a large symmetric degree-$K$ Weyl sum ($K \ge 1$,
$\delta_0, \sigma > 0$, $\mathrm{weylSimExp}(K)\,\sigma < 1/4$): for $P \ge 1$ and
$Q \in [P^{\delta_0}, P]$, $\lvert\mathrm{symPolyExpSum}(K, P, \alpha)\rvert > P Q^{-\sigma}$ yields
$1 \le q \le C Q^{\mathrm{weylSimExp}(K)\,\sigma}$ with
$\|q \alpha_k\| \le C Q^{\mathrm{weylSimExp}(K)\,\sigma} P^{-k}$. -/
theorem exists_simultaneous_rat_approx_of_symPolyExpSum_large {K : ℕ} (hK : 1 ≤ K)
    {δ₀ σ : ℝ} (hδ₀ : 0 < δ₀) (hσ : 0 < σ) (hσA : (weylSimExp K : ℝ) * σ < 1 / 4) :
    ∃ C > 0, ∀ (P : ℕ) (Q : ℝ) (α : Fin K → ℝ), 1 ≤ P → (P : ℝ) ^ δ₀ ≤ Q → Q ≤ (P : ℝ) →
      (P : ℝ) * Q ^ (-σ) < ‖symPolyExpSum K P α‖ →
      ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ C * Q ^ ((weylSimExp K : ℝ) * σ) ∧
        ∀ k : Fin K, Real.distInt ((q : ℝ) * α k) ≤
          C * Q ^ ((weylSimExp K : ℝ) * σ) * (P : ℝ) ^ (-((k.val + 1 : ℕ) : ℝ)) := by
  obtain ⟨C₁, hC₁_pos, hmain⟩ :=
    exists_simultaneous_rat_approx_of_polyExpSum_large_scaled hK (half_pos hδ₀) hσ
      (by norm_num : (0 : ℝ) < 1 / 8) (by norm_num : (1 / 8 : ℝ) ≤ 1) hσA
  set C : ℝ := max (C₁ * (2 : ℝ) ^ K) (4 ^ K)
  refine ⟨C, lt_of_lt_of_le (by positivity : (0 : ℝ) < 4 ^ K) (le_max_right _ _),
    fun P Q α hP hQlo hQhi hlarge ↦ ?_⟩
  have hP_pos : (0 : ℝ) < P := Nat.cast_pos.mpr hP
  have hP_ge1 : (1 : ℝ) ≤ P := by exact_mod_cast hP
  have hQ_ge1 : 1 ≤ Q := (Real.one_le_rpow hP_ge1 hδ₀.le).trans hQlo
  have hQ_pos : 0 < Q := lt_of_lt_of_le zero_lt_one hQ_ge1
  by_cases hP_small : P < 4
  · exact small_scale_rat_approx hP hQ_ge1 (by norm_num : (1 : ℝ) ≤ 4) (Nat.cast_nonneg _) hσ.le
      (by exact_mod_cast hP_small.le) (le_max_right _ _) α
  push Not at hP_small; have hP4 : (4 : ℝ) ≤ P := by exact_mod_cast hP_small
  set N : ℕ := P + 1; have hN_le2P : (N : ℝ) ≤ 2 * (P : ℝ) := by dsimp [N]; push_cast; linarith
  have hQlo_N : (N : ℝ) ^ (δ₀ / 2) ≤ Q := by
    have hN_sq : (N : ℝ) ≤ (P : ℝ) ^ (2 : ℝ) := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq]; nlinarith
    have h1 := Real.rpow_le_rpow (by positivity) hN_sq (by positivity : 0 ≤ δ₀ / 2)
    rw [← Real.rpow_mul hP_pos.le, show (2 : ℝ) * (δ₀ / 2) = δ₀ by ring] at h1; exact h1.trans hQlo
  have hQhi_N : Q ≤ (N : ℝ) := hQhi.trans (by dsimp [N]; push_cast; linarith)
  have hσ_lt1 : σ < 1 / 4 := by
    have : (1 : ℝ) ≤ (weylSimExp K : ℝ) := by exact_mod_cast weylSimExp_pos K
    nlinarith
  have h1_le_half : 1 ≤ (1 / 2 : ℝ) * (P : ℝ) * Q ^ (-σ) := by
    have hQpow : (P : ℝ) ^ (-(1 / 4 : ℝ)) ≤ Q ^ (-σ) := by
      refine (Real.rpow_le_rpow_of_exponent_le hP_ge1 (by linarith : -(1 / 4 : ℝ) ≤ -σ)).trans ?_
      rw [Real.rpow_neg hP_pos.le, Real.rpow_neg hQ_pos.le]
      exact inv_anti₀ (by positivity) (Real.rpow_le_rpow hQ_pos.le hQhi hσ.le)
    have hP34 : (2 : ℝ) ≤ (P : ℝ) ^ (3 / 4 : ℝ) := by
      refine (le_trans ?_ (Real.rpow_le_rpow (by norm_num) hP4 (by norm_num)))
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      conv_lhs => rw [← Real.rpow_one (2 : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
    exact ((by linarith : (1 : ℝ) ≤ (1 / 2 : ℝ) * (P : ℝ) ^ (3 / 4 : ℝ)).trans_eq (by
      rw [mul_assoc, show (P : ℝ) * (P : ℝ) ^ (-(1 / 4 : ℝ)) =
        (P : ℝ) ^ (1 : ℝ) * (P : ℝ) ^ (-(1 / 4 : ℝ)) by rw [Real.rpow_one],
        ← Real.rpow_add hP_pos]; norm_num)).trans (mul_le_mul_of_nonneg_left hQpow (by positivity))
  let αNeg : Fin K → ℝ := fun k ↦ (-1 : ℝ) ^ (k.val + 1) * α k
  set S₁ : ℂ := ∑ x ∈ Finset.Ico (0 : ℤ) (N : ℤ), stdExp (∑ k : Fin K, α k * (x : ℝ) ^ (k.val + 1))
  set S₂ : ℂ := ∑ x ∈ Finset.Ico (0 : ℤ) (N : ℤ),
    stdExp (∑ k : Fin K, αNeg k * (x : ℝ) ^ (k.val + 1))
  have htri : ‖symPolyExpSum K P α‖ ≤ ‖S₁‖ + ‖S₂‖ + 1 := by
    rw [symPolyExpSum_eq_add_neg K P α]
    exact (norm_sub_le _ _).trans (by rw [norm_one]; exact add_le_add (norm_add_le _ _) le_rfl)
  have h18_lt : (1 / 8 : ℝ) * (N : ℝ) * Q ^ (-σ) < max ‖S₁‖ ‖S₂‖ :=
    (mul_le_mul_of_nonneg_right (by linarith : (1 / 8 : ℝ) * (N : ℝ) ≤ (1 / 4 : ℝ) * (P : ℝ))
      (by positivity)).trans_lt (by linarith [le_max_left ‖S₁‖ ‖S₂‖, le_max_right ‖S₁‖ ‖S₂‖])
  have hfinish : ∀ (α' : Fin K → ℝ),
      (∀ k : Fin K, ∀ q : ℕ, Real.distInt ((q : ℝ) * α k) = Real.distInt ((q : ℝ) * α' k)) →
      (1 / 8 : ℝ) * (N : ℝ) * Q ^ (-σ) <
        ‖∑ x ∈ Finset.Ico (0 : ℤ) (N : ℤ), stdExp (∑ k : Fin K, α' k * (x : ℝ) ^ (k.val + 1))‖ →
      ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ C * Q ^ ((weylSimExp K : ℝ) * σ) ∧
        ∀ k : Fin K, Real.distInt ((q : ℝ) * α k) ≤
          C * Q ^ ((weylSimExp K : ℝ) * σ) * (P : ℝ) ^ (-((k.val + 1 : ℕ) : ℝ)) := by
    intro α' hdist_eq hlt'
    obtain ⟨q, hq_pos, hq_le, hq_approx⟩ := hmain N Q α' (by omega) hQlo_N hQhi_N hlt'
    have hC1_le : C₁ ≤ C :=
      (le_mul_of_one_le_right hC₁_pos.le (one_le_pow₀ one_le_two)).trans (le_max_left _ _)
    refine ⟨q, hq_pos, hq_le.trans (mul_le_mul_of_nonneg_right hC1_le (by positivity)), fun k ↦ ?_⟩
    rw [hdist_eq k q]
    have hNP_pow : (N : ℝ) ^ (-((k.val + 1 : ℕ) : ℝ)) ≤ (P : ℝ) ^ (-((k.val + 1 : ℕ) : ℝ)) := by
      rw [Real.rpow_neg (by positivity), Real.rpow_neg hP_pos.le]
      exact inv_anti₀ (by positivity) (Real.rpow_le_rpow hP_pos.le
        (by dsimp [N]; push_cast; linarith) (Nat.cast_nonneg _))
    exact (hq_approx k).trans (mul_le_mul
      (mul_le_mul_of_nonneg_right hC1_le (by positivity)) hNP_pow (by positivity) (by positivity))
  rcases le_total ‖S₁‖ ‖S₂‖ with hle | hle
  · rw [max_eq_right hle] at h18_lt; exact hfinish αNeg (fun k q ↦ by
      dsimp [αNeg]; rcases Nat.even_or_odd (k.val + 1) with ⟨m, hm⟩ | ⟨m, hm⟩
      · rw [hm, show m + m = 2 * m by omega, pow_mul]; norm_num
      · rw [hm, pow_add, pow_mul, pow_one]; norm_num) h18_lt
  · rw [max_eq_left hle] at h18_lt; exact hfinish α (fun _ _ ↦ rfl) h18_lt

end CircleMethod
