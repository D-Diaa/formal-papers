module

public import PaperLib.NumberTheory.GaussSum.DedekindSum
public import TauCeti.NumberTheory.DiophantineApproximation.ContinuedFractions.Basic

import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import Mathlib.Data.Nat.Log

/-!
# Cosecant-Squared Lattice Sums, Dedekind Sums, and Continued Fractions

Euler's cosecant-squared partial-fraction series on $\mathbb{R} \setminus \mathbb{Z}$, the
cosecant-squared lattice sum $\sum_{r=1}^{q-1} \sin^{-2}(\pi r / q) \sin^{-2}(\pi r p / q)$ and
its double congruence-lattice reciprocal-square identity, the inhomogeneous fractional-part bridge
to `GaussSum.dedekindSum`, Hickerson's continued-fraction telescoping identity, and logarithmic
convergent-denominator growth plus quadratic-logarithmic cosecant-squared lattice sum bounds for
irrationals with bounded partial quotients.

## Main declarations

- `NumberTheory.Discrepancy.hasSum_int_one_div_add_sq`, `tsum_int_one_div_add_sq`
- `NumberTheory.Discrepancy.cosecantSqLatticeSum`, `cosecantSqLatticeSum_def`,
  `cosecantSqLatticeSum_zero`, `cosecantSqLatticeSum_one`, `cosecantSqLatticeSum_nonneg`,
  `cosecantSqLatticeSum_neg_left`, `cosecantSqLatticeSum_add_mul`, `cosecantSqLatticeSum_congr`,
  `cosecantSqLatticeSum_eq_of_mul_modEq_one`, `cosecantSqLatticeSum_one_two`
- `NumberTheory.Discrepancy.nonMultCongruenceLattice`, `nonMultCongruenceLattice_def`,
  `mem_nonMultCongruenceLattice`, `summable_nonMultCongruenceLattice_inv_sq`,
  `tsum_nonMultCongruenceLattice_inv_sq`
- `NumberTheory.Discrepancy.sum_half_sub_fract_eq_dedekindSum`
- `NumberTheory.Discrepancy.cfPartialQuotient`, `cfPartialQuotient_def`, `cfPartialQuotient_zero`,
  `cfPartialQuotient_succ`, `one_le_cfPartialQuotient_succ`, `den_convergent_zero`,
  `num_convergent_zero`, `den_convergent_one`, `num_convergent_one`, `den_convergent_add_two`,
  `num_convergent_add_two`, `abs_twelve_mul_dedekindSum_convergent_sub_altSum_le`,
  `abs_twelve_mul_dedekindSum_convergent_add_altSum_range_le`
- `NumberTheory.Discrepancy.log_den_convergent_le_of_bdd`, `le_log_den_convergent`,
  `cosecantSqLatticeSum_convergent_le_of_bdd`
-/

@[expose] public section

open Finset Filter
open scoped Topology UpperHalfPlane

namespace NumberTheory.Discrepancy

/-! ### Euler's cosecant-squared partial-fraction series -/

section CosecantSeries

private lemma summable_int_one_div_add_sq (x : ℝ) :
    Summable fun k : ℤ ↦ 1 / (x + (k : ℝ)) ^ 2 := by
  have hnat : ∀ y : ℝ, Summable fun n : ℕ ↦ 1 / (y + (n : ℝ)) ^ 2 := fun y ↦ by
    obtain ⟨N, hN⟩ := exists_nat_gt (2 * |y|)
    rw [← summable_nat_add_iff N]
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
      (((Real.summable_nat_pow_inv.mpr Nat.one_lt_two).mul_left (4 : ℝ)).comp_injective
        (add_left_injective N))
    have hNpos : (0 : ℝ) < (n + N : ℕ) := by
      have h0 : 0 < N := by
        by_contra h
        rw [Nat.eq_zero_of_not_pos h, Nat.cast_zero] at hN; linarith [abs_nonneg y]
      exact_mod_cast Nat.add_pos_right n h0
    have hlow : ((n + N : ℕ) : ℝ) / 2 ≤ y + ((n + N : ℕ) : ℝ) := by
      push_cast; linarith [neg_abs_le y]
    calc 1 / (y + ((n + N : ℕ) : ℝ)) ^ 2
        ≤ 1 / (((n + N : ℕ) : ℝ) / 2) ^ 2 :=
          one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) hlow 2)
      _ = 4 * (((n + N : ℕ) : ℝ) ^ 2)⁻¹ := by ring
  rw [summable_int_iff_summable_nat_and_neg]
  exact ⟨hnat x, (hnat (-x)).congr fun n ↦ by congr 1; push_cast; ring⟩

private lemma complex_tsum_one_div_add_sq_uhp {z : ℂ} (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet) :
    ∑' n : ℤ, (1 : ℂ) / (z + (n : ℂ)) ^ 2 = (Real.pi : ℂ) ^ 2 / Complex.sin (Real.pi * z) ^ 2 := by
  have hiter := iteratedDerivWithin_cot_pi_mul_eq_mul_tsum_div_pow (k := 1) le_rfl hz
  rw [iteratedDerivWithin_one,
    derivWithin_of_isOpen UpperHalfPlane.isOpen_upperHalfPlaneSet hz] at hiter
  have hsin : Complex.sin ((Real.pi : ℂ) * z) ≠ 0 :=
    sin_pi_mul_ne_zero (UpperHalfPlane.coe_mem_integerComplement ⟨z, hz⟩)
  have hderiv : HasDerivAt (fun w : ℂ ↦ (Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * w))
      (-((Real.pi : ℂ) ^ 2 / Complex.sin ((Real.pi : ℂ) * z) ^ 2)) z := by
    have hcot : (fun w : ℂ ↦ (Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * w)) =
        fun w : ℂ ↦ (Real.pi : ℂ) * (Complex.cos ((Real.pi : ℂ) * w) /
          Complex.sin ((Real.pi : ℂ) * w)) := funext fun w ↦ by rw [Complex.cot]
    rw [hcot]
    have hmul : HasDerivAt (fun w : ℂ ↦ (Real.pi : ℂ) * w) (Real.pi : ℂ) z := by
      simpa using (hasDerivAt_id z).const_mul (Real.pi : ℂ)
    have hcos := (Complex.hasDerivAt_cos ((Real.pi : ℂ) * z)).comp z hmul
    have hsin' := (Complex.hasDerivAt_sin ((Real.pi : ℂ) * z)).comp z hmul
    have hq := (hcos.div hsin' hsin).const_mul (Real.pi : ℂ)
    convert hq using 1
    · ext w; rfl
    · have hcos_sq : Complex.cos ((Real.pi : ℂ) * z) ^ 2 =
          1 - Complex.sin ((Real.pi : ℂ) * z) ^ 2 :=
        eq_sub_of_add_eq' (Complex.sin_sq_add_cos_sq ((Real.pi : ℂ) * z))
      simp only [Function.comp_apply]
      field_simp [hsin]
      rw [hcos_sq]; ring
  rw [hderiv.deriv] at hiter
  simp only [pow_one, Nat.factorial_one, Nat.cast_one, mul_one, neg_mul, one_mul,
    Nat.reduceAdd] at hiter
  exact neg_inj.mp hiter.symm

/-- Euler's partial-fraction series for $\pi^2 / \sin^2(\pi x)$ on $\mathbb{R} \setminus
\mathbb{Z}$: $\sum_{k \in \mathbb{Z}} (x + k)^{-2} = \pi^2 / \sin^2(\pi x)$. -/
theorem hasSum_int_one_div_add_sq {x : ℝ} (hx : ∀ k : ℤ, x ≠ k) :
    HasSum (fun k : ℤ ↦ 1 / (x + (k : ℝ)) ^ 2) (Real.pi ^ 2 / Real.sin (Real.pi * x) ^ 2) := by
  have hsumR := summable_int_one_div_add_sq x
  suffices htsum : ∑' k : ℤ, 1 / (x + (k : ℝ)) ^ 2 = Real.pi ^ 2 / Real.sin (Real.pi * x) ^ 2 by
    rw [← htsum]; exact hsumR.hasSum
  apply Complex.ofReal_injective
  rw [show ((∑' k : ℤ, 1 / (x + (k : ℝ)) ^ 2 : ℝ) : ℂ) =
      ∑' k : ℤ, (1 : ℂ) / ((x : ℂ) + (k : ℂ)) ^ 2 by
    rw [Complex.ofReal_tsum]; congr 1; ext k; push_cast; rfl]
  have hdom : Tendsto (fun y : ℝ ↦ ∑' k : ℤ, (1 : ℂ) / (((x : ℂ) + (y : ℂ) * Complex.I) + k) ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 (∑' k : ℤ, (1 : ℂ) / ((x : ℂ) + k) ^ 2)) := by
    refine tendsto_tsum_of_dominated_convergence hsumR (fun k ↦ ?_) ?_
    · have hne : (x : ℂ) + (k : ℂ) ≠ 0 := fun h ↦ hx (-k) (by
        have hre : x + (k : ℝ) = 0 := by simpa using congrArg Complex.re h
        push_cast; linarith)
      have hcont : ContinuousAt
          (fun y : ℝ ↦ (1 : ℂ) / (((x : ℂ) + (y : ℂ) * Complex.I) + (k : ℂ)) ^ 2) 0 :=
        ContinuousAt.div continuousAt_const (ContinuousAt.pow (by fun_prop) 2)
          (pow_ne_zero 2 (by simpa))
      simpa using hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    · filter_upwards with y k
      have hne : x + (k : ℝ) ≠ 0 := fun h ↦ hx (-k) (by push_cast; linarith)
      have hle : |x + (k : ℝ)| ≤ ‖((x : ℂ) + (y : ℂ) * Complex.I) + (k : ℂ)‖ := by
        simpa using Complex.abs_re_le_norm (((x : ℂ) + (y : ℂ) * Complex.I) + (k : ℂ))
      rw [norm_div, norm_one, norm_pow]
      exact one_div_le_one_div_of_le (sq_pos_of_ne_zero hne)
        (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hle 2)
  have hrhs : Tendsto
      (fun y : ℝ ↦ (Real.pi : ℂ) ^ 2 /
        Complex.sin ((Real.pi : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I)) ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 (((Real.pi ^ 2 / Real.sin (Real.pi * x) ^ 2 : ℝ) : ℂ))) := by
    have hsin0 : Real.sin (Real.pi * x) ≠ 0 := by
      rw [Real.sin_ne_zero_iff]
      intro k h; exact hx k (mul_left_cancel₀ Real.pi_ne_zero (by linarith))
    have hcont : ContinuousAt (fun y : ℝ ↦ (Real.pi : ℂ) ^ 2 /
        Complex.sin ((Real.pi : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I)) ^ 2) 0 := by
      refine ContinuousAt.div continuousAt_const (ContinuousAt.pow (by fun_prop) 2) ?_
      simp only [Complex.ofReal_zero, zero_mul, add_zero, ← Complex.ofReal_mul,
        ← Complex.ofReal_sin]
      exact pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hsin0)
    convert hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)) using 2
    simp only [Complex.ofReal_zero, zero_mul, add_zero, Complex.ofReal_div, Complex.ofReal_pow,
      ← Complex.ofReal_mul, Complex.ofReal_sin]
  have heq : (fun y : ℝ ↦ ∑' k : ℤ, (1 : ℂ) / (((x : ℂ) + (y : ℂ) * Complex.I) + k) ^ 2) =ᶠ[𝓝[>] 0]
      fun y : ℝ ↦ (Real.pi : ℂ) ^ 2 /
        Complex.sin ((Real.pi : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I)) ^ 2 := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact complex_tsum_one_div_add_sq_uhp (by change 0 < _; simpa using hy)
  exact tendsto_nhds_unique hdom (hrhs.congr' heq.symm)

/-- Value of Euler's cosecant-squared partial-fraction series for $x \in \mathbb{R} \setminus
\mathbb{Z}$: $\sum_{k \in \mathbb{Z}} (x + k)^{-2} = \pi^2 / \sin^2(\pi x)$. -/
theorem tsum_int_one_div_add_sq {x : ℝ} (hx : ∀ k : ℤ, x ≠ k) :
    ∑' k : ℤ, 1 / (x + (k : ℝ)) ^ 2 = Real.pi ^ 2 / Real.sin (Real.pi * x) ^ 2 :=
  (hasSum_int_one_div_add_sq hx).tsum_eq

end CosecantSeries

/-! ### Cosecant-squared lattice sums -/

section CosecantLatticeSum

private lemma sin_sq_pi_mul_congr {a b : ℤ} {q : ℕ} (h : a ≡ b [ZMOD (q : ℤ)]) :
    Real.sin (Real.pi * (a : ℝ) / (q : ℝ)) ^ 2 = Real.sin (Real.pi * (b : ℝ) / (q : ℝ)) ^ 2 := by
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq
  obtain ⟨m, hm⟩ := h.symm.dvd
  have hR : (a : ℝ) = (b : ℝ) + (q : ℝ) * (m : ℝ) := by exact_mod_cast (by linarith : a = b + q * m)
  rw [show Real.pi * (a : ℝ) / (q : ℝ) = Real.pi * (b : ℝ) / (q : ℝ) + (m : ℝ) * Real.pi by
        rw [hR]; field_simp [hqR],
    Real.sin_add_int_mul_pi, mul_pow]
  rcases Int.even_or_odd m with hm' | hm' <;> simp [hm'.neg_one_zpow]

/-- The cosecant-squared lattice sum
$\sum_{r=1}^{q-1} \sin^{-2}(\pi r / q) \sin^{-2}(\pi r p / q)$ for $p \in \mathbb{Z}$ and
$q \in \mathbb{N}$. -/
noncomputable def cosecantSqLatticeSum (p : ℤ) (q : ℕ) : ℝ :=
  ∑ r ∈ Finset.Ico 1 q,
    1 / (Real.sin (Real.pi * (r : ℝ) / (q : ℝ)) ^ 2 *
      Real.sin (Real.pi * (r : ℝ) * (p : ℝ) / (q : ℝ)) ^ 2)

/-- Definitional unfolding of `cosecantSqLatticeSum`. -/
theorem cosecantSqLatticeSum_def (p : ℤ) (q : ℕ) :
    cosecantSqLatticeSum p q =
      ∑ r ∈ Finset.Ico 1 q,
        1 / (Real.sin (Real.pi * (r : ℝ) / (q : ℝ)) ^ 2 *
          Real.sin (Real.pi * (r : ℝ) * (p : ℝ) / (q : ℝ)) ^ 2) := rfl

@[simp, grind =] theorem cosecantSqLatticeSum_zero (p : ℤ) : cosecantSqLatticeSum p 0 = 0 := by
  simp [cosecantSqLatticeSum]

@[simp, grind =] theorem cosecantSqLatticeSum_one (p : ℤ) : cosecantSqLatticeSum p 1 = 0 := by
  simp [cosecantSqLatticeSum]

/-- Nonnegativity of `cosecantSqLatticeSum`. -/
theorem cosecantSqLatticeSum_nonneg (p : ℤ) (q : ℕ) : 0 ≤ cosecantSqLatticeSum p q :=
  Finset.sum_nonneg fun _ _ ↦ by positivity

/-- Evenness of `cosecantSqLatticeSum` in the numerator: $L(-p, q) = L(p, q)$. -/
@[simp, grind =] theorem cosecantSqLatticeSum_neg_left (p : ℤ) (q : ℕ) :
    cosecantSqLatticeSum (-p) q = cosecantSqLatticeSum p q := by
  rw [cosecantSqLatticeSum_def, cosecantSqLatticeSum_def]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [show Real.pi * (r : ℝ) * ((-p : ℤ) : ℝ) / (q : ℝ) =
      -(Real.pi * (r : ℝ) * (p : ℝ) / (q : ℝ)) by push_cast; ring, Real.sin_neg, neg_sq]

/-- Periodicity of `cosecantSqLatticeSum` under adding a multiple of $q$ to $p$. -/
@[simp, grind =] theorem cosecantSqLatticeSum_add_mul (p m : ℤ) (q : ℕ) :
    cosecantSqLatticeSum (p + m * (q : ℤ)) q = cosecantSqLatticeSum p q := by
  rw [cosecantSqLatticeSum_def, cosecantSqLatticeSum_def]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hcongr : (r : ℤ) * (p + m * (q : ℤ)) ≡ (r : ℤ) * p [ZMOD (q : ℤ)] :=
    Int.modEq_iff_dvd.mpr ⟨-(r : ℤ) * m, by ring⟩
  have hsin := sin_sq_pi_mul_congr hcongr
  simp only [Int.cast_mul, Int.cast_natCast, Int.cast_add, mul_assoc] at hsin ⊢
  rw [hsin]

/-- Congruence invariance of `cosecantSqLatticeSum` modulo $q$. -/
theorem cosecantSqLatticeSum_congr {p₁ p₂ : ℤ} {q : ℕ} (h : p₁ ≡ p₂ [ZMOD (q : ℤ)]) :
    cosecantSqLatticeSum p₁ q = cosecantSqLatticeSum p₂ q := by
  obtain ⟨m, hm⟩ := h.symm.dvd
  rw [show p₁ = p₂ + m * (q : ℤ) by linarith, cosecantSqLatticeSum_add_mul]

/-- Modular-inverse symmetry of `cosecantSqLatticeSum`: if $p d \equiv 1 \pmod{q}$, then
`cosecantSqLatticeSum p q = cosecantSqLatticeSum d q`. -/
theorem cosecantSqLatticeSum_eq_of_mul_modEq_one {p d : ℤ} {q : ℕ}
    (h : p * d ≡ 1 [ZMOD (q : ℤ)]) :
    cosecantSqLatticeSum p q = cosecantSqLatticeSum d q := by
  rcases eq_or_ne q 0 with rfl | hq0
  · simp
  have : NeZero q := ⟨hq0⟩
  have hpd : (p : ZMod q) * (d : ZMod q) = 1 := by
    rw [show (p : ZMod q) * (d : ZMod q) = ((p * d : ℤ) : ZMod q) by push_cast; rfl,
      show (1 : ZMod q) = ((1 : ℤ) : ZMod q) by simp]
    exact (ZMod.intCast_eq_intCast_iff _ _ _).mpr h
  have hdp : (d : ZMod q) * (p : ZMod q) = 1 := mul_comm (p : ZMod q) _ ▸ hpd
  rw [cosecantSqLatticeSum_def, cosecantSqLatticeSum_def]
  refine Finset.sum_bij (fun r _ ↦ ((p : ZMod q) * (r : ZMod q)).val) ?_ ?_ ?_ ?_
  · intro r hr; rw [Finset.mem_Ico] at hr ⊢
    refine ⟨Nat.pos_of_ne_zero fun h0 ↦ ?_, ZMod.val_lt _⟩
    have hr0 : (r : ZMod q) = 0 := by
      rw [← one_mul (r : ZMod q), ← hdp, mul_assoc, (ZMod.val_eq_zero _).mp h0, mul_zero]
    have hval := ZMod.val_natCast_of_lt hr.2; rw [hr0, ZMod.val_zero] at hval; omega
  · intro r₁ hr₁ r₂ hr₂ heq; rw [Finset.mem_Ico] at hr₁ hr₂
    have hz := ZMod.val_injective q heq
    have hreq : (r₁ : ZMod q) = (r₂ : ZMod q) := by
      rw [← one_mul (r₁ : ZMod q), ← hdp, mul_assoc, hz, ← mul_assoc, hdp, one_mul]
    rw [← ZMod.val_natCast_of_lt hr₁.2, ← ZMod.val_natCast_of_lt hr₂.2, hreq]
  · intro s hs; rw [Finset.mem_Ico] at hs
    refine ⟨((d : ZMod q) * (s : ZMod q)).val, Finset.mem_Ico.mpr ⟨Nat.pos_of_ne_zero fun h0 ↦ ?_,
      ZMod.val_lt _⟩, ?_⟩
    · have hs0 : (s : ZMod q) = 0 := by
        rw [← one_mul (s : ZMod q), ← hpd, mul_assoc, (ZMod.val_eq_zero _).mp h0, mul_zero]
      have hval := ZMod.val_natCast_of_lt hs.2; rw [hs0, ZMod.val_zero] at hval; omega
    · rw [ZMod.natCast_zmod_val, ← mul_assoc, hpd, one_mul]; exact ZMod.val_natCast_of_lt hs.2
  · intro r _
    set s : ℕ := ((p : ZMod q) * (r : ZMod q)).val
    have hs1 : (s : ℤ) ≡ (r : ℤ) * p [ZMOD (q : ℤ)] := by
      rw [← ZMod.intCast_eq_intCast_iff, Int.cast_natCast, ZMod.natCast_zmod_val,
        Int.cast_mul, Int.cast_natCast, mul_comm]
    have hs2 : (s : ℤ) * d ≡ (r : ℤ) [ZMOD (q : ℤ)] :=
      (show (s : ℤ) * d ≡ (r : ℤ) * (p * d) [ZMOD (q : ℤ)] by
        simpa [mul_assoc] using hs1.mul_right d).trans (by simpa using h.mul_left (r : ℤ))
    have hsin1 := sin_sq_pi_mul_congr hs1
    have hsin2 := sin_sq_pi_mul_congr hs2
    simp only [Int.cast_mul, Int.cast_natCast, mul_assoc] at hsin1 hsin2 ⊢
    rw [hsin1, hsin2, mul_comm (Real.sin (Real.pi * (r : ℝ) / (q : ℝ)) ^ 2)]

/-- Nontrivial explicit evaluation: `cosecantSqLatticeSum 1 2 = 1`. -/
theorem cosecantSqLatticeSum_one_two : cosecantSqLatticeSum 1 2 = 1 := by
  rw [cosecantSqLatticeSum_def, show Finset.Ico 1 2 = {1} by decide, Finset.sum_singleton]
  simp [Real.sin_pi_div_two]

end CosecantLatticeSum

/-! ### Double congruence-lattice reciprocal-square identity -/

section CongruenceLattice

/-- The set of integer pairs $(k_1, k_2)$ with nonzero entries neither divisible by $q$
satisfying $q \mid k_1 + k_2 p$. -/
def nonMultCongruenceLattice (p : ℤ) (q : ℕ) : Set (ℤ × ℤ) :=
  {k | k.1 ≠ 0 ∧ k.2 ≠ 0 ∧ ¬ ((q : ℤ) ∣ k.1) ∧ ¬ ((q : ℤ) ∣ k.2) ∧
    (q : ℤ) ∣ (k.1 + k.2 * p)}

/-- Definitional unfolding of `nonMultCongruenceLattice`. -/
theorem nonMultCongruenceLattice_def (p : ℤ) (q : ℕ) :
    nonMultCongruenceLattice p q =
      {k | k.1 ≠ 0 ∧ k.2 ≠ 0 ∧ ¬ ((q : ℤ) ∣ k.1) ∧ ¬ ((q : ℤ) ∣ k.2) ∧
        (q : ℤ) ∣ (k.1 + k.2 * p)} := rfl

@[simp, grind =] theorem mem_nonMultCongruenceLattice {p : ℤ} {q : ℕ} {k : ℤ × ℤ} :
    k ∈ nonMultCongruenceLattice p q ↔
      k.1 ≠ 0 ∧ k.2 ≠ 0 ∧ ¬ ((q : ℤ) ∣ k.1) ∧ ¬ ((q : ℤ) ∣ k.2) ∧
        (q : ℤ) ∣ (k.1 + k.2 * p) := Iff.rfl

/-- Non-vacuity witness for `nonMultCongruenceLattice`. -/
theorem one_one_mem_nonMultCongruenceLattice_one_two :
    ((1 : ℤ), (1 : ℤ)) ∈ nonMultCongruenceLattice 1 2 := by
  simp only [mem_nonMultCongruenceLattice]; decide

/-- Non-tautology witness for `nonMultCongruenceLattice`. -/
theorem zero_zero_notMem_nonMultCongruenceLattice_one_two :
    ((0 : ℤ), (0 : ℤ)) ∉ nonMultCongruenceLattice 1 2 := by
  simp only [mem_nonMultCongruenceLattice]; decide

private lemma not_dvd_mul_of_mem_Ico {p : ℤ} {q r : ℕ} (hcop : IsCoprime p (q : ℤ))
    (hr : r ∈ Finset.Ico 1 q) : ¬ ((q : ℤ) ∣ (r : ℤ) * p) := by
  rw [Finset.mem_Ico] at hr
  intro hdvd
  have hle := Nat.le_of_dvd hr.1
    (Int.ofNat_dvd.mp (hcop.symm.dvd_of_dvd_mul_right (by simpa [mul_comm] using hdvd)))
  omega

private def nonMultCongruenceLatticeEquiv {p : ℤ} {q : ℕ} (hq : 0 < q)
    (hcop : IsCoprime p (q : ℤ)) :
    ({r : ℕ // r ∈ Finset.Ico 1 q} × ℤ × ℤ) ≃ nonMultCongruenceLattice p q where
  toFun := fun ⟨⟨r, hr⟩, m₁, m₂⟩ ↦
    ⟨(-(r : ℤ) * p + m₁ * (q : ℤ), (r : ℤ) + m₂ * (q : ℤ)), by
      have hr' := Finset.mem_Ico.mp hr
      have hndvd_r : ¬ ((q : ℤ) ∣ (r : ℤ)) := fun h ↦ by
        have := Nat.le_of_dvd hr'.1 (Int.ofNat_dvd.mp h); omega
      have hndvd1 : ¬ ((q : ℤ) ∣ (-(r : ℤ) * p + m₁ * (q : ℤ))) := fun h ↦ by
        have h1 : (q : ℤ) ∣ -(r : ℤ) * p := (dvd_add_left (dvd_mul_left (q : ℤ) m₁)).mp h
        rw [neg_mul] at h1; exact not_dvd_mul_of_mem_Ico hcop hr (dvd_neg.mp h1)
      have hndvd2 : ¬ ((q : ℤ) ∣ ((r : ℤ) + m₂ * (q : ℤ))) := fun h ↦
        hndvd_r ((dvd_add_left (dvd_mul_left (q : ℤ) m₂)).mp h)
      refine ⟨fun h0 ↦ hndvd1 (by dsimp at h0; rw [h0]; exact dvd_zero _),
        fun h0 ↦ hndvd2 (by dsimp at h0; rw [h0]; exact dvd_zero _),
        hndvd1, hndvd2, ⟨m₁ + m₂ * p, by ring⟩⟩⟩
  invFun := fun ⟨⟨k₁, k₂⟩, hk⟩ ↦
    ⟨⟨(k₂ % (q : ℤ)).toNat, by
        rw [Finset.mem_Ico]
        have hqZ : (0 : ℤ) < (q : ℤ) := Nat.cast_pos.mpr hq
        have hnn := Int.emod_nonneg k₂ hqZ.ne'; have hlt := Int.emod_lt_of_pos k₂ hqZ
        have hne : k₂ % (q : ℤ) ≠ 0 := fun h0 ↦ hk.2.2.2.1 (Int.dvd_of_emod_eq_zero h0)
        omega⟩,
      (k₁ + (k₂ % (q : ℤ)) * p) / (q : ℤ), k₂ / (q : ℤ)⟩
  left_inv := fun ⟨⟨r, hr⟩, m₁, m₂⟩ ↦ by
    have hr' := Finset.mem_Ico.mp hr
    have hqZ : (0 : ℤ) < (q : ℤ) := Nat.cast_pos.mpr hq
    have hmod : ((r : ℤ) + m₂ * (q : ℤ)) % (q : ℤ) = (r : ℤ) := by
      rw [Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by exact_mod_cast hr'.2)]
    ext
    · dsimp only; rw [hmod, Int.toNat_natCast]
    · dsimp only
      rw [hmod, show (-(r : ℤ) * p + m₁ * (q : ℤ)) + (r : ℤ) * p = m₁ * (q : ℤ) by ring,
        Int.mul_ediv_cancel _ hqZ.ne']
    · dsimp only
      rw [Int.add_mul_ediv_right _ _ hqZ.ne',
        Int.ediv_eq_zero_of_lt (by omega) (by exact_mod_cast hr'.2), zero_add]
  right_inv := fun ⟨⟨k₁, k₂⟩, hk⟩ ↦ by
    have hqZ : (0 : ℤ) < (q : ℤ) := Nat.cast_pos.mpr hq
    have htoNat : ((k₂ % (q : ℤ)).toNat : ℤ) = k₂ % (q : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg k₂ hqZ.ne')
    have hk2 : k₂ % (q : ℤ) + (k₂ / (q : ℤ)) * (q : ℤ) = k₂ := by
      linarith [Int.mul_ediv_add_emod k₂ (q : ℤ)]
    have hdvd : (q : ℤ) ∣ (k₁ + (k₂ % (q : ℤ)) * p) := by
      obtain ⟨t, ht⟩ := hk.2.2.2.2; dsimp at ht
      exact ⟨t - (k₂ / (q : ℤ)) * p, by linear_combination ht + p * hk2⟩
    apply Subtype.ext; apply Prod.ext
    · dsimp only; rw [htoNat, neg_mul, Int.ediv_mul_cancel hdvd]; ring
    · dsimp only; rw [htoNat]; exact hk2

private lemma hasSum_nonMultCongruenceLattice_inv_sq {p : ℤ} {q : ℕ} (hq : 0 < q)
    (hcop : IsCoprime p (q : ℤ)) :
    HasSum (fun k : nonMultCongruenceLattice p q ↦
        (1 : ℝ) / ((k.1.1 : ℝ) ^ 2 * (k.1.2 : ℝ) ^ 2))
      ((Real.pi ^ 4 / (q : ℝ) ^ 4) * cosecantSqLatticeSum p q) := by
  have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  rw [← (nonMultCongruenceLatticeEquiv hq hcop).hasSum_iff]
  change HasSum (fun x : {r : ℕ // r ∈ Finset.Ico 1 q} × ℤ × ℤ ↦
      (1 : ℝ) / (((nonMultCongruenceLatticeEquiv hq hcop x).1.1 : ℝ) ^ 2 *
        ((nonMultCongruenceLatticeEquiv hq hcop x).1.2 : ℝ) ^ 2)) _
  have hfun : (fun x : {r : ℕ // r ∈ Finset.Ico 1 q} × ℤ × ℤ ↦
        (1 : ℝ) / (((nonMultCongruenceLatticeEquiv hq hcop x).1.1 : ℝ) ^ 2 *
          ((nonMultCongruenceLatticeEquiv hq hcop x).1.2 : ℝ) ^ 2)) =
      fun x ↦ (1 / (q : ℝ) ^ 4) *
        ((1 / ((-(x.1.1 : ℝ) * (p : ℝ) / (q : ℝ) + (x.2.1 : ℝ)) ^ 2)) *
          (1 / (((x.1.1 : ℝ) / (q : ℝ) + (x.2.2 : ℝ)) ^ 2))) := by
    ext ⟨⟨r, _⟩, m₁, m₂⟩
    dsimp [nonMultCongruenceLatticeEquiv]; push_cast
    rw [show -(r : ℝ) * (p : ℝ) + (m₁ : ℝ) * (q : ℝ) =
          (q : ℝ) * (-(r : ℝ) * (p : ℝ) / (q : ℝ) + (m₁ : ℝ)) by field_simp [hqR],
      show (r : ℝ) + (m₂ : ℝ) * (q : ℝ) =
          (q : ℝ) * ((r : ℝ) / (q : ℝ) + (m₂ : ℝ)) by field_simp [hqR]]
    simp only [one_div, mul_pow, mul_inv]; ring
  rw [hfun]
  have hinner : ∀ r : {r : ℕ // r ∈ Finset.Ico 1 q},
      HasSum (fun m : ℤ × ℤ ↦
          (1 / (q : ℝ) ^ 4) *
            ((1 / ((-(r.1 : ℝ) * (p : ℝ) / (q : ℝ) + (m.1 : ℝ)) ^ 2)) *
              (1 / (((r.1 : ℝ) / (q : ℝ) + (m.2 : ℝ)) ^ 2))))
        ((Real.pi ^ 4 / (q : ℝ) ^ 4) *
          (1 / (Real.sin (Real.pi * (r.1 : ℝ) / (q : ℝ)) ^ 2 *
            Real.sin (Real.pi * (r.1 : ℝ) * (p : ℝ) / (q : ℝ)) ^ 2))) := fun r ↦ by
    have hr' := Finset.mem_Ico.mp r.2
    have h1 := hasSum_int_one_div_add_sq (x := -(r.1 : ℝ) * (p : ℝ) / (q : ℝ)) fun k hk ↦ by
      have hZ : -(r.1 : ℤ) * p = k * (q : ℤ) := by exact_mod_cast (div_eq_iff hqR).mp hk
      exact not_dvd_mul_of_mem_Ico hcop r.2 ⟨-k, by linarith⟩
    have h2 := hasSum_int_one_div_add_sq (x := (r.1 : ℝ) / (q : ℝ)) fun k hk ↦ by
      have hZ : (r.1 : ℤ) = k * (q : ℤ) := by exact_mod_cast (div_eq_iff hqR).mp hk
      have hdvdZ : (q : ℤ) ∣ (r.1 : ℤ) := ⟨k, by linarith⟩
      have := Nat.le_of_dvd hr'.1 (Int.ofNat_dvd.mp hdvdZ); omega
    have hsum1 : Summable fun m₁ : ℤ ↦ ‖1 / (-(r.1 : ℝ) * (p : ℝ) / (q : ℝ) + (m₁ : ℝ)) ^ 2‖ :=
      h1.summable.congr fun _ ↦ (Real.norm_of_nonneg (by positivity)).symm
    have hsum2 : Summable fun m₂ : ℤ ↦ ‖1 / ((r.1 : ℝ) / (q : ℝ) + (m₂ : ℝ)) ^ 2‖ :=
      h2.summable.congr fun _ ↦ (Real.norm_of_nonneg (by positivity)).symm
    have hprod : HasSum (fun m : ℤ × ℤ ↦
        (1 / (-(r.1 : ℝ) * (p : ℝ) / (q : ℝ) + (m.1 : ℝ)) ^ 2) *
          (1 / ((r.1 : ℝ) / (q : ℝ) + (m.2 : ℝ)) ^ 2))
        ((Real.pi ^ 2 / Real.sin (Real.pi * (-(r.1 : ℝ) * (p : ℝ) / (q : ℝ))) ^ 2) *
          (Real.pi ^ 2 / Real.sin (Real.pi * ((r.1 : ℝ) / (q : ℝ))) ^ 2)) := by
      rw [← h1.tsum_eq, ← h2.tsum_eq, tsum_mul_tsum_of_summable_norm hsum1 hsum2]
      exact (summable_mul_of_summable_norm hsum1 hsum2).hasSum
    convert hprod.mul_left (1 / (q : ℝ) ^ 4) using 1
    rw [show Real.pi * (-(r.1 : ℝ) * (p : ℝ) / (q : ℝ)) =
        -(Real.pi * (r.1 : ℝ) * (p : ℝ) / (q : ℝ)) by ring, Real.sin_neg, neg_sq,
      show Real.pi * ((r.1 : ℝ) / (q : ℝ)) = Real.pi * (r.1 : ℝ) / (q : ℝ) by ring]
    ring
  let F : (Σ _ : {r : ℕ // r ∈ Finset.Ico 1 q}, ℤ × ℤ) → ℝ := fun x ↦
    (1 / (q : ℝ) ^ 4) *
      ((1 / ((-(x.1.1 : ℝ) * (p : ℝ) / (q : ℝ) + (x.2.1 : ℝ)) ^ 2)) *
        (1 / (((x.1.1 : ℝ) / (q : ℝ) + (x.2.2 : ℝ)) ^ 2)))
  have hsig_sum : Summable F :=
    (summable_sigma_of_nonneg fun _ ↦ by dsimp [F]; positivity).mpr
      ⟨fun r ↦ (hinner r).summable, (hasSum_fintype _).summable⟩
  have hsig_eq : ∑' x, F x = ∑ r : {r : ℕ // r ∈ Finset.Ico 1 q},
      ((Real.pi ^ 4 / (q : ℝ) ^ 4) *
        (1 / (Real.sin (Real.pi * (r.1 : ℝ) / (q : ℝ)) ^ 2 *
          Real.sin (Real.pi * (r.1 : ℝ) * (p : ℝ) / (q : ℝ)) ^ 2))) :=
    (hsig_sum.hasSum.sigma hinner).unique (hasSum_fintype _)
  have hsig : HasSum F _ := hsig_eq ▸ hsig_sum.hasSum
  have hprod_all :
      HasSum (F ∘ (Equiv.sigmaEquivProd {r : ℕ // r ∈ Finset.Ico 1 q} (ℤ × ℤ)).symm) _ :=
    (Equiv.sigmaEquivProd {r : ℕ // r ∈ Finset.Ico 1 q} (ℤ × ℤ)).symm.hasSum_iff.mpr hsig
  convert hprod_all using 1
  · ext x; rfl
  · rw [cosecantSqLatticeSum_def, Finset.mul_sum]
    exact (Finset.sum_coe_sort (Finset.Ico 1 q) _).symm

/-- Summability of $(k_1^2 k_2^2)^{-1}$ over `nonMultCongruenceLattice p q` when $q > 0$ and
$\gcd(p, q) = 1$. -/
theorem summable_nonMultCongruenceLattice_inv_sq {p : ℤ} {q : ℕ} (hq : 0 < q)
    (hcop : IsCoprime p (q : ℤ)) :
    Summable fun k : nonMultCongruenceLattice p q ↦
      (1 : ℝ) / ((k.1.1 : ℝ) ^ 2 * (k.1.2 : ℝ) ^ 2) :=
  (hasSum_nonMultCongruenceLattice_inv_sq hq hcop).summable

/-- Double congruence-lattice reciprocal-square identity: for $q > 0$ and $\gcd(p, q) = 1$,
$\sum_{(k_1, k_2) \in \Lambda_{p, q}} (k_1^2 k_2^2)^{-1} =
(\pi^4 / q^4) \sum_{r=1}^{q-1} \sin^{-2}(\pi r / q) \sin^{-2}(\pi r p / q)$. -/
theorem tsum_nonMultCongruenceLattice_inv_sq {p : ℤ} {q : ℕ} (hq : 0 < q)
    (hcop : IsCoprime p (q : ℤ)) :
    ∑' k : nonMultCongruenceLattice p q, (1 : ℝ) / ((k.1.1 : ℝ) ^ 2 * (k.1.2 : ℝ) ^ 2) =
      (Real.pi ^ 4 / (q : ℝ) ^ 4) * cosecantSqLatticeSum p q :=
  (hasSum_nonMultCongruenceLattice_inv_sq hq hcop).tsum_eq

end CongruenceLattice

/-! ### Inhomogeneous Dedekind sum bridge -/

section DedekindBridge

/-- Bridge between the inhomogeneous fractional-part sum and `GaussSum.dedekindSum`:
for $q > 0$ and $\gcd(p, q) = 1$,
$\sum_{k=1}^{q-1} (1/2 - \{k/q\})(1/2 - \{k p / q\}) = s(p, q)$. -/
theorem sum_half_sub_fract_eq_dedekindSum {p : ℤ} {q : ℕ} (hq : 0 < q)
    (hcop : IsCoprime p (q : ℤ)) :
    ∑ k ∈ Finset.Ico 1 q,
        (1 / 2 - Int.fract ((k : ℝ) / (q : ℝ))) *
          (1 / 2 - Int.fract ((k : ℝ) * (p : ℝ) / (q : ℝ))) =
      (GaussSum.dedekindSum p (q : ℤ) : ℝ) := by
  have hqQ : (0 : ℚ) < (q : ℚ) := Nat.cast_pos.mpr hq
  rw [GaussSum.dedekindSum_def, Int.natAbs_natCast, Rat.cast_sum,
    show Finset.range q = insert 0 (Finset.Ico 1 q) by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega,
    Finset.sum_insert (by simp), Nat.cast_zero, zero_div,
    Rat.periodicBernoulli_one_of_fract_eq_zero Int.fract_zero, zero_mul, Rat.cast_zero, zero_add]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk' := Finset.mem_Ico.mp hk
  have hfr1_ne : Int.fract ((k : ℚ) / (q : ℚ)) ≠ 0 := by
    have hpos : (0 : ℚ) < (k : ℚ) / (q : ℚ) := div_pos (Nat.cast_pos.mpr hk'.1) hqQ
    rw [Int.fract_eq_self.mpr ⟨hpos.le, (div_lt_one hqQ).mpr (Nat.cast_lt.mpr hk'.2)⟩]
    exact hpos.ne'
  have hfr2_ne : Int.fract ((p : ℚ) * (k : ℚ) / (q : ℚ)) ≠ 0 := fun h0 ↦ by
    have hZ : (k : ℤ) * p = ⌊(p : ℚ) * (k : ℚ) / (q : ℚ)⌋ * (q : ℤ) := by
      exact_mod_cast (by linarith [(div_eq_iff hqQ.ne').mp (sub_eq_zero.mp h0)] :
        (k : ℚ) * (p : ℚ) = (⌊(p : ℚ) * (k : ℚ) / (q : ℚ)⌋ : ℚ) * (q : ℚ))
    exact not_dvd_mul_of_mem_Ico hcop hk ⟨⌊(p : ℚ) * (k : ℚ) / (q : ℚ)⌋, by linarith⟩
  rw [Rat.periodicBernoulli_one, ite_eq_right hfr1_ne,
    Rat.periodicBernoulli_one, ite_eq_right hfr2_ne]
  push_cast; rw [mul_comm (p : ℝ) (k : ℝ)]; ring

end DedekindBridge

/-! ### Continued-fraction partial quotients and Hickerson's telescoping identity -/

section Hickerson

/-- The $n$-th partial quotient $a_n$ of the regular continued fraction expansion of $\alpha \in
\mathbb{R}$, with $a_0 = \lfloor \alpha \rfloor$ and $a_{k+1}$ equal to the $k$-th partial
denominator of `GenContFract.of α` (defaulting to $0$ after termination). -/
noncomputable def cfPartialQuotient (α : ℝ) : ℕ → ℤ
  | 0 => ⌊α⌋
  | k + 1 => ⌊((GenContFract.of α).partDens.get? k).getD 0⌋

/-- Definitional unfolding of `cfPartialQuotient`. -/
theorem cfPartialQuotient_def (α : ℝ) (n : ℕ) :
    cfPartialQuotient α n =
      match n with
      | 0 => ⌊α⌋
      | k + 1 => ⌊((GenContFract.of α).partDens.get? k).getD 0⌋ := by
  cases n <;> rfl

@[simp, grind =] theorem cfPartialQuotient_zero (α : ℝ) : cfPartialQuotient α 0 = ⌊α⌋ := rfl

@[simp, grind =] theorem cfPartialQuotient_succ (α : ℝ) (k : ℕ) :
    cfPartialQuotient α (k + 1) = ⌊((GenContFract.of α).partDens.get? k).getD 0⌋ := rfl

private lemma of_s_get?_eq_some_cfPartialQuotient {α : ℝ} (hα : Irrational α) (k : ℕ) :
    (GenContFract.of α).s.get? k = some ⟨1, (cfPartialQuotient α (k + 1) : ℝ)⟩ := by
  obtain ⟨gp, hs⟩ := Option.ne_none_iff_exists'.mp (hα.not_of_terminatedAt k)
  obtain ⟨ha, z, hz⟩ := GenContFract.of_partNum_eq_one_and_exists_int_partDen_eq hs
  have hcf : cfPartialQuotient α (k + 1) = z := by
    rw [cfPartialQuotient_succ, GenContFract.partDen_eq_s_b hs, Option.getD_some, hz,
      Int.floor_intCast]
  rw [hcf, hs]; congr 1; cases gp; simp only at ha hz; simp [ha, hz]

/-- Every positive-index partial quotient of an irrational real number is at least $1$. -/
theorem one_le_cfPartialQuotient_succ {α : ℝ} (hα : Irrational α) (k : ℕ) :
    1 ≤ cfPartialQuotient α (k + 1) := by
  exact_mod_cast (GenContFract.of_one_le_get?_partDen
    (GenContFract.partDen_eq_s_b (of_s_get?_eq_some_cfPartialQuotient hα k)) :
      (1 : ℝ) ≤ (cfPartialQuotient α (k + 1) : ℝ))

/-- The zeroth convergent denominator is $1$. -/
@[simp, grind =] theorem den_convergent_zero (α : ℝ) : (α.convergent 0).den = 1 := by
  have h := Real.den_convergent α 0; rw [GenContFract.zeroth_den_eq_one] at h; exact_mod_cast h

/-- The zeroth convergent numerator is $a_0 = \lfloor \alpha \rfloor$. -/
@[simp, grind =] theorem num_convergent_zero (α : ℝ) :
    (α.convergent 0).num = cfPartialQuotient α 0 := by
  have h := Real.num_convergent α 0
  rw [GenContFract.num_eq_conts_a, GenContFract.nth_cont_eq_succ_nth_contAux,
    GenContFract.first_contAux_eq_h_one, GenContFract.of_h_eq_floor] at h
  dsimp only at h; exact_mod_cast h

/-- The first convergent denominator of an irrational number equals $a_1$. -/
theorem den_convergent_one {α : ℝ} (hα : Irrational α) :
    ((α.convergent 1).den : ℤ) = cfPartialQuotient α 1 := by
  have hs := of_s_get?_eq_some_cfPartialQuotient hα 0
  exact_mod_cast (show ((α.convergent 1).den : ℝ) = (cfPartialQuotient α 1 : ℝ) by
    rw [Real.den_convergent, GenContFract.den_eq_conts_b,
      GenContFract.nth_cont_eq_succ_nth_contAux, GenContFract.contsAux_recurrence hs rfl rfl,
      GenContFract.zeroth_contAux_eq_one_zero, GenContFract.first_contAux_eq_h_one]; simp)

/-- The first convergent numerator of an irrational number equals $a_1 a_0 + 1$. -/
theorem num_convergent_one {α : ℝ} (hα : Irrational α) :
    (α.convergent 1).num = cfPartialQuotient α 1 * cfPartialQuotient α 0 + 1 := by
  have hs := of_s_get?_eq_some_cfPartialQuotient hα 0
  exact_mod_cast (show ((α.convergent 1).num : ℝ) =
      ((cfPartialQuotient α 1 * cfPartialQuotient α 0 + 1 : ℤ) : ℝ) by
    rw [Real.num_convergent, GenContFract.num_eq_conts_a,
      GenContFract.nth_cont_eq_succ_nth_contAux, GenContFract.contsAux_recurrence hs rfl rfl,
      GenContFract.zeroth_contAux_eq_one_zero, GenContFract.first_contAux_eq_h_one,
      GenContFract.of_h_eq_floor, cfPartialQuotient_zero]; push_cast; ring)

/-- Continuant recurrence for convergent denominators: $q_{n+2} = a_{n+2} q_{n+1} + q_n$. -/
theorem den_convergent_add_two {α : ℝ} (hα : Irrational α) (n : ℕ) :
    ((α.convergent (n + 2)).den : ℤ) =
      cfPartialQuotient α (n + 2) * ((α.convergent (n + 1)).den : ℤ) +
        ((α.convergent n).den : ℤ) := by
  have hs := of_s_get?_eq_some_cfPartialQuotient hα (n + 1)
  exact_mod_cast (show ((α.convergent (n + 2)).den : ℝ) =
      ((cfPartialQuotient α (n + 2) * ((α.convergent (n + 1)).den : ℤ) +
        ((α.convergent n).den : ℤ) : ℤ) : ℝ) by
    rw [Real.den_convergent, GenContFract.den_eq_conts_b,
      GenContFract.nth_cont_eq_succ_nth_contAux, GenContFract.contsAux_recurrence hs rfl rfl]
    simp only [← GenContFract.nth_cont_eq_succ_nth_contAux, ← GenContFract.den_eq_conts_b,
      ← Real.den_convergent]; push_cast; ring)

/-- Continuant recurrence for convergent numerators: $p_{n+2} = a_{n+2} p_{n+1} + p_n$. -/
theorem num_convergent_add_two {α : ℝ} (hα : Irrational α) (n : ℕ) :
    (α.convergent (n + 2)).num =
      cfPartialQuotient α (n + 2) * (α.convergent (n + 1)).num + (α.convergent n).num := by
  have hs := of_s_get?_eq_some_cfPartialQuotient hα (n + 1)
  exact_mod_cast (show ((α.convergent (n + 2)).num : ℝ) =
      ((cfPartialQuotient α (n + 2) * (α.convergent (n + 1)).num +
        (α.convergent n).num : ℤ) : ℝ) by
    rw [Real.num_convergent, GenContFract.num_eq_conts_a,
      GenContFract.nth_cont_eq_succ_nth_contAux, GenContFract.contsAux_recurrence hs rfl rfl]
    simp only [← GenContFract.nth_cont_eq_succ_nth_contAux, ← GenContFract.num_eq_conts_a,
      ← Real.num_convergent]; push_cast; ring)

private lemma convergent_det_int {α : ℝ} (hα : Irrational α) (n : ℕ) :
    (α.convergent (n + 1)).num * ((α.convergent n).den : ℤ) -
      (α.convergent n).num * ((α.convergent (n + 1)).den : ℤ) = (-1 : ℤ) ^ n := by
  have hdet : (GenContFract.of α).nums n * (GenContFract.of α).dens (n + 1) -
      (GenContFract.of α).dens n * (GenContFract.of α).nums (n + 1) = (-1 : ℝ) ^ (n + 1) :=
    (SimpContFract.of α).determinant (hα.not_of_terminatedAt n)
  rw [← Real.num_convergent, ← Real.den_convergent, ← Real.den_convergent,
    ← Real.num_convergent, pow_succ] at hdet
  exact_mod_cast (show (((α.convergent (n + 1)).num * ((α.convergent n).den : ℤ) -
      (α.convergent n).num * ((α.convergent (n + 1)).den : ℤ) : ℤ) : ℝ) =
      (((-1 : ℤ) ^ n : ℤ) : ℝ) by push_cast; linarith)

private lemma coprime_den_convergent_succ {α : ℝ} (hα : Irrational α) (n : ℕ) :
    Nat.Coprime (α.convergent n).den (α.convergent (n + 1)).den := by
  set u : ℤ := (-1 : ℤ) ^ n
  have hu : u * u = 1 := by rw [← mul_pow]; simp
  have hdet : (α.convergent (n + 1)).num * ((α.convergent n).den : ℤ) -
      (α.convergent n).num * ((α.convergent (n + 1)).den : ℤ) = u := convergent_det_int hα n
  have hcopZ : IsCoprime ((α.convergent n).den : ℤ) ((α.convergent (n + 1)).den : ℤ) :=
    ⟨u * (α.convergent (n + 1)).num, -u * (α.convergent n).num, by linear_combination u * hdet + hu⟩
  exact Int.isCoprime_iff_gcd_eq_one.mp hcopZ

private lemma dedekindSum_convergent_eq_sign_mul {α : ℝ} (hα : Irrational α) (n : ℕ) :
    (GaussSum.dedekindSum (α.convergent (n + 1)).num ((α.convergent (n + 1)).den : ℤ) : ℝ) =
      (-1 : ℝ) ^ n *
        (GaussSum.dedekindSum ((α.convergent n).den : ℤ) ((α.convergent (n + 1)).den : ℤ) : ℝ) := by
  set u : ℤ := (-1 : ℤ) ^ n
  have hu : u * u = 1 := by rw [← mul_pow]; simp
  have hdet : (α.convergent (n + 1)).num * ((α.convergent n).den : ℤ) -
      (α.convergent n).num * ((α.convergent (n + 1)).den : ℤ) = u := convergent_det_int hα n
  have heq := GaussSum.dedekindSum_eq_of_mul_modEq_one (Int.modEq_iff_dvd.mpr
    ⟨-u * (α.convergent n).num, by linear_combination -(u * hdet + hu)⟩ :
      (α.convergent (n + 1)).num * (u * ((α.convergent n).den : ℤ)) ≡
        1 [ZMOD ((α.convergent (n + 1)).den : ℤ)])
  dsimp only [u] at heq
  rcases Nat.even_or_odd n with hev | hodd
  · rw [hev.neg_one_pow, one_mul] at heq; rw [heq, hev.neg_one_pow, one_mul]
  · rw [hodd.neg_one_pow, neg_one_mul, GaussSum.dedekindSum_neg_left] at heq
    rw [heq, hodd.neg_one_pow, neg_one_mul, Rat.cast_neg]

private lemma dedekindSum_den_step {α : ℝ} (hα : Irrational α) (n : ℕ) :
    12 * (GaussSum.dedekindSum ((α.convergent (n + 1)).den : ℤ)
        ((α.convergent (n + 2)).den : ℤ) : ℝ) +
      12 * (GaussSum.dedekindSum ((α.convergent n).den : ℤ)
        ((α.convergent (n + 1)).den : ℤ) : ℝ) =
    (cfPartialQuotient α (n + 2) : ℝ) - 3 +
      ((α.convergent (n + 1)).den : ℝ) / ((α.convergent (n + 2)).den : ℝ) +
      ((α.convergent n).den : ℝ) / ((α.convergent (n + 1)).den : ℝ) +
      1 / (((α.convergent (n + 1)).den : ℝ) * ((α.convergent (n + 2)).den : ℝ)) := by
  set q0 := (α.convergent n).den; set q1 := (α.convergent (n + 1)).den
  set q2 := (α.convergent (n + 2)).den
  have hq1R : (q1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (α.convergent (n + 1)).pos.ne'
  have hq2R : (q2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (α.convergent (n + 2)).pos.ne'
  have hrec := GaussSum.dedekindSum_reciprocity_nat q1 q2 (α.convergent (n + 1)).pos
    (α.convergent (n + 2)).pos (coprime_den_convergent_succ hα (n + 1))
  rw [show GaussSum.dedekindSum (q2 : ℤ) (q1 : ℤ) = GaussSum.dedekindSum (q0 : ℤ) (q1 : ℤ) by
    rw [show (q2 : ℤ) = (q0 : ℤ) + cfPartialQuotient α (n + 2) * (q1 : ℤ) by
      linarith [den_convergent_add_two hα n], GaussSum.dedekindSum_add_mul]] at hrec
  have hrecR := congrArg (Rat.cast : ℚ → ℝ) hrec; push_cast at hrecR
  have hq2R_eq : (q2 : ℝ) = (cfPartialQuotient α (n + 2) : ℝ) * (q1 : ℝ) + (q0 : ℝ) := by
    exact_mod_cast den_convergent_add_two hα n
  field_simp [hq1R, hq2R]
  linear_combination hrecR + (q2 : ℝ) * hq2R_eq

private lemma hickerson_exact {α : ℝ} (hα : Irrational α) (n : ℕ) :
    12 * (GaussSum.dedekindSum (α.convergent (n + 1)).num
        ((α.convergent (n + 1)).den : ℤ) : ℝ) =
      (∑ k ∈ Finset.Icc 1 (n + 1), (-1 : ℝ) ^ (k - 1) * (cfPartialQuotient α k : ℝ)) -
        3 * (∑ k ∈ Finset.Icc 1 (n + 1), (-1 : ℝ) ^ (k - 1)) +
        (-1 : ℝ) ^ n * (((α.convergent n).den : ℝ) / ((α.convergent (n + 1)).den : ℝ)) +
        ∑ k ∈ Finset.Icc 1 (n + 1),
          (-1 : ℝ) ^ (k - 1) / (((α.convergent (k - 1)).den : ℝ) * ((α.convergent k).den : ℝ)) := by
  induction n with
  | zero =>
    rw [dedekindSum_convergent_eq_sign_mul hα 0, den_convergent_zero, pow_zero, one_mul]
    have hq1R : ((α.convergent 1).den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (α.convergent 1).pos.ne'
    have hq1_eq : ((α.convergent 1).den : ℝ) = (cfPartialQuotient α 1 : ℝ) := by
      exact_mod_cast den_convergent_one hα
    have hs1 := congrArg (Rat.cast : ℚ → ℝ) (GaussSum.dedekindSum_one_left (α.convergent 1).pos)
    push_cast at hs1
    simp only [Nat.reduceAdd, Finset.Icc_self, Finset.sum_singleton, Nat.sub_self, pow_zero,
      one_mul, den_convergent_zero, Nat.cast_one]
    rw [hs1, ← hq1_eq]; field_simp [hq1R]; ring
  | succ n ih =>
    have hIcc : ∀ f : ℕ → ℝ,
        ∑ k ∈ Finset.Icc 1 (n + 2), f k = (∑ k ∈ Finset.Icc 1 (n + 1), f k) + f (n + 2) := by
      intro f
      rw [show Finset.Icc 1 (n + 2) = insert (n + 2) (Finset.Icc 1 (n + 1)) by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.sum_insert (by simp), add_comm]
    rw [hIcc, hIcc, hIcc]
    have hdiff :
        12 * (GaussSum.dedekindSum (α.convergent (n + 2)).num
            ((α.convergent (n + 2)).den : ℤ) : ℝ) -
          12 * (GaussSum.dedekindSum (α.convergent (n + 1)).num
            ((α.convergent (n + 1)).den : ℤ) : ℝ) =
        (-1 : ℝ) ^ (n + 1) *
          (12 * (GaussSum.dedekindSum ((α.convergent (n + 1)).den : ℤ)
              ((α.convergent (n + 2)).den : ℤ) : ℝ) +
            12 * (GaussSum.dedekindSum ((α.convergent n).den : ℤ)
              ((α.convergent (n + 1)).den : ℤ) : ℝ)) := by
      rw [dedekindSum_convergent_eq_sign_mul hα (n + 1), dedekindSum_convergent_eq_sign_mul hα n,
        pow_succ]; ring
    rw [dedekindSum_den_step hα n] at hdiff
    have hpow' : (-1 : ℝ) ^ (n + 1) = -((-1 : ℝ) ^ n) := by rw [pow_succ]; ring
    have hsub : n + 2 - 1 = n + 1 := rfl
    rw [hsub]
    linear_combination hdiff + ih +
      (((α.convergent n).den : ℝ) / ((α.convergent (n + 1)).den : ℝ)) * hpow'

private lemma alt_sum_bounds_of_antitone {u : ℕ → ℝ} (hnn : ∀ k, 0 ≤ u k)
    (hanti : ∀ k, u (k + 1) ≤ u k) (n : ℕ) :
    0 ≤ ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * u k ∧
      ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * u k ≤ u 0 := by
  induction n generalizing u with
  | zero => simp [hnn 0]
  | succ n ih =>
    rw [Finset.sum_range_succ', pow_zero, one_mul,
      show ∑ k ∈ Finset.range n, (-1 : ℝ) ^ (k + 1) * u (k + 1) =
          -(∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * u (k + 1)) by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [pow_succ]; ring]
    have ⟨hlo, hhi⟩ := ih (fun k ↦ hnn (k + 1)) (fun k ↦ hanti (k + 1))
    exact ⟨by linarith [hanti 0], by linarith⟩

/-- Hickerson's Dedekind-sum telescoping bound: for every irrational $\alpha \in \mathbb{R}$ and
$n \in \mathbb{N}$,
$\bigl|12\,s(p_n, q_n) - \sum_{k=1}^{n} (-1)^{k-1} a_k\bigr| \le 5$. -/
theorem abs_twelve_mul_dedekindSum_convergent_sub_altSum_le {α : ℝ} (hα : Irrational α) (n : ℕ) :
    |12 * (GaussSum.dedekindSum (α.convergent n).num ((α.convergent n).den : ℤ) : ℝ) -
        ∑ k ∈ Finset.Icc 1 n, (-1 : ℝ) ^ (k - 1) * (cfPartialQuotient α k : ℝ)| ≤ 5 := by
  cases n with
  | zero => simp
  | succ n =>
    rw [hickerson_exact hα n]
    have hshift : ∀ f : ℕ → ℝ,
        ∑ k ∈ Finset.Icc 1 (n + 1), f (k - 1) = ∑ j ∈ Finset.range (n + 1), f j := fun f ↦
      Finset.sum_bij (fun k _ ↦ k - 1)
        (fun k hk ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega))
        (fun k₁ hk₁ k₂ hk₂ heq ↦ by
          have := Finset.mem_Icc.mp hk₁; have := Finset.mem_Icc.mp hk₂; omega)
        (fun j hj ↦ ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩,
          by omega⟩) (fun _ _ ↦ rfl)
    set s1 := -(3 * ∑ k ∈ Finset.Icc 1 (n + 1), (-1 : ℝ) ^ (k - 1))
    set s2 := (-1 : ℝ) ^ n * (((α.convergent n).den : ℝ) / ((α.convergent (n + 1)).den : ℝ))
    set s3 := ∑ k ∈ Finset.Icc 1 (n + 1),
      (-1 : ℝ) ^ (k - 1) / (((α.convergent (k - 1)).den : ℝ) * ((α.convergent k).den : ℝ))
    have hb1 : |s1| ≤ 3 := by
      have hc := alt_sum_bounds_of_antitone (u := fun _ ↦ (1 : ℝ))
        (fun _ ↦ zero_le_one) (fun _ ↦ le_rfl) (n + 1)
      dsimp only [s1]
      rw [show ∑ k ∈ Finset.Icc 1 (n + 1), (-1 : ℝ) ^ (k - 1) =
          ∑ j ∈ Finset.range (n + 1), (-1 : ℝ) ^ j * (1 : ℝ) by
        simpa using hshift (fun j ↦ (-1 : ℝ) ^ j),
        abs_neg, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3), abs_of_nonneg hc.1]
      linarith [hc.2]
    have hb2 : |s2| ≤ 1 := by
      dsimp only [s2]
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (by positivity)]
      exact (div_le_one (by exact_mod_cast (α.convergent (n + 1)).pos)).mpr
        (by exact_mod_cast Real.monotone_den_convergent α n.le_succ)
    have hb3 : |s3| ≤ 1 := by
      let u : ℕ → ℝ := fun j ↦
        1 / (((α.convergent j).den : ℝ) * ((α.convergent (j + 1)).den : ℝ))
      have hs3_eq : s3 = ∑ j ∈ Finset.range (n + 1), (-1 : ℝ) ^ j * u j := by
        dsimp only [s3]
        have h1 : ∀ k ∈ Finset.Icc 1 (n + 1),
            (-1 : ℝ) ^ (k - 1) / (((α.convergent (k - 1)).den : ℝ) * ((α.convergent k).den : ℝ)) =
              (-1 : ℝ) ^ (k - 1) * u (k - 1) := fun k hk ↦ by
          dsimp only [u]; rw [Nat.sub_add_cancel (Finset.mem_Icc.mp hk).1]; ring
        rw [Finset.sum_congr rfl h1]
        exact hshift (fun j ↦ (-1 : ℝ) ^ j * u j)
      have hb := alt_sum_bounds_of_antitone (u := u) (fun j ↦ by dsimp [u]; positivity)
        (fun j ↦ one_div_le_one_div_of_le
          (mul_pos (Nat.cast_pos.mpr (α.convergent j).pos)
            (Nat.cast_pos.mpr (α.convergent (j + 1)).pos))
          (mul_le_mul (by exact_mod_cast Real.monotone_den_convergent α j.le_succ)
            (by exact_mod_cast Real.monotone_den_convergent α (j + 1).le_succ)
            (by positivity) (by positivity))) (n + 1)
      rw [hs3_eq, abs_of_nonneg hb.1]
      have hu0 : u 0 ≤ 1 := by
        change 1 / (((α.convergent 0).den : ℝ) * ((α.convergent 1).den : ℝ)) ≤ 1
        rw [den_convergent_zero, Nat.cast_one, one_mul]
        exact div_le_one_of_le₀ (by exact_mod_cast (α.convergent 1).pos) (by positivity)
      exact hb.2.trans hu0
    have hrearr :
        ((∑ k ∈ Finset.Icc 1 (n + 1), (-1 : ℝ) ^ (k - 1) * (cfPartialQuotient α k : ℝ)) -
          3 * (∑ k ∈ Finset.Icc 1 (n + 1), (-1 : ℝ) ^ (k - 1)) + s2 + s3) -
          (∑ k ∈ Finset.Icc 1 (n + 1), (-1 : ℝ) ^ (k - 1) * (cfPartialQuotient α k : ℝ)) =
        s1 + s2 + s3 := by dsimp [s1]; ring
    rw [hrearr]
    linarith [abs_add_le (s1 + s2) s3, abs_add_le s1 s2]

/-- Range-indexed form of Hickerson's Dedekind-sum telescoping bound: for every irrational
$\alpha \in \mathbb{R}$ and $n \in \mathbb{N}$,
$\bigl|12\,s(p_n, q_n) + \sum_{k=0}^{n} (-1)^k a_k\bigr| \le 5 + |a_0|$. -/
theorem abs_twelve_mul_dedekindSum_convergent_add_altSum_range_le {α : ℝ} (hα : Irrational α)
    (n : ℕ) :
    |12 * (GaussSum.dedekindSum (α.convergent n).num ((α.convergent n).den : ℤ) : ℝ) +
        ∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ k * (cfPartialQuotient α k : ℝ)| ≤
      5 + |(cfPartialQuotient α 0 : ℝ)| := by
  have hsplit : ∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ k * (cfPartialQuotient α k : ℝ) =
      (cfPartialQuotient α 0 : ℝ) -
        ∑ k ∈ Finset.Icc 1 n, (-1 : ℝ) ^ (k - 1) * (cfPartialQuotient α k : ℝ) := by
    rw [show Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega,
      Finset.sum_insert (by simp), pow_zero, one_mul, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    conv_lhs => enter [1]; rw [← Nat.sub_add_cancel hk1, pow_succ]
    ring
  rw [hsplit, show
    12 * (GaussSum.dedekindSum (α.convergent n).num ((α.convergent n).den : ℤ) : ℝ) +
      ((cfPartialQuotient α 0 : ℝ) -
        ∑ k ∈ Finset.Icc 1 n, (-1 : ℝ) ^ (k - 1) * (cfPartialQuotient α k : ℝ)) =
    (12 * (GaussSum.dedekindSum (α.convergent n).num ((α.convergent n).den : ℤ) : ℝ) -
        ∑ k ∈ Finset.Icc 1 n, (-1 : ℝ) ^ (k - 1) * (cfPartialQuotient α k : ℝ)) +
      (cfPartialQuotient α 0 : ℝ) by ring]
  linarith [abs_add_le
    (12 * (GaussSum.dedekindSum (α.convergent n).num ((α.convergent n).den : ℤ) : ℝ) -
      ∑ k ∈ Finset.Icc 1 n, (-1 : ℝ) ^ (k - 1) * (cfPartialQuotient α k : ℝ))
    (cfPartialQuotient α 0 : ℝ),
    abs_twelve_mul_dedekindSum_convergent_sub_altSum_le hα n]

end Hickerson

/-! ### Bounded partial quotients: denominator growth and cosecant-squared upper bound -/

section BoundedPartialQuotients

private lemma den_convergent_succ_le_of_bdd {α : ℝ} (hα : Irrational α) {K : ℤ}
    (hbdd : ∀ k : ℕ, 1 ≤ k → cfPartialQuotient α k ≤ K) (k : ℕ) :
    ((α.convergent (k + 1)).den : ℝ) ≤ ((K : ℝ) + 1) * ((α.convergent k).den : ℝ) := by
  cases k with
  | zero =>
    rw [den_convergent_zero, Nat.cast_one, mul_one]
    have h1 : ((α.convergent 1).den : ℝ) = (cfPartialQuotient α 1 : ℝ) := by
      exact_mod_cast den_convergent_one hα
    have hle : (cfPartialQuotient α 1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hbdd 1 le_rfl
    linarith
  | succ k =>
    have hrec : ((α.convergent (k + 2)).den : ℝ) =
        (cfPartialQuotient α (k + 2) : ℝ) * ((α.convergent (k + 1)).den : ℝ) +
          ((α.convergent k).den : ℝ) := by exact_mod_cast den_convergent_add_two hα k
    have ha : (cfPartialQuotient α (k + 2) : ℝ) ≤ (K : ℝ) := by
      exact_mod_cast hbdd (k + 2) (by omega)
    have hmono : ((α.convergent k).den : ℝ) ≤ ((α.convergent (k + 1)).den : ℝ) := by
      exact_mod_cast Real.monotone_den_convergent α k.le_succ
    nlinarith [show (0 : ℝ) ≤ ((α.convergent (k + 1)).den : ℝ) by positivity]

private lemma den_convergent_le_pow_of_bdd {α : ℝ} (hα : Irrational α) {K : ℤ} (hK : 1 ≤ K)
    (hbdd : ∀ k : ℕ, 1 ≤ k → cfPartialQuotient α k ≤ K) (n : ℕ) :
    ((α.convergent n).den : ℝ) ≤ ((K : ℝ) + 1) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hpos : (0 : ℝ) ≤ (K : ℝ) + 1 := by
      have : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
      linarith
    calc ((α.convergent (n + 1)).den : ℝ)
        ≤ ((K : ℝ) + 1) * ((α.convergent n).den : ℝ) :=
          den_convergent_succ_le_of_bdd hα hbdd n
      _ ≤ ((K : ℝ) + 1) * ((K : ℝ) + 1) ^ n := mul_le_mul_of_nonneg_left ih hpos
      _ = ((K : ℝ) + 1) ^ (n + 1) := by rw [pow_succ']

/-- Upper bound on $\log q_n$ for an irrational number with partial quotients bounded by $K \ge 1$:
$\log q_n \le n \log(K + 1)$ for every $n \in \mathbb{N}$. -/
theorem log_den_convergent_le_of_bdd {α : ℝ} (hα : Irrational α) {K : ℤ} (hK : 1 ≤ K)
    (hbdd : ∀ k : ℕ, 1 ≤ k → cfPartialQuotient α k ≤ K) (n : ℕ) :
    Real.log ((α.convergent n).den : ℝ) ≤ (n : ℝ) * Real.log ((K : ℝ) + 1) :=
  (Real.log_le_log (Nat.cast_pos.mpr (α.convergent n).pos)
    (den_convergent_le_pow_of_bdd hα hK hbdd n)).trans_eq (Real.log_pow _ _)

private lemma sqrt_two_pow_le_fib_succ : ∀ n : ℕ, 2 ≤ n →
    (Real.sqrt 2) ^ n ≤ (Nat.fib (n + 1) : ℝ)
  | 0, hn => by omega
  | 1, hn => by omega
  | 2, _ => by rw [show Nat.fib 3 = 2 by decide, Nat.cast_ofNat, Real.sq_sqrt (by norm_num)]
  | 3, _ => by
    rw [show Nat.fib 4 = 3 by decide, Nat.cast_ofNat]
    have hsq : ((Real.sqrt 2) ^ 3) ^ 2 ≤ (3 : ℝ) ^ 2 := by
      rw [show ((Real.sqrt 2) ^ 3) ^ 2 = ((Real.sqrt 2) ^ 2) ^ 3 by ring,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
    nlinarith [pow_nonneg (Real.sqrt_nonneg 2) 3]
  | n + 4, _ => by
    have ih1 := sqrt_two_pow_le_fib_succ (n + 2) (by omega)
    have ih2 := sqrt_two_pow_le_fib_succ (n + 3) (by omega)
    have hfib : (Nat.fib (n + 5) : ℝ) = (Nat.fib (n + 3) : ℝ) + (Nat.fib (n + 4) : ℝ) := by
      rw [Nat.fib_add_two]; push_cast; ring
    have hsqrt1 : (1 : ℝ) ≤ Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    rw [hfib, show n + 4 = (n + 2) + 2 by omega, pow_add, Real.sq_sqrt (by norm_num)]
    have hpow3 : (Real.sqrt 2) ^ (n + 3) = (Real.sqrt 2) ^ (n + 2) * Real.sqrt 2 := by rw [pow_succ]
    nlinarith [pow_nonneg (Real.sqrt_nonneg 2) (n + 2)]

/-- Linear lower bound on $\log q_n$ for every irrational number $\alpha$ and $n \ge 2$:
$n (\log 2 / 2) \le \log q_n$. -/
theorem le_log_den_convergent {α : ℝ} (hα : Irrational α) {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ) * (Real.log 2 / 2) ≤ Real.log ((α.convergent n).den : ℝ) := by
  have hfib : (Real.sqrt 2) ^ n ≤ ((α.convergent n).den : ℝ) :=
    (sqrt_two_pow_le_fib_succ n hn).trans (by exact_mod_cast Real.fib_succ_le_den_convergent hα n)
  calc (n : ℝ) * (Real.log 2 / 2)
      = (n : ℝ) * Real.log (Real.sqrt 2) := by rw [Real.log_sqrt (by norm_num)]
    _ = Real.log ((Real.sqrt 2) ^ n) := (Real.log_pow _ _).symm
    _ ≤ Real.log ((α.convergent n).den : ℝ) :=
        Real.log_le_log (pow_pos (Real.sqrt_pos.mpr (by norm_num)) n) hfib

private lemma two_mul_abs_sub_round_le_abs_sin_pi (x : ℝ) :
    2 * |x - (round x : ℝ)| ≤ |Real.sin (Real.pi * x)| := by
  set t : ℝ := x - (round x : ℝ)
  have ht : |t| ≤ 1 / 2 := abs_sub_round x
  have hsin_eq : |Real.sin (Real.pi * x)| = Real.sin (Real.pi * |t|) := by
    rw [show Real.pi * x = Real.pi * t + (round x : ℝ) * Real.pi by dsimp [t]; ring,
      Real.sin_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
    rcases le_or_gt 0 t with h0 | h0
    · rw [abs_of_nonneg h0, abs_of_nonneg]
      exact Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
        (by nlinarith [Real.pi_pos, abs_of_nonneg h0])
    · rw [abs_of_neg h0, mul_neg, Real.sin_neg]
      have hpos : 0 ≤ Real.sin (Real.pi * (-t)) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos])
          (by nlinarith [Real.pi_pos, abs_of_neg h0])
      rw [mul_neg, Real.sin_neg] at hpos; exact abs_of_nonpos (by linarith)
  rw [hsin_eq]
  have hm := Real.mul_le_sin (x := Real.pi * |t|) (by positivity) (by nlinarith [Real.pi_pos])
  have hcancel : 2 / Real.pi * (Real.pi * |t|) = 2 * |t| := by field_simp [Real.pi_ne_zero]
  linarith

private lemma one_div_le_abs_mul_div_sub {r q : ℕ} {p m : ℤ} (hq : 0 < q)
    (hne : (r : ℤ) * p - m * (q : ℤ) ≠ 0) :
    1 / (q : ℝ) ≤ |(r : ℝ) * (p : ℝ) / (q : ℝ) - (m : ℝ)| := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  rw [div_le_iff₀ hq_pos]
  calc (1 : ℝ) ≤ |(r : ℝ) * (p : ℝ) - (m : ℝ) * (q : ℝ)| := by exact_mod_cast Int.one_le_abs hne
    _ = |((r : ℝ) * (p : ℝ) / (q : ℝ) - (m : ℝ)) * (q : ℝ)| := by congr 1; field_simp [hq_pos.ne']
    _ = |(r : ℝ) * (p : ℝ) / (q : ℝ) - (m : ℝ)| * (q : ℝ) := by rw [abs_mul, abs_of_pos hq_pos]

private lemma badly_approximable_of_bdd {α : ℝ} (hα : Irrational α) {K : ℤ} (hK : 1 ≤ K)
    (hbdd : ∀ k : ℕ, 1 ≤ k → cfPartialQuotient α k ≤ K) {r : ℕ} (hr : 1 ≤ r) (m : ℤ) :
    1 / (4 * ((K : ℝ) + 2) * (r : ℝ)) ≤ |(r : ℝ) * α - (m : ℝ)| := by
  have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hex : ∃ j : ℕ, 2 * r < (α.convergent j).den :=
    ((Real.tendsto_den_convergent hα).eventually_gt_atTop (2 * r)).exists
  classical
  let j := Nat.find hex
  have hj_gt : 2 * r < (α.convergent j).den := Nat.find_spec hex
  have hj_pos : 0 < j := by
    by_contra hj0; rw [Nat.eq_zero_of_not_pos hj0, den_convergent_zero] at hj_gt; omega
  set k := j - 1
  have hqk_le : (α.convergent k).den ≤ 2 * r := not_lt.mp (Nat.find_min hex (by omega))
  have hqk1_gt : 2 * r < (α.convergent (k + 1)).den := by rwa [Nat.sub_add_cancel hj_pos]
  set pk := (α.convergent k).num
  set qk := (α.convergent k).den
  set qk1 := (α.convergent (k + 1)).den
  have hqk_pos : (0 : ℝ) < (qk : ℝ) := Nat.cast_pos.mpr (α.convergent k).pos
  have hqk1_pos : (0 : ℝ) < (qk1 : ℝ) := Nat.cast_pos.mpr (α.convergent (k + 1)).pos
  have hqk_leR : (qk : ℝ) ≤ 2 * (r : ℝ) := by exact_mod_cast hqk_le
  by_cases heq : m * (qk : ℤ) = (r : ℤ) * pk
  · have hm : (m : ℝ) = (r : ℝ) * ((pk : ℝ) / (qk : ℝ)) := by
      have hR : (m : ℝ) * (qk : ℝ) = (r : ℝ) * (pk : ℝ) := by exact_mod_cast heq
      field_simp [hqk_pos.ne']; linarith
    have hlow := Real.one_div_lt_abs_sub_convergent hα k; rw [Rat.cast_def] at hlow
    have hstep := den_convergent_succ_le_of_bdd hα hbdd k
    have hden_le : (qk : ℝ) * ((qk : ℝ) + (qk1 : ℝ)) ≤ ((K : ℝ) + 2) * (2 * (r : ℝ)) ^ 2 := by
      nlinarith [pow_le_pow_left₀ hqk_pos.le hqk_leR 2]
    rw [show (r : ℝ) * α - (m : ℝ) = (r : ℝ) * (α - (pk : ℝ) / (qk : ℝ)) by rw [hm]; ring,
      abs_mul, abs_of_pos hr_pos]
    calc 1 / (4 * ((K : ℝ) + 2) * (r : ℝ))
        = (r : ℝ) * (1 / (((K : ℝ) + 2) * (2 * (r : ℝ)) ^ 2)) := by field_simp [hr_pos.ne']; ring
      _ ≤ (r : ℝ) * (1 / ((qk : ℝ) * ((qk : ℝ) + (qk1 : ℝ)))) := by gcongr
      _ ≤ (r : ℝ) * |α - (pk : ℝ) / (qk : ℝ)| := by gcongr
  · have hrat := one_div_le_abs_mul_div_sub (α.convergent k).pos (sub_ne_zero.mpr (Ne.symm heq))
    have hup := Real.abs_sub_convergent_le α k; rw [Rat.cast_def] at hup
    have hqk1_gtR : 2 * (r : ℝ) < (qk1 : ℝ) := by exact_mod_cast hqk1_gt
    have herr : (r : ℝ) * |α - (pk : ℝ) / (qk : ℝ)| ≤ 1 / (2 * (qk : ℝ)) := calc
      (r : ℝ) * |α - (pk : ℝ) / (qk : ℝ)|
          ≤ (r : ℝ) * (1 / ((qk : ℝ) * (qk1 : ℝ))) := mul_le_mul_of_nonneg_left hup hr_pos.le
      _ ≤ ((qk1 : ℝ) / 2) * (1 / ((qk : ℝ) * (qk1 : ℝ))) := by gcongr; linarith
      _ = 1 / (2 * (qk : ℝ)) := by field_simp [hqk_pos.ne', hqk1_pos.ne']
    have htri : |(r : ℝ) * (pk : ℝ) / (qk : ℝ) - (m : ℝ)| ≤
        |(r : ℝ) * α - (m : ℝ)| + (r : ℝ) * |α - (pk : ℝ) / (qk : ℝ)| := by
      rw [show (r : ℝ) * (pk : ℝ) / (qk : ℝ) - (m : ℝ) =
          ((r : ℝ) * α - (m : ℝ)) + (-(r : ℝ) * (α - (pk : ℝ) / (qk : ℝ))) by ring]
      exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_neg, abs_of_pos hr_pos])
    have hhalf : 1 / (qk : ℝ) = 2 * (1 / (2 * (qk : ℝ))) := by field_simp [hqk_pos.ne']
    have hfinal : 1 / (4 * ((K : ℝ) + 2) * (r : ℝ)) ≤ 1 / (2 * (qk : ℝ)) :=
      one_div_le_one_div_of_le (by positivity) (by nlinarith)
    linarith

private lemma convergent_distInt_lower {α : ℝ} (hα : Irrational α) {K : ℤ} (hK : 1 ≤ K)
    (hbdd : ∀ k : ℕ, 1 ≤ k → cfPartialQuotient α k ≤ K) (n : ℕ) {r : ℕ}
    (hr1 : 1 ≤ r) (hr2 : r < (α.convergent n).den) (m : ℤ) :
    1 / (8 * ((K : ℝ) + 2) * (r : ℝ)) ≤
      |(r : ℝ) * ((α.convergent n).num : ℝ) / ((α.convergent n).den : ℝ) - (m : ℝ)| := by
  set M : ℝ := 8 * ((K : ℝ) + 2); set pn := (α.convergent n).num; set qn := (α.convergent n).den
  have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hM1 : (1 : ℝ) ≤ M := by dsimp [M]; linarith
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr1
  have hqn_pos : (0 : ℝ) < (qn : ℝ) := Nat.cast_pos.mpr (α.convergent n).pos
  by_cases hsmall : M * (r : ℝ) ^ 2 ≤ (qn : ℝ) ^ 2
  · have hbad := badly_approximable_of_bdd hα hK hbdd hr1 m
    have hup := Real.abs_sub_convergent_le α n; rw [Rat.cast_def] at hup
    have hmono : (qn : ℝ) ≤ ((α.convergent (n + 1)).den : ℝ) := by
      exact_mod_cast Real.monotone_den_convergent α n.le_succ
    have herr : (r : ℝ) * |α - (pn : ℝ) / (qn : ℝ)| ≤ 1 / (M * (r : ℝ)) := calc
      (r : ℝ) * |α - (pn : ℝ) / (qn : ℝ)|
          ≤ (r : ℝ) * (1 / ((qn : ℝ) * ((α.convergent (n + 1)).den : ℝ))) :=
            mul_le_mul_of_nonneg_left hup hr_pos.le
      _ ≤ (r : ℝ) * (1 / ((qn : ℝ) * (qn : ℝ))) := by gcongr
      _ = (r : ℝ) / (qn : ℝ) ^ 2 := by ring
      _ ≤ 1 / (M * (r : ℝ)) := by
          rw [div_le_div_iff₀ (sq_pos_of_pos hqn_pos) (by positivity)]; linarith
    have htri : |(r : ℝ) * α - (m : ℝ)| ≤
        |(r : ℝ) * (pn : ℝ) / (qn : ℝ) - (m : ℝ)| + (r : ℝ) * |α - (pn : ℝ) / (qn : ℝ)| := by
      rw [show (r : ℝ) * α - (m : ℝ) =
          ((r : ℝ) * (pn : ℝ) / (qn : ℝ) - (m : ℝ)) + (r : ℝ) * (α - (pn : ℝ) / (qn : ℝ)) by ring]
      exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_of_pos hr_pos])
    have h2 : 1 / (4 * ((K : ℝ) + 2) * (r : ℝ)) = 2 * (1 / (M * (r : ℝ))) := by
      dsimp [M]; field_simp [hr_pos.ne']; ring
    linarith
  · push Not at hsmall
    have hqn_lt : (qn : ℝ) < M * (r : ℝ) := by
      have hsq : (qn : ℝ) ^ 2 < (M * (r : ℝ)) ^ 2 := by
        nlinarith [sq_pos_of_pos hr_pos, show M ≤ M ^ 2 by nlinarith]
      nlinarith [mul_pos (by linarith : (0 : ℝ) < M) hr_pos]
    have hne : (r : ℤ) * pn - m * (qn : ℤ) ≠ 0 := fun h0 ↦ by
      have hdvdZ : (qn : ℤ) ∣ (r : ℤ) * pn := ⟨m, by linarith⟩
      have hdvdN : qn ∣ r * pn.natAbs := by
        simpa [Int.natAbs_mul] using Int.natAbs_dvd_natAbs.mpr hdvdZ
      have := Nat.le_of_dvd hr1 ((α.convergent n).reduced.symm.dvd_of_dvd_mul_right hdvdN); omega
    exact (one_div_le_one_div_of_le hqn_pos hqn_lt.le).trans
      (one_div_le_abs_mul_div_sub (α.convergent n).pos hne)

private lemma sum_inv_sq_le_of_separated {S : Finset ℕ} {y : ℕ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hlow : ∀ r ∈ S, δ ≤ y r)
    (hsep : ∀ r₁ ∈ S, ∀ r₂ ∈ S, r₁ ≠ r₂ → δ ≤ |y r₁ - y r₂|) :
    ∑ r ∈ S, 1 / (y r) ^ 2 ≤ (1 / δ ^ 2) * (Real.pi ^ 2 / 6) := by
  let φ : ℕ → ℕ := fun r ↦ ⌊y r / δ⌋.toNat
  have hfl1 : ∀ r ∈ S, (1 : ℤ) ≤ ⌊y r / δ⌋ := fun r hr ↦
    Int.le_floor.mpr (by exact_mod_cast (one_le_div hδ).mpr (hlow r hr))
  have hφ_cast : ∀ r ∈ S, (φ r : ℝ) = (⌊y r / δ⌋ : ℝ) := fun r hr ↦ by
    dsimp [φ]; exact_mod_cast Int.toNat_of_nonneg (le_trans zero_le_one (hfl1 r hr))
  have hinj : Set.InjOn φ S := fun r₁ hr₁ r₂ hr₂ heq ↦ by
    by_contra hne
    have hfl_eq : ⌊y r₁ / δ⌋ = ⌊y r₂ / δ⌋ := by
      have h1 := hfl1 r₁ hr₁; have h2 := hfl1 r₂ hr₂
      have := congrArg (Nat.cast : ℕ → ℤ) heq; dsimp [φ] at this
      rwa [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)] at this
    have habs : |y r₁ / δ - y r₂ / δ| < 1 := abs_sub_lt_iff.mpr
      ⟨by linarith [Int.lt_floor_add_one (y r₁ / δ), hfl_eq ▸ Int.floor_le (y r₂ / δ)],
       by linarith [hfl_eq ▸ Int.lt_floor_add_one (y r₂ / δ), Int.floor_le (y r₁ / δ)]⟩
    rw [← sub_div, abs_div, abs_of_pos hδ] at habs
    linarith [(div_lt_one hδ).mp habs, hsep r₁ hr₁ r₂ hr₂ hne]
  calc ∑ r ∈ S, 1 / (y r) ^ 2
      ≤ ∑ r ∈ S, 1 / ((φ r : ℝ) * δ) ^ 2 := Finset.sum_le_sum fun r hr ↦ by
        have hpos : (0 : ℝ) < (φ r : ℝ) * δ := by
          rw [hφ_cast r hr]
          exact mul_pos (by exact_mod_cast lt_of_lt_of_le zero_lt_one (hfl1 r hr)) hδ
        have hle : (φ r : ℝ) * δ ≤ y r := by
          rw [hφ_cast r hr]; exact (le_div_iff₀ hδ).mp (Int.floor_le (y r / δ))
        exact one_div_le_one_div_of_le (sq_pos_of_pos hpos) (pow_le_pow_left₀ hpos.le hle 2)
    _ = (1 / δ ^ 2) * ∑ r ∈ S, (1 : ℝ) / (φ r : ℝ) ^ 2 := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = (1 / δ ^ 2) * ∑ m ∈ S.image φ, (1 : ℝ) / (m : ℝ) ^ 2 := by
        rw [Finset.sum_image (by simpa [Set.InjOn] using hinj)]
    _ ≤ (1 / δ ^ 2) * (∑' m : ℕ, (1 : ℝ) / (m : ℝ) ^ 2) := by
        gcongr; exact hasSum_zeta_two.summable.sum_le_tsum (S.image φ) (fun _ _ ↦ by positivity)
    _ = (1 / δ ^ 2) * (Real.pi ^ 2 / 6) := by rw [hasSum_zeta_two.tsum_eq]

private lemma cosecantSqLatticeSum_le_two_mul_half (p : ℤ) (q : ℕ) :
    cosecantSqLatticeSum p q ≤
      2 * ∑ r ∈ Finset.Icc 1 (q / 2),
        1 / (Real.sin (Real.pi * (r : ℝ) / (q : ℝ)) ^ 2 *
          Real.sin (Real.pi * (r : ℝ) * (p : ℝ) / (q : ℝ)) ^ 2) := by
  set f : ℕ → ℝ := fun r ↦
    1 / (Real.sin (Real.pi * (r : ℝ) / (q : ℝ)) ^ 2 *
      Real.sin (Real.pi * (r : ℝ) * (p : ℝ) / (q : ℝ)) ^ 2)
  change ∑ r ∈ Finset.Ico 1 q, f r ≤ 2 * ∑ r ∈ Finset.Icc 1 (q / 2), f r
  rcases le_or_gt q 1 with hq1 | hq2
  · simp [Finset.Ico_eq_empty_of_le hq1, show q / 2 = 0 by omega]
  rw [show Finset.Ico 1 q = Finset.Icc 1 (q / 2) ∪ Finset.Ico (q / 2 + 1) q by
        ext r; simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_Icc]; omega,
    Finset.sum_union (Finset.disjoint_left.mpr fun r h1 h2 ↦ by
      rw [Finset.mem_Icc] at h1; rw [Finset.mem_Ico] at h2; omega), two_mul]
  have hle : ∑ r ∈ Finset.Ico (q / 2 + 1) q, f r ≤ ∑ r ∈ Finset.Icc 1 (q / 2), f r := by
    have hsymm : ∀ r ∈ Finset.Ico (q / 2 + 1) q, f r = f (q - r) := fun r hr ↦ by
      have hr' := Finset.mem_Ico.mp hr
      have hqr : ((q - r : ℕ) : ℤ) ≡ -(r : ℤ) [ZMOD (q : ℤ)] := Int.modEq_iff_dvd.mpr
        ⟨-1, by
          have : ((q - r : ℕ) : ℤ) = (q : ℤ) - (r : ℤ) := by exact_mod_cast Nat.cast_sub hr'.2.le
          linarith⟩
      have h1 := sin_sq_pi_mul_congr hqr
      have h2 := sin_sq_pi_mul_congr (hqr.mul_right p)
      dsimp [f]
      simp only [Int.cast_natCast, Int.cast_neg, Int.cast_mul, neg_mul, mul_neg, neg_div,
        Real.sin_neg, neg_sq] at h1 h2
      rw [show Real.pi * ((q - r : ℕ) : ℝ) * (p : ℝ) / (q : ℝ) =
            Real.pi * (((q - r : ℕ) : ℝ) * (p : ℝ)) / (q : ℝ) by ring,
        show Real.pi * (r : ℝ) * (p : ℝ) / (q : ℝ) =
            Real.pi * ((r : ℝ) * (p : ℝ)) / (q : ℝ) by ring, h1, h2]
    rw [Finset.sum_congr rfl hsymm, ← Finset.sum_image (f := f) (g := fun r ↦ q - r)
      (fun r₁ hr₁ r₂ hr₂ heq ↦ by
        rw [Finset.mem_coe, Finset.mem_Ico] at hr₁ hr₂; dsimp only at heq; omega)]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun s hs ↦ by
        rcases Finset.mem_image.mp hs with ⟨r, hr, rfl⟩
        rw [Finset.mem_Ico] at hr; rw [Finset.mem_Icc]; omega)
      (fun _ _ _ ↦ by dsimp [f]; positivity)
  linarith

private lemma cosecantSqLatticeSum_dyadic_block_le {α : ℝ} (hα : Irrational α) {K : ℤ}
    (hK : 1 ≤ K) (hbdd : ∀ k : ℕ, 1 ≤ k → cfPartialQuotient α k ≤ K) (n j : ℕ) :
    ∑ r ∈ Finset.Ico (2 ^ j) (min (2 ^ (j + 1)) ((α.convergent n).den / 2 + 1)),
        1 / (Real.sin (Real.pi * (r : ℝ) / ((α.convergent n).den : ℝ)) ^ 2 *
          Real.sin (Real.pi * (r : ℝ) * ((α.convergent n).num : ℝ) /
            ((α.convergent n).den : ℝ)) ^ 2) ≤
      ((Real.pi ^ 2 / 12) / (1 / (8 * ((K : ℝ) + 2))) ^ 2) * ((α.convergent n).den : ℝ) ^ 2 := by
  have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  set pn := (α.convergent n).num; set qn := (α.convergent n).den
  have hqn_pos : (0 : ℝ) < (qn : ℝ) := Nat.cast_pos.mpr (α.convergent n).pos
  set H : ℕ := qn / 2; set L : ℕ := 2 ^ j
  set S := Finset.Ico L (min (2 ^ (j + 1)) (H + 1))
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast Nat.pow_pos (a := 2) (by decide)
  set c : ℝ := 1 / (8 * ((K : ℝ) + 2)); have hc_pos : 0 < c := by dsimp [c]; positivity
  set δ : ℝ := c / (2 * (L : ℝ)); have hδ_pos : 0 < δ := by positivity
  set x : ℕ → ℝ := fun r ↦ Int.fract ((r : ℝ) * (pn : ℝ) / (qn : ℝ))
  have hmem_bds : ∀ r ∈ S, 1 ≤ r ∧ r ≤ H ∧ r < qn ∧ L ≤ r ∧ r < 2 * L := fun r hr ↦ by
    rw [Finset.mem_Ico] at hr
    have hrH : r ≤ H := Nat.lt_succ_iff.mp (lt_of_lt_of_le hr.2 (min_le_right _ _))
    have hr2L : r < 2 * L := by simpa [L, pow_succ'] using lt_of_lt_of_le hr.2 (min_le_left _ _)
    exact ⟨le_trans (Nat.one_le_pow j 2 (by decide)) hr.1, hrH, by omega, hr.1, hr2L⟩
  have hδ_of_dist : ∀ {d : ℕ} (m : ℤ), 1 ≤ d → d < qn → d < 2 * L →
      δ ≤ |(d : ℝ) * (pn : ℝ) / (qn : ℝ) - (m : ℝ)| := fun {d} m hd1 hdq hd2L ↦ calc
    δ = c / (2 * (L : ℝ)) := rfl
    _ ≤ c / (d : ℝ) := div_le_div_of_nonneg_left hc_pos.le (Nat.cast_pos.mpr hd1)
        (by exact_mod_cast hd2L.le)
    _ = 1 / (8 * ((K : ℝ) + 2) * (d : ℝ)) := by dsimp [c]; field_simp
    _ ≤ _ := convergent_distInt_lower hα hK hbdd n hd1 hdq m
  have hx_low : ∀ r ∈ S, δ ≤ x r := fun r hr ↦ by
    obtain ⟨hr1, _, hrq, _, hr2L⟩ := hmem_bds r hr
    have hnn := Int.fract_nonneg ((r : ℝ) * (pn : ℝ) / (qn : ℝ)); rw [Int.fract] at hnn
    have heq : x r = |(r : ℝ) * (pn : ℝ) / (qn : ℝ) - (⌊(r : ℝ) * (pn : ℝ) / (qn : ℝ)⌋ : ℝ)| := by
      dsimp [x]; rw [Int.fract, abs_of_nonneg hnn]
    rw [heq]; exact hδ_of_dist ⌊(r : ℝ) * (pn : ℝ) / (qn : ℝ)⌋ hr1 hrq hr2L
  have hx1_low : ∀ r ∈ S, δ ≤ 1 - x r := fun r hr ↦ by
    obtain ⟨hr1, _, hrq, _, hr2L⟩ := hmem_bds r hr
    have hlt := Int.fract_lt_one ((r : ℝ) * (pn : ℝ) / (qn : ℝ)); rw [Int.fract] at hlt
    have heq : 1 - x r =
        |(r : ℝ) * (pn : ℝ) / (qn : ℝ) - ((⌊(r : ℝ) * (pn : ℝ) / (qn : ℝ)⌋ + 1 : ℤ) : ℝ)| := by
      dsimp [x]; rw [Int.fract]; push_cast; rw [abs_of_neg (by linarith)]; ring
    rw [heq]; exact hδ_of_dist (⌊(r : ℝ) * (pn : ℝ) / (qn : ℝ)⌋ + 1) hr1 hrq hr2L
  have hx_sep : ∀ r₁ ∈ S, ∀ r₂ ∈ S, r₁ ≠ r₂ → δ ≤ |x r₁ - x r₂| := by
    have hord : ∀ a b : ℕ, a ∈ S → b ∈ S → a < b → δ ≤ |x b - x a| := fun a b _ hb hab ↦ by
      obtain ⟨_, _, hbq, _, hb2L⟩ := hmem_bds b hb
      set m : ℤ := ⌊(b : ℝ) * (pn : ℝ) / (qn : ℝ)⌋ - ⌊(a : ℝ) * (pn : ℝ) / (qn : ℝ)⌋
      rw [show x b - x a = ((b - a : ℕ) : ℝ) * (pn : ℝ) / (qn : ℝ) - (m : ℝ) by
        dsimp [x, m]; rw [Int.fract, Int.fract, Nat.cast_sub hab.le]; push_cast; ring]
      exact hδ_of_dist m (by omega) (by omega) (by omega)
    intro r₁ hr₁ r₂ hr₂ hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [abs_sub_comm]; exact hord r₁ r₂ hr₁ hr₂ hlt
    · exact hord r₂ r₁ hr₂ hr₁ hgt
  have hx1_sep : ∀ r₁ ∈ S, ∀ r₂ ∈ S, r₁ ≠ r₂ → δ ≤ |(1 - x r₁) - (1 - x r₂)| :=
    fun r₁ hr₁ r₂ hr₂ hne ↦ by
      rw [show |(1 - x r₁) - (1 - x r₂)| = |x r₁ - x r₂| by
        rw [show (1 - x r₁) - (1 - x r₂) = -(x r₁ - x r₂) by ring, abs_neg]]
      exact hx_sep r₁ hr₁ r₂ hr₂ hne
  have hpt : ∀ r ∈ S,
      1 / (Real.sin (Real.pi * (r : ℝ) / (qn : ℝ)) ^ 2 *
          Real.sin (Real.pi * (r : ℝ) * (pn : ℝ) / (qn : ℝ)) ^ 2) ≤
        ((qn : ℝ) ^ 2 / (16 * (L : ℝ) ^ 2)) * (1 / (x r) ^ 2 + 1 / (1 - x r) ^ 2) := fun r hr ↦ by
    obtain ⟨hr1, hrH, _, hLr, _⟩ := hmem_bds r hr
    have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr1
    have hL_le_r : (L : ℝ) ≤ (r : ℝ) := by exact_mod_cast hLr
    have hmin_pos : 0 < min (x r) (1 - x r) :=
      lt_min (hδ_pos.trans_le (hx_low r hr)) (hδ_pos.trans_le (hx1_low r hr))
    have hsin1_sq : 4 * ((r : ℝ) / (qn : ℝ)) ^ 2 ≤
        Real.sin (Real.pi * (r : ℝ) / (qn : ℝ)) ^ 2 := by
      have hr2 : 2 * (r : ℝ) ≤ (qn : ℝ) := by exact_mod_cast (by omega : 2 * r ≤ qn)
      have hle_pi2 : Real.pi * (r : ℝ) / (qn : ℝ) ≤ Real.pi / 2 := by
        rw [div_le_div_iff₀ hqn_pos (by norm_num)]; nlinarith [Real.pi_pos]
      have hm := Real.mul_le_sin (x := Real.pi * (r : ℝ) / (qn : ℝ)) (by positivity) hle_pi2
      have hsin1 : 2 * ((r : ℝ) / (qn : ℝ)) ≤ Real.sin (Real.pi * (r : ℝ) / (qn : ℝ)) := by
        have : 2 / Real.pi * (Real.pi * (r : ℝ) / (qn : ℝ)) = 2 * ((r : ℝ) / (qn : ℝ)) := by
          field_simp [Real.pi_ne_zero]
        linarith
      linarith [pow_le_pow_left₀ (by positivity) hsin1 2]
    have hsin2_sq : 4 * (min (x r) (1 - x r)) ^ 2 ≤
        Real.sin (Real.pi * (r : ℝ) * (pn : ℝ) / (qn : ℝ)) ^ 2 := by
      have h2 := two_mul_abs_sub_round_le_abs_sin_pi ((r : ℝ) * (pn : ℝ) / (qn : ℝ))
      rw [abs_sub_round_eq_min] at h2
      have hsq := pow_le_pow_left₀ (by positivity) h2 2
      rw [sq_abs, show Real.pi * ((r : ℝ) * (pn : ℝ) / (qn : ℝ)) =
          Real.pi * (r : ℝ) * (pn : ℝ) / (qn : ℝ) by ring] at hsq
      linarith
    have hprod_le : 16 * ((r : ℝ) / (qn : ℝ)) ^ 2 * (min (x r) (1 - x r)) ^ 2 ≤
        Real.sin (Real.pi * (r : ℝ) / (qn : ℝ)) ^ 2 *
          Real.sin (Real.pi * (r : ℝ) * (pn : ℝ) / (qn : ℝ)) ^ 2 := by
      linarith [mul_le_mul hsin1_sq hsin2_sq (by positivity) (by positivity)]
    have hinv_min : 1 / (min (x r) (1 - x r)) ^ 2 ≤ 1 / (x r) ^ 2 + 1 / (1 - x r) ^ 2 := by
      rcases le_total (x r) (1 - x r) with hle | hle
      · rw [min_eq_left hle]; linarith [show (0 : ℝ) ≤ 1 / (1 - x r) ^ 2 by positivity]
      · rw [min_eq_right hle]; linarith [show (0 : ℝ) ≤ 1 / (x r) ^ 2 by positivity]
    calc 1 / (Real.sin (Real.pi * (r : ℝ) / (qn : ℝ)) ^ 2 *
            Real.sin (Real.pi * (r : ℝ) * (pn : ℝ) / (qn : ℝ)) ^ 2)
        ≤ 1 / (16 * ((r : ℝ) / (qn : ℝ)) ^ 2 * (min (x r) (1 - x r)) ^ 2) :=
          one_div_le_one_div_of_le (by positivity) hprod_le
      _ = ((qn : ℝ) ^ 2 / (16 * (r : ℝ) ^ 2)) * (1 / (min (x r) (1 - x r)) ^ 2) := by
          field_simp [hqn_pos.ne', hr_pos.ne', hmin_pos.ne']
      _ ≤ ((qn : ℝ) ^ 2 / (16 * (L : ℝ) ^ 2)) * (1 / (x r) ^ 2 + 1 / (1 - x r) ^ 2) :=
          mul_le_mul (by gcongr) hinv_min (by positivity) (by positivity)
  calc ∑ r ∈ S, 1 / (Real.sin (Real.pi * (r : ℝ) / (qn : ℝ)) ^ 2 *
          Real.sin (Real.pi * (r : ℝ) * (pn : ℝ) / (qn : ℝ)) ^ 2)
      ≤ ∑ r ∈ S, ((qn : ℝ) ^ 2 / (16 * (L : ℝ) ^ 2)) * (1 / (x r) ^ 2 + 1 / (1 - x r) ^ 2) :=
        Finset.sum_le_sum hpt
    _ = ((qn : ℝ) ^ 2 / (16 * (L : ℝ) ^ 2)) *
          ((∑ r ∈ S, 1 / (x r) ^ 2) + (∑ r ∈ S, 1 / (1 - x r) ^ 2)) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ ((qn : ℝ) ^ 2 / (16 * (L : ℝ) ^ 2)) *
          ((1 / δ ^ 2) * (Real.pi ^ 2 / 6) + (1 / δ ^ 2) * (Real.pi ^ 2 / 6)) := by
        gcongr
        · exact sum_inv_sq_le_of_separated hδ_pos hx_low hx_sep
        · exact sum_inv_sq_le_of_separated hδ_pos hx1_low hx1_sep
    _ = ((Real.pi ^ 2 / 12) / c ^ 2) * (qn : ℝ) ^ 2 := by
        dsimp [δ]; field_simp [hL_pos.ne', hc_pos.ne']; ring

/-- Upper bound on the cosecant-squared lattice sum along convergents of an irrational number with
bounded partial quotients: if $a_k \le K$ for all $k \ge 1$ ($K \ge 1$), then there exists $C > 0$
such that `cosecantSqLatticeSum p_n q_n ≤ C * (n + 1) * q_n ^ 2` for all $n \in \mathbb{N}$. -/
theorem cosecantSqLatticeSum_convergent_le_of_bdd {α : ℝ} (hα : Irrational α) {K : ℤ}
    (hK : 1 ≤ K) (hbdd : ∀ k : ℕ, 1 ≤ k → cfPartialQuotient α k ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      cosecantSqLatticeSum (α.convergent n).num (α.convergent n).den ≤
        C * ((n : ℝ) + 1) * ((α.convergent n).den : ℝ) ^ 2 := by
  have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  set c : ℝ := 1 / (8 * ((K : ℝ) + 2))
  have hc_pos : 0 < c := by dsimp [c]; positivity
  set b : ℕ := Nat.log 2 (K + 1).toNat + 1
  have hb_pos : 1 ≤ b := Nat.succ_le_succ (Nat.zero_le _)
  set C_blk : ℝ := (Real.pi ^ 2 / 6) / c ^ 2
  refine ⟨(b : ℝ) * C_blk, by positivity, fun n ↦ ?_⟩
  set pn := (α.convergent n).num; set qn := (α.convergent n).den
  set H : ℕ := qn / 2; set J : ℕ := b * n + 1
  have hqn_lt : qn < 2 ^ J := by
    have hK_lt : (K : ℝ) + 1 < (2 : ℝ) ^ b := by
      have h1 : (K + 1).toNat < 2 ^ b := Nat.lt_pow_succ_log_self (by decide) _
      have h2 : ((K + 1).toNat : ℝ) = (K : ℝ) + 1 := by
        exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ K + 1)
      rw [← h2]; exact_mod_cast h1
    have hR : (qn : ℝ) < ((2 ^ J : ℕ) : ℝ) := calc
      (qn : ℝ) ≤ ((K : ℝ) + 1) ^ n := den_convergent_le_pow_of_bdd hα hK hbdd n
      _ ≤ ((2 : ℝ) ^ b) ^ n := pow_le_pow_left₀ (by linarith) hK_lt.le n
      _ = (2 : ℝ) ^ (b * n) := by rw [← pow_mul]
      _ < (2 : ℝ) ^ (b * n + 1) := by
          rw [pow_succ]; linarith [pow_pos (by norm_num : (0 : ℝ) < 2) (b * n)]
      _ = ((2 ^ J : ℕ) : ℝ) := by push_cast; rfl
    exact_mod_cast hR
  set blk : ℕ → Finset ℕ := fun j ↦ Finset.Ico (2 ^ j) (min (2 ^ (j + 1)) (H + 1))
  have hcover : Finset.Icc 1 H ⊆ (Finset.range J).biUnion blk := fun r hr ↦ by
    rw [Finset.mem_Icc] at hr; rw [Finset.mem_biUnion]
    refine ⟨Nat.log 2 r, Finset.mem_range.mpr ?_, Finset.mem_Ico.mpr ⟨?_, ?_⟩⟩
    · exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
        (lt_of_le_of_lt (Nat.pow_log_le_self 2 (by omega))
          (lt_of_le_of_lt (hr.2.trans (Nat.div_le_self qn 2)) hqn_lt))
    · exact Nat.pow_log_le_self 2 (by omega)
    · exact lt_min (Nat.lt_pow_succ_log_self (by decide) r) (Nat.lt_succ_of_le hr.2)
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range J) : Set ℕ) blk := fun i _ j _ hij ↦ by
    change Disjoint (blk i) (blk j)
    rw [Finset.disjoint_left]; intro r hri hrj; rw [Finset.mem_Ico] at hri hrj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hlt
      have := lt_of_lt_of_le hri.2 (min_le_left _ _); omega
    · have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hgt
      have := lt_of_lt_of_le hrj.2 (min_le_left _ _); omega
  set g : ℕ → ℝ := fun r ↦
    1 / (Real.sin (Real.pi * (r : ℝ) / (qn : ℝ)) ^ 2 *
      Real.sin (Real.pi * (r : ℝ) * (pn : ℝ) / (qn : ℝ)) ^ 2)
  have hsum_half : ∑ r ∈ Finset.Icc 1 H, g r ≤ (J : ℝ) * ((C_blk / 2) * (qn : ℝ) ^ 2) := calc
    ∑ r ∈ Finset.Icc 1 H, g r
        ≤ ∑ r ∈ (Finset.range J).biUnion blk, g r :=
          Finset.sum_le_sum_of_subset_of_nonneg hcover (fun _ _ _ ↦ by dsimp [g]; positivity)
    _ = ∑ j ∈ Finset.range J, ∑ r ∈ blk j, g r := Finset.sum_biUnion hdisj
    _ ≤ ∑ _j ∈ Finset.range J, (C_blk / 2) * (qn : ℝ) ^ 2 := Finset.sum_le_sum fun j _ ↦ by
        have hb := cosecantSqLatticeSum_dyadic_block_le hα hK hbdd n j
        have hC : C_blk / 2 = (Real.pi ^ 2 / 12) / c ^ 2 := by dsimp [C_blk]; ring
        rw [hC]; exact hb
    _ = (J : ℝ) * ((C_blk / 2) * (qn : ℝ) ^ 2) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hJ_le : (J : ℝ) ≤ (b : ℝ) * ((n : ℝ) + 1) := by
    exact_mod_cast (by dsimp [J]; nlinarith : J ≤ b * (n + 1))
  calc cosecantSqLatticeSum pn qn
      ≤ 2 * ∑ r ∈ Finset.Icc 1 H, g r := cosecantSqLatticeSum_le_two_mul_half pn qn
    _ ≤ 2 * ((J : ℝ) * ((C_blk / 2) * (qn : ℝ) ^ 2)) := by gcongr
    _ = (J : ℝ) * C_blk * (qn : ℝ) ^ 2 := by ring
    _ ≤ ((b : ℝ) * ((n : ℝ) + 1)) * C_blk * (qn : ℝ) ^ 2 := by gcongr
    _ = ((b : ℝ) * C_blk) * ((n : ℝ) + 1) * (qn : ℝ) ^ 2 := by ring

end BoundedPartialQuotients

end NumberTheory.Discrepancy
