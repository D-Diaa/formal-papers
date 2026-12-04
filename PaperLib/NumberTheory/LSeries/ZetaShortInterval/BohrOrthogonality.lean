module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Bohr–Fejér Weight and Diophantine Orthogonality on $[U, 2U]$

This module constructs the nonnegative Fejér–Bohr trigonometric polynomial weight
$$W_M(t) = \prod_{p \in S} K_M(t \log p + \theta_p)$$
for a finite set $S$ of primes and unimodular real phases $\alpha_p \in \{-1, 1\}$, and establishes
its three asymptotic orthogonality properties on $[U, 2U]$ as $U \to \infty$ via unique prime
factorization (linear independence of $\{\log p\}$ over $\mathbb{Z}$):
1. Normalization: $U^{-1} \int_U^{2U} W_M(t)\,dt \to 1$.
2. Prime phase alignment: for every $p \in S$,
   $U^{-1} \int_U^{2U} W_M(t)\,\|p^{-i t} - \alpha_p\|^2\,dt \to \frac{2}{M + 1}$.
3. Orthogonality against $S$-rough Dirichlet polynomials: for any finite set $N$ of positive
   integers coprime to every $p \in S$ and complex coefficients $c_n$,
   $$U^{-1} \int_U^{2U} W_M(t)\,\Big\|\sum_{n \in N} c_n\,n^{-i t}\Big\|^2\,dt
     \longrightarrow \sum_{n \in N} \|c_n\|^2.$$

## Main declarations

- `RiemannZeta.fejerKernel`, `RiemannZeta.fejerCoeff`, `RiemannZeta.bohrPhaseAngle`,
  `RiemannZeta.bohrWeight`
- `RiemannZeta.sum_int_mul_log_add_log_sub_log_eq_zero_iff`
- `RiemannZeta.tendsto_avg_bohrWeight`
- `RiemannZeta.tendsto_avg_bohrWeight_mul_prime_err`
- `RiemannZeta.tendsto_avg_bohrWeight_mul_rough_dirichlet_sq`
-/

@[expose] public section

open Complex Filter Finset MeasureTheory
open scoped Interval Real Topology

namespace RiemannZeta

/-! ### 1. Fejér Kernel and Bohr Weight -/

/-- The order-$M$ Fejér kernel
$K_M(\theta) = \frac{1}{M + 1} \left\|\sum_{m = 0}^{M} e^{i m \theta}\right\|^2 \ge 0$. -/
noncomputable def fejerKernel (M : ℕ) (θ : ℝ) : ℝ :=
  ((M : ℝ) + 1)⁻¹ * ‖∑ m ∈ Finset.range (M + 1), Complex.exp (((m : ℝ) * θ : ℝ) * I)‖ ^ 2

/-- Defining equation for `RiemannZeta.fejerKernel`. -/
lemma fejerKernel_def (M : ℕ) (θ : ℝ) :
    fejerKernel M θ =
      ((M : ℝ) + 1)⁻¹ * ‖∑ m ∈ Finset.range (M + 1), Complex.exp (((m : ℝ) * θ : ℝ) * I)‖ ^ 2 :=
  rfl

/-- The $k$-th Fourier coefficient $1 - |k|/(M + 1)$ of the order-$M$ Fejér kernel. -/
noncomputable def fejerCoeff (M : ℕ) (k : ℤ) : ℝ :=
  1 - (|k| : ℝ) / ((M : ℝ) + 1)

/-- Defining equation for `RiemannZeta.fejerCoeff`. -/
lemma fejerCoeff_def (M : ℕ) (k : ℤ) :
    fejerCoeff M k = 1 - (|k| : ℝ) / ((M : ℝ) + 1) := rfl

@[simp]
lemma fejerCoeff_zero (M : ℕ) : fejerCoeff M 0 = 1 := by
  simp [fejerCoeff_def]

lemma fejerCoeff_one (M : ℕ) : fejerCoeff M 1 = 1 - 1 / ((M : ℝ) + 1) := by
  simp [fejerCoeff_def]

lemma fejerCoeff_neg_one (M : ℕ) : fejerCoeff M (-1) = 1 - 1 / ((M : ℝ) + 1) := by
  simp [fejerCoeff_def]

lemma fejerKernel_nonneg (M : ℕ) (θ : ℝ) : 0 ≤ fejerKernel M θ := by
  rw [fejerKernel_def]; positivity

lemma fejerKernel_le (M : ℕ) (θ : ℝ) : fejerKernel M θ ≤ (M : ℝ) + 1 := by
  rw [fejerKernel_def]
  have hM : (0 : ℝ) < (M : ℝ) + 1 := by positivity
  have hnorm : ‖∑ m ∈ Finset.range (M + 1), Complex.exp (((m : ℝ) * θ : ℝ) * I)‖ ≤ (M : ℝ) + 1 := by
    calc ‖∑ m ∈ Finset.range (M + 1), Complex.exp (((m : ℝ) * θ : ℝ) * I)‖
        ≤ ∑ m ∈ Finset.range (M + 1), ‖Complex.exp (((m : ℝ) * θ : ℝ) * I)‖ := norm_sum_le _ _
      _ = ∑ _m ∈ Finset.range (M + 1), (1 : ℝ) := by
          refine Finset.sum_congr rfl fun m _ ↦ Complex.norm_exp_ofReal_mul_I _
      _ = (M : ℝ) + 1 := by simp [Finset.sum_const, Nat.cast_add]
  calc ((M : ℝ) + 1)⁻¹ * ‖∑ m ∈ Finset.range (M + 1), Complex.exp (((m : ℝ) * θ : ℝ) * I)‖ ^ 2
      ≤ ((M : ℝ) + 1)⁻¹ * ((M : ℝ) + 1) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnorm 2) (inv_nonneg.mpr hM.le)
    _ = (M : ℝ) + 1 := by field_simp [hM.ne']

lemma continuous_fejerKernel (M : ℕ) : Continuous (fejerKernel M) := by
  unfold fejerKernel
  fun_prop

/-- Phase angle $\theta(\alpha) \in \{0, \pi\}$ satisfying $e^{i \theta(\alpha)} = \alpha$ for
$\alpha \in \{-1, 1\}$. -/
noncomputable def bohrPhaseAngle (α : ℝ) : ℝ :=
  if α = 1 then 0 else Real.pi

/-- Defining equation for `RiemannZeta.bohrPhaseAngle`. -/
lemma bohrPhaseAngle_def (α : ℝ) :
    bohrPhaseAngle α = if α = 1 then 0 else Real.pi := rfl

lemma exp_bohrPhaseAngle {α : ℝ} (hα : |α| = 1) :
    Complex.exp ((bohrPhaseAngle α : ℂ) * I) = (α : ℂ) := by
  rw [bohrPhaseAngle_def]
  rcases eq_or_eq_neg_of_abs_eq hα with rfl | rfl
  · simp
  · simp [show ((-1 : ℝ) = 1) ↔ False by norm_num, Complex.exp_pi_mul_I]

lemma exp_neg_bohrPhaseAngle {α : ℝ} (hα : |α| = 1) :
    Complex.exp (-((bohrPhaseAngle α : ℂ) * I)) = (α : ℂ) := by
  rw [bohrPhaseAngle_def]
  rcases eq_or_eq_neg_of_abs_eq hα with rfl | rfl
  · simp
  · simp [show ((-1 : ℝ) = 1) ↔ False by norm_num, Complex.exp_neg, Complex.exp_pi_mul_I]

/-- The Bohr–Fejér weight $W_{S, M, \alpha}(t) = \prod_{p \in S} K_M(t \log p + \theta(\alpha_p))$.
-/
noncomputable def bohrWeight (S : Finset ℕ) (M : ℕ) (α : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∏ p ∈ S, fejerKernel M (t * Real.log p + bohrPhaseAngle (α p))

/-- Defining equation for `RiemannZeta.bohrWeight`. -/
lemma bohrWeight_def (S : Finset ℕ) (M : ℕ) (α : ℕ → ℝ) (t : ℝ) :
    bohrWeight S M α t = ∏ p ∈ S, fejerKernel M (t * Real.log p + bohrPhaseAngle (α p)) := rfl

lemma bohrWeight_nonneg (S : Finset ℕ) (M : ℕ) (α : ℕ → ℝ) (t : ℝ) :
    0 ≤ bohrWeight S M α t :=
  Finset.prod_nonneg fun _ _ ↦ fejerKernel_nonneg M _

lemma bohrWeight_le (S : Finset ℕ) (M : ℕ) (α : ℕ → ℝ) (t : ℝ) :
    bohrWeight S M α t ≤ ((M : ℝ) + 1) ^ S.card := by
  rw [bohrWeight_def]
  have hM : 0 ≤ (M : ℝ) + 1 := by positivity
  induction S using Finset.induction_on with
  | empty => simp
  | insert p s hp ih =>
    rw [Finset.prod_insert hp, Finset.card_insert_of_notMem hp, pow_succ']
    exact mul_le_mul (fejerKernel_le M _) ih
      (Finset.prod_nonneg fun _ _ ↦ fejerKernel_nonneg M _) hM

lemma continuous_bohrWeight (S : Finset ℕ) (M : ℕ) (α : ℕ → ℝ) :
    Continuous (bohrWeight S M α) := by
  unfold bohrWeight
  induction S using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert p s hp ih =>
    simp_rw [Finset.prod_insert hp]
    exact ((continuous_fejerKernel M).comp
      ((continuous_id.mul continuous_const).add continuous_const)).mul ih

/-! ### 2. Complex Fourier Expansions of the Fejér Kernel and Bohr Weight -/

private lemma card_sub_eq_in_range (M : ℕ) {k : ℤ} (hk : k ∈ Finset.Icc (-(M : ℤ)) M) :
    (((Finset.range (M + 1) ×ˢ Finset.range (M + 1)).filter
      (fun p : ℕ × ℕ ↦ (p.1 : ℤ) - (p.2 : ℤ) = k)).card : ℝ) = (M : ℝ) + 1 - (|k| : ℝ) := by
  rw [Finset.mem_Icc] at hk
  by_cases hkn : 0 ≤ k
  · set d : ℕ := k.toNat
    have hd_cast : (d : ℤ) = k := Int.toNat_of_nonneg hkn
    have hd_le : d ≤ M := by omega
    have hbij : ((Finset.range (M + 1) ×ˢ Finset.range (M + 1)).filter
        (fun p : ℕ × ℕ ↦ (p.1 : ℤ) - (p.2 : ℤ) = k)) =
        (Finset.range (M + 1 - d)).image (fun n ↦ (n + d, n)) := by
      ext ⟨m, n⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_image,
        Prod.mk.injEq]
      constructor
      · intro ⟨⟨hm, hn⟩, hsub⟩
        refine ⟨n, by omega, by omega, rfl⟩
      · rintro ⟨j, hj, rfl, rfl⟩
        exact ⟨⟨by omega, by omega⟩, by omega⟩
    rw [hbij, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2),
      Finset.card_range, abs_of_nonneg (show (0 : ℝ) ≤ k by exact_mod_cast hkn),
      ← hd_cast, Int.cast_natCast]
    have : ((M + 1 - d : ℕ) : ℝ) = (M : ℝ) + 1 - (d : ℝ) := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    exact this
  · push Not at hkn
    set d : ℕ := (-k).toNat
    have hd_cast : (d : ℤ) = -k := Int.toNat_of_nonneg (by omega)
    have hd_le : d ≤ M := by omega
    have hbij : ((Finset.range (M + 1) ×ˢ Finset.range (M + 1)).filter
        (fun p : ℕ × ℕ ↦ (p.1 : ℤ) - (p.2 : ℤ) = k)) =
        (Finset.range (M + 1 - d)).image (fun m ↦ (m, m + d)) := by
      ext ⟨m, n⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_image,
        Prod.mk.injEq]
      constructor
      · intro ⟨⟨hm, hn⟩, hsub⟩
        refine ⟨m, by omega, rfl, by omega⟩
      · rintro ⟨j, hj, rfl, rfl⟩
        exact ⟨⟨by omega, by omega⟩, by omega⟩
    rw [hbij, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1),
      Finset.card_range, abs_of_neg (show (k : ℝ) < 0 by exact_mod_cast hkn),
      ← Int.cast_neg, ← hd_cast, Int.cast_natCast]
    have : ((M + 1 - d : ℕ) : ℝ) = (M : ℝ) + 1 - (d : ℝ) := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    exact this

/-- Complex Fourier expansion of `RiemannZeta.fejerKernel`. -/
lemma ofReal_fejerKernel (M : ℕ) (θ : ℝ) :
    ((fejerKernel M θ : ℝ) : ℂ) =
      ∑ k ∈ Finset.Icc (-(M : ℤ)) M,
        ((fejerCoeff M k : ℝ) : ℂ) * Complex.exp (((k : ℝ) * θ : ℝ) * I) := by
  rw [fejerKernel_def]
  have hM : (0 : ℝ) < (M : ℝ) + 1 := by positivity
  set z : ℂ := ∑ m ∈ Finset.range (M + 1), Complex.exp (((m : ℝ) * θ : ℝ) * I)
  have hsq : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * starRingEnd ℂ z := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have hprod : z * starRingEnd ℂ z =
      ∑ p ∈ Finset.range (M + 1) ×ˢ Finset.range (M + 1),
        Complex.exp ((((p.1 : ℤ) - (p.2 : ℤ) : ℤ) : ℝ) * θ * I) := by
    dsimp only [z]
    rw [map_sum, Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_congr rfl fun ⟨m, n⟩ _ ↦ ?_
    rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
      ← Complex.exp_add]
    congr 1; push_cast; ring
  have hmaps : ∀ p ∈ Finset.range (M + 1) ×ˢ Finset.range (M + 1),
      (p.1 : ℤ) - (p.2 : ℤ) ∈ Finset.Icc (-(M : ℤ)) M := by
    intro ⟨m, n⟩ hp
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
    rw [Finset.mem_Icc]; omega
  have hfib : (∑ p ∈ Finset.range (M + 1) ×ˢ Finset.range (M + 1),
        Complex.exp ((((p.1 : ℤ) - (p.2 : ℤ) : ℤ) : ℝ) * θ * I)) =
      ∑ k ∈ Finset.Icc (-(M : ℤ)) M,
        (((Finset.range (M + 1) ×ˢ Finset.range (M + 1)).filter
          (fun p : ℕ × ℕ ↦ (p.1 : ℤ) - (p.2 : ℤ) = k)).card : ℂ) *
          Complex.exp (((k : ℝ) * θ : ℝ) * I) := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hcongr : (∑ p ∈ (Finset.range (M + 1) ×ˢ Finset.range (M + 1)).filter
          (fun p : ℕ × ℕ ↦ (p.1 : ℤ) - (p.2 : ℤ) = k),
          Complex.exp ((((p.1 : ℤ) - (p.2 : ℤ) : ℤ) : ℝ) * θ * I)) =
        ∑ _p ∈ (Finset.range (M + 1) ×ˢ Finset.range (M + 1)).filter
          (fun p : ℕ × ℕ ↦ (p.1 : ℤ) - (p.2 : ℤ) = k),
          Complex.exp (((k : ℝ) * θ : ℝ) * I) := by
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [(Finset.mem_filter.mp hp).2]; push_cast; rfl
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
  rw [Complex.ofReal_mul, hsq, hprod, hfib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [← mul_assoc]
  congr 1
  have hc := card_sub_eq_in_range M hk
  have hc' : ((((Finset.range (M + 1) ×ˢ Finset.range (M + 1)).filter
      (fun p : ℕ × ℕ ↦ (p.1 : ℤ) - (p.2 : ℤ) = k)).card : ℝ) : ℂ) =
      (((M : ℝ) + 1 - (|k| : ℝ) : ℝ) : ℂ) := congrArg ((↑) : ℝ → ℂ) hc
  rw [show (((Finset.range (M + 1) ×ˢ Finset.range (M + 1)).filter
      (fun p : ℕ × ℕ ↦ (p.1 : ℤ) - (p.2 : ℤ) = k)).card : ℂ) =
      ((((Finset.range (M + 1) ×ˢ Finset.range (M + 1)).filter
      (fun p : ℕ × ℕ ↦ (p.1 : ℤ) - (p.2 : ℤ) = k)).card : ℝ) : ℂ) by norm_cast,
    hc', ← Complex.ofReal_mul, fejerCoeff_def]
  congr 1
  field_simp [hM.ne']

/-- Complex Fourier expansion of `RiemannZeta.bohrWeight` over multi-indices
$k : S \to \{-M, \dots, M\}$. -/
lemma ofReal_bohrWeight (S : Finset ℕ) (M : ℕ) (α : ℕ → ℝ) (t : ℝ) :
    ((bohrWeight S M α t : ℝ) : ℂ) =
      ∑ k ∈ Fintype.piFinset (fun _ : S ↦ Finset.Icc (-(M : ℤ)) M),
        (∏ p : S, ((fejerCoeff M (k p) : ℝ) : ℂ) *
          Complex.exp (((k p : ℝ) * bohrPhaseAngle (α p) : ℝ) * I)) *
        Complex.exp (((t * ∑ p : S, (k p : ℝ) * Real.log (p : ℕ) : ℝ) : ℂ) * I) := by
  rw [bohrWeight_def, Complex.ofReal_prod, ← Finset.prod_attach S]
  have h1 : (∏ p ∈ S.attach, ((fejerKernel M (t * Real.log (p : ℕ) +
      bohrPhaseAngle (α (p : ℕ))) : ℝ) : ℂ)) =
      ∏ p : S, ∑ m ∈ Finset.Icc (-(M : ℤ)) M,
        (((fejerCoeff M m : ℝ) : ℂ) *
          Complex.exp (((m : ℝ) * bohrPhaseAngle (α (p : ℕ)) : ℝ) * I)) *
        Complex.exp (((t * ((m : ℝ) * Real.log (p : ℕ)) : ℝ) : ℂ) * I) := by
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    rw [ofReal_fejerKernel]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring
  rw [h1, Finset.prod_univ_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.prod_mul_distrib, ← Complex.exp_sum]
  congr 2
  rw [Finset.mul_sum, Complex.ofReal_sum, Finset.sum_mul]

/-! ### 3. Linear Independence of Prime Logarithms and Oscillatory Mean Value -/

/-- **Linear independence of $\{\log p : p \in S\}$ augmented by $\log m - \log n$** for positive
integers $m, n$ coprime to every prime in $S$:
$$\sum_{p \in S} k_p \log p + \log m - \log n = 0 \iff (\forall p \in S,\, k_p = 0) \land m = n.$$
-/
theorem sum_int_mul_log_add_log_sub_log_eq_zero_iff {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    (k : S → ℤ) {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hmS : ∀ p ∈ S, ¬ p ∣ m) (hnS : ∀ p ∈ S, ¬ p ∣ n) :
    (∑ p : S, (k p : ℝ) * Real.log (p : ℕ)) + Real.log m - Real.log n = 0 ↔
      (∀ p : S, k p = 0) ∧ m = n := by
  constructor
  · intro heq
    let Spos : Finset S := Finset.univ.filter fun p : S ↦ 0 < k p
    let Sneg : Finset S := Finset.univ.filter fun p : S ↦ k p < 0
    have hsplit : (∑ p : S, (k p : ℝ) * Real.log (p : ℕ)) =
        (∑ p ∈ Spos, ((k p).natAbs : ℝ) * Real.log (p : ℕ)) -
        (∑ p ∈ Sneg, ((k p).natAbs : ℝ) * Real.log (p : ℕ)) := by
      have h1 : ∀ p : S, (k p : ℝ) * Real.log (p : ℕ) =
          (if 0 < k p then ((k p).natAbs : ℝ) * Real.log (p : ℕ) else 0) -
          (if k p < 0 then ((k p).natAbs : ℝ) * Real.log (p : ℕ) else 0) := by
        intro p
        rcases lt_trichotomy (k p) 0 with hlt | hz | hgt
        · rw [ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr fun h ↦ (h hlt).elim, zero_sub]
          have hz : (((k p).natAbs : ℤ) : ℝ) = -(k p : ℝ) := by
            rw [Int.ofNat_natAbs_of_nonpos hlt.le, Int.cast_neg]
          rw [← Int.cast_natCast ((k p).natAbs), hz]; ring
        · rw [hz]; simp
        · rw [ite_eq_left_iff.mpr fun h ↦ (h hgt).elim, ite_eq_right_iff.mpr (by omega), sub_zero]
          have hz : (((k p).natAbs : ℤ) : ℝ) = (k p : ℝ) := by
            rw [Int.natAbs_of_nonneg hgt.le]
          rw [← Int.cast_natCast ((k p).natAbs), hz]
      dsimp only [Spos, Sneg]; simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_filter]
    have hlog_eq : (∑ p ∈ Spos, ((k p).natAbs : ℝ) * Real.log (p : ℕ)) + Real.log m =
        (∑ p ∈ Sneg, ((k p).natAbs : ℝ) * Real.log (p : ℕ)) + Real.log n := by linarith
    have hexp := congrArg Real.exp hlog_eq
    have hexp_prod : ∀ T : Finset S,
        Real.exp (∑ p ∈ T, ((k p).natAbs : ℝ) * Real.log (p : ℕ)) =
          ((∏ p ∈ T, (p : ℕ) ^ (k p).natAbs : ℕ) : ℝ) := by
      intro T
      rw [Real.exp_sum, Nat.cast_prod]
      refine Finset.prod_congr rfl fun p _ ↦ ?_
      have hp0 : (0 : ℝ) < (p : ℕ) := Nat.cast_pos.mpr (hS p.1 p.2).pos
      rw [mul_comm, Real.exp_mul, Real.exp_log hp0, Real.rpow_natCast, Nat.cast_pow]
    rw [Real.exp_add, Real.exp_add, hexp_prod Spos, hexp_prod Sneg,
      Real.exp_log (Nat.cast_pos.mpr hm), Real.exp_log (Nat.cast_pos.mpr hn)] at hexp
    have hnat : (∏ p ∈ Spos, (p : ℕ) ^ (k p).natAbs) * m =
        (∏ p ∈ Sneg, (p : ℕ) ^ (k p).natAbs) * n := by
      exact_mod_cast hexp
    have hprime_dvd_prod : ∀ (T : Finset S) (f : S → ℕ) {p : ℕ}, p.Prime →
        p ∣ ∏ i ∈ T, f i → ∃ i ∈ T, p ∣ f i := by
      intro T f p hpr hd
      classical
      induction T using Finset.induction_on with
      | empty =>
        rw [Finset.prod_empty] at hd
        exact absurd (Nat.dvd_one.mp hd) hpr.ne_one
      | insert a s ha ih =>
        rw [Finset.prod_insert ha] at hd
        rcases hpr.dvd_mul.mp hd with h1 | h2
        · exact ⟨a, Finset.mem_insert_self a s, h1⟩
        · obtain ⟨i, hi, hid⟩ := ih h2
          exact ⟨i, Finset.mem_insert_of_mem hi, hid⟩
    have hk_zero : ∀ p : S, k p = 0 := by
      intro p₀
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hp₀_mem : p₀ ∈ Sneg := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
        have hdvd_rhs : (p₀ : ℕ) ∣ (∏ p ∈ Sneg, (p : ℕ) ^ (k p).natAbs) * n :=
          dvd_mul_of_dvd_left ((dvd_pow_self (p₀ : ℕ) (Int.natAbs_ne_zero.mpr hne)).trans
            (Finset.dvd_prod_of_mem (fun p : S ↦ (p : ℕ) ^ (k p).natAbs) hp₀_mem)) n
        rw [← hnat] at hdvd_rhs
        have hpr₀ := hS p₀.1 p₀.2
        rcases hpr₀.dvd_mul.mp hdvd_rhs with hdvd_prod | hdvd_m
        · obtain ⟨q, hq_mem, hq_dvd⟩ := hprime_dvd_prod Spos _ hpr₀ hdvd_prod
          have hq_eq : (p₀ : ℕ) = (q : ℕ) :=
            (Nat.prime_dvd_prime_iff_eq hpr₀ (hS q.1 q.2)).mp (hpr₀.dvd_of_dvd_pow hq_dvd)
          have hpq : p₀ = q := Subtype.ext hq_eq
          have hq_pos : 0 < k q := (Finset.mem_filter.mp hq_mem).2
          rw [← hpq] at hq_pos; omega
        · exact hmS p₀.1 p₀.2 hdvd_m
      · have hp₀_mem : p₀ ∈ Spos := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩
        have hdvd_lhs : (p₀ : ℕ) ∣ (∏ p ∈ Spos, (p : ℕ) ^ (k p).natAbs) * m :=
          dvd_mul_of_dvd_left ((dvd_pow_self (p₀ : ℕ) (Int.natAbs_ne_zero.mpr hne)).trans
            (Finset.dvd_prod_of_mem (fun p : S ↦ (p : ℕ) ^ (k p).natAbs) hp₀_mem)) m
        rw [hnat] at hdvd_lhs
        have hpr₀ := hS p₀.1 p₀.2
        rcases hpr₀.dvd_mul.mp hdvd_lhs with hdvd_prod | hdvd_n
        · obtain ⟨q, hq_mem, hq_dvd⟩ := hprime_dvd_prod Sneg _ hpr₀ hdvd_prod
          have hq_eq : (p₀ : ℕ) = (q : ℕ) :=
            (Nat.prime_dvd_prime_iff_eq hpr₀ (hS q.1 q.2)).mp (hpr₀.dvd_of_dvd_pow hq_dvd)
          have hpq : p₀ = q := Subtype.ext hq_eq
          have hq_neg : k q < 0 := (Finset.mem_filter.mp hq_mem).2
          rw [← hpq] at hq_neg; omega
        · exact hnS p₀.1 p₀.2 hdvd_n
    refine ⟨hk_zero, ?_⟩
    have hSpos_e : Spos = ∅ := Finset.filter_eq_empty_iff.mpr fun p _ ↦ by rw [hk_zero p]; omega
    have hSneg_e : Sneg = ∅ := Finset.filter_eq_empty_iff.mpr fun p _ ↦ by rw [hk_zero p]; omega
    simpa [hSpos_e, hSneg_e] using hnat
  · rintro ⟨hk, rfl⟩
    simp [hk]

/-- Special case of `sum_int_mul_log_add_log_sub_log_eq_zero_iff` with $m = n = 1$. -/
theorem sum_int_mul_log_eq_zero_iff {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (k : S → ℤ) :
    (∑ p : S, (k p : ℝ) * Real.log (p : ℕ)) = 0 ↔ ∀ p : S, k p = 0 := by
  have h := sum_int_mul_log_add_log_sub_log_eq_zero_iff hS k (m := 1) (n := 1)
    one_pos one_pos (fun p hp ↦ (hS p hp).not_dvd_one) (fun p hp ↦ (hS p hp).not_dvd_one)
  simpa using h

/-- Oscillatory mean value on $[U, 2U]$:
$U^{-1} \int_U^{2U} e^{i \omega t}\,dt \to \mathbf{1}_{\omega = 0}$ as $U \to \infty$. -/
lemma tendsto_avg_exp_mul_I (ω : ℝ) :
    Tendsto (fun U : ℝ ↦
        ((U⁻¹ : ℝ) : ℂ) * ∫ t in U..(2 * U), Complex.exp (((t * ω : ℝ) : ℂ) * I))
      atTop (𝓝 (if ω = 0 then (1 : ℂ) else 0)) := by
  by_cases hω : ω = 0
  · subst hω
    simp only [↓reduceIte, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
      intervalIntegral.integral_const, Complex.real_smul]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with U hU
    rw [show (2 * U - U : ℝ) = U by ring, mul_one]
    norm_cast
    exact (inv_mul_cancel₀ hU.ne').symm
  · simp only [hω, ↓reduceIte]
    have hωI : ((ω : ℂ) * I) ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hω) Complex.I_ne_zero
    have heval : ∀ U : ℝ, (∫ t in U..(2 * U), Complex.exp (((t * ω : ℝ) : ℂ) * I)) =
        (Complex.exp ((((2 * U) * ω : ℝ) : ℂ) * I) - Complex.exp (((U * ω : ℝ) : ℂ) * I)) /
          ((ω : ℂ) * I) := by
      intro U
      have hd : ∀ t ∈ Set.uIcc U (2 * U),
          HasDerivAt (fun x : ℝ ↦ Complex.exp (((x * ω : ℝ) : ℂ) * I) / ((ω : ℂ) * I))
            (Complex.exp (((t * ω : ℝ) : ℂ) * I)) t := by
        intro t _
        have hlin : HasDerivAt (fun x : ℝ ↦ ((x * ω : ℝ) : ℂ) * I) ((ω : ℂ) * I) t := by
          have h1 : HasDerivAt (fun x : ℝ ↦ (x : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
          have h2 := h1.mul_const ((ω : ℂ) * I)
          simpa [one_mul, mul_assoc, Complex.ofReal_mul] using h2
        have h3 : HasDerivAt (fun x : ℝ ↦ Complex.exp (((x * ω : ℝ) : ℂ) * I))
            (Complex.exp (((t * ω : ℝ) : ℂ) * I) * ((ω : ℂ) * I)) t :=
          (Complex.hasDerivAt_exp (((t * ω : ℝ) : ℂ) * I)).comp t hlin
        refine (h3.div_const ((ω : ℂ) * I)).congr_deriv ?_
        exact mul_div_cancel_right₀ _ hωI
      have hi : IntervalIntegrable (fun t : ℝ ↦ Complex.exp (((t * ω : ℝ) : ℂ) * I))
          volume U (2 * U) :=
        (by fun_prop : Continuous fun t : ℝ ↦
          Complex.exp (((t * ω : ℝ) : ℂ) * I)).intervalIntegrable _ _
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi, sub_div]
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hlim : Tendsto (fun U : ℝ ↦ (2 / |ω|) * U⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := 2 / |ω|)).mul tendsto_inv_atTop_zero
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with U hU
    rw [heval U, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_of_pos hU,
      norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
    have hnum : ‖Complex.exp ((((2 * U) * ω : ℝ) : ℂ) * I) -
        Complex.exp (((U * ω : ℝ) : ℂ) * I)‖ ≤ 2 := by
      calc _ ≤ ‖Complex.exp ((((2 * U) * ω : ℝ) : ℂ) * I)‖ +
            ‖Complex.exp (((U * ω : ℝ) : ℂ) * I)‖ := norm_sub_le _ _
        _ = 1 + 1 := by rw [Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I]
        _ = 2 := by norm_num
    calc U⁻¹ * (‖Complex.exp ((((2 * U) * ω : ℝ) : ℂ) * I) -
            Complex.exp (((U * ω : ℝ) : ℂ) * I)‖ / |ω|)
        ≤ U⁻¹ * (2 / |ω|) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hnum (abs_nonneg ω))
            (inv_nonneg.mpr hU.le)
      _ = 2 / |ω| * U⁻¹ := mul_comm _ _

/-- Helper: passing a complex-valued mean-value limit of a real function back to `ℝ`. -/
private lemma intervalIntegrable_sum_finset {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun t ↦ ∑ i ∈ s, f i t) volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma intervalIntegral_sum_finset {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ t in a..b, ∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t in a..b, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    have hi_int : IntervalIntegrable (f i) volume a b := hf i (Finset.mem_insert_self i s)
    have hs_int : IntervalIntegrable (fun t ↦ ∑ j ∈ s, f j t) volume a b :=
      intervalIntegrable_sum_finset s f fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have hadd := intervalIntegral.integral_add hi_int hs_int
    rw [← ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]
    exact hadd

private lemma tendsto_finset_sum_nhds {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℂ} {l : ι → ℂ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (l i))) :
    Tendsto (fun U ↦ ∑ i ∈ s, f i U) atTop (𝓝 (∑ i ∈ s, l i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma tendsto_real_of_ofReal {f : ℝ → ℝ} {L : ℝ}
    (h : Tendsto (fun U : ℝ ↦ ((f U : ℝ) : ℂ)) atTop (𝓝 (L : ℂ))) :
    Tendsto f atTop (𝓝 L) := by
  simpa [Function.comp_def] using (Complex.continuous_re.continuousAt.tendsto.comp h)

/-! ### 4. Main Bohr–Fejér Orthogonality Theorems -/

/-- **Normalization of the Bohr–Fejér weight**:
$U^{-1} \int_U^{2U} W_{S, M, \alpha}(t)\,dt \to 1$ as $U \to \infty$. -/
theorem tendsto_avg_bohrWeight {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    (M : ℕ) (α : ℕ → ℝ) :
    Tendsto (fun U : ℝ ↦ U⁻¹ * ∫ t in U..(2 * U), bohrWeight S M α t) atTop (𝓝 1) := by
  refine tendsto_real_of_ofReal ?_
  let Kset := Fintype.piFinset (fun _ : S ↦ Finset.Icc (-(M : ℤ)) M)
  let c : (S → ℤ) → ℂ := fun k ↦
    ∏ p : S, ((fejerCoeff M (k p) : ℝ) : ℂ) *
      Complex.exp (((k p : ℝ) * bohrPhaseAngle (α p) : ℝ) * I)
  let ω : (S → ℤ) → ℝ := fun k ↦ ∑ p : S, (k p : ℝ) * Real.log (p : ℕ)
  have heq : ∀ U : ℝ, ((U⁻¹ * ∫ t in U..(2 * U), bohrWeight S M α t : ℝ) : ℂ) =
      ∑ k ∈ Kset, c k * (((U⁻¹ : ℝ) : ℂ) *
        ∫ t in U..(2 * U), Complex.exp (((t * ω k : ℝ) : ℂ) * I)) := by
    intro U
    rw [Complex.ofReal_mul, ← intervalIntegral.integral_ofReal]
    have hcongr : (∫ t in U..(2 * U), ((bohrWeight S M α t : ℝ) : ℂ)) =
        ∫ t in U..(2 * U), ∑ k ∈ Kset, c k * Complex.exp (((t * ω k : ℝ) : ℂ) * I) :=
      intervalIntegral.integral_congr fun t _ ↦ ofReal_bohrWeight S M α t
    rw [hcongr, intervalIntegral_sum_finset Kset _ (fun k _ ↦
      (by fun_prop : Continuous fun t : ℝ ↦
        c k * Complex.exp (((t * ω k : ℝ) : ℂ) * I)).intervalIntegrable _ _),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [intervalIntegral.integral_const_mul]; ring
  simp_rw [heq]
  have hlim : Tendsto (fun U : ℝ ↦ ∑ k ∈ Kset, c k * (((U⁻¹ : ℝ) : ℂ) *
      ∫ t in U..(2 * U), Complex.exp (((t * ω k : ℝ) : ℂ) * I))) atTop
      (𝓝 (∑ k ∈ Kset, c k * (if ω k = 0 then (1 : ℂ) else 0))) :=
    tendsto_finset_sum_nhds _ fun k _ ↦ (tendsto_avg_exp_mul_I (ω k)).const_mul (c k)
  have hsum_val : (∑ k ∈ Kset, c k * (if ω k = 0 then (1 : ℂ) else 0)) = (1 : ℂ) := by
    have h0_mem : (0 : S → ℤ) ∈ Kset := by
      simp [Kset, Fintype.mem_piFinset]
    rw [Finset.sum_eq_single (0 : S → ℤ)]
    · have hω0 : ω 0 = 0 := by simp [ω]
      rw [ite_eq_left_iff.mpr fun h ↦ (h hω0).elim, mul_one]
      simp [c, fejerCoeff_zero]
    · intro k _ hkne
      have hωne : ω k ≠ 0 := fun h ↦ hkne (funext ((sum_int_mul_log_eq_zero_iff hS k).mp h))
      rw [ite_eq_right_iff.mpr fun h ↦ (hωne h).elim, mul_zero]
    · intro h; exact (h h0_mem).elim
  rw [hsum_val] at hlim; exact hlim

/-- **Prime phase alignment under the Bohr–Fejér weight**: for any prime $p_0 \in S$ and unimodular
real phases $\alpha_p \in \{-1, 1\}$,
$$U^{-1} \int_U^{2U} W_{S, M, \alpha}(t)\,\|e^{-i t \log p_0} - \alpha_{p_0}\|^2\,dt
  \longrightarrow \frac{2}{M + 1}.$$ -/
theorem tendsto_avg_bohrWeight_mul_prime_err {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    (M : ℕ) {α : ℕ → ℝ} (hα : ∀ p ∈ S, |α p| = 1) {p₀ : ℕ} (hp₀ : p₀ ∈ S) :
    Tendsto (fun U : ℝ ↦ U⁻¹ * ∫ t in U..(2 * U),
        bohrWeight S M α t *
          ‖Complex.exp (-(((t * Real.log p₀ : ℝ) : ℂ) * I)) - (α p₀ : ℂ)‖ ^ 2)
      atTop (𝓝 (2 / ((M : ℝ) + 1))) := by
  refine tendsto_real_of_ofReal ?_
  have hα₀ : |α p₀| = 1 := hα p₀ hp₀
  have hα₀_sq : (α p₀ : ℝ) ^ 2 = 1 := by rw [← sq_abs, hα₀, one_pow]
  have hnorm_id : ∀ t : ℝ,
      ((‖Complex.exp (-(((t * Real.log p₀ : ℝ) : ℂ) * I)) - (α p₀ : ℂ)‖ ^ 2 : ℝ) : ℂ) =
      (2 : ℂ) - (α p₀ : ℂ) * Complex.exp (((t * Real.log p₀ : ℝ) : ℂ) * I) -
        (α p₀ : ℂ) * Complex.exp (-(((t * Real.log p₀ : ℝ) : ℂ) * I)) := by
    intro t
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj,
      map_sub, Complex.conj_ofReal, ← Complex.exp_conj, map_neg, map_mul,
      Complex.conj_ofReal, Complex.conj_I]
    have hmul : Complex.exp (-(((t * Real.log p₀ : ℝ) : ℂ) * I)) *
        Complex.exp (-(((t * Real.log p₀ : ℝ) : ℂ) * -I)) = 1 := by
      rw [← Complex.exp_add]; convert Complex.exp_zero using 2; ring
    have heq1 : Complex.exp (-(((t * Real.log p₀ : ℝ) : ℂ) * -I)) =
        Complex.exp (((t * Real.log p₀ : ℝ) : ℂ) * I) := by congr 1; ring
    have hsqc : (α p₀ : ℂ) * (α p₀ : ℂ) = 1 := by
      rw [← sq, ← Complex.ofReal_pow, hα₀_sq, Complex.ofReal_one]
    rw [sub_mul, mul_sub, mul_sub, hmul, heq1, hsqc]; ring
  let Kset := Fintype.piFinset (fun _ : S ↦ Finset.Icc (-(M : ℤ)) M)
  let c : (S → ℤ) → ℂ := fun k ↦
    ∏ p : S, ((fejerCoeff M (k p) : ℝ) : ℂ) *
      Complex.exp (((k p : ℝ) * bohrPhaseAngle (α p) : ℝ) * I)
  let ω : (S → ℤ) → ℝ := fun k ↦ ∑ p : S, (k p : ℝ) * Real.log (p : ℕ)
  -- Helper for U⁻¹ ∫ W_M(t) e^{i s t log p₀} dt where s ∈ {-1, 0, 1}
  have hmode : ∀ s : ℤ, |s| ≤ 1 →
      Tendsto (fun U : ℝ ↦ ((U⁻¹ : ℝ) : ℂ) * ∫ t in U..(2 * U),
          ((bohrWeight S M α t : ℝ) : ℂ) *
            Complex.exp (((t * ((s : ℝ) * Real.log p₀) : ℝ) : ℂ) * I))
        atTop (𝓝 (if (-s) ∈ Finset.Icc (-(M : ℤ)) M then
          ((fejerCoeff M (-s) : ℝ) : ℂ) *
            Complex.exp ((((-s : ℤ) : ℝ) * bohrPhaseAngle (α p₀) : ℝ) * I) else 0)) := by
    intro s hs
    have heq_s : ∀ U : ℝ, (((U⁻¹ : ℝ) : ℂ) * ∫ t in U..(2 * U),
        ((bohrWeight S M α t : ℝ) : ℂ) *
          Complex.exp (((t * ((s : ℝ) * Real.log p₀) : ℝ) : ℂ) * I)) =
        ∑ k ∈ Kset, c k * (((U⁻¹ : ℝ) : ℂ) * ∫ t in U..(2 * U),
          Complex.exp (((t * (ω k + (s : ℝ) * Real.log p₀) : ℝ) : ℂ) * I)) := by
      intro U
      have hcongr : (∫ t in U..(2 * U), ((bohrWeight S M α t : ℝ) : ℂ) *
            Complex.exp (((t * ((s : ℝ) * Real.log p₀) : ℝ) : ℂ) * I)) =
          ∫ t in U..(2 * U), ∑ k ∈ Kset, c k *
            Complex.exp (((t * (ω k + (s : ℝ) * Real.log p₀) : ℝ) : ℂ) * I) := by
        refine intervalIntegral.integral_congr fun t _ ↦ ?_
        rw [ofReal_bohrWeight, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [mul_assoc, ← Complex.exp_add]
        congr 2; dsimp only [ω]; push_cast; ring
      rw [hcongr, intervalIntegral_sum_finset Kset _ (fun k _ ↦
        (by fun_prop : Continuous fun t : ℝ ↦ c k *
          Complex.exp (((t * (ω k + (s : ℝ) * Real.log p₀) : ℝ) : ℂ) * I)).intervalIntegrable _ _),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [intervalIntegral.integral_const_mul]; ring
    simp_rw [heq_s]
    have hlim := tendsto_finset_sum_nhds Kset fun k _ ↦
      (tendsto_avg_exp_mul_I (ω k + (s : ℝ) * Real.log p₀)).const_mul (c k)
    suffices hval : (∑ k ∈ Kset, c k * (if ω k + (s : ℝ) * Real.log p₀ = 0 then (1 : ℂ) else 0)) =
        (if (-s) ∈ Finset.Icc (-(M : ℤ)) M then
          ((fejerCoeff M (-s) : ℝ) : ℂ) *
            Complex.exp ((((-s : ℤ) : ℝ) * bohrPhaseAngle (α p₀) : ℝ) * I) else 0) by
      rw [hval] at hlim; exact hlim
    let p0S : S := ⟨p₀, hp₀⟩
    let k0 : S → ℤ := fun p ↦ if p = p0S then -s else 0
    have hω_iff : ∀ k : S → ℤ, ω k + (s : ℝ) * Real.log p₀ = 0 ↔ k = k0 := by
      intro k
      let k' : S → ℤ := fun p ↦ if p = p0S then k p + s else k p
      have hsum_k' : (∑ p : S, (k' p : ℝ) * Real.log (p : ℕ)) =
          ω k + (s : ℝ) * Real.log p₀ := by
        dsimp only [ω, k']
        have h1 : ∀ p : S, ((if p = p0S then k p + s else k p : ℤ) : ℝ) * Real.log (p : ℕ) =
            (k p : ℝ) * Real.log (p : ℕ) + if p = p0S then (s : ℝ) * Real.log (p : ℕ) else 0 := by
          intro p; split_ifs <;> push_cast <;> ring
        simp_rw [h1, Finset.sum_add_distrib, Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ↓reduceIte]
        rfl
      rw [← hsum_k', sum_int_mul_log_eq_zero_iff hS k']
      constructor
      · intro h; ext p; have hp := h p; dsimp only [k', k0] at hp ⊢
        split_ifs at hp ⊢ <;> omega
      · intro h p; dsimp only [k']; rw [h]; dsimp only [k0]; split_ifs <;> omega
    by_cases hmem : (-s) ∈ Finset.Icc (-(M : ℤ)) M
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hmem).elim]
      have hk0_mem : k0 ∈ Kset := by
        simp only [Kset, Fintype.mem_piFinset, k0]
        intro p; split_ifs
        · exact hmem
        · simp [Finset.mem_Icc]
      rw [Finset.sum_eq_single k0]
      · rw [ite_eq_left_iff.mpr fun h ↦ (h ((hω_iff k0).mpr rfl)).elim, mul_one]
        dsimp only [c]
        rw [Finset.prod_eq_single p0S]
        · simp [k0, p0S]
        · intro p _ hpne; simp [k0, hpne, fejerCoeff_zero]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro k _ hkne
        have hne0 : ω k + (s : ℝ) * Real.log p₀ ≠ 0 := fun h ↦ hkne ((hω_iff k).mp h)
        rw [ite_eq_right_iff.mpr fun h ↦ (hne0 h).elim, mul_zero]
      · intro h; exact (h hk0_mem).elim
    · rw [ite_eq_right_iff.mpr fun h ↦ (hmem h).elim]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hne0 : ω k + (s : ℝ) * Real.log p₀ ≠ 0 := by
        intro h
        have hkeq := (hω_iff k).mp h
        have hk_p0 : k p0S ∈ Finset.Icc (-(M : ℤ)) M := Fintype.mem_piFinset.mp hk p0S
        rw [hkeq] at hk_p0
        simp only [k0, ↓reduceIte] at hk_p0
        exact hmem hk_p0
      rw [ite_eq_right_iff.mpr fun h ↦ (hne0 h).elim, mul_zero]
  -- Combine modes s = 0, 1, -1!
  have hM0 := hmode 0 (by norm_num)
  have hM1 := hmode 1 (by norm_num)
  have hMm1 := hmode (-1) (by norm_num)
  have hcomb : Tendsto (fun U : ℝ ↦
      (2 : ℂ) * (((U⁻¹ : ℝ) : ℂ) * ∫ t in U..(2 * U),
          ((bohrWeight S M α t : ℝ) : ℂ) *
            Complex.exp (((t * ((0 : ℤ) * Real.log p₀) : ℝ) : ℂ) * I)) -
      (α p₀ : ℂ) * (((U⁻¹ : ℝ) : ℂ) * ∫ t in U..(2 * U),
          ((bohrWeight S M α t : ℝ) : ℂ) *
            Complex.exp (((t * ((1 : ℤ) * Real.log p₀) : ℝ) : ℂ) * I)) -
      (α p₀ : ℂ) * (((U⁻¹ : ℝ) : ℂ) * ∫ t in U..(2 * U),
          ((bohrWeight S M α t : ℝ) : ℂ) *
            Complex.exp (((t * (((-1 : ℤ) : ℝ) * Real.log p₀) : ℝ) : ℂ) * I)))
      atTop (𝓝 ((2 / ((M : ℝ) + 1) : ℝ) : ℂ)) := by
    have hlim := ((hM0.const_mul (2 : ℂ)).sub (hM1.const_mul (α p₀ : ℂ))).sub
      (hMm1.const_mul (α p₀ : ℂ))
    suffices hval :
        (2 : ℂ) * (if (-0 : ℤ) ∈ Finset.Icc (-(M : ℤ)) M then
            ((fejerCoeff M (-0) : ℝ) : ℂ) *
              Complex.exp ((((-0 : ℤ) : ℝ) * bohrPhaseAngle (α p₀) : ℝ) * I) else 0) -
          (α p₀ : ℂ) * (if (-1 : ℤ) ∈ Finset.Icc (-(M : ℤ)) M then
            ((fejerCoeff M (-1) : ℝ) : ℂ) *
              Complex.exp ((((-1 : ℤ) : ℝ) * bohrPhaseAngle (α p₀) : ℝ) * I) else 0) -
          (α p₀ : ℂ) * (if (-(-1 : ℤ) : ℤ) ∈ Finset.Icc (-(M : ℤ)) M then
            ((fejerCoeff M (-(-1 : ℤ)) : ℝ) : ℂ) *
              Complex.exp ((((-(-1 : ℤ) : ℤ) : ℝ) * bohrPhaseAngle (α p₀) : ℝ) * I) else 0) =
          ((2 / ((M : ℝ) + 1) : ℝ) : ℂ) by
      rw [hval] at hlim; exact hlim
    by_cases hM_eq0 : M = 0
    · subst hM_eq0
      simp [fejerCoeff_zero]
    · have hM1' : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr hM_eq0
      have h0in : (0 : ℤ) ∈ Finset.Icc (-(M : ℤ)) M := by simp
      have h1in : (-1 : ℤ) ∈ Finset.Icc (-(M : ℤ)) M := by rw [Finset.mem_Icc]; omega
      have hm1in : (1 : ℤ) ∈ Finset.Icc (-(M : ℤ)) M := by rw [Finset.mem_Icc]; omega
      simp only [neg_zero, h0in, h1in, neg_neg, hm1in, ↓reduceIte, fejerCoeff_zero,
        fejerCoeff_neg_one, fejerCoeff_one, Int.cast_zero, zero_mul, Complex.ofReal_zero,
        Complex.exp_zero, mul_one, Int.cast_neg, Int.cast_one, one_mul,
        Complex.ofReal_neg, neg_mul]
      rw [exp_neg_bohrPhaseAngle hα₀, exp_bohrPhaseAngle hα₀]
      have hsqc : (α p₀ : ℂ) ^ 2 = 1 := by
        rw [← Complex.ofReal_pow, hα₀_sq, Complex.ofReal_one]
      have hM_nz : ((M : ℂ) + 1) ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < M + 1).ne'
      push_cast
      field_simp [hM_nz]
      linear_combination (-2 * (M : ℂ)) * hsqc
  refine hcomb.congr fun U ↦ ?_
  rw [Complex.ofReal_mul, ← intervalIntegral.integral_ofReal]
  have hi0 : IntervalIntegrable (fun t : ℝ ↦ ((bohrWeight S M α t : ℝ) : ℂ) *
      Complex.exp (((t * ((0 : ℤ) * Real.log p₀) : ℝ) : ℂ) * I)) volume U (2 * U) :=
    ((Complex.continuous_ofReal.comp (continuous_bohrWeight S M α)).mul
      (by fun_prop)).intervalIntegrable _ _
  have hi1 : IntervalIntegrable (fun t : ℝ ↦ ((bohrWeight S M α t : ℝ) : ℂ) *
      Complex.exp (((t * ((1 : ℤ) * Real.log p₀) : ℝ) : ℂ) * I)) volume U (2 * U) :=
    ((Complex.continuous_ofReal.comp (continuous_bohrWeight S M α)).mul
      (by fun_prop)).intervalIntegrable _ _
  have him1 : IntervalIntegrable (fun t : ℝ ↦ ((bohrWeight S M α t : ℝ) : ℂ) *
      Complex.exp (((t * (((-1 : ℤ) : ℝ) * Real.log p₀) : ℝ) : ℂ) * I)) volume U (2 * U) :=
    ((Complex.continuous_ofReal.comp (continuous_bohrWeight S M α)).mul
      (by fun_prop)).intervalIntegrable _ _
  have hcomb_int : (2 : ℂ) * (((U⁻¹ : ℝ) : ℂ) * ∫ t in U..(2 * U),
        ((bohrWeight S M α t : ℝ) : ℂ) *
          Complex.exp (((t * ((0 : ℤ) * Real.log p₀) : ℝ) : ℂ) * I)) -
      (α p₀ : ℂ) * (((U⁻¹ : ℝ) : ℂ) * ∫ t in U..(2 * U),
        ((bohrWeight S M α t : ℝ) : ℂ) *
          Complex.exp (((t * ((1 : ℤ) * Real.log p₀) : ℝ) : ℂ) * I)) -
      (α p₀ : ℂ) * (((U⁻¹ : ℝ) : ℂ) * ∫ t in U..(2 * U),
        ((bohrWeight S M α t : ℝ) : ℂ) *
          Complex.exp (((t * (((-1 : ℤ) : ℝ) * Real.log p₀) : ℝ) : ℂ) * I)) =
      ((U⁻¹ : ℝ) : ℂ) * ∫ t in U..(2 * U),
        ((2 : ℂ) * (((bohrWeight S M α t : ℝ) : ℂ) *
            Complex.exp (((t * ((0 : ℤ) * Real.log p₀) : ℝ) : ℂ) * I)) -
          (α p₀ : ℂ) * (((bohrWeight S M α t : ℝ) : ℂ) *
            Complex.exp (((t * ((1 : ℤ) * Real.log p₀) : ℝ) : ℂ) * I)) -
          (α p₀ : ℂ) * (((bohrWeight S M α t : ℝ) : ℂ) *
            Complex.exp (((t * (((-1 : ℤ) : ℝ) * Real.log p₀) : ℝ) : ℂ) * I))) := by
    rw [intervalIntegral.integral_sub ((hi0.const_mul _).sub (hi1.const_mul _)) (him1.const_mul _),
      intervalIntegral.integral_sub (hi0.const_mul _) (hi1.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
    ring
  rw [hcomb_int]
  congr 1
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [Complex.ofReal_mul (bohrWeight S M α t), hnorm_id t]
  have he0 : Complex.exp (((t * ((0 : ℤ) * Real.log p₀) : ℝ) : ℂ) * I) = 1 := by simp
  have he1 : Complex.exp (((t * ((1 : ℤ) * Real.log p₀) : ℝ) : ℂ) * I) =
      Complex.exp (((t * Real.log p₀ : ℝ) : ℂ) * I) := by congr 1; push_cast; ring
  have hem1 : Complex.exp (((t * (((-1 : ℤ) : ℝ) * Real.log p₀) : ℝ) : ℂ) * I) =
      Complex.exp (-(((t * Real.log p₀ : ℝ) : ℂ) * I)) := by congr 1; push_cast; ring
  rw [he0, he1, hem1]; ring

/-- **Weighted mean-square of an $S$-rough Dirichlet polynomial**: for any finite set $N$ of
positive integers coprime to every prime in $S$ and complex coefficients $c_n$,
$$U^{-1} \int_U^{2U} W_{S, M, \alpha}(t)\,\Big\|\sum_{n \in N} c_n\,e^{-i t \log n}\Big\|^2\,dt
  \longrightarrow \sum_{n \in N} \|c_n\|^2.$$ -/
theorem tendsto_avg_bohrWeight_mul_rough_dirichlet_sq {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    (M : ℕ) (α : ℕ → ℝ) {N_set : Finset ℕ} (hN_pos : ∀ n ∈ N_set, 0 < n)
    (hN_rough : ∀ n ∈ N_set, ∀ p ∈ S, ¬ p ∣ n) (c : ℕ → ℂ) :
    Tendsto (fun U : ℝ ↦ U⁻¹ * ∫ t in U..(2 * U),
        bohrWeight S M α t *
          ‖∑ n ∈ N_set, c n * Complex.exp (-(((t * Real.log n : ℝ) : ℂ) * I))‖ ^ 2)
      atTop (𝓝 (∑ n ∈ N_set, ‖c n‖ ^ 2)) := by
  refine tendsto_real_of_ofReal ?_
  let Kset := Fintype.piFinset (fun _ : S ↦ Finset.Icc (-(M : ℤ)) M)
  let b : (S → ℤ) → ℂ := fun k ↦
    ∏ p : S, ((fejerCoeff M (k p) : ℝ) : ℂ) *
      Complex.exp (((k p : ℝ) * bohrPhaseAngle (α p) : ℝ) * I)
  let ω : (S → ℤ) → ℝ := fun k ↦ ∑ p : S, (k p : ℝ) * Real.log (p : ℕ)
  let idx := Kset ×ˢ (N_set ×ˢ N_set)
  let coeff : (S → ℤ) × ℕ × ℕ → ℂ := fun q ↦ b q.1 * (c q.2.1 * starRingEnd ℂ (c q.2.2))
  let freq : (S → ℤ) × ℕ × ℕ → ℝ := fun q ↦ ω q.1 + Real.log q.2.2 - Real.log q.2.1
  have hpoint : ∀ t : ℝ,
      ((bohrWeight S M α t *
        ‖∑ n ∈ N_set, c n * Complex.exp (-(((t * Real.log n : ℝ) : ℂ) * I))‖ ^ 2 : ℝ) : ℂ) =
      ∑ q ∈ idx, coeff q * Complex.exp (((t * freq q : ℝ) : ℂ) * I) := by
    intro t
    rw [Complex.ofReal_mul, ofReal_bohrWeight, ← Complex.normSq_eq_norm_sq,
      ← Complex.mul_conj, map_sum, Finset.sum_mul_sum,
      ← Finset.sum_product', Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_congr rfl fun ⟨k, m, n⟩ _ ↦ ?_
    dsimp only [coeff, freq, b, ω]
    rw [map_mul, ← Complex.exp_conj, map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I]
    have hexp_eq : Complex.exp (((t * ∑ p : S, (k p : ℝ) * Real.log (p : ℕ) : ℝ) : ℂ) * I) *
        (Complex.exp (-(((t * Real.log m : ℝ) : ℂ) * I)) *
          Complex.exp (-(((t * Real.log n : ℝ) : ℂ) * -I))) =
        Complex.exp (((t * ((∑ p : S, (k p : ℝ) * Real.log (p : ℕ)) +
          Real.log n - Real.log m) : ℝ) : ℂ) * I) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
    calc ((∏ p : S, ((fejerCoeff M (k p) : ℝ) : ℂ) *
            Complex.exp (((k p : ℝ) * bohrPhaseAngle (α p) : ℝ) * I)) *
          Complex.exp (((t * ∑ p : S, (k p : ℝ) * Real.log (p : ℕ) : ℝ) : ℂ) * I)) *
        (c m * Complex.exp (-(((t * Real.log m : ℝ) : ℂ) * I)) *
          (starRingEnd ℂ (c n) * Complex.exp (-(((t * Real.log n : ℝ) : ℂ) * -I))))
        = ((∏ p : S, ((fejerCoeff M (k p) : ℝ) : ℂ) *
              Complex.exp (((k p : ℝ) * bohrPhaseAngle (α p) : ℝ) * I)) *
            (c m * starRingEnd ℂ (c n))) *
          (Complex.exp (((t * ∑ p : S, (k p : ℝ) * Real.log (p : ℕ) : ℝ) : ℂ) * I) *
            (Complex.exp (-(((t * Real.log m : ℝ) : ℂ) * I)) *
              Complex.exp (-(((t * Real.log n : ℝ) : ℂ) * -I)))) := by ring
      _ = _ := by rw [hexp_eq]
  have heq : ∀ U : ℝ,
      ((U⁻¹ * ∫ t in U..(2 * U), bohrWeight S M α t *
        ‖∑ n ∈ N_set, c n * Complex.exp (-(((t * Real.log n : ℝ) : ℂ) * I))‖ ^ 2 : ℝ) : ℂ) =
      ∑ q ∈ idx, coeff q * (((U⁻¹ : ℝ) : ℂ) *
        ∫ t in U..(2 * U), Complex.exp (((t * freq q : ℝ) : ℂ) * I)) := by
    intro U
    rw [Complex.ofReal_mul, ← intervalIntegral.integral_ofReal]
    have hcongr : (∫ t in U..(2 * U), ((bohrWeight S M α t *
          ‖∑ n ∈ N_set, c n * Complex.exp (-(((t * Real.log n : ℝ) : ℂ) * I))‖ ^ 2 : ℝ) : ℂ)) =
        ∫ t in U..(2 * U), ∑ q ∈ idx, coeff q * Complex.exp (((t * freq q : ℝ) : ℂ) * I) :=
      intervalIntegral.integral_congr fun t _ ↦ hpoint t
    rw [hcongr, intervalIntegral_sum_finset idx _ (fun q _ ↦
      (by fun_prop : Continuous fun t : ℝ ↦
        coeff q * Complex.exp (((t * freq q : ℝ) : ℂ) * I)).intervalIntegrable _ _),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [intervalIntegral.integral_const_mul]; ring
  simp_rw [heq]
  have hlim := tendsto_finset_sum_nhds idx fun q _ ↦
    (tendsto_avg_exp_mul_I (freq q)).const_mul (coeff q)
  suffices hsum_eq : (∑ q ∈ idx, coeff q * (if freq q = 0 then (1 : ℂ) else 0)) =
      ((∑ n ∈ N_set, ‖c n‖ ^ 2 : ℝ) : ℂ) by
    rw [hsum_eq] at hlim; exact hlim
  rw [Complex.ofReal_sum, Finset.sum_product, Finset.sum_eq_single (0 : S → ℤ)]
  · rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Finset.sum_eq_single m]
    · have hfr : freq (0, m, m) = 0 := by simp [freq, ω]
      rw [ite_eq_left_iff.mpr fun h ↦ (h hfr).elim, mul_one]
      dsimp only [coeff, b]
      simp only [Pi.zero_apply, fejerCoeff_zero, Complex.ofReal_one, Int.cast_zero, zero_mul,
        Complex.ofReal_zero, Complex.exp_zero, mul_one, Finset.prod_const_one, one_mul]
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    · intro n hn hnm
      have hfr : freq (0, m, n) ≠ 0 := by
        intro h
        have h2 := (sum_int_mul_log_add_log_sub_log_eq_zero_iff hS 0
          (hN_pos n hn) (hN_pos m hm) (hN_rough n hn) (hN_rough m hm)).mp h
        exact hnm h2.2
      rw [ite_eq_right_iff.mpr fun h ↦ (hfr h).elim, mul_zero]
    · intro h; exact (h hm).elim
  · intro k _ hkne
    refine Finset.sum_eq_zero fun ⟨m, n⟩ hmn ↦ ?_
    rcases Finset.mem_product.mp hmn with ⟨hm, hn⟩
    have hfr : freq (k, m, n) ≠ 0 := by
      intro h
      have h2 := (sum_int_mul_log_add_log_sub_log_eq_zero_iff hS k
        (hN_pos n hn) (hN_pos m hm) (hN_rough n hn) (hN_rough m hm)).mp h
      exact hkne (funext h2.1)
    rw [ite_eq_right_iff.mpr fun h ↦ (hfr h).elim, mul_zero]
  · intro h
    have h0 : (0 : S → ℤ) ∈ Kset := by simp [Kset, Fintype.mem_piFinset]
    exact (h h0).elim

end RiemannZeta
