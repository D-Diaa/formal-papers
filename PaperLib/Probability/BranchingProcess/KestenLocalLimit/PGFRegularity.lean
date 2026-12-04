module

public import Mathlib.Analysis.Complex.Basic
public import PaperLib.Probability.BranchingProcess.KestenLocalLimit.ProgenySeries

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.CauchyIntegral
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Complex.ImplicitFunction

/-!
# Offspring PGF Holomorphy, Second-Order Curvature, and Analytic Continuation

Analytic regularity properties of the multivariate complex offspring PGF $\Phi(s)$ and the
weighted progeny generating function $y(z)$ for a critical, irreducible, nondegenerate multitype
BGW tree with small exponential moments, proved entirely under standard Lean axioms:

1. **Holomorphy and Fréchet derivative of $\Phi$**:
   `PaperLib.hasFDerivAt_multitypeComplexPGF`, `PaperLib.fderiv_multitypeComplexPGF_one`, and
   `PaperLib.exists_pgf_radius_differentiable`.
2. **Strict quadratic curvature along the Perron direction**:
   `PaperLib.exists_pgf_second_deriv_pos` proves strict positivity of the Perron-weighted second
   derivative $B > 0$ and the quadratic limit $\Psi(1 - t r + u(t)) / t^2 \to -B$ for any
   $O(t^2)$ perturbation $u(t)$.
3. **Analytic continuation off $z^d = 1$**:
   `PaperLib.exists_analytic_continuation_progenyGenFun_of_pow_ne_one` proves that $y(z)$ extends
   holomorphically across every unit-circle point $z_0$ with $z_0^d \ne 1$.

## Main declarations

- `PaperLib.hasFDerivAt_multitypeComplexPGF`, `PaperLib.fderiv_multitypeComplexPGF_one`,
  `PaperLib.exists_pgf_radius_differentiable`.
- `PaperLib.exists_pgf_second_deriv_pos`.
- `PaperLib.exists_analytic_continuation_progenyGenFun_of_pow_ne_one`.

## References

- M. Drmota, *Systems of functional equations*, Random Structures Algorithms 10 (1997), 103–124,
  Theorem 1.
- R. Stephenson, *Local convergence of large critical multi-type Galton–Watson trees and
  applications to random maps*, J. Theor. Probab. 31 (2018), 159–205, Section 2.1.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Matrix NNReal Topology

namespace PaperLib

/-! ### 1. Holomorphy and Fréchet derivative of the complex offspring PGF -/

section PGFHolomorphy

private lemma real_finset_prod_le_prod {α : Type*} {s : Finset α} {f g : α → ℝ}
    (hf : ∀ a ∈ s, 0 ≤ f a) (hfg : ∀ a ∈ s, f a ≤ g a) :
    ∏ a ∈ s, f a ≤ ∏ a ∈ s, g a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a t)
    have hag : f a ≤ g a := hfg a (Finset.mem_insert_self a t)
    have ht0 : 0 ≤ ∏ x ∈ t, f x :=
      Finset.prod_nonneg fun x hx ↦ hf x (Finset.mem_insert_of_mem hx)
    have htg : ∏ x ∈ t, f x ≤ ∏ x ∈ t, g x :=
      ih (fun x hx ↦ hf x (Finset.mem_insert_of_mem hx))
        (fun x hx ↦ hfg x (Finset.mem_insert_of_mem hx))
    exact mul_le_mul hag htg ht0 (ha0.trans hag)

private lemma prod_pow_count_eq_fin_prod {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : List ι) (s : ι → ℂ) :
    ∏ j : ι, (s j) ^ (w.count j) = ∏ k : Fin w.length, s (w.get k) := by
  have h1 : ∏ k : Fin w.length, s (w.get k) = (w.map s).prod := by
    rw [← List.prod_ofFn]
    congr 1
    exact List.ext_getElem (by simp) fun i h₁ h₂ ↦ by simp
  rw [h1]
  clear h1
  induction w with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.prod_cons, ← ih, List.count_cons, beq_iff_eq]
    have hsplit : ∏ j : ι, s j ^ (rest.count j + if a = j then 1 else 0) =
        (∏ j : ι, s j ^ rest.count j) * ∏ j : ι, s j ^ (if a = j then 1 else 0) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun j _ ↦ pow_add _ _ _
    rw [hsplit, mul_comm (s a)]
    congr 1
    have h2 : ∏ j : ι, s j ^ (if a = j then 1 else 0) = ∏ j : ι, if j = a then s j else 1 :=
      Finset.prod_congr rfl fun j _ ↦ by
        by_cases h : j = a
        · subst h; simp
        · simp [h, Ne.symm h]
    rw [h2, Finset.prod_ite_eq']; simp

private lemma sum_fin_get_eq_sum_count {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : List ι) (v : ι → ℂ) :
    ∑ k : Fin w.length, v (w.get k) = ∑ j : ι, (w.count j : ℂ) * v j := by
  have h1 : ∑ k : Fin w.length, v (w.get k) = (w.map v).sum := by
    rw [← List.sum_ofFn]
    congr 1
    exact List.ext_getElem (by simp) fun i h₁ h₂ ↦ by simp
  rw [h1]
  clear h1
  induction w with
  | nil => simp
  | cons a rest ih =>
    rw [List.map_cons, List.sum_cons, ih]
    simp only [List.count_cons, beq_iff_eq, Nat.cast_add]
    have hsplit : ∑ j : ι, ((rest.count j : ℂ) + ((if a = j then 1 else 0 : ℕ) : ℂ)) * v j =
        (∑ j : ι, (rest.count j : ℂ) * v j) +
        ∑ j : ι, if j = a then v j else 0 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by
        by_cases h : j = a
        · subst h; simp [add_mul]
        · have hne : a ≠ j := Ne.symm h
          simp [h, hne]
    rw [hsplit, Finset.sum_ite_eq']; simp [add_comm]

private lemma exists_pow_poly_bound {ρ₀ ρ₁ : ℝ} (hρ₁ : 1 < ρ₁) (hlt : ρ₁ < ρ₀) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, (n : ℝ) ^ k * ρ₁ ^ n ≤ C * ρ₀ ^ n := by
  have hq_pos : 0 < ρ₁ / ρ₀ := div_pos (by linarith) (by linarith)
  have hq_lt : ρ₁ / ρ₀ < 1 := (div_lt_one (by linarith)).mpr hlt
  have hlim : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ k * (ρ₁ / ρ₀) ^ n) atTop (𝓝 0) := by
    simpa [mul_comm] using tendsto_pow_const_mul_const_pow_of_abs_lt_one k (r := ρ₁ / ρ₀)
      (by rw [abs_of_pos hq_pos]; exact hq_lt)
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hlim 1 zero_lt_one)
  let M' : ℝ := (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
    (fun n ↦ (n : ℝ) ^ k * (ρ₁ / ρ₀) ^ n)
  refine ⟨max M' 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun n ↦ ?_⟩
  have hbound : (n : ℝ) ^ k * (ρ₁ / ρ₀) ^ n ≤ max M' 1 := by
    by_cases hn : n < N + 1
    · exact le_trans (Finset.le_sup' (fun m : ℕ ↦ (m : ℝ) ^ k * (ρ₁ / ρ₀) ^ m)
        (Finset.mem_range.mpr hn)) (le_max_left _ _)
    · have hge : N ≤ n := by omega
      have hdist := hN n hge
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdist
      exact le_trans hdist.le (le_max_right _ _)
  have hρ₀_pos : 0 < ρ₀ ^ n := pow_pos (by linarith) n
  have hmul := mul_le_mul_of_nonneg_right hbound hρ₀_pos.le
  rw [mul_assoc, div_pow, div_mul_cancel₀ _ hρ₀_pos.ne'] at hmul
  exact hmul

/-- On any ball $B(0, \rho_1)$ with $1 < \rho_1 < \rho_0$, the complex offspring PGF $\Phi_i$ is
Fréchet differentiable and its derivative is obtained by term-by-term differentiation. -/
theorem hasFDerivAt_multitypeComplexPGF {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ζ : ι → PMF (List ι)} {ρ₀ ρ₁ : ℝ} (hρ₁ : 1 < ρ₁) (hlt : ρ₁ < ρ₀)
    (hsum : ∀ i, Summable fun w : List ι ↦ (ζ i w).toReal * ρ₀ ^ w.length)
    (i : ι) {s : ι → ℂ} (hs : ‖s‖ < ρ₁) :
    HasFDerivAt (multitypeComplexPGF ζ i)
      (∑' w : List ι, ((ζ i w).toReal : ℂ) •
        ∑ k : Fin w.length, (∏ m ∈ Finset.univ.erase k, s (w.get m)) •
          ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι ↦ ℂ) (w.get k)) s := by
  have hfun : multitypeComplexPGF ζ i =
      fun x : ι → ℂ ↦ ∑' w : List ι, ((ζ i w).toReal : ℂ) * ∏ k : Fin w.length, x (w.get k) := by
    ext x; rw [multitypeComplexPGF_def]
    exact tsum_congr fun w ↦ by rw [prod_pow_count_eq_fin_prod]
  rw [hfun]
  obtain ⟨C, _, hC⟩ := exists_pow_poly_bound hρ₁ hlt 1
  have hu : Summable fun w : List ι ↦ C * ((ζ i w).toReal * ρ₀ ^ w.length) :=
    (hsum i).mul_left C
  have hf : ∀ (w : List ι) (x : ι → ℂ), x ∈ Metric.ball (0 : ι → ℂ) ρ₁ →
      HasFDerivAt (fun y : ι → ℂ ↦ ((ζ i w).toReal : ℂ) * ∏ k : Fin w.length, y (w.get k))
        (((ζ i w).toReal : ℂ) • ∑ k : Fin w.length, (∏ m ∈ Finset.univ.erase k, x (w.get m)) •
          ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι ↦ ℂ) (w.get k)) x := fun w x _ ↦ by
    have hprod : HasFDerivAt (fun y : ι → ℂ ↦ ∏ k : Fin w.length, y (w.get k))
        (∑ k : Fin w.length, (∏ m ∈ Finset.univ.erase k, x (w.get m)) •
          ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι ↦ ℂ) (w.get k)) x :=
      HasFDerivAt.finsetProd fun k _ ↦
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι ↦ ℂ) (w.get k)).hasFDerivAt
    exact hprod.const_mul ((ζ i w).toReal : ℂ)
  have hf' : ∀ (w : List ι) (x : ι → ℂ), x ∈ Metric.ball (0 : ι → ℂ) ρ₁ →
      ‖((ζ i w).toReal : ℂ) • ∑ k : Fin w.length, (∏ m ∈ Finset.univ.erase k, x (w.get m)) •
        ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι ↦ ℂ) (w.get k)‖ ≤
      C * ((ζ i w).toReal * ρ₀ ^ w.length) := fun w x hx ↦ by
    rw [Metric.mem_ball, dist_zero_right] at hx
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg]
    have hsum_le : ‖∑ k : Fin w.length, (∏ m ∈ Finset.univ.erase k, x (w.get m)) •
        ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι ↦ ℂ) (w.get k)‖ ≤
        (w.length : ℝ) * ρ₁ ^ w.length := by
      calc ‖∑ k : Fin w.length, (∏ m ∈ Finset.univ.erase k, x (w.get m)) •
              ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι ↦ ℂ) (w.get k)‖
          ≤ ∑ k : Fin w.length, ‖(∏ m ∈ Finset.univ.erase k, x (w.get m)) •
              ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι ↦ ℂ) (w.get k)‖ := norm_sum_le _ _
        _ ≤ ∑ _k : Fin w.length, ρ₁ ^ w.length := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            rw [norm_smul, norm_prod]
            have hproj : ‖ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι ↦ ℂ) (w.get k)‖ ≤ 1 :=
              ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
                simpa using norm_le_pi_norm v (w.get k)
            have hprod_le : ∏ m ∈ Finset.univ.erase k, ‖x (w.get m)‖ ≤ ρ₁ ^ (w.length - 1) := by
              calc ∏ m ∈ Finset.univ.erase k, ‖x (w.get m)‖
                  ≤ ∏ _m ∈ Finset.univ.erase k, ρ₁ :=
                    real_finset_prod_le_prod (fun _ _ ↦ norm_nonneg _) fun m _ ↦
                      le_trans (norm_le_pi_norm x (w.get m)) hx.le
                _ = ρ₁ ^ (Finset.univ.erase k).card := by simp
                _ = ρ₁ ^ (w.length - 1) := by rw [Finset.card_erase_of_mem (Finset.mem_univ k),
                    Finset.card_fin]
            have hpow_le : ρ₁ ^ (w.length - 1) ≤ ρ₁ ^ w.length :=
              pow_le_pow_right₀ hρ₁.le (Nat.sub_le _ _)
            calc (∏ m ∈ Finset.univ.erase k, ‖x (w.get m)‖) *
                    ‖ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι ↦ ℂ) (w.get k)‖
                ≤ ρ₁ ^ (w.length - 1) * 1 :=
                  mul_le_mul hprod_le hproj (norm_nonneg _) (by positivity)
              _ ≤ ρ₁ ^ w.length := by rw [mul_one]; exact hpow_le
        _ = (w.length : ℝ) * ρ₁ ^ w.length := by simp
    have hpoly : (w.length : ℝ) * ρ₁ ^ w.length ≤ C * ρ₀ ^ w.length := by
      simpa [pow_one] using hC w.length
    calc (ζ i w).toReal * ‖∑ k : Fin w.length, (∏ m ∈ Finset.univ.erase k, x (w.get m)) •
            ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι ↦ ℂ) (w.get k)‖
        ≤ (ζ i w).toReal * ((w.length : ℝ) * ρ₁ ^ w.length) :=
          mul_le_mul_of_nonneg_left hsum_le ENNReal.toReal_nonneg
      _ ≤ (ζ i w).toReal * (C * ρ₀ ^ w.length) :=
          mul_le_mul_of_nonneg_left hpoly ENNReal.toReal_nonneg
      _ = C * ((ζ i w).toReal * ρ₀ ^ w.length) := by ring
  have hf0 : Summable fun w : List ι ↦
      ((ζ i w).toReal : ℂ) * ∏ k : Fin w.length, (0 : ι → ℂ) (w.get k) := by
    refine Summable.of_norm_bounded (hsum i) fun w ↦ ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg, norm_prod]
    have hprod_le : ∏ k : Fin w.length, ‖(0 : ι → ℂ) (w.get k)‖ ≤ ρ₀ ^ w.length := by
      calc ∏ k : Fin w.length, ‖(0 : ι → ℂ) (w.get k)‖
          ≤ ∏ _k : Fin w.length, ρ₀ :=
            real_finset_prod_le_prod (fun _ _ ↦ norm_nonneg _) fun _ _ ↦ by simp; linarith
        _ = ρ₀ ^ w.length := by simp
    exact mul_le_mul_of_nonneg_left hprod_le ENNReal.toReal_nonneg
  exact hasFDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
    (convex_ball (0 : ι → ℂ) ρ₁).isPreconnected hf hf'
    (Metric.mem_ball_self (by linarith)) hf0 (by rwa [Metric.mem_ball, dist_zero_right])

/-- Existence of a radius $\rho_1 > 1$ on whose open ball every $\Phi_i$ is complex differentiable.
-/
theorem exists_pgf_radius_differentiable {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ζ : ι → PMF (List ι)} (hexp : HasSmallExpMomentsMultitype ζ) :
    ∃ ρ₁ : ℝ, 1 < ρ₁ ∧
      ∀ (i : ι) (s : ι → ℂ), ‖s‖ < ρ₁ → DifferentiableAt ℂ (multitypeComplexPGF ζ i) s := by
  obtain ⟨ρ₀, hρ₀, hsum⟩ := (hasSmallExpMomentsMultitype_iff ζ).mp hexp
  refine ⟨(1 + ρ₀) / 2, by linarith, fun i s hs ↦
    (hasFDerivAt_multitypeComplexPGF (by linarith) (by linarith) hsum i hs).differentiableAt⟩

/-- The Fréchet derivative of $\Phi_i$ at $\mathbf{1}$ is the $i$-th row of the mean matrix $M$. -/
theorem fderiv_multitypeComplexPGF_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ζ : ι → PMF (List ι)} (hexp : HasSmallExpMomentsMultitype ζ)
    (i : ι) (v : ι → ℂ) :
    fderiv ℂ (multitypeComplexPGF ζ i) (fun _ ↦ 1) v =
      ∑ j : ι, ((multitypeMeanMatrix ζ i j : ℝ) : ℂ) * v j := by
  obtain ⟨ρ₀, hρ₀, hsum⟩ := (hasSmallExpMomentsMultitype_iff ζ).mp hexp
  have h1_lt : ‖(fun _ : ι ↦ (1 : ℂ))‖ < (1 + ρ₀) / 2 := by
    refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ by simp) ?_
    linarith
  have hfd := hasFDerivAt_multitypeComplexPGF (ρ₁ := (1 + ρ₀) / 2) (by linarith) (by linarith)
    hsum i h1_lt
  rw [hfd.fderiv]
  have hsum_L : Summable fun w : List ι ↦ ((ζ i w).toReal : ℂ) •
      ∑ k : Fin w.length, (∏ m ∈ Finset.univ.erase k, (1 : ℂ)) •
        ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι ↦ ℂ) (w.get k) := by
    obtain ⟨C, _, hC⟩ := exists_pow_poly_bound (ρ₀ := ρ₀) (ρ₁ := (1 + ρ₀) / 2)
      (by linarith) (by linarith) 1
    refine Summable.of_norm_bounded ((hsum i).mul_left C) fun w ↦ ?_
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg]
    have h1 : ‖∑ k : Fin w.length, (∏ _m ∈ Finset.univ.erase k, (1 : ℂ)) •
        ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι ↦ ℂ) (w.get k)‖ ≤ (w.length : ℝ) := by
      calc _ ≤ ∑ k : Fin w.length, ‖(∏ _m ∈ Finset.univ.erase k, (1 : ℂ)) •
              ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι ↦ ℂ) (w.get k)‖ := norm_sum_le _ _
        _ ≤ ∑ _k : Fin w.length, (1 : ℝ) := Finset.sum_le_sum fun k _ ↦ by
            simp only [Finset.prod_const_one, one_smul]
            exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by
              simpa using norm_le_pi_norm u (w.get k)
        _ = (w.length : ℝ) := by simp
    have hpow : (w.length : ℝ) ≤ (w.length : ℝ) * ((1 + ρ₀) / 2) ^ w.length :=
      le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ (by linarith))
    have hpoly : (w.length : ℝ) * ((1 + ρ₀) / 2) ^ w.length ≤ C * ρ₀ ^ w.length := by
      simpa [pow_one] using hC w.length
    calc (ζ i w).toReal * _ ≤ (ζ i w).toReal * (C * ρ₀ ^ w.length) :=
          mul_le_mul_of_nonneg_left (h1.trans (hpow.trans hpoly)) ENNReal.toReal_nonneg
      _ = C * ((ζ i w).toReal * ρ₀ ^ w.length) := by ring
  have happ : (∑' w : List ι, ((ζ i w).toReal : ℂ) •
      ∑ k : Fin w.length, (∏ m ∈ Finset.univ.erase k, (1 : ℂ)) •
        ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι ↦ ℂ) (w.get k)) v =
      ∑' w : List ι, (((ζ i w).toReal : ℂ) •
        ∑ k : Fin w.length, (∏ m ∈ Finset.univ.erase k, (1 : ℂ)) •
          ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι ↦ ℂ) (w.get k)) v :=
    (ContinuousLinearMap.apply ℂ ℂ v).map_tsum hsum_L
  rw [happ]
  have hterm : ∀ w : List ι,
      (((ζ i w).toReal : ℂ) •
        ∑ k : Fin w.length, (∏ m ∈ Finset.univ.erase k, (1 : ℂ)) •
          ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι ↦ ℂ) (w.get k)) v =
      ∑ j : ι, ((((w.count j : ℝ) * (ζ i w).toReal : ℝ) : ℂ) * v j) := fun w ↦ by
    simp only [smul_apply, FunLike.coe_sum, Finset.sum_apply,
      Finset.prod_const_one, one_smul, ContinuousLinearMap.proj_apply, smul_eq_mul,
      sum_fin_get_eq_sum_count, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by push_cast; ring
  simp_rw [hterm]
  have hsum_j : ∀ j : ι, Summable fun w : List ι ↦
      ((((w.count j : ℝ) * (ζ i w).toReal : ℝ) : ℂ) * v j) := fun j ↦ by
    have hM := hexp.summable_multitypeMeanMatrix i j
    exact (Complex.ofRealCLM.summable hM).mul_right (v j)
  rw [Summable.tsum_finsetSum fun j _ ↦ hsum_j j]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [tsum_mul_right, ← Complex.ofReal_tsum, multitypeMeanMatrix_apply]

end PGFHolomorphy

/-! ### 2. Strict quadratic curvature along the Perron direction -/

section SecondOrderCurvature

/-- Strict positivity of the Perron-weighted second derivative $B > 0$ along the Perron line
$s(t) = \mathbf{1} - t r$, and quadratic asymptotic $\Psi(\mathbf{1} - t r + u(t)) / t^2 \to -B$
for any $O(t^2)$ perturbation $u(t)$. -/
theorem exists_pgf_second_deriv_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ζ : ι → PMF (List ι)} (hnondeg : IsNondegenerateMultitype ζ)
    (hcrit : IsCriticalMultitype ζ) (hirr : IsIrreducibleMultitype ζ)
    (hexp : HasSmallExpMomentsMultitype ζ)
    {l : ι → ℝ} (hl_pos : ∀ i, 0 < l i) (hlM : l ᵥ* multitypeMeanMatrix ζ = l) :
    ∃ B : ℝ, 0 < B ∧
      ∀ u : ℂ → ι → ℂ, (∃ C : ℝ, ∀ᶠ t : ℂ in 𝓝 0, ‖u t‖ ≤ C * ‖t‖ ^ 2) →
        Tendsto (fun t : ℂ ↦
          (∑ i : ι, (l i : ℂ) *
            ((1 - t * (multitypeRightPerronVec ζ i : ℂ) + u t i) -
              multitypeComplexPGF ζ i
                (fun j ↦ 1 - t * (multitypeRightPerronVec ζ j : ℂ) + u t j))) / t ^ 2)
          (𝓝[≠] 0) (𝓝 (-(B : ℂ))) := by
  obtain ⟨ρ₀, hρ₀, hsum_exp⟩ := (hasSmallExpMomentsMultitype_iff ζ).mp hexp
  set r : ι → ℝ := multitypeRightPerronVec ζ
  have hr_pos : ∀ i, 0 < r i := multitypeRightPerronVec_pos_of_isCritical hcrit hirr
  have hr_le : ∀ i, r i ≤ 1 := fun i ↦ by
    have : Nonempty ι := ⟨i⟩
    have hsum1 : ∑ j : ι, r j = 1 :=
      sum_multitypeRightPerronVec_eq_one hirr ((isCriticalMultitype_iff ζ).mp hcrit).1
    have hle := Finset.single_le_sum (f := r) (fun j _ ↦ (hr_pos j).le) (Finset.mem_univ i)
    linarith
  set ρ₁ : ℝ := (1 + ρ₀) / 2
  have hρ₁_gt : 1 < ρ₁ := by dsimp only [ρ₁]; linarith
  have hρ₁_lt : ρ₁ < ρ₀ := by dsimp only [ρ₁]; linarith
  let B_term : ι → List ι → ℝ := fun i w ↦
    (ζ i w).toReal * ∑ a : Fin w.length, ∑ b ∈ Finset.univ.erase a, r (w.get a) * r (w.get b)
  have hB_term_nn : ∀ i w, 0 ≤ B_term i w := fun i w ↦
    mul_nonneg ENNReal.toReal_nonneg (Finset.sum_nonneg fun a _ ↦
      Finset.sum_nonneg fun b _ ↦ mul_nonneg (hr_pos _).le (hr_pos _).le)
  have hB_term_sum : ∀ i, Summable (B_term i) := fun i ↦ by
    obtain ⟨C, _, hC⟩ := exists_pow_poly_bound hρ₁_gt hρ₁_lt 2
    refine Summable.of_nonneg_of_le (hB_term_nn i) (fun w ↦ ?_) ((hsum_exp i).mul_left C)
    have hsum_le : ∑ a : Fin w.length, ∑ b ∈ Finset.univ.erase a, r (w.get a) * r (w.get b) ≤
        (w.length : ℝ) ^ 2 := by
      calc _ ≤ ∑ _a : Fin w.length, ∑ _b ∈ Finset.univ.erase _a, (1 : ℝ) :=
            Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ by
              nlinarith [hr_pos (w.get a), hr_le (w.get a), hr_pos (w.get b), hr_le (w.get b)]
        _ ≤ ∑ _a : Fin w.length, (w.length : ℝ) := Finset.sum_le_sum fun a _ ↦ by
            simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
            exact_mod_cast (Finset.card_erase_le.trans (by simp))
        _ = (w.length : ℝ) ^ 2 := by simp [sq]
    have hpow : (w.length : ℝ) ^ 2 ≤ (w.length : ℝ) ^ 2 * ρ₁ ^ w.length :=
      le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ hρ₁_gt.le)
    calc B_term i w ≤ (ζ i w).toReal * (w.length : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left hsum_le ENNReal.toReal_nonneg
      _ ≤ (ζ i w).toReal * (C * ρ₀ ^ w.length) :=
          mul_le_mul_of_nonneg_left (hpow.trans (hC w.length)) ENNReal.toReal_nonneg
      _ = C * ((ζ i w).toReal * ρ₀ ^ w.length) := by ring
  let B : ℝ := (1 / 2 : ℝ) * ∑ i : ι, l i * ∑' w : List ι, B_term i w
  have hB_pos : 0 < B := by
    obtain ⟨⟨i₀, w₀, hw₀_len, hw₀_nz⟩, _⟩ := exists_length_ge_two_and_exists_nil hnondeg hcrit hirr
    have h0_lt : 0 < w₀.length := by omega
    have h1_lt : 1 < w₀.length := by omega
    let a₀ : Fin w₀.length := ⟨0, h0_lt⟩
    let b₀ : Fin w₀.length := ⟨1, h1_lt⟩
    have hab : b₀ ∈ Finset.univ.erase a₀ := by
      simp [a₀, b₀]
    have hBw0_pos : 0 < B_term i₀ w₀ := by
      refine mul_pos (ENNReal.toReal_pos hw₀_nz ((ζ i₀).apply_ne_top w₀)) ?_
      refine lt_of_lt_of_le (mul_pos (hr_pos (w₀.get a₀)) (hr_pos (w₀.get b₀))) ?_
      exact le_trans
        (Finset.single_le_sum (f := fun b ↦ r (w₀.get a₀) * r (w₀.get b))
          (fun b _ ↦ mul_nonneg (hr_pos _).le (hr_pos _).le) hab)
        (Finset.single_le_sum
          (f := fun a ↦ ∑ b ∈ Finset.univ.erase a, r (w₀.get a) * r (w₀.get b))
          (fun a _ ↦ Finset.sum_nonneg fun b _ ↦
            mul_nonneg (hr_pos _).le (hr_pos _).le) (Finset.mem_univ a₀))
    have htsum_pos : 0 < ∑' w : List ι, B_term i₀ w :=
      lt_of_lt_of_le hBw0_pos ((hB_term_sum i₀).le_tsum w₀ fun w _ ↦ hB_term_nn i₀ w)
    have hsum_pos : 0 < ∑ i : ι, l i * ∑' w : List ι, B_term i w :=
      lt_of_lt_of_le (mul_pos (hl_pos i₀) htsum_pos)
        (Finset.single_le_sum (fun i _ ↦ mul_nonneg (hl_pos i).le
          (tsum_nonneg fun w ↦ hB_term_nn i w)) (Finset.mem_univ i₀))
    dsimp only [B]; positivity
  refine ⟨B, hB_pos, fun u hu ↦ ?_⟩
  let Ψ : (ι → ℂ) → ℂ := fun s ↦ ∑ i : ι, (l i : ℂ) * (s i - multitypeComplexPGF ζ i s)
  let s₀ : ℂ → ι → ℂ := fun t j ↦ 1 - t * (r j : ℂ)
  -- Step 1: `Ψ` is holomorphic on `ball 0 ρ₁`, hence `AnalyticAt` at `1`, with `fderiv ℂ Ψ 1 = 0`.
  have hΨ_diff : ∀ s : ι → ℂ, ‖s‖ < ρ₁ → DifferentiableAt ℂ Ψ s := fun s hs ↦
    DifferentiableAt.fun_sum fun i _ ↦
      DifferentiableAt.const_mul (((differentiableAt_pi.mp differentiableAt_id) i).fun_sub
        (hasFDerivAt_multitypeComplexPGF hρ₁_gt hρ₁_lt hsum_exp i hs).differentiableAt) _
  have h1_ball : (fun _ : ι ↦ (1 : ℂ)) ∈ Metric.ball (0 : ι → ℂ) ρ₁ := by
    rw [Metric.mem_ball, dist_zero_right]
    exact lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ by simp) hρ₁_gt
  have hΨ_ana : AnalyticAt ℂ Ψ (fun _ ↦ 1) :=
    DifferentiableOn.analyticAt_of_finiteDimensional
      (s := Metric.ball (0 : ι → ℂ) ρ₁)
      (fun s hs ↦
        (hΨ_diff s (by rwa [Metric.mem_ball, dist_zero_right] at hs)).differentiableWithinAt)
      (Metric.isOpen_ball.mem_nhds h1_ball)
  have hfderiv_Ψ_one : fderiv ℂ Ψ (fun _ ↦ 1) = 0 := by
    have hfd_i : ∀ i : ι,
        HasFDerivAt (fun s : ι → ℂ ↦ (l i : ℂ) * (s i - multitypeComplexPGF ζ i s))
        ((l i : ℂ) • (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι ↦ ℂ) i -
          fderiv ℂ (multitypeComplexPGF ζ i) (fun _ ↦ 1))) (fun _ ↦ 1) := fun i ↦ by
      have h1 : HasFDerivAt (fun s : ι → ℂ ↦ s i)
          (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι ↦ ℂ) i) (fun _ ↦ 1) :=
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι ↦ ℂ) i).hasFDerivAt
      have h2 : HasFDerivAt (multitypeComplexPGF ζ i)
          (fderiv ℂ (multitypeComplexPGF ζ i) (fun _ ↦ 1)) (fun _ ↦ 1) :=
        (hasFDerivAt_multitypeComplexPGF hρ₁_gt hρ₁_lt hsum_exp i
          (by simpa [Metric.mem_ball, dist_zero_right] using h1_ball)).differentiableAt.hasFDerivAt
      simpa [smul_eq_mul] using (h1.fun_sub h2).const_mul (l i : ℂ)
    have hfd_Ψ := HasFDerivAt.fun_sum fun i (_ : i ∈ (Finset.univ : Finset ι)) ↦ hfd_i i
    rw [hfd_Ψ.fderiv]
    ext v
    simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, sub_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul,
      zero_apply, fderiv_multitypeComplexPGF_one hexp]
    simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hright : ∑ j : ι, ∑ i : ι, (l i : ℂ) * (((multitypeMeanMatrix ζ i j : ℝ) : ℂ) * v j) =
        ∑ j : ι, (l j : ℂ) * v j := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hlj : ∑ i : ι, l i * multitypeMeanMatrix ζ i j = l j := congrFun hlM j
      have hljC : ∑ i : ι, (l i : ℂ) * (multitypeMeanMatrix ζ i j : ℂ) = (l j : ℂ) := by
        exact_mod_cast hlj
      rw [← hljC, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hright, sub_self]
  -- Step 2: `Ψ(s₀(t) + u(t)) - Ψ(s₀(t)) = o(t^2)` by Mean Value Theorem + `fderiv ℂ Ψ 1 = 0`.
  have hpert_zero : Tendsto (fun t : ℂ ↦ (Ψ (s₀ t + u t) - Ψ (s₀ t)) / t ^ 2) (𝓝[≠] 0) (𝓝 0) := by
    obtain ⟨C, hC_ev⟩ := hu
    let C' : ℝ := max C 1
    have hC'_pos : 0 < C' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hcont_fderiv : ContinuousAt (fderiv ℂ Ψ) (fun _ ↦ 1) :=
      (hΨ_ana.contDiffAt (n := 2)).continuousAt_fderiv (by norm_num)
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hfd_small : ∀ᶠ s : ι → ℂ in 𝓝 (fun _ ↦ 1), ‖fderiv ℂ Ψ s‖ < ε / (2 * C') := by
      have hmem := hcont_fderiv.eventually (Metric.ball_mem_nhds _ (show 0 < ε / (2 * C') by
        positivity))
      refine hmem.mono fun s hs ↦ ?_
      simpa [hfderiv_Ψ_one, dist_zero_right] using hs
    obtain ⟨δ₁, hδ₁_pos, hδ₁_sub⟩ := Metric.mem_nhds_iff.mp
      (hfd_small.and (Metric.isOpen_ball.mem_nhds h1_ball))
    have hs₀_tend : Tendsto s₀ (𝓝 (0 : ℂ)) (𝓝 (fun _ ↦ 1)) := by
      rw [tendsto_pi_nhds]; intro j
      have h1 : Tendsto (fun t : ℂ ↦ (1 : ℂ) - t * (r j : ℂ)) (𝓝 (0 : ℂ)) (𝓝 (1 - 0 * (r j : ℂ))) :=
        tendsto_const_nhds.sub (tendsto_id.mul_const (r j : ℂ))
      simpa [s₀] using h1
    have hs₀u_tend : Tendsto (fun t ↦ s₀ t + u t) (𝓝 (0 : ℂ)) (𝓝 (fun _ ↦ 1)) := by
      have hu0 : Tendsto u (𝓝 (0 : ℂ)) (𝓝 0) := by
        refine squeeze_zero_norm' (hC_ev.mono fun t ht ↦ ht.trans
          (mul_le_mul_of_nonneg_right (le_max_left C 1) (sq_nonneg _))) ?_
        have hsq : Tendsto (fun t : ℂ ↦ C' * ‖t‖ ^ 2) (𝓝 (0 : ℂ)) (𝓝 (C' * ‖(0 : ℂ)‖ ^ 2)) :=
          ((continuous_norm (E := ℂ)).pow 2).tendsto 0 |>.const_mul C'
        simpa using hsq
      simpa using hs₀_tend.add hu0
    have hev_s₀ : ∀ᶠ t in 𝓝 (0 : ℂ), s₀ t ∈ Metric.ball (fun _ ↦ 1) δ₁ :=
      hs₀_tend.eventually (Metric.ball_mem_nhds _ hδ₁_pos)
    have hev_s₀u : ∀ᶠ t in 𝓝 (0 : ℂ), s₀ t + u t ∈ Metric.ball (fun _ ↦ 1) δ₁ :=
      hs₀u_tend.eventually (Metric.ball_mem_nhds _ hδ₁_pos)
    have hev_ne : ∀ᶠ t : ℂ in 𝓝[≠] (0 : ℂ), t ≠ 0 := self_mem_nhdsWithin
    have hev_all : ∀ᶠ t in 𝓝[≠] (0 : ℂ),
        t ≠ 0 ∧ ‖u t‖ ≤ C * ‖t‖ ^ 2 ∧
          s₀ t ∈ Metric.ball (fun _ ↦ 1) δ₁ ∧ s₀ t + u t ∈ Metric.ball (fun _ ↦ 1) δ₁ :=
      hev_ne.and (nhdsWithin_le_nhds (hC_ev.and (hev_s₀.and hev_s₀u)))
    filter_upwards [hev_all] with t ⟨ht0, hut, hs₀_in, hs₀u_in⟩
    rw [dist_zero_right, norm_div, norm_pow]
    have hmvt : ‖Ψ (s₀ t + u t) - Ψ (s₀ t)‖ ≤ (ε / (2 * C')) * ‖(s₀ t + u t) - s₀ t‖ := by
      refine (convex_ball (fun _ : ι ↦ (1 : ℂ)) δ₁).norm_image_sub_le_of_norm_fderiv_le
        (fun x hx ↦ hΨ_diff x (by
          have hball := (hδ₁_sub hx).2
          rwa [dist_zero_right] at hball))
        (fun x hx ↦ (hδ₁_sub hx).1.le) hs₀_in hs₀u_in
    rw [add_sub_cancel_left] at hmvt
    have hnum_le : ‖Ψ (s₀ t + u t) - Ψ (s₀ t)‖ ≤ (ε / 2) * ‖t‖ ^ 2 := by
      calc ‖Ψ (s₀ t + u t) - Ψ (s₀ t)‖
          ≤ (ε / (2 * C')) * ‖u t‖ := hmvt
        _ ≤ (ε / (2 * C')) * (C' * ‖t‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (hut.trans (mul_le_mul_of_nonneg_right
              (le_max_left C 1) (sq_nonneg _))) (by positivity)
        _ = (ε / 2) * ‖t‖ ^ 2 := by field_simp [hC'_pos.ne']
    have ht_pos : 0 < ‖t‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr ht0)
    calc ‖Ψ (s₀ t + u t) - Ψ (s₀ t)‖ / ‖t‖ ^ 2
        ≤ ((ε / 2) * ‖t‖ ^ 2) / ‖t‖ ^ 2 := div_le_div_of_nonneg_right hnum_le ht_pos.le
      _ = ε / 2 := mul_div_cancel_right₀ _ ht_pos.ne'
      _ < ε := half_lt_self hε
  -- Step 3: On the line `s₀(t) = 1 - t • r`, compute `g(0) = 0`, `g'(0) = 0`, `g''(0) = -2B`.
  let g : ℂ → ℂ := fun t ↦ Ψ (s₀ t)
  have hδ₀_pos : 0 < ρ₁ - 1 := by linarith
  have hs₀_norm : ∀ t : ℂ, ‖t‖ < ρ₁ - 1 → ‖s₀ t‖ < ρ₁ := fun t ht ↦ by
    have hle : ‖s₀ t‖ ≤ 1 + ‖t‖ := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j ↦ ?_
      calc ‖(1 : ℂ) - t * (r j : ℂ)‖ ≤ ‖(1 : ℂ)‖ + ‖t * (r j : ℂ)‖ := norm_sub_le _ _
        _ = 1 + ‖t‖ * r j := by rw [norm_one, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (hr_pos j).le]
        _ ≤ 1 + ‖t‖ * 1 := by nlinarith [norm_nonneg t, hr_le j]
        _ = 1 + ‖t‖ := by ring
    linarith
  -- Compute 1st and 2nd derivatives of `t ↦ Φ_i(s₀ t)` on `ball 0 (ρ₁ - 1)` via `SmoothSeries`.
  let φ₁ : ι → List ι → ℂ → ℂ := fun i w t ↦
    ((ζ i w).toReal : ℂ) * ∑ a : Fin w.length,
      (∏ b ∈ Finset.univ.erase a, (1 - t * (r (w.get b) : ℂ))) * (-(r (w.get a) : ℂ))
  let φ₂ : ι → List ι → ℂ → ℂ := fun i w t ↦
    ((ζ i w).toReal : ℂ) * ∑ a : Fin w.length, ∑ b ∈ Finset.univ.erase a,
      (∏ c ∈ (Finset.univ.erase a).erase b, (1 - t * (r (w.get c) : ℂ))) *
        ((r (w.get a) : ℂ) * (r (w.get b) : ℂ))
  have h1sub_le : ∀ (t : ℂ) (j : ι), t ∈ Metric.ball (0 : ℂ) (ρ₁ - 1) →
      ‖(1 : ℂ) - t * (r j : ℂ)‖ ≤ ρ₁ := fun t j ht ↦ by
    rw [Metric.mem_ball, dist_zero_right] at ht
    calc ‖(1 : ℂ) - t * (r j : ℂ)‖ ≤ ‖(1 : ℂ)‖ + ‖t * (r j : ℂ)‖ := norm_sub_le _ _
      _ = 1 + ‖t‖ * r j := by rw [norm_one, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (hr_pos j).le]
      _ ≤ 1 + ‖t‖ * 1 := by nlinarith [norm_nonneg t, hr_le j]
      _ ≤ ρ₁ := by linarith
  have hPhi_d1 : ∀ (i : ι) (t : ℂ), t ∈ Metric.ball (0 : ℂ) (ρ₁ - 1) →
      HasDerivAt (fun z ↦ multitypeComplexPGF ζ i (s₀ z)) (∑' w : List ι, φ₁ i w t) t := by
    intro i t ht
    have hfun : (fun z ↦ multitypeComplexPGF ζ i (s₀ z)) =
        fun z ↦ ∑' w : List ι, ((ζ i w).toReal : ℂ) *
          ∏ a : Fin w.length, (1 - z * (r (w.get a) : ℂ)) := by
      ext z; simp only [multitypeComplexPGF_def, s₀]
      exact tsum_congr fun w ↦ by rw [prod_pow_count_eq_fin_prod]
    rw [hfun]
    obtain ⟨C₁, _, hC₁⟩ := exists_pow_poly_bound hρ₁_gt hρ₁_lt 1
    refine hasDerivAt_tsum_of_isPreconnected ((hsum_exp i).mul_left C₁) Metric.isOpen_ball
      (convex_ball (0 : ℂ) (ρ₁ - 1)).isPreconnected
      (fun w z _ ↦ ?_) (fun w z hz ↦ ?_) (Metric.mem_ball_self hδ₀_pos) ?_ ht
    · have hprod : HasDerivAt (fun z ↦ ∏ a : Fin w.length, (1 - z * (r (w.get a) : ℂ)))
          (∑ a : Fin w.length, (∏ b ∈ Finset.univ.erase a, (1 - z * (r (w.get b) : ℂ))) •
            (-(r (w.get a) : ℂ))) z :=
        HasDerivAt.fun_finsetProd fun a _ ↦ by
          simpa using (hasDerivAt_const z (1 : ℂ)).fun_sub
            ((hasDerivAt_id z).mul_const (r (w.get a) : ℂ))
      simpa [φ₁, smul_eq_mul] using hprod.const_mul ((ζ i w).toReal : ℂ)
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg]
      have hsum_le : ‖∑ a : Fin w.length,
          (∏ b ∈ Finset.univ.erase a, (1 - z * (r (w.get b) : ℂ))) * (-(r (w.get a) : ℂ))‖ ≤
          (w.length : ℝ) * ρ₁ ^ w.length := by
        calc _ ≤ ∑ a : Fin w.length, ‖(∏ b ∈ Finset.univ.erase a,
                (1 - z * (r (w.get b) : ℂ))) * (-(r (w.get a) : ℂ))‖ := norm_sum_le _ _
          _ ≤ ∑ _a : Fin w.length, ρ₁ ^ w.length := Finset.sum_le_sum fun a _ ↦ by
              rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (hr_pos _).le,
                norm_prod]
              have hp : ∏ b ∈ Finset.univ.erase a, ‖(1 : ℂ) - z * (r (w.get b) : ℂ)‖ ≤
                  ρ₁ ^ (w.length - 1) := by
                calc _ ≤ ∏ _b ∈ Finset.univ.erase a, ρ₁ :=
                      real_finset_prod_le_prod (fun _ _ ↦ norm_nonneg _) fun b _ ↦ h1sub_le z _ hz
                  _ = ρ₁ ^ (w.length - 1) := by
                      rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ a),
                        Finset.card_fin]
              calc (∏ b ∈ Finset.univ.erase a, ‖(1 : ℂ) - z * (r (w.get b) : ℂ)‖) * r (w.get a)
                  ≤ ρ₁ ^ (w.length - 1) * 1 :=
                    mul_le_mul hp (hr_le _) (hr_pos _).le (by positivity)
                _ ≤ ρ₁ ^ w.length := by
                    rw [mul_one]; exact pow_le_pow_right₀ hρ₁_gt.le (Nat.sub_le _ _)
          _ = (w.length : ℝ) * ρ₁ ^ w.length := by simp
      have hpoly : (w.length : ℝ) * ρ₁ ^ w.length ≤ C₁ * ρ₀ ^ w.length := by
        simpa [pow_one] using hC₁ w.length
      calc (ζ i w).toReal * _ ≤ (ζ i w).toReal * (C₁ * ρ₀ ^ w.length) :=
            mul_le_mul_of_nonneg_left (hsum_le.trans hpoly) ENNReal.toReal_nonneg
        _ = C₁ * ((ζ i w).toReal * ρ₀ ^ w.length) := by ring
    · refine Summable.of_norm_bounded (hsum_exp i) fun w ↦ ?_
      simp only [zero_mul, sub_zero, Finset.prod_const_one, mul_one, Complex.norm_real,
        Real.norm_of_nonneg ENNReal.toReal_nonneg]
      exact le_mul_of_one_le_right ENNReal.toReal_nonneg (one_le_pow₀ (by linarith))
  have hPhi_d2 : ∀ (i : ι),
      HasDerivAt (fun z ↦ ∑' w : List ι, φ₁ i w z) (∑' w : List ι, φ₂ i w 0) 0 := by
    intro i
    obtain ⟨C₂, _, hC₂⟩ := exists_pow_poly_bound hρ₁_gt hρ₁_lt 2
    refine hasDerivAt_tsum_of_isPreconnected ((hsum_exp i).mul_left C₂) Metric.isOpen_ball
      (convex_ball (0 : ℂ) (ρ₁ - 1)).isPreconnected
      (fun w z _ ↦ ?_) (fun w z hz ↦ ?_) (Metric.mem_ball_self hδ₀_pos) ?_
      (Metric.mem_ball_self hδ₀_pos)
    · have hsum_d : HasDerivAt (fun z ↦ ∑ a : Fin w.length,
          (∏ b ∈ Finset.univ.erase a, (1 - z * (r (w.get b) : ℂ))) * (-(r (w.get a) : ℂ)))
          (∑ a : Fin w.length, ∑ b ∈ Finset.univ.erase a,
            (∏ c ∈ (Finset.univ.erase a).erase b, (1 - z * (r (w.get c) : ℂ))) *
              ((r (w.get a) : ℂ) * (r (w.get b) : ℂ))) z := by
        refine HasDerivAt.fun_sum fun a _ ↦ ?_
        have hprod : HasDerivAt (fun z ↦ ∏ b ∈ Finset.univ.erase a, (1 - z * (r (w.get b) : ℂ)))
            (∑ b ∈ Finset.univ.erase a,
              (∏ c ∈ (Finset.univ.erase a).erase b, (1 - z * (r (w.get c) : ℂ))) •
                (-(r (w.get b) : ℂ))) z :=
          HasDerivAt.fun_finsetProd fun b _ ↦ by
            simpa using (hasDerivAt_const z (1 : ℂ)).fun_sub
              ((hasDerivAt_id z).mul_const (r (w.get b) : ℂ))
        convert hprod.mul_const (-(r (w.get a) : ℂ)) using 1
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun b _ ↦ by simp only [smul_eq_mul]; ring
      exact hsum_d.const_mul ((ζ i w).toReal : ℂ)
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg]
      have hsum_le : ‖∑ a : Fin w.length, ∑ b ∈ Finset.univ.erase a,
          (∏ c ∈ (Finset.univ.erase a).erase b, (1 - z * (r (w.get c) : ℂ))) *
            ((r (w.get a) : ℂ) * (r (w.get b) : ℂ))‖ ≤ (w.length : ℝ) ^ 2 * ρ₁ ^ w.length := by
        calc _ ≤ ∑ a : Fin w.length, ∑ b ∈ Finset.univ.erase a,
                ‖(∏ c ∈ (Finset.univ.erase a).erase b, (1 - z * (r (w.get c) : ℂ))) *
                  ((r (w.get a) : ℂ) * (r (w.get b) : ℂ))‖ :=
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ ↦ norm_sum_le _ _)
          _ ≤ ∑ _a : Fin w.length, ∑ _b ∈ Finset.univ.erase _a, ρ₁ ^ w.length :=
              Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ by
                rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
                  Real.norm_of_nonneg (hr_pos _).le, Real.norm_of_nonneg (hr_pos _).le, norm_prod]
                have hp : ∏ c ∈ (Finset.univ.erase a).erase b,
                    ‖(1 : ℂ) - z * (r (w.get c) : ℂ)‖ ≤ ρ₁ ^ w.length := by
                  calc _ ≤ ∏ _c ∈ (Finset.univ.erase a).erase b, ρ₁ :=
                        real_finset_prod_le_prod (fun _ _ ↦ norm_nonneg _) fun c _ ↦ h1sub_le z _ hz
                    _ = ρ₁ ^ ((Finset.univ.erase a).erase b).card := by simp
                    _ ≤ ρ₁ ^ w.length := pow_le_pow_right₀ hρ₁_gt.le
                        (Finset.card_erase_le.trans (Finset.card_erase_le.trans (by simp)))
                have hrr : r (w.get a) * r (w.get b) ≤ 1 := by
                  nlinarith [hr_pos (w.get a), hr_le (w.get a), hr_pos (w.get b), hr_le (w.get b)]
                calc _ ≤ ρ₁ ^ w.length * 1 :=
                      mul_le_mul hp hrr (mul_nonneg (hr_pos _).le (hr_pos _).le) (by positivity)
                  _ = ρ₁ ^ w.length := mul_one _
          _ ≤ ∑ _a : Fin w.length, (w.length : ℝ) * ρ₁ ^ w.length := Finset.sum_le_sum fun a _ ↦ by
              rw [Finset.sum_const, nsmul_eq_mul]
              exact mul_le_mul_of_nonneg_right
                (by exact_mod_cast (Finset.card_erase_le.trans (by simp))) (by positivity)
          _ = (w.length : ℝ) ^ 2 * ρ₁ ^ w.length := by
              rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
      calc (ζ i w).toReal * _ ≤ (ζ i w).toReal * (C₂ * ρ₀ ^ w.length) :=
            mul_le_mul_of_nonneg_left (hsum_le.trans (hC₂ w.length)) ENNReal.toReal_nonneg
        _ = C₂ * ((ζ i w).toReal * ρ₀ ^ w.length) := by ring
    · obtain ⟨C₁, _, hC₁⟩ := exists_pow_poly_bound hρ₁_gt hρ₁_lt 1
      refine Summable.of_norm_bounded ((hsum_exp i).mul_left C₁) fun w ↦ ?_
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg]
      have h1 : ‖∑ a : Fin w.length,
          (∏ _b ∈ Finset.univ.erase a, ((1 : ℂ) - 0 * (r (w.get _b) : ℂ))) *
            (-(r (w.get a) : ℂ))‖ ≤ (w.length : ℝ) := by
        calc _ ≤ ∑ a : Fin w.length, ‖(∏ _b ∈ Finset.univ.erase a,
                ((1 : ℂ) - 0 * (r (w.get _b) : ℂ))) * (-(r (w.get a) : ℂ))‖ := norm_sum_le _ _
          _ ≤ ∑ _a : Fin w.length, (1 : ℝ) := Finset.sum_le_sum fun a _ ↦ by
              simp only [zero_mul, sub_zero, Finset.prod_const_one, one_mul, norm_neg,
                Complex.norm_real, Real.norm_of_nonneg (hr_pos _).le]
              exact hr_le _
          _ = (w.length : ℝ) := by simp
      have hpow : (w.length : ℝ) ≤ (w.length : ℝ) * ρ₁ ^ w.length :=
        le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ hρ₁_gt.le)
      have hpoly : (w.length : ℝ) * ρ₁ ^ w.length ≤ C₁ * ρ₀ ^ w.length := by
        simpa [pow_one] using hC₁ w.length
      calc (ζ i w).toReal * _ ≤ (ζ i w).toReal * (C₁ * ρ₀ ^ w.length) :=
            mul_le_mul_of_nonneg_left (h1.trans (hpow.trans hpoly)) ENNReal.toReal_nonneg
        _ = C₁ * ((ζ i w).toReal * ρ₀ ^ w.length) := by ring
  -- Now deduce `g(0) = 0`, `deriv g 0 = 0`, and `HasDerivAt (deriv g) (-2B) 0`.
  have hg_zero : g 0 = 0 := by
    dsimp only [g, Ψ, s₀]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hPhi1 : multitypeComplexPGF ζ i (fun _ ↦ 1) = 1 := by
      simp only [multitypeComplexPGF_def, one_pow, Finset.prod_const_one, mul_one]
      have h1 : HasSum (fun w : List ι ↦ (ζ i w).toReal) 1 := by
        have h' : HasSum (fun w ↦ ((ζ i w).toNNReal : ℝ≥0∞)) ((1 : ℝ≥0) : ℝ≥0∞) := by
          simpa [ENNReal.coe_toNNReal ((ζ i).apply_ne_top _)] using (ζ i).hasSum_coe_one
        exact NNReal.hasSum_coe.mpr (ENNReal.hasSum_coe.mp h')
      simpa using (Complex.ofRealCLM.hasSum h1).tsum_eq
    simp [hPhi1]
  have hg_d1 : ∀ t ∈ Metric.ball (0 : ℂ) (ρ₁ - 1),
      HasDerivAt g (∑ i : ι, (l i : ℂ) * (-(r i : ℂ) - ∑' w : List ι, φ₁ i w t)) t := fun t ht ↦
    HasDerivAt.fun_sum fun i _ ↦ by
      have h1 : HasDerivAt (fun z ↦ 1 - z * (r i : ℂ)) (-(r i : ℂ)) t := by
        simpa using (hasDerivAt_const t (1 : ℂ)).fun_sub ((hasDerivAt_id t).mul_const (r i : ℂ))
      exact (h1.fun_sub (hPhi_d1 i t ht)).const_mul (l i : ℂ)
  have hg'_eq_on : ∀ t ∈ Metric.ball (0 : ℂ) (ρ₁ - 1),
      deriv g t = ∑ i : ι, (l i : ℂ) * (-(r i : ℂ) - ∑' w : List ι, φ₁ i w t) := fun t ht ↦
    (hg_d1 t ht).deriv
  have hg'_zero : deriv g 0 = 0 := by
    have hcomp : HasDerivAt g (fderiv ℂ Ψ (fun _ ↦ 1) (fun j ↦ -(r j : ℂ))) 0 := by
      have hs₀_d : HasFDerivAt s₀
          (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (fun j ↦ -(r j : ℂ))) 0 := by
        have hpi : HasFDerivAt s₀
            (ContinuousLinearMap.pi fun j ↦
              -(r j : ℂ) • (1 : ℂ →L[ℂ] ℂ)) 0 :=
          hasFDerivAt_pi.mpr fun j ↦ by
            have h1 : HasDerivAt (fun z : ℂ ↦ 1 - z * (r j : ℂ)) (-(r j : ℂ)) 0 := by
              simpa using (hasDerivAt_const (0 : ℂ) (1 : ℂ)).fun_sub
                ((hasDerivAt_id (0 : ℂ)).mul_const (r j : ℂ))
            convert h1.hasFDerivAt using 1
            ext; simp [mul_comm]
        convert hpi using 1; ext t; simp
      have hΨ_fd : HasFDerivAt Ψ (fderiv ℂ Ψ (fun _ ↦ 1)) (s₀ 0) := by
        have hs0 : s₀ 0 = fun _ ↦ 1 := by ext j; simp [s₀]
        rw [hs0]
        exact (hΨ_diff _
          (by simpa [Metric.mem_ball, dist_zero_right] using h1_ball)).hasFDerivAt
      simpa [g, Function.comp_def] using (hΨ_fd.comp (0 : ℂ) hs₀_d).hasDerivAt
    rw [hfderiv_Ψ_one] at hcomp
    simpa using hcomp.deriv
  have hg''_zero : HasDerivAt (deriv g) (-2 * (B : ℂ)) 0 := by
    have hsum_d2 : HasDerivAt
        (fun z ↦ ∑ i : ι, (l i : ℂ) * (-(r i : ℂ) - ∑' w : List ι, φ₁ i w z))
        (∑ i : ι, (l i : ℂ) * (-(∑' w : List ι, φ₂ i w 0))) 0 :=
      HasDerivAt.fun_sum fun i _ ↦ by
        simpa using
          ((hasDerivAt_const (0 : ℂ) (-(r i : ℂ))).fun_sub (hPhi_d2 i)).const_mul (l i : ℂ)
    have hval : ∑ i : ι, (l i : ℂ) * (-(∑' w : List ι, φ₂ i w 0)) = -2 * (B : ℂ) := by
      have hφ2_eq (i : ι) : ∑' w : List ι, φ₂ i w 0 = ((∑' w : List ι, B_term i w : ℝ) : ℂ) := by
        rw [Complex.ofReal_tsum]
        refine tsum_congr fun w ↦ ?_
        simp only [φ₂, B_term, zero_mul, sub_zero, Finset.prod_const_one, one_mul,
          Complex.ofReal_mul, Complex.ofReal_sum]
      simp_rw [hφ2_eq]
      dsimp only [B]
      push_cast
      simp_rw [mul_neg, Finset.sum_neg_distrib]
      ring
    rw [hval] at hsum_d2
    exact hsum_d2.congr_of_eventuallyEq (Filter.eventually_of_mem
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ₀_pos)) hg'_eq_on)
  -- Step 4: Conclude `g(t) / t^2 → -B` via MVT on `f(t) = g(t) + B * t^2`.
  have hg_lim : Tendsto (fun t : ℂ ↦ g t / t ^ 2) (𝓝[≠] 0) (𝓝 (-(B : ℂ))) := by
    let f : ℂ → ℂ := fun t ↦ g t + (B : ℂ) * t ^ 2
    have hf0 : f 0 = 0 := by simp [f, hg_zero]
    have hf_d1 : ∀ t ∈ Metric.ball (0 : ℂ) (ρ₁ - 1),
        HasDerivAt f (deriv g t + 2 * (B : ℂ) * t) t := fun t ht ↦ by
      have hsq : HasDerivAt (fun z : ℂ ↦ (B : ℂ) * z ^ 2) (2 * (B : ℂ) * t) t := by
        have h1 := (hasDerivAt_pow 2 t).const_mul (B : ℂ)
        convert h1 using 1; ring
      exact ((hg_d1 t ht).differentiableAt.hasDerivAt).fun_add hsq
    have hf'_eq : ∀ t ∈ Metric.ball (0 : ℂ) (ρ₁ - 1),
        deriv f t = deriv g t + 2 * (B : ℂ) * t := fun t ht ↦ (hf_d1 t ht).deriv
    have hf'_d0 : HasDerivAt (deriv f) 0 0 := by
      have h1 : HasDerivAt (fun z ↦ deriv g z + 2 * (B : ℂ) * z)
          ((-2 * (B : ℂ)) + 2 * (B : ℂ)) 0 :=
        hg''_zero.fun_add (by simpa using (hasDerivAt_id (0 : ℂ)).const_mul (2 * (B : ℂ)))
      have hzero : (-2 * (B : ℂ)) + 2 * (B : ℂ) = 0 := by ring
      rw [hzero] at h1
      exact h1.congr_of_eventuallyEq (Filter.eventually_of_mem
        (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ₀_pos)) hf'_eq)
    have hf'_0 : deriv f 0 = 0 := by
      rw [hf'_eq 0 (Metric.mem_ball_self hδ₀_pos), hg'_zero]; ring
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hf'_small : ∀ᶠ z : ℂ in 𝓝 0, ‖deriv f z‖ ≤ (ε / 2) * ‖z‖ := by
      have hlim := hf'_d0.tendsto_slope_zero
      rw [hf'_0] at hlim
      have hev := hlim.eventually (Metric.ball_mem_nhds (0 : ℂ) (show 0 < ε / 2 by positivity))
      rw [eventually_nhdsWithin_iff] at hev
      refine hev.mono fun z hz ↦ ?_
      by_cases hz0 : z = 0
      · subst hz0; simp [hf'_0]
      · have hball := hz hz0
        rw [dist_zero_right, smul_eq_mul, zero_add, sub_zero, norm_mul, norm_inv] at hball
        have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
        calc ‖deriv f z‖ = ‖z‖ * (‖z‖⁻¹ * ‖deriv f z‖) := by field_simp [hpos.ne']
          _ ≤ ‖z‖ * (ε / 2) := mul_le_mul_of_nonneg_left hball.le hpos.le
          _ = (ε / 2) * ‖z‖ := mul_comm _ _
    obtain ⟨δ₂, hδ₂_pos, hδ₂_sub⟩ := Metric.mem_nhds_iff.mp hf'_small
    let δ : ℝ := min δ₂ (ρ₁ - 1)
    have hδ_pos : 0 < δ := lt_min hδ₂_pos hδ₀_pos
    have hev_ne : ∀ᶠ t : ℂ in 𝓝[≠] (0 : ℂ), t ≠ 0 := self_mem_nhdsWithin
    have hev_ball : ∀ᶠ t : ℂ in 𝓝 (0 : ℂ), ‖t‖ < δ :=
      Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : ℂ) hδ_pos) fun t ht ↦ by
        rwa [Metric.mem_ball, dist_zero_right] at ht
    have hev_t : ∀ᶠ t : ℂ in 𝓝[≠] 0, t ≠ 0 ∧ ‖t‖ < δ :=
      hev_ne.and (nhdsWithin_le_nhds hev_ball)
    filter_upwards [hev_t] with t ⟨ht0, htδ⟩
    have ht_lt_δ₂ : ‖t‖ < δ₂ := lt_of_lt_of_le htδ (min_le_left _ _)
    have ht_lt_ρ : ‖t‖ < ρ₁ - 1 := lt_of_lt_of_le htδ (min_le_right _ _)
    have hmvt : ‖f t - f 0‖ ≤ ((ε / 2) * ‖t‖) * ‖t - 0‖ := by
      refine (convex_closedBall (0 : ℂ) ‖t‖).norm_image_sub_le_of_norm_deriv_le
        (fun z hz ↦ ?_) (fun z hz ↦ ?_) (Metric.mem_closedBall_self (norm_nonneg _))
        (by simp [Metric.mem_closedBall])
      · rw [Metric.mem_closedBall, dist_zero_right] at hz
        have hz_ball : z ∈ Metric.ball (0 : ℂ) (ρ₁ - 1) := by
          rw [Metric.mem_ball, dist_zero_right]; exact lt_of_le_of_lt hz ht_lt_ρ
        exact (hf_d1 z hz_ball).differentiableAt
      · rw [Metric.mem_closedBall, dist_zero_right] at hz
        have h1 : ‖deriv f z‖ ≤ (ε / 2) * ‖z‖ :=
          hδ₂_sub (by rw [Metric.mem_ball, dist_zero_right]; exact lt_of_le_of_lt hz ht_lt_δ₂)
        exact h1.trans (mul_le_mul_of_nonneg_left hz (by positivity))
    rw [hf0, sub_zero, sub_zero] at hmvt
    have hgt : g t / t ^ 2 - -(B : ℂ) = f t / t ^ 2 := by
      dsimp only [f]; field_simp [pow_ne_zero 2 ht0]; ring
    rw [dist_eq_norm, hgt, norm_div, norm_pow]
    have ht_pos : 0 < ‖t‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr ht0)
    calc ‖f t‖ / ‖t‖ ^ 2 ≤ ((ε / 2) * ‖t‖ * ‖t‖) / ‖t‖ ^ 2 :=
          div_le_div_of_nonneg_right hmvt ht_pos.le
      _ = ε / 2 := by rw [mul_assoc, ← sq]; exact mul_div_cancel_right₀ _ ht_pos.ne'
      _ < ε := half_lt_self hε
  -- Combine Step 2 and Step 4.
  have hcomb := hpert_zero.add hg_lim
  rw [zero_add] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  dsimp only [g]
  have hpi : (fun j ↦ 1 - t * (r j : ℂ) + u t j) = s₀ t + u t := by ext j; simp [s₀]
  have hnum : (∑ i : ι, (l i : ℂ) * ((1 - t * (r i : ℂ) + u t i) -
      multitypeComplexPGF ζ i (fun j ↦ 1 - t * (r j : ℂ) + u t j))) = Ψ (s₀ t + u t) := by
    simp_rw [hpi]; rfl
  rw [hnum]
  field_simp [pow_ne_zero 2 ht]
  ring

end SecondOrderCurvature

/-! ### 3. Analytic continuation of `y(z)` away from `z^d = 1` -/

section AnalyticContinuationOffRoots

private lemma eq_of_norm_tsum_eq_one {p : ℕ → ℝ} (hp_nn : ∀ q, 0 ≤ p q)
    (hp_sum : HasSum p 1) {z : ℂ} (hz : ‖z‖ = 1)
    (hnorm : ‖∑' q : ℕ, (p q : ℂ) * z ^ q‖ = 1) :
    ∀ q₁ q₂ : ℕ, 0 < p q₁ → 0 < p q₂ → z ^ q₁ = z ^ q₂ := by
  set w : ℂ := ∑' q : ℕ, (p q : ℂ) * z ^ q
  have hsum_c : Summable fun q : ℕ ↦ (p q : ℂ) * z ^ q := by
    refine Summable.of_norm_bounded hp_sum.summable fun q ↦ ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hp_nn q), norm_pow, hz, one_pow, mul_one]
  have hsum_re : Summable fun q : ℕ ↦ p q * (starRingEnd ℂ w * z ^ q).re := by
    refine Summable.of_norm_bounded hp_sum.summable fun q ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hp_nn q)]
    have hle : |(starRingEnd ℂ w * z ^ q).re| ≤ 1 := by
      calc |(starRingEnd ℂ w * z ^ q).re| ≤ ‖starRingEnd ℂ w * z ^ q‖ := Complex.abs_re_le_norm _
        _ = 1 := by rw [norm_mul, Complex.norm_conj, hnorm, norm_pow, hz, one_pow, mul_one]
    exact mul_le_of_le_one_right (hp_nn q) hle
  have hre_le : ∀ q : ℕ, (starRingEnd ℂ w * z ^ q).re ≤ 1 := fun q ↦ by
    calc (starRingEnd ℂ w * z ^ q).re ≤ ‖starRingEnd ℂ w * z ^ q‖ := Complex.re_le_norm _
      _ = 1 := by rw [norm_mul, Complex.norm_conj, hnorm, norm_pow, hz, one_pow, mul_one]
  have htsum_re : ∑' q : ℕ, p q * (starRingEnd ℂ w * z ^ q).re = 1 := by
    have h1 : starRingEnd ℂ w * w = ∑' q : ℕ, (p q : ℂ) * (starRingEnd ℂ w * z ^ q) := by
      conv_lhs => enter [2]; dsimp only [w]
      rw [← tsum_mul_left]
      exact tsum_congr fun q ↦ by ring
    have hre := congrArg Complex.re h1
    rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re, hnorm, one_pow] at hre
    have hsum_mul : Summable fun q : ℕ ↦ (p q : ℂ) * (starRingEnd ℂ w * z ^ q) :=
      (hsum_c.mul_left (starRingEnd ℂ w)).congr fun q ↦ by ring
    have h2 : (∑' q : ℕ, (p q : ℂ) * (starRingEnd ℂ w * z ^ q)).re =
        ∑' q : ℕ, p q * (starRingEnd ℂ w * z ^ q).re := by
      change Complex.reCLM (∑' q : ℕ, (p q : ℂ) * (starRingEnd ℂ w * z ^ q)) = _
      rw [Complex.reCLM.map_tsum hsum_mul]
      exact tsum_congr fun q ↦ by simp
    linarith
  have heq_w : ∀ q : ℕ, 0 < p q → z ^ q = w := fun q hpq ↦ by
    have hre_eq : (starRingEnd ℂ w * z ^ q).re = 1 := by
      by_contra hne
      have hlt : (starRingEnd ℂ w * z ^ q).re < 1 := lt_of_le_of_ne (hre_le q) hne
      have hstrict : ∑' k : ℕ, p k * (starRingEnd ℂ w * z ^ k).re < ∑' k : ℕ, p k := by
        refine hsum_re.tsum_lt_tsum (i := q)
          (fun k ↦ mul_le_of_le_one_right (hp_nn k) (hre_le k)) ?_ hp_sum.summable
        nlinarith
      rw [hp_sum.tsum_eq] at hstrict
      linarith
    have hsq : ‖z ^ q - w‖ ^ 2 = 0 := by
      have h1 : ‖z ^ q - w‖ ^ 2 = ‖z ^ q‖ ^ 2 + ‖w‖ ^ 2 - 2 * (starRingEnd ℂ w * z ^ q).re := by
        rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm]
        simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
          Complex.conj_re, Complex.conj_im]
        ring
      rw [h1, norm_pow, hz, one_pow, hnorm, hre_eq]; ring
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
  intro q₁ q₂ h1 h2
  rw [heq_w q₁ h1, heq_w q₂ h2]

/-- **Analytic continuation off $z^d = 1$**: for every $z_0 \in \mathbb{C}$ on the unit circle with
$z_0^d \ne 1$, the weighted progeny generating function $y(z)$ extends holomorphically to an open
neighborhood of $z_0$. -/
theorem exists_analytic_continuation_progenyGenFun_of_pow_ne_one
    {ι : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (ζ : ι → PMF (List ι)) (hnondeg : IsNondegenerateMultitype ζ)
    (hcrit : IsCriticalMultitype ζ) (hirr : IsIrreducibleMultitype ζ)
    (hexp : HasSmallExpMomentsMultitype ζ) (γ : ι → ℕ)
    {d : ℕ}
    (hgen : ∀ i : ι, AddSubgroup.closure
      {z : ℤ | ∃ q₁ q₂ : ℕ, 0 < weightedProgenyProb ζ γ i q₁ ∧
        0 < weightedProgenyProb ζ γ i q₂ ∧ z = (q₁ : ℤ) - (q₂ : ℤ)} =
      AddSubgroup.zmultiples (d : ℤ))
    {z₀ : ℂ} (hz₀_norm : ‖z₀‖ = 1) (hz₀_pow : z₀ ^ d ≠ 1) :
    ∃ F : ℂ → ι → ℂ, (∀ᶠ z in 𝓝 z₀, DifferentiableAt ℂ F z) ∧
      ∀ᶠ z in 𝓝 z₀, ‖z‖ ≤ 1 → F z = fun i ↦ progenyGenFun ζ γ i z := by
  obtain ⟨ρ₀, hρ₀, hsum_exp⟩ := (hasSmallExpMomentsMultitype_iff ζ).mp hexp
  set ρ₁ : ℝ := (1 + ρ₀) / 2
  have hρ₁_gt : 1 < ρ₁ := by dsimp only [ρ₁]; linarith
  have hρ₁_lt : ρ₁ < ρ₀ := by dsimp only [ρ₁]; linarith
  let y : ℂ → ι → ℂ := fun z i ↦ progenyGenFun ζ γ i z
  have hy_norm : ∀ (z : ℂ), ‖z‖ ≤ 1 → ‖y z‖ ≤ 1 := fun z hz ↦
    (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ norm_progenyGenFun_le_one ζ γ i hz
  have hy0_ball : ‖y z₀‖ < ρ₁ := lt_of_le_of_lt (hy_norm z₀ hz₀_norm.le) hρ₁_gt
  let G : ℂ × (ι → ℂ) → (ι → ℂ) := fun p i ↦ p.2 i - p.1 ^ (γ i) * multitypeComplexPGF ζ i p.2
  have hG_diff : ∀ᶠ p : ℂ × (ι → ℂ) in 𝓝 (z₀, y z₀), DifferentiableAt ℂ G p := by
    have hopen : IsOpen {p : ℂ × (ι → ℂ) | ‖p.2‖ < ρ₁} :=
      isOpen_lt (continuous_snd.norm) continuous_const
    filter_upwards [hopen.mem_nhds hy0_ball] with p hp
    rw [differentiableAt_pi]; intro i
    have h1 : DifferentiableAt ℂ (fun q : ℂ × (ι → ℂ) ↦ q.2 i) p :=
      (differentiableAt_pi.mp differentiableAt_snd) i
    have h2 : DifferentiableAt ℂ (fun q : ℂ × (ι → ℂ) ↦ q.1 ^ (γ i)) p :=
      (differentiableAt_fst).pow (γ i)
    have h3 : DifferentiableAt ℂ (fun q : ℂ × (ι → ℂ) ↦ multitypeComplexPGF ζ i q.2) p :=
      (hasFDerivAt_multitypeComplexPGF hρ₁_gt hρ₁_lt hsum_exp i hp).differentiableAt.comp p
        differentiableAt_snd
    exact h1.sub (h2.mul h3)
  -- Compute the partial derivative `L = ∂₂ G (z₀, y z₀) : (ι → ℂ) →L[ℂ] (ι → ℂ)`.
  let DPhi : ι → (ι → ℂ) →L[ℂ] ℂ := fun i ↦
    ∑' w : List ι, ((ζ i w).toReal : ℂ) •
      ∑ k : Fin w.length, (∏ m ∈ Finset.univ.erase k, y z₀ (w.get m)) •
        ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι ↦ ℂ) (w.get k)
  have hDPhi : ∀ i : ι, HasFDerivAt (multitypeComplexPGF ζ i) (DPhi i) (y z₀) :=
    fun i ↦ hasFDerivAt_multitypeComplexPGF hρ₁_gt hρ₁_lt hsum_exp i hy0_ball
  let L : (ι → ℂ) →L[ℂ] (ι → ℂ) :=
    ContinuousLinearMap.pi fun i ↦
      ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι ↦ ℂ) i - (z₀ ^ (γ i)) • DPhi i
  have hL_eq : fderiv ℂ G (z₀, y z₀) ∘L ContinuousLinearMap.inr ℂ ℂ (ι → ℂ) = L := by
    have hfd_G : HasFDerivAt (fun s : ι → ℂ ↦ G (z₀, s)) L (y z₀) := by
      rw [hasFDerivAt_pi]; intro i
      have h1 : HasFDerivAt (fun s : ι → ℂ ↦ s i)
          (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι ↦ ℂ) i) (y z₀) :=
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι ↦ ℂ) i).hasFDerivAt
      simpa [G, L, smul_eq_mul] using h1.fun_sub ((hDPhi i).const_mul (z₀ ^ (γ i)))
    have hcomp : HasFDerivAt (fun s : ι → ℂ ↦ G (z₀, s))
        (fderiv ℂ G (z₀, y z₀) ∘L ContinuousLinearMap.inr ℂ ℂ (ι → ℂ)) (y z₀) := by
      have hG_at : HasFDerivAt G (fderiv ℂ G (z₀, y z₀)) (z₀, y z₀) :=
        hG_diff.self_of_nhds.hasFDerivAt
      have hinr : HasFDerivAt (fun s : ι → ℂ ↦ (z₀, s))
          (ContinuousLinearMap.inr ℂ ℂ (ι → ℂ)) (y z₀) :=
        (hasFDerivAt_const z₀ (y z₀)).prodMk (hasFDerivAt_id (y z₀))
      exact hG_at.comp (y z₀) hinr
    exact hcomp.unique hfd_G
  -- Show `L` is injective, hence invertible on finite-dimensional `ι → ℂ`.
  have hL_inj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    by_contra hv0
    have hv_eq : ∀ i, v i = z₀ ^ (γ i) * DPhi i v := fun i ↦ by
      have hi := congrFun hv i
      simp only [L, ContinuousLinearMap.pi_apply, sub_apply,
        ContinuousLinearMap.proj_apply, smul_apply, smul_eq_mul,
        Pi.zero_apply] at hi
      exact sub_eq_zero.mp hi
    have hsum_DPhi : ∀ i : ι, Summable fun w : List ι ↦ ((ζ i w).toReal : ℂ) •
        ∑ k : Fin w.length, (∏ m ∈ Finset.univ.erase k, y z₀ (w.get m)) •
          ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι ↦ ℂ) (w.get k) := fun i ↦ by
      obtain ⟨C, _, hC⟩ := exists_pow_poly_bound hρ₁_gt hρ₁_lt 1
      refine Summable.of_norm_bounded ((hsum_exp i).mul_left C) fun w ↦ ?_
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg]
      have h1 : ‖∑ k : Fin w.length, (∏ m ∈ Finset.univ.erase k, y z₀ (w.get m)) •
          ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι ↦ ℂ) (w.get k)‖ ≤ (w.length : ℝ) := by
        calc _ ≤ ∑ k : Fin w.length, ‖(∏ m ∈ Finset.univ.erase k, y z₀ (w.get m)) •
                ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι ↦ ℂ) (w.get k)‖ := norm_sum_le _ _
          _ ≤ ∑ _k : Fin w.length, (1 : ℝ) := Finset.sum_le_sum fun k _ ↦ by
              rw [norm_smul, norm_prod]
              have hp : ∏ m ∈ Finset.univ.erase k, ‖y z₀ (w.get m)‖ ≤ 1 := by
                calc _ ≤ ∏ _m ∈ Finset.univ.erase k, (1 : ℝ) :=
                      real_finset_prod_le_prod (fun _ _ ↦ norm_nonneg _) fun m _ ↦
                        norm_progenyGenFun_le_one ζ γ (w.get m) hz₀_norm.le
                  _ = 1 := by simp
              have hpr :
                  ‖ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι ↦ ℂ) (w.get k)‖ ≤ 1 :=
                ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by
                  simpa using norm_le_pi_norm u (w.get k)
              have hnn1 :
                  0 ≤ ‖ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι ↦ ℂ) (w.get k)‖ :=
                norm_nonneg _
              have hnn2 : 0 ≤ ∏ m ∈ Finset.univ.erase k, ‖y z₀ (w.get m)‖ :=
                Finset.prod_nonneg fun m _ ↦ norm_nonneg _
              nlinarith
          _ = (w.length : ℝ) := by simp
      have hpow : (w.length : ℝ) ≤ (w.length : ℝ) * ρ₁ ^ w.length :=
        le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ hρ₁_gt.le)
      have hpoly : (w.length : ℝ) * ρ₁ ^ w.length ≤ C * ρ₀ ^ w.length := by
        simpa [pow_one] using hC w.length
      calc (ζ i w).toReal * _ ≤ (ζ i w).toReal * (C * ρ₀ ^ w.length) :=
            mul_le_mul_of_nonneg_left (h1.trans (hpow.trans hpoly)) ENNReal.toReal_nonneg
        _ = C * ((ζ i w).toReal * ρ₀ ^ w.length) := by ring
    have hDPhi_app : ∀ i : ι, DPhi i v =
        ∑' w : List ι, ((ζ i w).toReal : ℂ) * ∑ k : Fin w.length,
          (∏ m ∈ Finset.univ.erase k, y z₀ (w.get m)) * v (w.get k) := fun i ↦ by
      rw [show DPhi i v = (ContinuousLinearMap.apply ℂ ℂ v) (DPhi i) from rfl,
        (ContinuousLinearMap.apply ℂ ℂ v).map_tsum (hsum_DPhi i)]
      refine tsum_congr fun w ↦ ?_
      simp only [ContinuousLinearMap.apply_apply, smul_apply,
        FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.proj_apply,
        smul_eq_mul]
    set u : ι → ℝ := fun i ↦ ‖v i‖
    have hsum_M : ∀ a b, Summable fun w : List ι ↦ (w.count b : ℝ) * (ζ a w).toReal :=
      ((isCriticalMultitype_iff ζ).mp hcrit).1
    have hM_nn : ∀ a b, 0 ≤ multitypeMeanMatrix ζ a b := fun a b ↦ by
      rw [multitypeMeanMatrix_apply]
      exact tsum_nonneg fun w ↦ mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg
    have hM_irr : (multitypeMeanMatrix ζ).IsIrreducible :=
      hirr.isIrreducible_multitypeMeanMatrix hsum_M
    have hsum_Mu (i : ι) : Summable fun w : List ι ↦
        (ζ i w).toReal * ∑ k : Fin w.length, u (w.get k) := by
      have h1 := hasSum_sum fun j (_ : j ∈ (Finset.univ : Finset ι)) ↦
        (hsum_M i j).hasSum.mul_right (u j)
      refine (h1.congr_fun fun w ↦ ?_).summable
      have hcnt : ∑ k : Fin w.length, u (w.get k) = ∑ j : ι, (w.count j : ℝ) * u j := by
        have hC := sum_fin_get_eq_sum_count w (fun j ↦ (u j : ℂ))
        exact_mod_cast hC
      rw [hcnt, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hMu_eq (i : ι) : (multitypeMeanMatrix ζ *ᵥ u) i =
        ∑' w : List ι, (ζ i w).toReal * ∑ k : Fin w.length, u (w.get k) := by
      have h1 := hasSum_sum fun j (_ : j ∈ (Finset.univ : Finset ι)) ↦
        (hsum_M i j).hasSum.mul_right (u j)
      have h2 : (multitypeMeanMatrix ζ *ᵥ u) i =
          ∑ j : ι, (∑' w : List ι, (w.count j : ℝ) * (ζ i w).toReal) * u j := by
        simp only [Matrix.mulVec, dotProduct, multitypeMeanMatrix_apply]
      rw [h2, ← h1.tsum_eq]
      refine tsum_congr fun w ↦ ?_
      have hcnt : ∑ k : Fin w.length, u (w.get k) = ∑ j : ι, (w.count j : ℝ) * u j := by
        have hC := sum_fin_get_eq_sum_count w (fun j ↦ (u j : ℂ))
        exact_mod_cast hC
      rw [hcnt, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hterm_le : ∀ (i : ι) (w : List ι),
        ‖((ζ i w).toReal : ℂ) * ∑ k : Fin w.length,
          (∏ m ∈ Finset.univ.erase k, y z₀ (w.get m)) * v (w.get k)‖ ≤
        (ζ i w).toReal * ∑ k : Fin w.length, u (w.get k) := fun i w ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg]
      refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      calc ‖∑ k : Fin w.length, (∏ m ∈ Finset.univ.erase k, y z₀ (w.get m)) * v (w.get k)‖
          ≤ ∑ k : Fin w.length, ‖(∏ m ∈ Finset.univ.erase k, y z₀ (w.get m)) * v (w.get k)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ k : Fin w.length, u (w.get k) := Finset.sum_le_sum fun k _ ↦ by
            rw [norm_mul, norm_prod]
            have hp : ∏ m ∈ Finset.univ.erase k, ‖y z₀ (w.get m)‖ ≤ 1 := by
              calc _ ≤ ∏ _m ∈ Finset.univ.erase k, (1 : ℝ) :=
                    real_finset_prod_le_prod (fun _ _ ↦ norm_nonneg _) fun m _ ↦
                      norm_progenyGenFun_le_one ζ γ (w.get m) hz₀_norm.le
                _ = 1 := by simp
            exact mul_le_of_le_one_left (norm_nonneg _) hp
    have hu_le : ∀ i, u i ≤ (multitypeMeanMatrix ζ *ᵥ u) i := fun i ↦ by
      dsimp only [u]
      rw [hv_eq i, norm_mul, norm_pow, hz₀_norm, one_pow, one_mul, hDPhi_app i, hMu_eq i]
      have hsum_norm : Summable fun w : List ι ↦
          ‖((ζ i w).toReal : ℂ) * ∑ k : Fin w.length,
            (∏ m ∈ Finset.univ.erase k, y z₀ (w.get m)) * v (w.get k)‖ :=
        Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (hterm_le i) (hsum_Mu i)
      exact (norm_tsum_le_tsum_norm hsum_norm).trans
        (hsum_norm.tsum_le_tsum (hterm_le i) (hsum_Mu i))
    -- From `u ≤ M u` and `l M = l`, we get `M u = u` and `u > 0` everywhere.
    have hne_i : Nonempty ι := by
      by_contra h; rw [not_nonempty_iff] at h
      exact hv0 (funext fun i ↦ isEmptyElim i)
    obtain ⟨l, hl_pos, _, hlM⟩ := exists_left_perron_vec hne_i hcrit hirr
    have hsum_l_eq : ∑ i : ι, l i * (multitypeMeanMatrix ζ *ᵥ u) i = ∑ i : ι, l i * u i := by
      have h1 : l ⬝ᵥ (multitypeMeanMatrix ζ *ᵥ u) = (l ᵥ* multitypeMeanMatrix ζ) ⬝ᵥ u :=
        Matrix.dotProduct_mulVec l (multitypeMeanMatrix ζ) u
      rw [hlM] at h1; exact h1
    have hu_eq : multitypeMeanMatrix ζ *ᵥ u = u := by
      ext i; by_contra hne
      have hlt : u i < (multitypeMeanMatrix ζ *ᵥ u) i := lt_of_le_of_ne (hu_le i) (Ne.symm hne)
      have hstr : ∑ k : ι, l k * u k < ∑ k : ι, l k * (multitypeMeanMatrix ζ *ᵥ u) k :=
        Finset.sum_lt_sum (fun k _ ↦ mul_le_mul_of_nonneg_left (hu_le k) (hl_pos k).le)
          ⟨i, Finset.mem_univ i, mul_lt_mul_of_pos_left hlt (hl_pos i)⟩
      linarith
    have hu_pos : ∀ i, 0 < u i := by
      obtain ⟨j₀, hj₀⟩ : ∃ j₀, 0 < u j₀ := by
        by_contra hall; push Not at hall
        apply hv0; ext i
        exact norm_eq_zero.mp (le_antisymm (hall i) (norm_nonneg _))
      intro i
      obtain ⟨p, hp, hpos⟩ := (Matrix.isIrreducible_iff_exists_pow_pos hM_nn).mp hM_irr i j₀
      have hpow_eq : (multitypeMeanMatrix ζ ^ p) *ᵥ u = u := by
        clear hpos hp
        induction p with
        | zero => simp
        | succ n ih => rw [pow_succ, ← Matrix.mulVec_mulVec, hu_eq, ih]
      have hpow_nn : ∀ a b, 0 ≤ (multitypeMeanMatrix ζ ^ p) a b := by
        clear hpos hp hpow_eq
        induction p with
        | zero => intro a b; simp [Matrix.one_apply]; split_ifs <;> norm_num
        | succ n ih =>
          intro a b; rw [pow_succ, Matrix.mul_apply]
          exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (ih a k) (hM_nn k b)
      rw [← congrFun hpow_eq i, Matrix.mulVec, dotProduct]
      exact lt_of_lt_of_le (mul_pos hpos hj₀)
        (Finset.single_le_sum (fun k _ ↦ mul_nonneg (hpow_nn i k) (norm_nonneg _))
          (Finset.mem_univ j₀))
    -- Pick a branching word `(i₀, w₀)` with `2 ≤ w₀.length, ζ i₀ w₀ ≠ 0`.
    obtain ⟨⟨i₀, w₀, hw₀_len, hw₀_nz⟩, _⟩ := exists_length_ge_two_and_exists_nil hnondeg hcrit hirr
    let k₀ : Fin w₀.length := ⟨0, by omega⟩
    let m₀ : Fin w₀.length := ⟨1, by omega⟩
    have hm₀_mem : m₀ ∈ Finset.univ.erase k₀ := by simp [k₀, m₀]
    set j₁ : ι := w₀.get m₀
    -- Show `‖y z₀ j₁‖ = 1` (otherwise `u i₀ < (M u) i₀`, contradiction!).
    have hyj1_norm : ‖y z₀ j₁‖ = 1 := by
      by_contra hne1
      have hlt1 : ‖y z₀ j₁‖ < 1 :=
        lt_of_le_of_ne (norm_progenyGenFun_le_one ζ γ j₁ hz₀_norm.le) hne1
      have hprod_lt : ∏ m ∈ Finset.univ.erase k₀, ‖y z₀ (w₀.get m)‖ < 1 := by
        rw [← Finset.mul_prod_erase _ _ hm₀_mem]
        have hrest : ∏ m ∈ (Finset.univ.erase k₀).erase m₀, ‖y z₀ (w₀.get m)‖ ≤ 1 := by
          calc _ ≤ ∏ _m ∈ (Finset.univ.erase k₀).erase m₀, (1 : ℝ) :=
                real_finset_prod_le_prod (fun _ _ ↦ norm_nonneg _) fun m _ ↦
                  norm_progenyGenFun_le_one ζ γ (w₀.get m) hz₀_norm.le
            _ = 1 := by simp
        calc ‖y z₀ j₁‖ * ∏ m ∈ (Finset.univ.erase k₀).erase m₀, ‖y z₀ (w₀.get m)‖
            ≤ ‖y z₀ j₁‖ * 1 := mul_le_mul_of_nonneg_left hrest (norm_nonneg _)
          _ < 1 := by linarith
      have hterm_lt : ‖((ζ i₀ w₀).toReal : ℂ) * ∑ k : Fin w₀.length,
          (∏ m ∈ Finset.univ.erase k, y z₀ (w₀.get m)) * v (w₀.get k)‖ <
          (ζ i₀ w₀).toReal * ∑ k : Fin w₀.length, u (w₀.get k) := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg]
        refine mul_lt_mul_of_pos_left ?_ (ENNReal.toReal_pos hw₀_nz ((ζ i₀).apply_ne_top w₀))
        refine lt_of_le_of_lt (norm_sum_le _ _) (Finset.sum_lt_sum (fun k _ ↦ ?_)
          ⟨k₀, Finset.mem_univ k₀, ?_⟩)
        · rw [norm_mul, norm_prod]
          have hp : ∏ m ∈ Finset.univ.erase k, ‖y z₀ (w₀.get m)‖ ≤ 1 := by
            calc _ ≤ ∏ _m ∈ Finset.univ.erase k, (1 : ℝ) :=
                  real_finset_prod_le_prod (fun _ _ ↦ norm_nonneg _) fun m _ ↦
                    norm_progenyGenFun_le_one ζ γ (w₀.get m) hz₀_norm.le
              _ = 1 := by simp
          exact mul_le_of_le_one_left (norm_nonneg _) hp
        · rw [norm_mul, norm_prod]
          have hu_k0 : 0 < u (w₀.get k₀) := hu_pos (w₀.get k₀)
          dsimp only [u] at hu_k0 ⊢
          nlinarith
      have hsum_norm : Summable fun w : List ι ↦
          ‖((ζ i₀ w).toReal : ℂ) * ∑ k : Fin w.length,
            (∏ m ∈ Finset.univ.erase k, y z₀ (w.get m)) * v (w.get k)‖ :=
        Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (hterm_le i₀) (hsum_Mu i₀)
      have hu_lt : u i₀ < (multitypeMeanMatrix ζ *ᵥ u) i₀ := by
        dsimp only [u]
        rw [hv_eq i₀, norm_mul, norm_pow, hz₀_norm, one_pow, one_mul, hDPhi_app i₀, hMu_eq i₀]
        exact (norm_tsum_le_tsum_norm hsum_norm).trans_lt
          (hsum_norm.tsum_lt_tsum (i := w₀) (hterm_le i₀) hterm_lt (hsum_Mu i₀))
      linarith [congrFun hu_eq i₀]
    -- `‖y z₀ j₁‖ = 1` forces `z₀ ^ q₁ = z₀ ^ q₂` on the support of `p_{j₁}`, hence `z₀ ^ d = 1`.
    have heq_pow := eq_of_norm_tsum_eq_one (weightedProgenyProb_nonneg ζ γ j₁)
      (hasSum_weightedProgenyProb_one ζ hnondeg hcrit hirr γ j₁) hz₀_norm
      (by simpa [y, progenyGenFun_def] using hyj1_norm)
    have hz₀_ne : z₀ ≠ 0 := by intro h; rw [h, norm_zero] at hz₀_norm; norm_num at hz₀_norm
    let H : AddSubgroup ℤ :=
      { carrier := {k : ℤ | z₀ ^ k = 1}
        zero_mem' := by simp
        add_mem' := fun {a b} ha hb ↦ by
          change z₀ ^ (a + b) = 1
          rw [zpow_add₀ hz₀_ne, ha, hb, mul_one]
        neg_mem' := fun {a} ha ↦ by
          change z₀ ^ (-a) = 1
          rw [zpow_neg, ha, inv_one] }
    have hsub : AddSubgroup.zmultiples (d : ℤ) ≤ H := by
      rw [← hgen j₁, AddSubgroup.closure_le]
      rintro k ⟨q₁, q₂, h1, h2, rfl⟩
      change z₀ ^ ((q₁ : ℤ) - (q₂ : ℤ)) = 1
      rw [zpow_sub₀ hz₀_ne, zpow_natCast, zpow_natCast, heq_pow q₁ q₂ h1 h2,
        div_self (pow_ne_zero q₂ hz₀_ne)]
    have hd_mem : (d : ℤ) ∈ H := hsub (AddSubgroup.mem_zmultiples (d : ℤ))
    have hd_eq : z₀ ^ d = 1 := by
      change z₀ ^ (d : ℤ) = 1 at hd_mem
      rwa [zpow_natCast] at hd_mem
    exact hz₀_pow hd_eq
  -- Invertibility of `L` from finite-dimensional injectivity.
  have hL_inv : (fderiv ℂ G (z₀, y z₀) ∘L ContinuousLinearMap.inr ℂ ℂ (ι → ℂ)).IsInvertible := by
    rw [hL_eq]
    have hbij : Function.Bijective L.toLinearMap :=
      LinearMap.injective_iff_surjective.mp hL_inj |> fun hsurj ↦ ⟨hL_inj, hsurj⟩
    let e : (ι → ℂ) ≃ₗ[ℂ] (ι → ℂ) := LinearEquiv.ofBijective L.toLinearMap hbij
    let ec : (ι → ℂ) ≃L[ℂ] (ι → ℂ) := e.toContinuousLinearEquiv
    exact ⟨ec, by ext v; rfl⟩
  -- Apply the joint holomorphic implicit function theorem.
  obtain ⟨ψ, hψ_ana, hψ_val, hψ_sol, hψ_uniq⟩ :=
    TauCeti.exists_jointImplicitFunction_of_eventually_differentiableAt hG_diff hL_inv
  have hG0 : G (z₀, y z₀) = 0 := by
    ext i; simp only [G, Pi.zero_apply]
    exact sub_eq_zero.mpr (progenyGenFun_eq_pow_mul_complexPGF ζ γ i hz₀_norm.le)
  rw [hG0] at hψ_ana hψ_val hψ_sol hψ_uniq
  refine ⟨fun z ↦ ψ (z, 0), ?_, ?_⟩
  · have hcont_pair : ContinuousAt (fun z : ℂ ↦ (z, (0 : ι → ℂ))) z₀ :=
      continuousAt_id.prodMk continuousAt_const
    filter_upwards [hcont_pair.eventually hψ_ana] with z hz
    exact (hz.differentiableAt).comp z (differentiableAt_id.prodMk (differentiableAt_const _))
  · have hy_cwa : ContinuousWithinAt (fun z : ℂ ↦ ((z, y z), (0 : ι → ℂ)))
        (Metric.closedBall (0 : ℂ) 1) z₀ := by
      have hy_on : ContinuousOn y (Metric.closedBall (0 : ℂ) 1) :=
        continuousOn_pi.mpr fun i ↦ continuousOn_progenyGenFun ζ γ i
      have h1 : ContinuousWithinAt y (Metric.closedBall (0 : ℂ) 1) z₀ :=
        hy_on z₀ (by simp [Metric.mem_closedBall, hz₀_norm])
      exact (continuousWithinAt_id.prodMk h1).prodMk continuousWithinAt_const
    have hev_within : ∀ᶠ z : ℂ in 𝓝[Metric.closedBall (0 : ℂ) 1] z₀,
        G (z, y z) = 0 ↔ ψ (z, 0) = y z := hy_cwa.eventually hψ_uniq
    rw [eventually_nhdsWithin_iff] at hev_within
    refine hev_within.mono fun z hz hz_le ↦ ?_
    have hmem : z ∈ Metric.closedBall (0 : ℂ) 1 := by simpa [Metric.mem_closedBall] using hz_le
    have hGz : G (z, y z) = 0 := by
      ext i; simp only [G, Pi.zero_apply]
      exact sub_eq_zero.mpr (progenyGenFun_eq_pow_mul_complexPGF ζ γ i hz_le)
    exact (hz hmem).mp hGz

end AnalyticContinuationOffRoots

end PaperLib
