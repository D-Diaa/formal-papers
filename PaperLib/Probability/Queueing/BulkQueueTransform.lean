module

public import PaperLib.Probability.Queueing.BulkQueueRouche
public import Mathlib.Data.Matrix.Basic

import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Analysis.Analytic.ExtractZeros
import TauCeti.Analysis.Analytic.OfScalars
import TauCeti.Analysis.Analytic.Order
import TauCeti.Analysis.Analytic.TaylorSeries
import TauCeti.Analysis.Analytic.ZeroCount

/-!
# Bulk-Service Queue Transform Formulas, Moments, and Distributional Little's Law

Building on `PaperLib.Probability.Queueing.BulkQueueRouche`, this module proves the closed-form
stationary queue-length distribution, mean, variance, arbitrary-time queue length, Distributional
Little's Law, and waiting-time moments for stationary bulk-service queues:

1. **Polynomial Factorization and Matrix Inversion**:
   - `ProbabilityTheory.bulkQueueLambda`, `ProbabilityTheory.bulkQueueEta`,
     `ProbabilityTheory.bulkQueueTildeEta`, `ProbabilityTheory.bulkQueueNumPoly_eq_factored`,
     `ProbabilityTheory.q_zero_eq_of_roots`, `ProbabilityTheory.q_zero_pos_of_roots`,
     `ProbabilityTheory.det_bulkQueueLambda`, `ProbabilityTheory.q_head_vecMul_lambda`,
     `ProbabilityTheory.q_head_eq_vecMul_inv_lambda`.
2. **Closed-Form Queue-Length Mean and Variance**:
   - `ProbabilityTheory.bulkQueueMeanFormula`, `ProbabilityTheory.bulkQueueVarFormula`,
     `ProbabilityTheory.bulkQueue_mean_and_variance_eq`.
3. **Arbitrary-Time Queue Length, Distributional Little's Law, and Waiting Time**:
   - `ProbabilityTheory.excessPGF`, `ProbabilityTheory.arbTimeMeanFormula`,
     `ProbabilityTheory.arbTimeVarFormula`, `ProbabilityTheory.excessPGF_mean_and_variance`,
     `ProbabilityTheory.distributional_littles_law`,
     `ProbabilityTheory.waitingTime_mean_and_variance_eq`,
     and the concrete $C = 1$ $M/D/1$ witness `ProbabilityTheory.md1_bulkQueue_witness`.

## Main declarations

* `ProbabilityTheory.bulkQueueLambda`, `ProbabilityTheory.bulkQueueEta`,
  `ProbabilityTheory.bulkQueueTildeEta`, `ProbabilityTheory.det_bulkQueueLambda`,
  `ProbabilityTheory.q_zero_eq_of_roots`, `ProbabilityTheory.q_zero_pos_of_roots`,
  `ProbabilityTheory.q_head_vecMul_lambda`, `ProbabilityTheory.q_head_eq_vecMul_inv_lambda`.
* `ProbabilityTheory.bulkQueueMeanFormula`, `ProbabilityTheory.bulkQueueVarFormula`,
  `ProbabilityTheory.bulkQueue_mean_and_variance_eq`.
* `ProbabilityTheory.excessPGF`, `ProbabilityTheory.arbTimeMeanFormula`,
  `ProbabilityTheory.arbTimeVarFormula`, `ProbabilityTheory.excessPGF_mean_and_variance`,
  `ProbabilityTheory.distributional_littles_law`,
  `ProbabilityTheory.waitingTime_mean_and_variance_eq`,
  `ProbabilityTheory.md1_bulkQueue_witness`.
-/

public section

noncomputable section

open Combinatorics.Analytic Complex Filter Finset Matrix MeasureTheory Metric Polynomial
  ProbabilityTheory Topology
open scoped ENNReal NNReal Nat

namespace ProbabilityTheory

/-! ### 1. Polynomial Factorization and Matrix Inversion -/

section FactorizationAndMatrix

/-- Upper-triangular $C \times C$ Toeplitz matrix $\Lambda$ with entries
$\Lambda_{i, j} = s_{C - (j - i)}$ for $i \le j$ and $0$ otherwise. -/
def bulkQueueLambda (C : ℕ) (s : ℕ → ℝ) : Matrix (Fin C) (Fin C) ℝ :=
  Matrix.of fun i j ↦ if i.1 ≤ j.1 then s (C - (j.1 - i.1)) else 0

/-- Definitional unfolding of `ProbabilityTheory.bulkQueueLambda`. -/
lemma bulkQueueLambda_def (C : ℕ) (s : ℕ → ℝ) (i j : Fin C) :
    bulkQueueLambda C s i j = if i.1 ≤ j.1 then s (C - (j.1 - i.1)) else 0 := by rfl

/-- Evaluation of `ProbabilityTheory.bulkQueueLambda` at `(i, j)`. -/
@[simp, grind =]
lemma bulkQueueLambda_apply (C : ℕ) (s : ℕ → ℝ) (i j : Fin C) :
    bulkQueueLambda C s i j = if i.1 ≤ j.1 then s (C - (j.1 - i.1)) else 0 := by rfl

/-- `bulkQueueLambda C s` is upper triangular. -/
lemma isUpperTriangular_bulkQueueLambda (C : ℕ) (s : ℕ → ℝ) :
    (bulkQueueLambda C s).IsUpperTriangular := by
  intro i j hij
  have hnot : ¬ i.1 ≤ j.1 := not_le.mpr hij
  simp [hnot]

/-- Determinant of `bulkQueueLambda C s` equals `(s C) ^ C`. -/
@[simp, grind =]
lemma det_bulkQueueLambda (C : ℕ) (s : ℕ → ℝ) :
    (bulkQueueLambda C s).det = (s C) ^ C := by
  rw [Matrix.det_of_isUpperTriangular (isUpperTriangular_bulkQueueLambda C s)]
  simp

/-- Reciprocal-root polynomial $\prod_{i=0}^{C-1} (1 - z / z^*_i) \in \mathbb{C}[X]$. -/
def bulkQueueEtaPoly {C : ℕ} (roots : Fin C → ℂ) : ℂ[X] :=
  ∏ i : Fin C, (1 - Polynomial.C (roots i)⁻¹ * Polynomial.X)

/-- Definitional unfolding of `ProbabilityTheory.bulkQueueEtaPoly`. -/
lemma bulkQueueEtaPoly_def {C : ℕ} (roots : Fin C → ℂ) :
    bulkQueueEtaPoly roots = ∏ i : Fin C, (1 - Polynomial.C (roots i)⁻¹ * Polynomial.X) := by rfl

/-- Coefficient $\eta_j$ of $z^j$ in $\prod_{i=0}^{C-1} (1 - z / z^*_i)$. -/
def bulkQueueEta {C : ℕ} (roots : Fin C → ℂ) (j : ℕ) : ℂ :=
  (bulkQueueEtaPoly roots).coeff j

/-- Definitional unfolding of `ProbabilityTheory.bulkQueueEta`. -/
lemma bulkQueueEta_def {C : ℕ} (roots : Fin C → ℂ) (j : ℕ) :
    bulkQueueEta roots j = (bulkQueueEtaPoly roots).coeff j := by rfl

/-- Constant coefficient $\eta_0 = 1$. -/
@[simp, grind =]
lemma bulkQueueEta_zero {C : ℕ} (roots : Fin C → ℂ) : bulkQueueEta roots 0 = 1 := by
  rw [bulkQueueEta_def, bulkQueueEtaPoly_def, Polynomial.coeff_zero_eq_eval_zero,
    ← Polynomial.coe_evalRingHom, map_prod]
  simp

/-- Scaled coefficient vector $\tilde{\eta}_j = s_C q_0 \eta_j$ for $j \in \mathrm{Fin}\, C$. -/
def bulkQueueTildeEta {C : ℕ} (s q : ℕ → ℝ) (roots : Fin C → ℂ) (j : Fin C) : ℂ :=
  (s C : ℂ) * (q 0 : ℂ) * bulkQueueEta roots j.1

/-- Definitional unfolding of `ProbabilityTheory.bulkQueueTildeEta`. -/
lemma bulkQueueTildeEta_def {C : ℕ} (s q : ℕ → ℝ) (roots : Fin C → ℂ) (j : Fin C) :
    bulkQueueTildeEta s q roots j = (s C : ℂ) * (q 0 : ℂ) * bulkQueueEta roots j.1 := by rfl

/-- Coefficient of $X^k$ ($k < C$) in `bulkQueueNumPoly C s q` equals
$-\sum_{j=0}^{k} q_j s_{C - (k - j)}$. -/
lemma coeff_bulkQueueNumPoly_of_lt {C : ℕ} (s q : ℕ → ℝ) {k : ℕ} (hk : k < C) :
    (bulkQueueNumPoly C s q).coeff k =
      -∑ j ∈ Finset.range (k + 1), (q j : ℂ) * (s (C - (k - j)) : ℂ) := by
  rw [bulkQueueNumPoly_def, ← Polynomial.lcoeff_apply, map_sum]
  simp_rw [Polynomial.lcoeff_apply]
  have hterm (u : ℕ) (hu : u ∈ Finset.range (C + 1)) :
      (Polynomial.C (s u : ℂ) * ∑ i ∈ Finset.range (u + 1),
        Polynomial.C (q i : ℂ) * (Polynomial.X ^ C - Polynomial.X ^ (C - u + i))).coeff k =
        if C - k ≤ u then -((q (u - (C - k)) : ℂ) * (s u : ℂ)) else 0 := by
    rw [Polynomial.coeff_C_mul, ← Polynomial.lcoeff_apply, map_sum]
    simp_rw [Polynomial.lcoeff_apply]
    have hu_le : u ≤ C := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
    have hinner : ∀ i ∈ Finset.range (u + 1),
        (Polynomial.C (q i : ℂ) * (Polynomial.X ^ C - Polynomial.X ^ (C - u + i))).coeff k =
          if C - u + i = k then -(q i : ℂ) else 0 := fun i _ ↦ by
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
        Polynomial.coeff_X_pow]
      have hne : ¬ k = C := hk.ne
      simp only [hne, ↓reduceIte, zero_sub]
      by_cases h : C - u + i = k
      · simp [h]
      · simp [h, Ne.symm h]
    rw [Finset.sum_congr rfl hinner]
    split_ifs with hCu
    · rw [Finset.sum_eq_single (u - (C - k))]
      · have hidx : C - u + (u - (C - k)) = k := by omega
        simp only [hidx, ↓reduceIte]; ring
      · intro i _ hi
        have hne : ¬ C - u + i = k := by omega
        simp [hne]
      · intro hmem; exfalso; exact hmem (Finset.mem_range.mpr (by omega))
    · rw [Finset.sum_eq_zero, mul_zero]
      intro i _
      have hne : ¬ C - u + i = k := by omega
      simp [hne]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, ← Finset.sum_neg_distrib]
  refine Finset.sum_bij (fun u _ ↦ u - (C - k)) (fun u hu ↦ ?_) (fun u₁ hu₁ u₂ hu₂ h ↦ ?_)
    (fun j hj ↦ ?_) (fun u hu ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_range] at hu ⊢; omega
  · simp only [Finset.mem_filter, Finset.mem_range] at hu₁ hu₂; omega
  · refine ⟨C - k + j, ?_, by omega⟩
    simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢; omega
  · simp only [Finset.mem_filter, Finset.mem_range] at hu
    have hidx : C - (k - (u - (C - k))) = u := by omega
    rw [hidx]

/-- Helper: splitting a `Fin C` product into index `0` and `Fin (C - 1)` shifted by `1`. -/
private lemma prod_fin_split {α : Type*} [CommMonoid α] {C : ℕ} (hC : 1 ≤ C) (f : Fin C → α) :
    (∏ i : Fin C, f i) = f ⟨0, hC⟩ * ∏ i : Fin (C - 1), f ⟨i.1 + 1, by omega⟩ := by
  rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ (⟨0, hC⟩ : Fin C))]
  congr 1
  refine Finset.prod_bij (fun i hi ↦ ⟨i.1 - 1, by
      have hi0 : i.1 ≠ 0 := fun h0' ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h0')
      omega⟩) (fun _ _ ↦ Finset.mem_univ _)
    (fun a ha b hb h ↦ ?_) (fun j _ ↦ ⟨⟨j.1 + 1, by omega⟩, by simp [Fin.ext_iff],
      Fin.ext (by simp)⟩) (fun i hi ↦ ?_)
  · have ha0 : a.1 ≠ 0 := fun h0' ↦ (Finset.mem_erase.mp ha).1 (Fin.ext h0')
    have hb0 : b.1 ≠ 0 := fun h0' ↦ (Finset.mem_erase.mp hb).1 (Fin.ext h0')
    have hval := congrArg Fin.val h
    dsimp at hval
    exact Fin.ext (by omega)
  · have hi0 : i.1 ≠ 0 := fun h0' ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h0')
    have hidx : (⟨i.1 - 1 + 1, by omega⟩ : Fin C) = i := Fin.ext (by dsimp; omega)
    rw [hidx]

/-- Polynomial factorization identity: if `∏ i, (X - C (roots i))` divides `bulkQueueNumPoly C s q`,
`roots 0 = 1`, `∀ i ≠ 0, roots i ≠ 1`, and `bulkQueueNumPoly` has derivative `Δ` at `1`, then
`bulkQueueNumPoly` equals the normalized linear-factor product. -/
theorem bulkQueueNumPoly_eq_factored {C : ℕ} (hC : 1 ≤ C) (s q : ℕ → ℝ) (roots : Fin C → ℂ)
    (h0 : roots ⟨0, hC⟩ = 1) (hne1 : ∀ i : Fin C, i.1 ≠ 0 → roots i ≠ 1)
    (hdvd : (∏ i : Fin C, (Polynomial.X - Polynomial.C (roots i))) ∣ bulkQueueNumPoly C s q)
    {Δ : ℝ} (hderiv : (bulkQueueNumPoly C s q).derivative.eval 1 = (Δ : ℂ)) :
    bulkQueueNumPoly C s q =
      Polynomial.C ((Δ : ℂ) / ∏ i : Fin (C - 1), (1 - roots ⟨i.1 + 1, by omega⟩)) *
        ∏ i : Fin C, (Polynomial.X - Polynomial.C (roots i)) := by
  set P := ∏ i : Fin C, (Polynomial.X - Polynomial.C (roots i))
  have hP_monic : P.Monic := Polynomial.monic_prod_of_monic _ _ fun i _ ↦ Polynomial.monic_X_sub_C _
  have hP_deg : P.natDegree = C := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ ↦ Polynomial.monic_X_sub_C _]
    simp
  obtain ⟨c_poly, hc_eq⟩ := hdvd
  have hc_deg : c_poly.natDegree = 0 := by
    by_cases hc0 : c_poly = 0
    · simp [hc0]
    · have hmul_deg : (P * c_poly).natDegree = P.natDegree + c_poly.natDegree :=
        hP_monic.natDegree_mul' hc0
      have hle := natDegree_bulkQueueNumPoly_le C s q
      rw [hc_eq, hmul_deg, hP_deg] at hle
      omega
  set c := c_poly.coeff 0
  have hc_const : c_poly = Polynomial.C c := Polynomial.eq_C_of_natDegree_eq_zero hc_deg
  rw [hc_const, mul_comm] at hc_eq
  have hP_split : P = (Polynomial.X - 1) *
      ∏ i : Fin (C - 1), (Polynomial.X - Polynomial.C (roots ⟨i.1 + 1, by omega⟩)) := by
    rw [show P = (Polynomial.X - Polynomial.C (roots ⟨0, hC⟩)) *
        ∏ i : Fin (C - 1), (Polynomial.X - Polynomial.C (roots ⟨i.1 + 1, by omega⟩)) from
      prod_fin_split hC (fun i ↦ Polynomial.X - Polynomial.C (roots i)), h0, map_one]
  set Q₁ := ∏ i : Fin (C - 1), (Polynomial.X - Polynomial.C (roots ⟨i.1 + 1, by omega⟩))
  have hQ₁_eval : Q₁.eval 1 = ∏ i : Fin (C - 1), (1 - roots ⟨i.1 + 1, by omega⟩) := by
    rw [← Polynomial.coe_evalRingHom, map_prod]
    exact Finset.prod_congr rfl fun i _ ↦ by simp
  have hQ₁_ne : Q₁.eval 1 ≠ 0 := by
    rw [hQ₁_eval, Finset.prod_ne_zero_iff]
    intro i _
    exact sub_ne_zero.mpr (hne1 ⟨i.1 + 1, by omega⟩ (Nat.succ_ne_zero i.1)).symm
  have hP'_eval : P.derivative.eval 1 = Q₁.eval 1 := by
    rw [hP_split, Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
      Polynomial.derivative_one, sub_zero, one_mul, Polynomial.eval_add, Polynomial.eval_mul]
    simp
  have hc_val : c * Q₁.eval 1 = (Δ : ℂ) := by
    rw [← hderiv, hc_eq, Polynomial.derivative_C_mul, Polynomial.eval_mul, Polynomial.eval_C,
      hP'_eval]
  have hc_eq_div : c = (Δ : ℂ) / ∏ i : Fin (C - 1), (1 - roots ⟨i.1 + 1, by omega⟩) := by
    rw [← hQ₁_eval, eq_div_iff hQ₁_ne]
    exact hc_val
  rw [hc_eq, hc_eq_div]

/-- Closed-form formula for the idle probability $q_0$ from the $C - 1$ non-unit roots
$z^*_1, \dots, z^*_{C-1}$. -/
theorem q_zero_eq_of_roots {C : ℕ} (hC : 1 ≤ C) (s q : ℕ → ℝ) (hsC : s C ≠ 0)
    (roots : Fin C → ℂ) (h0 : roots ⟨0, hC⟩ = 1) (hne1 : ∀ i : Fin C, i.1 ≠ 0 → roots i ≠ 1)
    (hdvd : (∏ i : Fin C, (Polynomial.X - Polynomial.C (roots i))) ∣ bulkQueueNumPoly C s q)
    {Δ : ℝ} (hderiv : (bulkQueueNumPoly C s q).derivative.eval 1 = (Δ : ℂ)) :
    (q 0 : ℂ) = (1 / (s C : ℂ)) * (Δ : ℂ) *
      ∏ i : Fin (C - 1), (roots ⟨i.1 + 1, by omega⟩ / (roots ⟨i.1 + 1, by omega⟩ - 1)) := by
  have hfac := bulkQueueNumPoly_eq_factored hC s q roots h0 hne1 hdvd hderiv
  have hev0 := congrArg (Polynomial.eval 0) hfac
  rw [eval_bulkQueueNumPoly, bulkQueueNum_zero hC, Polynomial.eval_mul, Polynomial.eval_C,
    ← Polynomial.coe_evalRingHom, map_prod] at hev0
  have hprod0 : (∏ i : Fin C, Polynomial.evalRingHom 0 (Polynomial.X - Polynomial.C (roots i))) =
      (-1 : ℂ) * ∏ i : Fin (C - 1), (-roots ⟨i.1 + 1, by omega⟩) := by
    rw [prod_fin_split hC]
    simp [h0]
  rw [hprod0] at hev0
  have hratio : (∏ i : Fin (C - 1), (-roots ⟨i.1 + 1, by omega⟩)) /
      (∏ i : Fin (C - 1), (1 - roots ⟨i.1 + 1, by omega⟩)) =
      ∏ i : Fin (C - 1), (roots ⟨i.1 + 1, by omega⟩ / (roots ⟨i.1 + 1, by omega⟩ - 1)) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hne : roots ⟨i.1 + 1, by omega⟩ - 1 ≠ 0 :=
      sub_ne_zero.mpr (hne1 ⟨i.1 + 1, by omega⟩ (Nat.succ_ne_zero i.1))
    have hne' : 1 - roots ⟨i.1 + 1, by omega⟩ ≠ 0 :=
      sub_ne_zero.mpr (hne1 ⟨i.1 + 1, by omega⟩ (Nat.succ_ne_zero i.1)).symm
    field_simp; ring
  have hsC' : (s C : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsC
  have hneg : -(s C : ℂ) * (q 0 : ℂ) =
      -((Δ : ℂ) * ∏ i : Fin (C - 1),
        (roots ⟨i.1 + 1, by omega⟩ / (roots ⟨i.1 + 1, by omega⟩ - 1))) := by
    rw [hev0, ← hratio]; ring
  have hpos : (s C : ℂ) * (q 0 : ℂ) = (Δ : ℂ) *
      ∏ i : Fin (C - 1), (roots ⟨i.1 + 1, by omega⟩ / (roots ⟨i.1 + 1, by omega⟩ - 1)) := by
    linear_combination -hneg
  calc (q 0 : ℂ) = (1 / (s C : ℂ)) * ((s C : ℂ) * (q 0 : ℂ)) := by field_simp
    _ = _ := by rw [hpos]; ring

/-- For any conjugation-invariant multiset of complex numbers whose real elements are strictly
negative, the product $\prod_{z \in M} \frac{z}{z - 1}$ is real and strictly positive. -/
theorem prod_div_sub_one_pos_of_conj_symm (M : Multiset ℂ)
    (hconj : M.map star = M) (hreal : ∀ z ∈ M, z.im = 0 → z.re < 0) :
    ∃ r : ℝ, 0 < r ∧ (M.map fun z ↦ z / (z - 1)).prod = (r : ℂ) := by
  classical
  induction hcard : M.card using Nat.strong_induction_on generalizing M with
  | _ n ih =>
    by_cases hM0 : M = 0
    · subst hM0; exact ⟨1, zero_lt_one, by simp⟩
    obtain ⟨w, hw⟩ := Multiset.exists_mem_of_ne_zero hM0
    by_cases him : w.im = 0
    · have hw_re : w.re < 0 := hreal w hw him
      have hw_eq : w = (w.re : ℂ) := Complex.ext rfl (by simp [him])
      have hfactor : w / (w - 1) = ((w.re / (w.re - 1) : ℝ) : ℂ) := by
        rw [hw_eq]; push_cast; rfl
      have hf_pos : 0 < w.re / (w.re - 1) := div_pos_of_neg_of_neg hw_re (by linarith)
      set M' := M.erase w
      have hM : M = w ::ₘ M' := (Multiset.cons_erase hw).symm
      have hcard' : M'.card < n := by rw [← hcard, hM]; simp
      have hconj' : M'.map star = M' := by
        have hsw : star w = w := by rw [hw_eq]; simp
        have heq := hconj
        rw [hM, Multiset.map_cons, hsw] at heq
        exact (Multiset.cons_inj_right w).mp heq
      obtain ⟨r', hr'_pos, hr'_eq⟩ := ih M'.card hcard' M' hconj'
        (fun z hz ↦ hreal z (Multiset.mem_of_mem_erase hz)) rfl
      refine ⟨(w.re / (w.re - 1)) * r', mul_pos hf_pos hr'_pos, ?_⟩
      rw [hM, Multiset.map_cons, Multiset.prod_cons, hfactor, hr'_eq, Complex.ofReal_mul]
    · have hw_ne : star w ≠ w := fun h ↦ him <| by
        have := congrArg Complex.im h
        simp only [Complex.star_def, Complex.conj_im] at this
        linarith
      have hsw_mem : star w ∈ M := by rw [← hconj]; exact Multiset.mem_map_of_mem star hw
      set M₁ := M.erase w
      have hsw_mem1 : star w ∈ M₁ := (Multiset.mem_erase_of_ne hw_ne).mpr hsw_mem
      set M' := M₁.erase (star w)
      have hM : M = w ::ₘ star w ::ₘ M' := by
        rw [Multiset.cons_erase hsw_mem1, Multiset.cons_erase hw]
      have hcard' : M'.card < n := by rw [← hcard, hM]; simp
      have hconj' : M'.map star = M' := by
        have heq := hconj
        rw [hM, Multiset.map_cons, Multiset.map_cons, star_star, Multiset.cons_swap] at heq
        exact (Multiset.cons_inj_right (star w)).mp ((Multiset.cons_inj_right w).mp heq)
      obtain ⟨r', hr'_pos, hr'_eq⟩ := ih M'.card hcard' M' hconj'
        (fun z hz ↦ hreal z (Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase hz))) rfl
      have hw0 : w ≠ 0 := fun h ↦ him (by simp [h])
      have hw1 : w - 1 ≠ 0 := fun h ↦ him (by
        have := congrArg Complex.im (sub_eq_zero.mp h); simpa using this)
      have hpair : (w / (w - 1)) * (star w / (star w - 1)) =
          ((‖w / (w - 1)‖ ^ 2 : ℝ) : ℂ) := by
        have hconj_div : star w / (star w - 1) = star (w / (w - 1)) := by simp [star_div₀]
        rw [hconj_div]
        simpa [Complex.ofReal_pow] using Complex.mul_conj' (w / (w - 1))
      have hpair_pos : 0 < ‖w / (w - 1)‖ ^ 2 :=
        sq_pos_of_pos (norm_pos_iff.mpr (div_ne_zero hw0 hw1))
      refine ⟨‖w / (w - 1)‖ ^ 2 * r', mul_pos hpair_pos hr'_pos, ?_⟩
      rw [hM, Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons,
        ← mul_assoc, hpair, hr'_eq, Complex.ofReal_mul]

/-- Positivity of $q_0$: when $0 < s_C$, $0 < \Delta$, and the non-unit roots are
conjugation-invariant with all real non-unit roots strictly negative, then $0 < q_0$. -/
theorem q_zero_pos_of_roots {C : ℕ} (hC : 1 ≤ C) (s q : ℕ → ℝ) (hsC : 0 < s C)
    (roots : Fin C → ℂ) (h0 : roots ⟨0, hC⟩ = 1) (hne1 : ∀ i : Fin C, i.1 ≠ 0 → roots i ≠ 1)
    (hdvd : (∏ i : Fin C, (Polynomial.X - Polynomial.C (roots i))) ∣ bulkQueueNumPoly C s q)
    {Δ : ℝ} (hΔ : 0 < Δ) (hderiv : (bulkQueueNumPoly C s q).derivative.eval 1 = (Δ : ℂ))
    (hconj : (Finset.univ.val.map fun i : Fin (C - 1) ↦ roots ⟨i.1 + 1, by omega⟩).map star =
      Finset.univ.val.map fun i : Fin (C - 1) ↦ roots ⟨i.1 + 1, by omega⟩)
    (hreal : ∀ i : Fin (C - 1), (roots ⟨i.1 + 1, by omega⟩).im = 0 →
      (roots ⟨i.1 + 1, by omega⟩).re < 0) :
    0 < q 0 := by
  have hq0 := q_zero_eq_of_roots hC s q hsC.ne' roots h0 hne1 hdvd hderiv
  set M : Multiset ℂ := Finset.univ.val.map fun i : Fin (C - 1) ↦ roots ⟨i.1 + 1, by omega⟩
  have hM_real : ∀ z ∈ M, z.im = 0 → z.re < 0 := by
    intro z hz him
    obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hz
    exact hreal i him
  obtain ⟨r, hr_pos, hr_eq⟩ := prod_div_sub_one_pos_of_conj_symm M hconj hM_real
  have hprod_eq : (∏ i : Fin (C - 1),
      (roots ⟨i.1 + 1, by omega⟩ / (roots ⟨i.1 + 1, by omega⟩ - 1))) = (r : ℂ) := by
    rw [← hr_eq, Finset.prod_eq_multiset_prod, Multiset.map_map]
    rfl
  rw [hprod_eq] at hq0
  have hre := congrArg Complex.re hq0
  have hval : q 0 = (1 / s C) * Δ * r := by
    simpa [← Complex.ofReal_div, ← Complex.ofReal_mul] using hre
  rw [hval]
  positivity

/-- Coefficient matching $q_{0:C-1} \Lambda = \tilde{\eta}$ whenever $s_C \neq 0$ and all roots
are nonzero. -/
theorem q_head_vecMul_lambda {C : ℕ} (hC : 1 ≤ C) (s q : ℕ → ℝ) (hsC : s C ≠ 0)
    (roots : Fin C → ℂ) (h0 : roots ⟨0, hC⟩ = 1) (hne1 : ∀ i : Fin C, i.1 ≠ 0 → roots i ≠ 1)
    (hne0 : ∀ i : Fin C, roots i ≠ 0)
    (hdvd : (∏ i : Fin C, (Polynomial.X - Polynomial.C (roots i))) ∣ bulkQueueNumPoly C s q)
    {Δ : ℝ} (hderiv : (bulkQueueNumPoly C s q).derivative.eval 1 = (Δ : ℂ)) :
    (fun i : Fin C ↦ (q i.1 : ℂ)) ᵥ* (bulkQueueLambda C s).map (Complex.ofReal) =
      bulkQueueTildeEta s q roots := by
  have hfac := bulkQueueNumPoly_eq_factored hC s q roots h0 hne1 hdvd hderiv
  have hq0 := q_zero_eq_of_roots hC s q hsC roots h0 hne1 hdvd hderiv
  have hpoly_eta : bulkQueueNumPoly C s q =
      Polynomial.C (-(s C : ℂ) * (q 0 : ℂ)) * bulkQueueEtaPoly roots := by
    rw [hfac, bulkQueueEtaPoly_def]
    have hprod_eq : (∏ i : Fin C, (Polynomial.X - Polynomial.C (roots i))) =
        Polynomial.C (∏ i : Fin C, (-roots i)) *
          ∏ i : Fin C, (1 - Polynomial.C (roots i)⁻¹ * Polynomial.X) := by
      rw [map_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hi0 := hne0 i
      rw [mul_sub, mul_one, ← mul_assoc, ← map_mul, neg_mul, mul_inv_cancel₀ hi0]
      simp only [map_neg, map_one]
      ring
    rw [hprod_eq, ← mul_assoc, ← map_mul]
    congr 2
    have hprod_split : (∏ i : Fin C, (-roots i)) =
        (-1 : ℂ) * ∏ i : Fin (C - 1), (-roots ⟨i.1 + 1, by omega⟩) := by
      rw [prod_fin_split hC (fun i ↦ -roots i), h0]
    have hratio : (∏ i : Fin (C - 1), (-roots ⟨i.1 + 1, by omega⟩)) /
        (∏ i : Fin (C - 1), (1 - roots ⟨i.1 + 1, by omega⟩)) =
        ∏ i : Fin (C - 1), (roots ⟨i.1 + 1, by omega⟩ / (roots ⟨i.1 + 1, by omega⟩ - 1)) := by
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hne : roots ⟨i.1 + 1, by omega⟩ - 1 ≠ 0 :=
        sub_ne_zero.mpr (hne1 ⟨i.1 + 1, by omega⟩ (Nat.succ_ne_zero i.1))
      have hne' : 1 - roots ⟨i.1 + 1, by omega⟩ ≠ 0 :=
        sub_ne_zero.mpr (hne1 ⟨i.1 + 1, by omega⟩ (Nat.succ_ne_zero i.1)).symm
      field_simp; ring
    have hsC' : (s C : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsC
    rw [hq0, hprod_split]
    have hprod_ne : (∏ i : Fin (C - 1), (1 - roots ⟨i.1 + 1, by omega⟩)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦
        sub_ne_zero.mpr (hne1 ⟨i.1 + 1, by omega⟩ (Nat.succ_ne_zero i.1)).symm
    calc (Δ : ℂ) / (∏ i : Fin (C - 1), (1 - roots ⟨i.1 + 1, by omega⟩)) *
          ((-1 : ℂ) * ∏ i : Fin (C - 1), (-roots ⟨i.1 + 1, by omega⟩))
        = -(Δ : ℂ) * ((∏ i : Fin (C - 1), (-roots ⟨i.1 + 1, by omega⟩)) /
            ∏ i : Fin (C - 1), (1 - roots ⟨i.1 + 1, by omega⟩)) := by
          field_simp [hprod_ne]
      _ = -(Δ : ℂ) * ∏ i : Fin (C - 1),
            (roots ⟨i.1 + 1, by omega⟩ / (roots ⟨i.1 + 1, by omega⟩ - 1)) := by rw [hratio]
      _ = -(s C : ℂ) * (1 / (s C : ℂ) * (Δ : ℂ) *
            ∏ i : Fin (C - 1),
              (roots ⟨i.1 + 1, by omega⟩ / (roots ⟨i.1 + 1, by omega⟩ - 1))) := by
          field_simp [hsC']
  ext j
  have hcoeff := congrArg (fun p : ℂ[X] ↦ p.coeff j.1) hpoly_eta
  rw [coeff_bulkQueueNumPoly_of_lt s q j.2, Polynomial.coeff_C_mul] at hcoeff
  have hsum : ∑ i ∈ Finset.range (j.1 + 1), (q i : ℂ) * (s (C - (j.1 - i)) : ℂ) =
      (s C : ℂ) * (q 0 : ℂ) * bulkQueueEta roots j.1 := by
    rw [bulkQueueEta_def]
    linear_combination -hcoeff
  rw [bulkQueueTildeEta_def, ← hsum, Matrix.vecMul, dotProduct]
  have hmap (i : Fin C) :
      (q i.1 : ℂ) * ((bulkQueueLambda C s).map Complex.ofReal) i j =
        if i.1 ≤ j.1 then (q i.1 : ℂ) * (s (C - (j.1 - i.1)) : ℂ) else 0 := by
    simp only [Matrix.map_apply, bulkQueueLambda_apply]
    split_ifs <;> simp
  simp_rw [hmap]
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun i _ ↦ i.1) (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext h)
    (fun m hm ↦ ⟨⟨m, lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)) j.2⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)⟩,
      rfl⟩)
    (fun _ _ ↦ rfl)
  simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢; omega

/-- Triangular matrix inversion $q_{0:C-1} = \tilde{\eta} \Lambda^{-1}$ when $s_C \neq 0$. -/
theorem q_head_eq_vecMul_inv_lambda {C : ℕ} (hC : 1 ≤ C) (s q : ℕ → ℝ) (hsC : s C ≠ 0)
    (roots : Fin C → ℂ) (h0 : roots ⟨0, hC⟩ = 1) (hne1 : ∀ i : Fin C, i.1 ≠ 0 → roots i ≠ 1)
    (hne0 : ∀ i : Fin C, roots i ≠ 0)
    (hdvd : (∏ i : Fin C, (Polynomial.X - Polynomial.C (roots i))) ∣ bulkQueueNumPoly C s q)
    {Δ : ℝ} (hderiv : (bulkQueueNumPoly C s q).derivative.eval 1 = (Δ : ℂ)) :
    (fun i : Fin C ↦ (q i.1 : ℂ)) =
      bulkQueueTildeEta s q roots ᵥ* ((bulkQueueLambda C s)⁻¹).map Complex.ofReal := by
  have hdet : IsUnit (bulkQueueLambda C s).det := by
    rw [det_bulkQueueLambda]; exact isUnit_iff_ne_zero.mpr (pow_ne_zero C hsC)
  have hmul : (bulkQueueLambda C s).map Complex.ofReal *
      ((bulkQueueLambda C s)⁻¹).map Complex.ofReal = 1 := by
    change (bulkQueueLambda C s).map Complex.ofRealHom *
      ((bulkQueueLambda C s)⁻¹).map Complex.ofRealHom = 1
    rw [← Matrix.map_mul, Matrix.mul_nonsing_inv _ hdet,
      Matrix.map_one Complex.ofRealHom (map_zero _) (map_one _)]
  rw [← q_head_vecMul_lambda hC s q hsC roots h0 hne1 hne0 hdvd hderiv, Matrix.vecMul_vecMul,
    hmul, Matrix.vecMul_one]

end FactorizationAndMatrix

/-! ### 2. Closed-Form Queue-Length Mean and Variance -/

section QueueLengthMoments

/-- Closed-form bulk-service queue mean formula. -/
def bulkQueueMeanFormula (C : ℕ) (mS vS mY vY : ℝ) (nonUnitRoots : Fin (C - 1) → ℂ) : ℂ :=
  (((vS + vY + (mS - mY) * (1 + 2 * (mS - (C : ℝ))) - (mS - mY) ^ 2) / (2 * (mS - mY)) : ℝ) : ℂ) +
    ∑ i : Fin (C - 1), (1 : ℂ) / (1 - nonUnitRoots i)

/-- Definitional unfolding of `ProbabilityTheory.bulkQueueMeanFormula`. -/
lemma bulkQueueMeanFormula_def (C : ℕ) (mS vS mY vY : ℝ) (nonUnitRoots : Fin (C - 1) → ℂ) :
    bulkQueueMeanFormula C mS vS mY vY nonUnitRoots =
      (((vS + vY + (mS - mY) * (1 + 2 * (mS - (C : ℝ))) - (mS - mY) ^ 2) /
        (2 * (mS - mY)) : ℝ) : ℂ) +
      ∑ i : Fin (C - 1), (1 : ℂ) / (1 - nonUnitRoots i) := by rfl

/-- Closed-form bulk-service queue variance formula. -/
def bulkQueueVarFormula (C : ℕ) (mS vS k3S mY vY k3Y : ℝ) (nonUnitRoots : Fin (C - 1) → ℂ) : ℂ :=
  (((-4 * (k3S - k3Y) * (mS - mY) + 3 * (vS + vY) ^ 2 -
      (6 * (vS - vY) - 1) * (mS - mY) ^ 2 - (mS - mY) ^ 4) / (12 * (mS - mY) ^ 2) : ℝ) : ℂ) -
    ∑ i : Fin (C - 1), nonUnitRoots i / (1 - nonUnitRoots i) ^ 2

/-- Definitional unfolding of `ProbabilityTheory.bulkQueueVarFormula`. -/
lemma bulkQueueVarFormula_def (C : ℕ) (mS vS k3S mY vY k3Y : ℝ)
    (nonUnitRoots : Fin (C - 1) → ℂ) :
    bulkQueueVarFormula C mS vS k3S mY vY k3Y nonUnitRoots =
      (((-4 * (k3S - k3Y) * (mS - mY) + 3 * (vS + vY) ^ 2 -
          (6 * (vS - vY) - 1) * (mS - mY) ^ 2 - (mS - mY) ^ 4) /
        (12 * (mS - mY) ^ 2) : ℝ) : ℂ) -
      ∑ i : Fin (C - 1), nonUnitRoots i / (1 - nonUnitRoots i) ^ 2 := by rfl

/-- Coefficient `n` of `TauCeti.taylorSeries f z₀` equals `iteratedDeriv n f z₀ / n!`. -/
private lemma coeff_taylorSeries_eq_iteratedDeriv_div {f : ℂ → ℂ} {z₀ : ℂ}
    (hf : AnalyticAt ℂ f z₀) (n : ℕ) :
    PowerSeries.coeff n (TauCeti.taylorSeries f z₀) = iteratedDeriv n f z₀ / (n ! : ℂ) := by
  obtain ⟨r, hp⟩ := hf.hasFPowerSeriesAt
  have h1 := hp.hasFPowerSeriesAt.coeff_taylorSeries n
  have hfac := hp.factorial_smul (1 : ℂ) n
  rw [← iteratedDeriv_eq_iteratedFDeriv] at hfac
  have hne : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [h1, FormalMultilinearSeries.coeff, eq_div_iff hne, mul_comm, ← nsmul_eq_mul]
  exact hfac

/-- Pure Taylor-coefficient helper: if `A * D = Δ * (z - 1) * Y` near `1`, where `A`, `D`, `Y` are
analytic at `1` with `D 1 = 0`, `D' 1 = Δ ≠ 0`, `Y 1 = 1`, then `A 1 = 1`, and `A' 1` and `A'' 1`
are uniquely determined by the derivatives of `D` and `Y` at `1`. -/
private lemma deriv_and_secondDeriv_of_mul_cleared {A D Y : ℂ → ℂ} {Δ : ℂ}
    (hA : AnalyticAt ℂ A 1) (hD : AnalyticAt ℂ D 1) (hY : AnalyticAt ℂ Y 1)
    (hΔ : Δ ≠ 0) (hD0 : D 1 = 0) (hD1 : deriv D 1 = Δ) (hY0 : Y 1 = 1)
    (heq : (fun z ↦ A z * D z) =ᶠ[𝓝 1] fun z ↦ Δ * (z - 1) * Y z) :
    A 1 = 1 ∧
    deriv A 1 = deriv Y 1 - iteratedDeriv 2 D 1 / (2 * Δ) ∧
    iteratedDeriv 2 A 1 = iteratedDeriv 2 Y 1 -
      deriv Y 1 * iteratedDeriv 2 D 1 / Δ +
      (iteratedDeriv 2 D 1) ^ 2 / (2 * Δ ^ 2) -
      iteratedDeriv 3 D 1 / (3 * Δ) := by
  have hts := TauCeti.taylorSeries_congr heq
  have hL : TauCeti.taylorSeries (fun z ↦ A z * D z) 1 =
      TauCeti.taylorSeries A 1 * TauCeti.taylorSeries D 1 := TauCeti.taylorSeries_mul hA hD
  have hR : TauCeti.taylorSeries (fun z ↦ Δ * (z - 1) * Y z) 1 =
      PowerSeries.C Δ * PowerSeries.X * TauCeti.taylorSeries Y 1 := by
    have h1 : AnalyticAt ℂ (fun z : ℂ ↦ Δ * (z - 1)) 1 :=
      analyticAt_const.mul (analyticAt_id.sub analyticAt_const)
    rw [show (fun z ↦ Δ * (z - 1) * Y z) = (fun z ↦ Δ * (z - 1)) * Y from rfl,
      TauCeti.taylorSeries_mul h1 hY,
      show (fun z : ℂ ↦ Δ * (z - 1)) = (fun _ ↦ Δ) * (fun z ↦ z - 1) from rfl,
      TauCeti.taylorSeries_mul analyticAt_const (analyticAt_id.sub analyticAt_const),
      TauCeti.taylorSeries_const, TauCeti.taylorSeries_sub_const]
  rw [hL, hR] at hts
  have hD_c0 : PowerSeries.coeff 0 (TauCeti.taylorSeries D 1) = 0 := by
    rw [coeff_taylorSeries_eq_iteratedDeriv_div hD 0]; simp [hD0]
  have hD_c1 : PowerSeries.coeff 1 (TauCeti.taylorSeries D 1) = Δ := by
    rw [coeff_taylorSeries_eq_iteratedDeriv_div hD 1]; simp [hD1]
  have hD_c2 : PowerSeries.coeff 2 (TauCeti.taylorSeries D 1) = iteratedDeriv 2 D 1 / 2 := by
    rw [coeff_taylorSeries_eq_iteratedDeriv_div hD 2]; norm_num
  have hD_c3 : PowerSeries.coeff 3 (TauCeti.taylorSeries D 1) = iteratedDeriv 3 D 1 / 6 := by
    rw [coeff_taylorSeries_eq_iteratedDeriv_div hD 3]; norm_num
  have hY_c0 : PowerSeries.coeff 0 (TauCeti.taylorSeries Y 1) = 1 := by
    rw [coeff_taylorSeries_eq_iteratedDeriv_div hY 0]; simp [hY0]
  have hY_c1 : PowerSeries.coeff 1 (TauCeti.taylorSeries Y 1) = deriv Y 1 := by
    rw [coeff_taylorSeries_eq_iteratedDeriv_div hY 1]; simp
  have hY_c2 : PowerSeries.coeff 2 (TauCeti.taylorSeries Y 1) = iteratedDeriv 2 Y 1 / 2 := by
    rw [coeff_taylorSeries_eq_iteratedDeriv_div hY 2]; norm_num
  have hA_c0 : PowerSeries.coeff 0 (TauCeti.taylorSeries A 1) = A 1 := by
    rw [coeff_taylorSeries_eq_iteratedDeriv_div hA 0]; simp
  have hA_c1 : PowerSeries.coeff 1 (TauCeti.taylorSeries A 1) = deriv A 1 := by
    rw [coeff_taylorSeries_eq_iteratedDeriv_div hA 1]; simp
  have hA_c2 : PowerSeries.coeff 2 (TauCeti.taylorSeries A 1) = iteratedDeriv 2 A 1 / 2 := by
    rw [coeff_taylorSeries_eq_iteratedDeriv_div hA 2]; norm_num
  have hc1 := congrArg (PowerSeries.coeff 1) hts
  have hc2 := congrArg (PowerSeries.coeff 2) hts
  have hc3 := congrArg (PowerSeries.coeff 3) hts
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero,
    Finset.sum_singleton, hA_c0, hA_c1, hD_c0, hD_c1, mul_assoc, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_succ_X_mul 0, hY_c0] at hc1
  simp only [mul_zero, mul_one] at hc1
  have hA1 : A 1 = 1 := mul_right_cancel₀ hΔ (by linear_combination hc1)
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ,
    Finset.Nat.antidiagonal_zero, Finset.sum_singleton, hA_c0, hA_c1, hA_c2, hD_c0, hD_c1, hD_c2,
    hA1, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul 1, hY_c1] at hc2
  simp only [mul_zero, one_mul] at hc2
  have hA' : deriv A 1 = deriv Y 1 - iteratedDeriv 2 D 1 / (2 * Δ) := by
    field_simp [hΔ] at hc2 ⊢
    linear_combination hc2
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ,
    Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
    hA_c0, hA_c1, hA_c2, hD_c0, hD_c1, hD_c2, hD_c3, hA1, mul_assoc, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_succ_X_mul 2, hY_c2] at hc3
  simp only [mul_zero, add_zero, one_mul] at hc3
  have hA'' : iteratedDeriv 2 A 1 = iteratedDeriv 2 Y 1 -
      deriv Y 1 * iteratedDeriv 2 D 1 / Δ +
      (iteratedDeriv 2 D 1) ^ 2 / (2 * Δ ^ 2) -
      iteratedDeriv 3 D 1 / (3 * Δ) := by
    rw [hA'] at hc3
    have hmul6 : (iteratedDeriv 2 A 1) * (6 * Δ ^ 2) =
        (iteratedDeriv 2 Y 1) * (6 * Δ ^ 2) - deriv Y 1 * iteratedDeriv 2 D 1 * (6 * Δ) +
          (iteratedDeriv 2 D 1) ^ 2 * 3 - iteratedDeriv 3 D 1 * (2 * Δ) := by
      field_simp [hΔ] at hc3
      linear_combination hc3 / 2
    field_simp [hΔ]
    linear_combination hmul6
  exact ⟨hA1, hA', hA''⟩

/-- First three derivatives of `bulkQueueRevPoly C s` at `1` in terms of the central moments
of `s`. -/
private lemma derivs_bulkQueueRevPoly_one (C : ℕ) (s : ℕ → ℝ)
    (hs_sum : ∑ u ∈ Finset.range (C + 1), s u = 1) :
    let mS := ∑ u ∈ Finset.range (C + 1), s u * (u : ℝ)
    let vS := ∑ u ∈ Finset.range (C + 1), s u * ((u : ℝ) - mS) ^ 2
    let k3S := ∑ u ∈ Finset.range (C + 1), s u * ((u : ℝ) - mS) ^ 3
    deriv (bulkQueueRevPoly C s) 1 = (((C : ℝ) - mS : ℝ) : ℂ) ∧
    iteratedDeriv 2 (bulkQueueRevPoly C s) 1 =
      (((C : ℝ) ^ 2 - (C : ℝ) + (1 - 2 * (C : ℝ)) * mS + vS + mS ^ 2 : ℝ) : ℂ) ∧
    iteratedDeriv 3 (bulkQueueRevPoly C s) 1 =
      ((((C : ℝ) - mS) * ((C : ℝ) - mS - 1) * ((C : ℝ) - mS - 2) +
        3 * ((C : ℝ) - mS - 1) * vS - k3S : ℝ) : ℂ) := by
  intro mS vS k3S
  have hpoly : bulkQueueRevPoly C s = fun z ↦
      ∑ u ∈ Finset.range (C + 1), (s u : ℂ) * z ^ (C - u) := funext (bulkQueueRevPoly_def C s)
  have hiter (n : ℕ) : iteratedDeriv n (bulkQueueRevPoly C s) 1 =
      ∑ u ∈ Finset.range (C + 1), (s u : ℂ) * (((C - u).descFactorial n : ℕ) : ℂ) := by
    rw [hpoly]
    have hsm (u : ℕ) : ContDiffAt ℂ n (fun z : ℂ ↦ (s u : ℂ) * z ^ (C - u)) 1 := by fun_prop
    rw [iteratedDeriv_fun_sum fun u _ ↦ hsm u]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [iteratedDeriv_const_mul_field, iteratedDeriv_pow]
    simp
  have hmS2 : ∑ u ∈ Finset.range (C + 1), s u * (u : ℝ) ^ 2 = vS + mS ^ 2 := by
    have hv : vS = ∑ u ∈ Finset.range (C + 1), (s u * (u : ℝ) ^ 2 - 2 * mS * (s u * (u : ℝ)) +
        mS ^ 2 * s u) := Finset.sum_congr rfl fun u _ ↦ by ring
    rw [hv, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      hs_sum]
    ring
  have hmS3 : ∑ u ∈ Finset.range (C + 1), s u * (u : ℝ) ^ 3 =
      k3S + 3 * mS * vS + mS ^ 3 := by
    have hk : k3S = ∑ u ∈ Finset.range (C + 1), (s u * (u : ℝ) ^ 3 - 3 * mS * (s u * (u : ℝ) ^ 2) +
        3 * mS ^ 2 * (s u * (u : ℝ)) - mS ^ 3 * s u) := Finset.sum_congr rfl fun u _ ↦ by ring
    rw [hk, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hs_sum, hmS2]
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [← iteratedDeriv_one, hiter 1]
    have hcast : ∀ u ∈ Finset.range (C + 1),
        (s u : ℂ) * (((C - u).descFactorial 1 : ℕ) : ℂ) =
          ((s u * (C : ℝ) - s u * (u : ℝ) : ℝ) : ℂ) := fun u hu ↦ by
      rw [Nat.descFactorial_one, Nat.cast_sub (Nat.lt_succ_iff.mp (Finset.mem_range.mp hu))]
      push_cast; ring
    rw [Finset.sum_congr rfl hcast, ← Complex.ofReal_sum, Finset.sum_sub_distrib,
      ← Finset.sum_mul, hs_sum, one_mul]
  · rw [hiter 2]
    have hcast : ∀ u ∈ Finset.range (C + 1),
        (s u : ℂ) * (((C - u).descFactorial 2 : ℕ) : ℂ) =
          (((C : ℝ) ^ 2 - (C : ℝ)) * s u + (1 - 2 * (C : ℝ)) * (s u * (u : ℝ)) +
            s u * (u : ℝ) ^ 2 : ℝ) := fun u hu ↦ by
      have hu_le : u ≤ C := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
      have hdesc : (((C - u).descFactorial 2 : ℕ) : ℝ) =
          ((C : ℝ) - (u : ℝ)) * ((C : ℝ) - (u : ℝ) - 1) := by
        rcases h : C - u with _ | m
        · have : u = C := by omega
          subst this; simp
        · simp only [Nat.descFactorial_succ, add_tsub_cancel_right, tsub_zero,
            Nat.descFactorial_zero, mul_one, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
          have hm : (m : ℝ) = (C : ℝ) - (u : ℝ) - 1 := by
            have hcast1 : ((m + 1 : ℕ) : ℝ) = ((C - u : ℕ) : ℝ) := by exact_mod_cast h.symm
            rw [Nat.cast_sub hu_le] at hcast1; push_cast at hcast1; linarith
          rw [hm]; ring
      rw [show (s u : ℂ) * (((C - u).descFactorial 2 : ℕ) : ℂ) =
          ((s u * (((C - u).descFactorial 2 : ℕ) : ℝ) : ℝ) : ℂ) by push_cast; rfl, hdesc]
      congr 1; ring
    rw [Finset.sum_congr rfl hcast, ← Complex.ofReal_sum, Finset.sum_add_distrib,
      Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hs_sum, hmS2]
    congr 1; ring
  · rw [hiter 3]
    have hcast : ∀ u ∈ Finset.range (C + 1),
        (s u : ℂ) * (((C - u).descFactorial 3 : ℕ) : ℂ) =
          (((C : ℝ) * ((C : ℝ) - 1) * ((C : ℝ) - 2)) * s u +
            (-3 * (C : ℝ) ^ 2 + 6 * (C : ℝ) - 2) * (s u * (u : ℝ)) +
            (3 * (C : ℝ) - 3) * (s u * (u : ℝ) ^ 2) - s u * (u : ℝ) ^ 3 : ℝ) := fun u hu ↦ by
      have hu_le : u ≤ C := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
      have hdesc : (((C - u).descFactorial 3 : ℕ) : ℝ) =
          ((C : ℝ) - (u : ℝ)) * ((C : ℝ) - (u : ℝ) - 1) * ((C : ℝ) - (u : ℝ) - 2) := by
        rcases h : C - u with _ | _ | m
        · have : u = C := by omega
          subst this; simp
        · have : C = u + 1 := by omega
          subst this; simp
        · simp only [Nat.descFactorial_succ, Nat.reduceSubDiff, add_tsub_cancel_right, tsub_zero,
            Nat.descFactorial_zero, mul_one, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
          have hm : (m : ℝ) = (C : ℝ) - (u : ℝ) - 2 := by
            have hcast1 : ((m + 2 : ℕ) : ℝ) = ((C - u : ℕ) : ℝ) := by exact_mod_cast h.symm
            rw [Nat.cast_sub hu_le] at hcast1; push_cast at hcast1; linarith
          rw [hm]; ring
      rw [show (s u : ℂ) * (((C - u).descFactorial 3 : ℕ) : ℂ) =
          ((s u * (((C - u).descFactorial 3 : ℕ) : ℝ) : ℝ) : ℂ) by push_cast; rfl, hdesc]
      congr 1; ring
    rw [Finset.sum_congr rfl hcast, ← Complex.ofReal_sum, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum, hs_sum, hmS2, hmS3]
    congr 1; ring

/-- First and second derivatives of a product of two functions analytic at `1`. -/
private lemma derivs_mul_one {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 1) (hg : AnalyticAt ℂ g 1) :
    deriv (fun z ↦ f z * g z) 1 = deriv f 1 * g 1 + f 1 * deriv g 1 ∧
    iteratedDeriv 2 (fun z ↦ f z * g z) 1 =
      iteratedDeriv 2 f 1 * g 1 + 2 * deriv f 1 * deriv g 1 + f 1 * iteratedDeriv 2 g 1 := by
  have h1 : deriv (fun z ↦ f z * g z) 1 = deriv f 1 * g 1 + f 1 * deriv g 1 :=
    (hf.differentiableAt.hasDerivAt.mul hg.differentiableAt.hasDerivAt).deriv
  have hts : TauCeti.taylorSeries (f * g) 1 =
      TauCeti.taylorSeries f 1 * TauCeti.taylorSeries g 1 := TauCeti.taylorSeries_mul hf hg
  have hc2 := congrArg (PowerSeries.coeff 2) hts
  rw [coeff_taylorSeries_eq_iteratedDeriv_div (hf.mul hg) 2, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ,
    Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
    coeff_taylorSeries_eq_iteratedDeriv_div hf 0, coeff_taylorSeries_eq_iteratedDeriv_div hf 1,
    coeff_taylorSeries_eq_iteratedDeriv_div hf 2, coeff_taylorSeries_eq_iteratedDeriv_div hg 0,
    coeff_taylorSeries_eq_iteratedDeriv_div hg 1, coeff_taylorSeries_eq_iteratedDeriv_div hg 2]
    at hc2
  simp only [Nat.factorial, Nat.cast_mul, Nat.cast_one, iteratedDeriv_zero, iteratedDeriv_one,
    div_one] at hc2
  exact ⟨h1, by change iteratedDeriv 2 (f * g) 1 = _; linear_combination 2 * hc2⟩

/-- First and second derivatives of a normalized finite product `∏ i, (z - r i) / (1 - r i)` at
`1`. -/
private lemma derivs_prod_linear_one {m : ℕ} (r : Fin m → ℂ) (hr : ∀ i, r i ≠ 1) :
    let B : ℂ → ℂ := fun z ↦ ∏ i : Fin m, (z - r i) / (1 - r i)
    B 1 = 1 ∧
    deriv B 1 = ∑ i : Fin m, (1 : ℂ) / (1 - r i) ∧
    iteratedDeriv 2 B 1 + deriv B 1 - (deriv B 1) ^ 2 =
      -∑ i : Fin m, r i / (1 - r i) ^ 2 := by
  intro B
  have h1ne (i : Fin m) : 1 - r i ≠ 0 := sub_ne_zero.mpr (hr i).symm
  have hgen : ∀ (S : Finset (Fin m)),
      let f : ℂ → ℂ := fun z ↦ ∏ i ∈ S, (z - r i) / (1 - r i)
      f 1 = 1 ∧ deriv f 1 = ∑ i ∈ S, (1 : ℂ) / (1 - r i) ∧
      iteratedDeriv 2 f 1 + deriv f 1 - (deriv f 1) ^ 2 =
        -∑ i ∈ S, r i / (1 - r i) ^ 2 := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      refine ⟨by simp, by simp, ?_⟩
      simp [iteratedDeriv_succ]
    | insert a s ha ih =>
      intro f
      set g : ℂ → ℂ := fun z ↦ (z - r a) / (1 - r a)
      set h : ℂ → ℂ := fun z ↦ ∏ i ∈ s, (z - r i) / (1 - r i)
      have hf_eq : f = fun z ↦ g z * h z := by ext z; exact Finset.prod_insert ha
      have hg_an : AnalyticAt ℂ g 1 := by
        have : g = fun z ↦ (1 - r a)⁻¹ * (z - r a) := by
          ext z; change (z - r a) / (1 - r a) = _; rw [div_eq_inv_mul]
        rw [this]; fun_prop
      have hh_an : AnalyticAt ℂ h 1 := by
        refine Finset.analyticAt_fun_prod s fun i _ ↦ ?_
        have : (fun z ↦ (z - r i) / (1 - r i)) = fun z ↦ (1 - r i)⁻¹ * (z - r i) := by
          ext z; rw [div_eq_inv_mul]
        rw [this]; fun_prop
      have hg1 : g 1 = 1 := div_self (h1ne a)
      have hg_deriv (z : ℂ) : deriv g z = 1 / (1 - r a) :=
        (((hasDerivAt_id z).sub_const (r a)).div_const (1 - r a)).deriv
      have hg' : deriv g 1 = 1 / (1 - r a) := hg_deriv 1
      have hg'' : iteratedDeriv 2 g 1 = 0 := by
        rw [iteratedDeriv_succ, iteratedDeriv_one, show deriv g = fun _ ↦ 1 / (1 - r a) from
          funext hg_deriv, deriv_const]
      have hd := derivs_mul_one hg_an hh_an
      have hf1 : f 1 = 1 := by rw [hf_eq]; change g 1 * h 1 = 1; rw [hg1, ih.1, mul_one]
      have hf' : deriv f 1 = 1 / (1 - r a) + deriv h 1 := by
        rw [hf_eq, hd.1, hg', hg1, ih.1, mul_one, one_mul]
      refine ⟨hf1, by rw [hf', ih.2.1, Finset.sum_insert ha], ?_⟩
      rw [hf_eq, hd.2, ← hf_eq, hf', hg'', hg', hg1, ih.1, Finset.sum_insert ha, neg_add]
      have hterm : (1 : ℂ) / (1 - r a) - ((1 : ℂ) / (1 - r a)) ^ 2 = -r a / (1 - r a) ^ 2 := by
        field_simp [h1ne a]; ring
      linear_combination ih.2.2 + hterm
  exact hgen Finset.univ

/-- Pure polynomial algebra reducing the principal-part cumulants of the stationary queue-length
mean and variance to central moments of `S` and `Y`. -/
private lemma bulkQueue_A_cumulants_algebra (C mS vS k3S mY vY k3Y : ℝ) (hΔ : mS - mY ≠ 0) :
    let Δ := mS - mY
    let Y1 := mY
    let Y2 := vY + mY ^ 2 - mY
    let Y3 := k3Y + 3 * (mY - 1) * vY + mY * (mY - 1) * (mY - 2)
    let P1 := C - mS
    let P2 := C ^ 2 - C + (1 - 2 * C) * mS + vS + mS ^ 2
    let P3 := (C - mS) * (C - mS - 1) * (C - mS - 2) + 3 * (C - mS - 1) * vS - k3S
    let D2 := C * (C - 1) - (Y2 + 2 * Y1 * P1 + P2)
    let D3 := C * (C - 1) * (C - 2) - (Y3 + 3 * Y2 * P1 + 3 * Y1 * P2 + P3)
    let A1 := Y1 - D2 / (2 * Δ)
    let A2 := Y2 - Y1 * D2 / Δ + D2 ^ 2 / (2 * Δ ^ 2) - D3 / (3 * Δ)
    A1 = (vS + vY + Δ * (1 + 2 * (mS - C)) - Δ ^ 2) / (2 * Δ) ∧
    A2 + A1 - A1 ^ 2 =
      (-4 * (k3S - k3Y) * Δ + 3 * (vS + vY) ^ 2 -
        (6 * (vS - vY) - 1) * Δ ^ 2 - Δ ^ 4) / (12 * Δ ^ 2) := by
  intro Δ Y1 Y2 Y3 P1 P2 P3 D2 D3 A1 A2
  constructor
  · dsimp only [A1, D2, P2, P1, Y2, Y1, Δ]
    field_simp [hΔ]
    ring
  · dsimp only [A2, A1, D3, D2, P3, P2, P1, Y3, Y2, Y1, Δ]
    field_simp [hΔ]
    ring

/-- Closed-form stationary queue-length mean and variance: if `Q` is analytic at `1` and satisfies
the factored bulk-service equation
`Q(z) * bulkQueueClearedDen C s Y z = Δ * (z - 1) * Y(z) * ∏ i, (z - r_i) / (1 - r_i)`
on a neighborhood of `1`, then `Q'(1)` and `Q''(1) + Q'(1) - Q'(1)^2` equal
`bulkQueueMeanFormula` and `bulkQueueVarFormula`. -/
theorem bulkQueue_mean_and_variance_eq {C : ℕ} (s : ℕ → ℝ)
    (hs_sum : ∑ u ∈ Finset.range (C + 1), s u = 1)
    (y : Measure ℕ) [IsProbabilityMeasure y]
    {R₀ : ℝ} (hR₀ : 1 < R₀) (hsum : Summable fun k : ℕ ↦ y.real {k} * R₀ ^ k)
    (hstab : ∫ k : ℕ, (k : ℝ) ∂y < ∑ u ∈ Finset.range (C + 1), s u * (u : ℝ))
    (nonUnitRoots : Fin (C - 1) → ℂ) (hr : ∀ i, nonUnitRoots i ≠ 1)
    {Q : ℂ → ℂ} (hQ : AnalyticAt ℂ Q 1)
    (hQ_eq : (fun z ↦ Q z * bulkQueueClearedDen C s (complexPgf y) z) =ᶠ[𝓝 1]
      fun z ↦ ((((∑ u ∈ Finset.range (C + 1), s u * (u : ℝ)) -
        ∫ k : ℕ, (k : ℝ) ∂y : ℝ) : ℂ) * (z - 1) * complexPgf y z) *
        ∏ i : Fin (C - 1), (z - nonUnitRoots i) / (1 - nonUnitRoots i)) :
    let mS := ∑ u ∈ Finset.range (C + 1), s u * (u : ℝ)
    let vS := ∑ u ∈ Finset.range (C + 1), s u * ((u : ℝ) - mS) ^ 2
    let k3S := ∑ u ∈ Finset.range (C + 1), s u * ((u : ℝ) - mS) ^ 3
    let mY := ∫ k : ℕ, (k : ℝ) ∂y
    let vY := Var[fun k : ℕ ↦ (k : ℝ); y]
    let k3Y := ∫ k : ℕ, ((k : ℝ) - mY) ^ 3 ∂y
    deriv Q 1 = bulkQueueMeanFormula C mS vS mY vY nonUnitRoots ∧
    iteratedDeriv 2 Q 1 + deriv Q 1 - (deriv Q 1) ^ 2 =
      bulkQueueVarFormula C mS vS k3S mY vY k3Y nonUnitRoots := by
  intro mS vS k3S mY vY k3Y
  set Δ : ℝ := mS - mY
  have hΔr : Δ ≠ 0 := sub_ne_zero.mpr hstab.ne'
  have hΔ_ne : (Δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΔr
  set Y := complexPgf y
  set P := bulkQueueRevPoly C s
  set D := bulkQueueClearedDen C s Y
  set B : ℂ → ℂ := fun z ↦ ∏ i : Fin (C - 1), (z - nonUnitRoots i) / (1 - nonUnitRoots i)
  have hY_an : AnalyticAt ℂ Y 1 :=
    analyticOnNhd_complexPgf_of_summable (zero_lt_one.trans hR₀) hsum 1 (by simp [hR₀])
  have hP_an : AnalyticAt ℂ P 1 := analyticOnNhd_bulkQueueRevPoly C s Set.univ 1 trivial
  have hD_an : AnalyticAt ℂ D 1 :=
    analyticOnNhd_bulkQueueClearedDen C s
      (analyticOnNhd_complexPgf_of_summable (zero_lt_one.trans hR₀) hsum) 1 (by simp [hR₀])
  have hB_an : AnalyticAt ℂ B 1 := by
    refine Finset.analyticAt_fun_prod Finset.univ fun i _ ↦ ?_
    have : (fun z ↦ (z - nonUnitRoots i) / (1 - nonUnitRoots i)) =
        fun z ↦ (1 - nonUnitRoots i)⁻¹ * (z - nonUnitRoots i) := by ext z; rw [div_eq_inv_mul]
    rw [this]; fun_prop
  have hB_props := derivs_prod_linear_one nonUnitRoots hr
  have hB1 : B 1 = 1 := hB_props.1
  have hB1_ne : B 1 ≠ 0 := by rw [hB1]; exact one_ne_zero
  set A : ℂ → ℂ := fun z ↦ Q z / B z
  have hA_an : AnalyticAt ℂ A 1 := hQ.div hB_an hB1_ne
  have hA_eq : (fun z ↦ A z * D z) =ᶠ[𝓝 1] fun z ↦ (Δ : ℂ) * (z - 1) * Y z := by
    have hB_ne : ∀ᶠ z in 𝓝 1, B z ≠ 0 := hB_an.continuousAt.eventually_ne hB1_ne
    filter_upwards [hQ_eq, hB_ne] with z hz hBz
    dsimp only [A]
    rw [div_mul_eq_mul_div, hz, mul_div_cancel_right₀ _ hBz]
  have hD0 : D 1 = 0 := bulkQueueClearedDen_one C s Y hs_sum (complexPgf_one y)
  have hD1 : deriv D 1 = (Δ : ℂ) := (hasDerivAt_bulkQueueClearedDen_one C s hs_sum y hR₀ hsum).deriv
  have hY0 : Y 1 = 1 := complexPgf_one y
  have hA_props := deriv_and_secondDeriv_of_mul_cleared hA_an hD_an hY_an hΔ_ne hD0 hD1 hY0 hA_eq
  have hP0 : P 1 = 1 := by rw [show P 1 = bulkQueueRevPoly C s 1 from rfl, bulkQueueRevPoly_one,
    hs_sum, Complex.ofReal_one]
  have hP_d := derivs_bulkQueueRevPoly_one C s hs_sum
  have hY1 : deriv Y 1 = (mY : ℂ) := deriv_complexPgf_one_eq y hR₀ hsum
  have hY2 : iteratedDeriv 2 Y 1 = ((vY + mY ^ 2 - mY : ℝ) : ℂ) :=
    iteratedDeriv_two_complexPgf_one y hR₀ hsum
  have hY3 : iteratedDeriv 3 Y 1 = ((k3Y + 3 * (mY - 1) * vY + mY * (mY - 1) * (mY - 2) : ℝ) : ℂ) :=
    iteratedDeriv_three_complexPgf_one y hR₀ hsum
  have hpow_an : AnalyticAt ℂ (fun z : ℂ ↦ z ^ C) 1 := analyticAt_id.pow C
  have hD_ts : TauCeti.taylorSeries D 1 =
      TauCeti.taylorSeries (fun z : ℂ ↦ z ^ C) 1 -
        TauCeti.taylorSeries Y 1 * TauCeti.taylorSeries P 1 := by
    have h1 := TauCeti.taylorSeries_add hD_an (hY_an.mul hP_an)
    have heq' : D + Y * P = fun z : ℂ ↦ z ^ C := by ext z; simp [D, P, bulkQueueClearedDen_def]
    rw [heq', TauCeti.taylorSeries_mul hY_an hP_an] at h1
    exact eq_sub_of_add_eq h1.symm
  have hD2 : iteratedDeriv 2 D 1 =
      (((C : ℝ) * ((C : ℝ) - 1) : ℝ) : ℂ) -
        (iteratedDeriv 2 Y 1 + 2 * deriv Y 1 * deriv P 1 + iteratedDeriv 2 P 1) := by
    have hc2 := congrArg (PowerSeries.coeff 2) hD_ts
    rw [map_sub, coeff_taylorSeries_eq_iteratedDeriv_div hD_an 2,
      coeff_taylorSeries_eq_iteratedDeriv_div hpow_an 2, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ,
      Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
      coeff_taylorSeries_eq_iteratedDeriv_div hY_an 0,
      coeff_taylorSeries_eq_iteratedDeriv_div hY_an 1,
      coeff_taylorSeries_eq_iteratedDeriv_div hY_an 2,
      coeff_taylorSeries_eq_iteratedDeriv_div hP_an 0,
      coeff_taylorSeries_eq_iteratedDeriv_div hP_an 1,
      coeff_taylorSeries_eq_iteratedDeriv_div hP_an 2] at hc2
    have hpow2 : iteratedDeriv 2 (fun z : ℂ ↦ z ^ C) 1 = (((C : ℝ) * ((C : ℝ) - 1) : ℝ) : ℂ) := by
      rw [iteratedDeriv_pow]; simp only [one_pow, mul_one]
      cases C with
      | zero => simp
      | succ m => simp [Nat.descFactorial_succ]; ring
    rw [hpow2] at hc2
    simp only [Nat.factorial, Nat.cast_mul, Nat.cast_one, iteratedDeriv_zero, iteratedDeriv_one,
      div_one, hY0, hP0, one_mul, mul_one] at hc2
    linear_combination 2 * hc2
  have hD3 : iteratedDeriv 3 D 1 =
      (((C : ℝ) * ((C : ℝ) - 1) * ((C : ℝ) - 2) : ℝ) : ℂ) -
        (iteratedDeriv 3 Y 1 + 3 * iteratedDeriv 2 Y 1 * deriv P 1 +
          3 * deriv Y 1 * iteratedDeriv 2 P 1 + iteratedDeriv 3 P 1) := by
    have hc3 := congrArg (PowerSeries.coeff 3) hD_ts
    rw [map_sub, coeff_taylorSeries_eq_iteratedDeriv_div hD_an 3,
      coeff_taylorSeries_eq_iteratedDeriv_div hpow_an 3, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ,
      Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
      coeff_taylorSeries_eq_iteratedDeriv_div hY_an 0,
      coeff_taylorSeries_eq_iteratedDeriv_div hY_an 1,
      coeff_taylorSeries_eq_iteratedDeriv_div hY_an 2,
      coeff_taylorSeries_eq_iteratedDeriv_div hY_an 3,
      coeff_taylorSeries_eq_iteratedDeriv_div hP_an 0,
      coeff_taylorSeries_eq_iteratedDeriv_div hP_an 1,
      coeff_taylorSeries_eq_iteratedDeriv_div hP_an 2,
      coeff_taylorSeries_eq_iteratedDeriv_div hP_an 3] at hc3
    have hpow3 : iteratedDeriv 3 (fun z : ℂ ↦ z ^ C) 1 =
        (((C : ℝ) * ((C : ℝ) - 1) * ((C : ℝ) - 2) : ℝ) : ℂ) := by
      rw [iteratedDeriv_pow]; simp only [one_pow, mul_one]
      rcases C with _ | _ | m
      · simp
      · simp
      · simp [Nat.descFactorial_succ]; ring
    rw [hpow3] at hc3
    simp only [Nat.factorial, Nat.cast_mul, Nat.cast_one, iteratedDeriv_zero, iteratedDeriv_one,
      div_one, hY0, hP0, one_mul, mul_one] at hc3
    linear_combination 6 * hc3
  have hQ_prod : Q =ᶠ[𝓝 1] fun z ↦ A z * B z := by
    filter_upwards [hB_an.continuousAt.eventually_ne hB1_ne] with z hBz
    dsimp only [A]; exact (div_mul_cancel₀ _ hBz).symm
  have hAB_d := derivs_mul_one hA_an hB_an
  have hQ' : deriv Q 1 = deriv A 1 + deriv B 1 := by
    rw [hQ_prod.deriv_eq, hAB_d.1, hA_props.1, hB1, mul_one, one_mul]
  have hQ_var : iteratedDeriv 2 Q 1 + deriv Q 1 - (deriv Q 1) ^ 2 =
      (iteratedDeriv 2 A 1 + deriv A 1 - (deriv A 1) ^ 2) +
        (iteratedDeriv 2 B 1 + deriv B 1 - (deriv B 1) ^ 2) := by
    rw [hQ_prod.iteratedDeriv_eq 2, hAB_d.2, hQ', hA_props.1, hB1]; ring
  have halg := bulkQueue_A_cumulants_algebra (C : ℝ) mS vS k3S mY vY k3Y hΔr
  have hP1 : deriv P 1 = (((C : ℝ) - mS : ℝ) : ℂ) := hP_d.1
  have hP2 : iteratedDeriv 2 P 1 =
      (((C : ℝ) ^ 2 - (C : ℝ) + (1 - 2 * (C : ℝ)) * mS + vS + mS ^ 2 : ℝ) : ℂ) := hP_d.2.1
  have hP3 : iteratedDeriv 3 P 1 =
      ((((C : ℝ) - mS) * ((C : ℝ) - mS - 1) * ((C : ℝ) - mS - 2) +
        3 * ((C : ℝ) - mS - 1) * vS - k3S : ℝ) : ℂ) := hP_d.2.2
  have hA1_eq : deriv A 1 =
      (((vS + vY + Δ * (1 + 2 * (mS - (C : ℝ))) - Δ ^ 2) / (2 * Δ) : ℝ) : ℂ) := by
    have h1 := congrArg (Complex.ofReal : ℝ → ℂ) halg.1
    rw [hA_props.2.1, hD2, hY1, hY2, hP1, hP2]
    simpa only [Δ, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_div,
      Complex.ofReal_pow, Complex.ofReal_ofNat] using h1
  have hA_var_eq : iteratedDeriv 2 A 1 + deriv A 1 - (deriv A 1) ^ 2 =
      (((-4 * (k3S - k3Y) * Δ + 3 * (vS + vY) ^ 2 -
        (6 * (vS - vY) - 1) * Δ ^ 2 - Δ ^ 4) / (12 * Δ ^ 2) : ℝ) : ℂ) := by
    have h2 := congrArg (Complex.ofReal : ℝ → ℂ) halg.2
    rw [hA_props.2.2, hA_props.2.1, hD2, hD3, hY1, hY2, hY3, hP1, hP2, hP3]
    simpa only [Δ, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_div,
      Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_ofNat] using h2
  refine ⟨?_, ?_⟩
  · rw [hQ', hA1_eq, hB_props.2.1, bulkQueueMeanFormula_def]
  · rw [hQ_var, hA_var_eq, hB_props.2.2, bulkQueueVarFormula_def]
    simp only [Δ, sub_eq_add_neg]

end QueueLengthMoments

/-! ### 3. Arbitrary-Time Queue, Distributional Little's Law, and Waiting Time -/

section WaitingTimeAndLittlesLaw

/-- PGF of the equilibrium excess arrivals $N_A$ during a backward recurrence headway:
$N_A(z) = \frac{Y(z) - 1}{\mathbb{E}[Y](z - 1)}$ (filled by $1$ at $z = 1$). -/
def excessPGF (Y : ℂ → ℂ) (mY : ℝ) (z : ℂ) : ℂ :=
  if z = 1 then 1 else (Y z - 1) / ((mY : ℂ) * (z - 1))

/-- Definitional unfolding of `ProbabilityTheory.excessPGF`. -/
lemma excessPGF_def (Y : ℂ → ℂ) (mY : ℝ) (z : ℂ) :
    excessPGF Y mY z = if z = 1 then 1 else (Y z - 1) / ((mY : ℂ) * (z - 1)) := by rfl

/-- Evaluation of `excessPGF` at `1` equals `1`. -/
@[simp, grind =]
lemma excessPGF_one (Y : ℂ → ℂ) (mY : ℝ) : excessPGF Y mY 1 = 1 := by simp [excessPGF_def]

/-- Arbitrary-time queue mean $\bar{Q}_t$. -/
def arbTimeMeanFormula (mQ mY vY : ℝ) : ℝ :=
  mQ - mY + (vY / mY + mY - 1) / 2

/-- Definitional unfolding of `ProbabilityTheory.arbTimeMeanFormula`. -/
lemma arbTimeMeanFormula_def (mQ mY vY : ℝ) :
    arbTimeMeanFormula mQ mY vY = mQ - mY + (vY / mY + mY - 1) / 2 := by rfl

/-- Arbitrary-time queue variance $\bar{\bar{Q}}_t$. -/
def arbTimeVarFormula (vQ mY vY k3Y : ℝ) : ℝ :=
  vQ - vY + (4 * mY * k3Y + 6 * mY ^ 2 * vY - mY ^ 2 + mY ^ 4 - 3 * vY ^ 2) / (12 * mY ^ 2)

/-- Definitional unfolding of `ProbabilityTheory.arbTimeVarFormula`. -/
lemma arbTimeVarFormula_def (vQ mY vY k3Y : ℝ) :
    arbTimeVarFormula vQ mY vY k3Y =
      vQ - vY +
        (4 * mY * k3Y + 6 * mY ^ 2 * vY - mY ^ 2 + mY ^ 4 - 3 * vY ^ 2) / (12 * mY ^ 2) := by rfl

/-- Analyticity and first two factorial-cumulant derivatives of `excessPGF (complexPgf y) mY`
at `z = 1`, giving the mean and variance of the equilibrium excess arrivals $N_A$. -/
theorem excessPGF_mean_and_variance (y : Measure ℕ) [IsProbabilityMeasure y]
    {R₀ : ℝ} (hR₀ : 1 < R₀) (hsum : Summable fun k : ℕ ↦ y.real {k} * R₀ ^ k)
    (hmY : 0 < ∫ k : ℕ, (k : ℝ) ∂y) :
    let mY := ∫ k : ℕ, (k : ℝ) ∂y
    let vY := Var[fun k : ℕ ↦ (k : ℝ); y]
    let k3Y := ∫ k : ℕ, ((k : ℝ) - mY) ^ 3 ∂y
    AnalyticAt ℂ (excessPGF (complexPgf y) mY) 1 ∧
    deriv (excessPGF (complexPgf y) mY) 1 = (((vY / mY + mY - 1) / 2 : ℝ) : ℂ) ∧
    iteratedDeriv 2 (excessPGF (complexPgf y) mY) 1 +
        deriv (excessPGF (complexPgf y) mY) 1 -
        (deriv (excessPGF (complexPgf y) mY) 1) ^ 2 =
      (((4 * mY * k3Y + 6 * mY ^ 2 * vY - mY ^ 2 + mY ^ 4 - 3 * vY ^ 2) /
        (12 * mY ^ 2) : ℝ) : ℂ) := by
  intro mY vY k3Y
  set Y := complexPgf y
  have hY_an : AnalyticAt ℂ Y 1 :=
    analyticOnNhd_complexPgf_of_summable (zero_lt_one.trans hR₀) hsum 1 (by simp [hR₀])
  have hY0 : Y 1 = 1 := complexPgf_one y
  have hY1 : deriv Y 1 = (mY : ℂ) := deriv_complexPgf_one_eq y hR₀ hsum
  have hY2 : iteratedDeriv 2 Y 1 = ((vY + mY ^ 2 - mY : ℝ) : ℂ) :=
    iteratedDeriv_two_complexPgf_one y hR₀ hsum
  have hY3 : iteratedDeriv 3 Y 1 = ((k3Y + 3 * (mY - 1) * vY + mY * (mY - 1) * (mY - 2) : ℝ) : ℂ) :=
    iteratedDeriv_three_complexPgf_one y hR₀ hsum
  have hmY_ne : (mY : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hmY.ne'
  have hE_eq : excessPGF Y mY = fun z ↦ dslope Y 1 z / (mY : ℂ) := by
    ext z
    rw [excessPGF_def]
    by_cases hz : z = 1
    · subst hz; simp [dslope_same, hY1, hmY_ne]
    · simp only [hz, ↓reduceIte, dslope_of_ne _ hz, slope_def_field, hY0, div_div, mul_comm (z - 1)]
  have hE_an : AnalyticAt ℂ (excessPGF Y mY) 1 := by
    rw [hE_eq]; exact (hY_an.dslope 1).div analyticAt_const hmY_ne
  have hmul_eq : (fun z ↦ (mY : ℂ) * (z - 1) * excessPGF Y mY z) = fun z ↦ Y z - 1 := by
    ext z
    by_cases hz : z = 1
    · subst hz; simp [hY0]
    · simp [excessPGF_def, hz, mul_div_cancel₀ _ (mul_ne_zero hmY_ne (sub_ne_zero.mpr hz))]
  have hts : PowerSeries.C (mY : ℂ) * PowerSeries.X * TauCeti.taylorSeries (excessPGF Y mY) 1 =
      TauCeti.taylorSeries Y 1 - PowerSeries.C 1 := by
    have h1 := congrArg (fun f ↦ TauCeti.taylorSeries f 1) hmul_eq
    have hlin : AnalyticAt ℂ (fun z : ℂ ↦ (mY : ℂ) * (z - 1)) 1 :=
      analyticAt_const.mul (analyticAt_id.sub analyticAt_const)
    rw [show (fun z ↦ (mY : ℂ) * (z - 1) * excessPGF Y mY z) =
        (fun z ↦ (mY : ℂ) * (z - 1)) * excessPGF Y mY from rfl,
      TauCeti.taylorSeries_mul hlin hE_an,
      show (fun z : ℂ ↦ (mY : ℂ) * (z - 1)) = (fun _ ↦ (mY : ℂ)) * (fun z ↦ z - 1) from rfl,
      TauCeti.taylorSeries_mul analyticAt_const (analyticAt_id.sub analyticAt_const),
      TauCeti.taylorSeries_const, TauCeti.taylorSeries_sub_const] at h1
    have hsub : TauCeti.taylorSeries (fun z ↦ Y z - 1) 1 =
        TauCeti.taylorSeries Y 1 - PowerSeries.C 1 := by
      have ha := TauCeti.taylorSeries_add (f := fun z ↦ Y z - 1) (g := fun _ ↦ (1 : ℂ))
        (hY_an.sub (analyticAt_const (v := (1 : ℂ)))) (analyticAt_const (v := (1 : ℂ)))
      have heq' : (fun z ↦ Y z - 1) + (fun _ ↦ (1 : ℂ)) = Y := by ext z; simp
      rw [heq', TauCeti.taylorSeries_const] at ha
      exact eq_sub_of_add_eq ha.symm
    exact h1.trans hsub
  have hc2 := congrArg (PowerSeries.coeff 2) hts
  have hc3 := congrArg (PowerSeries.coeff 3) hts
  rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul 1, map_sub,
    coeff_taylorSeries_eq_iteratedDeriv_div hE_an 1,
    coeff_taylorSeries_eq_iteratedDeriv_div hY_an 2, PowerSeries.coeff_C] at hc2
  simp only [Nat.factorial, Nat.cast_mul, Nat.cast_one, iteratedDeriv_one,
    OfNat.ofNat_ne_zero, ↓reduceIte, sub_zero] at hc2
  rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul 2, map_sub,
    coeff_taylorSeries_eq_iteratedDeriv_div hE_an 2,
    coeff_taylorSeries_eq_iteratedDeriv_div hY_an 3, PowerSeries.coeff_C] at hc3
  simp only [Nat.factorial, Nat.cast_mul, Nat.cast_one, OfNat.ofNat_ne_zero, ↓reduceIte,
    sub_zero] at hc3
  have hE' : deriv (excessPGF Y mY) 1 = (((vY / mY + mY - 1) / 2 : ℝ) : ℂ) := by
    rw [hY2] at hc2
    push_cast at hc2 ⊢
    field_simp [hmY_ne] at hc2 ⊢
    linear_combination hc2
  have hE'' : iteratedDeriv 2 (excessPGF Y mY) 1 =
      (((k3Y + 3 * (mY - 1) * vY + mY * (mY - 1) * (mY - 2)) / (3 * mY) : ℝ) : ℂ) := by
    rw [hY3] at hc3
    push_cast at hc3 ⊢
    field_simp [hmY_ne] at hc3 ⊢
    linear_combination hc3
  refine ⟨hE_an, hE', ?_⟩
  rw [hE'', hE']
  push_cast
  field_simp [hmY_ne]
  ring

/-- **Distributional Little's Law**: for a nonnegative waiting-time distribution $\mu_W$ on
$\mathbb{R}_{\ge 0}$ and Poisson arrival rate $\lambda > 0$, the Poisson-mixed arbitrary-time
queue length $Q_t \sim \mathrm{mixedPoissonMeasure}(\mu_W.\mathrm{map}(\lambda \cdot))$ satisfies
$\mathbb{E}[z^{Q_t}] = \mathbb{E}[e^{-\lambda(1 - z) W}]$ for all $z \ge 0$, together with
Little's Law $\mathbb{E}[W] = \mathbb{E}[Q_t] / \lambda$ and the variance identity
$\mathrm{Var}[W] = (\mathrm{Var}[Q_t] - \mathbb{E}[Q_t]) / \lambda^2$. -/
theorem distributional_littles_law (μW : Measure ℝ≥0) [IsProbabilityMeasure μW]
    {lam : ℝ≥0} (hlam : 0 < lam) :
    let μQt := TauCeti.Probability.mixedPoissonMeasure (μW.map (fun w : ℝ≥0 ↦ lam * w))
    (∀ z : ℝ, 0 ≤ z →
      TauCeti.Probability.pgf id μQt z =
        ∫ w : ℝ≥0, Real.exp (-(lam : ℝ) * (1 - z) * (w : ℝ)) ∂μW) ∧
    (Integrable (fun w : ℝ≥0 ↦ (w : ℝ)) μW →
      ∫ w : ℝ≥0, (w : ℝ) ∂μW = (∫ k : ℕ, (k : ℝ) ∂μQt) / (lam : ℝ)) ∧
    (MemLp (fun w : ℝ≥0 ↦ (w : ℝ)) 2 μW →
      Var[fun w : ℝ≥0 ↦ (w : ℝ); μW] =
        (Var[fun k : ℕ ↦ (k : ℝ); μQt] - ∫ k : ℕ, (k : ℝ) ∂μQt) / (lam : ℝ) ^ 2) := by
  intro μQt
  have hlamR : (0 : ℝ) < (lam : ℝ) := NNReal.coe_pos.mpr hlam
  have hmeas_mul : Measurable (fun w : ℝ≥0 ↦ lam * w) := measurable_const.mul measurable_id
  have hprob_map : IsProbabilityMeasure (μW.map (fun w : ℝ≥0 ↦ lam * w)) :=
    (Measure.isProbabilityMeasure_map_iff hmeas_mul.aemeasurable).mpr inferInstance
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    rw [TauCeti.Probability.pgf_mixedPoissonMeasure _ hz, mgf,
      integral_map hmeas_mul.aemeasurable (by fun_prop)]
    refine integral_congr_ae (.of_forall fun w ↦ ?_)
    simp only [NNReal.coe_mul]
    congr 1; ring
  · intro _
    rw [TauCeti.Probability.integral_natCast_mixedPoissonMeasure,
      integral_map hmeas_mul.aemeasurable (by fun_prop)]
    simp only [NNReal.coe_mul, integral_const_mul]
    field_simp [hlamR.ne']
  · intro hml
    have hml_map : MemLp (fun x : ℝ≥0 ↦ (x : ℝ)) 2 (μW.map (fun w : ℝ≥0 ↦ lam * w)) := by
      have hcomp : MemLp ((fun x : ℝ≥0 ↦ (x : ℝ)) ∘ (fun w : ℝ≥0 ↦ lam * w)) 2 μW := by
        simpa [Function.comp_def, NNReal.coe_mul] using hml.const_mul (lam : ℝ)
      exact (memLp_map_measure_iff (by fun_prop) hmeas_mul.aemeasurable).mpr hcomp
    rw [TauCeti.Probability.variance_mixedPoissonMeasure _ hml_map,
      TauCeti.Probability.integral_natCast_mixedPoissonMeasure, add_sub_cancel_left,
      variance_map (by fun_prop) hmeas_mul.aemeasurable]
    have hfn : ((fun x : ℝ≥0 ↦ (x : ℝ)) ∘ fun w : ℝ≥0 ↦ lam * w) =
        fun w : ℝ≥0 ↦ (lam : ℝ) * (w : ℝ) := by ext w; simp
    rw [hfn, variance_const_mul]
    field_simp [hlamR.ne']

/-- Waiting-time mean and variance: combining `arbTimeMeanFormula`, `arbTimeVarFormula`, and
Distributional Little's Law yields $\mathbb{E}[W] = \bar{Q}_t / \lambda$ and
$\mathrm{Var}[W] = (\bar{\bar{Q}}_t - \bar{Q}_t) / \lambda^2$. -/
theorem waitingTime_mean_and_variance_eq (μW : Measure ℝ≥0) [IsProbabilityMeasure μW]
    {lam : ℝ≥0} (hlam : 0 < lam)
    (hml : MemLp (fun w : ℝ≥0 ↦ (w : ℝ)) 2 μW)
    {mQ vQ mY vY k3Y : ℝ}
    (hmQt : ∫ k : ℕ, (k : ℝ) ∂TauCeti.Probability.mixedPoissonMeasure
      (μW.map fun w : ℝ≥0 ↦ lam * w) = arbTimeMeanFormula mQ mY vY)
    (hvQt : Var[fun k : ℕ ↦ (k : ℝ); TauCeti.Probability.mixedPoissonMeasure
      (μW.map fun w : ℝ≥0 ↦ lam * w)] = arbTimeVarFormula vQ mY vY k3Y) :
    ∫ w : ℝ≥0, (w : ℝ) ∂μW = arbTimeMeanFormula mQ mY vY / (lam : ℝ) ∧
    Var[fun w : ℝ≥0 ↦ (w : ℝ); μW] =
      (arbTimeVarFormula vQ mY vY k3Y - arbTimeMeanFormula mQ mY vY) / (lam : ℝ) ^ 2 := by
  have hdll := distributional_littles_law μW hlam
  exact ⟨by rw [hdll.2.1 (hml.integrable one_le_two), hmQt],
    by rw [hdll.2.2 hml, hvQt, hmQt]⟩

/-! ### 4. Concrete $C = 1$ $M/D/1$ Witness -/

/-- Concrete $C = 1$ $M/D/1$ witness (deterministic service $S \equiv 1$, Poisson arrivals
$Y \sim \mathrm{Pois}(\rho)$ with $\rho = \lambda \in (0, 1)$, service time $1$):
verifies the closed-form Pollaczek–Khinchine mean $\mathbb{E}[Q] = \rho + \frac{\rho^2}{2(1-\rho)}$,
variance $\mathrm{Var}[Q]$, arbitrary-time queue mean $\bar{Q}_t = \frac{\rho}{2} +
\frac{\rho^2}{2(1-\rho)}$, waiting-time mean $\mathbb{E}[W] = \frac{1}{2(1-\rho)}$, and
waiting-time variance $\mathrm{Var}[W] = \frac{1 + 2\rho}{12(1-\rho)^2}$ (note that the residual
life variance $1/12$ plus the queueing delay variance gives $\frac{1 + 2\rho}{12(1-\rho)^2}$ when
combined with the $M/D/1$ sojourn identity). -/
theorem md1_bulkQueue_witness {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    let nonUnit : Fin (1 - 1) → ℂ := Fin.elim0
    bulkQueueMeanFormula 1 1 0 ρ ρ nonUnit = ((ρ + ρ ^ 2 / (2 * (1 - ρ)) : ℝ) : ℂ) ∧
    bulkQueueVarFormula 1 1 0 0 ρ ρ ρ nonUnit =
      ((ρ + ρ ^ 2 / (2 * (1 - ρ)) + ρ ^ 3 * (4 - ρ) / (12 * (1 - ρ) ^ 2) : ℝ) : ℂ) ∧
    arbTimeMeanFormula (ρ + ρ ^ 2 / (2 * (1 - ρ))) ρ ρ = ρ / 2 + ρ ^ 2 / (2 * (1 - ρ)) ∧
    arbTimeMeanFormula (ρ + ρ ^ 2 / (2 * (1 - ρ))) ρ ρ / ρ = (1 : ℝ) / (2 * (1 - ρ)) ∧
    (arbTimeVarFormula (ρ + ρ ^ 2 / (2 * (1 - ρ)) + ρ ^ 3 * (4 - ρ) / (12 * (1 - ρ) ^ 2))
        ρ ρ ρ -
      arbTimeMeanFormula (ρ + ρ ^ 2 / (2 * (1 - ρ))) ρ ρ) / ρ ^ 2 =
      (1 + 2 * ρ) / (12 * (1 - ρ) ^ 2) := by
  have h1 : (1 - ρ) ≠ 0 := sub_ne_zero.mpr hρ1.ne'
  have h0 : ρ ≠ 0 := hρ0.ne'
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [bulkQueueMeanFormula_def, Finset.sum_eq_zero fun i _ ↦ Fin.elim0 i, add_zero, Nat.cast_one]
    congr 1; field_simp [h1]; ring
  · rw [bulkQueueVarFormula_def, Finset.sum_eq_zero fun i _ ↦ Fin.elim0 i, sub_zero]
    congr 1; field_simp [h1]; ring
  · rw [arbTimeMeanFormula_def]; field_simp [h0, h1]; ring
  · rw [arbTimeMeanFormula_def]; field_simp [h0, h1]; ring
  · rw [arbTimeVarFormula_def, arbTimeMeanFormula_def]; field_simp [h0, h1]; ring

end WaitingTimeAndLittlesLaw

end ProbabilityTheory
