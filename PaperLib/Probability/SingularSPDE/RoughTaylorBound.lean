module

public import PaperLib.Probability.SingularSPDE.RoughTaylorForm

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Quantitative Taylor-Form Bounds and Uniform-Mesh Convergence

Under standard Lean axioms, quantitative estimates for the truncated Taylor-form approximation
`taylorFormApprox`
from `RoughTaylorForm`, providing the single-path and two-path defect bounds and uniform-mesh
convergence needed to close Lyons's Universal Limit Theorem:

- `abs_partialDeriv_sub_le`, `abs_fin_prod_sub_le`, `rpow_div_mul_three`:
  calculus and combinatorial helpers.
- `termConst`, `abs_taylorFormTerm_le`, `abs_taylorFormTerm_diag_le`,
  `abs_taylorFormTerm_sub_le`, `abs_taylorFormTerm_diag_sub_le`: uniform bounds on individual
  Taylor-form terms and their two-path differences.
- `norm_taylorFormApprox_le`, `norm_taylorFormApprox_sub_le`,
  `norm_taylorFormApprox_defect_le`, `norm_taylorFormApprox_defect_sub_le`: single-path and
  two-path increment and almost-multiplicativity defect bounds controlled by $\omega$.
- `uniformNodes`, `tendsto_tensorRangeProd_taylorFormApprox`: uniform-mesh convergence of
  `tensorRangeProd (taylorFormApprox V x y N)` to `smoothSignature N (augPath x y)`.
-/

@[expose] public section

open Filter Finset Real
open scoped Topology Nat

namespace ProbabilityTheory

/-! ### Calculus, product-difference, and exponent helpers -/

section Helpers

/-- Wrapper around `abs_polySigIntegral_le` transporting the level index along `k + ∑ a = L`. -/
theorem abs_polySigIntegral_le_of_eq {d N : ℕ} {z : ℝ → Fin d → ℝ} (hz : ContDiff ℝ 1 z)
    (k : ℕ) (a : Fin k → ℕ) (σ : (i : Fin k) → Fin (a i) → Fin d) (β : Fin k → Fin d)
    {L : ℕ} (hL : k + ∑ i : Fin k, a i = L) (hLN : L ≤ N) (s t : ℝ) :
    |polySigIntegral z s k a σ β s t| ≤
      (L ! : ℝ) * ‖smoothSignature N z s t ⟨L, Nat.lt_succ_of_le hLN⟩‖ := by
  have h1 := abs_polySigIntegral_le (N := N) hz k a σ β (by omega) s t
  have hfin : (⟨k + ∑ i : Fin k, a i, Nat.lt_succ_of_le (by omega)⟩ : Fin (N + 1)) =
      ⟨L, Nat.lt_succ_of_le hLN⟩ := Fin.ext hL
  have hnorm : ‖smoothSignature N z s t ⟨k + ∑ i : Fin k, a i, Nat.lt_succ_of_le (by omega)⟩‖ =
      ‖smoothSignature N z s t ⟨L, Nat.lt_succ_of_le hLN⟩‖ :=
    congrArg (fun idx : Fin (N + 1) ↦ ‖smoothSignature N z s t idx‖) hfin
  rw [hnorm, hL] at h1
  exact h1

/-- Wrapper around `abs_polySigIntegral_sub_le` transporting the level index along `k + ∑ a = L`. -/
theorem abs_polySigIntegral_sub_le_of_eq {d N : ℕ} {z₁ z₂ : ℝ → Fin d → ℝ}
    (hz₁ : ContDiff ℝ 1 z₁) (hz₂ : ContDiff ℝ 1 z₂)
    (k : ℕ) (a : Fin k → ℕ) (σ : (i : Fin k) → Fin (a i) → Fin d) (β : Fin k → Fin d)
    {L : ℕ} (hL : k + ∑ i : Fin k, a i = L) (hLN : L ≤ N) (s t : ℝ) :
    |polySigIntegral z₁ s k a σ β s t - polySigIntegral z₂ s k a σ β s t| ≤
      (L ! : ℝ) * ‖smoothSignature N z₁ s t ⟨L, Nat.lt_succ_of_le hLN⟩ -
        smoothSignature N z₂ s t ⟨L, Nat.lt_succ_of_le hLN⟩‖ := by
  have h1 := abs_polySigIntegral_sub_le (N := N) hz₁ hz₂ k a σ β (by omega) s t
  have hfin : (⟨k + ∑ i : Fin k, a i, Nat.lt_succ_of_le (by omega)⟩ : Fin (N + 1)) =
      ⟨L, Nat.lt_succ_of_le hLN⟩ := Fin.ext hL
  have hnorm : ‖smoothSignature N z₁ s t ⟨k + ∑ i : Fin k, a i, Nat.lt_succ_of_le (by omega)⟩ -
        smoothSignature N z₂ s t ⟨k + ∑ i : Fin k, a i, Nat.lt_succ_of_le (by omega)⟩‖ =
      ‖smoothSignature N z₁ s t ⟨L, Nat.lt_succ_of_le hLN⟩ -
        smoothSignature N z₂ s t ⟨L, Nat.lt_succ_of_le hLN⟩‖ :=
    congrArg (fun idx : Fin (N + 1) ↦ ‖smoothSignature N z₁ s t idx -
      smoothSignature N z₂ s t idx‖) hfin
  rw [hnorm, hL] at h1
  exact h1

/-- Lipschitz bound on `partialDeriv g n σ` whenever $g$ is $C^{n+1}$ with bounded $(n+1)$-th
derivative. -/
theorem abs_partialDeriv_sub_le {e n : ℕ} {C : ℝ} {g : (Fin e → ℝ) → ℝ}
    (hC : 0 ≤ C) (hg : ContDiff ℝ (1 + n : ℕ) g)
    (hbound : ∀ z, ‖iteratedFDeriv ℝ (1 + n) g z‖ ≤ C)
    (σ : Fin n → Fin e) (z₁ z₂ : Fin e → ℝ) :
    |partialDeriv g n σ z₁ - partialDeriv g n σ z₂| ≤ C * ‖z₁ - z₂‖ := by
  let h : (Fin e → ℝ) → ℝ := partialDeriv g n σ
  let ev : ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ Fin e → ℝ) ℝ →L[ℝ] ℝ :=
    ContinuousMultilinearMap.apply ℝ (fun _ : Fin n ↦ Fin e → ℝ) ℝ (fun p ↦ basisVec (σ p))
  have hcd1 : ContDiff ℝ 1 h :=
    ev.contDiff.comp (hg.iteratedFDeriv_right (i := n) (m := 1) (by norm_cast))
  have hdiff : ∀ z ∈ (Set.univ : Set (Fin e → ℝ)), DifferentiableAt ℝ h z :=
    fun z _ ↦ hcd1.differentiable one_ne_zero z
  have hprod : ∏ p : Fin n, ‖basisVec (σ p)‖ ≤ 1 := by
    have : ∀ s : Finset (Fin n), ∏ p ∈ s, ‖basisVec (σ p)‖ ≤ 1 := fun s ↦ by
      induction s using Finset.cons_induction with
      | empty => simp
      | cons x s _ ih =>
          rw [Finset.prod_cons]
          exact (mul_le_mul (norm_basisVec_le_one (σ x)) ih
            (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
    exact this Finset.univ
  have hfbd : ∀ z ∈ (Set.univ : Set (Fin e → ℝ)), ‖fderiv ℝ h z‖ ≤ C := fun z _ ↦ by
    rw [← norm_iteratedFDeriv_one]
    refine ContinuousMultilinearMap.opNorm_le_bound hC fun m ↦ ?_
    have hfun : h = fun w ↦ iteratedFDeriv ℝ n g w (fun p ↦ basisVec (σ p)) :=
      funext fun w ↦ partialDeriv_def g n σ w
    rw [hfun, iteratedFDeriv_eval_const (fun p ↦ basisVec (σ p)) 1 hg z m]
    calc ‖iteratedFDeriv ℝ (1 + n) g z (Fin.append m (fun p ↦ basisVec (σ p)))‖
        ≤ ‖iteratedFDeriv ℝ (1 + n) g z‖ *
            ∏ i : Fin (1 + n), ‖Fin.append m (fun p ↦ basisVec (σ p)) i‖ :=
          ContinuousMultilinearMap.le_opNorm _ _
      _ = ‖iteratedFDeriv ℝ (1 + n) g z‖ *
            ((∏ i : Fin 1, ‖m i‖) * ∏ p : Fin n, ‖basisVec (σ p)‖) := by
          rw [Fin.prod_univ_add]; congr 1
          exact congrArg₂ (· * ·)
            (Finset.prod_congr rfl fun i _ ↦ by simp)
            (Finset.prod_congr rfl fun p _ ↦ by simp)
      _ ≤ C * ((∏ i : Fin 1, ‖m i‖) * 1) :=
          mul_le_mul (hbound z)
            (mul_le_mul_of_nonneg_left hprod (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _))
            (by positivity) hC
      _ = C * ∏ i : Fin 1, ‖m i‖ := by ring
  simpa only [Real.norm_eq_abs, norm_sub_rev] using
    convex_univ.norm_image_sub_le_of_norm_fderiv_le hdiff hfbd
      (Set.mem_univ z₂) (Set.mem_univ z₁)

/-- Telescoping bound on the difference of two `Fin k` products. -/
theorem abs_fin_prod_sub_le : ∀ {k : ℕ} {f₁ f₂ : Fin k → ℝ} {C D : ℝ},
    0 ≤ C → 0 ≤ D → (∀ i, |f₁ i| ≤ C) → (∀ i, |f₂ i| ≤ C) → (∀ i, |f₁ i - f₂ i| ≤ D) →
    |(∏ i : Fin k, f₁ i) - (∏ i : Fin k, f₂ i)| ≤ (k : ℝ) * C ^ (k - 1) * D
  | 0, _, _, _, _, _, _, _, _, _ => by simp
  | k + 1, f₁, f₂, C, D, hC, hD, hf₁, hf₂, hdiff => by
      rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Nat.add_sub_cancel]
      have hsplit : f₁ 0 * (∏ i : Fin k, f₁ i.succ) - f₂ 0 * (∏ i : Fin k, f₂ i.succ) =
          (f₁ 0 - f₂ 0) * (∏ i : Fin k, f₁ i.succ) +
          f₂ 0 * ((∏ i : Fin k, f₁ i.succ) - (∏ i : Fin k, f₂ i.succ)) := by ring
      rw [hsplit]
      have hprod1 : |∏ i : Fin k, f₁ i.succ| ≤ C ^ k := by
        rw [Finset.abs_prod]
        calc ∏ i : Fin k, |f₁ i.succ| ≤ ∏ _i : Fin k, C :=
              Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) (fun i _ ↦ hf₁ i.succ)
          _ = C ^ k := by simp
      have h1 : |(f₁ 0 - f₂ 0) * (∏ i : Fin k, f₁ i.succ)| ≤ D * C ^ k := by
        rw [abs_mul]
        exact mul_le_mul (hdiff 0) hprod1 (abs_nonneg _) hD
      have hih := abs_fin_prod_sub_le hC hD (fun i ↦ hf₁ i.succ) (fun i ↦ hf₂ i.succ)
        (fun i ↦ hdiff i.succ)
      have h2 : |f₂ 0 * ((∏ i : Fin k, f₁ i.succ) - (∏ i : Fin k, f₂ i.succ))| ≤
          (k : ℝ) * C ^ k * D := by
        rw [abs_mul]
        cases k with
        | zero => simp
        | succ k' =>
            calc |f₂ 0| * |(∏ i : Fin (k' + 1), f₁ i.succ) - (∏ i : Fin (k' + 1), f₂ i.succ)|
                ≤ C * (((k' + 1 : ℕ) : ℝ) * C ^ k' * D) :=
                  mul_le_mul (hf₂ 0) (by simpa using hih) (abs_nonneg _) hC
              _ = ((k' + 1 : ℕ) : ℝ) * C ^ (k' + 1) * D := by rw [pow_succ]; ring
      refine (abs_add_le _ _).trans ?_
      push_cast
      linarith

/-- Product of three nonnegative real powers of $x \in [0, 1]$ with exponent sum $\ge \theta$. -/
theorem rpow_div_mul_three {x p θ a b c : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hp : 0 < p) (hθ : 0 < θ) (hb : 0 < b)
    (hexp : θ ≤ (a + b + c) / p) :
    x ^ (a / p) * x ^ (b / p) * x ^ (c / p) ≤ x ^ θ := by
  rcases hx0.eq_or_lt with rfl | hpos
  · rw [Real.zero_rpow (div_pos hb hp).ne', mul_zero, zero_mul, Real.zero_rpow hθ.ne']
  · rw [← Real.rpow_add hpos, ← Real.rpow_add hpos,
      show a / p + b / p + c / p = (a + b + c) / p by ring]
    exact Real.rpow_le_rpow_of_exponent_ge hpos hx1 hexp

/-- Product of two nonnegative real powers of $x \in [0, 1]$ with exponent sum $\ge \theta$. -/
theorem rpow_div_mul_two {x p θ a b : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hp : 0 < p) (hθ : 0 < θ) (hb : 0 < b) (hexp : θ ≤ (a + b) / p) :
    x ^ (a / p) * x ^ (b / p) ≤ x ^ θ := by
  have h := rpow_div_mul_three (c := 0) hx0 hx1 hp hθ hb (by rw [add_zero]; exact hexp)
  simpa only [zero_div, Real.rpow_zero, mul_one] using h

/-- Increment of $y$ is bounded by the level-1 signature of `augPath x y`. -/
theorem norm_sub_le_smoothSignature_augPath_one {d e N : ℕ} (hN : 1 ≤ N)
    {x : ℝ → Fin d → ℝ} {y : ℝ → Fin e → ℝ} (hx : ContDiff ℝ 1 x) (hy : ContDiff ℝ 1 y)
    (s t : ℝ) :
    ‖y t - y s‖ ≤ ‖smoothSignature N (augPath x y) s t ⟨1, Nat.lt_succ_of_le hN⟩‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦ ?_
  have h1 : smoothSignature N (augPath x y) s t ⟨1, Nat.lt_succ_of_le hN⟩
      (fun _ ↦ liftY (d := d) i) = y t i - y s i := by
    rw [smoothSignature_apply, smoothSignatureLevel_one (contDiff_augPath hx hy)]
    simp [augPath_liftY]
  simpa only [Pi.sub_apply, Real.norm_eq_abs, h1] using
    norm_le_pi_norm (smoothSignature N (augPath x y) s t ⟨1, Nat.lt_succ_of_le hN⟩)
      (fun _ ↦ liftY (d := d) i)

/-- Difference of increments of $y_1, y_2$ is bounded by the level-1 difference of augmented
signatures. -/
theorem norm_sub_sub_le_smoothSignature_augPath_one {d e N : ℕ} (hN : 1 ≤ N)
    {x₁ x₂ : ℝ → Fin d → ℝ} {y₁ y₂ : ℝ → Fin e → ℝ}
    (hx₁ : ContDiff ℝ 1 x₁) (hy₁ : ContDiff ℝ 1 y₁)
    (hx₂ : ContDiff ℝ 1 x₂) (hy₂ : ContDiff ℝ 1 y₂) (s t : ℝ) :
    ‖(y₁ t - y₁ s) - (y₂ t - y₂ s)‖ ≤
      ‖smoothSignature N (augPath x₁ y₁) s t ⟨1, Nat.lt_succ_of_le hN⟩ -
        smoothSignature N (augPath x₂ y₂) s t ⟨1, Nat.lt_succ_of_le hN⟩‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦ ?_
  have h1 : smoothSignature N (augPath x₁ y₁) s t ⟨1, Nat.lt_succ_of_le hN⟩
      (fun _ ↦ liftY (d := d) i) = y₁ t i - y₁ s i := by
    rw [smoothSignature_apply, smoothSignatureLevel_one (contDiff_augPath hx₁ hy₁)]
    simp [augPath_liftY]
  have h2 : smoothSignature N (augPath x₂ y₂) s t ⟨1, Nat.lt_succ_of_le hN⟩
      (fun _ ↦ liftY (d := d) i) = y₂ t i - y₂ s i := by
    rw [smoothSignature_apply, smoothSignatureLevel_one (contDiff_augPath hx₂ hy₂)]
    simp [augPath_liftY]
  simpa only [Pi.sub_apply, Real.norm_eq_abs, h1, h2] using
    norm_le_pi_norm (smoothSignature N (augPath x₁ y₁) s t ⟨1, Nat.lt_succ_of_le hN⟩ -
      smoothSignature N (augPath x₂ y₂) s t ⟨1, Nat.lt_succ_of_le hN⟩)
      (fun _ ↦ liftY (d := d) i)

/-- Cardinality of `boundedMultiIndices m R` is at most $(R + 1)^m$. -/
theorem card_boundedMultiIndices_le (m R : ℕ) :
    (boundedMultiIndices m R).card ≤ (R + 1) ^ m := by
  calc (boundedMultiIndices m R).card
      ≤ (Fintype.piFinset (fun _ : Fin m ↦ Finset.range (R + 1))).card :=
        Finset.card_le_card (Finset.filter_subset _ _)
    _ = (R + 1) ^ m := by simp [Fintype.card_piFinset]

/-- Cardinality of `exactMultiIndices k r` is at most $(r + 1)^k$. -/
theorem card_exactMultiIndices_le (k r : ℕ) :
    (exactMultiIndices k r).card ≤ (r + 1) ^ k :=
  (Finset.card_le_card (Finset.filter_subset _ _)).trans (card_boundedMultiIndices_le k r)

/-- Cardinality of the dependent index type `(i : Fin k) → Fin (a i) → Fin e`. -/
theorem card_depFin_le {k e : ℕ} (a : Fin k → ℕ) {r : ℕ} (ha : ∑ i : Fin k, a i ≤ r) :
    (Fintype.card ((i : Fin k) → Fin (a i) → Fin e) : ℝ) ≤ ((max 1 e : ℕ) : ℝ) ^ r := by
  have hcard : Fintype.card ((i : Fin k) → Fin (a i) → Fin e) = e ^ ∑ i : Fin k, a i := by
    simp [Fintype.card_pi, Finset.prod_pow_eq_pow_sum]
  rw [hcard]
  have h1 : e ≤ max 1 e := le_max_right 1 e
  have h2 : 1 ≤ max 1 e := le_max_left 1 e
  exact_mod_cast (Nat.pow_le_pow_left h1 _).trans (Nat.pow_le_pow_right (by omega) ha)

end Helpers

/-! ### Uniform single-path and two-path bounds on `taylorFormTerm` and `taylorFormApprox` -/

section TaylorTermBounds
variable {d e : ℕ}

/-- Explicit dimension-and-$M$-dependent constant dominating each `taylorFormTerm`. -/
noncomputable def termConst (d e N : ℕ) (M : ℝ) : ℝ :=
  (((max 1 d : ℕ) : ℝ) * ((max 1 e : ℕ) : ℝ)) ^ N *
    ((N + 1 : ℕ) : ℝ) ^ N * (max 1 M) ^ N * (N ! : ℝ)

@[simp]
theorem termConst_zero (d e : ℕ) (M : ℝ) : termConst d e 0 M = 1 := by
  simp [termConst]

theorem one_le_termConst (d e N : ℕ) (M : ℝ) : 1 ≤ termConst d e N M := by
  unfold termConst
  have hd : (1 : ℝ) ≤ ((max 1 d : ℕ) : ℝ) := by exact_mod_cast le_max_left 1 d
  have he : (1 : ℝ) ≤ ((max 1 e : ℕ) : ℝ) := by exact_mod_cast le_max_left 1 e
  have h1 : (1 : ℝ) ≤ (((max 1 d : ℕ) : ℝ) * ((max 1 e : ℕ) : ℝ)) ^ N :=
    one_le_pow₀ (by nlinarith)
  have h2 : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) ^ N := one_le_pow₀ (by exact_mod_cast Nat.succ_pos N)
  have h3 : (1 : ℝ) ≤ (max 1 M) ^ N := one_le_pow₀ (le_max_left 1 M)
  have h4 : (1 : ℝ) ≤ (N ! : ℝ) := by exact_mod_cast Nat.factorial_pos N
  nlinarith [mul_le_mul h1 h2 zero_le_one (by positivity),
    mul_le_mul h3 h4 zero_le_one (by positivity)]

theorem termConst_nonneg (d e N : ℕ) (M : ℝ) : 0 ≤ termConst d e N M :=
  zero_le_one.trans (one_le_termConst d e N M)

private lemma combinat_factor_le (d e N k L : ℕ) (hkL : k ≤ L) (hLN : L ≤ N) (M : ℝ) :
    ((max 1 d : ℕ) : ℝ) ^ k * ((L - k + 1 : ℕ) : ℝ) ^ k *
      ((max 1 e : ℕ) : ℝ) ^ (L - k) * (max 1 M) ^ k * (L ! : ℝ) ≤ termConst d e N M := by
  unfold termConst
  have hd1 : (1 : ℝ) ≤ ((max 1 d : ℕ) : ℝ) := by exact_mod_cast le_max_left 1 d
  have he1 : (1 : ℝ) ≤ ((max 1 e : ℕ) : ℝ) := by exact_mod_cast le_max_left 1 e
  have hM1 : (1 : ℝ) ≤ max 1 M := le_max_left 1 M
  have hde : ((max 1 d : ℕ) : ℝ) ^ k * ((max 1 e : ℕ) : ℝ) ^ (L - k) ≤
      (((max 1 d : ℕ) : ℝ) * ((max 1 e : ℕ) : ℝ)) ^ N := by
    rw [mul_pow]
    exact mul_le_mul (pow_le_pow_right₀ hd1 (by omega)) (pow_le_pow_right₀ he1 (by omega))
      (by positivity) (by positivity)
  have hN1 : ((L - k + 1 : ℕ) : ℝ) ^ k ≤ ((N + 1 : ℕ) : ℝ) ^ N :=
    (pow_le_pow_left₀ (by positivity) (by exact_mod_cast show L - k + 1 ≤ N + 1 by omega) k).trans
      (pow_le_pow_right₀ (by exact_mod_cast Nat.succ_pos N) (by omega))
  have hM : (max 1 M) ^ k ≤ (max 1 M) ^ N := pow_le_pow_right₀ hM1 (by omega)
  have hfac : (L ! : ℝ) ≤ (N ! : ℝ) := by exact_mod_cast Nat.factorial_le hLN
  calc ((max 1 d : ℕ) : ℝ) ^ k * ((L - k + 1 : ℕ) : ℝ) ^ k *
          ((max 1 e : ℕ) : ℝ) ^ (L - k) * (max 1 M) ^ k * (L ! : ℝ)
      = (((max 1 d : ℕ) : ℝ) ^ k * ((max 1 e : ℕ) : ℝ) ^ (L - k)) *
          ((L - k + 1 : ℕ) : ℝ) ^ k * (max 1 M) ^ k * (L ! : ℝ) := by ring
    _ ≤ ((((max 1 d : ℕ) : ℝ) * ((max 1 e : ℕ) : ℝ)) ^ N) *
          ((N + 1 : ℕ) : ℝ) ^ N * (max 1 M) ^ N * (N ! : ℝ) := by
        gcongr

/-- Uniform norm bound on a single `taylorFormTerm V x y s s t k L w` in terms of
`smoothSignature N (augPath x y) s t ⟨L, _⟩`. -/
theorem abs_taylorFormTerm_le
    {V : (Fin e → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin e → ℝ)} {γ M : ℝ} {N : ℕ}
    (hV : IsLipGamma γ M V) (hord : lipGammaOrder γ = N)
    {x : ℝ → Fin d → ℝ} {y : ℝ → Fin e → ℝ} (hx : ContDiff ℝ 1 x) (hy : ContDiff ℝ 1 y)
    (s t : ℝ) {k L : ℕ} (hkL : k ≤ L) (hLN : L ≤ N) (w : Fin k → Fin (d + e)) :
    |taylorFormTerm V x y s s t k L w| ≤
      termConst d e N M * ‖smoothSignature N (augPath x y) s t ⟨L, Nat.lt_succ_of_le hLN⟩‖ := by
  set M' := max 1 M
  have hM'1 : 1 ≤ M' := le_max_left 1 M
  have hM'0 : 0 ≤ M' := zero_le_one.trans hM'1
  rw [taylorFormTerm_def]
  simp only [hkL, ↓reduceIte]
  have hinner : ∀ (β : Fin k → Fin d) (a : Fin k → ℕ), a ∈ exactMultiIndices k (L - k) →
      |∑ σ : (i : Fin k) → Fin (a i) → Fin e,
        (∏ i : Fin k, (((a i) ! : ℝ)⁻¹ *
          partialDeriv (vfMat V (w i) (β i)) (a i) (σ i) (y s))) *
        polySigIntegral (augPath x y) s k a
          (fun i p ↦ liftY (σ i p)) (fun i ↦ liftX (β i)) s t| ≤
      ((max 1 e : ℕ) : ℝ) ^ (L - k) * M' ^ k * (L ! : ℝ) *
        ‖smoothSignature N (augPath x y) s t ⟨L, Nat.lt_succ_of_le hLN⟩‖ := fun β a ha ↦ by
    rw [mem_exactMultiIndices] at ha
    have hL_eq : k + ∑ i : Fin k, a i = L := by omega
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hσ : ∀ σ : (i : Fin k) → Fin (a i) → Fin e,
        |(∏ i : Fin k, (((a i) ! : ℝ)⁻¹ *
            partialDeriv (vfMat V (w i) (β i)) (a i) (σ i) (y s))) *
          polySigIntegral (augPath x y) s k a
            (fun i p ↦ liftY (σ i p)) (fun i ↦ liftX (β i)) s t| ≤
        M' ^ k * (L ! : ℝ) *
          ‖smoothSignature N (augPath x y) s t ⟨L, Nat.lt_succ_of_le hLN⟩‖ := fun σ ↦ by
      rw [abs_mul]
      have hprod : |∏ i : Fin k, (((a i) ! : ℝ)⁻¹ *
            partialDeriv (vfMat V (w i) (β i)) (a i) (σ i) (y s))| ≤ M' ^ k := by
        rw [Finset.abs_prod]
        calc ∏ i : Fin k, |((a i) ! : ℝ)⁻¹ *
                partialDeriv (vfMat V (w i) (β i)) (a i) (σ i) (y s)|
            ≤ ∏ _i : Fin k, M' := Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ by
              have hai : a i ≤ lipGammaOrder γ := by
                have hle := Finset.single_le_sum (f := a) (fun _ _ ↦ Nat.zero_le _)
                  (Finset.mem_univ i)
                omega
              have hv := isLipGamma_vfMat hV (w i) (β i)
              have hpd := abs_partialDeriv_le hM'0 (hv.2.2.2.1 (a i) hai) (σ i) (y s)
              have hinv : |((a i) ! : ℝ)⁻¹| ≤ 1 := by
                rw [abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
                exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.factorial_pos (a i))
              rw [abs_mul]
              exact (mul_le_mul hinv hpd (abs_nonneg _) zero_le_one).trans_eq (one_mul M')
          _ = M' ^ k := by simp
      have hsig : |polySigIntegral (augPath x y) s k a
            (fun i p ↦ liftY (σ i p)) (fun i ↦ liftX (β i)) s t| ≤
          (L ! : ℝ) * ‖smoothSignature N (augPath x y) s t ⟨L, Nat.lt_succ_of_le hLN⟩‖ :=
        abs_polySigIntegral_le_of_eq (contDiff_augPath hx hy) k a
          (fun i p ↦ liftY (σ i p)) (fun i ↦ liftX (β i)) hL_eq hLN s t
      exact (mul_le_mul hprod hsig (abs_nonneg _) (pow_nonneg hM'0 k)).trans_eq (by ring)
    calc ∑ σ : (i : Fin k) → Fin (a i) → Fin e, _
        ≤ ∑ _σ : (i : Fin k) → Fin (a i) → Fin e,
            M' ^ k * (L ! : ℝ) *
              ‖smoothSignature N (augPath x y) s t ⟨L, Nat.lt_succ_of_le hLN⟩‖ :=
          Finset.sum_le_sum fun σ _ ↦ hσ σ
      _ = (Fintype.card ((i : Fin k) → Fin (a i) → Fin e) : ℝ) *
            (M' ^ k * (L ! : ℝ) *
              ‖smoothSignature N (augPath x y) s t ⟨L, Nat.lt_succ_of_le hLN⟩‖) := by
          simp
      _ ≤ ((max 1 e : ℕ) : ℝ) ^ (L - k) *
            (M' ^ k * (L ! : ℝ) *
              ‖smoothSignature N (augPath x y) s t ⟨L, Nat.lt_succ_of_le hLN⟩‖) :=
          mul_le_mul_of_nonneg_right (card_depFin_le a ha.le) (by positivity)
      _ = ((max 1 e : ℕ) : ℝ) ^ (L - k) * M' ^ k * (L ! : ℝ) *
            ‖smoothSignature N (augPath x y) s t ⟨L, Nat.lt_succ_of_le hLN⟩‖ := by ring
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ β : Fin k → Fin d, |∑ a ∈ exactMultiIndices k (L - k), _|
      ≤ ∑ β : Fin k → Fin d, ∑ a ∈ exactMultiIndices k (L - k), _ :=
        Finset.sum_le_sum fun β _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _β : Fin k → Fin d, ∑ _a ∈ exactMultiIndices k (L - k),
          ((max 1 e : ℕ) : ℝ) ^ (L - k) * M' ^ k * (L ! : ℝ) *
            ‖smoothSignature N (augPath x y) s t ⟨L, Nat.lt_succ_of_le hLN⟩‖ :=
        Finset.sum_le_sum fun β _ ↦ Finset.sum_le_sum fun a ha ↦ hinner β a ha
    _ = ((d ^ k : ℕ) : ℝ) * ((exactMultiIndices k (L - k)).card : ℝ) *
          (((max 1 e : ℕ) : ℝ) ^ (L - k) * M' ^ k * (L ! : ℝ) *
            ‖smoothSignature N (augPath x y) s t ⟨L, Nat.lt_succ_of_le hLN⟩‖) := by
        simp [mul_assoc]
    _ ≤ ((max 1 d : ℕ) : ℝ) ^ k * ((L - k + 1 : ℕ) : ℝ) ^ k *
          (((max 1 e : ℕ) : ℝ) ^ (L - k) * M' ^ k * (L ! : ℝ) *
            ‖smoothSignature N (augPath x y) s t ⟨L, Nat.lt_succ_of_le hLN⟩‖) := by
        have hd : ((d ^ k : ℕ) : ℝ) ≤ ((max 1 d : ℕ) : ℝ) ^ k := by
          exact_mod_cast Nat.pow_le_pow_left (le_max_right 1 d) k
        have ha : ((exactMultiIndices k (L - k)).card : ℝ) ≤ ((L - k + 1 : ℕ) : ℝ) ^ k := by
          exact_mod_cast card_exactMultiIndices_le k (L - k)
        gcongr
    _ = (((max 1 d : ℕ) : ℝ) ^ k * ((L - k + 1 : ℕ) : ℝ) ^ k *
          ((max 1 e : ℕ) : ℝ) ^ (L - k) * M' ^ k * (L ! : ℝ)) *
          ‖smoothSignature N (augPath x y) s t ⟨L, Nat.lt_succ_of_le hLN⟩‖ := by ring
    _ ≤ termConst d e N M *
          ‖smoothSignature N (augPath x y) s t ⟨L, Nat.lt_succ_of_le hLN⟩‖ :=
        mul_le_mul_of_nonneg_right (combinat_factor_le d e N k L hkL hLN M) (norm_nonneg _)

/-- Uniform norm bound on the diagonal term $L = k$ of `taylorFormTerm` in terms of the driver
signature `smoothSignature N x a₁ a₂ ⟨k, _⟩`. -/
theorem abs_taylorFormTerm_diag_le
    {V : (Fin e → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin e → ℝ)} {γ M : ℝ} {N : ℕ}
    (hV : IsLipGamma γ M V)
    {x : ℝ → Fin d → ℝ} {y : ℝ → Fin e → ℝ} (hx : ContDiff ℝ 1 x) (hy : ContDiff ℝ 1 y)
    (base a₁ a₂ : ℝ) {k : ℕ} (hkN : k ≤ N) (w : Fin k → Fin (d + e)) :
    |taylorFormTerm V x y base a₁ a₂ k k w| ≤
      termConst d e N M * ‖smoothSignature N x a₁ a₂ ⟨k, Nat.lt_succ_of_le hkN⟩‖ := by
  set M' := max 1 M
  have hM'0 : 0 ≤ M' := zero_le_one.trans (le_max_left 1 M)
  rw [taylorFormTerm_diag_eq V hx hy base a₁ a₂ k w]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ β : Fin k → Fin d,
      |(∏ i : Fin k, vfMat V (w i) (β i) (y base)) * smoothSignatureLevel x k a₁ a₂ β| ≤
      M' ^ k * ‖smoothSignature N x a₁ a₂ ⟨k, Nat.lt_succ_of_le hkN⟩‖ := fun β ↦ by
    rw [abs_mul]
    have hprod : |∏ i : Fin k, vfMat V (w i) (β i) (y base)| ≤ M' ^ k := by
      rw [Finset.abs_prod]
      calc ∏ i : Fin k, |vfMat V (w i) (β i) (y base)|
          ≤ ∏ _i : Fin k, M' := Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ by
            have hv := isLipGamma_vfMat hV (w i) (β i)
            simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using
              hv.2.2.2.1 0 (Nat.zero_le _) (y base)
        _ = M' ^ k := by simp
    have hsig : |smoothSignatureLevel x k a₁ a₂ β| ≤
        ‖smoothSignature N x a₁ a₂ ⟨k, Nat.lt_succ_of_le hkN⟩‖ :=
      norm_le_pi_norm (smoothSignature N x a₁ a₂ ⟨k, Nat.lt_succ_of_le hkN⟩) β
    exact mul_le_mul hprod hsig (abs_nonneg _) (pow_nonneg hM'0 k)
  calc ∑ β : Fin k → Fin d, _
      ≤ ∑ _β : Fin k → Fin d, M' ^ k * ‖smoothSignature N x a₁ a₂ ⟨k, Nat.lt_succ_of_le hkN⟩‖ :=
        Finset.sum_le_sum fun β _ ↦ hterm β
    _ = ((d ^ k : ℕ) : ℝ) * M' ^ k * ‖smoothSignature N x a₁ a₂ ⟨k, Nat.lt_succ_of_le hkN⟩‖ := by
        simp [mul_assoc]
    _ ≤ ((max 1 d : ℕ) : ℝ) ^ k * M' ^ k *
          ‖smoothSignature N x a₁ a₂ ⟨k, Nat.lt_succ_of_le hkN⟩‖ := by
        have hd : ((d ^ k : ℕ) : ℝ) ≤ ((max 1 d : ℕ) : ℝ) ^ k := by
          exact_mod_cast Nat.pow_le_pow_left (le_max_right 1 d) k
        gcongr
    _ ≤ termConst d e N M * ‖smoothSignature N x a₁ a₂ ⟨k, Nat.lt_succ_of_le hkN⟩‖ := by
        have hc := combinat_factor_le d e N k k le_rfl hkN M
        simp only [Nat.sub_self, zero_add, pow_zero, mul_one, Nat.cast_one, one_pow] at hc
        have hfac1 : (1 : ℝ) ≤ (k ! : ℝ) := by exact_mod_cast Nat.factorial_pos k
        have hle : ((max 1 d : ℕ) : ℝ) ^ k * M' ^ k ≤ termConst d e N M := by
          calc ((max 1 d : ℕ) : ℝ) ^ k * M' ^ k
              ≤ ((max 1 d : ℕ) : ℝ) ^ k * M' ^ k * (k ! : ℝ) :=
                le_mul_of_one_le_right (by positivity) hfac1
            _ ≤ termConst d e N M := hc
        exact mul_le_mul_of_nonneg_right hle (norm_nonneg _)

/-- Uniform two-path difference bound on `taylorFormTerm V x₁ y₁ s s t k L w -
taylorFormTerm V x₂ y₂ s s t k L w` for any $k \le L \le N$. -/
theorem abs_taylorFormTerm_sub_le
    {V : (Fin e → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin e → ℝ)} {γ M : ℝ} {N : ℕ}
    (hV : IsLipGamma γ M V) (hord : lipGammaOrder γ = N)
    {x₁ x₂ : ℝ → Fin d → ℝ} {y₁ y₂ : ℝ → Fin e → ℝ}
    (hx₁ : ContDiff ℝ 1 x₁) (hy₁ : ContDiff ℝ 1 y₁)
    (hx₂ : ContDiff ℝ 1 x₂) (hy₂ : ContDiff ℝ 1 y₂)
    (s t : ℝ) {k L : ℕ} (hkL : k ≤ L) (hLN : L ≤ N) (w : Fin k → Fin (d + e)) :
    |taylorFormTerm V x₁ y₁ s s t k L w - taylorFormTerm V x₂ y₂ s s t k L w| ≤
      (N : ℝ) * termConst d e N M * ‖y₁ s - y₂ s‖ *
        ‖smoothSignature N (augPath x₁ y₁) s t ⟨L, Nat.lt_succ_of_le hLN⟩‖ +
      termConst d e N M *
        ‖smoothSignature N (augPath x₁ y₁) s t ⟨L, Nat.lt_succ_of_le hLN⟩ -
          smoothSignature N (augPath x₂ y₂) s t ⟨L, Nat.lt_succ_of_le hLN⟩‖ := by
  by_cases hk0 : k = 0
  · subst hk0
    cases L with
    | zero =>
        simp only [taylorFormTerm_zero_zero, sub_self, abs_zero]
        positivity [termConst_nonneg d e N M]
    | succ L' =>
        simp only [taylorFormTerm_zero_succ, sub_self, abs_zero]
        positivity [termConst_nonneg d e N M]
  · have hk_pos : 1 ≤ k := Nat.pos_of_ne_zero hk0
    set M' := max 1 M
    have hM'1 : 1 ≤ M' := le_max_left 1 M
    have hM'0 : 0 ≤ M' := zero_le_one.trans hM'1
    rw [taylorFormTerm_def, taylorFormTerm_def]
    simp only [hkL, ↓reduceIte, ← Finset.sum_sub_distrib]
    have hinner : ∀ (β : Fin k → Fin d) (a : Fin k → ℕ), a ∈ exactMultiIndices k (L - k) →
        |∑ σ : (i : Fin k) → Fin (a i) → Fin e,
          ((∏ i : Fin k, (((a i) ! : ℝ)⁻¹ *
              partialDeriv (vfMat V (w i) (β i)) (a i) (σ i) (y₁ s))) *
            polySigIntegral (augPath x₁ y₁) s k a
              (fun i p ↦ liftY (σ i p)) (fun i ↦ liftX (β i)) s t -
           (∏ i : Fin k, (((a i) ! : ℝ)⁻¹ *
              partialDeriv (vfMat V (w i) (β i)) (a i) (σ i) (y₂ s))) *
            polySigIntegral (augPath x₂ y₂) s k a
              (fun i p ↦ liftY (σ i p)) (fun i ↦ liftX (β i)) s t)| ≤
        ((max 1 e : ℕ) : ℝ) ^ (L - k) * M' ^ k * (L ! : ℝ) *
          ((N : ℝ) * ‖y₁ s - y₂ s‖ *
            ‖smoothSignature N (augPath x₁ y₁) s t ⟨L, Nat.lt_succ_of_le hLN⟩‖ +
           ‖smoothSignature N (augPath x₁ y₁) s t ⟨L, Nat.lt_succ_of_le hLN⟩ -
            smoothSignature N (augPath x₂ y₂) s t ⟨L, Nat.lt_succ_of_le hLN⟩‖) :=
      fun β a ha ↦ by
      rw [mem_exactMultiIndices] at ha
      have hL_eq : k + ∑ i : Fin k, a i = L := by omega
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hσ : ∀ σ : (i : Fin k) → Fin (a i) → Fin e,
          |(∏ i : Fin k, (((a i) ! : ℝ)⁻¹ *
              partialDeriv (vfMat V (w i) (β i)) (a i) (σ i) (y₁ s))) *
            polySigIntegral (augPath x₁ y₁) s k a
              (fun i p ↦ liftY (σ i p)) (fun i ↦ liftX (β i)) s t -
           (∏ i : Fin k, (((a i) ! : ℝ)⁻¹ *
              partialDeriv (vfMat V (w i) (β i)) (a i) (σ i) (y₂ s))) *
            polySigIntegral (augPath x₂ y₂) s k a
              (fun i p ↦ liftY (σ i p)) (fun i ↦ liftX (β i)) s t| ≤
          M' ^ k * (L ! : ℝ) *
            ((N : ℝ) * ‖y₁ s - y₂ s‖ *
              ‖smoothSignature N (augPath x₁ y₁) s t ⟨L, Nat.lt_succ_of_le hLN⟩‖ +
             ‖smoothSignature N (augPath x₁ y₁) s t ⟨L, Nat.lt_succ_of_le hLN⟩ -
              smoothSignature N (augPath x₂ y₂) s t ⟨L, Nat.lt_succ_of_le hLN⟩‖) := fun σ ↦ by
        let P₁ := ∏ i : Fin k, (((a i) ! : ℝ)⁻¹ *
          partialDeriv (vfMat V (w i) (β i)) (a i) (σ i) (y₁ s))
        let P₂ := ∏ i : Fin k, (((a i) ! : ℝ)⁻¹ *
          partialDeriv (vfMat V (w i) (β i)) (a i) (σ i) (y₂ s))
        let I₁ := polySigIntegral (augPath x₁ y₁) s k a
          (fun i p ↦ liftY (σ i p)) (fun i ↦ liftX (β i)) s t
        let I₂ := polySigIntegral (augPath x₂ y₂) s k a
          (fun i p ↦ liftY (σ i p)) (fun i ↦ liftX (β i)) s t
        change |P₁ * I₁ - P₂ * I₂| ≤ _
        rw [show P₁ * I₁ - P₂ * I₂ = (P₁ - P₂) * I₁ + P₂ * (I₁ - I₂) by ring]
        have hfac_bd : ∀ (y : ℝ → Fin e → ℝ) (i : Fin k),
            |((a i) ! : ℝ)⁻¹ * partialDeriv (vfMat V (w i) (β i)) (a i) (σ i) (y s)| ≤ M' :=
          fun y i ↦ by
            have hai : a i ≤ lipGammaOrder γ := by
              have hle := Finset.single_le_sum (f := a) (fun _ _ ↦ Nat.zero_le _)
                (Finset.mem_univ i)
              omega
            have hv := isLipGamma_vfMat hV (w i) (β i)
            have hinv : |((a i) ! : ℝ)⁻¹| ≤ 1 := by
              rw [abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
              exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.factorial_pos (a i))
            rw [abs_mul]
            exact (mul_le_mul hinv (abs_partialDeriv_le hM'0 (hv.2.2.2.1 (a i) hai) (σ i) (y s))
              (abs_nonneg _) zero_le_one).trans_eq (one_mul M')
        have hfac_diff : ∀ i : Fin k,
            |((a i) ! : ℝ)⁻¹ * partialDeriv (vfMat V (w i) (β i)) (a i) (σ i) (y₁ s) -
             ((a i) ! : ℝ)⁻¹ * partialDeriv (vfMat V (w i) (β i)) (a i) (σ i) (y₂ s)| ≤
            M' * ‖y₁ s - y₂ s‖ := fun i ↦ by
          have hai1 : 1 + a i ≤ lipGammaOrder γ := by
            have hle := Finset.single_le_sum (f := a) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
            omega
          have hv := isLipGamma_vfMat hV (w i) (β i)
          have hcd : ContDiff ℝ (1 + a i : ℕ) (vfMat V (w i) (β i)) :=
            hv.2.2.1.of_le (WithTop.coe_le_coe.mpr (ENat.natCast_le_natCast.mpr hai1))
          have hlip := abs_partialDeriv_sub_le hM'0 hcd (hv.2.2.2.1 (1 + a i) hai1)
            (σ i) (y₁ s) (y₂ s)
          have hinv : |((a i) ! : ℝ)⁻¹| ≤ 1 := by
            rw [abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
            exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.factorial_pos (a i))
          rw [← mul_sub, abs_mul]
          exact (mul_le_mul hinv hlip (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
        have hPdiff : |P₁ - P₂| ≤ (N : ℝ) * M' ^ k * ‖y₁ s - y₂ s‖ := by
          have h1 := abs_fin_prod_sub_le hM'0 (mul_nonneg hM'0 (norm_nonneg _))
            (hfac_bd y₁) (hfac_bd y₂) hfac_diff
          have hk_eq : M' ^ (k - 1) * (M' * ‖y₁ s - y₂ s‖) = M' ^ k * ‖y₁ s - y₂ s‖ := by
            rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel hk_pos]
          have hkN : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast hkL.trans hLN
          calc |P₁ - P₂| ≤ (k : ℝ) * M' ^ (k - 1) * (M' * ‖y₁ s - y₂ s‖) := h1
            _ = (k : ℝ) * (M' ^ k * ‖y₁ s - y₂ s‖) := by rw [mul_assoc, hk_eq]
            _ ≤ (N : ℝ) * (M' ^ k * ‖y₁ s - y₂ s‖) :=
                mul_le_mul_of_nonneg_right hkN (by positivity)
            _ = (N : ℝ) * M' ^ k * ‖y₁ s - y₂ s‖ := by ring
        have hP₂ : |P₂| ≤ M' ^ k := by
          rw [Finset.abs_prod]
          exact (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ hfac_bd y₂ i).trans_eq
            (by simp)
        have hI₁ : |I₁| ≤ (L ! : ℝ) *
            ‖smoothSignature N (augPath x₁ y₁) s t ⟨L, Nat.lt_succ_of_le hLN⟩‖ :=
          abs_polySigIntegral_le_of_eq (contDiff_augPath hx₁ hy₁) k a
            (fun i p ↦ liftY (σ i p)) (fun i ↦ liftX (β i)) hL_eq hLN s t
        have hIdiff : |I₁ - I₂| ≤ (L ! : ℝ) *
            ‖smoothSignature N (augPath x₁ y₁) s t ⟨L, Nat.lt_succ_of_le hLN⟩ -
              smoothSignature N (augPath x₂ y₂) s t ⟨L, Nat.lt_succ_of_le hLN⟩‖ :=
          abs_polySigIntegral_sub_le_of_eq (contDiff_augPath hx₁ hy₁) (contDiff_augPath hx₂ hy₂)
            k a (fun i p ↦ liftY (σ i p)) (fun i ↦ liftX (β i)) hL_eq hLN s t
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul]
        have hm1 := mul_le_mul hPdiff hI₁ (abs_nonneg _) (by positivity)
        have hm2 := mul_le_mul hP₂ hIdiff (abs_nonneg _) (pow_nonneg hM'0 k)
        linarith
      let B0 := M' ^ k * (L ! : ℝ) *
        ((N : ℝ) * ‖y₁ s - y₂ s‖ *
            ‖smoothSignature N (augPath x₁ y₁) s t ⟨L, Nat.lt_succ_of_le hLN⟩‖ +
          ‖smoothSignature N (augPath x₁ y₁) s t ⟨L, Nat.lt_succ_of_le hLN⟩ -
            smoothSignature N (augPath x₂ y₂) s t ⟨L, Nat.lt_succ_of_le hLN⟩‖)
      have hB0 : 0 ≤ B0 := by positivity
      calc ∑ σ : (i : Fin k) → Fin (a i) → Fin e, _
          ≤ ∑ _σ : (i : Fin k) → Fin (a i) → Fin e, B0 := Finset.sum_le_sum fun σ _ ↦ hσ σ
        _ = (Fintype.card ((i : Fin k) → Fin (a i) → Fin e) : ℝ) * B0 := by simp
        _ ≤ ((max 1 e : ℕ) : ℝ) ^ (L - k) * B0 :=
            mul_le_mul_of_nonneg_right (card_depFin_le a ha.le) hB0
        _ = _ := by dsimp only [B0]; ring
    let B := (N : ℝ) * ‖y₁ s - y₂ s‖ *
        ‖smoothSignature N (augPath x₁ y₁) s t ⟨L, Nat.lt_succ_of_le hLN⟩‖ +
      ‖smoothSignature N (augPath x₁ y₁) s t ⟨L, Nat.lt_succ_of_le hLN⟩ -
        smoothSignature N (augPath x₂ y₂) s t ⟨L, Nat.lt_succ_of_le hLN⟩‖
    have hB0 : 0 ≤ B := by positivity
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ β : Fin k → Fin d, |∑ a ∈ exactMultiIndices k (L - k), _|
        ≤ ∑ β : Fin k → Fin d, ∑ a ∈ exactMultiIndices k (L - k), _ :=
          Finset.sum_le_sum fun β _ ↦ Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _β : Fin k → Fin d, ∑ _a ∈ exactMultiIndices k (L - k),
            ((max 1 e : ℕ) : ℝ) ^ (L - k) * M' ^ k * (L ! : ℝ) * B :=
          Finset.sum_le_sum fun β _ ↦ Finset.sum_le_sum fun a ha ↦ hinner β a ha
      _ = ((d ^ k : ℕ) : ℝ) * ((exactMultiIndices k (L - k)).card : ℝ) *
            (((max 1 e : ℕ) : ℝ) ^ (L - k) * M' ^ k * (L ! : ℝ) * B) := by simp [mul_assoc]
      _ ≤ ((max 1 d : ℕ) : ℝ) ^ k * ((L - k + 1 : ℕ) : ℝ) ^ k *
            (((max 1 e : ℕ) : ℝ) ^ (L - k) * M' ^ k * (L ! : ℝ) * B) := by
          have hd : ((d ^ k : ℕ) : ℝ) ≤ ((max 1 d : ℕ) : ℝ) ^ k := by
            exact_mod_cast Nat.pow_le_pow_left (le_max_right 1 d) k
          have ha : ((exactMultiIndices k (L - k)).card : ℝ) ≤ ((L - k + 1 : ℕ) : ℝ) ^ k := by
            exact_mod_cast card_exactMultiIndices_le k (L - k)
          gcongr
      _ = (((max 1 d : ℕ) : ℝ) ^ k * ((L - k + 1 : ℕ) : ℝ) ^ k *
            ((max 1 e : ℕ) : ℝ) ^ (L - k) * M' ^ k * (L ! : ℝ)) * B := by ring
      _ ≤ termConst d e N M * B :=
          mul_le_mul_of_nonneg_right (combinat_factor_le d e N k L hkL hLN M) hB0
      _ = _ := by dsimp only [B]; ring

/-- Uniform two-path difference bound on the diagonal term $L = k$ of `taylorFormTerm` in terms
of the driver signatures `smoothSignature N x₁` and `smoothSignature N x₂`. -/
theorem abs_taylorFormTerm_diag_sub_le
    {V : (Fin e → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin e → ℝ)} {γ M : ℝ} {N : ℕ}
    (hV : IsLipGamma γ M V) (hord : lipGammaOrder γ = N)
    {x₁ x₂ : ℝ → Fin d → ℝ} {y₁ y₂ : ℝ → Fin e → ℝ}
    (hx₁ : ContDiff ℝ 1 x₁) (hy₁ : ContDiff ℝ 1 y₁)
    (hx₂ : ContDiff ℝ 1 x₂) (hy₂ : ContDiff ℝ 1 y₂)
    (base a₁ a₂ : ℝ) {k : ℕ} (hkN : k ≤ N) (w : Fin k → Fin (d + e)) :
    |taylorFormTerm V x₁ y₁ base a₁ a₂ k k w - taylorFormTerm V x₂ y₂ base a₁ a₂ k k w| ≤
      (N : ℝ) * termConst d e N M * ‖y₁ base - y₂ base‖ *
        ‖smoothSignature N x₁ a₁ a₂ ⟨k, Nat.lt_succ_of_le hkN⟩‖ +
      termConst d e N M *
        ‖smoothSignature N x₁ a₁ a₂ ⟨k, Nat.lt_succ_of_le hkN⟩ -
          smoothSignature N x₂ a₁ a₂ ⟨k, Nat.lt_succ_of_le hkN⟩‖ := by
  by_cases hk0 : k = 0
  · subst hk0
    simp only [taylorFormTerm_zero_zero, sub_self, abs_zero]
    positivity [termConst_nonneg d e N M]
  · have hk_pos : 1 ≤ k := Nat.pos_of_ne_zero hk0
    set M' := max 1 M
    have hM'0 : 0 ≤ M' := zero_le_one.trans (le_max_left 1 M)
    rw [taylorFormTerm_diag_eq V hx₁ hy₁ base a₁ a₂ k w,
      taylorFormTerm_diag_eq V hx₂ hy₂ base a₁ a₂ k w, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    let B := (N : ℝ) * ‖y₁ base - y₂ base‖ *
        ‖smoothSignature N x₁ a₁ a₂ ⟨k, Nat.lt_succ_of_le hkN⟩‖ +
      ‖smoothSignature N x₁ a₁ a₂ ⟨k, Nat.lt_succ_of_le hkN⟩ -
        smoothSignature N x₂ a₁ a₂ ⟨k, Nat.lt_succ_of_le hkN⟩‖
    have hB0 : 0 ≤ B := by positivity
    have hterm : ∀ β : Fin k → Fin d,
        |(∏ i : Fin k, vfMat V (w i) (β i) (y₁ base)) * smoothSignatureLevel x₁ k a₁ a₂ β -
         (∏ i : Fin k, vfMat V (w i) (β i) (y₂ base)) * smoothSignatureLevel x₂ k a₁ a₂ β| ≤
        M' ^ k * B := fun β ↦ by
      let P₁ := ∏ i : Fin k, vfMat V (w i) (β i) (y₁ base)
      let P₂ := ∏ i : Fin k, vfMat V (w i) (β i) (y₂ base)
      let S₁ := smoothSignatureLevel x₁ k a₁ a₂ β
      let S₂ := smoothSignatureLevel x₂ k a₁ a₂ β
      change |P₁ * S₁ - P₂ * S₂| ≤ _
      rw [show P₁ * S₁ - P₂ * S₂ = (P₁ - P₂) * S₁ + P₂ * (S₁ - S₂) by ring]
      have hbd : ∀ (y : ℝ → Fin e → ℝ) (i : Fin k), |vfMat V (w i) (β i) (y base)| ≤ M' :=
        fun y i ↦ by
          have hv := isLipGamma_vfMat hV (w i) (β i)
          simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using
            hv.2.2.2.1 0 (Nat.zero_le _) (y base)
      have hlip : ∀ i : Fin k,
          |vfMat V (w i) (β i) (y₁ base) - vfMat V (w i) (β i) (y₂ base)| ≤
            M' * ‖y₁ base - y₂ base‖ := fun i ↦ by
        have hv := isLipGamma_vfMat hV (w i) (β i)
        have h1N : 1 + 0 ≤ lipGammaOrder γ := by omega
        have hcd : ContDiff ℝ (1 + 0 : ℕ) (vfMat V (w i) (β i)) :=
          hv.2.2.1.of_le (WithTop.coe_le_coe.mpr (ENat.natCast_le_natCast.mpr h1N))
        simpa only [partialDeriv_zero] using
          abs_partialDeriv_sub_le hM'0 hcd (hv.2.2.2.1 1 h1N) Fin.elim0 (y₁ base) (y₂ base)
      have hPdiff : |P₁ - P₂| ≤ (N : ℝ) * M' ^ k * ‖y₁ base - y₂ base‖ := by
        have h1 := abs_fin_prod_sub_le hM'0 (mul_nonneg hM'0 (norm_nonneg _))
          (hbd y₁) (hbd y₂) hlip
        have hk_eq : M' ^ (k - 1) * (M' * ‖y₁ base - y₂ base‖) =
            M' ^ k * ‖y₁ base - y₂ base‖ := by
          rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel hk_pos]
        have hkN' : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast hkN
        calc |P₁ - P₂| ≤ (k : ℝ) * M' ^ (k - 1) * (M' * ‖y₁ base - y₂ base‖) := h1
          _ = (k : ℝ) * (M' ^ k * ‖y₁ base - y₂ base‖) := by rw [mul_assoc, hk_eq]
          _ ≤ (N : ℝ) * (M' ^ k * ‖y₁ base - y₂ base‖) :=
              mul_le_mul_of_nonneg_right hkN' (by positivity)
          _ = (N : ℝ) * M' ^ k * ‖y₁ base - y₂ base‖ := by ring
      have hP₂ : |P₂| ≤ M' ^ k := by
        rw [Finset.abs_prod]
        exact (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ hbd y₂ i).trans_eq
          (by simp)
      have hS₁ : |S₁| ≤ ‖smoothSignature N x₁ a₁ a₂ ⟨k, Nat.lt_succ_of_le hkN⟩‖ :=
        norm_le_pi_norm (smoothSignature N x₁ a₁ a₂ ⟨k, Nat.lt_succ_of_le hkN⟩) β
      have hSdiff : |S₁ - S₂| ≤
          ‖smoothSignature N x₁ a₁ a₂ ⟨k, Nat.lt_succ_of_le hkN⟩ -
            smoothSignature N x₂ a₁ a₂ ⟨k, Nat.lt_succ_of_le hkN⟩‖ := by
        simpa only [S₁, S₂, Pi.sub_apply, smoothSignature_apply, Real.norm_eq_abs] using
          norm_le_pi_norm (smoothSignature N x₁ a₁ a₂ ⟨k, Nat.lt_succ_of_le hkN⟩ -
            smoothSignature N x₂ a₁ a₂ ⟨k, Nat.lt_succ_of_le hkN⟩) β
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      have hm1 := mul_le_mul hPdiff hS₁ (abs_nonneg _) (by positivity)
      have hm2 := mul_le_mul hP₂ hSdiff (abs_nonneg _) (pow_nonneg hM'0 k)
      dsimp only [B]; linarith
    calc ∑ β : Fin k → Fin d, _
        ≤ ∑ _β : Fin k → Fin d, M' ^ k * B := Finset.sum_le_sum fun β _ ↦ hterm β
      _ = ((d ^ k : ℕ) : ℝ) * M' ^ k * B := by simp [mul_assoc]
      _ ≤ ((max 1 d : ℕ) : ℝ) ^ k * M' ^ k * B := by
          have hd : ((d ^ k : ℕ) : ℝ) ≤ ((max 1 d : ℕ) : ℝ) ^ k := by
            exact_mod_cast Nat.pow_le_pow_left (le_max_right 1 d) k
          gcongr
      _ ≤ termConst d e N M * B := by
          have hc := combinat_factor_le d e N k k le_rfl hkN M
          simp only [Nat.sub_self, zero_add, pow_zero, mul_one, Nat.cast_one, one_pow] at hc
          have hfac1 : (1 : ℝ) ≤ (k ! : ℝ) := by exact_mod_cast Nat.factorial_pos k
          have hle : ((max 1 d : ℕ) : ℝ) ^ k * M' ^ k ≤ termConst d e N M := by
            calc ((max 1 d : ℕ) : ℝ) ^ k * M' ^ k
                ≤ ((max 1 d : ℕ) : ℝ) ^ k * M' ^ k * (k ! : ℝ) :=
                  le_mul_of_one_le_right (by positivity) hfac1
              _ ≤ termConst d e N M := hc
          exact mul_le_mul_of_nonneg_right hle hB0
      _ = _ := by dsimp only [B]; ring

end TaylorTermBounds

/-! ### Increment and almost-multiplicativity defect bounds for `taylorFormApprox` -/

section TaylorApproxAndDefectBounds
variable {d e : ℕ}

/-- Monotonicity of $x^{a/p}$ in the exponent $a$ for $x \in [0, 1]$. -/
theorem rpow_div_le_of_le_one {x p a b : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hp : 0 < p) (ha : 0 < a) (hab : a ≤ b) :
    x ^ (b / p) ≤ x ^ (a / p) := by
  rcases hx0.eq_or_lt with rfl | hpos
  · rw [Real.zero_rpow (div_pos (ha.trans_le hab) hp).ne', Real.zero_rpow (div_pos ha hp).ne']
  · exact Real.rpow_le_rpow_of_exponent_ge hpos hx1 (div_le_div_of_nonneg_right hab hp.le)

/-- Split increment bound on `taylorFormApprox`: the diagonal term ($L = k$) is controlled by
$\omega_X^{k/p}$ while the off-diagonal terms ($L > k$) are controlled by $\omega_Z^{(k+1)/p}$. -/
theorem norm_taylorFormApprox_le
    {V : (Fin e → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin e → ℝ)} {p γ M : ℝ} {N : ℕ}
    (hp : 1 ≤ p) (hV : IsLipGamma γ M V) (hord : lipGammaOrder γ = N)
    {x : ℝ → Fin d → ℝ} {y : ℝ → Fin e → ℝ} (hx : ContDiff ℝ 1 x) (hy : ContDiff ℝ 1 y)
    {s t ωX ωZ : ℝ} (hωZ0 : 0 ≤ ωZ) (hωZ1 : ωZ ≤ 1)
    (hX : ∀ l : Fin (N + 1), 1 ≤ l.1 → ‖smoothSignature N x s t l‖ ≤ ωX ^ ((l.1 : ℝ) / p))
    (hZ : ∀ l : Fin (N + 1), 1 ≤ l.1 →
      ‖smoothSignature N (augPath x y) s t l‖ ≤ ωZ ^ ((l.1 : ℝ) / p))
    (k : Fin (N + 1)) (hk : 1 ≤ k.1) :
    ‖taylorFormApprox V x y N s t k‖ ≤
      termConst d e N M * ωX ^ ((k.1 : ℝ) / p) +
      (N : ℝ) * termConst d e N M * ωZ ^ (((k.1 + 1 : ℕ) : ℝ) / p) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hωX_nn : 0 ≤ ωX ^ ((k.1 : ℝ) / p) := (norm_nonneg _).trans (hX k hk)
  have htc0 := termConst_nonneg d e N M
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun w ↦ ?_
  rw [Real.norm_eq_abs, taylorFormApprox_def]
  dsimp only
  have hsplit : Finset.Icc k.1 N = insert k.1 (Finset.Icc (k.1 + 1) N) := by
    ext L; simp only [Finset.mem_Icc, Finset.mem_insert]; have := k.2; omega
  rw [hsplit, Finset.sum_insert (by simp)]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (abs_taylorFormTerm_diag_le hV hx hy s s t (Nat.lt_succ_iff.mp k.2) w).trans
      (mul_le_mul_of_nonneg_left (hX k hk) htc0)
  · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ L ∈ Finset.Icc (k.1 + 1) N,
        |taylorFormTerm V x y s s t k.1 L w| ≤
          termConst d e N M * ωZ ^ (((k.1 + 1 : ℕ) : ℝ) / p) := fun L hL ↦ by
      rw [Finset.mem_Icc] at hL
      have h1 := abs_taylorFormTerm_le hV hord hx hy s t (by omega) hL.2 w
      have h2 := hZ ⟨L, Nat.lt_succ_of_le hL.2⟩ (by dsimp; omega)
      have h3 := rpow_div_le_of_le_one hωZ0 hωZ1 hp0 (by positivity)
        (show ((k.1 + 1 : ℕ) : ℝ) ≤ (L : ℝ) by exact_mod_cast hL.1)
      exact h1.trans (mul_le_mul_of_nonneg_left (h2.trans h3) htc0)
    calc ∑ L ∈ Finset.Icc (k.1 + 1) N, |taylorFormTerm V x y s s t k.1 L w|
        ≤ ∑ _L ∈ Finset.Icc (k.1 + 1) N,
            termConst d e N M * ωZ ^ (((k.1 + 1 : ℕ) : ℝ) / p) :=
          Finset.sum_le_sum hterm
      _ = ((Finset.Icc (k.1 + 1) N).card : ℝ) *
            (termConst d e N M * ωZ ^ (((k.1 + 1 : ℕ) : ℝ) / p)) := by simp
      _ ≤ (N : ℝ) * (termConst d e N M * ωZ ^ (((k.1 + 1 : ℕ) : ℝ) / p)) := by
          have hcard : ((Finset.Icc (k.1 + 1) N).card : ℝ) ≤ (N : ℝ) := by
            rw [Nat.card_Icc]; exact_mod_cast show N + 1 - (k.1 + 1) ≤ N by omega
          exact mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = (N : ℝ) * termConst d e N M * ωZ ^ (((k.1 + 1 : ℕ) : ℝ) / p) := by ring

/-- Unified increment bound on `taylorFormApprox` when $\omega_X \le \omega_Z \le 1$. -/
theorem norm_taylorFormApprox_le_uniform
    {V : (Fin e → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin e → ℝ)} {p γ M : ℝ} {N : ℕ}
    (hp : 1 ≤ p) (hV : IsLipGamma γ M V) (hord : lipGammaOrder γ = N)
    {x : ℝ → Fin d → ℝ} {y : ℝ → Fin e → ℝ} (hx : ContDiff ℝ 1 x) (hy : ContDiff ℝ 1 y)
    {s t ω : ℝ} (hω0 : 0 ≤ ω) (hω1 : ω ≤ 1)
    (hZ : ∀ l : Fin (N + 1), 1 ≤ l.1 →
      ‖smoothSignature N (augPath x y) s t l‖ ≤ ω ^ ((l.1 : ℝ) / p))
    (k : Fin (N + 1)) (hk : 1 ≤ k.1) :
    ‖taylorFormApprox V x y N s t k‖ ≤
      ((N + 1 : ℕ) : ℝ) * termConst d e N M * ω ^ ((k.1 : ℝ) / p) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hX : ∀ l : Fin (N + 1), 1 ≤ l.1 → ‖smoothSignature N x s t l‖ ≤ ω ^ ((l.1 : ℝ) / p) :=
    fun l hl ↦ (by
      refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun w ↦ ?_
      have heq := smoothSignatureLevel_augPath_liftX hx hy l.1 w s t
      simpa only [smoothSignature_apply, ← heq, Real.norm_eq_abs] using
        norm_le_pi_norm (smoothSignature N (augPath x y) s t l) (fun i ↦ liftX (w i))
      : ‖smoothSignature N x s t l‖ ≤ ‖smoothSignature N (augPath x y) s t l‖).trans (hZ l hl)
  have h1 := norm_taylorFormApprox_le hp hV hord hx hy hω0 hω1 hX hZ k hk
  have h2 := rpow_div_le_of_le_one hω0 hω1 hp0 (by exact_mod_cast Nat.pos_of_ne_zero (by omega))
    (show (k.1 : ℝ) ≤ ((k.1 + 1 : ℕ) : ℝ) by exact_mod_cast Nat.le_succ k.1)
  have htc0 := termConst_nonneg d e N M
  calc ‖taylorFormApprox V x y N s t k‖
      ≤ termConst d e N M * ω ^ ((k.1 : ℝ) / p) +
        (N : ℝ) * termConst d e N M * ω ^ (((k.1 + 1 : ℕ) : ℝ) / p) := h1
    _ ≤ termConst d e N M * ω ^ ((k.1 : ℝ) / p) +
        (N : ℝ) * termConst d e N M * ω ^ ((k.1 : ℝ) / p) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left h2 (mul_nonneg (Nat.cast_nonneg N) htc0))
    _ = ((N + 1 : ℕ) : ℝ) * termConst d e N M * ω ^ ((k.1 : ℝ) / p) := by push_cast; ring

/-- Split two-path difference bound on `taylorFormApprox`: the diagonal term depends on $(\Delta,
\varepsilon)$ at order $\omega^{k/p}$ and the off-diagonal terms depend on $(\Delta, \Lambda)$ at
order $\omega^{(k+1)/p}$. -/
theorem norm_taylorFormApprox_sub_le
    {V : (Fin e → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin e → ℝ)} {p γ M : ℝ} {N : ℕ}
    (hp : 1 ≤ p) (hV : IsLipGamma γ M V) (hord : lipGammaOrder γ = N)
    {x₁ x₂ : ℝ → Fin d → ℝ} {y₁ y₂ : ℝ → Fin e → ℝ}
    (hx₁ : ContDiff ℝ 1 x₁) (hy₁ : ContDiff ℝ 1 y₁)
    (hx₂ : ContDiff ℝ 1 x₂) (hy₂ : ContDiff ℝ 1 y₂)
    {s t ω Δ ε Λ : ℝ} (hω0 : 0 ≤ ω) (hω1 : ω ≤ 1) (hΔ : 0 ≤ Δ) (hε : 0 ≤ ε) (hΛ : 0 ≤ Λ)
    (hy_s : ‖y₁ s - y₂ s‖ ≤ Δ)
    (hX₁ : ∀ l : Fin (N + 1), 1 ≤ l.1 →
      ‖smoothSignature N x₁ s t l‖ ≤ ω ^ ((l.1 : ℝ) / p))
    (hZ₁ : ∀ l : Fin (N + 1), 1 ≤ l.1 →
      ‖smoothSignature N (augPath x₁ y₁) s t l‖ ≤ ω ^ ((l.1 : ℝ) / p))
    (hXd : ∀ l : Fin (N + 1), 1 ≤ l.1 →
      ‖smoothSignature N x₁ s t l - smoothSignature N x₂ s t l‖ ≤ ε * ω ^ ((l.1 : ℝ) / p))
    (hZd : ∀ l : Fin (N + 1), 1 ≤ l.1 →
      ‖smoothSignature N (augPath x₁ y₁) s t l -
        smoothSignature N (augPath x₂ y₂) s t l‖ ≤ Λ * ω ^ ((l.1 : ℝ) / p))
    (k : Fin (N + 1)) (hk : 1 ≤ k.1) :
    ‖taylorFormApprox V x₁ y₁ N s t k - taylorFormApprox V x₂ y₂ N s t k‖ ≤
      termConst d e N M * ((N : ℝ) * Δ + ε) * ω ^ ((k.1 : ℝ) / p) +
      (N : ℝ) * termConst d e N M * ((N : ℝ) * Δ + Λ) * ω ^ (((k.1 + 1 : ℕ) : ℝ) / p) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have htc0 := termConst_nonneg d e N M
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun w ↦ ?_
  rw [Pi.sub_apply, Real.norm_eq_abs, taylorFormApprox_def, taylorFormApprox_def]
  dsimp only
  rw [← Finset.sum_sub_distrib]
  have hsplit : Finset.Icc k.1 N = insert k.1 (Finset.Icc (k.1 + 1) N) := by
    ext L; simp only [Finset.mem_Icc, Finset.mem_insert]; have := k.2; omega
  rw [hsplit, Finset.sum_insert (by simp)]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · have hdiag := abs_taylorFormTerm_diag_sub_le hV hord hx₁ hy₁ hx₂ hy₂ s s t
      (Nat.lt_succ_iff.mp k.2) w
    have hm1 : (N : ℝ) * termConst d e N M * ‖y₁ s - y₂ s‖ *
        ‖smoothSignature N x₁ s t k‖ ≤
        (N : ℝ) * termConst d e N M * Δ * ω ^ ((k.1 : ℝ) / p) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hy_s (by positivity)) (hX₁ k hk)
        (norm_nonneg _) (by positivity)
    have hm2 : termConst d e N M *
        ‖smoothSignature N x₁ s t k - smoothSignature N x₂ s t k‖ ≤
        termConst d e N M * (ε * ω ^ ((k.1 : ℝ) / p)) :=
      mul_le_mul_of_nonneg_left (hXd k hk) htc0
    linarith
  · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ L ∈ Finset.Icc (k.1 + 1) N,
        |taylorFormTerm V x₁ y₁ s s t k.1 L w - taylorFormTerm V x₂ y₂ s s t k.1 L w| ≤
          termConst d e N M * ((N : ℝ) * Δ + Λ) * ω ^ (((k.1 + 1 : ℕ) : ℝ) / p) := fun L hL ↦ by
      rw [Finset.mem_Icc] at hL
      have h1 := abs_taylorFormTerm_sub_le hV hord hx₁ hy₁ hx₂ hy₂ s t (by omega) hL.2 w
      have hpow := rpow_div_le_of_le_one hω0 hω1 hp0 (by positivity)
        (show ((k.1 + 1 : ℕ) : ℝ) ≤ (L : ℝ) by exact_mod_cast hL.1)
      have hz1 := (hZ₁ ⟨L, Nat.lt_succ_of_le hL.2⟩ (by dsimp; omega)).trans hpow
      have hzd := (hZd ⟨L, Nat.lt_succ_of_le hL.2⟩ (by dsimp; omega)).trans
        (mul_le_mul_of_nonneg_left hpow hΛ)
      have hm1 : (N : ℝ) * termConst d e N M * ‖y₁ s - y₂ s‖ *
          ‖smoothSignature N (augPath x₁ y₁) s t ⟨L, Nat.lt_succ_of_le hL.2⟩‖ ≤
          (N : ℝ) * termConst d e N M * Δ * ω ^ (((k.1 + 1 : ℕ) : ℝ) / p) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hy_s (by positivity)) hz1
          (norm_nonneg _) (by positivity)
      have hm2 : termConst d e N M *
          ‖smoothSignature N (augPath x₁ y₁) s t ⟨L, Nat.lt_succ_of_le hL.2⟩ -
            smoothSignature N (augPath x₂ y₂) s t ⟨L, Nat.lt_succ_of_le hL.2⟩‖ ≤
          termConst d e N M * (Λ * ω ^ (((k.1 + 1 : ℕ) : ℝ) / p)) :=
        mul_le_mul_of_nonneg_left hzd htc0
      linarith
    calc ∑ L ∈ Finset.Icc (k.1 + 1) N, _
        ≤ ∑ _L ∈ Finset.Icc (k.1 + 1) N,
            termConst d e N M * ((N : ℝ) * Δ + Λ) * ω ^ (((k.1 + 1 : ℕ) : ℝ) / p) :=
          Finset.sum_le_sum hterm
      _ = ((Finset.Icc (k.1 + 1) N).card : ℝ) *
            (termConst d e N M * ((N : ℝ) * Δ + Λ) * ω ^ (((k.1 + 1 : ℕ) : ℝ) / p)) := by simp
      _ ≤ (N : ℝ) * (termConst d e N M * ((N : ℝ) * Δ + Λ) *
            ω ^ (((k.1 + 1 : ℕ) : ℝ) / p)) := by
          have hcard : ((Finset.Icc (k.1 + 1) N).card : ℝ) ≤ (N : ℝ) := by
            rw [Nat.card_Icc]; exact_mod_cast show N + 1 - (k.1 + 1) ≤ N by omega
          exact mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = (N : ℝ) * termConst d e N M * ((N : ℝ) * Δ + Λ) *
            ω ^ (((k.1 + 1 : ℕ) : ℝ) / p) := by ring

/-- Uniform `IsSmoothHolder` constant for products of at most $N$ partial derivatives of
`vfMat V`. -/
noncomputable def prodHolderConst (N : ℕ) (M : ℝ) : ℝ :=
  4 ^ (N * (N + 2)) * (2 * max 1 M) ^ N

theorem prodHolderConst_nonneg (N : ℕ) (M : ℝ) : 0 ≤ prodHolderConst N M := by
  unfold prodHolderConst; positivity

/-- Uniform `IsSmoothHolder` regularity of the product of partial derivatives appearing in
`taylorFormTerm_base_shift_eq`. -/
theorem isSmoothHolder_prod_partialDeriv
    {V : (Fin e → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin e → ℝ)} {γ M : ℝ} {N : ℕ}
    (hV : IsLipGamma γ M V) (hord : lipGammaOrder γ = N)
    (hγN : (N : ℝ) < γ) (hγ1 : γ ≤ (N : ℝ) + 1)
    {m q : ℕ} (hmN : m ≤ N) (hqN : q ≤ N)
    (c : Fin m → ℕ) (hqc : ∀ i : Fin m, (q + 1) + c i ≤ N)
    (w : Fin m → Fin (d + e)) (β : Fin m → Fin d) (τ : (i : Fin m) → Fin (c i) → Fin e) :
    IsSmoothHolder (q + 1) (γ - (N : ℝ)) (prodHolderConst N M)
      (fun z ↦ ∏ i : Fin m, partialDeriv (vfMat V (w i) (β i)) (c i) (τ i) z) := by
  set α := γ - (N : ℝ)
  have hα0 : 0 < α := sub_pos.mpr hγN
  have hα1 : α ≤ 1 := by dsimp only [α]; linarith
  have hM'1 : 1 ≤ max 1 M := le_max_left 1 M
  have h2M1 : 1 ≤ 2 * max 1 M := by linarith
  have hfac : ∀ i : Fin m, IsSmoothHolder (q + 1) α (2 * max 1 M)
      (partialDeriv (vfMat V (w i) (β i)) (c i) (τ i)) := fun i ↦ by
    have hv := isSmoothHolder_of_isLipGamma (isLipGamma_vfMat hV (w i) (β i))
    rw [hord] at hv
    exact isSmoothHolder_partialDeriv (hv.of_le hα0 hα1 (hqc i)) (τ i)
  have hprod := IsSmoothHolder.fin_prod hα0 hα1 (by positivity) _ hfac
  refine hprod.mono_C ?_
  rw [max_eq_right h2M1]
  unfold prodHolderConst
  exact mul_le_mul
    (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul hmN (by omega)))
    (pow_le_pow_right₀ h2M1 hmN) (by positivity) (by positivity)

/-- Explicit constant for the single-path almost-multiplicativity defect bound of
`taylorFormApprox`. -/
noncomputable def defectSingleConst (d e N : ℕ) (M : ℝ) : ℝ :=
  ((N + 1 : ℕ) : ℝ) ^ 3 * termConst d e N M ^ 2 * (1 + prodHolderConst N M)

theorem defectSingleConst_nonneg (d e N : ℕ) (M : ℝ) : 0 ≤ defectSingleConst d e N M := by
  unfold defectSingleConst
  positivity [termConst_nonneg d e N M, prodHolderConst_nonneg N M]

/-- Explicit constant $3 (N + 1)^4 (\mathrm{termConst})^2 (1 + \mathrm{prodHolderConst})$
used in two-path defect difference estimates for `taylorFormApprox`. -/
noncomputable def defectDiffConst (d e N : ℕ) (M : ℝ) : ℝ :=
  3 * ((N + 1 : ℕ) : ℝ) ^ 4 * termConst d e N M ^ 2 * (1 + prodHolderConst N M)

lemma defectDiffConst_def (d e N : ℕ) (M : ℝ) :
    defectDiffConst d e N M =
      3 * ((N + 1 : ℕ) : ℝ) ^ 4 * termConst d e N M ^ 2 * (1 + prodHolderConst N M) := rfl

theorem defectDiffConst_nonneg (d e N : ℕ) (M : ℝ) : 0 ≤ defectDiffConst d e N M := by
  unfold defectDiffConst
  positivity [termConst_nonneg d e N M, prodHolderConst_nonneg N M]

/-- Combinatorial shift-sum factor is bounded by `termConst`. -/
theorem comb_shift_le_termConst (d e N m R : ℕ) (hmN : m ≤ N) (hRN : R ≤ N) (M : ℝ) :
    ((d ^ m : ℕ) : ℝ) * ((R + 1 : ℕ) : ℝ) ^ m * ((max 1 e : ℕ) : ℝ) ^ R * (N ! : ℝ) ≤
      termConst d e N M := by
  unfold termConst
  have hd1 : (1 : ℝ) ≤ ((max 1 d : ℕ) : ℝ) := by exact_mod_cast le_max_left 1 d
  have he1 : (1 : ℝ) ≤ ((max 1 e : ℕ) : ℝ) := by exact_mod_cast le_max_left 1 e
  have hM1 : (1 : ℝ) ≤ (max 1 M) ^ N := one_le_pow₀ (le_max_left 1 M)
  have hd : ((d ^ m : ℕ) : ℝ) ≤ ((max 1 d : ℕ) : ℝ) ^ N :=
    (by exact_mod_cast Nat.pow_le_pow_left (le_max_right 1 d) m :
      ((d ^ m : ℕ) : ℝ) ≤ ((max 1 d : ℕ) : ℝ) ^ m).trans (pow_le_pow_right₀ hd1 hmN)
  have he : ((max 1 e : ℕ) : ℝ) ^ R ≤ ((max 1 e : ℕ) : ℝ) ^ N := pow_le_pow_right₀ he1 hRN
  have hR : ((R + 1 : ℕ) : ℝ) ^ m ≤ ((N + 1 : ℕ) : ℝ) ^ N :=
    (pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.succ_le_succ hRN) m).trans
      (pow_le_pow_right₀ (by exact_mod_cast Nat.succ_pos N) hmN)
  rw [mul_pow]
  calc ((d ^ m : ℕ) : ℝ) * ((R + 1 : ℕ) : ℝ) ^ m * ((max 1 e : ℕ) : ℝ) ^ R * (N ! : ℝ)
      = ((d ^ m : ℕ) : ℝ) * ((max 1 e : ℕ) : ℝ) ^ R * ((R + 1 : ℕ) : ℝ) ^ m * 1 * (N ! : ℝ) := by
          ring
    _ ≤ (((max 1 d : ℕ) : ℝ) ^ N * ((max 1 e : ℕ) : ℝ) ^ N) * ((N + 1 : ℕ) : ℝ) ^ N *
          (max 1 M) ^ N * (N ! : ℝ) := by gcongr

/-- Bound on `|taylorFormTerm V x y s s t k L w|` in terms of $\omega^{L/p}$. -/
theorem abs_taylorFormTerm_le_rpow
    {V : (Fin e → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin e → ℝ)} {p γ M : ℝ} {N : ℕ}
    (hV : IsLipGamma γ M V) (hord : lipGammaOrder γ = N)
    {x : ℝ → Fin d → ℝ} {y : ℝ → Fin e → ℝ} (hx : ContDiff ℝ 1 x) (hy : ContDiff ℝ 1 y)
    {s t ω : ℝ}
    (hZ : ∀ l : Fin (N + 1), 1 ≤ l.1 →
      ‖smoothSignature N (augPath x y) s t l‖ ≤ ω ^ ((l.1 : ℝ) / p))
    {k L : ℕ} (hkL : k ≤ L) (hLN : L ≤ N) (w : Fin k → Fin (d + e)) :
    |taylorFormTerm V x y s s t k L w| ≤ termConst d e N M * ω ^ ((L : ℝ) / p) := by
  by_cases hL0 : L = 0
  · subst hL0
    have hk0 : k = 0 := by omega
    subst hk0
    simp only [taylorFormTerm_zero_zero, abs_one, Nat.cast_zero, zero_div, Real.rpow_zero, mul_one]
    exact one_le_termConst d e N M
  · exact (abs_taylorFormTerm_le hV hord hx hy s t hkL hLN w).trans
      (mul_le_mul_of_nonneg_left (hZ ⟨L, Nat.lt_succ_of_le hLN⟩ (Nat.pos_of_ne_zero hL0))
        (termConst_nonneg d e N M))

/-- Two-path difference bound on `taylorFormTerm` in terms of $(\Delta, \Lambda)$ and
$\omega^{L/p}$. -/
theorem abs_taylorFormTerm_sub_le_rpow
    {V : (Fin e → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin e → ℝ)} {p γ M : ℝ} {N : ℕ}
    (hV : IsLipGamma γ M V) (hord : lipGammaOrder γ = N)
    {x₁ x₂ : ℝ → Fin d → ℝ} {y₁ y₂ : ℝ → Fin e → ℝ}
    (hx₁ : ContDiff ℝ 1 x₁) (hy₁ : ContDiff ℝ 1 y₁)
    (hx₂ : ContDiff ℝ 1 x₂) (hy₂ : ContDiff ℝ 1 y₂)
    {s t ω Δ Λ : ℝ} (hΔ : 0 ≤ Δ) (hΛ : 0 ≤ Λ) (hy_s : ‖y₁ s - y₂ s‖ ≤ Δ)
    (hZ₁ : ∀ l : Fin (N + 1), 1 ≤ l.1 →
      ‖smoothSignature N (augPath x₁ y₁) s t l‖ ≤ ω ^ ((l.1 : ℝ) / p))
    (hZd : ∀ l : Fin (N + 1), 1 ≤ l.1 →
      ‖smoothSignature N (augPath x₁ y₁) s t l -
        smoothSignature N (augPath x₂ y₂) s t l‖ ≤ Λ * ω ^ ((l.1 : ℝ) / p))
    {k L : ℕ} (hkL : k ≤ L) (hLN : L ≤ N) (w : Fin k → Fin (d + e)) :
    |taylorFormTerm V x₁ y₁ s s t k L w - taylorFormTerm V x₂ y₂ s s t k L w| ≤
      termConst d e N M * ((N : ℝ) * Δ + Λ) * ω ^ ((L : ℝ) / p) := by
  have htc0 := termConst_nonneg d e N M
  by_cases hL0 : L = 0
  · subst hL0
    have hk0 : k = 0 := by omega
    subst hk0
    simp only [taylorFormTerm_zero_zero, sub_self, abs_zero, Nat.cast_zero, zero_div,
      Real.rpow_zero, mul_one]
    positivity
  · have hL1 : 1 ≤ L := Nat.pos_of_ne_zero hL0
    have h1 := abs_taylorFormTerm_sub_le hV hord hx₁ hy₁ hx₂ hy₂ s t hkL hLN w
    have hm1 := mul_le_mul
      (mul_le_mul_of_nonneg_left hy_s (by positivity : 0 ≤ (N : ℝ) * termConst d e N M))
      (hZ₁ ⟨L, Nat.lt_succ_of_le hLN⟩ hL1) (norm_nonneg _) (by positivity)
    have hm2 := mul_le_mul_of_nonneg_left (hZd ⟨L, Nat.lt_succ_of_le hLN⟩ hL1) htc0
    linarith

/-- **Single-path almost-multiplicativity defect bound**: for $N = \lfloor p \rfloor$, $N < \gamma
\le N + 1$, and augmented signature controlled by $\omega \in [0, 1]$, the Chen defect of
`taylorFormApprox` is $O(\omega^{(N + 1) / p})$. -/
theorem norm_taylorFormApprox_defect_le
    {V : (Fin e → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin e → ℝ)} {p γ M : ℝ} {N : ℕ}
    (hp : 1 ≤ p) (hN : 1 ≤ N) (hV : IsLipGamma γ M V) (hord : lipGammaOrder γ = N)
    (hγN : (N : ℝ) < γ) (hγ1 : γ ≤ (N : ℝ) + 1)
    {x : ℝ → Fin d → ℝ} {y : ℝ → Fin e → ℝ} (hx : ContDiff ℝ 1 x) (hy : ContDiff ℝ 1 y)
    {s u t ω : ℝ} (hω0 : 0 ≤ ω) (hω1 : ω ≤ 1)
    (hZsu : ∀ l : Fin (N + 1), 1 ≤ l.1 →
      ‖smoothSignature N (augPath x y) s u l‖ ≤ ω ^ ((l.1 : ℝ) / p))
    (hZut : ∀ l : Fin (N + 1), 1 ≤ l.1 →
      ‖smoothSignature N (augPath x y) u t l‖ ≤ ω ^ ((l.1 : ℝ) / p))
    (k : Fin (N + 1)) :
    ‖(tensorMul (taylorFormApprox V x y N s u) (taylorFormApprox V x y N u t) -
      taylorFormApprox V x y N s t) k‖ ≤
      defectSingleConst d e N M * ω ^ (((N + 1 : ℕ) : ℝ) / p) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hθ0 : 0 < ((N + 1 : ℕ) : ℝ) / p := by positivity
  have htc0 := termConst_nonneg d e N M
  have hph0 := prodHolderConst_nonneg N M
  refine (pi_norm_le_iff_of_nonneg
    (mul_nonneg (defectSingleConst_nonneg d e N M) (Real.rpow_nonneg hω0 _))).mpr fun w ↦ ?_
  rw [Real.norm_eq_abs, taylorFormApprox_defect_eq V hx hy N s u t k w]
  have hy_su : ‖y u - y s‖ ≤ ω ^ ((1 : ℝ) / p) :=
    (norm_sub_le_smoothSignature_augPath_one hN hx hy s u).trans
      (by simpa using hZsu ⟨1, Nat.lt_succ_of_le hN⟩ le_rfl)
  have htail :
      |∑ j : Fin k.1, ∑ L₁ ∈ Finset.Icc j.1 N,
        taylorFormTerm V x y s s u j.1 L₁ (fun i ↦ w ⟨i.1, by omega⟩) *
          ∑ L₂ ∈ (Finset.Icc (k.1 - j.1) N).filter (fun L₂ ↦ N < L₁ + L₂),
            taylorFormTerm V x y u u t (k.1 - j.1) L₂ (fun i ↦ w ⟨j.1 + i.1, by omega⟩)| ≤
      ((N + 1 : ℕ) : ℝ) ^ 3 * termConst d e N M ^ 2 * ω ^ (((N + 1 : ℕ) : ℝ) / p) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hj_bd : ∀ j : Fin k.1,
        |∑ L₁ ∈ Finset.Icc j.1 N,
          taylorFormTerm V x y s s u j.1 L₁ (fun i ↦ w ⟨i.1, by omega⟩) *
            ∑ L₂ ∈ (Finset.Icc (k.1 - j.1) N).filter (fun L₂ ↦ N < L₁ + L₂),
              taylorFormTerm V x y u u t (k.1 - j.1) L₂ (fun i ↦ w ⟨j.1 + i.1, by omega⟩)| ≤
        ((N + 1 : ℕ) : ℝ) ^ 2 * termConst d e N M ^ 2 * ω ^ (((N + 1 : ℕ) : ℝ) / p) := fun j ↦ by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hL₁_bd : ∀ L₁ ∈ Finset.Icc j.1 N,
          |taylorFormTerm V x y s s u j.1 L₁ (fun i ↦ w ⟨i.1, by omega⟩) *
            ∑ L₂ ∈ (Finset.Icc (k.1 - j.1) N).filter (fun L₂ ↦ N < L₁ + L₂),
              taylorFormTerm V x y u u t (k.1 - j.1) L₂ (fun i ↦ w ⟨j.1 + i.1, by omega⟩)| ≤
          ((N + 1 : ℕ) : ℝ) * termConst d e N M ^ 2 * ω ^ (((N + 1 : ℕ) : ℝ) / p) := fun L₁ hL₁ ↦ by
        rw [Finset.mem_Icc] at hL₁
        rw [Finset.mul_sum]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have hL₂_bd : ∀ L₂ ∈ (Finset.Icc (k.1 - j.1) N).filter (fun L₂ ↦ N < L₁ + L₂),
            |taylorFormTerm V x y s s u j.1 L₁ (fun i ↦ w ⟨i.1, by omega⟩) *
              taylorFormTerm V x y u u t (k.1 - j.1) L₂ (fun i ↦ w ⟨j.1 + i.1, by omega⟩)| ≤
            termConst d e N M ^ 2 * ω ^ (((N + 1 : ℕ) : ℝ) / p) := fun L₂ hL₂ ↦ by
          simp only [Finset.mem_filter, Finset.mem_Icc] at hL₂
          rw [abs_mul]
          have h1 := abs_taylorFormTerm_le_rpow hV hord hx hy hZsu hL₁.1 hL₁.2
            (fun i ↦ w ⟨i.1, by omega⟩)
          have h2 := abs_taylorFormTerm_le_rpow hV hord hx hy hZut hL₂.1.1 hL₂.1.2
            (fun i ↦ w ⟨j.1 + i.1, by omega⟩)
          have hpow : ω ^ ((L₁ : ℝ) / p) * ω ^ ((L₂ : ℝ) / p) ≤ ω ^ (((N + 1 : ℕ) : ℝ) / p) :=
            rpow_div_mul_two hω0 hω1 hp0 hθ0
              (by exact_mod_cast show 0 < L₂ by have := j.2; omega)
              (div_le_div_of_nonneg_right (by exact_mod_cast show N + 1 ≤ L₁ + L₂ by omega) hp0.le)
          calc |taylorFormTerm V x y s s u j.1 L₁ _| *
                |taylorFormTerm V x y u u t (k.1 - j.1) L₂ _|
              ≤ (termConst d e N M * ω ^ ((L₁ : ℝ) / p)) *
                (termConst d e N M * ω ^ ((L₂ : ℝ) / p)) :=
                mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
            _ = termConst d e N M ^ 2 * (ω ^ ((L₁ : ℝ) / p) * ω ^ ((L₂ : ℝ) / p)) := by ring
            _ ≤ termConst d e N M ^ 2 * ω ^ (((N + 1 : ℕ) : ℝ) / p) :=
                mul_le_mul_of_nonneg_left hpow (sq_nonneg _)
        calc ∑ L₂ ∈ (Finset.Icc (k.1 - j.1) N).filter (fun L₂ ↦ N < L₁ + L₂), _
            ≤ ∑ _L₂ ∈ (Finset.Icc (k.1 - j.1) N).filter (fun L₂ ↦ N < L₁ + L₂),
                termConst d e N M ^ 2 * ω ^ (((N + 1 : ℕ) : ℝ) / p) :=
              Finset.sum_le_sum hL₂_bd
          _ = (((Finset.Icc (k.1 - j.1) N).filter (fun L₂ ↦ N < L₁ + L₂)).card : ℝ) *
                (termConst d e N M ^ 2 * ω ^ (((N + 1 : ℕ) : ℝ) / p)) := by simp
          _ ≤ ((N + 1 : ℕ) : ℝ) *
                (termConst d e N M ^ 2 * ω ^ (((N + 1 : ℕ) : ℝ) / p)) := by
              have hc : (((Finset.Icc (k.1 - j.1) N).filter
                  (fun L₂ ↦ N < L₁ + L₂)).card : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by
                have h1 := Finset.card_filter_le (Finset.Icc (k.1 - j.1) N) (fun L₂ ↦ N < L₁ + L₂)
                rw [Nat.card_Icc] at h1
                exact_mod_cast h1.trans (Nat.sub_le (N + 1) _)
              exact mul_le_mul_of_nonneg_right hc (by positivity)
          _ = ((N + 1 : ℕ) : ℝ) * termConst d e N M ^ 2 * ω ^ (((N + 1 : ℕ) : ℝ) / p) := by ring
      calc ∑ L₁ ∈ Finset.Icc j.1 N, _
          ≤ ∑ _L₁ ∈ Finset.Icc j.1 N,
              ((N + 1 : ℕ) : ℝ) * termConst d e N M ^ 2 * ω ^ (((N + 1 : ℕ) : ℝ) / p) :=
            Finset.sum_le_sum hL₁_bd
        _ = ((Finset.Icc j.1 N).card : ℝ) *
              (((N + 1 : ℕ) : ℝ) * termConst d e N M ^ 2 * ω ^ (((N + 1 : ℕ) : ℝ) / p)) := by simp
        _ ≤ ((N + 1 : ℕ) : ℝ) *
              (((N + 1 : ℕ) : ℝ) * termConst d e N M ^ 2 * ω ^ (((N + 1 : ℕ) : ℝ) / p)) := by
            have hc : ((Finset.Icc j.1 N).card : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by
              rw [Nat.card_Icc]; exact_mod_cast Nat.sub_le (N + 1) j.1
            exact mul_le_mul_of_nonneg_right hc (by positivity)
        _ = ((N + 1 : ℕ) : ℝ) ^ 2 * termConst d e N M ^ 2 * ω ^ (((N + 1 : ℕ) : ℝ) / p) := by ring
    calc ∑ j : Fin k.1, _
        ≤ ∑ _j : Fin k.1,
            ((N + 1 : ℕ) : ℝ) ^ 2 * termConst d e N M ^ 2 * ω ^ (((N + 1 : ℕ) : ℝ) / p) :=
          Finset.sum_le_sum fun j _ ↦ hj_bd j
      _ = (k.1 : ℝ) * (((N + 1 : ℕ) : ℝ) ^ 2 * termConst d e N M ^ 2 *
            ω ^ (((N + 1 : ℕ) : ℝ) / p)) := by simp
      _ ≤ ((N + 1 : ℕ) : ℝ) * (((N + 1 : ℕ) : ℝ) ^ 2 * termConst d e N M ^ 2 *
            ω ^ (((N + 1 : ℕ) : ℝ) / p)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast k.2.le) (by positivity)
      _ = ((N + 1 : ℕ) : ℝ) ^ 3 * termConst d e N M ^ 2 * ω ^ (((N + 1 : ℕ) : ℝ) / p) := by ring
  have hshift :
      |∑ j : Fin k.1, ∑ L₁ ∈ Finset.Icc j.1 (N - (k.1 - j.1)),
        taylorFormTerm V x y s s u j.1 L₁ (fun i ↦ w ⟨i.1, by omega⟩) *
          ((∑ L₂ ∈ Finset.Icc (k.1 - j.1) (N - L₁),
              taylorFormTerm V x y u u t (k.1 - j.1) L₂ (fun i ↦ w ⟨j.1 + i.1, by omega⟩)) -
           (∑ L₂ ∈ Finset.Icc (k.1 - j.1) (N - L₁),
              taylorFormTerm V x y s u t (k.1 - j.1) L₂ (fun i ↦ w ⟨j.1 + i.1, by omega⟩)))| ≤
      ((N + 1 : ℕ) : ℝ) ^ 3 * termConst d e N M ^ 2 * prodHolderConst N M *
        ω ^ (((N + 1 : ℕ) : ℝ) / p) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hj_bd : ∀ j : Fin k.1,
        |∑ L₁ ∈ Finset.Icc j.1 (N - (k.1 - j.1)),
          taylorFormTerm V x y s s u j.1 L₁ (fun i ↦ w ⟨i.1, by omega⟩) *
            ((∑ L₂ ∈ Finset.Icc (k.1 - j.1) (N - L₁),
                taylorFormTerm V x y u u t (k.1 - j.1) L₂ (fun i ↦ w ⟨j.1 + i.1, by omega⟩)) -
             (∑ L₂ ∈ Finset.Icc (k.1 - j.1) (N - L₁),
                taylorFormTerm V x y s u t (k.1 - j.1) L₂ (fun i ↦ w ⟨j.1 + i.1, by omega⟩)))| ≤
        ((N + 1 : ℕ) : ℝ) ^ 2 * termConst d e N M ^ 2 * prodHolderConst N M *
          ω ^ (((N + 1 : ℕ) : ℝ) / p) := fun j ↦ by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      set m := k.1 - j.1
      have hm1 : 1 ≤ m := by have := j.2; omega
      have hmN : m ≤ N := by have := k.2; omega
      let w' : Fin m → Fin (d + e) := fun i ↦ w ⟨j.1 + i.1, by omega⟩
      have hL₁_bd : ∀ L₁ ∈ Finset.Icc j.1 (N - m),
          |taylorFormTerm V x y s s u j.1 L₁ (fun i ↦ w ⟨i.1, by omega⟩) *
            ((∑ L₂ ∈ Finset.Icc m (N - L₁), taylorFormTerm V x y u u t m L₂ w') -
             (∑ L₂ ∈ Finset.Icc m (N - L₁), taylorFormTerm V x y s u t m L₂ w'))| ≤
          termConst d e N M ^ 2 * prodHolderConst N M * ω ^ (((N + 1 : ℕ) : ℝ) / p) :=
        fun L₁ hL₁ ↦ by
        rw [Finset.mem_Icc] at hL₁
        set R := N - L₁ - m
        have hmR : m + R = N - L₁ := by omega
        have hRN : R ≤ N := by omega
        have hVcd : ∀ (i : Fin m) (β : Fin d), ContDiff ℝ R (vfMat V (w' i) β) := fun i β ↦ by
          have hv := (isLipGamma_vfMat hV (w' i) β).2.2.1
          rw [hord] at hv
          exact hv.of_le (WithTop.coe_le_coe.mpr (ENat.natCast_le_natCast.mpr hRN))
        rw [← hmR, taylorFormTerm_base_shift_eq V hx hy w' hVcd s u t, abs_mul]
        have hA := abs_taylorFormTerm_le_rpow hV hord hx hy hZsu hL₁.1 (by omega)
          (fun i ↦ w ⟨i.1, by omega⟩)
        have hB : |∑ β : Fin m → Fin d, ∑ c ∈ boundedMultiIndices m R,
              ∑ τ : (i : Fin m) → Fin (c i) → Fin e,
                taylorRem (fun z ↦ ∏ i : Fin m, partialDeriv (vfMat V (w' i) (β i)) (c i) (τ i) z)
                  (R - ∑ i : Fin m, c i) (y s) (y u - y s) *
                (∏ i : Fin m, ((c i) ! : ℝ)⁻¹) *
                polySigIntegral (augPath x y) u m c
                  (fun i p ↦ liftY (τ i p)) (fun i ↦ liftX (β i)) u t| ≤
            termConst d e N M * prodHolderConst N M *
              ω ^ ((((N + 1 - L₁ : ℕ) : ℝ)) / p) := by
          have hβc : ∀ (β : Fin m → Fin d) (c : Fin m → ℕ), c ∈ boundedMultiIndices m R →
              |∑ τ : (i : Fin m) → Fin (c i) → Fin e,
                taylorRem (fun z ↦ ∏ i : Fin m, partialDeriv (vfMat V (w' i) (β i)) (c i) (τ i) z)
                  (R - ∑ i : Fin m, c i) (y s) (y u - y s) *
                (∏ i : Fin m, ((c i) ! : ℝ)⁻¹) *
                polySigIntegral (augPath x y) u m c
                  (fun i p ↦ liftY (τ i p)) (fun i ↦ liftX (β i)) u t| ≤
              ((max 1 e : ℕ) : ℝ) ^ R * (N ! : ℝ) * prodHolderConst N M *
                ω ^ ((((N + 1 - L₁ : ℕ) : ℝ)) / p) := fun β c hc ↦ by
            rw [mem_boundedMultiIndices] at hc
            set q := R - ∑ i : Fin m, c i
            set L₂ := m + ∑ i : Fin m, c i
            have hL₂N : L₂ ≤ N := by omega
            have hL₂_pos : 1 ≤ L₂ := by omega
            refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
            have hτ : ∀ τ : (i : Fin m) → Fin (c i) → Fin e,
                |taylorRem (fun z ↦ ∏ i : Fin m, partialDeriv (vfMat V (w' i) (β i)) (c i) (τ i) z)
                    q (y s) (y u - y s) *
                  (∏ i : Fin m, ((c i) ! : ℝ)⁻¹) *
                  polySigIntegral (augPath x y) u m c
                    (fun i p ↦ liftY (τ i p)) (fun i ↦ liftX (β i)) u t| ≤
                (N ! : ℝ) * prodHolderConst N M * ω ^ ((((N + 1 - L₁ : ℕ) : ℝ)) / p) := fun τ ↦ by
              have hqc : ∀ i : Fin m, (q + 1) + c i ≤ N := fun i ↦ by
                have hci := Finset.single_le_sum (f := c) (fun _ _ ↦ Nat.zero_le _)
                  (Finset.mem_univ i)
                omega
              have hG := isSmoothHolder_prod_partialDeriv hV hord hγN hγ1 hmN (by omega) c hqc
                w' β τ
              have hrem : |taylorRem
                    (fun z ↦ ∏ i : Fin m, partialDeriv (vfMat V (w' i) (β i)) (c i) (τ i) z)
                    q (y s) (y u - y s)| ≤
                  prodHolderConst N M * ω ^ (((q + 1 : ℕ) : ℝ) / p) := by
                have h1 := abs_taylorRem_le_of_bound hph0 hG.2.1 (hG.2.2.1 (q + 1) le_rfl)
                  (y s) (y u - y s)
                have h2 : ‖y u - y s‖ ^ (q + 1) ≤ ω ^ (((q + 1 : ℕ) : ℝ) / p) := by
                  calc ‖y u - y s‖ ^ (q + 1)
                      ≤ (ω ^ ((1 : ℝ) / p)) ^ (q + 1) :=
                        pow_le_pow_left₀ (norm_nonneg _) hy_su (q + 1)
                    _ = ω ^ (((q + 1 : ℕ) : ℝ) / p) := by
                        rw [← Real.rpow_natCast, ← Real.rpow_mul hω0]; congr 1; ring
                exact h1.trans (mul_le_mul_of_nonneg_left h2 hph0)
              have hinv : |∏ i : Fin m, ((c i) ! : ℝ)⁻¹| ≤ 1 := by
                rw [Finset.abs_prod]
                refine (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ ?_).trans_eq
                  Finset.prod_const_one
                rw [abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
                exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.factorial_pos (c i))
              have hI : |polySigIntegral (augPath x y) u m c
                    (fun i p ↦ liftY (τ i p)) (fun i ↦ liftX (β i)) u t| ≤
                  (N ! : ℝ) * ω ^ ((L₂ : ℝ) / p) := by
                have h1 := abs_polySigIntegral_le_of_eq (contDiff_augPath hx hy) m c
                  (fun i p ↦ liftY (τ i p)) (fun i ↦ liftX (β i)) rfl hL₂N u t
                have h2 : (L₂ ! : ℝ) ≤ (N ! : ℝ) := by exact_mod_cast Nat.factorial_le hL₂N
                exact h1.trans (mul_le_mul h2 (hZut ⟨L₂, Nat.lt_succ_of_le hL₂N⟩ hL₂_pos)
                  (norm_nonneg _) (by positivity))
              have hpow : ω ^ (((q + 1 : ℕ) : ℝ) / p) * ω ^ ((L₂ : ℝ) / p) ≤
                  ω ^ ((((N + 1 - L₁ : ℕ) : ℝ)) / p) :=
                rpow_div_mul_two hω0 hω1 hp0
                  (div_pos (by exact_mod_cast (show 0 < N + 1 - L₁ by omega)) hp0)
                  (by positivity) (div_le_div_of_nonneg_right
                    (by exact_mod_cast show N + 1 - L₁ ≤ (q + 1) + L₂ by omega) hp0.le)
              rw [abs_mul, abs_mul]
              calc |taylorRem _ q (y s) (y u - y s)| * |∏ i, ((c i) ! : ℝ)⁻¹| *
                      |polySigIntegral _ u m c _ _ u t|
                  ≤ (prodHolderConst N M * ω ^ (((q + 1 : ℕ) : ℝ) / p)) * 1 *
                      ((N ! : ℝ) * ω ^ ((L₂ : ℝ) / p)) :=
                    mul_le_mul (mul_le_mul hrem hinv (abs_nonneg _) (by positivity)) hI
                      (abs_nonneg _) (by positivity)
                _ = (N ! : ℝ) * prodHolderConst N M *
                      (ω ^ (((q + 1 : ℕ) : ℝ) / p) * ω ^ ((L₂ : ℝ) / p)) := by ring
                _ ≤ (N ! : ℝ) * prodHolderConst N M * ω ^ ((((N + 1 - L₁ : ℕ) : ℝ)) / p) :=
                    mul_le_mul_of_nonneg_left hpow (by positivity)
            calc ∑ τ : (i : Fin m) → Fin (c i) → Fin e, _
                ≤ ∑ _τ : (i : Fin m) → Fin (c i) → Fin e,
                    (N ! : ℝ) * prodHolderConst N M * ω ^ ((((N + 1 - L₁ : ℕ) : ℝ)) / p) :=
                  Finset.sum_le_sum fun τ _ ↦ hτ τ
              _ = (Fintype.card ((i : Fin m) → Fin (c i) → Fin e) : ℝ) *
                    ((N ! : ℝ) * prodHolderConst N M * ω ^ ((((N + 1 - L₁ : ℕ) : ℝ)) / p)) := by
                  simp
              _ ≤ ((max 1 e : ℕ) : ℝ) ^ R *
                    ((N ! : ℝ) * prodHolderConst N M * ω ^ ((((N + 1 - L₁ : ℕ) : ℝ)) / p)) :=
                  mul_le_mul_of_nonneg_right (card_depFin_le c hc) (by positivity)
              _ = ((max 1 e : ℕ) : ℝ) ^ R * (N ! : ℝ) * prodHolderConst N M *
                    ω ^ ((((N + 1 - L₁ : ℕ) : ℝ)) / p) := by ring
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          calc ∑ β : Fin m → Fin d, |∑ c ∈ boundedMultiIndices m R, _|
              ≤ ∑ β : Fin m → Fin d, ∑ c ∈ boundedMultiIndices m R, _ :=
                Finset.sum_le_sum fun β _ ↦ Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _β : Fin m → Fin d, ∑ _c ∈ boundedMultiIndices m R,
                  ((max 1 e : ℕ) : ℝ) ^ R * (N ! : ℝ) * prodHolderConst N M *
                    ω ^ ((((N + 1 - L₁ : ℕ) : ℝ)) / p) :=
                Finset.sum_le_sum fun β _ ↦ Finset.sum_le_sum fun c hc ↦ hβc β c hc
            _ = ((d ^ m : ℕ) : ℝ) * ((boundedMultiIndices m R).card : ℝ) *
                  (((max 1 e : ℕ) : ℝ) ^ R * (N ! : ℝ) * prodHolderConst N M *
                    ω ^ ((((N + 1 - L₁ : ℕ) : ℝ)) / p)) := by simp [mul_assoc]
            _ ≤ ((d ^ m : ℕ) : ℝ) * ((R + 1 : ℕ) : ℝ) ^ m *
                  (((max 1 e : ℕ) : ℝ) ^ R * (N ! : ℝ) * prodHolderConst N M *
                    ω ^ ((((N + 1 - L₁ : ℕ) : ℝ)) / p)) := by
                have hc : ((boundedMultiIndices m R).card : ℝ) ≤ ((R + 1 : ℕ) : ℝ) ^ m := by
                  exact_mod_cast card_boundedMultiIndices_le m R
                gcongr
            _ = (((d ^ m : ℕ) : ℝ) * ((R + 1 : ℕ) : ℝ) ^ m *
                  ((max 1 e : ℕ) : ℝ) ^ R * (N ! : ℝ)) *
                  (prodHolderConst N M * ω ^ ((((N + 1 - L₁ : ℕ) : ℝ)) / p)) := by ring
            _ ≤ termConst d e N M *
                  (prodHolderConst N M * ω ^ ((((N + 1 - L₁ : ℕ) : ℝ)) / p)) :=
                mul_le_mul_of_nonneg_right (comb_shift_le_termConst d e N m R hmN hRN M)
                  (by positivity)
            _ = termConst d e N M * prodHolderConst N M *
                  ω ^ ((((N + 1 - L₁ : ℕ) : ℝ)) / p) := by ring
        have hpow_tot : ω ^ ((L₁ : ℝ) / p) * ω ^ ((((N + 1 - L₁ : ℕ) : ℝ)) / p) ≤
            ω ^ (((N + 1 : ℕ) : ℝ) / p) :=
          rpow_div_mul_two hω0 hω1 hp0 hθ0
            (by exact_mod_cast show 0 < N + 1 - L₁ by omega)
            (div_le_div_of_nonneg_right
              (by exact_mod_cast show N + 1 ≤ L₁ + (N + 1 - L₁) by omega) hp0.le)
        calc |taylorFormTerm V x y s s u j.1 L₁ _| * |∑ β : Fin m → Fin d, _|
            ≤ (termConst d e N M * ω ^ ((L₁ : ℝ) / p)) *
              (termConst d e N M * prodHolderConst N M *
                ω ^ ((((N + 1 - L₁ : ℕ) : ℝ)) / p)) :=
              mul_le_mul hA hB (abs_nonneg _) (by positivity)
          _ = termConst d e N M ^ 2 * prodHolderConst N M *
                (ω ^ ((L₁ : ℝ) / p) * ω ^ ((((N + 1 - L₁ : ℕ) : ℝ)) / p)) := by ring
          _ ≤ termConst d e N M ^ 2 * prodHolderConst N M * ω ^ (((N + 1 : ℕ) : ℝ) / p) :=
              mul_le_mul_of_nonneg_left hpow_tot (by positivity)
      calc ∑ L₁ ∈ Finset.Icc j.1 (N - m), _
          ≤ ∑ _L₁ ∈ Finset.Icc j.1 (N - m),
              termConst d e N M ^ 2 * prodHolderConst N M * ω ^ (((N + 1 : ℕ) : ℝ) / p) :=
            Finset.sum_le_sum hL₁_bd
        _ = ((Finset.Icc j.1 (N - m)).card : ℝ) *
              (termConst d e N M ^ 2 * prodHolderConst N M * ω ^ (((N + 1 : ℕ) : ℝ) / p)) := by
            simp
        _ ≤ ((N + 1 : ℕ) : ℝ) ^ 2 *
              (termConst d e N M ^ 2 * prodHolderConst N M * ω ^ (((N + 1 : ℕ) : ℝ) / p)) := by
            have hc1 : ((Finset.Icc j.1 (N - m)).card : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by
              rw [Nat.card_Icc]; exact_mod_cast show N - m + 1 - j.1 ≤ N + 1 by omega
            have hc2 : ((N + 1 : ℕ) : ℝ) ≤ ((N + 1 : ℕ) : ℝ) ^ 2 := by
              nlinarith [show (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) by exact_mod_cast Nat.succ_pos N]
            exact mul_le_mul_of_nonneg_right (hc1.trans hc2) (by positivity)
        _ = ((N + 1 : ℕ) : ℝ) ^ 2 * termConst d e N M ^ 2 * prodHolderConst N M *
              ω ^ (((N + 1 : ℕ) : ℝ) / p) := by ring
    calc ∑ j : Fin k.1, _
        ≤ ∑ _j : Fin k.1,
            ((N + 1 : ℕ) : ℝ) ^ 2 * termConst d e N M ^ 2 * prodHolderConst N M *
              ω ^ (((N + 1 : ℕ) : ℝ) / p) :=
          Finset.sum_le_sum fun j _ ↦ hj_bd j
      _ = (k.1 : ℝ) * (((N + 1 : ℕ) : ℝ) ^ 2 * termConst d e N M ^ 2 * prodHolderConst N M *
            ω ^ (((N + 1 : ℕ) : ℝ) / p)) := by simp
      _ ≤ ((N + 1 : ℕ) : ℝ) * (((N + 1 : ℕ) : ℝ) ^ 2 * termConst d e N M ^ 2 *
            prodHolderConst N M * ω ^ (((N + 1 : ℕ) : ℝ) / p)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast k.2.le) (by positivity)
      _ = ((N + 1 : ℕ) : ℝ) ^ 3 * termConst d e N M ^ 2 * prodHolderConst N M *
            ω ^ (((N + 1 : ℕ) : ℝ) / p) := by ring
  refine (abs_add_le _ _).trans ((add_le_add htail hshift).trans_eq ?_)
  unfold defectSingleConst; ring

end TaylorApproxAndDefectBounds

end ProbabilityTheory
