module

public import PaperLib.Analysis.PrimitiveEquations.PeriodicDeriv

import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Periodic Sobolev–Fourier Norm Equivalence

Bridges `TauCeti.Wkp` domain Sobolev norms (`domainHkNormSq`) with Fourier Sobolev norms
(`fourierHkSq`), establishing exact identities at orders `0` and `1`, sharp upper/lower bounds at
order `2`, and two-sided equivalence at all orders `k : ℕ`.
-/

@[expose] public section

noncomputable section

namespace TauCeti.PDE

open Complex Filter MeasureTheory Metric Set TopologicalSpace Topology
open scoped ContDiff Distributions ENNReal RealInnerProductSpace

/-! ### 1. Operator-norm vs coordinate-sum bounds for `IteratedGradient` -/

section IteratedGradientNorms

/-- Continuous linear functional evaluating an iterated gradient along a sequence of coordinate
basis directions `e_{α 0}, ..., e_{α m}`. -/
def evalIterGradL : (m : ℕ) → (Fin (m + 1) → Fin 3) →
    IteratedGradient (EuclideanSpace ℝ (Fin 3)) m →L[ℝ] ℝ
  | 0, α => EuclideanSpace.proj (𝕜 := ℝ) (α 0)
  | m + 1, α => (evalIterGradL m (α ∘ Fin.succ)).comp
      (ContinuousLinearMap.apply ℝ (IteratedGradient (EuclideanSpace ℝ (Fin 3)) m)
        (EuclideanSpace.single (α 0) (1 : ℝ)))

theorem evalIterGradL_zero (α : Fin 1 → Fin 3) (v : EuclideanSpace ℝ (Fin 3)) :
    evalIterGradL 0 α v = v (α 0) := rfl

theorem evalIterGradL_succ (m : ℕ) (α : Fin (m + 2) → Fin 3)
    (A : IteratedGradient (EuclideanSpace ℝ (Fin 3)) (m + 1)) :
    evalIterGradL (m + 1) α A =
      evalIterGradL m (α ∘ Fin.succ) (A (EuclideanSpace.single (α 0) (1 : ℝ))) := rfl

private lemma euclidean3_eq_sum_single (x : EuclideanSpace ℝ (Fin 3)) :
    x = ∑ j : Fin 3, (x j) • EuclideanSpace.single j (1 : ℝ) := by
  ext i
  fin_cases i <;> simp [Fin.sum_univ_three]

private lemma norm_clm_sq_le_sum_single {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : EuclideanSpace ℝ (Fin 3) →L[ℝ] F) :
    ‖A‖ ^ 2 ≤ ∑ j : Fin 3, ‖A (EuclideanSpace.single j (1 : ℝ))‖ ^ 2 := by
  let S2 : ℝ := ∑ j : Fin 3, ‖A (EuclideanSpace.single j (1 : ℝ))‖ ^ 2
  have hS2 : 0 ≤ S2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hle : ‖A‖ ≤ Real.sqrt S2 := by
    refine ContinuousLinearMap.opNorm_le_bound A (Real.sqrt_nonneg S2) fun x ↦ ?_
    have hx : A x = ∑ j : Fin 3, (x j) • A (EuclideanSpace.single j (1 : ℝ)) := by
      conv_lhs => rw [euclidean3_eq_sum_single x]
      rw [map_sum]
      exact Finset.sum_congr rfl fun j _ ↦ map_smul A (x j) _
    have htri : ‖A x‖ ≤ ∑ j : Fin 3, |x j| * ‖A (EuclideanSpace.single j (1 : ℝ))‖ := by
      rw [hx]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      rw [norm_smul, Real.norm_eq_abs]
    have hcs : (∑ j : Fin 3, |x j| * ‖A (EuclideanSpace.single j (1 : ℝ))‖) ^ 2 ≤
        (∑ j : Fin 3, (x j) ^ 2) * S2 := by
      simp only [S2, Fin.sum_univ_three]
      nlinarith [sq_abs (x 0), sq_abs (x 1), sq_abs (x 2),
        sq_nonneg (|x 0| * ‖A (EuclideanSpace.single 1 1)‖ -
          |x 1| * ‖A (EuclideanSpace.single 0 1)‖),
        sq_nonneg (|x 0| * ‖A (EuclideanSpace.single 2 1)‖ -
          |x 2| * ‖A (EuclideanSpace.single 0 1)‖),
        sq_nonneg (|x 1| * ‖A (EuclideanSpace.single 2 1)‖ -
          |x 2| * ‖A (EuclideanSpace.single 1 1)‖)]
    have hxnorm : ∑ j : Fin 3, (x j) ^ 2 = ‖x‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Real.norm_eq_abs, sq_abs]
    rw [hxnorm] at hcs
    have hsq : ‖A x‖ ^ 2 ≤ (Real.sqrt S2 * ‖x‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hS2, mul_comm S2]
      exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans hcs
    exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg S2) (norm_nonneg x))
  have hsq := pow_le_pow_left₀ (norm_nonneg A) hle 2
  rwa [Real.sq_sqrt hS2] at hsq

private lemma sum_single_sq_le_three_mul_norm_clm_sq {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (A : EuclideanSpace ℝ (Fin 3) →L[ℝ] F) :
    ∑ j : Fin 3, ‖A (EuclideanSpace.single j (1 : ℝ))‖ ^ 2 ≤ 3 * ‖A‖ ^ 2 := by
  have hterm : ∀ j : Fin 3, ‖A (EuclideanSpace.single j (1 : ℝ))‖ ^ 2 ≤ ‖A‖ ^ 2 := fun j ↦ by
    have h1 : ‖A (EuclideanSpace.single j (1 : ℝ))‖ ≤ ‖A‖ := by
      simpa using A.le_opNorm (EuclideanSpace.single j (1 : ℝ))
    exact pow_le_pow_left₀ (norm_nonneg _) h1 2
  calc ∑ j : Fin 3, ‖A (EuclideanSpace.single j (1 : ℝ))‖ ^ 2
      ≤ ∑ _j : Fin 3, ‖A‖ ^ 2 := Finset.sum_le_sum fun j _ ↦ hterm j
    _ = 3 * ‖A‖ ^ 2 := by simp

private lemma sum_pi_fin_succ {m : ℕ} {α : Type*} [AddCommMonoid α]
    (f : (Fin (m + 1) → Fin 3) → α) :
    ∑ β : Fin (m + 1) → Fin 3, f β =
      ∑ j : Fin 3, ∑ γ : Fin m → Fin 3, f (Fin.cons j γ) := by
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (m + 1) ↦ Fin 3)).symm _ _ fun β ↦ ?_
  simp

theorem norm_sq_eq_sum_evalIterGradL_zero (v : EuclideanSpace ℝ (Fin 3)) :
    ‖v‖ ^ 2 = ∑ α : Fin 1 → Fin 3, (evalIterGradL 0 α v) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  refine (Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 3)).symm _ _ fun j ↦ ?_)
  rw [Real.norm_eq_abs, sq_abs]
  rfl

theorem norm_sq_le_sum_evalIterGradL :
    ∀ (m : ℕ) (T : IteratedGradient (EuclideanSpace ℝ (Fin 3)) m),
      ‖T‖ ^ 2 ≤ ∑ α : Fin (m + 1) → Fin 3, (evalIterGradL m α T) ^ 2
  | 0, v => (norm_sq_eq_sum_evalIterGradL_zero v).le
  | m + 1, A => by
    rw [sum_pi_fin_succ]
    refine (norm_clm_sq_le_sum_single A).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    have hih := norm_sq_le_sum_evalIterGradL m (A (EuclideanSpace.single j (1 : ℝ)))
    refine hih.trans_eq (Finset.sum_congr rfl fun γ _ ↦ ?_)
    have hcomp : Fin.cons j γ ∘ Fin.succ = γ := by ext i; simp
    rw [evalIterGradL_succ, hcomp, Fin.cons_zero]

theorem sum_evalIterGradL_le_mul_norm_sq :
    ∀ (m : ℕ) (T : IteratedGradient (EuclideanSpace ℝ (Fin 3)) m),
      ∑ α : Fin (m + 1) → Fin 3, (evalIterGradL m α T) ^ 2 ≤ (3 : ℝ) ^ m * ‖T‖ ^ 2
  | 0, v => by simp [norm_sq_eq_sum_evalIterGradL_zero v]
  | m + 1, A => by
    rw [sum_pi_fin_succ]
    have hstep : ∀ j : Fin 3,
        ∑ γ : Fin (m + 1) → Fin 3, (evalIterGradL (m + 1) (Fin.cons j γ) A) ^ 2 ≤
          (3 : ℝ) ^ m * ‖A (EuclideanSpace.single j (1 : ℝ))‖ ^ 2 := fun j ↦ by
      have hih := sum_evalIterGradL_le_mul_norm_sq m (A (EuclideanSpace.single j (1 : ℝ)))
      refine le_trans (le_of_eq ?_) hih
      refine Finset.sum_congr rfl fun γ _ ↦ ?_
      have hcomp : Fin.cons j γ ∘ Fin.succ = γ := by ext i; simp
      rw [evalIterGradL_succ, hcomp, Fin.cons_zero]
    calc ∑ j : Fin 3, ∑ γ : Fin (m + 1) → Fin 3, (evalIterGradL (m + 1) (Fin.cons j γ) A) ^ 2
        ≤ ∑ j : Fin 3, (3 : ℝ) ^ m * ‖A (EuclideanSpace.single j (1 : ℝ))‖ ^ 2 :=
          Finset.sum_le_sum fun j _ ↦ hstep j
      _ = (3 : ℝ) ^ m * ∑ j : Fin 3, ‖A (EuclideanSpace.single j (1 : ℝ))‖ ^ 2 := by
          rw [← Finset.mul_sum]
      _ ≤ (3 : ℝ) ^ m * (3 * ‖A‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (sum_single_sq_le_three_mul_norm_clm_sq A) (by positivity)
      _ = (3 : ℝ) ^ (m + 1) * ‖A‖ ^ 2 := by ring

end IteratedGradientNorms

/-! ### 2. Iterated weak partial derivatives and `Wkp` norm decomposition -/

section WeakIterDeriv

/-- Iterated weak partial derivative along a tuple of coordinate indices `α : Fin m → Fin 3`. -/
def weakIterDeriv (Ω : Set (EuclideanSpace ℝ (Fin 3))) :
    (m : ℕ) → (Fin m → Fin 3) → (EuclideanSpace ℝ (Fin 3) → ℝ) →
      (EuclideanSpace ℝ (Fin 3) → ℝ)
  | 0, _, u => u
  | m + 1, α, u => weakPartialDeriv Ω (α 0) (weakIterDeriv Ω m (α ∘ Fin.succ) u)

@[simp] theorem weakIterDeriv_zero (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (α : Fin 0 → Fin 3) (u : EuclideanSpace ℝ (Fin 3) → ℝ) :
    weakIterDeriv Ω 0 α u = u := rfl

@[simp] theorem weakIterDeriv_succ (Ω : Set (EuclideanSpace ℝ (Fin 3))) (m : ℕ)
    (α : Fin (m + 1) → Fin 3) (u : EuclideanSpace ℝ (Fin 3) → ℝ) :
    weakIterDeriv Ω (m + 1) α u =
      weakPartialDeriv Ω (α 0) (weakIterDeriv Ω m (α ∘ Fin.succ) u) := rfl

theorem weakIterDeriv_memDomainHk {Ω : Set (EuclideanSpace ℝ (Fin 3))} {k : ℕ}
    {u : EuclideanSpace ℝ (Fin 3) → ℝ} (hu : MemDomainHk Ω k u) :
    ∀ (m : ℕ) (_ : m ≤ k) (α : Fin m → Fin 3),
      MemDomainHk Ω (k - m) (weakIterDeriv Ω m α u)
  | 0, _, _ => by simpa using hu
  | m + 1, hm, α => by
    have hprev := weakIterDeriv_memDomainHk hu m (by omega) (α ∘ Fin.succ)
    have hstep : k - m = (k - (m + 1)) + 1 := by omega
    rw [hstep] at hprev
    exact hprev.weakPartialDeriv_mem (α 0)

theorem evalIterGradL_iteratedGradient_ae_eq {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (hΩ : IsOpen Ω) :
    ∀ (m : ℕ) (U : Wkp volume ⟨Ω, hΩ⟩ 2 (m + 1)) {u : EuclideanSpace ℝ (Fin 3) → ℝ},
      (Wkp.value (m + 1) U : EuclideanSpace ℝ (Fin 3) → ℝ) =ᵐ[volume.restrict Ω] u →
      ∀ α : Fin (m + 1) → Fin 3,
        (fun x ↦ evalIterGradL m α (Wkp.iteratedGradient m U x))
          =ᵐ[volume.restrict Ω] weakIterDeriv Ω (m + 1) α u
  | 0, U, u, hU, α => by
    have hu1 : MemDomainHk Ω 1 u := ⟨hΩ, U, hU⟩
    have hline : HasWeakLineDerivOn volume ⟨Ω, hΩ⟩ u
        (fun x ↦ evalIterGradL 0 α (Wkp.iteratedGradient 0 U x))
        (EuclideanSpace.single (α 0) (1 : ℝ)) := by
      have h1 := ((Wkp.hasWeakFDerivOn_value U).hasWeakLineDerivOn
        (EuclideanSpace.single (α 0) (1 : ℝ))).congr_ae hU
      refine h1.congr_ae_deriv (ae_of_all _ fun x ↦ ?_)
      simp only [innerSL_apply_apply, PiLp.inner_apply, Fin.sum_univ_three]
      rw [evalIterGradL_zero]
      generalize hα : α 0 = j
      fin_cases j <;> simp
    exact (weakPartialDeriv_ae_eq_of_hasWeakLineDerivOn (α 0) hu1 hline).symm
  | m + 1, U, u, hU, α => by
    have hUprev : (Wkp.value (m + 1) (Wkp.lowerOrder (m + 1) U) :
        EuclideanSpace ℝ (Fin 3) → ℝ) =ᵐ[volume.restrict Ω] u := by
      simpa only [Wkp.value_succ] using hU
    have hih := evalIterGradL_iteratedGradient_ae_eq hΩ m (Wkp.lowerOrder (m + 1) U) hUprev
      (α ∘ Fin.succ)
    have hmem : MemDomainHk Ω 1 (weakIterDeriv Ω (m + 1) (α ∘ Fin.succ) u) := by
      have hm := weakIterDeriv_memDomainHk (⟨hΩ, U, hU⟩ : MemDomainHk Ω (m + 2) u)
        (m + 1) (by omega) (α ∘ Fin.succ)
      simpa using hm
    have hline : HasWeakLineDerivOn volume ⟨Ω, hΩ⟩
        (weakIterDeriv Ω (m + 1) (α ∘ Fin.succ) u)
        (fun x ↦ evalIterGradL (m + 1) α (Wkp.iteratedGradient (m + 1) U x))
        (EuclideanSpace.single (α 0) (1 : ℝ)) := by
      have hwf := (Wkp.hasWeakFDerivOn_iteratedGradient m U).clm_comp
        (evalIterGradL m (α ∘ Fin.succ))
      exact (hwf.hasWeakLineDerivOn (EuclideanSpace.single (α 0) (1 : ℝ))).congr_ae hih
    exact (weakPartialDeriv_ae_eq_of_hasWeakLineDerivOn (α 0) hmem hline).symm

theorem norm_iteratedGradient_sq_bounds {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (hΩ : IsOpen Ω) (m : ℕ) (U : Wkp volume ⟨Ω, hΩ⟩ 2 (m + 1))
    {u : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hU : (Wkp.value (m + 1) U : EuclideanSpace ℝ (Fin 3) → ℝ) =ᵐ[volume.restrict Ω] u) :
    ‖Wkp.iteratedGradient m U‖ ^ 2 ≤
        ∑ α : Fin (m + 1) → Fin 3, ∫ x in Ω, weakIterDeriv Ω (m + 1) α u x ^ 2 ∧
      ∑ α : Fin (m + 1) → Fin 3, ∫ x in Ω, weakIterDeriv Ω (m + 1) α u x ^ 2 ≤
        (3 : ℝ) ^ m * ‖Wkp.iteratedGradient m U‖ ^ 2 := by
  have hint_g : IntegrableOn (fun x ↦ ‖Wkp.iteratedGradient m U x‖ ^ 2) Ω volume :=
    (Lp.memLp (Wkp.iteratedGradient m U)).norm.integrable_sq
  have hint_eval : ∀ α : Fin (m + 1) → Fin 3,
      IntegrableOn (fun x ↦ (evalIterGradL m α (Wkp.iteratedGradient m U x)) ^ 2) Ω volume := by
    intro α
    have hlp : MemLp (fun x ↦ evalIterGradL m α (Wkp.iteratedGradient m U x)) 2
        (volume.restrict Ω) :=
      (Lp.memLp ((evalIterGradL m α).compLp (Wkp.iteratedGradient m U))).ae_eq
        ((evalIterGradL m α).coeFn_compLp (Wkp.iteratedGradient m U))
    exact hlp.integrable_sq
  have hcongr : ∀ α : Fin (m + 1) → Fin 3,
      ∫ x in Ω, (evalIterGradL m α (Wkp.iteratedGradient m U x)) ^ 2 =
        ∫ x in Ω, weakIterDeriv Ω (m + 1) α u x ^ 2 := fun α ↦ by
    refine integral_congr_ae ?_
    filter_upwards [evalIterGradL_iteratedGradient_ae_eq hΩ m U hU α] with x hx
    rw [hx]
  have hsum_int : ∫ x in Ω, ∑ α : Fin (m + 1) → Fin 3,
        (evalIterGradL m α (Wkp.iteratedGradient m U x)) ^ 2 =
      ∑ α : Fin (m + 1) → Fin 3, ∫ x in Ω, weakIterDeriv Ω (m + 1) α u x ^ 2 := by
    rw [integral_finsetSum _ fun α _ ↦ hint_eval α]
    exact Finset.sum_congr rfl fun α _ ↦ hcongr α
  rw [← Lp.integral_norm_sq_eq_norm_sq (Wkp.iteratedGradient m U), ← hsum_int]
  constructor
  · exact integral_mono_ae hint_g (integrable_finsetSum _ fun α _ ↦ hint_eval α)
      (ae_of_all _ fun x ↦ norm_sq_le_sum_evalIterGradL m _)
  · rw [← integral_const_mul]
    exact integral_mono_ae (integrable_finsetSum _ fun α _ ↦ hint_eval α)
      (hint_g.const_mul _) (ae_of_all _ fun x ↦ sum_evalIterGradL_le_mul_norm_sq m _)

theorem domainHkNormSq_succ_bounds {Ω : Set (EuclideanSpace ℝ (Fin 3))} {k : ℕ}
    {u : EuclideanSpace ℝ (Fin 3) → ℝ} (hu : MemDomainHk Ω (k + 1) u) :
    domainHkNormSq Ω (k + 1) u - domainHkNormSq Ω k u ≤
        ∑ α : Fin (k + 1) → Fin 3, ∫ x in Ω, weakIterDeriv Ω (k + 1) α u x ^ 2 ∧
      ∑ α : Fin (k + 1) → Fin 3, ∫ x in Ω, weakIterDeriv Ω (k + 1) α u x ^ 2 ≤
        (3 : ℝ) ^ k * (domainHkNormSq Ω (k + 1) u - domainHkNormSq Ω k u) := by
  obtain ⟨hΩ, U, hU⟩ := hu
  have hUlow : (Wkp.value k (Wkp.lowerOrder k U) : EuclideanSpace ℝ (Fin 3) → ℝ)
      =ᵐ[volume.restrict Ω] u := by
    simpa only [Wkp.value_succ] using hU
  have h1 := domainHkNormSq_eq_norm_sq U hU
  have h0 := domainHkNormSq_eq_norm_sq (Wkp.lowerOrder k U) hUlow
  have hsplit := Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq k U
  have hsub : domainHkNormSq Ω (k + 1) u - domainHkNormSq Ω k u =
      ‖Wkp.iteratedGradient k U‖ ^ 2 := by
    rw [h1, h0, hsplit]; ring
  rw [hsub]
  exact norm_iteratedGradient_sq_bounds hΩ k U hU

theorem domainHkNormSq_one_eq_sum {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    {u : EuclideanSpace ℝ (Fin 3) → ℝ} (hu : MemDomainHk Ω 1 u) :
    domainHkNormSq Ω 1 u = (∫ x in Ω, u x ^ 2) +
      ∑ j : Fin 3, ∫ x in Ω, weakPartialDeriv Ω j u x ^ 2 := by
  have hb := domainHkNormSq_succ_bounds (k := 0) hu
  have h0 : domainHkNormSq Ω 0 u = ∫ x in Ω, u x ^ 2 :=
    domainHkNormSq_zero_eq_setIntegral_sq hu.isOpen
      ((memDomainHk_zero_iff_memLp hu.isOpen).mp (hu.mono (Nat.zero_le 1)))
  have hsum : ∑ α : Fin 1 → Fin 3, ∫ x in Ω, weakIterDeriv Ω 1 α u x ^ 2 =
      ∑ j : Fin 3, ∫ x in Ω, weakPartialDeriv Ω j u x ^ 2 := by
    refine (Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 3)) _ _ fun α ↦ ?_)
    rfl
  rw [pow_zero, one_mul, h0, hsum] at hb
  linarith

theorem domainHkNormSq_le_sum_weakIterDeriv {Ω : Set (EuclideanSpace ℝ (Fin 3))} :
    ∀ (k : ℕ) {u : EuclideanSpace ℝ (Fin 3) → ℝ}, MemDomainHk Ω k u →
      domainHkNormSq Ω k u ≤
        ∑ m ∈ Finset.range (k + 1),
          ∑ α : Fin m → Fin 3, ∫ x in Ω, weakIterDeriv Ω m α u x ^ 2
  | 0, u, hu => by
    rw [Finset.sum_range_one]
    have h0 : domainHkNormSq Ω 0 u = ∫ x in Ω, u x ^ 2 :=
      domainHkNormSq_zero_eq_setIntegral_sq hu.isOpen
        ((memDomainHk_zero_iff_memLp hu.isOpen).mp hu)
    simp [h0]
  | k + 1, u, hu => by
    rw [Finset.sum_range_succ]
    have hih := domainHkNormSq_le_sum_weakIterDeriv k (hu.mono (Nat.le_succ k))
    have hstep := (domainHkNormSq_succ_bounds hu).1
    linarith

theorem sum_weakIterDeriv_le_mul_domainHkNormSq {Ω : Set (EuclideanSpace ℝ (Fin 3))} :
    ∀ (k : ℕ) {u : EuclideanSpace ℝ (Fin 3) → ℝ}, MemDomainHk Ω k u →
      ∑ m ∈ Finset.range (k + 1),
          ∑ α : Fin m → Fin 3, ∫ x in Ω, weakIterDeriv Ω m α u x ^ 2 ≤
        (3 : ℝ) ^ k * domainHkNormSq Ω k u
  | 0, u, hu => by
    rw [Finset.sum_range_one, pow_zero, one_mul]
    have h0 : domainHkNormSq Ω 0 u = ∫ x in Ω, u x ^ 2 :=
      domainHkNormSq_zero_eq_setIntegral_sq hu.isOpen
        ((memDomainHk_zero_iff_memLp hu.isOpen).mp hu)
    simp [h0]
  | k + 1, u, hu => by
    rw [Finset.sum_range_succ]
    have hih := sum_weakIterDeriv_le_mul_domainHkNormSq k (hu.mono (Nat.le_succ k))
    have hstep := (domainHkNormSq_succ_bounds hu).2
    have hnn_low : 0 ≤ domainHkNormSq Ω k u := domainHkNormSq_nonneg Ω k u
    have hnn_sub : 0 ≤ domainHkNormSq Ω (k + 1) u - domainHkNormSq Ω k u :=
      sub_nonneg.mpr (domainHkNormSq_mono (Nat.le_succ k) hu)
    have h3k : (3 : ℝ) ^ k ≤ (3 : ℝ) ^ (k + 1) := by
      rw [pow_succ]; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 3) k]
    nlinarith [mul_le_mul_of_nonneg_right h3k hnn_low,
      mul_le_mul_of_nonneg_right h3k hnn_sub]

end WeakIterDeriv

/-! ### 3. Fourier symbol of iterated derivatives and `domainHkNormSq` ↔ `fourierHkSq` -/

section FourierNormEquiv

private lemma weakIterDeriv_ext_props {L₁ L₂ h : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    {k : ℕ} {u : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hu : MemPeriodicDomainHk L₁ L₂ h k u) (hper : IsBoxPeriodicAE L₁ L₂ h u) :
    ∀ (m : ℕ) (_ : m ≤ k) (α : Fin m → Fin 3),
      MemDomainHk (extPeriodicBox L₁ L₂ h) (k - m)
          (weakIterDeriv (extPeriodicBox L₁ L₂ h) m α u) ∧
      IsBoxPeriodicAE L₁ L₂ h (weakIterDeriv (extPeriodicBox L₁ L₂ h) m α u) ∧
      weakIterDeriv (extPeriodicBox L₁ L₂ h) m α u =ᵐ[volume.restrict (periodicBox L₁ L₂ h)]
        weakIterDeriv (periodicBox L₁ L₂ h) m α u ∧
      ∀ ξ : Mode3, perFourierCoeff L₁ L₂ h (weakIterDeriv (periodicBox L₁ L₂ h) m α u) ξ =
        (∏ i : Fin m, (Complex.I * (modeFreq L₁ L₂ h ξ (α i) : ℂ))) *
          perFourierCoeff L₁ L₂ h u ξ
  | 0, _, _ => ⟨by simpa using hu.2, hper, Filter.EventuallyEq.rfl, fun ξ ↦ by simp⟩
  | m + 1, hm, α => by
    obtain ⟨hmem_prev, hper_prev, hae_prev, hcoeff_prev⟩ :=
      weakIterDeriv_ext_props hL₁ hL₂ hh hu hper m (by omega) (α ∘ Fin.succ)
    have h1 : 1 ≤ k - m := by omega
    have hmem_prev_1 : MemDomainHk (extPeriodicBox L₁ L₂ h) 1
        (weakIterDeriv (extPeriodicBox L₁ L₂ h) m (α ∘ Fin.succ) u) := hmem_prev.mono h1
    have hstep : k - m = (k - (m + 1)) + 1 := by omega
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hstep] at hmem_prev
      exact hmem_prev.weakPartialDeriv_mem (α 0)
    · exact hper_prev.weakPartialDeriv_ext hmem_prev_1 (α 0)
    · simp only [weakIterDeriv_succ]
      refine (weakPartialDeriv_extPeriodicBox_ae_eq_periodicBox hmem_prev_1 (α 0)).trans ?_
      rw [weakPartialDeriv_congr_ae (α 0) hae_prev]
    · intro ξ
      simp only [weakIterDeriv_succ]
      have hcongr := perFourierCoeff_congr_ae (L₁ := L₁) (L₂ := L₂) (h := h)
        ((weakPartialDeriv_extPeriodicBox_ae_eq_periodicBox hmem_prev_1 (α 0)).trans (by
          rw [weakPartialDeriv_congr_ae (α 0) hae_prev])) ξ
      have hfc := perFourierCoeff_weakPartialDeriv hL₁ hL₂ hh hmem_prev_1 hper_prev (α 0) ξ
      rw [← hcongr, perFourierCoeff_congr_ae
        (weakPartialDeriv_extPeriodicBox_ae_eq_periodicBox hmem_prev_1 (α 0)) ξ,
        hfc, perFourierCoeff_congr_ae hae_prev ξ, hcoeff_prev ξ, Fin.prod_univ_succ]
      simp only [Function.comp_apply]
      ring

theorem perFourierCoeff_weakIterDeriv {L₁ L₂ h : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    {k m : ℕ} (hm : m ≤ k) {u : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hu : MemPeriodicDomainHk L₁ L₂ h k u) (hper : IsBoxPeriodicAE L₁ L₂ h u)
    (α : Fin m → Fin 3) (ξ : Mode3) :
    perFourierCoeff L₁ L₂ h (weakIterDeriv (periodicBox L₁ L₂ h) m α u) ξ =
      (∏ i : Fin m, (Complex.I * (modeFreq L₁ L₂ h ξ (α i) : ℂ))) *
        perFourierCoeff L₁ L₂ h u ξ :=
  (weakIterDeriv_ext_props hL₁ hL₂ hh hu hper m hm α).2.2.2 ξ

private lemma sum_prod_sq_modeFreq {L₁ L₂ h : ℝ} (ξ : Mode3) :
    ∀ m : ℕ, ∑ α : Fin m → Fin 3, ∏ i : Fin m, (modeFreq L₁ L₂ h ξ (α i)) ^ 2 =
      (modeFreqSq L₁ L₂ h ξ) ^ m
  | 0 => by simp
  | m + 1 => by
    rw [sum_pi_fin_succ, pow_succ']
    conv_rhs => lhs; rw [modeFreqSq_def]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← sum_prod_sq_modeFreq (L₁ := L₁) (L₂ := L₂) (h := h) ξ m, Finset.mul_sum]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [Fin.prod_univ_succ]
    simp

theorem hasSum_modeFreqSq_pow_perFourierCoeff {L₁ L₂ h : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h) {k m : ℕ} (hm : m ≤ k)
    {u : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hu : MemPeriodicDomainHk L₁ L₂ h k u) (hper : IsBoxPeriodicAE L₁ L₂ h u) :
    HasSum (fun ξ : Mode3 ↦ (modeFreqSq L₁ L₂ h ξ) ^ m * ‖perFourierCoeff L₁ L₂ h u ξ‖ ^ 2)
      ((boxVolume L₁ L₂ h)⁻¹ *
        ∑ α : Fin m → Fin 3,
          ∫ x in periodicBox L₁ L₂ h, weakIterDeriv (periodicBox L₁ L₂ h) m α u x ^ 2) := by
  have hα : ∀ α : Fin m → Fin 3,
      HasSum (fun ξ : Mode3 ↦
          (∏ i : Fin m, (modeFreq L₁ L₂ h ξ (α i)) ^ 2) * ‖perFourierCoeff L₁ L₂ h u ξ‖ ^ 2)
        ((boxVolume L₁ L₂ h)⁻¹ *
          ∫ x in periodicBox L₁ L₂ h, weakIterDeriv (periodicBox L₁ L₂ h) m α u x ^ 2) := by
    intro α
    have hlp : MemLp (weakIterDeriv (periodicBox L₁ L₂ h) m α u) 2
        (volume.restrict (periodicBox L₁ L₂ h)) :=
      (memDomainHk_zero_iff_memLp (isOpen_periodicBox L₁ L₂ h)).mp
        ((weakIterDeriv_memDomainHk hu.1 m hm α).mono (Nat.zero_le _))
    have hs := hasSum_sq_perFourierCoeff hL₁ hL₂ hh hlp
    refine hs.congr_fun fun ξ ↦ ?_
    rw [perFourierCoeff_weakIterDeriv hL₁ hL₂ hh hm hu hper α ξ, norm_mul, mul_pow,
      Complex.norm_prod, ← Finset.prod_pow]
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hsum := hasSum_sum fun α (_ : α ∈ (Finset.univ : Finset (Fin m → Fin 3))) ↦ hα α
  rw [← Finset.mul_sum] at hsum
  refine hsum.congr_fun fun ξ ↦ ?_
  rw [← Finset.sum_mul, sum_prod_sq_modeFreq]

theorem sum_setIntegral_sq_weakIterDeriv_eq {L₁ L₂ h : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h) {k m : ℕ} (hm : m ≤ k)
    {u : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hu : MemPeriodicDomainHk L₁ L₂ h k u) (hper : IsBoxPeriodicAE L₁ L₂ h u) :
    ∑ α : Fin m → Fin 3,
        ∫ x in periodicBox L₁ L₂ h, weakIterDeriv (periodicBox L₁ L₂ h) m α u x ^ 2 =
      boxVolume L₁ L₂ h *
        ∑' ξ : Mode3, (modeFreqSq L₁ L₂ h ξ) ^ m * ‖perFourierCoeff L₁ L₂ h u ξ‖ ^ 2 := by
  have hs := (hasSum_modeFreqSq_pow_perFourierCoeff hL₁ hL₂ hh hm hu hper).tsum_eq
  rw [hs, ← mul_assoc, mul_inv_cancel₀ (boxVolume_pos hL₁ hL₂ hh).ne', one_mul]

theorem sum_pow_le_one_add_pow (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    ∑ m ∈ Finset.range (k + 1), x ^ m ≤ (1 + x) ^ k := by
  rw [add_comm 1 x, add_pow]
  refine Finset.sum_le_sum fun m hm ↦ ?_
  rw [one_pow, mul_one]
  have h1 : (1 : ℝ) ≤ (k.choose m : ℝ) := by
    exact_mod_cast Nat.choose_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))
  nlinarith [pow_nonneg hx m]

private lemma one_add_pow_le_two_pow_mul_sum_pow (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (1 + x) ^ k ≤ (2 : ℝ) ^ k * ∑ m ∈ Finset.range (k + 1), x ^ m := by
  rw [add_comm 1 x, add_pow, Finset.mul_sum]
  refine Finset.sum_le_sum fun m _ ↦ ?_
  rw [one_pow, mul_one]
  have hle : (k.choose m : ℝ) ≤ (2 : ℝ) ^ k := by
    exact_mod_cast Nat.choose_le_two_pow k m
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right hle (pow_nonneg hx m)

theorem summable_modeWeight_perFourierCoeff {L₁ L₂ h : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h) {k : ℕ}
    {u : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hu : MemPeriodicDomainHk L₁ L₂ h k u) (hper : IsBoxPeriodicAE L₁ L₂ h u) :
    Summable (fun ξ : Mode3 ↦ modeWeight L₁ L₂ h k ξ * ‖perFourierCoeff L₁ L₂ h u ξ‖ ^ 2) := by
  have hsum_range : Summable (fun ξ : Mode3 ↦
      (2 : ℝ) ^ k * ∑ m ∈ Finset.range (k + 1),
        (modeFreqSq L₁ L₂ h ξ) ^ m * ‖perFourierCoeff L₁ L₂ h u ξ‖ ^ 2) := by
    refine Summable.mul_left _ (summable_sum fun m hm ↦ ?_)
    exact (hasSum_modeFreqSq_pow_perFourierCoeff hL₁ hL₂ hh
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)) hu hper).summable
  refine Summable.of_nonneg_of_le (fun ξ ↦ mul_nonneg (modeWeight_pos k ξ).le (sq_nonneg _))
    (fun ξ ↦ ?_) hsum_range
  rw [← Finset.sum_mul, ← mul_assoc, modeWeight_def]
  exact mul_le_mul_of_nonneg_right
    (one_add_pow_le_two_pow_mul_sum_pow k (modeFreqSq_nonneg ξ)) (sq_nonneg _)

theorem domainHkNormSq_le_fourierHkSq {L₁ L₂ h : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h) {k : ℕ}
    {u : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hu : MemPeriodicDomainHk L₁ L₂ h k u) (hper : IsBoxPeriodicAE L₁ L₂ h u) :
    domainHkNormSq (periodicBox L₁ L₂ h) k u ≤
      fourierHkSq L₁ L₂ h k (perFourierCoeff L₁ L₂ h u) := by
  refine (domainHkNormSq_le_sum_weakIterDeriv k hu.1).trans ?_
  have hrewrite : ∑ m ∈ Finset.range (k + 1),
        ∑ α : Fin m → Fin 3,
          ∫ x in periodicBox L₁ L₂ h, weakIterDeriv (periodicBox L₁ L₂ h) m α u x ^ 2 =
      boxVolume L₁ L₂ h *
        ∑' ξ : Mode3, (∑ m ∈ Finset.range (k + 1), (modeFreqSq L₁ L₂ h ξ) ^ m) *
          ‖perFourierCoeff L₁ L₂ h u ξ‖ ^ 2 := by
    have h1 : ∀ m ∈ Finset.range (k + 1),
        ∑ α : Fin m → Fin 3,
            ∫ x in periodicBox L₁ L₂ h, weakIterDeriv (periodicBox L₁ L₂ h) m α u x ^ 2 =
          boxVolume L₁ L₂ h *
            ∑' ξ : Mode3, (modeFreqSq L₁ L₂ h ξ) ^ m * ‖perFourierCoeff L₁ L₂ h u ξ‖ ^ 2 :=
      fun m hm ↦ sum_setIntegral_sq_weakIterDeriv_eq hL₁ hL₂ hh
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)) hu hper
    rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
    congr 1
    rw [← Summable.tsum_finsetSum fun m hm ↦
      (hasSum_modeFreqSq_pow_perFourierCoeff hL₁ hL₂ hh
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)) hu hper).summable]
    exact tsum_congr fun ξ ↦ (Finset.sum_mul _ _ _).symm
  rw [hrewrite, fourierHkSq_def]
  refine mul_le_mul_of_nonneg_left ?_ (boxVolume_pos hL₁ hL₂ hh).le
  refine Summable.tsum_le_tsum (fun ξ ↦ ?_) ?_
    (summable_modeWeight_perFourierCoeff hL₁ hL₂ hh hu hper)
  · rw [modeWeight_def]
    exact mul_le_mul_of_nonneg_right
      (sum_pow_le_one_add_pow k (modeFreqSq_nonneg ξ)) (sq_nonneg _)
  · simp_rw [Finset.sum_mul]
    exact summable_sum fun m hm ↦
      (hasSum_modeFreqSq_pow_perFourierCoeff hL₁ hL₂ hh
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)) hu hper).summable

theorem fourierHkSq_le_mul_domainHkNormSq {L₁ L₂ h : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h) {k : ℕ}
    {u : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hu : MemPeriodicDomainHk L₁ L₂ h k u) (hper : IsBoxPeriodicAE L₁ L₂ h u) :
    fourierHkSq L₁ L₂ h k (perFourierCoeff L₁ L₂ h u) ≤
      (6 : ℝ) ^ k * domainHkNormSq (periodicBox L₁ L₂ h) k u := by
  have hsum_s : Summable (fun ξ : Mode3 ↦
      (∑ m ∈ Finset.range (k + 1), (modeFreqSq L₁ L₂ h ξ) ^ m) *
        ‖perFourierCoeff L₁ L₂ h u ξ‖ ^ 2) := by
    simp_rw [Finset.sum_mul]
    exact summable_sum fun m hm ↦
      (hasSum_modeFreqSq_pow_perFourierCoeff hL₁ hL₂ hh
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)) hu hper).summable
  have h1 : fourierHkSq L₁ L₂ h k (perFourierCoeff L₁ L₂ h u) ≤
      (2 : ℝ) ^ k * (boxVolume L₁ L₂ h *
        ∑' ξ : Mode3, (∑ m ∈ Finset.range (k + 1), (modeFreqSq L₁ L₂ h ξ) ^ m) *
          ‖perFourierCoeff L₁ L₂ h u ξ‖ ^ 2) := by
    rw [fourierHkSq_def, mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (boxVolume_pos hL₁ hL₂ hh).le
    rw [← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun ξ ↦ ?_)
      (summable_modeWeight_perFourierCoeff hL₁ hL₂ hh hu hper) (hsum_s.mul_left _)
    rw [← mul_assoc, modeWeight_def]
    exact mul_le_mul_of_nonneg_right
      (one_add_pow_le_two_pow_mul_sum_pow k (modeFreqSq_nonneg ξ)) (sq_nonneg _)
  have h2 : boxVolume L₁ L₂ h *
        ∑' ξ : Mode3, (∑ m ∈ Finset.range (k + 1), (modeFreqSq L₁ L₂ h ξ) ^ m) *
          ‖perFourierCoeff L₁ L₂ h u ξ‖ ^ 2 =
      ∑ m ∈ Finset.range (k + 1),
        ∑ α : Fin m → Fin 3,
          ∫ x in periodicBox L₁ L₂ h, weakIterDeriv (periodicBox L₁ L₂ h) m α u x ^ 2 := by
    have hterm : ∀ m ∈ Finset.range (k + 1),
        ∑ α : Fin m → Fin 3,
            ∫ x in periodicBox L₁ L₂ h, weakIterDeriv (periodicBox L₁ L₂ h) m α u x ^ 2 =
          boxVolume L₁ L₂ h *
            ∑' ξ : Mode3, (modeFreqSq L₁ L₂ h ξ) ^ m * ‖perFourierCoeff L₁ L₂ h u ξ‖ ^ 2 :=
      fun m hm ↦ sum_setIntegral_sq_weakIterDeriv_eq hL₁ hL₂ hh
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)) hu hper
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    congr 1
    simp_rw [Finset.sum_mul]
    exact Summable.tsum_finsetSum fun m hm ↦
      (hasSum_modeFreqSq_pow_perFourierCoeff hL₁ hL₂ hh
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)) hu hper).summable
  rw [h2] at h1
  refine h1.trans ?_
  have h3 := sum_weakIterDeriv_le_mul_domainHkNormSq k hu.1
  calc (2 : ℝ) ^ k * ∑ m ∈ Finset.range (k + 1),
          ∑ α : Fin m → Fin 3,
            ∫ x in periodicBox L₁ L₂ h, weakIterDeriv (periodicBox L₁ L₂ h) m α u x ^ 2
      ≤ (2 : ℝ) ^ k * ((3 : ℝ) ^ k * domainHkNormSq (periodicBox L₁ L₂ h) k u) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = (6 : ℝ) ^ k * domainHkNormSq (periodicBox L₁ L₂ h) k u := by
        rw [← mul_assoc, ← mul_pow]; norm_num

theorem domainHkNormSq_zero_eq_fourierHkSq {L₁ L₂ h : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    {u : EuclideanSpace ℝ (Fin 3) → ℝ} (hu : MemDomainHk (periodicBox L₁ L₂ h) 0 u) :
    domainHkNormSq (periodicBox L₁ L₂ h) 0 u =
      fourierHkSq L₁ L₂ h 0 (perFourierCoeff L₁ L₂ h u) := by
  have hlp := (memDomainHk_zero_iff_memLp (isOpen_periodicBox L₁ L₂ h)).mp hu
  rw [domainHkNormSq_zero_eq_setIntegral_sq (isOpen_periodicBox L₁ L₂ h) hlp,
    setIntegral_sq_eq_fourierHkSq_zero hL₁ hL₂ hh hlp]

theorem domainHkNormSq_one_eq_fourierHkSq {L₁ L₂ h : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    {u : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hu : MemPeriodicDomainHk L₁ L₂ h 1 u) (hper : IsBoxPeriodicAE L₁ L₂ h u) :
    domainHkNormSq (periodicBox L₁ L₂ h) 1 u =
      fourierHkSq L₁ L₂ h 1 (perFourierCoeff L₁ L₂ h u) := by
  have h0 := (hasSum_modeFreqSq_pow_perFourierCoeff hL₁ hL₂ hh (m := 0) (by omega) hu hper)
  have h1 := (hasSum_modeFreqSq_pow_perFourierCoeff hL₁ hL₂ hh (m := 1) (by omega) hu hper)
  have hadd := h0.add h1
  have htsum := hadd.tsum_eq
  rw [domainHkNormSq_one_eq_sum hu.1, fourierHkSq_def]
  have hfn : (fun ξ : Mode3 ↦ modeWeight L₁ L₂ h 1 ξ * ‖perFourierCoeff L₁ L₂ h u ξ‖ ^ 2) =
      fun ξ ↦ (modeFreqSq L₁ L₂ h ξ) ^ 0 * ‖perFourierCoeff L₁ L₂ h u ξ‖ ^ 2 +
        (modeFreqSq L₁ L₂ h ξ) ^ 1 * ‖perFourierCoeff L₁ L₂ h u ξ‖ ^ 2 := by
    ext ξ; simp [modeWeight_def]; ring
  rw [hfn, htsum, ← mul_add, ← mul_assoc, mul_inv_cancel₀ (boxVolume_pos hL₁ hL₂ hh).ne', one_mul]
  have heq0 : ∑ α : Fin 0 → Fin 3,
        ∫ x in periodicBox L₁ L₂ h, weakIterDeriv (periodicBox L₁ L₂ h) 0 α u x ^ 2 =
      ∫ x in periodicBox L₁ L₂ h, u x ^ 2 := by simp
  have heq1 : ∑ α : Fin 1 → Fin 3,
        ∫ x in periodicBox L₁ L₂ h, weakIterDeriv (periodicBox L₁ L₂ h) 1 α u x ^ 2 =
      ∑ j : Fin 3, ∫ x in periodicBox L₁ L₂ h, weakPartialDeriv (periodicBox L₁ L₂ h) j u x ^ 2 :=
    Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 3)) _ _ fun _ ↦ rfl
  rw [heq0, heq1]

theorem domainHkNormSq_two_bounds_tsum {L₁ L₂ h : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    {u : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hu : MemPeriodicDomainHk L₁ L₂ h 2 u) (hper : IsBoxPeriodicAE L₁ L₂ h u) :
    domainHkNormSq (periodicBox L₁ L₂ h) 2 u ≤
        boxVolume L₁ L₂ h * ∑' ξ : Mode3,
          (1 + modeFreqSq L₁ L₂ h ξ + (modeFreqSq L₁ L₂ h ξ) ^ 2) *
            ‖perFourierCoeff L₁ L₂ h u ξ‖ ^ 2 ∧
      boxVolume L₁ L₂ h * ∑' ξ : Mode3,
          (1 + modeFreqSq L₁ L₂ h ξ + (1 / 3 : ℝ) * (modeFreqSq L₁ L₂ h ξ) ^ 2) *
            ‖perFourierCoeff L₁ L₂ h u ξ‖ ^ 2 ≤
        domainHkNormSq (periodicBox L₁ L₂ h) 2 u := by
  have h1eq := domainHkNormSq_one_eq_fourierHkSq hL₁ hL₂ hh (hu.mono (by omega)) hper
  have hstep := domainHkNormSq_succ_bounds (k := 1) hu.1
  have hs0 := (hasSum_modeFreqSq_pow_perFourierCoeff hL₁ hL₂ hh (m := 0) (by omega) hu hper)
  have hs1 := (hasSum_modeFreqSq_pow_perFourierCoeff hL₁ hL₂ hh (m := 1) (by omega) hu hper)
  have hs2 := (hasSum_modeFreqSq_pow_perFourierCoeff hL₁ hL₂ hh (m := 2) (by omega) hu hper)
  have h2eq := sum_setIntegral_sq_weakIterDeriv_eq hL₁ hL₂ hh (m := 2) (by omega) hu hper
  have h1tsum : domainHkNormSq (periodicBox L₁ L₂ h) 1 u =
      boxVolume L₁ L₂ h * ∑' ξ : Mode3,
        (1 + modeFreqSq L₁ L₂ h ξ) * ‖perFourierCoeff L₁ L₂ h u ξ‖ ^ 2 := by
    rw [h1eq, fourierHkSq_def]
    congr 1; exact tsum_congr fun ξ ↦ by simp [modeWeight_def]
  have hs01 : Summable (fun ξ : Mode3 ↦
      (1 + modeFreqSq L₁ L₂ h ξ) * ‖perFourierCoeff L₁ L₂ h u ξ‖ ^ 2) := by
    have := hs0.summable.add hs1.summable
    refine this.congr fun ξ ↦ by simp; ring
  have htsum_up : ∑' ξ : Mode3,
        (1 + modeFreqSq L₁ L₂ h ξ + (modeFreqSq L₁ L₂ h ξ) ^ 2) *
          ‖perFourierCoeff L₁ L₂ h u ξ‖ ^ 2 =
      (∑' ξ : Mode3, (1 + modeFreqSq L₁ L₂ h ξ) * ‖perFourierCoeff L₁ L₂ h u ξ‖ ^ 2) +
        ∑' ξ : Mode3, (modeFreqSq L₁ L₂ h ξ) ^ 2 * ‖perFourierCoeff L₁ L₂ h u ξ‖ ^ 2 := by
    rw [← hs01.tsum_add hs2.summable]
    exact tsum_congr fun ξ ↦ by ring
  have htsum_lo : ∑' ξ : Mode3,
        (1 + modeFreqSq L₁ L₂ h ξ + (1 / 3 : ℝ) * (modeFreqSq L₁ L₂ h ξ) ^ 2) *
          ‖perFourierCoeff L₁ L₂ h u ξ‖ ^ 2 =
      (∑' ξ : Mode3, (1 + modeFreqSq L₁ L₂ h ξ) * ‖perFourierCoeff L₁ L₂ h u ξ‖ ^ 2) +
        (1 / 3 : ℝ) * ∑' ξ : Mode3,
          (modeFreqSq L₁ L₂ h ξ) ^ 2 * ‖perFourierCoeff L₁ L₂ h u ξ‖ ^ 2 := by
    rw [← tsum_mul_left, ← hs01.tsum_add (hs2.summable.mul_left _)]
    exact tsum_congr fun ξ ↦ by ring
  rw [htsum_up, htsum_lo, mul_add, mul_add, ← h1tsum, ← h2eq]
  rw [pow_one] at hstep
  constructor <;> linarith

end FourierNormEquiv

end TauCeti.PDE
