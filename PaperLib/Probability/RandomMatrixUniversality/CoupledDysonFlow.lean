/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.RandomMatrixUniversality.UnitaryInvariance

/-!
# Coupled Dyson Ornstein--Uhlenbeck Flow and Clamping

This file constructs the discrete-time coupled Dyson Ornstein--Uhlenbeck chain `dysonChain`
driven by i.i.d. GUE matrices, proves its joint trajectory law equivalence with the linear matrix
Ornstein--Uhlenbeck chain `matrixOUChain`, and establishes exact gap-preserving properties of the
clamped intermediate vector `beyClmpV`.
-/

open MeasureTheory ProbabilityTheory Set Filter TauCeti.Probability
open scoped ENNReal NNReal BigOperators Matrix ComplexConjugate

@[expose] public section

namespace ProbabilityTheory

/-! ### Section 1: Coupled Dyson OU chain, matrix OU chain, and law equivalences -/

section CoupledChain

/-- Rescaled `m`-tuple of microscopic bulk gaps for an arbitrary vector `x : Fin N → ℝ`,
matching `bulkGapTuple` when `x = eigAsc A hA`. -/
noncomputable def vecGapTuple {N : ℕ} (x : Fin N → ℝ) (i : Fin N) (m : ℕ) : Fin m → ℝ :=
  fun r ↦ (N : ℝ) * stdSemicircleDensity (semicircleClassicalLocation N i.rev) *
    (if h : i.val + (r.val + 1) < N then x ⟨i.val + (r.val + 1), h⟩ - x i else 0)

@[simp] theorem vecGapTuple_eigAsc {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (hA : A.IsHermitian)
    (i : Fin N) (m : ℕ) :
    vecGapTuple (eigAsc A hA) i m = bulkGapTuple A hA i m := rfl

/-- Single discrete Dyson Ornstein--Uhlenbeck step: maps an eigenvalue vector `x : Fin N → ℝ`
and Gaussian coordinates `g` to `eigAsc (matrixOUMix δ (diagReal x) g)`. -/
noncomputable def dysonStep {N : ℕ} (δ : ℝ) (g : Fin N × Fin N → ℝ) (x : Fin N → ℝ) :
    Fin N → ℝ :=
  eigAsc (matrixOUMix δ (diagReal x) g) (isHermitian_matrixOUMix δ (isHermitian_diagReal x) g)

/-- Discrete-time coupled Dyson Ornstein--Uhlenbeck chain driven by `g : ℕ → Fin N × Fin N → ℝ`. -/
noncomputable def dysonChain {N : ℕ} (δ : ℝ) (g : ℕ → Fin N × Fin N → ℝ) (x₀ : Fin N → ℝ) :
    ℕ → Fin N → ℝ
  | 0 => x₀
  | k + 1 => dysonStep δ (g k) (dysonChain δ g x₀ k)

/-- Linear matrix Ornstein--Uhlenbeck chain driven by `g : ℕ → Fin N × Fin N → ℝ`. -/
noncomputable def matrixOUChain {N : ℕ} (δ : ℝ) (g : ℕ → Fin N × Fin N → ℝ)
    (A₀ : Matrix (Fin N) (Fin N) ℂ) : ℕ → Matrix (Fin N) (Fin N) ℂ
  | 0 => A₀
  | k + 1 => matrixOUMix δ (matrixOUChain δ g A₀ k) (g k)

/-- Product probability measure for `K` independent `GUE(N)` coordinate draws. -/
noncomputable def dysonChainMeasure (N K : ℕ) : Measure (Fin K → Fin N × Fin N → ℝ) :=
  Measure.pi (fun _ : Fin K ↦ gaussianMatrixMeasure N)

/-- Definitional expansion of `dysonChainMeasure`. -/
theorem dysonChainMeasure_def (N K : ℕ) :
    dysonChainMeasure N K = Measure.pi (fun _ : Fin K ↦ gaussianMatrixMeasure N) := rfl

instance isProbabilityMeasure_dysonChainMeasure (N K : ℕ) :
    IsProbabilityMeasure (dysonChainMeasure N K) := by
  unfold dysonChainMeasure; infer_instance

/-- Extend a finite noise sequence `g : Fin K → Fin N × Fin N → ℝ` by zero past `K`. -/
def extendNoise {N K : ℕ} (g : Fin K → Fin N × Fin N → ℝ) (k : ℕ) : Fin N × Fin N → ℝ :=
  if h : k < K then g ⟨k, h⟩ else 0

@[simp] theorem extendNoise_of_lt {N K : ℕ} (g : Fin K → Fin N × Fin N → ℝ) {k : ℕ}
    (hk : k < K) : extendNoise g k = g ⟨k, hk⟩ := by simp [extendNoise, hk]

@[simp] theorem extendNoise_of_ge {N K : ℕ} (g : Fin K → Fin N × Fin N → ℝ) {k : ℕ}
    (hk : K ≤ k) : extendNoise g k = 0 := by simp [extendNoise, not_lt.mpr hk]

@[simp] theorem dysonChain_zero {N : ℕ} (δ : ℝ) (g : ℕ → Fin N × Fin N → ℝ) (x₀ : Fin N → ℝ) :
    dysonChain δ g x₀ 0 = x₀ := rfl

@[simp] theorem dysonChain_succ {N : ℕ} (δ : ℝ) (g : ℕ → Fin N × Fin N → ℝ) (x₀ : Fin N → ℝ)
    (k : ℕ) :
    dysonChain δ g x₀ (k + 1) = dysonStep δ (g k) (dysonChain δ g x₀ k) := rfl

@[simp] theorem matrixOUChain_zero {N : ℕ} (δ : ℝ) (g : ℕ → Fin N × Fin N → ℝ)
    (A₀ : Matrix (Fin N) (Fin N) ℂ) :
    matrixOUChain δ g A₀ 0 = A₀ := rfl

@[simp] theorem matrixOUChain_succ {N : ℕ} (δ : ℝ) (g : ℕ → Fin N × Fin N → ℝ)
    (A₀ : Matrix (Fin N) (Fin N) ℂ) (k : ℕ) :
    matrixOUChain δ g A₀ (k + 1) = matrixOUMix δ (matrixOUChain δ g A₀ k) (g k) := rfl

/-- `matrixOUChain` preserves Hermiticity at every step. -/
theorem isHermitian_matrixOUChain {N : ℕ} (δ : ℝ) (g : ℕ → Fin N × Fin N → ℝ)
    {A₀ : Matrix (Fin N) (Fin N) ℂ} (hA₀ : A₀.IsHermitian) :
    ∀ k : ℕ, (matrixOUChain δ g A₀ k).IsHermitian
  | 0 => hA₀
  | k + 1 => isHermitian_matrixOUMix δ (isHermitian_matrixOUChain δ g hA₀ k) (g k)

/-- `dysonStep` outputs a monotone nondecreasing vector. -/
theorem monotone_dysonStep {N : ℕ} (δ : ℝ) (g : Fin N × Fin N → ℝ) (x : Fin N → ℝ) :
    Monotone (dysonStep δ g x) :=
  monotone_eigAsc _ _

/-- `dysonChain` is monotone at every step `k` when `x₀` is monotone. -/
theorem monotone_dysonChain {N : ℕ} (δ : ℝ) (g : ℕ → Fin N × Fin N → ℝ) {x₀ : Fin N → ℝ}
    (hx₀ : Monotone x₀) : ∀ k : ℕ, Monotone (dysonChain δ g x₀ k)
  | 0 => hx₀
  | k + 1 => monotone_dysonStep δ (g k) (dysonChain δ g x₀ k)

/-- Order-preservation (Weyl monotonicity) of `dysonStep` in the initial vector. -/
theorem dysonStep_mono {N : ℕ} (δ : ℝ) (g : Fin N × Fin N → ℝ) {x y : Fin N → ℝ}
    (hxy : ∀ a, x a ≤ y a) (a : Fin N) :
    dysonStep δ g x a ≤ dysonStep δ g y a := by
  have hsc : ∀ c : Fin N, Real.sqrt (1 - δ) * x c ≤ Real.sqrt (1 - δ) * y c := fun c ↦
    mul_le_mul_of_nonneg_left (hxy c) (Real.sqrt_nonneg _)
  have hB : (((Real.sqrt δ : ℝ) : ℂ) • gaussianEnsemble 2 N g).IsHermitian :=
    (isHermitian_gaussianEnsemble 2 N g).smul (Complex.conj_ofReal _)
  have h1 := eigAsc_add_diagReal_mono hsc hB a
  have heq : ∀ z : Fin N → ℝ,
      matrixOUMix δ (diagReal z) g =
        diagReal (fun c ↦ Real.sqrt (1 - δ) * z c) +
          ((Real.sqrt δ : ℝ) : ℂ) • gaussianEnsemble 2 N g := fun z ↦ by
    ext u v; simp only [matrixOUMix_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      diagReal_apply]
    split_ifs <;> push_cast <;> ring
  have hsub : ∀ {A B : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) (hB' : B.IsHermitian),
      A = B → eigAsc A hA a = eigAsc B hB' a := by rintro A _ hA hB' rfl; rfl
  rw [dysonStep, hsub _ _ (heq x), dysonStep, hsub _ _ (heq y)]
  exact h1

/-- Order-preservation of `dysonChain` at every step `k`. -/
theorem dysonChain_mono {N : ℕ} (δ : ℝ) (g : ℕ → Fin N × Fin N → ℝ) {x y : Fin N → ℝ}
    (hxy : ∀ a, x a ≤ y a) : ∀ k a, dysonChain δ g x k a ≤ dysonChain δ g y k a
  | 0, a => hxy a
  | k + 1, a => dysonStep_mono δ (g k) (dysonChain_mono δ g hxy k) a

section NormContraction

open scoped Matrix.Norms.L2Operator

/-- Operator-norm bound for a real diagonal matrix `diagReal z`. -/
theorem norm_diagReal_le {N : ℕ} {z : Fin N → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hz : ∀ a, |z a| ≤ C) : ‖diagReal z‖ ≤ C := by
  have hclm : ‖diagReal z‖ = ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (diagReal z)‖ := by
    simpa using (Matrix.l2_opNorm_toEuclideanCLM (A := diagReal z)).symm
  rw [hclm]
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun v ↦ ?_
  have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (diagReal z) v‖ ^ 2 ≤ (C * ‖v‖) ^ 2 := by
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hj : (Matrix.toEuclideanCLM (𝕜 := ℂ) (diagReal z) v) j = ((z j : ℝ) : ℂ) * v j := by
      change (diagReal z *ᵥ v.ofLp) j = _
      simp [Matrix.mulVec, dotProduct, diagReal_apply]
    rw [hj, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hz j) 2) (sq_nonneg _)
  nlinarith [norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℂ) (diagReal z) v),
    mul_nonneg hC (norm_nonneg v)]

/-- `ℓ^∞`-contraction for `dysonStep`: if `|x c - y c| ≤ C` for all `c`, then
`|dysonStep δ g x a - dysonStep δ g y a| ≤ √(1 - δ) * C`. -/
theorem abs_dysonStep_sub_le {N : ℕ} (δ : ℝ) (g : Fin N × Fin N → ℝ) {x y : Fin N → ℝ}
    {C : ℝ} (hC : 0 ≤ C) (hxy : ∀ c, |x c - y c| ≤ C) (a : Fin N) :
    |dysonStep δ g x a - dysonStep δ g y a| ≤ Real.sqrt (1 - δ) * C := by
  have hweyl := abs_eigAsc_sub_le_norm
    (isHermitian_matrixOUMix δ (isHermitian_diagReal x) g)
    (isHermitian_matrixOUMix δ (isHermitian_diagReal y) g) a
  have hdiff : matrixOUMix δ (diagReal x) g - matrixOUMix δ (diagReal y) g =
      diagReal (fun c ↦ Real.sqrt (1 - δ) * (x c - y c)) := by
    ext u v; simp only [Matrix.sub_apply, matrixOUMix_apply, diagReal_apply]
    split_ifs <;> push_cast <;> ring
  rw [dysonStep, dysonStep]
  refine hweyl.trans ?_
  rw [hdiff]
  refine norm_diagReal_le (mul_nonneg (Real.sqrt_nonneg _) hC) fun c ↦ ?_
  rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_mul_of_nonneg_left (hxy c) (Real.sqrt_nonneg _)

end NormContraction

/-- `ℓ^∞`-contraction for `dysonChain`: if `|x c - y c| ≤ C`, then
`|dysonChain δ g x k a - dysonChain δ g y k a| ≤ Real.sqrt (1 - δ) ^ k * C`. -/
theorem abs_dysonChain_sub_le {N : ℕ} (δ : ℝ) (g : ℕ → Fin N × Fin N → ℝ) {x y : Fin N → ℝ}
    {C : ℝ} (hC : 0 ≤ C) (hxy : ∀ c, |x c - y c| ≤ C) :
    ∀ k a, |dysonChain δ g x k a - dysonChain δ g y k a| ≤ Real.sqrt (1 - δ) ^ k * C
  | 0, a => by simpa using hxy a
  | k + 1, a => by
    have ih := abs_dysonChain_sub_le δ g hC hxy k
    have hstep := abs_dysonStep_sub_le δ (g k) (mul_nonneg (pow_nonneg (Real.sqrt_nonneg _) k) hC)
      ih a
    calc |dysonChain δ g x (k + 1) a - dysonChain δ g y (k + 1) a|
        ≤ Real.sqrt (1 - δ) * (Real.sqrt (1 - δ) ^ k * C) := hstep
      _ = Real.sqrt (1 - δ) ^ (k + 1) * C := by rw [pow_succ']; ring

/-- Continuity of `eigAsc` on the subtype of Hermitian matrices. -/
theorem continuous_eigAsc_subtype {N : ℕ} :
    Continuous (fun B : {A : Matrix (Fin N) (Fin N) ℂ // A.IsHermitian} ↦ eigAsc B.1 B.2) := by
  rw [continuous_pi_iff]; intro a
  exact (continuous_apply _).comp Matrix.continuous_eigenvalues₀

/-- Measurability of `eigAsc` on the subtype of Hermitian matrices. -/
theorem measurable_eigAsc_subtype {N : ℕ} :
    Measurable (fun B : {A : Matrix (Fin N) (Fin N) ℂ // A.IsHermitian} ↦ eigAsc B.1 B.2) :=
  continuous_eigAsc_subtype.measurable

/-- Measurability of `a ↦ eigAsc (f a) (hH a)` for any measurable Hermitian-valued map `f`. -/
theorem measurable_eigAsc_of_measurable {α : Type*} [MeasurableSpace α] {N : ℕ}
    {f : α → Matrix (Fin N) (Fin N) ℂ} (hf : Measurable f) (hH : ∀ a, (f a).IsHermitian) :
    Measurable (fun a ↦ eigAsc (f a) (hH a)) := by
  intro s hs
  have h1 : MeasurableSet ((fun B : {A : Matrix (Fin N) (Fin N) ℂ // A.IsHermitian} ↦
      eigAsc B.1 B.2) ⁻¹' s) := measurable_eigAsc_subtype hs
  have h2 : Measurable (fun a : α ↦
      (⟨f a, hH a⟩ : {A : Matrix (Fin N) (Fin N) ℂ // A.IsHermitian})) := hf.subtype_mk
  exact h2 h1

/-- Measurability of `g ↦ matrixOUChain δ (extendNoise g) A₀ k`. -/
theorem measurable_matrixOUChain {N : ℕ} (K : ℕ) (δ : ℝ) (A₀ : Matrix (Fin N) (Fin N) ℂ) :
    ∀ k : ℕ, Measurable (fun g : Fin K → Fin N × Fin N → ℝ ↦ matrixOUChain δ (extendNoise g) A₀ k)
  | 0 => measurable_const
  | k + 1 => by
    have ih := measurable_matrixOUChain K δ A₀ k
    rw [Matrix.measurable_iff]; intro i j
    simp only [matrixOUChain_succ, matrixOUMix_apply]
    have h1 : Measurable (fun g : Fin K → Fin N × Fin N → ℝ ↦
        matrixOUChain δ (extendNoise g) A₀ k i j) := (Matrix.measurable_iff.mp ih) i j
    have h2 : Measurable (fun g : Fin K → Fin N × Fin N → ℝ ↦
        gaussianEnsemble 2 N (extendNoise g k) i j) := by
      by_cases hk : k < K
      · simp only [extendNoise, hk, dite_true]
        exact (measurable_gaussianEnsemble_two_apply N i j).comp
          (measurable_pi_apply (⟨k, hk⟩ : Fin K))
      · simp only [extendNoise, hk, dite_false]; exact measurable_const
    exact (measurable_const.mul h1).add (measurable_const.mul h2)

/-- Measurability of `g ↦ dysonChain δ (extendNoise g) x₀ k`. -/
theorem measurable_dysonChain {N : ℕ} (K : ℕ) (δ : ℝ) (x₀ : Fin N → ℝ) :
    ∀ k : ℕ, Measurable (fun g : Fin K → Fin N × Fin N → ℝ ↦ dysonChain δ (extendNoise g) x₀ k)
  | 0 => measurable_const
  | k + 1 => by
    have ih := measurable_dysonChain K δ x₀ k
    have hmat : Measurable (fun g : Fin K → Fin N × Fin N → ℝ ↦
        matrixOUMix δ (diagReal (dysonChain δ (extendNoise g) x₀ k)) (extendNoise g k)) := by
      rw [Matrix.measurable_iff]; intro i j
      simp only [matrixOUMix_apply, diagReal_apply]
      have h1 : Measurable (fun g : Fin K → Fin N × Fin N → ℝ ↦
          if i = j then ((dysonChain δ (extendNoise g) x₀ k i : ℝ) : ℂ) else 0) := by
        split_ifs
        · exact Complex.continuous_ofReal.measurable.comp ((measurable_pi_apply i).comp ih)
        · exact measurable_const
      have h2 : Measurable (fun g : Fin K → Fin N × Fin N → ℝ ↦
          gaussianEnsemble 2 N (extendNoise g k) i j) := by
        by_cases hk : k < K
        · simp only [extendNoise, hk, dite_true]
          exact (measurable_gaussianEnsemble_two_apply N i j).comp
            (measurable_pi_apply (⟨k, hk⟩ : Fin K))
        · simp only [extendNoise, hk, dite_false]; exact measurable_const
      exact (measurable_const.mul h1).add (measurable_const.mul h2)
    exact measurable_eigAsc_of_measurable hmat
      (fun g ↦ isHermitian_matrixOUMix δ (isHermitian_diagReal _) (extendNoise g k))

/-- Measurability of `g ↦ eigAsc (matrixOUChain δ (extendNoise g) A₀ k) _`. -/
theorem measurable_eigAsc_matrixOUChain {N : ℕ} (K : ℕ) (δ : ℝ) {A₀ : Matrix (Fin N) (Fin N) ℂ}
    (hA₀ : A₀.IsHermitian) (k : ℕ) :
    Measurable (fun g : Fin K → Fin N × Fin N → ℝ ↦
      eigAsc (matrixOUChain δ (extendNoise g) A₀ k) (isHermitian_matrixOUChain δ _ hA₀ k)) :=
  measurable_eigAsc_of_measurable (measurable_matrixOUChain K δ A₀ k)
    (fun g ↦ isHermitian_matrixOUChain δ (extendNoise g) hA₀ k)

/-- Non-dependent `Fin.snoc` helper for noise sequences. -/
private def snocNoise {N K : ℕ} (f : Fin K → Fin N × Fin N → ℝ) (x : Fin N × Fin N → ℝ) :
    Fin (K + 1) → Fin N × Fin N → ℝ :=
  Fin.snoc (α := fun _ ↦ Fin N × Fin N → ℝ) f x

/-- Splitting equivalence `(Fin K → α) × α ≃ (Fin (K + 1) → α)` preserving product measure. -/
private theorem measurePreserving_finSucc_prod (N K : ℕ) :
    MeasurePreserving
      (fun p : (Fin K → Fin N × Fin N → ℝ) × (Fin N × Fin N → ℝ) ↦ snocNoise p.1 p.2)
      ((dysonChainMeasure N K).prod (gaussianMatrixMeasure N))
      (dysonChainMeasure N (K + 1)) := by
  have he_mp : MeasurePreserving
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (K + 1) ↦ Fin N × Fin N → ℝ) (Fin.last K))
      (dysonChainMeasure N (K + 1))
      ((gaussianMatrixMeasure N).prod (dysonChainMeasure N K)) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (K + 1) ↦ gaussianMatrixMeasure N) (Fin.last K)
  have hswap : MeasurePreserving
      (MeasurableEquiv.prodComm (α := Fin K → Fin N × Fin N → ℝ) (β := Fin N × Fin N → ℝ))
      ((dysonChainMeasure N K).prod (gaussianMatrixMeasure N))
      ((gaussianMatrixMeasure N).prod (dysonChainMeasure N K)) :=
    Measure.measurePreserving_swap
  have hcomp := (he_mp.symm (MeasurableEquiv.piFinSuccAbove _ (Fin.last K))).comp hswap
  have hfun : ((MeasurableEquiv.piFinSuccAbove
      (fun _ : Fin (K + 1) ↦ Fin N × Fin N → ℝ) (Fin.last K)).symm ∘
      MeasurableEquiv.prodComm) =
      fun p : (Fin K → Fin N × Fin N → ℝ) × (Fin N × Fin N → ℝ) ↦ snocNoise p.1 p.2 := by
    ext ⟨f, x⟩ i j
    change Fin.insertNth (α := fun _ ↦ Fin N × Fin N → ℝ) (Fin.last K) x f i j =
      snocNoise f x i j
    simp only [snocNoise, Fin.insertNth_last, cast_eq]
  rwa [hfun] at hcomp

private lemma extendNoise_snoc_lt {N K : ℕ} (f : Fin K → Fin N × Fin N → ℝ)
    (x : Fin N × Fin N → ℝ) {k : ℕ} (hk : k < K) :
    extendNoise (snocNoise f x) k = extendNoise f k := by
  have hk1 : k < K + 1 := Nat.lt_succ_of_lt hk
  simp only [extendNoise, hk, hk1, dite_true, snocNoise]
  have hidx : (⟨k, hk1⟩ : Fin (K + 1)) = (⟨k, hk⟩ : Fin K).castSucc := rfl
  rw [hidx, Fin.snoc_castSucc]

private lemma extendNoise_snoc_eq {N K : ℕ} (f : Fin K → Fin N × Fin N → ℝ)
    (x : Fin N × Fin N → ℝ) :
    extendNoise (snocNoise f x) K = x := by
  simp only [extendNoise, Nat.lt_succ_self, dite_true, snocNoise]
  have hidx : (⟨K, Nat.lt_succ_self K⟩ : Fin (K + 1)) = Fin.last K := rfl
  rw [hidx, Fin.snoc_last]

private lemma dysonChain_congr_lt {N : ℕ} (δ : ℝ) {g₁ g₂ : ℕ → Fin N × Fin N → ℝ}
    (x₀ : Fin N → ℝ) : ∀ k, (∀ j < k, g₁ j = g₂ j) →
      dysonChain δ g₁ x₀ k = dysonChain δ g₂ x₀ k
  | 0, _ => rfl
  | k + 1, h => by
    simp only [dysonChain_succ]
    rw [h k (Nat.lt_succ_self k), dysonChain_congr_lt δ x₀ k fun j hj ↦ h j (Nat.lt_succ_of_lt hj)]

private lemma matrixOUChain_congr_lt {N : ℕ} (δ : ℝ) {g₁ g₂ : ℕ → Fin N × Fin N → ℝ}
    (A₀ : Matrix (Fin N) (Fin N) ℂ) : ∀ k, (∀ j < k, g₁ j = g₂ j) →
      matrixOUChain δ g₁ A₀ k = matrixOUChain δ g₂ A₀ k
  | 0, _ => rfl
  | k + 1, h => by
    simp only [matrixOUChain_succ]
    rw [h k (Nat.lt_succ_self k),
      matrixOUChain_congr_lt δ A₀ k fun j hj ↦ h j (Nat.lt_succ_of_lt hj)]

/-- **Joint trajectory law equivalence**: for every `δ : ℝ`, horizon `K`, and Hermitian `A₀`,
the entire discrete Dyson chain trajectory `(dysonChain δ g (eigAsc A₀) k)_{k ≤ K}` has the
exact same joint law under `dysonChainMeasure N K` as the eigenvalue trajectory
`(eigAsc (matrixOUChain δ g A₀ k))_{k ≤ K}` of the linear matrix Ornstein--Uhlenbeck chain. -/
theorem map_dysonChain_eq_map_eigAsc_matrixOUChain {N : ℕ} (δ : ℝ)
    {A₀ : Matrix (Fin N) (Fin N) ℂ} (hA₀ : A₀.IsHermitian) :
    ∀ K : ℕ,
      (dysonChainMeasure N K).map
        (fun g (k : Fin (K + 1)) ↦ dysonChain δ (extendNoise g) (eigAsc A₀ hA₀) k.val) =
      (dysonChainMeasure N K).map
        (fun g (k : Fin (K + 1)) ↦
          eigAsc (matrixOUChain δ (extendNoise g) A₀ k.val)
            (isHermitian_matrixOUChain δ _ hA₀ k.val))
  | 0 => by
    congr 1; ext g k a
    obtain rfl : k = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp k.isLt)
    rfl
  | K + 1 => by
    have ih := map_dysonChain_eq_map_eigAsc_matrixOUChain δ hA₀ K
    have hmp := measurePreserving_finSucc_prod N K
    have hm_d : Measurable (fun g : Fin (K + 1) → Fin N × Fin N → ℝ ↦
        fun k : Fin (K + 2) ↦ dysonChain δ (extendNoise g) (eigAsc A₀ hA₀) k.val) :=
      measurable_pi_iff.mpr fun k ↦ measurable_dysonChain (K + 1) δ _ k.val
    have hm_m : Measurable (fun g : Fin (K + 1) → Fin N × Fin N → ℝ ↦
        fun k : Fin (K + 2) ↦ eigAsc (matrixOUChain δ (extendNoise g) A₀ k.val)
          (isHermitian_matrixOUChain δ _ hA₀ k.val)) :=
      measurable_pi_iff.mpr fun k ↦ measurable_eigAsc_matrixOUChain (K + 1) δ hA₀ k.val
    rw [← hmp.map_eq, Measure.map_map hm_d hmp.measurable, Measure.map_map hm_m hmp.measurable]
    refine Measure.ext fun s hs ↦ ?_
    rw [Measure.map_apply (hm_d.comp hmp.measurable) hs,
      Measure.map_apply (hm_m.comp hmp.measurable) hs,
      Measure.prod_apply ((hm_d.comp hmp.measurable) hs),
      Measure.prod_apply ((hm_m.comp hmp.measurable) hs)]
    let snocV : (Fin (K + 1) → Fin N → ℝ) → (Fin N → ℝ) → (Fin (K + 2) → Fin N → ℝ) :=
      fun tr v ↦ Fin.snoc (α := fun _ ↦ Fin N → ℝ) tr v
    have hinner : ∀ g : Fin K → Fin N × Fin N → ℝ,
        gaussianMatrixMeasure N
          (Prod.mk g ⁻¹' ((fun g' (k : Fin (K + 2)) ↦
            eigAsc (matrixOUChain δ (extendNoise g') A₀ k.val)
              (isHermitian_matrixOUChain δ _ hA₀ k.val)) ∘
            (fun p : (Fin K → Fin N × Fin N → ℝ) × (Fin N × Fin N → ℝ) ↦
              snocNoise p.1 p.2) ⁻¹' s)) =
        gaussianMatrixMeasure N
          (Prod.mk g ⁻¹' ((fun p : (Fin K → Fin N × Fin N → ℝ) × (Fin N × Fin N → ℝ) ↦
            snocV (fun k : Fin (K + 1) ↦ eigAsc (matrixOUChain δ (extendNoise p.1) A₀ k.val)
                (isHermitian_matrixOUChain δ _ hA₀ k.val))
              (dysonStep δ p.2 (eigAsc (matrixOUChain δ (extendNoise p.1) A₀ K)
                (isHermitian_matrixOUChain δ _ hA₀ K)))) ⁻¹' s)) := fun g ↦ by
      let AK := matrixOUChain δ (extendNoise g) A₀ K
      have hAK : AK.IsHermitian := isHermitian_matrixOUChain δ _ hA₀ K
      let pref : Fin (K + 1) → Fin N → ℝ := fun k ↦
        eigAsc (matrixOUChain δ (extendNoise g) A₀ k.val)
          (isHermitian_matrixOUChain δ _ hA₀ k.val)
      have hset_lhs : ∀ x : Fin N × Fin N → ℝ,
          (fun k : Fin (K + 2) ↦
            eigAsc (matrixOUChain δ (extendNoise (snocNoise g x)) A₀ k.val)
              (isHermitian_matrixOUChain δ _ hA₀ k.val)) =
          snocV pref (eigAsc (matrixOUMix δ AK x) (isHermitian_matrixOUMix δ hAK x)) := by
        intro x; ext k a
        refine Fin.lastCases ?_ (fun j ↦ ?_) k
        · simp only [snocV, Fin.snoc_last, Fin.val_last, matrixOUChain_succ, extendNoise_snoc_eq]
          have hcongr : matrixOUChain δ (extendNoise (snocNoise g x)) A₀ K = AK :=
            matrixOUChain_congr_lt δ A₀ K fun r hr ↦ extendNoise_snoc_lt g x hr
          have hsub : ∀ {B C : Matrix (Fin N) (Fin N) ℂ} (hB : B.IsHermitian) (hC : C.IsHermitian),
              B = C → eigAsc B hB a = eigAsc C hC a := by rintro B _ hB hC rfl; rfl
          exact hsub _ _ (congrArg (fun M ↦ matrixOUMix δ M x) hcongr)
        · simp only [snocV, Fin.snoc_castSucc, Fin.val_castSucc, pref]
          have hcongr : matrixOUChain δ (extendNoise (snocNoise g x)) A₀ j.val =
              matrixOUChain δ (extendNoise g) A₀ j.val :=
            matrixOUChain_congr_lt δ A₀ j.val fun r hr ↦
              extendNoise_snoc_lt g x (lt_of_lt_of_le hr (Nat.le_of_lt_succ j.isLt))
          have hsub : ∀ {B C : Matrix (Fin N) (Fin N) ℂ} (hB : B.IsHermitian) (hC : C.IsHermitian),
              B = C → eigAsc B hB a = eigAsc C hC a := by rintro B _ hB hC rfl; rfl
          exact hsub _ _ hcongr
      let t_set : Set (Fin N → ℝ) := (fun v : Fin N → ℝ ↦ snocV pref v) ⁻¹' s
      have ht_meas : MeasurableSet t_set := by
        refine (measurable_pi_iff.mpr fun k ↦ ?_) hs
        refine Fin.lastCases ?_ (fun j ↦ ?_) k
        · simp only [snocV, Fin.snoc_last]; exact measurable_id
        · simp only [snocV, Fin.snoc_castSucc]; exact measurable_const
      have hmeas1 : Measurable (fun x : Fin N × Fin N → ℝ ↦
          eigAsc (matrixOUMix δ AK x) (isHermitian_matrixOUMix δ hAK x)) := by
        refine measurable_eigAsc_of_measurable ?_ (fun x ↦ isHermitian_matrixOUMix δ hAK x)
        rw [Matrix.measurable_iff]; intro i j
        simp only [matrixOUMix_apply]
        exact measurable_const.add
          (measurable_const.mul (measurable_gaussianEnsemble_two_apply N i j))
      have hmeas2 : Measurable (fun x : Fin N × Fin N → ℝ ↦
          dysonStep δ x (eigAsc AK hAK)) := by
        dsimp only [dysonStep]
        refine measurable_eigAsc_of_measurable ?_
          (fun x ↦ isHermitian_matrixOUMix δ (isHermitian_diagReal _) x)
        rw [Matrix.measurable_iff]; intro i j
        simp only [matrixOUMix_apply]
        exact measurable_const.add
          (measurable_const.mul (measurable_gaussianEnsemble_two_apply N i j))
      have hmap := map_eigAsc_matrixOUMix_eq_diag δ hAK
      have hmeq := congrArg (fun ν ↦ ν t_set) hmap
      rw [Measure.map_apply hmeas1 ht_meas] at hmeq
      change (gaussianMatrixMeasure N)
          ((fun x ↦ eigAsc (matrixOUMix δ AK x) (isHermitian_matrixOUMix δ hAK x)) ⁻¹' t_set) =
        ((gaussianMatrixMeasure N).map (fun x ↦ dysonStep δ x (eigAsc AK hAK))) t_set at hmeq
      rw [Measure.map_apply hmeas2 ht_meas] at hmeq
      have hpre1 : Prod.mk g ⁻¹' ((fun g' (k : Fin (K + 2)) ↦
            eigAsc (matrixOUChain δ (extendNoise g') A₀ k.val)
              (isHermitian_matrixOUChain δ _ hA₀ k.val)) ∘
            (fun p : (Fin K → Fin N × Fin N → ℝ) × (Fin N × Fin N → ℝ) ↦ snocNoise p.1 p.2) ⁻¹' s) =
          (fun x ↦ eigAsc (matrixOUMix δ AK x) (isHermitian_matrixOUMix δ hAK x)) ⁻¹' t_set := by
        ext x; simp only [Set.mem_preimage, Function.comp_apply, t_set, hset_lhs x]
      have hpre2 : Prod.mk g ⁻¹' ((fun p : (Fin K → Fin N × Fin N → ℝ) × (Fin N × Fin N → ℝ) ↦
            snocV (fun k : Fin (K + 1) ↦ eigAsc (matrixOUChain δ (extendNoise p.1) A₀ k.val)
                (isHermitian_matrixOUChain δ _ hA₀ k.val))
              (dysonStep δ p.2 (eigAsc (matrixOUChain δ (extendNoise p.1) A₀ K)
                (isHermitian_matrixOUChain δ _ hA₀ K)))) ⁻¹' s) =
          (fun x ↦ dysonStep δ x (eigAsc AK hAK)) ⁻¹' t_set := by
        ext x; rfl
      rw [hpre1, hpre2]; exact hmeq
    have hinner_lhs : ∀ g : Fin K → Fin N × Fin N → ℝ,
        gaussianMatrixMeasure N
          (Prod.mk g ⁻¹' ((fun g' (k : Fin (K + 2)) ↦
            dysonChain δ (extendNoise g') (eigAsc A₀ hA₀) k.val) ∘
            (fun p : (Fin K → Fin N × Fin N → ℝ) × (Fin N × Fin N → ℝ) ↦
              snocNoise p.1 p.2) ⁻¹' s)) =
        gaussianMatrixMeasure N
          (Prod.mk g ⁻¹' ((fun p : (Fin K → Fin N × Fin N → ℝ) × (Fin N × Fin N → ℝ) ↦
            snocV (fun k : Fin (K + 1) ↦ dysonChain δ (extendNoise p.1) (eigAsc A₀ hA₀) k.val)
              (dysonStep δ p.2 (dysonChain δ (extendNoise p.1) (eigAsc A₀ hA₀) K))) ⁻¹' s)) := by
      intro g; congr 1; ext x; simp only [Set.mem_preimage, Function.comp_apply]
      have heq_snoc : (fun k : Fin (K + 2) ↦
            dysonChain δ (extendNoise (snocNoise g x)) (eigAsc A₀ hA₀) k.val) =
          snocV (fun k : Fin (K + 1) ↦ dysonChain δ (extendNoise g) (eigAsc A₀ hA₀) k.val)
            (dysonStep δ x (dysonChain δ (extendNoise g) (eigAsc A₀ hA₀) K)) := by
        ext k a
        refine Fin.lastCases ?_ (fun j ↦ ?_) k
        · simp only [snocV, Fin.snoc_last, Fin.val_last, dysonChain_succ, extendNoise_snoc_eq]
          rw [dysonChain_congr_lt δ (eigAsc A₀ hA₀) K fun r hr ↦ extendNoise_snoc_lt g x hr]
        · simp only [snocV, Fin.snoc_castSucc, Fin.val_castSucc]
          rw [dysonChain_congr_lt δ (eigAsc A₀ hA₀) j.val fun r hr ↦
            extendNoise_snoc_lt g x (lt_of_lt_of_le hr (Nat.le_of_lt_succ j.isLt))]
      rw [heq_snoc]
    let Φ : (Fin (K + 1) → Fin N → ℝ) → ℝ≥0∞ := fun tr ↦
      gaussianMatrixMeasure N {x | snocV tr (dysonStep δ x (tr (Fin.last K))) ∈ s}
    have hstep_meas : Measurable (fun p : (Fin (K + 1) → Fin N → ℝ) × (Fin N × Fin N → ℝ) ↦
        snocV p.1 (dysonStep δ p.2 (p.1 (Fin.last K)))) := by
      refine measurable_pi_iff.mpr fun k ↦ ?_
      refine Fin.lastCases ?_ (fun j ↦ ?_) k
      · simp only [snocV, Fin.snoc_last, dysonStep]
        refine measurable_eigAsc_of_measurable ?_
          (fun p : (Fin (K + 1) → Fin N → ℝ) × (Fin N × Fin N → ℝ) ↦
            isHermitian_matrixOUMix δ (isHermitian_diagReal _) p.2)
        rw [Matrix.measurable_iff]; intro i j
        simp only [matrixOUMix_apply, diagReal_apply]
        have h1 : Measurable (fun p : (Fin (K + 1) → Fin N → ℝ) × (Fin N × Fin N → ℝ) ↦
            if i = j then ((p.1 (Fin.last K) i : ℝ) : ℂ) else 0) := by
          split_ifs
          · exact Complex.continuous_ofReal.measurable.comp
              ((measurable_pi_apply i).comp
                ((measurable_pi_apply (Fin.last K)).comp measurable_fst))
          · exact measurable_const
        have h2 : Measurable (fun p : (Fin (K + 1) → Fin N → ℝ) × (Fin N × Fin N → ℝ) ↦
            gaussianEnsemble 2 N p.2 i j) :=
          (measurable_gaussianEnsemble_two_apply N i j).comp measurable_snd
        exact (measurable_const.mul h1).add (measurable_const.mul h2)
      · simp only [snocV, Fin.snoc_castSucc]
        exact (measurable_pi_apply j).comp measurable_fst
    have hΦ_meas : Measurable Φ :=
      measurable_measure_prodMk_left (hstep_meas hs)
    have hm_dK : Measurable (fun g : Fin K → Fin N × Fin N → ℝ ↦
        fun k : Fin (K + 1) ↦ dysonChain δ (extendNoise g) (eigAsc A₀ hA₀) k.val) :=
      measurable_pi_iff.mpr fun k ↦ measurable_dysonChain K δ _ k.val
    have hm_mK : Measurable (fun g : Fin K → Fin N × Fin N → ℝ ↦
        fun k : Fin (K + 1) ↦ eigAsc (matrixOUChain δ (extendNoise g) A₀ k.val)
          (isHermitian_matrixOUChain δ _ hA₀ k.val)) :=
      measurable_pi_iff.mpr fun k ↦ measurable_eigAsc_matrixOUChain K δ hA₀ k.val
    calc ∫⁻ g, gaussianMatrixMeasure N (Prod.mk g ⁻¹' ((fun g' (k : Fin (K + 2)) ↦
            dysonChain δ (extendNoise g') (eigAsc A₀ hA₀) k.val) ∘
            (fun p : (Fin K → Fin N × Fin N → ℝ) × (Fin N × Fin N → ℝ) ↦ snocNoise p.1 p.2) ⁻¹' s))
            ∂dysonChainMeasure N K
        = ∫⁻ g, Φ (fun k : Fin (K + 1) ↦ dysonChain δ (extendNoise g) (eigAsc A₀ hA₀) k.val)
            ∂dysonChainMeasure N K := by
          refine lintegral_congr fun g ↦ ?_; rw [hinner_lhs g]; rfl
      _ = ∫⁻ tr, Φ tr ∂((dysonChainMeasure N K).map
            (fun g (k : Fin (K + 1)) ↦ dysonChain δ (extendNoise g) (eigAsc A₀ hA₀) k.val)) :=
          (lintegral_map hΦ_meas hm_dK).symm
      _ = ∫⁻ tr, Φ tr ∂((dysonChainMeasure N K).map
            (fun g (k : Fin (K + 1)) ↦ eigAsc (matrixOUChain δ (extendNoise g) A₀ k.val)
              (isHermitian_matrixOUChain δ _ hA₀ k.val))) := by rw [ih]
      _ = ∫⁻ g, Φ (fun k : Fin (K + 1) ↦ eigAsc (matrixOUChain δ (extendNoise g) A₀ k.val)
            (isHermitian_matrixOUChain δ _ hA₀ k.val)) ∂dysonChainMeasure N K :=
          lintegral_map hΦ_meas hm_mK
      _ = ∫⁻ g, gaussianMatrixMeasure N (Prod.mk g ⁻¹' ((fun g' (k : Fin (K + 2)) ↦
            eigAsc (matrixOUChain δ (extendNoise g') A₀ k.val)
              (isHermitian_matrixOUChain δ _ hA₀ k.val)) ∘
            (fun p : (Fin K → Fin N × Fin N → ℝ) × (Fin N × Fin N → ℝ) ↦ snocNoise p.1 p.2) ⁻¹' s))
            ∂dysonChainMeasure N K := by
          refine lintegral_congr fun g ↦ ?_; rw [hinner g]; rfl

/-- Marginal law of `matrixOUChain δ g A₀ k` equals `matrixOUMix (1 - (1 - δ) ^ k) A₀`. -/
theorem map_matrixOUChain_eq_matrixOUMix {N : ℕ} {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (A₀ : Matrix (Fin N) (Fin N) ℂ) :
    ∀ {K k : ℕ}, k ≤ K →
      (dysonChainMeasure N K).map
        (fun g ↦ matrixOUChain δ (extendNoise g) A₀ k) =
      (gaussianMatrixMeasure N).map
        (fun g ↦ matrixOUMix (1 - (1 - δ) ^ k) A₀ g) := by
  intro K
  induction K with
  | zero =>
    intro k hk
    obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk
    simp only [matrixOUChain_zero, pow_zero, sub_self, matrixOUMix_zero]
    rw [Measure.map_const, Measure.map_const, measure_univ, measure_univ]
  | succ K ih =>
    intro k hk
    have hmp := measurePreserving_finSucc_prod N K
    have hmeas_k : Measurable (fun g : Fin (K + 1) → Fin N × Fin N → ℝ ↦
        matrixOUChain δ (extendNoise g) A₀ k) := measurable_matrixOUChain (K + 1) δ A₀ k
    rw [← hmp.map_eq, Measure.map_map hmeas_k hmp.measurable]
    by_cases hkK : k ≤ K
    · have hcongr : (fun p : (Fin K → Fin N × Fin N → ℝ) × (Fin N × Fin N → ℝ) ↦
            matrixOUChain δ (extendNoise (snocNoise p.1 p.2)) A₀ k) =
          (fun g : Fin K → Fin N × Fin N → ℝ ↦ matrixOUChain δ (extendNoise g) A₀ k) ∘
            Prod.fst := by
        ext ⟨f, x⟩ i j
        exact congrFun (congrFun (matrixOUChain_congr_lt δ A₀ k fun r hr ↦
          extendNoise_snoc_lt f x (lt_of_lt_of_le hr hkK)) i) j
      rw [show (fun g ↦ matrixOUChain δ (extendNoise g) A₀ k) ∘
            (fun p : (Fin K → Fin N × Fin N → ℝ) × (Fin N × Fin N → ℝ) ↦ snocNoise p.1 p.2) =
          (fun g : Fin K → Fin N × Fin N → ℝ ↦ matrixOUChain δ (extendNoise g) A₀ k) ∘
            Prod.fst from hcongr,
        ← Measure.map_map (measurable_matrixOUChain K δ A₀ k) measurable_fst,
        Measure.map_fst_prod, measure_univ, one_smul]
      exact ih hkK
    · obtain rfl : k = K + 1 := by omega
      have hcongr : (fun p : (Fin K → Fin N × Fin N → ℝ) × (Fin N × Fin N → ℝ) ↦
            matrixOUChain δ (extendNoise (snocNoise p.1 p.2)) A₀ (K + 1)) =
          (fun p : Matrix (Fin N) (Fin N) ℂ × (Fin N × Fin N → ℝ) ↦ matrixOUMix δ p.1 p.2) ∘
            Prod.map (fun g : Fin K → Fin N × Fin N → ℝ ↦ matrixOUChain δ (extendNoise g) A₀ K)
              id := by
        ext ⟨f, x⟩ i j
        simp only [Function.comp_apply, Prod.map_apply, id_eq, matrixOUChain_succ,
          extendNoise_snoc_eq]
        rw [matrixOUChain_congr_lt δ A₀ K fun r hr ↦ extendNoise_snoc_lt f x hr]
      have hm_ou : Measurable (fun p : Matrix (Fin N) (Fin N) ℂ × (Fin N × Fin N → ℝ) ↦
          matrixOUMix δ p.1 p.2) := by
        rw [Matrix.measurable_iff]; intro i j
        simp only [matrixOUMix_apply]
        exact (measurable_const.mul ((Matrix.measurable_iff.mp measurable_fst) i j)).add
          (measurable_const.mul ((measurable_gaussianEnsemble_two_apply N i j).comp measurable_snd))
      have hm_step : Measurable (fun g : Fin N × Fin N → ℝ ↦
          matrixOUMix (1 - (1 - δ) ^ K) A₀ g) := by
        rw [Matrix.measurable_iff]; intro i j
        simp only [matrixOUMix_apply]
        exact measurable_const.add
          (measurable_const.mul (measurable_gaussianEnsemble_two_apply N i j))
      rw [show (fun g ↦ matrixOUChain δ (extendNoise g) A₀ (K + 1)) ∘
            (fun p : (Fin K → Fin N × Fin N → ℝ) × (Fin N × Fin N → ℝ) ↦ snocNoise p.1 p.2) =
          (fun p : Matrix (Fin N) (Fin N) ℂ × (Fin N × Fin N → ℝ) ↦ matrixOUMix δ p.1 p.2) ∘
            Prod.map (fun g : Fin K → Fin N × Fin N → ℝ ↦ matrixOUChain δ (extendNoise g) A₀ K)
              id from hcongr,
        ← Measure.map_map hm_ou ((measurable_matrixOUChain K δ A₀ K).prodMap measurable_id),
        ← Measure.map_prod_map _ _ (measurable_matrixOUChain K δ A₀ K) measurable_id,
        Measure.map_id, ih le_rfl,
        ← Measure.map_id (μ := gaussianMatrixMeasure N),
        Measure.map_prod_map _ _ hm_step measurable_id,
        Measure.map_map hm_ou (hm_step.prodMap measurable_id)]
      have h1d0 : 0 ≤ 1 - (1 - δ) ^ K := by
        have hle : (1 - δ) ^ K ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
        linarith
      have h1d1 : 1 - (1 - δ) ^ K ≤ 1 := by
        have hnn : 0 ≤ (1 - δ) ^ K := pow_nonneg (by linarith) K
        linarith
      have hcomp := map_matrixOUMix_comp (A := A₀) h1d0 h1d1 hδ0 hδ1
      have hexp : 1 - (1 - (1 - (1 - δ) ^ K)) * (1 - δ) = 1 - (1 - δ) ^ (K + 1) := by
        rw [pow_succ]; ring
      rw [hexp] at hcomp
      simpa only [Measure.map_id, Function.comp_def, Prod.map_fst, Prod.map_snd, id_eq] using hcomp

/-- Marginal law of `dysonChain δ g (eigAsc A₀) k` equals
`eigAsc (matrixOUMix (1 - (1 - δ) ^ k) A₀)`. -/
theorem map_dysonChain_marginal_eq_matrixOUMix {N : ℕ} {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    {A₀ : Matrix (Fin N) (Fin N) ℂ} (hA₀ : A₀.IsHermitian) {K k : ℕ} (hk : k ≤ K) :
    (dysonChainMeasure N K).map (fun g ↦ dysonChain δ (extendNoise g) (eigAsc A₀ hA₀) k) =
    (gaussianMatrixMeasure N).map
      (fun g ↦ eigAsc (matrixOUMix (1 - (1 - δ) ^ k) A₀ g)
        (isHermitian_matrixOUMix _ hA₀ g)) := by
  have htraj := map_dysonChain_eq_map_eigAsc_matrixOUChain δ hA₀ K
  have hproj := congrArg (Measure.map (fun tr : Fin (K + 1) → Fin N → ℝ ↦
      tr ⟨k, Nat.lt_succ_of_le hk⟩)) htraj
  have hm_dK : Measurable (fun g : Fin K → Fin N × Fin N → ℝ ↦
      fun j : Fin (K + 1) ↦ dysonChain δ (extendNoise g) (eigAsc A₀ hA₀) j.val) :=
    measurable_pi_iff.mpr fun j ↦ measurable_dysonChain K δ _ j.val
  have hm_mK : Measurable (fun g : Fin K → Fin N × Fin N → ℝ ↦
      fun j : Fin (K + 1) ↦ eigAsc (matrixOUChain δ (extendNoise g) A₀ j.val)
        (isHermitian_matrixOUChain δ _ hA₀ j.val)) :=
    measurable_pi_iff.mpr fun j ↦ measurable_eigAsc_matrixOUChain K δ hA₀ j.val
  rw [Measure.map_map (measurable_pi_apply _) hm_dK,
    Measure.map_map (measurable_pi_apply _) hm_mK] at hproj
  change (dysonChainMeasure N K).map (fun g ↦ dysonChain δ (extendNoise g) (eigAsc A₀ hA₀) k) =
    (dysonChainMeasure N K).map (fun g ↦ eigAsc (matrixOUChain δ (extendNoise g) A₀ k)
      (isHermitian_matrixOUChain δ _ hA₀ k)) at hproj
  rw [hproj]
  let f_eig : Matrix (Fin N) (Fin N) ℂ → Fin N → ℝ := fun M ↦
    if h : M.IsHermitian then eigAsc M h else 0
  have hf_meas : Measurable f_eig := by
    let Hset : Set (Matrix (Fin N) (Fin N) ℂ) := {M | M.IsHermitian}
    have hHclosed : IsClosed Hset :=
      isClosed_eq (Continuous.matrix_conjTranspose continuous_id) continuous_id
    have hsym_herm : ∀ M : Matrix (Fin N) (Fin N) ℂ,
        (((2⁻¹ : ℝ) : ℂ) • (M + Mᴴ)).IsHermitian := fun M ↦ by
      have h1 : (M + Mᴴ).IsHermitian := by
        change (M + Mᴴ)ᴴ = M + Mᴴ
        rw [Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose, add_comm]
      exact h1.smul (Complex.conj_ofReal (2⁻¹ : ℝ))
    have hf_eq : ∀ M, f_eig M =
        if M ∈ Hset then eigAsc (((2⁻¹ : ℝ) : ℂ) • (M + Mᴴ)) (hsym_herm M) else 0 := fun M ↦ by
      dsimp only [f_eig, Hset]
      by_cases h : M.IsHermitian
      · simp only [Set.mem_ofPred_eq, h, dite_true, ite_true]
        have hM : ((2⁻¹ : ℝ) : ℂ) • (M + Mᴴ) = M := by
          rw [h.eq]; ext i j
          simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, Complex.ofReal_inv,
            Complex.ofReal_ofNat]
          ring
        have hsub : ∀ {B C : Matrix (Fin N) (Fin N) ℂ} (hB : B.IsHermitian) (hC : C.IsHermitian),
            B = C → eigAsc B hB = eigAsc C hC := by rintro B _ hB hC rfl; rfl
        exact hsub _ _ hM.symm
      · simp only [Set.mem_ofPred_eq, h, dite_false, ite_false]
    have hsym_mat : Measurable (fun M : Matrix (Fin N) (Fin N) ℂ ↦
        ((2⁻¹ : ℝ) : ℂ) • (M + Mᴴ)) := by
      rw [Matrix.measurable_iff]; intro i j
      simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.conjTranspose_apply, smul_eq_mul]
      have h1 : Measurable (fun M : Matrix (Fin N) (Fin N) ℂ ↦ M i j) :=
        (Matrix.measurable_iff.mp measurable_id) i j
      have h2 : Measurable (fun M : Matrix (Fin N) (Fin N) ℂ ↦ star (M j i)) :=
        continuous_star.measurable.comp ((Matrix.measurable_iff.mp measurable_id) j i)
      exact measurable_const.mul (h1.add h2)
    rw [show f_eig = fun M ↦ if M ∈ Hset then eigAsc (((2⁻¹ : ℝ) : ℂ) • (M + Mᴴ)) (hsym_herm M)
        else 0 from funext hf_eq]
    exact Measurable.ite hHclosed.measurableSet
      (measurable_eigAsc_of_measurable hsym_mat hsym_herm) measurable_const
  have hlaw := congrArg (Measure.map f_eig) (map_matrixOUChain_eq_matrixOUMix hδ0 hδ1 A₀ hk)
  have hm_ou : Measurable (fun g : Fin N × Fin N → ℝ ↦
      matrixOUMix (1 - (1 - δ) ^ k) A₀ g) := by
    rw [Matrix.measurable_iff]; intro i j
    simp only [matrixOUMix_apply]
    exact measurable_const.add
      (measurable_const.mul (measurable_gaussianEnsemble_two_apply N i j))
  rw [Measure.map_map hf_meas (measurable_matrixOUChain K δ A₀ k),
    Measure.map_map hf_meas hm_ou] at hlaw
  have hlhs : f_eig ∘ (fun g : Fin K → Fin N × Fin N → ℝ ↦ matrixOUChain δ (extendNoise g) A₀ k) =
      fun g : Fin K → Fin N × Fin N → ℝ ↦ eigAsc (matrixOUChain δ (extendNoise g) A₀ k)
        (isHermitian_matrixOUChain δ (extendNoise g) hA₀ k) := by
    ext g a
    simp only [Function.comp_apply, f_eig, isHermitian_matrixOUChain δ (extendNoise g) hA₀ k,
      dite_true]
  have hrhs : f_eig ∘ (fun g : Fin N × Fin N → ℝ ↦ matrixOUMix (1 - (1 - δ) ^ k) A₀ g) =
      fun g : Fin N × Fin N → ℝ ↦ eigAsc (matrixOUMix (1 - (1 - δ) ^ k) A₀ g)
        (isHermitian_matrixOUMix _ hA₀ g) := by
    ext g a; simp only [Function.comp_apply, f_eig, isHermitian_matrixOUMix _ hA₀ g, dite_true]
  rwa [hlhs, hrhs] at hlaw

/-- Stationary GUE marginal law: when initialized at `gaussianEnsemble 2 N g₀`, the
matrix OU chain at every step `k ≤ K` has exact marginal law `gaussianEnsemble 2 N`. -/
theorem map_matrixOUChain_gue_marginal {N : ℕ} {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    {K k : ℕ} (hk : k ≤ K) :
    ((gaussianMatrixMeasure N).prod (dysonChainMeasure N K)).map
      (fun p ↦ matrixOUChain δ (extendNoise p.2) (gaussianEnsemble 2 N p.1) k) =
    (gaussianMatrixMeasure N).map (gaussianEnsemble 2 N) := by
  have hm_all : Measurable (fun p : (Fin N × Fin N → ℝ) × (Fin K → Fin N × Fin N → ℝ) ↦
      matrixOUChain δ (extendNoise p.2) (gaussianEnsemble 2 N p.1) k) := by
    clear hk
    induction k with
    | zero => exact (measurable_gaussianEnsemble_two N).comp measurable_fst
    | succ r ih =>
      rw [Matrix.measurable_iff]; intro i j
      simp only [matrixOUChain_succ, matrixOUMix_apply]
      have h1 := (Matrix.measurable_iff.mp ih) i j
      have h2 : Measurable (fun p : (Fin N × Fin N → ℝ) × (Fin K → Fin N × Fin N → ℝ) ↦
          gaussianEnsemble 2 N (extendNoise p.2 r) i j) := by
        by_cases hr : r < K
        · simp only [extendNoise, hr, dite_true]
          exact (measurable_gaussianEnsemble_two_apply N i j).comp
            ((measurable_pi_apply (⟨r, hr⟩ : Fin K)).comp measurable_snd)
        · simp only [extendNoise, hr, dite_false]; exact measurable_const
      exact (measurable_const.mul h1).add (measurable_const.mul h2)
  have hm_mix : Measurable (fun p : (Fin N × Fin N → ℝ) × (Fin N × Fin N → ℝ) ↦
      matrixOUMix (1 - (1 - δ) ^ k) (gaussianEnsemble 2 N p.1) p.2) := by
    rw [Matrix.measurable_iff]; intro i j
    simp only [matrixOUMix_apply]
    exact (measurable_const.mul
        ((measurable_gaussianEnsemble_two_apply N i j).comp measurable_fst)).add
      (measurable_const.mul
        ((measurable_gaussianEnsemble_two_apply N i j).comp measurable_snd))
  have h1d0 : 0 ≤ 1 - (1 - δ) ^ k := by
    have : (1 - δ) ^ k ≤ 1 := pow_le_one₀ (by linarith) (by linarith); linarith
  have h1d1 : 1 - (1 - δ) ^ k ≤ 1 := by
    have : 0 ≤ (1 - δ) ^ k := pow_nonneg (by linarith) k; linarith
  rw [← map_matrixOUMix_gaussianEnsemble_two (N := N) h1d0 h1d1]
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.map_apply hm_all hs, Measure.map_apply hm_mix hs,
    Measure.prod_apply (hm_all hs), Measure.prod_apply (hm_mix hs)]
  refine lintegral_congr fun g₀ ↦ ?_
  have heq := congrArg (fun ν ↦ ν s)
    (map_matrixOUChain_eq_matrixOUMix hδ0 hδ1 (gaussianEnsemble 2 N g₀) hk)
  have hm_ou : Measurable (fun g : Fin N × Fin N → ℝ ↦
      matrixOUMix (1 - (1 - δ) ^ k) (gaussianEnsemble 2 N g₀) g) := by
    rw [Matrix.measurable_iff]; intro i j
    simp only [matrixOUMix_apply]
    exact measurable_const.add (measurable_const.mul (measurable_gaussianEnsemble_two_apply N i j))
  rw [Measure.map_apply (measurable_matrixOUChain K δ _ k) hs, Measure.map_apply hm_ou hs] at heq
  exact heq

end CoupledChain

/-! ### Section 2: Clamped intermediate vector `beyClmpV` -/

section ClampVec

/-- Pointwise clamping of `d₀` into the `c`-neighborhood of `d₁`:
`beyClmpV d₀ d₁ c a = max (d₁ a - c) (min (d₁ a + c) (d₀ a))`. -/
def beyClmpV {N : ℕ} (d₀ d₁ : Fin N → ℝ) (c : ℝ) (a : Fin N) : ℝ :=
  max (d₁ a - c) (min (d₁ a + c) (d₀ a))

@[simp] theorem clampVec_zero {N : ℕ} (d₀ d₁ : Fin N → ℝ) (a : Fin N) :
    beyClmpV d₀ d₁ 0 a = d₁ a := by
  simp only [beyClmpV, sub_zero, add_zero, max_eq_left (min_le_left _ _)]

/-- `beyClmpV` preserves monotonicity when both `d₀` and `d₁` are monotone. -/
theorem monotone_clampVec {N : ℕ} {d₀ d₁ : Fin N → ℝ} (h0 : Monotone d₀) (h1 : Monotone d₁)
    (c : ℝ) : Monotone (beyClmpV d₀ d₁ c) := fun _ _ hab ↦
  max_le_max (by linarith [h1 hab]) (min_le_min (by linarith [h1 hab]) (h0 hab))

/-- `beyClmpV` preserves uniform lower gap bounds exactly with zero loss. -/
theorem clampVec_gap_ge {N : ℕ} {d₀ d₁ : Fin N → ℝ} {c δ₀ : ℝ} {a b : Fin N}
    (h0 : δ₀ ≤ d₀ b - d₀ a) (h1 : δ₀ ≤ d₁ b - d₁ a) :
    δ₀ ≤ beyClmpV d₀ d₁ c b - beyClmpV d₀ d₁ c a := by
  dsimp only [beyClmpV]
  have hmin : min (d₁ a + c) (d₀ a) + δ₀ ≤ min (d₁ b + c) (d₀ b) := by
    rw [min_add]; exact min_le_min (by linarith) (by linarith)
  have hmax : max (d₁ a - c) (min (d₁ a + c) (d₀ a)) + δ₀ ≤
      max (d₁ b - c) (min (d₁ b + c) (d₀ b)) := by
    rw [max_add]; exact max_le_max (by linarith) hmin
  linarith

/-- Every entry of `beyClmpV d₀ d₁ c` lies within `c` of `d₁`. -/
theorem abs_clampVec_sub_le {N : ℕ} (d₀ d₁ : Fin N → ℝ) {c : ℝ} (hc : 0 ≤ c) (a : Fin N) :
    |beyClmpV d₀ d₁ c a - d₁ a| ≤ c := by
  dsimp only [beyClmpV]
  rw [abs_le]; constructor
  · linarith [le_max_left (d₁ a - c) (min (d₁ a + c) (d₀ a))]
  · have hmax : max (d₁ a - c) (min (d₁ a + c) (d₀ a)) ≤ d₁ a + c :=
      max_le (by linarith) (min_le_left _ _)
    linarith

/-- `beyClmpV d₀ d₁ c a` agrees with `d₀ a` whenever `|d₀ a - d₁ a| ≤ c`. -/
theorem clampVec_eq_left {N : ℕ} {d₀ d₁ : Fin N → ℝ} {c : ℝ} {a : Fin N}
    (h : |d₀ a - d₁ a| ≤ c) : beyClmpV d₀ d₁ c a = d₀ a := by
  rcases abs_le.mp h with ⟨hlo, hhi⟩
  dsimp only [beyClmpV]
  rw [min_eq_right (by linarith), max_eq_right (by linarith)]

/-- `beyClmpV d₀ d₁ c a` always lies between `d₀ a` and `d₁ a`, hence
`|beyClmpV d₀ d₁ c a| ≤ max |d₀ a| |d₁ a|`. -/
theorem abs_clampVec_le_max {N : ℕ} (d₀ d₁ : Fin N → ℝ) {c : ℝ} (hc : 0 ≤ c) (a : Fin N) :
    |beyClmpV d₀ d₁ c a| ≤ max |d₀ a| |d₁ a| := by
  dsimp only [beyClmpV]
  by_cases hhi : d₁ a + c ≤ d₀ a
  · rw [min_eq_left hhi, max_eq_right (by linarith)]
    exact abs_le.mpr ⟨by linarith [(abs_le.mp (le_max_right |d₀ a| |d₁ a|)).1],
      by linarith [(abs_le.mp (le_max_left |d₀ a| |d₁ a|)).2]⟩
  · push Not at hhi
    rw [min_eq_right hhi.le]
    by_cases hlo : d₀ a ≤ d₁ a - c
    · rw [max_eq_left hlo]
      exact abs_le.mpr ⟨by linarith [(abs_le.mp (le_max_left |d₀ a| |d₁ a|)).1],
        by linarith [(abs_le.mp (le_max_right |d₀ a| |d₁ a|)).2]⟩
    · push Not at hlo
      rw [max_eq_right hlo.le]; exact le_max_left _ _

/-- Pointwise distance from `d₀` to `beyClmpV d₀ d₁ c` is bounded by `|d₀ a - d₁ a|`. -/
theorem abs_sub_clampVec_le {N : ℕ} (d₀ d₁ : Fin N → ℝ) {c : ℝ} (hc : 0 ≤ c) (a : Fin N) :
    |d₀ a - beyClmpV d₀ d₁ c a| ≤ |d₀ a - d₁ a| := by
  dsimp only [beyClmpV]
  by_cases hhi : d₁ a + c ≤ d₀ a
  · rw [min_eq_left hhi, max_eq_right (by linarith), abs_of_nonneg (by linarith),
      abs_of_nonneg (by linarith)]
    linarith
  · push Not at hhi
    rw [min_eq_right hhi.le]
    by_cases hlo : d₀ a ≤ d₁ a - c
    · rw [max_eq_left hlo, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      linarith
    · push Not at hlo
      rw [max_eq_right hlo.le, sub_self, abs_zero]; exact abs_nonneg _

end ClampVec

end ProbabilityTheory

end
