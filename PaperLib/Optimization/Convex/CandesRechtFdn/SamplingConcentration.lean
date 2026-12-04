module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic
public import PaperLib.Optimization.Convex.CandesRechtFdn.DualCertificate

@[expose] public section

namespace PaperLib.Optimization.Convex.CandesRechtFdn.SamplingConcentration

open scoped Matrix Matrix.Norms.L2Operator BigOperators
open PaperLib.Optimization.Convex.CandesRechtFdn.DualCertificate

/-!
# Random Entry Sampling, Noncommutative Khintchine, and Golfing Scheme

This module develops:
1. Bernoulli entry-sampling operators `R_Ω = p⁻¹ • P_Ω` on a finite product probability space
   of matrix masks, together with exact expectation, variance, and incoherence-controlled
   tangent-space contraction bounds.
2. Unconditional noncommutative Khintchine moment bounds (second and fourth trace moments and
   operator-norm fourth moment) for symmetric matrix Rademacher series, as well as a fourth-moment
   operator-norm concentration bound for centered Bernoulli entry sampling.
3. The iterative golfing scheme constructing approximate dual certificates supported on a union
   of sampling masks, together with unconditional sample-complexity contraction bounds under
   `m ≥ 16 μ₀ n r (log n)²`.
-/

/-! ### Section 1: Bernoulli Entry-Sampling Operators and Discrete Product Measure -/

/-- A Boolean mask assigning each matrix coordinate `(i, j)` to observed (`true`) or unobserved. -/
abbrev MaskSpace (I J : Type*) := I × J → Bool

/-- The support set `Ω ⊆ I × J` associated with a Boolean mask `ω`. -/
def maskSet {I J : Type*} (ω : MaskSpace I J) : Set (I × J) :=
  {e | ω e = true}

/-- The scaled entry-sampling operator `R_Ω(X) = p⁻¹ • P_Ω(X)`. -/
noncomputable def samplingOp {I J : Type*} (p : ℝ) (Ω : Set (I × J))
    (X : Matrix I J ℝ) : Matrix I J ℝ :=
  p⁻¹ • maskProj Ω X

/-- The scaled sampling operator `R_Ω(X)` is supported on `Ω`. -/
lemma isSupportedOnMask_samplingOp {I J : Type*} (p : ℝ) (Ω : Set (I × J))
    (X : Matrix I J ℝ) : IsSupportedOnMask Ω (samplingOp p Ω X) := by
  intro i j hij
  simp [samplingOp, maskProj, hij]

/-- Self-adjointness of `R_Ω` with respect to the Frobenius inner product. -/
lemma trace_transpose_mul_samplingOp {I J : Type*} [Fintype I] [Fintype J]
    (p : ℝ) (Ω : Set (I × J)) (X Y : Matrix I J ℝ) :
    ((samplingOp p Ω X)ᵀ * Y).trace = (Xᵀ * samplingOp p Ω Y).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
    samplingOp, Matrix.smul_apply, smul_eq_mul, maskProj, Matrix.of_apply]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  by_cases h : (i, j) ∈ Ω
  · simp only [ite_eq_left h]; ring
  · simp only [ite_eq_right h, mul_zero, zero_mul]

/-- Product Bernoulli(`p`) probability mass of a mask `ω : I × J → Bool`. -/
def bernoulliWeight {I J : Type*} [Fintype I] [Fintype J]
    (p : ℝ) (ω : MaskSpace I J) : ℝ :=
  ∏ e : I × J, if ω e then p else 1 - p

/-- Expectation of a real-valued functional under independent Bernoulli(`p`) entry sampling. -/
def bernoulliExpect {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (p : ℝ) (f : MaskSpace I J → ℝ) : ℝ :=
  ∑ ω : MaskSpace I J, bernoulliWeight p ω * f ω

/-- Probability of an event `E` under independent Bernoulli(`p`) entry sampling. -/
noncomputable def bernoulliProb {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (p : ℝ) (E : Set (MaskSpace I J)) : ℝ :=
  bernoulliExpect p (fun ω => by classical exact if ω ∈ E then 1 else 0)

private lemma bernoulliWeight_nonneg {I J : Type*} [Fintype I] [Fintype J]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ω : MaskSpace I J) :
    0 ≤ bernoulliWeight p ω := by
  apply Finset.prod_nonneg
  intro e _
  split_ifs <;> linarith

/-- The Bernoulli(`p`) weights sum to `1` over all masks. -/
lemma sum_bernoulliWeight_eq_one {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (p : ℝ) :
    ∑ ω : MaskSpace I J, bernoulliWeight p ω = 1 := by
  simp only [bernoulliWeight]
  rw [← Fintype.prod_sum (fun (_ : I × J) (b : Bool) => if b then p else 1 - p)]
  simp

/-- Product factorization under Bernoulli(`p`) sampling when `h` does not depend on
coordinate `e`. -/
lemma bernoulliExpect_mul_of_indep {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (p : ℝ) (e : I × J)
    (g : Bool → ℝ) (h : MaskSpace I J → ℝ)
    (hh : ∀ ω b, h (Function.update ω e b) = h ω) :
    bernoulliExpect p (fun ω => g (ω e) * h ω) =
      (p * g true + (1 - p) * g false) * bernoulliExpect p h := by
  let W' : MaskSpace I J → ℝ :=
    fun ω => ∏ e' ∈ Finset.univ.erase e, if ω e' then p else 1 - p
  have hW' : ∀ ω, bernoulliWeight p ω = (if ω e then p else 1 - p) * W' ω := by
    intro ω
    unfold bernoulliWeight W'
    exact (Finset.mul_prod_erase Finset.univ (fun e' => if ω e' then p else 1 - p)
      (Finset.mem_univ e)).symm
  have hW'_upd : ∀ ω b, W' (Function.update ω e b) = W' ω := by
    intro ω b
    apply Finset.prod_congr rfl
    intro e' he'
    rw [Function.update_of_ne (Finset.ne_of_mem_erase he')]
  have hsum : ∀ g' : Bool → ℝ,
      bernoulliExpect p (fun ω => g' (ω e) * h ω) =
        (p * g' true + (1 - p) * g' false) *
          ∑ ω ∈ Finset.univ.filter (fun ω : MaskSpace I J => ω e = true), W' ω * h ω := by
    intro g'
    unfold bernoulliExpect
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun ω : MaskSpace I J => ω e = true)]
    have hT : ∑ ω ∈ Finset.univ.filter (fun ω : MaskSpace I J => ω e = true),
        bernoulliWeight p ω * (g' (ω e) * h ω) =
        p * g' true * ∑ ω ∈ Finset.univ.filter (fun ω : MaskSpace I J => ω e = true),
          W' ω * h ω := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro ω hω
      have hωe : ω e = true := (Finset.mem_filter.mp hω).2
      rw [hW' ω, hωe]
      simp only [↓reduceIte]
      ring
    have hF : ∑ ω ∈ Finset.univ.filter (fun ω : MaskSpace I J => ¬ ω e = true),
        bernoulliWeight p ω * (g' (ω e) * h ω) =
        (1 - p) * g' false * ∑ ω ∈ Finset.univ.filter (fun ω : MaskSpace I J => ω e = true),
          W' ω * h ω := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun ω _ => Function.update ω e true) ?_ ?_ ?_ ?_
      · intro ω _
        simp
      · intro ω₁ hω₁ ω₂ hω₂ heq
        have h1 : ω₁ e = false := by
          have := (Finset.mem_filter.mp hω₁).2
          cases h : ω₁ e <;> simp_all
        have h2 : ω₂ e = false := by
          have := (Finset.mem_filter.mp hω₂).2
          cases h : ω₂ e <;> simp_all
        funext e'
        by_cases he' : e' = e
        · subst he'; rw [h1, h2]
        · have := congr_fun heq e'
          rwa [Function.update_of_ne he', Function.update_of_ne he'] at this
      · intro ω hω
        refine ⟨Function.update ω e false, ?_, ?_⟩
        · simp
        · have hωe : ω e = true := (Finset.mem_filter.mp hω).2
          funext e'
          by_cases he' : e' = e
          · subst he'; simp [hωe]
          · simp [Function.update_of_ne he']
      · intro ω hω
        have hωe : ω e = false := by
          have := (Finset.mem_filter.mp hω).2
          cases h : ω e <;> simp_all
        rw [hW' ω, hωe, hW'_upd ω true, hh ω true]
        simp only [Bool.false_eq_true, ↓reduceIte]
        ring
    rw [hT, hF]
    ring
  have h1 := hsum g
  have h2 := hsum (fun _ => 1)
  simp only [one_mul] at h2
  rw [h1, h2]
  ring

/-- Marginal expectation of a single coordinate functional under Bernoulli(`p`) sampling. -/
lemma bernoulliExpect_coord {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (p : ℝ) (e : I × J) (g : Bool → ℝ) :
    bernoulliExpect p (fun ω => g (ω e)) = p * g true + (1 - p) * g false := by
  have h1 : bernoulliExpect p (fun ω => g (ω e) * (1 : ℝ)) =
      (p * g true + (1 - p) * g false) * bernoulliExpect p (fun _ => 1) :=
    bernoulliExpect_mul_of_indep p e g (fun _ => 1) (fun _ _ => rfl)
  simpa [bernoulliExpect, sum_bernoulliWeight_eq_one] using h1

/-- Markov's inequality for discrete Bernoulli(`p`) entry sampling. -/
lemma bernoulliProb_ge_le_expect_div {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (p t : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ht : 0 < t)
    (f : MaskSpace I J → ℝ) (hf : ∀ ω, 0 ≤ f ω) :
    bernoulliProb p {ω | t ≤ f ω} ≤ bernoulliExpect p f / t := by
  rw [le_div_iff₀ ht]
  unfold bernoulliProb bernoulliExpect
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro ω _
  have hw := bernoulliWeight_nonneg hp0 hp1 ω
  dsimp only
  split_ifs with h
  · rw [mul_one]
    exact mul_le_mul_of_nonneg_left h hw
  · simp only [mul_zero, zero_mul]
    exact mul_nonneg hw (hf ω)

/-! ### Section 2: Expectation, Variance, and Incoherence Contraction of `R_Ω` -/

/-- Entrywise unbiasedness of the scaled Bernoulli sampling operator `R_Ω`. -/
theorem bernoulliExpect_samplingOp_entry {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] {p : ℝ} (hp : p ≠ 0)
    (X : Matrix I J ℝ) (i : I) (j : J) :
    bernoulliExpect p (fun ω => samplingOp p (maskSet ω) X i j) = X i j := by
  have h1 : (fun ω : MaskSpace I J => samplingOp p (maskSet ω) X i j) =
      fun ω => (fun b : Bool => if b then p⁻¹ * X i j else 0) (ω (i, j)) := by
    funext ω
    cases hω : ω (i, j) <;> simp [samplingOp, maskProj, maskSet, hω]
  have h2 := bernoulliExpect_coord p (i, j) (fun b : Bool => if b then p⁻¹ * X i j else 0)
  refine ((congrArg (bernoulliExpect p) h1).trans h2).trans ?_
  simp [mul_inv_cancel_left₀ hp]

/-- Exact Frobenius second moment of the centered Bernoulli sampling error `R_Ω(X) - X`. -/
theorem bernoulliExpect_frobNorm_sq_samplingOp_sub {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] {p : ℝ} (hp0 : 0 < p) (_hp1 : p ≤ 1)
    (X : Matrix I J ℝ) :
    bernoulliExpect p (fun ω => frobNorm (samplingOp p (maskSet ω) X - X) ^ 2) =
      (1 - p) / p * frobNorm X ^ 2 := by
  have hp : p ≠ 0 := ne_of_gt hp0
  simp only [frobNorm_sq, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
  unfold bernoulliExpect
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  have hcoord :
      ∑ ω : MaskSpace I J, bernoulliWeight p ω *
        ((samplingOp p (maskSet ω) X - X) i j * (samplingOp p (maskSet ω) X - X) i j) =
      bernoulliExpect p (fun ω =>
        ((if ω (i, j) = true then p⁻¹ * X i j else 0) - X i j) *
        ((if ω (i, j) = true then p⁻¹ * X i j else 0) - X i j)) := by
    unfold bernoulliExpect
    apply Finset.sum_congr rfl
    intro ω _
    cases h : ω (i, j) <;> simp [samplingOp, maskProj, maskSet, h]
  rw [hcoord, bernoulliExpect_coord p (i, j)
    (fun b => ((if b = true then p⁻¹ * X i j else 0) - X i j) *
      ((if b = true then p⁻¹ * X i j else 0) - X i j))]
  simp only [↓reduceIte, Bool.false_eq_true, zero_sub]
  field_simp
  ring

/-- Exact Frobenius second moment of `P_T(R_Ω(X) - X)` in terms of coordinate projections. -/
lemma bernoulliExpect_frobNorm_sq_tangentProj_samplingOp_sub
    {I J R : Type*} [Fintype I] [Fintype J] [Fintype R]
    [DecidableEq I] [DecidableEq J] [DecidableEq R]
    {U : Matrix I R ℝ} {V : Matrix J R ℝ} (_hU : Uᵀ * U = 1) (_hV : Vᵀ * V = 1)
    {p : ℝ} (hp0 : 0 < p) (_hp1 : p ≤ 1) (X : Matrix I J ℝ) :
    bernoulliExpect p (fun ω =>
        frobNorm (tangentProj U V (samplingOp p (maskSet ω) X - X)) ^ 2) =
      (1 - p) / p * ∑ i : I, ∑ j : J,
        X i j ^ 2 * frobNorm (tangentProj U V (Matrix.single i j (1 : ℝ))) ^ 2 := by
  have hp : p ≠ 0 := hp0.ne'
  have hlin_zero : tangentProj U V 0 = 0 := by
    simp only [tangentProj, Matrix.mul_zero, Matrix.zero_mul, add_zero, sub_self]
  have hlin_add : ∀ A B : Matrix I J ℝ,
      tangentProj U V (A + B) = tangentProj U V A + tangentProj U V B := by
    intro A B
    simp only [tangentProj, Matrix.mul_add, Matrix.add_mul]
    abel
  have hlin_smul : ∀ (c : ℝ) (A : Matrix I J ℝ),
      tangentProj U V (c • A) = c • tangentProj U V A := by
    intro c A
    simp only [tangentProj, Matrix.mul_smul, Matrix.smul_mul, smul_add, smul_sub]
  have hlin_sum : ∀ (s : Finset (I × J)) (f : I × J → Matrix I J ℝ),
      tangentProj U V (∑ e ∈ s, f e) = ∑ e ∈ s, tangentProj U V (f e) := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simpa using hlin_zero
    | @insert a s ha ih => rw [Finset.sum_insert ha, hlin_add, ih, Finset.sum_insert ha]
  let g : Bool → ℝ := fun b => (if b then p⁻¹ else 0) - 1
  let E : I × J → Matrix I J ℝ := fun e => tangentProj U V (Matrix.single e.1 e.2 (1 : ℝ))
  have hg_mean : p * g true + (1 - p) * g false = 0 := by
    simp only [g, ↓reduceIte, Bool.false_eq_true]
    field_simp [hp]
    ring
  have hg_var : p * (g true * g true) + (1 - p) * (g false * g false) = (1 - p) / p := by
    simp only [g, ↓reduceIte, Bool.false_eq_true]
    field_simp [hp]
    ring
  have hdecomp : ∀ ω : MaskSpace I J,
      samplingOp p (maskSet ω) X - X =
        ∑ e : I × J, (g (ω e) * X e.1 e.2) • Matrix.single e.1 e.2 (1 : ℝ) := by
    intro ω
    ext i j
    simp only [Matrix.sub_apply, samplingOp, Matrix.smul_apply, maskProj, Matrix.of_apply,
      maskSet, Set.mem_ofPred_eq, smul_eq_mul, Matrix.sum_apply]
    rw [Finset.sum_eq_single (i, j)]
    · simp only [Matrix.single, Matrix.of_apply, and_self, ↓reduceIte, mul_one]
      by_cases h : ω (i, j) = true
      · simp only [g, h, ↓reduceIte]
        ring
      · have hf : ω (i, j) = false := Bool.eq_false_iff.mpr h
        simp only [g, hf, Bool.false_eq_true, ↓reduceIte]
        ring
    · intro e _ hne
      have : ¬ (e.1 = i ∧ e.2 = j) := by
        rintro ⟨rfl, rfl⟩
        exact hne rfl
      simp [Matrix.single, this]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hproj : ∀ ω : MaskSpace I J,
      tangentProj U V (samplingOp p (maskSet ω) X - X) =
        ∑ e : I × J, (g (ω e) * X e.1 e.2) • E e := by
    intro ω
    rw [hdecomp ω, hlin_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [hlin_smul]
  have hnorm_expand : ∀ ω : MaskSpace I J,
      frobNorm (tangentProj U V (samplingOp p (maskSet ω) X - X)) ^ 2 =
        ∑ e₁ : I × J, ∑ e₂ : I × J,
          (g (ω e₁) * g (ω e₂)) * (X e₁.1 e₁.2 * X e₂.1 e₂.2 * ((E e₁)ᵀ * E e₂).trace) := by
    intro ω
    rw [hproj ω, frobNorm_sq]
    have htr_sum : (∑ e : I × J, (g (ω e) * X e.1 e.2) • E e)ᵀ =
        ∑ e : I × J, (g (ω e) * X e.1 e.2) • (E e)ᵀ := by
      ext i j
      simp [Matrix.transpose_apply, Matrix.sum_apply]
    have hsum_mul : ∀ (f : I × J → Matrix J I ℝ) (B : Matrix I J ℝ),
        (∑ e : I × J, f e) * B = ∑ e : I × J, f e * B := by
      intro f B
      ext i j
      simp only [Matrix.mul_apply, Matrix.sum_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
    have hmul_sum : ∀ (A : Matrix J I ℝ) (f : I × J → Matrix I J ℝ),
        A * (∑ e : I × J, f e) = ∑ e : I × J, A * f e := by
      intro A f
      ext i j
      simp only [Matrix.mul_apply, Matrix.sum_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
    rw [htr_sum, hsum_mul]
    simp only [hmul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    simp only [Matrix.trace, Matrix.diag, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e₂ _ => ?_
    rw [← Finset.mul_sum]
    ring
  have hexp_sum : ∀ (f : I × J → MaskSpace I J → ℝ),
      bernoulliExpect p (fun ω => ∑ e : I × J, f e ω) = ∑ e : I × J, bernoulliExpect p (f e) := by
    intro f
    simp only [bernoulliExpect, Finset.mul_sum]
    rw [Finset.sum_comm]
  have hexp_mul_const : ∀ (c : ℝ) (f : MaskSpace I J → ℝ),
      bernoulliExpect p (fun ω => f ω * c) = bernoulliExpect p f * c := by
    intro c f
    simp only [bernoulliExpect, Finset.sum_mul, mul_assoc]
  have hexp_gg : ∀ e₁ e₂ : I × J,
      bernoulliExpect p (fun ω => g (ω e₁) * g (ω e₂)) =
        if e₁ = e₂ then (1 - p) / p else 0 := by
    intro e₁ e₂
    by_cases h : e₁ = e₂
    · subst h
      rw [ite_eq_left rfl, bernoulliExpect_coord p e₁ (fun b => g b * g b), hg_var]
    · rw [ite_eq_right h]
      have hind := bernoulliExpect_mul_of_indep p e₁ g (fun ω => g (ω e₂)) (fun ω b => by
        rw [Function.update_of_ne (Ne.symm h)])
      rw [hind, hg_mean, zero_mul]
  simp_rw [hnorm_expand]
  rw [hexp_sum (fun e₁ ω => ∑ e₂ : I × J,
    (g (ω e₁) * g (ω e₂)) * (X e₁.1 e₁.2 * X e₂.1 e₂.2 * ((E e₁)ᵀ * E e₂).trace))]
  trans (∑ e₁ : I × J, ((1 - p) / p) * (X e₁.1 e₁.2 ^ 2 * frobNorm (E e₁) ^ 2))
  · refine Finset.sum_congr rfl fun e₁ _ => ?_
    rw [hexp_sum (fun e₂ ω =>
      (g (ω e₁) * g (ω e₂)) * (X e₁.1 e₁.2 * X e₂.1 e₂.2 * ((E e₁)ᵀ * E e₂).trace))]
    rw [Finset.sum_eq_single e₁]
    · rw [hexp_mul_const _ (fun ω => g (ω e₁) * g (ω e₁)), hexp_gg e₁ e₁, ite_eq_left rfl,
        ← frobNorm_sq (E e₁)]
      ring
    · intro e₂ _ hne
      rw [hexp_mul_const _ (fun ω => g (ω e₁) * g (ω e₂)), hexp_gg e₁ e₂,
        ite_eq_right (Ne.symm hne), zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [← Finset.mul_sum, Fintype.sum_prod_type]

/-- Incoherence-controlled second-moment bound for tangent-space sampling error. -/
theorem bernoulliExpect_frobNorm_sq_tangentProj_le_of_incoherence
    {n₁ n₂ r : ℕ} {U : Matrix (Fin n₁) (Fin r) ℝ} {σ : Fin r → ℝ}
    {V : Matrix (Fin n₂) (Fin r) ℝ} {M : Matrix (Fin n₁) (Fin n₂) ℝ} {μ₀ p : ℝ}
    (hsvd : Matrix.IsPosCompactSVD U σ V M) (hμ : M.HasSubspaceCoherence r μ₀)
    (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (X : Matrix (Fin n₁) (Fin n₂) ℝ) :
    bernoulliExpect p (fun ω =>
        frobNorm (tangentProj U V (samplingOp p (maskSet ω) X - X)) ^ 2) ≤
      (1 - p) / p * (μ₀ * r / n₁ + μ₀ * r / n₂) * frobNorm X ^ 2 := by
  have hU : Uᵀ * U = 1 := hsvd.1
  have hV : Vᵀ * V = 1 := hsvd.2.1
  rw [bernoulliExpect_frobNorm_sq_tangentProj_samplingOp_sub hU hV hp0 hp1]
  have hp_nonneg : 0 ≤ (1 - p) / p := div_nonneg (sub_nonneg.mpr hp1) hp0.le
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hp_nonneg
  calc
    ∑ i : Fin n₁, ∑ j : Fin n₂,
        X i j ^ 2 * frobNorm (tangentProj U V (Matrix.single i j (1 : ℝ))) ^ 2
      ≤ ∑ i : Fin n₁, ∑ j : Fin n₂,
          X i j ^ 2 * (μ₀ * r / n₁ + μ₀ * r / n₂) := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        exact mul_le_mul_of_nonneg_left
          ((frobNorm_sq_tangentProj_single_le hsvd hμ hn₁ hn₂ i j).trans_eq (by ring))
          (sq_nonneg _)
    _ = (μ₀ * r / n₁ + μ₀ * r / n₂) * ∑ i : Fin n₁, ∑ j : Fin n₂, X i j ^ 2 := by
        simp_rw [← Finset.sum_mul]
        rw [mul_comm]
    _ = (μ₀ * r / n₁ + μ₀ * r / n₂) * frobNorm X ^ 2 := by
        rw [frobNorm_sq]
        congr 1
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, sq]
        exact Finset.sum_comm

/-- Markov tail bound for tangent-space contraction of `R_Ω` under subspace incoherence. -/
theorem bernoulliProb_tangentProj_contraction
    {n₁ n₂ r : ℕ} {U : Matrix (Fin n₁) (Fin r) ℝ} {σ : Fin r → ℝ}
    {V : Matrix (Fin n₂) (Fin r) ℝ} {M : Matrix (Fin n₁) (Fin n₂) ℝ} {μ₀ p ρ : ℝ}
    (hsvd : Matrix.IsPosCompactSVD U σ V M) (hμ : M.HasSubspaceCoherence r μ₀)
    (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) (hp0 : 0 < p) (hp1 : p ≤ 1) (hρ : 0 < ρ)
    (X : Matrix (Fin n₁) (Fin n₂) ℝ) (hX : X ≠ 0) :
    bernoulliProb p {ω |
        ρ * frobNorm X ≤ frobNorm (tangentProj U V (samplingOp p (maskSet ω) X - X))} ≤
      (1 - p) / (p * ρ ^ 2) * (μ₀ * r / n₁ + μ₀ * r / n₂) := by
  have hfX_ne : frobNorm X ≠ 0 := by
    intro h
    rw [frobNorm_eq_zero_iff] at h
    exact hX h
  have hfX : 0 < frobNorm X :=
    lt_of_le_of_ne (frobNorm_nonneg _) (Ne.symm hfX_ne)
  have hset : {ω : MaskSpace (Fin n₁) (Fin n₂) |
      ρ * frobNorm X ≤ frobNorm (tangentProj U V (samplingOp p (maskSet ω) X - X))} =
      {ω | (ρ * frobNorm X) ^ 2 ≤
        frobNorm (tangentProj U V (samplingOp p (maskSet ω) X - X)) ^ 2} := by
    ext ω
    exact (sq_le_sq₀ (by positivity) (frobNorm_nonneg _)).symm
  rw [hset]
  have hmarkov := bernoulliProb_ge_le_expect_div p ((ρ * frobNorm X) ^ 2)
    hp0.le hp1 (by positivity)
    (fun ω => frobNorm (tangentProj U V (samplingOp p (maskSet ω) X - X)) ^ 2)
    (fun _ => sq_nonneg _)
  have hexp := bernoulliExpect_frobNorm_sq_tangentProj_le_of_incoherence
    hsvd hμ hn₁ hn₂ hp0 hp1 X
  calc bernoulliProb p {ω | (ρ * frobNorm X) ^ 2 ≤
          frobNorm (tangentProj U V (samplingOp p (maskSet ω) X - X)) ^ 2}
      ≤ bernoulliExpect p (fun ω =>
          frobNorm (tangentProj U V (samplingOp p (maskSet ω) X - X)) ^ 2) /
          (ρ * frobNorm X) ^ 2 := hmarkov
    _ ≤ ((1 - p) / p * (μ₀ * ↑r / ↑n₁ + μ₀ * ↑r / ↑n₂) * frobNorm X ^ 2) /
          (ρ * frobNorm X) ^ 2 := by gcongr
    _ = (1 - p) / (p * ρ ^ 2) * (μ₀ * ↑r / ↑n₁ + μ₀ * ↑r / ↑n₂) := by
          have hp_ne : p ≠ 0 := hp0.ne'
          have hρ_ne : ρ ≠ 0 := hρ.ne'
          have hn₁_ne : (n₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hn₂_ne : (n₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          field_simp

/-! ### Section 3: Noncommutative Khintchine and Operator-Norm Concentration -/

/-- Rademacher sign `±1` associated with a Boolean value. -/
def radSign (b : Bool) : ℝ :=
  if b then 1 else -1

/-- Symmetric matrix Rademacher series `S(ε) = ∑ k, ε_k A_k`. -/
def rademacherMatrixSum {m d : ℕ} (A : Fin m → Matrix (Fin d) (Fin d) ℝ)
    (ε : Fin m → Bool) : Matrix (Fin d) (Fin d) ℝ :=
  ∑ k : Fin m, radSign (ε k) • A k

/-- Uniform expectation over Rademacher sign vectors `ε ∈ {±1}^m`. -/
noncomputable def rademacherExpect {m : ℕ} (f : (Fin m → Bool) → ℝ) : ℝ :=
  (2 : ℝ)⁻¹ ^ m * ∑ ε : Fin m → Bool, f ε

/-- A single Rademacher sign `ε_k` has zero expectation against any function independent of `k`. -/
private lemma rademacherExpect_mul_of_indep {m : ℕ} (k : Fin m)
    (h : (Fin m → Bool) → ℝ) (hh : ∀ ε b, h (Function.update ε k b) = h ε) :
    rademacherExpect (fun ε => radSign (ε k) * h ε) = 0 := by
  let flip : (Fin m → Bool) ≃ (Fin m → Bool) :=
    { toFun := fun ε => Function.update ε k (!ε k)
      invFun := fun ε => Function.update ε k (!ε k)
      left_inv := fun ε => by
        funext i
        by_cases hi : i = k <;> simp [hi]
      right_inv := fun ε => by
        funext i
        by_cases hi : i = k <;> simp [hi] }
  unfold rademacherExpect
  have hsum : ∑ ε : Fin m → Bool, radSign (ε k) * h ε =
      -(∑ ε : Fin m → Bool, radSign (ε k) * h ε) := by
    rw [← Finset.sum_neg_distrib]
    refine Fintype.sum_equiv flip _ _ (fun ε => ?_)
    have hrad : radSign (flip ε k) = -radSign (ε k) := by
      dsimp [flip, radSign]
      rw [Function.update_self]
      cases ε k <;> norm_num
    have hh' : h (flip ε) = h ε := hh ε (!ε k)
    rw [hrad, hh']
    ring
  have hzero : ∑ ε : Fin m → Bool, radSign (ε k) * h ε = 0 := by linarith
  rw [hzero, mul_zero]

/-- Trace Cauchy-Schwarz for products of two real symmetric matrices:
`tr(A B A B) ≤ tr(A² B²)`. -/
private lemma trace_mul_comm_pow_two_le {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℝ}
    (hA : Aᵀ = A) (hB : Bᵀ = B) :
    (A * B * A * B).trace ≤ (A ^ 2 * B ^ 2).trace := by
  have h0 : ((B * A)ᵀ * (A * B)).trace = (A * B * A * B).trace := by
    rw [Matrix.transpose_mul, hA, hB, ← Matrix.mul_assoc]
  have h1 : frobNorm (B * A) ^ 2 = (A ^ 2 * B ^ 2).trace := by
    rw [frobNorm_sq, Matrix.transpose_mul, hA, hB, sq, sq]
    calc
      (A * B * (B * A)).trace = (A * (A * B * B)).trace := by
        rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
      _ = (A * A * (B * B)).trace := by simp only [Matrix.mul_assoc]
  have h2 : frobNorm (A * B) ^ 2 = (A ^ 2 * B ^ 2).trace := by
    rw [frobNorm_sq, Matrix.transpose_mul, hA, hB, sq, sq]
    calc
      (B * A * (A * B)).trace = (B * (B * A * A)).trace := by
        rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
      _ = (A * A * (B * B)).trace := by
        rw [Matrix.trace_mul_comm (A * A) (B * B)]
        simp only [Matrix.mul_assoc]
  have hcs := abs_trace_transpose_mul_le_frobNorm (B * A) (A * B)
  rw [h0] at hcs
  have hle : (A * B * A * B).trace ≤ |(A * B * A * B).trace| := le_abs_self _
  nlinarith [sq_nonneg (frobNorm (B * A) - frobNorm (A * B))]

/-- For any real symmetric matrix `S`, `‖S‖⁴ ≤ tr(S⁴)`. -/
lemma opNorm_pow_four_le_trace_pow_four {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    (hS : Sᵀ = S) :
    ‖S‖ ^ 4 ≤ (S ^ 4).trace := by
  have hnorm : ‖S‖ ≤ Real.sqrt (frobNorm (S ^ 2)) := by
    rw [Matrix.l2_opNorm_def]
    apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
    intro x
    have h1 : ‖(Matrix.toEuclideanLin S).toContinuousLinearMap x‖ ^ 2 =
        ∑ p : Fin d × Fin d, (S ^ 2) p.1 p.2 * (x p.1 * x p.2) := by
      change ‖Matrix.toEuclideanLin S x‖ ^ 2 = _
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Real.norm_eq_abs, sq_abs]
      have hcoord : ∀ i : Fin d, (Matrix.toEuclideanLin S x).ofLp i = ∑ j : Fin d,
          S i j * x.ofLp j := by
        intro i
        simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]
      simp_rw [hcoord, sq, Finset.sum_mul, Finset.mul_sum, Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      congr 1; ext j
      rw [Finset.sum_comm]
      congr 1; ext k
      simp only [Matrix.mul_apply, Finset.sum_mul]
      congr 1; ext i
      have hij : S i j = S j i := by
        have := congr_fun (congr_fun hS j) i
        simpa [Matrix.transpose_apply] using this
      rw [hij]; ring
    have hfrob : ∑ p : Fin d × Fin d, ((S ^ 2) p.1 p.2) ^ 2 = frobNorm (S ^ 2) ^ 2 := by
      rw [frobNorm_sq]
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
        Fintype.sum_prod_type, sq]
      exact Finset.sum_comm
    have hx2 : ∑ p : Fin d × Fin d, (x p.1 * x p.2) ^ 2 = (‖x‖ ^ 2) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Real.norm_eq_abs, sq_abs, Fintype.sum_prod_type, mul_pow, ← Finset.mul_sum,
        ← Finset.sum_mul]
      rw [sq]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d × Fin d))
      (fun p => (S ^ 2) p.1 p.2) (fun p => x p.1 * x p.2)
    rw [← h1, hfrob, hx2, ← mul_pow] at hcs
    have hsq : ‖(Matrix.toEuclideanLin S).toContinuousLinearMap x‖ ^ 2 ≤
        frobNorm (S ^ 2) * ‖x‖ ^ 2 :=
      le_of_sq_le_sq hcs (mul_nonneg (frobNorm_nonneg _) (sq_nonneg _))
    rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)),
      mul_pow, Real.sq_sqrt (frobNorm_nonneg _)]
    exact hsq
  have hpow : ‖S‖ ^ 4 ≤ frobNorm (S ^ 2) ^ 2 := by
    have h2 : ‖S‖ ^ 2 ≤ frobNorm (S ^ 2) := by
      calc ‖S‖ ^ 2 ≤ Real.sqrt (frobNorm (S ^ 2)) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hnorm 2
        _ = frobNorm (S ^ 2) := Real.sq_sqrt (frobNorm_nonneg _)
    calc ‖S‖ ^ 4 = (‖S‖ ^ 2) ^ 2 := by ring
      _ ≤ frobNorm (S ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h2 2
  have htr : frobNorm (S ^ 2) ^ 2 = (S ^ 4).trace := by
    rw [frobNorm_sq]
    have hS2 : (S ^ 2)ᵀ = S ^ 2 := by
      rw [sq, Matrix.transpose_mul, hS]
    rw [hS2, ← pow_add]
  exact hpow.trans_eq htr

/-- Noncommutative Khintchine second-moment identity for matrix Rademacher series. -/
theorem noncommutative_khintchine_second_moment {m d : ℕ}
    (A : Fin m → Matrix (Fin d) (Fin d) ℝ) :
    rademacherExpect (fun ε => (rademacherMatrixSum A ε ^ 2).trace) =
      (∑ k : Fin m, A k ^ 2).trace := by
  have hexp : ∀ ε : Fin m → Bool,
      (rademacherMatrixSum A ε ^ 2).trace =
        ∑ k : Fin m, ∑ l : Fin m, radSign (ε k) * radSign (ε l) * (A k * A l).trace := by
    intro ε
    rw [sq, rademacherMatrixSum, Finset.sum_mul]
    simp_rw [Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]
  have hsum : ∀ g : Fin m → (Fin m → Bool) → ℝ,
      rademacherExpect (fun ε => ∑ k : Fin m, g k ε) = ∑ k : Fin m, rademacherExpect (g k) := by
    intro g
    simp only [rademacherExpect, Finset.mul_sum]
    rw [Finset.sum_comm]
  have hconst : ∀ c : ℝ, rademacherExpect (fun _ : Fin m → Bool => c) = c := by
    intro c
    simp only [rademacherExpect, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [← mul_assoc, ← mul_pow]
    norm_num
  simp_rw [hexp]
  rw [hsum]
  simp_rw [hsum]
  rw [Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_eq_single k]
  · have hsq : ∀ ε : Fin m → Bool,
        radSign (ε k) * radSign (ε k) * (A k * A k).trace = (A k ^ 2).trace := by
      intro ε
      rw [sq]
      cases ε k <;> simp [radSign]
    simp_rw [hsq]
    exact hconst _
  · intro l _ hlk
    have h0 := rademacherExpect_mul_of_indep k (fun ε => radSign (ε l) * (A k * A l).trace)
      (fun ε b => by simp [Function.update_of_ne hlk])
    simpa only [mul_assoc] using h0
  · intro hk
    exact absurd (Finset.mem_univ k) hk

/-- Noncommutative Khintchine fourth-moment trace inequality for symmetric matrix
Rademacher series: `E[tr(S(ε)⁴)] ≤ 3 tr((∑ A_k²)²)`. -/
theorem noncommutative_khintchine_fourth_moment {m d : ℕ}
    (A : Fin m → Matrix (Fin d) (Fin d) ℝ) (hA : ∀ k, (A k)ᵀ = A k) :
    rademacherExpect (fun ε => (rademacherMatrixSum A ε ^ 4).trace) ≤
      3 * ((∑ k : Fin m, A k ^ 2) ^ 2).trace := by
  have hrad_sq : ∀ b : Bool, radSign b * radSign b = 1 := by
    intro b
    cases b <;> simp [radSign]
  have hE1 : rademacherExpect (m := m) (fun _ => (1 : ℝ)) = 1 := by
    simp only [rademacherExpect, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
    rw [← mul_pow]
    norm_num
  have hE_sum : ∀ (f : Fin m → (Fin m → Bool) → ℝ),
      rademacherExpect (fun ε => ∑ i : Fin m, f i ε) = ∑ i : Fin m, rademacherExpect (f i) := by
    intro f
    simp only [rademacherExpect, Finset.mul_sum]
    rw [Finset.sum_comm]
  have hE_mul_const : ∀ (f : (Fin m → Bool) → ℝ) (c : ℝ),
      rademacherExpect (fun ε => f ε * c) = rademacherExpect f * c := by
    intro f c
    simp only [rademacherExpect, ← Finset.sum_mul, mul_assoc]
  have hE_pair_zero : ∀ u v : Fin m, u ≠ v →
      rademacherExpect (fun ε => radSign (ε u) * radSign (ε v)) = 0 := by
    intro u v huv
    apply rademacherExpect_mul_of_indep u (fun ε => radSign (ε v))
    intro ε b
    simp [Function.update_of_ne huv.symm]
  have hE_four : ∀ a b c e : Fin m,
      rademacherExpect (fun ε =>
        radSign (ε a) * radSign (ε b) * radSign (ε c) * radSign (ε e)) =
      if (a = b ∧ c = e) ∨ (a = c ∧ b = e) ∨ (a = e ∧ b = c) then 1 else 0 := by
    intro a b c e
    split_ifs with h
    · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have hfn : (fun ε : Fin m → Bool =>
            radSign (ε a) * radSign (ε a) * radSign (ε c) * radSign (ε c)) = fun _ => 1 := by
          ext ε; rw [hrad_sq, one_mul, hrad_sq]
        rw [hfn, hE1]
      · have hfn : (fun ε : Fin m → Bool =>
            radSign (ε a) * radSign (ε b) * radSign (ε a) * radSign (ε b)) = fun _ => 1 := by
          ext ε
          calc radSign (ε a) * radSign (ε b) * radSign (ε a) * radSign (ε b)
              = (radSign (ε a) * radSign (ε a)) * (radSign (ε b) * radSign (ε b)) := by ring
            _ = 1 := by rw [hrad_sq, hrad_sq, mul_one]
        rw [hfn, hE1]
      · have hfn : (fun ε : Fin m → Bool =>
            radSign (ε a) * radSign (ε b) * radSign (ε b) * radSign (ε a)) = fun _ => 1 := by
          ext ε
          calc radSign (ε a) * radSign (ε b) * radSign (ε b) * radSign (ε a)
              = (radSign (ε a) * radSign (ε a)) * (radSign (ε b) * radSign (ε b)) := by ring
            _ = 1 := by rw [hrad_sq, hrad_sq, mul_one]
        rw [hfn, hE1]
    · push Not at h
      rcases h with ⟨h1, h2, h3⟩
      by_cases hab : a = b
      · subst hab
        have hce : c ≠ e := h1 rfl
        have hfn : (fun ε : Fin m → Bool =>
            radSign (ε a) * radSign (ε a) * radSign (ε c) * radSign (ε e)) =
            fun ε => radSign (ε c) * radSign (ε e) := by
          ext ε; rw [hrad_sq, one_mul]
        rw [hfn]
        exact hE_pair_zero c e hce
      · by_cases hac : a = c
        · subst hac
          have hbe : b ≠ e := h2 rfl
          have hfn : (fun ε : Fin m → Bool =>
              radSign (ε a) * radSign (ε b) * radSign (ε a) * radSign (ε e)) =
              fun ε => radSign (ε b) * radSign (ε e) := by
            ext ε
            calc radSign (ε a) * radSign (ε b) * radSign (ε a) * radSign (ε e)
                = (radSign (ε a) * radSign (ε a)) * (radSign (ε b) * radSign (ε e)) := by ring
              _ = radSign (ε b) * radSign (ε e) := by rw [hrad_sq, one_mul]
          rw [hfn]
          exact hE_pair_zero b e hbe
        · by_cases hae : a = e
          · subst hae
            have hbc : b ≠ c := h3 rfl
            have hfn : (fun ε : Fin m → Bool =>
                radSign (ε a) * radSign (ε b) * radSign (ε c) * radSign (ε a)) =
                fun ε => radSign (ε b) * radSign (ε c) := by
              ext ε
              calc radSign (ε a) * radSign (ε b) * radSign (ε c) * radSign (ε a)
                  = (radSign (ε a) * radSign (ε a)) * (radSign (ε b) * radSign (ε c)) := by ring
                _ = radSign (ε b) * radSign (ε c) := by rw [hrad_sq, one_mul]
            rw [hfn]
            exact hE_pair_zero b c hbc
          · have hfn : (fun ε : Fin m → Bool =>
                radSign (ε a) * radSign (ε b) * radSign (ε c) * radSign (ε e)) =
                fun ε => radSign (ε a) * (radSign (ε b) * radSign (ε c) * radSign (ε e)) := by
              ext ε; ring
            rw [hfn]
            apply rademacherExpect_mul_of_indep a
            intro ε val
            simp [Function.update_of_ne (Ne.symm hab), Function.update_of_ne (Ne.symm hac),
              Function.update_of_ne (Ne.symm hae)]
  have hexpand : ∀ ε : Fin m → Bool,
      (rademacherMatrixSum A ε ^ 4).trace =
        ∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, ∑ e : Fin m,
          (radSign (ε a) * radSign (ε b) * radSign (ε c) * radSign (ε e)) *
            (A a * A b * A c * A e).trace := by
    intro ε
    have hpow : rademacherMatrixSum A ε ^ 4 =
        rademacherMatrixSum A ε * (rademacherMatrixSum A ε *
          (rademacherMatrixSum A ε * rademacherMatrixSum A ε)) := by
      simp only [pow_succ, pow_zero, one_mul, Matrix.mul_assoc]
    rw [hpow]
    simp only [rademacherMatrixSum]
    simp_rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    simp_rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_sum, Matrix.trace_smul,
      smul_eq_mul, ← Matrix.mul_assoc]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun e _ => ?_
    ring
  simp_rw [hexpand, hE_sum, hE_mul_const, hE_four]
  have hpoint : ∀ a b c e : Fin m,
      (if (a = b ∧ c = e) ∨ (a = c ∧ b = e) ∨ (a = e ∧ b = c) then (1 : ℝ) else 0) *
          (A a * A b * A c * A e).trace ≤
        (if a = b ∧ c = e then (A a * A b * A c * A e).trace else 0) +
        (if a = c ∧ b = e then (A a * A b * A c * A e).trace else 0) +
        (if a = e ∧ b = c then (A a * A b * A c * A e).trace else 0) := by
    intro a b c e
    have htr4 : 0 ≤ (A a ^ 4).trace :=
      le_trans (by positivity) (opNorm_pow_four_le_trace_pow_four (A a) (hA a))
    have hpow4 : A a * A a * A a * A a = A a ^ 4 := by
      simp only [pow_succ, pow_zero, one_mul]
    by_cases h1 : a = b ∧ c = e
    · by_cases h2 : a = c ∧ b = e
      · rcases h1 with ⟨rfl, rfl⟩
        rcases h2 with ⟨rfl, _⟩
        simp only [true_and, true_or, ↓reduceIte, one_mul, hpow4]
        linarith
      · by_cases h3 : a = e ∧ b = c
        · rcases h1 with ⟨rfl, rfl⟩
          rcases h3 with ⟨rfl, _⟩
          exact absurd ⟨rfl, rfl⟩ h2
        · rw [ite_eq_left (Or.inl h1), ite_eq_left h1, ite_eq_right h2, ite_eq_right h3]; linarith
    · by_cases h2 : a = c ∧ b = e
      · by_cases h3 : a = e ∧ b = c
        · rcases h2 with ⟨rfl, rfl⟩
          rcases h3 with ⟨rfl, _⟩
          exact absurd ⟨rfl, rfl⟩ h1
        · rw [ite_eq_left (Or.inr (Or.inl h2)), ite_eq_right h1, ite_eq_left h2,
            ite_eq_right h3]; linarith
      · by_cases h3 : a = e ∧ b = c
        · rw [ite_eq_left (Or.inr (Or.inr h3)), ite_eq_right h1, ite_eq_right h2,
            ite_eq_left h3]; linarith
        · rw [ite_eq_right (by tauto), ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]; linarith
  have hsum_le :
      ∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, ∑ e : Fin m,
        (if (a = b ∧ c = e) ∨ (a = c ∧ b = e) ∨ (a = e ∧ b = c) then (1 : ℝ) else 0) *
          (A a * A b * A c * A e).trace ≤
      (∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, ∑ e : Fin m,
          if a = b ∧ c = e then (A a * A b * A c * A e).trace else 0) +
      (∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, ∑ e : Fin m,
          if a = c ∧ b = e then (A a * A b * A c * A e).trace else 0) +
      (∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, ∑ e : Fin m,
          if a = e ∧ b = c then (A a * A b * A c * A e).trace else 0) := by
    simp_rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
      Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun e _ => hpoint a b c e
  have hS1 :
      (∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, ∑ e : Fin m,
        if a = b ∧ c = e then (A a * A b * A c * A e).trace else 0) =
      ∑ a : Fin m, ∑ c : Fin m, (A a ^ 2 * A c ^ 2).trace := by
    refine Finset.sum_congr rfl fun a _ => ?_
    simp [ite_and, sq, Matrix.mul_assoc]
  have hS2 :
      (∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, ∑ e : Fin m,
        if a = c ∧ b = e then (A a * A b * A c * A e).trace else 0) ≤
      ∑ a : Fin m, ∑ b : Fin m, (A a ^ 2 * A b ^ 2).trace := by
    have hEq :
        (∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, ∑ e : Fin m,
          if a = c ∧ b = e then (A a * A b * A c * A e).trace else 0) =
        ∑ a : Fin m, ∑ b : Fin m, (A a * A b * A a * A b).trace := by
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      simp [ite_and]
    rw [hEq]
    exact Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
      trace_mul_comm_pow_two_le (hA a) (hA b)
  have hS3 :
      (∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, ∑ e : Fin m,
        if a = e ∧ b = c then (A a * A b * A c * A e).trace else 0) =
      ∑ a : Fin m, ∑ b : Fin m, (A a ^ 2 * A b ^ 2).trace := by
    have hEq :
        (∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, ∑ e : Fin m,
          if a = e ∧ b = c then (A a * A b * A c * A e).trace else 0) =
        ∑ a : Fin m, ∑ b : Fin m, (A a * A b * A b * A a).trace := by
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      simp [ite_and]
    rw [hEq]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [Matrix.trace_mul_comm (A a * A b * A b) (A a)]
    simp only [sq, Matrix.mul_assoc]
  have hRHS :
      ((∑ k : Fin m, A k ^ 2) ^ 2).trace =
        ∑ a : Fin m, ∑ b : Fin m, (A a ^ 2 * A b ^ 2).trace := by
    rw [sq, Finset.sum_mul]
    simp_rw [Finset.mul_sum, Matrix.trace_sum]
  linarith

/-- Noncommutative Khintchine operator-norm fourth-moment bound for symmetric matrix
Rademacher series: `E[‖S(ε)‖⁴] ≤ 3 d ‖∑ A_k²‖²`. -/
theorem noncommutative_khintchine_opNorm_fourth {m d : ℕ}
    (A : Fin m → Matrix (Fin d) (Fin d) ℝ) (hA : ∀ k, (A k)ᵀ = A k) :
    rademacherExpect (fun ε => ‖rademacherMatrixSum A ε‖ ^ 4) ≤
      3 * (d : ℝ) * ‖∑ k : Fin m, A k ^ 2‖ ^ 2 := by
  let S : Matrix (Fin d) (Fin d) ℝ := ∑ k : Fin m, A k ^ 2
  have hsymm : ∀ ε : Fin m → Bool, (rademacherMatrixSum A ε)ᵀ = rademacherMatrixSum A ε := by
    intro ε
    simp only [rademacherMatrixSum, Matrix.transpose_sum, Matrix.transpose_smul, hA]
  have hS : Sᵀ = S := by
    simp only [S, Matrix.transpose_sum, sq, Matrix.transpose_mul, hA]
  have h1 : rademacherExpect (fun ε => ‖rademacherMatrixSum A ε‖ ^ 4) ≤
      rademacherExpect (fun ε => (rademacherMatrixSum A ε ^ 4).trace) := by
    unfold rademacherExpect
    gcongr with ε _
    exact opNorm_pow_four_le_trace_pow_four (rademacherMatrixSum A ε) (hsymm ε)
  have h2 : rademacherExpect (fun ε => (rademacherMatrixSum A ε ^ 4).trace) ≤
      3 * (S ^ 2).trace :=
    noncommutative_khintchine_fourth_moment A hA
  have h3 : (S ^ 2).trace ≤ (d : ℝ) * ‖S‖ ^ 2 := by
    calc
      (S ^ 2).trace = ∑ i : Fin d, (S ^ 2) i i := rfl
      _ ≤ ∑ _i : Fin d, ‖S‖ ^ 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hy : ∀ j : Fin d,
            ((Matrix.toEuclideanLin S).toContinuousLinearMap
              (EuclideanSpace.single i (1 : ℝ))) j = S j i := by
          intro j
          simp [Matrix.mulVec, dotProduct, Pi.single_apply]
        have hsq : (S ^ 2) i i = ∑ j : Fin d, S j i ^ 2 := by
          rw [sq, Matrix.mul_apply]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hji : S i j = S j i := by
            simpa [Matrix.transpose_apply] using congr_fun (congr_fun hS j) i
          rw [hji, sq]
        have hnorm_sq :
            ‖(Matrix.toEuclideanLin S).toContinuousLinearMap
              (EuclideanSpace.single i (1 : ℝ))‖ ^ 2 = ∑ j : Fin d, S j i ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hy j, Real.norm_eq_abs, sq_abs]
        have hle :
            ‖(Matrix.toEuclideanLin S).toContinuousLinearMap
              (EuclideanSpace.single i (1 : ℝ))‖ ≤ ‖S‖ := by
          have h := ContinuousLinearMap.le_opNorm
            ((Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) S)
            (EuclideanSpace.single i (1 : ℝ))
          rw [← Matrix.l2_opNorm_def, PiLp.norm_single, norm_one, mul_one] at h
          exact h
        rw [hsq, ← hnorm_sq]
        exact pow_le_pow_left₀ (norm_nonneg _) hle 2
      _ = (d : ℝ) * ‖S‖ ^ 2 := by
        simp
  calc
    rademacherExpect (fun ε => ‖rademacherMatrixSum A ε‖ ^ 4)
        ≤ rademacherExpect (fun ε => (rademacherMatrixSum A ε ^ 4).trace) := h1
    _ ≤ 3 * (S ^ 2).trace := h2
    _ ≤ 3 * ((d : ℝ) * ‖S‖ ^ 2) := by linarith
    _ = 3 * (d : ℝ) * ‖S‖ ^ 2 := by ring


private lemma opNorm_sq_le_trace_transpose_mul {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    ‖A‖ ^ 2 ≤ (Aᵀ * A).trace := by
  have htr : (Aᵀ * A).trace = ∑ i : Fin n, ∑ j : Fin n, A i j ^ 2 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have htr_nonneg : 0 ≤ (Aᵀ * A).trace := by
    rw [htr]
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hnorm : ‖A‖ ≤ Real.sqrt (Aᵀ * A).trace := by
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x => ?_
    have hAx : ((Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) A) x =
        Matrix.toEuclideanLin A x := rfl
    rw [hAx]
    have hsq : ‖Matrix.toEuclideanLin A x‖ ^ 2 ≤ (Aᵀ * A).trace * ‖x‖ ^ 2 := by
      have h1 : ‖Matrix.toEuclideanLin A x‖ ^ 2 =
          ∑ i : Fin n, (∑ j : Fin n, A i j * x j) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [Matrix.toEuclideanLin, Matrix.ofLp_toLpLin, Matrix.mulVec, dotProduct]
      have h2 : ‖x‖ ^ 2 = ∑ j : Fin n, x j ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun j _ => by simp
      rw [h1, h2, htr, Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => ?_
      exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => A i j) (fun j => x j)
    have hle : ‖Matrix.toEuclideanLin A x‖ ^ 2 ≤ (Real.sqrt (Aᵀ * A).trace * ‖x‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt htr_nonneg]
      exact hsq
    nlinarith [norm_nonneg (Matrix.toEuclideanLin A x),
      mul_nonneg (Real.sqrt_nonneg (Aᵀ * A).trace) (norm_nonneg x)]
  have hsq2 : ‖A‖ ^ 2 ≤ (Real.sqrt (Aᵀ * A).trace) ^ 2 := by
    nlinarith [norm_nonneg A, Real.sqrt_nonneg (Aᵀ * A).trace]
  rwa [Real.sq_sqrt htr_nonneg] at hsq2

private lemma opNorm_pow_four_le_trace_sq_transpose_mul {n₁ n₂ : ℕ}
    (Y : Matrix (Fin n₁) (Fin n₂) ℝ) :
    ‖Y‖ ^ 4 ≤ ((Yᵀ * Y) ^ 2).trace := by
  have hsymm : (Yᵀ * Y)ᵀ = Yᵀ * Y := by
    simp [Matrix.transpose_mul]
  have h1 : ‖Y‖ ^ 2 = ‖Yᵀ * Y‖ := by
    have h := Matrix.l2_opNorm_conjTranspose_mul_self Y
    have hct : Yᴴ = Yᵀ := by ext i j; simp
    rw [hct] at h
    linarith [sq ‖Y‖]
  have h2 : ‖Yᵀ * Y‖ ^ 2 ≤ ((Yᵀ * Y)ᵀ * (Yᵀ * Y)).trace :=
    opNorm_sq_le_trace_transpose_mul (Yᵀ * Y)
  rw [hsymm, ← sq] at h2
  rw [show ‖Y‖ ^ 4 = (‖Y‖ ^ 2) ^ 2 by ring, h1]
  exact h2

private noncomputable def centeredBern (p : ℝ) (b : Bool) : ℝ :=
  if b then p⁻¹ - 1 else -1

private lemma centeredBern_expect_zero {p : ℝ} (hp0 : p ≠ 0) :
    p * centeredBern p true + (1 - p) * centeredBern p false = 0 := by
  simp only [centeredBern, ↓reduceIte, Bool.false_eq_true]
  field_simp
  ring

private lemma centeredBern_expect_sq {p : ℝ} (hp0 : p ≠ 0) :
    p * centeredBern p true ^ 2 + (1 - p) * centeredBern p false ^ 2 = (1 - p) / p := by
  simp only [centeredBern, ↓reduceIte, Bool.false_eq_true]
  field_simp
  ring

private lemma centeredBern_expect_pow_four_le {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    p * centeredBern p true ^ 4 + (1 - p) * centeredBern p false ^ 4 ≤ (1 - p) / p ^ 3 := by
  simp only [centeredBern, ↓reduceIte, Bool.false_eq_true]
  have hpne : p ≠ 0 := hp0.ne'
  rw [le_div_iff₀ (pow_pos hp0 3)]
  have h : (p * (p⁻¹ - 1) ^ 4 + (1 - p) * (-1) ^ 4) * p ^ 3 =
      (1 - p) * (1 - 3 * p * (1 - p)) := by
    field_simp
    ring
  rw [h]
  nlinarith [mul_nonneg hp0.le (sub_nonneg.mpr hp1)]

private lemma bernoulliExpect_centeredBern_quad {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] {p : ℝ} (hp0 : 0 < p)
    (i₁ i₂ : I) (j₁ j₂ : J) :
    bernoulliExpect p (fun ω =>
      centeredBern p (ω (i₁, j₁)) * centeredBern p (ω (i₁, j₂)) *
      centeredBern p (ω (i₂, j₂)) * centeredBern p (ω (i₂, j₁))) =
    if i₁ = i₂ ∧ j₁ = j₂ then
      p * centeredBern p true ^ 4 + (1 - p) * centeredBern p false ^ 4
    else if i₁ = i₂ ∨ j₁ = j₂ then
      (1 - p) ^ 2 / p ^ 2
    else 0 := by
  have hpne : p ≠ 0 := hp0.ne'
  by_cases hi : i₁ = i₂
  · subst hi
    by_cases hj : j₁ = j₂
    · subst hj
      simp only [true_and, ↓reduceIte]
      have h : (fun ω : MaskSpace I J =>
          centeredBern p (ω (i₁, j₁)) * centeredBern p (ω (i₁, j₁)) *
          centeredBern p (ω (i₁, j₁)) * centeredBern p (ω (i₁, j₁))) =
          (fun ω => centeredBern p (ω (i₁, j₁)) ^ 4) := by
        ext ω; ring
      rw [h]
      exact bernoulliExpect_coord p (i₁, j₁) (fun b => centeredBern p b ^ 4)
    · simp only [hj, and_false, ↓reduceIte, true_or]
      have hne : (i₁, j₂) ≠ (i₁, j₁) := fun h => hj (Prod.mk.inj h).2.symm
      have h : (fun ω : MaskSpace I J =>
          centeredBern p (ω (i₁, j₁)) * centeredBern p (ω (i₁, j₂)) *
          centeredBern p (ω (i₁, j₂)) * centeredBern p (ω (i₁, j₁))) =
          (fun ω => centeredBern p (ω (i₁, j₁)) ^ 2 * centeredBern p (ω (i₁, j₂)) ^ 2) := by
        ext ω; ring
      rw [h, bernoulliExpect_mul_of_indep p (i₁, j₁) (fun b => centeredBern p b ^ 2)
        (fun ω => centeredBern p (ω (i₁, j₂)) ^ 2) (fun ω b => by simp [Function.update_of_ne hne]),
        bernoulliExpect_coord p (i₁, j₂) (fun b => centeredBern p b ^ 2),
        centeredBern_expect_sq hpne]
      ring
  · by_cases hj : j₁ = j₂
    · subst hj
      simp only [hi, false_and, ↓reduceIte, or_true]
      have hne : (i₂, j₁) ≠ (i₁, j₁) := fun h => hi (Prod.mk.inj h).1.symm
      have h : (fun ω : MaskSpace I J =>
          centeredBern p (ω (i₁, j₁)) * centeredBern p (ω (i₁, j₁)) *
          centeredBern p (ω (i₂, j₁)) * centeredBern p (ω (i₂, j₁))) =
          (fun ω => centeredBern p (ω (i₁, j₁)) ^ 2 * centeredBern p (ω (i₂, j₁)) ^ 2) := by
        ext ω; ring
      rw [h, bernoulliExpect_mul_of_indep p (i₁, j₁) (fun b => centeredBern p b ^ 2)
        (fun ω => centeredBern p (ω (i₂, j₁)) ^ 2) (fun ω b => by simp [Function.update_of_ne hne]),
        bernoulliExpect_coord p (i₂, j₁) (fun b => centeredBern p b ^ 2),
        centeredBern_expect_sq hpne]
      ring
    · simp only [hi, hj, and_self, ↓reduceIte, or_self]
      have hne1 : (i₁, j₂) ≠ (i₁, j₁) := fun h => hj (Prod.mk.inj h).2.symm
      have hne2 : (i₂, j₂) ≠ (i₁, j₁) := fun h => hi (Prod.mk.inj h).1.symm
      have hne3 : (i₂, j₁) ≠ (i₁, j₁) := fun h => hi (Prod.mk.inj h).1.symm
      have h : (fun ω : MaskSpace I J =>
          centeredBern p (ω (i₁, j₁)) * centeredBern p (ω (i₁, j₂)) *
          centeredBern p (ω (i₂, j₂)) * centeredBern p (ω (i₂, j₁))) =
          (fun ω => centeredBern p (ω (i₁, j₁)) *
            (centeredBern p (ω (i₁, j₂)) * centeredBern p (ω (i₂, j₂)) *
             centeredBern p (ω (i₂, j₁)))) := by
        ext ω; ring
      rw [h, bernoulliExpect_mul_of_indep p (i₁, j₁) (centeredBern p)
        (fun ω => centeredBern p (ω (i₁, j₂)) * centeredBern p (ω (i₂, j₂)) *
          centeredBern p (ω (i₂, j₁)))
        (fun ω b => by simp [Function.update_of_ne hne1, Function.update_of_ne hne2,
          Function.update_of_ne hne3]),
        centeredBern_expect_zero hpne, zero_mul]

/-- Fourth-moment operator-norm concentration bound for centered Bernoulli entry sampling
`R_Ω(Z) - Z` in terms of entrywise, row, and column norms of `Z`. -/
theorem bernoulliExpect_opNorm_pow_four_samplingOp_sub {n₁ n₂ : ℕ}
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (Z : Matrix (Fin n₁) (Fin n₂) ℝ) :
    bernoulliExpect p (fun ω => ‖samplingOp p (maskSet ω) Z - Z‖ ^ 4) ≤
      (1 - p) / p ^ 3 * (∑ i : Fin n₁, ∑ j : Fin n₂, Z i j ^ 4) +
      (1 - p) ^ 2 / p ^ 2 *
        ((∑ i : Fin n₁, (∑ j : Fin n₂, Z i j ^ 2) ^ 2) +
         (∑ j : Fin n₂, (∑ i : Fin n₁, Z i j ^ 2) ^ 2)) := by
  have hle_tr :
      bernoulliExpect p (fun ω => ‖samplingOp p (maskSet ω) Z - Z‖ ^ 4) ≤
      bernoulliExpect p (fun ω =>
        (((samplingOp p (maskSet ω) Z - Z)ᵀ * (samplingOp p (maskSet ω) Z - Z)) ^ 2).trace) := by
    apply Finset.sum_le_sum
    intro ω _
    exact mul_le_mul_of_nonneg_left
      (opNorm_pow_four_le_trace_sq_transpose_mul (samplingOp p (maskSet ω) Z - Z))
      (bernoulliWeight_nonneg hp0.le hp1 ω)
  have hY : ∀ ω i j, (samplingOp p (maskSet ω) Z - Z) i j =
      centeredBern p (ω (i, j)) * Z i j := by
    intro ω i j
    simp only [Matrix.sub_apply, samplingOp, Matrix.smul_apply, smul_eq_mul, maskProj,
      Matrix.of_apply, maskSet, Set.mem_ofPred_eq, centeredBern]
    by_cases h : ω (i, j) = true
    · simp only [h, ↓reduceIte]
      ring
    · have hf : ω (i, j) = false := Bool.eq_false_iff.mpr h
      simp only [hf, Bool.false_eq_true, ↓reduceIte]
      ring
  have htr_expand : ∀ ω,
      (((samplingOp p (maskSet ω) Z - Z)ᵀ * (samplingOp p (maskSet ω) Z - Z)) ^ 2).trace =
      ∑ j₁ : Fin n₂, ∑ j₂ : Fin n₂, ∑ i₁ : Fin n₁, ∑ i₂ : Fin n₁,
        (Z i₁ j₁ * Z i₁ j₂ * Z i₂ j₂ * Z i₂ j₁) *
        (centeredBern p (ω (i₁, j₁)) * centeredBern p (ω (i₁, j₂)) *
         centeredBern p (ω (i₂, j₂)) * centeredBern p (ω (i₂, j₁))) := by
    intro ω
    simp only [sq, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, hY]
    refine Finset.sum_congr rfl fun j₁ _ => Finset.sum_congr rfl fun j₂ _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i₂ _ => by ring
  have hexp_eq :
      bernoulliExpect p (fun ω =>
        (((samplingOp p (maskSet ω) Z - Z)ᵀ * (samplingOp p (maskSet ω) Z - Z)) ^ 2).trace) =
      ∑ j₁ : Fin n₂, ∑ j₂ : Fin n₂, ∑ i₁ : Fin n₁, ∑ i₂ : Fin n₁,
        (Z i₁ j₁ * Z i₁ j₂ * Z i₂ j₂ * Z i₂ j₁) *
        bernoulliExpect p (fun ω =>
          centeredBern p (ω (i₁, j₁)) * centeredBern p (ω (i₁, j₂)) *
          centeredBern p (ω (i₂, j₂)) * centeredBern p (ω (i₂, j₁))) := by
    simp only [htr_expand, bernoulliExpect, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j₂ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i₂ _ => Finset.sum_congr rfl fun ω _ => by ring
  refine hle_tr.trans ?_
  rw [hexp_eq]
  have hpoint : ∀ j₁ j₂ : Fin n₂, ∀ i₁ i₂ : Fin n₁,
      (Z i₁ j₁ * Z i₁ j₂ * Z i₂ j₂ * Z i₂ j₁) *
        bernoulliExpect p (fun ω =>
          centeredBern p (ω (i₁, j₁)) * centeredBern p (ω (i₁, j₂)) *
          centeredBern p (ω (i₂, j₂)) * centeredBern p (ω (i₂, j₁))) ≤
      (if i₁ = i₂ ∧ j₁ = j₂ then (1 - p) / p ^ 3 * Z i₁ j₁ ^ 4 else 0) +
      (if i₁ = i₂ then (1 - p) ^ 2 / p ^ 2 * (Z i₁ j₁ ^ 2 * Z i₁ j₂ ^ 2) else 0) +
      (if j₁ = j₂ then (1 - p) ^ 2 / p ^ 2 * (Z i₁ j₁ ^ 2 * Z i₂ j₁ ^ 2) else 0) := by
    intro j₁ j₂ i₁ i₂
    rw [bernoulliExpect_centeredBern_quad hp0 i₁ i₂ j₁ j₂]
    by_cases hi : i₁ = i₂
    · subst hi
      by_cases hj : j₁ = j₂
      · subst hj
        simp only [and_self, ↓reduceIte]
        have h4 := centeredBern_expect_pow_four_le hp0 hp1
        have hZ4 : 0 ≤ Z i₁ j₁ ^ 4 := by positivity
        have hnonneg : 0 ≤ (1 - p) ^ 2 / p ^ 2 * (Z i₁ j₁ ^ 2 * Z i₁ j₁ ^ 2) := by positivity
        have hZeq : Z i₁ j₁ * Z i₁ j₁ * Z i₁ j₁ * Z i₁ j₁ = Z i₁ j₁ ^ 4 := by ring
        rw [hZeq]
        nlinarith
      · simp only [hj, and_false, ↓reduceIte, true_or, zero_add, add_zero]
        have hZeq : Z i₁ j₁ * Z i₁ j₂ * Z i₁ j₂ * Z i₁ j₁ = Z i₁ j₁ ^ 2 * Z i₁ j₂ ^ 2 := by ring
        rw [hZeq, mul_comm]
    · by_cases hj : j₁ = j₂
      · subst hj
        simp only [hi, false_and, ↓reduceIte, or_true, zero_add]
        have hZeq : Z i₁ j₁ * Z i₁ j₁ * Z i₂ j₁ * Z i₂ j₁ = Z i₁ j₁ ^ 2 * Z i₂ j₁ ^ 2 := by ring
        rw [hZeq, mul_comm]
      · simp [hi, hj]
  have hsum_le :
      (∑ j₁ : Fin n₂, ∑ j₂ : Fin n₂, ∑ i₁ : Fin n₁, ∑ i₂ : Fin n₁,
        (Z i₁ j₁ * Z i₁ j₂ * Z i₂ j₂ * Z i₂ j₁) *
        bernoulliExpect p (fun ω =>
          centeredBern p (ω (i₁, j₁)) * centeredBern p (ω (i₁, j₂)) *
          centeredBern p (ω (i₂, j₂)) * centeredBern p (ω (i₂, j₁)))) ≤
      (∑ j₁ : Fin n₂, ∑ j₂ : Fin n₂, ∑ i₁ : Fin n₁, ∑ i₂ : Fin n₁,
        ((if i₁ = i₂ ∧ j₁ = j₂ then (1 - p) / p ^ 3 * Z i₁ j₁ ^ 4 else 0) +
         (if i₁ = i₂ then (1 - p) ^ 2 / p ^ 2 * (Z i₁ j₁ ^ 2 * Z i₁ j₂ ^ 2) else 0) +
         (if j₁ = j₂ then (1 - p) ^ 2 / p ^ 2 * (Z i₁ j₁ ^ 2 * Z i₂ j₁ ^ 2) else 0))) := by
    exact Finset.sum_le_sum fun j₁ _ => Finset.sum_le_sum fun j₂ _ =>
      Finset.sum_le_sum fun i₁ _ => Finset.sum_le_sum fun i₂ _ => hpoint j₁ j₂ i₁ i₂
  refine hsum_le.trans_eq ?_
  simp only [Finset.sum_add_distrib]
  have hS1 :
      (∑ j₁ : Fin n₂, ∑ j₂ : Fin n₂, ∑ i₁ : Fin n₁, ∑ i₂ : Fin n₁,
        if i₁ = i₂ ∧ j₁ = j₂ then (1 - p) / p ^ 3 * Z i₁ j₁ ^ 4 else 0) =
      (1 - p) / p ^ 3 * ∑ i : Fin n₁, ∑ j : Fin n₂, Z i j ^ 4 := by
    conv_rhs => rw [Finset.sum_comm]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j₁ _ => ?_
    have : ∀ j₂ : Fin n₂,
        (∑ i₁ : Fin n₁, ∑ i₂ : Fin n₁,
          if i₁ = i₂ ∧ j₁ = j₂ then (1 - p) / p ^ 3 * Z i₁ j₁ ^ 4 else 0) =
        if j₁ = j₂ then ∑ i₁ : Fin n₁, (1 - p) / p ^ 3 * Z i₁ j₁ ^ 4 else 0 := by
      intro j₂
      by_cases hj : j₁ = j₂ <;> simp [hj]
    simp [this, Finset.mul_sum]
  have hS2 :
      (∑ j₁ : Fin n₂, ∑ j₂ : Fin n₂, ∑ i₁ : Fin n₁, ∑ i₂ : Fin n₁,
        if i₁ = i₂ then (1 - p) ^ 2 / p ^ 2 * (Z i₁ j₁ ^ 2 * Z i₁ j₂ ^ 2) else 0) =
      (1 - p) ^ 2 / p ^ 2 * ∑ i : Fin n₁, (∑ j : Fin n₂, Z i j ^ 2) ^ 2 := by
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext j₂
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i₁ _ => ?_
    rw [pow_two (∑ j : Fin n₂, Z i₁ j ^ 2), Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j₁ _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j₂ _ => by ring
  have hS3 :
      (∑ j₁ : Fin n₂, ∑ j₂ : Fin n₂, ∑ i₁ : Fin n₁, ∑ i₂ : Fin n₁,
        if j₁ = j₂ then (1 - p) ^ 2 / p ^ 2 * (Z i₁ j₁ ^ 2 * Z i₂ j₁ ^ 2) else 0) =
      (1 - p) ^ 2 / p ^ 2 * ∑ j : Fin n₂, (∑ i : Fin n₁, Z i j ^ 2) ^ 2 := by
    have : ∀ j₁ j₂ : Fin n₂,
        (∑ i₁ : Fin n₁, ∑ i₂ : Fin n₁,
          if j₁ = j₂ then (1 - p) ^ 2 / p ^ 2 * (Z i₁ j₁ ^ 2 * Z i₂ j₁ ^ 2) else 0) =
        if j₁ = j₂ then
          ∑ i₁ : Fin n₁, ∑ i₂ : Fin n₁, (1 - p) ^ 2 / p ^ 2 * (Z i₁ j₁ ^ 2 * Z i₂ j₁ ^ 2)
        else 0 := by
      intro j₁ j₂
      by_cases hj : j₁ = j₂ <;> simp [hj]
    simp only [this, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j₁ _ => ?_
    rw [pow_two (∑ i : Fin n₁, Z i j₁ ^ 2), Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i₁ _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
  rw [hS1, hS2, hS3, add_assoc, ← mul_add]

/-! ### Section 4: Golfing Scheme Dual-Certificate Construction -/

/-- Tangent-space residual `W_ℓ` at step `ℓ` of the golfing scheme, starting at `W_0 = U Vᵀ`. -/
noncomputable def golfingResidual {I J R : Type*} [Fintype I] [Fintype J] [Fintype R]
    (U : Matrix I R ℝ) (V : Matrix J R ℝ) (q : ℝ) (Ω : ℕ → Set (I × J)) :
    ℕ → Matrix I J ℝ
  | 0 => U * Vᵀ
  | ℓ + 1 =>
      let W := golfingResidual U V q Ω ℓ
      tangentProj U V (W - samplingOp q (Ω ℓ) W)

/-- Golfing dual certificate iterate `Y_L = ∑_{ℓ < L} R_{Ω_ℓ}(W_ℓ)`. -/
noncomputable def golfingCert {I J R : Type*} [Fintype I] [Fintype J] [Fintype R]
    (U : Matrix I R ℝ) (V : Matrix J R ℝ) (q : ℝ) (Ω : ℕ → Set (I × J)) :
    ℕ → Matrix I J ℝ
  | 0 => 0
  | ℓ + 1 =>
      golfingCert U V q Ω ℓ + samplingOp q (Ω ℓ) (golfingResidual U V q Ω ℓ)

private lemma golfingResidual_mem_tangent {I J R : Type*} [Fintype I] [Fintype J] [Fintype R]
    [DecidableEq R] {U : Matrix I R ℝ} {V : Matrix J R ℝ}
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (q : ℝ) (Ω : ℕ → Set (I × J)) (ℓ : ℕ) :
    tangentProj U V (golfingResidual U V q Ω ℓ) = golfingResidual U V q Ω ℓ := by
  cases ℓ with
  | zero =>
    have hU' : ∀ (X : Matrix R J ℝ), Uᵀ * (U * X) = X := fun X => by
      rw [← Matrix.mul_assoc, hU, Matrix.one_mul]
    have hV' : ∀ (X : Matrix R J ℝ), Vᵀ * (V * X) = X := fun X => by
      rw [← Matrix.mul_assoc, hV, Matrix.one_mul]
    simp only [golfingResidual, tangentProj, Matrix.mul_assoc, hU', hV']
    abel
  | succ ℓ =>
    exact tangentProj_idempotent hU hV _

private lemma isSupportedOnMask_golfingCert {I J R : Type*} [Fintype I] [Fintype J] [Fintype R]
    (U : Matrix I R ℝ) (V : Matrix J R ℝ) (q : ℝ) (Ω : ℕ → Set (I × J)) (L : ℕ) :
    IsSupportedOnMask (⋃ ℓ < L, Ω ℓ) (golfingCert U V q Ω L) := by
  induction L with
  | zero =>
    intro i j _
    simp [golfingCert]
  | succ L ih =>
    intro i j hij
    have hij₁ : (i, j) ∉ ⋃ ℓ < L, Ω ℓ := by
      intro h
      apply hij
      simp only [Set.mem_iUnion, exists_prop] at h ⊢
      rcases h with ⟨ℓ, hℓ, hmem⟩
      exact ⟨ℓ, Nat.lt_succ_of_lt hℓ, hmem⟩
    have hij₂ : (i, j) ∉ Ω L := by
      intro h
      apply hij
      simp only [Set.mem_iUnion, exists_prop]
      exact ⟨L, Nat.lt_succ_self L, h⟩
    simp only [golfingCert, Matrix.add_apply]
    rw [ih i j hij₁, isSupportedOnMask_samplingOp q (Ω L) _ i j hij₂, add_zero]

private lemma tangentProj_golfingCert_add_residual {I J R : Type*}
    [Fintype I] [Fintype J] [Fintype R] [DecidableEq R]
    {U : Matrix I R ℝ} {V : Matrix J R ℝ} (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    (q : ℝ) (Ω : ℕ → Set (I × J)) (L : ℕ) :
    tangentProj U V (golfingCert U V q Ω L) + golfingResidual U V q Ω L = U * Vᵀ := by
  have hadd : ∀ A B : Matrix I J ℝ,
      tangentProj U V (A + B) = tangentProj U V A + tangentProj U V B := by
    intro A B
    simp only [tangentProj, Matrix.mul_add, Matrix.add_mul]
    abel
  have hsub : ∀ A B : Matrix I J ℝ,
      tangentProj U V (A - B) = tangentProj U V A - tangentProj U V B := by
    intro A B
    simp only [tangentProj, Matrix.mul_sub, Matrix.sub_mul]
    abel
  induction L with
  | zero =>
    simp [golfingCert, golfingResidual, tangentProj]
  | succ ℓ ih =>
    simp only [golfingCert, golfingResidual, hadd, hsub]
    have hW := golfingResidual_mem_tangent hU hV q Ω ℓ
    calc
      tangentProj U V (golfingCert U V q Ω ℓ) +
          tangentProj U V (samplingOp q (Ω ℓ) (golfingResidual U V q Ω ℓ)) +
          (tangentProj U V (golfingResidual U V q Ω ℓ) -
            tangentProj U V (samplingOp q (Ω ℓ) (golfingResidual U V q Ω ℓ)))
          = tangentProj U V (golfingCert U V q Ω ℓ) +
              tangentProj U V (golfingResidual U V q Ω ℓ) := by abel
      _ = tangentProj U V (golfingCert U V q Ω ℓ) + golfingResidual U V q Ω ℓ := by rw [hW]
      _ = U * Vᵀ := ih

private lemma normalProj_golfingCert_opNorm_le {I J R : Type*}
    [Fintype I] [Fintype J] [Fintype R] [DecidableEq I] [DecidableEq J]
    (U : Matrix I R ℝ) (V : Matrix J R ℝ) (q : ℝ) (Ω : ℕ → Set (I × J)) (L : ℕ) :
    ‖normalProj U V (golfingCert U V q Ω L)‖ ≤
      ∑ ℓ ∈ Finset.range L,
        ‖normalProj U V (samplingOp q (Ω ℓ) (golfingResidual U V q Ω ℓ))‖ := by
  have hzero : normalProj U V (0 : Matrix I J ℝ) = 0 := by
    simp only [normalProj, Matrix.mul_zero, Matrix.zero_mul]
  have hadd : ∀ X Y : Matrix I J ℝ,
      normalProj U V (X + Y) = normalProj U V X + normalProj U V Y := by
    intro X Y
    simp only [normalProj, Matrix.mul_add, Matrix.add_mul]
  induction L with
  | zero =>
    rw [Finset.sum_range_zero, golfingCert, hzero, norm_zero]
  | succ L ih =>
    rw [Finset.sum_range_succ, golfingCert, hadd]
    exact (norm_add_le _ _).trans (add_le_add ih le_rfl)

/-- Deterministic golfing certificate theorem: step-wise tangent contraction and normal
operator-norm bounds yield an approximate dual certificate supported on `⋃_{ℓ < L} Ω_ℓ`. -/
theorem golfingCert_approxDualCert {I J R : Type*} [Fintype I] [Fintype J] [Fintype R]
    [DecidableEq I] [DecidableEq J] [DecidableEq R]
    {U : Matrix I R ℝ} {V : Matrix J R ℝ} (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    {q ρ : ℝ} (hρ : 0 ≤ ρ) (Ω : ℕ → Set (I × J)) (η : ℕ → ℝ) (L : ℕ)
    (hstep_tan : ∀ ℓ < L,
      frobNorm (golfingResidual U V q Ω (ℓ + 1)) ≤ ρ * frobNorm (golfingResidual U V q Ω ℓ))
    (hstep_norm : ∀ ℓ < L,
      ‖normalProj U V (samplingOp q (Ω ℓ) (golfingResidual U V q Ω ℓ))‖ ≤ η ℓ) :
    IsSupportedOnMask (⋃ ℓ < L, Ω ℓ) (golfingCert U V q Ω L) ∧
    frobNorm (tangentProj U V (golfingCert U V q Ω L) - U * Vᵀ) ≤
      ρ ^ L * Real.sqrt (Fintype.card R) ∧
    ‖normalProj U V (golfingCert U V q Ω L)‖ ≤ ∑ ℓ ∈ Finset.range L, η ℓ := by
  refine ⟨isSupportedOnMask_golfingCert U V q Ω L, ?_, ?_⟩
  · have hsub :
        tangentProj U V (golfingCert U V q Ω L) - U * Vᵀ = -golfingResidual U V q Ω L := by
      rw [← tangentProj_golfingCert_add_residual hU hV q Ω L]
      abel
    have hneg :
        frobNorm (-golfingResidual U V q Ω L) = frobNorm (golfingResidual U V q Ω L) := by
      have hsq :
          frobNorm (-golfingResidual U V q Ω L) ^ 2 = frobNorm (golfingResidual U V q Ω L) ^ 2 := by
        simp [frobNorm_sq]
      exact (sq_eq_sq₀ (frobNorm_nonneg _) (frobNorm_nonneg _)).mp hsq
    have hind : ∀ k ≤ L,
        frobNorm (golfingResidual U V q Ω k) ≤
          ρ ^ k * frobNorm (golfingResidual U V q Ω 0) := by
      intro k
      induction k with
      | zero =>
        intro _
        simp
      | succ k ih =>
        intro hk
        calc frobNorm (golfingResidual U V q Ω (k + 1))
            ≤ ρ * frobNorm (golfingResidual U V q Ω k) := hstep_tan k hk
          _ ≤ ρ * (ρ ^ k * frobNorm (golfingResidual U V q Ω 0)) :=
              mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hk)) hρ
          _ = ρ ^ (k + 1) * frobNorm (golfingResidual U V q Ω 0) := by ring
    have htrace : ((U * Vᵀ)ᵀ * (U * Vᵀ)).trace = (Fintype.card R : ℝ) := by
      rw [Matrix.transpose_mul, Matrix.transpose_transpose]
      calc (V * Uᵀ * (U * Vᵀ)).trace
          = (V * (Uᵀ * U) * Vᵀ).trace := by simp [Matrix.mul_assoc]
        _ = (V * Vᵀ).trace := by rw [hU, Matrix.mul_one]
        _ = (Vᵀ * V).trace := Matrix.trace_mul_comm V Vᵀ
        _ = (Fintype.card R : ℝ) := by rw [hV, Matrix.trace_one]
    have hfrob_uv : frobNorm (U * Vᵀ) = Real.sqrt (Fintype.card R) := by
      rw [← Real.sqrt_sq (frobNorm_nonneg (U * Vᵀ)), frobNorm_sq, htrace]
    rw [hsub, hneg]
    simpa [golfingResidual, hfrob_uv] using hind L le_rfl
  · exact (normalProj_golfingCert_opNorm_le U V q Ω L).trans
      (Finset.sum_le_sum fun ℓ hℓ => hstep_norm ℓ (Finset.mem_range.mp hℓ))

/-- Unconditional existence of a contracting golfing mask whenever the incoherence-weighted
variance bound is strictly below `1`. -/
theorem exists_golfingStep_contraction
    {n₁ n₂ r : ℕ} {U : Matrix (Fin n₁) (Fin r) ℝ} {σ : Fin r → ℝ}
    {V : Matrix (Fin n₂) (Fin r) ℝ} {M : Matrix (Fin n₁) (Fin n₂) ℝ} {μ₀ q ρ : ℝ}
    (hsvd : Matrix.IsPosCompactSVD U σ V M) (hμ : M.HasSubspaceCoherence r μ₀)
    (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) (hq0 : 0 < q) (hq1 : q ≤ 1) (hρ : 0 < ρ)
    (hvar : (1 - q) / (q * ρ ^ 2) * (μ₀ * r / n₁ + μ₀ * r / n₂) < 1)
    (W : Matrix (Fin n₁) (Fin n₂) ℝ) (hW : W ≠ 0) :
    ∃ ω : MaskSpace (Fin n₁) (Fin n₂),
      frobNorm (tangentProj U V (W - samplingOp q (maskSet ω) W)) < ρ * frobNorm W := by
  by_contra h
  push Not at h
  have hneg : ∀ A : Matrix (Fin n₁) (Fin n₂) ℝ, frobNorm (-A) = frobNorm A := by
    intro A
    have hsq : frobNorm (-A) ^ 2 = frobNorm A ^ 2 := by
      rw [frobNorm_sq, frobNorm_sq]
      simp
    nlinarith [frobNorm_nonneg (-A), frobNorm_nonneg A]
  have hE : ∀ ω : MaskSpace (Fin n₁) (Fin n₂),
      ω ∈ {ω | ρ * frobNorm W ≤
        frobNorm (tangentProj U V (samplingOp q (maskSet ω) W - W))} := by
    intro ω
    have htan : tangentProj U V (W - samplingOp q (maskSet ω) W) =
        -tangentProj U V (samplingOp q (maskSet ω) W - W) := by
      simp only [tangentProj, Matrix.mul_sub, Matrix.sub_mul, neg_sub]
      abel
    have hω := h ω
    rw [htan, hneg] at hω
    exact hω
  have hprob_eq : bernoulliProb q
      {ω | ρ * frobNorm W ≤
        frobNorm (tangentProj U V (samplingOp q (maskSet ω) W - W))} = 1 := by
    simp only [bernoulliProb, bernoulliExpect, hE, ↓reduceIte, mul_one]
    exact sum_bernoulliWeight_eq_one q
  have hprob_le :=
    bernoulliProb_tangentProj_contraction hsvd hμ hn₁ hn₂ hq0 hq1 hρ W hW
  linarith

/-- Sample-complexity golfing contraction bound: under `m ≥ 16 μ₀ n r (log n)²` with
`n = max n₁ n₂`, `1 ≤ L ≤ log n`, and per-step probability `q = m / (L n₁ n₂) ≤ 1`,
each golfing step fails `1/2`-contraction with probability at most `1 / (2 L)`. -/
theorem golfing_sample_complexity_contraction
    {n₁ n₂ r L : ℕ} {U : Matrix (Fin n₁) (Fin r) ℝ} {σ : Fin r → ℝ}
    {V : Matrix (Fin n₂) (Fin r) ℝ} {M : Matrix (Fin n₁) (Fin n₂) ℝ} {μ₀ m : ℝ}
    (hsvd : Matrix.IsPosCompactSVD U σ V M) (hμ : M.HasSubspaceCoherence r μ₀)
    (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) (hr : 1 ≤ r) (hμ0 : 0 < μ₀)
    (hL1 : 1 ≤ L) (hL_log : (L : ℝ) ≤ Real.log ((max n₁ n₂ : ℕ) : ℝ))
    (hm : 16 * μ₀ * ((max n₁ n₂ : ℕ) : ℝ) * (r : ℝ) *
      (Real.log ((max n₁ n₂ : ℕ) : ℝ)) ^ 2 ≤ m)
    (hq1 : m / ((L : ℝ) * (n₁ : ℝ) * (n₂ : ℝ)) ≤ 1)
    (W : Matrix (Fin n₁) (Fin n₂) ℝ) (hW : W ≠ 0) :
    bernoulliProb (m / ((L : ℝ) * (n₁ : ℝ) * (n₂ : ℝ)))
      {ω | (1 / 2 : ℝ) * frobNorm W ≤
        frobNorm (tangentProj U V
          (samplingOp (m / ((L : ℝ) * (n₁ : ℝ) * (n₂ : ℝ))) (maskSet ω) W - W))} ≤
      1 / (2 * (L : ℝ)) := by
  have hn₁_pos : (0 : ℝ) < (n₁ : ℝ) := by exact_mod_cast (by omega : 0 < n₁)
  have hn₂_pos : (0 : ℝ) < (n₂ : ℝ) := by exact_mod_cast (by omega : 0 < n₂)
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hmax_ge₁ : (n₁ : ℝ) ≤ ((max n₁ n₂ : ℕ) : ℝ) := by exact_mod_cast le_max_left n₁ n₂
  have hmax_ge₂ : (n₂ : ℝ) ≤ ((max n₁ n₂ : ℕ) : ℝ) := by exact_mod_cast le_max_right n₁ n₂
  have hmax_pos : (0 : ℝ) < ((max n₁ n₂ : ℕ) : ℝ) := lt_of_lt_of_le hn₁_pos hmax_ge₁
  have hlog_pos : 0 < Real.log ((max n₁ n₂ : ℕ) : ℝ) := lt_of_lt_of_le hL_pos hL_log
  have hm_pos : 0 < m := lt_of_lt_of_le (by positivity) hm
  set q : ℝ := m / ((L : ℝ) * (n₁ : ℝ) * (n₂ : ℝ))
  have hq0 : 0 < q := by positivity
  refine le_trans
    (bernoulliProb_tangentProj_contraction hsvd hμ hn₁ hn₂ hq0 hq1 (by norm_num) W hW) ?_
  have hL_sq : (L : ℝ) ^ 2 ≤ (Real.log ((max n₁ n₂ : ℕ) : ℝ)) ^ 2 := by
    nlinarith
  have hm_bound : 16 * μ₀ * ((max n₁ n₂ : ℕ) : ℝ) * (r : ℝ) * (L : ℝ) ^ 2 ≤ m := by
    have hmul : 16 * μ₀ * ((max n₁ n₂ : ℕ) : ℝ) * (r : ℝ) * (L : ℝ) ^ 2 ≤
        16 * μ₀ * ((max n₁ n₂ : ℕ) : ℝ) * (r : ℝ) * (Real.log ((max n₁ n₂ : ℕ) : ℝ)) ^ 2 := by
      gcongr
    exact le_trans hmul hm
  have hstep1 :
      (1 - q) / (q * (1 / 2 : ℝ) ^ 2) * (μ₀ * (r : ℝ) / (n₁ : ℝ) + μ₀ * (r : ℝ) / (n₂ : ℝ)) ≤
      1 / (q * (1 / 2 : ℝ) ^ 2) * (μ₀ * (r : ℝ) / (n₁ : ℝ) + μ₀ * (r : ℝ) / (n₂ : ℝ)) := by
    have hnonneg : 0 ≤ μ₀ * (r : ℝ) / (n₁ : ℝ) + μ₀ * (r : ℝ) / (n₂ : ℝ) := by positivity
    have h1q : 1 - q ≤ 1 := by linarith
    gcongr
  refine le_trans hstep1 ?_
  have hsum : 1 / (q * (1 / 2 : ℝ) ^ 2) * (μ₀ * (r : ℝ) / (n₁ : ℝ) + μ₀ * (r : ℝ) / (n₂ : ℝ)) =
      4 * (L : ℝ) * μ₀ * (r : ℝ) * ((n₁ : ℝ) + (n₂ : ℝ)) / m := by
    simp only [q]
    field_simp
    ring
  rw [hsum, div_le_div_iff₀ hm_pos (by positivity)]
  nlinarith [mul_nonneg (show 0 ≤ 8 * (L : ℝ) ^ 2 * μ₀ * (r : ℝ) by positivity)
    (show 0 ≤ 2 * ((max n₁ n₂ : ℕ) : ℝ) - ((n₁ : ℝ) + (n₂ : ℝ)) by linarith)]

end PaperLib.Optimization.Convex.CandesRechtFdn.SamplingConcentration
