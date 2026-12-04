module

public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import PaperLib.InformationTheory.Entropy.Tsallis
public import PaperLib.Optimization.GameTheory.ZeroSum
public import PaperLib.Probability.MarkovGame.Basic

/-!
# Coupled Regularized Markov Games, Softmax Policies, and Weighted Nikaido–Isoda Gap

This module extends the finite-state discounted zero-sum Markov game framework of
`PaperLib.Probability.MarkovGame.Basic` with coupled state-dependent regularizers, initial-state
weighted value functions and visitation distributions, asymmetric Shannon entropy regularization
(built on `InformationTheory.finiteShannonEntropy` from
`PaperLib.InformationTheory.Entropy.Tsallis`), tabular softmax policy parameterizations, and
the initial-distribution weighted Nikaido–Isoda gap. All results are proved under standard Lean
axioms.

## Main declarations

* Coupled regularizers and Bellman operators: `ProbabilityTheory.mgCoupledRegTerm`,
  `ProbabilityTheory.mgCoupledRegPolicyValue`,
  `ProbabilityTheory.mgCoupledRegPolicyValue_eq_mgRegPolicyValue`,
  `ProbabilityTheory.mgCoupledRegPolicyValue_bellman_eq`,
  `ProbabilityTheory.mgCoupledRegPolicyValue_eq_tsum`,
  `ProbabilityTheory.mgCoupledRegPolicyValue_sub_eq`, `ProbabilityTheory.mgPolicyBellmanOp`,
  `ProbabilityTheory.mgCoupledPolicyBellmanOp`,
  `ProbabilityTheory.mgCoupledPolicyBellmanOp_eq_add_mulVec`,
  `ProbabilityTheory.mgCoupledRegPolicyValue_isFixedPt`,
  `ProbabilityTheory.eq_mgCoupledRegPolicyValue_of_fixedPt`, `ProbabilityTheory.mgBellmanOptOp`,
  `ProbabilityTheory.mgSoftBellmanOptOp`.
* Initial-distribution weighting and visitation laws: `ProbabilityTheory.mgWeightedValue`,
  `ProbabilityTheory.mgInitVisitationDist`, `ProbabilityTheory.isProbDist_mgInitVisitationDist`,
  `ProbabilityTheory.one_sub_mul_le_mgInitVisitationDist`,
  `ProbabilityTheory.mgInitVisitationDist_pos`,
  `ProbabilityTheory.mgWeightedValue_mgCoupledRegPolicyValue_eq_visitation`.
* Asymmetric Shannon entropy regularization: `ProbabilityTheory.mgEntropyReg`,
  `ProbabilityTheory.mgEntropyReg_eq_sum_mul_log`,
  `ProbabilityTheory.mgCoupledRegPolicyValue_mgEntropyReg_eq_mgRegPolicyValue`.
* Tabular softmax policy matrices: `ProbabilityTheory.softmaxPolicyMatrix`,
  `ProbabilityTheory.isStochasticMatrix_softmaxPolicyMatrix`,
  `ProbabilityTheory.softmaxPolicyMatrix_pos`, `ProbabilityTheory.softmaxPolicyMatrix_le_one`,
  `ProbabilityTheory.log_softmaxPolicyMatrix`,
  `ProbabilityTheory.softmaxPolicyMatrix_add_stateConst`,
  `ProbabilityTheory.softmaxPolicyMatrix_eq_iff`,
  `ProbabilityTheory.softmaxPolicyMatrix_log_of_pos`.
* Weighted best responses and Nikaido–Isoda gap: `ProbabilityTheory.mgBestRespMaxVal`,
  `ProbabilityTheory.mgBestRespMinVal`, `ProbabilityTheory.mgWeightedNIGap`,
  `ProbabilityTheory.mgWeightedNIGap_nonneg`, `ProbabilityTheory.mgWeightedNIGap_eq_zero_iff`.
* Non-degenerate witnesses: `ProbabilityTheory.exists_fin2_entropy_saddle_witness`,
  `ProbabilityTheory.exists_fin2_niGap_pos_and_entropy_strict`.
-/

public section

namespace ProbabilityTheory

/-! ### 1. Coupled state-dependent regularizers and Bellman operators -/

section CoupledRegularizers

open Finset Matrix

variable {S A B : Type*}

/-- State-dependent coupled regularizer vector $h_{x, y}(s) = h(s, x_s, y_s)$. -/
def mgCoupledRegTerm (h : S → (A → ℝ) → (B → ℝ) → ℝ)
    (x : Matrix S A ℝ) (y : Matrix S B ℝ) (s : S) : ℝ :=
  h s (x s) (y s)

/-- Unapplied definitional equation for `mgCoupledRegTerm`. -/
lemma mgCoupledRegTerm_def (h : S → (A → ℝ) → (B → ℝ) → ℝ)
    (x : Matrix S A ℝ) (y : Matrix S B ℝ) :
    mgCoupledRegTerm h x y = fun s ↦ h s (x s) (y s) := by rfl

/-- Pointwise evaluation of `mgCoupledRegTerm`. -/
@[simp, grind =]
lemma mgCoupledRegTerm_apply (h : S → (A → ℝ) → (B → ℝ) → ℝ)
    (x : Matrix S A ℝ) (y : Matrix S B ℝ) (s : S) :
    mgCoupledRegTerm h x y s = h s (x s) (y s) := by rfl

/-- Infinite-horizon discounted policy value under a coupled state-dependent regularizer:
$V_h^{x, y} = (1 - \gamma P_{x, y})^{-1} *_{\mathrm{v}} (r_{x, y} + h_{x, y})$. -/
noncomputable def mgCoupledRegPolicyValue [Fintype S] [DecidableEq S] [Fintype A] [Fintype B]
    (P : S → A → B → S → ℝ) (r : S → A → B → ℝ) (h : S → (A → ℝ) → (B → ℝ) → ℝ) (γ : ℝ)
    (x : Matrix S A ℝ) (y : Matrix S B ℝ) : S → ℝ :=
  (1 - γ • mgPolicyTransitionMatrix P x y)⁻¹ *ᵥ (mgPolicyCost r x y + mgCoupledRegTerm h x y)

/-- Definitional equation for `mgCoupledRegPolicyValue`. -/
lemma mgCoupledRegPolicyValue_def [Fintype S] [DecidableEq S] [Fintype A] [Fintype B]
    (P : S → A → B → S → ℝ) (r : S → A → B → ℝ) (h : S → (A → ℝ) → (B → ℝ) → ℝ) (γ : ℝ)
    (x : Matrix S A ℝ) (y : Matrix S B ℝ) :
    mgCoupledRegPolicyValue P r h γ x y =
      (1 - γ • mgPolicyTransitionMatrix P x y)⁻¹ *ᵥ
        (mgPolicyCost r x y + mgCoupledRegTerm h x y) := by rfl

/-- When the coupled regularizer separates as $h(s, p, q) = \tau\,(w_A(p) - w_B(q))$, the coupled
policy value coincides with `mgRegPolicyValue`. -/
theorem mgCoupledRegPolicyValue_eq_mgRegPolicyValue [Fintype S] [DecidableEq S] [Fintype A]
    [Fintype B] (P : S → A → B → S → ℝ) (r : S → A → B → ℝ)
    (h : S → (A → ℝ) → (B → ℝ) → ℝ) (wA : (A → ℝ) → ℝ) (wB : (B → ℝ) → ℝ) (γ τ : ℝ)
    (x : Matrix S A ℝ) (y : Matrix S B ℝ)
    (hh : ∀ s p q, h s p q = τ * (wA p - wB q)) :
    mgCoupledRegPolicyValue P r h γ x y = mgRegPolicyValue P r wA wB γ τ x y := by
  rw [mgCoupledRegPolicyValue_def, mgRegPolicyValue_def]
  congr 1
  ext s
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mgCoupledRegTerm_apply, mgRegTerm_apply, hh]

/-- Bellman policy evaluation equation for `mgCoupledRegPolicyValue`. -/
theorem mgCoupledRegPolicyValue_bellman_eq [Fintype S] [DecidableEq S] [Fintype A] [Fintype B]
    {P : S → A → B → S → ℝ} (hP : IsMarkovGameKernel P) (r : S → A → B → ℝ)
    (h : S → (A → ℝ) → (B → ℝ) → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {x : Matrix S A ℝ} {y : Matrix S B ℝ} (hx : IsStochasticMatrix x)
    (hy : IsStochasticMatrix y) (s : S) :
    mgCoupledRegPolicyValue P r h γ x y s =
      mgPolicyCost r x y s + h s (x s) (y s) +
        γ * ∑ s', mgPolicyTransitionMatrix P x y s s' *
          mgCoupledRegPolicyValue P r h γ x y s' := by
  have hM := isStochasticMatrix_mgPolicyTransitionMatrix hP hx hy
  have hdet :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_sub_smul_of_isStochasticMatrix hM hγ₀ hγ₁)
  have hmul : (1 - γ • mgPolicyTransitionMatrix P x y) *ᵥ mgCoupledRegPolicyValue P r h γ x y =
      mgPolicyCost r x y + mgCoupledRegTerm h x y := by
    rw [mgCoupledRegPolicyValue_def, mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, one_mulVec]
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec] at hmul
  have hs := congr_fun hmul s
  simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, mulVec, dotProduct,
    mgCoupledRegTerm_apply] at hs
  linarith

/-- Discounted infinite-horizon Neumann-series representation of `mgCoupledRegPolicyValue`. -/
theorem mgCoupledRegPolicyValue_eq_tsum [Fintype S] [DecidableEq S] [Fintype A] [Fintype B]
    {P : S → A → B → S → ℝ} (hP : IsMarkovGameKernel P) (r : S → A → B → ℝ)
    (h : S → (A → ℝ) → (B → ℝ) → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {x : Matrix S A ℝ} {y : Matrix S B ℝ} (hx : IsStochasticMatrix x)
    (hy : IsStochasticMatrix y) (s : S) :
    mgCoupledRegPolicyValue P r h γ x y s =
      ∑' t : ℕ, γ ^ t *
        (((mgPolicyTransitionMatrix P x y) ^ t) *ᵥ
          (mgPolicyCost r x y + mgCoupledRegTerm h x y)) s :=
  one_sub_smul_inv_mulVec_eq_tsum (isStochasticMatrix_mgPolicyTransitionMatrix hP hx hy) hγ₀ hγ₁ _ s

private lemma mgCoupledRegPolicyValue_sub_vec_eq [Fintype S] [DecidableEq S] [Fintype A]
    [Fintype B] {P : S → A → B → S → ℝ} (hP : IsMarkovGameKernel P) (r : S → A → B → ℝ)
    (h : S → (A → ℝ) → (B → ℝ) → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {x' : Matrix S A ℝ} {y' : Matrix S B ℝ} (hx' : IsStochasticMatrix x')
    (hy' : IsStochasticMatrix y') (v : S → ℝ) :
    mgCoupledRegPolicyValue P r h γ x' y' - v =
      (1 - γ • mgPolicyTransitionMatrix P x' y')⁻¹ *ᵥ
        (mgPolicyCost r x' y' + mgCoupledRegTerm h x' y' +
          γ • (mgPolicyTransitionMatrix P x' y' *ᵥ v) - v) := by
  let M' := mgPolicyTransitionMatrix P x' y'
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp
    (isUnit_one_sub_smul_of_isStochasticMatrix
      (isStochasticMatrix_mgPolicyTransitionMatrix hP hx' hy') hγ₀ hγ₁)
  have hv : (1 - γ • M')⁻¹ *ᵥ ((1 - γ • M') *ᵥ v) = v := by
    rw [mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, one_mulVec]
  have hsub : mgPolicyCost r x' y' + mgCoupledRegTerm h x' y' + γ • (M' *ᵥ v) - v =
      (mgPolicyCost r x' y' + mgCoupledRegTerm h x' y') - (1 - γ • M') *ᵥ v := by
    ext s
    simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.add_apply,
      Pi.sub_apply, Pi.smul_apply]
    ring
  rw [hsub, mulVec_sub, hv, mgCoupledRegPolicyValue_def]

/-- **Performance Difference Lemma** (resolvent form) for coupled regularized policy values. -/
theorem mgCoupledRegPolicyValue_sub_eq [Fintype S] [DecidableEq S] [Fintype A] [Fintype B]
    {P : S → A → B → S → ℝ} (hP : IsMarkovGameKernel P) (r : S → A → B → ℝ)
    (h : S → (A → ℝ) → (B → ℝ) → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (x : Matrix S A ℝ) (y : Matrix S B ℝ) {x' : Matrix S A ℝ} {y' : Matrix S B ℝ}
    (hx' : IsStochasticMatrix x') (hy' : IsStochasticMatrix y') :
    mgCoupledRegPolicyValue P r h γ x' y' - mgCoupledRegPolicyValue P r h γ x y =
      (1 - γ • mgPolicyTransitionMatrix P x' y')⁻¹ *ᵥ
        (mgPolicyCost r x' y' + mgCoupledRegTerm h x' y' +
          γ • (mgPolicyTransitionMatrix P x' y' *ᵥ mgCoupledRegPolicyValue P r h γ x y) -
          mgCoupledRegPolicyValue P r h γ x y) :=
  mgCoupledRegPolicyValue_sub_vec_eq hP r h hγ₀ hγ₁ hx' hy' (mgCoupledRegPolicyValue P r h γ x y)

/-- Unregularized policy Bellman evaluation operator
$(\mathcal{T}^{x, y} v)(s) = \sum_{a, b} x(s, a)\, Q_v(s)(a, b)\, y(s, b)$. -/
def mgPolicyBellmanOp [Fintype S] [Fintype A] [Fintype B]
    (P : S → A → B → S → ℝ) (r : S → A → B → ℝ) (γ : ℝ)
    (x : Matrix S A ℝ) (y : Matrix S B ℝ) (v : S → ℝ) (s : S) : ℝ :=
  ∑ a, ∑ b, x s a * mgQValue P r γ v s a b * y s b

/-- Unapplied definitional equation for `mgPolicyBellmanOp`. -/
lemma mgPolicyBellmanOp_def [Fintype S] [Fintype A] [Fintype B]
    (P : S → A → B → S → ℝ) (r : S → A → B → ℝ) (γ : ℝ)
    (x : Matrix S A ℝ) (y : Matrix S B ℝ) (v : S → ℝ) :
    mgPolicyBellmanOp P r γ x y v =
      fun s ↦ ∑ a, ∑ b, x s a * mgQValue P r γ v s a b * y s b := by rfl

/-- Pointwise evaluation of `mgPolicyBellmanOp`. -/
@[simp, grind =]
lemma mgPolicyBellmanOp_apply [Fintype S] [Fintype A] [Fintype B]
    (P : S → A → B → S → ℝ) (r : S → A → B → ℝ) (γ : ℝ)
    (x : Matrix S A ℝ) (y : Matrix S B ℝ) (v : S → ℝ) (s : S) :
    mgPolicyBellmanOp P r γ x y v s =
      ∑ a, ∑ b, x s a * mgQValue P r γ v s a b * y s b := by rfl

/-- Coupled regularized policy Bellman evaluation operator
$(\mathcal{T}_h^{x, y} v)(s) = (\mathcal{T}^{x, y} v)(s) + h(s, x_s, y_s)$. -/
def mgCoupledPolicyBellmanOp [Fintype S] [Fintype A] [Fintype B]
    (P : S → A → B → S → ℝ) (r : S → A → B → ℝ) (h : S → (A → ℝ) → (B → ℝ) → ℝ) (γ : ℝ)
    (x : Matrix S A ℝ) (y : Matrix S B ℝ) (v : S → ℝ) (s : S) : ℝ :=
  mgPolicyBellmanOp P r γ x y v s + h s (x s) (y s)

/-- Unapplied definitional equation for `mgCoupledPolicyBellmanOp`. -/
lemma mgCoupledPolicyBellmanOp_def [Fintype S] [Fintype A] [Fintype B]
    (P : S → A → B → S → ℝ) (r : S → A → B → ℝ) (h : S → (A → ℝ) → (B → ℝ) → ℝ) (γ : ℝ)
    (x : Matrix S A ℝ) (y : Matrix S B ℝ) (v : S → ℝ) :
    mgCoupledPolicyBellmanOp P r h γ x y v =
      fun s ↦ mgPolicyBellmanOp P r γ x y v s + h s (x s) (y s) := by rfl

/-- Pointwise evaluation of `mgCoupledPolicyBellmanOp`. -/
@[simp, grind =]
lemma mgCoupledPolicyBellmanOp_apply [Fintype S] [Fintype A] [Fintype B]
    (P : S → A → B → S → ℝ) (r : S → A → B → ℝ) (h : S → (A → ℝ) → (B → ℝ) → ℝ) (γ : ℝ)
    (x : Matrix S A ℝ) (y : Matrix S B ℝ) (v : S → ℝ) (s : S) :
    mgCoupledPolicyBellmanOp P r h γ x y v s =
      mgPolicyBellmanOp P r γ x y v s + h s (x s) (y s) := by rfl

/-- Expansion of `mgCoupledPolicyBellmanOp` into induced stage cost, coupled regularizer, and
discounted expected continuation value. -/
theorem mgCoupledPolicyBellmanOp_eq_add_mulVec [Fintype S] [Fintype A] [Fintype B]
    (P : S → A → B → S → ℝ) (r : S → A → B → ℝ) (h : S → (A → ℝ) → (B → ℝ) → ℝ) (γ : ℝ)
    (x : Matrix S A ℝ) (y : Matrix S B ℝ) (v : S → ℝ) (s : S) :
    mgCoupledPolicyBellmanOp P r h γ x y v s =
      mgPolicyCost r x y s + h s (x s) (y s) +
        γ * (mgPolicyTransitionMatrix P x y *ᵥ v) s := by
  have hbil : mgPolicyBellmanOp P r γ x y v s =
      mgPolicyCost r x y s + γ * (mgPolicyTransitionMatrix P x y *ᵥ v) s := by
    have hcomm : mgPolicyBellmanOp P r γ x y v s =
        ∑ a, ∑ b, x s a * y s b * mgQValue P r γ v s a b := by
      rw [mgPolicyBellmanOp_apply]
      exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring
    rw [hcomm]
    simp only [mgQValue_apply, mul_add, sum_add_distrib, mgPolicyCost_apply, mulVec, dotProduct,
      mgPolicyTransitionMatrix_apply]
    congr 1
    have h1 : ∑ a, ∑ b, x s a * y s b * (γ * ∑ s', P s a b s' * v s') =
        ∑ a, ∑ b, ∑ s', γ * (x s a * y s b * P s a b s' * v s') :=
      sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by
        rw [mul_sum, mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring
    rw [h1, (sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm, mul_sum]
    refine sum_congr rfl fun _ _ ↦ ?_
    rw [sum_mul, mul_sum]; exact sum_congr rfl fun _ _ ↦ by rw [sum_mul, mul_sum]
  rw [mgCoupledPolicyBellmanOp_apply, hbil]
  ring

/-- `mgCoupledRegPolicyValue` is a fixed point of `mgCoupledPolicyBellmanOp`. -/
theorem mgCoupledRegPolicyValue_isFixedPt [Fintype S] [DecidableEq S] [Fintype A] [Fintype B]
    {P : S → A → B → S → ℝ} (hP : IsMarkovGameKernel P) (r : S → A → B → ℝ)
    (h : S → (A → ℝ) → (B → ℝ) → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {x : Matrix S A ℝ} {y : Matrix S B ℝ} (hx : IsStochasticMatrix x)
    (hy : IsStochasticMatrix y) :
    mgCoupledPolicyBellmanOp P r h γ x y (mgCoupledRegPolicyValue P r h γ x y) =
      mgCoupledRegPolicyValue P r h γ x y := by
  ext s
  rw [mgCoupledPolicyBellmanOp_eq_add_mulVec,
    mgCoupledRegPolicyValue_bellman_eq hP r h hγ₀ hγ₁ hx hy s]
  rfl

/-- Uniqueness of the fixed point of `mgCoupledPolicyBellmanOp`. -/
theorem eq_mgCoupledRegPolicyValue_of_fixedPt [Fintype S] [DecidableEq S] [Fintype A] [Fintype B]
    {P : S → A → B → S → ℝ} (hP : IsMarkovGameKernel P) (r : S → A → B → ℝ)
    (h : S → (A → ℝ) → (B → ℝ) → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {x : Matrix S A ℝ} {y : Matrix S B ℝ} (hx : IsStochasticMatrix x)
    (hy : IsStochasticMatrix y) {v : S → ℝ}
    (hv : mgCoupledPolicyBellmanOp P r h γ x y v = v) :
    v = mgCoupledRegPolicyValue P r h γ x y := by
  have hsub := mgCoupledRegPolicyValue_sub_vec_eq hP r h hγ₀ hγ₁ hx hy v
  have hzero : mgPolicyCost r x y + mgCoupledRegTerm h x y +
      γ • (mgPolicyTransitionMatrix P x y *ᵥ v) - v = 0 := by
    ext s
    have hs := congr_fun hv s
    rw [mgCoupledPolicyBellmanOp_eq_add_mulVec] at hs
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      mgCoupledRegTerm_apply]
    linarith
  rw [hzero, mulVec_zero] at hsub
  exact (sub_eq_zero.mp hsub).symm

/-- Unregularized minimax Bellman optimality operator. -/
noncomputable def mgBellmanOptOp [Fintype S] [Fintype A] [Fintype B]
    (P : S → A → B → S → ℝ) (r : S → A → B → ℝ) (γ : ℝ) (v : S → ℝ) (s : S) : ℝ :=
  GameTheory.minimaxValue {p | IsProbDist p} {q | IsProbDist q}
    (fun p q ↦ ∑ a, ∑ b, p a * mgQValue P r γ v s a b * q b)

/-- Unapplied definitional equation for `mgBellmanOptOp`. -/
lemma mgBellmanOptOp_def [Fintype S] [Fintype A] [Fintype B]
    (P : S → A → B → S → ℝ) (r : S → A → B → ℝ) (γ : ℝ) (v : S → ℝ) :
    mgBellmanOptOp P r γ v = fun s ↦
      GameTheory.minimaxValue {p | IsProbDist p} {q | IsProbDist q}
        (fun p q ↦ ∑ a, ∑ b, p a * mgQValue P r γ v s a b * q b) := by rfl

/-- Pointwise evaluation of `mgBellmanOptOp`. -/
@[simp, grind =]
lemma mgBellmanOptOp_apply [Fintype S] [Fintype A] [Fintype B]
    (P : S → A → B → S → ℝ) (r : S → A → B → ℝ) (γ : ℝ) (v : S → ℝ) (s : S) :
    mgBellmanOptOp P r γ v s =
      GameTheory.minimaxValue {p | IsProbDist p} {q | IsProbDist q}
        (fun p q ↦ ∑ a, ∑ b, p a * mgQValue P r γ v s a b * q b) := by rfl

/-- Regularized (soft) minimax Bellman optimality operator with coupled regularizer $h$. -/
noncomputable def mgSoftBellmanOptOp [Fintype S] [Fintype A] [Fintype B]
    (P : S → A → B → S → ℝ) (r : S → A → B → ℝ) (h : S → (A → ℝ) → (B → ℝ) → ℝ) (γ : ℝ)
    (v : S → ℝ) (s : S) : ℝ :=
  GameTheory.minimaxValue {p | IsProbDist p} {q | IsProbDist q}
    (fun p q ↦ (∑ a, ∑ b, p a * mgQValue P r γ v s a b * q b) + h s p q)

/-- Unapplied definitional equation for `mgSoftBellmanOptOp`. -/
lemma mgSoftBellmanOptOp_def [Fintype S] [Fintype A] [Fintype B]
    (P : S → A → B → S → ℝ) (r : S → A → B → ℝ) (h : S → (A → ℝ) → (B → ℝ) → ℝ) (γ : ℝ)
    (v : S → ℝ) :
    mgSoftBellmanOptOp P r h γ v = fun s ↦
      GameTheory.minimaxValue {p | IsProbDist p} {q | IsProbDist q}
        (fun p q ↦ (∑ a, ∑ b, p a * mgQValue P r γ v s a b * q b) + h s p q) := by rfl

/-- Pointwise evaluation of `mgSoftBellmanOptOp`. -/
@[simp, grind =]
lemma mgSoftBellmanOptOp_apply [Fintype S] [Fintype A] [Fintype B]
    (P : S → A → B → S → ℝ) (r : S → A → B → ℝ) (h : S → (A → ℝ) → (B → ℝ) → ℝ) (γ : ℝ)
    (v : S → ℝ) (s : S) :
    mgSoftBellmanOptOp P r h γ v s =
      GameTheory.minimaxValue {p | IsProbDist p} {q | IsProbDist q}
        (fun p q ↦ (∑ a, ∑ b, p a * mgQValue P r γ v s a b * q b) + h s p q) := by rfl

end CoupledRegularizers

/-! ### 2. Initial-distribution weighted value and visitation distribution -/

section WeightedVisitation

open Finset Matrix

variable {S A B : Type*}

/-- Initial-distribution weighted value $V(\rho) = \sum_{s \in S} \rho(s)\, v(s)$. -/
def mgWeightedValue [Fintype S] (ρ : S → ℝ) (v : S → ℝ) : ℝ :=
  ∑ s, ρ s * v s

/-- Unapplied definitional equation for `mgWeightedValue`. -/
lemma mgWeightedValue_def [Fintype S] :
    mgWeightedValue = fun (ρ v : S → ℝ) ↦ ∑ s, ρ s * v s := by rfl

/-- Pointwise evaluation of `mgWeightedValue`. -/
@[simp, grind =]
lemma mgWeightedValue_apply [Fintype S] (ρ : S → ℝ) (v : S → ℝ) :
    mgWeightedValue ρ v = ∑ s, ρ s * v s := by rfl

/-- Initial-distribution discounted state visitation distribution
$d_\rho^{x, y}(s') = \sum_{s \in S} \rho(s)\, d_s^{x, y}(s')$. -/
noncomputable def mgInitVisitationDist [Fintype S] [DecidableEq S] [Fintype A] [Fintype B]
    (P : S → A → B → S → ℝ) (γ : ℝ) (ρ : S → ℝ)
    (x : Matrix S A ℝ) (y : Matrix S B ℝ) (s' : S) : ℝ :=
  ∑ s, ρ s * mgVisitationDist P γ x y s s'

/-- Unapplied definitional equation for `mgInitVisitationDist`. -/
lemma mgInitVisitationDist_def [Fintype S] [DecidableEq S] [Fintype A] [Fintype B]
    (P : S → A → B → S → ℝ) (γ : ℝ) (ρ : S → ℝ) (x : Matrix S A ℝ) (y : Matrix S B ℝ) :
    mgInitVisitationDist P γ ρ x y = fun s' ↦ ∑ s, ρ s * mgVisitationDist P γ x y s s' := by rfl

/-- Pointwise evaluation of `mgInitVisitationDist`. -/
@[simp, grind =]
lemma mgInitVisitationDist_apply [Fintype S] [DecidableEq S] [Fintype A] [Fintype B]
    (P : S → A → B → S → ℝ) (γ : ℝ) (ρ : S → ℝ)
    (x : Matrix S A ℝ) (y : Matrix S B ℝ) (s' : S) :
    mgInitVisitationDist P γ ρ x y s' = ∑ s, ρ s * mgVisitationDist P γ x y s s' := by rfl

/-- When $\rho$ is a probability distribution, the initial-distribution discounted visitation law
$d_\rho^{x, y}$ is a probability distribution on $S$. -/
theorem isProbDist_mgInitVisitationDist [Fintype S] [DecidableEq S] [Fintype A] [Fintype B]
    {P : S → A → B → S → ℝ} (hP : IsMarkovGameKernel P) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {ρ : S → ℝ} (hρ : IsProbDist ρ) {x : Matrix S A ℝ} {y : Matrix S B ℝ}
    (hx : IsStochasticMatrix x) (hy : IsStochasticMatrix y) :
    IsProbDist (mgInitVisitationDist P γ ρ x y) := by
  refine isProbDist_iff.mpr ⟨fun s' ↦ ?_, ?_⟩
  · exact sum_nonneg fun s _ ↦
      mul_nonneg (hρ.nonneg s) ((isProbDist_mgVisitationDist hP hγ₀ hγ₁ hx hy s).nonneg s')
  · simp only [mgInitVisitationDist_apply]
    rw [Finset.sum_comm]
    have hinner : ∀ s : S, ∑ s', ρ s * mgVisitationDist P γ x y s s' = ρ s := fun s ↦ by
      rw [← mul_sum, (isProbDist_mgVisitationDist hP hγ₀ hγ₁ hx hy s).sum_eq_one, mul_one]
    simp_rw [hinner]
    exact hρ.sum_eq_one

private lemma isStochasticMatrix_pow [Fintype S] [DecidableEq S] {M : Matrix S S ℝ}
    (hM : IsStochasticMatrix M) (t : ℕ) : IsStochasticMatrix (M ^ t) := by
  induction t with
  | zero => rw [pow_zero]; exact isStochasticMatrix_one
  | succ _ ih => rw [pow_succ]; exact ih.mul hM

private lemma one_le_one_sub_smul_inv_diag [Fintype S] [DecidableEq S] {M : Matrix S S ℝ}
    (hM : IsStochasticMatrix M) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (s' : S) :
    1 ≤ (1 - γ • M)⁻¹ s' s' := by
  let e : S → ℝ := Pi.single s' 1
  have he_nonneg : ∀ k : S, 0 ≤ e k := fun k ↦ by
    by_cases hk : k = s'
    · subst hk; simp [e]
    · simp [e, hk]
  have hdiag : ((1 - γ • M)⁻¹ *ᵥ e) s' = (1 - γ • M)⁻¹ s' s' := by
    simp [mulVec, dotProduct, e, Pi.single_apply]
  rw [← hdiag, one_sub_smul_inv_mulVec_eq_tsum hM hγ₀ hγ₁ e s']
  have hterm0 : (1 : ℝ) = γ ^ 0 * ((M ^ 0) *ᵥ e) s' := by
    simp [pow_zero, e]
  rw [hterm0]
  refine (summable_one_sub_smul_inv_mulVec hM hγ₀ hγ₁ e s').le_tsum 0 fun t _ ↦ ?_
  refine mul_nonneg (pow_nonneg hγ₀ t) ?_
  exact sum_nonneg fun k _ ↦ mul_nonneg ((isStochasticMatrix_pow hM t).nonneg s' k) (he_nonneg k)

/-- Lower bound $(1 - \gamma)\,\rho(s') \le d_\rho^{x, y}(s')$ on the discounted visitation
distribution. -/
theorem one_sub_mul_le_mgInitVisitationDist [Fintype S] [DecidableEq S] [Fintype A] [Fintype B]
    {P : S → A → B → S → ℝ} (hP : IsMarkovGameKernel P) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {ρ : S → ℝ} (hρ : ∀ s, 0 ≤ ρ s) {x : Matrix S A ℝ} {y : Matrix S B ℝ}
    (hx : IsStochasticMatrix x) (hy : IsStochasticMatrix y) (s' : S) :
    (1 - γ) * ρ s' ≤ mgInitVisitationDist P γ ρ x y s' := by
  have hM := isStochasticMatrix_mgPolicyTransitionMatrix hP hx hy
  have h1γ : 0 ≤ 1 - γ := sub_nonneg.mpr hγ₁.le
  have hdiag : 1 - γ ≤ mgVisitationDist P γ x y s' s' := by
    rw [mgVisitationDist_apply]
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (one_le_one_sub_smul_inv_diag hM hγ₀ hγ₁ s') h1γ
  have hsingle : ρ s' * mgVisitationDist P γ x y s' s' ≤ mgInitVisitationDist P γ ρ x y s' := by
    rw [mgInitVisitationDist_apply]
    exact single_le_sum
      (fun s _ ↦ mul_nonneg (hρ s)
        ((isProbDist_mgVisitationDist hP hγ₀ hγ₁ hx hy s).nonneg s'))
      (mem_univ s')
  calc
    (1 - γ) * ρ s' = ρ s' * (1 - γ) := mul_comm _ _
    _ ≤ ρ s' * mgVisitationDist P γ x y s' s' := mul_le_mul_of_nonneg_left hdiag (hρ s')
    _ ≤ mgInitVisitationDist P γ ρ x y s' := hsingle

/-- Strict positivity of the discounted visitation distribution at any state with positive initial
mass $\rho(s') > 0$. -/
theorem mgInitVisitationDist_pos [Fintype S] [DecidableEq S] [Fintype A] [Fintype B]
    {P : S → A → B → S → ℝ} (hP : IsMarkovGameKernel P) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {ρ : S → ℝ} (hρ : ∀ s, 0 ≤ ρ s) {x : Matrix S A ℝ} {y : Matrix S B ℝ}
    (hx : IsStochasticMatrix x) (hy : IsStochasticMatrix y) {s' : S} (hρs' : 0 < ρ s') :
    0 < mgInitVisitationDist P γ ρ x y s' :=
  (mul_pos (sub_pos.mpr hγ₁) hρs').trans_le
    (one_sub_mul_le_mgInitVisitationDist hP hγ₀ hγ₁ hρ hx hy s')

/-- Representation of the initial-distribution weighted coupled regularized policy value as a
scaled expectation under the discounted visitation distribution $d_\rho^{x, y}$. -/
theorem mgWeightedValue_mgCoupledRegPolicyValue_eq_visitation [Fintype S] [DecidableEq S]
    [Fintype A] [Fintype B] (P : S → A → B → S → ℝ) (r : S → A → B → ℝ)
    (h : S → (A → ℝ) → (B → ℝ) → ℝ) {γ : ℝ} (hγ : γ ≠ 1) (ρ : S → ℝ)
    (x : Matrix S A ℝ) (y : Matrix S B ℝ) :
    mgWeightedValue ρ (mgCoupledRegPolicyValue P r h γ x y) =
      (1 - γ)⁻¹ * ∑ s, mgInitVisitationDist P γ ρ x y s *
        (mgPolicyCost r x y s + h s (x s) (y s)) := by
  have h1γ : 1 - γ ≠ 0 := sub_ne_zero.mpr hγ.symm
  let f : S → ℝ := mgPolicyCost r x y + mgCoupledRegTerm h x y
  have hf : ∀ s, mgPolicyCost r x y s + h s (x s) (y s) = f s := fun _ ↦ rfl
  simp_rw [hf, mgInitVisitationDist_apply, sum_mul]
  rw [Finset.sum_comm]
  have hinner : ∀ s : S,
      ∑ s', ρ s * mgVisitationDist P γ x y s s' * f s' =
        (1 - γ) * (ρ s * mgCoupledRegPolicyValue P r h γ x y s) := fun s ↦ by
    have hmul : ∑ s', ρ s * mgVisitationDist P γ x y s s' * f s' =
        ρ s * ∑ s', mgVisitationDist P γ x y s s' * f s' := by
      rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring
    rw [hmul, sum_mgVisitationDist_mul, ← mgCoupledRegPolicyValue_def]
    ring
  simp_rw [hinner, ← mul_sum, ← mul_assoc, inv_mul_cancel₀ h1γ, one_mul, mgWeightedValue_apply]

end WeightedVisitation

/-! ### 3. Discrete Shannon entropy and asymmetric entropy regularizer -/

section EntropyRegularizer

open Finset

variable {S A B : Type*}

/-- Asymmetric entropy regularizer $h_{\tau_A, \tau_B}(p, q) = -\tau_A H(p) + \tau_B H(q)$ for a
min-max two-player stage game, where $H$ is `InformationTheory.finiteShannonEntropy`. -/
noncomputable def mgEntropyReg [Fintype A] [Fintype B] (τA τB : ℝ)
    (p : A → ℝ) (q : B → ℝ) : ℝ :=
  -τA * InformationTheory.finiteShannonEntropy p +
    τB * InformationTheory.finiteShannonEntropy q

/-- Unapplied definitional equation for `mgEntropyReg`. -/
lemma mgEntropyReg_def [Fintype A] [Fintype B] (τA τB : ℝ) :
    mgEntropyReg τA τB = fun (p : A → ℝ) (q : B → ℝ) ↦
      -τA * InformationTheory.finiteShannonEntropy p +
        τB * InformationTheory.finiteShannonEntropy q := by rfl

/-- Pointwise evaluation of `mgEntropyReg`. -/
@[simp, grind =]
lemma mgEntropyReg_apply [Fintype A] [Fintype B] (τA τB : ℝ) (p : A → ℝ) (q : B → ℝ) :
    mgEntropyReg τA τB p q =
      -τA * InformationTheory.finiteShannonEntropy p +
        τB * InformationTheory.finiteShannonEntropy q := by rfl

/-- Explicit negative-entropy expansion
$h_{\tau_A, \tau_B}(p, q) = \tau_A \sum_a p(a)\log p(a) - \tau_B \sum_b q(b)\log q(b)$. -/
theorem mgEntropyReg_eq_sum_mul_log [Fintype A] [Fintype B] (τA τB : ℝ)
    (p : A → ℝ) (q : B → ℝ) :
    mgEntropyReg τA τB p q =
      τA * ∑ a, p a * Real.log (p a) - τB * ∑ b, q b * Real.log (q b) := by
  simp only [mgEntropyReg_apply, InformationTheory.finiteShannonEntropy_def]
  ring

/-- Identification of the coupled entropy-regularized policy value with `mgRegPolicyValue` at
$\tau = 1$ and separable regularizers $w_A(p) = -\tau_A H(p)$ and $w_B(q) = -\tau_B H(q)$. -/
theorem mgCoupledRegPolicyValue_mgEntropyReg_eq_mgRegPolicyValue [Fintype S] [DecidableEq S]
    [Fintype A] [Fintype B] (P : S → A → B → S → ℝ) (r : S → A → B → ℝ) (γ τA τB : ℝ)
    (x : Matrix S A ℝ) (y : Matrix S B ℝ) :
    mgCoupledRegPolicyValue P r (fun _ ↦ mgEntropyReg τA τB) γ x y =
      mgRegPolicyValue P r
        (fun p ↦ -τA * InformationTheory.finiteShannonEntropy p)
        (fun q ↦ -τB * InformationTheory.finiteShannonEntropy q)
        γ 1 x y :=
  mgCoupledRegPolicyValue_eq_mgRegPolicyValue P r _ _ _ γ 1 x y fun _ p q ↦ by
    simp only [mgEntropyReg_apply]
    ring

end EntropyRegularizer

/-! ### 4. Tabular softmax policy matrix -/

section SoftmaxPolicy

open Finset Matrix

variable {S A : Type*}

/-- Tabular softmax policy matrix $\pi_\varphi(s, a) = \mathrm{softmax}(\varphi(s))(a)$. -/
noncomputable def softmaxPolicyMatrix [Fintype A] (φ : S → A → ℝ) : Matrix S A ℝ :=
  Matrix.of fun s a ↦ Finset.univ.softmax (φ s) a

/-- Unapplied definitional equation for `softmaxPolicyMatrix`. -/
lemma softmaxPolicyMatrix_def [Fintype A] (φ : S → A → ℝ) :
    softmaxPolicyMatrix φ = Matrix.of fun s a ↦ Finset.univ.softmax (φ s) a := by rfl

/-- Entrywise evaluation of `softmaxPolicyMatrix`. -/
@[simp, grind =]
lemma softmaxPolicyMatrix_apply [Fintype A] (φ : S → A → ℝ) (s : S) (a : A) :
    softmaxPolicyMatrix φ s a = Finset.univ.softmax (φ s) a := by rfl

/-- Every tabular softmax policy matrix over a nonempty finite action space is row-stochastic. -/
theorem isStochasticMatrix_softmaxPolicyMatrix [Fintype A] [Nonempty A] (φ : S → A → ℝ) :
    IsStochasticMatrix (softmaxPolicyMatrix φ) :=
  isStochasticMatrix_iff_forall_isProbDist.mpr fun s ↦ isProbDist_iff.mpr
    ⟨fun a ↦ Finset.softmax_nonneg Finset.univ (φ s) a,
      Finset.sum_softmax Finset.univ_nonempty (φ s)⟩

/-- Strict positivity of every entry of a tabular softmax policy matrix. -/
theorem softmaxPolicyMatrix_pos [Fintype A] [Nonempty A] (φ : S → A → ℝ) (s : S) (a : A) :
    0 < softmaxPolicyMatrix φ s a :=
  Finset.softmax_pos Finset.univ_nonempty (φ s) a

/-- Upper bound $\pi_\varphi(s, a) \le 1$ on every entry of a tabular softmax policy matrix. -/
theorem softmaxPolicyMatrix_le_one [Fintype A] (φ : S → A → ℝ) (s : S) (a : A) :
    softmaxPolicyMatrix φ s a ≤ 1 :=
  Finset.softmax_le_one (φ s) (mem_univ a)

/-- Logarithm of a tabular softmax policy entry in terms of `Finset.logSumExp`. -/
theorem log_softmaxPolicyMatrix [Fintype A] [Nonempty A] (φ : S → A → ℝ) (s : S) (a : A) :
    Real.log (softmaxPolicyMatrix φ s a) = φ s a - Finset.univ.logSumExp (φ s) :=
  Finset.log_softmax Finset.univ_nonempty (φ s) a

/-- Invariance of the tabular softmax policy matrix under state-dependent additive shifts of the
logits. -/
theorem softmaxPolicyMatrix_add_stateConst [Fintype A] (φ : S → A → ℝ) (c : S → ℝ) :
    softmaxPolicyMatrix (fun s a ↦ φ s a + c s) = softmaxPolicyMatrix φ := by
  ext s a
  simpa only [softmaxPolicyMatrix_apply] using
    congr_fun (Finset.softmax_add_const Finset.univ (φ s) (c s)) a

/-- Two logit tables define the same tabular softmax policy matrix if and only if they differ by a
state-dependent constant. -/
theorem softmaxPolicyMatrix_eq_iff [Fintype A] [Nonempty A] (φ₁ φ₂ : S → A → ℝ) :
    softmaxPolicyMatrix φ₁ = softmaxPolicyMatrix φ₂ ↔
      ∀ s, ∃ c : ℝ, ∀ a, φ₁ s a = φ₂ s a + c := by
  constructor
  · intro heq s
    refine ⟨Finset.univ.logSumExp (φ₁ s) - Finset.univ.logSumExp (φ₂ s), fun a ↦ ?_⟩
    have hlog : Real.log (softmaxPolicyMatrix φ₁ s a) = Real.log (softmaxPolicyMatrix φ₂ s a) :=
      congrArg Real.log (congr_fun (congr_fun heq s) a)
    rw [log_softmaxPolicyMatrix, log_softmaxPolicyMatrix] at hlog
    linarith
  · intro h
    ext s a
    obtain ⟨c, hc⟩ := h s
    have hrow : φ₁ s = fun j ↦ φ₂ s j + c := funext hc
    rw [softmaxPolicyMatrix_apply, softmaxPolicyMatrix_apply, hrow]
    exact congr_fun (Finset.softmax_add_const Finset.univ (φ₂ s) c) a

/-- Every strictly positive row-stochastic policy matrix is recovered as the tabular softmax policy
of its entrywise logarithm. -/
theorem softmaxPolicyMatrix_log_of_pos [Fintype A] {x : Matrix S A ℝ}
    (hx : IsStochasticMatrix x) (hpos : ∀ s a, 0 < x s a) :
    softmaxPolicyMatrix (fun s a ↦ Real.log (x s a)) = x := by
  ext s a
  rw [softmaxPolicyMatrix_apply, Finset.softmax_apply, Real.exp_log (hpos s a)]
  have hsum : ∑ j : A, Real.exp (Real.log (x s j)) = 1 := by
    calc
      ∑ j : A, Real.exp (Real.log (x s j)) = ∑ j : A, x s j :=
        sum_congr rfl fun j _ ↦ Real.exp_log (hpos s j)
      _ = 1 := hx.row_sum s
  rw [hsum, div_one]

end SoftmaxPolicy

/-! ### 5. Weighted best-response values and Nikaido–Isoda gap -/

section WeightedNIGap

open Finset Matrix

variable {S A B : Type*} [Fintype S] [DecidableEq S] [Fintype A] [Fintype B]

/-- Weighted maximizing best-response value
$\sup_{y' \in \Pi_B} V_h^{x, y'}(\rho)$ for a fixed minimizing policy $x$. -/
noncomputable def mgBestRespMaxVal (P : S → A → B → S → ℝ) (r : S → A → B → ℝ)
    (h : S → (A → ℝ) → (B → ℝ) → ℝ) (γ : ℝ) (ρ : S → ℝ) (x : Matrix S A ℝ) : ℝ :=
  sSup ((fun y' ↦ mgWeightedValue ρ (mgCoupledRegPolicyValue P r h γ x y')) ''
    {y' | IsStochasticMatrix y'})

/-- Definitional equation for `mgBestRespMaxVal`. -/
lemma mgBestRespMaxVal_def (P : S → A → B → S → ℝ) (r : S → A → B → ℝ)
    (h : S → (A → ℝ) → (B → ℝ) → ℝ) (γ : ℝ) (ρ : S → ℝ) (x : Matrix S A ℝ) :
    mgBestRespMaxVal P r h γ ρ x =
      sSup ((fun y' ↦ mgWeightedValue ρ (mgCoupledRegPolicyValue P r h γ x y')) ''
        {y' | IsStochasticMatrix y'}) := by rfl

/-- Weighted minimizing best-response value
$\inf_{x' \in \Pi_A} V_h^{x', y}(\rho)$ for a fixed maximizing policy $y$. -/
noncomputable def mgBestRespMinVal (P : S → A → B → S → ℝ) (r : S → A → B → ℝ)
    (h : S → (A → ℝ) → (B → ℝ) → ℝ) (γ : ℝ) (ρ : S → ℝ) (y : Matrix S B ℝ) : ℝ :=
  sInf ((fun x' ↦ mgWeightedValue ρ (mgCoupledRegPolicyValue P r h γ x' y)) ''
    {x' | IsStochasticMatrix x'})

/-- Definitional equation for `mgBestRespMinVal`. -/
lemma mgBestRespMinVal_def (P : S → A → B → S → ℝ) (r : S → A → B → ℝ)
    (h : S → (A → ℝ) → (B → ℝ) → ℝ) (γ : ℝ) (ρ : S → ℝ) (y : Matrix S B ℝ) :
    mgBestRespMinVal P r h γ ρ y =
      sInf ((fun x' ↦ mgWeightedValue ρ (mgCoupledRegPolicyValue P r h γ x' y)) ''
        {x' | IsStochasticMatrix x'}) := by rfl

/-- Initial-distribution weighted Nikaido–Isoda gap
$\mathrm{NI}_\rho(x, y) = \sup_{y' \in \Pi_B} V_h^{x, y'}(\rho) -
\inf_{x' \in \Pi_A} V_h^{x', y}(\rho)$. -/
noncomputable def mgWeightedNIGap (P : S → A → B → S → ℝ) (r : S → A → B → ℝ)
    (h : S → (A → ℝ) → (B → ℝ) → ℝ) (γ : ℝ) (ρ : S → ℝ)
    (x : Matrix S A ℝ) (y : Matrix S B ℝ) : ℝ :=
  mgBestRespMaxVal P r h γ ρ x - mgBestRespMinVal P r h γ ρ y

/-- Definitional equation for `mgWeightedNIGap`. -/
lemma mgWeightedNIGap_def (P : S → A → B → S → ℝ) (r : S → A → B → ℝ)
    (h : S → (A → ℝ) → (B → ℝ) → ℝ) (γ : ℝ) (ρ : S → ℝ)
    (x : Matrix S A ℝ) (y : Matrix S B ℝ) :
    mgWeightedNIGap P r h γ ρ x y =
      mgBestRespMaxVal P r h γ ρ x - mgBestRespMinVal P r h γ ρ y := by rfl

private lemma abs_mgWeightedValue_le {P : S → A → B → S → ℝ} (hP : IsMarkovGameKernel P)
    (r : S → A → B → ℝ) {h : S → (A → ℝ) → (B → ℝ) → ℝ} {Ch : ℝ}
    (hh : ∀ s p q, IsProbDist p → IsProbDist q → |h s p q| ≤ Ch)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {ρ : S → ℝ} (hρ : IsProbDist ρ)
    {x : Matrix S A ℝ} {y : Matrix S B ℝ} (hx : IsStochasticMatrix x)
    (hy : IsStochasticMatrix y) :
    |mgWeightedValue ρ (mgCoupledRegPolicyValue P r h γ x y)| ≤
      ((∑ s, ∑ a, ∑ b, |r s a b|) + max 0 Ch) / (1 - γ) := by
  let Cr : ℝ := ∑ s, ∑ a, ∑ b, |r s a b|
  let Bnd : ℝ := Cr + max 0 Ch
  have hCr : ∀ s a b, |r s a b| ≤ Cr := fun s a b ↦
    (single_le_sum (fun b' _ ↦ abs_nonneg (r s a b')) (mem_univ b)).trans
      ((single_le_sum (fun a' _ ↦ sum_nonneg fun b' _ ↦ abs_nonneg (r s a' b'))
        (mem_univ a)).trans
        (single_le_sum (fun s' _ ↦ sum_nonneg fun a' _ ↦
          sum_nonneg fun b' _ ↦ abs_nonneg (r s' a' b')) (mem_univ s)))
  have hBnd_nonneg : 0 ≤ Bnd :=
    add_nonneg (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ abs_nonneg _)
      (le_max_left 0 Ch)
  have hstage : ‖mgPolicyCost r x y + mgCoupledRegTerm h x y‖ ≤ Bnd := by
    rw [pi_norm_le_iff_of_nonneg hBnd_nonneg]
    intro s
    rw [Real.norm_eq_abs, Pi.add_apply, mgCoupledRegTerm_apply]
    exact (abs_add_le _ _).trans (add_le_add (abs_mgPolicyCost_le hx hy hCr s)
      ((hh s (x s) (y s) (hx.isProbDist s) (hy.isProbDist s)).trans (le_max_right 0 Ch)))
  have hval : ‖mgCoupledRegPolicyValue P r h γ x y‖ ≤ Bnd / (1 - γ) := by
    rw [mgCoupledRegPolicyValue_def]
    exact (norm_one_sub_smul_inv_mulVec_le
      (isStochasticMatrix_mgPolicyTransitionMatrix hP hx hy) hγ₀ hγ₁ _).trans
      (div_le_div_of_nonneg_right hstage (sub_nonneg.mpr hγ₁.le))
  rw [mgWeightedValue_apply]
  calc
    |∑ s, ρ s * mgCoupledRegPolicyValue P r h γ x y s|
        ≤ ∑ s, ρ s * |mgCoupledRegPolicyValue P r h γ x y s| :=
      (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun s _ ↦ by
        rw [abs_mul, abs_of_nonneg (hρ.nonneg s)])
    _ ≤ ∑ s, ρ s * (Bnd / (1 - γ)) := sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left
      ((Real.norm_eq_abs _ ▸ norm_le_pi_norm (mgCoupledRegPolicyValue P r h γ x y) s).trans hval)
      (hρ.nonneg s)
    _ = Bnd / (1 - γ) := by rw [← sum_mul, hρ.sum_eq_one, one_mul]

private lemma bddAbove_mgWeightedValue_row {P : S → A → B → S → ℝ} (hP : IsMarkovGameKernel P)
    (r : S → A → B → ℝ) {h : S → (A → ℝ) → (B → ℝ) → ℝ}
    (hh : ∃ Ch, ∀ s p q, IsProbDist p → IsProbDist q → |h s p q| ≤ Ch)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {ρ : S → ℝ} (hρ : IsProbDist ρ)
    {x : Matrix S A ℝ} (hx : IsStochasticMatrix x) :
    BddAbove ((fun y' ↦ mgWeightedValue ρ (mgCoupledRegPolicyValue P r h γ x y')) ''
      {y' | IsStochasticMatrix y'}) := by
  obtain ⟨Ch, hCh⟩ := hh
  refine ⟨((∑ s, ∑ a, ∑ b, |r s a b|) + max 0 Ch) / (1 - γ), ?_⟩
  rintro _ ⟨y', hy', rfl⟩
  exact (le_abs_self _).trans (abs_mgWeightedValue_le hP r hCh hγ₀ hγ₁ hρ hx hy')

private lemma bddBelow_mgWeightedValue_col {P : S → A → B → S → ℝ} (hP : IsMarkovGameKernel P)
    (r : S → A → B → ℝ) {h : S → (A → ℝ) → (B → ℝ) → ℝ}
    (hh : ∃ Ch, ∀ s p q, IsProbDist p → IsProbDist q → |h s p q| ≤ Ch)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {ρ : S → ℝ} (hρ : IsProbDist ρ)
    {y : Matrix S B ℝ} (hy : IsStochasticMatrix y) :
    BddBelow ((fun x' ↦ mgWeightedValue ρ (mgCoupledRegPolicyValue P r h γ x' y)) ''
      {x' | IsStochasticMatrix x'}) := by
  obtain ⟨Ch, hCh⟩ := hh
  refine ⟨-(((∑ s, ∑ a, ∑ b, |r s a b|) + max 0 Ch) / (1 - γ)), ?_⟩
  rintro _ ⟨x', hx', rfl⟩
  exact (abs_le.mp (abs_mgWeightedValue_le hP r hCh hγ₀ hγ₁ hρ hx' hy)).1

/-- Nonnegativity $\mathrm{NI}_\rho(x, y) \ge 0$ of the weighted Nikaido–Isoda gap under a
uniformly bounded coupled regularizer. -/
theorem mgWeightedNIGap_nonneg {P : S → A → B → S → ℝ} (hP : IsMarkovGameKernel P)
    (r : S → A → B → ℝ) {h : S → (A → ℝ) → (B → ℝ) → ℝ}
    (hh : ∃ Ch, ∀ s p q, IsProbDist p → IsProbDist q → |h s p q| ≤ Ch)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {ρ : S → ℝ} (hρ : IsProbDist ρ)
    {x : Matrix S A ℝ} {y : Matrix S B ℝ} (hx : IsStochasticMatrix x)
    (hy : IsStochasticMatrix y) :
    0 ≤ mgWeightedNIGap P r h γ ρ x y := by
  rw [mgWeightedNIGap_def, mgBestRespMaxVal_def, mgBestRespMinVal_def]
  have hsup := le_csSup (bddAbove_mgWeightedValue_row hP r hh hγ₀ hγ₁ hρ hx) ⟨y, hy, rfl⟩
  have hinf := csInf_le (bddBelow_mgWeightedValue_col hP r hh hγ₀ hγ₁ hρ hy) ⟨x, hx, rfl⟩
  linarith

/-- Characterization of zero weighted Nikaido–Isoda gap as a stationary saddle point of the
initial-distribution weighted coupled regularized game. -/
theorem mgWeightedNIGap_eq_zero_iff {P : S → A → B → S → ℝ} (hP : IsMarkovGameKernel P)
    (r : S → A → B → ℝ) {h : S → (A → ℝ) → (B → ℝ) → ℝ}
    (hh : ∃ Ch, ∀ s p q, IsProbDist p → IsProbDist q → |h s p q| ≤ Ch)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {ρ : S → ℝ} (hρ : IsProbDist ρ)
    {x : Matrix S A ℝ} {y : Matrix S B ℝ} (hx : IsStochasticMatrix x)
    (hy : IsStochasticMatrix y) :
    mgWeightedNIGap P r h γ ρ x y = 0 ↔
      IsSaddlePointOn {x' | IsStochasticMatrix x'} {y' | IsStochasticMatrix y'}
        (fun x' y' ↦ mgWeightedValue ρ (mgCoupledRegPolicyValue P r h γ x' y')) x y := by
  refine ⟨fun hgap x' hx' y' hy' ↦ ?_, fun hsad ↦ le_antisymm ?_
    (mgWeightedNIGap_nonneg hP r hh hγ₀ hγ₁ hρ hx hy)⟩
  · have hsup := le_csSup (bddAbove_mgWeightedValue_row hP r hh hγ₀ hγ₁ hρ hx) ⟨y', hy', rfl⟩
    have hinf := csInf_le (bddBelow_mgWeightedValue_col hP r hh hγ₀ hγ₁ hρ hy) ⟨x', hx', rfl⟩
    rw [mgWeightedNIGap_def, mgBestRespMaxVal_def, mgBestRespMinVal_def] at hgap
    linarith
  · rw [mgWeightedNIGap_def, mgBestRespMaxVal_def, mgBestRespMinVal_def]
    have hsup : sSup ((fun y' ↦ mgWeightedValue ρ (mgCoupledRegPolicyValue P r h γ x y')) ''
          {y' | IsStochasticMatrix y'}) ≤
        mgWeightedValue ρ (mgCoupledRegPolicyValue P r h γ x y) :=
      csSup_le ⟨_, ⟨y, hy, rfl⟩⟩ (by rintro _ ⟨y', hy', rfl⟩; exact hsad x hx y' hy')
    have hinf : mgWeightedValue ρ (mgCoupledRegPolicyValue P r h γ x y) ≤
        sInf ((fun x' ↦ mgWeightedValue ρ (mgCoupledRegPolicyValue P r h γ x' y)) ''
          {x' | IsStochasticMatrix x'}) :=
      le_csInf ⟨_, ⟨x, hx, rfl⟩⟩ (by rintro _ ⟨x', hx', rfl⟩; exact hsad x' hx' y hy)
    linarith

end WeightedNIGap

/-! ### 6. Non-degenerate witnesses on `Fin 2` -/

section Witnesses

open Finset Matrix

private def fin2Kernel (s a b s' : Fin 2) : ℝ :=
  if a = b then (if s' = s then 1 else 0) else (if s' = 1 - s then 1 else 0)

private lemma isMarkovGameKernel_fin2Kernel : IsMarkovGameKernel fin2Kernel :=
  isMarkovGameKernel_iff.mpr fun a b ↦
    ⟨fun s s' ↦ by fin_cases a <;> fin_cases b <;> fin_cases s <;> fin_cases s' <;>
        simp [fin2Kernel],
      fun s ↦ by fin_cases a <;> fin_cases b <;> fin_cases s <;>
        simp [fin2Kernel]⟩

private def fin2Cost (_ a b : Fin 2) : ℝ :=
  if a = b then 1 else 0

private lemma finiteShannonEntropy_uniform_fin2 :
    InformationTheory.finiteShannonEntropy (fun _ : Fin 2 ↦ (2 : ℝ)⁻¹) = Real.log 2 := by
  simpa [one_div] using InformationTheory.finiteShannonEntropy_uniform_fin_two

private lemma bounded_mgEntropyReg_fin2 :
    ∃ Ch, ∀ (_ : Fin 2) (p q : Fin 2 → ℝ), IsProbDist p → IsProbDist q →
      |mgEntropyReg 1 1 p q| ≤ Ch := by
  refine ⟨Real.log 2, fun _ p q hp hq ↦ ?_⟩
  have hp0 : 0 ≤ InformationTheory.finiteShannonEntropy p :=
    InformationTheory.finiteShannonEntropy_nonneg hp
  have hq0 : 0 ≤ InformationTheory.finiteShannonEntropy q :=
    InformationTheory.finiteShannonEntropy_nonneg hq
  have hp1 : InformationTheory.finiteShannonEntropy p ≤ Real.log 2 := by
    simpa only [Fintype.card_fin, Nat.cast_ofNat] using
      InformationTheory.finiteShannonEntropy_le_log_card hp
  have hq1 : InformationTheory.finiteShannonEntropy q ≤ Real.log 2 := by
    simpa only [Fintype.card_fin, Nat.cast_ofNat] using
      InformationTheory.finiteShannonEntropy_le_log_card hq
  rw [mgEntropyReg_apply, abs_le]
  constructor <;> linarith

/-- Concrete non-degenerate entropy-regularized Markov game on `Fin 2` where the uniform tabular
softmax policy achieves positive initial-distribution visitation probabilities, zero coupled
entropy regularizer on the diagonal, and zero weighted Nikaido–Isoda gap. -/
theorem exists_fin2_entropy_saddle_witness :
    ∃ (P : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℝ) (r : Fin 2 → Fin 2 → Fin 2 → ℝ)
      (ρ : Fin 2 → ℝ) (xstar : Matrix (Fin 2) (Fin 2) ℝ),
      IsMarkovGameKernel P ∧ IsProbDist ρ ∧
      xstar = softmaxPolicyMatrix (fun _ _ ↦ (0 : ℝ)) ∧
      IsStochasticMatrix xstar ∧
      IsProbDist (mgInitVisitationDist P (1 / 2) ρ xstar xstar) ∧
      (∀ s, 0 < mgInitVisitationDist P (1 / 2) ρ xstar xstar s) ∧
      (∀ s, mgEntropyReg 1 1 (xstar s) (xstar s) = 0) ∧
      mgWeightedNIGap P r (fun _ ↦ mgEntropyReg 1 1) (1 / 2) ρ xstar xstar = 0 := by
  let ρ : Fin 2 → ℝ := fun _ ↦ (2 : ℝ)⁻¹
  let xstar : Matrix (Fin 2) (Fin 2) ℝ := softmaxPolicyMatrix (fun _ _ ↦ (0 : ℝ))
  have hP : IsMarkovGameKernel fin2Kernel := isMarkovGameKernel_fin2Kernel
  have hρ : IsProbDist ρ := isProbDist_iff.mpr
    ⟨fun _ ↦ by norm_num [ρ], by norm_num [ρ, Fin.sum_univ_two]⟩
  have hxstar : IsStochasticMatrix xstar := isStochasticMatrix_softmaxPolicyMatrix _
  have hxstar_eq : ∀ s a : Fin 2, xstar s a = (2 : ℝ)⁻¹ := fun s a ↦ by
    simpa [xstar, softmaxPolicyMatrix_apply] using
      Finset.softmax_const (s := (univ : Finset (Fin 2))) Finset.univ_nonempty (0 : ℝ) a
  have hγ₀ : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hγ₁ : (1 / 2 : ℝ) < 1 := by norm_num
  have hrow_xstar : ∀ s, xstar s = fun _ ↦ (2 : ℝ)⁻¹ := fun s ↦ funext (hxstar_eq s)
  have hcost_left : ∀ (y' : Matrix (Fin 2) (Fin 2) ℝ), IsStochasticMatrix y' →
      ∀ s, mgPolicyCost fin2Cost xstar y' s = 1 / 2 := fun y' hy' s ↦ by
    rw [mgPolicyCost_apply, Fin.sum_univ_two]
    simp only [Fin.sum_univ_two, hxstar_eq, fin2Cost, ↓reduceIte, Fin.zero_ne_one,
      Fin.zero_ne_one.symm, mul_one, mul_zero, add_zero, zero_add]
    have hsum := hy'.row_sum s
    rw [Fin.sum_univ_two] at hsum
    linarith
  have hcost_right : ∀ (x' : Matrix (Fin 2) (Fin 2) ℝ), IsStochasticMatrix x' →
      ∀ s, mgPolicyCost fin2Cost x' xstar s = 1 / 2 := fun x' hx' s ↦ by
    rw [mgPolicyCost_apply, Fin.sum_univ_two]
    simp only [Fin.sum_univ_two, hxstar_eq, fin2Cost, ↓reduceIte, Fin.zero_ne_one,
      Fin.zero_ne_one.symm, mul_one, mul_zero, add_zero, zero_add]
    have hsum := hx'.row_sum s
    rw [Fin.sum_univ_two] at hsum
    linarith
  have hval_le : ∀ (y' : Matrix (Fin 2) (Fin 2) ℝ), IsStochasticMatrix y' →
      ∀ s, mgCoupledRegPolicyValue fin2Kernel fin2Cost (fun _ ↦ mgEntropyReg 1 1)
        (1 / 2) xstar y' s ≤ 1 := fun y' hy' s ↦ by
    have hM := isStochasticMatrix_mgPolicyTransitionMatrix hP hxstar hy'
    have hpt : mgPolicyCost fin2Cost xstar y' +
        mgCoupledRegTerm (fun _ ↦ mgEntropyReg 1 1) xstar y' ≤ fun _ ↦ (1 / 2 : ℝ) := fun s' ↦ by
      simp only [Pi.add_apply, mgCoupledRegTerm_apply, mgEntropyReg_apply, hcost_left y' hy' s',
        hrow_xstar s', finiteShannonEntropy_uniform_fin2]
      have hq : InformationTheory.finiteShannonEntropy (y' s') ≤ Real.log 2 := by
        simpa only [Fintype.card_fin, Nat.cast_ofNat] using
          InformationTheory.finiteShannonEntropy_le_log_card (hy'.isProbDist s')
      linarith
    have hmono := one_sub_smul_inv_mulVec_mono hM hγ₀ hγ₁ hpt s
    rw [one_sub_smul_inv_mulVec_const hM hγ₀ hγ₁] at hmono
    rw [mgCoupledRegPolicyValue_def]
    linarith
  have hval_ge : ∀ (x' : Matrix (Fin 2) (Fin 2) ℝ), IsStochasticMatrix x' →
      ∀ s, 1 ≤ mgCoupledRegPolicyValue fin2Kernel fin2Cost (fun _ ↦ mgEntropyReg 1 1)
        (1 / 2) x' xstar s := fun x' hx' s ↦ by
    have hM := isStochasticMatrix_mgPolicyTransitionMatrix hP hx' hxstar
    have hpt : (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) ≤ mgPolicyCost fin2Cost x' xstar +
        mgCoupledRegTerm (fun _ ↦ mgEntropyReg 1 1) x' xstar := fun s' ↦ by
      simp only [Pi.add_apply, mgCoupledRegTerm_apply, mgEntropyReg_apply, hcost_right x' hx' s',
        hrow_xstar s', finiteShannonEntropy_uniform_fin2]
      have hp : InformationTheory.finiteShannonEntropy (x' s') ≤ Real.log 2 := by
        simpa only [Fintype.card_fin, Nat.cast_ofNat] using
          InformationTheory.finiteShannonEntropy_le_log_card (hx'.isProbDist s')
      linarith
    have hmono := one_sub_smul_inv_mulVec_mono hM hγ₀ hγ₁ hpt s
    rw [one_sub_smul_inv_mulVec_const hM hγ₀ hγ₁] at hmono
    rw [mgCoupledRegPolicyValue_def]
    linarith
  have hsad : IsSaddlePointOn {x' | IsStochasticMatrix x'} {y' | IsStochasticMatrix y'}
      (fun x' y' ↦ mgWeightedValue ρ
        (mgCoupledRegPolicyValue fin2Kernel fin2Cost (fun _ ↦ mgEntropyReg 1 1) (1 / 2) x' y'))
      xstar xstar := fun x' hx' y' hy' ↦ by
    have hl : mgWeightedValue ρ (mgCoupledRegPolicyValue fin2Kernel fin2Cost
        (fun _ ↦ mgEntropyReg 1 1) (1 / 2) xstar y') ≤ 1 := by
      rw [mgWeightedValue_apply]
      calc
        ∑ s, ρ s * mgCoupledRegPolicyValue fin2Kernel fin2Cost (fun _ ↦ mgEntropyReg 1 1)
            (1 / 2) xstar y' s ≤ ∑ s, ρ s * 1 :=
          sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left (hval_le y' hy' s) (hρ.nonneg s)
        _ = 1 := by simp [hρ.sum_eq_one]
    have hr : 1 ≤ mgWeightedValue ρ (mgCoupledRegPolicyValue fin2Kernel fin2Cost
        (fun _ ↦ mgEntropyReg 1 1) (1 / 2) x' xstar) := by
      rw [mgWeightedValue_apply]
      calc
        1 = ∑ s, ρ s * 1 := by simp [hρ.sum_eq_one]
        _ ≤ ∑ s, ρ s * mgCoupledRegPolicyValue fin2Kernel fin2Cost (fun _ ↦ mgEntropyReg 1 1)
            (1 / 2) x' xstar s :=
          sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left (hval_ge x' hx' s) (hρ.nonneg s)
    exact hl.trans hr
  refine ⟨fin2Kernel, fin2Cost, ρ, xstar, hP, hρ, rfl, hxstar,
    isProbDist_mgInitVisitationDist hP hγ₀ hγ₁ hρ hxstar hxstar,
    fun s ↦ mgInitVisitationDist_pos hP hγ₀ hγ₁ hρ.nonneg hxstar hxstar (by norm_num [ρ]),
    fun s ↦ by simp only [mgEntropyReg_apply]; ring, ?_⟩
  exact (mgWeightedNIGap_eq_zero_iff hP fin2Cost bounded_mgEntropyReg_fin2 hγ₀ hγ₁ hρ
    hxstar hxstar).mpr hsad

private def fin2Det0 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun _ a ↦ if a = 0 then 1 else 0

private def fin2Det1 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun _ a ↦ if a = 1 then 1 else 0

private lemma isStochasticMatrix_fin2Det0 : IsStochasticMatrix fin2Det0 :=
  isStochasticMatrix_iff_forall_isProbDist.mpr fun _ ↦
    isProbDist_iff.mpr ⟨fun a ↦ by fin_cases a <;> simp [fin2Det0], by simp [fin2Det0]⟩

private lemma isStochasticMatrix_fin2Det1 : IsStochasticMatrix fin2Det1 :=
  isStochasticMatrix_iff_forall_isProbDist.mpr fun _ ↦
    isProbDist_iff.mpr ⟨fun a ↦ by fin_cases a <;> simp [fin2Det1], by simp [fin2Det1]⟩

private lemma finiteShannonEntropy_fin2Det0 (s : Fin 2) :
    InformationTheory.finiteShannonEntropy (fin2Det0 s) = 0 := by
  rw [InformationTheory.finiteShannonEntropy_def, Fin.sum_univ_two]
  simp [fin2Det0]

private lemma finiteShannonEntropy_fin2Det1 (s : Fin 2) :
    InformationTheory.finiteShannonEntropy (fin2Det1 s) = 0 := by
  rw [InformationTheory.finiteShannonEntropy_def, Fin.sum_univ_two]
  simp [fin2Det1]

private lemma mgPolicyCost_fin2Det0_fin2Det0 (s : Fin 2) :
    mgPolicyCost fin2Cost fin2Det0 fin2Det0 s = 1 := by
  rw [mgPolicyCost_apply, Fin.sum_univ_two]
  simp [fin2Det0, fin2Cost]

private lemma mgPolicyCost_fin2Det1_fin2Det0 (s : Fin 2) :
    mgPolicyCost fin2Cost fin2Det1 fin2Det0 s = 0 := by
  rw [mgPolicyCost_apply, Fin.sum_univ_two]
  simp [fin2Det1, fin2Det0, fin2Cost]

private lemma mgWeightedValue_fin2Det0_fin2Det0 :
    mgWeightedValue (fun _ : Fin 2 ↦ (2 : ℝ)⁻¹)
      (mgCoupledRegPolicyValue fin2Kernel fin2Cost (fun _ ↦ mgEntropyReg 1 1)
        (1 / 2) fin2Det0 fin2Det0) = 2 := by
  have hstage : mgPolicyCost fin2Cost fin2Det0 fin2Det0 +
      mgCoupledRegTerm (fun _ ↦ mgEntropyReg 1 1) fin2Det0 fin2Det0 = fun _ ↦ (1 : ℝ) := by
    ext s
    simp only [Pi.add_apply, mgCoupledRegTerm_apply, mgEntropyReg_apply,
      mgPolicyCost_fin2Det0_fin2Det0 s, finiteShannonEntropy_fin2Det0 s]
    ring
  have hM := isStochasticMatrix_mgPolicyTransitionMatrix
    isMarkovGameKernel_fin2Kernel isStochasticMatrix_fin2Det0 isStochasticMatrix_fin2Det0
  have hV : mgCoupledRegPolicyValue fin2Kernel fin2Cost (fun _ ↦ mgEntropyReg 1 1)
      (1 / 2) fin2Det0 fin2Det0 = fun _ ↦ (2 : ℝ) := by
    rw [mgCoupledRegPolicyValue_def, hstage,
      one_sub_smul_inv_mulVec_const hM (by norm_num) (by norm_num)]
    ext s; norm_num
  rw [hV, mgWeightedValue_apply, Fin.sum_univ_two]
  norm_num

private lemma mgWeightedValue_fin2Det1_fin2Det0 :
    mgWeightedValue (fun _ : Fin 2 ↦ (2 : ℝ)⁻¹)
      (mgCoupledRegPolicyValue fin2Kernel fin2Cost (fun _ ↦ mgEntropyReg 1 1)
        (1 / 2) fin2Det1 fin2Det0) = 0 := by
  have hstage : mgPolicyCost fin2Cost fin2Det1 fin2Det0 +
      mgCoupledRegTerm (fun _ ↦ mgEntropyReg 1 1) fin2Det1 fin2Det0 = fun _ ↦ (0 : ℝ) := by
    ext s
    simp only [Pi.add_apply, mgCoupledRegTerm_apply, mgEntropyReg_apply,
      mgPolicyCost_fin2Det1_fin2Det0 s, finiteShannonEntropy_fin2Det0 s,
      finiteShannonEntropy_fin2Det1 s]
    ring
  have hM := isStochasticMatrix_mgPolicyTransitionMatrix
    isMarkovGameKernel_fin2Kernel isStochasticMatrix_fin2Det1 isStochasticMatrix_fin2Det0
  have hV : mgCoupledRegPolicyValue fin2Kernel fin2Cost (fun _ ↦ mgEntropyReg 1 1)
      (1 / 2) fin2Det1 fin2Det0 = fun _ ↦ (0 : ℝ) := by
    rw [mgCoupledRegPolicyValue_def, hstage,
      one_sub_smul_inv_mulVec_const hM (by norm_num) (by norm_num)]
    ext s; norm_num
  rw [hV, mgWeightedValue_apply, Fin.sum_univ_two]
  norm_num

/-- Concrete non-degenerate witness on `Fin 2` separating the strictly positive entropy of a
uniform softmax policy from the zero entropy of a deterministic vertex policy, and showing strict
positivity of `mgWeightedNIGap` away from equilibrium. -/
theorem exists_fin2_niGap_pos_and_entropy_strict :
    ∃ (P : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℝ) (r : Fin 2 → Fin 2 → Fin 2 → ℝ)
      (ρ : Fin 2 → ℝ) (xstar x₀ : Matrix (Fin 2) (Fin 2) ℝ),
      IsMarkovGameKernel P ∧ IsProbDist ρ ∧
      xstar = softmaxPolicyMatrix (fun _ _ ↦ (0 : ℝ)) ∧
      IsStochasticMatrix xstar ∧ IsStochasticMatrix x₀ ∧
      0 < InformationTheory.finiteShannonEntropy (xstar 0) ∧
      InformationTheory.finiteShannonEntropy (x₀ 0) = 0 ∧
      0 < mgWeightedNIGap P r (fun _ ↦ mgEntropyReg 1 1) (1 / 2) ρ x₀ x₀ := by
  let ρ : Fin 2 → ℝ := fun _ ↦ (2 : ℝ)⁻¹
  let xstar : Matrix (Fin 2) (Fin 2) ℝ := softmaxPolicyMatrix (fun _ _ ↦ (0 : ℝ))
  have hP : IsMarkovGameKernel fin2Kernel := isMarkovGameKernel_fin2Kernel
  have hρ : IsProbDist ρ := isProbDist_iff.mpr
    ⟨fun _ ↦ by norm_num [ρ], by norm_num [ρ, Fin.sum_univ_two]⟩
  have hxstar : IsStochasticMatrix xstar := isStochasticMatrix_softmaxPolicyMatrix _
  have hγ₀ : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hγ₁ : (1 / 2 : ℝ) < 1 := by norm_num
  have hxstar_ent : 0 < InformationTheory.finiteShannonEntropy (xstar 0) := by
    have hrow : xstar 0 = fun _ : Fin 2 ↦ (2 : ℝ)⁻¹ := funext fun a ↦ by
      simpa [xstar, softmaxPolicyMatrix_apply] using
        Finset.softmax_const (s := (univ : Finset (Fin 2))) Finset.univ_nonempty (0 : ℝ) a
    rw [hrow, finiteShannonEntropy_uniform_fin2]
    exact Real.log_pos (by norm_num)
  have hgap_pos :
      0 < mgWeightedNIGap fin2Kernel fin2Cost (fun _ ↦ mgEntropyReg 1 1)
        (1 / 2) ρ fin2Det0 fin2Det0 := by
    rw [mgWeightedNIGap_def, mgBestRespMaxVal_def, mgBestRespMinVal_def]
    have hsup : 2 ≤ sSup ((fun y' ↦ mgWeightedValue ρ
        (mgCoupledRegPolicyValue fin2Kernel fin2Cost (fun _ ↦ mgEntropyReg 1 1)
          (1 / 2) fin2Det0 y')) '' {y' | IsStochasticMatrix y'}) :=
      mgWeightedValue_fin2Det0_fin2Det0.symm.trans_le (le_csSup
        (bddAbove_mgWeightedValue_row hP fin2Cost bounded_mgEntropyReg_fin2 hγ₀ hγ₁ hρ
          isStochasticMatrix_fin2Det0)
        ⟨fin2Det0, isStochasticMatrix_fin2Det0, rfl⟩)
    have hinf : sInf ((fun x' ↦ mgWeightedValue ρ
        (mgCoupledRegPolicyValue fin2Kernel fin2Cost (fun _ ↦ mgEntropyReg 1 1)
          (1 / 2) x' fin2Det0)) '' {x' | IsStochasticMatrix x'}) ≤ 0 :=
      (csInf_le
        (bddBelow_mgWeightedValue_col hP fin2Cost bounded_mgEntropyReg_fin2 hγ₀ hγ₁ hρ
          isStochasticMatrix_fin2Det0)
        ⟨fin2Det1, isStochasticMatrix_fin2Det1, rfl⟩).trans_eq mgWeightedValue_fin2Det1_fin2Det0
    linarith
  exact ⟨fin2Kernel, fin2Cost, ρ, xstar, fin2Det0, hP, hρ, rfl, hxstar,
    isStochasticMatrix_fin2Det0, hxstar_ent, finiteShannonEntropy_fin2Det0 0, hgap_pos⟩

end Witnesses

end ProbabilityTheory
