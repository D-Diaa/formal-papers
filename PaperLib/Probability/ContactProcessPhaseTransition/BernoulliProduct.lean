module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Data.Fintype.BigOperators

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Finite Bernoulli Product Calculus and Logistic Margulis–Russo Differentiation

This module provides a self-contained finite Bernoulli product calculus on `I → Bool` for finite
index types `I`, together with logistic parameter trajectories for Margulis–Russo differentiation:

1. **Product weights and expectations**: `ProbabilityTheory.bernWeight`,
   `ProbabilityTheory.bernExp`, `ProbabilityTheory.bernProb`, linearity, monotonicity,
   sup-norm contraction, and finite union bounds.
2. **Marginalization and independence**: `ProbabilityTheory.bernExp_comp_inj` (pullback along
   injective index maps) and `ProbabilityTheory.bernExp_mul_of_disjoint` /
   `ProbabilityTheory.bernProb_and_of_disjoint` (factorization on complementary coordinate sets).
3. **Margulis–Russo calculus**: `ProbabilityTheory.IsBoolMono`,
   `ProbabilityTheory.hasDerivAt_bernExp`, `ProbabilityTheory.hasDerivAt_bernProb_logistic`,
   `ProbabilityTheory.bernProb_mono_param`, and the logistic trajectory
   `ProbabilityTheory.logisticParam`.

## Main declarations

* `ProbabilityTheory.bernWeight`, `ProbabilityTheory.bernExp`, `ProbabilityTheory.bernProb`.
* `ProbabilityTheory.bernExp_comp_inj`, `ProbabilityTheory.bernExp_mul_of_disjoint`,
  `ProbabilityTheory.bernProb_and_of_disjoint`.
* `ProbabilityTheory.IsBoolMono`, `ProbabilityTheory.hasDerivAt_bernExp`,
  `ProbabilityTheory.hasDerivAt_bernProb_logistic`, `ProbabilityTheory.bernProb_mono_param`.
* `ProbabilityTheory.logisticParam`, `ProbabilityTheory.hasDerivAt_logisticParam`,
  `ProbabilityTheory.logisticParam_mono`.
-/

@[expose] public section

noncomputable section

open Finset

namespace ProbabilityTheory

/-! ### Finite Bernoulli product weights, expectations, and probabilities -/

section BernoulliProduct

variable {I J : Type*} [Fintype I] [Fintype J]

/-- Product Bernoulli weight $\prod_{e \in I} \pi_e^{\omega_e} (1 - \pi_e)^{1 - \omega_e}$ on
`I → Bool`. -/
def bernWeight (π : I → ℝ) (ω : I → Bool) : ℝ :=
  ∏ e : I, if ω e then π e else 1 - π e

/-- Definitional expansion of `bernWeight`. -/
theorem bernWeight_def (π : I → ℝ) (ω : I → Bool) :
    bernWeight π ω = ∏ e : I, if ω e then π e else 1 - π e := rfl

/-- Nonnegativity of `bernWeight π ω` when every parameter lies in `[0, 1]`. -/
theorem bernWeight_nonneg {π : I → ℝ} (hπ : ∀ e, 0 ≤ π e ∧ π e ≤ 1) (ω : I → Bool) :
    0 ≤ bernWeight π ω :=
  Finset.prod_nonneg fun e _ ↦ by
    cases ω e
    · simp only [Bool.false_eq_true, ↓reduceIte]; linarith [(hπ e).2]
    · simp only [↓reduceIte]; exact (hπ e).1

/-- Total product Bernoulli weight sums to `1` for any parameter vector `π : I → ℝ`. -/
@[simp]
theorem sum_bernWeight_eq_one [DecidableEq I] (π : I → ℝ) :
    ∑ ω : I → Bool, bernWeight π ω = 1 := by
  have h := Fintype.prod_sum (fun (e : I) (b : Bool) ↦ if b then π e else 1 - π e)
  simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, add_sub_cancel,
    Finset.prod_const_one] at h
  exact h.symm

/-- Finite Bernoulli product expectation $\mathbb{E}_\pi[F]$. -/
def bernExp (π : I → ℝ) (F : (I → Bool) → ℝ) : ℝ := by
  classical exact ∑ ω : I → Bool, bernWeight π ω * F ω

/-- Definitional expansion of `bernExp`. -/
theorem bernExp_def [DecidableEq I] (π : I → ℝ) (F : (I → Bool) → ℝ) :
    bernExp π F = ∑ ω : I → Bool, bernWeight π ω * F ω := by
  unfold bernExp
  convert rfl

/-- Expectation of a constant function equals the constant. -/
@[simp]
theorem bernExp_const (π : I → ℝ) (c : ℝ) : bernExp π (fun _ ↦ c) = c := by
  classical
  rw [bernExp_def, ← Finset.sum_mul, sum_bernWeight_eq_one, one_mul]

/-- Additivity of `bernExp`. -/
theorem bernExp_add (π : I → ℝ) (F G : (I → Bool) → ℝ) :
    bernExp π (fun ω ↦ F ω + G ω) = bernExp π F + bernExp π G := by
  classical
  simp only [bernExp_def, mul_add, Finset.sum_add_distrib]

/-- Subtraction law of `bernExp`. -/
theorem bernExp_sub (π : I → ℝ) (F G : (I → Bool) → ℝ) :
    bernExp π (fun ω ↦ F ω - G ω) = bernExp π F - bernExp π G := by
  classical
  simp only [bernExp_def, mul_sub, Finset.sum_sub_distrib]

/-- Scalar multiplication law of `bernExp`. -/
theorem bernExp_smul (π : I → ℝ) (c : ℝ) (F : (I → Bool) → ℝ) :
    bernExp π (fun ω ↦ c * F ω) = c * bernExp π F := by
  classical
  simp only [bernExp_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω _ ↦ by ring

/-- Finite-sum linearity of `bernExp`. -/
theorem bernExp_sum {α : Type*} (s : Finset α) (π : I → ℝ) (F : α → (I → Bool) → ℝ) :
    bernExp π (fun ω ↦ ∑ a ∈ s, F a ω) = ∑ a ∈ s, bernExp π (F a) := by
  classical
  simp only [bernExp_def, Finset.mul_sum]
  exact Finset.sum_comm

/-- Nonnegativity of `bernExp` for nonnegative observables when `π ∈ [0, 1]^I`. -/
theorem bernExp_nonneg {π : I → ℝ} (hπ : ∀ e, 0 ≤ π e ∧ π e ≤ 1) {F : (I → Bool) → ℝ}
    (hF : ∀ ω, 0 ≤ F ω) : 0 ≤ bernExp π F := by
  classical
  rw [bernExp_def]
  exact Finset.sum_nonneg fun ω _ ↦ mul_nonneg (bernWeight_nonneg hπ ω) (hF ω)

/-- Monotonicity of `bernExp` when `π ∈ [0, 1]^I`. -/
theorem bernExp_mono {π : I → ℝ} (hπ : ∀ e, 0 ≤ π e ∧ π e ≤ 1) {F G : (I → Bool) → ℝ}
    (hFG : ∀ ω, F ω ≤ G ω) : bernExp π F ≤ bernExp π G := by
  classical
  rw [bernExp_def, bernExp_def]
  exact Finset.sum_le_sum fun ω _ ↦ mul_le_mul_of_nonneg_left (hFG ω) (bernWeight_nonneg hπ ω)

/-- Sup-norm contraction `|bernExp π F| ≤ C` when `∀ ω, |F ω| ≤ C` and `π ∈ [0, 1]^I`. -/
theorem abs_bernExp_le {π : I → ℝ} (hπ : ∀ e, 0 ≤ π e ∧ π e ≤ 1) {F : (I → Bool) → ℝ} {C : ℝ}
    (hF : ∀ ω, |F ω| ≤ C) : |bernExp π F| ≤ C := by
  classical
  rw [bernExp_def]
  calc |∑ ω : I → Bool, bernWeight π ω * F ω|
      ≤ ∑ ω : I → Bool, |bernWeight π ω * F ω| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ ω : I → Bool, bernWeight π ω * |F ω| := by
        refine Finset.sum_congr rfl fun ω _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (bernWeight_nonneg hπ ω)]
    _ ≤ ∑ ω : I → Bool, bernWeight π ω * C :=
        Finset.sum_le_sum fun ω _ ↦ mul_le_mul_of_nonneg_left (hF ω) (bernWeight_nonneg hπ ω)
    _ = C := by rw [← Finset.sum_mul, sum_bernWeight_eq_one, one_mul]

/-- Finite Bernoulli product probability $\mathbb{P}_\pi(P)$. -/
def bernProb (π : I → ℝ) (P : (I → Bool) → Prop) : ℝ :=
  bernExp π (Set.indicator {ω | P ω} (fun _ ↦ (1 : ℝ)))

/-- Definitional expansion of `bernProb`. -/
theorem bernProb_def (π : I → ℝ) (P : (I → Bool) → Prop) :
    bernProb π P = bernExp π (Set.indicator {ω | P ω} (fun _ ↦ (1 : ℝ))) := rfl

/-- Nonnegativity of `bernProb`. -/
theorem bernProb_nonneg {π : I → ℝ} (hπ : ∀ e, 0 ≤ π e ∧ π e ≤ 1) (P : (I → Bool) → Prop) :
    0 ≤ bernProb π P :=
  bernExp_nonneg hπ fun ω ↦ by by_cases h : P ω <;> simp [Set.indicator, h]

/-- Upper bound `bernProb π P ≤ 1`. -/
theorem bernProb_le_one {π : I → ℝ} (hπ : ∀ e, 0 ≤ π e ∧ π e ≤ 1) (P : (I → Bool) → Prop) :
    bernProb π P ≤ 1 := by
  calc bernProb π P ≤ bernExp π (fun _ ↦ 1) :=
        bernExp_mono hπ fun ω ↦ by
          by_cases h : P ω <;> simp [Set.indicator, h]
    _ = 1 := bernExp_const π 1

/-- Monotonicity of `bernProb` under pointwise implication. -/
theorem bernProb_mono_pred {π : I → ℝ} (hπ : ∀ e, 0 ≤ π e ∧ π e ≤ 1)
    {P Q : (I → Bool) → Prop} (hPQ : ∀ ω, P ω → Q ω) :
    bernProb π P ≤ bernProb π Q :=
  bernExp_mono hπ fun ω ↦ by
    by_cases hP : P ω
    · simp [Set.indicator, hP, hPQ ω hP]
    · by_cases hQ : Q ω <;> simp [Set.indicator, hP, hQ]

/-- Congruence of `bernProb` under pointwise equivalence. -/
theorem bernProb_congr (π : I → ℝ) {P Q : (I → Bool) → Prop}
    (hPQ : ∀ ω, P ω ↔ Q ω) : bernProb π P = bernProb π Q := by
  rw [bernProb_def, bernProb_def, show {ω | P ω} = {ω | Q ω} from Set.ext hPQ]

/-- Complement rule `bernProb π (¬ P) = 1 - bernProb π P`. -/
theorem bernProb_not (π : I → ℝ) (P : (I → Bool) → Prop) :
    bernProb π (fun ω ↦ ¬ P ω) = 1 - bernProb π P := by
  classical
  rw [← bernExp_const π 1, bernProb_def, bernProb_def, ← bernExp_sub]
  simp only [bernExp_def]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  by_cases h : P ω <;> simp [Set.indicator, h]

/-- Finite union bound for `bernProb` over a `Finset`. -/
theorem bernProb_finset_exists_le_sum {α : Type*} (s : Finset α) {π : I → ℝ}
    (hπ : ∀ e, 0 ≤ π e ∧ π e ≤ 1) (P : α → (I → Bool) → Prop) :
    bernProb π (fun ω ↦ ∃ a ∈ s, P a ω) ≤ ∑ a ∈ s, bernProb π (P a) := by
  simp_rw [bernProb_def]
  rw [← bernExp_sum]
  refine bernExp_mono hπ fun ω ↦ ?_
  have hnn (b : α) : 0 ≤ Set.indicator {ω | P b ω} (fun _ ↦ (1 : ℝ)) ω := by
    by_cases h : P b ω <;> simp [Set.indicator, h]
  by_cases hex : ∃ a ∈ s, P a ω
  · obtain ⟨a, ha, hPa⟩ := hex
    rw [Set.indicator_of_mem (show ω ∈ {ω | ∃ a ∈ s, P a ω} from ⟨a, ha, hPa⟩)]
    have hle : Set.indicator {ω | P a ω} (fun _ ↦ (1 : ℝ)) ω ≤
        ∑ b ∈ s, Set.indicator {ω | P b ω} (fun _ ↦ (1 : ℝ)) ω :=
      Finset.single_le_sum (fun b _ ↦ hnn b) ha
    simpa [Set.indicator_of_mem (show ω ∈ {ω | P a ω} from hPa)] using hle
  · rw [Set.indicator_of_notMem (show ω ∉ {ω | ∃ a ∈ s, P a ω} from hex)]
    exact Finset.sum_nonneg fun b _ ↦ hnn b

/-- Marginalization / pullback of `bernExp` along an injective index map `ι : I → J` preserving
Bernoulli parameters. -/
theorem bernExp_comp_inj {ι : I → J} (hι : Function.Injective ι) {π₁ : I → ℝ} {π₂ : J → ℝ}
    (hπ : ∀ i, π₁ i = π₂ (ι i)) (F : (I → Bool) → ℝ) :
    bernExp π₂ (fun ω ↦ F (ω ∘ ι)) = bernExp π₁ F := by
  classical
  let R := {j : J // j ∉ Set.range ι}
  let eJ : I ⊕ R ≃ J :=
    { toFun := Sum.elim ι Subtype.val
      invFun := fun j ↦
        if h : j ∈ Set.range ι then Sum.inl (Classical.choose h) else Sum.inr ⟨j, h⟩
      left_inv := fun x ↦ by
        cases x with
        | inl i =>
          have hmem : ι i ∈ Set.range ι := ⟨i, rfl⟩
          simp only [Sum.elim_inl, hmem, ↓reduceDIte, Sum.inl.injEq]
          exact hι (Classical.choose_spec hmem)
        | inr r =>
          cases r with
          | mk j hj =>
            simp only [Sum.elim_inr, hj, ↓reduceDIte]
      right_inv := fun j ↦ by
        by_cases h : j ∈ Set.range ι
        · simp only [h, ↓reduceDIte, Sum.elim_inl]
          exact Classical.choose_spec h
        · simp only [h, ↓reduceDIte, Sum.elim_inr] }
  let eΩ : ((I → Bool) × (R → Bool)) ≃ (J → Bool) :=
    (Equiv.sumArrowEquivProdArrow I R Bool).symm.trans (Equiv.arrowCongr eJ (Equiv.refl Bool))
  have heval_inl (p : (I → Bool) × (R → Bool)) (i : I) : eΩ p (eJ (.inl i)) = p.1 i := by
    have hmem : ι i ∈ Set.range ι := ⟨i, rfl⟩
    change Sum.elim p.1 p.2 (eJ.symm (eJ (.inl i))) = p.1 i
    rw [eJ.symm_apply_apply]
    rfl
  have heval_inr (p : (I → Bool) × (R → Bool)) (r : R) : eΩ p (eJ (.inr r)) = p.2 r := by
    change Sum.elim p.1 p.2 (eJ.symm (eJ (.inr r))) = p.2 r
    rw [eJ.symm_apply_apply]
    rfl
  have hcomp (p : (I → Bool) × (R → Bool)) : eΩ p ∘ ι = p.1 := by
    ext i
    exact heval_inl p i
  have hweight (p : (I → Bool) × (R → Bool)) :
      bernWeight π₂ (eΩ p) = bernWeight π₁ p.1 * bernWeight (π₂ ∘ Subtype.val) p.2 := by
    rw [bernWeight_def, bernWeight_def, bernWeight_def, ← Equiv.prod_comp eJ, Fintype.prod_sum_type]
    congr 1
    · refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [heval_inl p i, show eJ (.inl i) = ι i from rfl, hπ i]
    · refine Finset.prod_congr rfl fun r _ ↦ ?_
      rw [heval_inr p r]; rfl
  rw [bernExp_def, bernExp_def, ← Equiv.sum_comp eΩ, Fintype.sum_prod_type]
  simp_rw [hweight, hcomp, mul_assoc, ← Finset.mul_sum]
  have htail (ω₁ : I → Bool) :
      ∑ ω₂ : R → Bool, bernWeight (π₂ ∘ Subtype.val) ω₂ * F ω₁ = F ω₁ := by
    rw [← Finset.sum_mul, sum_bernWeight_eq_one, one_mul]
  simp_rw [htail]

/-- Pullback of `bernProb` along an injective index map `ι : I → J` preserving parameters. -/
theorem bernProb_comp_inj {ι : I → J} (hι : Function.Injective ι) {π₁ : I → ℝ} {π₂ : J → ℝ}
    (hπ : ∀ i, π₁ i = π₂ (ι i)) (P : (I → Bool) → Prop) :
    bernProb π₂ (fun ω ↦ P (ω ∘ ι)) = bernProb π₁ P := by
  rw [bernProb_def, bernProb_def]
  exact bernExp_comp_inj hι hπ (Set.indicator {ω | P ω} (fun _ ↦ (1 : ℝ)))

/-- Independence factorization of `bernExp` for observables depending on complementary coordinate
subsets `{j | P₁ j}` and `{j | ¬ P₁ j}`. -/
theorem bernExp_mul_of_disjoint (π : J → ℝ) (P₁ : J → Prop)
    {F₁ F₂ : (J → Bool) → ℝ}
    (hF₁ : ∀ ω ω', (∀ j, P₁ j → ω j = ω' j) → F₁ ω = F₁ ω')
    (hF₂ : ∀ ω ω', (∀ j, ¬ P₁ j → ω j = ω' j) → F₂ ω = F₂ ω') :
    bernExp π (fun ω ↦ F₁ ω * F₂ ω) = bernExp π F₁ * bernExp π F₂ := by
  classical
  let A := {j : J // P₁ j}
  let B := {j : J // ¬ P₁ j}
  let eJ : A ⊕ B ≃ J := Equiv.sumCompl P₁
  let eΩ : ((A → Bool) × (B → Bool)) ≃ (J → Bool) :=
    (Equiv.sumArrowEquivProdArrow A B Bool).symm.trans (Equiv.arrowCongr eJ (Equiv.refl Bool))
  have heval_inl (a : A → Bool) (b : B → Bool) (x : A) : eΩ (a, b) (eJ (.inl x)) = a x := by
    change Sum.elim a b (eJ.symm (eJ (.inl x))) = a x
    rw [eJ.symm_apply_apply]; rfl
  have heval_inr (a : A → Bool) (b : B → Bool) (y : B) : eΩ (a, b) (eJ (.inr y)) = b y := by
    change Sum.elim a b (eJ.symm (eJ (.inr y))) = b y
    rw [eJ.symm_apply_apply]; rfl
  let g₁ : (A → Bool) → ℝ := fun a ↦ F₁ (eΩ (a, fun _ ↦ false))
  let g₂ : (B → Bool) → ℝ := fun b ↦ F₂ (eΩ (fun _ ↦ false, b))
  have hg₁ (a : A → Bool) (b : B → Bool) : F₁ (eΩ (a, b)) = g₁ a := by
    refine hF₁ _ _ fun j hj ↦ ?_
    have hjeq : eJ (.inl ⟨j, hj⟩) = j := rfl
    rw [← hjeq, heval_inl, heval_inl]
  have hg₂ (a : A → Bool) (b : B → Bool) : F₂ (eΩ (a, b)) = g₂ b := by
    refine hF₂ _ _ fun j hj ↦ ?_
    have hjeq : eJ (.inr ⟨j, hj⟩) = j := rfl
    rw [← hjeq, heval_inr, heval_inr]
  have hweight (a : A → Bool) (b : B → Bool) :
      bernWeight π (eΩ (a, b)) =
        bernWeight (π ∘ Subtype.val) a * bernWeight (π ∘ Subtype.val) b := by
    rw [bernWeight_def, bernWeight_def, bernWeight_def, ← Equiv.prod_comp eJ, Fintype.prod_sum_type]
    congr 1
    · refine Finset.prod_congr rfl fun x _ ↦ ?_
      rw [heval_inl]; rfl
    · refine Finset.prod_congr rfl fun y _ ↦ ?_
      rw [heval_inr]; rfl
  have h1 : bernExp π F₁ = bernExp (π ∘ Subtype.val) g₁ := by
    rw [bernExp_def, bernExp_def, ← Equiv.sum_comp eΩ, Fintype.sum_prod_type]
    simp_rw [hweight, hg₁, mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, sum_bernWeight_eq_one,
      one_mul]
    convert rfl
  have h2 : bernExp π F₂ = bernExp (π ∘ Subtype.val) g₂ := by
    rw [bernExp_def, bernExp_def, ← Equiv.sum_comp eΩ, Fintype.sum_prod_type, Finset.sum_comm]
    simp_rw [hweight, hg₂]
    have hterm (b : B → Bool) :
        ∑ a : A → Bool, bernWeight (π ∘ Subtype.val) a * bernWeight (π ∘ Subtype.val) b * g₂ b =
          bernWeight (π ∘ Subtype.val) b * g₂ b := by
      rw [show (fun a ↦ bernWeight (π ∘ Subtype.val) a * bernWeight (π ∘ Subtype.val) b * g₂ b) =
          fun a ↦ bernWeight (π ∘ Subtype.val) a * (bernWeight (π ∘ Subtype.val) b * g₂ b) from
          funext fun _ ↦ by ring,
        ← Finset.sum_mul, sum_bernWeight_eq_one, one_mul]
    simp_rw [hterm]
    convert rfl
  rw [h1, h2, bernExp_def, ← Equiv.sum_comp eΩ, Fintype.sum_prod_type]
  simp_rw [hweight, hg₁, hg₂]
  rw [bernExp_def, bernExp_def, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring

/-- Independence factorization of `bernProb` for events depending on complementary coordinates. -/
theorem bernProb_and_of_disjoint (π : J → ℝ) (P₁ : J → Prop)
    {A B : (J → Bool) → Prop}
    (hA : ∀ ω ω', (∀ j, P₁ j → ω j = ω' j) → (A ω ↔ A ω'))
    (hB : ∀ ω ω', (∀ j, ¬ P₁ j → ω j = ω' j) → (B ω ↔ B ω')) :
    bernProb π (fun ω ↦ A ω ∧ B ω) = bernProb π A * bernProb π B := by
  have hprod : Set.indicator {ω | A ω ∧ B ω} (fun _ ↦ (1 : ℝ)) =
      fun ω ↦ Set.indicator {ω | A ω} (fun _ ↦ (1 : ℝ)) ω *
        Set.indicator {ω | B ω} (fun _ ↦ (1 : ℝ)) ω := by
    funext ω; by_cases ha : A ω <;> by_cases hb : B ω <;> simp [Set.indicator, ha, hb]
  rw [bernProb_def, hprod, bernProb_def, bernProb_def]
  exact bernExp_mul_of_disjoint π P₁
    (fun ω ω' h ↦ by
      by_cases ha : A ω
      · simp [Set.indicator, ha, (hA ω ω' h).mp ha]
      · simp [Set.indicator, ha, mt (hA ω ω' h).mpr ha])
    (fun ω ω' h ↦ by
      by_cases hb : B ω
      · simp [Set.indicator, hb, (hB ω ω' h).mp hb]
      · simp [Set.indicator, hb, mt (hB ω ω' h).mpr hb])

end BernoulliProduct

/-! ### Margulis–Russo differentiation and parameter monotonicity -/

section MargulisRusso

/-- Pointwise order monotonicity predicate for functions `I → Bool`. -/
def IsBoolMono {I : Type*} (P : (I → Bool) → Prop) : Prop :=
  ∀ ⦃ω₁ ω₂ : I → Bool⦄, (∀ e, ω₁ e = true → ω₂ e = true) → P ω₁ → P ω₂

/-- Definitional expansion of `IsBoolMono`. -/
theorem isBoolMono_def {I : Type*} (P : (I → Bool) → Prop) :
    IsBoolMono P = ∀ ⦃ω₁ ω₂ : I → Bool⦄, (∀ e, ω₁ e = true → ω₂ e = true) → P ω₁ → P ω₂ := rfl

variable {I : Type*} [Fintype I]

private theorem hasDerivAt_bernWeight [DecidableEq I] {π : ℝ → I → ℝ} {π' : I → ℝ} {u₀ : ℝ}
    (hπ : ∀ e, HasDerivAt (fun u ↦ π u e) (π' e) u₀) (ω : I → Bool) :
    HasDerivAt (fun u ↦ bernWeight (π u) ω)
      (∑ e : I,
        (∏ e' ∈ Finset.univ.erase e, if ω e' then π u₀ e' else 1 - π u₀ e') *
          (if ω e then π' e else -π' e)) u₀ := by
  have hfactor (e : I) :
      HasDerivAt (fun u ↦ if ω e then π u e else 1 - π u e)
        (if ω e then π' e else -π' e) u₀ := by
    cases h : ω e
    · simpa using (hasDerivAt_const u₀ (1 : ℝ)).fun_sub (hπ e)
    · simpa using hπ e
  have hprod := HasDerivAt.fun_finsetProd (u := Finset.univ) (fun e _ ↦ hfactor e)
  simpa only [bernWeight_def, smul_eq_mul] using hprod

private theorem sum_pivot_eq [DecidableEq I] (π : I → ℝ) (F : (I → Bool) → ℝ) (e : I) :
    ∑ ω : I → Bool,
        (∏ e' ∈ Finset.univ.erase e, if ω e' then π e' else 1 - π e') *
          (if ω e then (1 : ℝ) else -1) * F ω =
      ∑ ω ∈ Finset.univ.filter (fun ω : I → Bool ↦ ω e = false),
        (∏ e' ∈ Finset.univ.erase e, if ω e' then π e' else 1 - π e') *
          (F (Function.update ω e true) - F ω) := by
  let S_f := Finset.univ.filter (fun ω : I → Bool ↦ ω e = false)
  let S_t := Finset.univ.filter (fun ω : I → Bool ↦ ω e = true)
  have hsplit : ∑ ω : I → Bool,
      (∏ e' ∈ Finset.univ.erase e, if ω e' then π e' else 1 - π e') *
        (if ω e then (1 : ℝ) else -1) * F ω =
      (∑ ω ∈ S_t, (∏ e' ∈ Finset.univ.erase e, if ω e' then π e' else 1 - π e') * F ω) -
      (∑ ω ∈ S_f, (∏ e' ∈ Finset.univ.erase e, if ω e' then π e' else 1 - π e') * F ω) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun ω : I → Bool ↦ ω e = true)]
    have hnot : Finset.univ.filter (fun ω : I → Bool ↦ ¬ ω e = true) = S_f := by
      ext ω; simp [S_f]
    rw [hnot, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun ω hω ↦ ?_
      have ht : ω e = true := (Finset.mem_filter.mp hω).2
      simp [ht]
    · refine Finset.sum_congr rfl fun ω hω ↦ ?_
      have hf : ω e = false := (Finset.mem_filter.mp hω).2
      simp [hf]
  have hbij : ∑ ω ∈ S_t, (∏ e' ∈ Finset.univ.erase e, if ω e' then π e' else 1 - π e') * F ω =
      ∑ ω ∈ S_f, (∏ e' ∈ Finset.univ.erase e, if ω e' then π e' else 1 - π e') *
        F (Function.update ω e true) := by
    refine Finset.sum_bij (fun ω _ ↦ Function.update ω e false)
      (fun ω _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩)
      (fun ω₁ h₁ ω₂ h₂ heq ↦ ?_)
      (fun ω hω ↦ ⟨Function.update ω e true,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩, by
        ext e'; by_cases h : e' = e
        · subst h; simp [(Finset.mem_filter.mp hω).2]
        · simp [h]⟩)
      (fun ω hω ↦ ?_)
    · ext e'
      by_cases h : e' = e
      · subst h
        rw [(Finset.mem_filter.mp h₁).2, (Finset.mem_filter.mp h₂).2]
      · have := congrFun heq e'; simpa [h] using this
    · have hprod : ∏ e' ∈ Finset.univ.erase e,
          (if Function.update ω e false e' then π e' else 1 - π e') =
          ∏ e' ∈ Finset.univ.erase e, (if ω e' then π e' else 1 - π e') := by
        refine Finset.prod_congr rfl fun e' he' ↦ ?_
        simp [(Finset.mem_erase.mp he').1]
      have hupd : Function.update (Function.update ω e false) e true = ω := by
        ext e'; by_cases h : e' = e
        · subst h; simp [(Finset.mem_filter.mp hω).2]
        · simp [h]
      rw [hprod, hupd]
  rw [hsplit, hbij, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun ω _ ↦ by ring

/-- General Margulis–Russo differentiation formula for `bernExp (π u) F`. -/
theorem hasDerivAt_bernExp [DecidableEq I] {π : ℝ → I → ℝ} {π' : I → ℝ} {u₀ : ℝ}
    (hπ : ∀ e, HasDerivAt (fun u ↦ π u e) (π' e) u₀) (F : (I → Bool) → ℝ) :
    HasDerivAt (fun u ↦ bernExp (π u) F)
      (∑ e : I, π' e *
        ∑ ω ∈ Finset.univ.filter (fun ω : I → Bool ↦ ω e = false),
          (∏ e' ∈ Finset.univ.erase e, if ω e' then π u₀ e' else 1 - π u₀ e') *
            (F (Function.update ω e true) - F ω)) u₀ := by
  have hfun : (fun u ↦ bernExp (π u) F) =
      fun u ↦ ∑ ω : I → Bool, bernWeight (π u) ω * F ω :=
    funext fun u ↦ bernExp_def (π u) F
  rw [hfun]
  have hd : HasDerivAt (fun u ↦ ∑ ω : I → Bool, bernWeight (π u) ω * F ω)
      (∑ ω : I → Bool,
        (∑ e : I, (∏ e' ∈ Finset.univ.erase e, if ω e' then π u₀ e' else 1 - π u₀ e') *
          (if ω e then π' e else -π' e)) * F ω) u₀ :=
    HasDerivAt.fun_sum fun ω _ ↦ (hasDerivAt_bernWeight hπ ω).mul_const (F ω)
  refine hd.congr_deriv ?_
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [← sum_pivot_eq (π u₀) F e, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  cases ω e <;> simp <;> ring

/-- Exact Margulis–Russo derivative along a logistic parameter trajectory
`π' e = π u₀ e * (1 - π u₀ e)` for any monotone Boolean event `P`. -/
theorem hasDerivAt_bernProb_logistic [DecidableEq I] {π : ℝ → I → ℝ} {u₀ : ℝ}
    (hπ : ∀ e, HasDerivAt (fun u ↦ π u e) (π u₀ e * (1 - π u₀ e)) u₀)
    {P : (I → Bool) → Prop} (hP : IsBoolMono P) :
    HasDerivAt (fun u ↦ bernProb (π u) P)
      (∑ e : I, π u₀ e *
        bernProb (π u₀) (fun ω ↦ ω e = false ∧ ¬ P ω ∧ P (Function.update ω e true))) u₀ := by
  let F : (I → Bool) → ℝ := Set.indicator {ω | P ω} (fun _ ↦ (1 : ℝ))
  refine (hasDerivAt_bernExp hπ F).congr_deriv ?_
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [bernProb_def, bernExp_def]
  have hstep : (π u₀ e * (1 - π u₀ e)) *
      ∑ ω ∈ Finset.univ.filter (fun ω : I → Bool ↦ ω e = false),
        (∏ e' ∈ Finset.univ.erase e, if ω e' then π u₀ e' else 1 - π u₀ e') *
          (F (Function.update ω e true) - F ω) =
      π u₀ e *
        ∑ ω ∈ Finset.univ.filter (fun ω : I → Bool ↦ ω e = false),
          bernWeight (π u₀) ω * (F (Function.update ω e true) - F ω) := by
    rw [mul_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun ω hω ↦ ?_
    have hf : ω e = false := (Finset.mem_filter.mp hω).2
    have hw : bernWeight (π u₀) ω =
        (1 - π u₀ e) * ∏ e' ∈ Finset.univ.erase e, if ω e' then π u₀ e' else 1 - π u₀ e' := by
      rw [bernWeight_def, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ e)]
      simp [hf]
    rw [hw]; ring
  rw [hstep]
  congr 1
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  by_cases hf : ω e = false
  · simp only [hf, ↓reduceIte, F]
    by_cases hPw : P ω
    · have hPt : P (Function.update ω e true) := hP (fun e' he' ↦ by
        by_cases h : e' = e
        · subst h; simp
        · simp [h, he']) hPw
      simp [Set.indicator, hf, hPw, hPt]
    · by_cases hPt : P (Function.update ω e true) <;> simp [Set.indicator, hf, hPw, hPt]
  · simp [Set.indicator, hf]

/-- Monotonicity of `bernProb π P` in the parameter vector `π` for any monotone event `P`. -/
theorem bernProb_mono_param {π₁ π₂ : I → ℝ}
    (hπ₁ : ∀ e, 0 ≤ π₁ e ∧ π₁ e ≤ 1) (hπ₂ : ∀ e, 0 ≤ π₂ e ∧ π₂ e ≤ 1)
    (hle : ∀ e, π₁ e ≤ π₂ e) {P : (I → Bool) → Prop} (hP : IsBoolMono P) :
    bernProb π₁ P ≤ bernProb π₂ P := by
  classical
  let π : ℝ → I → ℝ := fun t e ↦ (1 - t) * π₁ e + t * π₂ e
  let F : (I → Bool) → ℝ := Set.indicator {ω | P ω} (fun _ ↦ (1 : ℝ))
  have hd (t : ℝ) : HasDerivAt (fun u ↦ bernProb (π u) P)
      (∑ e : I, (π₂ e - π₁ e) *
        ∑ ω ∈ Finset.univ.filter (fun ω : I → Bool ↦ ω e = false),
          (∏ e' ∈ Finset.univ.erase e, if ω e' then π t e' else 1 - π t e') *
            (F (Function.update ω e true) - F ω)) t := by
    refine hasDerivAt_bernExp (fun e ↦ ?_) F
    have ha : HasDerivAt (fun u ↦ (1 - u) * π₁ e) (-1 * π₁ e) t :=
      (((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)).mul_const (π₁ e)).congr_deriv
        (by ring)
    have hb : HasDerivAt (fun u ↦ u * π₂ e) (1 * π₂ e) t :=
      (hasDerivAt_id t).mul_const (π₂ e)
    exact (ha.fun_add hb).congr_deriv (by ring)
  have hmono : MonotoneOn (fun u ↦ bernProb (π u) P) (Set.Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (continuous_iff_continuousAt.mpr fun t ↦ (hd t).continuousAt).continuousOn
      (Differentiable.differentiableOn fun t ↦ (hd t).differentiableAt) fun t ht ↦ ?_
    rw [(hd t).deriv]
    have ht0 : 0 ≤ t := (interior_subset ht).1
    have ht1 : t ≤ 1 := (interior_subset ht).2
    refine Finset.sum_nonneg fun e _ ↦ mul_nonneg (sub_nonneg.mpr (hle e)) ?_
    refine Finset.sum_nonneg fun ω _ ↦ mul_nonneg (Finset.prod_nonneg fun e' _ ↦ ?_) ?_
    · have h0 : 0 ≤ π t e' := by dsimp [π]; nlinarith [(hπ₁ e').1, (hπ₂ e').1]
      have h1 : π t e' ≤ 1 := by dsimp [π]; nlinarith [(hπ₁ e').2, (hπ₂ e').2]
      cases ω e' <;> simp <;> linarith
    · dsimp only [F]
      by_cases hPw : P ω
      · have hPt : P (Function.update ω e true) := hP (fun e' he' ↦ by
          by_cases h : e' = e
          · subst h; simp
          · simp [h, he']) hPw
        simp [Set.indicator, hPw, hPt]
      · by_cases hPt : P (Function.update ω e true) <;> simp [Set.indicator, hPw, hPt]
  have hres := hmono ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  dsimp only at hres
  have h0 : π 0 = π₁ := funext fun e ↦ by simp [π]
  have h1 : π 1 = π₂ := funext fun e ↦ by simp [π]
  rwa [h0, h1] at hres

end MargulisRusso

/-! ### Logistic parameter trajectories -/

section LogisticParam

/-- Logistic trajectory $p(u) = \frac{e^u p_0}{(1 - p_0) + e^u p_0}$ solving $p' = p(1 - p)$ with
$p(0) = p_0$. -/
def logisticParam (p₀ u : ℝ) : ℝ :=
  Real.exp u * p₀ / ((1 - p₀) + Real.exp u * p₀)

/-- Definitional formula for `logisticParam`. -/
theorem logisticParam_def (p₀ u : ℝ) :
    logisticParam p₀ u = Real.exp u * p₀ / ((1 - p₀) + Real.exp u * p₀) := rfl

/-- Initial value `logisticParam p₀ 0 = p₀`. -/
@[simp]
theorem logisticParam_zero (p₀ : ℝ) : logisticParam p₀ 0 = p₀ := by
  simp [logisticParam_def]

/-- Denominator positivity for `logisticParam p₀ u` when `p₀ ∈ (0, 1)`. -/
theorem logisticParam_denom_pos {p₀ : ℝ} (hp₀ : 0 < p₀) (hp₁ : p₀ < 1) (u : ℝ) :
    0 < (1 - p₀) + Real.exp u * p₀ := by
  have h1 : 0 < 1 - p₀ := sub_pos.mpr hp₁
  have h2 : 0 < Real.exp u * p₀ := mul_pos (Real.exp_pos u) hp₀
  linarith

/-- Strict positivity `0 < logisticParam p₀ u` for `p₀ ∈ (0, 1)`. -/
theorem logisticParam_pos {p₀ : ℝ} (hp₀ : 0 < p₀) (hp₁ : p₀ < 1) (u : ℝ) :
    0 < logisticParam p₀ u :=
  div_pos (mul_pos (Real.exp_pos u) hp₀) (logisticParam_denom_pos hp₀ hp₁ u)

/-- Strict upper bound `logisticParam p₀ u < 1` for `p₀ ∈ (0, 1)`. -/
theorem logisticParam_lt_one {p₀ : ℝ} (hp₀ : 0 < p₀) (hp₁ : p₀ < 1) (u : ℝ) :
    logisticParam p₀ u < 1 := by
  rw [logisticParam_def, div_lt_one (logisticParam_denom_pos hp₀ hp₁ u)]
  linarith

/-- Complement identity `1 - logisticParam p₀ u = (1 - p₀) / ((1 - p₀) + exp u * p₀)`. -/
theorem one_sub_logisticParam {p₀ : ℝ} (hp₀ : 0 < p₀) (hp₁ : p₀ < 1) (u : ℝ) :
    1 - logisticParam p₀ u = (1 - p₀) / ((1 - p₀) + Real.exp u * p₀) := by
  have hd := (logisticParam_denom_pos hp₀ hp₁ u).ne'
  rw [logisticParam_def]
  field_simp [hd]
  ring

/-- Logistic ODE `p'(u) = p(u) * (1 - p(u))` for `logisticParam p₀`. -/
theorem hasDerivAt_logisticParam {p₀ : ℝ} (hp₀ : 0 < p₀) (hp₁ : p₀ < 1) (u : ℝ) :
    HasDerivAt (logisticParam p₀) (logisticParam p₀ u * (1 - logisticParam p₀ u)) u := by
  have hd_pos := logisticParam_denom_pos hp₀ hp₁ u
  have hnum : HasDerivAt (fun x ↦ Real.exp x * p₀) (Real.exp u * p₀) u :=
    (Real.hasDerivAt_exp u).mul_const p₀
  have hden : HasDerivAt (fun x ↦ (1 - p₀) + Real.exp x * p₀) (Real.exp u * p₀) u := by
    simpa using (hasDerivAt_const u (1 - p₀)).fun_add hnum
  refine (hnum.fun_div hden hd_pos.ne').congr_deriv ?_
  rw [logisticParam_def]
  field_simp [hd_pos.ne']

/-- Monotonicity of `u ↦ logisticParam p₀ u` for `p₀ ∈ (0, 1)`. -/
theorem logisticParam_mono {p₀ : ℝ} (hp₀ : 0 < p₀) (hp₁ : p₀ < 1) :
    Monotone (logisticParam p₀) :=
  monotone_of_deriv_nonneg (fun u ↦ (hasDerivAt_logisticParam hp₀ hp₁ u).differentiableAt)
    fun u ↦ by
      rw [(hasDerivAt_logisticParam hp₀ hp₁ u).deriv]
      exact mul_nonneg (logisticParam_pos hp₀ hp₁ u).le
        (sub_nonneg.mpr (logisticParam_lt_one hp₀ hp₁ u).le)

end LogisticParam

end ProbabilityTheory

end
