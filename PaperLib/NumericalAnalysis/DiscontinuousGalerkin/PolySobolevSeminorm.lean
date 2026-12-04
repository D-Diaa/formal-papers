module

public import PaperLib.NumericalAnalysis.DiscontinuousGalerkin.BrokenPolynomial
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import TauCeti.RingTheory.MvPolynomial.RestrictTotalDegree

/-!
# Planar Multi-Index Polynomial Calculus and Local Sobolev Seminorms

Reusable mathematical foundation on `Vec2 = EuclideanSpace ℝ (Fin 2)` for simplicial discontinuous
Galerkin (DG) and direct discontinuous Galerkin (DDG) Sobolev inverse and trace estimates:

1. **Iterated planar partial derivatives and multi-index calculus**: recursive multi-index partial
   differentiation `iteratedPartial2D`, exact correspondence with `MvPolynomial.pderiv` on
   `Module.polyFunSubmodule Vec2 k`, degree lowering into `Module.polyFunSubmodule Vec2 (k - l)`
   and vanishing for `k < l`, polynomial linearity and smoothness, multi-index splitting for
   `m ≤ l`, low-order quadratic sum identities (`l = 0, 1, 2`), and the pointwise directional
   Hessian Cauchy–Schwarz bound.
2. **Local polynomial and broken-polynomial Sobolev seminorms**: `polySobolevSeminorm2D` and
   `brokenSobolevSeminorm2D` for all `p : ℝ≥0∞` (using `Finset.univ.sup'` and `(p⁻¹).toReal`),
   nonnegativity, and exact $L^2$ (`p = 2`) characterizations.

## Main declarations

* Multi-index calculus: `iteratedPartial2D`, `iteratedPartial2D_def`, `iteratedPartial2D_zero`,
  `iteratedPartial2D_succ`, `iteratedPartial2D_succ_zero`, `iteratedPartial2D_succ_one`,
  `iteratedPartial2D_zero_fun`, `iteratedPartial2D_mem_polyFunSubmodule_sub`,
  `iteratedPartial2D_mem_polyFunSubmodule`, `iteratedPartial2D_eq_zero_of_lt`,
  `iteratedPartial2D_add_poly`, `iteratedPartial2D_smul_poly`, `iteratedPartial2D_sub_poly`,
  `continuous_iteratedPartial2D_of_mem_polyFunSubmodule`,
  `contDiff_iteratedPartial2D_of_mem_polyFunSubmodule`, `exists_split_iteratedPartial2D_of_le`,
  `sum_sq_iteratedPartial2D_zero`, `sum_sq_iteratedPartial2D_one`, `sum_sq_iteratedPartial2D_two`,
  `norm_sq_hessianNormal_le_sum_sq_iteratedPartial2D_two`, `coordPartial2D`,
  `coordPartial2D_zero`, `coordPartial2D_one`, `coordPartial2D_mem_polyFunSubmodule`,
  `iteratedPartial2D_cons`, `coordPartial2D_iteratedPartial2D_comm`,
  `iteratedPartial2D_linear_comb`, `iteratedPartial2D_coordZero_pow_zeros`.
* Local Sobolev seminorms: `polySobolevSeminorm2D`, `polySobolevSeminorm2D_def`,
  `polySobolevSeminorm2D_top`, `polySobolevSeminorm2D_of_ne_top`, `polySobolevSeminorm2D_nonneg`,
  `polySobolevSeminorm2D_zero_fun`, `brokenSobolevSeminorm2D`, `brokenSobolevSeminorm2D_def`,
  `brokenSobolevSeminorm2D_nonneg`, `polySobolevSeminorm2D_sq_two`,
  `polySobolevSeminorm2D_zero_two_sq`, `polySobolevSeminorm2D_one_two_sq`.
-/

@[expose] public section

namespace NumericalAnalysis.DiscontinuousGalerkin

open FiniteElement.TaylorHood MeasureTheory
open PaperLib.FiniteElement.TaylorHood
open scoped ENNReal InnerProductSpace EuclideanGeometry

/-! ### 1. Iterated Planar Partial Derivatives and Multi-Index Calculus -/

section MultiIndexCalculus

/-- Iterated planar partial derivative $\partial^\alpha \varphi =
\partial_{x_{\alpha_0}} \cdots \partial_{x_{\alpha_{l - 1}}} \varphi$ along `α : Fin l → Fin 2`
(`id` when `l = 0`). -/
noncomputable def iteratedPartial2D : {l : ℕ} → (Fin l → Fin 2) → (Vec2 → ℝ) → Vec2 → ℝ
  | 0, _, φ => φ
  | _ + 1, α, φ =>
    if α 0 = 0 then partialX (iteratedPartial2D (fun j ↦ α j.succ) φ)
    else partialY (iteratedPartial2D (fun j ↦ α j.succ) φ)

theorem iteratedPartial2D_def {l : ℕ} (α : Fin l → Fin 2) (φ : Vec2 → ℝ) :
    iteratedPartial2D α φ =
      match l, α with
      | 0, _ => φ
      | _ + 1, α =>
        if α 0 = 0 then partialX (iteratedPartial2D (fun j ↦ α j.succ) φ)
        else partialY (iteratedPartial2D (fun j ↦ α j.succ) φ) := by
  cases l <;> rfl

@[simp, grind =]
theorem iteratedPartial2D_zero (α : Fin 0 → Fin 2) (φ : Vec2 → ℝ) :
    iteratedPartial2D α φ = φ := rfl

/-- One-step recursion formula for `iteratedPartial2D` on `Fin (l + 1) → Fin 2`. -/
theorem iteratedPartial2D_succ {l : ℕ} (α : Fin (l + 1) → Fin 2) (φ : Vec2 → ℝ) :
    iteratedPartial2D α φ =
      if α 0 = 0 then partialX (iteratedPartial2D (fun j ↦ α j.succ) φ)
      else partialY (iteratedPartial2D (fun j ↦ α j.succ) φ) := rfl

@[simp, grind =]
theorem iteratedPartial2D_succ_zero {l : ℕ} {α : Fin (l + 1) → Fin 2} (hα : α 0 = 0)
    (φ : Vec2 → ℝ) :
    iteratedPartial2D α φ = partialX (iteratedPartial2D (fun j ↦ α j.succ) φ) := by
  rw [iteratedPartial2D_succ]; split_ifs; rfl

@[simp, grind =]
theorem iteratedPartial2D_succ_one {l : ℕ} {α : Fin (l + 1) → Fin 2} (hα : α 0 = 1)
    (φ : Vec2 → ℝ) :
    iteratedPartial2D α φ = partialY (iteratedPartial2D (fun j ↦ α j.succ) φ) := by
  have hne : α 0 ≠ 0 := by rw [hα]; decide
  rw [iteratedPartial2D_succ]; split_ifs with h; · exact (hne h).elim
  · rfl

@[simp]
theorem iteratedPartial2D_zero_fun {l : ℕ} (α : Fin l → Fin 2) :
    iteratedPartial2D α (0 : Vec2 → ℝ) = 0 := by
  induction l with
  | zero => rfl
  | succ l ih =>
    rw [iteratedPartial2D_succ, ih (fun j ↦ α j.succ)]
    split_ifs <;> ext x
    · exact partialX_const 0 x
    · exact partialY_const 0 x

/-- First-order coordinate partial derivative in coordinate `i : Fin 2` (`partialX` for `0`,
`partialY` for `1`). -/
noncomputable def coordPartial2D (i : Fin 2) (φ : Vec2 → ℝ) : Vec2 → ℝ :=
  if i = 0 then partialX φ else partialY φ

@[simp, grind =]
theorem coordPartial2D_zero (φ : Vec2 → ℝ) : coordPartial2D 0 φ = partialX φ := rfl

@[simp, grind =]
theorem coordPartial2D_one (φ : Vec2 → ℝ) : coordPartial2D 1 φ = partialY φ := rfl

private lemma iteratedPartial2D_succ_eq_coordPartial2D {l : ℕ} (α : Fin (l + 1) → Fin 2)
    (φ : Vec2 → ℝ) :
    iteratedPartial2D α φ = coordPartial2D (α 0) (iteratedPartial2D (fun j ↦ α j.succ) φ) := rfl

private noncomputable def iteratedPDeriv :
    {l : ℕ} → (Fin l → Fin 2) → MvPolynomial (Fin 2) ℝ → MvPolynomial (Fin 2) ℝ
  | 0, _, P => P
  | _ + 1, α, P => MvPolynomial.pderiv (α 0) (iteratedPDeriv (fun j ↦ α j.succ) P)

private lemma iteratedPDeriv_add {l : ℕ} (α : Fin l → Fin 2) (P Q : MvPolynomial (Fin 2) ℝ) :
    iteratedPDeriv α (P + Q) = iteratedPDeriv α P + iteratedPDeriv α Q := by
  induction l with
  | zero => rfl
  | succ l ih => simp [iteratedPDeriv, ih (fun j ↦ α j.succ)]

private lemma iteratedPDeriv_smul {l : ℕ} (α : Fin l → Fin 2) (c : ℝ)
    (P : MvPolynomial (Fin 2) ℝ) :
    iteratedPDeriv α (c • P) = c • iteratedPDeriv α P := by
  induction l with
  | zero => rfl
  | succ l ih => simp [iteratedPDeriv, ih (fun j ↦ α j.succ)]

private lemma hasDerivAt_eval_mvPolynomial_line (P : MvPolynomial (Fin 2) ℝ) (j : Fin 2)
    (x : Vec2) :
    HasDerivAt (fun s : ℝ ↦ MvPolynomial.eval (x + s • EuclideanSpace.single j (1 : ℝ)).ofLp P)
      (MvPolynomial.eval x.ofLp (MvPolynomial.pderiv j P)) 0 := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.eval_C, MvPolynomial.pderiv_C, map_zero]
    exact hasDerivAt_const 0 a
  | add P Q hP hQ => simp only [map_add]; exact hP.add hQ
  | mul_X P i hP =>
    simp only [map_mul, MvPolynomial.eval_X, MvPolynomial.pderiv_mul, map_add,
      MvPolynomial.pderiv_X]
    let d : ℝ := Pi.single (M := fun _ ↦ ℝ) j (1 : ℝ) i
    have hlin : (fun s : ℝ ↦ (x + s • EuclideanSpace.single j (1 : ℝ)).ofLp i) =
        fun s : ℝ ↦ x i + s * d := by
      ext s; simp [d, Pi.single_apply]
    have hXi : HasDerivAt (fun s : ℝ ↦ (x + s • EuclideanSpace.single j (1 : ℝ)).ofLp i) d 0 := by
      rw [hlin]; simpa using ((hasDerivAt_id (0 : ℝ)).mul_const d).const_add (x i)
    have hmul : HasDerivAt
        (fun s : ℝ ↦ MvPolynomial.eval (x + s • EuclideanSpace.single j (1 : ℝ)).ofLp P *
          (x + s • EuclideanSpace.single j (1 : ℝ)).ofLp i)
        (MvPolynomial.eval x.ofLp (MvPolynomial.pderiv j P) * x.ofLp i +
          MvPolynomial.eval x.ofLp P * d) 0 := by
      have h' : HasDerivAt
          ((fun s : ℝ ↦ MvPolynomial.eval (x + s • EuclideanSpace.single j (1 : ℝ)).ofLp P) *
            (fun s : ℝ ↦ (x + s • EuclideanSpace.single j (1 : ℝ)).ofLp i))
          (MvPolynomial.eval x.ofLp (MvPolynomial.pderiv j P) * x.ofLp i +
            MvPolynomial.eval x.ofLp P * d) 0 := by
        simpa [zero_smul, add_zero] using hP.mul hXi
      exact h'
    simpa [d, Pi.single_apply] using hmul

private lemma coordPartial2D_eval_mvPolynomial (j : Fin 2) (P : MvPolynomial (Fin 2) ℝ)
    (x : Vec2) :
    coordPartial2D j (fun y : Vec2 ↦ MvPolynomial.eval y.ofLp P) x =
      MvPolynomial.eval x.ofLp (MvPolynomial.pderiv j P) := by
  fin_cases j
  · exact (hasDerivAt_eval_mvPolynomial_line P 0 x).deriv
  · exact (hasDerivAt_eval_mvPolynomial_line P 1 x).deriv

private lemma iteratedPartial2D_eval_mvPolynomial {l : ℕ} (α : Fin l → Fin 2)
    (P : MvPolynomial (Fin 2) ℝ) :
    iteratedPartial2D α (fun y : Vec2 ↦ MvPolynomial.eval y.ofLp P) =
      fun x : Vec2 ↦ MvPolynomial.eval x.ofLp (iteratedPDeriv α P) := by
  induction l with
  | zero => rfl
  | succ l ih =>
    ext x
    rw [iteratedPartial2D_succ_eq_coordPartial2D, ih (fun j ↦ α j.succ),
      coordPartial2D_eval_mvPolynomial]
    rfl

private lemma pderiv_eq_zero_or_totalDegree_add_one_le (j : Fin 2) (P : MvPolynomial (Fin 2) ℝ) :
    MvPolynomial.pderiv j P = 0 ∨ (MvPolynomial.pderiv j P).totalDegree + 1 ≤ P.totalDegree := by
  by_cases h0 : MvPolynomial.pderiv j P = 0
  · exact Or.inl h0
  · right
    have hsupp_ne : (MvPolynomial.pderiv j P).support.Nonempty :=
      MvPolynomial.support_nonempty.mpr h0
    have hdeg_term : ∀ s ∈ (MvPolynomial.pderiv j P).support,
        (s.sum fun _ e ↦ e) + 1 ≤ P.totalDegree := fun s hs ↦ by
      have hcoeff_ne : (MvPolynomial.pderiv j P).coeff s ≠ 0 := MvPolynomial.mem_support_iff.mp hs
      rw [MvPolynomial.coeff_pderiv] at hcoeff_ne
      have hp_ne : P.coeff (s + Finsupp.single j 1) ≠ 0 := left_ne_zero_of_mul hcoeff_ne
      have hle := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hp_ne)
      rwa [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
        Finsupp.sum_single_index rfl] at hle
    obtain ⟨s₀, hs₀⟩ := hsupp_ne
    have hP_pos : 1 ≤ P.totalDegree := le_trans (Nat.le_add_left 1 _) (hdeg_term s₀ hs₀)
    have hsup : (MvPolynomial.pderiv j P).totalDegree ≤ P.totalDegree - 1 := by
      rw [MvPolynomial.totalDegree]
      exact Finset.sup_le fun s hs ↦ Nat.le_sub_one_of_lt (hdeg_term s hs)
    omega

private lemma iteratedPDeriv_eq_zero_or_totalDegree_add_le {l : ℕ} (α : Fin l → Fin 2)
    (P : MvPolynomial (Fin 2) ℝ) :
    iteratedPDeriv α P = 0 ∨ (iteratedPDeriv α P).totalDegree + l ≤ P.totalDegree := by
  induction l with
  | zero => exact Or.inr (le_of_eq (Nat.add_zero _))
  | succ l ih =>
    rcases ih (fun j ↦ α j.succ) with hzero | hdeg
    · left; simp [iteratedPDeriv, hzero]
    · rcases pderiv_eq_zero_or_totalDegree_add_one_le (α 0)
        (iteratedPDeriv (fun j ↦ α j.succ) P) with hp0 | hpdeg
      · exact Or.inl hp0
      · right
        change (MvPolynomial.pderiv (α 0) (iteratedPDeriv (fun j ↦ α j.succ) P)).totalDegree +
          (l + 1) ≤ P.totalDegree
        omega

/-- Iterated differentiation of order `l` maps `Module.polyFunSubmodule Vec2 k` into
`Module.polyFunSubmodule Vec2 (k - l)`. -/
theorem iteratedPartial2D_mem_polyFunSubmodule_sub {k l : ℕ} {q : Vec2 → ℝ}
    (hq : q ∈ Module.polyFunSubmodule Vec2 k) (α : Fin l → Fin 2) :
    iteratedPartial2D α q ∈ Module.polyFunSubmodule Vec2 (k - l) := by
  obtain ⟨P, hP, hqP⟩ := Module.mem_polyFunSubmodule_euclidean_iff.mp hq
  rw [MvPolynomial.mem_restrictTotalDegree] at hP
  have hq_eq : q = fun y : Vec2 ↦ MvPolynomial.eval y.ofLp P := funext hqP
  rw [hq_eq, iteratedPartial2D_eval_mvPolynomial]
  refine Module.mem_polyFunSubmodule_euclidean_iff.mpr ⟨iteratedPDeriv α P, ?_, fun _ ↦ rfl⟩
  rw [MvPolynomial.mem_restrictTotalDegree]
  rcases iteratedPDeriv_eq_zero_or_totalDegree_add_le α P with h0 | hdeg
  · simp [h0]
  · omega

/-- Iterated differentiation preserves `Module.polyFunSubmodule Vec2 k`. -/
theorem iteratedPartial2D_mem_polyFunSubmodule {k l : ℕ} {q : Vec2 → ℝ}
    (hq : q ∈ Module.polyFunSubmodule Vec2 k) (α : Fin l → Fin 2) :
    iteratedPartial2D α q ∈ Module.polyFunSubmodule Vec2 k :=
  Module.polyFunSubmodule_mono (Nat.sub_le k l) (iteratedPartial2D_mem_polyFunSubmodule_sub hq α)

/-- Every iterated partial derivative of order `l > k` vanishes identically on
`Module.polyFunSubmodule Vec2 k`. -/
theorem iteratedPartial2D_eq_zero_of_lt {k l : ℕ} (hkl : k < l) {q : Vec2 → ℝ}
    (hq : q ∈ Module.polyFunSubmodule Vec2 k) (α : Fin l → Fin 2) :
    iteratedPartial2D α q = 0 := by
  obtain ⟨P, hP, hqP⟩ := Module.mem_polyFunSubmodule_euclidean_iff.mp hq
  rw [MvPolynomial.mem_restrictTotalDegree] at hP
  have hq_eq : q = fun y : Vec2 ↦ MvPolynomial.eval y.ofLp P := funext hqP
  rw [hq_eq, iteratedPartial2D_eval_mvPolynomial]
  rcases iteratedPDeriv_eq_zero_or_totalDegree_add_le α P with h0 | hdeg
  · ext x; simp [h0]
  · omega

/-- Additivity of `iteratedPartial2D` on `Module.polyFunSubmodule Vec2 k`. -/
theorem iteratedPartial2D_add_poly {k l : ℕ} {q₁ q₂ : Vec2 → ℝ}
    (hq₁ : q₁ ∈ Module.polyFunSubmodule Vec2 k) (hq₂ : q₂ ∈ Module.polyFunSubmodule Vec2 k)
    (α : Fin l → Fin 2) :
    iteratedPartial2D α (q₁ + q₂) = iteratedPartial2D α q₁ + iteratedPartial2D α q₂ := by
  obtain ⟨P₁, _, h₁⟩ := Module.mem_polyFunSubmodule_euclidean_iff.mp hq₁
  obtain ⟨P₂, _, h₂⟩ := Module.mem_polyFunSubmodule_euclidean_iff.mp hq₂
  have heq₁ : q₁ = fun y : Vec2 ↦ MvPolynomial.eval y.ofLp P₁ := funext h₁
  have heq₂ : q₂ = fun y : Vec2 ↦ MvPolynomial.eval y.ofLp P₂ := funext h₂
  have hsum : q₁ + q₂ = fun y : Vec2 ↦ MvPolynomial.eval y.ofLp (P₁ + P₂) := by
    ext y; simp [heq₁, heq₂]
  rw [hsum, heq₁, heq₂, iteratedPartial2D_eval_mvPolynomial,
    iteratedPartial2D_eval_mvPolynomial, iteratedPartial2D_eval_mvPolynomial, iteratedPDeriv_add]
  ext x; simp

/-- Scalar-multiplication linearity of `iteratedPartial2D` on `Module.polyFunSubmodule Vec2 k`. -/
theorem iteratedPartial2D_smul_poly {k l : ℕ} (c : ℝ) {q : Vec2 → ℝ}
    (hq : q ∈ Module.polyFunSubmodule Vec2 k) (α : Fin l → Fin 2) :
    iteratedPartial2D α (c • q) = c • iteratedPartial2D α q := by
  obtain ⟨P, _, hP⟩ := Module.mem_polyFunSubmodule_euclidean_iff.mp hq
  have heq : q = fun y : Vec2 ↦ MvPolynomial.eval y.ofLp P := funext hP
  have hsmul : c • q = fun y : Vec2 ↦ MvPolynomial.eval y.ofLp (c • P) := by
    ext y; simp [heq, MvPolynomial.smul_eq_C_mul]
  rw [hsmul, heq, iteratedPartial2D_eval_mvPolynomial, iteratedPartial2D_eval_mvPolynomial,
    iteratedPDeriv_smul]
  ext x; simp [MvPolynomial.smul_eq_C_mul]

/-- Subtraction linearity of `iteratedPartial2D` on `Module.polyFunSubmodule Vec2 k`. -/
theorem iteratedPartial2D_sub_poly {k l : ℕ} {q₁ q₂ : Vec2 → ℝ}
    (hq₁ : q₁ ∈ Module.polyFunSubmodule Vec2 k) (hq₂ : q₂ ∈ Module.polyFunSubmodule Vec2 k)
    (α : Fin l → Fin 2) :
    iteratedPartial2D α (q₁ - q₂) = iteratedPartial2D α q₁ - iteratedPartial2D α q₂ := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ q₂,
    iteratedPartial2D_add_poly hq₁ (Submodule.smul_mem _ (-1) hq₂),
    iteratedPartial2D_smul_poly (-1) hq₂, neg_one_smul, sub_eq_add_neg]

/-- Every iterated partial derivative of `q ∈ Module.polyFunSubmodule Vec2 k` is continuous. -/
theorem continuous_iteratedPartial2D_of_mem_polyFunSubmodule {k l : ℕ} {q : Vec2 → ℝ}
    (hq : q ∈ Module.polyFunSubmodule Vec2 k) (α : Fin l → Fin 2) :
    Continuous (iteratedPartial2D α q) :=
  continuous_of_mem_polyFunSubmodule (iteratedPartial2D_mem_polyFunSubmodule hq α)

/-- Every iterated partial derivative of `q ∈ Module.polyFunSubmodule Vec2 k` is `C^∞`-smooth. -/
theorem contDiff_iteratedPartial2D_of_mem_polyFunSubmodule {k l : ℕ} {q : Vec2 → ℝ}
    (hq : q ∈ Module.polyFunSubmodule Vec2 k) (α : Fin l → Fin 2) :
    ContDiff ℝ (⊤ : ℕ∞) (iteratedPartial2D α q) :=
  (FiniteElement.analyticOnNhd_of_mem_polyFunSubmodule
    (iteratedPartial2D_mem_polyFunSubmodule hq α)).contDiff

/-- When `m ≤ l`, any multi-index `α : Fin l → Fin 2` splits into a prefix
`β : Fin (l - m) → Fin 2` and a suffix `γ : Fin m → Fin 2` such that
`iteratedPartial2D α φ = iteratedPartial2D β (iteratedPartial2D γ φ)`. -/
theorem exists_split_iteratedPartial2D_of_le {m l : ℕ} (hml : m ≤ l) (α : Fin l → Fin 2) :
    ∃ (β : Fin (l - m) → Fin 2) (γ : Fin m → Fin 2),
      ∀ φ : Vec2 → ℝ, iteratedPartial2D α φ = iteratedPartial2D β (iteratedPartial2D γ φ) := by
  induction l with
  | zero =>
    obtain rfl : m = 0 := Nat.eq_zero_of_le_zero hml
    exact ⟨Fin.elim0, α, fun _ ↦ rfl⟩
  | succ l ih =>
    rcases eq_or_lt_of_le hml with rfl | hlt
    · refine ⟨fun i ↦ Fin.elim0 (Nat.sub_self (l + 1) ▸ i), α, fun φ ↦ ?_⟩
      have hcast : ∀ (d : ℕ) (hd : d = 0) (δ : Fin d → Fin 2),
          iteratedPartial2D δ (iteratedPartial2D α φ) = iteratedPartial2D α φ := by
        rintro d rfl δ; rfl
      exact (hcast _ (Nat.sub_self (l + 1)) _).symm
    · have hml' : m ≤ l := Nat.le_of_lt_succ hlt
      obtain ⟨β', γ, hsplit⟩ := ih hml' (fun j ↦ α j.succ)
      have hsub : l + 1 - m = (l - m) + 1 := Nat.succ_sub hml'
      let β₀ : Fin ((l - m) + 1) → Fin 2 := Fin.cons (α 0) β'
      refine ⟨fun i ↦ β₀ (i.cast hsub), γ, fun φ ↦ ?_⟩
      have hstep : iteratedPartial2D α φ = iteratedPartial2D β₀ (iteratedPartial2D γ φ) := by
        rw [iteratedPartial2D_succ, iteratedPartial2D_succ]
        simp only [β₀, Fin.cons_zero, Fin.cons_succ]
        rw [hsplit φ]
      rw [hstep]
      have hcast : ∀ (d₁ d₂ : ℕ) (hd : d₁ = d₂) (δ : Fin d₂ → Fin 2) (ψ : Vec2 → ℝ),
          iteratedPartial2D (fun i : Fin d₁ ↦ δ (i.cast hd)) ψ = iteratedPartial2D δ ψ := by
        rintro d₁ d₂ rfl δ ψ; rfl
      exact (hcast _ _ hsub β₀ (iteratedPartial2D γ φ)).symm

/-- Order-`0` multi-index sum of squares equals `(φ x) ^ 2`. -/
theorem sum_sq_iteratedPartial2D_zero (φ : Vec2 → ℝ) (x : Vec2) :
    ∑ α : Fin 0 → Fin 2, (iteratedPartial2D α φ x) ^ 2 = (φ x) ^ 2 := by
  rw [Fintype.sum_unique]; rfl

/-- Order-`1` multi-index sum of squares equals `‖grad2D φ x‖ ^ 2`. -/
theorem sum_sq_iteratedPartial2D_one (φ : Vec2 → ℝ) (x : Vec2) :
    ∑ α : Fin 1 → Fin 2, (iteratedPartial2D α φ x) ^ 2 = ‖grad2D φ x‖ ^ 2 := by
  rw [← (Equiv.funUnique (Fin 1) (Fin 2)).symm.sum_comp, Fin.sum_univ_two, norm_sq_eq_coord_sum,
    grad2D_zero, grad2D_one]
  have h0 : iteratedPartial2D ((Equiv.funUnique (Fin 1) (Fin 2)).symm 0) φ x = partialX φ x := by
    rw [iteratedPartial2D_succ_zero rfl]; rfl
  have h1 : iteratedPartial2D ((Equiv.funUnique (Fin 1) (Fin 2)).symm 1) φ x = partialY φ x := by
    rw [iteratedPartial2D_succ_one rfl]; rfl
  rw [h0, h1]

/-- Order-`2` multi-index sum of squares equals the Frobenius norm squared of all four second
partials `(∂_x ∂_x φ)² + (∂_x ∂_y φ)² + (∂_y ∂_x φ)² + (∂_y ∂_y φ)²`. -/
theorem sum_sq_iteratedPartial2D_two (φ : Vec2 → ℝ) (x : Vec2) :
    ∑ α : Fin 2 → Fin 2, (iteratedPartial2D α φ x) ^ 2 =
      (partialX (partialX φ) x) ^ 2 + (partialX (partialY φ) x) ^ 2 +
        (partialY (partialX φ) x) ^ 2 + (partialY (partialY φ) x) ^ 2 := by
  rw [← (finTwoArrowEquiv (Fin 2)).symm.sum_comp, Fintype.sum_prod_type, Fin.sum_univ_two,
    Fin.sum_univ_two, Fin.sum_univ_two]
  have h00 : iteratedPartial2D ((finTwoArrowEquiv (Fin 2)).symm (0, 0)) φ x =
      partialX (partialX φ) x := by
    rw [iteratedPartial2D_succ_zero rfl, iteratedPartial2D_succ_zero rfl]; rfl
  have h01 : iteratedPartial2D ((finTwoArrowEquiv (Fin 2)).symm (0, 1)) φ x =
      partialX (partialY φ) x := by
    rw [iteratedPartial2D_succ_zero rfl, iteratedPartial2D_succ_one rfl]; rfl
  have h10 : iteratedPartial2D ((finTwoArrowEquiv (Fin 2)).symm (1, 0)) φ x =
      partialY (partialX φ) x := by
    rw [iteratedPartial2D_succ_one rfl, iteratedPartial2D_succ_zero rfl]; rfl
  have h11 : iteratedPartial2D ((finTwoArrowEquiv (Fin 2)).symm (1, 1)) φ x =
      partialY (partialY φ) x := by
    rw [iteratedPartial2D_succ_one rfl, iteratedPartial2D_succ_one rfl]; rfl
  rw [h00, h01, h10, h11]; ring

/-- Pointwise Cauchy–Schwarz bound for the directional Hessian vector `(D²φ(x)) n` when `‖n‖ ≤ 1`.
-/
theorem norm_sq_hessianNormal_le_sum_sq_iteratedPartial2D_two (φ : Vec2 → ℝ) {n : Vec2}
    (hn : ‖n‖ ≤ 1) (x : Vec2) :
    (partialX (partialX φ) x * n 0 + partialX (partialY φ) x * n 1) ^ 2 +
      (partialY (partialX φ) x * n 0 + partialY (partialY φ) x * n 1) ^ 2 ≤
      ∑ α : Fin 2 → Fin 2, (iteratedPartial2D α φ x) ^ 2 := by
  have hn_sq : (n 0) ^ 2 + (n 1) ^ 2 ≤ 1 := by
    rw [← norm_sq_eq_coord_sum]; nlinarith [norm_nonneg n]
  have hcs : ∀ a b : ℝ, (a * n 0 + b * n 1) ^ 2 ≤ a ^ 2 + b ^ 2 := fun a b ↦ by
    have h1 : (a * n 0 + b * n 1) ^ 2 ≤ (a ^ 2 + b ^ 2) * ((n 0) ^ 2 + (n 1) ^ 2) := by
      nlinarith [sq_nonneg (a * n 1 - b * n 0)]
    exact h1.trans (mul_le_of_le_one_right (by positivity) hn_sq)
  rw [sum_sq_iteratedPartial2D_two]
  linarith [hcs (partialX (partialX φ) x) (partialX (partialY φ) x),
    hcs (partialY (partialX φ) x) (partialY (partialY φ) x)]

/-! #### Multi-Index Polynomial Differentiation Helpers -/

/-- Coordinate partial differentiation preserves `Module.polyFunSubmodule Vec2 k`. -/
theorem coordPartial2D_mem_polyFunSubmodule {k : ℕ} {g : Vec2 → ℝ}
    (hg : g ∈ Module.polyFunSubmodule Vec2 k) (j : Fin 2) :
    coordPartial2D j g ∈ Module.polyFunSubmodule Vec2 k := by
  fin_cases j
  · exact iteratedPartial2D_mem_polyFunSubmodule hg (fun _ : Fin 1 ↦ 0)
  · exact iteratedPartial2D_mem_polyFunSubmodule hg (fun _ : Fin 1 ↦ 1)

/-- One-step decomposition
`iteratedPartial2D (Fin.cons j γ) φ = coordPartial2D j (iteratedPartial2D γ φ)`. -/
theorem iteratedPartial2D_cons {l : ℕ} (j : Fin 2) (γ : Fin l → Fin 2) (φ : Vec2 → ℝ) :
    iteratedPartial2D (Fin.cons j γ) φ = coordPartial2D j (iteratedPartial2D γ φ) := by
  rw [iteratedPartial2D_succ_eq_coordPartial2D]; rfl

/-- Commutativity of `coordPartial2D` and `iteratedPartial2D` on `Module.polyFunSubmodule Vec2 k`.
-/
theorem coordPartial2D_iteratedPartial2D_comm {k l : ℕ} (i : Fin 2) (α : Fin l → Fin 2)
    {q : Vec2 → ℝ} (hq : q ∈ Module.polyFunSubmodule Vec2 k) :
    coordPartial2D i (iteratedPartial2D α q) = iteratedPartial2D α (coordPartial2D i q) := by
  obtain ⟨P, _, hP⟩ := Module.mem_polyFunSubmodule_euclidean_iff.mp hq
  have hq_eq : q = fun y : Vec2 ↦ MvPolynomial.eval y.ofLp P := funext hP
  have hco : coordPartial2D i (fun y : Vec2 ↦ MvPolynomial.eval y.ofLp P) =
      fun x : Vec2 ↦ MvPolynomial.eval x.ofLp (MvPolynomial.pderiv i P) := by
    ext x; exact coordPartial2D_eval_mvPolynomial i P x
  rw [hq_eq, iteratedPartial2D_eval_mvPolynomial, hco, iteratedPartial2D_eval_mvPolynomial]
  have hcomm_pderiv : ∀ {m : ℕ} (β : Fin m → Fin 2) (R : MvPolynomial (Fin 2) ℝ),
      MvPolynomial.pderiv i (iteratedPDeriv β R) = iteratedPDeriv β (MvPolynomial.pderiv i R) := by
    intro m β R; induction m with
    | zero => rfl
    | succ m ih => simp only [iteratedPDeriv]; rw [MvPolynomial.pderiv_comm i (β 0), ih]
  ext x
  rw [coordPartial2D_eval_mvPolynomial, hcomm_pderiv α P]

/-- Linearity of `iteratedPartial2D` on 2-term linear combinations of polynomials. -/
theorem iteratedPartial2D_linear_comb {k l : ℕ} (α : Fin l → Fin 2)
    {g : Fin 2 → Vec2 → ℝ} (hg : ∀ j : Fin 2, g j ∈ Module.polyFunSubmodule Vec2 k)
    (c : Fin 2 → ℝ) :
    iteratedPartial2D α (fun u ↦ ∑ j : Fin 2, c j * g j u) =
      fun u ↦ ∑ j : Fin 2, c j * iteratedPartial2D α (g j) u := by
  have hadd : (fun u ↦ ∑ j : Fin 2, c j * g j u) = (c 0 • g 0) + (c 1 • g 1) := by
    ext u; simp [Fin.sum_univ_two, smul_eq_mul]
  rw [hadd, iteratedPartial2D_add_poly (Submodule.smul_mem _ _ (hg 0))
    (Submodule.smul_mem _ _ (hg 1)), iteratedPartial2D_smul_poly (c 0) (hg 0),
    iteratedPartial2D_smul_poly (c 1) (hg 1)]
  ext u; simp [Fin.sum_univ_two, smul_eq_mul]

/-- Exact value of the all-`0` iterated partial derivative of order `s` on `x ↦ (x 0) ^ l`
(`(l.descFactorial s : ℝ) * (x 0) ^ (l - s)`). -/
theorem iteratedPartial2D_coordZero_pow_zeros (s l : ℕ) (x : Vec2) :
    iteratedPartial2D (fun _ : Fin s ↦ (0 : Fin 2)) (fun y : Vec2 ↦ (y 0) ^ l) x =
      (l.descFactorial s : ℝ) * (x 0) ^ (l - s) := by
  have hP : (fun y : Vec2 ↦ (y 0) ^ l) =
      fun y : Vec2 ↦ MvPolynomial.eval y.ofLp ((MvPolynomial.X 0) ^ l) := by
    ext y; simp
  rw [hP, iteratedPartial2D_eval_mvPolynomial]
  have hpd : ∀ (m : ℕ) (α : Fin m → Fin 2), (∀ i, α i = 0) →
      iteratedPDeriv α ((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ) ^ l) =
        MvPolynomial.C (l.descFactorial m : ℝ) * (MvPolynomial.X 0) ^ (l - m) := by
    intro m; induction m with
    | zero => intro α _; simp [iteratedPDeriv]
    | succ m ih =>
      intro α hα
      change MvPolynomial.pderiv (α 0)
        (iteratedPDeriv (fun j ↦ α j.succ) ((MvPolynomial.X 0) ^ l)) = _
      rw [ih (fun j ↦ α j.succ) (fun j ↦ hα j.succ), hα 0, MvPolynomial.pderiv_C_mul,
        MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_self, mul_one]
      have hsub : l - m - 1 = l - (m + 1) := by omega
      rw [hsub]
      by_cases hlm : m < l
      · have hcast : (l.descFactorial (m + 1) : ℝ) =
            (l.descFactorial m : ℝ) * ((l - m : ℕ) : ℝ) := by
          rw [Nat.descFactorial_succ, mul_comm, Nat.cast_mul]
        rw [hcast, map_mul, mul_assoc]; simp
      · have hzero : l - m = 0 := Nat.sub_eq_zero_of_le (not_lt.mp hlm)
        have hzero1 : l.descFactorial (m + 1) = 0 :=
          Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
        rw [hzero, hzero1]; simp
  rw [hpd s (fun _ ↦ 0) (fun _ ↦ rfl)]
  simp

end MultiIndexCalculus

/-! ### 2. Local Polynomial and Broken-Polynomial Sobolev Seminorms -/

section LocalSobolevSeminorms

/-- Local $W^{l, p}(K)$ Sobolev seminorm on a planar affine triangle `K`. -/
noncomputable def polySobolevSeminorm2D (K : Affine.Triangle ℝ Vec2) (l : ℕ) (p : ℝ≥0∞)
    (q : Vec2 → ℝ) : ℝ :=
  if p = ⊤ then
    Finset.univ.sup' Finset.univ_nonempty fun α : Fin l → Fin 2 ↦
      FiniteElement.supNormOn K.closedInterior (iteratedPartial2D α q)
  else
    (∑ α : Fin l → Fin 2,
      ∫ x in K.closedInterior, |iteratedPartial2D α q x| ^ p.toReal) ^ (p.toReal)⁻¹

theorem polySobolevSeminorm2D_def (K : Affine.Triangle ℝ Vec2) (l : ℕ) (p : ℝ≥0∞)
    (q : Vec2 → ℝ) :
    polySobolevSeminorm2D K l p q =
      if p = ⊤ then
        Finset.univ.sup' Finset.univ_nonempty fun α : Fin l → Fin 2 ↦
          FiniteElement.supNormOn K.closedInterior (iteratedPartial2D α q)
      else
        (∑ α : Fin l → Fin 2,
          ∫ x in K.closedInterior, |iteratedPartial2D α q x| ^ p.toReal) ^ (p.toReal)⁻¹ := rfl

@[simp, grind =]
theorem polySobolevSeminorm2D_top (K : Affine.Triangle ℝ Vec2) (l : ℕ) (q : Vec2 → ℝ) :
    polySobolevSeminorm2D K l ⊤ q =
      Finset.univ.sup' Finset.univ_nonempty fun α : Fin l → Fin 2 ↦
        FiniteElement.supNormOn K.closedInterior (iteratedPartial2D α q) := by
  rw [polySobolevSeminorm2D_def]; simp

/-- Evaluation of `polySobolevSeminorm2D K l p q` for finite exponents `p ≠ ⊤`. -/
theorem polySobolevSeminorm2D_of_ne_top (K : Affine.Triangle ℝ Vec2) (l : ℕ) {p : ℝ≥0∞}
    (hp : p ≠ ⊤) (q : Vec2 → ℝ) :
    polySobolevSeminorm2D K l p q =
      (∑ α : Fin l → Fin 2,
        ∫ x in K.closedInterior, |iteratedPartial2D α q x| ^ p.toReal) ^ (p.toReal)⁻¹ := by
  rw [polySobolevSeminorm2D_def]; split_ifs with h; · exact (hp h).elim
  · rfl

/-- `polySobolevSeminorm2D` is nonnegative for every `K`, `l`, `p`, and `q`. -/
theorem polySobolevSeminorm2D_nonneg (K : Affine.Triangle ℝ Vec2) (l : ℕ) (p : ℝ≥0∞)
    (q : Vec2 → ℝ) : 0 ≤ polySobolevSeminorm2D K l p q := by
  by_cases hp : p = ⊤
  · subst hp; rw [polySobolevSeminorm2D_top]
    exact (FiniteElement.supNormOn_nonneg _).trans
      (Finset.le_sup' (fun α : Fin l → Fin 2 ↦
        FiniteElement.supNormOn K.closedInterior (iteratedPartial2D α q))
        (Finset.mem_univ (fun _ ↦ 0)))
  · rw [polySobolevSeminorm2D_of_ne_top K l hp]
    refine Real.rpow_nonneg (Finset.sum_nonneg fun α _ ↦ ?_) _
    exact integral_nonneg fun x ↦ Real.rpow_nonneg (abs_nonneg _) _

@[simp]
theorem polySobolevSeminorm2D_zero_fun (K : Affine.Triangle ℝ Vec2) (l : ℕ) {p : ℝ≥0∞}
    (hp : 1 ≤ p) : polySobolevSeminorm2D K l p 0 = 0 := by
  by_cases htop : p = ⊤
  · subst htop; rw [polySobolevSeminorm2D_top]; simp
  · have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' htop
    rw [polySobolevSeminorm2D_of_ne_top K l htop]
    have hsum : (∑ α : Fin l → Fin 2,
        ∫ x in K.closedInterior, |iteratedPartial2D α (0 : Vec2 → ℝ) x| ^ p.toReal) = 0 :=
      Finset.sum_eq_zero fun α _ ↦ by simp [Real.zero_rpow hp_pos.ne']
    rw [hsum, Real.zero_rpow (inv_pos.mpr hp_pos).ne']

/-- Elementwise broken-polynomial $W^{l, p}(K)$ Sobolev seminorm of
`v : brokenPolySubmodule D mesh k` on `K`. -/
noncomputable def brokenSobolevSeminorm2D (D : Set Vec2)
    (mesh : Finset (Affine.Triangle ℝ Vec2)) (k l : ℕ) (p : ℝ≥0∞)
    (v : brokenPolySubmodule D mesh k) (K : Affine.Triangle ℝ Vec2) : ℝ :=
  polySobolevSeminorm2D K l p (cellPoly D mesh k v K)

theorem brokenSobolevSeminorm2D_def (D : Set Vec2) (mesh : Finset (Affine.Triangle ℝ Vec2))
    (k l : ℕ) (p : ℝ≥0∞) (v : brokenPolySubmodule D mesh k) (K : Affine.Triangle ℝ Vec2) :
    brokenSobolevSeminorm2D D mesh k l p v K =
      polySobolevSeminorm2D K l p (cellPoly D mesh k v K) := rfl

/-- `brokenSobolevSeminorm2D` is nonnegative for every broken polynomial `v` and triangle `K`. -/
theorem brokenSobolevSeminorm2D_nonneg (D : Set Vec2) (mesh : Finset (Affine.Triangle ℝ Vec2))
    (k l : ℕ) (p : ℝ≥0∞) (v : brokenPolySubmodule D mesh k) (K : Affine.Triangle ℝ Vec2) :
    0 ≤ brokenSobolevSeminorm2D D mesh k l p v K :=
  polySobolevSeminorm2D_nonneg K l p _

/-- Squared $H^l(K)$ (`p = 2`) polynomial Sobolev seminorm as the sum of $L^2(K)$ integrals of
all order-`l` partial derivatives. -/
theorem polySobolevSeminorm2D_sq_two (K : Affine.Triangle ℝ Vec2) (l : ℕ) (q : Vec2 → ℝ) :
    (polySobolevSeminorm2D K l 2 q) ^ 2 =
      ∑ α : Fin l → Fin 2, ∫ x in K.closedInterior, (iteratedPartial2D α q x) ^ 2 := by
  rw [polySobolevSeminorm2D_of_ne_top K l (by simp), ENNReal.toReal_ofNat]
  have hterm : ∀ α : Fin l → Fin 2,
      (∫ x in K.closedInterior, |iteratedPartial2D α q x| ^ (2 : ℝ)) =
        ∫ x in K.closedInterior, (iteratedPartial2D α q x) ^ 2 := fun α ↦ by
    congr 1; ext x; rw [Real.rpow_two, sq_abs]
  simp_rw [hterm]
  have hnn : 0 ≤ ∑ α : Fin l → Fin 2,
      ∫ x in K.closedInterior, (iteratedPartial2D α q x) ^ 2 :=
    Finset.sum_nonneg fun α _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  rw [← Real.rpow_two, ← Real.rpow_mul hnn, inv_mul_cancel₀ two_ne_zero, Real.rpow_one]

/-- Squared $L^2(K)$ (`l = 0`, `p = 2`) polynomial seminorm equals
`∫ x in K.closedInterior, q x ^ 2`. -/
theorem polySobolevSeminorm2D_zero_two_sq (K : Affine.Triangle ℝ Vec2) (q : Vec2 → ℝ) :
    (polySobolevSeminorm2D K 0 2 q) ^ 2 = ∫ x in K.closedInterior, (q x) ^ 2 := by
  rw [polySobolevSeminorm2D_sq_two, Fintype.sum_unique, iteratedPartial2D_zero]

/-- Squared $H^1(K)$ (`l = 1`, `p = 2`) polynomial seminorm equals
`∫ x in K.closedInterior, ‖grad2D q x‖ ^ 2` for `q ∈ Module.polyFunSubmodule Vec2 k`. -/
theorem polySobolevSeminorm2D_one_two_sq (K : Affine.Triangle ℝ Vec2) {k : ℕ} {q : Vec2 → ℝ}
    (hq : q ∈ Module.polyFunSubmodule Vec2 k) :
    (polySobolevSeminorm2D K 1 2 q) ^ 2 = ∫ x in K.closedInterior, ‖grad2D q x‖ ^ 2 := by
  rw [polySobolevSeminorm2D_sq_two, ← (Equiv.funUnique (Fin 1) (Fin 2)).symm.sum_comp,
    Fin.sum_univ_two]
  have h0 : iteratedPartial2D ((Equiv.funUnique (Fin 1) (Fin 2)).symm 0) q = partialX q := by
    rw [iteratedPartial2D_succ_zero rfl]; rfl
  have h1 : iteratedPartial2D ((Equiv.funUnique (Fin 1) (Fin 2)).symm 1) q = partialY q := by
    rw [iteratedPartial2D_succ_one rfl]; rfl
  have hint0 : IntegrableOn (fun x ↦ (partialX q x) ^ 2) K.closedInterior volume := by
    rw [← h0]
    exact ((continuous_iteratedPartial2D_of_mem_polyFunSubmodule hq _).pow 2
      ).continuousOn.integrableOn_compact K.isCompact_closedInterior
  have hint1 : IntegrableOn (fun x ↦ (partialY q x) ^ 2) K.closedInterior volume := by
    rw [← h1]
    exact ((continuous_iteratedPartial2D_of_mem_polyFunSubmodule hq _).pow 2
      ).continuousOn.integrableOn_compact K.isCompact_closedInterior
  rw [h0, h1, ← integral_add hint0 hint1]
  refine setIntegral_congr_fun K.isClosed_closedInterior.measurableSet fun x _ ↦ ?_
  rw [norm_sq_eq_coord_sum, grad2D_zero, grad2D_one]

end LocalSobolevSeminorms

end NumericalAnalysis.DiscontinuousGalerkin
