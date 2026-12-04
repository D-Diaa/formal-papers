module

public import PaperLib.Optimization.Conic.JointNumericalRange.LowerEnvelope
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Data.EReal.Basic
public import Mathlib.Topology.Order.LocalExtr

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Topology.Order.Compact

/-!
# Thermodynamic Barrier, Minimizer Sets, and Inverse Minimum Eigenvalue

This module develops a reusable, universe-polymorphic variational-analysis framework for
non-convex potentials and second-order curvature quantities:

- Global minimizers, local minimizers, and strict local non-global minimizers of a real-valued
  function on a topological space, together with closedness, compactness, and existence under
  coercivity (`Filter.Tendsto f (Filter.cocompact X) Filter.atTop`).
- The extended-real thermodynamic barrier
  $$\Delta(f) = \inf_{x \in \mathrm{SLM}(f)} \bigl(f(x) - \inf_y f(y)\bigr)$$
  in $\overline{\mathbb{R}}$, measuring the lowest excess height of a non-global local minimum
  above the global infimum, together with the real-valued exponential decay weight
  $\exp(-c / \varepsilon) \in [0, \infty)$ for extended-real $c \in \overline{\mathbb{R}}$.
- The inverse minimum eigenvalue $\lambda_{\min}(P)^{-1} \in [0, \infty]$ of a real symmetric
  matrix, extending `PaperLib.Optimization.minEigenvalue`, its characterization of positive
  definiteness, and the determinant lower bound $\lambda_{\min}(P)^{|n|} \le \det(P)$ for positive
  semidefinite matrices.
- Non-degenerate concrete witnesses: an asymmetric quartic double-well potential on $\mathbb{R}$
  with unique global minimum, unique non-global local minimum, and exact barrier $9$, and an
  explicit positive-definite $2 \times 2$ diagonal matrix.

All results are proved under standard Lean axioms.

## Main declarations

- `Optimization.globalMinimizers`, `Optimization.localMinimizers`,
  `Optimization.strictLocalNonGlobalMinimizers`: global, local, and non-global local minimizer
  sets with membership characterizations, closedness, compactness, and coercive existence.
- `Optimization.thermodynamicBarrier`, `Optimization.expNegDiv`: extended-real thermodynamic
  barrier $\Delta(f) \in \overline{\mathbb{R}}$ and real-valued exponential decay weight
  $\exp(-c / \varepsilon) \in [0, \infty)$.
- `Optimization.invMinEigenvalue`: inverse minimum eigenvalue
  $\lambda_{\min}(P)^{-1} \in [0, \infty]$ of a symmetric matrix, positive-definiteness
  equivalence, and the determinant lower bound $\lambda_{\min}(P)^{|n|} \le \det(P)$.
- `Optimization.asymmetricDoubleWell`, `Optimization.thermodynamicBarrier_asymmetricDoubleWell`,
  `Optimization.expNegDiv_thermodynamicBarrier_asymmetricDoubleWell`,
  `Optimization.exists_posDef_invMinEigenvalue_fin2`: concrete double-well and positive-definite
  matrix witnesses.

## Source correspondence

- Section (`\label{tbar:sec-main}`): overview of variational minimizer and spectral barrier API.
- Subsection (`\label{tbar:subsec-minimizers}`), Definition (`\label{tbar:def-minimizers}`),
  Proposition (`\label{tbar:prop-minimizers-basic}`), Theorem (`\label{tbar:thm-coercive}`):
  `Optimization.globalMinimizers`, `Optimization.localMinimizers`,
  `Optimization.strictLocalNonGlobalMinimizers`, and coercivity theorems.
- Subsection (`\label{tbar:subsec-barrier}`), Definition (`\label{tbar:def-barrier-exp}`),
  Proposition (`\label{tbar:prop-barrier-exp}`): `Optimization.thermodynamicBarrier`,
  `Optimization.expNegDiv`, and positivity/monotonicity properties.
- Subsection (`\label{tbar:subsec-spectral}`), Proposition (`\label{tbar:prop-definiteness}`),
  Definition (`\label{tbar:def-inv-min-eig}`), Theorem (`\label{tbar:thm-spectral-det}`):
  `Optimization.invMinEigenvalue`, definiteness equivalences, and determinant lower bound.
- Subsection (`\label{tbar:subsec-witnesses}`), Examples (`\label{tbar:ex-double-well}`,
  `\label{tbar:ex-matrix}`): `Optimization.asymmetricDoubleWell`,
  `Optimization.thermodynamicBarrier_asymmetricDoubleWell`,
  `Optimization.expNegDiv_thermodynamicBarrier_asymmetricDoubleWell`,
  `Optimization.exists_posDef_invMinEigenvalue_fin2`.
-/

open Filter Matrix PaperLib.Optimization Topology
open scoped ENNReal

public section

namespace Optimization

/-! ### Minimizer sets and coercivity -/

/-- The set of global minimizers of a real-valued function `f`. -/
def globalMinimizers {X : Type*} (f : X → ℝ) : Set X :=
  {x | IsMinOn f Set.univ x}

/-- Definitional unfolding of `globalMinimizers`. -/
theorem globalMinimizers_def {X : Type*} (f : X → ℝ) :
    globalMinimizers f = {x | IsMinOn f Set.univ x} := by
  rfl

/-- Membership characterization for `globalMinimizers`. -/
@[simp, grind =]
theorem mem_globalMinimizers_iff {X : Type*} {f : X → ℝ} {x : X} :
    x ∈ globalMinimizers f ↔ IsMinOn f Set.univ x := by
  rfl

/-- Pointwise inequality characterization of global minimizers. -/
theorem mem_globalMinimizers_iff_forall {X : Type*} {f : X → ℝ} {x : X} :
    x ∈ globalMinimizers f ↔ ∀ y, f x ≤ f y := by
  simp [mem_globalMinimizers_iff, IsMinOn, IsMinFilter]

/-- The set of local minimizers of a real-valued function `f` on a topological space. -/
def localMinimizers {X : Type*} [TopologicalSpace X] (f : X → ℝ) : Set X :=
  {x | IsLocalMin f x}

/-- Definitional unfolding of `localMinimizers`. -/
theorem localMinimizers_def {X : Type*} [TopologicalSpace X] (f : X → ℝ) :
    localMinimizers f = {x | IsLocalMin f x} := by
  rfl

/-- Membership characterization for `localMinimizers`. -/
@[simp, grind =]
theorem mem_localMinimizers_iff {X : Type*} [TopologicalSpace X] {f : X → ℝ} {x : X} :
    x ∈ localMinimizers f ↔ IsLocalMin f x := by
  rfl

/-- The set of local minimizers of `f` that are not global minimizers. -/
def strictLocalNonGlobalMinimizers {X : Type*} [TopologicalSpace X] (f : X → ℝ) : Set X :=
  {x | IsLocalMin f x ∧ ¬ IsMinOn f Set.univ x}

/-- Definitional unfolding of `strictLocalNonGlobalMinimizers`. -/
theorem strictLocalNonGlobalMinimizers_def {X : Type*} [TopologicalSpace X] (f : X → ℝ) :
    strictLocalNonGlobalMinimizers f = {x | IsLocalMin f x ∧ ¬ IsMinOn f Set.univ x} := by
  rfl

/-- Membership characterization for `strictLocalNonGlobalMinimizers`. -/
@[simp, grind =]
theorem mem_strictLocalNonGlobalMinimizers_iff {X : Type*} [TopologicalSpace X]
    {f : X → ℝ} {x : X} :
    x ∈ strictLocalNonGlobalMinimizers f ↔ IsLocalMin f x ∧ ¬ IsMinOn f Set.univ x := by
  rfl

/-- Strict local non-global minimizers form the set difference of local and global minimizers. -/
theorem strictLocalNonGlobalMinimizers_eq_diff {X : Type*} [TopologicalSpace X] (f : X → ℝ) :
    strictLocalNonGlobalMinimizers f = localMinimizers f \ globalMinimizers f := by
  rfl

/-- Every global minimizer is a local minimizer. -/
theorem globalMinimizers_subset_localMinimizers {X : Type*} [TopologicalSpace X] (f : X → ℝ) :
    globalMinimizers f ⊆ localMinimizers f := by
  intro x hx
  rw [mem_localMinimizers_iff]
  rw [mem_globalMinimizers_iff_forall] at hx
  exact Filter.Eventually.of_forall hx

/-- The global minimizer set of a continuous function is closed. -/
theorem isClosed_globalMinimizers {X : Type*} [TopologicalSpace X] {f : X → ℝ}
    (hf : Continuous f) : IsClosed (globalMinimizers f) := by
  have hEq : globalMinimizers f = ⋂ y : X, f ⁻¹' Set.Iic (f y) := by
    ext x
    rw [mem_globalMinimizers_iff_forall]
    simp
  rw [hEq]
  exact isClosed_iInter fun y ↦ isClosed_Iic.preimage hf

/-- Sublevel sets of a continuous coercive function are compact. -/
theorem isCompact_preimage_Iic_of_tendsto_atTop {X : Type*} [TopologicalSpace X] {f : X → ℝ}
    (hf : Continuous f) (hcoerc : Tendsto f (cocompact X) atTop) (c : ℝ) :
    IsCompact (f ⁻¹' Set.Iic c) := by
  have hmem : f ⁻¹' Set.Ioi c ∈ cocompact X := hcoerc (Ioi_mem_atTop c)
  rw [mem_cocompact] at hmem
  rcases hmem with ⟨K, hK, hKsub⟩
  refine hK.of_isClosed_subset (isClosed_Iic.preimage hf) ?_
  intro x hx
  by_contra hxK
  have hgt : c < f x := hKsub hxK
  exact not_lt_of_ge hx hgt

/-- A continuous coercive function on a nonempty topological space attains a global minimum. -/
theorem nonempty_globalMinimizers_of_tendsto_atTop {X : Type*} [TopologicalSpace X] [Nonempty X]
    {f : X → ℝ} (hf : Continuous f) (hcoerc : Tendsto f (cocompact X) atTop) :
    (globalMinimizers f).Nonempty := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  set S : Set X := f ⁻¹' Set.Iic (f x₀)
  have hS_compact : IsCompact S := isCompact_preimage_Iic_of_tendsto_atTop hf hcoerc (f x₀)
  have hS_nonempty : S.Nonempty := ⟨x₀, le_rfl⟩
  obtain ⟨x, _hxS, hxmin⟩ := hS_compact.exists_isMinOn hS_nonempty hf.continuousOn
  refine ⟨x, ?_⟩
  rw [mem_globalMinimizers_iff_forall]
  intro y
  by_cases hy : y ∈ S
  · exact hxmin hy
  · have hlt : f x₀ < f y := lt_of_not_ge hy
    exact (hxmin (show x₀ ∈ S from le_rfl)).trans hlt.le

/-- The global minimizer set of a continuous coercive function is compact. -/
theorem isCompact_globalMinimizers_of_tendsto_atTop {X : Type*} [TopologicalSpace X] {f : X → ℝ}
    (hf : Continuous f) (hcoerc : Tendsto f (cocompact X) atTop) :
    IsCompact (globalMinimizers f) := by
  by_cases hne : (globalMinimizers f).Nonempty
  · rcases hne with ⟨x₀, _hx₀⟩
    refine (isCompact_preimage_Iic_of_tendsto_atTop hf hcoerc (f x₀)).of_isClosed_subset
      (isClosed_globalMinimizers hf) ?_
    intro x hx
    rw [mem_globalMinimizers_iff_forall] at hx
    exact hx x₀
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    exact isCompact_empty

/-- A function with a global minimizer has a range bounded below. -/
theorem bddBelow_range_of_nonempty_globalMinimizers {X : Type*} {f : X → ℝ}
    (h : (globalMinimizers f).Nonempty) : BddBelow (Set.range f) := by
  rcases h with ⟨x₀, hx₀⟩
  rw [mem_globalMinimizers_iff_forall] at hx₀
  refine ⟨f x₀, ?_⟩
  rintro _ ⟨y, rfl⟩
  exact hx₀ y

/-- Every global minimizer achieves the global infimum `⨅ y, f y`. -/
theorem apply_eq_iInf_of_mem_globalMinimizers {X : Type*} {f : X → ℝ} {x : X}
    (hx : x ∈ globalMinimizers f) : f x = ⨅ y, f y := by
  have : Nonempty X := ⟨x⟩
  have hbdd : BddBelow (Set.range f) := bddBelow_range_of_nonempty_globalMinimizers ⟨x, hx⟩
  rw [mem_globalMinimizers_iff_forall] at hx
  exact le_antisymm (le_ciInf hx) (ciInf_le hbdd x)

/-- If `f` attains a global minimum, then `⨅ y, f y ≤ f x` for every point `x`. -/
theorem iInf_le_apply_of_nonempty_globalMinimizers {X : Type*} {f : X → ℝ}
    (h : (globalMinimizers f).Nonempty) (x : X) : (⨅ y, f y) ≤ f x :=
  ciInf_le (bddBelow_range_of_nonempty_globalMinimizers h) x

/-- When a global minimizer exists, global minimizers are precisely the points attaining the
infimum. -/
theorem mem_globalMinimizers_iff_eq_iInf {X : Type*} {f : X → ℝ}
    (h : (globalMinimizers f).Nonempty) {x : X} :
    x ∈ globalMinimizers f ↔ f x = ⨅ y, f y := by
  constructor
  · exact apply_eq_iInf_of_mem_globalMinimizers
  · intro hx
    rw [mem_globalMinimizers_iff_forall]
    intro y
    rw [hx]
    exact iInf_le_apply_of_nonempty_globalMinimizers h y

/-- Every strict local non-global minimizer has strictly greater value than the global infimum
whenever a global minimizer exists. -/
theorem iInf_lt_apply_of_mem_strictLocalNonGlobalMinimizers {X : Type*} [TopologicalSpace X]
    {f : X → ℝ} (h : (globalMinimizers f).Nonempty) {x : X}
    (hx : x ∈ strictLocalNonGlobalMinimizers f) : (⨅ y, f y) < f x := by
  have hle : (⨅ y, f y) ≤ f x := iInf_le_apply_of_nonempty_globalMinimizers h x
  refine lt_of_le_of_ne hle ?_
  intro heq
  exact hx.2 ((mem_globalMinimizers_iff_eq_iInf h).mpr heq.symm)

/-! ### Thermodynamic barrier and extended exponential decay weight -/

/-- The thermodynamic barrier of a real-valued potential `f` on a topological space: the infimum
in `EReal` of excess heights `f x - ⨅ y, f y` over all local minimizers that are not global
minimizers. When no such local minimizer exists, the barrier equals `⊤`. -/
noncomputable def thermodynamicBarrier {X : Type*} [TopologicalSpace X] (f : X → ℝ) : EReal :=
  ⨅ x ∈ strictLocalNonGlobalMinimizers f, ((f x - ⨅ y, f y : ℝ) : EReal)

/-- Definitional unfolding of `thermodynamicBarrier`. -/
theorem thermodynamicBarrier_def {X : Type*} [TopologicalSpace X] (f : X → ℝ) :
    thermodynamicBarrier f =
      ⨅ x ∈ strictLocalNonGlobalMinimizers f, ((f x - ⨅ y, f y : ℝ) : EReal) := by
  rfl

/-- Lower-bound characterization of the thermodynamic barrier. -/
theorem le_thermodynamicBarrier_iff {X : Type*} [TopologicalSpace X] {f : X → ℝ} {c : EReal} :
    c ≤ thermodynamicBarrier f ↔
      ∀ x ∈ strictLocalNonGlobalMinimizers f, c ≤ ((f x - ⨅ y, f y : ℝ) : EReal) := by
  rw [thermodynamicBarrier_def]
  simp [le_iInf_iff]

/-- The thermodynamic barrier is bounded above by the excess height of any strict local non-global
minimizer. -/
theorem thermodynamicBarrier_le_sub_iInf {X : Type*} [TopologicalSpace X] {f : X → ℝ} {x : X}
    (hx : x ∈ strictLocalNonGlobalMinimizers f) :
    thermodynamicBarrier f ≤ ((f x - ⨅ y, f y : ℝ) : EReal) := by
  rw [thermodynamicBarrier_def]
  exact iInf₂_le x hx

/-- The thermodynamic barrier equals `⊤` if and only if there are no strict local non-global
minimizers. -/
theorem thermodynamicBarrier_eq_top_iff {X : Type*} [TopologicalSpace X] (f : X → ℝ) :
    thermodynamicBarrier f = ⊤ ↔ strictLocalNonGlobalMinimizers f = ∅ := by
  constructor
  · intro htop
    ext x
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hx
    have hle : (⊤ : EReal) ≤ ((f x - ⨅ y, f y : ℝ) : EReal) := by
      rw [← htop]
      exact thermodynamicBarrier_le_sub_iInf hx
    exact EReal.coe_ne_top _ (top_le_iff.mp hle)
  · intro hempty
    rw [thermodynamicBarrier_def, hempty]
    simp

/-- Whenever `f` attains a global minimum, its thermodynamic barrier is nonnegative. -/
theorem thermodynamicBarrier_nonneg {X : Type*} [TopologicalSpace X] {f : X → ℝ}
    (h : (globalMinimizers f).Nonempty) : 0 ≤ thermodynamicBarrier f := by
  rw [le_thermodynamicBarrier_iff]
  intro x _
  exact EReal.coe_nonneg.mpr (sub_nonneg.mpr (iInf_le_apply_of_nonempty_globalMinimizers h x))

/-- The extended-real exponential decay weight `exp (-c / ε)`, vanishing at `⊤` and `⊥`. -/
noncomputable def expNegDiv (c : EReal) (ε : ℝ) : ℝ :=
  match c with
  | ⊤ => 0
  | ⊥ => 0
  | (r : ℝ) => Real.exp (-(r / ε))

/-- Definitional unfolding of `expNegDiv`. -/
theorem expNegDiv_def (c : EReal) (ε : ℝ) :
    expNegDiv c ε =
      match c with
      | ⊤ => 0
      | ⊥ => 0
      | (r : ℝ) => Real.exp (-(r / ε)) := by
  rfl

/-- Evaluation of `expNegDiv` at `⊤`. -/
@[simp, grind =]
theorem expNegDiv_top (ε : ℝ) : expNegDiv ⊤ ε = 0 := by
  rfl

/-- Evaluation of `expNegDiv` at `⊥`. -/
@[simp, grind =]
theorem expNegDiv_bot (ε : ℝ) : expNegDiv ⊥ ε = 0 := by
  rfl

/-- Evaluation of `expNegDiv` at a finite real value. -/
@[simp, grind =]
theorem expNegDiv_coe (r ε : ℝ) : expNegDiv (r : EReal) ε = Real.exp (-(r / ε)) := by
  rfl

/-- The extended-real exponential decay weight is always nonnegative. -/
theorem expNegDiv_nonneg (c : EReal) (ε : ℝ) : 0 ≤ expNegDiv c ε := by
  induction c using EReal.rec with
  | bot => simp
  | top => simp
  | coe r =>
    simp only [expNegDiv_coe]
    exact (Real.exp_pos _).le

/-- For positive temperature `ε`, `expNegDiv · ε` is antitone on `EReal \ {⊥}`. -/
theorem expNegDiv_anti {c₁ c₂ : EReal} {ε : ℝ} (hε : 0 < ε) (h₁ : c₁ ≠ ⊥) (h : c₁ ≤ c₂) :
    expNegDiv c₂ ε ≤ expNegDiv c₁ ε := by
  induction c₁ using EReal.rec with
  | bot => exact absurd rfl h₁
  | top =>
    have hc₂ : c₂ = ⊤ := top_le_iff.mp h
    simp [hc₂]
  | coe r₁ =>
    induction c₂ using EReal.rec with
    | bot => exact absurd (le_bot_iff.mp h) (EReal.coe_ne_bot r₁)
    | top =>
      simp only [expNegDiv_top, expNegDiv_coe]
      exact (Real.exp_pos _).le
    | coe r₂ =>
      simp only [expNegDiv_coe]
      have hr : r₁ ≤ r₂ := EReal.coe_le_coe_iff.mp h
      exact Real.exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_right hr hε.le))

/-- For nonnegative extended-real barrier `c` and positive `ε`, `expNegDiv c ε ≤ 1`. -/
theorem expNegDiv_le_one_of_nonneg {c : EReal} {ε : ℝ} (hε : 0 < ε) (hc : 0 ≤ c) :
    expNegDiv c ε ≤ 1 := by
  have h1 : expNegDiv (0 : EReal) ε = 1 := by
    rw [← EReal.coe_zero, expNegDiv_coe]
    simp
  rw [← h1]
  exact expNegDiv_anti hε (by simp) hc

/-! ### Inverse minimum eigenvalue and determinant bounds -/

private lemma symmPart_eq_self_of_isSymm {n : Type*} {P : Matrix n n ℝ}
    (hP : P.IsSymm) : ((1 / 2 : ℝ) • (P + Pᵀ)) = P := by
  rw [hP.eq]
  ext i j
  simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  ring

private lemma dotProduct_self_pos_of_ne_zero {n : Type*} [Fintype n] {x : n → ℝ} (hx : x ≠ 0) :
    0 < x ⬝ᵥ x := by
  have hne : ∃ i, x i ≠ 0 := Function.ne_iff.mp hx
  rcases hne with ⟨i₀, hi₀⟩
  have hnonneg : ∀ i ∈ (Finset.univ : Finset n), 0 ≤ x i * x i := fun i _ ↦ mul_self_nonneg (x i)
  have hpos : 0 < x i₀ * x i₀ := mul_self_pos.mpr hi₀
  exact Finset.sum_pos' hnonneg ⟨i₀, Finset.mem_univ i₀, hpos⟩

/-- A real matrix is positive definite if and only if it is symmetric and has strictly positive
minimum eigenvalue. -/
theorem posDef_iff_isSymm_and_minEigenvalue_pos {n : Type*} [Fintype n] [Nonempty n]
    [DecidableEq n] {P : Matrix n n ℝ} :
    P.PosDef ↔ P.IsSymm ∧ 0 < minEigenvalue P := by
  rw [Matrix.posDef_iff_dotProduct_mulVec, Matrix.isHermitian_iff_isSymm]
  constructor
  · rintro ⟨hSymm, hpos⟩
    refine ⟨hSymm, ?_⟩
    obtain ⟨x, hx1, hxEq⟩ := exists_unit_dotProduct_mulVec_eq_minEigenvalue P
    have hxne : x ≠ 0 := by
      intro h0
      simp [h0] at hx1
    simpa [hxEq] using hpos hxne
  · rintro ⟨hSymm, hpos⟩
    refine ⟨hSymm, ?_⟩
    intro x hx
    have hxx : 0 < x ⬝ᵥ x := dotProduct_self_pos_of_ne_zero hx
    set s : ℝ := Real.sqrt (x ⬝ᵥ x)
    have hs : 0 < s := Real.sqrt_pos.mpr hxx
    set u : n → ℝ := s⁻¹ • x
    have hu : u ⬝ᵥ u = 1 := by
      simp only [u, dotProduct_smul, smul_dotProduct, smul_eq_mul]
      have hsq : s * s = x ⬝ᵥ x := Real.mul_self_sqrt hxx.le
      field_simp [hs.ne']
      linarith
    have hray : minEigenvalue P ≤ u ⬝ᵥ (P *ᵥ u) := minEigenvalue_le_dotProduct_mulVec hu
    have hquad : u ⬝ᵥ (P *ᵥ u) = (x ⬝ᵥ x)⁻¹ * (x ⬝ᵥ (P *ᵥ x)) := by
      simp only [u, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
      have hsq : s * s = x ⬝ᵥ x := Real.mul_self_sqrt hxx.le
      rw [← mul_assoc, ← mul_inv, hsq]
    have hprod_pos : 0 < (x ⬝ᵥ x)⁻¹ * (x ⬝ᵥ (P *ᵥ x)) := by
      rw [← hquad]
      exact hpos.trans_le hray
    have hres : 0 < x ⬝ᵥ (P *ᵥ x) := by
      nlinarith [inv_pos.mpr hxx, hprod_pos]
    simpa using hres

/-- A real matrix is positive semidefinite if and only if it is symmetric and has nonnegative
minimum eigenvalue. -/
theorem posSemidef_iff_isSymm_and_minEigenvalue_nonneg {n : Type*} [Fintype n] [Nonempty n]
    [DecidableEq n] {P : Matrix n n ℝ} :
    P.PosSemidef ↔ P.IsSymm ∧ 0 ≤ minEigenvalue P := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec, Matrix.isHermitian_iff_isSymm]
  constructor
  · rintro ⟨hSymm, hnn⟩
    refine ⟨hSymm, ?_⟩
    obtain ⟨x, _, hxEq⟩ := exists_unit_dotProduct_mulVec_eq_minEigenvalue P
    simpa [hxEq] using hnn x
  · rintro ⟨hSymm, hnn⟩
    refine ⟨hSymm, ?_⟩
    intro x
    by_cases hx : x = 0
    · simp [hx]
    · have hxx : 0 < x ⬝ᵥ x := dotProduct_self_pos_of_ne_zero hx
      set s : ℝ := Real.sqrt (x ⬝ᵥ x)
      have hs : 0 < s := Real.sqrt_pos.mpr hxx
      set u : n → ℝ := s⁻¹ • x
      have hu : u ⬝ᵥ u = 1 := by
        simp only [u, dotProduct_smul, smul_dotProduct, smul_eq_mul]
        have hsq : s * s = x ⬝ᵥ x := Real.mul_self_sqrt hxx.le
        field_simp [hs.ne']
        linarith
      have hray : 0 ≤ u ⬝ᵥ (P *ᵥ u) := hnn.trans (minEigenvalue_le_dotProduct_mulVec hu)
      have hquad : u ⬝ᵥ (P *ᵥ u) = (x ⬝ᵥ x)⁻¹ * (x ⬝ᵥ (P *ᵥ x)) := by
        simp only [u, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
        have hsq : s * s = x ⬝ᵥ x := Real.mul_self_sqrt hxx.le
        rw [← mul_assoc, ← mul_inv, hsq]
      rw [hquad] at hray
      have hres : 0 ≤ x ⬝ᵥ (P *ᵥ x) := by
        nlinarith [inv_pos.mpr hxx]
      simpa using hres

/-- The extended-nonnegative inverse minimum eigenvalue of a real matrix `P`: equal to
`ENNReal.ofReal (minEigenvalue P)⁻¹` when `P` is symmetric with `0 < minEigenvalue P`, and `⊤`
otherwise. -/
noncomputable def invMinEigenvalue {n : Type*} [Fintype n] [Nonempty n] [DecidableEq n]
    (P : Matrix n n ℝ) : ℝ≥0∞ :=
  if P.IsSymm ∧ 0 < minEigenvalue P then ENNReal.ofReal (minEigenvalue P)⁻¹ else ⊤

/-- Definitional unfolding of `invMinEigenvalue`. -/
theorem invMinEigenvalue_def {n : Type*} [Fintype n] [Nonempty n] [DecidableEq n]
    (P : Matrix n n ℝ) :
    invMinEigenvalue P =
      if P.IsSymm ∧ 0 < minEigenvalue P then ENNReal.ofReal (minEigenvalue P)⁻¹ else ⊤ := by
  rfl

/-- Evaluation of `invMinEigenvalue` on a symmetric matrix with strictly positive minimum
eigenvalue. -/
theorem invMinEigenvalue_eq_ofReal {n : Type*} [Fintype n] [Nonempty n] [DecidableEq n]
    {P : Matrix n n ℝ} (hSymm : P.IsSymm) (hpos : 0 < minEigenvalue P) :
    invMinEigenvalue P = ENNReal.ofReal (minEigenvalue P)⁻¹ := by
  rw [invMinEigenvalue_def]
  exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨hSymm, hpos⟩ h

/-- The inverse minimum eigenvalue is finite if and only if `P` is symmetric and positive
definite. -/
theorem invMinEigenvalue_lt_top_iff {n : Type*} [Fintype n] [Nonempty n] [DecidableEq n]
    {P : Matrix n n ℝ} :
    invMinEigenvalue P < ⊤ ↔ P.IsSymm ∧ P.PosDef := by
  rw [invMinEigenvalue_def]
  split_ifs with h
  · simp only [ENNReal.ofReal_lt_top, true_iff]
    exact ⟨h.1, posDef_iff_isSymm_and_minEigenvalue_pos.mpr h⟩
  · simp only [lt_self_iff_false, false_iff]
    rintro ⟨_, hpd⟩
    exact h (posDef_iff_isSymm_and_minEigenvalue_pos.mp hpd)

/-- Determinant lower bound: for any real positive semidefinite matrix `P`,
`(minEigenvalue P) ^ Fintype.card n ≤ P.det`. -/
theorem minEigenvalue_pow_le_det {n : Type*} [Fintype n] [Nonempty n] [DecidableEq n]
    {P : Matrix n n ℝ} (hP : P.PosSemidef) :
    minEigenvalue P ^ Fintype.card n ≤ P.det := by
  have hPair := posSemidef_iff_isSymm_and_minEigenvalue_nonneg.mp hP
  have hSymm : P.IsSymm := hPair.1
  have hnn : 0 ≤ minEigenvalue P := hPair.2
  have hS_eq : ((1 / 2 : ℝ) • (P + Pᵀ)) = P := symmPart_eq_self_of_isSymm hSymm
  have hS : (((1 / 2 : ℝ) • (P + Pᵀ))).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, transpose_smul, transpose_add,
      transpose_transpose, add_comm]
  have hdetP : P.det = ∏ i : n, hS.eigenvalues i := by
    calc P.det = ((1 / 2 : ℝ) • (P + Pᵀ)).det := congrArg Matrix.det hS_eq.symm
      _ = ∏ i : n, hS.eigenvalues i := by simpa using hS.det_eq_prod_eigenvalues
  have hpow : minEigenvalue P ^ Fintype.card n = ∏ _i : n, minEigenvalue P := by
    simp
  rw [hdetP, hpow]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ hnn) fun i _ ↦ ?_
  rw [minEigenvalue_def]
  exact Finset.inf'_le _ (Finset.mem_univ i)

/-- Every matrix with finite inverse minimum eigenvalue has strictly positive determinant. -/
theorem det_pos_of_invMinEigenvalue_lt_top {n : Type*} [Fintype n] [Nonempty n] [DecidableEq n]
    {P : Matrix n n ℝ} (h : invMinEigenvalue P < ⊤) : 0 < P.det := by
  have hpd : P.PosDef := (invMinEigenvalue_lt_top_iff.mp h).2
  have hpos : 0 < minEigenvalue P := (posDef_iff_isSymm_and_minEigenvalue_pos.mp hpd).2
  exact (pow_pos hpos (Fintype.card n)).trans_le (minEigenvalue_pow_le_det hpd.posSemidef)

/-! ### Non-degenerate concrete witnesses -/

/-- An asymmetric quartic double-well potential on `ℝ`:
`f(x) = x^4 - (4/3) x^3 - 4 x^2`, with unique global minimum at `x = 2` (`f(2) = -32/3`),
local maximum at `x = 0` (`f(0) = 0`), and unique strict local non-global minimum at `x = -1`
(`f(-1) = -5/3`), yielding exact thermodynamic barrier `9`. -/
noncomputable def asymmetricDoubleWell (x : ℝ) : ℝ :=
  x ^ 4 - (4 / 3 : ℝ) * x ^ 3 - 4 * x ^ 2

/-- Definitional unfolding of `asymmetricDoubleWell`. -/
theorem asymmetricDoubleWell_def :
    asymmetricDoubleWell = fun x : ℝ ↦ x ^ 4 - (4 / 3 : ℝ) * x ^ 3 - 4 * x ^ 2 := by
  rfl

/-- Evaluation lemma for `asymmetricDoubleWell`. -/
@[simp, grind =]
theorem asymmetricDoubleWell_apply (x : ℝ) :
    asymmetricDoubleWell x = x ^ 4 - (4 / 3 : ℝ) * x ^ 3 - 4 * x ^ 2 := by
  rfl

private lemma asymmetricDoubleWell_sub_at_two (x : ℝ) :
    asymmetricDoubleWell x - (-32 / 3 : ℝ) = (x - 2) ^ 2 * ((x + 4 / 3) ^ 2 + 8 / 9) := by
  simp only [asymmetricDoubleWell_apply]
  ring

private lemma asymmetricDoubleWell_sub_at_neg_one (x : ℝ) :
    asymmetricDoubleWell x - (-5 / 3 : ℝ) = (x + 1) ^ 2 * (x ^ 2 - (10 / 3) * x + 5 / 3) := by
  simp only [asymmetricDoubleWell_apply]
  ring

private lemma hasDerivAt_asymmetricDoubleWell (x : ℝ) :
    HasDerivAt asymmetricDoubleWell (4 * x * (x + 1) * (x - 2)) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ y ^ 4) (4 * x ^ 3) x := by
    simpa using hasDerivAt_pow 4 x
  have h2 : HasDerivAt (fun y : ℝ ↦ (4 / 3 : ℝ) * y ^ 3) ((4 / 3 : ℝ) * (3 * x ^ 2)) x := by
    simpa using (hasDerivAt_pow 3 x).const_mul (4 / 3 : ℝ)
  have h3 : HasDerivAt (fun y : ℝ ↦ 4 * y ^ 2) (4 * (2 * x)) x := by
    simpa using (hasDerivAt_pow 2 x).const_mul (4 : ℝ)
  have hsub := (h1.sub h2).sub h3
  have hfn : asymmetricDoubleWell =
      (fun y : ℝ ↦ y ^ 4) - (fun y : ℝ ↦ (4 / 3 : ℝ) * y ^ 3) - (fun y : ℝ ↦ 4 * y ^ 2) := by
    ext y
    simp [asymmetricDoubleWell_apply]
  rw [hfn]
  convert hsub using 1
  ring

/-- The unique global minimizer of `asymmetricDoubleWell` is `x = 2`. -/
theorem globalMinimizers_asymmetricDoubleWell :
    globalMinimizers asymmetricDoubleWell = {2} := by
  ext x
  rw [mem_globalMinimizers_iff_forall, Set.mem_singleton_iff]
  constructor
  · intro hx
    have hle : asymmetricDoubleWell x ≤ asymmetricDoubleWell 2 := hx 2
    have h2 : asymmetricDoubleWell 2 = -32 / 3 := by
      simp only [asymmetricDoubleWell_apply]
      norm_num
    have hid := asymmetricDoubleWell_sub_at_two x
    have hpos : 0 < (x + 4 / 3) ^ 2 + 8 / 9 := by positivity
    have hsq : (x - 2) ^ 2 ≤ 0 := by nlinarith [hpos]
    nlinarith [sq_nonneg (x - 2)]
  · rintro rfl y
    have h2 : asymmetricDoubleWell 2 = -32 / 3 := by
      simp only [asymmetricDoubleWell_apply]
      norm_num
    have hid := asymmetricDoubleWell_sub_at_two y
    have hnn : 0 ≤ (y - 2) ^ 2 * ((y + 4 / 3) ^ 2 + 8 / 9) := by positivity
    linarith

/-- The global infimum of `asymmetricDoubleWell` equals `-32 / 3`. -/
theorem iInf_asymmetricDoubleWell :
    (⨅ y : ℝ, asymmetricDoubleWell y) = -32 / 3 := by
  have hmem : (2 : ℝ) ∈ globalMinimizers asymmetricDoubleWell := by
    rw [globalMinimizers_asymmetricDoubleWell]
    exact Set.mem_singleton 2
  have hEq := apply_eq_iInf_of_mem_globalMinimizers hmem
  rw [← hEq, asymmetricDoubleWell_apply]
  norm_num

/-- The unique strict local non-global minimizer of `asymmetricDoubleWell` is `x = -1`. -/
theorem strictLocalNonGlobalMinimizers_asymmetricDoubleWell :
    strictLocalNonGlobalMinimizers asymmetricDoubleWell = {-1} := by
  ext x
  rw [mem_strictLocalNonGlobalMinimizers_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hloc, hnotglob⟩
    have hderiv : deriv asymmetricDoubleWell x = 0 := hloc.deriv_eq_zero
    have hderiv_val : deriv asymmetricDoubleWell x = 4 * x * (x + 1) * (x - 2) :=
      (hasDerivAt_asymmetricDoubleWell x).deriv
    rw [hderiv_val] at hderiv
    have hcases : x = 0 ∨ x = -1 ∨ x = 2 := by
      rcases mul_eq_zero.mp hderiv with h12 | h3
      · rcases mul_eq_zero.mp h12 with h1 | h2
        · left; linarith
        · right; left; linarith
      · right; right; linarith
    rcases hcases with rfl | rfl | rfl
    · exfalso
      rw [IsLocalMin, IsMinFilter, Metric.eventually_nhds_iff] at hloc
      rcases hloc with ⟨ε, hε, hle⟩
      set δ : ℝ := min (ε / 2) (1 / 2)
      have hδ_pos : 0 < δ := lt_min (half_pos hε) (by norm_num)
      have hδ_lt : δ < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
      have hδ_le : δ ≤ 1 / 2 := min_le_right _ _
      have hdist : dist δ (0 : ℝ) < ε := by
        simpa [Real.dist_eq, abs_of_pos hδ_pos] using hδ_lt
      have h0le : asymmetricDoubleWell 0 ≤ asymmetricDoubleWell δ := hle hdist
      have h0 : asymmetricDoubleWell 0 = 0 := by simp [asymmetricDoubleWell_apply]
      have hneg : asymmetricDoubleWell δ < 0 := by
        simp only [asymmetricDoubleWell_apply]
        have hfactor : δ ^ 2 - (4 / 3 : ℝ) * δ - 4 < 0 := by nlinarith
        have hsq : 0 < δ ^ 2 := sq_pos_of_pos hδ_pos
        nlinarith
      linarith
    · rfl
    · exfalso
      have h2 : (2 : ℝ) ∈ globalMinimizers asymmetricDoubleWell := by
        rw [globalMinimizers_asymmetricDoubleWell]
        exact Set.mem_singleton 2
      exact hnotglob h2
  · rintro rfl
    refine ⟨?_, ?_⟩
    · have hnhds : Set.Iio (1 / 2 : ℝ) ∈ 𝓝 (-1 : ℝ) := Iio_mem_nhds (by norm_num)
      refine Filter.mem_of_superset hnhds ?_
      intro y hy
      have hy' : y < 1 / 2 := hy
      have hm1 : asymmetricDoubleWell (-1) = -5 / 3 := by
        simp only [asymmetricDoubleWell_apply]
        norm_num
      have hid := asymmetricDoubleWell_sub_at_neg_one y
      have hquad_pos : 0 ≤ y ^ 2 - (10 / 3) * y + 5 / 3 := by nlinarith [sq_nonneg y]
      have hprod : 0 ≤ (y + 1) ^ 2 * (y ^ 2 - (10 / 3) * y + 5 / 3) :=
        mul_nonneg (sq_nonneg _) hquad_pos
      change asymmetricDoubleWell (-1) ≤ asymmetricDoubleWell y
      linarith
    · intro hglob
      have h2le : asymmetricDoubleWell (-1) ≤ asymmetricDoubleWell 2 := hglob (Set.mem_univ 2)
      simp only [asymmetricDoubleWell_apply] at h2le
      norm_num at h2le

/-- The exact thermodynamic barrier of `asymmetricDoubleWell` is `9`. -/
theorem thermodynamicBarrier_asymmetricDoubleWell :
    thermodynamicBarrier asymmetricDoubleWell = ((9 : ℝ) : EReal) := by
  rw [thermodynamicBarrier_def, strictLocalNonGlobalMinimizers_asymmetricDoubleWell,
    iInf_asymmetricDoubleWell]
  simp only [Set.mem_singleton_iff, iInf_iInf_eq_left, asymmetricDoubleWell_apply]
  congr 1
  norm_num

/-- For any positive temperature `ε`, the exponential decay weight of `asymmetricDoubleWell`
equals `Real.exp (-(9 / ε))`. -/
theorem expNegDiv_thermodynamicBarrier_asymmetricDoubleWell (ε : ℝ) :
    expNegDiv (thermodynamicBarrier asymmetricDoubleWell) ε = Real.exp (-(9 / ε)) := by
  rw [thermodynamicBarrier_asymmetricDoubleWell, expNegDiv_coe]

/-- Non-degenerate $2 \times 2$ positive-definite diagonal matrix witness: `diag(2, 3)` has
minimum eigenvalue `2`, finite inverse minimum eigenvalue `ENNReal.ofReal 2⁻¹`, and determinant
`6 ≥ 2 ^ 2`. -/
theorem exists_posDef_invMinEigenvalue_fin2 :
    ∃ P : Matrix (Fin 2) (Fin 2) ℝ,
      P.IsSymm ∧ P.PosDef ∧ minEigenvalue P = 2 ∧
        invMinEigenvalue P = ENNReal.ofReal (2⁻¹ : ℝ) ∧
        invMinEigenvalue P < ⊤ ∧ P.det = 6 ∧
        minEigenvalue P ^ Fintype.card (Fin 2) ≤ P.det := by
  let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![(2 : ℝ), 3]
  have hSymm : P.IsSymm := Matrix.isSymm_diagonal _
  have hmin : minEigenvalue P = 2 := by
    apply le_antisymm
    · let e₀ : Fin 2 → ℝ := ![1, 0]
      have he₀ : e₀ ⬝ᵥ e₀ = 1 := by simp [e₀]
      have hray : minEigenvalue P ≤ e₀ ⬝ᵥ (P *ᵥ e₀) :=
        minEigenvalue_le_dotProduct_mulVec he₀
      have hval : e₀ ⬝ᵥ (P *ᵥ e₀) = 2 := by
        simp [P, e₀, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two]
      linarith
    · obtain ⟨x, hx1, hxEq⟩ := exists_unit_dotProduct_mulVec_eq_minEigenvalue P
      have hx1' : x 0 * x 0 + x 1 * x 1 = 1 := by
        simpa [dotProduct, Fin.sum_univ_two] using hx1
      have hval : x ⬝ᵥ (P *ᵥ x) = 2 * (x 0 * x 0) + 3 * (x 1 * x 1) := by
        simp only [P, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        ring
      have hge : 2 ≤ x ⬝ᵥ (P *ᵥ x) := by
        rw [hval]
        nlinarith [mul_self_nonneg (x 1)]
      linarith
  have hpos : 0 < minEigenvalue P := by linarith
  have hpd : P.PosDef := posDef_iff_isSymm_and_minEigenvalue_pos.mpr ⟨hSymm, hpos⟩
  have hinv : invMinEigenvalue P = ENNReal.ofReal (2⁻¹ : ℝ) := by
    rw [invMinEigenvalue_eq_ofReal hSymm hpos, hmin]
  have hlt : invMinEigenvalue P < ⊤ := invMinEigenvalue_lt_top_iff.mpr ⟨hSymm, hpd⟩
  have hdet : P.det = 6 := by
    simp [P, Matrix.det_diagonal, Fin.prod_univ_two]
    norm_num
  exact ⟨P, hSymm, hpd, hmin, hinv, hlt, hdet, minEigenvalue_pow_le_det hpd.posSemidef⟩

end Optimization
