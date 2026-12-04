/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Conic.Duality
public import PaperLib.Optimization.Conic.SecondOrderCone
public import PaperLib.Optimization.Conic.SemidefiniteCone
public import PaperLib.Optimization.IntegerProgramming.Stiemke

/-!
# Dual Proper Cones, Bipolar Duality, Self-Dual Cones, and Theorems of the Alternative

This module provides a unified toolkit for conic duality and linear/conic theorems of the
alternative in real Hilbert spaces and finite-dimensional Euclidean spaces:

1. **Dual proper cones and the bipolar theorem**: `dualProperCone K` for a proper cone `K` in a
   complete real inner product space, its order-reversing/extreme/product/pairing API, and the
   bipolar identity `bipolar_properCone_eq : dualProperCone (dualProperCone K) = K`.
2. **Exact self-duality of the three canonical symmetric cones**: the nonnegative orthant
   `selfDual_nonnegOrthant`, the Lorentz second-order cone `selfDual_lorentzSecondOrderCone`, and
   the real positive-semidefinite matrix cone under the Frobenius inner product
   `selfDual_posSemidefCone`.
3. **Classical matrix theorems of the alternative**: Farkas' lemma (`farkas_lemma_iff` and
   universal/inequality forms), Motzkin's transposition theorem (`motzkin_alternative_iff`),
   Gordan's alternative (`gordan_alternative_iff` and simplex form), and Stiemke's strictly
   positive alternative (`stiemke_strict_positive_iff`).
4. **Proper-cone conic Farkas and conic Gordan alternatives**: `conic_farkas_slater_iff` under
   dual-interior regularity and `conic_gordan_iff` for solid proper cones in finite-dimensional
   real Hilbert spaces, together with concrete nontrivial separation witnesses.

## Main declarations

* `Optimization.ConicDualityToolkit.dualProperCone`,
  `Optimization.ConicDualityToolkit.bipolar_properCone_eq`: dual proper cone and bipolar identity.
* `Optimization.ConicDualityToolkit.selfDual_nonnegOrthant`,
  `Optimization.ConicDualityToolkit.selfDual_lorentzSecondOrderCone`,
  `Optimization.ConicDualityToolkit.selfDual_posSemidefCone`: exact self-duality of the
  nonnegative orthant, Lorentz second-order cone, and positive semidefinite cone.
* `Optimization.ConicDualityToolkit.farkas_lemma_iff`,
  `Optimization.ConicDualityToolkit.motzkin_alternative_iff`,
  `Optimization.ConicDualityToolkit.gordan_alternative_iff`,
  `Optimization.ConicDualityToolkit.stiemke_strict_positive_iff`: classical linear alternatives.
* `Optimization.ConicDualityToolkit.conic_farkas_slater_iff`,
  `Optimization.ConicDualityToolkit.conic_gordan_iff`: proper-cone conic alternatives.
-/

public section

open scoped Matrix

namespace Optimization.ConicDualityToolkit

/-! ### Dual proper cones and the bipolar theorem -/

section DualAndBipolar

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- The dual proper cone $K^* = \{y \in E \mid \forall x \in K,\; 0 \le \langle x, y \rangle\}$ of
a proper cone `K` in a complete real inner product space `E`. -/
@[expose] noncomputable def dualProperCone (K : ProperCone ℝ E) : ProperCone ℝ E :=
  ProperCone.innerDual (K : Set E)

/-- Definitional equality for `dualProperCone`. -/
theorem dualProperCone_def (K : ProperCone ℝ E) :
    dualProperCone K = ProperCone.innerDual (K : Set E) := rfl

/-- Membership in `dualProperCone K` means nonnegative inner product with all elements of `K`. -/
@[simp, grind =]
theorem mem_dualProperCone_iff {K : ProperCone ℝ E} {y : E} :
    y ∈ dualProperCone K ↔ ∀ x ∈ K, 0 ≤ inner ℝ x y := by
  rw [dualProperCone_def, ProperCone.mem_innerDual]
  rfl

/-- Elements of `K` and `dualProperCone K` have nonnegative inner product. -/
theorem inner_nonneg_of_mem_dualProperCone {K : ProperCone ℝ E} {x y : E}
    (hx : x ∈ K) (hy : y ∈ dualProperCone K) :
    0 ≤ inner ℝ x y :=
  (mem_dualProperCone_iff.mp hy) x hx

/-- Any interior point of `K` pairs strictly positively with every nonzero element of
`dualProperCone K`. -/
theorem inner_pos_of_mem_interior_of_mem_dualProperCone {K : ProperCone ℝ E} {x y : E}
    (hx : x ∈ interior (K : Set E)) (hy : y ∈ dualProperCone K) (hy0 : y ≠ 0) :
    0 < inner ℝ x y :=
  ProperCone.inner_pos_of_mem_interior_of_mem_innerDual hx hy hy0

/-- Taking dual proper cones is order-reversing. -/
theorem dualProperCone_antitone {K₁ K₂ : ProperCone ℝ E} (h : K₁ ≤ K₂) :
    dualProperCone K₂ ≤ dualProperCone K₁ :=
  ProperCone.innerDual_le_innerDual h

/-- The dual of the zero proper cone `⊥` is the whole space `⊤`. -/
@[simp, grind =]
theorem dualProperCone_bot : dualProperCone (⊥ : ProperCone ℝ E) = ⊤ := by
  ext y
  simp [mem_dualProperCone_iff]

/-- The dual of the total proper cone `⊤` is the zero cone `⊥`. -/
@[simp, grind =]
theorem dualProperCone_top : dualProperCone (⊤ : ProperCone ℝ E) = ⊥ := by
  rw [dualProperCone_def, ClosedSubmodule.coe_top, ProperCone.innerDual_univ]

/-- The dual of an `L²` direct product of proper cones is the `L²` product of their duals. -/
@[simp, grind =]
theorem dualProperCone_prodLp (K₁ : ProperCone ℝ E) (K₂ : ProperCone ℝ F) :
    dualProperCone (K₁.prodLp K₂) = (dualProperCone K₁).prodLp (dualProperCone K₂) :=
  ProperCone.innerDual_prodLp K₁ K₂

/-- **Bipolar theorem for proper cones**: for every closed convex cone `K` in a complete real inner
product space `E`, `dualProperCone (dualProperCone K) = K`. -/
@[simp, grind =]
theorem bipolar_properCone_eq (K : ProperCone ℝ E) :
    dualProperCone (dualProperCone K) = K :=
  ProperCone.innerDual_innerDual K

/-- Inclusion of dual proper cones is equivalent to reverse inclusion of the original cones. -/
@[simp, grind =]
theorem dualProperCone_le_dualProperCone_iff {K₁ K₂ : ProperCone ℝ E} :
    dualProperCone K₂ ≤ dualProperCone K₁ ↔ K₁ ≤ K₂ :=
  ⟨fun h ↦ by
    simpa only [bipolar_properCone_eq] using dualProperCone_antitone h,
    dualProperCone_antitone⟩

end DualAndBipolar

/-! ### Exact self-duality of the three canonical symmetric cones -/

section SelfDualCanonicalCones

/-- Exact self-duality of the nonnegative orthant $\mathbb{R}_+^n$ in `EuclideanSpace ℝ n`. -/
@[simp, grind =]
theorem selfDual_nonnegOrthant (n : Type*) [Fintype n] :
    dualProperCone (ProperCone.nonnegOrthant n) = ProperCone.nonnegOrthant n :=
  (ProperCone.isSelfDual_nonnegOrthant n).innerDual_eq

/-- Exact self-duality of the Lorentz second-order (ice-cream) cone
$\{(t, x) \in \mathbb{R} \oplus_2 E \mid \|x\| \le t\}$ over any complete real Hilbert space `E`. -/
@[simp, grind =]
theorem selfDual_lorentzSecondOrderCone (E : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] :
    dualProperCone (ProperCone.secondOrderCone E) = ProperCone.secondOrderCone E :=
  ProperCone.innerDual_secondOrderCone

/-- Exact self-duality of the real positive-semidefinite cone $\mathbb{S}_+^n$ under the Frobenius
inner product on `Matrix.SymmFrobenius n`. -/
@[simp, grind =]
theorem selfDual_posSemidefCone (n : Type*) [Fintype n] :
    dualProperCone (ProperCone.psdCone n) = ProperCone.psdCone n :=
  ProperCone.innerDual_psdCone n

end SelfDualCanonicalCones

/-! ### Classical theorems of the alternative: Farkas, Motzkin, Gordan, and Stiemke -/

section MatrixAlternatives

variable {m n : Type*} [Fintype m] [Fintype n]

/-- **Farkas' lemma (universal form)**: for $A \in \mathbb{R}^{m \times n}$ and
$b \in \mathbb{R}^m$, there exists $x \ge 0$ with $A x = b$ if and only if every $y \in
\mathbb{R}^m$
satisfying $A^\top y \ge 0$ also satisfies $\langle y, b \rangle \ge 0$. -/
theorem farkas_lemma_forall_iff (A : Matrix m n ℝ) (b : m → ℝ) :
    (∃ x : n → ℝ, (∀ j, 0 ≤ x j) ∧ A *ᵥ x = b) ↔
      ∀ y : m → ℝ, (∀ j, 0 ≤ (Aᵀ *ᵥ y) j) → 0 ≤ y ⬝ᵥ b := by
  have hhom := Matrix.farkas_homogeneous (-Aᵀ) (-b)
  have hlhs : (∃ x : n → ℝ, 0 ≤ x ∧ (-Aᵀ)ᵀ *ᵥ x = -b) ↔
      ∃ x : n → ℝ, (∀ j, 0 ≤ x j) ∧ A *ᵥ x = b := by
    refine exists_congr fun x ↦ and_congr (by rfl) ?_
    rw [Matrix.transpose_neg, Matrix.transpose_transpose, Matrix.neg_mulVec, neg_inj]
  have hrhs : (∀ y : m → ℝ, (-Aᵀ) *ᵥ y ≤ 0 → (-b) ⬝ᵥ y ≤ 0) ↔
      ∀ y : m → ℝ, (∀ j, 0 ≤ (Aᵀ *ᵥ y) j) → 0 ≤ y ⬝ᵥ b := by
    refine forall_congr' fun y ↦ imp_congr ?_ ?_
    · simp only [Matrix.neg_mulVec, Pi.le_def, Pi.zero_apply, neg_nonpos]
    · rw [neg_dotProduct, neg_nonpos, dotProduct_comm]
  exact hlhs.symm.trans (hhom.trans hrhs)

/-- **Farkas' lemma (alternative form)**: for $A \in \mathbb{R}^{m \times n}$ and
$b \in \mathbb{R}^m$, exactly one of the systems
$(A x = b,\; x \ge 0)$ and $(A^\top y \ge 0,\; \langle y, b \rangle < 0)$ has a solution. -/
theorem farkas_lemma_iff (A : Matrix m n ℝ) (b : m → ℝ) :
    (∃ x : n → ℝ, (∀ j, 0 ≤ x j) ∧ A *ᵥ x = b) ↔
      ¬ ∃ y : m → ℝ, (∀ j, 0 ≤ (Aᵀ *ᵥ y) j) ∧ y ⬝ᵥ b < 0 := by
  rw [farkas_lemma_forall_iff]
  push Not
  rfl

/-- **Inequality Farkas alternative**: for $A \in \mathbb{R}^{m \times n}$ and $b \in \mathbb{R}^m$,
there exists $x \in \mathbb{R}^n$ with $A x \le b$ if and only if no $y \ge 0$ satisfies
$A^\top y = 0$ and $\langle y, b \rangle < 0$. -/
theorem farkas_ineq_iff (A : Matrix m n ℝ) (b : m → ℝ) :
    (∃ x : n → ℝ, A *ᵥ x ≤ b) ↔
      ¬ ∃ y : m → ℝ, (∀ i, 0 ≤ y i) ∧ Aᵀ *ᵥ y = 0 ∧ y ⬝ᵥ b < 0 := by
  simpa [Pi.le_def] using Matrix.exists_mulVec_le_iff_not_exists_dual A b

/-- **Motzkin's transposition theorem**: for matrices $A \in \mathbb{R}^{m_1 \times n}$,
$B \in \mathbb{R}^{m_2 \times n}$, and $C \in \mathbb{R}^{m_3 \times n}$, the strict-nonstrict
linear system $A x > 0,\; B x \ge 0,\; C x = 0$ is feasible if and only if there are no multipliers
$y_1 \ge 0$ ($y_1 \neq 0$), $y_2 \ge 0$, and $y_3$ with
$A^\top y_1 + B^\top y_2 + C^\top y_3 = 0$. -/
theorem motzkin_alternative_iff {m₁ m₂ m₃ : Type*} [Fintype m₁] [Fintype m₂] [Fintype m₃]
    (A : Matrix m₁ n ℝ) (B : Matrix m₂ n ℝ) (C : Matrix m₃ n ℝ) :
    (∃ x : n → ℝ, (∀ i, 0 < (A *ᵥ x) i) ∧ (∀ j, 0 ≤ (B *ᵥ x) j) ∧ C *ᵥ x = 0) ↔
      ¬ ∃ (y₁ : m₁ → ℝ) (y₂ : m₂ → ℝ) (y₃ : m₃ → ℝ),
        (∀ i, 0 ≤ y₁ i) ∧ y₁ ≠ 0 ∧ (∀ j, 0 ≤ y₂ j) ∧
          Aᵀ *ᵥ y₁ + Bᵀ *ᵥ y₂ + Cᵀ *ᵥ y₃ = 0 := by
  constructor
  · rintro ⟨x, hAx, hBx, hCx⟩ ⟨y₁, y₂, y₃, hy₁, hy₁_ne, hy₂, hsum⟩
    have hzero : (Aᵀ *ᵥ y₁ + Bᵀ *ᵥ y₂ + Cᵀ *ᵥ y₃) ⬝ᵥ x = 0 := by
      rw [hsum, zero_dotProduct]
    have h1 : (Aᵀ *ᵥ y₁) ⬝ᵥ x = y₁ ⬝ᵥ (A *ᵥ x) := by
      rw [Matrix.mulVec_transpose, Matrix.dotProduct_mulVec]
    have h2 : (Bᵀ *ᵥ y₂) ⬝ᵥ x = y₂ ⬝ᵥ (B *ᵥ x) := by
      rw [Matrix.mulVec_transpose, Matrix.dotProduct_mulVec]
    have h3 : (Cᵀ *ᵥ y₃) ⬝ᵥ x = y₃ ⬝ᵥ (C *ᵥ x) := by
      rw [Matrix.mulVec_transpose, Matrix.dotProduct_mulVec]
    rw [add_dotProduct, add_dotProduct, h1, h2, h3, hCx, dotProduct_zero, add_zero] at hzero
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : m₁, y₁ i₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hy₁_ne (funext hall)
    have hy₁_pos : 0 < y₁ i₀ := lt_of_le_of_ne (hy₁ i₀) hi₀.symm
    have hdot₁ : 0 < y₁ ⬝ᵥ (A *ᵥ x) :=
      Finset.sum_pos' (fun i _ ↦ mul_nonneg (hy₁ i) (hAx i).le)
        ⟨i₀, Finset.mem_univ i₀, mul_pos hy₁_pos (hAx i₀)⟩
    have hdot₂ : 0 ≤ y₂ ⬝ᵥ (B *ᵥ x) :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (hy₂ j) (hBx j)
    linarith
  · intro hno
    by_contra hnone
    let M : Matrix (m₁ ⊕ m₂ ⊕ m₃ ⊕ m₃) (n ⊕ Unit) ℝ := Matrix.of fun r c ↦
      match r, c with
      | Sum.inl i, Sum.inl k => -A i k
      | Sum.inl _, Sum.inr () => 1
      | Sum.inr (Sum.inl j), Sum.inl k => -B j k
      | Sum.inr (Sum.inl _), Sum.inr () => 0
      | Sum.inr (Sum.inr (Sum.inl l)), Sum.inl k => C l k
      | Sum.inr (Sum.inr (Sum.inl _)), Sum.inr () => 0
      | Sum.inr (Sum.inr (Sum.inr l)), Sum.inl k => -C l k
      | Sum.inr (Sum.inr (Sum.inr _)), Sum.inr () => 0
    let target : (n ⊕ Unit) → ℝ := Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)
    have hM_mulVec : ∀ (z : (n ⊕ Unit) → ℝ),
        (∀ i : m₁, (M *ᵥ z) (Sum.inl i) = -(A *ᵥ (z ∘ Sum.inl)) i + z (Sum.inr ())) ∧
        (∀ j : m₂, (M *ᵥ z) (Sum.inr (Sum.inl j)) = -(B *ᵥ (z ∘ Sum.inl)) j) ∧
        (∀ l : m₃, (M *ᵥ z) (Sum.inr (Sum.inr (Sum.inl l))) = (C *ᵥ (z ∘ Sum.inl)) l) ∧
        (∀ l : m₃, (M *ᵥ z) (Sum.inr (Sum.inr (Sum.inr l))) = -(C *ᵥ (z ∘ Sum.inl)) l) := by
      intro z
      refine ⟨fun i ↦ ?_, fun j ↦ ?_, fun l ↦ ?_, fun l ↦ ?_⟩ <;>
        simp [M, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Finset.sum_neg_distrib]
    have hcond : ∀ z : (n ⊕ Unit) → ℝ, M *ᵥ z ≤ 0 → target ⬝ᵥ z ≤ 0 := by
      intro z hz
      by_contra hpos
      push Not at hpos
      have ht : 0 < z (Sum.inr ()) := by
        simpa [target, dotProduct, Fintype.sum_sum_type] using hpos
      have hmv := hM_mulVec z
      apply hnone
      refine ⟨z ∘ Sum.inl, fun i ↦ ?_, fun j ↦ ?_, funext fun l ↦ ?_⟩
      · have hi : (M *ᵥ z) (Sum.inl i) ≤ 0 := hz (Sum.inl i)
        rw [hmv.1 i] at hi
        linarith
      · have hj : (M *ᵥ z) (Sum.inr (Sum.inl j)) ≤ 0 := hz (Sum.inr (Sum.inl j))
        rw [hmv.2.1 j] at hj
        linarith
      · have hl₁ : (M *ᵥ z) (Sum.inr (Sum.inr (Sum.inl l))) ≤ 0 :=
          hz (Sum.inr (Sum.inr (Sum.inl l)))
        have hl₂ : (M *ᵥ z) (Sum.inr (Sum.inr (Sum.inr l))) ≤ 0 :=
          hz (Sum.inr (Sum.inr (Sum.inr l)))
        rw [hmv.2.2.1 l] at hl₁
        rw [hmv.2.2.2 l] at hl₂
        simp only [Pi.zero_apply]
        linarith
    obtain ⟨u, hu_nn, hMu⟩ := (Matrix.farkas_homogeneous M target).mpr hcond
    let y₁ : m₁ → ℝ := fun i ↦ u (Sum.inl i)
    let y₂ : m₂ → ℝ := fun j ↦ u (Sum.inr (Sum.inl j))
    let y₃ : m₃ → ℝ := fun l ↦ u (Sum.inr (Sum.inr (Sum.inr l))) - u (Sum.inr (Sum.inr (Sum.inl l)))
    have hy₁_sum : ∑ i : m₁, y₁ i = 1 := by
      have hunit := congrFun hMu (Sum.inr ())
      simpa [M, target, y₁, Matrix.mulVec, dotProduct, Fintype.sum_sum_type] using hunit
    have hy₁_ne : y₁ ≠ 0 := by
      intro h0
      rw [h0] at hy₁_sum
      simp at hy₁_sum
    have hcomb : Aᵀ *ᵥ y₁ + Bᵀ *ᵥ y₂ + Cᵀ *ᵥ y₃ = 0 := by
      ext k
      have hk := congrFun hMu (Sum.inl k)
      have hk' : -(∑ i : m₁, A i k * y₁ i) + (-(∑ j : m₂, B j k * y₂ j) +
          ((∑ l : m₃, C l k * u (Sum.inr (Sum.inr (Sum.inl l)))) +
            -(∑ l : m₃, C l k * u (Sum.inr (Sum.inr (Sum.inr l)))))) = 0 := by
        simpa [M, target, y₁, y₂, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
          Finset.sum_neg_distrib, mul_comm, mul_left_comm, mul_assoc] using hk
      have hC_diff : (Cᵀ *ᵥ y₃) k =
          (∑ l : m₃, C l k * u (Sum.inr (Sum.inr (Sum.inr l)))) -
            ∑ l : m₃, C l k * u (Sum.inr (Sum.inr (Sum.inl l))) := by
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, y₃, mul_sub,
          Finset.sum_sub_distrib]
      have hA_eq : (Aᵀ *ᵥ y₁) k = ∑ i : m₁, A i k * y₁ i := rfl
      have hB_eq : (Bᵀ *ᵥ y₂) k = ∑ j : m₂, B j k * y₂ j := rfl
      simp only [Pi.add_apply, Pi.zero_apply, hA_eq, hB_eq, hC_diff]
      linarith
    exact hno ⟨y₁, y₂, y₃, fun i ↦ hu_nn _, hy₁_ne, fun j ↦ hu_nn _, hcomb⟩

/-- **Gordan's theorem of the alternative**: for $A \in \mathbb{R}^{m \times n}$, there exists
$x \in \mathbb{R}^n$ with $A x > 0$ entrywise if and only if no nonzero nonnegative vector
$y \in \mathbb{R}^m$ satisfies $A^\top y = 0$. -/
theorem gordan_alternative_iff (A : Matrix m n ℝ) :
    (∃ x : n → ℝ, ∀ i : m, 0 < (A *ᵥ x) i) ↔
      ¬ ∃ y : m → ℝ, (∀ i, 0 ≤ y i) ∧ y ≠ 0 ∧ Aᵀ *ᵥ y = 0 := by
  have h := motzkin_alternative_iff A (Matrix.of fun (j : Empty) _ ↦ j.elim)
    (Matrix.of fun (l : Empty) _ ↦ l.elim)
  constructor
  · rintro ⟨x, hx⟩ ⟨y, hy_nn, hy_ne, hAy⟩
    apply h.mp ⟨x, hx, fun j ↦ j.elim, funext fun l ↦ l.elim⟩
    refine ⟨y, fun j ↦ j.elim, fun l ↦ l.elim, hy_nn, hy_ne, fun j ↦ j.elim, ?_⟩
    ext k
    simpa [Matrix.mulVec, dotProduct] using congrFun hAy k
  · intro hno
    have hno' : ¬ ∃ (y₁ : m → ℝ) (y₂ : Empty → ℝ) (y₃ : Empty → ℝ),
        (∀ i, 0 ≤ y₁ i) ∧ y₁ ≠ 0 ∧ (∀ j, 0 ≤ y₂ j) ∧
          Aᵀ *ᵥ y₁ + (Matrix.of fun (j : Empty) (_ : n) ↦ j.elim)ᵀ *ᵥ y₂ +
            (Matrix.of fun (l : Empty) (_ : n) ↦ l.elim)ᵀ *ᵥ y₃ = 0 := by
      rintro ⟨y₁, y₂, y₃, hy₁, hy₁_ne, _, hsum⟩
      apply hno
      refine ⟨y₁, hy₁, hy₁_ne, ?_⟩
      ext k
      simpa [Matrix.mulVec, dotProduct] using congrFun hsum k
    obtain ⟨x, hx, -, -⟩ := h.mpr hno'
    exact ⟨x, hx⟩

/-- **Gordan's theorem of the alternative (probability-simplex form)**: $A x > 0$ is feasible if
and only if no probability vector $y \ge 0$ with $\sum_i y_i = 1$ lies in $\ker(A^\top)$. -/
theorem gordan_simplex_iff (A : Matrix m n ℝ) :
    (∃ x : n → ℝ, ∀ i : m, 0 < (A *ᵥ x) i) ↔
      ¬ ∃ y : m → ℝ, (∀ i, 0 ≤ y i) ∧ (∑ i, y i = 1) ∧ Aᵀ *ᵥ y = 0 := by
  rw [gordan_alternative_iff]
  refine not_congr ⟨?_, ?_⟩
  · rintro ⟨y, hy_nn, hy_ne, hAy⟩
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : m, y i₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hy_ne (funext hall)
    have hs_pos : 0 < ∑ i, y i :=
      Finset.sum_pos' (fun i _ ↦ hy_nn i)
        ⟨i₀, Finset.mem_univ i₀, lt_of_le_of_ne (hy_nn i₀) hi₀.symm⟩
    refine ⟨(∑ i, y i)⁻¹ • y, fun i ↦ mul_nonneg (inv_nonneg.mpr hs_pos.le) (hy_nn i), ?_, ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, inv_mul_cancel₀ hs_pos.ne']
    · rw [Matrix.mulVec_smul, hAy, smul_zero]
  · rintro ⟨y, hy_nn, hsum, hAy⟩
    refine ⟨y, hy_nn, fun h0 ↦ ?_, hAy⟩
    rw [h0] at hsum
    simp at hsum

/-- **Stiemke's theorem of the alternative**: for $A \in \mathbb{R}^{m \times n}$, there exists a
strictly positive vector $y > 0$ with $A^\top y = 0$ if and only if no $x \in \mathbb{R}^n$
satisfies $A x \ge 0$ and $A x \neq 0$. -/
theorem stiemke_strict_positive_iff (A : Matrix m n ℝ) :
    (∃ y : m → ℝ, (∀ i, 0 < y i) ∧ Aᵀ *ᵥ y = 0) ↔
      ¬ ∃ x : n → ℝ, (∀ i, 0 ≤ (A *ᵥ x) i) ∧ A *ᵥ x ≠ 0 := by
  simpa [Pi.le_def] using Matrix.exists_pos_mulVec_eq_zero_iff A

/-- **Stiemke's theorem (primal-kernel form)**: there exists $x > 0$ with $A x = 0$ if and only
if no $y \in \mathbb{R}^m$ satisfies $A^\top y \ge 0$ and $A^\top y \neq 0$. -/
theorem stiemke_kernel_strict_positive_iff (A : Matrix m n ℝ) :
    (∃ x : n → ℝ, (∀ j, 0 < x j) ∧ A *ᵥ x = 0) ↔
      ¬ ∃ y : m → ℝ, (∀ j, 0 ≤ (Aᵀ *ᵥ y) j) ∧ Aᵀ *ᵥ y ≠ 0 := by
  simpa [Matrix.transpose_transpose] using stiemke_strict_positive_iff Aᵀ

end MatrixAlternatives

/-! ### Proper-cone conic Farkas and conic Gordan alternatives -/

section ConicAlternatives

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- **Proper-cone conic Farkas alternative (universal form)** under dual-interior regularity:
if $A^* y_0 \in \mathrm{int}(K^*)$ for some $y_0 \in F$, then $A x = b$ has a solution $x \in K$
if and only if every $y \in F$ with $A^* y \in K^*$ satisfies $\langle b, y \rangle \ge 0$. -/
theorem conic_farkas_slater_forall_iff {K : ProperCone ℝ E} {A : E →L[ℝ] F}
    (hreg : ∃ y : F, A.adjoint y ∈ interior (dualProperCone K : Set E)) (b : F) :
    (∃ x ∈ K, A x = b) ↔
      ∀ y : F, A.adjoint y ∈ dualProperCone K → 0 ≤ inner ℝ b y :=
  ProperCone.conic_farkas_of_adjoint_mem_interior hreg b

/-- **Proper-cone conic Farkas alternative (Slater/interior regularity)**: if there exists
$y_0 \in F$ with $A^* y_0 \in \mathrm{int}(K^*)$, then exactly one of the systems
$(A x = b,\; x \in K)$ and $(A^* y \in K^*,\; \langle b, y \rangle < 0)$ is feasible. -/
theorem conic_farkas_slater_iff {K : ProperCone ℝ E} {A : E →L[ℝ] F}
    (hreg : ∃ y : F, A.adjoint y ∈ interior (dualProperCone K : Set E)) (b : F) :
    (∃ x ∈ K, A x = b) ↔
      ¬ ∃ y : F, A.adjoint y ∈ dualProperCone K ∧ inner ℝ b y < 0 := by
  rw [conic_farkas_slater_forall_iff hreg b]
  push Not
  rfl

/-- **Proper-cone conic Gordan alternative**: for a solid proper cone $K \subseteq E$ and
$A : E \to_L F$, there exists $x \in \mathrm{int}(K)$ with $A x = 0$ if and only if no $y \in F$
satisfies $A^* y \in K^* \setminus \{0\}$. -/
theorem conic_gordan_iff {K : ProperCone ℝ E} (hK : K.IsSolid) (A : E →L[ℝ] F) :
    (∃ x ∈ interior (K : Set E), A x = 0) ↔
      ¬ ∃ y : F, A.adjoint y ∈ dualProperCone K ∧ A.adjoint y ≠ 0 :=
  hK.exists_mem_interior_apply_eq_zero_iff A

end ConicAlternatives

/-! ### Nontrivial concrete separation witnesses -/

section Witnesses

/-- Concrete `Fin 2` witness separating feasible and infeasible instances of `farkas_lemma_iff`
and `gordan_alternative_iff` on nontrivial spaces. -/
theorem exists_nontrivial_farkas_gordan_witness :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (b₁ b₂ : Fin 2 → ℝ),
      Nontrivial (Fin 2 → ℝ) ∧
      (∃ x : Fin 2 → ℝ, (∀ j, 0 ≤ x j) ∧ A *ᵥ x = b₁) ∧
      (¬ ∃ x : Fin 2 → ℝ, (∀ j, 0 ≤ x j) ∧ A *ᵥ x = b₂) ∧
      (∃ y : Fin 2 → ℝ, (∀ j, 0 ≤ (Aᵀ *ᵥ y) j) ∧ y ⬝ᵥ b₂ < 0) ∧
      (∃ x : Fin 2 → ℝ, ∀ i : Fin 2, 0 < (A *ᵥ x) i) ∧
      (¬ ∃ y : Fin 2 → ℝ, (∀ i, 0 ≤ y i) ∧ y ≠ 0 ∧ Aᵀ *ᵥ y = 0) := by
  refine ⟨1, ![1, 2], ![-1, 1], inferInstance, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨![1, 2], fun j ↦ ?_, by simp⟩
    fin_cases j <;> norm_num
  · intro h
    obtain ⟨x, hx, hAx⟩ := h
    have h0 : x 0 = -1 := by simpa using congrFun hAx 0
    linarith [hx 0]
  · refine ⟨![1, 0], fun j ↦ ?_, ?_⟩
    · fin_cases j <;> simp
    · simp [dotProduct, Fin.sum_univ_two]
  · refine ⟨![1, 1], fun i ↦ ?_⟩
    fin_cases i <;> simp
  · exact (gordan_alternative_iff (1 : Matrix (Fin 2) (Fin 2) ℝ)).mp
      ⟨![1, 1], fun i ↦ by fin_cases i <;> simp⟩

/-- Concrete nontrivial witness for `conic_farkas_slater_iff` on the self-dual second-order cone
`ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2))` separating a feasible and an infeasible
right-hand side. -/
theorem exists_nontrivial_conic_farkas_witness :
    let K := ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2))
    let A := ContinuousLinearMap.id ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)))
    let b₁ : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)) := WithLp.toLp 2 (2, !₂[1, 0])
    let b₂ : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)) := WithLp.toLp 2 (0, !₂[1, 0])
    (∃ y, A.adjoint y ∈ interior (dualProperCone K : Set _)) ∧
      (∃ x ∈ K, A x = b₁) ∧
      (¬ ∃ x ∈ K, A x = b₂) ∧
      (∃ y, A.adjoint y ∈ dualProperCone K ∧ inner ℝ b₂ y < 0) := by
  dsimp only
  set K := ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2))
  set A := ContinuousLinearMap.id ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)))
  set b₁ : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)) := WithLp.toLp 2 (2, !₂[1, 0])
  set b₂ : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)) := WithLp.toLp 2 (0, !₂[1, 0])
  have hreg : ∃ y, A.adjoint y ∈ interior (dualProperCone K : Set _) := by
    refine ⟨b₁, ?_⟩
    rw [ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply,
      selfDual_lorentzSecondOrderCone]
    exact ProperCone.mem_interior_secondOrderCone_fin_two
  have hb₁ : ∃ x ∈ K, A x = b₁ :=
    ⟨b₁, interior_subset ProperCone.mem_interior_secondOrderCone_fin_two, rfl⟩
  have hb₂_not : ¬ ∃ x ∈ K, A x = b₂ := by
    rintro ⟨x, hx, rfl⟩
    exact ProperCone.not_mem_secondOrderCone_fin_two_exterior hx
  have hb₂_cert : ∃ y, A.adjoint y ∈ dualProperCone K ∧ inner ℝ b₂ y < 0 := by
    by_contra h
    exact hb₂_not ((conic_farkas_slater_iff hreg b₂).mpr h)
  exact ⟨hreg, hb₁, hb₂_not, hb₂_cert⟩

end Witnesses

end Optimization.ConicDualityToolkit
