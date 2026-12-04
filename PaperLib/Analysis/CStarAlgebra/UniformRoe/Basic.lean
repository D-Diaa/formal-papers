/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.KasparovAssembly.GroupCStar

import Mathlib.Analysis.Real.Sqrt

/-!
# Matrix Representations, the Weighted Schur Test, and Uniform Roe Algebras

This module develops the matrix-representation calculus for bounded linear operators
$T \in \mathcal{B}(\ell^2(B, \mathbb{C}), \ell^2(A, \mathbb{C}))$, proves the rectangular and
square weighted Schur tests, establishes the finite-propagation norm bound for operators supported
in group tubes $\mathrm{Tube}(F) = \{(x, y) : x y^{-1} \in F\}$, constructs the algebraic uniform
Roe algebra $\mathbb{C}_u[\Gamma]$ and the uniform Roe $C^*$-algebra $C^*_u(\Gamma)$, shows that
the reduced group $C^*$-algebra $C^*_r(\Gamma)$ embeds isometrically into $C^*_u(\Gamma)$ and
coincides with the norm closure of finite-propagation operators with constant diagonals, and
provides concrete separation witnesses on $\mathrm{Multiplicative}\,\mathbb{Z}$.

## Main declarations

* `CStarAlgebra.opMatrix`, `CStarAlgebra.opMatrix_eq_apply`, `CStarAlgebra.opMatrix_injective`,
  `CStarAlgebra.norm_opMatrix_le`, `CStarAlgebra.opMatrixSupNorm`,
  `CStarAlgebra.opMatrixSupNorm_le_norm`, `CStarAlgebra.opMatrixSupNorm_le_iff`,
  `CStarAlgebra.opMatrix_leftRegularCLM`, `CStarAlgebra.opMatrix_rightRegularCLM`,
  `CStarAlgebra.opMatrix_comp`, `CStarAlgebra.opMatrix_mul_of_finite_row`: matrix representation
  $T(x, y) = \langle \delta_x, T \delta_y \rangle$ of bounded operators between $\ell^2$ spaces,
  entrywise supremum norm, and matrix multiplication.
* `CStarAlgebra.clmOfWeightedSchurTest`, `CStarAlgebra.existsUnique_clm_of_weighted_schur_test`,
  `CStarAlgebra.norm_le_of_weighted_schur_test`,
  `CStarAlgebra.existsUnique_clm_of_weighted_schur_test_self`: rectangular and square weighted
  Schur tests constructing unique bounded operators with norm bound $\sqrt{C_1 C_2}$.
* `CStarAlgebra.tube`, `CStarAlgebra.HasFinitePropagation`, `CStarAlgebra.propagation`,
  `CStarAlgebra.HasConstantDiagonals`,
  `CStarAlgebra.hasConstantDiagonals_iff_commute_rightRegularCLM`,
  `CStarAlgebra.clmOfFinitePropagation`, `CStarAlgebra.existsUnique_clm_of_finite_propagation`,
  `CStarAlgebra.norm_le_card_mul_opMatrixSupNorm`,
  `CStarAlgebra.norm_le_propagation_mul_opMatrixSupNorm`, `CStarAlgebra.matrixUnit`: tubes, finite
  propagation, propagation number, constant diagonals, the finite-propagation norm bound
  $\|T\| \le |F|\, M$, and rank-one matrix units.
* `CStarAlgebra.algebraicUniformRoe`, `CStarAlgebra.uniformRoeSubalgebra`,
  `CStarAlgebra.UniformRoeAlgebra`,
  `CStarAlgebra.reducedGroupCStarSubalgebra_le_uniformRoeSubalgebra`,
  `CStarAlgebra.reducedToUniformRoe`, `CStarAlgebra.algebraicReducedGroupCStar`,
  `CStarAlgebra.algebraicReducedGroupCStar_topologicalClosure_eq`: algebraic and uniform Roe
  $C^*$-algebras, isometric embedding $C^*_r(\Gamma) \hookrightarrow C^*_u(\Gamma)$, and the
  constant-diagonal closure characterization of $C^*_r(\Gamma)$.
* `CStarAlgebra.matrixUnit_one_mem_uniformRoeSubalgebra_int`,
  `CStarAlgebra.matrixUnit_one_notMem_reducedGroupCStarSubalgebra_int`,
  `CStarAlgebra.leftRegularCLM_gen_mem_uniformRoeSubalgebra_int`,
  `CStarAlgebra.reducedGroupCStarSubalgebra_lt_uniformRoeSubalgebra_int`: concrete witnesses on
  $\mathrm{Multiplicative}\,\mathbb{Z}$ strictly separating $C^*_r$ and $C^*_u$.
-/

@[expose] public section

open scoped InnerProductSpace ComplexOrder

namespace CStarAlgebra

/-! ### Matrix Representations of Bounded Operators on $\ell^2$ -/

section MatrixRepresentation

/-- Matrix entry $T(x, y) = \langle \delta_x, T \delta_y \rangle_{\ell^2(A)}$ of a bounded
linear operator $T : \ell^2(B, \mathbb{C}) \to \ell^2(A, \mathbb{C})$. -/
noncomputable def opMatrix {A B : Type*}
    (T : lp (fun _ : B ↦ ℂ) 2 →L[ℂ] lp (fun _ : A ↦ ℂ) 2) (x : A) (y : B) : ℂ :=
  ⟪PaperLib.ell2Basis A x, T (PaperLib.ell2Basis B y)⟫_ℂ

lemma opMatrix_def {A B : Type*} (T : lp (fun _ : B ↦ ℂ) 2 →L[ℂ] lp (fun _ : A ↦ ℂ) 2)
    (x : A) (y : B) :
    opMatrix T x y = ⟪PaperLib.ell2Basis A x, T (PaperLib.ell2Basis B y)⟫_ℂ := rfl

/-- Evaluation form $T(x, y) = (T \delta_y)(x)$ of the operator matrix entry. -/
lemma opMatrix_eq_apply {A B : Type*} (T : lp (fun _ : B ↦ ℂ) 2 →L[ℂ] lp (fun _ : A ↦ ℂ) 2)
    (x : A) (y : B) :
    opMatrix T x y = T (PaperLib.ell2Basis B y) x := by
  rw [opMatrix_def, PaperLib.inner_ell2Basis_left]

@[simp, grind =] lemma opMatrix_zero {A B : Type*} (x : A) (y : B) :
    opMatrix (0 : lp (fun _ : B ↦ ℂ) 2 →L[ℂ] lp (fun _ : A ↦ ℂ) 2) x y = 0 := by
  simp [opMatrix_def]

@[simp, grind =] lemma opMatrix_add {A B : Type*}
    (T S : lp (fun _ : B ↦ ℂ) 2 →L[ℂ] lp (fun _ : A ↦ ℂ) 2) (x : A) (y : B) :
    opMatrix (T + S) x y = opMatrix T x y + opMatrix S x y := by
  simp [opMatrix_def, inner_add_right]

@[simp, grind =] lemma opMatrix_neg {A B : Type*}
    (T : lp (fun _ : B ↦ ℂ) 2 →L[ℂ] lp (fun _ : A ↦ ℂ) 2) (x : A) (y : B) :
    opMatrix (-T) x y = -opMatrix T x y := by
  simp [opMatrix_def]

@[simp, grind =] lemma opMatrix_sub {A B : Type*}
    (T S : lp (fun _ : B ↦ ℂ) 2 →L[ℂ] lp (fun _ : A ↦ ℂ) 2) (x : A) (y : B) :
    opMatrix (T - S) x y = opMatrix T x y - opMatrix S x y := by
  simp [opMatrix_def, inner_sub_right]

@[simp, grind =] lemma opMatrix_smul {A B : Type*} (c : ℂ)
    (T : lp (fun _ : B ↦ ℂ) 2 →L[ℂ] lp (fun _ : A ↦ ℂ) 2) (x : A) (y : B) :
    opMatrix (c • T) x y = c * opMatrix T x y := by
  simp [opMatrix_def, inner_smul_right]

@[simp] lemma opMatrix_sum {A B ι : Type*} (s : Finset ι)
    (f : ι → lp (fun _ : B ↦ ℂ) 2 →L[ℂ] lp (fun _ : A ↦ ℂ) 2) (x : A) (y : B) :
    opMatrix (∑ i ∈ s, f i) x y = ∑ i ∈ s, opMatrix (f i) x y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, opMatrix_add, ih, Finset.sum_insert ha]

/-- Diagonal entries of the identity operator equal $1$. -/
lemma opMatrix_one_self {A : Type*} (x : A) :
    opMatrix (1 : lp (fun _ : A ↦ ℂ) 2 →L[ℂ] lp (fun _ : A ↦ ℂ) 2) x x = 1 := by
  rw [opMatrix_eq_apply]; exact PaperLib.ell2Basis_apply_self x

/-- Off-diagonal entries of the identity operator vanish. -/
lemma opMatrix_one_of_ne {A : Type*} {x y : A} (h : x ≠ y) :
    opMatrix (1 : lp (fun _ : A ↦ ℂ) 2 →L[ℂ] lp (fun _ : A ↦ ℂ) 2) x y = 0 := by
  rw [opMatrix_eq_apply]; exact PaperLib.ell2Basis_apply_of_ne h

@[simp, grind =] lemma opMatrix_one {A : Type*} [DecidableEq A] (x y : A) :
    opMatrix (1 : lp (fun _ : A ↦ ℂ) 2 →L[ℂ] lp (fun _ : A ↦ ℂ) 2) x y =
      if x = y then 1 else 0 := by
  split_ifs with h
  · subst h; exact opMatrix_one_self x
  · exact opMatrix_one_of_ne h

@[simp, grind =] lemma opMatrix_adjoint {A B : Type*}
    (T : lp (fun _ : B ↦ ℂ) 2 →L[ℂ] lp (fun _ : A ↦ ℂ) 2) (x : B) (y : A) :
    opMatrix (ContinuousLinearMap.adjoint T) x y = star (opMatrix T y x) := by
  rw [opMatrix_def, opMatrix_def, ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm]
  rfl

@[simp, grind =] lemma opMatrix_star {A : Type*}
    (T : lp (fun _ : A ↦ ℂ) 2 →L[ℂ] lp (fun _ : A ↦ ℂ) 2) (x y : A) :
    opMatrix (star T) x y = star (opMatrix T y x) := by
  rw [ContinuousLinearMap.star_eq_adjoint, opMatrix_adjoint]

/-- Bounded operators between $\ell^2$ spaces are uniquely determined by their matrix entries. -/
theorem opMatrix_injective {A B : Type*} :
    Function.Injective (opMatrix (A := A) (B := B)) := by
  intro T S hTS
  classical
  have : Fact (1 ≤ (2 : ENNReal)) := ⟨by norm_num⟩
  have hbasis : ∀ y : B, T (PaperLib.ell2Basis B y) = S (PaperLib.ell2Basis B y) := fun y ↦ by
    ext x; rw [← opMatrix_eq_apply, ← opMatrix_eq_apply, hTS]
  refine ContinuousLinearMap.ext fun f ↦ ?_
  have hsum : HasSum (fun y : B ↦ lp.single 2 y (f y)) f := lp.hasSum_single (by norm_num) f
  have hT := hsum.map T T.continuous
  have hS := hsum.map S S.continuous
  have heq : (T ∘ fun y : B ↦ lp.single 2 y (f y)) = (S ∘ fun y : B ↦ lp.single 2 y (f y)) := by
    ext y x
    have hsg : lp.single 2 y (f y) = f y • PaperLib.ell2Basis B y := by
      ext k
      by_cases hk : k = y
      · subst hk; simp
      · simp [Pi.single_eq_of_ne hk, PaperLib.ell2Basis_apply_of_ne hk]
    simp only [Function.comp_apply, hsg, map_smul, hbasis y]
  rw [heq] at hT
  exact hT.unique hS

/-- An operator vanishes if and only if its matrix representation vanishes identically. -/
lemma opMatrix_eq_zero_iff {A B : Type*}
    (T : lp (fun _ : B ↦ ℂ) 2 →L[ℂ] lp (fun _ : A ↦ ℂ) 2) :
    opMatrix T = 0 ↔ T = 0 :=
  ⟨fun h ↦ opMatrix_injective (by ext x y; simp [h]), fun h ↦ by subst h; ext x y; simp⟩

/-- Every matrix entry is bounded in modulus by the operator norm. -/
theorem norm_opMatrix_le {A B : Type*}
    (T : lp (fun _ : B ↦ ℂ) 2 →L[ℂ] lp (fun _ : A ↦ ℂ) 2) (x : A) (y : B) :
    ‖opMatrix T x y‖ ≤ ‖T‖ := by
  calc ‖opMatrix T x y‖
      = ‖⟪PaperLib.ell2Basis A x, T (PaperLib.ell2Basis B y)⟫_ℂ‖ := rfl
    _ ≤ ‖PaperLib.ell2Basis A x‖ * ‖T (PaperLib.ell2Basis B y)‖ := norm_inner_le_norm _ _
    _ = ‖T (PaperLib.ell2Basis B y)‖ := by rw [PaperLib.norm_ell2Basis, one_mul]
    _ ≤ ‖T‖ * ‖PaperLib.ell2Basis B y‖ := T.le_opNorm _
    _ = ‖T‖ := by rw [PaperLib.norm_ell2Basis, mul_one]

/-- The entrywise supremum norm $\|T\|_\infty = \sup_{(x, y) \in A \times B} |T(x, y)|$ of a
bounded linear operator $T : \ell^2(B, \mathbb{C}) \to \ell^2(A, \mathbb{C})$. -/
noncomputable def opMatrixSupNorm {A B : Type*}
    (T : lp (fun _ : B ↦ ℂ) 2 →L[ℂ] lp (fun _ : A ↦ ℂ) 2) : ℝ :=
  ⨆ p : A × B, ‖opMatrix T p.1 p.2‖

lemma opMatrixSupNorm_def {A B : Type*}
    (T : lp (fun _ : B ↦ ℂ) 2 →L[ℂ] lp (fun _ : A ↦ ℂ) 2) :
    opMatrixSupNorm T = ⨆ p : A × B, ‖opMatrix T p.1 p.2‖ := rfl

private lemma bddAbove_range_norm_opMatrix {A B : Type*}
    (T : lp (fun _ : B ↦ ℂ) 2 →L[ℂ] lp (fun _ : A ↦ ℂ) 2) :
    BddAbove (Set.range fun p : A × B ↦ ‖opMatrix T p.1 p.2‖) :=
  ⟨‖T‖, by rintro _ ⟨p, rfl⟩; exact norm_opMatrix_le T p.1 p.2⟩

/-- The entrywise supremum norm is always nonnegative. -/
lemma opMatrixSupNorm_nonneg {A B : Type*}
    (T : lp (fun _ : B ↦ ℂ) 2 →L[ℂ] lp (fun _ : A ↦ ℂ) 2) :
    0 ≤ opMatrixSupNorm T :=
  Real.iSup_nonneg fun _ ↦ norm_nonneg _

/-- Every matrix entry has modulus bounded by `opMatrixSupNorm T`. -/
lemma norm_opMatrix_le_opMatrixSupNorm {A B : Type*}
    (T : lp (fun _ : B ↦ ℂ) 2 →L[ℂ] lp (fun _ : A ↦ ℂ) 2) (x : A) (y : B) :
    ‖opMatrix T x y‖ ≤ opMatrixSupNorm T :=
  le_ciSup (bddAbove_range_norm_opMatrix T) (x, y)

/-- Characterization of upper bounds on `opMatrixSupNorm T` for nonnegative constants $c \ge 0$. -/
lemma opMatrixSupNorm_le_iff {A B : Type*}
    (T : lp (fun _ : B ↦ ℂ) 2 →L[ℂ] lp (fun _ : A ↦ ℂ) 2) {c : ℝ} (hc : 0 ≤ c) :
    opMatrixSupNorm T ≤ c ↔ ∀ x y, ‖opMatrix T x y‖ ≤ c :=
  ⟨fun h x y ↦ (norm_opMatrix_le_opMatrixSupNorm T x y).trans h,
   fun h ↦ Real.iSup_le (fun p ↦ h p.1 p.2) hc⟩

/-- The entrywise supremum norm is bounded above by the operator norm. -/
theorem opMatrixSupNorm_le_norm {A B : Type*}
    (T : lp (fun _ : B ↦ ℂ) 2 →L[ℂ] lp (fun _ : A ↦ ℂ) 2) :
    opMatrixSupNorm T ≤ ‖T‖ :=
  (opMatrixSupNorm_le_iff T (norm_nonneg T)).mpr (norm_opMatrix_le T)

/-- Matrix entry of the left regular operator $\lambda_g$ on the matching diagonal $x = g y$. -/
lemma opMatrix_leftRegularCLM_of_eq {Γ : Type*} [Group Γ] {g x y : Γ} (h : x = g * y) :
    opMatrix (PaperLib.leftRegularCLM Γ g) x y = 1 := by
  rw [opMatrix_eq_apply, PaperLib.leftRegularCLM_ell2Basis, h, PaperLib.ell2Basis_apply_self]

/-- Matrix entry of the left regular operator $\lambda_g$ off the diagonal $x = g y$. -/
lemma opMatrix_leftRegularCLM_of_ne {Γ : Type*} [Group Γ] {g x y : Γ} (h : x ≠ g * y) :
    opMatrix (PaperLib.leftRegularCLM Γ g) x y = 0 := by
  rw [opMatrix_eq_apply, PaperLib.leftRegularCLM_ell2Basis, PaperLib.ell2Basis_apply_of_ne h]

@[simp, grind =] lemma opMatrix_leftRegularCLM {Γ : Type*} [Group Γ] [DecidableEq Γ]
    (g x y : Γ) :
    opMatrix (PaperLib.leftRegularCLM Γ g) x y = if x = g * y then 1 else 0 := by
  split_ifs with h
  · exact opMatrix_leftRegularCLM_of_eq h
  · exact opMatrix_leftRegularCLM_of_ne h

/-- Matrix entry of the right regular operator $\rho_g$ when $x = y g^{-1}$. -/
lemma opMatrix_rightRegularCLM_of_eq {Γ : Type*} [Group Γ] {g x y : Γ} (h : x = y * g⁻¹) :
    opMatrix (PaperLib.rightRegularCLM Γ g) x y = 1 := by
  rw [opMatrix_eq_apply, PaperLib.rightRegularCLM_ell2Basis, h, PaperLib.ell2Basis_apply_self]

/-- Matrix entry of the right regular operator $\rho_g$ when $x \ne y g^{-1}$. -/
lemma opMatrix_rightRegularCLM_of_ne {Γ : Type*} [Group Γ] {g x y : Γ} (h : x ≠ y * g⁻¹) :
    opMatrix (PaperLib.rightRegularCLM Γ g) x y = 0 := by
  rw [opMatrix_eq_apply, PaperLib.rightRegularCLM_ell2Basis, PaperLib.ell2Basis_apply_of_ne h]

@[simp, grind =] lemma opMatrix_rightRegularCLM {Γ : Type*} [Group Γ] [DecidableEq Γ]
    (g x y : Γ) :
    opMatrix (PaperLib.rightRegularCLM Γ g) x y = if x = y * g⁻¹ then 1 else 0 := by
  split_ifs with h
  · exact opMatrix_rightRegularCLM_of_eq h
  · exact opMatrix_rightRegularCLM_of_ne h

/-- Operator application expressed as an unconditionally convergent series in matrix entries:
$(T f)(x) = \sum_{y \in B} T(x, y)\, f(y)$. -/
theorem hasSum_opMatrix_apply {A B : Type*}
    (T : lp (fun _ : B ↦ ℂ) 2 →L[ℂ] lp (fun _ : A ↦ ℂ) 2)
    (f : lp (fun _ : B ↦ ℂ) 2) (x : A) :
    HasSum (fun y : B ↦ opMatrix T x y * f y) (T f x) := by
  have h1 : ⟪ContinuousLinearMap.adjoint T (PaperLib.ell2Basis A x), f⟫_ℂ = T f x := by
    rw [ContinuousLinearMap.adjoint_inner_left, PaperLib.inner_ell2Basis_left]
  rw [← h1]
  refine (lp.hasSum_inner (𝕜 := ℂ)
    (ContinuousLinearMap.adjoint T (PaperLib.ell2Basis A x)) f).congr_fun fun y ↦ ?_
  rw [RCLike.inner_apply', ← opMatrix_eq_apply, opMatrix_adjoint, ← RCLike.star_def, star_star]

/-- Coordinate formula $(T f)(x) = \sum_{y \in B} T(x, y)\, f(y)$ for any bounded operator on
$\ell^2$. -/
lemma opMatrix_apply_eq_tsum {A B : Type*}
    (T : lp (fun _ : B ↦ ℂ) 2 →L[ℂ] lp (fun _ : A ↦ ℂ) 2)
    (f : lp (fun _ : B ↦ ℂ) 2) (x : A) :
    T f x = ∑' y : B, opMatrix T x y * f y :=
  (hasSum_opMatrix_apply T f x).tsum_eq.symm

/-- Matrix multiplication for compositions of bounded operators between $\ell^2$ spaces converges
unconditionally: $(T \circ S)(x, y) = \sum_{z \in B} T(x, z)\, S(z, y)$. -/
theorem hasSum_opMatrix_comp {A B C : Type*}
    (T : lp (fun _ : B ↦ ℂ) 2 →L[ℂ] lp (fun _ : A ↦ ℂ) 2)
    (S : lp (fun _ : C ↦ ℂ) 2 →L[ℂ] lp (fun _ : B ↦ ℂ) 2) (x : A) (y : C) :
    HasSum (fun z : B ↦ opMatrix T x z * opMatrix S z y) (opMatrix (T.comp S) x y) := by
  rw [opMatrix_eq_apply]
  exact (hasSum_opMatrix_apply T (S (PaperLib.ell2Basis C y)) x).congr_fun fun z ↦ by
    rw [opMatrix_eq_apply S]

/-- Series formula $(T \circ S)(x, y) = \sum_{z \in B} T(x, z)\, S(z, y)$ for operator
composition. -/
lemma opMatrix_comp {A B C : Type*}
    (T : lp (fun _ : B ↦ ℂ) 2 →L[ℂ] lp (fun _ : A ↦ ℂ) 2)
    (S : lp (fun _ : C ↦ ℂ) 2 →L[ℂ] lp (fun _ : B ↦ ℂ) 2) (x : A) (y : C) :
    opMatrix (T.comp S) x y = ∑' z : B, opMatrix T x z * opMatrix S z y :=
  (hasSum_opMatrix_comp T S x y).tsum_eq.symm

/-- Series formula $(T S)(x, y) = \sum_{z \in A} T(x, z)\, S(z, y)$ for operator multiplication. -/
lemma opMatrix_mul {A : Type*}
    (T S : lp (fun _ : A ↦ ℂ) 2 →L[ℂ] lp (fun _ : A ↦ ℂ) 2) (x y : A) :
    opMatrix (T * S) x y = ∑' z : A, opMatrix T x z * opMatrix S z y :=
  opMatrix_comp T S x y

/-- Finite matrix-multiplication formula when row $x$ of $T$ is supported in a finite set $F$. -/
theorem opMatrix_mul_of_finite_row {A : Type*}
    (T S : lp (fun _ : A ↦ ℂ) 2 →L[ℂ] lp (fun _ : A ↦ ℂ) 2) (x y : A) (F : Finset A)
    (hrow : ∀ z : A, opMatrix T x z ≠ 0 → z ∈ F) :
    opMatrix (T * S) x y = ∑ z ∈ F, opMatrix T x z * opMatrix S z y := by
  rw [opMatrix_mul, tsum_eq_sum]
  intro z hz
  have h0 : opMatrix T x z = 0 := by_contra fun hne ↦ hz (hrow z hne)
  rw [h0, zero_mul]

/-- Finite matrix-multiplication formula when column $y$ of $S$ is supported in a finite set
$F$. -/
theorem opMatrix_mul_of_finite_col {A : Type*}
    (T S : lp (fun _ : A ↦ ℂ) 2 →L[ℂ] lp (fun _ : A ↦ ℂ) 2) (x y : A) (F : Finset A)
    (hcol : ∀ z : A, opMatrix S z y ≠ 0 → z ∈ F) :
    opMatrix (T * S) x y = ∑ z ∈ F, opMatrix T x z * opMatrix S z y := by
  rw [opMatrix_mul, tsum_eq_sum]
  intro z hz
  have h0 : opMatrix S z y = 0 := by_contra fun hne ↦ hz (hcol z hne)
  rw [h0, mul_zero]

end MatrixRepresentation

/-! ### The Weighted Schur Test -/

section WeightedSchurTest

private lemma schur_entry_div_le {A B : Type*} {K : A → B → ℂ}
    {p : A → ℝ} {q : B → ℝ} (hp : ∀ x, 0 < p x) (hq : ∀ y, 0 < q y) {C₂ : ℝ}
    (hcol : ∀ y, Summable (fun x ↦ ‖K x y‖ * p x) ∧ ∑' x, ‖K x y‖ * p x ≤ C₂ * q y)
    (x : A) (y : B) :
    ‖K x y‖ / q y ≤ C₂ / p x := by
  have hle : ‖K x y‖ * p x ≤ C₂ * q y :=
    (Summable.le_tsum (hcol y).1 x fun z _ ↦ mul_nonneg (norm_nonneg _) (hp z).le).trans
      (hcol y).2
  rwa [div_le_div_iff₀ (hq y) (hp x)]

private lemma schur_weighted_sq_summable {A B : Type*} {K : A → B → ℂ}
    {p : A → ℝ} {q : B → ℝ} (hp : ∀ x, 0 < p x) (hq : ∀ y, 0 < q y) {C₂ : ℝ}
    (hcol : ∀ y, Summable (fun x ↦ ‖K x y‖ * p x) ∧ ∑' x, ‖K x y‖ * p x ≤ C₂ * q y)
    (f : lp (fun _ : B ↦ ℂ) 2) (x : A) :
    Summable (fun y : B ↦ (‖K x y‖ / q y) * ‖f y‖ ^ 2) := by
  have hf2 : Summable (fun y : B ↦ ‖f y‖ ^ 2) := by
    simpa [Real.rpow_two] using (lp.memℓp f).summable (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)
  refine Summable.of_nonneg_of_le (fun y ↦ by positivity [hq y]) (fun y ↦ ?_)
    (hf2.mul_left (C₂ / p x))
  exact mul_le_mul_of_nonneg_right (schur_entry_div_le hp hq hcol x y) (sq_nonneg _)

private lemma schur_row_summable_and_sq_le {A B : Type*} {K : A → B → ℂ}
    {p : A → ℝ} {q : B → ℝ} (hp : ∀ x, 0 < p x) (hq : ∀ y, 0 < q y)
    {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁)
    (hrow : ∀ x, Summable (fun y ↦ ‖K x y‖ * q y) ∧ ∑' y, ‖K x y‖ * q y ≤ C₁ * p x)
    (hcol : ∀ y, Summable (fun x ↦ ‖K x y‖ * p x) ∧ ∑' x, ‖K x y‖ * p x ≤ C₂ * q y)
    (f : lp (fun _ : B ↦ ℂ) 2) (x : A) :
    Summable (fun y : B ↦ K x y * f y) ∧
      ‖∑' y : B, K x y * f y‖ ^ 2 ≤
        (C₁ * p x) * ∑' y : B, (‖K x y‖ / q y) * ‖f y‖ ^ 2 := by
  have hw := schur_weighted_sq_summable hp hq hcol f x
  have hnonneg_g : ∀ y : B, 0 ≤ (‖K x y‖ / q y) * ‖f y‖ ^ 2 := fun y ↦ by positivity [hq y]
  have hfin : ∀ s : Finset B, ∑ y ∈ s, ‖K x y * f y‖ ≤
      Real.sqrt (C₁ * p x) * Real.sqrt (∑' y : B, (‖K x y‖ / q y) * ‖f y‖ ^ 2) := by
    intro s
    have hsplit : ∑ y ∈ s, ‖K x y * f y‖ =
        ∑ y ∈ s, Real.sqrt (‖K x y‖ * q y) * Real.sqrt ((‖K x y‖ / q y) * ‖f y‖ ^ 2) := by
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [norm_mul, ← Real.sqrt_mul (mul_nonneg (norm_nonneg _) (hq y).le)]
      have hqne : q y ≠ 0 := (hq y).ne'
      have halg : ‖K x y‖ * q y * (‖K x y‖ / q y * ‖f y‖ ^ 2) = (‖K x y‖ * ‖f y‖) ^ 2 := by
        field_simp [hqne]
      rw [halg, Real.sqrt_sq (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    rw [hsplit]
    calc ∑ y ∈ s, Real.sqrt (‖K x y‖ * q y) * Real.sqrt ((‖K x y‖ / q y) * ‖f y‖ ^ 2)
        ≤ Real.sqrt (∑ y ∈ s, ‖K x y‖ * q y) *
            Real.sqrt (∑ y ∈ s, (‖K x y‖ / q y) * ‖f y‖ ^ 2) :=
          Real.sum_sqrt_mul_sqrt_le s (fun y ↦ mul_nonneg (norm_nonneg _) (hq y).le) hnonneg_g
      _ ≤ Real.sqrt (C₁ * p x) *
            Real.sqrt (∑' y : B, (‖K x y‖ / q y) * ‖f y‖ ^ 2) := by
          gcongr
          · exact (Summable.sum_le_tsum s (fun y _ ↦ mul_nonneg (norm_nonneg _) (hq y).le)
              (hrow x).1).trans (hrow x).2
          · exact Summable.sum_le_tsum s (fun y _ ↦ hnonneg_g y) hw
  have hsum_norm : Summable (fun y : B ↦ ‖K x y * f y‖) :=
    summable_of_sum_le (fun _ ↦ norm_nonneg _) hfin
  refine ⟨hsum_norm.of_norm, ?_⟩
  have hnorm_le : ‖∑' y : B, K x y * f y‖ ≤
      Real.sqrt (C₁ * p x) * Real.sqrt (∑' y : B, (‖K x y‖ / q y) * ‖f y‖ ^ 2) :=
    (norm_tsum_le_tsum_norm hsum_norm).trans (hsum_norm.tsum_le_of_sum_le hfin)
  calc ‖∑' y : B, K x y * f y‖ ^ 2
      = ‖∑' y : B, K x y * f y‖ * ‖∑' y : B, K x y * f y‖ := sq _
    _ ≤ (Real.sqrt (C₁ * p x) * Real.sqrt (∑' y : B, (‖K x y‖ / q y) * ‖f y‖ ^ 2)) *
          (Real.sqrt (C₁ * p x) * Real.sqrt (∑' y : B, (‖K x y‖ / q y) * ‖f y‖ ^ 2)) :=
        mul_self_le_mul_self (norm_nonneg _) hnorm_le
    _ = (Real.sqrt (C₁ * p x) * Real.sqrt (C₁ * p x)) *
          (Real.sqrt (∑' y : B, (‖K x y‖ / q y) * ‖f y‖ ^ 2) *
            Real.sqrt (∑' y : B, (‖K x y‖ / q y) * ‖f y‖ ^ 2)) := by ring
    _ = (C₁ * p x) * ∑' y : B, (‖K x y‖ / q y) * ‖f y‖ ^ 2 := by
        rw [Real.mul_self_sqrt (mul_nonneg hC₁ (hp x).le),
          Real.mul_self_sqrt (tsum_nonneg hnonneg_g)]

private lemma schur_l2_bound {A B : Type*} {K : A → B → ℂ}
    {p : A → ℝ} {q : B → ℝ} (hp : ∀ x, 0 < p x) (hq : ∀ y, 0 < q y)
    {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁)
    (hrow : ∀ x, Summable (fun y ↦ ‖K x y‖ * q y) ∧ ∑' y, ‖K x y‖ * q y ≤ C₁ * p x)
    (hcol : ∀ y, Summable (fun x ↦ ‖K x y‖ * p x) ∧ ∑' x, ‖K x y‖ * p x ≤ C₂ * q y)
    (f : lp (fun _ : B ↦ ℂ) 2) :
    Summable (fun x : A ↦ ‖∑' y : B, K x y * f y‖ ^ 2) ∧
      ∑' x : A, ‖∑' y : B, K x y * f y‖ ^ 2 ≤ C₁ * C₂ * ‖f‖ ^ 2 := by
  have hf2 : Summable (fun y : B ↦ ‖f y‖ ^ 2) := by
    simpa [Real.rpow_two] using (lp.memℓp f).summable (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)
  have hfnorm : ∑' y : B, ‖f y‖ ^ 2 = ‖f‖ ^ 2 := by
    simpa [Real.rpow_two] using
      (lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal) f).symm
  have hfin : ∀ t : Finset A, ∑ x ∈ t, ‖∑' y : B, K x y * f y‖ ^ 2 ≤ C₁ * C₂ * ‖f‖ ^ 2 := by
    intro t
    have hstep1 : ∑ x ∈ t, ‖∑' y : B, K x y * f y‖ ^ 2 ≤
        ∑ x ∈ t, (C₁ * p x) * ∑' y : B, (‖K x y‖ / q y) * ‖f y‖ ^ 2 :=
      Finset.sum_le_sum fun x _ ↦ (schur_row_summable_and_sq_le hp hq hC₁ hrow hcol f x).2
    have hsumm : ∀ x ∈ t, Summable (fun y : B ↦ (‖K x y‖ * p x / q y) * ‖f y‖ ^ 2) := fun x _ ↦
      ((schur_weighted_sq_summable hp hq hcol f x).mul_left (p x)).congr fun y ↦ by ring
    have hrew : ∑ x ∈ t, (C₁ * p x) * ∑' y : B, (‖K x y‖ / q y) * ‖f y‖ ^ 2 =
        C₁ * ∑' y : B, ∑ x ∈ t, (‖K x y‖ * p x / q y) * ‖f y‖ ^ 2 := by
      have hinner : ∀ x : A, (C₁ * p x) * ∑' y : B, (‖K x y‖ / q y) * ‖f y‖ ^ 2 =
          C₁ * ∑' y : B, (‖K x y‖ * p x / q y) * ‖f y‖ ^ 2 := fun x ↦ by
        rw [mul_assoc, ← tsum_mul_left]; congr 1; exact tsum_congr fun y ↦ by ring
      simp_rw [hinner, ← Finset.mul_sum]; rw [Summable.tsum_finsetSum hsumm]
    have hpoint : ∀ y : B, ∑ x ∈ t, (‖K x y‖ * p x / q y) * ‖f y‖ ^ 2 ≤ C₂ * ‖f y‖ ^ 2 := fun y ↦ by
      have hfact : ∑ x ∈ t, (‖K x y‖ * p x / q y) * ‖f y‖ ^ 2 =
          ((∑ x ∈ t, ‖K x y‖ * p x) / q y) * ‖f y‖ ^ 2 := by rw [Finset.sum_div, Finset.sum_mul]
      rw [hfact]
      have hdiv : (∑ x ∈ t, ‖K x y‖ * p x) / q y ≤ C₂ := by
        rw [div_le_iff₀ (hq y)]
        exact (Summable.sum_le_tsum t (fun x _ ↦ mul_nonneg (norm_nonneg _) (hp x).le)
          (hcol y).1).trans (hcol y).2
      exact mul_le_mul_of_nonneg_right hdiv (sq_nonneg _)
    calc ∑ x ∈ t, ‖∑' y : B, K x y * f y‖ ^ 2
        ≤ C₁ * ∑' y : B, ∑ x ∈ t, (‖K x y‖ * p x / q y) * ‖f y‖ ^ 2 := hrew ▸ hstep1
      _ ≤ C₁ * ∑' y : B, C₂ * ‖f y‖ ^ 2 :=
          mul_le_mul_of_nonneg_left
            (Summable.tsum_le_tsum hpoint (summable_sum hsumm) (hf2.mul_left C₂)) hC₁
      _ = C₁ * C₂ * ‖f‖ ^ 2 := by rw [tsum_mul_left, hfnorm, mul_assoc]
  have hsum : Summable (fun x : A ↦ ‖∑' y : B, K x y * f y‖ ^ 2) :=
    summable_of_sum_le (fun _ ↦ sq_nonneg _) hfin
  exact ⟨hsum, hsum.tsum_le_of_sum_le hfin⟩

/-- The bounded linear operator $\ell^2(B, \mathbb{C}) \to \ell^2(A, \mathbb{C})$ constructed by
the rectangular weighted Schur test from a kernel $K : A \to B \to \mathbb{C}$, positive weights
$p : A \to (0, \infty)$ and $q : B \to (0, \infty)$, and row/column bounds $C_1, C_2 \ge 0$. -/
noncomputable def clmOfWeightedSchurTest {A B : Type*} (K : A → B → ℂ)
    (p : A → ℝ) (q : B → ℝ) (hp : ∀ x, 0 < p x) (hq : ∀ y, 0 < q y)
    (C₁ C₂ : ℝ) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hrow : ∀ x, Summable (fun y ↦ ‖K x y‖ * q y) ∧ ∑' y, ‖K x y‖ * q y ≤ C₁ * p x)
    (hcol : ∀ y, Summable (fun x ↦ ‖K x y‖ * p x) ∧ ∑' x, ‖K x y‖ * p x ≤ C₂ * q y) :
    lp (fun _ : B ↦ ℂ) 2 →L[ℂ] lp (fun _ : A ↦ ℂ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨fun x ↦ ∑' y : B, K x y * f y,
        (memℓp_gen_iff (by norm_num)).mpr (by
          simpa [Real.rpow_two] using (schur_l2_bound hp hq hC₁ hrow hcol f).1)⟩
      map_add' := fun f g ↦ by
        ext x
        change ∑' y : B, K x y * (f y + g y) =
          (∑' y : B, K x y * f y) + ∑' y : B, K x y * g y
        simp_rw [mul_add]
        exact (schur_row_summable_and_sq_le hp hq hC₁ hrow hcol f x).1.tsum_add
          (schur_row_summable_and_sq_le hp hq hC₁ hrow hcol g x).1
      map_smul' := fun c f ↦ by
        ext x
        change ∑' y : B, K x y * (c * f y) = c * ∑' y : B, K x y * f y
        simp_rw [mul_left_comm]; exact tsum_mul_left }
    (Real.sqrt (C₁ * C₂))
    fun f ↦ by
      let y : lp (fun _ : A ↦ ℂ) 2 := ⟨fun x ↦ ∑' z : B, K x z * f z,
        (memℓp_gen_iff (by norm_num)).mpr (by
          simpa [Real.rpow_two] using (schur_l2_bound hp hq hC₁ hrow hcol f).1)⟩
      have hnorm : ‖y‖ ^ 2 = ∑' x : A, ‖∑' z : B, K x z * f z‖ ^ 2 := by
        simpa [Real.rpow_two] using
          lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal) y
      have hsq : ‖y‖ ^ 2 ≤ (Real.sqrt (C₁ * C₂) * ‖f‖) ^ 2 := by
        rw [hnorm, mul_pow, Real.sq_sqrt (mul_nonneg hC₁ hC₂)]
        exact (schur_l2_bound hp hq hC₁ hrow hcol f).2
      exact nonneg_le_nonneg_of_sq_le_sq (by positivity) (by simpa [sq] using hsq)

@[simp, grind =] lemma clmOfWeightedSchurTest_apply {A B : Type*} (K : A → B → ℂ)
    (p : A → ℝ) (q : B → ℝ) (hp : ∀ x, 0 < p x) (hq : ∀ y, 0 < q y)
    (C₁ C₂ : ℝ) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hrow : ∀ x, Summable (fun y ↦ ‖K x y‖ * q y) ∧ ∑' y, ‖K x y‖ * q y ≤ C₁ * p x)
    (hcol : ∀ y, Summable (fun x ↦ ‖K x y‖ * p x) ∧ ∑' x, ‖K x y‖ * p x ≤ C₂ * q y)
    (f : lp (fun _ : B ↦ ℂ) 2) (x : A) :
    clmOfWeightedSchurTest K p q hp hq C₁ C₂ hC₁ hC₂ hrow hcol f x =
      ∑' y : B, K x y * f y := rfl

@[simp, grind =] lemma opMatrix_clmOfWeightedSchurTest {A B : Type*} (K : A → B → ℂ)
    (p : A → ℝ) (q : B → ℝ) (hp : ∀ x, 0 < p x) (hq : ∀ y, 0 < q y)
    (C₁ C₂ : ℝ) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hrow : ∀ x, Summable (fun y ↦ ‖K x y‖ * q y) ∧ ∑' y, ‖K x y‖ * q y ≤ C₁ * p x)
    (hcol : ∀ y, Summable (fun x ↦ ‖K x y‖ * p x) ∧ ∑' x, ‖K x y‖ * p x ≤ C₂ * q y) :
    opMatrix (clmOfWeightedSchurTest K p q hp hq C₁ C₂ hC₁ hC₂ hrow hcol) = K := by
  ext x y
  rw [opMatrix_eq_apply, clmOfWeightedSchurTest_apply, tsum_eq_single y]
  · rw [PaperLib.ell2Basis_apply_self, mul_one]
  · intro z hz; rw [PaperLib.ell2Basis_apply_of_ne hz, mul_zero]

/-- Operator-norm bound $\|T\| \le \sqrt{C_1 C_2}$ for `clmOfWeightedSchurTest`. -/
theorem norm_clmOfWeightedSchurTest_le {A B : Type*} (K : A → B → ℂ)
    (p : A → ℝ) (q : B → ℝ) (hp : ∀ x, 0 < p x) (hq : ∀ y, 0 < q y)
    (C₁ C₂ : ℝ) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hrow : ∀ x, Summable (fun y ↦ ‖K x y‖ * q y) ∧ ∑' y, ‖K x y‖ * q y ≤ C₁ * p x)
    (hcol : ∀ y, Summable (fun x ↦ ‖K x y‖ * p x) ∧ ∑' x, ‖K x y‖ * p x ≤ C₂ * q y) :
    ‖clmOfWeightedSchurTest K p q hp hq C₁ C₂ hC₁ hC₂ hrow hcol‖ ≤ Real.sqrt (C₁ * C₂) :=
  LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg _) _

/-- Rectangular weighted Schur test: given a kernel $K : A \to B \to \mathbb{C}$ and positive
weights $p : A \to (0, \infty)$ and $q : B \to (0, \infty)$ satisfying weighted row and column sum
bounds with constants $C_1, C_2 \ge 0$, there exists a unique bounded linear operator
$T : \ell^2(B, \mathbb{C}) \to \ell^2(A, \mathbb{C})$ with matrix representation $K$, and it
satisfies $\|T\| \le \sqrt{C_1 C_2}$. -/
theorem existsUnique_clm_of_weighted_schur_test {A B : Type*} (K : A → B → ℂ)
    (p : A → ℝ) (q : B → ℝ) (hp : ∀ x, 0 < p x) (hq : ∀ y, 0 < q y)
    (C₁ C₂ : ℝ) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hrow : ∀ x, Summable (fun y ↦ ‖K x y‖ * q y) ∧ ∑' y, ‖K x y‖ * q y ≤ C₁ * p x)
    (hcol : ∀ y, Summable (fun x ↦ ‖K x y‖ * p x) ∧ ∑' x, ‖K x y‖ * p x ≤ C₂ * q y) :
    ∃! T : lp (fun _ : B ↦ ℂ) 2 →L[ℂ] lp (fun _ : A ↦ ℂ) 2,
      opMatrix T = K ∧ ‖T‖ ≤ Real.sqrt (C₁ * C₂) := by
  refine ⟨clmOfWeightedSchurTest K p q hp hq C₁ C₂ hC₁ hC₂ hrow hcol,
    ⟨opMatrix_clmOfWeightedSchurTest .., norm_clmOfWeightedSchurTest_le ..⟩, ?_⟩
  rintro S ⟨hS, _⟩
  exact opMatrix_injective (hS.trans (opMatrix_clmOfWeightedSchurTest ..).symm)

/-- Operator-norm bound $\|T\| \le \sqrt{C_1 C_2}$ for an existing bounded linear operator whose
matrix satisfies the weighted Schur test. -/
theorem norm_le_of_weighted_schur_test {A B : Type*}
    (T : lp (fun _ : B ↦ ℂ) 2 →L[ℂ] lp (fun _ : A ↦ ℂ) 2)
    (p : A → ℝ) (q : B → ℝ) (hp : ∀ x, 0 < p x) (hq : ∀ y, 0 < q y)
    (C₁ C₂ : ℝ) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hrow : ∀ x, Summable (fun y ↦ ‖opMatrix T x y‖ * q y) ∧
      ∑' y, ‖opMatrix T x y‖ * q y ≤ C₁ * p x)
    (hcol : ∀ y, Summable (fun x ↦ ‖opMatrix T x y‖ * p x) ∧
      ∑' x, ‖opMatrix T x y‖ * p x ≤ C₂ * q y) :
    ‖T‖ ≤ Real.sqrt (C₁ * C₂) := by
  have heq : T = clmOfWeightedSchurTest (opMatrix T) p q hp hq C₁ C₂ hC₁ hC₂ hrow hcol :=
    opMatrix_injective (opMatrix_clmOfWeightedSchurTest ..).symm
  rw [heq]
  exact norm_clmOfWeightedSchurTest_le ..

/-- Square weighted Schur test on a nonempty index set $\Gamma$: given $K : \Gamma \to \Gamma \to
\mathbb{C}$, a positive weight $p : \Gamma \to (0, \infty)$, and real constants $C_1, C_2$ with
$\sum_z |K(x, z)| p(z) \le C_1 p(x)$ and $\sum_z |K(z, y)| p(z) \le C_2 p(y)$ for all
$x, y \in \Gamma$, there exists a unique bounded linear operator $T$ on $\ell^2(\Gamma, \mathbb{C})$
with matrix $K$ and $\|T\| \le \sqrt{C_1 C_2}$. (Nonnegativity of $C_1$ and $C_2$ is derived
automatically from `[Nonempty Γ]`.) -/
theorem existsUnique_clm_of_weighted_schur_test_self {Γ : Type*} [Nonempty Γ] (K : Γ → Γ → ℂ)
    (p : Γ → ℝ) (hp : ∀ x, 0 < p x) (C₁ C₂ : ℝ)
    (hrow : ∀ x, Summable (fun z ↦ ‖K x z‖ * p z) ∧ ∑' z, ‖K x z‖ * p z ≤ C₁ * p x)
    (hcol : ∀ y, Summable (fun z ↦ ‖K z y‖ * p z) ∧ ∑' z, ‖K z y‖ * p z ≤ C₂ * p y) :
    ∃! T : lp (fun _ : Γ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Γ ↦ ℂ) 2,
      opMatrix T = K ∧ ‖T‖ ≤ Real.sqrt (C₁ * C₂) := by
  obtain ⟨x₀⟩ := ‹Nonempty Γ›
  have hC₁ : 0 ≤ C₁ := nonneg_of_mul_nonneg_left
    ((tsum_nonneg fun z ↦ mul_nonneg (norm_nonneg _) (hp z).le).trans (hrow x₀).2) (hp x₀)
  have hC₂ : 0 ≤ C₂ := nonneg_of_mul_nonneg_left
    ((tsum_nonneg fun z ↦ mul_nonneg (norm_nonneg _) (hp z).le).trans (hcol x₀).2) (hp x₀)
  exact existsUnique_clm_of_weighted_schur_test K p p hp hp C₁ C₂ hC₁ hC₂ hrow hcol

end WeightedSchurTest

/-! ### Rank-One Matrix Units -/

section MatrixUnits

/-- Rank-one matrix unit $E_{x, y} = |\delta_x\rangle\langle \delta_y| \in
\mathcal{B}(\ell^2(\Gamma, \mathbb{C}))$ sending $f \mapsto f(y)\, \delta_x$. -/
noncomputable def matrixUnit {Γ : Type*} (x y : Γ) :
    lp (fun _ : Γ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Γ ↦ ℂ) 2 :=
  InnerProductSpace.rankOne ℂ (PaperLib.ell2Basis Γ x) (PaperLib.ell2Basis Γ y)

lemma matrixUnit_def {Γ : Type*} (x y : Γ) :
    matrixUnit x y =
      InnerProductSpace.rankOne ℂ (PaperLib.ell2Basis Γ x) (PaperLib.ell2Basis Γ y) := rfl

@[simp, grind =] lemma matrixUnit_apply {Γ : Type*} (x y : Γ) (f : lp (fun _ : Γ ↦ ℂ) 2) :
    matrixUnit x y f = f y • PaperLib.ell2Basis Γ x := by
  rw [matrixUnit_def, InnerProductSpace.rankOne_apply, PaperLib.inner_ell2Basis_left]

@[simp, grind =] lemma norm_matrixUnit {Γ : Type*} (x y : Γ) :
    ‖matrixUnit x y‖ = 1 := by
  rw [matrixUnit_def, InnerProductSpace.norm_rankOne, PaperLib.norm_ell2Basis,
    PaperLib.norm_ell2Basis, mul_one]

@[simp, grind =] lemma star_matrixUnit {Γ : Type*} (x y : Γ) :
    star (matrixUnit x y) = matrixUnit y x := by
  rw [ContinuousLinearMap.star_eq_adjoint, matrixUnit_def, InnerProductSpace.adjoint_rankOne]; rfl

/-- Multiplication of rank-one matrix units: $E_{x, y} E_{z, w} = \delta_{y, z} E_{x, w}$. -/
lemma matrixUnit_mul_matrixUnit {Γ : Type*} [DecidableEq Γ] (x y z w : Γ) :
    matrixUnit x y * matrixUnit z w = if y = z then matrixUnit x w else 0 := by
  change (matrixUnit x y).comp (matrixUnit z w) = _
  rw [matrixUnit_def, matrixUnit_def, InnerProductSpace.rankOne_comp_rankOne,
    PaperLib.inner_ell2Basis_left]
  split_ifs with h
  · subst h; rw [PaperLib.ell2Basis_apply_self, one_smul]; rfl
  · rw [PaperLib.ell2Basis_apply_of_ne h, zero_smul]

/-- The $(x, y)$ matrix entry of $E_{x, y}$ equals $1$. -/
lemma opMatrix_matrixUnit_self {Γ : Type*} (x y : Γ) :
    opMatrix (matrixUnit x y) x y = 1 := by
  rw [opMatrix_eq_apply, matrixUnit_apply, PaperLib.ell2Basis_apply_self, one_smul,
    PaperLib.ell2Basis_apply_self]

/-- Every matrix entry of $E_{x, y}$ away from $(x, y)$ vanishes. -/
lemma opMatrix_matrixUnit_of_ne {Γ : Type*} {x y s t : Γ} (h : ¬(s = x ∧ t = y)) :
    opMatrix (matrixUnit x y) s t = 0 := by
  rw [opMatrix_eq_apply, matrixUnit_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  by_cases hs : s = x
  · rw [PaperLib.ell2Basis_apply_of_ne (fun ht : y = t ↦ h ⟨hs, ht.symm⟩), zero_mul]
  · rw [PaperLib.ell2Basis_apply_of_ne hs, mul_zero]

@[simp, grind =] lemma opMatrix_matrixUnit {Γ : Type*} [DecidableEq Γ] (x y s t : Γ) :
    opMatrix (matrixUnit x y) s t = if s = x ∧ t = y then 1 else 0 := by
  split_ifs with h
  · rcases h with ⟨rfl, rfl⟩; exact opMatrix_matrixUnit_self s t
  · exact opMatrix_matrixUnit_of_ne h

end MatrixUnits

/-! ### Tubes, Finite Propagation, Constant Diagonals, and the Finite-Propagation Bound -/

section TubesAndFinitePropagation

variable {Γ : Type*} [Group Γ]

/-- The tube $\mathrm{Tube}(F) = \{(x, y) \in \Gamma \times \Gamma : x y^{-1} \in F\}$ associated
with a subset $F \subseteq \Gamma$ of a group $\Gamma$. -/
def tube (F : Set Γ) : Set (Γ × Γ) :=
  {p : Γ × Γ | p.1 * p.2⁻¹ ∈ F}

lemma tube_def (F : Set Γ) : tube F = {p : Γ × Γ | p.1 * p.2⁻¹ ∈ F} := rfl

@[simp, grind =] lemma mem_tube {F : Set Γ} {p : Γ × Γ} :
    p ∈ tube F ↔ p.1 * p.2⁻¹ ∈ F := Iff.rfl

/-- Tubes are monotone in the subset $F \subseteq \Gamma$. -/
lemma tube_mono {F G : Set Γ} (h : F ⊆ G) : tube F ⊆ tube G := fun _ hp ↦ h hp

@[simp] lemma tube_empty : tube (∅ : Set Γ) = ∅ := rfl

@[simp] lemma tube_union (F G : Set Γ) : tube (F ∪ G) = tube F ∪ tube G := rfl

/-- Predicate asserting that $T \in \mathcal{B}(\ell^2(\Gamma, \mathbb{C}))$ has finite
propagation, i.e., its matrix support lies in $\mathrm{Tube}(F)$ for some finite subset
$F \subseteq \Gamma$. -/
def HasFinitePropagation (T : lp (fun _ : Γ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Γ ↦ ℂ) 2) : Prop :=
  ∃ F : Finset Γ, ∀ x y : Γ, opMatrix T x y ≠ 0 → (x, y) ∈ tube (F : Set Γ)

lemma hasFinitePropagation_def (T : lp (fun _ : Γ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Γ ↦ ℂ) 2) :
    HasFinitePropagation T =
      (∃ F : Finset Γ, ∀ x y : Γ, opMatrix T x y ≠ 0 → (x, y) ∈ tube (F : Set Γ)) := rfl

@[simp, grind =] lemma hasFinitePropagation_iff
    (T : lp (fun _ : Γ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Γ ↦ ℂ) 2) :
    HasFinitePropagation T ↔
      ∃ F : Finset Γ, ∀ x y : Γ, opMatrix T x y ≠ 0 → (x, y) ∈ tube (F : Set Γ) := Iff.rfl

private lemma supp_add_subset_tube_union [DecidableEq Γ]
    {T S : lp (fun _ : Γ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Γ ↦ ℂ) 2} {F₁ F₂ : Finset Γ}
    (hF₁ : ∀ x y : Γ, opMatrix T x y ≠ 0 → (x, y) ∈ tube (F₁ : Set Γ))
    (hF₂ : ∀ x y : Γ, opMatrix S x y ≠ 0 → (x, y) ∈ tube (F₂ : Set Γ))
    (x y : Γ) (h : opMatrix (T + S) x y ≠ 0) :
    (x, y) ∈ tube ((F₁ ∪ F₂ : Finset Γ) : Set Γ) := by
  rw [opMatrix_add] at h
  by_cases h1 : opMatrix T x y = 0
  · rw [h1, zero_add] at h
    exact Finset.mem_coe.mpr (Finset.mem_union_right F₁ (Finset.mem_coe.mp (hF₂ x y h)))
  · exact Finset.mem_coe.mpr (Finset.mem_union_left F₂ (Finset.mem_coe.mp (hF₁ x y h1)))

private lemma supp_star_subset_tube_inv [DecidableEq Γ]
    {T : lp (fun _ : Γ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Γ ↦ ℂ) 2} {F : Finset Γ}
    (hF : ∀ x y : Γ, opMatrix T x y ≠ 0 → (x, y) ∈ tube (F : Set Γ))
    (x y : Γ) (h : opMatrix (star T) x y ≠ 0) :
    (x, y) ∈ tube ((F.image (·⁻¹) : Finset Γ) : Set Γ) := by
  rw [opMatrix_star] at h
  have hne : opMatrix T y x ≠ 0 := fun h0 ↦ h (by simp [h0])
  change x * y⁻¹ ∈ ((F.image (·⁻¹) : Finset Γ) : Set Γ)
  rw [Finset.mem_coe, Finset.mem_image]
  exact ⟨y * x⁻¹, hF y x hne, by group⟩

private lemma supp_mul_subset_tube_prod [DecidableEq Γ]
    {T S : lp (fun _ : Γ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Γ ↦ ℂ) 2} {F₁ F₂ : Finset Γ}
    (hF₁ : ∀ x y : Γ, opMatrix T x y ≠ 0 → (x, y) ∈ tube (F₁ : Set Γ))
    (hF₂ : ∀ x y : Γ, opMatrix S x y ≠ 0 → (x, y) ∈ tube (F₂ : Set Γ))
    (x y : Γ) (h : opMatrix (T * S) x y ≠ 0) :
    (x, y) ∈ tube (((F₁.biUnion fun a ↦ F₂.image (a * ·)) : Finset Γ) : Set Γ) := by
  rw [opMatrix_mul] at h
  have hex : ∃ z : Γ, opMatrix T x z * opMatrix S z y ≠ 0 := by
    by_contra hall; push Not at hall; exact h (by simp [hall])
  obtain ⟨z, hz⟩ := hex
  change x * y⁻¹ ∈ ((F₁.biUnion fun a ↦ F₂.image (a * ·)) : Set Γ)
  rw [Finset.mem_coe, Finset.mem_biUnion]
  exact ⟨x * z⁻¹, hF₁ x z (left_ne_zero_of_mul hz),
    Finset.mem_image.mpr ⟨z * y⁻¹, hF₂ z y (right_ne_zero_of_mul hz), by group⟩⟩

/-- The zero operator has finite propagation (with empty tube). -/
lemma hasFinitePropagation_zero :
    HasFinitePropagation (0 : lp (fun _ : Γ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Γ ↦ ℂ) 2) :=
  ⟨∅, fun x y h ↦ absurd (opMatrix_zero x y) h⟩

/-- The identity operator has finite propagation (with tube $\{1\}$). -/
lemma hasFinitePropagation_one :
    HasFinitePropagation (1 : lp (fun _ : Γ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Γ ↦ ℂ) 2) := by
  refine ⟨{1}, fun x y h ↦ ?_⟩
  have hxy : x = y := by_contra fun hne ↦ h (opMatrix_one_of_ne hne)
  subst hxy; simp

/-- Sums of finite-propagation operators have finite propagation. -/
lemma HasFinitePropagation.add {T S : lp (fun _ : Γ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Γ ↦ ℂ) 2}
    (hT : HasFinitePropagation T) (hS : HasFinitePropagation S) :
    HasFinitePropagation (T + S) := by
  classical
  obtain ⟨F₁, hF₁⟩ := hT; obtain ⟨F₂, hF₂⟩ := hS
  exact ⟨F₁ ∪ F₂, supp_add_subset_tube_union hF₁ hF₂⟩

/-- Negatives of finite-propagation operators have finite propagation. -/
lemma HasFinitePropagation.neg {T : lp (fun _ : Γ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Γ ↦ ℂ) 2}
    (hT : HasFinitePropagation T) : HasFinitePropagation (-T) := by
  obtain ⟨F, hF⟩ := hT; exact ⟨F, fun x y h ↦ hF x y (by simpa using h)⟩

/-- Differences of finite-propagation operators have finite propagation. -/
lemma HasFinitePropagation.sub {T S : lp (fun _ : Γ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Γ ↦ ℂ) 2}
    (hT : HasFinitePropagation T) (hS : HasFinitePropagation S) :
    HasFinitePropagation (T - S) := by
  rw [sub_eq_add_neg]; exact hT.add hS.neg

/-- Scalar multiples of finite-propagation operators have finite propagation. -/
lemma HasFinitePropagation.smul {T : lp (fun _ : Γ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Γ ↦ ℂ) 2}
    (hT : HasFinitePropagation T) (c : ℂ) : HasFinitePropagation (c • T) := by
  obtain ⟨F, hF⟩ := hT
  exact ⟨F, fun x y h ↦ hF x y (right_ne_zero_of_mul (by rwa [opMatrix_smul] at h))⟩

/-- Adjoints of finite-propagation operators have finite propagation. -/
lemma HasFinitePropagation.star {T : lp (fun _ : Γ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Γ ↦ ℂ) 2}
    (hT : HasFinitePropagation T) : HasFinitePropagation (star T) := by
  classical
  obtain ⟨F, hF⟩ := hT
  exact ⟨F.image (·⁻¹), supp_star_subset_tube_inv hF⟩

/-- Products of finite-propagation operators have finite propagation. -/
lemma HasFinitePropagation.mul {T S : lp (fun _ : Γ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Γ ↦ ℂ) 2}
    (hT : HasFinitePropagation T) (hS : HasFinitePropagation S) :
    HasFinitePropagation (T * S) := by
  classical
  obtain ⟨F₁, hF₁⟩ := hT; obtain ⟨F₂, hF₂⟩ := hS
  exact ⟨F₁.biUnion fun a ↦ F₂.image (a * ·), supp_mul_subset_tube_prod hF₁ hF₂⟩

/-- Every left regular unitary $\lambda_g$ has finite propagation (with tube $\{g\}$). -/
lemma hasFinitePropagation_leftRegularCLM (g : Γ) :
    HasFinitePropagation (PaperLib.leftRegularCLM Γ g) := by
  refine ⟨{g}, fun x y h ↦ ?_⟩
  have hxy : x = g * y := by_contra fun hne ↦ h (opMatrix_leftRegularCLM_of_ne hne)
  subst hxy; simp

/-- Every rank-one matrix unit $E_{x, y}$ has finite propagation (with tube $\{x y^{-1}\}$). -/
lemma hasFinitePropagation_matrixUnit (x y : Γ) :
    HasFinitePropagation (matrixUnit x y) := by
  refine ⟨{x * y⁻¹}, fun s t h ↦ ?_⟩
  have hst : s = x ∧ t = y := by_contra fun hne ↦ h (opMatrix_matrixUnit_of_ne hne)
  rcases hst with ⟨rfl, rfl⟩; simp

/-- The propagation $\mathrm{Prop}(T) = \inf\{|F| : F \subseteq \Gamma \text{ finite},\,
\mathrm{supp}(T) \subseteq \mathrm{Tube}(F)\}$ of an operator
$T \in \mathcal{B}(\ell^2(\Gamma, \mathbb{C}))$. (Takes value $0$ when $T$ does not have finite
propagation by the convention $\inf \emptyset = 0$ in $\mathbb{N}$.) -/
noncomputable def propagation (T : lp (fun _ : Γ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Γ ↦ ℂ) 2) : ℕ :=
  sInf {n : ℕ | ∃ F : Finset Γ, F.card = n ∧
    ∀ x y : Γ, opMatrix T x y ≠ 0 → (x, y) ∈ tube (F : Set Γ)}

lemma propagation_def (T : lp (fun _ : Γ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Γ ↦ ℂ) 2) :
    propagation T = sInf {n : ℕ | ∃ F : Finset Γ, F.card = n ∧
      ∀ x y : Γ, opMatrix T x y ≠ 0 → (x, y) ∈ tube (F : Set Γ)} := rfl

/-- If the support of $T$ is contained in $\mathrm{Tube}(F)$, then $\mathrm{Prop}(T) \le |F|$. -/
lemma propagation_le_card (T : lp (fun _ : Γ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Γ ↦ ℂ) 2) (F : Finset Γ)
    (hF : ∀ x y : Γ, opMatrix T x y ≠ 0 → (x, y) ∈ tube (F : Set Γ)) :
    propagation T ≤ F.card :=
  Nat.sInf_le ⟨F, rfl, hF⟩

/-- Every finite-propagation operator admits an optimal finite set $F$ of cardinality
$\mathrm{Prop}(T)$ whose tube contains its support. -/
lemma exists_finset_card_eq_propagation {T : lp (fun _ : Γ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Γ ↦ ℂ) 2}
    (hT : HasFinitePropagation T) :
    ∃ F : Finset Γ, F.card = propagation T ∧
      ∀ x y : Γ, opMatrix T x y ≠ 0 → (x, y) ∈ tube (F : Set Γ) := by
  obtain ⟨F₀, hF₀⟩ := hT
  exact Nat.sInf_mem (s := {n : ℕ | ∃ F : Finset Γ, F.card = n ∧
    ∀ x y : Γ, opMatrix T x y ≠ 0 → (x, y) ∈ tube (F : Set Γ)}) ⟨F₀.card, F₀, rfl, hF₀⟩

@[simp] lemma propagation_zero :
    propagation (0 : lp (fun _ : Γ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Γ ↦ ℂ) 2) = 0 :=
  Nat.eq_zero_of_le_zero (propagation_le_card 0 ∅ fun x y h ↦ absurd (opMatrix_zero x y) h)

/-- A finite-propagation operator has propagation $0$ if and only if it is the zero operator. -/
lemma propagation_eq_zero_iff {T : lp (fun _ : Γ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Γ ↦ ℂ) 2}
    (hT : HasFinitePropagation T) :
    propagation T = 0 ↔ T = 0 := by
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ by subst h0; exact propagation_zero⟩
  obtain ⟨F, hcard, hF⟩ := exists_finset_card_eq_propagation hT
  rw [h0, Finset.card_eq_zero] at hcard; subst hcard
  exact (opMatrix_eq_zero_iff T).mp (by ext x y; by_contra hne; exact absurd (hF x y hne) (by simp))

/-- Every left regular unitary $\lambda_g$ has propagation $1$. -/
lemma propagation_leftRegularCLM (g : Γ) : propagation (PaperLib.leftRegularCLM Γ g) = 1 := by
  have hle : propagation (PaperLib.leftRegularCLM Γ g) ≤ 1 := by
    refine (propagation_le_card _ {g} fun x y h ↦ ?_).trans (by simp)
    have hxy : x = g * y := by_contra fun hne ↦ h (opMatrix_leftRegularCLM_of_ne hne)
    subst hxy; simp
  have hne : propagation (PaperLib.leftRegularCLM Γ g) ≠ 0 := fun h0 ↦ by
    have hz := (propagation_eq_zero_iff (hasFinitePropagation_leftRegularCLM g)).mp h0
    have h1 := opMatrix_leftRegularCLM_of_eq (mul_one g).symm
    rw [hz, opMatrix_zero] at h1; exact zero_ne_one h1
  omega

/-- The identity operator on $\ell^2(\Gamma, \mathbb{C})$ has propagation $1$. -/
lemma propagation_one :
    propagation (1 : lp (fun _ : Γ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Γ ↦ ℂ) 2) = 1 := by
  rw [← PaperLib.leftRegularCLM_one Γ]; exact propagation_leftRegularCLM 1

/-- Every rank-one matrix unit $E_{x, y}$ has propagation $1$. -/
lemma propagation_matrixUnit (x y : Γ) : propagation (matrixUnit x y) = 1 := by
  have hle : propagation (matrixUnit x y) ≤ 1 := by
    refine (propagation_le_card _ {x * y⁻¹} fun s t h ↦ ?_).trans (by simp)
    have hst : s = x ∧ t = y := by_contra fun hne ↦ h (opMatrix_matrixUnit_of_ne hne)
    rcases hst with ⟨rfl, rfl⟩; simp
  have hne : propagation (matrixUnit x y) ≠ 0 := fun h0 ↦ by
    have hz := (propagation_eq_zero_iff (hasFinitePropagation_matrixUnit x y)).mp h0
    have h1 := opMatrix_matrixUnit_self x y
    rw [hz, opMatrix_zero] at h1; exact zero_ne_one h1
  omega

/-- Subadditivity of propagation: $\mathrm{Prop}(T + S) \le \mathrm{Prop}(T) + \mathrm{Prop}(S)$
for finite-propagation operators $T, S$. -/
lemma propagation_add_le {T S : lp (fun _ : Γ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Γ ↦ ℂ) 2}
    (hT : HasFinitePropagation T) (hS : HasFinitePropagation S) :
    propagation (T + S) ≤ propagation T + propagation S := by
  classical
  obtain ⟨F₁, h1, hF₁⟩ := exists_finset_card_eq_propagation hT
  obtain ⟨F₂, h2, hF₂⟩ := exists_finset_card_eq_propagation hS
  exact (propagation_le_card _ (F₁ ∪ F₂) (supp_add_subset_tube_union hF₁ hF₂)).trans
    ((Finset.card_union_le F₁ F₂).trans (by rw [h1, h2]))

/-- Submultiplicativity of propagation:
$\mathrm{Prop}(T S) \le \mathrm{Prop}(T)\, \mathrm{Prop}(S)$ for finite-propagation operators
$T, S$. -/
lemma propagation_mul_le {T S : lp (fun _ : Γ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Γ ↦ ℂ) 2}
    (hT : HasFinitePropagation T) (hS : HasFinitePropagation S) :
    propagation (T * S) ≤ propagation T * propagation S := by
  classical
  obtain ⟨F₁, h1, hF₁⟩ := exists_finset_card_eq_propagation hT
  obtain ⟨F₂, h2, hF₂⟩ := exists_finset_card_eq_propagation hS
  let F := F₁.biUnion fun a ↦ F₂.image (a * ·)
  have hcard : F.card ≤ F₁.card * F₂.card :=
    Finset.card_biUnion_le.trans <|
      (Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le).trans (by simp)
  exact (propagation_le_card _ F (supp_mul_subset_tube_prod hF₁ hF₂)).trans
    (hcard.trans (by rw [h1, h2]))

/-- Taking adjoints preserves propagation. -/
lemma propagation_star (T : lp (fun _ : Γ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Γ ↦ ℂ) 2) :
    propagation (star T) = propagation T := by
  classical
  have hle : ∀ U : lp (fun _ : Γ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Γ ↦ ℂ) 2,
      HasFinitePropagation U → propagation (star U) ≤ propagation U := fun U hU ↦ by
    obtain ⟨F, hcard, hF⟩ := exists_finset_card_eq_propagation hU
    exact (propagation_le_card (star U) (F.image (·⁻¹)) (supp_star_subset_tube_inv hF)).trans
      (Finset.card_image_le.trans hcard.le)
  by_cases hT : HasFinitePropagation T
  · exact le_antisymm (hle T hT) (by simpa using hle (star T) hT.star)
  · have hstar : ¬ HasFinitePropagation (star T) := fun hs ↦ hT (by simpa using hs.star)
    have h1 : {n : ℕ | ∃ F : Finset Γ, F.card = n ∧
        ∀ x y : Γ, opMatrix T x y ≠ 0 → (x, y) ∈ tube (F : Set Γ)} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨F, _, hF⟩ ↦ hT ⟨F, hF⟩
    have h2 : {n : ℕ | ∃ F : Finset Γ, F.card = n ∧
        ∀ x y : Γ, opMatrix (star T) x y ≠ 0 → (x, y) ∈ tube (F : Set Γ)} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨F, _, hF⟩ ↦ hstar ⟨F, hF⟩
    rw [propagation_def, propagation_def, h1, h2]

/-- Predicate asserting that $T \in \mathcal{B}(\ell^2(\Gamma, \mathbb{C}))$ has constant
diagonals, i.e., $T(x s, y s) = T(x, y)$ for all $s, x, y \in \Gamma$. -/
def HasConstantDiagonals (T : lp (fun _ : Γ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Γ ↦ ℂ) 2) : Prop :=
  ∀ s x y : Γ, opMatrix T (x * s) (y * s) = opMatrix T x y

lemma hasConstantDiagonals_def (T : lp (fun _ : Γ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Γ ↦ ℂ) 2) :
    HasConstantDiagonals T =
      (∀ s x y : Γ, opMatrix T (x * s) (y * s) = opMatrix T x y) := rfl

@[simp, grind =] lemma hasConstantDiagonals_iff
    (T : lp (fun _ : Γ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Γ ↦ ℂ) 2) :
    HasConstantDiagonals T ↔
      ∀ s x y : Γ, opMatrix T (x * s) (y * s) = opMatrix T x y := Iff.rfl

/-- An operator on $\ell^2(\Gamma, \mathbb{C})$ has constant diagonals if and only if it commutes
with every right regular unitary $\rho_g$. -/
theorem hasConstantDiagonals_iff_commute_rightRegularCLM
    (T : lp (fun _ : Γ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Γ ↦ ℂ) 2) :
    HasConstantDiagonals T ↔ ∀ g : Γ, Commute T (PaperLib.rightRegularCLM Γ g) := by
  have hmul_right : ∀ g x y : Γ,
      opMatrix (T * PaperLib.rightRegularCLM Γ g) x y = opMatrix T x (y * g⁻¹) := fun g x y ↦ by
    rw [opMatrix_eq_apply, opMatrix_eq_apply]
    change T (PaperLib.rightRegularCLM Γ g (PaperLib.ell2Basis Γ y)) x = _
    rw [PaperLib.rightRegularCLM_ell2Basis]
  have hmul_left : ∀ g x y : Γ,
      opMatrix (PaperLib.rightRegularCLM Γ g * T) x y = opMatrix T (x * g) y := fun g x y ↦ by
    rw [opMatrix_eq_apply, opMatrix_eq_apply]; rfl
  constructor
  · intro hdiag g
    rw [commute_iff_eq]
    refine opMatrix_injective ?_
    ext x y; rw [hmul_right, hmul_left]
    have h := hdiag g x (y * g⁻¹)
    rw [inv_mul_cancel_right] at h
    exact h.symm
  · intro hcomm s x y
    have h := congrFun (congrFun (congrArg opMatrix (hcomm s).eq) x) (y * s)
    rw [hmul_right, hmul_left, mul_inv_cancel_right] at h
    exact h.symm

/-- The zero operator has constant diagonals. -/
lemma hasConstantDiagonals_zero :
    HasConstantDiagonals (0 : lp (fun _ : Γ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Γ ↦ ℂ) 2) :=
  fun _ _ _ ↦ by simp

/-- The identity operator has constant diagonals. -/
lemma hasConstantDiagonals_one :
    HasConstantDiagonals (1 : lp (fun _ : Γ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Γ ↦ ℂ) 2) :=
  (hasConstantDiagonals_iff_commute_rightRegularCLM 1).mpr fun _ ↦ Commute.one_left _

/-- Sums of constant-diagonal operators have constant diagonals. -/
lemma HasConstantDiagonals.add {T S : lp (fun _ : Γ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Γ ↦ ℂ) 2}
    (hT : HasConstantDiagonals T) (hS : HasConstantDiagonals S) :
    HasConstantDiagonals (T + S) := fun s x y ↦ by simp [hT s x y, hS s x y]

/-- Negatives of constant-diagonal operators have constant diagonals. -/
lemma HasConstantDiagonals.neg {T : lp (fun _ : Γ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Γ ↦ ℂ) 2}
    (hT : HasConstantDiagonals T) : HasConstantDiagonals (-T) := fun s x y ↦ by simp [hT s x y]

/-- Scalar multiples of constant-diagonal operators have constant diagonals. -/
lemma HasConstantDiagonals.smul {T : lp (fun _ : Γ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Γ ↦ ℂ) 2}
    (hT : HasConstantDiagonals T) (c : ℂ) : HasConstantDiagonals (c • T) :=
  fun s x y ↦ by simp [hT s x y]

/-- Adjoints of constant-diagonal operators have constant diagonals. -/
lemma HasConstantDiagonals.star {T : lp (fun _ : Γ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Γ ↦ ℂ) 2}
    (hT : HasConstantDiagonals T) : HasConstantDiagonals (star T) := fun s x y ↦ by simp [hT s y x]

/-- Products of constant-diagonal operators have constant diagonals. -/
lemma HasConstantDiagonals.mul {T S : lp (fun _ : Γ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Γ ↦ ℂ) 2}
    (hT : HasConstantDiagonals T) (hS : HasConstantDiagonals S) :
    HasConstantDiagonals (T * S) := by
  rw [hasConstantDiagonals_iff_commute_rightRegularCLM] at hT hS ⊢
  exact fun g ↦ (hT g).mul_left (hS g)

/-- Every left regular unitary $\lambda_g$ has constant diagonals. -/
lemma hasConstantDiagonals_leftRegularCLM (g : Γ) :
    HasConstantDiagonals (PaperLib.leftRegularCLM Γ g) :=
  (hasConstantDiagonals_iff_commute_rightRegularCLM _).mpr fun h ↦
    PaperLib.commute_leftRegularCLM_rightRegularCLM g h

private lemma finProp_row_bound (K : Γ → Γ → ℂ) (F : Finset Γ) (M : ℝ) (hM : 0 ≤ M)
    (hsupp : ∀ x y : Γ, K x y ≠ 0 → x * y⁻¹ ∈ F) (hbdd : ∀ x y : Γ, ‖K x y‖ ≤ M) (x : Γ) :
    Summable (fun y : Γ ↦ ‖K x y‖ * (1 : ℝ)) ∧
      ∑' y : Γ, ‖K x y‖ * (1 : ℝ) ≤ ((F.card : ℝ) * M) * 1 := by
  classical
  let S : Finset Γ := F.image (fun f ↦ f⁻¹ * x)
  have hzero : ∀ y ∉ S, ‖K x y‖ * (1 : ℝ) = 0 := fun y hy ↦ by
    have hK0 : K x y = 0 := by_contra fun hne ↦
      hy (Finset.mem_image.mpr ⟨x * y⁻¹, hsupp x y hne, by group⟩)
    simp [hK0]
  refine ⟨summable_of_ne_finset_zero hzero, ?_⟩
  rw [tsum_eq_sum hzero, mul_one]
  calc ∑ y ∈ S, ‖K x y‖ * 1
      ≤ ∑ _y ∈ S, M := Finset.sum_le_sum fun y _ ↦ by simpa using hbdd x y
    _ = (S.card : ℝ) * M := by simp
    _ ≤ (F.card : ℝ) * M := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr Finset.card_image_le) hM

private lemma finProp_col_bound (K : Γ → Γ → ℂ) (F : Finset Γ) (M : ℝ) (hM : 0 ≤ M)
    (hsupp : ∀ x y : Γ, K x y ≠ 0 → x * y⁻¹ ∈ F) (hbdd : ∀ x y : Γ, ‖K x y‖ ≤ M) (y : Γ) :
    Summable (fun x : Γ ↦ ‖K x y‖ * (1 : ℝ)) ∧
      ∑' x : Γ, ‖K x y‖ * (1 : ℝ) ≤ ((F.card : ℝ) * M) * 1 := by
  classical
  let T : Finset Γ := F.image (fun f ↦ f * y)
  have hzero : ∀ x ∉ T, ‖K x y‖ * (1 : ℝ) = 0 := fun x hx ↦ by
    have hK0 : K x y = 0 := by_contra fun hne ↦
      hx (Finset.mem_image.mpr ⟨x * y⁻¹, hsupp x y hne, by group⟩)
    simp [hK0]
  refine ⟨summable_of_ne_finset_zero hzero, ?_⟩
  rw [tsum_eq_sum hzero, mul_one]
  calc ∑ x ∈ T, ‖K x y‖ * 1
      ≤ ∑ _x ∈ T, M := Finset.sum_le_sum fun x _ ↦ by simpa using hbdd x y
    _ = (T.card : ℝ) * M := by simp
    _ ≤ (F.card : ℝ) * M := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr Finset.card_image_le) hM

/-- Bounded linear operator on $\ell^2(\Gamma, \mathbb{C})$ constructed from a uniformly bounded
matrix $K : \Gamma \to \Gamma \to \mathbb{C}$ supported in $\mathrm{Tube}(F)$ for a finite set
$F \subseteq \Gamma$. -/
noncomputable def clmOfFinitePropagation (K : Γ → Γ → ℂ) (F : Finset Γ) (M : ℝ) (hM : 0 ≤ M)
    (hsupp : ∀ x y : Γ, K x y ≠ 0 → x * y⁻¹ ∈ F) (hbdd : ∀ x y : Γ, ‖K x y‖ ≤ M) :
    lp (fun _ : Γ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Γ ↦ ℂ) 2 :=
  clmOfWeightedSchurTest K (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ zero_lt_one) (fun _ ↦ zero_lt_one)
    ((F.card : ℝ) * M) ((F.card : ℝ) * M) (by positivity) (by positivity)
    (by exact finProp_row_bound K F M hM hsupp hbdd)
    (by exact finProp_col_bound K F M hM hsupp hbdd)

@[simp, grind =] lemma opMatrix_clmOfFinitePropagation (K : Γ → Γ → ℂ) (F : Finset Γ) (M : ℝ)
    (hM : 0 ≤ M) (hsupp : ∀ x y : Γ, K x y ≠ 0 → x * y⁻¹ ∈ F)
    (hbdd : ∀ x y : Γ, ‖K x y‖ ≤ M) :
    opMatrix (clmOfFinitePropagation K F M hM hsupp hbdd) = K :=
  opMatrix_clmOfWeightedSchurTest ..

/-- Finite-propagation operator-norm bound $\|T\| \le |F|\, M$ for `clmOfFinitePropagation`. -/
theorem norm_clmOfFinitePropagation_le (K : Γ → Γ → ℂ) (F : Finset Γ) (M : ℝ) (hM : 0 ≤ M)
    (hsupp : ∀ x y : Γ, K x y ≠ 0 → x * y⁻¹ ∈ F) (hbdd : ∀ x y : Γ, ‖K x y‖ ≤ M) :
    ‖clmOfFinitePropagation K F M hM hsupp hbdd‖ ≤ (F.card : ℝ) * M := by
  have h := norm_clmOfWeightedSchurTest_le K (fun _ ↦ 1) (fun _ ↦ 1)
    (fun _ ↦ zero_lt_one) (fun _ ↦ zero_lt_one)
    ((F.card : ℝ) * M) ((F.card : ℝ) * M) (by positivity) (by positivity)
    (finProp_row_bound K F M hM hsupp hbdd)
    (finProp_col_bound K F M hM hsupp hbdd)
  rwa [Real.sqrt_mul_self (by positivity)] at h

/-- Every operator built by `clmOfFinitePropagation` has finite propagation. -/
lemma hasFinitePropagation_clmOfFinitePropagation (K : Γ → Γ → ℂ) (F : Finset Γ) (M : ℝ)
    (hM : 0 ≤ M) (hsupp : ∀ x y : Γ, K x y ≠ 0 → x * y⁻¹ ∈ F)
    (hbdd : ∀ x y : Γ, ‖K x y‖ ≤ M) :
    HasFinitePropagation (clmOfFinitePropagation K F M hM hsupp hbdd) :=
  ⟨F, fun x y h ↦ hsupp x y (by rwa [opMatrix_clmOfFinitePropagation] at h)⟩

/-- Finite-propagation existence and norm bound: a matrix $K : \Gamma \to \Gamma \to \mathbb{C}$
supported in $\mathrm{Tube}(F)$ for a finite subset $F \subseteq \Gamma$ with uniform entrywise
bound $M \ge 0$ represents a unique bounded linear operator $T$ on $\ell^2(\Gamma, \mathbb{C})$,
and $\|T\| \le |F|\, M$. -/
theorem existsUnique_clm_of_finite_propagation (K : Γ → Γ → ℂ) (F : Finset Γ) (M : ℝ)
    (hM : 0 ≤ M) (hsupp : ∀ x y : Γ, K x y ≠ 0 → x * y⁻¹ ∈ F)
    (hbdd : ∀ x y : Γ, ‖K x y‖ ≤ M) :
    ∃! T : lp (fun _ : Γ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Γ ↦ ℂ) 2,
      opMatrix T = K ∧ ‖T‖ ≤ (F.card : ℝ) * M := by
  refine ⟨clmOfFinitePropagation K F M hM hsupp hbdd,
    ⟨opMatrix_clmOfFinitePropagation K F M hM hsupp hbdd,
     norm_clmOfFinitePropagation_le K F M hM hsupp hbdd⟩, ?_⟩
  rintro S ⟨hS, _⟩
  exact opMatrix_injective (hS.trans (opMatrix_clmOfFinitePropagation K F M hM hsupp hbdd).symm)

/-- Operator-norm bound $\|T\| \le |F|\, \|T\|_\infty$ for any operator supported in
$\mathrm{Tube}(F)$. -/
theorem norm_le_card_mul_opMatrixSupNorm
    (T : lp (fun _ : Γ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Γ ↦ ℂ) 2) (F : Finset Γ)
    (hF : ∀ x y : Γ, opMatrix T x y ≠ 0 → (x, y) ∈ tube (F : Set Γ)) :
    ‖T‖ ≤ (F.card : ℝ) * opMatrixSupNorm T := by
  have heq : T = clmOfFinitePropagation (opMatrix T) F (opMatrixSupNorm T)
      (opMatrixSupNorm_nonneg T) (fun x y h ↦ hF x y h) (norm_opMatrix_le_opMatrixSupNorm T) :=
    opMatrix_injective
      (opMatrix_clmOfFinitePropagation (opMatrix T) F (opMatrixSupNorm T)
        (opMatrixSupNorm_nonneg T) (fun x y h ↦ hF x y h)
        (norm_opMatrix_le_opMatrixSupNorm T)).symm
  conv_lhs => rw [heq]
  exact norm_clmOfFinitePropagation_le (opMatrix T) F (opMatrixSupNorm T)
    (opMatrixSupNorm_nonneg T) (fun x y h ↦ hF x y h) (norm_opMatrix_le_opMatrixSupNorm T)

/-- Operator-norm bound $\|T\| \le \mathrm{Prop}(T)\, \|T\|_\infty$ for every finite-propagation
operator $T \in \mathcal{B}(\ell^2(\Gamma, \mathbb{C}))$. -/
theorem norm_le_propagation_mul_opMatrixSupNorm
    (T : lp (fun _ : Γ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Γ ↦ ℂ) 2) (hT : HasFinitePropagation T) :
    ‖T‖ ≤ (propagation T : ℝ) * opMatrixSupNorm T := by
  obtain ⟨F, hcard, hF⟩ := exists_finset_card_eq_propagation hT
  rw [← hcard]
  exact norm_le_card_mul_opMatrixSupNorm T F hF

end TubesAndFinitePropagation

/-! ### Algebraic Uniform Roe Algebra $\mathbb{C}_u[\Gamma]$ and Uniform Roe Algebra $C^*_u(\Gamma)$
-/

section UniformRoeAlgebra

/-- The algebraic uniform Roe algebra $\mathbb{C}_u[\Gamma]$ consisting of all bounded linear
operators on $\ell^2(\Gamma, \mathbb{C})$ with finite propagation. -/
noncomputable def algebraicUniformRoe (Γ : Type*) [Group Γ] :
    StarSubalgebra ℂ (lp (fun _ : Γ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Γ ↦ ℂ) 2) where
  carrier := {T | HasFinitePropagation T}
  mul_mem' hT hS := hT.mul hS
  one_mem' := hasFinitePropagation_one
  add_mem' hT hS := hT.add hS
  zero_mem' := hasFinitePropagation_zero
  algebraMap_mem' c := by rw [Algebra.algebraMap_eq_smul_one]; exact hasFinitePropagation_one.smul c
  star_mem' hT := hT.star

@[simp, grind =] lemma mem_algebraicUniformRoe {Γ : Type*} [Group Γ]
    {T : lp (fun _ : Γ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Γ ↦ ℂ) 2} :
    T ∈ algebraicUniformRoe Γ ↔ HasFinitePropagation T := Iff.rfl

/-- The uniform Roe $C^*$-subalgebra $C^*_u(\Gamma) = \overline{\mathbb{C}_u[\Gamma]}$ inside
$\mathcal{B}(\ell^2(\Gamma, \mathbb{C}))$. -/
noncomputable def uniformRoeSubalgebra (Γ : Type*) [Group Γ] :
    StarSubalgebra ℂ (lp (fun _ : Γ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Γ ↦ ℂ) 2) :=
  (algebraicUniformRoe Γ).topologicalClosure

lemma uniformRoeSubalgebra_def (Γ : Type*) [Group Γ] :
    uniformRoeSubalgebra Γ = (algebraicUniformRoe Γ).topologicalClosure := rfl

/-- The uniform Roe $C^*$-subalgebra is closed in operator norm. -/
instance instIsClosedUniformRoeSubalgebra (Γ : Type*) [Group Γ] :
    IsClosed (uniformRoeSubalgebra Γ :
      Set (lp (fun _ : Γ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Γ ↦ ℂ) 2)) :=
  (algebraicUniformRoe Γ).isClosed_topologicalClosure

/-- The uniform Roe $C^*$-algebra $C^*_u(\Gamma)$ of a discrete group $\Gamma$, inheriting
`CStarAlgebra`, `PartialOrder`, and `StarOrderedRing` from
$\mathcal{B}(\ell^2(\Gamma, \mathbb{C}))$. -/
abbrev UniformRoeAlgebra (Γ : Type*) [Group Γ] : Type _ := ↥(uniformRoeSubalgebra Γ)

/-- `StarOrderedRing` instance on $C^*_u(\Gamma)$ inherited from
$\mathcal{B}(\ell^2(\Gamma, \mathbb{C}))$. -/
instance instStarOrderedRingUniformRoeAlgebra.{u} (Γ : Type u) [Group Γ] :
    StarOrderedRing (UniformRoeAlgebra Γ) :=
  (fun {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : StarSubalgebra ℂ (H →L[ℂ] H)) [IsClosed (S : Set (H →L[ℂ] H))] ↦
    Subtype.starOrderedRing (𝕜 := ℂ) S) (uniformRoeSubalgebra Γ)

/-- Every algebraic uniform Roe operator belongs to the uniform Roe $C^*$-subalgebra. -/
lemma algebraicUniformRoe_le_uniformRoeSubalgebra (Γ : Type*) [Group Γ] :
    algebraicUniformRoe Γ ≤ uniformRoeSubalgebra Γ :=
  StarSubalgebra.le_topologicalClosure (algebraicUniformRoe Γ)

/-- Every finite-propagation operator belongs to the uniform Roe $C^*$-subalgebra. -/
lemma mem_uniformRoeSubalgebra_of_hasFinitePropagation {Γ : Type*} [Group Γ]
    {T : lp (fun _ : Γ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Γ ↦ ℂ) 2} (hT : HasFinitePropagation T) :
    T ∈ uniformRoeSubalgebra Γ :=
  algebraicUniformRoe_le_uniformRoeSubalgebra Γ hT

/-- Every rank-one matrix unit belongs to $\mathbb{C}_u[\Gamma]$. -/
lemma matrixUnit_mem_algebraicUniformRoe {Γ : Type*} [Group Γ] (x y : Γ) :
    matrixUnit x y ∈ algebraicUniformRoe Γ :=
  hasFinitePropagation_matrixUnit x y

/-- Every rank-one matrix unit belongs to $C^*_u(\Gamma)$. -/
lemma matrixUnit_mem_uniformRoeSubalgebra {Γ : Type*} [Group Γ] (x y : Γ) :
    matrixUnit x y ∈ uniformRoeSubalgebra Γ :=
  mem_uniformRoeSubalgebra_of_hasFinitePropagation (hasFinitePropagation_matrixUnit x y)

/-- The reduced group $C^*$-subalgebra $C^*_r(\Gamma)$ is contained in the uniform Roe
$C^*$-subalgebra $C^*_u(\Gamma)$. -/
theorem reducedGroupCStarSubalgebra_le_uniformRoeSubalgebra (Γ : Type*) [Group Γ] :
    PaperLib.reducedGroupCStarSubalgebra Γ ≤ uniformRoeSubalgebra Γ := by
  rw [PaperLib.reducedGroupCStarSubalgebra_def, uniformRoeSubalgebra_def]
  refine StarSubalgebra.topologicalClosure_mono (StarAlgebra.adjoin_le ?_)
  rintro _ ⟨g, rfl⟩; exact hasFinitePropagation_leftRegularCLM g

/-- Canonical isometric $*$-algebra embedding $C^*_r(\Gamma) \hookrightarrow C^*_u(\Gamma)$. -/
noncomputable def reducedToUniformRoe (Γ : Type*) [Group Γ] :
    PaperLib.ReducedGroupCStar Γ →⋆ₐ[ℂ] UniformRoeAlgebra Γ :=
  StarSubalgebra.inclusion (reducedGroupCStarSubalgebra_le_uniformRoeSubalgebra Γ)

lemma reducedToUniformRoe_def (Γ : Type*) [Group Γ] :
    reducedToUniformRoe Γ =
      StarSubalgebra.inclusion (reducedGroupCStarSubalgebra_le_uniformRoeSubalgebra Γ) := rfl

@[simp, grind =] lemma coe_reducedToUniformRoe {Γ : Type*} [Group Γ]
    (x : PaperLib.ReducedGroupCStar Γ) :
    (reducedToUniformRoe Γ x : lp (fun _ : Γ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Γ ↦ ℂ) 2) = x.1 := rfl

/-- The canonical embedding $C^*_r(\Gamma) \hookrightarrow C^*_u(\Gamma)$ is an isometry. -/
theorem isometry_reducedToUniformRoe (Γ : Type*) [Group Γ] :
    Isometry (reducedToUniformRoe Γ) := fun _ _ ↦ rfl

@[simp, grind =] lemma norm_reducedToUniformRoe {Γ : Type*} [Group Γ]
    (x : PaperLib.ReducedGroupCStar Γ) :
    ‖reducedToUniformRoe Γ x‖ = ‖x‖ := rfl

/-- The canonical embedding $C^*_r(\Gamma) \hookrightarrow C^*_u(\Gamma)$ is injective. -/
theorem reducedToUniformRoe_injective (Γ : Type*) [Group Γ] :
    Function.Injective (reducedToUniformRoe Γ) :=
  (isometry_reducedToUniformRoe Γ).injective

/-- The algebraic reduced group $*$-subalgebra of $\mathcal{B}(\ell^2(\Gamma, \mathbb{C}))$
consisting of operators with both finite propagation and constant diagonals. -/
noncomputable def algebraicReducedGroupCStar (Γ : Type*) [Group Γ] :
    StarSubalgebra ℂ (lp (fun _ : Γ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Γ ↦ ℂ) 2) where
  carrier := {T | HasFinitePropagation T ∧ HasConstantDiagonals T}
  mul_mem' hT hS := ⟨hT.1.mul hS.1, hT.2.mul hS.2⟩
  one_mem' := ⟨hasFinitePropagation_one, hasConstantDiagonals_one⟩
  add_mem' hT hS := ⟨hT.1.add hS.1, hT.2.add hS.2⟩
  zero_mem' := ⟨hasFinitePropagation_zero, hasConstantDiagonals_zero⟩
  algebraMap_mem' c := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact ⟨hasFinitePropagation_one.smul c, hasConstantDiagonals_one.smul c⟩
  star_mem' hT := ⟨hT.1.star, hT.2.star⟩

@[simp, grind =] lemma mem_algebraicReducedGroupCStar {Γ : Type*} [Group Γ]
    {T : lp (fun _ : Γ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Γ ↦ ℂ) 2} :
    T ∈ algebraicReducedGroupCStar Γ ↔ HasFinitePropagation T ∧ HasConstantDiagonals T := Iff.rfl

/-- Every operator with constant diagonals and support in $\mathrm{Tube}(F)$ decomposes as a finite
linear combination of left regular unitaries: $T = \sum_{g \in F} T(g, 1)\, \lambda_g$. -/
theorem eq_sum_leftRegularCLM_of_constantDiagonals {Γ : Type*} [Group Γ]
    {T : lp (fun _ : Γ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Γ ↦ ℂ) 2} (F : Finset Γ)
    (hF : ∀ x y : Γ, opMatrix T x y ≠ 0 → (x, y) ∈ tube (F : Set Γ))
    (hdiag : HasConstantDiagonals T) :
    T = ∑ g ∈ F, opMatrix T g 1 • PaperLib.leftRegularCLM Γ g := by
  classical
  refine opMatrix_injective ?_
  ext x y
  rw [opMatrix_sum]
  simp_rw [opMatrix_smul, opMatrix_leftRegularCLM, mul_ite, mul_one, mul_zero]
  have heq : ∀ g : Γ, (x = g * y) ↔ (g = x * y⁻¹) := fun g ↦
    ⟨fun h ↦ by rw [h, mul_inv_cancel_right], fun h ↦ by rw [h, inv_mul_cancel_right]⟩
  simp_rw [heq]
  by_cases hmem : x * y⁻¹ ∈ F
  · rw [Finset.sum_eq_single (x * y⁻¹)]
    · simp only [↓reduceIte]
      have h := hdiag y (x * y⁻¹) 1
      rwa [inv_mul_cancel_right, one_mul] at h
    · intro g _ hne; simp [hne]
    · intro habs; exact absurd hmem habs
  · rw [Finset.sum_eq_zero fun g hg ↦ by simp [show g ≠ x * y⁻¹ from fun h ↦ hmem (h ▸ hg)]]
    by_contra hne; exact hmem (hF x y hne)

/-- The algebraic reduced group $*$-subalgebra coincides with the $*$-subalgebra generated by the
left regular representation $\{\lambda_g : g \in \Gamma\}$. -/
theorem algebraicReducedGroupCStar_eq_adjoin (Γ : Type*) [Group Γ] :
    algebraicReducedGroupCStar Γ =
      StarAlgebra.adjoin ℂ (Set.range (PaperLib.leftRegularCLM Γ)) := by
  refine le_antisymm ?_ (StarAlgebra.adjoin_le ?_)
  · intro T ⟨⟨F, hF⟩, hdiag⟩
    rw [eq_sum_leftRegularCLM_of_constantDiagonals F hF hdiag]
    exact sum_mem fun g _ ↦
      SMulMemClass.smul_mem (opMatrix T g 1) (StarAlgebra.subset_adjoin ℂ _ ⟨g, rfl⟩)
  · rintro _ ⟨g, rfl⟩
    exact ⟨hasFinitePropagation_leftRegularCLM g, hasConstantDiagonals_leftRegularCLM g⟩

/-- The norm closure of the $*$-subalgebra of operators with finite propagation and constant
diagonals equals the reduced group $C^*$-subalgebra $C^*_r(\Gamma)$. -/
theorem algebraicReducedGroupCStar_topologicalClosure_eq (Γ : Type*) [Group Γ] :
    (algebraicReducedGroupCStar Γ).topologicalClosure = PaperLib.reducedGroupCStarSubalgebra Γ := by
  rw [algebraicReducedGroupCStar_eq_adjoin, PaperLib.reducedGroupCStarSubalgebra_def]

/-- Every operator in the reduced group $C^*$-subalgebra $C^*_r(\Gamma)$ has constant diagonals. -/
theorem hasConstantDiagonals_of_mem_reducedGroupCStarSubalgebra {Γ : Type*} [Group Γ]
    {T : lp (fun _ : Γ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Γ ↦ ℂ) 2}
    (hT : T ∈ PaperLib.reducedGroupCStarSubalgebra Γ) :
    HasConstantDiagonals T :=
  (hasConstantDiagonals_iff_commute_rightRegularCLM T).mpr fun g ↦
    PaperLib.commute_reducedGroupCStar_rightRegularCLM ⟨T, hT⟩ g

end UniformRoeAlgebra

/-! ### Concrete Witnesses on $\mathrm{Multiplicative}\,\mathbb{Z}$ -/

section ConcreteWitnesses

/-- On any nontrivial group $\Gamma$, no rank-one matrix unit $E_{x, y}$ belongs to
$C^*_r(\Gamma)$. -/
theorem matrixUnit_notMem_reducedGroupCStarSubalgebra {Γ : Type*} [Group Γ] [Nontrivial Γ]
    (x y : Γ) :
    matrixUnit x y ∉ PaperLib.reducedGroupCStarSubalgebra Γ := by
  intro hmem
  have hdiag := hasConstantDiagonals_of_mem_reducedGroupCStarSubalgebra hmem
  obtain ⟨s, hs⟩ := exists_ne (1 : Γ)
  have h := hdiag s x y
  rw [opMatrix_matrixUnit_self] at h
  have hne : x * s ≠ x := fun hx ↦ hs (mul_left_cancel (hx.trans (mul_one x).symm))
  rw [opMatrix_matrixUnit_of_ne (fun hc ↦ hne hc.1)] at h
  exact zero_ne_one h

/-- The rank-one projection $E_{1, 1}$ on $\ell^2(\mathrm{Multiplicative}\,\mathbb{Z})$ lies in the
uniform Roe $C^*$-subalgebra $C^*_u(\mathrm{Multiplicative}\,\mathbb{Z})$. -/
theorem matrixUnit_one_mem_uniformRoeSubalgebra_int :
    matrixUnit (1 : Multiplicative ℤ) 1 ∈ uniformRoeSubalgebra (Multiplicative ℤ) :=
  matrixUnit_mem_uniformRoeSubalgebra 1 1

/-- The rank-one projection $E_{1, 1}$ on $\ell^2(\mathrm{Multiplicative}\,\mathbb{Z})$ does not
lie in the reduced group $C^*$-subalgebra $C^*_r(\mathrm{Multiplicative}\,\mathbb{Z})$. -/
theorem matrixUnit_one_notMem_reducedGroupCStarSubalgebra_int :
    matrixUnit (1 : Multiplicative ℤ) 1 ∉ PaperLib.reducedGroupCStarSubalgebra (Multiplicative ℤ) :=
  matrixUnit_notMem_reducedGroupCStarSubalgebra 1 1

/-- The bilateral shift $\lambda_1$ on $\ell^2(\mathrm{Multiplicative}\,\mathbb{Z})$ lies in the
uniform Roe $C^*$-subalgebra $C^*_u(\mathrm{Multiplicative}\,\mathbb{Z})$. -/
theorem leftRegularCLM_gen_mem_uniformRoeSubalgebra_int :
    PaperLib.leftRegularCLM (Multiplicative ℤ) (Multiplicative.ofAdd (1 : ℤ)) ∈
      uniformRoeSubalgebra (Multiplicative ℤ) :=
  reducedGroupCStarSubalgebra_le_uniformRoeSubalgebra (Multiplicative ℤ)
    (PaperLib.leftRegularCLM_mem_reducedGroupCStarSubalgebra _)

/-- The reduced group $C^*$-subalgebra is strictly contained in the uniform Roe $C^*$-subalgebra
for $\mathrm{Multiplicative}\,\mathbb{Z}$. -/
theorem reducedGroupCStarSubalgebra_lt_uniformRoeSubalgebra_int :
    PaperLib.reducedGroupCStarSubalgebra (Multiplicative ℤ) <
      uniformRoeSubalgebra (Multiplicative ℤ) :=
  lt_of_le_of_ne (reducedGroupCStarSubalgebra_le_uniformRoeSubalgebra (Multiplicative ℤ))
    fun heq ↦ matrixUnit_one_notMem_reducedGroupCStarSubalgebra_int
      (heq.symm ▸ matrixUnit_one_mem_uniformRoeSubalgebra_int)

end ConcreteWitnesses

end CStarAlgebra
