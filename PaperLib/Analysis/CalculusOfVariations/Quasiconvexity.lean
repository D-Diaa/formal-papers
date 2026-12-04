/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.CalculusOfVariations.NullLagrangian
public import PaperLib.Analysis.CalculusOfVariations.RankOneConvex
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Morrey Quasiconvexity, Ball Polyconvexity, and Dacorogna's Matrix Convexity Hierarchy

This module develops Ball's polyconvexity via the vector of all $s \times s$ submatrix determinants
($1 \le s \le \min(n, m)$), Morrey's integral quasiconvexity over smooth compactly supported
variations $\varphi \in C_c^\infty(D; \mathbb{R}^m)$, and Dacorogna's four structural theorems for
matrix integrands $W : \mathbb{R}^{n \times m} \to \mathbb{R}$:

1. **Convexity Hierarchy**:
   $\text{Convex} \implies \text{Polyconvex} \implies \text{Quasiconvex} \implies
   \text{Rank-One Convex}$.
2. **Scalar and Vector Equivalence ($n = 1$ or $m = 1$)**: when $n = 1$ or $m = 1$, every
   $n \times m$ matrix has rank at most one, so convexity, polyconvexity, quasiconvexity, and
   rank-one convexity all coincide.
3. **Legendre–Hadamard Equivalence for $C^2$ Integrands**: a twice continuously differentiable
   integrand $W \in C^2(\mathbb{R}^{n \times m})$ is rank-one convex if and only if its second
   variation satisfies the Legendre–Hadamard condition
   $\sum_{i, j, \alpha, \beta} \partial_{A_{i\alpha}} \partial_{A_{j\beta}} W(A)
   \lambda_i \lambda_j \mu_\alpha \mu_\beta \ge 0$ for all $A \in \mathbb{R}^{n \times m}$,
   $\lambda \in \mathbb{R}^n$, and $\mu \in \mathbb{R}^m$.
4. **Local Lipschitz Regularity**: every rank-one convex integrand
   $W : \mathbb{R}^{n \times m} \to \mathbb{R}$ (and hence every quasiconvex or polyconvex
   integrand) is locally Lipschitz continuous (`LocallyLipschitz W`).

## Main declarations

- `Matrix.SubmatrixMinorIndex`, `Matrix.minorTuple`, `Matrix.minorTuple_def`,
  `Matrix.minorTuple_apply`, `Matrix.minorTuple_zero`, `Matrix.continuous_minorTuple`,
  `Matrix.IsPolyconvexMinors`, `Matrix.isPolyconvexMinors_def`, `Matrix.isPolyconvexMinors_iff`,
  `ConvexOn.isPolyconvexMinors`, `Matrix.isPolyconvexMinors_submatrix_det`,
  `Matrix.isPolyconvexMinors_det`, `Matrix.isPolyconvexMinors_neg_det`: index set of all
  $s \times s$ minors for $1 \le s \le \min(n, m)$, the minor vector map, Ball polyconvexity, and
  polyconvexity of $\pm \det$ and all submatrix determinants.
- `Matrix.IsQuasiconvex`, `Matrix.isQuasiconvex_def`, `Matrix.isQuasiconvex_iff`,
  `Matrix.isQuasiconvex_iff_integral`, `Matrix.IsPolyconvexMinors.isQuasiconvex`,
  `ConvexOn.isQuasiconvex`, `Matrix.IsQuasiconvex.isRankOneConvex`,
  `Matrix.exists_isQuasiconvex`, `Matrix.exists_not_isQuasiconvex`: Morrey quasiconvexity on
  bounded open domains $D \subset \mathbb{R}^n$ and the full Dacorogna implication chain.
- `Matrix.rank_le_one_of_eq_one`, `Matrix.isRankOneConvex_iff_convexOn_of_eq_one`,
  `Matrix.isQuasiconvex_iff_convexOn_of_eq_one`,
  `Matrix.isPolyconvexMinors_iff_convexOn_of_eq_one`: collapse of the hierarchy to ordinary
  convexity when $n = 1$ or $m = 1$.
- `Matrix.isRankOneConvex_iff_fderiv2_nonneg`, `Matrix.isRankOneConvex_iff_legendreHadamard`:
  second-variation and coordinate-sum Legendre–Hadamard characterizations for $C^2$ integrands.
- `Matrix.IsRankOneConvex.locallyLipschitz`, `Matrix.IsRankOneConvex.continuous`,
  `Matrix.IsQuasiconvex.locallyLipschitz`: local Lipschitz continuity via coordinate-wise
  rank-one convexity.
-/

public section

namespace Matrix

open MeasureTheory Filter Set
open scoped ContDiff Matrix Matrix.Norms.Frobenius NNReal Topology Convolution ENNReal

/-! ### Minor tuple and Ball polyconvexity for rectangular matrices -/

section PolyconvexMinors

/-- Index set parametrizing all $s \times s$ submatrix minors of an $n \times m$ matrix for
$1 \le s \le \min(n, m)$: a minor order $s$ together with strictly increasing row and column
selections `Fin s ↪o Fin n` and `Fin s ↪o Fin m`. -/
@[expose] def SubmatrixMinorIndex (n m : ℕ) : Type :=
  Σ s : {s : ℕ // 1 ≤ s ∧ s ≤ min n m}, (Fin s.1 ↪o Fin n) × (Fin s.1 ↪o Fin m)

noncomputable instance instFintypeSubmatrixMinorIndex (n m : ℕ) :
    Fintype (SubmatrixMinorIndex n m) := by
  have hfin1 : Finite {s : ℕ // 1 ≤ s ∧ s ≤ min n m} :=
    Finite.of_injective (fun s ↦ (⟨s.1, Nat.lt_succ_of_le (s.2.2.trans (min_le_left n m))⟩ :
      Fin (n + 1))) fun a b h ↦ Subtype.ext (Fin.mk.inj h)
  have hfin2 (s : {s : ℕ // 1 ≤ s ∧ s ≤ min n m}) : Finite (Fin s.1 ↪o Fin n) :=
    Finite.of_injective (fun f : Fin s.1 ↪o Fin n ↦ (f : Fin s.1 → Fin n))
      DFunLike.coe_injective
  have hfin3 (s : {s : ℕ // 1 ≤ s ∧ s ≤ min n m}) : Finite (Fin s.1 ↪o Fin m) :=
    Finite.of_injective (fun f : Fin s.1 ↪o Fin m ↦ (f : Fin s.1 → Fin m))
      DFunLike.coe_injective
  have hfin : Finite (SubmatrixMinorIndex n m) :=
    @Finite.instSigma _ _ hfin1 fun s ↦ @Finite.instProd _ _ (hfin2 s) (hfin3 s)
  exact @Fintype.ofFinite _ hfin

/-- The vector of all $s \times s$ submatrix determinants of
$A : \mathrm{Matrix}\,(\mathrm{Fin}\,n)\,(\mathrm{Fin}\,m)\,\mathbb{R}$
for $1 \le s \le \min(n, m)$. -/
@[expose] def minorTuple {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) : SubmatrixMinorIndex n m → ℝ :=
  fun idx ↦ (A.submatrix idx.2.1 idx.2.2).det

/-- Definitional formula for `Matrix.minorTuple`. -/
lemma minorTuple_def {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) :
    minorTuple A = fun idx ↦ (A.submatrix idx.2.1 idx.2.2).det := rfl

/-- Componentwise evaluation of `Matrix.minorTuple`. -/
@[simp, grind =] lemma minorTuple_apply {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (idx : SubmatrixMinorIndex n m) :
    minorTuple A idx = (A.submatrix idx.2.1 idx.2.2).det := rfl

/-- Evaluating `Matrix.minorTuple` at `0` yields `0`. -/
@[simp, grind =] lemma minorTuple_zero {n m : ℕ} :
    minorTuple (0 : Matrix (Fin n) (Fin m) ℝ) = 0 := by
  ext idx
  have hpos : 0 < idx.1.1 := idx.1.2.1
  have : NeZero idx.1.1 := ⟨hpos.ne'⟩
  simp [minorTuple_apply]

/-- Continuity of the minor-vector map `Matrix.minorTuple`. -/
theorem continuous_minorTuple {n m : ℕ} :
    Continuous (minorTuple : Matrix (Fin n) (Fin m) ℝ → SubmatrixMinorIndex n m → ℝ) := by
  refine continuous_pi fun idx ↦ Continuous.matrix_det ?_
  exact continuous_matrix fun a b ↦ continuous_id.matrix_elem (idx.2.1 a) (idx.2.2 b)

/-- Ball polyconvexity: an integrand $W : \mathrm{Matrix}\,(\mathrm{Fin}\,n)\,(\mathrm{Fin}\,m)\,
\mathbb{R} \to \mathbb{R}$ is *polyconvex* if $W(A) = g(\mathcal{M}(A))$ for some globally
convex function $g$ on the space of all $s \times s$ minors ($1 \le s \le \min(n, m)$). -/
@[expose] def IsPolyconvexMinors {n m : ℕ} (W : Matrix (Fin n) (Fin m) ℝ → ℝ) : Prop :=
  ∃ g : (SubmatrixMinorIndex n m → ℝ) → ℝ, ConvexOn ℝ Set.univ g ∧ ∀ A, W A = g (minorTuple A)

/-- Definitional formula for `Matrix.IsPolyconvexMinors`. -/
lemma isPolyconvexMinors_def {n m : ℕ} (W : Matrix (Fin n) (Fin m) ℝ → ℝ) :
    IsPolyconvexMinors W =
      ∃ g : (SubmatrixMinorIndex n m → ℝ) → ℝ,
        ConvexOn ℝ Set.univ g ∧ ∀ A, W A = g (minorTuple A) :=
  rfl

/-- Characterization of `Matrix.IsPolyconvexMinors`. -/
lemma isPolyconvexMinors_iff {n m : ℕ} {W : Matrix (Fin n) (Fin m) ℝ → ℝ} :
    IsPolyconvexMinors W ↔
      ∃ g : (SubmatrixMinorIndex n m → ℝ) → ℝ,
        ConvexOn ℝ Set.univ g ∧ ∀ A, W A = g (minorTuple A) :=
  Iff.rfl

/-- Constant matrix integrands are polyconvex. -/
theorem isPolyconvexMinors_const {n m : ℕ} (c : ℝ) :
    IsPolyconvexMinors (fun _ : Matrix (Fin n) (Fin m) ℝ ↦ c) :=
  ⟨fun _ ↦ c, convexOn_const c convex_univ, fun _ ↦ rfl⟩

/-- Polyconvex integrands are closed under addition. -/
theorem IsPolyconvexMinors.add {n m : ℕ} {W₁ W₂ : Matrix (Fin n) (Fin m) ℝ → ℝ}
    (hW₁ : IsPolyconvexMinors W₁) (hW₂ : IsPolyconvexMinors W₂) :
    IsPolyconvexMinors (fun A ↦ W₁ A + W₂ A) := by
  rcases hW₁ with ⟨g₁, hg₁, h₁⟩
  rcases hW₂ with ⟨g₂, hg₂, h₂⟩
  exact ⟨fun v ↦ g₁ v + g₂ v, hg₁.add hg₂, fun A ↦ by dsimp only; rw [h₁ A, h₂ A]⟩

/-- Polyconvex integrands are closed under multiplication by nonnegative scalars. -/
theorem IsPolyconvexMinors.smul {n m : ℕ} {W : Matrix (Fin n) (Fin m) ℝ → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hW : IsPolyconvexMinors W) :
    IsPolyconvexMinors (fun A ↦ c * W A) := by
  rcases hW with ⟨g, hg, h⟩
  exact ⟨fun v ↦ c * g v, hg.smul hc, fun A ↦ by dsimp only; rw [h A]⟩

private def finOneOrderEmb {k : ℕ} (i : Fin k) : Fin 1 ↪o Fin k where
  toFun _ := i
  inj' a b _ := Subsingleton.elim a b
  map_rel_iff' := by simp

private def minorProjMatrixLM (n m : ℕ) :
    (SubmatrixMinorIndex n m → ℝ) →ₗ[ℝ] Matrix (Fin n) (Fin m) ℝ where
  toFun v := Matrix.of fun i j ↦
    if h : 1 ≤ min n m then
      v ⟨⟨1, le_rfl, h⟩, (finOneOrderEmb i, finOneOrderEmb j)⟩
    else 0
  map_add' u v := by
    ext i j
    by_cases h : 1 ≤ min n m <;> simp [h]
    rfl
  map_smul' c v := by
    ext i j
    by_cases h : 1 ≤ min n m <;> simp [h]
    rfl

private lemma minorProjMatrixLM_minorTuple {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) :
    minorProjMatrixLM n m (minorTuple A) = A := by
  ext i j
  have hn : 1 ≤ n := Nat.succ_le_of_lt i.pos
  have hm : 1 ≤ m := Nat.succ_le_of_lt j.pos
  have hmin : 1 ≤ min n m := le_min hn hm
  let idx : SubmatrixMinorIndex n m :=
    ⟨⟨1, le_rfl, hmin⟩, (finOneOrderEmb i, finOneOrderEmb j)⟩
  have h1 : minorProjMatrixLM n m (minorTuple A) i j = minorTuple A idx := by
    simp [minorProjMatrixLM, hmin, idx]
  rw [h1, minorTuple_apply]
  simp [idx, finOneOrderEmb]
  rfl

/-- **Convex $\implies$ Polyconvex**: every globally convex matrix integrand
$W : \mathrm{Matrix}\,(\mathrm{Fin}\,n)\,(\mathrm{Fin}\,m)\,\mathbb{R} \to \mathbb{R}$ is
polyconvex with respect to `Matrix.minorTuple`. -/
theorem _root_.ConvexOn.isPolyconvexMinors {n m : ℕ} {W : Matrix (Fin n) (Fin m) ℝ → ℝ}
    (hW : ConvexOn ℝ Set.univ W) : IsPolyconvexMinors W :=
  ⟨W ∘ minorProjMatrixLM n m, by simpa using hW.comp_linearMap (minorProjMatrixLM n m),
    fun A ↦ by rw [Function.comp_apply, minorProjMatrixLM_minorTuple]⟩

/-- Every $s \times s$ submatrix determinant $A \mapsto \det(A_{r, c})$ is polyconvex. -/
theorem isPolyconvexMinors_submatrix_det {n m s : ℕ} (r : Fin s ↪o Fin n) (c : Fin s ↪o Fin m) :
    IsPolyconvexMinors (fun A : Matrix (Fin n) (Fin m) ℝ ↦ (A.submatrix r c).det) := by
  cases s with
  | zero =>
    refine ⟨fun _ ↦ 1, convexOn_const 1 convex_univ, fun A ↦ ?_⟩
    simp [Matrix.det_fin_zero]
  | succ s' =>
    have hsn : s' + 1 ≤ n := by
      simpa using Fintype.card_le_of_injective r r.injective
    have hsm : s' + 1 ≤ m := by
      simpa using Fintype.card_le_of_injective c c.injective
    let idx : SubmatrixMinorIndex n m :=
      ⟨⟨s' + 1, Nat.succ_pos s', le_min hsn hsm⟩, (r, c)⟩
    exact ⟨LinearMap.proj idx, (LinearMap.proj idx).convexOn convex_univ, fun _ ↦ rfl⟩

/-- The $n \times n$ determinant $A \mapsto \det A$ is polyconvex. -/
theorem isPolyconvexMinors_det {n : ℕ} :
    IsPolyconvexMinors (fun A : Matrix (Fin n) (Fin n) ℝ ↦ A.det) := by
  let idEmb : Fin n ↪o Fin n :=
    { toFun := id, inj' := Function.injective_id, map_rel_iff' := Iff.rfl }
  rcases isPolyconvexMinors_submatrix_det idEmb idEmb with ⟨g, hg, h⟩
  refine ⟨g, hg, fun A ↦ ?_⟩
  have hsub : A.submatrix idEmb idEmb = A := by ext i j; rfl
  rw [← hsub]
  exact h A

/-- The negated $n \times n$ determinant $A \mapsto -\det A$ is polyconvex. -/
theorem isPolyconvexMinors_neg_det {n : ℕ} :
    IsPolyconvexMinors (fun A : Matrix (Fin n) (Fin n) ℝ ↦ -A.det) := by
  cases n with
  | zero =>
    refine ⟨fun _ ↦ -1, convexOn_const (-1) convex_univ, fun A ↦ ?_⟩
    simp [Matrix.det_fin_zero]
  | succ n' =>
    let idEmb : Fin (n' + 1) ↪o Fin (n' + 1) :=
      { toFun := id, inj' := Function.injective_id, map_rel_iff' := Iff.rfl }
    let idx : SubmatrixMinorIndex (n' + 1) (n' + 1) :=
      ⟨⟨n' + 1, Nat.succ_pos n', le_min le_rfl le_rfl⟩, (idEmb, idEmb)⟩
    refine ⟨-LinearMap.proj idx, (-LinearMap.proj idx).convexOn convex_univ, fun A ↦ ?_⟩
    have hsub : A.submatrix idEmb idEmb = A := by ext i j; rfl
    rw [LinearMap.neg_apply, LinearMap.proj_apply, minorTuple_apply]
    dsimp only [idx]
    rw [hsub]

end PolyconvexMinors

/-! ### Morrey quasiconvexity and Dacorogna's hierarchy -/

section QuasiconvexityHierarchy

/-- Morrey quasiconvexity: a matrix integrand $W : \mathrm{Matrix}\,(\mathrm{Fin}\,n)\,
(\mathrm{Fin}\,m)\,\mathbb{R} \to \mathbb{R}$ is *quasiconvex* if $W$ is continuous and for
every bounded open set $D \subset (\mathrm{Fin}\,n \to \mathbb{R})$, every
$A \in \mathrm{Matrix}\,(\mathrm{Fin}\,n)\,(\mathrm{Fin}\,m)\,\mathbb{R}$, and every smooth
compactly supported test map $\varphi \in C_c^\infty(D; \mathbb{R}^m)$ (`ContDiff ℝ ∞ φ` with
`tsupport φ ⊆ D`),
$$0 \le \int_{x \in D} \bigl(W(A + D\varphi(x)) - W(A)\bigr)\,\mathrm{d}x.$$ -/
@[expose] def IsQuasiconvex {n m : ℕ} (W : Matrix (Fin n) (Fin m) ℝ → ℝ) : Prop :=
  Continuous W ∧ ∀ (D : Set (Fin n → ℝ)), IsOpen D → Bornology.IsBounded D →
    ∀ (A : Matrix (Fin n) (Fin m) ℝ) (φ : (Fin n → ℝ) → (Fin m → ℝ)),
      ContDiff ℝ ∞ φ → tsupport φ ⊆ D →
        0 ≤ ∫ x in D, (W (A + frobJacobian φ x) - W A)

/-- Definitional formula for `Matrix.IsQuasiconvex`. -/
lemma isQuasiconvex_def {n m : ℕ} (W : Matrix (Fin n) (Fin m) ℝ → ℝ) :
    IsQuasiconvex W =
      (Continuous W ∧ ∀ (D : Set (Fin n → ℝ)), IsOpen D → Bornology.IsBounded D →
        ∀ (A : Matrix (Fin n) (Fin m) ℝ) (φ : (Fin n → ℝ) → (Fin m → ℝ)),
          ContDiff ℝ ∞ φ → tsupport φ ⊆ D →
            0 ≤ ∫ x in D, (W (A + frobJacobian φ x) - W A)) := rfl

/-- Characterization of `Matrix.IsQuasiconvex`. -/
lemma isQuasiconvex_iff {n m : ℕ} {W : Matrix (Fin n) (Fin m) ℝ → ℝ} :
    IsQuasiconvex W ↔
      Continuous W ∧ ∀ (D : Set (Fin n → ℝ)), IsOpen D → Bornology.IsBounded D →
        ∀ (A : Matrix (Fin n) (Fin m) ℝ) (φ : (Fin n → ℝ) → (Fin m → ℝ)),
          ContDiff ℝ ∞ φ → tsupport φ ⊆ D →
            0 ≤ ∫ x in D, (W (A + frobJacobian φ x) - W A) := Iff.rfl

private lemma hasCompactSupport_of_tsupport_subset_bounded {n m : ℕ}
    {D : Set (Fin n → ℝ)} (hDb : Bornology.IsBounded D)
    {φ : (Fin n → ℝ) → (Fin m → ℝ)} (hsupp : tsupport φ ⊆ D) :
    HasCompactSupport φ :=
  hDb.isCompact_closure.of_isClosed_subset (isClosed_tsupport φ) (hsupp.trans subset_closure)

/-- Global-integral equivalence for `Matrix.IsQuasiconvex`: testing over all bounded open
domains $D \subset \mathbb{R}^n$ is equivalent to testing over all $\varphi \in
C_c^\infty(\mathbb{R}^n; \mathbb{R}^m)$ on $\mathbb{R}^n$. -/
theorem isQuasiconvex_iff_integral {n m : ℕ} {W : Matrix (Fin n) (Fin m) ℝ → ℝ} :
    IsQuasiconvex W ↔ Continuous W ∧
      ∀ (A : Matrix (Fin n) (Fin m) ℝ) (φ : (Fin n → ℝ) → (Fin m → ℝ)),
        ContDiff ℝ ∞ φ → HasCompactSupport φ → 0 ≤ ∫ x, (W (A + frobJacobian φ x) - W A) := by
  constructor
  · rintro ⟨hW, hqc⟩
    refine ⟨hW, fun A φ hφ hsupp ↦ ?_⟩
    obtain ⟨R, hR⟩ := hsupp.isBounded.subset_ball (0 : Fin n → ℝ)
    have hsub := hR.trans (Metric.ball_subset_ball (le_max_left R 1))
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      rw [frobJacobian_eq_zero_of_notMem_tsupport fun h ↦ hx (hsub h), add_zero, sub_self]]
    exact hqc (Metric.ball 0 (max R 1)) Metric.isOpen_ball Metric.isBounded_ball A φ hφ hsub
  · rintro ⟨hW, hqc⟩
    refine ⟨hW, fun D _ hDb A φ hφ hsupp ↦ ?_⟩
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      rw [frobJacobian_eq_zero_of_notMem_tsupport fun h ↦ hx (hsupp h), add_zero, sub_self]]
    exact hqc A φ hφ (hasCompactSupport_of_tsupport_subset_bounded hDb hsupp)

private lemma integrable_comp_frobJacobian_sub {n m : ℕ} {W : Matrix (Fin n) (Fin m) ℝ → ℝ}
    (hW : Continuous W) (A : Matrix (Fin n) (Fin m) ℝ) {φ : (Fin n → ℝ) → (Fin m → ℝ)}
    (hφ : ContDiff ℝ 1 φ) (hsupp : HasCompactSupport φ) :
    Integrable (fun x ↦ W (A + frobJacobian φ x) - W A) volume :=
  ((hW.comp (continuous_const.add (frobJacobian_continuous hφ))).sub
    continuous_const).integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact hsupp fun _ hx ↦
      by_contra fun hnot ↦ hx (by simp [frobJacobian_eq_zero_of_notMem_tsupport hnot]))

/-- Constant matrix integrands are quasiconvex. -/
theorem isQuasiconvex_const {n m : ℕ} (c : ℝ) :
    IsQuasiconvex (fun _ : Matrix (Fin n) (Fin m) ℝ ↦ c) :=
  isQuasiconvex_iff_integral.mpr ⟨continuous_const, fun _ _ _ _ ↦ by simp⟩

/-- Quasiconvex integrands are closed under addition. -/
theorem IsQuasiconvex.add {n m : ℕ} {W₁ W₂ : Matrix (Fin n) (Fin m) ℝ → ℝ}
    (hW₁ : IsQuasiconvex W₁) (hW₂ : IsQuasiconvex W₂) :
    IsQuasiconvex (fun A ↦ W₁ A + W₂ A) := by
  rw [isQuasiconvex_iff_integral] at hW₁ hW₂ ⊢
  refine ⟨hW₁.1.add hW₂.1, fun A φ hφ hsupp ↦ ?_⟩
  have h1 : ContDiff ℝ 1 φ := hφ.of_le (by simp)
  rw [show (fun x ↦ (W₁ (A + frobJacobian φ x) + W₂ (A + frobJacobian φ x)) -
        (W₁ A + W₂ A)) = fun x ↦ (W₁ (A + frobJacobian φ x) - W₁ A) +
          (W₂ (A + frobJacobian φ x) - W₂ A) from by ext; ring,
    integral_add (integrable_comp_frobJacobian_sub hW₁.1 A h1 hsupp)
      (integrable_comp_frobJacobian_sub hW₂.1 A h1 hsupp)]
  exact add_nonneg (hW₁.2 A φ hφ hsupp) (hW₂.2 A φ hφ hsupp)

/-- Quasiconvex integrands are closed under multiplication by nonnegative scalars. -/
theorem IsQuasiconvex.smul {n m : ℕ} {W : Matrix (Fin n) (Fin m) ℝ → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hW : IsQuasiconvex W) :
    IsQuasiconvex (fun A ↦ c * W A) := by
  rw [isQuasiconvex_iff_integral] at hW ⊢
  refine ⟨continuous_const.mul hW.1, fun A φ hφ hsupp ↦ ?_⟩
  rw [show (fun x ↦ c * W (A + frobJacobian φ x) - c * W A) =
      fun x ↦ c * (W (A + frobJacobian φ x) - W A) from by ext; ring, integral_const_mul]
  exact mul_nonneg hc (hW.2 A φ hφ hsupp)

/-- Quasiconvexity is invariant under right matrix translation $A \mapsto A + A_0$. -/
theorem IsQuasiconvex.comp_add_right {n m : ℕ} {W : Matrix (Fin n) (Fin m) ℝ → ℝ}
    (hW : IsQuasiconvex W) (A₀ : Matrix (Fin n) (Fin m) ℝ) :
    IsQuasiconvex (fun A ↦ W (A + A₀)) := by
  rw [isQuasiconvex_iff_integral] at hW ⊢
  refine ⟨hW.1.comp (continuous_id.add continuous_const), fun A φ hφ hsupp ↦ ?_⟩
  simpa only [add_right_comm] using hW.2 (A + A₀) φ hφ hsupp

/-- Quasiconvexity is invariant under left matrix translation $A \mapsto A_0 + A$. -/
theorem IsQuasiconvex.comp_add_left {n m : ℕ} {W : Matrix (Fin n) (Fin m) ℝ → ℝ}
    (hW : IsQuasiconvex W) (A₀ : Matrix (Fin n) (Fin m) ℝ) :
    IsQuasiconvex (fun A ↦ W (A₀ + A)) := by
  rw [isQuasiconvex_iff_integral] at hW ⊢
  refine ⟨hW.1.comp (continuous_const.add continuous_id), fun A φ hφ hsupp ↦ ?_⟩
  simpa only [add_assoc] using hW.2 (A₀ + A) φ hφ hsupp

/-- **Polyconvex $\implies$ Quasiconvex**: every polyconvex matrix integrand
$W : \mathrm{Matrix}\,(\mathrm{Fin}\,n)\,(\mathrm{Fin}\,m)\,\mathbb{R} \to \mathbb{R}$ is
quasiconvex. -/
theorem IsPolyconvexMinors.isQuasiconvex {n m : ℕ} {W : Matrix (Fin n) (Fin m) ℝ → ℝ}
    (hW : IsPolyconvexMinors W) : IsQuasiconvex W := by
  rcases hW with ⟨g, hg, hWg⟩
  have hg_cont : Continuous g := continuousOn_univ.mp (hg.continuousOn isOpen_univ)
  have hW_cont : Continuous W := by
    rw [show W = g ∘ minorTuple from funext hWg]
    exact hg_cont.comp continuous_minorTuple
  rw [isQuasiconvex_iff_integral]
  refine ⟨hW_cont, fun A φ hφ hsupp ↦ ?_⟩
  let gA : (SubmatrixMinorIndex n m → ℝ) → ℝ := fun v ↦ g (minorTuple A + v)
  have hgA_conv : ConvexOn ℝ Set.univ gA := ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ by
    have hcomb : a • (minorTuple A + u) + b • (minorTuple A + v) =
        minorTuple A + (a • u + b • v) := by
      rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hab, one_smul]
    simpa only [gA, hcomb] using hg.2 (Set.mem_univ (minorTuple A + u))
      (Set.mem_univ (minorTuple A + v)) ha hb hab⟩
  have hgA_cont : Continuous gA := continuousOn_univ.mp (hgA_conv.continuousOn isOpen_univ)
  set K : Set (Fin n → ℝ) := tsupport φ ∪ Metric.closedBall 0 1
  have hKc : IsCompact K := hsupp.union (isCompact_closedBall 0 1)
  have hKp : volume K ≠ 0 := ne_of_gt <| (Metric.isOpen_ball.measure_pos volume
    (Metric.nonempty_ball.mpr one_pos)).trans_le (measure_mono
      (Metric.ball_subset_closedBall.trans Set.subset_union_right))
  have hKr : 0 < volume.real K := ENNReal.toReal_pos hKp hKc.measure_lt_top.ne
  have hK0 {u : (Fin n → ℝ) → ℝ} (hu : ∀ x, x ∉ tsupport φ → u x = 0) :
      ∫ x in K, u x = ∫ x, u x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ hu x fun h ↦ hx (.inl h)
  let G : (Fin n → ℝ) → (SubmatrixMinorIndex n m → ℝ) :=
    fun x ↦ minorTuple (A + frobJacobian φ x) - minorTuple A
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by simp)
  have hGc : Continuous G :=
    (continuous_minorTuple.comp (continuous_const.add (frobJacobian_continuous hφ1))).sub
      continuous_const
  have hGi : IntegrableOn G K volume := hGc.continuousOn.integrableOn_compact hKc
  have havg : ⨍ x in K, G x = 0 := by
    rw [setAverage_eq]
    ext idx
    rw [Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    have hproj : (∫ x in K, G x) idx = ∫ x in K, G x idx := by
      simpa using ((ContinuousLinearMap.proj (R := ℝ) idx).integral_comp_comm hGi).symm
    rw [hproj, hK0 fun _ h ↦ by simp [G, frobJacobian_eq_zero_of_notMem_tsupport h],
      show (fun x ↦ G x idx) = fun x ↦
        ((A + frobJacobian φ x).submatrix idx.2.1 idx.2.2).det -
          (A.submatrix idx.2.1 idx.2.2).det from rfl,
      integral_submatrix_det_add_frobJacobian_sub_det idx.2.1 idx.2.2 A hφ hsupp, mul_zero]
  have hj := hgA_conv.map_set_average_le hgA_cont.continuousOn isClosed_univ hKp
    hKc.measure_lt_top.ne (Eventually.of_forall fun _ ↦ trivial) hGi
    ((hgA_cont.comp hGc).continuousOn.integrableOn_compact hKc)
  rw [havg] at hj
  have hgA0 : gA 0 = W A := by simp [gA, hWg A]
  have hgA_pt : ∀ x, gA (G x) = W (A + frobJacobian φ x) := fun x ↦ by
    simp [gA, G, hWg]
  change gA 0 ≤ ⨍ x in K, gA (G x) at hj
  rw [hgA0, setAverage_eq, smul_eq_mul, ← div_eq_inv_mul, le_div_iff₀' hKr] at hj
  simp_rw [hgA_pt] at hj
  have hWJc : Continuous (fun x ↦ W (A + frobJacobian φ x)) :=
    hW_cont.comp (continuous_const.add (frobJacobian_continuous hφ1))
  rw [← hK0 fun _ h ↦ by rw [frobJacobian_eq_zero_of_notMem_tsupport h, add_zero, sub_self],
    integral_sub (hWJc.continuousOn.integrableOn_compact hKc)
      (integrableOn_const (hs := hKc.measure_lt_top.ne)), setIntegral_const, smul_eq_mul]
  linarith

/-- **Convex $\implies$ Quasiconvex**: every globally convex matrix integrand
$W : \mathrm{Matrix}\,(\mathrm{Fin}\,n)\,(\mathrm{Fin}\,m)\,\mathbb{R} \to \mathbb{R}$ is
quasiconvex. -/
theorem _root_.ConvexOn.isQuasiconvex {n m : ℕ} {W : Matrix (Fin n) (Fin m) ℝ → ℝ}
    (hW : ConvexOn ℝ Set.univ W) : IsQuasiconvex W :=
  hW.isPolyconvexMinors.isQuasiconvex

/-- The $n \times n$ determinant $A \mapsto \det A$ is quasiconvex. -/
theorem isQuasiconvex_det {n : ℕ} :
    IsQuasiconvex (fun A : Matrix (Fin n) (Fin n) ℝ ↦ A.det) :=
  isPolyconvexMinors_det.isQuasiconvex

/-- The negated $n \times n$ determinant $A \mapsto -\det A$ is quasiconvex. -/
theorem isQuasiconvex_neg_det {n : ℕ} :
    IsQuasiconvex (fun A : Matrix (Fin n) (Fin n) ℝ ↦ -A.det) :=
  isPolyconvexMinors_neg_det.isQuasiconvex

/-! #### Quasiconvex $\implies$ Rank-One Convex via oscillatory plane-wave variations -/

private noncomputable def clmEvalMat {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (v : E) :
    (E →L[ℝ] ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous ⟨⟨fun T ↦ T v, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩ ‖v‖ fun T ↦ by
    simpa [mul_comm] using T.le_opNorm v

private noncomputable abbrev frobTopMat (n m : ℕ) : TopologicalSpace (Matrix (Fin n) (Fin m) ℝ) :=
  Matrix.frobeniusNormedAddCommGroup.toUniformSpace.toTopologicalSpace

private lemma matrix_top_eq_frobTopMat (n m : ℕ) :
    (inferInstance : TopologicalSpace (Matrix (Fin n) (Fin m) ℝ)) = frobTopMat n m :=
  le_antisymm (continuous_id_iff_le.mp <|
    @continuous_pi _ _ _ (inferInstance : TopologicalSpace (Matrix (Fin n) (Fin m) ℝ)) _ _ fun i ↦
      @continuous_pi _ _ _ (inferInstance : TopologicalSpace (Matrix (Fin n) (Fin m) ℝ)) _ _ fun j ↦
        continuous_id.matrix_elem i j)
    (continuous_id_iff_le.mp <|
      @continuous_matrix (Matrix (Fin n) (Fin m) ℝ) (Fin n) (Fin m) ℝ _ (frobTopMat n m) id
        fun i j ↦ (lipschitzWith_iff_dist_le_mul.mpr fun A B ↦ by
          simpa only [NNReal.coe_one, one_mul, dist_eq_norm, Matrix.sub_apply] using
            Matrix.norm_apply_le_frobenius_norm (A - B) i j :
          LipschitzWith (1 : NNReal) (fun A : Matrix (Fin n) (Fin m) ℝ ↦ A i j)).continuous)

private lemma fderiv2_top_congr_mat {n m : ℕ} {t₁ t₂ : TopologicalSpace (Matrix (Fin n) (Fin m) ℝ)}
    (ht : t₁ = t₂) (f : Matrix (Fin n) (Fin m) ℝ → ℝ) (A B C : Matrix (Fin n) (Fin m) ℝ) :
    @fderiv ℝ _ _ _ _ t₁ _ _ _ _ (fun X ↦ @fderiv ℝ _ _ _ _ t₁ _ _ _ _ f X B) A C =
      @fderiv ℝ _ _ _ _ t₂ _ _ _ _ (fun X ↦ @fderiv ℝ _ _ _ _ t₂ _ _ _ _ f X B) A C := by
  subst ht; rfl

private lemma fderiv_apply_eq_fderiv_fderiv2_mat {n m : ℕ}
    {f : Matrix (Fin n) (Fin m) ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (A B C : Matrix (Fin n) (Fin m) ℝ) :
    fderiv ℝ (fun X ↦ fderiv ℝ f X B) A C = fderiv ℝ (fderiv ℝ f) A C B := by
  have haux : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (g : E → ℝ),
      ContDiff ℝ 2 g → ∀ (a b c : E), fderiv ℝ (fun X ↦ fderiv ℝ g X b) a c =
        fderiv ℝ (fderiv ℝ g) a c b := fun _ _ _ g hg a b c ↦ by
    have hfd := ((hg.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero) a
    rw [show (fun X ↦ fderiv ℝ g X b) = (clmEvalMat b) ∘ fderiv ℝ g from rfl,
      ((clmEvalMat b).hasFDerivAt.comp a hfd.hasFDerivAt).fderiv]
    rfl
  have h1 : ∀ {t₁ t₂ : TopologicalSpace (Matrix (Fin n) (Fin m) ℝ)}, t₁ = t₂ →
      @fderiv ℝ _ _ _ _ t₁ _ _ _ _ (@fderiv ℝ _ _ _ _ t₁ _ _ _ _ f) A C B =
        @fderiv ℝ _ _ _ _ t₂ _ _ _ _ (@fderiv ℝ _ _ _ _ t₂ _ _ _ _ f) A C B := by
    rintro _ _ rfl; rfl
  rw [fderiv2_top_congr_mat (matrix_top_eq_frobTopMat n m),
    h1 (matrix_top_eq_frobTopMat n m)]
  exact haux (Matrix (Fin n) (Fin m) ℝ) f hf A B C

private lemma hasDerivAt_comp_line_gen {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : Differentiable ℝ f) (A B : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ f (A + s • B)) (fderiv ℝ f (A + t • B) B) t :=
  (hf (A + t • B)).hasFDerivAt.comp_hasDerivAt t
    (by simpa only [one_smul] using ((hasDerivAt_id' t).smul_const B).const_add A)

private lemma hasDerivAt_deriv_comp_line_gen {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : ContDiff ℝ 2 f) (A B : E) (t : ℝ) :
    HasDerivAt (deriv (fun s : ℝ ↦ f (A + s • B)))
      (fderiv ℝ (fun X ↦ fderiv ℝ f X B) (A + t • B) B) t := by
  rw [show deriv (fun s : ℝ ↦ f (A + s • B)) = fun s ↦ fderiv ℝ f (A + s • B) B from
    funext fun s ↦ (hasDerivAt_comp_line_gen (hf.differentiable (by decide)) A B s).deriv]
  exact hasDerivAt_comp_line_gen ((clmEvalMat B).differentiable.comp
    ((hf.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero)) A B t

private lemma exists_symm_second_diff_eq_deriv2_gen {g : ℝ → ℝ}
    (hg1 : Differentiable ℝ g) (hg2 : Differentiable ℝ (deriv g)) {s : ℝ} (hs : 0 < s) :
    ∃ ξ ∈ Set.Icc (-s) s, g s + g (-s) - 2 * g 0 = s ^ 2 * deriv (deriv g) ξ := by
  let h (t : ℝ) : ℝ := g t + g (-t) - 2 * g 0
  have hhd (t : ℝ) : HasDerivAt h (deriv g t - deriv g (-t)) t := by
    have hs' : HasDerivAt h (deriv g t + deriv g (-t) * -1) t :=
      ((hg1 t).hasDerivAt.add (HasDerivAt.comp t (hg1 (-t)).hasDerivAt (hasDerivAt_neg t)))
        |>.sub_const (2 * g 0)
    convert hs' using 1; ring
  obtain ⟨c, hc, hrat⟩ := exists_ratio_hasDerivAt_eq_ratio_slope h
    (fun t ↦ deriv g t - deriv g (-t)) hs
    (show Differentiable ℝ h from fun t ↦ (hhd t).differentiableAt).continuous.continuousOn
    (fun t _ ↦ hhd t) (fun t ↦ t ^ 2) (fun t ↦ 2 * t) (continuous_pow 2).continuousOn
    (fun t _ ↦ by convert hasDerivAt_pow 2 t using 1; ring)
  obtain ⟨ξ, hξ, hsl⟩ := exists_deriv_eq_slope (deriv g) (neg_lt_self hc.1)
    hg2.continuous.continuousOn hg2.differentiableOn
  refine ⟨ξ, ⟨by linarith [hc.1, hc.2, hξ.1], by linarith [hc.1, hc.2, hξ.2]⟩, ?_⟩
  rw [show c - -c = 2 * c by ring] at hsl
  rw [show h 0 = 0 by simp only [h, neg_zero]; ring, sub_zero, zero_pow two_ne_zero, sub_zero,
    (div_eq_iff (by linarith [hc.1] : 2 * c ≠ 0)).mp hsl.symm] at hrat
  nlinarith [mul_right_cancel₀ hc.1.ne'
    (show h s * 2 * c = (s ^ 2 * deriv (deriv g) ξ) * 2 * c by linarith)]

private lemma integral_fderiv2_nonneg_of_isQuasiconvex {n m : ℕ}
    {f : Matrix (Fin n) (Fin m) ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hqc : IsQuasiconvex f)
    (A : Matrix (Fin n) (Fin m) ℝ) {φ : (Fin n → ℝ) → (Fin m → ℝ)}
    (hφ : ContDiff ℝ ∞ φ) (hsupp : HasCompactSupport φ) :
    0 ≤ ∫ x, fderiv ℝ (fderiv ℝ f) A (frobJacobian φ x) (frobJacobian φ x) := by
  have hsm := (isQuasiconvex_iff_integral.mp hqc).2
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by simp)
  have hdc : Continuous (fun p : Matrix (Fin n) (Fin m) ℝ × Matrix (Fin n) (Fin m) ℝ ↦
      fderiv ℝ (fderiv ℝ f) p.1 p.2 p.2) :=
    ((((hf.fderiv_right (m := 1) le_rfl).continuous_fderiv one_ne_zero).comp
      continuous_fst).clm_apply continuous_snd).clm_apply continuous_snd
  have hmv (B : Matrix (Fin n) (Fin m) ℝ) {r : ℝ} (hr : 0 < r) : ∃ ξ ∈ Set.Icc (-r) r,
      f (A + r • B) + f (A + (-r) • B) - 2 * f A =
        r ^ 2 * fderiv ℝ (fderiv ℝ f) (A + ξ • B) B B := by
    obtain ⟨ξ, hξ, h⟩ := exists_symm_second_diff_eq_deriv2_gen
      (g := fun t : ℝ ↦ f (A + t • B))
      (fun t ↦ (hasDerivAt_comp_line_gen (hf.differentiable (by decide)) A B t).differentiableAt)
      (fun t ↦ (hasDerivAt_deriv_comp_line_gen hf A B t).differentiableAt) hr
    rw [(hasDerivAt_deriv_comp_line_gen hf A B ξ).deriv,
      ← fderiv2_top_congr_mat (matrix_top_eq_frobTopMat n m),
      fderiv_apply_eq_fderiv_fderiv2_mat hf] at h
    exact ⟨ξ, hξ, by simpa only [zero_smul, add_zero] using h⟩
  obtain ⟨M, hM⟩ := ((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod hsupp |>.image
    (continuous_abs.comp (hdc.comp ((continuous_const.add (continuous_fst.smul
      ((frobJacobian_continuous hφ1).comp continuous_snd))).prodMk
        ((frobJacobian_continuous hφ1).comp continuous_snd))))).bddAbove
  let s (k : ℕ) : ℝ := ((k : ℝ) + 1)⁻¹
  have hsp (k : ℕ) : 0 < s k := inv_pos.mpr (by positivity)
  let F (k : ℕ) (x : Fin n → ℝ) : ℝ := (s k)⁻¹ ^ 2 *
    (f (A + s k • frobJacobian φ x) + f (A + (-s k) • frobJacobian φ x) - 2 * f A)
  have hjs (c : ℝ) (x : Fin n → ℝ) : frobJacobian (c • φ) x = c • frobJacobian φ x :=
    frobJacobian_smul c ((hφ.differentiable (by simp)) x)
  have heq (k : ℕ) : F k = fun x ↦ (s k)⁻¹ ^ 2 *
      ((f (A + frobJacobian (s k • φ) x) - f A) +
        (f (A + frobJacobian ((-s k) • φ) x) - f A)) := by ext x; simp only [F, hjs]; ring
  have hi (c : ℝ) : Integrable (fun x ↦ f (A + frobJacobian (c • φ) x) - f A) volume :=
    integrable_comp_frobJacobian_sub hf.continuous A
      ((contDiff_const.smul hφ).of_le (by simp))
      (hsupp.smul_left (M := Fin m → ℝ) (f := fun _ ↦ c))
  have hFk (k : ℕ) : 0 ≤ ∫ x, F k x := by
    rw [heq k, integral_const_mul, integral_add (hi (s k)) (hi (-s k))]
    exact mul_nonneg (by positivity) (add_nonneg
      (hsm A _ (contDiff_const.smul hφ)
        (hsupp.smul_left (M := Fin m → ℝ) (f := fun _ ↦ s k)))
      (hsm A _ (contDiff_const.smul hφ)
        (hsupp.smul_left (M := Fin m → ℝ) (f := fun _ ↦ -s k))))
  refine ge_of_tendsto' (tendsto_integral_of_dominated_convergence
    ((tsupport φ).indicator fun _ ↦ max M 0)
    (fun k ↦ by
      rw [heq k]
      exact (((hi (s k)).add (hi (-s k))).const_mul _).aestronglyMeasurable)
    ((integrableOn_const (hs := hsupp.measure_lt_top.ne)).integrable_indicator
      hsupp.isClosed.measurableSet)
    (fun k ↦ Eventually.of_forall fun x ↦ ?_) (Eventually.of_forall fun x ↦ ?_)) hFk
  · rw [Real.norm_eq_abs]; by_cases hx : x ∈ tsupport φ
    · simp only [Set.indicator_of_mem hx]; obtain ⟨ξ, hξ, h⟩ := hmv (frobJacobian φ x) (hsp k)
      have hsl : s k ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
      rw [show F k x = fderiv ℝ (fderiv ℝ f) (A + ξ • frobJacobian φ x)
          (frobJacobian φ x) (frobJacobian φ x) by
          change (s k)⁻¹ ^ 2 * _ = _; rw [h]; field_simp [(hsp k).ne']]
      exact (hM ⟨(ξ, x), ⟨⟨by linarith [hξ.1], by linarith [hξ.2]⟩, hx⟩, rfl⟩).trans
        (le_max_left _ _)
    · have h0 : F k x = 0 := by
        dsimp only [F]; rw [frobJacobian_eq_zero_of_notMem_tsupport hx]
        simp only [smul_zero, add_zero]; ring
      simp [h0, Set.indicator_of_notMem hx]
  · choose ξ hξ hmv_k using fun k : ℕ ↦ hmv (frobJacobian φ x) (hsp k)
    rw [show (fun k ↦ F k x) = fun k ↦ fderiv ℝ (fderiv ℝ f)
        (A + ξ k • frobJacobian φ x) (frobJacobian φ x) (frobJacobian φ x) from by
      ext k; change (s k)⁻¹ ^ 2 * _ = _; rw [hmv_k k]; field_simp [(hsp k).ne']]
    have hinv : Tendsto s atTop (𝓝 (0 : ℝ)) := by
      simpa [s, one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have hξ0 : Tendsto ξ atTop (𝓝 0) := tendsto_of_tendsto_of_tendsto_of_le_of_le
      (by simpa using hinv.neg) hinv (fun k ↦ (hξ k).1) (fun k ↦ (hξ k).2)
    exact (hdc.tendsto _).comp
      ((by simpa using tendsto_const_nhds.add (hξ0.smul_const (frobJacobian φ x)) :
        Tendsto (fun k ↦ A + ξ k • frobJacobian φ x) atTop (𝓝 A)).prodMk_nhds
          tendsto_const_nhds)

private def stdBumpVec (n : ℕ) : ContDiffBump (0 : Fin n → ℝ) where
  rIn := 1
  rOut := 2
  rIn_pos := one_pos
  rIn_lt_rOut := one_lt_two

private lemma partialDeriv_mul_stdBump {n : ℕ} (i : Fin n) {f : (Fin n → ℝ) → ℝ}
    {x : Fin n → ℝ} (hf : DifferentiableAt ℝ f x)
    (hχ : DifferentiableAt ℝ (stdBumpVec n : (Fin n → ℝ) → ℝ) x) :
    fderiv ℝ (fun y ↦ f y * stdBumpVec n y) x (Pi.single i 1) =
      fderiv ℝ f x (Pi.single i 1) * stdBumpVec n x +
        f x * fderiv ℝ (stdBumpVec n : (Fin n → ℝ) → ℝ) x (Pi.single i 1) := by
  simp only [fderiv_fun_mul hf hχ, add_apply, smul_apply, smul_eq_mul]
  ring

private lemma frobJacobian_planeWave_mod {n m : ℕ} (a : Fin n → ℝ) (b : Fin m → ℝ)
    {ε : ℝ} (hε : ε ≠ 0) {g g' : ℝ → ℝ} (hg : ∀ s, HasDerivAt g (g' s) s) (x : Fin n → ℝ) :
    frobJacobian (fun y α ↦ ε * b α * g ((∑ i, a i * y i) / ε) * stdBumpVec n y) x =
      (g' ((∑ i, a i * x i) / ε) * stdBumpVec n x) • Matrix.vecMulVec a b +
        (ε * g ((∑ i, a i * x i) / ε)) •
          Matrix.vecMulVec (fun i ↦
            fderiv ℝ (stdBumpVec n : (Fin n → ℝ) → ℝ) x (Pi.single i 1)) b := by
  let θ (y : Fin n → ℝ) : ℝ := (∑ i, a i * y i) / ε
  let θL : (Fin n → ℝ) →L[ℝ] ℝ :=
    ∑ i : Fin n, (a i / ε) • ContinuousLinearMap.proj (R := ℝ) i
  have hθ_eq : θ = θL := by
    ext y
    simp only [θ, θL, FunLike.coe_sum, Finset.sum_apply,
      smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hgθ : HasFDerivAt (fun y ↦ g (θ y)) (g' (θ x) • θL) x :=
    (hg (θ x)).comp_hasFDerivAt x (hθ_eq ▸ θL.hasFDerivAt)
  have hχd : DifferentiableAt ℝ (stdBumpVec n : (Fin n → ℝ) → ℝ) x :=
    ((stdBumpVec n).contDiff (n := ⊤)).differentiable (by simp) x
  have hφd : DifferentiableAt ℝ (fun y α ↦ ε * b α * g (θ y) * stdBumpVec n y) x :=
    differentiableAt_pi.mpr fun α ↦ ((differentiableAt_const _).mul hgθ.differentiableAt).mul hχd
  ext i α
  have h1 : DifferentiableAt ℝ (fun y ↦ ε * b α * g (θ y)) x :=
    (differentiableAt_const _).mul hgθ.differentiableAt
  have hcomp : fderiv ℝ (fun y α ↦ ε * b α * g (θ y) * stdBumpVec n y) x (Pi.single i 1) α =
      fderiv ℝ (fun y ↦ ε * b α * g (θ y) * stdBumpVec n y) x (Pi.single i 1) := by
    have hL : HasFDerivAt
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) α) ∘
          fun y β ↦ ε * b β * g (θ y) * stdBumpVec n y)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) α).comp
          (fderiv ℝ (fun y β ↦ ε * b β * g (θ y) * stdBumpVec n y) x)) x :=
      (ContinuousLinearMap.proj (R := ℝ) α).hasFDerivAt.comp x hφd.hasFDerivAt
    exact (congrArg (fun T : (Fin n → ℝ) →L[ℝ] ℝ ↦ T (Pi.single i 1)) hL.fderiv).symm
  have hconst_smul : fderiv ℝ (fun y ↦ (ε * b α) * g (θ y)) x (Pi.single i 1) =
      (ε * b α) * fderiv ℝ (fun y ↦ g (θ y)) x (Pi.single i 1) := by
    rw [fderiv_const_mul hgθ.differentiableAt]
    simp [smul_apply, smul_eq_mul]
  rw [frobJacobian_apply, hcomp, partialDeriv_mul_stdBump i h1 hχd, hconst_smul, hgθ.fderiv]
  simp only [smul_apply, smul_eq_mul, Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply]
  have hθLi : θL (Pi.single i 1) = a i / ε := by
    simp [θL, Pi.single_apply]
  rw [hθLi]
  field_simp [hε]
  ring

private lemma isQuasiconvex_imp_isRankOneConvex_of_contDiff {n m : ℕ}
    {f : Matrix (Fin n) (Fin m) ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hqc : IsQuasiconvex f) :
    IsRankOneConvex f := by
  have hf1 : Differentiable ℝ f := hf.differentiable (by decide)
  rw [isRankOneConvex_iff_deriv2_nonneg
    (fun A a b s ↦
      (hasDerivAt_comp_line_gen hf1 A (Matrix.vecMulVec a b) s).differentiableAt)
    (fun A a b s ↦
      (hasDerivAt_deriv_comp_line_gen hf A (Matrix.vecMulVec a b) s).differentiableAt)]
  intro A a b
  rw [(hasDerivAt_deriv_comp_line_gen hf A (Matrix.vecMulVec a b) 0).deriv, zero_smul, add_zero,
    ← fderiv2_top_congr_mat (matrix_top_eq_frobTopMat n m),
    fderiv_apply_eq_fderiv_fderiv2_mat hf]
  set L := fderiv ℝ (fderiv ℝ f) A
  let v := Matrix.vecMulVec a b
  let χ : (Fin n → ℝ) → ℝ := stdBumpVec n
  have hχs : ContDiff ℝ ∞ χ := (stdBumpVec n).contDiff (n := ⊤)
  have hχ2i : Integrable (fun x ↦ χ x ^ 2) volume :=
    (hχs.continuous.pow 2).integrable_of_hasCompactSupport
      ((stdBumpVec n).hasCompactSupport.comp_left (sq_eq_zero_iff.mpr rfl))
  have hχ2p : 0 < ∫ x, χ x ^ 2 := integral_pos_of_integrable_nonneg_ne_zero (x := 0)
    (hχs.continuous.pow 2) hχ2i (fun _ ↦ sq_nonneg _) (by
      rw [show χ 0 = 1 from
        (stdBumpVec n).one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one)]
      norm_num)
  let B₂ (x : Fin n → ℝ) : Matrix (Fin n) (Fin m) ℝ :=
    Matrix.vecMulVec (fun i ↦ fderiv ℝ χ x (Pi.single i 1)) b
  have hB₂c : Continuous B₂ := by
    refine continuous_matrix fun i α ↦ ?_
    have hpd : Continuous (fun x ↦ fderiv ℝ χ x (Pi.single i 1)) :=
      (hχs.continuous_fderiv (by simp)).clm_apply continuous_const
    exact hpd.mul continuous_const
  have hB₂i : Integrable (fun x ↦ L (B₂ x) (B₂ x)) volume :=
    ((L.continuous.comp hB₂c).clm_apply hB₂c).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (stdBumpVec n).hasCompactSupport fun x hx ↦
        by_contra fun hnot ↦ hx <| by
          have hfd : fderiv ℝ χ x = 0 :=
            image_eq_zero_of_notMem_tsupport fun h ↦ hnot (tsupport_fderiv_subset ℝ h)
          change L (B₂ x) (B₂ x) = 0
          rw [show B₂ x = 0 by
            ext i α; simp [B₂, hfd, Matrix.vecMulVec_apply], map_zero])
  have hstep (ε : ℝ) (hε : 0 < ε) :
      0 ≤ (∫ x, χ x ^ 2) * L v v + ε ^ 2 * ∫ x, L (B₂ x) (B₂ x) := by
    let θ (x : Fin n → ℝ) : ℝ := (∑ i, a i * x i) / ε
    have hθs : ContDiff ℝ ∞ θ :=
      (ContDiff.sum fun i _ ↦
        contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin n ↦ ℝ) i)).div_const ε
    let mkφ (g : ℝ → ℝ) : (Fin n → ℝ) → (Fin m → ℝ) := fun x α ↦ ε * b α * g (θ x) * χ x
    have hmk_cd {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (mkφ g) :=
      contDiff_pi.mpr fun α ↦ (contDiff_const.mul (hg.comp hθs)).mul hχs
    have hmk_supp (g : ℝ → ℝ) : HasCompactSupport (mkφ g) :=
      HasCompactSupport.of_support_subset_isCompact (stdBumpVec n).hasCompactSupport fun x hx ↦
        subset_tsupport χ fun hχ0 ↦ hx (by ext α; simp [mkφ, hχ0])
    have hint {ψ : (Fin n → ℝ) → (Fin m → ℝ)} (hψ1 : ContDiff ℝ 1 ψ)
        (hψs : HasCompactSupport ψ) :
        Integrable (fun x ↦ L (frobJacobian ψ x) (frobJacobian ψ x)) volume :=
      ((L.continuous.comp (frobJacobian_continuous hψ1)).clm_apply
        (frobJacobian_continuous hψ1)).integrable_of_hasCompactSupport
        ((frobJacobian_hasCompactSupport hψs).comp_left (g := fun M ↦ L M M) (by simp))
    have hφ₁_cd := hmk_cd Real.contDiff_sin
    have hφ₂_cd := hmk_cd Real.contDiff_cos
    rw [← integral_mul_const, ← integral_const_mul,
      ← integral_add (hχ2i.mul_const _) (hB₂i.const_mul (ε ^ 2)),
      show (fun x ↦ χ x ^ 2 * L v v + ε ^ 2 * L (B₂ x) (B₂ x)) =
          fun x ↦ L (frobJacobian (mkφ Real.sin) x) (frobJacobian (mkφ Real.sin) x) +
            L (frobJacobian (mkφ Real.cos) x) (frobJacobian (mkφ Real.cos) x) from by
        ext x
        rw [frobJacobian_planeWave_mod a b hε.ne' Real.hasDerivAt_sin x,
          frobJacobian_planeWave_mod a b hε.ne' Real.hasDerivAt_cos x]
        simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
        linear_combination -(χ x ^ 2 * L v v + ε ^ 2 * L (B₂ x) (B₂ x)) *
          Real.cos_sq_add_sin_sq (θ x),
      integral_add (hint (hφ₁_cd.of_le (by simp)) (hmk_supp _))
        (hint (hφ₂_cd.of_le (by simp)) (hmk_supp _))]
    exact add_nonneg (integral_fderiv2_nonneg_of_isQuasiconvex hf hqc A hφ₁_cd (hmk_supp _))
      (integral_fderiv2_nonneg_of_isQuasiconvex hf hqc A hφ₂_cd (hmk_supp _))
  have hlim : Tendsto (fun k : ℕ ↦ (∫ x, χ x ^ 2) * L v v +
      (1 / ((k : ℝ) + 1)) ^ 2 * ∫ x, L (B₂ x) (B₂ x)) atTop (𝓝 ((∫ x, χ x ^ 2) * L v v)) := by
    simpa using tendsto_const_nhds.add
      (((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 2).mul_const _)
  exact nonneg_of_mul_nonneg_right (ge_of_tendsto' hlim fun k ↦ hstep _ (by positivity)) hχ2p

private noncomputable def mollifierBumpMat {d : ℕ} (k : ℕ) : ContDiffBump (0 : Fin d → ℝ) where
  rIn := 1 / (2 * ((k : ℝ) + 1))
  rOut := 1 / ((k : ℝ) + 1)
  rIn_pos := by positivity
  rIn_lt_rOut := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) k]

private noncomputable def matProdEquiv (n m : ℕ) :
    (Fin n × Fin m → ℝ) ≃L[ℝ] Matrix (Fin n) (Fin m) ℝ :=
  ({ toFun := fun v ↦ Matrix.of fun i j ↦ v (i, j)
     invFun := fun A p ↦ A p.1 p.2
     map_add' := fun _ _ ↦ rfl
     map_smul' := fun _ _ ↦ rfl
     left_inv := fun _ ↦ rfl
     right_inv := fun _ ↦ rfl } :
    (Fin n × Fin m → ℝ) ≃ₗ[ℝ] Matrix (Fin n) (Fin m) ℝ).toContinuousLinearEquiv

private noncomputable def matFlatEquiv (n m : ℕ) :
    (Fin (n * m) → ℝ) ≃L[ℝ] Matrix (Fin n) (Fin m) ℝ :=
  (ContinuousLinearEquiv.piCongrLeft ℝ (fun _ ↦ ℝ) finProdFinEquiv.symm).trans (matProdEquiv n m)

/-- **Quasiconvex $\implies$ Rank-One Convex**: every quasiconvex matrix integrand
$W : \mathrm{Matrix}\,(\mathrm{Fin}\,n)\,(\mathrm{Fin}\,m)\,\mathbb{R} \to \mathbb{R}$ is
rank-one convex. -/
theorem IsQuasiconvex.isRankOneConvex {n m : ℕ} {W : Matrix (Fin n) (Fin m) ℝ → ℝ}
    (hqc : IsQuasiconvex W) : IsRankOneConvex W := by
  let e := matFlatEquiv n m
  let b (k : ℕ) := mollifierBumpMat (d := n * m) k
  let ρ (k : ℕ) := (b k).normed volume
  let fn (k : ℕ) (A : Matrix (Fin n) (Fin m) ℝ) : ℝ :=
    (ρ k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (W ∘ e)) (e.symm A)
  have hg : Continuous (W ∘ e) := hqc.1.comp e.continuous
  have hfn_cd (k : ℕ) : ContDiff ℝ 2 (fn k) :=
    (((b k).hasCompactSupport_normed.contDiff_convolution_left (μ := volume) _
      ((b k).contDiff_normed (n := ⊤)) hg.locallyIntegrable).comp e.symm.contDiff).of_le (by simp)
  have hfn_qc (k : ℕ) : IsQuasiconvex (fn k) := by
    rw [isQuasiconvex_iff_integral]
    refine ⟨(hfn_cd k).continuous, fun A φ hφ hsupp ↦ ?_⟩
    have hρc : Continuous (ρ k) := ((b k).contDiff_normed (n := ⊤)).continuous
    have hρs : HasCompactSupport (ρ k) := (b k).hasCompactSupport_normed (μ := volume)
    have hiy (B : Matrix (Fin n) (Fin m) ℝ) : Integrable (fun y ↦ ρ k y * W (B - e y)) volume :=
      (hρc.mul (hqc.1.comp (continuous_const.sub e.continuous))).integrable_of_hasCompactSupport
        hρs.mul_right
    have hsub (x : Fin n → ℝ) : fn k (A + frobJacobian φ x) - fn k A =
        ∫ y, ρ k y * (W (A - e y + frobJacobian φ x) - W (A - e y)) := by
      simp only [fn, convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul,
        Function.comp_apply, map_sub, ContinuousLinearEquiv.apply_symm_apply]
      rw [← integral_sub (hiy _) (hiy _)]
      congr 1; ext y; rw [← mul_sub, add_sub_right_comm]
    have hfe : Continuous (fun p : (Fin n → ℝ) × (Fin (n * m) → ℝ) ↦ A - e p.2) :=
      continuous_const.sub (e.continuous.comp continuous_snd)
    have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by simp)
    have hprod : Integrable (Function.uncurry fun (x : Fin n → ℝ) (y : Fin (n * m) → ℝ) ↦
        ρ k y * (W (A - e y + frobJacobian φ x) - W (A - e y))) (volume.prod volume) :=
      ((hρc.comp continuous_snd).mul ((hqc.1.comp
        (hfe.add ((frobJacobian_continuous hφ1).comp continuous_fst))).sub (hqc.1.comp hfe))
        ).integrable_of_hasCompactSupport <|
        HasCompactSupport.of_support_subset_isCompact (hsupp.prod hρs) fun ⟨x, y⟩ hxy ↦
          by_contra fun hnot ↦ hxy <| by
            simp only [Set.mem_prod, not_and_or] at hnot
            rcases hnot with hx | hy <;>
              [simp [frobJacobian_eq_zero_of_notMem_tsupport hx];
               simp [image_eq_zero_of_notMem_tsupport hy]]
    simp_rw [hsub]
    rw [integral_integral_swap hprod]
    exact integral_nonneg fun y ↦ by
      rw [integral_const_mul]
      exact mul_nonneg ((b k).nonneg_normed y)
        ((isQuasiconvex_iff_integral.mp hqc).2 (A - e y) φ hφ hsupp)
  have htend (A : Matrix (Fin n) (Fin m) ℝ) : Tendsto (fun k ↦ fn k A) atTop (𝓝 (W A)) := by
    simpa [fn] using ContDiffBump.convolution_tendsto_right_of_continuous (μ := volume)
      (by simpa [b, mollifierBumpMat, one_div] using
        tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      hg (e.symm A)
  rw [isRankOneConvex_iff]
  exact fun A B hB ↦ ⟨convex_univ, fun s _ u _ a b ha hb hab ↦
    le_of_tendsto_of_tendsto' (htend (A + (a • s + b • u) • B))
      ((tendsto_const_nhds.smul (htend (A + s • B))).add
        (tendsto_const_nhds.smul (htend (A + u • B)))) fun k ↦
      ((isRankOneConvex_iff.mp
        (isQuasiconvex_imp_isRankOneConvex_of_contDiff (hfn_cd k) (hfn_qc k))) A B hB).2
          trivial trivial ha hb hab⟩

/-- There exists a quasiconvex integrand on $2 \times 2$ matrices (namely `Matrix.det`) that
is not globally convex. -/
theorem exists_isQuasiconvex :
    ∃ W : Matrix (Fin 2) (Fin 2) ℝ → ℝ, IsQuasiconvex W ∧ ¬ ConvexOn ℝ Set.univ W := by
  refine ⟨fun A ↦ A.det, isQuasiconvex_det, fun hconv ↦ ?_⟩
  have hmid := hconv.2 (Set.mem_univ (diagFinTwo 1 0)) (Set.mem_univ (diagFinTwo 0 1))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hcomb : (1 / 2 : ℝ) • diagFinTwo 1 0 + (1 / 2 : ℝ) • diagFinTwo 0 1 =
      diagFinTwo (1 / 2) (1 / 2) := by ext i j; fin_cases i <;> fin_cases j <;> simp
  dsimp only at hmid
  rw [hcomb, det_diagFinTwo, det_diagFinTwo, det_diagFinTwo] at hmid
  norm_num at hmid

/-- There exists an integrand on $2 \times 2$ matrices that is not quasiconvex. -/
theorem exists_not_isQuasiconvex :
    ∃ W : Matrix (Fin 2) (Fin 2) ℝ → ℝ, ¬ IsQuasiconvex W := by
  obtain ⟨W, hW⟩ := exists_not_isRankOneConvex (m := Fin 2) (n := Fin 2)
  exact ⟨W, fun hqc ↦ hW hqc.isRankOneConvex⟩

end QuasiconvexityHierarchy

/-! ### Scalar and vector equivalence ($n = 1$ or $m = 1$) -/

section ScalarVectorEquivalence

/-- When $n = 1$ or $m = 1$, every $n \times m$ real matrix has rank at most one. -/
theorem rank_le_one_of_eq_one {n m : ℕ} (h : n = 1 ∨ m = 1) (X : Matrix (Fin n) (Fin m) ℝ) :
    X.rank ≤ 1 := by
  rw [rank_le_one_iff_exists_vecMulVec]
  rcases h with rfl | rfl
  · refine ⟨fun _ ↦ 1, fun j ↦ X 0 j, ?_⟩
    ext i j; fin_cases i; simp [Matrix.vecMulVec_apply]
  · refine ⟨fun i ↦ X i 0, fun _ ↦ 1, ?_⟩
    ext i j; fin_cases j; simp [Matrix.vecMulVec_apply]

/-- **Scalar and Vector Equivalence (Rank-One Convex $\iff$ Convex)**: when $n = 1$ or $m = 1$,
rank-one convexity of $W : \mathrm{Matrix}\,(\mathrm{Fin}\,n)\,(\mathrm{Fin}\,m)\,\mathbb{R} \to
\mathbb{R}$ is equivalent to global convexity `ConvexOn ℝ Set.univ W`. -/
theorem isRankOneConvex_iff_convexOn_of_eq_one {n m : ℕ} (h : n = 1 ∨ m = 1)
    {W : Matrix (Fin n) (Fin m) ℝ → ℝ} :
    IsRankOneConvex W ↔ ConvexOn ℝ Set.univ W := by
  refine ⟨fun hW ↦ ⟨convex_univ, fun A _ B _ a b ha hb hab ↦ ?_⟩, ConvexOn.isRankOneConvex⟩
  have hline := (hW A (B - A) (rank_le_one_of_eq_one h (B - A))).2
    (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ)) ha hb hab
  have ha1 : a = 1 - b := eq_sub_of_add_eq hab
  have hcomb : A + (a * (0 : ℝ) + b * (1 : ℝ)) • (B - A) = a • A + b • B := by
    rw [mul_zero, zero_add, mul_one, ha1]
    module
  simpa only [hcomb, zero_smul, add_zero, one_smul, add_sub_cancel, smul_eq_mul] using hline

/-- When $n = 1$ or $m = 1$, Morrey quasiconvexity is equivalent to global convexity. -/
theorem isQuasiconvex_iff_convexOn_of_eq_one {n m : ℕ} (h : n = 1 ∨ m = 1)
    {W : Matrix (Fin n) (Fin m) ℝ → ℝ} :
    IsQuasiconvex W ↔ ConvexOn ℝ Set.univ W :=
  ⟨fun hW ↦ (isRankOneConvex_iff_convexOn_of_eq_one h).mp hW.isRankOneConvex,
    ConvexOn.isQuasiconvex⟩

/-- When $n = 1$ or $m = 1$, Ball polyconvexity is equivalent to global convexity. -/
theorem isPolyconvexMinors_iff_convexOn_of_eq_one {n m : ℕ} (h : n = 1 ∨ m = 1)
    {W : Matrix (Fin n) (Fin m) ℝ → ℝ} :
    IsPolyconvexMinors W ↔ ConvexOn ℝ Set.univ W :=
  ⟨fun hW ↦ (isQuasiconvex_iff_convexOn_of_eq_one h).mp hW.isQuasiconvex,
    ConvexOn.isPolyconvexMinors⟩

end ScalarVectorEquivalence

/-! ### Legendre–Hadamard characterization for $C^2$ integrands -/

section LegendreHadamard

/-- **Legendre–Hadamard Second-Variation Characterization**: for
$W \in C^2(\mathbb{R}^{n \times m})$, rank-one convexity is equivalent to nonnegativity of the
second Fréchet derivative along every rank-one outer product $\lambda \otimes \mu$. -/
theorem isRankOneConvex_iff_fderiv2_nonneg {n m : ℕ}
    {W : Matrix (Fin n) (Fin m) ℝ → ℝ} (hW : ContDiff ℝ 2 W) :
    IsRankOneConvex W ↔
      ∀ (A : Matrix (Fin n) (Fin m) ℝ) (lam : Fin n → ℝ) (mu : Fin m → ℝ),
        0 ≤ fderiv ℝ (fderiv ℝ W) A (Matrix.vecMulVec lam mu) (Matrix.vecMulVec lam mu) := by
  have hW1 : Differentiable ℝ W := hW.differentiable (by decide)
  rw [isRankOneConvex_iff_deriv2_nonneg
    (fun A a b s ↦
      (hasDerivAt_comp_line_gen hW1 A (Matrix.vecMulVec a b) s).differentiableAt)
    (fun A a b s ↦
      (hasDerivAt_deriv_comp_line_gen hW A (Matrix.vecMulVec a b) s).differentiableAt)]
  refine forall₃_congr fun A lam mu ↦ ?_
  rw [(hasDerivAt_deriv_comp_line_gen hW A (Matrix.vecMulVec lam mu) 0).deriv,
    zero_smul, add_zero, ← fderiv2_top_congr_mat (matrix_top_eq_frobTopMat n m),
    fderiv_apply_eq_fderiv_fderiv2_mat hW]

/-- **Legendre–Hadamard Coordinate-Sum Equivalence**: for $W \in C^2(\mathbb{R}^{n \times m})$,
rank-one convexity holds if and only if
$$\sum_{i=1}^n \sum_{j=1}^n \sum_{\alpha=1}^m \sum_{\beta=1}^m
  \frac{\partial^2 W(A)}{\partial A_{i\alpha}\,\partial A_{j\beta}}\,
  \lambda_i \lambda_j \mu_\alpha \mu_\beta \ge 0$$
for all $A \in \mathrm{Matrix}\,(\mathrm{Fin}\,n)\,(\mathrm{Fin}\,m)\,\mathbb{R}$,
$\lambda \in \mathrm{Fin}\,n \to \mathbb{R}$, and $\mu \in \mathrm{Fin}\,m \to \mathbb{R}$. -/
theorem isRankOneConvex_iff_legendreHadamard {n m : ℕ}
    {W : Matrix (Fin n) (Fin m) ℝ → ℝ} (hW : ContDiff ℝ 2 W) :
    IsRankOneConvex W ↔
      ∀ (A : Matrix (Fin n) (Fin m) ℝ) (lam : Fin n → ℝ) (mu : Fin m → ℝ),
        0 ≤ ∑ i : Fin n, ∑ j : Fin n, ∑ α : Fin m, ∑ β : Fin m,
          fderiv ℝ (fderiv ℝ W) A (Matrix.single i α (1 : ℝ)) (Matrix.single j β (1 : ℝ)) *
            lam i * lam j * mu α * mu β := by
  rw [isRankOneConvex_iff_fderiv2_nonneg hW]
  refine forall₃_congr fun A lam mu ↦ ?_
  have hdecomp : Matrix.vecMulVec lam mu =
      ∑ i : Fin n, ∑ α : Fin m, (lam i * mu α) • Matrix.single i α (1 : ℝ) := by
    ext p q
    simp only [Matrix.vecMulVec_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply,
      smul_eq_mul]
    rw [Finset.sum_eq_single p (fun i _ hip ↦ Finset.sum_eq_zero fun α _ ↦ by simp [hip])
      (fun h ↦ absurd (Finset.mem_univ p) h),
      Finset.sum_eq_single q (fun α _ hαq ↦ by simp [hαq])
      (fun h ↦ absurd (Finset.mem_univ q) h)]
    simp
  set L := fderiv ℝ (fderiv ℝ W) A
  have hexp : L (Matrix.vecMulVec lam mu) (Matrix.vecMulVec lam mu) =
      ∑ i : Fin n, ∑ j : Fin n, ∑ α : Fin m, ∑ β : Fin m,
        L (Matrix.single i α (1 : ℝ)) (Matrix.single j β (1 : ℝ)) *
          lam i * lam j * mu α * mu β := by
    conv_lhs => rw [hdecomp]
    simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul]
    calc (∑ j : Fin n, ∑ β : Fin m, lam j * mu β *
          ∑ i : Fin n, ∑ α : Fin m, lam i * mu α *
            L (Matrix.single i α (1 : ℝ)) (Matrix.single j β (1 : ℝ)))
        = ∑ j : Fin n, ∑ β : Fin m, ∑ i : Fin n, ∑ α : Fin m,
            L (Matrix.single i α (1 : ℝ)) (Matrix.single j β (1 : ℝ)) *
              lam i * lam j * mu α * mu β := by
            refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
            simp_rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun α _ ↦ ?_
            ring
      _ = ∑ i : Fin n, ∑ j : Fin n, ∑ α : Fin m, ∑ β : Fin m,
            L (Matrix.single i α (1 : ℝ)) (Matrix.single j β (1 : ℝ)) *
              lam i * lam j * mu α * mu β := by
            calc ∑ j : Fin n, ∑ β : Fin m, ∑ i : Fin n, ∑ α : Fin m,
                  L (Matrix.single i α (1 : ℝ)) (Matrix.single j β (1 : ℝ)) *
                    lam i * lam j * mu α * mu β
                = ∑ j : Fin n, ∑ i : Fin n, ∑ β : Fin m, ∑ α : Fin m,
                    L (Matrix.single i α (1 : ℝ)) (Matrix.single j β (1 : ℝ)) *
                      lam i * lam j * mu α * mu β :=
                  Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
              _ = ∑ i : Fin n, ∑ j : Fin n, ∑ β : Fin m, ∑ α : Fin m,
                    L (Matrix.single i α (1 : ℝ)) (Matrix.single j β (1 : ℝ)) *
                      lam i * lam j * mu α * mu β := Finset.sum_comm
              _ = ∑ i : Fin n, ∑ j : Fin n, ∑ α : Fin m, ∑ β : Fin m,
                    L (Matrix.single i α (1 : ℝ)) (Matrix.single j β (1 : ℝ)) *
                      lam i * lam j * mu α * mu β :=
                  Finset.sum_congr rfl fun i _ ↦
                    Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
  rw [hexp]

end LegendreHadamard

/-! ### Local Lipschitz continuity of rank-one convex integrands -/

section LocallyLipschitzRegularity

private lemma convexOn_univ_lipschitz_Ioo {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f)
    {u v : ℝ} (hu : |u| < 1) (hv : |v| < 1) :
    |f v - f u| ≤ max |f (-1) - f (-2)| |f 2 - f 1| * |v - u| := by
  let K := max |f (-1) - f (-2)| |f 2 - f 1|
  have hslope {x y : ℝ} (hx : |x| < 1) (hy : |y| < 1) (hxy : x < y) :
      |f y - f x| ≤ K * (y - x) := by
    rw [abs_lt] at hx hy
    have hlow : (f (-1) - f (-2)) / ((-1 : ℝ) - (-2)) ≤ (f y - f x) / (y - x) :=
      (hf.slope_mono_adjacent (Set.mem_univ _) (Set.mem_univ _) (by norm_num) (by linarith)).trans
        (hf.slope_mono_adjacent (Set.mem_univ _) (Set.mem_univ _) (by linarith) hxy)
    have hhigh : (f y - f x) / (y - x) ≤ (f 2 - f 1) / ((2 : ℝ) - 1) :=
      (hf.slope_mono_adjacent (Set.mem_univ _) (Set.mem_univ _) hxy (by linarith)).trans
        (hf.slope_mono_adjacent (Set.mem_univ _) (Set.mem_univ _) (by linarith) (by norm_num))
    rw [show (-1 : ℝ) - (-2) = 1 by norm_num, div_one] at hlow
    rw [show (2 : ℝ) - 1 = 1 by norm_num, div_one] at hhigh
    have hpos : 0 < y - x := sub_pos.mpr hxy
    have hlow' : (f (-1) - f (-2)) * (y - x) ≤ f y - f x := (le_div_iff₀ hpos).mp hlow
    have hhigh' : f y - f x ≤ (f 2 - f 1) * (y - x) := (div_le_iff₀ hpos).mp hhigh
    refine abs_le.mpr ⟨?_, ?_⟩
    · have : -K ≤ f (-1) - f (-2) := (neg_le_neg (le_max_left _ _)).trans (neg_abs_le _)
      nlinarith
    · have : f 2 - f 1 ≤ K := (le_abs_self _).trans (le_max_right _ _)
      nlinarith
  rcases lt_trichotomy u v with huv | rfl | hvu
  · rw [abs_of_pos (sub_pos.mpr huv)]; exact hslope hu hv huv
  · simp
  · rw [abs_sub_comm (f v) (f u), abs_sub_comm v u, abs_of_pos (sub_pos.mpr hvu)]
    exact hslope hv hu hvu

private lemma convexOn_single_dir {n m : ℕ} {W : Matrix (Fin n) (Fin m) ℝ → ℝ}
    (hW : IsRankOneConvex W) (Y : Matrix (Fin n) (Fin m) ℝ) (i : Fin n) (j : Fin m) :
    ConvexOn ℝ Set.univ (fun t : ℝ ↦ W (Y + t • Matrix.single i j (1 : ℝ))) := by
  have hsingle : Matrix.single i j (1 : ℝ) = Matrix.vecMulVec (Pi.single i 1) (Pi.single j 1) := by
    ext p q
    simp only [Matrix.single_apply, Matrix.vecMulVec_apply, Pi.single_apply, mul_ite, mul_one,
      mul_zero]
    split_ifs <;> simp_all
  rw [hsingle]
  exact hW.convexOn_vecMulVec Y (Pi.single i 1) (Pi.single j 1)

private lemma rankOneConvex_cube_upper_bound {n m : ℕ} {W : Matrix (Fin n) (Fin m) ℝ → ℝ}
    (hW : IsRankOneConvex W) (A₀ : Matrix (Fin n) (Fin m) ℝ) :
    ∃ M_max : ℝ, ∀ Y : Matrix (Fin n) (Fin m) ℝ,
      (∀ i j, |Y i j - A₀ i j| ≤ 3) → W Y ≤ M_max := by
  have hstep : ∀ (L : List (Fin n × Fin m)) (A : Matrix (Fin n) (Fin m) ℝ),
      ∃ M : ℝ, ∀ Y : Matrix (Fin n) (Fin m) ℝ,
        (∀ p ∉ L, Y p.1 p.2 = A p.1 p.2) →
        (∀ p ∈ L, |Y p.1 p.2 - A p.1 p.2| ≤ 3) → W Y ≤ M := by
    intro L
    induction L with
    | nil =>
      intro A
      refine ⟨W A, fun Y hY _ ↦ ?_⟩
      have hYA : Y = A := by ext i j; exact hY (i, j) List.not_mem_nil
      rw [hYA]
    | cons p rest ih =>
      intro A
      by_cases hp_in : p ∈ rest
      · obtain ⟨M, hM⟩ := ih A
        refine ⟨M, fun Y houtside hinside ↦ hM Y ?_ ?_⟩
        · intro q hq
          apply houtside q
          exact fun hmem ↦ hq ((List.mem_cons.mp hmem).elim (fun h ↦ h ▸ hp_in) id)
        · exact fun q hq ↦ hinside q (List.mem_cons_of_mem p hq)
      · let A_plus : Matrix (Fin n) (Fin m) ℝ := A + (3 : ℝ) • Matrix.single p.1 p.2 (1 : ℝ)
        let A_minus : Matrix (Fin n) (Fin m) ℝ := A + (-3 : ℝ) • Matrix.single p.1 p.2 (1 : ℝ)
        obtain ⟨M_plus, hM_plus⟩ := ih A_plus
        obtain ⟨M_minus, hM_minus⟩ := ih A_minus
        refine ⟨max M_plus M_minus, fun Y houtside hinside ↦ ?_⟩
        let d : ℝ := Y p.1 p.2 - A p.1 p.2
        have hd_bd : |d| ≤ 3 := hinside p List.mem_cons_self
        rw [abs_le] at hd_bd
        let Y₀ : Matrix (Fin n) (Fin m) ℝ := Y + (-d) • Matrix.single p.1 p.2 (1 : ℝ)
        let Y_plus : Matrix (Fin n) (Fin m) ℝ := Y₀ + (3 : ℝ) • Matrix.single p.1 p.2 (1 : ℝ)
        let Y_minus : Matrix (Fin n) (Fin m) ℝ := Y₀ + (-3 : ℝ) • Matrix.single p.1 p.2 (1 : ℝ)
        have hY_plus_bd : W Y_plus ≤ M_plus := by
          refine hM_plus Y_plus (fun q hq ↦ ?_) (fun q hq ↦ ?_)
          · by_cases hqp : q = p
            · subst hqp; simp [Y_plus, Y₀, A_plus, d]
            · have hne : ¬ (p.1 = q.1 ∧ p.2 = q.2) :=
                fun ⟨h1', h2'⟩ ↦ hqp (Prod.ext h1'.symm h2'.symm)
              have hq_not : q ∉ p :: rest := by simp [hqp, hq]
              simp [Y_plus, Y₀, A_plus, hne, houtside q hq_not]
          · have hqp : q ≠ p := fun h ↦ hp_in (h ▸ hq)
            have hne : ¬ (p.1 = q.1 ∧ p.2 = q.2) :=
              fun ⟨h1', h2'⟩ ↦ hqp (Prod.ext h1'.symm h2'.symm)
            simpa [Y_plus, Y₀, A_plus, hne] using hinside q (List.mem_cons_of_mem p hq)
        have hY_minus_bd : W Y_minus ≤ M_minus := by
          refine hM_minus Y_minus (fun q hq ↦ ?_) (fun q hq ↦ ?_)
          · by_cases hqp : q = p
            · subst hqp; simp [Y_minus, Y₀, A_minus, d]
            · have hne : ¬ (p.1 = q.1 ∧ p.2 = q.2) :=
                fun ⟨h1', h2'⟩ ↦ hqp (Prod.ext h1'.symm h2'.symm)
              have hq_not : q ∉ p :: rest := by simp [hqp, hq]
              simp [Y_minus, Y₀, A_minus, hne, houtside q hq_not]
          · have hqp : q ≠ p := fun h ↦ hp_in (h ▸ hq)
            have hne : ¬ (p.1 = q.1 ∧ p.2 = q.2) :=
              fun ⟨h1', h2'⟩ ↦ hqp (Prod.ext h1'.symm h2'.symm)
            simpa [Y_minus, Y₀, A_minus, hne] using hinside q (List.mem_cons_of_mem p hq)
        let a : ℝ := (3 + d) / 6
        let b : ℝ := (3 - d) / 6
        have ha : 0 ≤ a := by dsimp [a]; linarith
        have hb : 0 ≤ b := by dsimp [b]; linarith
        have hab : a + b = 1 := by dsimp [a, b]; ring
        have hd_comb : a * 3 + b * (-3) = d := by dsimp [a, b]; ring
        have hY_eq : Y = Y₀ + d • Matrix.single p.1 p.2 (1 : ℝ) := by
          simp [Y₀, neg_smul]
        have hconv := (convexOn_single_dir hW Y₀ p.1 p.2).2
          (Set.mem_univ (3 : ℝ)) (Set.mem_univ (-3 : ℝ)) ha hb hab
        dsimp only at hconv
        rw [smul_eq_mul, smul_eq_mul, hd_comb, ← hY_eq] at hconv
        change W Y ≤ a * W Y_plus + b * W Y_minus at hconv
        exact hconv.trans <| (add_le_add (mul_le_mul_of_nonneg_left (hY_plus_bd.trans
          (le_max_left _ _)) ha) (mul_le_mul_of_nonneg_left (hY_minus_bd.trans
          (le_max_right _ _)) hb)).trans_eq (by rw [← add_mul, hab, one_mul])
  obtain ⟨M_max, hM_max⟩ := hstep Finset.univ.toList A₀
  exact ⟨M_max, fun Y hY ↦ hM_max Y
    (fun p hp ↦ absurd (Finset.mem_toList.mpr (Finset.mem_univ p)) hp)
    fun p _ ↦ hY p.1 p.2⟩

private lemma rankOneConvex_cube_abs_bound {n m : ℕ} {W : Matrix (Fin n) (Fin m) ℝ → ℝ}
    (hW : IsRankOneConvex W) (A₀ : Matrix (Fin n) (Fin m) ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ Y : Matrix (Fin n) (Fin m) ℝ,
      (∀ i j, |Y i j - A₀ i j| ≤ 3) → |W Y| ≤ M := by
  obtain ⟨M_up, hM_up⟩ := rankOneConvex_cube_upper_bound hW A₀
  let M_max := max M_up (|W A₀|)
  have hstep : ∀ (L : List (Fin n × Fin m)),
      ∃ M_low : ℝ, ∀ Y : Matrix (Fin n) (Fin m) ℝ,
        (∀ p ∉ L, Y p.1 p.2 = A₀ p.1 p.2) →
        (∀ p ∈ L, |Y p.1 p.2 - A₀ p.1 p.2| ≤ 3) → M_low ≤ W Y := by
    intro L
    induction L with
    | nil =>
      refine ⟨W A₀, fun Y hY _ ↦ ?_⟩
      have hYA : Y = A₀ := by ext i j; exact hY (i, j) List.not_mem_nil
      rw [hYA]
    | cons p rest ih =>
      obtain ⟨M₀, hM₀⟩ := ih
      refine ⟨2 * M₀ - M_max, fun Y houtside hinside ↦ ?_⟩
      let d : ℝ := Y p.1 p.2 - A₀ p.1 p.2
      have hd_bd : |d| ≤ 3 := hinside p List.mem_cons_self
      let Y₀ : Matrix (Fin n) (Fin m) ℝ := Y + (-d) • Matrix.single p.1 p.2 (1 : ℝ)
      let Y_neg : Matrix (Fin n) (Fin m) ℝ := Y₀ + (-d) • Matrix.single p.1 p.2 (1 : ℝ)
      have hY₀_low : M₀ ≤ W Y₀ := by
        refine hM₀ Y₀ (fun q hq ↦ ?_) (fun q hq ↦ ?_)
        · by_cases hqp : q = p
          · subst hqp; simp [Y₀, d]
          · have hq_not : q ∉ p :: rest := by simp [hqp, hq]
            have hne : ¬ (p.1 = q.1 ∧ p.2 = q.2) :=
              fun ⟨h1', h2'⟩ ↦ hqp (Prod.ext h1'.symm h2'.symm)
            simp [Y₀, hne, houtside q hq_not]
        · by_cases hqp : q = p
          · subst hqp; simp [Y₀, d]
          · have hne : ¬ (p.1 = q.1 ∧ p.2 = q.2) :=
              fun ⟨h1', h2'⟩ ↦ hqp (Prod.ext h1'.symm h2'.symm)
            simpa [Y₀, hne] using hinside q (List.mem_cons_of_mem p hq)
      have hY_neg_up : W Y_neg ≤ M_max := by
        refine (hM_up Y_neg fun i j ↦ ?_).trans (le_max_left _ _)
        by_cases hij : p.1 = i ∧ p.2 = j
        · rcases hij with ⟨rfl, rfl⟩
          rw [show Y_neg p.1 p.2 - A₀ p.1 p.2 = -d by simp [Y_neg, Y₀, d], abs_neg]
          exact hd_bd
        · have h1 : Y_neg i j = Y i j := by simp [Y_neg, Y₀, hij]
          rw [h1]
          by_cases hmem : (i, j) ∈ p :: rest
          · exact hinside (i, j) hmem
          · rw [houtside (i, j) hmem, sub_self, abs_zero]
            norm_num
      have hY_eq : Y = Y₀ + d • Matrix.single p.1 p.2 (1 : ℝ) := by simp [Y₀, neg_smul]
      have hconv := (convexOn_single_dir hW Y₀ p.1 p.2).2
        (Set.mem_univ d) (Set.mem_univ (-d))
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      dsimp only at hconv
      rw [smul_eq_mul, smul_eq_mul,
        show (1 / 2 : ℝ) * d + (1 / 2 : ℝ) * -d = 0 by ring, zero_smul, add_zero, ← hY_eq] at hconv
      change W Y₀ ≤ (1 / 2 : ℝ) * W Y + (1 / 2 : ℝ) * W Y_neg at hconv
      linarith
  obtain ⟨M_low, hM_low⟩ := hstep Finset.univ.toList
  refine ⟨max M_max (-M_low), le_trans (abs_nonneg _)
    ((le_max_right _ _).trans (le_max_left _ _)), fun Y hY ↦ abs_le.mpr ⟨?_, ?_⟩⟩
  · have h1 := hM_low Y (fun p hp ↦ absurd (Finset.mem_toList.mpr (Finset.mem_univ p)) hp)
      fun p _ ↦ hY p.1 p.2
    linarith [le_max_right M_max (-M_low)]
  · exact (hM_up Y hY).trans ((le_max_left _ _).trans (le_max_left _ _))

/-- **Local Lipschitz Continuity of Rank-One Convex Integrands**: every rank-one convex
function $W : \mathrm{Matrix}\,(\mathrm{Fin}\,n)\,(\mathrm{Fin}\,m)\,\mathbb{R} \to \mathbb{R}$ is
locally Lipschitz continuous (`LocallyLipschitz W`). -/
theorem IsRankOneConvex.locallyLipschitz {n m : ℕ} {W : Matrix (Fin n) (Fin m) ℝ → ℝ}
    (hW : IsRankOneConvex W) : LocallyLipschitz W := by
  intro A₀
  obtain ⟨M, hM_nonneg, hM⟩ := rankOneConvex_cube_abs_bound hW A₀
  let U : Set (Matrix (Fin n) (Fin m) ℝ) := {A | ∀ i j, |A i j - A₀ i j| < 1}
  have hU_open : IsOpen U := by
    have heq : U = ⋂ i : Fin n, ⋂ j : Fin m,
        {A : Matrix (Fin n) (Fin m) ℝ | |A i j - A₀ i j| < 1} := by
      ext A; simp [U]
    rw [heq]
    refine isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦ ?_
    exact isOpen_lt (continuous_abs.comp ((continuous_id.matrix_elem i j).sub continuous_const))
      continuous_const
  have hU_nhds : U ∈ 𝓝 A₀ := hU_open.mem_nhds fun i j ↦ by simp
  let L₁ : ℝ := 4 * M
  have hL₁_nonneg : 0 ≤ L₁ := by positivity
  let K : ℝ≥0 := ⟨L₁ * (n * m : ℝ), by positivity⟩
  refine ⟨K, U, hU_nhds, lipschitzOnWith_iff_dist_le_mul.mpr fun B hB A hA ↦ ?_⟩
  rw [Real.dist_eq, dist_eq_norm]
  let coords : List (Fin n × Fin m) := Finset.univ.toList
  have htelescope : ∀ (L : List (Fin n × Fin m)) (X Y : Matrix (Fin n) (Fin m) ℝ),
      (∀ p ∉ L, X p.1 p.2 = Y p.1 p.2) →
      (∀ i j, |X i j - A₀ i j| < 1) →
      (∀ i j, |Y i j - A₀ i j| < 1) →
      |W X - W Y| ≤ L₁ * ∑ p ∈ L.toFinset, |X p.1 p.2 - Y p.1 p.2| := by
    intro L
    induction L with
    | nil =>
      intro X Y hXY _ _
      have heq : X = Y := by ext i j; exact hXY (i, j) List.not_mem_nil
      simp [heq]
    | cons p rest ih =>
      intro X Y hXY hX hY
      let X' : Matrix (Fin n) (Fin m) ℝ :=
        X + (Y p.1 p.2 - X p.1 p.2) • Matrix.single p.1 p.2 (1 : ℝ)
      let base : Matrix (Fin n) (Fin m) ℝ :=
        X + (A₀ p.1 p.2 - X p.1 p.2) • Matrix.single p.1 p.2 (1 : ℝ)
      have hbase_bd : ∀ (s : ℝ), |s| ≤ 2 →
          ∀ i j, |(base + s • Matrix.single p.1 p.2 (1 : ℝ)) i j - A₀ i j| ≤ 3 := by
        intro s hs i j
        by_cases hij : p.1 = i ∧ p.2 = j
        · rcases hij with ⟨rfl, rfl⟩
          rw [show (base + s • Matrix.single p.1 p.2 (1 : ℝ)) p.1 p.2 - A₀ p.1 p.2 = s by
            simp [base]]
          linarith
        · rw [show (base + s • Matrix.single p.1 p.2 (1 : ℝ)) i j = X i j by simp [base, hij]]
          linarith [hX i j]
      have hX_eq : X = base + (X p.1 p.2 - A₀ p.1 p.2) • Matrix.single p.1 p.2 (1 : ℝ) := by
        ext i j; simp [base, Matrix.single_apply]; split_ifs <;> ring
      have hX'_eq : X' = base + (Y p.1 p.2 - A₀ p.1 p.2) • Matrix.single p.1 p.2 (1 : ℝ) := by
        ext i j; simp [X', base, Matrix.single_apply]; split_ifs <;> ring
      have h1d := convexOn_univ_lipschitz_Ioo (convexOn_single_dir hW base p.1 p.2)
        (hY p.1 p.2) (hX p.1 p.2)
      change |W (base + (X p.1 p.2 - A₀ p.1 p.2) • Matrix.single p.1 p.2 (1 : ℝ)) -
          W (base + (Y p.1 p.2 - A₀ p.1 p.2) • Matrix.single p.1 p.2 (1 : ℝ))| ≤
        max |W (base + (-1 : ℝ) • Matrix.single p.1 p.2 (1 : ℝ)) -
              W (base + (-2 : ℝ) • Matrix.single p.1 p.2 (1 : ℝ))|
            |W (base + (2 : ℝ) • Matrix.single p.1 p.2 (1 : ℝ)) -
              W (base + (1 : ℝ) • Matrix.single p.1 p.2 (1 : ℝ))| *
          |(X p.1 p.2 - A₀ p.1 p.2) - (Y p.1 p.2 - A₀ p.1 p.2)| at h1d
      rw [← hX'_eq, ← hX_eq,
        show (X p.1 p.2 - A₀ p.1 p.2) - (Y p.1 p.2 - A₀ p.1 p.2) =
          X p.1 p.2 - Y p.1 p.2 by ring] at h1d
      have hK1d : max |W (base + (-1 : ℝ) • Matrix.single p.1 p.2 (1 : ℝ)) -
            W (base + (-2 : ℝ) • Matrix.single p.1 p.2 (1 : ℝ))|
          |W (base + (2 : ℝ) • Matrix.single p.1 p.2 (1 : ℝ)) -
            W (base + (1 : ℝ) • Matrix.single p.1 p.2 (1 : ℝ))| ≤ L₁ := by
        have hb1 := hM _ (hbase_bd (-1) (by norm_num))
        have hb2 := hM _ (hbase_bd (-2) (by norm_num))
        have hb3 := hM _ (hbase_bd 2 (by norm_num))
        have hb4 := hM _ (hbase_bd 1 (by norm_num))
        refine max_le ?_ ?_
        · exact (abs_sub _ _).trans (by dsimp [L₁]; linarith)
        · exact (abs_sub _ _).trans (by dsimp [L₁]; linarith)
      have hstep1 : |W X - W X'| ≤ L₁ * |X p.1 p.2 - Y p.1 p.2| :=
        h1d.trans (mul_le_mul_of_nonneg_right hK1d (abs_nonneg _))
      have hX'_Y_out : ∀ q ∉ rest, X' q.1 q.2 = Y q.1 q.2 := by
        intro q hq
        by_cases hqp : q = p
        · subst hqp; simp [X']
        · have hne : ¬ (p.1 = q.1 ∧ p.2 = q.2) :=
            fun ⟨h1', h2'⟩ ↦ hqp (Prod.ext h1'.symm h2'.symm)
          have hq_not : q ∉ p :: rest := by simp [hqp, hq]
          simpa [X', hne] using hXY q hq_not
      have hX'_bd : ∀ i j, |X' i j - A₀ i j| < 1 := by
        intro i j
        by_cases hij : p.1 = i ∧ p.2 = j
        · rcases hij with ⟨rfl, rfl⟩; simpa [X'] using hY p.1 p.2
        · simpa [X', hij] using hX i j
      have hrest := ih X' Y hX'_Y_out hX'_bd hY
      have hsum_step : |X p.1 p.2 - Y p.1 p.2| + ∑ q ∈ rest.toFinset, |X' q.1 q.2 - Y q.1 q.2| ≤
          ∑ q ∈ (p :: rest).toFinset, |X q.1 q.2 - Y q.1 q.2| := by
        rw [List.toFinset_cons]
        by_cases hp_in : p ∈ rest.toFinset
        · rw [Finset.insert_eq_of_mem hp_in]
          have hX'_p : X' p.1 p.2 - Y p.1 p.2 = 0 := by simp [X']
          rw [← Finset.add_sum_erase _ _ hp_in, hX'_p, abs_zero, zero_add,
            ← Finset.add_sum_erase _ _ hp_in]
          have hsum : ∑ q ∈ rest.toFinset.erase p, |X' q.1 q.2 - Y q.1 q.2| =
              ∑ q ∈ rest.toFinset.erase p, |X q.1 q.2 - Y q.1 q.2| := by
            refine Finset.sum_congr rfl fun q hq ↦ ?_
            have hqp : q ≠ p := Finset.ne_of_mem_erase hq
            have hne : ¬ (p.1 = q.1 ∧ p.2 = q.2) :=
              fun ⟨h1', h2'⟩ ↦ hqp (Prod.ext h1'.symm h2'.symm)
            simp [X', hne]
          rw [hsum]
        · rw [Finset.sum_insert hp_in]
          have hsum : ∑ q ∈ rest.toFinset, |X' q.1 q.2 - Y q.1 q.2| =
              ∑ q ∈ rest.toFinset, |X q.1 q.2 - Y q.1 q.2| := by
            refine Finset.sum_congr rfl fun q hq ↦ ?_
            have hqp : q ≠ p := fun h ↦ hp_in (h ▸ hq)
            have hne : ¬ (p.1 = q.1 ∧ p.2 = q.2) :=
              fun ⟨h1', h2'⟩ ↦ hqp (Prod.ext h1'.symm h2'.symm)
            simp [X', hne]
          rw [hsum]
      calc |W X - W Y| ≤ |W X - W X'| + |W X' - W Y| := abs_sub_le _ _ _
        _ ≤ L₁ * |X p.1 p.2 - Y p.1 p.2| + L₁ * ∑ q ∈ rest.toFinset, |X' q.1 q.2 - Y q.1 q.2| :=
            add_le_add hstep1 hrest
        _ = L₁ * (|X p.1 p.2 - Y p.1 p.2| +
            ∑ q ∈ rest.toFinset, |X' q.1 q.2 - Y q.1 q.2|) := by ring
        _ ≤ L₁ * ∑ q ∈ (p :: rest).toFinset, |X q.1 q.2 - Y q.1 q.2| :=
            mul_le_mul_of_nonneg_left hsum_step hL₁_nonneg
  have htel := htelescope coords B A
    (fun p hp ↦ absurd (Finset.mem_toList.mpr (Finset.mem_univ p)) hp) hB hA
  have htoFinset : coords.toFinset = Finset.univ := by ext p; simp [coords]
  rw [htoFinset] at htel
  have hentry_le : ∀ p : Fin n × Fin m, |B p.1 p.2 - A p.1 p.2| ≤ ‖B - A‖ := fun p ↦ by
    simpa only [Real.norm_eq_abs, Matrix.sub_apply] using
      Matrix.norm_apply_le_frobenius_norm (B - A) p.1 p.2
  have hsum_le : ∑ p : Fin n × Fin m, |B p.1 p.2 - A p.1 p.2| ≤ (n * m : ℝ) * ‖B - A‖ := by
    calc ∑ p : Fin n × Fin m, |B p.1 p.2 - A p.1 p.2|
        ≤ ∑ _ : Fin n × Fin m, ‖B - A‖ := Finset.sum_le_sum fun p _ ↦ hentry_le p
      _ = (Fintype.card (Fin n × Fin m) : ℝ) * ‖B - A‖ := by simp
      _ = (n * m : ℝ) * ‖B - A‖ := by simp [Fintype.card_prod, Nat.cast_mul]
  change |W B - W A| ≤ (L₁ * (n * m : ℝ)) * ‖B - A‖
  calc |W B - W A| ≤ L₁ * ∑ p : Fin n × Fin m, |B p.1 p.2 - A p.1 p.2| := htel
    _ ≤ L₁ * ((n * m : ℝ) * ‖B - A‖) := mul_le_mul_of_nonneg_left hsum_le hL₁_nonneg
    _ = (L₁ * (n * m : ℝ)) * ‖B - A‖ := by ring

/-- Every rank-one convex matrix integrand $W : \mathrm{Matrix}\,(\mathrm{Fin}\,n)\,
(\mathrm{Fin}\,m)\,\mathbb{R} \to \mathbb{R}$ is continuous. -/
theorem IsRankOneConvex.continuous {n m : ℕ} {W : Matrix (Fin n) (Fin m) ℝ → ℝ}
    (hW : IsRankOneConvex W) : Continuous W :=
  hW.locallyLipschitz.continuous

/-- Every quasiconvex matrix integrand $W : \mathrm{Matrix}\,(\mathrm{Fin}\,n)\,
(\mathrm{Fin}\,m)\,\mathbb{R} \to \mathbb{R}$ is locally Lipschitz continuous. -/
theorem IsQuasiconvex.locallyLipschitz {n m : ℕ} {W : Matrix (Fin n) (Fin m) ℝ → ℝ}
    (hW : IsQuasiconvex W) : LocallyLipschitz W :=
  hW.isRankOneConvex.locallyLipschitz

end LocallyLipschitzRegularity

end Matrix
