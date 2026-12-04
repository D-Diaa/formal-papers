/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Projectivization.Basic
public import PaperLib.AlgebraicGeometry.Arakelov.ArithmeticChowRing
public import TauCeti.NumberTheory.Height.Arakelov.Basic
public import TauCeti.NumberTheory.Height.Arakelov.Comparison
public import TauCeti.NumberTheory.Height.Arakelov.Subspace.Basic
public import TauCeti.NumberTheory.Height.Arakelov.Subspace.Submodularity

import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.NumberTheory.NumberField.ProductFormula
import TauCeti.Analysis.ExteriorPower.Plucker
import TauCeti.LinearAlgebra.ExteriorPower.Plucker
import TauCeti.NumberTheory.NumberField.FinitePlace.Basic

/-!
# Bost–Gillet–Soulé Arithmetic Bézout Inequality and Projective Cycle Heights

Fubini–Study heights of projective points, linear subspaces, joins, diagonal embeddings, and
effective cycles in $\mathbb{P}^n_K$ over number fields, proving the Bost–Gillet–Soulé
Arithmetic Bézout inequality
$h_{\mathrm{FS}}(Y \cdot Z) \le \deg(Z)\, h_{\mathrm{FS}}(Y) + \deg(Y)\, h_{\mathrm{FS}}(Z)
+ c(n)\, \deg(Y)\deg(Z)$
with $c(n) = \frac{1}{2}(\sum_{k=1}^{2n+1} \sigma_k - 2\sum_{k=1}^{n} \sigma_k) + \frac{n}{2}\log 2$
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## References
* J.-B. Bost, H. Gillet, and C. Soulé, *Heights of projective varieties and positive Green forms*,
  J. Amer. Math. Soc. **7** (1994), 903–1027 (MR1260106).
* P. Philippon, *Sur des hauteurs alternatives. III*, J. Math. Pures Appl. (9) **74** (1995),
  345–365 (MR1341770).
* M. Hindry and J. H. Silverman, *Diophantine Geometry: An Introduction*, Springer, 2000.
* E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge Univ. Press, 2006.
-/

public section

open scoped BigOperators LinearAlgebra.Projectivization Matrix
open AlgebraicGeometry.Arakelov Finset Module NumberField Set Submodule TauCeti

namespace PaperLib.AlgebraicGeometry.Arithmetic.Arakelov

/-! ### Section 1: Harmonic Numbers, Projective Space Fubini–Study Heights, and BGS Constants -/

section HarmonicAndConstants

/-- The $m$-th harmonic number $\sigma_m := \sum_{k=1}^{m} \frac{1}{k}$ (with $\sigma_0 = 0$). -/
@[expose] noncomputable def harmonicNum (m : ℕ) : ℝ :=
  ∑ k ∈ Finset.range m, ((k + 1 : ℕ) : ℝ)⁻¹

/-- $\sigma_0 = 0$. -/
@[simp] theorem harmonicNum_zero : harmonicNum 0 = 0 := by simp [harmonicNum]

/-- Recurrence $\sigma_{m+1} = \sigma_m + \frac{1}{m+1}$. -/
theorem harmonicNum_succ (m : ℕ) :
    harmonicNum (m + 1) = harmonicNum m + ((m + 1 : ℕ) : ℝ)⁻¹ := by
  simp [harmonicNum, Finset.sum_range_succ]

/-- Nonnegativity, positivity ($m \ge 1$), strict monotonicity, and small values of $\sigma_m$. -/
theorem harmonicNum_properties :
    (∀ m, 0 ≤ harmonicNum m) ∧ (∀ m, 1 ≤ m → 0 < harmonicNum m) ∧
      StrictMono harmonicNum ∧ harmonicNum 1 = 1 ∧ harmonicNum 2 = 3 / 2 ∧
      harmonicNum 3 = 11 / 6 := by
  have hnn : ∀ m, 0 ≤ harmonicNum m := fun m ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
  refine ⟨hnn, fun m hm ↦ ?_, strictMono_nat_of_lt_succ fun m ↦ by
      rw [harmonicNum_succ]; linarith [show (0 : ℝ) < ((m + 1 : ℕ) : ℝ)⁻¹ by positivity],
    by simp [harmonicNum], by simp [harmonicNum, Finset.sum_range_succ]; norm_num,
    by simp [harmonicNum, Finset.sum_range_succ]; norm_num⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [harmonicNum_succ]; linarith [hnn k, show (0 : ℝ) < ((k + 1 : ℕ) : ℝ)⁻¹ by positivity]

/-- Bost–Gillet–Soulé height $h_{\mathrm{FS}}(\mathbb{P}^n) :=
\frac{1}{2}\sum_{k=1}^n \sigma_k$. -/
@[expose] noncomputable def projSpaceFSHeight (n : ℕ) : ℝ :=
  (1 / 2 : ℝ) * ∑ k ∈ Finset.range n, harmonicNum (k + 1)

/-- $h_{\mathrm{FS}}(\mathbb{P}^0) = 0$. -/
@[simp] theorem projSpaceFSHeight_zero : projSpaceFSHeight 0 = 0 := by simp [projSpaceFSHeight]
/-- Recurrence $h_{\mathrm{FS}}(\mathbb{P}^{n+1}) = h_{\mathrm{FS}}(\mathbb{P}^n)
+ \frac{1}{2}\sigma_{n+1}$. -/
theorem projSpaceFSHeight_succ (n : ℕ) :
    projSpaceFSHeight (n + 1) = projSpaceFSHeight n + (1 / 2 : ℝ) * harmonicNum (n + 1) := by
  simp only [projSpaceFSHeight, Finset.sum_range_succ, mul_add]
/-- Stoll–BGS closed form $h_{\mathrm{FS}}(\mathbb{P}^n) = \frac{1}{2}((n+1)\sigma_n - n)$. -/
theorem projSpaceFSHeight_closed_form (n : ℕ) :
    projSpaceFSHeight n = (1 / 2 : ℝ) * (((n + 1 : ℕ) : ℝ) * harmonicNum n - (n : ℝ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [projSpaceFSHeight_succ, ih, harmonicNum_succ]
    have hne : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast; field_simp [hne]; ring

/-- Nonnegativity, positivity ($n \ge 1$), strict monotonicity, and small values of
$h_{\mathrm{FS}}(\mathbb{P}^n)$. -/
theorem projSpaceFSHeight_properties :
    (∀ n, 0 ≤ projSpaceFSHeight n) ∧ (∀ n, 1 ≤ n → 0 < projSpaceFSHeight n) ∧
      StrictMono projSpaceFSHeight ∧ projSpaceFSHeight 0 = 0 ∧ projSpaceFSHeight 1 = 1 / 2 ∧
      projSpaceFSHeight 2 = 5 / 4 ∧ projSpaceFSHeight 3 = 13 / 6 := by
  have hnn : ∀ n, 0 ≤ projSpaceFSHeight n := fun n ↦
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun k _ ↦ harmonicNum_properties.1 (k + 1))
  have h1 : projSpaceFSHeight 1 = 1 / 2 := by
    rw [projSpaceFSHeight_succ, projSpaceFSHeight_zero, harmonicNum_properties.2.2.2.1]; norm_num
  have h2 : projSpaceFSHeight 2 = 5 / 4 := by
    rw [projSpaceFSHeight_succ, h1, harmonicNum_properties.2.2.2.2.1]; norm_num
  refine ⟨hnn, fun n hn ↦ ?_, strictMono_nat_of_lt_succ fun n ↦ by
      rw [projSpaceFSHeight_succ]; linarith [harmonicNum_properties.2.1 (n + 1) (Nat.succ_pos n)],
    projSpaceFSHeight_zero, h1, h2,
    by rw [projSpaceFSHeight_succ, h2, harmonicNum_properties.2.2.2.2.2]; norm_num⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [projSpaceFSHeight_succ]; linarith [hnn k, harmonicNum_properties.2.1 (k + 1) (Nat.succ_pos k)]

/-- BGS join height defect $\delta(p, q) := h_{\mathrm{FS}}(\mathbb{P}^{p+q+1})
- h_{\mathrm{FS}}(\mathbb{P}^p) - h_{\mathrm{FS}}(\mathbb{P}^q)$. -/
@[expose] noncomputable def joinHeightConst (p q : ℕ) : ℝ :=
  projSpaceFSHeight (p + q + 1) - projSpaceFSHeight p - projSpaceFSHeight q

/-- Symmetry $\delta(p, q) = \delta(q, p)$. -/
theorem joinHeightConst_comm (p q : ℕ) : joinHeightConst p q = joinHeightConst q p := by
  simp only [joinHeightConst, add_comm p q]; ring

/-- Monotonicity of `joinHeightConst` in both dimension arguments. -/
theorem joinHeightConst_mono {p₁ p₂ q₁ q₂ : ℕ} (hp : p₁ ≤ p₂) (hq : q₁ ≤ q₂) :
    joinHeightConst p₁ q₁ ≤ joinHeightConst p₂ q₂ := by
  have hleft : ∀ a d c : ℕ, joinHeightConst a c ≤ joinHeightConst (a + d) c := fun a d c ↦ by
    induction d with
    | zero => simp
    | succ d ih =>
      refine ih.trans ?_; simp only [joinHeightConst]
      rw [show a + (d + 1) + c + 1 = (a + d + c + 1) + 1 by omega,
        show a + (d + 1) = (a + d) + 1 by omega, projSpaceFSHeight_succ (a + d + c + 1),
        projSpaceFSHeight_succ (a + d)]
      linarith [harmonicNum_properties.2.2.1.monotone (show a + d + 1 ≤ a + d + c + 2 by omega)]
  obtain ⟨d₁, rfl⟩ := Nat.exists_eq_add_of_le hp; obtain ⟨d₂, rfl⟩ := Nat.exists_eq_add_of_le hq
  refine (hleft p₁ d₁ q₁).trans ?_
  rw [joinHeightConst_comm (p₁ + d₁) q₁, joinHeightConst_comm (p₁ + d₁) (q₁ + d₂)]
  exact hleft q₁ d₂ (p₁ + d₁)

/-- Small values $\delta(0, 0) = 1/2$, $\delta(1, 1) = 7/6$, and $\frac{1}{2} \le \delta(p, q)$. -/
theorem joinHeightConst_bounds (p q : ℕ) :
    joinHeightConst 0 0 = 1 / 2 ∧ joinHeightConst 1 1 = 7 / 6 ∧
      (1 / 2 : ℝ) ≤ joinHeightConst p q ∧ 0 < joinHeightConst p q := by
  have h00 : joinHeightConst 0 0 = 1 / 2 := by
    rw [joinHeightConst, projSpaceFSHeight_zero, projSpaceFSHeight_properties.2.2.2.2.1]; norm_num
  have hge : (1 / 2 : ℝ) ≤ joinHeightConst p q :=
    h00 ▸ joinHeightConst_mono (Nat.zero_le p) (Nat.zero_le q)
  exact ⟨h00, by rw [joinHeightConst, show 1 + 1 + 1 = 3 by rfl,
    projSpaceFSHeight_properties.2.2.2.2.2.2, projSpaceFSHeight_properties.2.2.2.2.1]; norm_num,
    hge, lt_of_lt_of_le (by norm_num) hge⟩

/-- BGS dimension-pair Bézout constant
$c_{\mathrm{pair}}(p, q, n) := \delta(p, q) + \frac{\max(0, 2n - p - q)}{2}\log 2$. -/
@[expose] noncomputable def bezoutPairConst (p q n : ℕ) : ℝ :=
  joinHeightConst p q + (((2 * n - (p + q) : ℕ) : ℝ) / 2) * Real.log 2

/-- Ambient dimensional constant in BGS Theorem 5.4.4:
$c(n) := \delta(n, n) + \frac{n}{2}\log 2$. -/
@[expose] noncomputable def bezoutDimConst (n : ℕ) : ℝ :=
  joinHeightConst n n + ((n : ℝ) / 2) * Real.log 2

/-- Universal lower bound $\frac{1}{2} \le c(n)$ and strict positivity $0 < c(n)$. -/
theorem bezoutDimConst_pos (n : ℕ) :
    (1 / 2 : ℝ) ≤ bezoutDimConst n ∧ 0 < bezoutDimConst n := by
  have hge : (1 / 2 : ℝ) ≤ bezoutDimConst n := by
    have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    rw [bezoutDimConst]; linarith [(joinHeightConst_bounds n n).2.2.1,
      show 0 ≤ ((n : ℝ) / 2) * Real.log 2 by positivity]
  exact ⟨hge, lt_of_lt_of_le (by norm_num) hge⟩

/-- Strict monotonicity of the ambient dimensional constant $c(n)$. -/
theorem bezoutDimConst_strictMono : StrictMono bezoutDimConst :=
  strictMono_nat_of_lt_succ fun n ↦ by
    rw [bezoutDimConst, bezoutDimConst]
    have h1 := joinHeightConst_mono (Nat.le_succ n) (Nat.le_succ n)
    have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num); push_cast; linarith

/-- For proper intersections ($p, q \le n$, $n \le p + q$), $c_{\mathrm{pair}}(p, q, n) \le c(n)$.
-/
theorem bezoutPairConst_le_bezoutDimConst {p q n : ℕ}
    (hp : p ≤ n) (hq : q ≤ n) (hpq : n ≤ p + q) :
    bezoutPairConst p q n ≤ bezoutDimConst n := by
  rw [bezoutPairConst, bezoutDimConst]
  have h1 := joinHeightConst_mono hp hq
  have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hcast : ((2 * n - (p + q) : ℕ) : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (by omega : 2 * n - (p + q) ≤ n)
  nlinarith

/-- Closed-form harmonic expression and explicit values at $n = 0, 1, 2$ for `bezoutDimConst`. -/
theorem bezoutDimConst_closed_form_and_values (n : ℕ) :
    bezoutDimConst n =
        (1 / 2 : ℝ) * (((2 * n + 2 : ℕ) : ℝ) * harmonicNum (2 * n + 1) -
          2 * ((n + 1 : ℕ) : ℝ) * harmonicNum n - 1) + ((n : ℝ) / 2) * Real.log 2 ∧
      bezoutDimConst 0 = 1 / 2 ∧
      bezoutDimConst 1 = 7 / 6 + (1 / 2 : ℝ) * Real.log 2 ∧
      bezoutDimConst 2 = 37 / 20 + Real.log 2 := by
  refine ⟨?_, by rw [bezoutDimConst, (joinHeightConst_bounds 0 0).1]; norm_num,
    by rw [bezoutDimConst, (joinHeightConst_bounds 1 1).2.1]; norm_num, ?_⟩
  · rw [bezoutDimConst, joinHeightConst, show n + n + 1 = 2 * n + 1 by omega,
      projSpaceFSHeight_closed_form (2 * n + 1), projSpaceFSHeight_closed_form n]; push_cast; ring
  · rw [bezoutDimConst, joinHeightConst, show 2 + 2 + 1 = 5 by rfl]
    have h4 : harmonicNum 4 = 25 / 12 := by
      rw [harmonicNum_succ, harmonicNum_properties.2.2.2.2.2]; norm_num
    have h5 : harmonicNum 5 = 137 / 60 := by rw [harmonicNum_succ, h4]; norm_num
    rw [projSpaceFSHeight_succ 4, projSpaceFSHeight_succ 3,
      projSpaceFSHeight_properties.2.2.2.2.2.2, projSpaceFSHeight_properties.2.2.2.2.2.1,
      h4, h5]; ring

end HarmonicAndConstants

/-! ### Section 2: Projective Points, Linear Subspaces, Joins, and Diagonal Embeddings -/

section BlockHelpers

/-- Concatenation of two `Fin m`-indexed tuples into a `Fin (m + m)`-indexed tuple. -/
@[expose] def blockAppend {α : Type*} {m : ℕ} (u w : Fin m → α) : Fin (m + m) → α :=
  fun i ↦ if h : (i : ℕ) < m then u ⟨i, h⟩ else w ⟨(i : ℕ) - m, by have := i.isLt; omega⟩

@[simp] private lemma blockAppend_castAdd {α : Type*} {m : ℕ} (u w : Fin m → α) (j : Fin m) :
    blockAppend u w (Fin.castAdd m j) = u j := by simp [blockAppend, j.isLt]

@[simp] private lemma blockAppend_addNat {α : Type*} {m : ℕ} (u w : Fin m → α) (j : Fin m) :
    blockAppend u w (j.addNat m) = w j := by simp [blockAppend, show ¬ (j : ℕ) + m < m by omega]

/-- Linear map $u \mapsto (u, 0)$ embedding $K^m$ into the first block of $K^{m+m}$. -/
@[expose] def leftBlockMap (K : Type*) [Semiring K] (m : ℕ) : (Fin m → K) →ₗ[K] (Fin (m + m) → K) :=
  ⟨⟨fun u ↦ blockAppend u 0, fun _ _ ↦ by ext i; dsimp [blockAppend]; split_ifs <;> simp⟩,
    fun _ _ ↦ by ext i; dsimp [blockAppend]; split_ifs <;> simp⟩

/-- Linear map $w \mapsto (0, w)$ embedding $K^m$ into the second block of $K^{m+m}$. -/
@[expose] def rightBlockMap (K : Type*) [Semiring K] (m : ℕ) :
    (Fin m → K) →ₗ[K] (Fin (m + m) → K) :=
  ⟨⟨fun w ↦ blockAppend 0 w, fun _ _ ↦ by ext i; dsimp [blockAppend]; split_ifs <;> simp⟩,
    fun _ _ ↦ by ext i; dsimp [blockAppend]; split_ifs <;> simp⟩

/-- Linear diagonal map $u \mapsto (u, u)$ embedding $K^m$ into $K^{m+m}$. -/
@[expose] def diagBlockMap (K : Type*) [Semiring K] (m : ℕ) : (Fin m → K) →ₗ[K] (Fin (m + m) → K) :=
  ⟨⟨fun u ↦ blockAppend u u, fun _ _ ↦ by ext i; dsimp [blockAppend]; split_ifs <;> simp⟩,
    fun _ _ ↦ by ext i; dsimp [blockAppend]; split_ifs <;> simp⟩

/-- The **projective join** $U \oplus W \le K^{m+m}$ of linear subspaces $U, W \le K^m$. -/
@[expose] def subspaceJoin {K : Type*} [Semiring K] {m : ℕ}
    (U W : Submodule K (Fin m → K)) : Submodule K (Fin (m + m) → K) :=
  U.map (leftBlockMap K m) ⊔ W.map (rightBlockMap K m)

/-- The **diagonal image** $\iota(U) = \{(u, u) : u \in U\} \le K^{m+m}$ of $U \le K^m$. -/
@[expose] def subspaceDiag {K : Type*} [Semiring K] {m : ℕ}
    (U : Submodule K (Fin m → K)) : Submodule K (Fin (m + m) → K) :=
  U.map (diagBlockMap K m)

/-- Vector-space dimension of the projective join: $\dim_K(U \oplus W) = \dim_K U + \dim_K W$. -/
theorem finrank_subspaceJoin {K : Type*} [Field K] {m : ℕ} (U W : Submodule K (Fin m → K)) :
    Module.finrank K (subspaceJoin U W) = Module.finrank K U + Module.finrank K W := by
  have hdisj : Disjoint (U.map (leftBlockMap K m)) (W.map (rightBlockMap K m)) := by
    rw [Submodule.disjoint_def]; rintro z ⟨u, _, rfl⟩ ⟨w, _, hw⟩
    ext i; dsimp only [leftBlockMap, LinearMap.coe_mk, AddHom.coe_mk, blockAppend, Pi.zero_apply]
    split_ifs with h
    · have hi := congrFun hw (Fin.castAdd m ⟨i, h⟩)
      simp only [leftBlockMap, rightBlockMap, LinearMap.coe_mk, AddHom.coe_mk,
        blockAppend_castAdd, Pi.zero_apply] at hi; exact hi.symm
    · rfl
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq
    (U.map (leftBlockMap K m)) (W.map (rightBlockMap K m))
  rw [hdisj.eq_bot, finrank_bot, add_zero] at h1
  rw [subspaceJoin, h1, (Submodule.equivMapOfInjective (leftBlockMap K m) (fun _ _ h ↦ by
      ext i; simpa [leftBlockMap] using congrFun h (Fin.castAdd m i)) U).finrank_eq,
    (Submodule.equivMapOfInjective (rightBlockMap K m) (fun _ _ h ↦ by
      ext i; simpa [rightBlockMap] using congrFun h (Fin.natAdd m i)) W).finrank_eq]

/-- Vector-space dimension of the diagonal image: $\dim_K(\iota(U)) = \dim_K U$. -/
theorem finrank_subspaceDiag {K : Type*} [Field K] {m : ℕ}
    (U : Submodule K (Fin m → K)) :
    Module.finrank K (subspaceDiag U) = Module.finrank K U :=
  (Submodule.equivMapOfInjective (diagBlockMap K m) (fun _ _ h ↦ by
    ext i; simpa [diagBlockMap] using congrFun h (Fin.castAdd m i)) U).finrank_eq.symm

end BlockHelpers

section PointsAndSubspaces

variable {K : Type*} [Field K] [NumberField K]

/-- The **Fubini–Study height** of a projective point $P \in \mathbb{P}^{m-1}(K)$. -/
@[expose] noncomputable def pointFSHeight {m : ℕ} (P : ℙ K (Fin m → K)) : ℝ :=
  Real.log (TauCeti.height2 P.rep)

/-- `pointFSHeight` evaluates on any nonzero homogeneous coordinate tuple. -/
theorem pointFSHeight_mk {m : ℕ} {x : Fin m → K} (hx : x ≠ 0) :
    pointFSHeight (Projectivization.mk K x hx) = Real.log (TauCeti.height2 x) := by
  unfold pointFSHeight
  obtain ⟨u, hu⟩ := Projectivization.exists_smul_eq_mk_rep K x hx
  rw [← hu, Units.smul_def, TauCeti.height2_smul x u.ne_zero]

/-- Nonnegativity of `pointFSHeight`. -/
theorem pointFSHeight_nonneg {m : ℕ} (P : ℙ K (Fin m → K)) : 0 ≤ pointFSHeight P :=
  Real.log_nonneg (TauCeti.one_le_height2_of_ne_zero P.rep_ne_zero)

/-- Comparison between `pointFSHeight` and absolute logarithmic Weil height on $\mathbb{P}^n(K)$:
$h_{\mathrm{Weil}}(P) \le h_{\mathrm{FS}}(P) \le h_{\mathrm{Weil}}(P) + \frac{1}{2}\log(n + 1)$.
-/
theorem pointFSHeight_weil_comparison {n : ℕ} (P : ℙ K (Fin (n + 1) → K)) :
    Real.log (TauCeti.absoluteProjectiveTupleHeight P.rep) ≤ pointFSHeight P ∧
      pointFSHeight P ≤
        Real.log (TauCeti.absoluteProjectiveTupleHeight P.rep) +
          (1 / 2 : ℝ) * Real.log (n + 1 : ℝ) := by
  have hpos := TauCeti.absoluteProjectiveTupleHeight_pos P.rep
  have hle := TauCeti.height2_le_sqrt_natCard_mul_absoluteProjectiveTupleHeight P.rep
  rw [show (Nat.card (Fin (n + 1)) : ℝ) = (n + 1 : ℝ) by simp] at hle
  refine ⟨Real.log_le_log hpos (TauCeti.absoluteProjectiveTupleHeight_le_height2 P.rep_ne_zero),
    (Real.log_le_log (TauCeti.height2_pos P.rep_ne_zero) hle).trans_eq ?_⟩
  rw [Real.log_mul (Real.sqrt_pos.mpr (by positivity)).ne' hpos.ne',
    Real.log_sqrt (by positivity)]; ring

/-- Exact archimedean formula for `pointFSHeight` on a primitive integer tuple over $\mathbb{Q}$. -/
theorem pointFSHeight_primitiveIntRep {m : ℕ} {z : Fin m → ℤ}
    (hgcd : Finset.univ.gcd z = 1) (hz : (fun i ↦ (z i : ℚ)) ≠ 0) :
    pointFSHeight (Projectivization.mk ℚ (fun i ↦ (z i : ℚ)) hz) =
      (1 / 2 : ℝ) * Real.log (∑ i : Fin m, ((z i : ℝ) ^ 2)) := by
  have hfn : (fun i ↦ (z i : ℚ)) = ((↑) : ℤ → ℚ) ∘ z := rfl
  rw [pointFSHeight_mk hz, hfn, TauCeti.height2_intCast_eq_sqrt_of_gcd_eq_one hgcd,
    Real.log_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]; ring

/-- Diagonal doubling map $x \mapsto (x, x)$ from $K^m$ to $K^{m+m}$. -/
@[expose] def diagTuple {m : ℕ} (x : Fin m → K) : Fin (m + m) → K := blockAppend x x

omit [NumberField K] in
/-- Nonvanishing of `diagTuple x` for `x ≠ 0`. -/
theorem diagTuple_ne_zero {m : ℕ} {x : Fin m → K} (hx : x ≠ 0) : diagTuple x ≠ 0 :=
  fun h ↦ hx (funext fun i ↦ by simpa [diagTuple] using congrFun h (Fin.castAdd m i))

/-- Diagonal embedding $\iota : \mathbb{P}^{m-1}(K) \to \mathbb{P}^{2m-1}(K)$, $[x] \mapsto [x:x]$.
-/
@[expose] noncomputable def diagPoint {m : ℕ} (P : ℙ K (Fin m → K)) : ℙ K (Fin (m + m) → K) :=
  Projectivization.mk K (diagTuple P.rep) (diagTuple_ne_zero P.rep_ne_zero)

/-- Fubini–Study height of $\mathbb{P}(U) \subset \mathbb{P}^{m-1}_K$ (BGS 1994, Prop. 3.3.2):
$h_{\mathrm{FS}}(\mathbb{P}(U)) := \log H_2(U) + h_{\mathrm{FS}}(\mathbb{P}^{\dim_K U - 1})$. -/
@[expose] noncomputable def subspaceFSHeight {m : ℕ} (U : Submodule K (Fin m → K)) : ℝ :=
  U.subspaceLogHeight + projSpaceFSHeight (Module.finrank K U - 1)

/-- Nonnegativity of `subspaceFSHeight`. -/
theorem subspaceFSHeight_nonneg {m : ℕ} (U : Submodule K (Fin m → K)) :
    0 ≤ subspaceFSHeight U :=
  add_nonneg U.subspaceLogHeight_nonneg (projSpaceFSHeight_properties.1 _)

/-- For the ambient space $\mathbb{P}^n_K$, `subspaceFSHeight ⊤ = projSpaceFSHeight n`. -/
theorem subspaceFSHeight_top (n : ℕ) :
    subspaceFSHeight (⊤ : Submodule K (Fin (n + 1) → K)) = projSpaceFSHeight n := by
  rw [subspaceFSHeight, Submodule.subspaceLogHeight_top, zero_add,
    finrank_top, Module.finrank_fin_fun, Nat.add_sub_cancel]

/-- For a line $K \cdot x$ ($x \ne 0$), `subspaceFSHeight (K ∙ x) = pointFSHeight [x]`. -/
theorem subspaceFSHeight_span_singleton {m : ℕ} {x : Fin m → K} (hx : x ≠ 0) :
    subspaceFSHeight (K ∙ x) = pointFSHeight (Projectivization.mk K x hx) := by
  rw [subspaceFSHeight, Submodule.subspaceLogHeight_span_singleton,
    finrank_span_singleton hx, Nat.sub_self, projSpaceFSHeight_zero, add_zero, pointFSHeight_mk hx]

/-- Duality formula for the Fubini–Study height of $U^\perp \subset \mathbb{P}^n_K$. -/
theorem subspaceFSHeight_euclideanDual {n : ℕ} (U : Submodule K (Fin (n + 1) → K)) :
    subspaceFSHeight U.euclideanDual =
      U.subspaceLogHeight + projSpaceFSHeight (n - Module.finrank K U) := by
  rw [subspaceFSHeight, Submodule.subspaceLogHeight_euclideanDual]
  have hsum : Module.finrank K U + Module.finrank K U.euclideanDual = n + 1 := by
    simpa [Fintype.card_fin] using U.finrank_add_finrank_euclideanDual
  rw [show Module.finrank K U.euclideanDual - 1 = n - Module.finrank K U by omega]

/-- Every positive-dimensional linear subspace ($\dim_K U \ge 2$) has strictly positive height. -/
theorem subspaceFSHeight_pos_of_two_le_finrank {m : ℕ} {U : Submodule K (Fin m → K)}
    (hU : 2 ≤ Module.finrank K U) : 0 < subspaceFSHeight U := by
  rw [subspaceFSHeight]
  linarith [U.subspaceLogHeight_nonneg,
    projSpaceFSHeight_properties.2.1 (Module.finrank K U - 1) (by omega)]

omit [NumberField K] in
private lemma linearIndependent_joinFamily {m p q : ℕ}
    {x : Fin p → Fin m → K} {y : Fin q → Fin m → K}
    (hx : LinearIndependent K x) (hy : LinearIndependent K y) :
    LinearIndependent K
      (Fin.append (fun i ↦ leftBlockMap K m (x i)) (fun j ↦ rightBlockMap K m (y j))) := by
  rw [Fintype.linearIndependent_iff]; intro c hc; rw [Fin.sum_univ_add] at hc
  have hL : ∑ i : Fin p, c (Fin.castAdd q i) • x i = 0 := funext fun k ↦ by
    simpa [Finset.sum_apply, leftBlockMap, rightBlockMap] using congrFun hc (Fin.castAdd m k)
  have hR : ∑ j : Fin q, c (Fin.natAdd p j) • y j = 0 := funext fun k ↦ by
    simpa [Finset.sum_apply, leftBlockMap, rightBlockMap] using congrFun hc (Fin.natAdd m k)
  intro i; exact i.addCases (Fintype.linearIndependent_iff.mp hx _ hL)
    (Fintype.linearIndependent_iff.mp hy _ hR)

omit [NumberField K] in
private lemma span_joinFamily_eq {m p q : ℕ}
    (U W : Submodule K (Fin m → K)) (bx : Basis (Fin p) K U) (by_ : Basis (Fin q) K W) :
    Submodule.span K (Set.range (Fin.append (fun i ↦ leftBlockMap K m (bx i))
        (fun j ↦ rightBlockMap K m (by_ j)))) = subspaceJoin U W := by
  have hrange : Set.range (Fin.append (fun i ↦ leftBlockMap K m (bx i))
        (fun j ↦ rightBlockMap K m (by_ j))) =
      (leftBlockMap K m '' Set.range (fun i ↦ (bx i : Fin m → K))) ∪
      (rightBlockMap K m '' Set.range (fun j ↦ (by_ j : Fin m → K))) := by
    ext z; simp only [Set.mem_range, Set.mem_union, Set.mem_image]
    exact ⟨fun ⟨k, hk⟩ ↦ hk ▸ k.addCases (fun i ↦ Or.inl ⟨_, ⟨i, rfl⟩, by simp⟩)
        (fun j ↦ Or.inr ⟨_, ⟨j, rfl⟩, by simp⟩),
      fun h ↦ h.elim (fun ⟨_, ⟨i, hi⟩, hz⟩ ↦ ⟨Fin.castAdd q i, by simp [hi, hz]⟩)
        (fun ⟨_, ⟨j, hj⟩, hz⟩ ↦ ⟨Fin.natAdd p j, by simp [hj, hz]⟩)⟩
  have hspan : ∀ {r : ℕ} (S : Submodule K (Fin m → K)) (b : Basis (Fin r) K S),
      Submodule.span K (Set.range (fun i ↦ (b i : Fin m → K))) = S := fun S b ↦ by
    have h2 : (Submodule.span K (Set.range b)).map S.subtype = S := by
      rw [b.span_eq, Submodule.map_top, Submodule.range_subtype]
    rwa [Submodule.map_span, ← Set.range_comp] at h2
  rw [hrange, Submodule.span_union, ← Submodule.map_span, ← Submodule.map_span,
    hspan U bx, hspan W by_, subspaceJoin]

private lemma sum_norm_plucker_sq_join {m p q : ℕ}
    (x : Fin p → Fin m → ℂ) (y : Fin q → Fin m → ℂ) :
    let z := Fin.append (fun i ↦ blockAppend (x i) 0) (fun j ↦ blockAppend 0 (y j))
    (∑ s, ‖plucker z s‖ ^ 2) = (∑ s₁, ‖plucker x s₁‖ ^ 2) * (∑ s₂, ‖plucker y s₂‖ ^ 2) := by
  intro z
  have hre : ∀ {r k : ℕ} (u : Fin r → Fin k → ℂ),
      (Matrix.gram ℂ (fun i ↦ WithLp.toLp 2 (u i))).det = ((∑ s, ‖plucker u s‖ ^ 2 : ℝ) : ℂ) :=
    fun u ↦ by
      rw [show Matrix.gram ℂ (fun i ↦ WithLp.toLp 2 (u i)) =
          (Matrix.of u * (Matrix.of u).conjTranspose).transpose from Matrix.ext fun i j ↦ by
            simp [Matrix.gram_apply, Matrix.mul_apply, EuclideanSpace.inner_toLp_toLp, dotProduct],
        Matrix.det_transpose, det_mul_conjTranspose_eq_sum_plucker_mul_star]
      push_cast; exact Finset.sum_congr rfl fun s _ ↦ by
        rw [RCLike.star_def, RCLike.mul_conj]; norm_cast
  have hdet : (Matrix.gram ℂ (fun i ↦ WithLp.toLp 2 (z i))).det =
      (Matrix.gram ℂ (fun i ↦ WithLp.toLp 2 (x i))).det *
        (Matrix.gram ℂ (fun j ↦ WithLp.toLp 2 (y j))).det := by
    rw [← Matrix.det_submatrix_equiv_self finSumFinEquiv]
    have hblk : (Matrix.gram ℂ (fun i ↦ WithLp.toLp 2 (z i))).submatrix
        finSumFinEquiv finSumFinEquiv =
        Matrix.fromBlocks (Matrix.gram ℂ (fun i ↦ WithLp.toLp 2 (x i))) 0 0
          (Matrix.gram ℂ (fun j ↦ WithLp.toLp 2 (y j))) := Matrix.ext fun a b ↦ by
      rcases a with i | i <;> rcases b with j | j <;>
        simp [Matrix.submatrix_apply, Matrix.gram_apply, EuclideanSpace.inner_toLp_toLp,
          dotProduct, Fin.sum_univ_add, z]
    rw [hblk, Matrix.det_fromBlocks_zero₂₁]
  rw [sum_norm_plucker_sq_eq_re_det_gram, sum_norm_plucker_sq_eq_re_det_gram,
    sum_norm_plucker_sq_eq_re_det_gram, hdet, hre x, hre y, ← Complex.ofReal_mul]
  simp only [RCLike.re_to_complex, Complex.ofReal_re]

private lemma plucker_join_of_split {R : Type*} [CommRing R] {m p q : ℕ}
    (x : Fin p → Fin m → R) (y : Fin q → Fin m → R)
    (e₁ : Fin p ↪o Fin m) (e₂ : Fin q ↪o Fin m) (t : Fin (p + q) ↪o Fin (m + m))
    (ht1 : ∀ j : Fin p, t (Fin.castAdd q j) = Fin.castAdd m (e₁ j))
    (ht2 : ∀ j : Fin q, t (Fin.natAdd p j) = Fin.natAdd m (e₂ j)) :
    let z := Fin.append (fun i ↦ blockAppend (x i) 0) (fun j ↦ blockAppend 0 (y j))
    plucker z (powersetCard.ofFinEmbEquiv t) =
      plucker x (powersetCard.ofFinEmbEquiv e₁) *
        plucker y (powersetCard.ofFinEmbEquiv e₂) := by
  intro z
  rw [plucker_apply, Equiv.symm_apply_apply, ← Matrix.det_submatrix_equiv_self finSumFinEquiv]
  have hblk : (Matrix.of fun i j ↦ z i (t j)).submatrix finSumFinEquiv finSumFinEquiv =
      Matrix.fromBlocks (Matrix.of fun i j ↦ x i (e₁ j)) 0 0
        (Matrix.of fun i j ↦ y i (e₂ j)) := Matrix.ext fun a b ↦ by
    rcases a with i | i <;> rcases b with j | j <;> simp [Matrix.submatrix_apply, z, ht1, ht2]
  rw [hblk, Matrix.det_fromBlocks_zero₂₁, plucker_apply, plucker_apply]
  simp only [Equiv.symm_apply_apply]

private lemma plucker_join_eval {R : Type*} [CommRing R] {m p q : ℕ}
    (x : Fin p → Fin m → R) (y : Fin q → Fin m → R)
    (s : powersetCard (Fin (m + m)) (p + q)) :
    let z := Fin.append (fun i ↦ blockAppend (x i) 0) (fun j ↦ blockAppend 0 (y j))
    plucker z s = 0 ∨ ∃ (s₁ : powersetCard (Fin m) p) (s₂ : powersetCard (Fin m) q),
      plucker z s = plucker x s₁ * plucker y s₂ := by
  intro z; let t := powersetCard.ofFinEmbEquiv.symm s
  let A : Matrix (Fin (p + q)) (Fin (p + q)) R := Matrix.of fun i j ↦ z i (t j)
  by_cases hsplit : (∀ j : Fin p, (t (Fin.castAdd q j) : ℕ) < m) ∧
      (∀ j : Fin q, m ≤ (t (Fin.natAdd p j) : ℕ))
  · right
    let e₁ : Fin p ↪o Fin m := OrderEmbedding.ofStrictMono
      (fun j ↦ ⟨(t (Fin.castAdd q j) : ℕ), hsplit.1 j⟩)
      (fun _ _ hab ↦ t.strictMono (Fin.lt_def.mpr hab))
    let e₂ : Fin q ↪o Fin m := OrderEmbedding.ofStrictMono
      (fun j ↦ ⟨(t (Fin.natAdd p j) : ℕ) - m, by have := (t (Fin.natAdd p j)).isLt; omega⟩)
      (fun a _ hab ↦ Nat.sub_lt_sub_right (hsplit.2 a)
        (t.strictMono (Fin.lt_def.mpr (Nat.add_lt_add_left (Fin.lt_def.mp hab) p))))
    refine ⟨powersetCard.ofFinEmbEquiv e₁, powersetCard.ofFinEmbEquiv e₂, ?_⟩
    simpa [t] using plucker_join_of_split x y e₁ e₂ t (fun _ ↦ Fin.ext rfl) fun j ↦
      Fin.ext (by change (t (Fin.natAdd p j) : ℕ) = m + ((t (Fin.natAdd p j) : ℕ) - m)
                  have := hsplit.2 j; omega)
  · left; rw [plucker_apply, show (Matrix.of fun i j ↦ z i (t j)) = A from rfl, Matrix.det_apply]
    refine Finset.sum_eq_zero fun σ _ ↦ ?_
    suffices hex : ∃ i : Fin (p + q), A (σ i) i = 0 by
      obtain ⟨i, hi⟩ := hex
      rw [Finset.prod_eq_zero (f := fun j ↦ A (σ j) j) (Finset.mem_univ i) hi, smul_zero]
    by_contra hall; push Not at hall
    have hL : ∀ i : Fin p, (t (σ.symm (Fin.castAdd q i)) : ℕ) < m := fun i ↦ by
      by_contra hge; exact hall (σ.symm (Fin.castAdd q i)) (by
        change z (σ (σ.symm (Fin.castAdd q i))) _ = 0
        rw [Equiv.apply_symm_apply]; simp [z, blockAppend, hge])
    have hR : ∀ i : Fin q, m ≤ (t (σ.symm (Fin.natAdd p i)) : ℕ) := fun i ↦ by
      by_contra hlt; push Not at hlt; exact hall (σ.symm (Fin.natAdd p i)) (by
        change z (σ (σ.symm (Fin.natAdd p i))) _ = 0
        rw [Equiv.apply_symm_apply]; simp [z, blockAppend, hlt])
    refine hsplit ⟨fun j₀ ↦ by
      by_contra hge; push Not at hge
      have hcard := Fintype.card_le_of_injective
        (fun i : Fin p ↦ (⟨(σ.symm (Fin.castAdd q i) : ℕ),
          Fin.lt_def.mp (t.lt_iff_lt.mp (Fin.lt_def.mpr ((hL i).trans_le hge)))⟩ : Fin (j₀ : ℕ)))
        (fun _ _ h ↦ Fin.castAdd_injective _ _
          (σ.symm.injective (Fin.ext (by simpa using congrArg Fin.val h))))
      simp only [Fintype.card_fin] at hcard; have := j₀.isLt; omega, fun j₀ ↦ by
      by_contra hlt; push Not at hlt
      have hgt : ∀ i : Fin q, p + (j₀ : ℕ) < (σ.symm (Fin.natAdd p i) : ℕ) := fun i ↦ by
        simpa [Fin.val_natAdd] using
          Fin.lt_def.mp (t.lt_iff_lt.mp (Fin.lt_def.mpr (hlt.trans_le (hR i))))
      have hcard := Fintype.card_le_of_injective
        (fun i : Fin q ↦ (⟨(σ.symm (Fin.natAdd p i) : ℕ) - (p + j₀ + 1), by
          have := (σ.symm (Fin.natAdd p i)).isLt; have := hgt i; omega⟩ : Fin (q - j₀ - 1)))
        (fun a b h ↦ by
          have ha := hgt a; have hb := hgt b
          exact Fin.natAdd_injective _ _ (σ.symm.injective
            (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))))
      simp only [Fintype.card_fin] at hcard; omega⟩

private lemma plucker_join_realize {R : Type*} [CommRing R] {m p q : ℕ}
    (x : Fin p → Fin m → R) (y : Fin q → Fin m → R)
    (s₁ : powersetCard (Fin m) p) (s₂ : powersetCard (Fin m) q) :
    let z := Fin.append (fun i ↦ blockAppend (x i) 0) (fun j ↦ blockAppend 0 (y j))
    ∃ s : powersetCard (Fin (m + m)) (p + q), plucker z s = plucker x s₁ * plucker y s₂ := by
  intro z
  let e₁ := powersetCard.ofFinEmbEquiv.symm s₁; let e₂ := powersetCard.ofFinEmbEquiv.symm s₂
  let f := Fin.append (fun i ↦ Fin.castAdd m (e₁ i)) (fun j ↦ Fin.natAdd m (e₂ j))
  let e : Fin (p + q) ↪o Fin (m + m) := OrderEmbedding.ofStrictMono f (fun a b hab ↦ by
    cases a using Fin.addCases with
    | left i => cases b using Fin.addCases with
      | left j =>
        simp only [f, Fin.append_left, Fin.lt_def, Fin.val_castAdd] at hab ⊢
        exact Fin.lt_def.mp (e₁.strictMono (Fin.lt_def.mpr hab))
      | right j =>
        simp only [f, Fin.append_left, Fin.append_right, Fin.lt_def, Fin.val_castAdd,
          Fin.val_natAdd]; have := (e₁ i).isLt; omega
    | right i => cases b using Fin.addCases with
      | left j =>
        simp only [Fin.lt_def, Fin.val_natAdd, Fin.val_castAdd] at hab; have := j.isLt; omega
      | right j =>
        simp only [f, Fin.append_right, Fin.lt_def, Fin.val_natAdd] at hab ⊢
        have := Fin.lt_def.mp (e₂.strictMono (Fin.lt_def.mpr (show (i : ℕ) < j by omega))); omega)
  refine ⟨powersetCard.ofFinEmbEquiv e, ?_⟩
  simpa [e₁, e₂] using plucker_join_of_split x y e₁ e₂ e
    (fun j ↦ by simp [e, f]) (fun j ↦ by simp [e, f])

/-- Exact Plücker join height multiplicativity: $H_2(U \oplus W) = H_2(U)\, H_2(W)$. -/
theorem subspaceHeight_subspaceJoin {m : ℕ} (U W : Submodule K (Fin m → K)) :
    (subspaceJoin U W).subspaceHeight = U.subspaceHeight * W.subspaceHeight := by
  classical
  let bx := Module.finBasis K U; let by_ := Module.finBasis K W
  let p := Module.finrank K U; let q := Module.finrank K W
  let x : Fin p → Fin m → K := fun i ↦ (bx i : Fin m → K)
  let y : Fin q → Fin m → K := fun j ↦ (by_ j : Fin m → K)
  let z := Fin.append (fun i ↦ leftBlockMap K m (x i)) (fun j ↦ rightBlockMap K m (y j))
  have hz := linearIndependent_joinFamily bx.linearIndependent_coe_basis
    by_.linearIndependent_coe_basis
  have hpx := (plucker_ne_zero_iff x).2 bx.linearIndependent_coe_basis
  have hpy := (plucker_ne_zero_iff y).2 by_.linearIndependent_coe_basis
  have hpz := (plucker_ne_zero_iff z).2 hz
  have hrel : (subspaceJoin U W).relativeSubspaceArakelovHeight =
      U.relativeSubspaceArakelovHeight * W.relativeSubspaceArakelovHeight := by
    rw [← span_joinFamily_eq U W bx by_, Submodule.relativeSubspaceArakelovHeight_span_range hz,
      Submodule.relativeSubspaceArakelovHeight_eq_arakelovMulHeight_plucker bx,
      Submodule.relativeSubspaceArakelovHeight_eq_arakelovMulHeight_plucker by_,
      TauCeti.arakelovMulHeight_eq hpz, TauCeti.arakelovMulHeight_eq hpx,
      TauCeti.arakelovMulHeight_eq hpy,
      Subsingleton.elim (Fintype.ofFinite _) (powersetCard.instFintypeElemFinset (Fin (m + m)) _),
      Subsingleton.elim (Fintype.ofFinite _) (powersetCard.instFintypeElemFinset (Fin m) p),
      Subsingleton.elim (Fintype.ofFinite _) (powersetCard.instFintypeElemFinset (Fin m) q)]
    have hinf (w : InfinitePlace K) :
        (∑ s, ‖w.embedding (plucker z s)‖ ^ 2) ^ ((w.mult : ℝ) / 2) =
          (∑ s₁, ‖w.embedding (plucker x s₁)‖ ^ 2) ^ ((w.mult : ℝ) / 2) *
            (∑ s₂, ‖w.embedding (plucker y s₂)‖ ^ 2) ^ ((w.mult : ℝ) / 2) := by
      have hzmap : (fun i k ↦ w.embedding (z i k)) =
          Fin.append (fun i ↦ blockAppend (fun k ↦ w.embedding (x i k)) 0)
            (fun j ↦ blockAppend 0 (fun k ↦ w.embedding (y j k))) := funext fun i ↦
        funext fun k ↦ i.addCases
          (fun _ ↦ by simp only [z, Fin.append_left, leftBlockMap, LinearMap.coe_mk,
            AddHom.coe_mk, blockAppend]; split_ifs <;> simp)
          (fun _ ↦ by simp only [z, Fin.append_right, rightBlockMap, LinearMap.coe_mk,
            AddHom.coe_mk, blockAppend]; split_ifs <;> simp)
      have hsq := sum_norm_plucker_sq_join
        (fun i k ↦ w.embedding (x i k)) (fun j k ↦ w.embedding (y j k))
      dsimp only at hsq; rw [← hzmap] at hsq; simp_rw [plucker_map] at hsq
      rw [hsq, Real.mul_rpow (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    have hfin (v : FinitePlace K) : (⨆ s, v (plucker z s)) =
        (⨆ s₁, v (plucker x s₁)) * (⨆ s₂, v (plucker y s₂)) := by
      have hnx := Real.iSup_nonneg_of_nonnegHomClass v (plucker x)
      have hny := Real.iSup_nonneg_of_nonnegHomClass v (plucker y)
      have hnz := Real.iSup_nonneg_of_nonnegHomClass v (plucker z)
      refine le_antisymm (Real.iSup_le (fun s ↦ ?_) (mul_nonneg hnx hny)) ?_
      · rcases plucker_join_eval x y s with h0 | ⟨s₁, s₂, heq⟩
        · rw [show plucker z s = 0 from h0, map_zero]; exact mul_nonneg hnx hny
        · rw [show plucker z s = plucker x s₁ * plucker y s₂ from heq, map_mul]
          exact mul_le_mul (Finite.le_ciSup_of_le s₁ le_rfl) (Finite.le_ciSup_of_le s₂ le_rfl)
            (v.val.nonneg _) hnx
      · rw [Real.iSup_mul_of_nonneg hny]; refine Real.iSup_le (fun s₁ ↦ ?_) hnz
        rw [Real.mul_iSup_of_nonneg (show 0 ≤ v (plucker x s₁) from v.val.nonneg _)]
        refine Real.iSup_le (fun s₂ ↦ ?_) hnz
        obtain ⟨s, hs⟩ := plucker_join_realize x y s₁ s₂
        rw [← map_mul, ← show plucker z s = _ from hs]; exact Finite.le_ciSup_of_le s le_rfl
    simp_rw [hinf, hfin]
    rw [Finset.prod_mul_distrib, finprod_mul_distrib
      (FinitePlace.hasFiniteMulSupport_iSup hpx) (FinitePlace.hasFiniteMulSupport_iSup hpy)]; ring
  apply (pow_left_inj₀ (Submodule.subspaceHeight_pos _).le
    (mul_nonneg (Submodule.subspaceHeight_pos U).le (Submodule.subspaceHeight_pos W).le)
    (finrank_pos (R := ℚ) (M := K)).ne').mp
  rw [mul_pow, Submodule.subspaceHeight_pow_finrank, Submodule.subspaceHeight_pow_finrank,
    Submodule.subspaceHeight_pow_finrank, hrel]

/-- **Exact BGS Join Height Identity**:
$h_{\mathrm{FS}}(\mathbb{P}(U \oplus W)) = h_{\mathrm{FS}}(\mathbb{P}(U))
+ h_{\mathrm{FS}}(\mathbb{P}(W)) + \delta(p, q)$. -/
theorem subspaceFSHeight_subspaceJoin {m : ℕ} {U W : Submodule K (Fin m → K)}
    (hU : 1 ≤ Module.finrank K U) (hW : 1 ≤ Module.finrank K W) :
    subspaceFSHeight (subspaceJoin U W) =
      subspaceFSHeight U + subspaceFSHeight W +
        joinHeightConst (Module.finrank K U - 1) (Module.finrank K W - 1) := by
  have hlog : (subspaceJoin U W).subspaceLogHeight = U.subspaceLogHeight + W.subspaceLogHeight := by
    rw [Submodule.subspaceLogHeight_eq_log_subspaceHeight,
      Submodule.subspaceLogHeight_eq_log_subspaceHeight,
      Submodule.subspaceLogHeight_eq_log_subspaceHeight, subspaceHeight_subspaceJoin,
      Real.log_mul (Submodule.subspaceHeight_pos U).ne' (Submodule.subspaceHeight_pos W).ne']
  have hdim : Module.finrank K (subspaceJoin U W) - 1 =
      (Module.finrank K U - 1) + (Module.finrank K W - 1) + 1 := by rw [finrank_subspaceJoin]; omega
  rw [subspaceFSHeight, subspaceFSHeight, subspaceFSHeight, hlog, hdim, joinHeightConst]; ring

private lemma sum_norm_plucker_sq_diag {m p : ℕ} (x : Fin p → Fin m → ℂ) :
    let z : Fin p → Fin (m + m) → ℂ := fun i ↦ blockAppend (x i) (x i)
    (∑ s, ‖plucker z s‖ ^ 2) = (2 : ℝ) ^ p * (∑ s₁, ‖plucker x s₁‖ ^ 2) := by
  intro z; rw [sum_norm_plucker_sq_eq_re_det_gram, sum_norm_plucker_sq_eq_re_det_gram]
  have hgram : Matrix.gram ℂ (fun i ↦ WithLp.toLp 2 (z i)) =
      (2 : ℂ) • Matrix.gram ℂ (fun i ↦ WithLp.toLp 2 (x i)) := by
    ext i j; simp [Matrix.gram_apply, EuclideanSpace.inner_toLp_toLp, dotProduct, Fin.sum_univ_add,
      two_mul, z]
  have h2 : ((2 : ℂ) ^ p) = (((2 : ℝ) ^ p : ℝ) : ℂ) := by norm_cast
  rw [hgram, Matrix.det_smul, Fintype.card_fin, h2]
  simp only [RCLike.re_to_complex, Complex.re_ofReal_mul]

private lemma plucker_diag_eval {R : Type*} [CommRing R] {m p : ℕ}
    (x : Fin p → Fin m → R) (s : powersetCard (Fin (m + m)) p) :
    let z : Fin p → Fin (m + m) → R := fun i ↦ blockAppend (x i) (x i)
    plucker z s = 0 ∨ ∃ (s₁ : powersetCard (Fin m) p),
      plucker z s = plucker x s₁ ∨ plucker z s = -plucker x s₁ := by
  intro z; let t : Fin p ↪o Fin (m + m) := powersetCard.ofFinEmbEquiv.symm s
  let π : Fin p → Fin m := fun j ↦ if h : (t j : ℕ) < m then ⟨t j, h⟩
    else ⟨(t j : ℕ) - m, by have := (t j).isLt; omega⟩
  have hzπ : ∀ i j, z i (t j) = x i (π j) := fun _ _ ↦ by
    dsimp [π, z, blockAppend]; split_ifs <;> rfl
  by_cases hinj : Function.Injective π
  · right; let e : Fin p ↪ Fin m := ⟨π, hinj⟩
    obtain ⟨σ, hσ⟩ := Matrix.exists_det_submatrix_eq_sign_mul_plucker (Matrix.of x) e
    refine ⟨powersetCard.ofFinEmb p (Fin m) e, ?_⟩
    rw [plucker_apply, show (Matrix.of fun i j ↦ z i (t j)) =
      (Matrix.of x).submatrix id e from Matrix.ext fun i j ↦ hzπ i j, hσ]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1 <;> simp [h1]
  · left; rw [Function.Injective] at hinj; push Not at hinj; obtain ⟨_, _, hπ, hne⟩ := hinj
    rw [plucker_apply]; exact Matrix.det_zero_of_column_eq hne fun i ↦ by
      rw [Matrix.of_apply, Matrix.of_apply, hzπ, hzπ, hπ]

private lemma plucker_diag_realize {R : Type*} [CommRing R] {m p : ℕ}
    (x : Fin p → Fin m → R) (s₁ : powersetCard (Fin m) p) :
    let z : Fin p → Fin (m + m) → R := fun i ↦ blockAppend (x i) (x i)
    ∃ s : powersetCard (Fin (m + m)) p, plucker z s = plucker x s₁ := by
  intro z; let e₁ : Fin p ↪o Fin m := powersetCard.ofFinEmbEquiv.symm s₁
  let e : Fin p ↪o Fin (m + m) := OrderEmbedding.ofStrictMono
    (fun j ↦ Fin.castAdd m (e₁ j)) (fun _ _ hab ↦ Fin.lt_def.mpr (e₁.strictMono hab))
  refine ⟨powersetCard.ofFinEmbEquiv e, ?_⟩
  rw [plucker_apply, Equiv.symm_apply_apply, plucker_apply]
  exact congrArg Matrix.det (Matrix.ext fun i j ↦ blockAppend_castAdd (x i) (x i) (e₁ j))

/-- Exact Plücker diagonal height scaling: $H_2(\iota(U)) = (\sqrt{2})^{\dim_K U} H_2(U)$. -/
theorem subspaceHeight_subspaceDiag {m : ℕ} (U : Submodule K (Fin m → K)) :
    (subspaceDiag U).subspaceHeight = (Real.sqrt 2) ^ (Module.finrank K U) * U.subspaceHeight := by
  classical
  let bx := Module.finBasis K U; let p := Module.finrank K U
  let x : Fin p → Fin m → K := fun i ↦ (bx i : Fin m → K)
  let z : Fin p → Fin (m + m) → K := fun i ↦ diagBlockMap K m (x i)
  have hz : LinearIndependent K z := bx.linearIndependent_coe_basis.map' (diagBlockMap K m)
    (LinearMap.ker_eq_bot.mpr fun _ _ h ↦ by
      ext i; simpa [diagBlockMap] using congrFun h (Fin.castAdd m i))
  have hspan : Submodule.span K (Set.range z) = subspaceDiag U := by
    have h2 : (Submodule.span K (Set.range bx)).map U.subtype = U := by
      rw [bx.span_eq, Submodule.map_top, Submodule.range_subtype]
    rw [Submodule.map_span, ← Set.range_comp] at h2
    unfold subspaceDiag; rw [← h2, Submodule.map_span, ← Set.range_comp]; rfl
  have hpx := (plucker_ne_zero_iff x).2 bx.linearIndependent_coe_basis
  have hpz := (plucker_ne_zero_iff z).2 hz
  have hrel : (subspaceDiag U).relativeSubspaceArakelovHeight =
      ((Real.sqrt 2) ^ p) ^ finrank ℚ K * U.relativeSubspaceArakelovHeight := by
    rw [← hspan, Submodule.relativeSubspaceArakelovHeight_span_range hz,
      Submodule.relativeSubspaceArakelovHeight_eq_arakelovMulHeight_plucker bx,
      TauCeti.arakelovMulHeight_eq hpz, TauCeti.arakelovMulHeight_eq hpx,
      Subsingleton.elim (Fintype.ofFinite _) (powersetCard.instFintypeElemFinset (Fin (m + m)) p),
      Subsingleton.elim (Fintype.ofFinite _) (powersetCard.instFintypeElemFinset (Fin m) p)]
    have hinf (w : InfinitePlace K) :
        (∑ s, ‖w.embedding (plucker z s)‖ ^ 2) ^ ((w.mult : ℝ) / 2) =
          ((Real.sqrt 2) ^ p) ^ w.mult *
            (∑ s₁, ‖w.embedding (plucker x s₁)‖ ^ 2) ^ ((w.mult : ℝ) / 2) := by
      have hzmap : (fun i k ↦ w.embedding (z i k)) = fun i ↦
          blockAppend (fun k ↦ w.embedding (x i k)) (fun k ↦ w.embedding (x i k)) := by
        ext i k; dsimp [z, diagBlockMap, blockAppend]; split_ifs <;> rfl
      have hsq := sum_norm_plucker_sq_diag (fun i k ↦ w.embedding (x i k))
      dsimp only at hsq; rw [← hzmap] at hsq; simp_rw [plucker_map] at hsq
      rw [hsq, Real.mul_rpow (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      congr 1; rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast 2 p, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_natCast _ p, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast _ w.mult,
        ← Real.rpow_mul (by norm_num)]; congr 1; ring
    have hfin (v : FinitePlace K) : (⨆ s, v (plucker z s)) = ⨆ s₁, v (plucker x s₁) := by
      have hnx := Real.iSup_nonneg_of_nonnegHomClass v (plucker x)
      refine le_antisymm (Real.iSup_le (fun s ↦ ?_) hnx)
        (Real.iSup_le (fun s₁ ↦ ?_) (Real.iSup_nonneg_of_nonnegHomClass v (plucker z)))
      · rcases plucker_diag_eval x s with h0 | ⟨s₁, heq | hneg⟩
        · rw [show plucker z s = 0 from h0, map_zero]; exact hnx
        · rw [show plucker z s = plucker x s₁ from heq]; exact Finite.le_ciSup_of_le s₁ le_rfl
        · rw [show plucker z s = -plucker x s₁ from hneg, map_neg_eq_map]
          exact Finite.le_ciSup_of_le s₁ le_rfl
      · obtain ⟨s, hs⟩ := plucker_diag_realize x s₁
        rw [← show plucker z s = _ from hs]; exact Finite.le_ciSup_of_le s le_rfl
    simp_rw [hinf, hfin]
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq, mul_assoc]
  apply (pow_left_inj₀ (Submodule.subspaceHeight_pos _).le
    (mul_nonneg (pow_nonneg (Real.sqrt_nonneg 2) _) (Submodule.subspaceHeight_pos U).le)
    (finrank_pos (R := ℚ) (M := K)).ne').mp
  rw [mul_pow, Submodule.subspaceHeight_pow_finrank, Submodule.subspaceHeight_pow_finrank, hrel]

/-- **Exact BGS Diagonal Height Shift**:
$h_{\mathrm{FS}}(\mathbb{P}(\iota(U))) = h_{\mathrm{FS}}(\mathbb{P}(U)) + \frac{r+1}{2}\log 2$. -/
theorem subspaceFSHeight_subspaceDiag {m : ℕ} {U : Submodule K (Fin m → K)}
    (hU : 1 ≤ Module.finrank K U) :
    subspaceFSHeight (subspaceDiag U) =
      subspaceFSHeight U + (((Module.finrank K U - 1) + 1 : ℕ) : ℝ) / 2 * Real.log 2 := by
  rw [subspaceFSHeight, subspaceFSHeight, finrank_subspaceDiag,
    Submodule.subspaceLogHeight_eq_log_subspaceHeight,
    Submodule.subspaceLogHeight_eq_log_subspaceHeight, subspaceHeight_subspaceDiag,
    Real.log_mul (pow_pos (Real.sqrt_pos.mpr (by norm_num)) _).ne'
      (Submodule.subspaceHeight_pos U).ne',
    Real.log_pow, Real.log_sqrt (by norm_num), Nat.sub_add_cancel hU]; ring

/-- Exact BGS diagonal height shift for projective points:
$h_{\mathrm{FS}}(\iota(P)) = h_{\mathrm{FS}}(P) + \frac{1}{2}\log 2$. -/
theorem pointFSHeight_diagPoint {m : ℕ} (P : ℙ K (Fin m → K)) :
    pointFSHeight (diagPoint P) = pointFSHeight P + (1 / 2 : ℝ) * Real.log 2 := by
  have hdiag : subspaceDiag (K ∙ P.rep) = K ∙ diagTuple P.rep := by
    unfold subspaceDiag; rw [Submodule.map_span, Set.image_singleton]; rfl
  have h := subspaceFSHeight_subspaceDiag (U := K ∙ P.rep)
    (by rw [finrank_span_singleton P.rep_ne_zero])
  rw [hdiag, subspaceFSHeight_span_singleton (diagTuple_ne_zero P.rep_ne_zero),
    subspaceFSHeight_span_singleton P.rep_ne_zero, finrank_span_singleton P.rep_ne_zero] at h
  unfold diagPoint; rw [h, pointFSHeight_mk P.rep_ne_zero]; unfold pointFSHeight; norm_num

/-- **Unconditional Linear Arithmetic Bézout Inequality**: for $U, W \le K^{n+1}$ with
$U \sqcup W = \top$, $h_{\mathrm{FS}}(\mathbb{P}(U \sqcap W)) \le h_{\mathrm{FS}}(\mathbb{P}(U))
+ h_{\mathrm{FS}}(\mathbb{P}(W)) < h_{\mathrm{FS}}(\mathbb{P}(U)) + h_{\mathrm{FS}}(\mathbb{P}(W))
+ c(n)$. -/
theorem subspaceFSHeight_inf_le_bezout {n : ℕ} {U W : Submodule K (Fin (n + 1) → K)}
    (hsup : U ⊔ W = ⊤) :
    subspaceFSHeight (U ⊓ W) ≤ subspaceFSHeight U + subspaceFSHeight W ∧
      subspaceFSHeight (U ⊓ W) < subspaceFSHeight U + subspaceFSHeight W + bezoutDimConst n := by
  have hsub := Submodule.subspaceHeight_inf_mul_sup_le U W
  rw [hsup, Submodule.subspaceHeight_top, mul_one] at hsub
  have hlog : (U ⊓ W).subspaceLogHeight ≤ U.subspaceLogHeight + W.subspaceLogHeight := by
    rw [Submodule.subspaceLogHeight_eq_log_subspaceHeight,
      Submodule.subspaceLogHeight_eq_log_subspaceHeight,
      Submodule.subspaceLogHeight_eq_log_subspaceHeight,
      ← Real.log_mul (Submodule.subspaceHeight_pos U).ne' (Submodule.subspaceHeight_pos W).ne']
    exact Real.log_le_log (Submodule.subspaceHeight_pos _) hsub
  have hle : subspaceFSHeight (U ⊓ W) ≤ subspaceFSHeight U + subspaceFSHeight W := by
    rw [subspaceFSHeight, subspaceFSHeight, subspaceFSHeight]
    linarith [projSpaceFSHeight_properties.2.2.1.monotone
      (Nat.sub_le_sub_right (Submodule.finrank_mono (inf_le_left : U ⊓ W ≤ U)) 1),
      projSpaceFSHeight_properties.1 (Module.finrank K W - 1)]
  exact ⟨hle, lt_of_le_of_lt hle (lt_add_of_pos_right _ (bezoutDimConst_pos n).2)⟩

end PointsAndSubspaces

/-! ### Section 3: Pure-Data Projective Cycle Algebra and Bost–Gillet–Soulé Theorem 5.4.4 -/

section ProjectiveCyclesAndBezout

/-- Pure numerical data of an effective irreducible projective cycle in $\mathbb{P}^n$. -/
structure ProjectiveCycle (n : ℕ) where
  /-- Projective dimension $p = \dim Y$. -/
  dim : ℕ
  /-- Algebraic degree $\deg Y$. -/
  deg : ℕ
  /-- Fubini–Study arithmetic height $h_{\mathrm{FS}}(Y)$. -/
  fsHeight : ℝ

/-- Pure-data formal effective projective cycle in $\mathbb{P}^n$, as a weighted list. -/
structure EffectiveProjectiveCycle (n : ℕ) where
  /-- Weighted irreducible cycle components `(m_i, Y_i)`. -/
  components : List (ℕ × ProjectiveCycle n)

/-- Canonical cycle data of $\mathbb{P}^n$. -/
@[expose] noncomputable def projSpaceCycle (n : ℕ) : ProjectiveCycle n :=
  ⟨n, 1, projSpaceFSHeight n⟩
/-- Canonical $0$-cycle data of a projective point $P \in \mathbb{P}^n(K)$. -/
@[expose] noncomputable def pointCycle {K : Type*} [Field K] [NumberField K] {n : ℕ}
    (P : ℙ K (Fin (n + 1) → K)) : ProjectiveCycle n := ⟨0, 1, pointFSHeight P⟩
/-- Canonical cycle data of a projective linear subspace $\mathbb{P}(U) \subset \mathbb{P}^n_K$. -/
@[expose] noncomputable def subspaceCycle {K : Type*} [Field K] [NumberField K] {n : ℕ}
    (U : Submodule K (Fin (n + 1) → K)) : ProjectiveCycle n :=
  ⟨Module.finrank K U - 1, 1, subspaceFSHeight U⟩
/-- Stoll–Philippon reduced height
$\tilde{h}(Y) := h_{\mathrm{FS}}(Y) - \deg(Y)\, h_{\mathrm{FS}}(\mathbb{P}^{\dim Y})$. -/
@[expose] noncomputable def ProjectiveCycle.reducedHeight {n : ℕ}
    (Y : ProjectiveCycle n) : ℝ :=
  Y.fsHeight - (Y.deg : ℝ) * projSpaceFSHeight Y.dim
/-- Projective join cycle data $J(Y, Z)$ in $\mathbb{P}^{2n+1}$. -/
@[expose] noncomputable def joinCycle {n : ℕ} (Y Z : ProjectiveCycle n) :
    ProjectiveCycle (2 * n + 1) :=
  ⟨Y.dim + Z.dim + 1, Y.deg * Z.deg, (Z.deg : ℝ) * Y.fsHeight + (Y.deg : ℝ) * Z.fsHeight +
    joinHeightConst Y.dim Z.dim * ((Y.deg * Z.deg : ℕ) : ℝ)⟩
/-- Diagonal embedding cycle data $\iota(W)$ in $\mathbb{P}^{2n+1}$. -/
@[expose] noncomputable def diagCycle {n : ℕ} (W : ProjectiveCycle n) :
    ProjectiveCycle (2 * n + 1) :=
  ⟨W.dim, W.deg, W.fsHeight + (((W.dim + 1 : ℕ) : ℝ) / 2) * Real.log 2 * (W.deg : ℝ)⟩

/-- **Stoll–Philippon Reduced-Height Join Additivity**:
$\tilde{h}(J(Y, Z)) = \deg(Z)\,\tilde{h}(Y) + \deg(Y)\,\tilde{h}(Z)$. -/
theorem reducedHeight_joinCycle {n : ℕ} (Y Z : ProjectiveCycle n) :
    (joinCycle Y Z).reducedHeight =
      (Z.deg : ℝ) * Y.reducedHeight + (Y.deg : ℝ) * Z.reducedHeight := by
  simp only [ProjectiveCycle.reducedHeight, joinCycle, joinHeightConst]; push_cast; ring

/-- `joinCycle` and `diagCycle` agree with `subspaceJoin` and `subspaceDiag` over $K$. -/
theorem join_and_diag_subspaceCycle {K : Type*} [Field K] [NumberField K] {n : ℕ}
    {U W : Submodule K (Fin (n + 1) → K)}
    (hU : 1 ≤ Module.finrank K U) (hW : 1 ≤ Module.finrank K W) :
    (joinCycle (subspaceCycle U) (subspaceCycle W)).dim =
        Module.finrank K (subspaceJoin U W) - 1 ∧
      (joinCycle (subspaceCycle U) (subspaceCycle W)).fsHeight =
        subspaceFSHeight (subspaceJoin U W) ∧
      (diagCycle (subspaceCycle U)).dim = Module.finrank K (subspaceDiag U) - 1 ∧
      (diagCycle (subspaceCycle U)).fsHeight = subspaceFSHeight (subspaceDiag U) :=
  ⟨by simp only [joinCycle, subspaceCycle, finrank_subspaceJoin]; omega,
    by simp only [joinCycle, subspaceCycle, Nat.cast_one, one_mul, mul_one]
       exact (subspaceFSHeight_subspaceJoin hU hW).symm,
    by simp [diagCycle, subspaceCycle, finrank_subspaceDiag],
    by simp only [diagCycle, subspaceCycle, Nat.cast_one, mul_one]
       exact (subspaceFSHeight_subspaceDiag hU).symm⟩

/-- Formal sum of two effective projective cycles. -/
@[expose] def EffectiveProjectiveCycle.add {n : ℕ} (Y₁ Y₂ : EffectiveProjectiveCycle n) :
    EffectiveProjectiveCycle n := ⟨Y₁.components ++ Y₂.components⟩
/-- Scaling the multiplicities of an effective projective cycle by $k \in \mathbb{N}$. -/
@[expose] def EffectiveProjectiveCycle.smul {n : ℕ} (k : ℕ) (Y : EffectiveProjectiveCycle n) :
    EffectiveProjectiveCycle n := ⟨Y.components.map fun mc ↦ (k * mc.1, mc.2)⟩
/-- Singleton effective cycle $m \cdot [C]$. -/
@[expose] def EffectiveProjectiveCycle.single {n : ℕ} (m : ℕ) (C : ProjectiveCycle n) :
    EffectiveProjectiveCycle n := ⟨[(m, C)]⟩
/-- Total algebraic degree $\deg(\sum_i m_i Y_i) := \sum_i m_i \deg(Y_i)$. -/
@[expose] def EffectiveProjectiveCycle.totalDeg {n : ℕ} (Y : EffectiveProjectiveCycle n) : ℕ :=
  (Y.components.map fun mc ↦ mc.1 * mc.2.deg).sum
/-- Total Fubini–Study height $\sum_i m_i h_{\mathrm{FS}}(Y_i)$ of an effective cycle. -/
@[expose] noncomputable def EffectiveProjectiveCycle.totalFSHeight {n : ℕ}
    (Y : EffectiveProjectiveCycle n) : ℝ :=
  (Y.components.map fun mc ↦ (mc.1 : ℝ) * mc.2.fsHeight).sum

/-- Additivity, scaling homogeneity, and componentwise nonnegativity of effective cycle totals. -/
theorem EffectiveProjectiveCycle.total_add_smul_nonneg {n : ℕ}
    (Y₁ Y₂ : EffectiveProjectiveCycle n) (k : ℕ) :
    (Y₁.add Y₂).totalDeg = Y₁.totalDeg + Y₂.totalDeg ∧
      (Y₁.add Y₂).totalFSHeight = Y₁.totalFSHeight + Y₂.totalFSHeight ∧
      (Y₁.smul k).totalDeg = k * Y₁.totalDeg ∧
      (Y₁.smul k).totalFSHeight = (k : ℝ) * Y₁.totalFSHeight ∧
      ((∀ mc ∈ Y₁.components, 0 ≤ mc.2.fsHeight) → 0 ≤ Y₁.totalFSHeight) := by
  rcases Y₁ with ⟨l⟩
  refine ⟨by simp [add, totalDeg], by simp [add, totalFSHeight], ?_, ?_, fun hY ↦
    List.sum_nonneg fun x hx ↦ by
      rcases List.mem_map.mp hx with ⟨mc, hmc, rfl⟩
      exact mul_nonneg (Nat.cast_nonneg _) (hY mc hmc)⟩
  · induction l with
    | nil => simp [smul, totalDeg]
    | cons a l ih =>
      simp only [smul, totalDeg, List.map_cons, List.sum_cons] at ih ⊢; rw [ih]; ring
  · induction l with
    | nil => simp [smul, totalFSHeight]
    | cons a l ih =>
      simp only [smul, totalFSHeight, List.map_cons, List.sum_cons, Nat.cast_mul] at ih ⊢
      rw [ih]; ring

/-- **Gillet–Soulé Diagonal Green-Current Decomposition Predicate** in an `IsArithmeticChowRing`
modeling $\widehat{\mathrm{CH}}^*(\mathbb{P}^{2n+1})_{\mathbb{R}}$. -/
@[expose] def HasDiagonalGreenDecomp
    {R Ω : Type*} [CommRing R] [Algebra ℝ R] [CommRing Ω] [Algebra ℝ Ω]
    (arithDeg : R →ₗ[ℝ] ℝ) (chern : R →ₐ[ℝ] Ω) (complexInt : Ω →ₗ[ℝ] ℝ)
    (pureArchClosed : Ω →ₗ[ℝ] R) {n : ℕ}
    (Y Z W : ProjectiveCycle n) (H J WΔ : R) (α : Ω) : Prop :=
  W.dim = Y.dim + Z.dim - n ∧ W.deg = Y.deg * Z.deg ∧
  complexInt (chern J * chern H ^ (Y.dim + Z.dim + 1)) = ((Y.deg * Z.deg : ℕ) : ℝ) ∧
  arithDeg (J * H ^ (Y.dim + Z.dim + 2)) = (joinCycle Y Z).fsHeight ∧
  arithDeg (WΔ * H ^ (W.dim + 1)) = (diagCycle W).fsHeight ∧
  J * (H + constMetric pureArchClosed ((1 / 2 : ℝ) * Real.log 2)) ^ (n + 1) =
    WΔ + pureArchClosed α ∧
  0 ≤ complexInt (chern H ^ (W.dim + 1) * α)

/-- **Bost–Gillet–Soulé Arithmetic Bézout Inequality (Dimension-Pair Form, Thm. 5.4.4)**:
derived inside any `IsArithmeticChowRing` from the nilpotent-archimedean binomial expansion of
$(H + (0, \frac{1}{2}\log 2))^{n+1}$ and Green-form positivity. -/
theorem arithBezout_pair_of_chowGreenDecomp
    {R Ω : Type*} [CommRing R] [Algebra ℝ R] [CommRing Ω] [Algebra ℝ Ω]
    {dim : ℕ} {arithDeg : R →ₗ[ℝ] ℝ} {chern : R →ₐ[ℝ] Ω}
    {complexInt : Ω →ₗ[ℝ] ℝ} {pureArchClosed : Ω →ₗ[ℝ] R}
    [IsArithmeticChowRing dim arithDeg chern complexInt pureArchClosed]
    {n : ℕ} {Y Z W : ProjectiveCycle n} {H J WΔ : R} {α : Ω}
    (hpq : n ≤ Y.dim + Z.dim) (hpq_le : Y.dim + Z.dim ≤ 2 * n)
    (hG : HasDiagonalGreenDecomp arithDeg chern complexInt pureArchClosed Y Z W H J WΔ α) :
    W.fsHeight ≤
      (Z.deg : ℝ) * Y.fsHeight + (Y.deg : ℝ) * Z.fsHeight +
        bezoutPairConst Y.dim Z.dim n * ((Y.deg * Z.deg : ℕ) : ℝ) := by
  rcases hG with ⟨hWdim, hWdeg, hJdeg, hJht, hWht, hEq, hAlpha⟩
  have hbinom : (H + constMetric pureArchClosed ((1 / 2 : ℝ) * Real.log 2)) ^ (n + 1) =
      H ^ (n + 1) + ((n + 1 : ℕ) : ℝ) •
        pureArchClosed (((1 / 2 : ℝ) * Real.log 2) • chern H ^ n) := by
    simpa only [Nat.succ_eq_add_one, Nat.add_sub_cancel] using add_constMetric_pow (dim := dim)
      (arithDeg := arithDeg) (chern := chern) (complexInt := complexInt)
      (pureArchClosed := pureArchClosed) H ((1 / 2 : ℝ) * Real.log 2) (Nat.succ_pos n)
  have hlhs : arithDeg (J * (H + constMetric pureArchClosed ((1 / 2 : ℝ) * Real.log 2)) ^ (n + 1)
      * H ^ (W.dim + 1)) = (joinCycle Y Z).fsHeight +
        (((n + 1 : ℕ) : ℝ) * ((1 / 2 : ℝ) * Real.log 2)) * ((Y.deg * Z.deg : ℕ) : ℝ) := by
    rw [hbinom, mul_add, add_mul, mul_assoc J (H ^ (n + 1)), ← pow_add,
      show (n + 1) + (W.dim + 1) = Y.dim + Z.dim + 2 by omega, map_add, hJht, mul_smul_comm,
      smul_mul_assoc, IsArithmeticChowRing.mul_pureArchClosed_apply (dim := dim)
        (arithDeg := arithDeg) (complexInt := complexInt),
      IsArithmeticChowRing.pureArchClosed_mul_right_apply (dim := dim) (arithDeg := arithDeg)
        (complexInt := complexInt), map_smul,
      IsArithmeticChowRing.arithDeg_pureArchClosed_apply (dim := dim) (chern := chern),
      map_pow, mul_smul_comm, smul_mul_assoc, map_smul, smul_eq_mul, smul_eq_mul,
      mul_assoc (chern J), ← pow_add, show n + (W.dim + 1) = Y.dim + Z.dim + 1 by omega,
      hJdeg]; ring
  have hrhs : arithDeg ((WΔ + pureArchClosed α) * H ^ (W.dim + 1)) =
      (diagCycle W).fsHeight + complexInt (chern H ^ (W.dim + 1) * α) := by
    rw [add_mul, map_add, hWht, IsArithmeticChowRing.pureArchClosed_mul_right_apply (dim := dim)
      (arithDeg := arithDeg) (complexInt := complexInt),
      IsArithmeticChowRing.arithDeg_pureArchClosed_apply (dim := dim) (chern := chern),
      map_pow, mul_comm α]
  have hle : (diagCycle W).fsHeight ≤ (joinCycle Y Z).fsHeight +
      (((n + 1 : ℕ) : ℝ) * ((1 / 2 : ℝ) * Real.log 2)) * ((Y.deg * Z.deg : ℕ) : ℝ) := by
    linarith [(hrhs.symm.trans (congrArg (fun x ↦ arithDeg (x * H ^ (W.dim + 1))) hEq.symm)).trans
      hlhs]
  simp only [diagCycle, joinCycle] at hle; rw [bezoutPairConst, hWdim, hWdeg] at *
  have hcast : ((2 * n - (Y.dim + Z.dim) : ℕ) : ℝ) + ((Y.dim + Z.dim - n + 1 : ℕ) : ℝ) =
      ((n + 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : (2 * n - (Y.dim + Z.dim)) + (Y.dim + Z.dim - n + 1) = n + 1)
  rw [show ((2 * n - (Y.dim + Z.dim) : ℕ) : ℝ) =
      ((n + 1 : ℕ) : ℝ) - ((Y.dim + Z.dim - n + 1 : ℕ) : ℝ) by linarith]
  linear_combination hle

/-- **Bost–Gillet–Soulé Arithmetic Bézout Theorem (Ambient Dimension Constant $c(n)$,
JAMS 1994, Thm. 5.4.4)**: for proper intersections ($p, q \le n$, $p + q \ge n$),
$h_{\mathrm{FS}}(Y \cdot Z) \le \deg(Z)\, h_{\mathrm{FS}}(Y) + \deg(Y)\, h_{\mathrm{FS}}(Z)
+ c(n)\, \deg(Y)\deg(Z)$. -/
theorem arithBezout_dim_of_chowGreenDecomp
    {R Ω : Type*} [CommRing R] [Algebra ℝ R] [CommRing Ω] [Algebra ℝ Ω]
    {dim : ℕ} {arithDeg : R →ₗ[ℝ] ℝ} {chern : R →ₐ[ℝ] Ω}
    {complexInt : Ω →ₗ[ℝ] ℝ} {pureArchClosed : Ω →ₗ[ℝ] R}
    [IsArithmeticChowRing dim arithDeg chern complexInt pureArchClosed]
    {n : ℕ} {Y Z W : ProjectiveCycle n} {H J WΔ : R} {α : Ω}
    (hY : Y.dim ≤ n) (hZ : Z.dim ≤ n) (hpq : n ≤ Y.dim + Z.dim)
    (hG : HasDiagonalGreenDecomp arithDeg chern complexInt pureArchClosed Y Z W H J WΔ α) :
    W.fsHeight ≤ (Z.deg : ℝ) * Y.fsHeight + (Y.deg : ℝ) * Z.fsHeight +
      bezoutDimConst n * ((Y.deg * Z.deg : ℕ) : ℝ) := by
  have hpair := arithBezout_pair_of_chowGreenDecomp (dim := dim) (arithDeg := arithDeg)
    (chern := chern) (complexInt := complexInt) (pureArchClosed := pureArchClosed) hpq (by omega) hG
  nlinarith [bezoutPairConst_le_bezoutDimConst hY hZ hpq,
    Nat.cast_nonneg (α := ℝ) (Y.deg * Z.deg)]

/-- **Multi-Component Arithmetic Bézout Inequality for Formal Effective Cycles**. -/
theorem arithBezout_effectiveCycles {n : ℕ} (Y Z : EffectiveProjectiveCycle n)
    (inter : ProjectiveCycle n → ProjectiveCycle n → ProjectiveCycle n)
    (hinter : ∀ mc₁ ∈ Y.components, ∀ mc₂ ∈ Z.components,
      (inter mc₁.2 mc₂.2).fsHeight ≤ (mc₂.2.deg : ℝ) * mc₁.2.fsHeight +
        (mc₁.2.deg : ℝ) * mc₂.2.fsHeight +
          bezoutDimConst n * ((mc₁.2.deg * mc₂.2.deg : ℕ) : ℝ)) :
    let prodCycle : EffectiveProjectiveCycle n :=
      ⟨Y.components.flatMap fun mc₁ ↦
        Z.components.map fun mc₂ ↦ (mc₁.1 * mc₂.1, inter mc₁.2 mc₂.2)⟩
    prodCycle.totalFSHeight ≤ (Z.totalDeg : ℝ) * Y.totalFSHeight +
      (Y.totalDeg : ℝ) * Z.totalFSHeight +
        bezoutDimConst n * ((Y.totalDeg * Z.totalDeg : ℕ) : ℝ) := by
  rcases Y with ⟨lY⟩; rcases Z with ⟨lZ⟩; induction lY with
  | nil => simp [EffectiveProjectiveCycle.totalFSHeight, EffectiveProjectiveCycle.totalDeg]
  | cons a lY ih =>
    have hhead : (EffectiveProjectiveCycle.mk
        (lZ.map fun mc₂ ↦ (a.1 * mc₂.1, inter a.2 mc₂.2))).totalFSHeight ≤
        ((EffectiveProjectiveCycle.mk lZ).totalDeg : ℝ) * ((a.1 : ℝ) * a.2.fsHeight) +
          ((a.1 * a.2.deg : ℕ) : ℝ) * (EffectiveProjectiveCycle.mk lZ).totalFSHeight +
          bezoutDimConst n *
            (((a.1 * a.2.deg) * (EffectiveProjectiveCycle.mk lZ).totalDeg : ℕ) : ℝ) := by
      have hha := fun mc₂ hmc₂ ↦ hinter a (List.mem_cons_self ..) mc₂ hmc₂
      clear ih hinter; induction lZ with
      | nil => simp [EffectiveProjectiveCycle.totalFSHeight, EffectiveProjectiveCycle.totalDeg]
      | cons b lZ ihZ =>
        have hstep := mul_le_mul_of_nonneg_left (hha b (List.mem_cons_self ..))
          (by positivity : (0 : ℝ) ≤ (a.1 : ℝ) * b.1)
        have hrec := ihZ fun mc₂ hmc₂ ↦ hha mc₂ (List.mem_cons_of_mem b hmc₂)
        simp only [EffectiveProjectiveCycle.totalFSHeight, EffectiveProjectiveCycle.totalDeg,
          List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_mul] at hrec ⊢
        push_cast at hstep; linarith
    have htail := ih fun mc₁ hmc₁ mc₂ hmc₂ ↦ hinter mc₁ (List.mem_cons_of_mem a hmc₁) mc₂ hmc₂
    simp only [EffectiveProjectiveCycle.totalFSHeight, EffectiveProjectiveCycle.totalDeg,
      List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
      Nat.cast_add, Nat.cast_mul] at hhead htail ⊢; linarith

/-- **Iterated Arithmetic Bézout Inequality for $k + 1$ Hypersurfaces** in $\mathbb{P}^n$. -/
theorem arithBezout_iterated {n : ℕ} :
    ∀ (k : ℕ) (H W : Fin (k + 1) → ProjectiveCycle n), W 0 = H 0 →
      (∀ j : Fin k, (W j.succ).deg = (W j.castSucc).deg * (H j.succ).deg) →
      (∀ j : Fin k, (W j.succ).fsHeight ≤ ((H j.succ).deg : ℝ) * (W j.castSucc).fsHeight +
        ((W j.castSucc).deg : ℝ) * (H j.succ).fsHeight +
          bezoutDimConst n * (((W j.castSucc).deg * (H j.succ).deg : ℕ) : ℝ)) →
      (W (Fin.last k)).deg = ∏ i : Fin (k + 1), (H i).deg ∧
        (W (Fin.last k)).fsHeight ≤ (∑ j : Fin (k + 1),
          ((∏ i ∈ Finset.univ.erase j, (H i).deg : ℕ) : ℝ) * (H j).fsHeight) +
          (k : ℝ) * bezoutDimConst n * ((∏ i : Fin (k + 1), (H i).deg : ℕ) : ℝ)
  | 0, H, W, hW0, _, _ => ⟨by simp [hW0], by simp [hW0]⟩
  | k + 1, H, W, hW0, hdeg, hstep => by
    let H' : Fin (k + 1) → ProjectiveCycle n := fun i ↦ H i.castSucc
    let W' : Fin (k + 1) → ProjectiveCycle n := fun i ↦ W i.castSucc
    have ih := arithBezout_iterated k H' W' hW0
      (fun j ↦ hdeg j.castSucc) (fun j ↦ hstep j.castSucc)
    have hprod : ∏ i : Fin (k + 2), (H i).deg =
        (∏ i : Fin (k + 1), (H' i).deg) * (H (Fin.last (k + 1))).deg := Fin.prod_univ_castSucc _
    refine ⟨by rw [show (W (Fin.last (k + 1))).deg = _ from by
        simpa [W', Fin.succ_last] using hdeg (Fin.last k), ih.1, hprod], ?_⟩
    have hst' : (W (Fin.last (k + 1))).fsHeight ≤
        ((H (Fin.last (k + 1))).deg : ℝ) * (W' (Fin.last k)).fsHeight +
          ((W' (Fin.last k)).deg : ℝ) * (H (Fin.last (k + 1))).fsHeight +
          bezoutDimConst n * (((W' (Fin.last k)).deg * (H (Fin.last (k + 1))).deg : ℕ) : ℝ) := by
      simpa [W', Fin.succ_last] using hstep (Fin.last k)
    have hmul := mul_le_mul_of_nonneg_left ih.2
      (Nat.cast_nonneg (α := ℝ) (H (Fin.last (k + 1))).deg)
    have hpe : ∀ {m : ℕ} (f : Fin m → ℕ) (j : Fin m),
        ∏ i ∈ Finset.univ.erase j, f i = ∏ i : Fin m, if i = j then 1 else f i := fun f j ↦ by
      rw [Finset.prod_ite, Finset.prod_const_one, one_mul]; congr 1; ext i; simp [Finset.mem_erase]
    have hsum : (∑ j : Fin (k + 2),
          ((∏ i ∈ Finset.univ.erase j, (H i).deg : ℕ) : ℝ) * (H j).fsHeight) =
        ((H (Fin.last (k + 1))).deg : ℝ) * (∑ j : Fin (k + 1),
          ((∏ i ∈ Finset.univ.erase j, (H' i).deg : ℕ) : ℝ) * (H' j).fsHeight) +
        ((∏ i : Fin (k + 1), (H' i).deg : ℕ) : ℝ) * (H (Fin.last (k + 1))).fsHeight := by
      rw [Fin.sum_univ_castSucc, Finset.mul_sum]; congr 1
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hpe _ j.castSucc, Fin.prod_univ_castSucc, hpe _ j]
        simp only [Fin.castSucc_inj, (Fin.castSucc_lt_last j).ne', ↓reduceIte, H']
        push_cast; ring
      · congr 1; rw [hpe _ (Fin.last (k + 1)), Fin.prod_univ_castSucc]
        simp only [(Fin.castSucc_lt_last _).ne, ↓reduceIte, mul_one, H']
    rw [ih.1] at hst'; rw [hsum, hprod]; push_cast at hst' hmul ⊢
    nlinarith [(bezoutDimConst_pos n).2]

end ProjectiveCyclesAndBezout

/-! ### Section 4: Concrete Ground Realizations and Sharpness Counterexamples -/

section GroundRealizationsAndSharpness

private lemma rat_height2_vec3 (a b c : ℤ) (hcop : Finset.univ.gcd (![a, b, c]) = 1) :
    TauCeti.height2 (![(a : ℚ), (b : ℚ), (c : ℚ)]) =
      Real.sqrt ((a : ℝ) ^ 2 + (b : ℝ) ^ 2 + (c : ℝ) ^ 2) := by
  have hc : (![(a : ℚ), (b : ℚ), (c : ℚ)]) = ((↑) : ℤ → ℚ) ∘ ![a, b, c] := by
    ext i; fin_cases i <;> rfl
  rw [hc, TauCeti.height2_intCast_eq_sqrt_of_gcd_eq_one hcop]; congr 1
  rw [Fin.sum_univ_three]; simp [add_assoc]

private lemma rat_height2_vec2 (a b : ℤ) (hcop : Finset.univ.gcd (![a, b]) = 1) :
    TauCeti.height2 (![(a : ℚ), (b : ℚ)]) = Real.sqrt ((a : ℝ) ^ 2 + (b : ℝ) ^ 2) := by
  have hc : (![(a : ℚ), (b : ℚ)]) = ((↑) : ℤ → ℚ) ∘ ![a, b] := by
    ext i; fin_cases i <;> rfl
  rw [hc, TauCeti.height2_intCast_eq_sqrt_of_gcd_eq_one hcop]; congr 1
  rw [Fin.sum_univ_two]; simp

private lemma rat_dual_inf_eq {u₁ u₂ p : Fin 3 → ℚ}
    (horth₁ : u₁ ⬝ᵥ p = 0) (horth₂ : u₂ ⬝ᵥ p = 0)
    (hsol : ∀ v : Fin 3 → ℚ, u₁ ⬝ᵥ v = 0 → u₂ ⬝ᵥ v = 0 → ∃ c : ℚ, c • p = v) :
    (ℚ ∙ u₁).euclideanDual ⊓ (ℚ ∙ u₂).euclideanDual = ℚ ∙ p := by
  ext v; simp only [Submodule.mem_inf, Submodule.mem_euclideanDual, Submodule.mem_span_singleton]
  refine ⟨fun ⟨hv1, hv2⟩ ↦ hsol v (hv1 u₁ ⟨1, one_smul ℚ u₁⟩) (hv2 u₂ ⟨1, one_smul ℚ u₂⟩), ?_⟩
  rintro ⟨c, rfl⟩
  exact ⟨fun _ ⟨a, hw⟩ ↦ by subst hw; rw [smul_dotProduct, dotProduct_smul, horth₁]; simp,
    fun _ ⟨a, hw⟩ ↦ by subst hw; rw [smul_dotProduct, dotProduct_smul, horth₂]; simp⟩

private lemma proj6_chow_green_eq (d hJval hWval : ℝ) :
    ∃ (J WΔ : ProjectiveArithChowRing 6) (α : TruncatedFormRing 6),
      let H : ProjectiveArithChowRing 6 := TrivSqZeroExt.inl (truncatedHyperplane 6)
      truncatedComplexInt 6 (projectiveChern 6 J * projectiveChern 6 H ^ 3) = d ∧
      projectiveArithDeg 6 0 (J * H ^ 4) = hJval ∧
      projectiveArithDeg 6 0 (WΔ * H ^ 1) = hWval ∧
      J * (H + constMetric (projectivePureArchClosed 6) ((1 / 2 : ℝ) * Real.log 2)) ^ 3 =
        WΔ + projectivePureArchClosed 6 α ∧
      truncatedComplexInt 6 (projectiveChern 6 H ^ 1 * α) =
        hJval + (3 / 2 : ℝ) * d * Real.log 2 - hWval := by
  have hInst := isArithmeticChowRing_projective 6 0
  let h := truncatedHyperplane 6; let H : ProjectiveArithChowRing 6 := TrivSqZeroExt.inl h
  let J : ProjectiveArithChowRing 6 :=
    TrivSqZeroExt.inl (d • h ^ 2) + projectivePureArchClosed 6 (hJval • h)
  let WΔ : ProjectiveArithChowRing 6 :=
    TrivSqZeroExt.inl (d • h ^ 5) + projectivePureArchClosed 6 (hWval • h ^ 4)
  let cα : ℝ := hJval + (3 / 2 : ℝ) * d * Real.log 2 - hWval
  let α : TruncatedFormRing 6 := cα • h ^ 4
  have hH_pow : ∀ k : ℕ, H ^ k = TrivSqZeroExt.inl (h ^ k) := fun k ↦
    (map_pow (TrivSqZeroExt.inlHom (R := TruncatedFormRing 6) (M := TruncatedFormRing 6)) h k).symm
  have hint : ∀ c : ℝ, truncatedComplexInt 6 (c • h ^ 5) = c := fun c ↦ by
    rw [map_smul, truncatedComplexInt_hyperplane_pow (n := 6) (by omega), smul_eq_mul, mul_one]
  have hri : ∀ a b : TruncatedFormRing 6, TrivSqZeroExt.snd
      ((TrivSqZeroExt.inr a : ProjectiveArithChowRing 6) * TrivSqZeroExt.inl b) = a * b :=
    fun _ _ ↦ by simp [TrivSqZeroExt.snd_mul, mul_comm]
  have hlr : ∀ a b : TruncatedFormRing 6, TrivSqZeroExt.snd
      ((TrivSqZeroExt.inl a : ProjectiveArithChowRing 6) * TrivSqZeroExt.inr b) = a * b :=
    fun _ _ ↦ by simp [TrivSqZeroExt.snd_mul, smul_eq_mul, mul_comm]
  have hll : ∀ a b : TruncatedFormRing 6, TrivSqZeroExt.snd
      ((TrivSqZeroExt.inl a : ProjectiveArithChowRing 6) * TrivSqZeroExt.inl b) = 0 :=
    fun _ _ ↦ by simp [TrivSqZeroExt.snd_mul]
  refine ⟨J, WΔ, α,
    by rw [show projectiveChern 6 J = d • h ^ 2 by simp [J], show projectiveChern 6 H = h from rfl,
        smul_mul_assoc, ← pow_add, show 2 + 3 = 5 by rfl, hint],
    by rw [hH_pow 4, projectiveArithDeg_apply, zero_mul, zero_add]
       simp only [J, add_mul, TrivSqZeroExt.snd_add, projectivePureArchClosed_apply,
         hri, hll, zero_add, smul_mul_assoc, ← pow_succ', hint],
    by rw [hH_pow 1, projectiveArithDeg_apply, zero_mul, zero_add]
       simp only [WΔ, add_mul, TrivSqZeroExt.snd_add, projectivePureArchClosed_apply,
         hri, hll, zero_add, pow_one, smul_mul_assoc, ← pow_succ, hint],
    ?_, by rw [show projectiveChern 6 H = h from rfl, pow_one, mul_smul_comm, ← pow_succ',
        show 4 + 1 = 5 by rfl, hint]⟩
  have hbinom := @add_constMetric_pow _ _ _ _ _ _ 6 _ _ _ _ hInst H
    ((1 / 2 : ℝ) * Real.log 2) 3 (by omega)
  simp only [show 3 - 1 = 2 by rfl, Nat.cast_ofNat] at hbinom; rw [hbinom, hH_pow 3]; ext
  · simp only [J, WΔ, mul_add, add_mul, projectivePureArchClosed_apply, TrivSqZeroExt.fst_add,
      TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, TrivSqZeroExt.fst_smul,
      smul_zero, add_zero, zero_mul, mul_zero, smul_mul_assoc, ← pow_add]
  · simp only [J, WΔ, α, mul_add, add_mul, show projectiveChern 6 H = h from rfl,
      projectivePureArchClosed_apply, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl,
      TrivSqZeroExt.snd_inr, zero_add, mul_smul_comm, TrivSqZeroExt.snd_smul, hri, hlr, hll,
      TrivSqZeroExt.inr_mul_inr, add_zero]
    rw [smul_mul_assoc, smul_mul_assoc, ← pow_succ', ← pow_add, show 2 + 2 = 4 by rfl,
      smul_smul, smul_smul, ← add_smul, ← add_smul]; congr 1; dsimp [cα]; ring

private lemma rat_dual_finrank_vec3 {u : Fin 3 → ℚ} (hu : u ≠ 0) :
    Module.finrank ℚ (ℚ ∙ u).euclideanDual = 2 := by
  have hsum := (ℚ ∙ u).finrank_add_finrank_euclideanDual
  rw [finrank_span_singleton hu, Fintype.card_fin] at hsum; omega

private lemma rat_dual_fsHeight_vec3 {u : Fin 3 → ℚ} {r : ℝ} (hu : u ≠ 0) (hr : 0 ≤ r)
    (hH : TauCeti.height2 u = Real.sqrt r) :
    subspaceFSHeight (ℚ ∙ u).euclideanDual = (1 / 2 : ℝ) * Real.log r + 1 / 2 := by
  rw [subspaceFSHeight_euclideanDual, Submodule.subspaceLogHeight_span_singleton,
    finrank_span_singleton hu, hH, Real.log_sqrt hr, show 2 - 1 = 1 by rfl,
    projSpaceFSHeight_properties.2.2.2.2.1]; ring

/-- **Ground Realization 1 (Two Explicit Lines in $\mathbb{P}^2_{\mathbb{Q}}$)**:
$L_1 = V(x_0 - 2x_1 + x_2)$ and $L_2 = V(x_0 + x_1 - x_2)$ intersect at $P = [1 : 2 : 3]$
with exact Fubini–Study heights, join height $h_{\mathrm{FS}}(L_1) + h_{\mathrm{FS}}(L_2) + 7/6$,
and strict satisfaction of the Arithmetic Bézout inequality. -/
theorem bezout_two_lines_P2_rat :
    let u₁ : Fin 3 → ℚ := ![1, -2, 1]; let u₂ : Fin 3 → ℚ := ![1, 1, -1]
    let L₁ : Submodule ℚ (Fin 3 → ℚ) := (ℚ ∙ u₁).euclideanDual
    let L₂ : Submodule ℚ (Fin 3 → ℚ) := (ℚ ∙ u₂).euclideanDual
    subspaceFSHeight L₁ = (1 / 2 : ℝ) * Real.log 6 + 1 / 2 ∧
      subspaceFSHeight L₂ = (1 / 2 : ℝ) * Real.log 3 + 1 / 2 ∧
      L₁ ⊓ L₂ = ℚ ∙ (![1, 2, 3] : Fin 3 → ℚ) ∧
      subspaceFSHeight (L₁ ⊓ L₂) = (1 / 2 : ℝ) * Real.log 14 ∧
      subspaceFSHeight (subspaceJoin L₁ L₂) = subspaceFSHeight L₁ + subspaceFSHeight L₂ + 7 / 6 ∧
      subspaceFSHeight (L₁ ⊓ L₂) <
        subspaceFSHeight L₁ + subspaceFSHeight L₂ + bezoutDimConst 2 := by
  intro u₁ u₂ L₁ L₂; let p : Fin 3 → ℚ := ![1, 2, 3]
  have hu₁ : u₁ ≠ 0 := fun h ↦ by simpa [u₁] using congrFun h 0
  have hu₂ : u₂ ≠ 0 := fun h ↦ by simpa [u₂] using congrFun h 0
  have hp : p ≠ 0 := fun h ↦ by simpa [p] using congrFun h 0
  have hinf : L₁ ⊓ L₂ = ℚ ∙ p :=
    rat_dual_inf_eq (by simp [dotProduct, Fin.sum_univ_three, u₁, p]; norm_num)
      (by simp [dotProduct, Fin.sum_univ_three, u₂, p]; norm_num) fun v h1 h2 ↦ by
      simp [dotProduct, Fin.sum_univ_three, u₁, u₂] at h1 h2
      refine ⟨v 0, ?_⟩; ext i; fin_cases i <;> simp [p] <;> linarith
  have hrk1 : Module.finrank ℚ L₁ = 2 := rat_dual_finrank_vec3 hu₁
  have hrk2 : Module.finrank ℚ L₂ = 2 := rat_dual_finrank_vec3 hu₂
  have hsup : L₁ ⊔ L₂ = ⊤ := Submodule.eq_top_of_finrank_eq (by
    have hdim := Submodule.finrank_sup_add_finrank_inf_eq L₁ L₂
    rw [hrk1, hrk2, hinf, finrank_span_singleton hp] at hdim
    rw [Module.finrank_fin_fun]; omega)
  exact ⟨rat_dual_fsHeight_vec3 hu₁ (by norm_num)
      (by simpa [u₁] using (rat_height2_vec3 1 (-2) 1 (by decide)).trans (by norm_num)),
    rat_dual_fsHeight_vec3 hu₂ (by norm_num)
      (by simpa [u₂] using (rat_height2_vec3 1 1 (-1) (by decide)).trans (by norm_num)), hinf,
    by rw [hinf, subspaceFSHeight_span_singleton hp, pointFSHeight_mk hp,
         show TauCeti.height2 p = Real.sqrt 14 from by
           simpa [p] using (rat_height2_vec3 1 2 3 (by decide)).trans (by norm_num),
         Real.log_sqrt (by norm_num)]; ring,
    by rw [subspaceFSHeight_subspaceJoin (by omega) (by omega), hrk1, hrk2,
         show 2 - 1 = 1 by rfl, (joinHeightConst_bounds 1 1).2.1],
    (subspaceFSHeight_inf_le_bezout hsup).2⟩

/-- **Ground Realization 2 (Line–Conic Intersection in $\mathbb{P}^2_{\mathbb{Q}}$ and
`ProjectiveArithChowRing 6` Realization)**: $L = V(x_0 - 2x_2)$ (via `subspaceCycle L`) and
conic $C = V(x_0^2 + x_1^2 - 5x_2^2)$ meet in $[2 : \pm 1 : 1]$ (exact `EffectiveProjectiveCycle`
of degree $2$ and height $\log 6$); modeling $C$ by cycle data $Z = \langle 1, 2, \log 6 \rangle$
realizes `HasDiagonalGreenDecomp` in `ProjectiveArithChowRing 6`. -/
theorem bezout_line_conic_P2_rat_and_chow :
    let xPlus : Fin 3 → ℚ := ![2, 1, 1]; let xMinus : Fin 3 → ℚ := ![2, -1, 1]
    have hxP : xPlus ≠ 0 := fun h ↦ by simpa [xPlus] using congrFun h 0
    have hxM : xMinus ≠ 0 := fun h ↦ by simpa [xMinus] using congrFun h 0
    let L : Submodule ℚ (Fin 3 → ℚ) := (ℚ ∙ (![1, 0, -2] : Fin 3 → ℚ)).euclideanDual
    let interCycle : EffectiveProjectiveCycle 2 :=
      (EffectiveProjectiveCycle.single 1 (pointCycle (Projectivization.mk ℚ xPlus hxP))).add
        (EffectiveProjectiveCycle.single 1 (pointCycle (Projectivization.mk ℚ xMinus hxM)))
    (xPlus 0 - 2 * xPlus 2 = 0 ∧ xPlus 0 ^ 2 + xPlus 1 ^ 2 - 5 * xPlus 2 ^ 2 = 0) ∧
      (xMinus 0 - 2 * xMinus 2 = 0 ∧ xMinus 0 ^ 2 + xMinus 1 ^ 2 - 5 * xMinus 2 ^ 2 = 0) ∧
      subspaceFSHeight L = (1 / 2 : ℝ) * Real.log 5 + 1 / 2 ∧
      interCycle.totalDeg = 2 ∧ interCycle.totalFSHeight = Real.log 6 ∧
      (∃ (J WΔ : ProjectiveArithChowRing 6) (α : TruncatedFormRing 6),
        let Y : ProjectiveCycle 2 := subspaceCycle L
        let Z : ProjectiveCycle 2 := ⟨1, 2, Real.log 6⟩
        let W : ProjectiveCycle 2 := ⟨0, 2, interCycle.totalFSHeight⟩
        HasDiagonalGreenDecomp (projectiveArithDeg 6 0) (projectiveChern 6)
          (truncatedComplexInt 6) (projectivePureArchClosed 6)
          Y Z W (TrivSqZeroExt.inl (truncatedHyperplane 6)) J WΔ α ∧
        W.fsHeight ≤ (Z.deg : ℝ) * Y.fsHeight + (Y.deg : ℝ) * Z.fsHeight +
          bezoutDimConst 2 * ((Y.deg * Z.deg : ℕ) : ℝ)) := by
  intro xPlus xMinus hxP hxM L interCycle
  have hu : (![1, 0, -2] : Fin 3 → ℚ) ≠ 0 := fun h ↦ by simpa using congrFun h 0
  have hL : subspaceFSHeight L = (1 / 2 : ℝ) * Real.log 5 + 1 / 2 :=
    rat_dual_fsHeight_vec3 hu (by norm_num)
      (by simpa using (rat_height2_vec3 1 0 (-2) (by decide)).trans (by norm_num))
  have hrkL : Module.finrank ℚ L = 2 := rat_dual_finrank_vec3 hu
  have hP : pointFSHeight (Projectivization.mk ℚ xPlus hxP) = (1 / 2 : ℝ) * Real.log 6 := by
    rw [pointFSHeight_mk hxP, show TauCeti.height2 xPlus = Real.sqrt 6 from by
      simpa [xPlus] using (rat_height2_vec3 2 1 1 (by decide)).trans (by norm_num),
      Real.log_sqrt (by norm_num)]; ring
  have hM : pointFSHeight (Projectivization.mk ℚ xMinus hxM) = (1 / 2 : ℝ) * Real.log 6 := by
    rw [pointFSHeight_mk hxM, show TauCeti.height2 xMinus = Real.sqrt 6 from by
      simpa [xMinus] using (rat_height2_vec3 2 (-1) 1 (by decide)).trans (by norm_num),
      Real.log_sqrt (by norm_num)]; ring
  have htot : interCycle.totalFSHeight = Real.log 6 := by
    simp [interCycle, EffectiveProjectiveCycle.add, EffectiveProjectiveCycle.single,
      EffectiveProjectiveCycle.totalFSHeight, pointCycle, hP, hM]; ring
  refine ⟨⟨by norm_num [xPlus], by norm_num [xPlus]⟩,
    ⟨by norm_num [xMinus], by norm_num [xMinus]⟩, hL,
    by simp [interCycle, EffectiveProjectiveCycle.add, EffectiveProjectiveCycle.single,
      EffectiveProjectiveCycle.totalDeg, pointCycle], htot, ?_⟩
  have hInst := isArithmeticChowRing_projective 6 0
  let Y : ProjectiveCycle 2 := subspaceCycle L
  let Z : ProjectiveCycle 2 := ⟨1, 2, Real.log 6⟩
  let W : ProjectiveCycle 2 := ⟨0, 2, interCycle.totalFSHeight⟩
  have hYdim : Y.dim = 1 := by simp [Y, subspaceCycle, hrkL]
  obtain ⟨J, WΔ, α, h1, h2, h3, h4, h5⟩ :=
    proj6_chow_green_eq 2 (joinCycle Y Z).fsHeight (diagCycle W).fsHeight
  have hG : HasDiagonalGreenDecomp (projectiveArithDeg 6 0) (projectiveChern 6)
      (truncatedComplexInt 6) (projectivePureArchClosed 6) Y Z W
      (TrivSqZeroExt.inl (truncatedHyperplane 6)) J WΔ α := by
    refine ⟨by simp [W, Z, hYdim], by simp [W, Y, Z, subspaceCycle],
      by simpa [Y, Z, subspaceCycle, hrkL] using h1,
      by simpa [Y, Z, subspaceCycle, hrkL] using h2, h3, h4, ?_⟩
    rw [h5]; dsimp only [joinCycle, diagCycle, Y, Z, W, subspaceCycle]
    rw [hrkL, show 2 - 1 = 1 by rfl, (joinHeightConst_bounds 1 1).2.1, hL, htot]; push_cast
    linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 5),
      Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]
  exact ⟨J, WΔ, α, hG, @arithBezout_dim_of_chowGreenDecomp _ _ _ _ _ _ 6 _ _ _ _ hInst
    2 Y Z W _ J WΔ α (by rw [hYdim]; decide) (by decide) (by rw [hYdim]; simp [Z]) hG⟩

/-- **Sharpness & Counterexample Suite**:
1. *Necessity of $c > 0$ for Weil heights*: $V(x_0 + x_1 + x_2)$ and $V(x_0 - x_1)$ in
   $\mathbb{P}^2_{\mathbb{Q}}$ have Weil heights $0$, yet meet at $[1 : 1 : -2]$ of height
   $\log 2 > 0$.
2. *Join-defect sharpness*: $[1 : 0], [0 : 1] \in \mathbb{P}^1_{\mathbb{Q}}$ have height $0$ and
   join height $1/2 = \delta(0, 0)$.
3. *Diagonal-shift sharpness*: $[1 : 0]$ has height $0$ and diagonal height $\frac{1}{2}\log 2$.
4. *Green-form positivity necessity*: dropping `0 ≤ complexInt (chern H ^ (W.dim + 1) * α)` in
   `ProjectiveArithChowRing 6` violates the Bézout bound for every $C \in \mathbb{R}$. -/
theorem bezout_sharpness_and_counterexamples :
    let w₁ : Fin 3 → ℚ := ![1, 1, 1]; let w₂ : Fin 3 → ℚ := ![1, -1, 0]
    let q : Fin 3 → ℚ := ![1, 1, -2]; let e₀ : Fin 2 → ℚ := ![1, 0]; let e₁ : Fin 2 → ℚ := ![0, 1]
    have he₀ : e₀ ≠ 0 := fun h ↦ by simpa [e₀] using congrFun h 0
    (Real.log (TauCeti.absoluteProjectiveTupleHeight w₁) = 0 ∧
      Real.log (TauCeti.absoluteProjectiveTupleHeight w₂) = 0 ∧
      (ℚ ∙ w₁).euclideanDual ⊓ (ℚ ∙ w₂).euclideanDual = ℚ ∙ q ∧
      Real.log (TauCeti.absoluteProjectiveTupleHeight q) = Real.log 2 ∧
      0 < Real.log (TauCeti.absoluteProjectiveTupleHeight q)) ∧
    (subspaceFSHeight (ℚ ∙ e₀) = 0 ∧ subspaceFSHeight (ℚ ∙ e₁) = 0 ∧
      subspaceFSHeight (subspaceJoin (ℚ ∙ e₀) (ℚ ∙ e₁)) = 1 / 2) ∧
    (pointFSHeight (Projectivization.mk ℚ e₀ he₀) = 0 ∧
      pointFSHeight (diagPoint (Projectivization.mk ℚ e₀ he₀)) = (1 / 2 : ℝ) * Real.log 2) ∧
    (∀ C : ℝ, ∃ (W : ProjectiveCycle 2) (J WΔ : ProjectiveArithChowRing 6)
        (α : TruncatedFormRing 6),
      let Y : ProjectiveCycle 2 := ⟨1, 1, 1 / 2⟩
      let Z : ProjectiveCycle 2 := ⟨1, 1, 1 / 2⟩
      let H : ProjectiveArithChowRing 6 := TrivSqZeroExt.inl (truncatedHyperplane 6)
      W.dim = 0 ∧ W.deg = 1 ∧
      truncatedComplexInt 6 (projectiveChern 6 J * projectiveChern 6 H ^ 3) = 1 ∧
      projectiveArithDeg 6 0 (J * H ^ 4) = (joinCycle Y Z).fsHeight ∧
      projectiveArithDeg 6 0 (WΔ * H ^ 1) = (diagCycle W).fsHeight ∧
      J * (H + constMetric (projectivePureArchClosed 6) ((1 / 2 : ℝ) * Real.log 2)) ^ 3 =
        WΔ + projectivePureArchClosed 6 α ∧
      (Z.deg : ℝ) * Y.fsHeight + (Y.deg : ℝ) * Z.fsHeight + C * ((Y.deg * Z.deg : ℕ) : ℝ) <
        W.fsHeight) := by
  intro w₁ w₂ q e₀ e₁ he₀
  have he₁ : e₁ ≠ 0 := fun h ↦ by simpa [e₁] using congrFun h 1
  have hrat_weil : ∀ (a b c : ℤ), Finset.univ.gcd (![a, b, c]) = 1 →
      TauCeti.absoluteProjectiveTupleHeight (![(a : ℚ), (b : ℚ), (c : ℚ)]) =
        ((max |a| (max |b| |c|) : ℤ) : ℝ) := fun a b c hgcd ↦ by
    rw [show (![(a : ℚ), (b : ℚ), (c : ℚ)]) = ((↑) : ℤ → ℚ) ∘ ![a, b, c] from
        funext fun i ↦ by fin_cases i <;> rfl,
      TauCeti.absoluteProjectiveTupleHeight_eq, Module.finrank_self, Nat.cast_one, inv_one,
      Real.rpow_one, Rat.mulHeight_eq_max_abs_of_gcd_eq_one hgcd]; congr 1
    exact le_antisymm (ciSup_le fun i ↦ by fin_cases i <;> simp)
      (max_le (Finite.le_ciSup_of_le (f := fun i : Fin 3 ↦ |![a, b, c] i|) 0 le_rfl)
        (max_le (Finite.le_ciSup_of_le (f := fun i : Fin 3 ↦ |![a, b, c] i|) 1 le_rfl)
          (Finite.le_ciSup_of_le (f := fun i : Fin 3 ↦ |![a, b, c] i|) 2 le_rfl)))
  have hqw : Real.log (TauCeti.absoluteProjectiveTupleHeight q) = Real.log 2 := by
    have h := hrat_weil 1 1 (-2) (by decide)
    change TauCeti.absoluteProjectiveTupleHeight q = _ at h; rw [h]; norm_num
  have hHe0 : TauCeti.height2 e₀ = 1 := by
    simpa [e₀] using (rat_height2_vec2 1 0 (by decide)).trans (by norm_num)
  have hfs0 : subspaceFSHeight (ℚ ∙ e₀) = 0 := by
    rw [subspaceFSHeight_span_singleton he₀, pointFSHeight_mk he₀, hHe0, Real.log_one]
  have hfs1 : subspaceFSHeight (ℚ ∙ e₁) = 0 := by
    rw [subspaceFSHeight_span_singleton he₁, pointFSHeight_mk he₁,
      show TauCeti.height2 e₁ = 1 from by
        simpa [e₁] using (rat_height2_vec2 0 1 (by decide)).trans (by norm_num), Real.log_one]
  have hpt0 : pointFSHeight (Projectivization.mk ℚ e₀ he₀) = 0 := by
    rw [pointFSHeight_mk he₀, hHe0, Real.log_one]
  refine ⟨⟨by have h := hrat_weil 1 1 1 (by decide)
              change TauCeti.absoluteProjectiveTupleHeight w₁ = _ at h; rw [h]; norm_num,
      by have h := hrat_weil 1 (-1) 0 (by decide)
         change TauCeti.absoluteProjectiveTupleHeight w₂ = _ at h; rw [h]; norm_num,
      rat_dual_inf_eq (by simp [dotProduct, Fin.sum_univ_three, w₁, q]; norm_num)
        (by simp [dotProduct, Fin.sum_univ_three, w₂, q]) fun v h1 h2 ↦ by
          simp [dotProduct, Fin.sum_univ_three, w₁, w₂] at h1 h2
          refine ⟨v 0, ?_⟩; ext i; fin_cases i <;> simp [q] <;> linarith,
      hqw, by rw [hqw]; exact Real.log_pos (by norm_num)⟩,
    ⟨hfs0, hfs1, by
      rw [subspaceFSHeight_subspaceJoin (by rw [finrank_span_singleton he₀])
        (by rw [finrank_span_singleton he₁]), hfs0, hfs1, finrank_span_singleton he₀,
        finrank_span_singleton he₁, Nat.sub_self, (joinHeightConst_bounds 0 0).1]; ring⟩,
    ⟨hpt0, by rw [pointFSHeight_diagPoint, hpt0, zero_add]⟩, fun C ↦ ?_⟩
  let Y : ProjectiveCycle 2 := ⟨1, 1, 1 / 2⟩; let Z : ProjectiveCycle 2 := ⟨1, 1, 1 / 2⟩
  let W : ProjectiveCycle 2 := ⟨0, 1, C + 2⟩
  obtain ⟨J, WΔ, α, h1, h2, h3, h4, _⟩ :=
    proj6_chow_green_eq 1 (joinCycle Y Z).fsHeight (diagCycle W).fsHeight
  exact ⟨W, J, WΔ, α, rfl, rfl, h1, h2, h3, h4, by dsimp [Y, Z, W]; norm_num; linarith⟩

end GroundRealizationsAndSharpness

end PaperLib.AlgebraicGeometry.Arithmetic.Arakelov
