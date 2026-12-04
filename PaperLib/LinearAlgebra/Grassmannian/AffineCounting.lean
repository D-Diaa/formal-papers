/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Field.ZMod
public import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomialBounds
public import PaperLib.LinearAlgebra.Grassmannian.Affine

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount

/-!
# Enumeration of Finite Linear and Affine Grassmannians, Transversality, and Coset Compressions

This module establishes exact and asymptotic counting results for finite linear and affine
Grassmannians over a finite division ring $K$ of cardinality $q = |K|$ and an $n$-dimensional
left $K$-vector space $V$ (with an affine space $P$ modeled on $V$). All results are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- Finiteness and exact Gaussian $q$-binomial cardinalities of $\mathrm{Gr}_K(k, V)$ and
  $\mathrm{Gr}^{\mathrm{aff}}_K(k, P)$, together with uniform two-sided exponential bounds
  $q^{k(n - k)} \le |\mathrm{Gr}_K(k, V)| \le C_q q^{k(n - k)} \le e^2 q^{k(n - k)}$ and
  $q^{(k + 1)(n - k)} \le |\mathrm{Gr}^{\mathrm{aff}}_K(k, P)| \le C_q q^{(k + 1)(n - k)} \le
  e^2 q^{(k + 1)(n - k)}$.
- Exact $\binom{n - r}{k - r}_q$ counts of $k$-dimensional linear subspaces containing a fixed
  $r$-dimensional subspace and of affine $k$-planes containing a fixed affine $r$-plane.
- Intrinsic direction characterization and exact enumeration of affine $k$-planes intersecting a
  fixed affine $l$-plane transversely in an $(l + k - n)$-plane (for $l + k \ge n$), yielding the
  uniform lower bound $q^{(k + 1)(n - k)}$.
- Two-sided cardinality bounds for the family of $(n - k)$-dimensional linear subspaces $U$ whose
  affine coset projection $\pi_U^*(W)$ on a fixed $m$-dimensional subspace $W \le V$ has size at
  most $q^l$:
  $q^{k(n - k) - (k - l)(m - l)} \le |\mathcal{C}| \le (n + 1) C_q^2
  q^{k(n - k) - (k - l)(m - l)}$.
- Concrete finite-field benchmark evaluations on $\mathbb{F}_2^2$ and $\mathbb{F}_2^3$.

## Main definitions

* `PaperLib.LinearAlgebra.AffineGrassmannian.equivSigmaDirection`: partitioning
  $\mathrm{Gr}^{\mathrm{aff}}_K(k, P)$ by its direction in $\mathrm{Gr}_K(k, V)$.
* `PaperLib.LinearAlgebra.AffineGrassmannian.equivFiberOverDirection`: canonical bijection
  between the fiber of affine $k$-planes with direction $U$ and the quotient vector space $V / U$.

## Main results

* `PaperLib.Grassmannian.instFinite`, `PaperLib.Grassmannian.natCard_eq_qBinom'`,
  `PaperLib.Grassmannian.pow_le_natCard`,
  `PaperLib.Grassmannian.natCard_le_qBinomConst_mul_pow`,
  `PaperLib.Grassmannian.natCard_le_exp_two_mul_pow`,
  `PaperLib.Grassmannian.natCard_contains_eq`.
* `PaperLib.LinearAlgebra.AffineGrassmannian.natCard_fiber_direction_eq`,
  `PaperLib.LinearAlgebra.AffineGrassmannian.natCard_eq_pow_mul_qBinom`,
  `PaperLib.LinearAlgebra.AffineGrassmannian.pow_le_natCard`,
  `PaperLib.LinearAlgebra.AffineGrassmannian.natCard_le_qBinomConst_mul_pow`,
  `PaperLib.LinearAlgebra.AffineGrassmannian.natCard_le_exp_two_mul_pow`,
  `PaperLib.LinearAlgebra.AffineGrassmannian.natCard_contains_eq`.
* `PaperLib.LinearAlgebra.AffineGrassmannian.isAffinePlane_inf_iff_finrank_inf_eq`,
  `PaperLib.LinearAlgebra.AffineGrassmannian.natCard_transverse_inf_eq`,
  `PaperLib.LinearAlgebra.AffineGrassmannian.pow_le_natCard_transverse_inf`.
* `PaperLib.Grassmannian.pow_le_natCard_cosetImage_le`,
  `PaperLib.Grassmannian.natCard_cosetImage_le_le_qBinomConst`,
  `PaperLib.Grassmannian.natCard_cosetImage_le_le`.
* `PaperLib.LinearAlgebra.AffineGrassmannian.natCard_zmod_two_fin_two_one`,
  `PaperLib.LinearAlgebra.AffineGrassmannian.natCard_transverse_zmod_two_fin_two`,
  `PaperLib.Grassmannian.natCard_cosetImage_zmod_two_fin_three`.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Vol. 1, Cambridge University Press, 1997,
  `doi:10.1017/cbo9780511805967`.
* M. Pankov, *Grassmannians of Classical Buildings*, World Scientific, 2010,
  `doi:10.1142/7844`.
* W. V. D. Hodge and D. Pedoe, *Methods of Algebraic Geometry*, Vol. 1, Cambridge University
  Press, 1994, `doi:10.1017/cbo9780511623875`.
-/

public section

namespace PaperLib

section InternalHelpers

private theorem qBinomConst_natCard_le_exp_two {K : Type*} [DivisionRing K] [Finite K] :
    qBinomConst (Nat.card K : ℝ) ≤ Real.exp 2 := by
  have hK2 : 2 ≤ Nat.card K := Finite.one_lt_card
  have hq : (1 : ℝ) < (Nat.card K : ℝ) := by exact_mod_cast (by omega : 1 < Nat.card K)
  have hq2 : (2 : ℝ) ≤ (Nat.card K : ℝ) := by exact_mod_cast hK2
  refine (qBinomConst_le_exp hq).trans (Real.exp_le_exp.mpr ?_)
  have hqm1 : 0 < (Nat.card K : ℝ) - 1 := by linarith
  rw [div_le_iff₀ (sq_pos_of_pos hqm1)]
  nlinarith

private lemma natCard_sigma_const {α : Type*} [Finite α] {β : α → Type*} [∀ a, Finite (β a)]
    (c : ℕ) (hc : ∀ a, Nat.card (β a) = c) :
    Nat.card (Σ a, β a) = Nat.card α * c := by
  classical
  have : Fintype α := Fintype.ofFinite _
  rw [Nat.card_sigma]
  simp [hc, Nat.card_eq_fintype_card]

end InternalHelpers

section LinearGrassmannianCounts

namespace Grassmannian

private def equivSubmoduleFinrank (K : Type*) [DivisionRing K] (k : ℕ) (V : Type*)
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] :
    Grassmannian K k V ≃ {U : Submodule K V // Module.finrank K U = k} where
  toFun U := ⟨U.submodule, U.finrank_submodule⟩
  invFun U := ⟨U.1, inferInstance, U.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

section FiniteVars

variable {K V : Type*} [DivisionRing K] [Finite K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V]

/-- Over a finite division ring $K$ and a finite-dimensional space $V$, `Grassmannian K k V` is
finite. -/
instance instFinite (k : ℕ) : Finite (Grassmannian K k V) := by
  have hV : Finite V := Module.finite_of_finite K
  exact Finite.of_injective (fun U : Grassmannian K k V ↦ (U : Set V)) SetLike.coe_injective

/-- Exact cardinality of the linear Grassmannian over a finite division ring $K$ of size
$q = |K|$: $|\mathrm{Gr}_K(k, V)| = \binom{\dim_K V}{k}_q$. -/
theorem natCard_eq_qBinom' (k : ℕ) :
    Nat.card (Grassmannian K k V) = qBinom (Nat.card K) (Module.finrank K V) k := by
  rw [Nat.card_congr (equivSubmoduleFinrank K k V), Submodule.natCard_finrank_eq]

/-- Uniform lower bound for the linear Grassmannian: for $k \le \dim_K V$,
$q^{k(\dim_K V - k)} \le |\mathrm{Gr}_K(k, V)|$ in $\mathbb{R}$. -/
theorem pow_le_natCard {k : ℕ} (hk : k ≤ Module.finrank K V) :
    (Nat.card K : ℝ) ^ (k * (Module.finrank K V - k)) ≤
      (Nat.card (Grassmannian K k V) : ℝ) := by
  rw [natCard_eq_qBinom']
  exact natCast_pow_mul_sub_le_qBinom Finite.one_lt_card hk

/-- Uniform $C_q$ upper bound for the linear Grassmannian: for $k \le \dim_K V$,
$|\mathrm{Gr}_K(k, V)| \le C_q\, q^{k(\dim_K V - k)}$. -/
theorem natCard_le_qBinomConst_mul_pow {k : ℕ} (hk : k ≤ Module.finrank K V) :
    (Nat.card (Grassmannian K k V) : ℝ) ≤
      qBinomConst (Nat.card K : ℝ) * (Nat.card K : ℝ) ^ (k * (Module.finrank K V - k)) := by
  rw [natCard_eq_qBinom']
  exact natCast_qBinom_le_qBinomConst_mul_pow Finite.one_lt_card hk

/-- Uniform $e^2$ upper bound for the linear Grassmannian over any finite division ring: for
$k \le \dim_K V$, $|\mathrm{Gr}_K(k, V)| \le e^2\, q^{k(\dim_K V - k)}$. -/
theorem natCard_le_exp_two_mul_pow {k : ℕ} (hk : k ≤ Module.finrank K V) :
    (Nat.card (Grassmannian K k V) : ℝ) ≤
      Real.exp 2 * (Nat.card K : ℝ) ^ (k * (Module.finrank K V - k)) := by
  refine (natCard_le_qBinomConst_mul_pow hk).trans ?_
  exact mul_le_mul_of_nonneg_right qBinomConst_natCard_le_exp_two (by positivity)

/-- For a fixed subspace $U \in \mathrm{Gr}_K(r, V)$ and $r \le k$, the number of $k$-dimensional
subspaces containing $U$ equals $\binom{\dim_K V - r}{k - r}_q$. -/
theorem natCard_contains_eq {r k : ℕ} (hrk : r ≤ k) (U : Grassmannian K r V) :
    Nat.card {B : Grassmannian K k V // U.submodule ≤ B.submodule} =
      qBinom (Nat.card K) (Module.finrank K V - r) (k - r) := by
  let e : {B : Grassmannian K k V // U.submodule ≤ B.submodule} ≃
      {b : Submodule K V //
        U.submodule ≤ b ∧ b ≤ (⊤ : Submodule K V) ∧
          Module.finrank K b = Module.finrank K U.submodule + (k - r)} :=
    { toFun := fun B ↦ ⟨B.1.submodule, B.2, le_top, by
        rw [B.1.finrank_submodule, U.finrank_submodule, Nat.add_sub_of_le hrk]⟩
      invFun := fun b ↦ ⟨⟨b.1, inferInstance, by
        rw [b.2.2.2, U.finrank_submodule, Nat.add_sub_of_le hrk]⟩, b.2.1⟩
      left_inv := fun ⟨B, _⟩ ↦ rfl
      right_inv := fun ⟨b, _⟩ ↦ rfl }
  rw [Nat.card_congr e, Submodule.natCard_le_and_le_and_finrank_eq le_top (k - r),
    finrank_top, U.finrank_submodule]

end FiniteVars

end Grassmannian

end LinearGrassmannianCounts

section AffineGrassmannianCounts

namespace LinearAlgebra.AffineGrassmannian

open _root_.LinearAlgebra
open _root_.LinearAlgebra.AffineGrassmannian

section Equivalences

variable {K V P : Type*} [DivisionRing K] {k : ℕ} [AddCommGroup V] [Module K V] [AddTorsor V P]

/-- Partitioning $\mathrm{Gr}^{\mathrm{aff}}_K(k, P)$ by its direction projection
$\mathrm{Gr}_K(k, V)$. -/
def equivSigmaDirection :
    AffineGrassmannian K k P ≃
      Σ U : Grassmannian K k V, {A : AffineGrassmannian K k P // A.direction = U} where
  toFun A := ⟨A.direction, A, rfl⟩
  invFun p := p.2.1
  left_inv _ := rfl
  right_inv := fun ⟨_, A, rfl⟩ ↦ rfl

/-- Evaluating `equivSigmaDirection` projects to `(A.direction, ⟨A, rfl⟩)`. -/
@[simp]
theorem equivSigmaDirection_apply (A : AffineGrassmannian K k P) :
    equivSigmaDirection A = ⟨A.direction, A, rfl⟩ := by
  rfl

/-- Evaluating the inverse of `equivSigmaDirection` extracts the underlying plane. -/
@[simp]
theorem equivSigmaDirection_symm_apply
    (p : Σ U : Grassmannian K k V, {A : AffineGrassmannian K k P // A.direction = U}) :
    equivSigmaDirection.symm p = p.2.1 := by
  rfl

/-- Given a basepoint $p_0 \in P$ and a direction $U \in \mathrm{Gr}_K(k, V)$, the fiber of affine
$k$-planes with direction $U$ is canonically in bijection with the quotient vector space
$V / U$. -/
noncomputable def equivFiberOverDirection (p₀ : P) (U : Grassmannian K k V) :
    {A : AffineGrassmannian K k P // A.direction = U} ≃ (V ⧸ U.submodule) where
  toFun A := Submodule.Quotient.mk (A.1.nonempty.some -ᵥ p₀)
  invFun := Quotient.lift (fun v ↦ ⟨mk' (v +ᵥ p₀) U, direction_mk' (v +ᵥ p₀) U⟩)
    fun v₁ v₂ h ↦ by
      apply Subtype.ext
      rw [mk'_eq_mk'_iff, vadd_vsub_vadd_cancel_right]
      exact (Submodule.quotientRel_def U.submodule).mp h
  left_inv A := by
    apply Subtype.ext
    change mk' ((A.1.nonempty.some -ᵥ p₀) +ᵥ p₀) U = A.1
    have hmk : mk' A.1.nonempty.some A.1.direction = A.1 :=
      mk'_direction A.1.nonempty.some_mem
    rw [A.2] at hmk
    rw [vsub_vadd]
    exact hmk
  right_inv q := by
    induction q using Submodule.Quotient.induction_on with
    | H v =>
      change Submodule.Quotient.mk (_ -ᵥ p₀) = Submodule.Quotient.mk v
      rw [Submodule.Quotient.eq]
      let B : AffineGrassmannian K k P := mk' (v +ᵥ p₀) U
      have hmem : B.nonempty.some ∈ B := B.nonempty.some_mem
      rw [mem_mk'_iff] at hmem
      have hvsub : (B.nonempty.some -ᵥ p₀ : V) - v = B.nonempty.some -ᵥ (v +ᵥ p₀) := by
        rw [vsub_vadd_eq_vsub_sub]
      change (B.nonempty.some -ᵥ p₀) - v ∈ U.submodule
      rw [hvsub]
      exact hmem

/-- Evaluating the inverse of `equivFiberOverDirection` at `Submodule.Quotient.mk v` yields
`mk' (v +ᵥ p₀) U`. -/
@[simp]
theorem equivFiberOverDirection_symm_mk (p₀ : P) (U : Grassmannian K k V) (v : V) :
    (equivFiberOverDirection p₀ U).symm (Submodule.Quotient.mk v) =
      ⟨mk' (v +ᵥ p₀) U, direction_mk' (v +ᵥ p₀) U⟩ := by
  rfl

end Equivalences

section FiberCount

variable {K V P : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [AddTorsor V P]

/-- For any direction $U \in \mathrm{Gr}_K(k, V)$, the number of affine $k$-planes in $P$ with
direction $U$ equals $q^{\dim_K V - k}$. -/
theorem natCard_fiber_direction_eq {k : ℕ} (U : Grassmannian K k V) :
    Nat.card {A : AffineGrassmannian K k P // A.direction = U} =
      Nat.card K ^ (Module.finrank K V - k) := by
  obtain ⟨p₀⟩ := (inferInstance : Nonempty P)
  rw [Nat.card_congr (equivFiberOverDirection p₀ U), Module.natCard_eq_pow_finrank (K := K),
    _root_.Grassmannian.finrank_quotientFiber]

end FiberCount

section FiniteCounts

variable {K V P : Type*} [DivisionRing K] [Finite K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [AddTorsor V P]

/-- Exact cardinality of the affine Grassmannian over a finite division ring $K$ of size
$q = |K|$: $|\mathrm{Gr}^{\mathrm{aff}}_K(k, P)| = q^{\dim_K V - k} \binom{\dim_K V}{k}_q$. -/
theorem natCard_eq_pow_mul_qBinom (k : ℕ) :
    Nat.card (AffineGrassmannian K k P) =
      Nat.card K ^ (Module.finrank K V - k) * qBinom (Nat.card K) (Module.finrank K V) k := by
  rw [Nat.card_congr (equivSigmaDirection (K := K) (k := k) (P := P)),
    natCard_sigma_const (Nat.card K ^ (Module.finrank K V - k)) natCard_fiber_direction_eq,
    PaperLib.Grassmannian.natCard_eq_qBinom', mul_comm]

/-- Uniform lower bound for the affine Grassmannian: for $k \le \dim_K V$,
$q^{(k + 1)(\dim_K V - k)} \le |\mathrm{Gr}^{\mathrm{aff}}_K(k, P)|$ in $\mathbb{R}$. -/
theorem pow_le_natCard {k : ℕ} (hk : k ≤ Module.finrank K V) :
    (Nat.card K : ℝ) ^ ((k + 1) * (Module.finrank K V - k)) ≤
      (Nat.card (AffineGrassmannian K k P) : ℝ) := by
  rw [natCard_eq_pow_mul_qBinom, Nat.cast_mul, Nat.cast_pow, add_mul, one_mul, pow_add,
    mul_comm ((Nat.card K : ℝ) ^ (k * _))]
  have h1 : (Nat.card K : ℝ) ^ (k * (Module.finrank K V - k)) ≤
      ((qBinom (Nat.card K) (Module.finrank K V) k : ℕ) : ℝ) :=
    natCast_pow_mul_sub_le_qBinom Finite.one_lt_card hk
  exact mul_le_mul_of_nonneg_left h1 (by positivity)

/-- Uniform $C_q$ upper bound for the affine Grassmannian: for $k \le \dim_K V$,
$|\mathrm{Gr}^{\mathrm{aff}}_K(k, P)| \le C_q\, q^{(k + 1)(\dim_K V - k)}$. -/
theorem natCard_le_qBinomConst_mul_pow {k : ℕ} (hk : k ≤ Module.finrank K V) :
    (Nat.card (AffineGrassmannian K k P) : ℝ) ≤
      qBinomConst (Nat.card K : ℝ) *
        (Nat.card K : ℝ) ^ ((k + 1) * (Module.finrank K V - k)) := by
  rw [natCard_eq_pow_mul_qBinom, Nat.cast_mul, Nat.cast_pow, add_mul, one_mul, pow_add]
  have h1 : ((qBinom (Nat.card K) (Module.finrank K V) k : ℕ) : ℝ) ≤
      qBinomConst (Nat.card K : ℝ) * (Nat.card K : ℝ) ^ (k * (Module.finrank K V - k)) :=
    natCast_qBinom_le_qBinomConst_mul_pow Finite.one_lt_card hk
  calc (Nat.card K : ℝ) ^ (Module.finrank K V - k) *
        ((qBinom (Nat.card K) (Module.finrank K V) k : ℕ) : ℝ)
      ≤ (Nat.card K : ℝ) ^ (Module.finrank K V - k) *
          (qBinomConst (Nat.card K : ℝ) * (Nat.card K : ℝ) ^ (k * (Module.finrank K V - k))) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = qBinomConst (Nat.card K : ℝ) *
          ((Nat.card K : ℝ) ^ (k * (Module.finrank K V - k)) *
            (Nat.card K : ℝ) ^ (Module.finrank K V - k)) := by ring

/-- Uniform $e^2$ upper bound for the affine Grassmannian over any finite division ring: for
$k \le \dim_K V$, $|\mathrm{Gr}^{\mathrm{aff}}_K(k, P)| \le e^2\, q^{(k + 1)(\dim_K V - k)}$. -/
theorem natCard_le_exp_two_mul_pow {k : ℕ} (hk : k ≤ Module.finrank K V) :
    (Nat.card (AffineGrassmannian K k P) : ℝ) ≤
      Real.exp 2 * (Nat.card K : ℝ) ^ ((k + 1) * (Module.finrank K V - k)) := by
  refine (natCard_le_qBinomConst_mul_pow hk).trans ?_
  exact mul_le_mul_of_nonneg_right qBinomConst_natCard_le_exp_two (by positivity)

/-- For a fixed affine $r$-plane $L \in \mathrm{Gr}^{\mathrm{aff}}_K(r, P)$ and $r \le k$, the
number of affine $k$-planes $B \in \mathrm{Gr}^{\mathrm{aff}}_K(k, P)$ containing $L$ equals
$\binom{\dim_K V - r}{k - r}_q$. -/
theorem natCard_contains_eq {r k : ℕ} (hrk : r ≤ k) (L : AffineGrassmannian K r P) :
    Nat.card {B : AffineGrassmannian K k P // L.subspace ≤ B.subspace} =
      qBinom (Nat.card K) (Module.finrank K V - r) (k - r) := by
  obtain ⟨p, hp⟩ := L.nonempty
  let e : {B : AffineGrassmannian K k P // L.subspace ≤ B.subspace} ≃
      {U : Grassmannian K k V // L.direction.submodule ≤ U.submodule} :=
    { toFun := fun ⟨B, hLB⟩ ↦ ⟨B.direction, AffineSubspace.direction_le hLB⟩
      invFun := fun ⟨U, hLU⟩ ↦ ⟨mk' p U, by
        intro q hq
        rw [mem_subspace_iff, mem_mk'_iff]
        exact hLU (AffineSubspace.vsub_mem_direction hq hp)⟩
      left_inv := fun ⟨B, hLB⟩ ↦ by
        apply Subtype.ext
        exact mk'_direction (hLB hp)
      right_inv := fun ⟨U, _⟩ ↦ by
        apply Subtype.ext
        exact direction_mk' p U }
  rw [Nat.card_congr e, PaperLib.Grassmannian.natCard_contains_eq hrk L.direction]

end FiniteCounts

section TransverseIntersections

variable {K V P : Type*} [DivisionRing K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddTorsor V P]

/-- For $W_0 \in \mathrm{Gr}^{\mathrm{aff}}_K(l, P)$ and $A \in \mathrm{Gr}^{\mathrm{aff}}_K(k, P)$
with $l + k \ge \dim_K V$, the intersection $A \cap W_0$ is an affine plane of dimension
$l + k - \dim_K V$ if and only if
$\dim_K(\overrightarrow{A} \cap \overrightarrow{W_0}) = l + k - \dim_K V$. -/
theorem isAffinePlane_inf_iff_finrank_inf_eq {k l : ℕ}
    (hlk : Module.finrank K V ≤ l + k)
    (W₀ : AffineGrassmannian K l P) (A : AffineGrassmannian K k P) :
    (A.subspace ⊓ W₀.subspace).IsAffinePlane (l + k - Module.finrank K V) ↔
      Module.finrank K ↥(A.direction.submodule ⊓ W₀.direction.submodule) =
        l + k - Module.finrank K V := by
  constructor
  · intro h
    obtain ⟨p, hpA, hpW⟩ := h.nonempty
    have hdir := AffineSubspace.direction_inf_of_mem hpA hpW
    rw [← h.finrank_direction, hdir]
    rfl
  · intro hfin
    have hsup_add :
        Module.finrank K ↥(A.direction.submodule ⊔ W₀.direction.submodule) +
          Module.finrank K ↥(A.direction.submodule ⊓ W₀.direction.submodule) =
          k + l := by
      have h := Submodule.finrank_sup_add_finrank_inf_eq
        A.direction.submodule W₀.direction.submodule
      rw [A.direction_submodule, A.finrank_direction, W₀.direction_submodule,
        W₀.finrank_direction] at h
      exact h
    have hsup_fin :
        Module.finrank K ↥(A.direction.submodule ⊔ W₀.direction.submodule) =
          Module.finrank K V := by omega
    have hsup_top : A.subspace.direction ⊔ W₀.subspace.direction = ⊤ :=
      Submodule.eq_top_of_finrank_eq hsup_fin
    have hne : ((A.subspace : Set P) ∩ W₀.subspace).Nonempty :=
      AffineSubspace.inter_nonempty_of_nonempty_of_sup_direction_eq_top
        A.nonempty W₀.nonempty hsup_top
    obtain ⟨p, hpA, hpW⟩ := hne
    refine ⟨⟨p, hpA, hpW⟩, inferInstance, ?_⟩
    rw [AffineSubspace.direction_inf_of_mem hpA hpW]
    exact hfin

variable [Finite K]

private def transverseSigmaEquiv {k l : ℕ} (hlk : Module.finrank K V ≤ l + k)
    (W₀ : AffineGrassmannian K l P) :
    {A : AffineGrassmannian K k P //
        (A.subspace ⊓ W₀.subspace).IsAffinePlane (l + k - Module.finrank K V)} ≃
      Σ U : {U : Submodule K V //
          Module.finrank K U = k ∧
            Module.finrank K ↥(U ⊓ W₀.direction.submodule) = l + k - Module.finrank K V},
        {A : AffineGrassmannian K k P // A.direction = ⟨U.1, inferInstance, U.2.1⟩} where
  toFun A :=
    ⟨⟨A.1.direction.submodule, A.1.finrank_direction,
        (isAffinePlane_inf_iff_finrank_inf_eq hlk W₀ A.1).mp A.2⟩,
      ⟨A.1, _root_.Grassmannian.ext rfl⟩⟩
  invFun p :=
    ⟨p.2.1, (isAffinePlane_inf_iff_finrank_inf_eq hlk W₀ p.2.1).mpr (by
      have hdir : p.2.1.direction.submodule = p.1.1 :=
        congr_arg _root_.Grassmannian.submodule p.2.2
      rw [hdir]
      exact p.1.2.2)⟩
  left_inv _ := rfl
  right_inv := fun ⟨⟨U, hUk, hUinf⟩, ⟨A, hA⟩⟩ ↦ by
    cases hA
    rfl

/-- Exact count of affine $k$-planes $A \in \mathrm{Gr}^{\mathrm{aff}}_K(k, P)$ intersecting a
fixed affine $l$-plane $W_0$ transversely in an $(l + k - n)$-plane (for $l, k \le n \le l + k$):
$q^{n - k} \binom{l}{l + k - n}_q q^{(n - k)(n - l)}$. -/
theorem natCard_transverse_inf_eq {k l : ℕ}
    (hk : k ≤ Module.finrank K V) (hl : l ≤ Module.finrank K V)
    (hlk : Module.finrank K V ≤ l + k) (W₀ : AffineGrassmannian K l P) :
    Nat.card {A : AffineGrassmannian K k P //
        (A.subspace ⊓ W₀.subspace).IsAffinePlane (l + k - Module.finrank K V)} =
      Nat.card K ^ (Module.finrank K V - k) *
        qBinom (Nat.card K) l (l + k - Module.finrank K V) *
        Nat.card K ^ ((Module.finrank K V - k) * (Module.finrank K V - l)) := by
  let n := Module.finrank K V
  let h := l + k - n
  have hhk : h ≤ k := by omega
  have : Finite {U : Submodule K V //
      Module.finrank K U = k ∧ Module.finrank K ↥(U ⊓ W₀.direction.submodule) = h} := by
    have hV : Finite V := Module.finite_of_finite K
    exact Finite.of_injective
      (fun U : {U : Submodule K V //
        Module.finrank K U = k ∧ Module.finrank K ↥(U ⊓ W₀.direction.submodule) = h} ↦
        (U.1 : Set V))
      (fun _ _ eq ↦ Subtype.ext (SetLike.coe_injective eq))
  have hsigma :
      Nat.card (Σ U : {U : Submodule K V //
          Module.finrank K U = k ∧
            Module.finrank K ↥(U ⊓ W₀.direction.submodule) = l + k - Module.finrank K V},
          {A : AffineGrassmannian K k P // A.direction = ⟨U.1, inferInstance, U.2.1⟩}) =
        Nat.card {U : Submodule K V //
          Module.finrank K U = k ∧
            Module.finrank K ↥(U ⊓ W₀.direction.submodule) = l + k - Module.finrank K V} *
          Nat.card K ^ (n - k) :=
    natCard_sigma_const (Nat.card K ^ (n - k))
      fun U ↦ natCard_fiber_direction_eq ⟨U.1, inferInstance, U.2.1⟩
  rw [Nat.card_congr (transverseSigmaEquiv hlk W₀), hsigma,
    Submodule.natCard_finrank_eq_and_finrank_inf_eq W₀.direction.submodule hhk,
    W₀.direction_submodule, W₀.finrank_direction]
  have hkh : k - h = n - l := by omega
  have hlh : l - h = n - k := by omega
  rw [hkh, hlh, qBinom_self, mul_one]
  ring

/-- Uniform transverse intersection lower bound: for $l, k \le n \le l + k$ and any
$W_0 \in \mathrm{Gr}^{\mathrm{aff}}_K(l, P)$, the number of affine $k$-planes meeting $W_0$
transversely in an $(l + k - n)$-plane is at least $q^{(k + 1)(n - k)}$. -/
theorem pow_le_natCard_transverse_inf {k l : ℕ}
    (hk : k ≤ Module.finrank K V) (hl : l ≤ Module.finrank K V)
    (hlk : Module.finrank K V ≤ l + k) (W₀ : AffineGrassmannian K l P) :
    (Nat.card K : ℝ) ^ ((k + 1) * (Module.finrank K V - k)) ≤
      (Nat.card {A : AffineGrassmannian K k P //
        (A.subspace ⊓ W₀.subspace).IsAffinePlane (l + k - Module.finrank K V)} : ℝ) := by
  rw [natCard_transverse_inf_eq hk hl hlk W₀, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_pow]
  have h1 : (Nat.card K : ℝ) ^ ((l + k - Module.finrank K V) * (Module.finrank K V - k)) ≤
      ((qBinom (Nat.card K) l (l + k - Module.finrank K V) : ℕ) : ℝ) := by
    have hle : l + k - Module.finrank K V ≤ l := by omega
    have hsub : l - (l + k - Module.finrank K V) = Module.finrank K V - k := by omega
    simpa [hsub] using natCast_pow_mul_sub_le_qBinom (q := Nat.card K) Finite.one_lt_card hle
  have hexp :
      (Module.finrank K V - k) +
        (l + k - Module.finrank K V) * (Module.finrank K V - k) +
        (Module.finrank K V - k) * (Module.finrank K V - l) =
      (k + 1) * (Module.finrank K V - k) := by
    zify [hk, hl, hlk]
    ring
  calc (Nat.card K : ℝ) ^ ((k + 1) * (Module.finrank K V - k))
      = (Nat.card K : ℝ) ^ (Module.finrank K V - k) *
          (Nat.card K : ℝ) ^ ((l + k - Module.finrank K V) * (Module.finrank K V - k)) *
          (Nat.card K : ℝ) ^ ((Module.finrank K V - k) * (Module.finrank K V - l)) := by
        rw [← hexp, pow_add, pow_add]
    _ ≤ (Nat.card K : ℝ) ^ (Module.finrank K V - k) *
          ((qBinom (Nat.card K) l (l + k - Module.finrank K V) : ℕ) : ℝ) *
          (Nat.card K : ℝ) ^ ((Module.finrank K V - k) * (Module.finrank K V - l)) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact mul_le_mul_of_nonneg_left h1 (by positivity)

end TransverseIntersections

end LinearAlgebra.AffineGrassmannian

end AffineGrassmannianCounts

section CosetCompressionCounting

namespace Grassmannian

open _root_.Grassmannian

variable {K V : Type*} [DivisionRing K] [Finite K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V]

private lemma coset_exponent_identity (n k m l : ℕ) (hlk : l ≤ k) (hlm : l ≤ m)
    (hmnk : m - l ≤ n - k) (hkn : k ≤ n) :
    (m - l) * l + (n - k - (m - l)) * k = k * (n - k) - (k - l) * (m - l) := by
  have h1 : (k - l) * (m - l) ≤ k * (n - k) := Nat.mul_le_mul (Nat.sub_le k l) hmnk
  zify [hlk, hlm, hmnk, hkn, h1]
  ring

private lemma coset_upper_exponent_le (n k m l j : ℕ) (hlk : l ≤ k) (hlm : l ≤ m)
    (hmlj : m - l ≤ j) (hjnk : j ≤ n - k) (hjm : j ≤ m) (hkn : k ≤ n) :
    j * (m - j) + (n - k - j) * k ≤ k * (n - k) - (k - l) * (m - l) := by
  have hmnk : m - l ≤ n - k := hmlj.trans hjnk
  have h1 : (k - l) * (m - l) ≤ k * (n - k) := Nat.mul_le_mul (Nat.sub_le k l) hmnk
  zify [hlk, hlm, hmlj, hjnk, hjm, hkn, h1]
  nlinarith [mul_nonneg (show 0 ≤ (j : ℤ) - (m - l) by omega)
    (show 0 ≤ ((k : ℤ) - l) + ((m : ℤ) - l) + ((j : ℤ) - (m - l)) by omega)]

private lemma coset_upper_hexp_eq (n k m j : ℕ) (hm : m ≤ n) (hk : k ≤ n)
    (hjm : j ≤ m) (hjnk : j ≤ n - k) (hnm : n - k - j ≤ n - m) :
    j * (m - j) + (n - k - j) * (n - m - (n - k - j)) + (m - j) * (n - k - j) =
      j * (m - j) + (n - k - j) * k := by
  zify [hm, hk, hjm, hjnk, hnm]
  ring

private lemma card_coset_intersection_slice_le (W : Submodule K V) {k l j : ℕ}
    (hk : k ≤ Module.finrank K V) (hlk : l ≤ k) (hlm : l ≤ Module.finrank K W)
    (hjml : Module.finrank K W - l ≤ j) :
    (Nat.card {U : Grassmannian K (Module.finrank K V - k) V //
        Module.finrank K ↥(U.submodule ⊓ W) = j} : ℝ) ≤
      qBinomConst (Nat.card K : ℝ) ^ 2 *
        (Nat.card K : ℝ) ^
          (k * (Module.finrank K V - k) - (k - l) * (Module.finrank K W - l)) := by
  let n := Module.finrank K V
  let m := Module.finrank K W
  have hm : m ≤ n := Submodule.finrank_le W
  by_cases hcond : j ≤ m ∧ j ≤ n - k
  · have hj_le_m : j ≤ m := hcond.1
    have hj_le_nk : j ≤ n - k := hcond.2
    let e_j : {U : Grassmannian K (n - k) V // Module.finrank K ↥(U.submodule ⊓ W) = j} ≃
        {b : Submodule K V //
          Module.finrank K b = n - k ∧ Module.finrank K ↥(b ⊓ W) = j} :=
      { toFun := fun ⟨U, hU⟩ ↦ ⟨U.submodule, U.finrank_submodule, hU⟩
        invFun := fun ⟨b, hb1, hb2⟩ ↦ ⟨⟨b, inferInstance, hb1⟩, hb2⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    rw [Nat.card_congr e_j, Submodule.natCard_finrank_eq_and_finrank_inf_eq W hj_le_nk,
      Nat.cast_mul, Nat.cast_mul, Nat.cast_pow]
    have hb1 : ((qBinom (Nat.card K) m j : ℕ) : ℝ) ≤
        qBinomConst (Nat.card K : ℝ) * (Nat.card K : ℝ) ^ (j * (m - j)) :=
      natCast_qBinom_le_qBinomConst_mul_pow Finite.one_lt_card hj_le_m
    have hb2 : ((qBinom (Nat.card K) (n - m) (n - k - j) : ℕ) : ℝ) ≤
        qBinomConst (Nat.card K : ℝ) *
          (Nat.card K : ℝ) ^ ((n - k - j) * (n - m - (n - k - j))) :=
      natCast_qBinom_le_qBinomConst_mul_pow Finite.one_lt_card (by omega)
    have hC_nonneg : 0 ≤ qBinomConst (Nat.card K : ℝ) :=
      (qBinomConst_pos (by exact_mod_cast (Finite.one_lt_card : 1 < Nat.card K))).le
    have hq_ge1 : (1 : ℝ) ≤ (Nat.card K : ℝ) := by
      exact_mod_cast (Nat.le_of_lt (Finite.one_lt_card : 1 < Nat.card K))
    have hexp_eq :
        j * (m - j) + (n - k - j) * (n - m - (n - k - j)) + (m - j) * (n - k - j) =
          j * (m - j) + (n - k - j) * k :=
      coset_upper_hexp_eq n k m j hm hk hj_le_m hj_le_nk (by omega)
    calc ((qBinom (Nat.card K) m j : ℕ) : ℝ) *
          ((qBinom (Nat.card K) (n - m) (n - k - j) : ℕ) : ℝ) *
          (Nat.card K : ℝ) ^ ((m - j) * (n - k - j))
        ≤ (qBinomConst (Nat.card K : ℝ) * (Nat.card K : ℝ) ^ (j * (m - j))) *
            (qBinomConst (Nat.card K : ℝ) *
              (Nat.card K : ℝ) ^ ((n - k - j) * (n - m - (n - k - j)))) *
            (Nat.card K : ℝ) ^ ((m - j) * (n - k - j)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact mul_le_mul hb1 hb2 (by positivity) (by positivity)
      _ = qBinomConst (Nat.card K : ℝ) ^ 2 *
            (Nat.card K : ℝ) ^ (j * (m - j) + (n - k - j) * k) := by
          rw [← hexp_eq, pow_add, pow_add]
          ring
      _ ≤ qBinomConst (Nat.card K : ℝ) ^ 2 *
            (Nat.card K : ℝ) ^ (k * (n - k) - (k - l) * (m - l)) := by
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          exact pow_le_pow_right₀ hq_ge1
            (coset_upper_exponent_le n k m l j hlk hlm hjml hj_le_nk hj_le_m hk)
  · have hempty :
        IsEmpty {U : Grassmannian K (n - k) V // Module.finrank K ↥(U.submodule ⊓ W) = j} := by
      refine ⟨fun ⟨U, hU⟩ ↦ ?_⟩
      have hU_m : Module.finrank K ↥(U.submodule ⊓ W) ≤ m := Submodule.finrank_mono inf_le_right
      have hU_nk : Module.finrank K ↥(U.submodule ⊓ W) ≤ n - k :=
        (Submodule.finrank_mono inf_le_left).trans_eq U.finrank_submodule
      omega
    rw [Nat.card_eq_zero.mpr (Or.inl hempty), Nat.cast_zero]
    positivity

/-- Lower bound for coset-compressing $(n - k)$-subspaces of a subspace $W \le V$ of dimension
$m$: when $k \le n$, $l \le k$, $l \le m$, and $m - l \le n - k$,
$q^{k(n - k) - (k - l)(m - l)} \le
|\{U \in \mathrm{Gr}_K(n - k, V) \mid |\pi_U^*(W)| \le q^l\}|$. -/
theorem pow_le_natCard_cosetImage_le (W : Submodule K V) {k l : ℕ}
    (hk : k ≤ Module.finrank K V) (hlk : l ≤ k)
    (hlm : l ≤ Module.finrank K W) (hmnk : Module.finrank K W - l ≤ Module.finrank K V - k) :
    (Nat.card K : ℝ) ^ (k * (Module.finrank K V - k) - (k - l) * (Module.finrank K W - l)) ≤
      (Nat.card {U : Grassmannian K (Module.finrank K V - k) V //
        (cosetImage U (W : Set V)).ncard ≤ Nat.card K ^ l} : ℝ) := by
  classical
  let n := Module.finrank K V
  let m := Module.finrank K W
  let j₀ := m - l
  -- Step 1: inject the prescribed-intersection slice `dim (U ∩ W) = m - l` into the family.
  have : Fintype {U : Grassmannian K (n - k) V //
      (cosetImage U (W : Set V)).ncard ≤ Nat.card K ^ l} := Fintype.ofFinite _
  have hinj :
      Function.Injective
        (fun U : {b : Submodule K V //
            Module.finrank K b = n - k ∧ Module.finrank K ↥(b ⊓ W) = j₀} ↦
          (⟨⟨U.1, inferInstance, U.2.1⟩,
            (ncard_cosetImage_submodule_le_iff ⟨U.1, inferInstance, U.2.1⟩ W l).mpr
              (by rw [inf_comm]; exact le_of_eq U.2.2.symm)⟩ :
            {U : Grassmannian K (n - k) V //
              (cosetImage U (W : Set V)).ncard ≤ Nat.card K ^ l})) := by
    intro a b h
    exact Subtype.ext (congr_arg (fun x ↦ x.1.submodule) h)
  have hcard_le :
      Nat.card {b : Submodule K V //
          Module.finrank K b = n - k ∧ Module.finrank K ↥(b ⊓ W) = j₀} ≤
        Nat.card {U : Grassmannian K (n - k) V //
          (cosetImage U (W : Set V)).ncard ≤ Nat.card K ^ l} :=
    Nat.card_le_card_of_injective _ hinj
  rw [Submodule.natCard_finrank_eq_and_finrank_inf_eq W hmnk] at hcard_le
  have hcast :
      ((qBinom (Nat.card K) m j₀ * qBinom (Nat.card K) (n - m) (n - k - j₀) *
          Nat.card K ^ ((m - j₀) * (n - k - j₀)) : ℕ) : ℝ) ≤
        (Nat.card {U : Grassmannian K (n - k) V //
          (cosetImage U (W : Set V)).ncard ≤ Nat.card K ^ l} : ℝ) := by
    exact_mod_cast hcard_le
  -- Step 2: apply Gaussian q-binomial lower bounds and collect exponents.
  have h1 : (Nat.card K : ℝ) ^ (j₀ * l) ≤ ((qBinom (Nat.card K) m j₀ : ℕ) : ℝ) := by
    have hm1 : j₀ ≤ m := Nat.sub_le m l
    have hm2 : m - j₀ = l := by omega
    simpa [hm2] using natCast_pow_mul_sub_le_qBinom (q := Nat.card K) Finite.one_lt_card hm1
  have h2 : (Nat.card K : ℝ) ^ ((n - k - j₀) * (k - l)) ≤
      ((qBinom (Nat.card K) (n - m) (n - k - j₀) : ℕ) : ℝ) := by
    have hm : m ≤ n := Submodule.finrank_le W
    have hnm1 : n - k - j₀ ≤ n - m := by omega
    have hnm2 : n - m - (n - k - j₀) = k - l := by omega
    simpa [hnm2] using natCast_pow_mul_sub_le_qBinom (q := Nat.card K) Finite.one_lt_card hnm1
  have hm_sub_j0 : m - j₀ = l := by omega
  have hexp1 :
      j₀ * l + (n - k - j₀) * (k - l) + l * (n - k - j₀) =
        j₀ * l + (n - k - j₀) * k := by
    zify [hlk]
    ring
  have hexp2 : j₀ * l + (n - k - j₀) * k = k * (n - k) - (k - l) * (m - l) :=
    coset_exponent_identity n k m l hlk hlm hmnk hk
  calc (Nat.card K : ℝ) ^ (k * (n - k) - (k - l) * (m - l))
      = (Nat.card K : ℝ) ^ (j₀ * l) * (Nat.card K : ℝ) ^ ((n - k - j₀) * (k - l)) *
          (Nat.card K : ℝ) ^ (l * (n - k - j₀)) := by
        rw [← hexp2, ← hexp1, pow_add, pow_add]
    _ ≤ ((qBinom (Nat.card K) m j₀ : ℕ) : ℝ) *
          ((qBinom (Nat.card K) (n - m) (n - k - j₀) : ℕ) : ℝ) *
          (Nat.card K : ℝ) ^ (l * (n - k - j₀)) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact mul_le_mul h1 h2 (by positivity) (by positivity)
    _ ≤ (Nat.card {U : Grassmannian K (n - k) V //
          (cosetImage U (W : Set V)).ncard ≤ Nat.card K ^ l} : ℝ) := by
        simpa [hm_sub_j0, Nat.cast_mul, Nat.cast_pow] using hcast

/-- Upper bound with Euler reciprocal constant $C_q^2$ for coset-compressing subspaces of a
submodule $W \le V$ of dimension $m$: when $k \le n$, $l \le k$, and $l \le m$,
$|\{U \in \mathrm{Gr}_K(n - k, V) \mid |\pi_U^*(W)| \le q^l\}| \le (n + 1) C_q^2
q^{k(n - k) - (k - l)(m - l)}$. -/
theorem natCard_cosetImage_le_le_qBinomConst (W : Submodule K V) {k l : ℕ}
    (hk : k ≤ Module.finrank K V) (hlk : l ≤ k) (hlm : l ≤ Module.finrank K W) :
    (Nat.card {U : Grassmannian K (Module.finrank K V - k) V //
        (cosetImage U (W : Set V)).ncard ≤ Nat.card K ^ l} : ℝ) ≤
      (Module.finrank K V + 1 : ℝ) * qBinomConst (Nat.card K : ℝ) ^ 2 *
        (Nat.card K : ℝ) ^
          (k * (Module.finrank K V - k) - (k - l) * (Module.finrank K W - l)) := by
  classical
  let n := Module.finrank K V
  let m := Module.finrank K W
  have : Fintype (Grassmannian K (n - k) V) := Fintype.ofFinite _
  -- Step 1: cover the compressing family by slices indexed by `j = dim (U ∩ W) ∈ [m - l, n]`.
  have hcard_eq :
      Nat.card {U : Grassmannian K (n - k) V //
          (cosetImage U (W : Set V)).ncard ≤ Nat.card K ^ l} =
        ((Finset.univ : Finset (Grassmannian K (n - k) V)).filter
          (fun U ↦ (cosetImage U (W : Set V)).ncard ≤ Nat.card K ^ l)).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hcard_eq]
  let part (j : ℕ) : Finset (Grassmannian K (n - k) V) :=
    (Finset.univ : Finset (Grassmannian K (n - k) V)).filter
      (fun U ↦ Module.finrank K ↥(U.submodule ⊓ W) = j)
  have hsub_union :
      ((Finset.univ : Finset (Grassmannian K (n - k) V)).filter
        (fun U ↦ (cosetImage U (W : Set V)).ncard ≤ Nat.card K ^ l)) ⊆
        (Finset.Icc (m - l) n).biUnion part := by
    intro U hU
    rw [Finset.mem_filter] at hU
    have hle : m - l ≤ Module.finrank K ↥(W ⊓ U.submodule) :=
      (ncard_cosetImage_submodule_le_iff U W l).mp hU.2
    rw [inf_comm] at hle
    have hjn : Module.finrank K ↥(U.submodule ⊓ W) ≤ n :=
      Submodule.finrank_le (U.submodule ⊓ W)
    rw [Finset.mem_biUnion]
    exact ⟨Module.finrank K ↥(U.submodule ⊓ W), Finset.mem_Icc.mpr ⟨hle, hjn⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  -- Step 2: bound each slice uniformly and sum over `j ∈ [m - l, n]`.
  have hpart_le : ∀ j ∈ Finset.Icc (m - l) n,
      ((part j).card : ℝ) ≤
        qBinomConst (Nat.card K : ℝ) ^ 2 *
          (Nat.card K : ℝ) ^ (k * (n - k) - (k - l) * (m - l)) := by
    intro j hj
    have hcard_j : (part j).card =
        Nat.card {U : Grassmannian K (n - k) V // Module.finrank K ↥(U.submodule ⊓ W) = j} := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [hcard_j]
    exact card_coset_intersection_slice_le W hk hlk hlm (Finset.mem_Icc.mp hj).1
  have hsum_cast :
      (((Finset.univ : Finset (Grassmannian K (n - k) V)).filter
          (fun U ↦ (cosetImage U (W : Set V)).ncard ≤ Nat.card K ^ l)).card : ℝ) ≤
        ∑ j ∈ Finset.Icc (m - l) n, ((part j).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub_union).trans Finset.card_biUnion_le
  have hIcc_card : ((Finset.Icc (m - l) n).card : ℝ) ≤ (n + 1 : ℝ) := by
    rw [Nat.card_Icc]
    have hle : n + 1 - (m - l) ≤ n + 1 := Nat.sub_le (n + 1) (m - l)
    exact_mod_cast hle
  calc (((Finset.univ : Finset (Grassmannian K (n - k) V)).filter
          (fun U ↦ (cosetImage U (W : Set V)).ncard ≤ Nat.card K ^ l)).card : ℝ)
      ≤ ∑ j ∈ Finset.Icc (m - l) n, ((part j).card : ℝ) := hsum_cast
    _ ≤ ∑ _j ∈ Finset.Icc (m - l) n,
          qBinomConst (Nat.card K : ℝ) ^ 2 *
            (Nat.card K : ℝ) ^ (k * (n - k) - (k - l) * (m - l)) :=
        Finset.sum_le_sum hpart_le
    _ = ((Finset.Icc (m - l) n).card : ℝ) *
          (qBinomConst (Nat.card K : ℝ) ^ 2 *
            (Nat.card K : ℝ) ^ (k * (n - k) - (k - l) * (m - l))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (n + 1 : ℝ) *
          (qBinomConst (Nat.card K : ℝ) ^ 2 *
            (Nat.card K : ℝ) ^ (k * (n - k) - (k - l) * (m - l))) :=
        mul_le_mul_of_nonneg_right hIcc_card (by positivity)
    _ = (n + 1 : ℝ) * qBinomConst (Nat.card K : ℝ) ^ 2 *
          (Nat.card K : ℝ) ^ (k * (n - k) - (k - l) * (m - l)) := by
        ring

/-- Uniform upper bound (with constant $(n + 1) e^4$ independent of $q$) for coset-compressing
subspaces of a submodule $W \le V$ of dimension $m$: when $k \le n$, $l \le k$, and $l \le m$,
$|\{U \in \mathrm{Gr}_K(n - k, V) \mid |\pi_U^*(W)| \le q^l\}| \le (n + 1) e^4
q^{k(n - k) - (k - l)(m - l)}$. -/
theorem natCard_cosetImage_le_le (W : Submodule K V) {k l : ℕ}
    (hk : k ≤ Module.finrank K V) (hlk : l ≤ k) (hlm : l ≤ Module.finrank K W) :
    (Nat.card {U : Grassmannian K (Module.finrank K V - k) V //
        (cosetImage U (W : Set V)).ncard ≤ Nat.card K ^ l} : ℝ) ≤
      (Module.finrank K V + 1 : ℝ) * Real.exp 2 ^ 2 *
        (Nat.card K : ℝ) ^
          (k * (Module.finrank K V - k) - (k - l) * (Module.finrank K W - l)) := by
  refine (natCard_cosetImage_le_le_qBinomConst W hk hlk hlm).trans ?_
  have hCpos : 0 ≤ qBinomConst (Nat.card K : ℝ) :=
    (qBinomConst_pos (by exact_mod_cast (Finite.one_lt_card : 1 < Nat.card K))).le
  have hsq : qBinomConst (Nat.card K : ℝ) ^ 2 ≤ Real.exp 2 ^ 2 :=
    pow_le_pow_left₀ hCpos qBinomConst_natCard_le_exp_two 2
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  exact mul_le_mul_of_nonneg_left hsq (by positivity)

end Grassmannian

end CosetCompressionCounting

section ConcreteEvaluations

open _root_.LinearAlgebra

/-- Over $\mathbb{F}_2$, the affine line Grassmannian
`AffineGrassmannian (ZMod 2) 1 (Fin 2 → ZMod 2)` has cardinality $6$. -/
theorem LinearAlgebra.AffineGrassmannian.natCard_zmod_two_fin_two_one :
    Nat.card (AffineGrassmannian (ZMod 2) 1 (Fin 2 → ZMod 2)) = 6 := by
  rw [PaperLib.LinearAlgebra.AffineGrassmannian.natCard_eq_pow_mul_qBinom,
    Nat.card_eq_fintype_card, ZMod.card, Module.finrank_fin_fun]
  decide

/-- Over $\mathbb{F}_2$, the number of affine lines in $\mathbb{F}_2^2$ intersecting a fixed
coordinate line transversely at a point equals $4$. -/
theorem LinearAlgebra.AffineGrassmannian.natCard_transverse_zmod_two_fin_two :
    Nat.card {A : AffineGrassmannian (ZMod 2) 1 (Fin 2 → ZMod 2) //
        (A.subspace ⊓
          (AffineGrassmannian.toAffineSubspace
            (⟨_, Submodule.isGrassmannianSubspace_span_single_fin_two (ZMod 2) 0⟩ :
              Grassmannian (ZMod 2) 1 (Fin 2 → ZMod 2))).subspace).IsAffinePlane
          (1 + 1 - Module.finrank (ZMod 2) (Fin 2 → ZMod 2))} = 4 := by
  rw [PaperLib.LinearAlgebra.AffineGrassmannian.natCard_transverse_inf_eq
      (by rw [Module.finrank_fin_fun]; decide)
      (by rw [Module.finrank_fin_fun]; decide)
      (by rw [Module.finrank_fin_fun]),
    Nat.card_eq_fintype_card, ZMod.card, Module.finrank_fin_fun]
  decide

/-- Over $\mathbb{F}_2$, for a $1$-dimensional subspace $W \le \mathbb{F}_2^3$, the number of
$2$-planes $U \in \mathrm{Gr}_{\mathbb{F}_2}(2, \mathbb{F}_2^3)$ compressing $W$ to a single
coset ($|\pi_U^*(W)| \le 1$) is at least $2$. -/
theorem Grassmannian.natCard_cosetImage_zmod_two_fin_three :
    (2 : ℝ) ≤
      (Nat.card {U : Grassmannian (ZMod 2) (Module.finrank (ZMod 2) (Fin 3 → ZMod 2) - 1)
          (Fin 3 → ZMod 2) //
        (_root_.Grassmannian.cosetImage U
          ((Submodule.span (ZMod 2) {(Pi.single 0 (1 : ZMod 2) : Fin 3 → ZMod 2)} :
            Submodule (ZMod 2) (Fin 3 → ZMod 2)) : Set (Fin 3 → ZMod 2))).ncard ≤
          Nat.card (ZMod 2) ^ 0} : ℝ) := by
  let W : Submodule (ZMod 2) (Fin 3 → ZMod 2) :=
    Submodule.span (ZMod 2) {(Pi.single 0 (1 : ZMod 2) : Fin 3 → ZMod 2)}
  have hW : Module.finrank (ZMod 2) W = 1 := by
    refine finrank_span_singleton ?_
    intro h
    exact (one_ne_zero : (1 : ZMod 2) ≠ 0) (by simpa using congr_fun h 0)
  have h := PaperLib.Grassmannian.pow_le_natCard_cosetImage_le W (k := 1) (l := 0)
    (by rw [Module.finrank_fin_fun]; decide) (by decide) (by omega)
    (by rw [Module.finrank_fin_fun, hW]; decide)
  refine le_trans ?_ h
  rw [Nat.card_eq_fintype_card, ZMod.card, Module.finrank_fin_fun, hW]
  norm_num

end ConcreteEvaluations

end PaperLib
