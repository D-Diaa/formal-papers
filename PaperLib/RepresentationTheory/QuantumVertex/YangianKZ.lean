/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Vertex.GradingRestricted
public import PaperLib.Algebra.QuantumGroup.EllipticDynamicalRMatrix.DYBE
public import PaperLib.Algebra.QuantumGroup.Yangian.Gl2
public import PaperLib.RepresentationTheory.Braid.InfinitesimalBraid
public import Mathlib.Algebra.Lie.InvariantForm
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.Tactic.FinCases

/-!
# Yangian $R$-Matrices, Knizhnik--Zamolodchikov Flatness, and Quantum KZ Compatibility

This module formalizes spectral-parameter Yang--Baxter equations, Yang's polynomial and rational
$R$-matrices on arbitrary modules, Jimbo's trigonometric $R$-matrix, the matrix RTT bridge to
$Y(\mathfrak{gl}_2)$, permutation and Lie-algebra split-Casimir realizations of
`InfinitesimalBraid.IsInfinitesimalBraid`, the ordinary Knizhnik--Zamolodchikov (KZ) connection as
the $A_0 = 0$ specialization of `InfinitesimalBraid.irregularKZConnection` with algebraic and
analytic zero-curvature on injective tuples, Frenkel--Reshetikhin $q$-KZ discrete flatness,
elliptic dynamical $q$-KZ compatibility from the dynamical Yang--Baxter equation, and Drinfeld
associator axioms. All results are proved unconditionally under standard Lean axioms.
-/

public section

open scoped BigOperators TensorProduct

namespace QuantumKZ

/-! ### 1. Tensor-Leg Embeddings, Spectral Yang--Baxter Equations, and Yangian RTT -/

section TensorLegs

/-- The tensor-factor flip endomorphism $P(v \otimes w) = w \otimes v$ on $V \otimes_R V$. -/
def swapEnd (R V : Type*) [CommRing R] [AddCommGroup V] [Module R V] :
    Module.End R (V ⊗[R] V) := (TensorProduct.comm R V V).toLinearMap

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- Defining formula for `swapEnd`. -/
theorem swapEnd_def : swapEnd R V = (TensorProduct.comm R V V).toLinearMap := by rfl

/-- Action of `swapEnd` on a pure tensor. -/
@[simp, grind =]
theorem swapEnd_tmul (v w : V) : swapEnd R V (v ⊗ₜ[R] w) = w ⊗ₜ[R] v := by rfl

/-- The flip operator is an involution: $P^2 = 1$. -/
@[simp]
theorem swapEnd_sq : swapEnd R V * swapEnd R V = 1 :=
  TensorProduct.ext' fun _ _ ↦ by simp [swapEnd_tmul]

private theorem triple_end_ext {A B : Module.End R (V ⊗[R] (V ⊗[R] V))}
    (h : ∀ u v w : V, A (u ⊗ₜ[R] (v ⊗ₜ[R] w)) = B (u ⊗ₜ[R] (v ⊗ₜ[R] w))) : A = B := by
  refine TensorProduct.ext' fun u t ↦ ?_
  induction t using TensorProduct.inductionOn with
  | tmul v w => exact h u v w
  | add _ _ hx hy => rw [TensorProduct.tmul_add, map_add, map_add, hx, hy]

/-- Algebra homomorphism embedding `Module.End R (V ⊗ V)` into legs $(1, 2)$ of
$V \otimes_R (V \otimes_R V)$. -/
def legEnd12 : Module.End R (V ⊗[R] V) →ₐ[R] Module.End R (V ⊗[R] (V ⊗[R] V)) where
  toFun f := (TensorProduct.assoc R V V V).toLinearMap ∘ₗ (TensorProduct.map f LinearMap.id) ∘ₗ
    (TensorProduct.assoc R V V V).symm.toLinearMap
  map_one' := triple_end_ext fun _ _ _ ↦ by simp
  map_mul' f g := triple_end_ext fun u v w ↦ by
    let α := TensorProduct.assoc R V V V
    change α (TensorProduct.map (f * g) LinearMap.id ((u ⊗ₜ[R] v) ⊗ₜ[R] w)) =
      α (TensorProduct.map f LinearMap.id (α.symm (α (TensorProduct.map g LinearMap.id
        ((u ⊗ₜ[R] v) ⊗ₜ[R] w)))))
    rw [α.symm_apply_apply]; simp only [TensorProduct.map_tmul, LinearMap.id_coe, id_eq]; rfl
  map_zero' := triple_end_ext fun _ _ _ ↦ by simp
  map_add' f g := triple_end_ext fun u v w ↦ by
    change (TensorProduct.assoc R V V V) (TensorProduct.map (f + g) LinearMap.id
      ((u ⊗ₜ[R] v) ⊗ₜ[R] w)) = _
    simp [TensorProduct.map_add_left]
  commutes' r := triple_end_ext fun u v w ↦ by
    change (TensorProduct.assoc R V V V) (TensorProduct.map (r • LinearMap.id) LinearMap.id
      ((u ⊗ₜ[R] v) ⊗ₜ[R] w)) = r • (u ⊗ₜ[R] (v ⊗ₜ[R] w))
    simp [TensorProduct.map_tmul, TensorProduct.smul_tmul']

/-- Action of `legEnd12` on a pure triple tensor. -/
theorem legEnd12_tmul (f : Module.End R (V ⊗[R] V)) (u v w : V) :
    legEnd12 f (u ⊗ₜ[R] (v ⊗ₜ[R] w)) =
      (TensorProduct.assoc R V V V) (TensorProduct.map f LinearMap.id ((u ⊗ₜ[R] v) ⊗ₜ[R] w)) := by
  rfl

/-- Action of `legEnd12 (swapEnd R V)` on a pure triple tensor. -/
@[simp, grind =]
theorem legEnd12_swap_tmul (u v w : V) :
    legEnd12 (swapEnd R V) (u ⊗ₜ[R] (v ⊗ₜ[R] w)) = v ⊗ₜ[R] (u ⊗ₜ[R] w) := by
  simp [legEnd12_tmul]

/-- Algebra homomorphism embedding `Module.End R (V ⊗ V)` into legs $(2, 3)$ of
$V \otimes_R (V \otimes_R V)$. -/
def legEnd23 : Module.End R (V ⊗[R] V) →ₐ[R] Module.End R (V ⊗[R] (V ⊗[R] V)) where
  toFun f := TensorProduct.map LinearMap.id f
  map_one' := TensorProduct.ext' fun _ _ ↦ by simp
  map_mul' _ _ := TensorProduct.ext' fun _ _ ↦ by simp [TensorProduct.map_tmul]
  map_zero' := TensorProduct.ext' fun _ _ ↦ by simp
  map_add' _ _ := TensorProduct.ext' fun _ _ ↦ by simp [TensorProduct.map_add_right]
  commutes' _ := TensorProduct.ext' fun _ _ ↦ by
    simp [Algebra.algebraMap_eq_smul_one, TensorProduct.map_tmul]

/-- Action of `legEnd23` on a pure triple tensor. -/
@[simp, grind =]
theorem legEnd23_tmul (f : Module.End R (V ⊗[R] V)) (u v w : V) :
    legEnd23 f (u ⊗ₜ[R] (v ⊗ₜ[R] w)) = u ⊗ₜ[R] f (v ⊗ₜ[R] w) := by rfl

/-- Action of `legEnd23 (swapEnd R V)` on a pure triple tensor. -/
theorem legEnd23_swap_tmul (u v w : V) :
    legEnd23 (swapEnd R V) (u ⊗ₜ[R] (v ⊗ₜ[R] w)) = u ⊗ₜ[R] (w ⊗ₜ[R] v) := by simp [legEnd23_tmul]

/-- Algebra homomorphism embedding `Module.End R (V ⊗ V)` into legs $(1, 3)$ of
$V \otimes_R (V \otimes_R V)$, defined by conjugating `legEnd23` by `legEnd12 (swapEnd R V)`. -/
def legEnd13 : Module.End R (V ⊗[R] V) →ₐ[R] Module.End R (V ⊗[R] (V ⊗[R] V)) where
  toFun f := legEnd12 (swapEnd R V) * legEnd23 f * legEnd12 (swapEnd R V)
  map_one' := by rw [map_one, mul_one, ← map_mul, swapEnd_sq, map_one]
  map_mul' f g := by
    have hsq : legEnd12 (swapEnd R V) * legEnd12 (swapEnd R V) = 1 := by
      rw [← map_mul, swapEnd_sq, map_one]
    rw [map_mul]; simp only [mul_assoc]
    rw [← mul_assoc (legEnd12 (swapEnd R V)) (legEnd12 (swapEnd R V)), hsq, one_mul]
  map_zero' := by simp
  map_add' _ _ := by simp [map_add, mul_add, add_mul]
  commutes' _ := by
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_mul_assoc,
      mul_one, ← map_mul, swapEnd_sq, map_one]

/-- Defining conjugation formula for `legEnd13`. -/
theorem legEnd13_def (f : Module.End R (V ⊗[R] V)) :
    legEnd13 f = legEnd12 (swapEnd R V) * legEnd23 f * legEnd12 (swapEnd R V) := by rfl

/-- Action of `legEnd13 (swapEnd R V)` on a pure triple tensor. -/
@[simp, grind =]
theorem legEnd13_swap_tmul (u v w : V) :
    legEnd13 (swapEnd R V) (u ⊗ₜ[R] (v ⊗ₜ[R] w)) = w ⊗ₜ[R] (v ⊗ₜ[R] u) := by simp [legEnd13_def]

/-- Artin braid relation $P_{12} P_{23} P_{12} = P_{23} P_{12} P_{23}$ for `swapEnd`. -/
theorem swapEnd_braid :
    legEnd12 (swapEnd R V) * legEnd23 (swapEnd R V) * legEnd12 (swapEnd R V) =
      legEnd23 (swapEnd R V) * legEnd12 (swapEnd R V) * legEnd23 (swapEnd R V) :=
  triple_end_ext fun _ _ _ ↦ by simp

/-- Additive spectral-parameter Yang--Baxter equation on a domain `D ⊆ R`. -/
def IsAdditiveYBE (D : Set R) (R_op : R → Module.End R (V ⊗[R] V)) : Prop :=
  ∀ u v : R, u ∈ D → v ∈ D → u - v ∈ D →
    legEnd12 (R_op (u - v)) * legEnd13 (R_op u) * legEnd23 (R_op v) =
      legEnd23 (R_op v) * legEnd13 (R_op u) * legEnd12 (R_op (u - v))

/-- Unfolding characterization of `IsAdditiveYBE`. -/
theorem isAdditiveYBE_iff (D : Set R) (R_op : R → Module.End R (V ⊗[R] V)) :
    IsAdditiveYBE D R_op ↔
      ∀ u v : R, u ∈ D → v ∈ D → u - v ∈ D →
        legEnd12 (R_op (u - v)) * legEnd13 (R_op u) * legEnd23 (R_op v) =
          legEnd23 (R_op v) * legEnd13 (R_op u) * legEnd12 (R_op (u - v)) := by rfl

/-- Yang's polynomial $R$-matrix $R(u) = u \cdot 1 + P$ on $V \otimes_R V$. -/
def yangRPoly (u : R) : Module.End R (V ⊗[R] V) :=
  u • (1 : Module.End R (V ⊗[R] V)) + swapEnd R V

/-- Defining formula for `yangRPoly`. -/
theorem yangRPoly_def (u : R) : yangRPoly (R := R) (V := V) u = u • 1 + swapEnd R V := by rfl

/-- Action of `yangRPoly` on a pure tensor. -/
@[simp, grind =]
theorem yangRPoly_tmul (u : R) (v w : V) :
    yangRPoly (R := R) (V := V) u (v ⊗ₜ[R] w) = u • (v ⊗ₜ[R] w) + w ⊗ₜ[R] v := by rfl

/-- Unitarity of Yang's polynomial $R$-matrix: $R(u) R(-u) = (1 - u^2) \cdot 1$. -/
theorem yangRPoly_unitarity (u : R) :
    yangRPoly (R := R) (V := V) u * yangRPoly (R := R) (V := V) (-u) =
      (1 - u ^ 2) • (1 : Module.End R (V ⊗[R] V)) := by
  rw [yangRPoly_def, yangRPoly_def, add_mul, mul_add, mul_add]
  simp only [smul_mul_assoc, mul_smul_comm, one_mul, mul_one, swapEnd_sq, smul_smul, sub_smul,
    one_smul]
  rw [show -u * u = -(u ^ 2) by ring, neg_smul, neg_smul]; abel

/-- Yang's polynomial $R$-matrix satisfies the additive spectral Yang--Baxter equation on all of
$R$ for every $R$-module $V$. -/
theorem yangRPoly_satisfies_YBE :
    IsAdditiveYBE (Set.univ : Set R) (yangRPoly (R := R) (V := V)) := by
  intro u v _ _ _
  set P12 := legEnd12 (swapEnd R V); set P13 := legEnd13 (swapEnd R V)
  set P23 := legEnd23 (swapEnd R V)
  have h1213 : P12 * P13 = P23 * P12 := triple_end_ext fun _ _ _ ↦ by simp [P12, P13, P23]
  have h1323 : P13 * P23 = P23 * P12 := triple_end_ext fun _ _ _ ↦ by simp [P12, P13, P23]
  have h1312 : P13 * P12 = P12 * P23 := triple_end_ext fun _ _ _ ↦ by simp [P12, P13, P23]
  have h2313 : P23 * P13 = P12 * P23 := triple_end_ext fun _ _ _ ↦ by simp [P12, P13, P23]
  have hbraid : P12 * (P23 * P12) = P23 * (P12 * P23) := by
    simpa [mul_assoc, P12, P23] using (swapEnd_braid (R := R) (V := V))
  simp only [yangRPoly_def, map_add, map_smul, map_one, add_mul, mul_add, smul_add,
    smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_smul, mul_assoc,
    show legEnd12 (swapEnd R V) = P12 from rfl, show legEnd13 (swapEnd R V) = P13 from rfl,
    show legEnd23 (swapEnd R V) = P23 from rfl, h1213, h1323, h1312, h2313, hbraid]
  have hquad : v • (P23 * P12) + (u - v) • (P23 * P12) + u • (P12 * P23) =
      (u - v) • (P12 * P23) + v • (P12 * P23) + u • (P23 * P12) := by
    rw [← add_smul, ← add_smul, show v + (u - v) = u by ring,
      show u - v + v = u by ring, add_comm]
  rw [show v * (u * (u - v)) = (u - v) * (u * v) by ring, show v * u = u * v by ring,
    show v * (u - v) = (u - v) * v by ring, show u * (u - v) = (u - v) * u by ring]
  calc _ = (((u - v) * (u * v)) • (1 : Module.End R (V ⊗[R] (V ⊗[R] V))) + (u * v) • P12 +
            ((u - v) * v) • P13 + ((u - v) * u) • P23 + P23 * (P12 * P23)) +
          (v • (P23 * P12) + (u - v) • (P23 * P12) + u • (P12 * P23)) := by abel
       _ = _ := by rw [hquad]; abel

end TensorLegs

section FieldYBE

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Multiplicative spectral-parameter Yang--Baxter equation on a domain `D ⊆ K`. -/
def IsMultiplicativeYBE (D : Set K) (R_op : K → Module.End K (V ⊗[K] V)) : Prop :=
  ∀ u v : K, u ∈ D → v ∈ D → v ≠ 0 → u / v ∈ D →
    legEnd12 (R_op (u / v)) * legEnd13 (R_op u) * legEnd23 (R_op v) =
      legEnd23 (R_op v) * legEnd13 (R_op u) * legEnd12 (R_op (u / v))

/-- Unfolding characterization of `IsMultiplicativeYBE`. -/
theorem isMultiplicativeYBE_iff (D : Set K) (R_op : K → Module.End K (V ⊗[K] V)) :
    IsMultiplicativeYBE D R_op ↔
      ∀ u v : K, u ∈ D → v ∈ D → v ≠ 0 → u / v ∈ D →
        legEnd12 (R_op (u / v)) * legEnd13 (R_op u) * legEnd23 (R_op v) =
          legEnd23 (R_op v) * legEnd13 (R_op u) * legEnd12 (R_op (u / v)) := by rfl

/-- Yang's normalized rational $R$-matrix $R(u) = 1 - u^{-1} P$ on $V \otimes_K V$. -/
def yangRMatrix (u : K) : Module.End K (V ⊗[K] V) :=
  (1 : Module.End K (V ⊗[K] V)) - u⁻¹ • swapEnd K V

/-- Defining formula for `yangRMatrix`. -/
theorem yangRMatrix_def (u : K) :
    yangRMatrix (K := K) (V := V) u = 1 - u⁻¹ • swapEnd K V := by rfl

/-- Action of `yangRMatrix` on a pure tensor. -/
@[simp, grind =]
theorem yangRMatrix_tmul (u : K) (v w : V) :
    yangRMatrix (K := K) (V := V) u (v ⊗ₜ[K] w) = v ⊗ₜ[K] w - u⁻¹ • (w ⊗ₜ[K] v) := by rfl

/-- Relation between `yangRMatrix` and `yangRPoly`: $R(u) = (-u^{-1}) \cdot R_{\mathrm{poly}}(-u)$
for $u \ne 0$. -/
theorem yangRMatrix_eq_smul_yangRPoly {u : K} (hu : u ≠ 0) :
    yangRMatrix (K := K) (V := V) u = (-u⁻¹) • yangRPoly (R := K) (V := V) (-u) := by
  rw [yangRMatrix_def, yangRPoly_def, smul_add, smul_smul,
    show (-u⁻¹) * (-u) = 1 by field_simp [hu], one_smul, neg_smul, sub_eq_add_neg]

/-- Unitarity of Yang's rational $R$-matrix: $R(u) R(-u) = (1 - u^{-2}) \cdot 1$ for $u \ne 0$. -/
theorem yangRMatrix_unitarity {u : K} (hu : u ≠ 0) :
    yangRMatrix (K := K) (V := V) u * yangRMatrix (K := K) (V := V) (-u) =
      (1 - (u⁻¹) ^ 2) • (1 : Module.End K (V ⊗[K] V)) := by
  have hpoly := yangRPoly_unitarity (R := K) (V := V) (-u)
  rw [neg_neg] at hpoly
  rw [yangRMatrix_eq_smul_yangRPoly hu, yangRMatrix_eq_smul_yangRPoly (neg_ne_zero.mpr hu),
    smul_mul_smul_comm, neg_neg, hpoly, smul_smul]
  congr 1; field_simp [hu]; ring

/-- Yang's rational $R$-matrix satisfies the additive spectral Yang--Baxter equation on
$\{u \in K \mid u \ne 0\}$ for every $K$-vector space $V$. -/
theorem yangRMatrix_satisfies_YBE :
    IsAdditiveYBE {u : K | u ≠ 0} (yangRMatrix (K := K) (V := V)) := by
  intro u v hu hv huv
  rw [yangRMatrix_eq_smul_yangRPoly huv, yangRMatrix_eq_smul_yangRPoly hu,
    yangRMatrix_eq_smul_yangRPoly hv]
  simp only [map_smul, smul_mul_assoc, mul_smul_comm, smul_smul]
  rw [show -(u - v) = (-u) - (-v) by ring,
    show (-v⁻¹) * ((-u⁻¹) * (-(u - v)⁻¹)) = (-(u - v)⁻¹) * ((-u⁻¹) * (-v⁻¹)) by ring]
  exact congrArg _ (yangRPoly_satisfies_YBE (-u) (-v) trivial trivial trivial)

end FieldYBE

section JimboRMatrix

open EllipticDynamicalRMatrix

variable {K : Type*} [Field K]

/-- Jimbo's trigonometric $U_q(\widehat{\mathfrak{sl}}_2)$ $R$-matrix on $K^2 \otimes K^2$ with
Boltzmann weights $a(u) = q u - q^{-1}$, $b(u) = u - 1$, $c_+(u) = (q - q^{-1}) u$, and
$c_-(u) = q - q^{-1}$. -/
def jimboRMatrix (q u : K) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) K :=
  Matrix.of fun p q' ↦
    if p = q' then if p.1 = p.2 then q * u - q⁻¹ else u - 1
    else if p = q'.swap then if p.1 = 0 then (q - q⁻¹) * u else q - q⁻¹
    else 0

/-- Defining formula for `jimboRMatrix`. -/
theorem jimboRMatrix_def (q u : K) :
    jimboRMatrix q u = Matrix.of fun p q' ↦
      if p = q' then if p.1 = p.2 then q * u - q⁻¹ else u - 1
      else if p = q'.swap then if p.1 = 0 then (q - q⁻¹) * u else q - q⁻¹
      else 0 := by rfl

/-- Entry evaluation of `jimboRMatrix`. -/
@[simp, grind =]
theorem jimboRMatrix_apply (q u : K) (p q' : Fin 2 × Fin 2) :
    jimboRMatrix q u p q' =
      if p = q' then if p.1 = p.2 then q * u - q⁻¹ else u - 1
      else if p = q'.swap then if p.1 = 0 then (q - q⁻¹) * u else q - q⁻¹
      else 0 := by rfl

/-- At $u = 1$, Jimbo's $R$-matrix reduces to $(q - q^{-1}) P$. -/
theorem jimboRMatrix_one (q : K) :
    jimboRMatrix q 1 = (q - q⁻¹) • (flipMatrix 2 : Matrix _ _ K) := by
  ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [jimboRMatrix_apply, flipMatrix_apply]

private theorem embed12_13_23_apply {N : ℕ}
    (A B C : Matrix (Fin N × Fin N) (Fin N × Fin N) K) (a b c d e f : Fin N) :
    (embed12 A * embed13 B * embed23 C) (a, b, c) (d, e, f) =
      ∑ x : Fin N, ∑ y : Fin N, ∑ z : Fin N,
        A (a, b) (x, y) * B (x, c) (d, z) * C (y, z) (e, f) := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, embed12_apply, embed13_apply, embed23_apply]
  rw [Finset.sum_eq_single d (fun _ _ h ↦ Finset.sum_eq_zero fun _ _ ↦
    Finset.sum_eq_zero fun _ _ ↦ by simp [h]) (by simp)]
  simp only [↓reduceIte, Finset.sum_mul, mul_ite, ite_mul, mul_zero, zero_mul,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ]
  exact (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm

private theorem embed23_13_12_apply {N : ℕ}
    (A B C : Matrix (Fin N × Fin N) (Fin N × Fin N) K) (a b c d e f : Fin N) :
    (embed23 C * embed13 B * embed12 A) (a, b, c) (d, e, f) =
      ∑ x : Fin N, ∑ y : Fin N, ∑ z : Fin N,
        C (b, c) (y, z) * B (a, z) (x, f) * A (x, y) (d, e) := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, embed12_apply, embed13_apply, embed23_apply]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Finset.sum_eq_single f (fun _ _ h ↦ by simp [h]) (by simp)]
  simp only [↓reduceIte, Finset.sum_mul, mul_ite, ite_mul, mul_zero, zero_mul,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ]

private theorem jimbo_weight {q u : K} {i j k l : Fin 2}
    (h : jimboRMatrix q u (i, j) (k, l) ≠ 0) : i.val + j.val = k.val + l.val := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [jimboRMatrix_apply] at h ⊢

/-- Jimbo's trigonometric $R$-matrix satisfies the multiplicative spectral Yang--Baxter equation
$R_{12}(u/v) R_{13}(u) R_{23}(v) = R_{23}(v) R_{13}(u) R_{12}(u/v)$ for $q \ne 0, v \ne 0$. -/
theorem jimboRMatrix_satisfies_YBE {q u v : K} (hq : q ≠ 0) (hv : v ≠ 0) :
    embed12 (jimboRMatrix q (u / v)) * embed13 (jimboRMatrix q u) * embed23 (jimboRMatrix q v) =
      embed23 (jimboRMatrix q v) * embed13 (jimboRMatrix q u) *
        embed12 (jimboRMatrix q (u / v)) := by
  ext ⟨a, b, c⟩ ⟨d, e, f⟩
  rw [embed12_13_23_apply, embed23_13_12_apply]
  by_cases hw : a.val + b.val + c.val = d.val + e.val + f.val
  · fin_cases a <;> fin_cases b <;> fin_cases c <;>
      fin_cases d <;> fin_cases e <;> fin_cases f <;>
      first
      | (exfalso; revert hw; decide)
      | (simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, jimboRMatrix_apply, Prod.mk.injEq,
           Prod.swap_prod_mk, Fin.sum_univ_two, zero_ne_one, one_ne_zero, ↓reduceIte, and_true,
           true_and, and_false, false_and, mul_ite, ite_mul, zero_mul, mul_zero, zero_add,
           add_zero, ite_self, Finset.sum_ite_eq', Finset.mem_univ, Finset.sum_ite_irrel,
           Finset.sum_const_zero]
         first | done | (field_simp [hq, hv]; done) | (field_simp [hq, hv]; ring))
  · have hzero : ∀ (f₁ f₂ f₃ : Fin 2 → Fin 2 → Fin 2 → K),
        (∀ x y z, f₁ x y z ≠ 0 → f₂ x y z ≠ 0 → f₃ x y z ≠ 0 → False) →
        ∑ x : Fin 2, ∑ y : Fin 2, ∑ z : Fin 2, f₁ x y z * f₂ x y z * f₃ x y z = 0 :=
      fun _ _ _ h ↦ Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y _ ↦
        Finset.sum_eq_zero fun z _ ↦ by_contra fun hne ↦
          h x y z (left_ne_zero_of_mul (left_ne_zero_of_mul hne))
            (right_ne_zero_of_mul (left_ne_zero_of_mul hne)) (right_ne_zero_of_mul hne)
    rw [hzero _ _ _ fun _ _ _ h1 h2 h3 ↦
        hw (by have := jimbo_weight h1; have := jimbo_weight h2; have := jimbo_weight h3; omega),
      hzero _ _ _ fun _ _ _ h1 h2 h3 ↦
        hw (by have := jimbo_weight h1; have := jimbo_weight h2; have := jimbo_weight h3; omega)]

end JimboRMatrix

section YangianRTT

open Yangian

/-- First-leg generator matrix $T_1^{(m)} = T^{(m)} \otimes I_2$ in $M_4(Y(\mathfrak{gl}_2))$. -/
def gl2T1 (m : ℕ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) YangianGl2 :=
  Matrix.of fun p q ↦ if p.2 = q.2 then tCoeff p.1 q.1 m else 0

/-- Second-leg generator matrix $T_2^{(m)} = I_2 \otimes T^{(m)}$ in $M_4(Y(\mathfrak{gl}_2))$. -/
def gl2T2 (m : ℕ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) YangianGl2 :=
  Matrix.of fun p q ↦ if p.1 = q.1 then tCoeff p.2 q.2 m else 0

/-- Tensor-flip matrix $P \in M_4(Y(\mathfrak{gl}_2))$ lifted from `flipMatrix 2`. -/
def gl2Flip : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) YangianGl2 :=
  (EllipticDynamicalRMatrix.flipMatrix (K := ℂ) 2).map (algebraMap ℂ YangianGl2)

/-- Entry evaluation of `gl2T1`. -/
@[simp, grind =]
theorem gl2T1_apply (m : ℕ) (p q : Fin 2 × Fin 2) :
    gl2T1 m p q = if p.2 = q.2 then tCoeff p.1 q.1 m else 0 := by rfl

/-- Entry evaluation of `gl2T2`. -/
@[simp, grind =]
theorem gl2T2_apply (m : ℕ) (p q : Fin 2 × Fin 2) :
    gl2T2 m p q = if p.1 = q.1 then tCoeff p.2 q.2 m else 0 := by rfl

/-- Entry evaluation of `gl2Flip`. -/
@[simp, grind =]
theorem gl2Flip_apply (p q : Fin 2 × Fin 2) : gl2Flip p q = if p = q.swap then 1 else 0 := by
  simp only [gl2Flip, Matrix.map_apply, EllipticDynamicalRMatrix.flipMatrix_apply]
  split_ifs <;> simp

/-- Product entry formula `(gl2T1 r * gl2T2 s) (i, k) (j, l) = t^{(r)}_{ij} t^{(s)}_{kl}`. -/
theorem gl2T1_mul_gl2T2_apply (r s : ℕ) (i k j l : Fin 2) :
    (gl2T1 r * gl2T2 s) (i, k) (j, l) = tCoeff i j r * tCoeff k l s := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, gl2T1_apply, gl2T2_apply,
    mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Product entry formula `(gl2T2 s * gl2T1 r) (i, k) (j, l) = t^{(s)}_{kl} t^{(r)}_{ij}`. -/
theorem gl2T2_mul_gl2T1_apply (r s : ℕ) (i k j l : Fin 2) :
    (gl2T2 s * gl2T1 r) (i, k) (j, l) = tCoeff k l s * tCoeff i j r := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, gl2T1_apply, gl2T2_apply,
    mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]

/-- Matrix RTT relation in `Yangian.YangianGl2`, expressing the coefficient-level identity
$R_{12}(u - v) T_1(u) T_2(v) = T_2(v) T_1(u) R_{12}(u - v)$ for $R(u) = u \cdot 1 + P$. -/
theorem yangianGl2_rtt_relation (r s : ℕ) :
    (gl2T1 (r + 1) * gl2T2 s - gl2T1 r * gl2T2 (s + 1)) + gl2Flip * (gl2T1 r * gl2T2 s) =
      (gl2T2 s * gl2T1 (r + 1) - gl2T2 (s + 1) * gl2T1 r) + (gl2T2 s * gl2T1 r) * gl2Flip := by
  have hL : ∀ (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) YangianGl2) p q,
      (gl2Flip * M) p q = M p.swap q := fun M p q ↦ by
    simp only [Matrix.mul_apply, gl2Flip_apply, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_eq_single p.swap (fun x _ hx ↦ by
      simp [show p ≠ x.swap from fun h ↦ hx (by rw [h, Prod.swap_swap])]) (by simp)]; simp
  have hR : ∀ (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) YangianGl2) p q,
      (M * gl2Flip) p q = M p q.swap := fun M p q ↦ by
    simp only [Matrix.mul_apply, gl2Flip_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ext ⟨i, k⟩ ⟨j, l⟩
  simp only [Matrix.add_apply, Matrix.sub_apply, hL, hR, gl2T1_mul_gl2T2_apply,
    gl2T2_mul_gl2T1_apply, Prod.swap_prod_mk]
  apply sub_eq_zero.mp
  calc _ = ((tCoeff i j (r + 1) * tCoeff k l s - tCoeff k l s * tCoeff i j (r + 1)) -
            (tCoeff i j r * tCoeff k l (s + 1) - tCoeff k l (s + 1) * tCoeff i j r)) -
          (tCoeff k j s * tCoeff i l r - tCoeff k j r * tCoeff i l s) := by abel
       _ = 0 := sub_eq_zero.mpr (tCoeff_rtt i j k l r s)

end YangianRTT

/-! ### 2. Infinitesimal Braid Realizations and Knizhnik--Zamolodchikov Flatness -/

section PermRealization

/-- Coordinate-transposition operator $P_{ij}$ on `(Fin n → α) → K`, equal to $0$ for $i = j$
and swapping coordinates $i, j$ for $i \ne j$. -/
def swapPairOp {K α : Type*} [CommRing K] {n : ℕ} (i j : Fin n) :
    Module.End K ((Fin n → α) → K) := if i = j then 0 else
  { toFun := fun f x ↦ f (x ∘ Equiv.swap i j)
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl }

/-- Evaluation of `swapPairOp` on the diagonal $i = j$. -/
@[simp, grind =]
theorem swapPairOp_self {K α : Type*} [CommRing K] {n : ℕ} (i : Fin n) :
    swapPairOp (K := K) (α := α) i i = 0 := by simp [swapPairOp]

/-- Evaluation of `swapPairOp` off the diagonal $i \ne j$. -/
@[simp, grind =]
theorem swapPairOp_apply_of_ne {K α : Type*} [CommRing K] {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (f : (Fin n → α) → K) (x : Fin n → α) :
    swapPairOp (K := K) (α := α) i j f x = f (x ∘ Equiv.swap i j) := by simp [swapPairOp, hij]

/-- Coordinate transposition operators satisfy `InfinitesimalBraid.IsInfinitesimalBraid`
unconditionally. -/
theorem isInfinitesimalBraid_swapPairOp {K α : Type*} [CommRing K] (n : ℕ) :
    InfinitesimalBraid.IsInfinitesimalBraid (swapPairOp (K := K) (α := α) (n := n)) where
  symm {i j} hij := by
    ext f x
    simp [swapPairOp_apply_of_ne hij, swapPairOp_apply_of_ne hij.symm, Equiv.swap_comm]
  commute_disjoint {i j k l} hij hik hil hjk hjl hkl := by
    ext f x; simp only [mul_apply_eq_comp, swapPairOp_apply_of_ne hij, swapPairOp_apply_of_ne hkl]
    congr 1; ext a; simp only [Function.comp_apply, Equiv.swap_apply_def]; split_ifs <;> simp_all
  commute_add {i j k} hij hik hjk := by
    have hconj : ∀ {a b c : Fin n}, a ≠ b → a ≠ c → b ≠ c →
        swapPairOp (K := K) (α := α) a b * swapPairOp a c = swapPairOp b c * swapPairOp a b :=
      fun {a b c} hab hac hbc ↦ by
        ext f x; simp only [mul_apply_eq_comp, swapPairOp_apply_of_ne hab,
          swapPairOp_apply_of_ne hac, swapPairOp_apply_of_ne hbc]
        congr 1; ext d
        simp only [Function.comp_apply, Equiv.swap_apply_def]; split_ifs <;> simp_all
    have hsym : ∀ {a b : Fin n}, a ≠ b →
        swapPairOp (K := K) (α := α) a b = swapPairOp b a := fun {a b} hab ↦ by
      ext f x; simp [swapPairOp_apply_of_ne hab, swapPairOp_apply_of_ne hab.symm, Equiv.swap_comm]
    have h1 : swapPairOp (K := K) (α := α) i j * swapPairOp i k =
        swapPairOp i k * swapPairOp j k := by
      rw [hsym hik, ← hconj hik.symm hjk.symm hij, ← hsym hjk, ← hsym hik]
    have h2 : swapPairOp (K := K) (α := α) j k * swapPairOp i k =
        swapPairOp i k * swapPairOp i j := by
      rw [hsym hjk, ← hconj hik hij hjk.symm]
    change (swapPairOp (K := K) (α := α) i j + swapPairOp j k) * swapPairOp i k =
      swapPairOp i k * (swapPairOp i j + swapPairOp j k)
    rw [add_mul, mul_add, h1, h2, add_comm]

end PermRealization

section SplitCasimir

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K L M : Type*} [Field K] [LieRing L] [LieAlgebra K L] [Module.Finite K L]
variable [AddCommGroup M] [Module K M]

/-- Split Casimir tensor $\Omega_{ij} = \sum_a \rho_i(b_a) \rho_j(b^a)$ for a family of Lie
representations $\rho_1, \dots, \rho_n : L \to \mathfrak{gl}(M)$ and a nondegenerate bilinear
form $B$ on $L$, defined basis-independently via `LinearMap.BilinForm.dualContraction`. -/
noncomputable def splitCasimir {n : ℕ} (B : LinearMap.BilinForm K L) (hB : B.Nondegenerate)
    (ρ : Fin n → L →ₗ⁅K⁆ Module.End K M) (i j : Fin n) : Module.End K M :=
  if i = j then 0 else B.dualContraction hB
    ((LinearMap.mul K (Module.End K M) ∘ₗ (ρ i).toLinearMap).compl₂ (ρ j).toLinearMap)

/-- Vanishing diagonal of `splitCasimir`. -/
@[simp, grind =]
theorem splitCasimir_self {n : ℕ} (B : LinearMap.BilinForm K L) (hB : B.Nondegenerate)
    (ρ : Fin n → L →ₗ⁅K⁆ Module.End K M) (i : Fin n) :
    splitCasimir B hB ρ i i = 0 := by simp [splitCasimir]

/-- Basis expansion of `splitCasimir` off the diagonal for any finite basis `b` of `L`. -/
theorem splitCasimir_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (B : LinearMap.BilinForm K L) (hB : B.Nondegenerate)
    (ρ : Fin n → L →ₗ⁅K⁆ Module.End K M) (b : Module.Basis ι K L) {i j : Fin n} (hij : i ≠ j) :
    splitCasimir B hB ρ i j = ∑ a : ι, ρ i (b a) * ρ j (B.dualBasis hB b a) := by
  simp only [splitCasimir, hij, ↓reduceIte]; rw [B.dualContraction_eq_sum hB _ b]; rfl

omit [Module.Finite K L] in
private theorem dualBasis_dualBasis_eq {d : ℕ}
    (B : LinearMap.BilinForm K L) (hB : B.Nondegenerate) (hsymm : B.IsSymm)
    (b : Module.Basis (Fin d) K L) (a : Fin d) : B.dualBasis hB (B.dualBasis hB b) a = b a := by
  refine sub_eq_zero.mp (hB.1 _ fun y ↦ ?_)
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero]
  have hexp : ∀ v : L, B v y = ∑ c, (B.dualBasis hB b).repr y c * B v (B.dualBasis hB b c) :=
    fun v ↦ by
      conv_lhs => rw [← (B.dualBasis hB b).sum_repr y]
      simp only [map_sum, map_smul, smul_eq_mul]
  rw [hexp, hexp]; refine Finset.sum_congr rfl fun c _ ↦ ?_
  by_cases hac : a = c
  · subst hac; rw [B.apply_dualBasis_left_self hB _ a, B.apply_dualBasis_right_self hB hsymm b a]
  · rw [B.apply_dualBasis_left_of_ne hB _ hac, B.apply_dualBasis_right_of_ne hB hsymm b hac]

/-- Diagonal invariance of the split Casimir: $[\Omega_{ij}, \rho_i(x) + \rho_j(x)] = 0$. -/
theorem splitCasimir_commute_diag {n : ℕ}
    (B : LinearMap.BilinForm K L) (hB : B.Nondegenerate) (hinv : B.lieInvariant L)
    (ρ : Fin n → L →ₗ⁅K⁆ Module.End K M)
    (hcomm : ∀ i j, i ≠ j → ∀ x y : L, Commute (ρ i x) (ρ j y))
    {i j : Fin n} (hij : i ≠ j) (x : L) :
    Commute (splitCasimir B hB ρ i j) (ρ i x + ρ j x) := by
  let b := Module.finBasis K L; let adx : L →ₗ[K] L := LieAlgebra.ad K L x
  let negAdx : L →ₗ[K] L := -adx
  have hadj : LinearMap.IsAdjointPair B B negAdx adx := fun u v ↦ by
    simp only [negAdx, adx, LinearMap.neg_apply, LieAlgebra.ad_apply, map_neg]
    linear_combination -(hinv x u v)
  have hdual := B.dualContraction_of_isAdjointPair hB
    ((LinearMap.mul K (Module.End K M) ∘ₗ (ρ i).toLinearMap).compl₂ (ρ j).toLinearMap) hadj
  rw [B.dualContraction_eq_sum hB _ b, B.dualContraction_eq_sum hB _ b] at hdual
  simp only [negAdx, adx, LinearMap.compl₂_apply, LinearMap.comp_apply, LinearMap.mul_apply',
    LieHom.coe_toLinearMap, LinearMap.neg_apply, LieAlgebra.ad_apply, map_neg,
    Finset.sum_neg_distrib] at hdual
  refine (sub_eq_zero.mp ?_).symm
  rw [splitCasimir_eq_sum B hB ρ b hij, add_mul, mul_add]
  set S := ∑ a, ρ i (b a) * ρ j (B.dualBasis hB b a)
  have hcomm_sum : (ρ i x * S + ρ j x * S) - (S * ρ i x + S * ρ j x) =
      (∑ a, ρ i ⁅x, b a⁆ * ρ j (B.dualBasis hB b a)) +
        (∑ a, ρ i (b a) * ρ j ⁅x, B.dualBasis hB b a⁆) := by
    simp only [S, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp only [LieHom.map_lie, Ring.lie_def, sub_mul, mul_sub, mul_assoc]
    rw [← (hcomm i j hij x (B.dualBasis hB b a)).eq, ← mul_assoc (ρ j x),
      ← (hcomm i j hij (b a) x).eq]; simp only [mul_assoc]; abel
  rw [hcomm_sum, hdual, neg_add_cancel]

/-- For any finite-dimensional Lie algebra $L$ with a nondegenerate symmetric invariant bilinear
form $B$ and $n$ pairwise commuting Lie representations $\rho_1, \dots, \rho_n$, the split
Casimir operators satisfy `InfinitesimalBraid.IsInfinitesimalBraid` unconditionally. -/
theorem isInfinitesimalBraid_splitCasimir {n : ℕ}
    (B : LinearMap.BilinForm K L) (hB : B.Nondegenerate) (hsymm : B.IsSymm)
    (hinv : B.lieInvariant L) (ρ : Fin n → L →ₗ⁅K⁆ Module.End K M)
    (hcomm : ∀ i j, i ≠ j → ∀ x y : L, Commute (ρ i x) (ρ j y)) :
    InfinitesimalBraid.IsInfinitesimalBraid (splitCasimir B hB ρ) where
  symm {i j} hij := by
    let b := Module.finBasis K L
    rw [splitCasimir_eq_sum B hB ρ b hij,
      splitCasimir_eq_sum B hB ρ (B.dualBasis hB b) hij.symm]
    exact Finset.sum_congr rfl fun a _ ↦ by
      rw [dualBasis_dualBasis_eq B hB hsymm b a]; exact (hcomm i j hij _ _).eq
  commute_disjoint {i j k l} hij hik hil hjk hjl hkl := by
    let b := Module.finBasis K L
    rw [splitCasimir_eq_sum B hB ρ b hij, splitCasimir_eq_sum B hB ρ b hkl]
    exact Commute.sum_left _ _ _ fun _ _ ↦ Commute.sum_right _ _ _ fun _ _ ↦
      ((hcomm i k hik _ _).mul_right (hcomm i l hil _ _)).mul_left
        ((hcomm j k hjk _ _).mul_right (hcomm j l hjl _ _))
  commute_add {i j k} hij hik hjk := by
    let b := Module.finBasis K L
    have hsymm_jk : splitCasimir B hB ρ j k = splitCasimir B hB ρ k j := by
      rw [splitCasimir_eq_sum B hB ρ b hjk,
        splitCasimir_eq_sum B hB ρ (B.dualBasis hB b) hjk.symm]
      exact Finset.sum_congr rfl fun a _ ↦ by
        rw [dualBasis_dualBasis_eq B hB hsymm b a]; exact (hcomm j k hjk _ _).eq
    rw [hsymm_jk, splitCasimir_eq_sum B hB ρ b hij, splitCasimir_eq_sum B hB ρ b hjk.symm,
      ← Finset.sum_add_distrib]
    refine Commute.sum_left _ _ _ fun a _ ↦ ?_
    rw [← add_mul]
    refine Commute.mul_left (splitCasimir_commute_diag B hB hinv ρ hcomm hik (b a)).symm ?_
    rw [splitCasimir_eq_sum B hB ρ b hik]
    exact Commute.sum_right _ _ _ fun _ _ ↦
      (hcomm j i hij.symm _ _).mul_right (hcomm j k hjk _ _)

end SplitCasimir

section KZConnection

section AlgebraicKZ

variable {ι K M : Type*} [Fintype ι] [DecidableEq ι] [Field K] [Ring M] [Algebra K M]

/-- The Knizhnik--Zamolodchikov (KZ) connection form
$A_i(z) = \kappa^{-1} \sum_{j \ne i} (z_i - z_j)^{-1} \Omega_{ij}$, defined as the
$A_0 = 0$ specialization of `InfinitesimalBraid.irregularKZConnection` with level scaling
$\kappa^{-1}$. -/
def kzConnection (κ : K) (Ω : ι → ι → M) (z : ι → K) (i : ι) : M :=
  InfinitesimalBraid.irregularKZConnection (0 : ι → M) (fun a b ↦ κ⁻¹ • Ω a b) z i

/-- Definitional bridge from `kzConnection` to `InfinitesimalBraid.irregularKZConnection`. -/
theorem kzConnection_eq_irregularKZConnection (κ : K) (Ω : ι → ι → M) (z : ι → K) (i : ι) :
    kzConnection κ Ω z i =
      InfinitesimalBraid.irregularKZConnection (0 : ι → M) (fun a b ↦ κ⁻¹ • Ω a b) z i := by
  rfl

/-- Explicit sum formula for `kzConnection`. -/
theorem kzConnection_def (κ : K) (Ω : ι → ι → M) (z : ι → K) (i : ι) :
    kzConnection κ Ω z i = κ⁻¹ • ∑ j ∈ Finset.univ.erase i, (z i - z j)⁻¹ • Ω i j := by
  simp [kzConnection, InfinitesimalBraid.irregularKZConnection_zero_irregular,
    Finset.smul_sum, smul_smul, mul_comm]

/-- Algebraic flatness of the Knizhnik--Zamolodchikov connection: for any infinitesimal braid
family $\Omega$ and injective $z : \iota \to K$, $[A_i(z), A_j(z)] = 0$. -/
theorem kzConnection_commute {Ω : ι → ι → M} (h : InfinitesimalBraid.IsInfinitesimalBraid Ω)
    (κ : K) {z : ι → K} (hz : Function.Injective z) (i j : ι) :
    Commute (kzConnection κ Ω z i) (kzConnection κ Ω z j) :=
  InfinitesimalBraid.commute_irregularKZConnection
    (InfinitesimalBraid.IsIrregularKZ.of_zero_irregular (h.smul κ⁻¹)) hz i j

end AlgebraicKZ

section AnalyticKZ

variable {ι 𝕜 M : Type*} [Fintype ι] [DecidableEq ι]
  [NontriviallyNormedField 𝕜] [NormedRing M] [NormedAlgebra 𝕜 M]

/-- Coordinate partial derivative of the KZ connection on the configuration space of injective
tuples: $\partial_{z_j} A_i(z) = \kappa^{-1} (z_i - z_j)^{-2} \Omega_{ij}$ for $i \ne j$. -/
theorem kzConnection_hasDerivAt_update (κ : 𝕜) (Ω : ι → ι → M)
    {z : ι → 𝕜} (hz : Function.Injective z) {i j : ι} (hij : i ≠ j) :
    HasDerivAt (fun w ↦ kzConnection κ Ω (Function.update z j w) i)
      ((κ⁻¹ * ((z i - z j) ^ 2)⁻¹) • Ω i j) (z j) := by
  simpa [kzConnection, smul_smul, mul_comm] using
    InfinitesimalBraid.hasDerivAt_irregularKZConnection_update
      (0 : ι → M) (fun a b ↦ κ⁻¹ • Ω a b) hz hij

/-- Explicit `deriv` formula for the KZ connection with respect to $z_j$ ($i \ne j$). -/
theorem kzConnection_deriv_update (κ : 𝕜) (Ω : ι → ι → M)
    {z : ι → 𝕜} (hz : Function.Injective z) {i j : ι} (hij : i ≠ j) :
    deriv (fun w ↦ kzConnection κ Ω (Function.update z j w) i) (z j) =
      (κ⁻¹ * ((z i - z j) ^ 2)⁻¹) • Ω i j :=
  (kzConnection_hasDerivAt_update κ Ω hz hij).deriv

/-- Symmetry of partial derivatives of the KZ connection on the configuration space of injective
tuples: $\partial_{z_j} A_i(z) = \partial_{z_i} A_j(z)$. -/
theorem kzConnection_deriv_update_symm (κ : 𝕜) {Ω : ι → ι → M}
    (h : InfinitesimalBraid.IsInfinitesimalBraid Ω)
    {z : ι → 𝕜} (hz : Function.Injective z) (i j : ι) :
    deriv (fun w ↦ kzConnection κ Ω (Function.update z j w) i) (z j) =
      deriv (fun w ↦ kzConnection κ Ω (Function.update z i w) j) (z i) :=
  InfinitesimalBraid.deriv_irregularKZConnection_update_symm
    (0 : ι → M) (h.smul κ⁻¹) hz i j

/-- Analytic zero-curvature theorem for the KZ connection on the configuration space of injective
tuples: $\partial_{z_j} A_i(z) - \partial_{z_i} A_j(z) + [A_i(z), A_j(z)] = 0$. -/
theorem kzConnection_zero_curvature (κ : 𝕜) {Ω : ι → ι → M}
    (h : InfinitesimalBraid.IsInfinitesimalBraid Ω)
    {z : ι → 𝕜} (hz : Function.Injective z) (i j : ι) :
    deriv (fun w ↦ kzConnection κ Ω (Function.update z j w) i) (z j) -
        deriv (fun w ↦ kzConnection κ Ω (Function.update z i w) j) (z i) +
      (kzConnection κ Ω z i * kzConnection κ Ω z j -
        kzConnection κ Ω z j * kzConnection κ Ω z i) = 0 :=
  InfinitesimalBraid.zeroCurvature_irregularKZConnection
    (InfinitesimalBraid.IsIrregularKZ.of_zero_irregular (h.smul κ⁻¹)) hz i j

end AnalyticKZ

end KZConnection

/-! ### 3. Quantum Knizhnik--Zamolodchikov ($q$-KZ) and Elliptic Dynamical $q$-KZ Compatibility -/

section QKZ

variable {K M : Type*} [CommRing K] [AddCommGroup M] [Module K M]

/-- Axioms for a spectral-parameter $R$-operator family $R_{ij}(u) \in \mathrm{End}_K(M)$ on
$n$ sites: spectral Yang--Baxter equation, disjoint commutativity, and unitarity. -/
structure IsQKZFamily {n : ℕ} (R : K → Fin n → Fin n → Module.End K M) : Prop where
  /-- Spectral Yang--Baxter equation for pairwise distinct sites $i, j, k$. -/
  ybe : ∀ u v (i j k : Fin n), i ≠ j → i ≠ k → j ≠ k →
    R (u - v) i j * R u i k * R v j k = R v j k * R u i k * R (u - v) i j
  /-- Disjoint commutativity for $\{i, j\} \cap \{k, l\} = \emptyset$. -/
  disjoint : ∀ u v (i j k l : Fin n), i ≠ j → k ≠ l → i ≠ k → i ≠ l → j ≠ k → j ≠ l →
    Commute (R u i j) (R v k l)
  /-- Unitarity $R_{ij}(u) R_{ji}(-u) = 1$ for $i \ne j$. -/
  unitarity : ∀ u (i j : Fin n), i ≠ j → R u i j * R (-u) j i = 1

/-- Unfolding characterization of `IsQKZFamily`. -/
theorem isQKZFamily_iff {n : ℕ} (R : K → Fin n → Fin n → Module.End K M) :
    IsQKZFamily R ↔
      (∀ u v (i j k : Fin n), i ≠ j → i ≠ k → j ≠ k →
        R (u - v) i j * R u i k * R v j k = R v j k * R u i k * R (u - v) i j) ∧
      (∀ u v (i j k l : Fin n), i ≠ j → k ≠ l → i ≠ k → i ≠ l → j ≠ k → j ≠ l →
        Commute (R u i j) (R v k l)) ∧
      (∀ u (i j : Fin n), i ≠ j → R u i j * R (-u) j i = 1) :=
  ⟨fun h ↦ ⟨h.ybe, h.disjoint, h.unitarity⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- Compatibility axioms for diagonal twist operators $D_i \in \mathrm{End}_K(M)$ with a
spectral $R$-operator family: pairwise commutativity, disjoint commutativity, and pair
invariance $D_i D_j R_{ij}(u) = R_{ij}(u) D_i D_j$. -/
structure IsQKZTwist {n : ℕ} (R : K → Fin n → Fin n → Module.End K M)
    (D : Fin n → Module.End K M) : Prop where
  /-- Pairwise commutativity $[D_i, D_j] = 0$. -/
  comm : ∀ i j, Commute (D i) (D j)
  /-- Disjoint commutativity $[D_k, R_{ij}(u)] = 0$ for $k \notin \{i, j\}$. -/
  disjoint : ∀ u (i j k : Fin n), i ≠ j → k ≠ i → k ≠ j → Commute (D k) (R u i j)
  /-- Pair gauge invariance $[D_i D_j, R_{ij}(u)] = 0$ for $i \ne j$. -/
  pair : ∀ u (i j : Fin n), i ≠ j → Commute (D i * D j) (R u i j)

/-- Unfolding characterization of `IsQKZTwist`. -/
theorem isQKZTwist_iff {n : ℕ} (R : K → Fin n → Fin n → Module.End K M)
    (D : Fin n → Module.End K M) :
    IsQKZTwist R D ↔
      (∀ i j, Commute (D i) (D j)) ∧
      (∀ u (i j k : Fin n), i ≠ j → k ≠ i → k ≠ j → Commute (D k) (R u i j)) ∧
      (∀ u (i j : Fin n), i ≠ j → Commute (D i * D j) (R u i j)) :=
  ⟨fun h ↦ ⟨h.comm, h.disjoint, h.pair⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- Coordinate-wise diagonal twist operator `(diagTwistOp d i f) x = d (x i) * f x` on
`(Fin n → α) → K`. -/
def diagTwistOp {α : Type*} {n : ℕ} (d : α → K) (i : Fin n) :
    Module.End K ((Fin n → α) → K) where
  toFun f x := d (x i) * f x
  map_add' _ _ := by ext x; exact mul_add _ _ _
  map_smul' _ _ := by ext x; simp [mul_left_comm]

/-- Evaluation of `diagTwistOp`. -/
@[simp, grind =]
theorem diagTwistOp_apply {α : Type*} {n : ℕ} (d : α → K) (i : Fin n)
    (f : (Fin n → α) → K) (x : Fin n → α) : diagTwistOp d i f x = d (x i) * f x := by rfl

/-- The constant transposition family `(u, i, j) ↦ swapPairOp i j` satisfies `IsQKZFamily`
unconditionally, witnessing non-trivial non-commutative $R$-operator families for all $n$. -/
theorem isQKZFamily_swapPairOp {α : Type*} (n : ℕ) :
    IsQKZFamily (fun (_ : K) (i j : Fin n) ↦ swapPairOp (K := K) (α := α) i j) where
  ybe _ _ i j k hij hik hjk := by
    ext f x; simp only [mul_apply_eq_comp, swapPairOp_apply_of_ne hij, swapPairOp_apply_of_ne hik,
      swapPairOp_apply_of_ne hjk]
    congr 1; ext a; simp only [Function.comp_apply, Equiv.swap_apply_def]; split_ifs <;> simp_all
  disjoint _ _ i j k l hij hkl hik hil hjk hjl :=
    (isInfinitesimalBraid_swapPairOp n).commute_disjoint hij hik hil hjk hjl hkl
  unitarity _ i j hij := by
    ext f x; simp only [mul_apply_eq_comp, swapPairOp_apply_of_ne hij,
      swapPairOp_apply_of_ne hij.symm, one_apply_eq_self]
    congr 1; ext a; simp [Equiv.swap_comm]

/-- Diagonal coordinate twists `diagTwistOp d` are compatible with the transposition family
`swapPairOp` unconditionally. -/
theorem isQKZTwist_diagTwistOp {α : Type*} {n : ℕ} (d : α → K) :
    IsQKZTwist (fun (_ : K) (i j : Fin n) ↦ swapPairOp (K := K) (α := α) i j)
      (diagTwistOp d) where
  comm i j := by ext f x; simp only [mul_apply_eq_comp, diagTwistOp_apply]; ring
  disjoint _ i j k hij hki hkj := by
    ext f x; simp only [mul_apply_eq_comp, diagTwistOp_apply, swapPairOp_apply_of_ne hij,
      Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hki hkj]
  pair _ i j hij := by
    ext f x; simp only [mul_apply_eq_comp, diagTwistOp_apply, swapPairOp_apply_of_ne hij,
      Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]; ring

/-- Ordered product of $R_{ik}(a - z_k)$ along a list `l` of target sites. -/
def qkzListProd {n : ℕ} (R : K → Fin n → Fin n → Module.End K M) (i : Fin n) (a : K)
    (z : Fin n → K) (l : List (Fin n)) : Module.End K M := (l.map fun k ↦ R (a - z k) i k).prod

/-- Defining formula for `qkzListProd`. -/
theorem qkzListProd_def {n : ℕ} (R : K → Fin n → Fin n → Module.End K M) (i : Fin n) (a : K)
    (z : Fin n → K) (l : List (Fin n)) :
    qkzListProd R i a z l = (l.map fun k ↦ R (a - z k) i k).prod := by rfl

/-- The Frenkel--Reshetikhin $q$-KZ transport operator at site $i \in \mathrm{Fin}\,n$:
$$K_i(z) = \Bigl(\prod_{k = i - 1}^{0} R_{ik}(z_i - z_k + p)\Bigr)\,D_i\,
  \Bigl(\prod_{k = n - 1}^{i + 1} R_{ik}(z_i - z_k)\Bigr).$$ -/
def qkzOp {n : ℕ} (R : K → Fin n → Fin n → Module.End K M) (D : Fin n → Module.End K M)
    (p : K) (z : Fin n → K) (i : Fin n) : Module.End K M :=
  qkzListProd R i (z i + p) z ((List.finRange n).reverse.filter (· < i)) * D i *
    qkzListProd R i (z i) z ((List.finRange n).reverse.filter (i < ·))

/-- Defining formula for `qkzOp`. -/
theorem qkzOp_def {n : ℕ} (R : K → Fin n → Fin n → Module.End K M) (D : Fin n → Module.End K M)
    (p : K) (z : Fin n → K) (i : Fin n) :
    qkzOp R D p z i =
      qkzListProd R i (z i + p) z ((List.finRange n).reverse.filter (· < i)) * D i *
        qkzListProd R i (z i) z ((List.finRange n).reverse.filter (i < ·)) := by rfl

private theorem qkzListProd_split_cons {n : ℕ} (R : K → Fin n → Fin n → Module.End K M)
    (i : Fin n) (a : K) (z : Fin n → K) (l₁ : List (Fin n)) (k : Fin n) (l₂ : List (Fin n)) :
    qkzListProd R i a z (l₁ ++ k :: l₂) =
      qkzListProd R i a z l₁ * R (a - z k) i k * qkzListProd R i a z l₂ := by
  simp [qkzListProd_def, mul_assoc]

private theorem qkzListProd_add_single {n : ℕ} (R : K → Fin n → Fin n → Module.End K M)
    (i j : Fin n) (a p : K) (z : Fin n → K) {l : List (Fin n)} (hj : j ∉ l) :
    qkzListProd R i a (z + Pi.single j p) l = qkzListProd R i a z l := by
  simp only [qkzListProd_def]; congr 1
  exact List.map_congr_left fun k hk ↦ by
    simp [Pi.add_apply, Pi.single_eq_of_ne (fun h : k = j ↦ hj (h ▸ hk))]

private theorem push_R_pair_list {n : ℕ} {R : K → Fin n → Fin n → Module.End K M}
    (hR : IsQKZFamily R) {p q : Fin n} (hpq : p ≠ q) (a b : K) (z : Fin n → K)
    {l : List (Fin n)} (hl : l.Nodup) (hp : p ∉ l) (hq : q ∉ l) :
    R (a - b) p q * qkzListProd R p a z l * qkzListProd R q b z l =
      qkzListProd R q b z l * qkzListProd R p a z l * R (a - b) p q := by
  induction l with
  | nil => simp [qkzListProd_def]
  | cons k ks ih =>
    rcases List.nodup_cons.mp hl with ⟨hk_ks, hks⟩
    have hpk : p ≠ k := fun h ↦ hp (by simp [h]); have hqk : q ≠ k := fun h ↦ hq (by simp [h])
    have hp_ks : p ∉ ks := fun h ↦ hp (List.mem_cons_of_mem _ h)
    have hq_ks : q ∉ ks := fun h ↦ hq (List.mem_cons_of_mem _ h)
    have hc1 : Commute (qkzListProd R p a z ks) (R (b - z k) q k) := by
      rw [qkzListProd_def]; refine Commute.list_prod_left _ _ fun x hx ↦ ?_
      rcases List.mem_map.mp hx with ⟨m, hm, rfl⟩
      exact hR.disjoint _ _ p m q k (fun h ↦ hp_ks (h ▸ hm)) hqk hpq hpk
        (fun h ↦ hq_ks (h.symm ▸ hm)) (fun h ↦ hk_ks (h ▸ hm))
    have hc2 : Commute (R (a - z k) p k) (qkzListProd R q b z ks) := by
      rw [qkzListProd_def]; refine Commute.list_prod_right _ _ fun x hx ↦ ?_
      rcases List.mem_map.mp hx with ⟨m, hm, rfl⟩
      exact hR.disjoint _ _ p k q m hpk (fun h ↦ hq_ks (h ▸ hm)) hpq
        (fun h ↦ hp_ks (h ▸ hm)) hqk.symm (fun h ↦ hk_ks (h ▸ hm))
    have hybe : R (a - b) p q * R (a - z k) p k * R (b - z k) q k =
        R (b - z k) q k * R (a - z k) p k * R (a - b) p q := by
      simpa [show (a - z k) - (b - z k) = a - b by ring] using
        hR.ybe (a - z k) (b - z k) p q k hpq hpk hqk
    have hcons : ∀ i c,
        qkzListProd R i c z (k :: ks) = R (c - z k) i k * qkzListProd R i c z ks :=
      fun _ _ ↦ by simp [qkzListProd_def]
    rw [hcons, hcons]
    have h1 := ih hks hp_ks hq_ks
    simp only [mul_assoc] at hybe h1 ⊢
    rw [← mul_assoc (qkzListProd R p a z ks), hc1.eq, mul_assoc,
      ← mul_assoc (R (a - z k) p k), ← mul_assoc (R (a - b) p q), hybe,
      mul_assoc (R (b - z k) q k), mul_assoc (R (a - z k) p k), h1,
      ← mul_assoc (R (a - z k) p k), hc2.eq, mul_assoc]

private theorem filter_gt_split {n : ℕ} {i j : Fin n} (hij : i < j)
    {l : List (Fin n)} (hpair : l.Pairwise (· > ·)) (hj : j ∈ l) :
    l.filter (i < ·) = l.filter (j < ·) ++ j :: l.filter (fun k ↦ i < k ∧ k < j) := by
  induction l with
  | nil => simp at hj
  | cons a t ih =>
    rcases List.pairwise_cons.mp hpair with ⟨ha, ht⟩
    rcases List.mem_cons.mp hj with rfl | hjt
    · have h1 : t.filter (j < ·) = [] :=
        List.filter_eq_nil_iff.mpr fun x hx ↦ by simp [le_of_lt (ha x hx)]
      have h2 : t.filter (fun k ↦ i < k ∧ k < j) = t.filter (i < ·) :=
        List.filter_congr fun x hx ↦ by simp [ha x hx]
      rw [List.filter_cons, List.filter_cons, List.filter_cons, h1, h2]; simp [hij]
    · have hja := ha j hjt; simp [lt_trans hij hja, hja, le_of_lt hja, ih ht hjt]

private theorem filter_lt_split {n : ℕ} {i j : Fin n} (hij : i < j)
    {l : List (Fin n)} (hpair : l.Pairwise (· > ·)) (hi : i ∈ l) :
    l.filter (· < j) = l.filter (fun k ↦ i < k ∧ k < j) ++ i :: l.filter (· < i) := by
  induction l with
  | nil => simp at hi
  | cons a t ih =>
    rcases List.pairwise_cons.mp hpair with ⟨ha, ht⟩
    rcases List.mem_cons.mp hi with rfl | hit
    · have h1 : t.filter (fun k ↦ i < k ∧ k < j) = [] :=
        List.filter_eq_nil_iff.mpr fun x hx ↦ by simp [le_of_lt (ha x hx)]
      have h2 : t.filter (· < j) = t.filter (· < i) :=
        List.filter_congr fun x hx ↦ by simp [ha x hx, lt_trans (ha x hx) hij]
      rw [List.filter_cons, List.filter_cons, List.filter_cons, h1, h2]; simp [hij]
    · have hia := ha i hit
      by_cases haj : a < j
      · simp [haj, hia, le_of_lt hia, ih ht hit]
      · simp [haj, not_lt.mpr (le_of_lt hia), ih ht hit]

private theorem qkzListProd_commute {n : ℕ} {R : K → Fin n → Fin n → Module.End K M}
    (hR : IsQKZFamily R) {p q : Fin n} (hpq : p ≠ q) (a b : K) (z : Fin n → K)
    {l₁ l₂ : List (Fin n)} (h1p : p ∉ l₁) (h1q : q ∉ l₁) (h2p : p ∉ l₂) (h2q : q ∉ l₂)
    (hdisj : ∀ x ∈ l₁, ∀ y ∈ l₂, x ≠ y) :
    Commute (qkzListProd R p a z l₁) (qkzListProd R q b z l₂) := by
  rw [qkzListProd_def, qkzListProd_def]
  refine Commute.list_prod_left _ _ fun x hx ↦ Commute.list_prod_right _ _ fun y hy ↦ ?_
  rcases List.mem_map.mp hx with ⟨u, hu, rfl⟩; rcases List.mem_map.mp hy with ⟨v, hv, rfl⟩
  exact hR.disjoint _ _ p u q v (fun h ↦ h1p (h ▸ hu)) (fun h ↦ h2q (h ▸ hv))
    hpq (fun h ↦ h2p (h ▸ hv)) (fun h ↦ h1q (h ▸ hu)) (hdisj u hu v hv)

private theorem qkzTwist_commute_listProd {n : ℕ} {R : K → Fin n → Fin n → Module.End K M}
    {D : Fin n → Module.End K M} (hD : IsQKZTwist R D) {p q : Fin n} (hpq : p ≠ q) (a : K)
    (z : Fin n → K) {l : List (Fin n)} (hp : p ∉ l) (hq : q ∉ l) :
    Commute (D q) (qkzListProd R p a z l) := by
  rw [qkzListProd_def]; refine Commute.list_prod_right _ _ fun x hx ↦ ?_
  rcases List.mem_map.mp hx with ⟨u, hu, rfl⟩
  exact hD.disjoint _ p u q (fun h ↦ hp (h ▸ hu)) hpq.symm (fun h ↦ hq (h ▸ hu))

/-- Frenkel--Reshetikhin $q$-KZ discrete flatness theorem: for any spectral $R$-operator family
satisfying `IsQKZFamily` and compatible twist operators `IsQKZTwist`, the transport operators
satisfy $K_i(z + p e_j) K_j(z) = K_j(z + p e_i) K_i(z)$ for all $i, j \in \mathrm{Fin}\,n$. -/
theorem qkzOp_commute {n : ℕ} {R : K → Fin n → Fin n → Module.End K M}
    {D : Fin n → Module.End K M} (hR : IsQKZFamily R) (hD : IsQKZTwist R D)
    (p : K) (z : Fin n → K) (i j : Fin n) :
    qkzOp R D p (z + Pi.single j p) i * qkzOp R D p z j =
      qkzOp R D p (z + Pi.single i p) j * qkzOp R D p z i := by
  have hlt : ∀ {i j : Fin n}, i < j →
      qkzOp R D p (z + Pi.single j p) i * qkzOp R D p z j =
        qkzOp R D p (z + Pi.single i p) j * qkzOp R D p z i := by
    intro i j hij
    have hne : i ≠ j := ne_of_lt hij; set rev := (List.finRange n).reverse
    have hpair : rev.Pairwise (· > ·) := List.pairwise_reverse.mpr (List.pairwise_lt_finRange n)
    have hnodup : rev.Nodup := List.nodup_reverse.mpr (List.nodup_finRange n)
    set lLo := rev.filter (· < i); set lMid := rev.filter (fun k ↦ i < k ∧ k < j)
    set lHi := rev.filter (j < ·)
    have hU := filter_gt_split hij hpair (List.mem_reverse.mpr (List.mem_finRange j))
    have hL := filter_lt_split hij hpair (List.mem_reverse.mpr (List.mem_finRange i))
    have hLo : ∀ {k}, k ∈ lLo → k < i := fun h ↦ of_decide_eq_true (List.mem_filter.mp h).2
    have hMid : ∀ {k}, k ∈ lMid → i < k ∧ k < j :=
      fun h ↦ of_decide_eq_true (List.mem_filter.mp h).2
    have hHi : ∀ {k}, k ∈ lHi → j < k := fun h ↦ of_decide_eq_true (List.mem_filter.mp h).2
    have hi_Lo : i ∉ lLo := fun h ↦ lt_irrefl i (hLo h)
    have hj_Lo : j ∉ lLo := fun h ↦ lt_asymm hij (hLo h)
    have hi_Mid : i ∉ lMid := fun h ↦ lt_irrefl i (hMid h).1
    have hj_Mid : j ∉ lMid := fun h ↦ lt_irrefl j (hMid h).2
    have hi_Hi : i ∉ lHi := fun h ↦ lt_asymm hij (hHi h)
    have hj_Hi : j ∉ lHi := fun h ↦ lt_irrefl j (hHi h)
    set zj : Fin n → K := z + Pi.single j p; set zi : Fin n → K := z + Pi.single i p
    set Li := qkzListProd R i (z i + p) z lLo; set UiH := qkzListProd R i (z i) z lHi
    set UiM := qkzListProd R i (z i) z lMid; set LjM := qkzListProd R j (z j + p) z lMid
    set LjL := qkzListProd R j (z j + p) z lLo; set Uj := qkzListProd R j (z j) z lHi
    have hzj_i : zj i = z i := by simp [zj, Pi.add_apply, Pi.single_eq_of_ne hne]
    have hzi_j : zi j = z j := by simp [zi, Pi.add_apply, Pi.single_eq_of_ne hne.symm]
    have hUi : qkzListProd R i (zj i) zj (rev.filter (i < ·)) =
        UiH * R (z i - (z j + p)) i j * UiM := by
      rw [hzj_i, hU, qkzListProd_split_cons, show zj j = z j + p by simp [zj, Pi.add_apply],
        qkzListProd_add_single R i j _ p z hj_Hi, qkzListProd_add_single R i j _ p z hj_Mid]
    have hLj : qkzListProd R j (zi j + p) zi (rev.filter (· < j)) =
        LjM * R (z j - z i) j i * LjL := by
      rw [hzi_j, hL, qkzListProd_split_cons, show zi i = z i + p by simp [zi, Pi.add_apply],
        show z j + p - (z i + p) = z j - z i by ring,
        qkzListProd_add_single R j i _ p z hi_Mid, qkzListProd_add_single R j i _ p z hi_Lo]
    have hPushMid : R (z i - (z j + p)) i j * UiM * LjM = LjM * UiM * R (z i - (z j + p)) i j :=
      push_R_pair_list hR hne (z i) (z j + p) z (hnodup.filter _) hi_Mid hj_Mid
    have hPushLo : R (z j - z i) j i * LjL * Li = Li * LjL * R (z j - z i) j i := by
      simpa [show (z j + p) - (z i + p) = z j - z i by ring] using
        push_R_pair_list hR hne.symm (z j + p) (z i + p) z (hnodup.filter _) hj_Lo hi_Lo
    have hPushHi : R (z j - z i) j i * Uj * UiH = UiH * Uj * R (z j - z i) j i :=
      push_R_pair_list hR hne.symm (z j) (z i) z (hnodup.filter _) hj_Hi hi_Hi
    have hUnit1 : R (z i - (z j + p)) i j * R (z j - z i + p) j i = 1 := by
      simpa [show -(z i - (z j + p)) = z j - z i + p by ring] using
        hR.unitarity (z i - (z j + p)) i j hne
    have hUnit2 : R (z j - z i) j i * R (z i - z j) i j = 1 := by
      simpa [show -(z j - z i) = z i - z j by ring] using hR.unitarity (z j - z i) j i hne.symm
    have dHL : ∀ x ∈ lHi, ∀ y ∈ lLo, x ≠ y :=
      fun _ hx _ hy ↦ ne_of_gt (lt_trans (lt_trans (hLo hy) hij) (hHi hx))
    have hc1 : Commute UiH LjM := qkzListProd_commute hR hne _ _ z hi_Hi hj_Hi hi_Mid hj_Mid
      fun _ hx _ hy ↦ ne_of_gt (lt_trans (hMid hy).2 (hHi hx))
    have hc2 : Commute Li LjM := qkzListProd_commute hR hne _ _ z hi_Lo hj_Lo hi_Mid hj_Mid
      fun _ hx _ hy ↦ ne_of_lt (lt_trans (hLo hx) (hMid hy).1)
    have hc3 : Commute UiM LjL := qkzListProd_commute hR hne _ _ z hi_Mid hj_Mid hi_Lo hj_Lo
      fun _ hx _ hy ↦ ne_of_gt (lt_trans (hLo hy) (hMid hx).1)
    have hc4 : Commute UiH LjL := qkzListProd_commute hR hne _ _ z hi_Hi hj_Hi hi_Lo hj_Lo dHL
    have hc5 : Commute UiM Uj := qkzListProd_commute hR hne _ _ z hi_Mid hj_Mid hi_Hi hj_Hi
      fun _ hx _ hy ↦ ne_of_lt (lt_trans (hMid hx).2 (hHi hy))
    have hc6 : Commute Uj Li := qkzListProd_commute hR hne.symm _ _ z hj_Hi hi_Hi hj_Lo hi_Lo dHL
    have ht1 : Commute (D i) LjM := qkzTwist_commute_listProd hD hne.symm _ z hj_Mid hi_Mid
    have ht2 : Commute (D i) LjL := qkzTwist_commute_listProd hD hne.symm _ z hj_Lo hi_Lo
    have ht3 : Commute (D i) Uj := qkzTwist_commute_listProd hD hne.symm _ z hj_Hi hi_Hi
    have ht4 : Commute (D j) UiH := qkzTwist_commute_listProd hD hne _ z hi_Hi hj_Hi
    have ht5 : Commute (D j) UiM := qkzTwist_commute_listProd hD hne _ z hi_Mid hj_Mid
    have ht6 : Commute (D j) Li := qkzTwist_commute_listProd hD hne _ z hi_Lo hj_Lo
    change qkzOp R D p zj i * qkzOp R D p z j = qkzOp R D p zi j * qkzOp R D p z i
    rw [qkzOp_def, qkzOp_def, qkzOp_def, qkzOp_def, hUi, hLj,
      show qkzListProd R i (zj i + p) zj lLo = Li from
        hzj_i ▸ qkzListProd_add_single R i j _ p z hj_Lo,
      show qkzListProd R j (zi j) zi lHi = Uj from
        hzi_j ▸ qkzListProd_add_single R j i _ p z hi_Hi,
      show qkzListProd R j (z j + p) z (rev.filter (· < j)) =
        LjM * R (z j - z i + p) j i * LjL by
        rw [hL, qkzListProd_split_cons, show z j + p - z i = z j - z i + p by ring],
      show qkzListProd R i (z i) z (rev.filter (i < ·)) = UiH * R (z i - z j) i j * UiM by
        rw [hU, qkzListProd_split_cons]]
    have hLHS : Li * D i * (UiH * R (z i - (z j + p)) i j * UiM) *
        (LjM * R (z j - z i + p) j i * LjL * D j * Uj) =
        LjM * Li * LjL * D i * D j * UiH * Uj * UiM :=
      calc _ = Li * D i * UiH * (R (z i - (z j + p)) i j * UiM * LjM) *
                R (z j - z i + p) j i * LjL * D j * Uj := by simp only [mul_assoc]
           _ = Li * D i * UiH * LjM * UiM * (R (z i - (z j + p)) i j * R (z j - z i + p) j i) *
                LjL * D j * Uj := by rw [hPushMid]; simp only [mul_assoc]
           _ = Li * D i * (UiH * LjM) * (UiM * LjL) * D j * Uj := by
                rw [hUnit1, mul_one]; simp only [mul_assoc]
           _ = Li * (D i * LjM) * (UiH * LjL) * (UiM * D j) * Uj := by
                rw [hc1.eq, hc3.eq]; simp only [mul_assoc]
           _ = (Li * LjM) * (D i * LjL) * (UiH * D j) * (UiM * Uj) := by
                rw [ht1.eq, hc4.eq, ht5.symm.eq]; simp only [mul_assoc]
           _ = _ := by rw [hc2.eq, ht2.eq, ht4.symm.eq, hc5.eq]; simp only [mul_assoc]
    have hRHS : LjM * R (z j - z i) j i * LjL * D j * Uj *
        (Li * D i * (UiH * R (z i - z j) i j * UiM)) =
        LjM * Li * LjL * D i * D j * UiH * Uj * UiM :=
      calc _ = LjM * R (z j - z i) j i * LjL * D j * (Uj * Li) * D i * UiH *
                R (z i - z j) i j * UiM := by simp only [mul_assoc]
           _ = LjM * R (z j - z i) j i * LjL * (D j * Li) * (Uj * D i) * UiH *
                R (z i - z j) i j * UiM := by rw [hc6.eq]; simp only [mul_assoc]
           _ = LjM * (R (z j - z i) j i * LjL * Li) * (D j * D i) * Uj * UiH *
                R (z i - z j) i j * UiM := by rw [ht6.eq, ht3.symm.eq]; simp only [mul_assoc]
           _ = LjM * Li * LjL * (R (z j - z i) j i * (D j * D i)) * Uj * UiH *
                R (z i - z j) i j * UiM := by rw [hPushLo]; simp only [mul_assoc]
           _ = LjM * Li * LjL * (D j * D i) * (R (z j - z i) j i * Uj * UiH) *
                R (z i - z j) i j * UiM := by
                rw [(hD.pair _ j i hne.symm).symm.eq]; simp only [mul_assoc]
           _ = LjM * Li * LjL * (D j * D i) * UiH * Uj *
                (R (z j - z i) j i * R (z i - z j) i j) * UiM := by
                rw [hPushHi]; simp only [mul_assoc]
           _ = _ := by rw [hUnit2, mul_one, (hD.comm j i).eq]; simp only [mul_assoc]
    rw [hLHS, hRHS]
  rcases lt_trichotomy i j with h | rfl | h; exacts [hlt h, rfl, (hlt h).symm]

end QKZ

section EllipticQKZ

open EllipticDynamicalRMatrix

variable {K : Type*} [Field K] {θ : K → K}

/-- 2-site elliptic dynamical $q$-KZ operator
$K_1(u_1, u_2; s) = D_1 \overline{R}(u_1 - u_2, s)$. -/
def ellipticQKZ2Op1 (θ : K → K) (N : ℕ) (d : Fin N → K) (u₁ u₂ : K) (s : Fin N → K) :
    Matrix (Fin N × Fin N) (Fin N × Fin N) K :=
  Matrix.diagonal (fun p : Fin N × Fin N ↦ d p.1) * rMatrixBar θ N (u₁ - u₂) s

/-- Defining formula for `ellipticQKZ2Op1`. -/
theorem ellipticQKZ2Op1_def (θ : K → K) (N : ℕ) (d : Fin N → K) (u₁ u₂ : K) (s : Fin N → K) :
    ellipticQKZ2Op1 θ N d u₁ u₂ s =
      Matrix.diagonal (fun p : Fin N × Fin N ↦ d p.1) * rMatrixBar θ N (u₁ - u₂) s := by rfl

/-- 2-site elliptic dynamical $q$-KZ operator
$K_2(u_1, u_2; s) = \overline{R}^{(21)}(u_2 - u_1 + p, s) D_2$. -/
def ellipticQKZ2Op2 (θ : K → K) (N : ℕ) (d : Fin N → K) (p u₁ u₂ : K) (s : Fin N → K) :
    Matrix (Fin N × Fin N) (Fin N × Fin N) K :=
  rMatrixBar21 θ N (u₂ - u₁ + p) s * Matrix.diagonal (fun q : Fin N × Fin N ↦ d q.2)

/-- Defining formula for `ellipticQKZ2Op2`. -/
theorem ellipticQKZ2Op2_def (θ : K → K) (N : ℕ) (d : Fin N → K) (p u₁ u₂ : K) (s : Fin N → K) :
    ellipticQKZ2Op2 θ N d p u₁ u₂ s =
      rMatrixBar21 θ N (u₂ - u₁ + p) s * Matrix.diagonal (fun q : Fin N × Fin N ↦ d q.2) := by rfl

/-- 2-site elliptic dynamical $q$-KZ discrete compatibility:
$K_1(u_1, u_2 + p; s) K_2(u_1, u_2; s) = K_2(u_1 + p, u_2; s) K_1(u_1, u_2; s)$. -/
theorem ellipticQKZ2_compat [IsOddRiemannTheta θ] {N : ℕ} (d : Fin N → K) {p u₁ u₂ : K}
    {s : Fin N → K} (h1 : θ (u₁ - u₂ - p + 1) ≠ 0) (h2 : θ (1 - (u₁ - u₂ - p)) ≠ 0)
    (h3 : θ (u₁ - u₂ + 1) ≠ 0) (h4 : θ (1 - (u₁ - u₂)) ≠ 0)
    (hs : ∀ a b : Fin N, a < b → θ (s a - s b) ≠ 0) :
    ellipticQKZ2Op1 θ N d u₁ (u₂ + p) s * ellipticQKZ2Op2 θ N d p u₁ u₂ s =
      ellipticQKZ2Op2 θ N d p (u₁ + p) u₂ s * ellipticQKZ2Op1 θ N d u₁ u₂ s := by
  have hdiag : Matrix.diagonal (fun q : Fin N × Fin N ↦ d q.2 * d q.1) *
      rMatrixBar θ N (u₁ - u₂) s =
      rMatrixBar θ N (u₁ - u₂) s * Matrix.diagonal (fun q : Fin N × Fin N ↦ d q.2 * d q.1) := by
    ext ⟨i, j⟩ ⟨k, l⟩; simp only [Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases h0 : rMatrixBar θ N (u₁ - u₂) s (i, j) (k, l) = 0
    · simp [h0]
    · rcases rMatrixBar_ice_rule h0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> ring
  have hU1 : rMatrixBar θ N (u₁ - (u₂ + p)) s * rMatrixBar21 θ N (u₂ - u₁ + p) s = 1 := by
    rw [show u₁ - (u₂ + p) = u₁ - u₂ - p by ring, show u₂ - u₁ + p = -(u₁ - u₂ - p) by ring]
    exact rMatrixBar_unitarity h1 h2 hs
  have hU2 : rMatrixBar21 θ N (u₂ - (u₁ + p) + p) s * rMatrixBar θ N (u₁ - u₂) s = 1 := by
    rw [show u₂ - (u₁ + p) + p = -(u₁ - u₂) by ring]
    exact mul_eq_one_comm.mp (rMatrixBar_unitarity h3 h4 hs)
  have hdd' : Matrix.diagonal (fun q : Fin N × Fin N ↦ d q.1) *
      Matrix.diagonal (fun q : Fin N × Fin N ↦ d q.2) =
      Matrix.diagonal (fun q : Fin N × Fin N ↦ d q.2 * d q.1) := by
    rw [Matrix.diagonal_mul_diagonal]; congr 1; ext q; ring
  simp only [ellipticQKZ2Op1_def, ellipticQKZ2Op2_def, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (rMatrixBar θ N _ s), hU1, Matrix.one_mul, hdd',
    ← Matrix.one_mul (Matrix.diagonal (fun q : Fin N × Fin N ↦ d q.2 * d q.1)), ← hU2,
    Matrix.mul_assoc, ← hdiag, ← Matrix.diagonal_mul_diagonal, Matrix.mul_assoc]

/-- Shifted leg-$(2, 1)$ elliptic dynamical $R$-matrix $\overline{R}^{(21)}(u, s + h^{(3)})$. -/
def rBar21Shifted (θ : K → K) (N : ℕ) (u : K) (s : Fin N → K) :
    Matrix (Fin N × Fin N × Fin N) (Fin N × Fin N × Fin N) K :=
  embed12Shifted fun μ ↦ rMatrixBar21 θ N u (dynShift s μ)

/-- Defining formula for `rBar21Shifted`. -/
theorem rBar21Shifted_def (θ : K → K) (N : ℕ) (u : K) (s : Fin N → K) :
    rBar21Shifted θ N u s = embed12Shifted fun μ ↦ rMatrixBar21 θ N u (dynShift s μ) := by rfl

private theorem embed12Shifted_mul_eq_one {N : ℕ}
    (F G : Fin N → Matrix (Fin N × Fin N) (Fin N × Fin N) K) (h : ∀ μ, F μ * G μ = 1) :
    embed12Shifted F * embed12Shifted G = 1 := by
  ext ⟨a, b, c⟩ ⟨d, e, f⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, embed12Shifted_apply, Matrix.one_apply,
    Prod.mk.injEq, mul_ite, ite_mul, mul_zero, zero_mul]
  by_cases hcf : c = f
  · subst hcf
    simpa [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, Finset.sum_ite_eq] using
      congrFun (congrFun (h c) (a, b)) (d, e)
  · simp only [hcf, and_false, ↓reduceIte]
    exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦
      Finset.sum_eq_zero fun z _ ↦ by split_ifs <;> simp_all

/-- 3-site Felder elliptic dynamical $q$-KZ matrix compatibility identity, deduced directly from
`EllipticDynamicalRMatrix.rMatrixBar_dybe` and `rMatrixBar_unitarity`. -/
theorem ellipticQKZ3_matrix_compat [IsOddRiemannTheta θ] {N : ℕ} {u₁ u₂ u₃ : K} {s : Fin N → K}
    (hu12 : θ (u₁ - u₂ + 1) ≠ 0) (hu12_neg : θ (1 - (u₁ - u₂)) ≠ 0)
    (hu13 : θ (u₁ - u₃ + 1) ≠ 0) (hu23 : θ (u₂ - u₃ + 1) ≠ 0)
    (hs : ∀ a b : Fin N, a ≠ b → θ (s a - s b) ≠ 0)
    (hs_shift : ∀ a b : Fin N, a ≠ b → θ (s a - s b + 1) ≠ 0)
    (hs_dyn : ∀ μ a b : Fin N, a < b → θ (dynShift s μ a - dynShift s μ b) ≠ 0) :
    rBar21Shifted θ N (u₂ - u₁) s * rBar23 θ N (u₂ - u₃) s *
        rBar13Shifted θ N (u₁ - u₃) s * rBar12 θ N (u₁ - u₂) s =
      rBar13 θ N (u₁ - u₃) s * rBar23Shifted θ N (u₂ - u₃) s := by
  have hdybe := rMatrixBar_dybe (θ := θ) hu12 hu13 hu23 hs hs_shift
  have hunit : rBar21Shifted θ N (u₂ - u₁) s * rBar12Shifted θ N (u₁ - u₂) s = 1 := by
    rw [rBar21Shifted_def, rBar12Shifted_def, show u₂ - u₁ = -(u₁ - u₂) by ring]
    exact embed12Shifted_mul_eq_one _ _ fun μ ↦
      mul_eq_one_comm.mp (rMatrixBar_unitarity hu12 hu12_neg (hs_dyn μ))
  simp only [Matrix.mul_assoc] at hdybe ⊢
  rw [← hdybe, ← Matrix.mul_assoc (rBar21Shifted θ N _ s), hunit, Matrix.one_mul]

/-- 3-site Felder elliptic dynamical $q$-KZ two-step transport compatibility at step $p$. -/
theorem ellipticQKZ3_op_commute [IsOddRiemannTheta θ] {N : ℕ} {p u₁ u₂ u₃ : K} {s : Fin N → K}
    (hp1 : θ (u₁ - u₂ - p + 1) ≠ 0) (hp2 : θ (1 - (u₁ - u₂ - p)) ≠ 0)
    (hu12 : θ (u₁ - u₂ + 1) ≠ 0) (hu12_neg : θ (1 - (u₁ - u₂)) ≠ 0)
    (hu13 : θ (u₁ - u₃ + 1) ≠ 0) (hu23 : θ (u₂ - u₃ + 1) ≠ 0)
    (hs : ∀ a b : Fin N, a ≠ b → θ (s a - s b) ≠ 0)
    (hs_shift : ∀ a b : Fin N, a ≠ b → θ (s a - s b + 1) ≠ 0)
    (hs_dyn : ∀ μ a b : Fin N, a < b → θ (dynShift s μ a - dynShift s μ b) ≠ 0) :
    rBar13 θ N (u₁ - u₃) s * rBar12 θ N (u₁ - (u₂ + p)) s *
        embed12 (rMatrixBar21 θ N (u₂ - u₁ + p) s) * rBar23Shifted θ N (u₂ - u₃) s =
      rBar21Shifted θ N (u₂ - (u₁ + p) + p) s * rBar23 θ N (u₂ - u₃) s *
        rBar13Shifted θ N (u₁ - u₃) s * rBar12 θ N (u₁ - u₂) s := by
  have hconst : ∀ (M : Matrix (Fin N × Fin N) (Fin N × Fin N) K),
      embed12 M = embed12Shifted fun _ ↦ M := fun M ↦ by
    ext p q; simp [embed12_apply, embed12Shifted_apply]
  have h12 : rBar12 θ N (u₁ - (u₂ + p)) s * embed12 (rMatrixBar21 θ N (u₂ - u₁ + p) s) = 1 := by
    rw [rBar12_def, hconst, hconst]
    exact embed12Shifted_mul_eq_one _ _ fun _ ↦ by
      rw [show u₁ - (u₂ + p) = u₁ - u₂ - p by ring, show u₂ - u₁ + p = -(u₁ - u₂ - p) by ring]
      exact rMatrixBar_unitarity hp1 hp2 fun a b hab ↦ hs a b (ne_of_lt hab)
  rw [show u₂ - (u₁ + p) + p = u₂ - u₁ by ring,
    ellipticQKZ3_matrix_compat hu12 hu12_neg hu13 hu23 hs hs_shift hs_dyn,
    Matrix.mul_assoc (rBar13 θ N (u₁ - u₃) s), h12, Matrix.mul_one]

end EllipticQKZ

/-! ### 4. Drinfeld Associator Axioms and Concrete Non-Degenerate Witnesses -/

section DrinfeldAssociator

/-- Drinfeld's 4-strand pentagon identity in an associative ring $A$. -/
def IsPentagon {A : Type*} [Ring A] (Φ : A → A → A) (t : Fin 4 → Fin 4 → A) : Prop :=
  Φ (t 0 1) (t 1 2 + t 1 3) * Φ (t 0 2 + t 1 2) (t 2 3) =
    Φ (t 1 2) (t 2 3) * Φ (t 0 1 + t 0 2) (t 1 3 + t 2 3) * Φ (t 0 1) (t 1 2)

/-- Unfolding characterization of `IsPentagon`. -/
@[simp, grind =]
theorem isPentagon_iff {A : Type*} [Ring A] (Φ : A → A → A) (t : Fin 4 → Fin 4 → A) :
    IsPentagon Φ t ↔
      Φ (t 0 1) (t 1 2 + t 1 3) * Φ (t 0 2 + t 1 2) (t 2 3) =
        Φ (t 1 2) (t 2 3) * Φ (t 0 1 + t 0 2) (t 1 3 + t 2 3) * Φ (t 0 1) (t 1 2) := by rfl

/-- The trivial associator $\Phi \equiv 1$ satisfies the pentagon identity unconditionally. -/
theorem isPentagon_one {A : Type*} [Ring A] (t : Fin 4 → Fin 4 → A) :
    IsPentagon (fun _ _ ↦ (1 : A)) t := by simp [isPentagon_iff]

/-- Full Drinfeld associator axioms in an associative ring $A$: inverse symmetry, pentagon
identity, and the two hexagon identities for a braiding `braid : A → A`. -/
structure IsDrinfeldAssociator {A : Type*} [Ring A] (Φ : A → A → A) (braid : A → A)
    (t : Fin 4 → Fin 4 → A) : Prop where
  /-- Inverse symmetry $\Phi(t_{12}, t_{23}) \Phi(t_{23}, t_{12}) = 1$. -/
  inv : Φ (t 0 1) (t 1 2) * Φ (t 1 2) (t 0 1) = 1
  /-- Pentagon identity on 4 strands. -/
  pentagon : IsPentagon Φ t
  /-- First hexagon identity. -/
  hex₁ : braid (t 0 2 + t 1 2) =
    Φ (t 0 2) (t 0 1) * braid (t 0 2) * Φ (t 1 2) (t 0 2) * braid (t 1 2) * Φ (t 0 1) (t 1 2)
  /-- Second hexagon identity. -/
  hex₂ : braid (t 0 1 + t 0 2) =
    Φ (t 0 2) (t 1 2) * braid (t 0 2) * Φ (t 0 1) (t 0 2) * braid (t 0 1) * Φ (t 1 2) (t 0 1)

/-- Unfolding characterization of `IsDrinfeldAssociator`. -/
@[simp, grind =]
theorem isDrinfeldAssociator_iff {A : Type*} [Ring A] (Φ : A → A → A) (braid : A → A)
    (t : Fin 4 → Fin 4 → A) :
    IsDrinfeldAssociator Φ braid t ↔
      Φ (t 0 1) (t 1 2) * Φ (t 1 2) (t 0 1) = 1 ∧ IsPentagon Φ t ∧
      braid (t 0 2 + t 1 2) =
        Φ (t 0 2) (t 0 1) * braid (t 0 2) * Φ (t 1 2) (t 0 2) * braid (t 1 2) *
          Φ (t 0 1) (t 1 2) ∧
      braid (t 0 1 + t 0 2) =
        Φ (t 0 2) (t 1 2) * braid (t 0 2) * Φ (t 0 1) (t 0 2) * braid (t 0 1) *
          Φ (t 1 2) (t 0 1) :=
  ⟨fun h ↦ ⟨h.inv, h.pentagon, h.hex₁, h.hex₂⟩, fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

/-- The trivial pair $(\Phi \equiv 1, \mathrm{braid} \equiv 1)$ satisfies all Drinfeld associator
axioms on every ring $A$ and 4-strand generator family $t$. -/
theorem isDrinfeldAssociator_one {A : Type*} [Ring A] (t : Fin 4 → Fin 4 → A) :
    IsDrinfeldAssociator (fun _ _ ↦ (1 : A)) (fun _ ↦ (1 : A)) t :=
  ⟨mul_one 1, isPentagon_one t, by simp, by simp⟩

/-- Non-degenerate non-commutativity witness on 3 strands of dimension 2 over $\mathbb{Q}$:
$[t_{01}, t_{12}] \ne 0$ for `swapPairOp` on `(Fin 3 → Fin 2) → ℚ`. -/
theorem swapPairOp_three_two_noncomm :
    swapPairOp (K := ℚ) (α := Fin 2) (n := 3) 0 1 *
        swapPairOp (K := ℚ) (α := Fin 2) (n := 3) 1 2 ≠
      swapPairOp (K := ℚ) (α := Fin 2) (n := 3) 1 2 *
        swapPairOp (K := ℚ) (α := Fin 2) (n := 3) 0 1 := by
  intro h
  let f : (Fin 3 → Fin 2) → ℚ := fun x ↦ if x 0 = 1 then 1 else 0
  have hev := congrFun (congrArg (fun T : Module.End ℚ ((Fin 3 → Fin 2) → ℚ) ↦ T f) h) ![0, 1, 0]
  simp [mul_apply_eq_comp, f, Equiv.swap_apply_def] at hev

/-- Non-trivial KZ flatness witness on $n = 3$, $d = 2$ over $\mathbb{Q}$ at $z = (0, 1, 3)$ and
$\kappa = 1$: the connection forms $A_0(z)$ and $A_1(z)$ commute while $A_0(z) \ne 0$. -/
theorem kzConnection_swapPairOp_three_two_flat :
    let z : Fin 3 → ℚ := ![0, 1, 3]
    Commute (kzConnection (1 : ℚ) (swapPairOp (K := ℚ) (α := Fin 2) (n := 3)) z 0)
        (kzConnection (1 : ℚ) (swapPairOp (K := ℚ) (α := Fin 2) (n := 3)) z 1) ∧
      kzConnection (1 : ℚ) (swapPairOp (K := ℚ) (α := Fin 2) (n := 3)) z 0 ≠ 0 := by
  intro z
  have hz : Function.Injective z := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp [z] at hab ⊢
  refine ⟨kzConnection_commute (isInfinitesimalBraid_swapPairOp 3) 1 hz 0 1, fun h0 ↦ ?_⟩
  let f : (Fin 3 → Fin 2) → ℚ := fun x ↦ if x 0 = 1 then 1 else 0
  have hev := congrFun (congrArg (fun T : Module.End ℚ ((Fin 3 → Fin 2) → ℚ) ↦ T f) h0) ![0, 1, 0]
  simp [kzConnection_def, Fin.sum_univ_three, f, z] at hev

end DrinfeldAssociator

end QuantumKZ
