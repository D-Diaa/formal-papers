module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.FieldTheory.RatFunc.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import TauCeti.FieldTheory.FunctionField.Basic
public import TauCeti.FieldTheory.FunctionField.Place.Basic

import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.RingTheory.EuclideanDomain
import Mathlib.RingTheory.Trace.Basic
import Mathlib.RingTheory.Trace.Defs

/-!
# Pohst–Zassenhaus Round-2 Maximal Order Algorithm and Trace-Cramer Degree Bounds over `E[X]`

This module formalizes the Pohst–Zassenhaus Round-2 algorithm for computing the integral closure
`𝒪 = integralClosure E[X] K` of a univariate polynomial ring `E[X]` over a finite field `E` in a
finite separable extension `K / E(X)`, together with the trace-Cramer coordinate degree bound for
Riemann–Roch spaces `ℒ(r · P_∞)` when `∞` is totally ramified.

Given an `E[X]`-order `A ⊆ 𝒪` presented by a `E(X)`-basis `v : Fin D → K` with multiplication
tensor `T : Fin D → Fin D → Fin D → E[X]` and discriminant polynomial `Δ(T) ∈ E[X]`:
* the `(X - α)`-radical `I_α` is pulled back from the nilradical of `A / (X - α) A`, computed as
  the kernel of the `E`-linear Frobenius iterate `a ↦ a ^ (|E| ^ e)` for `|E| ^ e ≥ D`;
* the multiplier order `A' = {z ∈ K | z · I_α ⊆ I_α}` satisfies `A ⊆ A' ⊆ 𝒪 ∩ (X - α)⁻¹ A` and is
  explicitly cut out by a finite-field linear system using only `T(α)` and `T'(α)`;
* strict enlargement `A' ⊃neq A` divides `Δ(T)` by `(X - α) ^ (2 r)` (`r = dim_E (A' / A) ≥ 1`);
* `A' = A` characterizes `(X - α)`-local maximality (Pohst–Zassenhaus criterion), and local
  maximality at every linear factor of `Δ(T)` implies global maximality `A = 𝒪`;
* when `P_∞` is the unique place of `K / E` over `X = ∞`, every `f = ∑ p_j(X) v_j ∈ 𝒪` with
  `-ord_{P_∞}(f) ≤ r` satisfies `deg(p_j) ≤ 3 L_0 + r`, where `L_0 = max_i (-ord_{P_∞}(v_i))`.

## Main definitions

* `PaperLib.RingTheory.IsOrderBasis`: an `E[X]`-order basis `v : Fin D → K` with multiplication
  tensor `T : Fin D → Fin D → Fin D → E[X]` lying in `integralClosure E[X] K`.
* `PaperLib.RingTheory.tracePoly`, `PaperLib.RingTheory.gramPoly`, `PaperLib.RingTheory.discPoly`:
  trace, Gram matrix, and discriminant polynomial of an order multiplication tensor.
* `PaperLib.RingTheory.mulAt` and `PaperLib.RingTheory.derivMulAt`: the fiber algebra product at
  `α` and its derivative bilinear form.
* `PaperLib.RingTheory.radicalSubspace`: the kernel of `a ↦ a ^ (|E| ^ e)` in the fiber algebra.
* `PaperLib.RingTheory.multiplierSubspace`: the linear subspace of `E^D` representing
  `(X - α) · (A' / A)` in the Round-2 step.

## Main results

* `PaperLib.RingTheory.IsOrderBasis.discPoly_ne_zero` and
  `PaperLib.RingTheory.IsOrderBasis.discPoly_mul_mem_span`: nonvanishing of the discriminant and
  Cramer containment `Δ(T) · 𝒪 ⊆ A`.
* `PaperLib.RingTheory.IsOrderBasis.local_maximality_of_multiplierSubspace_eq_bot`: the
  Pohst–Zassenhaus local maximality theorem (`U = ⊥ ⟹ A` is `(X - α)`-saturated in `𝒪`).
* `PaperLib.RingTheory.IsOrderBasis.eq_integralClosure_of_forall_multiplierSubspace_eq_bot`:
  global maximality when `Δ(T)` splits over a finite set `S` at which `U_α = ⊥`.
* `PaperLib.RingTheory.IsOrderBasis.updateBasis`: basis update along `C ∈ GL_D(E)` dividing the
  first `r` basis vectors by `X - α`, preserving `IsOrderBasis` and dropping `deg Δ` by `2 r`.
* `PaperLib.RingTheory.natDegree_coord_le_of_ord_ge`: trace-Cramer coordinate degree bound
  `deg(p_j) ≤ 3 L_0 + r` for functions in `ℒ(r · P_∞)`.

## References

* Henri Cohen, *A Course in Computational Algebraic Number Theory*, GTM 138, Springer, 1993,
  Section 6.1 (Theorem 6.1.3 and Algorithm 6.1.8, Pohst–Zassenhaus Round 2).
* Michael Pohst and Hans Zassenhaus, *Algorithmic Algebraic Number Theory*, Cambridge University
  Press, 1989, Chapter 6.
-/

public section

open Polynomial Matrix TauCeti
open scoped BigOperators

namespace PaperLib.RingTheory

/-! ### 1. Polynomial-Ring Order Bases, Trace Matrix, and Discriminant -/

section OrderBasis

variable {E K : Type*} [Field E] [Field K]
variable [Algebra E K] [Algebra E[X] K] [Algebra (RatFunc E) K]
variable [IsScalarTower E E[X] K] [IsScalarTower E[X] (RatFunc E) K]

/-- An `E[X]`-order basis of rank `D` inside `integralClosure E[X] K` with explicit polynomial
multiplication tensor `T : Fin D → Fin D → Fin D → E[X]`. -/
structure IsOrderBasis {D : ℕ} (v : Fin D → K) (T : Fin D → Fin D → Fin D → E[X]) : Prop where
  /-- The vectors `v` are linearly independent over `E(X)`. -/
  linearIndependent : LinearIndependent (RatFunc E) v
  /-- The vectors `v` span `K` over `E(X)`. -/
  span_eq_top : Submodule.span (RatFunc E) (Set.range v) = ⊤
  /-- Every basis vector is integral over `E[X]`. -/
  mem_integralClosure : ∀ i : Fin D, v i ∈ integralClosure E[X] K
  /-- The multiplication table `v_i * v_j = ∑_k T_{i,j,k}(X) v_k`. -/
  mul_eq : ∀ i j : Fin D, v i * v j = ∑ k : Fin D, algebraMap E[X] K (T i j k) * v k
  /-- `1` lies in the `E[X]`-span of `v`. -/
  one_mem_span : (1 : K) ∈ Submodule.span E[X] (Set.range v)

/-- The polynomial trace `Tr(v_k) = ∑_l T_{k,l,l}` of basis element `v_k`. -/
@[expose]
noncomputable def tracePoly {D : ℕ} (T : Fin D → Fin D → Fin D → E[X]) (k : Fin D) : E[X] :=
  ∑ l : Fin D, T k l l

theorem tracePoly_eq_sum {D : ℕ} (T : Fin D → Fin D → Fin D → E[X]) (k : Fin D) :
    tracePoly T k = ∑ l : Fin D, T k l l := rfl

/-- The polynomial Gram matrix `G_{i,j} = Tr(v_i v_j) = ∑_k T_{i,j,k} Tr(v_k)`. -/
@[expose]
noncomputable def gramPoly {D : ℕ} (T : Fin D → Fin D → Fin D → E[X]) (i j : Fin D) : E[X] :=
  ∑ k : Fin D, T i j k * tracePoly T k

theorem gramPoly_eq_sum {D : ℕ} (T : Fin D → Fin D → Fin D → E[X]) (i j : Fin D) :
    gramPoly T i j = ∑ k : Fin D, T i j k * tracePoly T k := rfl

/-- The discriminant polynomial `Δ(T) = det(gramPoly T) ∈ E[X]`. -/
@[expose]
noncomputable def discPoly {D : ℕ} (T : Fin D → Fin D → Fin D → E[X]) : E[X] :=
  (Matrix.of (gramPoly T)).det

theorem discPoly_eq_det {D : ℕ} (T : Fin D → Fin D → Fin D → E[X]) :
    discPoly T = (Matrix.of (gramPoly T)).det := rfl

theorem map_discPoly {D : ℕ} {R : Type*} [CommRing R] (f : E[X] →+* R)
    (T : Fin D → Fin D → Fin D → E[X]) :
    f (discPoly T) = (Matrix.of fun i j => f (gramPoly T i j)).det := by
  rw [discPoly, RingHom.map_det]
  rfl

namespace IsOrderBasis

variable {D : ℕ} {v : Fin D → K} {T : Fin D → Fin D → Fin D → E[X]}

/-- The `E(X)`-module basis of `K` determined by `IsOrderBasis`. -/
noncomputable def ratFuncBasis (h : IsOrderBasis (E := E) v T) :
    Module.Basis (Fin D) (RatFunc E) K :=
  Module.Basis.mk h.linearIndependent h.span_eq_top.ge

omit [Algebra E K] [IsScalarTower E E[X] K] [IsScalarTower E[X] (RatFunc E) K] in
@[simp]
theorem ratFuncBasis_apply (h : IsOrderBasis (E := E) v T) (i : Fin D) :
    h.ratFuncBasis i = v i := by
  simp [ratFuncBasis]

/-- The `E[X]`-subalgebra spanned by `v`. -/
noncomputable def orderSubalgebra (h : IsOrderBasis (E := E) v T) : Subalgebra E[X] K where
  carrier := Submodule.span E[X] (Set.range v)
  mul_mem' := by
    intro a b ha hb
    refine Submodule.span_induction (p := fun x _ => x * b ∈ Submodule.span E[X] (Set.range v))
      ?_ (by simp) (fun x y _ _ hx hy => by rw [add_mul]; exact add_mem hx hy)
      (fun r x _ hx => by rw [Algebra.smul_mul_assoc]; exact Submodule.smul_mem _ r hx) ha
    rintro _ ⟨i, rfl⟩
    refine Submodule.span_induction (p := fun y _ => v i * y ∈ Submodule.span E[X] (Set.range v))
      ?_ (by simp) (fun x y _ _ hx hy => by rw [mul_add]; exact add_mem hx hy)
      (fun r x _ hx => by rw [Algebra.mul_smul_comm]; exact Submodule.smul_mem _ r hx) hb
    rintro _ ⟨j, rfl⟩
    rw [h.mul_eq i j]
    refine Submodule.sum_mem _ fun k _ => ?_
    rw [← Algebra.smul_def]
    exact Submodule.smul_mem _ (T i j k) (Submodule.subset_span ⟨k, rfl⟩)
  one_mem' := h.one_mem_span
  add_mem' := fun ha hb => add_mem ha hb
  zero_mem' := Submodule.zero_mem _
  algebraMap_mem' := fun r => by
    rw [← mul_one (algebraMap E[X] K r), ← Algebra.smul_def]
    exact Submodule.smul_mem _ r h.one_mem_span

omit [Algebra E K] [IsScalarTower E E[X] K] [IsScalarTower E[X] (RatFunc E) K] in
theorem mem_orderSubalgebra_iff (h : IsOrderBasis (E := E) v T) {z : K} :
    z ∈ h.orderSubalgebra ↔ z ∈ Submodule.span E[X] (Set.range v) := Iff.rfl

omit [Algebra E K] [IsScalarTower E E[X] K] [IsScalarTower E[X] (RatFunc E) K] in
/-- Every element of the `E[X]`-order spanned by `v` is integral over `E[X]`. -/
theorem orderSubalgebra_le_integralClosure (h : IsOrderBasis (E := E) v T) :
    h.orderSubalgebra ≤ integralClosure E[X] K := by
  intro z hz
  change z ∈ Submodule.span E[X] (Set.range v) at hz
  refine Submodule.span_induction (p := fun x _ => x ∈ integralClosure E[X] K)
    ?_ (zero_mem _) (fun _ _ _ _ hx hy => add_mem hx hy)
    (fun r x _ hx => by
      rw [Algebra.smul_def]
      exact mul_mem (algebraMap_mem (integralClosure E[X] K) r) hx) hz
  rintro _ ⟨i, rfl⟩
  exact h.mem_integralClosure i

omit [Algebra E K] [IsScalarTower E E[X] K] in
/-- `v` is linearly independent over `E[X]`, so every element of `A` has unique coordinates in
`Fin D → E[X]`. -/
theorem linearIndependent_poly (h : IsOrderBasis (E := E) v T) :
    LinearIndependent E[X] v := by
  refine Fintype.linearIndependent_iff.mpr fun g hg => ?_
  have hg' : ∑ i : Fin D, algebraMap E[X] (RatFunc E) (g i) • v i = 0 := by
    simpa [Algebra.smul_def, IsScalarTower.algebraMap_apply E[X] (RatFunc E) K] using hg
  have hzero := Fintype.linearIndependent_iff.mp h.linearIndependent _ hg'
  intro i
  exact (map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective E[X] (RatFunc E))).mp (hzero i)

omit [Algebra E K] [IsScalarTower E E[X] K] [IsScalarTower E[X] (RatFunc E) K] in
theorem mem_orderSubalgebra_iff_exists_poly (h : IsOrderBasis (E := E) v T) {z : K} :
    z ∈ h.orderSubalgebra ↔ ∃ p : Fin D → E[X], z = ∑ i : Fin D, algebraMap E[X] K (p i) * v i := by
  rw [mem_orderSubalgebra_iff, Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨p, hp⟩
    exact ⟨p, by simpa [Algebra.smul_def] using hp.symm⟩
  · rintro ⟨p, rfl⟩
    exact ⟨p, by simp [Algebra.smul_def]⟩

omit [Algebra E K] [IsScalarTower E E[X] K] in
/-- The `E(X)`-trace of `v k` equals `tracePoly T k`. -/
theorem trace_eq_tracePoly (h : IsOrderBasis (E := E) v T) (k : Fin D) :
    Algebra.trace (RatFunc E) K (v k) = algebraMap E[X] (RatFunc E) (tracePoly T k) := by
  let b := h.ratFuncBasis
  rw [Algebra.trace_eq_matrix_trace b, Matrix.trace]
  simp only [tracePoly, map_sum, Matrix.diag_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Algebra.leftMulMatrix_eq_repr_mul, h.ratFuncBasis_apply, h.mul_eq k l]
  have hsum : (∑ j : Fin D, algebraMap E[X] K (T k l j) * v j) =
      ∑ j : Fin D, algebraMap E[X] (RatFunc E) (T k l j) • b j := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [h.ratFuncBasis_apply, Algebra.smul_def, IsScalarTower.algebraMap_apply E[X] (RatFunc E) K]
  rw [hsum, map_sum, Finset.sum_apply']
  simp only [LinearEquiv.map_smul, b.repr_self, Finsupp.smul_apply, smul_eq_mul,
    Finsupp.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]

omit [Algebra E K] [IsScalarTower E E[X] K] in
/-- The `E(X)`-trace of `v i * v j` equals `gramPoly T i j`. -/
theorem trace_mul_eq_gramPoly (h : IsOrderBasis (E := E) v T) (i j : Fin D) :
    Algebra.trace (RatFunc E) K (v i * v j) = algebraMap E[X] (RatFunc E) (gramPoly T i j) := by
  rw [h.mul_eq i j, map_sum, gramPoly, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [IsScalarTower.algebraMap_apply E[X] (RatFunc E) K, ← Algebra.smul_def, map_smul,
    smul_eq_mul, h.trace_eq_tracePoly k, map_mul]

omit [Algebra E K] [IsScalarTower E E[X] K] in
/-- In a separable extension `K / E(X)`, `discPoly T` is nonzero. -/
theorem discPoly_ne_zero [Algebra.IsSeparable (RatFunc E) K] (h : IsOrderBasis (E := E) v T) :
    discPoly T ≠ 0 := by
  have : FiniteDimensional (RatFunc E) K := Module.Finite.of_basis h.ratFuncBasis
  have hnd := traceForm_nondegenerate (RatFunc E) K
  have hdet : (Matrix.of fun i j => Algebra.trace (RatFunc E) K (v i * v j)).det ≠ 0 := by
    have hgram : (Matrix.of fun i j => Algebra.trace (RatFunc E) K (v i * v j)) =
        LinearMap.BilinForm.toMatrix h.ratFuncBasis (Algebra.traceForm (RatFunc E) K) := by
      ext i j
      simp [LinearMap.BilinForm.toMatrix_apply, Algebra.traceForm_apply]
    rw [hgram]
    exact (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero h.ratFuncBasis).mp hnd
  have hmap : algebraMap E[X] (RatFunc E) (discPoly T) =
      (Matrix.of fun i j => Algebra.trace (RatFunc E) K (v i * v j)).det := by
    rw [discPoly, RingHom.map_det]
    congr 1
    ext i j
    simp [h.trace_mul_eq_gramPoly]
  intro h0
  rw [h0, map_zero] at hmap
  exact hdet hmap.symm

omit [Algebra E K] [IsScalarTower E E[X] K] in
/-- For any element `z ∈ integralClosure E[X] K`, `Algebra.trace (RatFunc E) K z` lies in the
image of `E[X]`. -/
theorem exists_algebraMap_eq_trace_of_mem_integralClosure (h : IsOrderBasis (E := E) v T)
    {z : K} (hz : z ∈ integralClosure E[X] K) :
    ∃ p : E[X], algebraMap E[X] (RatFunc E) p = Algebra.trace (RatFunc E) K z := by
  have : FiniteDimensional (RatFunc E) K := Module.Finite.of_basis h.ratFuncBasis
  have hint : IsIntegral E[X] (Algebra.trace (RatFunc E) K z) :=
    Algebra.isIntegral_trace (R := E[X]) (L := RatFunc E) (F := K) hz
  exact IsIntegrallyClosed.isIntegral_iff.mp hint

omit [Algebra E K] [IsScalarTower E E[X] K] in
/-- **Cramer containment:** `discPoly T * z ∈ A` for every `z ∈ integralClosure E[X] K`. -/
theorem discPoly_mul_mem_span (h : IsOrderBasis (E := E) v T)
    {z : K} (hz : z ∈ integralClosure E[X] K) :
    algebraMap E[X] K (discPoly T) * z ∈ h.orderSubalgebra := by
  let b := h.ratFuncBasis
  let c : Fin D → RatFunc E := fun j => b.repr z j
  have hz_eq : z = ∑ j : Fin D, algebraMap (RatFunc E) K (c j) * v j := by
    have hsum := (b.sum_repr z).symm
    refine hsum.trans (Finset.sum_congr rfl fun j _ => ?_)
    rw [Algebra.smul_def, h.ratFuncBasis_apply]
  -- For each `i`, `trace (v i * z) ∈ E[X]`.
  have htr_mem : ∀ i : Fin D, ∃ r : E[X],
      algebraMap E[X] (RatFunc E) r = Algebra.trace (RatFunc E) K (v i * z) := fun i =>
    h.exists_algebraMap_eq_trace_of_mem_integralClosure (mul_mem (h.mem_integralClosure i) hz)
  choose r hr using htr_mem
  let G : Matrix (Fin D) (Fin D) E[X] := Matrix.of (gramPoly T)
  let Gf : Matrix (Fin D) (Fin D) (RatFunc E) := G.map (algebraMap E[X] (RatFunc E))
  have hGmul : Gf *ᵥ c = fun i => algebraMap E[X] (RatFunc E) (r i) := by
    ext i
    rw [hr i, Matrix.mulVec, dotProduct]
    conv_rhs => rw [hz_eq, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_left_comm, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm (c j)]
    simp [Gf, G, h.trace_mul_eq_gramPoly]
  have hcramer : ∀ j : Fin D,
      algebraMap E[X] (RatFunc E) ((G.adjugate *ᵥ r) j) =
        algebraMap E[X] (RatFunc E) (discPoly T) * c j := by
    have h1 : Gf.adjugate *ᵥ (Gf *ᵥ c) = Gf.det • c := by
      rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
    have h2 : Gf.adjugate = G.adjugate.map (algebraMap E[X] (RatFunc E)) :=
      (RingHom.map_adjugate (algebraMap E[X] (RatFunc E)) G).symm
    have h3 : Gf.det = algebraMap E[X] (RatFunc E) (discPoly T) :=
      (RingHom.map_det (algebraMap E[X] (RatFunc E)) G).symm
    intro j
    have hj := congrFun h1 j
    rw [hGmul, h2, h3] at hj
    simpa [Matrix.mulVec, dotProduct, map_sum, map_mul] using hj
  rw [h.mem_orderSubalgebra_iff_exists_poly]
  refine ⟨G.adjugate *ᵥ r, ?_⟩
  rw [hz_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [IsScalarTower.algebraMap_apply E[X] (RatFunc E) K, ← mul_assoc, ← map_mul, ← hcramer j,
    ← IsScalarTower.algebraMap_apply E[X] (RatFunc E) K]

end IsOrderBasis

end OrderBasis

/-! ### 2. Fiber Algebra, Radical, and Multiplier Subspace at `X - C α` -/

private theorem algebraMap_C_eq {E K : Type*} [Field E] [Field K] [Algebra E K] [Algebra E[X] K]
    [IsScalarTower E E[X] K] (c : E) :
    algebraMap E[X] K (Polynomial.C c) = algebraMap E K c := by
  rw [← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply E E[X] K]

private theorem algebraMap_poly_injective {E K : Type*} [Field E] [Field K]
    [Algebra E[X] K] [Algebra (RatFunc E) K] [IsScalarTower E[X] (RatFunc E) K] :
    Function.Injective (algebraMap E[X] K) := by
  rw [IsScalarTower.algebraMap_eq E[X] (RatFunc E) K]
  exact (algebraMap (RatFunc E) K).injective.comp
    (FaithfulSMul.algebraMap_injective E[X] (RatFunc E))

private theorem eval_sum_eq {E ι : Type*} [Field E] (s : Finset ι) (f : ι → E[X]) (α : E) :
    (∑ i ∈ s, f i).eval α = ∑ i ∈ s, (f i).eval α :=
  map_sum (Polynomial.evalRingHom α) f s

section RoundTwoStep

variable {E K : Type*} [Field E] [Field K]
variable [Algebra E K] [Algebra E[X] K] [Algebra (RatFunc E) K]
variable [IsScalarTower E E[X] K] [IsScalarTower E[X] (RatFunc E) K]

/-- Multiplication in the fiber `E`-algebra `A / (X - α) A ≃ E^D` defined by `T(α)`. -/
@[expose]
def mulAt {D : ℕ} (T : Fin D → Fin D → Fin D → E[X]) (α : E) (a b : Fin D → E) : Fin D → E :=
  fun k => ∑ i : Fin D, ∑ j : Fin D, (T i j k).eval α * a i * b j

theorem mulAt_apply {D : ℕ} (T : Fin D → Fin D → Fin D → E[X]) (α : E) (a b : Fin D → E)
    (k : Fin D) :
    mulAt T α a b k = ∑ i : Fin D, ∑ j : Fin D, (T i j k).eval α * a i * b j := rfl

@[simp]
theorem mulAt_zero_left {D : ℕ} (T : Fin D → Fin D → Fin D → E[X]) (α : E) (b : Fin D → E) :
    mulAt T α 0 b = 0 := by
  ext k; simp [mulAt]

@[simp]
theorem mulAt_zero_right {D : ℕ} (T : Fin D → Fin D → Fin D → E[X]) (α : E) (a : Fin D → E) :
    mulAt T α a 0 = 0 := by
  ext k; simp [mulAt]

theorem mulAt_add_left {D : ℕ} (T : Fin D → Fin D → Fin D → E[X]) (α : E)
    (a₁ a₂ b : Fin D → E) :
    mulAt T α (a₁ + a₂) b = mulAt T α a₁ b + mulAt T α a₂ b := by
  ext k
  simp only [mulAt, Pi.add_apply]
  simp_rw [mul_add, add_mul, Finset.sum_add_distrib]

theorem mulAt_smul_left {D : ℕ} (T : Fin D → Fin D → Fin D → E[X]) (α : E) (c : E)
    (a b : Fin D → E) :
    mulAt T α (c • a) b = c • mulAt T α a b := by
  ext k
  simp only [mulAt, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- Derivative bilinear form `(a, b) ↦ (k ↦ ∑_{i,j} (T_{i,j,k})'(α) a_i b_j)` for the Round-2
multiplier test at `α`. -/
@[expose]
noncomputable def derivMulAt {D : ℕ} (T : Fin D → Fin D → Fin D → E[X]) (α : E)
    (a b : Fin D → E) : Fin D → E :=
  fun k => ∑ i : Fin D, ∑ j : Fin D, (T i j k).derivative.eval α * a i * b j

theorem derivMulAt_apply {D : ℕ} (T : Fin D → Fin D → Fin D → E[X]) (α : E) (a b : Fin D → E)
    (k : Fin D) :
    derivMulAt T α a b k =
      ∑ i : Fin D, ∑ j : Fin D, (T i j k).derivative.eval α * a i * b j := rfl

@[simp]
theorem derivMulAt_zero_left {D : ℕ} (T : Fin D → Fin D → Fin D → E[X]) (α : E) (b : Fin D → E) :
    derivMulAt T α 0 b = 0 := by
  ext k; simp [derivMulAt]

theorem derivMulAt_add_left {D : ℕ} (T : Fin D → Fin D → Fin D → E[X]) (α : E)
    (a₁ a₂ b : Fin D → E) :
    derivMulAt T α (a₁ + a₂) b = derivMulAt T α a₁ b + derivMulAt T α a₂ b := by
  ext k
  simp only [derivMulAt, Pi.add_apply]
  simp_rw [mul_add, add_mul, Finset.sum_add_distrib]

theorem derivMulAt_smul_left {D : ℕ} (T : Fin D → Fin D → Fin D → E[X]) (α : E) (c : E)
    (a b : Fin D → E) :
    derivMulAt T α (c • a) b = c • derivMulAt T α a b := by
  ext k
  simp only [derivMulAt, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- Evaluation `p ↦ (i ↦ (p i).eval α)` of polynomial coordinates at `α`. -/
@[expose]
def evalCoords {D : ℕ} (α : E) (p : Fin D → E[X]) : Fin D → E :=
  fun i => (p i).eval α

theorem evalCoords_apply {D : ℕ} (α : E) (p : Fin D → E[X]) (i : Fin D) :
    evalCoords α p i = (p i).eval α := rfl

@[simp]
theorem evalCoords_C {D : ℕ} (α : E) (u : Fin D → E) :
    evalCoords α (fun i => C (u i)) = u := by
  ext i; simp [evalCoords]

theorem X_sub_C_dvd_sub_C_evalCoords {D : ℕ} (α : E) (p : Fin D → E[X]) (i : Fin D) :
    (X - C α) ∣ p i - C (evalCoords α p i) :=
  Polynomial.dvd_iff_isRoot.mpr (by simp [evalCoords])

/-- Lift constant coordinates `u : Fin D → E` into `A` as `∑ i, u_i • v_i`. -/
@[expose]
def liftCoords {D : ℕ} (v : Fin D → K) (u : Fin D → E) : K :=
  ∑ i : Fin D, algebraMap E K (u i) * v i

omit [Algebra E[X] K] [Algebra (RatFunc E) K] [IsScalarTower E E[X] K]
  [IsScalarTower E[X] (RatFunc E) K] in
theorem liftCoords_eq_sum {D : ℕ} (v : Fin D → K) (u : Fin D → E) :
    liftCoords (E := E) v u = ∑ i : Fin D, algebraMap E K (u i) * v i := rfl

omit [Algebra E[X] K] [Algebra (RatFunc E) K] [IsScalarTower E E[X] K]
  [IsScalarTower E[X] (RatFunc E) K] in
@[simp]
theorem liftCoords_zero {D : ℕ} (v : Fin D → K) :
    liftCoords (E := E) v 0 = 0 := by
  simp [liftCoords]

omit [IsScalarTower E[X] (RatFunc E) K] in
theorem liftCoords_mem_orderSubalgebra {D : ℕ} {v : Fin D → K} {T : Fin D → Fin D → Fin D → E[X]}
    (h : IsOrderBasis (E := E) v T) (u : Fin D → E) :
    liftCoords (E := E) v u ∈ h.orderSubalgebra := by
  rw [h.mem_orderSubalgebra_iff_exists_poly]
  refine ⟨fun i => C (u i), ?_⟩
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [algebraMap_C_eq]

omit [Algebra E K] [IsScalarTower E E[X] K] [IsScalarTower E[X] (RatFunc E) K] in
/-- Product of two polynomial-coordinate combinations in `A` is given by tensor contraction. -/
theorem mul_sum_poly {D : ℕ} {v : Fin D → K} {T : Fin D → Fin D → Fin D → E[X]}
    (h : IsOrderBasis (E := E) v T) (p q : Fin D → E[X]) :
    (∑ i : Fin D, algebraMap E[X] K (p i) * v i) *
      (∑ j : Fin D, algebraMap E[X] K (q j) * v j) =
      ∑ k : Fin D, algebraMap E[X] K (∑ i : Fin D, ∑ j : Fin D, p i * q j * T i j k) * v k := by
  rw [Finset.sum_mul]
  have h1 : ∀ i : Fin D,
      (algebraMap E[X] K (p i) * v i) * (∑ j : Fin D, algebraMap E[X] K (q j) * v j) =
      ∑ j : Fin D, ∑ k : Fin D, algebraMap E[X] K (p i * q j * T i j k) * v k := by
    intro i
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_mul_mul_comm, ← map_mul, h.mul_eq i j, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by rw [← mul_assoc, ← map_mul]
  simp_rw [h1]
  conv_lhs =>
    arg 2; ext i
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum, Finset.sum_mul]

/-- The quotient `A ⧸ (X - C α) A` as a commutative `E`-algebra is isomorphic to `(Fin D → E)`
with product `mulAt T α`; in particular, evaluation at `α` turns `A`-multiplication into
`mulAt T α`. -/
theorem evalCoords_mul {D : ℕ} (T : Fin D → Fin D → Fin D → E[X]) (α : E)
    (p q : Fin D → E[X]) :
    evalCoords α (fun k => ∑ i : Fin D, ∑ j : Fin D, p i * q j * T i j k) =
      mulAt T α (evalCoords α p) (evalCoords α q) := by
  ext k
  simp only [evalCoords, mulAt, eval_sum_eq, Polynomial.eval_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- When `mulAt T α u w = 0`, the polynomial coordinates `r_k = ∑_{i,j} C(u_i) C(w_j) T_{i,j,k}`
vanish at `α`, and dividing by `X - C α` evaluates at `α` to `derivMulAt T α u w`. -/
theorem exists_div_X_sub_C_and_eval_eq_derivMulAt {D : ℕ}
    (T : Fin D → Fin D → Fin D → E[X]) (α : E) {u w : Fin D → E}
    (h0 : mulAt T α u w = 0) :
    ∃ q : Fin D → E[X],
      (∀ k : Fin D, (X - C α) * q k = ∑ i : Fin D, ∑ j : Fin D, C (u i) * C (w j) * T i j k) ∧
      evalCoords α q = derivMulAt T α u w := by
  have heval0 : ∀ k : Fin D,
      (∑ i : Fin D, ∑ j : Fin D, C (u i) * C (w j) * T i j k).eval α = 0 := by
    intro k
    have hk := congrFun h0 k
    simp only [eval_sum_eq, Polynomial.eval_mul, Polynomial.eval_C]
    simp only [mulAt, Pi.zero_apply] at hk
    rw [← hk]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hdvd : ∀ k : Fin D,
      (X - C α) ∣ ∑ i : Fin D, ∑ j : Fin D, C (u i) * C (w j) * T i j k := fun k =>
    Polynomial.dvd_iff_isRoot.mpr (heval0 k)
  choose q hq using hdvd
  refine ⟨q, fun k => (hq k).symm, ?_⟩
  ext k
  have hderiv := congrArg Polynomial.derivative (hq k)
  rw [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
    Polynomial.derivative_C, sub_zero, one_mul] at hderiv
  have hev := congrArg (Polynomial.eval α) hderiv
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C, sub_self, zero_mul, add_zero] at hev
  rw [evalCoords, ← hev]
  simp only [derivMulAt, map_sum, Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul,
    mul_zero, zero_add, eval_sum_eq, Polynomial.eval_mul, Polynomial.eval_C]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- The ideal `I_α` of `A` consisting of elements nilpotent modulo `(X - C α) A`:
`z ∈ I_α ↔ z ∈ A ∧ ∃ k ≥ 1, z ^ k ∈ (X - C α) • A`. -/
@[expose] def piRadical {D : ℕ} {v : Fin D → K} {T : Fin D → Fin D → Fin D → E[X]}
    (h : IsOrderBasis (E := E) v T) (α : E) : Ideal h.orderSubalgebra where
  carrier := {z : h.orderSubalgebra |
    ∃ k : ℕ, ∃ w : h.orderSubalgebra, (z : K) ^ k = algebraMap E[X] K (X - C α) * (w : K)}
  add_mem' := by
    rintro a b ⟨k₁, w₁, h₁⟩ ⟨k₂, w₂, h₂⟩
    refine ⟨k₁ + k₂, ?_⟩
    -- Binomial expansion: every term has either `a^i` (`i ≥ k₁`) or `b^j` (`j ≥ k₂`).
    have hbin : ((a : K) + (b : K)) ^ (k₁ + k₂) =
        ∑ i ∈ Finset.range (k₁ + k₂ + 1),
          ((k₁ + k₂).choose i : K) * (a : K) ^ i * (b : K) ^ (k₁ + k₂ - i) := by
      rw [add_pow]
      refine Finset.sum_congr rfl fun i _ => by ring
    have hterm : ∀ i ∈ Finset.range (k₁ + k₂ + 1), ∃ w : h.orderSubalgebra,
        ((k₁ + k₂).choose i : K) * (a : K) ^ i * (b : K) ^ (k₁ + k₂ - i) =
          algebraMap E[X] K (X - C α) * (w : K) := by
      intro i hi
      by_cases hk : k₁ ≤ i
      · refine ⟨((k₁ + k₂).choose i : h.orderSubalgebra) * w₁ * a ^ (i - k₁) *
            b ^ (k₁ + k₂ - i), ?_⟩
        simp only [Subalgebra.coe_mul, Subalgebra.coe_pow]
        have hnc : (((k₁ + k₂).choose i : h.orderSubalgebra) : K) = ((k₁ + k₂).choose i : K) :=
          map_natCast h.orderSubalgebra.val _
        rw [hnc]
        have hpow : (a : K) ^ i = (a : K) ^ k₁ * (a : K) ^ (i - k₁) := by
          rw [← pow_add, Nat.add_sub_of_le hk]
        rw [hpow, h₁]
        ring
      · have hk2 : k₂ ≤ k₁ + k₂ - i := by omega
        refine ⟨((k₁ + k₂).choose i : h.orderSubalgebra) * a ^ i * w₂ *
            b ^ (k₁ + k₂ - i - k₂), ?_⟩
        simp only [Subalgebra.coe_mul, Subalgebra.coe_pow]
        have hnc : (((k₁ + k₂).choose i : h.orderSubalgebra) : K) = ((k₁ + k₂).choose i : K) :=
          map_natCast h.orderSubalgebra.val _
        rw [hnc]
        have hpow : (b : K) ^ (k₁ + k₂ - i) = (b : K) ^ k₂ * (b : K) ^ (k₁ + k₂ - i - k₂) := by
          rw [← pow_add, Nat.add_sub_of_le hk2]
        rw [hpow, h₂]
        ring
    choose wf hwf using hterm
    refine ⟨∑ i ∈ Finset.range (k₁ + k₂ + 1),
        if hi : i ∈ Finset.range (k₁ + k₂ + 1) then wf i hi else 0, ?_⟩
    push_cast
    rw [hbin, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => by simp [hi, hwf i hi]
  zero_mem' := ⟨1, 0, by simp⟩
  smul_mem' := by
    rintro c a ⟨k, w, hw⟩
    refine ⟨k, c ^ k * w, ?_⟩
    change ((c : K) * (a : K)) ^ k = _
    simp only [Subalgebra.coe_mul, Subalgebra.coe_pow]
    rw [mul_pow, hw]
    ring

omit [Algebra E K] [IsScalarTower E E[X] K] [IsScalarTower E[X] (RatFunc E) K] in
/-- Every multiple of `X - C α` in `A` lies in `piRadical h α`. -/
theorem pi_mul_mem_piRadical {D : ℕ} {v : Fin D → K} {T : Fin D → Fin D → Fin D → E[X]}
    (h : IsOrderBasis (E := E) v T) (α : E) (w : h.orderSubalgebra) :
    ⟨algebraMap E[X] K (X - C α) * (w : K),
      mul_mem (algebraMap_mem h.orderSubalgebra (X - C α)) w.2⟩ ∈ piRadical h α :=
  ⟨1, w, by simp⟩

/-- The multiplier order `A' = {z ∈ K | ∀ x ∈ I_α, z * x ∈ I_α}` of `piRadical h α`. -/
@[expose] noncomputable def multiplierOrder {D : ℕ} {v : Fin D → K}
    {T : Fin D → Fin D → Fin D → E[X]}
    (h : IsOrderBasis (E := E) v T) (α : E) : Subalgebra E[X] K where
  carrier := {z : K | ∀ x ∈ piRadical h α, ∃ y ∈ piRadical h α, z * (x : K) = (y : K)}
  mul_mem' := by
    intro a b ha hb x hx
    obtain ⟨y, hy, hby⟩ := hb x hx
    obtain ⟨w, hw, haw⟩ := ha y hy
    exact ⟨w, hw, by rw [mul_assoc, hby, haw]⟩
  one_mem' := fun x hx => ⟨x, hx, one_mul _⟩
  add_mem' := by
    intro a b ha hb x hx
    obtain ⟨y₁, hy₁, h₁⟩ := ha x hx
    obtain ⟨y₂, hy₂, h₂⟩ := hb x hx
    exact ⟨y₁ + y₂, add_mem hy₁ hy₂, by rw [add_mul, h₁, h₂]; rfl⟩
  zero_mem' := fun _ _ => ⟨0, zero_mem _, zero_mul _⟩
  algebraMap_mem' := fun r x hx =>
    ⟨algebraMap E[X] h.orderSubalgebra r * x, Ideal.mul_mem_left _ _ hx, rfl⟩

omit [Algebra E K] [IsScalarTower E E[X] K] [IsScalarTower E[X] (RatFunc E) K] in
theorem orderSubalgebra_le_multiplierOrder {D : ℕ} {v : Fin D → K}
    {T : Fin D → Fin D → Fin D → E[X]}
    (h : IsOrderBasis (E := E) v T) (α : E) :
    h.orderSubalgebra ≤ multiplierOrder h α := by
  intro a ha x hx
  exact ⟨⟨a, ha⟩ * x, Ideal.mul_mem_left _ _ hx, rfl⟩

omit [Algebra E K] [IsScalarTower E E[X] K] [IsScalarTower E[X] (RatFunc E) K] in
/-- Every element of `multiplierOrder h α` lies in `(X - C α)⁻¹ · A` and in
`integralClosure E[X] K`. -/
theorem pi_mul_mem_of_mem_multiplierOrder {D : ℕ} {v : Fin D → K}
    {T : Fin D → Fin D → Fin D → E[X]}
    (h : IsOrderBasis (E := E) v T) (α : E) {z : K} (hz : z ∈ multiplierOrder h α) :
    algebraMap E[X] K (X - C α) * z ∈ h.orderSubalgebra := by
  have hpi : ⟨algebraMap E[X] K (X - C α), algebraMap_mem h.orderSubalgebra (X - C α)⟩ ∈
      piRadical h α := by
    convert pi_mul_mem_piRadical h α 1 using 1
    apply Subtype.ext
    simp
  obtain ⟨y, _, hy⟩ := hz _ hpi
  rw [mul_comm, hy]
  exact y.2

omit [Algebra E K] [IsScalarTower E E[X] K] in
theorem multiplierOrder_le_integralClosure {D : ℕ} {v : Fin D → K}
    {T : Fin D → Fin D → Fin D → E[X]}
    (h : IsOrderBasis (E := E) v T) (α : E) :
    multiplierOrder h α ≤ integralClosure E[X] K := by
  intro z hz
  let M : Submodule E[X] K :=
    (piRadical h α).restrictScalars E[X] |>.map h.orderSubalgebra.val.toLinearMap
  have hM_le : M ≤ Submodule.span E[X] (Set.range v) := by
    rintro _ ⟨x, _, rfl⟩
    exact x.2
  have hfg_A : (Submodule.span E[X] (Set.range v)).FG :=
    Submodule.fg_span (Set.finite_range v)
  have : Module.Finite E[X] (Submodule.span E[X] (Set.range v)) := Module.Finite.iff_fg.mpr hfg_A
  have : IsNoetherian E[X] (Submodule.span E[X] (Set.range v)) :=
    isNoetherian_of_isNoetherianRing_of_finite E[X] _
  have hM_fg : M.FG := by
    have hsub_fg : (M.submoduleOf (Submodule.span E[X] (Set.range v))).FG :=
      IsNoetherian.noetherian _
    have hmap : (M.submoduleOf (Submodule.span E[X] (Set.range v))).map
        (Submodule.span E[X] (Set.range v)).subtype = M := by
      rw [Submodule.map_subtype_submoduleOf, inf_eq_left.mpr hM_le]
    rw [← hmap]
    exact hsub_fg.map _
  have hpi_ne : algebraMap E[X] K (X - C α) ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap_poly_injective (E := E) (K := K))).mpr (X_sub_C_ne_zero α)
  have hpi_mem : algebraMap E[X] K (X - C α) ∈ M := by
    refine ⟨⟨algebraMap E[X] K (X - C α), algebraMap_mem h.orderSubalgebra (X - C α)⟩, ?_, rfl⟩
    change ⟨algebraMap E[X] K (X - C α), _⟩ ∈ piRadical h α
    convert pi_mul_mem_piRadical h α 1 using 1
    apply Subtype.ext
    simp
  have hM_ne : M ≠ ⊥ := fun hbot => hpi_ne (by rw [hbot] at hpi_mem; exact hpi_mem)
  have hz_stab : ∀ y ∈ M, z • y ∈ M := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, hxy⟩ := hz x hx
    exact ⟨y, hy, hxy.symm⟩
  exact isIntegral_of_smul_mem_submodule M hM_ne hM_fg z hz_stab

/-- **Exponent bound for nilpotency in `A / (X - C α) A`:** every element of `piRadical h α` has
`z ^ D ∈ (X - C α) • A` (since `A / (X - C α) A` has dimension `D` over `E`). -/
theorem pow_rank_mem_pi_mul_of_mem_piRadical {D : ℕ} {v : Fin D → K}
    {T : Fin D → Fin D → Fin D → E[X]} (h : IsOrderBasis (E := E) v T) (α : E)
    {z : h.orderSubalgebra} (hz : z ∈ piRadical h α) :
    ∃ w : h.orderSubalgebra, (z : K) ^ D = algebraMap E[X] K (X - C α) * (w : K) := by
  obtain ⟨k, w₀, hk⟩ := hz
  -- Represent `z` in `E[X]`-coordinates and work with the `E`-linear map
  -- `u ↦ mulAt T α (eval α z) u` on `Fin D → E`.
  obtain ⟨pz, hpz⟩ := h.mem_orderSubalgebra_iff_exists_poly.mp z.2
  let a : Fin D → E := evalCoords α pz
  let L : Module.End E (Fin D → E) :=
    { toFun := mulAt T α a
      map_add' := fun u₁ u₂ => by
        ext j; simp only [mulAt, Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c u => by
        ext j; simp only [mulAt, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by ring }
  -- Helper: `(z : K) ^ n * (∑ j, q_j v_j)` has `evalCoords α = L ^ n (evalCoords α q)`.
  have hpow_eval : ∀ (n : ℕ) (q : Fin D → E[X]), ∃ r : Fin D → E[X],
      (z : K) ^ n * (∑ j : Fin D, algebraMap E[X] K (q j) * v j) =
        (∑ j : Fin D, algebraMap E[X] K (r j) * v j) ∧
      evalCoords α r = (L ^ n) (evalCoords α q) := by
    intro n
    induction n with
    | zero => intro q; exact ⟨q, by simp, rfl⟩
    | succ n ih =>
      intro q
      obtain ⟨r, hr, hrev⟩ := ih q
      let r' : Fin D → E[X] := fun j => ∑ i : Fin D, ∑ l : Fin D, pz i * r l * T i l j
      refine ⟨r', ?_, ?_⟩
      · rw [pow_succ', mul_assoc, hr, hpz]
        exact mul_sum_poly h pz r
      · rw [evalCoords_mul, pow_succ', mul_apply_eq_comp, ← hrev]
        rfl
  -- `L ^ k = 0` because `z ^ k ∈ (X - C α) A`.
  have hLk : L ^ k = 0 := by
    refine LinearMap.ext fun u => funext fun j => ?_
    obtain ⟨r, hr, hrev⟩ := hpow_eval k (fun i => C (u i))
    have hmem_pi : ∃ w' : h.orderSubalgebra,
        (∑ i : Fin D, algebraMap E[X] K (r i) * v i) =
          algebraMap E[X] K (X - C α) * (w' : K) := by
      rw [← hr, hk, mul_assoc]
      refine ⟨w₀ * ⟨_, liftCoords_mem_orderSubalgebra h u⟩, ?_⟩
      push_cast
      congr 2
      unfold liftCoords
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [algebraMap_C_eq]
    obtain ⟨w', hw'⟩ := hmem_pi
    obtain ⟨pw, hpw⟩ := h.mem_orderSubalgebra_iff_exists_poly.mp w'.2
    rw [hpw, Finset.mul_sum] at hw'
    have hcoeff : ∀ i : Fin D, r i = (X - C α) * pw i := by
      have hdiff : ∑ i : Fin D, (r i - (X - C α) * pw i) • v i = 0 := by
        have h1 : (∑ i : Fin D, algebraMap E[X] K (r i) * v i) -
            (∑ i : Fin D, algebraMap E[X] K ((X - C α) * pw i) * v i) = 0 := by
          rw [sub_eq_zero, hw']
          refine Finset.sum_congr rfl fun i _ => by rw [map_mul, mul_assoc]
        simp_rw [sub_smul, Algebra.smul_def]
        rw [Finset.sum_sub_distrib]
        exact h1
      intro i
      exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp h.linearIndependent_poly _ hdiff i)
    have hev0 : evalCoords α r = 0 := by
      ext i
      simp [evalCoords, hcoeff i]
    have hu : evalCoords α (fun i => C (u i)) = u := by ext i; simp [evalCoords]
    rw [hu] at hrev
    have h0 := congrFun (hrev.symm.trans hev0) j
    simpa using h0
  -- A nilpotent endomorphism on a `D`-dimensional vector space satisfies `L ^ D = 0`.
  have hLD : L ^ D = 0 := by
    have hnil : IsNilpotent L := ⟨k, hLk⟩
    have hch := LinearMap.aeval_self_charpoly L
    rw [hnil.charpoly_eq_X_pow_finrank, Module.finrank_fin_fun, map_pow, aeval_X] at hch
    exact hch
  -- Apply `hpow_eval D` to `q_one` representing `1 ∈ A`!
  obtain ⟨q1, hq1⟩ := h.mem_orderSubalgebra_iff_exists_poly.mp h.one_mem_span
  obtain ⟨r, hr, hrev⟩ := hpow_eval D q1
  rw [← hq1, mul_one] at hr
  rw [hLD, LinearMap.zero_apply] at hrev
  have hdvd : ∀ i : Fin D, (X - C α) ∣ r i := fun i =>
    Polynomial.dvd_iff_isRoot.mpr (congrFun hrev i)
  choose s hs using hdvd
  refine ⟨⟨∑ i : Fin D, algebraMap E[X] K (s i) * v i,
    h.mem_orderSubalgebra_iff_exists_poly.mpr ⟨s, rfl⟩⟩, ?_⟩
  rw [hr, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by rw [hs i, map_mul, mul_assoc]

/-- **Pohst–Zassenhaus Local Maximality Criterion:** if `multiplierOrder h α = h.orderSubalgebra`,
then `h.orderSubalgebra` is `(X - C α)`-saturated inside `integralClosure E[X] K`. -/
theorem local_maximality_of_multiplierOrder_eq [Algebra.IsSeparable (RatFunc E) K]
    {D : ℕ} {v : Fin D → K} {T : Fin D → Fin D → Fin D → E[X]}
    (h : IsOrderBasis (E := E) v T) (α : E)
    (heq : multiplierOrder h α = h.orderSubalgebra) :
    ∀ z ∈ integralClosure E[X] K, ∀ m : ℕ,
      algebraMap E[X] K ((X - C α) ^ m) * z ∈ h.orderSubalgebra → z ∈ h.orderSubalgebra := by
  -- Define the `(X - C α)`-saturation `L = {z ∈ 𝒪 | ∃ m, (X - C α)^m * z ∈ A}`.
  let π : E[X] := X - C α
  let L : Set K := {z | z ∈ integralClosure E[X] K ∧
    ∃ m : ℕ, algebraMap E[X] K (π ^ m) * z ∈ h.orderSubalgebra}
  -- Extract the exact `(X - C α)`-multiplicity `N` of `discPoly T`.
  have hdisc0 : discPoly T ≠ 0 := h.discPoly_ne_zero
  have hpi_irr : Irreducible π := irreducible_X_sub_C α
  have hfin_mult : FiniteMultiplicity π (discPoly T) :=
    FiniteMultiplicity.of_not_isUnit hpi_irr.not_isUnit hdisc0
  let N : ℕ := multiplicity π (discPoly T)
  have hpow_dvd : π ^ N ∣ discPoly T := pow_multiplicity_dvd π (discPoly T)
  obtain ⟨g, hg⟩ := hpow_dvd
  have hg_ndvd : ¬ π ∣ g := by
    intro hdvd
    obtain ⟨g', rfl⟩ := hdvd
    have hN1 : π ^ (N + 1) ∣ discPoly T := ⟨g', by rw [hg, pow_succ]; ring⟩
    have hlt := hfin_mult.not_pow_dvd_of_multiplicity_lt (Nat.lt_succ_self N)
    exact hlt hN1
  -- Show uniform denominator bound: `π ^ N * z ∈ A` for every `z ∈ L`.
  have hL_bound : ∀ z ∈ L, algebraMap E[X] K (π ^ N) * z ∈ h.orderSubalgebra := by
    rintro z ⟨hz_int, m, hm⟩
    by_cases hle : m ≤ N
    · have : algebraMap E[X] K (π ^ N) * z =
          algebraMap E[X] K (π ^ (N - m)) * (algebraMap E[X] K (π ^ m) * z) := by
        rw [← mul_assoc, ← map_mul, ← pow_add, Nat.sub_add_cancel hle]
      rw [this]
      exact mul_mem (algebraMap_mem _ _) hm
    · have hcop : IsCoprime (π ^ (m - N)) g :=
        ((hpi_irr.coprime_iff_not_dvd).mpr hg_ndvd).pow_left
      obtain ⟨a, b, hab⟩ := hcop
      have h1 : algebraMap E[X] K (π ^ N) * z =
          algebraMap E[X] K a * (algebraMap E[X] K (π ^ m) * z) +
          algebraMap E[X] K b * (algebraMap E[X] K (discPoly T) * z) := by
        have hsub : m - N + N = m := Nat.sub_add_cancel (by omega)
        have hEq : a * π ^ m + b * discPoly T = π ^ N := by
          rw [hg]
          calc a * π ^ m + b * (π ^ N * g)
              = (a * π ^ (m - N) + b * g) * π ^ N := by
                  rw [add_mul, mul_assoc, ← pow_add, hsub]; ring
            _ = π ^ N := by rw [hab, one_mul]
        have hmap := congrArg (fun p : E[X] => algebraMap E[X] K p * z) hEq
        simpa [map_add, map_mul, add_mul, mul_assoc] using hmap.symm
      rw [h1]
      exact add_mem (mul_mem (algebraMap_mem _ _) hm)
        (mul_mem (algebraMap_mem _ _) (h.discPoly_mul_mem_span hz_int))
  -- Now prove `L ⊆ A` by contradiction!
  intro z₀ hz₀ m₀ hm₀
  by_contra hnot
  have hL_ne : ∃ z ∈ L, z ∉ h.orderSubalgebra := ⟨z₀, ⟨hz₀, m₀, hm₀⟩, hnot⟩
  -- Every product of `D * D + 1` elements of `piRadical h α` lies in `π • A`: pick an `E`-basis
  -- of `piRadical h α / π A` (size `s ≤ D`) and apply pigeonhole + `pow_rank_mem_pi_mul`.
  have hI_pow : ∀ (xs : List h.orderSubalgebra), D * D + 1 ≤ xs.length →
      (∀ x ∈ xs, x ∈ piRadical h α) →
      ∃ w : h.orderSubalgebra, (xs.map Subtype.val).prod = algebraMap E[X] K π * (w : K) := by
    -- Pick an `E`-basis of `{u : Fin D → E | liftCoords v u ∈ piRadical h α}`.
    let Nsub : Submodule E (Fin D → E) :=
      { carrier :=
          {u | ⟨liftCoords (E := E) v u, liftCoords_mem_orderSubalgebra h u⟩ ∈ piRadical h α}
        add_mem' := fun {u₁ u₂} h₁ h₂ => by
          change ⟨liftCoords (E := E) v (u₁ + u₂), _⟩ ∈ piRadical h α
          have : (⟨liftCoords (E := E) v (u₁ + u₂), liftCoords_mem_orderSubalgebra h (u₁ + u₂)⟩ :
              h.orderSubalgebra) =
              ⟨liftCoords (E := E) v u₁, liftCoords_mem_orderSubalgebra h u₁⟩ +
              ⟨liftCoords (E := E) v u₂, liftCoords_mem_orderSubalgebra h u₂⟩ := by
            apply Subtype.ext
            simp [liftCoords, map_add, add_mul, Finset.sum_add_distrib]
          rw [this]
          exact add_mem h₁ h₂
        zero_mem' := by
          change ⟨liftCoords (E := E) v 0, _⟩ ∈ piRadical h α
          have : (⟨liftCoords (E := E) v 0, liftCoords_mem_orderSubalgebra h 0⟩ :
              h.orderSubalgebra) = 0 := by
            apply Subtype.ext; simp [liftCoords]
          rw [this]; exact zero_mem _
        smul_mem' := fun c {u} hu => by
          change ⟨liftCoords (E := E) v (c • u), _⟩ ∈ piRadical h α
          have : (⟨liftCoords (E := E) v (c • u), liftCoords_mem_orderSubalgebra h (c • u)⟩ :
              h.orderSubalgebra) =
              algebraMap E[X] h.orderSubalgebra (C c) *
              ⟨liftCoords (E := E) v u, liftCoords_mem_orderSubalgebra h u⟩ := by
            apply Subtype.ext
            simp only [Subalgebra.coe_mul, liftCoords, Pi.smul_apply, smul_eq_mul, map_mul,
              Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            change algebraMap E K c * algebraMap E K (u i) * v i =
              algebraMap E[X] K (C c) * (algebraMap E K (u i) * v i)
            rw [algebraMap_C_eq]
            ring
          rw [this]
          exact Ideal.mul_mem_left _ _ hu }
    let bN := Module.finBasis E Nsub
    let s := Module.finrank E Nsub
    have hs_le : s ≤ D := by
      calc s = Module.finrank E Nsub := rfl
        _ ≤ Module.finrank E (Fin D → E) := Submodule.finrank_le Nsub
        _ = D := Module.finrank_fin_fun E
    let gen : Fin s → h.orderSubalgebra :=
      fun j => ⟨liftCoords (E := E) v (bN j).1, liftCoords_mem_orderSubalgebra h (bN j).1⟩
    have hgen_mem : ∀ j : Fin s, gen j ∈ piRadical h α := fun j => (bN j).2
    -- Every `x ∈ piRadical h α` decomposes as `∑ j, c_j • gen j + π * q`.
    have hdecomp : ∀ x ∈ piRadical h α, ∃ (c : Fin s → E) (q : h.orderSubalgebra),
        (x : K) = (∑ j : Fin s, algebraMap E K (c j) * (gen j : K)) +
          algebraMap E[X] K π * (q : K) := by
      intro x hx
      obtain ⟨px, hpx⟩ := h.mem_orderSubalgebra_iff_exists_poly.mp x.2
      let u : Fin D → E := evalCoords α px
      have hdiv : ∀ i : Fin D, ∃ qi : E[X], px i - C (u i) = π * qi := fun i =>
        Polynomial.dvd_iff_isRoot.mpr (by simp [u, evalCoords])
      choose qx hqx using hdiv
      let q : h.orderSubalgebra :=
        ⟨∑ i : Fin D, algebraMap E[X] K (qx i) * v i,
          h.mem_orderSubalgebra_iff_exists_poly.mpr ⟨qx, rfl⟩⟩
      have hsplit : (x : K) = liftCoords (E := E) v u + algebraMap E[X] K π * (q : K) := by
        rw [hpx, liftCoords, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hi : px i = C (u i) + π * qx i := eq_add_of_sub_eq' (hqx i)
        rw [hi, map_add, map_mul, add_mul, mul_assoc, algebraMap_C_eq]
      have hu_mem : u ∈ Nsub := by
        have : (⟨liftCoords (E := E) v u, liftCoords_mem_orderSubalgebra h u⟩ : h.orderSubalgebra) =
            x - ⟨algebraMap E[X] K π * (q : K),
              mul_mem (algebraMap_mem _ π) q.2⟩ := by
          apply Subtype.ext; change _ = (x : K) - _; linear_combination -hsplit
        change _ ∈ piRadical h α
        rw [this]
        exact sub_mem hx (pi_mul_mem_piRadical h α q)
      let c : Fin s → E := fun j => bN.repr ⟨u, hu_mem⟩ j
      refine ⟨c, q, ?_⟩
      rw [hsplit]
      congr 1
      have hrep : u = ∑ j : Fin s, c j • (bN j).1 := by
        have h1 : (⟨u, hu_mem⟩ : Nsub) = ∑ j : Fin s, c j • bN j := (bN.sum_repr ⟨u, hu_mem⟩).symm
        simpa only [Submodule.coe_sum, SetLike.val_smul] using congrArg Subtype.val h1
      simp only [liftCoords, gen]
      rw [hrep]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    let InPiMul (a : K) : Prop := ∃ w : h.orderSubalgebra, a = algebraMap E[X] K π * (w : K)
    have hInPi_zero : InPiMul 0 := ⟨0, by simp⟩
    have hInPi_add : ∀ {a b}, InPiMul a → InPiMul b → InPiMul (a + b) := by
      rintro a b ⟨w₁, rfl⟩ ⟨w₂, rfl⟩; exact ⟨w₁ + w₂, by push_cast; ring⟩
    have hInPi_sum : ∀ {ι : Type} (t : Finset ι) (f : ι → K),
        (∀ i ∈ t, InPiMul (f i)) → InPiMul (∑ i ∈ t, f i) := by
      intro ι t f hf
      classical
      induction t using Finset.induction with
      | empty => simpa using hInPi_zero
      | insert a t ha ih =>
        rw [Finset.sum_insert ha]
        exact hInPi_add (hf a (Finset.mem_insert_self a t))
          (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hInPi_mul_left : ∀ {a} (b : h.orderSubalgebra), InPiMul a → InPiMul ((b : K) * a) := by
      rintro a b ⟨w, rfl⟩; exact ⟨b * w, by push_cast; ring⟩
    have hInPi_mul_right : ∀ {a} (b : h.orderSubalgebra), InPiMul a → InPiMul (a * (b : K)) := by
      rintro a b ⟨w, rfl⟩; exact ⟨w * b, by push_cast; ring⟩
    have hgen_prod : ∀ (f : Fin (D * D + 1) → Fin s),
        InPiMul (∏ i : Fin (D * D + 1), (gen (f i) : K)) := by
      intro f
      by_cases hs0 : s = 0
      · exfalso; exact Fin.elim0 (hs0 ▸ f ⟨0, by omega⟩)
      · have hsum_card : ∑ j : Fin s, (Finset.univ.filter fun i : Fin (D * D + 1) => f i = j).card =
            D * D + 1 := by
          rw [← Finset.card_eq_sum_card_fiberwise (f := f) (fun _ _ => Finset.mem_univ _),
            Finset.card_univ, Fintype.card_fin]
        have hex_j : ∃ j : Fin s,
            D ≤ (Finset.univ.filter fun i : Fin (D * D + 1) => f i = j).card := by
          by_contra hall
          push Not at hall
          have hle : ∑ j : Fin s, (Finset.univ.filter fun i : Fin (D * D + 1) => f i = j).card ≤
              s * D := by
            calc _ ≤ ∑ _j : Fin s, D := Finset.sum_le_sum fun j _ => Nat.le_of_lt (hall j)
              _ = s * D := by simp
          have hsd : s * D ≤ D * D := Nat.mul_le_mul_right D hs_le
          omega
        obtain ⟨j, hj⟩ := hex_j
        let S := Finset.univ.filter fun i : Fin (D * D + 1) => f i = j
        obtain ⟨S', hS'sub, hS'card⟩ := Finset.exists_subset_card_eq hj
        have hsplit : (∏ i : Fin (D * D + 1), (gen (f i) : K)) =
            (∏ i ∈ S', (gen (f i) : K)) * (∏ i ∈ S'ᶜ, (gen (f i) : K)) := by
          rw [← Finset.prod_union disjoint_compl_right, Finset.union_compl]
        have hpow : (∏ i ∈ S', (gen (f i) : K)) = (gen j : K) ^ D := by
          calc (∏ i ∈ S', (gen (f i) : K))
              = ∏ _i ∈ S', (gen j : K) :=
                Finset.prod_congr rfl fun i hi => by
                  have := (Finset.mem_filter.mp (hS'sub hi)).2; rw [this]
            _ = (gen j : K) ^ S'.card := Finset.prod_const _
            _ = (gen j : K) ^ D := by rw [hS'card]
        rw [hsplit, hpow]
        have hmem_rest : (∏ i ∈ S'ᶜ, (gen (f i) : K)) =
            ((∏ i ∈ S'ᶜ, gen (f i) : h.orderSubalgebra) : K) := by
          push_cast; rfl
        rw [hmem_rest]
        exact hInPi_mul_right _ (pow_rank_mem_pi_mul_of_mem_piRadical h α (hgen_mem j))
    intro xs hlen hxs
    have htake : xs = xs.take (D * D + 1) ++ xs.drop (D * D + 1) := (List.take_append_drop _ _).symm
    have hprod_split : (xs.map Subtype.val).prod =
        ((xs.take (D * D + 1)).map Subtype.val).prod *
        ((xs.drop (D * D + 1)).map Subtype.val).prod := by
      conv_lhs => rw [htake]
      rw [List.map_append, List.prod_append]
    change (xs.map Subtype.val).prod = _ at hprod_split
    have hgoal_eq : (xs.map Subtype.val).prod =
        (((xs.take (D * D + 1)).map Subtype.val).prod *
        (((xs.drop (D * D + 1)).prod : h.orderSubalgebra) : K)) := by
      rw [hprod_split]
      congr 1
      induction (xs.drop (D * D + 1)) with
      | nil => simp
      | cons a l _ => simp
    change InPiMul (xs.map Subtype.val).prod
    rw [hgoal_eq]
    refine hInPi_mul_right _ ?_
    let ys := xs.take (D * D + 1)
    have hys_len : ys.length = D * D + 1 := List.length_take_of_le hlen
    have hys_mem : ∀ x ∈ ys, x ∈ piRadical h α := fun x hx => hxs x (List.mem_of_mem_take hx)
    have hexpand : ∀ (n : ℕ) (zs : Fin n → h.orderSubalgebra),
        (∀ i, zs i ∈ piRadical h α) →
        ∃ c : (Fin n → Fin s) → E,
          InPiMul ((∏ i : Fin n, (zs i : K)) -
            ∑ f : Fin n → Fin s, algebraMap E K (c f) * ∏ i : Fin n, (gen (f i) : K)) := by
      intro n
      induction n with
      | zero =>
        intro zs _
        refine ⟨fun _ => 1, ?_⟩
        simp [hInPi_zero]
      | succ n ih =>
        intro zs hzs
        obtain ⟨c₀, hc₀⟩ := ih (fun i => zs i.succ) (fun i => hzs i.succ)
        obtain ⟨d, q, hq⟩ := hdecomp (zs 0) (hzs 0)
        let c : (Fin (n + 1) → Fin s) → E := fun f => d (f 0) * c₀ (fun i => f i.succ)
        refine ⟨c, ?_⟩
        let rest_prod : K := ∏ i : Fin n, (zs i.succ : K)
        let rest_sum : K := ∑ g : Fin n → Fin s,
          algebraMap E K (c₀ g) * ∏ i : Fin n, (gen (g i) : K)
        have hsum_eq :
            (∑ f : Fin (n + 1) → Fin s, algebraMap E K (c f) * ∏ i : Fin (n + 1), (gen (f i) : K)) =
              (∑ j : Fin s, algebraMap E K (d j) * (gen j : K)) * rest_sum := by
          rw [Finset.sum_mul]
          let e : (Fin (n + 1) → Fin s) ≃ Fin s × (Fin n → Fin s) :=
            (Fin.consEquiv (fun _ => Fin s)).symm
          have heq_e := Fintype.sum_equiv e
            (fun f => algebraMap E K (c f) * ∏ i : Fin (n + 1), (gen (f i) : K))
            (fun p => algebraMap E K (d p.1 * c₀ p.2) *
              ((gen p.1 : K) * ∏ i : Fin n, (gen (p.2 i) : K)))
            (fun f => by
              simp only [e, Fin.consEquiv, Equiv.coe_fn_symm_mk, c,
                Fin.prod_univ_succ]
              rfl)
          rw [heq_e, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun g _ => by rw [map_mul]; ring
        rw [Fin.prod_univ_succ, hsum_eq, hq]
        have halg :
            ((∑ j : Fin s, algebraMap E K (d j) * (gen j : K)) + algebraMap E[X] K π * (q : K)) *
              rest_prod -
              (∑ j : Fin s, algebraMap E K (d j) * (gen j : K)) * rest_sum =
            (∑ j : Fin s, algebraMap E K (d j) * (gen j : K)) * (rest_prod - rest_sum) +
              algebraMap E[X] K π * (q : K) * rest_prod := by ring
        rw [halg]
        refine hInPi_add ?_ ?_
        · have hmemA : (∑ j : Fin s, algebraMap E K (d j) * (gen j : K)) =
              ((∑ j : Fin s, algebraMap E[X] h.orderSubalgebra (C (d j)) * gen j :
                h.orderSubalgebra) : K) := by
            push_cast
            refine Finset.sum_congr rfl fun j _ => by
              change algebraMap E K (d j) * (gen j : K) = algebraMap E[X] K (C (d j)) * (gen j : K)
              rw [algebraMap_C_eq]
          rw [hmemA]
          exact hInPi_mul_left _ hc₀
        · have hrestA : rest_prod = ((∏ i : Fin n, zs i.succ : h.orderSubalgebra) : K) := by
            push_cast; rfl
          rw [hrestA, mul_assoc]
          exact ⟨q * ∏ i : Fin n, zs i.succ, by push_cast; ring⟩
    let zs : Fin (D * D + 1) → h.orderSubalgebra := fun i => ys.get (i.cast hys_len.symm)
    have hprod_eq : (ys.map Subtype.val).prod = ∏ i : Fin (D * D + 1), (zs i : K) := by
      have h1 : (ys.map Subtype.val).prod = ∏ i : Fin ys.length, (ys.get i : K) := by
        rw [← List.prod_ofFn]
        congr 1
        refine List.ext_getElem (by simp) fun i hi _ => by simp
      rw [h1]
      exact Fintype.prod_equiv (finCongr hys_len) _ _ fun i => by
        simp only [zs, finCongr_apply]
        congr 2
    rw [hprod_eq]
    obtain ⟨c, hc⟩ := hexpand (D * D + 1) zs fun i => hys_mem _ (List.get_mem _ _)
    have hsum_in : InPiMul (∑ f : Fin (D * D + 1) → Fin s,
        algebraMap E K (c f) * ∏ i : Fin (D * D + 1), (gen (f i) : K)) := by
      refine hInPi_sum Finset.univ _ fun f _ => ?_
      have hcf : algebraMap E K (c f) =
          ((algebraMap E[X] h.orderSubalgebra (C (c f)) : h.orderSubalgebra) : K) := by
        change algebraMap E K (c f) = algebraMap E[X] K (C (c f))
        rw [algebraMap_C_eq]
      rw [hcf]
      exact hInPi_mul_left _ (hgen_prod f)
    have := hInPi_add hc hsum_in
    simpa using this
  let M := D * D + 1
  have hkill : ∀ (xs : List h.orderSubalgebra), xs.length = M * N →
      (∀ x ∈ xs, x ∈ piRadical h α) →
      ∀ z ∈ L, z * (xs.map Subtype.val).prod ∈ h.orderSubalgebra := by
    have hpow_chunk : ∀ (n : ℕ) (xs : List h.orderSubalgebra), xs.length = M * n →
        (∀ x ∈ xs, x ∈ piRadical h α) →
        ∃ w : h.orderSubalgebra, (xs.map Subtype.val).prod =
          algebraMap E[X] K (π ^ n) * (w : K) := by
      intro n
      induction n with
      | zero =>
        intro xs hlen _
        have : xs = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen)
        subst this; exact ⟨1, by simp⟩
      | succ n ih =>
        intro xs hlen hxs
        have hge : M ≤ xs.length := by rw [hlen, Nat.mul_succ]; omega
        obtain ⟨w₁, hw₁⟩ := hI_pow (xs.take M) (by rw [List.length_take_of_le hge])
          (fun x hx => hxs x (List.mem_of_mem_take hx))
        obtain ⟨w₂, hw₂⟩ := ih (xs.drop M) (by rw [List.length_drop, hlen, Nat.mul_succ]; omega)
          (fun x hx => hxs x (List.mem_of_mem_drop hx))
        refine ⟨w₁ * w₂, ?_⟩
        have hsp : (xs.map Subtype.val).prod =
            ((xs.take M).map Subtype.val).prod * ((xs.drop M).map Subtype.val).prod := by
          conv_lhs => rw [← List.take_append_drop M xs]
          rw [List.map_append, List.prod_append]
        rw [hsp, hw₁, hw₂, pow_succ', map_mul]
        push_cast
        ring
    intro xs hlen hxs z hzL
    obtain ⟨w, hw⟩ := hpow_chunk N xs hlen hxs
    rw [hw, ← mul_assoc, mul_comm z]
    exact mul_mem (hL_bound z hzL) w.2
  let Bad (t : ℕ) : Prop :=
    ∃ z ∈ L, ∃ xs : List h.orderSubalgebra, xs.length = t ∧
      (∀ x ∈ xs, x ∈ piRadical h α) ∧ z * (xs.map Subtype.val).prod ∉ h.orderSubalgebra
  have hBad0 : Bad 0 := by
    obtain ⟨z, hzL, hzA⟩ := hL_ne
    exact ⟨z, hzL, [], rfl, by simp, by simpa using hzA⟩
  have hnotBad : ¬ Bad (M * N) := by
    rintro ⟨z, hzL, xs, hlen, hxs, hnotA⟩
    exact hnotA (hkill xs hlen hxs z hzL)
  have hex_max : ∃ t : ℕ, Bad t ∧ ¬ Bad (t + 1) := by
    by_contra hall
    push Not at hall
    have h_all : ∀ t : ℕ, Bad t := fun t => Nat.rec hBad0 hall t
    exact hnotBad (h_all (M * N))
  obtain ⟨t, ⟨z, hzL, xs, hlen, hxs, hzprod_notA⟩, hnot_next⟩ := hex_max
  let w : K := z * (xs.map Subtype.val).prod
  have hprodA : (xs.map Subtype.val).prod ∈ h.orderSubalgebra := by
    have : (xs.map Subtype.val).prod = ((xs.prod : h.orderSubalgebra) : K) := by
      induction xs with
      | nil => simp
      | cons a l _ => simp
    rw [this]; exact xs.prod.2
  have hw_L : w ∈ L := by
    refine ⟨mul_mem hzL.1 (h.orderSubalgebra_le_integralClosure hprodA), ?_⟩
    obtain ⟨m, hm⟩ := hzL.2
    exact ⟨m, by rw [show algebraMap E[X] K (π ^ m) * w = (algebraMap E[X] K (π ^ m) * z) *
      (xs.map Subtype.val).prod by ring]; exact mul_mem hm hprodA⟩
  have hw_mult : w ∈ multiplierOrder h α := by
    intro x hx
    have hwx_A : w * (x : K) ∈ h.orderSubalgebra := by
      by_contra hnotA
      apply hnot_next
      refine ⟨z, hzL, x :: xs, by simp [hlen], fun y hy => by
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact hx
        · exact hxs y hy', ?_⟩
      simpa [w, mul_left_comm, mul_assoc, mul_comm] using hnotA
    refine ⟨⟨w * (x : K), hwx_A⟩, ?_, rfl⟩
    obtain ⟨qx, hqx⟩ := pow_rank_mem_pi_mul_of_mem_piRadical h α hx
    have hw_pow_L : w ^ (D * (N + 1)) ∈ L := by
      have hL_mul : ∀ {a b}, a ∈ L → b ∈ L → a * b ∈ L := by
        rintro a b ⟨ha1, m₁, hm₁⟩ ⟨hb1, m₂, hm₂⟩
        refine ⟨mul_mem ha1 hb1, m₁ + m₂, ?_⟩
        rw [pow_add, map_mul]
        have : algebraMap E[X] K (π ^ m₁) * algebraMap E[X] K (π ^ m₂) * (a * b) =
            (algebraMap E[X] K (π ^ m₁) * a) * (algebraMap E[X] K (π ^ m₂) * b) := by ring
        rw [this]; exact mul_mem hm₁ hm₂
      have hL_one : (1 : K) ∈ L := ⟨one_mem _, 0, by simp⟩
      have hL_pow : ∀ k : ℕ, w ^ k ∈ L := fun k => by
        induction k with
        | zero => simpa using hL_one
        | succ k ih => rw [pow_succ]; exact hL_mul ih hw_L
      exact hL_pow (D * (N + 1))
    have hpiN_w : algebraMap E[X] K (π ^ N) * w ^ (D * (N + 1)) ∈ h.orderSubalgebra :=
      hL_bound _ hw_pow_L
    refine ⟨D * (N + 1), ⟨algebraMap E[X] K (π ^ N) * w ^ (D * (N + 1)), hpiN_w⟩ * qx ^ (N + 1), ?_⟩
    simp only [Subalgebra.coe_mul, Subalgebra.coe_pow]
    rw [mul_pow, pow_mul (x : K), hqx, mul_pow, pow_succ', map_pow]
    simp only [π]
    ring
  rw [heq] at hw_mult
  exact hzprod_notA hw_mult

/-- **Global Maximality:** if `discPoly T` divides `∏ α ∈ S, (X - C α) ^ M` and
`multiplierOrder h α = h.orderSubalgebra` for all `α ∈ S`, then `h.orderSubalgebra` equals
`integralClosure E[X] K`. -/
theorem eq_integralClosure_of_forall_multiplierOrder_eq [Algebra.IsSeparable (RatFunc E) K]
    {D : ℕ} {v : Fin D → K} {T : Fin D → Fin D → Fin D → E[X]}
    (h : IsOrderBasis (E := E) v T) (S : Finset E) (M : ℕ)
    (hdvd : discPoly T ∣ ∏ α ∈ S, (X - C α) ^ M)
    (hloc : ∀ α ∈ S, multiplierOrder h α = h.orderSubalgebra) :
    h.orderSubalgebra = integralClosure E[X] K := by
  classical
  refine le_antisymm h.orderSubalgebra_le_integralClosure fun z hz => ?_
  obtain ⟨q, hq⟩ := hdvd
  have hprod_mem : algebraMap E[X] K (∏ α ∈ S, (X - C α) ^ M) * z ∈ h.orderSubalgebra := by
    rw [hq, map_mul, mul_comm (algebraMap E[X] K (discPoly T)), mul_assoc]
    exact mul_mem (algebraMap_mem _ q) (h.discPoly_mul_mem_span hz)
  -- Strip off each linear factor `(X - C α) ^ M` by induction on `S`.
  have hstrip : ∀ (T' : Finset E), (∀ α ∈ T', multiplierOrder h α = h.orderSubalgebra) →
      ∀ y ∈ integralClosure E[X] K,
        algebraMap E[X] K (∏ α ∈ T', (X - C α) ^ M) * y ∈ h.orderSubalgebra →
        y ∈ h.orderSubalgebra := by
    intro T'
    induction T' using Finset.induction with
    | empty => intro _ y _ hy; simpa using hy
    | insert α T' hα ih =>
      intro hloc' y hy hmem
      rw [Finset.prod_insert hα, map_mul, mul_assoc] at hmem
      have htail_int : algebraMap E[X] K (∏ β ∈ T', (X - C β) ^ M) * y ∈
          integralClosure E[X] K :=
        mul_mem (algebraMap_mem _ _) hy
      have htail_A : algebraMap E[X] K (∏ β ∈ T', (X - C β) ^ M) * y ∈ h.orderSubalgebra :=
        local_maximality_of_multiplierOrder_eq h α
          (hloc' α (Finset.mem_insert_self α T')) _ htail_int M hmem
      exact ih (fun β hβ => hloc' β (Finset.mem_insert_of_mem hβ)) y hy htail_A
  exact hstrip S hloc z hz hprod_mem

end RoundTwoStep

end PaperLib.RingTheory
