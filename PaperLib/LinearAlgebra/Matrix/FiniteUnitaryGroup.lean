module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Basis.Defs

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Finite Unitary Groups and Hermitian Gram–Schmidt

This module defines the unitary group $\mathrm{U}(n, K, \sigma)$ for a ring automorphism
$\sigma : K \simeq+* K$ of order $2$ (satisfying $\sigma(x) = x^Q$ on a finite field $K$ of
cardinality $Q^2$), proves Gram–Schmidt orthonormalization for nondegenerate $\sigma$-Hermitian
forms over $K$, and computes the exact group order
$$\#\mathrm{U}(e, K, \sigma) = \prod_{k=0}^{e-1} Q^k (Q^{k+1} - (-1)^{k+1}).$$

## Main definitions

* `PaperLib.Matrix.conjTransposeMap`: conjugate-transpose $A^\dagger = (A^{\mathsf{T}})_\sigma$.
* `PaperLib.Matrix.UnitaryGroup`: the subgroup of `GL n K` preserving the standard
  $\sigma$-Hermitian form: $A^\dagger A = I$.
* `PaperLib.Matrix.unitaryGroupOrder`: the order product
  $\prod_{k=0}^{e-1} Q^k (Q^{k+1} - (-1)^{k+1})$.
* `PaperLib.Matrix.hermitianPair`: the standard $\sigma$-Hermitian pairing
  $H(u, v) = \sum_i u_i \sigma(v_i)$ on `Fin e → K`.

## Main results

* `PaperLib.Matrix.card_fixedSubfield_eq`, `PaperLib.Matrix.norm_surjective_and_card_fiber`,
  `PaperLib.Matrix.exists_mul_sigma_eq`, `PaperLib.Matrix.card_skewHermitian_scalars`:
  norm surjectivity, fiber size $Q + 1$, and skew-Hermitian scalar count $Q$.
* `PaperLib.Matrix.exists_orthonormal_basis_hermitian`: every nondegenerate $\sigma$-Hermitian
  form on a finite-dimensional $K$-vector space admits an orthonormal basis.
* `PaperLib.Matrix.card_hermitianPair_zero_and_one`: exact counts of isotropic and unit vectors.
* `PaperLib.Matrix.natCard_unitaryGroup`: exact cardinality
  `Nat.card (UnitaryGroup (Fin e) σ) = unitaryGroupOrder Q e`.

## References

* D. E. Taylor, *The Geometry of the Classical Groups*, Heldermann Verlag, 1992, Chapter 10.
-/

public section

namespace PaperLib.Matrix

open _root_.Matrix Polynomial

/-! ### 1. Unitary Group Definition and Finite-Field Norm Surjectivity -/

section UnitaryDefs

/-- Conjugate-transpose $A^\dagger = (A^{\mathsf{T}})_\sigma$ of a matrix with respect to a ring
automorphism $\sigma : K \simeq+* K$. -/
@[expose] def conjTransposeMap {m n : Type*} {K : Type*} [CommRing K] (σ : K ≃+* K)
    (A : _root_.Matrix m n K) : _root_.Matrix n m K :=
  Aᵀ.map σ

theorem conjTransposeMap_eq_transpose_map {m n : Type*} {K : Type*} [CommRing K] (σ : K ≃+* K)
    (A : _root_.Matrix m n K) :
    conjTransposeMap σ A = Aᵀ.map σ := rfl

@[simp] theorem conjTransposeMap_apply {m n : Type*} {K : Type*} [CommRing K] (σ : K ≃+* K)
    (A : _root_.Matrix m n K) (i : n) (j : m) :
    conjTransposeMap σ A i j = σ (A j i) := rfl

theorem conjTransposeMap_one {n : Type*} [DecidableEq n] {K : Type*} [CommRing K] (σ : K ≃+* K) :
    conjTransposeMap σ (1 : _root_.Matrix n n K) = 1 := by
  ext i j
  by_cases h : i = j <;> simp [conjTransposeMap, Matrix.one_apply, h]

theorem conjTransposeMap_add {m n : Type*} {K : Type*} [CommRing K] (σ : K ≃+* K)
    (A B : _root_.Matrix m n K) :
    conjTransposeMap σ (A + B) = conjTransposeMap σ A + conjTransposeMap σ B := by
  ext i j; simp [conjTransposeMap]

theorem conjTransposeMap_sub {m n : Type*} {K : Type*} [CommRing K] (σ : K ≃+* K)
    (A B : _root_.Matrix m n K) :
    conjTransposeMap σ (A - B) = conjTransposeMap σ A - conjTransposeMap σ B := by
  ext i j; simp [conjTransposeMap]

theorem conjTransposeMap_mul {l m n : Type*} [Fintype m] {K : Type*} [CommRing K] (σ : K ≃+* K)
    (A : _root_.Matrix l m K) (B : _root_.Matrix m n K) :
    conjTransposeMap σ (A * B) = conjTransposeMap σ B * conjTransposeMap σ A := by
  ext i j
  simp [conjTransposeMap, Matrix.mul_apply, map_sum, mul_comm]

theorem conjTransposeMap_involutive {m n : Type*} {K : Type*} [CommRing K] (σ : K ≃+* K)
    (hσ : Function.Involutive σ) (A : _root_.Matrix m n K) :
    conjTransposeMap σ (conjTransposeMap σ A) = A := by
  ext i j
  simp [conjTransposeMap, hσ _]

/-- The unitary group $\mathrm{U}(n, K, \sigma) \le \mathrm{GL}(n, K)$ of matrices satisfying
$A^\dagger A = I$ (where $A^\dagger = A^{\mathsf{T}}_\sigma$). -/
def UnitaryGroup (n : Type*) [Fintype n] [DecidableEq n] {K : Type*} [CommRing K]
    (σ : K ≃+* K) : Subgroup (GL n K) where
  carrier := {A | conjTransposeMap σ (A : _root_.Matrix n n K) * (A : _root_.Matrix n n K) = 1}
  one_mem' := by
    change conjTransposeMap σ (1 : _root_.Matrix n n K) * 1 = 1
    rw [conjTransposeMap_one, Matrix.mul_one]
  mul_mem' := by
    intro A B hA hB
    change conjTransposeMap σ ((A : _root_.Matrix n n K) * (B : _root_.Matrix n n K)) *
        ((A : _root_.Matrix n n K) * (B : _root_.Matrix n n K)) = 1
    rw [conjTransposeMap_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc (conjTransposeMap σ (A : _root_.Matrix n n K)), hA,
      Matrix.one_mul, hB]
  inv_mem' := by
    intro A hA
    change conjTransposeMap σ ((A⁻¹ : GL n K) : _root_.Matrix n n K) *
        ((A⁻¹ : GL n K) : _root_.Matrix n n K) = 1
    have hAA : (A : _root_.Matrix n n K) * ((A⁻¹ : GL n K) : _root_.Matrix n n K) = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    have hAinv : ((A⁻¹ : GL n K) : _root_.Matrix n n K) =
        conjTransposeMap σ (A : _root_.Matrix n n K) := by
      calc ((A⁻¹ : GL n K) : _root_.Matrix n n K)
          = 1 * ((A⁻¹ : GL n K) : _root_.Matrix n n K) := (Matrix.one_mul _).symm
        _ = conjTransposeMap σ (A : _root_.Matrix n n K) * (A : _root_.Matrix n n K) *
              ((A⁻¹ : GL n K) : _root_.Matrix n n K) := by rw [hA]
        _ = conjTransposeMap σ (A : _root_.Matrix n n K) := by
            rw [Matrix.mul_assoc, hAA, Matrix.mul_one]
    have hconj_mul : conjTransposeMap σ ((A⁻¹ : GL n K) : _root_.Matrix n n K) *
        conjTransposeMap σ (A : _root_.Matrix n n K) = 1 := by
      rw [← conjTransposeMap_mul, hAA, conjTransposeMap_one]
    rwa [← hAinv] at hconj_mul

theorem mem_unitaryGroup_iff {n : Type*} [Fintype n] [DecidableEq n] {K : Type*} [CommRing K]
    {σ : K ≃+* K} {A : GL n K} :
    A ∈ UnitaryGroup n σ ↔
      conjTransposeMap σ (A : _root_.Matrix n n K) * (A : _root_.Matrix n n K) = 1 :=
  Iff.rfl

/-- The order formula $\prod_{k=0}^{e-1} Q^k (Q^{k+1} - (-1)^{k+1})$ for the finite unitary group
$\mathrm{U}(e, \mathbb{F}_{Q^2})$. -/
@[expose] def unitaryGroupOrder (Q e : ℕ) : ℕ :=
  ∏ k ∈ Finset.range e, Q ^ k * (if Even (k + 1) then Q ^ (k + 1) - 1 else Q ^ (k + 1) + 1)

@[simp] theorem unitaryGroupOrder_zero (Q : ℕ) : unitaryGroupOrder Q 0 = 1 := rfl

theorem unitaryGroupOrder_succ (Q e : ℕ) :
    unitaryGroupOrder Q (e + 1) =
      Q ^ e * (if Even (e + 1) then Q ^ (e + 1) - 1 else Q ^ (e + 1) + 1) *
        unitaryGroupOrder Q e := by
  rw [unitaryGroupOrder, Finset.prod_range_succ, mul_comm]
  rfl

/-- Standard $\sigma$-Hermitian pairing $H(u, v) = \sum_i u_i \sigma(v_i)$ on `Fin e → K`. -/
@[expose] def hermitianPair {e : ℕ} {K : Type*} [CommRing K] (σ : K ≃+* K)
    (u v : Fin e → K) : K :=
  ∑ i : Fin e, u i * σ (v i)

theorem hermitianPair_eq_sum {e : ℕ} {K : Type*} [CommRing K] (σ : K ≃+* K) (u v : Fin e → K) :
    hermitianPair σ u v = ∑ i : Fin e, u i * σ (v i) := rfl

theorem hermitianPair_mulVec {e : ℕ} {K : Type*} [CommRing K] {σ : K ≃+* K}
    (g : UnitaryGroup (Fin e) σ) (u v : Fin e → K) :
    hermitianPair σ ((g.1 : _root_.Matrix (Fin e) (Fin e) K) *ᵥ u)
        ((g.1 : _root_.Matrix (Fin e) (Fin e) K) *ᵥ v) =
      hermitianPair σ u v := by
  dsimp only [hermitianPair]
  set M : _root_.Matrix (Fin e) (Fin e) K := (g.1 : _root_.Matrix (Fin e) (Fin e) K)
  have hmem : conjTransposeMap σ M * M = 1 := mem_unitaryGroup_iff.mp g.2
  have h1 : ∀ i : Fin e,
      (M *ᵥ u) i * σ ((M *ᵥ v) i) =
        ∑ a : Fin e, ∑ b : Fin e,
          u a * (conjTransposeMap σ M b i * M i a) * σ (v b) := by
    intro i
    simp only [mulVec, dotProduct, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum,
      conjTransposeMap_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_comm]
  have hinner : ∀ b : Fin e,
      (∑ i : Fin e, u a * (conjTransposeMap σ M b i * M i a) * σ (v b)) =
        u a * ((conjTransposeMap σ M * M) b a) * σ (v b) := by
    intro b
    rw [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
  simp_rw [hinner, hmem, Matrix.one_apply]
  simp

end UnitaryDefs

/-! ### 2. Frobenius Involution and Finite-Field Norm Surjectivity -/

section NormSurjectivity

private lemma card_roots_X_pow_sub_one_le {K : Type*} [Field K] [Finite K] (n : ℕ) (hn : 0 < n) :
    Nat.card {x : Kˣ // x ^ n = 1} ≤ n := by
  classical
  have : Fintype K := Fintype.ofFinite K
  let p : K[X] := X ^ n - C (1 : K)
  have hp_deg : p.natDegree = n := Polynomial.natDegree_X_pow_sub_C (1 : K)
  have hp_ne : p ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hp_deg
    omega
  have hsub : (Finset.univ.filter fun x : Kˣ ↦ x ^ n = 1).image (Units.val : Kˣ → K) ⊆
      p.roots.toFinset := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    have hxn : x ^ n = 1 := (Finset.mem_filter.mp hx).2
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hp_ne, Polynomial.IsRoot.def]
    simp [p, ← Units.val_pow_eq_pow_val, hxn]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  calc (Finset.univ.filter fun x : Kˣ ↦ x ^ n = 1).card
      = ((Finset.univ.filter fun x : Kˣ ↦ x ^ n = 1).image (Units.val : Kˣ → K)).card :=
        (Finset.card_image_of_injective _ fun _ _ h ↦ Units.ext h).symm
    _ ≤ p.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ p.roots.card := Multiset.toFinset_card_le _
    _ ≤ p.natDegree := Polynomial.card_roots' _
    _ = n := hp_deg

variable {K : Type*} [Field K] [Fintype K] {Q : ℕ} {σ : K ≃+* K}

/-- Exact cardinality of the fixed subfield `{c : K // σ c = c}` when `|K| = Q^2` and
`σ x = x ^ Q`. -/
theorem card_fixedSubfield_eq (hcard : Fintype.card K = Q ^ 2) (hσ : ∀ x : K, σ x = x ^ Q) :
    Nat.card {c : K // σ c = c} = Q := by
  classical
  have hQ_gt1 : 1 < Q := by
    have h1 : 1 < Q ^ 2 := hcard ▸ Fintype.one_lt_card
    nlinarith
  have hQ_pos : 0 < Q := by omega
  let N : Kˣ →* Kˣ :=
    { toFun := fun x ↦ x ^ (Q + 1)
      map_one' := one_pow _
      map_mul' := fun x y ↦ mul_pow x y _ }
  have hker_le : Nat.card N.ker ≤ Q + 1 := card_roots_X_pow_sub_one_le (Q + 1) (by omega)
  have hfix_units_le : Nat.card {c : Kˣ // σ c = c} ≤ Q - 1 := by
    have h := card_roots_X_pow_sub_one_le (K := K) (Q - 1) (by omega)
    refine le_trans (le_of_eq ?_) h
    refine Nat.card_congr
      { toFun := fun ⟨c, hc⟩ ↦ ⟨c, by
          apply Units.ext
          have hpow : (c : K) ^ Q = (c : K) := by rw [← hσ, hc]
          have hmul : (c : K) ^ (Q - 1) * (c : K) = 1 * (c : K) := by
            rw [← pow_succ, Nat.sub_add_cancel hQ_pos, hpow, one_mul]
          exact mul_right_cancel₀ c.ne_zero hmul⟩
        invFun := fun ⟨c, hc⟩ ↦ ⟨c, by
          rw [hσ]
          have h1 : (c : K) ^ (Q - 1) = 1 := congrArg Units.val hc
          calc (c : K) ^ Q = (c : K) ^ (Q - 1) * (c : K) := by
                rw [← pow_succ, Nat.sub_add_cancel hQ_pos]
            _ = (c : K) := by rw [h1, one_mul]⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  have hrange_le : Nat.card N.range ≤ Nat.card {c : Kˣ // σ c = c} := by
    let f : N.range → {c : Kˣ // σ c = c} := fun ⟨y, hy⟩ ↦ ⟨y, by
      obtain ⟨x, hx⟩ := hy
      rw [← hx, hσ]
      change ((x : K) ^ (Q + 1)) ^ Q = (x : K) ^ (Q + 1)
      have hpowK : (x : K) ^ (Q ^ 2 - 1) = 1 := by
        have := FiniteField.pow_card_sub_one_eq_one (x : K) x.ne_zero
        rwa [hcard] at this
      have hexp : (Q + 1) * Q = (Q ^ 2 - 1) + (Q + 1) := by
        have : 1 ≤ Q ^ 2 := by nlinarith
        zify [this]; ring
      rw [← pow_mul, hexp, pow_add, hpowK, one_mul]⟩
    have hf_inj : Function.Injective f := fun ⟨_, _⟩ ⟨_, _⟩ h ↦
      Subtype.ext (congrArg (Subtype.val : {c : Kˣ // σ c = c} → Kˣ) h)
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    exact Fintype.card_le_of_injective f hf_inj
  have hmul_card : Nat.card N.ker * Nat.card N.range = (Q - 1) * (Q + 1) := by
    have hlag := Subgroup.card_mul_index N.ker
    have heq : N.ker.index = Nat.card N.range := by
      rw [Subgroup.index_eq_card]
      exact Nat.card_congr (QuotientGroup.quotientKerEquivRange N).toEquiv
    rw [heq] at hlag
    rw [hlag, Nat.card_eq_fintype_card, Fintype.card_units, hcard]
    zify [show 1 ≤ Q from hQ_pos, show 1 ≤ Q ^ 2 by nlinarith]
    ring
  have hfix_units_eq : Nat.card {c : Kˣ // σ c = c} = Q - 1 := by
    have hprod_le : Nat.card N.ker * Nat.card N.range ≤ (Q + 1) * Nat.card {c : Kˣ // σ c = c} :=
      Nat.mul_le_mul hker_le hrange_le
    rw [hmul_card] at hprod_le
    nlinarith
  let eSplit : {c : K // σ c = c} ≃ Option {c : Kˣ // σ c = c} :=
    { toFun := fun ⟨c, hc⟩ ↦ if h0 : c = 0 then none else some ⟨Units.mk0 c h0, hc⟩
      invFun := fun
        | none => ⟨0, map_zero σ⟩
        | some ⟨u, hu⟩ => ⟨u, hu⟩
      left_inv := fun ⟨c, hc⟩ ↦ by
        by_cases h0 : c = 0
        · subst h0; simp
        · simp [h0]
      right_inv := fun
        | none => by simp
        | some ⟨u, hu⟩ => by simp [u.ne_zero] }
  rw [Nat.card_congr eSplit, Nat.card_eq_fintype_card, Fintype.card_option,
    ← Nat.card_eq_fintype_card, hfix_units_eq]
  omega

/-- Surjectivity of the norm map $x \mapsto x \cdot \sigma(x)$ onto nonzero fixed elements, and
exact fiber cardinality $Q + 1$. -/
theorem norm_surjective_and_card_fiber (hcard : Fintype.card K = Q ^ 2)
    (hσ : ∀ x : K, σ x = x ^ Q) {c : K} (hc_fix : σ c = c) (hc0 : c ≠ 0) :
    Nat.card {x : K // x * σ x = c} = Q + 1 := by
  classical
  have hQ_gt1 : 1 < Q := by
    have h1 : 1 < Q ^ 2 := hcard ▸ Fintype.one_lt_card
    nlinarith
  have hQ_pos : 0 < Q := by omega
  let N : Kˣ →* Kˣ :=
    { toFun := fun x ↦ x ^ (Q + 1)
      map_one' := one_pow _
      map_mul' := fun x y ↦ mul_pow x y _ }
  have hker_le : Nat.card N.ker ≤ Q + 1 := card_roots_X_pow_sub_one_le (Q + 1) (by omega)
  have hfix_units_le : Nat.card {u : Kˣ // σ u = u} ≤ Q - 1 := by
    have h := card_fixedSubfield_eq hcard hσ
    let eSplit : {c : K // σ c = c} ≃ Option {u : Kˣ // σ u = u} :=
      { toFun := fun ⟨c, hc⟩ ↦ if h0 : c = 0 then none else some ⟨Units.mk0 c h0, hc⟩
        invFun := fun
          | none => ⟨0, map_zero σ⟩
          | some ⟨u, hu⟩ => ⟨u, hu⟩
        left_inv := fun ⟨c, _⟩ ↦ by by_cases h0 : c = 0 <;> simp [h0]
        right_inv := fun
          | none => by simp
          | some ⟨u, _⟩ => by simp [u.ne_zero] }
    rw [Nat.card_congr eSplit, Nat.card_eq_fintype_card, Fintype.card_option,
      ← Nat.card_eq_fintype_card] at h
    omega
  have hrange_le : Nat.card N.range ≤ Q - 1 := by
    let f : N.range → {u : Kˣ // σ u = u} := fun ⟨y, hy⟩ ↦ ⟨y, by
      obtain ⟨x, hx⟩ := hy
      rw [← hx, hσ]
      change ((x : K) ^ (Q + 1)) ^ Q = (x : K) ^ (Q + 1)
      have hpowK : (x : K) ^ (Q ^ 2 - 1) = 1 := by
        have := FiniteField.pow_card_sub_one_eq_one (x : K) x.ne_zero
        rwa [hcard] at this
      have hexp : (Q + 1) * Q = (Q ^ 2 - 1) + (Q + 1) := by
        have : 1 ≤ Q ^ 2 := by nlinarith
        zify [this]; ring
      rw [← pow_mul, hexp, pow_add, hpowK, one_mul]⟩
    have hf_inj : Function.Injective f := fun ⟨_, _⟩ ⟨_, _⟩ h ↦
      Subtype.ext (congrArg (Subtype.val : {c : Kˣ // σ c = c} → Kˣ) h)
    have hle : Nat.card N.range ≤ Nat.card {u : Kˣ // σ u = u} := by
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      exact Fintype.card_le_of_injective f hf_inj
    exact hle.trans hfix_units_le
  have hmul_card : Nat.card N.ker * Nat.card N.range = (Q - 1) * (Q + 1) := by
    have hlag := Subgroup.card_mul_index N.ker
    have heq : N.ker.index = Nat.card N.range := by
      rw [Subgroup.index_eq_card]
      exact Nat.card_congr (QuotientGroup.quotientKerEquivRange N).toEquiv
    rw [heq] at hlag
    rw [hlag, Nat.card_eq_fintype_card, Fintype.card_units, hcard]
    zify [show 1 ≤ Q from hQ_pos, show 1 ≤ Q ^ 2 by nlinarith]
    ring
  have hker_eq : Nat.card N.ker = Q + 1 := by
    have hprod_le : (Q - 1) * (Q + 1) ≤ (Q - 1) * Nat.card N.ker := by
      rw [← hmul_card, mul_comm (Q - 1)]
      exact Nat.mul_le_mul_left _ hrange_le
    have hge : Q + 1 ≤ Nat.card N.ker := Nat.le_of_mul_le_mul_left hprod_le (by omega)
    omega
  have hrange_eq : Nat.card N.range = Q - 1 := by
    have hprod_le : (Q + 1) * (Q - 1) ≤ (Q + 1) * Nat.card N.range := by
      rw [mul_comm (Q + 1), ← hmul_card]
      exact Nat.mul_le_mul_right _ hker_le
    have hge : Q - 1 ≤ Nat.card N.range := Nat.le_of_mul_le_mul_left hprod_le (by omega)
    omega
  -- Every fixed unit lies in `N.range` by cardinality.
  have hmem_range : Units.mk0 c hc0 ∈ N.range := by
    let f : N.range → {u : Kˣ // σ u = u} := fun ⟨y, hy⟩ ↦ ⟨y, by
      obtain ⟨x, hx⟩ := hy
      rw [← hx, hσ]
      change ((x : K) ^ (Q + 1)) ^ Q = (x : K) ^ (Q + 1)
      have hpowK : (x : K) ^ (Q ^ 2 - 1) = 1 := by
        have := FiniteField.pow_card_sub_one_eq_one (x : K) x.ne_zero
        rwa [hcard] at this
      have hexp : (Q + 1) * Q = (Q ^ 2 - 1) + (Q + 1) := by
        have : 1 ≤ Q ^ 2 := by nlinarith
        zify [this]; ring
      rw [← pow_mul, hexp, pow_add, hpowK, one_mul]⟩
    have hf_inj : Function.Injective f := fun ⟨_, _⟩ ⟨_, _⟩ h ↦
      Subtype.ext (congrArg (Subtype.val : {c : Kˣ // σ c = c} → Kˣ) h)
    have hf_card : Fintype.card N.range = Fintype.card {u : Kˣ // σ u = u} := by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hrange_eq]
      have h := card_fixedSubfield_eq hcard hσ
      let eSplit : {c : K // σ c = c} ≃ Option {u : Kˣ // σ u = u} :=
        { toFun := fun ⟨c, hc⟩ ↦ if h0 : c = 0 then none else some ⟨Units.mk0 c h0, hc⟩
          invFun := fun
            | none => ⟨0, map_zero σ⟩
            | some ⟨u, hu⟩ => ⟨u, hu⟩
          left_inv := fun ⟨c, _⟩ ↦ by by_cases h0 : c = 0 <;> simp [h0]
          right_inv := fun
            | none => by simp
            | some ⟨u, _⟩ => by simp [u.ne_zero] }
      rw [Nat.card_congr eSplit, Nat.card_eq_fintype_card, Fintype.card_option,
        ← Nat.card_eq_fintype_card] at h
      omega
    have hf_surj : Function.Surjective f :=
      ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, hf_card⟩).2
    obtain ⟨⟨y, hy⟩, hy_eq⟩ := hf_surj ⟨Units.mk0 c hc0, hc_fix⟩
    have hyc : y = Units.mk0 c hc0 := congrArg Subtype.val hy_eq
    exact hyc ▸ hy
  obtain ⟨x₀, hx₀⟩ := hmem_range
  let eFib : {x : K // x * σ x = c} ≃ N.ker :=
    { toFun := fun ⟨x, hx⟩ ↦
        have hx_ne : x ≠ 0 := fun h0 ↦ hc0 (by rw [h0, zero_mul] at hx; exact hx.symm)
        ⟨Units.mk0 x hx_ne * x₀⁻¹, by
          rw [MonoidHom.mem_ker, map_mul, map_inv, hx₀]
          have hN : N (Units.mk0 x hx_ne) = Units.mk0 c hc0 := by
            apply Units.ext
            change x ^ (Q + 1) = c
            rw [pow_succ', ← hσ, hx]
          rw [hN, mul_inv_cancel]⟩
      invFun := fun ⟨u, hu⟩ ↦
        ⟨((u * x₀ : Kˣ) : K), by
          rw [hσ, ← pow_succ']
          change ((N (u * x₀) : Kˣ) : K) = c
          rw [map_mul, MonoidHom.mem_ker.mp hu, one_mul, hx₀]
          rfl⟩
      left_inv := fun ⟨x, hx⟩ ↦ by
        simp [mul_assoc]
      right_inv := fun ⟨u, hu⟩ ↦ by
        apply Subtype.ext; apply Units.ext
        simp [mul_assoc] }
  rw [Nat.card_congr eFib, hker_eq]

/-- Existence of a unit `x : K` with `x * σ x = c` for every nonzero `σ`-fixed scalar `c`. -/
theorem exists_mul_sigma_eq (hcard : Fintype.card K = Q ^ 2) (hσ : ∀ x : K, σ x = x ^ Q)
    {c : K} (hc_fix : σ c = c) (hc0 : c ≠ 0) :
    ∃ x : K, x * σ x = c := by
  have hpos : 0 < Nat.card {x : K // x * σ x = c} := by
    rw [norm_surjective_and_card_fiber hcard hσ hc_fix hc0]
    omega
  obtain ⟨⟨x, hx⟩⟩ := (Nat.card_pos_iff.mp hpos).1
  exact ⟨x, hx⟩

/-- Number of skew-Hermitian scalars `{a : K // a + σ a = 0}` is `Q`. -/
theorem card_skewHermitian_scalars (hcard : Fintype.card K = Q ^ 2) (hσ : ∀ x : K, σ x = x ^ Q) :
    Nat.card {a : K // a + σ a = 0} = Q := by
  have hQ_gt1 : 1 < Q := by
    have h1 : 1 < Q ^ 2 := hcard ▸ Fintype.one_lt_card
    nlinarith
  have hσ_invol : Function.Involutive σ := fun x ↦ by
    rw [hσ, hσ, ← pow_mul, ← sq]
    have h := FiniteField.pow_card x
    rwa [hcard] at h
  -- Pick `δ ≠ 0` with `σ δ = -δ`.
  have hex_ne : ∃ x : K, σ x ≠ x := by
    by_contra hall; push Not at hall
    have h1 := card_fixedSubfield_eq hcard hσ
    have h2' : Nat.card {c : K // σ c = c} = Q ^ 2 := by
      rw [← hcard, ← Nat.card_eq_fintype_card]
      exact Nat.card_congr
        { toFun := Subtype.val
          invFun := fun x ↦ ⟨x, hall x⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    nlinarith
  obtain ⟨x₀, hx₀⟩ := hex_ne
  let δ : K := x₀ - σ x₀
  have hδ_ne : δ ≠ 0 := sub_ne_zero.mpr hx₀.symm
  have hδ_skew : σ δ = -δ := by
    dsimp only [δ]
    rw [map_sub, hσ_invol x₀, neg_sub]
  let e : {a : K // a + σ a = 0} ≃ {c : K // σ c = c} :=
    { toFun := fun ⟨a, ha⟩ ↦ ⟨a * δ⁻¹, by
        have hσa : σ a = -a := eq_neg_of_add_eq_zero_right ha
        rw [map_mul, map_inv₀, hσa, hδ_skew, inv_neg, neg_mul_neg]⟩
      invFun := fun ⟨c, hc⟩ ↦ ⟨c * δ, by
        rw [map_mul, hc, hδ_skew, mul_neg, add_neg_cancel]⟩
      left_inv := fun ⟨a, _⟩ ↦ Subtype.ext (inv_mul_cancel_right₀ hδ_ne a)
      right_inv := fun ⟨c, _⟩ ↦ Subtype.ext (mul_inv_cancel_right₀ hδ_ne c) }
  rw [Nat.card_congr e, card_fixedSubfield_eq hcard hσ]

end NormSurjectivity

/-! ### 3. Gram–Schmidt Orthonormalization for Finite-Field Hermitian Forms -/

section HermitianGramSchmidt

/-- **Gram–Schmidt orthonormalization** for any nondegenerate $\sigma$-Hermitian form on a
finite-dimensional $K$-vector space $V$ over a finite field $K$ with $|K| = Q^2$ and
$\sigma(x) = x^Q$ (odd characteristic). -/
theorem exists_orthonormal_basis_hermitian {K V : Type*} [Field K] [Fintype K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {Q : ℕ} {σ : K ≃+* K} (hcard : Fintype.card K = Q ^ 2) (hσ : ∀ x : K, σ x = x ^ Q)
    (h2 : (2 : K) ≠ 0) (H : V → V → K)
    (hadd₁ : ∀ u₁ u₂ v, H (u₁ + u₂) v = H u₁ v + H u₂ v)
    (hsmul₁ : ∀ c u v, H (c • u) v = c * H u v)
    (hsym : ∀ u v, H v u = σ (H u v))
    (hnondeg : ∀ u, (∀ v, H u v = 0) → u = 0) :
    ∃ b : Module.Basis (Fin (Module.finrank K V)) K V,
      ∀ i j, H (b i) (b j) = if i = j then 1 else 0 := by
  have hσ_invol : Function.Involutive σ := fun x ↦ by
    rw [hσ, hσ, ← pow_mul, ← sq]
    have h := FiniteField.pow_card x
    rwa [hcard] at h
  have hadd₂ : ∀ u v₁ v₂, H u (v₁ + v₂) = H u v₁ + H u v₂ := fun u v₁ v₂ ↦ by
    calc H u (v₁ + v₂) = σ (H (v₁ + v₂) u) := hsym (v₁ + v₂) u
      _ = σ (H v₁ u + H v₂ u) := by rw [hadd₁]
      _ = σ (H v₁ u) + σ (H v₂ u) := map_add σ _ _
      _ = H u v₁ + H u v₂ := by rw [← hsym v₁ u, ← hsym v₂ u]
  have hsmul₂ : ∀ c u v, H u (c • v) = σ c * H u v := fun c u v ↦ by
    calc H u (c • v) = σ (H (c • v) u) := hsym (c • v) u
      _ = σ (c * H v u) := by rw [hsmul₁]
      _ = σ c * σ (H v u) := map_mul σ _ _
      _ = σ c * H u v := by rw [← hsym v u]
  have hzero₁ : ∀ v, H 0 v = 0 := fun v ↦ by
    have := hsmul₁ 0 0 v; simpa using this
  have hzero₂ : ∀ u, H u 0 = 0 := fun u ↦ by
    have := hsmul₂ 0 u 0; simpa using this
  -- Prove by strong induction on `n = Module.finrank K V`.
  suffices hall : ∀ (n : ℕ) (W : Submodule K V), Module.finrank K W = n →
      (∀ u ∈ W, (∀ v ∈ W, H u v = 0) → u = 0) →
      ∃ b : Module.Basis (Fin n) K W, ∀ i j, H (b i).1 (b j).1 = if i = j then 1 else 0 by
    obtain ⟨b, hb⟩ := hall (Module.finrank K V) ⊤ (finrank_top K V) (fun u _ hu ↦
      hnondeg u fun v ↦ hu v trivial)
    exact ⟨b.map (Submodule.topEquiv (R := K) (M := V)), fun i j ↦ by simpa using hb i j⟩
  intro n
  induction n with
  | zero =>
    intro W hW _
    have : Subsingleton W := Module.finrank_zero_iff.mp hW
    exact ⟨Module.Basis.empty W, fun i ↦ Fin.elim0 i⟩
  | succ n ih =>
    intro W hW hW_nondeg
    -- Step 1: Find `u ∈ W` with `H u u ≠ 0`.
    have hex_aniso : ∃ u ∈ W, H u u ≠ 0 := by
      by_contra hall0; push Not at hall0
      have hW_ne : W ≠ ⊥ := by
        intro hbot; rw [hbot, finrank_bot] at hW; omega
      obtain ⟨x, hxW, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW_ne
      have hex_y : ∃ y ∈ W, H x y ≠ 0 := by
        by_contra h0; push Not at h0
        exact hx0 (hW_nondeg x hxW h0)
      obtain ⟨y, hyW, hxy⟩ := hex_y
      let c : K := (H x y)⁻¹
      have hmem : c • x + y ∈ W := W.add_mem (W.smul_mem c hxW) hyW
      have hval := hall0 (c • x + y) hmem
      have hcalc : H (c • x + y) (c • x + y) = 2 := by
        have h1 : H (c • x) (c • x) = 0 := by rw [hsmul₁, hsmul₂, hall0 x hxW, mul_zero, mul_zero]
        have h2' : H (c • x) y = 1 := by rw [hsmul₁]; exact inv_mul_cancel₀ hxy
        have h3 : H y (c • x) = 1 := by rw [hsym, h2', map_one]
        have h4 : H y y = 0 := hall0 y hyW
        rw [hadd₁, hadd₂, hadd₂, h1, h2', h3, h4]
        ring
      exact h2 (hcalc.symm.trans hval)
    obtain ⟨u₀, hu₀W, hu₀_ne⟩ := hex_aniso
    have hu₀_fix : σ (H u₀ u₀) = H u₀ u₀ := (hsym u₀ u₀).symm
    obtain ⟨t, ht⟩ := exists_mul_sigma_eq hcard hσ (by rw [map_inv₀, hu₀_fix]) (inv_ne_zero hu₀_ne)
    let u : V := t • u₀
    have huW : u ∈ W := W.smul_mem t hu₀W
    have huu : H u u = 1 := by
      rw [hsmul₁, hsmul₂, ← mul_assoc, mul_comm t (σ t), mul_assoc]
      calc σ t * (t * H u₀ u₀) = (t * σ t) * H u₀ u₀ := by ring
        _ = (H u₀ u₀)⁻¹ * H u₀ u₀ := by rw [ht]
        _ = 1 := inv_mul_cancel₀ hu₀_ne
    -- Step 2: Orthogonal complement `W' = {v ∈ W | H v u = 0}` inside `W`.
    let φ : W →ₗ[K] K :=
      { toFun := fun v ↦ H v.1 u
        map_add' := fun v₁ v₂ ↦ hadd₁ v₁.1 v₂.1 u
        map_smul' := fun c v ↦ by simp [hsmul₁] }
    have hφ_surj : Function.Surjective φ := fun c ↦
      ⟨c • ⟨u, huW⟩, by simp [φ, hsmul₁, huu]⟩
    let W' : Submodule K V := (LinearMap.ker φ).map W.subtype
    have hW'_le : W' ≤ W := Submodule.map_subtype_le W _
    have hmem_W' : ∀ v : V, v ∈ W' ↔ v ∈ W ∧ H v u = 0 := fun v ↦ by
      simp only [W', Submodule.mem_map, LinearMap.mem_ker, Submodule.coe_subtype, φ,
        LinearMap.coe_mk, AddHom.coe_mk]
      exact ⟨fun ⟨⟨w, hw⟩, hwu, hweq⟩ ↦ hweq ▸ ⟨hw, hwu⟩,
        fun ⟨hvW, hvu⟩ ↦ ⟨⟨v, hvW⟩, hvu, rfl⟩⟩
    have hfinrank_W' : Module.finrank K W' = n := by
      have hker_eq : Module.finrank K (LinearMap.ker φ) = n := by
        have hrn := LinearMap.finrank_range_add_finrank_ker φ
        rw [LinearMap.range_eq_top.mpr hφ_surj, finrank_top, Module.finrank_self, hW] at hrn
        omega
      rw [← hker_eq]
      exact LinearEquiv.finrank_eq (Submodule.equivMapOfInjective W.subtype
        (Submodule.injective_subtype W) (LinearMap.ker φ)).symm
    have hW'_nondeg : ∀ x ∈ W', (∀ y ∈ W', H x y = 0) → x = 0 := by
      intro x hxW' hxy
      obtain ⟨hxW, hxu⟩ := (hmem_W' x).mp hxW'
      refine hW_nondeg x hxW fun v hvW ↦ ?_
      let w := v - H v u • u
      have hwW' : w ∈ W' := (hmem_W' w).mpr ⟨W.sub_mem hvW (W.smul_mem _ huW), by
        have : H (v - H v u • u) u = H v u - H v u * H u u := by
          rw [sub_eq_add_neg, hadd₁, show -(H v u • u) = (-H v u) • u by rw [neg_smul],
            hsmul₁, neg_mul, ← sub_eq_add_neg]
        rw [this, huu, mul_one, sub_self]⟩
      have hxw := hxy w hwW'
      have hdecomp : v = w + H v u • u := (sub_add_cancel v _).symm
      rw [hdecomp, hadd₂, hxw, zero_add, hsmul₂, hxu, mul_zero]
    obtain ⟨b', hb'⟩ := ih W' hfinrank_W' hW'_nondeg
    -- Combine `⟨u, huW⟩` with `b'` into a basis of `W`.
    let vfam : Fin (n + 1) → W :=
      Fin.cons ⟨u, huW⟩ (fun j ↦ ⟨(b' j).1, hW'_le (b' j).2⟩)
    have hvfam_ortho : ∀ i j : Fin (n + 1), H (vfam i).1 (vfam j).1 = if i = j then 1 else 0 := by
      intro i j
      refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
      · simp [vfam, huu]
      · simp only [vfam, Fin.cons_zero, Fin.cons_succ, (Fin.succ_ne_zero j').symm, ↓reduceIte]
        rw [hsym, ((hmem_W' (b' j').1).mp (b' j').2).2, map_zero]
      · simp only [vfam, Fin.cons_zero, Fin.cons_succ, Fin.succ_ne_zero i', ↓reduceIte]
        exact ((hmem_W' (b' i').1).mp (b' i').2).2
      · simp only [vfam, Fin.cons_succ, Fin.succ_inj]
        exact hb' i' j'
    have hlin : LinearIndependent K vfam := by
      rw [Fintype.linearIndependent_iff]
      intro c hc i
      have h0 : H (∑ j : Fin (n + 1), c j • (vfam j).1) (vfam i).1 = 0 := by
        have hsum : (∑ j : Fin (n + 1), c j • (vfam j).1) = 0 := by
          simpa using congrArg Subtype.val hc
        rw [hsum, hzero₁]
      have hlin_sum : ∀ (s : Finset (Fin (n + 1))) (f : Fin (n + 1) → V) (w : V),
          H (∑ j ∈ s, f j) w = ∑ j ∈ s, H (f j) w := by
        intro s f w
        classical
        induction s using Finset.induction with
        | empty => simp [hzero₁]
        | insert a s ha ihs =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, hadd₁, ihs]
      rw [hlin_sum] at h0
      simp_rw [hsmul₁, hvfam_ortho] at h0
      simpa using h0
    exact ⟨basisOfLinearIndependentOfCardEqFinrank hlin (by rw [Fintype.card_fin, hW]),
      fun i j ↦ by simp [hvfam_ortho]⟩

end HermitianGramSchmidt

/-! ### 4. Vector Counts and Exact Cardinality of $\mathrm{U}(e, K, \sigma)$ -/

section UnitaryCardinality

variable {K : Type*} [Field K] [Fintype K] {Q : ℕ} {σ : K ≃+* K}

/-- Exact closed forms for `#{v ∈ K^e | H(v, v) = 0}` and `#{v ∈ K^e | H(v, v) = 1}`. -/
theorem card_hermitianPair_zero_and_one (hcard : Fintype.card K = Q ^ 2)
    (hσ : ∀ x : K, σ x = x ^ Q) (e : ℕ) :
    Nat.card {v : Fin e → K // hermitianPair σ v v = 0} =
      (if e = 0 then 1
       else if Even e then Q ^ (2 * e - 1) + (Q - 1) * Q ^ (e - 1)
       else Q ^ (2 * e - 1) - (Q - 1) * Q ^ (e - 1)) ∧
    Nat.card {v : Fin e → K // hermitianPair σ v v = 1} =
      (if e = 0 then 0
       else if Even e then Q ^ (e - 1) * (Q ^ e - 1)
       else Q ^ (e - 1) * (Q ^ e + 1)) := by
  classical
  have hQ_gt1 : 1 < Q := by
    have h1 : 1 < Q ^ 2 := hcard ▸ Fintype.one_lt_card
    nlinarith
  have hQ_pos : 0 < Q := by omega
  have hσ_invol : Function.Involutive σ := fun x ↦ by
    rw [hσ, hσ, ← pow_mul, ← sq]
    have h := FiniteField.pow_card x
    rwa [hcard] at h
  -- For any nonzero `σ`-fixed `c`, `#{v | H(v, v) = c} = #{v | H(v, v) = 1}`.
  have hcard_eq_one : ∀ (n : ℕ) {c : K}, σ c = c → c ≠ 0 →
      Nat.card {v : Fin n → K // hermitianPair σ v v = c} =
        Nat.card {v : Fin n → K // hermitianPair σ v v = 1} := by
    intro n c hc_fix hc0
    obtain ⟨t, ht⟩ := exists_mul_sigma_eq hcard hσ hc_fix hc0
    have ht0 : t ≠ 0 := fun h0 ↦ hc0 (by rw [h0, zero_mul] at ht; exact ht.symm)
    refine Nat.card_congr
      { toFun := fun ⟨v, hv⟩ ↦ ⟨fun i ↦ t⁻¹ * v i, by
          dsimp only [hermitianPair] at hv ⊢
          have : ∑ i : Fin n, (t⁻¹ * v i) * σ (t⁻¹ * v i) =
              (t * σ t)⁻¹ * ∑ i : Fin n, v i * σ (v i) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [map_mul, map_inv₀]; ring
          rw [this, ht, hv, inv_mul_cancel₀ hc0]⟩
        invFun := fun ⟨v, hv⟩ ↦ ⟨fun i ↦ t * v i, by
          dsimp only [hermitianPair] at hv ⊢
          have : ∑ i : Fin n, (t * v i) * σ (t * v i) =
              (t * σ t) * ∑ i : Fin n, v i * σ (v i) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [map_mul]; ring
          rw [this, ht, hv, mul_one]⟩
        left_inv := fun ⟨v, _⟩ ↦ Subtype.ext (funext fun i ↦ mul_inv_cancel_left₀ ht0 _)
        right_inv := fun ⟨v, _⟩ ↦ Subtype.ext (funext fun i ↦ inv_mul_cancel_left₀ ht0 _) }
  -- Partition `Fin n → K` by `hermitianPair σ v v ∈ {c : K // σ c = c}`:
  have htotal : ∀ n : ℕ,
      Nat.card {v : Fin n → K // hermitianPair σ v v = 0} +
        (Q - 1) * Nat.card {v : Fin n → K // hermitianPair σ v v = 1} = Q ^ (2 * n) := by
    intro n
    let ePart : (Fin n → K) ≃
        Σ c : {c : K // σ c = c}, {v : Fin n → K // hermitianPair σ v v = c.1} :=
      { toFun := fun v ↦ ⟨⟨hermitianPair σ v v, by
          dsimp only [hermitianPair]
          rw [map_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [map_mul, hσ_invol, mul_comm]⟩, ⟨v, rfl⟩⟩
        invFun := fun ⟨_, ⟨v, _⟩⟩ ↦ v
        left_inv := fun _ ↦ rfl
        right_inv := fun x ↦ by
          rcases x with ⟨⟨c, hc⟩, ⟨v, hv⟩⟩
          dsimp only at hv ⊢
          subst hv
          rfl }
    have hsum := Nat.card_congr ePart
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, hcard, ← pow_mul,
      Nat.card_eq_fintype_card, Fintype.card_sigma] at hsum
    have h0mem : (⟨0, map_zero σ⟩ : {c : K // σ c = c}) ∈ Finset.univ := Finset.mem_univ _
    rw [← Finset.add_sum_erase _ _ h0mem] at hsum
    have herase : ∑ c ∈ (Finset.univ : Finset {c : K // σ c = c}).erase ⟨0, map_zero σ⟩,
        Fintype.card {v : Fin n → K // hermitianPair σ v v = c.1} =
        (Q - 1) * Nat.card {v : Fin n → K // hermitianPair σ v v = 1} := by
      have hconst : ∀ c ∈ (Finset.univ : Finset {c : K // σ c = c}).erase ⟨0, map_zero σ⟩,
          Fintype.card {v : Fin n → K // hermitianPair σ v v = c.1} =
            Nat.card {v : Fin n → K // hermitianPair σ v v = 1} := fun c hc ↦ by
        rw [← Nat.card_eq_fintype_card]
        exact hcard_eq_one n c.2 fun h0 ↦ (Finset.mem_erase.mp hc).1 (Subtype.ext h0)
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul,
        Finset.card_erase_of_mem h0mem, Finset.card_univ, ← Nat.card_eq_fintype_card,
        card_fixedSubfield_eq hcard hσ]
    rw [herase, ← Nat.card_eq_fintype_card] at hsum
    linarith
  -- Step recurrence: `z (n + 1) = z n + (Q^2 - 1) * u n`.
  have hrec : ∀ n : ℕ,
      Nat.card {v : Fin (n + 1) → K // hermitianPair σ v v = 0} =
        Nat.card {v : Fin n → K // hermitianPair σ v v = 0} +
          (Q ^ 2 - 1) * Nat.card {v : Fin n → K // hermitianPair σ v v = 1} := by
    intro n
    let eSplit : {v : Fin (n + 1) → K // hermitianPair σ v v = 0} ≃
        Σ x : K, {w : Fin n → K // hermitianPair σ w w = -(x * σ x)} :=
      { toFun := fun ⟨v, hv⟩ ↦ ⟨v 0, ⟨fun i ↦ v i.succ, by
          dsimp only [hermitianPair] at hv ⊢
          rw [Fin.sum_univ_succ] at hv
          exact eq_neg_of_add_eq_zero_right hv⟩⟩
        invFun := fun ⟨x, ⟨w, hw⟩⟩ ↦ ⟨Fin.cons x w, by
          dsimp only [hermitianPair] at hw ⊢
          rw [Fin.sum_univ_succ, Fin.cons_zero]
          simp only [Fin.cons_succ]
          rw [hw, add_neg_cancel]⟩
        left_inv := fun ⟨v, _⟩ ↦ Subtype.ext (Fin.cons_self_tail v)
        right_inv := fun ⟨x, ⟨w, hw⟩⟩ ↦ by
          refine Sigma.ext rfl (heq_of_eq (Subtype.ext (funext fun _ ↦ rfl))) }
    rw [Nat.card_congr eSplit, Nat.card_eq_fintype_card, Fintype.card_sigma]
    have h0mem : (0 : K) ∈ Finset.univ := Finset.mem_univ _
    rw [← Finset.add_sum_erase _ _ h0mem]
    have hzero : Fintype.card {w : Fin n → K // hermitianPair σ w w = -(0 * σ 0)} =
        Nat.card {v : Fin n → K // hermitianPair σ v v = 0} := by
      simp [Nat.card_eq_fintype_card]
    have hrest : ∑ x ∈ Finset.univ.erase (0 : K),
        Fintype.card {w : Fin n → K // hermitianPair σ w w = -(x * σ x)} =
        (Q ^ 2 - 1) * Nat.card {v : Fin n → K // hermitianPair σ v v = 1} := by
      have hconst : ∀ x ∈ Finset.univ.erase (0 : K),
          Fintype.card {w : Fin n → K // hermitianPair σ w w = -(x * σ x)} =
            Nat.card {v : Fin n → K // hermitianPair σ v v = 1} := fun x hx ↦ by
        have hx0 : x ≠ 0 := (Finset.mem_erase.mp hx).1
        rw [← Nat.card_eq_fintype_card]
        refine hcard_eq_one n ?_ (neg_ne_zero.mpr (mul_ne_zero hx0 (by
          intro h0; exact hx0 (σ.injective (h0.trans (map_zero σ).symm)))))
        rw [map_neg, map_mul, hσ_invol, mul_comm]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul,
        Finset.card_erase_of_mem h0mem, Finset.card_univ, hcard]
    rw [hzero, hrest]
  induction e with
  | zero =>
    constructor
    · simp only [↓reduceIte]
      have : Unique {v : Fin 0 → K // hermitianPair σ v v = 0} :=
        { default := ⟨Fin.elim0, by simp [hermitianPair]⟩
          uniq := fun ⟨v, _⟩ ↦ Subtype.ext (funext fun i ↦ Fin.elim0 i) }
      exact Nat.card_unique
    · simp only [↓reduceIte]
      have : IsEmpty {v : Fin 0 → K // hermitianPair σ v v = 1} :=
        ⟨fun ⟨_, hv⟩ ↦ by simp [hermitianPair] at hv⟩
      exact Nat.card_eq_zero.mpr (Or.inl this)
  | succ e ih =>
    obtain ⟨ihz, ihu⟩ := ih
    have hrec_e := hrec e
    have htot_succ := htotal (e + 1)
    rw [ihz, ihu] at hrec_e
    cases e with
    | zero =>
      simp only [↓reduceIte, mul_zero, add_zero] at hrec_e
      have hz1 : Nat.card {v : Fin 1 → K // hermitianPair σ v v = 0} = 1 := by
        simpa using hrec_e
      have hu1 : Nat.card {v : Fin 1 → K // hermitianPair σ v v = 1} = Q + 1 := by
        rw [hz1] at htot_succ
        have hq2 : Q ^ (2 * 1) = Q ^ 2 := by ring
        rw [hq2] at htot_succ
        have hdiff : (Q - 1) * (Q + 1) = Q ^ 2 - 1 := by
          zify [show 1 ≤ Q from hQ_pos, show 1 ≤ Q ^ 2 by nlinarith]; ring
        have hq2_pos : 1 ≤ Q ^ 2 := by nlinarith
        have h1 : (Q - 1) * Nat.card {v : Fin 1 → K // hermitianPair σ v v = 1} =
            (Q - 1) * (Q + 1) := by
          rw [hdiff]
          zify [hq2_pos] at htot_succ ⊢
          linarith
        exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < Q - 1) h1
      simp only [Nat.succ_ne_zero, ↓reduceIte, show ¬Even 1 by decide, Nat.sub_self, pow_zero,
        one_mul]
      refine ⟨?_, by simpa [pow_one] using hu1⟩
      rw [hz1, show 2 * (0 + 1) - 1 = 1 by decide, pow_one]
      omega
    | succ k =>
      have hne1 : k + 1 ≠ 0 := Nat.succ_ne_zero k
      have hne2 : k + 2 ≠ 0 := Nat.succ_ne_zero (k + 1)
      simp only [hne1, hne2, ↓reduceIte] at hrec_e ⊢
      by_cases hk : Even (k + 1)
      · have hk2 : ¬Even (k + 2) := by
          rw [Nat.even_add_one]; exact not_not.mpr hk
        simp only [hk, hk2, ↓reduceIte] at hrec_e ⊢
        have h3 : (Q - 1) * Q ^ (k + 1) ≤ Q ^ (2 * k + 3) := by
          have he1 : 2 * k + 3 = (k + 2) + (k + 1) := by omega
          conv_rhs => rw [he1, pow_add]
          exact Nat.mul_le_mul_right (Q ^ (k + 1)) (le_trans (Nat.sub_le Q 1)
            (Nat.le_self_pow hne2 Q))
        have hz_eq : Nat.card {v : Fin (k + 2) → K // hermitianPair σ v v = 0} =
            Q ^ (2 * (k + 2) - 1) - (Q - 1) * Q ^ (k + 1) := by
          rw [hrec_e]
          have h1 : 1 ≤ Q ^ (k + 1) := Nat.one_le_pow _ _ hQ_pos
          have h2 : 1 ≤ Q ^ 2 := by nlinarith
          have he1 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
          have he2 : 2 * (k + 2) - 1 = 2 * k + 3 := by omega
          rw [he1, he2, show k + 1 - 1 = k by omega]
          zify [h1, h2, h3, hQ_pos]
          ring
        have hu_eq : Nat.card {v : Fin (k + 2) → K // hermitianPair σ v v = 1} =
            Q ^ (k + 1) * (Q ^ (k + 2) + 1) := by
          rw [hz_eq] at htot_succ
          have hmul : (Q - 1) * Nat.card {v : Fin (k + 2) → K // hermitianPair σ v v = 1} =
              (Q - 1) * (Q ^ (k + 1) * (Q ^ (k + 2) + 1)) := by
            have he2 : 2 * (k + 2) - 1 = 2 * k + 3 := by omega
            have he3 : 2 * (k + 2) = 2 * k + 4 := by omega
            rw [he2, he3] at htot_succ
            zify [h3, hQ_pos] at htot_succ ⊢
            linarith [show (Q : ℤ) ^ (2 * k + 4) - ((Q : ℤ) ^ (2 * k + 3) -
              ((Q : ℤ) - 1) * (Q : ℤ) ^ (k + 1)) =
              ((Q : ℤ) - 1) * ((Q : ℤ) ^ (k + 1) * ((Q : ℤ) ^ (k + 2) + 1)) by ring]
          exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < Q - 1) hmul
        exact ⟨hz_eq, hu_eq⟩
      · have hk2 : Even (k + 2) := by rwa [Nat.even_add_one]
        simp only [hk, hk2, ↓reduceIte] at hrec_e ⊢
        have hz_eq : Nat.card {v : Fin (k + 2) → K // hermitianPair σ v v = 0} =
            Q ^ (2 * (k + 2) - 1) + (Q - 1) * Q ^ (k + 1) := by
          rw [hrec_e]
          have h2 : 1 ≤ Q ^ 2 := by nlinarith
          have h3 : (Q - 1) * Q ^ k ≤ Q ^ (2 * k + 1) := by
            have he1 : 2 * k + 1 = (k + 1) + k := by omega
            rw [he1, pow_add]
            exact Nat.mul_le_mul_right (Q ^ k) (le_trans (Nat.sub_le Q 1)
              (Nat.le_self_pow hne1 Q))
          have he1 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
          have he2 : 2 * (k + 2) - 1 = 2 * k + 3 := by omega
          rw [he1, he2, show k + 1 - 1 = k by omega]
          zify [h2, h3, hQ_pos]
          ring
        have hu_eq : Nat.card {v : Fin (k + 2) → K // hermitianPair σ v v = 1} =
            Q ^ (k + 1) * (Q ^ (k + 2) - 1) := by
          rw [hz_eq] at htot_succ
          have h1 : 1 ≤ Q ^ (k + 2) := Nat.one_le_pow _ _ hQ_pos
          have hmul : (Q - 1) * Nat.card {v : Fin (k + 2) → K // hermitianPair σ v v = 1} =
              (Q - 1) * (Q ^ (k + 1) * (Q ^ (k + 2) - 1)) := by
            have he2 : 2 * (k + 2) - 1 = 2 * k + 3 := by omega
            have he3 : 2 * (k + 2) = 2 * k + 4 := by omega
            rw [he2, he3] at htot_succ
            zify [h1, hQ_pos] at htot_succ ⊢
            linarith [show (Q : ℤ) ^ (2 * k + 4) - ((Q : ℤ) ^ (2 * k + 3) +
              ((Q : ℤ) - 1) * (Q : ℤ) ^ (k + 1)) =
              ((Q : ℤ) - 1) * ((Q : ℤ) ^ (k + 1) * ((Q : ℤ) ^ (k + 2) - 1)) by ring]
          exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < Q - 1) hmul
        exact ⟨hz_eq, hu_eq⟩

private lemma exists_unitary_mulVec_eq_unit (hcard : Fintype.card K = Q ^ 2)
    (hσ : ∀ x : K, σ x = x ^ Q) (h2 : (2 : K) ≠ 0) {e : ℕ}
    {v : Fin (e + 1) → K} (hv : hermitianPair σ v v = 1) :
    ∃ g : UnitaryGroup (Fin (e + 1)) σ,
      (g.1 : _root_.Matrix (Fin (e + 1)) (Fin (e + 1)) K) *ᵥ Pi.single 0 1 = v := by
  have hσ_invol : Function.Involutive σ := fun x ↦ by
    rw [hσ, hσ, ← pow_mul, ← sq]
    have h := FiniteField.pow_card x
    rwa [hcard] at h
  -- Orthogonal complement `W = {w | hermitianPair σ w v = 0}`.
  let φ : (Fin (e + 1) → K) →ₗ[K] K :=
    { toFun := fun w ↦ hermitianPair σ w v
      map_add' := fun w₁ w₂ ↦ by simp [hermitianPair, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c w ↦ by simp [hermitianPair, mul_assoc, Finset.mul_sum] }
  have hφ_surj : Function.Surjective φ := fun c ↦
    ⟨c • v, by
      change hermitianPair σ (c • v) v = c
      simp only [hermitianPair, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
      change c * hermitianPair σ v v = c
      rw [hv, mul_one]⟩
  let W := LinearMap.ker φ
  have hdimW : Module.finrank K W = e := by
    have hrn := LinearMap.finrank_range_add_finrank_ker φ
    rw [LinearMap.range_eq_top.mpr hφ_surj, finrank_top, Module.finrank_self,
      Module.finrank_fin_fun] at hrn
    change 1 + Module.finrank K W = e + 1 at hrn
    omega
  have hH_nondeg : ∀ u : W, (∀ w : W, hermitianPair σ u.1 w.1 = 0) → u = 0 := by
    intro u hu
    apply Subtype.ext
    ext i
    have hi : hermitianPair σ u.1 (Pi.single i 1) = 0 := by
      let y : Fin (e + 1) → K := Pi.single i 1
      let w : Fin (e + 1) → K := y - hermitianPair σ y v • v
      have hwW : w ∈ W := by
        rw [LinearMap.mem_ker]
        change hermitianPair σ w v = 0
        simp only [w, hermitianPair, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mul,
          Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
        change hermitianPair σ y v - hermitianPair σ y v * hermitianPair σ v v = 0
        rw [hv, mul_one, sub_self]
      have huw := hu ⟨w, hwW⟩
      have hdecomp : y = w + hermitianPair σ y v • v := (sub_add_cancel y _).symm
      change hermitianPair σ u.1 y = 0
      rw [hdecomp]
      rw [hermitianPair_eq_sum] at huw ⊢
      have hterm : ∀ j : Fin (e + 1),
          u.1 j * σ ((w + hermitianPair σ y v • v) j) =
            u.1 j * σ (w j) + σ (hermitianPair σ y v) * (u.1 j * σ (v j)) := fun j ↦ by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_mul]; ring
      rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_add_distrib, ← Finset.mul_sum]
      have huv : ∑ j : Fin (e + 1), u.1 j * σ (v j) = 0 := LinearMap.mem_ker.mp u.2
      rw [huw, huv, mul_zero, add_zero]
    have hi' : hermitianPair σ u.1 (Pi.single i 1) = u.1 i := by
      rw [hermitianPair_eq_sum, Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [hji]
      · intro h; exact absurd (Finset.mem_univ i) h
    exact hi'.symm.trans hi
  obtain ⟨b, hb⟩ := exists_orthonormal_basis_hermitian hcard hσ h2
    (fun (u w : W) ↦ hermitianPair σ u.1 w.1)
    (fun u₁ u₂ w ↦ by simp [hermitianPair, add_mul, Finset.sum_add_distrib])
    (fun c u w ↦ by simp [hermitianPair, mul_assoc, Finset.mul_sum])
    (fun u w ↦ by
      dsimp only [hermitianPair]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_mul, hσ_invol, mul_comm])
    hH_nondeg
  let cols : Fin (e + 1) → Fin (e + 1) → K :=
    Fin.cons v (fun j ↦ (b (j.cast hdimW.symm)).1)
  let M : _root_.Matrix (Fin (e + 1)) (Fin (e + 1)) K := Matrix.of fun i j ↦ cols j i
  have hM_unitary : conjTransposeMap σ M * M = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hsum : ∑ k : Fin (e + 1), conjTransposeMap σ M i k * M k j =
        hermitianPair σ (cols j) (cols i) := by
      dsimp only [hermitianPair, conjTransposeMap, M]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      exact mul_comm _ _
    rw [hsum]
    refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
    · dsimp only [cols]; rw [Fin.cons_zero, hv]; simp
    · dsimp only [cols]; rw [Fin.cons_zero, Fin.cons_succ]
      simp only [(Fin.succ_ne_zero j').symm, ↓reduceIte]
      exact LinearMap.mem_ker.mp (b (j'.cast hdimW.symm)).2
    · dsimp only [cols]; rw [Fin.cons_zero, Fin.cons_succ]
      simp only [Fin.succ_ne_zero i', ↓reduceIte]
      have hsym_v : hermitianPair σ v (b (i'.cast hdimW.symm)).1 =
          σ (hermitianPair σ (b (i'.cast hdimW.symm)).1 v) := by
        dsimp only [hermitianPair]
        rw [map_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [map_mul, hσ_invol, mul_comm]
      have hb0 : hermitianPair σ (b (i'.cast hdimW.symm)).1 v = 0 :=
        LinearMap.mem_ker.mp (b (i'.cast hdimW.symm)).2
      rw [hsym_v, hb0, map_zero]
    · dsimp only [cols]; rw [Fin.cons_succ, Fin.cons_succ]
      have hbij := hb (j'.cast hdimW.symm) (i'.cast hdimW.symm)
      have hiff : (j'.cast hdimW.symm = i'.cast hdimW.symm) ↔ i'.succ = j'.succ := by
        simp [Fin.ext_iff, eq_comm]
      simpa [hiff] using hbij
  have hM_unit : IsUnit M.det := by
    have hdet := congrArg Matrix.det hM_unitary
    rw [Matrix.det_mul, Matrix.det_one] at hdet
    exact isUnit_iff_exists_inv.mpr ⟨_, by rw [mul_comm]; exact hdet⟩
  let gGL : GL (Fin (e + 1)) K := ((Matrix.isUnit_iff_isUnit_det M).mpr hM_unit).unit
  have hgGL : (gGL : _root_.Matrix (Fin (e + 1)) (Fin (e + 1)) K) = M := IsUnit.unit_spec _
  refine ⟨⟨gGL, by rw [mem_unitaryGroup_iff, hgGL]; exact hM_unitary⟩, ?_⟩
  rw [hgGL]
  ext i
  simp only [M, mulVec, dotProduct, Matrix.of_apply, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  dsimp only [cols]; rw [Fin.cons_zero]

private def liftUnitaryMat {e : ℕ} (H : _root_.Matrix (Fin e) (Fin e) K) :
    _root_.Matrix (Fin (e + 1)) (Fin (e + 1)) K :=
  Matrix.of fun i j ↦
    Fin.cases (Fin.cases 1 (fun _ ↦ 0) j) (fun i' ↦ Fin.cases 0 (fun j' ↦ H i' j') j) i

/-- **Exact cardinality of the finite unitary group**: when `|K| = Q^2`, `σ x = x ^ Q`, and
`(2 : K) ≠ 0`, `Nat.card (UnitaryGroup (Fin e) σ) = unitaryGroupOrder Q e`. -/
theorem natCard_unitaryGroup (hcard : Fintype.card K = Q ^ 2) (hσ : ∀ x : K, σ x = x ^ Q)
    (h2 : (2 : K) ≠ 0) (e : ℕ) :
    Nat.card (UnitaryGroup (Fin e) σ) = unitaryGroupOrder Q e := by
  classical
  induction e with
  | zero =>
    rw [unitaryGroupOrder_zero]
    have : Unique (UnitaryGroup (Fin 0) σ) :=
      { default := 1
        uniq := fun g ↦ Subtype.ext (Units.ext (Matrix.ext fun i ↦ Fin.elim0 i)) }
    exact Nat.card_unique
  | succ e ih =>
    rw [unitaryGroupOrder_succ, ← ih]
    let UnitVec := {v : Fin (e + 1) → K // hermitianPair σ v v = 1}
    let _ : MulAction (UnitaryGroup (Fin (e + 1)) σ) UnitVec :=
      { smul := fun g v ↦ ⟨(g.1 : _root_.Matrix (Fin (e + 1)) (Fin (e + 1)) K) *ᵥ v.1, by
          rw [hermitianPair_mulVec, v.2]⟩
        one_smul := fun v ↦ Subtype.ext (by
          change ((1 : _root_.Matrix (Fin (e + 1)) (Fin (e + 1)) K) *ᵥ v.1) = v.1
          rw [one_mulVec])
        mul_smul := fun g h v ↦ Subtype.ext (by
          change ((g.1 : _root_.Matrix (Fin (e + 1)) (Fin (e + 1)) K) *
            (h.1 : _root_.Matrix (Fin (e + 1)) (Fin (e + 1)) K)) *ᵥ v.1 =
            (g.1 : _root_.Matrix (Fin (e + 1)) (Fin (e + 1)) K) *ᵥ
              ((h.1 : _root_.Matrix (Fin (e + 1)) (Fin (e + 1)) K) *ᵥ v.1)
          rw [← mulVec_mulVec]) }
    let v₀ : UnitVec := ⟨Pi.single 0 1, by simp [hermitianPair, Pi.single_apply, apply_ite σ]⟩
    have htrans : MulAction.IsPretransitive (UnitaryGroup (Fin (e + 1)) σ) UnitVec := by
      refine ⟨fun u w ↦ ?_⟩
      obtain ⟨gu, hgu⟩ := exists_unitary_mulVec_eq_unit hcard hσ h2 u.2
      obtain ⟨gw, hgw⟩ := exists_unitary_mulVec_eq_unit hcard hσ h2 w.2
      refine ⟨gw * gu⁻¹, ?_⟩
      apply Subtype.ext
      have hgu' : (gu : UnitaryGroup (Fin (e + 1)) σ) • v₀ = u := Subtype.ext hgu
      have hgw' : (gw : UnitaryGroup (Fin (e + 1)) σ) • v₀ = w := Subtype.ext hgw
      have hact : (gw * gu⁻¹) • u = w := by rw [mul_smul, ← hgu', inv_smul_smul, hgw']
      exact congrArg Subtype.val hact
    have horbit : MulAction.orbit (UnitaryGroup (Fin (e + 1)) σ) v₀ = Set.univ :=
      MulAction.orbit_eq_univ _ v₀
    let eStab : ↥(MulAction.stabilizer (UnitaryGroup (Fin (e + 1)) σ) v₀) ≃
        UnitaryGroup (Fin e) σ :=
      { toFun := fun ⟨g, hg⟩ ↦
          let A : _root_.Matrix (Fin (e + 1)) (Fin (e + 1)) K := g.1
          have hcol0 : ∀ i : Fin (e + 1), A i 0 = if i = 0 then 1 else 0 := by
            have hv0 : A *ᵥ Pi.single 0 1 = Pi.single 0 1 := congrArg Subtype.val hg
            intro i
            have := congrFun hv0 i
            simpa [mulVec, dotProduct, Pi.single_apply] using this
          have hrow0 : ∀ j : Fin e, A 0 j.succ = 0 := by
            intro j
            have h1 := congrFun (congrFun (mem_unitaryGroup_iff.mp g.2) 0) j.succ
            change (conjTransposeMap σ A * A) 0 j.succ =
              (1 : _root_.Matrix (Fin (e + 1)) (Fin (e + 1)) K) 0 j.succ at h1
            rw [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply] at h1
            have htail : ∑ i : Fin e, conjTransposeMap σ A 0 i.succ * A i.succ j.succ = 0 := by
              refine Finset.sum_eq_zero fun i _ ↦ ?_
              simp [conjTransposeMap_apply, hcol0 i.succ, Fin.succ_ne_zero]
            rw [htail, add_zero] at h1
            simpa [conjTransposeMap_apply, hcol0 0, (Fin.succ_ne_zero j).symm] using h1
          let M : _root_.Matrix (Fin e) (Fin e) K := A.submatrix Fin.succ Fin.succ
          have hM_unit : conjTransposeMap σ M * M = 1 := by
            ext i j
            have h1 := congrFun (congrFun (mem_unitaryGroup_iff.mp g.2) i.succ) j.succ
            change (conjTransposeMap σ A * A) i.succ j.succ =
              (1 : _root_.Matrix (Fin (e + 1)) (Fin (e + 1)) K) i.succ j.succ at h1
            rw [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply] at h1
            simp only [conjTransposeMap_apply, hrow0 i, map_zero, zero_mul, zero_add,
              Fin.succ_inj] at h1
            simpa [M, Matrix.mul_apply, Matrix.one_apply, conjTransposeMap_apply] using h1
          have hM_det : IsUnit M.det := by
            have := congrArg Matrix.det hM_unit
            rw [Matrix.det_mul, Matrix.det_one] at this
            exact isUnit_iff_exists_inv.mpr ⟨_, by rw [mul_comm]; exact this⟩
          ⟨((Matrix.isUnit_iff_isUnit_det M).mpr hM_det).unit, by
            rw [mem_unitaryGroup_iff, IsUnit.unit_spec]; exact hM_unit⟩
        invFun := fun h ↦
          let M := liftUnitaryMat (h.1 : _root_.Matrix (Fin e) (Fin e) K)
          have hM_unit : conjTransposeMap σ M * M = 1 := by
            ext i j
            rw [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply]
            refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
            · simp [M, liftUnitaryMat, conjTransposeMap_apply]
            · simp [M, liftUnitaryMat, conjTransposeMap_apply, (Fin.succ_ne_zero j').symm]
            · simp [M, liftUnitaryMat, conjTransposeMap_apply, Fin.succ_ne_zero i']
            · simp only [M, liftUnitaryMat, conjTransposeMap_apply, Matrix.of_apply, Fin.cases_zero,
                Fin.cases_succ, map_zero, zero_mul, zero_add, Fin.succ_inj]
              have := congrFun (congrFun (mem_unitaryGroup_iff.mp h.2) i') j'
              simpa [Matrix.mul_apply, Matrix.one_apply, conjTransposeMap_apply] using this
          have hM_det : IsUnit M.det := by
            have := congrArg Matrix.det hM_unit
            rw [Matrix.det_mul, Matrix.det_one] at this
            exact isUnit_iff_exists_inv.mpr ⟨_, by rw [mul_comm]; exact this⟩
          let g : UnitaryGroup (Fin (e + 1)) σ :=
            ⟨((Matrix.isUnit_iff_isUnit_det M).mpr hM_det).unit, by
              rw [mem_unitaryGroup_iff, IsUnit.unit_spec]; exact hM_unit⟩
          ⟨g, by
            apply Subtype.ext
            change ((g.1 : _root_.Matrix (Fin (e + 1)) (Fin (e + 1)) K) *ᵥ Pi.single 0 1) =
              Pi.single 0 1
            have hgM : (g.1 : _root_.Matrix (Fin (e + 1)) (Fin (e + 1)) K) = M := IsUnit.unit_spec _
            rw [hgM]
            ext i
            refine Fin.cases ?_ (fun i' ↦ ?_) i <;>
              simp [M, liftUnitaryMat, mulVec, dotProduct, Pi.single_apply, Fin.succ_ne_zero]⟩
        left_inv := fun ⟨g, hg⟩ ↦ by
          apply Subtype.ext; apply Subtype.ext; apply Units.ext
          dsimp only
          rw [IsUnit.unit_spec]
          set A : _root_.Matrix (Fin (e + 1)) (Fin (e + 1)) K := g.1.1
          have hcol0 : ∀ i : Fin (e + 1), A i 0 = if i = 0 then 1 else 0 := by
            have hv0 : A *ᵥ Pi.single 0 1 = Pi.single 0 1 := congrArg Subtype.val hg
            intro i; have := congrFun hv0 i
            simpa [mulVec, dotProduct, Pi.single_apply] using this
          have hrow0 : ∀ j : Fin e, A 0 j.succ = 0 := by
            intro j
            have h1 := congrFun (congrFun (mem_unitaryGroup_iff.mp g.2) 0) j.succ
            change (conjTransposeMap σ A * A) 0 j.succ =
              (1 : _root_.Matrix (Fin (e + 1)) (Fin (e + 1)) K) 0 j.succ at h1
            rw [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply] at h1
            have htail : ∑ i : Fin e, conjTransposeMap σ A 0 i.succ * A i.succ j.succ = 0 := by
              refine Finset.sum_eq_zero fun i _ ↦ ?_
              simp [conjTransposeMap_apply, hcol0 i.succ, Fin.succ_ne_zero]
            rw [htail, add_zero] at h1
            simpa [conjTransposeMap_apply, hcol0 0, (Fin.succ_ne_zero j).symm] using h1
          have hsub : (((Matrix.isUnit_iff_isUnit_det (A.submatrix Fin.succ Fin.succ)).mpr
              (by
                have hM_unit : conjTransposeMap σ (A.submatrix Fin.succ Fin.succ) *
                    (A.submatrix Fin.succ Fin.succ) = 1 := by
                  ext i j
                  have h1 := congrFun (congrFun (mem_unitaryGroup_iff.mp g.2) i.succ) j.succ
                  change (conjTransposeMap σ A * A) i.succ j.succ =
                    (1 : _root_.Matrix (Fin (e + 1)) (Fin (e + 1)) K) i.succ j.succ at h1
                  rw [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply] at h1
                  simp only [conjTransposeMap_apply, hrow0 i, map_zero, zero_mul, zero_add,
                    Fin.succ_inj] at h1
                  simpa [Matrix.mul_apply, Matrix.one_apply, conjTransposeMap_apply] using h1
                have := congrArg Matrix.det hM_unit
                rw [Matrix.det_mul, Matrix.det_one] at this
                exact isUnit_iff_exists_inv.mpr ⟨_, by rw [mul_comm]; exact this⟩)).unit :
              _root_.Matrix (Fin e) (Fin e) K) = A.submatrix Fin.succ Fin.succ :=
            IsUnit.unit_spec _
          ext i j
          change liftUnitaryMat _ i j = A i j
          refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
          · simp [liftUnitaryMat, hcol0 0]
          · simp [liftUnitaryMat, hrow0 j']
          · simp [liftUnitaryMat, hcol0 i'.succ, Fin.succ_ne_zero]
          · simp only [liftUnitaryMat, Matrix.of_apply, Fin.cases_succ]
            exact congrFun (congrFun hsub i') j'
        right_inv := fun h ↦ by
          apply Subtype.ext; apply Units.ext
          dsimp only
          rw [IsUnit.unit_spec]
          ext i j
          simp only [Matrix.submatrix_apply]
          rw [IsUnit.unit_spec]
          rfl }
    have hos := MulAction.card_orbit_mul_card_stabilizer_eq_card_group
      (UnitaryGroup (Fin (e + 1)) σ) v₀
    have horb : Nat.card ↥(MulAction.orbit (UnitaryGroup (Fin (e + 1)) σ) v₀) =
        Nat.card UnitVec := by
      rw [horbit]; exact Nat.card_congr (Equiv.Set.univ _)
    have hstab : Nat.card ↥(MulAction.stabilizer (UnitaryGroup (Fin (e + 1)) σ) v₀) =
        Nat.card (UnitaryGroup (Fin e) σ) := Nat.card_congr eStab
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      horb, hstab] at hos
    have hu := (card_hermitianPair_zero_and_one hcard hσ (e + 1)).2
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hu
    rw [← hos, hu]
    split_ifs <;> ring

end UnitaryCardinality

end PaperLib.Matrix
