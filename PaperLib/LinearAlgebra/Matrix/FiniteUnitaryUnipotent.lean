module

public import PaperLib.LinearAlgebra.Matrix.FiniteUnitaryGroup
public import PaperLib.LinearAlgebra.Matrix.UnipotentCount

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Projectivization.Basic

/-!
# Unipotent and Nilpotent Cardinality Bounds in Finite Unitary Groups

This module proves the Cayley-transform bijection between unipotent matrices in the finite
unitary group $\mathrm{U}(e, K, \sigma)$ and nilpotent skew-Hermitian matrices in
$\mathfrak{u}(e, K, \sigma)$ in odd characteristic, and establishes the sharp-order bound
$$(Q - 1)^e \cdot \#\{U \in \mathrm{U}(e, K, \sigma) \mid U - I\text{ nilpotent}\} \le
\#\mathrm{U}(e, K, \sigma)$$
for $|K| = Q^2$ and $\sigma(x) = x^Q$ via isotropic-line induction.

## Main definitions

* `PaperLib.Matrix.unitaryUnipotentEquivNilpotent`: the Cayley-transform bijection between
  unipotent elements of `UnitaryGroup (Fin e) σ` and nilpotent skew-Hermitian matrices.

## Main results

* `PaperLib.Matrix.card_sub_one_pow_mul_natCard_unitary_nilpotent_le`:
  `(Q - 1) ^ e * #{N ∈ u(e, K, σ) | IsNilpotent N} ≤ Nat.card (UnitaryGroup (Fin e) σ)`.
* `PaperLib.Matrix.card_sub_one_pow_mul_natCard_unitary_unipotent_le`:
  `(Q - 1) ^ e * #{U ∈ U(e, K, σ) | IsNilpotent (U - 1)} ≤ Nat.card (UnitaryGroup (Fin e) σ)`.

## References

* D. E. Taylor, *The Geometry of the Classical Groups*, Heldermann Verlag, 1992, Chapter 10.
* R. Steinberg, *Endomorphisms of Linear Algebraic Groups*, Mem. Amer. Math. Soc. 80, 1968.
-/

public section

namespace PaperLib.Matrix

open _root_.Matrix
open scoped LinearAlgebra.Projectivization

section UnitaryNilpotent

variable {K : Type*} [Field K] {Q : ℕ} {σ : K ≃+* K}

private lemma isUnit_two_matrix_K {n : Type*} [Fintype n] [DecidableEq n] (h2 : (2 : K) ≠ 0) :
    IsUnit (2 : _root_.Matrix n n K) := by
  have h2eq : (2 : _root_.Matrix n n K) = (2 : K) • (1 : _root_.Matrix n n K) := by
    rw [two_smul, one_add_one_eq_two]
  rw [Matrix.isUnit_iff_isUnit_det, h2eq, Matrix.det_smul, Matrix.det_one, mul_one]
  exact IsUnit.mk0 _ (pow_ne_zero _ h2)

private lemma cayleyOfUnipotent_eq_of_eq {R : Type*} [Ring R] (h2 : IsUnit (2 : R))
    {u v : R} (h : u = v) (hu : IsNilpotent (u - 1)) :
    cayleyOfUnipotent h2 hu = cayleyOfUnipotent h2 (h ▸ hu) := by
  subst h; rfl

private lemma hermitianPair_symm {n : ℕ} (hσ_invol : Function.Involutive σ) (x y : Fin n → K) :
    hermitianPair σ y x = σ (hermitianPair σ x y) := by
  rw [hermitianPair_eq_sum, hermitianPair_eq_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_mul, hσ_invol, mul_comm]

/-- Cayley-transform bijection between unipotent matrices in `UnitaryGroup (Fin e) σ` and
nilpotent skew-Hermitian matrices `{N | N^\dagger + N = 0 ∧ IsNilpotent N}` when `(2 : K) ≠ 0`. -/
noncomputable def unitaryUnipotentEquivNilpotent (h2 : (2 : K) ≠ 0) (e : ℕ) :
    {U : UnitaryGroup (Fin e) σ // IsNilpotent ((U.1 : _root_.Matrix (Fin e) (Fin e) K) - 1)} ≃
      {N : _root_.Matrix (Fin e) (Fin e) K // conjTransposeMap σ N + N = 0 ∧ IsNilpotent N} where
  toFun := fun ⟨U, hU⟩ ↦
    let h2m := isUnit_two_matrix_K (n := Fin e) h2
    let N := cayleyOfUnipotent h2m hU
    have hskew : conjTransposeMap σ N + N = 0 := by
      have hu := mem_unitaryGroup_iff.mp U.2
      have hU_add : IsUnit ((U.1 : _root_.Matrix (Fin e) (Fin e) K) + 1) :=
        isUnit_add_one_of_isNilpotent_sub_one h2m hU
      have hU_addH : IsUnit (conjTransposeMap σ (U.1 : _root_.Matrix (Fin e) (Fin e) K) + 1) := by
        rw [Matrix.isUnit_iff_isUnit_det] at hU_add ⊢
        have hdet : (conjTransposeMap σ ((U.1 : _root_.Matrix (Fin e) (Fin e) K) + 1)).det =
            σ ((U.1 : _root_.Matrix (Fin e) (Fin e) K) + 1).det := by
          rw [conjTransposeMap_eq_transpose_map]
          change (σ.toRingHom.mapMatrix (((U.1 : _root_.Matrix (Fin e) (Fin e) K) + 1)ᵀ)).det = _
          rw [← RingHom.map_det, Matrix.det_transpose]
          rfl
        rw [conjTransposeMap_add, conjTransposeMap_one] at hdet
        rw [hdet]
        exact hU_add.map σ.toRingHom
      have hmul : (conjTransposeMap σ (U.1 : _root_.Matrix (Fin e) (Fin e) K) + 1) *
          (conjTransposeMap σ N + N) * ((U.1 : _root_.Matrix (Fin e) (Fin e) K) + 1) = 0 := by
        have hN_right : N * ((U.1 : _root_.Matrix (Fin e) (Fin e) K) + 1) =
            (U.1 : _root_.Matrix (Fin e) (Fin e) K) - 1 := cayleyOfUnipotent_mul_add_one h2m hU
        have hNH_left : (conjTransposeMap σ (U.1 : _root_.Matrix (Fin e) (Fin e) K) + 1) *
            conjTransposeMap σ N =
            conjTransposeMap σ (U.1 : _root_.Matrix (Fin e) (Fin e) K) - 1 := by
          have := congrArg (conjTransposeMap σ) hN_right
          simpa [conjTransposeMap_mul, conjTransposeMap_add, conjTransposeMap_sub,
            conjTransposeMap_one] using this
        calc (conjTransposeMap σ (U.1 : _root_.Matrix (Fin e) (Fin e) K) + 1) *
              (conjTransposeMap σ N + N) * ((U.1 : _root_.Matrix (Fin e) (Fin e) K) + 1)
            = ((conjTransposeMap σ (U.1 : _root_.Matrix (Fin e) (Fin e) K) + 1) *
                conjTransposeMap σ N) * ((U.1 : _root_.Matrix (Fin e) (Fin e) K) + 1) +
              (conjTransposeMap σ (U.1 : _root_.Matrix (Fin e) (Fin e) K) + 1) *
                (N * ((U.1 : _root_.Matrix (Fin e) (Fin e) K) + 1)) := by
              simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]; abel
          _ = (conjTransposeMap σ (U.1 : _root_.Matrix (Fin e) (Fin e) K) - 1) *
                ((U.1 : _root_.Matrix (Fin e) (Fin e) K) + 1) +
              (conjTransposeMap σ (U.1 : _root_.Matrix (Fin e) (Fin e) K) + 1) *
                ((U.1 : _root_.Matrix (Fin e) (Fin e) K) - 1) := by
              rw [hNH_left, hN_right]
          _ = 2 • (conjTransposeMap σ (U.1 : _root_.Matrix (Fin e) (Fin e) K) *
                (U.1 : _root_.Matrix (Fin e) (Fin e) K) - 1) := by
              simp only [Matrix.sub_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_sub,
                Matrix.one_mul, Matrix.mul_one, two_smul]
              abel
          _ = 0 := by rw [hu, sub_self, smul_zero]
      have h1 : (conjTransposeMap σ N + N) * ((U.1 : _root_.Matrix (Fin e) (Fin e) K) + 1) = 0 :=
        hU_addH.mul_left_cancel (by
          rw [Matrix.mul_zero]; simpa only [Matrix.mul_assoc] using hmul)
      exact hU_add.mul_right_cancel (by rw [Matrix.zero_mul]; exact h1)
    ⟨N, hskew, isNilpotent_cayleyOfUnipotent h2m hU⟩
  invFun := fun ⟨N, hskew, hN⟩ ↦
    let U := unipotentOfNilpotent hN
    have hU_unitary : conjTransposeMap σ U * U = 1 := by
      have h1sub : IsUnit (1 - N) := isUnit_one_sub_of_isNilpotent hN
      have h1subH : IsUnit (1 - conjTransposeMap σ N) := by
        rw [Matrix.isUnit_iff_isUnit_det] at h1sub ⊢
        have hdet : (conjTransposeMap σ (1 - N)).det = σ (1 - N).det := by
          rw [conjTransposeMap_eq_transpose_map]
          change (σ.toRingHom.mapMatrix (1 - N)ᵀ).det = _
          rw [← RingHom.map_det, Matrix.det_transpose]; rfl
        rw [conjTransposeMap_sub, conjTransposeMap_one] at hdet
        rw [hdet]; exact h1sub.map σ.toRingHom
      have hmul : (1 - conjTransposeMap σ N) * (conjTransposeMap σ U * U - 1) * (1 - N) = 0 := by
        have hU_right : U * (1 - N) = 1 + N := unipotentOfNilpotent_mul_one_sub hN
        have hUH_left : (1 - conjTransposeMap σ N) * conjTransposeMap σ U =
            1 + conjTransposeMap σ N := by
          have := congrArg (conjTransposeMap σ) hU_right
          simpa [conjTransposeMap_mul, conjTransposeMap_add, conjTransposeMap_sub,
            conjTransposeMap_one] using this
        calc (1 - conjTransposeMap σ N) * (conjTransposeMap σ U * U - 1) * (1 - N)
            = ((1 - conjTransposeMap σ N) * conjTransposeMap σ U) * (U * (1 - N)) -
                (1 - conjTransposeMap σ N) * (1 - N) := by
              simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_one]; abel
          _ = (1 + conjTransposeMap σ N) * (1 + N) - (1 - conjTransposeMap σ N) * (1 - N) := by
              rw [hUH_left, hU_right]
          _ = 2 • (conjTransposeMap σ N + N) := by
              simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub,
                Matrix.one_mul, Matrix.mul_one, two_smul]
              abel
          _ = 0 := by rw [hskew, smul_zero]
      have h1 : (conjTransposeMap σ U * U - 1) * (1 - N) = 0 :=
        h1subH.mul_left_cancel (by
          rw [Matrix.mul_zero]; simpa only [Matrix.mul_assoc] using hmul)
      have h2' : conjTransposeMap σ U * U - 1 = 0 :=
        h1sub.mul_right_cancel (by rw [Matrix.zero_mul]; exact h1)
      exact sub_eq_zero.mp h2'
    have hU_det : IsUnit U.det := by
      have := congrArg Matrix.det hU_unitary
      rw [Matrix.det_mul, Matrix.det_one] at this
      exact isUnit_iff_exists_inv.mpr ⟨_, by rw [mul_comm]; exact this⟩
    let gGL : GL (Fin e) K := ((Matrix.isUnit_iff_isUnit_det U).mpr hU_det).unit
    have hgGL : (gGL : _root_.Matrix (Fin e) (Fin e) K) = U := IsUnit.unit_spec _
    ⟨⟨gGL, by rw [mem_unitaryGroup_iff, hgGL]; exact hU_unitary⟩, by
      rw [hgGL]; exact isNilpotent_unipotentOfNilpotent_sub_one hN⟩
  left_inv := fun ⟨U, hU⟩ ↦ by
    apply Subtype.ext; apply Subtype.ext; apply Units.ext
    dsimp only
    rw [IsUnit.unit_spec]
    exact unipotentOfNilpotent_cayleyOfUnipotent (isUnit_two_matrix_K (n := Fin e) h2) hU
  right_inv := fun ⟨N, _, hN⟩ ↦ by
    apply Subtype.ext
    dsimp only
    rw [cayleyOfUnipotent_eq_of_eq _ (IsUnit.unit_spec _)]
    exact cayleyOfUnipotent_unipotentOfNilpotent (isUnit_two_matrix_K (n := Fin e) h2) hN

variable [Fintype K]

private lemma exists_isotropic_vec_ker_of_skewHermitian_nilpotent
    (hcard : Fintype.card K = Q ^ 2) (hσ : ∀ x : K, σ x = x ^ Q) {e : ℕ}
    {N : _root_.Matrix (Fin (e + 2)) (Fin (e + 2)) K}
    (hskew : conjTransposeMap σ N + N = 0) (hN : IsNilpotent N) :
    ∃ v : Fin (e + 2) → K, v ≠ 0 ∧ hermitianPair σ v v = 0 ∧ N *ᵥ v = 0 := by
  classical
  have hQ_gt1 : 1 < Q := by
    have h1 : 1 < Q ^ 2 := hcard ▸ Fintype.one_lt_card
    nlinarith
  have hQ_pos : 0 < Q := by omega
  by_cases h0 : N = 0
  · have hz := (card_hermitianPair_zero_and_one hcard hσ (e + 2)).1
    have hgt1 : 1 < Nat.card {v : Fin (e + 2) → K // hermitianPair σ v v = 0} := by
      rw [hz]
      simp only [Nat.succ_ne_zero, ↓reduceIte, show e + 2 - 1 = e + 1 by omega]
      by_cases he : Even (e + 2)
      · simp only [he, ↓reduceIte]
        have : 1 ≤ Q ^ (2 * (e + 2) - 1) := Nat.one_le_pow _ _ hQ_pos
        have : 1 ≤ (Q - 1) * Q ^ (e + 1) := Nat.mul_pos (by omega) (Nat.pow_pos hQ_pos)
        omega
      · simp only [he, ↓reduceIte]
        have h3 : 2 * (e + 2) - 1 = (e + 1) + (e + 2) := by omega
        rw [h3, pow_add]
        have hq2 : Q ^ 2 ≤ Q ^ (e + 2) := Nat.pow_le_pow_right hQ_pos (by omega)
        have hq_plus : Q + 1 ≤ Q ^ (e + 2) := by nlinarith
        have hqe2 : 2 ≤ Q ^ (e + 1) :=
          le_trans (by omega : 2 ≤ Q) (Nat.le_self_pow (by omega) Q)
        have hstep : (Q - 1) * Q ^ (e + 1) + 2 ≤ Q ^ (e + 1) * Q ^ (e + 2) := by
          have hmul : Q ^ (e + 1) * (Q + 1) ≤ Q ^ (e + 1) * Q ^ (e + 2) :=
            Nat.mul_le_mul_left _ hq_plus
          have hsub : (Q - 1) * Q ^ (e + 1) + 2 * Q ^ (e + 1) = Q ^ (e + 1) * (Q + 1) := by
            zify [hQ_pos]; ring
          omega
        omega
    have hcard_gt : 1 < Fintype.card {v : Fin (e + 2) → K // hermitianPair σ v v = 0} := by
      rwa [← Nat.card_eq_fintype_card]
    obtain ⟨⟨v₁, hv₁⟩, ⟨v₂, hv₂⟩, hne⟩ := Fintype.one_lt_card_iff.mp hcard_gt
    by_cases h1 : v₁ = 0
    · have h2' : v₂ ≠ 0 := fun h ↦ hne (Subtype.ext (h1.trans h.symm))
      exact ⟨v₂, h2', hv₂, by simp [h0]⟩
    · exact ⟨v₁, h1, hv₁, by simp [h0]⟩
  · obtain ⟨k, hk⟩ := hN
    have hk_ex : ∃ m : ℕ, N ^ (m + 1) = 0 := by
      cases k with
      | zero => simp at hk
      | succ m => exact ⟨m, hk⟩
    classical
    set m := Nat.find hk_ex with hm_def
    have hm_zero : N ^ (m + 1) = 0 := Nat.find_spec hk_ex
    have hm_pos : 1 ≤ m := by
      by_contra hlt
      have hm0 : m = 0 := by omega
      rw [hm0, zero_add, pow_one] at hm_zero
      exact h0 hm_zero
    have hm_ne : N ^ m ≠ 0 := by
      obtain ⟨m', hm'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
      have hlt : m' < Nat.find hk_ex := by rw [← hm_def, hm']; exact Nat.lt_succ_self m'
      rw [hm']
      exact Nat.find_min hk_ex hlt
    have hex_u : ∃ u : Fin (e + 2) → K, (N ^ m) *ᵥ u ≠ 0 := by
      by_contra hall; push Not at hall
      apply hm_ne
      ext i j
      have := congrFun (hall (Pi.single j 1)) i
      simpa [mulVec, dotProduct, Pi.single_apply] using this
    obtain ⟨u, hu⟩ := hex_u
    let v := (N ^ m) *ᵥ u
    have hNv : N *ᵥ v = 0 := by
      dsimp only [v]
      rw [mulVec_mulVec, ← pow_succ', hm_zero, zero_mulVec]
    have hskew_pair : ∀ x y : Fin (e + 2) → K,
        hermitianPair σ (N *ᵥ x) y + hermitianPair σ x (N *ᵥ y) = 0 := by
      intro x y
      simp only [hermitianPair_eq_sum]
      have hL : ∑ i, (N *ᵥ x) i * σ (y i) =
          ∑ j, x j * ∑ i, N i j * σ (y i) := by
        simp only [mulVec, dotProduct, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      have hR : ∑ j, x j * σ ((N *ᵥ y) j) =
          ∑ j, x j * ∑ i, conjTransposeMap σ N i j * σ (y i) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        congr 1
        simp only [mulVec, dotProduct, map_sum, map_mul, conjTransposeMap_apply]
      rw [hL, hR, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [← mul_add, ← Finset.sum_add_distrib]
      have hinner : ∑ i, (N i j * σ (y i) + conjTransposeMap σ N i j * σ (y i)) = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [← add_mul, add_comm]
        have := congrFun (congrFun hskew i) j
        simp only [Matrix.add_apply, Matrix.zero_apply] at this
        rw [this, zero_mul]
      rw [hinner, mul_zero]
    have hiso : hermitianPair σ v v = 0 := by
      obtain ⟨m', hm'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
      have hv_eq : v = N *ᵥ ((N ^ m') *ᵥ u) := by
        dsimp only [v]; rw [hm', pow_succ', mulVec_mulVec]
      have h := hskew_pair ((N ^ m') *ᵥ u) v
      rw [← hv_eq, hNv, show hermitianPair σ ((N ^ m') *ᵥ u) 0 = 0 by
        simp [hermitianPair_eq_sum], add_zero] at h
      exact h
    exact ⟨v, hu, hiso, hNv⟩

/-- Existence of a hyperbolic pair `(u, w)` extending any nonzero isotropic vector `u` in
`K^(e+2)`, plus an orthonormal basis of `{u, w}⊥`. -/
private lemma exists_hyperbolic_unitary_basis (hcard : Fintype.card K = Q ^ 2)
    (hσ : ∀ x : K, σ x = x ^ Q) (h2 : (2 : K) ≠ 0) {e : ℕ}
    {u : Fin (e + 2) → K} (hu : u ≠ 0) (hiso : hermitianPair σ u u = 0) :
    ∃ (w : Fin (e + 2) → K) (b : Fin e → Fin (e + 2) → K),
      hermitianPair σ u w = 1 ∧ hermitianPair σ w w = 0 ∧
      (∀ i, hermitianPair σ (b i) u = 0 ∧ hermitianPair σ (b i) w = 0) ∧
      (∀ i j, hermitianPair σ (b i) (b j) = if i = j then 1 else 0) := by
  have hσ_invol : Function.Involutive σ := fun x ↦ by
    rw [hσ, hσ, ← pow_mul, ← sq]
    have h := FiniteField.pow_card x
    rwa [hcard] at h
  have hex_i : ∃ i, u i ≠ 0 := by
    by_contra h; push Not at h; exact hu (funext h)
  obtain ⟨i₀, hi₀⟩ := hex_i
  let w₁ : Fin (e + 2) → K := (σ (u i₀))⁻¹ • Pi.single i₀ 1
  have huw₁ : hermitianPair σ u w₁ = 1 := by
    rw [hermitianPair_eq_sum, Finset.sum_eq_single i₀]
    · simp only [w₁, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one, map_inv₀]
      rw [hσ_invol (u i₀)]
      exact mul_inv_cancel₀ hi₀
    · intro j _ hji; simp [w₁, hji]
    · intro h; exact absurd (Finset.mem_univ i₀) h
  have hw₁_fix : σ (hermitianPair σ w₁ w₁) = hermitianPair σ w₁ w₁ :=
    (hermitianPair_symm hσ_invol w₁ w₁).symm
  let a : K := -(2 : K)⁻¹ * hermitianPair σ w₁ w₁
  have ha_fix : σ a = a := by
    dsimp only [a]
    rw [map_mul, map_neg, map_inv₀, map_ofNat, hw₁_fix]
  let w : Fin (e + 2) → K := w₁ + a • u
  have huw : hermitianPair σ u w = 1 := by
    simp only [hermitianPair_eq_sum, w, Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_mul,
      mul_add, Finset.sum_add_distrib]
    have h2' : ∑ i, u i * (σ a * σ (u i)) = σ a * hermitianPair σ u u := by
      rw [hermitianPair_eq_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [h2', hiso, mul_zero, add_zero, ← hermitianPair_eq_sum]
    exact huw₁
  have hwu : hermitianPair σ w u = 1 := by
    rw [hermitianPair_symm hσ_invol u w, huw, map_one]
  have hww : hermitianPair σ w w = 0 := by
    rw [hermitianPair_eq_sum]
    have hexp : ∀ i, w i * σ (w i) =
        w₁ i * σ (w₁ i) + a * (u i * σ (w₁ i)) + σ a * (w₁ i * σ (u i)) +
          (a * σ a) * (u i * σ (u i)) := fun i ↦ by
      simp only [w, Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_mul]; ring
    rw [Finset.sum_congr rfl fun i _ ↦ hexp i]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    have hw₁u : hermitianPair σ w₁ u = 1 := by
      rw [hermitianPair_symm hσ_invol u w₁, huw₁, map_one]
    change hermitianPair σ w₁ w₁ + a * hermitianPair σ u w₁ + σ a * hermitianPair σ w₁ u +
      a * σ a * hermitianPair σ u u = 0
    rw [huw₁, hw₁u, hiso, ha_fix, mul_one, mul_zero, add_zero]
    dsimp only [a]
    have : (2 : K) * (2 : K)⁻¹ = 1 := mul_inv_cancel₀ h2
    linear_combination -hermitianPair σ w₁ w₁ * this
  let φ : (Fin (e + 2) → K) →ₗ[K] K × K :=
    { toFun := fun x ↦ (hermitianPair σ x u, hermitianPair σ x w)
      map_add' := fun x y ↦ Prod.ext
        (by simp [hermitianPair_eq_sum, add_mul, Finset.sum_add_distrib])
        (by simp [hermitianPair_eq_sum, add_mul, Finset.sum_add_distrib])
      map_smul' := fun c x ↦ Prod.ext
        (by simp [hermitianPair_eq_sum, mul_assoc, Finset.mul_sum])
        (by simp [hermitianPair_eq_sum, mul_assoc, Finset.mul_sum]) }
  have hφ_surj : Function.Surjective φ := fun ⟨c₁, c₂⟩ ↦
    ⟨c₁ • w + c₂ • u, Prod.ext
      (by
        dsimp only [φ, LinearMap.coe_mk, AddHom.coe_mk]
        simp only [hermitianPair_eq_sum, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
          Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
        rw [← hermitianPair_eq_sum, ← hermitianPair_eq_sum, hwu, hiso, mul_one, mul_zero,
          add_zero])
      (by
        dsimp only [φ, LinearMap.coe_mk, AddHom.coe_mk]
        simp only [hermitianPair_eq_sum, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
          Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
        rw [← hermitianPair_eq_sum, ← hermitianPair_eq_sum, hww, huw, mul_zero, mul_one,
          zero_add])⟩
  let W := LinearMap.ker φ
  have hdimW : Module.finrank K W = e := by
    have hrn := LinearMap.finrank_range_add_finrank_ker φ
    rw [LinearMap.range_eq_top.mpr hφ_surj, finrank_top, Module.finrank_prod,
      Module.finrank_self, Module.finrank_fin_fun] at hrn
    change 1 + 1 + Module.finrank K W = e + 2 at hrn
    omega
  have hW_nondeg : ∀ x : W, (∀ y : W, hermitianPair σ x.1 y.1 = 0) → x = 0 := by
    intro x hx
    apply Subtype.ext; ext i
    let z : Fin (e + 2) → K := Pi.single i 1
    let y : Fin (e + 2) → K := z - hermitianPair σ z u • w - hermitianPair σ z w • u
    have hyW : y ∈ W := by
      rw [LinearMap.mem_ker]
      apply Prod.ext
      · change hermitianPair σ y u = 0
        rw [hermitianPair_eq_sum]
        simp only [y, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mul,
          Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
        change hermitianPair σ z u - hermitianPair σ z u * hermitianPair σ w u -
          hermitianPair σ z w * hermitianPair σ u u = 0
        rw [hwu, hiso, mul_one, mul_zero, sub_self, sub_zero]
      · change hermitianPair σ y w = 0
        rw [hermitianPair_eq_sum]
        simp only [y, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mul,
          Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
        change hermitianPair σ z w - hermitianPair σ z u * hermitianPair σ w w -
          hermitianPair σ z w * hermitianPair σ u w = 0
        rw [hww, huw, mul_zero, mul_one, sub_zero, sub_self]
    have hxy := hx ⟨y, hyW⟩
    have hx_ker := Prod.ext_iff.mp (LinearMap.mem_ker.mp x.2)
    have hxu : hermitianPair σ x.1 u = 0 := hx_ker.1
    have hxw : hermitianPair σ x.1 w = 0 := hx_ker.2
    have hdecomp : z = y + hermitianPair σ z u • w + hermitianPair σ z w • u := by
      dsimp only [y]; abel
    have hxz : hermitianPair σ x.1 z = 0 := by
      rw [hdecomp, hermitianPair_eq_sum]
      have hterm : ∀ j, x.1 j * σ ((y + hermitianPair σ z u • w + hermitianPair σ z w • u) j) =
          x.1 j * σ (y j) + σ (hermitianPair σ z u) * (x.1 j * σ (w j)) +
            σ (hermitianPair σ z w) * (x.1 j * σ (u j)) := fun j ↦ by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_mul]; ring
      rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum]
      change hermitianPair σ x.1 y + σ (hermitianPair σ z u) * hermitianPair σ x.1 w +
        σ (hermitianPair σ z w) * hermitianPair σ x.1 u = 0
      rw [hxy, hxw, hxu, mul_zero, mul_zero, add_zero, add_zero]
    have hxz' : hermitianPair σ x.1 z = x.1 i := by
      rw [hermitianPair_eq_sum, Finset.sum_eq_single i]
      · simp [z]
      · intro j _ hji; simp [z, hji]
      · intro h; exact absurd (Finset.mem_univ i) h
    exact hxz'.symm.trans hxz
  obtain ⟨b, hb⟩ := exists_orthonormal_basis_hermitian hcard hσ h2
    (fun (x y : W) ↦ hermitianPair σ x.1 y.1)
    (fun x₁ x₂ y ↦ by simp [hermitianPair_eq_sum, add_mul, Finset.sum_add_distrib])
    (fun c x y ↦ by simp [hermitianPair_eq_sum, mul_assoc, Finset.mul_sum])
    (fun x y ↦ hermitianPair_symm hσ_invol x.1 y.1)
    hW_nondeg
  refine ⟨w, fun j ↦ (b (j.cast hdimW.symm)).1, huw, hww, fun j ↦ ?_, fun i j ↦ ?_⟩
  · exact Prod.ext_iff.mp (LinearMap.mem_ker.mp (b (j.cast hdimW.symm)).2)
  · simpa using hb (i.cast hdimW.symm) (j.cast hdimW.symm)

/-- **Nilpotent skew-Hermitian upper bound**: for $|K| = Q^2$, $\sigma(x) = x^Q$, and
$(2 : K) \ne 0$,
$$(Q - 1)^e \cdot \#\{N \in \mathfrak{u}(e, K, \sigma) \mid N\text{ nilpotent}\} \le
\#\mathrm{U}(e, K, \sigma).$$ -/
theorem card_sub_one_pow_mul_natCard_unitary_nilpotent_le (hcard : Fintype.card K = Q ^ 2)
    (hσ : ∀ x : K, σ x = x ^ Q) (h2 : (2 : K) ≠ 0) (e : ℕ) :
    (Q - 1) ^ e *
        Nat.card {N : _root_.Matrix (Fin e) (Fin e) K //
          conjTransposeMap σ N + N = 0 ∧ IsNilpotent N} ≤
      Nat.card (UnitaryGroup (Fin e) σ) := by
  classical
  have hQ_gt1 : 1 < Q := by
    have h1 : 1 < Q ^ 2 := hcard ▸ Fintype.one_lt_card
    nlinarith
  have hQ_pos : 0 < Q := by omega
  have hσ_invol : Function.Involutive σ := fun x ↦ by
    rw [hσ, hσ, ← pow_mul, ← sq]
    have h := FiniteField.pow_card x
    rwa [hcard] at h
  rw [natCard_unitaryGroup hcard hσ h2 e]
  induction e using Nat.strongRecOn with
  | ind e ih =>
    match e with
    | 0 =>
      simp only [pow_zero, one_mul, unitaryGroupOrder_zero]
      have : Unique {N : _root_.Matrix (Fin 0) (Fin 0) K //
          conjTransposeMap σ N + N = 0 ∧ IsNilpotent N} :=
        { default := ⟨0, by simp [conjTransposeMap_eq_transpose_map], IsNilpotent.zero⟩
          uniq := fun ⟨N, _⟩ ↦ Subtype.ext (Matrix.ext fun i ↦ Fin.elim0 i) }
      rw [Nat.card_unique]
    | 1 =>
      rw [pow_one, unitaryGroupOrder_succ, unitaryGroupOrder_zero]
      simp only [pow_zero, one_mul, mul_one, show ¬Even 1 by decide, ↓reduceIte,
        show (0 + 1) = 1 by rfl, pow_one]
      have : Unique {N : _root_.Matrix (Fin 1) (Fin 1) K //
          conjTransposeMap σ N + N = 0 ∧ IsNilpotent N} :=
        { default := ⟨0, by simp [conjTransposeMap_eq_transpose_map], IsNilpotent.zero⟩
          uniq := fun ⟨N, _, hN⟩ ↦ by
            apply Subtype.ext; ext i j
            rw [Fin.eq_zero i, Fin.eq_zero j]
            obtain ⟨k, hk⟩ := hN
            have hpow : ∀ l : ℕ, (N ^ l) 0 0 = (N 0 0) ^ l := by
              intro l
              induction l with
              | zero => simp
              | succ l ihl => rw [pow_succ, pow_succ, Matrix.mul_apply, Fin.sum_univ_one, ihl]
            have h0 : (N 0 0) ^ k = 0 := by
              rw [← hpow k, hk]; rfl
            exact eq_zero_of_pow_eq_zero h0 }
      rw [Nat.card_unique, mul_one]
      omega
    | e + 2 =>
      let UNilp := {N : _root_.Matrix (Fin (e + 2)) (Fin (e + 2)) K //
        conjTransposeMap σ N + N = 0 ∧ IsNilpotent N}
      let UNilp0 := {N : _root_.Matrix (Fin e) (Fin e) K //
        conjTransposeMap σ N + N = 0 ∧ IsNilpotent N}
      let IsoLine := {p : ℙ K (Fin (e + 2) → K) // hermitianPair σ p.rep p.rep = 0}
      have : Finite (ℙ K (Fin (e + 2) → K)) := finite_projectivization
      have : Fintype IsoLine := Fintype.ofFinite _
      have hiso_card : (Q ^ 2 - 1) * Nat.card IsoLine =
          Nat.card {v : Fin (e + 2) → K // hermitianPair σ v v = 0} - 1 := by
        let eIso : Kˣ × IsoLine ≃ {v : Fin (e + 2) → K // v ≠ 0 ∧ hermitianPair σ v v = 0} :=
          { toFun := fun ⟨c, ⟨p, hp⟩⟩ ↦ ⟨(c : K) • p.rep, smul_ne_zero c.ne_zero p.rep_ne_zero, by
              simp only [hermitianPair_eq_sum] at hp ⊢
              have : ∑ i, ((c : K) * p.rep i) * σ ((c : K) * p.rep i) =
                  ((c : K) * σ c) * ∑ i, p.rep i * σ (p.rep i) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun i _ ↦ by rw [map_mul]; ring
              simpa [Pi.smul_apply, smul_eq_mul, this, hp]⟩
            invFun := fun ⟨v, hv0, hviso⟩ ↦
              let p := Projectivization.mk K v hv0
              let h := (Projectivization.mk_eq_mk_iff K v p.rep hv0 p.rep_ne_zero).mp
                (Projectivization.mk_rep p).symm
              (h.choose, ⟨p, by
                have hspec : (h.choose : K) • p.rep = v := h.choose_spec
                have hrep : p.rep = ((h.choose⁻¹ : Kˣ) : K) • v := by
                  have hmul := congrArg (fun x ↦ h.choose⁻¹ • x) hspec
                  rw [← Units.smul_def, inv_smul_smul] at hmul
                  exact hmul.trans (Units.smul_def _ _)
                rw [hrep]
                simp only [hermitianPair_eq_sum] at hviso ⊢
                have : ∑ i, (((h.choose⁻¹ : Kˣ) : K) * v i) *
                    σ (((h.choose⁻¹ : Kˣ) : K) * v i) =
                    (((h.choose⁻¹ : Kˣ) : K) * σ ((h.choose⁻¹ : Kˣ) : K)) *
                      ∑ i, v i * σ (v i) := by
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun i _ ↦ by rw [map_mul]; ring
                simpa [Pi.smul_apply, smul_eq_mul, this, hviso]⟩)
            left_inv := fun ⟨c, ⟨p, hp⟩⟩ ↦ by
              have hpeq : Projectivization.mk K ((c : K) • p.rep)
                  (smul_ne_zero c.ne_zero p.rep_ne_zero) = p := by
                conv_rhs => rw [← Projectivization.mk_rep p]
                rw [Projectivization.mk_eq_mk_iff]
                exact ⟨c, rfl⟩
              refine Prod.ext ?_ (Subtype.ext hpeq)
              dsimp only
              set c' : Kˣ := ((Projectivization.mk_eq_mk_iff K _ _ _ _).mp
                (Projectivization.mk_rep (Projectivization.mk K ((c : K) • p.rep)
                  (smul_ne_zero c.ne_zero p.rep_ne_zero))).symm).choose
              have hspec : c' • (Projectivization.mk K ((c : K) • p.rep)
                  (smul_ne_zero c.ne_zero p.rep_ne_zero)).rep = (c : K) • p.rep :=
                ((Projectivization.mk_eq_mk_iff K _ _ _ _).mp
                  (Projectivization.mk_rep (Projectivization.mk K ((c : K) • p.rep)
                    (smul_ne_zero c.ne_zero p.rep_ne_zero))).symm).choose_spec
              have hrep_eq : (Projectivization.mk K ((c : K) • p.rep)
                  (smul_ne_zero c.ne_zero p.rep_ne_zero)).rep = p.rep :=
                congrArg Projectivization.rep hpeq
              have hspec' : (c' : K) • p.rep = (c : K) • p.rep := by
                conv_lhs => rw [← hrep_eq, ← Units.smul_def]
                exact hspec
              apply Units.ext
              have hsub : ((c' : K) - (c : K)) • p.rep = 0 := by
                rw [sub_smul, hspec', sub_self]
              exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right p.rep_ne_zero)
            right_inv := fun ⟨v, hv0, _⟩ ↦ by
              apply Subtype.ext
              exact ((Projectivization.mk_eq_mk_iff K v _ hv0 _).mp
                (Projectivization.mk_rep (Projectivization.mk K v hv0)).symm).choose_spec }
        have h1 := Nat.card_congr eIso
        rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Kˣ), Fintype.card_units, hcard] at h1
        let eOpt : {v : Fin (e + 2) → K // hermitianPair σ v v = 0} ≃
            Option {v : Fin (e + 2) → K // v ≠ 0 ∧ hermitianPair σ v v = 0} :=
          { toFun := fun ⟨v, hv⟩ ↦ if h0 : v = 0 then none else some ⟨v, h0, hv⟩
            invFun := fun
              | none => ⟨0, by simp [hermitianPair_eq_sum]⟩
              | some ⟨v, _, hv⟩ => ⟨v, hv⟩
            left_inv := fun ⟨v, _⟩ ↦ by by_cases h0 : v = 0 <;> simp [h0]
            right_inv := fun
              | none => by simp
              | some ⟨v, hv0, _⟩ => by simp [hv0] }
        have h2' := Nat.card_congr eOpt
        rw [Nat.card_eq_fintype_card (α := Option _), Fintype.card_option,
          ← Nat.card_eq_fintype_card] at h2'
        omega
      have hfib : ∀ p : IsoLine,
          (Finset.univ.filter fun N : UNilp ↦ N.1 *ᵥ p.1.rep = 0).card ≤
            Q ^ (2 * e + 1) * Nat.card UNilp0 := by
        intro p
        obtain ⟨w, b, huw, hww, hb_perp, hb_ortho⟩ :=
          exists_hyperbolic_unitary_basis hcard hσ h2 p.1.rep_ne_zero p.2
        let u := p.1.rep
        have hwu : hermitianPair σ w u = 1 := by
          rw [hermitianPair_symm hσ_invol, huw, map_one]
        let cols : Bool ⊕ Fin e → Fin (e + 2) → K := fun
          | Sum.inl false => u
          | Sum.inl true => w
          | Sum.inr i => b i
        let P : _root_.Matrix (Fin (e + 2)) (Bool ⊕ Fin e) K := Matrix.of fun i j ↦ cols j i
        let G : _root_.Matrix (Bool ⊕ Fin e) (Bool ⊕ Fin e) K :=
          Matrix.fromBlocks (Matrix.of fun b₁ b₂ : Bool ↦ if b₁ = b₂ then 0 else 1) 0 0 1
        have hPG : conjTransposeMap σ P * P = G := by
          ext (b₁ | i₁) (b₂ | i₂)
          · rw [Matrix.mul_apply]
            have hsum : ∑ k : Fin (e + 2), conjTransposeMap σ P (Sum.inl b₁) k *
                P k (Sum.inl b₂) = hermitianPair σ (cols (Sum.inl b₂)) (cols (Sum.inl b₁)) := by
              rw [hermitianPair_eq_sum]
              refine Finset.sum_congr rfl fun k _ ↦ by
                simp only [conjTransposeMap_apply, Matrix.of_apply, P]
                exact mul_comm _ _
            rw [hsum]
            cases b₁ <;> cases b₂ <;> simp [cols, u, G, p.2, huw, hwu, hww]
          · rw [Matrix.mul_apply]
            have hsum : ∑ k : Fin (e + 2), conjTransposeMap σ P (Sum.inl b₁) k *
                P k (Sum.inr i₂) = hermitianPair σ (b i₂) (cols (Sum.inl b₁)) := by
              rw [hermitianPair_eq_sum]
              refine Finset.sum_congr rfl fun k _ ↦ by
                simp only [conjTransposeMap_apply, Matrix.of_apply, P, cols]
                exact mul_comm _ _
            rw [hsum]
            cases b₁ <;> simp [cols, u, G, (hb_perp i₂).1, (hb_perp i₂).2]
          · rw [Matrix.mul_apply]
            have hsum : ∑ k : Fin (e + 2), conjTransposeMap σ P (Sum.inr i₁) k *
                P k (Sum.inl b₂) = hermitianPair σ (cols (Sum.inl b₂)) (b i₁) := by
              rw [hermitianPair_eq_sum]
              refine Finset.sum_congr rfl fun k _ ↦ by
                simp only [conjTransposeMap_apply, Matrix.of_apply, P, cols]
                exact mul_comm _ _
            rw [hsum]
            have hsym_b : ∀ x, hermitianPair σ x (b i₁) = σ (hermitianPair σ (b i₁) x) :=
              fun x ↦ hermitianPair_symm hσ_invol (b i₁) x
            cases b₂ <;> simp [cols, u, G, hsym_b, (hb_perp i₁).1, (hb_perp i₁).2]
          · rw [Matrix.mul_apply]
            have hsum : ∑ k : Fin (e + 2), conjTransposeMap σ P (Sum.inr i₁) k *
                P k (Sum.inr i₂) = hermitianPair σ (b i₂) (b i₁) := by
              rw [hermitianPair_eq_sum]
              refine Finset.sum_congr rfl fun k _ ↦ by
                simp only [conjTransposeMap_apply, Matrix.of_apply, P, cols]
                exact mul_comm _ _
            rw [hsum]
            simpa [G, Matrix.one_apply, eq_comm] using hb_ortho i₂ i₁
        have hG_sq : G * G = 1 := by
          dsimp only [G]
          rw [Matrix.fromBlocks_multiply]
          simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_one]
          rw [← Matrix.fromBlocks_one]
          congr 1
          ext b₁ b₂
          cases b₁ <;> cases b₂ <;> simp [Matrix.mul_apply]
        have hPG_inv : (G * conjTransposeMap σ P) * P = 1 := by
          rw [Matrix.mul_assoc, hPG, hG_sq]
        let Pinv : _root_.Matrix (Bool ⊕ Fin e) (Fin (e + 2)) K := G * conjTransposeMap σ P
        have hP_Pinv : P * Pinv = 1 := by
          let eBool : Bool ≃ Fin 2 :=
            ⟨fun b ↦ if b then 1 else 0, fun i ↦ i = 1,
              fun b ↦ by cases b <;> decide,
              fun i ↦ by fin_cases i <;> decide⟩
          let eIdx : Bool ⊕ Fin e ≃ Fin (e + 2) :=
            (eBool.sumCongr (Equiv.refl (Fin e))).trans
              (finSumFinEquiv.trans (finCongr (by omega)))
          have h1 : (P.submatrix id eIdx.symm) * (Pinv.submatrix eIdx.symm id) = 1 := by
            have h2' : (Pinv.submatrix eIdx.symm id) * (P.submatrix id eIdx.symm) = 1 := by
              ext i j
              have := congrFun (congrFun hPG_inv (eIdx.symm i)) (eIdx.symm j)
              simpa [Matrix.mul_apply, Matrix.one_apply, Pinv] using this
            have hdet : (Pinv.submatrix eIdx.symm id).det *
                (P.submatrix id eIdx.symm).det = 1 := by
              rw [← Matrix.det_mul, h2', Matrix.det_one]
            have hunit : IsUnit (P.submatrix id eIdx.symm) :=
              (Matrix.isUnit_iff_isUnit_det _).mpr
                (isUnit_iff_exists_inv.mpr ⟨_, by rw [mul_comm]; exact hdet⟩)
            obtain ⟨uP, huP⟩ := hunit
            have hinv_eq : Pinv.submatrix eIdx.symm id = (uP⁻¹ : _root_.Matrix _ _ K) := by
              calc Pinv.submatrix eIdx.symm id
                  = (Pinv.submatrix eIdx.symm id) * ((uP : _root_.Matrix _ _ K) *
                      (uP⁻¹ : _root_.Matrix _ _ K)) := by simp
                _ = ((Pinv.submatrix eIdx.symm id) * (P.submatrix id eIdx.symm)) *
                      (uP⁻¹ : _root_.Matrix _ _ K) := by rw [huP, Matrix.mul_assoc]
                _ = (uP⁻¹ : _root_.Matrix _ _ K) := by rw [h2', Matrix.one_mul]
            rw [hinv_eq, ← huP]; simp
          ext i j
          have := congrFun (congrFun h1 i) j
          rw [Matrix.mul_apply, ← Equiv.sum_comp eIdx.symm]
          simpa [Matrix.mul_apply, Matrix.one_apply] using this
        let toB : UNilp → _root_.Matrix (Bool ⊕ Fin e) (Bool ⊕ Fin e) K :=
          fun N ↦ Pinv * N.1 * P
        have hB_spec : ∀ (N : UNilp), N.1 *ᵥ u = 0 →
            let B := toB N
            (∀ x, B x (Sum.inl false) = 0) ∧
            (∀ y, B (Sum.inl true) y = 0) ∧
            (B (Sum.inl false) (Sum.inl true) + σ (B (Sum.inl false) (Sum.inl true)) = 0) ∧
            (∀ i : Fin e, B (Sum.inr i) (Sum.inl true) = -σ (B (Sum.inl false) (Sum.inr i))) ∧
            (conjTransposeMap σ B.toBlocks₂₂ + B.toBlocks₂₂ = 0) ∧
            IsNilpotent B.toBlocks₂₂ := by
          intro N hNu B
          have hB_skew : conjTransposeMap σ B * G + G * B = 0 := by
            have hG_herm : conjTransposeMap σ G = G := by
              ext (b₁ | i₁) (b₂ | i₂)
              · cases b₁ <;> cases b₂ <;> simp [G, conjTransposeMap_apply]
              · simp [G, conjTransposeMap_apply]
              · simp [G, conjTransposeMap_apply]
              · by_cases h : i₁ = i₂ <;> simp [G, conjTransposeMap_apply, h, eq_comm]
            have hPinvH : conjTransposeMap σ Pinv = P * G := by
              dsimp only [Pinv]
              rw [conjTransposeMap_mul, conjTransposeMap_involutive σ hσ_invol, hG_herm]
            calc conjTransposeMap σ B * G + G * B
                = conjTransposeMap σ P * conjTransposeMap σ N.1 * (P * G) * G +
                    G * (G * conjTransposeMap σ P * N.1 * P) := by
                  dsimp only [B, toB]
                  rw [conjTransposeMap_mul, conjTransposeMap_mul, hPinvH]
                  dsimp only [Pinv]
                  simp only [Matrix.mul_assoc]
              _ = conjTransposeMap σ P * (conjTransposeMap σ N.1 + N.1) * P := by
                  simp only [Matrix.mul_assoc, hG_sq, Matrix.mul_one, ← Matrix.mul_assoc G G,
                    Matrix.one_mul, Matrix.mul_add, Matrix.add_mul]
              _ = 0 := by rw [N.2.1, Matrix.mul_zero, Matrix.zero_mul]
          have hcol : ∀ x, B x (Sum.inl false) = 0 := by
            have hBu : B *ᵥ Pi.single (Sum.inl false) 1 = 0 := by
              dsimp only [B, toB]
              rw [← mulVec_mulVec, ← mulVec_mulVec]
              have hPu : P *ᵥ Pi.single (Sum.inl false) 1 = u := by
                ext i; simp [P, cols, mulVec, dotProduct, Pi.single_apply]
              rw [hPu, hNu, mulVec_zero]
            intro x
            have := congrFun hBu x
            simpa [mulVec, dotProduct, Pi.single_apply] using this
          have hrow : ∀ y, B (Sum.inl true) y = 0 := by
            intro y
            have he := congrFun (congrFun hB_skew (Sum.inl false)) y
            simp only [Matrix.add_apply, Matrix.mul_apply, conjTransposeMap_apply,
              Fintype.sum_sum_type, Matrix.zero_apply] at he
            have h1 : (∑ b : Bool, σ (B (Sum.inl b) (Sum.inl false)) *
                G (Sum.inl b) y) = 0 :=
              Finset.sum_eq_zero fun b _ ↦ by rw [hcol, map_zero, zero_mul]
            have h2' : (∑ i : Fin e, σ (B (Sum.inr i) (Sum.inl false)) *
                G (Sum.inr i) y) = 0 :=
              Finset.sum_eq_zero fun i _ ↦ by rw [hcol, map_zero, zero_mul]
            have h3 : (∑ i : Fin e, G (Sum.inl false) (Sum.inr i) * B (Sum.inr i) y) = 0 := by
              simp [G]
            have h4 : (∑ b : Bool, G (Sum.inl false) (Sum.inl b) * B (Sum.inl b) y) =
                B (Sum.inl true) y := by simp [G]
            rw [h1, h2', h3, h4] at he
            simpa using he
          have hft :
              B (Sum.inl false) (Sum.inl true) + σ (B (Sum.inl false) (Sum.inl true)) = 0 := by
            have he := congrFun (congrFun hB_skew (Sum.inl true)) (Sum.inl true)
            simp only [Matrix.add_apply, Matrix.mul_apply, conjTransposeMap_apply,
              Fintype.sum_sum_type, Matrix.zero_apply, G, Matrix.fromBlocks_apply₁₁,
              Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
              Matrix.of_apply, mul_zero, zero_mul, Finset.sum_const_zero, add_zero] at he
            simpa [add_comm] using he
          have hrel : ∀ i : Fin e,
              B (Sum.inr i) (Sum.inl true) = -σ (B (Sum.inl false) (Sum.inr i)) := by
            intro i
            have he := congrFun (congrFun hB_skew (Sum.inr i)) (Sum.inl true)
            simp only [Matrix.add_apply, Matrix.mul_apply, conjTransposeMap_apply,
              Fintype.sum_sum_type, Matrix.zero_apply, G, Matrix.fromBlocks_apply₁₁,
              Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
              Matrix.of_apply, Matrix.one_apply, mul_zero, zero_mul,
              Finset.sum_const_zero, add_zero, zero_add] at he
            simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
              ↓reduceIte, Fintype.sum_bool, Bool.false_eq_true, mul_one, mul_zero, zero_add] at he
            exact eq_neg_of_add_eq_zero_right he
          have h22_skew : conjTransposeMap σ B.toBlocks₂₂ + B.toBlocks₂₂ = 0 := by
            ext i j
            have he := congrFun (congrFun hB_skew (Sum.inr i)) (Sum.inr j)
            simp only [Matrix.add_apply, Matrix.mul_apply, conjTransposeMap_apply,
              Fintype.sum_sum_type, Matrix.zero_apply, G, Matrix.fromBlocks_apply₁₂,
              Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
              Matrix.one_apply, mul_zero, zero_mul, Finset.sum_const_zero, zero_add,
              ite_mul, one_mul, mul_ite, mul_one, Finset.sum_ite_eq,
              Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at he
            exact he
          have h22_nilp : IsNilpotent B.toBlocks₂₂ := by
            have hB_nilp : IsNilpotent B := by
              obtain ⟨k, hk⟩ := N.2.2
              have hpow : ∀ l : ℕ, B ^ l = Pinv * N.1 ^ l * P := by
                intro l
                induction l with
                | zero => simp [pow_zero, Pinv, hPG_inv]
                | succ l ihl =>
                  rw [pow_succ, pow_succ, ihl]
                  dsimp only [B, toB]
                  calc (Pinv * N.1 ^ l * P) * (Pinv * N.1 * P)
                      = Pinv * N.1 ^ l * (P * Pinv) * N.1 * P := by simp only [Matrix.mul_assoc]
                    _ = Pinv * (N.1 ^ l * N.1) * P := by
                        rw [hP_Pinv, Matrix.mul_one]; simp only [Matrix.mul_assoc]
              refine ⟨k, ?_⟩
              rw [hpow k, hk, Matrix.mul_zero, Matrix.zero_mul]
            have hpow22 : ∀ l : ℕ, (B ^ l).toBlocks₂₂ = B.toBlocks₂₂ ^ l := by
              intro l
              induction l with
              | zero => ext i j; simp [Matrix.toBlocks₂₂, Matrix.one_apply]
              | succ l ihl =>
                ext i j
                rw [pow_succ, pow_succ, ← ihl]
                simp only [Matrix.toBlocks₂₂, Matrix.of_apply, Matrix.mul_apply,
                  Fintype.sum_sum_type]
                have hzero : (∑ b : Bool, (B ^ l) (Sum.inr i) (Sum.inl b) *
                    B (Sum.inl b) (Sum.inr j)) = 0 := by
                  have hpow_col : ∀ t : ℕ, ∀ x, (B ^ (t + 1)) x (Sum.inl false) = 0 := by
                    intro t x
                    rw [pow_succ, Matrix.mul_apply]
                    exact Finset.sum_eq_zero fun y _ ↦ by rw [hcol y, mul_zero]
                  cases l with
                  | zero => simp
                  | succ l' => simp [hpow_col l', hrow]
                rw [hzero, zero_add]
            obtain ⟨k, hk⟩ := hB_nilp
            refine ⟨k, ?_⟩
            rw [← hpow22 k, hk]; ext i j; simp [Matrix.toBlocks₂₂]
          exact ⟨hcol, hrow, hft, hrel, h22_skew, h22_nilp⟩
        let φ : {N : UNilp // N.1 *ᵥ u = 0} →
            ({a : K // a + σ a = 0} × (Fin e → K)) × UNilp0 := fun ⟨N, hNu⟩ ↦
          let B := toB N
          have hs := hB_spec N hNu
          ((⟨B (Sum.inl false) (Sum.inl true), hs.2.2.1⟩, fun j ↦ B (Sum.inl false) (Sum.inr j)),
            ⟨B.toBlocks₂₂, hs.2.2.2.2.1, hs.2.2.2.2.2⟩)
        have hφ_inj : Function.Injective φ := by
          rintro ⟨N₁, hN₁⟩ ⟨N₂, hN₂⟩ hEq
          have hs₁ := hB_spec N₁ hN₁
          have hs₂ := hB_spec N₂ hN₂
          have hft : toB N₁ (Sum.inl false) (Sum.inl true) =
              toB N₂ (Sum.inl false) (Sum.inl true) :=
            congrArg (Subtype.val ∘ Prod.fst ∘ Prod.fst) hEq
          have hvec : (fun j ↦ toB N₁ (Sum.inl false) (Sum.inr j)) =
              (fun j ↦ toB N₂ (Sum.inl false) (Sum.inr j)) :=
            congrArg (Prod.snd ∘ Prod.fst) hEq
          have h22 : (toB N₁).toBlocks₂₂ = (toB N₂).toBlocks₂₂ :=
            congrArg (Subtype.val ∘ Prod.snd) hEq
          have hBeq : toB N₁ = toB N₂ := by
            ext (b₁ | i₁) (b₂ | i₂)
            · cases b₁ <;> cases b₂
              · rw [hs₁.1, hs₂.1]
              · exact hft
              · rw [hs₁.2.1, hs₂.2.1]
              · rw [hs₁.2.1, hs₂.2.1]
            · cases b₁
              · exact congrFun hvec i₂
              · rw [hs₁.2.1, hs₂.2.1]
            · cases b₂
              · rw [hs₁.1, hs₂.1]
              · rw [hs₁.2.2.2.1 i₁, hs₂.2.2.2.1 i₁, congrFun hvec i₁]
            · exact congrFun (congrFun h22 i₁) i₂
          have hNeq : N₁.1 = N₂.1 := by
            have h1 := congrArg (fun X ↦ P * X * Pinv) hBeq
            dsimp only [toB] at h1
            simp only [Matrix.mul_assoc, ← Matrix.mul_assoc P Pinv, hP_Pinv, Matrix.one_mul] at h1
            simpa only [Matrix.mul_assoc, hP_Pinv, Matrix.mul_one] using h1
          exact Subtype.ext (Subtype.ext hNeq)
        have hle := Fintype.card_le_of_injective φ hφ_inj
        rw [Fintype.card_subtype, Fintype.card_prod, Fintype.card_prod, Fintype.card_fun,
          Fintype.card_fin, hcard, ← pow_mul, ← Nat.card_eq_fintype_card,
          ← Nat.card_eq_fintype_card, card_skewHermitian_scalars hcard hσ,
          ← pow_succ'] at hle
        exact hle
      have hcover : (Finset.univ : Finset UNilp) ⊆
          (Finset.univ : Finset IsoLine).biUnion fun p ↦
            Finset.univ.filter fun N : UNilp ↦ N.1 *ᵥ p.1.rep = 0 := by
        intro N _
        obtain ⟨v, hv0, hviso, hNv⟩ :=
          exists_isotropic_vec_ker_of_skewHermitian_nilpotent hcard hσ N.2.1 N.2.2
        let p0 := Projectivization.mk K v hv0
        obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K v p0.rep hv0 p0.rep_ne_zero).mp
          (Projectivization.mk_rep p0).symm
        have hrep : p0.rep = ((c⁻¹ : Kˣ) : K) • v := by
          rw [← hc, ← Units.smul_def, inv_smul_smul]
        have hp_iso : hermitianPair σ p0.rep p0.rep = 0 := by
          rw [hrep]
          simp only [hermitianPair_eq_sum] at hviso ⊢
          have : ∑ i, (((c⁻¹ : Kˣ) : K) * v i) * σ (((c⁻¹ : Kˣ) : K) * v i) =
              (((c⁻¹ : Kˣ) : K) * σ ((c⁻¹ : Kˣ) : K)) * ∑ i, v i * σ (v i) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ by rw [map_mul]; ring
          simpa [Pi.smul_apply, smul_eq_mul, this, hviso]
        refine Finset.mem_biUnion.mpr ⟨⟨p0, hp_iso⟩, Finset.mem_univ _,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        rw [hrep, mulVec_smul, hNv, smul_zero]
      have hstep : Nat.card UNilp ≤ Nat.card IsoLine * (Q ^ (2 * e + 1) * Nat.card UNilp0) := by
        rw [Nat.card_eq_fintype_card]
        calc Fintype.card UNilp
            = (Finset.univ : Finset UNilp).card := Finset.card_univ.symm
          _ ≤ ((Finset.univ : Finset IsoLine).biUnion fun p ↦
                Finset.univ.filter fun N : UNilp ↦ N.1 *ᵥ p.1.rep = 0).card :=
              Finset.card_le_card hcover
          _ ≤ ∑ p : IsoLine,
                (Finset.univ.filter fun N : UNilp ↦ N.1 *ᵥ p.1.rep = 0).card :=
              Finset.card_biUnion_le
          _ ≤ ∑ _p : IsoLine, (Q ^ (2 * e + 1) * Nat.card UNilp0) :=
              Finset.sum_le_sum fun p _ ↦ hfib p
          _ = Nat.card IsoLine * (Q ^ (2 * e + 1) * Nat.card UNilp0) := by
              simp [Nat.card_eq_fintype_card]
      have hord_step :
          unitaryGroupOrder Q (e + 2) =
            (Nat.card {v : Fin (e + 2) → K // hermitianPair σ v v = 0} - 1) *
              Q ^ (2 * e + 1) * unitaryGroupOrder Q e := by
        rw [unitaryGroupOrder_succ, unitaryGroupOrder_succ]
        have hz := (card_hermitianPair_zero_and_one hcard hσ (e + 2)).1
        rw [hz]
        simp only [Nat.succ_ne_zero, ↓reduceIte, show e + 2 - 1 = e + 1 by omega]
        by_cases he : Even (e + 2)
        · have he1 : ¬Even (e + 1) := by
            rw [Nat.even_add_one] at he; exact he
          simp only [he, he1, ↓reduceIte]
          have h1 : 1 ≤ Q ^ (e + 2) := Nat.one_le_pow _ _ hQ_pos
          have h2' : 1 ≤ Q ^ (2 * (e + 2) - 1) + (Q - 1) * Q ^ (e + 1) := by
            have := Nat.one_le_pow (2 * (e + 2) - 1) Q hQ_pos; omega
          zify [h1, h2', hQ_pos]
          have he2 : 2 * (e + 2) - 1 = 2 * e + 3 := by omega
          rw [he2]
          ring
        · have he1 : Even (e + 1) := by
            rw [Nat.even_add_one] at he; exact not_not.mp he
          simp only [he, he1, ↓reduceIte]
          have h1 : 1 ≤ Q ^ (e + 1) := Nat.one_le_pow _ _ hQ_pos
          have hlt : (Q - 1) * Q ^ (e + 1) < Q ^ (2 * (e + 2) - 1) := by
            calc (Q - 1) * Q ^ (e + 1)
                < Q * Q ^ (e + 1) := Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos hQ_pos _)
              _ = Q ^ (e + 2) := (pow_succ' Q (e + 1)).symm
              _ ≤ Q ^ (2 * (e + 2) - 1) := Nat.pow_le_pow_right hQ_pos (by omega)
          have h3 : (Q - 1) * Q ^ (e + 1) ≤ Q ^ (2 * (e + 2) - 1) := le_of_lt hlt
          have h4 : 1 ≤ Q ^ (2 * (e + 2) - 1) - (Q - 1) * Q ^ (e + 1) := by omega
          zify [h1, h3, h4, hQ_pos]
          have he2 : 2 * (e + 2) - 1 = 2 * e + 3 := by omega
          rw [he2]
          ring
      have hsq_le : (Q - 1) ^ 2 ≤ Q ^ 2 - 1 := by
        zify [hQ_pos, show 1 ≤ Q ^ 2 by nlinarith]; nlinarith
      rw [hord_step]
      calc (Q - 1) ^ (e + 2) * Nat.card UNilp
          ≤ (Q - 1) ^ (e + 2) * (Nat.card IsoLine * (Q ^ (2 * e + 1) * Nat.card UNilp0)) :=
            Nat.mul_le_mul_left _ hstep
        _ = ((Q - 1) ^ 2 * Nat.card IsoLine) * Q ^ (2 * e + 1) *
              ((Q - 1) ^ e * Nat.card UNilp0) := by
            rw [pow_add]; ring
        _ ≤ ((Q ^ 2 - 1) * Nat.card IsoLine) * Q ^ (2 * e + 1) *
              ((Q - 1) ^ e * Nat.card UNilp0) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hsq_le))
        _ = (Nat.card {v : Fin (e + 2) → K // hermitianPair σ v v = 0} - 1) *
              Q ^ (2 * e + 1) * ((Q - 1) ^ e * Nat.card UNilp0) := by rw [hiso_card]
        _ ≤ (Nat.card {v : Fin (e + 2) → K // hermitianPair σ v v = 0} - 1) *
              Q ^ (2 * e + 1) * unitaryGroupOrder Q e :=
            Nat.mul_le_mul_left _ (ih e (by omega))

/-- **Unipotent upper bound in $\mathrm{U}(e, K, \sigma)$**: for $|K| = Q^2$, $\sigma(x) = x^Q$,
and $(2 : K) \ne 0$,
$$(Q - 1)^e \cdot \#\{U \in \mathrm{U}(e, K, \sigma) \mid U - I\text{ nilpotent}\} \le
\#\mathrm{U}(e, K, \sigma).$$ -/
theorem card_sub_one_pow_mul_natCard_unitary_unipotent_le (hcard : Fintype.card K = Q ^ 2)
    (hσ : ∀ x : K, σ x = x ^ Q) (h2 : (2 : K) ≠ 0) (e : ℕ) :
    (Q - 1) ^ e *
        Nat.card {U : UnitaryGroup (Fin e) σ //
          IsNilpotent ((U.1 : _root_.Matrix (Fin e) (Fin e) K) - 1)} ≤
      Nat.card (UnitaryGroup (Fin e) σ) := by
  rw [Nat.card_congr (unitaryUnipotentEquivNilpotent h2 e)]
  exact card_sub_one_pow_mul_natCard_unitary_nilpotent_le hcard hσ h2 e

end UnitaryNilpotent

end PaperLib.Matrix
