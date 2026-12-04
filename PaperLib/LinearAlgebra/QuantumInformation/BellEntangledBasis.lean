/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LinearAlgebra.QuantumInformation.SegreAvoiding

import Mathlib.Algebra.Ring.GeomSum

/-!
# Generalized Bell Entangled Orthonormal Bases and Segre-Avoidance Sharpness

This module constructs full-space generalized Weyl–Heisenberg / Bell orthonormal bases of entangled
vectors in equal local dimensions and establishes degenerate-dimension collapse and `2 × 2`
Segre-avoidance sharpness obstructions under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Generalized Weyl–Heisenberg / Bell orthonormal bases**: constructs
   `QuantumInformation.bellBasisVec` and `QuantumInformation.bellOrthonormalBasis` on
   `H₁ ⊗[ℂ] H₂` (`dim H₁ = dim H₂ = d ≥ 1`), proving orthonormality
   (`QuantumInformation.orthonormal_bellBasisVec`) and bipartite entanglement of every basis vector
   for `2 ≤ d` (`QuantumInformation.isBipartiteEntangled_bellOrthonormalBasis`).
2. **Degenerate-dimension collapse and `2 × 2` sharpness**: proves full separability when at most
   one factor has `finrank > 1`, analyzes `1`-dimensional subspaces, and proves that when
   `finrank ℂ H₁ = finrank ℂ H₂ = 2`, every subspace `V` with `2 ≤ finrank ℂ V` contains a nonzero
   bipartite separable vector
   (`QuantumInformation.exists_ne_zero_isBipartiteSeparable_of_finrank_eq_two`).

## Main definitions

- `QuantumInformation.bellBasisVec`: generalized Weyl–Heisenberg / Bell basis vector
  `Ψ_{a, b} := d⁻¹/² ∑_{r < d} ω^{ar} (b₁ r ⊗ₜ b₂ ((r + b) mod d))`.
- `QuantumInformation.bellOrthonormalBasis`: full-space orthonormal basis `{Ψ_{a, b}}_{a, b}` of
  `H₁ ⊗[ℂ] H₂` when `dim H₁ = dim H₂ = d ≥ 1`.

## Main results

- `QuantumInformation.orthonormal_bellBasisVec`,
  `QuantumInformation.isBipartiteEntangled_bellBasisVec`,
  `QuantumInformation.isBipartiteEntangled_bellOrthonormalBasis`:
  orthonormality and bipartite entanglement of every generalized Bell basis vector for `d ≥ 2`.
- `QuantumInformation.isBipartiteSeparable_of_finrank_le_one_left`,
  `QuantumInformation.isBipartiteSeparable_of_finrank_le_one_right`,
  `QuantumInformation.not_isBipartiteEntangled_of_finrank_le_one_left`,
  `QuantumInformation.not_isBipartiteEntangled_of_finrank_le_one_right`,
  `QuantumInformation.isBipartiteSeparable_map_subtype_of_finrank_le_one_left`,
  `QuantumInformation.isBipartiteSeparable_map_subtype_of_finrank_le_one_right`,
  `QuantumInformation.isSeparable_of_exists_finrank_le_one`:
  degenerate-factor separability collapse in bipartite and multipartite tensor spaces.
- `QuantumInformation.not_isBipartiteEntangled_mem_span_singleton_of_isBipartiteSeparable`,
  `QuantumInformation.inner_eq_zero_iff_zero_or_zero_of_finrank_eq_one`,
  `QuantumInformation.ne_top_of_finrank_eq_one_of_two_le_finrank`:
  one-dimensional subspace obstructions.
- `QuantumInformation.exists_ne_zero_isBipartiteSeparable_of_finrank_eq_two`,
  `QuantumInformation.not_isSegreAvoiding_of_finrank_eq_two`,
  `QuantumInformation.exists_full_bell_orthonormalBasis_fin_two`,
  `QuantumInformation.exists_finrank_two_not_isSegreAvoiding_fin_two`:
  `2 × 2` Segre-avoidance sharpness and two-qubit witnesses.

## References

- R. F. Werner, *All teleportation and dense coding schemes*, J. Phys. A: Math. Gen. **34** (2001),
  no. 35, 7081–7094, `doi:10.1088/0305-4470/34/35/332`.
- K. R. Parthasarathy, *On the maximal dimension of a completely entangled subspace for finite level
  quantum systems*, Proc. Indian Acad. Sci. Math. Sci. **114** (2004), 365–374,
  `doi:10.1007/bf02829441`.
- M. A. Nielsen and I. L. Chuang, *Quantum Computation and Quantum Information*, 10th anniversary
  ed., Cambridge University Press, 2010, ISBN 978-1-107-00217-3.

## Tags

quantum information, Bell basis, Weyl-Heisenberg basis, Segre-avoiding subspace, entanglement
-/

public section

open scoped TensorProduct InnerProductSpace

namespace QuantumInformation

/-! ### Generalized Weyl–Heisenberg / Bell orthonormal bases -/

section BellOrthonormalBasis

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]

/-- Generalized Weyl–Heisenberg / Bell basis vector
`Ψ_{a, b} := d⁻¹/² ∑_{r < d} ω^{ar} (b₁ r ⊗ₜ b₂ ((r + b) mod d))`
with `ω = exp(2πi / d)` for `a, b : Fin d`. -/
noncomputable def bellBasisVec {d : ℕ}
    (b₁ : OrthonormalBasis (Fin d) ℂ H₁) (b₂ : OrthonormalBasis (Fin d) ℂ H₂)
    (a b : Fin d) : H₁ ⊗[ℂ] H₂ :=
  let ω : ℂ := Complex.exp (((2 * Real.pi / d : ℝ) : ℂ) * Complex.I)
  ((1 / Real.sqrt d : ℝ) : ℂ) •
    ∑ r : Fin d, ω ^ (a.1 * r.1) •
      (b₁ r ⊗ₜ[ℂ] b₂ ⟨(r.1 + b.1) % d, Nat.mod_lt _ (Fin.pos a)⟩)

/-- Unapplied definitional unfolding of `QuantumInformation.bellBasisVec`. -/
theorem bellBasisVec_def {d : ℕ}
    (b₁ : OrthonormalBasis (Fin d) ℂ H₁) (b₂ : OrthonormalBasis (Fin d) ℂ H₂) :
    bellBasisVec b₁ b₂ = fun a b ↦
      let ω : ℂ := Complex.exp (((2 * Real.pi / d : ℝ) : ℂ) * Complex.I)
      ((1 / Real.sqrt d : ℝ) : ℂ) • ∑ r : Fin d, ω ^ (a.1 * r.1) •
        (b₁ r ⊗ₜ[ℂ] b₂ ⟨(r.1 + b.1) % d, Nat.mod_lt _ (Fin.pos a)⟩) := by
  rfl

/-- Applied unfolding of `QuantumInformation.bellBasisVec`. -/
theorem bellBasisVec_apply {d : ℕ}
    (b₁ : OrthonormalBasis (Fin d) ℂ H₁) (b₂ : OrthonormalBasis (Fin d) ℂ H₂) (a b : Fin d) :
    bellBasisVec b₁ b₂ a b =
      let ω : ℂ := Complex.exp (((2 * Real.pi / d : ℝ) : ℂ) * Complex.I)
      ((1 / Real.sqrt d : ℝ) : ℂ) • ∑ r : Fin d, ω ^ (a.1 * r.1) •
        (b₁ r ⊗ₜ[ℂ] b₂ ⟨(r.1 + b.1) % d, Nat.mod_lt _ (Fin.pos a)⟩) := by
  rfl

/-- Left scalar pull-out for the tensor-product inner product over `ℂ`. -/
private lemma tmul_inner_smul_left (c : ℂ) (x y : H₁ ⊗[ℂ] H₂) :
    ⟪c • x, y⟫_ℂ = starRingEnd ℂ c * ⟪x, y⟫_ℂ :=
  inner_smul_left x y c

/-- Right scalar pull-out for the tensor-product inner product over `ℂ`. -/
private lemma tmul_inner_smul_right (c : ℂ) (x y : H₁ ⊗[ℂ] H₂) :
    ⟪x, c • y⟫_ℂ = c * ⟪x, y⟫_ℂ :=
  inner_smul_right x y c

/-- Modular shift cancellation on `Fin d`: `(r + b) % d = (r + b') % d` implies `b = b'`. -/
private lemma eq_of_add_mod_eq {d : ℕ} {r b b' : Fin d}
    (h : (r.1 + b.1) % d = (r.1 + b'.1) % d) : b = b' := by
  have h1 : ((r.1 + b.1 : ℕ) : ZMod d) = ((r.1 + b'.1 : ℕ) : ZMod d) :=
    (ZMod.natCast_eq_natCast_iff _ _ d).mpr h
  push_cast at h1
  have h2 : b.1 % d = b'.1 % d :=
    (ZMod.natCast_eq_natCast_iff _ _ d).mp (add_left_cancel h1)
  rw [Nat.mod_eq_of_lt b.2, Nat.mod_eq_of_lt b'.2] at h2
  exact Fin.ext h2

/-- Orthonormality of the generalized Bell family `QuantumInformation.bellBasisVec b₁ b₂` for any
`d ≥ 1` (in particular `d ≥ 2`). -/
theorem orthonormal_bellBasisVec {d : ℕ} (hd : 1 ≤ d)
    (b₁ : OrthonormalBasis (Fin d) ℂ H₁) (b₂ : OrthonormalBasis (Fin d) ℂ H₂) :
    Orthonormal ℂ (fun p : Fin d × Fin d ↦ bellBasisVec b₁ b₂ p.1 p.2) := by
  classical
  -- Step 1: Set up the primitive root `ω` and expand the tensor inner product.
  let ω : ℂ := Complex.exp (((2 * Real.pi / d : ℝ) : ℂ) * Complex.I)
  have hω_norm : ‖ω‖ = 1 := Complex.norm_exp_ofReal_mul_I (2 * Real.pi / d)
  have hω_conj : star ω * ω = 1 := by
    change starRingEnd ℂ ω * ω = 1; simp [RCLike.conj_mul, hω_norm]
  rw [orthonormal_iff_ite]
  rintro ⟨a, b⟩ ⟨a', b'⟩
  simp only [bellBasisVec]
  rw [tmul_inner_smul_left, tmul_inner_smul_right, sum_inner]
  simp only [inner_sum, tmul_inner_smul_left, tmul_inner_smul_right, TensorProduct.inner_tmul]
  have hterm : ∀ r r' : Fin d,
      ω ^ (a'.1 * r'.1) *
          (starRingEnd ℂ (ω ^ (a.1 * r.1)) *
            (⟪b₁ r, b₁ r'⟫_ℂ *
              ⟪b₂ ⟨(r.1 + b.1) % d, Nat.mod_lt _ (Fin.pos a)⟩,
                b₂ ⟨(r'.1 + b'.1) % d, Nat.mod_lt _ (Fin.pos a')⟩⟫_ℂ)) =
        if r = r' ∧ (r.1 + b.1) % d = (r'.1 + b'.1) % d then
          (star ω ^ a.1 * ω ^ a'.1) ^ r.1
        else 0 := by
    intro r r'
    by_cases hrr : r = r'
    · subst hrr
      rw [b₁.inner_eq_one r, one_mul]
      by_cases hbb : (r.1 + b.1) % d = (r.1 + b'.1) % d
      · have hidx : (⟨(r.1 + b.1) % d, Nat.mod_lt _ (Fin.pos a)⟩ : Fin d) =
            ⟨(r.1 + b'.1) % d, Nat.mod_lt _ (Fin.pos a')⟩ := Fin.ext hbb
        rw [hidx, b₂.inner_eq_one, mul_one, starRingEnd_apply]
        simp only [hbb, and_self, ↓reduceIte, star_pow, pow_mul, mul_pow, mul_comm]
      · have hidx : (⟨(r.1 + b.1) % d, Nat.mod_lt _ (Fin.pos a)⟩ : Fin d) ≠
            ⟨(r.1 + b'.1) % d, Nat.mod_lt _ (Fin.pos a')⟩ := fun h ↦ hbb (congrArg Fin.val h)
        simp [b₂.inner_eq_zero hidx, hbb]
    · rw [b₁.inner_eq_zero hrr, zero_mul, mul_zero, mul_zero]
      exact (ite_eq_right_iff.mpr fun h ↦ absurd h.1 hrr).symm
  rw [Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun r' _ ↦ hterm r r']
  by_cases hab : (a, b) = (a', b')
  · -- Step 2: Diagonal case `(a, b) = (a', b')`.
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hab
    simp only [↓reduceIte]
    have hsum : (∑ r : Fin d, ∑ r' : Fin d,
          if r = r' ∧ (r.1 + b.1) % d = (r'.1 + b.1) % d then
            (star ω ^ a.1 * ω ^ a.1) ^ r.1
          else 0) = (d : ℂ) := by
      have h1 : ∀ r : Fin d, (star ω ^ a.1 * ω ^ a.1) ^ r.1 = 1 := fun r ↦ by
        rw [← mul_pow, hω_conj, one_pow, one_pow]
      simp_rw [h1]
      have h2 : ∀ r r' : Fin d,
          (if r = r' ∧ (r.1 + b.1) % d = (r'.1 + b.1) % d then (1 : ℂ) else 0) =
            if r = r' then 1 else 0 := fun r r' ↦ by
        by_cases h : r = r'
        · subst h; simp
        · simp [h]
      simp_rw [h2, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    rw [hsum]
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    rw [Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul, ← Complex.ofReal_natCast,
      ← Complex.ofReal_mul, one_div_mul_one_div, Real.mul_self_sqrt hd_pos.le,
      one_div_mul_cancel hd_pos.ne', Complex.ofReal_one]
  · simp only [hab, ↓reduceIte]
    by_cases hbb : b = b'
    · -- Step 3: Off-diagonal with equal shift `b = b'` and `a ≠ a'` (character orthogonality).
      subst hbb
      have haa : a ≠ a' := fun h ↦ hab (Prod.ext h rfl)
      have hsub : ∀ r : Fin d, (∑ r' : Fin d,
            if r = r' ∧ (r.1 + b.1) % d = (r'.1 + b.1) % d then
              (star ω ^ a.1 * ω ^ a'.1) ^ r.1
            else 0) = (star ω ^ a.1 * ω ^ a'.1) ^ r.1 := fun r ↦ by
        rw [Finset.sum_eq_single r]
        · simp
        · intro r' _ hr'; simp [hr'.symm]
        · simp
      simp_rw [hsub]
      let ζ : ℂ := star ω ^ a.1 * ω ^ a'.1
      have hω_inv : star ω = Complex.exp (((-(2 * Real.pi / d) : ℝ) : ℂ) * Complex.I) := by
        change starRingEnd ℂ ω = _; rw [← Complex.exp_conj]; congr 1
        simp only [map_mul, Complex.conj_ofReal, Complex.conj_I,
          Complex.ofReal_neg, mul_neg, neg_mul]
      have hζ_exp : ζ =
          Complex.exp (((((a'.1 : ℤ) - (a.1 : ℤ)) * (2 * Real.pi / d) : ℝ) : ℂ) * Complex.I) := by
        change star ω ^ a.1 * ω ^ a'.1 = _
        rw [hω_inv, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
        congr 1; push_cast; ring
      have hζ_pow : ζ ^ d = 1 := by
        rw [hζ_exp, ← Complex.exp_nat_mul]
        have hexp :
            (d : ℂ) * (((((a'.1 : ℤ) - (a.1 : ℤ)) * (2 * Real.pi / d) : ℝ) : ℂ) * Complex.I) =
              (((a'.1 : ℤ) - (a.1 : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
          have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          push_cast; field_simp [hd0]
        rw [hexp, Complex.exp_int_mul_two_pi_mul_I]
      have hζ_ne : ζ ≠ 1 := by
        rw [hζ_exp, Ne, Complex.exp_eq_one_iff]
        rintro ⟨k, hk⟩
        have hpi : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
        have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
        have hk_im : ((a'.1 : ℤ) - (a.1 : ℤ) : ℝ) * (2 * Real.pi / d) = k * (2 * Real.pi) := by
          simpa using congrArg Complex.im hk
        have hdiv : ((a'.1 : ℤ) - (a.1 : ℤ) : ℝ) / d = k := by
          field_simp [hpi] at hk_im ⊢; exact hk_im
        have hint : (a'.1 : ℤ) - (a.1 : ℤ) = k * d := by
          exact_mod_cast (div_eq_iff hd_pos.ne').mp hdiv
        have ha1 : (a.1 : ℤ) < d := Int.ofNat_lt.mpr a.2
        have ha2 : (a'.1 : ℤ) < d := Int.ofNat_lt.mpr a'.2
        have hk0 : k = 0 := by nlinarith
        rw [hk0, zero_mul, sub_eq_zero] at hint
        exact haa (Fin.ext (Int.ofNat.inj hint.symm))
      have hgeom : (∑ r : Fin d, ζ ^ r.1) = 0 := by
        have h1 : (∑ r : Fin d, ζ ^ r.1) * (ζ - 1) = 0 := by
          rw [Fin.sum_univ_eq_sum_range (fun r ↦ ζ ^ r), geom_sum_mul, hζ_pow, sub_self]
        exact (mul_eq_zero.mp h1).resolve_right (sub_ne_zero.mpr hζ_ne)
      rw [hgeom, mul_zero, mul_zero]
    · -- Step 4: Off-diagonal with distinct shifts `b ≠ b'`.
      have hzero : ∀ r r' : Fin d,
          (if r = r' ∧ (r.1 + b.1) % d = (r'.1 + b'.1) % d then
            (star ω ^ a.1 * ω ^ a'.1) ^ r.1
          else 0) = 0 := fun r r' ↦ by
        split_ifs with h
        · rcases h with ⟨rfl, hmod⟩
          exact absurd (eq_of_add_mod_eq hmod) hbb
        · rfl
      rw [Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun r' _ ↦ hzero r r']
      simp

/-- Full-space orthonormal basis `{Ψ_{a, b}}_{a, b : Fin d}` of `H₁ ⊗[ℂ] H₂` when
`dim H₁ = dim H₂ = d ≥ 1`. -/
noncomputable def bellOrthonormalBasis {d : ℕ} (hd : 1 ≤ d)
    (b₁ : OrthonormalBasis (Fin d) ℂ H₁) (b₂ : OrthonormalBasis (Fin d) ℂ H₂) :
    OrthonormalBasis (Fin d × Fin d) ℂ (H₁ ⊗[ℂ] H₂) :=
  OrthonormalBasis.mk (orthonormal_bellBasisVec hd b₁ b₂) <| by
    have : Module.Finite ℂ H₁ := Module.Finite.of_basis b₁.toBasis
    have : Module.Finite ℂ H₂ := Module.Finite.of_basis b₂.toBasis
    have hon := orthonormal_bellBasisVec hd b₁ b₂
    have hcard : Module.finrank ℂ (Submodule.span ℂ
        (Set.range fun p : Fin d × Fin d ↦ bellBasisVec b₁ b₂ p.1 p.2)) =
        Module.finrank ℂ (H₁ ⊗[ℂ] H₂) := by
      rw [finrank_span_eq_card hon.linearIndependent, Fintype.card_prod, Fintype.card_fin,
        Module.finrank_eq_card_basis (b₁.tensorProduct b₂).toBasis, Fintype.card_prod,
        Fintype.card_fin]
    exact le_of_eq (Submodule.eq_top_of_finrank_eq hcard).symm

/-- Coercion unfolding of `QuantumInformation.bellOrthonormalBasis`. -/
theorem bellOrthonormalBasis_def {d : ℕ} (hd : 1 ≤ d)
    (b₁ : OrthonormalBasis (Fin d) ℂ H₁) (b₂ : OrthonormalBasis (Fin d) ℂ H₂) :
    ⇑(bellOrthonormalBasis hd b₁ b₂) = fun p : Fin d × Fin d ↦ bellBasisVec b₁ b₂ p.1 p.2 := by
  exact OrthonormalBasis.coe_mk (orthonormal_bellBasisVec hd b₁ b₂) _

/-- Evaluation of `QuantumInformation.bellOrthonormalBasis` at `(a, b) : Fin d × Fin d`. -/
@[simp, grind =]
theorem bellOrthonormalBasis_apply {d : ℕ} (hd : 1 ≤ d)
    (b₁ : OrthonormalBasis (Fin d) ℂ H₁) (b₂ : OrthonormalBasis (Fin d) ℂ H₂)
    (a b : Fin d) :
    bellOrthonormalBasis hd b₁ b₂ (a, b) = bellBasisVec b₁ b₂ a b := by
  exact congrFun (bellOrthonormalBasis_def hd b₁ b₂) (a, b)

/-- Every generalized Bell basis vector `QuantumInformation.bellBasisVec b₁ b₂ a b` is bipartite
entangled whenever `2 ≤ d`. -/
theorem isBipartiteEntangled_bellBasisVec {d : ℕ} (hd : 2 ≤ d)
    (b₁ : OrthonormalBasis (Fin d) ℂ H₁) (b₂ : OrthonormalBasis (Fin d) ℂ H₂)
    (a b : Fin d) :
    IsBipartiteEntangled (bellBasisVec b₁ b₂ a b) := by
  classical
  -- Step 1: Rule out `0` by orthonormality and assume a product factorization `x ⊗ₜ y`.
  have hon := orthonormal_bellBasisVec (by omega : 1 ≤ d) b₁ b₂
  rw [isBipartiteEntangled_iff, isBipartiteSeparable_iff]
  refine ⟨hon.ne_zero (a, b), ?_⟩
  rintro ⟨x, y, hxy⟩
  let ω : ℂ := Complex.exp (((2 * Real.pi / d : ℝ) : ℂ) * Complex.I)
  let r₀ : Fin d := ⟨0, by omega⟩
  let r₁ : Fin d := ⟨1, by omega⟩
  let s₀ : Fin d := ⟨(0 + b.1) % d, Nat.mod_lt _ (by omega)⟩
  let s₁ : Fin d := ⟨(1 + b.1) % d, Nat.mod_lt _ (by omega)⟩
  have hs01 : s₀ ≠ s₁ := fun h ↦ by
    have heq := eq_of_add_mod_eq (r := b) (b := r₀) (b' := r₁)
      (by simpa [s₀, s₁, r₀, r₁, Nat.add_comm] using congrArg Fin.val h)
    have hval := congrArg Fin.val heq
    simp [r₀, r₁] at hval
  -- Step 2: Rescale `x' = √d • x` and extract the `(0, 0)`, `(1, 1)`, `(0, 1)` minor entries.
  let x' : H₁ := ((Real.sqrt d : ℝ) : ℂ) • x
  have hsum : x' ⊗ₜ[ℂ] y =
      ∑ r : Fin d, ω ^ (a.1 * r.1) •
        (b₁ r ⊗ₜ[ℂ] b₂ ⟨(r.1 + b.1) % d, Nat.mod_lt _ (Fin.pos a)⟩) := by
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
    have hsq : Real.sqrt d ≠ 0 := Real.sqrt_ne_zero'.mpr hd_pos
    have h1 : x' ⊗ₜ[ℂ] y = ((Real.sqrt d : ℝ) : ℂ) • bellBasisVec b₁ b₂ a b := by
      rw [← hxy, TensorProduct.smul_tmul']
    rw [h1, bellBasisVec_apply]; dsimp only
    rw [smul_smul, ← Complex.ofReal_mul, mul_one_div_cancel hsq, Complex.ofReal_one, one_smul]
  have hpair : ∀ r : Fin d,
      ⟪b₁ r ⊗ₜ[ℂ] b₂ ⟨(r.1 + b.1) % d, Nat.mod_lt _ (Fin.pos a)⟩, x' ⊗ₜ[ℂ] y⟫_ℂ =
        ω ^ (a.1 * r.1) := fun r ↦ by
    rw [hsum, inner_sum, Finset.sum_eq_single r]
    · simp only [tmul_inner_smul_right, TensorProduct.inner_tmul, b₁.inner_eq_one,
        b₂.inner_eq_one, mul_one]
    · intro r' _ hr'
      rw [tmul_inner_smul_right, TensorProduct.inner_tmul, b₁.inner_eq_zero hr'.symm, zero_mul,
        mul_zero]
    · simp
  have h00 : ⟪b₁ r₀, x'⟫_ℂ * ⟪b₂ s₀, y⟫_ℂ = 1 := by
    simpa [r₀, s₀, TensorProduct.inner_tmul] using hpair r₀
  have h11 : ⟪b₁ r₁, x'⟫_ℂ * ⟪b₂ s₁, y⟫_ℂ = ω ^ a.1 := by
    simpa [r₁, s₁, TensorProduct.inner_tmul] using hpair r₁
  have h01 : ⟪b₁ r₀, x'⟫_ℂ * ⟪b₂ s₁, y⟫_ℂ = 0 := by
    have hp := congrArg (fun z ↦ ⟪b₁ r₀ ⊗ₜ[ℂ] b₂ s₁, z⟫_ℂ) hsum
    rw [TensorProduct.inner_tmul, inner_sum] at hp; rw [hp]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    rw [tmul_inner_smul_right, TensorProduct.inner_tmul]
    by_cases hr : r₀ = r
    · subst hr
      have hne : s₁ ≠ ⟨(r₀.1 + b.1) % d, Nat.mod_lt _ (Fin.pos a)⟩ := fun h ↦
        hs01 (Fin.ext (congrArg Fin.val h).symm)
      rw [b₂.inner_eq_zero hne, mul_zero, mul_zero, mul_zero]
    · rw [b₁.inner_eq_zero hr, zero_mul, mul_zero]
  -- Step 3: Derive `ω ^ a = 0` from the vanishing minor, contradicting `exp ≠ 0`.
  have hmul : ω ^ a.1 = 0 := by
    calc ω ^ a.1 = (⟪b₁ r₀, x'⟫_ℂ * ⟪b₂ s₀, y⟫_ℂ) * (⟪b₁ r₁, x'⟫_ℂ * ⟪b₂ s₁, y⟫_ℂ) := by
          rw [h00, h11, one_mul]
      _ = (⟪b₁ r₀, x'⟫_ℂ * ⟪b₂ s₁, y⟫_ℂ) * (⟪b₁ r₁, x'⟫_ℂ * ⟪b₂ s₀, y⟫_ℂ) := by ring
      _ = 0 := by rw [h01, zero_mul]
  exact pow_ne_zero a.1 (Complex.exp_ne_zero _) hmul

/-- Every vector in `QuantumInformation.bellOrthonormalBasis hd b₁ b₂` is bipartite entangled when
`2 ≤ d`. -/
theorem isBipartiteEntangled_bellOrthonormalBasis {d : ℕ} (hd : 2 ≤ d)
    (b₁ : OrthonormalBasis (Fin d) ℂ H₁) (b₂ : OrthonormalBasis (Fin d) ℂ H₂)
    (p : Fin d × Fin d) :
    IsBipartiteEntangled (bellOrthonormalBasis (by omega : 1 ≤ d) b₁ b₂ p) := by
  rw [bellOrthonormalBasis_apply]
  exact isBipartiteEntangled_bellBasisVec hd b₁ b₂ p.1 p.2

end BellOrthonormalBasis

/-! ### Degenerate-dimension obstructions and `2 × 2` sharpness -/

section DegenerateAndSharpness

/-- When `Module.finrank 𝕜 H₁ ≤ 1`, every tensor `ψ : H₁ ⊗[𝕜] H₂` is bipartite separable. -/
theorem isBipartiteSeparable_of_finrank_le_one_left {𝕜 H₁ H₂ : Type*} [Field 𝕜]
    [AddCommGroup H₁] [AddCommGroup H₂] [Module 𝕜 H₁] [Module 𝕜 H₂] [FiniteDimensional 𝕜 H₁]
    (h1 : Module.finrank 𝕜 H₁ ≤ 1) (ψ : H₁ ⊗[𝕜] H₂) :
    IsBipartiteSeparable ψ := by
  rw [isBipartiteSeparable_iff]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h1 with h0 | h1'
  · have : Subsingleton H₁ := Module.finrank_zero_iff.mp h0
    have hψ0 : ψ = 0 := Subsingleton.elim ψ 0
    exact ⟨0, 0, by rw [TensorProduct.zero_tmul, hψ0]⟩
  · obtain ⟨v, _, hv⟩ := finrank_eq_one_iff'.mp h1'
    suffices h : ∀ z : H₁ ⊗[𝕜] H₂, ∃ y : H₂, v ⊗ₜ[𝕜] y = z by
      obtain ⟨y, hy⟩ := h ψ; exact ⟨v, y, hy⟩
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul x y =>
      obtain ⟨c, rfl⟩ := hv x
      exact ⟨c • y, by rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul']⟩
    | add z₁ z₂ ih₁ ih₂ =>
      obtain ⟨y₁, rfl⟩ := ih₁; obtain ⟨y₂, rfl⟩ := ih₂
      exact ⟨y₁ + y₂, TensorProduct.tmul_add v y₁ y₂⟩

/-- When `Module.finrank 𝕜 H₂ ≤ 1`, every tensor `ψ : H₁ ⊗[𝕜] H₂` is bipartite separable. -/
theorem isBipartiteSeparable_of_finrank_le_one_right {𝕜 H₁ H₂ : Type*} [Field 𝕜]
    [AddCommGroup H₁] [AddCommGroup H₂] [Module 𝕜 H₁] [Module 𝕜 H₂] [FiniteDimensional 𝕜 H₂]
    (h2 : Module.finrank 𝕜 H₂ ≤ 1) (ψ : H₁ ⊗[𝕜] H₂) :
    IsBipartiteSeparable ψ := by
  rw [← isBipartiteSeparable_comm_iff]
  exact isBipartiteSeparable_of_finrank_le_one_left h2 (TensorProduct.comm 𝕜 H₁ H₂ ψ)

/-- When `Module.finrank 𝕜 H₁ ≤ 1`, no tensor in `H₁ ⊗[𝕜] H₂` is bipartite entangled. -/
theorem not_isBipartiteEntangled_of_finrank_le_one_left {𝕜 H₁ H₂ : Type*} [Field 𝕜]
    [AddCommGroup H₁] [AddCommGroup H₂] [Module 𝕜 H₁] [Module 𝕜 H₂] [FiniteDimensional 𝕜 H₁]
    (h1 : Module.finrank 𝕜 H₁ ≤ 1) (ψ : H₁ ⊗[𝕜] H₂) :
    ¬ IsBipartiteEntangled ψ := by
  exact fun h ↦ h.not_isBipartiteSeparable (isBipartiteSeparable_of_finrank_le_one_left h1 ψ)

/-- When `Module.finrank 𝕜 H₂ ≤ 1`, no tensor in `H₁ ⊗[𝕜] H₂` is bipartite entangled. -/
theorem not_isBipartiteEntangled_of_finrank_le_one_right {𝕜 H₁ H₂ : Type*} [Field 𝕜]
    [AddCommGroup H₁] [AddCommGroup H₂] [Module 𝕜 H₁] [Module 𝕜 H₂] [FiniteDimensional 𝕜 H₂]
    (h2 : Module.finrank 𝕜 H₂ ≤ 1) (ψ : H₁ ⊗[𝕜] H₂) :
    ¬ IsBipartiteEntangled ψ := by
  exact fun h ↦ h.not_isBipartiteSeparable (isBipartiteSeparable_of_finrank_le_one_right h2 ψ)

/-- For subspaces `W₁ : Submodule 𝕜 H₁` and `W₂ : Submodule 𝕜 H₂` with `Module.finrank 𝕜 W₁ ≤ 1`,
every element in the image of `W₁ ⊗[𝕜] W₂ →ₗ[𝕜] H₁ ⊗[𝕜] H₂` is bipartite separable. -/
theorem isBipartiteSeparable_map_subtype_of_finrank_le_one_left {𝕜 H₁ H₂ : Type*} [Field 𝕜]
    [AddCommGroup H₁] [AddCommGroup H₂] [Module 𝕜 H₁] [Module 𝕜 H₂]
    (W₁ : Submodule 𝕜 H₁) (W₂ : Submodule 𝕜 H₂) [FiniteDimensional 𝕜 ↥W₁]
    (h1 : Module.finrank 𝕜 W₁ ≤ 1) (ψ : W₁ ⊗[𝕜] W₂) :
    IsBipartiteSeparable (TensorProduct.map W₁.subtype W₂.subtype ψ) := by
  exact (isBipartiteSeparable_of_finrank_le_one_left h1 ψ).map W₁.subtype W₂.subtype

/-- For subspaces `W₁ : Submodule 𝕜 H₁` and `W₂ : Submodule 𝕜 H₂` with `Module.finrank 𝕜 W₂ ≤ 1`,
every element in the image of `W₁ ⊗[𝕜] W₂ →ₗ[𝕜] H₁ ⊗[𝕜] H₂` is bipartite separable. -/
theorem isBipartiteSeparable_map_subtype_of_finrank_le_one_right {𝕜 H₁ H₂ : Type*} [Field 𝕜]
    [AddCommGroup H₁] [AddCommGroup H₂] [Module 𝕜 H₁] [Module 𝕜 H₂]
    (W₁ : Submodule 𝕜 H₁) (W₂ : Submodule 𝕜 H₂) [FiniteDimensional 𝕜 ↥W₂]
    (h2 : Module.finrank 𝕜 W₂ ≤ 1) (ψ : W₁ ⊗[𝕜] W₂) :
    IsBipartiteSeparable (TensorProduct.map W₁.subtype W₂.subtype ψ) := by
  exact (isBipartiteSeparable_of_finrank_le_one_right h2 ψ).map W₁.subtype W₂.subtype

/-- In a multipartite tensor product `⨂[𝕜] i : ι, H i` of finite-dimensional factors, if there
exists `i₀ : ι` such that every other factor `i ≠ i₀` has `Module.finrank 𝕜 (H i) ≤ 1`, then every
vector `ψ : ⨂[𝕜] i, H i` is fully separable. -/
theorem isSeparable_of_exists_finrank_le_one {𝕜 ι : Type*} [Field 𝕜] [Finite ι]
    {H : ι → Type*} [∀ i, AddCommGroup (H i)] [∀ i, Module 𝕜 (H i)]
    [∀ i, FiniteDimensional 𝕜 (H i)]
    (hdeg : ∃ i₀ : ι, ∀ i, i ≠ i₀ → Module.finrank 𝕜 (H i) ≤ 1) (ψ : ⨂[𝕜] i, H i) :
    IsSeparable ψ := by
  classical
  cases nonempty_fintype ι
  rcases hdeg with ⟨i₀, hi₀⟩
  have : Nonempty ι := ⟨i₀⟩
  by_cases hzero : ∃ i : ι, Module.finrank 𝕜 (H i) = 0
  · -- Step 1: When some factor is zero-dimensional, the tensor space collapses to `{0}`.
    obtain ⟨iz, hiz⟩ := hzero
    have : Subsingleton (H iz) := Module.finrank_zero_iff.mp hiz
    have hψ0 : ψ = 0 := by
      induction ψ using PiTensorProduct.induction_on with
      | smul_tprod c x =>
        have hx0 : x iz = 0 := Subsingleton.elim _ _
        rw [(PiTensorProduct.tprod 𝕜).map_coord_zero iz hx0, smul_zero]
      | add z₁ z₂ ih₁ ih₂ => rw [ih₁, ih₂, add_zero]
    rw [hψ0]; exact isSeparable_zero
  · -- Step 2: Otherwise every factor `i ≠ i₀` has dimension `1` and spans on a single vector `e i`.
    push Not at hzero
    have h1 : ∀ i : ι, i ≠ i₀ → Module.finrank 𝕜 (H i) = 1 := fun i hi ↦
      Nat.le_antisymm (hi₀ i hi) (Nat.pos_of_ne_zero (hzero i))
    choose e he_span using fun i (hi : i ≠ i₀) ↦
      (finrank_eq_one_iff'.mp (h1 i hi)).imp fun v hv ↦ hv.2
    let e' : ∀ i : ι, H i := fun i ↦ if hi : i = i₀ then 0 else e i hi
    suffices h : ∀ z : ⨂[𝕜] i, H i, ∃ w : H i₀,
        (⨂ₜ[𝕜] i, if hi : i = i₀ then hi ▸ w else e' i) = z by
      obtain ⟨w, hw⟩ := h ψ; exact (isSeparable_iff ψ).mpr ⟨_, hw⟩
    intro z
    induction z using PiTensorProduct.induction_on with
    | smul_tprod c x =>
      choose α hα using fun i (hi : i ≠ i₀) ↦ he_span i hi (x i)
      let β : ι → 𝕜 := fun i ↦ if hi : i = i₀ then 1 else α i hi
      have hx_eq : x = fun i ↦ β i • if hi : i = i₀ then hi ▸ x i₀ else e' i := by
        ext i
        by_cases hi : i = i₀
        · subst hi; simp [β]
        · simp [β, e', hi, hα i hi]
      rw [hx_eq, MultilinearMap.map_smul_univ, smul_smul]
      refine ⟨(c * ∏ i : ι, β i) • x i₀, ?_⟩
      have hupd : (fun i : ι ↦
            if hi : i = i₀ then hi ▸ ((c * ∏ j : ι, β j) • x i₀) else e' i) =
          Function.update (fun i : ι ↦ if hi : i = i₀ then hi ▸ x i₀ else e' i) i₀
            ((c * ∏ j : ι, β j) • x i₀) := by
        ext i; by_cases hi : i = i₀
        · subst hi; simp
        · simp [hi]
      have hupd0 : Function.update (fun i : ι ↦ if hi : i = i₀ then hi ▸ x i₀ else e' i) i₀
          (x i₀) = fun i : ι ↦ if hi : i = i₀ then hi ▸ x i₀ else e' i := by
        ext i; by_cases hi : i = i₀
        · subst hi; simp
        · simp [hi]
      rw [hupd, MultilinearMap.map_update_smul, hupd0]
      simp only [RingHom.id_apply]
    | add z₁ z₂ ih₁ ih₂ =>
      obtain ⟨w₁, hw₁⟩ := ih₁; obtain ⟨w₂, hw₂⟩ := ih₂
      refine ⟨w₁ + w₂, ?_⟩
      have hupd : ∀ w : H i₀,
          (fun i : ι ↦ if hi : i = i₀ then hi ▸ w else e' i) = Function.update e' i₀ w := by
        intro w; ext i; by_cases hi : i = i₀
        · subst hi; simp
        · simp [hi]
      rw [hupd (w₁ + w₂), MultilinearMap.map_update_add, ← hupd w₁, ← hupd w₂, hw₁, hw₂]

/-- Every vector in the `1`-dimensional span `𝕜 ∙ ψ` of a bipartite separable vector `ψ` is not
bipartite entangled. -/
theorem not_isBipartiteEntangled_mem_span_singleton_of_isBipartiteSeparable
    {𝕜 H₁ H₂ : Type*} [CommRing 𝕜] [AddCommGroup H₁] [AddCommGroup H₂]
    [Module 𝕜 H₁] [Module 𝕜 H₂] {ψ : H₁ ⊗[𝕜] H₂} (hψ : IsBipartiteSeparable ψ)
    {φ : H₁ ⊗[𝕜] H₂} (hφ : φ ∈ 𝕜 ∙ ψ) :
    ¬ IsBipartiteEntangled φ := by
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hφ
  exact fun h ↦ h.not_isBipartiteSeparable (hψ.smul c)

/-- In any `1`-dimensional subspace `V : Submodule 𝕜 E` (`Module.finrank 𝕜 V = 1`), any two
orthogonal vectors `u, v ∈ V` satisfy `u = 0 ∨ v = 0`. -/
theorem inner_eq_zero_iff_zero_or_zero_of_finrank_eq_one {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    {V : Submodule 𝕜 E} (hV : Module.finrank 𝕜 V = 1)
    {u v : E} (hu : u ∈ V) (hv : v ∈ V) (huv : ⟪u, v⟫_𝕜 = 0) :
    u = 0 ∨ v = 0 := by
  obtain ⟨e, he_ne, he⟩ := finrank_eq_one_iff'.mp hV
  obtain ⟨α, hα⟩ := he ⟨u, hu⟩
  obtain ⟨β, hβ⟩ := he ⟨v, hv⟩
  have hu_eq : u = α • (e : E) := congrArg Subtype.val hα.symm
  have hv_eq : v = β • (e : E) := congrArg Subtype.val hβ.symm
  rw [hu_eq, hv_eq, inner_smul_left, inner_smul_right] at huv
  rcases mul_eq_zero.mp huv with hα0 | hβe
  · left; rw [hu_eq, (map_eq_zero (starRingEnd 𝕜)).mp hα0, zero_smul]
  · rcases mul_eq_zero.mp hβe with hβ0 | he0
    · right; rw [hv_eq, hβ0, zero_smul]
    · rw [inner_self_eq_norm_sq_to_K, sq_eq_zero_iff, RCLike.ofReal_eq_zero, norm_eq_zero] at he0
      exact absurd (Subtype.ext he0) he_ne

/-- A `1`-dimensional subspace of a space `E` with `2 ≤ Module.finrank 𝕜 E` is proper (`V ≠ ⊤`). -/
theorem ne_top_of_finrank_eq_one_of_two_le_finrank {𝕜 E : Type*} [Ring 𝕜]
    [AddCommGroup E] [Module 𝕜 E]
    {V : Submodule 𝕜 E} (hV : Module.finrank 𝕜 V = 1) (hE : 2 ≤ Module.finrank 𝕜 E) :
    V ≠ ⊤ := by
  intro htop; rw [htop, finrank_top] at hV; omega

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]

/-- Helper: in `H₁ ⊗[ℂ] H₂` with `2`-element orthonormal bases `b₁`, `b₂`, any tensor `z` whose
`2 × 2` coordinate determinant `M 0 0 * M 1 1 - M 0 1 * M 1 0` vanishes is bipartite separable. -/
private lemma isBipartiteSeparable_of_repr_det_eq_zero
    (b₁ : OrthonormalBasis (Fin 2) ℂ H₁) (b₂ : OrthonormalBasis (Fin 2) ℂ H₂) (z : H₁ ⊗[ℂ] H₂)
    (hdet : (b₁.tensorProduct b₂).repr z (0, 0) * (b₁.tensorProduct b₂).repr z (1, 1) -
      (b₁.tensorProduct b₂).repr z (0, 1) * (b₁.tensorProduct b₂).repr z (1, 0) = 0) :
    IsBipartiteSeparable z := by
  rw [isBipartiteSeparable_iff]
  let M : Fin 2 → Fin 2 → ℂ := fun i j ↦ (b₁.tensorProduct b₂).repr z (i, j)
  have hz_exp : z = M 0 0 • (b₁ 0 ⊗ₜ[ℂ] b₂ 0) + M 0 1 • (b₁ 0 ⊗ₜ[ℂ] b₂ 1) +
      M 1 0 • (b₁ 1 ⊗ₜ[ℂ] b₂ 0) + M 1 1 • (b₁ 1 ⊗ₜ[ℂ] b₂ 1) := by
    have hsum := ((b₁.tensorProduct b₂).sum_repr z).symm
    rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two] at hsum
    simp only [OrthonormalBasis.tensorProduct_apply] at hsum
    rw [hsum]; abel
  have hdet' : M 0 0 * M 1 1 = M 0 1 * M 1 0 := sub_eq_zero.mp hdet
  by_cases h00 : M 0 0 = 0
  · by_cases h01 : M 0 1 = 0
    · refine ⟨b₁ 1, M 1 0 • b₂ 0 + M 1 1 • b₂ 1, ?_⟩
      rw [hz_exp, h00, h01, zero_smul, zero_smul, zero_add, zero_add, TensorProduct.tmul_add,
        TensorProduct.tmul_smul, TensorProduct.tmul_smul]
    · have h10 : M 1 0 = 0 := (mul_eq_zero.mp (by rw [← hdet', h00, zero_mul])).resolve_left h01
      refine ⟨(M 0 1) • b₁ 0 + (M 1 1) • b₁ 1, b₂ 1, ?_⟩
      rw [hz_exp, h00, h10, zero_smul, zero_smul, add_zero, zero_add, TensorProduct.add_tmul,
        TensorProduct.smul_tmul', TensorProduct.smul_tmul']
  · refine ⟨b₁ 0 + (M 1 0 / M 0 0) • b₁ 1, M 0 0 • b₂ 0 + M 0 1 • b₂ 1, ?_⟩
    have h11 : M 1 1 = (M 1 0 / M 0 0) * M 0 1 := by
      rw [div_mul_eq_mul_div, mul_comm (M 1 0), ← hdet', mul_div_cancel_left₀ _ h00]
    rw [hz_exp, h11]
    simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, TensorProduct.smul_tmul',
      TensorProduct.tmul_smul, smul_add, smul_smul, mul_div_cancel₀ _ h00,
      mul_comm (M 0 1) (M 1 0 / M 0 0)]
    abel

/-- Every complex number has a square root in `ℂ`. -/
private lemma exists_sq_eq_complex (z : ℂ) : ∃ s : ℂ, s ^ 2 = z := by
  by_cases hz : z = 0
  · exact ⟨0, by simp [hz]⟩
  · refine ⟨Complex.exp (Complex.log z / 2), ?_⟩
    rw [sq, ← Complex.exp_add, add_halves, Complex.exp_log hz]

/-- Sharpness in `2 × 2`: when `Module.finrank ℂ H₁ = 2` and `Module.finrank ℂ H₂ = 2`, every
subspace `V : Submodule ℂ (H₁ ⊗[ℂ] H₂)` with `2 ≤ Module.finrank ℂ V` contains a nonzero
bipartite separable vector. -/
theorem exists_ne_zero_isBipartiteSeparable_of_finrank_eq_two
    (hd₁ : Module.finrank ℂ H₁ = 2) (hd₂ : Module.finrank ℂ H₂ = 2)
    (V : Submodule ℂ (H₁ ⊗[ℂ] H₂)) (hV : 2 ≤ Module.finrank ℂ V) :
    ∃ ψ ∈ V, ψ ≠ 0 ∧ IsBipartiteSeparable ψ := by
  -- Step 1: Pick orthonormal bases of `H₁`, `H₂` and two orthonormal vectors `u, w ∈ V`.
  have : FiniteDimensional ℂ H₁ := FiniteDimensional.of_finrank_eq_succ hd₁
  have : FiniteDimensional ℂ H₂ := FiniteDimensional.of_finrank_eq_succ hd₂
  let b₁ : OrthonormalBasis (Fin 2) ℂ H₁ := (stdOrthonormalBasis ℂ H₁).reindex (finCongr hd₁)
  let b₂ : OrthonormalBasis (Fin 2) ℂ H₂ := (stdOrthonormalBasis ℂ H₂).reindex (finCongr hd₂)
  let B := b₁.tensorProduct b₂
  let bV := stdOrthonormalBasis ℂ ↥V
  let i₀ : Fin (Module.finrank ℂ V) := ⟨0, by omega⟩
  let i₁ : Fin (Module.finrank ℂ V) := ⟨1, by omega⟩
  have hi01 : i₀ ≠ i₁ := fun h ↦ by simpa [i₀, i₁] using congrArg Fin.val h
  let u : H₁ ⊗[ℂ] H₂ := (bV i₀ : H₁ ⊗[ℂ] H₂)
  let w : H₁ ⊗[ℂ] H₂ := (bV i₁ : H₁ ⊗[ℂ] H₂)
  have huV : u ∈ V := (bV i₀).2
  have hwV : w ∈ V := (bV i₁).2
  have huu : ⟪u, u⟫_ℂ = 1 := bV.inner_eq_one i₀
  have hww : ⟪w, w⟫_ℂ = 1 := bV.inner_eq_one i₁
  have huw : ⟪u, w⟫_ℂ = 0 := bV.inner_eq_zero hi01
  have hw_ne : w ≠ 0 := fun h0 ↦ by rw [h0, inner_zero_left] at hww; exact zero_ne_one hww
  -- Step 2: Expand the quadratic determinant equation `det(u + t • w) = 0`.
  let A : Fin 2 → Fin 2 → ℂ := fun i j ↦ B.repr u (i, j)
  let C : Fin 2 → Fin 2 → ℂ := fun i j ↦ B.repr w (i, j)
  let dA : ℂ := A 0 0 * A 1 1 - A 0 1 * A 1 0
  let dC : ℂ := C 0 0 * C 1 1 - C 0 1 * C 1 0
  let dAC : ℂ := A 0 0 * C 1 1 + C 0 0 * A 1 1 - A 0 1 * C 1 0 - C 0 1 * A 1 0
  by_cases hdC : dC = 0
  · exact ⟨w, hwV, hw_ne, isBipartiteSeparable_of_repr_det_eq_zero b₁ b₂ w hdC⟩
  · -- Step 3: Solve the quadratic over `ℂ` and verify `u + t • w ≠ 0`.
    obtain ⟨s, hs⟩ := exists_sq_eq_complex (dAC ^ 2 - 4 * dA * dC)
    let t : ℂ := (-dAC + s) / (2 * dC)
    refine ⟨u + t • w, V.add_mem huV (V.smul_mem t hwV), ?_, ?_⟩
    · intro h0
      have hinner := congrArg (fun z ↦ ⟪u, z⟫_ℂ) h0
      rw [inner_add_right, tmul_inner_smul_right, huu, huw, mul_zero, add_zero, inner_zero_right]
        at hinner
      exact one_ne_zero hinner
    · apply isBipartiteSeparable_of_repr_det_eq_zero b₁ b₂ (u + t • w)
      have hcoord : ∀ i j : Fin 2, B.repr (u + t • w) (i, j) = A i j + t * C i j := fun i j ↦ by
        simp [A, C, B]
      rw [hcoord 0 0, hcoord 1 1, hcoord 0 1, hcoord 1 0]
      have heval : dA + dAC * t + dC * t ^ 2 = 0 := by
        dsimp [t]; field_simp [hdC]; linear_combination hs
      linear_combination heval

/-- Equivalently, when `Module.finrank ℂ H₁ = 2` and `Module.finrank ℂ H₂ = 2`, no subspace
`V : Submodule ℂ (H₁ ⊗[ℂ] H₂)` with `2 ≤ Module.finrank ℂ V` can be Segre-avoiding. -/
theorem not_isSegreAvoiding_of_finrank_eq_two
    (hd₁ : Module.finrank ℂ H₁ = 2) (hd₂ : Module.finrank ℂ H₂ = 2)
    (V : Submodule ℂ (H₁ ⊗[ℂ] H₂)) (hV : 2 ≤ Module.finrank ℂ V) :
    ¬ IsSegreAvoiding V := by
  intro havoid
  obtain ⟨ψ, hψV, hne, hsep⟩ := exists_ne_zero_isBipartiteSeparable_of_finrank_eq_two hd₁ hd₂ V hV
  exact hne ((isSegreAvoiding_iff V).mp havoid ψ hψV hsep)

end DegenerateAndSharpness

/-! ### Full Bell orthonormal basis and `2 × 2` sharpness witnesses -/

section BellAndSharpnessWitnesses

/-- Full-space entangled orthonormal basis witness on
`EuclideanSpace ℂ (Fin 2) ⊗[ℂ] EuclideanSpace ℂ (Fin 2)`. -/
theorem exists_full_bell_orthonormalBasis_fin_two :
    ∃ b : OrthonormalBasis (Fin 2 × Fin 2) ℂ
        (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] EuclideanSpace ℂ (Fin 2)),
      ∀ p, IsBipartiteEntangled (b p) := by
  let b2 := EuclideanSpace.basisFun (Fin 2) ℂ
  exact ⟨bellOrthonormalBasis (by decide) b2 b2,
    isBipartiteEntangled_bellOrthonormalBasis (by decide) b2 b2⟩

/-- Sharpness witness on `EuclideanSpace ℂ (Fin 2) ⊗[ℂ] EuclideanSpace ℂ (Fin 2)`: there exists a
`2`-dimensional subspace `V` spanned by two orthonormal bipartite-entangled Bell vectors that
nevertheless fails to be Segre-avoiding and contains a nonzero bipartite separable vector. -/
theorem exists_finrank_two_not_isSegreAvoiding_fin_two :
    ∃ V : Submodule ℂ (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] EuclideanSpace ℂ (Fin 2)),
      Module.finrank ℂ V = 2 ∧ ¬ IsSegreAvoiding V ∧
        ∃ ψ ∈ V, ψ ≠ 0 ∧ IsBipartiteSeparable ψ := by
  let b2 := EuclideanSpace.basisFun (Fin 2) ℂ
  let b := bellOrthonormalBasis (by decide : 1 ≤ 2) b2 b2
  let f : Fin 2 → EuclideanSpace ℂ (Fin 2) ⊗[ℂ] EuclideanSpace ℂ (Fin 2) := fun i ↦ b (i, 0)
  have hf : Orthonormal ℂ f :=
    b.orthonormal.comp (fun i : Fin 2 ↦ (i, (0 : Fin 2))) fun _ _ h ↦ (Prod.mk.inj h).1
  let V := Submodule.span ℂ (Set.range f)
  have hdim : Module.finrank ℂ V = 2 := by
    rw [finrank_span_eq_card hf.linearIndependent, Fintype.card_fin]
  have hd : Module.finrank ℂ (EuclideanSpace ℂ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  refine ⟨V, hdim, not_isSegreAvoiding_of_finrank_eq_two hd hd V (by omega),
    exists_ne_zero_isBipartiteSeparable_of_finrank_eq_two hd hd V (by omega)⟩

end BellAndSharpnessWitnesses

end QuantumInformation

end
