module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Data.ZMod.Basic
public import TauCeti.LinearAlgebra.SymplecticGroup
public import TauCeti.RepresentationTheory.ClassicalGroups.Symplectic

import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Mod-$p$ Weil Representations and Symplectic Block Generators

This file constructs the symplectic block generators, dilation automorphisms, finite `ℓ²`
normalized expectation inner-product bridge, and the mod-`p` Weil representation of
`Matrix.symplecticGroup (Fin m) (ZMod p)` on `EuclideanSpace ℂ (Fin m → ZMod p)` for odd
primes `p`.

## Main declarations

* `TauCeti.symplecticJGreen`, `TauCeti.symplecticBlockDiag`, `TauCeti.symplecticLowerTransvection`,
  `TauCeti.symplecticUpperTransvection`, `TauCeti.symplecticDilate`,
  `TauCeti.symplecticMapRingHom`: canonical symplectic block matrices matching
  `Matrix.symplecticGroup` and the Green block-sign conventions
  (`J_Green = [[0, I], [-I, 0]] = -Matrix.J`), together with the dilation automorphism
  `[[A, B], [C, D]] ↦ [[A, r⁻¹ • B], [r • C, D]]`.
* `TauCeti.inner_eq_expectation_bridge`, `TauCeti.unitary_iff_expectation_inner`: exact bridge
  between Mathlib's `EuclideanSpace` inner product and the normalized expectation inner product.
* `TauCeti.schrodingerOp`, `TauCeti.modPWeilRep`: construction of the mod-`p` Weil representation
  for any odd prime `p` and rank `m : ℕ` via the Schrödinger representation, trace-averaging
  intertwiners, and the parity-determinant splitting (`det(U|_{V_+}) = det(U|_{V_-})`), together
  with explicit formulas on `symplecticBlockDiag`, `symplecticJGreen`, and
  `symplecticLowerTransvection`.
-/

public section

open Matrix Complex
open scoped InnerProductSpace BigOperators

namespace TauCeti

/-! ### Symplectic block constructors, Green's `J`, and dilation automorphisms -/

section SymplecticBlocks

/-- Green's canonical skew-symmetric symplectic element `[[0, I], [-I, 0]] = -Matrix.J`. -/
@[expose] def symplecticJGreen (m : ℕ) (R : Type*) [CommRing R] :
    Matrix.symplecticGroup (Fin m) R :=
  ⟨-Matrix.J (Fin m) R, SymplecticGroup.neg_mem (SymplecticGroup.J_mem (Fin m) R)⟩

section
variable {m : ℕ} {R : Type*} [CommRing R]

/-- Unfolding identity for `TauCeti.symplecticJGreen`. -/
theorem symplecticJGreen_def :
    (symplecticJGreen m R : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) R) = -Matrix.J (Fin m) R := rfl

/-- Block form of `TauCeti.symplecticJGreen`: `fromBlocks 0 1 (-1) 0`. -/
@[simp, grind =] theorem coe_symplecticJGreen :
    (symplecticJGreen m R : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) R) =
      Matrix.fromBlocks 0 1 (-1) 0 := by
  rw [symplecticJGreen_def, Matrix.J, Matrix.fromBlocks_neg, neg_zero, neg_neg]

/-- `TauCeti.symplecticJGreen` squares to `-1`. -/
@[simp] theorem symplecticJGreen_sq : (symplecticJGreen m R) * (symplecticJGreen m R) =
    ⟨-1, SymplecticGroup.neg_mem (one_mem _)⟩ := Subtype.ext <| by
  change (-Matrix.J (Fin m) R) * (-Matrix.J (Fin m) R) = -1
  rw [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.J_squared]

/-- Inverse of `TauCeti.symplecticJGreen` in `Matrix.symplecticGroup` is `Matrix.J`. -/
@[simp] theorem symplecticJGreen_inv : (symplecticJGreen m R)⁻¹ = SymplecticGroup.symJ (Fin m) R :=
  inv_eq_of_mul_eq_one_right (Subtype.ext <| Matrix.neg_J_mul_J (Fin m) R)

/-- Action of `TauCeti.symplecticJGreen` on a block vector `Sum.elim u v`. -/
theorem symplecticJGreen_mulVec (u v : Fin m → R) :
    (symplecticJGreen m R : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) R) *ᵥ Sum.elim u v =
      Sum.elim v (-u) := by
  rw [coe_symplecticJGreen, Matrix.fromBlocks_mulVec]; simp [Matrix.neg_mulVec, Matrix.one_mulVec]

/-- Standard alternating pairing `ω(w₁, w₂) = w₁ ⬝ᵥ (symplecticJGreen m R *ᵥ w₂)`. -/
@[expose] def symplecticFormGreen (w₁ w₂ : Fin m ⊕ Fin m → R) : R :=
  w₁ ⬝ᵥ ((symplecticJGreen m R : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) R) *ᵥ w₂)

/-- Explicit formula for `TauCeti.symplecticFormGreen` on `Sum.elim`. -/
@[simp, grind =] theorem symplecticFormGreen_sumElim (u₁ v₁ u₂ v₂ : Fin m → R) :
    symplecticFormGreen (Sum.elim u₁ v₁) (Sum.elim u₂ v₂) = u₁ ⬝ᵥ v₂ - v₁ ⬝ᵥ u₂ := by
  rw [symplecticFormGreen, symplecticJGreen_mulVec]
  simp [dotProduct, Fintype.sum_sum_type, sub_eq_add_neg]

/-- Every element of `Matrix.symplecticGroup (Fin m) R` preserves `TauCeti.symplecticFormGreen`. -/
@[simp] theorem symplecticFormGreen_mulVec (g : Matrix.symplecticGroup (Fin m) R)
    (w₁ w₂ : Fin m ⊕ Fin m → R) :
    symplecticFormGreen ((g : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) R) *ᵥ w₁)
        ((g : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) R) *ᵥ w₂) = symplecticFormGreen w₁ w₂ := by
  have h := stdSymplecticBilinForm_stdSymplecticRep R m g w₁ w₂
  simp only [stdSymplecticBilinForm_apply, ← Matrix.mulVec_mulVec] at h
  simp only [symplecticFormGreen, symplecticJGreen_def, Matrix.neg_mulVec, dotProduct_neg]
  exact congrArg Neg.neg h

/-- Block-diagonal symplectic matrix `s(E) = [[E, 0], [0, E⁻ᵀ]]` for `E : GL (Fin m) R`. -/
@[expose] def symplecticBlockDiag (E : GL (Fin m) R) : Matrix.symplecticGroup (Fin m) R :=
  ⟨Matrix.fromBlocks (E : Matrix (Fin m) (Fin m) R) 0 0 ((E⁻¹ : GL (Fin m) R) : Matrix _ _ R)ᵀ,
    SymplecticGroup.fromBlocks_diagonal_mem <| by
      rw [← Matrix.transpose_mul]
      change (((E⁻¹ * E : GL (Fin m) R) : Matrix (Fin m) (Fin m) R))ᵀ = 1
      rw [inv_mul_cancel, Units.val_one, Matrix.transpose_one]⟩

/-- Unfolding identity for `TauCeti.symplecticBlockDiag`. -/
@[simp, grind =] theorem coe_symplecticBlockDiag (E : GL (Fin m) R) :
    (symplecticBlockDiag E : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) R) = Matrix.fromBlocks
      (E : Matrix (Fin m) (Fin m) R) 0 0 ((E⁻¹ : GL (Fin m) R) : Matrix _ _ R)ᵀ := rfl

/-- `TauCeti.symplecticBlockDiag` is a group homomorphism `GL (Fin m) R →* symplecticGroup`. -/
theorem symplecticBlockDiag_mul (E₁ E₂ : GL (Fin m) R) :
    symplecticBlockDiag (E₁ * E₂) = symplecticBlockDiag E₁ * symplecticBlockDiag E₂ :=
  Subtype.ext <| by simp [coe_symplecticBlockDiag, Matrix.fromBlocks_multiply, _root_.mul_inv_rev,
    Matrix.transpose_mul]

/-- Lower unitriangular symplectic matrix `l(W) = [[I, 0], [W, I]]` for symmetric `W`. -/
@[expose] def symplecticLowerTransvection (W : Matrix (Fin m) (Fin m) R) (hW : W.IsSymm) :
    Matrix.symplecticGroup (Fin m) R :=
  ⟨Matrix.fromBlocks 1 0 W 1, SymplecticGroup.fromBlocks_lower_mem hW.eq⟩

/-- Unfolding identity for `TauCeti.symplecticLowerTransvection`. -/
@[simp, grind =] theorem coe_symplecticLowerTransvection (W : Matrix (Fin m) (Fin m) R)
    (hW : W.IsSymm) :
    (symplecticLowerTransvection W hW : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) R) =
      Matrix.fromBlocks 1 0 W 1 := rfl

/-- Upper unitriangular symplectic matrix `u(W) = [[I, W], [0, I]]` for symmetric `W`. -/
@[expose] def symplecticUpperTransvection (W : Matrix (Fin m) (Fin m) R) (hW : W.IsSymm) :
    Matrix.symplecticGroup (Fin m) R :=
  ⟨Matrix.fromBlocks 1 W 0 1, SymplecticGroup.fromBlocks_upper_mem hW.eq⟩

/-- Unfolding identity for `TauCeti.symplecticUpperTransvection`. -/
@[simp, grind =] theorem coe_symplecticUpperTransvection (W : Matrix (Fin m) (Fin m) R)
    (hW : W.IsSymm) :
    (symplecticUpperTransvection W hW : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) R) =
      Matrix.fromBlocks 1 W 0 1 := rfl

/-- Conjugation relation `u(W) = J_Green⁻¹ * l(-W) * J_Green`. -/
theorem symplecticUpperTransvection_eq_conj_lower (W : Matrix (Fin m) (Fin m) R) (hW : W.IsSymm) :
    symplecticUpperTransvection W hW = (symplecticJGreen m R)⁻¹ *
      symplecticLowerTransvection (-W) hW.neg * symplecticJGreen m R := Subtype.ext <| by
  simp [Submonoid.coe_mul, Matrix.J, Matrix.fromBlocks_multiply]
end

/-- Diagonal block scaling matrix `diag(I, r • I)` inducing `symplecticDilate`. -/
@[expose] def dilateDiag (m : ℕ) (R : Type*) [CommRing R] (r : Rˣ) :
    Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) R :=
  Matrix.fromBlocks 1 0 0 ((r : R) • (1 : Matrix (Fin m) (Fin m) R))

section
variable {m : ℕ} {R : Type*} [CommRing R]

private theorem dilateDiag_mul_inv (r : Rˣ) : dilateDiag m R r * dilateDiag m R r⁻¹ = 1 := by
  simp [dilateDiag, Matrix.fromBlocks_multiply, smul_smul, Matrix.fromBlocks_one]

/-- Conjugation by `TauCeti.dilateDiag m R r` preserves membership in
`Matrix.symplecticGroup (Fin m) R`. -/
theorem dilateDiag_conj_mem (r : Rˣ) {g : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) R}
    (hg : g ∈ Matrix.symplecticGroup (Fin m) R) :
    dilateDiag m R r * g * dilateDiag m R r⁻¹ ∈ Matrix.symplecticGroup (Fin m) R := by
  rw [SymplecticGroup.mem_iff'] at hg ⊢
  have hdt (s : Rˣ) : (dilateDiag m R s)ᵀ = dilateDiag m R s := by
    simp [dilateDiag, Matrix.fromBlocks_transpose, Matrix.transpose_smul]
  have hJ (s : Rˣ) : dilateDiag m R s * Matrix.J (Fin m) R * dilateDiag m R s =
      (s : R) • Matrix.J (Fin m) R := by
    simp [dilateDiag, Matrix.J, Matrix.fromBlocks_multiply, Matrix.fromBlocks_smul]
  have hJ' (s : Rˣ) (A : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) R) :
      dilateDiag m R s * (Matrix.J (Fin m) R * (dilateDiag m R s * A)) =
        (s : R) • (Matrix.J (Fin m) R * A) := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hJ s, Matrix.smul_mul]
  calc (dilateDiag m R r * g * dilateDiag m R r⁻¹)ᵀ * Matrix.J (Fin m) R *
        (dilateDiag m R r * g * dilateDiag m R r⁻¹)
      = (r : R) • (dilateDiag m R r⁻¹ * (gᵀ * Matrix.J (Fin m) R * g) * dilateDiag m R r⁻¹) := by
          simp only [Matrix.transpose_mul, hdt, Matrix.mul_assoc, hJ' r, Matrix.mul_smul]
    _ = Matrix.J (Fin m) R := by rw [hg, hJ r⁻¹, smul_smul, Units.mul_inv, one_smul]

/-- Dilation automorphism of `Matrix.symplecticGroup (Fin m) R` indexed by `r : Rˣ`. -/
@[expose] def symplecticDilate (r : Rˣ) :
    Matrix.symplecticGroup (Fin m) R ≃* Matrix.symplecticGroup (Fin m) R where
  toFun g := ⟨dilateDiag m R r * (g : Matrix _ _ R) * dilateDiag m R r⁻¹, dilateDiag_conj_mem r g.2⟩
  invFun g :=
    ⟨dilateDiag m R r⁻¹ * (g : Matrix _ _ R) * dilateDiag m R r, dilateDiag_conj_mem r⁻¹ g.2⟩
  left_inv g := Subtype.ext <| by
    have h1 : dilateDiag m R r⁻¹ * dilateDiag m R r = 1 := by simpa using dilateDiag_mul_inv r⁻¹
    dsimp; simp only [Matrix.mul_assoc]
    rw [h1, Matrix.mul_one, ← Matrix.mul_assoc, h1, Matrix.one_mul]
  right_inv g := Subtype.ext <| by
    have h2 := dilateDiag_mul_inv (m := m) r; dsimp; simp only [Matrix.mul_assoc]
    rw [h2, Matrix.mul_one, ← Matrix.mul_assoc, h2, Matrix.one_mul]
  map_mul' g h := Subtype.ext <| by
    have h1 : dilateDiag m R r⁻¹ * dilateDiag m R r = 1 := by simpa using dilateDiag_mul_inv r⁻¹
    dsimp; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (dilateDiag m R r⁻¹) (dilateDiag m R r), h1, Matrix.one_mul]

/-- Block-matrix formula for `TauCeti.symplecticDilate`. -/
@[simp] theorem coe_symplecticDilate (r : Rˣ) (g : Matrix.symplecticGroup (Fin m) R) :
    (symplecticDilate r g : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) R) =
      Matrix.fromBlocks (g : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) R).toBlocks₁₁
        (((r⁻¹ : Rˣ) : R) • (g : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) R).toBlocks₁₂)
        ((r : R) • (g : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) R).toBlocks₂₁)
        (g : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) R).toBlocks₂₂ := by
  change dilateDiag m R r * (g : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) R) * dilateDiag m R r⁻¹ = _
  nth_rw 1 [← Matrix.fromBlocks_toBlocks (g : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) R)]
  simp [dilateDiag, Matrix.fromBlocks_multiply, smul_smul]

/-- Dilation preserves block-diagonal symplectic matrices `s(E)`. -/
@[simp, grind =] theorem symplecticDilate_symplecticBlockDiag (r : Rˣ) (E : GL (Fin m) R) :
    symplecticDilate r (symplecticBlockDiag E) = symplecticBlockDiag E := Subtype.ext <| by
  ext (i | i) (j | j) <;> simp

/-- Dilation of `J_Green` by `r`: `(J_Green)^{(r)} = s(r⁻¹ • I) * J_Green`. -/
@[simp, grind =] theorem symplecticDilate_symplecticJGreen (r : Rˣ) :
    symplecticDilate r (symplecticJGreen m R) =
      symplecticBlockDiag (r⁻¹ • (1 : GL (Fin m) R)) * symplecticJGreen m R := Subtype.ext <| by
  ext (i | i) (j | j) <;>
    simp [Units.smul_def, Matrix.smul_one_eq_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
  split_ifs <;> simp

/-- Dilation of `l(W)` by `r`: `l(W)^{(r)} = l(r • W)`. -/
@[simp, grind =] theorem symplecticDilate_symplecticLowerTransvection (r : Rˣ)
    (W : Matrix (Fin m) (Fin m) R) (hW : W.IsSymm) :
    symplecticDilate r (symplecticLowerTransvection W hW) = symplecticLowerTransvection
      ((r : R) • W) (by rw [Matrix.IsSymm, Matrix.transpose_smul, hW.eq]) := Subtype.ext <| by
  ext (i | i) (j | j) <;> simp

/-- Dilation of `u(W)` by `r`: `u(W)^{(r)} = u(r⁻¹ • W)`. -/
@[simp, grind =] theorem symplecticDilate_symplecticUpperTransvection (r : Rˣ)
    (W : Matrix (Fin m) (Fin m) R) (hW : W.IsSymm) :
    symplecticDilate r (symplecticUpperTransvection W hW) = symplecticUpperTransvection
      (((r⁻¹ : Rˣ) : R) • W) (by rw [Matrix.IsSymm, Matrix.transpose_smul, hW.eq]) :=
  Subtype.ext <| by ext (i | i) (j | j) <;> simp

/-- Group homomorphism on `Matrix.symplecticGroup` induced entrywise by a ring homomorphism. -/
@[expose] def symplecticMapRingHom {S : Type*} [CommRing S] (f : R →+* S) :
    Matrix.symplecticGroup (Fin m) R →* Matrix.symplecticGroup (Fin m) S where
  toFun g := ⟨(g : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) R).map f, SymplecticGroup.map_mem g.2 f⟩
  map_one' := Subtype.ext <| by simp [Matrix.map_one]
  map_mul' g h := Subtype.ext <| by simp [Matrix.map_mul]

/-- Entrywise evaluation of `TauCeti.symplecticMapRingHom`. -/
@[simp, grind =] theorem coe_symplecticMapRingHom {S : Type*} [CommRing S] (f : R →+* S)
    (g : Matrix.symplecticGroup (Fin m) R) :
    (symplecticMapRingHom f g : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) S) =
      (g : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) R).map f := rfl
end
end SymplecticBlocks

/-! ### Finite `ℓ²` normalized inner product bridge and `ZMod.stdAddChar` helpers -/

section InnerProductBridge

/-- Exact bridge between Mathlib's `EuclideanSpace ℂ α` inner product and the normalized
expectation inner product `(|α|⁻¹ ∑ x, f₁ x * star (f₂ x))`. -/
theorem inner_eq_expectation_bridge {α : Type*} [Fintype α] [Nonempty α]
    (f₁ f₂ : EuclideanSpace ℂ α) : star ⟪f₁, f₂⟫_ℂ =
      (Fintype.card α : ℂ) * ((Fintype.card α : ℂ)⁻¹ * ∑ x : α, f₁ x * star (f₂ x)) := by
  have hcard : (Fintype.card α : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [← mul_assoc, mul_inv_cancel₀ hcard, one_mul, PiLp.inner_apply, ← starRingEnd_apply, map_sum]
  exact Finset.sum_congr rfl fun x _ ↦ by simp [mul_comm]

/-- A linear endomorphism of `EuclideanSpace ℂ α` is an isometry iff it preserves the
normalized expectation inner product. -/
theorem unitary_iff_expectation_inner {α : Type*} [Fintype α] [Nonempty α]
    (U : EuclideanSpace ℂ α →ₗ[ℂ] EuclideanSpace ℂ α) :
    (∀ f₁ f₂ : EuclideanSpace ℂ α, ⟪U f₁, U f₂⟫_ℂ = ⟪f₁, f₂⟫_ℂ) ↔
      (∀ f₁ f₂ : EuclideanSpace ℂ α,
        (Fintype.card α : ℂ)⁻¹ * ∑ x : α, U f₁ x * star (U f₂ x) =
          (Fintype.card α : ℂ)⁻¹ * ∑ x : α, f₁ x * star (f₂ x)) := by
  have hcard : (Fintype.card α : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  refine ⟨fun hU f₁ f₂ ↦ mul_left_cancel₀ hcard ?_, fun hE f₁ f₂ ↦ star_injective ?_⟩
  · have h := congrArg star (hU f₁ f₂)
    rwa [inner_eq_expectation_bridge, inner_eq_expectation_bridge] at h
  · have h := congrArg ((Fintype.card α : ℂ) * ·) (hE f₁ f₂)
    rwa [← inner_eq_expectation_bridge, ← inner_eq_expectation_bridge] at h

private lemma norm_stdAddChar {q : ℕ} [NeZero q] (t : ZMod q) : ‖ZMod.stdAddChar t‖ = 1 := by
  rw [ZMod.stdAddChar_apply]; exact Circle.norm_coe _

/-- Complex conjugate of `ZMod.stdAddChar t` is `ZMod.stdAddChar (-t)`. -/
@[simp] theorem star_stdAddChar {q : ℕ} [NeZero q] (t : ZMod q) :
    star (ZMod.stdAddChar t) = ZMod.stdAddChar (-t) := by
  rw [ZMod.stdAddChar_apply, ZMod.stdAddChar_apply, ← starRingEnd_apply, ← Circle.coe_inv_eq_conj,
    ← AddChar.map_neg_eq_inv]

private lemma star_mul_stdAddChar {q : ℕ} [NeZero q] (t : ZMod q) :
    star (ZMod.stdAddChar t) * ZMod.stdAddChar t = 1 := by
  rw [star_stdAddChar, ← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one]

/-- Package an inner-product-preserving linear endomorphism on `EuclideanSpace ℂ α` as an
element of `unitary (EuclideanSpace ℂ α →L[ℂ] EuclideanSpace ℂ α)`. -/
@[expose] noncomputable def unitaryOfInnerPres {α : Type*} [Fintype α]
    (T : EuclideanSpace ℂ α →ₗ[ℂ] EuclideanSpace ℂ α)
    (hT : ∀ f₁ f₂ : EuclideanSpace ℂ α, ⟪T f₁, T f₂⟫_ℂ = ⟪f₁, f₂⟫_ℂ) :
    unitary (EuclideanSpace ℂ α →L[ℂ] EuclideanSpace ℂ α) :=
  let hnorm : ∀ f, ‖T f‖ = ‖f‖ := (LinearMap.norm_map_iff_inner_map_map T).mpr hT
  let hinj : Function.Injective T := fun x y hxy ↦ by
    rw [← sub_eq_zero, ← norm_eq_zero, ← hnorm (x - y), map_sub, hxy, sub_self, norm_zero]
  Unitary.linearIsometryEquiv.symm
    { LinearEquiv.ofBijective T ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩ with
      norm_map' := hnorm }

/-- Unfolding evaluation of `TauCeti.unitaryOfInnerPres`. -/
@[simp] theorem coe_unitaryOfInnerPres_apply {α : Type*} [Fintype α]
    (T : EuclideanSpace ℂ α →ₗ[ℂ] EuclideanSpace ℂ α)
    (hT : ∀ f₁ f₂ : EuclideanSpace ℂ α, ⟪T f₁, T f₂⟫_ℂ = ⟪f₁, f₂⟫_ℂ)
    (f : EuclideanSpace ℂ α) :
    (unitaryOfInnerPres T hT : EuclideanSpace ℂ α →L[ℂ] EuclideanSpace ℂ α) f = T f := rfl

private theorem inner_mul_unitChar {α β : Type*} [Fintype α] [Fintype β]
    {q : ℕ} [NeZero q] (ϕ : α → ZMod q) (σ : α ≃ β) (f₁ f₂ : EuclideanSpace ℂ β) :
    ⟪WithLp.toLp 2 (fun x : α ↦ (ZMod.stdAddChar (ϕ x) : ℂ) * f₁ (σ x)),
      WithLp.toLp 2 (fun x : α ↦ (ZMod.stdAddChar (ϕ x) : ℂ) * f₂ (σ x))⟫_ℂ = ⟪f₁, f₂⟫_ℂ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, map_mul, starRingEnd_apply]
  refine (Finset.sum_congr rfl fun x _ ↦ ?_).trans (Equiv.sum_comp σ fun y ↦ f₂ y * star (f₁ y))
  rw [mul_mul_mul_comm, mul_comm (ZMod.stdAddChar (ϕ x) : ℂ), star_mul_stdAddChar, one_mul]

end InnerProductBridge

private abbrev ES (α : Type*) := EuclideanSpace ℂ α

private abbrev Op (α : Type*) := ES α →L[ℂ] ES α

private abbrev LM (α : Type*) := ES α →ₗ[ℂ] ES α

private noncomputable abbrev UE (α : Type*) [Fintype α] := unitary (Op α)

private abbrev Vp (p m : ℕ) := Fin m → ZMod p

private abbrev V2p (p m : ℕ) := Fin m ⊕ Fin m → ZMod p

private abbrev Ep (p m : ℕ) := ES (Vp p m)

private abbrev Sp (m : ℕ) (R : Type*) [CommRing R] := Matrix.symplecticGroup (Fin m) R

private abbrev M2 (m : ℕ) (R : Type*) := Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) R

/-! ### Mod-`p` Weil representation via Schrödinger operators and parity determinant splitting -/

section ModPWeil

private theorem two_ne_zero_zmod {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) : (2 : ZMod p) ≠ 0 :=
  fun h2 ↦ hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp
    ((ZMod.natCast_eq_zero_iff 2 p).mp h2))

private noncomputable def uLM {α : Type*} [Fintype α] (U : UE α) : LM α := (U : Op α).toLinearMap

@[simp] private theorem uLM_apply {α : Type*} [Fintype α] (U : UE α) (f : ES α) :
    uLM U f = (U : Op α) f := rfl

@[simp] private theorem uLM_mul {α : Type*} [Fintype α] (U₁ U₂ : UE α) :
    uLM (U₁ * U₂) = uLM U₁ ∘ₗ uLM U₂ := rfl

@[simp] private theorem uLM_one {α : Type*} [Fintype α] : uLM (1 : UE α) = LinearMap.id := rfl

/-- Linear Schrödinger operator `π₀(u, v)` on `EuclideanSpace ℂ (Fin m → ZMod p)`:
`(π₀(u, v) f)(x) = e_p(v ⬝ᵥ x + 2⁻¹ * (u ⬝ᵥ v)) * f(x + u)`. -/
@[expose] noncomputable def schrodingerLM (p m : ℕ) [Fact p.Prime] (w : Fin m ⊕ Fin m → ZMod p) :
    EuclideanSpace ℂ (Fin m → ZMod p) →ₗ[ℂ] EuclideanSpace ℂ (Fin m → ZMod p) where
  toFun f := WithLp.toLp 2 fun x ↦
    ZMod.stdAddChar ((w ∘ Sum.inr) ⬝ᵥ x + (2 : ZMod p)⁻¹ * ((w ∘ Sum.inl) ⬝ᵥ (w ∘ Sum.inr))) *
      f (x + w ∘ Sum.inl)
  map_add' _ _ := by ext x; simp [mul_add]
  map_smul' _ _ := by ext x; simp [mul_left_comm]

private noncomputable def parityLM (p m : ℕ) [Fact p.Prime] : Ep p m →ₗ[ℂ] Ep p m where
  toFun f := WithLp.toLp 2 fun x ↦ f (-x); map_add' _ _ := rfl; map_smul' _ _ := rfl

private noncomputable def evenSubmodule (p m : ℕ) [Fact p.Prime] : Submodule ℂ (Ep p m) :=
  LinearMap.ker (parityLM p m - LinearMap.id)

private noncomputable def oddSubmodule (p m : ℕ) [Fact p.Prime] : Submodule ℂ (Ep p m) :=
  LinearMap.ker (parityLM p m + LinearMap.id)

private noncomputable def intertwinerIdAvg (p m : ℕ) [Fact p.Prime] (g : Sp m (ZMod p)) :
    LM (Vp p m) :=
  ∑ w : V2p p m, schrodingerLM p m ((g : Matrix _ _ _) *ᵥ w) ∘ₗ schrodingerLM p m (-w)

section
variable {p : ℕ} [Fact p.Prime] {m : ℕ}

/-- Evaluation formula for `TauCeti.schrodingerLM`. -/
@[simp, grind =] theorem schrodingerLM_apply (w : Fin m ⊕ Fin m → ZMod p)
    (f : EuclideanSpace ℂ (Fin m → ZMod p)) (x : Fin m → ZMod p) :
    schrodingerLM p m w f x =
      ZMod.stdAddChar ((w ∘ Sum.inr) ⬝ᵥ x + (2 : ZMod p)⁻¹ * ((w ∘ Sum.inl) ⬝ᵥ (w ∘ Sum.inr))) *
        f (x + w ∘ Sum.inl) := rfl

private theorem schrodingerLM_zero : schrodingerLM p m 0 = LinearMap.id := by ext f x; simp

private theorem symplecticFormGreen_comp_eq (w₁ w₂ : V2p p m) : symplecticFormGreen w₁ w₂ =
    (w₁ ∘ Sum.inl) ⬝ᵥ (w₂ ∘ Sum.inr) - (w₁ ∘ Sum.inr) ⬝ᵥ (w₂ ∘ Sum.inl) := by
  have hw (w : V2p p m) : w = Sum.elim (w ∘ Sum.inl) (w ∘ Sum.inr) := by ext (i | i) <;> rfl
  conv_lhs => rw [hw w₁, hw w₂, symplecticFormGreen_sumElim]

private theorem symplecticFormGreen_neg_self (w : V2p p m) : symplecticFormGreen w (-w) = 0 := by
  rw [symplecticFormGreen_comp_eq]; simp [dotProduct, mul_comm]

private theorem schrodingerLM_comp (hp : p ≠ 2) (w₁ w₂ : V2p p m) :
    schrodingerLM p m w₁ ∘ₗ schrodingerLM p m w₂ =
      (ZMod.stdAddChar ((2 : ZMod p)⁻¹ * symplecticFormGreen w₁ w₂) : ℂ) •
        schrodingerLM p m (w₁ + w₂) := by
  have h2 := two_ne_zero_zmod hp; ext f x
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, PiLp.smul_apply, smul_eq_mul,
    schrodingerLM_apply]
  rw [← mul_assoc, ← mul_assoc, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul,
    show x + w₁ ∘ Sum.inl + w₂ ∘ Sum.inl = x + (w₁ + w₂) ∘ Sum.inl from by ext i; simp [add_assoc]]
  have hL : (w₁ + w₂) ∘ Sum.inl = w₁ ∘ Sum.inl + w₂ ∘ Sum.inl := rfl
  have hR : (w₁ + w₂) ∘ Sum.inr = w₁ ∘ Sum.inr + w₂ ∘ Sum.inr := rfl
  congr 2; rw [symplecticFormGreen_comp_eq, hL, hR]; simp only [dotProduct_add, add_dotProduct]
  rw [dotProduct_comm (w₂ ∘ Sum.inr) (w₁ ∘ Sum.inl), dotProduct_comm (w₂ ∘ Sum.inl) (w₁ ∘ Sum.inr)]
  field_simp [h2]; ring

/-- The linear Schrödinger operator `TauCeti.schrodingerLM` preserves the inner product on
`EuclideanSpace ℂ (Fin m → ZMod p)`. -/
theorem schrodingerLM_inner (w : Fin m ⊕ Fin m → ZMod p)
    (f₁ f₂ : EuclideanSpace ℂ (Fin m → ZMod p)) :
    ⟪schrodingerLM p m w f₁, schrodingerLM p m w f₂⟫_ℂ = ⟪f₁, f₂⟫_ℂ :=
  inner_mul_unitChar (fun x ↦ (w ∘ Sum.inr) ⬝ᵥ x + (2 : ZMod p)⁻¹ * ((w ∘ Sum.inl) ⬝ᵥ
    (w ∘ Sum.inr))) (Equiv.addRight (w ∘ Sum.inl)) f₁ f₂
end

/-- Unitary Schrödinger operator `π₀(w)` in
`unitary (EuclideanSpace ℂ (Fin m → ZMod p) →L[ℂ] EuclideanSpace ℂ (Fin m → ZMod p))`. -/
@[expose] noncomputable def schrodingerOp (p m : ℕ) [Fact p.Prime] (w : Fin m ⊕ Fin m → ZMod p) :
    unitary (EuclideanSpace ℂ (Fin m → ZMod p) →L[ℂ] EuclideanSpace ℂ (Fin m → ZMod p)) :=
  unitaryOfInnerPres (schrodingerLM p m w) (schrodingerLM_inner w)

section
variable {p : ℕ} [Fact p.Prime] {m : ℕ}

/-- Unfolding evaluation for `TauCeti.schrodingerOp`. -/
@[simp, grind =] theorem coe_schrodingerOp_apply (w : Fin m ⊕ Fin m → ZMod p)
    (f : EuclideanSpace ℂ (Fin m → ZMod p)) :
    (schrodingerOp p m w : EuclideanSpace ℂ (Fin m → ZMod p) →L[ℂ] _) f =
      schrodingerLM p m w f := rfl

private theorem adjoint_schrodingerLM (hp : p ≠ 2) (w : V2p p m) :
    LinearMap.adjoint (schrodingerLM p m w) = schrodingerLM p m (-w) := by
  refine ((LinearMap.eq_adjoint_iff _ _).mpr fun f₁ f₂ ↦ ?_).symm
  have hcomp : schrodingerLM p m (-w) ∘ₗ schrodingerLM p m w = LinearMap.id := by
    rw [schrodingerLM_comp hp (-w) w, show symplecticFormGreen (-w) w = 0 by
        simpa using symplecticFormGreen_neg_self (-w),
      mul_zero, AddChar.map_zero_eq_one, one_smul, neg_add_cancel, schrodingerLM_zero]
  nth_rw 1 [← LinearMap.id_apply (R := ℂ) f₂, ← hcomp]
  rw [LinearMap.comp_apply, schrodingerLM_inner]

private theorem sum_stdAddChar_dotProduct_eq_zero {v : Vp p m} (hv : v ≠ 0) :
    ∑ x : Vp p m, (ZMod.stdAddChar (v ⬝ᵥ x) : ℂ) = 0 := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv; let x₀ : Vp p m := Pi.single i₀ (v i₀)⁻¹
  have hdot : v ⬝ᵥ x₀ = 1 := by
    rw [dotProduct]; simp [x₀, Pi.single_apply, Finset.sum_ite_eq', mul_inv_cancel₀ hi₀]
  set S : ℂ := ∑ x : Vp p m, (ZMod.stdAddChar (v ⬝ᵥ x) : ℂ)
  have hS : ZMod.stdAddChar (1 : ZMod p) * S = S := calc
    ZMod.stdAddChar (1 : ZMod p) * S
      = ∑ x, ZMod.stdAddChar (v ⬝ᵥ x₀) * ZMod.stdAddChar (v ⬝ᵥ x) := by rw [hdot, Finset.mul_sum]
    _ = ∑ x, ZMod.stdAddChar (v ⬝ᵥ (x + x₀)) := Finset.sum_congr rfl fun x _ ↦ by
        rw [← AddChar.map_add_eq_mul, dotProduct_add, add_comm (v ⬝ᵥ x₀)]
    _ = S := Equiv.sum_comp (Equiv.addRight x₀) fun y ↦ (ZMod.stdAddChar (v ⬝ᵥ y) : ℂ)
  have h1 : ZMod.stdAddChar (1 : ZMod p) ≠ 1 := fun h ↦ one_ne_zero
    (ZMod.injective_stdAddChar (h.trans (ZMod.stdAddChar (N := p)).map_zero_eq_one.symm))
  exact (mul_eq_zero.mp (by linear_combination hS :
    (ZMod.stdAddChar (1 : ZMod p) - 1) * S = 0)).resolve_left (sub_ne_zero.mpr h1)

private theorem trace_schrodingerLM (w : V2p p m) :
    LinearMap.trace ℂ (Ep p m) (schrodingerLM p m w) =
      if w = 0 then (Fintype.card (Vp p m) : ℂ) else 0 := by
  classical
  let b := (EuclideanSpace.basisFun (Vp p m) ℂ).toBasis
  rw [LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace]
  have hdiag (x : Vp p m) : (LinearMap.toMatrix b b (schrodingerLM p m w)).diag x =
      if w ∘ Sum.inl = 0 then (ZMod.stdAddChar ((w ∘ Sum.inr) ⬝ᵥ x) : ℂ) else 0 := by
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
    change (EuclideanSpace.basisFun _ ℂ).repr
      (schrodingerLM p m w (EuclideanSpace.basisFun _ ℂ x)) x = _
    rw [EuclideanSpace.basisFun_repr, schrodingerLM_apply, EuclideanSpace.basisFun_apply,
      PiLp.single_apply]; by_cases hu : w ∘ Sum.inl = 0 <;> simp [hu]
  simp_rw [hdiag]; by_cases hw : w = 0
  · simp [hw, zero_dotProduct]
  · by_cases hu : w ∘ Sum.inl = 0
    · simpa [hw, hu] using (sum_stdAddChar_dotProduct_eq_zero
        fun h ↦ hw (by ext (i | i) <;> [exact congrFun hu i; exact congrFun h i]))
    · simp [hw, hu]

private theorem trace_adjoint_schrodingerLM_comp (hp : p ≠ 2) (w₁ w₂ : V2p p m) :
    LinearMap.trace ℂ (Ep p m) (LinearMap.adjoint (schrodingerLM p m w₁) ∘ₗ schrodingerLM p m w₂) =
      if w₁ = w₂ then (Fintype.card (Vp p m) : ℂ) else 0 := by
  rw [adjoint_schrodingerLM hp w₁, schrodingerLM_comp hp (-w₁) w₂, map_smul, trace_schrodingerLM]
  by_cases h : w₁ = w₂
  · subst h
    simp [show symplecticFormGreen (-w₁) w₁ = 0 by simpa using symplecticFormGreen_neg_self (-w₁)]
  · simp [h, show -w₁ + w₂ ≠ 0 from fun heq ↦ h (neg_injective (eq_neg_of_add_eq_zero_left heq))]

private theorem eq_smul_id_of_commute_schrodingerLM (hp : p ≠ 2) (T : LM (Vp p m))
    (hT : ∀ w, T ∘ₗ schrodingerLM p m w = schrodingerLM p m w ∘ₗ T) :
    ∃ c : ℂ, T = c • LinearMap.id := by
  have hN : (Fintype.card (Vp p m) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have h1_ne : ZMod.stdAddChar (1 : ZMod p) ≠ 1 := fun h ↦ one_ne_zero
    (ZMod.injective_stdAddChar (h.trans (ZMod.stdAddChar (N := p)).map_zero_eq_one.symm))
  have hli : LinearIndependent ℂ (schrodingerLM p m) := by
    rw [linearIndependent_iff']; intro s c hc w hw
    have htr := congrArg (LinearMap.trace ℂ (Ep p m)) (show LinearMap.adjoint (schrodingerLM p m w)
        ∘ₗ (∑ i ∈ s, c i • schrodingerLM p m i) = ∑ i ∈ s, c i • (LinearMap.adjoint
          (schrodingerLM p m w) ∘ₗ schrodingerLM p m i) by
        ext v; simp [LinearMap.sum_apply, map_sum])
    rw [hc, LinearMap.comp_zero, map_zero, map_sum] at htr
    simp only [map_smul, trace_adjoint_schrodingerLM_comp hp, smul_eq_mul, mul_ite, mul_zero,
      Finset.sum_ite_eq, hw, ite_true] at htr; exact (mul_eq_zero.mp htr.symm).resolve_right hN
  have hfin : Fintype.card (V2p p m) = Module.finrank ℂ (LM (Vp p m)) := by
    rw [Module.finrank_linearMap, finrank_euclideanSpace, Fintype.card_fun, Fintype.card_fun,
      Fintype.card_sum, ZMod.card, pow_add]
  let c₀ : ℂ := (Fintype.card (Vp p m) : ℂ)⁻¹ * LinearMap.trace ℂ (Ep p m) T
  have htr_zero (w₀ : V2p p m) : LinearMap.trace ℂ (Ep p m)
      (LinearMap.adjoint (schrodingerLM p m w₀) ∘ₗ (T - c₀ • LinearMap.id)) = 0 := by
    rw [adjoint_schrodingerLM hp, LinearMap.comp_sub, map_sub, LinearMap.comp_smul,
      LinearMap.comp_id, map_smul, trace_schrodingerLM]
    by_cases hw₀ : w₀ = 0
    · subst hw₀; simp [c₀, schrodingerLM_zero, ZMod.card, mul_right_comm]
    · let Jm : M2 m (ZMod p) := symplecticJGreen m (ZMod p)
      let Jmi : M2 m (ZMod p) := ((symplecticJGreen m (ZMod p))⁻¹ : Sp m (ZMod p))
      have hJne : Jm *ᵥ w₀ ≠ 0 := fun hz ↦ hw₀ <| by
        have hinv : Jmi * Jm = 1 := by
          simpa [Jmi, Jm] using congrArg Subtype.val (inv_mul_cancel (symplecticJGreen m (ZMod p)))
        simpa [Matrix.mulVec_mulVec, hinv] using congrArg (Jmi *ᵥ ·) hz
      obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hJne
      let w : V2p p m := Pi.single j₀ ((Jm *ᵥ w₀) j₀)⁻¹
      have hfw : symplecticFormGreen w w₀ = 1 := by
        rw [symplecticFormGreen, dotProduct]
        simpa [w, Jm, Pi.single_apply, Finset.sum_ite_eq'] using inv_mul_cancel₀ hj₀
      have hTw : schrodingerLM p m w ∘ₗ T ∘ₗ schrodingerLM p m (-w) = T := by
        rw [← LinearMap.comp_assoc, ← hT w, LinearMap.comp_assoc, schrodingerLM_comp hp w (-w),
          symplecticFormGreen_neg_self]; simp [schrodingerLM_zero]
      have hconj : schrodingerLM p m (-w) ∘ₗ schrodingerLM p m (-w₀) ∘ₗ schrodingerLM p m w =
          (ZMod.stdAddChar (symplecticFormGreen w w₀) : ℂ) • schrodingerLM p m (-w₀) := by
        rw [schrodingerLM_comp hp (-w₀) w, LinearMap.comp_smul,
          schrodingerLM_comp hp (-w) (-w₀ + w), smul_smul, show -w + (-w₀ + w) = -w₀ by abel]
        have hform : symplecticFormGreen (-w₀) w + symplecticFormGreen (-w) (-w₀ + w) =
            2 * symplecticFormGreen w w₀ := by
          rw [symplecticFormGreen_comp_eq, symplecticFormGreen_comp_eq, symplecticFormGreen_comp_eq]
          simp only [dotProduct, Function.comp_apply, Pi.neg_apply, Pi.add_apply, sub_eq_add_neg,
            ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
          exact Finset.sum_congr rfl fun x _ ↦ by ring
        rw [← AddChar.map_add_eq_mul, ← mul_add, hform, ← mul_assoc,
          inv_mul_cancel₀ (two_ne_zero_zmod hp), one_mul]
      have htr_eq : LinearMap.trace ℂ (Ep p m) (schrodingerLM p m (-w₀) ∘ₗ T) =
          (ZMod.stdAddChar (1 : ZMod p) : ℂ) *
            LinearMap.trace ℂ (Ep p m) (schrodingerLM p m (-w₀) ∘ₗ T) := by
        have hcon : schrodingerLM p m (-w) ∘ₗ (schrodingerLM p m (-w₀) ∘ₗ schrodingerLM p m w) ∘ₗ
            T = (schrodingerLM p m (-w) ∘ₗ schrodingerLM p m (-w₀) ∘ₗ schrodingerLM p m w) ∘ₗ T :=
          by simp only [LinearMap.comp_assoc]
        nth_rw 1 [← hTw]; simp only [← LinearMap.comp_assoc]; rw [LinearMap.trace_comp_comm']
        rw [hcon, hconj, hfw, LinearMap.smul_comp, map_smul, smul_eq_mul]
      have htr_T : LinearMap.trace ℂ (Ep p m) (schrodingerLM p m (-w₀) ∘ₗ T) = 0 :=
        (mul_eq_zero.mp (by linear_combination htr_eq.symm : (ZMod.stdAddChar (1 : ZMod p) - 1) *
          LinearMap.trace ℂ (Ep p m) (schrodingerLM p m (-w₀) ∘ₗ T) = 0)).resolve_left
          (sub_ne_zero.mpr h1_ne)
      simp [neg_ne_zero.mpr hw₀, htr_T]
  obtain ⟨a, ha⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp
    (show T - c₀ • LinearMap.id ∈ Submodule.span ℂ (Set.range (schrodingerLM p m)) by
      rw [hli.span_eq_top_of_card_eq_finrank hfin]; exact Submodule.mem_top)
  have ha0 (w : V2p p m) : a w = 0 := by
    have htr := congrArg (LinearMap.trace ℂ (Ep p m)) (show LinearMap.adjoint (schrodingerLM p m w)
        ∘ₗ (a.sum fun u r ↦ r • schrodingerLM p m u) = a.sum fun u r ↦ r • (LinearMap.adjoint
          (schrodingerLM p m w) ∘ₗ schrodingerLM p m u) by
      simp only [Finsupp.sum]; ext v; simp [LinearMap.sum_apply, map_sum])
    rw [ha, htr_zero w, Finsupp.sum, map_sum] at htr
    simp only [map_smul, trace_adjoint_schrodingerLM_comp hp, smul_eq_mul, mul_ite, mul_zero,
      Finset.sum_ite_eq] at htr
    split_ifs at htr with hw
    · exact (mul_eq_zero.mp htr.symm).resolve_right hN
    · exact Finsupp.notMem_support_iff.mp hw
  exact ⟨c₀, sub_eq_zero.mp (by rw [← ha, show a = 0 from Finsupp.ext ha0, Finsupp.sum_zero_index])⟩

private theorem intertwinerIdAvg_intertwines (hp : p ≠ 2) (g : Sp m (ZMod p)) (w₀ : V2p p m) :
    schrodingerLM p m ((g : Matrix _ _ _) *ᵥ w₀) ∘ₗ intertwinerIdAvg p m g =
      intertwinerIdAvg p m g ∘ₗ schrodingerLM p m w₀ := by
  have hlhs : schrodingerLM p m ((g : Matrix _ _ _) *ᵥ w₀) ∘ₗ intertwinerIdAvg p m g =
      ∑ w : V2p p m, (ZMod.stdAddChar ((2 : ZMod p)⁻¹ * symplecticFormGreen w₀ w) : ℂ) •
        (schrodingerLM p m ((g : Matrix _ _ _) *ᵥ (w₀ + w)) ∘ₗ schrodingerLM p m (-w)) := by
    refine LinearMap.ext fun v ↦ ?_
    simp only [intertwinerIdAvg, LinearMap.comp_apply, LinearMap.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    simpa only [LinearMap.comp_apply, LinearMap.smul_apply, symplecticFormGreen_mulVec,
      ← Matrix.mulVec_add] using LinearMap.congr_fun
        (schrodingerLM_comp hp ((g : Matrix _ _ _) *ᵥ w₀) ((g : Matrix _ _ _) *ᵥ w))
        (schrodingerLM p m (-w) v)
  have hrhs : intertwinerIdAvg p m g ∘ₗ schrodingerLM p m w₀ =
      ∑ w' : V2p p m, (ZMod.stdAddChar ((2 : ZMod p)⁻¹ * symplecticFormGreen (-w') w₀) : ℂ) •
        (schrodingerLM p m ((g : Matrix _ _ _) *ᵥ w') ∘ₗ schrodingerLM p m (-w' + w₀)) := by
    refine LinearMap.ext fun v ↦ ?_
    simp only [intertwinerIdAvg, LinearMap.comp_apply, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun w' _ ↦ ?_
    have hc := LinearMap.congr_fun (schrodingerLM_comp hp (-w') w₀) v
    simp only [LinearMap.comp_apply, LinearMap.smul_apply] at hc; rw [hc, map_smul]; rfl
  rw [hlhs, hrhs]; refine Fintype.sum_equiv (Equiv.addLeft w₀) _ _ fun w ↦ ?_
  have hw : (Equiv.addLeft w₀) w = w₀ + w := rfl
  have h2 : -(Equiv.addLeft w₀ w) + w₀ = -w := by rw [hw]; abel
  have h3 : symplecticFormGreen (-(Equiv.addLeft w₀ w)) w₀ = symplecticFormGreen w₀ w := by
    rw [hw]; simp only [symplecticFormGreen_comp_eq, dotProduct, Function.comp_apply, Pi.neg_apply,
      Pi.add_apply, sub_eq_add_neg, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [show w₀ + w = Equiv.addLeft w₀ w from rfl, h2, h3]

private theorem intertwinerIdAvg_ne_zero (hp : p ≠ 2) (g : Sp m (ZMod p)) :
    intertwinerIdAvg p m g ≠ 0 := by
  let gm : M2 m (ZMod p) := g
  have htr : LinearMap.trace ℂ (Ep p m) (intertwinerIdAvg p m g) =
      ∑ w : V2p p m, if gm *ᵥ w + -w = 0 then (Fintype.card (Vp p m) : ℂ) else 0 := by
    rw [intertwinerIdAvg, map_sum]; refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [schrodingerLM_comp hp (gm *ᵥ w) (-w), map_smul, trace_schrodingerLM]
    by_cases hw : gm *ᵥ w + -w = 0
    · simp [eq_of_add_neg_eq_zero hw, symplecticFormGreen_neg_self]
    · simp [hw]
  have hre (w : V2p p m) : (if gm *ᵥ w + -w = 0 then (Fintype.card (Vp p m) : ℂ) else 0).re =
      if gm *ᵥ w + -w = 0 then (Fintype.card (Vp p m) : ℝ) else 0 := by
    split_ifs <;> [exact Complex.natCast_re _; exact Complex.zero_re]
  have hle : (Fintype.card (Vp p m) : ℝ) ≤
      (LinearMap.trace ℂ (Ep p m) (intertwinerIdAvg p m g)).re := by
    rw [htr, Complex.re_sum]; simp_rw [hre]
    have h0 : gm *ᵥ (0 : V2p p m) + -(0 : V2p p m) = 0 := by simp [Matrix.mulVec_zero]
    simpa [h0] using Finset.single_le_sum (f := fun w : V2p p m ↦
        if gm *ᵥ w + -w = 0 then (Fintype.card (Vp p m) : ℝ) else 0)
      (fun w _ ↦ by split_ifs <;> positivity) (Finset.mem_univ (0 : V2p p m))
  have hpos : (0 : ℝ) < (Fintype.card (Vp p m) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  intro h0; rw [h0, map_zero, Complex.zero_re] at hle; linarith

private theorem exists_unitary_intertwiner (hp : p ≠ 2) (g : Sp m (ZMod p)) :
    ∃ U : UE (Vp p m), ∀ w, uLM U ∘ₗ schrodingerLM p m w =
      schrodingerLM p m ((g : Matrix _ _ _) *ᵥ w) ∘ₗ uLM U := by
  let A := intertwinerIdAvg p m g
  have hA_int (w) : A ∘ₗ schrodingerLM p m w = schrodingerLM p m ((g : Matrix _ _ _) *ᵥ w) ∘ₗ A :=
    (intertwinerIdAvg_intertwines hp g w).symm
  have hAdj_int (w) : LinearMap.adjoint A ∘ₗ schrodingerLM p m ((g : Matrix _ _ _) *ᵥ w) =
      schrodingerLM p m w ∘ₗ LinearMap.adjoint A := by
    have h := congrArg LinearMap.adjoint (hA_int (-w))
    rwa [LinearMap.adjoint_comp, LinearMap.adjoint_comp, adjoint_schrodingerLM hp,
      adjoint_schrodingerLM hp, neg_neg, Matrix.mulVec_neg, neg_neg, eq_comm] at h
  obtain ⟨c, hc⟩ := eq_smul_id_of_commute_schrodingerLM hp (LinearMap.adjoint A ∘ₗ A) fun w ↦ by
    rw [LinearMap.comp_assoc, hA_int w, ← LinearMap.comp_assoc, hAdj_int w, LinearMap.comp_assoc]
  obtain ⟨v, hv⟩ : ∃ v : Ep p m, A v ≠ 0 := by
    by_contra h; push Not at h; exact intertwinerIdAvg_ne_zero hp g (LinearMap.ext h)
  have hv_ne : v ≠ 0 := fun h0 ↦ hv (by simp [h0])
  have hc_real : c = ((‖A v‖ ^ 2 / ‖v‖ ^ 2 : ℝ) : ℂ) := by
    have h1 : ⟪v, (LinearMap.adjoint A ∘ₗ A) v⟫_ℂ = ⟪A v, A v⟫_ℂ := LinearMap.adjoint_inner_right ..
    rw [hc, LinearMap.smul_apply, LinearMap.id_apply, inner_smul_right,
      inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h1
    have hvn : ((‖v‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
      norm_cast; exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hv_ne)
    push_cast at hvn h1 ⊢; exact eq_div_of_mul_eq hvn h1
  have hcr : c.re = ‖A v‖ ^ 2 / ‖v‖ ^ 2 := by rw [hc_real, Complex.ofReal_re]
  have hc_pos : 0 < c.re := hcr ▸ div_pos (pow_pos (norm_pos_iff.mpr hv) 2)
    (pow_pos (norm_pos_iff.mpr hv_ne) 2)
  let r : ℝ := (Real.sqrt c.re)⁻¹
  refine ⟨unitaryOfInnerPres ((r : ℂ) • A) fun f₁ f₂ ↦ ?_, fun w ↦ LinearMap.ext fun f ↦ ?_⟩
  · have hAdj : ⟪A f₁, A f₂⟫_ℂ = c * ⟪f₁, f₂⟫_ℂ := by
      simpa [LinearMap.adjoint_inner_right, inner_smul_right] using
        congrArg (fun T : LM (Vp p m) ↦ ⟪f₁, T f₂⟫_ℂ) hc
    have hsq : r * r * c.re = 1 := by
      rw [← mul_inv, ← Real.sqrt_mul hc_pos.le, Real.sqrt_mul_self hc_pos.le,
        inv_mul_cancel₀ hc_pos.ne']
    rw [LinearMap.smul_apply, LinearMap.smul_apply, inner_smul_left, inner_smul_right, hAdj,
      Complex.conj_ofReal, hc_real, ← hcr]
    calc (r : ℂ) * ((r : ℂ) * ((c.re : ℂ) * ⟪f₁, f₂⟫_ℂ))
        = ((r * r * c.re : ℝ) : ℂ) * ⟪f₁, f₂⟫_ℂ := by push_cast; ring
      _ = ⟪f₁, f₂⟫_ℂ := by rw [hsq, Complex.ofReal_one, one_mul]
  · simp only [LinearMap.comp_apply, uLM_apply, coe_unitaryOfInnerPres_apply,
      LinearMap.smul_apply, map_smul]
    exact congrArg ((r : ℂ) • ·) (LinearMap.congr_fun (hA_int w) f)

private theorem exists_unit_scalar_of_both_intertwine (hp : p ≠ 2) (g : Sp m (ZMod p))
    (U₁ U₂ : UE (Vp p m))
    (h₁ : ∀ w, uLM U₁ ∘ₗ schrodingerLM p m w = schrodingerLM p m ((g : M2 m _) *ᵥ w) ∘ₗ uLM U₁)
    (h₂ : ∀ w, uLM U₂ ∘ₗ schrodingerLM p m w = schrodingerLM p m ((g : M2 m _) *ᵥ w) ∘ₗ uLM U₂) :
    ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ (U₁ : Op (Vp p m)) = ζ • (U₂ : Op (Vp p m)) := by
  let T := uLM (U₂⁻¹ * U₁)
  have hU2 : uLM U₂⁻¹ ∘ₗ uLM U₂ = LinearMap.id := by rw [← uLM_mul, inv_mul_cancel, uLM_one]
  have hU2' : uLM U₂ ∘ₗ uLM U₂⁻¹ = LinearMap.id := by rw [← uLM_mul, mul_inv_cancel, uLM_one]
  have hT : ∀ w, T ∘ₗ schrodingerLM p m w = schrodingerLM p m w ∘ₗ T := fun w ↦
    LinearMap.ext fun f ↦ by
      have h1 := LinearMap.congr_fun (h₁ w) f
      have h2 := LinearMap.congr_fun (h₂ w) (uLM U₂⁻¹ (uLM U₁ f))
      have hU2f : uLM U₂ (uLM U₂⁻¹ (uLM U₁ f)) = uLM U₁ f := LinearMap.congr_fun hU2' (uLM U₁ f)
      simp only [LinearMap.comp_apply] at h1 h2
      change uLM U₂⁻¹ (uLM U₁ (schrodingerLM p m w f)) = _
      rw [h1]; nth_rw 1 [← hU2f]; rw [← h2]; exact LinearMap.congr_fun hU2 _
  obtain ⟨ζ, hζ⟩ := eq_smul_id_of_commute_schrodingerLM hp T hT
  have hmul : (U₁ : Op (Vp p m)) = ζ • (U₂ : Op (Vp p m)) := by
    have h1 : uLM U₂ ∘ₗ T = uLM U₁ := by
      rw [show T = uLM U₂⁻¹ ∘ₗ uLM U₁ from rfl, ← LinearMap.comp_assoc, hU2', LinearMap.id_comp]
    rw [hζ] at h1
    exact ContinuousLinearMap.ext fun f ↦ by simpa [uLM_apply] using (LinearMap.congr_fun h1 f).symm
  let b := EuclideanSpace.basisFun (Vp p m) ℂ
  have hn (U : UE (Vp p m)) : ‖(U : Op (Vp p m)) (b 0)‖ = 1 := by
    rw [Unitary.norm_map]; exact b.orthonormal.1 0
  have h := congrArg (fun L : Op (Vp p m) ↦ ‖L (b 0)‖) hmul
  rw [smul_apply, norm_smul, hn U₁, hn U₂, mul_one] at h; exact ⟨ζ, h.symm, hmul⟩

@[simp] private theorem parityLM_apply (f : Ep p m) (x : Vp p m) : parityLM p m f x = f (-x) := rfl

private theorem parityLM_comp_self : parityLM p m ∘ₗ parityLM p m = LinearMap.id := by ext f x; simp

private theorem parityLM_comp_schrodingerLM (w : V2p p m) :
    parityLM p m ∘ₗ schrodingerLM p m w = schrodingerLM p m (-w) ∘ₗ parityLM p m := by
  ext f x; simp only [LinearMap.comp_apply, parityLM_apply, schrodingerLM_apply]
  have h1 : -x + w ∘ Sum.inl = -(x + (-w) ∘ Sum.inl) := by ext i; simp [Function.comp_def]; abel
  have h2 : (w ∘ Sum.inr) ⬝ᵥ (-x) + (2 : ZMod p)⁻¹ * ((w ∘ Sum.inl) ⬝ᵥ (w ∘ Sum.inr)) =
      ((-w) ∘ Sum.inr) ⬝ᵥ x + (2 : ZMod p)⁻¹ * (((-w) ∘ Sum.inl) ⬝ᵥ ((-w) ∘ Sum.inr)) := by
    simp only [dotProduct, Function.comp_apply, Pi.neg_apply, neg_mul, mul_neg, neg_neg,
      Finset.sum_neg_distrib]
  rw [h1, h2]

private theorem mem_evenSubmodule_iff {f : Ep p m} :
    f ∈ evenSubmodule p m ↔ parityLM p m f = f := by simp [evenSubmodule, sub_eq_zero]

private theorem mem_oddSubmodule_iff {f : Ep p m} :
    f ∈ oddSubmodule p m ↔ parityLM p m f = -f := by simp [oddSubmodule, add_eq_zero_iff_eq_neg]

private theorem evenSubmodule_inv_of_comm {L : LM (Vp p m)}
    (hcomm : parityLM p m ∘ₗ L = L ∘ₗ parityLM p m) :
    ∀ x ∈ evenSubmodule p m, L x ∈ evenSubmodule p m := fun x hx ↦ by
  rw [mem_evenSubmodule_iff] at hx ⊢; simpa [hx] using LinearMap.congr_fun hcomm x

private theorem oddSubmodule_inv_of_comm {L : LM (Vp p m)}
    (hcomm : parityLM p m ∘ₗ L = L ∘ₗ parityLM p m) :
    ∀ x ∈ oddSubmodule p m, L x ∈ oddSubmodule p m := fun x hx ↦ by
  rw [mem_oddSubmodule_iff] at hx ⊢; simpa [hx, map_neg] using LinearMap.congr_fun hcomm x

private theorem isCompl_evenSubmodule_oddSubmodule :
    IsCompl (evenSubmodule p m) (oddSubmodule p m) := by
  rw [isCompl_iff, disjoint_iff, codisjoint_iff]
  refine ⟨eq_bot_iff.mpr fun f hf ↦ ?_, eq_top_iff.mpr fun f _ ↦ ?_⟩
  · rw [Submodule.mem_inf, mem_evenSubmodule_iff, mem_oddSubmodule_iff] at hf
    exact (smul_eq_zero.mp (show (2 : ℂ) • f = 0 by
      rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr (hf.1.symm.trans hf.2))).resolve_left
      (by norm_num)
  · have hadd : (2 : ℂ)⁻¹ • (f + parityLM p m f) + (2 : ℂ)⁻¹ • (f - parityLM p m f) = f := by
      rw [← smul_add, show (f + parityLM p m f) + (f - parityLM p m f) = (2 : ℂ) • f by
        rw [two_smul]; abel, smul_smul, inv_mul_cancel₀ (by norm_num), one_smul]
    rw [← hadd]; refine Submodule.add_mem_sup ?_ ?_
    · rw [mem_evenSubmodule_iff, map_smul, map_add, ← LinearMap.comp_apply, parityLM_comp_self,
        LinearMap.id_apply, add_comm]
    · rw [mem_oddSubmodule_iff, map_smul, map_sub, ← LinearMap.comp_apply, parityLM_comp_self,
        LinearMap.id_apply, ← smul_neg, neg_sub]

private theorem finrank_evenSubmodule_eq_finrank_oddSubmodule_add_one (hp : p ≠ 2) :
    Module.finrank ℂ (evenSubmodule p m) = Module.finrank ℂ (oddSubmodule p m) + 1 := by
  let e := EuclideanSpace.basisFun (Vp p m) ℂ
  have htr1 : LinearMap.trace ℂ (Ep p m) (parityLM p m) = 1 := by
    rw [LinearMap.trace_eq_matrix_trace ℂ e.toBasis, Matrix.trace]
    have hdiag (x : Vp p m) : (LinearMap.toMatrix e.toBasis e.toBasis (parityLM p m)).diag x =
        if x = 0 then (1 : ℂ) else 0 := by
      rw [Matrix.diag_apply, LinearMap.toMatrix_apply, EuclideanSpace.basisFun_toBasis]
      change e.repr (parityLM p m (e x)) x = _
      rw [EuclideanSpace.basisFun_repr, parityLM_apply, EuclideanSpace.basisFun_apply,
        PiLp.single_apply]
      have hneg : (-x = x) ↔ x = 0 := ⟨fun hx ↦ funext fun i ↦ (mul_eq_zero.mp (by
        rw [two_mul]; nth_rw 2 [← congrFun hx i]; exact add_neg_cancel (x i))).resolve_left
        (two_ne_zero_zmod hp), fun hx ↦ by simp [hx]⟩
      by_cases hx0 : x = 0 <;> simp [hx0, hneg]
    simp_rw [hdiag]; simp
  have htr2 : LinearMap.trace ℂ (Ep p m) (parityLM p m) =
      (Module.finrank ℂ (evenSubmodule p m) : ℂ) - (Module.finrank ℂ (oddSubmodule p m) : ℂ) := by
    let iso :=
      (evenSubmodule p m).prodEquivOfIsCompl (oddSubmodule p m) isCompl_evenSubmodule_oddSubmodule
    have hconj : iso.symm.conj (parityLM p m) = LinearMap.prodMap LinearMap.id (-LinearMap.id) := by
      refine LinearMap.ext fun ⟨u, v⟩ ↦ iso.injective ?_
      simp only [LinearEquiv.conj_apply, LinearEquiv.symm_symm, LinearMap.comp_apply,
        LinearEquiv.coe_coe, iso.apply_symm_apply, LinearMap.prodMap_apply, LinearMap.id_apply,
        LinearMap.neg_apply]
      change parityLM p m (u.1 + v.1) = u.1 + (-v.1)
      rw [map_add, mem_evenSubmodule_iff.mp u.2, mem_oddSubmodule_iff.mp v.2]
    have htr := LinearMap.trace_conj' (parityLM p m) iso.symm
    rw [hconj, LinearMap.trace_prodMap', LinearMap.trace_id, map_neg, LinearMap.trace_id] at htr
    rw [← htr, sub_eq_add_neg]
  have hdiffZ : (Module.finrank ℂ (evenSubmodule p m) : ℤ) -
      (Module.finrank ℂ (oddSubmodule p m) : ℤ) = 1 :=
    Int.cast_injective (show (((Module.finrank ℂ (evenSubmodule p m) : ℤ) -
      (Module.finrank ℂ (oddSubmodule p m) : ℤ) : ℤ) : ℂ) = (1 : ℤ) by
        push_cast; exact htr2.symm.trans htr1)
  omega

private theorem commute_parityLM_of_intertwines (hp : p ≠ 2) (g : Sp m (ZMod p))
    (U : UE (Vp p m)) (hU : ∀ w, uLM U ∘ₗ schrodingerLM p m w =
      schrodingerLM p m ((g : M2 m _) *ᵥ w) ∘ₗ uLM U) :
    parityLM p m ∘ₗ uLM U = uLM U ∘ₗ parityLM p m := by
  let P_u := unitaryOfInnerPres (parityLM p m) fun f₁ f₂ ↦ by
    simp only [PiLp.inner_apply, RCLike.inner_apply]
    exact Equiv.sum_comp (Equiv.neg (Vp p m)) (fun y ↦ f₂ y * star (f₁ y))
  have hPUP : ∀ w, uLM (P_u * U * P_u) ∘ₗ schrodingerLM p m w =
      schrodingerLM p m ((g : M2 m _) *ᵥ w) ∘ₗ uLM (P_u * U * P_u) := fun w ↦
    LinearMap.ext fun f ↦ by
      have h1 := LinearMap.congr_fun (parityLM_comp_schrodingerLM (m := m) (p := p) w) f
      have h2 := LinearMap.congr_fun (hU (-w)) (parityLM p m f)
      have h3 := LinearMap.congr_fun (parityLM_comp_schrodingerLM (m := m) (p := p)
        (-((g : M2 m _) *ᵥ w))) (uLM U (parityLM p m f))
      simp only [LinearMap.comp_apply, neg_neg] at h1 h2 h3
      change parityLM p m (uLM U (parityLM p m (schrodingerLM p m w f))) =
        schrodingerLM p m ((g : M2 m _) *ᵥ w) (parityLM p m (uLM U (parityLM p m f)))
      rw [h1, h2, Matrix.mulVec_neg, h3]
  obtain ⟨α, _, hα⟩ := exists_unit_scalar_of_both_intertwine hp g (P_u * U * P_u) U hPUP hU
  have hPUP_eq : parityLM p m ∘ₗ uLM U ∘ₗ parityLM p m = α • uLM U :=
    LinearMap.ext fun f ↦ congrArg (fun L : Op (Vp p m) ↦ L f) hα
  have hsq : α * α = 1 := by
    have h1 := congrArg (fun L : LM (Vp p m) ↦ parityLM p m ∘ₗ L ∘ₗ parityLM p m) hPUP_eq
    have hlhs :
        parityLM p m ∘ₗ (parityLM p m ∘ₗ uLM U ∘ₗ parityLM p m) ∘ₗ parityLM p m = uLM U := by
      simp only [← LinearMap.comp_assoc, parityLM_comp_self, LinearMap.id_comp]
      simp only [LinearMap.comp_assoc, parityLM_comp_self, LinearMap.comp_id]
    have hrhs : parityLM p m ∘ₗ (α • uLM U) ∘ₗ parityLM p m = (α * α) • uLM U := by
      rw [LinearMap.smul_comp, LinearMap.comp_smul, hPUP_eq, smul_smul]
    rw [hlhs, hrhs] at h1; let b := EuclideanSpace.basisFun (Vp p m) ℂ
    have he0 : (U : Op (Vp p m)) (b 0) ≠ 0 := fun hz ↦ by
      have hn : ‖(U : Op (Vp p m)) (b 0)‖ = 1 := by rw [Unitary.norm_map]; exact b.orthonormal.1 0
      rw [hz, norm_zero] at hn; norm_num at hn
    exact sub_eq_zero.mp (Or.resolve_right (smul_eq_zero.mp (show
      (α * α - 1) • (U : Op (Vp p m)) (b 0) = 0 by
        rw [sub_smul, one_smul]; exact sub_eq_zero.mpr (LinearMap.congr_fun h1.symm (b 0)))) he0)
  rcases sq_eq_one_iff.mp (by simpa [sq] using hsq) with rfl | rfl
  · simpa only [one_smul, LinearMap.comp_assoc, parityLM_comp_self, LinearMap.comp_id] using
      congrArg (fun L : LM (Vp p m) ↦ L ∘ₗ parityLM p m) hPUP_eq
  · exfalso
    have hPU : parityLM p m ∘ₗ uLM U = -(uLM U ∘ₗ parityLM p m) := by
      simpa only [neg_one_smul, LinearMap.comp_assoc, parityLM_comp_self, LinearMap.comp_id,
        LinearMap.neg_comp] using congrArg (fun L : LM (Vp p m) ↦ L ∘ₗ parityLM p m) hPUP_eq
    have hmaps : ∀ u ∈ evenSubmodule p m, uLM U u ∈ oddSubmodule p m := fun u hu ↦ by
      rw [mem_evenSubmodule_iff] at hu; rw [mem_oddSubmodule_iff]
      simpa [hu] using LinearMap.congr_fun hPU u
    have hle := LinearMap.finrank_le_finrank_of_injective (f := (uLM U).restrict hmaps) fun _ _ h ↦
      Subtype.ext ((Unitary.linearIsometryEquiv U).injective (congrArg Subtype.val h))
    rw [finrank_evenSubmodule_eq_finrank_oddSubmodule_add_one (m := m) hp] at hle
    exact Nat.not_succ_le_self _ hle

private theorem norm_det_restrict_eq_one (U : UE (Vp p m))
    (S : Submodule ℂ (Ep p m)) (hS : ∀ x ∈ S, uLM U x ∈ S) :
    ‖LinearMap.det ((uLM U).restrict hS)‖ = 1 := by
  let b := stdOrthonormalBasis ℂ S; let T : S →ₗ[ℂ] S := (uLM U).restrict hS
  let M := LinearMap.toMatrix b.toBasis b.toBasis T
  have hM_unit : Mᴴ * M = 1 := by
    ext i j; rw [Matrix.mul_apply, Matrix.one_apply]
    have hij : (∑ k, Mᴴ i k * M k j) = ⟪T (b i), T (b j)⟫_ℂ := by
      calc ∑ k, Mᴴ i k * M k j
        = ∑ k, ⟪T (b i), b k⟫_ℂ * ⟪b k, T (b j)⟫_ℂ := Finset.sum_congr rfl fun k _ ↦ by
            simp only [M, Matrix.conjTranspose_apply, LinearMap.toMatrix_apply, b.coe_toBasis,
              b.coe_toBasis_repr_apply, b.repr_apply_apply, ← inner_conj_symm (T (b i)) (b k),
              starRingEnd_apply]
      _ = ⟪T (b i), T (b j)⟫_ℂ := b.sum_inner_mul_inner (T (b i)) (T (b j))
    rw [hij, show ⟪T (b i), T (b j)⟫_ℂ = ⟪b i, b j⟫_ℂ from Unitary.inner_map_map U (b i).1 (b j).1,
      orthonormal_iff_ite.mp b.orthonormal i j]
  have hdet : star M.det * M.det = 1 := by
    have h1 := congrArg Matrix.det hM_unit
    rwa [Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_one] at h1
  have hnsq : ‖M.det‖ ^ 2 = 1 := by
    have hre := congrArg Complex.re hdet
    rwa [mul_comm, ← starRingEnd_apply, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re,
      Complex.one_re] at hre
  rw [← LinearMap.det_toMatrix b.toBasis T]; nlinarith [norm_nonneg M.det]

private def parityDetEq (U : UE (Vp p m)) : Prop :=
  ∃ (hplus : ∀ x ∈ evenSubmodule p m, uLM U x ∈ evenSubmodule p m)
    (hminus : ∀ x ∈ oddSubmodule p m, uLM U x ∈ oddSubmodule p m),
    LinearMap.det ((uLM U).restrict hplus) = LinearMap.det ((uLM U).restrict hminus)

private theorem exists_unique_parityDetEq_intertwiner (hp : p ≠ 2) (g : Sp m (ZMod p)) :
    ∃! U : UE (Vp p m), (∀ w, uLM U ∘ₗ schrodingerLM p m w =
      schrodingerLM p m ((g : Matrix _ _ _) *ᵥ w) ∘ₗ uLM U) ∧ parityDetEq U := by
  obtain ⟨U, hU⟩ := exists_unitary_intertwiner hp g
  have hcommU := commute_parityLM_of_intertwines hp g U hU
  have hplusU := evenSubmodule_inv_of_comm hcommU; have hminusU := oddSubmodule_inv_of_comm hcommU
  let ζ : ℂ := LinearMap.det ((uLM U).restrict hminusU) / LinearMap.det ((uLM U).restrict hplusU)
  have hζ_norm : ‖ζ‖ = 1 := by
    rw [norm_div, norm_det_restrict_eq_one U _ _, norm_det_restrict_eq_one U _ _, div_one]
  let V := unitaryOfInnerPres (ζ • uLM U) fun f₁ f₂ ↦ by
    simp only [LinearMap.smul_apply, inner_smul_left, inner_smul_right, ← mul_assoc]
    have hzz : ζ * star ζ = 1 := by rw [← starRingEnd_apply, Complex.mul_conj', hζ_norm]; simp
    rw [starRingEnd_apply, hzz, one_mul]; exact Unitary.inner_map_map U f₁ f₂
  have hV : ∀ w, uLM V ∘ₗ schrodingerLM p m w =
      schrodingerLM p m ((g : Matrix _ _ _) *ᵥ w) ∘ₗ uLM V := fun w ↦ LinearMap.ext fun f ↦ by
    change ζ • uLM U (schrodingerLM p m w f) =
      schrodingerLM p m ((g : Matrix _ _ _) *ᵥ w) (ζ • uLM U f)
    rw [map_smul]; exact congrArg (ζ • ·) (LinearMap.congr_fun (hU w) f)
  have hcommV := commute_parityLM_of_intertwines hp g V hV
  have hplusV := evenSubmodule_inv_of_comm hcommV; have hminusV := oddSubmodule_inv_of_comm hcommV
  have hdetV : parityDetEq V := by
    refine ⟨hplusV, hminusV, ?_⟩
    have hresP : (uLM V).restrict hplusV = ζ • (uLM U).restrict hplusU := by ext ⟨x, hx⟩; rfl
    have hresM : (uLM V).restrict hminusV = ζ • (uLM U).restrict hminusU := by ext ⟨x, hx⟩; rfl
    rw [hresP, hresM, LinearMap.det_smul, LinearMap.det_smul,
      finrank_evenSubmodule_eq_finrank_oddSubmodule_add_one (m := m) hp, pow_succ]
    have hdetP_ne : LinearMap.det ((uLM U).restrict hplusU) ≠ 0 := fun h0 ↦ by
      have hn := norm_det_restrict_eq_one U (evenSubmodule p m) hplusU
      rw [h0, norm_zero] at hn; norm_num at hn
    dsimp only [ζ]; field_simp [hdetP_ne]
  refine ⟨V, ⟨hV, hdetV⟩, fun W ⟨hW, hplusW, hminusW, hdW⟩ ↦ ?_⟩
  obtain ⟨α, hα_norm, hα⟩ := exists_unit_scalar_of_both_intertwine hp g W V hW hV
  have hresP : (uLM W).restrict hplusW = α • (uLM V).restrict hplusV := by
    ext ⟨x, hx⟩; simp [uLM, hα]
  have hresM : (uLM W).restrict hminusW = α • (uLM V).restrict hminusV := by
    ext ⟨x, hx⟩; simp [uLM, hα]
  obtain ⟨_, _, hdV⟩ := hdetV
  have hdeq : LinearMap.det ((uLM V).restrict hplusV) =
      LinearMap.det ((uLM V).restrict hminusV) := by convert hdV
  rw [hresP, hresM, LinearMap.det_smul, LinearMap.det_smul,
    finrank_evenSubmodule_eq_finrank_oddSubmodule_add_one (m := m) hp, pow_succ, hdeq] at hdW
  have hdetV_ne : LinearMap.det ((uLM V).restrict hminusV) ≠ 0 := fun h0 ↦ by
    have hn := norm_det_restrict_eq_one V (oddSubmodule p m) hminusV
    rw [h0, norm_zero] at hn; norm_num at hn
  have hα_ne : α ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hα_norm; norm_num at hα_norm
  have hα_one : α = 1 := sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination hdW :
    (α - 1) * (α ^ Module.finrank ℂ (oddSubmodule p m) * LinearMap.det _) = 0)).resolve_right
    (mul_ne_zero (pow_ne_zero _ hα_ne) hdetV_ne))
  exact Subtype.ext (by rw [hα, hα_one, one_smul])
end

/-- The canonical mod-`p` Weil representation `ρ_p` of `Matrix.symplecticGroup (Fin m) (ZMod p)` on
`EuclideanSpace ℂ (Fin m → ZMod p)` for any odd prime `p` (`hp : p ≠ 2`), constructed via the
parity-determinant splitting `det(U|_{V_+}) = det(U|_{V_-})`. -/
noncomputable def modPWeilRep (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (m : ℕ) :
    Matrix.symplecticGroup (Fin m) (ZMod p) →*
      unitary (EuclideanSpace ℂ (Fin m → ZMod p) →L[ℂ] EuclideanSpace ℂ (Fin m → ZMod p)) where
  toFun g := Classical.choose (exists_unique_parityDetEq_intertwiner hp g)
  map_one' := by
    refine (exists_unique_parityDetEq_intertwiner hp (1 : Sp m (ZMod p))).unique (y₂ := 1)
      (Classical.choose_spec (exists_unique_parityDetEq_intertwiner hp _)).1
      ⟨fun w ↦ by rw [uLM_one, Submonoid.coe_one, Matrix.one_mulVec, LinearMap.id_comp,
        LinearMap.comp_id], ⟨fun _ hx ↦ hx, fun _ hx ↦ hx, ?_⟩⟩
    have hid (S : Submodule ℂ (Ep p m)) :
        (uLM (1 : UE (Vp p m))).restrict (fun _ (hx : _ ∈ S) ↦ hx) = LinearMap.id := by
      ext ⟨x, hx⟩; rfl
    rw [hid _, hid _, LinearMap.det_id, LinearMap.det_id]
  map_mul' g₁ g₂ := by
    let U₁ := Classical.choose (exists_unique_parityDetEq_intertwiner hp g₁)
    let U₂ := Classical.choose (exists_unique_parityDetEq_intertwiner hp g₂)
    obtain ⟨⟨hint₁, hp₁, hm₁, hdet₁⟩, _⟩ :=
      Classical.choose_spec (exists_unique_parityDetEq_intertwiner hp g₁)
    obtain ⟨⟨hint₂, hp₂, hm₂, hdet₂⟩, _⟩ :=
      Classical.choose_spec (exists_unique_parityDetEq_intertwiner hp g₂)
    refine (exists_unique_parityDetEq_intertwiner hp (g₁ * g₂)).unique
      (Classical.choose_spec (exists_unique_parityDetEq_intertwiner hp (g₁ * g₂))).1
      ⟨fun w ↦ ?_, ?_⟩
    · rw [uLM_mul, LinearMap.comp_assoc, hint₂ w, ← LinearMap.comp_assoc, hint₁,
        LinearMap.comp_assoc, Submonoid.coe_mul, Matrix.mulVec_mulVec]
    · have hp12 : ∀ x ∈ evenSubmodule p m, uLM (U₁ * U₂) x ∈ evenSubmodule p m :=
        fun x hx ↦ hp₁ _ (hp₂ x hx)
      have hm12 : ∀ x ∈ oddSubmodule p m, uLM (U₁ * U₂) x ∈ oddSubmodule p m :=
        fun x hx ↦ hm₁ _ (hm₂ x hx)
      refine ⟨hp12, hm12, ?_⟩
      have hresP : (uLM (U₁ * U₂)).restrict hp12 =
          (uLM U₁).restrict hp₁ ∘ₗ (uLM U₂).restrict hp₂ := by ext ⟨x, hx⟩; rfl
      have hresM : (uLM (U₁ * U₂)).restrict hm12 =
          (uLM U₁).restrict hm₁ ∘ₗ (uLM U₂).restrict hm₂ := by ext ⟨x, hx⟩; rfl
      rw [hresP, hresM, LinearMap.det_comp, LinearMap.det_comp, hdet₁, hdet₂]

section
variable {p : ℕ} [Fact p.Prime] {m : ℕ}

private theorem modPWeilRep_eq_of_intertwines (hp : p ≠ 2) (g : Sp m (ZMod p))
    (U_lm : LM (Vp p m)) (hinner : ∀ f₁ f₂, ⟪U_lm f₁, U_lm f₂⟫_ℂ = ⟪f₁, f₂⟫_ℂ)
    (hU : ∀ w, U_lm ∘ₗ schrodingerLM p m w = schrodingerLM p m ((g : Matrix _ _ _) *ᵥ w) ∘ₗ U_lm) :
    ∃ ξ : ℂ, ‖ξ‖ = 1 ∧ ∀ (f : Ep p m) (x : Vp p m),
      ((modPWeilRep p hp m g : Op (Vp p m)) f) x = ξ * U_lm f x := by
  let U := unitaryOfInnerPres U_lm hinner
  obtain ⟨ξ, hξ_norm, hξ⟩ := exists_unit_scalar_of_both_intertwine hp g (modPWeilRep p hp m g) U
    ((Classical.choose_spec (exists_unique_parityDetEq_intertwiner hp g)).1.1) hU
  exact ⟨ξ, hξ_norm, fun f x ↦ by simpa [U] using congrArg (fun L : Op (Vp p m) ↦ L f x) hξ⟩

/-- Action of `modPWeilRep` on block-diagonal matrices `s(E)`:
`ρ_p(s(E)) f x = ξ * f(E⁻¹ x)` for a unit complex scalar `ξ`. -/
theorem modPWeilRep_symplecticBlockDiag (hp : p ≠ 2) (E : GL (Fin m) (ZMod p)) :
    ∃ ξ : ℂ, ‖ξ‖ = 1 ∧ ∀ (f : EuclideanSpace ℂ (Fin m → ZMod p)) (x : Fin m → ZMod p),
      ((modPWeilRep p hp m (symplecticBlockDiag E) :
        EuclideanSpace ℂ (Fin m → ZMod p) →L[ℂ] EuclideanSpace ℂ (Fin m → ZMod p)) f) x =
        ξ * f (((E⁻¹ : GL (Fin m) (ZMod p)) : Matrix (Fin m) (Fin m) (ZMod p)) *ᵥ x) := by
  let Em : Matrix (Fin m) (Fin m) (ZMod p) := E
  let Emi : Matrix (Fin m) (Fin m) (ZMod p) := (E⁻¹ : GL (Fin m) (ZMod p))
  have hEE : Emi * Em = 1 := by simp [Emi, Em]
  have hEE' : Em * Emi = 1 := by simp [Emi, Em]
  let eqv : Vp p m ≃ Vp p m :=
    { toFun := (Emi *ᵥ ·), invFun := (Em *ᵥ ·)
      left_inv := fun x ↦ by simp only [Matrix.mulVec_mulVec, hEE', Matrix.one_mulVec]
      right_inv := fun y ↦ by simp only [Matrix.mulVec_mulVec, hEE, Matrix.one_mulVec] }
  let U_lm : LM (Vp p m) :=
    { toFun := fun f ↦ WithLp.toLp 2 fun x ↦ f (eqv x)
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  refine modPWeilRep_eq_of_intertwines hp (symplecticBlockDiag E) U_lm (fun f₁ f₂ ↦ by
      simp only [PiLp.inner_apply, RCLike.inner_apply]
      exact Equiv.sum_comp eqv (fun y ↦ f₂ y * star (f₁ y))) (fun w ↦ LinearMap.ext fun f ↦ ?_)
  ext x; have hw : w = Sum.elim (w ∘ Sum.inl) (w ∘ Sum.inr) := by ext (j | j) <;> rfl
  have hmulL : ((symplecticBlockDiag E : M2 m (ZMod p)) *ᵥ w) ∘ Sum.inl = Em *ᵥ (w ∘ Sum.inl) := by
    ext i; conv_lhs => rw [hw, coe_symplecticBlockDiag, Matrix.fromBlocks_mulVec]; simp [Em]
  have hmulR : ((symplecticBlockDiag E : M2 m (ZMod p)) *ᵥ w) ∘ Sum.inr =
      Emiᵀ *ᵥ (w ∘ Sum.inr) := by
    ext i; conv_lhs => rw [hw, coe_symplecticBlockDiag, Matrix.fromBlocks_mulVec]
    simp [Emi, Matrix.coe_units_inv]
  change schrodingerLM p m w f (eqv x) =
    schrodingerLM p m ((symplecticBlockDiag E : Matrix _ _ _) *ᵥ w) (U_lm f) x
  rw [schrodingerLM_apply, schrodingerLM_apply, hmulL, hmulR]
  have harg : eqv x + w ∘ Sum.inl = eqv (x + Em *ᵥ (w ∘ Sum.inl)) := by
    simp only [eqv, Equiv.coe_fn_mk, Matrix.mulVec_add, Matrix.mulVec_mulVec, hEE,
      Matrix.one_mulVec]
  have hd1 : (w ∘ Sum.inr) ⬝ᵥ eqv x = (Emiᵀ *ᵥ (w ∘ Sum.inr)) ⬝ᵥ x := by
    simp [eqv, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  have hd2 : (w ∘ Sum.inl) ⬝ᵥ (w ∘ Sum.inr) = (Em *ᵥ (w ∘ Sum.inl)) ⬝ᵥ (Emiᵀ *ᵥ (w ∘ Sum.inr)) :=
    by rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec, hEE,
      Matrix.one_mulVec]
  rw [harg, hd1, hd2]; rfl

/-- Action of `modPWeilRep` on `J_Green = fromBlocks 0 1 (-1) 0`:
`ρ_p(J_Green) f x = ξ * (p : ℝ)^(-(m : ℝ) / 2) * ∑ y, f y * e_p(x ⬝ᵥ y)`. -/
theorem modPWeilRep_symplecticJGreen (hp : p ≠ 2) :
    ∃ ξ : ℂ, ‖ξ‖ = 1 ∧ ∀ (f : EuclideanSpace ℂ (Fin m → ZMod p)) (x : Fin m → ZMod p),
      ((modPWeilRep p hp m (symplecticJGreen m (ZMod p)) :
        EuclideanSpace ℂ (Fin m → ZMod p) →L[ℂ] EuclideanSpace ℂ (Fin m → ZMod p)) f) x =
        ξ * (((p : ℝ) ^ (-(m : ℝ) / 2) : ℝ) : ℂ) *
          ∑ y : Fin m → ZMod p, f y * ZMod.stdAddChar (x ⬝ᵥ y) := by
  let c : ℝ := (p : ℝ) ^ (-(m : ℝ) / 2)
  let U_lm : LM (Vp p m) :=
    { toFun := fun f ↦ WithLp.toLp 2 fun x ↦
        (c : ℂ) * ∑ y : Vp p m, f y * ZMod.stdAddChar (x ⬝ᵥ y)
      map_add' := fun _ _ ↦ by ext x; simp [add_mul, Finset.sum_add_distrib, mul_add]
      map_smul' := fun _ _ ↦ by ext x; simp [mul_assoc, Finset.mul_sum, mul_left_comm] }
  have hinner : ∀ f₁ f₂, ⟪U_lm f₁, U_lm f₂⟫_ℂ = ⟪f₁, f₂⟫_ℂ := fun f₁ f₂ ↦ by
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
    have hc2 : (c : ℂ) * (c : ℂ) = ((Fintype.card (Vp p m) : ℝ)⁻¹ : ℂ) := by
      have hcard : (Fintype.card (Vp p m) : ℝ) = (p : ℝ) ^ m := by simp [ZMod.card]
      rw [hcard, ← Complex.ofReal_mul, ← Complex.ofReal_inv]; congr 1
      simp only [c]; rw [← Real.rpow_add hp_pos, ← Real.rpow_natCast (p : ℝ) m,
        ← Real.rpow_neg hp_pos.le]; ring_nf
    simp only [PiLp.inner_apply, RCLike.inner_apply]
    change ∑ x, ((c : ℂ) * ∑ y₂, f₂ y₂ * ZMod.stdAddChar (x ⬝ᵥ y₂)) *
        star ((c : ℂ) * ∑ y₁, f₁ y₁ * ZMod.stdAddChar (x ⬝ᵥ y₁)) = ∑ y, f₂ y * star (f₁ y)
    have hrearr (x : Vp p m) :
        ((c : ℂ) * ∑ y₂, f₂ y₂ * ZMod.stdAddChar (x ⬝ᵥ y₂)) *
          star ((c : ℂ) * ∑ y₁, f₁ y₁ * ZMod.stdAddChar (x ⬝ᵥ y₁)) =
        ((c : ℂ) * (c : ℂ)) * ∑ y₂, ∑ y₁,
          (f₂ y₂ * star (f₁ y₁)) * ZMod.stdAddChar ((y₂ - y₁) ⬝ᵥ x) := by
      rw [star_mul', ← starRingEnd_apply (c : ℂ), Complex.conj_ofReal, ← starRingEnd_apply,
        map_sum, mul_mul_mul_comm, Finset.sum_mul_sum]; congr 1
      refine Finset.sum_congr rfl fun y₂ _ ↦ Finset.sum_congr rfl fun y₁ _ ↦ ?_
      rw [starRingEnd_apply, star_mul', star_stdAddChar]
      have hadd : (ZMod.stdAddChar (x ⬝ᵥ y₂) : ℂ) * ZMod.stdAddChar (-(x ⬝ᵥ y₁)) =
          ZMod.stdAddChar ((y₂ - y₁) ⬝ᵥ x) := by
        rw [← AddChar.map_add_eq_mul, sub_dotProduct, dotProduct_comm x y₂, dotProduct_comm x y₁,
          ← neg_dotProduct, neg_dotProduct, ← sub_eq_add_neg]
      rw [← hadd]; ring
    simp_rw [hrearr, hc2, ← Finset.mul_sum]
    have hsum_x (y₂ y₁ : Vp p m) :
        ∑ x : Vp p m, (f₂ y₂ * star (f₁ y₁)) * ZMod.stdAddChar ((y₂ - y₁) ⬝ᵥ x) =
          if y₁ = y₂ then (Fintype.card (Vp p m) : ℂ) * (f₂ y₂ * star (f₁ y₁)) else 0 := by
      rw [← Finset.mul_sum]; by_cases hy : y₁ = y₂
      · subst hy; simp [mul_comm]
      · simp only [hy, ↓reduceIte,
          sum_stdAddChar_dotProduct_eq_zero (sub_ne_zero.mpr (Ne.symm hy)), mul_zero]
    have hswap : ∑ x, ∑ y₂, ∑ y₁, (f₂ y₂ * star (f₁ y₁)) * ZMod.stdAddChar ((y₂ - y₁) ⬝ᵥ x) =
        ∑ y₂, ∑ y₁, ∑ x, (f₂ y₂ * star (f₁ y₁)) * ZMod.stdAddChar ((y₂ - y₁) ⬝ᵥ x) := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    rw [hswap]; simp_rw [hsum_x, Finset.sum_ite_eq']
    have hcard_ne : (Fintype.card (Vp p m) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp only [Finset.mem_univ, ↓reduceIte]; rw [← Finset.mul_sum, ← mul_assoc]
    push_cast; rw [inv_mul_cancel₀ hcard_ne, one_mul]
  have hU_int : ∀ w, U_lm ∘ₗ schrodingerLM p m w =
      schrodingerLM p m ((symplecticJGreen m (ZMod p) : Matrix _ _ _) *ᵥ w) ∘ₗ U_lm := by
    intro w; refine LinearMap.ext fun f ↦ ?_; ext x
    have hJ : (symplecticJGreen m (ZMod p) : Matrix _ _ _) *ᵥ w =
        Sum.elim (w ∘ Sum.inr) (-(w ∘ Sum.inl)) := by
      have hw : w = Sum.elim (w ∘ Sum.inl) (w ∘ Sum.inr) := by ext (i | i) <;> rfl
      conv_lhs => rw [hw, symplecticJGreen_mulVec]
    change (c : ℂ) * ∑ y, schrodingerLM p m w f y * ZMod.stdAddChar (x ⬝ᵥ y) =
      schrodingerLM p m ((symplecticJGreen m (ZMod p) : Matrix _ _ _) *ᵥ w) (U_lm f) x
    rw [schrodingerLM_apply, hJ]; simp only [schrodingerLM_apply, Sum.elim_comp_inl,
      Sum.elim_comp_inr]
    change (c : ℂ) * ∑ y, (ZMod.stdAddChar ((w ∘ Sum.inr) ⬝ᵥ y + (2 : ZMod p)⁻¹ *
        ((w ∘ Sum.inl) ⬝ᵥ (w ∘ Sum.inr))) * f (y + w ∘ Sum.inl)) * ZMod.stdAddChar (x ⬝ᵥ y) =
      ZMod.stdAddChar (-(w ∘ Sum.inl) ⬝ᵥ x + (2 : ZMod p)⁻¹ * ((w ∘ Sum.inr) ⬝ᵥ -(w ∘ Sum.inl))) *
        ((c : ℂ) * ∑ y', f y' * ZMod.stdAddChar ((x + w ∘ Sum.inr) ⬝ᵥ y'))
    rw [← Equiv.sum_comp (Equiv.subRight (w ∘ Sum.inl)) (fun y' ↦ (ZMod.stdAddChar ((w ∘ Sum.inr)
        ⬝ᵥ y' + (2 : ZMod p)⁻¹ * ((w ∘ Sum.inl) ⬝ᵥ (w ∘ Sum.inr))) * f (y' + w ∘ Sum.inl)) *
        ZMod.stdAddChar (x ⬝ᵥ y')), Finset.mul_sum, mul_left_comm (ZMod.stdAddChar _),
      Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y' _ ↦ ?_; simp only [Equiv.subRight_apply, sub_add_cancel]
    have h2 := two_ne_zero_zmod hp
    let a₁ := (w ∘ Sum.inr) ⬝ᵥ (y' - w ∘ Sum.inl) +
      (2 : ZMod p)⁻¹ * ((w ∘ Sum.inl) ⬝ᵥ (w ∘ Sum.inr))
    let a₂ := x ⬝ᵥ (y' - w ∘ Sum.inl)
    have hexp : (ZMod.stdAddChar a₁ : ℂ) * ZMod.stdAddChar a₂ =
        ZMod.stdAddChar (-(w ∘ Sum.inl) ⬝ᵥ x + (2 : ZMod p)⁻¹ * ((w ∘ Sum.inr) ⬝ᵥ -(w ∘ Sum.inl)))
          * ZMod.stdAddChar ((x + w ∘ Sum.inr) ⬝ᵥ y') := by
      rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]; congr 1
      simp only [a₁, a₂, dotProduct_sub, dotProduct_neg, neg_dotProduct, add_dotProduct]
      rw [dotProduct_comm (w ∘ Sum.inr) (w ∘ Sum.inl), dotProduct_comm x (w ∘ Sum.inl)]
      field_simp [h2]; ring
    calc (c : ℂ) * ((ZMod.stdAddChar a₁ * f y') * ZMod.stdAddChar a₂)
        = (c : ℂ) * (f y' * ((ZMod.stdAddChar a₁ : ℂ) * ZMod.stdAddChar a₂)) := by ring
      _ = _ := by rw [hexp]; ring
  obtain ⟨ξ, hξ_norm, hξ⟩ := modPWeilRep_eq_of_intertwines hp _ U_lm hinner hU_int
  exact ⟨ξ, hξ_norm, fun f x ↦ by simpa [U_lm, c, mul_assoc] using hξ f x⟩

/-- Action of `modPWeilRep` on lower unitriangular matrices `l(W)` (`W` symmetric):
`ρ_p(l(W)) f x = ξ * e_p(-2⁻¹ * (x ⬝ᵥ W *ᵥ x)) * f x`. -/
theorem modPWeilRep_symplecticLowerTransvection (hp : p ≠ 2)
    (W : Matrix (Fin m) (Fin m) (ZMod p)) (hW : W.IsSymm) :
    ∃ ξ : ℂ, ‖ξ‖ = 1 ∧ ∀ (f : EuclideanSpace ℂ (Fin m → ZMod p)) (x : Fin m → ZMod p),
      ((modPWeilRep p hp m (symplecticLowerTransvection W hW) :
        EuclideanSpace ℂ (Fin m → ZMod p) →L[ℂ] EuclideanSpace ℂ (Fin m → ZMod p)) f) x =
        ξ * ZMod.stdAddChar (-(2 : ZMod p)⁻¹ * (x ⬝ᵥ (W *ᵥ x))) * f x := by
  let U_lm : LM (Vp p m) :=
    { toFun := fun f ↦ WithLp.toLp 2 fun x ↦
        ZMod.stdAddChar (-(2 : ZMod p)⁻¹ * (x ⬝ᵥ (W *ᵥ x))) * f x
      map_add' := fun _ _ ↦ by ext x; simp [mul_add]
      map_smul' := fun _ _ ↦ by ext x; simp [mul_left_comm] }
  obtain ⟨ξ, hξ_norm, hξ⟩ := modPWeilRep_eq_of_intertwines hp (symplecticLowerTransvection W hW)
    U_lm (fun f₁ f₂ ↦ inner_mul_unitChar (fun x ↦ -(2 : ZMod p)⁻¹ * (x ⬝ᵥ (W *ᵥ x)))
      (Equiv.refl _) f₁ f₂) (fun w ↦ LinearMap.ext fun f ↦ by
      ext x; have hw : w = Sum.elim (w ∘ Sum.inl) (w ∘ Sum.inr) := by ext (j | j) <;> rfl
      have hmul : (symplecticLowerTransvection W hW : Matrix _ _ _) *ᵥ w =
          Sum.elim (w ∘ Sum.inl) (W *ᵥ (w ∘ Sum.inl) + w ∘ Sum.inr) := by
        conv_lhs => rw [hw, coe_symplecticLowerTransvection, Matrix.fromBlocks_mulVec]; simp
      change ZMod.stdAddChar (-(2 : ZMod p)⁻¹ * (x ⬝ᵥ (W *ᵥ x))) * schrodingerLM p m w f x =
        schrodingerLM p m ((symplecticLowerTransvection W hW : Matrix _ _ _) *ᵥ w) (U_lm f) x
      rw [schrodingerLM_apply, schrodingerLM_apply, hmul, Sum.elim_comp_inl, Sum.elim_comp_inr]
      change _ = ZMod.stdAddChar _ * (ZMod.stdAddChar _ * f _)
      rw [← mul_assoc, ← mul_assoc, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]; congr 2
      have h2 := two_ne_zero_zmod hp
      have hsym (a b : Vp p m) : a ⬝ᵥ (W *ᵥ b) = b ⬝ᵥ (W *ᵥ a) := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hW.eq, dotProduct_comm]
      have hxy := hsym x (w ∘ Sum.inl)
      have hxy2 : (W *ᵥ (w ∘ Sum.inl)) ⬝ᵥ x = (w ∘ Sum.inl) ⬝ᵥ (W *ᵥ x) := by
        rw [dotProduct_comm, hxy]
      simp only [add_dotProduct, Matrix.mulVec_add, dotProduct_add, hxy, hxy2]
      field_simp [h2]; ring)
  exact ⟨ξ, hξ_norm, fun f x ↦ by simpa [U_lm, mul_assoc] using hξ f x⟩
end

end ModPWeil

end TauCeti
