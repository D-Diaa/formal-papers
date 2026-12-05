/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.GaloisDeformation.FramedLift
public import PaperLib.NumberTheory.GaloisDeformation.RealInvolution
public import PaperLib.NumberTheory.GaloisDeformation.SelmerCondition
public import PaperLib.NumberTheory.Selmer.Duality
public import PaperLib.NumberTheory.Selmer.GreenbergComparison
public import PaperLib.NumberTheory.Selmer.Modification
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Mathlib.RingTheory.Finiteness.Finsupp

import Mathlib.Tactic.NoncommRing

/-!
# Taylor–Wiles Auxiliary Primes, Inertial Character Splitting, and Dual Selmer Annihilation

Following Clozel–Harris–Taylor (2008, §2.4–2.5) and the Greenberg–Wiles Poitou–Tate duality
formalism, this module establishes the local and global algebraic foundations of the Taylor–Wiles
patching method in arbitrary rank `n`:

1. **Local unit separation, diagonal centralizers, and Artinian Hensel diagonalization**:
   pairwise distinct residual eigenvalues `Function.Injective (π ∘ α)` imply unit separation
   `IsUnit (α i - α j)` (`i ≠ j`), characterizing `centralizerSubmodule (diagonal α)` as strictly
   the diagonal matrices (`mem_centralizer_diagonal_iff_isDiag`) and conjugating any
   distinct-eigenvalue Frobenius lift over `ArtinLocalAlg Λ k` into diagonal form via
   `kerAugmentationGL` (`exists_kerAugmentationGL_conj_isDiag`).
2. **Tame inertia character extraction and diamond `Λ[Δ]`-algebra structure**:
   for any local lift `ρ : (Δ × Multiplicative ℤ) →* GL_n(A)` with diagonal distinct-eigenvalue
   Frobenius, every inertia matrix `(ρ (δ, 1)).val` is diagonal, producing `n` canonical
   `(1 + 𝔪_A)`-valued characters `taylorWilesInertialChar` and unique diamond algebra maps
   `taylorWilesDiamondAlgHom` and `taylorWilesMultiDiamondAlgHom` whose augmentation-ideal
   specialization characterizes unramifiedness on inertia.
3. **Global dual Selmer annihilation and Greenberg–Wiles Poitou–Tate tangent balance**:
   defines `IsTaylorWilesKillSet`, proves identical vanishing of the `Q`-relaxed dual Selmer
   module (`selmerModule_dual_relax_eq_bot`), proves inductive basis-vector selection of `Q` of size
   `Q.card ≤ dim_k S_dual` (and `Q.card = dim_k S_dual` when `V` has enough places) killing the dual
   Selmer space (`exists_finset_taylorWiles_kill_dual_selmer`), and proves the relaxed tangent
   dimension bound and Greenberg–Wiles Poitou–Tate dimension identities.
4. **Concrete instantiations and sharpness**: explicit rank-`2` ramified Taylor–Wiles lifts over
   `(ZMod 5)[ε]`, concrete global Selmer-killing systems over `ZMod 5` and `ℚ × ℚ`, and a
   repeated-eigenvalue sharpness witness over `k[ε]`.

## Main declarations

* `GaloisDeformation.ker_eq_maximalIdeal_of_surjective`,
  `GaloisDeformation.mem_centralizer_diagonal_iff_isDiag`,
  `GaloisDeformation.exists_kerAugmentationGL_conj_isDiag`.
* `GaloisDeformation.isDiag_inertia_of_frob_eq_diagonal`,
  `GaloisDeformation.taylorWilesInertialChar`, `GaloisDeformation.taylorWilesDiamondAlgHom`,
  `GaloisDeformation.taylorWilesMultiInertialChar`,
  `GaloisDeformation.taylorWilesMultiDiamondAlgHom`,
  `GaloisDeformation.forall_taylorWilesInertialChar_eq_one_iff_unramified`,
  `GaloisDeformation.augmentationIdeal_le_ker_taylorWilesMultiDiamondAlgHom_iff_unramified`.
* `GaloisDeformation.IsTaylorWilesKillSet`,
  `GaloisDeformation.selmerModule_dual_relax_eq_bot`,
  `GaloisDeformation.exists_finset_taylorWiles_kill_dual_selmer`,
  `GaloisDeformation.exists_finset_card_eq_taylorWiles_kill_dual_selmer`,
  `GaloisDeformation.finrank_selmerModule_relax_le`,
  `GaloisDeformation.finrank_selmerModule_relax_add_dual_eq`,
  `GaloisDeformation.finrank_selmerModule_relax_of_balanced_isTaylorWilesKillSet`.
* `GaloisDeformation.zmodFiveTaylorWilesLift`,
  `GaloisDeformation.isTaylorWilesKillSet_signedZModFive`,
  `GaloisDeformation.isTaylorWilesKillSet_hyperbolicRat`,
  `GaloisDeformation.exists_mem_centralizer_diagonal_not_isDiag`.

## References

* L. Clozel, M. Harris, and R. Taylor (2008), *Automorphy for some `l`-adic lifts of automorphic
  mod `l` Galois representations*, Publ. Math. Inst. Hautes Études Sci. 108, pp. 1–181 (§2.4–2.5).
* A. Wiles (1995), *Modular elliptic curves and Fermat's Last Theorem*, Ann. of Math. (2) 141,
  pp. 443–551 (Chapter 1, Proposition 1.6).
-/

public section

open IsLocalRing Matrix TauCeti.Deformation GaloisDeformation

namespace PaperLib.GaloisDeformation

/-! ### 1. Local unit separation, diagonal centralizers, and Artinian Hensel diagonalization -/

section LocalDiagonalCentralizer

/-- For a surjective ring homomorphism `π : A →+* k` from a commutative local ring `A` onto a
field `k`, the kernel of `π` equals `maximalIdeal A`. -/
theorem ker_eq_maximalIdeal_of_surjective {A k : Type*} [CommRing A] [IsLocalRing A] [Field k]
    {π : A →+* k} (hπ : Function.Surjective π) : RingHom.ker π = maximalIdeal A :=
  IsLocalRing.ker_eq_maximalIdeal π hπ

/-- Under a surjective ring homomorphism `π : A →+* k` from a local ring `A` onto a field `k`, an
element `a : A` lies in `maximalIdeal A` if and only if `π a = 0`. -/
theorem mem_maximalIdeal_iff_map_eq_zero_of_surjective {A k : Type*} [CommRing A] [IsLocalRing A]
    [Field k] {π : A →+* k} (hπ : Function.Surjective π) {a : A} :
    a ∈ maximalIdeal A ↔ π a = 0 := by
  rw [← ker_eq_maximalIdeal_of_surjective hπ]
  exact RingHom.mem_ker

/-- Under a surjective ring homomorphism `π : A →+* k` from a local ring `A` onto a field `k`, an
element `a : A` is a unit in `A` if and only if `π a ≠ 0`. -/
theorem isUnit_iff_map_ne_zero_of_surjective {A k : Type*} [CommRing A] [IsLocalRing A] [Field k]
    {π : A →+* k} (hπ : Function.Surjective π) {a : A} : IsUnit a ↔ π a ≠ 0 := by
  rw [← notMem_maximalIdeal]
  exact (mem_maximalIdeal_iff_map_eq_zero_of_surjective hπ).not

/-- **Pairwise Unit Separation Lemma**: if `α : n → A` has pairwise distinct reductions in `k`
under a surjective residue homomorphism `π : A →+* k`, then `IsUnit (α i - α j)` whenever `i ≠ j`.
-/
theorem isUnit_sub_of_injective_comp {A k n : Type*} [CommRing A] [IsLocalRing A] [Field k]
    {π : A →+* k} (hπ : Function.Surjective π) {α : n → A} (hα : Function.Injective (π ∘ α))
    {i j : n} (hij : i ≠ j) : IsUnit (α i - α j) := by
  rw [isUnit_iff_map_ne_zero_of_surjective hπ, map_sub, sub_ne_zero]
  exact fun heq ↦ hij (hα heq)

/-- Specialization of pairwise unit separation to `A : ArtinLocalAlg Λ k` via `A.augmentation`. -/
theorem isUnit_sub_of_injective_augmentation {Λ k n : Type*} [CommRing Λ] [Field k] [Algebra Λ k]
    (A : ArtinLocalAlg Λ k) {α : n → A.obj.left}
    (hα : Function.Injective (A.augmentation ∘ α)) {i j : n} (hij : i ≠ j) :
    IsUnit (α i - α j) :=
  isUnit_sub_of_injective_comp A.augmentation_surjective hα hij

/-- Ring-general diagonal centralizer characterization: over any commutative ring `R`, if
`α i - α j` is a unit whenever `i ≠ j`, then `X` commutes with `Matrix.diagonal α` if and only if
`X` is diagonal. -/
theorem mem_centralizer_diagonal_iff_isDiag_of_pairwise_isUnit {R n : Type*} [CommRing R]
    [Fintype n] [DecidableEq n] {α : n → R} (hα : ∀ ⦃i j : n⦄, i ≠ j → IsUnit (α i - α j))
    {X : Matrix n n R} : X ∈ centralizerSubmodule (Matrix.diagonal α) ↔ X.IsDiag := by
  rw [mem_centralizerSubmodule_iff]
  constructor
  · intro hcomm i j hij
    have hentry : (Matrix.diagonal α * X) i j = (X * Matrix.diagonal α) i j :=
      congrFun (congrFun hcomm i) j
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm (X i j) (α j)] at hentry
    have hsub : (α i - α j) * X i j = 0 := by rw [sub_mul, hentry, sub_self]
    exact (hα hij).mul_right_eq_zero.mp hsub
  · intro hdiag
    ext i j
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases hij : i = j
    · subst hij
      exact mul_comm (α i) (X i i)
    · rw [hdiag hij, mul_zero, zero_mul]

/-- **Diagonal Centralizer Theorem (CHT Lemma 2.4.4)**: over a commutative local ring `A` with a
surjective homomorphism `π : A →+* k` onto a field `k`, if `π ∘ α` is injective, then `X` lies in
`centralizerSubmodule (Matrix.diagonal α)` if and only if `X.IsDiag`. -/
theorem mem_centralizer_diagonal_iff_isDiag {A k n : Type*} [CommRing A] [IsLocalRing A] [Field k]
    [Fintype n] [DecidableEq n] {π : A →+* k} (hπ : Function.Surjective π) {α : n → A}
    (hα : Function.Injective (π ∘ α)) {X : Matrix n n A} :
    X ∈ centralizerSubmodule (Matrix.diagonal α) ↔ X.IsDiag :=
  mem_centralizer_diagonal_iff_isDiag_of_pairwise_isUnit fun _ _ hij ↦
    isUnit_sub_of_injective_comp hπ hα hij

/-- Specialization of `mem_centralizer_diagonal_iff_isDiag` to `A : ArtinLocalAlg Λ k`. -/
theorem mem_centralizer_diagonal_iff_isDiag_artinLocalAlg {Λ k n : Type*} [CommRing Λ] [Field k]
    [Algebra Λ k] [Fintype n] [DecidableEq n] (A : ArtinLocalAlg Λ k) {α : n → A.obj.left}
    (hα : Function.Injective (A.augmentation ∘ α)) {X : Matrix n n A.obj.left} :
    X ∈ centralizerSubmodule (Matrix.diagonal α) ↔ X.IsDiag :=
  mem_centralizer_diagonal_iff_isDiag A.augmentation_surjective hα

private theorem matrix_mul_mem_ideal_of_right {R n : Type*} [CommRing R] [Fintype n]
    {I : Ideal R} (M N : Matrix n n R) (hN : ∀ i j, N i j ∈ I) (i j : n) : (M * N) i j ∈ I := by
  rw [Matrix.mul_apply]
  exact I.sum_mem fun l _ ↦ I.mul_mem_left (M i l) (hN l j)

private theorem matrix_mul_mem_ideal_of_left {R n : Type*} [CommRing R] [Fintype n]
    {I : Ideal R} (M N : Matrix n n R) (hM : ∀ i j, M i j ∈ I) (i j : n) : (M * N) i j ∈ I := by
  rw [Matrix.mul_apply]
  exact I.sum_mem fun l _ ↦ I.mul_mem_right (N l j) (hM i l)

private theorem matrix_mul_mem_ideal_pow_add {R n : Type*} [CommRing R] [Fintype n]
    {I : Ideal R} {a b : ℕ} (M N : Matrix n n R) (hM : ∀ i j, M i j ∈ I ^ a)
    (hN : ∀ i j, N i j ∈ I ^ b) (i j : n) : (M * N) i j ∈ I ^ (a + b) := by
  rw [Matrix.mul_apply, pow_add]
  exact Submodule.sum_mem _ fun l _ ↦ Ideal.mul_mem_mul (hM i l) (hN l j)

private theorem exists_kerAugmentationGL_conj_offDiag_pow {Λ k n : Type*} [CommRing Λ] [Field k]
    [Algebra Λ k] [Fintype n] [DecidableEq n] (A : ArtinLocalAlg Λ k)
    (M : Matrix.GeneralLinearGroup n A.obj.left) {α₀ : n → k} (hα₀ : Function.Injective α₀)
    (hred : (Matrix.GeneralLinearGroup.map A.augmentation.toRingHom M).val = Matrix.diagonal α₀) :
    ∀ r : ℕ, 1 ≤ r → ∃ u : kerAugmentationGL n A, ∀ i j : n, i ≠ j →
      ((u.1 * M * u.1⁻¹).val : Matrix n n A.obj.left) i j ∈ maximalIdeal A.obj.left ^ r := by
  intro r hr
  induction r with
  | zero => omega
  | succ m ih =>
    by_cases hm0 : m = 0
    · subst hm0
      refine ⟨1, fun i j hij ↦ ?_⟩
      rw [pow_one, ← A.augmentation_eq_zero_iff]
      have h1 : (1 : kerAugmentationGL n A).1 * M * (1 : kerAugmentationGL n A).1⁻¹ = M := by simp
      have hmap : A.augmentation (((1 : kerAugmentationGL n A).1 * M *
          (1 : kerAugmentationGL n A).1⁻¹).val i j) = (Matrix.diagonal α₀) i j := by
        rw [h1]
        exact congrFun (congrFun hred i) j
      rw [hmap, Matrix.diagonal_apply_ne _ hij]
    · obtain ⟨u, hu⟩ := ih (by omega : 1 ≤ m)
      let M₁ : Matrix.GeneralLinearGroup n A.obj.left := u.1 * M * u.1⁻¹
      have hred₁ :
          (Matrix.GeneralLinearGroup.map A.augmentation.toRingHom M₁).val = Matrix.diagonal α₀ := by
        have hgl : Matrix.GeneralLinearGroup.map A.augmentation.toRingHom M₁ =
            Matrix.GeneralLinearGroup.map A.augmentation.toRingHom M := by simp [M₁]
        rw [hgl, hred]
      have hdiag_aug : A.augmentation ∘ (fun i ↦ M₁.val i i) = α₀ := by
        ext i
        simpa [Matrix.GeneralLinearGroup.map_apply] using congrFun (congrFun hred₁ i) i
      have hunit : ∀ ⦃i j : n⦄, i ≠ j → IsUnit (M₁.val i i - M₁.val j j) :=
        fun _ _ hij ↦ isUnit_sub_of_injective_augmentation A (hdiag_aug.symm ▸ hα₀) hij
      let I : Ideal A.obj.left := maximalIdeal A.obj.left
      let X : Matrix n n A.obj.left :=
        Matrix.of fun i j ↦ if hij : i = j then 0 else (((hunit hij).unit)⁻¹).val * M₁.val i j
      have hX_pow : ∀ i j, X i j ∈ I ^ m := fun i j ↦ by
        by_cases hij : i = j
        · simp [X, hij]
        · simp only [X, Matrix.of_apply, hij, ↓reduceDIte]
          exact (I ^ m).mul_mem_left _ (hu i j hij)
      let w : kerAugmentationGL n A :=
        oneAddMaximal A X fun i j ↦ Ideal.pow_le_self hm0 (hX_pow i j)
      let W : Matrix n n A.obj.left := w.1.val
      let Winv : Matrix n n A.obj.left := (w.1⁻¹).val
      have hw_val : W = 1 + X := val_coe_oneAddMaximal A X _
      have hWW : Winv * W = 1 := by
        dsimp [W, Winv]
        rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
      have hinv_decomp : Winv = 1 - X + Winv * (X * X) := by
        have hmul : W * (1 - X) = 1 - X * X := by
          rw [hw_val, add_mul, mul_sub, mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul]
          abel
        have hleft : Winv * (W * (1 - X)) = Winv * (1 - X * X) := congrArg (Winv * ·) hmul
        rw [← Matrix.mul_assoc, hWW, Matrix.one_mul, mul_sub, Matrix.mul_one] at hleft
        rw [hleft, sub_add_cancel]
      let D : Matrix n n A.obj.left := Matrix.diagonal fun i ↦ M₁.val i i
      let E : Matrix n n A.obj.left := M₁.val - D
      have hE_pow : ∀ i j, E i j ∈ I ^ m := fun i j ↦ by
        by_cases hij : i = j
        · subst hij
          simp [E, D]
        · simp only [E, D, Matrix.sub_apply, Matrix.diagonal_apply_ne _ hij, sub_zero]
          exact hu i j hij
      have hpow_sub : I ^ (m + m) ≤ I ^ (m + 1) := Ideal.pow_le_pow_right (by omega)
      have hXX : ∀ i j, (X * X) i j ∈ I ^ (m + 1) := fun i j ↦
        hpow_sub (matrix_mul_mem_ideal_pow_add X X hX_pow hX_pow i j)
      have hXE : ∀ i j, (X * E) i j ∈ I ^ (m + 1) := fun i j ↦
        hpow_sub (matrix_mul_mem_ideal_pow_add X E hX_pow hE_pow i j)
      have hEX : ∀ i j, (E * X) i j ∈ I ^ (m + 1) := fun i j ↦
        hpow_sub (matrix_mul_mem_ideal_pow_add E X hE_pow hX_pow i j)
      have hXDX : ∀ i j, (X * D * X) i j ∈ I ^ (m + 1) := fun i j ↦
        hpow_sub (matrix_mul_mem_ideal_pow_add (X * D) X
          (matrix_mul_mem_ideal_of_left X D hX_pow) hX_pow i j)
      refine ⟨w * u, fun i j hij ↦ ?_⟩
      have hconj_eq : ((w * u).1 * M * (w * u).1⁻¹).val = W * (D + E) * Winv := by
        have hgrp : (w * u).1 * M * (w * u).1⁻¹ = w.1 * M₁ * w.1⁻¹ := by simp [M₁, mul_assoc]
        rw [hgrp, Units.val_mul, Units.val_mul, show M₁.val = D + E from (add_sub_cancel D _).symm]
      rw [hconj_eq, hw_val, hinv_decomp]
      let R₁ : Matrix n n A.obj.left := (1 + X) * (D + E) * (Winv * (X * X))
      let R₂ : Matrix n n A.obj.left := X * E * (1 - X)
      let R₃ : Matrix n n A.obj.left := E * X + X * D * X
      have hexpand : (1 + X) * (D + E) * (1 - X + Winv * (X * X)) =
          (D + (E + X * D - D * X)) - R₃ + R₂ + R₁ := by
        dsimp [R₁, R₂, R₃]
        noncomm_ring
      rw [hexpand]
      have hlin : (D + (E + X * D - D * X)) i j = 0 := by
        simp only [Matrix.add_apply, Matrix.sub_apply, D, E, Matrix.diagonal_apply_ne _ hij,
          zero_add, sub_zero, Matrix.mul_diagonal, Matrix.diagonal_mul, X, Matrix.of_apply, hij,
          ↓reduceDIte]
        have cancel_u : (M₁.val i i - M₁.val j j) * (((hunit hij).unit)⁻¹).val = 1 :=
          (hunit hij).mul_val_inv
        calc M₁.val i j + (((hunit hij).unit)⁻¹).val * M₁.val i j * M₁.val j j -
              M₁.val i i * ((((hunit hij).unit)⁻¹).val * M₁.val i j)
            = M₁.val i j -
                ((M₁.val i i - M₁.val j j) * (((hunit hij).unit)⁻¹).val) * M₁.val i j := by ring
          _ = 0 := by rw [cancel_u, one_mul, sub_self]
      have hR₁ : R₁ i j ∈ I ^ (m + 1) :=
        matrix_mul_mem_ideal_of_right ((1 + X) * (D + E)) _
          (matrix_mul_mem_ideal_of_right Winv (X * X) hXX) i j
      have hR₂ : R₂ i j ∈ I ^ (m + 1) := matrix_mul_mem_ideal_of_left (X * E) (1 - X) hXE i j
      have hR₃ : R₃ i j ∈ I ^ (m + 1) := (I ^ (m + 1)).add_mem (hEX i j) (hXDX i j)
      simp only [Matrix.add_apply, Matrix.sub_apply, hlin, zero_sub]
      exact (I ^ (m + 1)).add_mem ((I ^ (m + 1)).add_mem ((I ^ (m + 1)).neg_mem hR₃) hR₂) hR₁

/-- **Artinian Hensel Frobenius Diagonalization**: for any `A : ArtinLocalAlg Λ k` and any
`M : GL_n(A)` whose residual reduction is `Matrix.diagonal α₀` with `Function.Injective α₀`, there
exist `u : kerAugmentationGL n A` and `α : n → A` such that `(u.1 * M * u.1⁻¹).val = diagonal α`
and `A.augmentation ∘ α = α₀`. -/
theorem exists_kerAugmentationGL_conj_isDiag {Λ k n : Type*} [CommRing Λ] [Field k] [Algebra Λ k]
    [Fintype n] [DecidableEq n] (A : ArtinLocalAlg Λ k)
    (M : Matrix.GeneralLinearGroup n A.obj.left) {α₀ : n → k} (hα₀ : Function.Injective α₀)
    (hred : (Matrix.GeneralLinearGroup.map A.augmentation.toRingHom M).val = Matrix.diagonal α₀) :
    ∃ (u : kerAugmentationGL n A) (α : n → A.obj.left),
      (u.1 * M * u.1⁻¹).val = Matrix.diagonal α ∧ A.augmentation ∘ α = α₀ := by
  obtain ⟨N, hN⟩ : IsNilpotent (maximalIdeal A.obj.left) :=
    ringJacobson_eq_maximalIdeal A.obj.left ▸ IsArtinianRing.isNilpotent_jacobson A.obj.left
  obtain ⟨u, hu⟩ := exists_kerAugmentationGL_conj_offDiag_pow A M hα₀ hred (N + 1) (by omega)
  refine ⟨u, fun i ↦ (u.1 * M * u.1⁻¹).val i i, ?_, ?_⟩
  · ext i j
    by_cases hij : i = j
    · subst hij
      simp
    · have hmem : (u.1 * M * u.1⁻¹).val i j ∈ maximalIdeal A.obj.left ^ (N + 1) := hu i j hij
      rw [pow_succ, hN, zero_mul, Ideal.zero_eq_bot, Ideal.mem_bot] at hmem
      rw [Matrix.diagonal_apply_ne _ hij]
      exact hmem
  · ext i
    have hmap : Matrix.GeneralLinearGroup.map A.augmentation.toRingHom (u.1 * M * u.1⁻¹) =
        Matrix.GeneralLinearGroup.map A.augmentation.toRingHom M := by simp
    have hi : (Matrix.GeneralLinearGroup.map A.augmentation.toRingHom (u.1 * M * u.1⁻¹)).val i i =
        (Matrix.diagonal α₀) i i := by rw [hmap, hred]
    rw [Matrix.GeneralLinearGroup.map_apply, Matrix.diagonal_apply_eq] at hi
    exact hi

end LocalDiagonalCentralizer

/-! ### 2. Tame inertia characters, diamond group-algebra action, and coinvariant specialization -/

section TameInertiaDiamond

private theorem isDiag_mul_apply_left {R n : Type*} [Semiring R] [Fintype n]
    {D X : Matrix n n R} (hD : D.IsDiag) (i j : n) : (D * X) i j = D i i * X i j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · intro l _ hli
    rw [hD hli.symm, zero_mul]
  · exact fun hi ↦ (hi (Finset.mem_univ i)).elim

section SinglePlace

variable {A k Δ n : Type*} [CommRing A] [IsLocalRing A] [Field k] [Monoid Δ]
  [Fintype n] [DecidableEq n]

/-- At a Taylor–Wiles place where `G_v = Δ × Multiplicative ℤ`, if Frobenius `(1, ofAdd 1)` maps
under `ρ` to `Matrix.diagonal α` with `Function.Injective (π ∘ α)`, then for every `δ : Δ` the
inertia matrix `(ρ (δ, 1)).val` is diagonal. -/
theorem isDiag_inertia_of_frob_eq_diagonal {π : A →+* k} (hπ : Function.Surjective π) {α : n → A}
    (ρ : (Δ × Multiplicative ℤ) →* Matrix.GeneralLinearGroup n A)
    (hφ : (ρ (1, Multiplicative.ofAdd 1)).val = Matrix.diagonal α)
    (hα : Function.Injective (π ∘ α)) (δ : Δ) : (ρ (δ, 1)).val.IsDiag := by
  have hcomm_grp :
      ((1 : Δ), Multiplicative.ofAdd (1 : ℤ)) * (δ, (1 : Multiplicative ℤ)) =
        (δ, (1 : Multiplicative ℤ)) * ((1 : Δ), Multiplicative.ofAdd (1 : ℤ)) :=
    Prod.ext (by simp) (by simp)
  have hcomm_mat : Matrix.diagonal α * (ρ (δ, 1)).val = (ρ (δ, 1)).val * Matrix.diagonal α := by
    rw [← hφ, ← Units.val_mul, ← Units.val_mul, ← map_mul, ← map_mul, hcomm_grp]
  exact (mem_centralizer_diagonal_iff_isDiag hπ hα).mp hcomm_mat

/-- **Tame Inertia Character Extraction (`taylorWilesInertialChar`)**: the `i`-th diagonal character
`Δ →* Aˣ` extracted from a local lift `ρ : (Δ × Multiplicative ℤ) →* GL_n(A)` with diagonal
distinct-eigenvalue Frobenius `ρ (1, ofAdd 1) = Matrix.diagonal α`. -/
@[expose] def taylorWilesInertialChar {π : A →+* k} (hπ : Function.Surjective π) {α : n → A}
    (ρ : (Δ × Multiplicative ℤ) →* Matrix.GeneralLinearGroup n A)
    (hφ : (ρ (1, Multiplicative.ofAdd 1)).val = Matrix.diagonal α)
    (hα : Function.Injective (π ∘ α)) (i : n) : Δ →* Aˣ where
  toFun δ :=
    let hdiag : (ρ (δ, 1)).val.IsDiag := isDiag_inertia_of_frob_eq_diagonal hπ ρ hφ hα δ
    have hmul : (ρ (δ, 1)).val i i * ((ρ (δ, 1))⁻¹).val i i = 1 := by
      rw [← isDiag_mul_apply_left hdiag i i, ← Units.val_mul, mul_inv_cancel, Units.val_one,
        Matrix.one_apply_eq]
    { val := (ρ (δ, 1)).val i i
      inv := ((ρ (δ, 1))⁻¹).val i i
      val_inv := hmul
      inv_val := mul_comm (((ρ (δ, 1))⁻¹).val i i) ((ρ (δ, 1)).val i i) ▸ hmul }
  map_one' := by
    apply Units.ext
    change (ρ ((1 : Δ), (1 : Multiplicative ℤ))).val i i = 1
    rw [show ((1 : Δ), (1 : Multiplicative ℤ)) = 1 from rfl, map_one, Units.val_one,
      Matrix.one_apply_eq]
  map_mul' δ₁ δ₂ := by
    apply Units.ext
    change (ρ (δ₁ * δ₂, 1)).val i i = (ρ (δ₁, 1)).val i i * (ρ (δ₂, 1)).val i i
    have hprod : (δ₁ * δ₂, (1 : Multiplicative ℤ)) = (δ₁, 1) * (δ₂, 1) := Prod.ext rfl (by simp)
    rw [hprod, map_mul, Units.val_mul,
      isDiag_mul_apply_left (isDiag_inertia_of_frob_eq_diagonal hπ ρ hφ hα δ₁)]

/-- Coercing `taylorWilesInertialChar hπ ρ hφ hα i δ` to `A` yields `(ρ (δ, 1)).val i i`. -/
@[simp, grind =] theorem val_taylorWilesInertialChar_apply {π : A →+* k}
    (hπ : Function.Surjective π) {α : n → A}
    (ρ : (Δ × Multiplicative ℤ) →* Matrix.GeneralLinearGroup n A)
    (hφ : (ρ (1, Multiplicative.ofAdd 1)).val = Matrix.diagonal α)
    (hα : Function.Injective (π ∘ α)) (i : n) (δ : Δ) :
    (taylorWilesInertialChar hπ ρ hφ hα i δ : A) = (ρ (δ, 1)).val i i := rfl

/-- Reconstruction of the inertia matrix `(ρ (δ, 1)).val` as the diagonal matrix of its `n`
Taylor–Wiles inertial characters. -/
theorem inertia_val_eq_diagonal_taylorWilesInertialChar {π : A →+* k} (hπ : Function.Surjective π)
    {α : n → A} (ρ : (Δ × Multiplicative ℤ) →* Matrix.GeneralLinearGroup n A)
    (hφ : (ρ (1, Multiplicative.ofAdd 1)).val = Matrix.diagonal α)
    (hα : Function.Injective (π ∘ α)) (δ : Δ) :
    (ρ (δ, 1)).val = Matrix.diagonal fun i ↦ (taylorWilesInertialChar hπ ρ hφ hα i δ : A) := by
  have hdiag := isDiag_inertia_of_frob_eq_diagonal hπ ρ hφ hα δ
  ext i j
  by_cases hij : i = j
  · subst hij
    simp
  · rw [hdiag hij, Matrix.diagonal_apply_ne _ hij]

/-- If `ρ` is residually unramified on `Δ` (`GL_n(π)(ρ(δ, 1)) = 1`), then every Taylor–Wiles
inertial character takes values in `1 + maximalIdeal A`. -/
theorem taylorWilesInertialChar_sub_one_mem_maximalIdeal {π : A →+* k} (hπ : Function.Surjective π)
    {α : n → A} (ρ : (Δ × Multiplicative ℤ) →* Matrix.GeneralLinearGroup n A)
    (hφ : (ρ (1, Multiplicative.ofAdd 1)).val = Matrix.diagonal α)
    (hα : Function.Injective (π ∘ α))
    (hur : ∀ δ : Δ, Matrix.GeneralLinearGroup.map π (ρ (δ, 1)) = 1) (i : n) (δ : Δ) :
    (taylorWilesInertialChar hπ ρ hφ hα i δ : A) - 1 ∈ maximalIdeal A := by
  rw [mem_maximalIdeal_iff_map_eq_zero_of_surjective hπ, map_sub, map_one, sub_eq_zero,
    val_taylorWilesInertialChar_apply]
  have hi : (Matrix.GeneralLinearGroup.map π (ρ (δ, 1))).val i i = (1 : Matrix n n k) i i := by
    rw [hur δ, Units.val_one]
  simpa [Matrix.GeneralLinearGroup.map_apply] using hi

/-- **Diamond Group-Algebra Homomorphism**: canonical `Λ`-algebra map `MonoidAlgebra Λ Δ →ₐ[Λ] A`
extending the `i`-th Taylor–Wiles tame inertial character. -/
@[expose]
noncomputable def taylorWilesDiamondAlgHom (Λ : Type*) [CommRing Λ] [Algebra Λ A] {π : A →+* k}
    (hπ : Function.Surjective π) {α : n → A}
    (ρ : (Δ × Multiplicative ℤ) →* Matrix.GeneralLinearGroup n A)
    (hφ : (ρ (1, Multiplicative.ofAdd 1)).val = Matrix.diagonal α)
    (hα : Function.Injective (π ∘ α)) (i : n) : MonoidAlgebra Λ Δ →ₐ[Λ] A :=
  MonoidAlgebra.lift Λ A Δ ((Units.coeHom A).comp (taylorWilesInertialChar hπ ρ hφ hα i))

/-- Evaluating `taylorWilesDiamondAlgHom` on `[δ] = MonoidAlgebra.single δ 1` yields the `i`-th
Taylor–Wiles inertial character at `δ`. -/
@[simp, grind =] theorem taylorWilesDiamondAlgHom_single_one (Λ : Type*) [CommRing Λ] [Algebra Λ A]
    {π : A →+* k} (hπ : Function.Surjective π) {α : n → A}
    (ρ : (Δ × Multiplicative ℤ) →* Matrix.GeneralLinearGroup n A)
    (hφ : (ρ (1, Multiplicative.ofAdd 1)).val = Matrix.diagonal α)
    (hα : Function.Injective (π ∘ α)) (i : n) (δ : Δ) :
    taylorWilesDiamondAlgHom Λ hπ ρ hφ hα i (MonoidAlgebra.single δ 1) =
      (taylorWilesInertialChar hπ ρ hφ hα i δ : A) := by
  simp [taylorWilesDiamondAlgHom]

/-- Existence and uniqueness of the diamond `Λ`-algebra homomorphism `MonoidAlgebra Λ Δ →ₐ[Λ] A`
sending `[δ]` to `taylorWilesInertialChar hπ ρ hφ hα i δ`. -/
theorem existsUnique_algHom_comp_of_eq_taylorWilesInertialChar (Λ : Type*) [CommRing Λ]
    [Algebra Λ A] {π : A →+* k} (hπ : Function.Surjective π) {α : n → A}
    (ρ : (Δ × Multiplicative ℤ) →* Matrix.GeneralLinearGroup n A)
    (hφ : (ρ (1, Multiplicative.ofAdd 1)).val = Matrix.diagonal α)
    (hα : Function.Injective (π ∘ α)) (i : n) :
    ∃! Φ : MonoidAlgebra Λ Δ →ₐ[Λ] A,
      ∀ δ : Δ, Φ (MonoidAlgebra.single δ 1) = (taylorWilesInertialChar hπ ρ hφ hα i δ : A) := by
  refine ⟨taylorWilesDiamondAlgHom Λ hπ ρ hφ hα i,
    taylorWilesDiamondAlgHom_single_one Λ hπ ρ hφ hα i, fun Φ hΦ ↦ ?_⟩
  apply (MonoidAlgebra.lift Λ A Δ).symm.injective
  ext δ
  rw [MonoidAlgebra.lift_symm_apply, hΦ δ]
  simp [taylorWilesDiamondAlgHom]

/-- **Coinvariant / Unramifiedness Equivalence (single place)**: all `n` Taylor–Wiles inertial
characters equal `1` if and only if `ρ` is unramified on inertia (`∀ δ : Δ, ρ (δ, 1) = 1`). -/
theorem forall_taylorWilesInertialChar_eq_one_iff_unramified {π : A →+* k}
    (hπ : Function.Surjective π) {α : n → A}
    (ρ : (Δ × Multiplicative ℤ) →* Matrix.GeneralLinearGroup n A)
    (hφ : (ρ (1, Multiplicative.ofAdd 1)).val = Matrix.diagonal α)
    (hα : Function.Injective (π ∘ α)) :
    (∀ i : n, taylorWilesInertialChar hπ ρ hφ hα i = 1) ↔ ∀ δ : Δ, ρ (δ, 1) = 1 := by
  constructor
  · intro hchar δ
    apply Units.ext
    rw [inertia_val_eq_diagonal_taylorWilesInertialChar hπ ρ hφ hα δ, Units.val_one]
    have hfun : (fun i : n ↦ (taylorWilesInertialChar hπ ρ hφ hα i δ : A)) = fun _ ↦ 1 := by
      ext i
      rw [hchar i, MonoidHom.one_apply, Units.val_one]
    rw [hfun, Matrix.diagonal_one]
  · intro hur i
    ext δ
    rw [val_taylorWilesInertialChar_apply, hur δ, Units.val_one, Matrix.one_apply_eq,
      MonoidHom.one_apply, Units.val_one]

end SinglePlace

/-- The canonical augmentation `Λ`-algebra homomorphism `MonoidAlgebra Λ M →ₐ[Λ] Λ` sending every
group-like generator `[m]` to `1`. -/
@[expose] noncomputable def monoidAlgebraAugmentation (Λ M : Type*) [CommSemiring Λ] [Monoid M] :
    MonoidAlgebra Λ M →ₐ[Λ] Λ := MonoidAlgebra.lift Λ Λ M 1

/-- Evaluating `monoidAlgebraAugmentation Λ M` on `MonoidAlgebra.single m c` yields `c`. -/
@[simp, grind =] theorem monoidAlgebraAugmentation_single (Λ M : Type*) [CommSemiring Λ] [Monoid M]
    (m : M) (c : Λ) : monoidAlgebraAugmentation Λ M (MonoidAlgebra.single m c) = c := by
  simp [monoidAlgebraAugmentation]

/-- The augmentation ideal `ker (monoidAlgebraAugmentation Λ M)` of `MonoidAlgebra Λ M`. -/
@[expose] noncomputable def monoidAlgebraAugmentationIdeal (Λ M : Type*) [CommRing Λ] [Monoid M] :
    Ideal (MonoidAlgebra Λ M) :=
  RingHom.ker (monoidAlgebraAugmentation Λ M : MonoidAlgebra Λ M →+* Λ)

/-- For any monoid `M` and character `χ : M →* Aˣ`, the `Λ`-algebra homomorphism induced by `χ`
annihilates `monoidAlgebraAugmentationIdeal Λ M` if and only if `χ = 1`. -/
@[simp] theorem augmentationIdeal_le_ker_lift_iff_eq_one (Λ : Type*) {A M : Type*} [CommRing Λ]
    [CommRing A] [Algebra Λ A] [Monoid M] (χ : M →* Aˣ) :
    monoidAlgebraAugmentationIdeal Λ M ≤
        RingHom.ker (MonoidAlgebra.lift Λ A M ((Units.coeHom A).comp χ) : MonoidAlgebra Λ M →+* A) ↔
      χ = 1 := by
  constructor
  · intro hle
    ext m
    have hmem : MonoidAlgebra.single m (1 : Λ) - MonoidAlgebra.single (1 : M) (1 : Λ) ∈
        monoidAlgebraAugmentationIdeal Λ M := by
      change monoidAlgebraAugmentation Λ M _ = 0
      rw [map_sub, monoidAlgebraAugmentation_single, monoidAlgebraAugmentation_single, sub_self]
    have hzero := hle hmem
    change MonoidAlgebra.lift Λ A M ((Units.coeHom A).comp χ) _ = 0 at hzero
    rw [map_sub, MonoidAlgebra.lift_single, MonoidAlgebra.lift_single, one_smul, one_smul,
      MonoidHom.comp_apply, MonoidHom.comp_apply, map_one, Units.coeHom_apply,
      Units.coeHom_apply, Units.val_one, sub_eq_zero] at hzero
    exact hzero
  · rintro rfl x hx
    have hcomp : MonoidAlgebra.lift Λ A M ((Units.coeHom A).comp (1 : M →* Aˣ)) =
        (Algebra.ofId Λ A).comp (monoidAlgebraAugmentation Λ M) := by
      apply (MonoidAlgebra.lift Λ A M).symm.injective
      ext m
      simp [monoidAlgebraAugmentation]
    change MonoidAlgebra.lift Λ A M ((Units.coeHom A).comp (1 : M →* Aˣ)) x = 0
    rw [hcomp, AlgHom.comp_apply]
    have hx' : monoidAlgebraAugmentation Λ M x = 0 := hx
    rw [hx', map_zero]

/-- Every diamond algebra map `taylorWilesDiamondAlgHom Λ hπ ρ hφ hα i` factors through the
augmentation ideal if and only if `ρ` is unramified on inertia. -/
theorem forall_augmentationIdeal_le_ker_taylorWilesDiamondAlgHom_iff_unramified (Λ : Type*)
    {A k Δ n : Type*} [CommRing Λ] [CommRing A] [Algebra Λ A] [IsLocalRing A] [Field k] [Monoid Δ]
    [Fintype n] [DecidableEq n] {π : A →+* k} (hπ : Function.Surjective π) {α : n → A}
    (ρ : (Δ × Multiplicative ℤ) →* Matrix.GeneralLinearGroup n A)
    (hφ : (ρ (1, Multiplicative.ofAdd 1)).val = Matrix.diagonal α)
    (hα : Function.Injective (π ∘ α)) :
    (∀ i : n, monoidAlgebraAugmentationIdeal Λ Δ ≤
        RingHom.ker (taylorWilesDiamondAlgHom Λ hπ ρ hφ hα i : MonoidAlgebra Λ Δ →+* A)) ↔
      ∀ δ : Δ, ρ (δ, 1) = 1 :=
  (forall_congr' fun i ↦
    augmentationIdeal_le_ker_lift_iff_eq_one Λ (taylorWilesInertialChar hπ ρ hφ hα i)).trans
    (forall_taylorWilesInertialChar_eq_one_iff_unramified hπ ρ hφ hα)

section MultiPlace
variable {V A k n : Type*} {Δ : V → Type*} [CommRing A] [IsLocalRing A] [Field k]
  [∀ v, Monoid (Δ v)] [Fintype n] [DecidableEq n]
/-- Multi-place Taylor–Wiles product inertial character `(∀ v : Q, n → Δ v.1) →* Aˣ` combining all
`n` inertial characters across a finite set of places `Q : Finset V`. -/
@[expose] noncomputable def taylorWilesMultiInertialChar (Q : Finset V) {π : A →+* k}
    (hπ : Function.Surjective π) {α : Q → n → A}
    (ρ : ∀ v : Q, (Δ v.1 × Multiplicative ℤ) →* Matrix.GeneralLinearGroup n A)
    (hφ : ∀ v : Q, (ρ v (1, Multiplicative.ofAdd 1)).val = Matrix.diagonal (α v))
    (hα : ∀ v : Q, Function.Injective (π ∘ α v)) : (∀ v : Q, n → Δ v.1) →* Aˣ where
  toFun d := ∏ v ∈ Q.attach, ∏ i : n, taylorWilesInertialChar hπ (ρ v) (hφ v) (hα v) i (d v i)
  map_one' := by simp
  map_mul' d₁ d₂ := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦
      map_mul (taylorWilesInertialChar hπ (ρ v) (hφ v) (hα v) i) (d₁ v i) (d₂ v i)

/-- Multi-place diamond `Λ`-algebra homomorphism `MonoidAlgebra Λ (∀ v : Q, n → Δ v.1) →ₐ[Λ] A`. -/
@[expose] noncomputable def taylorWilesMultiDiamondAlgHom (Λ : Type*) [CommRing Λ] [Algebra Λ A]
    (Q : Finset V) {π : A →+* k} (hπ : Function.Surjective π) {α : Q → n → A}
    (ρ : ∀ v : Q, (Δ v.1 × Multiplicative ℤ) →* Matrix.GeneralLinearGroup n A)
    (hφ : ∀ v : Q, (ρ v (1, Multiplicative.ofAdd 1)).val = Matrix.diagonal (α v))
    (hα : ∀ v : Q, Function.Injective (π ∘ α v)) :
    MonoidAlgebra Λ (∀ v : Q, n → Δ v.1) →ₐ[Λ] A :=
  MonoidAlgebra.lift Λ A (∀ v : Q, n → Δ v.1)
    ((Units.coeHom A).comp (taylorWilesMultiInertialChar Q hπ ρ hφ hα))

/-- **Multi-Place Coinvariant / Unramifiedness Equivalence**: the multi-place diamond algebra
homomorphism annihilates `monoidAlgebraAugmentationIdeal` if and only if every local lift `ρ v`
(`v ∈ Q`) is unramified on inertia. -/
theorem augmentationIdeal_le_ker_taylorWilesMultiDiamondAlgHom_iff_unramified (Λ : Type*)
    [CommRing Λ] [Algebra Λ A] (Q : Finset V) {π : A →+* k} (hπ : Function.Surjective π)
    {α : Q → n → A} (ρ : ∀ v : Q, (Δ v.1 × Multiplicative ℤ) →* Matrix.GeneralLinearGroup n A)
    (hφ : ∀ v : Q, (ρ v (1, Multiplicative.ofAdd 1)).val = Matrix.diagonal (α v))
    (hα : ∀ v : Q, Function.Injective (π ∘ α v)) :
    monoidAlgebraAugmentationIdeal Λ (∀ v : Q, n → Δ v.1) ≤
        RingHom.ker (taylorWilesMultiDiamondAlgHom Λ Q hπ ρ hφ hα :
          MonoidAlgebra Λ (∀ v : Q, n → Δ v.1) →+* A) ↔
      ∀ (v : Q) (δ : Δ v.1), ρ v (δ, 1) = 1 := by
  rw [taylorWilesMultiDiamondAlgHom, augmentationIdeal_le_ker_lift_iff_eq_one]
  constructor
  · intro hone v₀
    rw [← forall_taylorWilesInertialChar_eq_one_iff_unramified hπ (ρ v₀) (hφ v₀) (hα v₀)]
    intro i₀
    ext δ
    classical
    let d : ∀ v : Q, n → Δ v.1 := fun v i ↦
      if hv : v = v₀ then if i = i₀ then hv ▸ δ else 1 else 1
    have hd : taylorWilesMultiInertialChar Q hπ ρ hφ hα d = 1 := by rw [hone, MonoidHom.one_apply]
    have hprod : taylorWilesMultiInertialChar Q hπ ρ hφ hα d =
        taylorWilesInertialChar hπ (ρ v₀) (hφ v₀) (hα v₀) i₀ δ := by
      change (∏ v ∈ Q.attach, ∏ i : n,
        taylorWilesInertialChar hπ (ρ v) (hφ v) (hα v) i (d v i)) = _
      rw [Finset.prod_eq_single v₀]
      · rw [Finset.prod_eq_single i₀]
        · simp [d]
        · intro i _ hne
          simp [d, hne]
        · exact fun hi₀ ↦ (hi₀ (Finset.mem_univ i₀)).elim
      · intro v _ hne
        exact Finset.prod_eq_one fun i _ ↦ by simp [d, hne]
      · exact fun hv₀ ↦ (hv₀ (Finset.mem_attach Q v₀)).elim
    rw [hprod] at hd
    rw [hd, MonoidHom.one_apply]
  · intro hur
    ext d
    change (↑(∏ v ∈ Q.attach, ∏ i : n,
      taylorWilesInertialChar hπ (ρ v) (hφ v) (hα v) i (d v i)) : A) = 1
    have hall : ∀ (v : Q) (i : n), taylorWilesInertialChar hπ (ρ v) (hφ v) (hα v) i = 1 :=
      fun v ↦ (forall_taylorWilesInertialChar_eq_one_iff_unramified hπ (ρ v) (hφ v) (hα v)).mpr
        (hur v)
    have hprod1 : (∏ v ∈ Q.attach, ∏ i : n,
        taylorWilesInertialChar hπ (ρ v) (hφ v) (hα v) i (d v i)) = 1 := by
      refine Finset.prod_eq_one fun v _ ↦ Finset.prod_eq_one fun i _ ↦ ?_
      rw [hall v i, MonoidHom.one_apply]
    rw [hprod1, Units.val_one]

end MultiPlace
end TameInertiaDiamond

/-! ### 3. Global dual Selmer annihilation and Greenberg–Wiles Poitou–Tate tangent balance -/

section GlobalDualSelmerAnnihilation

section KillSet
variable {k V D Hglob HglobDual : Type*} {Hloc HlocDual : V → Type*}
  [CommRing k] [AddCommGroup D] [Module k D] [AddCommGroup Hglob] [Module k Hglob]
  [AddCommGroup HglobDual] [Module k HglobDual] [∀ v, AddCommGroup (Hloc v)]
  [∀ v, Module k (Hloc v)] [∀ v, AddCommGroup (HlocDual v)] [∀ v, Module k (HlocDual v)]

/-- **Taylor–Wiles Selmer-Killing Set**: asserts global Poitou–Tate reciprocity, local right
separability on `Q : Finset V`, and injectivity of local evaluation on the dual Selmer module along
`Q`. -/
structure IsTaylorWilesKillSet (B : ∀ v : V, Hloc v →ₗ[k] HlocDual v →ₗ[k] D)
    (loc : ∀ v : V, Hglob →ₗ[k] Hloc v) (locDual : ∀ v : V, HglobDual →ₗ[k] HlocDual v)
    (F : NumberTheory.LinearSelmerStructure k Hloc) (Q : Finset V) : Prop where
  /-- Global Poitou–Tate reciprocity across all places `v : V`. -/
  globalReciprocity : NumberTheory.SatisfiesGlobalReciprocity B loc locDual
  /-- Right-nondegeneracy of the local pairing `B v` at every Taylor–Wiles place `v ∈ Q`. -/
  separatingRight : ∀ v ∈ Q, (B v).SeparatingRight
  /-- Injectivity of the dual Selmer restriction map to `Q`. -/
  ker_strictifyEvalMap_eq_bot :
    LinearMap.ker
      (NumberTheory.strictifyEvalMap locDual (NumberTheory.dualSelmerStructure B F) (Q : Set V)) =
      ⊥

/-- Injectivity of `strictifyEvalMap` on `dualSelmerStructure B F` along `Q` holds if and only if
every dual Selmer class vanishing locally at all `v ∈ Q` is `0`. -/
theorem ker_strictifyEvalMap_dual_eq_bot_iff
    (B : ∀ v : V, Hloc v →ₗ[k] HlocDual v →ₗ[k] D) (locDual : ∀ v : V, HglobDual →ₗ[k] HlocDual v)
    (F : NumberTheory.LinearSelmerStructure k Hloc) (Q : Finset V) :
    LinearMap.ker
        (NumberTheory.strictifyEvalMap locDual (NumberTheory.dualSelmerStructure B F) (Q : Set V)) =
        ⊥ ↔
      ∀ ψ ∈ NumberTheory.selmerModule locDual (NumberTheory.dualSelmerStructure B F),
        (∀ v ∈ Q, locDual v ψ = 0) → ψ = 0 := by
  rw [NumberTheory.ker_strictifyEvalMap, eq_bot_iff]
  constructor
  · intro h ψ hψ hvan
    have hmem :
        (⟨ψ, hψ⟩ : NumberTheory.selmerModule locDual (NumberTheory.dualSelmerStructure B F)) ∈
          (NumberTheory.selmerModule locDual
            ((NumberTheory.dualSelmerStructure B F).strictify (Q : Set V))).comap
            (NumberTheory.selmerModule locDual (NumberTheory.dualSelmerStructure B F)).subtype := by
      rw [Submodule.mem_comap, Submodule.coe_subtype, NumberTheory.mem_selmerModule_strictify_iff]
      exact ⟨hψ, fun v hv ↦ hvan v hv⟩
    have hbot := h hmem
    rw [Submodule.mem_bot] at hbot
    exact congrArg Subtype.val hbot
  · rintro h ⟨ψ, hψ⟩ hmem
    rw [Submodule.mem_comap, Submodule.coe_subtype,
      NumberTheory.mem_selmerModule_strictify_iff] at hmem
    rw [Submodule.mem_bot]
    exact Subtype.ext (h ψ hψ fun v hv ↦ hmem.2 v hv)

/-- Unfolded pointwise characterization of `IsTaylorWilesKillSet`. -/
theorem isTaylorWilesKillSet_iff (B : ∀ v : V, Hloc v →ₗ[k] HlocDual v →ₗ[k] D)
    (loc : ∀ v : V, Hglob →ₗ[k] Hloc v) (locDual : ∀ v : V, HglobDual →ₗ[k] HlocDual v)
    (F : NumberTheory.LinearSelmerStructure k Hloc) (Q : Finset V) :
    IsTaylorWilesKillSet B loc locDual F Q ↔
      NumberTheory.SatisfiesGlobalReciprocity B loc locDual ∧ (∀ v ∈ Q, (B v).SeparatingRight) ∧
        ∀ ψ ∈ NumberTheory.selmerModule locDual (NumberTheory.dualSelmerStructure B F),
          (∀ v ∈ Q, locDual v ψ = 0) → ψ = 0 := by
  rw [← ker_strictifyEvalMap_dual_eq_bot_iff]
  exact ⟨fun h ↦ ⟨h.globalReciprocity, h.separatingRight, h.ker_strictifyEvalMap_eq_bot⟩,
    fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, h₃⟩⟩

/-- Monotonicity of `IsTaylorWilesKillSet` under enlarging `Q ⊆ Q'` when `B v` remains
right-separating on `Q'`. -/
theorem IsTaylorWilesKillSet.mono {B : ∀ v : V, Hloc v →ₗ[k] HlocDual v →ₗ[k] D}
    {loc : ∀ v : V, Hglob →ₗ[k] Hloc v} {locDual : ∀ v : V, HglobDual →ₗ[k] HlocDual v}
    {F : NumberTheory.LinearSelmerStructure k Hloc} {Q Q' : Finset V}
    (hTW : IsTaylorWilesKillSet B loc locDual F Q) (hsub : Q ⊆ Q')
    (hsep' : ∀ v ∈ Q', (B v).SeparatingRight) : IsTaylorWilesKillSet B loc locDual F Q' := by
  rw [isTaylorWilesKillSet_iff] at hTW ⊢
  exact ⟨hTW.1, hsep', fun ψ hψ hvan ↦ hTW.2.2 ψ hψ fun v hv ↦ hvan v (hsub hv)⟩

/-- **Exact Dual Selmer Vanishing (`selmerModule_dual_relax_eq_bot`)**: for a Taylor–Wiles
Selmer-killing set `Q`, the dual Selmer module of `F.relax Q` vanishes identically. -/
theorem selmerModule_dual_relax_eq_bot {B : ∀ v : V, Hloc v →ₗ[k] HlocDual v →ₗ[k] D}
    {loc : ∀ v : V, Hglob →ₗ[k] Hloc v} {locDual : ∀ v : V, HglobDual →ₗ[k] HlocDual v}
    {F : NumberTheory.LinearSelmerStructure k Hloc} {Q : Finset V}
    (hTW : IsTaylorWilesKillSet B loc locDual F Q) :
    NumberTheory.selmerModule locDual (NumberTheory.dualSelmerStructure B (F.relax (Q : Set V))) =
      ⊥ := by
  rw [NumberTheory.dualSelmerStructure_relax_of_separatingRight B F
      (fun v hv ↦ hTW.separatingRight v hv),
    ← NumberTheory.map_subtype_ker_strictifyEvalMap locDual
      (NumberTheory.dualSelmerStructure B F) (Q : Set V),
    hTW.ker_strictifyEvalMap_eq_bot, Submodule.map_bot]

end KillSet

section FieldSelmer
variable {k V D Hglob HglobDual : Type*} {Hloc HlocDual : V → Type*}
  [Field k] [AddCommGroup D] [Module k D] [AddCommGroup Hglob] [Module k Hglob]
  [AddCommGroup HglobDual] [Module k HglobDual] [∀ v, AddCommGroup (Hloc v)]
  [∀ v, Module k (Hloc v)] [∀ v, AddCommGroup (HlocDual v)] [∀ v, Module k (HlocDual v)]

/-- Over a field `k`, a Taylor–Wiles Selmer-killing set forces the `k`-dimension of the
`Q`-relaxed dual Selmer space to be `0`. -/
theorem finrank_selmerModule_dual_relax_eq_zero {B : ∀ v : V, Hloc v →ₗ[k] HlocDual v →ₗ[k] D}
    {loc : ∀ v : V, Hglob →ₗ[k] Hloc v} {locDual : ∀ v : V, HglobDual →ₗ[k] HlocDual v}
    {F : NumberTheory.LinearSelmerStructure k Hloc} {Q : Finset V}
    (hTW : IsTaylorWilesKillSet B loc locDual F Q) :
    Module.finrank k (NumberTheory.selmerModule locDual
      (NumberTheory.dualSelmerStructure B (F.relax (Q : Set V)))) = 0 := by
  rw [selmerModule_dual_relax_eq_bot hTW, finrank_bot]

private def inclusionComapEquiv {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    {S₁ S₀ : Submodule R M} (hle : S₁ ≤ S₀) : S₁.comap S₀.subtype ≃ₗ[R] S₁ where
  toFun x := ⟨x.1.1, x.2⟩
  invFun y := ⟨⟨y.1, hle y.2⟩, y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem exists_finset_strictify_eq_bot_aux (locDual : ∀ v : V, HglobDual →ₗ[k] HlocDual v) :
    ∀ (m : ℕ) (G : NumberTheory.LinearSelmerStructure k HlocDual)
      [Module.Finite k (NumberTheory.selmerModule locDual G)],
      Module.finrank k (NumberTheory.selmerModule locDual G) = m →
      (∀ ψ ∈ NumberTheory.selmerModule locDual G, ψ ≠ 0 → ∃ v : V, locDual v ψ ≠ 0) →
      ∃ Q : Finset V, Q.card ≤ m ∧
        NumberTheory.selmerModule locDual (G.strictify (Q : Set V)) = ⊥ := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro G hfinG hdim hpick
    by_cases hbot : NumberTheory.selmerModule locDual G = ⊥
    · exact ⟨∅, Nat.zero_le m, by simpa using hbot⟩
    · obtain ⟨ψ, hψG, hψ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
      obtain ⟨v, hv⟩ := hpick ψ hψG hψ0
      let G' : NumberTheory.LinearSelmerStructure k HlocDual := G.strictify ({v} : Set V)
      have hle : NumberTheory.selmerModule locDual G' ≤ NumberTheory.selmerModule locDual G :=
        NumberTheory.selmerModule_strictify_le locDual G ({v} : Set V)
      let S₀ := NumberTheory.selmerModule locDual G
      let S₁ := NumberTheory.selmerModule locDual G'
      let e := inclusionComapEquiv hle
      have _ : Module.Finite k S₁ := Module.Finite.equiv e
      have hne_top : S₁.comap S₀.subtype ≠ ⊤ := fun htop ↦ by
        have hmem : (⟨ψ, hψG⟩ : S₀) ∈ S₁.comap S₀.subtype := by
          rw [htop]
          trivial
        rw [Submodule.mem_comap, Submodule.coe_subtype] at hmem
        exact hv ((NumberTheory.mem_selmerModule_strictify_iff.mp hmem).2 v (Set.mem_singleton v))
      have hlt_dim : Module.finrank k S₁ < m := by
        rw [← e.finrank_eq, ← hdim]
        exact Submodule.finrank_lt hne_top
      obtain ⟨Q', hQ'card, hQ'bot⟩ :=
        ih (Module.finrank k S₁) hlt_dim G' rfl fun ψ' hψ' hne ↦ hpick ψ' (hle hψ') hne
      classical
      refine ⟨insert v Q', ?_, ?_⟩
      · have hcard : (insert v Q').card ≤ Q'.card + 1 := Finset.card_insert_le v Q'
        omega
      · have hset : ((insert v Q' : Finset V) : Set V) = ({v} : Set V) ∪ (Q' : Set V) := by simp
        rw [hset, ← NumberTheory.LinearSelmerStructure.strictify_strictify]
        exact hQ'bot

/-- Abstract inductive strictification selection: if `selmerModule locDual G` is finite-dimensional
over `k` and every nonzero element has at least one nonvanishing localization, then some `Q` of
size `Q.card ≤ finrank` strictifies `selmerModule locDual G` to `⊥`. -/
theorem exists_finset_strictify_eq_bot (locDual : ∀ v : V, HglobDual →ₗ[k] HlocDual v)
    (G : NumberTheory.LinearSelmerStructure k HlocDual)
    [Module.Finite k (NumberTheory.selmerModule locDual G)]
    (hpick : ∀ ψ ∈ NumberTheory.selmerModule locDual G, ψ ≠ 0 → ∃ v : V, locDual v ψ ≠ 0) :
    ∃ Q : Finset V, Q.card ≤ Module.finrank k (NumberTheory.selmerModule locDual G) ∧
      NumberTheory.selmerModule locDual (G.strictify (Q : Set V)) = ⊥ :=
  exists_finset_strictify_eq_bot_aux locDual _ G rfl hpick

/-- **Inductive Basis-Vector Selection Theorem (`exists_finset_taylorWiles_kill_dual_selmer`)**:
given a finite-dimensional dual Selmer space `S_dual` of dimension `q`, global right-separability
of `B`, and local nonvanishing on `S_dual`, there exists `Q : Finset V` with `Q.card ≤ q`
annihilating the `Q`-relaxed dual Selmer space identically. -/
theorem exists_finset_taylorWiles_kill_dual_selmer (B : ∀ v : V, Hloc v →ₗ[k] HlocDual v →ₗ[k] D)
    (locDual : ∀ v : V, HglobDual →ₗ[k] HlocDual v) (F : NumberTheory.LinearSelmerStructure k Hloc)
    [Module.Finite k (NumberTheory.selmerModule locDual (NumberTheory.dualSelmerStructure B F))]
    (hsep : ∀ v : V, (B v).SeparatingRight)
    (hpick : ∀ ψ ∈ NumberTheory.selmerModule locDual (NumberTheory.dualSelmerStructure B F),
      ψ ≠ 0 → ∃ v : V, locDual v ψ ≠ 0) :
    ∃ Q : Finset V,
      Q.card ≤ Module.finrank k
          (NumberTheory.selmerModule locDual (NumberTheory.dualSelmerStructure B F)) ∧
        NumberTheory.selmerModule locDual
          (NumberTheory.dualSelmerStructure B (F.relax (Q : Set V))) = ⊥ := by
  obtain ⟨Q, hQcard, hQbot⟩ :=
    exists_finset_strictify_eq_bot locDual (NumberTheory.dualSelmerStructure B F) hpick
  refine ⟨Q, hQcard, ?_⟩
  rw [NumberTheory.dualSelmerStructure_relax_of_separatingRight B F (fun v _ ↦ hsep v)]
  exact hQbot

/-- Exact-cardinality refinement of `exists_finset_taylorWiles_kill_dual_selmer`: when `V` contains
at least `q = finrank k S_dual` distinct places and global reciprocity holds, there exists `Q` of
exact cardinality `Q.card = q` satisfying `IsTaylorWilesKillSet` with vanishing relaxed dual
Selmer module. -/
theorem exists_finset_card_eq_taylorWiles_kill_dual_selmer
    (B : ∀ v : V, Hloc v →ₗ[k] HlocDual v →ₗ[k] D) (loc : ∀ v : V, Hglob →ₗ[k] Hloc v)
    (locDual : ∀ v : V, HglobDual →ₗ[k] HlocDual v) (F : NumberTheory.LinearSelmerStructure k Hloc)
    [Module.Finite k (NumberTheory.selmerModule locDual (NumberTheory.dualSelmerStructure B F))]
    (hrec : NumberTheory.SatisfiesGlobalReciprocity B loc locDual)
    (hsep : ∀ v : V, (B v).SeparatingRight)
    (hpick : ∀ ψ ∈ NumberTheory.selmerModule locDual (NumberTheory.dualSelmerStructure B F),
      ψ ≠ 0 → ∃ v : V, locDual v ψ ≠ 0)
    (hcardV : ∃ U : Finset V, Module.finrank k
        (NumberTheory.selmerModule locDual (NumberTheory.dualSelmerStructure B F)) ≤ U.card) :
    ∃ Q : Finset V,
      Q.card = Module.finrank k
          (NumberTheory.selmerModule locDual (NumberTheory.dualSelmerStructure B F)) ∧
        IsTaylorWilesKillSet B loc locDual F Q ∧
        NumberTheory.selmerModule locDual
          (NumberTheory.dualSelmerStructure B (F.relax (Q : Set V))) = ⊥ := by
  classical
  set q :=
    Module.finrank k (NumberTheory.selmerModule locDual (NumberTheory.dualSelmerStructure B F))
  obtain ⟨Q₀, hQ₀card, hQ₀bot⟩ :=
    exists_finset_strictify_eq_bot locDual (NumberTheory.dualSelmerStructure B F) hpick
  have hTW₀ : IsTaylorWilesKillSet B loc locDual F Q₀ := by
    rw [isTaylorWilesKillSet_iff]
    refine ⟨hrec, fun v _ ↦ hsep v, fun ψ hψ hvan ↦ ?_⟩
    have hmem := NumberTheory.mem_selmerModule_strictify_iff.mpr ⟨hψ, fun v hv ↦ hvan v hv⟩
    rwa [hQ₀bot, Submodule.mem_bot] at hmem
  obtain ⟨U, hU⟩ := hcardV
  let Wset : Finset V := Q₀ ∪ U
  let sSub : Finset Wset := Wset.attach.filter fun w ↦ w.1 ∈ Q₀
  have hsSub_map : sSub.map ⟨Subtype.val, Subtype.val_injective⟩ = Q₀ := by
    ext v
    simp only [sSub, Finset.mem_map, Finset.mem_filter, Finset.mem_attach, true_and,
      Function.Embedding.coeFn_mk, Subtype.exists]
    exact ⟨fun ⟨_, _, ⟨hwQ₀, hweq⟩⟩ ↦ hweq ▸ hwQ₀,
      fun hvQ₀ ↦ ⟨v, Finset.mem_union_left U hvQ₀, ⟨hvQ₀, rfl⟩⟩⟩
  have hsSub_card : sSub.card ≤ q := by
    have h1 : sSub.card = Q₀.card := by rw [← hsSub_map, Finset.card_map]
    omega
  have hqW : q ≤ Fintype.card Wset := by
    rw [Fintype.card_coe]
    have hUW : U.card ≤ Wset.card := Finset.card_le_card Finset.subset_union_right
    omega
  obtain ⟨tSub, hst, htcard⟩ := Finset.exists_superset_card_eq hsSub_card hqW
  let Q : Finset V := tSub.map ⟨Subtype.val, Subtype.val_injective⟩
  have hsub : Q₀ ⊆ Q := by
    rw [← hsSub_map]
    exact Finset.map_subset_map.mpr hst
  have hTW : IsTaylorWilesKillSet B loc locDual F Q := hTW₀.mono hsub fun v _ ↦ hsep v
  refine ⟨Q, ?_, hTW, selmerModule_dual_relax_eq_bot hTW⟩
  rw [Finset.card_map]
  exact htcard

/-- **Relaxed Tangent Dimension Bound**: `finrank k (selmerModule loc (F.relax Q))` is finite and
bounded above by `finrank k (selmerModule loc F) + ∑ v ∈ Q.attach, finrank k (Hloc v ⧸ F(v))`. -/
theorem finrank_selmerModule_relax_le (loc : ∀ v : V, Hglob →ₗ[k] Hloc v)
    (F : NumberTheory.LinearSelmerStructure k Hloc) (Q : Finset V)
    [Module.Finite k (NumberTheory.selmerModule loc F)]
    [∀ v : Q, Module.Finite k (Hloc v.1 ⧸ F.localCond v.1)] :
    Module.Finite k (NumberTheory.selmerModule loc (F.relax (Q : Set V))) ∧
      Module.finrank k (NumberTheory.selmerModule loc (F.relax (Q : Set V))) ≤
        Module.finrank k (NumberTheory.selmerModule loc F) +
          ∑ v ∈ Q.attach, Module.finrank k (Hloc v.1 ⧸ F.localCond v.1) := by
  let obs := NumberTheory.relaxObstructionMap loc F (Q : Set V)
  have hle : NumberTheory.selmerModule loc F ≤
      NumberTheory.selmerModule loc (F.relax (Q : Set V)) :=
    NumberTheory.selmerModule_le_relax loc F (Q : Set V)
  let eKer : LinearMap.ker obs ≃ₗ[k] NumberTheory.selmerModule loc F :=
    (LinearEquiv.ofEq _ _ (NumberTheory.ker_relaxObstructionMap loc F (Q : Set V))).trans
      (inclusionComapEquiv hle)
  have _ : Module.Finite k (LinearMap.ker obs) := Module.Finite.equiv eKer.symm
  have _ : Module.Finite k (∀ v : (Q : Set V), Hloc v.1 ⧸ F.localCond v.1) := Module.Finite.pi
  have _ : Module.Finite k (LinearMap.range obs) := inferInstance
  have _ : Module.Finite k
      (NumberTheory.selmerModule loc (F.relax (Q : Set V)) ⧸ LinearMap.ker obs) :=
    Module.Finite.equiv obs.quotKerEquivRange.symm
  have hfinDom : Module.Finite k (NumberTheory.selmerModule loc (F.relax (Q : Set V))) :=
    Module.Finite.of_submodule_quotient (LinearMap.ker obs)
  refine ⟨hfinDom, ?_⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker obs
  have hker_eq : Module.finrank k (LinearMap.ker obs) =
      Module.finrank k (NumberTheory.selmerModule loc F) := eKer.finrank_eq
  have hrange_le := Submodule.finrank_le (LinearMap.range obs)
  have hcod_eq : Module.finrank k (∀ v : (Q : Set V), Hloc v.1 ⧸ F.localCond v.1) =
      ∑ v ∈ Q.attach, Module.finrank k (Hloc v.1 ⧸ F.localCond v.1) := by
    rw [Module.finrank_pi_fintype]
    rfl
  omega

/-- **Surjectivity of the Poitou–Tate Pairing**: when `D = k` and `B v` is right-separating at every
`v ∈ Q`, `poitouTatePairing B locDual F Q` is surjective onto the dual of the relative dual Selmer
quotient. -/
theorem poitouTatePairing_surjective_of_separatingRight
    (B : ∀ v : V, Hloc v →ₗ[k] HlocDual v →ₗ[k] k) (locDual : ∀ v : V, HglobDual →ₗ[k] HlocDual v)
    (F : NumberTheory.LinearSelmerStructure k Hloc) (Q : Finset V)
    [∀ v : Q, Module.Finite k (Hloc v.1 ⧸ F.localCond v.1)]
    (hsep : ∀ v ∈ Q, (B v).SeparatingRight) :
    Function.Surjective (NumberTheory.poitouTatePairing B locDual F Q) := by
  classical
  let W := ∀ v : Q, Hloc v.1 ⧸ F.localCond v.1
  let PT := NumberTheory.poitouTatePairing B locDual F Q
  have hflip_inj : Function.Injective PT.flip := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro ybar
    refine Submodule.Quotient.induction_on _ ybar fun y hy ↦ ?_
    rw [Submodule.mem_bot, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap,
      Submodule.coe_subtype, NumberTheory.mem_selmerModule_strictify_iff]
    refine ⟨y.2, fun v₀ hv₀ ↦ hsep v₀ hv₀ (locDual v₀ y.1) fun w ↦ ?_⟩
    let z : ∀ v : Q, Hloc v.1 := fun v ↦ if hv : v.1 = v₀ then hv ▸ w else 0
    have hzero : PT (fun v ↦ Submodule.Quotient.mk (z v)) (Submodule.Quotient.mk y) = 0 := by
      simpa using LinearMap.congr_fun (LinearMap.mem_ker.mp hy)
        (fun v ↦ Submodule.Quotient.mk (z v))
    rw [NumberTheory.poitouTatePairing_apply_mk, Finset.sum_eq_single ⟨v₀, hv₀⟩] at hzero
    · simpa [z] using hzero
    · intro v _ hne
      have hvne : v.1 ≠ v₀ := fun heq ↦ hne (Subtype.ext heq)
      simp [z, hvne]
    · exact fun hmem ↦ (hmem (Finset.mem_attach Q ⟨v₀, hv₀⟩)).elim
  have _ : Module.Finite k W := Module.Finite.pi
  have hPT_eq : PT = PT.flip.dualMap.comp (Module.evalEquiv k W).toLinearMap := by
    ext w ybar
    rfl
  change Function.Surjective PT
  rw [hPT_eq]
  exact (LinearMap.dualMap_surjective_of_injective hflip_inj).comp (Module.evalEquiv k W).surjective

/-- **Greenberg–Wiles Poitou–Tate Dimension Balance**: under global reciprocity, right-separability
on `Q`, and Poitou–Tate exactness `Function.Exact (relaxObstructionMap ...) (poitouTatePairing ..)`,
the primal and dual Selmer dimensions satisfy the subtraction-free Euler characteristic balance. -/
theorem finrank_selmerModule_relax_add_dual_eq (B : ∀ v : V, Hloc v →ₗ[k] HlocDual v →ₗ[k] k)
    (loc : ∀ v : V, Hglob →ₗ[k] Hloc v) (locDual : ∀ v : V, HglobDual →ₗ[k] HlocDual v)
    (F : NumberTheory.LinearSelmerStructure k Hloc) (Q : Finset V)
    [Module.Finite k (NumberTheory.selmerModule loc F)]
    [Module.Finite k (NumberTheory.selmerModule locDual (NumberTheory.dualSelmerStructure B F))]
    [∀ v : Q, Module.Finite k (Hloc v.1 ⧸ F.localCond v.1)]
    (hsep : ∀ v ∈ Q, (B v).SeparatingRight)
    (hexact : Function.Exact (NumberTheory.relaxObstructionMap loc F (Q : Set V))
      (NumberTheory.poitouTatePairing B locDual F Q)) :
    Module.finrank k (NumberTheory.selmerModule loc (F.relax (Q : Set V))) +
        Module.finrank k
          (NumberTheory.selmerModule locDual (NumberTheory.dualSelmerStructure B F)) =
      Module.finrank k (NumberTheory.selmerModule loc F) +
        Module.finrank k (NumberTheory.selmerModule locDual
          (NumberTheory.dualSelmerStructure B (F.relax (Q : Set V)))) +
        ∑ v ∈ Q.attach, Module.finrank k (Hloc v.1 ⧸ F.localCond v.1) := by
  let obs := NumberTheory.relaxObstructionMap loc F (Q : Set V)
  let PT := NumberTheory.poitouTatePairing B locDual F Q
  have _ : Module.Finite k (NumberTheory.selmerModule loc (F.relax (Q : Set V))) :=
    (finrank_selmerModule_relax_le loc F Q).1
  have hle : NumberTheory.selmerModule loc F ≤
      NumberTheory.selmerModule loc (F.relax (Q : Set V)) :=
    NumberTheory.selmerModule_le_relax loc F (Q : Set V)
  let eKer : LinearMap.ker obs ≃ₗ[k] NumberTheory.selmerModule loc F :=
    (LinearEquiv.ofEq _ _ (NumberTheory.ker_relaxObstructionMap loc F (Q : Set V))).trans
      (inclusionComapEquiv hle)
  have hrn_obs := LinearMap.finrank_range_add_finrank_ker obs
  have hker_obs : Module.finrank k (LinearMap.ker obs) =
      Module.finrank k (NumberTheory.selmerModule loc F) := eKer.finrank_eq
  have hrange_ker : Module.finrank k (LinearMap.range obs) =
      Module.finrank k (LinearMap.ker PT) :=
    (LinearEquiv.ofEq (LinearMap.range obs) (LinearMap.ker PT)
      hexact.linearMap_ker_eq.symm).finrank_eq
  have _ : Module.Finite k (∀ v : Q, Hloc v.1 ⧸ F.localCond v.1) := Module.Finite.pi
  have hrn_PT := LinearMap.finrank_range_add_finrank_ker PT
  have hrange_PT : LinearMap.range PT = ⊤ :=
    LinearMap.range_eq_top.mpr (poitouTatePairing_surjective_of_separatingRight B locDual F Q hsep)
  let G_dual := NumberTheory.dualSelmerStructure B F
  let S_dual := NumberTheory.selmerModule locDual G_dual
  let S_str := NumberTheory.selmerModule locDual (G_dual.strictify (Q : Set V))
  let N_sub : Submodule k S_dual := S_str.comap S_dual.subtype
  have hle_dual : S_str ≤ S_dual :=
    NumberTheory.selmerModule_strictify_le locDual G_dual (Q : Set V)
  have hN_dim : Module.finrank k N_sub = Module.finrank k
      (NumberTheory.selmerModule locDual
        (NumberTheory.dualSelmerStructure B (F.relax (Q : Set V)))) := by
    rw [NumberTheory.dualSelmerStructure_relax_of_separatingRight B F hsep]
    exact (inclusionComapEquiv hle_dual).finrank_eq
  have hquot_dim : Module.finrank k (S_dual ⧸ N_sub) + Module.finrank k N_sub =
      Module.finrank k (NumberTheory.selmerModule locDual (NumberTheory.dualSelmerStructure B F)) :=
    Submodule.finrank_quotient_add_finrank N_sub
  have hrange_PT_dim :
      Module.finrank k (LinearMap.range PT) = Module.finrank k (S_dual ⧸ N_sub) := by
    rw [hrange_PT, finrank_top]
    exact Subspace.dual_finrank_eq
  have hW_dim : Module.finrank k (∀ v : Q, Hloc v.1 ⧸ F.localCond v.1) =
      ∑ v ∈ Q.attach, Module.finrank k (Hloc v.1 ⧸ F.localCond v.1) := by
    rw [Module.finrank_pi_fintype]
    rfl
  rw [hrange_ker, hker_obs] at hrn_obs
  rw [hrange_PT_dim, hW_dim] at hrn_PT
  rw [hN_dim] at hquot_dim
  omega

/-- Specialization of Greenberg–Wiles dimension balance to a `IsTaylorWilesKillSet` set `Q`. -/
theorem finrank_selmerModule_relax_of_isTaylorWilesKillSet
    {B : ∀ v : V, Hloc v →ₗ[k] HlocDual v →ₗ[k] k}
    {loc : ∀ v : V, Hglob →ₗ[k] Hloc v} {locDual : ∀ v : V, HglobDual →ₗ[k] HlocDual v}
    {F : NumberTheory.LinearSelmerStructure k Hloc} {Q : Finset V}
    [Module.Finite k (NumberTheory.selmerModule loc F)]
    [Module.Finite k (NumberTheory.selmerModule locDual (NumberTheory.dualSelmerStructure B F))]
    [∀ v : Q, Module.Finite k (Hloc v.1 ⧸ F.localCond v.1)]
    (hTW : IsTaylorWilesKillSet B loc locDual F Q)
    (hexact : Function.Exact (NumberTheory.relaxObstructionMap loc F (Q : Set V))
      (NumberTheory.poitouTatePairing B locDual F Q)) :
    Module.finrank k (NumberTheory.selmerModule loc (F.relax (Q : Set V))) +
        Module.finrank k
          (NumberTheory.selmerModule locDual (NumberTheory.dualSelmerStructure B F)) =
      Module.finrank k (NumberTheory.selmerModule loc F) +
        ∑ v ∈ Q.attach, Module.finrank k (Hloc v.1 ⧸ F.localCond v.1) := by
  have hbal := finrank_selmerModule_relax_add_dual_eq B loc locDual F Q hTW.separatingRight hexact
  rw [finrank_selmerModule_dual_relax_eq_zero hTW, add_zero] at hbal
  exact hbal

/-- **Balanced Greenberg–Wiles / CHT Generator Count**: when `F` is balanced
(`finrank S = finrank S_dual`) and `Q` satisfies `IsTaylorWilesKillSet` with exact
Poitou–Tate sequence, `finrank (selmerModule loc (F.relax Q))` equals the sum of local quotient
dimensions over `Q`. -/
theorem finrank_selmerModule_relax_of_balanced_isTaylorWilesKillSet
    {B : ∀ v : V, Hloc v →ₗ[k] HlocDual v →ₗ[k] k} {loc : ∀ v : V, Hglob →ₗ[k] Hloc v}
    {locDual : ∀ v : V, HglobDual →ₗ[k] HlocDual v} {F : NumberTheory.LinearSelmerStructure k Hloc}
    {Q : Finset V} [Module.Finite k (NumberTheory.selmerModule loc F)]
    [Module.Finite k (NumberTheory.selmerModule locDual (NumberTheory.dualSelmerStructure B F))]
    [∀ v : Q, Module.Finite k (Hloc v.1 ⧸ F.localCond v.1)]
    (hTW : IsTaylorWilesKillSet B loc locDual F Q)
    (hexact : Function.Exact (NumberTheory.relaxObstructionMap loc F (Q : Set V))
      (NumberTheory.poitouTatePairing B locDual F Q))
    (hbal : Module.finrank k (NumberTheory.selmerModule loc F) =
      Module.finrank k (NumberTheory.selmerModule locDual (NumberTheory.dualSelmerStructure B F))) :
    Module.finrank k (NumberTheory.selmerModule loc (F.relax (Q : Set V))) =
      ∑ v ∈ Q.attach, Module.finrank k (Hloc v.1 ⧸ F.localCond v.1) := by
  have h := finrank_selmerModule_relax_of_isTaylorWilesKillSet hTW hexact
  omega

end FieldSelmer
end GlobalDualSelmerAnnihilation

/-! ### 4. Concrete arithmetic instantiations and repeated-eigenvalue sharpness -/

section ConcreteProducersAndSharpness

/-- Primality certificate for `ZMod 5` field structure in concrete Taylor–Wiles instantiations. -/
theorem fact_prime_five : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

attribute [local instance] fact_prime_five

/-- Diagonal Frobenius unit `diag(1, 2)` in `GL_2(DualNumber (ZMod 5))`. -/
@[expose] def zmodFiveFrobUnit : Matrix.GeneralLinearGroup (Fin 2) (DualNumber (ZMod 5)) where
  val := Matrix.diagonal ![1, 2]
  inv := Matrix.diagonal ![1, (3 : DualNumber (ZMod 5))]
  val_inv := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    refine congrArg Matrix.diagonal (funext fun i ↦ ?_)
    fin_cases i
    · exact TrivSqZeroExt.ext (by simp) (by simp)
    · exact TrivSqZeroExt.ext (by change (2 : ZMod 5) * 3 = 1; rfl)
        (by change (2 : ZMod 5) * 0 + 0 * 3 = 0; simp)
  inv_val := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    refine congrArg Matrix.diagonal (funext fun i ↦ ?_)
    fin_cases i
    · exact TrivSqZeroExt.ext (by simp) (by simp)
    · exact TrivSqZeroExt.ext (by change (3 : ZMod 5) * 2 = 1; rfl)
        (by change (3 : ZMod 5) * 0 + 0 * 2 = 0; simp)

/-- Tame cyclic inertia homomorphism `Multiplicative (ZMod 5) →* GL_2(DualNumber (ZMod 5))` acting
on the `(0, 0)` entry via `δ ↦ 1 + toAdd(δ) • ε`. -/
@[expose] def zmodFiveInertiaHom :
    Multiplicative (ZMod 5) →* Matrix.GeneralLinearGroup (Fin 2) (DualNumber (ZMod 5)) where
  toFun δ := Matrix.GeneralLinearGroup.oneAddEps (Matrix.single 0 0 (Multiplicative.toAdd δ))
  map_one' := by simp
  map_mul' δ₁ δ₂ := by
    rw [← Matrix.GeneralLinearGroup.oneAddEps_add, toAdd_mul, Matrix.single_add]

/-- Concrete rank-`2` residually unramified Taylor–Wiles local lift over `DualNumber (ZMod 5)` with
distinct Frobenius eigenvalues `(1, 2)` and cyclic order-`5` inertia `Multiplicative (ZMod 5)`. -/
@[expose] def zmodFiveTaylorWilesLift :
    (Multiplicative (ZMod 5) × Multiplicative ℤ) →*
      Matrix.GeneralLinearGroup (Fin 2) (DualNumber (ZMod 5)) where
  toFun p := zmodFiveInertiaHom p.1 * zmodFiveFrobUnit ^ Multiplicative.toAdd p.2
  map_one' := by simp
  map_mul' p₁ p₂ := by
    have hcomm : ∀ (δ : Multiplicative (ZMod 5)) (m : ℤ),
        Commute (zmodFiveInertiaHom δ) (zmodFiveFrobUnit ^ m) := fun δ m ↦ by
      refine Commute.zpow_right ?_ m
      apply Units.ext
      rw [Units.val_mul, Units.val_mul]
      have hdiag : (zmodFiveInertiaHom δ).val.IsDiag := fun i j hij ↦ by
        fin_cases i
        · fin_cases j
          · exact absurd rfl hij
          · simp [zmodFiveInertiaHom]
        · fin_cases j
          · simp [zmodFiveInertiaHom]
          · exact absurd rfl hij
      change (zmodFiveInertiaHom δ).val * Matrix.diagonal ![1, 2] =
        Matrix.diagonal ![1, 2] * (zmodFiveInertiaHom δ).val
      apply Matrix.ext
      intro i j
      by_cases hij : i = j
      · subst hij
        rw [Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm]
      · rw [Matrix.mul_diagonal, Matrix.diagonal_mul, hdiag hij, zero_mul, mul_zero]
    change zmodFiveInertiaHom (p₁ * p₂).1 * zmodFiveFrobUnit ^ Multiplicative.toAdd (p₁ * p₂).2 =
      (zmodFiveInertiaHom p₁.1 * zmodFiveFrobUnit ^ Multiplicative.toAdd p₁.2) *
        (zmodFiveInertiaHom p₂.1 * zmodFiveFrobUnit ^ Multiplicative.toAdd p₂.2)
    rw [Prod.fst_mul, Prod.snd_mul, map_mul, toAdd_mul, _root_.zpow_add]
    calc zmodFiveInertiaHom p₁.1 * zmodFiveInertiaHom p₂.1 *
          (zmodFiveFrobUnit ^ Multiplicative.toAdd p₁.2 *
            zmodFiveFrobUnit ^ Multiplicative.toAdd p₂.2)
        = zmodFiveInertiaHom p₁.1 *
            (zmodFiveInertiaHom p₂.1 * zmodFiveFrobUnit ^ Multiplicative.toAdd p₁.2) *
            zmodFiveFrobUnit ^ Multiplicative.toAdd p₂.2 := by simp only [mul_assoc]
      _ = (zmodFiveInertiaHom p₁.1 * zmodFiveFrobUnit ^ Multiplicative.toAdd p₁.2) *
            (zmodFiveInertiaHom p₂.1 * zmodFiveFrobUnit ^ Multiplicative.toAdd p₂.2) := by
              rw [(hcomm p₂.1 (Multiplicative.toAdd p₁.2)).eq]
              simp only [mul_assoc]

/-- The concrete local lift `zmodFiveTaylorWilesLift` has distinct residual Frobenius eigenvalues
`(1, 2)` in `ZMod 5`, trivial residual inertia, and nontrivial `0`-th Taylor–Wiles inertial
character `taylorWilesInertialChar ... 0 ≠ 1`. -/
theorem taylorWilesInertialChar_zmodFive_ne_one :
    let A := ArtinLocalAlg.dualNumbers (ZMod 5) (ZMod 5)
    let ρ : (Multiplicative (ZMod 5) × Multiplicative ℤ) →*
        Matrix.GeneralLinearGroup (Fin 2) A.obj.left := zmodFiveTaylorWilesLift
    ∃ (hφ : (ρ (1, Multiplicative.ofAdd 1)).val =
        Matrix.diagonal (![1, 2] : Fin 2 → A.obj.left))
      (hα : Function.Injective
        (A.augmentation.toRingHom ∘ (![1, 2] : Fin 2 → A.obj.left))),
      (∀ δ : Multiplicative (ZMod 5),
        Matrix.GeneralLinearGroup.map A.augmentation.toRingHom (ρ (δ, 1)) = 1) ∧
      taylorWilesInertialChar A.augmentation_surjective ρ hφ hα 0 ≠ 1 := by
  let A := ArtinLocalAlg.dualNumbers (ZMod 5) (ZMod 5)
  let ρ : (Multiplicative (ZMod 5) × Multiplicative ℤ) →*
      Matrix.GeneralLinearGroup (Fin 2) A.obj.left := zmodFiveTaylorWilesLift
  have hφ : (ρ (1, Multiplicative.ofAdd 1)).val =
      Matrix.diagonal (![1, 2] : Fin 2 → A.obj.left) := by
    change (zmodFiveInertiaHom 1 * zmodFiveFrobUnit ^ (1 : ℤ)).val = _
    rw [map_one, one_mul, zpow_one]
    rfl
  have hπ_eq : A.augmentation = TrivSqZeroExt.fstHom (ZMod 5) (ZMod 5) (ZMod 5) :=
    ArtinLocalAlg.augmentation_dualNumbers
  have hα : Function.Injective
      (A.augmentation.toRingHom ∘ (![1, 2] : Fin 2 → A.obj.left)) := fun i j hij ↦ by
    fin_cases i
    · fin_cases j
      · rfl
      · exfalso
        change A.augmentation 1 = A.augmentation 2 at hij
        rw [hπ_eq] at hij
        change (1 : ZMod 5) = 2 at hij
        cases hij
    · fin_cases j
      · exfalso
        change A.augmentation 2 = A.augmentation 1 at hij
        rw [hπ_eq] at hij
        change (2 : ZMod 5) = 1 at hij
        cases hij
      · rfl
  refine ⟨hφ, hα, fun δ ↦ ?_, fun hchar ↦ ?_⟩
  · have hρ1 : ρ (δ, 1) = zmodFiveInertiaHom δ := mul_one (zmodFiveInertiaHom δ)
    have hmap : Matrix.GeneralLinearGroup.map (R := DualNumber (ZMod 5))
        (A.augmentation.toRingHom : DualNumber (ZMod 5) →+* ZMod 5)
        (zmodFiveInertiaHom δ) = 1 := by
      rw [congrArg AlgHom.toRingHom hπ_eq]
      exact Matrix.GeneralLinearGroup.map_fstHom_oneAddEps _
    exact (congrArg (Matrix.GeneralLinearGroup.map A.augmentation.toRingHom) hρ1).trans hmap
  · let δ₁ : Multiplicative (ZMod 5) := Multiplicative.ofAdd 1
    have hval : (taylorWilesInertialChar A.augmentation_surjective ρ hφ hα 0 δ₁ : A.obj.left) = 1 :=
      by rw [hchar, MonoidHom.one_apply, Units.val_one]
    rw [val_taylorWilesInertialChar_apply] at hval
    have hsnd : TrivSqZeroExt.snd ((zmodFiveInertiaHom δ₁ * 1).val 0 0) =
        TrivSqZeroExt.snd (1 : DualNumber (ZMod 5)) := congrArg TrivSqZeroExt.snd hval
    rw [mul_one] at hsnd
    simp [zmodFiveInertiaHom, δ₁] at hsnd

/-- Signed two-place local pairing family on `ZMod 5` indexed by `Bool`. -/
@[expose] def signedZModFivePairing (b : Bool) : ZMod 5 →ₗ[ZMod 5] ZMod 5 →ₗ[ZMod 5] ZMod 5 :=
  if b then LinearMap.mul (ZMod 5) (ZMod 5) else -LinearMap.mul (ZMod 5) (ZMod 5)

/-- **Concrete Producer 1 (`isTaylorWilesKillSet_signedZModFive`)**: unconditional
`IsTaylorWilesKillSet` over `ZMod 5` on `Bool` killing the `1`-dimensional dual Selmer module
of `strictSelmerStructure` via `Q = {true}`. -/
theorem isTaylorWilesKillSet_signedZModFive :
    IsTaylorWilesKillSet signedZModFivePairing
      (fun _ : Bool ↦ (LinearMap.id : ZMod 5 →ₗ[ZMod 5] ZMod 5))
      (fun _ : Bool ↦ (LinearMap.id : ZMod 5 →ₗ[ZMod 5] ZMod 5))
      (NumberTheory.strictSelmerStructure :
        NumberTheory.LinearSelmerStructure (ZMod 5) (fun _ : Bool ↦ ZMod 5))
      ({true} : Finset Bool) := by
  rw [isTaylorWilesKillSet_iff]
  refine ⟨fun x y ↦ ⟨Set.toFinite _, ?_⟩, fun b _ y hy ↦ ?_,
    fun ψ _ hvan ↦ hvan true (Finset.mem_singleton_self true)⟩
  · rw [finsum_eq_sum_of_fintype]
    simp [signedZModFivePairing]
  · have h1 := hy 1
    cases b
    · simpa [signedZModFivePairing] using h1
    · simpa [signedZModFivePairing] using h1

/-- Signed hyperbolic two-place local pairing family on `ℚ × ℚ` indexed by `Bool`. -/
@[expose] def hyperbolicRatPairing (b : Bool) : (ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ) →ₗ[ℚ] ℚ :=
  let p₁ : (ℚ × ℚ) →ₗ[ℚ] ℚ := LinearMap.fst ℚ ℚ ℚ
  let p₂ : (ℚ × ℚ) →ₗ[ℚ] ℚ := LinearMap.snd ℚ ℚ ℚ
  let H : (ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ) →ₗ[ℚ] ℚ :=
    ((LinearMap.mul ℚ ℚ).comp p₁).compl₂ p₂ + ((LinearMap.mul ℚ ℚ).comp p₂).compl₂ p₁
  if b then H else -H

/-- First-coordinate Lagrangian Selmer structure `ℚ × {0}` on `ℚ × ℚ` indexed by `Bool`. -/
@[expose]
def firstCoordRatSelmer : NumberTheory.LinearSelmerStructure ℚ (fun _ : Bool ↦ ℚ × ℚ) where
  localCond _ := LinearMap.ker (LinearMap.snd ℚ ℚ ℚ)

/-- **Concrete Producer 2 (`isTaylorWilesKillSet_hyperbolicRat`)**: unconditional balanced
`IsTaylorWilesKillSet` over `ℚ` on `Bool` for `firstCoordRatSelmer` at `Q = {true}`. -/
theorem isTaylorWilesKillSet_hyperbolicRat :
    IsTaylorWilesKillSet hyperbolicRatPairing
      (fun _ : Bool ↦ (LinearMap.id : (ℚ × ℚ) →ₗ[ℚ] ℚ × ℚ))
      (fun _ : Bool ↦ (LinearMap.id : (ℚ × ℚ) →ₗ[ℚ] ℚ × ℚ))
      firstCoordRatSelmer ({true} : Finset Bool) := by
  rw [isTaylorWilesKillSet_iff]
  refine ⟨fun x y ↦ ⟨Set.toFinite _, ?_⟩, ?_,
    fun ψ _ hvan ↦ hvan true (Finset.mem_singleton_self true)⟩
  · rw [finsum_eq_sum_of_fintype]
    simp [hyperbolicRatPairing]
  · rintro b _ ⟨y₁, y₂⟩ hy
    have h01 := hy (0, 1)
    have h10 := hy (1, 0)
    cases b
    · exact Prod.ext (by simpa [hyperbolicRatPairing] using h01)
        (by simpa [hyperbolicRatPairing] using h10)
    · exact Prod.ext (by simpa [hyperbolicRatPairing] using h01)
        (by simpa [hyperbolicRatPairing] using h10)

/-- Joint concrete instantiation of the balanced Greenberg–Wiles Poitou–Tate hypotheses on
`firstCoordRatSelmer` over `ℚ`: `finrank S = finrank S_dual = 1`, exactness of
`(relaxObstructionMap, poitouTatePairing)` at `Q = {true}`, vanishing of the relaxed dual Selmer
space, and `finrank S_relax = 1`. -/
theorem balanced_greenbergWiles_hyperbolicRat :
    let loc : ∀ _ : Bool, (ℚ × ℚ) →ₗ[ℚ] ℚ × ℚ := fun _ ↦ LinearMap.id
    let Q : Finset Bool := {true}
    firstCoordRatSelmer.IsLagrangian hyperbolicRatPairing ∧
      Module.finrank ℚ (NumberTheory.selmerModule loc firstCoordRatSelmer) = 1 ∧
      Module.finrank ℚ (NumberTheory.selmerModule loc
          (NumberTheory.dualSelmerStructure hyperbolicRatPairing firstCoordRatSelmer)) = 1 ∧
      Function.Exact (NumberTheory.relaxObstructionMap loc firstCoordRatSelmer (Q : Set Bool))
        (NumberTheory.poitouTatePairing hyperbolicRatPairing loc firstCoordRatSelmer Q) ∧
      NumberTheory.selmerModule loc (NumberTheory.dualSelmerStructure hyperbolicRatPairing
          (firstCoordRatSelmer.relax (Q : Set Bool))) = ⊥ ∧
      Module.finrank ℚ
          (NumberTheory.selmerModule loc (firstCoordRatSelmer.relax (Q : Set Bool))) = 1 := by
  let loc : ∀ _ : Bool, (ℚ × ℚ) →ₗ[ℚ] ℚ × ℚ := fun _ ↦ LinearMap.id
  let Q : Finset Bool := {true}
  have hlag : firstCoordRatSelmer.IsLagrangian hyperbolicRatPairing := by
    rw [NumberTheory.LinearSelmerStructure.isLagrangian_iff]
    ext b ⟨y₁, y₂⟩
    constructor
    · intro hy
      have hy₂ : y₂ = 0 := by simpa [firstCoordRatSelmer] using hy
      subst hy₂
      cases b
      · simp [hyperbolicRatPairing, firstCoordRatSelmer]
      · simp [hyperbolicRatPairing, firstCoordRatSelmer]
    · intro hy
      have h10 := (NumberTheory.mem_dualSelmerStructure_localCond_iff hyperbolicRatPairing
        firstCoordRatSelmer b).mp hy (1, 0) (by simp [firstCoordRatSelmer])
      cases b
      · simpa [hyperbolicRatPairing, firstCoordRatSelmer] using h10
      · simpa [hyperbolicRatPairing, firstCoordRatSelmer] using h10
  have hsel_eq : NumberTheory.selmerModule loc firstCoordRatSelmer =
      LinearMap.ker (LinearMap.snd ℚ ℚ ℚ) := by
    ext ⟨x₁, x₂⟩
    simp [loc, firstCoordRatSelmer]
  have hdim_fst : Module.finrank ℚ (LinearMap.ker (LinearMap.snd ℚ ℚ ℚ)) = 1 := by
    let e : ℚ ≃ₗ[ℚ] LinearMap.ker (LinearMap.snd ℚ ℚ ℚ) :=
      { toFun := fun c ↦ ⟨(c, 0), rfl⟩, invFun := fun x ↦ x.1.1
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨⟨_, x₂⟩, hx⟩ ↦ by
          have hx₂ : x₂ = 0 := hx
          subst hx₂
          rfl
        map_add' := fun _ _ ↦ Subtype.ext (Prod.ext rfl (by simp))
        map_smul' := fun _ _ ↦ Subtype.ext (Prod.ext (by simp) (by simp)) }
    rw [← e.finrank_eq, Module.finrank_self]
  have hdimS : Module.finrank ℚ (NumberTheory.selmerModule loc firstCoordRatSelmer) = 1 := by
    rw [hsel_eq, hdim_fst]
  have hdimDual : Module.finrank ℚ (NumberTheory.selmerModule loc
      (NumberTheory.dualSelmerStructure hyperbolicRatPairing firstCoordRatSelmer)) = 1 := by
    rw [← hlag, hdimS]
  have hrelax_eq : NumberTheory.selmerModule loc (firstCoordRatSelmer.relax (Q : Set Bool)) =
      LinearMap.ker (LinearMap.snd ℚ ℚ ℚ) := by
    ext ⟨x₁, x₂⟩
    rw [NumberTheory.mem_selmerModule_relax_iff]
    refine ⟨fun h ↦ h false (by simp [Q]), fun hx b hb ↦ ?_⟩
    cases b
    · exact hx
    · exact absurd (Finset.mem_coe.mpr (Finset.mem_singleton_self true)) hb
  have hexact :
      Function.Exact (NumberTheory.relaxObstructionMap loc firstCoordRatSelmer (Q : Set Bool))
        (NumberTheory.poitouTatePairing hyperbolicRatPairing loc firstCoordRatSelmer Q) := by
    rw [LinearMap.exact_iff]
    refine le_antisymm (fun w hw ↦ ?_)
      (NumberTheory.range_relaxObstructionMap_le_ker_poitouTatePairing
        isTaylorWilesKillSet_hyperbolicRat.globalReciprocity firstCoordRatSelmer Q)
    rw [LinearMap.mem_ker] at hw
    obtain ⟨⟨x₁, x₂⟩, hx⟩ :=
      Submodule.Quotient.mk_surjective _ (w ⟨true, Finset.mem_singleton_self true⟩)
    have hsub : w = fun (v : Q) ↦ Submodule.Quotient.mk ((fun (_ : Bool) ↦ (x₁, x₂)) v.1) := by
      ext ⟨b, hb⟩
      have hb_eq : b = true := Finset.mem_singleton.mp hb
      subst hb_eq
      exact hx.symm
    let y₀ : NumberTheory.selmerModule loc
        (NumberTheory.dualSelmerStructure hyperbolicRatPairing firstCoordRatSelmer) :=
      ⟨(1, 0), by
        rw [← hlag, hsel_eq]
        rfl⟩
    have hpair : NumberTheory.poitouTatePairing hyperbolicRatPairing loc firstCoordRatSelmer Q w
        (Submodule.Quotient.mk y₀) = 0 := by
      rw [hw]
      rfl
    rw [hsub, NumberTheory.poitouTatePairing_apply_mk_of_pi hyperbolicRatPairing loc
      firstCoordRatSelmer Q (fun _ ↦ (x₁, x₂)) y₀] at hpair
    have hx₂ : x₂ = 0 := by
      simpa [Q, y₀, loc, hyperbolicRatPairing] using hpair
    have hw0 : w = 0 := by
      ext ⟨b, hb⟩
      have hb_eq : b = true := Finset.mem_singleton.mp hb
      subst hb_eq
      rw [← hx, hx₂, Pi.zero_apply, Submodule.Quotient.mk_eq_zero]
      rfl
    rw [hw0]
    exact (LinearMap.range _).zero_mem
  refine ⟨hlag, hdimS, hdimDual, hexact,
    selmerModule_dual_relax_eq_bot isTaylorWilesKillSet_hyperbolicRat, ?_⟩
  rw [hrelax_eq, hdim_fst]

/-- The upper-triangular unipotent dual-number matrix `![![1, ε], ![0, 1]]` over `DualNumber k`. -/
@[expose]
def unipotentDualNumberMatrix (k : Type*) [CommRing k] : Matrix (Fin 2) (Fin 2) (DualNumber k) :=
  ![![1, DualNumber.eps], ![0, 1]]

/-- **Repeated-Eigenvalue Sharpness**: for any field `k`, `unipotentDualNumberMatrix k` commutes
with `Matrix.diagonal (fun _ : Fin 2 ↦ 1)` over `DualNumber k` and defines a residually trivial
local lift `(Multiplicative ℤ × Multiplicative ℤ) →* GL_2(DualNumber k)` with Frobenius image
`diagonal (fun _ ↦ 1)`, yet is not diagonal. -/
theorem mem_centralizer_diagonal_and_not_isDiag_unipotentDualNumber (k : Type*) [Field k] :
    unipotentDualNumberMatrix k ∈
        centralizerSubmodule (Matrix.diagonal (fun _ : Fin 2 ↦ (1 : DualNumber k))) ∧
      ¬ (unipotentDualNumberMatrix k).IsDiag ∧
      ∃ ρ : (Multiplicative ℤ × Multiplicative ℤ) →*
          Matrix.GeneralLinearGroup (Fin 2) (DualNumber k),
        (ρ (1, Multiplicative.ofAdd 1)).val =
            Matrix.diagonal (fun _ : Fin 2 ↦ (1 : DualNumber k)) ∧
          (ρ (Multiplicative.ofAdd 1, 1)).val = unipotentDualNumberMatrix k := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.diagonal_one, mem_centralizerSubmodule_iff, Matrix.one_mul, Matrix.mul_one]
  · intro hdiag
    have h01 : unipotentDualNumberMatrix k 0 1 = 0 := hdiag Fin.zero_ne_one
    have hsnd : TrivSqZeroExt.snd (unipotentDualNumberMatrix k 0 1) = 0 := by
      rw [h01]
      rfl
    exact one_ne_zero (rfl.trans hsnd : (1 : k) = 0)
  · let ρ : (Multiplicative ℤ × Multiplicative ℤ) →*
        Matrix.GeneralLinearGroup (Fin 2) (DualNumber k) :=
      { toFun := fun p ↦ Matrix.GeneralLinearGroup.oneAddEps
          (Multiplicative.toAdd p.1 • Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : k))
        map_one' := by simp
        map_mul' := fun p₁ p₂ ↦ by
          rw [← Matrix.GeneralLinearGroup.oneAddEps_add, Prod.fst_mul, toAdd_mul, add_smul] }
    refine ⟨ρ, by simp [ρ, Matrix.diagonal_one], ?_⟩
    apply Matrix.ext
    intro i j
    fin_cases i
    · fin_cases j
      · exact TrivSqZeroExt.ext (by simp [ρ, unipotentDualNumberMatrix])
          (by simp [ρ, unipotentDualNumberMatrix])
      · exact TrivSqZeroExt.ext (by simp [ρ, unipotentDualNumberMatrix])
          (by simp [ρ, unipotentDualNumberMatrix])
    · fin_cases j
      · exact TrivSqZeroExt.ext (by simp [ρ, unipotentDualNumberMatrix])
          (by simp [ρ, unipotentDualNumberMatrix])
      · exact TrivSqZeroExt.ext (by simp [ρ, unipotentDualNumberMatrix])
          (by simp [ρ, unipotentDualNumberMatrix])

/-- Existential sharpness witness showing necessity of `Function.Injective (π ∘ α)` in
`mem_centralizer_diagonal_iff_isDiag`: over `DualNumber k` with surjective residue map `π`, there
exist `α : Fin 2 → DualNumber k` and `U : Matrix (Fin 2) (Fin 2) (DualNumber k)` commuting with
`Matrix.diagonal α` such that `¬ U.IsDiag`. -/
theorem exists_mem_centralizer_diagonal_not_isDiag (k : Type*) [Field k] :
    ∃ (α : Fin 2 → DualNumber k) (U : Matrix (Fin 2) (Fin 2) (DualNumber k)),
      ¬ Function.Injective ((ArtinLocalAlg.dualNumbers k k).augmentation ∘ α) ∧
        U ∈ centralizerSubmodule (Matrix.diagonal α) ∧ ¬ U.IsDiag := by
  obtain ⟨hcomm, hnot, _⟩ := mem_centralizer_diagonal_and_not_isDiag_unipotentDualNumber k
  refine ⟨fun _ ↦ 1, unipotentDualNumberMatrix k, ?_, hcomm, hnot⟩
  intro hinj
  exact Fin.zero_ne_one (hinj rfl)

end ConcreteProducersAndSharpness

end PaperLib.GaloisDeformation
