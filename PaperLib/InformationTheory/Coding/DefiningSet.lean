/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.GeneralizedHammingWeight.Hierarchy
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.RingTheory.Trace.Basic

/-!
# Defining-Set Linear Codes and Generalized Hamming Weights

This module develops defining-set linear codes `C_D ≤ (D → F)` induced by a bilinear form `B` on
an `F`-vector space `V` and a finite defining set `D ⊆ V`, product and pair finite-field trace
bilinear forms over `ZMod p`, orthogonal-complement dimension and double-orthogonal identities, and
the orthogonal-complement formula for the generalized Hamming weights `d_r(C_D)` in terms of
intersections of `D` with subspaces of codimension `r`, all proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `Coding.definingSetLinearMap`: the evaluation linear map `x ↦ (y ↦ B x y.1)` from `V` to
  `D → F`.
* `Coding.definingSetCode`: the defining-set linear code
  `LinearMap.range (definingSetLinearMap B D)`.
* `Coding.prodTraceBilin`: the product trace bilinear form
  `(x, y) ↦ ∑ i, Algebra.trace (ZMod p) (E i) (x i * y i)` on `∀ i, E i`.
* `Coding.pairTraceBilin`: the pair trace bilinear form
  `((x₁, x₂), (y₁, y₂)) ↦ Algebra.trace (ZMod p) E₁ (x₁ * y₁) +`
  `Algebra.trace (ZMod p) E₂ (x₂ * y₂)` on `E₁ × E₂`.
* `Coding.orthogonalOrderIso`: the order isomorphism `Submodule F V ≃o (Submodule F V)ᵒᵈ` given by
  `H ↦ B.orthogonal H` for a nondegenerate symmetric bilinear form `B`.

## Main results

* `Coding.definingSetLinearMap_def`, `Coding.definingSetLinearMap_apply`,
  `Coding.definingSetCode_def`, `Coding.mem_definingSetCode_iff`: basic evaluations and membership
  characterization for defining-set linear codes.
* `Coding.prodTraceBilin_def`, `Coding.prodTraceBilin_apply`, `Coding.prodTraceBilin_symm`,
  `Coding.prodTraceBilin_nondegenerate`, `Coding.pairTraceBilin_def`, `Coding.pairTraceBilin_apply`,
  `Coding.pairTraceBilin_symm`, `Coding.pairTraceBilin_nondegenerate`: evaluation, symmetry, and
  nondegeneracy of finite-field product and pair trace bilinear forms.
* `Coding.finrank_add_finrank_orthogonal_eq`, `Coding.orthogonal_orthogonal_eq`,
  `Coding.orthogonalOrderIso_apply`, `Coding.orthogonalOrderIso_symm_apply`: orthogonal-complement
  dimension identity, double-orthogonal involution, and evaluation equations.
* `Coding.subcodeSupport_definingSetCode_eq_univ`,
  `Coding.sub_le_generalizedHammingWeight_definingSetCode_iff`,
  `Coding.le_generalizedHammingWeight_definingSetCode_iff`,
  `Coding.generalizedHammingWeight_definingSetCode_le_iff`,
  `Coding.generalizedHammingWeight_definingSetCode_eq_sub_sSup`,
  `Coding.generalizedHammingWeight_definingSetCode_eq_sub_sup`: full coordinate support when
  `0 ∉ D`, lower/upper bound equivalences, and supremum formulas for `d_r(C_D)`.
* `Coding.definingSetCode_zmod_three_prod_witness`: non-vacuity witness on `ZMod 3 × ZMod 3` with
  `pairTraceBilin`, realizing a `[4, 2, 3]_3` defining-set code with `d₁ = 3` and `d₂ = 4`.

## References

* C. Ding and H. Niederreiter, *Cyclotomic linear codes of order 3*, IEEE Transactions on
  Information Theory **53** (2007), no. 6, 2274–2277, `doi:10.1109/tit.2007.896886`.
* W. C. Huffman and V. Pless, *Fundamentals of Error-Correcting Codes*, Cambridge University Press,
  2003, `ISBN 978-0-521-78280-7`.
* F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*, North-Holland,
  1977, `doi:10.1016/s0924-6509(08)x7030-8`, `ISBN 0-444-85193-3`.
* M. A. Tsfasman and S. G. Vlăduț, *Geometric approach to higher weights*, IEEE Transactions on
  Information Theory **41** (1995), no. 6, 1564–1588, `doi:10.1109/18.476213`.
* V. K. Wei, *Generalized Hamming weights for linear codes*, IEEE Transactions on Information
  Theory **37** (1991), no. 5, 1412–1418, `doi:10.1109/18.133259`.

## Tags

coding theory, defining-set code, trace bilinear form, orthogonal complement,
generalized Hamming weight
-/

public section

namespace Coding

open TauCeti

/-! ### Defining-set evaluation maps and codes -/

section DefiningSet

variable {F V : Type*} [CommSemiring F] [AddCommMonoid V] [Module F V]

/-- The evaluation linear map `V →ₗ[F] (D → F)` associated to a bilinear form `B` on `V` and a
finite defining set `D ⊆ V`, sending `x ∈ V` to `(y ↦ B x y.1)` on `y : D`. -/
@[expose] def definingSetLinearMap (B : LinearMap.BilinForm F V) (D : Finset V) :
    V →ₗ[F] (D → F) where
  toFun x y := B x y.1
  map_add' x₁ x₂ := by ext y; simp
  map_smul' c x := by ext y; simp

/-- Definitional expansion of `Coding.definingSetLinearMap`. -/
theorem definingSetLinearMap_def (B : LinearMap.BilinForm F V) (D : Finset V) :
    definingSetLinearMap B D =
      { toFun := fun x y ↦ B x y.1
        map_add' := fun x₁ x₂ ↦ by ext y; simp
        map_smul' := fun c x ↦ by ext y; simp } :=
  rfl

/-- Pointwise evaluation of `definingSetLinearMap B D` at `x : V` and `y : D`. -/
@[simp, grind =]
theorem definingSetLinearMap_apply (B : LinearMap.BilinForm F V) (D : Finset V)
    (x : V) (y : D) :
    definingSetLinearMap B D x y = B x y.1 :=
  rfl

/-- The defining-set linear code `C_D ≤ (D → F)` associated to a bilinear form `B` on `V` and a
finite defining set `D ⊆ V`, defined as the range of `definingSetLinearMap B D`. -/
@[expose] def definingSetCode (B : LinearMap.BilinForm F V) (D : Finset V) : LinearCode F D :=
  LinearMap.range (definingSetLinearMap B D)

/-- Definitional expansion of `Coding.definingSetCode`. -/
theorem definingSetCode_def (B : LinearMap.BilinForm F V) (D : Finset V) :
    definingSetCode B D = LinearMap.range (definingSetLinearMap B D) :=
  rfl

/-- Membership characterization for `definingSetCode B D`: a word `c : D → F` belongs to
`definingSetCode B D` if and only if `c = fun y : D ↦ B x y.1` for some `x : V`. -/
@[simp, grind =]
theorem mem_definingSetCode_iff (B : LinearMap.BilinForm F V) (D : Finset V) (c : D → F) :
    c ∈ definingSetCode B D ↔ ∃ x : V, (fun y : D ↦ B x y.1) = c :=
  Iff.rfl

end DefiningSet

/-! ### Product and pair finite-field trace bilinear forms -/

section TraceBilinearForms

/-- The product trace bilinear form on `∀ i, E i` over `ZMod p`, sending `(x, y)` to
`∑ i, Algebra.trace (ZMod p) (E i) (x i * y i)`. -/
@[expose] noncomputable def prodTraceBilin (p : ℕ) [Fact p.Prime] {κ : Type*} [Fintype κ]
    (E : κ → Type*) [∀ i, Field (E i)] [∀ i, Algebra (ZMod p) (E i)] :
    LinearMap.BilinForm (ZMod p) (∀ i, E i) :=
  LinearMap.mk₂ (ZMod p)
    (fun x y : ∀ i, E i ↦ ∑ i, Algebra.trace (ZMod p) (E i) (x i * y i))
    (fun x₁ x₂ y ↦ by simp only [Pi.add_apply, add_mul, map_add, Finset.sum_add_distrib])
    (fun c x y ↦ by
      simp only [Pi.smul_apply, smul_mul_assoc, LinearMap.map_smul, Finset.smul_sum])
    (fun x y₁ y₂ ↦ by simp only [Pi.add_apply, mul_add, map_add, Finset.sum_add_distrib])
    (fun c x y ↦ by
      simp only [Pi.smul_apply, mul_smul_comm, LinearMap.map_smul, Finset.smul_sum])

/-- Definitional expansion of `Coding.prodTraceBilin`. -/
theorem prodTraceBilin_def (p : ℕ) [Fact p.Prime] {κ : Type*} [Fintype κ]
    (E : κ → Type*) [∀ i, Field (E i)] [∀ i, Algebra (ZMod p) (E i)] :
    prodTraceBilin p E =
      LinearMap.mk₂ (ZMod p)
        (fun x y : ∀ i, E i ↦ ∑ i, Algebra.trace (ZMod p) (E i) (x i * y i))
        (fun x₁ x₂ y ↦ by simp only [Pi.add_apply, add_mul, map_add, Finset.sum_add_distrib])
        (fun c x y ↦ by
          simp only [Pi.smul_apply, smul_mul_assoc, LinearMap.map_smul, Finset.smul_sum])
        (fun x y₁ y₂ ↦ by simp only [Pi.add_apply, mul_add, map_add, Finset.sum_add_distrib])
        (fun c x y ↦ by
          simp only [Pi.smul_apply, mul_smul_comm, LinearMap.map_smul, Finset.smul_sum]) :=
  rfl

/-- Pointwise evaluation of `prodTraceBilin p E` on `x, y : ∀ i, E i`. -/
@[simp, grind =]
theorem prodTraceBilin_apply (p : ℕ) [Fact p.Prime] {κ : Type*} [Fintype κ]
    (E : κ → Type*) [∀ i, Field (E i)] [∀ i, Algebra (ZMod p) (E i)]
    (x y : ∀ i, E i) :
    prodTraceBilin p E x y = ∑ i, Algebra.trace (ZMod p) (E i) (x i * y i) :=
  rfl

/-- `prodTraceBilin p E` is symmetric. -/
theorem prodTraceBilin_symm (p : ℕ) [Fact p.Prime] {κ : Type*} [Fintype κ]
    (E : κ → Type*) [∀ i, Field (E i)] [∀ i, Algebra (ZMod p) (E i)] :
    (prodTraceBilin p E).IsSymm :=
  ⟨fun x y ↦ by simp only [prodTraceBilin_apply, mul_comm]⟩

/-- When each factor field `E i` is finite, `prodTraceBilin p E` is nondegenerate. -/
theorem prodTraceBilin_nondegenerate (p : ℕ) [Fact p.Prime] {κ : Type*} [Fintype κ]
    (E : κ → Type*) [∀ i, Field (E i)] [∀ i, Finite (E i)] [∀ i, Algebra (ZMod p) (E i)] :
    (prodTraceBilin p E).Nondegenerate := by
  classical
  refine ((prodTraceBilin_symm p E).isRefl.nondegenerate_iff_separatingLeft).mpr fun x hx ↦ ?_
  ext i
  have : FiniteDimensional (ZMod p) (E i) := Module.Finite.of_finite
  refine (traceForm_nondegenerate (ZMod p) (E i)).1 (x i) fun b ↦ ?_
  have hxb := hx (Pi.single i b)
  rw [prodTraceBilin_apply, Finset.sum_eq_single_of_mem i (Finset.mem_univ i) fun j _ hji ↦ by
    rw [Pi.single_eq_of_ne hji, mul_zero, map_zero], Pi.single_eq_same] at hxb
  simpa [Algebra.traceForm_apply] using hxb

/-- The pair trace bilinear form on `E₁ × E₂` over `ZMod p`, sending `((x₁, x₂), (y₁, y₂))` to
`Algebra.trace (ZMod p) E₁ (x₁ * y₁) + Algebra.trace (ZMod p) E₂ (x₂ * y₂)`. -/
@[expose] noncomputable def pairTraceBilin (p : ℕ) [Fact p.Prime] (E₁ E₂ : Type*)
    [Field E₁] [Field E₂] [Algebra (ZMod p) E₁] [Algebra (ZMod p) E₂] :
    LinearMap.BilinForm (ZMod p) (E₁ × E₂) :=
  LinearMap.mk₂ (ZMod p)
    (fun x y : E₁ × E₂ ↦
      Algebra.trace (ZMod p) E₁ (x.1 * y.1) + Algebra.trace (ZMod p) E₂ (x.2 * y.2))
    (fun x₁ x₂ y ↦ by simp only [Prod.fst_add, Prod.snd_add, add_mul, map_add]; ring)
    (fun c x y ↦ by
      simp only [Prod.smul_fst, Prod.smul_snd, smul_mul_assoc, LinearMap.map_smul, smul_add])
    (fun x y₁ y₂ ↦ by simp only [Prod.fst_add, Prod.snd_add, mul_add, map_add]; ring)
    (fun c x y ↦ by
      simp only [Prod.smul_fst, Prod.smul_snd, mul_smul_comm, LinearMap.map_smul, smul_add])

/-- Definitional expansion of `Coding.pairTraceBilin`. -/
theorem pairTraceBilin_def (p : ℕ) [Fact p.Prime] (E₁ E₂ : Type*)
    [Field E₁] [Field E₂] [Algebra (ZMod p) E₁] [Algebra (ZMod p) E₂] :
    pairTraceBilin p E₁ E₂ =
      LinearMap.mk₂ (ZMod p)
        (fun x y : E₁ × E₂ ↦
          Algebra.trace (ZMod p) E₁ (x.1 * y.1) + Algebra.trace (ZMod p) E₂ (x.2 * y.2))
        (fun x₁ x₂ y ↦ by simp only [Prod.fst_add, Prod.snd_add, add_mul, map_add]; ring)
        (fun c x y ↦ by
          simp only [Prod.smul_fst, Prod.smul_snd, smul_mul_assoc, LinearMap.map_smul, smul_add])
        (fun x y₁ y₂ ↦ by simp only [Prod.fst_add, Prod.snd_add, mul_add, map_add]; ring)
        (fun c x y ↦ by
          simp only [Prod.smul_fst, Prod.smul_snd, mul_smul_comm,
            LinearMap.map_smul, smul_add]) :=
  rfl

/-- Pointwise evaluation of `pairTraceBilin p E₁ E₂` on pairs `x, y : E₁ × E₂`. -/
@[simp, grind =]
theorem pairTraceBilin_apply (p : ℕ) [Fact p.Prime] (E₁ E₂ : Type*)
    [Field E₁] [Field E₂] [Algebra (ZMod p) E₁] [Algebra (ZMod p) E₂] (x y : E₁ × E₂) :
    pairTraceBilin p E₁ E₂ x y =
      Algebra.trace (ZMod p) E₁ (x.1 * y.1) + Algebra.trace (ZMod p) E₂ (x.2 * y.2) :=
  rfl

/-- `pairTraceBilin p E₁ E₂` is symmetric. -/
theorem pairTraceBilin_symm (p : ℕ) [Fact p.Prime] (E₁ E₂ : Type*)
    [Field E₁] [Field E₂] [Algebra (ZMod p) E₁] [Algebra (ZMod p) E₂] :
    (pairTraceBilin p E₁ E₂).IsSymm :=
  ⟨fun x y ↦ by simp only [pairTraceBilin_apply, mul_comm]⟩

/-- When `E₁` and `E₂` are finite fields, `pairTraceBilin p E₁ E₂` is nondegenerate. -/
theorem pairTraceBilin_nondegenerate (p : ℕ) [Fact p.Prime] (E₁ E₂ : Type*)
    [Field E₁] [Field E₂] [Finite E₁] [Finite E₂]
    [Algebra (ZMod p) E₁] [Algebra (ZMod p) E₂] :
    (pairTraceBilin p E₁ E₂).Nondegenerate := by
  refine ((pairTraceBilin_symm p E₁ E₂).isRefl.nondegenerate_iff_separatingLeft).mpr fun x hx ↦ ?_
  have : FiniteDimensional (ZMod p) E₁ := Module.Finite.of_finite
  have : FiniteDimensional (ZMod p) E₂ := Module.Finite.of_finite
  ext
  · exact (traceForm_nondegenerate (ZMod p) E₁).1 x.1 fun b ↦ by
      simpa [Algebra.traceForm_apply] using hx (b, 0)
  · exact (traceForm_nondegenerate (ZMod p) E₂).1 x.2 fun b ↦ by
      simpa [Algebra.traceForm_apply] using hx (0, b)

end TraceBilinearForms

/-! ### Orthogonal complements in finite-dimensional bilinear spaces -/

section OrthogonalComplement

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]

/-- For a nondegenerate bilinear form `B` on a finite-dimensional vector space `V` over a field `F`,
the dimensions of any subspace `H` and its orthogonal complement `B.orthogonal H` sum to
`Module.finrank F V`. -/
theorem finrank_add_finrank_orthogonal_eq (B : LinearMap.BilinForm F V)
    (hB : B.Nondegenerate) (H : Submodule F V) :
    Module.finrank F H + Module.finrank F (B.orthogonal H) = Module.finrank F V := by
  have h := B.finrank_add_finrank_orthogonal' H
  rwa [hB.ker_eq_bot, inf_bot_eq, finrank_bot, add_zero] at h

/-- For a nondegenerate symmetric bilinear form `B` on a finite-dimensional vector space `V` over
a field `F`, taking the orthogonal complement twice recovers `H`:
`B.orthogonal (B.orthogonal H) = H`. -/
theorem orthogonal_orthogonal_eq (B : LinearMap.BilinForm F V)
    (hB : B.Nondegenerate) (hSymm : B.IsSymm) (H : Submodule F V) :
    B.orthogonal (B.orthogonal H) = H :=
  B.orthogonal_orthogonal hB hSymm.isRefl H

/-- Taking orthogonal complements with respect to a nondegenerate symmetric bilinear form `B` on a
finite-dimensional vector space `V` gives an order isomorphism
`Submodule F V ≃o (Submodule F V)ᵒᵈ`. -/
@[expose] def orthogonalOrderIso (B : LinearMap.BilinForm F V)
    (hB : B.Nondegenerate) (hSymm : B.IsSymm) :
    Submodule F V ≃o (Submodule F V)ᵒᵈ where
  toFun H := (OrderDual.toDual (B.orthogonal H) : (Submodule F V)ᵒᵈ)
  invFun H := B.orthogonal (OrderDual.ofDual H)
  left_inv H := by simp [orthogonal_orthogonal_eq B hB hSymm H]
  right_inv H := by simp [orthogonal_orthogonal_eq B hB hSymm (OrderDual.ofDual H)]
  map_rel_iff' {H₁ H₂} := by
    change OrderDual.toDual (B.orthogonal H₁) ≤ OrderDual.toDual (B.orthogonal H₂) ↔ H₁ ≤ H₂
    rw [OrderDual.toDual_le_toDual]
    refine ⟨fun h ↦ ?_, fun h ↦ B.orthogonal_le h⟩
    have h' := B.orthogonal_le h
    rwa [orthogonal_orthogonal_eq B hB hSymm H₁,
      orthogonal_orthogonal_eq B hB hSymm H₂] at h'

/-- Forward evaluation of `orthogonalOrderIso`: sends `H` to `OrderDual.toDual (B.orthogonal H)`. -/
@[simp, grind =]
theorem orthogonalOrderIso_apply (B : LinearMap.BilinForm F V)
    (hB : B.Nondegenerate) (hSymm : B.IsSymm) (H : Submodule F V) :
    orthogonalOrderIso B hB hSymm H = OrderDual.toDual (B.orthogonal H) :=
  rfl

/-- Inverse evaluation of `orthogonalOrderIso`: sends `H` to `B.orthogonal (OrderDual.ofDual H)`. -/
@[simp, grind =]
theorem orthogonalOrderIso_symm_apply (B : LinearMap.BilinForm F V)
    (hB : B.Nondegenerate) (hSymm : B.IsSymm) (H : (Submodule F V)ᵒᵈ) :
    (orthogonalOrderIso B hB hSymm).symm H = B.orthogonal (OrderDual.ofDual H) :=
  rfl

end OrthogonalComplement

/-! ### Generalized Hamming weights of defining-set linear codes -/

section GeneralizedHammingWeightFormula

/-- When `B` is nondegenerate and `0 ∉ D`, every coordinate of `definingSetCode B D` is nonzero on
at least one codeword, so `subcodeSupport (definingSetCode B D) = Set.univ`. -/
theorem subcodeSupport_definingSetCode_eq_univ {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] (B : LinearMap.BilinForm F V) (hB : B.Nondegenerate)
    {D : Finset V} (h0 : (0 : V) ∉ D) :
    subcodeSupport (definingSetCode B D) = Set.univ := by
  ext y
  simp only [mem_subcodeSupport, mem_definingSetCode_iff, Set.mem_univ, iff_true]
  have hy0 : y.1 ≠ 0 := fun hy ↦ h0 (hy ▸ y.2)
  by_contra! hzero
  exact hy0 (hB.2 y.1 fun x ↦ by simpa using hzero (definingSetLinearMap B D x) ⟨x, rfl⟩)

private lemma definingSetLinearMap_injective_of_finrank_eq
    {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (B : LinearMap.BilinForm F V) (D : Finset V)
    (hdim : Module.finrank F (definingSetCode B D) = Module.finrank F V) :
    Function.Injective (definingSetLinearMap B D) := by
  have hrn := (definingSetLinearMap B D).finrank_range_add_finrank_ker
  rw [← definingSetCode_def, hdim] at hrn
  exact LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp (Nat.add_left_cancel hrn))

private lemma ncard_subcodeSupport_map_definingSetLinearMap
    {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (B : LinearMap.BilinForm F V) (D : Finset V) (U : Submodule F V)
    [DecidablePred (· ∈ B.orthogonal U)] :
    (subcodeSupport (U.map (definingSetLinearMap B D))).ncard =
      D.card - (D.filter (· ∈ B.orthogonal U)).card := by
  classical
  have hsupp : subcodeSupport (U.map (definingSetLinearMap B D)) =
      (((Finset.univ.filter fun y : D ↦ y.1 ∉ B.orthogonal U) : Finset D) : Set D) := by
    ext y
    simp only [mem_subcodeSupport, Submodule.mem_map, Finset.mem_coe, Finset.mem_filter,
      Finset.mem_univ, true_and, LinearMap.BilinForm.mem_orthogonal_iff, not_forall]
    exact ⟨fun ⟨_, ⟨x, hx, rfl⟩, hxy⟩ ↦ ⟨x, hx, hxy⟩,
      fun ⟨x, hx, hxy⟩ ↦ ⟨definingSetLinearMap B D x, ⟨x, hx, rfl⟩, hxy⟩⟩
  have hpart := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset D)) (fun y : D ↦ y.1 ∉ B.orthogonal U)
  simp_rw [not_not] at hpart
  have himg : (Finset.univ.filter fun y : D ↦ y.1 ∈ B.orthogonal U).image Subtype.val =
      D.filter (· ∈ B.orthogonal U) := by
    ext v
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Subtype.exists, exists_and_right, exists_eq_right]
    exact exists_prop
  have hcard_orth : (Finset.univ.filter fun y : D ↦ y.1 ∈ B.orthogonal U).card =
      (D.filter (· ∈ B.orthogonal U)).card := by
    rw [← himg, Finset.card_image_of_injective _ Subtype.coe_injective]
  have hcard_univ : (Finset.univ : Finset D).card = D.card := Fintype.card_coe D
  rw [hsupp, Set.ncard_coe_finset]
  omega

private lemma exists_orthogonal_of_subcode
    {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (B : LinearMap.BilinForm F V) (hB : B.Nondegenerate) (D : Finset V)
    (hdim : Module.finrank F (definingSetCode B D) = Module.finrank F V)
    {r : ℕ} (hr : r ≤ Module.finrank F V)
    {C' : LinearCode F D} (hC'D : C' ≤ definingSetCode B D) (hC'dim : Module.finrank F C' = r) :
    ∃ H : Submodule F V, Module.finrank F H = Module.finrank F V - r ∧
      ∀ (_ : DecidablePred (· ∈ H)),
        (subcodeSupport C').ncard = D.card - (D.filter (· ∈ H)).card := by
  classical
  have hinj := definingSetLinearMap_injective_of_finrank_eq B D hdim
  let U : Submodule F V := C'.comap (definingSetLinearMap B D)
  have hmap : U.map (definingSetLinearMap B D) = C' := by
    rw [Submodule.map_comap_eq, ← definingSetCode_def, inf_eq_right.mpr hC'D]
  have hUdim : Module.finrank F U = r := by
    have heq := (U.equivMapOfInjective (definingSetLinearMap B D) hinj).finrank_eq
    rw [hmap, hC'dim] at heq
    exact heq
  have horth := finrank_add_finrank_orthogonal_eq B hB U
  refine ⟨B.orthogonal U, by omega, fun _ ↦ ?_⟩
  rw [← hmap, ncard_subcodeSupport_map_definingSetLinearMap B D U]

private lemma exists_subcode_of_orthogonal
    {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (B : LinearMap.BilinForm F V) (hB : B.Nondegenerate) (hSymm : B.IsSymm) (D : Finset V)
    (hdim : Module.finrank F (definingSetCode B D) = Module.finrank F V)
    {r : ℕ} (hr : r ≤ Module.finrank F V)
    {H : Submodule F V} (hH : Module.finrank F H = Module.finrank F V - r) :
    ∃ C' : LinearCode F D, C' ≤ definingSetCode B D ∧ Module.finrank F C' = r ∧
      ∀ (_ : DecidablePred (· ∈ H)),
        (subcodeSupport C').ncard = D.card - (D.filter (· ∈ H)).card := by
  classical
  have hinj := definingSetLinearMap_injective_of_finrank_eq B D hdim
  let U : Submodule F V := B.orthogonal H
  let C' : LinearCode F D := U.map (definingSetLinearMap B D)
  have hC'D : C' ≤ definingSetCode B D := by
    rintro _ ⟨x, _, rfl⟩
    exact ⟨x, rfl⟩
  have horth : Module.finrank F H + Module.finrank F U = Module.finrank F V :=
    finrank_add_finrank_orthogonal_eq B hB H
  have hUdim : Module.finrank F U = r := by omega
  have hC'dim : Module.finrank F C' = r :=
    (U.equivMapOfInjective (definingSetLinearMap B D) hinj).finrank_eq.symm.trans hUdim
  refine ⟨C', hC'D, hC'dim, fun _ ↦ ?_⟩
  rw [ncard_subcodeSupport_map_definingSetLinearMap B D U,
    orthogonal_orthogonal_eq B hB hSymm H]
  congr 2
  exact Finset.filter_congr_decidable _ _ _

private lemma exists_submodule_finrank_eq
    (F V : Type*) [Field F] [AddCommGroup V] [Module F V]
    {n : ℕ} (hn : n ≤ Module.finrank F V) :
    ∃ H : Submodule F V, Module.finrank F H = n := by
  obtain ⟨s, hscard, hsli⟩ := exists_finset_linearIndependent_of_le_finrank hn
  refine ⟨Submodule.span F (Set.range (Subtype.val : s → V)), ?_⟩
  have hli := (linearIndependent_iff_card_eq_finrank_span (R := F)).mp hsli
  rw [Set.finrank] at hli
  simpa [hscard] using hli.symm

/-- Complementary lower-bound characterization for the `r`-th generalized Hamming weight of
`definingSetCode B D`: `D.card - k ≤ d_r(C_D)` if and only if every subspace `H ≤ V` of dimension
`Module.finrank F V - r` satisfies `(D.filter (· ∈ H)).card ≤ k`. -/
theorem sub_le_generalizedHammingWeight_definingSetCode_iff
    {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (B : LinearMap.BilinForm F V) (hB : B.Nondegenerate) (hSymm : B.IsSymm)
    (D : Finset V) (hdim : Module.finrank F (definingSetCode B D) = Module.finrank F V)
    {r k : ℕ} (hr : r ≤ Module.finrank F V) :
    D.card - k ≤ generalizedHammingWeight (definingSetCode B D) r ↔
      ∀ H : Submodule F V, Module.finrank F H = Module.finrank F V - r →
        (@Finset.filter V (· ∈ H) (Classical.decPred _) D).card ≤ k := by
  classical
  rw [le_generalizedHammingWeight_iff (hdim ▸ hr)]
  constructor
  · intro h H hH
    obtain ⟨C', hC'D, hC'dim, hsupp⟩ :=
      exists_subcode_of_orthogonal B hB hSymm D hdim hr hH
    have hle := h C' hC'D hC'dim
    have hsupp_eq := hsupp (Classical.decPred _)
    rw [hsupp_eq] at hle
    have hcard : (D.filter (· ∈ H)).card ≤ D.card := Finset.card_filter_le D _
    omega
  · intro h C' hC'D hC'dim
    obtain ⟨H, hH, hsupp⟩ := exists_orthogonal_of_subcode B hB D hdim hr hC'D hC'dim
    have hle := h H hH
    have hsupp_eq := hsupp (Classical.decPred _)
    rw [hsupp_eq]
    have hcard : (D.filter (· ∈ H)).card ≤ D.card := Finset.card_filter_le D _
    omega

/-- Lower-bound characterization for the `r`-th generalized Hamming weight of `definingSetCode B D`:
for `m ≤ D.card`, `m ≤ d_r(C_D)` if and only if every subspace `H ≤ V` of dimension
`Module.finrank F V - r` satisfies `(D.filter (· ∈ H)).card ≤ D.card - m`. -/
theorem le_generalizedHammingWeight_definingSetCode_iff
    {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (B : LinearMap.BilinForm F V) (hB : B.Nondegenerate) (hSymm : B.IsSymm)
    (D : Finset V) (hdim : Module.finrank F (definingSetCode B D) = Module.finrank F V)
    {r m : ℕ} (hr : r ≤ Module.finrank F V) (hm : m ≤ D.card) :
    m ≤ generalizedHammingWeight (definingSetCode B D) r ↔
      ∀ H : Submodule F V, Module.finrank F H = Module.finrank F V - r →
        (@Finset.filter V (· ∈ H) (Classical.decPred _) D).card ≤ D.card - m := by
  have hsub := sub_le_generalizedHammingWeight_definingSetCode_iff
    B hB hSymm D hdim (k := D.card - m) hr
  rwa [Nat.sub_sub_self hm] at hsub

/-- Upper-bound characterization for the `r`-th generalized Hamming weight of `definingSetCode B D`:
for `1 ≤ r ≤ Module.finrank F V`, `d_r(C_D) ≤ D.card - k` if and only if some subspace `H ≤ V`
of dimension `Module.finrank F V - r` satisfies `k ≤ (D.filter (· ∈ H)).card`. -/
theorem generalizedHammingWeight_definingSetCode_le_iff
    {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (B : LinearMap.BilinForm F V) (hB : B.Nondegenerate) (hSymm : B.IsSymm)
    (D : Finset V) (hdim : Module.finrank F (definingSetCode B D) = Module.finrank F V)
    {r k : ℕ} (hr1 : 1 ≤ r) (hr : r ≤ Module.finrank F V) :
    generalizedHammingWeight (definingSetCode B D) r ≤ D.card - k ↔
      ∃ H : Submodule F V, Module.finrank F H = Module.finrank F V - r ∧
        k ≤ (@Finset.filter V (· ∈ H) (Classical.decPred _) D).card := by
  classical
  constructor
  · intro hle
    have hpos : 1 ≤ generalizedHammingWeight (definingSetCode B D) r :=
      one_le_generalizedHammingWeight (definingSetCode B D) hr1 (hdim ▸ hr)
    obtain ⟨C', hC'D, hC'dim, hsupp⟩ :=
      exists_subcode_ncard_subcodeSupport_eq (definingSetCode B D) (hdim ▸ hr)
    obtain ⟨H, hH, hcard_eq⟩ := exists_orthogonal_of_subcode B hB D hdim hr hC'D hC'dim
    have hcard_eq' := hcard_eq (Classical.decPred _)
    have hcard : (D.filter (· ∈ H)).card ≤ D.card := Finset.card_filter_le D _
    exact ⟨H, hH, by omega⟩
  · rintro ⟨H, hH, hk⟩
    obtain ⟨C', hC'D, hC'dim, hsupp⟩ :=
      exists_subcode_of_orthogonal B hB hSymm D hdim hr hH
    have hle := generalizedHammingWeight_le_ncard_subcodeSupport hC'D hC'dim
    have hsupp_eq := hsupp (Classical.decPred _)
    rw [hsupp_eq] at hle
    exact hle.trans (Nat.sub_le_sub_left hk D.card)

/-- Explicit supremum formula for the `r`-th generalized Hamming weight of a defining-set linear
code over an arbitrary field: for `1 ≤ r ≤ Module.finrank F V`,
`d_r(C_D) = D.card - sSup { (D.filter (· ∈ H)).card | H ≤ V, finrank F H = finrank F V - r }`. -/
theorem generalizedHammingWeight_definingSetCode_eq_sub_sSup
    {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (B : LinearMap.BilinForm F V) (hB : B.Nondegenerate) (hSymm : B.IsSymm)
    (D : Finset V) (hdim : Module.finrank F (definingSetCode B D) = Module.finrank F V)
    {r : ℕ} (hr1 : 1 ≤ r) (hr : r ≤ Module.finrank F V) :
    generalizedHammingWeight (definingSetCode B D) r =
      D.card - sSup {(@Finset.filter V (· ∈ H) (Classical.decPred _) D).card |
        (H : Submodule F V) (_ : Module.finrank F H = Module.finrank F V - r)} := by
  classical
  let S : Set ℕ := {(D.filter (· ∈ H)).card |
    (H : Submodule F V) (_ : Module.finrank F H = Module.finrank F V - r)}
  have hSfin : S.Finite := by
    refine (Set.finite_Iic D.card).subset ?_
    rintro _ ⟨H, _, rfl⟩
    exact Finset.card_filter_le D _
  have hSbdd : BddAbove S := hSfin.bddAbove
  obtain ⟨H₀, hH₀⟩ := exists_submodule_finrank_eq F V (Nat.sub_le (Module.finrank F V) r)
  have hSne : S.Nonempty := ⟨(D.filter (· ∈ H₀)).card, H₀, hH₀, rfl⟩
  apply le_antisymm
  · rw [generalizedHammingWeight_definingSetCode_le_iff B hB hSymm D hdim hr1 hr]
    obtain ⟨H, hH, hHM⟩ := Nat.sSup_mem hSne hSbdd
    exact ⟨H, hH, hHM.ge⟩
  · rw [sub_le_generalizedHammingWeight_definingSetCode_iff B hB hSymm D hdim hr]
    intro H hH
    exact le_csSup hSbdd ⟨H, hH, rfl⟩

/-- Explicit finite-supremum formula for the `r`-th generalized Hamming weight of a defining-set
linear code when `Submodule F V` carries a `Fintype` instance: for `1 ≤ r ≤ Module.finrank F V`,
`d_r(C_D) = D.card - sup { (D.filter (· ∈ H)).card | H ≤ V, finrank F H = finrank F V - r }`. -/
theorem generalizedHammingWeight_definingSetCode_eq_sub_sup
    {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [Fintype (Submodule F V)]
    (B : LinearMap.BilinForm F V) (hB : B.Nondegenerate) (hSymm : B.IsSymm)
    (D : Finset V) (hdim : Module.finrank F (definingSetCode B D) = Module.finrank F V)
    {r : ℕ} (hr1 : 1 ≤ r) (hr : r ≤ Module.finrank F V) :
    generalizedHammingWeight (definingSetCode B D) r =
      D.card - ((Finset.univ : Finset (Submodule F V)).filter
        (fun H : Submodule F V ↦ Module.finrank F H = Module.finrank F V - r)).sup
          (fun H ↦ (@Finset.filter V (· ∈ H) (Classical.decPred _) D).card) := by
  classical
  let S : Finset (Submodule F V) := (Finset.univ : Finset (Submodule F V)).filter
    fun H : Submodule F V ↦ Module.finrank F H = Module.finrank F V - r
  apply le_antisymm
  · rw [generalizedHammingWeight_definingSetCode_le_iff B hB hSymm D hdim hr1 hr]
    obtain ⟨H₀, hH₀⟩ := exists_submodule_finrank_eq F V (Nat.sub_le (Module.finrank F V) r)
    have hSne : S.Nonempty := ⟨H₀, Finset.mem_filter.mpr ⟨Finset.mem_univ H₀, hH₀⟩⟩
    obtain ⟨H, hHS, hHM⟩ := Finset.exists_mem_eq_sup S hSne fun H ↦ (D.filter (· ∈ H)).card
    exact ⟨H, (Finset.mem_filter.mp hHS).2, hHM.le⟩
  · rw [sub_le_generalizedHammingWeight_definingSetCode_iff B hB hSymm D hdim hr]
    intro H hH
    exact Finset.le_sup (f := fun H : Submodule F V ↦ (D.filter (· ∈ H)).card)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ H, hH⟩)

end GeneralizedHammingWeightFormula

/-! ### Concrete non-vacuity witness on `ZMod 3 × ZMod 3` -/

section Examples

private lemma definingSet_zmod_three_collinear {u v : ZMod 3 × ZMod 3}
    (hu : u ∈ ({(1, 0), (0, 1), (1, 1), (1, 2)} : Finset (ZMod 3 × ZMod 3)))
    (hv : v ∈ ({(1, 0), (0, 1), (1, 1), (1, 2)} : Finset (ZMod 3 × ZMod 3)))
    (hsmul : ∃ a : ZMod 3, a • u = v) :
    u = v := by
  have h : ∀ x ∈ ({(1, 0), (0, 1), (1, 1), (1, 2)} : Finset (ZMod 3 × ZMod 3)),
      ∀ y ∈ ({(1, 0), (0, 1), (1, 1), (1, 2)} : Finset (ZMod 3 × ZMod 3)),
      ∀ a : ZMod 3, a • x = y → x = y := by
    decide
  rcases hsmul with ⟨a, ha⟩
  exact h u hu v hv a ha

/-- Non-vacuity witness on `ZMod 3 × ZMod 3` with `pairTraceBilin`: the four-point projective
defining set `D = {(1, 0), (0, 1), (1, 1), (1, 2)}` yields a `[4, 2, 3]_3` code of full support
with `d_1(C_D) = 3` and `d_2(C_D) = 4`. -/
theorem definingSetCode_zmod_three_prod_witness :
    let B := pairTraceBilin 3 (ZMod 3) (ZMod 3)
    let D : Finset (ZMod 3 × ZMod 3) := {(1, 0), (0, 1), (1, 1), (1, 2)}
    Module.finrank (ZMod 3) (definingSetCode B D) = 2 ∧
      subcodeSupport (definingSetCode B D) = Set.univ ∧
      generalizedHammingWeight (definingSetCode B D) 1 = 3 ∧
      generalizedHammingWeight (definingSetCode B D) 2 = 4 := by
  classical
  let B := pairTraceBilin 3 (ZMod 3) (ZMod 3)
  let D : Finset (ZMod 3 × ZMod 3) := {(1, 0), (0, 1), (1, 1), (1, 2)}
  have hB : B.Nondegenerate := pairTraceBilin_nondegenerate 3 (ZMod 3) (ZMod 3)
  have hSymm : B.IsSymm := pairTraceBilin_symm 3 (ZMod 3) (ZMod 3)
  have hVdim : Module.finrank (ZMod 3) (ZMod 3 × ZMod 3) = 2 := by
    rw [Module.finrank_prod, Module.finrank_self]
  have hDcard : D.card = 4 := by decide
  have h0 : (0 : ZMod 3 × ZMod 3) ∉ D := by decide
  have hinj : Function.Injective (definingSetLinearMap B D) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have h1 : pairTraceBilin 3 (ZMod 3) (ZMod 3) x (1, 0) = 0 :=
      congr_fun hx ⟨(1, 0), by decide⟩
    have h2 : pairTraceBilin 3 (ZMod 3) (ZMod 3) x (0, 1) = 0 :=
      congr_fun hx ⟨(0, 1), by decide⟩
    simp only [pairTraceBilin_apply, Algebra.trace_self, LinearMap.id_apply, mul_one, mul_zero,
      map_zero, add_zero, zero_add] at h1 h2
    ext <;> assumption
  have hdim : Module.finrank (ZMod 3) (definingSetCode B D) =
      Module.finrank (ZMod 3) (ZMod 3 × ZMod 3) := by
    rw [definingSetCode_def, LinearMap.finrank_range_of_inj hinj]
  have hsupp : subcodeSupport (definingSetCode B D) = Set.univ :=
    subcodeSupport_definingSetCode_eq_univ B hB h0
  have hd1 : generalizedHammingWeight (definingSetCode B D) 1 = 3 := by
    apply le_antisymm
    · have hle : generalizedHammingWeight (definingSetCode B D) 1 ≤ D.card - 1 := by
        rw [generalizedHammingWeight_definingSetCode_le_iff B hB hSymm D hdim (by omega) (by omega)]
        refine ⟨Submodule.span (ZMod 3) ({(1, 0)} : Set (ZMod 3 × ZMod 3)),
          (finrank_span_singleton (v := ((1, 0) : ZMod 3 × ZMod 3)) (by decide)).trans
            (by rw [hVdim]), ?_⟩
        exact Finset.card_pos.mpr ⟨(1, 0),
          Finset.mem_filter.mpr ⟨by decide, Submodule.mem_span_singleton_self (1, 0)⟩⟩
      omega
    · rw [le_generalizedHammingWeight_definingSetCode_iff B hB hSymm D hdim (by omega) (by omega)]
      intro H hH
      have hcard : (D.filter (· ∈ H)).card ≤ 1 := by
        rw [Finset.card_le_one]
        intro u hu v hv
        rcases Finset.mem_filter.mp hu with ⟨huD, huH⟩
        rcases Finset.mem_filter.mp hv with ⟨hvD, hvH⟩
        have hu0 : u ≠ 0 := fun h ↦ h0 (h ▸ huD)
        have hspan : Submodule.span (ZMod 3) ({u} : Set (ZMod 3 × ZMod 3)) = H :=
          Submodule.eq_of_le_of_finrank_eq
            (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr huH))
            (by rw [finrank_span_singleton hu0, hH, hVdim])
        exact definingSet_zmod_three_collinear huD hvD
          (Submodule.mem_span_singleton.mp (hspan ▸ hvH))
      omega
  have hd2 : generalizedHammingWeight (definingSetCode B D) 2 = 4 := by
    apply le_antisymm
    · simpa [hDcard] using
        generalizedHammingWeight_le_card (definingSetCode B D) (r := 2) (by omega)
    · rw [le_generalizedHammingWeight_definingSetCode_iff B hB hSymm D hdim (by omega) (by omega)]
      intro H hH
      have hbot : H = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
      have hfilt : D.filter (· ∈ H) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro x hxD hxH
        rw [hbot, Submodule.mem_bot] at hxH
        exact h0 (hxH ▸ hxD)
      rw [hfilt, Finset.card_empty]
      exact Nat.zero_le _
  exact ⟨hdim.trans hVdim, hsupp, hd1, hd2⟩

end Examples

end Coding
