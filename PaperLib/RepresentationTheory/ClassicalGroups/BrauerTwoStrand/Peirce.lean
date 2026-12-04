module

public import TauCeti.Algebra.BrauerAlgebra.TwoStrands

import Mathlib.Tactic.LinearCombination

/-!
# Commutative Peirce Decomposition of the Two-Strand Brauer Algebra

This module proves commutativity of the two-strand Brauer algebra `BrauerAlgebra k δ 2`, defines
its three orthogonal central idempotents (`traceIdempotent`, `plusIdempotent`, `minusIdempotent`),
and constructs the explicit Peirce algebra isomorphism `(k × k × k) ≃ₐ[k] BrauerAlgebra k δ 2`
when `2` and `δ` are invertible in `k`.

## Main declarations

- `TauCeti.BrauerAlgebra.mul_comm_two`, `TauCeti.BrauerAlgebra.instCommSemiringTwo`,
  `TauCeti.BrauerAlgebra.instCommRingTwo`
- `TauCeti.BrauerAlgebra.brauerAlgebra_two_eq`
- `TauCeti.BrauerAlgebra.traceIdempotent`, `TauCeti.BrauerAlgebra.plusIdempotent`,
  `TauCeti.BrauerAlgebra.minusIdempotent`
- `TauCeti.BrauerAlgebra.peirceTwoAlgEquiv`
-/

public section

universe u

namespace TauCeti
namespace BrauerAlgebra

section CommSemiring
variable {k : Type u} [CommSemiring k] {δ : k}

/-- Every pair of elements in the two-strand Brauer algebra `BrauerAlgebra k δ 2` commutes. -/
theorem mul_comm_two (x y : BrauerAlgebra k δ 2) : x * y = y * x := by
  have hlin : (LinearMap.mul k (BrauerAlgebra k δ 2)).flip =
      LinearMap.mul k (BrauerAlgebra k δ 2) :=
    (basis k δ 2).ext fun D₁ ↦ (basis k δ 2).ext fun D₂ ↦ by
      simp only [LinearMap.flip_apply, LinearMap.mul_apply', basis_apply]
      rcases D₁.eq_permToBrauer_one_or_eq_permToBrauer_swap_or_eq_capCup with rfl | rfl | rfl <;>
        rcases D₂.eq_permToBrauer_one_or_eq_permToBrauer_swap_or_eq_capCup with rfl | rfl | rfl <;>
          first | rfl | rw [← one_def, one_mul, mul_one] |
            rw [of_capCup_mul_of_permToBrauer_swap, of_permToBrauer_swap_mul_of_capCup]
  exact LinearMap.congr_fun₂ hlin y x

/-- The two-strand Brauer algebra over a commutative semiring is a commutative semiring. -/
noncomputable instance instCommSemiringTwo : CommSemiring (BrauerAlgebra k δ 2) where
  __ := instSemiring
  mul_comm := mul_comm_two

end CommSemiring

section Idempotents
variable {k : Type u} [CommRing k] {δ : k}

/-- The two-strand Brauer algebra over a commutative ring is a commutative ring. -/
noncomputable instance instCommRingTwo : CommRing (BrauerAlgebra k δ 2) where
  __ := instRing
  mul_comm := mul_comm_two

/-- Expansion of an element `x : BrauerAlgebra k δ 2` in the three-diagram basis
`{1, s, e}` consisting of the identity, the crossing `Equiv.swap 0 1`, and `capCup 0 1`. -/
theorem brauerAlgebra_two_eq (x : BrauerAlgebra k δ 2) :
    x = x.coeff (permToBrauer 1) • (1 : BrauerAlgebra k δ 2) +
      x.coeff (permToBrauer (Equiv.swap 0 1)) • of (permToBrauer (Equiv.swap 0 1)) +
      x.coeff (capCup 0 1) • of (capCup 0 1) := by
  have hsum := (basis k δ 2).sum_repr x
  rw [basis_repr, BrauerDiagram.univ_two, Finset.sum_insert
    (by simp only [Finset.mem_insert, Finset.mem_singleton]
        exact fun h ↦ h.elim permToBrauer_one_ne_permToBrauer_swap
          (permToBrauer_ne_capCup (by decide) 1)),
    Finset.sum_pair (permToBrauer_ne_capCup (by decide) _), basis_apply, basis_apply, basis_apply,
    ← one_def, ← add_assoc] at hsum
  exact hsum.symm

private theorem swap_mul_swap_two :
    (of (permToBrauer (Equiv.swap (0 : Fin 2) 1)) *
      of (permToBrauer (Equiv.swap 0 1)) : BrauerAlgebra k δ 2) = 1 := by
  rw [of_permToBrauer_mul_of_permToBrauer, Equiv.swap_mul_self, one_def]

private theorem capCup_mul_capCup_two :
    (of (capCup (0 : Fin 2) 1) * of (capCup 0 1) : BrauerAlgebra k δ 2) = δ • of (capCup 0 1) :=
  of_capCup_mul_of_capCup (by decide)

/-- The trace idempotent `p_tr = δ⁻¹ • e` in `BrauerAlgebra k δ 2` when `δ` is a unit in `k`. -/
noncomputable def traceIdempotent (hδ : IsUnit δ) : BrauerAlgebra k δ 2 :=
  ((hδ.unit⁻¹ : kˣ) : k) • of (capCup 0 1)

/-- Explicit formula for `traceIdempotent`. -/
theorem traceIdempotent_def (hδ : IsUnit δ) :
    traceIdempotent hδ = ((hδ.unit⁻¹ : kˣ) : k) • of (capCup 0 1) := (rfl)

/-- Traceless `+1`-crossing idempotent `p_+ = ⅟2 • (1 + s) - δ⁻¹ • e` in `BrauerAlgebra k δ 2`. -/
noncomputable def plusIdempotent [Invertible (2 : k)] (hδ : IsUnit δ) : BrauerAlgebra k δ 2 :=
  ⅟(2 : k) • (1 + of (permToBrauer (Equiv.swap 0 1))) - ((hδ.unit⁻¹ : kˣ) : k) • of (capCup 0 1)

/-- Explicit formula for `plusIdempotent`. -/
theorem plusIdempotent_def [Invertible (2 : k)] (hδ : IsUnit δ) :
    plusIdempotent hδ = ⅟(2 : k) • (1 + of (permToBrauer (Equiv.swap 0 1))) -
      ((hδ.unit⁻¹ : kˣ) : k) • of (capCup 0 1) := (rfl)

variable (k δ) in
/-- The `-1`-crossing idempotent `p_- = ⅟2 • (1 - s)` in `BrauerAlgebra k δ 2` (`2 ∈ kˣ`). -/
noncomputable def minusIdempotent [Invertible (2 : k)] : BrauerAlgebra k δ 2 :=
  ⅟(2 : k) • (1 - of (permToBrauer (Equiv.swap 0 1)))

/-- Explicit formula for `minusIdempotent`. -/
theorem minusIdempotent_def [Invertible (2 : k)] :
    minusIdempotent k δ = ⅟(2 : k) • (1 - of (permToBrauer (Equiv.swap 0 1))) := (rfl)

/-- `traceIdempotent hδ` is idempotent in `BrauerAlgebra k δ 2`. -/
theorem isIdempotentElem_traceIdempotent (hδ : IsUnit δ) :
    IsIdempotentElem (traceIdempotent hδ) := by
  rw [IsIdempotentElem, traceIdempotent_def, smul_mul_smul_comm, capCup_mul_capCup_two,
    smul_smul, mul_assoc, hδ.val_inv_mul, mul_one]

/-- `minusIdempotent k δ` is idempotent in `BrauerAlgebra k δ 2`. -/
theorem isIdempotentElem_minusIdempotent [Invertible (2 : k)] :
    IsIdempotentElem (minusIdempotent k δ) := by
  rw [IsIdempotentElem, minusIdempotent_def, smul_mul_smul_comm]
  have h : (1 - of (permToBrauer (Equiv.swap (0 : Fin 2) 1)) : BrauerAlgebra k δ 2) *
      (1 - of (permToBrauer (Equiv.swap 0 1))) =
      (2 : k) • (1 - of (permToBrauer (Equiv.swap 0 1))) := by
    rw [sub_mul, one_mul, mul_sub, mul_one, swap_mul_swap_two, two_smul]; abel
  rw [h, smul_smul, mul_assoc, invOf_mul_self, mul_one]

/-- Orthogonality of `traceIdempotent hδ` and `minusIdempotent k δ`. -/
@[simp] theorem traceIdempotent_mul_minusIdempotent [Invertible (2 : k)] (hδ : IsUnit δ) :
    traceIdempotent hδ * minusIdempotent k δ = 0 := by
  rw [traceIdempotent_def, minusIdempotent_def, smul_mul_smul_comm, mul_sub, mul_one,
    of_capCup_mul_of_permToBrauer_swap, sub_self, smul_zero]

/-- Orthogonality of `minusIdempotent k δ` and `traceIdempotent hδ`. -/
@[simp] theorem minusIdempotent_mul_traceIdempotent [Invertible (2 : k)] (hδ : IsUnit δ) :
    minusIdempotent k δ * traceIdempotent hδ = 0 := by
  rw [mul_comm, traceIdempotent_mul_minusIdempotent]

private theorem half_one_add_swap_mul_self [Invertible (2 : k)] :
    (⅟(2 : k) • (1 + of (permToBrauer (Equiv.swap 0 1))) : BrauerAlgebra k δ 2) *
      (⅟(2 : k) • (1 + of (permToBrauer (Equiv.swap 0 1)))) =
      ⅟(2 : k) • (1 + of (permToBrauer (Equiv.swap 0 1))) := by
  rw [smul_mul_smul_comm]
  have h : (1 + of (permToBrauer (Equiv.swap (0 : Fin 2) 1)) : BrauerAlgebra k δ 2) *
      (1 + of (permToBrauer (Equiv.swap 0 1))) =
      (2 : k) • (1 + of (permToBrauer (Equiv.swap 0 1))) := by
    rw [add_mul, one_mul, mul_add, mul_one, swap_mul_swap_two, two_smul]; abel
  rw [h, smul_smul, mul_assoc, invOf_mul_self, mul_one]

private theorem half_one_add_swap_mul_traceIdempotent [Invertible (2 : k)] (hδ : IsUnit δ) :
    (⅟(2 : k) • (1 + of (permToBrauer (Equiv.swap 0 1)))) * traceIdempotent hδ =
      traceIdempotent hδ := by
  rw [traceIdempotent_def, smul_mul_smul_comm, add_mul, one_mul,
    of_permToBrauer_swap_mul_of_capCup, ← two_smul k (of (capCup 0 1)), smul_smul]
  congr 1; rw [mul_comm (⅟(2 : k)), mul_assoc, invOf_mul_self, mul_one]

/-- Orthogonality of `traceIdempotent hδ` and `plusIdempotent hδ`. -/
@[simp] theorem traceIdempotent_mul_plusIdempotent [Invertible (2 : k)] (hδ : IsUnit δ) :
    traceIdempotent hδ * plusIdempotent hδ = 0 := by
  change traceIdempotent hδ * (_ - traceIdempotent hδ) = 0
  rw [mul_sub, mul_comm (traceIdempotent hδ), half_one_add_swap_mul_traceIdempotent,
    isIdempotentElem_traceIdempotent hδ, sub_self]

/-- Orthogonality of `plusIdempotent hδ` and `traceIdempotent hδ`. -/
@[simp] theorem plusIdempotent_mul_traceIdempotent [Invertible (2 : k)] (hδ : IsUnit δ) :
    plusIdempotent hδ * traceIdempotent hδ = 0 := by
  rw [mul_comm, traceIdempotent_mul_plusIdempotent]

/-- `plusIdempotent hδ` is idempotent in `BrauerAlgebra k δ 2`. -/
theorem isIdempotentElem_plusIdempotent [Invertible (2 : k)] (hδ : IsUnit δ) :
    IsIdempotentElem (plusIdempotent hδ) := by
  change (_ - traceIdempotent hδ) * (_ - traceIdempotent hδ) = _ - traceIdempotent hδ
  rw [sub_mul, mul_sub, mul_sub, half_one_add_swap_mul_self,
    half_one_add_swap_mul_traceIdempotent, mul_comm (traceIdempotent hδ) (⅟(2 : k) • _),
    half_one_add_swap_mul_traceIdempotent, isIdempotentElem_traceIdempotent hδ]
  abel

/-- Orthogonality of `plusIdempotent hδ` and `minusIdempotent k δ`. -/
@[simp] theorem plusIdempotent_mul_minusIdempotent [Invertible (2 : k)] (hδ : IsUnit δ) :
    plusIdempotent hδ * minusIdempotent k δ = 0 := by
  change (_ - traceIdempotent hδ) * minusIdempotent k δ = 0
  rw [sub_mul, traceIdempotent_mul_minusIdempotent, sub_zero, minusIdempotent_def,
    smul_mul_smul_comm, add_mul, one_mul, mul_sub, mul_one, swap_mul_swap_two]
  have h : (1 - of (permToBrauer (Equiv.swap (0 : Fin 2) 1)) +
      (of (permToBrauer (Equiv.swap 0 1)) - 1) : BrauerAlgebra k δ 2) = 0 := by abel
  rw [h, smul_zero]

/-- Orthogonality of `minusIdempotent k δ` and `plusIdempotent hδ`. -/
@[simp] theorem minusIdempotent_mul_plusIdempotent [Invertible (2 : k)] (hδ : IsUnit δ) :
    minusIdempotent k δ * plusIdempotent hδ = 0 := by
  rw [mul_comm, plusIdempotent_mul_minusIdempotent]

/-- Completeness of the three orthogonal Peirce idempotents: `p_tr + p_+ + p_- = 1`. -/
@[simp] theorem traceIdempotent_add_plusIdempotent_add_minusIdempotent [Invertible (2 : k)]
    (hδ : IsUnit δ) :
    traceIdempotent hδ + plusIdempotent hδ + minusIdempotent k δ = 1 := by
  rw [traceIdempotent_def, plusIdempotent_def, minusIdempotent_def, add_sub_cancel, ← smul_add]
  have h : (1 + of (permToBrauer (Equiv.swap (0 : Fin 2) 1)) +
      (1 - of (permToBrauer (Equiv.swap 0 1))) : BrauerAlgebra k δ 2) = (2 : k) • 1 := by
    rw [two_smul]; abel
  rw [h, smul_smul, invOf_mul_self, one_smul]

/-- The crossing generator `s` stabilizes `traceIdempotent hδ`. -/
@[simp] theorem swap_mul_traceIdempotent (hδ : IsUnit δ) :
    of (permToBrauer (Equiv.swap 0 1)) * traceIdempotent hδ = traceIdempotent hδ := by
  rw [traceIdempotent_def, mul_smul_comm, of_permToBrauer_swap_mul_of_capCup]

/-- The crossing generator `s` stabilizes `plusIdempotent hδ`. -/
@[simp] theorem swap_mul_plusIdempotent [Invertible (2 : k)] (hδ : IsUnit δ) :
    of (permToBrauer (Equiv.swap 0 1)) * plusIdempotent hδ = plusIdempotent hδ := by
  rw [plusIdempotent_def, mul_sub, mul_smul_comm, mul_add, mul_one, swap_mul_swap_two,
    mul_smul_comm, of_permToBrauer_swap_mul_of_capCup, add_comm]

/-- The crossing generator `s` negates `minusIdempotent k δ`. -/
@[simp] theorem swap_mul_minusIdempotent [Invertible (2 : k)] :
    of (permToBrauer (Equiv.swap 0 1)) * minusIdempotent k δ = -minusIdempotent k δ := by
  rw [minusIdempotent_def, mul_smul_comm, mul_sub, mul_one, swap_mul_swap_two, ← smul_neg, neg_sub]

/-- Multiplying `traceIdempotent hδ` by the cap-cup generator `e` scales it by `δ`. -/
@[simp] theorem capCup_mul_traceIdempotent (hδ : IsUnit δ) :
    of (capCup 0 1) * traceIdempotent hδ = δ • traceIdempotent hδ := by
  rw [traceIdempotent_def, mul_smul_comm, capCup_mul_capCup_two, smul_comm]

/-- The cap-cup generator `e` annihilates `plusIdempotent hδ`. -/
@[simp] theorem capCup_mul_plusIdempotent [Invertible (2 : k)] (hδ : IsUnit δ) :
    of (capCup 0 1) * plusIdempotent hδ = 0 := by
  rw [plusIdempotent_def, mul_sub, mul_smul_comm, mul_add, mul_one,
    of_capCup_mul_of_permToBrauer_swap, ← two_smul k (of (capCup 0 1)), smul_smul,
    invOf_mul_self, one_smul, mul_smul_comm, capCup_mul_capCup_two, smul_smul,
    hδ.val_inv_mul, one_smul, sub_self]

/-- The cap-cup generator `e` annihilates `minusIdempotent k δ`. -/
@[simp] theorem capCup_mul_minusIdempotent [Invertible (2 : k)] :
    of (capCup 0 1) * minusIdempotent k δ = 0 := by
  rw [minusIdempotent_def, mul_smul_comm, mul_sub, mul_one,
    of_capCup_mul_of_permToBrauer_swap, sub_self, smul_zero]

/-- Explicit Peirce algebra isomorphism `(k × k × k) ≃ₐ[k] BrauerAlgebra k δ 2` sending
`(a, b, c) ↦ a • p_tr + b • p_+ + c • p_-` when `2` and `δ` are invertible in `k`. -/
noncomputable def peirceTwoAlgEquiv [Invertible (2 : k)] (hδ : IsUnit δ) :
    (k × k × k) ≃ₐ[k] BrauerAlgebra k δ 2 :=
  AlgEquiv.ofAlgHom
    { toFun := fun t ↦
        t.1 • traceIdempotent hδ + t.2.1 • plusIdempotent hδ + t.2.2 • minusIdempotent k δ
      map_one' := by
        simp only [Prod.fst_one, Prod.snd_one, one_smul,
          traceIdempotent_add_plusIdempotent_add_minusIdempotent]
      map_mul' := fun ⟨_, _, _⟩ ⟨_, _, _⟩ ↦ by
        simp only [Prod.mk_mul_mk]
        conv_lhs =>
          rw [← isIdempotentElem_traceIdempotent hδ, ← isIdempotentElem_plusIdempotent hδ,
            ← isIdempotentElem_minusIdempotent (k := k) (δ := δ)]
        simp only [add_mul, mul_add, smul_mul_smul_comm, traceIdempotent_mul_plusIdempotent,
          traceIdempotent_mul_minusIdempotent, plusIdempotent_mul_traceIdempotent,
          plusIdempotent_mul_minusIdempotent, minusIdempotent_mul_traceIdempotent,
          minusIdempotent_mul_plusIdempotent, smul_zero, add_zero, zero_add]
      map_zero' := by simp
      map_add' := fun ⟨_, _, _⟩ ⟨_, _, _⟩ ↦ by simp only [Prod.mk_add_mk, add_smul]; abel
      commutes' := fun r ↦ by
        change r • traceIdempotent hδ + r • plusIdempotent hδ + r • minusIdempotent k δ = _
        rw [Algebra.algebraMap_eq_smul_one, ← smul_add, ← smul_add,
          traceIdempotent_add_plusIdempotent_add_minusIdempotent] }
    (liftTwo (1, 1, -1) (δ, 0, 0) (by ext <;> simp) (by ext <;> simp)
      (by ext <;> simp) (by ext <;> simp))
    (algHom_ext_two
      (by
        simp only [AlgHom.coe_comp, Function.comp_apply, liftTwo_of_permToBrauer_swap,
          AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, one_smul, neg_smul,
          AlgHom.id_apply, traceIdempotent_def, plusIdempotent_def, minusIdempotent_def,
          add_sub_cancel, smul_add, smul_sub]
        abel_nf; rw [two_smul, ← add_smul, invOf_two_add_invOf_two, one_smul])
      (by
        simp only [AlgHom.coe_comp, Function.comp_apply, liftTwo_of_capCup,
          AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, zero_smul, add_zero,
          AlgHom.id_apply, traceIdempotent_def, smul_smul, hδ.mul_val_inv, one_smul]))
    (by
      ext ⟨a, b, c⟩ : 1
      simp only [AlgHom.coe_comp, Function.comp_apply, AlgHom.coe_mk, RingHom.coe_mk,
        MonoidHom.coe_mk, OneHom.coe_mk, AlgHom.id_apply, traceIdempotent_def, plusIdempotent_def,
        minusIdempotent_def, map_add, map_sub, map_smul, map_one, liftTwo_of_permToBrauer_swap,
        liftTwo_of_capCup]
      have hinv : ((hδ.unit⁻¹ : kˣ) : k) * δ = 1 := hδ.val_inv_mul
      have htwo : ⅟(2 : k) * 2 = 1 := invOf_mul_self (2 : k)
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · simp only [Prod.smul_fst, Prod.fst_add, Prod.fst_sub, Prod.fst_one, smul_eq_mul]
        linear_combination a * hinv + b * htwo - b * hinv
      · simp only [Prod.smul_snd, Prod.smul_fst, Prod.snd_add, Prod.snd_sub, Prod.snd_one,
          Prod.fst_add, Prod.fst_sub, Prod.fst_one, smul_eq_mul]
        linear_combination b * htwo
      · simp only [Prod.smul_snd, Prod.snd_add, Prod.snd_sub, Prod.snd_one, smul_eq_mul]
        linear_combination c * htwo)

/-- Evaluation of `peirceTwoAlgEquiv hδ` on a triple `(a, b, c) : k × k × k`. -/
@[simp, grind =]
theorem peirceTwoAlgEquiv_apply [Invertible (2 : k)] (hδ : IsUnit δ) (t : k × k × k) :
    peirceTwoAlgEquiv hδ t =
      t.1 • traceIdempotent hδ + t.2.1 • plusIdempotent hδ + t.2.2 • minusIdempotent k δ := (rfl)

/-- Evaluation of `(peirceTwoAlgEquiv hδ).symm` on the crossing generator `s`. -/
theorem peirceTwoAlgEquiv_symm_of_permToBrauer_swap [Invertible (2 : k)] (hδ : IsUnit δ) :
    (peirceTwoAlgEquiv hδ).symm (of (permToBrauer (Equiv.swap 0 1))) = (1, 1, -1) :=
  liftTwo_of_permToBrauer_swap ..

/-- Evaluation of `(peirceTwoAlgEquiv hδ).symm` on the cap-cup generator `e`. -/
theorem peirceTwoAlgEquiv_symm_of_capCup [Invertible (2 : k)] (hδ : IsUnit δ) :
    (peirceTwoAlgEquiv hδ).symm (of (capCup 0 1)) = (δ, 0, 0) :=
  liftTwo_of_capCup ..

/-- Explicit coefficient formula for `(peirceTwoAlgEquiv hδ).symm` on any element of
`BrauerAlgebra k δ 2`. -/
@[simp, grind =] theorem peirceTwoAlgEquiv_symm_apply [Invertible (2 : k)] (hδ : IsUnit δ)
    (x : BrauerAlgebra k δ 2) :
    (peirceTwoAlgEquiv hδ).symm x =
      (x.coeff (permToBrauer 1) + x.coeff (permToBrauer (Equiv.swap 0 1)) +
        δ * x.coeff (capCup 0 1),
       x.coeff (permToBrauer 1) + x.coeff (permToBrauer (Equiv.swap 0 1)),
       x.coeff (permToBrauer 1) - x.coeff (permToBrauer (Equiv.swap 0 1))) := by
  conv_lhs => rw [brauerAlgebra_two_eq x]
  simp only [map_add, map_smul, map_one, peirceTwoAlgEquiv_symm_of_permToBrauer_swap,
    peirceTwoAlgEquiv_symm_of_capCup]
  ext <;> simp [smul_eq_mul] <;> ring

end Idempotents
end BrauerAlgebra
end TauCeti

end
