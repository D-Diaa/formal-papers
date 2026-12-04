module

public import PaperLib.GroupTheory.Perm.Automorphism.Basic

import Mathlib.Tactic.FinCases
import TauCeti.GroupTheory.Perm.Coxeter

/-!
# Explicit Outer Automorphisms of `Equiv.Perm (Fin 6)`

This module constructs the explicit order-10 outer automorphism `Equiv.Perm.finSixOuterAut` and the
order-2 outer involution `Equiv.Perm.finSixOuterAutInv` of `Equiv.Perm (Fin 6)` via the type-`A₅`
Coxeter presentation `TauCeti.permCoxeterSystem 6`, establishes the dichotomy showing that every
automorphism of `Equiv.Perm (Fin 6)` either preserves transpositions (hence is inner) or sends
transpositions to products of three disjoint transpositions (hence lies in the outer coset of
`finSixOuterAut`), and proves `MulAut.OutAut (Equiv.Perm (Fin 6)) ≃* Multiplicative (ZMod 2)`.

## Main declarations

- `Equiv.Perm.finSixOuterAut`, `Equiv.Perm.finSixOuterAut_apply_transposition`,
  `Equiv.Perm.cycleType_finSixOuterAut_swap_zero_one`,
  `Equiv.Perm.finSixOuterAut_notMem_innerAut`, `Equiv.Perm.finSixOuterAut_sq`,
  `Equiv.Perm.orderOf_finSixOuterAut`, `Equiv.Perm.orderOf_outAutMk_finSixOuterAut`:
  explicit outer automorphism of order `10` with outer class of order `2`.
- `Equiv.Perm.finSixOuterAutInv`, `Equiv.Perm.finSixOuterAutInv_sq`,
  `Equiv.Perm.finSixOuterAutInv_notMem_innerAut`, `Equiv.Perm.orderOf_finSixOuterAutInv`,
  `Equiv.Perm.outAutMk_finSixOuterAutInv`: explicit outer involution of order `2`.
- `Equiv.Perm.mulAut_fin_six_dichotomy`, `Equiv.Perm.outAutFinSixEquiv`,
  `Equiv.Perm.outAutFinSixEquiv_outAutMk_finSixOuterAut`,
  `Equiv.Perm.outAutFinSixEquiv_symm_ofAdd_one`: dichotomy and isomorphism
  `MulAut.OutAut (Equiv.Perm (Fin 6)) ≃* Multiplicative (ZMod 2)`.
-/

public section

namespace Equiv.Perm

section FinSixOuter

private def finSixOuterGen : Fin 5 → Perm (Fin 6)
  | 0 => Equiv.swap 0 1 * Equiv.swap 2 3 * Equiv.swap 4 5
  | 1 => Equiv.swap 1 2 * Equiv.swap 0 4 * Equiv.swap 3 5
  | 2 => Equiv.swap 0 2 * Equiv.swap 1 3 * Equiv.swap 4 5
  | 3 => Equiv.swap 0 1 * Equiv.swap 2 4 * Equiv.swap 3 5
  | 4 => Equiv.swap 1 2 * Equiv.swap 0 3 * Equiv.swap 4 5

private lemma finSixOuterGen_isLiftable : (CoxeterMatrix.A (6 - 1)).IsLiftable finSixOuterGen := by
  intro i j; fin_cases i <;> fin_cases j <;> (ext x; fin_cases x <;> rfl)

private noncomputable def finSixOuterHom : Perm (Fin 6) →* Perm (Fin 6) :=
  (TauCeti.permCoxeterSystem 6).lift ⟨finSixOuterGen, finSixOuterGen_isLiftable⟩

private lemma finSixOuterHom_transposition (i : Fin 5) :
    finSixOuterHom (TauCeti.BraidGroup.transposition i) = finSixOuterGen i := by
  rw [← TauCeti.permCoxeterSystem_simple (n := 6) i]
  exact (TauCeti.permCoxeterSystem 6).lift_apply_simple finSixOuterGen_isLiftable i

private lemma ker_finSixOuterHom_eq_bot : finSixOuterHom.ker = ⊥ := by
  rcases normal_eq_bot_or_alternating_or_top (by decide : 5 ≤ 6) finSixOuterHom.ker with
    hbot | halt | htop
  · exact hbot
  · exfalso
    let w : Perm (Fin 6) :=
      TauCeti.BraidGroup.transposition (n := 6) 0 * TauCeti.BraidGroup.transposition (n := 6) 1
    have hw_alt : w ∈ alternatingGroup (Fin 6) := by
      rw [Equiv.Perm.mem_alternatingGroup, map_mul, TauCeti.BraidGroup.transposition_eq_swap,
        TauCeti.BraidGroup.transposition_eq_swap,
        sign_swap (TauCeti.BraidGroup.strand_ne_strandSucc (n := 6) 0),
        sign_swap (TauCeti.BraidGroup.strand_ne_strandSucc (n := 6) 1)]
      decide
    have hev : finSixOuterHom w 0 = 0 := by
      rw [MonoidHom.mem_ker.mp (halt ▸ hw_alt)]; rfl
    have hval : finSixOuterHom w 0 = (finSixOuterGen 0 * finSixOuterGen 1) 0 := by
      simp [w, map_mul, finSixOuterHom_transposition]
    exact absurd (hval ▸ hev) (by decide)
  · exfalso
    have h1 := MonoidHom.mem_ker.mp
      (htop ▸ Subgroup.mem_top (TauCeti.BraidGroup.transposition (n := 6) 0))
    rw [finSixOuterHom_transposition] at h1
    exact absurd (DFunLike.congr_fun h1 0) (by decide)

/-- Explicit outer automorphism of `Equiv.Perm (Fin 6)` constructed via
`(TauCeti.permCoxeterSystem 6).lift`. -/
noncomputable def finSixOuterAut : MulAut (Perm (Fin 6)) :=
  MulEquiv.ofBijective finSixOuterHom
    (Finite.injective_iff_bijective.mp ((MonoidHom.ker_eq_bot_iff _).mp ker_finSixOuterHom_eq_bot))

/-- Evaluation of `Equiv.Perm.finSixOuterAut` on each adjacent transposition `s_i`. -/
@[simp]
theorem finSixOuterAut_apply_transposition (i : Fin 5) :
    finSixOuterAut (TauCeti.BraidGroup.transposition i) =
      match i with
      | 0 => Equiv.swap 0 1 * Equiv.swap 2 3 * Equiv.swap 4 5
      | 1 => Equiv.swap 1 2 * Equiv.swap 0 4 * Equiv.swap 3 5
      | 2 => Equiv.swap 0 2 * Equiv.swap 1 3 * Equiv.swap 4 5
      | 3 => Equiv.swap 0 1 * Equiv.swap 2 4 * Equiv.swap 3 5
      | 4 => Equiv.swap 1 2 * Equiv.swap 0 3 * Equiv.swap 4 5 := by
  change finSixOuterHom (TauCeti.BraidGroup.transposition i) = _
  rw [finSixOuterHom_transposition]
  fin_cases i <;> rfl

/-- `Equiv.Perm.finSixOuterAut` maps `Equiv.swap 0 1` to `(0 1)(2 3)(4 5)` with cycle type
`{2, 2, 2}`. -/
theorem cycleType_finSixOuterAut_swap_zero_one :
    (finSixOuterAut (Equiv.swap (0 : Fin 6) 1)).cycleType = {2, 2, 2} := by
  have hs0 : Equiv.swap (0 : Fin 6) 1 = TauCeti.BraidGroup.transposition (0 : Fin 5) := by
    rw [TauCeti.BraidGroup.transposition_eq_swap]
    congr 1 <;> exact Fin.ext (by simp)
  rw [hs0, finSixOuterAut_apply_transposition 0]
  have h12 : Disjoint (Equiv.swap (0 : Fin 6) 1) (Equiv.swap 2 3) :=
    Equiv.Perm.disjoint_swap_swap (by decide)
  have h3 : Disjoint (Equiv.swap (0 : Fin 6) 1 * Equiv.swap 2 3) (Equiv.swap 4 5) :=
    fun x ↦ by fin_cases x <;> decide
  rw [h3.cycleType_mul, h12.cycleType_mul, (isCycle_swap (by decide)).cycleType,
    (isCycle_swap (by decide)).cycleType, (isCycle_swap (by decide)).cycleType,
    card_support_swap (by decide), card_support_swap (by decide), card_support_swap (by decide)]
  rfl

/-- `Equiv.Perm.finSixOuterAut` is not an inner automorphism of `Equiv.Perm (Fin 6)`. -/
theorem finSixOuterAut_notMem_innerAut :
    finSixOuterAut ∉ MulAut.innerAut (Perm (Fin 6)) := by
  rw [MulAut.mem_innerAut_iff]; rintro ⟨g, hg⟩
  have hct : (finSixOuterAut (Equiv.swap (0 : Fin 6) 1)).cycleType =
      (Equiv.swap (0 : Fin 6) 1).cycleType := by
    rw [← hg, MulAut.conj_apply, cycleType_conj]
  rw [cycleType_finSixOuterAut_swap_zero_one, (isCycle_swap (by decide)).cycleType,
    card_support_swap (by decide)] at hct
  have hcard := congrArg Multiset.card hct
  simp at hcard

private abbrev finSixSqWitness : Perm (Fin 6) :=
  Equiv.swap 2 4 * Equiv.swap 2 1 * Equiv.swap 2 5 * Equiv.swap 2 0

private lemma finSixOuterAut_sq_apply_transposition (i : Fin 5) :
    (finSixOuterAut ^ 2) (TauCeti.BraidGroup.transposition i) =
      MulAut.conj finSixSqWitness (TauCeti.BraidGroup.transposition i) := by
  have hs : ∀ j : Fin 5,
      TauCeti.BraidGroup.transposition (n := 6) j =
        Equiv.swap ⟨j.1, by omega⟩ ⟨j.1 + 1, by omega⟩ := fun j ↦ by
    rw [TauCeti.BraidGroup.transposition_eq_swap]
    congr 1 <;> exact Fin.ext (by simp)
  have hf : ∀ j : Fin 5,
      finSixOuterAut (TauCeti.BraidGroup.transposition (n := 6) j) = finSixOuterGen j := fun j ↦
    finSixOuterHom_transposition j
  have hs0 : Equiv.swap (0 : Fin 6) 1 = TauCeti.BraidGroup.transposition 0 := (hs 0).symm
  have hs1 : Equiv.swap (1 : Fin 6) 2 = TauCeti.BraidGroup.transposition 1 := (hs 1).symm
  have hs2 : Equiv.swap (2 : Fin 6) 3 = TauCeti.BraidGroup.transposition 2 := (hs 2).symm
  have hs3 : Equiv.swap (3 : Fin 6) 4 = TauCeti.BraidGroup.transposition 3 := (hs 3).symm
  have hs4 : Equiv.swap (4 : Fin 6) 5 = TauCeti.BraidGroup.transposition 4 := (hs 4).symm
  have hf02 : finSixOuterAut (Equiv.swap 0 2) =
      Equiv.swap 0 3 * Equiv.swap 1 5 * Equiv.swap 2 4 := by
    have h02 : Equiv.swap (0 : Fin 6) 2 = TauCeti.BraidGroup.transposition 0 *
        TauCeti.BraidGroup.transposition 1 * TauCeti.BraidGroup.transposition 0 := by
      rw [hs 0, hs 1]; decide
    rw [h02, map_mul, map_mul, hf 0, hf 1]; decide
  have hf13 : finSixOuterAut (Equiv.swap 1 3) =
      Equiv.swap 0 3 * Equiv.swap 1 4 * Equiv.swap 2 5 := by
    have h13 : Equiv.swap (1 : Fin 6) 3 = TauCeti.BraidGroup.transposition 1 *
        TauCeti.BraidGroup.transposition 2 * TauCeti.BraidGroup.transposition 1 := by
      rw [hs 1, hs 2]; decide
    rw [h13, map_mul, map_mul, hf 1, hf 2]; decide
  have hf24 : finSixOuterAut (Equiv.swap 2 4) =
      Equiv.swap 0 5 * Equiv.swap 1 4 * Equiv.swap 2 3 := by
    have h24 : Equiv.swap (2 : Fin 6) 4 = TauCeti.BraidGroup.transposition 2 *
        TauCeti.BraidGroup.transposition 3 * TauCeti.BraidGroup.transposition 2 := by
      rw [hs 2, hs 3]; decide
    rw [h24, map_mul, map_mul, hf 2, hf 3]; decide
  have hf35 : finSixOuterAut (Equiv.swap 3 5) =
      Equiv.swap 0 4 * Equiv.swap 1 5 * Equiv.swap 2 3 := by
    have h35 : Equiv.swap (3 : Fin 6) 5 = TauCeti.BraidGroup.transposition 3 *
        TauCeti.BraidGroup.transposition 4 * TauCeti.BraidGroup.transposition 3 := by
      rw [hs 3, hs 4]; decide
    rw [h35, map_mul, map_mul, hf 3, hf 4]; decide
  have hf03 : finSixOuterAut (Equiv.swap 0 3) =
      Equiv.swap 0 5 * Equiv.swap 1 2 * Equiv.swap 3 4 := by
    have h03 : Equiv.swap (0 : Fin 6) 3 = TauCeti.BraidGroup.transposition 0 *
        Equiv.swap 1 3 * TauCeti.BraidGroup.transposition 0 := by
      rw [hs 0]; decide
    rw [h03, map_mul, map_mul, hf 0, hf13]; decide
  have hf04 : finSixOuterAut (Equiv.swap 0 4) =
      Equiv.swap 0 4 * Equiv.swap 1 3 * Equiv.swap 2 5 := by
    have h04 : Equiv.swap (0 : Fin 6) 4 = TauCeti.BraidGroup.transposition 0 *
        (TauCeti.BraidGroup.transposition 1 * Equiv.swap 2 4 *
          TauCeti.BraidGroup.transposition 1) * TauCeti.BraidGroup.transposition 0 := by
      rw [hs 0, hs 1]; decide
    conv_lhs => rw [h04]
    rw [map_mul, map_mul, map_mul, map_mul, hf 0, hf 1, hf24]; decide
  fin_cases i <;> rw [pow_two, MulAut.mul_apply, MulAut.conj_apply]
  · change finSixOuterAut (finSixOuterAut (TauCeti.BraidGroup.transposition 0)) =
      finSixSqWitness * TauCeti.BraidGroup.transposition 0 * finSixSqWitness⁻¹
    rw [hf 0, finSixOuterGen, map_mul, map_mul, hs0, hs2, hs4, hf 0, hf 2, hf 4, hs 0]; decide
  · change finSixOuterAut (finSixOuterAut (TauCeti.BraidGroup.transposition 1)) =
      finSixSqWitness * TauCeti.BraidGroup.transposition 1 * finSixSqWitness⁻¹
    rw [hf 1, finSixOuterGen, map_mul, map_mul, hs1, hf 1, hf04, hf35, hs 1]; decide
  · change finSixOuterAut (finSixOuterAut (TauCeti.BraidGroup.transposition 2)) =
      finSixSqWitness * TauCeti.BraidGroup.transposition 2 * finSixSqWitness⁻¹
    rw [hf 2, finSixOuterGen, map_mul, map_mul, hs4, hf02, hf13, hf 4, hs 2]; decide
  · change finSixOuterAut (finSixOuterAut (TauCeti.BraidGroup.transposition 3)) =
      finSixSqWitness * TauCeti.BraidGroup.transposition 3 * finSixSqWitness⁻¹
    rw [hf 3, finSixOuterGen, map_mul, map_mul, hs0, hf 0, hf24, hf35, hs 3]; decide
  · change finSixOuterAut (finSixOuterAut (TauCeti.BraidGroup.transposition 4)) =
      finSixSqWitness * TauCeti.BraidGroup.transposition 4 * finSixSqWitness⁻¹
    rw [hf 4, finSixOuterGen, map_mul, map_mul, hs1, hs4, hf 1, hf03, hf 4, hs 4]; decide

/-- The square of `Equiv.Perm.finSixOuterAut` is inner conjugation by the 5-cycle
`(2 0 5 1 4)`. -/
theorem finSixOuterAut_sq :
    finSixOuterAut ^ 2 =
      MulAut.conj (Equiv.swap 2 4 * Equiv.swap 2 1 * Equiv.swap 2 5 * Equiv.swap 2 0) := by
  apply MulEquiv.toMonoidHom_injective
  refine (TauCeti.permCoxeterSystem 6).ext_simple fun i ↦ ?_
  rw [TauCeti.permCoxeterSystem_simple]
  exact finSixOuterAut_sq_apply_transposition i

/-- `Equiv.Perm.finSixOuterAut` has order `10` in `MulAut (Equiv.Perm (Fin 6))`. -/
theorem orderOf_finSixOuterAut : orderOf finSixOuterAut = 10 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hconj_inj : Function.Injective (MulAut.conj : Perm (Fin 6) →* MulAut (Perm (Fin 6))) := by
    rw [← MonoidHom.ker_eq_bot_iff, MulAut.ker_conj_eq_center]
    exact center_eq_bot_of_three_le (by simp)
  have hord_h : orderOf finSixSqWitness = 5 := by
    refine orderOf_eq_prime ?_ (fun h1 ↦ absurd (DFunLike.congr_fun h1 0) (by decide))
    ext x; fin_cases x <;> rfl
  have hord_sq : orderOf (finSixOuterAut ^ 2) = 5 := by
    rw [finSixOuterAut_sq, orderOf_injective _ hconj_inj finSixSqWitness]
    exact hord_h
  have hpow10 : finSixOuterAut ^ 10 = 1 := by
    rw [show (10 : ℕ) = 2 * 5 from rfl, pow_mul, ← hord_sq, pow_orderOf_eq_one]
  have hdvd10 : orderOf finSixOuterAut ∣ 10 := orderOf_dvd_of_pow_eq_one hpow10
  have hdvd5 : 5 ∣ orderOf finSixOuterAut := by
    rw [← hord_sq]; exact orderOf_dvd_of_pow_eq_one (by rw [← pow_mul, mul_comm, pow_mul,
      pow_orderOf_eq_one, one_pow])
  have hpos : 0 < orderOf finSixOuterAut :=
    orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨10, by decide, hpow10⟩)
  have hle : orderOf finSixOuterAut ≤ 10 := Nat.le_of_dvd (by decide) hdvd10
  obtain ⟨m, hm⟩ := hdvd5
  rcases (by omega : m = 1 ∨ m = 2) with rfl | rfl
  · exfalso
    have hpow : finSixOuterAut = (finSixOuterAut ^ 2) ^ 3 := by
      have h5 : orderOf finSixOuterAut = 5 := by omega
      have h6 : finSixOuterAut ^ 6 = finSixOuterAut := by
        calc finSixOuterAut ^ 6 = finSixOuterAut ^ 5 * finSixOuterAut := by rw [pow_succ]
          _ = 1 * finSixOuterAut := by rw [← h5, pow_orderOf_eq_one]
          _ = finSixOuterAut := one_mul _
      rw [← pow_mul]; exact h6.symm
    exact finSixOuterAut_notMem_innerAut ⟨finSixSqWitness ^ 3, by
      rw [hpow, finSixOuterAut_sq, map_pow]⟩
  · omega

/-- The outer class of `Equiv.Perm.finSixOuterAut` in `MulAut.OutAut (Equiv.Perm (Fin 6))` has
order `2`. -/
theorem orderOf_outAutMk_finSixOuterAut :
    orderOf (MulAut.outAutMk (Perm (Fin 6)) finSixOuterAut) = 2 := by
  refine orderOf_eq_prime ?_ fun h1 ↦ ?_
  · rw [← map_pow, finSixOuterAut_sq, MulAut.outAutMk_conj]
  · rw [MulAut.outAutMk_apply, QuotientGroup.eq_one_iff] at h1
    exact finSixOuterAut_notMem_innerAut h1

/-- Explicit outer involution of `Equiv.Perm (Fin 6)` defined by
`MulAut.conj ((3 4)(3 5)) * finSixOuterAut`. -/
noncomputable def finSixOuterAutInv : MulAut (Perm (Fin 6)) :=
  MulAut.conj (Equiv.swap 3 4 * Equiv.swap 3 5) * finSixOuterAut

/-- `Equiv.Perm.finSixOuterAutInv` is an involution (`finSixOuterAutInv ^ 2 = 1`). -/
theorem finSixOuterAutInv_sq : finSixOuterAutInv ^ 2 = 1 := by
  let g : Perm (Fin 6) := Equiv.swap 3 4 * Equiv.swap 3 5
  have hg : g = TauCeti.BraidGroup.transposition (n := 6) 4 *
      TauCeti.BraidGroup.transposition (n := 6) 3 := by
    rw [TauCeti.BraidGroup.transposition_eq_swap, TauCeti.BraidGroup.transposition_eq_swap]
    have h4a : TauCeti.BraidGroup.strand (n := 6) 4 = 4 := Fin.ext (by simp)
    have h4b : TauCeti.BraidGroup.strandSucc (n := 6) 4 = 5 := Fin.ext (by simp)
    have h3a : TauCeti.BraidGroup.strand (n := 6) 3 = 3 := Fin.ext (by simp)
    have h3b : TauCeti.BraidGroup.strandSucc (n := 6) 3 = 4 := Fin.ext (by simp)
    rw [h4a, h4b, h3a, h3b]; ext x; fin_cases x <;> rfl
  have hconj_eq : finSixOuterAutInv ^ 2 =
      MulAut.conj (g * finSixOuterAut g * finSixSqWitness) := by
    ext x : 1
    rw [pow_two, MulAut.mul_apply, finSixOuterAutInv, MulAut.mul_apply, MulAut.mul_apply]
    change MulAut.conj g (finSixOuterAut (MulAut.conj g (finSixOuterAut x))) =
      MulAut.conj (g * finSixOuterAut g * finSixSqWitness) x
    rw [MulAut.conj_apply, MulAut.conj_apply, map_mul, map_mul, map_inv]
    have hsq : finSixOuterAut (finSixOuterAut x) = finSixSqWitness * x * finSixSqWitness⁻¹ := by
      rw [← MulAut.mul_apply, ← pow_two, finSixOuterAut_sq, MulAut.conj_apply]
    rw [hsq, MulAut.conj_apply]
    group
  have hg1 : g * finSixOuterAut g * finSixSqWitness = 1 := by
    have hfg : finSixOuterAut g =
        (Equiv.swap 1 2 * Equiv.swap 0 3 * Equiv.swap 4 5) *
          (Equiv.swap 0 1 * Equiv.swap 2 4 * Equiv.swap 3 5) := by
      rw [hg, map_mul, finSixOuterAut_apply_transposition 4, finSixOuterAut_apply_transposition 3]
    rw [hfg]; ext x; fin_cases x <;> rfl
  rw [hconj_eq, hg1, map_one]

/-- `Equiv.Perm.finSixOuterAutInv` is not an inner automorphism of `Equiv.Perm (Fin 6)`. -/
theorem finSixOuterAutInv_notMem_innerAut :
    finSixOuterAutInv ∉ MulAut.innerAut (Perm (Fin 6)) := by
  intro hmem
  have hinv : finSixOuterAut =
      (MulAut.conj (Equiv.swap (3 : Fin 6) 4 * Equiv.swap 3 5))⁻¹ * finSixOuterAutInv := by
    rw [finSixOuterAutInv, inv_mul_cancel_left]
  exact finSixOuterAut_notMem_innerAut
    (hinv ▸ (MulAut.innerAut _).mul_mem ((MulAut.innerAut _).inv_mem ⟨_, rfl⟩) hmem)

/-- `Equiv.Perm.finSixOuterAutInv` has order `2` in `MulAut (Equiv.Perm (Fin 6))`. -/
theorem orderOf_finSixOuterAutInv : orderOf finSixOuterAutInv = 2 :=
  orderOf_eq_prime finSixOuterAutInv_sq fun h1 ↦
    finSixOuterAutInv_notMem_innerAut (h1 ▸ (MulAut.innerAut _).one_mem)

/-- `Equiv.Perm.finSixOuterAutInv` represents the same outer automorphism class as
`Equiv.Perm.finSixOuterAut`. -/
theorem outAutMk_finSixOuterAutInv :
    MulAut.outAutMk (Perm (Fin 6)) finSixOuterAutInv =
      MulAut.outAutMk (Perm (Fin 6)) finSixOuterAut := by
  rw [finSixOuterAutInv, map_mul, MulAut.outAutMk_conj, one_mul]

/-- Every automorphism of `Equiv.Perm (Fin 6)` either preserves transpositions (hence is inner) or
sends every transposition to cycle type `{2, 2, 2}`, in which case `finSixOuterAut⁻¹ * φ`
preserves transpositions (hence is inner). -/
theorem mulAut_fin_six_dichotomy (φ : MulAut (Perm (Fin 6))) :
    ((∀ σ : Perm (Fin 6), σ.IsSwap → (φ σ).IsSwap) ∧
        φ ∈ MulAut.innerAut (Perm (Fin 6))) ∨
      ((∀ σ : Perm (Fin 6), σ.IsSwap → (φ σ).cycleType = {2, 2, 2}) ∧
        (∀ σ : Perm (Fin 6), σ.IsSwap → ((finSixOuterAut⁻¹ * φ) σ).IsSwap) ∧
        finSixOuterAut⁻¹ * φ ∈ MulAut.innerAut (Perm (Fin 6))) := by
  let σ₀ : Perm (Fin 6) := Equiv.swap 0 1
  have hσ₀ : σ₀.IsSwap := ⟨0, 1, by decide, rfl⟩
  have hord : orderOf (φ σ₀) = 2 := by rw [MulEquiv.orderOf_eq]; exact orderOf_swap_eq_two hσ₀
  obtain ⟨k, hk1, hk2n, hct⟩ := (orderOf_eq_two_iff_cycleType_eq_replicate (φ σ₀)).mp hord
  rw [Fintype.card_fin] at hk2n
  have hk_ne2 : k ≠ 2 := by
    rintro rfl
    have hlt := card_filter_cycleType_eq_singleton_two_lt_replicate (by decide : 5 ≤ 6)
      (by decide : 2 ≤ 2) (by decide : 2 * 2 ≤ 6) (by decide)
    have hbij := card_cycleType_singleton_two_eq_of_mulAut φ hσ₀ hct
    omega
  have hct_all : ∀ σ : Perm (Fin 6), σ.IsSwap → (φ σ).cycleType = Multiset.replicate k 2 := by
    intro σ hσ
    have hconj := φ.toMonoidHom.map_isConj (isConj_iff_cycleType_eq.mpr
      (((isSwap_iff_cycleType_eq_singleton_two σ₀).mp hσ₀).trans
        ((isSwap_iff_cycleType_eq_singleton_two σ).mp hσ).symm))
    exact (isConj_iff_cycleType_eq.mp hconj).symm.trans hct
  rcases (by omega : k = 1 ∨ k = 3) with rfl | rfl
  · left
    have hpres : ∀ σ : Perm (Fin 6), σ.IsSwap → (φ σ).IsSwap := fun σ hσ ↦
      (isSwap_iff_cycleType_eq_singleton_two _).mpr (by simpa using hct_all σ hσ)
    obtain ⟨g, rfl⟩ := exists_conj_eq_of_forall_isSwap (by decide : 5 ≤ 6) φ hpres
    exact ⟨hpres, ⟨g, rfl⟩⟩
  · right
    have h222 : ∀ σ : Perm (Fin 6), σ.IsSwap → (φ σ).cycleType = {2, 2, 2} := fun σ hσ ↦ by
      simpa using hct_all σ hσ
    let C1 := Finset.univ.filter fun τ : Perm (Fin 6) ↦ τ.cycleType = {2}
    let C3 := Finset.univ.filter fun τ : Perm (Fin 6) ↦ τ.cycleType = {2, 2, 2}
    have hC1 : C1.card = 15 := by
      have h := card_filter_cycleType_eq_replicate_two_mul 6 1
      change C1.card * (2 ^ 1 * Nat.factorial 1) = Nat.descFactorial 6 (2 * 1) at h
      rw [show Nat.descFactorial 6 (2 * 1) = 30 from by decide,
        show 2 ^ 1 * Nat.factorial 1 = 2 from by decide] at h
      omega
    have hC3 : C3.card = 15 := by
      have h := card_filter_cycleType_eq_replicate_two_mul 6 3
      change C3.card * (2 ^ 3 * Nat.factorial 3) = Nat.descFactorial 6 (2 * 3) at h
      rw [show Nat.descFactorial 6 (2 * 3) = 720 from by decide,
        show 2 ^ 3 * Nat.factorial 3 = 48 from by decide] at h
      omega
    have himg : C1.image finSixOuterAut = C3 := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro ρ hρ
        rw [Finset.mem_image] at hρ
        rcases hρ with ⟨τ, hτ, rfl⟩
        have hτ2 : τ.cycleType = {2} := (Finset.mem_filter.mp hτ).2
        have hconj := finSixOuterAut.toMonoidHom.map_isConj (isConj_iff_cycleType_eq.mpr
          (((isSwap_iff_cycleType_eq_singleton_two σ₀).mp hσ₀).trans hτ2.symm))
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (isConj_iff_cycleType_eq.mp hconj).symm.trans cycleType_finSixOuterAut_swap_zero_one⟩
      · rw [Finset.card_image_of_injective _ finSixOuterAut.injective, hC1, hC3]
    have hpres : ∀ σ : Perm (Fin 6), σ.IsSwap → ((finSixOuterAut⁻¹ * φ) σ).IsSwap := by
      intro σ hσ
      have hmem : φ σ ∈ C3 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h222 σ hσ⟩
      rw [← himg, Finset.mem_image] at hmem
      obtain ⟨τ, hτ, hτeq⟩ := hmem
      have heq : (finSixOuterAut⁻¹ * φ) σ = τ := by rw [MulAut.mul_apply, ← hτeq]; simp
      rw [heq, isSwap_iff_cycleType_eq_singleton_two]
      exact (Finset.mem_filter.mp hτ).2
    obtain ⟨g, hg⟩ :=
      exists_conj_eq_of_forall_isSwap (by decide : 5 ≤ 6) (finSixOuterAut⁻¹ * φ) hpres
    exact ⟨h222, hpres, ⟨g, hg.symm⟩⟩

private noncomputable def outAutFinSixInvHom :
    Multiplicative (ZMod 2) →* MulAut.OutAut (Perm (Fin 6)) where
  toFun z := if Multiplicative.toAdd z = 0 then 1 else MulAut.outAutMk (Perm (Fin 6)) finSixOuterAut
  map_one' := by simp
  map_mul' x y := by
    let a : MulAut.OutAut (Perm (Fin 6)) := MulAut.outAutMk (Perm (Fin 6)) finSixOuterAut
    have ha_sq : a ^ 2 = 1 := by
      rw [← pow_orderOf_eq_one a, orderOf_outAutMk_finSixOuterAut]
    rcases Multiplicative.ofAdd.surjective x with ⟨x', rfl⟩
    rcases Multiplicative.ofAdd.surjective y with ⟨y', rfl⟩
    change (if x' + y' = 0 then (1 : MulAut.OutAut (Perm (Fin 6))) else a) =
      (if x' = 0 then 1 else a) * (if y' = 0 then 1 else a)
    have hz1ne : (1 : ZMod 2) ≠ 0 := by decide
    have hz2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    rcases hz2 x' with rfl | rfl <;> rcases hz2 y' with rfl | rfl
    · rw [show (0 : ZMod 2) + 0 = 0 from by decide, ite_eq_left rfl, one_mul]
    · rw [show (0 : ZMod 2) + 1 = 1 from by decide, ite_eq_right hz1ne,
        ite_eq_left rfl, one_mul]
    · rw [show (1 : ZMod 2) + 0 = 1 from by decide, ite_eq_right hz1ne,
        ite_eq_left rfl, mul_one]
    · rw [show (1 : ZMod 2) + 1 = 0 from by decide, ite_eq_left rfl,
        ite_eq_right hz1ne, ← pow_two, ha_sq]

private lemma outAutFinSixInvHom_ofAdd_one :
    outAutFinSixInvHom (Multiplicative.ofAdd 1) =
      MulAut.outAutMk (Perm (Fin 6)) finSixOuterAut := by
  change (if (1 : ZMod 2) = 0 then (1 : MulAut.OutAut (Perm (Fin 6))) else
    MulAut.outAutMk (Perm (Fin 6)) finSixOuterAut) = _
  exact ite_eq_right (by decide)

private lemma outAutFinSixInvHom_bijective : Function.Bijective outAutFinSixInvHom := by
  let a : MulAut.OutAut (Perm (Fin 6)) := MulAut.outAutMk (Perm (Fin 6)) finSixOuterAut
  have ha_ne : a ≠ 1 := fun h1 ↦ by
    have h2 := orderOf_outAutMk_finSixOuterAut
    rw [show MulAut.outAutMk (Perm (Fin 6)) finSixOuterAut = a from rfl, h1, orderOf_one] at h2
    omega
  constructor
  · intro x y hxy
    rcases Multiplicative.ofAdd.surjective x with ⟨x', rfl⟩
    rcases Multiplicative.ofAdd.surjective y with ⟨y', rfl⟩
    dsimp only [outAutFinSixInvHom, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd] at hxy
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    have hz2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    rcases hz2 x' with rfl | rfl <;> rcases hz2 y' with rfl | rfl
    · rfl
    · rw [ite_eq_left rfl, ite_eq_right h10] at hxy
      exact absurd hxy.symm ha_ne
    · rw [ite_eq_right h10, ite_eq_left rfl] at hxy
      exact absurd hxy ha_ne
    · rfl
  · intro y; rcases QuotientGroup.mk_surjective y with ⟨φ, rfl⟩
    rcases mulAut_fin_six_dichotomy φ with ⟨_, hmem⟩ | ⟨_, _, hmem⟩
    · refine ⟨Multiplicative.ofAdd 0, ?_⟩
      change (if (0 : ZMod 2) = 0 then 1 else a) = QuotientGroup.mk φ
      simp [(QuotientGroup.eq_one_iff _).mpr hmem]
    · refine ⟨Multiplicative.ofAdd 1, ?_⟩
      change (if (1 : ZMod 2) = 0 then 1 else a) = QuotientGroup.mk φ
      rw [ite_eq_right (by decide)]
      have hq : QuotientGroup.mk (finSixOuterAut⁻¹ * φ) = (1 : MulAut.OutAut (Perm (Fin 6))) :=
        (QuotientGroup.eq_one_iff _).mpr hmem
      rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, inv_mul_eq_one] at hq
      exact hq

/-- Canonical isomorphism `MulAut.OutAut (Equiv.Perm (Fin 6)) ≃* Multiplicative (ZMod 2)`
sending `MulAut.outAutMk _ finSixOuterAut` to `Multiplicative.ofAdd 1`. -/
noncomputable def outAutFinSixEquiv :
    MulAut.OutAut (Perm (Fin 6)) ≃* Multiplicative (ZMod 2) :=
  (MulEquiv.ofBijective outAutFinSixInvHom outAutFinSixInvHom_bijective).symm

/-- `Equiv.Perm.outAutFinSixEquiv` sends `(QuotientGroup.mk finSixOuterAut)` to
`Multiplicative.ofAdd 1`. -/
@[simp]
theorem outAutFinSixEquiv_mk_finSixOuterAut :
    outAutFinSixEquiv (QuotientGroup.mk finSixOuterAut : MulAut.OutAut (Perm (Fin 6))) =
      Multiplicative.ofAdd 1 := by
  rw [outAutFinSixEquiv]
  refine (MulEquiv.symm_apply_eq
    (MulEquiv.ofBijective outAutFinSixInvHom outAutFinSixInvHom_bijective)).mpr ?_
  exact outAutFinSixInvHom_ofAdd_one.symm

/-- `Equiv.Perm.outAutFinSixEquiv` sends `MulAut.outAutMk (Perm (Fin 6)) finSixOuterAut` to
`Multiplicative.ofAdd 1`. -/
theorem outAutFinSixEquiv_outAutMk_finSixOuterAut :
    outAutFinSixEquiv (MulAut.outAutMk (Perm (Fin 6)) finSixOuterAut) = Multiplicative.ofAdd 1 :=
  outAutFinSixEquiv_mk_finSixOuterAut

/-- `Equiv.Perm.outAutFinSixEquiv.symm` sends `Multiplicative.ofAdd 1` to
`MulAut.outAutMk (Perm (Fin 6)) finSixOuterAut`. -/
@[simp]
theorem outAutFinSixEquiv_symm_ofAdd_one :
    outAutFinSixEquiv.symm (Multiplicative.ofAdd 1) =
      MulAut.outAutMk (Perm (Fin 6)) finSixOuterAut := by
  rw [← outAutFinSixEquiv_outAutMk_finSixOuterAut, MulEquiv.symm_apply_apply]

end FinSixOuter

end Equiv.Perm
