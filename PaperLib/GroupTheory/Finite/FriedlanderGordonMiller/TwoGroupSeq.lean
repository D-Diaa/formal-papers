/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.Finite.FriedlanderGordonMiller.RotationalOrtho

import PaperLib.GroupTheory.Finite.FriedlanderGordonMiller.EvenCyclicProd
import PaperLib.GroupTheory.Finite.FriedlanderGordonMiller.EvenFourSplice
import PaperLib.GroupTheory.Sequenceable.SmallGroups
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-!
# Additive R-Sequenceability and Even Four-Point Splices on Non-Cyclic Abelian 2-Groups

This module proves that every finite non-cyclic abelian 2-group `∀ i : Fin t, ZMod (2 ^ (e i))`
(`2 ≤ t`, `∀ i, 1 ≤ e i`) is additively R-sequenceable
(`isAddRSequenceable_pi_two_pow`) and, whenever it is not isomorphic to the Klein
four-group `ZMod 2 × ZMod 2` (`¬ (t = 2 ∧ ∀ i, e i = 1)`), admits a rotational additive
orthomorphism satisfying `HasEvenFourSplice` (`exists_evenFourSplice_pi_two_pow`).
-/

public section

namespace PaperLib.FriedlanderGordonMiller

section BaseTables

private def zmodFourFourTable : Fin 15 → ZMod 4 × ZMod 4 :=
  ![(0, 1), (0, 2), (1, 0), (0, 3), (1, 2), (1, 1), (3, 0), (2, 0),
    (3, 1), (2, 2), (3, 2), (1, 3), (3, 3), (2, 1), (2, 3)]

private def zmodFourFourPerm : Equiv.Perm (ZMod 4 × ZMod 4) :=
  orbitTablePerm zmodFourFourTable (by decide) (by decide) (by decide)

private theorem exists_evenFourSplice_zmod_four_four :
    ∃ Φ : Equiv.Perm (ZMod 4 × ZMod 4), IsAddRotationalOrtho Φ ∧ HasEvenFourSplice Φ :=
  ⟨zmodFourFourPerm,
    isAddRotationalOrtho_orbitTablePerm zmodFourFourTable (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide),
    ⟨(0, 1), by decide, by decide, by decide, by decide, by decide⟩⟩

private def zmodTwoCubeTable : Fin 7 → ZMod 2 × (ZMod 2 × ZMod 2) :=
  ![(0, (0, 1)), (0, (1, 0)), (1, (0, 0)), (0, (1, 1)),
    (1, (1, 0)), (1, (1, 1)), (1, (0, 1))]

private def zmodTwoCubePerm : Equiv.Perm (ZMod 2 × (ZMod 2 × ZMod 2)) :=
  orbitTablePerm zmodTwoCubeTable (by decide) (by decide) (by decide)

private theorem exists_evenFourSplice_zmod_two_cube :
    ∃ Φ : Equiv.Perm (ZMod 2 × (ZMod 2 × ZMod 2)),
      IsAddRotationalOrtho Φ ∧ HasEvenFourSplice Φ :=
  ⟨zmodTwoCubePerm,
    isAddRotationalOrtho_orbitTablePerm zmodTwoCubeTable (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide),
    ⟨(0, (0, 1)), by decide, by decide, by decide, by decide, by decide⟩⟩

private def zmodTwoTwoFourTable : Fin 15 → ZMod 2 × (ZMod 2 × ZMod 4) :=
  ![(0, (0, 1)), (0, (0, 2)), (0, (1, 0)), (0, (0, 3)), (1, (0, 0)),
    (0, (1, 1)), (1, (0, 1)), (0, (1, 3)), (1, (1, 3)), (1, (0, 3)),
    (0, (1, 2)), (1, (1, 0)), (1, (1, 2)), (1, (1, 1)), (1, (0, 2))]

private def zmodTwoTwoFourPerm : Equiv.Perm (ZMod 2 × (ZMod 2 × ZMod 4)) :=
  orbitTablePerm zmodTwoTwoFourTable (by decide) (by decide) (by decide)

private theorem exists_evenFourSplice_zmod_two_two_four :
    ∃ Φ : Equiv.Perm (ZMod 2 × (ZMod 2 × ZMod 4)),
      IsAddRotationalOrtho Φ ∧ HasEvenFourSplice Φ :=
  ⟨zmodTwoTwoFourPerm,
    isAddRotationalOrtho_orbitTablePerm zmodTwoTwoFourTable (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide),
    ⟨(0, (1, 0)), by decide, by decide, by decide, by decide, by decide⟩⟩

private def zmodTwoFourPowTable : Fin 15 → (ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2) :=
  ![((0, 0), (0, 1)), ((0, 0), (1, 0)), ((0, 0), (1, 1)), ((0, 1), (0, 0)), ((1, 0), (0, 0)),
    ((0, 1), (0, 1)), ((1, 0), (1, 0)), ((1, 1), (0, 0)), ((0, 1), (1, 0)), ((1, 1), (0, 1)),
    ((1, 1), (1, 1)), ((1, 0), (1, 1)), ((1, 1), (1, 0)), ((0, 1), (1, 1)), ((1, 0), (0, 1))]

private def zmodTwoFourPowPerm : Equiv.Perm ((ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2)) :=
  orbitTablePerm zmodTwoFourPowTable (by decide) (by decide) (by decide)

private theorem exists_evenFourSplice_zmod_two_four_pow :
    ∃ Φ : Equiv.Perm ((ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2)),
      IsAddRotationalOrtho Φ ∧ HasEvenFourSplice Φ :=
  ⟨zmodTwoFourPowPerm,
    isAddRotationalOrtho_orbitTablePerm zmodTwoFourPowTable (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide),
    ⟨((1, 0), (0, 0)), by decide, by decide, by decide, by decide, by decide⟩⟩

end BaseTables

section TwoPowExtensionGadget

private def zmodEqAddEquiv {a b : ℕ} (h : a = b) : ZMod a ≃+ ZMod b :=
  h ▸ AddEquiv.refl (ZMod a)

private def twoPowIota (n : ℕ) : ZMod 2 →+ ZMod (2 ^ (n + 1)) where
  toFun u := ((u.val * 2 ^ n : ℕ) : ZMod (2 ^ (n + 1)))
  map_zero' := by simp
  map_add' u₁ u₂ := by
    have h1 : u₁ = 0 ∨ u₁ = 1 := by
      revert u₁
      decide
    have h2 : u₂ = 0 ∨ u₂ = 1 := by
      revert u₂
      decide
    rcases h1 with rfl | rfl
    · simp
    · rcases h2 with rfl | rfl
      · simp
      · have h11 : (1 : ZMod 2) + 1 = 0 := by decide
        have hv1 : (1 : ZMod 2).val = 1 := by decide
        rw [h11, ZMod.val_zero, zero_mul, Nat.cast_zero, hv1, one_mul]
        have hsum : ((2 ^ n : ℕ) : ZMod (2 ^ (n + 1))) + ((2 ^ n : ℕ) : ZMod (2 ^ (n + 1))) =
            ((2 ^ (n + 1) : ℕ) : ZMod (2 ^ (n + 1))) := by
          push_cast
          ring
        rw [hsum, ZMod.natCast_self]

private theorem twoPowIota_injective (n : ℕ) : Function.Injective (twoPowIota n) := by
  have : NeZero (2 ^ (n + 1)) := ⟨pow_ne_zero (n + 1) (by decide)⟩
  have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
  intro u₁ u₂ h
  have hu₁ : u₁.val < 2 := u₁.val_lt
  have hu₂ : u₂.val < 2 := u₂.val_lt
  have hv := congrArg ZMod.val h
  change ((u₁.val * 2 ^ n : ℕ) : ZMod (2 ^ (n + 1))).val =
    ((u₂.val * 2 ^ n : ℕ) : ZMod (2 ^ (n + 1))).val at hv
  have hlt₁ : u₁.val * 2 ^ n < 2 ^ (n + 1) := by
    rw [pow_succ']
    exact (Nat.mul_lt_mul_right hpos).mpr hu₁
  have hlt₂ : u₂.val * 2 ^ n < 2 ^ (n + 1) := by
    rw [pow_succ']
    exact (Nat.mul_lt_mul_right hpos).mpr hu₂
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt₁, Nat.mod_eq_of_lt hlt₂] at hv
  exact ZMod.val_injective 2 (Nat.eq_of_mul_eq_mul_right hpos hv)

private def twoPowPi (n : ℕ) : ZMod (2 ^ (n + 1)) →+ ZMod (2 ^ n) where
  toFun x := (x.val : ZMod (2 ^ n))
  map_zero' := by simp
  map_add' x y := by
    have : NeZero (2 ^ (n + 1)) := ⟨pow_ne_zero (n + 1) (by decide)⟩
    rw [ZMod.val_add]
    have hdiv : x.val + y.val =
        (x.val + y.val) % 2 ^ (n + 1) + 2 ^ (n + 1) * ((x.val + y.val) / 2 ^ (n + 1)) :=
      (Nat.mod_add_div _ _).symm
    have hzero : ((2 ^ (n + 1) : ℕ) : ZMod (2 ^ n)) = 0 := by
      rw [show 2 ^ (n + 1) = 2 ^ n * 2 by ring, Nat.cast_mul, ZMod.natCast_self, zero_mul]
    calc
      (((x.val + y.val) % 2 ^ (n + 1) : ℕ) : ZMod (2 ^ n)) =
          (((x.val + y.val) % 2 ^ (n + 1) : ℕ) : ZMod (2 ^ n)) +
            ((2 ^ (n + 1) : ℕ) : ZMod (2 ^ n)) *
              (((x.val + y.val) / 2 ^ (n + 1) : ℕ) : ZMod (2 ^ n)) := by
        rw [hzero, zero_mul, add_zero]
      _ = ((x.val + y.val : ℕ) : ZMod (2 ^ n)) := by
        conv_rhs => rw [hdiv]
        push_cast
        ring
      _ = (x.val : ZMod (2 ^ n)) + (y.val : ZMod (2 ^ n)) := Nat.cast_add x.val y.val

private def twoPowSec (n : ℕ) (q : ZMod (2 ^ n)) : ZMod (2 ^ (n + 1)) :=
  (q.val : ZMod (2 ^ (n + 1)))

private theorem twoPowSec_zero (n : ℕ) : twoPowSec n 0 = 0 := by
  simp [twoPowSec]

private theorem twoPowPi_sec (n : ℕ) (q : ZMod (2 ^ n)) : twoPowPi n (twoPowSec n q) = q := by
  have : NeZero (2 ^ n) := ⟨pow_ne_zero n (by decide)⟩
  have : NeZero (2 ^ (n + 1)) := ⟨pow_ne_zero (n + 1) (by decide)⟩
  have hlt : q.val < 2 ^ (n + 1) := by
    have hq : q.val < 2 ^ n := q.val_lt
    have hpow : 2 ^ n < 2 ^ (n + 1) := by
      rw [pow_succ']
      have := Nat.two_pow_pos n
      omega
    omega
  change (((q.val : ZMod (2 ^ (n + 1))).val : ℕ) : ZMod (2 ^ n)) = q
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, ZMod.natCast_zmod_val]

private theorem twoPowPi_iota (n : ℕ) (u : ZMod 2) : twoPowPi n (twoPowIota n u) = 0 := by
  have : NeZero (2 ^ (n + 1)) := ⟨pow_ne_zero (n + 1) (by decide)⟩
  have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
  have hu : u.val < 2 := u.val_lt
  have hlt : u.val * 2 ^ n < 2 ^ (n + 1) := by
    rw [pow_succ']
    exact (Nat.mul_lt_mul_right hpos).mpr hu
  change ((((u.val * 2 ^ n : ℕ) : ZMod (2 ^ (n + 1))).val : ℕ) : ZMod (2 ^ n)) = 0
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.cast_mul, ZMod.natCast_self, mul_zero]

private theorem twoPow_decomp (n : ℕ) (x : ZMod (2 ^ (n + 1))) :
    ∃ u : ZMod 2, x = twoPowSec n (twoPowPi n x) + twoPowIota n u := by
  have : NeZero (2 ^ n) := ⟨pow_ne_zero n (by decide)⟩
  have : NeZero (2 ^ (n + 1)) := ⟨pow_ne_zero (n + 1) (by decide)⟩
  let u : ZMod 2 := ((x.val / 2 ^ n : ℕ) : ZMod 2)
  have hx : x.val < 2 * 2 ^ n := by
    rw [← pow_succ']
    exact x.val_lt
  have hdiv_lt : x.val / 2 ^ n < 2 := Nat.div_lt_of_lt_mul (by simpa [mul_comm] using hx)
  have hu_val : u.val = x.val / 2 ^ n := by
    dsimp only [u]
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hdiv_lt]
  have hpi_val : (twoPowPi n x).val = x.val % 2 ^ n := by
    change (x.val : ZMod (2 ^ n)).val = x.val % 2 ^ n
    rw [ZMod.val_natCast]
  refine ⟨u, ?_⟩
  change x = ((twoPowPi n x).val : ZMod (2 ^ (n + 1))) + ((u.val * 2 ^ n : ℕ) : ZMod (2 ^ (n + 1)))
  rw [hpi_val, hu_val, ← Nat.cast_add]
  have hmod_div : x.val % 2 ^ n + x.val / 2 ^ n * 2 ^ n = x.val := by
    rw [mul_comm, Nat.mod_add_div]
  rw [hmod_div, ZMod.natCast_zmod_val]

private theorem klein_ext_rank2 {a b : ℕ} (_ha : 1 ≤ a) (_hb : 1 ≤ b) (hsum : 3 ≤ a + b)
    {α : Equiv.Perm (ZMod (2 ^ a) × ZMod (2 ^ b))}
    (hα : IsAddRotationalOrtho α) (hsp : HasEvenFourSplice α) :
    ∃ Φ : Equiv.Perm (ZMod (2 ^ (a + 1)) × ZMod (2 ^ (b + 1))),
      IsAddRotationalOrtho Φ ∧ HasEvenFourSplice Φ := by
  have : NeZero (2 ^ a) := ⟨pow_ne_zero a (by decide)⟩
  have : NeZero (2 ^ b) := ⟨pow_ne_zero b (by decide)⟩
  have : NeZero (2 ^ (a + 1)) := ⟨pow_ne_zero (a + 1) (by decide)⟩
  have : NeZero (2 ^ (b + 1)) := ⟨pow_ne_zero (b + 1) (by decide)⟩
  have hcard : 8 ≤ Fintype.card (ZMod (2 ^ a) × ZMod (2 ^ b)) := by
    rw [Fintype.card_prod, ZMod.card, ZMod.card, ← pow_add]
    calc
      8 = 2 ^ 3 := by decide
      _ ≤ 2 ^ (a + b) := Nat.pow_le_pow_right (by decide) hsum
  have heven : Even (Fintype.card (ZMod (2 ^ a) × ZMod (2 ^ b))) := by
    rw [Fintype.card_prod, ZMod.card, ZMod.card, ← pow_add]
    obtain ⟨m, hm⟩ : ∃ m, a + b = m + 1 := ⟨a + b - 1, by omega⟩
    rw [hm, pow_succ']
    exact even_two_mul _
  let ι : ZMod 2 × ZMod 2 →+ ZMod (2 ^ (a + 1)) × ZMod (2 ^ (b + 1)) :=
    AddMonoidHom.prodMap (twoPowIota a) (twoPowIota b)
  have hι_inj : Function.Injective ι := fun p₁ p₂ h ↦
    Prod.ext (twoPowIota_injective a (congrArg Prod.fst h))
      (twoPowIota_injective b (congrArg Prod.snd h))
  let π : ZMod (2 ^ (a + 1)) × ZMod (2 ^ (b + 1)) →+ ZMod (2 ^ a) × ZMod (2 ^ b) :=
    AddMonoidHom.prodMap (twoPowPi a) (twoPowPi b)
  let sec : ZMod (2 ^ a) × ZMod (2 ^ b) → ZMod (2 ^ (a + 1)) × ZMod (2 ^ (b + 1)) :=
    fun q ↦ (twoPowSec a q.1, twoPowSec b q.2)
  refine exists_evenFourSplice_of_klein_ext hcard heven hα hsp ι hι_inj π sec
    (Prod.ext (twoPowSec_zero a) (twoPowSec_zero b))
    (fun q ↦ Prod.ext (twoPowPi_sec a q.1) (twoPowPi_sec b q.2))
    (fun v ↦ Prod.ext (twoPowPi_iota a v.1) (twoPowPi_iota b v.2))
    (fun x ↦ ?_)
  obtain ⟨u, hu⟩ := twoPow_decomp a x.1
  obtain ⟨v, hv⟩ := twoPow_decomp b x.2
  exact ⟨(u, v), Prod.ext hu hv⟩

private theorem klein_ext_rank3_two_one {c : ℕ} (hc : 2 ≤ c)
    {α : Equiv.Perm (ZMod 2 × ZMod (2 ^ c))}
    (hα : IsAddRotationalOrtho α) (hsp : HasEvenFourSplice α) :
    ∃ Φ : Equiv.Perm (ZMod 2 × (ZMod 2 × ZMod (2 ^ (c + 1)))),
      IsAddRotationalOrtho Φ ∧ HasEvenFourSplice Φ := by
  have : NeZero (2 ^ c) := ⟨pow_ne_zero c (by decide)⟩
  have : NeZero (2 ^ (c + 1)) := ⟨pow_ne_zero (c + 1) (by decide)⟩
  have hcard : 8 ≤ Fintype.card (ZMod 2 × ZMod (2 ^ c)) := by
    rw [Fintype.card_prod, ZMod.card, ZMod.card]
    calc
      8 = 2 * 2 ^ 2 := by decide
      _ ≤ 2 * 2 ^ c := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide) hc)
  have heven : Even (Fintype.card (ZMod 2 × ZMod (2 ^ c))) := by
    rw [Fintype.card_prod, ZMod.card, ZMod.card]
    exact even_two_mul _
  let ι : ZMod 2 × ZMod 2 →+ ZMod 2 × (ZMod 2 × ZMod (2 ^ (c + 1))) :=
    { toFun := fun v ↦ (0, (v.1, twoPowIota c v.2))
      map_zero' := by simp
      map_add' := fun v₁ v₂ ↦ by simp }
  have hι_inj : Function.Injective ι := fun v₁ v₂ h ↦
    Prod.ext (congrArg (fun p ↦ p.2.1) h) (twoPowIota_injective c (congrArg (fun p ↦ p.2.2) h))
  let π : ZMod 2 × (ZMod 2 × ZMod (2 ^ (c + 1))) →+ ZMod 2 × ZMod (2 ^ c) :=
    { toFun := fun x ↦ (x.1, twoPowPi c x.2.2)
      map_zero' := by simp
      map_add' := fun x₁ x₂ ↦ by simp }
  let sec : ZMod 2 × ZMod (2 ^ c) → ZMod 2 × (ZMod 2 × ZMod (2 ^ (c + 1))) :=
    fun q ↦ (q.1, (0, twoPowSec c q.2))
  refine exists_evenFourSplice_of_klein_ext hcard heven hα hsp ι hι_inj π sec
    (by simp [sec, twoPowSec_zero])
    (fun q ↦ Prod.ext rfl (twoPowPi_sec c q.2))
    (fun v ↦ Prod.ext rfl (twoPowPi_iota c v.2))
    (fun x ↦ ?_)
  obtain ⟨v, hv⟩ := twoPow_decomp c x.2.2
  refine ⟨(x.2.1, v), ?_⟩
  ext
  · simp [sec, π, ι]
  · simp [sec, π, ι]
  · exact hv

private theorem klein_ext_rank3_step {a b c : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    {α : Equiv.Perm (ZMod (2 ^ a) × (ZMod (2 ^ b) × ZMod (2 ^ c)))}
    (hα : IsAddRotationalOrtho α) (hsp : HasEvenFourSplice α) :
    ∃ Φ : Equiv.Perm (ZMod (2 ^ a) × (ZMod (2 ^ (b + 1)) × ZMod (2 ^ (c + 1)))),
      IsAddRotationalOrtho Φ ∧ HasEvenFourSplice Φ := by
  have : NeZero (2 ^ a) := ⟨pow_ne_zero a (by decide)⟩
  have : NeZero (2 ^ b) := ⟨pow_ne_zero b (by decide)⟩
  have : NeZero (2 ^ c) := ⟨pow_ne_zero c (by decide)⟩
  have : NeZero (2 ^ (b + 1)) := ⟨pow_ne_zero (b + 1) (by decide)⟩
  have : NeZero (2 ^ (c + 1)) := ⟨pow_ne_zero (c + 1) (by decide)⟩
  have hcard : 8 ≤ Fintype.card (ZMod (2 ^ a) × (ZMod (2 ^ b) × ZMod (2 ^ c))) := by
    rw [Fintype.card_prod, Fintype.card_prod, ZMod.card, ZMod.card, ZMod.card, ← pow_add,
      ← pow_add]
    calc
      8 = 2 ^ 3 := by decide
      _ ≤ 2 ^ (a + (b + c)) := Nat.pow_le_pow_right (by decide) (by omega)
  have heven : Even (Fintype.card (ZMod (2 ^ a) × (ZMod (2 ^ b) × ZMod (2 ^ c)))) := by
    rw [Fintype.card_prod, Fintype.card_prod, ZMod.card, ZMod.card, ZMod.card, ← pow_add,
      ← pow_add]
    obtain ⟨m, hm⟩ : ∃ m, a + (b + c) = m + 1 := ⟨a + (b + c) - 1, by omega⟩
    rw [hm, pow_succ']
    exact even_two_mul _
  let ι : ZMod 2 × ZMod 2 →+ ZMod (2 ^ a) × (ZMod (2 ^ (b + 1)) × ZMod (2 ^ (c + 1))) :=
    { toFun := fun v ↦ (0, (twoPowIota b v.1, twoPowIota c v.2))
      map_zero' := by simp
      map_add' := fun _ _ ↦ by simp }
  have hι_inj : Function.Injective ι := fun v₁ v₂ h ↦
    Prod.ext (twoPowIota_injective b (congrArg (fun p ↦ p.2.1) h))
      (twoPowIota_injective c (congrArg (fun p ↦ p.2.2) h))
  let π : ZMod (2 ^ a) × (ZMod (2 ^ (b + 1)) × ZMod (2 ^ (c + 1))) →+
      ZMod (2 ^ a) × (ZMod (2 ^ b) × ZMod (2 ^ c)) :=
    { toFun := fun x ↦ (x.1, (twoPowPi b x.2.1, twoPowPi c x.2.2))
      map_zero' := by simp
      map_add' := fun _ _ ↦ by simp }
  let sec : ZMod (2 ^ a) × (ZMod (2 ^ b) × ZMod (2 ^ c)) →
      ZMod (2 ^ a) × (ZMod (2 ^ (b + 1)) × ZMod (2 ^ (c + 1))) :=
    fun q ↦ (q.1, (twoPowSec b q.2.1, twoPowSec c q.2.2))
  refine exists_evenFourSplice_of_klein_ext hcard heven hα hsp ι hι_inj π sec
    (Prod.ext rfl (Prod.ext (twoPowSec_zero b) (twoPowSec_zero c)))
    (fun q ↦ Prod.ext rfl (Prod.ext (twoPowPi_sec b q.2.1) (twoPowPi_sec c q.2.2)))
    (fun v ↦ Prod.ext rfl (Prod.ext (twoPowPi_iota b v.1) (twoPowPi_iota c v.2)))
    (fun x ↦ ?_)
  obtain ⟨u, hu⟩ := twoPow_decomp b x.2.1
  obtain ⟨v, hv⟩ := twoPow_decomp c x.2.2
  refine ⟨(u, v), ?_⟩
  ext
  · simp [sec, π, ι]
  · exact hu
  · exact hv

end TwoPowExtensionGadget

section RankTwoAndThree

private theorem map_splice_pair {A B : Type*} [AddCommGroup A] [AddCommGroup B] (e : A ≃+ B)
    (h : ∃ Φ : Equiv.Perm A, IsAddRotationalOrtho Φ ∧ HasEvenFourSplice Φ) :
    ∃ Φ : Equiv.Perm B, IsAddRotationalOrtho Φ ∧ HasEvenFourSplice Φ := by
  obtain ⟨Φ, hΦ, hsp⟩ := h
  exact ⟨e.toEquiv.permCongr Φ, hΦ.map_addEquiv e, hsp.map_addEquiv e⟩

private theorem rank2_aux :
    ∀ (s a b : ℕ), a + b = s → 1 ≤ a → 1 ≤ b → 3 ≤ s →
      ∃ Φ : Equiv.Perm (ZMod (2 ^ a) × ZMod (2 ^ b)),
        IsAddRotationalOrtho Φ ∧ HasEvenFourSplice Φ := by
  intro s
  refine Nat.strongRecOn s fun s ih a b hs ha hb hs3 ↦ ?_
  by_cases ha1 : a = 1
  · subst ha1
    have _hb2 : 2 ≤ b := by omega
    have hpow_ge : 2 ≤ 2 ^ (b - 1) := by
      calc
        2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ (b - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have heq_b : 2 * 2 ^ (b - 1) = 2 ^ b := by
      conv_rhs => rw [show b = (b - 1) + 1 by omega]
      ring
    let e : ZMod 2 × ZMod (2 * 2 ^ (b - 1)) ≃+ ZMod (2 ^ 1) × ZMod (2 ^ b) :=
      AddEquiv.prodCongr (zmodEqAddEquiv rfl) (zmodEqAddEquiv heq_b)
    exact map_splice_pair e (exists_evenFourSplice_zmod_two_prod hpow_ge)
  · by_cases hb1 : b = 1
    · subst hb1
      have _ha2 : 2 ≤ a := by omega
      have hpow_ge : 2 ≤ 2 ^ (a - 1) := by
        calc
          2 = 2 ^ 1 := rfl
          _ ≤ 2 ^ (a - 1) := Nat.pow_le_pow_right (by decide) (by omega)
      have heq_a : 2 * 2 ^ (a - 1) = 2 ^ a := by
        conv_rhs => rw [show a = (a - 1) + 1 by omega]
        ring
      let e : ZMod 2 × ZMod (2 * 2 ^ (a - 1)) ≃+ ZMod (2 ^ a) × ZMod (2 ^ 1) :=
        (AddEquiv.prodCongr (zmodEqAddEquiv rfl) (zmodEqAddEquiv heq_a)).trans AddEquiv.prodComm
      exact map_splice_pair e (exists_evenFourSplice_zmod_two_prod hpow_ge)
    · by_cases h22 : a = 2 ∧ b = 2
      · rcases h22 with ⟨rfl, rfl⟩
        exact exists_evenFourSplice_zmod_four_four
      · have ha2 : 2 ≤ a := by omega
        have hb2 : 2 ≤ b := by omega
        have hs5 : 5 ≤ s := by omega
        obtain ⟨α, hα, hsp⟩ :=
          ih (s - 2) (by omega) (a - 1) (b - 1) (by omega) (by omega) (by omega) (by omega)
        let e : ZMod (2 ^ (a - 1 + 1)) × ZMod (2 ^ (b - 1 + 1)) ≃+ ZMod (2 ^ a) × ZMod (2 ^ b) :=
          AddEquiv.prodCongr (zmodEqAddEquiv (congrArg (2 ^ ·) (by omega)))
            (zmodEqAddEquiv (congrArg (2 ^ ·) (by omega)))
        exact map_splice_pair e
          (klein_ext_rank2 (a := a - 1) (b := b - 1) (by omega) (by omega) (by omega) hα hsp)

/-- Every rank-2 abelian 2-group `ZMod (2 ^ a) × ZMod (2 ^ b)` (`1 ≤ a`, `1 ≤ b`, `3 ≤ a + b`,
excluding `ZMod 2 × ZMod 2`) admits a rotational additive orthomorphism with an even four-point
splice witness. -/
theorem exists_evenFourSplice_two_rank2 {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hsum : 3 ≤ a + b) :
    ∃ Φ : Equiv.Perm (ZMod (2 ^ a) × ZMod (2 ^ b)),
      IsAddRotationalOrtho Φ ∧ HasEvenFourSplice Φ :=
  rank2_aux (a + b) a b rfl ha hb hsum

/-- Every rank-2 abelian 2-group `ZMod (2 ^ a) × ZMod (2 ^ b)` (`1 ≤ a`, `1 ≤ b`, including
`ZMod 2 × ZMod 2`) is additively R-sequenceable. -/
theorem isAddRSequenceable_two_rank2 {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    IsAddRSequenceable (ZMod (2 ^ a) × ZMod (2 ^ b)) := by
  have : NeZero (2 ^ a) := ⟨pow_ne_zero a (by decide)⟩
  have : NeZero (2 ^ b) := ⟨pow_ne_zero b (by decide)⟩
  have : Fact (1 < 2 ^ a) := ⟨by
    calc
      1 < 2 ^ 1 := by decide
      _ ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) ha⟩
  by_cases h11 : a = 1 ∧ b = 1
  · rcases h11 with ⟨rfl, rfl⟩
    exact isAddRSequenceable_zmod_two_prod
  · obtain ⟨Φ, hΦ, _⟩ := exists_evenFourSplice_two_rank2 ha hb (by omega)
    exact hΦ.isAddRSequenceable

private def permTriple12 {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] :
    A × (B × C) ≃+ B × (A × C) :=
  (AddEquiv.prodAssoc.symm.trans (AddEquiv.prodCongr AddEquiv.prodComm (AddEquiv.refl C))).trans
    AddEquiv.prodAssoc

private def permTriple23 {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] :
    A × (B × C) ≃+ A × (C × B) :=
  AddEquiv.prodCongr (AddEquiv.refl A) AddEquiv.prodComm

private theorem rank3_sorted_step {s a b c : ℕ} (hs : a + b + c = s)
    (ih : ∀ m < s, ∀ x y z, x + y + z = m → 1 ≤ x → 1 ≤ y → 1 ≤ z →
      ∃ Φ : Equiv.Perm (ZMod (2 ^ x) × (ZMod (2 ^ y) × ZMod (2 ^ z))),
        IsAddRotationalOrtho Φ ∧ HasEvenFourSplice Φ)
    (ha : 1 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) :
    ∃ Φ : Equiv.Perm (ZMod (2 ^ a) × (ZMod (2 ^ b) × ZMod (2 ^ c))),
      IsAddRotationalOrtho Φ ∧ HasEvenFourSplice Φ := by
  by_cases hc1 : c = 1
  · have ha1 : a = 1 := by omega
    have hb1 : b = 1 := by omega
    subst ha1
    subst hb1
    subst hc1
    exact exists_evenFourSplice_zmod_two_cube
  · by_cases hb1 : b = 1
    · have ha1 : a = 1 := by omega
      subst ha1
      subst hb1
      by_cases hc2 : c = 2
      · subst hc2
        exact exists_evenFourSplice_zmod_two_two_four
      · have hc3 : 3 ≤ c := by omega
        obtain ⟨α, hα, hsp⟩ :=
          exists_evenFourSplice_two_rank2 (a := 1) (b := c - 1) le_rfl (by omega) (by omega)
        let e : ZMod 2 × (ZMod 2 × ZMod (2 ^ (c - 1 + 1))) ≃+
            ZMod (2 ^ 1) × (ZMod (2 ^ 1) × ZMod (2 ^ c)) :=
          AddEquiv.prodCongr (AddEquiv.refl _)
            (AddEquiv.prodCongr (AddEquiv.refl _)
              (zmodEqAddEquiv (congrArg (2 ^ ·) (by omega))))
        exact map_splice_pair e (klein_ext_rank3_two_one (c := c - 1) (by omega) hα hsp)
    · have hb2 : 2 ≤ b := by omega
      have hc2 : 2 ≤ c := by omega
      obtain ⟨α, hα, hsp⟩ :=
        ih (s - 2) (by omega) a (b - 1) (c - 1) (by omega) ha (by omega) (by omega)
      let e : ZMod (2 ^ a) × (ZMod (2 ^ (b - 1 + 1)) × ZMod (2 ^ (c - 1 + 1))) ≃+
          ZMod (2 ^ a) × (ZMod (2 ^ b) × ZMod (2 ^ c)) :=
        AddEquiv.prodCongr (AddEquiv.refl _)
          (AddEquiv.prodCongr
            (zmodEqAddEquiv (congrArg (2 ^ ·) (by omega)))
            (zmodEqAddEquiv (congrArg (2 ^ ·) (by omega))))
      exact map_splice_pair e
        (klein_ext_rank3_step ha (b := b - 1) (c := c - 1) (by omega) (by omega) hα hsp)

private theorem rank3_aux :
    ∀ (s a b c : ℕ), a + b + c = s → 1 ≤ a → 1 ≤ b → 1 ≤ c →
      ∃ Φ : Equiv.Perm (ZMod (2 ^ a) × (ZMod (2 ^ b) × ZMod (2 ^ c))),
        IsAddRotationalOrtho Φ ∧ HasEvenFourSplice Φ := by
  intro s
  refine Nat.strongRecOn s fun s ih a b c hs ha hb hc ↦ ?_
  by_cases hab : a ≤ b
  · by_cases hbc : b ≤ c
    · exact rank3_sorted_step hs ih ha hab hbc
    · by_cases hac : a ≤ c
      · exact map_splice_pair permTriple23
          (rank3_sorted_step (a := a) (b := c) (c := b) (by omega) ih ha hac (by omega))
      · exact map_splice_pair (permTriple12.trans permTriple23)
          (rank3_sorted_step (a := c) (b := a) (c := b) (by omega) ih hc (by omega) hab)
  · by_cases hac : a ≤ c
    · exact map_splice_pair permTriple12
        (rank3_sorted_step (a := b) (b := a) (c := c) (by omega) ih hb (by omega) hac)
    · by_cases hbc : b ≤ c
      · exact map_splice_pair (permTriple23.trans permTriple12)
          (rank3_sorted_step (a := b) (b := c) (c := a) (by omega) ih hb hbc (by omega))
      · exact map_splice_pair (permTriple12.trans (permTriple23.trans permTriple12))
          (rank3_sorted_step (a := c) (b := b) (c := a) (by omega) ih hc (by omega) (by omega))

/-- Every rank-3 abelian 2-group `ZMod (2 ^ a) × (ZMod (2 ^ b) × ZMod (2 ^ c))` (`1 ≤ a, b, c`)
admits a rotational additive orthomorphism with an even four-point splice witness. -/
theorem exists_evenFourSplice_two_rank3 {a b c : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) :
    ∃ Φ : Equiv.Perm (ZMod (2 ^ a) × (ZMod (2 ^ b) × ZMod (2 ^ c))),
      IsAddRotationalOrtho Φ ∧ HasEvenFourSplice Φ :=
  rank3_aux (a + b + c) a b c rfl ha hb hc

end RankTwoAndThree

section ArbitraryRankAssembly

private def piConsAddEquiv {t : ℕ} (A : Fin (t + 1) → Type*) [∀ i, AddCommGroup (A i)] :
    (∀ i : Fin (t + 1), A i) ≃+ A 0 × (∀ j : Fin t, A j.succ) where
  toFun f := (f 0, fun j ↦ f j.succ)
  invFun p i := Fin.cases p.1 p.2 i
  left_inv _ := funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i
  right_inv _ := Prod.ext rfl (funext fun _ ↦ rfl)
  map_add' _ _ := rfl

private def piOneAddEquiv (A : Fin 1 → Type*) [∀ i, AddCommGroup (A i)] :
    (∀ i : Fin 1, A i) ≃+ A 0 where
  toFun f := f 0
  invFun x i := Fin.cases x (fun j ↦ Fin.elim0 j) i
  left_inv _ := funext fun i ↦ Fin.cases rfl (fun j ↦ Fin.elim0 j) i
  right_inv _ := rfl
  map_add' _ _ := rfl

private def piTwoAddEquiv (A : Fin 2 → Type*) [∀ i, AddCommGroup (A i)] :
    (∀ i : Fin 2, A i) ≃+ A 0 × A 1 :=
  (piConsAddEquiv A).trans (AddEquiv.prodCongr (AddEquiv.refl _) (piOneAddEquiv _))

private def piThreeAddEquiv (A : Fin 3 → Type*) [∀ i, AddCommGroup (A i)] :
    (∀ i : Fin 3, A i) ≃+ A 0 × (A 1 × A 2) :=
  (piConsAddEquiv A).trans (AddEquiv.prodCongr (AddEquiv.refl _) (piTwoAddEquiv _))

private def piFourAddEquiv (A : Fin 4 → Type*) [∀ i, AddCommGroup (A i)] :
    (∀ i : Fin 4, A i) ≃+ (A 0 × A 1) × (A 2 × A 3) :=
  ((piConsAddEquiv A).trans (AddEquiv.prodCongr (AddEquiv.refl _) (piThreeAddEquiv _))).trans
    AddEquiv.prodAssoc.symm

private def piPeelThreeAddEquiv {r : ℕ} (A : Fin (r + 3) → Type*) [∀ i, AddCommGroup (A i)] :
    (∀ i : Fin (r + 3), A i) ≃+
      (A 0 × (A 1 × A 2)) × (∀ j : Fin r, A j.succ.succ.succ) :=
  let e1 := piConsAddEquiv A
  let e2 := piConsAddEquiv (fun j : Fin (r + 2) ↦ A j.succ)
  let e3 := piConsAddEquiv (fun j : Fin (r + 1) ↦ A j.succ.succ)
  ((e1.trans (AddEquiv.prodCongr (AddEquiv.refl _)
    (e2.trans (AddEquiv.prodCongr (AddEquiv.refl _) e3)))).trans
      (AddEquiv.prodCongr (AddEquiv.refl _) AddEquiv.prodAssoc.symm)).trans
    AddEquiv.prodAssoc.symm

private theorem exists_evenFourSplice_rank4 {e : Fin 4 → ℕ} (he : ∀ i, 1 ≤ e i) :
    ∃ Φ : Equiv.Perm (∀ i : Fin 4, ZMod (2 ^ (e i))),
      IsAddRotationalOrtho Φ ∧ HasEvenFourSplice Φ := by
  have : ∀ i, NeZero (2 ^ (e i)) := fun i ↦ ⟨pow_ne_zero (e i) (by decide)⟩
  let iso := (piFourAddEquiv (fun i ↦ ZMod (2 ^ (e i)))).symm
  by_cases hall1 : e 0 = 1 ∧ e 1 = 1 ∧ e 2 = 1 ∧ e 3 = 1
  · rcases hall1 with ⟨h0, h1, h2, h3⟩
    let e_1111 : (ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2) ≃+
        (ZMod (2 ^ (e 0)) × ZMod (2 ^ (e 1))) × (ZMod (2 ^ (e 2)) × ZMod (2 ^ (e 3))) :=
      AddEquiv.prodCongr
        (AddEquiv.prodCongr
          (zmodEqAddEquiv (by rw [h0, pow_one])) (zmodEqAddEquiv (by rw [h1, pow_one])))
        (AddEquiv.prodCongr
          (zmodEqAddEquiv (by rw [h2, pow_one])) (zmodEqAddEquiv (by rw [h3, pow_one])))
    exact map_splice_pair (e_1111.trans iso) exists_evenFourSplice_zmod_two_four_pow
  · have h0 := he 0
    have h1 := he 1
    have h2 := he 2
    have h3 := he 3
    by_cases hleft : 3 ≤ e 0 + e 1
    · obtain ⟨α, hα, hsp⟩ := exists_evenFourSplice_two_rank2 h0 h1 hleft
      have hcardQ : 8 ≤ Fintype.card (ZMod (2 ^ (e 0)) × ZMod (2 ^ (e 1))) := by
        rw [Fintype.card_prod, ZMod.card, ZMod.card, ← pow_add]
        calc
          8 = 2 ^ 3 := by decide
          _ ≤ 2 ^ (e 0 + e 1) := Nat.pow_le_pow_right (by decide) hleft
      have hevenQ : Even (Fintype.card (ZMod (2 ^ (e 0)) × ZMod (2 ^ (e 1)))) := by
        rw [Fintype.card_prod, ZMod.card, ZMod.card, ← pow_add]
        obtain ⟨m, hm⟩ : ∃ m, e 0 + e 1 = m + 1 := ⟨e 0 + e 1 - 1, by omega⟩
        rw [hm, pow_succ']
        exact even_two_mul _
      have : Fact (1 < 2 ^ (e 2)) := ⟨by
        calc
          1 < 2 ^ 1 := by decide
          _ ≤ 2 ^ (e 2) := Nat.pow_le_pow_right (by decide) h2⟩
      have hH := isAddRSequenceable_two_rank2 h2 h3
      exact map_splice_pair iso (exists_evenFourSplice_prod hcardQ hevenQ hα hsp hH)
    · have hright : 3 ≤ e 2 + e 3 := by omega
      obtain ⟨α, hα, hsp⟩ := exists_evenFourSplice_two_rank2 h2 h3 hright
      have hcardQ : 8 ≤ Fintype.card (ZMod (2 ^ (e 2)) × ZMod (2 ^ (e 3))) := by
        rw [Fintype.card_prod, ZMod.card, ZMod.card, ← pow_add]
        calc
          8 = 2 ^ 3 := by decide
          _ ≤ 2 ^ (e 2 + e 3) := Nat.pow_le_pow_right (by decide) hright
      have hevenQ : Even (Fintype.card (ZMod (2 ^ (e 2)) × ZMod (2 ^ (e 3)))) := by
        rw [Fintype.card_prod, ZMod.card, ZMod.card, ← pow_add]
        obtain ⟨m, hm⟩ : ∃ m, e 2 + e 3 = m + 1 := ⟨e 2 + e 3 - 1, by omega⟩
        rw [hm, pow_succ']
        exact even_two_mul _
      have : Fact (1 < 2 ^ (e 0)) := ⟨by
        calc
          1 < 2 ^ 1 := by decide
          _ ≤ 2 ^ (e 0) := Nat.pow_le_pow_right (by decide) h0⟩
      have hH := isAddRSequenceable_two_rank2 h0 h1
      exact map_splice_pair (AddEquiv.prodComm.trans iso)
        (exists_evenFourSplice_prod hcardQ hevenQ hα hsp hH)

/-- **Non-Cyclic Abelian 2-Group Even Four-Point Splice Theorem**: every finite product
`∀ i : Fin t, ZMod (2 ^ (e i))` with `2 ≤ t`, `∀ i, 1 ≤ e i`, and `¬ (t = 2 ∧ ∀ i, e i = 1)`
admits a rotational additive orthomorphism satisfying `HasEvenFourSplice`. -/
theorem exists_evenFourSplice_pi_two_pow :
    ∀ {t : ℕ} (_ht : 2 ≤ t) {e : Fin t → ℕ} (_he : ∀ i, 1 ≤ e i)
      (_hnotV4 : ¬ (t = 2 ∧ ∀ i, e i = 1)),
      ∃ Φ : Equiv.Perm (∀ i : Fin t, ZMod (2 ^ (e i))),
        IsAddRotationalOrtho Φ ∧ HasEvenFourSplice Φ := by
  intro t
  refine Nat.strongRecOn t fun t ih ht e he hnotV4 ↦ ?_
  have : ∀ i, NeZero (2 ^ (e i)) := fun i ↦ ⟨pow_ne_zero (e i) (by decide)⟩
  by_cases ht2 : t = 2
  · subst ht2
    have hsum : 3 ≤ e 0 + e 1 := by
      by_contra hlt
      have h0 : e 0 = 1 := by
        have := he 0
        have := he 1
        omega
      have h1 : e 1 = 1 := by
        have := he 0
        have := he 1
        omega
      refine hnotV4 ⟨rfl, fun i ↦ ?_⟩
      match i with
      | 0 => exact h0
      | 1 => exact h1
    exact map_splice_pair (piTwoAddEquiv _).symm
      (exists_evenFourSplice_two_rank2 (he 0) (he 1) hsum)
  · by_cases ht3 : t = 3
    · subst ht3
      exact map_splice_pair (piThreeAddEquiv _).symm
        (exists_evenFourSplice_two_rank3 (he 0) (he 1) (he 2))
    · by_cases ht4 : t = 4
      · subst ht4
        exact exists_evenFourSplice_rank4 he
      · obtain ⟨r, rfl⟩ : ∃ r, t = r + 3 := ⟨t - 3, by omega⟩
        have hr2 : 2 ≤ r := by omega
        obtain ⟨α, hα, hsp⟩ := exists_evenFourSplice_two_rank3 (he 0) (he 1) (he 2)
        have hcardQ :
            8 ≤ Fintype.card (ZMod (2 ^ (e 0)) × (ZMod (2 ^ (e 1)) × ZMod (2 ^ (e 2)))) := by
          rw [Fintype.card_prod, Fintype.card_prod, ZMod.card, ZMod.card, ZMod.card, ← pow_add,
            ← pow_add]
          have hge : 3 ≤ e 0 + (e 1 + e 2) := by
            have := he 0
            have := he 1
            have := he 2
            omega
          calc
            8 = 2 ^ 3 := by decide
            _ ≤ 2 ^ (e 0 + (e 1 + e 2)) := Nat.pow_le_pow_right (by decide) hge
        have hevenQ :
            Even (Fintype.card (ZMod (2 ^ (e 0)) × (ZMod (2 ^ (e 1)) × ZMod (2 ^ (e 2))))) := by
          rw [Fintype.card_prod, Fintype.card_prod, ZMod.card, ZMod.card, ZMod.card, ← pow_add,
            ← pow_add]
          have hge : 3 ≤ e 0 + (e 1 + e 2) := by
            have := he 0
            have := he 1
            have := he 2
            omega
          obtain ⟨m, hm⟩ : ∃ m, e 0 + (e 1 + e 2) = m + 1 := ⟨e 0 + (e 1 + e 2) - 1, by omega⟩
          rw [hm, pow_succ']
          exact even_two_mul _
        let e_tail : Fin r → ℕ := fun j ↦ e j.succ.succ.succ
        have he_tail : ∀ j, 1 ≤ e_tail j := fun j ↦ he _
        have : Nontrivial (∀ j : Fin r, ZMod (2 ^ (e_tail j))) := by
          let j₀ : Fin r := ⟨0, by omega⟩
          have : Fact (1 < 2 ^ (e_tail j₀)) := ⟨by
            calc
              1 < 2 ^ 1 := by decide
              _ ≤ 2 ^ (e_tail j₀) := Nat.pow_le_pow_right (by decide) (he_tail j₀)⟩
          refine ⟨0, Function.update 0 j₀ 1, fun h ↦ ?_⟩
          have hj := congrFun h j₀
          simp at hj
        have hH : IsAddRSequenceable (∀ j : Fin r, ZMod (2 ^ (e_tail j))) := by
          by_cases hV4 : r = 2 ∧ ∀ j, e_tail j = 1
          · rcases hV4 with ⟨rfl, _hall⟩
            exact (piTwoAddEquiv _).isAddRSequenceable_iff.mpr
              (isAddRSequenceable_two_rank2 (he_tail 0) (he_tail 1))
          · obtain ⟨Φ_H, hΦ_H, _⟩ := ih r (by omega) hr2 he_tail hV4
            exact hΦ_H.isAddRSequenceable
        exact map_splice_pair (piPeelThreeAddEquiv _).symm
          (exists_evenFourSplice_prod hcardQ hevenQ hα hsp hH)

/-- **Non-Cyclic Abelian 2-Group R-Sequenceability Theorem**: every finite product
`∀ i : Fin t, ZMod (2 ^ (e i))` with `2 ≤ t` and `∀ i, 1 ≤ e i` is additively R-sequenceable. -/
theorem isAddRSequenceable_pi_two_pow {t : ℕ} (ht : 2 ≤ t) {e : Fin t → ℕ}
    (he : ∀ i, 1 ≤ e i) :
    IsAddRSequenceable (∀ i : Fin t, ZMod (2 ^ (e i))) := by
  have : ∀ i, NeZero (2 ^ (e i)) := fun i ↦ ⟨pow_ne_zero (e i) (by decide)⟩
  have : Nontrivial (∀ i : Fin t, ZMod (2 ^ (e i))) := by
    let i₀ : Fin t := ⟨0, by omega⟩
    have : Fact (1 < 2 ^ (e i₀)) := ⟨by
      calc
        1 < 2 ^ 1 := by decide
        _ ≤ 2 ^ (e i₀) := Nat.pow_le_pow_right (by decide) (he i₀)⟩
    refine ⟨0, Function.update 0 i₀ 1, fun h ↦ ?_⟩
    have hi := congrFun h i₀
    simp at hi
  by_cases hV4 : t = 2 ∧ ∀ i, e i = 1
  · rcases hV4 with ⟨rfl, _⟩
    exact (piTwoAddEquiv _).isAddRSequenceable_iff.mpr
      (isAddRSequenceable_two_rank2 (he 0) (he 1))
  · obtain ⟨Φ, hΦ, _⟩ := exists_evenFourSplice_pi_two_pow ht he hV4
    exact hΦ.isAddRSequenceable

end ArbitraryRankAssembly

end PaperLib.FriedlanderGordonMiller
