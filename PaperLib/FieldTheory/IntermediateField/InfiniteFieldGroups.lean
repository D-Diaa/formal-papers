module

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Data.ZMod.Defs
public import Mathlib.GroupTheory.Finiteness

import PaperLib.RingTheory.Noetherian.ArtinTate
import Mathlib.Algebra.Algebra.ZMod
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.RingTheory.Noetherian.Basic

/-!
# Non-Finite Generation of Additive and Multiplicative Groups of Infinite Fields

This module proves Sharifi's finite-generation obstructions for an arbitrary infinite field `k`
under standard Lean axioms: neither the additive group `(k, +)` (`Field.not_isAddFG_of_infinite`)
nor the unit group `kˣ` (`Field.not_isMulFG_units_of_infinite`) is finitely generated.

In characteristic zero, finite generation descends to the prime subfield `ℚ` (viewed as a
Noetherian `ℤ`-module) and fails by unbounded denominators in `(ℚ, +)` and by infinitude of
primes in `ℚˣ`. In prime characteristic `p > 0`, finite generation of `(k, +)` forces finiteness
of `k` directly by bounded `ZMod p`-linear combinations, while finite generation of `kˣ` makes `k`
a finitely generated `ZMod p`-algebra and hence finite over `ZMod p` by Zariski's Lemma
(`PaperLib.Field.finiteType_iff_moduleFinite`).

## Main declarations

* `Rat.not_isAddFG`, `Rat.not_isMulFG_units`: `ℚ` is not a finitely generated additive group and
  `ℚˣ` is not a finitely generated multiplicative group.
* `Field.not_isAddFG_of_infinite`, `Field.not_isMulFG_units_of_infinite`: for any infinite
  field `k`, neither `(k, +)` (`AddGroup.FG k`) nor `kˣ` (`Group.FG kˣ`) is finitely generated.
* `Field.finite_of_isAddFG`, `Field.finite_of_isMulFG_units`: finite-generation contrapositives,
  plus finite witnesses `Field.zmod_two_isAddFG`, `Field.zmod_two_units_isMulFG` on `ZMod 2`.
-/

public section

open scoped Pointwise

namespace Rat

/-- The additive group `(ℚ, +)` is not finitely generated (`¬ AddGroup.FG ℚ`). -/
theorem not_isAddFG : ¬ AddGroup.FG ℚ := by
  classical
  intro hfg
  obtain ⟨S0, hS0, hfin⟩ := AddGroup.fg_iff.mp hfg
  let S : Finset ℚ := hfin.toFinset
  have hS : AddSubgroup.closure (S : Set ℚ) = ⊤ := by simpa [S] using hS0
  let D : ℕ := ∏ q ∈ S, q.den
  have hD_pos : 0 < D := Finset.prod_pos fun q _ ↦ q.pos
  have hD_ne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
  let M : AddSubmonoid ℚ :=
    { carrier := {x : ℚ | ∃ m : ℤ, x = (m : ℚ) / (D : ℚ)}
      zero_mem' := ⟨0, by simp⟩
      add_mem' := fun {a b} ⟨m, hm⟩ ⟨n, hn⟩ ↦ ⟨m + n, by rw [hm, hn, Int.cast_add, add_div]⟩ }
  let G : AddSubgroup ℚ :=
    { M with neg_mem' := fun {a} ⟨m, hm⟩ ↦ ⟨-m, by rw [hm, Int.cast_neg, neg_div]⟩ }
  have hle : AddSubgroup.closure (S : Set ℚ) ≤ G := (AddSubgroup.closure_le G).2 fun q hq ↦ by
    obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun r : ℚ ↦ r.den) hq
    refine ⟨q.num * (c : ℤ), ?_⟩
    have hc_ne : (c : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr fun hc0 ↦ by
      rw [hc0, mul_zero] at hc; exact hD_pos.ne' hc
    rw [Int.cast_mul, Int.cast_natCast, show (D : ℚ) = ((q.den * c : ℕ) : ℚ) from
      congr_arg Nat.cast hc, Nat.cast_mul, mul_div_mul_right _ _ hc_ne]
    exact (Rat.num_div_den q).symm
  have hmem : (1 / ((D : ℚ) + 1) : ℚ) ∈ G := hle (hS ▸ AddSubgroup.mem_top _)
  rcases hmem with ⟨m, hm⟩
  have hD1_ne : (D : ℚ) + 1 ≠ 0 := by positivity
  have heq : (D : ℚ) = m * ((D : ℚ) + 1) := by
    field_simp [hD_ne, hD1_ne] at hm
    linarith
  have heqZ : (D : ℤ) = m * ((D : ℤ) + 1) := by exact_mod_cast heq
  have hdvd : (D : ℤ) + 1 ∣ (D : ℤ) := ⟨m, by rw [mul_comm, ← heqZ]⟩
  have hleZ : (D : ℤ) + 1 ≤ (D : ℤ) := Int.le_of_dvd (by omega) hdvd
  omega

private lemma dvd_num_natAbs_mul_den_eq {p : ℕ} (hp : Nat.Prime p) {x y : ℚ}
    (hx_num : ¬ p ∣ x.num.natAbs) (hx_den : ¬ p ∣ x.den)
    (hy_num : ¬ p ∣ y.num.natAbs) (hy_den : ¬ p ∣ y.den) :
    ¬ p ∣ (x * y).num.natAbs ∧ ¬ p ∣ (x * y).den := by
  have hq : (x * y).num * ((x.den : ℤ) * (y.den : ℤ)) =
      (x.num * y.num) * ((x * y).den : ℤ) := by
    have h1 : ((x * y : ℚ) * ((x * y).den : ℚ)) * ((x.den : ℚ) * (y.den : ℚ)) =
        (x.num : ℚ) * (y.num : ℚ) * ((x * y).den : ℚ) := by
      calc ((x * y : ℚ) * ((x * y).den : ℚ)) * ((x.den : ℚ) * (y.den : ℚ))
          = ((x * (x.den : ℚ)) * (y * (y.den : ℚ))) * ((x * y).den : ℚ) := by ring
        _ = (x.num : ℚ) * (y.num : ℚ) * ((x * y).den : ℚ) := by
            rw [Rat.mul_den_eq_num, Rat.mul_den_eq_num]
    rw [Rat.mul_den_eq_num] at h1
    exact_mod_cast h1
  have hnat : (x * y).num.natAbs * (x.den * y.den) =
      (x.num.natAbs * y.num.natAbs) * (x * y).den := by
    have ha := congr_arg Int.natAbs hq
    simpa only [Int.natAbs_mul, Int.natAbs_natCast] using ha
  have hcop : (x * y).num.natAbs.Coprime (x * y).den := (x * y).reduced
  refine ⟨fun hdiv ↦ ?_, fun hdiv ↦ ?_⟩
  · have hmul : p ∣ (x.num.natAbs * y.num.natAbs) * (x * y).den :=
      hnat ▸ dvd_mul_of_dvd_left hdiv _
    rcases hp.dvd_mul.mp hmul with hxy | hden
    · rcases hp.dvd_mul.mp hxy with h | h
      · exact hx_num h
      · exact hy_num h
    · exact hp.not_dvd_one (hcop.symm ▸ Nat.dvd_gcd hden hdiv)
  · have hmul : p ∣ (x * y).num.natAbs * (x.den * y.den) :=
      hnat.symm ▸ dvd_mul_of_dvd_right hdiv _
    rcases hp.dvd_mul.mp hmul with hnum | hden
    · exact hp.not_dvd_one (hcop ▸ Nat.dvd_gcd hnum hdiv)
    · rcases hp.dvd_mul.mp hden with h | h
      · exact hx_den h
      · exact hy_den h

/-- The multiplicative unit group `ℚˣ` is not finitely generated (`¬ Group.FG ℚˣ`). -/
theorem not_isMulFG_units : ¬ Group.FG ℚˣ := by
  classical
  intro hfg
  obtain ⟨S0, hS0, hfin⟩ := Group.fg_iff.mp hfg
  let S : Finset ℚˣ := hfin.toFinset
  have hS : Subgroup.closure (S : Set ℚˣ) = ⊤ := by simpa [S] using hS0
  let B : ℕ := (S.image fun u : ℚˣ ↦ (u : ℚ).num.natAbs).sup id +
    (S.image fun u : ℚˣ ↦ (u : ℚ).den).sup id + 1
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes B
  let H : Subgroup ℚˣ :=
    { carrier := {u : ℚˣ | ¬ p ∣ (u : ℚ).num.natAbs ∧ ¬ p ∣ (u : ℚ).den}
      one_mem' := ⟨hp_prime.not_dvd_one, hp_prime.not_dvd_one⟩
      mul_mem' := fun hu hv ↦ by
        simpa only [Set.mem_ofPred_eq, Units.val_mul] using
          dvd_num_natAbs_mul_den_eq hp_prime hu.1 hu.2 hv.1 hv.2
      inv_mem' := fun {u} hu ↦ by
        have hinv : ((u⁻¹ : ℚˣ) : ℚ).num.natAbs = (u : ℚ).den ∧
            ((u⁻¹ : ℚˣ) : ℚ).den = (u : ℚ).num.natAbs := by
          have h1 : ((u⁻¹ : ℚˣ) : ℚ) * (u : ℚ) = 1 := by
            rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
          have hq : ((u⁻¹ : ℚˣ) : ℚ).num * (u : ℚ).num =
              (((u⁻¹ : ℚˣ) : ℚ).den : ℤ) * ((u : ℚ).den : ℤ) := by
            have heq : (((u⁻¹ : ℚˣ) : ℚ) * ((u⁻¹ : ℚˣ) : ℚ).den) * ((u : ℚ) * (u : ℚ).den) =
                (((u⁻¹ : ℚˣ) : ℚ).den : ℚ) * ((u : ℚ).den : ℚ) := by
              calc (((u⁻¹ : ℚˣ) : ℚ) * ((u⁻¹ : ℚˣ) : ℚ).den) * ((u : ℚ) * (u : ℚ).den)
                  = (((u⁻¹ : ℚˣ) : ℚ) * (u : ℚ)) * (((u⁻¹ : ℚˣ) : ℚ).den * (u : ℚ).den) := by
                      ring
                _ = 1 * (((u⁻¹ : ℚˣ) : ℚ).den * (u : ℚ).den) := by rw [h1]
                _ = (((u⁻¹ : ℚˣ) : ℚ).den : ℚ) * ((u : ℚ).den : ℚ) := one_mul _
            rw [Rat.mul_den_eq_num, Rat.mul_den_eq_num] at heq
            exact_mod_cast heq
          have ha := congr_arg Int.natAbs hq
          simp only [Int.natAbs_mul, Int.natAbs_natCast] at ha
          have hcop_u : (u : ℚ).num.natAbs.Coprime (u : ℚ).den := (u : ℚ).reduced
          have hcop_inv : ((u⁻¹ : ℚˣ) : ℚ).num.natAbs.Coprime ((u⁻¹ : ℚˣ) : ℚ).den :=
            ((u⁻¹ : ℚˣ) : ℚ).reduced
          have hden_dvd : ((u⁻¹ : ℚˣ) : ℚ).den ∣ (u : ℚ).num.natAbs :=
            hcop_inv.symm.dvd_of_dvd_mul_left ⟨(u : ℚ).den, by linarith⟩
          have hnum_dvd : (u : ℚ).num.natAbs ∣ ((u⁻¹ : ℚˣ) : ℚ).den :=
            hcop_u.dvd_of_dvd_mul_right ⟨((u⁻¹ : ℚˣ) : ℚ).num.natAbs, by linarith⟩
          have heq_den : ((u⁻¹ : ℚˣ) : ℚ).den = (u : ℚ).num.natAbs :=
            Nat.dvd_antisymm hden_dvd hnum_dvd
          have hne0 : (u : ℚ).num.natAbs ≠ 0 :=
            Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr u.ne_zero)
          rw [heq_den] at ha
          exact ⟨Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hne0) (by linarith), heq_den⟩
        exact ⟨hinv.1 ▸ hu.2, hinv.2 ▸ hu.1⟩ }
  have hle : Subgroup.closure (S : Set ℚˣ) ≤ H := (Subgroup.closure_le H).2 fun u hu ↦ by
    have hnum_pos : 0 < (u : ℚ).num.natAbs := Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr u.ne_zero)
    have hden_pos : 0 < (u : ℚ).den := (u : ℚ).den_nz |> Nat.pos_of_ne_zero
    have hnum_lt : (u : ℚ).num.natAbs < p := by
      have hsup : (u : ℚ).num.natAbs ≤ (S.image fun v : ℚˣ ↦ (v : ℚ).num.natAbs).sup id :=
        Finset.le_sup (f := id) (Finset.mem_image.mpr ⟨u, hu, rfl⟩)
      omega
    have hden_lt : (u : ℚ).den < p := by
      have hsup : (u : ℚ).den ≤ (S.image fun v : ℚˣ ↦ (v : ℚ).den).sup id :=
        Finset.le_sup (f := id) (Finset.mem_image.mpr ⟨u, hu, rfl⟩)
      omega
    exact ⟨Nat.not_dvd_of_pos_of_lt hnum_pos hnum_lt, Nat.not_dvd_of_pos_of_lt hden_pos hden_lt⟩
  let up : ℚˣ := Units.mk0 (p : ℚ) (Nat.cast_ne_zero.mpr hp_prime.ne_zero)
  have hmem : up ∈ H := hle (hS ▸ Subgroup.mem_top up)
  exact hmem.1 (by simp [up])

end Rat

namespace Field

/-- Any field with finitely generated additive group `(k, +)` is finite. -/
theorem finite_of_isAddFG (k : Type*) [Field k] (hfg : AddGroup.FG k) : Finite k := by
  classical
  by_cases hp0 : ringChar k = 0
  · have : CharP k 0 := ⟨by simpa [hp0] using ringChar.spec k⟩
    have : CharZero k := CharP.charP_to_charZero k
    have : Module.Finite ℤ k := Module.Finite.iff_addGroup_fg.mpr hfg
    let f : ℚ →ₗ[ℤ] k := (Rat.castHom k).toIntLinearMap
    have hf_inj : Function.Injective f := (Rat.castHom k).injective
    have : IsNoetherian ℤ ℚ := isNoetherian_of_injective f hf_inj
    have : Module.Finite ℤ ℚ := inferInstance
    exact absurd (Module.Finite.iff_addGroup_fg.mp this) Rat.not_isAddFG
  · let p := ringChar k
    have hp_prime : Nat.Prime p := (CharP.char_is_prime_or_zero k p).resolve_right hp0
    have : CharP k p := ⟨ringChar.spec k⟩
    have : Fact (Nat.Prime p) := ⟨hp_prime⟩
    let _ : Algebra (ZMod p) k := ZMod.algebra k p
    obtain ⟨S0, hS0, hfin⟩ := AddGroup.fg_iff.mp hfg
    let S : Finset k := hfin.toFinset
    have hS : AddSubgroup.closure (S : Set k) = ⊤ := by simpa [S] using hS0
    have hspan_top : Submodule.span (ZMod p) (S : Set k) = ⊤ := eq_top_iff.mpr fun x _ ↦
      (AddSubgroup.closure_le (Submodule.span (ZMod p) (S : Set k)).toAddSubgroup).2
        (fun _ hy ↦ Submodule.subset_span hy) (hS ▸ AddSubgroup.mem_top x)
    have : Module.Finite (ZMod p) k := ⟨⟨S, hspan_top⟩⟩
    exact Module.finite_of_finite (ZMod p)

/-- Any field with finitely generated unit group `kˣ` is finite. -/
theorem finite_of_isMulFG_units (k : Type*) [Field k] (hfg : Group.FG kˣ) : Finite k := by
  classical
  by_cases hp0 : ringChar k = 0
  · have : CharP k 0 := ⟨by simpa [hp0] using ringChar.spec k⟩
    have : CharZero k := CharP.charP_to_charZero k
    have hadd_fg : AddGroup.FG (Additive kˣ) :=
      AddGroup.fg_iff_addMonoid_fg.mpr (Monoid.fg_iff_add_fg.mp (Group.fg_iff_monoid_fg.mp hfg))
    have : Module.Finite ℤ (Additive kˣ) := Module.Finite.iff_addGroup_fg.mpr hadd_fg
    let f : Additive ℚˣ →ₗ[ℤ] Additive kˣ :=
      (MonoidHom.toAdditive (Units.map (Rat.castHom k).toMonoidHom)).toIntLinearMap
    have hf_inj : Function.Injective f := fun a b hab ↦
      Additive.toMul.injective (Units.ext ((Rat.castHom k).injective (congr_arg Units.val hab)))
    have : IsNoetherian ℤ (Additive ℚˣ) := isNoetherian_of_injective f hf_inj
    have : Module.Finite ℤ (Additive ℚˣ) := inferInstance
    have : Group.FG ℚˣ := Group.fg_iff_monoid_fg.mpr
      (Monoid.fg_iff_add_fg.mpr (AddGroup.fg_iff_addMonoid_fg.mp
        (Module.Finite.iff_addGroup_fg.mp this)))
    exact absurd this Rat.not_isMulFG_units
  · let p := ringChar k
    have hp_prime : Nat.Prime p := (CharP.char_is_prime_or_zero k p).resolve_right hp0
    have : CharP k p := ⟨ringChar.spec k⟩
    have : Fact (Nat.Prime p) := ⟨hp_prime⟩
    let _ : Algebra (ZMod p) k := ZMod.algebra k p
    obtain ⟨S0, hS0, hfin⟩ := Group.fg_iff.mp hfg
    let S : Finset kˣ := hfin.toFinset
    have hS : Subgroup.closure (S : Set kˣ) = ⊤ := by simpa [S] using hS0
    let T : Finset k := S.image (fun u : kˣ ↦ (u : k)) ∪ S.image (fun u : kˣ ↦ ((u⁻¹ : kˣ) : k))
    have hle : Submonoid.closure ((S : Set kˣ) ∪ (S : Set kˣ)⁻¹) ≤
        (Algebra.adjoin (ZMod p) (T : Set k)).toSubmonoid.comap (Units.coeHom k) :=
      Submonoid.closure_le.2 fun v hv ↦ by
        rcases hv with hvS | hvInv
        · exact Algebra.subset_adjoin (Finset.mem_coe.mpr
            (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨v, hvS, rfl⟩)))
        · have hvS : v⁻¹ ∈ S := hvInv
          exact Algebra.subset_adjoin (Finset.mem_coe.mpr
            (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨v⁻¹, hvS, by simp⟩)))
    have hadj_top : Algebra.adjoin (ZMod p) (T : Set k) = ⊤ := eq_top_iff.mpr fun x _ ↦ by
      by_cases hx : x = 0
      · subst hx; exact Subalgebra.zero_mem _
      · let u : kˣ := Units.mk0 x hx
        have hu : u ∈ Submonoid.closure ((S : Set kˣ) ∪ (S : Set kˣ)⁻¹) := by
          rw [← Subgroup.closure_toSubmonoid, Subgroup.mem_toSubmonoid, hS]
          exact Subgroup.mem_top u
        exact hle hu
    have hft : Algebra.FiniteType (ZMod p) k := ⟨⟨T, hadj_top⟩⟩
    have : Module.Finite (ZMod p) k :=
      (PaperLib.Field.finiteType_iff_moduleFinite (ZMod p) k).mp hft
    exact Module.finite_of_finite (ZMod p)

/-- Sharifi's additive obstruction: the additive group `(k, +)` of an infinite field is not
finitely generated. -/
theorem not_isAddFG_of_infinite (k : Type*) [Field k] [Infinite k] : ¬ AddGroup.FG k :=
  fun hfg ↦ Infinite.not_finite (finite_of_isAddFG k hfg)

/-- Sharifi's multiplicative obstruction: the unit group `kˣ` of an infinite field is not
finitely generated. -/
theorem not_isMulFG_units_of_infinite (k : Type*) [Field k] [Infinite k] : ¬ Group.FG kˣ :=
  fun hfg ↦ Infinite.not_finite (finite_of_isMulFG_units k hfg)

/-- Positive finite-field witness: `(ZMod 2, +)` is finitely generated. -/
theorem zmod_two_isAddFG : AddGroup.FG (ZMod 2) := inferInstance

/-- Positive finite-field witness: `(ZMod 2)ˣ` is finitely generated. -/
theorem zmod_two_units_isMulFG : Group.FG (ZMod 2)ˣ := inferInstance

end Field

