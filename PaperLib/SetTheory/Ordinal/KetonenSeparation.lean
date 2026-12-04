/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.SetTheory.Ordinal.KetonenSolovay
public import PaperLib.SetTheory.Ordinal.NormalSegmentCollapse

import PaperLib.SetTheory.Ordinal.CantorNormalForm
import PaperLib.SetTheory.Ordinal.Hessenberg
import Mathlib.Data.Finsupp.Defs
import Mathlib.Order.Interval.Set.Basic
import Mathlib.SetTheory.Ordinal.Arithmetic
import Mathlib.SetTheory.Ordinal.Basic
import Mathlib.SetTheory.Ordinal.Exponential
import Mathlib.SetTheory.Ordinal.Principal
import Mathlib.SetTheory.Ordinal.Veblen
import Mathlib.SetTheory.ZFC.Ordinal

/-!
# Ketonen–Solovay Cantor Normal Form Separation and Normal Compatibility

This module develops order-theoretic characterizations, closure properties, normal-segment
compatibility, and base-$\omega$ exponential collapse consequences for Ketonen–Solovay Cantor
normal form separation (`Ordinal.CNFSeparated`, `Ordinal.cnfDecAt`, `Ordinal.ordPred`,
`Ordinal.ksFundSeq`), unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Order characterization and additive closure**: `cnfSeparated_iff_lt_omega0_opow_succ`
   characterizes `Ordinal.CNFSeparated β α` via `α < ω ^ (shortCNFExp β + 1)`;
   `cnfSeparated_nadd_right_of_cnfSeparated`, `cnfSeparated_add_right_of_cnfSeparated`, and
   `cnfSeparated_add_left_of_cnfSeparated` establish closure under Hessenberg natural and ordinary
   ordinal addition; `cnfDecAt_shortCNFExp_add_eq_cnfCoeff` and `cnfSeparated_ordPred_add_one`
   relate single-term peeling and `ordPred`.
2. **Normal compatibility and fundamental sequence reduction**:
   `cnfSeparated_add_strictMono_normalCompat`, `isNormalOn_nadd_left_of_cnfSeparated`,
   `isNormalOn_omega0_opow_succ_add_cnfSeparated`, and `cnfSeparated_ksFundSeq_add_lt_nadd`.
3. **Base-$\omega$ power collapse and sharpness**: `cnfSeparated_omega0_opow_self`,
   `omega0_opow_collapseCNF`, `omega0_opow_iterate_collapseCNF`, and the sharpness
   counterexample `not_cnfSeparated_one_omega0_and_not_isNormalOn_nadd`.

## Main results

* `PaperLib.SetTheory.Ordinal.cnfSeparated_iff_lt_omega0_opow_succ`,
  `PaperLib.SetTheory.Ordinal.cnfSeparated_nadd_right_of_cnfSeparated`,
  `PaperLib.SetTheory.Ordinal.cnfSeparated_add_right_of_cnfSeparated`,
  `PaperLib.SetTheory.Ordinal.cnfSeparated_add_left_of_cnfSeparated`,
  `PaperLib.SetTheory.Ordinal.cnfDecAt_shortCNFExp_add_eq_cnfCoeff`,
  `PaperLib.SetTheory.Ordinal.cnfSeparated_ordPred_add_one`.
* `PaperLib.SetTheory.Ordinal.cnfSeparated_add_strictMono_normalCompat`,
  `PaperLib.SetTheory.Ordinal.isNormalOn_nadd_left_of_cnfSeparated`,
  `PaperLib.SetTheory.Ordinal.isNormalOn_omega0_opow_succ_add_cnfSeparated`,
  `PaperLib.SetTheory.Ordinal.cnfSeparated_ksFundSeq_add_lt_nadd`.
* `PaperLib.SetTheory.Ordinal.cnfSeparated_omega0_opow_self`,
  `PaperLib.SetTheory.Ordinal.omega0_opow_collapseCNF`,
  `PaperLib.SetTheory.Ordinal.omega0_opow_iterate_collapseCNF`,
  `PaperLib.SetTheory.Ordinal.not_cnfSeparated_one_omega0_and_not_isNormalOn_nadd`.

## References

* J. Ketonen and R. Solovay, *Rapidly growing Ramsey functions*, Ann. of Math. (2) **113** (1981),
  267–314, doi:10.2307/2006985.
* K. Schütte, *Proof Theory*, Grundlehren der mathematischen Wissenschaften **225**,
  Springer-Verlag, Berlin, 1977, Chapter V, ISBN 978-3-642-66475-5.

## Tags

ordinal, Cantor normal form, Ketonen-Solovay, Hessenberg natural addition, fundamental sequence,
omega tower
-/

public section

universe u

open Order Set Ordinal

namespace PaperLib.SetTheory.Ordinal

/-! ### Section 1: Ketonen–Solovay CNF Separation and Normal Compatibility -/

section CNFSeparation

/-- Exact order characterization of `Ordinal.CNFSeparated β α` for `β > 0`:
`CNFSeparated β α ↔ α < ω ^ (shortCNFExp β + 1)`. -/
theorem cnfSeparated_iff_lt_omega0_opow_succ {β α : Ordinal.{u}} (hβ : 0 < β) :
    Ordinal.CNFSeparated β α ↔ α < ω ^ (Ordinal.shortCNFExp β + 1) := by
  constructor
  · intro hsep
    rw [Ordinal.lt_omega0_opow_iff_forall_mem_support_cnfCoeff_lt]
    intro e₂ he₂
    rcases hsep with rfl | rfl | hle
    · simp at he₂
    · exact absurd rfl hβ.ne'
    · exact (hle _ (Ordinal.shortCNFExp_mem_support hβ) e₂ he₂).trans_lt (lt_add_one _)
  · intro hlt
    rcases eq_or_lt_of_le (zero_le (a := α)) with rfl | _
    · exact Ordinal.cnfSeparated_zero_right β
    · right; right
      intro e₁ he₁ e₂ he₂
      have he₂_lt : e₂ < Ordinal.shortCNFExp β + 1 :=
        Ordinal.mem_support_cnfCoeff_lt_of_lt_opow hlt he₂
      exact (Order.lt_add_one_iff.mp he₂_lt).trans (Ordinal.shortCNFExp_le_of_mem_support he₁)

/-- `Ordinal.CNFSeparated γ` is closed under Hessenberg natural addition `Ordinal.nadd`. -/
theorem cnfSeparated_nadd_right_of_cnfSeparated {γ β α : Ordinal.{u}}
    (hβ : Ordinal.CNFSeparated γ β) (hα : Ordinal.CNFSeparated γ α) :
    Ordinal.CNFSeparated γ (Ordinal.nadd β α) := by
  rcases eq_or_ne γ 0 with rfl | hγ0
  · exact Ordinal.cnfSeparated_zero_left _
  · rcases eq_or_ne (Ordinal.nadd β α) 0 with h0 | hne
    · rw [h0]; exact Ordinal.cnfSeparated_zero_right γ
    · right; right
      intro e₁ he₁ e₂ he₂
      rw [Ordinal.cnfCoeff_nadd] at he₂
      rcases Finset.mem_union.mp (Finsupp.support_add he₂) with heβ | heα
      · rcases hβ with rfl | rfl | hβ'
        · simp at heβ
        · exact (hγ0 rfl).elim
        · exact hβ' e₁ he₁ e₂ heβ
      · rcases hα with rfl | rfl | hα'
        · simp at heα
        · exact (hγ0 rfl).elim
        · exact hα' e₁ he₁ e₂ heα

/-- `Ordinal.CNFSeparated γ` is closed under ordinary ordinal addition `β + α`. -/
theorem cnfSeparated_add_right_of_cnfSeparated {γ β α : Ordinal.{u}}
    (hγβ : Ordinal.CNFSeparated γ β) (hγα : Ordinal.CNFSeparated γ α)
    (hβα : Ordinal.CNFSeparated β α) :
    Ordinal.CNFSeparated γ (β + α) := by
  rw [Ordinal.cnfSeparated_iff_add_eq_nadd.mp hβα]
  exact cnfSeparated_nadd_right_of_cnfSeparated hγβ hγα

/-- Left associativity of `Ordinal.CNFSeparated` under ordinal addition: if `γ ≫ β`, `γ ≫ α`,
and `β ≫ α`, then `(γ + β) ≫ α`. -/
theorem cnfSeparated_add_left_of_cnfSeparated {γ β α : Ordinal.{u}}
    (hγβ : Ordinal.CNFSeparated γ β) (hγα : Ordinal.CNFSeparated γ α)
    (hβα : Ordinal.CNFSeparated β α) :
    Ordinal.CNFSeparated (γ + β) α := by
  rcases eq_or_ne α 0 with rfl | hα0
  · exact Ordinal.cnfSeparated_zero_right _
  · rcases eq_or_ne (γ + β) 0 with h0 | hne
    · rw [h0]; exact Ordinal.cnfSeparated_zero_left α
    · right; right
      intro e₁ he₁ e₂ he₂
      rw [Ordinal.cnfSeparated_iff_add_eq_nadd.mp hγβ, Ordinal.cnfCoeff_nadd] at he₁
      rcases Finset.mem_union.mp (Finsupp.support_add he₁) with heγ | heβ
      · rcases hγα with rfl | rfl | hγα'
        · exact (hα0 rfl).elim
        · simp at heγ
        · exact hγα' e₁ heγ e₂ he₂
      · rcases hβα with rfl | rfl | hβα'
        · exact (hα0 rfl).elim
        · simp at heβ
        · exact hβα' e₁ heβ e₂ he₂

/-- Decrementing `Ordinal.cnfCoeff (β + ω ^ γ)` at `γ` via `Ordinal.cnfDecAt` recovers
`Ordinal.cnfCoeff β` whenever `CNFSeparated β (ω ^ γ)`. -/
@[simp]
theorem cnfDecAt_shortCNFExp_add_eq_cnfCoeff {β γ : Ordinal.{u}}
    (hsep : Ordinal.CNFSeparated β (ω ^ γ)) :
    Ordinal.cnfDecAt (Ordinal.cnfCoeff (β + ω ^ γ)) γ = Ordinal.cnfCoeff β := by
  obtain ⟨hbase, hexp⟩ := Ordinal.shortCNF_unique hsep rfl
  have hcoeff := Ordinal.cnfCoeff_shortCNFBase (β + ω ^ γ)
  rw [← hbase, ← hexp] at hcoeff
  exact hcoeff.symm

/-- `Ordinal.CNFSeparated β (ω ^ (γ + 1))` implies `Ordinal.CNFSeparated β (ω ^ ordPred (γ + 1))`
and `Ordinal.ordPred (γ + 1) = γ`. -/
theorem cnfSeparated_ordPred_add_one {β γ : Ordinal.{u}}
    (hsep : Ordinal.CNFSeparated β (ω ^ (γ + 1))) :
    Ordinal.CNFSeparated β (ω ^ Ordinal.ordPred (γ + 1)) ∧
      Ordinal.ordPred (γ + 1) = γ := by
  rw [Ordinal.ordPred_add_one]
  refine ⟨?_, rfl⟩
  rw [Ordinal.cnfSeparated_opow_right_iff] at hsep ⊢
  exact hsep.imp id fun h e he ↦ (le_self_add (a := γ) (b := 1)).trans (h e he)

/-- **CNF-separated normal compatibility**: if `f` is normal on `[1, κ)`, `(β + ·)` preserves
`[1, κ)`, and `CNFSeparated β (f x)` holds for all `x ∈ [1, κ)`, then both `fun x ↦ β + f x` and
`fun x ↦ Ordinal.nadd β (f x)` are normal on `[1, κ)`, agree pointwise on `[1, κ)`, and
reflect order on `[1, κ)`. -/
theorem cnfSeparated_add_strictMono_normalCompat {κ : Ordinal.{u}}
    {f : Ordinal.{u} → Ordinal.{u}} {β : Ordinal.{u}}
    (hf : Ordinal.IsNormalOn κ f)
    (hβκ : ∀ ⦃y⦄, 1 ≤ y → y < κ → β + y < κ)
    (hsep : ∀ ⦃x⦄, 1 ≤ x → x < κ → Ordinal.CNFSeparated β (f x)) :
    Ordinal.IsNormalOn κ (fun x ↦ β + f x) ∧
    Ordinal.IsNormalOn κ (fun x ↦ Ordinal.nadd β (f x)) ∧
    (∀ ⦃x⦄, 1 ≤ x → x < κ → β + f x = Ordinal.nadd β (f x)) ∧
    (∀ ⦃x y⦄, 1 ≤ x → x < κ → 1 ≤ y → y < κ →
      (x < y ↔ Ordinal.nadd β (f x) < Ordinal.nadd β (f y))) := by
  have hadd : Ordinal.IsNormalOn κ (fun x ↦ β + f x) :=
    (Ordinal.isNormalOn_add_left fun _ hy₁ hyκ ↦ hβκ hy₁ hyκ).comp hf
  have heq : ∀ ⦃x⦄, 1 ≤ x → x < κ → β + f x = Ordinal.nadd β (f x) :=
    fun x hx₁ hxκ ↦ Ordinal.cnfSeparated_iff_add_eq_nadd.mp (hsep hx₁ hxκ)
  have hnadd : Ordinal.IsNormalOn κ (fun x ↦ Ordinal.nadd β (f x)) := by
    refine ⟨fun x hx₁ hxκ ↦ ?_, fun x y hx₁ hxy hyκ ↦ ?_, fun x hx₁ hxκ hlim ↦ ?_⟩
    · rw [← heq hx₁ hxκ]
      exact hadd.mapsTo hx₁ hxκ
    · rw [← heq hx₁ (hxy.trans hyκ), ← heq (hx₁.trans hxy.le) hyκ]
      exact hadd.strictMonoOn hx₁ hxy hyκ
    · rw [← heq hx₁ hxκ, hadd.limit_eq hx₁ hxκ hlim]
      refine congrArg iSup (funext fun y ↦ ?_)
      exact heq y.2.1 (y.2.2.trans hxκ)
  refine ⟨hadd, hnadd, heq, fun x y hx₁ hxκ hy₁ hyκ ↦ ?_⟩
  exact (hnadd.lt_iff hx₁ hxκ hy₁ hyκ).symm

private lemma isNormalOn_id (κ : Ordinal.{u}) : Ordinal.IsNormalOn κ id where
  mapsTo _ hx₁ hxκ := ⟨hx₁, hxκ⟩
  strictMonoOn _ _ _ hxy _ := hxy
  limit_eq x _ _ hlim := by
    have h1x : 1 < x := Ordinal.one_lt_omega0.trans_le (Ordinal.omega0_le_of_isSuccLimit hlim)
    refine le_antisymm (le_of_forall_lt fun y hy ↦ ?_) (Ordinal.iSup_le fun z ↦ z.2.2.le)
    rcases lt_or_ge y 1 with hy1 | hy1
    · exact hy1.trans_le (Ordinal.le_iSup (fun z : Set.Ico 1 x ↦ z.1) ⟨1, le_rfl, h1x⟩)
    · exact (Order.lt_succ y).trans_le (Ordinal.le_iSup (fun z : Set.Ico 1 x ↦ z.1)
        ⟨Order.succ y, hy1.trans (Order.le_succ y), hlim.succ_lt hy⟩)

/-- Standalone normal compatibility for `Ordinal.nadd β` on `[1, κ)` when `(β + ·)` preserves
`< κ` and `CNFSeparated β x` holds on `[1, κ)`. -/
theorem isNormalOn_nadd_left_of_cnfSeparated {κ β : Ordinal.{u}}
    (hβκ : ∀ ⦃x⦄, 1 ≤ x → x < κ → β + x < κ)
    (hsep : ∀ ⦃x⦄, 1 ≤ x → x < κ → Ordinal.CNFSeparated β x) :
    Ordinal.IsNormalOn κ (Ordinal.nadd β) :=
  (cnfSeparated_add_strictMono_normalCompat (isNormalOn_id κ) hβκ hsep).2.1

/-- On any principal interval `[1, ω ^ (e + 1))` with `β = ω ^ e * m` (`0 < m`), any normal
function `f` automatically satisfies `CNFSeparated β (f x)` and `Ordinal.IsNormalOn`
compatibility with `Ordinal.nadd β`. -/
theorem isNormalOn_omega0_opow_succ_add_cnfSeparated {e : Ordinal.{u}} {m : ℕ} (hm : 0 < m)
    {f : Ordinal.{u} → Ordinal.{u}} (hf : Ordinal.IsNormalOn (ω ^ (e + 1)) f) :
    Ordinal.IsNormalOn (ω ^ (e + 1)) (fun x ↦ Ordinal.nadd (ω ^ e * (m : Ordinal.{u})) (f x)) ∧
    ∀ ⦃x⦄, 1 ≤ x → x < ω ^ (e + 1) →
      Ordinal.CNFSeparated (ω ^ e * (m : Ordinal.{u})) (f x) ∧
      ω ^ e * (m : Ordinal.{u}) + f x = Ordinal.nadd (ω ^ e * (m : Ordinal.{u})) (f x) := by
  have hβlt : ω ^ e * (m : Ordinal.{u}) < ω ^ (e + 1) := by
    rw [Ordinal.opow_add_one]
    exact (Ordinal.isNormal_mul_right (Ordinal.opow_pos e Ordinal.omega0_pos)).strictMono
      (Ordinal.natCast_lt_omega0 m)
  have hβκ : ∀ ⦃y⦄, 1 ≤ y → y < ω ^ (e + 1) → ω ^ e * (m : Ordinal.{u}) + y < ω ^ (e + 1) :=
    fun y _ hy ↦ Ordinal.isPrincipal_add_omega0_opow (e + 1) hβlt hy
  have hsep : ∀ ⦃x⦄, 1 ≤ x → x < ω ^ (e + 1) →
      Ordinal.CNFSeparated (ω ^ e * (m : Ordinal.{u})) (f x) := by
    intro x hx₁ hxκ
    right; right
    intro e₁ he₁ e₂ he₂
    rw [Ordinal.cnfCoeff_omega0_opow_mul_natCast, Finsupp.support_single e hm.ne',
      Finset.mem_singleton] at he₁
    subst he₁
    exact Order.lt_add_one_iff.mp
      (Ordinal.mem_support_cnfCoeff_lt_of_lt_opow (hf.lt hx₁ hxκ) he₂)
  have hcompat := cnfSeparated_add_strictMono_normalCompat hf hβκ hsep
  exact ⟨hcompat.2.1, fun x hx₁ hxκ ↦ ⟨hsep hx₁ hxκ, hcompat.2.2.1 hx₁ hxκ⟩⟩

/-- Ketonen–Solovay fundamental sequence reduction under separated Hessenberg sums: when
`β < ε₀`, `0 < α < ε₀`, and `CNFSeparated β α`, `ksFundSeq (nadd β α) x` coincides with both
`β + ksFundSeq α x` and `nadd β (ksFundSeq α x)` and strictly descends below `nadd β α`. -/
theorem cnfSeparated_ksFundSeq_add_lt_nadd {β α : Ordinal.{u}}
    (hβ : β < Ordinal.epsilon.{u} 0) (hα0 : 0 < α) (hα : α < Ordinal.epsilon.{u} 0)
    (hsep : Ordinal.CNFSeparated β α) (x : ℕ) :
    Ordinal.ksFundSeq (Ordinal.nadd β α) x = β + Ordinal.ksFundSeq α x ∧
    Ordinal.ksFundSeq (Ordinal.nadd β α) x = Ordinal.nadd β (Ordinal.ksFundSeq α x) ∧
    Ordinal.nadd β (Ordinal.ksFundSeq α x) < Ordinal.nadd β α := by
  have heq : β + α = Ordinal.nadd β α := Ordinal.cnfSeparated_iff_add_eq_nadd.mp hsep
  have hks_eq : Ordinal.ksFundSeq (Ordinal.nadd β α) x = β + Ordinal.ksFundSeq α x := by
    rw [← heq]
    exact Ordinal.ksFundSeq_of_cnfSeparated hβ hα hsep hα0 x
  have hsep_ks : Ordinal.CNFSeparated β (Ordinal.ksFundSeq α x) := by
    rcases eq_or_lt_of_le (zero_le (a := β)) with rfl | hβ0
    · exact Ordinal.cnfSeparated_zero_left _
    · exact (cnfSeparated_iff_lt_omega0_opow_succ hβ0).mpr
        ((Ordinal.ksFundSeq_lt hα0 hα x).trans
          ((cnfSeparated_iff_lt_omega0_opow_succ hβ0).mp hsep))
  have hks_nadd : β + Ordinal.ksFundSeq α x = Ordinal.nadd β (Ordinal.ksFundSeq α x) :=
    Ordinal.cnfSeparated_iff_add_eq_nadd.mp hsep_ks
  refine ⟨hks_eq, hks_eq.trans hks_nadd, ?_⟩
  exact (Ordinal.strictMono_nadd_right β) (Ordinal.ksFundSeq_lt hα0 hα x)

end CNFSeparation

/-! ### Section 2: Base-$\omega$ Power Collapse and Sharpness Witnesses -/

section OmegaPowerAndWitnesses

/-- Every ordinal `e` is CNF-separated beneath `ω ^ e`:
`Ordinal.CNFSeparated (ω ^ e) e`. -/
theorem cnfSeparated_omega0_opow_self (e : Ordinal.{u}) :
    Ordinal.CNFSeparated (ω ^ e) e := by
  have h1 : (ω : Ordinal.{u}) ^ e = ω ^ e * ((1 : ℕ) : Ordinal.{u}) := by simp
  have hlt : e < ω ^ (e + 1) :=
    lt_of_le_of_lt (Ordinal.right_le_opow e Ordinal.one_lt_omega0)
      ((Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).mpr (lt_add_one e))
  right; right
  intro e₁ he₁ e₂ he₂
  rw [h1, Ordinal.cnfCoeff_omega0_opow_mul_natCast,
    Finsupp.support_single _ Nat.one_ne_zero, Finset.mem_singleton] at he₁
  subst he₁
  exact Order.le_of_lt_add_one (Ordinal.mem_support_cnfCoeff_lt_of_lt_opow hlt he₂)

/-- **Base-$\omega$ power collapse and CNF-separation theorem**: for any ordinal `e < ε₀`, setting
`T = ω ^ e` and `κ = ω ^ (e + 1)` gives `T < ε₀`, `CNFSeparated T e`, `T + e = nadd T e`,
`ordPred (e + 1) = e`, single-term peeling of `κ + T` at `e`, normality of `Ordinal.nadd T` on
`[1, κ)`, and Mostowski collapse of `nadd T '' Set.Iio κ` onto `κ.toZFSet`. -/
theorem omega0_opow_collapseCNF {e : Ordinal.{u}} (he : e < Ordinal.epsilon.{u} 0) :
    let T := ω ^ e
    let κ := ω ^ (e + 1)
    T < Ordinal.epsilon.{u} 0 ∧
    Ordinal.CNFSeparated T e ∧
    T + e = Ordinal.nadd T e ∧
    Ordinal.ordPred (e + 1) = e ∧
    Ordinal.cnfDecAt (Ordinal.cnfCoeff (κ + T)) e = Finsupp.single (e + 1) 1 ∧
    Ordinal.IsNormalOn κ (Ordinal.nadd T) ∧
    ZFSet.mostowskiCollapseSet.{u, u + 1}
      (Subrel ((· < ·) : Ordinal.{u} → Ordinal.{u} → Prop)
        (· ∈ Ordinal.nadd T '' Set.Iio κ)) = κ.toZFSet := by
  dsimp only
  set T := (ω : Ordinal.{u}) ^ e
  set κ := (ω : Ordinal.{u}) ^ (e + 1)
  have hT_eq : T = ω ^ e * ((1 : ℕ) : Ordinal.{u}) := by simp [T]
  have hsep_add : Ordinal.CNFSeparated T e := cnfSeparated_omega0_opow_self e
  have hsep_κT : Ordinal.CNFSeparated κ (ω ^ e) := by
    rw [Ordinal.cnfSeparated_opow_right_iff]
    right
    intro e₁ he₁
    have hκ1 : κ = ω ^ (e + 1) * ((1 : ℕ) : Ordinal.{u}) := by simp [κ]
    rw [hκ1, Ordinal.cnfCoeff_omega0_opow_mul_natCast,
      Finsupp.support_single _ Nat.one_ne_zero, Finset.mem_singleton] at he₁
    exact he₁ ▸ le_self_add
  have hdec : Ordinal.cnfDecAt (Ordinal.cnfCoeff (κ + T)) e = Finsupp.single (e + 1) 1 := by
    rw [show T = ω ^ e from rfl, cnfDecAt_shortCNFExp_add_eq_cnfCoeff hsep_κT]
    have hκ1 : κ = ω ^ (e + 1) * ((1 : ℕ) : Ordinal.{u}) := by simp [κ]
    rw [hκ1, Ordinal.cnfCoeff_omega0_opow_mul_natCast]
  have hnadd_norm :=
    (isNormalOn_omega0_opow_succ_add_cnfSeparated (e := e) (m := 1) Nat.one_pos
      (isNormalOn_id κ)).1
  rw [← hT_eq] at hnadd_norm
  have h0 : 1 < κ → Ordinal.nadd T 0 < Ordinal.nadd T 1 :=
    fun _ ↦ Ordinal.strictMono_nadd_right T zero_lt_one
  have hcol := (isNormalOn_range_mostowskiCollapse_eq_segment hnadd_norm le_rfl h0).1
  exact ⟨Ordinal.omega0_opow_lt_epsilon0 he, hsep_add,
    Ordinal.cnfSeparated_iff_add_eq_nadd.mp hsep_add, Ordinal.ordPred_add_one e, hdec,
    hnadd_norm, hcol⟩

/-- Iterated base-$\omega$ tower specialization of `omega0_opow_collapseCNF` at
`e = ((ω ^ ·)^[k] 0)` for every `k : ℕ`. -/
theorem omega0_opow_iterate_collapseCNF (k : ℕ) :
    let e := (fun ξ : Ordinal.{u} ↦ ω ^ ξ)^[k] 0
    let T := (fun ξ : Ordinal.{u} ↦ ω ^ ξ)^[k + 1] 0
    let κ := ω ^ (e + 1)
    T < Ordinal.epsilon.{u} 0 ∧
    Ordinal.CNFSeparated T e ∧
    T + e = Ordinal.nadd T e ∧
    Ordinal.ordPred (e + 1) = e ∧
    Ordinal.cnfDecAt (Ordinal.cnfCoeff (κ + T)) e = Finsupp.single (e + 1) 1 ∧
    Ordinal.IsNormalOn κ (Ordinal.nadd T) ∧
    ZFSet.mostowskiCollapseSet.{u, u + 1}
      (Subrel ((· < ·) : Ordinal.{u} → Ordinal.{u} → Prop)
        (· ∈ Ordinal.nadd T '' Set.Iio κ)) = κ.toZFSet := by
  have he : (fun ξ : Ordinal.{u} ↦ ω ^ ξ)^[k] 0 < Ordinal.epsilon.{u} 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact Ordinal.omega0_opow_lt_epsilon0 ih
  dsimp only
  have hstep : (fun ξ : Ordinal.{u} ↦ ω ^ ξ)^[k + 1] 0 =
      ω ^ ((fun ξ : Ordinal.{u} ↦ ω ^ ξ)^[k] 0) :=
    Function.iterate_succ_apply' (fun ξ : Ordinal.{u} ↦ ω ^ ξ) k 0
  rw [hstep]
  exact omega0_opow_collapseCNF he

/-- Concrete existential non-vacuity witness at `e = ω` (`T = ω ^ ω`, `κ = ω ^ (ω + 1)`) for
`omega0_opow_collapseCNF`. -/
private theorem exists_omega0_opow_collapseCNF :
    ∃ (e T κ : Ordinal.{u}),
      T = ω ^ e ∧
      κ = ω ^ (e + 1) ∧
      T < Ordinal.epsilon.{u} 0 ∧
      Ordinal.IsNormalOn κ (Ordinal.nadd T) ∧
      ZFSet.mostowskiCollapseSet.{u, u + 1}
        (Subrel ((· < ·) : Ordinal.{u} → Ordinal.{u} → Prop)
          (· ∈ Ordinal.nadd T '' Set.Iio κ)) = κ.toZFSet := by
  have h := omega0_opow_iterate_collapseCNF.{u} 2
  have he2 : (fun ξ : Ordinal.{u} ↦ ω ^ ξ)^[2] 0 = ω := by
    simp [Function.iterate_succ_apply']
  have hT3 : (fun ξ : Ordinal.{u} ↦ ω ^ ξ)^[3] 0 = ω ^ (ω : Ordinal.{u}) := by
    simp [Function.iterate_succ_apply']
  rw [he2, hT3] at h
  exact ⟨ω, ω ^ (ω : Ordinal.{u}), ω ^ ((ω : Ordinal.{u}) + 1), rfl, rfl,
    h.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩

/-- Sharpness counterexample: `Ordinal.CNFSeparated 1 ω` fails, causing `1 + ω < nadd 1 ω` and
breaking limit continuity of `Ordinal.nadd 1` at `ω`, so
`¬ Ordinal.IsNormalOn (ω ^ 2) (nadd 1)`. -/
theorem not_cnfSeparated_one_omega0_and_not_isNormalOn_nadd :
    ¬ Ordinal.CNFSeparated (1 : Ordinal.{u}) ω ∧
    (1 : Ordinal.{u}) + ω < Ordinal.nadd (1 : Ordinal.{u}) ω ∧
    ¬ Ordinal.IsNormalOn (ω ^ (2 : Ordinal.{u})) (Ordinal.nadd (1 : Ordinal.{u})) := by
  have hnot : ¬ Ordinal.CNFSeparated (1 : Ordinal.{u}) ω := by
    intro hsep
    have hlt := (cnfSeparated_iff_lt_omega0_opow_succ (β := (1 : Ordinal.{u})) zero_lt_one).mp hsep
    have hexp : Ordinal.shortCNFExp (1 : Ordinal.{u}) = 0 := by
      have h := Ordinal.shortCNF_add_one (0 : Ordinal.{u})
      simpa using h.2
    rw [hexp, zero_add, Ordinal.opow_one] at hlt
    exact hlt.false
  have hlt_nadd : (1 : Ordinal.{u}) + ω < Ordinal.nadd (1 : Ordinal.{u}) ω :=
    Ordinal.add_lt_nadd_of_not_cnfSeparated hnot
  refine ⟨hnot, hlt_nadd, fun hnorm ↦ ?_⟩
  have hω_lt : ω < ω ^ (2 : Ordinal.{u}) := by
    conv_lhs => rw [← Ordinal.opow_one (ω : Ordinal.{u})]
    exact (Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).mpr one_lt_two
  have hlim := hnorm.limit_eq Ordinal.one_lt_omega0.le hω_lt Ordinal.isSuccLimit_omega0
  have hsup : (⨆ y : Set.Ico (1 : Ordinal.{u}) ω, Ordinal.nadd 1 y.1) ≤ ω := by
    refine Ordinal.iSup_le fun y ↦ ?_
    obtain ⟨n, hn⟩ := Ordinal.lt_omega0.mp y.2.2
    rw [hn, Ordinal.one_nadd, ← Nat.cast_succ]
    exact (Ordinal.natCast_lt_omega0 (n + 1)).le
  have hnadd1 : Ordinal.nadd (1 : Ordinal.{u}) ω = ω + 1 := Ordinal.one_nadd ω
  have hlt1 : ω < ω + 1 := lt_add_one ω
  exact (hlt1.trans_le (hnadd1 ▸ hlim ▸ hsup)).false

end OmegaPowerAndWitnesses

end PaperLib.SetTheory.Ordinal

end
