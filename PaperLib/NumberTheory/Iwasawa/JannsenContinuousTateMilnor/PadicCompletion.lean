/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Iwasawa.JannsenContinuousTateMilnor.LimOneMilnor
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import TauCeti.Algebra.Module.Torsion.PrimaryComponent
public import TauCeti.Algebra.Module.Torsion.TateModule
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.LinearAlgebra.TensorProduct.Prod
import TauCeti.NumberTheory.Padics.PadicIntegers
import TauCeti.NumberTheory.Padics.RingHoms

/-!
# `p`-Adic Completion and Tate Module Towers of Abelian Groups

This module proves the vanishing of the `p`-adic Tate module of any finite abelian group,
constructs the modulo-`p^k` quotient tower `modPowTower p M` and the `p^k`-torsion tower
`tateModuleTower p A`, proves `lim_k (A ⧸ p^k A) ≃+ A[p^∞]` for finite abelian groups `A`, and
establishes the `p`-adic completion isomorphism `M ⊗[ℤ] ℤ_[p] ≃+ lim_k (M ⧸ p^k M)` for every
finitely generated abelian group `M`, all under standard Lean axioms.

## Main definitions

* `PaperLib.NumberTheory.JannsenCohomology.modPowTower`: the inverse system `(M ⧸ p^k M)_k`.
* `PaperLib.NumberTheory.JannsenCohomology.tateModuleTower`: the `p^k`-torsion tower `(A[p^k])_k`.

## Main results

* `PaperLib.NumberTheory.JannsenCohomology.subsingleton_tateModule_of_finite`:
  `T_p(A) = 0` for any finite abelian group `A`.
* `PaperLib.NumberTheory.JannsenCohomology.modPowLimEquivPPowerTorsionOfFinite`:
  `lim_k (A ⧸ p^k A) ≃+ A[p^∞]` for finite abelian groups `A`.
* `PaperLib.NumberTheory.JannsenCohomology.fgPadicTensorEquivLim`:
  `M ⊗[ℤ] ℤ_[p] ≃+ lim_k (M ⧸ p^k M)` for finitely generated abelian groups `M`.

## References

* U. Jannsen, *Continuous étale cohomology*, Math. Ann. **280** (1988), 207–245.
* J. Neukirch, A. Schmidt, and K. Wingberg, *Cohomology of Number Fields*, Chapter II.
-/

public section

noncomputable section

namespace PaperLib.NumberTheory.JannsenCohomology

open CategoryTheory Opposite TauCeti
open scoped DirectSum TensorProduct

universe u

private lemma neZero_prime_pow_padic (p : ℕ) [Fact p.Prime] (k : ℕ) : NeZero (p ^ k) :=
  ⟨pow_ne_zero k (Fact.out : p.Prime).ne_zero⟩

private lemma finite_card_pFactor (p : ℕ) [Fact p.Prime] (A : Type*) [AddCommGroup A]
    [Fintype A] : let N := Fintype.card A; let e := N.factorization p; let q := N / p ^ e
    p ^ e * q = N ∧ p.Coprime q := by
  have hp : p.Prime := Fact.out
  have hd : p ^ (Fintype.card A).factorization p *
      (Fintype.card A / p ^ (Fintype.card A).factorization p) = Fintype.card A :=
    Nat.mul_div_cancel' (Nat.ordProj_dvd _ p)
  refine ⟨hd, hp.coprime_iff_not_dvd.2 fun ⟨r, hr⟩ ↦ ?_⟩
  have := (hp.pow_dvd_iff_le_factorization Fintype.card_ne_zero).1
    ⟨r, by rw [← hd, hr, pow_succ, mul_assoc]⟩; omega

/-- The `p`-adic Tate module of any finite abelian group vanishes. -/
theorem subsingleton_tateModule_of_finite (p : ℕ) [Fact p.Prime]
    (A : Type*) [AddCommGroup A] [Finite A] : Subsingleton (TauCeti.TateModule p A) := by
  let _ : Fintype A := Fintype.ofFinite A; refine ⟨fun x y ↦ ?_⟩; rw [← sub_eq_zero]; set z := x - y
  set e := (Fintype.card A).factorization p; obtain ⟨hdecomp, hcop⟩ := finite_card_pFactor p A
  refine TateModule.ext fun m ↦ Subtype.ext ?_
  rw [map_zero]; change (TateModule.proj m z : A) = 0; rw [TateModule.coe_proj_eq_pow_nsmul z m e]
  set a : A := (TateModule.proj (m + e) z : A)
  have hza : p ^ (m + e) • a = 0 := by
    have hm : ((p ^ (m + e) : ℕ) : ℤ) • a = 0 := (TateModule.proj (m + e) z).2
    rwa [natCast_zsmul] at hm
  have hgcd : Nat.gcd (p ^ (m + e)) (Fintype.card A) = p ^ e := by
    rw [← hdecomp, Nat.gcd_comm, (hcop.pow_left (m + e)).symm.gcd_mul_right_cancel (p ^ e),
      Nat.gcd_comm]; exact Nat.gcd_eq_right (pow_dvd_pow p (Nat.le_add_left e m))
  exact addOrderOf_dvd_iff_nsmul_eq_zero.1
    (hgcd ▸ Nat.dvd_gcd (addOrderOf_dvd_iff_nsmul_eq_zero.2 hza) (addOrderOf_dvd_card (x := a)))

/-- The submodule `p^k M ⊆ M` of an abelian group `M`. -/
def pPowSubmodule (p : ℕ) (M : Type u) [AddCommGroup M] (k : ℕ) : Submodule ℤ M :=
  LinearMap.range ((p ^ k : ℤ) • (LinearMap.id : M →ₗ[ℤ] M))

theorem mem_pPowSubmodule_iff (p : ℕ) {M : Type u} [AddCommGroup M] (k : ℕ) (x : M) :
    x ∈ pPowSubmodule p M k ↔ ∃ y : M, p ^ k • y = x := by
  simp only [pPowSubmodule, LinearMap.mem_range, LinearMap.smul_apply, LinearMap.id_apply,
    ← natCast_zsmul, Nat.cast_pow]

theorem pPowSubmodule_le_of_le (p : ℕ) (M : Type u) [AddCommGroup M] {m n : ℕ} (h : m ≤ n) :
    pPowSubmodule p M n ≤ pPowSubmodule p M m := fun x hx ↦ by
  obtain ⟨y, rfl⟩ := (mem_pPowSubmodule_iff p n x).1 hx
  exact (mem_pPowSubmodule_iff p m _).2 ⟨p ^ (n - m) • y, by
    rw [← mul_smul, ← pow_add, Nat.add_sub_of_le h]⟩

/-- The tower `(M ⧸ p^k M)_{k ∈ ℕ}` of quotients modulo powers of `p`. -/
@[expose]
def modPowTower (p : ℕ) (M : Type u) [AddCommGroup M] : AbTower.{u} :=
  mkModuleTower ℤ (fun k ↦ M ⧸ pPowSubmodule p M k) fun k ↦
    Submodule.factor (pPowSubmodule_le_of_le p M (Nat.le_succ k))

@[simp]
theorem modPowTower_transition (p : ℕ) (M : Type u) [AddCommGroup M] (k : ℕ) :
    (modPowTower p M).transition k =
      Submodule.factor (pPowSubmodule_le_of_le p M (Nat.le_succ k)) :=
  mkModuleTower_transition ℤ (fun k ↦ M ⧸ pPowSubmodule p M k) _ k

/-- Scalar actions of integers congruent modulo `p ^ k` agree on `M ⧸ pPowSubmodule p M k`. -/
theorem zsmul_mk_modPow_eq_of_zmod_eq (p : ℕ) {M : Type u} [AddCommGroup M] (k : ℕ)
    {a b : ℤ} (hab : (a : ZMod (p ^ k)) = (b : ZMod (p ^ k))) (m : M) :
    a • (Submodule.Quotient.mk m : M ⧸ pPowSubmodule p M k) =
      b • (Submodule.Quotient.mk m : M ⧸ pPowSubmodule p M k) := by
  rw [← sub_eq_zero, ← sub_smul]
  obtain ⟨q, hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (a - b) (p ^ k)).1
    (by rw [Int.cast_sub, sub_eq_zero]; exact hab)
  rw [hq, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, mem_pPowSubmodule_iff]
  exact ⟨q • m, by rw [← natCast_zsmul, smul_smul]⟩

/-- Decomposition of a `p`-adic integer modulo `p ^ k` via `PadicInt.toZModPow`. -/
theorem padicInt_eq_toZModPow_add (p : ℕ) [Fact p.Prime] (k : ℕ) (z : ℤ_[p]) :
    ∃ r : ℤ_[p], z = ((PadicInt.toZModPow k z).val : ℤ_[p]) + (p : ℤ_[p]) ^ k * r := by
  have := neZero_prime_pow_padic p k
  obtain ⟨r, hr⟩ := (PadicInt.toZModPow_eq_iff_dvd_sub k).1
    (show PadicInt.toZModPow k (((PadicInt.toZModPow k z).val : ℕ) : ℤ_[p]) =
      PadicInt.toZModPow k z by rw [map_natCast, ZMod.natCast_zmod_val])
  exact ⟨r, by rw [← hr]; ring⟩

/-- Every quotient `M ⧸ p^k M` of a finitely generated abelian group `M` is finite. -/
theorem finite_modPow_of_finite (p : ℕ) [Fact p.Prime] (M : Type u) [AddCommGroup M]
    [Module.Finite ℤ M] (k : ℕ) : Finite (M ⧸ pPowSubmodule p M k) := by
  have := neZero_prime_pow_padic p k
  obtain ⟨n, b, hb⟩ := Module.Finite.exists_fin (R := ℤ) (M := M)
  have hf : Function.Surjective (Fintype.linearCombination ℤ b) :=
    LinearMap.range_eq_top.1 (by rw [Fintype.range_linearCombination, hb])
  refine Finite.of_surjective (fun v : Fin n → ZMod (p ^ k) ↦
    (Submodule.Quotient.mk (Fintype.linearCombination ℤ b fun i ↦ (v i).val) :
      M ⧸ pPowSubmodule p M k)) fun x ↦ ?_
  induction x using Submodule.Quotient.induction_on with
  | H m =>
    obtain ⟨w, rfl⟩ := hf m; refine ⟨fun i ↦ (w i : ZMod (p ^ k)), ?_⟩
    rw [Submodule.Quotient.eq, mem_pPowSubmodule_iff]
    choose c hc using fun i : Fin n ↦ (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1
      (by rw [Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val, sub_self] :
        ((((w i : ZMod (p ^ k)).val : ℤ) - w i : ℤ) : ZMod (p ^ k)) = 0)
    refine ⟨Fintype.linearCombination ℤ b c, ?_⟩
    rw [← natCast_zsmul, ← map_zsmul, ← map_sub]
    congr 1; ext i; rw [Pi.smul_apply, Pi.sub_apply, zsmul_eq_mul, Nat.cast_pow]; exact (hc i).symm

/-- For a finite abelian group `A`, `p^e A ≤ p^k A` for all `k` where `e = v_p(|A|)`. -/
theorem pPowSubmodule_le_of_finite (p : ℕ) [Fact p.Prime] (A : Type u) [AddCommGroup A]
    [Fintype A] (k : ℕ) :
    pPowSubmodule p A ((Fintype.card A).factorization p) ≤ pPowSubmodule p A k := by
  set e := (Fintype.card A).factorization p; set q := Fintype.card A / p ^ e
  obtain ⟨hdecomp, hcop⟩ := finite_card_pFactor p A
  by_cases hke : k ≤ e
  · exact pPowSubmodule_le_of_le p A hke
  · push Not at hke; intro y hy; obtain ⟨x, rfl⟩ := (mem_pPowSubmodule_iff p e y).1 hy
    rw [mem_pPowSubmodule_iff]; have hgcd := Nat.gcd_eq_gcd_ab (p ^ (k - e)) q
    rw [(hcop.pow_left (k - e)).gcd_eq_one, Nat.cast_one] at hgcd
    refine ⟨Nat.gcdA (p ^ (k - e)) q • x, ?_⟩
    have hq0 : ((q : ℤ) * Nat.gcdB (p ^ (k - e)) q) • (p ^ e • x) = 0 := by
      rw [mul_comm, mul_smul, natCast_zsmul, ← mul_smul, mul_comm q, hdecomp,
        addOrderOf_dvd_iff_nsmul_eq_zero.1 (addOrderOf_dvd_card (x := x)), smul_zero]
    have h1 := congrArg (fun z : ℤ ↦ z • (p ^ e • x)) hgcd
    rw [one_smul, add_smul, hq0, add_zero, mul_smul, natCast_zsmul, smul_comm (p ^ (k - e)),
      ← mul_smul, ← pow_add, Nat.sub_add_cancel (le_of_lt hke), smul_comm] at h1
    exact h1.symm

private def modPowLimEquivLevelOfFinite (p : ℕ) [Fact p.Prime] (A : Type u) [AddCommGroup A]
    [Fintype A] :
    (modPowTower p A).lim ≃+ (A ⧸ pPowSubmodule p A ((Fintype.card A).factorization p)) :=
  let e := (Fintype.card A).factorization p
  let inv : (A ⧸ pPowSubmodule p A e) →ₗ[ℤ] (modPowTower p A).lim :=
    Submodule.liftQ (pPowSubmodule p A e)
      { toFun := fun a ↦ ⟨fun _ ↦ Submodule.Quotient.mk a, (modPowTower p A).mem_lim.2 fun k ↦ by
          rw [modPowTower_transition]; rfl⟩
        map_add' := fun _ _ ↦ Subtype.ext <| funext fun _ ↦ rfl
        map_smul' := fun _ _ ↦ Subtype.ext <| funext fun _ ↦ rfl } fun a ha ↦ by
      rw [LinearMap.mem_ker]; exact Subtype.ext <| funext fun k ↦
        (Submodule.Quotient.mk_eq_zero _).2 (pPowSubmodule_le_of_finite p A k ha)
  { toFun := fun s ↦ (s : (modPowTower p A).Product) e, invFun := inv
    left_inv := fun s ↦ Subtype.ext <| funext fun k ↦ by
      let se : A ⧸ pPowSubmodule p A e := (s : (modPowTower p A).Product) e
      have hlift {m n : ℕ} (hmn : m ≤ n) :
          Submodule.factor (pPowSubmodule_le_of_le p A hmn) ((s : (modPowTower p A).Product) n) =
            (s : (modPowTower p A).Product) m := by
        induction hmn with
        | refl =>
          induction (s : (modPowTower p A).Product) m using Submodule.Quotient.induction_on with
          | H _ => rfl
        | @step n' _ ih =>
          have hs := (modPowTower p A).transition_coe_lim_succ s n'
          rw [modPowTower_transition] at hs; rw [← ih, ← hs]
          induction (s : (modPowTower p A).Product) (n' + 1) using
            Submodule.Quotient.induction_on with | H _ => rfl
      have hinv : (inv se : (modPowTower p A).Product) k =
          Submodule.Quotient.mk (Quotient.out se) := by
        conv_lhs => rw [← Quotient.out_eq se]
        rfl
      change (inv se : (modPowTower p A).Product) k = (s : (modPowTower p A).Product) k; rw [hinv]
      by_cases hke : k ≤ e
      · rw [← hlift hke]
        change Submodule.Quotient.mk (Quotient.out se) = Submodule.factor _ se
        conv_rhs => rw [← Quotient.out_eq se]
        rfl
      · push Not at hke; have hfe := hlift (le_of_lt hke)
        induction hsk : (s : (modPowTower p A).Product) k using Submodule.Quotient.induction_on with
        | H a =>
          rw [hsk] at hfe; exact (Submodule.Quotient.eq _).2 (pPowSubmodule_le_of_finite p A k
            ((Submodule.Quotient.eq _).1 ((Quotient.out_eq se).trans hfe.symm)))
    right_inv := fun x ↦ by induction x using Submodule.Quotient.induction_on with | H _ => rfl
    map_add' := fun _ _ ↦ rfl }

/-- For any finite abelian group `A`, `lim_k (A ⧸ p^k A) ≃+ A[p^∞]`. -/
def modPowLimEquivPPowerTorsionOfFinite (p : ℕ) [Fact p.Prime] (A : Type u) [AddCommGroup A]
    [Finite A] : (modPowTower p A).lim ≃+ pPowerTorsion p ℤ A := by
  let _ : Fintype A := Fintype.ofFinite A
  set e := (Fintype.card A).factorization p; set q := Fintype.card A / p ^ e
  obtain ⟨hdecomp, hcop⟩ := finite_card_pFactor p A
  have hgcd := Nat.gcd_eq_gcd_ab (p ^ e) q
  rw [(hcop.pow_left e).gcd_eq_one, Nat.cast_one] at hgcd
  let u := Nat.gcdA (p ^ e) q; let v := Nat.gcdB (p ^ e) q
  have hkill (a : A) : ((q : ℤ) * v) • (p ^ e • a) = 0 := by
    rw [mul_comm, mul_smul, natCast_zsmul, ← mul_smul, mul_comm q, hdecomp,
      addOrderOf_dvd_iff_nsmul_eq_zero.1 (addOrderOf_dvd_card (x := a)), smul_zero]
  let fromQ : (A ⧸ pPowSubmodule p A e) →ₗ[ℤ] pPowerTorsion p ℤ A :=
    Submodule.liftQ (pPowSubmodule p A e) (AddMonoidHom.toIntLinearMap
      ⟨⟨fun a ↦ ⟨((q : ℤ) * v) • a, mem_pPowerTorsion_iff.2 ⟨e, by rw [smul_comm]; exact hkill a⟩⟩,
        Subtype.ext (smul_zero _)⟩, fun _ _ ↦ Subtype.ext (smul_add _ _ _)⟩) fun a ha ↦ by
      rw [LinearMap.mem_ker]; obtain ⟨b, rfl⟩ := (mem_pPowSubmodule_iff p e a).1 ha
      exact Subtype.ext (hkill b)
  refine (modPowLimEquivLevelOfFinite p A).trans (AddEquiv.symm
    (AddEquiv.ofBijective (⟨⟨fun x ↦ Submodule.Quotient.mk x.1, rfl⟩, fun _ _ ↦ rfl⟩ :
      pPowerTorsion p ℤ A →+ A ⧸ pPowSubmodule p A e)
      (Function.bijective_iff_has_inverse.2 ⟨fromQ, ?_, ?_⟩)))
  · intro x; apply Subtype.ext; change ((q : ℤ) * v) • x.1 = x.1
    obtain ⟨r, hr⟩ := mem_pPowerTorsion_iff.1 x.2
    have hpe : p ^ e • x.1 = 0 := by
      have hd := Nat.dvd_gcd (addOrderOf_dvd_iff_nsmul_eq_zero.2 hr) (addOrderOf_dvd_card (x :=
        x.1))
      rw [← hdecomp, Nat.gcd_comm, (hcop.pow_left r).symm.gcd_mul_right_cancel (p ^ e),
        Nat.gcd_comm] at hd
      exact addOrderOf_dvd_iff_nsmul_eq_zero.1 (hd.trans (Nat.gcd_dvd_right _ _))
    have h1 := congrArg (fun z : ℤ ↦ z • x.1) hgcd
    rw [one_smul, add_smul, mul_comm ((p ^ e : ℕ) : ℤ), mul_smul, natCast_zsmul, hpe,
      smul_zero, zero_add] at h1; exact h1.symm
  · intro y; induction y using Submodule.Quotient.induction_on with
    | H a =>
      change Submodule.Quotient.mk (((q : ℤ) * v) • a) = (Submodule.Quotient.mk a : A ⧸ _)
      rw [Submodule.Quotient.eq, mem_pPowSubmodule_iff]; refine ⟨(-u) • a, ?_⟩
      have h1 : a = (((p ^ e : ℕ) : ℤ) * u) • a + ((q : ℤ) * v) • a := by
        simpa only [one_smul, add_smul] using congrArg (fun z : ℤ ↦ z • a) hgcd
      calc p ^ e • ((-u) • a) = -((((p ^ e : ℕ) : ℤ) * u) • a) := by
            rw [← natCast_zsmul, smul_smul, mul_neg, neg_smul]
        _ = ((q : ℤ) * v) • a - a := by rw [eq_sub_of_add_eq h1.symm, neg_sub]

private def finitePadicTensorEquivModPowLim (p : ℕ) [Fact p.Prime] (A : Type u) [AddCommGroup A]
    [Finite A] : A ⊗[ℤ] ℤ_[p] ≃+ (modPowTower p A).lim := by
  let _ : Fintype A := Fintype.ofFinite A
  set e := (Fintype.card A).factorization p; set q := Fintype.card A / p ^ e
  obtain ⟨hdecomp, hcop⟩ := finite_card_pFactor p A
  have huq : IsUnit (q : ℤ_[p]) := PadicInt.isUnit_natCast_of_coprime hcop
  let uq := huq.unit
  have hqInv : (q : ℤ_[p]) * (uq⁻¹ : ℤ_[p]ˣ) = 1 := by rw [← huq.unit_spec, Units.mul_inv]
  have hpe_zero (a : A) (x : ℤ_[p]) : (p ^ e • a) ⊗ₜ[ℤ] x = 0 := by
    calc (p ^ e • a) ⊗ₜ[ℤ] x
        = (p ^ e • a) ⊗ₜ[ℤ] ((q : ℤ_[p]) * ((uq⁻¹ : ℤ_[p]ˣ) * x)) := by
          rw [← mul_assoc, hqInv, one_mul]
      _ = (q • (p ^ e • a)) ⊗ₜ[ℤ] ((uq⁻¹ : ℤ_[p]ˣ) * x) := by
          rw [← nsmul_eq_mul, ← natCast_zsmul, ← TensorProduct.smul_tmul, natCast_zsmul]
      _ = 0 := by rw [← mul_smul, mul_comm q, hdecomp,
          addOrderOf_dvd_iff_nsmul_eq_zero.1 (addOrderOf_dvd_card (x := a)),
          TensorProduct.zero_tmul]
  let f : A ⊗[ℤ] ℤ_[p] →ₗ[ℤ] (A ⧸ pPowSubmodule p A e) := TensorProduct.lift
    { toFun := fun a ↦
        { toFun := fun x ↦ ((PadicInt.toZModPow e x).val : ℤ) • Submodule.Quotient.mk a
          map_add' := fun x y ↦ by
            have := neZero_prime_pow_padic p e; rw [← add_smul]
            exact zsmul_mk_modPow_eq_of_zmod_eq p e (by
              rw [Int.cast_add, Int.cast_natCast, Int.cast_natCast, Int.cast_natCast,
                ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, map_add]) a
          map_smul' := fun r x ↦ by
            have := neZero_prime_pow_padic p e; simp only [RingHom.id_apply, smul_smul]
            exact zsmul_mk_modPow_eq_of_zmod_eq p e (by
              rw [Int.cast_mul, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val,
                ZMod.natCast_zmod_val, map_zsmul, zsmul_eq_mul]) a }
      map_add' := fun a b ↦ LinearMap.ext fun x ↦ by
        change ((PadicInt.toZModPow e x).val : ℤ) •
            (Submodule.Quotient.mk (a + b) : A ⧸ pPowSubmodule p A e) = _
        rw [Submodule.Quotient.mk_add, smul_add]; rfl
      map_smul' := fun r a ↦ LinearMap.ext fun x ↦ by
        change ((PadicInt.toZModPow e x).val : ℤ) •
            (Submodule.Quotient.mk (r • a) : A ⧸ pPowSubmodule p A e) = _
        rw [Submodule.Quotient.mk_smul, smul_comm]; rfl }
  let g : (A ⧸ pPowSubmodule p A e) →ₗ[ℤ] A ⊗[ℤ] ℤ_[p] :=
    Submodule.liftQ (pPowSubmodule p A e)
      { toFun := fun a ↦ a ⊗ₜ[ℤ] (1 : ℤ_[p]), map_add' := fun _ _ ↦ TensorProduct.add_tmul _ _ _
        map_smul' := fun _ _ ↦ TensorProduct.smul_tmul' _ _ _ } fun a ha ↦ by
      rw [LinearMap.mem_ker]; obtain ⟨b, rfl⟩ :=
        (mem_pPowSubmodule_iff p e a).1 ha; exact hpe_zero b 1
  refine (AddEquiv.ofBijective f.toAddMonoidHom
    (Function.bijective_iff_has_inverse.2 ⟨g, fun t ↦ ?_, fun y ↦ ?_⟩)).trans
    (modPowLimEquivLevelOfFinite p A).symm
  · induction t using TensorProduct.inductionOn with
    | tmul a x =>
      obtain ⟨r, hx⟩ := padicInt_eq_toZModPow_add p e x
      have hr0 : a ⊗ₜ[ℤ] ((p : ℤ_[p]) ^ e * r) = 0 := by
        rw [show (p : ℤ_[p]) ^ e * r = ((p ^ e : ℕ) : ℤ) • r by
            rw [zsmul_eq_mul, Int.cast_natCast, Nat.cast_pow],
          ← TensorProduct.smul_tmul, natCast_zsmul, hpe_zero]
      change (((PadicInt.toZModPow e x).val : ℤ) • a) ⊗ₜ[ℤ] (1 : ℤ_[p]) = a ⊗ₜ[ℤ] x
      conv_rhs => rw [hx]
      rw [TensorProduct.tmul_add, hr0, add_zero, TensorProduct.smul_tmul, zsmul_eq_mul, mul_one,
        Int.cast_natCast]
    | add _ _ hx hy => rw [map_add, map_add, hx, hy]
  · induction y using Submodule.Quotient.induction_on with
    | H a =>
      have := neZero_prime_pow_padic p e
      change ((PadicInt.toZModPow e (1 : ℤ_[p])).val : ℤ) •
          (Submodule.Quotient.mk a : A ⧸ pPowSubmodule p A e) = Submodule.Quotient.mk a
      exact (zsmul_mk_modPow_eq_of_zmod_eq p e
        (by rw [Int.cast_natCast, ZMod.natCast_zmod_val, map_one, Int.cast_one]) a).trans
        (one_smul _ _)

private def padicIntEquivModPowLimInt (p : ℕ) [Fact p.Prime] : ℤ_[p] ≃+ (modPowTower p ℤ).lim :=
  let qEquiv (k : ℕ) : (ℤ ⧸ pPowSubmodule p ℤ k) ≃+ ZMod (p ^ k) :=
    AddEquiv.ofBijective (Submodule.liftQ (pPowSubmodule p ℤ k)
      (Int.castAddHom (ZMod (p ^ k))).toIntLinearMap fun m hm ↦ by
        rw [LinearMap.mem_ker]; obtain ⟨y, rfl⟩ := (mem_pPowSubmodule_iff p k m).1 hm
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 ⟨y, by rw [nsmul_eq_mul]⟩).toAddMonoidHom
      ⟨fun x y h ↦ by
        induction x using Submodule.Quotient.induction_on with
        | H a => induction y using Submodule.Quotient.induction_on with
          | H b =>
            rw [Submodule.Quotient.eq, mem_pPowSubmodule_iff]
            obtain ⟨c, hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (a - b) (p ^ k)).1
              (by rw [Int.cast_sub, sub_eq_zero]; exact h)
            exact ⟨c, by rw [← natCast_zsmul, zsmul_eq_mul]; exact hc.symm⟩,
        fun r ↦ ⟨Submodule.Quotient.mk (r.val : ℤ), by
          have := neZero_prime_pow_padic p k; change ((r.val : ℤ) : ZMod (p ^ k)) = r
          rw [Int.cast_natCast, ZMod.natCast_zmod_val]⟩⟩
  let limEquiv : (modPowTower p ℤ).lim ≃+ (zModPowTower p).lim :=
    { toFun := fun s ↦ ⟨fun k ↦ qEquiv k ((s : _).1 k), (zModPowTower p).mem_lim.2 fun k ↦ by
        rw [zModPowTower_transition_apply, ← (modPowTower p ℤ).transition_coe_lim_succ s k,
          modPowTower_transition]
        induction (s : (modPowTower p ℤ).Product) (k + 1) using Submodule.Quotient.induction_on with
        | H m =>
          change ZMod.castHom _ (ZMod (p ^ k)) (m : ZMod (p ^ (k + 1))) = (m : ZMod (p ^ k))
          exact map_intCast _ m⟩
      invFun := fun t ↦ ⟨fun k ↦ (qEquiv k).symm ((t : _).1 k),
        (modPowTower p ℤ).mem_lim.2 fun k ↦ by
          apply (qEquiv k).injective
          let tk : ZMod (p ^ k) := (t : (zModPowTower p).Product) k
          let tk1 : ZMod (p ^ (k + 1)) := (t : (zModPowTower p).Product) (k + 1)
          change qEquiv k ((modPowTower p ℤ).transition k ((qEquiv (k + 1)).symm tk1)) =
            qEquiv k ((qEquiv k).symm tk)
          rw [modPowTower_transition, AddEquiv.apply_symm_apply]
          have ht : ZMod.castHom (pow_dvd_pow p (Nat.le_succ k)) (ZMod (p ^ k)) tk1 = tk := by
            have h := (zModPowTower p).transition_coe_lim_succ t k
            change (zModPowTower p).transition k tk1 = tk at h
            rwa [zModPowTower_transition_apply] at h
          induction hq : (qEquiv (k + 1)).symm tk1 using Submodule.Quotient.induction_on with
          | H m =>
            have hm : (m : ZMod (p ^ (k + 1))) = tk1 := by
              have := congrArg (qEquiv (k + 1)) hq
              rw [AddEquiv.apply_symm_apply] at this; exact this.symm
            rw [← ht, ← hm]
            change (m : ZMod (p ^ k)) = ZMod.castHom _ (ZMod (p ^ k)) (m : ZMod (p ^ (k + 1)))
            exact (map_intCast _ m).symm⟩
      left_inv := fun _ ↦ Subtype.ext <| funext fun _ ↦ (qEquiv _).symm_apply_apply _
      right_inv := fun _ ↦ Subtype.ext <| funext fun _ ↦ (qEquiv _).apply_symm_apply _
      map_add' := fun _ _ ↦ Subtype.ext <| funext fun _ ↦ map_add (qEquiv _) _ _ }
  (limZModPowTowerEquiv p).symm.trans limEquiv.symm

private def modPowLimMap (p : ℕ) {M : Type u} {N : Type*} [AddCommGroup M] [AddCommGroup N]
    (f : M →ₗ[ℤ] N) : (modPowTower p M).lim →+ (modPowTower p N).lim :=
  let qf (k : ℕ) : (M ⧸ pPowSubmodule p M k) →ₗ[ℤ] (N ⧸ pPowSubmodule p N k) :=
    Submodule.mapQ _ _ f fun x hx ↦
      let ⟨y, hy⟩ := (mem_pPowSubmodule_iff p k x).1 hx
      (mem_pPowSubmodule_iff p k _).2 ⟨f y, by rw [← map_nsmul, hy]⟩
  { toFun := fun s ↦ ⟨fun k ↦ qf k ((s : _).1 k), (modPowTower p N).mem_lim.2 fun k ↦ by
      rw [modPowTower_transition, ← (modPowTower p M).transition_coe_lim_succ s k,
        modPowTower_transition]
      induction (s : (modPowTower p M).Product) (k + 1) using Submodule.Quotient.induction_on with
      | H _ => rfl⟩
    map_zero' := Subtype.ext <| funext fun k ↦ map_zero (qf k)
    map_add' := fun _ _ ↦ Subtype.ext <| funext fun k ↦ map_add (qf k) _ _ }

private lemma modPowLimMap_comp (p : ℕ) {M N P : Type*} [AddCommGroup M] [AddCommGroup N]
    [AddCommGroup P] (g : N →ₗ[ℤ] P) (f : M →ₗ[ℤ] N) (s : (modPowTower p M).lim) :
    modPowLimMap p g (modPowLimMap p f s) = modPowLimMap p (g ∘ₗ f) s :=
  Subtype.ext <| funext fun k ↦ by
    let sk : M ⧸ pPowSubmodule p M k := (s : (modPowTower p M).Product) k
    induction hsk : sk using Submodule.Quotient.induction_on with
    | H m =>
      change Submodule.mapQ _ _ g _ (Submodule.mapQ _ _ f _ sk) = Submodule.mapQ _ _ (g ∘ₗ f) _ sk
      rw [hsk]; rfl

private lemma modPowLimMap_id (p : ℕ) {M : Type*} [AddCommGroup M] (s : (modPowTower p M).lim) :
    modPowLimMap p LinearMap.id s = s :=
  Subtype.ext <| funext fun k ↦ by
    let sk : M ⧸ pPowSubmodule p M k := (s : (modPowTower p M).Product) k
    induction hsk : sk using Submodule.Quotient.induction_on with
    | H m => change Submodule.mapQ _ _ LinearMap.id _ sk = sk; rw [hsk]; rfl

private lemma modPowLimMap_zero (p : ℕ) {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    (s : (modPowTower p M).lim) : modPowLimMap p (0 : M →ₗ[ℤ] N) s = 0 :=
  Subtype.ext <| funext fun k ↦ by
    let sk : M ⧸ pPowSubmodule p M k := (s : (modPowTower p M).Product) k
    induction hsk : sk using Submodule.Quotient.induction_on with
    | H m => change Submodule.mapQ _ _ (0 : M →ₗ[ℤ] N) _ sk = 0; rw [hsk]; rfl

private lemma modPowLimMap_add (p : ℕ) {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    (f g : M →ₗ[ℤ] N) (s : (modPowTower p M).lim) :
    modPowLimMap p (f + g) s = modPowLimMap p f s + modPowLimMap p g s :=
  Subtype.ext <| funext fun k ↦ by
    let sk : M ⧸ pPowSubmodule p M k := (s : (modPowTower p M).Product) k
    induction hsk : sk using Submodule.Quotient.induction_on with
    | H m =>
      change Submodule.mapQ (pPowSubmodule p M k) (pPowSubmodule p N k) (f + g) _ sk =
        Submodule.mapQ (pPowSubmodule p M k) (pPowSubmodule p N k) f _ sk +
        Submodule.mapQ (pPowSubmodule p M k) (pPowSubmodule p N k) g _ sk
      rw [hsk]; rfl

private def modPowLimCongr (p : ℕ) {M : Type u} {N : Type*} [AddCommGroup M] [AddCommGroup N]
    (e : M ≃+ N) : (modPowTower p M).lim ≃+ (modPowTower p N).lim where
  toFun := modPowLimMap p e.toIntLinearEquiv.toLinearMap
  invFun := modPowLimMap p e.toIntLinearEquiv.symm.toLinearMap
  left_inv s := by rw [modPowLimMap_comp, LinearEquiv.symm_comp, modPowLimMap_id]
  right_inv t := by rw [modPowLimMap_comp, LinearEquiv.comp_symm, modPowLimMap_id]
  map_add' := map_add _

private def modPowLimProd (p : ℕ) (M N : Type) [AddCommGroup M] [AddCommGroup N] :
    (modPowTower p (M × N)).lim ≃+ (modPowTower p M).lim × (modPowTower p N).lim where
  toFun s := (modPowLimMap p (LinearMap.fst ℤ M N) s, modPowLimMap p (LinearMap.snd ℤ M N) s)
  invFun q := modPowLimMap p (LinearMap.inl ℤ M N) q.1 + modPowLimMap p (LinearMap.inr ℤ M N) q.2
  left_inv s := by
    dsimp only
    rw [modPowLimMap_comp, modPowLimMap_comp, ← modPowLimMap_add,
      show LinearMap.inl ℤ M N ∘ₗ LinearMap.fst ℤ M N +
          LinearMap.inr ℤ M N ∘ₗ LinearMap.snd ℤ M N = LinearMap.id from
        LinearMap.ext fun ⟨_, _⟩ ↦ Prod.ext (add_zero _) (zero_add _), modPowLimMap_id]
  right_inv q := Prod.ext
    (by dsimp only; rw [map_add, modPowLimMap_comp, modPowLimMap_comp, LinearMap.fst_comp_inl,
      LinearMap.fst_comp_inr, modPowLimMap_id, modPowLimMap_zero, add_zero])
    (by dsimp only; rw [map_add, modPowLimMap_comp, modPowLimMap_comp, LinearMap.snd_comp_inl,
      LinearMap.snd_comp_inr, modPowLimMap_zero, modPowLimMap_id, zero_add])
  map_add' _ _ := Prod.ext (map_add _ _ _) (map_add _ _ _)

private def finFinsuppPadicTensorEquivLim (p : ℕ) [Fact p.Prime] :
    ∀ n : ℕ, (Fin n →₀ ℤ) ⊗[ℤ] ℤ_[p] ≃+ (modPowTower p (Fin n →₀ ℤ)).lim
  | 0 =>
    { toFun := fun _ ↦ 0, invFun := fun _ ↦ 0, left_inv := fun _ ↦ Subsingleton.elim _ _
      right_inv := fun s ↦ Subtype.ext <| funext fun k ↦ by
        induction (s : (modPowTower p (Fin 0 →₀ ℤ)).Product) k using
          Submodule.Quotient.induction_on with
        | H v => exact congrArg Submodule.Quotient.mk (Subsingleton.elim 0 v)
      map_add' := fun _ _ ↦ (add_zero 0).symm }
  | n + 1 =>
    let e : (Fin (n + 1) →₀ ℤ) ≃+ ℤ × (Fin n →₀ ℤ) :=
      ((Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin (n + 1))).toAddEquiv.trans
        { toFun := fun f ↦ (f 0, fun i ↦ f i.succ), invFun := fun q ↦ Fin.cons q.1 q.2
          left_inv := fun _ ↦ funext (Fin.cases rfl fun _ ↦ rfl)
          right_inv := fun ⟨_, _⟩ ↦ rfl, map_add' := fun _ _ ↦ rfl }).trans
        ((AddEquiv.refl ℤ).prodCongr (Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin n)).toAddEquiv.symm)
    (((LinearEquiv.rTensor ℤ_[p] e.toIntLinearEquiv).toAddEquiv.trans
      (TensorProduct.prodLeft ℤ ℤ ℤ (Fin n →₀ ℤ) ℤ_[p]).toAddEquiv).trans
      (((TensorProduct.lid ℤ ℤ_[p]).toAddEquiv.trans (padicIntEquivModPowLimInt p)).prodCongr
        (finFinsuppPadicTensorEquivLim p n))).trans
      ((modPowLimProd p ℤ (Fin n →₀ ℤ)).symm.trans (modPowLimCongr p e).symm)

/-- **Finitely generated `p`-adic completion isomorphism**:
`M ⊗[ℤ] ℤ_[p] ≃+ lim_k (M ⧸ p^k M)`. -/
def fgPadicTensorEquivLim (p : ℕ) [Fact p.Prime] (M : Type u) [AddCommGroup M]
    [Module.Finite ℤ M] : M ⊗[ℤ] ℤ_[p] ≃+ (modPowTower p M).lim :=
  have : AddGroup.FG M := Module.Finite.iff_addGroup_fg.1 inferInstance
  let h := AddCommGroup.equiv_free_prod_directSum_zmod (G := M)
  let n := Classical.choose h; let ι := Classical.choose (Classical.choose_spec h)
  let _ : Fintype ι := Classical.choose (Classical.choose_spec (Classical.choose_spec h))
  let q := Classical.choose (Classical.choose_spec
    (Classical.choose_spec (Classical.choose_spec h)))
  let hq := Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (Classical.choose_spec h))))
  let e := Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (Classical.choose_spec (Classical.choose_spec h)))))
  let iso : M ≃+ (Fin n →₀ ℤ) × ⨁ i : ι, ZMod (q i ^ e i) :=
    Classical.choice (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
      (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h))))))
  have (i : ι) : NeZero (q i ^ e i) := ⟨pow_ne_zero _ (hq i).ne_zero⟩
  have : Finite (⨁ i : ι, ZMod (q i ^ e i)) :=
    Finite.of_equiv (∀ i : ι, ZMod (q i ^ e i))
      (DirectSum.linearEquivFunOnFintype ℤ _ _).symm.toEquiv
  (((LinearEquiv.rTensor ℤ_[p] iso.toIntLinearEquiv).toAddEquiv.trans
    (TensorProduct.prodLeft ℤ ℤ (Fin n →₀ ℤ) (⨁ i : ι, ZMod (q i ^ e i)) ℤ_[p]).toAddEquiv).trans
    ((finFinsuppPadicTensorEquivLim p n).prodCongr (finitePadicTensorEquivModPowLim p _))).trans
    ((modPowLimProd p (Fin n →₀ ℤ) _).symm.trans (modPowLimCongr p iso).symm)

/-- The abelian group tower `(TateModuleLevel p A k)_{k ∈ ℕ}`. -/
@[expose]
def tateModuleTower (p : ℕ) (A : Type u) [AddCommGroup A] : AbTower.{u} :=
  mkAbTower (fun k ↦ TateModuleLevel p A k) (fun k ↦ tateModuleTransition p A k)

@[simp]
theorem tateModuleTower_transition (p : ℕ) (A : Type u) [AddCommGroup A] (k : ℕ) :
    (tateModuleTower p A).transition k = (tateModuleTransition p A k).toIntLinearMap :=
  mkAbTower_transition _ _ k

private def tateLimToTate {p : ℕ} {A : Type u} [AddCommGroup A]
    (s : (tateModuleTower p A).lim) : TauCeti.TateModule p A :=
  TateModule.mk (fun k ↦ (s : (tateModuleTower p A).Product) k) fun k ↦ by
    have h := (tateModuleTower p A).transition_coe_lim_succ s k
    rwa [tateModuleTower_transition] at h

private lemma proj_tateLimToTate {p : ℕ} {A : Type u} [AddCommGroup A]
    (s : (tateModuleTower p A).lim) (k : ℕ) :
    TateModule.proj k (tateLimToTate s) = (s : (tateModuleTower p A).Product) k :=
  TateModule.proj_mk _ _ k

/-- Canonical additive equivalence `(tateModuleTower p A).lim ≃+ TauCeti.TateModule p A`. -/
def tateModuleTowerLimEquiv (p : ℕ) (A : Type u) [AddCommGroup A] :
    (tateModuleTower p A).lim ≃+ TauCeti.TateModule p A where
  toFun := tateLimToTate
  invFun x := ⟨fun k ↦ TateModule.proj k x, (tateModuleTower p A).mem_lim.2 fun k ↦ by
    rw [tateModuleTower_transition]; exact TateModule.proj_succ x k⟩
  left_inv _ := Subtype.ext <| funext fun _ ↦ proj_tateLimToTate _ _
  right_inv _ := TateModule.ext fun _ ↦ proj_tateLimToTate _ _
  map_add' _ _ := TateModule.ext fun _ ↦ by
    rw [map_add, proj_tateLimToTate, proj_tateLimToTate, proj_tateLimToTate]; rfl

/-- Transport a short exact sequence of abelian groups along additive equivalences. -/
theorem shortExact_transport {A A' B B' C C' : Type*}
    [AddCommGroup A] [AddCommGroup A'] [AddCommGroup B] [AddCommGroup B']
    [AddCommGroup C] [AddCommGroup C'] {f : A →+ B} {g : B →+ C}
    (h : Function.Injective f ∧ Function.Exact f g ∧ Function.Surjective g)
    (eA : A' ≃+ A) (eB : B' ≃+ B) (eC : C ≃+ C') :
    ∃ (ι : A' →+ B') (π : B' →+ C'),
      Function.Injective ι ∧ Function.Exact ι π ∧ Function.Surjective π := by
  let ι := eB.symm.toAddMonoidHom.comp (f.comp eA.toAddMonoidHom)
  let π := eC.toAddMonoidHom.comp (g.comp eB.toAddMonoidHom)
  refine ⟨ι, π, eB.symm.injective.comp (h.1.comp eA.injective), fun x ↦ ?_,
    eC.surjective.comp (h.2.2.comp eB.surjective)⟩
  change eC (g (eB x)) = 0 ↔ x ∈ Set.range ι
  rw [AddEquiv.map_eq_zero_iff, h.2.1 (eB x)]
  refine ⟨fun ⟨a, ha⟩ ↦ ⟨eA.symm a, ?_⟩, fun ⟨b, hb⟩ ↦ ⟨eA b, ?_⟩⟩
  · change eB.symm (f (eA (eA.symm a))) = x
    rw [AddEquiv.apply_symm_apply, ha, AddEquiv.symm_apply_apply]
  · rw [← hb]; change _ = eB (eB.symm _); rw [AddEquiv.apply_symm_apply]; rfl

end PaperLib.NumberTheory.JannsenCohomology
