/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Iwasawa.JannsenContinuousTateMilnor.KummerSequences
public import PaperLib.NumberTheory.Iwasawa.JannsenContinuousTateMilnor.TateTwistModules
public import TauCeti.Topology.Algebra.Group.Profinite.ZHat.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import TauCeti.FieldTheory.Finite.SepClosedSubfield
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Basic
import TauCeti.NumberTheory.Padics.PadicIntegers
import TauCeti.NumberTheory.Padics.RingHoms
import TauCeti.Topology.Algebra.Group.Profinite.ZHat.CohomologicalDimension
import TauCeti.Topology.Algebra.Group.Profinite.ZHat.ZMod

/-!
# Continuous Tate-Twist Cohomology over `ℤ̂` and Finite Fields `G_{𝔽_q}`

This module establishes explicit continuous cohomology computations for `p`-adic Tate-twist
modules `ℤ_p(i)` over the profinite completion `TauCeti.zHat` (`ℤ̂`) and over the absolute
Galois group `AbsoluteGaloisGroup K` of any finite field `K` with `p ∤ |K|`, all proved
unconditionally under standard Lean axioms:

- **Profinite `ℤ̂` cohomology**: for any unit `u : ℤ_[p]ˣ` with `u ^ i ≠ 1`,
  - `H¹_cont(ℤ̂, ℤ_p(i)) ≃+ lim_n H¹_cont(ℤ̂, (ℤ / p^n ℤ)(i))` via Jannsen's Milnor exact
    sequence (`lim¹ H⁰ = 0`);
  - `H¹_cont(ℤ̂, ℤ_p(i)) ≃+ ℤ_[p] ⧸ Ideal.span {(u^i : ℤ_[p]) - 1}`;
  - `H²_cont(ℤ̂, ℤ_p(i)) = 0` via Jannsen's Milnor exact sequence (`lim¹ H¹ = 0` and
    levelwise `H² = 0`).
- **Finite-field Galois cohomology**: via the canonical continuous isomorphism
  `finiteFieldAbsoluteGaloisEquivZHat : AbsoluteGaloisGroup K ≃ₜ* zHat` sending Frobenius to
  `zHat.gen`, we obtain for `q = |K|` with `p ∤ q` and `i ≠ 0`:
  - `H¹_cont(G_K, ℤ_p(i)) ≃+ lim_n H¹_cont(G_K, (ℤ / p^n ℤ)(i))`;
  - `H¹_cont(G_K, ℤ_p(i)) ≃+ ℤ_[p] ⧸ Ideal.span {(q^i : ℤ_[p]) - 1}`;
  - `H²_cont(G_K, ℤ_p(i)) = 0` for all `i : ℤ`.
- **Concrete instantiated witnesses**: explicit evaluations over `K = ZMod 5` (`𝔽_5`) at `p = 3`
  for twists `i = 1` (`H¹ = 0`) and `i = 2` (`|H¹| = 3`, `H² = 0`).

## Main definitions

- `PaperLib.NumberTheory.JannsenCohomology.zHatChar`
- `PaperLib.NumberTheory.JannsenCohomology.padicIntUnitOfNotDvd`
- `PaperLib.NumberTheory.JannsenCohomology.contCohomologyOneZHatEquivLim`
- `PaperLib.NumberTheory.JannsenCohomology.contCohomologyOneZHatEquivQuot`
- `PaperLib.NumberTheory.JannsenCohomology.finiteFieldFrobenius`
- `PaperLib.NumberTheory.JannsenCohomology.finiteFieldAbsoluteGaloisEquivZHat`
- `PaperLib.NumberTheory.JannsenCohomology.finiteFieldCyclotomicChar`
- `PaperLib.NumberTheory.JannsenCohomology.contCohomologyOneFiniteFieldEquivLim`
- `PaperLib.NumberTheory.JannsenCohomology.contCohomologyOneFiniteFieldEquivQuot`

## Main results

- `PaperLib.NumberTheory.JannsenCohomology.subsingleton_contCohomologyTwo_zHat_tateTwistPadicInt`
- `subsingleton_contCohomologyTwo_finiteField_tateTwistPadicInt` (in
  `PaperLib.NumberTheory.JannsenCohomology`)
- `PaperLib.NumberTheory.JannsenCohomology.finiteField_zmodFive_h1_padicThree_one_subsingleton`
- `PaperLib.NumberTheory.JannsenCohomology.finiteField_zmodFive_h1_padicThree_two_card`
- `PaperLib.NumberTheory.JannsenCohomology.finiteField_zmodFive_h2_padicThree_subsingleton`

## References

* U. Jannsen, *Continuous étale cohomology*, Math. Ann. **280** (1988), 207–245.
* J.-P. Serre, *Galois Cohomology*, Chapter I.
* J. Neukirch, A. Schmidt, and K. Wingberg, *Cohomology of Number Fields*, Chapters I–II.
-/

public section

noncomputable section

namespace PaperLib.NumberTheory.JannsenCohomology

open CategoryTheory Opposite TauCeti

/-! ## Section 1: Continuous Cohomology of Tate Twists over `ℤ̂` and Finite Fields `G_{𝔽_q}` -/

section ZHatAndFiniteField

/-- The difference endomorphism `m ↦ zHat.gen • m - m` of a `zHat`-module `M`. -/
private def zHatDiff (M : Type*) [AddCommGroup M] [DistribMulAction zHat.{0} M] : M →+ M where
  toFun m := zHat.gen • m - m
  map_zero' := by simp
  map_add' a b := by simp only [smul_add]; abel

private abbrev ZHatCoinvariants (M : Type*) [AddCommGroup M] [DistribMulAction zHat.{0} M] :
    Type _ :=
  M ⧸ (zHatDiff M).range

private def zHatEvalH1Hom (M : Type*) [AddCommGroup M] [TopologicalSpace M]
    [IsTopologicalAddGroup M] [DistribMulAction zHat.{0} M] [ContinuousSMul zHat.{0} M] :
    ContCohomology.H1 zHat.{0} M →+ ZHatCoinvariants M :=
  QuotientAddGroup.lift
    ((ContCohomology.B1 zHat.{0} M).addSubgroupOf (ContCohomology.Z1 zHat.{0} M))
    ((QuotientAddGroup.mk' (zHatDiff M).range).comp
      ((Pi.evalAddMonoidHom (fun _ : zHat.{0} ↦ M) zHat.gen).comp
        (ContCohomology.Z1 zHat.{0} M).subtype))
    fun c hc ↦ by
      rw [AddSubgroup.mem_addSubgroupOf, ContCohomology.mem_B1_iff] at hc
      obtain ⟨m, hm⟩ := hc
      rw [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply,
        QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
      exact ⟨m, hm zHat.gen⟩

private lemma zHatEvalH1Hom_mk (M : Type*) [AddCommGroup M] [TopologicalSpace M]
    [IsTopologicalAddGroup M] [DistribMulAction zHat.{0} M] [ContinuousSMul zHat.{0} M]
    (c : ContCohomology.Z1 zHat.{0} M) :
    zHatEvalH1Hom M (c : ContCohomology.H1 zHat.{0} M) =
      QuotientAddGroup.mk ((c : zHat.{0} → M) zHat.gen) := rfl

private lemma zHatEvalH1Hom_injective (M : Type*) [AddCommGroup M] [TopologicalSpace M]
    [IsTopologicalAddGroup M] [T2Space M] [DistribMulAction zHat.{0} M]
    [ContinuousSMul zHat.{0} M] : Function.Injective (zHatEvalH1Hom M) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  induction x using QuotientAddGroup.induction_on with
  | H c =>
    rw [zHatEvalH1Hom_mk, QuotientAddGroup.eq_zero_iff] at hx
    obtain ⟨m, hm⟩ := hx
    rw [ContCohomology.H1pi_eq_zero_iff, ContCohomology.mem_B1_iff]
    refine ⟨m, fun g ↦ ?_⟩
    have ⟨hc_cont, hc_cocyc⟩ := (ContCohomology.mem_Z1_iff).1 c.2
    let d : zHat.{0} → M := fun h ↦ (c : zHat.{0} → M) h - (h • m - m)
    have hd_cont : Continuous d :=
      hc_cont.sub ((continuous_id.smul continuous_const).sub continuous_const)
    have hd_cocyc (a b : zHat.{0}) : d (a * b) = a • d b + d a := by
      have hc_mul : (c : zHat.{0} → M) (a * b) = a • (c : zHat.{0} → M) b + (c : zHat.{0} → M) a :=
        hc_cocyc a b
      dsimp only [d]
      rw [hc_mul, mul_smul, smul_sub, smul_sub]
      abel
    have hd_one : d 1 = 0 := by
      have h1 := hd_cocyc 1 1
      rw [mul_one, one_smul] at h1
      simpa using h1.symm
    have hd_gen : d zHat.gen = 0 := sub_eq_zero.2 hm.symm
    have hd_inv_gen : d (zHat.gen⁻¹) = 0 := by
      have h1 := hd_cocyc zHat.gen zHat.gen⁻¹
      rw [mul_inv_cancel, hd_one, hd_gen, add_zero] at h1
      have h2 := congrArg (fun z : M ↦ zHat.gen⁻¹ • z) h1.symm
      rwa [inv_smul_smul, smul_zero] at h2
    have hd_zpow (n : ℤ) : d (zHat.gen ^ n) = 0 := by
      induction n using Int.induction_on with
      | zero => rw [zpow_zero]; exact hd_one
      | succ k ih => rw [zpow_add, zpow_one, hd_cocyc, hd_gen, smul_zero, zero_add, ih]
      | pred k ih =>
        rw [zpow_sub, zpow_one, hd_cocyc, hd_inv_gen, smul_zero, zero_add, ih]
    have hd_eq : d = fun _ ↦ (0 : M) :=
      zHat.denseRange_ofInt.equalizer hd_cont continuous_const (funext fun z ↦ by
        obtain ⟨n, rfl⟩ : ∃ n : ℤ, Multiplicative.ofAdd n = z := ⟨z.toAdd, rfl⟩
        dsimp only [Function.comp_apply]
        rw [zHat.ofInt_ofAdd]
        exact hd_zpow n)
    exact (sub_eq_zero.1 (congrFun hd_eq g)).symm

private lemma zHatEvalH1Hom_surjective_of_finite (M : Type*) [AddCommGroup M] [Finite M]
    [TopologicalSpace M] [DiscreteTopology M] [DistribMulAction zHat.{0} M]
    [ContinuousSMul zHat.{0} M] : Function.Surjective (zHatEvalH1Hom M) := by
  intro q
  induction q using QuotientAddGroup.induction_on with
  | H m =>
    have hstab_open : IsOpen ({g : zHat.{0} | ∀ x : M, g • x = x}) := by
      rw [show {g : zHat.{0} | ∀ x : M, g • x = x} = ⋂ x : M, {g : zHat.{0} | g • x = x} from
        Set.ext fun _ ↦ ⟨fun h ↦ Set.mem_iInter.2 h, fun h ↦ Set.mem_iInter.1 h⟩]
      exact isOpen_iInter_of_finite fun x ↦
        (isOpen_discrete ({x} : Set M)).preimage (continuous_id.smul continuous_const)
    let K : OpenNormalSubgroup zHat.{0} :=
      { carrier := {g : zHat.{0} | ∀ x : M, g • x = x}
        one_mem' := fun x ↦ one_smul _ x
        mul_mem' := fun ha hb x ↦ by rw [mul_smul, hb x, ha x]
        inv_mem' := fun {a} ha x ↦ by
          simpa only [inv_smul_smul] using congrArg (fun y ↦ a⁻¹ • y) (ha x).symm
        isOpen' := hstab_open
        isNormal' := ⟨fun _ hh g x ↦ by rw [mul_smul, mul_smul, hh (g⁻¹ • x), smul_inv_smul]⟩ }
    obtain ⟨d, ψ, hψ⟩ := zHat.exists_monoidHom_mk_eq_toZMod K
    have hK_mod : ∀ g : zHat.{0}, g ∈ zHat.modSubgroup d → g ∈ K.toSubgroup := fun g hg ↦ by
      have h0 : zHat.toZMod d (Additive.ofMul g) = 0 := (zHat.mem_modSubgroup d g).1 hg
      have hq1 : (g : zHat.{0} ⧸ K.toSubgroup) = 1 := by
        have hψg := hψ (Additive.ofMul g)
        rw [toMul_ofMul, h0] at hψg
        exact hψg.trans (map_one ψ)
      exact (QuotientGroup.eq_one_iff g).1 hq1
    have hd_act : ∀ x : M, (zHat.gen ^ (d : ℕ)) • x = x := fun x ↦
      hK_mod (zHat.gen ^ (d : ℕ)) ((zHat.mem_modSubgroup d _).2 (by
        have : Additive.ofMul (zHat.gen ^ (d : ℕ)) = (d : ℕ) • Additive.ofMul zHat.gen := by
          clear hψ hK_mod
          induction (d : ℕ) with
          | zero => rw [pow_zero, zero_nsmul]; rfl
          | succ k ih => rw [pow_succ, succ_nsmul, ← ih]; rfl
        rw [this, map_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul])) x
    let cM : ℕ+ := ⟨Nat.card M, Nat.card_pos⟩
    let N : ℕ+ := d * cM
    let S (k : ℕ) : M := ∑ j ∈ Finset.range k, (zHat.gen ^ j) • m
    have hS_add (a b : ℕ) : S (a + b) = (zHat.gen ^ a) • S b + S a := by
      dsimp only [S]
      rw [Finset.sum_range_add, Finset.smul_sum, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [pow_add, mul_smul]
    have hS_d_mul (t : ℕ) : S ((d : ℕ) * t) = t • S (d : ℕ) := by
      induction t with
      | zero => simp [S]
      | succ k ih =>
        rw [Nat.mul_succ, hS_add, ih, succ_nsmul, add_comm]
        congr 1
        have hpow : ∀ r : ℕ, (zHat.gen ^ ((d : ℕ) * r)) • S (d : ℕ) = S (d : ℕ) := fun r ↦ by
          induction r with
          | zero => rw [mul_zero, pow_zero, one_smul]
          | succ s ihs => rw [Nat.mul_succ, pow_add, mul_smul, hd_act, ihs]
        exact hpow k
    have hS_N : S (N : ℕ) = 0 := by
      change S ((d : ℕ) * Nat.card M) = 0
      rw [hS_d_mul, card_nsmul_eq_zero']
    have hN_act (x : M) : (zHat.gen ^ (N : ℕ)) • x = x := by
      change (zHat.gen ^ ((d : ℕ) * Nat.card M)) • x = x
      rw [pow_mul]
      clear hS_N hS_d_mul hS_add
      induction Nat.card M with
      | zero => rw [pow_zero, one_smul]
      | succ k ih => rw [pow_succ, mul_smul, hd_act, ih]
    have hS_mod (k : ℕ) : S (k % (N : ℕ)) = S k := by
      have hdiv := (Nat.div_add_mod k (N : ℕ)).symm
      conv_rhs => rw [hdiv, hS_add]
      have hN_mul (t : ℕ) : S ((N : ℕ) * t) = 0 := by
        induction t with
        | zero => simp [S]
        | succ s ih => rw [Nat.mul_succ, hS_add, hS_N, smul_zero, zero_add, ih]
      have hN_pow_act (t : ℕ) (x : M) : (zHat.gen ^ ((N : ℕ) * t)) • x = x := by
        induction t with
        | zero => rw [mul_zero, pow_zero, one_smul]
        | succ s ih => rw [Nat.mul_succ, pow_add, mul_smul, hN_act, ih]
      rw [hN_mul, add_zero, hN_pow_act]
    have hsmul_eq (g : zHat.{0}) (x : M) :
        g • x = (zHat.gen ^ (zHat.toZMod N (Additive.ofMul g)).val) • x := by
      have hdiff : g * (zHat.gen ^ (zHat.toZMod N (Additive.ofMul g)).val)⁻¹ ∈
          zHat.modSubgroup d := by
        rw [zHat.mem_modSubgroup]
        have hNmem : zHat.toZMod N (Additive.ofMul
            (g * (zHat.gen ^ (zHat.toZMod N (Additive.ofMul g)).val)⁻¹)) = 0 := by
          have hpow_zmod (k : ℕ) :
              zHat.toZMod N (Additive.ofMul (zHat.gen ^ k)) = (k : ZMod N) := by
            have : Additive.ofMul (zHat.gen ^ k) = k • Additive.ofMul zHat.gen := by
              clear hψ hK_mod hd_act hS_N hN_act hS_mod
              induction k with
              | zero => rw [pow_zero, zero_nsmul]; rfl
              | succ r ihr => rw [pow_succ, succ_nsmul, ← ihr]; rfl
            rw [this, map_nsmul, nsmul_eq_mul]
            have hgen1 : zHat.toZMod N (Additive.ofMul zHat.gen) = 1 := by
              rw [zHat.toZMod_apply, toMul_ofMul, zHat.lift_gen]; rfl
            rw [hgen1, mul_one]
          rw [ofMul_mul, ofMul_inv, map_add, map_neg, hpow_zmod, ZMod.natCast_zmod_val,
            add_neg_cancel]
        have hdvd : (d : ℕ) ∣ (N : ℕ) := dvd_mul_right (d : ℕ) (cM : ℕ)
        rw [← zHat.cast_toZMod hdvd, hNmem, ZMod.cast_zero]
      have hfix := hK_mod _ hdiff ((zHat.gen ^ (zHat.toZMod N (Additive.ofMul g)).val) • x)
      rwa [mul_smul, inv_smul_smul] at hfix
    let f : zHat.{0} → M := fun g ↦ S (zHat.toZMod N (Additive.ofMul g)).val
    have hf_cont : Continuous f :=
      (continuous_of_discreteTopology (α := ZMod N) (f := fun z : ZMod N ↦ S z.val)).comp
        (zHat.continuous_toZMod (n := N))
    have hf_cocyc (a b : zHat.{0}) : f (a * b) = a • f b + f a := by
      dsimp only [f]
      have hval : (zHat.toZMod N (Additive.ofMul (a * b))).val =
          ((zHat.toZMod N (Additive.ofMul a)).val +
            (zHat.toZMod N (Additive.ofMul b)).val) % (N : ℕ) := by
        change (zHat.toZMod N (Additive.ofMul a + Additive.ofMul b)).val = _
        rw [map_add, ZMod.val_add]
      rw [hval, hS_mod, hS_add, hsmul_eq a]
    let c : ContCohomology.Z1 zHat.{0} M := ⟨f, ContCohomology.mem_Z1_iff.2 ⟨hf_cont, hf_cocyc⟩⟩
    refine ⟨(c : ContCohomology.H1 zHat.{0} M), ?_⟩
    rw [zHatEvalH1Hom_mk]
    change QuotientAddGroup.mk (S (zHat.toZMod N (Additive.ofMul zHat.gen)).val) =
      QuotientAddGroup.mk m
    have hgen1 : zHat.toZMod N (Additive.ofMul zHat.gen) = 1 := by
      rw [zHat.toZMod_apply, toMul_ofMul, zHat.lift_gen]; rfl
    rw [hgen1]
    have h1 : S ((1 : ZMod N).val) = m := by
      have hmod1 : (1 : ZMod N).val = 1 % (N : ℕ) := by
        simpa using ZMod.val_natCast (N : ℕ) 1
      rw [hmod1, hS_mod]
      simp [S]
    rw [h1]

private def zHatEvalH1EquivOfFinite (M : Type*) [AddCommGroup M] [Finite M] [TopologicalSpace M]
    [DiscreteTopology M] [DistribMulAction zHat.{0} M] [ContinuousSMul zHat.{0} M] :
    ContCohomology.H1 zHat.{0} M ≃+ ZHatCoinvariants M :=
  AddEquiv.ofBijective (zHatEvalH1Hom M)
    ⟨zHatEvalH1Hom_injective M, zHatEvalH1Hom_surjective_of_finite M⟩

private lemma zHatEvalH1EquivOfFinite_apply (M : Type*) [AddCommGroup M] [Finite M]
    [TopologicalSpace M] [DiscreteTopology M] [DistribMulAction zHat.{0} M]
    [ContinuousSMul zHat.{0} M] (x : ContCohomology.H1 zHat.{0} M) :
    zHatEvalH1EquivOfFinite M x = zHatEvalH1Hom M x := rfl

/-- Any natural number `q` not divisible by a prime `p` defines a `p`-adic unit in `ℤ_[p]ˣ`. -/
def padicIntUnitOfNotDvd (p : ℕ) [Fact p.Prime] {q : ℕ} (hq : ¬ p ∣ q) : ℤ_[p]ˣ :=
  (PadicInt.isUnit_natCast_iff.2 hq).unit

@[simp]
theorem coe_padicIntUnitOfNotDvd (p : ℕ) [Fact p.Prime] {q : ℕ} (hq : ¬ p ∣ q) :
    ((padicIntUnitOfNotDvd p hq : ℤ_[p]ˣ) : ℤ_[p]) = (q : ℤ_[p]) :=
  IsUnit.unit_spec (PadicInt.isUnit_natCast_iff.2 hq)

private lemma zpow_padicIntUnitOfNotDvd_ne_one (p : ℕ) [Fact p.Prime] {q : ℕ} (hq1 : 1 < q)
    (hq : ¬ p ∣ q) {i : ℤ} (hi : i ≠ 0) : padicIntUnitOfNotDvd p hq ^ i ≠ 1 := by
  intro h1
  have habs : padicIntUnitOfNotDvd p hq ^ i.natAbs = 1 := by
    rcases Int.natAbs_eq i with h | h
    · rwa [h, zpow_natCast] at h1
    · rwa [h, zpow_neg, zpow_natCast, inv_eq_one] at h1
  have hval : ((q : ℤ_[p]) ^ i.natAbs) = 1 := by
    have := congrArg (fun u : ℤ_[p]ˣ ↦ (u : ℤ_[p])) habs
    simpa [coe_padicIntUnitOfNotDvd] using this
  have hnat : q ^ i.natAbs = 1 := by
    exact_mod_cast (show ((q ^ i.natAbs : ℕ) : ℤ_[p]) = ((1 : ℕ) : ℤ_[p]) by simpa using hval)
  have hgt : 1 < q ^ i.natAbs := one_lt_pow₀ hq1 (Int.natAbs_ne_zero.2 hi)
  omega

/-- The continuous `ℤ_[p]ˣ`-valued character on `TauCeti.zHat` sending `zHat.gen` to `u`. -/
def zHatChar (p : ℕ) [Fact p.Prime] (u : ℤ_[p]ˣ) : zHat.{0} →ₜ* ℤ_[p]ˣ :=
  zHat.lift u

@[simp]
theorem zHatChar_gen (p : ℕ) [Fact p.Prime] (u : ℤ_[p]ˣ) :
    zHatChar p u zHat.gen = u :=
  zHat.lift_gen u

private def addMonoidHomToIntLinearMap {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    [mA : Module ℤ A] [mB : Module ℤ B] (f : A →+ B) : A →ₗ[ℤ] B where
  toFun := f
  map_add' := f.map_add
  map_smul' n a := by
    obtain rfl : mA = AddCommGroup.toIntModule A := Subsingleton.elim _ _
    obtain rfl : mB = AddCommGroup.toIntModule B := Subsingleton.elim _ _
    exact map_zsmul f n a

private def linearEquivToAddEquiv {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    {mA : Module ℤ A} {mB : Module ℤ B}
    (e : @LinearEquiv ℤ ℤ _ _ (RingHom.id ℤ) (RingHom.id ℤ) _ _ A B _ _ mA mB) : A ≃+ B :=
  { toFun := e.toFun, invFun := e.invFun, left_inv := e.left_inv, right_inv := e.right_inv
    map_add' := e.map_add' }

private def contCohomologyCastModuleInt {G M : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [DistribMulAction G M] [ContinuousSMul G M] {m₁ m₂ : Module ℤ M}
    {hc₁ : @ContinuousConstSMul ℤ M _ m₁.toSMul} {hc₂ : @ContinuousConstSMul ℤ M _ m₂.toSMul}
    {hs₁ : @SMulCommClass G ℤ M _ m₁.toSMul} {hs₂ : @SMulCommClass G ℤ M _ m₂.toSMul} (k : ℕ) :
    @contCohomology ℤ _ G _ _ _ M _ m₁ _ _ hc₁ _ hs₁ _ k ≃+
      @contCohomology ℤ _ G _ _ _ M _ m₂ _ _ hc₂ _ hs₂ _ k := by
  obtain rfl : m₁ = m₂ := Subsingleton.elim _ _
  obtain rfl : hc₁ = hc₂ := Subsingleton.elim _ _
  obtain rfl : hs₁ = hs₂ := Subsingleton.elim _ _
  exact AddEquiv.refl _

private def tateTwistPadicIntContCohomologyEquivLim {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (p : ℕ) [Fact p.Prime] (χ : G →ₜ* ℤ_[p]ˣ) (i : ℤ) (k : ℕ)
    (hH : ((tateTwistTower p χ i).cochainComplexTower.homology k).IsMittagLeffler) :
    contCohomology ℤ G (TateTwistPadicInt p χ i) (k + 1) ≃+
      ((tateTwistTower p χ i).cochainComplexTower.homology (k + 1)).lim :=
  (linearEquivToAddEquiv
      (TateTwistPadicInt.contCohomologyEquivLim (p := p) (χ := χ) (i := i) (k + 1))).trans <|
    (contCohomologyCastModuleInt
        (hc₁ := inferInstance)
        (hc₂ := (tateTwistTower p χ i).instContinuousConstSMulLimModule)
        (hs₁ := inferInstance)
        (hs₂ := (tateTwistTower p χ i).instSMulCommClassLimModule) (k + 1)).trans
      (jannsenMilnorAddEquivOfIsML (tateTwistTower p χ i) (tateTwistTower_isMittagLeffler p χ i) k
        hH)

private lemma castHom_toZModPow {p : ℕ} [Fact p.Prime] {m n : ℕ} (h : m ≤ n) (x : ℤ_[p]) :
    ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ m)) (PadicInt.toZModPow n x) =
      PadicInt.toZModPow m x :=
  RingHom.congr_fun (PadicInt.zmod_cast_comp_toZModPow m n h) x

/-- Quotient tower `n ↦ ZMod (p ^ n) ⧸ Ideal.span {toZModPow n c}` for `c : ℤ_[p]`. -/
private def zmodModIdealTower (p : ℕ) [Fact p.Prime] (c : ℤ_[p]) : AbTower.{0} :=
  mkAbTower (fun n ↦ ZMod (p ^ n) ⧸ Ideal.span {PadicInt.toZModPow n c}) fun n ↦
    (Ideal.Quotient.lift (Ideal.span {PadicInt.toZModPow (n + 1) c})
      ((Ideal.Quotient.mk (Ideal.span {PadicInt.toZModPow n c})).comp
        (ZMod.castHom (pow_dvd_pow p (Nat.le_succ n)) (ZMod (p ^ n))))
      fun x hx ↦ by
        rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
        rw [Ideal.mem_span_singleton] at hx ⊢
        obtain ⟨r, rfl⟩ := hx
        refine ⟨ZMod.castHom (pow_dvd_pow p (Nat.le_succ n)) (ZMod (p ^ n)) r, ?_⟩
        rw [map_mul, castHom_toZModPow (Nat.le_succ n)]).toAddMonoidHom

private lemma toZModPow_span_eq_pow_valuation {p : ℕ} [Fact p.Prime] {c : ℤ_[p]} (hc : c ≠ 0)
    (n : ℕ) :
    Ideal.span ({PadicInt.toZModPow n c} : Set (ZMod (p ^ n))) =
      Ideal.span ({(p : ZMod (p ^ n)) ^ c.valuation} : Set (ZMod (p ^ n))) := by
  have hspec := congrArg (PadicInt.toZModPow n) (PadicInt.unitCoeff_spec hc)
  rw [map_mul, map_pow, map_natCast] at hspec
  let u : (ZMod (p ^ n))ˣ := Units.map (PadicInt.toZModPow n).toMonoidHom (PadicInt.unitCoeff hc)
  have hcu : PadicInt.toZModPow n c = (u : ZMod (p ^ n)) * (p : ZMod (p ^ n)) ^ c.valuation :=
    hspec
  refine le_antisymm ?_ ?_
  · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
    exact ⟨u, by rw [mul_comm, hcu]⟩
  · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
    refine ⟨(u⁻¹ : (ZMod (p ^ n))ˣ), ?_⟩
    rw [hcu, mul_comm, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]

private def padicIntQuotEquivLimZModQuot (p : ℕ) [Fact p.Prime] {c : ℤ_[p]} (hc : c ≠ 0) :
    (ℤ_[p] ⧸ Ideal.span ({c} : Set ℤ_[p])) ≃+ (zmodModIdealTower p c).lim := by
  set e := c.valuation
  have htoZMod (n : ℕ) (x : ℤ_[p]) (hx : x ∈ Ideal.span ({c} : Set ℤ_[p])) :
      PadicInt.toZModPow n x ∈ Ideal.span ({PadicInt.toZModPow n c} : Set (ZMod (p ^ n))) := by
    rw [Ideal.mem_span_singleton] at hx ⊢
    obtain ⟨r, rfl⟩ := hx
    exact ⟨PadicInt.toZModPow n r, map_mul _ _ _⟩
  let φn (n : ℕ) :
      (ℤ_[p] ⧸ Ideal.span ({c} : Set ℤ_[p])) →ₗ[ℤ] (zmodModIdealTower p c).obj (op n) :=
    (Ideal.Quotient.lift (Ideal.span ({c} : Set ℤ_[p]))
      ((Ideal.Quotient.mk (Ideal.span {PadicInt.toZModPow n c})).comp (PadicInt.toZModPow n))
      fun x hx ↦ by
        rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
        exact htoZMod n x hx).toAddMonoidHom.toIntLinearMap
  have hcompat (n : ℕ) : (zmodModIdealTower p c).transition n ∘ₗ φn (n + 1) = φn n := by
    ext q
    induction q using Submodule.Quotient.induction_on with
    | H x =>
      rw [LinearMap.comp_apply]
      dsimp only [zmodModIdealTower]
      rw [mkAbTower_transition]
      change Ideal.Quotient.mk (Ideal.span {PadicInt.toZModPow n c})
          (ZMod.castHom (pow_dvd_pow p (Nat.le_succ n)) (ZMod (p ^ n))
            (PadicInt.toZModPow (n + 1) x)) =
        Ideal.Quotient.mk (Ideal.span {PadicInt.toZModPow n c}) (PadicInt.toZModPow n x)
      rw [castHom_toZModPow (Nat.le_succ n)]
  have hbij (n : ℕ) (hen : e ≤ n) : Function.Bijective (φn n) := by
    refine ⟨?_, ?_⟩
    · rw [injective_iff_map_eq_zero]
      intro q hq
      induction q using Submodule.Quotient.induction_on with
      | H x =>
        change Ideal.Quotient.mk (Ideal.span {PadicInt.toZModPow n c})
          (PadicInt.toZModPow n x) = 0 at hq
        rw [Ideal.Quotient.eq_zero_iff_mem, toZModPow_span_eq_pow_valuation hc n,
          Ideal.mem_span_singleton] at hq
        obtain ⟨r, hr⟩ := hq
        have hcast : PadicInt.toZModPow e x = 0 := by
          rw [← castHom_toZModPow hen x, hr, map_mul, map_pow, map_natCast,
            ← Nat.cast_pow, ZMod.natCast_self, zero_mul]
        rw [Submodule.Quotient.mk_eq_zero, PadicInt.span_singleton_eq_span_pow_valuation hc,
          Ideal.mem_span_singleton]
        exact (PadicInt.toZModPow_eq_zero_iff_dvd e x).1 hcast
    · intro y
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
      have : NeZero (p ^ n) := ⟨pow_ne_zero n (Fact.out : p.Prime).ne_zero⟩
      refine ⟨Ideal.Quotient.mk (Ideal.span ({c} : Set ℤ_[p])) (a.val : ℤ_[p]), ?_⟩
      change Ideal.Quotient.mk (Ideal.span {PadicInt.toZModPow n c})
          (PadicInt.toZModPow n (a.val : ℤ_[p])) =
        Ideal.Quotient.mk (Ideal.span {PadicInt.toZModPow n c}) a
      rw [map_natCast, ZMod.natCast_zmod_val]
  exact AddEquiv.ofBijective ((zmodModIdealTower p c).limLift φn hcompat).toAddMonoidHom
    (ModuleTower.limLift_bijective_of_le (zmodModIdealTower p c) φn hcompat e hbij)

private def zHatCoinvariantsTateTwistModPowEquiv (p : ℕ) [Fact p.Prime] (u : ℤ_[p]ˣ) (i : ℤ)
    (n : ℕ) :
    ZHatCoinvariants (TateTwistModPow p (zHatChar p u) i n) ≃+
      (ZMod (p ^ n) ⧸ Ideal.span {PadicInt.toZModPow n (((u ^ i : ℤ_[p]ˣ) : ℤ_[p]) - 1)}) := by
  set c : ℤ_[p] := ((u ^ i : ℤ_[p]ˣ) : ℤ_[p]) - 1
  have hrange : (zHatDiff (TateTwistModPow p (zHatChar p u) i n)).range.map
      TateTwistModPow.toZMod.toAddMonoidHom =
      (Ideal.span ({PadicInt.toZModPow n c} : Set (ZMod (p ^ n)))).toAddSubgroup := by
    ext z
    simp only [AddSubgroup.mem_map, AddMonoidHom.mem_range, AddEquiv.coe_toAddMonoidHom,
      Submodule.mem_toAddSubgroup, Ideal.mem_span_singleton]
    constructor
    · rintro ⟨_, ⟨m, rfl⟩, rfl⟩
      refine ⟨TateTwistModPow.toZMod m, ?_⟩
      change TateTwistModPow.toZMod (zHat.gen • m - m) = _
      rw [map_sub, TateTwistModPow.toZMod_smul, zHatChar_gen, map_sub, map_one, sub_mul, one_mul]
    · rintro ⟨r, rfl⟩
      refine ⟨zHatDiff (TateTwistModPow p (zHatChar p u) i n) (TateTwistModPow.toZMod.symm r),
        ⟨TateTwistModPow.toZMod.symm r, rfl⟩, ?_⟩
      change TateTwistModPow.toZMod (zHat.gen • TateTwistModPow.toZMod.symm r -
        TateTwistModPow.toZMod.symm r) = _
      rw [map_sub, TateTwistModPow.toZMod_smul, zHatChar_gen, AddEquiv.apply_symm_apply, map_sub,
        map_one, sub_mul, one_mul]
  exact (QuotientAddGroup.quotientAddEquivOfEq (by rfl)).trans
    (QuotientAddGroup.congr (zHatDiff (TateTwistModPow p (zHatChar p u) i n)).range
      (Ideal.span ({PadicInt.toZModPow n c} : Set (ZMod (p ^ n)))).toAddSubgroup
      TateTwistModPow.toZMod hrange)

private def contCohomologyOneZHatModPowEquiv (p : ℕ) [Fact p.Prime] (u : ℤ_[p]ˣ) (i : ℤ) (n : ℕ) :
    contCohomology ℤ zHat.{0} (TateTwistModPow p (zHatChar p u) i n) 1 ≃+
      (ZMod (p ^ n) ⧸ Ideal.span {PadicInt.toZModPow n (((u ^ i : ℤ_[p]ˣ) : ℤ_[p]) - 1)}) :=
  (contCohomologyOneEquiv zHat.{0} (TateTwistModPow p (zHatChar p u) i n)).trans <|
    (zHatEvalH1EquivOfFinite (TateTwistModPow p (zHatChar p u) i n)).trans
      (zHatCoinvariantsTateTwistModPowEquiv p u i n)

private lemma contCohomologyOneZHatModPowEquiv_transition (p : ℕ) [Fact p.Prime] (u : ℤ_[p]ˣ)
    (i : ℤ) (n : ℕ)
    (x : contCohomology ℤ zHat.{0} (TateTwistModPow p (zHatChar p u) i (n + 1)) 1) :
    contCohomologyOneZHatModPowEquiv p u i n
        (((tateTwistTower p (zHatChar p u) i).cochainComplexTower.homology 1).transition n x) =
      (zmodModIdealTower p (((u ^ i : ℤ_[p]ˣ) : ℤ_[p]) - 1)).transition n
        (contCohomologyOneZHatModPowEquiv p u i (n + 1) x) := by
  let fG : TateTwistModPow p (zHatChar p u) i (n + 1) →+[zHat.{0}]
      TateTwistModPow p (zHatChar p u) i n :=
    { toAddMonoidHom := (tateTwistModPowTransition p (zHatChar p u) i n).toAddMonoidHom
      map_smul' := tateTwistModPowTransition_smul p (zHatChar p u) i n }
  have htr : ((tateTwistTower p (zHatChar p u) i).cochainComplexTower.homology 1).transition n x =
      (contCohomologyCoeffMap ℤ zHat.{0} fG.toAddMonoidHom.toIntLinearMap
        continuous_of_discreteTopology (map_smul fG) 1) x :=
    LinearMap.congr_fun
      (cochainComplexTower_homology_transition_eq (tateTwistTower p (zHatChar p u) i) 1 n) x
  have h1 := contCohomologyOneEquiv_coeffMap zHat.{0} fG continuous_of_discreteTopology x
  rw [htr]
  change zHatCoinvariantsTateTwistModPowEquiv p u i n
      (zHatEvalH1EquivOfFinite (TateTwistModPow p (zHatChar p u) i n)
        (contCohomologyOneEquiv zHat.{0} (TateTwistModPow p (zHatChar p u) i n)
          ((contCohomologyCoeffMap ℤ zHat.{0} fG.toAddMonoidHom.toIntLinearMap
            continuous_of_discreteTopology (map_smul fG) 1) x))) =
    (zmodModIdealTower p (((u ^ i : ℤ_[p]ˣ) : ℤ_[p]) - 1)).transition n
      (zHatCoinvariantsTateTwistModPowEquiv p u i (n + 1)
        (zHatEvalH1EquivOfFinite (TateTwistModPow p (zHatChar p u) i (n + 1))
          (contCohomologyOneEquiv zHat.{0} (TateTwistModPow p (zHatChar p u) i (n + 1)) x)))
  rw [h1]
  set y := contCohomologyOneEquiv zHat.{0} (TateTwistModPow p (zHatChar p u) i (n + 1)) x
  induction y using QuotientAddGroup.induction_on with
  | H c =>
    rw [ContCohomology.explicitCoeff1_mk, zHatEvalH1EquivOfFinite_apply,
      zHatEvalH1EquivOfFinite_apply, zHatEvalH1Hom_mk, zHatEvalH1Hom_mk]
    dsimp only [zmodModIdealTower]
    rw [mkAbTower_transition]
    have hcm := ContCohomology.cocyclesMap1_apply zHat.{0}
      (TateTwistModPow p (zHatChar p u) i (n + 1)) zHat.{0}
      (TateTwistModPow p (zHatChar p u) i n) (ContinuousMonoidHom.id zHat.{0})
      (fG : TateTwistModPow p (zHatChar p u) i (n + 1) →+ TateTwistModPow p (zHatChar p u) i n)
      continuous_of_discreteTopology (fun g m ↦ map_smul fG g m) c zHat.gen
    have hcm' : (ContCohomology.cocyclesMap1 zHat.{0}
        (TateTwistModPow p (zHatChar p u) i (n + 1)) zHat.{0}
        (TateTwistModPow p (zHatChar p u) i n) (ContinuousMonoidHom.id zHat.{0})
        (fG : TateTwistModPow p (zHatChar p u) i (n + 1) →+ TateTwistModPow p (zHatChar p u) i n)
        continuous_of_discreteTopology (fun g m ↦ map_smul fG g m) c).1 zHat.gen =
        fG (c.1 zHat.gen) := hcm
    change Ideal.Quotient.mk (Ideal.span {PadicInt.toZModPow n (((u ^ i : ℤ_[p]ˣ) : ℤ_[p]) - 1)})
        (TateTwistModPow.toZMod
          ((ContCohomology.cocyclesMap1 zHat.{0} (TateTwistModPow p (zHatChar p u) i (n + 1))
            zHat.{0} (TateTwistModPow p (zHatChar p u) i n) (ContinuousMonoidHom.id zHat.{0})
            (fG : TateTwistModPow p (zHatChar p u) i (n + 1) →+
              TateTwistModPow p (zHatChar p u) i n)
            continuous_of_discreteTopology (fun g m ↦ map_smul fG g m) c).1 zHat.gen)) =
      Ideal.Quotient.mk (Ideal.span {PadicInt.toZModPow n (((u ^ i : ℤ_[p]ˣ) : ℤ_[p]) - 1)})
        (ZMod.castHom (pow_dvd_pow p (Nat.le_succ n)) (ZMod (p ^ n))
          (TateTwistModPow.toZMod (c.1 zHat.gen)))
    rw [hcm']
    rw [show TateTwistModPow.toZMod (fG (c.1 zHat.gen)) =
        ZMod.castHom (pow_dvd_pow p (Nat.le_succ n)) (ZMod (p ^ n))
          (TateTwistModPow.toZMod (c.1 zHat.gen)) from
      toZMod_tateTwistModPowTransition p (zHatChar p u) i n (c.1 zHat.gen)]

private def zHatH1TowerIso (p : ℕ) [Fact p.Prime] (u : ℤ_[p]ˣ) (i : ℤ) :
    ((tateTwistTower p (zHatChar p u) i).cochainComplexTower.homology 1) ≅
      zmodModIdealTower p (((u ^ i : ℤ_[p]ˣ) : ℤ_[p]) - 1) := by
  set c : ℤ_[p] := ((u ^ i : ℤ_[p]ˣ) : ℤ_[p]) - 1
  let e (n : ℕ) := contCohomologyOneZHatModPowEquiv p u i n
  let hom := mkModuleTowerHom
    (F := (tateTwistTower p (zHatChar p u) i).cochainComplexTower.homology 1)
    (G := zmodModIdealTower p c)
    (fun n ↦ addMonoidHomToIntLinearMap (e n).toAddMonoidHom)
    fun n ↦ LinearMap.ext fun x ↦ contCohomologyOneZHatModPowEquiv_transition p u i n x
  let inv := mkModuleTowerHom
    (F := zmodModIdealTower p c)
    (G := (tateTwistTower p (zHatChar p u) i).cochainComplexTower.homology 1)
    (fun n ↦ addMonoidHomToIntLinearMap (e n).symm.toAddMonoidHom)
    fun n ↦ LinearMap.ext fun y ↦ by
      apply (e n).injective
      have htr := contCohomologyOneZHatModPowEquiv_transition p u i n ((e (n + 1)).symm y)
      have hsym : e (n + 1) ((e (n + 1)).symm y) = y := (e (n + 1)).apply_symm_apply y
      rw [hsym] at htr
      exact ((e n).apply_symm_apply _).trans htr.symm
  refine { hom := hom, inv := inv, hom_inv_id := ?_, inv_hom_id := ?_ }
  · refine NatTrans.ext (funext fun k ↦ ?_)
    obtain ⟨n⟩ := k
    apply ModuleCat.hom_ext
    refine LinearMap.ext fun x ↦ ?_
    simp only [NatTrans.comp_app, NatTrans.id_app, ModuleCat.hom_comp, ModuleCat.hom_id,
      LinearMap.comp_apply, LinearMap.id_apply, hom, inv]
    rw [mkModuleTowerHom_app_hom, mkModuleTowerHom_app_hom]
    exact (e n).symm_apply_apply x
  · refine NatTrans.ext (funext fun k ↦ ?_)
    obtain ⟨n⟩ := k
    apply ModuleCat.hom_ext
    refine LinearMap.ext fun y ↦ ?_
    simp only [NatTrans.comp_app, NatTrans.id_app, ModuleCat.hom_comp, ModuleCat.hom_id,
      LinearMap.comp_apply, LinearMap.id_apply, hom, inv]
    rw [mkModuleTowerHom_app_hom, mkModuleTowerHom_app_hom]
    exact (e n).apply_symm_apply y

/-- **Jannsen–Milnor agreement over `TauCeti.zHat`**:
`H¹_cont(ℤ̂, ℤ_p(i)) ≃+ lim_n H¹_cont(ℤ̂, (ℤ / p^n ℤ)(i))` via `lim¹ H⁰ = 0`. -/
def contCohomologyOneZHatEquivLim (p : ℕ) [Fact p.Prime] (u : ℤ_[p]ˣ) (i : ℤ) :
    contCohomology ℤ zHat.{0} (TateTwistPadicInt p (zHatChar p u) i) 1 ≃+
      ((tateTwistTower p (zHatChar p u) i).cochainComplexTower.homology 1).lim := by
  have (n : ℕ) :
      Finite (((tateTwistTower p (zHatChar p u) i).cochainComplexTower.homology 0).obj (op n)) := by
    have : Finite (ContCohomology.H0 zHat.{0} (TateTwistModPow p (zHatChar p u) i n)) :=
      Subtype.finite
    exact Finite.of_equiv _
      (contCohomologyZeroEquiv zHat.{0} (TateTwistModPow p (zHatChar p u) i n)).symm.toEquiv
  exact tateTwistPadicIntContCohomologyEquivLim p (zHatChar p u) i 0 (isMittagLeffler_of_finite _)

/-- **Continuous `H¹` of `ℤ_p(i)` over `TauCeti.zHat`**: for any `u : ℤ_[p]ˣ` with `u ^ i ≠ 1`,
`H¹_cont(ℤ̂, ℤ_p(i)) ≃+ ℤ_[p] ⧸ Ideal.span {(u^i : ℤ_[p]) - 1}`. -/
def contCohomologyOneZHatEquivQuot (p : ℕ) [Fact p.Prime] (u : ℤ_[p]ˣ) (i : ℤ)
    (hu : u ^ i ≠ 1) :
    contCohomology ℤ zHat.{0} (TateTwistPadicInt p (zHatChar p u) i) 1 ≃+
      (ℤ_[p] ⧸ Ideal.span {(((u ^ i : ℤ_[p]ˣ) : ℤ_[p]) - 1)}) :=
  have hc : (((u ^ i : ℤ_[p]ˣ) : ℤ_[p]) - 1) ≠ 0 :=
    sub_ne_zero.2 fun h ↦ hu (Units.ext h)
  (contCohomologyOneZHatEquivLim p u i).trans <|
    (linearEquivToAddEquiv (ModuleTower.limEquivOfIso (zHatH1TowerIso p u i))).trans
      (padicIntQuotEquivLimZModQuot p hc).symm

/-- **Vanishing of `H²_cont(ℤ̂, ℤ_p(i))`** for every prime `p`, unit `u : ℤ_[p]ˣ`, and `i : ℤ`:
follows from Jannsen's Milnor sequence (`lim¹ H¹ = 0`) and `cd(ℤ̂) = 1`. -/
theorem subsingleton_contCohomologyTwo_zHat_tateTwistPadicInt (p : ℕ) [Fact p.Prime]
    (u : ℤ_[p]ˣ) (i : ℤ) :
    Subsingleton (contCohomology ℤ zHat.{0} (TateTwistPadicInt p (zHatChar p u) i) 2) := by
  have hfin1 (n : ℕ) :
      Finite (((tateTwistTower p (zHatChar p u) i).cochainComplexTower.homology 1).obj (op n)) := by
    have : NeZero (p ^ n) := ⟨pow_ne_zero n (Fact.out : p.Prime).ne_zero⟩
    set s : Set (ZMod (p ^ n)) := {PadicInt.toZModPow n (((u ^ i : ℤ_[p]ˣ) : ℤ_[p]) - 1)}
    have : Finite (ZMod (p ^ n) ⧸ Ideal.span s) :=
      Finite.of_surjective _ Ideal.Quotient.mk_surjective
    exact Finite.of_equiv _ (contCohomologyOneZHatModPowEquiv p u i n).symm.toEquiv
  have hsub2 (n : ℕ) :
      Subsingleton (((tateTwistTower p (zHatChar p u) i).cochainComplexTower.homology 2).obj
        (op n)) := by
    have htor : IsAddTorsion (TateTwistModPow p (zHatChar p u) i n) :=
      fun _ ↦ isOfFinAddOrder_of_finite _
    have := zHat.subsingleton_continuousCohomology_two_of_isAddTorsion
      (TateTwistModPow p (zHatChar p u) i n) htor
    exact (contCohomologyTwoEquivContinuousCohomology zHat.{0}
      (TateTwistModPow p (zHatChar p u) i n)).injective.subsingleton
  have hlim2 :
      Subsingleton (((tateTwistTower p (zHatChar p u) i).cochainComplexTower.homology 2).lim) :=
    ⟨fun x y ↦ Subtype.ext <| funext fun n ↦ Subsingleton.elim _ _⟩
  have heq : contCohomology ℤ zHat.{0} (TateTwistPadicInt p (zHatChar p u) i) 2 ≃+
      ((tateTwistTower p (zHatChar p u) i).cochainComplexTower.homology 2).lim :=
    tateTwistPadicIntContCohomologyEquivLim p (zHatChar p u) i 1 (isMittagLeffler_of_finite _)
  exact heq.injective.subsingleton

/-- The arithmetic Frobenius automorphism `x ↦ x ^ |K|` in `AbsoluteGaloisGroup K` for a finite
field `K`. -/
def finiteFieldFrobenius (K : Type) [Field K] [Finite K] : AbsoluteGaloisGroup K :=
  let _ : Fintype K := Fintype.ofFinite K
  FiniteField.frobeniusAlgEquivOfAlgebraic K (SeparableClosure K)

@[simp]
theorem finiteFieldFrobenius_apply (K : Type) [Field K] [Finite K] (x : SeparableClosure K) :
    finiteFieldFrobenius K x = x ^ Nat.card K := by
  let _ : Fintype K := Fintype.ofFinite K
  change FiniteField.frobeniusAlgEquivOfAlgebraic K (SeparableClosure K) x = x ^ Nat.card K
  rw [Nat.card_eq_fintype_card]
  exact FiniteField.coe_frobeniusAlgHom K (SeparableClosure K) ▸ rfl

private lemma topologicalClosure_zpowers_finiteFieldFrobenius (K : Type) [Field K] [Finite K] :
    (Subgroup.zpowers (finiteFieldFrobenius K)).topologicalClosure = ⊤ := by
  classical
  let _ : Fintype K := Fintype.ofFinite K
  have hfix : IntermediateField.fixedField
      (Subgroup.zpowers (finiteFieldFrobenius K)).topologicalClosure = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    have hfx : x ^ Fintype.card K = x := by
      have h1 := hx ⟨finiteFieldFrobenius K,
        Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers _)⟩
      change finiteFieldFrobenius K x = x at h1
      rwa [finiteFieldFrobenius_apply, Nat.card_eq_fintype_card] at h1
    rw [IntermediateField.mem_bot]
    have hcard : (Set.range (algebraMap K (SeparableClosure K))).ncard = Fintype.card K := by
      rw [Set.ncard_range_of_injective (algebraMap K (SeparableClosure K)).injective,
        Nat.card_eq_fintype_card]
    let p : Polynomial (SeparableClosure K) := Polynomial.X ^ Fintype.card K - Polynomial.X
    have hp_ne : p ≠ 0 := by
      intro h0
      have hdeg := congrArg Polynomial.natDegree h0
      rw [Polynomial.natDegree_zero] at hdeg
      have hdeg_p : p.natDegree = Fintype.card K := by
        rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
        · exact Polynomial.natDegree_X_pow _
        · rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]; exact Fintype.one_lt_card
      have h1lt : 1 < Fintype.card K := Fintype.one_lt_card
      omega
    have hsub : Set.range (algebraMap K (SeparableClosure K)) ⊆ (p.roots.toFinset : Set _) := by
      rintro _ ⟨a, rfl⟩
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hp_ne,
        Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        ← map_pow, FiniteField.pow_card, sub_self]
    have hle : p.roots.toFinset.card ≤ Fintype.card K := by
      calc p.roots.toFinset.card ≤ Multiset.card p.roots := Multiset.toFinset_card_le _
        _ ≤ p.natDegree := Polynomial.card_roots' p
        _ = Fintype.card K := by
            rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
            · exact Polynomial.natDegree_X_pow _
            · rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]; exact Fintype.one_lt_card
    have hfin : (Set.range (algebraMap K (SeparableClosure K))).Finite := Set.finite_range _
    have heq : Set.range (algebraMap K (SeparableClosure K)) = (p.roots.toFinset : Set _) :=
      Set.eq_of_subset_of_ncard_le hsub (by rw [Set.ncard_coe_finset, hcard]; exact hle)
        (Finset.finite_toSet _)
    have hx_root : x ∈ (p.roots.toFinset : Set _) := by
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hp_ne,
        Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        hfx, sub_self]
    rw [← heq] at hx_root
    exact hx_root
  have h1 := fixingSubgroup_fixedField (F := K) (E := SeparableClosure K)
    (Subgroup.isClosed_topologicalClosure (Subgroup.zpowers (finiteFieldFrobenius K)))
  rw [hfix, IntermediateField.fixingSubgroup_bot] at h1
  exact h1.symm

/-- Canonical continuous isomorphism `AbsoluteGaloisGroup K ≃ₜ* zHat` for any finite field `K`,
carrying `finiteFieldFrobenius K` to `zHat.gen`. -/
def finiteFieldAbsoluteGaloisEquivZHat (K : Type) [Field K] [Finite K] :
    AbsoluteGaloisGroup K ≃ₜ* zHat.{0} := by
  let _ : Fintype K := Fintype.ofFinite K
  let φ : zHat.{0} →ₜ* AbsoluteGaloisGroup K := zHat.lift (finiteFieldFrobenius K)
  have hsurj : Function.Surjective φ :=
    zHat.lift_surjective (finiteFieldFrobenius K)
      (topologicalClosure_zpowers_finiteFieldFrobenius K)
  have hinj : Function.Injective φ := by
    refine zHat.lift_injective_of_finite_quotients (finiteFieldFrobenius K) fun H ↦ ?_
    let _ : TopologicalSpace (ULift.{0} (Multiplicative ℤ) ⧸ H.toSubgroup) := ⊥
    let _ : DiscreteTopology (ULift.{0} (Multiplicative ℤ) ⧸ H.toSubgroup) := ⟨rfl⟩
    set r := H.toSubgroup.index
    have hr : r ≠ 0 := H.index_ne_zero
    let E : IntermediateField K (SeparableClosure K) :=
      IntermediateField.fixedField (Subgroup.zpowers (finiteFieldFrobenius K ^ r))
    have hfinE : Module.finrank K E = r :=
      finrank_fixedField_zpowers_frobeniusAlgEquivOfAlgebraic_pow (k := K) (L := SeparableClosure K)
        hr
    have : FiniteDimensional K E := Module.finite_of_finrank_pos (by omega)
    have : (Subgroup.zpowers (finiteFieldFrobenius K ^ r)).Normal := by
      refine ⟨fun a ha g ↦ ?_⟩
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 ha
      have hcomm : Commute g (finiteFieldFrobenius K) := by
        have hmem : g ∈ (Subgroup.zpowers (finiteFieldFrobenius K)).topologicalClosure := by
          rw [topologicalClosure_zpowers_finiteFieldFrobenius K]; trivial
        have hcent_closed : IsClosed
            {h : AbsoluteGaloisGroup K | h * finiteFieldFrobenius K =
              finiteFieldFrobenius K * h} :=
          isClosed_eq (continuous_id.mul continuous_const) (continuous_const.mul continuous_id)
        have hsub : (Subgroup.zpowers (finiteFieldFrobenius K) : Set _) ⊆
            {h : AbsoluteGaloisGroup K | h * finiteFieldFrobenius K =
              finiteFieldFrobenius K * h} := by
          rintro _ ⟨m, rfl⟩
          change finiteFieldFrobenius K ^ m * finiteFieldFrobenius K =
            finiteFieldFrobenius K * finiteFieldFrobenius K ^ m
          rw [← zpow_add_one, ← zpow_one_add, add_comm]
        exact closure_minimal hsub hcent_closed hmem
      refine Subgroup.mem_zpowers_iff.2 ⟨k, ?_⟩
      have hck : Commute g ((finiteFieldFrobenius K ^ r) ^ k) := (hcomm.pow_right r).zpow_right k
      rw [hck.eq, mul_inv_cancel_right]
    have : IsGalois K E := IsGalois.of_fixedField_normal_subgroup _
    let res : AbsoluteGaloisGroup K →* (E ≃ₐ[K] E) := AlgEquiv.restrictNormalHom E
    have hres_cont : Continuous res := by
      refine continuous_discrete_rng.2 fun σ ↦ ?_
      have hopen : IsOpen (E.fixingSubgroup : Set (AbsoluteGaloisGroup K)) :=
        IntermediateField.fixingSubgroup_isOpen E
      have hsurj_res : Function.Surjective res :=
        AlgEquiv.restrictNormalHom_surjective (SeparableClosure K)
      obtain ⟨g₀, hg₀⟩ := hsurj_res σ
      have heq_pre : res ⁻¹' {σ} = (fun g ↦ g₀⁻¹ * g) ⁻¹' (E.fixingSubgroup : Set _) := by
        ext g
        simp only [Set.mem_preimage, Set.mem_singleton_iff, SetLike.mem_coe,
          IntermediateField.mem_fixingSubgroup_iff]
        constructor
        · intro h x hx
          have h1 := AlgEquiv.restrictNormal_commutes g E ⟨x, hx⟩
          have h2 := AlgEquiv.restrictNormal_commutes g₀ E ⟨x, hx⟩
          have hg1 : AlgEquiv.restrictNormal g E = AlgEquiv.restrictNormal g₀ E :=
            h.trans hg₀.symm
          rw [hg1] at h1
          have h3 : g x = g₀ x := h1.symm.trans h2
          change g₀.symm (g x) = x
          rw [h3, AlgEquiv.symm_apply_apply]
        · intro h
          rw [← hg₀]
          refine AlgEquiv.ext fun ⟨x, hx⟩ ↦ Subtype.ext ?_
          have hx' := h x hx
          change g₀.symm (g x) = x at hx'
          have hgx : g x = g₀ x := by
            have := congrArg g₀ hx'
            simpa using this
          exact (AlgEquiv.restrictNormal_commutes g E ⟨x, hx⟩).trans
            (hgx.trans (AlgEquiv.restrictNormal_commutes g₀ E ⟨x, hx⟩).symm)
      rw [heq_pre]
      exact hopen.preimage (continuous_const.mul continuous_id)
    let fE : E ≃ₐ[K] E := res (finiteFieldFrobenius K)
    have hfE_eq : fE = FiniteField.frobeniusAlgEquivOfAlgebraic K E := by
      refine AlgEquiv.ext fun x ↦ Subtype.ext ?_
      have h1 := AlgEquiv.restrictNormal_commutes (finiteFieldFrobenius K) E x
      change (algebraMap (↥E) (SeparableClosure K))
          (AlgEquiv.restrictNormal (finiteFieldFrobenius K) E x) = _
      rw [h1, finiteFieldFrobenius_apply, Nat.card_eq_fintype_card]
      have h2 : FiniteField.frobeniusAlgEquivOfAlgebraic K E x = x ^ Fintype.card K :=
        FiniteField.coe_frobeniusAlgHom K E ▸ rfl
      rw [h2, SubmonoidClass.coe_pow]
      rfl
    have hcardE : Nat.card E = Fintype.card K ^ r :=
      natCard_fixedField_zpowers_frobeniusAlgEquivOfAlgebraic_pow (k := K) (L := SeparableClosure K)
        hr
    have : Finite E := Nat.finite_of_card_ne_zero (by rw [hcardE]; positivity)
    have hord_fE : orderOf fE = r := by
      rw [hfE_eq, FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic, hfinE]
    have hcard_gal : Nat.card (E ≃ₐ[K] E) = r := by
      rw [IsGalois.card_aut_eq_finrank, hfinE]
    have hgen_gal : ∀ σ : E ≃ₐ[K] E, σ ∈ Subgroup.zpowers fE := by
      have hcard_zp : Nat.card (Subgroup.zpowers fE) = r := by
        rw [Nat.card_zpowers, hord_fE]
      have : Finite (E ≃ₐ[K] E) := Nat.finite_of_card_ne_zero (by rw [hcard_gal]; exact hr)
      have htop : Subgroup.zpowers fE = ⊤ :=
        Subgroup.eq_top_of_card_eq _ (by rw [hcard_zp, hcard_gal])
      intro σ; rw [htop]; trivial
    let gH : ULift.{0} (Multiplicative ℤ) ⧸ H.toSubgroup :=
      QuotientGroup.mk (ULift.up (Multiplicative.ofAdd 1))
    have hgH_pow : gH ^ r = 1 := by
      have hcardQ : Nat.card (ULift.{0} (Multiplicative ℤ) ⧸ H.toSubgroup) = r := rfl
      rw [← hcardQ]
      exact pow_card_eq_one'
    have hpZ_surj : Function.Surjective (zpowersHom (E ≃ₐ[K] E) fE) := fun σ ↦ by
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 (hgen_gal σ)
      exact ⟨Multiplicative.ofAdd k, hk⟩
    let pZ : Multiplicative ℤ →* (E ≃ₐ[K] E) := zpowersHom (E ≃ₐ[K] E) fE
    have hpZ_ker : pZ.ker = Subgroup.zpowers (Multiplicative.ofAdd (r : ℤ)) := by
      ext z
      obtain ⟨k, rfl⟩ : ∃ k : ℤ, Multiplicative.ofAdd k = z := ⟨z.toAdd, rfl⟩
      simp only [MonoidHom.mem_ker, pZ, zpowersHom_apply, toAdd_ofAdd, Subgroup.mem_zpowers_iff]
      rw [orderOf_dvd_iff_zpow_eq_one.symm, hord_fE]
      constructor
      · rintro ⟨m, hm⟩
        refine ⟨m, ?_⟩
        apply Multiplicative.toAdd.injective
        change m • (r : ℤ) = k
        rw [zsmul_eq_mul, mul_comm]; exact hm.symm
      · rintro ⟨m, hm⟩
        refine ⟨m, ?_⟩
        have := congrArg Multiplicative.toAdd hm
        change m • (r : ℤ) = k at this
        rw [zsmul_eq_mul, mul_comm] at this
        exact this.symm
    let toQ : Multiplicative ℤ →* (ULift.{0} (Multiplicative ℤ) ⧸ H.toSubgroup) :=
      zpowersHom _ gH
    let qLift : (Multiplicative ℤ ⧸ pZ.ker) →* (ULift.{0} (Multiplicative ℤ) ⧸ H.toSubgroup) :=
      QuotientGroup.lift pZ.ker toQ fun z hz ↦ by
        rw [hpZ_ker] at hz
        obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.1 hz
        change gH ^ (m * (r : ℤ)) = 1
        rw [mul_comm, zpow_mul, zpow_natCast, hgH_pow, one_zpow]
    let isoGal : (Multiplicative ℤ ⧸ pZ.ker) ≃* (E ≃ₐ[K] E) :=
      QuotientGroup.quotientKerEquivOfSurjective pZ hpZ_surj
    let eCyc : (E ≃ₐ[K] E) →* (ULift.{0} (Multiplicative ℤ) ⧸ H.toSubgroup) :=
      qLift.comp isoGal.symm.toMonoidHom
    have heCyc_fE : eCyc fE = gH := by
      have hfE_img : isoGal (QuotientGroup.mk (Multiplicative.ofAdd 1)) = fE := by
        change pZ (Multiplicative.ofAdd 1) = fE
        exact zpow_one fE
      have hsymm : isoGal.symm fE = QuotientGroup.mk (Multiplicative.ofAdd 1) :=
        isoGal.injective (by rw [MulEquiv.apply_symm_apply, hfE_img])
      change qLift (isoGal.symm fE) = gH
      rw [hsymm]
      change toQ (Multiplicative.ofAdd 1) = gH
      exact zpow_one gH
    refine ⟨⟨eCyc.comp res, (continuous_of_discreteTopology (f := eCyc)).comp hres_cont⟩, ?_⟩
    exact heCyc_fE
  have hcont_inv : Continuous (Equiv.ofBijective φ ⟨hinj, hsurj⟩).symm :=
    (φ.continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective φ ⟨hinj, hsurj⟩)).continuous_symm
  exact (ContinuousMulEquiv.mk (MulEquiv.ofBijective φ.toMonoidHom ⟨hinj, hsurj⟩)
    φ.continuous hcont_inv).symm

/-- The `p`-adic cyclotomic character on `AbsoluteGaloisGroup K` for a finite field `K` with
`p ∤ |K|`, sending `finiteFieldFrobenius K` to `|K| ∈ ℤ_[p]ˣ`. -/
def finiteFieldCyclotomicChar (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Finite K]
    (hq : ¬ p ∣ Nat.card K) : AbsoluteGaloisGroup K →ₜ* ℤ_[p]ˣ :=
  (zHatChar p (padicIntUnitOfNotDvd p hq)).comp
    (ContinuousMonoidHom.toContinuousMonoidHom (finiteFieldAbsoluteGaloisEquivZHat K))

@[simp]
theorem finiteFieldCyclotomicChar_apply_absoluteFrobenius (p : ℕ) [Fact p.Prime]
    (K : Type) [Field K] [Finite K] (hq : ¬ p ∣ Nat.card K) :
    ((finiteFieldCyclotomicChar p K hq (finiteFieldFrobenius K) : ℤ_[p]ˣ) : ℤ_[p]) =
      (Nat.card K : ℤ_[p]) := by
  have hgen : finiteFieldAbsoluteGaloisEquivZHat K (finiteFieldFrobenius K) = zHat.gen := by
    apply (finiteFieldAbsoluteGaloisEquivZHat K).symm.injective
    rw [ContinuousMulEquiv.symm_apply_apply]
    have hsymm : (finiteFieldAbsoluteGaloisEquivZHat K).symm (zHat.gen : zHat.{0}) =
        (zHat.lift (finiteFieldFrobenius K) : zHat.{0} →ₜ* AbsoluteGaloisGroup K) zHat.gen := by
      unfold finiteFieldAbsoluteGaloisEquivZHat
      rfl
    rw [hsymm, zHat.lift_gen]
  change ((zHatChar p (padicIntUnitOfNotDvd p hq)
      (finiteFieldAbsoluteGaloisEquivZHat K (finiteFieldFrobenius K)) : ℤ_[p]ˣ) : ℤ_[p]) = _
  rw [hgen, zHatChar_gen, coe_padicIntUnitOfNotDvd]

private def contCohomologyTateTwistPadicIntCongr {G₁ G₂ : Type} [Group G₁] [TopologicalSpace G₁]
    [IsTopologicalGroup G₁] [Group G₂] [TopologicalSpace G₂] [IsTopologicalGroup G₂]
    (e : G₁ ≃ₜ* G₂) (p : ℕ) [Fact p.Prime] (χ : G₂ →ₜ* ℤ_[p]ˣ) (i : ℤ) (k : ℕ) :
    contCohomology ℤ G₂ (TateTwistPadicInt p χ i) k ≃+
      contCohomology ℤ G₁
        (TateTwistPadicInt p (χ.comp (ContinuousMonoidHom.toContinuousMonoidHom e)) i) k := by
  let eHom : G₁ →ₜ* G₂ := ContinuousMonoidHom.toContinuousMonoidHom e
  let eSymmHom : G₂ →ₜ* G₁ := ContinuousMonoidHom.toContinuousMonoidHom e.symm
  let χ₁ := χ.comp eHom
  let idFwd : TateTwistPadicInt p χ i →ₗ[ℤ] TateTwistPadicInt p χ₁ i :=
    ((TateTwistPadicInt.toPadicInt (p := p) (χ := χ) (i := i)).trans
      (TateTwistPadicInt.toPadicInt (p := p) (χ := χ₁) (i := i)).symm).toLinearMap
  let idBwd : TateTwistPadicInt p χ₁ i →ₗ[ℤ] TateTwistPadicInt p χ i :=
    ((TateTwistPadicInt.toPadicInt (p := p) (χ := χ₁) (i := i)).trans
      (TateTwistPadicInt.toPadicInt (p := p) (χ := χ) (i := i)).symm).toLinearMap
  have hidFwd_toPadic (m : TateTwistPadicInt p χ i) :
      TateTwistPadicInt.toPadicInt (idFwd m) = TateTwistPadicInt.toPadicInt m :=
    (TateTwistPadicInt.toPadicInt (p := p) (χ := χ₁) (i := i)).apply_symm_apply _
  have hidBwd_toPadic (m : TateTwistPadicInt p χ₁ i) :
      TateTwistPadicInt.toPadicInt (idBwd m) = TateTwistPadicInt.toPadicInt m :=
    (TateTwistPadicInt.toPadicInt (p := p) (χ := χ) (i := i)).apply_symm_apply _
  have hcontF : Continuous idFwd :=
    (TateTwistPadicInt.continuous_toPadicInt_symm (p := p) (χ := χ₁) (i := i)).comp
      (TateTwistPadicInt.continuous_toPadicInt (p := p) (χ := χ) (i := i))
  have hcontB : Continuous idBwd :=
    (TateTwistPadicInt.continuous_toPadicInt_symm (p := p) (χ := χ) (i := i)).comp
      (TateTwistPadicInt.continuous_toPadicInt (p := p) (χ := χ₁) (i := i))
  have hsmulF (g : G₁) (m : TateTwistPadicInt p χ i) : idFwd (eHom g • m) = g • idFwd m := by
    apply TateTwistPadicInt.toPadicInt.injective
    rw [hidFwd_toPadic, TateTwistPadicInt.toPadicInt_smul, TateTwistPadicInt.toPadicInt_smul,
      hidFwd_toPadic]
    rfl
  have hsmulB (g : G₂) (m : TateTwistPadicInt p χ₁ i) :
      idBwd (eSymmHom g • m) = g • idBwd m := by
    apply TateTwistPadicInt.toPadicInt.injective
    rw [hidBwd_toPadic, TateTwistPadicInt.toPadicInt_smul, TateTwistPadicInt.toPadicInt_smul,
      hidBwd_toPadic]
    change ((χ (e (e.symm g)) ^ i : ℤ_[p]ˣ) : ℤ_[p]) * TateTwistPadicInt.toPadicInt m =
      ((χ g ^ i : ℤ_[p]ˣ) : ℤ_[p]) * TateTwistPadicInt.toPadicInt m
    rw [ContinuousMulEquiv.apply_symm_apply]
  let cF := contCochainComplexMap ℤ eHom idFwd hcontF hsmulF
  let cB := contCochainComplexMap ℤ eSymmHom idBwd hcontB hsmulB
  have hFB : cF ≫ cB = 𝟙 _ := by
    refine HomologicalComplex.hom_ext _ _ fun d ↦ ModuleCat.hom_ext ?_
    have hcomp : ((cF ≫ cB).f d).hom =
        (contCochainMap eSymmHom idBwd hcontB d).comp (contCochainMap eHom idFwd hcontF d) := by
      change (cB.f d).hom.comp (cF.f d).hom = _
      rw [contCochainComplexMap_f_hom, contCochainComplexMap_f_hom]
      rfl
    have hid : (contCochainMap eSymmHom idBwd hcontB d).comp (contCochainMap eHom idFwd hcontF d) =
        LinearMap.id := by
      refine LinearMap.ext fun c ↦ ContinuousMap.ext fun γ ↦ ?_
      rw [LinearMap.comp_apply, contCochainMap_apply, contCochainMap_apply, LinearMap.id_apply]
      have hγ : (fun j ↦ eHom (eSymmHom (γ j))) = γ :=
        funext fun j ↦ ContinuousMulEquiv.apply_symm_apply e (γ j)
      rw [hγ]
      exact TateTwistPadicInt.toPadicInt.injective (by rw [hidBwd_toPadic, hidFwd_toPadic])
    exact hcomp.trans hid
  have hBF : cB ≫ cF = 𝟙 _ := by
    refine HomologicalComplex.hom_ext _ _ fun d ↦ ModuleCat.hom_ext ?_
    have hcomp : ((cB ≫ cF).f d).hom =
        (contCochainMap eHom idFwd hcontF d).comp (contCochainMap eSymmHom idBwd hcontB d) := by
      change (cF.f d).hom.comp (cB.f d).hom = _
      rw [contCochainComplexMap_f_hom, contCochainComplexMap_f_hom]
      rfl
    have hid : (contCochainMap eHom idFwd hcontF d).comp (contCochainMap eSymmHom idBwd hcontB d) =
        LinearMap.id := by
      refine LinearMap.ext fun c ↦ ContinuousMap.ext fun γ ↦ ?_
      rw [LinearMap.comp_apply, contCochainMap_apply, contCochainMap_apply, LinearMap.id_apply]
      have hγ : (fun j ↦ eSymmHom (eHom (γ j))) = γ :=
        funext fun j ↦ ContinuousMulEquiv.symm_apply_apply e (γ j)
      rw [hγ]
      exact TateTwistPadicInt.toPadicInt.injective (by rw [hidFwd_toPadic, hidBwd_toPadic])
    exact hcomp.trans hid
  let fH := (HomologicalComplex.homologyMap cF k).hom.toAddMonoidHom
  let bH := (HomologicalComplex.homologyMap cB k).hom.toAddMonoidHom
  refine AddEquiv.ofBijective fH (Function.bijective_iff_has_inverse.2 ⟨bH, fun x ↦ ?_, fun y ↦ ?_⟩)
  · change ((HomologicalComplex.homologyMap cF k ≫ HomologicalComplex.homologyMap cB k).hom) x = x
    rw [← HomologicalComplex.homologyMap_comp, hFB, HomologicalComplex.homologyMap_id]; rfl
  · change ((HomologicalComplex.homologyMap cB k ≫ HomologicalComplex.homologyMap cF k).hom) y = y
    rw [← HomologicalComplex.homologyMap_comp, hBF, HomologicalComplex.homologyMap_id]; rfl

/-- **Jannsen–Milnor agreement over a finite field `K`**:
`H¹_cont(G_K, ℤ_p(i)) ≃+ lim_n H¹_cont(G_K, (ℤ / p^n ℤ)(i))` via `lim¹ H⁰ = 0`. -/
def contCohomologyOneFiniteFieldEquivLim (p : ℕ) [Fact p.Prime]
    (K : Type) [Field K] [Finite K] (hq : ¬ p ∣ Nat.card K) (i : ℤ) :
    contCohomology ℤ (AbsoluteGaloisGroup K)
      (TateTwistPadicInt p (finiteFieldCyclotomicChar p K hq) i) 1 ≃+
      ((tateTwistTower p (finiteFieldCyclotomicChar p K hq) i).cochainComplexTower.homology
        1).lim := by
  have (n : ℕ) : Finite (((tateTwistTower p
      (finiteFieldCyclotomicChar p K hq) i).cochainComplexTower.homology 0).obj (op n)) := by
    have : Finite (ContCohomology.H0 (AbsoluteGaloisGroup K)
        (TateTwistModPow p (finiteFieldCyclotomicChar p K hq) i n)) := Subtype.finite
    exact Finite.of_equiv _ (contCohomologyZeroEquiv (AbsoluteGaloisGroup K)
      (TateTwistModPow p (finiteFieldCyclotomicChar p K hq) i n)).symm.toEquiv
  exact tateTwistPadicIntContCohomologyEquivLim p (finiteFieldCyclotomicChar p K hq) i 0
    (isMittagLeffler_of_finite _)

/-- **Continuous `H¹` of `ℤ_p(i)` over a finite field `K`**: for `q = |K|` with `p ∤ q` and `i ≠ 0`,
`H¹_cont(G_K, ℤ_p(i)) ≃+ ℤ_[p] ⧸ Ideal.span {(q^i : ℤ_[p]) - 1}`. -/
def contCohomologyOneFiniteFieldEquivQuot (p : ℕ) [Fact p.Prime]
    (K : Type) [Field K] [Finite K] (hq : ¬ p ∣ Nat.card K) {i : ℤ} (hi : i ≠ 0) :
    contCohomology ℤ (AbsoluteGaloisGroup K)
      (TateTwistPadicInt p (finiteFieldCyclotomicChar p K hq) i) 1 ≃+
      (ℤ_[p] ⧸ Ideal.span {(((padicIntUnitOfNotDvd p hq ^ i : ℤ_[p]ˣ) : ℤ_[p]) - 1)}) :=
  have hq1 : 1 < Nat.card K := by
    let _ : Fintype K := Fintype.ofFinite K
    rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card
  have hu : padicIntUnitOfNotDvd p hq ^ i ≠ 1 := zpow_padicIntUnitOfNotDvd_ne_one p hq1 hq hi
  (contCohomologyTateTwistPadicIntCongr (finiteFieldAbsoluteGaloisEquivZHat K) p
      (zHatChar p (padicIntUnitOfNotDvd p hq)) i 1).symm.trans
    (contCohomologyOneZHatEquivQuot p (padicIntUnitOfNotDvd p hq) i hu)

/-- **Vanishing of `H²_cont(G_K, ℤ_p(i))`** over any finite field `K` with `p ∤ |K|` and every
twist `i : ℤ`. -/
theorem subsingleton_contCohomologyTwo_finiteField_tateTwistPadicInt (p : ℕ) [Fact p.Prime]
    (K : Type) [Field K] [Finite K] (hq : ¬ p ∣ Nat.card K) (i : ℤ) :
    Subsingleton (contCohomology ℤ (AbsoluteGaloisGroup K)
      (TateTwistPadicInt p (finiteFieldCyclotomicChar p K hq) i) 2) := by
  have := subsingleton_contCohomologyTwo_zHat_tateTwistPadicInt p (padicIntUnitOfNotDvd p hq) i
  exact (contCohomologyTateTwistPadicIntCongr (finiteFieldAbsoluteGaloisEquivZHat K) p
    (zHatChar p (padicIntUnitOfNotDvd p hq)) i 2).symm.injective.subsingleton

end ZHatAndFiniteField

/-! ## Section 2: Concrete Instantiated Finite-Field Sanity Witnesses -/

section SanityWitnesses

/-- Concrete witness over `𝔽_5` (`ZMod 5`) for `p = 3` and twist `i = 1`: since `5^1 - 1 = 4` is a
`3`-adic unit, `H¹_cont(G_{𝔽_5}, ℤ_3(1)) = 0`. -/
theorem finiteField_zmodFive_h1_padicThree_one_subsingleton :
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    Subsingleton (contCohomology ℤ (AbsoluteGaloisGroup (ZMod 5))
      (TateTwistPadicInt 3 (finiteFieldCyclotomicChar 3 (ZMod 5) (by
        rw [Nat.card_zmod]; decide)) 1) 1) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  dsimp only
  have hq : ¬ (3 : ℕ) ∣ Nat.card (ZMod 5) := by rw [Nat.card_zmod]; decide
  have heq := contCohomologyOneFiniteFieldEquivQuot 3 (ZMod 5) hq (i := 1) (by decide)
  have hunit : IsUnit ((((padicIntUnitOfNotDvd 3 hq ^ (1 : ℤ) : ℤ_[3]ˣ) : ℤ_[3]) - 1)) := by
    rw [zpow_one, coe_padicIntUnitOfNotDvd, Nat.card_zmod]
    have h4 : ((5 : ℕ) : ℤ_[3]) - 1 = ((4 : ℕ) : ℤ_[3]) := by norm_num
    rw [h4]
    exact PadicInt.isUnit_natCast_iff.2 (by decide)
  have htop : Ideal.span {(((padicIntUnitOfNotDvd 3 hq ^ (1 : ℤ) : ℤ_[3]ˣ) : ℤ_[3]) - 1)} = ⊤ :=
    Ideal.span_singleton_eq_top.2 hunit
  have hsub : Subsingleton (ℤ_[3] ⧸
      Ideal.span {(((padicIntUnitOfNotDvd 3 hq ^ (1 : ℤ) : ℤ_[3]ˣ) : ℤ_[3]) - 1)}) := by
    rw [htop]; infer_instance
  exact heq.injective.subsingleton

/-- Concrete nontrivial witness over `𝔽_5` (`ZMod 5`) for `p = 3` and twist `i = 2`: since
`5^2 - 1 = 24 = 3 · 8`, `Nat.card (H¹_cont(G_{𝔽_5}, ℤ_3(2))) = 3`. -/
theorem finiteField_zmodFive_h1_padicThree_two_card :
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    Nat.card (contCohomology ℤ (AbsoluteGaloisGroup (ZMod 5))
      (TateTwistPadicInt 3 (finiteFieldCyclotomicChar 3 (ZMod 5) (by
        rw [Nat.card_zmod]; decide)) 2) 1) = 3 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  dsimp only
  have hq : ¬ (3 : ℕ) ∣ Nat.card (ZMod 5) := by rw [Nat.card_zmod]; decide
  set c : ℤ_[3] := (((padicIntUnitOfNotDvd 3 hq ^ (2 : ℤ) : ℤ_[3]ˣ) : ℤ_[3]) - 1)
  have hc_eq : c = (24 : ℤ_[3]) := by
    change (((padicIntUnitOfNotDvd 3 hq : ℤ_[3]ˣ) : ℤ_[3]) ^ 2) - 1 = (24 : ℤ_[3])
    rw [coe_padicIntUnitOfNotDvd, Nat.card_zmod]
    norm_num
  have hc_ne : c ≠ 0 := by rw [hc_eq]; norm_num
  have hc_val : c.valuation = 1 := by
    rw [hc_eq]
    have h24 : (24 : ℤ_[3]) = ((3 : ℕ) : ℤ_[3]) ^ 1 * ((8 : ℕ) : ℤ_[3]) := by norm_num
    have h8u : IsUnit ((8 : ℕ) : ℤ_[3]) := PadicInt.isUnit_natCast_iff.2 (by decide)
    have hval1 : (((3 : ℕ) : ℤ_[3]) ^ 1 * ((8 : ℕ) : ℤ_[3])).valuation = 1 := by
      rw [PadicInt.valuation_mul (by norm_num) (by norm_num), PadicInt.valuation_pow,
        PadicInt.valuation_p, mul_one, PadicInt.valuation_eq_zero_of_isUnit h8u, add_zero]
    rw [h24, hval1]
  have heq := contCohomologyOneFiniteFieldEquivQuot 3 (ZMod 5) hq (i := 2) (by decide)
  rw [Nat.card_congr heq.toEquiv, PadicInt.natCard_quotient_span hc_ne, hc_val, pow_one]

/-- Concrete `H²` vanishing witness over `𝔽_5` (`ZMod 5`) for `p = 3` and every twist `i : ℤ`. -/
theorem finiteField_zmodFive_h2_padicThree_subsingleton (i : ℤ) :
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    Subsingleton (contCohomology ℤ (AbsoluteGaloisGroup (ZMod 5))
      (TateTwistPadicInt 3 (finiteFieldCyclotomicChar 3 (ZMod 5) (by
        rw [Nat.card_zmod]; decide)) i) 2) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  dsimp only
  exact subsingleton_contCohomologyTwo_finiteField_tateTwistPadicInt 3 (ZMod 5) _ i

end SanityWitnesses

end PaperLib.NumberTheory.JannsenCohomology

end
