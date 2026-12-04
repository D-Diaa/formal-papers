/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.KTheory.KaroubiVillamayor.MooreHomotopy
public import PaperLib.NumberTheory.Iwasawa.EtalePoitouTate.PadicSecondNakayama
public import PaperLib.NumberTheory.Iwasawa.GarlandQuillenK2.TameResidueExactness
public import PaperLib.NumberTheory.Iwasawa.SouleChernStability.RepresentationChernControl
public import PaperLib.NumberTheory.Iwasawa.SouleGaloisReduction.PrimesAboveReduction
public import PaperLib.NumberTheory.Iwasawa.QuillenChernSurjection.BassTateFg
public import PaperLib.NumberTheory.Iwasawa.QuillenChernSurjection.TameChernSurj
public import PaperLib.NumberTheory.Iwasawa.SouleTwistSurj.TateTwistSurj
public import PaperLib.NumberTheory.Iwasawa.SouleVoronoiNerve.HermiteOrbitBound

import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.RingTheory.Nakayama

/-!
# $\ell$-Adic Tensor, Nakayama, and Factorial-Cokernel Descent on Étale Cohomology

Develops under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`, `0` megatheorems)
the $\ell$-adic tensor-product, projective-limit, prime-above-$\ell$ residue coprimality,
$\mathbb{Z}_\ell$-Nakayama factorial-cokernel descent, scalar-filtration cardinality bounds, and
minimal-locus étale degree-$2$ cohomology carriers underlying Soulé's cyclotomic étale Chern
homomorphisms:

1. **Projective Limits and Primary $\mathbb{Z}_\ell$-Tensor Descent**:
   `ProjLimAddGroup`, `surjective_tmul_and_card`, and `surjective_projLim_of_finite`.
2. **Prime-Above-$\ell$ Ramification Bounds and Coprime-Index Cokernel Descent**:
   `primeAboveLocus`, `primeAboveLocus_eq_primesAboveSet`, `primeAboveLocus_finite_and_card_le`,
   `coprime_pow_sub_one_of_mem_primeAboveLocus`, and `hasFactorialCoker_of_coprime_index`.
3. **$\mathbb{Z}_r$-Nakayama Factorial-Cokernel Descent and Large-Prime Surjectivity**:
   `isUnit_padic_coprime`, `pow_coprime_unit`, `smul_eq_appr_nsmul`, `padicRangeSubmod`,
   `finite_of_pow_torsion`, `nakayama_coker_descent`, and `surj_vanish_of_lt`.
4. **Scalar Filtration and Factorial-Cokernel Logarithmic Bounds**:
   `finite_and_log_le_of_hasFactorialCoker` and `hasFactorialCoker_iff_isSouleChern`.
5. **Minimal-Locus Étale $H^2$ Carriers, Mod-$\ell$ Quotient Bound, and $K_2$ Synthesis**:
   `MinLocusPadicH2`, `MinLocusModOneH2`, `minLocusModQuotToModOne`,
   `injective_minLocusModQuotToModOne`, `finite_and_natCard_modQuot_padicH2_le`, and
   `finite_algebraicK2_of_tameExact_and_torsion`.
-/

public noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
open TauCeti TauCeti.ContCohomology PaperLib.NumberTheory.Iwasawa
  PaperLib.NumberTheory.Iwasawa.CyclotomicTwist
open PaperLib.NumberTheory.Iwasawa.VoronoiCellTorsion.BorelSerreCompact
open PaperLib.NumberTheory.Iwasawa.EtalePoitouTate.PadicSecondNakayama
open PaperLib.NumberTheory.Iwasawa.GarlandQuillenK2.TameResidueExactness
open PaperLib.NumberTheory.Iwasawa.SouleChernStability.RepresentationChernControl
open PaperLib.NumberTheory.Iwasawa.SouleGaloisReduction.PrimesAboveReduction
open PaperLib.Algebra.KTheory.KaroubiVillamayor.MooreHomotopy
open scoped BigOperators NumberField TensorProduct Topology
open scoped PaperLib.NumberTheory.Iwasawa.EtalePoitouTate.PadicSecondNakayama

open PaperLib

namespace PaperLib.NumberTheory.Iwasawa.SouleChern.PadicCokerDescent
open PaperLib.Algebra.KTheory (AlgebraicK2)

attribute [local instance]
  Iwasawa.CyclotomicTwist.ModPowTateTwist.instAddCommGroup
  Iwasawa.CyclotomicTwist.ModPowTateTwist.instTopologicalSpace
  Iwasawa.CyclotomicTwist.ModPowTateTwist.instDiscreteTopology
  Iwasawa.CyclotomicTwist.ModPowTateTwist.instIsTopologicalAddGroup
  Iwasawa.CyclotomicTwist.ModPowTateTwist.instFinite
  Iwasawa.CyclotomicTwist.ModPowTateTwist.instSMulG
  Iwasawa.CyclotomicTwist.ModPowTateTwist.instDistribMulActionG
  Iwasawa.CyclotomicTwist.ModPowTateTwist.instContinuousSMulG

universe u v

/-! ### 1. Projective Limits and Primary $\mathbb{Z}_\ell$-Tensor Descent -/

/-- Projective limit `{x : ∀ m, H m // ∀ m, r m (x (m + 1)) = x m}` of an inverse system of
abelian groups (`\label{def:sc-pcd-projlim}`). -/
structure ProjLimAddGroup (H : ℕ → Type u) [∀ m, AddCommGroup (H m)]
    (r : ∀ m, H (m + 1) →+ H m) : Type u where
  /-- Underlying compatible thread. -/
  val : ∀ m, H m
  /-- Compatibility across transition homomorphisms. -/
  compat : ∀ m, r m (val (m + 1)) = val m

namespace ProjLimAddGroup

variable {H : ℕ → Type u} [∀ m, AddCommGroup (H m)] {r : ∀ m, H (m + 1) →+ H m}

/-- Extensionality for `ProjLimAddGroup` (`\label{def:sc-pcd-projlim}`). -/
@[ext]
theorem ext {x y : ProjLimAddGroup H r} (h : ∀ m, x.val m = y.val m) : x = y := by
  cases x
  cases y
  congr
  exact funext h

/-- Levelwise abelian group structure on `ProjLimAddGroup H r`
(`\label{def:sc-pcd-projlim}`). -/
instance instAddCommGroup : AddCommGroup (ProjLimAddGroup H r) where
  zero := ⟨fun _ ↦ 0, fun m ↦ (r m).map_zero⟩
  add x y := ⟨fun m ↦ x.val m + y.val m,
    fun m ↦ by rw [(r m).map_add, x.compat m, y.compat m]⟩
  neg x := ⟨fun m ↦ -x.val m, fun m ↦ by rw [(r m).map_neg, x.compat m]⟩
  sub x y := ⟨fun m ↦ x.val m - y.val m,
    fun m ↦ by rw [(r m).map_sub, x.compat m, y.compat m]⟩
  nsmul n x := ⟨fun m ↦ n • x.val m,
    fun m ↦ by rw [(r m).map_nsmul, x.compat m]⟩
  zsmul n x := ⟨fun m ↦ n • x.val m,
    fun m ↦ by rw [(r m).map_zsmul, x.compat m]⟩
  add_assoc a b c := ext fun _ ↦ add_assoc _ _ _
  zero_add a := ext fun _ ↦ zero_add _
  add_zero a := ext fun _ ↦ add_zero _
  neg_add_cancel a := ext fun _ ↦ neg_add_cancel _
  add_comm a b := ext fun _ ↦ add_comm _ _
  sub_eq_add_neg a b := ext fun _ ↦ sub_eq_add_neg _ _
  nsmul_zero a := ext fun _ ↦ zero_nsmul _
  nsmul_succ n a := ext fun _ ↦ succ_nsmul _ n
  zsmul_zero' a := ext fun _ ↦ zero_zsmul _
  zsmul_succ' n a := ext fun _ ↦ SubNegMonoid.zsmul_succ' n _
  zsmul_neg' n a := ext fun _ ↦ SubNegMonoid.zsmul_neg' n _

/-- Evaluation homomorphism `ProjLimAddGroup H r →+ H m` at level `m`
(`\label{def:sc-pcd-projlim}`). -/
@[expose]
def evalHom (m : ℕ) : ProjLimAddGroup H r →+ H m where
  toFun x := x.val m
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Evaluation rule for `ProjLimAddGroup.evalHom` (`\label{def:sc-pcd-projlim}`). -/
@[simp]
theorem evalHom_apply (m : ℕ) (x : ProjLimAddGroup H r) :
    evalHom m x = x.val m :=
  rfl

end ProjLimAddGroup

private def nsmulKer (m : ℕ) (A : Type u) [AddCommGroup A] : AddSubgroup A where
  carrier := {a : A | m • a = 0}
  zero_mem' := smul_zero m
  add_mem' {a b} ha hb := by
    change m • (a + b) = 0
    rw [nsmul_add, ha, hb, add_zero]
  neg_mem' {a} ha := by
    change m • (-a) = 0
    rw [smul_neg, ha, neg_zero]

private theorem card_primary_ker (ℓ : ℕ) [Fact ℓ.Prime] (A : Type u) [AddCommGroup A] [Finite A] :
    let N := Nat.card A
    let v := padicValNat ℓ N
    let q := N.divMaxPow ℓ
    (∃ (pℓ : A →+ ↥(nsmulKer (ℓ ^ v) A)) (pq : A →+ ↥(nsmulKer q A)),
      (∀ a : A, (pℓ a).1 + (pq a).1 = a) ∧
      (∀ x : ↥(nsmulKer (ℓ ^ v) A), pℓ x.1 = x)) ∧
    Nat.card ↥(nsmulKer (ℓ ^ v) A) = ℓ ^ v := by
  have hprime : ℓ.Prime := Fact.out
  have hN_pos : 0 < Nat.card A := Nat.card_pos
  set N := Nat.card A
  set v := padicValNat ℓ N
  set q := N.divMaxPow ℓ
  have hN_eq : q * ℓ ^ v = N := Nat.divMaxPow_mul_pow_padicValNat ℓ N
  have hnot_dvd : ¬ ℓ ∣ q := Nat.not_dvd_divMaxPow hprime.one_lt hN_pos.ne'
  have hcop_ℓq : Nat.Coprime ℓ q := hprime.coprime_iff_not_dvd.mpr hnot_dvd
  have hcop_pow : Nat.Coprime (ℓ ^ v) q := hcop_ℓq.pow_left v
  let uℤ : ℤ := Int.gcdA (ℓ ^ v : ℤ) (q : ℤ)
  let wℤ : ℤ := Int.gcdB (ℓ ^ v : ℤ) (q : ℤ)
  have hbez : (ℓ ^ v : ℤ) * uℤ + (q : ℤ) * wℤ = 1 := by
    have hgcd := Int.gcd_eq_gcd_ab (ℓ ^ v : ℤ) (q : ℤ)
    have h1 : Int.gcd (ℓ ^ v : ℤ) (q : ℤ) = 1 := by
      change Nat.gcd (ℓ ^ v) q = 1
      exact hcop_pow
    rw [h1, Nat.cast_one] at hgcd
    exact hgcd.symm
  have hN_ann : ∀ a : A, (N : ℤ) • a = 0 := by
    intro a
    rw [natCast_zsmul]
    exact card_nsmul_eq_zero'
  have hpℓ_mem : ∀ a : A, ((q : ℤ) * wℤ) • a ∈ nsmulKer (ℓ ^ v) A := by
    intro a
    change (ℓ ^ v) • (((q : ℤ) * wℤ) • a) = 0
    rw [← natCast_zsmul, ← mul_zsmul]
    have hmul : ((ℓ ^ v : ℕ) : ℤ) * ((q : ℤ) * wℤ) = wℤ * (N : ℤ) := by
      rw [← hN_eq]
      push_cast
      ring
    rw [hmul, mul_zsmul, hN_ann a, smul_zero]
  have hpq_mem : ∀ a : A, ((ℓ ^ v : ℤ) * uℤ) • a ∈ nsmulKer q A := by
    intro a
    change q • (((ℓ ^ v : ℤ) * uℤ) • a) = 0
    rw [← natCast_zsmul, ← mul_zsmul]
    have hmul : (q : ℤ) * ((ℓ ^ v : ℤ) * uℤ) = uℤ * (N : ℤ) := by
      rw [← hN_eq]
      push_cast
      ring
    rw [hmul, mul_zsmul, hN_ann a, smul_zero]
  let pℓ : A →+ ↥(nsmulKer (ℓ ^ v) A) :=
    AddMonoidHom.mk' (fun a ↦ ⟨((q : ℤ) * wℤ) • a, hpℓ_mem a⟩) fun a b ↦
      Subtype.ext (zsmul_add a b ((q : ℤ) * wℤ))
  let pq : A →+ ↥(nsmulKer q A) :=
    AddMonoidHom.mk' (fun a ↦ ⟨((ℓ ^ v : ℤ) * uℤ) • a, hpq_mem a⟩) fun a b ↦
      Subtype.ext (zsmul_add a b ((ℓ ^ v : ℤ) * uℤ))
  have hsum : ∀ a : A, (pℓ a).1 + (pq a).1 = a := by
    intro a
    change ((q : ℤ) * wℤ) • a + ((ℓ ^ v : ℤ) * uℤ) • a = a
    rw [← add_zsmul, add_comm, hbez, one_zsmul]
  have hpℓ_id : ∀ x : ↥(nsmulKer (ℓ ^ v) A), pℓ x.1 = x := by
    intro x
    apply Subtype.ext
    change ((q : ℤ) * wℤ) • x.1 = x.1
    have hqw : (q : ℤ) * wℤ = 1 - uℤ * ((ℓ ^ v : ℕ) : ℤ) := by
      have hb : ((ℓ ^ v : ℕ) : ℤ) * uℤ + (q : ℤ) * wℤ = 1 := by
        simpa only [Nat.cast_pow] using hbez
      linarith
    rw [hqw, sub_zsmul, one_zsmul, mul_zsmul, natCast_zsmul, x.2, smul_zero, neg_zero, add_zero]
  have hpℓ_pq : ∀ y : ↥(nsmulKer q A), pℓ y.1 = 0 := by
    intro y
    apply Subtype.ext
    change ((q : ℤ) * wℤ) • y.1 = 0
    rw [mul_comm, mul_zsmul, natCast_zsmul, y.2, smul_zero]
  have hpq_pℓ : ∀ x : ↥(nsmulKer (ℓ ^ v) A), pq x.1 = 0 := by
    intro x
    apply Subtype.ext
    change ((ℓ ^ v : ℤ) * uℤ) • x.1 = 0
    have hcast : ((ℓ ^ v : ℤ) * uℤ) = uℤ * ((ℓ ^ v : ℕ) : ℤ) := by
      push_cast
      ring
    rw [hcast, mul_zsmul, natCast_zsmul, x.2, smul_zero]
  have hpq_id : ∀ y : ↥(nsmulKer q A), pq y.1 = y := by
    intro y
    apply Subtype.ext
    change ((ℓ ^ v : ℤ) * uℤ) • y.1 = y.1
    have hlu : (ℓ ^ v : ℤ) * uℤ = 1 - wℤ * (q : ℤ) := by linarith
    rw [hlu, sub_zsmul, one_zsmul, mul_zsmul, natCast_zsmul, y.2, smul_zero, neg_zero, add_zero]
  let equivProd : (↥(nsmulKer (ℓ ^ v) A) × ↥(nsmulKer q A)) ≃ A :=
    { toFun := fun xy ↦ xy.1.1 + xy.2.1
      invFun := fun a ↦ (pℓ a, pq a)
      left_inv := fun ⟨x, y⟩ ↦ by
        apply Prod.ext
        · dsimp only
          rw [map_add, hpℓ_id x, hpℓ_pq y, add_zero]
        · dsimp only
          rw [map_add, hpq_pℓ x, hpq_id y, zero_add]
      right_inv := hsum }
  have _ : Finite ↥(nsmulKer (ℓ ^ v) A) := Subtype.finite
  have _ : Finite ↥(nsmulKer q A) := Subtype.finite
  have hcard_mul : Nat.card ↥(nsmulKer (ℓ ^ v) A) * Nat.card ↥(nsmulKer q A) = ℓ ^ v * q := by
    rw [← Nat.card_prod, Nat.card_congr equivProd, mul_comm, hN_eq]
  have hPℓ : IsAddPGroup ℓ ↥(nsmulKer (ℓ ^ v) A) := fun x ↦ ⟨v, Subtype.ext x.2⟩
  obtain ⟨k, hk⟩ := hPℓ.exists_card_eq
  have hPq : IsAddPGroup q ↥(nsmulKer q A) := fun y ↦ ⟨1, by
    rw [pow_one]
    exact Subtype.ext y.2⟩
  obtain ⟨m, hm⟩ := hPq.exists_card_dvd_pow
  have hcop_Aq : Nat.Coprime ℓ (Nat.card ↥(nsmulKer q A)) :=
    (hcop_ℓq.pow_right m).coprime_dvd_right hm
  rw [hk] at hcard_mul
  have hdvd₁ : ℓ ^ k ∣ ℓ ^ v :=
    (hcop_ℓq.pow_left k).dvd_of_dvd_mul_right ⟨Nat.card ↥(nsmulKer q A), hcard_mul.symm⟩
  have hdvd₂ : ℓ ^ v ∣ ℓ ^ k :=
    (hcop_Aq.pow_left v).dvd_of_dvd_mul_right ⟨q, hcard_mul⟩
  exact ⟨⟨pℓ, pq, hsum, hpℓ_id⟩, hk.trans (Nat.dvd_antisymm hdvd₁ hdvd₂)⟩

/-- Primary `1 ⊗ ·` surjectivity, finiteness, and `ℓ`-adic cardinality formula on `ℤ_[ℓ] ⊗[ℤ] A`
for any finite abelian group `A` (`\label{thm:sc-pcd-tensor}`). -/
theorem surjective_tmul_and_card (ℓ : ℕ) [Fact ℓ.Prime] (A : Type u)
    [AddCommGroup A] [Finite A] :
    Function.Surjective (fun a : A ↦ (1 : ℤ_[ℓ]) ⊗ₜ[ℤ] a) ∧
      Finite (ℤ_[ℓ] ⊗[ℤ] A) ∧
      Nat.card (ℤ_[ℓ] ⊗[ℤ] A) = ℓ ^ padicValNat ℓ (Nat.card A) := by
  have hprime : ℓ.Prime := Fact.out
  have hN_pos : 0 < Nat.card A := Nat.card_pos
  set N := Nat.card A
  set v := padicValNat ℓ N
  set q := N.divMaxPow ℓ
  have hN_eq : q * ℓ ^ v = N := Nat.divMaxPow_mul_pow_padicValNat ℓ N
  have hnot_dvd : ¬ ℓ ∣ q := Nat.not_dvd_divMaxPow hprime.one_lt hN_pos.ne'
  obtain ⟨⟨pℓ, pq, hsum, hpℓ_id⟩, hcard_Aℓ⟩ := card_primary_ker ℓ A
  have hunit_q : IsUnit (q : ℤ_[ℓ]) := by
    rw [PadicInt.isUnit_iff]
    have hle : ‖(q : ℤ_[ℓ])‖ ≤ 1 := PadicInt.norm_le_one (q : ℤ_[ℓ])
    have hnot_lt : ¬ ‖((q : ℤ) : ℤ_[ℓ])‖ < 1 := by
      rw [PadicInt.norm_int_lt_one_iff_dvd]
      exact Int.ofNat_dvd.not.mpr hnot_dvd
    rw [Int.cast_natCast] at hnot_lt
    exact le_antisymm hle (not_lt.mp hnot_lt)
  obtain ⟨uq, huq⟩ := hunit_q.exists_left_inv
  have hkill_q : ∀ (z : ℤ_[ℓ]) (y : ↥(nsmulKer q A)), z ⊗ₜ[ℤ] y.1 = 0 := by
    intro z y
    have hz : z = (q : ℤ) • (z * uq) := by
      rw [natCast_zsmul, ← Nat.cast_smul_eq_nsmul ℤ_[ℓ] q (z * uq), smul_eq_mul]
      calc z = z * 1 := (mul_one z).symm
        _ = z * (uq * (q : ℤ_[ℓ])) := by rw [huq]
        _ = (q : ℤ_[ℓ]) * (z * uq) := by ring
    conv_lhs => rw [hz]
    rw [TensorProduct.smul_tmul, natCast_zsmul, y.2, TensorProduct.tmul_zero]
  have hkill_pow : ∀ (r : ℤ_[ℓ]) (a : A), (r * (ℓ : ℤ_[ℓ]) ^ v) ⊗ₜ[ℤ] a = 0 := by
    intro r a
    have hr : r * (ℓ : ℤ_[ℓ]) ^ v = (N : ℤ) • (r * uq) := by
      rw [natCast_zsmul, ← Nat.cast_smul_eq_nsmul ℤ_[ℓ] N (r * uq), smul_eq_mul, ← hN_eq,
        Nat.cast_mul, Nat.cast_pow]
      calc r * (ℓ : ℤ_[ℓ]) ^ v = r * 1 * (ℓ : ℤ_[ℓ]) ^ v := by rw [mul_one]
        _ = r * (uq * (q : ℤ_[ℓ])) * (ℓ : ℤ_[ℓ]) ^ v := by rw [huq]
        _ = ((q : ℤ_[ℓ]) * (ℓ : ℤ_[ℓ]) ^ v) * (r * uq) := by ring
    rw [hr, TensorProduct.smul_tmul, natCast_zsmul, card_nsmul_eq_zero', TensorProduct.tmul_zero]
  let ι : A →+ (ℤ_[ℓ] ⊗[ℤ] A) := (TensorProduct.mk ℤ ℤ_[ℓ] A 1).toAddMonoidHom
  have hsurj : Function.Surjective (fun a : A ↦ (1 : ℤ_[ℓ]) ⊗ₜ[ℤ] a) := by
    intro t
    change ∃ a : A, ι a = t
    refine TensorProduct.inductionOn t ?_ ?_
    · intro x a
      let m : ℕ := x.appr v
      have happr := PadicInt.appr_spec v x
      obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp happr
      have hx : x = (m : ℤ_[ℓ]) + r * (ℓ : ℤ_[ℓ]) ^ v := by
        calc x = x - (m : ℤ_[ℓ]) + (m : ℤ_[ℓ]) := (sub_add_cancel x (m : ℤ_[ℓ])).symm
          _ = (ℓ : ℤ_[ℓ]) ^ v * r + (m : ℤ_[ℓ]) := by rw [hr]
          _ = (m : ℤ_[ℓ]) + r * (ℓ : ℤ_[ℓ]) ^ v := by ring
      refine ⟨m • a, ?_⟩
      change (1 : ℤ_[ℓ]) ⊗ₜ[ℤ] (m • a) = x ⊗ₜ[ℤ] a
      conv_rhs => rw [hx]
      rw [TensorProduct.add_tmul, hkill_pow r a, add_zero]
      have hcast : (m : ℤ_[ℓ]) = (m : ℤ) • (1 : ℤ_[ℓ]) := by
        rw [natCast_zsmul, nsmul_one]
      rw [hcast, TensorProduct.smul_tmul, natCast_zsmul]
    · rintro t₁ t₂ ⟨a₁, rfl⟩ ⟨a₂, rfl⟩
      exact ⟨a₁ + a₂, ι.map_add a₁ a₂⟩
  have _ : Finite (ℤ_[ℓ] ⊗[ℤ] A) := Finite.of_surjective _ hsurj
  have _ : NeZero (ℓ ^ v) := ⟨pow_ne_zero v hprime.ne_zero⟩
  have hmod_nsmul : ∀ (m : ℕ) (x : ↥(nsmulKer (ℓ ^ v) A)), (m % (ℓ ^ v)) • x = m • x := by
    intro m x
    have hdiv := Nat.div_add_mod m (ℓ ^ v)
    conv_rhs => rw [← hdiv]
    have hx0 : (ℓ ^ v) • x = 0 := Subtype.ext x.2
    rw [add_nsmul, mul_nsmul, hx0, smul_zero, zero_add]
  let inner : ℤ_[ℓ] → A →ₗ[ℤ] ↥(nsmulKer (ℓ ^ v) A) := fun z ↦
    (AddMonoidHom.mk' (fun a ↦ (PadicInt.toZModPow v z).val • pℓ a) fun a b ↦ by
      rw [map_add, smul_add]).toIntLinearMap
  let B : ℤ_[ℓ] →ₗ[ℤ] A →ₗ[ℤ] ↥(nsmulKer (ℓ ^ v) A) :=
    (AddMonoidHom.mk' inner fun z₁ z₂ ↦ by
      apply LinearMap.ext
      intro a
      rw [LinearMap.add_apply]
      change (PadicInt.toZModPow v (z₁ + z₂)).val • pℓ a =
        (PadicInt.toZModPow v z₁).val • pℓ a + (PadicInt.toZModPow v z₂).val • pℓ a
      rw [map_add, ZMod.val_add, hmod_nsmul, add_nsmul]).toIntLinearMap
  let Φ : (ℤ_[ℓ] ⊗[ℤ] A) →ₗ[ℤ] ↥(nsmulKer (ℓ ^ v) A) := TensorProduct.lift B
  let j : ↥(nsmulKer (ℓ ^ v) A) → (ℤ_[ℓ] ⊗[ℤ] A) := fun x ↦ (1 : ℤ_[ℓ]) ⊗ₜ[ℤ] x.1
  have hleft : Function.LeftInverse Φ j := by
    intro x
    change TensorProduct.lift B ((1 : ℤ_[ℓ]) ⊗ₜ[ℤ] x.1) = x
    rw [TensorProduct.lift.tmul]
    change (PadicInt.toZModPow v 1).val • pℓ x.1 = x
    rw [map_one]
    have hval1 : (1 : ZMod (ℓ ^ v)).val = 1 % (ℓ ^ v) := by
      rw [← Nat.cast_one]
      exact ZMod.val_natCast (ℓ ^ v) 1
    rw [hval1, hmod_nsmul 1 (pℓ x.1), one_smul, hpℓ_id x]
  have hj_surj : Function.Surjective j := by
    intro t
    obtain ⟨a, rfl⟩ := hsurj t
    refine ⟨pℓ a, ?_⟩
    change (1 : ℤ_[ℓ]) ⊗ₜ[ℤ] (pℓ a).1 = (1 : ℤ_[ℓ]) ⊗ₜ[ℤ] a
    conv_rhs => rw [← hsum a]
    rw [TensorProduct.tmul_add, hkill_q 1 (pq a), add_zero]
  have hj_bij : Function.Bijective j := ⟨hleft.injective, hj_surj⟩
  have hcard : Nat.card (ℤ_[ℓ] ⊗[ℤ] A) = ℓ ^ v := by
    rw [← Nat.card_congr (Equiv.ofBijective j hj_bij), hcard_Aℓ]
  exact ⟨hsurj, inferInstance, hcard⟩

private theorem nonempty_iInter_antitone_finset {A : Type u} :
    ∀ (k : ℕ) (S : ℕ → Finset A), Antitone S → (∀ m, (S m).Nonempty) → (S 0).card ≤ k →
      ∃ a : A, ∀ m, a ∈ S m := by
  intro k
  induction k with
  | zero =>
    intro S _ hne hle
    exact absurd (hne 0).card_pos (not_lt_of_ge hle)
  | succ k ih =>
    intro S hanti hne hle
    by_cases hall : ∀ m, S m = S 0
    · obtain ⟨a, ha⟩ := hne 0
      refine ⟨a, fun m ↦ ?_⟩
      rw [hall m]
      exact ha
    · push Not at hall
      obtain ⟨m₁, hm₁⟩ := hall
      have hssub : S m₁ ⊂ S 0 := ssubset_iff_subset_ne.mpr ⟨hanti (Nat.zero_le m₁), hm₁⟩
      have hcard_lt : (S m₁).card < (S 0).card := Finset.card_lt_card hssub
      have hanti' : Antitone (fun n ↦ S (m₁ + n)) :=
        fun n₁ n₂ hn ↦ hanti (Nat.add_le_add_left hn m₁)
      have hne' : ∀ n, (S (m₁ + n)).Nonempty := fun n ↦ hne (m₁ + n)
      have hle' : (S (m₁ + 0)).card ≤ k := by
        rw [Nat.add_zero]
        exact Nat.lt_succ_iff.mp (lt_of_lt_of_le hcard_lt hle)
      obtain ⟨a, ha⟩ := ih (fun n ↦ S (m₁ + n)) hanti' hne' hle'
      exact ⟨a, fun m ↦ hanti (Nat.le_add_left m m₁) (ha m)⟩

/-- Surjectivity onto `ProjLimAddGroup H r` of any compatible tower of surjective homomorphisms
from a finite abelian group `A` (`\label{thm:sc-pcd-tensor}`). -/
theorem surjective_projLim_of_finite {A : Type u} [AddCommGroup A] [Finite A]
    {H : ℕ → Type u} [∀ m, AddCommGroup (H m)]
    {r : ∀ m, H (m + 1) →+ H m} (c : ∀ m, A →+ H m)
    (hc : ∀ m, (r m).comp (c (m + 1)) = c m)
    (hsurj : ∀ m, Function.Surjective (c m)) :
    Function.Surjective
      ({ toFun := fun a ↦ ⟨fun m ↦ c m a, fun m ↦ DFunLike.congr_fun (hc m) a⟩
         map_zero' := ProjLimAddGroup.ext fun m ↦ (c m).map_zero
         map_add' := fun a b ↦ ProjLimAddGroup.ext fun m ↦ (c m).map_add a b } :
        A →+ ProjLimAddGroup H r) := by
  classical
  cases nonempty_fintype A
  intro y
  let S : ℕ → Finset A := fun m ↦ Finset.univ.filter fun a ↦ c m a = y.val m
  have hne : ∀ m, (S m).Nonempty := by
    intro m
    obtain ⟨a, ha⟩ := hsurj m (y.val m)
    exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩⟩
  have hstep : ∀ m, S (m + 1) ⊆ S m := by
    intro m a ha
    have ha' : c (m + 1) a = y.val (m + 1) := (Finset.mem_filter.mp ha).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ a, ?_⟩
    rw [← DFunLike.congr_fun (hc m) a, AddMonoidHom.comp_apply, ha', y.compat m]
  have hanti : Antitone S := antitone_nat_of_succ_le hstep
  obtain ⟨a, ha⟩ := nonempty_iInter_antitone_finset (S 0).card S hanti hne le_rfl
  refine ⟨a, ProjLimAddGroup.ext fun m ↦ ?_⟩
  exact (Finset.mem_filter.mp (ha m)).2

/-! ### 2. Prime-Above-$\ell$ Ramification Bounds and Coprime-Index Cokernel Descent -/

/-- Set of height-one prime ideals of `𝓞 F` lying above a rational integer `ℓ`
(`\label{def:sc-pcd-primes}`). -/
@[expose]
def primeAboveLocus (F : Type u) [Field F] (ℓ : ℕ) :
    Set (HeightOneSpectrum (𝓞 F)) :=
  {v : HeightOneSpectrum (𝓞 F) | (ℓ : 𝓞 F) ∈ v.asIdeal}

/-- Membership characterization for `primeAboveLocus F ℓ` (`\label{def:sc-pcd-primes}`). -/
@[simp]
theorem mem_primeAboveLocus_iff {F : Type u} [Field F] {ℓ : ℕ}
    {v : HeightOneSpectrum (𝓞 F)} :
    v ∈ primeAboveLocus F ℓ ↔ (ℓ : 𝓞 F) ∈ v.asIdeal :=
  Iff.rfl

/-- Exact equality `primeAboveLocus F ℓ = Iwasawa.primesAboveSet F ℓ`
(`\label{def:sc-pcd-primes}`). -/
theorem primeAboveLocus_eq_primesAboveSet (F : Type u) [Field F] (ℓ : ℕ) :
    primeAboveLocus F ℓ = Iwasawa.primesAboveSet F ℓ := by
  ext v
  rw [mem_primeAboveLocus_iff, Iwasawa.mem_primesAboveSet_iff]

/-- Equivalence between `HasFactorialCoker` and `IsSouleChern` (`\label{def:sc-pcd-primes}`). -/
theorem hasFactorialCoker_iff_isSouleChern {K H : Type*} [AddCommGroup K] [AddCommGroup H]
    (M : ℕ) (ch : K →+ H) :
    HasFactorialCoker M ch ↔ IsSouleChern M ch :=
  (hasFactorialCoker_iff M ch).trans (isSouleChern_iff M ch).symm

private theorem quotient_span_nat_finite_and_card_le
    (F : Type) [Field F] [NumberField F] (ℓ : ℕ) [Fact ℓ.Prime] :
    Finite (𝓞 F ⧸ Ideal.span {(ℓ : 𝓞 F)}) ∧
      Nat.card (𝓞 F ⧸ Ideal.span {(ℓ : 𝓞 F)}) ≤ ℓ ^ Module.finrank ℚ F := by
  have _ : NeZero ℓ := ⟨(Fact.out : ℓ.Prime).ne_zero⟩
  let I : Ideal (𝓞 F) := Ideal.span {(ℓ : 𝓞 F)}
  let ι := Module.Free.ChooseBasisIndex ℤ (𝓞 F)
  let b : Module.Basis ι ℤ (𝓞 F) := Module.Free.chooseBasis ℤ (𝓞 F)
  let φ : (ι → ZMod ℓ) → (𝓞 F ⧸ I) :=
    fun c ↦ Ideal.Quotient.mk I (∑ i : ι, ((c i).val : ℤ) • b i)
  have hφ : Function.Surjective φ := by
    intro q
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
    refine ⟨fun i ↦ ((b.repr x i : ℤ) : ZMod ℓ), ?_⟩
    apply Ideal.Quotient.eq.mpr
    have hdiff :
        (∑ i : ι, ((b.repr x i : ZMod ℓ).val : ℤ) • b i) - x =
          ∑ i : ι, (((b.repr x i : ZMod ℓ).val : ℤ) - b.repr x i) • b i := by
      symm
      simp_rw [sub_zsmul]
      rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, b.sum_repr x, ← sub_eq_add_neg]
    rw [hdiff]
    refine Ideal.sum_mem I fun i _ ↦ ?_
    rw [zsmul_eq_mul, Ideal.mem_span_singleton]
    have hmod : (((b.repr x i : ZMod ℓ).val : ℤ) - b.repr x i) =
        (ℓ : ℤ) * (-(b.repr x i / (ℓ : ℤ))) := by
      have hval : ((b.repr x i : ZMod ℓ).val : ℤ) = b.repr x i % (ℓ : ℤ) :=
        ZMod.val_intCast (b.repr x i)
      have hsub : b.repr x i % (ℓ : ℤ) - b.repr x i =
          -((ℓ : ℤ) * (b.repr x i / (ℓ : ℤ))) := by
        linarith [Int.emod_add_mul_ediv (b.repr x i) (ℓ : ℤ)]
      calc ((b.repr x i : ZMod ℓ).val : ℤ) - b.repr x i
          = b.repr x i % (ℓ : ℤ) - b.repr x i := by rw [hval]
        _ = -((ℓ : ℤ) * (b.repr x i / (ℓ : ℤ))) := hsub
        _ = (ℓ : ℤ) * (-(b.repr x i / (ℓ : ℤ))) := by ring
    refine ⟨((-(b.repr x i / (ℓ : ℤ)) : ℤ) : 𝓞 F) * b i, ?_⟩
    push_cast [hmod]
    ring
  have hfin : Finite (𝓞 F ⧸ I) := Finite.of_surjective φ hφ
  refine ⟨hfin, ?_⟩
  have hle : Nat.card (𝓞 F ⧸ I) ≤ Nat.card (ι → ZMod ℓ) :=
    Nat.card_le_card_of_surjective φ hφ
  have hdom : Nat.card (ι → ZMod ℓ) = ℓ ^ Module.finrank ℚ F := by
    rw [Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card,
      ← Module.finrank_eq_card_chooseBasisIndex ℤ (𝓞 F), NumberField.RingOfIntegers.rank F]
  exact hle.trans_eq hdom

private theorem residue_finite_and_prime_dvd_card
    (F : Type) [Field F] [NumberField F] (ℓ : ℕ) [Fact ℓ.Prime]
    (v : HeightOneSpectrum (𝓞 F)) (hv : v ∈ primeAboveLocus F ℓ) :
    Finite (𝓞 F ⧸ v.asIdeal) ∧
      ℓ ≤ Nat.card (𝓞 F ⧸ v.asIdeal) ∧
      ℓ ∣ Nat.card (𝓞 F ⧸ v.asIdeal) := by
  have hquot := quotient_span_nat_finite_and_card_le F ℓ
  have _ : Finite (𝓞 F ⧸ Ideal.span {(ℓ : 𝓞 F)}) := hquot.1
  have hle_ideal : Ideal.span {(ℓ : 𝓞 F)} ≤ v.asIdeal :=
    Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hv)
  have hfin : Finite (𝓞 F ⧸ v.asIdeal) :=
    Finite.of_surjective _ (Ideal.Quotient.factor_surjective hle_ideal)
  have _ : Finite (𝓞 F ⧸ v.asIdeal) := hfin
  have _ : v.asIdeal.IsMaximal := v.isMaximal
  let _ : Field (𝓞 F ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
  have hcast_zero : ((ℓ : ℕ) : 𝓞 F ⧸ v.asIdeal) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk v.asIdeal) ℓ]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hv
  have hchar_dvd : ringChar (𝓞 F ⧸ v.asIdeal) ∣ ℓ :=
    (CharP.cast_eq_zero_iff (𝓞 F ⧸ v.asIdeal) (ringChar (𝓞 F ⧸ v.asIdeal)) ℓ).mp hcast_zero
  have hchar_ne_one : ringChar (𝓞 F ⧸ v.asIdeal) ≠ 1 :=
    CharP.char_ne_one (𝓞 F ⧸ v.asIdeal) (ringChar (𝓞 F ⧸ v.asIdeal))
  have hchar_eq : ringChar (𝓞 F ⧸ v.asIdeal) = ℓ :=
    ((Fact.out : ℓ.Prime).eq_one_or_self_of_dvd _ hchar_dvd).resolve_left hchar_ne_one
  have _ : CharP (𝓞 F ⧸ v.asIdeal) ℓ := ringChar.of_eq hchar_eq
  let ψ : ZMod ℓ →+* (𝓞 F ⧸ v.asIdeal) := ZMod.castHom (dvd_refl ℓ) (𝓞 F ⧸ v.asIdeal)
  have hinj : Function.Injective ψ := ψ.injective
  have hcard_le : ℓ ≤ Nat.card (𝓞 F ⧸ v.asIdeal) := by
    have h := Nat.card_le_card_of_injective ψ hinj
    rwa [Nat.card_zmod] at h
  let H : AddSubgroup (𝓞 F ⧸ v.asIdeal) := ψ.toAddMonoidHom.range
  have hH_card : Nat.card ↥H = ℓ := by
    change Nat.card ↥(Set.range ψ) = ℓ
    rw [Nat.card_range_of_injective hinj, Nat.card_zmod]
  have hdvd : ℓ ∣ Nat.card (𝓞 F ⧸ v.asIdeal) :=
    ⟨H.index, by rw [← hH_card, AddSubgroup.card_mul_index]⟩
  exact ⟨hfin, hcard_le, hdvd⟩

private theorem finset_card_le_finrank
    (F : Type) [Field F] [NumberField F] (ℓ : ℕ) [Fact ℓ.Prime]
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (hS : (S : Set (HeightOneSpectrum (𝓞 F))) ⊆ primeAboveLocus F ℓ) :
    S.card ≤ Module.finrank ℚ F := by
  have hquot := quotient_span_nat_finite_and_card_le F ℓ
  have _ : Finite (𝓞 F ⧸ Ideal.span {(ℓ : 𝓞 F)}) := hquot.1
  let f : ↥S → Ideal (𝓞 F) := fun v ↦ v.1.asIdeal
  have hcop : Pairwise (Function.onFun IsCoprime f) := by
    intro v₁ v₂ hne
    have _ : v₁.1.asIdeal.IsMaximal := v₁.1.isMaximal
    have _ : v₂.1.asIdeal.IsMaximal := v₂.1.isMaximal
    refine Ideal.isCoprime_of_isMaximal fun heq ↦ hne ?_
    exact Subtype.ext (HeightOneSpectrum.ext heq)
  have hle_inf : Ideal.span {(ℓ : 𝓞 F)} ≤ ⨅ v : ↥S, f v :=
    le_iInf fun v ↦ Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (hS v.2))
  let e := Ideal.quotientInfRingEquivPiQuotient f hcop
  have hsurj : Function.Surjective
      (fun x : 𝓞 F ⧸ Ideal.span {(ℓ : 𝓞 F)} ↦ e (Ideal.Quotient.factor hle_inf x)) :=
    e.surjective.comp (Ideal.Quotient.factor_surjective hle_inf)
  have hcard_pi_le : Nat.card ((v : ↥S) → 𝓞 F ⧸ f v) ≤ ℓ ^ Module.finrank ℚ F :=
    (Nat.card_le_card_of_surjective _ hsurj).trans hquot.2
  have hpow_le : ℓ ^ S.card ≤ Nat.card ((v : ↥S) → 𝓞 F ⧸ f v) := by
    rw [Nat.card_pi]
    calc ℓ ^ S.card
        = ∏ _v : ↥S, ℓ := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe]
      _ ≤ ∏ v : ↥S, Nat.card (𝓞 F ⧸ f v) :=
          Finset.prod_le_prod fun v _ ↦ (residue_finite_and_prime_dvd_card F ℓ v.1 (hS v.2)).2.1
  exact (Nat.pow_le_pow_iff_right (Fact.out : ℓ.Prime).one_lt).mp (hpow_le.trans hcard_pi_le)

/-- Finiteness and `[F : ℚ]`-degree bound on `primeAboveLocus F ℓ`
(`\label{thm:sc-pcd-primes}`). -/
theorem primeAboveLocus_finite_and_card_le
    (F : Type) [Field F] [NumberField F] (ℓ : ℕ) [Fact ℓ.Prime] :
    (primeAboveLocus F ℓ).Finite ∧
      Nat.card (primeAboveLocus F ℓ) ≤ Module.finrank ℚ F := by
  have hfin : (primeAboveLocus F ℓ).Finite := by
    by_contra hinf
    obtain ⟨S, hS, hcard⟩ :=
      (Set.not_finite.mp hinf).exists_subset_card_eq (Module.finrank ℚ F + 1)
    have hle := finset_card_le_finrank F ℓ S hS
    omega
  refine ⟨hfin, ?_⟩
  let _ : Fintype ↑(primeAboveLocus F ℓ) := hfin.fintype
  rw [Nat.card_eq_fintype_card, ← hfin.card_toFinset]
  exact finset_card_le_finrank F ℓ hfin.toFinset (by rw [Set.Finite.coe_toFinset])

/-- Coprimality to `ℓ` of residue-field power differences `|𝓞 F ⧸ v|^k - 1` for `v ∣ ℓ` and
`1 ≤ k` (`\label{thm:sc-pcd-primes}`). -/
theorem coprime_pow_sub_one_of_mem_primeAboveLocus
    (F : Type) [Field F] [NumberField F] (ℓ : ℕ) [Fact ℓ.Prime]
    (v : HeightOneSpectrum (𝓞 F)) (hv : v ∈ primeAboveLocus F ℓ) {k : ℕ} (hk : 1 ≤ k) :
    1 ≤ (Nat.card (𝓞 F ⧸ v.asIdeal)) ^ k - 1 ∧
      Nat.Coprime ((Nat.card (𝓞 F ⧸ v.asIdeal)) ^ k - 1) ℓ := by
  obtain ⟨_, hle, hdvd⟩ := residue_finite_and_prime_dvd_card F ℓ v hv
  have hℓ2 : 2 ≤ ℓ := (Fact.out : ℓ.Prime).two_le
  have hN2 : 2 ≤ Nat.card (𝓞 F ⧸ v.asIdeal) := hℓ2.trans hle
  have hpow2 : 2 ≤ (Nat.card (𝓞 F ⧸ v.asIdeal)) ^ k := by
    calc 2 ≤ (Nat.card (𝓞 F ⧸ v.asIdeal)) ^ 1 := by simp [hN2]
      _ ≤ (Nat.card (𝓞 F ⧸ v.asIdeal)) ^ k := Nat.pow_le_pow_right (by omega) hk
  refine ⟨by omega, ?_⟩
  rw [Nat.Coprime]
  apply Nat.eq_one_of_dvd_one
  have hg1 : Nat.gcd ((Nat.card (𝓞 F ⧸ v.asIdeal)) ^ k - 1) ℓ ∣
      (Nat.card (𝓞 F ⧸ v.asIdeal)) ^ k - 1 := Nat.gcd_dvd_left _ _
  have hg2 : Nat.gcd ((Nat.card (𝓞 F ⧸ v.asIdeal)) ^ k - 1) ℓ ∣
      (Nat.card (𝓞 F ⧸ v.asIdeal)) ^ k :=
    (Nat.gcd_dvd_right _ _).trans (dvd_pow hdvd (by omega))
  have hsum : ((Nat.card (𝓞 F ⧸ v.asIdeal)) ^ k - 1) + 1 =
      (Nat.card (𝓞 F ⧸ v.asIdeal)) ^ k := by omega
  rw [← hsum] at hg2
  exact (Nat.dvd_add_right hg1).mp hg2

/-- Preservation of `HasFactorialCoker M f` upon restriction to any subgroup `A₀ ≤ A` containing
`q • A` for `Nat.Coprime q ℓ` (`\label{thm:sc-pcd-primes}`). -/
theorem hasFactorialCoker_of_coprime_index (ℓ : ℕ) [Fact ℓ.Prime]
    {A H : Type*} [AddCommGroup A] [AddCommGroup H] [Module ℤ_[ℓ] H]
    (A₀ : AddSubgroup A) {q M : ℕ} (hq : Nat.Coprime q ℓ) (hqA : ∀ a : A, q • a ∈ A₀)
    (f : A →+ H) (hf : HasFactorialCoker M f) :
    HasFactorialCoker M (f.comp A₀.subtype) := by
  refine ⟨hf.1, fun y ↦ ?_⟩
  have hnot_dvd_nat : ¬ (ℓ ∣ q) := by
    intro hd
    have h1 : ℓ ∣ 1 := by
      rw [← hq.gcd_eq_one]
      exact Nat.dvd_gcd hd (dvd_refl ℓ)
    exact (Fact.out : ℓ.Prime).not_dvd_one h1
  have hnot_dvd_int : ¬ ((ℓ : ℤ) ∣ (q : ℤ)) :=
    mt Int.natCast_dvd_natCast.mp hnot_dvd_nat
  have hnorm_not_lt : ¬ (‖((q : ℤ) : ℤ_[ℓ])‖ < 1) :=
    mt (PadicInt.norm_int_lt_one_iff_dvd (q : ℤ)).mp hnot_dvd_int
  have hnorm_eq : ‖(q : ℤ_[ℓ])‖ = 1 := by
    have hcast : ((q : ℤ) : ℤ_[ℓ]) = (q : ℤ_[ℓ]) := Int.cast_natCast q
    rw [hcast] at hnorm_not_lt
    exact le_antisymm (PadicInt.norm_le_one (q : ℤ_[ℓ])) (not_lt.mp hnorm_not_lt)
  obtain ⟨u, hu⟩ := PadicInt.isUnit_iff.mpr hnorm_eq
  obtain ⟨a, ha⟩ := hf.2 ((↑u⁻¹ : ℤ_[ℓ]) • y)
  refine ⟨⟨q • a, hqA a⟩, ?_⟩
  change f (q • a) = M.factorial • y
  rw [map_nsmul, ← Nat.cast_smul_eq_nsmul ℤ_[ℓ] q (f a), ← hu, ha,
    ← Nat.cast_smul_eq_nsmul ℤ_[ℓ] M.factorial,
    ← Nat.cast_smul_eq_nsmul ℤ_[ℓ] M.factorial,
    smul_smul, smul_smul]
  congr 1
  calc (u : ℤ_[ℓ]) * (M.factorial : ℤ_[ℓ]) * (↑u⁻¹ : ℤ_[ℓ])
      = (M.factorial : ℤ_[ℓ]) * ((u : ℤ_[ℓ]) * (↑u⁻¹ : ℤ_[ℓ])) := by ring
    _ = (M.factorial : ℤ_[ℓ]) * 1 := by rw [Units.mul_inv]
    _ = (M.factorial : ℤ_[ℓ]) := mul_one _

/-! ### 3. $\mathbb{Z}_r$-Nakayama Factorial-Cokernel Descent and Large-Prime Surjectivity -/

private theorem nsmul_card_zero {K : Type u} [AddCommGroup K] (x : K) :
    Nat.card K • x = 0 := by
  obtain ⟨k, hk⟩ := addOrderOf_dvd_natCard x
  rw [hk, mul_comm, mul_nsmul', addOrderOf_nsmul_eq_zero, smul_zero]

private theorem appr_add_pow_mul {r : ℕ} [Fact r.Prime] (c : ℤ_[r]) (e : ℕ) :
    ∃ w : ℤ_[r], c = (c.appr e : ℤ_[r]) + w * (r : ℤ_[r]) ^ e := by
  have hmem : c - (c.appr e : ℤ_[r]) ∈ Ideal.span {(r : ℤ_[r]) ^ e} :=
    PadicInt.appr_spec e c
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp hmem
  refine ⟨w, ?_⟩
  calc c = (c.appr e : ℤ_[r]) + (c - (c.appr e : ℤ_[r])) := (add_sub_cancel _ _).symm
    _ = (c.appr e : ℤ_[r]) + w * (r : ℤ_[r]) ^ e := by rw [hw, mul_comm]

/-- Every natural number `u` coprime to a prime `r` casts to a unit in `ℤ_[r]`
(`\label{prop:sc-pcd-nakayama}`). -/
theorem isUnit_padic_coprime {r u : ℕ} [Fact r.Prime] (hcop : r.Coprime u) :
    IsUnit (u : ℤ_[r]) := by
  have hInt : IsCoprime (u : ℤ) (r : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop.symm
  have hnorm : ‖((u : ℤ) : ℤ_[r])‖ = 1 := PadicInt.norm_intCast_eq_one_iff.mpr hInt
  rw [Int.cast_natCast] at hnorm
  exact PadicInt.isUnit_iff.mpr hnorm

/-- Every nonzero natural number `n ≠ 0` factors at a prime `r` as `n = r ^ e * u` with
`r.Coprime u` and `IsUnit (u : ℤ_[r])` (`\label{prop:sc-pcd-nakayama}`). -/
theorem pow_coprime_unit (r : ℕ) [Fact r.Prime] {n : ℕ} (hn : n ≠ 0) :
    ∃ (e u : ℕ), n = r ^ e * u ∧ r.Coprime u ∧ IsUnit (u : ℤ_[r]) := by
  have hr : r.Prime := Fact.out
  obtain ⟨u, hu⟩ := pow_multiplicity_dvd r n
  have hcop : r.Coprime u := by
    rw [hr.coprime_iff_not_dvd]
    rintro ⟨v, hv⟩
    have hdvd_succ : r ^ (multiplicity r n + 1) ∣ n :=
      ⟨v, by
        calc n = r ^ multiplicity r n * u := hu
          _ = r ^ multiplicity r n * (r * v) := by rw [hv]
          _ = r ^ (multiplicity r n + 1) * v := by rw [pow_succ, mul_assoc]⟩
    exact pow_succ_multiplicity_not_dvd (p := r) hn hdvd_succ
  exact ⟨multiplicity r n, u, hu, hcop, isUnit_padic_coprime hcop⟩

/-- On the additive image of any finite additive group `K` inside a `ℤ_[r]`-module `H`, some power
`r ^ e` annihilates every `ch x`, reducing `ℤ_[r]`-scalar multiplication to `c.appr e • x`
(`\label{prop:sc-pcd-nakayama}`). -/
theorem smul_eq_appr_nsmul (r : ℕ) [Fact r.Prime]
    {K : Type u} {H : Type v} [AddCommGroup K] [Finite K] [AddCommGroup H] [Module ℤ_[r] H]
    (ch : K →+ H) :
    ∃ e : ℕ, (∀ x : K, ((r : ℤ_[r]) ^ e) • ch x = 0) ∧
      ∀ (c : ℤ_[r]) (x : K), c • ch x = ch (c.appr e • x) := by
  have hpos : 0 < Nat.card K := Nat.card_pos
  obtain ⟨e, u, hcard, _, hu⟩ := pow_coprime_unit r hpos.ne'
  obtain ⟨u₀, hu₀⟩ := hu
  have hpow_kill : ∀ x : K, ((r : ℤ_[r]) ^ e) • ch x = 0 := fun x ↦ by
    have hkill : ((Nat.card K : ℤ_[r])) • ch x = 0 := by
      rw [Nat.cast_smul_eq_nsmul, ← map_nsmul, nsmul_card_zero x, map_zero]
    have hcast : (Nat.card K : ℤ_[r]) = (u₀ : ℤ_[r]) * (r : ℤ_[r]) ^ e := by
      rw [hu₀, hcard, Nat.cast_mul, Nat.cast_pow, mul_comm]
    rw [hcast, mul_smul] at hkill
    calc ((r : ℤ_[r]) ^ e) • ch x
        = ((↑u₀⁻¹ : ℤ_[r]) * (u₀ : ℤ_[r])) • (((r : ℤ_[r]) ^ e) • ch x) := by
            rw [Units.inv_mul, one_smul]
      _ = (↑u₀⁻¹ : ℤ_[r]) • ((u₀ : ℤ_[r]) • (((r : ℤ_[r]) ^ e) • ch x)) := by
            rw [mul_smul]
      _ = 0 := by rw [hkill, smul_zero]
  refine ⟨e, hpow_kill, fun c x ↦ ?_⟩
  obtain ⟨w, hw⟩ := appr_add_pow_mul c e
  calc c • ch x
      = ((c.appr e : ℤ_[r]) + w * (r : ℤ_[r]) ^ e) • ch x := by rw [← hw]
    _ = (c.appr e : ℤ_[r]) • ch x + w • (((r : ℤ_[r]) ^ e) • ch x) := by
          rw [add_smul, mul_smul]
    _ = ch (c.appr e • x) := by
          rw [hpow_kill x, smul_zero, add_zero, Nat.cast_smul_eq_nsmul, map_nsmul]

/-- The `ℤ_[r]`-submodule of `H` with underlying set `Set.range ch` for any additive homomorphism
`ch : K →+ H` out of a finite additive group `K` (`\label{def:sc-pcd-range}`). -/
@[expose] def padicRangeSubmod (r : ℕ) [Fact r.Prime]
    {K : Type u} {H : Type v} [AddCommGroup K] [Finite K] [AddCommGroup H] [Module ℤ_[r] H]
    (ch : K →+ H) : Submodule ℤ_[r] H where
  carrier := Set.range ch
  zero_mem' := ⟨0, map_zero ch⟩
  add_mem' := by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨x + y, map_add ch x y⟩
  smul_mem' := by
    rintro c _ ⟨x, rfl⟩
    obtain ⟨e, _, happr⟩ := smul_eq_appr_nsmul r ch
    exact ⟨c.appr e • x, (happr c x).symm⟩

/-- Underlying carrier set of `padicRangeSubmod r ch` (`\label{def:sc-pcd-range}`). -/
@[simp]
theorem coe_padicRangeSubmod (r : ℕ) [Fact r.Prime]
    {K : Type u} {H : Type v} [AddCommGroup K] [Finite K] [AddCommGroup H] [Module ℤ_[r] H]
    (ch : K →+ H) :
    (padicRangeSubmod r ch : Set H) = Set.range ch :=
  rfl

/-- Membership criterion for `padicRangeSubmod r ch` (`\label{def:sc-pcd-range}`). -/
theorem mem_padicRangeSubmod (r : ℕ) [Fact r.Prime]
    {K : Type u} {H : Type v} [AddCommGroup K] [Finite K] [AddCommGroup H] [Module ℤ_[r] H]
    (ch : K →+ H) {y : H} :
    y ∈ padicRangeSubmod r ch ↔ ∃ x : K, ch x = y :=
  Iff.rfl

/-- Every image element `ch x` belongs to `padicRangeSubmod r ch`
(`\label{def:sc-pcd-range}`). -/
theorem apply_mem_padicRangeSubmod (r : ℕ) [Fact r.Prime]
    {K : Type u} {H : Type v} [AddCommGroup K] [Finite K] [AddCommGroup H] [Module ℤ_[r] H]
    (ch : K →+ H) (x : K) :
    ch x ∈ padicRangeSubmod r ch :=
  ⟨x, rfl⟩

/-- Vanishing of `padicRangeSubmod r 0` for the zero homomorphism
(`\label{def:sc-pcd-range}`). -/
@[simp]
theorem padicRangeSubmod_zero (r : ℕ) [Fact r.Prime]
    {K : Type u} {H : Type v} [AddCommGroup K] [Finite K] [AddCommGroup H] [Module ℤ_[r] H] :
    padicRangeSubmod r (0 : K →+ H) = ⊥ := by
  ext y
  rw [mem_padicRangeSubmod, Submodule.mem_bot]
  exact ⟨fun ⟨_, h⟩ ↦ h.symm, fun h ↦ ⟨0, h.symm⟩⟩

/-- Every finitely generated `ℤ_[r]`-module `Q` annihilated by `r ^ v` is finite
(`\label{thm:sc-pcd-nakayama}`). -/
theorem finite_of_pow_torsion (r : ℕ) [Fact r.Prime]
    {Q : Type u} [AddCommGroup Q] [Module ℤ_[r] Q] [Module.Finite ℤ_[r] Q]
    (v : ℕ) (hkill : ∀ q : Q, ((r : ℤ_[r]) ^ v) • q = 0) :
    Finite Q := by
  have hfg : (⊤ : Submodule ℤ_[r] Q).FG := Module.Finite.fg_top
  obtain ⟨G, hG⟩ := hfg
  let φ : (G → Fin (r ^ v)) → Q := fun α ↦ ∑ g : G, (α g).val • g.1
  have hsurj : Function.Surjective φ := by
    intro q
    have hq : q ∈ Submodule.span ℤ_[r] (G : Set Q) := by
      rw [hG]
      exact Submodule.mem_top
    obtain ⟨f, _, hf⟩ := Submodule.mem_span_finset.mp hq
    refine ⟨fun g ↦ ⟨(f g.1).appr v, PadicInt.appr_lt (f g.1) v⟩, ?_⟩
    change (∑ g : G, ((f g.1).appr v) • g.1) = q
    rw [← hf, ← Finset.sum_coe_sort G (fun g ↦ f g • g)]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    obtain ⟨w, hw⟩ := appr_add_pow_mul (f g.1) v
    calc ((f g.1).appr v) • g.1
        = ((f g.1).appr v : ℤ_[r]) • g.1 + w • (((r : ℤ_[r]) ^ v) • g.1) := by
            rw [hkill g.1, smul_zero, add_zero, Nat.cast_smul_eq_nsmul]
      _ = (((f g.1).appr v : ℤ_[r]) + w * (r : ℤ_[r]) ^ v) • g.1 := by
            rw [add_smul, mul_smul]
      _ = f g.1 • g.1 := by rw [← hw]
  exact Finite.of_surjective φ hsurj

/-- Over a finitely generated `ℤ_[r]`-module `H`, mod-`r^m` factorial surjectivity (`2 ≤ M`) from
a finite additive group `K` across all `m : ℕ` forces `Finite H` and `HasFactorialCoker M ch`
(`\label{thm:sc-pcd-nakayama}`). -/
theorem nakayama_coker_descent (r : ℕ) [Fact r.Prime]
    {K : Type u} {H : Type v} [AddCommGroup K] [Finite K]
    [AddCommGroup H] [Module ℤ_[r] H] [Module.Finite ℤ_[r] H] {M : ℕ} (ch : K →+ H)
    (hM : 2 ≤ M)
    (hmod : ∀ (m : ℕ) (y : H), ∃ (x : K) (z : H), M.factorial • y = ch x + (r ^ m) • z) :
    Finite H ∧ HasFactorialCoker M ch := by
  let S : Submodule ℤ_[r] H := padicRangeSubmod r ch
  obtain ⟨v, q, hfac, _, hqUnit⟩ := pow_coprime_unit r (Nat.factorial_ne_zero M)
  obtain ⟨u_q, hu_q⟩ := hqUnit
  let lmap : (H ⧸ S) →ₗ[ℤ_[r]] (H ⧸ S) :=
    LinearMap.lsmul ℤ_[r] (H ⧸ S) ((r : ℤ_[r]) ^ v)
  let Q' : Submodule ℤ_[r] (H ⧸ S) := LinearMap.range lmap
  have hQ'FG : Q'.FG := by
    have htop : (⊤ : Submodule ℤ_[r] (H ⧸ S)).FG := Module.Finite.fg_top
    rw [show Q' = (⊤ : Submodule ℤ_[r] (H ⧸ S)).map lmap from (Submodule.map_top lmap).symm]
    exact htop.map lmap
  have hQ'le : Q' ≤ Ideal.span {(r : ℤ_[r])} • Q' := by
    rintro w ⟨qbar, rfl⟩
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective S qbar
    obtain ⟨x, z, hxz⟩ := hmod (v + 1) y
    have hmk_ch : Submodule.mkQ S (ch x) = 0 :=
      (Submodule.Quotient.mk_eq_zero S).mpr (apply_mem_padicRangeSubmod r ch x)
    have hmodQ : (M.factorial : ℤ_[r]) • Submodule.mkQ S y =
        ((r : ℤ_[r]) ^ (v + 1)) • Submodule.mkQ S z := by
      calc (M.factorial : ℤ_[r]) • Submodule.mkQ S y
          = Submodule.mkQ S (M.factorial • y) := by
              rw [Nat.cast_smul_eq_nsmul, map_nsmul]
        _ = Submodule.mkQ S (ch x + (r ^ (v + 1)) • z) := by rw [hxz]
        _ = Submodule.mkQ S (ch x) + Submodule.mkQ S ((r ^ (v + 1)) • z) := map_add _ _ _
        _ = ((r : ℤ_[r]) ^ (v + 1)) • Submodule.mkQ S z := by
              rw [hmk_ch, zero_add, map_nsmul, ← Nat.cast_smul_eq_nsmul ℤ_[r], Nat.cast_pow]
    have hcast_fac : (M.factorial : ℤ_[r]) = (u_q : ℤ_[r]) * (r : ℤ_[r]) ^ v := by
      rw [hu_q, hfac, Nat.cast_mul, Nat.cast_pow, mul_comm]
    rw [hcast_fac, mul_smul, pow_succ', mul_smul] at hmodQ
    have hiso : ((r : ℤ_[r]) ^ v) • Submodule.mkQ S y =
        (r : ℤ_[r]) • (((r : ℤ_[r]) ^ v) • ((↑u_q⁻¹ : ℤ_[r]) • Submodule.mkQ S z)) := by
      calc ((r : ℤ_[r]) ^ v) • Submodule.mkQ S y
          = ((↑u_q⁻¹ : ℤ_[r]) * (u_q : ℤ_[r])) •
              (((r : ℤ_[r]) ^ v) • Submodule.mkQ S y) := by
              rw [Units.inv_mul, one_smul]
        _ = (↑u_q⁻¹ : ℤ_[r]) • ((u_q : ℤ_[r]) •
              (((r : ℤ_[r]) ^ v) • Submodule.mkQ S y)) := by rw [mul_smul]
        _ = (↑u_q⁻¹ : ℤ_[r]) • ((r : ℤ_[r]) •
              (((r : ℤ_[r]) ^ v) • Submodule.mkQ S z)) := by rw [hmodQ]
        _ = (r : ℤ_[r]) • (((r : ℤ_[r]) ^ v) •
              ((↑u_q⁻¹ : ℤ_[r]) • Submodule.mkQ S z)) := by
              rw [smul_comm (↑u_q⁻¹ : ℤ_[r]) (r : ℤ_[r]),
                smul_comm (↑u_q⁻¹ : ℤ_[r]) ((r : ℤ_[r]) ^ v)]
    change ((r : ℤ_[r]) ^ v) • Submodule.mkQ S y ∈ Ideal.span {(r : ℤ_[r])} • Q'
    rw [hiso]
    exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self (r : ℤ_[r]))
      ⟨(↑u_q⁻¹ : ℤ_[r]) • Submodule.mkQ S z, rfl⟩
  have hJac : Ideal.span {(r : ℤ_[r])} ≤ Ring.jacobson ℤ_[r] := by
    rw [Ring.jacobson_eq_sInf_isMaximal]
    refine le_sInf fun I hI ↦ ?_
    rw [IsLocalRing.eq_maximalIdeal hI, PadicInt.maximalIdeal_eq_span_p]
  have hQ'bot : Q' = ⊥ :=
    Submodule.eq_bot_of_le_smul_of_le_jacobson _ Q' hQ'FG hQ'le hJac
  have hkillQ : ∀ qbar : H ⧸ S, ((r : ℤ_[r]) ^ v) • qbar = 0 := by
    intro qbar
    have hmem : lmap qbar ∈ Q' := ⟨qbar, rfl⟩
    rw [hQ'bot, Submodule.mem_bot] at hmem
    exact hmem
  have _ : Finite (H ⧸ S) := finite_of_pow_torsion r v hkillQ
  have _ : Finite S := Finite.Set.finite_range ch
  have hFinH : Finite H := by
    let sec : (H ⧸ S) → H := Function.surjInv (Submodule.Quotient.mk_surjective S)
    have hsec : ∀ qbar : H ⧸ S, Submodule.mkQ S (sec qbar) = qbar :=
      Function.surjInv_eq (Submodule.Quotient.mk_surjective S)
    let ψ : S × (H ⧸ S) → H := fun p ↦ p.1.1 + sec p.2
    refine Finite.of_surjective ψ fun y ↦ ?_
    have hmem : y - sec (Submodule.mkQ S y) ∈ S := by
      rw [← Submodule.Quotient.mk_eq_zero]
      change Submodule.mkQ S (y - sec (Submodule.mkQ S y)) = 0
      rw [map_sub, hsec, sub_self]
    exact ⟨(⟨y - sec (Submodule.mkQ S y), hmem⟩, Submodule.mkQ S y), sub_add_cancel _ _⟩
  refine ⟨hFinH, hM, fun y ↦ ?_⟩
  have hzeroQ : Submodule.mkQ S (M.factorial • y) = 0 := by
    rw [map_nsmul, ← Nat.cast_smul_eq_nsmul ℤ_[r], hfac, Nat.cast_mul, Nat.cast_pow,
      mul_comm, mul_smul, hkillQ, smul_zero]
  exact (Submodule.Quotient.mk_eq_zero S).mp hzeroQ

/-- When `M < r` (`r` prime), `HasFactorialCoker M ch` implies `Function.Surjective ch` onto any
`ℤ_[r]`-module `H`, and `Nat.Coprime r (Nat.card K)` forces `Subsingleton H`
(`\label{thm:sc-pcd-nakayama}`). -/
theorem surj_vanish_of_lt (r : ℕ) [Fact r.Prime]
    {K : Type u} {H : Type v} [AddCommGroup K]
    [AddCommGroup H] [Module ℤ_[r] H] {M : ℕ} (ch : K →+ H)
    (hk : HasFactorialCoker M ch) (hMr : M < r) :
    Function.Surjective ch ∧ (Nat.Coprime r (Nat.card K) → Subsingleton H) := by
  have hr : r.Prime := Fact.out
  have hcopM : r.Coprime M.factorial := by
    rw [hr.coprime_iff_not_dvd, hr.dvd_factorial]
    omega
  obtain ⟨μ, hμ⟩ := isUnit_padic_coprime hcopM
  have hsurj : Function.Surjective ch := by
    intro y
    obtain ⟨x, hx⟩ := hk.2 ((↑μ⁻¹ : ℤ_[r]) • y)
    refine ⟨x, ?_⟩
    calc ch x
        = M.factorial • ((↑μ⁻¹ : ℤ_[r]) • y) := hx
      _ = (M.factorial : ℤ_[r]) • ((↑μ⁻¹ : ℤ_[r]) • y) := by rw [Nat.cast_smul_eq_nsmul]
      _ = ((μ : ℤ_[r]) * (↑μ⁻¹ : ℤ_[r])) • y := by rw [← hμ, mul_smul]
      _ = y := by rw [Units.mul_inv, one_smul]
  refine ⟨hsurj, fun hcopK ↦ ?_⟩
  obtain ⟨ν, hν⟩ := isUnit_padic_coprime hcopK
  have hallZero : ∀ y : H, y = 0 := by
    intro y
    obtain ⟨x, rfl⟩ := hsurj y
    have hkill : (ν : ℤ_[r]) • ch x = 0 := by
      rw [hν, Nat.cast_smul_eq_nsmul, ← map_nsmul, nsmul_card_zero x, map_zero]
    calc ch x
        = ((↑ν⁻¹ : ℤ_[r]) * (ν : ℤ_[r])) • ch x := by rw [Units.inv_mul, one_smul]
      _ = (↑ν⁻¹ : ℤ_[r]) • ((ν : ℤ_[r]) • ch x) := by rw [mul_smul]
      _ = 0 := by rw [hkill, smul_zero]
  exact ⟨fun a b ↦ (hallZero a).trans (hallZero b).symm⟩

/-! ### 4. Scalar Filtration and Factorial-Cokernel Logarithmic Bounds -/

private theorem coprime_nsmul_zero (ℓ : ℕ) [Fact ℓ.Prime]
    {H : Type u} [AddCommGroup H] [Module ℤ_[ℓ] H]
    {q : ℕ} (hq : Nat.Coprime q ℓ) {y : H} (hy : q • y = 0) :
    y = 0 := by
  obtain ⟨u, hu⟩ := isUnit_padic_coprime hq.symm
  have huy : (u : ℤ_[ℓ]) • y = 0 := by
    rw [hu, Nat.cast_smul_eq_nsmul ℤ_[ℓ] q y, hy]
  calc y = (1 : ℤ_[ℓ]) • y := (one_smul ℤ_[ℓ] y).symm
    _ = ((↑u⁻¹ : ℤ_[ℓ]) * (u : ℤ_[ℓ])) • y := by rw [Units.inv_mul]
    _ = (↑u⁻¹ : ℤ_[ℓ]) • ((u : ℤ_[ℓ]) • y) := mul_smul _ _ y
    _ = 0 := by rw [huy, smul_zero]

private theorem prime_factor_split (ℓ : ℕ) [Fact ℓ.Prime] {n : ℕ} (hn : 1 ≤ n) :
    ∃ q : ℕ, n = q * ℓ ^ padicValNat ℓ n ∧ Nat.Coprime q ℓ := by
  let v : ℕ := padicValNat ℓ n
  have hdvd : ℓ ^ v ∣ n := by
    dsimp only [v]
    rw [Nat.padicValNat_def]
    exact pow_multiplicity_dvd ℓ n
  let q : ℕ := n / ℓ ^ v
  have hmul : q * ℓ ^ v = n := Nat.div_mul_cancel hdvd
  refine ⟨q, hmul.symm, ((Fact.out : ℓ.Prime).coprime_iff_not_dvd.mpr ?_).symm⟩
  rintro ⟨c, hq_eq⟩
  have hdvd_succ : ℓ ^ (v + 1) ∣ n := by
    refine ⟨c, ?_⟩
    calc n = q * ℓ ^ v := hmul.symm
      _ = (ℓ * c) * ℓ ^ v := by rw [hq_eq]
      _ = ℓ ^ (v + 1) * c := by
          rw [pow_succ]
          ring
  have hle : v + 1 ≤ padicValNat ℓ n := by
    rw [Nat.padicValNat_def]
    exact (multiplicity_dvd_iff_le (by omega : n ≠ 0)).mp hdvd_succ
  dsimp only [v] at hle
  omega

private theorem prime_coker_inclusion (ℓ : ℕ) [Fact ℓ.Prime]
    {K H : Type u} [AddCommGroup K] [AddCommGroup H] [Module ℤ_[ℓ] H]
    {M : ℕ} {ch : K →+ H} (hch : HasFactorialCoker M ch) :
    nsmulSubgroup (ℓ ^ padicValNat ℓ M.factorial) H ≤ ch.range := by
  let vM : ℕ := padicValNat ℓ M.factorial
  change nsmulSubgroup (ℓ ^ vM) H ≤ ch.range
  rintro _ ⟨y, rfl⟩
  dsimp only
  obtain ⟨q, hfac, hcop⟩ := prime_factor_split ℓ (Nat.factorial_pos M)
  have hfac' : M.factorial = q * ℓ ^ vM := hfac
  obtain ⟨u, hu⟩ := isUnit_padic_coprime hcop.symm
  obtain ⟨x, hx⟩ := hch.2 ((↑u⁻¹ : ℤ_[ℓ]) • y)
  refine ⟨x, hx.trans ?_⟩
  rw [← Nat.cast_smul_eq_nsmul ℤ_[ℓ] M.factorial,
    ← Nat.cast_smul_eq_nsmul ℤ_[ℓ] (ℓ ^ vM),
    smul_smul, hfac', Nat.cast_mul, ← hu]
  have hscalar :
      ((u : ℤ_[ℓ]) * ((ℓ ^ vM : ℕ) : ℤ_[ℓ])) * (↑u⁻¹ : ℤ_[ℓ]) =
        ((ℓ ^ vM : ℕ) : ℤ_[ℓ]) := by
    calc ((u : ℤ_[ℓ]) * ((ℓ ^ vM : ℕ) : ℤ_[ℓ])) * (↑u⁻¹ : ℤ_[ℓ])
        = ((ℓ ^ vM : ℕ) : ℤ_[ℓ]) * ((u : ℤ_[ℓ]) * (↑u⁻¹ : ℤ_[ℓ])) := by ring
      _ = ((ℓ ^ vM : ℕ) : ℤ_[ℓ]) * 1 := by rw [Units.mul_inv]
      _ = ((ℓ ^ vM : ℕ) : ℤ_[ℓ]) := mul_one _
  rw [hscalar]

private theorem range_card_le (ℓ : ℕ) [Fact ℓ.Prime]
    {K H : Type u} [AddCommGroup K] [Finite K] [AddCommGroup H] [Module ℤ_[ℓ] H]
    (ch : K →+ H) :
    Finite ch.range ∧ Nat.card ch.range ≤ ℓ ^ padicValNat ℓ (Nat.card K) := by
  have hfin_range : Finite ch.range :=
    Finite.of_surjective ch.rangeRestrict ch.rangeRestrict_surjective
  have _ : Finite ch.range := hfin_range
  refine ⟨hfin_range, ?_⟩
  have hdvd_K : Nat.card ch.range ∣ Nat.card K := by
    have heq_quot : Nat.card (K ⧸ ch.ker) = Nat.card ch.range :=
      Nat.card_congr (QuotientAddGroup.quotientKerEquivRange ch).toEquiv
    refine ⟨Nat.card ch.ker, ?_⟩
    rw [← heq_quot]
    exact AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup ch.ker
  have hall_ell : ∀ p : ℕ, p.Prime → p ∣ Nat.card ch.range → p = ℓ := by
    intro p hp hp_dvd
    by_contra hne
    let _ : Fintype ch.range := Fintype.ofFinite ch.range
    have _ : Fact p.Prime := ⟨hp⟩
    have hp_fin : p ∣ Fintype.card ch.range := by
      rwa [← Nat.card_eq_fintype_card]
    obtain ⟨z, hz⟩ := exists_prime_addOrderOf_dvd_card p hp_fin
    have hkill_sub : p • z = 0 := by
      rw [← hz]
      exact addOrderOf_nsmul_eq_zero z
    have hkill : p • z.1 = 0 := congrArg Subtype.val hkill_sub
    have hcop : Nat.Coprime p ℓ :=
      hp.coprime_iff_not_dvd.mpr fun hd ↦
        hne ((Nat.prime_dvd_prime_iff_eq hp Fact.out).mp hd)
    have hz_zero : z = 0 := Subtype.ext (coprime_nsmul_zero ℓ hcop hkill)
    rw [hz_zero, addOrderOf_zero] at hz
    exact hp.ne_one hz.symm
  obtain ⟨q, hfac, hcop⟩ := prime_factor_split ℓ (Nat.card_pos (α := ch.range))
  have hq_one : q = 1 := by
    by_contra hq1
    have hmp : q.minFac.Prime := Nat.minFac_prime hq1
    have hmq : q.minFac ∣ q := Nat.minFac_dvd q
    have hmr : q.minFac ∣ Nat.card ch.range := by
      rw [hfac]
      exact dvd_mul_of_dvd_left hmq _
    have heq : q.minFac = ℓ := hall_ell q.minFac hmp hmr
    rw [heq] at hmq
    have h1 : ℓ ∣ 1 := by
      rw [← hcop.gcd_eq_one]
      exact Nat.dvd_gcd hmq (dvd_refl ℓ)
    exact (Fact.out : ℓ.Prime).not_dvd_one h1
  rw [hq_one, one_mul] at hfac
  have hdvd_pow : ℓ ^ multiplicity ℓ (Nat.card ch.range) ∣ Nat.card K := by
    rw [← Nat.padicValNat_def, ← hfac]
    exact hdvd_K
  have hexp_le : padicValNat ℓ (Nat.card ch.range) ≤ padicValNat ℓ (Nat.card K) := by
    rw [Nat.padicValNat_def, Nat.padicValNat_def]
    exact (multiplicity_dvd_iff_le (Nat.pos_iff_ne_zero.mp Nat.card_pos)).mp hdvd_pow
  rw [hfac]
  exact Nat.pow_le_pow_right (Fact.out : ℓ.Prime).pos hexp_le

private theorem coset_prod_card {G : Type u} [AddCommGroup G] (S : AddSubgroup G)
    (hQ : Finite (G ⧸ S)) (hS : Finite S) :
    Finite G ∧ Nat.card G = Nat.card (G ⧸ S) * Nat.card S := by
  have _ : Finite (G ⧸ S) := hQ
  have _ : Finite S := hS
  let e : G ≃ (G ⧸ S) × ↥S := AddSubgroup.addGroupEquivQuotientProdAddSubgroup
  exact ⟨Finite.of_equiv _ e.symm, AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup S⟩

private theorem quot_pow_bound {H : Type u} [AddCommGroup H] (ℓ B₁ : ℕ)
    (hFin : Finite (modQuotGroup ℓ H)) (hCard : Nat.card (modQuotGroup ℓ H) ≤ B₁) :
    ∀ k : ℕ, Finite (modQuotGroup (ℓ ^ k) H) ∧ Nat.card (modQuotGroup (ℓ ^ k) H) ≤ B₁ ^ k
  | 0 => by
      have hsub : Subsingleton (H ⧸ nsmulSubgroup (ℓ ^ 0) H) :=
        subsingleton_of_forall_eq 0 fun q ↦ by
          obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective _ q
          rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff, mem_nsmulSubgroup_iff]
          exact ⟨x, by rw [pow_zero, one_smul]⟩
      have hfin0 : Finite (modQuotGroup (ℓ ^ 0) H) :=
        @Finite.of_subsingleton (H ⧸ nsmulSubgroup (ℓ ^ 0) H) hsub
      have hcard0 : Nat.card (modQuotGroup (ℓ ^ 0) H) = 1 :=
        @Nat.card_unique (H ⧸ nsmulSubgroup (ℓ ^ 0) H) ⟨0⟩ hsub
      exact ⟨hfin0, by rw [hcard0, pow_zero]⟩
  | k + 1 => by
      obtain ⟨ihFin, ihCard⟩ := quot_pow_bound ℓ B₁ hFin hCard k
      let Nnext : AddSubgroup H := nsmulSubgroup (ℓ ^ (k + 1)) H
      let Ncur : AddSubgroup H := nsmulSubgroup (ℓ ^ k) H
      let None : AddSubgroup H := nsmulSubgroup ℓ H
      have hle : Nnext ≤ Ncur := by
        rintro _ ⟨a, rfl⟩
        refine ⟨ℓ • a, ?_⟩
        dsimp only
        rw [← mul_nsmul, ← pow_succ']
      let π : (H ⧸ Nnext) →+ (H ⧸ Ncur) :=
        QuotientAddGroup.lift Nnext (QuotientAddGroup.mk' Ncur) fun x hx ↦
          (QuotientAddGroup.eq_zero_iff x).mpr (hle hx)
      have hπ_surj : Function.Surjective π := fun q ↦ by
        obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective Ncur q
        exact ⟨QuotientAddGroup.mk' Nnext x, rfl⟩
      let φRaw : H →+ (H ⧸ Nnext) :=
        { toFun := fun x ↦ QuotientAddGroup.mk' Nnext ((ℓ ^ k) • x)
          map_zero' := by rw [smul_zero, map_zero]
          map_add' := fun x y ↦ by rw [smul_add, map_add] }
      have hφRaw_ker : ∀ x ∈ None, φRaw x = 0 := by
        rintro _ ⟨a, rfl⟩
        dsimp only [φRaw]
        change QuotientAddGroup.mk' Nnext ((ℓ ^ k) • (ℓ • a)) = 0
        rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff, mem_nsmulSubgroup_iff]
        exact ⟨a, by rw [← mul_nsmul, ← pow_succ']⟩
      let φLift : (H ⧸ None) →+ (H ⧸ Nnext) := QuotientAddGroup.lift None φRaw hφRaw_ker
      have hφLift_mem : ∀ z : H ⧸ None, φLift z ∈ π.ker := fun z ↦ by
        obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective None z
        change QuotientAddGroup.mk' Ncur ((ℓ ^ k) • x) = 0
        rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
        exact ⟨x, rfl⟩
      let φ : (H ⧸ None) →+ π.ker := φLift.codRestrict π.ker hφLift_mem
      have hφ_surj : Function.Surjective φ := by
        rintro ⟨w, hw⟩
        obtain ⟨y, rfl⟩ := QuotientAddGroup.mk'_surjective Nnext w
        have hy_mem : y ∈ Ncur := by
          change QuotientAddGroup.mk' Ncur y = 0 at hw
          rwa [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff] at hw
        obtain ⟨x, rfl⟩ := hy_mem
        exact ⟨QuotientAddGroup.mk' None x, Subtype.ext rfl⟩
      have _ : Finite (H ⧸ None) := hFin
      have hFin_ker : Finite π.ker := Finite.of_surjective φ hφ_surj
      have hCard_ker : Nat.card π.ker ≤ B₁ :=
        (Nat.card_le_card_of_surjective φ hφ_surj).trans hCard
      let eQ : ((H ⧸ Nnext) ⧸ π.ker) ≃+ (H ⧸ Ncur) :=
        QuotientAddGroup.quotientKerEquivOfSurjective π hπ_surj
      have _ : Finite (H ⧸ Ncur) := ihFin
      have hFin_qker : Finite ((H ⧸ Nnext) ⧸ π.ker) :=
        Finite.of_equiv _ eQ.symm.toEquiv
      have hCard_qker : Nat.card ((H ⧸ Nnext) ⧸ π.ker) = Nat.card (H ⧸ Ncur) :=
        Nat.card_congr eQ.toEquiv
      obtain ⟨hFin_next, hCard_next⟩ := coset_prod_card π.ker hFin_qker hFin_ker
      refine ⟨hFin_next, ?_⟩
      change Nat.card (H ⧸ Nnext) ≤ B₁ ^ (k + 1)
      rw [hCard_next, hCard_qker, pow_succ]
      exact Nat.mul_le_mul ihCard hCard_ker

private theorem factorial_val_le (ℓ : ℕ) [Fact ℓ.Prime] (M : ℕ) :
    padicValNat ℓ M.factorial ≤ M := by
  have hleg := (Fact.out : ℓ.Prime).sub_one_mul_multiplicity_factorial (n := M)
  rw [← Nat.padicValNat_def] at hleg
  have hℓ : 2 ≤ ℓ := (Fact.out : ℓ.Prime).two_le
  have hmul : 1 * padicValNat ℓ M.factorial ≤ (ℓ - 1) * padicValNat ℓ M.factorial :=
    Nat.mul_le_mul_right _ (by omega)
  omega

/-- Finiteness, sharp `ℓ`-adic valuation cardinality bound, large-prime lossless transfer (`M < ℓ`),
and small-prime linear-logarithmic bound on any `ℤ_[ℓ]`-module `H` receiving `ch : K →+ H` with
`HasFactorialCoker M ch` (`\label{thm:sc-pcd-coker-bound}`). -/
theorem finite_and_log_le_of_hasFactorialCoker (ℓ : ℕ) [Fact ℓ.Prime]
    {K H : Type u} [AddCommGroup K] [Finite K] [AddCommGroup H] [Module ℤ_[ℓ] H]
    {M B₁ : ℕ} (ch : K →+ H) (hB₁ : 1 ≤ B₁) (hCoker : HasFactorialCoker M ch)
    (hFinQuot : Finite (modQuotGroup ℓ H)) (hCardQuot : Nat.card (modQuotGroup ℓ H) ≤ B₁) :
    Finite H ∧
      Nat.card H ≤ B₁ ^ padicValNat ℓ M.factorial * ℓ ^ padicValNat ℓ (Nat.card K) ∧
      (M < ℓ → Real.log (Nat.card H : ℝ) ≤ Real.log (Nat.card K : ℝ)) ∧
      Real.log (Nat.card H : ℝ) ≤ (M : ℝ) * Real.log (B₁ : ℝ) + Real.log (Nat.card K : ℝ) := by
  let vM : ℕ := padicValNat ℓ M.factorial
  let vK : ℕ := padicValNat ℓ (Nat.card K)
  have hinc : nsmulSubgroup (ℓ ^ vM) H ≤ ch.range := prime_coker_inclusion ℓ hCoker
  obtain ⟨hFin_range, hCard_range⟩ := range_card_le ℓ ch
  have _ : Finite ch.range := hFin_range
  let incl : nsmulSubgroup (ℓ ^ vM) H → ch.range := fun z ↦ ⟨z.1, hinc z.2⟩
  have hincl_inj : Function.Injective incl := fun _ _ h ↦
    Subtype.ext (congrArg (Subtype.val : ch.range → H) h)
  have hFin_sub : Finite (nsmulSubgroup (ℓ ^ vM) H) := Finite.of_injective incl hincl_inj
  have hCard_sub : Nat.card (nsmulSubgroup (ℓ ^ vM) H) ≤ ℓ ^ vK :=
    (Nat.card_le_card_of_injective incl hincl_inj).trans hCard_range
  obtain ⟨hFin_quot, hCard_quot⟩ := quot_pow_bound ℓ B₁ hFinQuot hCardQuot vM
  obtain ⟨hFinH, hEq_H⟩ := coset_prod_card (nsmulSubgroup (ℓ ^ vM) H) hFin_quot hFin_sub
  have hCardH : Nat.card H ≤ B₁ ^ vM * ℓ ^ vK := by
    rw [hEq_H]
    exact Nat.mul_le_mul hCard_quot hCard_sub
  have _ : Finite H := hFinH
  have hpowK_le : ℓ ^ padicValNat ℓ (Nat.card K) ≤ Nat.card K := by
    refine Nat.le_of_dvd Nat.card_pos ?_
    rw [Nat.padicValNat_def]
    exact pow_multiplicity_dvd ℓ (Nat.card K)
  have hposH : (0 : ℝ) < (Nat.card H : ℝ) := by exact_mod_cast Nat.card_pos
  refine ⟨hFinH, hCardH, fun hMℓ ↦ ?_, ?_⟩
  · have hnot_dvd : ¬ (ℓ ∣ M.factorial) :=
      mt (Fact.out : ℓ.Prime).dvd_factorial.mp (not_le_of_gt hMℓ)
    have hv0 : padicValNat ℓ M.factorial = 0 := by
      rw [Nat.padicValNat_def]
      exact multiplicity_eq_zero_of_not_dvd hnot_dvd
    have hle_K : Nat.card H ≤ Nat.card K := by
      calc Nat.card H
          ≤ B₁ ^ padicValNat ℓ M.factorial * ℓ ^ padicValNat ℓ (Nat.card K) := hCardH
        _ = ℓ ^ padicValNat ℓ (Nat.card K) := by rw [hv0, pow_zero, one_mul]
        _ ≤ Nat.card K := hpowK_le
    exact Real.log_le_log hposH (by exact_mod_cast hle_K)
  · have hvM_le : padicValNat ℓ M.factorial ≤ M := factorial_val_le ℓ M
    have hle_prod : Nat.card H ≤ B₁ ^ M * Nat.card K :=
      hCardH.trans (Nat.mul_le_mul (Nat.pow_le_pow_right hB₁ hvM_le) hpowK_le)
    have hB_ne : ((B₁ : ℝ) ^ M) ≠ 0 := pow_ne_zero M (Nat.cast_ne_zero.mpr (by omega))
    have hK_ne : (Nat.card K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp Nat.card_pos)
    calc Real.log (Nat.card H : ℝ)
        ≤ Real.log ((B₁ ^ M * Nat.card K : ℕ) : ℝ) :=
          Real.log_le_log hposH (by exact_mod_cast hle_prod)
      _ = Real.log ((B₁ : ℝ) ^ M * (Nat.card K : ℝ)) := by rw [Nat.cast_mul, Nat.cast_pow]
      _ = Real.log ((B₁ : ℝ) ^ M) + Real.log (Nat.card K : ℝ) := Real.log_mul hB_ne hK_ne
      _ = (M : ℝ) * Real.log (B₁ : ℝ) + Real.log (Nat.card K : ℝ) := by rw [Real.log_pow]

/-! ### 5. Minimal-Locus Étale $H^2$ Carriers, Mod-$\ell$ Quotient Bound, and $K_2$ Synthesis -/

/-- Canonical minimal-locus integral étale degree-$2$ cohomology group
$H^2(G_{F, S_\ell}, \mathbb{Z}_\ell(i))$ (`\label{def:sc-pcd-minlocus}`). -/
@[expose]
def MinLocusPadicH2 (F : Type u) [Field F] [NumberField F] (ℓ : ℕ) [Fact ℓ.Prime] (i : ℤ) :
    Type u :=
  ContCohomology.H2 (unramifiedOutsideGaloisGroup F (primesAboveSet F ℓ))
    (PadicTateTwist (unramifiedOutsideCyclotomicChar ℓ F (primesAboveSet F ℓ) Set.Subset.rfl) i)

/-- Abelian group structure on `MinLocusPadicH2 F ℓ i` (`\label{def:sc-pcd-minlocus}`). -/
instance instAddCommGroupMinLocusPadicH2 (F : Type u) [Field F] [NumberField F]
    (ℓ : ℕ) [Fact ℓ.Prime] (i : ℤ) :
    AddCommGroup (MinLocusPadicH2 F ℓ i) :=
  inferInstanceAs (AddCommGroup
    (ContCohomology.H2 (unramifiedOutsideGaloisGroup F (primesAboveSet F ℓ))
      (PadicTateTwist
        (unramifiedOutsideCyclotomicChar ℓ F (primesAboveSet F ℓ) Set.Subset.rfl) i)))

/-- Canonical `ℤ_[ℓ]`-module structure on `MinLocusPadicH2 F ℓ i`
(`\label{def:sc-pcd-minlocus}`). -/
instance instModulePadicIntMinLocusPadicH2 (F : Type u) [Field F] [NumberField F]
    (ℓ : ℕ) [Fact ℓ.Prime] (i : ℤ) :
    Module ℤ_[ℓ] (MinLocusPadicH2 F ℓ i) :=
  instModuleCohomPadicTwist
    (unramifiedOutsideCyclotomicChar ℓ F (primesAboveSet F ℓ) Set.Subset.rfl) i

/-- Canonical minimal-locus level-$1$ mod-$\ell$ étale degree-$2$ cohomology group
$H^2(G_{F, S_\ell}, (\mathbb{Z}/\ell\mathbb{Z})(i))$ (`\label{def:sc-pcd-minlocus}`). -/
@[expose]
def MinLocusModOneH2 (F : Type u) [Field F] [NumberField F] (ℓ : ℕ) [Fact ℓ.Prime] (i : ℤ) :
    Type u :=
  ContCohomology.H2 (unramifiedOutsideGaloisGroup F (primesAboveSet F ℓ))
    (ModPowTateTwist (unramifiedOutsideCyclotomicChar ℓ F (primesAboveSet F ℓ) Set.Subset.rfl) i 1)

/-- Abelian group structure on `MinLocusModOneH2 F ℓ i` (`\label{def:sc-pcd-minlocus}`). -/
instance instAddCommGroupMinLocusModOneH2 (F : Type u) [Field F] [NumberField F]
    (ℓ : ℕ) [Fact ℓ.Prime] (i : ℤ) :
    AddCommGroup (MinLocusModOneH2 F ℓ i) :=
  inferInstanceAs (AddCommGroup
    (ContCohomology.H2 (unramifiedOutsideGaloisGroup F (primesAboveSet F ℓ))
      (ModPowTateTwist
        (unramifiedOutsideCyclotomicChar ℓ F (primesAboveSet F ℓ) Set.Subset.rfl) i 1)))

private theorem minLocus_padicCast_smul_eq (F : Type u) [Field F] [NumberField F] (ℓ : ℕ)
    [Fact ℓ.Prime] (i : ℤ) (d : MinLocusPadicH2 F ℓ i) :
    ∀ n : ℕ, (n : ℤ_[ℓ]) • d = n • d
  | 0 => by
      let instMod := instModuleCohomPadicTwist
        (unramifiedOutsideCyclotomicChar ℓ F (primesAboveSet F ℓ) Set.Subset.rfl) i
      exact (congrArg (· • d) Nat.cast_zero).trans ((instMod.zero_smul d).trans (zero_nsmul d).symm)
  | n + 1 => by
      let instMod := instModuleCohomPadicTwist
        (unramifiedOutsideCyclotomicChar ℓ F (primesAboveSet F ℓ) Set.Subset.rfl) i
      calc ((n + 1 : ℕ) : ℤ_[ℓ]) • d
          = ((n : ℤ_[ℓ]) + 1) • d := congrArg (· • d) (Nat.cast_succ n)
        _ = (n : ℤ_[ℓ]) • d + (1 : ℤ_[ℓ]) • d := instMod.add_smul (n : ℤ_[ℓ]) 1 d
        _ = n • d + d :=
            congrArg₂ (· + ·) (minLocus_padicCast_smul_eq F ℓ i d n) (instMod.one_smul d)
        _ = (n + 1) • d := (succ_nsmul d n).symm

/-- Public helper proving `c ∈ (cohomModProj ... 1).ker` on `ℓ • d`
(`\label{def:sc-pcd-minlocus}`). -/
theorem nsmul_mem_ker_minLocusCohomModProj (F : Type u) [Field F] [NumberField F]
    (ℓ : ℕ) [Fact ℓ.Prime] (i : ℤ) :
    ∀ c ∈ nsmulSubgroup ℓ (MinLocusPadicH2 F ℓ i),
      cohomModProj
        (unramifiedOutsideCyclotomicChar ℓ F (primesAboveSet F ℓ) Set.Subset.rfl) i 1 c = 0 := by
  rintro c ⟨d, rfl⟩
  exact (mem_ker_cohomModProj_iff _ i 1 (ℓ • d)).mpr
    ⟨d, (congrArg (· • d) (pow_one (ℓ : ℤ_[ℓ]))).trans
      (minLocus_padicCast_smul_eq F ℓ i d ℓ)⟩

/-- Injective homomorphism `modQuotGroup ℓ (MinLocusPadicH2 F ℓ i) →+ MinLocusModOneH2 F ℓ i`
induced by mod-$\ell$ cocycle reduction (`\label{thm:sc-pcd-modquot}`). -/
@[expose]
def minLocusModQuotToModOne (F : Type u) [Field F] [NumberField F] (ℓ : ℕ) [Fact ℓ.Prime]
    (i : ℤ) :
    modQuotGroup ℓ (MinLocusPadicH2 F ℓ i) →+ MinLocusModOneH2 F ℓ i :=
  QuotientAddGroup.lift (nsmulSubgroup ℓ (MinLocusPadicH2 F ℓ i))
    (cohomModProj (unramifiedOutsideCyclotomicChar ℓ F (primesAboveSet F ℓ) Set.Subset.rfl) i 1)
    (nsmul_mem_ker_minLocusCohomModProj F ℓ i)

/-- Evaluation of `minLocusModQuotToModOne F ℓ i` on a quotient class
(`\label{thm:sc-pcd-modquot}`). -/
@[simp]
theorem minLocusModQuotToModOne_mk (F : Type u) [Field F] [NumberField F] (ℓ : ℕ) [Fact ℓ.Prime]
    (i : ℤ) (c : MinLocusPadicH2 F ℓ i) :
    minLocusModQuotToModOne F ℓ i (modQuotMk ℓ (MinLocusPadicH2 F ℓ i) c) =
      cohomModProj
        (unramifiedOutsideCyclotomicChar ℓ F (primesAboveSet F ℓ) Set.Subset.rfl) i 1 c :=
  rfl

/-- Injectivity of `minLocusModQuotToModOne F ℓ i` (`\label{thm:sc-pcd-modquot}`). -/
theorem injective_minLocusModQuotToModOne (F : Type u) [Field F] [NumberField F] (ℓ : ℕ)
    [Fact ℓ.Prime] (i : ℤ) :
    Function.Injective (minLocusModQuotToModOne F ℓ i) := by
  rw [← AddMonoidHom.ker_eq_bot_iff, eq_bot_iff]
  intro q hq
  rw [AddMonoidHom.mem_ker] at hq
  obtain ⟨c, rfl⟩ := surjective_modQuotMk ℓ (MinLocusPadicH2 F ℓ i) q
  rw [minLocusModQuotToModOne_mk] at hq
  have hker : c ∈ (cohomModProj
      (unramifiedOutsideCyclotomicChar ℓ F (primesAboveSet F ℓ) Set.Subset.rfl) i 1).ker := hq
  obtain ⟨d, hd⟩ := (mem_ker_cohomModProj_iff _ i 1 c).mp hker
  have hd' : ℓ • d = c :=
    (minLocus_padicCast_smul_eq F ℓ i d ℓ).symm.trans
      ((congrArg (· • d) (pow_one (ℓ : ℤ_[ℓ]))).symm.trans hd)
  rw [AddSubgroup.mem_bot]
  change QuotientAddGroup.mk' (nsmulSubgroup ℓ (MinLocusPadicH2 F ℓ i)) c =
    (0 : MinLocusPadicH2 F ℓ i ⧸ nsmulSubgroup ℓ (MinLocusPadicH2 F ℓ i))
  rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff, mem_nsmulSubgroup_iff]
  exact ⟨d, hd'⟩

/-- Unconditional finiteness and cardinality bound
`Nat.card (modQuotGroup ℓ (MinLocusPadicH2 F ℓ i)) ≤ Nat.card (MinLocusModOneH2 F ℓ i)`
(`\label{thm:sc-pcd-modquot}`). -/
theorem finite_and_natCard_modQuot_padicH2_le (F : Type u) [Field F] [NumberField F]
    (ℓ : ℕ) [hℓ : Fact ℓ.Prime] (i : ℤ) :
    Finite (MinLocusModOneH2 F ℓ i) ∧
      1 ≤ Nat.card (MinLocusModOneH2 F ℓ i) ∧
      Finite (modQuotGroup ℓ (MinLocusPadicH2 F ℓ i)) ∧
      Nat.card (modQuotGroup ℓ (MinLocusPadicH2 F ℓ i)) ≤ Nat.card (MinLocusModOneH2 F ℓ i) := by
  have hSfin : (primesAboveSet F ℓ).Finite :=
    finite_primesAboveSet F hℓ.out.ne_zero
  have hFinMod : Finite (MinLocusModOneH2 F ℓ i) :=
    (finite_first_and_second_unramifiedOutside ℓ hSfin Set.Subset.rfl i 1).2
  have _ : Finite (MinLocusModOneH2 F ℓ i) := hFinMod
  have hPos : 1 ≤ Nat.card (MinLocusModOneH2 F ℓ i) := Nat.card_pos
  have hinj := injective_minLocusModQuotToModOne F ℓ i
  have hFinQuot : Finite (modQuotGroup ℓ (MinLocusPadicH2 F ℓ i)) := Finite.of_injective _ hinj
  have hLe : Nat.card (modQuotGroup ℓ (MinLocusPadicH2 F ℓ i)) ≤
      Nat.card (MinLocusModOneH2 F ℓ i) :=
    Nat.card_le_card_of_injective _ hinj
  exact ⟨hFinMod, hPos, hFinQuot, hLe⟩

/-- Synthesis of `Finite (PaperLib.Algebra.KTheory.AlgebraicK2 (𝓞 F))` and integral-to-tame-kernel
surjectivity from
`BassTateFg`, `IsTameExact (𝓞 F) F ∅`, and torsionness of `algebraicK2TameKernel (𝓞 F) F`
(`\label{thm:sc-pcd-k2}`). -/
theorem finite_algebraicK2_of_tameExact_and_torsion (F : Type u) [Field F] [NumberField F]
    (hEx : IsTameExact (𝓞 F) F ∅)
    (hTor : ∀ x : QuillenChernSurjection.algebraicK2TameKernel (𝓞 F) F,
      x ∈ addTorsionSubgroup (QuillenChernSurjection.algebraicK2TameKernel (𝓞 F) F)) :
    Finite (PaperLib.Algebra.KTheory.AlgebraicK2 (𝓞 F)) ∧
      (QuillenChernSurjection.algebraicK2IntegralMap (𝓞 F) F).range =
        QuillenChernSurjection.algebraicK2TameKernel (𝓞 F) F := by
  have hfg : AddGroup.FG (QuillenChernSurjection.algebraicK2TameKernel (𝓞 F) F) :=
    (fg_algebraicK2TameKernel_numberField F).1
  have hFinTame : Finite (QuillenChernSurjection.algebraicK2TameKernel (𝓞 F) F) :=
    finite_of_fg_torsion _ hfg hTor
  exact ⟨(finite_card_fg_of_isTameExact hEx).1.mpr hFinTame,
    range_integralMap_of_isTameExact hEx⟩

/-- Concrete ground verification over `ℚ` and `ℤ_[3]` exercising `ProjLimAddGroup.evalHom`,
`primeAboveLocus`, `padicRangeSubmod`, and `minLocusModQuotToModOne`
(`\label{prop:sc-pcd-ground}`). -/
theorem ground_padic_coker_descent :
    let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    (ProjLimAddGroup.evalHom 0
        (0 : ProjLimAddGroup (fun _ ↦ Unit) (fun _ ↦ 0))) = () ∧
      (primeAboveLocus ℚ 3).Finite ∧
      @padicRangeSubmod 3 ⟨Nat.prime_three⟩ Unit ℤ_[3] _ _ _ _ 0 = ⊥ ∧
      @Function.Injective _ _ (@minLocusModQuotToModOne ℚ _ _ 3 ⟨Nat.prime_three⟩ 2) := by
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact ⟨rfl, (primeAboveLocus_finite_and_card_le ℚ 3).1,
    padicRangeSubmod_zero 3, injective_minLocusModQuotToModOne ℚ 3 2⟩

end PaperLib.NumberTheory.Iwasawa.SouleChern.PadicCokerDescent

end
