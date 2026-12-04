module

public import PaperLib.RingTheory.WittVector.Truncated
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.FieldTheory.Galois.Abelian
public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.GroupTheory.Exponent
public import Mathlib.RingTheory.WittVector.Compare
public import TauCeti.Topology.Algebra.Group.Profinite.MaximalProP

import Mathlib.Algebra.Algebra.ZMod
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.Group.Equiv.TypeTags
import Mathlib.Algebra.Group.TypeTags.Hom
import Mathlib.Data.ZMod.Units
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.FieldTheory.Finiteness
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.KrullTopology
import Mathlib.FieldTheory.Perfect
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity
import Mathlib.RingTheory.Trace.Basic
import Mathlib.RingTheory.WittVector.DiscreteValuationRing
import Mathlib.RingTheory.WittVector.Domain
import Mathlib.RingTheory.WittVector.Frobenius
import Mathlib.RingTheory.WittVector.Identities
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.WittPolynomial
import Mathlib.Topology.Algebra.ContinuousMonoidHom
import Mathlib.Topology.Instances.ZMod
import TauCeti.FieldTheory.Galois.FixedField
import TauCeti.FieldTheory.KrullTopology
import TauCeti.RingTheory.RootsOfUnity.ZMod
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic

/-!
# Artin–Schreier–Witt Cyclic `p^n`-Extensions and Pontryagin Duality

Cyclic `ℤ/p^nℤ`-Artin–Schreier–Witt theory over fields of prime characteristic `p`: exactness of
`0 → W_n(𝔽_p) → W_n(K) --(F - 1)--> W_n(K)`, additive Hilbert 90, Pontryagin duality for continuous
Galois characters into `ZMod (p ^ n)`, and the cyclic `p^n`-tower subfield correspondence, all
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace PaperLib.FieldTheory.SchmidWittKrullPfister

open TruncatedWittVector

/-! ### 1. Exactness of the Artin–Schreier–Witt Sequence and Induced Cokernel Maps -/

section ExactnessAndCokernelMaps

variable (p n : ℕ) [hp : Fact p.Prime]

/-- Truncated Artin–Schreier–Witt operator `℘_n = F_n - id` on `TruncatedWittVector p n R`. -/
@[expose] noncomputable def aswFrobMinusId (R : Type*) [CommRing R] [CharP R p] :
    TruncatedWittVector p n R →+ TruncatedWittVector p n R :=
  (frobeniusEnd (p := p) (n := n) (R := R)).toAddMonoidHom - AddMonoidHom.id _

theorem aswFrobMinusId_def (R : Type*) [CommRing R] [CharP R p] :
    aswFrobMinusId p n R = (frobeniusEnd (p := p) (n := n) (R := R)).toAddMonoidHom -
      AddMonoidHom.id (TruncatedWittVector p n R) := rfl

variable {p n} in
@[simp] theorem aswFrobMinusId_apply {R : Type*} [CommRing R] [CharP R p]
    (x : TruncatedWittVector p n R) : aswFrobMinusId p n R x = frobeniusEnd x - x := rfl

/-- Canonical inclusion `W_n(𝔽_p) →+* W_n(R)` induced by `ZMod.castHom`. -/
@[expose] noncomputable def aswFpInclusion (R : Type*) [CommRing R] [CharP R p] :
    TruncatedWittVector p n (ZMod p) →+* TruncatedWittVector p n R :=
  TruncatedWittVector.map (ZMod.castHom dvd_rfl R)

theorem aswFpInclusion_def (R : Type*) [CommRing R] [CharP R p] :
    aswFpInclusion p n R = TruncatedWittVector.map (ZMod.castHom dvd_rfl R) := rfl

/-- Canonical prime Witt homomorphism `ZMod (p ^ n) →+* TruncatedWittVector p n R`. -/
@[expose] noncomputable def aswPrimeHom (R : Type*) [CommRing R] [CharP R p] :
    ZMod (p ^ n) →+* TruncatedWittVector p n R :=
  (aswFpInclusion p n R).comp (zmodEquivTrunc p n).toRingHom

theorem aswPrimeHom_def (R : Type*) [CommRing R] [CharP R p] :
    aswPrimeHom p n R = (TruncatedWittVector.map (ZMod.castHom dvd_rfl R)).comp
      (zmodEquivTrunc p n).toRingHom := rfl

theorem aswPrimeHom_apply (R : Type*) [CommRing R] [CharP R p] (c : ZMod (p ^ n)) :
    aswPrimeHom p n R c =
      TruncatedWittVector.map (ZMod.castHom dvd_rfl R) (zmodEquivTrunc p n c) := rfl

theorem aswFpInclusion_eq_comp (R : Type*) [CommRing R] [CharP R p] :
    aswFpInclusion p n R = (aswPrimeHom p n R).comp (zmodEquivTrunc p n).symm.toRingHom := by
  ext x i; simp [aswPrimeHom_apply, aswFpInclusion]

theorem aswPrimeHom_injective (R : Type*) [CommRing R] [CharP R p] :
    Function.Injective (aswPrimeHom p n R) :=
  (map_injective (ZMod.castHom dvd_rfl R) (ZMod.castHom_injective R)).comp
    (zmodEquivTrunc p n).injective

theorem aswFpInclusion_injective (R : Type*) [CommRing R] [CharP R p] :
    Function.Injective (aswFpInclusion p n R) :=
  map_injective (ZMod.castHom dvd_rfl R) (ZMod.castHom_injective R)

@[simp] theorem map_aswPrimeHom {R S : Type*} [CommRing R] [CommRing S] [CharP R p] [CharP S p]
    (f : R →+* S) (c : ZMod (p ^ n)) :
    TruncatedWittVector.map f (aswPrimeHom p n R c) = aswPrimeHom p n S c := by
  rw [aswPrimeHom_apply, aswPrimeHom_apply, ← RingHom.comp_apply, TruncatedWittVector.map_comp]
  exact congrArg (fun g ↦ TruncatedWittVector.map g _) (RingHom.ext_zmod _ _)

@[simp] theorem truncate_aswPrimeHom {m : ℕ} {R : Type*} [CommRing R] [CharP R p] (hm : m ≤ n)
    (c : ZMod (p ^ n)) :
    truncate hm (aswPrimeHom p n R c) =
      aswPrimeHom p m R (ZMod.castHom (pow_dvd_pow p hm) (ZMod (p ^ m)) c) := by
  rw [aswPrimeHom_apply, aswPrimeHom_apply, ← map_truncate, commutes' p m hm c]

@[simp] theorem frobeniusEnd_aswPrimeHom {R : Type*} [CommRing R] [CharP R p] (c : ZMod (p ^ n)) :
    frobeniusEnd (aswPrimeHom p n R c) = aswPrimeHom p n R c := by
  ext i; rw [coeff_frobeniusEnd, aswPrimeHom_apply, coeff_map, ← map_pow, ZMod.pow_card]

private theorem pow_char_eq_self_iff_mem_range_zmodCast {K : Type*} [Field K] [CharP K p]
    (r : K) : r ^ p = r ↔ r ∈ Set.range (ZMod.castHom (dvd_rfl : p ∣ p) K) := by
  have hmem : r ∈ Set.range (ZMod.castHom (dvd_rfl : p ∣ p) K) ↔ r ∈ (⊥ : Subfield K) := by
    rw [← ZMod.fieldRange_castHom_eq_bot p (K := K)]; rfl
  rw [hmem]; let _ : Fintype (⊥ : Subfield K) := Subfield.fintypeBot K p
  exact (Subfield.mem_bot_iff_pow_eq_self (F := K) (p := p)).symm

/-- Over any field `K` of characteristic `p`, `ker (aswFrobMinusId p n K)` equals
`(aswPrimeHom p n K).toAddMonoidHom.range`. -/
theorem ker_aswFrobMinusId_eq_range_aswPrimeHom (K : Type*) [Field K] [CharP K p] :
    (aswFrobMinusId p n K).ker = (aswPrimeHom p n K).toAddMonoidHom.range := by
  ext x; rw [AddMonoidHom.mem_ker, aswFrobMinusId_apply, sub_eq_zero, AddMonoidHom.mem_range]
  refine ⟨fun hx ↦ ?_, fun ⟨c, hc⟩ ↦ hc ▸ frobeniusEnd_aswPrimeHom p n c⟩
  have hcoord : ∀ i : Fin n, ∃ a : ZMod p, ZMod.castHom dvd_rfl K a = x.coeff i := fun i ↦
    (pow_char_eq_self_iff_mem_range_zmodCast p (x.coeff i)).mp
      (by simpa [coeff_frobeniusEnd] using congrArg (coeff i) hx)
  refine ⟨(zmodEquivTrunc p n).symm (mk p fun i ↦ (hcoord i).choose), ?_⟩
  change aswPrimeHom p n K _ = x; rw [aswPrimeHom_apply, RingEquiv.apply_symm_apply]
  ext i; rw [coeff_map, coeff_mk]; exact (hcoord i).choose_spec

theorem exact_aswPrimeHom_aswFrobMinusId (K : Type*) [Field K] [CharP K p] :
    Function.Exact (aswPrimeHom p n K).toAddMonoidHom (aswFrobMinusId p n K) := fun x ↦ by
  rw [← AddMonoidHom.mem_ker, ker_aswFrobMinusId_eq_range_aswPrimeHom p n K]; rfl

variable {p n} in
theorem truncate_aswFrobMinusId {m : ℕ} {R : Type*} [CommRing R] [CharP R p]
    (hm : m ≤ n) (x : TruncatedWittVector p n R) :
    truncate hm (aswFrobMinusId p n R x) = aswFrobMinusId p m R (truncate hm x) := by
  rw [aswFrobMinusId_apply, aswFrobMinusId_apply, map_sub, truncate_frobeniusEnd]

variable {p n} in
theorem map_aswFrobMinusId {R S : Type*} [CommRing R] [CommRing S] [CharP R p] [CharP S p]
    (f : R →+* S) (x : TruncatedWittVector p n R) :
    TruncatedWittVector.map f (aswFrobMinusId p n R x) =
      aswFrobMinusId p n S (TruncatedWittVector.map f x) := by
  rw [aswFrobMinusId_apply, aswFrobMinusId_apply, map_sub, map_frobeniusEnd]

variable {p n} in
@[simp] theorem aswFrobMinusId_verschiebung {R : Type*} [CommRing R] [CharP R p]
    (x : TruncatedWittVector p n R) :
    aswFrobMinusId p (n + 1) R (verschiebung x) = verschiebung (aswFrobMinusId p n R x) := by
  rw [aswFrobMinusId_apply, aswFrobMinusId_apply, map_sub, verschiebung_frobeniusEnd]

variable {p} in
@[simp] theorem aswFrobMinusId_verschiebungIterate (k : ℕ) {m : ℕ} {R : Type*} [CommRing R]
    [CharP R p] (x : TruncatedWittVector p m R) :
    aswFrobMinusId p (k + m) R (verschiebungIterate k x) =
      verschiebungIterate k (aswFrobMinusId p m R x) := by
  rw [aswFrobMinusId_apply, aswFrobMinusId_apply, map_sub, verschiebungIterate_frobeniusEnd]

private theorem exists_pow_sub_self_eq_of_isSepClosed (K : Type*) [Field K] [CharP K p]
    [IsSepClosed K] (a : K) : ∃ x : K, x ^ p - x = a := by
  let P : Polynomial K := Polynomial.X ^ p - Polynomial.X - Polynomial.C a
  have hlt : (Polynomial.X + Polynomial.C a : Polynomial K).degree <
      (Polynomial.X ^ p : Polynomial K).degree := by
    rw [Polynomial.degree_X_pow]
    exact (Polynomial.degree_add_le _ _).trans_lt (max_lt_iff.mpr ⟨by simpa using hp.out.one_lt,
      Polynomial.degree_C_le.trans_lt (by simpa using zero_lt_one.trans hp.out.one_lt)⟩)
  have hdeg : P.degree = p := by
    rw [show P = Polynomial.X ^ p - (Polynomial.X + Polynomial.C a) from sub_sub _ _ _,
      Polynomial.degree_sub_eq_left_of_degree_lt hlt, Polynomial.degree_X_pow]
  obtain ⟨x, hx⟩ := IsSepClosed.exists_root P
    (by rw [hdeg]; exact Nat.cast_ne_zero.mpr hp.out.ne_zero)
    ⟨0, -1, by simp [P, Polynomial.derivative_X_pow]⟩
  exact ⟨x, by simpa [P, sub_eq_zero] using hx⟩

/-- Surjectivity of `aswFrobMinusId p n K` over any separably closed field `K` of char `p`. -/
theorem aswFrobMinusId_surjective_of_isSepClosed (K : Type*) [Field K] [CharP K p]
    [IsSepClosed K] : Function.Surjective (aswFrobMinusId p n K) := by
  induction n with
  | zero => intro y; exact ⟨0, Subsingleton.elim _ _⟩
  | succ n ih =>
    intro y; obtain ⟨x', hx'⟩ := ih (truncate (Nat.le_succ n) y)
    obtain ⟨x₁, hx₁⟩ := truncate_surjective (p := p) (Nat.le_succ n) x'
    have hker : y - aswFrobMinusId p (n + 1) K x₁ ∈ RingHom.ker (truncate (Nat.le_add_right n 1)) :=
      by rw [RingHom.mem_ker, map_sub, truncate_aswFrobMinusId, hx₁, hx', sub_self]
    obtain ⟨r₁, hr₁⟩ := mem_ker_truncate_iff_exists_verschiebungIterate.mp hker
    obtain ⟨z, hz⟩ := exists_pow_sub_self_eq_of_isSepClosed p K (r₁.coeff 0)
    have hz₁ : aswFrobMinusId p 1 K (lengthOneRingEquiv.symm z) = r₁ := by
      ext i; rw [Fin.eq_zero i, aswFrobMinusId_apply, ← constantCoeff_apply, map_sub,
        constantCoeff_apply, constantCoeff_apply, coeff_frobeniusEnd, coeff_lengthOneRingEquiv_symm]
      exact hz
    refine ⟨x₁ + verschiebungIterate n (lengthOneRingEquiv.symm z), ?_⟩
    rw [map_add, aswFrobMinusId_verschiebungIterate, hz₁, hr₁, add_sub_cancel]

/-- **Exactness of the Artin–Schreier–Witt sequence**
`0 → W_n(𝔽_p) → W_n(K) →[℘ = F - 1] W_n(K)`. -/
theorem artinSchreierWittFrobMinusId_exactFpKernel (K : Type*) [Field K] [CharP K p] :
    Function.Injective (aswFpInclusion p n K) ∧
      Function.Exact (aswFpInclusion p n K).toAddMonoidHom (aswFrobMinusId p n K) ∧
      (aswFrobMinusId p n K).ker = (aswPrimeHom p n K).toAddMonoidHom.range ∧
      (IsSepClosed K → Function.Surjective (aswFrobMinusId p n K)) := by
  refine ⟨aswFpInclusion_injective p n K, ?_, ker_aswFrobMinusId_eq_range_aswPrimeHom p n K,
    fun _ ↦ aswFrobMinusId_surjective_of_isSepClosed p n K⟩
  intro x; rw [exact_aswPrimeHom_aswFrobMinusId p n K x, aswFpInclusion_eq_comp]
  exact ⟨fun ⟨c, hc⟩ ↦ ⟨zmodEquivTrunc p n c, by simpa [AddMonoidHom.comp_apply] using hc⟩,
    fun ⟨w, hw⟩ ↦ ⟨(zmodEquivTrunc p n).symm w, by simpa [AddMonoidHom.comp_apply] using hw⟩⟩

/-- The **Artin–Schreier–Witt cokernel** `W_n(R) ⧸ im(℘_n)`. -/
@[expose] def AswCoker (R : Type*) [CommRing R] [CharP R p] : Type _ :=
  TruncatedWittVector p n R ⧸ (aswFrobMinusId p n R).range

theorem aswCoker_def (R : Type*) [CommRing R] [CharP R p] :
    AswCoker p n R = (TruncatedWittVector p n R ⧸ (aswFrobMinusId p n R).range) := rfl

noncomputable instance AswCoker.instAddCommGroup (R : Type*) [CommRing R] [CharP R p] :
    AddCommGroup (AswCoker p n R) :=
  QuotientAddGroup.Quotient.addCommGroup (aswFrobMinusId p n R).range

theorem truncatedWittVector_charP_pow (R : Type*) [CommRing R] [CharP R p] :
    CharP (TruncatedWittVector p n R) (p ^ n) :=
  have := TruncatedWittVector.charP_zmod p n
  charP_of_injective_ringHom
    (map_injective (ZMod.castHom dvd_rfl R) (ZMod.castHom_injective R)) (p ^ n)

noncomputable instance AswCoker.instModuleZModPow (R : Type*) [CommRing R] [CharP R p] :
    Module (ZMod (p ^ n)) (AswCoker p n R) :=
  QuotientAddGroup.zmodModule fun x ↦ by
    have h0 : ((p ^ n : ℕ) : TruncatedWittVector p n R) = 0 :=
      @CharP.cast_eq_zero _ _ _ (truncatedWittVector_charP_pow p n R)
    rw [nsmul_eq_mul, h0, zero_mul]; exact zero_mem _

/-- Canonical quotient projection `W_n(R) →+ AswCoker p n R`. -/
@[expose] noncomputable def aswCokerMk (R : Type*) [CommRing R] [CharP R p] :
    TruncatedWittVector p n R →+ AswCoker p n R :=
  QuotientAddGroup.mk' (aswFrobMinusId p n R).range

theorem aswCokerMk_def (R : Type*) [CommRing R] [CharP R p] :
    aswCokerMk p n R = QuotientAddGroup.mk' (aswFrobMinusId p n R).range := rfl

theorem aswCokerMk_surjective (R : Type*) [CommRing R] [CharP R p] :
    Function.Surjective (aswCokerMk p n R) := QuotientAddGroup.mk'_surjective _

variable {p n} in
theorem aswCokerMk_eq_zero_iff {R : Type*} [CommRing R] [CharP R p]
    (x : TruncatedWittVector p n R) :
    aswCokerMk p n R x = 0 ↔ ∃ y : TruncatedWittVector p n R, frobeniusEnd y - y = x := by
  change QuotientAddGroup.mk' (aswFrobMinusId p n R).range x = 0 ↔ _
  rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff, AddMonoidHom.mem_range]
  simp only [aswFrobMinusId_apply]

variable {p n} in
theorem aswCokerMk_eq_iff {R : Type*} [CommRing R] [CharP R p]
    (x y : TruncatedWittVector p n R) :
    aswCokerMk p n R x = aswCokerMk p n R y ↔
      ∃ z : TruncatedWittVector p n R, frobeniusEnd z - z = x - y := by
  rw [← sub_eq_zero, ← map_sub, aswCokerMk_eq_zero_iff]

/-- The injective multiplication-by-`p` embedding `ZMod (p ^ n) →+ ZMod (p ^ (n + 1))`. -/
@[expose] def zmodPowMulP : ZMod (p ^ n) →+ ZMod (p ^ (n + 1)) where
  toFun c := (p : ZMod (p ^ (n + 1))) * (ZMod.cast c : ZMod (p ^ (n + 1)))
  map_zero' := by simp
  map_add' a b := by
    have hnat : a.val + b.val = (a + b).val + p ^ n * ((a.val + b.val) / p ^ n) := by
      rw [ZMod.val_add]; exact (Nat.mod_add_div _ _).symm
    have hmul : p * (a.val + b.val) =
        p * (a + b).val + p ^ (n + 1) * ((a.val + b.val) / p ^ n) := by
      conv_lhs => rw [hnat, mul_add, ← mul_assoc, mul_comm p (p ^ n), ← pow_succ]
    have hc := congrArg (Nat.cast : ℕ → ZMod (p ^ (n + 1))) hmul
    simp only [Nat.cast_mul, Nat.cast_add, ZMod.natCast_self, zero_mul, add_zero] at hc
    simp only [ZMod.cast_eq_val]; rw [← hc, mul_add]

theorem zmodPowMulP_def (c : ZMod (p ^ n)) :
    zmodPowMulP p n c = (p : ZMod (p ^ (n + 1))) * (ZMod.cast c : ZMod (p ^ (n + 1))) := rfl

theorem zmodPowMulP_injective : Function.Injective (zmodPowMulP p n) := by
  rw [injective_iff_map_eq_zero]; intro c hc
  rw [zmodPowMulP_def, ZMod.cast_eq_val] at hc
  have hcast : ((p * c.val : ℕ) : ZMod (p ^ (n + 1))) = 0 := by simpa using hc
  rw [ZMod.natCast_eq_zero_iff, pow_succ'] at hcast
  have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.out.ne_zero⟩
  have hval : c.val = 0 := Nat.eq_zero_of_dvd_of_lt
    (Nat.dvd_of_mul_dvd_mul_left hp.out.pos (by simpa using hcast)) (ZMod.val_lt c)
  exact ZMod.val_injective _ (by simpa using hval)

@[simp] theorem verschiebung_aswPrimeHom {R : Type*} [CommRing R] [CharP R p] (c : ZMod (p ^ n)) :
    verschiebung (aswPrimeHom p n R c) = aswPrimeHom p (n + 1) R (zmodPowMulP p n c) := by
  have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.out.ne_zero⟩
  have hcast : ZMod.castHom (pow_dvd_pow p (Nat.le_succ n)) (ZMod (p ^ n))
      (ZMod.cast c : ZMod (p ^ (n + 1))) = c := by
    rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.cast_eq_val,
      ZMod.val_natCast_of_lt (lt_of_lt_of_le (ZMod.val_lt c)
        (Nat.pow_le_pow_right hp.out.pos (Nat.le_succ n))), ZMod.natCast_zmod_val]
  let w : WittVector p (ZMod p) :=
    WittVector.fromPadicInt p ((ZMod.cast c : ZMod (p ^ (n + 1))).val : ℤ_[p])
  have hw_succ : WittVector.truncate (n + 1) w =
      zmodEquivTrunc p (n + 1) (ZMod.cast c : ZMod (p ^ (n + 1))) := by
    dsimp only [w]; rw [WittVector.fromPadicInt, WittVector.truncate_lift]
    change zmodEquivTrunc p (n + 1) (PadicInt.toZModPow (n + 1) _) = _
    rw [map_natCast, ZMod.natCast_zmod_val]
  have hw_n : WittVector.truncate n w = zmodEquivTrunc p n c := by
    rw [← truncate_wittVector_truncate (Nat.le_succ n) w, hw_succ, commutes' p n _ _, hcast]
  have hv_zmod : verschiebung (zmodEquivTrunc p n c) =
      zmodEquivTrunc p (n + 1) (zmodPowMulP p n c) := by
    rw [← hw_n, verschiebung_wittVector_truncate, WittVector.verschiebung_zmod, map_mul,
      map_natCast, hw_succ, ← map_natCast (zmodEquivTrunc p (n + 1)), ← map_mul, mul_comm,
      zmodPowMulP_def]
  rw [aswPrimeHom_apply, ← map_verschiebung, hv_zmod]; rfl

variable {p n}

/-- Induced truncation homomorphism on `AswCoker` for `m ≤ n`. -/
@[expose] noncomputable def cokerTruncate {m : ℕ} (K : Type*) [CommRing K] [CharP K p]
    (hm : m ≤ n) : AswCoker p n K →+ AswCoker p m K :=
  QuotientAddGroup.map (aswFrobMinusId p n K).range (aswFrobMinusId p m K).range
    (truncate hm).toAddMonoidHom
    (by rintro _ ⟨x, rfl⟩; exact ⟨truncate hm x, (truncate_aswFrobMinusId hm x).symm⟩)

@[simp] theorem cokerTruncate_mk {m : ℕ} (K : Type*) [CommRing K] [CharP K p] (hm : m ≤ n)
    (x : TruncatedWittVector p n K) :
    cokerTruncate K hm (aswCokerMk p n K x) = aswCokerMk p m K (truncate hm x) := rfl

theorem cokerTruncate_surjective {m : ℕ} (K : Type*) [CommRing K] [CharP K p] (hm : m ≤ n) :
    Function.Surjective (cokerTruncate (p := p) (n := n) (m := m) K hm) := by
  intro q; obtain ⟨y, rfl⟩ := aswCokerMk_surjective p m K q
  obtain ⟨x, rfl⟩ := truncate_surjective (p := p) hm y; exact ⟨aswCokerMk p n K x, rfl⟩

@[simp] theorem cokerTruncate_rfl (K : Type*) [CommRing K] [CharP K p] :
    cokerTruncate (p := p) (n := n) K le_rfl = AddMonoidHom.id _ := by
  ext q; obtain ⟨x, rfl⟩ := aswCokerMk_surjective p n K q
  change aswCokerMk p n K (truncate le_rfl x) = aswCokerMk p n K x
  exact congrArg (aswCokerMk p n K) (TruncatedWittVector.ext fun i ↦ by rw [coeff_truncate]; rfl)

theorem cokerTruncate_comp {k m : ℕ} (K : Type*) [CommRing K] [CharP K p]
    (hkm : k ≤ m) (hmn : m ≤ n) :
    (cokerTruncate (p := p) K hkm).comp (cokerTruncate (p := p) K hmn) =
      cokerTruncate K (hkm.trans hmn) := by
  ext q; obtain ⟨x, rfl⟩ := aswCokerMk_surjective p n K q; simp [truncate_truncate]

variable (p n)

/-- Induced Verschiebung homomorphism `AswCoker p n K →+ AswCoker p (n + 1) K`. -/
@[expose] noncomputable def cokerVerschiebung (K : Type*) [CommRing K] [CharP K p] :
    AswCoker p n K →+ AswCoker p (n + 1) K :=
  QuotientAddGroup.map (aswFrobMinusId p n K).range (aswFrobMinusId p (n + 1) K).range
    verschiebung (by rintro _ ⟨x, rfl⟩; exact ⟨verschiebung x, aswFrobMinusId_verschiebung x⟩)

@[simp] theorem cokerVerschiebung_mk (K : Type*) [CommRing K] [CharP K p]
    (x : TruncatedWittVector p n K) :
    cokerVerschiebung p n K (aswCokerMk p n K x) = aswCokerMk p (n + 1) K (verschiebung x) := rfl

/-- Induced Verschiebung on `AswCoker` is injective over any field of characteristic `p`. -/
theorem cokerVerschiebung_injective (K : Type*) [Field K] [CharP K p] :
    Function.Injective (cokerVerschiebung p n K) := by
  rw [injective_iff_map_eq_zero]; intro q hq; obtain ⟨x, rfl⟩ := aswCokerMk_surjective p n K q
  rw [cokerVerschiebung_mk, aswCokerMk_eq_zero_iff] at hq; obtain ⟨y, hy⟩ := hq
  have hy0 : y.coeff 0 ^ p = y.coeff 0 := sub_eq_zero.mp <| by
    have h0 : constantCoeff p (n + 1) K (frobeniusEnd y - y) = 0 := by
      rw [hy, constantCoeff_apply, coeff_verschiebung_zero]
    simpa [map_sub, constantCoeff_apply, coeff_frobeniusEnd] using h0
  obtain ⟨c, hc⟩ := (pow_char_eq_self_iff_mem_range_zmodCast p (y.coeff 0)).mp hy0
  let y' := y - aswPrimeHom p (n + 1) K (c.val : ZMod (p ^ (n + 1)))
  have hy'_wp : aswFrobMinusId p (n + 1) K y' = verschiebung x := by
    simp only [y', map_sub, aswFrobMinusId_apply, frobeniusEnd_aswPrimeHom, sub_self, sub_zero]
    exact hy
  have hy'0 : y'.coeff 0 = 0 := by
    have hc' : (aswPrimeHom p (n + 1) K (c.val : ZMod (p ^ (n + 1)))).coeff 0 = y.coeff 0 := by
      rw [map_natCast, ← constantCoeff_apply, map_natCast, ← hc, ZMod.castHom_apply,
        ZMod.cast_eq_val]
    dsimp only [y']; rw [← constantCoeff_apply, map_sub, constantCoeff_apply, constantCoeff_apply,
      hc', sub_self]
  let z' : TruncatedWittVector p n K := mk p fun i ↦ y'.coeff i.succ
  have hvz' : verschiebung z' = y' := by
    ext j; exact Fin.cases (by rw [coeff_verschiebung_zero, hy'0])
      (fun i ↦ by rw [coeff_verschiebung_succ, coeff_mk]) j
  rw [← hvz', aswFrobMinusId_verschiebung] at hy'_wp
  rw [aswCokerMk_eq_zero_iff]; exact ⟨z', verschiebung_injective hy'_wp⟩

/-- Induced Frobenius endomorphism on `AswCoker p n K`. -/
@[expose] noncomputable def cokerFrobeniusEnd (K : Type*) [CommRing K] [CharP K p] :
    AswCoker p n K →+ AswCoker p n K :=
  QuotientAddGroup.map (aswFrobMinusId p n K).range (aswFrobMinusId p n K).range
    (frobeniusEnd (p := p) (n := n) (R := K)).toAddMonoidHom
    (by rintro _ ⟨x, rfl⟩; exact ⟨frobeniusEnd x, by simp [aswFrobMinusId_apply]⟩)

@[simp] theorem cokerFrobeniusEnd_mk (K : Type*) [CommRing K] [CharP K p]
    (x : TruncatedWittVector p n K) :
    cokerFrobeniusEnd p n K (aswCokerMk p n K x) = aswCokerMk p n K (frobeniusEnd x) := rfl

@[simp] theorem cokerFrobeniusEnd_eq_id (K : Type*) [CommRing K] [CharP K p] :
    cokerFrobeniusEnd p n K = AddMonoidHom.id _ := by
  ext q; obtain ⟨x, rfl⟩ := aswCokerMk_surjective p n K q
  rw [cokerFrobeniusEnd_mk, AddMonoidHom.id_apply, aswCokerMk_eq_iff]; exact ⟨x, rfl⟩

theorem cokerFrobeniusEnd_apply (K : Type*) [CommRing K] [CharP K p] (q : AswCoker p n K) :
    cokerFrobeniusEnd p n K q = q := by rw [cokerFrobeniusEnd_eq_id, AddMonoidHom.id_apply]

/-- Field base-change homomorphism on `AswCoker` induced by `f : K →+* L`. -/
@[expose] noncomputable def cokerMap {K L : Type*} [CommRing K] [CommRing L] [CharP K p]
    [CharP L p] (f : K →+* L) : AswCoker p n K →+ AswCoker p n L :=
  QuotientAddGroup.map (aswFrobMinusId p n K).range (aswFrobMinusId p n L).range
    (TruncatedWittVector.map f).toAddMonoidHom
    (by rintro _ ⟨x, rfl⟩; exact ⟨TruncatedWittVector.map f x, (map_aswFrobMinusId f x).symm⟩)

@[simp] theorem cokerMap_mk {K L : Type*} [CommRing K] [CommRing L] [CharP K p] [CharP L p]
    (f : K →+* L) (x : TruncatedWittVector p n K) :
    cokerMap p n f (aswCokerMk p n K x) = aswCokerMk p n L (TruncatedWittVector.map f x) := rfl

@[simp] theorem cokerMap_id (K : Type*) [CommRing K] [CharP K p] :
    cokerMap p n (RingHom.id K) = AddMonoidHom.id _ := by
  ext q; obtain ⟨x, rfl⟩ := aswCokerMk_surjective p n K q; simp [TruncatedWittVector.map_id]

theorem cokerMap_comp {K L M : Type*} [CommRing K] [CommRing L] [CommRing M]
    [CharP K p] [CharP L p] [CharP M p] (g : L →+* M) (f : K →+* L) :
    (cokerMap p n g).comp (cokerMap p n f) = cokerMap p n (g.comp f) := by
  ext q; obtain ⟨x, rfl⟩ := aswCokerMk_surjective p n K q
  rw [AddMonoidHom.comp_apply, cokerMap_mk, cokerMap_mk, cokerMap_mk, ← RingHom.comp_apply,
    TruncatedWittVector.map_comp]

end ExactnessAndCokernelMaps

/-! ### 2. Additive Hilbert 90 for Truncated Witt Vectors and Pontryagin Duality -/

section AdditiveHilbert90Witt

/-- Explicit additive Hilbert's Theorem 90 for finite Galois extensions `L / K`. -/
theorem finiteGalois_additiveHilbert90 {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] (c : Gal(L/K) → L)
    (hc : ∀ σ τ : Gal(L/K), c (σ * τ) = c σ + σ (c τ)) :
    ∃ y : L, ∀ σ : Gal(L/K), σ y - y = c σ := by
  obtain ⟨u, hu⟩ := Algebra.trace_surjective K L (1 : K)
  have hsum : ∑ τ : Gal(L/K), τ u = 1 := by rw [← trace_eq_sum_automorphisms, hu, map_one]
  let y : L := -∑ τ : Gal(L/K), c τ * τ u
  refine ⟨y, fun σ ↦ ?_⟩
  have h1 : σ y = -(∑ τ : Gal(L/K), c (σ * τ) * (σ * τ) u - ∑ τ : Gal(L/K), c σ * (σ * τ) u) := by
    simp only [y, map_neg, map_sum, ← Finset.sum_sub_distrib]; congr 1
    exact Finset.sum_congr rfl fun τ _ ↦ by rw [map_mul, AlgEquiv.mul_apply, hc σ τ]; ring
  have hr1 : ∑ τ : Gal(L/K), c (σ * τ) * (σ * τ) u = ∑ ρ : Gal(L/K), c ρ * ρ u :=
    Fintype.sum_equiv (Equiv.mulLeft σ) _ _ fun _ ↦ rfl
  have hr2 : ∑ τ : Gal(L/K), c σ * (σ * τ) u = c σ * ∑ ρ : Gal(L/K), ρ u := by
    rw [← Finset.mul_sum]
    exact congrArg (c σ * ·) (Fintype.sum_equiv (Equiv.mulLeft σ) _ _ fun _ ↦ rfl)
  rw [h1, hr1, hr2, hsum, mul_one]; dsimp only [y]; ring

/-- **Additive Hilbert's Theorem 90 for truncated Witt vectors**. -/
theorem finiteGalois_witt_H1_vanishing (p n : ℕ) [Fact p.Prime] {K L : Type*} [Field K] [Field L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    (c : Gal(L/K) → TruncatedWittVector p n L)
    (hc : ∀ σ τ : Gal(L/K), c (σ * τ) = c σ + TruncatedWittVector.map σ.toRingHom (c τ)) :
    ∃ y : TruncatedWittVector p n L,
      ∀ σ : Gal(L/K), TruncatedWittVector.map σ.toRingHom y - y = c σ := by
  induction n with
  | zero => exact ⟨0, fun _ ↦ Subsingleton.elim _ _⟩
  | succ n ih =>
    obtain ⟨y', hy'⟩ := ih (fun σ ↦ truncate (Nat.le_succ n) (c σ)) fun σ τ ↦ by
      rw [hc σ τ, map_add, map_truncate]
    obtain ⟨y₁, hy₁⟩ := truncate_surjective (p := p) (Nat.le_succ n) y'
    let c₁ : Gal(L/K) → TruncatedWittVector p (n + 1) L :=
      fun σ ↦ c σ - (TruncatedWittVector.map σ.toRingHom y₁ - y₁)
    have hc₁ (σ τ : Gal(L/K)) : c₁ (σ * τ) = c₁ σ + TruncatedWittVector.map σ.toRingHom (c₁ τ) := by
      dsimp only [c₁]; rw [hc σ τ, map_sub, map_sub, ← RingHom.comp_apply, map_comp,
        show σ.toRingHom.comp τ.toRingHom = (σ * τ).toRingHom from rfl]; abel
    let ι : L →+ TruncatedWittVector p (n + 1) L :=
      (verschiebungIterate n).comp lengthOneRingEquiv.symm.toAddMonoidHom
    have hι (r : L) : ι r = verschiebungIterate n (lengthOneRingEquiv.symm r) := rfl
    have hι_eq (σ : Gal(L/K)) (r : L) : TruncatedWittVector.map σ.toRingHom (ι r) = ι (σ r) := by
      rw [hι r, hι (σ r), map_verschiebungIterate]; apply congrArg (verschiebungIterate n); ext i
      rw [coeff_map, coeff_lengthOneRingEquiv_symm, coeff_lengthOneRingEquiv_symm]; rfl
    let d : Gal(L/K) → L := fun σ ↦ (c₁ σ).coeff (Fin.last n)
    have hd_ι (σ : Gal(L/K)) : ι (d σ) = c₁ σ := by
      have htr : truncate (Nat.le_succ n) (c₁ σ) = 0 := by
        dsimp only [c₁]; rw [map_sub, map_sub, ← map_truncate, hy₁, hy' σ, sub_self]
      obtain ⟨w, hw⟩ :=
        mem_ker_truncate_iff_exists_verschiebungIterate.mp (RingHom.mem_ker.mpr htr)
      have hwr : ι (w.coeff 0) = c₁ σ := by
        rw [hι (w.coeff 0), ← hw]; apply congrArg (verschiebungIterate n); ext i
        rw [Fin.eq_zero i, coeff_lengthOneRingEquiv_symm]
      have hdr : d σ = w.coeff 0 := by
        dsimp only [d]; rw [← hwr, hι (w.coeff 0), show Fin.last n = ⟨n + (0 : Fin 1),
          Nat.add_lt_add_left (0 : Fin 1).is_lt n⟩ from Fin.ext (by simp),
          coeff_verschiebungIterate_add n _ 0, coeff_lengthOneRingEquiv_symm]
      rw [hdr, hwr]
    obtain ⟨z, hz⟩ := finiteGalois_additiveHilbert90 d fun σ τ ↦
      ((verschiebungIterate_injective n).comp lengthOneRingEquiv.symm.injective) <| by
        change ι (d (σ * τ)) = ι (d σ + σ (d τ))
        rw [hd_ι (σ * τ), hc₁ σ τ, map_add, hd_ι σ, ← hι_eq σ (d τ), hd_ι τ]
    refine ⟨y₁ + ι z, fun σ ↦ ?_⟩
    rw [map_add, add_sub_add_comm, hι_eq, ← map_sub ι (σ z) z, hz σ, hd_ι σ]; dsimp only [c₁]; abel

end AdditiveHilbert90Witt

section ArtinSchreierWittPairing

private theorem map_aut_aswPrimeHom {p n : ℕ} [Fact p.Prime] {K L : Type*} [Field K] [Field L]
    [Algebra K L] [CharP L p] (σ : Gal(L/K)) (c : ZMod (p ^ n)) :
    TruncatedWittVector.map σ.toRingHom (aswPrimeHom p n L c) = aswPrimeHom p n L c :=
  map_aswPrimeHom p n σ.toRingHom c

private noncomputable def chosenWittRoot (p n : ℕ) [Fact p.Prime] (K Ω : Type*) [Field K]
    [Field Ω] [Algebra K Ω] [CharP Ω p] [IsSepClosed Ω]
    (a : TruncatedWittVector p n K) : TruncatedWittVector p n Ω :=
  (aswFrobMinusId_surjective_of_isSepClosed p n Ω <|
    TruncatedWittVector.map (algebraMap K Ω) a).choose

private theorem aswFrobMinusId_chosenWittRoot (p n : ℕ) [Fact p.Prime] (K Ω : Type*) [Field K]
    [Field Ω] [Algebra K Ω] [CharP Ω p] [IsSepClosed Ω]
    (a : TruncatedWittVector p n K) :
    aswFrobMinusId p n Ω (chosenWittRoot p n K Ω a) = TruncatedWittVector.map (algebraMap K Ω) a :=
  (aswFrobMinusId_surjective_of_isSepClosed p n Ω _).choose_spec

private theorem wittDisplacement_mem_range (p n : ℕ) [Fact p.Prime] (K Ω : Type*) [Field K]
    [Field Ω] [Algebra K Ω] [CharP Ω p] [IsSepClosed Ω]
    (a : TruncatedWittVector p n K) (σ : Gal(Ω/K)) :
    TruncatedWittVector.map σ.toRingHom (chosenWittRoot p n K Ω a) -
      chosenWittRoot p n K Ω a ∈ (aswPrimeHom p n Ω).toAddMonoidHom.range := by
  rw [← ker_aswFrobMinusId_eq_range_aswPrimeHom, AddMonoidHom.mem_ker, map_sub,
    ← map_aswFrobMinusId, aswFrobMinusId_chosenWittRoot, ← RingHom.comp_apply, map_comp,
    show σ.toRingHom.comp (algebraMap K Ω) = algebraMap K Ω from RingHom.ext σ.commutes, sub_self]

private noncomputable def wittDisplacement (p n : ℕ) [Fact p.Prime] (K Ω : Type*) [Field K]
    [Field Ω] [Algebra K Ω] [CharP Ω p] [IsSepClosed Ω]
    (a : TruncatedWittVector p n K) (σ : Gal(Ω/K)) : ZMod (p ^ n) :=
  (wittDisplacement_mem_range p n K Ω a σ).choose

private theorem aswPrimeHom_wittDisplacement (p n : ℕ) [Fact p.Prime] (K Ω : Type*) [Field K]
    [Field Ω] [Algebra K Ω] [CharP Ω p] [IsSepClosed Ω]
    (a : TruncatedWittVector p n K) (σ : Gal(Ω/K)) :
    aswPrimeHom p n Ω (wittDisplacement p n K Ω a σ) =
      TruncatedWittVector.map σ.toRingHom (chosenWittRoot p n K Ω a) - chosenWittRoot p n K Ω a :=
  (wittDisplacement_mem_range p n K Ω a σ).choose_spec

private theorem aswPrimeHom_eq_displacement_of_root {p n : ℕ} [Fact p.Prime] {K Ω : Type*}
    [Field K] [Field Ω] [Algebra K Ω] [CharP Ω p] [IsSepClosed Ω]
    {a : TruncatedWittVector p n K} {x : TruncatedWittVector p n Ω}
    (hx : aswFrobMinusId p n Ω x = TruncatedWittVector.map (algebraMap K Ω) a) (σ : Gal(Ω/K)) :
    aswPrimeHom p n Ω (wittDisplacement p n K Ω a σ) =
      TruncatedWittVector.map σ.toRingHom x - x := by
  have hdiff : x - chosenWittRoot p n K Ω a ∈ (aswFrobMinusId p n Ω).ker := by
    rw [AddMonoidHom.mem_ker, map_sub, hx, aswFrobMinusId_chosenWittRoot, sub_self]
  rw [ker_aswFrobMinusId_eq_range_aswPrimeHom] at hdiff; obtain ⟨c₀, hc₀⟩ := hdiff
  change aswPrimeHom p n Ω c₀ = x - chosenWittRoot p n K Ω a at hc₀
  rw [eq_add_of_sub_eq' hc₀.symm, map_add, map_aut_aswPrimeHom, add_sub_add_comm, sub_self,
    add_zero]; exact aswPrimeHom_wittDisplacement p n K Ω a σ

variable (p n : ℕ) [hp : Fact p.Prime] (K Ω : Type*) [Field K] [Field Ω] [Algebra K Ω]
  [CharP K p] [IsGalois K Ω] [IsSepClosed Ω]

/-- The unquotiented **Artin–Schreier–Witt Galois character map**. -/
noncomputable def artinSchreierWittMap :
    TruncatedWittVector p n K →+ Additive (Gal(Ω/K) →ₜ* Multiplicative (ZMod (p ^ n))) :=
  have := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  { toFun a := Additive.ofMul
      { toFun σ := Multiplicative.ofAdd (wittDisplacement p n K Ω a σ)
        map_one' := Multiplicative.toAdd.injective (aswPrimeHom_injective p n Ω <| by
          change aswPrimeHom p n Ω (wittDisplacement p n K Ω a 1) = aswPrimeHom p n Ω 0
          rw [aswPrimeHom_wittDisplacement, map_zero,
            show (1 : Gal(Ω/K)).toRingHom = RingHom.id Ω from rfl, map_id, RingHom.id_apply,
            sub_self])
        map_mul' σ τ := Multiplicative.toAdd.injective (aswPrimeHom_injective p n Ω <| by
          change aswPrimeHom p n Ω (wittDisplacement p n K Ω a (σ * τ)) =
            aswPrimeHom p n Ω (wittDisplacement p n K Ω a σ + wittDisplacement p n K Ω a τ)
          rw [map_add, aswPrimeHom_wittDisplacement, aswPrimeHom_wittDisplacement,
            aswPrimeHom_wittDisplacement]
          have hτ : TruncatedWittVector.map σ.toRingHom (TruncatedWittVector.map τ.toRingHom
              (chosenWittRoot p n K Ω a) - chosenWittRoot p n K Ω a) =
              TruncatedWittVector.map τ.toRingHom (chosenWittRoot p n K Ω a) -
                chosenWittRoot p n K Ω a := by
            rw [← aswPrimeHom_wittDisplacement, map_aut_aswPrimeHom, aswPrimeHom_wittDisplacement]
          rw [map_sub, ← RingHom.comp_apply, map_comp,
            show σ.toRingHom.comp τ.toRingHom = (σ * τ).toRingHom from rfl] at hτ
          linear_combination hτ)
        continuous_toFun := by
          classical
          let x := chosenWittRoot p n K Ω a
          refine (IsLocallyConstant.of_mul_eq_of_fixes (Finset.univ.image x.coeff)
            (fun r _ ↦ Algebra.IsIntegral.isIntegral r) fun σ u hu ↦ ?_).continuous
          have hu_eq : TruncatedWittVector.map u.toRingHom x = x := by
            ext i; rw [coeff_map]
            exact hu (x.coeff i) (Finset.mem_image_of_mem _ (Finset.mem_univ i))
          refine congrArg Multiplicative.ofAdd (aswPrimeHom_injective p n Ω ?_)
          rw [aswPrimeHom_wittDisplacement, aswPrimeHom_wittDisplacement,
            show (σ * u).toRingHom = σ.toRingHom.comp u.toRingHom from rfl,
            ← map_comp, RingHom.comp_apply, hu_eq] }
    map_zero' := Additive.toMul.injective <| ContinuousMonoidHom.ext fun σ ↦
      Multiplicative.toAdd.injective <| aswPrimeHom_injective p n Ω <| by
        change aswPrimeHom p n Ω (wittDisplacement p n K Ω 0 σ) = aswPrimeHom p n Ω 0
        rw [aswPrimeHom_eq_displacement_of_root (x := 0) (by simp) σ, map_zero, sub_self, map_zero]
    map_add' a b := Additive.toMul.injective <| ContinuousMonoidHom.ext fun σ ↦
      Multiplicative.toAdd.injective <| aswPrimeHom_injective p n Ω <| by
        have hab : aswFrobMinusId p n Ω (chosenWittRoot p n K Ω a + chosenWittRoot p n K Ω b) =
            TruncatedWittVector.map (algebraMap K Ω) (a + b) := by
          rw [map_add, map_add, aswFrobMinusId_chosenWittRoot, aswFrobMinusId_chosenWittRoot]
        change aswPrimeHom p n Ω (wittDisplacement p n K Ω (a + b) σ) =
          aswPrimeHom p n Ω (wittDisplacement p n K Ω a σ + wittDisplacement p n K Ω b σ)
        rw [map_add, aswPrimeHom_eq_displacement_of_root hab σ, aswPrimeHom_wittDisplacement,
          aswPrimeHom_wittDisplacement, map_add]; abel }

/-- **The canonical Artin–Schreier–Witt Galois pairing**
`AswCoker p n K →+ Additive (Gal(Ω/K) →ₜ* Multiplicative (ZMod (p ^ n)))`. -/
noncomputable def artinSchreierWittPairing :
    AswCoker p n K →+ Additive (Gal(Ω/K) →ₜ* Multiplicative (ZMod (p ^ n))) :=
  QuotientAddGroup.lift (aswFrobMinusId p n K).range (artinSchreierWittMap p n K Ω) (by
    have := charP_of_injective_algebraMap (algebraMap K Ω).injective p
    rintro _ ⟨b, rfl⟩; rw [AddMonoidHom.mem_ker]; apply Additive.toMul.injective; rw [toMul_zero]
    refine ContinuousMonoidHom.ext fun σ ↦
      Multiplicative.toAdd.injective (aswPrimeHom_injective p n Ω ?_)
    have hb : aswFrobMinusId p n Ω (TruncatedWittVector.map (algebraMap K Ω) b) =
        TruncatedWittVector.map (algebraMap K Ω) (aswFrobMinusId p n K b) :=
      (map_aswFrobMinusId (algebraMap K Ω) b).symm
    change aswPrimeHom p n Ω (wittDisplacement p n K Ω (aswFrobMinusId p n K b) σ) =
      aswPrimeHom p n Ω 0
    rw [aswPrimeHom_eq_displacement_of_root hb σ, map_zero, ← RingHom.comp_apply, map_comp,
      show σ.toRingHom.comp (algebraMap K Ω) = algebraMap K Ω from RingHom.ext σ.commutes,
      sub_self])

@[simp] theorem artinSchreierWittPairing_mk (a : TruncatedWittVector p n K) :
    artinSchreierWittPairing p n K Ω (aswCokerMk p n K a) = artinSchreierWittMap p n K Ω a := by
  unfold artinSchreierWittPairing; exact QuotientAddGroup.lift_mk (aswFrobMinusId p n K).range _ a

variable {p n K Ω}

theorem aswPrimeHom_artinSchreierWittPairing [CharP Ω p] {a : TruncatedWittVector p n K}
    {x : TruncatedWittVector p n Ω}
    (hx : aswFrobMinusId p n Ω x = TruncatedWittVector.map (algebraMap K Ω) a) (σ : Gal(Ω/K)) :
    aswPrimeHom p n Ω (Multiplicative.toAdd (Additive.toMul
          (artinSchreierWittPairing p n K Ω (aswCokerMk p n K a)) σ)) =
      TruncatedWittVector.map σ.toRingHom x - x := by
  rw [artinSchreierWittPairing_mk]; exact aswPrimeHom_eq_displacement_of_root hx σ

theorem eq_artinSchreierWittPairing_iff [CharP Ω p] {a : TruncatedWittVector p n K}
    {x : TruncatedWittVector p n Ω}
    (hx : aswFrobMinusId p n Ω x = TruncatedWittVector.map (algebraMap K Ω) a)
    (σ : Gal(Ω/K)) (c : ZMod (p ^ n)) :
    c = Multiplicative.toAdd (Additive.toMul
        (artinSchreierWittPairing p n K Ω (aswCokerMk p n K a)) σ) ↔
      aswPrimeHom p n Ω c = TruncatedWittVector.map σ.toRingHom x - x := by
  rw [← aswPrimeHom_artinSchreierWittPairing hx σ]; exact (aswPrimeHom_injective p n Ω).eq_iff.symm

variable (p n K Ω)

theorem artinSchreierWittPairing_injective :
    Function.Injective (artinSchreierWittPairing p n K Ω) := by
  have := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  rw [injective_iff_map_eq_zero]; intro q hq
  obtain ⟨a, rfl⟩ := aswCokerMk_surjective p n K q; rw [aswCokerMk_eq_zero_iff]
  let x := chosenWittRoot p n K Ω a
  have h1 : Additive.toMul (artinSchreierWittPairing p n K Ω (aswCokerMk p n K a)) = 1 := by
    simpa [toMul_zero] using congrArg Additive.toMul hq
  have hmem : ∀ i : Fin n, ∃ y_i : K, algebraMap K Ω y_i = x.coeff i := fun i ↦
    (InfiniteGalois.mem_range_algebraMap_iff_fixed (x.coeff i)).mpr fun σ ↦ by
      have hp0 := aswPrimeHom_artinSchreierWittPairing (x := x)
        (aswFrobMinusId_chosenWittRoot p n K Ω a) σ
      have hσ1 : Additive.toMul (artinSchreierWittPairing p n K Ω (aswCokerMk p n K a)) σ = 1 :=
        DFunLike.congr_fun h1 σ
      rw [hσ1, toAdd_one, map_zero, eq_comm, sub_eq_zero] at hp0
      simpa [coeff_map] using congrArg (coeff i) hp0
  refine ⟨mk p fun i ↦ (hmem i).choose,
    map_injective (algebraMap K Ω) (algebraMap K Ω).injective ?_⟩
  rw [← aswFrobMinusId_apply, map_aswFrobMinusId,
    show TruncatedWittVector.map (algebraMap K Ω) (mk p fun i ↦ (hmem i).choose) = x from
      TruncatedWittVector.ext fun i ↦ by rw [coeff_map, coeff_mk]; exact (hmem i).choose_spec,
    aswFrobMinusId_chosenWittRoot]

theorem artinSchreierWittPairing_surjective :
    Function.Surjective (artinSchreierWittPairing p n K Ω) := by
  intro ψ_add; let ψ : Gal(Ω/K) →ₜ* Multiplicative (ZMod (p ^ n)) := Additive.toMul ψ_add
  let H : ClosedSubgroup Gal(Ω/K) := ⟨_, ψ.isClosed_ker⟩
  let L : IntermediateField K Ω := IntermediateField.fixedField H.1
  have hfix : L.fixingSubgroup = H.1 := InfiniteGalois.fixingSubgroup_fixedField H
  have hfd : FiniteDimensional K L := by
    rw [← InfiniteGalois.isOpen_iff_finite, hfix]
    exact (isOpen_discrete {1}).preimage ψ.continuous
  have hgal : IsGalois K L := by
    rw [← InfiniteGalois.normal_iff_isGalois, hfix]; exact MonoidHom.normal_ker _
  let ψ_L : Gal(L/K) →* Multiplicative (ZMod (p ^ n)) :=
    (QuotientGroup.lift H.1 (ψ : Gal(Ω/K) →* Multiplicative (ZMod (p ^ n))) le_rfl).comp
      (InfiniteGalois.normalAutEquivQuotient H).symm.toMonoidHom
  have hψ_L (σ : Gal(Ω/K)) : ψ_L (AlgEquiv.restrictNormalHom L σ) = ψ σ := by
    simp only [ψ_L, MonoidHom.comp_apply, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass]
    rw [← InfiniteGalois.normalAutEquivQuotient_apply H σ, MulEquiv.symm_apply_apply]; rfl
  have := charP_of_injective_algebraMap (algebraMap K L).injective p
  let c : Gal(L/K) → TruncatedWittVector p n L :=
    fun τ ↦ aswPrimeHom p n L (Multiplicative.toAdd (ψ_L τ))
  obtain ⟨x_L, hx_L⟩ := finiteGalois_witt_H1_vanishing p n c fun τ₁ τ₂ ↦ by
    simp only [c, map_mul, toAdd_mul, map_add, map_aut_aswPrimeHom]
  let a_L : TruncatedWittVector p n L := aswFrobMinusId p n L x_L
  have ha_mem : ∀ i : Fin n, ∃ a_i : K, algebraMap K L a_i = a_L.coeff i := fun i ↦
    (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr fun τ ↦ by
      have hwp : TruncatedWittVector.map τ.toRingHom a_L = a_L := by
        rw [← sub_eq_zero]; simp only [a_L, map_aswFrobMinusId, ← map_sub, hx_L τ, c,
          ← AddMonoidHom.mem_ker, ker_aswFrobMinusId_eq_range_aswPrimeHom]
        exact ⟨Multiplicative.toAdd (ψ_L τ), rfl⟩
      simpa [coeff_map] using congrArg (coeff i) hwp
  let a : TruncatedWittVector p n K := mk p fun i ↦ (ha_mem i).choose
  have ha_map : TruncatedWittVector.map (algebraMap K L) a = a_L :=
    TruncatedWittVector.ext fun i ↦ by rw [coeff_map, coeff_mk]; exact (ha_mem i).choose_spec
  let x : TruncatedWittVector p n Ω := TruncatedWittVector.map L.val.toRingHom x_L
  have := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  have hx_wp : aswFrobMinusId p n Ω x = TruncatedWittVector.map (algebraMap K Ω) a := by
    dsimp only [x]; rw [← map_aswFrobMinusId, show aswFrobMinusId p n L x_L = a_L from rfl,
      ← ha_map, ← RingHom.comp_apply, map_comp]; rfl
  refine ⟨aswCokerMk p n K a, Additive.toMul.injective ?_⟩
  refine ContinuousMonoidHom.ext fun σ ↦
    Multiplicative.toAdd.injective (aswPrimeHom_injective p n Ω ?_)
  rw [aswPrimeHom_artinSchreierWittPairing hx_wp σ]
  have hcomm : σ.toRingHom.comp L.val.toRingHom =
      L.val.toRingHom.comp (AlgEquiv.restrictNormalHom L σ).toRingHom :=
    RingHom.ext fun ⟨r, hr⟩ ↦ (AlgEquiv.restrictNormal_commutes σ L ⟨r, hr⟩).symm
  dsimp only [x]; rw [← RingHom.comp_apply, map_comp, hcomm, ← map_comp, RingHom.comp_apply,
    ← map_sub, hx_L]; dsimp only [c]; rw [map_aswPrimeHom, hψ_L σ]

/-- The Artin–Schreier–Witt Galois pairing is bijective. -/
theorem artinSchreierWittPairing_bijective :
    Function.Bijective (artinSchreierWittPairing p n K Ω) :=
  ⟨artinSchreierWittPairing_injective p n K Ω, artinSchreierWittPairing_surjective p n K Ω⟩

/-- Additive Pontryagin duality isomorphism
`AswCoker p n K ≃+ Additive (Gal(Ω/K) →ₜ* Multiplicative (ZMod (p ^ n)))`. -/
noncomputable def artinSchreierWittGaloisDualEquiv :
    AswCoker p n K ≃+ Additive (Gal(Ω/K) →ₜ* Multiplicative (ZMod (p ^ n))) :=
  AddEquiv.ofBijective (artinSchreierWittPairing p n K Ω)
    (artinSchreierWittPairing_bijective p n K Ω)

/-- Multiplicative Pontryagin duality isomorphism
`Multiplicative (AswCoker p n K) ≃* (Gal(Ω/K) →ₜ* Multiplicative (ZMod (p ^ n)))`. -/
noncomputable def artinSchreierWittDualMulEquiv :
    Multiplicative (AswCoker p n K) ≃* (Gal(Ω/K) →ₜ* Multiplicative (ZMod (p ^ n))) :=
  (artinSchreierWittGaloisDualEquiv p n K Ω).toMultiplicative

@[simp] theorem artinSchreierWittGaloisDualEquiv_apply (q : AswCoker p n K) :
    artinSchreierWittGaloisDualEquiv p n K Ω q = artinSchreierWittPairing p n K Ω q := by
  unfold artinSchreierWittGaloisDualEquiv; exact AddEquiv.ofBijective_apply _ _ q

/-- Canonical quotient homomorphism from `Gal(Ω/K)` onto its maximal abelian pro-`p` quotient. -/
noncomputable def maximalAbelianProPQuotientMk :
    Gal(Ω/K) →ₜ* TauCeti.maximalProPQuotient p (TopologicalAbelianization Gal(Ω/K)) :=
  { toMonoidHom := (TauCeti.maximalProPQuotient.mk p _).comp
      (QuotientGroup.mk' (commutator Gal(Ω/K)).topologicalClosure)
    continuous_toFun :=
      (TauCeti.maximalProPQuotient.continuous_mk p (TopologicalAbelianization Gal(Ω/K))).comp
        QuotientGroup.continuous_mk }

omit [CharP K p] [IsGalois K Ω] [IsSepClosed Ω] in
/-- Every continuous homomorphism `Gal(Ω/K) →ₜ* Multiplicative (ZMod (p ^ n))` factors uniquely
through `maximalAbelianProPQuotientMk p K Ω`. -/
theorem existsUnique_factor_maximalAbelianProPQuotient
    (ψ : Gal(Ω/K) →ₜ* Multiplicative (ZMod (p ^ n))) :
    ∃! psiBar : TauCeti.maximalProPQuotient p (TopologicalAbelianization Gal(Ω/K)) →ₜ*
        Multiplicative (ZMod (p ^ n)), psiBar.comp (maximalAbelianProPQuotientMk p K Ω) = ψ := by
  have hcomm_ker : (commutator Gal(Ω/K)).topologicalClosure ≤
      (ψ : Gal(Ω/K) →* Multiplicative (ZMod (p ^ n))).ker :=
    Subgroup.topologicalClosure_minimal _
      (Group.Abelianization.commutator_le_ker _) (IsClosed.preimage ψ.continuous isClosed_singleton)
  let ψ_ab := ContinuousMonoidHom.quotientLift ψ (commutator Gal(Ω/K)).topologicalClosure hcomm_ker
  have hproP : TauCeti.IsProP p (Multiplicative (ZMod (p ^ n))) :=
    TauCeti.isProP_multiplicative_zmod_pow p n
  let psiBar : TauCeti.maximalProPQuotient p (TopologicalAbelianization Gal(Ω/K)) →ₜ*
      Multiplicative (ZMod (p ^ n)) :=
    ⟨TauCeti.maximalProPQuotient.lift hproP ψ_ab.toMonoidHom ψ_ab.continuous,
      TauCeti.maximalProPQuotient.continuous_lift hproP ψ_ab.toMonoidHom ψ_ab.continuous⟩
  have hcomp : psiBar.comp (maximalAbelianProPQuotientMk p K Ω) = ψ := by
    ext σ; exact (TauCeti.maximalProPQuotient.lift_mk hproP ψ_ab.toMonoidHom
      ψ_ab.continuous _).trans (ContinuousMonoidHom.quotientLift_mk ψ _ hcomm_ker σ)
  refine ⟨psiBar, hcomp, fun g hg ↦ ?_⟩
  ext y; obtain ⟨z, rfl⟩ := TauCeti.maximalProPQuotient.mk_surjective p _ y
  obtain ⟨σ, rfl⟩ := QuotientGroup.mk_surjective z; exact DFunLike.congr_fun (hg.trans hcomp.symm) σ

variable {p n K Ω}

@[simp] theorem artinSchreierWittPairing_cokerTruncate {m : ℕ} (hm : m ≤ n)
    (q : AswCoker p n K) (σ : Gal(Ω/K)) :
    Multiplicative.toAdd (Additive.toMul
        (artinSchreierWittPairing p m K Ω (cokerTruncate K hm q)) σ) =
      ZMod.castHom (pow_dvd_pow p hm) (ZMod (p ^ m))
        (Multiplicative.toAdd (Additive.toMul (artinSchreierWittPairing p n K Ω q) σ)) := by
  obtain ⟨a, rfl⟩ := aswCokerMk_surjective p n K q
  have := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  let x := chosenWittRoot p n K Ω a
  have htr : aswFrobMinusId p m Ω (truncate hm x) =
      TruncatedWittVector.map (algebraMap K Ω) (truncate hm a) := by
    rw [← truncate_aswFrobMinusId hm x, aswFrobMinusId_chosenWittRoot, map_truncate]
  apply aswPrimeHom_injective p m Ω
  rw [cokerTruncate_mk, aswPrimeHom_artinSchreierWittPairing htr σ, ← truncate_aswPrimeHom p n hm,
    aswPrimeHom_artinSchreierWittPairing (x := x) (aswFrobMinusId_chosenWittRoot p n K Ω a) σ,
    map_sub, map_truncate]

@[simp] theorem artinSchreierWittPairing_cokerVerschiebung (q : AswCoker p n K) (σ : Gal(Ω/K)) :
    Multiplicative.toAdd (Additive.toMul
        (artinSchreierWittPairing p (n + 1) K Ω (cokerVerschiebung p n K q)) σ) =
      zmodPowMulP p n
        (Multiplicative.toAdd (Additive.toMul (artinSchreierWittPairing p n K Ω q) σ)) := by
  obtain ⟨a, rfl⟩ := aswCokerMk_surjective p n K q
  have := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  let x := chosenWittRoot p n K Ω a
  have hv : aswFrobMinusId p (n + 1) Ω (verschiebung x) =
      TruncatedWittVector.map (algebraMap K Ω) (verschiebung a) := by
    rw [aswFrobMinusId_verschiebung, aswFrobMinusId_chosenWittRoot, map_verschiebung]
  apply aswPrimeHom_injective p (n + 1) Ω
  rw [cokerVerschiebung_mk, aswPrimeHom_artinSchreierWittPairing hv σ,
    ← verschiebung_aswPrimeHom p n,
    aswPrimeHom_artinSchreierWittPairing (x := x) (aswFrobMinusId_chosenWittRoot p n K Ω a) σ,
    map_sub, map_verschiebung]

theorem artinSchreierWittPairing_cokerFrobeniusEnd (q : AswCoker p n K) :
    artinSchreierWittPairing p n K Ω (cokerFrobeniusEnd p n K q) =
      artinSchreierWittPairing p n K Ω q := by rw [cokerFrobeniusEnd_apply]

theorem artinSchreierWittPairing_cokerMap_restrictScalars (L : IntermediateField K Ω)
    (q : AswCoker p n K) (σ : Gal(Ω/L)) :
    have := charP_of_injective_algebraMap (algebraMap K L).injective p
    Additive.toMul (artinSchreierWittPairing p n L Ω (cokerMap p n (algebraMap K L) q)) σ =
      Additive.toMul (artinSchreierWittPairing p n K Ω q) (σ.restrictScalars K) := by
  have := charP_of_injective_algebraMap (algebraMap K L).injective p
  obtain ⟨a, rfl⟩ := aswCokerMk_surjective p n K q; apply Multiplicative.toAdd.injective
  have := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  apply aswPrimeHom_injective p n Ω; let x := chosenWittRoot p n K Ω a
  have hxL : aswFrobMinusId p n Ω x =
      TruncatedWittVector.map (algebraMap L Ω) (TruncatedWittVector.map (algebraMap K L) a) := by
    rw [← RingHom.comp_apply, map_comp, ← IsScalarTower.algebraMap_eq K L Ω]
    exact aswFrobMinusId_chosenWittRoot p n K Ω a
  rw [cokerMap_mk, aswPrimeHom_artinSchreierWittPairing hxL σ,
    aswPrimeHom_artinSchreierWittPairing (x := x) (aswFrobMinusId_chosenWittRoot p n K Ω a)
      (σ.restrictScalars K)]; rfl

variable (p n K Ω)

/-- **Artin–Schreier–Witt cyclic `p^n` Galois pairing theorem**. -/
theorem artinSchreierWitt_cyclicPn_galoisPairing :
    Function.Bijective (artinSchreierWittPairing p n K Ω) ∧
      Nonempty (AswCoker p n K ≃+ Additive (Gal(Ω/K) →ₜ* Multiplicative (ZMod (p ^ n)))) ∧
      Nonempty (Multiplicative (AswCoker p n K) ≃*
        (Gal(Ω/K) →ₜ* Multiplicative (ZMod (p ^ n)))) ∧
      (∀ ψ : Gal(Ω/K) →ₜ* Multiplicative (ZMod (p ^ n)),
        ∃! psiBar : TauCeti.maximalProPQuotient p (TopologicalAbelianization Gal(Ω/K)) →ₜ*
            Multiplicative (ZMod (p ^ n)),
          psiBar.comp (maximalAbelianProPQuotientMk p K Ω) = ψ) ∧
      (∀ (m : ℕ) (hm : m ≤ n) (q : AswCoker p n K) (σ : Gal(Ω/K)),
        Multiplicative.toAdd (Additive.toMul
          (artinSchreierWittPairing p m K Ω (cokerTruncate K hm q)) σ) =
          ZMod.castHom (pow_dvd_pow p hm) (ZMod (p ^ m))
            (Multiplicative.toAdd (Additive.toMul (artinSchreierWittPairing p n K Ω q) σ))) ∧
      (∀ (q : AswCoker p n K) (σ : Gal(Ω/K)),
        Multiplicative.toAdd (Additive.toMul
          (artinSchreierWittPairing p (n + 1) K Ω (cokerVerschiebung p n K q)) σ) =
          zmodPowMulP p n
            (Multiplicative.toAdd (Additive.toMul (artinSchreierWittPairing p n K Ω q) σ))) ∧
      (∀ q : AswCoker p n K,
        artinSchreierWittPairing p n K Ω (cokerFrobeniusEnd p n K q) =
          artinSchreierWittPairing p n K Ω q) ∧
      (∀ (L : IntermediateField K Ω) (q : AswCoker p n K) (σ : Gal(Ω/L)),
        have := charP_of_injective_algebraMap (algebraMap K L).injective p
        Additive.toMul (artinSchreierWittPairing p n L Ω (cokerMap p n (algebraMap K L) q)) σ =
          Additive.toMul (artinSchreierWittPairing p n K Ω q) (σ.restrictScalars K)) :=
  ⟨artinSchreierWittPairing_bijective p n K Ω, ⟨artinSchreierWittGaloisDualEquiv p n K Ω⟩,
    ⟨artinSchreierWittDualMulEquiv p n K Ω⟩, existsUnique_factor_maximalAbelianProPQuotient p n K Ω,
    fun _ hm q σ ↦ artinSchreierWittPairing_cokerTruncate hm q σ,
    fun q σ ↦ artinSchreierWittPairing_cokerVerschiebung q σ,
    fun q ↦ artinSchreierWittPairing_cokerFrobeniusEnd q,
    fun L q σ ↦ artinSchreierWittPairing_cokerMap_restrictScalars L q σ⟩

end ArtinSchreierWittPairing

/-! ### 3. Cyclic `p^n`-Towers and Finite Abelian `p^n`-Exponent Galois Correspondence -/

section TowerAndSubfieldCorrespondence

variable (p n : ℕ) [hp : Fact p.Prime] (K Ω : Type*) [Field K] [Field Ω] [Algebra K Ω]
  [CharP K p] [IsGalois K Ω] [IsSepClosed Ω]

/-- The continuous character `Gal(Ω/K) →ₜ* Multiplicative (ZMod (p ^ n))`
associated to `q : AswCoker p n K`. -/
@[expose] noncomputable def artinSchreierWittChar (q : AswCoker p n K) :
    Gal(Ω/K) →ₜ* Multiplicative (ZMod (p ^ n)) :=
  Additive.toMul (artinSchreierWittPairing p n K Ω q)

@[simp] theorem artinSchreierWittChar_apply (q : AswCoker p n K) (σ : Gal(Ω/K)) :
    artinSchreierWittChar p n K Ω q σ = Additive.toMul (artinSchreierWittPairing p n K Ω q) σ := rfl

/-- Cyclic Artin–Schreier–Witt field extension `K_q ⊆ Ω` associated to `q : AswCoker p n K`. -/
@[expose] noncomputable def wittField (q : AswCoker p n K) : IntermediateField K Ω :=
  IntermediateField.fixedField
    (artinSchreierWittChar p n K Ω q : Gal(Ω/K) →* Multiplicative (ZMod (p ^ n))).ker

variable {p n K Ω}

omit [IsGalois K Ω] [IsSepClosed Ω] in
private theorem ker_restrictNormalHom (E : IntermediateField K Ω) [Normal K E] :
    (AlgEquiv.restrictNormalHom E : Gal(Ω/K) →* Gal(E/K)).ker = E.fixingSubgroup := by
  ext σ; simp only [MonoidHom.mem_ker, AlgEquiv.ext_iff, IntermediateField.mem_fixingSubgroup_iff]
  exact ⟨fun h y hy ↦ by
      simpa [AlgEquiv.restrictNormalHom_apply] using congrArg Subtype.val (h ⟨y, hy⟩),
    fun h ⟨y, hy⟩ ↦ Subtype.ext (by simpa [AlgEquiv.restrictNormalHom_apply] using h y hy)⟩

omit [IsGalois K Ω] [IsSepClosed Ω] in
private noncomputable def intermediateAutEquivQuotient (E : IntermediateField K Ω) [Normal K E]
    [E.fixingSubgroup.Normal] : Gal(Ω/K) ⧸ E.fixingSubgroup ≃* Gal(E/K) :=
  (QuotientGroup.quotientMulEquivOfEq (ker_restrictNormalHom E).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective (AlgEquiv.restrictNormalHom E)
      (AlgEquiv.restrictNormalHom_surjective (K₁ := E) Ω))

omit [IsSepClosed Ω] in
private theorem intermediateAutEquivQuotient_symm_restrict (E : IntermediateField K Ω) [Normal K E]
    [E.fixingSubgroup.Normal] (σ : Gal(Ω/K)) :
    (intermediateAutEquivQuotient E).symm (AlgEquiv.restrictNormalHom E σ) =
      (σ : Gal(Ω/K) ⧸ E.fixingSubgroup) := by
  apply (intermediateAutEquivQuotient E).injective; rw [MulEquiv.apply_symm_apply]
  change (QuotientGroup.quotientKerEquivOfSurjective (AlgEquiv.restrictNormalHom E)
    (AlgEquiv.restrictNormalHom_surjective (K₁ := E) Ω))
    (QuotientGroup.quotientMulEquivOfEq (ker_restrictNormalHom E).symm (QuotientGroup.mk σ)) = _
  rw [QuotientGroup.quotientMulEquivOfEq_mk]; rfl

theorem wittField_fixingSubgroup (q : AswCoker p n K) :
    (wittField p n K Ω q).fixingSubgroup =
      (artinSchreierWittChar p n K Ω q : Gal(Ω/K) →* Multiplicative (ZMod (p ^ n))).ker :=
  InfiniteGalois.fixingSubgroup_fixedField
    ⟨_, (artinSchreierWittChar p n K Ω q).isClosed_ker⟩

theorem wittField_finiteDimensional (q : AswCoker p n K) :
    FiniteDimensional K (wittField p n K Ω q) := by
  rw [← InfiniteGalois.isOpen_iff_finite, wittField_fixingSubgroup (p := p) (K := K) (Ω := Ω)]
  exact (isOpen_discrete {1}).preimage (artinSchreierWittChar p n K Ω q).continuous

theorem wittField_isGalois (q : AswCoker p n K) : IsGalois K (wittField p n K Ω q) := by
  rw [← InfiniteGalois.normal_iff_isGalois, wittField_fixingSubgroup (p := p) (K := K) (Ω := Ω)]
  exact MonoidHom.normal_ker _

theorem wittField_isCyclic (q : AswCoker p n K) : IsCyclic Gal(wittField p n K Ω q / K) := by
  have := wittField_finiteDimensional (p := p) (n := n) (K := K) (Ω := Ω) q
  have := wittField_isGalois (p := p) (n := n) (K := K) (Ω := Ω) q
  have : (wittField p n K Ω q).fixingSubgroup.Normal :=
    (InfiniteGalois.normal_iff_isGalois _).mpr inferInstance
  let ψ := (artinSchreierWittChar p n K Ω q : Gal(Ω/K) →* Multiplicative (ZMod (p ^ n)))
  let g := (intermediateAutEquivQuotient (wittField p n K Ω q)).symm.trans
    (QuotientGroup.quotientMulEquivOfEq (wittField_fixingSubgroup (p := p) (K := K) (Ω := Ω) q))
  have : IsCyclic (Multiplicative (ZMod (p ^ n))) :=
    isCyclic_multiplicative_iff.mpr (ZMod.instIsAddCyclic (p ^ n))
  exact isCyclic_of_injective ((QuotientGroup.kerLift ψ).comp g.toMonoidHom)
    ((QuotientGroup.kerLift_injective ψ).comp g.injective)

/-- Explicit coordinate generation `wittField (aswCokerMk a) = K(x₀, …, x_{n-1})`. -/
theorem wittField_eq_adjoin [CharP Ω p] (a : TruncatedWittVector p n K)
    {x : TruncatedWittVector p n Ω}
    (hx : aswFrobMinusId p n Ω x = TruncatedWittVector.map (algebraMap K Ω) a) :
    wittField p n K Ω (aswCokerMk p n K a) = IntermediateField.adjoin K (Set.range x.coeff) := by
  rw [← InfiniteGalois.fixedField_fixingSubgroup (wittField p n K Ω (aswCokerMk p n K a)),
    ← InfiniteGalois.fixedField_fixingSubgroup (IntermediateField.adjoin K (Set.range x.coeff))]
  congr 1; ext σ
  rw [wittField_fixingSubgroup (p := p) (K := K) (Ω := Ω), MonoidHom.mem_ker,
    IntermediateField.mem_fixingSubgroup_iff]
  change Additive.toMul (artinSchreierWittPairing p n K Ω (aswCokerMk p n K a)) σ = 1 ↔ _
  have hiff : (∀ y ∈ IntermediateField.adjoin K (Set.range x.coeff), σ y = y) ↔
      ∀ i : Fin n, σ (x.coeff i) = x.coeff i :=
    ⟨fun h i ↦ h _ (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩), fun hi y hy ↦
      (IntermediateField.mem_fixedField_zpowers_iff σ y).mp <| IntermediateField.adjoin_le_iff.mpr
        (by rintro _ ⟨i, rfl⟩; exact (IntermediateField.mem_fixedField_zpowers_iff σ _).mpr (hi i))
        hy⟩
  rw [hiff]; constructor
  · intro h1 i; have hp0 := aswPrimeHom_artinSchreierWittPairing hx σ
    rw [h1, toAdd_one, map_zero, eq_comm, sub_eq_zero] at hp0
    simpa [coeff_map] using congrArg (coeff i) hp0
  · intro hi; apply Multiplicative.toAdd.injective; apply aswPrimeHom_injective p n Ω
    rw [aswPrimeHom_artinSchreierWittPairing hx σ, toAdd_one, map_zero, sub_eq_zero]
    ext i; rw [coeff_map]; exact hi i

variable (p K Ω)

/-- The `m`-th truncation subfield `K(x₀, …, x_{m-1})` of `a : W_n(K)`. -/
@[expose] noncomputable def wittTowerField {n : ℕ} (a : TruncatedWittVector p n K)
    (m : ℕ) (hm : m ≤ n) : IntermediateField K Ω :=
  wittField p m K Ω (aswCokerMk p m K (truncate hm a))

variable {p K Ω}

theorem wittTowerField_mono {n m₁ m₂ : ℕ} (a : TruncatedWittVector p n K)
    (hm₁ : m₁ ≤ m₂) (hm₂ : m₂ ≤ n) :
    wittTowerField p K Ω a m₁ (hm₁.trans hm₂) ≤ wittTowerField p K Ω a m₂ hm₂ := by
  refine IntermediateField.fixedField_antitone fun σ hσ ↦ ?_
  rw [MonoidHom.mem_ker] at hσ ⊢
  change Additive.toMul (artinSchreierWittPairing p m₁ K Ω
      (aswCokerMk p m₁ K (truncate (hm₁.trans hm₂) a))) σ = 1
  change Additive.toMul (artinSchreierWittPairing p m₂ K Ω
      (aswCokerMk p m₂ K (truncate hm₂ a))) σ = 1 at hσ
  apply Multiplicative.toAdd.injective
  have htr : aswCokerMk p m₁ K (truncate (hm₁.trans hm₂) a) =
      cokerTruncate K hm₁ (aswCokerMk p m₂ K (truncate hm₂ a)) := by
    rw [cokerTruncate_mk, truncate_truncate]
  rw [htr, artinSchreierWittPairing_cokerTruncate hm₁, hσ, toAdd_one, map_zero, toAdd_one]

theorem wittTowerField_zero {n : ℕ} (a : TruncatedWittVector p n K) :
    wittTowerField p K Ω a 0 (Nat.zero_le n) = ⊥ := by
  rw [← InfiniteGalois.fixedField_fixingSubgroup (⊥ : IntermediateField K Ω), wittTowerField,
    wittField]
  congr 1; ext σ
  have : Subsingleton (Multiplicative (ZMod (p ^ 0))) := by rw [pow_zero]; infer_instance
  rw [MonoidHom.mem_ker, IntermediateField.mem_fixingSubgroup_iff]
  exact ⟨fun _ y hy ↦ by obtain ⟨c, rfl⟩ := IntermediateField.mem_bot.mp hy; exact σ.commutes c,
    fun _ ↦ Subsingleton.elim _ 1⟩

/-- The degree `[K_q : K]` of a cyclic Artin–Schreier–Witt extension equals `addOrderOf q`. -/
theorem finrank_wittField_eq_addOrderOf (q : AswCoker p n K) :
    Module.finrank K (wittField p n K Ω q) = addOrderOf q := by
  have := wittField_finiteDimensional (p := p) (n := n) (K := K) (Ω := Ω) q
  have := wittField_isGalois (p := p) (n := n) (K := K) (Ω := Ω) q
  have : (wittField p n K Ω q).fixingSubgroup.Normal :=
    (InfiniteGalois.normal_iff_isGalois _).mpr inferInstance
  rw [← IsGalois.card_aut_eq_finrank K (wittField p n K Ω q)]
  let ψ := (artinSchreierWittChar p n K Ω q : Gal(Ω/K) →* Multiplicative (ZMod (p ^ n)))
  let e : Gal(wittField p n K Ω q / K) ≃* ψ.range :=
    (intermediateAutEquivQuotient (wittField p n K Ω q)).symm.trans
      ((QuotientGroup.quotientMulEquivOfEq (wittField_fixingSubgroup (p := p) (K := K) (Ω :=
        Ω) q)).trans (QuotientGroup.quotientKerEquivRange ψ))
  rw [Nat.card_congr e.toEquiv]
  have : Finite ψ.range := have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.out.ne_zero⟩; Subtype.finite
  have hcyc : IsCyclic ψ.range := isCyclic_of_injective ψ.range.subtype <| by
    have : IsCyclic (Multiplicative (ZMod (p ^ n))) :=
      isCyclic_multiplicative_iff.mpr (ZMod.instIsAddCyclic (p ^ n))
    exact ψ.range.subtype_injective
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := ψ.range)
  have htop : Subgroup.zpowers g = ⊤ := eq_top_iff.mpr fun x _ ↦ hg x
  have hcard : Nat.card ψ.range = orderOf g := by rw [← Nat.card_zpowers g, htop, Subgroup.card_top]
  have hdvd (k : ℕ) : addOrderOf q ∣ k ↔ Nat.card ψ.range ∣ k := by
    rw [addOrderOf_dvd_iff_nsmul_eq_zero, hcard, orderOf_dvd_iff_pow_eq_one,
      show k • q = 0 ↔ k • artinSchreierWittPairing p n K Ω q = 0 from by
        rw [← map_nsmul]; exact ⟨fun h ↦ by rw [h, map_zero],
          fun h ↦ artinSchreierWittPairing_injective p n K Ω (by rw [h, map_zero])⟩]
    refine ⟨fun hkq ↦ ?_, fun hgk ↦ Additive.toMul.injective ?_⟩
    · have h1' : (artinSchreierWittChar p n K Ω q) ^ k = 1 := by
        simpa [artinSchreierWittChar, toMul_nsmul, toMul_zero] using congrArg Additive.toMul hkq
      obtain ⟨σ, hσ⟩ := g.2; apply Subtype.ext; rw [Subgroup.coe_pow, Subgroup.coe_one, ← hσ]
      simpa [ψ] using DFunLike.congr_fun h1' σ
    · rw [toMul_nsmul, toMul_zero]; refine ContinuousMonoidHom.ext fun σ ↦ ?_
      obtain ⟨m, hm⟩ := hg ⟨ψ σ, σ, rfl⟩
      have hm' : (g.1 : Multiplicative (ZMod (p ^ n))) ^ m = ψ σ := congrArg Subtype.val hm
      simpa [ψ] using show ψ σ ^ k = 1 by
        rw [← hm', ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast,
          ← Subgroup.coe_pow, congrArg Subtype.val hgk, Subgroup.coe_one, one_zpow]
  exact Nat.dvd_antisymm ((hdvd _).mp dvd_rfl) ((hdvd _).mpr dvd_rfl)

theorem nsmul_p_eq_cokerVerschiebung_cokerTruncate (k : ℕ) (q : AswCoker p (k + 1) K) :
    p • q = cokerVerschiebung p k K (cokerTruncate K (Nat.le_succ k) q) := by
  obtain ⟨a, rfl⟩ := aswCokerMk_surjective p (k + 1) K q
  obtain ⟨X, hX⟩ := WittVector.truncate_surjective (p := p) (R := K) (k + 1) a
  have hv := congrArg (WittVector.truncate (k + 1)) (WittVector.verschiebung_frobenius X)
  rw [← verschiebung_wittVector_truncate, map_mul, map_natCast, hX,
    ← truncate_wittVector_truncate (Nat.le_succ k) (WittVector.frobenius X),
    ← frobeniusEnd_wittVector_truncate, truncate_frobeniusEnd, hX] at hv
  rw [← cokerFrobeniusEnd_apply p k K (cokerTruncate K (Nat.le_succ k) (aswCokerMk p (k + 1) K a)),
    ← map_nsmul, nsmul_eq_mul, mul_comm, cokerTruncate_mk, cokerFrobeniusEnd_mk,
    cokerVerschiebung_mk]
  exact (congrArg (aswCokerMk p (k + 1) K) hv).symm

private theorem pow_nsmul_eq_zero_iff_cokerTruncate :
    ∀ (k : ℕ) (q : AswCoker p (k + 1) K),
      (p ^ k) • q = 0 ↔ cokerTruncate K (by omega : 1 ≤ k + 1) q = 0 := by
  intro k; induction k with
  | zero => intro q; simp only [pow_zero, one_smul, cokerTruncate_rfl, AddMonoidHom.id_apply]
  | succ k ih =>
    intro q; rw [pow_succ, mul_smul, nsmul_p_eq_cokerVerschiebung_cokerTruncate (k + 1) q,
      ← map_nsmul, map_eq_zero_iff _ (cokerVerschiebung_injective p (k + 1) K), ih,
      ← AddMonoidHom.comp_apply, cokerTruncate_comp]

theorem finrank_wittField_eq_pow_of_cokerTruncate_ne_zero {n : ℕ} (hn : 1 ≤ n)
    {q : AswCoker p n K} (hq : cokerTruncate K hn q ≠ 0) :
    Module.finrank K (wittField p n K Ω q) = p ^ n := by
  rw [finrank_wittField_eq_addOrderOf]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hpow0 : (p ^ (k + 1)) • q = 0 := by
    rw [← Nat.cast_smul_eq_nsmul (ZMod (p ^ (k + 1))), ZMod.natCast_self, zero_smul]
  obtain ⟨m, hm_le, hm_eq⟩ := (Nat.dvd_prime_pow hp.out).mp (addOrderOf_dvd_of_nsmul_eq_zero hpow0)
  rcases eq_or_lt_of_le hm_le with rfl | hlt
  · exact hm_eq
  · exact absurd ((pow_nsmul_eq_zero_iff_cokerTruncate k q).mp <|
      addOrderOf_dvd_iff_nsmul_eq_zero.mp
        (by rw [hm_eq]; exact Nat.pow_dvd_pow p (Nat.lt_succ_iff.mp hlt))) hq

variable (p n K Ω)

/-- Subfield `⨆ q ∈ S, wittField q` corresponding to an additive subgroup `S ≤ AswCoker p n K`. -/
@[expose] noncomputable def wittSubgroupField (S : AddSubgroup (AswCoker p n K)) :
    IntermediateField K Ω :=
  ⨆ q : S, wittField p n K Ω q.1

/-- Subgroup `{q | E.fixingSubgroup ≤ ker (artinSchreierWittChar q)}` corresponding to `E`. -/
@[expose] noncomputable def wittExtensionSubgroup (E : IntermediateField K Ω) :
    AddSubgroup (AswCoker p n K) where
  carrier := {q | E.fixingSubgroup ≤
    (artinSchreierWittChar p n K Ω q : Gal(Ω/K) →* Multiplicative (ZMod (p ^ n))).ker}
  zero_mem' σ _ := by
    rw [MonoidHom.mem_ker]; change Additive.toMul (artinSchreierWittPairing p n K Ω 0) σ = 1
    rw [map_zero, toMul_zero]; rfl
  add_mem' {q₁ q₂} h₁ h₂ σ hσ := by
    rw [MonoidHom.mem_ker]; change Additive.toMul (artinSchreierWittPairing p n K Ω (q₁ + q₂)) σ = 1
    rw [map_add, toMul_add]; change Additive.toMul (artinSchreierWittPairing p n K Ω q₁) σ *
      Additive.toMul (artinSchreierWittPairing p n K Ω q₂) σ = 1
    rw [show Additive.toMul (artinSchreierWittPairing p n K Ω q₁) σ = 1 from h₁ hσ,
      show Additive.toMul (artinSchreierWittPairing p n K Ω q₂) σ = 1 from h₂ hσ, mul_one]
  neg_mem' {q} hq σ hσ := by
    rw [MonoidHom.mem_ker]; change Additive.toMul (artinSchreierWittPairing p n K Ω (-q)) σ = 1
    rw [map_neg, toMul_neg]; change (Additive.toMul (artinSchreierWittPairing p n K Ω q) σ)⁻¹ = 1
    rw [show Additive.toMul (artinSchreierWittPairing p n K Ω q) σ = 1 from hq hσ, inv_one]

variable {p n K Ω}

private theorem wittSubgroupField_fixingSubgroup (S : AddSubgroup (AswCoker p n K)) :
    (wittSubgroupField p n K Ω S).fixingSubgroup =
      ⨅ q : S, (artinSchreierWittChar p n K Ω q.1 :
        Gal(Ω/K) →* Multiplicative (ZMod (p ^ n))).ker := by
  rw [wittSubgroupField, IntermediateField.fixingSubgroup_iSup]
  exact iInf_congr fun q ↦ wittField_fixingSubgroup (p := p) (K := K) (Ω := Ω) q.1

private noncomputable def multZModUnitsEquiv (m : ℕ) :
    Multiplicative (ZMod m) ≃* (Multiplicative (ZMod m))ˣ where
  toFun x := ⟨x, x⁻¹, mul_inv_cancel x, inv_mul_cancel x⟩
  invFun u := u.1; left_inv _ := rfl; right_inv _ := Units.ext rfl; map_mul' _ _ := Units.ext rfl

private noncomputable def galCharTo (E : IntermediateField K Ω) [Normal K E]
    [E.fixingSubgroup.Normal] (q : wittExtensionSubgroup p n K Ω E) :
    Additive (Gal(E/K) →* (Multiplicative (ZMod (p ^ n)))ˣ) :=
  Additive.ofMul <| (multZModUnitsEquiv (p ^ n)).toMonoidHom.comp <|
    (QuotientGroup.lift E.fixingSubgroup
      (artinSchreierWittChar p n K Ω q.1 : Gal(Ω/K) →* Multiplicative (ZMod (p ^ n)))
      (show E.fixingSubgroup ≤ _ from q.2)).comp (intermediateAutEquivQuotient E).symm.toMonoidHom

private theorem galCharTo_apply (E : IntermediateField K Ω) [Normal K E] [E.fixingSubgroup.Normal]
    (q : wittExtensionSubgroup p n K Ω E) (σ : Gal(Ω/K)) :
    (Additive.toMul (galCharTo E q) (AlgEquiv.restrictNormalHom E σ)).1 =
      Additive.toMul (artinSchreierWittPairing p n K Ω q.1) σ := by
  simp only [galCharTo, toMul_ofMul, MonoidHom.comp_apply, MulEquiv.toMonoidHom_eq_coe,
    MonoidHom.coe_ofClass, intermediateAutEquivQuotient_symm_restrict]; rfl

private noncomputable def galCharLift (E : IntermediateField K Ω) [FiniteDimensional K E]
    [Normal K E] (φ : Additive (Gal(E/K) →* (Multiplicative (ZMod (p ^ n)))ˣ)) :
    Gal(Ω/K) →ₜ* Multiplicative (ZMod (p ^ n)) :=
  let mφ : Gal(Ω/K) →* Multiplicative (ZMod (p ^ n)) :=
    ((multZModUnitsEquiv (p ^ n)).symm.toMonoidHom.comp (Additive.toMul φ)).comp
      (AlgEquiv.restrictNormalHom E)
  have hle : E.fixingSubgroup ≤ mφ.ker := fun ρ hρ ↦ by
    have hρ1 : AlgEquiv.restrictNormalHom E ρ = 1 := AlgEquiv.ext fun ⟨y, hy⟩ ↦ Subtype.ext (by
      rw [AlgEquiv.restrictNormalHom_apply, AlgEquiv.one_apply]
      exact (IntermediateField.mem_fixingSubgroup_iff E ρ).mp hρ y hy)
    rw [MonoidHom.mem_ker]; dsimp only [mφ]; simp [hρ1]
  ⟨mφ, MonoidHom.continuous_of_isOpen_ker mφ
    (Subgroup.isOpen_mono hle ((InfiniteGalois.isOpen_iff_finite E).mpr ‹_›))⟩

omit hp [CharP K p] [IsSepClosed Ω] in
private theorem galCharLift_eq_one_of_mem (E : IntermediateField K Ω) [FiniteDimensional K E]
    [Normal K E] (φ : Additive (Gal(E/K) →* (Multiplicative (ZMod (p ^ n)))ˣ)) {ρ : Gal(Ω/K)}
    (hρ : ρ ∈ E.fixingSubgroup) : galCharLift E φ ρ = 1 := by
  have hρ1 : AlgEquiv.restrictNormalHom E ρ = 1 := AlgEquiv.ext fun ⟨y, hy⟩ ↦ Subtype.ext (by
    rw [AlgEquiv.restrictNormalHom_apply, AlgEquiv.one_apply]
    exact (IntermediateField.mem_fixingSubgroup_iff E ρ).mp hρ y hy)
  change (Additive.toMul φ (AlgEquiv.restrictNormalHom E ρ)).1 = 1; rw [hρ1, map_one]; rfl

private noncomputable def galCharIso (E : IntermediateField K Ω) [FiniteDimensional K E]
    [Normal K E] :
    wittExtensionSubgroup p n K Ω E ≃+
      Additive (Gal(E/K) →* (Multiplicative (ZMod (p ^ n)))ˣ) :=
  have : E.fixingSubgroup.Normal := (ker_restrictNormalHom E) ▸ MonoidHom.normal_ker _
  { toFun := galCharTo E
    invFun φ :=
      ⟨(artinSchreierWittPairing_surjective p n K Ω (Additive.ofMul (galCharLift E φ))).choose,
        fun ρ hρ ↦ by
          rw [MonoidHom.mem_ker]; change Additive.toMul (artinSchreierWittPairing p n K Ω _) ρ = 1
          rw [(artinSchreierWittPairing_surjective p n K Ω
            (Additive.ofMul (galCharLift E φ))).choose_spec, toMul_ofMul]
          exact galCharLift_eq_one_of_mem E φ hρ⟩
    left_inv q := Subtype.ext <| artinSchreierWittPairing_injective p n K Ω <|
      Additive.toMul.injective <| ContinuousMonoidHom.ext fun σ ↦ by
        have hq := (artinSchreierWittPairing_surjective p n K Ω
          (Additive.ofMul (galCharLift E (galCharTo E q)))).choose_spec
        change Additive.toMul (artinSchreierWittPairing p n K Ω _) σ = _
        rw [hq, toMul_ofMul]; exact galCharTo_apply E q σ
    right_inv φ := by
      apply Additive.toMul.injective; ext τ
      obtain ⟨σ, rfl⟩ := AlgEquiv.restrictNormalHom_surjective (K₁ := E) Ω τ
      have hq := (artinSchreierWittPairing_surjective p n K Ω
        (Additive.ofMul (galCharLift E φ))).choose_spec
      change (Additive.toMul (galCharTo E _) (AlgEquiv.restrictNormalHom E σ)).1 =
        (Additive.toMul φ (AlgEquiv.restrictNormalHom E σ)).1
      rw [galCharTo_apply, hq, toMul_ofMul]; rfl
    map_add' q₁ q₂ := by
      apply Additive.toMul.injective; ext τ
      obtain ⟨σ, rfl⟩ := AlgEquiv.restrictNormalHom_surjective (K₁ := E) Ω τ
      change (Additive.toMul (galCharTo E (q₁ + q₂)) (AlgEquiv.restrictNormalHom E σ)).1 =
        (Additive.toMul (galCharTo E q₁) (AlgEquiv.restrictNormalHom E σ)).1 *
          (Additive.toMul (galCharTo E q₂) (AlgEquiv.restrictNormalHom E σ)).1
      rw [galCharTo_apply, galCharTo_apply, galCharTo_apply]
      change Additive.toMul (artinSchreierWittPairing p n K Ω (q₁.1 + q₂.1)) σ = _
      rw [map_add, toMul_add]; rfl }

private theorem wittSubgroupField_props (S : AddSubgroup (AswCoker p n K)) [Finite S] :
    FiniteDimensional K (wittSubgroupField p n K Ω S) ∧
      IsAbelianGalois K (wittSubgroupField p n K Ω S) ∧
      Monoid.exponent Gal(wittSubgroupField p n K Ω S / K) ∣ p ^ n := by
  let E := wittSubgroupField p n K Ω S
  have hopen : IsOpen (E.fixingSubgroup : Set Gal(Ω/K)) := by
    rw [wittSubgroupField_fixingSubgroup, Subgroup.coe_iInf]
    exact isOpen_iInter_of_finite fun q ↦
      (isOpen_discrete {1}).preimage (artinSchreierWittChar p n K Ω q.1).continuous
  have hnorm : E.fixingSubgroup.Normal := by
    rw [wittSubgroupField_fixingSubgroup]
    exact ⟨fun g hg m ↦ by rw [Subgroup.mem_iInf] at hg ⊢; exact fun q ↦
      (MonoidHom.normal_ker _).conj_mem _ (hg q) m⟩
  have hfd : FiniteDimensional K E := (InfiniteGalois.isOpen_iff_finite E).mp hopen
  have hgal : IsGalois K E := (InfiniteGalois.normal_iff_isGalois E).mp hnorm
  let φ : Gal(Ω/K) →* (S → Multiplicative (ZMod (p ^ n))) :=
    { toFun σ q := artinSchreierWittChar p n K Ω q.1 σ
      map_one' := funext fun _ ↦ map_one _
      map_mul' σ τ := funext fun _ ↦ map_mul _ σ τ }
  have hker : φ.ker = E.fixingSubgroup := by
    ext σ; rw [wittSubgroupField_fixingSubgroup, Subgroup.mem_iInf, MonoidHom.mem_ker, funext_iff]
    rfl
  let ι := (QuotientGroup.lift E.fixingSubgroup φ hker.symm.le).comp
    (intermediateAutEquivQuotient E).symm.toMonoidHom
  have hι_inj : Function.Injective ι := (injective_iff_map_eq_one ι).mpr fun τ hτ ↦ by
    obtain ⟨q, rfl⟩ := (intermediateAutEquivQuotient E).surjective τ
    obtain ⟨σ, rfl⟩ := QuotientGroup.mk_surjective q
    simp only [ι, MonoidHom.comp_apply, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
      MulEquiv.symm_apply_apply] at hτ
    rw [map_eq_one_iff _ (intermediateAutEquivQuotient E).injective, QuotientGroup.eq_one_iff,
      ← hker]
    exact MonoidHom.mem_ker.mpr (by simpa using hτ)
  have hcomm : IsMulCommutative Gal(E/K) :=
    ⟨⟨fun σ τ ↦ hι_inj (by rw [map_mul, map_mul, mul_comm])⟩⟩
  have hexp : Monoid.exponent Gal(E/K) ∣ p ^ n := by
    rw [Monoid.exponent_dvd_iff_forall_pow_eq_one]; intro σ; apply hι_inj; ext q
    rw [map_pow, map_one, Pi.pow_apply, Pi.one_apply]
    change Multiplicative.ofAdd ((p ^ n) • Multiplicative.toAdd (ι σ q)) = 1
    rw [nsmul_eq_mul, (CharP.cast_eq_zero_iff (ZMod (p ^ n)) (p ^ n) (p ^ n)).mpr dvd_rfl,
      zero_mul, ofAdd_zero]
  exact ⟨hfd, ⟨⟩, hexp⟩

private theorem wittExtensionSubgroup_roundtrip (E : IntermediateField K Ω)
    (hfd : FiniteDimensional K E) (hab : IsAbelianGalois K E)
    (hexp : Monoid.exponent Gal(E/K) ∣ p ^ n) :
    Finite (wittExtensionSubgroup p n K Ω E) ∧
      wittSubgroupField p n K Ω (wittExtensionSubgroup p n K Ω E) = E := by
  have := hfd; have := hab
  let hCG : CommGroup Gal(E/K) :=
    { (inferInstance : Group Gal(E/K)) with mul_comm := Std.Commutative.comm }
  have hNZ : NeZero (p ^ n) := ⟨pow_ne_zero n hp.out.ne_zero⟩
  have hER : HasEnoughRootsOfUnity (Multiplicative (ZMod (p ^ n))) (Monoid.exponent Gal(E/K)) :=
    HasEnoughRootsOfUnity.of_dvd _ hexp
  have hfin : Finite (wittExtensionSubgroup p n K Ω E) := Finite.of_equiv _
    ((galCharIso (p := p) (n := n) (K := K) (Ω := Ω) E).toEquiv.trans Additive.toMul).symm
  have hle : wittSubgroupField p n K Ω (wittExtensionSubgroup p n K Ω E) ≤ E := by
    rw [wittSubgroupField, iSup_le_iff]; rintro ⟨q, hq⟩
    exact (IntermediateField.fixedField_antitone (show E.fixingSubgroup ≤ _ from hq)).trans_eq
      (InfiniteGalois.fixedField_fixingSubgroup E)
  have hge : E ≤ wittSubgroupField p n K Ω (wittExtensionSubgroup p n K Ω E) := by
    conv_lhs => rw [← InfiniteGalois.fixedField_fixingSubgroup E]
    rw [← InfiniteGalois.fixedField_fixingSubgroup
      (wittSubgroupField p n K Ω (wittExtensionSubgroup p n K Ω E))]
    refine IntermediateField.fixedField_antitone fun σ hσ ↦ ?_
    rw [wittSubgroupField_fixingSubgroup, Subgroup.mem_iInf] at hσ; by_contra hnot
    have hne : AlgEquiv.restrictNormalHom E σ ≠ 1 := fun h1 ↦ hnot <|
      (IntermediateField.mem_fixingSubgroup_iff E σ).mpr fun y hy ↦ by
        simpa [AlgEquiv.restrictNormalHom_apply, AlgEquiv.one_apply] using
          congrArg Subtype.val (AlgEquiv.ext_iff.mp h1 ⟨y, hy⟩)
    obtain ⟨φ, hφ⟩ := @CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity
      Gal(E/K) (Multiplicative (ZMod (p ^ n))) hCG _ _ hER _ hne
    let q := (galCharIso (p := p) (n := n) (K := K) (Ω := Ω) E).symm (Additive.ofMul φ)
    have hσq := hσ q; rw [MonoidHom.mem_ker] at hσq; apply hφ
    have hq_ev : (φ (AlgEquiv.restrictNormalHom E σ)).1 =
        Additive.toMul (artinSchreierWittPairing p n K Ω q.1) σ := by
      have hr := congrArg Additive.toMul ((galCharIso E).apply_symm_apply (Additive.ofMul φ))
      have hr' := congrArg Units.val (DFunLike.congr_fun hr (AlgEquiv.restrictNormalHom E σ)).symm
      rw [toMul_ofMul] at hr'; exact hr'.trans (galCharTo_apply E q σ)
    exact Units.ext (by rw [hq_ev]; exact hσq)
  exact ⟨hfin, le_antisymm hle hge⟩

private theorem wittExtensionSubgroup_wittSubgroupField_eq
    (S : AddSubgroup (AswCoker p n K)) [Finite S] :
    wittExtensionSubgroup p n K Ω (wittSubgroupField p n K Ω S) = S := by
  have ⟨hfd, hab, hexp⟩ := wittSubgroupField_props (p := p) (n := n) (K := K) (Ω := Ω) S
  let E := wittSubgroupField p n K Ω S; have := hfd; have := hab
  let hCG : CommGroup Gal(E/K) :=
    { (inferInstance : Group Gal(E/K)) with mul_comm := Std.Commutative.comm }
  have hle : S ≤ wittExtensionSubgroup p n K Ω E := fun q hq σ hσ ↦ by
    rw [wittSubgroupField_fixingSubgroup, Subgroup.mem_iInf] at hσ; exact hσ ⟨q, hq⟩
  refine le_antisymm (fun q hqE ↦ ?_) hle
  let Φ : Subgroup (Gal(E/K) →* (Multiplicative (ZMod (p ^ n)))ˣ) :=
    { carrier := {ψ | ∃ s : S, Additive.toMul (galCharIso E ⟨s.1, hle s.2⟩) = ψ}
      one_mem' := ⟨0, by rw [show (⟨(0 : S).1, hle (0 : S).2⟩ : wittExtensionSubgroup p n K Ω E) = 0
        from Subtype.ext rfl, map_zero, toMul_zero]⟩
      mul_mem' := by rintro _ _ ⟨s₁, rfl⟩ ⟨s₂, rfl⟩; exact ⟨s₁ + s₂, by
        rw [← toMul_add, ← map_add]; rfl⟩
      inv_mem' := by
        rintro _ ⟨s, rfl⟩
        exact ⟨-s, by
          rw [show (⟨(-s).1, hle (-s).2⟩ : wittExtensionSubgroup p n K Ω E) = -⟨s.1, hle s.2⟩
            from Subtype.ext rfl, map_neg, toMul_neg]⟩ }
  have hNZ : NeZero (p ^ n) := ⟨pow_ne_zero n hp.out.ne_zero⟩
  have hER : HasEnoughRootsOfUnity (Multiplicative (ZMod (p ^ n))) (Monoid.exponent Gal(E/K)) :=
    HasEnoughRootsOfUnity.of_dvd _ hexp
  let iso := @CommGroup.subgroupOrderIsoSubgroupMonoidHom Gal(E/K) (Multiplicative (ZMod (p ^ n)))
    hCG _ _ hER
  have hΦ_bot : iso.symm (OrderDual.toDual Φ) = ⊥ := by
    rw [eq_bot_iff]; intro τ hτ
    rw [CommGroup.mem_subgroupOrderIsoSubgroupMonoidHom_symm_iff] at hτ
    obtain ⟨σ, rfl⟩ := AlgEquiv.restrictNormalHom_surjective (K₁ := E) Ω τ
    have hσ_mem : σ ∈ E.fixingSubgroup := by
      rw [wittSubgroupField_fixingSubgroup, Subgroup.mem_iInf]; rintro ⟨s, hs⟩
      have h1 := congrArg Units.val (hτ _ ⟨⟨s, hs⟩, rfl⟩)
      change (Additive.toMul (galCharTo E ⟨s, hle hs⟩) (AlgEquiv.restrictNormalHom E σ)).1 = 1 at h1
      rw [galCharTo_apply] at h1; exact h1
    exact AlgEquiv.ext fun ⟨y, hy⟩ ↦ Subtype.ext (by
      rw [AlgEquiv.restrictNormalHom_apply, AlgEquiv.one_apply]
      exact (IntermediateField.mem_fixingSubgroup_iff E σ).mp hσ_mem y hy)
  have hΦ_top : Φ = ⊤ := by
    have h := congrArg iso hΦ_bot
    rw [OrderIso.apply_symm_apply, map_bot, ← OrderDual.toDual_top] at h
    exact OrderDual.toDual.injective h
  obtain ⟨⟨s, hs⟩, hqq'⟩ := (hΦ_top ▸ trivial : Additive.toMul (galCharIso E ⟨q, hqE⟩) ∈ Φ)
  have heq := (galCharIso (p := p) (n := n) (K := K) (Ω :=
    Ω) E).injective (Additive.toMul.injective hqq')
  rw [show q = s from (congrArg Subtype.val heq).symm]; exact hs

variable (p n K Ω)

/-- **Order isomorphism** between finite additive subgroups of `AswCoker p n K` and finite
abelian Galois extensions `E / K` inside `Ω` with Galois exponent dividing `p ^ n`. -/
noncomputable def artinSchreierWittSubgroupOrderIso :
    {S : AddSubgroup (AswCoker p n K) // Finite S} ≃o
      {E : IntermediateField K Ω //
        FiniteDimensional K E ∧ IsAbelianGalois K E ∧ Monoid.exponent Gal(E/K) ∣ p ^ n} where
  toFun S := ⟨wittSubgroupField p n K Ω S.1, have := S.2; wittSubgroupField_props S.1⟩
  invFun E := ⟨wittExtensionSubgroup p n K Ω E.1,
    (wittExtensionSubgroup_roundtrip E.1 E.2.1 E.2.2.1 E.2.2.2).1⟩
  left_inv S := Subtype.ext (have := S.2; wittExtensionSubgroup_wittSubgroupField_eq S.1)
  right_inv E := Subtype.ext (wittExtensionSubgroup_roundtrip E.1 E.2.1 E.2.2.1 E.2.2.2).2
  map_rel_iff' {S₁ S₂} := ⟨fun hle ↦ by
      have hsub : wittExtensionSubgroup p n K Ω (wittSubgroupField p n K Ω S₁.1) ≤
          wittExtensionSubgroup p n K Ω (wittSubgroupField p n K Ω S₂.1) :=
        fun q hq σ hσ ↦ hq (IntermediateField.fixingSubgroup_antitone hle hσ)
      have := S₁.2; have := S₂.2
      rwa [wittExtensionSubgroup_wittSubgroupField_eq, wittExtensionSubgroup_wittSubgroupField_eq]
        at hsub,
    fun hle ↦ by
      change wittSubgroupField p n K Ω S₁.1 ≤ wittSubgroupField p n K Ω S₂.1
      rw [wittSubgroupField, iSup_le_iff]; rintro ⟨q, hq⟩
      exact le_iSup (fun r : S₂.1 ↦ wittField p n K Ω r.1) ⟨q, hle hq⟩⟩

/-- The degree `[K_S : K]` equals `Nat.card S` for any finite subgroup `S ≤ AswCoker p n K`. -/
theorem finrank_wittSubgroupField_eq_card (S : AddSubgroup (AswCoker p n K)) [Finite S] :
    Module.finrank K (wittSubgroupField p n K Ω S) = Nat.card S := by
  have ⟨hfd, hab, hexp⟩ := wittSubgroupField_props (p := p) (n := n) (K := K) (Ω := Ω) S
  let E := wittSubgroupField p n K Ω S; have := hfd; have := hab
  let hCG : CommGroup Gal(E/K) :=
    { (inferInstance : Group Gal(E/K)) with mul_comm := Std.Commutative.comm }
  rw [← IsGalois.card_aut_eq_finrank K E]
  have hNZ : NeZero (p ^ n) := ⟨pow_ne_zero n hp.out.ne_zero⟩
  have hER : HasEnoughRootsOfUnity (Multiplicative (ZMod (p ^ n))) (Monoid.exponent Gal(E/K)) :=
    HasEnoughRootsOfUnity.of_dvd _ hexp
  rw [← @CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity Gal(E/K) (Multiplicative (ZMod (p ^ n)))
    hCG _ _ hER, ← wittExtensionSubgroup_wittSubgroupField_eq (p := p) (n := n) (K := K) (Ω := Ω) S]
  exact Nat.card_congr (galCharIso (p := p) (n := n) (K := K) (Ω := Ω) E).toEquiv.symm

/-- **Witt truncation tower and finite abelian `p^n`-exponent subfield correspondence**. -/
theorem wittTruncation_towerSubfield_correspondence :
    (∀ q : AswCoker p n K, FiniteDimensional K (wittField p n K Ω q) ∧
        IsGalois K (wittField p n K Ω q) ∧ IsCyclic Gal(wittField p n K Ω q / K) ∧
        Module.finrank K (wittField p n K Ω q) = addOrderOf q) ∧
      (∀ (a : TruncatedWittVector p n K) (m₁ m₂ : ℕ) (hm₁ : m₁ ≤ m₂) (hm₂ : m₂ ≤ n),
        wittTowerField p K Ω a m₁ (hm₁.trans hm₂) ≤ wittTowerField p K Ω a m₂ hm₂) ∧
      (∀ a : TruncatedWittVector p n K, wittTowerField p K Ω a 0 (Nat.zero_le n) = ⊥) ∧
      (∀ (hn : 1 ≤ n) (q : AswCoker p n K), cokerTruncate K hn q ≠ 0 →
        Module.finrank K (wittField p n K Ω q) = p ^ n) ∧
      Nonempty ({S : AddSubgroup (AswCoker p n K) // Finite S} ≃o
        {E : IntermediateField K Ω //
          FiniteDimensional K E ∧ IsAbelianGalois K E ∧ Monoid.exponent Gal(E/K) ∣ p ^ n}) ∧
      (∀ (S : AddSubgroup (AswCoker p n K)) [Finite S],
        Module.finrank K (wittSubgroupField p n K Ω S) = Nat.card S) :=
  ⟨fun q ↦ ⟨wittField_finiteDimensional q, wittField_isGalois q, wittField_isCyclic q,
      finrank_wittField_eq_addOrderOf q⟩,
    fun a _ _ hm₁ hm₂ ↦ wittTowerField_mono a hm₁ hm₂, fun a ↦ wittTowerField_zero a,
    fun hn _ hq ↦ finrank_wittField_eq_pow_of_cokerTruncate_ne_zero hn hq,
    ⟨artinSchreierWittSubgroupOrderIso p n K Ω⟩,
      fun S _ ↦ finrank_wittSubgroupField_eq_card p n K Ω S⟩

end TowerAndSubfieldCorrespondence

end PaperLib.FieldTheory.SchmidWittKrullPfister
