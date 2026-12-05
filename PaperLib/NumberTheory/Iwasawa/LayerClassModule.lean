/-
Copyright (c) 2026 The PaperLib contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.ClassFieldTheory.UnramifiedClosure
public import PaperLib.NumberTheory.Iwasawa.RelativeNorm
public import PaperLib.NumberTheory.Iwasawa.ZpExtension
public import Mathlib.GroupTheory.PGroup
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.HilbertTower
public import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.RayClassField
public import TauCeti.NumberTheory.NumberField.ClassNumber.RingEquiv
public import TauCeti.NumberTheory.NumberField.Frobenius
public import TauCeti.RingTheory.ClassGroup.HeightOneSpectrum
public import TauCeti.RingTheory.ClassGroup.RelNorm

import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.FieldTheory.Galois.Abelian
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.FieldTheory.KrullTopology
import Mathlib.GroupTheory.Sylow
import TauCeti.FieldTheory.Galois.FixedField
import TauCeti.FieldTheory.Galois.Restriction
import TauCeti.NumberTheory.NumberField.RingOfIntegers.Transport
import TauCeti.NumberTheory.RamificationInertia.Galois
import TauCeti.NumberTheory.RamificationInertia.HilbertTheory.Compositum
import TauCeti.NumberTheory.RamificationInertia.NumberField
import TauCeti.NumberTheory.RamificationInertia.SeparableDegree
import TauCeti.NumberTheory.RamificationInertia.Tower
import TauCeti.NumberTheory.RamificationInertia.Unramified
import TauCeti.RingTheory.IsGaloisGroup.IntegralClosure

/-!
# Layer $p$-Class-Group $\Lambda$-Modules and $p$-Hilbert Class Field Reciprocity

For a $\mathbb{Z}_p$-extension $L / F$ of a number field $F$, this module constructs the $p$-primary
ideal class groups $A_m = \mathrm{Cl}(\mathcal{O}_{F_m})[p^\infty]$ with their canonical Iwasawa
$\mathbb{Z}_p\llbracket X \rrbracket$-module structure and functorial relative norm maps
$N_{n, m} : A_n \to A_m$, and packages the universe-polymorphic $p$-Hilbert class field Artin
reciprocity and unramified abelian degree divisibility bridges.

## Main declarations

* `Iwasawa.instNumberFieldZpLayer`, `Iwasawa.pPrimaryClassSubgroup`, `Iwasawa.pPrimaryClassProj`,
  `Iwasawa.zpLayerPClassGroup`, `Iwasawa.zpLayerPClassModule`, `Iwasawa.zpLayerPClassNorm`:
  layer $p$-class groups, $\Lambda$-action, and functorial relative norms.
* `Iwasawa.IsPHilbertField`, `Iwasawa.isPHilbertField_hilbertClassField`,
  `Iwasawa.exists_isPHilbertField`: universe-polymorphic $p$-Hilbert class field Artin reciprocity
  package.
-/

public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField Polynomial PowerSeries
open TauCeti TauCeti.ClassFieldTheory
open scoped NumberField Topology Pointwise nonZeroDivisors Polynomial PowerSeries

open Iwasawa

namespace PaperLib.NumberTheory.Iwasawa

/-! ### 1. Layer Number Fields, $p$-Primary Class Groups, and $\Lambda$-Action -/

section PPrimaryClassGroup

/-- Every finite layer `zpLayer p K L n` of a $\mathbb{Z}_p$-extension of a number field $K$ is
itself a number field. -/
scoped instance instNumberFieldZpLayer (p : ℕ) [Fact p.Prime] (K L : Type*) [Field K]
    [NumberField K] [Field L] [Algebra K L] [IsZpExtension p K L] (n : ℕ) :
    NumberField (zpLayer p K L n) :=
  NumberField.of_module_finite K (zpLayer p K L n)

/-- The $p$-primary torsion subgroup $\mathrm{Cl}(\mathcal{O}_E)[p^\infty]$ of the ideal class
group of a number field $E$. -/
def pPrimaryClassSubgroup (p : ℕ) (E : Type*) [Field E] :
    Subgroup (ClassGroup (𝓞 E)) where
  carrier := {c | ∃ k : ℕ, c ^ (p ^ k) = 1}
  one_mem' := ⟨0, by simp⟩
  mul_mem' := by
    rintro a b ⟨ka, ha⟩ ⟨kb, hb⟩
    refine ⟨ka + kb, ?_⟩
    rw [mul_pow, pow_add, pow_mul, ha, one_pow, one_mul, pow_mul', hb, one_pow]
  inv_mem' := by
    rintro a ⟨ka, ha⟩
    exact ⟨ka, by rw [inv_pow, ha, inv_one]⟩

/-- The cardinality of `pPrimaryClassSubgroup p E` is $p^{v_p(h(E))}$. -/
theorem natCard_pPrimaryClassSubgroup (p : ℕ) [hp : Fact p.Prime] (E : Type*) [Field E]
    [NumberField E] :
    Nat.card (pPrimaryClassSubgroup p E) = p ^ padicValNat p (NumberField.classNumber E) := by
  let P : Sylow p (ClassGroup (𝓞 E)) := Classical.arbitrary _
  have hP_le : P.toSubgroup ≤ pPrimaryClassSubgroup p E := fun g hg ↦ by
    obtain ⟨k, hk⟩ := P.isPGroup ⟨g, hg⟩
    exact ⟨k, congrArg Subtype.val hk⟩
  have hsub_p : IsPGroup p (pPrimaryClassSubgroup p E) := fun ⟨g, k, hk⟩ ↦ ⟨k, Subtype.ext hk⟩
  obtain ⟨Q, hQ⟩ := hsub_p.exists_le_sylow
  have hnorm : Q.toSubgroup.Normal :=
    ⟨fun n hn g ↦ by rwa [mul_comm, ← mul_assoc, inv_mul_cancel, one_mul]⟩
  have : Unique (Sylow p (ClassGroup (𝓞 E))) := Q.unique_of_normal hnorm
  have hQP : Q = P := Subsingleton.elim Q P
  have heq : pPrimaryClassSubgroup p E = P.toSubgroup := le_antisymm (hQP ▸ hQ) hP_le
  rw [heq, P.card_eq_multiplicity, Nat.factorization_def _ hp.out, ← Nat.padicValNat_def,
    NumberField.classNumber, ← Nat.card_eq_fintype_card]

private def primeToPClassSubgroup (p : ℕ) (E : Type*) [Field E] :
    Subgroup (ClassGroup (𝓞 E)) where
  carrier := {c | Nat.Coprime (orderOf c) p}
  one_mem' := by simp [orderOf_one]
  mul_mem' := fun {a b} ha hb ↦
    (ha.mul_left hb).coprime_dvd_left ((Commute.all a b).orderOf_mul_dvd_mul_orderOf)
  inv_mem' := fun {a} ha ↦ by simpa [orderOf_inv] using ha

private lemma eq_one_of_mem_pPrimary_of_mem_primeToP {p : ℕ} {E : Type*} [Field E]
    {c : ClassGroup (𝓞 E)} (hp_mem : c ∈ pPrimaryClassSubgroup p E)
    (hu_mem : c ∈ primeToPClassSubgroup p E) : c = 1 := by
  rcases hp_mem with ⟨k, hk⟩
  exact orderOf_eq_one_iff.mp
    (Nat.eq_one_of_dvd_coprimes (hu_mem.pow_right k) dvd_rfl (orderOf_dvd_of_pow_eq_one hk))

/-- Canonical $p$-Sylow projection
$\mathrm{Cl}(\mathcal{O}_E) \to* \mathrm{Cl}(\mathcal{O}_E)[p^\infty]$ splitting the prime-to-$p$
torsion subgroup. -/
def pPrimaryClassProj (p : ℕ) [hp : Fact p.Prime] (E : Type*) [Field E] [NumberField E] :
    ClassGroup (𝓞 E) →* pPrimaryClassSubgroup p E :=
  let N : ℕ := NumberField.classNumber E
  let e : ℕ := padicValNat p N
  let a : ℕ := p ^ e
  let b : ℕ := Nat.divMaxPow N p
  have hN_pos : 0 < N := NumberField.classNumber_pos E
  have hcop_bp : Nat.Coprime b p :=
    (hp.out.coprime_iff_not_dvd.mpr (Nat.not_dvd_divMaxPow hp.out.one_lt hN_pos.ne')).symm
  let u : (ZMod a)ˣ := ZMod.unitOfCoprime b (hcop_bp.pow_right e)
  let m : ℕ := b * ((u⁻¹ : (ZMod a)ˣ) : ZMod a).val
  { toFun := fun c ↦ ⟨c ^ m, e, by
      have hba : b * a = Fintype.card (ClassGroup (𝓞 E)) :=
        Nat.divMaxPow_mul_pow_padicValNat p N
      rw [← pow_mul, mul_right_comm, hba, pow_mul, pow_card_eq_one, one_pow]⟩
    map_one' := Subtype.ext (one_pow m)
    map_mul' := fun x y ↦ Subtype.ext (mul_pow x y m) }

private lemma pPrimaryClassProj_eq_iff {p : ℕ} [hp : Fact p.Prime] {E : Type*} [Field E]
    [NumberField E] {c : ClassGroup (𝓞 E)} {d : pPrimaryClassSubgroup p E} :
    pPrimaryClassProj p E c = d ↔ c * d.1⁻¹ ∈ primeToPClassSubgroup p E := by
  have hc_mem : c * (pPrimaryClassProj p E c).1⁻¹ ∈ primeToPClassSubgroup p E := by
    let N : ℕ := NumberField.classNumber E
    let e : ℕ := padicValNat p N
    let a : ℕ := p ^ e
    let b : ℕ := Nat.divMaxPow N p
    have hN_pos : 0 < N := NumberField.classNumber_pos E
    have : NeZero a := ⟨pow_ne_zero e hp.out.ne_zero⟩
    have hcop_bp : Nat.Coprime b p :=
      (hp.out.coprime_iff_not_dvd.mpr (Nat.not_dvd_divMaxPow hp.out.one_lt hN_pos.ne')).symm
    let u : (ZMod a)ˣ := ZMod.unitOfCoprime b (hcop_bp.pow_right e)
    let m : ℕ := b * ((u⁻¹ : (ZMod a)ˣ) : ZMod a).val
    have hm_cast : (m : ZMod a) = ((1 : ℕ) : ZMod a) := by
      dsimp only [m]
      push_cast
      rw [ZMod.natCast_zmod_val, ← ZMod.coe_unitOfCoprime b (hcop_bp.pow_right e),
        ← Units.val_mul, mul_inv_cancel, Units.val_one]
    have hm_mod : m % a = 1 % a := by
      simpa only [ZMod.val_natCast] using congrArg ZMod.val hm_cast
    have hba : b * a = Fintype.card (ClassGroup (𝓞 E)) :=
      Nat.divMaxPow_mul_pow_padicValNat p N
    have hcb_a : (c ^ b) ^ a = 1 := by rw [← pow_mul, hba, pow_card_eq_one]
    have hpow_mod : ∀ k : ℕ, (c ^ b) ^ k = (c ^ b) ^ (k % a) := fun k ↦ by
      conv_lhs => rw [← Nat.div_add_mod k a]
      rw [pow_add, pow_mul, hcb_a, one_pow, one_mul]
    have hcb_m : (c ^ b) ^ m = c ^ b :=
      (hpow_mod m).trans (hm_mod ▸ (hpow_mod 1).symm.trans (pow_one _))
    have hpow_b : (c * (c ^ m)⁻¹) ^ b = 1 := by
      rw [mul_pow, inv_pow, ← pow_mul, mul_comm m b, pow_mul, hcb_m, mul_inv_cancel]
    exact hcop_bp.coprime_dvd_left (orderOf_dvd_of_pow_eq_one hpow_b)
  refine ⟨fun h ↦ h ▸ hc_mem, fun hd ↦ ?_⟩
  have hq_u : (pPrimaryClassProj p E c).1 * d.1⁻¹ ∈ primeToPClassSubgroup p E := by
    have heq : (pPrimaryClassProj p E c).1 * d.1⁻¹ =
        (c * (pPrimaryClassProj p E c).1⁻¹)⁻¹ * (c * d.1⁻¹) := by group
    exact heq ▸ mul_mem (inv_mem hc_mem) hd
  exact Subtype.ext (mul_inv_eq_one.mp (eq_one_of_mem_pPrimary_of_mem_primeToP
    (mul_mem (pPrimaryClassProj p E c).2 (inv_mem d.2)) hq_u))

/-- `pPrimaryClassProj` acts as the identity on elements already in `pPrimaryClassSubgroup`. -/
@[simp]
theorem pPrimaryClassProj_coe (p : ℕ) [Fact p.Prime] {E : Type*} [Field E] [NumberField E]
    (d : pPrimaryClassSubgroup p E) : pPrimaryClassProj p E d.1 = d :=
  pPrimaryClassProj_eq_iff.mpr (by simp [(primeToPClassSubgroup p E).one_mem])

/-- Any group homomorphism between ideal class groups commutes with `pPrimaryClassProj`. -/
theorem pPrimaryClassProj_commutes_monoidHom (p : ℕ) [Fact p.Prime] {E₁ E₂ : Type*}
    [Field E₁] [NumberField E₁] [Field E₂] [NumberField E₂]
    (f : ClassGroup (𝓞 E₁) →* ClassGroup (𝓞 E₂)) (c : ClassGroup (𝓞 E₁)) :
    (pPrimaryClassProj p E₂ (f c)).1 = f (pPrimaryClassProj p E₁ c).1 := by
  have hf_p : f (pPrimaryClassProj p E₁ c).1 ∈ pPrimaryClassSubgroup p E₂ := by
    rcases (pPrimaryClassProj p E₁ c).2 with ⟨k, hk⟩
    exact ⟨k, by rw [← map_pow, hk, map_one]⟩
  have hproj : pPrimaryClassProj p E₂ (f c) = ⟨f (pPrimaryClassProj p E₁ c).1, hf_p⟩ := by
    rw [pPrimaryClassProj_eq_iff]
    change f c * (f (pPrimaryClassProj p E₁ c).1)⁻¹ ∈ primeToPClassSubgroup p E₂
    rw [← map_inv, ← map_mul]
    exact (pPrimaryClassProj_eq_iff.mp rfl).coprime_dvd_left (orderOf_map_dvd f _)
  exact congrArg Subtype.val hproj

/-- Additive wrapper for the $p$-primary ideal class group
$A_m = \mathrm{Cl}(\mathcal{O}_{F_m})[p^\infty]$ at layer $m$ of a $\mathbb{Z}_p$-extension
$L / F$, indexed by $\kappa : \mathrm{Gal}(L / F) \simeq_{\mathrm{top}}^* \mathbb{Z}_p$. -/
@[ext]
structure zpLayerPClassGroup (p : ℕ) [Fact p.Prime] (F L : Type*) [Field F]
    [Field L] [Algebra F L] [IsZpExtension p F L]
    (_ : Gal(L/F) ≃ₜ* Multiplicative ℤ_[p]) (m : ℕ) where
  /-- Construct an element of `zpLayerPClassGroup` from an additive $p$-primary ideal class. -/
  ofClass ::
  /-- Underlying additive $p$-primary ideal class in `ClassGroup (𝓞 (zpLayer p F L m))`. -/
  toClass : Additive (pPrimaryClassSubgroup p (zpLayer p F L m))

private def zpLayerPClassEquivRaw (p : ℕ) [Fact p.Prime] (F L : Type*) [Field F]
    [Field L] [Algebra F L] [IsZpExtension p F L]
    (κ : Gal(L/F) ≃ₜ* Multiplicative ℤ_[p]) (m : ℕ) :
    zpLayerPClassGroup p F L κ m ≃ Additive (pPrimaryClassSubgroup p (zpLayer p F L m)) :=
  ⟨zpLayerPClassGroup.toClass, zpLayerPClassGroup.ofClass, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Additive commutative group structure on `zpLayerPClassGroup`. -/
@[instance_reducible]
def zpLayerPClassAddCommGroup (p : ℕ) [Fact p.Prime] (F L : Type*) [Field F]
    [Field L] [Algebra F L] [IsZpExtension p F L]
    (κ : Gal(L/F) ≃ₜ* Multiplicative ℤ_[p]) (m : ℕ) :
    AddCommGroup (zpLayerPClassGroup p F L κ m) :=
  (zpLayerPClassEquivRaw p F L κ m).addCommGroup

attribute [instance] zpLayerPClassAddCommGroup

/-- Zero and addition on `zpLayerPClassGroup` act on the underlying additive class. -/
@[simp]
theorem zpLayerPClassGroup.toClass_zero (p : ℕ) [Fact p.Prime] (F L : Type*) [Field F]
    [Field L] [Algebra F L] [IsZpExtension p F L]
    (κ : Gal(L/F) ≃ₜ* Multiplicative ℤ_[p]) (m : ℕ) :
    (0 : zpLayerPClassGroup p F L κ m).toClass = 0 := by rfl

/-- Addition in `zpLayerPClassGroup` adds the underlying additive classes. -/
@[simp]
theorem zpLayerPClassGroup.toClass_add (p : ℕ) [Fact p.Prime] (F L : Type*) [Field F]
    [Field L] [Algebra F L] [IsZpExtension p F L]
    (κ : Gal(L/F) ≃ₜ* Multiplicative ℤ_[p]) (m : ℕ) (a b : zpLayerPClassGroup p F L κ m) :
    (a + b).toClass = a.toClass + b.toClass := by rfl

/-- Finiteness of `zpLayerPClassGroup` at every finite layer $m$. -/
theorem finite_zpLayerPClassGroup (p : ℕ) [Fact p.Prime] (F L : Type*) [Field F] [NumberField F]
    [Field L] [Algebra F L] [IsZpExtension p F L]
    (κ : Gal(L/F) ≃ₜ* Multiplicative ℤ_[p]) (m : ℕ) :
    Finite (zpLayerPClassGroup p F L κ m) :=
  Finite.of_equiv _ (zpLayerPClassEquivRaw p F L κ m).symm

/-- The cardinality of `zpLayerPClassGroup p F L κ m` is $p^{v_p(h(F_m))}$. -/
theorem natCard_zpLayerPClassGroup (p : ℕ) [Fact p.Prime] (F L : Type*) [Field F] [NumberField F]
    [Field L] [Algebra F L] [IsZpExtension p F L]
    (κ : Gal(L/F) ≃ₜ* Multiplicative ℤ_[p]) (m : ℕ) :
    Nat.card (zpLayerPClassGroup p F L κ m) =
      p ^ padicValNat p (NumberField.classNumber (zpLayer p F L m)) :=
  (Nat.card_congr (zpLayerPClassEquivRaw p F L κ m)).trans
    ((Nat.card_congr Additive.toMul).trans (natCard_pPrimaryClassSubgroup p (zpLayer p F L m)))

private lemma exp_nsmul_eq_zero_zpLayerPClassGroup (p : ℕ) [Fact p.Prime] (F L : Type*) [Field F]
    [NumberField F] [Field L] [Algebra F L] [IsZpExtension p F L]
    (κ : Gal(L/F) ≃ₜ* Multiplicative ℤ_[p]) (m : ℕ) (a : zpLayerPClassGroup p F L κ m) :
    (p ^ padicValNat p (NumberField.classNumber (zpLayer p F L m))) • a = 0 := by
  have : Finite (zpLayerPClassGroup p F L κ m) := finite_zpLayerPClassGroup p F L κ m
  let : Fintype (zpLayerPClassGroup p F L κ m) := Fintype.ofFinite _
  rw [← natCard_zpLayerPClassGroup p F L κ m, Nat.card_eq_fintype_card]
  exact card_nsmul_eq_zero

@[instance_reducible]
private def padicIntModuleOfPowSMulZero (p : ℕ) [Fact p.Prime] {M : Type*} [AddCommGroup M]
    (e : ℕ) (he : ∀ a : M, (p ^ e) • a = 0) : Module ℤ_[p] M :=
  let _ : Module (ZMod (p ^ e)) M := AddCommGroup.zmodModule he
  Module.compHom M (PadicInt.toZModPow e)

private lemma padicIntModule_smul_eq_toZModPow_of_le (p : ℕ) [hp : Fact p.Prime] {M : Type*}
    [AddCommGroup M] {e K : ℕ} (he : ∀ a : M, (p ^ e) • a = 0) (hle : e ≤ K) (z : ℤ_[p])
    (a : M) :
    @HSMul.hSMul ℤ_[p] M M (@instHSMul ℤ_[p] M (padicIntModuleOfPowSMulZero p e he).toSMul) z a =
      (z.toZModPow K).val • a := by
  let : Module (ZMod (p ^ e)) M := AddCommGroup.zmodModule he
  have : NeZero (p ^ e) := ⟨pow_ne_zero e hp.out.ne_zero⟩
  have hdvd : p ^ e ∣ p ^ K := pow_dvd_pow p hle
  have hcast : ZMod.castHom hdvd (ZMod (p ^ e)) (z.toZModPow K) = z.toZModPow e :=
    PadicInt.cast_toZModPow e K hle z
  have hnat : (((z.toZModPow K).val : ℕ) : ZMod (p ^ e)) = z.toZModPow e := by
    rw [← hcast, ← map_natCast (ZMod.castHom hdvd (ZMod (p ^ e))), ZMod.natCast_zmod_val]
  calc @HSMul.hSMul ℤ_[p] M M (@instHSMul ℤ_[p] M (padicIntModuleOfPowSMulZero p e he).toSMul) z a
      = z.toZModPow e • a := rfl
    _ = (((z.toZModPow K).val : ℕ) : ZMod (p ^ e)) • a := by rw [hnat]
    _ = (z.toZModPow K).val • a := Nat.cast_smul_eq_nsmul (ZMod (p ^ e)) _ a

/-- Induced Galois action of `Gal(E/F)` on the $p$-primary ideal class group of $E$. -/
def classGroupGalAct {p : ℕ} {F E : Type*} [Field F] [Field E]
    [Algebra F E] (σ : Gal(E/F)) : pPrimaryClassSubgroup p E ≃* pPrimaryClassSubgroup p E where
  toFun c := ⟨σ.toRingEquiv.classGroupEquiv c.1,
    let ⟨k, hk⟩ := c.2
    ⟨k, by rw [← map_pow, hk, map_one]⟩⟩
  invFun c := ⟨σ.symm.toRingEquiv.classGroupEquiv c.1,
    let ⟨k, hk⟩ := c.2
    ⟨k, by rw [← map_pow, hk, map_one]⟩⟩
  left_inv c := Subtype.ext (by
    change σ.toRingEquiv.symm.classGroupEquiv (σ.toRingEquiv.classGroupEquiv c.1) = c.1
    rw [← RingEquiv.classGroupEquiv_symm]
    exact σ.toRingEquiv.classGroupEquiv.symm_apply_apply c.1)
  right_inv c := Subtype.ext (by
    change σ.toRingEquiv.classGroupEquiv (σ.toRingEquiv.symm.classGroupEquiv c.1) = c.1
    rw [← RingEquiv.classGroupEquiv_symm]
    exact σ.toRingEquiv.classGroupEquiv.apply_symm_apply c.1)
  map_mul' a b := Subtype.ext (map_mul σ.toRingEquiv.classGroupEquiv a.1 b.1)

/-- Coercion of `classGroupGalAct` to `ClassGroup (𝓞 E)`. -/
@[simp]
theorem classGroupGalAct_coe {p : ℕ} {F E : Type*} [Field F] [Field E]
    [Algebra F E] (σ : Gal(E/F)) (c : pPrimaryClassSubgroup p E) :
    (classGroupGalAct σ c).1 = σ.toRingEquiv.classGroupEquiv c.1 := by rfl

private lemma classGroupGalAct_one {p : ℕ} {F E : Type*} [Field F] [Field E]
    [Algebra F E] (c : pPrimaryClassSubgroup p E) : classGroupGalAct (1 : Gal(E/F)) c = c := by
  refine Subtype.ext ?_
  change (RingEquiv.refl E).classGroupEquiv c.1 = c.1
  rw [RingEquiv.classGroupEquiv_refl, MulEquiv.refl_apply]

private lemma classGroupGalAct_mul {p : ℕ} {F E : Type*} [Field F] [Field E]
    [Algebra F E] (σ τ : Gal(E/F)) (c : pPrimaryClassSubgroup p E) :
    classGroupGalAct (σ * τ) c = classGroupGalAct σ (classGroupGalAct τ c) := by
  refine Subtype.ext ?_
  change (τ.toRingEquiv.trans σ.toRingEquiv).classGroupEquiv c.1 =
    σ.toRingEquiv.classGroupEquiv (τ.toRingEquiv.classGroupEquiv c.1)
  rw [RingEquiv.classGroupEquiv_trans, MulEquiv.trans_apply]

/-- Canonical generator $\gamma_m \in \mathrm{Gal}(F_m / F)$ induced by $\kappa^{-1}(1)$. -/
def zpLayerCanonicalGen (p : ℕ) [Fact p.Prime] (F L : Type*) [Field F] [Field L]
    [Algebra F L] [IsZpExtension p F L] (κ : Gal(L/F) ≃ₜ* Multiplicative ℤ_[p]) (m : ℕ) :
    Gal(↥(zpLayer p F L m)/F) :=
  AlgEquiv.restrictNormalHom (zpLayer p F L m) (κ.symm (Multiplicative.ofAdd 1))

/-- Definitional expansion of `zpLayerCanonicalGen`. -/
theorem zpLayerCanonicalGen_def (p : ℕ) [Fact p.Prime] (F L : Type*) [Field F] [Field L]
    [Algebra F L] [IsZpExtension p F L] (κ : Gal(L/F) ≃ₜ* Multiplicative ℤ_[p]) (m : ℕ) :
    zpLayerCanonicalGen p F L κ m =
      AlgEquiv.restrictNormalHom (zpLayer p F L m) (κ.symm (Multiplicative.ofAdd 1)) := by rfl

private lemma zpLayerCanonicalGen_pow_eq_one (p : ℕ) [Fact p.Prime] (F L : Type*) [Field F]
    [Field L] [Algebra F L] [IsZpExtension p F L] (κ : Gal(L/F) ≃ₜ* Multiplicative ℤ_[p])
    (m : ℕ) : (zpLayerCanonicalGen p F L κ m) ^ (p ^ m) = 1 := by
  rw [zpLayerCanonicalGen, ← map_pow]
  have hmem : (κ.symm (Multiplicative.ofAdd 1)) ^ (p ^ m) ∈ zpGaloisLevel p F L m := by
    rw [mem_zpGaloisLevel_iff_of_equiv p F L κ, map_pow, κ.apply_symm_apply, toAdd_pow,
      toAdd_ofAdd, nsmul_eq_mul, mul_one, Nat.cast_pow]
  have hfix : (κ.symm (Multiplicative.ofAdd 1)) ^ (p ^ m) ∈ (zpLayer p F L m).fixingSubgroup :=
    (fixingSubgroup_zpLayer p F L m).symm ▸ hmem
  ext x
  exact (AlgEquiv.restrictNormal_commutes _ (zpLayer p F L m) x).trans (hfix x)

private lemma zpLayerCanonicalGen_pow_mod (p : ℕ) [Fact p.Prime] (F L : Type*) [Field F]
    [Field L] [Algebra F L] [IsZpExtension p F L] (κ : Gal(L/F) ≃ₜ* Multiplicative ℤ_[p])
    (m k : ℕ) :
    zpLayerCanonicalGen p F L κ m ^ (k % p ^ m) = zpLayerCanonicalGen p F L κ m ^ k := by
  conv_rhs => rw [← Nat.div_add_mod k (p ^ m)]
  rw [pow_add, pow_mul, zpLayerCanonicalGen_pow_eq_one p F L κ m, one_pow, one_mul]

/-- The canonical generator `zpLayerCanonicalGen p F L κ m` has exact order $p^m$. -/
theorem orderOf_zpLayerCanonicalGen (p : ℕ) [hp : Fact p.Prime] (F L : Type*) [Field F]
    [Field L] [Algebra F L] [IsZpExtension p F L] (κ : Gal(L/F) ≃ₜ* Multiplicative ℤ_[p])
    (m : ℕ) :
    orderOf (zpLayerCanonicalGen p F L κ m) = p ^ m := by
  refine (orderOf_eq_iff (pow_pos hp.out.pos m)).mpr ⟨zpLayerCanonicalGen_pow_eq_one p F L κ m, ?_⟩
  intro r hr_lt hr_pos hpow
  rw [zpLayerCanonicalGen, ← map_pow] at hpow
  have hfix : (κ.symm (Multiplicative.ofAdd 1)) ^ r ∈ (zpLayer p F L m).fixingSubgroup := by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    exact (AlgEquiv.restrictNormal_commutes _ (zpLayer p F L m) ⟨x, hx⟩).symm.trans
      (congrArg Subtype.val (AlgEquiv.ext_iff.mp hpow ⟨x, hx⟩))
  rw [fixingSubgroup_zpLayer] at hfix
  change (κ.symm (Multiplicative.ofAdd 1)) ^ r ∈ zpGaloisLevel p F L m at hfix
  rw [mem_zpGaloisLevel_iff_of_equiv p F L κ, map_pow,
    κ.apply_symm_apply, toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, mul_one] at hfix
  rcases hfix with ⟨z, hz⟩
  have : NeZero (p ^ m) := ⟨pow_ne_zero m hp.out.ne_zero⟩
  have hmod : (r : ZMod (p ^ m)) = 0 := by
    have hmem : (r : ℤ_[p]) ∈ RingHom.ker (PadicInt.toZModPow m) := by
      rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
      exact ⟨z, hz⟩
    rw [RingHom.mem_ker, map_natCast] at hmem
    exact hmem
  exact absurd (Nat.le_of_dvd hr_pos ((ZMod.natCast_eq_zero_iff r (p ^ m)).mp hmod))
    (not_le.mpr hr_lt)

@[instance_reducible]
private def zpLayerPadicModule (p : ℕ) [Fact p.Prime] (F L : Type*) [Field F] [NumberField F]
    [Field L] [Algebra F L] [IsZpExtension p F L] (κ : Gal(L/F) ≃ₜ* Multiplicative ℤ_[p])
    (m : ℕ) : Module ℤ_[p] (zpLayerPClassGroup p F L κ m) :=
  padicIntModuleOfPowSMulZero p
    (padicValNat p (NumberField.classNumber (zpLayer p F L m)))
    (exp_nsmul_eq_zero_zpLayerPClassGroup p F L κ m)

private def zpLayerActPow (p : ℕ) [Fact p.Prime] (F L : Type*) [Field F]
    [Field L] [Algebra F L] [IsZpExtension p F L] (κ : Gal(L/F) ≃ₜ* Multiplicative ℤ_[p])
    (m k : ℕ) (a : zpLayerPClassGroup p F L κ m) : zpLayerPClassGroup p F L κ m :=
  ⟨Additive.ofMul (classGroupGalAct (zpLayerCanonicalGen p F L κ m ^ k)
    (Additive.toMul a.toClass))⟩

private def zpLayerActLin (p : ℕ) [Fact p.Prime] (F L : Type*) [Field F] [NumberField F]
    [Field L] [Algebra F L] [IsZpExtension p F L] (κ : Gal(L/F) ≃ₜ* Multiplicative ℤ_[p])
    (m k : ℕ) :
    let _ := zpLayerPadicModule p F L κ m
    zpLayerPClassGroup p F L κ m →ₗ[ℤ_[p]] zpLayerPClassGroup p F L κ m :=
  let _ : Module ℤ_[p] (zpLayerPClassGroup p F L κ m) := zpLayerPadicModule p F L κ m
  let fAdd : zpLayerPClassGroup p F L κ m →+ zpLayerPClassGroup p F L κ m :=
    AddMonoidHom.mk' (zpLayerActPow p F L κ m k) fun a b ↦ zpLayerPClassGroup.ext (by
      change Additive.ofMul (classGroupGalAct (zpLayerCanonicalGen p F L κ m ^ k)
        (Additive.toMul a.toClass * Additive.toMul b.toClass)) = _
      rw [map_mul]
      rfl)
  { toFun := fAdd
    map_add' := fAdd.map_add
    map_smul' := fun z a ↦ by
      rw [RingHom.id_apply, padicIntModule_smul_eq_toZModPow_of_le p
          (exp_nsmul_eq_zero_zpLayerPClassGroup p F L κ m) le_rfl z (fAdd a),
        padicIntModule_smul_eq_toZModPow_of_le p
          (exp_nsmul_eq_zero_zpLayerPClassGroup p F L κ m) le_rfl z a]
      exact map_nsmul fAdd (z.toZModPow _).val a }

private def zpLayerActMonoidHom (p : ℕ) [hp : Fact p.Prime] (F L : Type*) [Field F]
    [NumberField F] [Field L] [Algebra F L] [IsZpExtension p F L]
    (κ : Gal(L/F) ≃ₜ* Multiplicative ℤ_[p]) (m : ℕ) :
    let _ := zpLayerPadicModule p F L κ m
    Multiplicative (ZMod (p ^ m)) →* Module.End ℤ_[p] (zpLayerPClassGroup p F L κ m) :=
  let _ : Module ℤ_[p] (zpLayerPClassGroup p F L κ m) := zpLayerPadicModule p F L κ m
  { toFun := fun g ↦ zpLayerActLin p F L κ m g.toAdd.val
    map_one' := by
      have : NeZero (p ^ m) := ⟨pow_ne_zero m hp.out.ne_zero⟩
      ext a : 1
      apply zpLayerPClassGroup.ext
      change Additive.ofMul
        (classGroupGalAct (zpLayerCanonicalGen p F L κ m ^ (0 : ZMod (p ^ m)).val) _) = a.toClass
      rw [ZMod.val_zero, pow_zero, classGroupGalAct_one]
      rfl
    map_mul' := fun g1 g2 ↦ by
      have : NeZero (p ^ m) := ⟨pow_ne_zero m hp.out.ne_zero⟩
      let γ := zpLayerCanonicalGen p F L κ m
      have hadd : (g1 * g2).toAdd = (((g1.toAdd.val + g2.toAdd.val : ℕ) : ZMod (p ^ m))) := by
        rw [toAdd_mul]
        push_cast
        rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      ext a : 1
      apply zpLayerPClassGroup.ext
      rw [hadd]
      change Additive.ofMul (classGroupGalAct (γ ^ (((g1.toAdd.val + g2.toAdd.val : ℕ) :
        ZMod (p ^ m)).val)) _) =
        Additive.ofMul (classGroupGalAct (γ ^ g1.toAdd.val)
          (classGroupGalAct (γ ^ g2.toAdd.val) _))
      rw [ZMod.val_natCast, ← classGroupGalAct_mul, ← pow_add,
        zpLayerCanonicalGen_pow_mod p F L κ m] }

private def zpLayerGroupRingHom (p : ℕ) [Fact p.Prime] (F L : Type*) [Field F]
    [NumberField F] [Field L] [Algebra F L] [IsZpExtension p F L]
    (κ : Gal(L/F) ≃ₜ* Multiplicative ℤ_[p]) (m : ℕ) :
    let _ := zpLayerPadicModule p F L κ m
    MonoidAlgebra ℤ_[p] (Multiplicative (ZMod (p ^ m))) →+*
      Module.End ℤ_[p] (zpLayerPClassGroup p F L κ m) :=
  let _ : Module ℤ_[p] (zpLayerPClassGroup p F L κ m) := zpLayerPadicModule p F L κ m
  (MonoidAlgebra.lift ℤ_[p] (Module.End ℤ_[p] (zpLayerPClassGroup p F L κ m))
    (Multiplicative (ZMod (p ^ m))) (zpLayerActMonoidHom p F L κ m)).toRingHom

private lemma zpLayerGroupRingHom_single (p : ℕ) [Fact p.Prime] (F L : Type*) [Field F]
    [NumberField F] [Field L] [Algebra F L] [IsZpExtension p F L]
    (κ : Gal(L/F) ≃ₜ* Multiplicative ℤ_[p]) (m : ℕ)
    (g : Multiplicative (ZMod (p ^ m))) (z : ℤ_[p]) (a : zpLayerPClassGroup p F L κ m) :
    (zpLayerGroupRingHom p F L κ m (MonoidAlgebra.single g z)) a =
      @HSMul.hSMul ℤ_[p] _ _ (@instHSMul ℤ_[p] _ (zpLayerPadicModule p F L κ m).toSMul) z
        (zpLayerActPow p F L κ m g.toAdd.val a) := by
  let : Module ℤ_[p] (zpLayerPClassGroup p F L κ m) := zpLayerPadicModule p F L κ m
  change ((MonoidAlgebra.lift ℤ_[p] (Module.End ℤ_[p] (zpLayerPClassGroup p F L κ m))
    (Multiplicative (ZMod (p ^ m)))
    (zpLayerActMonoidHom p F L κ m)) (MonoidAlgebra.single g z)) a = _
  rw [MonoidAlgebra.lift_single, LinearMap.smul_apply]
  rfl

/-- Canonical Iwasawa $\mathbb{Z}_p\llbracket X \rrbracket$-module structure on
`zpLayerPClassGroup p F L κ m`, where $1 + X$ acts via `zpLayerCanonicalGen`. -/
@[instance_reducible]
def zpLayerPClassModule (p : ℕ) [Fact p.Prime] (F L : Type*) [Field F] [NumberField F]
    [Field L] [Algebra F L] [IsZpExtension p F L]
    (κ : Gal(L/F) ≃ₜ* Multiplicative ℤ_[p]) (m : ℕ) :
    Module ℤ_[p]⟦X⟧ (zpLayerPClassGroup p F L κ m) :=
  let _ : Module ℤ_[p] (zpLayerPClassGroup p F L κ m) := zpLayerPadicModule p F L κ m
  have hp_mem : (p : ℤ_[p]) ∈ IsLocalRing.maximalIdeal ℤ_[p] :=
    (IsLocalRing.mem_maximalIdeal _).mpr (PadicInt.p_nonunit (p := p))
  Module.compHom (zpLayerPClassGroup p F L κ m)
    ((zpLayerGroupRingHom p F L κ m).comp (TauCeti.Iwasawa.levelCoordinate hp_mem m).toRingHom)

attribute [instance] zpLayerPClassModule

/-- Scalar multiplication by $(1 + X)^k \in \mathbb{Z}_p\llbracket X \rrbracket$ on
`zpLayerPClassGroup p F L κ m` coincides with the Galois action of $\gamma_m^k$. -/
theorem one_add_X_pow_smul_zpLayerPClassGroup (p : ℕ) [Fact p.Prime] (F L : Type*)
    [Field F] [NumberField F] [Field L] [Algebra F L] [IsZpExtension p F L]
    (κ : Gal(L/F) ≃ₜ* Multiplicative ℤ_[p]) (m k : ℕ) (a : zpLayerPClassGroup p F L κ m) :
    ((1 + PowerSeries.X : ℤ_[p]⟦X⟧) ^ k) • a =
      ⟨Additive.ofMul (classGroupGalAct (zpLayerCanonicalGen p F L κ m ^ k)
        (Additive.toMul a.toClass))⟩ := by
  have hp_mem : (p : ℤ_[p]) ∈ IsLocalRing.maximalIdeal ℤ_[p] :=
    (IsLocalRing.mem_maximalIdeal _).mpr (PadicInt.p_nonunit (p := p))
  change (zpLayerGroupRingHom p F L κ m
    (TauCeti.Iwasawa.levelCoordinate hp_mem m ((1 + PowerSeries.X) ^ k))) a = _
  rw [TauCeti.Iwasawa.levelCoordinate_one_add_X_pow, zpLayerGroupRingHom_single]
  let : Module ℤ_[p] (zpLayerPClassGroup p F L κ m) := zpLayerPadicModule p F L κ m
  change (1 : ℤ_[p]) • zpLayerActPow p F L κ m _ a = _
  rw [one_smul]
  apply zpLayerPClassGroup.ext
  have : NeZero (p ^ m) := ⟨pow_ne_zero m (Fact.out : p.Prime).ne_zero⟩
  change Additive.ofMul (classGroupGalAct
    (zpLayerCanonicalGen p F L κ m ^ ((k : ZMod (p ^ m)).val)) _) = _
  rw [ZMod.val_natCast, zpLayerCanonicalGen_pow_mod p F L κ m]

private lemma classGroup_relNorm_classGroupMk {F₁ E₁ : Type*} [Field F₁] [NumberField F₁]
    [Field E₁] [NumberField E₁] [Algebra F₁ E₁] [Module.Finite (𝓞 F₁) (𝓞 E₁)]
    (P : HeightOneSpectrum (𝓞 E₁)) :
    ClassGroup.relNorm (𝓞 F₁) P.classGroupMk =
      (P.under (𝓞 F₁)).classGroupMk ^ P.asIdeal.inertiaDeg (𝓞 F₁) := by
  have : P.asIdeal.IsMaximal := P.isMaximal
  have : (P.under (𝓞 F₁)).asIdeal.IsMaximal := (P.under (𝓞 F₁)).isMaximal
  have : P.asIdeal.LiesOver (P.under (𝓞 F₁)).asIdeal := Ideal.LiesOver.mk rfl
  rw [P.classGroupMk_eq_mk0, ClassGroup.relNorm_mk0, (P.under (𝓞 F₁)).classGroupMk_eq_mk0,
    ← map_pow]
  refine congrArg ClassGroup.mk0 (Subtype.ext ?_)
  rw [Ideal.coe_relNorm0, SubmonoidClass.coe_pow]
  exact Ideal.relNorm_eq_pow_of_isMaximal P.asIdeal (P.under (𝓞 F₁)).asIdeal

private lemma classGroup_relNorm_commutes_ringEquiv {F₁ E₁ F₂ E₂ : Type*} [Field F₁]
    [NumberField F₁] [Field E₁] [NumberField E₁] [Algebra F₁ E₁] [Field F₂] [NumberField F₂]
    [Field E₂] [NumberField E₂] [Algebra F₂ E₂] (eF : F₁ ≃+* F₂) (eE : E₁ ≃+* E₂)
    (hcomm : ∀ x : F₁, eE (algebraMap F₁ E₁ x) = algebraMap F₂ E₂ (eF x))
    (c : ClassGroup (𝓞 E₁)) :
    eF.classGroupEquiv (ClassGroup.relNorm (𝓞 F₁) c) =
      ClassGroup.relNorm (𝓞 F₂) (eE.classGroupEquiv c) := by
  have hgen : Subgroup.closure (Set.range
      (HeightOneSpectrum.classGroupMk : HeightOneSpectrum (𝓞 E₁) → ClassGroup (𝓞 E₁))) = ⊤ := by
    obtain ⟨T, _, hT⟩ := ClassGroup.exists_finite_closure_classGroupMk_image_eq_top (R := 𝓞 E₁)
    exact top_unique (hT ▸ Subgroup.closure_mono (Set.image_subset_range _ T))
  let lhsHom : ClassGroup (𝓞 E₁) →* ClassGroup (𝓞 F₂) :=
    eF.classGroupEquiv.toMonoidHom.comp (ClassGroup.relNorm (𝓞 F₁))
  let rhsHom : ClassGroup (𝓞 E₁) →* ClassGroup (𝓞 F₂) :=
    (ClassGroup.relNorm (𝓞 F₂)).comp eE.classGroupEquiv.toMonoidHom
  have hsub : Set.range (HeightOneSpectrum.classGroupMk (R := 𝓞 E₁)) ⊆
      (lhsHom.eqLocus rhsHom : Set (ClassGroup (𝓞 E₁))) := by
    rintro _ ⟨P, rfl⟩
    let fOF : 𝓞 F₁ ≃+* 𝓞 F₂ := RingOfIntegers.mapRingEquiv eF
    let fOE : 𝓞 E₁ ≃+* 𝓞 E₂ := RingOfIntegers.mapRingEquiv eE
    have hf_comm : ∀ r : 𝓞 F₁, fOE (algebraMap (𝓞 F₁) (𝓞 E₁) r) =
        algebraMap (𝓞 F₂) (𝓞 E₂) (fOF r) := fun r ↦
      RingOfIntegers.coe_injective (hcomm (r : F₁))
    let P2 : HeightOneSpectrum (𝓞 E₂) :=
      ⟨P.asIdeal.map fOE.toRingHom, Ideal.map_isPrime_of_equiv fOE,
        (Ideal.map_eq_bot_iff_of_injective fOE.injective).not.mpr P.ne_bot⟩
    let p1 : HeightOneSpectrum (𝓞 F₁) := P.under (𝓞 F₁)
    let p2 : HeightOneSpectrum (𝓞 F₂) := P2.under (𝓞 F₂)
    have hp2_eq : p2.asIdeal = p1.asIdeal.map fOF.toRingHom := by
      ext y
      obtain ⟨x, rfl⟩ := fOF.surjective y
      change algebraMap (𝓞 F₂) (𝓞 E₂) (fOF x) ∈ P.asIdeal.map fOE.toRingHom ↔
        fOF x ∈ p1.asIdeal.map fOF.toRingHom
      rw [← hf_comm x, Ideal.mem_map_iff_of_surjective fOE.toRingHom fOE.surjective,
        Ideal.mem_map_iff_of_surjective fOF.toRingHom fOF.surjective]
      exact ⟨fun ⟨_, hz, heq⟩ ↦ ⟨x, Ideal.mem_comap.mpr (fOE.injective heq ▸ hz), rfl⟩,
        fun ⟨_, hz, heq⟩ ↦
          ⟨algebraMap (𝓞 F₁) (𝓞 E₁) x, Ideal.mem_comap.mp (fOF.injective heq ▸ hz), rfl⟩⟩
    have : P.asIdeal.IsMaximal := P.isMaximal
    have : P2.asIdeal.IsMaximal := P2.isMaximal
    have : p1.asIdeal.IsMaximal := p1.isMaximal
    have : p2.asIdeal.IsMaximal := p2.isMaximal
    have : P.asIdeal.LiesOver p1.asIdeal := Ideal.LiesOver.mk rfl
    have : P2.asIdeal.LiesOver p2.asIdeal := Ideal.LiesOver.mk rfl
    let qF := Ideal.quotientEquiv p1.asIdeal p2.asIdeal fOF hp2_eq
    let qE := Ideal.quotientEquiv P.asIdeal P2.asIdeal fOE rfl
    have hq_comm : (algebraMap (𝓞 F₂ ⧸ p2.asIdeal) (𝓞 E₂ ⧸ P2.asIdeal)).comp qF.toRingHom =
        qE.toRingHom.comp (algebraMap (𝓞 F₁ ⧸ p1.asIdeal) (𝓞 E₁ ⧸ P.asIdeal)) := by
      ext r
      change Ideal.Quotient.mk P2.asIdeal (algebraMap (𝓞 F₂) (𝓞 E₂) (fOF r)) =
        Ideal.Quotient.mk P2.asIdeal (fOE (algebraMap (𝓞 F₁) (𝓞 E₁) r))
      rw [hf_comm r]
    have hf_deg : P.asIdeal.inertiaDeg (𝓞 F₁) = P2.asIdeal.inertiaDeg (𝓞 F₂) := by
      rw [Ideal.inertiaDeg_eq_of_isMaximal p1.asIdeal P.asIdeal,
        Ideal.inertiaDeg_eq_of_isMaximal p2.asIdeal P2.asIdeal]
      exact Algebra.finrank_eq_of_equiv_equiv qF qE hq_comm
    have : Module.Finite (𝓞 F₁) (𝓞 E₁) := Module.Finite.of_restrictScalars_finite ℤ _ _
    have : Module.Finite (𝓞 F₂) (𝓞 E₂) := Module.Finite.of_restrictScalars_finite ℤ _ _
    have heE_P : eE.classGroupEquiv P.classGroupMk = P2.classGroupMk := by
      rw [P.classGroupMk_eq_mk0, RingEquiv.classGroupEquiv_mk0, P2.classGroupMk_eq_mk0]
      exact congrArg ClassGroup.mk0 (Subtype.ext rfl)
    have heF_p : eF.classGroupEquiv p1.classGroupMk = p2.classGroupMk := by
      rw [p1.classGroupMk_eq_mk0, RingEquiv.classGroupEquiv_mk0, p2.classGroupMk_eq_mk0]
      exact congrArg ClassGroup.mk0 (Subtype.ext hp2_eq.symm)
    change eF.classGroupEquiv (ClassGroup.relNorm (𝓞 F₁) P.classGroupMk) =
      ClassGroup.relNorm (𝓞 F₂) (eE.classGroupEquiv P.classGroupMk)
    rw [classGroup_relNorm_classGroupMk P, map_pow, heF_p, heE_P,
      classGroup_relNorm_classGroupMk P2, hf_deg]
  exact (hgen ▸ (Subgroup.closure_le (K := lhsHom.eqLocus rhsHom)).mpr hsub) (Subgroup.mem_top c)

/-- Restriction of `ClassGroup.relNorm` to $p$-primary ideal class subgroups. -/
def classGroupRelNormPPrimary (p : ℕ) {E₁ E₂ : Type*} [Field E₁] [NumberField E₁]
    [Field E₂] [NumberField E₂] [Algebra E₁ E₂] [Module.Finite (𝓞 E₁) (𝓞 E₂)] :
    pPrimaryClassSubgroup p E₂ →* pPrimaryClassSubgroup p E₁ where
  toFun c := ⟨ClassGroup.relNorm (𝓞 E₁) c.1,
    let ⟨k, hk⟩ := c.2
    ⟨k, by rw [← map_pow, hk, map_one]⟩⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' a b := Subtype.ext (map_mul _ a.1 b.1)

/-- Coercion of `classGroupRelNormPPrimary` to `ClassGroup (𝓞 E₁)`. -/
@[simp]
theorem classGroupRelNormPPrimary_coe (p : ℕ) {E₁ E₂ : Type*} [Field E₁] [NumberField E₁]
    [Field E₂] [NumberField E₂] [Algebra E₁ E₂] [Module.Finite (𝓞 E₁) (𝓞 E₂)]
    (c : pPrimaryClassSubgroup p E₂) :
    (classGroupRelNormPPrimary p c).1 = ClassGroup.relNorm (𝓞 E₁) c.1 := by rfl

/-- The $\mathbb{Z}_p\llbracket X \rrbracket$-linear relative norm homomorphism
$N_{n, m} : A_n \to A_m$ (`m ≤ n`) on $p$-primary ideal class groups along a
$\mathbb{Z}_p$-extension $L / F$. -/
def zpLayerPClassNorm (p : ℕ) [Fact p.Prime] (F L : Type*) [Field F] [NumberField F]
    [Field L] [Algebra F L] [IsZpExtension p F L]
    (κ : Gal(L/F) ≃ₜ* Multiplicative ℤ_[p]) {m n : ℕ} (hmn : m ≤ n) :
    zpLayerPClassGroup p F L κ n →ₗ[ℤ_[p]⟦X⟧] zpLayerPClassGroup p F L κ m := by
  let Fm := zpLayer p F L m
  let Fn := zpLayer p F L n
  let _ : Algebra Fm Fn :=
    (IntermediateField.inclusion ((zpLayer_le_zpLayer_iff p F L).mpr hmn)).toRingHom.toAlgebra
  have _ : IsScalarTower F Fm Fn := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : Module.Finite (𝓞 Fm) (𝓞 Fn) := Module.Finite.of_restrictScalars_finite ℤ _ _
  let mulHom : pPrimaryClassSubgroup p Fn →* pPrimaryClassSubgroup p Fm :=
    classGroupRelNormPPrimary p
  let addHom : zpLayerPClassGroup p F L κ n →+ zpLayerPClassGroup p F L κ m :=
    AddMonoidHom.mk' (fun a ↦ ⟨Additive.ofMul (mulHom (Additive.toMul a.toClass))⟩) fun a b ↦
      zpLayerPClassGroup.ext (by
        change Additive.ofMul (mulHom (Additive.toMul a.toClass * Additive.toMul b.toClass)) = _
        rw [map_mul]
        rfl)
  have hpadic : ∀ (z : ℤ_[p]) (a : zpLayerPClassGroup p F L κ n),
      addHom (@HSMul.hSMul ℤ_[p] _ _ (@instHSMul ℤ_[p] _ (zpLayerPadicModule p F L κ n).toSMul)
        z a) =
        @HSMul.hSMul ℤ_[p] _ _ (@instHSMul ℤ_[p] _ (zpLayerPadicModule p F L κ m).toSMul)
          z (addHom a) := fun z a ↦ by
    let em := padicValNat p (NumberField.classNumber Fm)
    let en := padicValNat p (NumberField.classNumber Fn)
    rw [padicIntModule_smul_eq_toZModPow_of_le p
        (exp_nsmul_eq_zero_zpLayerPClassGroup p F L κ n) (le_max_right em en) z a,
      padicIntModule_smul_eq_toZModPow_of_le p
        (exp_nsmul_eq_zero_zpLayerPClassGroup p F L κ m) (le_max_left em en) z (addHom a)]
    exact map_nsmul addHom (z.toZModPow (max em en)).val a
  have hpow_comm : ∀ (k : ℕ) (b : zpLayerPClassGroup p F L κ n),
      addHom (zpLayerActPow p F L κ n k b) = zpLayerActPow p F L κ m k (addHom b) := by
    intro k b
    refine zpLayerPClassGroup.ext (Additive.toMul.injective (Subtype.ext ?_))
    let σL := κ.symm (Multiplicative.ofAdd 1)
    let γn := zpLayerCanonicalGen p F L κ n
    let γm := zpLayerCanonicalGen p F L κ m
    have hcomm_k : ∀ x : Fm, (γn ^ k) (algebraMap Fm Fn x) =
        algebraMap Fm Fn ((γm ^ k) x) := fun x ↦ Fn.val.injective <| by
      have h1 : Fn.val ((γn ^ k) (algebraMap Fm Fn x)) = (σL ^ k) (Fm.val x) := by
        change (algebraMap Fn L) (((AlgEquiv.restrictNormalHom Fn σL) ^ k)
          (algebraMap Fm Fn x)) = (σL ^ k) (algebraMap Fm L x)
        rw [← map_pow]
        exact AlgEquiv.restrictNormal_commutes (σL ^ k) Fn (algebraMap Fm Fn x)
      have h2 : Fn.val (algebraMap Fm Fn ((γm ^ k) x)) = (σL ^ k) (Fm.val x) := by
        change (algebraMap Fm L) (((AlgEquiv.restrictNormalHom Fm σL) ^ k) x) =
          (σL ^ k) (algebraMap Fm L x)
        rw [← map_pow]
        exact AlgEquiv.restrictNormal_commutes (σL ^ k) Fm x
      exact h1.trans h2.symm
    exact (classGroup_relNorm_commutes_ringEquiv (γm ^ k).toRingEquiv (γn ^ k).toRingEquiv
      hcomm_k (Additive.toMul b.toClass).1).symm
  refine { toFun := addHom, map_add' := addHom.map_add, map_smul' := fun s a ↦ ?_ }
  have hp_mem : (p : ℤ_[p]) ∈ IsLocalRing.maximalIdeal ℤ_[p] :=
    (IsLocalRing.mem_maximalIdeal _).mpr (PadicInt.p_nonunit (p := p))
  change addHom ((zpLayerGroupRingHom p F L κ n (TauCeti.Iwasawa.levelCoordinate hp_mem n s)) a) =
    (zpLayerGroupRingHom p F L κ m (TauCeti.Iwasawa.levelCoordinate hp_mem m s)) (addHom a)
  rw [← TauCeti.Iwasawa.levelTransition_levelCoordinate hp_mem hmn s]
  generalize TauCeti.Iwasawa.levelCoordinate hp_mem n s = r
  induction r using MonoidAlgebra.induction_linear with
  | zero => simp
  | add r1 r2 hr1 hr2 => simp only [map_add, LinearMap.add_apply, hr1, hr2]
  | single g z =>
    have hg : g = Multiplicative.ofAdd ((g.toAdd.val : ℕ) : ZMod (p ^ n)) :=
      Multiplicative.toAdd.injective (ZMod.natCast_zmod_val g.toAdd).symm
    rw [hg, TauCeti.Iwasawa.levelTransition_apply, MonoidAlgebra.mapDomain_single]
    have ht : (FiniteQuotientTower.padicTower p).t hmn
        (Multiplicative.ofAdd ((g.toAdd.val : ℕ) : ZMod (p ^ n))) =
        Multiplicative.ofAdd ((g.toAdd.val : ℕ) : ZMod (p ^ m)) := by
      have h1 := TauCeti.Iwasawa.levelCoordinate_one_add_X_pow (O := ℤ_[p]) hp_mem n g.toAdd.val
      have h2 := TauCeti.Iwasawa.levelCoordinate_one_add_X_pow (O := ℤ_[p]) hp_mem m g.toAdd.val
      have htr := TauCeti.Iwasawa.levelTransition_levelCoordinate hp_mem hmn
        ((1 + PowerSeries.X : ℤ_[p]⟦X⟧) ^ g.toAdd.val)
      rw [h1, h2, TauCeti.Iwasawa.levelTransition_apply, MonoidAlgebra.mapDomain_single] at htr
      by_contra hne
      have hc := congrArg
        (fun f : MonoidAlgebra ℤ_[p] (Multiplicative (ZMod (p ^ m))) ↦
          f.coeff (Multiplicative.ofAdd ((g.toAdd.val : ℕ) : ZMod (p ^ m)))) htr
      rw [MonoidAlgebra.coeff_single, MonoidAlgebra.coeff_single, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (Ne.symm hne)] at hc
      exact one_ne_zero hc.symm
    rw [ht, zpLayerGroupRingHom_single, zpLayerGroupRingHom_single, hpadic]
    congr 1
    have : NeZero (p ^ n) := ⟨pow_ne_zero n (Fact.out : p.Prime).ne_zero⟩
    have : NeZero (p ^ m) := ⟨pow_ne_zero m (Fact.out : p.Prime).ne_zero⟩
    have hpow_n : zpLayerActPow p F L κ n (((g.toAdd.val : ℕ) : ZMod (p ^ n)).val) a =
        zpLayerActPow p F L κ n g.toAdd.val a := by
      rw [ZMod.natCast_zmod_val]
    have hpow_m : zpLayerActPow p F L κ m (((g.toAdd.val : ℕ) : ZMod (p ^ m)).val) (addHom a) =
        zpLayerActPow p F L κ m g.toAdd.val (addHom a) := by
      apply zpLayerPClassGroup.ext
      change Additive.ofMul (classGroupGalAct
        (zpLayerCanonicalGen p F L κ m ^ ((g.toAdd.val : ZMod (p ^ m)).val)) _) = _
      rw [ZMod.val_natCast, zpLayerCanonicalGen_pow_mod p F L κ m]
      rfl
    change addHom (zpLayerActPow p F L κ n _ a) = zpLayerActPow p F L κ m _ (addHom a)
    rw [toAdd_ofAdd, toAdd_ofAdd, hpow_n, hpow_m]
    exact hpow_comm g.toAdd.val a

/-- Underlying class evaluation of `zpLayerPClassNorm`. -/
theorem zpLayerPClassNorm_toClass (p : ℕ) [Fact p.Prime] (F L : Type*) [Field F] [NumberField F]
    [Field L] [Algebra F L] [IsZpExtension p F L]
    (κ : Gal(L/F) ≃ₜ* Multiplicative ℤ_[p]) {m n : ℕ} (hmn : m ≤ n)
    (a : zpLayerPClassGroup p F L κ n) :
    (let _ : Algebra (zpLayer p F L m) (zpLayer p F L n) :=
       (IntermediateField.inclusion ((zpLayer_le_zpLayer_iff p F L).mpr hmn)).toRingHom.toAlgebra
     have _ : Module.Finite (𝓞 (zpLayer p F L m)) (𝓞 (zpLayer p F L n)) :=
       Module.Finite.of_restrictScalars_finite ℤ _ _
     (zpLayerPClassNorm p F L κ hmn a).toClass =
       Additive.ofMul (classGroupRelNormPPrimary p (Additive.toMul a.toClass))) := by rfl

/-- The relative norm $N_{m, m}$ on `zpLayerPClassGroup p F L κ m` is the identity map. -/
@[simp]
theorem zpLayerPClassNorm_self (p : ℕ) [Fact p.Prime] (F L : Type*) [Field F] [NumberField F]
    [Field L] [Algebra F L] [IsZpExtension p F L]
    (κ : Gal(L/F) ≃ₜ* Multiplicative ℤ_[p]) (m : ℕ) (a : zpLayerPClassGroup p F L κ m) :
    zpLayerPClassNorm p F L κ (le_rfl : m ≤ m) a = a := by
  let Fm := zpLayer p F L m
  let : Algebra Fm Fm :=
    (IntermediateField.inclusion ((zpLayer_le_zpLayer_iff p F L).mpr le_rfl)).toRingHom.toAlgebra
  have : Module.Finite (𝓞 Fm) (𝓞 Fm) := Module.Finite.of_restrictScalars_finite ℤ _ _
  refine zpLayerPClassGroup.ext (Additive.toMul.injective (Subtype.ext ?_))
  change ClassGroup.relNorm (𝓞 Fm) (Additive.toMul a.toClass).1 = (Additive.toMul a.toClass).1
  obtain ⟨I, hI⟩ := ClassGroup.mk0_surjective (Additive.toMul a.toClass).1
  rw [← hI]
  have halg : algebraMap (𝓞 Fm) (𝓞 Fm) = RingHom.id (𝓞 Fm) :=
    RingHom.ext fun _ ↦ RingOfIntegers.ext rfl
  have hext : ClassGroup.extendedHom (𝓞 Fm) (𝓞 Fm) (ClassGroup.mk0 I) = ClassGroup.mk0 I := by
    rw [ClassGroup.extendedHom_mk0]
    refine congrArg ClassGroup.mk0 (Subtype.ext ?_)
    change (I : Ideal (𝓞 Fm)).map (algebraMap (𝓞 Fm) (𝓞 Fm)) = I
    rw [halg, Ideal.map_id]
  have hfin1 : Module.finrank (𝓞 Fm) (𝓞 Fm) = 1 :=
    (@Algebra.finrank_eq_of_equiv_equiv (𝓞 Fm) (𝓞 Fm) _ _ inferInstance (𝓞 Fm) (𝓞 Fm) _ _
      (Algebra.id (𝓞 Fm)) (RingEquiv.refl (𝓞 Fm)) (RingEquiv.refl (𝓞 Fm)) halg.symm).trans
      (@CommSemiring.finrank_self (𝓞 Fm) _)
  rw [← hext, ClassGroup.relNorm_extendedHom, hext, hfin1, pow_one]

/-- Functoriality $N_{l, k} \circ N_{m, l} = N_{m, k}$ of relative norms along $k \le l \le m$. -/
theorem zpLayerPClassNorm_comp (p : ℕ) [Fact p.Prime] (F L : Type*) [Field F] [NumberField F]
    [Field L] [Algebra F L] [IsZpExtension p F L]
    (κ : Gal(L/F) ≃ₜ* Multiplicative ℤ_[p]) {k l m : ℕ} (hkl : k ≤ l) (hlm : l ≤ m)
    (a : zpLayerPClassGroup p F L κ m) :
    zpLayerPClassNorm p F L κ hkl (zpLayerPClassNorm p F L κ hlm a) =
      zpLayerPClassNorm p F L κ (hkl.trans hlm) a := by
  let Fk := zpLayer p F L k
  let Fl := zpLayer p F L l
  let Fm := zpLayer p F L m
  let : Algebra Fk Fl :=
    (IntermediateField.inclusion ((zpLayer_le_zpLayer_iff p F L).mpr hkl)).toRingHom.toAlgebra
  let : Algebra Fl Fm :=
    (IntermediateField.inclusion ((zpLayer_le_zpLayer_iff p F L).mpr hlm)).toRingHom.toAlgebra
  let : Algebra Fk Fm :=
    (IntermediateField.inclusion
      ((zpLayer_le_zpLayer_iff p F L).mpr (hkl.trans hlm))).toRingHom.toAlgebra
  have : IsScalarTower Fk Fl Fm := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower (𝓞 Fk) (𝓞 Fl) (𝓞 Fm) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ RingOfIntegers.ext rfl
  have : Module.Finite (𝓞 Fk) (𝓞 Fl) := Module.Finite.of_restrictScalars_finite ℤ _ _
  have : Module.Finite (𝓞 Fl) (𝓞 Fm) := Module.Finite.of_restrictScalars_finite ℤ _ _
  have : Module.Finite (𝓞 Fk) (𝓞 Fm) := Module.Finite.of_restrictScalars_finite ℤ _ _
  refine zpLayerPClassGroup.ext (Additive.toMul.injective (Subtype.ext ?_))
  change ClassGroup.relNorm (𝓞 Fk) (ClassGroup.relNorm (𝓞 Fl) (Additive.toMul a.toClass).1) =
    ClassGroup.relNorm (𝓞 Fk) (Additive.toMul a.toClass).1
  obtain ⟨I, hI⟩ := ClassGroup.mk0_surjective (Additive.toMul a.toClass).1
  rw [← hI, ClassGroup.relNorm_mk0, ClassGroup.relNorm_mk0, ClassGroup.relNorm_mk0]
  refine congrArg ClassGroup.mk0 (Subtype.ext ?_)
  rw [Ideal.coe_relNorm0, Ideal.coe_relNorm0, Ideal.coe_relNorm0]
  exact Ideal.relNorm_relNorm (𝓞 Fk) (𝓞 Fl) (I : Ideal (𝓞 Fm))

end PPrimaryClassGroup

/-! ### 3. Universe-Polymorphic $p$-Hilbert Class Field Package -/

section PHilbertField

/-- Transport of Galoisness and finite-place unramifiedness across compatible ring isomorphisms of
number fields across arbitrary universes. -/
theorem isGalois_and_isUnramifiedAt_of_ringEquiv {K K' E E' : Type*} [Field K] [NumberField K]
    [Field K'] [NumberField K'] [Field E] [NumberField E] [Field E'] [NumberField E']
    [Algebra K E] [Algebra K' E'] [IsGalois K E]
    (eK : K ≃+* K') (eE : E ≃+* E')
    (hcomm : ∀ k : K, eE (algebraMap K E k) = algebraMap K' E' (eK k))
    (hur : ∀ w : HeightOneSpectrum (𝓞 E), Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal) :
    IsGalois K' E' ∧
      ∀ w' : HeightOneSpectrum (𝓞 E'), Algebra.IsUnramifiedAt (𝓞 K') w'.asIdeal := by
  have hcomp : (algebraMap K' E').comp eK.toRingHom = eE.toRingHom.comp (algebraMap K E) :=
    RingHom.ext fun k ↦ (hcomm k).symm
  have : Normal K' E' := Normal.of_equiv_equiv hcomp
  have : IsGalois K' E' := { to_isSeparable := inferInstance, to_normal := inferInstance }
  refine ⟨inferInstance, fun w' ↦ ?_⟩
  let fO : 𝓞 E ≃+* 𝓞 E' := RingOfIntegers.mapRingEquiv eE
  let w : HeightOneSpectrum (𝓞 E) :=
    ⟨Ideal.comap fO.toRingHom w'.asIdeal, Ideal.comap_isPrime fO.toRingHom w'.asIdeal,
      (Ideal.comap_mapRingEquiv_eq_bot_iff w'.asIdeal eE).not.mpr w'.ne_bot⟩
  have : w.asIdeal.IsMaximal := w.isMaximal
  have : w'.asIdeal.IsMaximal := w'.isMaximal
  have : Module.Finite (𝓞 K) (𝓞 E) := Module.Finite.of_restrictScalars_finite ℤ (𝓞 K) (𝓞 E)
  have : Module.Finite (𝓞 K') (𝓞 E') := Module.Finite.of_restrictScalars_finite ℤ (𝓞 K') (𝓞 E')
  have : IsGaloisGroup Gal(E/K) (𝓞 K) (𝓞 E) :=
    IsGaloisGroup.of_isIntegralClosure_tower Gal(E/K) ℤ ℚ K E (𝓞 K) (𝓞 E)
  have : IsGaloisGroup Gal(E'/K') (𝓞 K') (𝓞 E') :=
    IsGaloisGroup.of_isIntegralClosure_tower Gal(E'/K') ℤ ℚ K' E' (𝓞 K') (𝓞 E')
  have hw_inertia : w.asIdeal.inertia Gal(E/K) = ⊥ :=
    (Ideal.isUnramifiedAt_iff_inertia_eq_bot_of_isMaximal (G := Gal(E/K)) w.asIdeal).mp (hur w)
  rw [Ideal.isUnramifiedAt_iff_inertia_eq_bot_of_isMaximal (G := Gal(E'/K')) w'.asIdeal,
    Subgroup.eq_bot_iff_forall]
  intro g' hg'
  let g : Gal(E/K) :=
    { toRingEquiv := eE.trans (g'.toRingEquiv.trans eE.symm)
      commutes' := fun k ↦ by
        change eE.symm (g' (eE (algebraMap K E k))) = algebraMap K E k
        rw [hcomm k, g'.commutes]
        exact eE.injective ((eE.apply_symm_apply _).trans (hcomm k).symm) }
  have hg_mem : g ∈ w.asIdeal.inertia Gal(E/K) := by
    rw [Ideal.mem_inertia]
    intro x
    change fO (g • x - x) ∈ w'.asIdeal
    have hfO_smul : fO (g • x) = g' • fO x :=
      RingOfIntegers.coe_injective (eE.apply_symm_apply _)
    rw [map_sub, hfO_smul]
    exact (Ideal.mem_inertia.mp hg') (fO x)
  rw [hw_inertia, Subgroup.mem_bot] at hg_mem
  ext y
  obtain ⟨x, rfl⟩ := eE.surjective y
  have hx := congrArg (fun σ : Gal(E/K) ↦ eE (σ x)) hg_mem
  change eE (eE.symm (g' (eE x))) = eE x at hx
  rwa [eE.apply_symm_apply] at hx

/-- Transport of `IsAbelianGalois` across compatible ring isomorphisms of fields. -/
theorem isAbelianGalois_of_ringEquiv {K K' E E' : Type*} [Field K] [Field K'] [Field E] [Field E']
    [Algebra K E] [Algebra K' E'] [IsAbelianGalois K E] [hgal : IsGalois K' E']
    (eK : K ≃+* K') (eE : E ≃+* E')
    (hcomm : ∀ k : K, eE (algebraMap K E k) = algebraMap K' E' (eK k)) :
    IsAbelianGalois K' E' :=
  { toIsGalois := hgal
    is_comm := ⟨fun g1 g2 ↦ by
      let b (h : Gal(E'/K')) : Gal(E/K) :=
        { toRingEquiv := eE.trans (h.toRingEquiv.trans eE.symm)
          commutes' := fun k ↦ eE.injective (by
            change eE (eE.symm (h (eE (algebraMap K E k)))) = _
            rw [eE.apply_symm_apply, hcomm k, h.commutes]) }
      have hb : b g1 * b g2 = b g2 * b g1 := IsMulCommutative.is_comm.comm _ _
      refine AlgEquiv.ext fun z ↦ ?_
      obtain ⟨w, rfl⟩ := eE.surjective z
      have hw := congrArg (fun ρ : Gal(E/K) ↦ eE (ρ w)) hb
      change eE (eE.symm (g1 (eE (eE.symm (g2 (eE w)))))) =
        eE (eE.symm (g2 (eE (eE.symm (g1 (eE w)))))) at hw
      rwa [eE.apply_symm_apply, eE.apply_symm_apply, eE.apply_symm_apply,
        eE.apply_symm_apply] at hw⟩ }

private def toAlgClosureQ (E : Type*) [Field E] [NumberField E] : E →ₐ[ℚ] AlgebraicClosure ℚ :=
  IsAlgClosed.lift

@[ext]
private structure baseZero (E : Type*) [Field E] [NumberField E] : Type where
  ofVal ::
  toVal : (toAlgClosureQ E).fieldRange

private def baseZeroEquivRange (E : Type*) [Field E] [NumberField E] :
    baseZero E ≃ (toAlgClosureQ E).fieldRange :=
  ⟨baseZero.toVal, baseZero.ofVal, fun _ ↦ rfl, fun _ ↦ rfl⟩

private instance instFieldBaseZero (E : Type*) [Field E] [NumberField E] : Field (baseZero E) :=
  (baseZeroEquivRange E).field

private instance instCharZeroBaseZero (E : Type*) [Field E] [NumberField E] :
    CharZero (baseZero E) := (baseZeroEquivRange E).ringEquiv.toRingHom.charZero

private def baseZeroEquiv (E : Type*) [Field E] [NumberField E] : E ≃ₐ[ℚ] baseZero E :=
  let e : E ≃+* baseZero E :=
    (toAlgClosureQ E).equivFieldRange.toRingEquiv.trans (baseZeroEquivRange E).ringEquiv.symm
  { e with commutes' := fun q ↦ e.toRingHom.map_rat_algebraMap q }

private instance instNumberFieldBaseZero (E : Type*) [Field E] [NumberField E] :
    NumberField (baseZero E) :=
  let _ : FiniteDimensional ℚ (baseZero E) := Module.Finite.equiv (baseZeroEquiv E).toLinearEquiv
  ⟨⟩

private lemma isArithFrobAt_of_eq {R S G : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Monoid G] [MulSemiringAction G S] [SMulCommClass G R S] {σ τ : G} (h : σ = τ)
    {Q : Ideal S} (hf : IsArithFrobAt R τ Q) : IsArithFrobAt R σ Q := h ▸ hf

private lemma isArithFrobAt_hilbertClassArtinEquiv (E0 : Type) [Field E0] [NumberField E0]
    (P0 : HeightOneSpectrum (𝓞 E0)) (QH : Ideal (𝓞 ↥(hilbertClassField E0))) [QH.IsPrime]
    [QH.LiesOver P0.asIdeal] :
    IsArithFrobAt (𝓞 E0) (hilbertClassArtinEquiv E0 P0.classGroupMk) QH := by
  let oneMod := TauCeti.GlobalNumberFields.Modulus.one E0
  let I : TauCeti.GlobalNumberFields.integralIdealsPrimeTo oneMod :=
    ⟨P0.asIdeal, TauCeti.GlobalNumberFields.Modulus.mem_integralIdealsPrimeTo.mpr
      (TauCeti.GlobalNumberFields.Modulus.isCoprimeTo_iff.mpr
        ⟨P0.ne_bot, fun _ hv _ ↦
          absurd (TauCeti.GlobalNumberFields.Modulus.support_one (K := E0) ▸ hv)
            (Finset.notMem_empty _)⟩)⟩
  have : QH.LiesOver (I : Ideal (𝓞 E0)) := inferInstance
  have hfrob := isArithFrobAt_rayClassArtinMap_idealClass
    (isAdmissibleModulus_rayClassField oneMod) I QH
  have hmk_eq : hilbertClassArtinEquiv E0 P0.classGroupMk =
      rayClassArtinMap oneMod (isAdmissibleModulus_rayClassField oneMod)
        (TauCeti.GlobalNumberFields.idealClass oneMod I) := by
    rw [P0.classGroupMk_eq_mk E0, TauCeti.GlobalNumberFields.idealClass_apply,
      ← rayClassArtinEquiv_apply, ← hilbertClassArtinEquiv_mk]
    congr 2
    apply Units.ext
    rw [Units.val_mk0, NumberFieldArithmetic.coe_integralIdealsAwayHom]
  exact isArithFrobAt_of_eq hmk_eq hfrob

private lemma exists_hilbertClassField_full (E0 : Type) [Field E0] [NumberField E0] :
    ∃ (H : Type) (_ : Field H) (_ : NumberField H) (_ : Algebra E0 H)
      (_ : IsAbelianGalois E0 H) (_ : IsUnramifiedAtInfinitePlaces E0 H)
      (artinH : ClassGroup (𝓞 E0) ≃* Gal(H/E0)),
      Module.finrank E0 H = NumberField.classNumber E0 ∧
      (∀ w : HeightOneSpectrum (𝓞 H), Algebra.IsUnramifiedAt (𝓞 E0) w.asIdeal) ∧
      (∀ (P0 : HeightOneSpectrum (𝓞 E0)) (QH : Ideal (𝓞 H)) [QH.IsPrime]
        [QH.LiesOver P0.asIdeal],
        IsArithFrobAt (𝓞 E0) (artinH P0.classGroupMk) QH) ∧
      (∀ (N0 : Type) [Field N0] [NumberField N0] [Algebra E0 N0] [IsAbelianGalois E0 N0],
        (∀ w : HeightOneSpectrum (𝓞 N0), Algebra.IsUnramifiedAt (𝓞 E0) w.asIdeal) →
        IsUnramifiedAtInfinitePlaces E0 N0 →
        Nonempty (N0 →ₐ[E0] H)) := by
  refine ⟨↥(hilbertClassField E0), inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, hilbertClassArtinEquiv E0, finrank_hilbertClassField E0,
    isUnramifiedAt_hilbertClassField E0, fun P0 QH _ _ ↦
      isArithFrobAt_hilbertClassArtinEquiv E0 P0 QH, fun N0 _ _ _ _ hur hinf ↦ ?_⟩
  let ι0 : N0 →ₐ[E0] SeparableClosure E0 := IsSepClosed.lift
  exact ⟨(IntermediateField.inclusion
    ((fieldRange_le_hilbertClassField_iff ι0).mpr ⟨hur, hinf⟩)).comp ι0.rangeRestrict⟩

/-- Predicate asserting that an abelian Galois number-field extension $L / E$ equipped with an
Artin isomorphism `artin : pPrimaryClassSubgroup p E ≃* Gal(L/E)` realizes the maximal unramified
abelian $p$-extension of $E$ with arithmetic Frobenius reciprocity. -/
structure IsPHilbertField (p : ℕ) [Fact p.Prime] (E L : Type*) [Field E] [NumberField E]
    [Field L] [NumberField L] [Algebra E L] [IsAbelianGalois E L]
    [IsUnramifiedAtInfinitePlaces E L]
    (artin : pPrimaryClassSubgroup p E ≃* Gal(L/E)) : Prop where
  /-- Exact degree $[L : E] = p^{v_p(h(E))}$. -/
  finrank_eq : Module.finrank E L = p ^ padicValNat p (NumberField.classNumber E)
  /-- Unramifiedness at all height-one prime ideals of $\mathcal{O}_L$. -/
  isUnramifiedAt : ∀ w : HeightOneSpectrum (𝓞 L), Algebra.IsUnramifiedAt (𝓞 E) w.asIdeal
  /-- Arithmetic Frobenius reciprocity at every prime ideal $Q$ of $\mathcal{O}_L$ over $P$. -/
  isArithFrobAt : ∀ (P : HeightOneSpectrum (𝓞 E)) (Q : Ideal (𝓞 L)) [Q.IsPrime]
      [Q.LiesOver P.asIdeal],
      IsArithFrobAt (𝓞 E) (artin (pPrimaryClassProj p E P.classGroupMk)) Q

/-- Canonical isomorphism `pPrimaryClassSubgroup p E ≃* ClassGroup (𝓞 E)` when `ClassGroup (𝓞 E)`
is a $p$-group. -/
def pPrimaryClassEquivOfIsPGroup (p : ℕ) (E : Type*) [Field E]
    (hP : IsPGroup p (ClassGroup (𝓞 E))) : pPrimaryClassSubgroup p E ≃* ClassGroup (𝓞 E) :=
  (MulEquiv.subgroupCongr (eq_top_iff.mpr fun c _ ↦ hP c)).trans Subgroup.topEquiv

/-- When `ClassGroup (𝓞 E0)` is a $p$-group, the Hilbert class field `hilbertClassField E0` itself
realizes `IsPHilbertField`. -/
theorem isPHilbertField_hilbertClassField (p : ℕ) [Fact p.Prime] (E0 : Type) [Field E0]
    [NumberField E0] (hP : IsPGroup p (ClassGroup (𝓞 E0))) :
    IsPHilbertField p E0 ↥(hilbertClassField E0)
      ((pPrimaryClassEquivOfIsPGroup p E0 hP).trans (hilbertClassArtinEquiv E0)) where
  finrank_eq := (finrank_hilbertClassField E0).trans <| by
    rw [← natCard_pPrimaryClassSubgroup p E0,
      Nat.card_congr (pPrimaryClassEquivOfIsPGroup p E0 hP).toEquiv, NumberField.classNumber,
      Nat.card_eq_fintype_card]
  isUnramifiedAt := isUnramifiedAt_hilbertClassField E0
  isArithFrobAt P Q _ _ := by
    have hproj : pPrimaryClassEquivOfIsPGroup p E0 hP (pPrimaryClassProj p E0 P.classGroupMk) =
        P.classGroupMk :=
      (pPrimaryClassProj_coe p ⟨P.classGroupMk, hP P.classGroupMk⟩) ▸ rfl
    exact isArithFrobAt_of_eq (by simp [hproj]) (isArithFrobAt_hilbertClassArtinEquiv E0 P Q)

section AbstractHilbert
variable (p : ℕ) (E : Type*) [Field E] [NumberField E]
variable (E0 : Type) [Field E0] [NumberField E0] (eE : E ≃ₐ[ℚ] E0)
variable (H : Type) [Field H] [NumberField H] [Algebra E0 H] [IsAbelianGalois E0 H]
  (artinH : ClassGroup (𝓞 E0) ≃* Gal(H/E0))
private def pHilbertSub : IntermediateField E0 H :=
  IntermediateField.fixedField ((primeToPClassSubgroup p E0).map artinH.toMonoidHom)

@[ext]
private structure pHilbertCarrier : Type where
  ofSub ::
  toSub : pHilbertSub p E0 H artinH

private def pHilbertEquivRaw : pHilbertCarrier p E0 H artinH ≃ pHilbertSub p E0 H artinH :=
  ⟨pHilbertCarrier.toSub, pHilbertCarrier.ofSub, fun _ ↦ rfl, fun _ ↦ rfl⟩

private instance instFieldPHilbertCarrier : Field (pHilbertCarrier p E0 H artinH) :=
  (pHilbertEquivRaw p E0 H artinH).field

private def pHilbertRingEquiv : pHilbertCarrier p E0 H artinH ≃+* pHilbertSub p E0 H artinH :=
  (pHilbertEquivRaw p E0 H artinH).ringEquiv

@[instance_reducible]
private def instAlgebraPHilbertCarrier : Algebra E (pHilbertCarrier p E0 H artinH) :=
  ((pHilbertRingEquiv p E0 H artinH).symm.toRingHom.comp
    ((algebraMap E0 (pHilbertSub p E0 H artinH)).comp eE.toRingHom)).toAlgebra

omit [NumberField H] [IsAbelianGalois E0 H] in
private lemma pHilbertRingEquiv_algebraMap (x : E) :
    let _ := instAlgebraPHilbertCarrier p E E0 eE H artinH
    pHilbertRingEquiv p E0 H artinH (algebraMap E (pHilbertCarrier p E0 H artinH) x) =
      algebraMap E0 (pHilbertSub p E0 H artinH) (eE x) :=
  (pHilbertRingEquiv p E0 H artinH).apply_symm_apply _

private instance instCharZeroPHilbertCarrier : CharZero (pHilbertCarrier p E0 H artinH) :=
  have : CharZero (pHilbertSub p E0 H artinH) := inferInstance
  (pHilbertRingEquiv p E0 H artinH).toRingHom.charZero

private instance instNumberFieldPHilbertCarrier : NumberField (pHilbertCarrier p E0 H artinH) :=
  let _ : FiniteDimensional E0 H := Module.Finite.of_restrictScalars_finite ℚ E0 H
  let _ : NumberField (pHilbertSub p E0 H artinH) :=
    NumberField.of_module_finite E0 (pHilbertSub p E0 H artinH)
  let eRat : pHilbertCarrier p E0 H artinH ≃ₐ[ℚ] pHilbertSub p E0 H artinH :=
    { pHilbertRingEquiv p E0 H artinH with
      commutes' := fun q ↦ (pHilbertRingEquiv p E0 H artinH).toRingHom.map_rat_algebraMap q }
  let _ : FiniteDimensional ℚ (pHilbertCarrier p E0 H artinH) :=
    Module.Finite.equiv eRat.symm.toLinearEquiv
  ⟨⟩

private def galCarrierEquiv :
    let _ := instAlgebraPHilbertCarrier p E E0 eE H artinH
    Gal(↥(pHilbertSub p E0 H artinH)/E0) ≃* Gal(pHilbertCarrier p E0 H artinH/E) :=
  let _ := instAlgebraPHilbertCarrier p E E0 eE H artinH
  let rE := pHilbertRingEquiv p E0 H artinH
  { toFun := fun σ ↦
      { toRingEquiv := rE.trans (σ.toRingEquiv.trans rE.symm)
        commutes' := fun x ↦ rE.injective (by
          change rE (rE.symm (σ (rE (algebraMap E _ x)))) = _
          rw [rE.apply_symm_apply, pHilbertRingEquiv_algebraMap p E E0 eE H artinH, σ.commutes]) }
    invFun := fun τ ↦
      { toRingEquiv := rE.symm.trans (τ.toRingEquiv.trans rE)
        commutes' := fun y ↦ by
          obtain ⟨x, rfl⟩ := eE.surjective y
          change rE (τ (rE.symm (algebraMap E0 (pHilbertSub p E0 H artinH) (eE x)))) = _
          have h : rE.symm (algebraMap E0 (pHilbertSub p E0 H artinH) (eE x)) =
              algebraMap E (pHilbertCarrier p E0 H artinH) x :=
            (RingEquiv.symm_apply_eq _).mpr
              (pHilbertRingEquiv_algebraMap p E E0 eE H artinH x).symm
          rw [h, τ.commutes, pHilbertRingEquiv_algebraMap p E E0 eE H artinH] }
    left_inv := fun σ ↦ AlgEquiv.ext fun z ↦ by
      change rE (rE.symm (σ (rE (rE.symm z)))) = σ z
      rw [RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
    right_inv := fun τ ↦ AlgEquiv.ext fun z ↦ by
      change rE.symm (rE (τ (rE.symm (rE z)))) = τ z
      rw [RingEquiv.symm_apply_apply, RingEquiv.symm_apply_apply]
    map_mul' := fun σ1 σ2 ↦ AlgEquiv.ext fun z ↦ by
      change rE.symm (σ1 (σ2 (rE z))) = rE.symm (σ1 (rE (rE.symm (σ2 (rE z)))))
      rw [RingEquiv.apply_symm_apply] }

omit [NumberField H] [IsAbelianGalois E0 H] in
private lemma pHilbertCarrier_symm_comm (y : E0) :
    let _ := instAlgebraPHilbertCarrier p E E0 eE H artinH
    (pHilbertRingEquiv p E0 H artinH).symm
      (algebraMap E0 (pHilbertSub p E0 H artinH) y) =
      algebraMap E (pHilbertCarrier p E0 H artinH) (eE.symm y) := by
  let _ := instAlgebraPHilbertCarrier p E E0 eE H artinH
  apply (pHilbertRingEquiv p E0 H artinH).injective
  rw [RingEquiv.apply_symm_apply, pHilbertRingEquiv_algebraMap p E E0 eE H artinH,
    eE.apply_symm_apply]

private lemma instIsAbelianGaloisPHilbertCarrier :
    let _ := instAlgebraPHilbertCarrier p E E0 eE H artinH
    IsAbelianGalois E (pHilbertCarrier p E0 H artinH) := by
  let _ := instAlgebraPHilbertCarrier p E E0 eE H artinH
  let : FiniteDimensional E0 H := Module.Finite.of_restrictScalars_finite ℚ E0 H
  let : FiniteDimensional E (pHilbertCarrier p E0 H artinH) :=
    Module.Finite.of_restrictScalars_finite ℚ E (pHilbertCarrier p E0 H artinH)
  have hcard : Nat.card Gal(pHilbertCarrier p E0 H artinH/E) =
      Module.finrank E (pHilbertCarrier p E0 H artinH) := by
    rw [← Nat.card_congr (galCarrierEquiv p E E0 eE H artinH).toEquiv, IsGalois.card_aut_eq_finrank]
    exact Algebra.finrank_eq_of_equiv_equiv eE.symm.toRingEquiv
      (pHilbertRingEquiv p E0 H artinH).symm
      (RingHom.ext fun y ↦ (pHilbertCarrier_symm_comm p E E0 eE H artinH y).symm)
  exact
    { toIsGalois := IsGalois.of_card_aut_eq_finrank E (pHilbertCarrier p E0 H artinH) hcard
      is_comm := ⟨fun a b ↦ (galCarrierEquiv p E E0 eE H artinH).symm.injective (by
        rw [map_mul, map_mul]
        exact IsMulCommutative.is_comm.comm _ _)⟩ }

omit [IsAbelianGalois E0 H] in
private lemma isUnramifiedInfPHilbertCarrier [IsUnramifiedAtInfinitePlaces E0 H] :
    let _ := instAlgebraPHilbertCarrier p E E0 eE H artinH
    IsUnramifiedAtInfinitePlaces E (pHilbertCarrier p E0 H artinH) := by
  let _ := instAlgebraPHilbertCarrier p E E0 eE H artinH
  let : FiniteDimensional E0 H := Module.Finite.of_restrictScalars_finite ℚ E0 H
  have : IsUnramifiedAtInfinitePlaces E0 (pHilbertSub p E0 H artinH) :=
    IsUnramifiedAtInfinitePlaces.bot E0 (pHilbertSub p E0 H artinH) H
  exact NumberField.isUnramifiedAtInfinitePlaces_of_ringEquiv
    eE.symm.toRingEquiv (pHilbertRingEquiv p E0 H artinH).symm
    (RingHom.ext fun y ↦ (pHilbertCarrier_symm_comm p E E0 eE H artinH y).symm)

private def pCarrierArtinHom :
    let _ := instAlgebraPHilbertCarrier p E E0 eE H artinH
    ClassGroup (𝓞 E) →* Gal(pHilbertCarrier p E0 H artinH/E) :=
  let _ := instAlgebraPHilbertCarrier p E E0 eE H artinH
  (galCarrierEquiv p E E0 eE H artinH).toMonoidHom.comp
    (((AlgEquiv.restrictNormalHom (pHilbertSub p E0 H artinH)).comp
      artinH.toMonoidHom).comp eE.toRingEquiv.classGroupEquiv.toMonoidHom)

private lemma ker_pCarrierArtinHom :
    (pCarrierArtinHom p E E0 eE H artinH).ker = primeToPClassSubgroup p E := by
  let _ := instAlgebraPHilbertCarrier p E E0 eE H artinH
  let : FiniteDimensional E0 H := Module.Finite.of_restrictScalars_finite ℚ E0 H
  ext c
  let c0 := eE.toRingEquiv.classGroupEquiv c
  have hord : orderOf c0 = orderOf c := MulEquiv.orderOf_eq _ c
  rw [MonoidHom.mem_ker, pCarrierArtinHom, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    MulEquiv.map_eq_one_iff, MonoidHom.comp_apply, MonoidHom.comp_apply,
    AlgEquiv.restrictNormalHom_apply_eq_restrictNormal, AlgEquiv.restrictNormal_eq_one_iff,
    ← IntermediateField.mem_fixingSubgroup_iff]
  unfold pHilbertSub
  rw [IntermediateField.fixingSubgroup_fixedField, Subgroup.mem_map]
  constructor
  · rintro ⟨d, hd, heq⟩
    have hd_eq : d = c0 := artinH.injective heq
    exact (hord ▸ hd_eq ▸ hd : Nat.Coprime (orderOf c) p)
  · exact fun hc ↦ ⟨c0, (hord.symm ▸ hc : Nat.Coprime (orderOf c0) p), rfl⟩

private def pCarrierArtinEquiv [Fact p.Prime] :
    let _ := instAlgebraPHilbertCarrier p E E0 eE H artinH
    pPrimaryClassSubgroup p E ≃* Gal(pHilbertCarrier p E0 H artinH/E) :=
  let _ := instAlgebraPHilbertCarrier p E E0 eE H artinH
  let _ : FiniteDimensional E0 H := Module.Finite.of_restrictScalars_finite ℚ E0 H
  MulEquiv.ofBijective
    ((pCarrierArtinHom p E E0 eE H artinH).comp (pPrimaryClassSubgroup p E).subtype)
    ⟨fun a b hab ↦ Subtype.ext <| mul_inv_eq_one.mp <| by
      have hker : a.1 * b.1⁻¹ ∈ (pCarrierArtinHom p E E0 eE H artinH).ker := by
        rw [MonoidHom.mem_ker, map_mul, map_inv, mul_inv_eq_one]
        exact hab
      exact eq_one_of_mem_pPrimary_of_mem_primeToP (mul_mem a.2 (inv_mem b.2))
        (ker_pCarrierArtinHom p E E0 eE H artinH ▸ hker),
     fun g ↦ by
      obtain ⟨g0, rfl⟩ := (galCarrierEquiv p E E0 eE H artinH).surjective g
      obtain ⟨σ, rfl⟩ := AlgEquiv.restrictNormalHom_surjective H g0
      obtain ⟨c0, rfl⟩ := artinH.surjective σ
      obtain ⟨c, rfl⟩ := eE.toRingEquiv.classGroupEquiv.surjective c0
      refine ⟨pPrimaryClassProj p E c, ?_⟩
      have hker : c * (pPrimaryClassProj p E c).1⁻¹ ∈
          (pCarrierArtinHom p E E0 eE H artinH).ker :=
        (ker_pCarrierArtinHom p E E0 eE H artinH).symm ▸ pPrimaryClassProj_eq_iff.mp rfl
      rw [MonoidHom.mem_ker, map_mul, map_inv, mul_inv_eq_one] at hker
      exact hker.symm⟩

private lemma pCarrierArtinEquiv_pPrimaryProj [Fact p.Prime] (c : ClassGroup (𝓞 E)) :
    pCarrierArtinEquiv p E E0 eE H artinH (pPrimaryClassProj p E c) =
      pCarrierArtinHom p E E0 eE H artinH c := by
  let _ := instAlgebraPHilbertCarrier p E E0 eE H artinH
  change pCarrierArtinHom p E E0 eE H artinH (pPrimaryClassProj p E c).1 =
    pCarrierArtinHom p E E0 eE H artinH c
  have hker : c * (pPrimaryClassProj p E c).1⁻¹ ∈ (pCarrierArtinHom p E E0 eE H artinH).ker :=
    (ker_pCarrierArtinHom p E E0 eE H artinH).symm ▸ pPrimaryClassProj_eq_iff.mp rfl
  rw [MonoidHom.mem_ker, map_mul, map_inv, mul_inv_eq_one] at hker
  exact hker.symm

private lemma finrank_pHilbertCarrier [Fact p.Prime] :
    let _ := instAlgebraPHilbertCarrier p E E0 eE H artinH
    Module.finrank E (pHilbertCarrier p E0 H artinH) =
      p ^ padicValNat p (NumberField.classNumber E) := by
  dsimp only
  let _ := instAlgebraPHilbertCarrier p E E0 eE H artinH
  have : IsAbelianGalois E (pHilbertCarrier p E0 H artinH) :=
    instIsAbelianGaloisPHilbertCarrier p E E0 eE H artinH
  let : FiniteDimensional E (pHilbertCarrier p E0 H artinH) :=
    Module.Finite.of_restrictScalars_finite ℚ E (pHilbertCarrier p E0 H artinH)
  rw [← IsGalois.card_aut_eq_finrank,
    ← Nat.card_congr (pCarrierArtinEquiv p E E0 eE H artinH).toEquiv,
    natCard_pPrimaryClassSubgroup]

private lemma isArithFrobAt_pCarrierArtinHom
    (hfrobH : ∀ (P0 : HeightOneSpectrum (𝓞 E0)) (QH : Ideal (𝓞 H)) [QH.IsPrime]
      [QH.LiesOver P0.asIdeal], IsArithFrobAt (𝓞 E0) (artinH P0.classGroupMk) QH)
    (P : HeightOneSpectrum (𝓞 E)) (Q : Ideal (𝓞 (pHilbertCarrier p E0 H artinH)))
    [Q.IsPrime] :
    let _ := instAlgebraPHilbertCarrier p E E0 eE H artinH
    ∀ [Q.LiesOver P.asIdeal],
      IsArithFrobAt (𝓞 E) (pCarrierArtinHom p E E0 eE H artinH P.classGroupMk) Q := by
  dsimp only
  let _ := instAlgebraPHilbertCarrier p E E0 eE H artinH
  intro _
  let : FiniteDimensional E0 H := Module.Finite.of_restrictScalars_finite ℚ E0 H
  have : NumberField (pHilbertSub p E0 H artinH) :=
    NumberField.of_module_finite E0 (pHilbertSub p E0 H artinH)
  let fOE : 𝓞 E ≃+* 𝓞 E0 := RingOfIntegers.mapRingEquiv eE.toRingEquiv
  let fOL : 𝓞 (pHilbertCarrier p E0 H artinH) ≃+* 𝓞 (pHilbertSub p E0 H artinH) :=
    RingOfIntegers.mapRingEquiv (pHilbertRingEquiv p E0 H artinH)
  let P0 : HeightOneSpectrum (𝓞 E0) :=
    ⟨P.asIdeal.map fOE.toRingHom, Ideal.map_isPrime_of_equiv fOE,
      (Ideal.map_eq_bot_iff_of_injective fOE.injective).not.mpr P.ne_bot⟩
  have hP0_cls : eE.toRingEquiv.classGroupEquiv P.classGroupMk = P0.classGroupMk := by
    rw [P.classGroupMk_eq_mk0, RingEquiv.classGroupEquiv_mk0, P0.classGroupMk_eq_mk0]
    exact congrArg ClassGroup.mk0 (Subtype.ext rfl)
  let Q0 : Ideal (𝓞 (pHilbertSub p E0 H artinH)) := Q.map fOL.toRingHom
  have : Q0.IsPrime := Ideal.map_isPrime_of_equiv fOL
  have : Q0.LiesOver P0.asIdeal := by
    refine ⟨?_⟩
    ext r0
    obtain ⟨r, rfl⟩ := fOE.surjective r0
    have halg : algebraMap (𝓞 E0) (𝓞 (pHilbertSub p E0 H artinH)) (fOE r) =
        fOL (algebraMap (𝓞 E) (𝓞 (pHilbertCarrier p E0 H artinH)) r) :=
      RingOfIntegers.coe_injective (pHilbertRingEquiv_algebraMap p E E0 eE H artinH (r : E)).symm
    change fOE r ∈ P.asIdeal.map fOE.toRingHom ↔
      algebraMap (𝓞 E0) (𝓞 (pHilbertSub p E0 H artinH)) (fOE r) ∈ Q.map fOL.toRingHom
    rw [halg, Ideal.mem_map_iff_of_surjective fOE.toRingHom fOE.surjective,
      Ideal.mem_map_iff_of_surjective fOL.toRingHom fOL.surjective]
    constructor
    · rintro ⟨_, hx, heq⟩
      have hr : r ∈ P.asIdeal := fOE.injective heq ▸ hx
      rw [Q.over_def P.asIdeal] at hr
      exact ⟨algebraMap (𝓞 E) _ r, Ideal.mem_comap.mp hr, rfl⟩
    · rintro ⟨_, hz, heq⟩
      have hr : r ∈ Q.under (𝓞 E) := Ideal.mem_comap.mpr (fOL.injective heq ▸ hz)
      rw [← Q.over_def P.asIdeal] at hr
      exact ⟨r, hr, rfl⟩
  obtain ⟨QH, hQH_p, hQH_o⟩ := (inferInstance : Nonempty (Q0.primesOver (𝓞 H)))
  have : QH.IsPrime := hQH_p
  have : QH.LiesOver Q0 := hQH_o
  have : QH.LiesOver P0.asIdeal := Ideal.LiesOver.trans QH Q0 P0.asIdeal
  have hfrob := hfrobH P0 QH
  intro x
  have hcard : Nat.card (𝓞 E ⧸ Q.under (𝓞 E)) = Nat.card (𝓞 E0 ⧸ QH.under (𝓞 E0)) := by
    rw [← Q.over_def P.asIdeal, ← QH.over_def P0.asIdeal]
    exact Nat.card_congr (Ideal.quotientEquiv P.asIdeal P0.asIdeal fOE rfl).toEquiv
  let σH := artinH P0.classGroupMk
  let φH : 𝓞 (pHilbertSub p E0 H artinH) →+* 𝓞 H :=
    algebraMap (𝓞 (pHilbertSub p E0 H artinH)) (𝓞 H)
  have hmem := hfrob (φH (fOL x))
  rw [MulSemiringAction.toAlgHom_apply] at hmem
  have hsm : φH (fOL ((pCarrierArtinHom p E E0 eE H artinH P.classGroupMk) • x)) =
      σH • φH (fOL x) := by
    apply RingOfIntegers.ext
    change (algebraMap (pHilbertSub p E0 H artinH) H)
      (pHilbertRingEquiv p E0 H artinH ((pHilbertRingEquiv p E0 H artinH).symm
        ((AlgEquiv.restrictNormalHom (pHilbertSub p E0 H artinH)
          (artinH (eE.toRingEquiv.classGroupEquiv P.classGroupMk)))
            (pHilbertRingEquiv p E0 H artinH (x : pHilbertCarrier p E0 H artinH))))) = _
    rw [RingEquiv.apply_symm_apply, hP0_cls]
    exact AlgEquiv.restrictNormal_commutes σH (pHilbertSub p E0 H artinH)
      (pHilbertRingEquiv p E0 H artinH (x : pHilbertCarrier p E0 H artinH))
  rw [MulSemiringAction.toAlgHom_apply, hcard]
  let qCard := Nat.card (𝓞 E0 ⧸ QH.under (𝓞 E0))
  have hQ0_mem :
      fOL ((pCarrierArtinHom p E E0 eE H artinH P.classGroupMk) • x - x ^ qCard) ∈ Q0 := by
    rw [QH.over_def Q0]
    refine Ideal.mem_comap.mpr ?_
    change φH (fOL.toRingHom
      ((pCarrierArtinHom p E E0 eE H artinH P.classGroupMk) • x - x ^ qCard)) ∈ QH
    rw [fOL.toRingHom.map_sub, fOL.toRingHom.map_pow, φH.map_sub, φH.map_pow]
    change φH (fOL ((pCarrierArtinHom p E E0 eE H artinH P.classGroupMk) • x)) -
      φH (fOL x) ^ qCard ∈ QH
    rw [hsm]
    exact hmem
  rw [Ideal.mem_map_iff_of_surjective fOL.toRingHom fOL.surjective] at hQ0_mem
  rcases hQ0_mem with ⟨z, hz, heq⟩
  exact fOL.injective heq ▸ hz

private lemma nonempty_algHom_pHilbertCarrier
    (hembedH : ∀ (N0 : Type) [Field N0] [NumberField N0] [Algebra E0 N0] [IsAbelianGalois E0 N0],
      (∀ w : HeightOneSpectrum (𝓞 N0), Algebra.IsUnramifiedAt (𝓞 E0) w.asIdeal) →
      IsUnramifiedAtInfinitePlaces E0 N0 →
      Nonempty (N0 →ₐ[E0] H))
    (N : Type*) [Field N] [NumberField N] [Algebra E N] [IsAbelianGalois E N]
    (hdeg : ∃ r : ℕ, Module.finrank E N = p ^ r)
    (hfin : ∀ w : HeightOneSpectrum (𝓞 N), Algebra.IsUnramifiedAt (𝓞 E) w.asIdeal)
    (hinf : IsUnramifiedAtInfinitePlaces E N) :
    let _ := instAlgebraPHilbertCarrier p E E0 eE H artinH
    Nonempty (N →ₐ[E] pHilbertCarrier p E0 H artinH) := by
  let _ := instAlgebraPHilbertCarrier p E E0 eE H artinH
  let N0 : Type := baseZero N
  let eN := baseZeroEquiv N
  let : Algebra E0 N0 :=
    (eN.toRingHom.comp ((algebraMap E N).comp eE.symm.toRingHom)).toAlgebra
  have hcomm : ∀ x : E, eN (algebraMap E N x) = algebraMap E0 N0 (eE x) := fun x ↦ by
    change eN (algebraMap E N x) = eN (algebraMap E N (eE.symm (eE x)))
    rw [eE.symm_apply_apply]
  have hcomp : (algebraMap E0 N0).comp eE.toRingEquiv.toRingHom =
      eN.toRingEquiv.toRingHom.comp (algebraMap E N) := RingHom.ext fun x ↦ (hcomm x).symm
  obtain ⟨hgal0, hfin0⟩ := isGalois_and_isUnramifiedAt_of_ringEquiv
    eE.toRingEquiv eN.toRingEquiv hcomm hfin
  have : IsAbelianGalois E0 N0 :=
    @isAbelianGalois_of_ringEquiv E E0 N N0 _ _ _ _ _ _ _ hgal0
      eE.toRingEquiv eN.toRingEquiv hcomm
  have hinf0 : IsUnramifiedAtInfinitePlaces E0 N0 :=
    NumberField.isUnramifiedAtInfinitePlaces_of_ringEquiv eE.toRingEquiv eN.toRingEquiv hcomp
  have : FiniteDimensional E0 N0 := Module.Finite.of_restrictScalars_finite ℚ E0 N0
  have : FiniteDimensional E0 H := Module.Finite.of_restrictScalars_finite ℚ E0 H
  obtain ⟨ιH⟩ := hembedH N0 hfin0 hinf0
  rcases hdeg with ⟨r, hr⟩
  have hdeg0 : Module.finrank E0 N0 = p ^ r :=
    (Algebra.finrank_eq_of_equiv_equiv eE.toRingEquiv eN.toRingEquiv hcomp).symm.trans hr
  have hleP : ιH.fieldRange ≤ pHilbertSub p E0 H artinH := by
    rintro _ ⟨x, rfl⟩
    unfold pHilbertSub
    rw [IntermediateField.mem_fixedField_iff]
    rintro _ ⟨c0, hc0, rfl⟩
    let τ : Gal(↥ιH.fieldRange/E0) := AlgEquiv.restrictNormalHom ιH.fieldRange (artinH c0)
    have hdvd_c : orderOf τ ∣ orderOf c0 :=
      (orderOf_map_dvd _ _).trans (orderOf_map_dvd artinH.toMonoidHom c0)
    have hdvd_p : orderOf τ ∣ p ^ r := by
      have hcard : Nat.card Gal(↥ιH.fieldRange/E0) = p ^ r := by
        rw [IsGalois.card_aut_eq_finrank, ← ιH.equivFieldRange.toLinearEquiv.finrank_eq, hdeg0]
      let : Fintype Gal(↥ιH.fieldRange/E0) := Fintype.ofFinite _
      rw [← hcard, Nat.card_eq_fintype_card]
      exact orderOf_dvd_card
    have hτ1 : τ = 1 :=
      orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes (hc0.pow_right r) hdvd_c hdvd_p)
    have hcomm_τ := AlgEquiv.restrictNormal_commutes (artinH c0) ιH.fieldRange ⟨ιH x, ⟨x, rfl⟩⟩
    change (τ ⟨ιH x, ⟨x, rfl⟩⟩).1 = _ at hcomm_τ
    rw [hτ1, AlgEquiv.one_apply] at hcomm_τ
    exact hcomm_τ.symm
  let ιSub : N0 →ₐ[E0] pHilbertSub p E0 H artinH :=
    (IntermediateField.inclusion hleP).comp ιH.rangeRestrict
  exact ⟨{ toRingHom := (pHilbertRingEquiv p E0 H artinH).symm.toRingHom.comp
             (ιSub.toRingHom.comp eN.toRingHom)
           commutes' := fun x ↦ (pHilbertRingEquiv p E0 H artinH).injective (by
             change pHilbertRingEquiv p E0 H artinH ((pHilbertRingEquiv p E0 H artinH).symm
               (ιSub (eN (algebraMap E N x)))) = _
             rw [RingEquiv.apply_symm_apply, hcomm x, ιSub.commutes,
               pHilbertRingEquiv_algebraMap p E E0 eE H artinH]) }⟩

end AbstractHilbert

/-- Existence of a realization of the maximal unramified abelian $p$-extension of any number field
$E$ (in any universe) satisfying `IsPHilbertField`. -/
theorem exists_isPHilbertField (p : ℕ) [Fact p.Prime] (E : Type*) [Field E] [NumberField E] :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra E L)
      (_ : IsAbelianGalois E L) (_ : IsUnramifiedAtInfinitePlaces E L)
      (artin : pPrimaryClassSubgroup p E ≃* Gal(L/E)),
      IsPHilbertField p E L artin := by
  let E0 := baseZero E
  let eE := baseZeroEquiv E
  obtain ⟨H, _, _, _, _, _, artinH, _, hurH, hfrobH, _⟩ := exists_hilbertClassField_full E0
  let _ := instAlgebraPHilbertCarrier p E E0 eE H artinH
  have : IsAbelianGalois E (pHilbertCarrier p E0 H artinH) :=
    instIsAbelianGaloisPHilbertCarrier p E E0 eE H artinH
  have : IsUnramifiedAtInfinitePlaces E (pHilbertCarrier p E0 H artinH) :=
    isUnramifiedInfPHilbertCarrier p E E0 eE H artinH
  let : FiniteDimensional E0 H := Module.Finite.of_restrictScalars_finite ℚ E0 H
  have hur : ∀ w : HeightOneSpectrum (𝓞 (pHilbertCarrier p E0 H artinH)),
      Algebra.IsUnramifiedAt (𝓞 E) w.asIdeal := fun w ↦ by
    have : NumberField (pHilbertSub p E0 H artinH) :=
      NumberField.of_module_finite E0 (pHilbertSub p E0 H artinH)
    have hur0 : ∀ w0 : HeightOneSpectrum (𝓞 (pHilbertSub p E0 H artinH)),
        Algebra.IsUnramifiedAt (𝓞 E0) w0.asIdeal := fun w0 ↦ by
      obtain ⟨QH, hQH_p, hQH_o⟩ := (inferInstance : Nonempty (w0.asIdeal.primesOver (𝓞 H)))
      have : QH.IsPrime := hQH_p
      have : QH.LiesOver w0.asIdeal := hQH_o
      have : Algebra.IsUnramifiedAt (𝓞 E0) QH :=
        hurH ⟨QH, hQH_p, Ideal.ne_bot_of_liesOver_of_ne_bot w0.ne_bot QH⟩
      exact Algebra.IsUnramifiedAt.of_liesOver (𝓞 E0) w0.asIdeal QH
    exact (isGalois_and_isUnramifiedAt_of_ringEquiv eE.symm.toRingEquiv
      (pHilbertRingEquiv p E0 H artinH).symm
      (pHilbertCarrier_symm_comm p E E0 eE H artinH) hur0).2 w
  refine ⟨pHilbertCarrier p E0 H artinH, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, pCarrierArtinEquiv p E E0 eE H artinH,
    { finrank_eq := finrank_pHilbertCarrier p E E0 eE H artinH
      isUnramifiedAt := hur
      isArithFrobAt := fun P Q _ _ ↦ ?_ }⟩
  rw [pCarrierArtinEquiv_pPrimaryProj]
  exact isArithFrobAt_pCarrierArtinHom p E E0 eE H artinH hfrobH P Q

/-- Characterization of finite-place unramifiedness in an intermediate Galois subextension $M / K$
of $L / K$ via containment of the inertia subgroup inside `M.fixingSubgroup`. -/
theorem isUnramifiedAt_under_iff_inertia_le_fixingSubgroup
    {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [IsGalois K L] (M : IntermediateField K L) [IsGalois K M]
    (Q : HeightOneSpectrum (𝓞 L)) :
    Algebra.IsUnramifiedAt (𝓞 K) (Q.under (𝓞 M)).asIdeal ↔
      Q.asIdeal.inertia Gal(L/K) ≤ M.fixingSubgroup := by
  have : NumberField M := NumberField.of_module_finite K M
  have : IsGalois M L := IsGalois.tower_top_of_isGalois K M L
  let w : HeightOneSpectrum (𝓞 M) := Q.under (𝓞 M)
  have : Q.asIdeal.LiesOver w.asIdeal := Ideal.LiesOver.mk rfl
  have : w.asIdeal.IsMaximal := w.isMaximal
  have : Q.asIdeal.IsMaximal := Q.isMaximal
  have : Module.Finite (𝓞 K) (𝓞 M) := Module.Finite.of_restrictScalars_finite ℤ _ _
  have : Module.Finite (𝓞 K) (𝓞 L) := Module.Finite.of_restrictScalars_finite ℤ _ _
  have : Module.Finite (𝓞 M) (𝓞 L) := Module.Finite.of_restrictScalars_finite ℤ _ _
  have : IsGaloisGroup Gal(M/K) (𝓞 K) (𝓞 M) :=
    IsGaloisGroup.of_isIntegralClosure_tower _ ℤ ℚ K M _ _
  have : IsGaloisGroup Gal(L/K) (𝓞 K) (𝓞 L) :=
    IsGaloisGroup.of_isIntegralClosure_tower _ ℤ ℚ K L _ _
  have : IsGaloisGroup Gal(L/M) (𝓞 M) (𝓞 L) :=
    IsGaloisGroup.of_isIntegralClosure_tower _ ℤ ℚ M L _ _
  let : Field (𝓞 K ⧸ Q.asIdeal.under (𝓞 K)) := Ideal.Quotient.field _
  have : Finite (𝓞 K ⧸ Q.asIdeal.under (𝓞 K)) :=
    Ring.HasFiniteQuotients.finiteQuotient (Q.under (𝓞 K)).ne_bot
  let : Field (𝓞 M ⧸ Q.asIdeal.under (𝓞 M)) := Ideal.Quotient.field _
  have : Finite (𝓞 M ⧸ Q.asIdeal.under (𝓞 M)) :=
    Ring.HasFiniteQuotients.finiteQuotient w.ne_bot
  let : Field (𝓞 L ⧸ Q.asIdeal) := Ideal.Quotient.field _
  rw [← Ideal.card_inertia_eq_one_iff_isUnramifiedAt (G := Gal(M/K)),
    Ideal.card_inertia_eq_ramificationIdx_of_isSeparable (R := 𝓞 K) (G := Gal(M/K))]
  have hpos : 0 < Q.asIdeal.ramificationIdx (𝓞 M) := Q.asIdeal.ramificationIdx_pos (𝓞 M)
  have hram_iff : w.asIdeal.ramificationIdx (𝓞 K) = 1 ↔
      Q.asIdeal.ramificationIdx (𝓞 K) = Q.asIdeal.ramificationIdx (𝓞 M) := by
    rw [Ideal.ramificationIdx_tower (R := 𝓞 K) w.asIdeal Q.asIdeal]
    exact ⟨fun h ↦ by rw [h, one_mul],
      fun h ↦ Nat.eq_of_mul_eq_mul_right hpos (h.trans (one_mul _).symm)⟩
  rw [hram_iff,
    ← Ideal.card_inertia_eq_ramificationIdx_of_isSeparable (R := 𝓞 K) (G := Gal(L/K)),
    ← Ideal.card_inertia_eq_ramificationIdx_of_isSeparable (R := 𝓞 M) (G := Gal(L/M))]
  let eqvI : Q.asIdeal.inertia Gal(L/M) ≃
      (M.fixingSubgroup ⊓ Q.asIdeal.inertia Gal(L/K) : Subgroup Gal(L/K)) :=
    ⟨fun ⟨g, hg⟩ ↦
       ⟨g.restrictScalars K, g.commutes, Ideal.mem_inertia.mpr (Ideal.mem_inertia.mp hg)⟩,
     fun ⟨g, hfix, hg⟩ ↦
       ⟨{ g with commutes' := hfix }, Ideal.mem_inertia.mpr (Ideal.mem_inertia.mp hg)⟩,
     fun ⟨_, _⟩ ↦ Subtype.ext (AlgEquiv.ext fun _ ↦ rfl),
     fun ⟨_, _, _⟩ ↦ Subtype.ext (AlgEquiv.ext fun _ ↦ rfl)⟩
  rw [Nat.card_congr eqvI]
  exact ⟨fun hc ↦ inf_eq_right.mp (Subgroup.eq_of_le_of_card_ge inf_le_right hc.symm.ge),
    fun hle ↦ by rw [inf_of_le_right hle]⟩

/-- Universe-polymorphic universal property of `IsPHilbertField` for unramified abelian
$p$-extensions $N / E$ in arbitrary universes. -/
theorem nonempty_algHom_of_isPHilbertField (p : ℕ) [Fact p.Prime]
    {E L N : Type*} [Field E] [NumberField E] [Field L] [NumberField L] [Algebra E L]
    [IsAbelianGalois E L] [hinfL : IsUnramifiedAtInfinitePlaces E L]
    {artin : pPrimaryClassSubgroup p E ≃* Gal(L/E)} (hL : IsPHilbertField p E L artin)
    [Field N] [NumberField N] [Algebra E N] [IsAbelianGalois E N]
    (hdeg : ∃ r : ℕ, Module.finrank E N = p ^ r)
    (hfin : ∀ w : HeightOneSpectrum (𝓞 N), Algebra.IsUnramifiedAt (𝓞 E) w.asIdeal)
    (hinf : IsUnramifiedAtInfinitePlaces E N) :
    Nonempty (N →ₐ[E] L) := by
  let E0 := baseZero E
  let eE := baseZeroEquiv E
  obtain ⟨H, _, _, _, _, _, artinH, _, _, _, hembedH⟩ := exists_hilbertClassField_full E0
  let _ := instAlgebraPHilbertCarrier p E E0 eE H artinH
  obtain ⟨gL⟩ := nonempty_algHom_pHilbertCarrier p E E0 eE H artinH hembedH L
    ⟨_, hL.finrank_eq⟩ hL.isUnramifiedAt hinfL
  have : FiniteDimensional E L := Module.Finite.of_restrictScalars_finite ℚ E L
  have hsurj : Function.Surjective gL :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := gL.toLinearMap)
      (hL.finrank_eq.trans (finrank_pHilbertCarrier p E E0 eE H artinH).symm)).mp gL.injective
  let eL : L ≃ₐ[E] pHilbertCarrier p E0 H artinH := AlgEquiv.ofBijective gL ⟨gL.injective, hsurj⟩
  obtain ⟨gN⟩ := nonempty_algHom_pHilbertCarrier p E E0 eE H artinH hembedH N hdeg hfin hinf
  exact ⟨eL.symm.toAlgHom.comp gN⟩

end PHilbertField

end PaperLib.NumberTheory.Iwasawa
