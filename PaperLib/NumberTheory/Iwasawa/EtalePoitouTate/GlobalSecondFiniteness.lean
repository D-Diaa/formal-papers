module

public import PaperLib.NumberTheory.Iwasawa.EtalePoitouTate.PadicSecondNakayama
public import PaperLib.NumberTheory.Iwasawa.EtalePoitouTate.TransgressionClassGroup

import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Unramified.Basic
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.FiniteExtension
import TauCeti.NumberTheory.NumberField.RingOfIntegers.Transport
import TauCeti.NumberTheory.NumberField.SplitsCompletely.GaloisClosure
import TauCeti.RingTheory.RootsOfUnity.PrimitiveRoots
import TauCeti.RingTheory.RootsOfUnity.ZMod
import TauCeti.RingTheory.Unramified.AlgEquiv

/-!
# Coprime Descent and Global Mod-$\ell^n$ Étale $H^2$ Finiteness

This module proves unconditional global finiteness of mod-$\ell^n$ degree-$2$ étale Tate-twist
cohomology and finite $\mathbb{Z}_\ell$-generation of integral degree-$2$ étale Tate-twist
cohomology for every algebraic number field $F$, finite $S \supseteq S_\ell(F)$, continuous
character $\chi : \mathrm{Gal}(F_S / F) \to \mathbb{Z}_\ell^\times$, and integer twist
$r \in \mathbb{Z}$.

## Main declarations

* `mem_maximalSep_of_subext`, `mem_subext_of_mem_maximalSep`, `map_mem_maximalSep_iff`:
  base-change invariance of `maximalUnramifiedSep` along finite unramified-outside-$S$
  subextensions.
* `finite_h2_modPow_of_primRoot`, `finite_h2_modPow_sep`, `finite_h2_modPow_of_eq_sSup`,
  `finite_h2_modPow_sSup`: global mod-$\ell^n$ degree-$2$ cohomology finiteness across arbitrary
  universes and characters.
* `moduleFinite_h2_of_eq_sSup`, `moduleFinite_h2_padic_sSup`, `finite_h2_padic_of_bdd_sSup`,
  `moduleFinite_h2_padic_rat3`: $\mathbb{Z}_\ell$-module finite generation, bounded-torsion
  finiteness criterion, and unconditional $\mathbb{Q}$ witness.
-/

public section

noncomputable section

open IsDedekindDomain PaperLib.Iwasawa PaperLib.NumberTheory.Iwasawa NumberField TauCeti
open PaperLib.NumberTheory.Iwasawa.EtalePoitouTate.PadicSecondNakayama
open PaperLib.NumberTheory.Iwasawa.EtalePoitouTate.UnramifiedBrauer
open PaperLib.NumberTheory.Iwasawa.EtalePoitouTate.TransgressionClassGroup
open scoped NumberField PaperLib.NumberTheory.Iwasawa.EtalePoitouTate.PadicSecondNakayama
  PaperLib.NumberTheory.Iwasawa.EtalePoitouTate.UnramifiedBrauer
  PaperLib.NumberTheory.Iwasawa.EtalePoitouTate.TransgressionClassGroup Topology nonZeroDivisors

namespace PaperLib.NumberTheory.Iwasawa.EtalePoitouTate.GlobalSecondFiniteness

attribute [local instance]
  Iwasawa.CyclotomicTwist.ModPowTateTwist.instAddCommGroup
  Iwasawa.CyclotomicTwist.ModPowTateTwist.instTopologicalSpace
  Iwasawa.CyclotomicTwist.ModPowTateTwist.instDiscreteTopology
  Iwasawa.CyclotomicTwist.ModPowTateTwist.instIsTopologicalAddGroup
  Iwasawa.CyclotomicTwist.ModPowTateTwist.instFinite
  Iwasawa.CyclotomicTwist.ModPowTateTwist.instSubsingletonZero
  Iwasawa.CyclotomicTwist.ModPowTateTwist.instSMulPadicInt
  Iwasawa.CyclotomicTwist.ModPowTateTwist.instModulePadicInt
  Iwasawa.CyclotomicTwist.ModPowTateTwist.instContinuousSMulPadicInt
  Iwasawa.CyclotomicTwist.ModPowTateTwist.instSMulG
  Iwasawa.CyclotomicTwist.ModPowTateTwist.instDistribMulActionG
  Iwasawa.CyclotomicTwist.ModPowTateTwist.instSMulCommClassGPadicInt
  Iwasawa.CyclotomicTwist.ModPowTateTwist.instContinuousSMulG

universe u

/-! ### 1. Coprime Descent and Global Étale $H^2$ Finiteness -/

section GlobalDescent

private lemma modPowTateTwist_smul_eq_self_of_mod_one {G : Type*} [Group G] [TopologicalSpace G]
    {ℓ : ℕ} [Fact ℓ.Prime] {χ : G →ₜ* ℤ_[ℓ]ˣ} (r : ℤ)
    (htriv : ∀ g : G, PadicInt.toZModPow 1 ((χ g : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) = 1) (g : G)
    (x : CyclotomicTwist.ModPowTateTwist χ r 1) :
    g • x = x := by
  apply CyclotomicTwist.ModPowTateTwist.ext
  rw [CyclotomicTwist.ModPowTateTwist.smul_def, CyclotomicTwist.ModPowTateTwist.val_padicSMul]
  have hu1 : Units.map (PadicInt.toZModPow 1).toMonoidHom (χ g) = 1 :=
    Units.ext (htriv g)
  have hpow1 : Units.map (PadicInt.toZModPow 1).toMonoidHom (CyclotomicTwist.charPow χ r g) = 1 :=
    by rw [CyclotomicTwist.charPow_apply, map_zpow, hu1, one_zpow]
  have hscal : PadicInt.toZModPow 1 ((CyclotomicTwist.charPow χ r g : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) = 1 :=
    congrArg Units.val hpow1
  rw [hscal, one_mul]

/-- Over a base-universe number field `E : Type` containing a primitive `ℓ`-th root of unity `ζ`,
mod-`ℓ` twisted cohomology `H2 Gal(↥M_E/E) (ModPowTateTwist χ r 1)` with trivial mod-`ℓ` character
action is finite whenever `S ⊇ primesAboveSet E ℓ` is finite. -/
theorem finite_h2_modPow_of_primRoot (E : Type) [Field E] [NumberField E]
    {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {ζ : E} (hζ : IsPrimitiveRoot ζ ℓ)
    {S : Set (HeightOneSpectrum (𝓞 E))} (hS_fin : S.Finite) (hSℓ : primesAboveSet E ℓ ⊆ S)
    (χ : Gal(↥(maximalUnramifiedSep E S)/E) →ₜ* ℤ_[ℓ]ˣ) (r : ℤ)
    (htriv : ∀ g : Gal(↥(maximalUnramifiedSep E S)/E),
      PadicInt.toZModPow 1 ((χ g : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) = 1) :
    Finite (ContCohomology.H2 Gal(↥(maximalUnramifiedSep E S)/E)
      (CyclotomicTwist.ModPowTateTwist χ r 1)) := by
  let ME := maximalUnramifiedSep E S
  let NE := ME.fixingSubgroup
  let eGal : (AbsoluteGaloisGroup E ⧸ NE) ≃ₜ* Gal(↥ME/E) :=
    quotientFixingSubgroupEquiv E (SeparableClosure E) ME
  have : NeZero ℓ := ⟨hℓ.out.ne_zero⟩
  have hζ_sep : IsPrimitiveRoot (algebraMap E (SeparableClosure E) ζ) ℓ :=
    hζ.map_of_injective (algebraMap E (SeparableClosure E)).injective
  let ζUnit : (SeparableClosure E)ˣ :=
    Units.mk0 (algebraMap E (SeparableClosure E) ζ) (hζ_sep.ne_zero hℓ.out.ne_zero)
  have hζ_unit : IsPrimitiveRoot ζUnit ℓ := IsPrimitiveRoot.coe_units_iff.mp hζ_sep
  let eMu : ZMod ℓ ≃+ KummerCoeff E ℓ := hζ_unit.zmodEquivRootsOfUnity
  have hg_fix : ∀ (g : AbsoluteGaloisGroup E) (m : KummerCoeff E ℓ), g • m = m := by
    intro g m
    let i : ZMod ℓ := eMu.symm m
    have hm : m = eMu (i.val : ZMod ℓ) := by
      rw [ZMod.natCast_zmod_val, AddEquiv.apply_symm_apply]
    rw [hm]
    apply Additive.toMul.injective
    apply Subtype.ext
    apply Units.ext
    have hcoe := hζ_unit.coe_zmodEquivRootsOfUnity_apply_natCast i.val
    change g (((((eMu (i.val : ZMod ℓ)).toMul : rootsOfUnity ℓ (SeparableClosure E)) :
        (SeparableClosure E)ˣ) : SeparableClosure E)) =
      ((((eMu (i.val : ZMod ℓ)).toMul : rootsOfUnity ℓ (SeparableClosure E)) :
        (SeparableClosure E)ˣ) : SeparableClosure E)
    rw [hcoe, Units.val_pow_eq_pow_val]
    change g ((algebraMap E (SeparableClosure E) ζ) ^ i.val) =
      (algebraMap E (SeparableClosure E) ζ) ^ i.val
    rw [map_pow, g.commutes ζ]
  let eFix : FixedPoints.addSubgroup NE (KummerCoeff E ℓ) ≃+ KummerCoeff E ℓ :=
    AddEquiv.ofBijective (FixedPoints.addSubgroup NE (KummerCoeff E ℓ)).subtype
      ⟨Subtype.val_injective, fun m ↦
        ⟨⟨m, (FixedPoints.mem_addSubgroup NE (KummerCoeff E ℓ) m).mpr fun n ↦ hg_fix n.1 m⟩, rfl⟩⟩
  have hq_triv : ∀ (q : AbsoluteGaloisGroup E ⧸ NE)
      (m : FixedPoints.addSubgroup NE (KummerCoeff E ℓ)), q • m = m := by
    intro q m
    induction q using QuotientGroup.induction_on with
    | H g =>
      apply Subtype.ext
      exact hg_fix g m.1
  let eCoeff : CyclotomicTwist.ModPowTateTwist χ r 1 ≃+
      FixedPoints.addSubgroup NE (KummerCoeff E ℓ) :=
    (CyclotomicTwist.ModPowTateTwist.toZModAddEquiv χ r 1).trans
      ((ZMod.ringEquivCongr (pow_one ℓ)).toAddEquiv.trans (eMu.trans eFix.symm))
  let eH2 := ContCohomology.explicitMap2Equiv Gal(↥ME/E)
    (CyclotomicTwist.ModPowTateTwist χ r 1)
    (AbsoluteGaloisGroup E ⧸ NE) (FixedPoints.addSubgroup NE (KummerCoeff E ℓ))
    eGal eCoeff continuous_of_discreteTopology continuous_of_discreteTopology
    (fun q x ↦ by
      rw [modPowTateTwist_smul_eq_self_of_mod_one r htriv (eGal q) x, hq_triv q (eCoeff x)])
  have : Finite (ContCohomology.H2 (AbsoluteGaloisGroup E ⧸ NE)
      (FixedPoints.addSubgroup NE (KummerCoeff E ℓ))) :=
    finite_h2_kummer_quotient E ℓ hS_fin hSℓ
  exact Finite.of_equiv _ eH2.symm.toEquiv

private lemma isUnramifiedIn_of_algEquiv_tower {F L₁ L₂ : Type*} [Field F]
    [Field L₁] [Algebra F L₁] [Field L₂] [Algebra F L₂]
    (e : L₁ ≃ₐ[F] L₂) {p : Ideal (𝓞 F)} (h : Algebra.IsUnramifiedIn (𝓞 L₁) p) :
    Algebra.IsUnramifiedIn (𝓞 L₂) p := by
  let eInt : 𝓞 L₁ ≃ₐ[𝓞 F] 𝓞 L₂ :=
    { RingOfIntegers.mapRingEquiv e.toRingEquiv with
      commutes' := fun r ↦ RingOfIntegers.ext (e.commutes (r : F)) }
  intro Q hQprime hQlies
  have : Q.IsPrime := hQprime
  let Q₁ : Ideal (𝓞 L₁) := Ideal.comap eInt.toRingHom Q
  have : Q₁.IsPrime := Ideal.comap_isPrime eInt.toRingHom Q
  have hQ₁_lies : Q₁.LiesOver p :=
    ⟨by
      rw [hQlies.over, Ideal.under_def, Ideal.under_def, Ideal.comap_comap]
      exact congrArg (Ideal.comap · Q) (RingHom.ext fun r ↦ (eInt.commutes r).symm)⟩
  exact (AlgEquiv.isUnramifiedAt_iff_of_eq_comap eInt (p := Q₁) rfl).mp
    (h Q₁ inferInstance hQ₁_lies)

private lemma finite_primesOver_set {F E : Type*} [Field F]
    [Field E] [NumberField E] [Algebra F E] {S : Set (HeightOneSpectrum (𝓞 F))}
    (hS : S.Finite) :
    {w : HeightOneSpectrum (𝓞 E) | w.under (𝓞 F) ∈ S}.Finite := by
  have hfib : ∀ v : HeightOneSpectrum (𝓞 F),
      {w : HeightOneSpectrum (𝓞 E) | w.under (𝓞 F) = v}.Finite := by
    intro v
    obtain ⟨x, hx_mem, hx_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot v.ne_bot
    have hxE_ne : algebraMap (𝓞 F) (𝓞 E) x ≠ 0 :=
      (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 F) (𝓞 E))).mpr hx_ne
    have hspan_ne : Ideal.span {algebraMap (𝓞 F) (𝓞 E) x} ≠ ⊥ :=
      Ideal.span_singleton_eq_bot.not.mpr hxE_ne
    refine (Ideal.finite_factors hspan_ne).subset fun w hw ↦ ?_
    rw [Set.mem_ofPred_eq, Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
    have hover : Ideal.comap (algebraMap (𝓞 F) (𝓞 E)) w.asIdeal = v.asIdeal :=
      congrArg HeightOneSpectrum.asIdeal hw
    exact Ideal.mem_comap.mp (hover.symm ▸ hx_mem)
  refine (hS.biUnion fun v _ ↦ hfib v).subset fun w hw ↦ ?_
  exact Set.mem_biUnion hw rfl

/-- If `K / F₀` is a finite extension of base-universe number fields unramified outside `S₀`, then
`separableClosureRingEquiv F₀ K ιK` maps `maximalUnramifiedSep K S_K` into
`maximalUnramifiedSep F₀ S₀`. -/
theorem mem_maximalSep_of_subext
    {F₀ : Type} [Field F₀] [NumberField F₀] {S₀ : Set (HeightOneSpectrum (𝓞 F₀))}
    (K : Type) [Field K] [NumberField K] [Algebra F₀ K] [FiniteDimensional F₀ K]
    (ιK : K →ₐ[F₀] SeparableClosure F₀)
    (hurK : ∀ v : HeightOneSpectrum (𝓞 F₀), v ∉ S₀ → Algebra.IsUnramifiedIn (𝓞 K) v.asIdeal)
    {x : SeparableClosure K}
    (hx : x ∈ maximalUnramifiedSep K {w | w.under (𝓞 F₀) ∈ S₀}) :
    separableClosureRingEquiv F₀ K ιK x ∈ maximalUnramifiedSep F₀ S₀ := by
  let SK : Set (HeightOneSpectrum (𝓞 K)) := {w | w.under (𝓞 F₀) ∈ S₀}
  let eSep := separableClosureRingEquiv F₀ K ιK
  have heSep_alg : ∀ a : K, eSep (algebraMap K (SeparableClosure K) a) = ιK a :=
    separableClosureRingEquiv_algebraMap F₀ K ιK
  obtain ⟨L, hL, hxL⟩ := exists_mem_sepSet_of_mem_sSup hx
  have : FiniteDimensional K L := (mem_unramifiedSepSet_iff.mp hL).1
  have : IsGalois K L := (mem_unramifiedSepSet_iff.mp hL).2.1
  have : NumberField L := NumberField.of_module_finite K L
  let L' : IntermediateField F₀ (SeparableClosure F₀) :=
    { toSubalgebra :=
        { carrier := eSep '' (L : Set (SeparableClosure K))
          add_mem' := by
            rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
            exact ⟨a + b, add_mem ha hb, map_add eSep a b⟩
          zero_mem' := ⟨0, zero_mem L, map_zero eSep⟩
          mul_mem' := by
            rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
            exact ⟨a * b, mul_mem ha hb, map_mul eSep a b⟩
          one_mem' := ⟨1, one_mem L, map_one eSep⟩
          algebraMap_mem' := fun r ↦
            ⟨algebraMap K (SeparableClosure K) (algebraMap F₀ K r),
              IntermediateField.algebraMap_mem L _, by
                rw [heSep_alg]
                exact ιK.commutes r⟩ }
      inv_mem' := by
        rintro _ ⟨a, ha, rfl⟩
        exact ⟨a⁻¹, inv_mem ha, map_inv₀ eSep a⟩ }
  let incKL' : K →ₐ[F₀] L' :=
    { toFun := fun a ↦ ⟨ιK a, algebraMap K (SeparableClosure K) a,
        IntermediateField.algebraMap_mem L a, heSep_alg a⟩
      map_one' := Subtype.ext (map_one ιK)
      map_mul' := fun a b ↦ Subtype.ext (map_mul ιK a b)
      map_zero' := Subtype.ext (map_zero ιK)
      map_add' := fun a b ↦ Subtype.ext (map_add ιK a b)
      commutes' := fun r ↦ Subtype.ext (ιK.commutes r) }
  let : Algebra K L' := incKL'.toRingHom.toAlgebra
  have : IsScalarTower F₀ K L' :=
    IsScalarTower.of_algebraMap_eq fun r ↦ Subtype.ext (ιK.commutes r).symm
  let eLL' : ↥L ≃ₐ[K] ↥L' :=
    { toFun := fun a ↦ ⟨eSep a.1, a.1, a.2, rfl⟩
      invFun := fun b ↦ ⟨eSep.symm b.1, by
        rcases b.2 with ⟨a, ha, hab⟩
        rw [← hab, eSep.symm_apply_apply]
        exact ha⟩
      left_inv := fun a ↦ Subtype.ext (eSep.symm_apply_apply a.1)
      right_inv := fun b ↦ Subtype.ext (eSep.apply_symm_apply b.1)
      map_mul' := fun a b ↦ Subtype.ext (map_mul eSep a.1 b.1)
      map_add' := fun a b ↦ Subtype.ext (map_add eSep a.1 b.1)
      commutes' := fun r ↦ Subtype.ext (heSep_alg r) }
  have : FiniteDimensional K L' := Module.Finite.equiv eLL'.toLinearEquiv
  have : FiniteDimensional F₀ L' := Module.Finite.trans K L'
  have : NumberField L' := NumberField.of_module_finite F₀ L'
  let N' := IntermediateField.normalClosure F₀ L' (SeparableClosure F₀)
  have hL'_le_N' : L' ≤ N' := IntermediateField.le_normalClosure L'
  have : FiniteDimensional F₀ N' :=
    normalClosure.is_finiteDimensional F₀ L' (SeparableClosure F₀)
  have hnormN' : Normal F₀ N' := normalClosure.normal F₀ L' (SeparableClosure F₀)
  have : IsGalois F₀ N' :=
    { to_isSeparable := Algebra.IsSeparable.of_algHom (f := N'.val)
      to_normal := hnormN' }
  have : NumberField N' := NumberField.of_module_finite F₀ N'
  have hur_L' : ∀ v : HeightOneSpectrum (𝓞 F₀), v ∉ S₀ →
      Algebra.IsUnramifiedIn (𝓞 L') v.asIdeal := by
    intro v hvS Q hQp hQl
    have : Q.IsPrime := hQp
    have : Q.LiesOver v.asIdeal := hQl
    let P₁ : Ideal (𝓞 K) := Q.under (𝓞 K)
    have : P₁.IsPrime := Q.comap_isPrime _
    have : Q.LiesOver P₁ := ⟨rfl⟩
    have hP₁v : P₁.LiesOver v.asIdeal :=
      ⟨by
        rw [hQl.over, Ideal.under_def, Ideal.under_def,
          IsScalarTower.algebraMap_eq (𝓞 F₀) (𝓞 K) (𝓞 L'), Ideal.comap_comap]⟩
    have : P₁.LiesOver v.asIdeal := hP₁v
    let wK : HeightOneSpectrum (𝓞 K) :=
      ⟨P₁, inferInstance, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot P₁⟩
    have hwK_not : wK ∉ SK := fun hw ↦ hvS (by
      have heq : wK.under (𝓞 F₀) = v := HeightOneSpectrum.ext hP₁v.over.symm
      rwa [← heq])
    have hur_KL' : Algebra.IsUnramifiedIn (𝓞 L') wK.asIdeal :=
      isUnramifiedIn_of_algEquiv_tower eLL'
        ((mem_unramifiedSepSet_iff.mp hL).2.2 wK hwK_not)
    have : Algebra.IsUnramifiedAt (𝓞 F₀) P₁ :=
      hurK v hvS P₁ inferInstance hP₁v
    have : Algebra.IsUnramifiedAt (𝓞 K) Q := hur_KL' Q hQp ⟨rfl⟩
    exact Algebra.IsUnramifiedAt.comp P₁ Q
  let L'N : IntermediateField F₀ N' := L'.comap N'.val
  have : NumberField L'N := NumberField.of_module_finite F₀ L'N
  let NC : IntermediateField F₀ N' := IntermediateField.normalClosure F₀ L'N N'
  have : FiniteDimensional F₀ NC := normalClosure.is_finiteDimensional F₀ L'N N'
  have : NumberField NC := NumberField.of_module_finite F₀ NC
  have hnc_top : NC = (⊤ : IntermediateField F₀ N') := by
    apply IntermediateField.map_injective N'.val
    have htop_map : (⊤ : IntermediateField F₀ N').map N'.val = N' :=
      SetLike.ext fun z ↦ by
        rw [IntermediateField.mem_map]
        refine ⟨?_, fun hz ↦ ⟨⟨z, hz⟩, IntermediateField.mem_top, rfl⟩⟩
        rintro ⟨y, _, hy⟩
        rw [← hy]
        exact y.2
    rw [htop_map]
    have hle₁ : NC.map N'.val ≤ N' := fun _ hz ↦ by
      rw [IntermediateField.mem_map] at hz
      rcases hz with ⟨y, _, hy⟩
      rw [← hy]
      exact y.2
    have hL'_sub : L' ≤ NC.map N'.val := fun z hz ↦ by
      rw [IntermediateField.mem_map]
      exact ⟨⟨z, hL'_le_N' hz⟩, (IntermediateField.le_normalClosure L'N) hz, rfl⟩
    have : Normal F₀ ↥(NC.map N'.val) :=
      Normal.of_algEquiv (IntermediateField.equivMap NC N'.val)
    have hN'_le : N' ≤ NC.map N'.val :=
      IntermediateField.normalClosure_le_iff_of_normal.mpr hL'_sub
    exact le_antisymm hle₁ hN'_le
  have hur_N' : ∀ v : HeightOneSpectrum (𝓞 F₀), v ∉ S₀ →
      Algebra.IsUnramifiedIn (𝓞 N') v.asIdeal := by
    intro v hvS
    let eL' : L' ≃ₐ[F₀] L'N :=
      { toFun := fun z ↦ ⟨⟨z.1, hL'_le_N' z.2⟩, z.2⟩
        invFun := fun z ↦ ⟨z.1.1, z.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        commutes' := fun _ ↦ rfl }
    have hur_L'N := isUnramifiedIn_of_algEquiv_tower eL' (hur_L' v hvS)
    have hur_nc := (Ideal.isUnramifiedIn_normalClosure_iff v.asIdeal L'N).mpr hur_L'N
    have hmem_nc : ∀ y : N', y ∈ NC := fun y ↦ by
      rw [hnc_top]
      exact IntermediateField.mem_top
    let eN' : ↥NC ≃ₐ[F₀] N' :=
      { toFun := fun z ↦ z.1
        invFun := fun y ↦ ⟨y, hmem_nc y⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        commutes' := fun _ ↦ rfl }
    exact isUnramifiedIn_of_algEquiv_tower eN' hur_nc
  have hN'_mem : N' ∈ unramifiedSepSet F₀ S₀ :=
    mem_unramifiedSepSet_iff.mpr ⟨inferInstance, inferInstance, hur_N'⟩
  rw [maximalUnramifiedSep_def]
  exact le_sSup hN'_mem (hL'_le_N' ⟨x, hxL, rfl⟩)

/-- Conversely, if `ιK(K) ⊆ E` for some `E ∈ unramifiedSepSet F₀ S₀`, every element of
`SeparableClosure K` mapped into `maximalUnramifiedSep F₀ S₀` by
`separableClosureRingEquiv F₀ K ιK` belongs to `maximalUnramifiedSep K S_K`. -/
theorem mem_subext_of_mem_maximalSep
    {F₀ : Type} [Field F₀] [NumberField F₀] {S₀ : Set (HeightOneSpectrum (𝓞 F₀))}
    (K : Type) [Field K] [NumberField K] [Algebra F₀ K]
    (ιK : K →ₐ[F₀] SeparableClosure F₀)
    {E : IntermediateField F₀ (SeparableClosure F₀)} (hEK : ∀ a : K, ιK a ∈ E)
    (hE : E ∈ unramifiedSepSet F₀ S₀) {x : SeparableClosure K}
    (hy : separableClosureRingEquiv F₀ K ιK x ∈ maximalUnramifiedSep F₀ S₀) :
    x ∈ maximalUnramifiedSep K {w | w.under (𝓞 F₀) ∈ S₀} := by
  let SK : Set (HeightOneSpectrum (𝓞 K)) := {w | w.under (𝓞 F₀) ∈ S₀}
  let eSep := separableClosureRingEquiv F₀ K ιK
  have heSep_alg : ∀ a : K, eSep (algebraMap K (SeparableClosure K) a) = ιK a :=
    separableClosureRingEquiv_algebraMap F₀ K ιK
  obtain ⟨L₀, hL₀, hyL₀⟩ := exists_mem_sepSet_of_mem_sSup hy
  let L₁ := E ⊔ L₀
  have hL₁ : L₁ ∈ unramifiedSepSet F₀ S₀ := sup_mem_unramifiedSepSet hE hL₀
  have : FiniteDimensional F₀ L₁ := (mem_unramifiedSepSet_iff.mp hL₁).1
  have : IsGalois F₀ L₁ := (mem_unramifiedSepSet_iff.mp hL₁).2.1
  have : NumberField L₁ := NumberField.of_module_finite F₀ L₁
  let incKL₁ : K →ₐ[F₀] L₁ :=
    { toFun := fun a ↦ ⟨ιK a, (le_sup_left : E ≤ E ⊔ L₀) (hEK a)⟩
      map_one' := Subtype.ext (map_one ιK)
      map_mul' := fun a b ↦ Subtype.ext (map_mul ιK a b)
      map_zero' := Subtype.ext (map_zero ιK)
      map_add' := fun a b ↦ Subtype.ext (map_add ιK a b)
      commutes' := fun r ↦ Subtype.ext (ιK.commutes r) }
  let : Algebra K L₁ := incKL₁.toRingHom.toAlgebra
  have : IsScalarTower F₀ K L₁ :=
    IsScalarTower.of_algebraMap_eq fun r ↦ Subtype.ext (ιK.commutes r).symm
  have : FiniteDimensional K L₁ := Module.Finite.of_restrictScalars_finite F₀ K L₁
  have : Normal K L₁ := Normal.tower_top_of_normal F₀ K L₁
  let L₁K : IntermediateField K (SeparableClosure K) :=
    { toSubalgebra :=
        { carrier := {z | eSep z ∈ L₁}
          add_mem' := fun {a b} ha hb ↦ by
            change eSep (a + b) ∈ L₁
            rw [map_add]
            exact add_mem ha hb
          zero_mem' := by
            change eSep 0 ∈ L₁
            rw [map_zero]
            exact zero_mem L₁
          mul_mem' := fun {a b} ha hb ↦ by
            change eSep (a * b) ∈ L₁
            rw [map_mul]
            exact mul_mem ha hb
          one_mem' := by
            change eSep 1 ∈ L₁
            rw [map_one]
            exact one_mem L₁
          algebraMap_mem' := fun r ↦ by
            change eSep (algebraMap K (SeparableClosure K) r) ∈ L₁
            rw [heSep_alg]
            exact (le_sup_left : E ≤ E ⊔ L₀) (hEK r) }
      inv_mem' := fun {a} ha ↦ by
        change eSep a⁻¹ ∈ L₁
        rw [map_inv₀]
        exact inv_mem ha }
  let eL₁ : ↥L₁K ≃ₐ[K] ↥L₁ :=
    { toFun := fun z ↦ ⟨eSep z.1, z.2⟩
      invFun := fun w ↦ ⟨eSep.symm w.1, by
        change eSep (eSep.symm w.1) ∈ L₁
        rw [eSep.apply_symm_apply]
        exact w.2⟩
      left_inv := fun z ↦ Subtype.ext (eSep.symm_apply_apply z.1)
      right_inv := fun w ↦ Subtype.ext (eSep.apply_symm_apply w.1)
      map_mul' := fun a b ↦ Subtype.ext (map_mul eSep a.1 b.1)
      map_add' := fun a b ↦ Subtype.ext (map_add eSep a.1 b.1)
      commutes' := fun r ↦ Subtype.ext (heSep_alg r) }
  have : FiniteDimensional K L₁K := Module.Finite.equiv eL₁.symm.toLinearEquiv
  have hnormL₁K : Normal K L₁K := Normal.of_algEquiv eL₁.symm
  have : IsGalois K L₁K :=
    { to_isSeparable := Algebra.IsSeparable.of_algHom (f := L₁K.val)
      to_normal := hnormL₁K }
  have : NumberField L₁K := NumberField.of_module_finite K L₁K
  have hur_KL₁ : ∀ w : HeightOneSpectrum (𝓞 K), w ∉ SK →
      Algebra.IsUnramifiedIn (𝓞 L₁) w.asIdeal := by
    intro w hwSK Q hQp hQl
    have : Q.IsPrime := hQp
    have : Q.LiesOver w.asIdeal := hQl
    have : IsScalarTower (𝓞 F₀) (𝓞 K) (𝓞 L₁) :=
      IsScalarTower.of_algebraMap_eq fun r ↦ RingOfIntegers.ext
        (IsScalarTower.algebraMap_apply F₀ K L₁ (r : F₀))
    let v₀ := w.under (𝓞 F₀)
    have hv₀_not : v₀ ∉ S₀ := hwSK
    have hQv₀ : Q.LiesOver v₀.asIdeal :=
      ⟨by
        ext r
        dsimp only [v₀]
        rw [HeightOneSpectrum.under_asIdeal, hQl.over, Ideal.under_def, Ideal.under_def,
          Ideal.mem_comap, Ideal.mem_comap, Ideal.mem_comap,
          IsScalarTower.algebraMap_apply (𝓞 F₀) (𝓞 K) (𝓞 L₁)]⟩
    have : Algebra.IsUnramifiedAt (𝓞 F₀) Q :=
      (mem_unramifiedSepSet_iff.mp hL₁).2.2 v₀ hv₀_not Q hQp hQv₀
    have : IsScalarTower (𝓞 F₀) (𝓞 K) (Localization.AtPrime Q) :=
      IsScalarTower.of_algebraMap_eq fun r ↦ by
        rw [IsScalarTower.algebraMap_apply (𝓞 F₀) (𝓞 L₁) (Localization.AtPrime Q),
          IsScalarTower.algebraMap_apply (𝓞 F₀) (𝓞 K) (𝓞 L₁),
          ← IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 L₁) (Localization.AtPrime Q)]
    exact Algebra.FormallyUnramified.of_restrictScalars (𝓞 F₀) (𝓞 K) (Localization.AtPrime Q)
  have hur_L₁K : ∀ w : HeightOneSpectrum (𝓞 K), w ∉ SK →
      Algebra.IsUnramifiedIn (𝓞 L₁K) w.asIdeal :=
    fun w hwSK ↦ isUnramifiedIn_of_algEquiv_tower eL₁.symm (hur_KL₁ w hwSK)
  have hL₁K_mem : L₁K ∈ unramifiedSepSet K SK :=
    mem_unramifiedSepSet_iff.mpr ⟨inferInstance, inferInstance, hur_L₁K⟩
  rw [maximalUnramifiedSep_def]
  exact le_sSup hL₁K_mem ((le_sup_right : L₀ ≤ E ⊔ L₀) hyL₀)

/-- Base-change equivalence for `maximalUnramifiedSep` along any finite Galois subextension
`E ∈ unramifiedSepSet F₀ S₀`. -/
@[scoped simp]
theorem map_mem_maximalSep_iff {F₀ : Type} [Field F₀] [NumberField F₀]
    {S₀ : Set (HeightOneSpectrum (𝓞 F₀))} {E : IntermediateField F₀ (SeparableClosure F₀)}
    [NumberField E] (hE : E ∈ unramifiedSepSet F₀ S₀) (x : SeparableClosure E) :
    separableClosureRingEquiv F₀ (↥E) E.val x ∈ maximalUnramifiedSep F₀ S₀ ↔
      x ∈ maximalUnramifiedSep (↥E) {w | w.under (𝓞 F₀) ∈ S₀} :=
  ⟨fun hy ↦ mem_subext_of_mem_maximalSep (↥E) E.val (fun a ↦ a.2) hE hy,
    fun hx ↦
      have : FiniteDimensional F₀ E := (mem_unramifiedSepSet_iff.mp hE).1
      mem_maximalSep_of_subext (↥E) E.val (mem_unramifiedSepSet_iff.mp hE).2.2 hx⟩

private lemma finite_h2_modPowTateTwist_subgroup_of_galoisEquiv {G H : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] {ℓ : ℕ} [Fact ℓ.Prime] (χ₀ : G →ₜ* ℤ_[ℓ]ˣ) (r : ℤ)
    (U : Subgroup G) (eGalU : H ≃ₜ* U)
    (hfinH : Finite (ContCohomology.H2 H
      (CyclotomicTwist.ModPowTateTwist
        ((χ₀.comp (ContinuousMonoidHom.subgroupSubtype U)).comp
          ⟨eGalU.toMonoidHom, eGalU.continuous⟩) r 1))) :
    Finite (ContCohomology.H2 U (CyclotomicTwist.ModPowTateTwist χ₀ r 1)) := by
  let χU : U →ₜ* ℤ_[ℓ]ˣ := χ₀.comp (ContinuousMonoidHom.subgroupSubtype U)
  let χH : H →ₜ* ℤ_[ℓ]ˣ := χU.comp ⟨eGalU.toMonoidHom, eGalU.continuous⟩
  have : Finite (ContCohomology.H2 H (CyclotomicTwist.ModPowTateTwist χH r 1)) := hfinH
  let eCoeffU : CyclotomicTwist.ModPowTateTwist χU r 1 ≃+
      CyclotomicTwist.ModPowTateTwist χH r 1 :=
    { toFun := fun a ↦ ⟨a.val⟩
      invFun := fun a ↦ ⟨a.val⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  let eH2U := ContCohomology.explicitMap2Equiv U (CyclotomicTwist.ModPowTateTwist χU r 1)
    H (CyclotomicTwist.ModPowTateTwist χH r 1) eGalU eCoeffU
    continuous_of_discreteTopology continuous_of_discreteTopology (fun σ a ↦ by
      apply CyclotomicTwist.ModPowTateTwist.ext
      change ((eGalU σ • a).val) = (σ • (eCoeffU a)).val
      rw [CyclotomicTwist.ModPowTateTwist.smul_def, CyclotomicTwist.ModPowTateTwist.val_padicSMul,
        CyclotomicTwist.ModPowTateTwist.smul_def, CyclotomicTwist.ModPowTateTwist.val_padicSMul,
        CyclotomicTwist.charPow_apply, CyclotomicTwist.charPow_apply]
      rfl)
  let eResCoeff : CyclotomicTwist.ModPowTateTwist χ₀ r 1 ≃+
      CyclotomicTwist.ModPowTateTwist χU r 1 :=
    { toFun := fun a ↦ ⟨a.val⟩
      invFun := fun a ↦ ⟨a.val⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  let eH2Res := ContCohomology.explicitMap2Equiv U (CyclotomicTwist.ModPowTateTwist χ₀ r 1)
    U (CyclotomicTwist.ModPowTateTwist χU r 1) (ContinuousMulEquiv.refl U) eResCoeff
    continuous_of_discreteTopology continuous_of_discreteTopology (fun u a ↦ by
      apply CyclotomicTwist.ModPowTateTwist.ext
      change (u.1 • a).val = (u • (eResCoeff a)).val
      rw [CyclotomicTwist.ModPowTateTwist.smul_def, CyclotomicTwist.ModPowTateTwist.val_padicSMul,
        CyclotomicTwist.ModPowTateTwist.smul_def, CyclotomicTwist.ModPowTateTwist.val_padicSMul,
        CyclotomicTwist.charPow_apply, CyclotomicTwist.charPow_apply]
      rfl)
  exact Finite.of_equiv _ (eH2Res.trans eH2U).symm.toEquiv

private lemma finite_h2_modPowTateTwist_openSubgroup_aux
    {F₀ : Type} [Field F₀] [NumberField F₀] {ℓ : ℕ} [Fact ℓ.Prime]
    {S₀ : Set (HeightOneSpectrum (𝓞 F₀))} (hS₀_fin : S₀.Finite)
    (hS₀ℓ : primesAboveSet F₀ ℓ ⊆ S₀)
    (χ₀ : Gal(↥(maximalUnramifiedSep F₀ S₀)/F₀) →ₜ* ℤ_[ℓ]ˣ) (r : ℤ)
    (U₀ : Subgroup Gal(↥(maximalUnramifiedSep F₀ S₀)/F₀))
    (htrivU₀ : ∀ u : U₀, PadicInt.toZModPow 1 ((χ₀ u.1 : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) = 1)
    (K : Type) [Field K] [NumberField K] [Algebra F₀ K] [FiniteDimensional F₀ K]
    (ιK : K →ₐ[F₀] SeparableClosure F₀) {ζK : K} (hζK : IsPrimitiveRoot ζK ℓ)
    (hurK : ∀ v : HeightOneSpectrum (𝓞 F₀), v ∉ S₀ → Algebra.IsUnramifiedIn (𝓞 K) v.asIdeal)
    {E : IntermediateField F₀ (SeparableClosure F₀)} (hEK : ∀ a : K, ιK a ∈ E)
    (hE_mem : E ∈ unramifiedSepSet F₀ S₀)
    (hgal_sub : (galoisSubgroup F₀ K ιK).toSubgroup =
      U₀.comap (AlgEquiv.restrictNormalHom (maximalUnramifiedSep F₀ S₀))) :
    Finite (ContCohomology.H2 U₀ (CyclotomicTwist.ModPowTateTwist χ₀ r 1)) := by
  let M₀ := maximalUnramifiedSep F₀ S₀
  have : T2Space Gal(↥M₀/F₀) := krullTopology_t2
  let π₀ : AbsoluteGaloisGroup F₀ →ₜ* Gal(↥M₀/F₀) :=
    ⟨AlgEquiv.restrictNormalHom M₀, InfiniteGalois.restrictNormalHom_continuous M₀⟩
  let SK : Set (HeightOneSpectrum (𝓞 K)) := {w | w.under (𝓞 F₀) ∈ S₀}
  have hSK_fin : SK.Finite := finite_primesOver_set hS₀_fin
  have hSK_ℓ : primesAboveSet K ℓ ⊆ SK := by
    intro w hw
    change w.under (𝓞 F₀) ∈ S₀
    apply hS₀ℓ
    rw [mem_primesAboveSet_iff, HeightOneSpectrum.under_asIdeal, Ideal.under_def, Ideal.mem_comap,
      map_natCast]
    exact mem_primesAboveSet_iff.mp hw
  let MK := maximalUnramifiedSep K SK
  let eSub := galoisSubgroupEquiv F₀ K ιK
  let φW_hom : AbsoluteGaloisGroup K →* U₀ :=
    { toFun := fun g ↦ ⟨π₀ (eSub g).1, by
        let gF₀ : AbsoluteGaloisGroup F₀ := (eSub g).1
        have hmem : gF₀ ∈ (galoisSubgroup F₀ K ιK).toSubgroup := (eSub g).2
        rw [hgal_sub] at hmem
        exact hmem⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun a b ↦ Subtype.ext (by simp) }
  have hφW_cont : Continuous φW_hom :=
    (π₀.continuous.comp (continuous_subtype_val.comp eSub.continuous)).subtype_mk _
  have hφW_surj : Function.Surjective φW_hom := by
    intro u
    obtain ⟨g₀, hg₀⟩ := AlgEquiv.restrictNormalHom_surjective (SeparableClosure F₀) u.1
    have hg₀_mem : g₀ ∈ (galoisSubgroup F₀ K ιK).toSubgroup := by
      rw [hgal_sub]
      change AlgEquiv.restrictNormalHom M₀ g₀ ∈ U₀
      rw [hg₀]
      exact u.2
    refine ⟨eSub.symm ⟨g₀, hg₀_mem⟩, Subtype.ext ?_⟩
    change AlgEquiv.restrictNormalHom M₀ (eSub (eSub.symm ⟨g₀, hg₀_mem⟩)).1 = u.1
    rw [eSub.apply_symm_apply]
    exact hg₀
  have hker_φW : φW_hom.ker = MK.fixingSubgroup := by
    ext g
    rw [MonoidHom.mem_ker, Subtype.ext_iff]
    change AlgEquiv.restrictNormalHom M₀ (eSub g).1 = 1 ↔ g ∈ MK.fixingSubgroup
    rw [← MonoidHom.mem_ker, M₀.restrictNormalHom_ker, IntermediateField.mem_fixingSubgroup_iff,
      IntermediateField.mem_fixingSubgroup_iff]
    let eSep := separableClosureRingEquiv F₀ K ιK
    refine ⟨fun hg x hx ↦ ?_, fun hg y hy ↦ ?_⟩
    · have hx₀ : eSep x ∈ M₀ :=
        mem_maximalSep_of_subext K ιK hurK hx
      have heq := hg (eSep x) hx₀
      rw [galoisSubgroupEquiv_apply_separableClosureRingEquiv] at heq
      exact eSep.injective heq
    · let x := eSep.symm y
      have hy_eq : eSep x = y := eSep.apply_symm_apply y
      rw [← hy_eq] at hy ⊢
      have hx : x ∈ MK :=
        mem_subext_of_mem_maximalSep K ιK hEK hE_mem hy
      rw [galoisSubgroupEquiv_apply_separableClosureRingEquiv, hg x hx]
  let eQM_mul : (AbsoluteGaloisGroup K ⧸ MK.fixingSubgroup) ≃* U₀ :=
    (QuotientGroup.quotientMulEquivOfEq hker_φW.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective φW_hom hφW_surj)
  have heQM_cont : Continuous eQM_mul := by
    refine (QuotientGroup.isQuotientMap_mk MK.fixingSubgroup).continuous_iff.mpr ?_
    have heq_fn : (eQM_mul ∘ QuotientGroup.mk) = φW_hom := funext fun g ↦ by
      change QuotientGroup.quotientKerEquivOfSurjective φW_hom hφW_surj
        (QuotientGroup.quotientMulEquivOfEq hker_φW.symm (QuotientGroup.mk g)) = φW_hom g
      rw [QuotientGroup.quotientMulEquivOfEq_mk]
      rfl
    rw [heq_fn]
    exact hφW_cont
  let eQM : (AbsoluteGaloisGroup K ⧸ MK.fixingSubgroup) ≃ₜ* U₀ :=
    { toMulEquiv := eQM_mul
      continuous_toFun := heQM_cont
      continuous_invFun :=
        (Continuous.homeoOfEquivCompactToT2 (f := eQM_mul.toEquiv) heQM_cont).continuous_invFun }
  let eGalU : Gal(↥MK/K) ≃ₜ* U₀ :=
    (quotientFixingSubgroupEquiv K (SeparableClosure K) MK).symm.trans eQM
  exact finite_h2_modPowTateTwist_subgroup_of_galoisEquiv χ₀ r U₀ eGalU
    (finite_h2_modPow_of_primRoot K hζK hSK_fin hSK_ℓ _ r
      (fun σ ↦ htrivU₀ (eGalU σ)))

/-- **Finiteness of mod-$\ell^n$ $S$-ramified cohomology over base-universe number fields**: for
every `F₀ : Type`, prime `ℓ`, finite `S₀ ⊇ primesAboveSet F₀ ℓ`, continuous character
`χ₀ : Gal(↥M₀/F₀) →ₜ* ℤ_[ℓ]ˣ`, twist `r : ℤ`, and level `n : ℕ`,
`H2 Gal(↥M₀/F₀) (ModPowTateTwist χ₀ r n)` is finite. -/
theorem finite_h2_modPow_sep (F₀ : Type) [Field F₀] [NumberField F₀] (ℓ : ℕ)
    [hℓ : Fact ℓ.Prime] {S₀ : Set (HeightOneSpectrum (𝓞 F₀))} (hS₀_fin : S₀.Finite)
    (hS₀ℓ : primesAboveSet F₀ ℓ ⊆ S₀)
    (χ₀ : Gal(↥(maximalUnramifiedSep F₀ S₀)/F₀) →ₜ* ℤ_[ℓ]ˣ) (r : ℤ) (n : ℕ) :
    Finite (ContCohomology.H2 Gal(↥(maximalUnramifiedSep F₀ S₀)/F₀)
      (CyclotomicTwist.ModPowTateTwist χ₀ r n)) := by
  refine finite_h2_modPow_of_modPrime χ₀ r ?_ n
  let M₀ := maximalUnramifiedSep F₀ S₀
  have : NeZero ℓ := ⟨hℓ.out.ne_zero⟩
  obtain ⟨ζsep, hζsep⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (SeparableClosure F₀) ℓ
  have hS₀_not : ∀ v : HeightOneSpectrum (𝓞 F₀), v ∉ S₀ → (ℓ : 𝓞 F₀) ∉ v.asIdeal :=
    fun _ hv hmem ↦ hv (hS₀ℓ (mem_primesAboveSet_iff.mpr hmem))
  have hζ_mem : ζsep ∈ M₀ :=
    rootOfUnity_mem_maximalSep hS₀_not hζsep.pow_eq_one
  let ζM₀ : ↥M₀ := ⟨ζsep, hζ_mem⟩
  have hζM₀ : IsPrimitiveRoot ζM₀ ℓ := hζsep.of_map_of_injective M₀.val.injective
  let ρ₁ : Gal(↥M₀/F₀) →* (ZMod (ℓ ^ 1))ˣ :=
    (Units.map (PadicInt.toZModPow 1).toMonoidHom).comp χ₀.toMonoidHom
  let ρ₂ : Gal(↥M₀/F₀) →* (ZMod ℓ)ˣ := hζM₀.autToPow F₀
  let U₀ : Subgroup Gal(↥M₀/F₀) := (ρ₁.prod ρ₂).ker
  have hU₁_set : (ρ₁.ker : Set Gal(↥M₀/F₀)) =
      (fun g : Gal(↥M₀/F₀) ↦ PadicInt.toZModPow 1 ((χ₀ g : ℤ_[ℓ]ˣ) : ℤ_[ℓ])) ⁻¹' {1} := by
    ext g
    exact Units.ext_iff
  have hU₁_open : IsOpen (ρ₁.ker : Set Gal(↥M₀/F₀)) := by
    rw [hU₁_set]
    exact (isOpen_discrete {1}).preimage
      ((PadicInt.continuous_toZModPow 1).comp (Units.continuous_val.comp χ₀.continuous))
  let Eζ : IntermediateField F₀ ↥M₀ := IntermediateField.adjoin F₀ {ζM₀}
  have : FiniteDimensional F₀ Eζ :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral ζM₀)
  have hU₂_eq : ρ₂.ker = Eζ.fixingSubgroup := by
    ext g
    rw [MonoidHom.mem_ker, hζM₀.autToPow_eq_one_iff, IntermediateField.mem_fixingSubgroup_iff]
    refine ⟨fun hg x hx ↦ ?_, fun hg ↦ hg ζM₀ (IntermediateField.mem_adjoin_simple_self F₀ ζM₀)⟩
    let Fg : IntermediateField F₀ ↥M₀ :=
      { toSubalgebra :=
          { carrier := {y | g y = y}
            add_mem' := fun {a b} ha hb ↦ by
              change g (a + b) = a + b
              rw [map_add, ha, hb]
            zero_mem' := map_zero g
            mul_mem' := fun {a b} ha hb ↦ by
              change g (a * b) = a * b
              rw [map_mul, ha, hb]
            one_mem' := map_one g
            algebraMap_mem' := g.commutes }
        inv_mem' := fun {a} ha ↦ by
          change g a⁻¹ = a⁻¹
          rw [map_inv₀, ha] }
    have hle : Eζ ≤ Fg := IntermediateField.adjoin_simple_le_iff.mpr hg
    exact hle hx
  have hU₂_open : IsOpen (ρ₂.ker : Set Gal(↥M₀/F₀)) := by
    rw [hU₂_eq]
    exact Eζ.fixingSubgroup_isOpen
  have hU₀_inf : U₀ = ρ₁.ker ⊓ ρ₂.ker := MonoidHom.ker_prod ρ₁ ρ₂
  have hU₀_open : IsOpen (U₀ : Set Gal(↥M₀/F₀)) := by
    rw [hU₀_inf]
    exact hU₁_open.inter hU₂_open
  let embQ := QuotientGroup.kerLift (ρ₁.prod ρ₂)
  have hemb_inj : Function.Injective embQ := QuotientGroup.kerLift_injective (ρ₁.prod ρ₂)
  have : Finite (Gal(↥M₀/F₀) ⧸ U₀) := Finite.of_injective embQ hemb_inj
  have : U₀.FiniteIndex := @Subgroup.finiteIndex_of_finite_quotient _ _ U₀ _
  have hcard_units_lt : Fintype.card (ZMod ℓ)ˣ < ℓ := by
    have hlt := Fintype.card_lt_of_injective_of_notMem (Units.val : (ZMod ℓ)ˣ → ZMod ℓ)
      Units.val_injective (by
        rintro ⟨u, hu⟩
        exact u.ne_zero hu)
    rwa [ZMod.card ℓ] at hlt
  have hnot_dvd_u : ¬ ℓ ∣ Nat.card (ZMod ℓ)ˣ := by
    rw [Nat.card_eq_fintype_card]
    exact Nat.not_dvd_of_pos_of_lt Fintype.card_pos hcard_units_lt
  let eU1 : (ZMod (ℓ ^ 1))ˣ ≃* (ZMod ℓ)ˣ :=
    Units.mapEquiv (ZMod.ringEquivCongr (pow_one ℓ)).toMulEquiv
  have hcard_prod : Nat.card ((ZMod (ℓ ^ 1))ˣ × (ZMod ℓ)ˣ) =
      Nat.card (ZMod ℓ)ˣ * Nat.card (ZMod ℓ)ˣ := by
    rw [Nat.card_prod, Nat.card_congr eU1.toEquiv]
  have hdvd_idx : U₀.index ∣ Nat.card ((ZMod (ℓ ^ 1))ˣ × (ZMod ℓ)ˣ) := by
    rw [Subgroup.index_eq_card]
    have hcard_rng : Nat.card (Gal(↥M₀/F₀) ⧸ U₀) = Nat.card ↥embQ.range :=
      Nat.card_congr (Equiv.ofBijective embQ.rangeRestrict
        ⟨fun a b h ↦ hemb_inj (congrArg Subtype.val h), fun y ↦ by
          rcases y.2 with ⟨x, hx⟩
          exact ⟨x, Subtype.ext hx⟩⟩)
    rw [hcard_rng]
    exact Subgroup.card_subgroup_dvd_card embQ.range
  have hnot_dvd_idx : ¬ ℓ ∣ U₀.index := fun hdvd ↦ by
    have hdvd_p := dvd_trans hdvd hdvd_idx
    rw [hcard_prod] at hdvd_p
    rcases hℓ.out.dvd_mul.mp hdvd_p with h1 | h2
    · exact hnot_dvd_u h1
    · exact hnot_dvd_u h2
  have hcop_idx : Nat.Coprime U₀.index ℓ := (hℓ.out.coprime_iff_not_dvd.mpr hnot_dvd_idx).symm
  have hinj_res := injective_res2_modPow_coprime χ₀ r 1 U₀ hU₀_open hcop_idx
  suffices Finite (ContCohomology.H2 U₀ (CyclotomicTwist.ModPowTateTwist χ₀ r 1)) from
    Finite.of_injective _ hinj_res
  let π₀ : AbsoluteGaloisGroup F₀ →ₜ* Gal(↥M₀/F₀) :=
    ⟨AlgEquiv.restrictNormalHom M₀, InfiniteGalois.restrictNormalHom_continuous M₀⟩
  let W₀ : OpenNormalSubgroup (AbsoluteGaloisGroup F₀) :=
    { toSubgroup := U₀.comap π₀.toMonoidHom
      isOpen' := hU₀_open.preimage π₀.continuous
      isNormal' := inferInstance }
  rcases exists_galoisOpenNormalSubgroup_eq W₀ with ⟨E, hfdE, hgalE, hEW⟩
  have : FiniteDimensional F₀ E := hfdE
  have : IsGalois F₀ E := hgalE
  have : NumberField E := NumberField.of_module_finite F₀ E
  have hEW_sub : E.fixingSubgroup = U₀.comap (AlgEquiv.restrictNormalHom M₀) := by
    have hval := congrArg (fun W : OpenNormalSubgroup (AbsoluteGaloisGroup F₀) ↦ W.toSubgroup) hEW
    rwa [galoisOpenNormalSubgroup_toSubgroup, IntermediateField.fieldRange_val] at hval
  have hM₀_le_Efix : M₀.fixingSubgroup ≤ E.fixingSubgroup := by
    rw [hEW_sub]
    intro g hg
    have hg_ker : g ∈ (AlgEquiv.restrictNormalHom M₀).ker :=
      (M₀.restrictNormalHom_ker (K := F₀) (L := SeparableClosure F₀)).symm ▸ hg
    have hg1 : AlgEquiv.restrictNormalHom M₀ g = 1 := MonoidHom.mem_ker.mp hg_ker
    change AlgEquiv.restrictNormalHom M₀ g ∈ U₀
    rw [hg1]
    exact U₀.one_mem
  have hE_le_M₀ : E ≤ M₀ := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup M₀,
      IntermediateField.le_fixedField_iff_le_fixingSubgroup]
    exact hM₀_le_Efix
  have hE_mem : E ∈ unramifiedSepSet F₀ S₀ :=
    mem_unramifiedSepSet_of_le E hE_le_M₀
  have hζ_in_E : ζsep ∈ E := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup E, IntermediateField.mem_fixedField_iff]
    intro g hg
    rw [hEW_sub] at hg
    have hu : AlgEquiv.restrictNormalHom M₀ g ∈ U₀ := hg
    rw [hU₀_inf] at hu
    have hfixM₀ : (AlgEquiv.restrictNormalHom M₀ g) ζM₀ = ζM₀ :=
      (hζM₀.autToPow_eq_one_iff _).mp hu.2
    have hcomm := g.restrictNormal_commutes M₀ ζM₀
    exact hcomm.symm.trans (congrArg Subtype.val hfixM₀)
  let ζE : E := ⟨ζsep, hζ_in_E⟩
  have hζE : IsPrimitiveRoot ζE ℓ := hζsep.of_map_of_injective E.val.injective
  have hgal_sub : (galoisSubgroup F₀ (↥E) E.val).toSubgroup =
      U₀.comap (AlgEquiv.restrictNormalHom M₀) := by
    rw [galoisSubgroup_toSubgroup, IntermediateField.fieldRange_val, hEW_sub]
  have htrivU₀ : ∀ u : U₀, PadicInt.toZModPow 1 ((χ₀ u.1 : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) = 1 := by
    intro u
    let g : Gal(↥M₀/F₀) := u.1
    have hu : g ∈ U₀ := u.2
    rw [hU₀_inf, Subgroup.mem_inf, ← SetLike.mem_coe, hU₁_set] at hu
    exact hu.1
  exact finite_h2_modPowTateTwist_openSubgroup_aux hS₀_fin hS₀ℓ χ₀ r U₀ htrivU₀ (↥E) E.val hζE
    (mem_unramifiedSepSet_iff.mp hE_mem).2.2 (fun a ↦ a.2) hE_mem hgal_sub

private def primeSpectrumEquiv {F : Type*} {F₀ : Type*} [Field F]
    [Field F₀] (eF : F ≃+* F₀) :
    HeightOneSpectrum (𝓞 F) ≃ HeightOneSpectrum (𝓞 F₀) where
  toFun v :=
    ⟨Ideal.comap (RingOfIntegers.mapRingEquiv eF.symm).toRingHom v.asIdeal,
      Ideal.comap_isPrime _ v.asIdeal,
      (Ideal.comap_mapRingEquiv_eq_bot_iff v.asIdeal eF.symm).not.mpr v.ne_bot⟩
  invFun v₀ :=
    ⟨Ideal.comap (RingOfIntegers.mapRingEquiv eF).toRingHom v₀.asIdeal,
      Ideal.comap_isPrime _ v₀.asIdeal,
      (Ideal.comap_mapRingEquiv_eq_bot_iff v₀.asIdeal eF).not.mpr v₀.ne_bot⟩
  left_inv v := HeightOneSpectrum.ext (by
    ext r
    change (RingOfIntegers.mapRingEquiv eF.symm) ((RingOfIntegers.mapRingEquiv eF) r) ∈
      v.asIdeal ↔ r ∈ v.asIdeal
    have hid : (RingOfIntegers.mapRingEquiv eF.symm) ((RingOfIntegers.mapRingEquiv eF) r) = r :=
      RingOfIntegers.ext (eF.symm_apply_apply (r : F))
    rw [hid])
  right_inv v₀ := HeightOneSpectrum.ext (by
    ext r₀
    change (RingOfIntegers.mapRingEquiv eF) ((RingOfIntegers.mapRingEquiv eF.symm) r₀) ∈
      v₀.asIdeal ↔ r₀ ∈ v₀.asIdeal
    have hid : (RingOfIntegers.mapRingEquiv eF) ((RingOfIntegers.mapRingEquiv eF.symm) r₀) = r₀ :=
      RingOfIntegers.ext (eF.apply_symm_apply (r₀ : F₀))
    rw [hid])

private def subfieldOrderIso {F Ω : Type*} {F₀ Ω₀ : Type*}
    [Field F] [Field Ω] [Algebra F Ω] [Field F₀] [Field Ω₀] [Algebra F₀ Ω₀]
    (eF : F ≃+* F₀) (eClos : Ω ≃+* Ω₀)
    (hcomm : ∀ a : F, eClos (algebraMap F Ω a) = algebraMap F₀ Ω₀ (eF a)) :
    IntermediateField F Ω ≃o IntermediateField F₀ Ω₀ where
  toFun L :=
    { toSubalgebra :=
        { carrier := eClos '' (L : Set Ω)
          add_mem' := by
            rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
            exact ⟨a + b, add_mem ha hb, map_add eClos a b⟩
          zero_mem' := ⟨0, zero_mem L, map_zero eClos⟩
          mul_mem' := by
            rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
            exact ⟨a * b, mul_mem ha hb, map_mul eClos a b⟩
          one_mem' := ⟨1, one_mem L, map_one eClos⟩
          algebraMap_mem' := fun r₀ ↦
            ⟨algebraMap F Ω (eF.symm r₀), IntermediateField.algebraMap_mem L _, by
              rw [hcomm, eF.apply_symm_apply]⟩ }
      inv_mem' := by
        rintro _ ⟨a, ha, rfl⟩
        exact ⟨a⁻¹, inv_mem ha, map_inv₀ eClos a⟩ }
  invFun L₀ :=
    { toSubalgebra :=
        { carrier := eClos.symm '' (L₀ : Set Ω₀)
          add_mem' := by
            rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
            exact ⟨a + b, add_mem ha hb, map_add eClos.symm a b⟩
          zero_mem' := ⟨0, zero_mem L₀, map_zero eClos.symm⟩
          mul_mem' := by
            rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
            exact ⟨a * b, mul_mem ha hb, map_mul eClos.symm a b⟩
          one_mem' := ⟨1, one_mem L₀, map_one eClos.symm⟩
          algebraMap_mem' := fun r ↦
            ⟨algebraMap F₀ Ω₀ (eF r), IntermediateField.algebraMap_mem L₀ _, by
              rw [← hcomm, eClos.symm_apply_apply]⟩ }
      inv_mem' := by
        rintro _ ⟨a, ha, rfl⟩
        exact ⟨a⁻¹, inv_mem ha, map_inv₀ eClos.symm a⟩ }
  left_inv L := SetLike.ext fun x ↦ by
    change x ∈ eClos.symm '' (eClos '' (L : Set Ω)) ↔ x ∈ L
    rw [Set.image_image]
    simp only [eClos.symm_apply_apply, Set.image_id', SetLike.mem_coe]
  right_inv L₀ := SetLike.ext fun y ↦ by
    change y ∈ eClos '' (eClos.symm '' (L₀ : Set Ω₀)) ↔ y ∈ L₀
    rw [Set.image_image]
    simp only [eClos.apply_symm_apply, Set.image_id', SetLike.mem_coe]
  map_rel_iff' {L₁ L₂} := by
    refine ⟨fun h x hx ↦ ?_, fun h _ ⟨x, hx, heq⟩ ↦ ⟨x, h hx, heq⟩⟩
    rcases h ⟨x, hx, rfl⟩ with ⟨x', hx', heq⟩
    rwa [← eClos.injective heq]

private lemma map_mem_unramifiedOutside_of_ringEquiv {F Ω : Type*} {F₀ Ω₀ : Type*}
    [Field F] [NumberField F] [Field Ω] [Algebra F Ω]
    [Field F₀] [NumberField F₀] [Field Ω₀] [Algebra F₀ Ω₀] [Algebra.IsSeparable F₀ Ω₀]
    (eF : F ≃+* F₀) (eClos : Ω ≃+* Ω₀)
    (hcomm : ∀ a : F, eClos (algebraMap F Ω a) = algebraMap F₀ Ω₀ (eF a))
    {S : Set (HeightOneSpectrum (𝓞 F))}
    {L : IntermediateField F Ω}
    (hL : FiniteDimensional F L ∧ IsGalois F L ∧
      ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S → Algebra.IsUnramifiedIn (𝓞 L) v.asIdeal) :
    FiniteDimensional F₀ ↥(subfieldOrderIso eF eClos hcomm L) ∧
      IsGalois F₀ ↥(subfieldOrderIso eF eClos hcomm L) ∧
      ∀ v₀ : HeightOneSpectrum (𝓞 F₀), v₀ ∉ primeSpectrumEquiv eF '' S →
        Algebra.IsUnramifiedIn (𝓞 ↥(subfieldOrderIso eF eClos hcomm L)) v₀.asIdeal := by
  have : FiniteDimensional F L := hL.1
  have : IsGalois F L := hL.2.1
  have : NumberField L := NumberField.of_module_finite F L
  let L₀ := subfieldOrderIso eF eClos hcomm L
  let : Algebra F F₀ := eF.toRingHom.toAlgebra
  let : Algebra F ↥L₀ := ((algebraMap F₀ ↥L₀).comp eF.toRingHom).toAlgebra
  have : IsScalarTower F F₀ ↥L₀ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let eLL₀ : ↥L ≃ₐ[F] ↥L₀ :=
    { toFun := fun x ↦ ⟨eClos x.1, x.1, x.2, rfl⟩
      invFun := fun y ↦ ⟨eClos.symm y.1, by
        rcases y.2 with ⟨x, hx, hxy⟩
        rw [← hxy, eClos.symm_apply_apply]
        exact hx⟩
      left_inv := fun x ↦ Subtype.ext (eClos.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (eClos.apply_symm_apply y.1)
      map_mul' := fun a b ↦ Subtype.ext (map_mul eClos a.1 b.1)
      map_add' := fun a b ↦ Subtype.ext (map_add eClos a.1 b.1)
      commutes' := fun r ↦ Subtype.ext (hcomm r) }
  have : FiniteDimensional F ↥L₀ := Module.Finite.equiv eLL₀.toLinearEquiv
  have hfdF₀L₀ : FiniteDimensional F₀ ↥L₀ := Module.Finite.of_restrictScalars_finite F F₀ ↥L₀
  have : Normal F ↥L₀ := Normal.of_algEquiv eLL₀
  have hnormF₀L₀ : Normal F₀ ↥L₀ := Normal.tower_top_of_normal F F₀ ↥L₀
  have hgalF₀L₀ : IsGalois F₀ ↥L₀ :=
    { to_isSeparable := Algebra.IsSeparable.of_algHom (f := L₀.val)
      to_normal := hnormF₀L₀ }
  have : NumberField ↥L₀ := NumberField.of_module_finite F₀ ↥L₀
  refine ⟨hfdF₀L₀, hgalF₀L₀, fun v₀ hv₀ Q₀ hQ₀p hQ₀l ↦ ?_⟩
  have : Q₀.IsPrime := hQ₀p
  have : Q₀.LiesOver v₀.asIdeal := hQ₀l
  let v : HeightOneSpectrum (𝓞 F) := (primeSpectrumEquiv eF).symm v₀
  have hv_not : v ∉ S := fun hv ↦ hv₀ ⟨v, hv, (primeSpectrumEquiv eF).apply_symm_apply v₀⟩
  let : Algebra (𝓞 F) (𝓞 F₀) := (RingOfIntegers.mapRingEquiv eF).toRingHom.toAlgebra
  let : Algebra (𝓞 F) (𝓞 ↥L₀) :=
    ((algebraMap (𝓞 F₀) (𝓞 ↥L₀)).comp (RingOfIntegers.mapRingEquiv eF).toRingHom).toAlgebra
  have : IsScalarTower (𝓞 F) (𝓞 F₀) (𝓞 ↥L₀) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hQ₀_v : Q₀.LiesOver v.asIdeal :=
    ⟨by
      rw [Ideal.under_def, show algebraMap (𝓞 F) (𝓞 ↥L₀) =
          (algebraMap (𝓞 F₀) (𝓞 ↥L₀)).comp (RingOfIntegers.mapRingEquiv eF).toRingHom from rfl,
        ← Ideal.comap_comap, ← Ideal.under_def, ← hQ₀l.over]
      rfl⟩
  let eIntLL₀ : 𝓞 ↥L ≃ₐ[𝓞 F] 𝓞 ↥L₀ :=
    { RingOfIntegers.mapRingEquiv eLL₀.toRingEquiv with
      commutes' := fun r ↦ RingOfIntegers.ext (eLL₀.commutes (r : F)) }
  let Q : Ideal (𝓞 ↥L) := Ideal.comap eIntLL₀.toRingHom Q₀
  have : Q.IsPrime := Ideal.comap_isPrime eIntLL₀.toRingHom Q₀
  have hQ_v : Q.LiesOver v.asIdeal :=
    ⟨by
      rw [hQ₀_v.over, Ideal.under_def, Ideal.under_def, Ideal.comap_comap]
      exact congrArg (Ideal.comap · Q₀) (RingHom.ext fun r ↦ (eIntLL₀.commutes r).symm)⟩
  have : Algebra.IsUnramifiedAt (𝓞 F) Q₀ :=
    (AlgEquiv.isUnramifiedAt_iff_of_eq_comap eIntLL₀ (p := Q) rfl).mp
      (hL.2.2 v hv_not Q inferInstance hQ_v)
  have : IsScalarTower (𝓞 F) (𝓞 F₀) (Localization.AtPrime Q₀) :=
    IsScalarTower.of_algebraMap_eq fun r ↦ by
      rw [IsScalarTower.algebraMap_apply (𝓞 F) (𝓞 ↥L₀) (Localization.AtPrime Q₀),
        IsScalarTower.algebraMap_apply (𝓞 F) (𝓞 F₀) (𝓞 ↥L₀),
        ← IsScalarTower.algebraMap_apply (𝓞 F₀) (𝓞 ↥L₀) (Localization.AtPrime Q₀)]
  exact Algebra.FormallyUnramified.of_restrictScalars (𝓞 F) (𝓞 F₀) (Localization.AtPrime Q₀)

private def galoisRingEquiv {F M : Type*} {F₀ M₀ : Type*}
    [Field F] [Field M] [Algebra F M] [Normal F M]
    [Field F₀] [Field M₀] [Algebra F₀ M₀] [Normal F₀ M₀]
    (eF : F ≃+* F₀) (eM : M ≃+* M₀)
    (hcomm : ∀ a : F, eM (algebraMap F M a) = algebraMap F₀ M₀ (eF a)) :
    Gal(M/F) ≃ₜ* Gal(M₀/F₀) := by
  let eGal_mul : Gal(M/F) ≃* Gal(M₀/F₀) :=
    { toFun := fun σ ↦
        { toRingEquiv := eM.symm.trans (σ.toRingEquiv.trans eM)
          commutes' := fun r₀ ↦ by
            change eM (σ (eM.symm (algebraMap F₀ M₀ r₀))) = algebraMap F₀ M₀ r₀
            have hr₀ : algebraMap F₀ M₀ r₀ = eM (algebraMap F M (eF.symm r₀)) := by
              rw [hcomm, eF.apply_symm_apply]
            rw [hr₀, eM.symm_apply_apply, σ.commutes] }
      invFun := fun τ ↦
        { toRingEquiv := eM.trans (τ.toRingEquiv.trans eM.symm)
          commutes' := fun r ↦ by
            change eM.symm (τ (eM (algebraMap F M r))) = algebraMap F M r
            rw [hcomm, τ.commutes, ← hcomm, eM.symm_apply_apply] }
      left_inv := fun σ ↦ AlgEquiv.ext fun x ↦ by
        change eM.symm (eM (σ (eM.symm (eM x)))) = σ x
        rw [eM.symm_apply_apply, eM.symm_apply_apply]
      right_inv := fun τ ↦ AlgEquiv.ext fun y ↦ by
        change eM (eM.symm (τ (eM (eM.symm y)))) = τ y
        rw [eM.apply_symm_apply, eM.apply_symm_apply]
      map_mul' := fun σ₁ σ₂ ↦ AlgEquiv.ext fun y ↦ by
        change eM (σ₁ (σ₂ (eM.symm y))) = eM (σ₁ (eM.symm (eM (σ₂ (eM.symm y)))))
        rw [eM.symm_apply_apply] }
  have hcont : Continuous eGal_mul := by
    refine continuous_of_continuousAt_one eGal_mul.toMonoidHom (continuousAt_def.mpr fun U hU ↦ ?_)
    rw [map_one, krullTopology_mem_nhds_one_iff] at hU
    obtain ⟨L₀, hfdL₀, hsubU⟩ := hU
    have : FiniteDimensional F₀ L₀ := hfdL₀
    let isoField := (subfieldOrderIso eF eM hcomm).symm
    let L : IntermediateField F M := isoField L₀
    let : Algebra F₀ F := eF.symm.toRingHom.toAlgebra
    let : Algebra F₀ ↥L := ((algebraMap F ↥L).comp eF.symm.toRingHom).toAlgebra
    have : IsScalarTower F₀ F ↥L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    let eL₀L : ↥L₀ ≃ₐ[F₀] ↥L :=
      { toFun := fun y ↦ ⟨eM.symm y.1, y.1, y.2, rfl⟩
        invFun := fun x ↦ ⟨eM x.1, by
          rcases x.2 with ⟨y, hy, hyx⟩
          rw [← hyx, eM.apply_symm_apply]
          exact hy⟩
        left_inv := fun y ↦ Subtype.ext (eM.apply_symm_apply y.1)
        right_inv := fun x ↦ Subtype.ext (eM.symm_apply_apply x.1)
        map_mul' := fun a b ↦ Subtype.ext (map_mul eM.symm a.1 b.1)
        map_add' := fun a b ↦ Subtype.ext (map_add eM.symm a.1 b.1)
        commutes' := fun r₀ ↦ Subtype.ext (by
          change eM.symm (algebraMap F₀ M₀ r₀) = algebraMap F M (eF.symm r₀)
          rw [← eM.injective.eq_iff, eM.apply_symm_apply, hcomm, eF.apply_symm_apply]) }
    have : FiniteDimensional F₀ ↥L := Module.Finite.equiv eL₀L.toLinearEquiv
    have : FiniteDimensional F ↥L := Module.Finite.of_restrictScalars_finite F₀ F ↥L
    refine Filter.mem_of_superset (L.fixingSubgroup_isOpen.mem_nhds L.fixingSubgroup.one_mem)
      fun σ hσ ↦ hsubU ?_
    rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff] at hσ ⊢
    intro y hy
    change eM (σ (eM.symm y)) = y
    have hxL : eM.symm y ∈ L := ⟨y, hy, rfl⟩
    rw [hσ (eM.symm y) hxL, eM.apply_symm_apply]
  exact { eGal_mul, Continuous.homeoOfEquivCompactToT2 (f := eGal_mul.toEquiv) hcont with }

private lemma finite_h2_modPowTateTwist_of_galoisEquiv {G₁ G₂ : Type*} [Group G₁]
    [TopologicalSpace G₁] [IsTopologicalGroup G₁] [Group G₂] [TopologicalSpace G₂]
    [IsTopologicalGroup G₂] {ℓ : ℕ} [Fact ℓ.Prime]
    (eGal : G₁ ≃ₜ* G₂) (χ₁ : G₁ →ₜ* ℤ_[ℓ]ˣ) (r : ℤ) (n : ℕ)
    (hfin₂ : Finite (ContCohomology.H2 G₂
      (CyclotomicTwist.ModPowTateTwist (χ₁.comp ⟨eGal.symm.toMonoidHom, eGal.symm.continuous⟩)
        r n))) :
    Finite (ContCohomology.H2 G₁ (CyclotomicTwist.ModPowTateTwist χ₁ r n)) := by
  let χ₂ : G₂ →ₜ* ℤ_[ℓ]ˣ := χ₁.comp ⟨eGal.symm.toMonoidHom, eGal.symm.continuous⟩
  have : Finite (ContCohomology.H2 G₂ (CyclotomicTwist.ModPowTateTwist χ₂ r n)) := hfin₂
  let eCoeff : CyclotomicTwist.ModPowTateTwist χ₂ r n ≃+
      CyclotomicTwist.ModPowTateTwist χ₁ r n :=
    { toFun := fun a ↦ ⟨a.val⟩
      invFun := fun a ↦ ⟨a.val⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  let eH2 := ContCohomology.explicitMap2Equiv G₂ (CyclotomicTwist.ModPowTateTwist χ₂ r n)
    G₁ (CyclotomicTwist.ModPowTateTwist χ₁ r n) eGal eCoeff
    continuous_of_discreteTopology continuous_of_discreteTopology (fun g a ↦ by
      apply CyclotomicTwist.ModPowTateTwist.ext
      change (eGal g • a).val = (g • (eCoeff a)).val
      rw [CyclotomicTwist.ModPowTateTwist.smul_def, CyclotomicTwist.ModPowTateTwist.val_padicSMul,
        CyclotomicTwist.ModPowTateTwist.smul_def, CyclotomicTwist.ModPowTateTwist.val_padicSMul]
      have hchar : χ₂ (eGal g) = χ₁ g := by
        change χ₁ (eGal.symm (eGal g)) = χ₁ g
        rw [eGal.symm_apply_apply]
      rw [CyclotomicTwist.charPow_apply, CyclotomicTwist.charPow_apply, hchar]
      rfl)
  exact Finite.of_equiv _ eH2.toEquiv

/-- **Global mod-$\ell^n$ degree-$2$ étale finiteness**: for every algebraic number field
`F : Type u`, prime `ℓ`, finite `S ⊇ primesAboveSet F ℓ`, intermediate field
`M = sSup (unramifiedAlgSet F S)`, continuous character `χ : Gal(↥M/F) →ₜ* ℤ_[ℓ]ˣ`, twist
`r : ℤ`, and level `n : ℕ`, `H2 Gal(↥M/F) (ModPowTateTwist χ r n)` is finite. -/
theorem finite_h2_modPow_of_eq_sSup {F : Type u} [Field F] [NumberField F] (ℓ : ℕ)
    [Fact ℓ.Prime] {S : Set (HeightOneSpectrum (𝓞 F))} (hS_fin : S.Finite)
    (hSℓ : primesAboveSet F ℓ ⊆ S) {M : IntermediateField F (AlgebraicClosure F)} [Normal F M]
    (hM : M = sSup (unramifiedAlgSet F S))
    (χ : Gal(↥M/F) →ₜ* ℤ_[ℓ]ˣ) (r : ℤ) (n : ℕ) :
    Finite (ContCohomology.H2 Gal(↥M/F) (CyclotomicTwist.ModPowTateTwist χ r n)) := by
  let ι₀ : F →ₐ[ℚ] AlgebraicClosure ℚ := IsAlgClosed.lift
  let F₀ : Type := ↥ι₀.fieldRange
  let eF : F ≃+* F₀ := ι₀.equivFieldRange.toRingEquiv
  have : FiniteDimensional ℚ F₀ := ι₀.toLinearMap.finiteDimensional_range
  have : NumberField F₀ := ⟨⟩
  let eAlg : AlgebraicClosure F ≃+* AlgebraicClosure F₀ :=
    IsAlgClosure.equivOfEquiv (AlgebraicClosure F) (AlgebraicClosure F₀) eF
  have : Algebra.IsSeparable F₀ (AlgebraicClosure F₀) :=
    Algebra.IsSeparable.of_integral F₀ (AlgebraicClosure F₀)
  let eTopSep : SeparableClosure F₀ ≃ₐ[F₀] AlgebraicClosure F₀ :=
    { toFun := Subtype.val
      invFun := fun z ↦ ⟨z, mem_separableClosure_iff.mpr (Algebra.IsSeparable.isSeparable F₀ z)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      commutes' := fun _ ↦ rfl }
  let eClos : AlgebraicClosure F ≃+* SeparableClosure F₀ := eAlg.trans eTopSep.symm.toRingEquiv
  have hcomm : ∀ a : F, eClos (algebraMap F (AlgebraicClosure F) a) =
      algebraMap F₀ (SeparableClosure F₀) (eF a) := by
    intro a
    change eTopSep.symm (eAlg (algebraMap F (AlgebraicClosure F) a)) = _
    rw [IsAlgClosure.equivOfEquiv_algebraMap]
    exact eTopSep.symm.commutes (eF a)
  let S₀ : Set (HeightOneSpectrum (𝓞 F₀)) := primeSpectrumEquiv eF '' S
  have hS₀_fin : S₀.Finite := hS_fin.image _
  have hS₀ℓ : primesAboveSet F₀ ℓ ⊆ S₀ := by
    intro v₀ hv₀
    let v := (primeSpectrumEquiv eF).symm v₀
    refine ⟨v, hSℓ ?_, (primeSpectrumEquiv eF).apply_symm_apply v₀⟩
    rw [mem_primesAboveSet_iff]
    change (RingOfIntegers.mapRingEquiv eF) (ℓ : 𝓞 F) ∈ v₀.asIdeal
    rw [map_natCast]
    exact mem_primesAboveSet_iff.mp hv₀
  let isoF := subfieldOrderIso eF eClos hcomm
  have himg_set : isoF '' unramifiedAlgSet F S = unramifiedSepSet F₀ S₀ := by
    ext L₀
    constructor
    · rintro ⟨L, hL, rfl⟩
      exact mem_unramifiedSepSet_iff.mpr
        (map_mem_unramifiedOutside_of_ringEquiv eF eClos hcomm
          (mem_unramifiedAlgSet_iff.mp hL))
    · intro hL₀
      let L := isoF.symm L₀
      refine ⟨L, mem_unramifiedAlgSet_iff.mpr ?_, isoF.apply_symm_apply L₀⟩
      have hcomm_symm : ∀ a₀ : F₀, eClos.symm (algebraMap F₀ (SeparableClosure F₀) a₀) =
          algebraMap F (AlgebraicClosure F) (eF.symm a₀) := fun a₀ ↦ by
        apply eClos.injective
        rw [eClos.apply_symm_apply, hcomm, eF.apply_symm_apply]
      have hS_back : primeSpectrumEquiv eF.symm '' S₀ = S := by
        ext v
        constructor
        · rintro ⟨v₀, ⟨v', hv'S, rfl⟩, rfl⟩
          have heq : primeSpectrumEquiv eF.symm (primeSpectrumEquiv eF v') = v' :=
            (primeSpectrumEquiv eF).left_inv v'
          rwa [heq]
        · intro hvS
          refine ⟨primeSpectrumEquiv eF v, ⟨v, hvS, rfl⟩, ?_⟩
          exact (primeSpectrumEquiv eF).left_inv v
      have : Algebra.IsSeparable F (AlgebraicClosure F) :=
        Algebra.IsSeparable.of_integral F (AlgebraicClosure F)
      have hback := map_mem_unramifiedOutside_of_ringEquiv eF.symm eClos.symm hcomm_symm
        (S := S₀) (L := L₀) (mem_unramifiedSepSet_iff.mp hL₀)
      rw [hS_back] at hback
      exact hback
  let M₀ := maximalUnramifiedSep F₀ S₀
  have hisoM : isoF M = M₀ := by
    rw [hM, isoF.map_sSup, ← sSup_image, himg_set, ← maximalUnramifiedSep_def]
  let eMM₀ : ↥M ≃+* ↥M₀ :=
    { toFun := fun x ↦ ⟨eClos x.1, by
        rw [← hisoM]
        exact ⟨x.1, x.2, rfl⟩⟩
      invFun := fun y ↦ ⟨eClos.symm y.1, by
        have hy' : y.1 ∈ isoF M := hisoM.symm ▸ y.2
        rcases hy' with ⟨x, hx, hxy⟩
        rw [← hxy, eClos.symm_apply_apply]
        exact hx⟩
      left_inv := fun x ↦ Subtype.ext (eClos.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (eClos.apply_symm_apply y.1)
      map_mul' := fun a b ↦ Subtype.ext (map_mul eClos a.1 b.1)
      map_add' := fun a b ↦ Subtype.ext (map_add eClos a.1 b.1) }
  have hcommM : ∀ a : F, eMM₀ (algebraMap F ↥M a) = algebraMap F₀ ↥M₀ (eF a) :=
    fun a ↦ Subtype.ext (hcomm a)
  let eGal : Gal(↥M/F) ≃ₜ* Gal(↥M₀/F₀) := galoisRingEquiv eF eMM₀ hcommM
  exact finite_h2_modPowTateTwist_of_galoisEquiv eGal χ r n
    (finite_h2_modPow_sep F₀ ℓ hS₀_fin hS₀ℓ _ r n)

/-- Direct specialization of `finite_h2_modPow_of_eq_sSup` to
`M = sSup (unramifiedAlgSet F S)`. -/
theorem finite_h2_modPow_sSup (F : Type u) [Field F] [NumberField F] (ℓ : ℕ)
    [Fact ℓ.Prime] {S : Set (HeightOneSpectrum (𝓞 F))} (hS_fin : S.Finite)
    (hSℓ : primesAboveSet F ℓ ⊆ S)
    (χ : Gal(↥(sSup (unramifiedAlgSet F S))/F) →ₜ* ℤ_[ℓ]ˣ) (r : ℤ) (n : ℕ) :
    Finite (ContCohomology.H2 Gal(↥(sSup (unramifiedAlgSet F S))/F)
      (CyclotomicTwist.ModPowTateTwist χ r n)) :=
  finite_h2_modPow_of_eq_sSup ℓ hS_fin hSℓ rfl χ r n

/-- **Global $\mathbb{Z}_\ell$-module finite generation on degree-$2$ étale cohomology**: for every
number field `F : Type u`, prime `ℓ`, finite `S ⊇ primesAboveSet F ℓ`, intermediate field
`M = sSup (unramifiedAlgSet F S)`, continuous character `χ : Gal(↥M/F) →ₜ* ℤ_[ℓ]ˣ`, and
twist `r : ℤ`, `H2 Gal(↥M/F) (PadicTateTwist χ r)` is a finitely generated `ℤ_[ℓ]`-module. -/
theorem moduleFinite_h2_of_eq_sSup {F : Type u} [Field F] [NumberField F] (ℓ : ℕ)
    [Fact ℓ.Prime] {S : Set (HeightOneSpectrum (𝓞 F))} (hS_fin : S.Finite)
    (hSℓ : primesAboveSet F ℓ ⊆ S) {M : IntermediateField F (AlgebraicClosure F)} [Normal F M]
    (hM : M = sSup (unramifiedAlgSet F S))
    (χ : Gal(↥M/F) →ₜ* ℤ_[ℓ]ˣ) (r : ℤ) :
    Module.Finite ℤ_[ℓ] (ContCohomology.H2 Gal(↥M/F) (PadicTateTwist χ r)) :=
  moduleFinite_h2_of_finite_mod χ r
    (finite_h2_modPow_of_eq_sSup ℓ hS_fin hSℓ hM χ r 1)

/-- Direct specialization of `moduleFinite_h2_of_eq_sSup` to
`M = sSup (unramifiedAlgSet F S)`. -/
theorem moduleFinite_h2_padic_sSup (F : Type u) [Field F] [NumberField F] (ℓ : ℕ)
    [Fact ℓ.Prime] {S : Set (HeightOneSpectrum (𝓞 F))} (hS_fin : S.Finite)
    (hSℓ : primesAboveSet F ℓ ⊆ S)
    (χ : Gal(↥(sSup (unramifiedAlgSet F S))/F) →ₜ* ℤ_[ℓ]ˣ) (r : ℤ) :
    Module.Finite ℤ_[ℓ]
      (ContCohomology.H2 Gal(↥(sSup (unramifiedAlgSet F S))/F) (PadicTateTwist χ r)) :=
  moduleFinite_h2_of_eq_sSup ℓ hS_fin hSℓ rfl χ r

/-- **Bounded mod-$\ell^n$ torsion criterion for global integral $H^2$ finiteness**: if the
cardinalities `Nat.card (H2 Gal(↥M/F) (ModPowTateTwist χ r n))` are uniformly bounded across
`n : ℕ`, then `H2 Gal(↥M/F) (PadicTateTwist χ r)` is finite. -/
theorem finite_h2_padic_of_bdd_sSup {F : Type u} [Field F] [NumberField F]
    (ℓ : ℕ) [Fact ℓ.Prime] {S : Set (HeightOneSpectrum (𝓞 F))} (hS_fin : S.Finite)
    (hSℓ : primesAboveSet F ℓ ⊆ S) {M : IntermediateField F (AlgebraicClosure F)} [Normal F M]
    (hM : M = sSup (unramifiedAlgSet F S))
    (χ : Gal(↥M/F) →ₜ* ℤ_[ℓ]ˣ) (r : ℤ)
    {B : ℕ}
    (hbdd : ∀ n : ℕ,
      Nat.card (ContCohomology.H2 Gal(↥M/F) (CyclotomicTwist.ModPowTateTwist χ r n)) ≤ B) :
    Finite (ContCohomology.H2 Gal(↥M/F) (PadicTateTwist χ r)) :=
  finite_h2_padic_of_bdd_modPow χ r
    (finite_h2_modPow_of_eq_sSup ℓ hS_fin hSℓ hM χ r 1) ⟨B, hbdd⟩

/-- **Unconditional ground witness over $\mathbb{Q}$ at $\ell = 3$**: for the trivial continuous
character on `Gal(↥(sSup (unramifiedAlgSet ℚ (primesAboveSet ℚ 3)))/ℚ)`, integral degree-$2$
cohomology is a finitely generated `ℤ_[3]`-module. -/
theorem moduleFinite_h2_padic_rat3 :
    Module.Finite ℤ_[3]
      (ContCohomology.H2 Gal(↥(sSup (unramifiedAlgSet ℚ (primesAboveSet ℚ 3)))/ℚ)
        (PadicTateTwist (1 : Gal(↥(sSup (unramifiedAlgSet ℚ (primesAboveSet ℚ 3)))/ℚ) →ₜ*
          ℤ_[3]ˣ) 2)) :=
  moduleFinite_h2_of_eq_sSup 3 (finite_primesAboveSet ℚ (by decide))
    subset_rfl rfl 1 2

end GlobalDescent

end PaperLib.NumberTheory.Iwasawa.EtalePoitouTate.GlobalSecondFiniteness
