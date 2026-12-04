module

public import PaperLib.NumberTheory.Iwasawa.TateTwistCohomology.KummerBrauerFiniteness

import PaperLib.NumberTheory.Iwasawa.SouleChernSurjectivity.CoprimeGaloisDescent
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.FieldTheory.Normal.Closure
import TauCeti.FieldTheory.Galois.Quotient
import TauCeti.NumberTheory.NumberField.SplitsCompletely.GaloisClosure
import TauCeti.NumberTheory.RamificationInertia.Galois
import TauCeti.NumberTheory.RamificationInertia.Tower
import TauCeti.NumberTheory.RamificationInertia.Unramified
import TauCeti.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# Base-Change Galois Equivalence and All-Weight Mod-$\ell^n$ Étale $H^2$ Finiteness

Building on `Iwasawa.KummerBrauerFiniteness`, this
module proves under standard Lean axioms alone (`propext`, `Classical.choice`, `Quot.sound`) the
unconditional finiteness of continuous Galois cohomology
$H^2(G_{F, S}, (\mathbb{Z}/\ell^n\mathbb{Z})(r))$ across **all** integer weights $r \in \mathbb{Z}$,
all finite levels $n \in \mathbb{N}$, all primes $\ell$, and all number fields $F$,
without importing `SouleEtaleChern`:

1. **`S`-ramified base-change topological Galois equivalence**:
   For any finite extension $E / F$ equipped with $\iota : E \to_{\mathrm{Alg}[F]} F_S$,
   `sSupMaximalFieldEquiv` and `sSupBaseChangeEquiv` identify the open fixing subgroup of $\iota(E)$
   in $\mathrm{Gal}(F_S / F)$ topologically with $\mathrm{Gal}(E_{S_E} / E)$, intertwining the
   $\ell$-adic cyclotomic characters (`sSupBaseChangeEquiv_cyclotomicChar`).
2. **Coprime cyclotomic descent, Bockstein induction, and `Type u` universe transport**:
   Passing to $E_1 = F_0(\zeta_\ell)$ of degree dividing $\ell - 1$ coprime to $\ell$, trivializing
   the mod-$\ell$ twist action, descending via `finite_H2_of_coprime_open`, inducting on $n$ via
   `finite_h2_modPowTateTwist_of_finite_modPrime`, and transporting along
   `exists_small_numberField_equiv` yields `finite_h2_modPowTateTwist_sSup`.
-/

public section

noncomputable section

open Function IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
open TauCeti TauCeti.ContCohomology
open PaperLib.NumberTheory.Iwasawa.CyclotomicTwist PaperLib.Iwasawa.TateTwistTower
  PaperLib.Iwasawa.TateTwistCohomology
open PaperLib.NumberTheory.Iwasawa.UnramifiedFieldTransport
  PaperLib.NumberTheory.Iwasawa.UnramifiedBrauerSandwich
open PaperLib.NumberTheory.Iwasawa.KummerBrauerFiniteness
open PaperLib.NumberTheory.Iwasawa.SouleChernSurjectivity
open scoped PaperLib.NumberTheory.Iwasawa.UnramifiedFieldTransport NumberField Topology

namespace PaperLib.NumberTheory.Iwasawa.CyclotomicTwistDescent

attribute [local instance]
  ModPowTateTwist.instAddCommGroup
  ModPowTateTwist.instTopologicalSpace
  ModPowTateTwist.instDiscreteTopology
  ModPowTateTwist.instIsTopologicalAddGroup
  ModPowTateTwist.instFinite
  ModPowTateTwist.instSubsingletonZero
  ModPowTateTwist.instSMulPadicInt
  ModPowTateTwist.instModulePadicInt
  ModPowTateTwist.instContinuousSMulPadicInt
  ModPowTateTwist.instSMulG
  ModPowTateTwist.instDistribMulActionG
  ModPowTateTwist.instSMulCommClassGPadicInt
  ModPowTateTwist.instContinuousSMulG

universe u

/-! ### 1. Base-Change Galois Equivalence on Maximal `S`-Ramified Extensions -/

section SSupDescent

private theorem exists_finset_fixing_intermediateField {F A : Type*} [Field F] [Field A]
    [Algebra F A] (K : IntermediateField F A) [FiniteDimensional F K] :
    ∃ s : Finset K, ∀ f : A ≃ₐ[F] A,
      (∀ b ∈ s, f (b : A) = (b : A)) → f ∈ K.fixingSubgroup := by
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := F) (M := K)
  refine ⟨s, fun f hf y ↦ ?_⟩
  have hy : y ∈ Submodule.span F (s : Set K) := hs.symm ▸ Submodule.mem_top
  exact Submodule.span_induction (fun b hb ↦ hf b hb) (map_zero f)
    (fun a b _ _ ha hb ↦ by
      change f ((a : A) + (b : A)) = (a : A) + (b : A)
      rw [map_add, show f (a : A) = (a : A) from ha, show f (b : A) = (b : A) from hb])
    (fun c a _ ha ↦ by
      change f (c • (a : A)) = c • (a : A)
      rw [Algebra.smul_def, map_mul, f.commutes c, show f (a : A) = (a : A) from ha]) hy

private lemma zmod_pow_zero_eq {ℓ : ℕ} (a b : ZMod (ℓ ^ 0)) : a = b := by
  have _ : NeZero (ℓ ^ 0) := ⟨by simp⟩
  exact ZMod.val_injective (ℓ ^ 0)
    ((Nat.lt_one_iff.mp (pow_zero ℓ ▸ ZMod.val_lt a)).trans
      (Nat.lt_one_iff.mp (pow_zero ℓ ▸ ZMod.val_lt b)).symm)

private lemma isUnramifiedIn_of_algEquiv_ctd {F K L : Type*} [Field F] [NumberField F]
    [Field K] [NumberField K] [Algebra F K] [Field L] [NumberField L] [Algebra F L]
    (e : K ≃ₐ[F] L) {I : Ideal (𝓞 F)} (hK : Algebra.IsUnramifiedIn (𝓞 K) I) :
    Algebra.IsUnramifiedIn (𝓞 L) I := by
  let _ : Algebra L K := e.symm.toAlgHom.toRingHom.toAlgebra
  have _ : IsScalarTower F L K := IsScalarTower.of_algebraMap_eq fun x ↦ (e.symm.commutes x).symm
  have _ : IsScalarTower (𝓞 F) (𝓞 L) (𝓞 K) := inferInstance
  intro q hq hqI
  have _ : q.IsPrime := hq
  have _ : q.LiesOver I := hqI
  exact TauCeti.RamificationInertia.isUnramifiedAt_of_isUnramifiedIn (S := 𝓞 K) hK q

private def sSupAlgClosureAlgEquiv {F : Type u} [Field F]
    {S : Set (HeightOneSpectrum (𝓞 F))}
    {E : Type u} [Field E] [Algebra F E]
    (ι : E →ₐ[F] ↥(sSup (unramifiedGenSet F S))) :
    @AlgEquiv E (AlgebraicClosure E) (AlgebraicClosure F) _ _ _ _
      (((sSup (unramifiedGenSet F S)).val.comp ι).toRingHom.toAlgebra) := by
  let emb : E →ₐ[F] AlgebraicClosure F := (sSup (unramifiedGenSet F S)).val.comp ι
  let _ : Algebra E (AlgebraicClosure F) := emb.toRingHom.toAlgebra
  have _ : IsScalarTower F E (AlgebraicClosure F) :=
    IsScalarTower.of_algebraMap_eq fun x ↦ (emb.commutes x).symm
  have _ : Algebra.IsAlgebraic E (AlgebraicClosure F) :=
    Algebra.IsAlgebraic.tower_top (K := F) (L := E) (A := AlgebraicClosure F)
  have _ : IsAlgClosure E (AlgebraicClosure F) :=
    { isAlgClosed := AlgebraicClosure.isAlgClosed F
      isAlgebraic := inferInstance }
  exact IsAlgClosure.equiv E (AlgebraicClosure E) (AlgebraicClosure F)

/-- Ring isomorphism `AlgebraicClosure E ≃+* AlgebraicClosure F` extending an `F`-algebra embedding
`ι : E →ₐ[F] ↥(sSup (unramifiedGenSet F S))`. -/
def sSupAlgClosureEquiv {F : Type u} [Field F]
    {S : Set (HeightOneSpectrum (𝓞 F))}
    {E : Type u} [Field E] [Algebra F E]
    (ι : E →ₐ[F] ↥(sSup (unramifiedGenSet F S))) :
    AlgebraicClosure E ≃+* AlgebraicClosure F :=
  let _ : Algebra E (AlgebraicClosure F) :=
    ((sSup (unramifiedGenSet F S)).val.comp ι).toRingHom.toAlgebra
  (sSupAlgClosureAlgEquiv ι).toRingEquiv

/-- Compatibility of `sSupAlgClosureEquiv ι` with `algebraMap E (AlgebraicClosure E)`. -/
@[scoped simp]
theorem sSupAlgClosureEquiv_algebraMap {F : Type u} [Field F]
    {S : Set (HeightOneSpectrum (𝓞 F))}
    {E : Type u} [Field E] [Algebra F E]
    (ι : E →ₐ[F] ↥(sSup (unramifiedGenSet F S))) (e : E) :
    sSupAlgClosureEquiv ι (algebraMap E (AlgebraicClosure E) e) =
      ((ι e : ↥(sSup (unramifiedGenSet F S))) : AlgebraicClosure F) := by
  let _ : Algebra E (AlgebraicClosure F) :=
    ((sSup (unramifiedGenSet F S)).val.comp ι).toRingHom.toAlgebra
  exact (sSupAlgClosureAlgEquiv ι).commutes e

private theorem isUnramifiedOutside_of_sSup_algHom {F : Type u} [Field F] [NumberField F]
    {S : Set (HeightOneSpectrum (𝓞 F))}
    {E : Type u} [Field E] [NumberField E] [Algebra F E]
    (ι : E →ₐ[F] ↥(sSup (unramifiedGenSet F S)))
    {v : HeightOneSpectrum (𝓞 F)} (hv : v ∉ S) :
    Algebra.IsUnramifiedIn (𝓞 E) v.asIdeal := by
  classical
  have _ : IsScalarTower ℚ F E := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  have _ : FiniteDimensional F E := FiniteDimensional.right ℚ F E
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := F) (M := E)
  choose Kf hKf using fun b : s ↦
    exists_mem_unramifiedGenSet_of_mem_sSup (ι b.1).2
  have hfin_sup : ∀ t : Finset s, t.sup Kf ∈ unramifiedGenSet F S :=
    Finset.induction (by simpa using bot_mem_unramifiedGenSet F S) fun a t _ ih ↦ by
      rw [Finset.sup_insert]
      exact sup_mem_unramifiedGenSet (hKf a).1 ih
  let K : IntermediateField F (AlgebraicClosure F) := Finset.univ.sup Kf
  have hK_mem_gen : K ∈ unramifiedGenSet F S := hfin_sup Finset.univ
  rcases mem_unramifiedGenSet_iff.mp hK_mem_gen with ⟨hK_fin, _, hK_ur⟩
  have _ : FiniteDimensional F K := hK_fin
  have _ : NumberField K := NumberField.of_module_finite F K
  let embAlg : E →ₐ[F] AlgebraicClosure F := (sSup (unramifiedGenSet F S)).val.comp ι
  have hE_le_K : ∀ x : E, embAlg x ∈ K := fun x ↦ by
    have hx_span : x ∈ Submodule.span F (s : Set E) := hs.symm ▸ Submodule.mem_top
    refine Submodule.span_induction
      (fun y hy ↦ Finset.le_sup (f := Kf) (Finset.mem_univ ⟨y, hy⟩) (hKf ⟨y, hy⟩).2)
      (show embAlg 0 ∈ K from (map_zero embAlg).symm ▸ zero_mem K)
      (fun a b _ _ ha hb ↦ show embAlg (a + b) ∈ K from (map_add embAlg a b).symm ▸ add_mem ha hb)
      (fun c y _ ha ↦ by
        change embAlg (c • y) ∈ K
        rw [Algebra.smul_def, map_mul, embAlg.commutes c]
        exact mul_mem (K.algebraMap_mem c) ha) hx_span
  let embEK : E →ₐ[F] K :=
    { toFun := fun x ↦ ⟨embAlg x, hE_le_K x⟩
      map_one' := Subtype.ext (map_one embAlg)
      map_mul' := fun x y ↦ Subtype.ext (map_mul embAlg x y)
      map_zero' := Subtype.ext (map_zero embAlg)
      map_add' := fun x y ↦ Subtype.ext (map_add embAlg x y)
      commutes' := fun c ↦ Subtype.ext (embAlg.commutes c) }
  let _ : Algebra E K := embEK.toRingHom.toAlgebra
  have _ : IsScalarTower F E K := IsScalarTower.of_algebraMap_eq fun c ↦ (embEK.commutes c).symm
  have _ : IsScalarTower (𝓞 E) (𝓞 K) K := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower (𝓞 E) E K := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : Module.Finite (𝓞 F) (𝓞 E) := IsIntegralClosure.finite (𝓞 F) F E (𝓞 E)
  have _ : Module.Finite (𝓞 E) (𝓞 K) := IsIntegralClosure.finite (𝓞 E) E K (𝓞 K)
  have _ : FaithfulSMul (𝓞 E) (𝓞 K) := FaithfulSMul.of_field_isFractionRing (𝓞 E) (𝓞 K) E K
  have _ : Algebra.IsIntegral (𝓞 F) (𝓞 E) := Algebra.IsIntegral.tower_top ℤ
  have _ : Algebra.IsIntegral (𝓞 E) (𝓞 K) := Algebra.IsIntegral.tower_top ℤ
  rw [Algebra.isUnramifiedIn_iff_forall_ramificationIdx_eq_one]
  intro Q hQp hQl
  have _ : Q.IsPrime := hQp
  have _ : Q.LiesOver v.asIdeal := hQl
  have hQ_ne : Q ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q
  let wE : HeightOneSpectrum (𝓞 E) := ⟨Q, hQp, hQ_ne⟩
  obtain ⟨wK, hwK_under⟩ := HeightOneSpectrum.under_surjective (𝓞 E) (B := 𝓞 K) wE
  have _ : wK.asIdeal.LiesOver Q := HeightOneSpectrum.under_eq_iff_liesOver.mp hwK_under
  have hwK_v : wK.asIdeal.LiesOver v.asIdeal := Ideal.LiesOver.trans wK.asIdeal Q v.asIdeal
  have _ : wK.asIdeal.LiesOver v.asIdeal := hwK_v
  have hramK : wK.asIdeal.ramificationIdx (𝓞 F) = 1 :=
    (hK_ur v hv).ramificationIdx_eq_one hwK_v
  have htower := Ideal.ramificationIdx_tower (R := 𝓞 F) Q wK.asIdeal
  exact (mul_eq_one.mp (htower.symm.trans hramK)).1

private theorem sSupBaseChange_symm_mem {F : Type u} [Field F] [NumberField F]
    {S : Set (HeightOneSpectrum (𝓞 F))}
    {E : Type u} [Field E] [NumberField E] [Algebra F E] [Algebra.IsIntegral (𝓞 F) (𝓞 E)]
    (ι : E →ₐ[F] ↥(sSup (unramifiedGenSet F S)))
    {x : AlgebraicClosure F} (hx : x ∈ sSup (unramifiedGenSet F S)) :
    (sSupAlgClosureEquiv ι).symm x ∈
      sSup (unramifiedGenSet E (HeightOneSpectrum.primesAbove (𝓞 F) (𝓞 E) S)) := by
  have _ : IsScalarTower ℚ F E := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  have _ : FiniteDimensional F E := FiniteDimensional.right ℚ F E
  have _ : IsScalarTower (𝓞 F) (𝓞 E) E := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower (𝓞 F) F E := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let S_E := HeightOneSpectrum.primesAbove (𝓞 F) (𝓞 E) S
  let embEAlg : E →ₐ[F] AlgebraicClosure F := (sSup (unramifiedGenSet F S)).val.comp ι
  let eAlg : AlgebraicClosure E ≃+* AlgebraicClosure F := sSupAlgClosureEquiv ι
  obtain ⟨K, hK_gen, hxK⟩ := exists_mem_unramifiedGenSet_of_mem_sSup hx
  let Ealg : IntermediateField F (AlgebraicClosure F) := embEAlg.fieldRange
  let eqvEalg : E ≃ₐ[F] Ealg := embEAlg.equivFieldRange
  have _ : FiniteDimensional F Ealg := Module.Finite.equiv eqvEalg.toLinearEquiv
  have _ : NumberField Ealg := NumberField.of_module_finite F Ealg
  have hurEalg : ∀ v ∉ S, Algebra.IsUnramifiedIn (𝓞 Ealg) v.asIdeal := fun v hv ↦
    isUnramifiedIn_of_algEquiv_ctd eqvEalg (isUnramifiedOutside_of_sSup_algHom ι hv)
  let N_E : IntermediateField F (AlgebraicClosure F) :=
    IntermediateField.normalClosure F Ealg (AlgebraicClosure F)
  have hnc_fin : FiniteDimensional F N_E :=
    normalClosure.is_finiteDimensional F Ealg (AlgebraicClosure F)
  have hnc_gal : IsGalois F N_E :=
    { to_isSeparable := Algebra.IsSeparable.of_integral F _
      to_normal := normalClosure.normal F Ealg (AlgebraicClosure F) }
  have _ : FiniteDimensional F N_E := hnc_fin
  have _ : IsGalois F N_E := hnc_gal
  have _ : NumberField N_E := NumberField.of_module_finite F N_E
  have hur_nc : ∀ v ∉ S, Algebra.IsUnramifiedIn (𝓞 N_E) v.asIdeal := fun v hv ↦ by
    let EalgN : IntermediateField F N_E := Ealg.comap N_E.val
    let eEN : EalgN ≃ₐ[F] Ealg :=
      { toFun := fun z ↦ ⟨z.1.1, z.2⟩
        invFun := fun z ↦ ⟨⟨z.1, IntermediateField.le_normalClosure Ealg z.2⟩, z.2⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl, commutes' := fun _ ↦ rfl }
    have hur1 : Algebra.IsUnramifiedIn (𝓞 ↥(IntermediateField.normalClosure F EalgN N_E))
        v.asIdeal :=
      (Ideal.isUnramifiedIn_normalClosure_iff v.asIdeal EalgN).mpr
        (isUnramifiedIn_of_algEquiv_ctd eEN.symm (hurEalg v hv))
    have hnc_top : IntermediateField.normalClosure F EalgN N_E = ⊤ := by
      rw [eq_top_iff]
      intro z _
      let subN : IntermediateField F (AlgebraicClosure F) :=
        (IntermediateField.normalClosure F EalgN N_E).map N_E.val
      have hsub : Ealg ≤ subN := fun y hy ↦
        ⟨⟨y, IntermediateField.le_normalClosure Ealg hy⟩,
          IntermediateField.le_normalClosure EalgN hy, rfl⟩
      have _ : Normal F subN := Normal.of_algEquiv
        (IntermediateField.equivMap (IntermediateField.normalClosure F EalgN N_E) N_E.val)
      have hle : N_E ≤ subN :=
        (IntermediateField.normalClosure_mono Ealg subN hsub).trans_eq
          (IntermediateField.normalClosure_of_normal subN)
      obtain ⟨w, hw, hwz⟩ := hle z.2
      exact (Subtype.ext hwz : w = z) ▸ hw
    exact isUnramifiedIn_of_algEquiv_ctd
      ((IntermediateField.equivOfEq hnc_top).trans IntermediateField.topEquiv) hur1
  have hNE_gen : N_E ∈ unramifiedGenSet F S :=
    mem_unramifiedGenSet_iff.mpr ⟨hnc_fin, hnc_gal, hur_nc⟩
  let L : IntermediateField F (AlgebraicClosure F) := K ⊔ N_E
  have hL_gen : L ∈ unramifiedGenSet F S := sup_mem_unramifiedGenSet hK_gen hNE_gen
  rcases mem_unramifiedGenSet_iff.mp hL_gen with ⟨hfinL, hgalL, hurL⟩
  have _ : FiniteDimensional F L := hfinL
  have _ : IsGalois F L := hgalL
  have _ : NumberField L := NumberField.of_module_finite F L
  have hE_le_L : ∀ e : E, embEAlg e ∈ L := fun e ↦
    (le_sup_right : N_E ≤ L) (IntermediateField.le_normalClosure Ealg ⟨e, rfl⟩)
  let LE : IntermediateField E (AlgebraicClosure E) :=
    { carrier := eAlg ⁻¹' (L : Set (AlgebraicClosure F))
      add_mem' := fun {a b} ha hb ↦
        show eAlg (a + b) ∈ L from (map_add eAlg a b).symm ▸ add_mem ha hb
      zero_mem' := show eAlg 0 ∈ L from (map_zero eAlg).symm ▸ zero_mem L
      mul_mem' := fun {a b} ha hb ↦
        show eAlg (a * b) ∈ L from (map_mul eAlg a b).symm ▸ mul_mem ha hb
      one_mem' := show eAlg 1 ∈ L from (map_one eAlg).symm ▸ one_mem L
      inv_mem' := fun {a} ha ↦
        show eAlg a⁻¹ ∈ L from (map_inv₀ eAlg a).symm ▸ inv_mem ha
      algebraMap_mem' := fun e ↦
        show eAlg (algebraMap E _ e) ∈ L from
          (sSupAlgClosureEquiv_algebraMap ι e).symm ▸ hE_le_L e }
  let embEL : E →ₐ[F] L :=
    { toFun := fun e ↦ ⟨embEAlg e, hE_le_L e⟩
      map_one' := Subtype.ext (map_one embEAlg)
      map_mul' := fun a b ↦ Subtype.ext (map_mul embEAlg a b)
      map_zero' := Subtype.ext (map_zero embEAlg)
      map_add' := fun a b ↦ Subtype.ext (map_add embEAlg a b)
      commutes' := fun c ↦ Subtype.ext (embEAlg.commutes c) }
  let _ : Algebra E L := embEL.toRingHom.toAlgebra
  have _ : IsScalarTower F E L := IsScalarTower.of_algebraMap_eq fun c ↦ (embEL.commutes c).symm
  have _ : IsScalarTower (𝓞 E) E L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower (𝓞 E) (𝓞 L) L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : FiniteDimensional E L := FiniteDimensional.right F E L
  have _ : IsGalois E L := IsGalois.tower_top_of_isGalois F E L
  let eqvLE : LE ≃ₐ[E] L :=
    { toFun := fun z ↦ ⟨eAlg z.1, z.2⟩
      invFun := fun y ↦ ⟨eAlg.symm y.1,
        show eAlg (eAlg.symm y.1) ∈ L from (eAlg.apply_symm_apply y.1).symm ▸ y.2⟩
      left_inv := fun z ↦ Subtype.ext (eAlg.symm_apply_apply z.1)
      right_inv := fun y ↦ Subtype.ext (eAlg.apply_symm_apply y.1)
      map_mul' := fun z₁ z₂ ↦ Subtype.ext (map_mul eAlg z₁.1 z₂.1)
      map_add' := fun z₁ z₂ ↦ Subtype.ext (map_add eAlg z₁.1 z₂.1)
      commutes' := fun e ↦ Subtype.ext (sSupAlgClosureEquiv_algebraMap ι e) }
  have _ : FiniteDimensional E LE := Module.Finite.equiv eqvLE.symm.toLinearEquiv
  have _ : IsGalois E LE := IsGalois.of_algEquiv eqvLE.symm
  have _ : NumberField LE := NumberField.of_module_finite E LE
  have hurLE : ∀ w : HeightOneSpectrum (𝓞 E), w ∉ S_E →
      Algebra.IsUnramifiedIn (𝓞 LE) w.asIdeal := fun w hw ↦ by
    have hv : w.under (𝓞 F) ∉ S :=
      mt (HeightOneSpectrum.mem_primesAbove_iff (𝓞 F) (𝓞 E) S w).mpr hw
    have _ : Module.Finite (𝓞 E) (𝓞 L) := IsIntegralClosure.finite (𝓞 E) E L (𝓞 L)
    have _ : Algebra.IsIntegral (𝓞 E) (𝓞 L) := Algebra.IsIntegral.tower_top ℤ
    have hurL_E : Algebra.IsUnramifiedIn (𝓞 L) w.asIdeal := by
      rw [Algebra.isUnramifiedIn_iff_forall_ramificationIdx_eq_one]
      intro R hRp hRl
      have _ : R.IsPrime := hRp
      have _ : R.LiesOver w.asIdeal := hRl
      have hRl_F : R.LiesOver (w.under (𝓞 F)).asIdeal :=
        Ideal.LiesOver.trans R w.asIdeal (w.under (𝓞 F)).asIdeal
      have _ : R.LiesOver (w.under (𝓞 F)).asIdeal := hRl_F
      have hramF : R.ramificationIdx (𝓞 F) = 1 := (hurL _ hv).ramificationIdx_eq_one hRl_F
      have htow := Ideal.ramificationIdx_tower (R := 𝓞 F) w.asIdeal R
      exact (mul_eq_one.mp (htow.symm.trans hramF)).2
    exact isUnramifiedIn_of_algEquiv_ctd eqvLE.symm hurL_E
  exact le_sSup (mem_unramifiedGenSet_iff.mpr ⟨inferInstance, inferInstance, hurLE⟩)
    (show eAlg (eAlg.symm x) ∈ L from
      (eAlg.apply_symm_apply x).symm ▸ (le_sup_left : K ≤ L) hxK)

private theorem sSupBaseChange_mem {F : Type u} [Field F] [NumberField F]
    {S : Set (HeightOneSpectrum (𝓞 F))}
    {E : Type u} [Field E] [NumberField E] [Algebra F E] [Algebra.IsIntegral (𝓞 F) (𝓞 E)]
    (ι : E →ₐ[F] ↥(sSup (unramifiedGenSet F S))) {z : AlgebraicClosure E}
    (hz : z ∈ sSup (unramifiedGenSet E (HeightOneSpectrum.primesAbove (𝓞 F) (𝓞 E) S))) :
    sSupAlgClosureEquiv ι z ∈ sSup (unramifiedGenSet F S) := by
  have _ : IsScalarTower ℚ F E := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  have _ : FiniteDimensional F E := FiniteDimensional.right ℚ F E
  let S_E := HeightOneSpectrum.primesAbove (𝓞 F) (𝓞 E) S
  let embEAlg : E →ₐ[F] AlgebraicClosure F := (sSup (unramifiedGenSet F S)).val.comp ι
  let eAlg : AlgebraicClosure E ≃+* AlgebraicClosure F := sSupAlgClosureEquiv ι
  obtain ⟨L, hL_gen, hzL⟩ := exists_mem_unramifiedGenSet_of_mem_sSup hz
  rcases mem_unramifiedGenSet_iff.mp hL_gen with ⟨hL_fin, hL_gal, hL_ur⟩
  have _ : FiniteDimensional E L := hL_fin
  have _ : IsGalois E L := hL_gal
  have _ : NumberField L := NumberField.of_module_finite E L
  let LF : IntermediateField F (AlgebraicClosure F) :=
    { carrier := eAlg '' (L : Set (AlgebraicClosure E))
      add_mem' := by
        rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
        exact ⟨a + b, add_mem ha hb, map_add eAlg a b⟩
      zero_mem' := ⟨0, zero_mem L, map_zero eAlg⟩
      mul_mem' := by
        rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
        exact ⟨a * b, mul_mem ha hb, map_mul eAlg a b⟩
      one_mem' := ⟨1, one_mem L, map_one eAlg⟩
      inv_mem' := by
        rintro _ ⟨a, ha, rfl⟩
        exact ⟨a⁻¹, inv_mem ha, map_inv₀ eAlg a⟩
      algebraMap_mem' := fun c ↦
        ⟨algebraMap E _ (algebraMap F E c), L.algebraMap_mem _,
          (sSupAlgClosureEquiv_algebraMap ι (algebraMap F E c)).trans
            (congrArg Subtype.val (ι.commutes c))⟩ }
  let embELF : E →ₐ[F] LF :=
    { toFun := fun e ↦ ⟨embEAlg e,
        ⟨algebraMap E (AlgebraicClosure E) e, L.algebraMap_mem e,
          sSupAlgClosureEquiv_algebraMap ι e⟩⟩
      map_one' := Subtype.ext (map_one embEAlg)
      map_mul' := fun a b ↦ Subtype.ext (map_mul embEAlg a b)
      map_zero' := Subtype.ext (map_zero embEAlg)
      map_add' := fun a b ↦ Subtype.ext (map_add embEAlg a b)
      commutes' := fun c ↦ Subtype.ext (embEAlg.commutes c) }
  let _ : Algebra E LF := embELF.toRingHom.toAlgebra
  have _ : IsScalarTower F E LF := IsScalarTower.of_algebraMap_eq fun c ↦ (embELF.commutes c).symm
  have _ : IsScalarTower (𝓞 F) F LF := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower (𝓞 E) E LF := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower (𝓞 E) (𝓞 LF) LF := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let eqvLF : L ≃ₐ[E] LF :=
    { toFun := fun a ↦ ⟨eAlg a.1, ⟨a.1, a.2, rfl⟩⟩
      invFun := fun b ↦ ⟨eAlg.symm b.1, by
        obtain ⟨a, ha, hab⟩ := b.2
        exact (hab ▸ eAlg.symm_apply_apply a).symm ▸ ha⟩
      left_inv := fun a ↦ Subtype.ext (eAlg.symm_apply_apply a.1)
      right_inv := fun b ↦ Subtype.ext (eAlg.apply_symm_apply b.1)
      map_mul' := fun a₁ a₂ ↦ Subtype.ext (map_mul eAlg a₁.1 a₂.1)
      map_add' := fun a₁ a₂ ↦ Subtype.ext (map_add eAlg a₁.1 a₂.1)
      commutes' := fun e ↦ Subtype.ext (sSupAlgClosureEquiv_algebraMap ι e) }
  have _ : FiniteDimensional E LF := Module.Finite.equiv eqvLF.toLinearEquiv
  have _ : FiniteDimensional F LF := Module.Finite.trans E LF
  have _ : NumberField LF := NumberField.of_module_finite F LF
  have hurLF_F : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S →
      Algebra.IsUnramifiedIn (𝓞 LF) v.asIdeal := fun v hv ↦ by
    have hurE_v := isUnramifiedOutside_of_sSup_algHom ι hv
    have hurLF_E : ∀ w : HeightOneSpectrum (𝓞 E), w ∉ S_E →
        Algebra.IsUnramifiedIn (𝓞 LF) w.asIdeal := fun w hw ↦
      isUnramifiedIn_of_algEquiv_ctd eqvLF (hL_ur w hw)
    have _ : Module.Finite (𝓞 F) (𝓞 LF) := IsIntegralClosure.finite (𝓞 F) F LF (𝓞 LF)
    have _ : Algebra.IsIntegral (𝓞 F) (𝓞 LF) := Algebra.IsIntegral.tower_top ℤ
    rw [Algebra.isUnramifiedIn_iff_forall_ramificationIdx_eq_one]
    intro Q hQp hQl
    have _ : Q.IsPrime := hQp
    have _ : Q.LiesOver v.asIdeal := hQl
    let wE : HeightOneSpectrum (𝓞 E) :=
      ⟨Q.under (𝓞 E), hQp.under (𝓞 E),
        Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot (Q.under (𝓞 E))⟩
    have hwE_lies : wE.asIdeal.LiesOver v.asIdeal :=
      ⟨by rw [hQl.over, Ideal.under_def, Ideal.under_def,
        IsScalarTower.algebraMap_eq (𝓞 F) (𝓞 E) (𝓞 LF), Ideal.comap_comap]⟩
    have _ : wE.asIdeal.LiesOver v.asIdeal := hwE_lies
    have hwE_not_S : wE ∉ S_E := fun hmem ↦
      hv ((HeightOneSpectrum.under_eq_iff_liesOver.mpr hwE_lies) ▸
        (HeightOneSpectrum.mem_primesAbove_iff (𝓞 F) (𝓞 E) S wE).mp hmem)
    have hramE : wE.asIdeal.ramificationIdx (𝓞 F) = 1 := hurE_v.ramificationIdx_eq_one hwE_lies
    have _ : Module.Finite (𝓞 E) (𝓞 LF) := IsIntegralClosure.finite (𝓞 E) E LF (𝓞 LF)
    have _ : Q.LiesOver wE.asIdeal := ⟨rfl⟩
    have _ : Algebra.IsUnramifiedAt (𝓞 E) Q := hurLF_E wE hwE_not_S Q hQp ⟨rfl⟩
    have hramLF_E : Q.ramificationIdx (𝓞 E) = 1 := Ideal.ramificationIdx_eq_one Q (𝓞 E)
    rw [Ideal.ramificationIdx_tower (R := 𝓞 F) wE.asIdeal Q, hramE, hramLF_E, mul_one]
  let N := IntermediateField.normalClosure F LF (AlgebraicClosure F)
  have hfinN : FiniteDimensional F N := normalClosure.is_finiteDimensional F LF _
  have hgalN : IsGalois F N :=
    { to_isSeparable := Algebra.IsSeparable.of_integral F _
      to_normal := normalClosure.normal F LF _ }
  have _ : FiniteDimensional F N := hfinN
  have _ : NumberField N := NumberField.of_module_finite F N
  have hurN : ∀ v ∉ S, Algebra.IsUnramifiedIn (𝓞 N) v.asIdeal := fun v hv ↦ by
    let LFN : IntermediateField F N := LF.comap N.val
    let eLFN : LFN ≃ₐ[F] LF :=
      { toFun := fun y ↦ ⟨y.1.1, y.2⟩
        invFun := fun y ↦ ⟨⟨y.1, IntermediateField.le_normalClosure LF y.2⟩, y.2⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl, commutes' := fun _ ↦ rfl }
    have hur1 : Algebra.IsUnramifiedIn (𝓞 ↥(IntermediateField.normalClosure F LFN N))
        v.asIdeal :=
      (Ideal.isUnramifiedIn_normalClosure_iff v.asIdeal LFN).mpr
        (isUnramifiedIn_of_algEquiv_ctd eLFN.symm (hurLF_F v hv))
    have hnc_top : IntermediateField.normalClosure F LFN N = ⊤ := by
      rw [eq_top_iff]
      intro y _
      let subN : IntermediateField F (AlgebraicClosure F) :=
        (IntermediateField.normalClosure F LFN N).map N.val
      have hsub : LF ≤ subN := fun w hw ↦
        ⟨⟨w, IntermediateField.le_normalClosure LF hw⟩,
          IntermediateField.le_normalClosure LFN hw, rfl⟩
      have _ : Normal F subN := Normal.of_algEquiv
        (IntermediateField.equivMap (IntermediateField.normalClosure F LFN N) N.val)
      have hle : N ≤ subN :=
        (IntermediateField.normalClosure_mono LF subN hsub).trans_eq
          (IntermediateField.normalClosure_of_normal subN)
      obtain ⟨w, hw, hwy⟩ := hle y.2
      exact (Subtype.ext hwy : w = y) ▸ hw
    exact isUnramifiedIn_of_algEquiv_ctd
      ((IntermediateField.equivOfEq hnc_top).trans IntermediateField.topEquiv) hur1
  exact le_sSup (mem_unramifiedGenSet_iff.mpr ⟨hfinN, hgalN, hurN⟩)
    (IntermediateField.le_normalClosure LF ⟨z, hzL, rfl⟩)

/-- Ring isomorphism identifying `sSup (unramifiedGenSet E (primesAbove (𝓞 F) (𝓞 E) S))` with
`sSup (unramifiedGenSet F S)` along `sSupAlgClosureEquiv ι`. -/
def sSupMaximalFieldEquiv {F : Type u} [Field F] [NumberField F]
    {S : Set (HeightOneSpectrum (𝓞 F))}
    {E : Type u} [Field E] [NumberField E] [Algebra F E] [Algebra.IsIntegral (𝓞 F) (𝓞 E)]
    (ι : E →ₐ[F] ↥(sSup (unramifiedGenSet F S))) :
    ↥(sSup (unramifiedGenSet E (HeightOneSpectrum.primesAbove (𝓞 F) (𝓞 E) S))) ≃+*
      ↥(sSup (unramifiedGenSet F S)) :=
  let eAlg : AlgebraicClosure E ≃+* AlgebraicClosure F := sSupAlgClosureEquiv ι
  { toFun := fun z ↦ ⟨eAlg z.1, sSupBaseChange_mem ι z.2⟩
    invFun := fun x ↦ ⟨eAlg.symm x.1, sSupBaseChange_symm_mem ι x.2⟩
    left_inv := fun z ↦ Subtype.ext (eAlg.symm_apply_apply z.1)
    right_inv := fun x ↦ Subtype.ext (eAlg.apply_symm_apply x.1)
    map_mul' := fun z₁ z₂ ↦ Subtype.ext (map_mul eAlg z₁.1 z₂.1)
    map_add' := fun z₁ z₂ ↦ Subtype.ext (map_add eAlg z₁.1 z₂.1) }

/-- `sSupMaximalFieldEquiv ι` agrees with `ι` on `algebraMap E _`. -/
@[scoped simp]
theorem sSupMaximalFieldEquiv_algebraMap {F : Type u} [Field F] [NumberField F]
    {S : Set (HeightOneSpectrum (𝓞 F))}
    {E : Type u} [Field E] [NumberField E] [Algebra F E] [Algebra.IsIntegral (𝓞 F) (𝓞 E)]
    (ι : E →ₐ[F] ↥(sSup (unramifiedGenSet F S))) (e : E) :
    sSupMaximalFieldEquiv ι
        (algebraMap E
          ↥(sSup (unramifiedGenSet E (HeightOneSpectrum.primesAbove (𝓞 F) (𝓞 E) S))) e) =
      ι e := by
  exact Subtype.ext (sSupAlgClosureEquiv_algebraMap ι e)

/-- **Base-Change Topological Galois Equivalence on `sSup` Maximal Unramified Extensions**:
for any finite number-field extension `E / F` with `ι : E →ₐ[F] ↥(sSup (unramifiedGenSet F S))`,
the open fixing subgroup `ι.fieldRange.fixingSubgroup ≤ Gal(↥(sSup (unramifiedGenSet F S))/F)` is
topologically isomorphic to
`Gal(↥(sSup (unramifiedGenSet E (HeightOneSpectrum.primesAbove (𝓞 F) (𝓞 E) S)))/E)`. -/
def sSupBaseChangeEquiv {F : Type u} [Field F] [NumberField F]
    {S : Set (HeightOneSpectrum (𝓞 F))}
    {E : Type u} [Field E] [NumberField E] [Algebra F E] [Algebra.IsIntegral (𝓞 F) (𝓞 E)]
    (ι : E →ₐ[F] ↥(sSup (unramifiedGenSet F S))) :
    ι.fieldRange.fixingSubgroup ≃ₜ*
      Gal(↥(sSup (unramifiedGenSet E (HeightOneSpectrum.primesAbove (𝓞 F) (𝓞 E) S)))/E) := by
  let M_F := ↥(sSup (unramifiedGenSet F S))
  let S_E := HeightOneSpectrum.primesAbove (𝓞 F) (𝓞 E) S
  let M_E := ↥(sSup (unramifiedGenSet E S_E))
  let eMax := sSupMaximalFieldEquiv ι
  have heMax_E : ∀ e : E, eMax (algebraMap E M_E e) = ι e := fun e ↦
    Subtype.ext (sSupAlgClosureEquiv_algebraMap ι e)
  let mulEqv : ι.fieldRange.fixingSubgroup ≃* Gal(M_E/E) :=
    { toFun := fun u ↦ AlgEquiv.ofRingEquiv (f := eMax.trans (u.1.toRingEquiv.trans eMax.symm))
        fun e ↦ by
          change eMax.symm (u.1 (eMax (algebraMap E M_E e))) = algebraMap E M_E e
          have hu : u.1 (ι e) = ι e := u.2 ⟨ι e, ⟨e, rfl⟩⟩
          rw [heMax_E e, hu, ← heMax_E e, eMax.symm_apply_apply]
      invFun := fun g ↦
        ⟨AlgEquiv.ofRingEquiv (f := eMax.symm.trans (g.toRingEquiv.trans eMax)) fun c ↦ by
          change eMax (g (eMax.symm (algebraMap F M_F c))) = algebraMap F M_F c
          rw [← ι.commutes c, ← heMax_E (algebraMap F E c), eMax.symm_apply_apply,
            g.commutes, heMax_E],
        fun ⟨_, ⟨e, rfl⟩⟩ ↦ by
          change eMax (g (eMax.symm (ι e))) = ι e
          rw [← heMax_E e, eMax.symm_apply_apply, g.commutes, heMax_E]⟩
      left_inv := fun u ↦ Subtype.ext (AlgEquiv.ext fun x ↦ by
        change eMax (eMax.symm (u.1 (eMax (eMax.symm x)))) = u.1 x
        rw [eMax.apply_symm_apply, eMax.apply_symm_apply])
      right_inv := fun g ↦ AlgEquiv.ext fun z ↦ by
        change eMax.symm (eMax (g (eMax.symm (eMax z)))) = g z
        rw [eMax.symm_apply_apply, eMax.symm_apply_apply]
      map_mul' := fun u₁ u₂ ↦ AlgEquiv.ext fun z ↦ by
        change eMax.symm ((u₁.1 * u₂.1) (eMax z)) =
          eMax.symm (u₁.1 (eMax (eMax.symm (u₂.1 (eMax z)))))
        rw [eMax.apply_symm_apply, AlgEquiv.mul_apply] }
  have hcont_inv : Continuous mulEqv.symm := by
    let invHom : Gal(M_E/E) →* Gal(M_F/F) :=
      ι.fieldRange.fixingSubgroup.subtype.comp mulEqv.symm.toMonoidHom
    have hcont_sub : Continuous invHom :=
      continuous_of_continuousAt_one invHom (continuousAt_def.mpr fun V hV ↦ by
        rw [map_one, krullTopology_mem_nhds_one_iff] at hV
        obtain ⟨K, hK_fin, hK_le⟩ := hV
        have _ : FiniteDimensional F K := hK_fin
        obtain ⟨s, hs⟩ := exists_finset_fixing_intermediateField K
        let Sgen : Set M_E := (fun b : s ↦ eMax.symm (b.1 : M_F)) '' Set.univ
        have _ : Finite Sgen := Set.finite_univ.image _
        let KE : IntermediateField E M_E := IntermediateField.adjoin E Sgen
        have _ : FiniteDimensional E KE :=
          IntermediateField.finiteDimensional_adjoin fun z _ ↦ Algebra.IsIntegral.isIntegral z
        refine Filter.mem_of_superset
          (KE.fixingSubgroup_isOpen.mem_nhds (one_mem KE.fixingSubgroup)) fun g hg ↦
            hK_le (hs (invHom g) fun b hb ↦ ?_)
        have hmem : eMax.symm (b : M_F) ∈ KE :=
          IntermediateField.subset_adjoin E Sgen ⟨⟨b, hb⟩, Set.mem_univ _, rfl⟩
        have hfix : g (eMax.symm (b : M_F)) = eMax.symm (b : M_F) := hg ⟨_, hmem⟩
        change eMax (g (eMax.symm (b : M_F))) = (b : M_F)
        rw [hfix, eMax.apply_symm_apply])
    exact continuous_induced_rng.mpr hcont_sub
  have _ : T2Space Gal(M_F/F) := krullTopology_t2
  have _ : T2Space ι.fieldRange.fixingSubgroup := inferInstance
  let homeo := hcont_inv.homeoOfEquivCompactToT2 (f := mulEqv.symm.toEquiv)
  exact
    { mulEqv with
      continuous_toFun := homeo.continuous_symm
      continuous_invFun := hcont_inv }

/-- Compatibility of `sSupBaseChangeEquiv ι` with `sSupCyclotomicChar`. -/
theorem sSupBaseChangeEquiv_cyclotomicChar {ℓ : ℕ} [hℓ : Fact ℓ.Prime]
    {F : Type u} [Field F] [NumberField F]
    {S : Set (HeightOneSpectrum (𝓞 F))} (hSℓ : primeDivisorsSet F ℓ ⊆ S)
    {E : Type u} [Field E] [NumberField E] [Algebra F E] [Algebra.IsIntegral (𝓞 F) (𝓞 E)]
    (ι : E →ₐ[F] ↥(sSup (unramifiedGenSet F S)))
    (hSEℓ : primeDivisorsSet E ℓ ⊆ HeightOneSpectrum.primesAbove (𝓞 F) (𝓞 E) S)
    (u : ι.fieldRange.fixingSubgroup) :
    sSupCyclotomicChar ℓ E (HeightOneSpectrum.primesAbove (𝓞 F) (𝓞 E) S) hSEℓ
      (sSupBaseChangeEquiv ι u) =
    sSupCyclotomicChar ℓ F S hSℓ u.1 := by
  apply Units.ext
  refine PadicInt.ext_of_toZModPow.mp fun k ↦ ?_
  rcases eq_or_ne k 0 with rfl | hk
  · exact zmod_pow_zero_eq _ _
  · have hlk_ne : ℓ ^ k ≠ 0 := pow_ne_zero k hℓ.out.ne_zero
    have _ : NeZero (ℓ ^ k) := ⟨hlk_ne⟩
    let S_E := HeightOneSpectrum.primesAbove (𝓞 F) (𝓞 E) S
    let M_E := ↥(sSup (unramifiedGenSet E S_E))
    let M_F := ↥(sSup (unramifiedGenSet F S))
    let eAlg := sSupAlgClosureEquiv ι
    let eMax := sSupMaximalFieldEquiv ι
    obtain ⟨ζE, hζE⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (AlgebraicClosure E) (ℓ ^ k)
    have hζE_mem : ζE ∈ sSup (unramifiedGenSet E S_E) :=
      kummer_unit_mem_sSup_unramifiedGenSet hSEℓ k 1 (by simpa using hζE.pow_eq_one)
    let ζME : M_E := ⟨ζE, hζE_mem⟩
    let ζMF : M_F := eMax ζME
    have hζF : IsPrimitiveRoot (ζMF : AlgebraicClosure F) (ℓ ^ k) :=
      hζE.map_of_injective eAlg.injective
    obtain ⟨σE, hσE⟩ :=
      AlgEquiv.restrictNormalHom_surjective (AlgebraicClosure E) (sSupBaseChangeEquiv ι u)
    obtain ⟨σF, hσF⟩ :=
      AlgEquiv.restrictNormalHom_surjective (AlgebraicClosure F) u.1
    let σEa : Field.absoluteGaloisGroup E := σE
    let σFa : Field.absoluteGaloisGroup F := σF
    have hact_E : ((sSupBaseChangeEquiv ι u ζME : M_E) : AlgebraicClosure E) = σE ζE := by
      rw [← hσE]
      exact σE.restrictNormal_commutes M_E ζME
    have hact_F : ((u.1 ζMF : M_F) : AlgebraicClosure F) = σF (ζMF : AlgebraicClosure F) := by
      rw [← hσF]
      exact σF.restrictNormal_commutes M_F ζMF
    have hconj : eAlg ((sSupBaseChangeEquiv ι u ζME : M_E) : AlgebraicClosure E) =
        ((u.1 ζMF : M_F) : AlgebraicClosure F) :=
      congrArg Subtype.val (eMax.apply_symm_apply (u.1 ζMF))
    let cE : ZMod (ℓ ^ k) :=
      PadicInt.toZModPow k (sSupCyclotomicChar ℓ E S_E hSEℓ (sSupBaseChangeEquiv ι u) : ℤ_[ℓ])
    let cF : ZMod (ℓ ^ k) :=
      PadicInt.toZModPow k (sSupCyclotomicChar ℓ F S hSℓ u.1 : ℤ_[ℓ])
    have hspecE : σE ζE = ζE ^ cE.val := by
      have hp := cyclotomicCharacter.spec ℓ σE.toRingEquiv ζE hζE.pow_eq_one
      have hcE : cE =
          PadicInt.toZModPow k ((cyclotomicCharacter (AlgebraicClosure E) ℓ σE.toRingEquiv :
            ℤ_[ℓ]ˣ) : ℤ_[ℓ]) := by
        dsimp [cE]
        rw [← hσE, sSupCyclotomicChar_restrictNormal ℓ E S_E hSEℓ σEa,
          localCyclotomicCharacter_apply]
      simpa [hcE] using hp
    have hspecF : σF (ζMF : AlgebraicClosure F) = (ζMF : AlgebraicClosure F) ^ cF.val := by
      have hp := cyclotomicCharacter.spec ℓ σF.toRingEquiv
        (ζMF : AlgebraicClosure F) hζF.pow_eq_one
      have hcF : cF =
          PadicInt.toZModPow k ((cyclotomicCharacter (AlgebraicClosure F) ℓ σF.toRingEquiv :
            ℤ_[ℓ]ˣ) : ℤ_[ℓ]) := by
        dsimp [cF]
        rw [← hσF, sSupCyclotomicChar_restrictNormal ℓ F S hSℓ σFa,
          localCyclotomicCharacter_apply]
      simpa [hcF] using hp
    have hpow_eq : (ζMF : AlgebraicClosure F) ^ cE.val = (ζMF : AlgebraicClosure F) ^ cF.val := by
      calc (ζMF : AlgebraicClosure F) ^ cE.val
          = eAlg (ζE ^ cE.val) := (map_pow eAlg ζE cE.val).symm
        _ = eAlg (σE ζE) := by rw [← hspecE]
        _ = σF (ζMF : AlgebraicClosure F) := by rw [← hact_E, hconj, hact_F]
        _ = (ζMF : AlgebraicClosure F) ^ cF.val := hspecF
    exact ZMod.val_injective (ℓ ^ k) (hζF.pow_inj (ZMod.val_lt cE) (ZMod.val_lt cF) hpow_eq)

end SSupDescent

/-! ### 2. Coprime Cyclotomic Descent, Bockstein Induction, and All-Weight Finiteness -/

section WeightFiniteness

private theorem exists_coprime_cyclotomic_sSup (ℓ : ℕ) [hℓ : Fact ℓ.Prime]
    {F : Type u} [Field F] [NumberField F] {S : Set (HeightOneSpectrum (𝓞 F))}
    (hSℓ : primeDivisorsSet F ℓ ⊆ S) :
    ∃ E₁ : IntermediateField F ↥(sSup (unramifiedGenSet F S)),
      FiniteDimensional F E₁ ∧ IsGalois F E₁ ∧
      Nat.Coprime E₁.fixingSubgroup.index ℓ ∧
      ∀ v : E₁.fixingSubgroup,
        (((sSupCyclotomicChar ℓ F S hSℓ v.1 : ℤ_[ℓ]ˣ) : ℤ_[ℓ]).toZModPow 1) = 1 := by
  let FS := sSup (unramifiedGenSet F S)
  have hl_ne : ℓ ≠ 0 := hℓ.out.ne_zero
  have _ : NeZero ℓ := ⟨hl_ne⟩
  have _ : NeZero (ℓ ^ 1) := ⟨pow_ne_zero 1 hl_ne⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (AlgebraicClosure F) ℓ
  have hζ_mem : ζ ∈ FS :=
    kummer_unit_mem_sSup_unramifiedGenSet hSℓ 1 1 (by simpa using hζ.pow_eq_one)
  let ζFS : ↥FS := ⟨ζ, hζ_mem⟩
  let E₁ : IntermediateField F ↥FS := IntermediateField.adjoin F {ζFS}
  have hζFS : IsPrimitiveRoot ζFS ℓ :=
    ⟨Subtype.ext (by simpa [ζFS] using hζ.pow_eq_one), fun l hl ↦
      hζ.dvd_of_pow_eq_one l (by simpa [ζFS] using congrArg Subtype.val hl)⟩
  have hfinE₁ : FiniteDimensional F E₁ :=
    IntermediateField.adjoin.finiteDimensional ((hζFS.isIntegral hℓ.out.pos).tower_top)
  have hnorm_fix : E₁.fixingSubgroup.Normal :=
    ⟨fun σ hσ τ ⟨x, hx⟩ ↦ by
      have hmap : E₁.map τ⁻¹.toAlgHom ≤ E₁ := by
        rw [IntermediateField.adjoin_map, Set.image_singleton, IntermediateField.adjoin_le_iff,
          Set.singleton_subset_iff]
        have hpow : (τ⁻¹ ζFS) ^ ℓ = 1 := by rw [← map_pow, hζFS.pow_eq_one, map_one]
        obtain ⟨k, _, hk⟩ := (hζFS.isUnit_unit hl_ne).eq_pow_of_mem_rootsOfUnity
          (rootsOfUnity.mkOfPowEq (τ⁻¹ ζFS) hpow).2
        rw [show τ⁻¹.toAlgHom ζFS = ζFS ^ k by simpa using congrArg Units.val hk.symm]
        exact pow_mem (IntermediateField.mem_adjoin_simple_self F ζFS) k
      have h1 : σ (τ⁻¹ x) = τ⁻¹ x := hσ ⟨τ⁻¹ x, hmap ⟨x, hx, rfl⟩⟩
      change τ (σ (τ⁻¹ x)) = x
      rw [h1]
      exact τ.apply_symm_apply x⟩
  have hgalE₁ : IsGalois F E₁ := (InfiniteGalois.normal_iff_isGalois E₁).mp hnorm_fix
  let ζ₁ : E₁ := ⟨ζFS, IntermediateField.mem_adjoin_simple_self F ζFS⟩
  have hζ₁ : IsPrimitiveRoot ζ₁ ℓ :=
    ⟨Subtype.ext (by simpa [ζ₁] using hζFS.pow_eq_one), fun l hl ↦
      hζFS.dvd_of_pow_eq_one l (by simpa [ζ₁] using congrArg Subtype.val hl)⟩
  have _ : FiniteDimensional F E₁ := hfinE₁
  have _ : IsGalois F E₁ := hgalE₁
  let autHom : Gal(E₁/F) →* (ZMod ℓ)ˣ := hζ₁.autToPow F
  have haut_inj : Function.Injective autHom := fun σ₁ σ₂ h ↦ by
    have hpow : σ₁ ζ₁ = σ₂ ζ₁ := by
      have h1 := hζ₁.autToPow_spec F σ₁
      have h2 := hζ₁.autToPow_spec F σ₂
      rw [← h1, ← h2]
      exact congrArg (fun u : (ZMod ℓ)ˣ ↦ ζ₁ ^ (u : ZMod ℓ).val) h
    let eqF : IntermediateField F E₁ :=
      { carrier := {x : E₁ | σ₁ x = σ₂ x}
        add_mem' := fun {a b} ha hb ↦ by
          change σ₁ (a + b) = σ₂ (a + b)
          rw [map_add, map_add, ha, hb]
        zero_mem' := by
          change σ₁ 0 = σ₂ 0
          rw [map_zero, map_zero]
        mul_mem' := fun {a b} ha hb ↦ by
          change σ₁ (a * b) = σ₂ (a * b)
          rw [map_mul, map_mul, ha, hb]
        one_mem' := by
          change σ₁ 1 = σ₂ 1
          rw [map_one, map_one]
        inv_mem' := fun {a} ha ↦ by
          change σ₁ a⁻¹ = σ₂ a⁻¹
          rw [map_inv₀, map_inv₀, ha]
        algebraMap_mem' := fun c ↦ (σ₁.commutes c).trans (σ₂.commutes c).symm }
    have hle : E₁ ≤ eqF.map E₁.val := by
      dsimp only [E₁]
      rw [IntermediateField.adjoin_simple_le_iff]
      exact ⟨ζ₁, hpow, rfl⟩
    refine AlgEquiv.ext fun x ↦ ?_
    obtain ⟨y, hy, hyx⟩ := hle x.2
    have hxy : y = x := Subtype.ext hyx
    have hy' : σ₁ y = σ₂ y := hy
    exact hxy ▸ hy'
  have hdvd_card : Nat.card Gal(E₁/F) ∣ ℓ - 1 := by
    have hdvd_units : Nat.card autHom.range ∣ Nat.card (ZMod ℓ)ˣ :=
      Subgroup.card_subgroup_dvd_card autHom.range
    have hrange : Nat.card Gal(E₁/F) = Nat.card autHom.range :=
      Nat.card_congr (Equiv.ofInjective autHom haut_inj)
    have hunits : Nat.card (ZMod ℓ)ˣ = ℓ - 1 := by
      rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime hℓ.out]
    rwa [← hrange, hunits] at hdvd_units
  have hidx_eq : E₁.fixingSubgroup.index = Nat.card Gal(E₁/F) :=
    Nat.card_congr (quotientFixingSubgroupEquiv F ↥FS E₁).toEquiv
  have hcop : Nat.Coprime E₁.fixingSubgroup.index ℓ := by
    rw [hidx_eq, Nat.coprime_comm, hℓ.out.coprime_iff_not_dvd]
    intro hdvd_ℓ
    have hle : ℓ ≤ ℓ - 1 :=
      Nat.le_of_dvd (Nat.sub_pos_of_lt hℓ.out.one_lt) (dvd_trans hdvd_ℓ hdvd_card)
    exact (Nat.sub_lt hℓ.out.pos zero_lt_one).not_ge hle
  refine ⟨E₁, hfinE₁, hgalE₁, hcop, fun v ↦ ?_⟩
  obtain ⟨σG, hσ⟩ := AlgEquiv.restrictNormalHom_surjective (AlgebraicClosure F) v.1
  let σ : Field.absoluteGaloisGroup F := σG
  have hv_fix : v.1 ζFS = ζFS := v.2 ζ₁
  have hσ_fix : σG ζ = ζ := by
    have hcomm : ((AlgEquiv.restrictNormalHom ↥FS σG ζFS : ↥FS) : AlgebraicClosure F) = σG ζ :=
      σG.restrictNormal_commutes ↥FS ζFS
    rw [hσ] at hcomm
    exact hcomm.symm.trans (congrArg Subtype.val hv_fix)
  rw [← hσ, sSupCyclotomicChar_restrictNormal ℓ F S hSℓ σ, localCyclotomicCharacter_apply]
  have hζ_pow1 : ζ ^ (ℓ ^ 1) = 1 := by
    rw [pow_one]
    exact hζ.pow_eq_one
  have hspec := cyclotomicCharacter.spec ℓ σ.toRingEquiv ζ hζ_pow1
  change σG ζ =
    ζ ^ (((cyclotomicCharacter (AlgebraicClosure F) ℓ σ.toRingEquiv : ℤ_[ℓ]ˣ) :
      ℤ_[ℓ]).toZModPow 1).val at hspec
  rw [hσ_fix] at hspec
  have h1lt : 1 < ℓ ^ 1 := by
    rw [pow_one]
    exact hℓ.out.one_lt
  have hexp : ζ ^ (1 : ZMod (ℓ ^ 1)).val =
      ζ ^ (((cyclotomicCharacter (AlgebraicClosure F) ℓ σ.toRingEquiv : ℤ_[ℓ]ˣ) :
        ℤ_[ℓ]).toZModPow 1).val := by
    rw [ZMod.val_one'' h1lt.ne', pow_one]
    exact hspec
  have hb1 : (1 : ZMod (ℓ ^ 1)).val < ℓ := (ZMod.val_lt (1 : ZMod (ℓ ^ 1))).trans_eq (pow_one ℓ)
  have hb2 : (((cyclotomicCharacter (AlgebraicClosure F) ℓ σ.toRingEquiv : ℤ_[ℓ]ˣ) :
      ℤ_[ℓ]).toZModPow 1).val < ℓ :=
    (ZMod.val_lt (((cyclotomicCharacter (AlgebraicClosure F) ℓ σ.toRingEquiv : ℤ_[ℓ]ˣ) :
      ℤ_[ℓ]).toZModPow 1)).trans_eq (pow_one ℓ)
  exact (ZMod.val_injective _ (hζ.pow_inj hb1 hb2 hexp)).symm

private theorem exists_coprime_cyclotomic_sSup_algHom (ℓ : ℕ) [Fact ℓ.Prime]
    {F : Type u} [Field F] [NumberField F] {S : Set (HeightOneSpectrum (𝓞 F))}
    (hSℓ : primeDivisorsSet F ℓ ⊆ S) :
    ∃ (E : Type u) (_ : Field E) (_ : NumberField E) (_ : Algebra F E)
      (_ : Algebra.IsIntegral (𝓞 F) (𝓞 E))
      (ι : E →ₐ[F] ↥(sSup (unramifiedGenSet F S))),
      IsOpen (ι.fieldRange.fixingSubgroup : Set Gal(↥(sSup (unramifiedGenSet F S))/F)) ∧
      ι.fieldRange.fixingSubgroup.Normal ∧
      ι.fieldRange.fixingSubgroup.FiniteIndex ∧
      Nat.Coprime ι.fieldRange.fixingSubgroup.index ℓ ∧
      ∀ u : ι.fieldRange.fixingSubgroup,
        (((sSupCyclotomicChar ℓ F S hSℓ u.1 : ℤ_[ℓ]ˣ) : ℤ_[ℓ]).toZModPow 1) = 1 := by
  obtain ⟨E₁, hfinE₁, hgalE₁, hcop, hχ_triv⟩ := exists_coprime_cyclotomic_sSup ℓ hSℓ
  have _ : FiniteDimensional F E₁ := hfinE₁
  have _ : IsGalois F E₁ := hgalE₁
  have _ : NumberField E₁ := NumberField.of_module_finite F E₁
  have _ : Algebra.IsIntegral (𝓞 F) (𝓞 E₁) := Algebra.IsIntegral.of_finite (𝓞 F) (𝓞 E₁)
  have hnorm : E₁.fixingSubgroup.Normal := (InfiniteGalois.normal_iff_isGalois E₁).mpr hgalE₁
  have _ : Finite (Gal(↥(sSup (unramifiedGenSet F S))/F) ⧸ E₁.fixingSubgroup) :=
    Finite.of_equiv Gal(E₁/F)
      (quotientFixingSubgroupEquiv F ↥(sSup (unramifiedGenSet F S)) E₁).symm.toEquiv
  have hfinIdx : E₁.fixingSubgroup.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  refine ⟨↥E₁, inferInstance, inferInstance, inferInstance, inferInstance, E₁.val, ?_, ?_, ?_, ?_,
    fun u ↦ hχ_triv ⟨u.1, fun x ↦ u.2 ⟨x.1, x, rfl⟩⟩⟩
  · rw [E₁.fieldRange_val]
    exact E₁.fixingSubgroup_isOpen
  · rw [E₁.fieldRange_val]
    exact hnorm
  · rw [E₁.fieldRange_val]
    exact hfinIdx
  · rw [E₁.fieldRange_val]
    exact hcop

private def modOneTwistAddEquiv {ℓ : ℕ} [Fact ℓ.Prime] {G₁ G₂ : Type*}
    [Group G₁] [TopologicalSpace G₁] [Group G₂] [TopologicalSpace G₂]
    (χ₁ : G₁ →ₜ* ℤ_[ℓ]ˣ) (χ₂ : G₂ →ₜ* ℤ_[ℓ]ˣ) (r : ℤ) :
    ModPowTateTwist χ₁ 1 1 ≃+ ModPowTateTwist χ₂ r 1 where
  toFun x := ⟨x.val⟩
  invFun y := ⟨y.val⟩
  left_inv _ := ModPowTateTwist.ext rfl
  right_inv _ := ModPowTateTwist.ext rfl
  map_add' _ _ := ModPowTateTwist.ext rfl

private theorem modOneTwistAddEquiv_smul {ℓ : ℕ} [Fact ℓ.Prime] {F : Type u}
    [Field F] [NumberField F] {S : Set (HeightOneSpectrum (𝓞 F))}
    (hSℓ : primeDivisorsSet F ℓ ⊆ S)
    {E : Type u} [Field E] [NumberField E] [Algebra F E] [Algebra.IsIntegral (𝓞 F) (𝓞 E)]
    (ι : E →ₐ[F] ↥(sSup (unramifiedGenSet F S)))
    (hSEℓ : primeDivisorsSet E ℓ ⊆ HeightOneSpectrum.primesAbove (𝓞 F) (𝓞 E) S)
    (hχ_triv : ∀ u : ι.fieldRange.fixingSubgroup,
      (((sSupCyclotomicChar ℓ F S hSℓ u.1 : ℤ_[ℓ]ˣ) : ℤ_[ℓ]).toZModPow 1) = 1)
    (r : ℤ) (u : ι.fieldRange.fixingSubgroup)
    (x : ModPowTateTwist
      (sSupCyclotomicChar ℓ E (HeightOneSpectrum.primesAbove (𝓞 F) (𝓞 E) S) hSEℓ) 1 1) :
    modOneTwistAddEquiv
      (sSupCyclotomicChar ℓ E (HeightOneSpectrum.primesAbove (𝓞 F) (𝓞 E) S) hSEℓ)
      (sSupCyclotomicChar ℓ F S hSℓ) r (sSupBaseChangeEquiv ι u • x) =
      u • modOneTwistAddEquiv
        (sSupCyclotomicChar ℓ E (HeightOneSpectrum.primesAbove (𝓞 F) (𝓞 E) S) hSEℓ)
        (sSupCyclotomicChar ℓ F S hSℓ) r x := by
  apply ModPowTateTwist.ext
  have hχ_u : (((sSupCyclotomicChar ℓ F S hSℓ u.1 : ℤ_[ℓ]ˣ) : ℤ_[ℓ]).toZModPow 1) = 1 :=
    hχ_triv u
  have hχ_eq := sSupBaseChangeEquiv_cyclotomicChar hSℓ ι hSEℓ u
  have h1 : (sSupBaseChangeEquiv ι u • x).val = x.val := by
    rw [ModPowTateTwist.val_smul, charScalar_apply, charPow_one, hχ_eq, hχ_u, one_mul]
  have hr : (u • modOneTwistAddEquiv
      (sSupCyclotomicChar ℓ E (HeightOneSpectrum.primesAbove (𝓞 F) (𝓞 E) S) hSEℓ)
      (sSupCyclotomicChar ℓ F S hSℓ) r x).val = x.val := by
    change (u.1 • (⟨x.val⟩ : ModPowTateTwist (sSupCyclotomicChar ℓ F S hSℓ) r 1)).val = x.val
    rw [ModPowTateTwist.val_smul, charScalar_apply, charPow_apply,
      toZModPow_one_zpow_eq_one_of_eq_one hχ_u r, one_mul]
  exact h1.trans hr.symm

private def sSupBaseChangeModOneH2Equiv {ℓ : ℕ} [Fact ℓ.Prime] {F : Type u}
    [Field F] [NumberField F] {S : Set (HeightOneSpectrum (𝓞 F))}
    (hSℓ : primeDivisorsSet F ℓ ⊆ S)
    {E : Type u} [Field E] [NumberField E] [Algebra F E] [Algebra.IsIntegral (𝓞 F) (𝓞 E)]
    (ι : E →ₐ[F] ↥(sSup (unramifiedGenSet F S)))
    (hSEℓ : primeDivisorsSet E ℓ ⊆ HeightOneSpectrum.primesAbove (𝓞 F) (𝓞 E) S)
    (hχ_triv : ∀ u : ι.fieldRange.fixingSubgroup,
      (((sSupCyclotomicChar ℓ F S hSℓ u.1 : ℤ_[ℓ]ˣ) : ℤ_[ℓ]).toZModPow 1) = 1)
    (r : ℤ) :
    H2 Gal(↥(sSup (unramifiedGenSet E (HeightOneSpectrum.primesAbove (𝓞 F) (𝓞 E) S)))/E)
        (ModPowTateTwist
          (sSupCyclotomicChar ℓ E (HeightOneSpectrum.primesAbove (𝓞 F) (𝓞 E) S) hSEℓ) 1 1) ≃+
      H2 ι.fieldRange.fixingSubgroup (ModPowTateTwist (sSupCyclotomicChar ℓ F S hSℓ) r 1) :=
  explicitMap2Equiv _ _ _ _ (sSupBaseChangeEquiv ι)
    (modOneTwistAddEquiv _ _ r) continuous_of_discreteTopology continuous_of_discreteTopology
    (modOneTwistAddEquiv_smul hSℓ ι hSEℓ hχ_triv r)

private theorem finite_h2_modPowTateTwist_sSup_typeZero (ℓ : ℕ) [Fact ℓ.Prime]
    (F₀ : Type) [Field F₀] [NumberField F₀]
    {S₀ : Set (HeightOneSpectrum (𝓞 F₀))} (hSfin₀ : S₀.Finite)
    (hSℓ₀ : primeDivisorsSet F₀ ℓ ⊆ S₀) (r : ℤ) (n : ℕ) :
    Finite (H2 Gal(↥(sSup (unramifiedGenSet F₀ S₀))/F₀)
      (ModPowTateTwist (sSupCyclotomicChar ℓ F₀ S₀ hSℓ₀) r n)) := by
  refine finite_h2_modPowTateTwist_of_finite_modPrime (sSupCyclotomicChar ℓ F₀ S₀ hSℓ₀) r ?_ n
  obtain ⟨E, _, _, _, _, ι, hopen, hnorm, hfinIdx, hcop, hχ_triv⟩ :=
    exists_coprime_cyclotomic_sSup_algHom ℓ hSℓ₀
  have _ : ι.fieldRange.fixingSubgroup.Normal := hnorm
  have _ : ι.fieldRange.fixingSubgroup.FiniteIndex := hfinIdx
  have _ : FaithfulSMul (𝓞 F₀) (𝓞 E) :=
    FaithfulSMul.of_field_isFractionRing (𝓞 F₀) (𝓞 E) F₀ E
  have hSE_fin : (HeightOneSpectrum.primesAbove (𝓞 F₀) (𝓞 E) S₀).Finite :=
    HeightOneSpectrum.primesAbove_finite (𝓞 F₀) (𝓞 E) hSfin₀
  have hSEℓ : primeDivisorsSet E ℓ ⊆ HeightOneSpectrum.primesAbove (𝓞 F₀) (𝓞 E) S₀ :=
    primeDivisorsSet_le_primesAbove hSℓ₀
  have hfin_E : Finite (H2
      Gal(↥(sSup (unramifiedGenSet E (HeightOneSpectrum.primesAbove (𝓞 F₀) (𝓞 E) S₀)))/E)
      (ModPowTateTwist
        (sSupCyclotomicChar ℓ E (HeightOneSpectrum.primesAbove (𝓞 F₀) (𝓞 E) S₀) hSEℓ) 1 1)) :=
    finite_h2_modPowTateTwist_one_sSup_typeZero ℓ hSE_fin hSEℓ
  have _ : Finite (H2 ι.fieldRange.fixingSubgroup
      (ModPowTateTwist (sSupCyclotomicChar ℓ F₀ S₀ hSℓ₀) r 1)) :=
    @Finite.of_equiv _ _ hfin_E
      (sSupBaseChangeModOneH2Equiv hSℓ₀ ι hSEℓ hχ_triv r).toEquiv
  have hann : ∀ y : ModPowTateTwist (sSupCyclotomicChar ℓ F₀ S₀ hSℓ₀) r 1, ℓ • y = 0 := fun y ↦ by
    apply ModPowTateTwist.ext
    change ℓ • y.val = 0
    rw [nsmul_eq_mul]
    have h0 : (ℓ : ZMod (ℓ ^ 1)) = 0 := by
      rw [pow_one, ZMod.natCast_self]
    rw [h0, zero_mul]
  exact finite_H2_of_coprime_open ι.fieldRange.fixingSubgroup hopen hann hcop

/-- **Unconditional Mod-`ℓⁿ` Étale `H²` Finiteness in Arbitrary Universe `Type u`**:
for every prime `ℓ`, algebraic number field `F : Type u`, finite set of height-one primes
`S ⊇ primeDivisorsSet F ℓ`, integer weight `r : ℤ`, and level `n : ℕ`, continuous Galois cohomology
`H2 Gal(↥(sSup (unramifiedGenSet F S))/F) (ModPowTateTwist χ r n)` is finite. -/
theorem finite_h2_modPowTateTwist_sSup (ℓ : ℕ) [Fact ℓ.Prime]
    {F : Type u} [Field F] [NumberField F]
    {S : Set (HeightOneSpectrum (𝓞 F))} (hSfin : S.Finite) (hSℓ : primeDivisorsSet F ℓ ⊆ S)
    (r : ℤ) (n : ℕ) :
    Finite (H2 Gal(↥(sSup (unramifiedGenSet F S))/F)
      (ModPowTateTwist (sSupCyclotomicChar ℓ F S hSℓ) r n)) := by
  obtain ⟨F₀, _, _, ⟨e⟩⟩ := exists_small_numberField_equiv F
  let S₀ := heightOneSpectrumEquivOfFieldEquiv e.symm '' S
  have hSfin₀ : S₀.Finite := hSfin.image _
  have hSℓ₀ : primeDivisorsSet F₀ ℓ ⊆ S₀ := by
    rw [← image_primeDivisorsSet_heightOneSpectrumEquiv e.symm ℓ]
    exact Set.image_mono hSℓ
  have hfin₀ : Finite (H2 Gal(↥(sSup (unramifiedGenSet F₀ S₀))/F₀)
      (ModPowTateTwist (sSupCyclotomicChar ℓ F₀ S₀ hSℓ₀) r n)) :=
    finite_h2_modPowTateTwist_sSup_typeZero ℓ F₀ hSfin₀ hSℓ₀ r n
  exact @Finite.of_equiv _ _ hfin₀ (h2ModPowEquivOfFieldEquiv e.symm S hSℓ r n).symm.toEquiv

/-- Concrete rational cubic ground witness (`F = ℚ`, `ℓ = 3`, `r = 2`): `primeDivisorsSet ℚ 3` is
nonempty and finite, and every level-`n` cohomology group `H²(G_{ℚ, S₃}, (ℤ/3ⁿℤ)(2))` is finite. -/
theorem rat_three_primeDivisors_and_finite_h2 :
    (primeDivisorsSet ℚ 3).Nonempty ∧ (primeDivisorsSet ℚ 3).Finite ∧
      ∀ n : ℕ, Finite (H2 Gal(↥(sSup (unramifiedGenSet ℚ (primeDivisorsSet ℚ 3)))/ℚ)
        (ModPowTateTwist (sSupCyclotomicChar 3 ℚ (primeDivisorsSet ℚ 3) Set.Subset.rfl) 2 n)) := by
  obtain ⟨hne, hfin⟩ := nonempty_and_finite_primeDivisorsSet ℚ 3
  exact ⟨hne, hfin, fun n ↦ finite_h2_modPowTateTwist_sSup 3 hfin Set.Subset.rfl 2 n⟩

end WeightFiniteness

end PaperLib.NumberTheory.Iwasawa.CyclotomicTwistDescent
