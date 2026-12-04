module

public import Mathlib.Algebra.Algebra.ZMod
public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.RingTheory.Ideal.Int
public import Mathlib.RingTheory.Localization.Rat
public import TauCeti.RingTheory.CohenMacaulay.Ring
public import TauCeti.RingTheory.StrictHenselization.Local

import Mathlib.RingTheory.KrullDimension.PID
import Mathlib.RingTheory.ZMod.LocalRing
import PaperLib.RingTheory.Henselization.Dimension
import TauCeti.RingTheory.AdicCompletion.Algebra
import TauCeti.RingTheory.AdicCompletion.Flat.Basic
import TauCeti.RingTheory.AdicCompletion.Noetherian
import TauCeti.RingTheory.Depth.Flat
import TauCeti.RingTheory.Etale.Weakly
import TauCeti.RingTheory.Flat.LocalCriterion
import TauCeti.RingTheory.Flat.Noetherian
import TauCeti.RingTheory.RegularLocalRing.Flat
import TauCeti.RingTheory.StrictHenselization.IndEtale
import TauCeti.RingTheory.StrictHenselization.Noetherian

/-!
# Stalk Unramifiedness, Krull Dimension, Depth, Cohen–Macaulayness, and Serre's Conditions

Let `R` be a commutative ring, `Ω` an `R`-algebra, and `TauCeti.StrictHenselization.algebra R Ω`
the colimit of the pointed étale neighbourhoods of `(R, Ω)`. Because `algebra R Ω` is an ind-étale
`R`-algebra (`TauCeti.StrictHenselization.indEtale`), its prime localizations inherit the
unconditional stalkwise unramifiedness of ind-étale algebras established in
`PaperLib.RingTheory.Henselization.Dimension`. Combining this with adic-completion descent over
the kernel localization `Localization.AtPrime (RingHom.ker (algebraMap R Ω))` when `Ω` is a field,
this module develops the Noetherianity, prime-height, Krull dimension, depth, Serre `(R_n)` and
`(S_n)`, Cohen–Macaulay, and global regularity permanence theory of pointed étale colimits and
strict henselizations:

1. **Stalk unramifiedness, unconditional Noetherianity over fields, and stalk invariance**:
   Over arbitrary commutative rings `R` and `Ω` without Noetherian or local hypotheses, for every
   prime ideal `q` of `algebra R Ω` lying over `p = q.under R`, the fibre stalk
   `(algebra R Ω)_q ⧸ p (algebra R Ω)_q` is a field and `(p R_p)(algebra R Ω)_q` equals the maximal
   ideal of `(algebra R Ω)_q`. When `R` is Noetherian and `Ω` is any field (without assuming `R` is
   local or `R → Ω` is local), `algebra R Ω` is unconditionally Noetherian. More generally,
   whenever `algebra R Ω` is Noetherian, prime localizations satisfy
   `dim((algebra R Ω)_q) = dim(R_{q ∩ R})`, `ht(q) = ht(q ∩ R)`,
   `depth((algebra R Ω)_q) = depth(R_{q ∩ R})`, and
   `IsRegularLocalRing (algebra R Ω)_q ↔ IsRegularLocalRing R_{q ∩ R}`.
2. **Krull dimension, module depth, Serre's conditions `(R_n)` and `(S_n)`, Cohen–Macaulayness, and
   global regularity**:
   For any Noetherian commutative ring `R` and field-valued `R`-algebra `Ω` with kernel prime
   `p = RingHom.ker (algebraMap R Ω)`, `dim(algebra R Ω) = dim(R_p) = ht(p) ≤ dim(R)`, with
   equality `dim(algebra R Ω) = dim(R)` when `(R, 𝔪)` is local and `R → Ω` is local. Over a
   Noetherian local ring `R` with local map `R → Ω`, base change to `algebra R Ω` preserves the
   depth of every finitely generated `R`-module `M` as well as ring depth. Over any Noetherian ring
   `R` and field `Ω`, Serre's conditions `(R_n)` and `(S_n)`, Cohen–Macaulayness, and global
   regularity ascend from `R` to `algebra R Ω`, and satisfy full two-way equivalences when `R` is
   local and `R → Ω` is local (descending Noetherianity automatically for Cohen–Macaulayness and
   global regularity).
3. **Non-vacuity and sharpness witnesses**:
   On the Noetherian local discrete valuation ring `R = Localization.AtPrime (Ideal.span {(5 : ℤ)})`
   pointed non-locally at its generic point `ℚ`, `algebra R ℚ` is nontrivial of Krull dimension
   `0 < 1 = dim(R)`, witnessing strict dimension drop when `R → Ω` is not local even on a
   Noetherian local domain. At the local residue pointing into `SeparableClosure (ResidueField R)`,
   `algebra R Ω` is a nontrivial `1`-dimensional Cohen–Macaulay regular ring; and on `ZMod 4`
   pointed locally in `ZMod 2`, `algebra (ZMod 4) (ZMod 2)` is nontrivial and Cohen–Macaulay yet
   not regular.

## Main results

* `PaperLib.StrictHenselization.isField_quotient_map_localization_atPrime`,
  `PaperLib.StrictHenselization.map_maximalIdeal_localization_atPrime`: unconditional stalk
  unramifiedness of `algebra R Ω` over arbitrary commutative rings `R` and `Ω`.
* `PaperLib.StrictHenselization.isNoetherianRing_of_field`: unconditional Noetherianity of
  `algebra R Ω` over any Noetherian commutative ring `R` and field `Ω`.
* `PaperLib.StrictHenselization.ringKrullDim_localization_atPrime_eq`,
  `PaperLib.StrictHenselization.height_eq_height_under`,
  `PaperLib.StrictHenselization.depth_localization_atPrime_eq`,
  `PaperLib.StrictHenselization.isRegularLocalRing_localization_atPrime_iff`: stalk Krull dimension,
  prime height, stalk depth, and stalk regularity invariance whenever `algebra R Ω` is Noetherian.
* `PaperLib.StrictHenselization.ringKrullDim_algebra_eq_ringKrullDim_localization_ker`,
  `PaperLib.StrictHenselization.ringKrullDim_algebra_eq_height_ker`,
  `PaperLib.StrictHenselization.ringKrullDim_algebra_le`,
  `PaperLib.StrictHenselization.ringKrullDim_algebra_eq`: exact Krull-dimension formula via the
  kernel prime, general upper bound, and local preservation.
* `PaperLib.StrictHenselization.depth_tensorProduct_algebra`,
  `PaperLib.StrictHenselization.depth_algebra`: module and ring depth preservation under local
  strict henselization.
* `PaperLib.StrictHenselization.satisfiesSerreR_algebra`,
  `PaperLib.StrictHenselization.satisfiesSerreS_algebra`,
  `PaperLib.StrictHenselization.isCohenMacaulay_algebra`,
  `PaperLib.StrictHenselization.isRegularRing_algebra`,
  `PaperLib.StrictHenselization.satisfiesSerreR_algebra_iff`,
  `PaperLib.StrictHenselization.satisfiesSerreS_algebra_iff`,
  `PaperLib.StrictHenselization.isCohenMacaulay_algebra_iff`,
  `PaperLib.StrictHenselization.isCohenMacaulay_self_algebra_iff`,
  `PaperLib.StrictHenselization.isRegularRing_algebra_iff`: ascent over Noetherian rings and local
  two-way equivalences for `(R_n)`, `(S_n)`, Cohen–Macaulayness, and global regularity.
* `PaperLib.StrictHenselization.ringKrullDim_algebra_localization_span_five_rat`,
  `PaperLib.StrictHenselization.exists_isLocalRing_nontrivial_ringKrullDim_algebra_lt`,
  `PaperLib.StrictHenselization.ringKrullDim_algebra_localization_span_five_sepClosure`,
  `PaperLib.StrictHenselization.not_isRegularRing_algebra_zmod_four_zmod_two`:
  strict dimension-drop, positive regular Cohen–Macaulay, and negative non-regular Cohen–Macaulay
  witnesses.

## References

* Michel Raynaud, *Anneaux locaux henséliens*, Lecture Notes in Mathematics 169, Springer, 1970.
* Siegfried Bosch, Werner Lütkebohmert, Michel Raynaud, *Néron Models*, Springer, 1990.
* Hideyuki Matsumura, *Commutative Ring Theory*, Cambridge University Press, 1987.
* Winfried Bruns and Jürgen Herzog, *Cohen-Macaulay Rings*, Cambridge University Press, 1998.
* The Stacks Project Authors, *The Stacks Project*, Tags 06LK, 06LL, 06LM, 06LN.
-/

public section

open CategoryTheory IsLocalRing TensorProduct
open scoped Pointwise

universe u

namespace PaperLib.StrictHenselization

open TauCeti.StrictHenselization

section StalkUnramified

/-- For arbitrary commutative rings `R` and `Ω` with `Ω` an `R`-algebra and any prime ideal `q` of
`algebra R Ω`, the fibre stalk `(algebra R Ω)_q ⧸ (q ∩ R) (algebra R Ω)_q` is a field without any
Noetherian or local hypothesis. -/
theorem isField_quotient_map_localization_atPrime {R Ω : Type u} [CommRing R] [CommRing Ω]
    [Algebra R Ω] (q : Ideal (algebra R Ω)) [q.IsPrime] :
    IsField (Localization.AtPrime q ⧸
      (q.under R).map (algebraMap R (Localization.AtPrime q))) :=
  TauCeti.Algebra.IndEtale.isField_quotient_map_localization_atPrime (q.under R) q

/-- Unconditional stalk unramifiedness for pointed étale colimits: for arbitrary commutative rings
`R` and `Ω` with `Ω` an `R`-algebra and any prime ideal `q` of `algebra R Ω`, the maximal ideal of
`R_{q ∩ R}` generates the maximal ideal of `(algebra R Ω)_q` along the canonical local homomorphism
`R_{q ∩ R} → (algebra R Ω)_q`. -/
theorem map_maximalIdeal_localization_atPrime {R Ω : Type u} [CommRing R] [CommRing Ω]
    [Algebra R Ω] (q : Ideal (algebra R Ω)) [q.IsPrime] :
    (maximalIdeal (Localization.AtPrime (q.under R))).map
        (Localization.localRingHom (q.under R) q (algebraMap R (algebra R Ω)) rfl) =
      maximalIdeal (Localization.AtPrime q) :=
  TauCeti.Algebra.IndEtale.map_maximalIdeal_localization_atPrime R q

/-- For any Noetherian commutative ring `R` and any field-valued `R`-algebra `Ω` (without assuming
`R` is local or `algebraMap R Ω` is local), the pointed étale colimit `algebra R Ω` is a Noetherian
ring. Factoring `R → algebra R Ω` through `Rp = Localization.AtPrime (RingHom.ker (algebraMap R Ω))`
exhibits the maximal ideal `J` of `algebra R Ω` as the extension of `maximalIdeal Rp`, so the
`J`-adic completion of `algebra R Ω` is Noetherian and flat over `Rp` (hence over `R` and faithfully
flat over `algebra R Ω`). -/
scoped instance isNoetherianRing_of_field (R Ω : Type u) [CommRing R] [IsNoetherianRing R] [Field Ω]
    [Algebra R Ω] : IsNoetherianRing (algebra R Ω) := by
  set S : Type u := ↑(algebra R Ω)
  set J := maximalIdeal S
  set p := RingHom.ker (algebraMap R Ω)
  have : p.IsPrime := RingHom.ker_isPrime (algebraMap R Ω)
  set Rp := Localization.AtPrime p
  have hunits (s : p.primeCompl) : IsUnit (Algebra.ofId R S s) := by
    apply (isUnit_iff_isUnit_toTarget R Ω _).mpr
    rw [Algebra.ofId_apply, AlgHom.commutes]
    exact isUnit_iff_ne_zero.mpr s.property
  let lift : Rp →ₐ[R] S :=
    IsLocalization.liftAlgHom (M := p.primeCompl) (S := Rp) (f := Algebra.ofId R S) hunits
  let : Algebra Rp S := lift.toRingHom.toAlgebra
  have : IsScalarTower R Rp S := IsScalarTower.of_algebraMap_eq fun r ↦ (lift.commutes r).symm
  have : Module.Flat Rp S :=
    (Algebra.WeaklyEtale.flat_iff (R := R) (S := Rp) (T := S)).mpr inferInstance
  have hJ_under : J.under R = p := by
    ext r
    simp only [Ideal.mem_comap, ← ker_toTarget_eq_maximalIdeal R Ω, RingHom.mem_ker,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes, J, S, p]
  have hp_map_S : p.map (algebraMap R S) = J := by
    have : J.LiesOver p := ⟨hJ_under.symm⟩
    have hbij : Function.Bijective (algebraMap S (Localization.AtPrime J)) := by
      refine ⟨fun a b hab ↦ ?_, fun z ↦ ?_⟩
      · obtain ⟨t, ht⟩ := (IsLocalization.eq_iff_exists J.primeCompl _).mp hab
        exact (IsLocalRing.notMem_maximalIdeal.mp t.property).mul_right_inj.mp ht
      · obtain ⟨⟨a, t⟩, hat⟩ := IsLocalization.surj J.primeCompl z
        obtain ⟨u, hu⟩ := IsLocalRing.notMem_maximalIdeal.mp t.property
        refine ⟨a * ↑u⁻¹, ?_⟩
        apply (IsLocalization.map_units (Localization.AtPrime J) t).mul_left_inj.mp
        rw [hat, map_mul, mul_assoc]
        have hut : (↑u⁻¹ : S) * t = 1 := by
          rw [← hu, Units.inv_mul]
        rw [← map_mul, hut, map_one, mul_one]
    let e : S ≃+* Localization.AtPrime J := RingEquiv.ofBijective _ hbij
    have hloc : p.map (algebraMap R (Localization.AtPrime J)) =
        maximalIdeal (Localization.AtPrime J) :=
      TauCeti.Algebra.IndEtale.map_localization_atPrime_eq_maximalIdeal p J
    have hecomp : (e : S →+* Localization.AtPrime J).comp (algebraMap R S) =
        algebraMap R (Localization.AtPrime J) := rfl
    have hsymm_e :
        (e.symm : Localization.AtPrime J →+* S).comp (e : S →+* Localization.AtPrime J) =
          RingHom.id S := RingEquiv.symm_comp e
    calc
      p.map (algebraMap R S)
          = (p.map (algebraMap R S)).map (RingHom.id S) := (Ideal.map_id _).symm
      _ = (p.map (algebraMap R S)).map
            ((e.symm : Localization.AtPrime J →+* S).comp (e : S →+* Localization.AtPrime J)) := by
            rw [hsymm_e]
      _ = ((p.map (algebraMap R S)).map (e : S →+* Localization.AtPrime J)).map
            (e.symm : Localization.AtPrime J →+* S) :=
            (Ideal.map_map (e : S →+* Localization.AtPrime J)
              (e.symm : Localization.AtPrime J →+* S)).symm
      _ = (p.map (algebraMap R (Localization.AtPrime J))).map
            (e.symm : Localization.AtPrime J →+* S) := by
            rw [Ideal.map_map (algebraMap R S) (e : S →+* Localization.AtPrime J), hecomp]
      _ = (maximalIdeal (Localization.AtPrime J)).map (e.symm : Localization.AtPrime J →+* S) := by
            rw [hloc]
      _ = J := map_ringEquiv_maximalIdeal e.symm
  have hRp_map : (maximalIdeal Rp).map (algebraMap Rp S) = J := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_map,
      ← IsScalarTower.algebraMap_eq R Rp S, hp_map_S]
  have hfg : J.FG := by
    rw [← hRp_map]
    exact (maximalIdeal Rp).fg_of_isNoetherianRing.map _
  have : IsNoetherianRing (AdicCompletion J S) := by
    let : Field (S ⧸ J) := Ideal.Quotient.field J
    exact Ideal.isNoetherianRing_adicCompletion_of_fg J hfg
  have : IsScalarTower R Rp (AdicCompletion J S) := IsScalarTower.of_algebraMap_eq fun r ↦ by
    rw [IsScalarTower.algebraMap_apply R S (AdicCompletion J S),
      IsScalarTower.algebraMap_apply R Rp S,
      ← IsScalarTower.algebraMap_apply Rp S (AdicCompletion J S)]
  have hflatRpC : Module.Flat Rp (AdicCompletion J S) := by
    refine Module.Flat.of_forall_flat_quotient_pow
        (S := AdicCompletion J S) (I := maximalIdeal Rp) ?_ fun n ↦ ?_
    · have := AdicCompletion.isAdicComplete_self J hfg
      rw [IsScalarTower.algebraMap_eq Rp S (AdicCompletion J S),
        ← Ideal.map_map, hRp_map, Ideal.jacobson_bot]
      exact IsAdicComplete.le_jacobson _
    · set P := maximalIdeal Rp ^ n
      have hP {T : Type u} [CommRing T] [Algebra Rp T] [Algebra S T] [IsScalarTower Rp S T] :
          (P • ⊤ : Submodule Rp T) = ((J ^ n).map (algebraMap S T)).restrictScalars Rp := by
        rw [Ideal.smul_top_eq_map, ← hRp_map, ← Ideal.map_pow, Ideal.map_map,
          ← IsScalarTower.algebraMap_eq]
      let e : (AdicCompletion J S ⧸ (P • ⊤ : Submodule Rp (AdicCompletion J S))) ≃ₗ[Rp]
          S ⧸ (P • ⊤ : Submodule Rp S) :=
        (Submodule.quotEquivOfEq _ _ hP ≪≫ₗ Submodule.Quotient.restrictScalarsEquiv Rp _ ≪≫ₗ
          (AdicCompletion.quotientMapPowAlgEquiv hfg n).toLinearEquiv.restrictScalars Rp) ≪≫ₗ
        (Submodule.quotEquivOfEq _ _ (by rw [hP, Algebra.algebraMap_self, Ideal.map_id]) ≪≫ₗ
          Submodule.Quotient.restrictScalarsEquiv Rp _).symm
      exact .of_linearEquiv (e.extendScalarsOfSurjective Ideal.Quotient.mk_surjective)
  have hflatRC : Module.Flat R (AdicCompletion J S) := Module.Flat.trans R Rp (AdicCompletion J S)
  have : Module.Flat S (AdicCompletion J S) :=
    (Algebra.WeaklyEtale.flat_iff (R := R) (S := S) (T := AdicCompletion J S)).mpr hflatRC
  have := AdicCompletion.faithfullyFlat_of_le_jacobson (maximalIdeal_le_jacobson (⊥ : Ideal S))
  exact .of_faithfullyFlat (AdicCompletion J S)

/-- Whenever `algebra R Ω` is Noetherian (in particular whenever `R` is Noetherian and `Ω` is a
field), localizing `algebra R Ω` at any prime ideal `q` preserves the Krull dimension of the
underlying stalk `R_{q ∩ R}`. -/
theorem ringKrullDim_localization_atPrime_eq {R Ω : Type u} [CommRing R] [CommRing Ω]
    [Algebra R Ω] [IsNoetherianRing (algebra R Ω)] (q : Ideal (algebra R Ω)) [q.IsPrime] :
    ringKrullDim (Localization.AtPrime q) = ringKrullDim (Localization.AtPrime (q.under R)) :=
  TauCeti.Algebra.IndEtale.ringKrullDim_localization_atPrime_eq q

/-- Whenever `algebra R Ω` is Noetherian (in particular whenever `R` is Noetherian and `Ω` is a
field), every prime ideal `q` of `algebra R Ω` has the same height as its contraction `q.under R`
in `R`. -/
theorem height_eq_height_under {R Ω : Type u} [CommRing R] [CommRing Ω] [Algebra R Ω]
    [IsNoetherianRing (algebra R Ω)] (q : Ideal (algebra R Ω)) [q.IsPrime] :
    q.height = (q.under R).height :=
  TauCeti.Algebra.IndEtale.height_eq_height_under q

/-- Whenever `algebra R Ω` is Noetherian (in particular whenever `R` is Noetherian and `Ω` is a
field), localizing `algebra R Ω` at any prime ideal `q` preserves the depth of the underlying
stalk `R_{q ∩ R}`. -/
theorem depth_localization_atPrime_eq {R Ω : Type u} [CommRing R] [CommRing Ω] [Algebra R Ω]
    [IsNoetherianRing (algebra R Ω)] (q : Ideal (algebra R Ω)) [q.IsPrime] :
    IsLocalRing.depth (ModuleCat.of (Localization.AtPrime q) (Localization.AtPrime q)) =
      IsLocalRing.depth (ModuleCat.of (Localization.AtPrime (q.under R))
        (Localization.AtPrime (q.under R))) :=
  TauCeti.Algebra.IndEtale.depth_localization_atPrime_eq q

/-- Whenever `algebra R Ω` is Noetherian (in particular whenever `R` is Noetherian and `Ω` is a
field), the prime localization `(algebra R Ω)_q` is a regular local ring if and only if
`R_{q ∩ R}` is a regular local ring. -/
theorem isRegularLocalRing_localization_atPrime_iff {R Ω : Type u} [CommRing R] [CommRing Ω]
    [Algebra R Ω] [IsNoetherianRing (algebra R Ω)] (q : Ideal (algebra R Ω)) [q.IsPrime] :
    IsRegularLocalRing (Localization.AtPrime q) ↔
      IsRegularLocalRing (Localization.AtPrime (q.under R)) :=
  TauCeti.Algebra.IndEtale.isRegularLocalRing_localization_atPrime_iff q

end StalkUnramified

section DimensionAndDepth

/-- Over any Noetherian commutative ring `R` and field `Ω` equipped with an `R`-algebra structure,
the Krull dimension of `algebra R Ω` equals the height of the kernel prime
`RingHom.ker (algebraMap R Ω)`. -/
theorem ringKrullDim_algebra_eq_height_ker (R Ω : Type u) [CommRing R] [IsNoetherianRing R]
    [Field Ω] [Algebra R Ω] :
    ringKrullDim (algebra R Ω) = (RingHom.ker (algebraMap R Ω)).height := by
  have hm_under : (maximalIdeal (algebra R Ω)).under R = RingHom.ker (algebraMap R Ω) := by
    ext r
    simp only [Ideal.mem_comap, ← ker_toTarget_eq_maximalIdeal R Ω, RingHom.mem_ker,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes]
  rw [← IsLocalRing.maximalIdeal_height_eq_ringKrullDim,
    height_eq_height_under (maximalIdeal (algebra R Ω)), hm_under]

/-- Over any Noetherian commutative ring `R` and field `Ω` equipped with an `R`-algebra structure,
the Krull dimension of `algebra R Ω` equals the Krull dimension of the prime localization
`Localization.AtPrime (RingHom.ker (algebraMap R Ω))`. -/
theorem ringKrullDim_algebra_eq_ringKrullDim_localization_ker (R Ω : Type u) [CommRing R]
    [IsNoetherianRing R] [Field Ω] [Algebra R Ω] :
    have : (RingHom.ker (algebraMap R Ω)).IsPrime := RingHom.ker_isPrime (algebraMap R Ω)
    ringKrullDim (algebra R Ω) =
      ringKrullDim (Localization.AtPrime (RingHom.ker (algebraMap R Ω))) := by
  intro _
  rw [ringKrullDim_algebra_eq_height_ker,
    IsLocalization.AtPrime.ringKrullDim_eq_height (RingHom.ker (algebraMap R Ω))]

/-- Over any Noetherian commutative ring `R` and field `Ω` equipped with an `R`-algebra structure,
the Krull dimension of `algebra R Ω` is at most the Krull dimension of `R`. -/
theorem ringKrullDim_algebra_le (R Ω : Type u) [CommRing R] [IsNoetherianRing R] [Field Ω]
    [Algebra R Ω] :
    ringKrullDim (algebra R Ω) ≤ ringKrullDim R := by
  have : (RingHom.ker (algebraMap R Ω)).IsPrime := RingHom.ker_isPrime (algebraMap R Ω)
  rw [ringKrullDim_algebra_eq_height_ker]
  exact Ideal.height_le_ringKrullDim_of_ne_top Ideal.IsPrime.ne_top'

/-- For a Noetherian local ring `R` and a field `Ω` pointed through a local homomorphism
`algebraMap R Ω`, the pointed étale colimit `algebra R Ω` has the same Krull dimension as `R`
(Stacks Project, Tag 06LK). -/
@[stacks 06LK "strict henselization", simp]
theorem ringKrullDim_algebra_eq (R Ω : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    [Field Ω] [Algebra R Ω] [IsLocalHom (algebraMap R Ω)] :
    ringKrullDim (algebra R Ω) = ringKrullDim R := by
  have hker : RingHom.ker (algebraMap R Ω) = maximalIdeal R := by
    simpa only [RingHom.ker_eq_comap_bot, IsLocalRing.maximalIdeal_eq_bot] using
      IsLocalRing.maximalIdeal_comap (algebraMap R Ω)
  rw [ringKrullDim_algebra_eq_height_ker, hker, IsLocalRing.maximalIdeal_height_eq_ringKrullDim]

grind_pattern ringKrullDim_algebra_eq => ringKrullDim (algebra R Ω), algebra R Ω

/-- Over a Noetherian local ring `R` with a field-valued local pointing `R → Ω`, base change to
`algebra R Ω` preserves the depth of every finitely generated `R`-module `M`
(Stacks Project, Tag 06LL). -/
@[stacks 06LL "strict henselization", simp]
theorem depth_tensorProduct_algebra {R Ω : Type u} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] [Field Ω] [Algebra R Ω] [IsLocalHom (algebraMap R Ω)]
    (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M] :
    IsLocalRing.depth (ModuleCat.of (algebra R Ω) (algebra R Ω ⊗[R] M)) =
      IsLocalRing.depth (ModuleCat.of R M) := by
  set S : Type u := ↑(algebra R Ω)
  have hmax : ((maximalIdeal R).map (algebraMap R S) • ⊤ : Submodule S S) = maximalIdeal S := by
    simpa [S] using (maximalIdeal_eq_map R Ω).symm
  have hdepth0 : IsLocalRing.depth (ModuleCat.of S (S ⧸ maximalIdeal S)) = 0 := by
    rw [IsLocalRing.depth_eq_zero_iff_nontrivial_linearMap]
    exact nontrivial_of_ne (LinearMap.id : S ⧸ maximalIdeal S →ₗ[S] S ⧸ maximalIdeal S) 0
      fun h ↦ one_ne_zero (LinearMap.congr_fun h 1)
  rw [IsLocalRing.depth_tensorProduct_eq_add_of_flat (R := R) (S := S) (N := S) (M := M),
    IsLocalRing.depth_eq_of_linearEquiv (Submodule.quotEquivOfEq _ _ hmax),
    hdepth0, add_zero]

grind_pattern depth_tensorProduct_algebra =>
  IsLocalRing.depth (ModuleCat.of (algebra R Ω) (algebra R Ω ⊗[R] M)),
  algebra R Ω, algebra R Ω ⊗[R] M

/-- Over a Noetherian local ring `R` with a field-valued local pointing `R → Ω`, the pointed étale
colimit `algebra R Ω` has the same depth as `R` (Stacks Project, Tag 06LL). -/
@[stacks 06LL "strict henselization", simp]
theorem depth_algebra (R Ω : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    [Field Ω] [Algebra R Ω] [IsLocalHom (algebraMap R Ω)] :
    IsLocalRing.depth (ModuleCat.of (algebra R Ω) (algebra R Ω)) =
      IsLocalRing.depth (ModuleCat.of R R) := by
  rw [← depth_tensorProduct_algebra (R := R) (Ω := Ω) R]
  exact (IsLocalRing.depth_eq_of_linearEquiv
    (TensorProduct.AlgebraTensorModule.rid R (algebra R Ω) (algebra R Ω))).symm

grind_pattern depth_algebra =>
  IsLocalRing.depth (ModuleCat.of (algebra R Ω) (algebra R Ω)), algebra R Ω

end DimensionAndDepth

section CohenMacaulaySerreRegular

/-- Serre's condition `(R_n)` ascends from any Noetherian commutative ring `R` to `algebra R Ω` for
any field-valued `R`-algebra `Ω`. -/
theorem satisfiesSerreR_algebra {R : Type u} [CommRing R] [IsNoetherianRing R] (Ω : Type u)
    [Field Ω] [Algebra R Ω] {n : ℕ} (h : Ring.SatisfiesSerreR n R) :
    Ring.SatisfiesSerreR n (algebra R Ω) := by
  rw [Ring.satisfiesSerreR_iff] at h ⊢
  intro q _ hq
  rw [height_eq_height_under q] at hq
  exact (isRegularLocalRing_localization_atPrime_iff q).mpr (h (q.under R) hq)

/-- Serre's condition `(S_n)` ascends from any Noetherian commutative ring `R` to `algebra R Ω` for
any field-valued `R`-algebra `Ω`. -/
theorem satisfiesSerreS_algebra {R : Type u} [CommRing R] [IsNoetherianRing R] (Ω : Type u)
    [Field Ω] [Algebra R Ω] {n : ℕ} (h : Module.SatisfiesSerreS n R R) :
    Module.SatisfiesSerreS n (algebra R Ω) (algebra R Ω) := by
  rw [Module.satisfiesSerreS_self_iff] at h ⊢
  intro q _
  rw [ringKrullDim_localization_atPrime_eq q, depth_localization_atPrime_eq q]
  exact h (q.under R)

/-- For any Cohen–Macaulay commutative ring `R` and field-valued `R`-algebra `Ω`, the pointed étale
colimit `algebra R Ω` is a Cohen–Macaulay ring. -/
scoped instance isCohenMacaulay_algebra (R Ω : Type u) [CommRing R] [Field Ω] [Algebra R Ω]
    [TauCeti.Ring.IsCohenMacaulay R] : TauCeti.Ring.IsCohenMacaulay (algebra R Ω) :=
  TauCeti.Ring.isCohenMacaulay_iff_forall_satisfiesSerreS.mpr fun n ↦
    satisfiesSerreS_algebra Ω
      (TauCeti.Ring.isCohenMacaulay_iff_forall_satisfiesSerreS.mp ‹_› n)

/-- For any regular commutative ring `R` and field-valued `R`-algebra `Ω`, the pointed étale
colimit `algebra R Ω` is a regular ring. -/
scoped instance isRegularRing_algebra (R Ω : Type u) [CommRing R] [Field Ω] [Algebra R Ω]
    [IsRegularRing R] : IsRegularRing (algebra R Ω) :=
  isRegularRing_iff.mpr fun q _ ↦
    (isRegularLocalRing_localization_atPrime_iff q).mpr inferInstance

/-- Over a Noetherian local ring `R` with a field-valued local pointing `R → Ω`, `algebra R Ω`
satisfies Serre's condition `(R_n)` if and only if `R` does (Stacks Project, Tag 06LM). -/
@[stacks 06LM "strict henselization", simp]
theorem satisfiesSerreR_algebra_iff (R Ω : Type u) [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] [Field Ω] [Algebra R Ω] [IsLocalHom (algebraMap R Ω)] {n : ℕ} :
    Ring.SatisfiesSerreR n (algebra R Ω) ↔ Ring.SatisfiesSerreR n R := by
  refine ⟨fun h ↦ ?_, satisfiesSerreR_algebra Ω⟩
  have : Module.FaithfullyFlat R (algebra R Ω) := .of_flat_of_isLocalHom
  rw [Ring.satisfiesSerreR_iff] at h ⊢
  intro p _ hp
  obtain ⟨q, _, _⟩ := Ideal.exists_isPrime_liesOver_of_faithfullyFlat (B := algebra R Ω) p
  have hqp : p = q.under R := Ideal.LiesOver.over
  subst hqp
  have hq : q.height ≤ n := by
    rwa [height_eq_height_under q]
  exact (isRegularLocalRing_localization_atPrime_iff q).mp (h q hq)

grind_pattern satisfiesSerreR_algebra_iff => Ring.SatisfiesSerreR n (algebra R Ω), algebra R Ω

/-- Over a Noetherian local ring `R` with a field-valued local pointing `R → Ω`, `algebra R Ω`
satisfies Serre's condition `(S_n)` if and only if `R` does (Stacks Project, Tag 06LM). -/
@[stacks 06LM "strict henselization", simp]
theorem satisfiesSerreS_algebra_iff (R Ω : Type u) [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] [Field Ω] [Algebra R Ω] [IsLocalHom (algebraMap R Ω)] {n : ℕ} :
    Module.SatisfiesSerreS n (algebra R Ω) (algebra R Ω) ↔ Module.SatisfiesSerreS n R R := by
  refine ⟨fun h ↦ ?_, satisfiesSerreS_algebra Ω⟩
  have : Module.FaithfullyFlat R (algebra R Ω) := .of_flat_of_isLocalHom
  rw [Module.satisfiesSerreS_self_iff] at h ⊢
  intro p _
  obtain ⟨q, _, _⟩ := Ideal.exists_isPrime_liesOver_of_faithfullyFlat (B := algebra R Ω) p
  have hqp : p = q.under R := Ideal.LiesOver.over
  subst hqp
  have hq := h q
  rwa [ringKrullDim_localization_atPrime_eq q, depth_localization_atPrime_eq q] at hq

grind_pattern satisfiesSerreS_algebra_iff =>
  Module.SatisfiesSerreS n (algebra R Ω) (algebra R Ω), algebra R Ω

/-- Over a local ring `R` with a field-valued local pointing `R → Ω` (without assuming Noetherianity
in advance, since `IsCohenMacaulay` includes Noetherianity on both sides), `algebra R Ω` is a
Cohen–Macaulay ring if and only if `R` is (Stacks Project, Tag 06LM). -/
@[stacks 06LM "strict henselization"]
theorem isCohenMacaulay_algebra_iff (R Ω : Type u) [CommRing R] [IsLocalRing R]
    [Field Ω] [Algebra R Ω] [IsLocalHom (algebraMap R Ω)] :
    TauCeti.Ring.IsCohenMacaulay (algebra R Ω) ↔ TauCeti.Ring.IsCohenMacaulay R := by
  refine ⟨fun _ ↦ ?_, fun _ ↦ inferInstance⟩
  have : IsNoetherianRing R := (isNoetherianRing_algebra_iff R Ω).mp inferInstance
  exact TauCeti.Ring.isCohenMacaulay_iff_forall_satisfiesSerreS.mpr fun n ↦
    (satisfiesSerreS_algebra_iff R Ω).mp
      (TauCeti.Ring.isCohenMacaulay_iff_forall_satisfiesSerreS.mp ‹_› n)

grind_pattern isCohenMacaulay_algebra_iff => TauCeti.Ring.IsCohenMacaulay (algebra R Ω), algebra R Ω

/-- Over a Noetherian local ring `R` with a field-valued local pointing `R → Ω`, `algebra R Ω` is
Cohen–Macaulay as a module over itself if and only if `R` is (Stacks Project, Tag 06LM). -/
@[stacks 06LM "strict henselization", simp]
theorem isCohenMacaulay_self_algebra_iff (R Ω : Type u) [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] [Field Ω] [Algebra R Ω] [IsLocalHom (algebraMap R Ω)] :
    Module.IsCohenMacaulay (algebra R Ω) (algebra R Ω) ↔ Module.IsCohenMacaulay R R := by
  rw [← TauCeti.Ring.isCohenMacaulay_iff_of_isLocalRing,
    ← TauCeti.Ring.isCohenMacaulay_iff_of_isLocalRing,
    isCohenMacaulay_algebra_iff]

grind_pattern isCohenMacaulay_self_algebra_iff =>
  Module.IsCohenMacaulay (algebra R Ω) (algebra R Ω), algebra R Ω

/-- Over a local ring `R` with a field-valued local pointing `R → Ω` (without assuming Noetherianity
in advance, since `IsRegularRing` includes Noetherianity on both sides), `algebra R Ω` is a regular
ring if and only if `R` is (Stacks Project, Tag 06LN). -/
@[stacks 06LN "strict henselization"]
theorem isRegularRing_algebra_iff (R Ω : Type u) [CommRing R] [IsLocalRing R]
    [Field Ω] [Algebra R Ω] [IsLocalHom (algebraMap R Ω)] :
    IsRegularRing (algebra R Ω) ↔ IsRegularRing R := by
  refine ⟨fun _ ↦ ?_, fun _ ↦ inferInstance⟩
  have : Module.FaithfullyFlat R (algebra R Ω) := .of_flat_of_isLocalHom
  exact TauCeti.IsRegularRing.of_faithfullyFlat (S := algebra R Ω)

grind_pattern isRegularRing_algebra_iff => IsRegularRing (algebra R Ω), algebra R Ω

end CohenMacaulaySerreRegular

section Witnesses

/-- Strict dimension-drop witness at a non-local generic pointing on a Noetherian local domain: for
`R = Localization.AtPrime (Ideal.span {(5 : ℤ)})` and `Ω = ℚ`, the canonical localization map
`R → ℚ` is not local, and `algebra R ℚ` is nontrivial of Krull dimension `0`, whereas
`ringKrullDim R = 1`. -/
theorem ringKrullDim_algebra_localization_span_five_rat :
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    let p5 : Ideal ℤ := Ideal.span {((5 : ℕ) : ℤ)}
    let R := Localization.AtPrime p5
    let : Algebra R ℚ :=
      IsLocalization.localizationAlgebraOfSubmonoidLe R ℚ p5.primeCompl (nonZeroDivisors ℤ)
        p5.primeCompl_le_nonZeroDivisors
    IsLocalRing R ∧ IsNoetherianRing R ∧ IsDomain R ∧
      ¬ IsLocalHom (algebraMap R ℚ) ∧
      Nontrivial (algebra R ℚ) ∧
      ringKrullDim (algebra R ℚ) = 0 ∧
      ringKrullDim R = 1 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  set p5 : Ideal ℤ := Ideal.span {((5 : ℕ) : ℤ)}
  set R := Localization.AtPrime p5
  let : Algebra R ℚ :=
    IsLocalization.localizationAlgebraOfSubmonoidLe R ℚ p5.primeCompl (nonZeroDivisors ℤ)
      p5.primeCompl_le_nonZeroDivisors
  have hcomp : (algebraMap R ℚ).comp (algebraMap ℤ R) = algebraMap ℤ ℚ :=
    IsLocalization.lift_comp _
  have hnot_loc : ¬ IsLocalHom (algebraMap R ℚ) := by
    intro hloc
    have h5mem : algebraMap ℤ R 5 ∈ maximalIdeal R := by
      rw [← Localization.AtPrime.map_eq_maximalIdeal]
      exact Ideal.mem_map_of_mem _ (Ideal.subset_span rfl)
    have h5q : IsUnit (algebraMap R ℚ (algebraMap ℤ R 5)) := by
      rw [← RingHom.comp_apply, hcomp]
      exact isUnit_iff_ne_zero.mpr (by norm_num)
    exact IsLocalRing.notMem_maximalIdeal.mpr (isUnit_of_map_unit (algebraMap R ℚ) _ h5q) h5mem
  have hinj : Function.Injective (algebraMap R ℚ) := by
    intro x y hxy
    obtain ⟨⟨a, s⟩, has⟩ := IsLocalization.surj p5.primeCompl x
    obtain ⟨⟨b, t⟩, hbt⟩ := IsLocalization.surj p5.primeCompl y
    have hst : IsUnit (algebraMap ℤ R s * algebraMap ℤ R t) :=
      (IsLocalization.map_units R s).mul (IsLocalization.map_units R t)
    apply hst.mul_left_inj.mp
    have h1 : x * (algebraMap ℤ R s * algebraMap ℤ R t) = algebraMap ℤ R (a * t) := by
      calc
        x * (algebraMap ℤ R s * algebraMap ℤ R t)
            = (x * algebraMap ℤ R s) * algebraMap ℤ R t := by ring
        _ = algebraMap ℤ R a * algebraMap ℤ R t := by rw [has]
        _ = algebraMap ℤ R (a * t) := (map_mul _ _ _).symm
    have h2 : y * (algebraMap ℤ R s * algebraMap ℤ R t) = algebraMap ℤ R (b * s) := by
      calc
        y * (algebraMap ℤ R s * algebraMap ℤ R t)
            = (y * algebraMap ℤ R t) * algebraMap ℤ R s := by ring
        _ = algebraMap ℤ R b * algebraMap ℤ R s := by rw [hbt]
        _ = algebraMap ℤ R (b * s) := (map_mul _ _ _).symm
    rw [h1, h2]
    congr 1
    apply FaithfulSMul.algebraMap_injective ℤ ℚ
    have hq : algebraMap R ℚ (x * (algebraMap ℤ R s * algebraMap ℤ R t)) =
        algebraMap R ℚ (y * (algebraMap ℤ R s * algebraMap ℤ R t)) := by
      rw [map_mul (algebraMap R ℚ) x, map_mul (algebraMap R ℚ) y, hxy]
    rw [h1, h2] at hq
    simpa only [← RingHom.comp_apply, hcomp] using hq
  have hker : RingHom.ker (algebraMap R ℚ) = ⊥ :=
    (RingHom.injective_iff_ker_eq_bot (algebraMap R ℚ)).mp hinj
  have hdim0 : ringKrullDim (algebra R ℚ) = 0 := by
    rw [ringKrullDim_algebra_eq_height_ker R ℚ, hker, Ideal.height_bot (R := R)]
    rfl
  have hne0 : p5 ≠ ⊥ := Ideal.span_singleton_eq_bot.not.mpr (by decide)
  have hdvr : IsDiscreteValuationRing R :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain ℤ hne0 R
  have hdim1 : ringKrullDim R = 1 := IsDiscreteValuationRing.ringKrullDim_eq_one R
  exact ⟨inferInstance, inferInstance, inferInstance, hnot_loc, inferInstance, hdim0, hdim1⟩

/-- Without the `IsLocalHom (algebraMap R Ω)` hypothesis, the inequality
`ringKrullDim (algebra R Ω) ≤ ringKrullDim R` can be strict even when `R` is a Noetherian local
domain and `algebra R Ω` is nontrivial. -/
theorem exists_isLocalRing_nontrivial_ringKrullDim_algebra_lt :
    ∃ (R Ω : Type) (_ : CommRing R) (_ : IsLocalRing R) (_ : IsNoetherianRing R) (_ : IsDomain R)
      (_ : Field Ω) (_ : Algebra R Ω),
      ¬ IsLocalHom (algebraMap R Ω) ∧
      Nontrivial (algebra R Ω) ∧
      ringKrullDim (algebra R Ω) < ringKrullDim R := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  set p5 : Ideal ℤ := Ideal.span {((5 : ℕ) : ℤ)}
  set R := Localization.AtPrime p5
  let algRQ : Algebra R ℚ :=
    IsLocalization.localizationAlgebraOfSubmonoidLe R ℚ p5.primeCompl (nonZeroDivisors ℤ)
      p5.primeCompl_le_nonZeroDivisors
  obtain ⟨hloc, hnoeth, hdom, hnot_loc, hnt, hdim0, hdim1⟩ :=
    ringKrullDim_algebra_localization_span_five_rat
  refine ⟨R, ℚ, inferInstance, hloc, hnoeth, hdom, inferInstance, algRQ, hnot_loc, hnt, ?_⟩
  rw [hdim0, hdim1]
  exact zero_lt_one

/-- Positive 1-dimensional Cohen–Macaulay regular witness: for the discrete valuation ring
`R = Localization.AtPrime (Ideal.span {(5 : ℤ)})` pointed locally in a separable closure `Ω` of its
residue field, the strict henselization `algebra R Ω` is a nontrivial `1`-dimensional
Cohen–Macaulay regular ring. -/
theorem ringKrullDim_algebra_localization_span_five_sepClosure :
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    let p5 : Ideal ℤ := Ideal.span {((5 : ℕ) : ℤ)}
    let R := Localization.AtPrime p5
    let Ω := SeparableClosure (ResidueField R)
    Nontrivial (algebra R Ω) ∧
      ringKrullDim (algebra R Ω) = 1 ∧
      TauCeti.Ring.IsCohenMacaulay (algebra R Ω) ∧
      IsRegularRing (algebra R Ω) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  set p5 : Ideal ℤ := Ideal.span {((5 : ℕ) : ℤ)}
  set R := Localization.AtPrime p5
  set Ω := SeparableClosure (ResidueField R)
  have hlocR : IsLocalHom (algebraMap R (ResidueField R)) := by
    rw [ResidueField.algebraMap_eq]
    infer_instance
  have hlocΩ : IsLocalHom (algebraMap R Ω) := by
    rw [IsScalarTower.algebraMap_eq R (ResidueField R) Ω]
    exact RingHom.isLocalHom_comp _ _
  have hne0 : p5 ≠ ⊥ := Ideal.span_singleton_eq_bot.not.mpr (by decide)
  have hdvr : IsDiscreteValuationRing R :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain ℤ hne0 R
  have : IsRegularLocalRing R := inferInstance
  have : IsRegularRing R := inferInstance
  have : TauCeti.Ring.IsCohenMacaulay R := inferInstance
  have hdim1 : ringKrullDim R = 1 := IsDiscreteValuationRing.ringKrullDim_eq_one R
  refine ⟨inferInstance, ?_, inferInstance, inferInstance⟩
  rw [ringKrullDim_algebra_eq R Ω, hdim1]

/-- Negative non-tautology witness: for the non-reduced Artinian local ring `ZMod 4` pointed
locally in `ZMod 2`, the pointed étale colimit `algebra (ZMod 4) (ZMod 2)` is nontrivial and
Cohen–Macaulay, yet not a regular ring. -/
theorem not_isRegularRing_algebra_zmod_four_zmod_two :
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let : Algebra (ZMod 4) (ZMod 2) := ZMod.algebra' (ZMod 2) 2 (by decide)
    Nontrivial (algebra (ZMod 4) (ZMod 2)) ∧
      TauCeti.Ring.IsCohenMacaulay (algebra (ZMod 4) (ZMod 2)) ∧
      ¬ IsRegularRing (algebra (ZMod 4) (ZMod 2)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Algebra (ZMod 4) (ZMod 2) := ZMod.algebra' (ZMod 2) 2 (by decide)
  have hloc4 : IsLocalRing (ZMod 4) :=
    inferInstanceAs (IsLocalRing (ZMod (2 ^ 2)))
  have hcmZ4 : TauCeti.Ring.IsCohenMacaulay (ZMod 4) :=
    TauCeti.Ring.IsCohenMacaulay.of_krullDimLE_zero
  refine ⟨inferInstance, inferInstance, ?_⟩
  rw [isRegularRing_algebra_iff (ZMod 4) (ZMod 2)]
  intro hreg
  have hred : IsReduced (ZMod 4) := TauCeti.IsRegularRing.isReduced
  have h2 : (2 : ZMod 4) = 0 := hred.eq_zero (2 : ZMod 4) ⟨2, by decide⟩
  exact absurd h2 (by decide)

end Witnesses

end PaperLib.StrictHenselization
