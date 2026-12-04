module

public import PaperLib.AlgebraicTopology.ChromaticHomotopy.BrauerCohomology.MerkurjevSuslin
public import PaperLib.AlgebraicTopology.HigherKTheoryChromatic.MilnorKMod.Operations
public import TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologicalDimension.Basic
public import TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologicalDimension.TrivialFp
public import TauCeti.Topology.Algebra.Group.Profinite.Sylow.Basic

import PaperLib.AlgebraicTopology.ChromaticHomotopy.BrauerCohomology.Bockstein
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.FiniteExtension
import TauCeti.FieldTheory.GaloisCohomology.KummerCoeffProP
import TauCeti.RepresentationTheory.Homological.ContCohomology.Additive
import TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologicalDimension.ClosedSubgroup
import TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologicalDimension.ContinuousMulEquiv
import TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologicalDimension.IndexNotDvd
import TauCeti.Topology.Algebra.Group.Profinite.ProP.CohomologicalDimension
import TauCeti.Topology.Algebra.Group.Profinite.Sylow.CohomologicalDimension
import TauCeti.Topology.Algebra.Group.Profinite.Sylow.Existence

/-!
# Galois $\ell$-Cohomological Dimension and Real / Separably Closed Norm Residue Specializations

Building on `BrauerCohomology.MerkurjevSuslin`, `BrauerCohomology.Bockstein`, and `MilnorKMod`,
this module establishes the cohomological-dimension and real/separably closed corollaries of the
Voevodsky--Rost norm residue isomorphism theorem (`MilnorKTheory.norm_residue_bijective`):

1. **Milnor $K$-theory vanishing, cyclotomic descent, and Galois $\ell$-cohomological dimension**:
   equivalence of $K_n^{\mathrm{M}}(F)/m = 0$, $m$-divisibility of $K_n^{\mathrm{M}}(F)$, and
   $H_{\mathrm{cont}}^n(G_F, \mu_m^{\otimes n}) = 0$; degree-raising and prime-power Bockstein
   vanishing; arbitrary-weight Tate untwisting and cyclotomic descent without assuming
   $\zeta_\ell \in F$; and the exact characterization of $\mathrm{cd}_\ell(G_F) \le d$ via
   vanishing of $K_{d+1}^{\mathrm{M}}(L)/\ell$ across finite separable extensions $L/F$ (or on the
   fixed field of a Sylow pro-$\ell$ subgroup).
2. **Real and separably closed norm residue specializations**: vanishing of
   $H_{\mathrm{cont}}^n(G_{\mathbb{R}}, \mu_m^{\otimes n})$ for odd $m$, explicit isomorphism
   $H_{\mathrm{cont}}^n(G_{\mathbb{R}}, \mu_m^{\otimes n}) \simeq_+ \mathbb{Z}/2\mathbb{Z}$ for
   even $m \ge 1$ and $n \ge 1$, vanishing over separably closed fields, and the real Brauer
   $2$-torsion isomorphism $\mathrm{Br}(\mathbb{R})[2] \simeq_+ \mathbb{Z}/2\mathbb{Z}$.

## Main definitions

All declarations live in `namespace PaperLib.MilnorKTheory` and carry `@[megatheorem_corollary]`:

- `continuousCohomologyRealTateTwistAddEquivZMod2`, `brauerTwoTorsionRealAddEquivZMod2`.

## Main results

- Vanishing and $\mathrm{cd}_\ell$:
  `subsingleton_milnorKGroupMod_iff_subsingleton_continuousCohomology`,
  `divisible_milnorKGroup_iff_subsingleton_continuousCohomology`,
  `subsingleton_continuousCohomology_tateTwist_of_subsingleton_milnorKGroupMod_le`,
  `subsingleton_continuousCohomology_tateTwist_pow_of_subsingleton_milnorKGroupMod`,
  `subsingleton_tateTwist_cohom_any_weight_of_milnorKGroupMod`,
  `subsingleton_cohomFp_of_subsingleton_milnorKGroupMod_of_primitiveRoot`,
  `subsingleton_cohomFp_of_subsingleton_milnorKGroupMod_adjoin_primitiveRoot`,
  `subsingleton_tateTwist_cohom_of_milnorKGroupMod_adjoin_primitiveRoot`,
  `subsingleton_tateTwist_pow_cohom_of_milnorKGroupMod_adjoin_primitiveRoot`,
  `subsingleton_milnorKGroupMod_of_cohomologicalDimensionAt_le`,
  `cohomologicalDimensionAt_le_of_subsingleton_milnorKGroupMod_fixedField`,
  `cohomologicalDimensionAt_le_of_forall_finite_milnorKGroupMod`,
  `cohomologicalDimensionAt_le_iff_forall_finite_milnorKGroupMod`.
- Real & separably closed specializations:
  `subsingleton_continuousCohomology_real_tateTwist_of_odd`,
  `continuousCohomologyRealTateTwistAddEquivZMod2_galoisSymbolUnmod`,
  `continuousCohomologyRealTateTwistAddEquivZMod2_galoisSymbolUnmod_neg_one`,
  `nontrivial_continuousCohomology_real_tateTwist_of_even`,
  `subsingleton_continuousCohomology_tateTwist_of_isSepClosed`,
  `brauerGroup_twoTorsion_real_eq_quaternionSubgroup`,
  `brauerTwoTorsionRealAddEquivZMod2_quaternionClass`,
  `brauerTwoTorsionRealAddEquivZMod2_quaternionClass_neg_one`.

## References

- V. Voevodsky, *On motivic cohomology with $\mathbb{Z}/\ell$-coefficients*, Ann. of Math. 174
  (2011), 401–438, DOI `10.4007/annals.2011.174.1.11`.
- V. Voevodsky, *Motivic cohomology with $\mathbb{Z}/2$-coefficients*, Publ. Math. IHÉS 98 (2003),
  59–104, DOI `10.1007/s10240-003-0010-6`.
- J.-P. Serre, *Galois Cohomology*, Springer (1997), DOI `10.1007/978-3-642-59141-9`.
- P. Gille, T. Szamuely, *Central Simple Algebras and Galois Cohomology*, Cambridge University
  Press (2006), DOI `10.1017/CBO9780511607219`.
- J. Milnor, *Algebraic $K$-theory and quadratic forms*, Inventiones Mathematicae 9 (1970),
  318–344, DOI `10.1007/BF01425486`.
-/

public section

open CategoryTheory
open TauCeti (AbsoluteGaloisGroup)
open MilnorKTheory

universe u

namespace PaperLib.MilnorKTheory

section VanishingAndCohomologicalDimension

variable {F : Type u} [Field F]

private theorem subsingleton_milnorKGroupMod_iff_divisible {R : Type*} [CommRing R] (n m : ℕ) :
    Subsingleton (MilnorKGroupMod R n m) ↔
      ∀ x : MilnorKGroup R n, ∃ y : MilnorKGroup R n, m • y = x := by
  rw [subsingleton_iff_forall_eq 0]
  constructor
  · intro h x
    exact (toMilnorKGroupMod_eq_zero_iff R x).mp (h (toMilnorKGroupMod R n m x))
  · intro h q
    obtain ⟨x, rfl⟩ := toMilnorKGroupMod_surjective R n m q
    exact (toMilnorKGroupMod_eq_zero_iff R x).mpr (h x)

/-- **Mod-$m$ Milnor $K$-theory vanishing equals Tate-twist cohomology vanishing**:
$K_n^{\mathrm{M}}(F)/m = 0 \iff H_{\mathrm{cont}}^n(G_F, \mu_m^{\otimes n}) = 0$. -/
@[megatheorem_corollary]
theorem subsingleton_milnorKGroupMod_iff_subsingleton_continuousCohomology
    {m : ℕ} (hm : IsUnit (m : F)) (n : ℕ) :
    Subsingleton (MilnorKGroupMod F n m) ↔
      Subsingleton (continuousCohomology n (tateTwistRep F m n)) :=
  (normResidueAddEquiv hm n).toEquiv.subsingleton_congr

/-- **Divisibility of Milnor $K$-theory equals cohomology vanishing**: $K_n^{\mathrm{M}}(F)$ is
$m$-divisible iff $H_{\mathrm{cont}}^n(G_F, \mu_m^{\otimes n}) = 0$. -/
@[megatheorem_corollary]
theorem divisible_milnorKGroup_iff_subsingleton_continuousCohomology
    {m : ℕ} (hm : IsUnit (m : F)) (n : ℕ) :
    (∀ x : MilnorKGroup F n, ∃ y : MilnorKGroup F n, m • y = x) ↔
      Subsingleton (continuousCohomology n (tateTwistRep F m n)) :=
  (subsingleton_milnorKGroupMod_iff_divisible n m).symm.trans
    (subsingleton_milnorKGroupMod_iff_subsingleton_continuousCohomology hm n)

/-- **Degree-raising cohomology vanishing**: if $K_d^{\mathrm{M}}(F)/m = 0$ and $d \le q$, then
$H_{\mathrm{cont}}^q(G_F, \mu_m^{\otimes q}) = 0$. -/
@[megatheorem_corollary]
theorem subsingleton_continuousCohomology_tateTwist_of_subsingleton_milnorKGroupMod_le
    {m d q : ℕ} (hm : IsUnit (m : F)) (hdq : d ≤ q) [Subsingleton (MilnorKGroupMod F d m)] :
    Subsingleton (continuousCohomology q (tateTwistRep F m q)) := by
  have : Subsingleton (MilnorKGroupMod F q m) := subsingleton_milnorKGroupMod_of_le hdq
  exact (subsingleton_milnorKGroupMod_iff_subsingleton_continuousCohomology hm q).mp this

/-- **Prime-power Tate-twist cohomology vanishing via Bockstein**: if $K_n^{\mathrm{M}}(F)/\ell = 0$
and $\ell \in F^\times$, then $H_{\mathrm{cont}}^n(G_F, \mu_{\ell^r}^{\otimes n}) = 0$ for every
$r \in \mathbb{N}$. -/
@[megatheorem_corollary]
theorem subsingleton_continuousCohomology_tateTwist_pow_of_subsingleton_milnorKGroupMod
    {ℓ n : ℕ} (hℓ : IsUnit (ℓ : F)) [Subsingleton (MilnorKGroupMod F n ℓ)] (r : ℕ) :
    Subsingleton (continuousCohomology n (tateTwistRep F (ℓ ^ r) n)) := by
  have : Subsingleton (MilnorKGroupMod F n (ℓ ^ r)) :=
    subsingleton_milnorKGroupMod_pow_of_subsingleton r
  have hpow : IsUnit ((ℓ ^ r : ℕ) : F) := by rw [Nat.cast_pow]; exact hℓ.pow r
  exact (subsingleton_milnorKGroupMod_iff_subsingleton_continuousCohomology hpow n).mp this

/-- **Arbitrary-weight Tate-twist vanishing with a primitive root**: if $F$ contains a primitive
$m$-th root of unity ($m \in F^\times$) and $K_d^{\mathrm{M}}(F)/m = 0$, then
$H_{\mathrm{cont}}^q(G_F, \mu_m^{\otimes j}) = 0$ for all $q \ge d$ and every weight $j$. -/
@[megatheorem_corollary]
theorem subsingleton_tateTwist_cohom_any_weight_of_milnorKGroupMod
    {m d q j : ℕ} (hm : IsUnit (m : F)) {ζ : F} (hζ : IsPrimitiveRoot ζ m) (hdq : d ≤ q)
    [Subsingleton (MilnorKGroupMod F d m)] :
    Subsingleton (continuousCohomology q (tateTwistRep F m j)) := by
  have : Subsingleton (continuousCohomology q (tateTwistRep F m q)) :=
    subsingleton_continuousCohomology_tateTwist_of_subsingleton_milnorKGroupMod_le hm hdq
  exact TauCeti.ContinuousCohomology.subsingleton_continuousCohomology_of_iso
    (tateTwistIsoOfPrimitiveRoot hm hζ j q) q

/-- **Mod-$\ell$ trivial-coefficient vanishing with a primitive $\ell$-th root**: if $F$ contains a
primitive $\ell$-th root of unity ($\ell$ prime, $\ell \in F^\times$) and
$K_d^{\mathrm{M}}(F)/\ell = 0$, then $H_{\mathrm{cont}}^q(G_F, \mathbb{F}_\ell) = 0$ for all
$q \ge d$. -/
@[megatheorem_corollary]
theorem subsingleton_cohomFp_of_subsingleton_milnorKGroupMod_of_primitiveRoot
    {ℓ d q : ℕ} [Fact ℓ.Prime] (hℓ : IsUnit (ℓ : F)) {ζ : F} (hζ : IsPrimitiveRoot ζ ℓ)
    (hdq : d ≤ q) [Subsingleton (MilnorKGroupMod F d ℓ)] :
    Subsingleton (TauCeti.cohomFp ℓ (AbsoluteGaloisGroup F) q) := by
  have h0 : Subsingleton (continuousCohomology q (tateTwistRep F ℓ 0)) :=
    subsingleton_tateTwist_cohom_any_weight_of_milnorKGroupMod hℓ hζ hdq (j := 0)
  exact (TauCeti.subsingleton_continuousCohomology_iff_subsingleton_cohomFp_of_natCard_eq
    (TateTwist F ℓ 0) (natCard_tateTwist hℓ 0) (tateTwist_zero_smul F ℓ) q).mp h0

/-- **Cyclotomic descent to $H^q(G_F, \mathbb{F}_\ell)$ without assuming $\zeta_\ell \in F$**: for
prime $\ell \in F^\times$ and a primitive $\ell$-th root $\zeta \in F^{\mathrm{s}}$, if
$K_d^{\mathrm{M}}(F(\zeta))/\ell = 0$, then $H_{\mathrm{cont}}^q(G_F, \mathbb{F}_\ell) = 0$ for
all $q \ge d$. -/
@[megatheorem_corollary]
theorem subsingleton_cohomFp_of_subsingleton_milnorKGroupMod_adjoin_primitiveRoot
    {ℓ d q : ℕ} [Fact ℓ.Prime] (hℓ : IsUnit (ℓ : F)) {ζ : SeparableClosure F}
    (hζ : IsPrimitiveRoot ζ ℓ) (hdq : d ≤ q)
    [Subsingleton
      (MilnorKGroupMod (IntermediateField.adjoin F ({ζ} : Set (SeparableClosure F))) d ℓ)] :
    Subsingleton (TauCeti.cohomFp ℓ (AbsoluteGaloisGroup F) q) := by
  let L := IntermediateField.adjoin F ({ζ} : Set (SeparableClosure F))
  have : FiniteDimensional F L := finiteDimensional_adjoin_primitiveRoot Fact.out hζ
  let ζL : L := ⟨ζ, IntermediateField.subset_adjoin F ({ζ} : Set (SeparableClosure F)) rfl⟩
  have hζL : IsPrimitiveRoot ζL ℓ :=
    ⟨Subtype.ext hζ.pow_eq_one, fun l hl ↦ hζ.dvd_of_pow_eq_one l (congrArg Subtype.val hl)⟩
  have hℓL : IsUnit (ℓ : L) := by
    have h := hℓ.map (algebraMap F L)
    rwa [map_natCast] at h
  have : Subsingleton (TauCeti.cohomFp ℓ (AbsoluteGaloisGroup L) q) :=
    subsingleton_cohomFp_of_subsingleton_milnorKGroupMod_of_primitiveRoot hℓL hζL hdq
  let U := TauCeti.galoisSubgroup F L L.val
  have hU_sub : Subsingleton (TauCeti.cohomFp ℓ U.toSubgroup q) :=
    (TauCeti.cohomFpLinearEquiv ℓ
      (TauCeti.galoisSubgroupEquiv F L L.val) q).symm.toEquiv.subsingleton
  have hU_ndvd : ¬ ℓ ∣ U.toSubgroup.index := by
    rw [TauCeti.galoisSubgroup_index]
    exact ((Nat.Prime.coprime_iff_not_dvd Fact.out).mp
      (coprime_finrank_adjoin_primitiveRoot Fact.out hℓ hζ).symm)
  have hinj : Function.Injective
      (TauCeti.ContinuousCohomology.res U.toSubgroup
        (TauCeti.trivialFp ℓ (AbsoluteGaloisGroup F)) q).hom :=
    TauCeti.ContinuousCohomology.res_injective_of_not_dvd_index Fact.out
      (TauCeti.isAddPGroup_trivialFp_V ℓ (AbsoluteGaloisGroup F)) U hU_ndvd q
  have hres_sub : Subsingleton (continuousCohomology q
      (TopRep.res U.toSubgroup.subtype (TauCeti.trivialFp ℓ (AbsoluteGaloisGroup F)))) := by
    rw [TauCeti.res_trivialFp_hom]
    exact hU_sub
  exact hinj.subsingleton

/-- **Cyclotomic descent to arbitrary-weight mod-$\ell$ Tate twists without assuming
$\zeta_\ell \in F$**: if $K_d^{\mathrm{M}}(F(\zeta_\ell))/\ell = 0$, then
$H_{\mathrm{cont}}^q(G_F, \mu_\ell^{\otimes j}) = 0$ for all $q \ge d$ and every weight $j$. -/
@[megatheorem_corollary]
theorem subsingleton_tateTwist_cohom_of_milnorKGroupMod_adjoin_primitiveRoot
    {ℓ d q : ℕ} [Fact ℓ.Prime] (hℓ : IsUnit (ℓ : F)) {ζ : SeparableClosure F}
    (hζ : IsPrimitiveRoot ζ ℓ) (hdq : d ≤ q)
    [Subsingleton
      (MilnorKGroupMod (IntermediateField.adjoin F ({ζ} : Set (SeparableClosure F))) d ℓ)]
    (j : ℕ) :
    Subsingleton (continuousCohomology q (tateTwistRep F ℓ j)) := by
  let L := IntermediateField.adjoin F ({ζ} : Set (SeparableClosure F))
  have : FiniteDimensional F L := finiteDimensional_adjoin_primitiveRoot Fact.out hζ
  let ζL : L := ⟨ζ, IntermediateField.subset_adjoin F ({ζ} : Set (SeparableClosure F)) rfl⟩
  have hζL : IsPrimitiveRoot ζL ℓ :=
    ⟨Subtype.ext hζ.pow_eq_one, fun l hl ↦ hζ.dvd_of_pow_eq_one l (congrArg Subtype.val hl)⟩
  have hℓL : IsUnit (ℓ : L) := by
    have h := hℓ.map (algebraMap F L)
    rwa [map_natCast] at h
  have : Subsingleton (TauCeti.cohomFp ℓ (AbsoluteGaloisGroup L) q) :=
    subsingleton_cohomFp_of_subsingleton_milnorKGroupMod_of_primitiveRoot hℓL hζL hdq
  let U := TauCeti.galoisSubgroup F L L.val
  have hU_sub : Subsingleton (TauCeti.cohomFp ℓ U.toSubgroup q) :=
    (TauCeti.cohomFpLinearEquiv ℓ
      (TauCeti.galoisSubgroupEquiv F L L.val) q).symm.toEquiv.subsingleton
  have hU_ndvd : ¬ ℓ ∣ U.toSubgroup.index := by
    rw [TauCeti.galoisSubgroup_index]
    exact ((Nat.Prime.coprime_iff_not_dvd Fact.out).mp
      (coprime_finrank_adjoin_primitiveRoot Fact.out hℓ hζ).symm)
  have hinj : Function.Injective
      (TauCeti.ContinuousCohomology.res U.toSubgroup (tateTwistRep F ℓ j) q).hom :=
    TauCeti.ContinuousCohomology.res_injective_of_not_dvd_index Fact.out
      (fun x ↦ ⟨1, by rw [pow_one]; exact nsmul_tateTwist_eq_zero F ℓ j x⟩) U hU_ndvd q
  -- `U` fixes `ζ ∈ L`, hence fixes all `ℓ`-th roots of unity and acts trivially on
  -- `TateTwist F ℓ j`.
  have : NeZero ℓ := ⟨(Fact.out : ℓ.Prime).ne_zero⟩
  have hU_triv : ∀ (u : U.toSubgroup) (x : TateTwist F ℓ j),
      (u : AbsoluteGaloisGroup F) • x = x := by
    have hζu := hζ.isUnit_unit (NeZero.ne ℓ)
    have hK (u : U.toSubgroup) (w : TauCeti.KummerCoeff F ℓ) :
        (u : AbsoluteGaloisGroup F) • w = w := by
      obtain ⟨i, -, hi⟩ := hζu.eq_pow_of_mem_rootsOfUnity w.toMul.2
      have hfix : (u : AbsoluteGaloisGroup F) ζ = ζ :=
        (TauCeti.mem_galoisSubgroup_iff F L L.val).mp u.2 ζL
      apply Additive.toMul.injective
      apply Subtype.ext
      apply Units.ext
      change ((u : AbsoluteGaloisGroup F)
          ((w.toMul : (SeparableClosure F)ˣ) : SeparableClosure F)) =
        ((w.toMul : (SeparableClosure F)ˣ) : SeparableClosure F)
      have hw : ((w.toMul : (SeparableClosure F)ˣ) : SeparableClosure F) = ζ ^ i := by
        rw [← hi, Units.val_pow_eq_pow_val, IsUnit.unit_spec]
      rw [hw, map_pow, hfix]
    intro u x
    induction x using PiTensorProduct.induction_on with
    | smul_tprod r f =>
      rw [smul_comm, tateTwist_smul_tprod]
      congr 2
      funext i
      exact hK u (f i)
    | add a b ha hb => rw [smul_add, ha, hb]
  let A : Type u := ULift.{u} (ZMod ℓ)
  let : DistribMulAction U.toSubgroup A :=
    { smul := fun _ x ↦ x
      one_smul := fun _ ↦ rfl
      mul_smul := fun _ _ _ ↦ rfl
      smul_zero := fun _ ↦ rfl
      smul_add := fun _ _ _ ↦ rfl }
  have : SMulCommClass U.toSubgroup ℤ A := ⟨fun _ _ _ ↦ rfl⟩
  have : ContinuousSMul U.toSubgroup A := ⟨continuous_snd⟩
  have hZMod_sub : Subsingleton (continuousCohomology q
      (TauCeti.ofDiscreteModule ℤ U.toSubgroup A)) :=
    (TauCeti.subsingleton_continuousCohomology_iff_subsingleton_cohomFp_of_natCard_eq
      A (by rw [Nat.card_ulift, Nat.card_zmod]) (fun _ _ ↦ rfl) q).mpr hU_sub
  let e : TateTwist F ℓ j ≃ₗ[ℤ] A :=
    ((tateTwistLinearEquivZMod (F := F) hℓ j).toAddEquiv.trans
      (AddEquiv.ulift (α := ZMod ℓ)).symm).toIntLinearEquiv
  let eIso : TopRep.res U.toSubgroup.subtype (tateTwistRep F ℓ j) ≅
      TauCeti.ofDiscreteModule ℤ U.toSubgroup A :=
    { hom := TopRep.ofHom
        { toContinuousLinearMap := ⟨e.toLinearMap, continuous_of_discreteTopology⟩
          isIntertwining' := fun u ↦ by
            ext x
            exact congrArg (fun z ↦ (e z).down) (hU_triv u x) }
      inv := TopRep.ofHom
        { toContinuousLinearMap := ⟨e.symm.toLinearMap, continuous_of_discreteTopology⟩
          isIntertwining' := fun u ↦ by
            ext x
            exact (hU_triv u (e.symm x)).symm }
      hom_inv_id := by ext x; exact e.symm_apply_apply x
      inv_hom_id := by ext x; exact e.apply_symm_apply x }
  have : Subsingleton (continuousCohomology q
      (TopRep.res U.toSubgroup.subtype (tateTwistRep F ℓ j))) :=
    TauCeti.ContinuousCohomology.subsingleton_continuousCohomology_of_iso eIso q
  exact hinj.subsingleton

/-- **Cyclotomic descent to arbitrary prime-power and arbitrary-weight Tate twists**: if
$K_d^{\mathrm{M}}(F(\zeta_\ell))/\ell = 0$, then
$H_{\mathrm{cont}}^q(G_F, \mu_{\ell^r}^{\otimes j}) = 0$ for all $q \ge d$ and all $r, j$. -/
@[megatheorem_corollary]
theorem subsingleton_tateTwist_pow_cohom_of_milnorKGroupMod_adjoin_primitiveRoot
    {ℓ d q : ℕ} [Fact ℓ.Prime] (hℓ : IsUnit (ℓ : F)) {ζ : SeparableClosure F}
    (hζ : IsPrimitiveRoot ζ ℓ) (hdq : d ≤ q)
    [Subsingleton
      (MilnorKGroupMod (IntermediateField.adjoin F ({ζ} : Set (SeparableClosure F))) d ℓ)]
    (r j : ℕ) :
    Subsingleton (continuousCohomology q (tateTwistRep F (ℓ ^ r) j)) := by
  have : Subsingleton (continuousCohomology q (tateTwistRep F ℓ j)) :=
    subsingleton_tateTwist_cohom_of_milnorKGroupMod_adjoin_primitiveRoot hℓ hζ hdq j
  exact subsingleton_continuousCohomology_tateTwist_pow_of_subsingleton_prime hℓ r

/-- **Cohomological dimension kills higher mod-$\ell$ Milnor $K$-theory**: if
$\mathrm{cd}_\ell(G_F) \le d$ and $\ell \in F^\times$, then $K_q^{\mathrm{M}}(F)/\ell = 0$ for all
$q > d$. -/
@[megatheorem_corollary]
theorem subsingleton_milnorKGroupMod_of_cohomologicalDimensionAt_le
    {ℓ : ℕ} (hℓ : IsUnit (ℓ : F)) {d q : ℕ}
    (hcd : TauCeti.cohomologicalDimensionAt.{u} ℓ (AbsoluteGaloisGroup F) ≤ d) (hdq : d < q) :
    Subsingleton (MilnorKGroupMod F q ℓ) := by
  have hP : IsAddPGroup ℓ (TateTwist F ℓ q) :=
    fun x ↦ ⟨1, by rw [pow_one]; exact nsmul_tateTwist_eq_zero F ℓ q x⟩
  have hH : Subsingleton (continuousCohomology q (tateTwistRep F ℓ q)) :=
    TauCeti.cohomologicalDimensionLE_iff.mp
      ((TauCeti.cohomologicalDimensionAt_le_iff ℓ (AbsoluteGaloisGroup F) d).mp hcd)
      (TateTwist F ℓ q) hP q hdq
  exact (subsingleton_milnorKGroupMod_iff_subsingleton_continuousCohomology hℓ q).mpr hH

/-- **Sylow fixed-field Milnor $K$-theory criterion for $\mathrm{cd}_\ell(G_F) \le d$**: if $P$ is
a Sylow pro-$\ell$ subgroup of $G_F$ and $K_{d+1}^{\mathrm{M}}((F^{\mathrm{s}})^P)/\ell = 0$, then
$\mathrm{cd}_\ell(G_F) \le d$. -/
@[megatheorem_corollary]
theorem cohomologicalDimensionAt_le_of_subsingleton_milnorKGroupMod_fixedField
    {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : IsUnit (ℓ : F)) {P : Subgroup (AbsoluteGaloisGroup F)}
    (hP : TauCeti.IsProPSylow ℓ P) {d : ℕ}
    [Subsingleton (MilnorKGroupMod (IntermediateField.fixedField P) (d + 1) ℓ)] :
    TauCeti.cohomologicalDimensionAt.{u} ℓ (AbsoluteGaloisGroup F) ≤ d := by
  let E : IntermediateField F (SeparableClosure F) := IntermediateField.fixedField P
  have : NeZero ℓ := ⟨(Fact.out : ℓ.Prime).ne_zero⟩
  have : NeZero (ℓ : F) := ⟨hℓ.ne_zero⟩
  have : CompactSpace P := isCompact_iff_compactSpace.mp hP.isClosed.isCompact
  -- Every `ℓ`-th root of unity in `Fˢ` is fixed by the pro-`ℓ` subgroup `P`, hence lies in `E`.
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (SeparableClosure F) ℓ
  have hζ_mem : ζ ∈ E := by
    refine (IntermediateField.mem_fixedField_iff _ _).mpr fun g hg ↦ ?_
    let ζu : (SeparableClosure F)ˣ := (hζ.isUnit (NeZero.ne ℓ)).unit
    have hζu_mem : ζu ∈ rootsOfUnity ℓ (SeparableClosure F) := by
      rw [mem_rootsOfUnity]
      apply Units.ext
      rw [Units.val_pow_eq_pow_val, Units.val_one]
      exact hζ.pow_eq_one
    let x : TauCeti.KummerCoeff F ℓ := Additive.ofMul ⟨ζu, hζu_mem⟩
    have hfix := TauCeti.smul_kummerCoeff_eq_self_of_isProP hℓ hP.isProP ⟨g, hg⟩ x
    have hval := congrArg (fun w : TauCeti.KummerCoeff F ℓ ↦ ((w.toMul : (SeparableClosure F)ˣ) :
      SeparableClosure F)) hfix
    exact hval
  let ζE : E := ⟨ζ, hζ_mem⟩
  have hζE : IsPrimitiveRoot ζE ℓ :=
    ⟨Subtype.ext hζ.pow_eq_one, fun l hl ↦ hζ.dvd_of_pow_eq_one l (congrArg Subtype.val hl)⟩
  have hℓE : IsUnit (ℓ : E) := by
    have h := hℓ.map (algebraMap F E)
    rwa [map_natCast] at h
  have : Subsingleton (TauCeti.cohomFp ℓ (AbsoluteGaloisGroup E) (d + 1)) :=
    subsingleton_cohomFp_of_subsingleton_milnorKGroupMod_of_primitiveRoot hℓE hζE le_rfl
  -- Identify `AbsoluteGaloisGroup E ≃ₜ* P` via the closed-subgroup Galois correspondence.
  have hfixP : E.val.fieldRange.fixingSubgroup = P := by
    rw [IntermediateField.fieldRange_val]
    exact InfiniteGalois.fixingSubgroup_fixedField ⟨P, hP.isClosed⟩
  let eEP : AbsoluteGaloisGroup E ≃ₜ* P :=
    (TauCeti.absoluteGaloisGroupEquivFixingSubgroup F E E.val).trans
      { toMulEquiv := MulEquiv.subgroupCongr hfixP
        continuous_toFun := continuous_subtype_val.subtype_mk _
        continuous_invFun := continuous_subtype_val.subtype_mk _ }
  have hP_cohom : Subsingleton (TauCeti.cohomFp ℓ P (d + 1)) :=
    (TauCeti.cohomFpLinearEquiv ℓ eEP (d + 1)).symm.toEquiv.subsingleton
  rw [hP.cohomologicalDimensionAt_eq]
  exact (hP.isProP.cohomologicalDimensionAt_le_iff_subsingleton_cohomFp d).mpr hP_cohom

/-- **Finite-extension Milnor $K$-theory criterion for $\mathrm{cd}_\ell(G_F) \le d$**: if
$K_{d+1}^{\mathrm{M}}(L)/\ell = 0$ for every finite subextension $L/F$ of $F^{\mathrm{s}}$, then
$\mathrm{cd}_\ell(G_F) \le d$. -/
@[megatheorem_corollary]
theorem cohomologicalDimensionAt_le_of_forall_finite_milnorKGroupMod
    {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : IsUnit (ℓ : F)) {d : ℕ}
    (h : ∀ L : IntermediateField F (SeparableClosure F),
      FiniteDimensional F L → Subsingleton (MilnorKGroupMod L (d + 1) ℓ)) :
    TauCeti.cohomologicalDimensionAt.{u} ℓ (AbsoluteGaloisGroup F) ≤ d := by
  obtain ⟨P, hP⟩ := TauCeti.exists_isProPSylow ℓ (AbsoluteGaloisGroup F)
  have : Subsingleton (MilnorKGroupMod (IntermediateField.fixedField P) (d + 1) ℓ) :=
    subsingleton_milnorKGroupMod_of_forall_finiteDimensional h (IntermediateField.fixedField P)
  exact cohomologicalDimensionAt_le_of_subsingleton_milnorKGroupMod_fixedField hℓ hP

/-- **Exact Milnor $K$-theory characterization of Galois $\ell$-cohomological dimension**: for a
prime $\ell$ invertible in $F$ and $d \in \mathbb{N}$, $\mathrm{cd}_\ell(G_F) \le d$ holds if and
only if $K_{d+1}^{\mathrm{M}}(L)/\ell = 0$ for every finite intermediate field $L$ of
$F^{\mathrm{s}}/F$. -/
@[megatheorem_corollary]
theorem cohomologicalDimensionAt_le_iff_forall_finite_milnorKGroupMod
    {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : IsUnit (ℓ : F)) (d : ℕ) :
    TauCeti.cohomologicalDimensionAt.{u} ℓ (AbsoluteGaloisGroup F) ≤ d ↔
      ∀ L : IntermediateField F (SeparableClosure F),
        FiniteDimensional F L → Subsingleton (MilnorKGroupMod L (d + 1) ℓ) := by
  refine ⟨fun hcd L hL ↦ ?_,
    cohomologicalDimensionAt_le_of_forall_finite_milnorKGroupMod hℓ⟩
  have hℓL : IsUnit (ℓ : L) := by
    have h := hℓ.map (algebraMap F L)
    rwa [map_natCast] at h
  have hcdL : TauCeti.cohomologicalDimensionAt.{u} ℓ (AbsoluteGaloisGroup L) ≤ d := by
    rw [TauCeti.cohomologicalDimensionAt_congr (TauCeti.galoisSubgroupEquiv F L L.val)]
    exact (TauCeti.cohomologicalDimensionAt_le_of_isClosed
      (TauCeti.galoisSubgroup F L L.val).isClosed).trans hcd
  exact subsingleton_milnorKGroupMod_of_cohomologicalDimensionAt_le hℓL hcdL (Nat.lt_succ_self d)

end VanishingAndCohomologicalDimension

/-! ### Real & Separably Closed Norm Residue Specializations -/

section RealAndSepClosedSpecializations

private theorem isUnit_natCast_real_of_one_le {m : ℕ} (hm : 1 ≤ m) : IsUnit (m : ℝ) :=
  (Nat.cast_ne_zero.mpr (by omega)).isUnit

/-- **Odd-modulus vanishing over $\mathbb{R}$**: for odd $m$ and positive degree $n \ge 1$,
$H_{\mathrm{cont}}^n(G_{\mathbb{R}}, \mu_m^{\otimes n}) = 0$. -/
@[megatheorem_corollary]
theorem subsingleton_continuousCohomology_real_tateTwist_of_odd {m n : ℕ} (hm : Odd m)
    (hn : 1 ≤ n) :
    Subsingleton (continuousCohomology n (tateTwistRep ℝ m n)) := by
  have hm1 : 1 ≤ m := by obtain ⟨k, rfl⟩ := hm; omega
  have : Subsingleton (MilnorKGroupMod ℝ n m) := subsingleton_milnorKGroupMod_real_of_odd hm hn
  exact (subsingleton_milnorKGroupMod_iff_subsingleton_continuousCohomology
    (isUnit_natCast_real_of_one_le hm1) n).mp inferInstance

/-- **Even-modulus real norm residue isomorphism**: for even $m \ge 1$ and positive degree
$n \ge 1$, $H_{\mathrm{cont}}^n(G_{\mathbb{R}}, \mu_m^{\otimes n}) \simeq_+
\mathbb{Z}/2\mathbb{Z}$. -/
@[megatheorem_corollary]
noncomputable def continuousCohomologyRealTateTwistAddEquivZMod2 {m n : ℕ} (heven : Even m)
    (hm : 1 ≤ m) (hn : 1 ≤ n) :
    continuousCohomology n (tateTwistRep ℝ m n) ≃+ ZMod 2 :=
  (normResidueAddEquiv (F := ℝ) (isUnit_natCast_real_of_one_le hm) n).symm.trans
    (milnorKGroupModRealEvenAddEquivZMod2 heven hm hn)

/-- Under `continuousCohomologyRealTateTwistAddEquivZMod2`, the Galois symbol of a real Milnor
symbol $\{u_0, \dots, u_{n-1}\}$ maps to the sign product `MilnorKTheory.realSignProd n u`. -/
@[megatheorem_corollary]
theorem continuousCohomologyRealTateTwistAddEquivZMod2_galoisSymbolUnmod {m n : ℕ}
    (heven : Even m) (hm : 1 ≤ m) (hn : 1 ≤ n) (hunit : IsUnit (m : ℝ)) (u : Fin n → ℝˣ) :
    continuousCohomologyRealTateTwistAddEquivZMod2 heven hm hn
        (galoisSymbolUnmod ℝ m hunit n (symbol u)) =
      realSignProd n u := by
  have hunit_eq : hunit = isUnit_natCast_real_of_one_le hm := Subsingleton.elim _ _
  subst hunit_eq
  rw [continuousCohomologyRealTateTwistAddEquivZMod2, AddEquiv.trans_apply,
    ← galoisSymbol_mk ℝ m (isUnit_natCast_real_of_one_le hm) n (symbol u),
    ← normResidueAddEquiv_apply (isUnit_natCast_real_of_one_le hm) n,
    AddEquiv.symm_apply_apply, milnorKGroupModRealEvenAddEquivZMod2_mk_symbol]

/-- Under `continuousCohomologyRealTateTwistAddEquivZMod2`, the Galois symbol of
$\{-1, \dots, -1\}$ maps to the generator $1 \in \mathbb{Z}/2\mathbb{Z}$. -/
@[megatheorem_corollary]
theorem continuousCohomologyRealTateTwistAddEquivZMod2_galoisSymbolUnmod_neg_one {m n : ℕ}
    (heven : Even m) (hm : 1 ≤ m) (hn : 1 ≤ n) (hunit : IsUnit (m : ℝ)) :
    continuousCohomologyRealTateTwistAddEquivZMod2 heven hm hn
        (galoisSymbolUnmod ℝ m hunit n (symbol fun _ ↦ (-1 : ℝˣ))) = 1 := by
  rw [continuousCohomologyRealTateTwistAddEquivZMod2_galoisSymbolUnmod heven hm hn hunit,
    realSignProd_neg_one]

/-- **Nontriviality over $\mathbb{R}$ for even moduli**: for even $m \ge 1$ and $n \ge 1$,
$H_{\mathrm{cont}}^n(G_{\mathbb{R}}, \mu_m^{\otimes n})$ is nontrivial. -/
@[megatheorem_corollary]
theorem nontrivial_continuousCohomology_real_tateTwist_of_even {m n : ℕ} (heven : Even m)
    (hm : 1 ≤ m) (hn : 1 ≤ n) :
    Nontrivial (continuousCohomology n (tateTwistRep ℝ m n)) :=
  (continuousCohomologyRealTateTwistAddEquivZMod2 heven hm hn).toEquiv.nontrivial_congr.mpr
    inferInstance

/-- **Separably closed vanishing**: over a separably closed field $F$, for $m \in F^\times$ and
$n \ge 1$, $H_{\mathrm{cont}}^n(G_F, \mu_m^{\otimes n}) = 0$. -/
@[megatheorem_corollary]
theorem subsingleton_continuousCohomology_tateTwist_of_isSepClosed {F : Type u} [Field F]
    [IsSepClosed F] {m n : ℕ} (hm : IsUnit (m : F)) (hn : 1 ≤ n) :
    Subsingleton (continuousCohomology n (tateTwistRep F m n)) := by
  have : Subsingleton (MilnorKGroupMod F n m) :=
    subsingleton_milnorKGroupMod_of_isSepClosed hm hn
  exact (subsingleton_milnorKGroupMod_iff_subsingleton_continuousCohomology hm n).mp inferInstance

/-- Over $\mathbb{R}$, the quaternion subgroup equals the $2$-torsion Brauer subgroup. -/
@[megatheorem_corollary]
theorem brauerGroup_twoTorsion_real_eq_quaternionSubgroup :
    TauCeti.BrauerGroup.quaternionSubgroup ℝ = TauCeti.BrauerGroup.twoTorsion ℝ :=
  quaternionSubgroup_eq_twoTorsion

/-- **Real Brauer $2$-torsion isomorphism via Merkurjev's theorem**: canonical additive equivalence
$\mathrm{Additive}(\mathrm{Br}(\mathbb{R})[2]) \simeq_+ \mathbb{Z}/2\mathbb{Z}$. -/
@[megatheorem_corollary]
noncomputable def brauerTwoTorsionRealAddEquivZMod2 :
    Additive (TauCeti.BrauerGroup.twoTorsion ℝ) ≃+ ZMod 2 :=
  (merkurjevBrauerTwoTorsionAddEquiv (F := ℝ)).symm.trans
    (milnorKGroupModRealEvenAddEquivZMod2 even_two (by decide) (by decide))

private theorem toMilnorKGroupMod_two_symbol₂_real_of_pos_left {a : ℝˣ} (ha : 0 < (a : ℝ))
    (b : ℝˣ) : toMilnorKGroupMod ℝ 2 2 (symbol₂ a b) = 0 := by
  let s : ℝˣ := Units.mk0 (Real.sqrt (a : ℝ)) (Real.sqrt_pos.mpr ha).ne'
  have hs : s ^ 2 = a := Units.ext (by simp [s, Real.sq_sqrt ha.le])
  rw [← hs, symbol₂_pow_left, toMilnorKGroupMod_nsmul]

private theorem toMilnorKGroupMod_two_symbol₂_real_of_pos_right (a : ℝˣ) {b : ℝˣ}
    (hb : 0 < (b : ℝ)) : toMilnorKGroupMod ℝ 2 2 (symbol₂ a b) = 0 := by
  let s : ℝˣ := Units.mk0 (Real.sqrt (b : ℝ)) (Real.sqrt_pos.mpr hb).ne'
  have hs : s ^ 2 = b := Units.ext (by simp [s, Real.sq_sqrt hb.le])
  have hpow : symbol₂ a (s ^ 2) = 2 • symbol₂ a s := by
    rw [pow_two, symbol₂_mul_right, two_nsmul]
  rw [← hs, hpow, toMilnorKGroupMod_nsmul]

/-- Under `brauerTwoTorsionRealAddEquivZMod2`, the real quaternion class $[(a, b)]$ maps to
$\mathrm{sgn}(a) \cdot \mathrm{sgn}(b) \in \mathbb{Z}/2\mathbb{Z}$. -/
@[megatheorem_corollary]
theorem brauerTwoTorsionRealAddEquivZMod2_quaternionClass (a b : ℝˣ) :
    brauerTwoTorsionRealAddEquivZMod2
        (Additive.ofMul ⟨TauCeti.BrauerGroup.quaternionClass a b,
          TauCeti.BrauerGroup.mem_twoTorsion.2 (TauCeti.BrauerGroup.quaternionClass_sq a b)⟩) =
      realSignZMod2 a * realSignZMod2 b := by
  rw [brauerTwoTorsionRealAddEquivZMod2, AddEquiv.trans_apply,
    ← merkurjevBrauerTwoTorsionAddEquiv_symbol₂_eq_ofMul (F := ℝ) a b,
    AddEquiv.symm_apply_apply]
  rcases lt_or_gt_of_ne a.ne_zero with ha | ha
  · rcases lt_or_gt_of_ne b.ne_zero with hb | hb
    · have ha' : a = (-1 : ℝˣ) * (-a) := Units.ext (by simp)
      have hb' : b = (-1 : ℝˣ) * (-b) := Units.ext (by simp)
      have hposa : 0 < ((-a : ℝˣ) : ℝ) := neg_pos.mpr ha
      have hposb : 0 < ((-b : ℝˣ) : ℝ) := neg_pos.mpr hb
      have hsym : toMilnorKGroupMod ℝ 2 2 (symbol₂ a b) =
          toMilnorKGroupMod ℝ 2 2 (symbol fun _ : Fin 2 ↦ (-1 : ℝˣ)) := by
        rw [ha', hb', symbol₂_mul_left, map_add,
          toMilnorKGroupMod_two_symbol₂_real_of_pos_left hposa, add_zero,
          symbol₂_mul_right, map_add,
          toMilnorKGroupMod_two_symbol₂_real_of_pos_right _ hposb, add_zero, symbol_pair]
      rw [hsym, milnorKGroupModRealEvenAddEquivZMod2_mk_neg_one, realSignZMod2_of_neg ha,
        realSignZMod2_of_neg hb, mul_one]
    · rw [toMilnorKGroupMod_two_symbol₂_real_of_pos_right a hb, AddEquiv.map_zero,
        realSignZMod2_of_pos hb, mul_zero]
  · rw [toMilnorKGroupMod_two_symbol₂_real_of_pos_left ha b, AddEquiv.map_zero,
      realSignZMod2_of_pos ha, zero_mul]

/-- Under `brauerTwoTorsionRealAddEquivZMod2`, the Hamilton quaternion Brauer class $[(-1, -1)]$
maps to the unique nonzero element $1 \in \mathbb{Z}/2\mathbb{Z}$. -/
@[megatheorem_corollary]
theorem brauerTwoTorsionRealAddEquivZMod2_quaternionClass_neg_one :
    brauerTwoTorsionRealAddEquivZMod2
        (Additive.ofMul ⟨TauCeti.BrauerGroup.quaternionClass (-1 : ℝˣ) (-1 : ℝˣ),
          TauCeti.BrauerGroup.mem_twoTorsion.2
            (TauCeti.BrauerGroup.quaternionClass_sq (-1 : ℝˣ) (-1 : ℝˣ))⟩) = 1 := by
  rw [brauerTwoTorsionRealAddEquivZMod2_quaternionClass, realSignZMod2_neg_one, mul_one]

end RealAndSepClosedSpecializations

end PaperLib.MilnorKTheory
