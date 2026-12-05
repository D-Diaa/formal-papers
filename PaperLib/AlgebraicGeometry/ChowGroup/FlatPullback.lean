module

public import PaperLib.AlgebraicGeometry.AlgebraicCycle.FinitePushforward
public import PaperLib.AlgebraicGeometry.AlgebraicCycle.FlatPullback
public import PaperLib.AlgebraicGeometry.AlgebraicCycle.Localization
public import PaperLib.AlgebraicGeometry.ChowGroup.Cycles
public import PaperLib.AlgebraicGeometry.ChowGroup.OrderOfVanishing
public import PaperLib.AlgebraicGeometry.ChowGroup.RationalEquivalence
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.AlgebraicGeometry.Group.Affine
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
public import Mathlib.RingTheory.DualNumber
public import TauCeti.AlgebraicGeometry.Chow.Basic
public import TauCeti.AlgebraicGeometry.Chow.ClosedImmersion
public import TauCeti.AlgebraicGeometry.Morphisms.PureRelativeDimension

import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import TauCeti.AlgebraicGeometry.IdealSheaf.Affine
import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Dominant
import TauCeti.AlgebraicGeometry.Morphisms.Generalizing.Dimension
import TauCeti.AlgebraicGeometry.Scheme.GenericPoint
import TauCeti.AlgebraicGeometry.Scheme.LocalDimension
import TauCeti.AlgebraicGeometry.Scheme.LocalSpectrum
import TauCeti.AlgebraicGeometry.Scheme.StalkSpecializes
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Order
import TauCeti.RingTheory.Flat.NonZeroDivisors
import TauCeti.RingTheory.Length
import TauCeti.RingTheory.OrderOfVanishing

/-!
# Flat Pullback on Chow Groups and Finite Flat Push-Pull

Flat pullback `f^* : CH_m(Y) →ₗ[ℤ] CH_{m+d}(X)` and its rationalization
`f^*_ℚ : CH_m(Y)_ℚ →ₗ[ℚ] CH_{m+d}(X)_ℚ` for flat morphisms `f : X ⟶ Y` of pure relative
dimension `d` between schemes locally of finite type over a field `k` (Fulton, *Intersection
Theory*, §1.7, Lemma 1.7.1, Theorem 1.7; Stacks Project, Tag `02R6`).

## Main declarations

- `AlgebraicGeometry.Chow.chowGroupCongr`, `rationalChowGroupCongr`,
  `mem_pointsOfDimension_of_coheight_eq_zero_of_flat`: reindexing equivalences and flat dimension
  shift for codimension-zero points.
- `AlgebraicGeometry.Chow.flatPullback_div_mem_ratEquiv`, `cyclesFlatPullback_mem_ratEquiv`:
  preservation of principal cycles and rational equivalence under flat pullback.
- `AlgebraicGeometry.Chow.flatPullback`, `rationalFlatPullback`, `flatPullback_id`,
  `flatPullback_comp`, `flatPullback_eq_openPullback`, `flatPullback_fundamentalCycleOfDim`,
  `flatPullback_subschemeCycleOfDim`, `flatPullback_subschemeChowClass`,
  `flatPullback_closedSubschemeClass_subschemeι`, `flatPullback_fundamentalClass_of_isIntegral`,
  `flatPullback_fundamentalClass_of_isThickening`, `rationalFlatPullback_id`,
  `rationalFlatPullback_comp`, `rationalFlatPullback_eq_rationalOpenPullback`: functoriality,
  open-restriction agreement, and fundamental/closed-subscheme compatibility.
- `AlgebraicGeometry.Chow.finitePushforwardLinear`, `rationalFinitePushforward`,
  `finitePushforward_flatPullback_eq_smul`,
  `rationalFinitePushforward_rationalFlatPullback_eq_smul`,
  `rationalFlatPullback_injective_of_isFinite`: finite flat push-pull and rational injectivity.
- `AlgebraicGeometry.Chow.flatPullback_specDualNumberProj_witness`, `specPolynomialProj`,
  `flat_specPolynomialProj`, `pureRelativeDimension_specPolynomialProj`,
  `flatPullback_specPolynomialProj_equiv`: ramified and positive-relative-dimension witnesses.
-/

public section

open AlgebraicGeometry CategoryTheory Limits Order Topology TopologicalSpace
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow
open PaperLib.AlgebraicGeometry.HigherChow
open scoped TensorProduct Polynomial

universe u

namespace AlgebraicGeometry.Chow

/-! ### 1. Reindexing equivalences and flat codimension-zero dimension shift -/

section Congr
variable {X : Scheme.{u}} [IsLocallyNoetherian X]

/-- Reindexing equivalence `CH_m(X) ≃ₗ[ℤ] CH_n(X)` induced by `m = n`. -/
def chowGroupCongr {m n : ℤ} (h : m = n) : ChowGroup X m ≃ₗ[ℤ] ChowGroup X n := by
  subst h; exact LinearEquiv.refl ℤ _

@[simp] theorem chowGroupCongr_rfl {m : ℤ} :
    chowGroupCongr (X := X) (rfl : m = m) = LinearEquiv.refl ℤ _ := by rfl

@[simp, grind =] theorem chowGroupCongr_cycleClass {m n : ℤ} (h : m = n)
    (α : cyclesOfDimension X m) :
    chowGroupCongr h (cycleClass α) = cycleClass (cyclesOfDimensionCongr h α) := by
  subst h; simp only [chowGroupCongr_rfl, LinearEquiv.refl_apply]
  exact congrArg cycleClass (Subtype.ext (coe_cyclesOfDimensionCongr rfl α).symm)

@[simp] theorem chowGroupCongr_symm {m n : ℤ} (h : m = n) :
    (chowGroupCongr (X := X) h).symm = chowGroupCongr h.symm := by subst h; rfl

theorem chowGroupCongr_trans {m n p : ℤ} (h₁ : m = n) (h₂ : n = p) :
    (chowGroupCongr (X := X) h₁).trans (chowGroupCongr h₂) = chowGroupCongr (h₁.trans h₂) := by
  subst h₁; subst h₂; rfl

/-- Reindexing equivalence `CH_m(X)_ℚ ≃ₗ[ℚ] CH_n(X)_ℚ` induced by `m = n`. -/
noncomputable def rationalChowGroupCongr {m n : ℤ} (h : m = n) :
    rationalChowGroup X m ≃ₗ[ℚ] rationalChowGroup X n := by
  subst h; exact LinearEquiv.refl ℚ _

@[simp] theorem rationalChowGroupCongr_rfl {m : ℤ} :
    rationalChowGroupCongr (X := X) (rfl : m = m) = LinearEquiv.refl ℚ _ := by rfl

@[simp, grind =] theorem rationalChowGroupCongr_tmul {m n : ℤ} (h : m = n) (q : ℚ)
    (c : ChowGroup X m) :
    rationalChowGroupCongr h (q ⊗ₜ[ℤ] c) = q ⊗ₜ[ℤ] chowGroupCongr h c := by subst h; rfl

@[simp] theorem rationalChowGroupCongr_symm {m n : ℤ} (h : m = n) :
    (rationalChowGroupCongr (X := X) h).symm = rationalChowGroupCongr h.symm := by subst h; rfl

theorem rationalChowGroupCongr_trans {m n p : ℤ} (h₁ : m = n) (h₂ : n = p) :
    (rationalChowGroupCongr (X := X) h₁).trans (rationalChowGroupCongr h₂) =
      rationalChowGroupCongr (h₁.trans h₂) := by subst h₁; subst h₂; rfl
end Congr

/-- Along a flat morphism `f : X ⟶ Y` of pure relative dimension `d` over `Spec k`, every
codimension-zero point `x` lying over a point of dimension `m` has dimension `m + d`. -/
theorem mem_pointsOfDimension_of_coheight_eq_zero_of_flat (k : Type u) [Field k]
    {X Y : Scheme.{u}} [Scheme.Over X (Spec (.of k))] [Scheme.Over Y (Spec (.of k))]
    [LocallyOfFiniteType (X ↘ Spec (.of k))] [LocallyOfFiniteType (Y ↘ Spec (.of k))]
    (d : ℕ) (f : X ⟶ Y) [Scheme.Hom.IsOver f (Spec (.of k))] [Flat f]
    [PureRelativeDimension d f] {m : ℤ} {x : X} (hx : coheight x = 0)
    (hfx : f x ∈ pointsOfDimension Y m) : x ∈ pointsOfDimension X (m + d) := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
  refine mem_cyclesOfDimension_iff.mp (flatPullback_mem_cyclesOfDimension k d f
    (AlgebraicCycle.primeCycle_mem_cyclesOfDimension_iff.mpr hfx)) ?_
  rw [Function.mem_support, AlgebraicCycle.flatPullback_apply,
    AlgebraicCycle.primeCycle_apply_self, nsmul_eq_mul, mul_one, ne_eq, Nat.cast_eq_zero,
    f.fiberMultiplicity_eq_zero_iff, not_not]
  exact ((f.coheight_eq_zero_iff_of_flat x).mp hx).2

/-! ### 2. Flat pullback of principal cycles and rational equivalence (Stacks 02R6) -/

section PrincipalPullback

private lemma ord_pow_units {V : Scheme.{u}} [IsIntegral V] [IsLocallyNoetherian V]
    (u : V.functionFieldˣ) (n : ℕ) (v : V) :
    V.ord ((u ^ n : V.functionFieldˣ) : V.functionField) v =
      (n : ℤ) * V.ord (u : V.functionField) v := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Units.val_mul, V.ord_mul (Units.ne_zero _) (Units.ne_zero _), ih]; push_cast; ring

/-- Along a flat morphism `g : P ⟶ W` to an integral scheme `W`, the closure of any
codimension-zero point `z ∈ P` maps dominantly to `W`. -/
theorem isDominant_vanishingIdeal_comp_of_flat {P W : Scheme.{u}} [IsIntegral W]
    (g : P ⟶ W) [Flat g] {z : P} (hz : coheight z = 0) :
    IsDominant ((Scheme.IdealSheafData.vanishingIdeal
      ⟨closure {z}, isClosed_closure⟩).subschemeι ≫ g) :=
  isDominant_iff_genericPoint_eq.mpr <| by
    rw [Scheme.Hom.comp_apply,
      Scheme.IdealSheafData.subschemeι_genericPoint_vanishingIdeal_closure_singleton]
    exact TauCeti.AlgebraicGeometry.Scheme.eq_genericPoint_of_isMax
      (coheight_eq_zero.mp ((g.coheight_eq_zero_iff_of_flat z).mp hz).1)

/-- On a locally Noetherian scheme `P`, the family of reduced irreducible components
`V(I(closure {z}))` indexed by codimension-zero points `z ∈ P` is locally finite. -/
theorem locallyFinite_range_vanishingIdeal_coheight_eq_zero
    (P : Scheme.{u}) [IsLocallyNoetherian P] :
    LocallyFinite fun z : {z : P // coheight z = 0} ↦
      Set.range (Scheme.IdealSheafData.vanishingIdeal
        ⟨closure {z.1}, isClosed_closure⟩).subschemeι := by
  intro x; obtain ⟨t, ht, hfin⟩ := P.exists_mem_nhds_finite_inter_coheight_eq_zero x
  refine ⟨interior t, interior_mem_nhds.mpr ht,
    (hfin.preimage Subtype.val_injective.injOn).subset ?_⟩
  rintro z ⟨w, hw_range, hw_int⟩; dsimp only at hw_range
  rw [Scheme.IdealSheafData.range_subschemeι,
    Scheme.IdealSheafData.coe_support_vanishingIdeal, Closeds.coe_mk] at hw_range
  exact ⟨interior_subset ((specializes_iff_mem_closure.mpr hw_range).mem_open
    isOpen_interior hw_int), z.2⟩

private lemma coheight_eq_zero_of_closure_mem_irreducibleComponents {P : Scheme.{u}} {ξ : P}
    (hξ : closure ({ξ} : Set P) ∈ irreducibleComponents P) : coheight ξ = 0 :=
  coheight_eq_zero.mpr fun _ hξη ↦ Scheme.le_iff_specializes.mpr
    (specializes_iff_closure_subset.mpr (hξ.2 isIrreducible_singleton.closure
      (specializes_iff_closure_subset.mp (Scheme.le_iff_specializes.mp hξη))))

private noncomputable def minimalPrimesStalkEquiv {P : Scheme.{u}} (x : P) :
    {z : P // coheight z = 0 ∧ z ⤳ x} ≃
      {p : Ideal (P.presheaf.stalk x) | p ∈ minimalPrimes (P.presheaf.stalk x)} :=
  let toFun : {z : P // coheight z = 0 ∧ z ⤳ x} →
      {p : Ideal (P.presheaf.stalk x) | p ∈ minimalPrimes (P.presheaf.stalk x)} := fun z ↦
    let p := (IsLocalRing.maximalIdeal (P.presheaf.stalk z.1)).comap
      (P.presheaf.stalkSpecializes z.2.2).hom
    ⟨p, by
      let _ := (P.presheaf.stalkSpecializes z.2.2).hom.toAlgebra
      have : IsLocalization.AtPrime (P.presheaf.stalk z.1) p :=
        TauCeti.AlgebraicGeometry.Scheme.isLocalization_stalkSpecializes z.2.2
      have hdim := IsLocalization.AtPrime.ringKrullDim_eq_height p (P.presheaf.stalk z.1)
      rw [ringKrullDim_stalk_eq_coheight, z.2.1] at hdim
      exact Ideal.height_eq_zero_iff.mp (by exact_mod_cast hdim.symm : p.height = 0)⟩
  let invFun : {p : Ideal (P.presheaf.stalk x) | p ∈ minimalPrimes (P.presheaf.stalk x)} →
      {z : P // coheight z = 0 ∧ z ⤳ x} := fun p ↦
    let q : Spec (P.presheaf.stalk x) := ⟨p.1, p.2.1.1⟩
    ⟨P.fromSpecStalk x q, by
        have : p.1.IsPrime := p.2.1.1
        have hdim := Scheme.height_eq_ringKrullDim_fromSpecStalk P x q
        rw [Ideal.height_eq_zero_iff.mpr p.2, ringKrullDim_stalk_eq_coheight] at hdim
        exact_mod_cast hdim.symm,
      by simpa only [Scheme.fromSpecStalk_closedPoint] using
        (IsLocalRing.specializes_closedPoint q).map (P.fromSpecStalk x).continuous⟩
  { toFun, invFun
    left_inv := fun z ↦ Subtype.ext <| by
      let q : Spec (P.presheaf.stalk x) := ⟨(toFun z).1, (toFun z).2.1.1⟩
      let cz : Spec (P.presheaf.stalk z.1) := IsLocalRing.closedPoint (P.presheaf.stalk z.1)
      have hq : Spec.map (P.presheaf.stalkSpecializes z.2.2) cz = q := PrimeSpectrum.ext rfl
      change P.fromSpecStalk x q = z.1
      rw [← hq, ← Scheme.Hom.comp_apply, Scheme.SpecMap_stalkSpecializes_fromSpecStalk,
        Scheme.fromSpecStalk_closedPoint]
    right_inv := fun p ↦ Subtype.ext <| by
      let q : Spec (P.presheaf.stalk x) := ⟨p.1, p.2.1.1⟩
      let cz : Spec (P.presheaf.stalk (invFun p).1) :=
        IsLocalRing.closedPoint (P.presheaf.stalk (invFun p).1)
      have hpt : P.fromSpecStalk x (Spec.map (P.presheaf.stalkSpecializes (invFun p).2.2) cz) =
          P.fromSpecStalk x q := by
        rw [← Scheme.Hom.comp_apply, Scheme.SpecMap_stalkSpecializes_fromSpecStalk,
          Scheme.fromSpecStalk_closedPoint]
      exact congrArg PrimeSpectrum.asIdeal ((P.fromSpecStalk x).isEmbedding.injective hpt) }

private lemma functionFieldMap_algebraMap_stalk_comp {Z P W : Scheme.{u}}
    [IsIntegral Z] [IsIntegral W] (ι : Z ⟶ P) (g : P ⟶ W) [IsDominant (ι ≫ g)]
    (x' : Z) (a : W.presheaf.stalk (g (ι x'))) :
    (ι ≫ g).functionFieldMap.hom (algebraMap (W.presheaf.stalk (g (ι x'))) W.functionField a) =
      algebraMap (Z.presheaf.stalk x') Z.functionField ((ι.stalkMap x') ((g.stalkMap (ι x')) a)) :=
  ((ι ≫ g).functionFieldMap_algebraMap_stalk x' a).trans (by rw [Scheme.Hom.stalkMap_comp]; rfl)

private lemma ord_vanishingIdeal_eq_ord_quotient {P W : Scheme.{u}}
    [IsLocallyNoetherian P] [IsIntegral W] (g : P ⟶ W) {x z : P}
    (hdom : IsDominant ((Scheme.IdealSheafData.vanishingIdeal
      ⟨closure {z}, isClosed_closure⟩).subschemeι ≫ g)) (hzx : z ⤳ x)
    (x' : (Scheme.IdealSheafData.vanishingIdeal ⟨closure {z}, isClosed_closure⟩).subscheme)
    (hx' : (Scheme.IdealSheafData.vanishingIdeal
      ⟨closure {z}, isClosed_closure⟩).subschemeι x' = x)
    (hx'1 : coheight x' = 1) (a : W.presheaf.stalk (g x)) :
    let Z := (Scheme.IdealSheafData.vanishingIdeal ⟨closure {z}, isClosed_closure⟩).subscheme
    let ι : Z ⟶ P := (Scheme.IdealSheafData.vanishingIdeal
      ⟨closure {z}, isClosed_closure⟩).subschemeι
    have : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian ι
    let p := (IsLocalRing.maximalIdeal (P.presheaf.stalk z)).comap
      (P.presheaf.stalkSpecializes hzx).hom
    Z.ord ((ι ≫ g).functionFieldMap.hom
        (algebraMap (W.presheaf.stalk (g x)) W.functionField a)) x' =
      ((Ring.ord (P.presheaf.stalk x ⧸ p)
        (Ideal.Quotient.mk p ((g.stalkMap x) a))).toNat : ℤ) := by
  subst hx'; intro Z ι _ p
  rw [functionFieldMap_algebraMap_stalk_comp ι g x' a,
    TauCeti.AlgebraicGeometry.Scheme.ord_algebraMap_stalk hx'1]
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    P.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (ι x')) isOpen_univ
  have hker : RingHom.ker (ι.stalkMap x').hom = p := by
    have h1 := Scheme.Hom.ker_stalkMap_of_isClosedImmersion_cycles ι hU x' hxU
    rw [Scheme.IdealSheafData.ker_subschemeι] at h1
    exact h1.trans (Scheme.IdealSheafData.map_ideal_vanishingIdeal_closure_singleton_of_specializes
      (U := ⟨U, hU⟩) hxU hzx)
  let eQ : (P.presheaf.stalk (ι x') ⧸ p) ≃+* Z.presheaf.stalk x' :=
    (Ideal.quotEquivOfEq hker.symm).trans
      (RingHom.quotientKerEquivOfSurjective (f := (ι.stalkMap x').hom) (ι.stalkMap_surjective x'))
  have heQ : eQ (Ideal.Quotient.mk p ((g.stalkMap (ι x')) a)) =
      (ι.stalkMap x') ((g.stalkMap (ι x')) a) := rfl
  rw [← heQ, TauCeti.Ring.ord_ringEquiv eQ]

private lemma geometricMultiplicity_eq_length_localizationAtPrime {P : Scheme.{u}}
    {x z : P} (hz0 : coheight z = 0) (hzx : z ⤳ x) :
    let p := (IsLocalRing.maximalIdeal (P.presheaf.stalk z)).comap
      (P.presheaf.stalkSpecializes hzx).hom
    P.geometricMultiplicity z =
      (Module.length (Localization.AtPrime p) (Localization.AtPrime p)).toNat := by
  intro p; rw [Scheme.geometricMultiplicity_of_coheight_eq_zero hz0]
  let _ := (P.presheaf.stalkSpecializes hzx).hom.toAlgebra
  have : IsLocalization.AtPrime (P.presheaf.stalk z) p :=
    TauCeti.AlgebraicGeometry.Scheme.isLocalization_stalkSpecializes hzx
  let e : Localization.AtPrime p ≃+* P.presheaf.stalk z :=
    (IsLocalization.algEquiv p.primeCompl (Localization.AtPrime p) (P.presheaf.stalk z)).toRingEquiv
  have : RingHomSurjective (e : Localization.AtPrime p →+* P.presheaf.stalk z) := ⟨e.surjective⟩
  have := RingHomInvPair.of_ringEquiv e
  have := RingHomInvPair.symm (e : Localization.AtPrime p →+* P.presheaf.stalk z) e.symm
  rw [LinearMap.length_eq_of_bijective e.toSemilinearEquiv.toLinearMap
    e.toSemilinearEquiv.bijective]

section IntegralTarget

variable (k : Type u) [Field k] {P W : Scheme.{u}} [IsIntegral W]
  [IsLocallyNoetherian P] [IsLocallyNoetherian W]
  [Scheme.Over P (Spec (.of k))] [Scheme.Over W (Spec (.of k))]
  [LocallyOfFiniteType (P ↘ Spec (.of k))] [LocallyOfFiniteType (W ↘ Spec (.of k))]
  (d : ℕ) (g : P ⟶ W) [Scheme.Hom.IsOver g (Spec (.of k))] [Flat g] [PureRelativeDimension d g]
  {m : ℤ} (hW : genericPoint W ∈ pointsOfDimension W (m + 1))

omit [IsLocallyNoetherian P] [IsLocallyNoetherian W] in
include k d g hW in
private lemma coheight_vanishingIdeal_eq_coheight_of_flat {z : P} (hz : coheight z = 0)
    (x' : (Scheme.IdealSheafData.vanishingIdeal ⟨closure {z}, isClosed_closure⟩).subscheme) :
    coheight x' = coheight ((Scheme.IdealSheafData.vanishingIdeal
        ⟨closure {z}, isClosed_closure⟩).subschemeι x') := by
  obtain ⟨n, hn_ht, hn_eq⟩ := mem_pointsOfDimension.mp hW
  set ι := (Scheme.IdealSheafData.vanishingIdeal ⟨closure {z}, isClosed_closure⟩).subschemeι
  set x : P := ι x'
  have hht_zero : ∀ ξ : P, coheight ξ = 0 → height ξ = (n + d : ℕ) := fun ξ hξ0 ↦ by
    have hgξ : g ξ = genericPoint W := TauCeti.AlgebraicGeometry.Scheme.eq_genericPoint_of_isMax
      (coheight_eq_zero.mp ((g.coheight_eq_zero_iff_of_flat ξ).mp hξ0).1)
    obtain ⟨n', hn', hn'eq⟩ := mem_pointsOfDimension.mp
      (mem_pointsOfDimension_of_coheight_eq_zero_of_flat k d g hξ0 (hgξ ▸ hW))
    rw [hn', show n' = n + d by omega]
  have htr_zero : ∀ ξ : P, coheight ξ = 0 →
      (Algebra.trdeg k (P.residueField ξ)).toNat = n + d := fun ξ hξ0 ↦ by
    exact_mod_cast (height_eq_toNat_trdeg_residueField k ξ).symm.trans (hht_zero ξ hξ0)
  have hdimAt : TauCeti.topologicalKrullDimAt P x = ((n + d : ℕ) : WithBot ℕ∞) := by
    rw [topologicalKrullDimAt_eq_iSup_toNat_trdeg_residueField k x]
    refine le_antisymm (iSup_le fun ξ ↦ iSup_le fun hξC ↦ iSup_le fun _ ↦
      by rw [htr_zero ξ (coheight_eq_zero_of_closure_mem_irreducibleComponents hξC)]) ?_
    obtain ⟨C, hC, hxC⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible
      (X := P) {x} isIrreducible_singleton
    set ξ := hC.1.genericPoint
    have hξ_cl : closure ({ξ} : Set P) = C := hC.1.isGenericPoint_genericPoint_closure.trans
      (isClosed_of_mem_irreducibleComponents C hC).closure_eq
    have hξC : closure ({ξ} : Set P) ∈ irreducibleComponents P := hξ_cl.symm ▸ hC
    exact le_iSup₂_of_le ξ hξC (le_iSup_of_le
      (specializes_iff_mem_closure.mpr (hξ_cl.symm ▸ hxC (Set.mem_singleton x)))
      (by rw [htr_zero ξ (coheight_eq_zero_of_closure_mem_irreducibleComponents hξC)]))
  have hsumP : (coheight x : WithBot ℕ∞) + (height x : WithBot ℕ∞) =
      ((n + d : ℕ) : WithBot ℕ∞) := by
    have h := topologicalKrullDimAt_eq_ringKrullDim_stalk_add_toNat_trdeg_residueField k x
    rw [hdimAt, ringKrullDim_stalk_eq_coheight] at h
    rw [height_eq_toNat_trdeg_residueField k x]; exact_mod_cast h.symm
  let _ : Scheme.Over (Scheme.IdealSheafData.vanishingIdeal
      ⟨closure {z}, isClosed_closure⟩).subscheme (Spec (.of k)) := ⟨ι ≫ (P ↘ Spec (.of k))⟩
  have : LocallyOfFiniteType ((Scheme.IdealSheafData.vanishingIdeal
      ⟨closure {z}, isClosed_closure⟩).subscheme ↘ Spec (.of k)) :=
    inferInstanceAs (LocallyOfFiniteType (ι ≫ (P ↘ Spec (.of k))))
  have hdimZ : topologicalKrullDim (Scheme.IdealSheafData.vanishingIdeal
      ⟨closure {z}, isClosed_closure⟩).subscheme = ((n + d : ℕ) : WithBot ℕ∞) := by
    have h0 := coheight_add_height_eq_topologicalKrullDim k (genericPoint
      (Scheme.IdealSheafData.vanishingIdeal ⟨closure {z}, isClosed_closure⟩).subscheme)
    rw [coheight_eq_zero.mpr TauCeti.AlgebraicGeometry.Scheme.isMax_genericPoint, WithBot.coe_zero,
      zero_add, ← Scheme.Hom.height_apply_eq_height ι,
      Scheme.IdealSheafData.subschemeι_genericPoint_vanishingIdeal_closure_singleton,
      hht_zero z hz] at h0
    exact h0.symm
  have hsumZ := coheight_add_height_eq_topologicalKrullDim k x'
  rw [hdimZ, ← hsumP, Scheme.Hom.height_apply_eq_height ι] at hsumZ
  have hht_ne : height x' ≠ ⊤ := by
    rw [← Scheme.Hom.height_apply_eq_height ι, height_eq_toNat_trdeg_residueField k x]
    exact ENat.natCast_ne_top _
  exact WithTop.add_right_cancel hht_ne (by exact_mod_cast hsumZ)

omit [IsLocallyNoetherian W] in
include k d g hW in
/-- The rational-equivalence family on `P` realizing `g^* div_W(r)` as the locally finite sum
`∑_{coht z = 0} m_z · (ι_z)_* div_{Z_z}((g ∘ ι_z)^# r)` along the irreducible components of `P`. -/
public noncomputable abbrev flatPullbackDivFamily (r : W.functionFieldˣ) :
    RatEquivFamily P (m + d) where
  ι := {z : P // coheight z = 0}
  W z := (Scheme.IdealSheafData.vanishingIdeal ⟨closure {z.1}, isClosed_closure⟩).subscheme
  i z := (Scheme.IdealSheafData.vanishingIdeal ⟨closure {z.1}, isClosed_closure⟩).subschemeι
  genericPoint_mem z := by
    have hgz : g z.1 = genericPoint W := TauCeti.AlgebraicGeometry.Scheme.eq_genericPoint_of_isMax
      (coheight_eq_zero.mp ((g.coheight_eq_zero_iff_of_flat z.1).mp z.2).1)
    have hmem := mem_pointsOfDimension_of_coheight_eq_zero_of_flat k d g z.2 (hgz ▸ hW)
    rw [show (m + 1) + (d : ℤ) = (m + d) + 1 by omega] at hmem
    rw [mem_pointsOfDimension, ← Scheme.Hom.height_apply_eq_height
        (Scheme.IdealSheafData.vanishingIdeal ⟨closure {z.1}, isClosed_closure⟩).subschemeι,
      Scheme.IdealSheafData.subschemeι_genericPoint_vanishingIdeal_closure_singleton]
    exact mem_pointsOfDimension.mp hmem
  r z :=
    let ιz := (Scheme.IdealSheafData.vanishingIdeal ⟨closure {z.1}, isClosed_closure⟩).subschemeι
    have : IsDominant (ιz ≫ g) := isDominant_vanishingIdeal_comp_of_flat g z.2
    (Units.map (ιz ≫ g).functionFieldMap.hom.toMonoidHom r) ^ (P.geometricMultiplicity z.1)
  locallyFinite := locallyFinite_range_vanishingIdeal_coheight_eq_zero P

private lemma flatPullbackDivFamily_cycle_apply_of_algebraMap {x : P} (hx1 : coheight x = 1)
    (hgy1 : coheight (g x) = 1) (a : W.presheaf.stalk (g x)) (ha : a ≠ 0) :
    let au : W.functionFieldˣ := Units.mk0 (algebraMap (W.presheaf.stalk (g x)) W.functionField a)
      ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr ha)
    (flatPullbackDivFamily k d g hW au).cycle x =
      AlgebraicCycle.flatPullback g (TauCeti.AlgebraicGeometry.AlgebraicCycle.div au) x := by
  classical
  intro au
  let A := W.presheaf.stalk (g x); let B := P.presheaf.stalk x
  let _ : Algebra A B := (g.stalkMap x).hom.toAlgebra
  have : IsLocalHom (algebraMap A B) := g.toLRSHom.prop x
  have : Module.Flat A B := Flat.stalkMap g x
  have hdimB : Ring.KrullDimLE 1 B := krullDimLE_of_coheight_le hx1.le
  have hmax : Maximal (fun q : P ↦ g q = g x) x := by
    have hcod := g.coheight_eq_coheight_add_coheight_preimage (Flat.generalizingMap g) x
    rw [hx1, hgy1] at hcod
    have hfibMax : IsMax (⟨x, rfl⟩ : g ⁻¹' {g x}) := by simpa using hcod.symm
    exact ⟨rfl, fun q hq hxq ↦ hfibMax (show (⟨x, rfl⟩ : g ⁻¹' {g x}) ≤ ⟨q, hq⟩ from hxq)⟩
  have hLHS : AlgebraicCycle.flatPullback g (TauCeti.AlgebraicGeometry.AlgebraicCycle.div au) x =
      ((Module.length B (B ⧸ Ideal.span {(g.stalkMap x) a})).toNat : ℤ) := by
    rw [AlgebraicCycle.flatPullback_apply, TauCeti.AlgebraicGeometry.AlgebraicCycle.div_apply,
      Units.val_mk0, TauCeti.AlgebraicGeometry.Scheme.ord_algebraMap_stalk hgy1 a,
      g.fiberMultiplicity_of_maximal hmax, nsmul_eq_mul, ← Nat.cast_mul, mul_comm, ← ENat.toNat_mul]
    have hmap : (Ideal.span {a}).map (algebraMap A B) = Ideal.span {(g.stalkMap x) a} := by
      rw [Ideal.map_span, Set.image_singleton]; rfl
    rw [Ring.ord, ← hmap, g.fiberMaximalIdeal_def]
    exact congrArg (fun t : ℕ∞ ↦ (t.toNat : ℤ))
      (IsLocalRing.length_quotient_map_eq_mul_of_flat (A := A) (B := B) (Ideal.span {a})).symm
  have hb_nzd : (g.stalkMap x) a ∈ nonZeroDivisors B :=
    Module.Flat.algebraMap_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero ha)
  rw [hLHS, RatEquivFamily.cycle_apply,
    IsLocalRing.length_quotient_span_singleton_eq_sum_minimalPrimes (B := B) hb_nzd]
  let instFinMin : Fintype {p : Ideal B | p ∈ minimalPrimes B} :=
    (minimalPrimes.finite_of_isNoetherianRing B).fintype
  let e := minimalPrimesStalkEquiv x
  let instFinZ : Fintype {z : P // coheight z = 0 ∧ z ⤳ x} := Fintype.ofEquiv _ e.symm
  let emb : {z : P // coheight z = 0 ∧ z ⤳ x} → {z : P // coheight z = 0} := fun z ↦ ⟨z.1, z.2.1⟩
  have hsupp : (Function.support fun z : {z : P // coheight z = 0} ↦
      (flatPullbackDivFamily k d g hW au).component z x) ⊆ (Finset.univ.image emb) := by
    intro z hz; rw [Function.mem_support] at hz
    have hmem : x ∈ Set.range ((flatPullbackDivFamily k d g hW au).i z) := by
      by_contra hnot
      exact hz ((flatPullbackDivFamily k d g hW au).component_apply_eq_zero_of_notMem_range z hnot)
    rw [Scheme.IdealSheafData.range_subschemeι,
      Scheme.IdealSheafData.coe_support_vanishingIdeal, Closeds.coe_mk] at hmem
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr
      ⟨⟨z.1, z.2, specializes_iff_mem_closure.mpr hmem⟩, Finset.mem_univ _, rfl⟩)
  rw [finsum_eq_sum_of_support_subset _ hsupp,
    Finset.sum_image (g := emb) (fun _ _ _ _ h ↦
      Subtype.ext (congrArg (Subtype.val : {z : P // coheight z = 0} → P) h)),
    finsum_eq_sum_of_fintype, Nat.cast_sum, ← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun z _ ↦ ?_; rcases z with ⟨z0, hz0, hzx⟩
  set ιz := (Scheme.IdealSheafData.vanishingIdeal ⟨closure {z0}, isClosed_closure⟩).subschemeι
  obtain ⟨x', hx'⟩ : x ∈ Set.range ιz := by
    rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal,
      Closeds.coe_mk]
    exact specializes_iff_mem_closure.mp hzx
  have hx'1 : coheight x' = 1 :=
    (coheight_vanishingIdeal_eq_coheight_of_flat k d g hW hz0 x').trans (hx'.symm ▸ hx1)
  have hdom : IsDominant (ιz ≫ g) := isDominant_vanishingIdeal_comp_of_flat g hz0
  have hcomp : (flatPullbackDivFamily k d g hW au).component ⟨z0, hz0⟩ x =
      (P.geometricMultiplicity z0 : ℤ) *
        ((Scheme.IdealSheafData.vanishingIdeal ⟨closure {z0}, isClosed_closure⟩).subscheme).ord
          ((ιz ≫ g).functionFieldMap.hom (au : W.functionField)) x' := by
    rw [← hx', RatEquivFamily.component_apply, ord_pow_units, Units.coe_map]; rfl
  rw [hcomp, Units.val_mk0, ord_vanishingIdeal_eq_ord_quotient g hdom hzx x' hx' hx'1 a,
    geometricMultiplicity_eq_length_localizationAtPrime hz0 hzx]
  dsimp only [e, minimalPrimesStalkEquiv]; push_cast; rfl

/-- Pointwise and cycle-level identity `(flatPullbackDivFamily k d g hW r).cycle = g^* div_W(r)`. -/
theorem flatPullbackDivFamily_cycle_eq (r : W.functionFieldˣ) :
    (flatPullbackDivFamily k d g hW r).cycle =
      AlgebraicCycle.flatPullback g (TauCeti.AlgebraicGeometry.AlgebraicCycle.div r) := by
  ext x; by_cases hx1 : coheight x = 1
  · have hcod := g.coheight_eq_coheight_add_coheight_preimage (Flat.generalizingMap g) x
    rw [hx1] at hcod
    have hgy_le : coheight (g x) ≤ 1 := by rw [hcod]; exact le_self_add
    rcases (show coheight (g x) = 0 ∨ coheight (g x) = 1 by
      cases h : coheight (g x) with
      | top => rw [h] at hgy_le; exact absurd hgy_le (by decide)
      | coe n =>
        rw [h] at hgy_le
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by exact_mod_cast hgy_le : n ≤ 1) with
          rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl) with hgy0 | hgy1
    · rw [AlgebraicCycle.flatPullback_apply, TauCeti.AlgebraicGeometry.AlgebraicCycle.div_apply,
        W.ord_eq_zero_of_coheight_neq_one (by rw [hgy0]; decide), smul_zero,
        RatEquivFamily.cycle_apply]
      refine finsum_eq_zero_of_forall_eq_zero fun z ↦ ?_
      by_cases hx_range : x ∈ Set.range ((flatPullbackDivFamily k d g hW r).i z)
      · obtain ⟨x', hx'⟩ := hx_range
        rw [← hx', RatEquivFamily.component_apply, ord_pow_units]
        set ιz := (Scheme.IdealSheafData.vanishingIdeal
          ⟨closure {z.1}, isClosed_closure⟩).subschemeι
        have hgx_gen : g (ιz x') = genericPoint W :=
          TauCeti.AlgebraicGeometry.Scheme.eq_genericPoint_of_isMax
            (coheight_eq_zero.mp (hx'.symm ▸ hgy0))
        have hdom : IsDominant (ιz ≫ g) := isDominant_vanishingIdeal_comp_of_flat g z.2
        let eStalk := W.presheaf.stalkCongr (Inseparable.of_eq hgx_gen)
        let a : W.presheaf.stalk (g (ιz x')) := eStalk.inv (r : W.functionField)
        have ha_eq : algebraMap (W.presheaf.stalk (g (ιz x'))) W.functionField a = r := by
          have : eStalk.inv ≫ W.presheaf.stalkSpecializes (specializes_of_eq hgx_gen.symm) =
              𝟙 W.functionField := by
            rw [← W.presheaf.stalkCongr_hom (Inseparable.of_eq hgx_gen)]; exact Iso.inv_hom_id _
          exact congr($this (r : W.functionField))
        have hord0 : ((Scheme.IdealSheafData.vanishingIdeal
            ⟨closure {z.1}, isClosed_closure⟩).subscheme).ord
            ((ιz ≫ g).functionFieldMap.hom (r : W.functionField)) x' = 0 := by
          rw [← ha_eq, functionFieldMap_algebraMap_stalk_comp ιz g x' a,
            TauCeti.AlgebraicGeometry.Scheme.ord_algebraMap_stalk
              ((coheight_vanishingIdeal_eq_coheight_of_flat k d g hW z.2 x').trans
                (hx'.symm ▸ hx1)),
            Ring.ord_of_isUnit (((r.isUnit.map eStalk.inv.hom).map
              (g.stalkMap (ιz x')).hom).map (ιz.stalkMap x').hom),
            ENat.toNat_zero, Nat.cast_zero]
        rw [Units.coe_map]
        change (P.geometricMultiplicity z.1 : ℤ) *
          ((Scheme.IdealSheafData.vanishingIdeal ⟨closure {z.1}, isClosed_closure⟩).subscheme).ord
            ((ιz ≫ g).functionFieldMap.hom (r : W.functionField)) x' = 0
        rw [hord0, mul_zero]
      · exact (flatPullbackDivFamily k d g hW r).component_apply_eq_zero_of_notMem_range z hx_range
    · obtain ⟨a, b, hb, hr⟩ := IsFractionRing.div_surjective (A := W.presheaf.stalk (g x))
        (r : W.functionField)
      have ha : a ≠ 0 := fun h0 ↦ r.ne_zero (by rw [← hr, h0, map_zero, zero_div])
      have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
      let au : W.functionFieldˣ := Units.mk0 (algebraMap (W.presheaf.stalk (g x)) W.functionField a)
        ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr ha)
      let bu : W.functionFieldˣ := Units.mk0 (algebraMap (W.presheaf.stalk (g x)) W.functionField b)
        ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hb0)
      have hr_eq : r = au * bu⁻¹ := Units.ext (by
        rw [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0, Units.val_mk0,
          ← div_eq_mul_inv, hr])
      have hsub : (flatPullbackDivFamily k d g hW (au * bu⁻¹)).cycle x =
          (flatPullbackDivFamily k d g hW au).cycle x -
            (flatPullbackDivFamily k d g hW bu).cycle x := by
        rw [RatEquivFamily.cycle_apply, RatEquivFamily.cycle_apply, RatEquivFamily.cycle_apply,
          ← finsum_sub_distrib
            ((flatPullbackDivFamily k d g hW au).locallyFinite_support_component.point_finite x)
            ((flatPullbackDivFamily k d g hW bu).locallyFinite_support_component.point_finite x)]
        refine finsum_congr fun z ↦ ?_
        by_cases hx_range : x ∈ Set.range ((flatPullbackDivFamily k d g hW au).i z)
        · obtain ⟨x', hx'⟩ := hx_range
          rw [← hx', RatEquivFamily.component_apply, RatEquivFamily.component_apply,
            RatEquivFamily.component_apply, ord_pow_units, ord_pow_units, ord_pow_units]
          set Zz := (Scheme.IdealSheafData.vanishingIdeal
            ⟨closure {z.1}, isClosed_closure⟩).subscheme
          set ιz := (Scheme.IdealSheafData.vanishingIdeal
            ⟨closure {z.1}, isClosed_closure⟩).subschemeι
          have : IsDominant (ιz ≫ g) := isDominant_vanishingIdeal_comp_of_flat g z.2
          set φ := (ιz ≫ g).functionFieldMap.hom
          rw [Units.coe_map, Units.coe_map, Units.coe_map, Units.val_mul, Units.val_inv_eq_inv_val]
          change (P.geometricMultiplicity z.1 : ℤ) * Zz.ord (φ (↑au * (↑bu)⁻¹)) x' =
            (P.geometricMultiplicity z.1 : ℤ) * Zz.ord (φ ↑au) x' -
              (P.geometricMultiplicity z.1 : ℤ) * Zz.ord (φ ↑bu) x'
          rw [map_mul, map_inv₀,
            Scheme.ord_mul ((map_ne_zero_iff φ φ.injective).mpr au.ne_zero)
              (inv_ne_zero ((map_ne_zero_iff φ φ.injective).mpr bu.ne_zero)),
            Scheme.ord_inv]; ring
        · rw [(flatPullbackDivFamily k d g hW (au * bu⁻¹)).component_apply_eq_zero_of_notMem_range
              z hx_range,
            (flatPullbackDivFamily k d g hW au).component_apply_eq_zero_of_notMem_range z hx_range,
            (flatPullbackDivFamily k d g hW bu).component_apply_eq_zero_of_notMem_range z hx_range,
            sub_zero]
      rw [hr_eq, hsub, TauCeti.AlgebraicGeometry.AlgebraicCycle.div_mul,
        TauCeti.AlgebraicGeometry.AlgebraicCycle.div_inv, map_add, map_neg,
        Function.locallyFinsuppWithin.coe_add, Function.locallyFinsuppWithin.coe_neg,
        Pi.add_apply, Pi.neg_apply, ← sub_eq_add_neg,
        flatPullbackDivFamily_cycle_apply_of_algebraMap k d g hW hx1 hgy1 a ha,
        flatPullbackDivFamily_cycle_apply_of_algebraMap k d g hW hx1 hgy1 b hb0]
  · have hLHS : AlgebraicCycle.flatPullback g (TauCeti.AlgebraicGeometry.AlgebraicCycle.div r) x =
        0 := by
      rw [AlgebraicCycle.flatPullback_apply, TauCeti.AlgebraicGeometry.AlgebraicCycle.div_apply]
      by_cases hmax : Maximal (fun q : P ↦ g q = g x) x
      · have hfib0 : coheight (⟨x, rfl⟩ : g ⁻¹' {g x}) = 0 :=
          coheight_eq_zero.mpr fun q hq ↦ hmax.2 q.2 hq
        rw [W.ord_eq_zero_of_coheight_neq_one (fun hgy1 ↦ hx1 <| by
          rw [g.coheight_eq_coheight_add_coheight_preimage (Flat.generalizingMap g) x, hgy1, hfib0,
            add_zero]), smul_zero]
      · rw [g.fiberMultiplicity_of_not_maximal hmax, zero_smul]
    rw [hLHS, RatEquivFamily.cycle_apply]
    refine finsum_eq_zero_of_forall_eq_zero fun z ↦ ?_
    by_cases hx_range : x ∈ Set.range ((flatPullbackDivFamily k d g hW r).i z)
    · obtain ⟨x', hx'⟩ := hx_range; rw [← hx', RatEquivFamily.component_apply]
      exact Scheme.ord_eq_zero_of_coheight_neq_one
        (by rw [coheight_vanishingIdeal_eq_coheight_of_flat k d g hW z.2 x', hx']; exact hx1) _
    · exact (flatPullbackDivFamily k d g hW r).component_apply_eq_zero_of_notMem_range z hx_range

/-- **Flat pullback of principal cycles (Stacks Tag `02R6`, Fulton Lemma 1.7.1).** For an integral
scheme `W` of dimension `m + 1` locally of finite type over `Spec k`, a flat `k`-morphism
`g : P ⟶ W` of pure relative dimension `d`, and `r ∈ K(W)ˣ`, `g^* div(r) ∈ RatEquiv P (m + d)`. -/
theorem flatPullback_div_mem_ratEquiv (r : W.functionFieldˣ) :
    cyclesFlatPullback k d g (principalCycle k hW r) ∈ RatEquiv P (m + d) :=
  mem_ratEquiv_iff.mpr ⟨flatPullbackDivFamily k d g hW r, by
    rw [flatPullbackDivFamily_cycle_eq k d g hW r, coe_cyclesFlatPullback, coe_principalCycle]⟩

end IntegralTarget

/-- **Flat pullback preserves rational equivalence (Stacks Tag `02R6`, Fulton Theorem 1.7).** Along
a flat `k`-morphism `f : X ⟶ Y` of pure relative dimension `d` between schemes locally of finite
type over `Spec k`, `cyclesFlatPullback k d f` maps `RatEquiv Y m` into `RatEquiv X (m + d)`. -/
theorem cyclesFlatPullback_mem_ratEquiv (k : Type u) [Field k]
    {X Y : Scheme.{u}} [IsLocallyNoetherian X] [IsLocallyNoetherian Y]
    [Scheme.Over X (Spec (.of k))] [Scheme.Over Y (Spec (.of k))]
    [LocallyOfFiniteType (X ↘ Spec (.of k))] [LocallyOfFiniteType (Y ↘ Spec (.of k))]
    (d : ℕ) (f : X ⟶ Y) [Scheme.Hom.IsOver f (Spec (.of k))] [Flat f] [PureRelativeDimension d f]
    {m : ℤ} {α : cyclesOfDimension Y m} (hα : α ∈ RatEquiv Y m) :
    cyclesFlatPullback k d f α ∈ RatEquiv X (m + d) := by
  classical
  have : LocallyOfFiniteType (f ≫ (Y ↘ Spec (.of k))) := by rw [comp_over]; infer_instance
  have : LocallyOfFiniteType f := locallyOfFiniteType_of_comp f (Y ↘ Spec (.of k))
  obtain ⟨F, hF⟩ := mem_ratEquiv_iff.mp hα
  let P (j : F.ι) : Scheme.{u} := pullback (F.i j) f
  let g (j : F.ι) : P j ⟶ F.W j := pullback.fst (F.i j) f
  let i' (j : F.ι) : P j ⟶ X := pullback.snd (F.i j) f
  have _ (j : F.ι) : IsClosedImmersion (i' j) :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback (F.i j) f) (F.isClosedImmersion j)
  have _ (j : F.ι) : Flat (g j) :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback (F.i j) f).flip ‹_›
  have _ (j : F.ι) : PureRelativeDimension d (g j) := PureRelativeDimension.pullback_fst (F.i j) f
  have _ (j : F.ι) : IsLocallyNoetherian (P j) := LocallyOfFiniteType.isLocallyNoetherian (i' j)
  let _ (j : F.ι) : Scheme.Over (F.W j) (Spec (.of k)) := ⟨F.i j ≫ (Y ↘ Spec (.of k))⟩
  have _ (j : F.ι) : LocallyOfFiniteType ((F.W j) ↘ Spec (.of k)) :=
    inferInstanceAs (LocallyOfFiniteType (F.i j ≫ (Y ↘ Spec (.of k))))
  let _ (j : F.ι) : Scheme.Over (P j) (Spec (.of k)) := ⟨i' j ≫ (X ↘ Spec (.of k))⟩
  have _ (j : F.ι) : LocallyOfFiniteType ((P j) ↘ Spec (.of k)) :=
    inferInstanceAs (LocallyOfFiniteType (i' j ≫ (X ↘ Spec (.of k))))
  have _ (j : F.ι) : Scheme.Hom.IsOver (g j) (Spec (.of k)) := ⟨by
    change g j ≫ F.i j ≫ (Y ↘ Spec (.of k)) = i' j ≫ (X ↘ Spec (.of k))
    rw [← Category.assoc, pullback.condition, Category.assoc, comp_over]⟩
  let G (j : F.ι) : RatEquivFamily (P j) (m + d) :=
    flatPullbackDivFamily k d (g j) (F.genericPoint_mem j) (F.r j)
  let F' : RatEquivFamily X (m + d) :=
    { ι := Σ j : F.ι, {z : P j // coheight z = 0}
      W p := (G p.1).W p.2
      i p := (G p.1).i p.2 ≫ i' p.1
      genericPoint_mem p := (G p.1).genericPoint_mem p.2
      r p := (G p.1).r p.2
      locallyFinite x := by
        obtain ⟨V, hV, hfinV⟩ := F.locallyFinite (f x)
        obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
          X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
        have hfinZ : ∀ j : F.ι, ({z : {z : P j // coheight z = 0} |
            (Set.range ((G j).i z ≫ i' j) ∩ U).Nonempty}).Finite := fun j ↦ by
          have hU' : IsAffineOpen (i' j ⁻¹ᵁ U) := hU.preimage (i' j)
          have : IsNoetherianRing Γ(P j, i' j ⁻¹ᵁ U) :=
            IsLocallyNoetherian.component_noetherian ⟨i' j ⁻¹ᵁ U, hU'⟩
          have : NoetherianSpace (Scheme.Opens.toScheme (i' j ⁻¹ᵁ U)) :=
            noetherianSpace_of_isAffineOpen (i' j ⁻¹ᵁ U) hU'
          have hfinP : ({z : P j | z ∈ (i' j ⁻¹ᵁ U) ∧ coheight z = 0}).Finite := by
            refine ((Scheme.finite_coheight_eq_zero_of_noetherianSpace
              (Scheme.Opens.toScheme (i' j ⁻¹ᵁ U))).image
              (Scheme.Opens.ι (i' j ⁻¹ᵁ U))).subset ?_
            rintro z ⟨hzU, hz0⟩
            obtain ⟨u, rfl⟩ : z ∈ Set.range (Scheme.Opens.ι (i' j ⁻¹ᵁ U)) := by
              rwa [Scheme.Opens.range_ι]
            exact ⟨u, (coheight_eq_of_isOpenImmersion
              (Scheme.Opens.ι (i' j ⁻¹ᵁ U))).symm.trans hz0, rfl⟩
          refine (hfinP.preimage Subtype.val_injective.injOn).subset ?_
          rintro z ⟨x₀, ⟨w, rfl⟩, hx₀U⟩
          have hmem : (G j).i z w ∈ Set.range ((G j).i z) := ⟨w, rfl⟩
          rw [Scheme.IdealSheafData.range_subschemeι,
            Scheme.IdealSheafData.coe_support_vanishingIdeal, Closeds.coe_mk] at hmem
          exact ⟨(specializes_iff_mem_closure.mpr hmem).mem_open (i' j ⁻¹ᵁ U).isOpen hx₀U, z.2⟩
        refine ⟨(U : Set X) ∩ f ⁻¹' V, Filter.inter_mem (U.isOpen.mem_nhds hxU)
          (f.continuous.continuousAt.preimage_mem_nhds hV),
          (hfinV.biUnion fun j _ ↦ (hfinZ j).image (Sigma.mk j)).subset ?_⟩
        rintro ⟨j, z⟩ ⟨x₀, ⟨w, rfl⟩, hx₀U, hx₀V⟩
        have hfx₀ : f (i' j ((G j).i z w)) ∈ Set.range (F.i j) :=
          ⟨g j ((G j).i z w), by
            change (g j ≫ F.i j) ((G j).i z w) = (i' j ≫ f) ((G j).i z w); rw [pullback.condition]⟩
        exact Set.mem_biUnion ⟨f (i' j ((G j).i z w)), hfx₀, hx₀V⟩
          ⟨z, ⟨i' j ((G j).i z w), ⟨w, rfl⟩, hx₀U⟩, rfl⟩ }
  refine mem_ratEquiv_iff.mpr ⟨F', ?_⟩
  rw [coe_cyclesFlatPullback, ← hF]; ext x
  rw [RatEquivFamily.cycle_apply, AlgebraicCycle.flatPullback_apply, RatEquivFamily.cycle_apply]
  have hfin_j := F.locallyFinite_support_component.point_finite (f x)
  have hfin_p := F'.locallyFinite_support_component.point_finite x
  have hcomp_eq (j : F.ι) (z : {z : P j // coheight z = 0}) :
      F'.component ⟨j, z⟩ x = ((G j).pushforward (i' j)).component z x := by
    by_cases hx : x ∈ Set.range ((G j).i z ≫ i' j)
    · obtain ⟨w, rfl⟩ := hx
      exact (F'.component_apply ⟨j, z⟩ w).trans
        (((G j).pushforward (i' j)).component_apply z w).symm
    · exact (F'.component_apply_eq_zero_of_notMem_range ⟨j, z⟩ hx).trans
        (((G j).pushforward (i' j)).component_apply_eq_zero_of_notMem_range z hx).symm
  have hpush (j : F.ι) : ∑ᶠ z : {z : P j // coheight z = 0}, F'.component ⟨j, z⟩ x =
      f.fiberMultiplicity x • F.component j (f x) := by
    have h1 := congrArg (fun c : AlgebraicCycle X ℤ ↦ c x) ((G j).cycle_pushforward (i' j))
    rw [RatEquivFamily.cycle_apply, flatPullbackDivFamily_cycle_eq k d (g j) (F.genericPoint_mem j)
        (F.r j),
      ← AlgebraicCycle.flatPullback_map_height_of_isPullback_isClosedImmersion (F.i j)
        (IsPullback.of_hasPullback (F.i j) f).flip (TauCeti.AlgebraicGeometry.AlgebraicCycle.div
          (F.r j)), ← F.component_def j, AlgebraicCycle.flatPullback_apply] at h1
    change ∑ᶠ z : {z : P j // coheight z = 0}, ((G j).pushforward (i' j)).component z x = _ at h1
    simpa only [hcomp_eq j] using h1
  rw [finsum_eq_sum_of_support_subset _ (s := hfin_j.toFinset)
      (fun _ hj ↦ hfin_j.mem_toFinset.mpr hj), Finset.smul_sum,
    ← finsum_eq_sum_of_support_subset _ (s := hfin_j.toFinset) (fun j hj ↦
      hfin_j.mem_toFinset.mpr fun h0 ↦ hj (by rw [h0, smul_zero]))]
  let comp (p : Σ j : F.ι, {z : P j // coheight z = 0}) : ℤ := F'.component p x
  have hfin_j' : (Function.support fun j : F.ι ↦
      ∑ᶠ z : {z : P j // coheight z = 0}, comp ⟨j, z⟩).Finite :=
    hfin_j.subset fun j hj h0 ↦ hj (by dsimp only [comp]; rw [hpush j, h0, smul_zero])
  have hfin_z (j : F.ι) : (Function.support fun z : {z : P j // coheight z = 0} ↦
      comp ⟨j, z⟩).Finite := hfin_p.preimage (fun _ _ _ _ h ↦ eq_of_heq (Sigma.mk.inj h).2)
  let S : Finset F.ι := hfin_j'.toFinset ∪ hfin_p.toFinset.image Sigma.fst
  rw [finsum_eq_sum_of_support_subset _ (s := S) (fun j hj ↦ by
      rw [Finset.mem_coe, Finset.mem_union, Set.Finite.mem_toFinset]
      exact Or.inl (by rwa [Function.mem_support, hpush j])),
    finsum_eq_sum_of_support_subset _ (s := hfin_p.toFinset)
      (fun _ hp ↦ hfin_p.mem_toFinset.mpr hp)]
  symm; change ∑ j ∈ S, f.fiberMultiplicity x • F.component j (f x) = ∑ p ∈ hfin_p.toFinset, comp p
  calc ∑ j ∈ S, f.fiberMultiplicity x • F.component j (f x)
      = ∑ j ∈ S, ∑ᶠ z : {z : P j // coheight z = 0}, comp ⟨j, z⟩ :=
        Finset.sum_congr rfl fun j _ ↦ (hpush j).symm
    _ = ∑ j ∈ S, ∑ z ∈ (hfin_z j).toFinset, comp ⟨j, z⟩ := Finset.sum_congr rfl fun j _ ↦
        finsum_eq_sum_of_support_subset _ (fun _ hz ↦ (hfin_z j).mem_toFinset.mpr hz)
    _ = ∑ p ∈ S.sigma (fun j ↦ (hfin_z j).toFinset), comp p :=
        (Finset.sum_sigma S (fun j ↦ (hfin_z j).toFinset) comp).symm
    _ = ∑ p ∈ hfin_p.toFinset, comp p := by
        refine (Finset.sum_subset (fun p hp ↦ ?_) (fun p _ hnot ↦ ?_)).symm
        · exact Finset.mem_sigma.mpr ⟨Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p, hp, rfl⟩),
            (hfin_z p.1).mem_toFinset.mpr (hfin_p.mem_toFinset.mp hp)⟩
        · by_contra hne; exact hnot (hfin_p.mem_toFinset.mpr hne)

end PrincipalPullback

/-! ### 3. Flat pullback on integral and rational Chow groups -/

section FlatPullbackChow

variable (k : Type u) [Field k] {X Y Z : Scheme.{u}}
  [IsLocallyNoetherian X] [IsLocallyNoetherian Y] [IsLocallyNoetherian Z]
  [Scheme.Over X (Spec (.of k))] [Scheme.Over Y (Spec (.of k))] [Scheme.Over Z (Spec (.of k))]
  [LocallyOfFiniteType (X ↘ Spec (.of k))] [LocallyOfFiniteType (Y ↘ Spec (.of k))]
  [LocallyOfFiniteType (Z ↘ Spec (.of k))]

section MapDefs
variable (d : ℕ) (f : X ⟶ Y) [Scheme.Hom.IsOver f (Spec (.of k))] [Flat f]
  [PureRelativeDimension d f] {m : ℤ}

/-- **Flat pullback on Chow groups** `f^* : CH_m(Y) →ₗ[ℤ] CH_{m+d}(X)` along a flat `k`-morphism
of pure relative dimension `d` (Fulton §1.7, Stacks Tag `02R6`). -/
noncomputable def flatPullback : ChowGroup Y m →ₗ[ℤ] ChowGroup X (m + d) :=
  liftLinear ((cycleClassLinear X (m + d)).comp (cyclesFlatPullbackLinear k d f))
    fun _ hα ↦ by simp [cyclesFlatPullback_mem_ratEquiv k d f hα]

/-- Unfolding lemma for `Chow.flatPullback`. -/
theorem flatPullback_def :
    flatPullback k d f (m := m) =
      liftLinear ((cycleClassLinear X (m + d)).comp (cyclesFlatPullbackLinear k d f))
        (fun _ hα ↦ by simp [cyclesFlatPullback_mem_ratEquiv k d f hα]) := by rfl

/-- Evaluating `flatPullback k d f` on a cycle class gives the class of `cyclesFlatPullback`. -/
@[simp, grind =] theorem flatPullback_cycleClass (α : cyclesOfDimension Y m) :
    flatPullback k d f (cycleClass α) = cycleClass (cyclesFlatPullback k d f α) := by
  rw [flatPullback_def, liftLinear_cycleClass, LinearMap.comp_apply, cycleClassLinear_apply,
    cyclesFlatPullbackLinear_apply]

/-- **Flat pullback on rational Chow groups** `f^*_ℚ : CH_m(Y)_ℚ →ₗ[ℚ] CH_{m+d}(X)_ℚ`. -/
noncomputable def rationalFlatPullback :
    rationalChowGroup Y m →ₗ[ℚ] rationalChowGroup X (m + d) :=
  (flatPullback k d f (m := m)).baseChange ℚ

/-- Unfolding lemma for `Chow.rationalFlatPullback`. -/
theorem rationalFlatPullback_def :
    rationalFlatPullback k d f (m := m) = (flatPullback k d f (m := m)).baseChange ℚ := by rfl

/-- Evaluating `rationalFlatPullback k d f` on a pure tensor `q ⊗ₜ c`. -/
@[simp, grind =] theorem rationalFlatPullback_tmul (q : ℚ) (c : ChowGroup Y m) :
    rationalFlatPullback k d f (q ⊗ₜ[ℤ] c) = q ⊗ₜ[ℤ] flatPullback k d f c := by rfl
end MapDefs

/-- Flat pullback along `𝟙 X` equals the reindexing equivalence `CH_m(X) ≃ₗ[ℤ] CH_{m+0}(X)`. -/
theorem flatPullback_id {m : ℤ} :
    flatPullback k (X := X) (m := m) 0 (𝟙 X) =
      (chowGroupCongr (by omega : m = m + (0 : ℕ))).toLinearMap := by
  refine linearHom_ext ?_; ext α
  simp only [LinearMap.comp_apply, cycleClassLinear_apply, flatPullback_cycleClass,
    LinearEquiv.coe_coe, chowGroupCongr_cycleClass]
  congr 1; apply Subtype.ext; rw [coe_cyclesFlatPullback_id, coe_cyclesOfDimensionCongr]

/-- **Contravariant functoriality of flat pullback on Chow groups:**
`(g ∘ f)^* = f^* ∘ g^*` modulo `(m + d₂) + d₁ = m + (d₁ + d₂)`. -/
theorem flatPullback_comp (d₁ d₂ : ℕ) (f : X ⟶ Y) (g : Y ⟶ Z)
    [Scheme.Hom.IsOver f (Spec (.of k))] [Scheme.Hom.IsOver g (Spec (.of k))] [Flat f] [Flat g]
    [PureRelativeDimension d₁ f] [PureRelativeDimension d₂ g]
    [PureRelativeDimension (d₁ + d₂) (f ≫ g)] {m : ℤ} :
    flatPullback k (m := m) (d₁ + d₂) (f ≫ g) =
      (chowGroupCongr (by omega : (m + d₂) + d₁ = m + ↑(d₁ + d₂))).toLinearMap.comp
        ((flatPullback k d₁ f).comp (flatPullback k d₂ g)) := by
  refine linearHom_ext ?_; ext α
  simp only [LinearMap.comp_apply, cycleClassLinear_apply, flatPullback_cycleClass,
    LinearEquiv.coe_coe, chowGroupCongr_cycleClass]
  congr 1; apply Subtype.ext; rw [coe_cyclesFlatPullback_comp, coe_cyclesOfDimensionCongr]

/-- Along an open immersion `j : X ⟶ Y` over `Spec k`, `flatPullback k 0 j` agrees with
`openPullbackLinear k j` modulo `m = m + 0`. -/
theorem flatPullback_eq_openPullback (j : X ⟶ Y) [Scheme.Hom.IsOver j (Spec (.of k))]
    [IsOpenImmersion j] {m : ℤ} :
    flatPullback k (m := m) 0 j =
      (chowGroupCongr (by omega : m = m + (0 : ℕ))).toLinearMap.comp
        (openPullbackLinear k j m) := by
  refine linearHom_ext ?_; ext α
  simp only [LinearMap.comp_apply, cycleClassLinear_apply, flatPullback_cycleClass,
    LinearEquiv.coe_coe, openPullbackLinear_apply, ChowGroup.openPullback_cycleClass,
    chowGroupCongr_cycleClass]
  congr 1; apply Subtype.ext
  rw [coe_cyclesFlatPullback, coe_cyclesOfDimensionCongr, coe_cyclesOpenPullback,
    AlgebraicCycle.flatPullback_eq_openPullback]

/-- **Flat pullback of fundamental cycle classes:** `f^* [Y] = [X]` for arbitrary locally
Noetherian `k`-schemes `X, Y` of pure codimension-zero dimensions `m + d, m`. -/
theorem flatPullback_fundamentalCycleOfDim (d : ℕ) (f : X ⟶ Y)
    [Scheme.Hom.IsOver f (Spec (.of k))] [Flat f] [PureRelativeDimension d f] {m : ℤ}
    (hY : ∀ y : Y, coheight y = 0 → y ∈ pointsOfDimension Y m)
    (hX : ∀ x : X, coheight x = 0 → x ∈ pointsOfDimension X (m + d)) :
    flatPullback k d f (cycleClass (fundamentalCycleOfDim Y hY)) =
      cycleClass (fundamentalCycleOfDim X hX) := by
  rw [flatPullback_cycleClass]; congr 1; apply Subtype.ext
  rw [coe_cyclesFlatPullback, coe_fundamentalCycleOfDim, coe_fundamentalCycleOfDim,
    AlgebraicCycle.flatPullback_fundamentalCycle]

private lemma coe_subschemeCycleOfDim_eq {Z₀ W₀ : Scheme.{u}} [IsLocallyNoetherian Z₀]
    (i : Z₀ ⟶ W₀) [IsClosedImmersion i] {m : ℤ}
    (hZ : ∀ z : Z₀, coheight z = 0 → z ∈ pointsOfDimension Z₀ m) :
    (subschemeCycleOfDim i hZ : AlgebraicCycle W₀ ℤ) =
      (cyclesPushforward i (fundamentalCycleOfDim Z₀ hZ) : AlgebraicCycle W₀ ℤ) := by
  ext w; by_cases hw : w ∈ Set.range i
  · obtain ⟨z, rfl⟩ := hw
    rw [subschemeCycleOfDim_apply, cyclesPushforward_apply, fundamentalCycleOfDim_apply]
  · rw [subschemeCycleOfDim_apply_of_notMem_range i hZ hw,
      cyclesPushforward_apply_of_notMem_range _ hw]

/-- **Flat pullback of closed-subscheme cycle classes:** for any Cartesian square
`IsPullback i' g f i` with closed immersion `i : Z₀ ⟶ Y`, `f^* [Z₀]_Y = [P]_X`. -/
theorem flatPullback_subschemeCycleOfDim {P Z₀ : Scheme.{u}}
    [IsLocallyNoetherian P] [IsLocallyNoetherian Z₀]
    (d : ℕ) {i' : P ⟶ X} {g : P ⟶ Z₀} (f : X ⟶ Y) (i : Z₀ ⟶ Y)
    [Scheme.Hom.IsOver f (Spec (.of k))] [Flat f] [PureRelativeDimension d f] [IsClosedImmersion i]
    [IsClosedImmersion i'] (H : IsPullback i' g f i) {m : ℤ}
    (hZ : ∀ z : Z₀, coheight z = 0 → z ∈ pointsOfDimension Z₀ m)
    (hP : ∀ p : P, coheight p = 0 → p ∈ pointsOfDimension P (m + d)) :
    flatPullback k d f (cycleClass (subschemeCycleOfDim i hZ)) =
      cycleClass (subschemeCycleOfDim i' hP) := by
  have : Flat g := MorphismProperty.of_isPullback H ‹_›
  rw [flatPullback_cycleClass]; congr 1; apply Subtype.ext
  rw [coe_cyclesFlatPullback, coe_subschemeCycleOfDim_eq, coe_subschemeCycleOfDim_eq,
    coe_cyclesPushforward, coe_cyclesPushforward, coe_fundamentalCycleOfDim,
    coe_fundamentalCycleOfDim,
    AlgebraicCycle.flatPullback_map_height_of_isPullback_isClosedImmersion i H,
    AlgebraicCycle.flatPullback_fundamentalCycle]

/-- **Flat pullback of ideal-sheaf subscheme Chow classes:** `f^* [V(I)]_Y = [V(f^* I)]_X`. -/
theorem flatPullback_subschemeChowClass (d : ℕ) (f : X ⟶ Y) [Scheme.Hom.IsOver f (Spec (.of k))]
    [Flat f] [PureRelativeDimension d f] (I : Y.IdealSheafData) {m : ℤ}
    (hI : ∀ y : I.subscheme, coheight y = 0 → y ∈ pointsOfDimension I.subscheme m)
    (hI' : ∀ x : (I.comap f).subscheme, coheight x = 0 →
      x ∈ pointsOfDimension (I.comap f).subscheme (m + d)) :
    flatPullback k d f (subschemeChowClass I hI) = subschemeChowClass (I.comap f) hI' := by
  rw [subschemeChowClass_def, subschemeChowClass_def, flatPullback_cycleClass]
  congr 1; apply Subtype.ext
  rw [coe_cyclesFlatPullback, AlgebraicCycle.flatPullback_subschemeCycle]

/-- **Flat pullback of `closedSubschemeClass I.subschemeι`:** `f^* [V(I)]_Y = [V(f^* I)]_X`. -/
theorem flatPullback_closedSubschemeClass_subschemeι (d : ℕ) (f : X ⟶ Y)
    [Scheme.Hom.IsOver f (Spec (.of k))] [Flat f] [PureRelativeDimension d f]
    (I : Y.IdealSheafData) {m : ℤ}
    (hI : ∀ y : I.subscheme, coheight y = 0 → y ∈ pointsOfDimension I.subscheme m)
    (hI' : ∀ x : (I.comap f).subscheme, coheight x = 0 →
      x ∈ pointsOfDimension (I.comap f).subscheme (m + d)) :
    flatPullback k d f (closedSubschemeClass I.subschemeι hI) =
      closedSubschemeClass (I.comap f).subschemeι hI' := by
  rw [closedSubschemeClass_subschemeι, closedSubschemeClass_subschemeι]
  exact flatPullback_subschemeChowClass k d f I hI hI'

/-- **Flat pullback of `fundamentalClass` between integral schemes:** `f^* [Y] = [X]`. -/
theorem flatPullback_fundamentalClass_of_isIntegral (d : ℕ) (f : X ⟶ Y)
    [Scheme.Hom.IsOver f (Spec (.of k))] [Flat f] [PureRelativeDimension d f]
    [IsIntegral X] [IsIntegral Y] {m : ℤ}
    (hY : ∀ y : Y, coheight y = 0 → y ∈ pointsOfDimension Y m)
    (hX : ∀ x : X, coheight x = 0 → x ∈ pointsOfDimension X (m + d)) :
    flatPullback k d f (fundamentalClass Y hY) = fundamentalClass X hX := by
  rw [fundamentalClass_eq_primeCycle_of_isIntegral, fundamentalClass_eq_primeCycle_of_isIntegral,
    flatPullback_cycleClass]
  congr 1; apply Subtype.ext; rw [coe_cyclesFlatPullback]; dsimp only
  rw [← AlgebraicCycle.fundamentalCycle_eq_primeCycle_of_isIntegral Y,
    ← AlgebraicCycle.fundamentalCycle_eq_primeCycle_of_isIntegral X,
    AlgebraicCycle.flatPullback_fundamentalCycle]

/-- **Flat pullback of `fundamentalClass` to a thickening of an integral scheme:** for integral `Y`
and an integral thickening `i : Z₀ ⟶ X`, `f^* [Y] = [X]`. -/
theorem flatPullback_fundamentalClass_of_isThickening {Z₀ : Scheme.{u}} [IsLocallyNoetherian Z₀]
    [IsIntegral Z₀] [IsIntegral Y] (d : ℕ) (f : X ⟶ Y) (i : Z₀ ⟶ X)
    [Scheme.Hom.IsOver f (Spec (.of k))] [Flat f] [PureRelativeDimension d f] [IsThickening i]
    {m : ℤ} (hY : ∀ y : Y, coheight y = 0 → y ∈ pointsOfDimension Y m)
    (hZ : ∀ z : Z₀, coheight z = 0 → z ∈ pointsOfDimension Z₀ (m + d))
    (hX : ∀ x : X, coheight x = 0 → x ∈ pointsOfDimension X (m + d)) :
    flatPullback k d f (fundamentalClass Y hY) = fundamentalClass X hX := by
  have hU : IsIrreducible (Set.univ : Set X) := by
    simpa [Set.image_univ, Set.range_eq_univ.mpr i.surjective] using
      (IrreducibleSpace.isIrreducible_univ Z₀).image i i.continuous.continuousOn
  have : IrreducibleSpace X :=
    { isPreirreducible_univ := hU.isPreirreducible, toNonempty := ⟨i (genericPoint Z₀)⟩ }
  have hgen : i (genericPoint Z₀) = genericPoint X :=
    (by
      have h := (genericPoint_spec Z₀).image i.continuous
      rwa [Set.image_univ, Set.range_eq_univ.mpr i.surjective, closure_univ] at h :
      IsGenericPoint (i (genericPoint Z₀)) (Set.univ : Set X)).eq (genericPoint_spec X)
  rw [fundamentalClass_eq_primeCycle_of_isIntegral Y hY,
    fundamentalClass_eq_geometricMultiplicity_smul_pushforward i hZ hX,
    fundamentalClass_eq_primeCycle_of_isIntegral Z₀ hZ, ChowGroup.pushforward_cycleClass,
    ← map_zsmul, flatPullback_cycleClass]
  congr 1; apply Subtype.ext; ext x; rw [coe_cyclesFlatPullback]; dsimp only
  rw [← AlgebraicCycle.fundamentalCycle_eq_primeCycle_of_isIntegral Y,
    AlgebraicCycle.flatPullback_fundamentalCycle, AlgebraicCycle.fundamentalCycle_apply,
    AddSubgroup.coe_zsmul, Function.locallyFinsuppWithin.coe_zsmul, Pi.smul_apply, smul_eq_mul,
    coe_cyclesPushforward, AlgebraicCycle.map_height_primeCycle_of_isClosedImmersion, hgen]
  by_cases hx : x = genericPoint X
  · subst hx; simp
  · have hne0 : coheight x ≠ 0 := by
      rwa [ne_eq, coheight_eq_zero, TauCeti.AlgebraicGeometry.Scheme.isMax_iff_eq_genericPoint]
    rw [Scheme.geometricMultiplicity_of_coheight_ne_zero hne0,
      AlgebraicCycle.primeCycle_apply_of_ne hx, mul_zero, Nat.cast_zero]

/-- Rational flat pullback along `𝟙 X` equals `rationalChowGroupCongr`. -/
theorem rationalFlatPullback_id {m : ℤ} :
    rationalFlatPullback k (X := X) (m := m) 0 (𝟙 X) =
      (rationalChowGroupCongr (by omega : m = m + (0 : ℕ))).toLinearMap := by
  refine rationalHom_ext (LinearMap.ext fun x ↦ ?_)
  induction x using TensorProduct.inductionOn with
  | tmul q α =>
    simp only [LinearMap.comp_apply, rationalCycleClass_tmul, rationalFlatPullback_tmul,
      LinearEquiv.coe_coe, rationalChowGroupCongr_tmul]
    congr 1; exact LinearMap.congr_fun (flatPullback_id k (X := X) (m := m)) (cycleClass α)
  | add _ _ hx hy => simp only [map_add, hx, hy]

/-- Contravariant functoriality of rational flat pullback on `CH_*(–)_ℚ`. -/
theorem rationalFlatPullback_comp (d₁ d₂ : ℕ) (f : X ⟶ Y) (g : Y ⟶ Z)
    [Scheme.Hom.IsOver f (Spec (.of k))] [Scheme.Hom.IsOver g (Spec (.of k))] [Flat f] [Flat g]
    [PureRelativeDimension d₁ f] [PureRelativeDimension d₂ g]
    [PureRelativeDimension (d₁ + d₂) (f ≫ g)] {m : ℤ} :
    rationalFlatPullback k (m := m) (d₁ + d₂) (f ≫ g) =
      (rationalChowGroupCongr (by omega : (m + d₂) + d₁ = m + ↑(d₁ + d₂))).toLinearMap.comp
        ((rationalFlatPullback k d₁ f).comp (rationalFlatPullback k d₂ g)) := by
  refine rationalHom_ext (LinearMap.ext fun x ↦ ?_)
  induction x using TensorProduct.inductionOn with
  | tmul q α =>
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      rationalCycleClass_tmul, rationalFlatPullback_tmul, rationalFlatPullback_tmul,
      rationalFlatPullback_tmul, LinearEquiv.coe_coe, rationalChowGroupCongr_tmul]
    congr 1; exact LinearMap.congr_fun (flatPullback_comp k d₁ d₂ f g (m := m)) (cycleClass α)
  | add _ _ hx hy => simp only [map_add, hx, hy]

/-- Along an open immersion `j : X ⟶ Y` over `Spec k`, `rationalFlatPullback k 0 j` agrees with
`rationalOpenPullback k j` modulo `m = m + 0`. -/
theorem rationalFlatPullback_eq_rationalOpenPullback (j : X ⟶ Y)
    [Scheme.Hom.IsOver j (Spec (.of k))] [IsOpenImmersion j] {m : ℤ} :
    rationalFlatPullback k (m := m) 0 j =
      (rationalChowGroupCongr (by omega : m = m + (0 : ℕ))).toLinearMap.comp
        (rationalOpenPullback k j m) := by
  refine rationalHom_ext (LinearMap.ext fun x ↦ ?_)
  induction x using TensorProduct.inductionOn with
  | tmul q α =>
    have hq : q ⊗ₜ[ℤ] α = q • (1 ⊗ₜ[ℤ] α) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [hq, map_smul, map_smul, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      rationalCycleClass_tmul, rationalFlatPullback_tmul, rationalOpenPullback_one_tmul,
      LinearEquiv.coe_coe, rationalChowGroupCongr_tmul]
    congr 2
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, openPullbackLinear_apply] using
      LinearMap.congr_fun (flatPullback_eq_openPullback k j (m := m)) (cycleClass α)
  | add _ _ hx hy => simp only [map_add, hx, hy]

end FlatPullbackChow

/-! ### 4. Finite flat push-pull formula and rational injectivity -/

section FiniteFlatPushPull

variable (k : Type u) [Field k] {X Y : Scheme.{u}}
  [IsLocallyNoetherian X] [IsLocallyNoetherian Y]
  [Scheme.Over X (Spec (.of k))] [Scheme.Over Y (Spec (.of k))]
  [LocallyOfFiniteType (X ↘ Spec (.of k))] [LocallyOfFiniteType (Y ↘ Spec (.of k))]
  (f : X ⟶ Y) [Scheme.Hom.IsOver f (Spec (.of k))] [IsFinite f] {m : ℤ}

/-- The `ℤ`-linear finite Chow pushforward `f_* : CH_m(X) →ₗ[ℤ] CH_m(Y)`. -/
noncomputable def finitePushforwardLinear : ChowGroup X m →ₗ[ℤ] ChowGroup Y m :=
  (ChowGroup.finitePushforward k f (n := m)).toIntLinearMap

@[simp, grind =] theorem finitePushforwardLinear_apply (c : ChowGroup X m) :
    finitePushforwardLinear k f c = ChowGroup.finitePushforward k f c := by rfl

/-- The `ℚ`-linear finite Chow pushforward `f_{*,ℚ} : CH_m(X)_ℚ →ₗ[ℚ] CH_m(Y)_ℚ`. -/
noncomputable def rationalFinitePushforward : rationalChowGroup X m →ₗ[ℚ] rationalChowGroup Y m :=
  (finitePushforwardLinear k f (m := m)).baseChange ℚ

/-- Unfolding lemma for `Chow.rationalFinitePushforward`. -/
theorem rationalFinitePushforward_def :
    rationalFinitePushforward k f (m := m) =
      (finitePushforwardLinear k f (m := m)).baseChange ℚ := by rfl

@[simp, grind =] theorem rationalFinitePushforward_tmul (q : ℚ) (c : ChowGroup X m) :
    rationalFinitePushforward k f (q ⊗ₜ[ℤ] c) =
      q ⊗ₜ[ℤ] ChowGroup.finitePushforward k f c := by rfl

/-- **Finite flat push-pull formula on Chow groups:** for a finite flat `k`-morphism `f : X ⟶ Y`
of constant rank `r`, `f_* (f^* α) = r • α` (modulo `m + 0 = m`). -/
theorem finitePushforward_flatPullback_eq_smul [Flat f] {r : ℕ} (hf : ∀ y : Y, f.finrank y = r)
    (α : ChowGroup Y m) :
    chowGroupCongr (by omega : m + (0 : ℕ) = m)
        (ChowGroup.finitePushforward k f (flatPullback k 0 f α)) = (r : ℤ) • α := by
  obtain ⟨β, rfl⟩ := cycleClass_surjective α
  rw [flatPullback_cycleClass, ChowGroup.finitePushforward_cycleClass, chowGroupCongr_cycleClass,
    ← map_zsmul]
  congr 1; apply Subtype.ext
  rw [coe_cyclesOfDimensionCongr, coe_cyclesMap, coe_cyclesFlatPullback,
    AlgebraicCycle.map_height_flatPullback k f hf, AddSubgroup.coe_zsmul, natCast_zsmul]

/-- **Finite flat push-pull formula on rational Chow groups:** `f_{*,ℚ} (f^*_ℚ α) = r • α`. -/
theorem rationalFinitePushforward_rationalFlatPullback_eq_smul [Flat f] {r : ℕ}
    (hf : ∀ y : Y, f.finrank y = r) (α : rationalChowGroup Y m) :
    rationalChowGroupCongr (by omega : m + (0 : ℕ) = m)
        (rationalFinitePushforward k f (rationalFlatPullback k 0 f α)) = (r : ℚ) • α := by
  have h : (rationalChowGroupCongr (by omega : m + (0 : ℕ) = m)).toLinearMap.comp
      ((rationalFinitePushforward k f).comp (rationalFlatPullback k 0 f (m := m))) =
      (r : ℚ) • LinearMap.id := by
    refine rationalHom_ext (LinearMap.ext fun x ↦ ?_)
    induction x using TensorProduct.inductionOn with
    | tmul q γ =>
      rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
        LinearMap.smul_apply, LinearMap.id_apply, rationalCycleClass_tmul,
        rationalFlatPullback_tmul, rationalFinitePushforward_tmul, LinearEquiv.coe_coe,
        rationalChowGroupCongr_tmul, finitePushforward_flatPullback_eq_smul k f hf]
      change q ⊗ₜ[ℤ] ((r : ℤ) • cycleClass γ) = (r : ℚ) • (q ⊗ₜ[ℤ] cycleClass γ)
      rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', TensorProduct.smul_tmul',
        zsmul_eq_mul, Int.cast_natCast, smul_eq_mul]
    | add _ _ hx hy => simp only [map_add, hx, hy]
  exact LinearMap.congr_fun h α

/-- **Injectivity of rational flat pullback along positive-rank finite flat covers:** if
`f : X ⟶ Y` is finite flat of constant rank `r > 0` over `Spec k`, then
`rationalFlatPullback k 0 f : CH_m(Y)_ℚ →ₗ[ℚ] CH_{m+0}(X)_ℚ` is injective. -/
theorem rationalFlatPullback_injective_of_isFinite [Flat f] {r : ℕ}
    (hf : ∀ y : Y, f.finrank y = r) (hr : 0 < r) :
    Function.Injective (rationalFlatPullback k 0 f (m := m)) := fun α₁ α₂ h ↦
  smul_right_injective (rationalChowGroup Y m) (Nat.cast_ne_zero.mpr hr.ne' : (r : ℚ) ≠ 0) <| by
    dsimp only
    rw [← rationalFinitePushforward_rationalFlatPullback_eq_smul k f hf α₁,
      ← rationalFinitePushforward_rationalFlatPullback_eq_smul k f hf α₂, h]

end FiniteFlatPushPull

/-! ### 5. Non-degenerate ramified and positive-relative-dimension witnesses -/

section Witnesses
variable (K : Type u) [Field K]

/-- **Ramified finite flat projection witness on `Spec K[ε] ⟶ Spec K`.** Along the rank-`2`
finite flat projection `π = specDualNumberProj K`, flat pullback sends `[Spec K]` to
`[Spec K[ε]] = 2 • s_*[Spec K] ≠ s_*[Spec K]`, and `π_* ∘ π^* = 2 • id` on `CH_0(Spec K)`. -/
theorem flatPullback_specDualNumberProj_witness :
    let π := specDualNumberProj K
    let s := dualNumberReduction K
    have : Scheme.Hom.IsOver π (Spec (.of K)) :=
      ⟨by simp [π, specDualNumberProj_def, specOverSpec_over]⟩
    flatPullback K 0 π (fundamentalClass (Spec (.of K)) mem_pointsOfDimension_zero_of_unique) =
        fundamentalClass (Spec (.of (DualNumber K))) mem_pointsOfDimension_zero_of_unique ∧
      flatPullback K 0 π (fundamentalClass (Spec (.of K)) mem_pointsOfDimension_zero_of_unique) =
        (2 : ℤ) • ChowGroup.pushforward s
          (fundamentalClass (Spec (.of K)) mem_pointsOfDimension_zero_of_unique) ∧
      flatPullback K 0 π (fundamentalClass (Spec (.of K)) mem_pointsOfDimension_zero_of_unique) ≠
        ChowGroup.pushforward s
          (fundamentalClass (Spec (.of K)) mem_pointsOfDimension_zero_of_unique) ∧
      ∀ α : ChowGroup (Spec (.of K)) 0,
        ChowGroup.finitePushforward K π (flatPullback K 0 π α) = (2 : ℤ) • α := by
  intro π s hOver
  have hfund := flatPullback_fundamentalClass_of_isThickening K 0 π s
    mem_pointsOfDimension_zero_of_unique mem_pointsOfDimension_zero_of_unique
    mem_pointsOfDimension_zero_of_unique
  refine ⟨hfund, hfund.trans (fundamentalClass_spec_dualNumber_eq_two_smul K),
    hfund ▸ fundamentalClass_spec_dualNumber_ne_pushforward K, fun α ↦ ?_⟩
  simpa using finitePushforward_flatPullback_eq_smul K π (finrank_specDualNumberProj K) (m := 0) α

/-- The flat projection `Spec K[X] ⟶ Spec K` of relative dimension `1`. -/
noncomputable def specPolynomialProj : Spec (.of K[X]) ⟶ Spec (.of K) :=
  Spec.map (CommRingCat.ofHom (algebraMap K K[X]))

/-- Unfolding lemma for `Chow.specPolynomialProj`. -/
theorem specPolynomialProj_def :
    specPolynomialProj K = Spec.map (CommRingCat.ofHom (algebraMap K K[X])) := by rfl

/-- `specPolynomialProj K : Spec K[X] ⟶ Spec K` is flat over every field `K`. -/
theorem flat_specPolynomialProj : Flat (specPolynomialProj K) :=
  (Flat.SpecMap_iff).mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)

/-- `specPolynomialProj K : Spec K[X] ⟶ Spec K` has pure relative dimension `1`. -/
theorem pureRelativeDimension_specPolynomialProj :
    PureRelativeDimension 1 (specPolynomialProj K) := by
  rw [pureRelativeDimension_iff_of_field]
  refine ⟨(relativeDimensionLE_iff_of_field (specPolynomialProj K)).mpr
      (topologicalKrullDim_spec_polynomial K).le, ?_⟩
  rw [TauCeti.isPureDimensional_iff]; intro Z hZ
  rw [irreducibleComponents_eq_singleton, Set.mem_singleton_iff] at hZ; subst hZ
  rw [(Homeomorph.Set.univ (Spec (.of K[X]))).isHomeomorph.topologicalKrullDim_eq,
    topologicalKrullDim_spec_polynomial K]; simp

/-- **Positive-relative-dimension flat pullback witness on `Spec K[X] ⟶ Spec K`.** Along the flat
projection `p = specPolynomialProj K` of pure relative dimension `1`, `flatPullback K 1 p` sends
`[Spec K] ∈ CH_0(Spec K)` to `[Spec K[X]] ∈ CH_1(Spec K[X])` and is a `ℤ`-linear isomorphism
`CH_0(Spec K) ≃ₗ[ℤ] CH_1(Spec K[X])`. -/
theorem flatPullback_specPolynomialProj_equiv :
    let p := specPolynomialProj K
    have : Flat p := flat_specPolynomialProj K
    have : PureRelativeDimension 1 p := pureRelativeDimension_specPolynomialProj K
    have : Scheme.Hom.IsOver p (Spec (.of K)) :=
      ⟨by simp [p, specPolynomialProj_def, specOverSpec_over]⟩
    have : LocallyOfFiniteType p := by
      rw [show p = Spec.map (CommRingCat.ofHom (algebraMap K K[X])) from specPolynomialProj_def K]
      exact HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr inferInstance)
    have : IsLocallyNoetherian (Spec (.of K[X])) := LocallyOfFiniteType.isLocallyNoetherian p
    let hdimA : ∀ x : Spec (.of K[X]), coheight x = 0 →
        x ∈ pointsOfDimension (Spec (.of K[X])) 1 := fun x hx ↦ by
      rw [TauCeti.AlgebraicGeometry.Scheme.eq_genericPoint_of_isMax (coheight_eq_zero.mp hx),
        pointsOfDimension_spec_polynomial_one]; exact Set.mem_singleton _
    flatPullback K 1 p (fundamentalClass (Spec (.of K)) mem_pointsOfDimension_zero_of_unique) =
        fundamentalClass (Spec (.of K[X])) hdimA ∧
      Function.Bijective (flatPullback K 1 p (m := 0)) := by
  intro p hFlat hPure hOver hLft hLoc hdimA
  have hfund := flatPullback_fundamentalClass_of_isIntegral K 1 p
    mem_pointsOfDimension_zero_of_unique hdimA
  refine ⟨hfund, ?_⟩
  let e0 : ChowGroup (Spec (.of K)) 0 ≃ₗ[ℤ] ℤ :=
    (ChowGroup.equivIntOfUnique (Spec (.of K))).toIntLinearEquiv
  let e1 : ChowGroup (Spec (.of K[X])) 1 ≃ₗ[ℤ] ℤ :=
    chowGroupTopEquivInt K (topologicalKrullDim_spec_polynomial K)
  have hcomp : e1.toLinearMap.comp (flatPullback K 1 p (m := 0)) = e0.toLinearMap := by
    have hgen : e0.symm 1 = fundamentalClass (Spec (.of K)) mem_pointsOfDimension_zero_of_unique :=
      e0.injective <| by
        rw [LinearEquiv.apply_symm_apply, fundamentalClass_eq_primeCycle_of_isIntegral]; symm
        change ChowGroup.equivIntOfUnique (Spec (.of K)) (cycleClass _) = 1
        rw [ChowGroup.equivIntOfUnique_cycleClass]
        change AlgebraicCycle.primeCycle (genericPoint (Spec (.of K))) default = 1
        rw [Unique.eq_default (genericPoint (Spec (.of K))), AlgebraicCycle.primeCycle_apply_self]
    refine LinearMap.ext fun c ↦ ?_
    have hc : c = (e0 c) • e0.symm 1 := by
      rw [← map_zsmul, smul_eq_mul, mul_one, LinearEquiv.symm_apply_apply]
    conv_lhs => rw [hc, map_zsmul]
    rw [hgen, LinearMap.comp_apply, LinearEquiv.coe_coe, hfund,
      chowGroupTopEquivInt_fundamentalClass_of_isIntegral K
        (topologicalKrullDim_spec_polynomial K) hdimA, smul_eq_mul, mul_one]; rfl
  have hfun : (flatPullback K 1 p (m := 0) : ChowGroup (Spec (.of K)) 0 →
      ChowGroup (Spec (.of K[X])) 1) = e1.symm ∘ e0 := by
    funext c; exact e1.injective (by
      simpa only [Function.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
        LinearEquiv.apply_symm_apply] using LinearMap.congr_fun hcomp c)
  rw [hfun]; exact e1.symm.bijective.comp e0.bijective
end Witnesses

end AlgebraicGeometry.Chow
