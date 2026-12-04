module

public import PaperLib.AlgebraicGeometry.AlgebraicCycle.FundamentalCycle
public import PaperLib.AlgebraicGeometry.EffectiveCartierDivisor.Comparison
public import TauCeti.AlgebraicGeometry.Chow.ClosedImmersion
public import TauCeti.AlgebraicGeometry.Chow.DivisorClass

import PaperLib.AlgebraicGeometry.EffectiveCartierDivisor.Dimension
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Pullback
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Basic
import TauCeti.RingTheory.Intersection
import TauCeti.RingTheory.OrderOfVanishing

/-!
# Cartier Divisor Intersection with Cycles, First Chern Action, and Proper Pullbacks

Let `κ` be a field and let `X` be a Noetherian scheme locally of finite type over `Spec (.of κ)`.
Following Fulton's *Intersection Theory* (§2.1–2.3), this module develops the intersection of
Picard line-bundle classes (`TauCeti.AlgebraicGeometry.LineBundleClass`) and Cartier divisors with
algebraic cycles and Chow groups:
1. Subscheme dimension, stalk kernel/length, and Cartier-to-Weil cycle comparison lemmas
   (`TauCeti.AlgebraicGeometry.Chow.isNoetherian_of_closedImmersion`,
   `TauCeti.AlgebraicGeometry.Chow.toAlgebraicCycle_mem_cyclesOfDimension`,
   `TauCeti.AlgebraicGeometry.Chow.fundamentalCycle_mem_cyclesOfDimension`,
   `TauCeti.AlgebraicGeometry.Chow.exists_finset_eq_sum_primeCycle`,
   `Scheme.IdealSheafData.IsEffectiveCartier.subschemeCycle_eq_toAlgebraicCycle_toWeilDivisor`).
2. First Chern intersection with integral closed subschemes, cycles, and Chow groups
   (`LineBundleClass.intersectIntegralSubscheme`, `LineBundleClass.intersectCycle`,
   `Scheme.CartierDivisor.intersectCycle`, `LineBundleClass.IsRatCompatible`,
   `LineBundleClass.chernOneCap`).
3. Proper intersection with effective Cartier divisors and top-dimensional comparison with
   `Cl(X) ≃+ CH_{n-1}(X)` (`LineBundleClass.intersectIntegralSubscheme_inv_mk_toInvertibleSheaf`,
   `LineBundleClass.ratEquiv_top_eq_bot`, `LineBundleClass.isRatCompatible_top`,
   `Scheme.CartierDivisor.intersectCycle_top_fundamentalCycle`).

## Main declarations

* `TauCeti.AlgebraicGeometry.Chow.isNoetherian_of_closedImmersion`
* `TauCeti.AlgebraicGeometry.Chow.toAlgebraicCycle_mem_cyclesOfDimension`
* `TauCeti.AlgebraicGeometry.Chow.fundamentalCycle_mem_cyclesOfDimension`
* `TauCeti.AlgebraicGeometry.Chow.exists_finset_eq_sum_primeCycle`
* `AlgebraicGeometry.Scheme.IdealSheafData.ker_subschemeι_stalkMap`
* `AlgebraicGeometry.Scheme.IdealSheafData.length_stalk_subscheme_eq`
* `AlgebraicGeometry.Scheme.IdealSheafData.germ_mem_maximalIdeal_iff_mem_support`
* `AlgebraicGeometry.Scheme.IdealSheafData.isUnit_germ_of_notMem_support`
* `Scheme.IdealSheafData.IsEffectiveCartier.subschemeCycle_eq_toAlgebraicCycle_toWeilDivisor`
* `TauCeti.AlgebraicGeometry.LineBundleClass.intersectIntegralSubscheme`
* `TauCeti.AlgebraicGeometry.LineBundleClass.intersectCycle`
* `TauCeti.AlgebraicGeometry.LineBundleClass.intersectCycleHom`
* `TauCeti.AlgebraicGeometry.Scheme.CartierDivisor.intersectCycle`
* `TauCeti.AlgebraicGeometry.LineBundleClass.IsRatCompatible`
* `TauCeti.AlgebraicGeometry.LineBundleClass.ratCompatibleSubgroup`
* `TauCeti.AlgebraicGeometry.LineBundleClass.chernOneCap`
* `TauCeti.AlgebraicGeometry.LineBundleClass.intersectIntegralSubscheme_inv_mk_toInvertibleSheaf`
* `TauCeti.AlgebraicGeometry.LineBundleClass.ratEquiv_top_eq_bot`
* `TauCeti.AlgebraicGeometry.LineBundleClass.isRatCompatible_top`
* `TauCeti.AlgebraicGeometry.Scheme.CartierDivisor.intersectCycle_top_fundamentalCycle`
-/

public section

open AlgebraicGeometry CategoryTheory IsLocalRing Order Topology TopologicalSpace
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow

universe u

/-! ### 1. Subscheme Dimension and Cartier Divisor Cycle Helpers -/

namespace TauCeti.AlgebraicGeometry.Chow

/-- Every closed subscheme `i : V ⟶ X` of a Noetherian scheme `X` is Noetherian. -/
theorem isNoetherian_of_closedImmersion {V X : Scheme.{u}} [IsNoetherian X]
    (i : V ⟶ X) [IsClosedImmersion i] : IsNoetherian V where
  toIsLocallyNoetherian := LocallyOfFiniteType.isLocallyNoetherian i
  toCompactSpace := QuasiCompact.compactSpace_of_compactSpace i

private lemma topologicalKrullDim_of_genericPoint_mem (κ : Type u) [Field κ]
    {V X : Scheme.{u}} [X.Over (Spec (.of κ))] [LocallyOfFiniteType (X ↘ Spec (.of κ))]
    [IrreducibleSpace V] (i : V ⟶ X) [IsClosedImmersion i] {n : ℕ}
    (hV : genericPoint V ∈ pointsOfDimension V n) : topologicalKrullDim V = n := by
  let _ : V.Over (Spec (.of κ)) := ⟨i ≫ (X ↘ Spec (.of κ))⟩
  have : LocallyOfFiniteType (V ↘ Spec (.of κ)) :=
    inferInstanceAs (LocallyOfFiniteType (i ≫ (X ↘ Spec (.of κ))))
  have h := coheight_add_height_eq_topologicalKrullDim κ (genericPoint V)
  obtain ⟨m, hm, hmn⟩ := mem_pointsOfDimension.mp hV
  obtain rfl : m = n := Nat.cast_injective hmn
  rw [coheight_eq_zero.mpr Scheme.isMax_genericPoint, hm] at h; simpa using h.symm

/-- Extending a Weil divisor on a `k`-dimensional integral closed subscheme `i : V ⟶ X` by zero
outside codimension one gives a `(k - 1)`-cycle on `V`. -/
theorem toAlgebraicCycle_mem_cyclesOfDimension (κ : Type u) [Field κ]
    {V X : Scheme.{u}} [IsNoetherian X] [X.Over (Spec (.of κ))]
    [LocallyOfFiniteType (X ↘ Spec (.of κ))] [IsIntegral V] (i : V ⟶ X) [IsClosedImmersion i]
    {k : ℤ} (hV : genericPoint V ∈ pointsOfDimension V k) (D : SchemeWeilDivisor V) :
    SchemeWeilDivisor.toAlgebraicCycle D ∈ cyclesOfDimension V (k - 1) := by
  have : IsNoetherian V := isNoetherian_of_closedImmersion i
  let _ : V.Over (Spec (.of κ)) := ⟨i ≫ (X ↘ Spec (.of κ))⟩
  have : LocallyOfFiniteType (V ↘ Spec (.of κ)) :=
    inferInstanceAs (LocallyOfFiniteType (i ≫ (X ↘ Spec (.of κ))))
  obtain ⟨n, _, rfl⟩ := mem_pointsOfDimension.mp hV
  have hdim : topologicalKrullDim V = n := topologicalKrullDim_of_genericPoint_mem κ i hV
  rw [← coe_weilDivisorEquivCyclesOfDimension_apply κ hdim]
  exact (weilDivisorEquivCyclesOfDimension κ hdim D).2

/-- On a Noetherian integral scheme `X` of dimension `n : ℕ` over `Spec (.of κ)`, the fundamental
cycle `[X]` lies in `cyclesOfDimension X n`. -/
theorem fundamentalCycle_mem_cyclesOfDimension (κ : Type u) [Field κ] {X : Scheme.{u}}
    [IsNoetherian X] [IsIntegral X] [X.Over (Spec (.of κ))]
    [LocallyOfFiniteType (X ↘ Spec (.of κ))] {n : ℕ} (hn : topologicalKrullDim X = n) :
    AlgebraicCycle.fundamentalCycle X ∈ cyclesOfDimension X (n : ℤ) := by
  rw [AlgebraicCycle.fundamentalCycle_eq_primeCycle_of_isIntegral,
    AlgebraicCycle.primeCycle_mem_cyclesOfDimension_iff,
    mem_pointsOfDimension_iff_eq_genericPoint κ hn]

/-- Every `k`-cycle on a quasi-compact scheme `X` is a finite `ℤ`-linear combination of prime
cycles supported at `k`-dimensional points of `X`. -/
theorem exists_finset_eq_sum_primeCycle {X : Scheme.{u}} [CompactSpace X] {k : ℤ}
    (α : cyclesOfDimension X k) :
    ∃ (S : Finset X) (hS : ∀ x ∈ S, x ∈ pointsOfDimension X k),
      α = ∑ x ∈ S.attach, (α : AlgebraicCycle X ℤ) x.1 •
        ⟨AlgebraicCycle.primeCycle x.1,
          AlgebraicCycle.primeCycle_mem_cyclesOfDimension_iff.mpr (hS x.1 x.2)⟩ := by
  classical
  have hfin := Function.locallyFinsupp.finite_support (α : AlgebraicCycle X ℤ)
  refine ⟨hfin.toFinset, fun x hx ↦ mem_cyclesOfDimension_iff.mp α.2 (hfin.mem_toFinset.mp hx),
    Subtype.ext ?_⟩
  ext z
  change (α : AlgebraicCycle X ℤ) z =
    ((cyclesOfDimension X k).subtype (∑ x ∈ hfin.toFinset.attach, _)) z
  rw [map_sum, Function.locallyFinsuppWithin.coe_sum, Finset.sum_apply]
  simp only [AddSubgroup.subtype_apply, AddSubgroup.coe_zsmul,
    Function.locallyFinsuppWithin.coe_zsmul, Pi.smul_apply, smul_eq_mul]
  by_cases hz : z ∈ hfin.toFinset
  · rw [Finset.sum_eq_single ⟨z, hz⟩, AlgebraicCycle.primeCycle_apply_self, mul_one]
    · intro x _ hxz
      rw [AlgebraicCycle.primeCycle_apply_of_ne (fun h ↦ hxz (Subtype.ext h.symm)), mul_zero]
    · intro hnot; exact absurd (Finset.mem_attach _ ⟨z, hz⟩) hnot
  · rw [Function.notMem_support.mp fun hmem ↦ hz (hfin.mem_toFinset.mpr hmem)]
    exact (Finset.sum_eq_zero fun x _ ↦ by
      rw [AlgebraicCycle.primeCycle_apply_of_ne (by rintro rfl; exact hz x.2), mul_zero]).symm

end TauCeti.AlgebraicGeometry.Chow

namespace AlgebraicGeometry.Scheme.IdealSheafData

/-- On an affine open `U` containing `I.subschemeι y`, the kernel of `I.subschemeι.stalkMap y` is
the extension of `I.ideal ⟨U, hU⟩` along the stalk germ map. -/
theorem ker_subschemeι_stalkMap {X : Scheme.{u}} (I : X.IdealSheafData) {U : X.Opens}
    (hU : IsAffineOpen U) (y : I.subscheme) (hyU : I.subschemeι y ∈ U) :
    RingHom.ker (I.subschemeι.stalkMap y).hom =
      (I.ideal ⟨U, hU⟩).map (X.presheaf.germ U (I.subschemeι y) hyU).hom := by
  have hV : IsAffineOpen (I.subschemeι ⁻¹ᵁ U) := hU.preimage I.subschemeι
  let _ : Algebra Γ(X, U) (X.presheaf.stalk (I.subschemeι y)) :=
    TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨I.subschemeι y, hyU⟩
  let _ : Algebra Γ(I.subscheme, I.subschemeι ⁻¹ᵁ U) (I.subscheme.presheaf.stalk y) :=
    TopCat.Presheaf.algebra_section_stalk I.subscheme.presheaf ⟨y, hyU⟩
  have := hU.isLocalization_stalk ⟨I.subschemeι y, hyU⟩
  have := hV.isLocalization_stalk ⟨y, hyU⟩
  set φ := (I.subschemeι.app U).hom
  have hsurj : Function.Surjective φ := I.subschemeι_app_surjective ⟨U, hU⟩
  have hkerφ : RingHom.ker φ = I.ideal ⟨U, hU⟩ := I.ker_subschemeι_app ⟨U, hU⟩
  set PX := (hU.primeIdealOf ⟨I.subschemeι y, hyU⟩).asIdeal
  set PZ := (hV.primeIdealOf ⟨y, hyU⟩).asIdeal
  have hcomm (r : Γ(X, U)) : (I.subschemeι.stalkMap y) (algebraMap Γ(X, U) _ r) =
      algebraMap Γ(I.subscheme, I.subschemeι ⁻¹ᵁ U) _ (φ r) :=
    Scheme.Hom.germ_stalkMap_apply I.subschemeι U y hyU r
  have hcomap : PZ.comap φ = PX := by
    ext r
    rw [Ideal.mem_comap, ← not_not (a := φ r ∈ PZ), ← Ideal.mem_primeCompl_iff,
      ← IsLocalization.AtPrime.isUnit_to_map_iff (I.subscheme.presheaf.stalk y) PZ (φ r),
      ← hcomm r, isUnit_map_iff (I.subschemeι.stalkMap y).hom,
      IsLocalization.AtPrime.isUnit_to_map_iff (X.presheaf.stalk (I.subschemeι y)) PX r,
      Ideal.mem_primeCompl_iff, not_not]
  refine le_antisymm (fun z hz ↦ ?_) (Ideal.map_le_iff_le_comap.mpr fun r hr ↦ ?_)
  · obtain ⟨⟨r, s⟩, hrs⟩ := IsLocalization.surj PX.primeCompl z
    have hrs' : z * algebraMap Γ(X, U) (X.presheaf.stalk (I.subschemeι y)) s =
        algebraMap Γ(X, U) (X.presheaf.stalk (I.subschemeι y)) r := hrs
    have h0 : algebraMap _ (I.subscheme.presheaf.stalk y) (φ r) = 0 := by
      have := congrArg (I.subschemeι.stalkMap y).hom hrs'
      rw [map_mul, RingHom.mem_ker.mp hz, zero_mul, hcomm] at this; exact this.symm
    obtain ⟨⟨t', ht'⟩, ht'r⟩ :=
      (IsLocalization.map_eq_zero_iff PZ.primeCompl (I.subscheme.presheaf.stalk y) (φ r)).mp h0
    obtain ⟨t, rfl⟩ := hsurj t'
    have htPX : t ∈ PX.primeCompl := by rwa [Ideal.mem_primeCompl_iff, ← hcomap]
    have htrI : t * r ∈ I.ideal ⟨U, hU⟩ := by rw [← hkerφ, RingHom.mem_ker, map_mul]; exact ht'r
    obtain ⟨u, hu⟩ := (IsLocalization.map_units (X.presheaf.stalk (I.subschemeι y))
      (⟨t, htPX⟩ : PX.primeCompl)).mul (IsLocalization.map_units _ s)
    have hz_eq : algebraMap Γ(X, U) (X.presheaf.stalk (I.subschemeι y)) (t * r) = ↑u * z := by
      have hts : algebraMap Γ(X, U) (X.presheaf.stalk (I.subschemeι y)) (t * s) = ↑u := by
        rw [map_mul]; exact hu.symm
      rw [map_mul, ← hrs', ← hts, map_mul]; ring
    rw [show z = ↑u⁻¹ * algebraMap Γ(X, U) (X.presheaf.stalk (I.subschemeι y)) (t * r) by
      rw [hz_eq, Units.inv_mul_cancel_left]]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ htrI)
  · have hφr : φ r = 0 := RingHom.mem_ker.mp (hkerφ.symm ▸ hr)
    rw [Ideal.mem_comap, RingHom.mem_ker]
    change (I.subschemeι.stalkMap y) (algebraMap Γ(X, U) _ r) = 0
    rw [hcomm r, hφr, map_zero]

/-- On an affine open `U` containing `I.subschemeι y`, the self-length of `𝒪_{V(I), y}` equals
the stalk quotient length of `𝒪_{X, I(y)} ⧸ I(U) · 𝒪_{X, I(y)}`. -/
theorem length_stalk_subscheme_eq {X : Scheme.{u}} (I : X.IdealSheafData)
    {U : X.Opens} (hU : IsAffineOpen U) (y : I.subscheme) (hyU : I.subschemeι y ∈ U) :
    Module.length (I.subscheme.presheaf.stalk y) (I.subscheme.presheaf.stalk y) =
      Module.length (X.presheaf.stalk (I.subschemeι y))
        (X.presheaf.stalk (I.subschemeι y) ⧸
          (I.ideal ⟨U, hU⟩).map (X.presheaf.germ U (I.subschemeι y) hyU).hom) := by
  have hsurj := I.subschemeι.stalkMap_surjective y
  have : RingHomSurjective (I.subschemeι.stalkMap y).hom := ⟨hsurj⟩
  let eRing := RingHom.quotientKerEquivOfSurjective hsurj
  let lmap : (X.presheaf.stalk (I.subschemeι y) ⧸ RingHom.ker (I.subschemeι.stalkMap y).hom) →ₛₗ[
      (I.subschemeι.stalkMap y).hom] I.subscheme.presheaf.stalk y :=
    { toFun := eRing, map_add' := eRing.map_add,
      map_smul' := fun r q ↦ by
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective q
        change eRing (Ideal.Quotient.mk _ (r * b)) = _; rw [map_mul, map_mul]; rfl }
  rw [← LinearMap.length_eq_of_bijective lmap eRing.bijective, ker_subschemeι_stalkMap I hU y hyU]

/-- When `K.ideal U = Ideal.span {c}` on `U : W.affineOpens`, the germ of `c` at `w ∈ U` lies in
`maximalIdeal (W.presheaf.stalk w)` if and only if `w ∈ K.support`. -/
theorem germ_mem_maximalIdeal_iff_mem_support {W : Scheme.{u}} {K : W.IdealSheafData}
    {U : W.affineOpens} {w : W} (hwU : w ∈ U.1) {c : Γ(W, U)} (hcU : K.ideal U = Ideal.span {c}) :
    W.presheaf.germ U.1 w hwU c ∈ maximalIdeal (W.presheaf.stalk w) ↔
      w ∈ (K.support : Set W) := by
  change ¬ IsUnit (W.presheaf.germ U.1 w hwU c) ↔ w ∈ K.support
  rw [← W.mem_basicOpen c w hwU, K.mem_support_iff_of_mem (U := U) hwU]
  refine ⟨fun hnb ↦ (W.mem_zeroLocus_iff _ w).mpr fun x hx hwx ↦ ?_, fun hz hwb ↦
    (W.mem_zeroLocus_iff _ w).mp hz c (hcU ▸ Ideal.mem_span_singleton_self c) hwb⟩
  obtain ⟨d, rfl⟩ := Ideal.mem_span_singleton.mp (hcU ▸ hx)
  rw [W.basicOpen_mul] at hwx; exact hnb hwx.1

/-- Outside `K.support`, a local principal generator `c` of `K.ideal U` has invertible stalk
germ. -/
theorem isUnit_germ_of_notMem_support {W : Scheme.{u}} {K : W.IdealSheafData}
    {U : W.affineOpens} {w : W} (hwU : w ∈ U.1) {c : Γ(W, U)} (hcU : K.ideal U = Ideal.span {c})
    (hw : w ∉ (K.support : Set W)) : IsUnit (W.presheaf.germ U.1 w hwU c) := by
  rw [← germ_mem_maximalIdeal_iff_mem_support hwU hcU, mem_maximalIdeal, mem_nonunits_iff,
    not_not] at hw
  exact hw

/-- On a Noetherian integral scheme `V`, the fundamental subscheme cycle `subschemeCycle J` of an
effective Cartier ideal sheaf `J` equals the Weil divisor cycle of `hJ.toCartierDivisor`. -/
theorem IsEffectiveCartier.subschemeCycle_eq_toAlgebraicCycle_toWeilDivisor
    {V : Scheme.{u}} [IsIntegral V] [IsNoetherian V]
    {J : V.IdealSheafData} (hJ : J.IsEffectiveCartier) :
    AlgebraicCycle.subschemeCycle J =
      SchemeWeilDivisor.toAlgebraicCycle
        (Scheme.CartierDivisor.toWeilDivisor hJ.toCartierDivisor) := by
  ext x
  obtain ⟨U, hxU, a, -, hUa⟩ := (Scheme.IdealSheafData.isEffectiveCartier_iff J).mp hJ x
  have : Nonempty U.1 := ⟨⟨x, hxU⟩⟩
  let f : V.functionFieldˣ := Units.mk0 (V.germToFunctionField U.1 a)
    (hJ.germToFunctionField_ne_zero_of_ideal_eq_span hUa)
  have hres := hJ.toCartierDivisor_restrict_of_ideal_eq_span U hUa
  by_cases hx : x ∈ (J.support : Set V)
  · obtain ⟨y, rfl⟩ : x ∈ Set.range J.subschemeι := by rwa [J.range_subschemeι]
    rw [AlgebraicCycle.subschemeCycle_apply_subschemeι]
    have hcoht_iff : coheight y = 0 ↔ coheight (J.subschemeι y) = 1 := by
      have hdim := ringKrullDim_stalk_eq_coheight y
      exact ⟨fun hy0 ↦ (hJ.coheight_subschemeι_eq_one_iff y).mpr (by rw [hdim, hy0]; rfl),
        fun hx1 ↦ by
          have h0 := (hJ.coheight_subschemeι_eq_one_iff y).mp hx1
          rw [hdim] at h0; exact_mod_cast h0⟩
    by_cases hx1 : coheight (J.subschemeι y) = 1
    · rw [Scheme.geometricMultiplicity_of_coheight_eq_zero (hcoht_iff.mpr hx1),
        length_stalk_subscheme_eq J U.2 y hxU, hUa, Ideal.map_span, Set.image_singleton]
      let y1 : CodimensionOnePoint V := ⟨J.subschemeι y, hx1⟩
      change _ = SchemeWeilDivisor.toAlgebraicCycle
        (Scheme.CartierDivisor.toWeilDivisor hJ.toCartierDivisor) y1
      rw [SchemeWeilDivisor.toAlgebraicCycle_apply]
      change _ = WeilDivisor.coeff (Scheme.CartierDivisor.toWeilDivisor hJ.toCartierDivisor) y1
      rw [Scheme.CartierDivisor.coeff_toWeilDivisor_eq_ord hJ.toCartierDivisor y1 hxU f hres.symm,
        show (f : V.functionField) = algebraMap _ _ (V.presheaf.germ U.1 _ hxU a) from
          (V.algebraMap_germ_eq_germToFunctionField hxU a).symm,
        Scheme.ord_algebraMap_stalk hx1, Ring.ord]
    · rw [Scheme.geometricMultiplicity_of_coheight_ne_zero (mt hcoht_iff.mp hx1), Nat.cast_zero,
        SchemeWeilDivisor.toAlgebraicCycle_apply_of_coheight_ne_one _ _ hx1]
  · rw [AlgebraicCycle.subschemeCycle_apply_of_notMem_support J hx]
    by_cases hx1 : coheight x = 1
    · let x1 : CodimensionOnePoint V := ⟨x, hx1⟩
      change 0 = SchemeWeilDivisor.toAlgebraicCycle
        (Scheme.CartierDivisor.toWeilDivisor hJ.toCartierDivisor) x1
      rw [SchemeWeilDivisor.toAlgebraicCycle_apply]
      change 0 = WeilDivisor.coeff (Scheme.CartierDivisor.toWeilDivisor hJ.toCartierDivisor) x1
      have : Ring.KrullDimLE 1 (V.presheaf.stalk x) := krullDimLE_of_coheight_le hx1.le
      rw [Scheme.CartierDivisor.coeff_toWeilDivisor_eq_ord hJ.toCartierDivisor x1 hxU f hres.symm,
        show (f : V.functionField) = algebraMap _ _ (V.presheaf.germ U.1 x hxU a) from
          (V.algebraMap_germ_eq_germToFunctionField hxU a).symm,
        Scheme.ord_algebraMap_stalk hx1,
        (TauCeti.Ring.ord_eq_zero_iff _).mpr (isUnit_germ_of_notMem_support hxU hUa hx),
        ENat.toNat_zero, Nat.cast_zero]
    · rw [SchemeWeilDivisor.toAlgebraicCycle_apply_of_coheight_ne_one _ _ hx1]

end AlgebraicGeometry.Scheme.IdealSheafData

/-! ### 2. First Chern Intersection with Integral Subschemes, Cycles, and Chow Groups -/

namespace TauCeti.AlgebraicGeometry.LineBundleClass

private noncomputable abbrev closureSubscheme (X : Scheme.{u}) (x : X) : X.IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal ⟨closure {x}, isClosed_closure⟩

section Definitions

variable (κ : Type u) [Field κ] {X : Scheme.{u}} [IsNoetherian X]
  [X.Over (Spec (.of κ))] [LocallyOfFiniteType (X ↘ Spec (.of κ))]

/-- **Intersection of a line-bundle class with an integral closed subscheme.**
For an integral closed subscheme `i : V ⟶ X` and `a : LineBundleClass X`, if `genericPoint V` lies
in `pointsOfDimension V k`, choose a Cartier divisor `D_V` on `V` representing `pullback i a` and
push its `(k - 1)`-cycle class forward along `i`; otherwise return `0`. -/
noncomputable def intersectIntegralSubscheme {V : Scheme.{u}} [IsIntegral V]
    (i : V ⟶ X) [IsClosedImmersion i] (a : LineBundleClass X) (k : ℤ) :
    ChowGroup X (k - 1) := by
  classical
  have : IsNoetherian V := isNoetherian_of_closedImmersion i
  exact if hV : genericPoint V ∈ pointsOfDimension V k then
    let DV := (Scheme.CartierDivisor.toLineBundleClass_surjective (pullback i a)).choose
    ChowGroup.pushforward i (cycleClass ⟨SchemeWeilDivisor.toAlgebraicCycle
      (Scheme.CartierDivisor.toWeilDivisor DV), toAlgebraicCycle_mem_cyclesOfDimension κ i hV _⟩)
  else 0

/-- Definitional unfolding of `intersectIntegralSubscheme κ i a k` by dimension case split on
`genericPoint V ∈ pointsOfDimension V k`. -/
lemma intersectIntegralSubscheme_def {V : Scheme.{u}} [IsIntegral V]
    (i : V ⟶ X) [IsClosedImmersion i] (a : LineBundleClass X) (k : ℤ)
    [Decidable (genericPoint V ∈ pointsOfDimension V k)] :
    have : IsNoetherian V := isNoetherian_of_closedImmersion i
    intersectIntegralSubscheme κ i a k =
      if hV : genericPoint V ∈ pointsOfDimension V k then
        let DV := (Scheme.CartierDivisor.toLineBundleClass_surjective (pullback i a)).choose
        ChowGroup.pushforward i (cycleClass ⟨SchemeWeilDivisor.toAlgebraicCycle
          (Scheme.CartierDivisor.toWeilDivisor DV),
          toAlgebraicCycle_mem_cyclesOfDimension κ i hV _⟩)
      else 0 := by
  unfold intersectIntegralSubscheme
  by_cases hV : genericPoint V ∈ pointsOfDimension V k <;> simp [hV]

/-- When `genericPoint V ∉ pointsOfDimension V k`, `intersectIntegralSubscheme κ i a k = 0`. -/
@[simp, grind =]
theorem intersectIntegralSubscheme_of_notMem {V : Scheme.{u}} [IsIntegral V]
    (i : V ⟶ X) [IsClosedImmersion i] (a : LineBundleClass X) {k : ℤ}
    (hV : genericPoint V ∉ pointsOfDimension V k) :
    intersectIntegralSubscheme κ i a k = 0 := by unfold intersectIntegralSubscheme; simp [hV]

/-- **Independence of Cartier representative.** On an integral closed subscheme `i : V ⟶ X` of
dimension `k`, `intersectIntegralSubscheme κ i a k` is computed by *any* Cartier divisor
`DV : Scheme.CartierDivisor V` satisfying `DV.toLineBundleClass = pullback i a`. -/
theorem intersectIntegralSubscheme_eq_of_toLineBundleClass_eq {V : Scheme.{u}} [IsIntegral V]
    (i : V ⟶ X) [IsClosedImmersion i] (a : LineBundleClass X) {k : ℤ}
    (hV : genericPoint V ∈ pointsOfDimension V k) (DV : Scheme.CartierDivisor V)
    (hDV : DV.toLineBundleClass = pullback i a) :
    have : IsNoetherian V := isNoetherian_of_closedImmersion i
    intersectIntegralSubscheme κ i a k =
      ChowGroup.pushforward i (cycleClass ⟨SchemeWeilDivisor.toAlgebraicCycle
        (Scheme.CartierDivisor.toWeilDivisor DV),
        toAlgebraicCycle_mem_cyclesOfDimension κ i hV _⟩) := by
  intro _
  unfold intersectIntegralSubscheme; rw [dite_eq_left hV]; dsimp only
  set EV := (Scheme.CartierDivisor.toLineBundleClass_surjective (pullback i a)).choose
  have hEV := (Scheme.CartierDivisor.toLineBundleClass_surjective (pullback i a)).choose_spec
  obtain ⟨r, hr⟩ := Scheme.CartierDivisor.toLineBundleClass_eq_iff.mp (hEV.trans hDV.symm)
  congr 1; rw [cycleClass_eq_cycleClass_iff]
  refine mem_ratEquiv_of_coe_eq_map_div (𝟙 V) (by simpa using hV) r ?_
  change SchemeWeilDivisor.toAlgebraicCycle (Scheme.CartierDivisor.toWeilDivisor EV) -
      SchemeWeilDivisor.toAlgebraicCycle (Scheme.CartierDivisor.toWeilDivisor DV) =
    AlgebraicCycle.map (𝟙 V) height height (TauCeti.AlgebraicGeometry.AlgebraicCycle.div r)
  rw [AlgebraicCycle.map_id, ← map_sub, ← Scheme.CartierDivisor.toWeilDivisorHom_apply,
    ← Scheme.CartierDivisor.toWeilDivisorHom_apply, ← map_sub, ← hr,
    Scheme.CartierDivisor.toWeilDivisorHom_apply, show r = (Additive.ofMul r).toMul from rfl,
    Scheme.CartierDivisor.toWeilDivisor_principalCartierDivisor,
    TauCeti.AlgebraicGeometry.AlgebraicCycle.toAlgebraicCycle_principalDivisor]
  rfl

/-- Intersecting `1 : LineBundleClass X` with any integral closed subscheme gives `0`. -/
@[simp, grind =]
theorem intersectIntegralSubscheme_one {V : Scheme.{u}} [IsIntegral V]
    (i : V ⟶ X) [IsClosedImmersion i] (k : ℤ) :
    intersectIntegralSubscheme κ i (1 : LineBundleClass X) k = 0 := by
  have : IsNoetherian V := isNoetherian_of_closedImmersion i
  by_cases hV : genericPoint V ∈ pointsOfDimension V k
  · rw [intersectIntegralSubscheme_eq_of_toLineBundleClass_eq κ i 1 hV 0 (by simp)]
    have h0 : (⟨SchemeWeilDivisor.toAlgebraicCycle
        (Scheme.CartierDivisor.toWeilDivisor (0 : Scheme.CartierDivisor V)),
        toAlgebraicCycle_mem_cyclesOfDimension κ i hV _⟩ : cyclesOfDimension V (k - 1)) = 0 := by
      apply Subtype.ext
      change SchemeWeilDivisor.toAlgebraicCycle (Scheme.CartierDivisor.toWeilDivisor 0) = 0
      rw [← Scheme.CartierDivisor.toWeilDivisorHom_apply, map_zero, map_zero]
    rw [h0, map_zero, map_zero]
  · exact intersectIntegralSubscheme_of_notMem κ i 1 hV

/-- Additivity `(a * b) · [V]_X = a · [V]_X + b · [V]_X` on integral closed subschemes. -/
@[simp, grind =]
theorem intersectIntegralSubscheme_mul {V : Scheme.{u}} [IsIntegral V]
    (i : V ⟶ X) [IsClosedImmersion i] (a b : LineBundleClass X) (k : ℤ) :
    intersectIntegralSubscheme κ i (a * b) k =
      intersectIntegralSubscheme κ i a k + intersectIntegralSubscheme κ i b k := by
  have : IsNoetherian V := isNoetherian_of_closedImmersion i
  by_cases hV : genericPoint V ∈ pointsOfDimension V k
  · obtain ⟨DA, hDA⟩ := Scheme.CartierDivisor.toLineBundleClass_surjective (pullback i a)
    obtain ⟨DB, hDB⟩ := Scheme.CartierDivisor.toLineBundleClass_surjective (pullback i b)
    have hDAB : (DA + DB).toLineBundleClass = pullback i (a * b) := by
      rw [Scheme.CartierDivisor.toLineBundleClass_add, hDA, hDB, pullback_mul]
    rw [intersectIntegralSubscheme_eq_of_toLineBundleClass_eq κ i (a * b) hV (DA + DB) hDAB,
      intersectIntegralSubscheme_eq_of_toLineBundleClass_eq κ i a hV DA hDA,
      intersectIntegralSubscheme_eq_of_toLineBundleClass_eq κ i b hV DB hDB, ← map_add, ← map_add]
    congr 2; apply Subtype.ext
    change SchemeWeilDivisor.toAlgebraicCycle (Scheme.CartierDivisor.toWeilDivisor (DA + DB)) =
      SchemeWeilDivisor.toAlgebraicCycle (Scheme.CartierDivisor.toWeilDivisor DA) +
        SchemeWeilDivisor.toAlgebraicCycle (Scheme.CartierDivisor.toWeilDivisor DB)
    rw [← Scheme.CartierDivisor.toWeilDivisorHom_apply,
      ← Scheme.CartierDivisor.toWeilDivisorHom_apply,
      ← Scheme.CartierDivisor.toWeilDivisorHom_apply, map_add, map_add]
  · simp [hV]

/-- Inversion law `(a⁻¹) · [V]_X = -(a · [V]_X)` on integral closed subschemes. -/
@[simp, grind =]
theorem intersectIntegralSubscheme_inv {V : Scheme.{u}} [IsIntegral V]
    (i : V ⟶ X) [IsClosedImmersion i] (a : LineBundleClass X) (k : ℤ) :
    intersectIntegralSubscheme κ i a⁻¹ k = -intersectIntegralSubscheme κ i a k :=
  eq_neg_of_add_eq_zero_left <| by
    rw [← intersectIntegralSubscheme_mul, inv_mul_cancel, intersectIntegralSubscheme_one]

/-- Transport of `intersectIntegralSubscheme` across an isomorphism of integral closed subschemes
over `X`. -/
theorem intersectIntegralSubscheme_congr_iso {V W : Scheme.{u}} [IsIntegral V] [IsIntegral W]
    (e : V ≅ W) (iV : V ⟶ X) (iW : W ⟶ X) [IsClosedImmersion iV] [IsClosedImmersion iW]
    (he : e.hom ≫ iW = iV) (a : LineBundleClass X) (k : ℤ) :
    intersectIntegralSubscheme κ iV a k = intersectIntegralSubscheme κ iW a k := by
  have : IsNoetherian V := isNoetherian_of_closedImmersion iV
  have : IsNoetherian W := isNoetherian_of_closedImmersion iW
  have hmem_iff : genericPoint V ∈ pointsOfDimension V k ↔
      genericPoint W ∈ pointsOfDimension W k := by
    rw [mem_pointsOfDimension, mem_pointsOfDimension, ← e.hom.genericPoint_eq_of_isDominant,
      Scheme.Hom.height_apply_eq_height e.hom]
  by_cases hW : genericPoint W ∈ pointsOfDimension W k
  · have hV : genericPoint V ∈ pointsOfDimension V k := hmem_iff.mpr hW
    obtain ⟨DW, hDW⟩ := Scheme.CartierDivisor.toLineBundleClass_surjective (pullback iW a)
    let DV := Scheme.CartierDivisor.pullback e.hom DW
    have hDV : DV.toLineBundleClass = pullback iV a := by
      rw [← Scheme.CartierDivisor.toLineBundleClass_pullback, hDW, ← he, pullback_comp]
    rw [intersectIntegralSubscheme_eq_of_toLineBundleClass_eq κ iV a hV DV hDV,
      intersectIntegralSubscheme_eq_of_toLineBundleClass_eq κ iW a hW DW hDW]
    have hpf : ChowGroup.pushforward (k := k - 1) iV =
        ChowGroup.pushforward (k := k - 1) (e.hom ≫ iW) := by subst he; rfl
    rw [hpf, ChowGroup.pushforward_comp, AddMonoidHom.comp_apply, ChowGroup.pushforward_cycleClass]
    congr 2; apply Subtype.ext; ext w
    obtain ⟨v, rfl⟩ := e.hom.surjective w
    rw [cyclesPushforward_apply]
    by_cases hv : coheight v = 1
    · have hw : coheight (e.hom v) = 1 := (coheight_eq_of_isOpenImmersion e.hom).trans hv
      let v1 : CodimensionOnePoint V := ⟨v, hv⟩; let w1 : CodimensionOnePoint W := ⟨e.hom v, hw⟩
      change SchemeWeilDivisor.toAlgebraicCycle (Scheme.CartierDivisor.toWeilDivisor DV) v1 =
        SchemeWeilDivisor.toAlgebraicCycle (Scheme.CartierDivisor.toWeilDivisor DW) w1
      rw [SchemeWeilDivisor.toAlgebraicCycle_apply, SchemeWeilDivisor.toAlgebraicCycle_apply]
      obtain ⟨g, hg⟩ := DW.exists_isLocalEquationAt (e.hom v)
      obtain ⟨U, hU, hgU⟩ := Scheme.CartierDivisor.isLocalEquationAt_iff.mp hg
      have : Nonempty U := ⟨⟨e.hom v, hU⟩⟩; have : Nonempty (e.hom ⁻¹ᵁ U) := ⟨⟨v, hU⟩⟩
      change WeilDivisor.coeff (Scheme.CartierDivisor.toWeilDivisor DV) v1 =
        WeilDivisor.coeff (Scheme.CartierDivisor.toWeilDivisor DW) w1
      rw [Scheme.CartierDivisor.coeff_toWeilDivisor_eq_ord DV v1 hU _
          (Scheme.CartierDivisor.pullback_restrict_rationalUnitClass e.hom hgU),
        Scheme.CartierDivisor.coeff_toWeilDivisor_eq_ord DW w1 hU g hgU, Units.coe_map]
      exact Scheme.ord_functionFieldMap e.hom (g : W.functionField) v
    · rw [SchemeWeilDivisor.toAlgebraicCycle_apply_of_coheight_ne_one _ _ hv,
        SchemeWeilDivisor.toAlgebraicCycle_apply_of_coheight_ne_one _ _
          (by rwa [coheight_eq_of_isOpenImmersion e.hom])]
  · rw [intersectIntegralSubscheme_of_notMem κ iV a (mt hmem_iff.mp hW),
      intersectIntegralSubscheme_of_notMem κ iW a hW]

/-- **Cycle-to-Chow first Chern operator** `c₁(a) ∩_cyc (-) : Z_k(X) →+ CH_{k-1}(X)`, extending
`x ↦ a · [V(x)]_X` by `ℤ`-linearity across `x ∈ pointsOfDimension X k`. -/
@[expose] noncomputable def intersectCycle (a : LineBundleClass X) (k : ℤ) :
    cyclesOfDimension X k →+ ChowGroup X (k - 1) where
  toFun α := ∑ᶠ x : X, (α : AlgebraicCycle X ℤ) x •
    intersectIntegralSubscheme κ
      (Scheme.IdealSheafData.vanishingIdeal ⟨closure {x}, isClosed_closure⟩).subschemeι a k
  map_zero' := by simp
  map_add' α β := by
    have hfin (γ : cyclesOfDimension X k) :
        (Function.support fun x : X ↦ (γ : AlgebraicCycle X ℤ) x •
          intersectIntegralSubscheme κ
      (Scheme.IdealSheafData.vanishingIdeal
        ⟨closure {x}, isClosed_closure⟩).subschemeι a k).Finite :=
      (Function.locallyFinsupp.finite_support (γ : AlgebraicCycle X ℤ)).subset fun x hx h0 ↦
        hx (by simp [h0])
    simp only [AddSubgroup.coe_add, Function.locallyFinsuppWithin.coe_add, Pi.add_apply, add_smul]
    exact finsum_add_distrib (hfin α) (hfin β)

/-- Definitional unfolding of `intersectCycle κ a k α` as a finite sum over `x : X`. -/
lemma intersectCycle_def (a : LineBundleClass X) (k : ℤ) (α : cyclesOfDimension X k) :
    intersectCycle κ a k α = ∑ᶠ x : X, (α : AlgebraicCycle X ℤ) x •
      intersectIntegralSubscheme κ
        (Scheme.IdealSheafData.vanishingIdeal ⟨closure {x}, isClosed_closure⟩).subschemeι a k := rfl

/-- Evaluation formula for `intersectCycle κ a k α` on a `k`-cycle `α`. -/
lemma intersectCycle_apply (a : LineBundleClass X) (k : ℤ) (α : cyclesOfDimension X k) :
    intersectCycle κ a k α = ∑ᶠ x : X, (α : AlgebraicCycle X ℤ) x •
      intersectIntegralSubscheme κ
        (Scheme.IdealSheafData.vanishingIdeal ⟨closure {x}, isClosed_closure⟩).subschemeι a k := rfl

/-- Evaluating `intersectCycle` on a prime cycle `[x]` of dimension `k` yields `a · [V(x)]_X`. -/
@[simp, grind =]
theorem intersectCycle_primeCycle (a : LineBundleClass X) {k : ℤ} {x : X}
    (hx : x ∈ pointsOfDimension X k) :
    intersectCycle κ a k
      ⟨AlgebraicCycle.primeCycle x, AlgebraicCycle.primeCycle_mem_cyclesOfDimension_iff.mpr hx⟩ =
    intersectIntegralSubscheme κ
      (Scheme.IdealSheafData.vanishingIdeal ⟨closure {x}, isClosed_closure⟩).subschemeι a k := by
  rw [intersectCycle_def, finsum_eq_sum_of_support_subset _ (s := {x}) (fun z hz ↦ ?_),
    Finset.sum_singleton, AlgebraicCycle.primeCycle_apply_self, one_smul]
  rw [Finset.coe_singleton, Set.mem_singleton_iff]
  by_contra hzx; exact hz (by simp [AlgebraicCycle.primeCycle_apply_of_ne hzx])

/-- Evaluating `intersectCycle` on `[V]_X` for an integral closed subscheme `i : V ⟶ X` of
dimension `k` recovers `intersectIntegralSubscheme κ i a k`. -/
theorem intersectCycle_ofIntegralSubscheme {V : Scheme.{u}} [IsIntegral V]
    (i : V ⟶ X) [IsClosedImmersion i] (a : LineBundleClass X) {k : ℤ}
    (hV : genericPoint V ∈ pointsOfDimension V k)
    (hmem : AlgebraicCycle.ofIntegralSubscheme i ∈ cyclesOfDimension X k) :
    intersectCycle κ a k ⟨AlgebraicCycle.ofIntegralSubscheme i, hmem⟩ =
      intersectIntegralSubscheme κ i a k := by
  have hx : i (genericPoint V) ∈ pointsOfDimension X k := by
    rwa [mem_pointsOfDimension, Scheme.Hom.height_apply_eq_height, ← mem_pointsOfDimension]
  rw [show (⟨AlgebraicCycle.ofIntegralSubscheme i, hmem⟩ : cyclesOfDimension X k) =
      ⟨AlgebraicCycle.primeCycle (i (genericPoint V)),
        AlgebraicCycle.primeCycle_mem_cyclesOfDimension_iff.mpr hx⟩ from
      Subtype.ext (AlgebraicCycle.ofIntegralSubscheme_eq_primeCycle i),
    intersectCycle_primeCycle κ a hx]
  set Z := closureSubscheme X (i (genericPoint V))
  have hrange : Set.range i = closure {i (genericPoint V)} := by
    refine subset_antisymm ?_ (i.isClosedEmbedding.isClosed_range.closure_subset_iff.mpr
      (Set.singleton_subset_iff.mpr ⟨genericPoint V, rfl⟩))
    rintro _ ⟨v, rfl⟩
    exact ((genericPoint_specializes v).map i.continuous).mem_closed isClosed_closure
      (subset_closure rfl)
  have hker : Z.subschemeι.ker ≤ i.ker := by
    rw [Scheme.IdealSheafData.ker_subschemeι]
    exact Scheme.IdealSheafData.vanishingIdeal_le_ker_of_range_subset i hrange.subset
  let f : V ⟶ Z.subscheme := IsClosedImmersion.lift Z.subschemeι i hker
  have hfac : f ≫ Z.subschemeι = i := IsClosedImmersion.lift_fac Z.subschemeι i hker
  have : IsClosedImmersion f := by
    have : IsClosedImmersion (f ≫ Z.subschemeι) := hfac.symm ▸ inferInstance
    exact IsClosedImmersion.of_comp f Z.subschemeι
  have : Surjective f := ⟨fun z ↦ by
    have hmem' : Z.subschemeι z ∈ Set.range Z.subschemeι := ⟨z, rfl⟩
    rw [Z.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal, Closeds.coe_mk,
      ← hrange] at hmem'
    obtain ⟨v, hv⟩ := hmem'
    exact ⟨v, Z.subschemeι.isClosedEmbedding.injective (by rw [← Scheme.Hom.comp_apply, hfac, hv])⟩⟩
  have : IsIso f := isIso_of_isClosedImmersion_of_surjective f
  exact (intersectIntegralSubscheme_congr_iso κ (asIso f) i Z.subschemeι hfac a k).symm

/-- `c₁(1) ∩_cyc α = 0`. -/
@[simp, grind =]
theorem intersectCycle_one (k : ℤ) (α : cyclesOfDimension X k) :
    intersectCycle κ (1 : LineBundleClass X) k α = 0 := by simp [intersectCycle_def]

/-- `c₁(a * b) ∩_cyc α = c₁(a) ∩_cyc α + c₁(b) ∩_cyc α`. -/
@[simp, grind =]
theorem intersectCycle_mul (a b : LineBundleClass X) (k : ℤ) (α : cyclesOfDimension X k) :
    intersectCycle κ (a * b) k α = intersectCycle κ a k α + intersectCycle κ b k α := by
  have hfin (c : LineBundleClass X) :
      (Function.support fun x : X ↦ (α : AlgebraicCycle X ℤ) x •
        intersectIntegralSubscheme κ (closureSubscheme X x).subschemeι c k).Finite :=
    (Function.locallyFinsupp.finite_support (α : AlgebraicCycle X ℤ)).subset fun x hx h0 ↦
      hx (by simp [h0])
  simp only [intersectCycle_def, intersectIntegralSubscheme_mul, smul_add]
  exact finsum_add_distrib (hfin a) (hfin b)

/-- `c₁(a⁻¹) ∩_cyc α = -(c₁(a) ∩_cyc α)`. -/
@[simp, grind =]
theorem intersectCycle_inv (a : LineBundleClass X) (k : ℤ) (α : cyclesOfDimension X k) :
    intersectCycle κ a⁻¹ k α = -intersectCycle κ a k α :=
  eq_neg_of_add_eq_zero_left <| by rw [← intersectCycle_mul, inv_mul_cancel, intersectCycle_one]

/-- Bundled homomorphism `Additive (Pic X) →+ (Z_k(X) →+ CH_{k-1}(X))`. -/
@[expose] noncomputable def intersectCycleHom (k : ℤ) :
    Additive (LineBundleClass X) →+ cyclesOfDimension X k →+ ChowGroup X (k - 1) where
  toFun a := intersectCycle κ a.toMul k
  map_zero' := by ext α; exact intersectCycle_one κ k α
  map_add' a b := by ext α; exact intersectCycle_mul κ a.toMul b.toMul k α

/-- Definitional unfolding of `intersectCycleHom κ k a` as `intersectCycle κ a.toMul k`. -/
lemma intersectCycleHom_def (k : ℤ) (a : Additive (LineBundleClass X)) :
    intersectCycleHom κ (X := X) k a = intersectCycle κ a.toMul k := rfl

/-- Pointwise evaluation of `intersectCycleHom κ k a α`. -/
@[simp, grind =]
lemma intersectCycleHom_apply (k : ℤ) (a : Additive (LineBundleClass X))
    (α : cyclesOfDimension X k) :
    intersectCycleHom κ k a α = intersectCycle κ a.toMul k α := rfl

/-- **Rational-equivalence compatibility in dimension `k`.** A Picard class `a : LineBundleClass X`
is rationally compatible in dimension `k` if `RatEquiv X k ≤ (intersectCycle κ a k).ker`. -/
@[expose] def IsRatCompatible (a : LineBundleClass X) (k : ℤ) : Prop :=
  RatEquiv X k ≤ (intersectCycle κ a k).ker

/-- Definitional unfolding of `IsRatCompatible κ a k` as subgroup containment in the kernel. -/
lemma isRatCompatible_def (a : LineBundleClass X) (k : ℤ) :
    IsRatCompatible κ a k = (RatEquiv X k ≤ (intersectCycle κ a k).ker) := rfl

/-- Elementwise characterization of `IsRatCompatible κ a k`: `intersectCycle κ a k` vanishes on
every `k`-cycle in `RatEquiv X k`. -/
@[simp, grind =]
theorem isRatCompatible_iff (a : LineBundleClass X) (k : ℤ) :
    IsRatCompatible κ a k ↔ ∀ α ∈ RatEquiv X k, intersectCycle κ a k α = 0 := Iff.rfl

/-- The trivial line-bundle class `1` is rationally compatible in every dimension `k`. -/
theorem isRatCompatible_one (k : ℤ) : IsRatCompatible κ (1 : LineBundleClass X) k :=
  fun α _ ↦ intersectCycle_one κ k α

/-- Rationally compatible classes in dimension `k` are closed under multiplication in `Pic(X)`. -/
theorem IsRatCompatible.mul {a b : LineBundleClass X} {k : ℤ}
    (ha : IsRatCompatible κ a k) (hb : IsRatCompatible κ b k) :
    IsRatCompatible κ (a * b) k := fun α hα ↦ by
  rw [AddMonoidHom.mem_ker, intersectCycle_mul, ha hα, hb hα, add_zero]

/-- Rationally compatible classes in dimension `k` are closed under inversion in `Pic(X)`. -/
theorem IsRatCompatible.inv {a : LineBundleClass X} {k : ℤ} (ha : IsRatCompatible κ a k) :
    IsRatCompatible κ a⁻¹ k := fun α hα ↦ by
  rw [AddMonoidHom.mem_ker, intersectCycle_inv, ha hα, neg_zero]

variable (X) in
/-- The subgroup of `LineBundleClass X` of classes rationally compatible in dimension `k`. -/
def ratCompatibleSubgroup (k : ℤ) : Subgroup (LineBundleClass X) where
  carrier := {a | IsRatCompatible κ a k}
  one_mem' := isRatCompatible_one κ k
  mul_mem' ha hb := ha.mul κ hb
  inv_mem' ha := ha.inv κ

/-- Membership criterion for `ratCompatibleSubgroup κ X k`. -/
@[simp, grind =]
lemma mem_ratCompatibleSubgroup_iff {a : LineBundleClass X} {k : ℤ} :
    a ∈ ratCompatibleSubgroup κ X k ↔ IsRatCompatible κ a k := Iff.rfl

variable {κ} in
/-- **Chow-level first Chern class operator** `c₁(a) ∩ (-) : CH_k(X) →+ CH_{k-1}(X)` descended from
`intersectCycle` whenever `a` is rationally compatible in dimension `k`. -/
@[expose] noncomputable def chernOneCap {a : LineBundleClass X} {k : ℤ}
    (ha : IsRatCompatible κ a k) : ChowGroup X k →+ ChowGroup X (k - 1) :=
  ChowGroup.lift (intersectCycle κ a k) ha

/-- Definitional unfolding of `chernOneCap ha` as `ChowGroup.lift (intersectCycle κ a k) ha`. -/
lemma chernOneCap_def {a : LineBundleClass X} {k : ℤ} (ha : IsRatCompatible κ a k) :
    chernOneCap ha = ChowGroup.lift (intersectCycle κ a k) ha := rfl

/-- Evaluating `chernOneCap ha` on the rational-equivalence class `[α]` of a `k`-cycle `α` recovers
`intersectCycle κ a k α`. -/
@[simp, grind =]
theorem chernOneCap_cycleClass {a : LineBundleClass X} {k : ℤ} (ha : IsRatCompatible κ a k)
    (α : cyclesOfDimension X k) :
    chernOneCap ha (cycleClass α) = intersectCycle κ a k α :=
  ChowGroup.lift_cycleClass _ _ α

end Definitions

end TauCeti.AlgebraicGeometry.LineBundleClass

namespace TauCeti.AlgebraicGeometry.Scheme.CartierDivisor

section CartierPairing

variable (κ : Type u) [Field κ] {X : Scheme.{u}} [IsNoetherian X] [IsIntegral X]
  [X.Over (Spec (.of κ))] [LocallyOfFiniteType (X ↘ Spec (.of κ))]

/-- **Cartier divisor cycle intersection operator** `D ·_cyc α := c₁([𝒪_X(D)]) ∩_cyc α` on a
Noetherian integral scheme `X` over `Spec (.of κ)`. -/
@[expose] noncomputable def intersectCycle (D : CartierDivisor X) (k : ℤ) :
    cyclesOfDimension X k →+ ChowGroup X (k - 1) :=
  LineBundleClass.intersectCycle κ D.toLineBundleClass k

/-- Definitional unfolding of `CartierDivisor.intersectCycle κ D k` via `D.toLineBundleClass`. -/
lemma intersectCycle_def (D : CartierDivisor X) (k : ℤ) :
    intersectCycle κ D k = LineBundleClass.intersectCycle κ D.toLineBundleClass k := rfl

/-- Pointwise evaluation of `CartierDivisor.intersectCycle κ D k α` via `D.toLineBundleClass`. -/
lemma intersectCycle_apply (D : CartierDivisor X) (k : ℤ) (α : cyclesOfDimension X k) :
    intersectCycle κ D k α = LineBundleClass.intersectCycle κ D.toLineBundleClass k α := rfl

/-- Every principal Cartier divisor `principalCartierDivisor X r` satisfies `D ·_cyc α = 0`. -/
@[simp, grind =]
theorem intersectCycle_principalCartierDivisor (r : X.functionFieldˣ) (k : ℤ)
    (α : cyclesOfDimension X k) :
    intersectCycle κ (Scheme.principalCartierDivisor X r) k α = 0 := by
  rw [intersectCycle_apply, toLineBundleClass_principalCartierDivisor,
    LineBundleClass.intersectCycle_one]

end CartierPairing

end TauCeti.AlgebraicGeometry.Scheme.CartierDivisor

/-! ### 3. Proper Intersection with Effective Cartier Divisors and Top-Dimensional Comparison -/

namespace AlgebraicGeometry.Scheme.IdealSheafData.IsEffectiveCartier

section EffectiveProper

variable (κ : Type u) [Field κ] {X V : Scheme.{u}} [IsNoetherian X]
  [X.Over (Spec (.of κ))] [LocallyOfFiniteType (X ↘ Spec (.of κ))]
  [IsLocallyNoetherian V] [IsIntegral V] (i : V ⟶ X) [IsClosedImmersion i]

include κ in
/-- On an integral closed subscheme `i : V ⟶ X` of dimension `k`, the subscheme cycle
`[V(I.comap i)]_V` of an effective Cartier pullback lies in `cyclesOfDimension V (k - 1)`. -/
theorem subschemeCycle_mem_cyclesOfDimension {I : X.IdealSheafData}
    (hIV : (I.comap i).IsEffectiveCartier) {k : ℤ}
    (hV : genericPoint V ∈ pointsOfDimension V k) :
    AlgebraicCycle.subschemeCycle (I.comap i) ∈ cyclesOfDimension V (k - 1) := by
  have : IsNoetherian V := isNoetherian_of_closedImmersion i
  rw [hIV.subschemeCycle_eq_toAlgebraicCycle_toWeilDivisor]
  exact toAlgebraicCycle_mem_cyclesOfDimension κ i hV _

include κ in
/-- Pushing `[V(I.comap i)]_V` forward along `i : V ⟶ X` produces a `(k - 1)`-cycle on `X`. -/
theorem map_subschemeCycle_mem_cyclesOfDimension {I : X.IdealSheafData}
    (hIV : (I.comap i).IsEffectiveCartier) {k : ℤ}
    (hV : genericPoint V ∈ pointsOfDimension V k) :
    AlgebraicCycle.map i height height (AlgebraicCycle.subschemeCycle (I.comap i)) ∈
      cyclesOfDimension X (k - 1) := by
  rw [← coe_cyclesPushforward (i := i) ⟨_, hIV.subschemeCycle_mem_cyclesOfDimension κ i hV⟩]
  exact (cyclesPushforward i ⟨_, hIV.subschemeCycle_mem_cyclesOfDimension κ i hV⟩).2

end EffectiveProper

end AlgebraicGeometry.Scheme.IdealSheafData.IsEffectiveCartier

namespace TauCeti.AlgebraicGeometry.LineBundleClass

section EffectiveAndTop

variable (κ : Type u) [Field κ] {X : Scheme.{u}} [IsNoetherian X]
  [X.Over (Spec (.of κ))] [LocallyOfFiniteType (X ↘ Spec (.of κ))]

/-- **Proper intersection with an effective Cartier divisor.** For an integral closed subscheme
`i : V ⟶ X` of dimension `k` and `hI : I.IsEffectiveCartier` with `(I.comap i).IsEffectiveCartier`,
`[I]⁻¹ · [V]_X = [i_* [V(I.comap i)]_V]` in `CH_{k-1}(X)`. -/
theorem intersectIntegralSubscheme_inv_mk_toInvertibleSheaf {V : Scheme.{u}}
    [IsLocallyNoetherian V] [IsIntegral V]
    (i : V ⟶ X) [IsClosedImmersion i] {I : X.IdealSheafData}
    (hI : I.IsEffectiveCartier) (hIV : (I.comap i).IsEffectiveCartier) {k : ℤ}
    (hV : genericPoint V ∈ pointsOfDimension V k) :
    intersectIntegralSubscheme κ i (mk hI.toInvertibleSheaf)⁻¹ k =
      cycleClass (cyclesPushforward i ⟨AlgebraicCycle.subschemeCycle (I.comap i),
        hIV.subschemeCycle_mem_cyclesOfDimension κ i hV⟩) := by
  have : IsNoetherian V := isNoetherian_of_closedImmersion i
  have hpull : hIV.toCartierDivisor.toLineBundleClass =
      pullback i (mk hI.toInvertibleSheaf)⁻¹ := by
    rw [pullback_inv, hI.pullback_mk_toInvertibleSheaf hIV, hIV.toLineBundleClass_toCartierDivisor]
  rw [intersectIntegralSubscheme_eq_of_toLineBundleClass_eq κ i _ hV hIV.toCartierDivisor hpull,
    ChowGroup.pushforward_cycleClass]
  congr 2; exact Subtype.ext (hIV.subschemeCycle_eq_toAlgebraicCycle_toWeilDivisor).symm

include κ in
/-- On an integral scheme `X` of dimension `n : ℕ` locally of finite type over `Spec (.of κ)`,
there are no `(n + 1)`-dimensional subschemes, so `RatEquiv X (n : ℤ) = ⊥`. -/
theorem ratEquiv_top_eq_bot [IsIntegral X] {n : ℕ} (hn : topologicalKrullDim X = n) :
    RatEquiv X (n : ℤ) = ⊥ := by
  refine ratEquiv_eq_bot_of_pointsOfDimension_eq_empty X
    (Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_)
  obtain ⟨m, hm, hmn⟩ := mem_pointsOfDimension.mp hx
  have h := coheight_add_height_eq_topologicalKrullDim κ x; rw [hn, hm] at h
  have hmn' : m ≤ n := ENat.natCast_le_natCast.mp
    (le_iff_exists_add'.mpr ⟨coheight x, (WithBot.coe_inj.mp h).symm⟩)
  omega

/-- On an integral scheme `X` of dimension `n : ℕ` locally of finite type over `Spec (.of κ)`,
every `a : LineBundleClass X` is unconditionally rationally compatible in top dimension `n`. -/
theorem isRatCompatible_top [IsIntegral X] {n : ℕ} (hn : topologicalKrullDim X = n)
    (a : LineBundleClass X) : IsRatCompatible κ a (n : ℤ) := by
  rw [IsRatCompatible, ratEquiv_top_eq_bot κ hn]; exact bot_le

end EffectiveAndTop

end TauCeti.AlgebraicGeometry.LineBundleClass

namespace TauCeti.AlgebraicGeometry.Scheme.CartierDivisor

/-- **Top-dimensional compatibility with `Cl(X) ≃+ CH_{n-1}(X)`.** On a Noetherian integral scheme
`X` of dimension `n : ℕ` locally of finite type over `Spec (.of κ)`, intersecting `[X]` with a
Cartier divisor `D` agrees with the image of `[D_Weil] ∈ Cl(X)` under `classGroupEquivChowGroup`. -/
theorem intersectCycle_top_fundamentalCycle (κ : Type u) [Field κ] {X : Scheme.{u}}
    [IsNoetherian X] [IsIntegral X] [X.Over (Spec (.of κ))]
    [LocallyOfFiniteType (X ↘ Spec (.of κ))] {n : ℕ} (hn : topologicalKrullDim X = n)
    (D : CartierDivisor X) :
    intersectCycle κ D (n : ℤ) ⟨AlgebraicCycle.fundamentalCycle X,
        fundamentalCycle_mem_cyclesOfDimension κ hn⟩ =
      classGroupEquivChowGroup κ hn
        ((WeilDivisor.OrderSystem.ofScheme X).divisorClass D.toWeilDivisor) := by
  have hη : genericPoint X ∈ pointsOfDimension X (n : ℤ) :=
    (mem_pointsOfDimension_iff_eq_genericPoint κ hn).mpr rfl
  have hsub : AlgebraicCycle.ofIntegralSubscheme (𝟙 X) ∈ cyclesOfDimension X (n : ℤ) := by
    rwa [AlgebraicCycle.ofIntegralSubscheme_eq_primeCycle,
      AlgebraicCycle.primeCycle_mem_cyclesOfDimension_iff]
  rw [intersectCycle_apply, show (⟨AlgebraicCycle.fundamentalCycle X,
        fundamentalCycle_mem_cyclesOfDimension κ hn⟩ : cyclesOfDimension X (n : ℤ)) =
      ⟨AlgebraicCycle.ofIntegralSubscheme (𝟙 X), hsub⟩ from
      Subtype.ext ((AlgebraicCycle.fundamentalCycle_eq_primeCycle_of_isIntegral X).trans
        (AlgebraicCycle.ofIntegralSubscheme_eq_primeCycle (𝟙 X)).symm),
    LineBundleClass.intersectCycle_ofIntegralSubscheme κ (𝟙 X) D.toLineBundleClass hη hsub,
    LineBundleClass.intersectIntegralSubscheme_eq_of_toLineBundleClass_eq κ (𝟙 X)
      D.toLineBundleClass hη D (by simp),
    ChowGroup.pushforward_id, AddMonoidHom.id_apply, classGroupEquivChowGroup_divisorClass]
  exact congrArg cycleClass
    (Subtype.ext (coe_weilDivisorEquivCyclesOfDimension_apply κ hn D.toWeilDivisor).symm)

end TauCeti.AlgebraicGeometry.Scheme.CartierDivisor


end
