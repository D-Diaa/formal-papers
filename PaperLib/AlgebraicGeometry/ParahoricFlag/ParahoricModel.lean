/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.ParahoricFlag.MoyPrasadOpp
public import PaperLib.AlgebraicGeometry.ParahoricFlag.ParahoricBigCell
import Mathlib.Algebra.Polynomial.Laurent

/-!
# Smooth Parahoric Integral Model and Exact Identification with `P_J`

For a field `k`, a Chevalley datum `D : t.ChevalleyDatum ht`, and a rational apartment point
`x : Fin t.rank → ℚ`, we define the smooth `PowerSeries k`-Hopf algebra
`parahoricHopfAlg k D x := dilatationAlg k (weilFixedAlg k D x)` whose special fiber is
geometrically connected and whose generic fiber is canonically isomorphic to
`chevalleyHopfAlgOver D (LaurentSeries k)`. We prove that its integral points subgroup
`parahoricIntegralSubgroup k D x ≤ D.points (LaurentSeries k)`:

1. is characterized by lifting to `weilFixedAlg k D x` with specialization in the identity
   component of the special fiber (`mem_parahoricIntegralSubgroup_iff`);
2. contains the entire ambient parahoric subgroup `P_J` when
   `x ∈ alcoveFacet (affineNodeEquiv '' J)` and all affine root elements `u_{γ+m}(c)` with
   `⟨γ, x⟩ + m ≥ 0`;
3. lands inside the connected loop group `chevalleyAffineConnected k D` for `x` in the closed
   fundamental alcove (via passage to `AlgebraicClosure k`, centralizer big-cell lifting, the
   reduction-modulo-`t` kernel criterion, and field-extension descent);
4. equals the ambient parahoric subgroup `P_J` identically for every facet point
   `x ∈ alcoveFacet (affineNodeEquiv '' J)` (`parahoricIntegralSubgroup_eq_ambientParabolic`).
-/

public section

open CategoryTheory Multiplicative TensorProduct WithConv TauCeti TauCeti.DynkinType

namespace AlgebraicGeometry.Parahoric

universe u

variable {t : DynkinType} {ht : t.Valid}

/-! ### 1. Parahoric Hopf Algebra and Integral-Points Subgroup -/

section ParahoricDef

/-- The smooth `PowerSeries k`-Hopf algebra modeling the parahoric group scheme at a rational
apartment point `x : Fin t.rank → ℚ`, defined as the dilatation of `weilFixedAlg k D x` along
the identity component of its special fiber. -/
noncomputable abbrev parahoricHopfAlg (k : Type u) [Field k] (D : t.ChevalleyDatum ht)
    (x : Fin t.rank → ℚ) : Type u :=
  dilatationAlg k (weilFixedAlg k D x)

/-- Generic-fiber Hopf algebra isomorphism
`LaurentSeries k ⊗[PowerSeries k] parahoricHopfAlg k D x ≃ₐc G_{D, k((t))}`. -/
noncomputable def parahoricGenericFiberEquiv (k : Type u) [Field k] (D : t.ChevalleyDatum ht)
    (x : Fin t.rank → ℚ) :
    (LaurentSeries k ⊗[PowerSeries k] parahoricHopfAlg k D x) ≃ₐc[LaurentSeries k]
      chevalleyHopfAlgOver D (LaurentSeries k) :=
  (dilatationGenericFiberEquiv k (weilFixedAlg k D x)).trans (weilFixedGenericFiberEquiv k D x)

/-- Canonical group homomorphism from `PowerSeries k`-points of `parahoricHopfAlg k D x` into
`D.points (LaurentSeries k)` via base change to `LaurentSeries k` and
`parahoricGenericFiberEquiv`. -/
noncomputable def parahoricPointsMap (k : Type u) [Field k] (D : t.ChevalleyDatum ht)
    (x : Fin t.rank → ℚ) :
    WithConv (parahoricHopfAlg k D x →ₐ[PowerSeries k] PowerSeries k) →*
      D.points (LaurentSeries k) :=
  (chevalleyBaseChangePointsEquiv D (LaurentSeries k) (LaurentSeries k)).toMonoidHom.comp
    ((BialgHom.mapDomain (parahoricGenericFiberEquiv k D x).symm.toBialgHom).comp
      ((AlgHom.baseChangePointsMulEquiv (k := PowerSeries k) (K := LaurentSeries k)
        (A := parahoricHopfAlg k D x) (R := LaurentSeries k)).toMonoidHom.comp
        (AlgHom.mapValue (Algebra.ofId (PowerSeries k) (LaurentSeries k)))))

/-- The subgroup of `D.points (LaurentSeries k)` given by `PowerSeries k`-points of
`parahoricHopfAlg k D x`. -/
noncomputable def parahoricIntegralSubgroup (k : Type u) [Field k] (D : t.ChevalleyDatum ht)
    (x : Fin t.rank → ℚ) : Subgroup (D.points (LaurentSeries k)) :=
  (parahoricPointsMap k D x).range

/-- Unfolding formula for `parahoricPointsMap k D x p`. -/
theorem parahoricPointsMap_apply (k : Type u) [Field k] (D : t.ChevalleyDatum ht)
    (x : Fin t.rank → ℚ)
    (p : WithConv (parahoricHopfAlg k D x →ₐ[PowerSeries k] PowerSeries k)) :
    parahoricPointsMap k D x p =
      chevalleyBaseChangePointsEquiv D (LaurentSeries k) (LaurentSeries k)
        (BialgHom.mapDomain (parahoricGenericFiberEquiv k D x).symm.toBialgHom
          (AlgHom.baseChangePointsMulEquiv (k := PowerSeries k) (K := LaurentSeries k)
            (A := parahoricHopfAlg k D x) (R := LaurentSeries k)
            (AlgHom.mapValue (Algebra.ofId (PowerSeries k) (LaurentSeries k)) p))) := by rfl

/-- `parahoricIntegralSubgroup k D x` is the range of `parahoricPointsMap k D x`. -/
theorem parahoricIntegralSubgroup_def (k : Type u) [Field k] (D : t.ChevalleyDatum ht)
    (x : Fin t.rank → ℚ) :
    parahoricIntegralSubgroup k D x = (parahoricPointsMap k D x).range := by rfl

/-- Every value of `parahoricPointsMap k D x` lies in `parahoricIntegralSubgroup k D x`. -/
@[simp]
theorem parahoricPointsMap_mem_parahoricIntegralSubgroup (k : Type u) [Field k]
    (D : t.ChevalleyDatum ht) (x : Fin t.rank → ℚ)
    (p : WithConv (parahoricHopfAlg k D x →ₐ[PowerSeries k] PowerSeries k)) :
    parahoricPointsMap k D x p ∈ parahoricIntegralSubgroup k D x :=
  ⟨p, rfl⟩

private theorem parahoricPointsMap_genericTwist (k : Type u) [Field k] (D : t.ChevalleyDatum ht)
    (x : Fin t.rank → ℚ)
    (p : WithConv (parahoricHopfAlg k D x →ₐ[PowerSeries k] PowerSeries k)) :
    genericTwistEquiv k D x (LaurentSeries k) (parahoricPointsMap k D x p) =
      weilFixedPointsEquiv k D x (LaurentSeries k)
        (toConv ((Algebra.ofId (PowerSeries k) (LaurentSeries k)).comp
          (p.ofConv.comp (dilatationAlgIncl k (weilFixedAlg k D x)).toAlgHom))) := by
  let A := weilFixedAlg k D x
  let f : A →ₐ[PowerSeries k] PowerSeries k :=
    p.ofConv.comp (dilatationAlgIncl k A).toAlgHom
  have hcomp : BialgHom.mapDomain (dilatationGenericFiberEquiv k A).symm.toBialgHom
      (AlgHom.baseChangePointsMulEquiv (k := PowerSeries k) (K := LaurentSeries k)
        (A := parahoricHopfAlg k D x) (R := LaurentSeries k)
        (AlgHom.mapValue (Algebra.ofId (PowerSeries k) (LaurentSeries k)) p)) =
      AlgHom.baseChangePointsMulEquiv (k := PowerSeries k) (K := LaurentSeries k)
        (A := A) (R := LaurentSeries k)
        (toConv ((Algebra.ofId (PowerSeries k) (LaurentSeries k)).comp f)) := by
    apply (AlgHom.baseChangePointsMulEquiv (k := PowerSeries k) (K := LaurentSeries k)
      (A := A) (R := LaurentSeries k)).symm.injective
    rw [MulEquiv.symm_apply_apply]
    refine WithConv.ofConv_injective (AlgHom.ext fun a => ?_)
    rw [AlgHom.baseChangePointsMulEquiv_symm_apply, BialgHom.mapDomain_apply_apply,
      BialgEquiv.toBialgHom_eq_coe, BialgHom.coe_coe,
      dilatationGenericFiberEquiv_symm_tmul, AlgHom.baseChangePointsMulEquiv_apply_tmul,
      one_smul, AlgHom.mapValue_apply, WithConv.ofConv_toConv, WithConv.ofConv_toConv,
      AlgHom.comp_apply, AlgHom.comp_apply]
    rfl
  have hmap : BialgHom.mapDomain (parahoricGenericFiberEquiv k D x).symm.toBialgHom
      (AlgHom.baseChangePointsMulEquiv (k := PowerSeries k) (K := LaurentSeries k)
        (A := parahoricHopfAlg k D x) (R := LaurentSeries k)
        (AlgHom.mapValue (Algebra.ofId (PowerSeries k) (LaurentSeries k)) p)) =
      BialgHom.mapDomain (weilFixedGenericFiberEquiv k D x).symm.toBialgHom
        (AlgHom.baseChangePointsMulEquiv (k := PowerSeries k) (K := LaurentSeries k)
          (A := A) (R := LaurentSeries k)
          (toConv ((Algebra.ofId (PowerSeries k) (LaurentSeries k)).comp f))) := by
    refine WithConv.ofConv_injective (AlgHom.ext fun z => ?_)
    rw [BialgHom.mapDomain_apply_apply, BialgHom.mapDomain_apply_apply]
    have hsymm : (parahoricGenericFiberEquiv k D x).symm.toBialgHom z =
        (dilatationGenericFiberEquiv k A).symm.toBialgHom
          ((weilFixedGenericFiberEquiv k D x).symm.toBialgHom z) := rfl
    rw [hsymm, ← BialgHom.mapDomain_apply_apply, hcomp]
  have h1 : parahoricPointsMap k D x p =
      chevalleyBaseChangePointsEquiv D (LaurentSeries k) (LaurentSeries k)
        (BialgHom.mapDomain (weilFixedGenericFiberEquiv k D x).symm.toBialgHom
          (AlgHom.baseChangePointsMulEquiv (k := PowerSeries k) (K := LaurentSeries k)
            (A := A) (R := LaurentSeries k)
            (toConv ((Algebra.ofId (PowerSeries k) (LaurentSeries k)).comp f)))) := by
    change chevalleyBaseChangePointsEquiv D (LaurentSeries k) (LaurentSeries k)
        (BialgHom.mapDomain (parahoricGenericFiberEquiv k D x).symm.toBialgHom
          (AlgHom.baseChangePointsMulEquiv (k := PowerSeries k) (K := LaurentSeries k)
            (A := parahoricHopfAlg k D x) (R := LaurentSeries k)
            (AlgHom.mapValue (Algebra.ofId (PowerSeries k) (LaurentSeries k)) p))) = _
    rw [hmap]
  apply Subtype.ext; rw [h1]
  exact weilFixedGenericFiberEquiv_points_K k D x
    (toConv ((Algebra.ofId (PowerSeries k) (LaurentSeries k)).comp f))

/-- **Integral points characterization of `parahoricHopfAlg k D x`**: `h ∈ D.points k((t))` lies
in `parahoricIntegralSubgroup k D x` if and only if it lifts to a `PowerSeries k`-point `f` of
`weilFixedAlg k D x` whose specialization modulo `t` lies in the identity component of the special
fiber `Spec (k ⊗[k[[t]]] weilFixedAlg k D x)`. -/
theorem mem_parahoricIntegralSubgroup_iff (k : Type u) [Field k] (D : t.ChevalleyDatum ht)
    (x : Fin t.rank → ℚ) (h : D.points (LaurentSeries k)) :
    h ∈ parahoricIntegralSubgroup k D x ↔
      ∃ f : weilFixedAlg k D x →ₐ[PowerSeries k] PowerSeries k,
        (Algebra.ofId (PowerSeries k) (LaurentSeries k)).comp f =
          ((weilFixedPointsEquiv k D x (LaurentSeries k)).symm
            (genericTwistEquiv k D x (LaurentSeries k) h)).ofConv ∧
        let _ : Algebra (PowerSeries k) k := (PowerSeries.constantCoeff (R := k)).toAlgebra
        (AlgHom.kernelPoint (powerSeriesSpecializeHom k (weilFixedAlg k D x) f) :
            PrimeSpectrum (k ⊗[PowerSeries k] weilFixedAlg k D x)) ∈
          connectedComponent
            (Bialgebra.augmentationPoint k (k ⊗[PowerSeries k] weilFixedAlg k D x) :
              PrimeSpectrum (k ⊗[PowerSeries k] weilFixedAlg k D x)) := by
  constructor
  · rintro ⟨p, rfl⟩
    let f : weilFixedAlg k D x →ₐ[PowerSeries k] PowerSeries k :=
      p.ofConv.comp (dilatationAlgIncl k (weilFixedAlg k D x)).toAlgHom
    refine ⟨f, ?_, ?_⟩
    · have hgt := parahoricPointsMap_genericTwist k D x p
      rw [hgt, MulEquiv.symm_apply_apply, ofConv_toConv]
    · exact (dilatationAlg_existsUnique_lift_iff k (weilFixedAlg k D x) f).mp
        ⟨p.ofConv, rfl, fun g hg => by
          obtain ⟨g₀, -, huniq⟩ :=
            (dilatationAlg_existsUnique_lift_iff k (weilFixedAlg k D x) f).mpr
              (by
                rw [← dilatationAlg_existsUnique_lift_iff]
                exact ⟨p.ofConv, rfl, fun g' hg' => by
                  refine dilatation_algHom_ext_of_torsionFree k (weilFixedAlg k D x)
                    (fun z hz => mul_left_cancel₀ PowerSeries.X_ne_zero (by simpa using hz)) ?_
                  rw [← dilatationAlgIncl_toAlgHom, hg']⟩)
          exact (huniq g hg).trans (huniq p.ofConv rfl).symm⟩
  · rintro ⟨f, hf, hconn⟩
    obtain ⟨g, hg, -⟩ :=
      (dilatationAlg_existsUnique_lift_iff k (weilFixedAlg k D x) f).mpr hconn
    refine ⟨toConv g, ?_⟩
    apply (genericTwistEquiv k D x (LaurentSeries k)).injective
    rw [parahoricPointsMap_genericTwist, ofConv_toConv, hg, hf, toConv_ofConv,
      MulEquiv.apply_symm_apply]

private theorem convOne_eq_toConv_counitAlgHom (k : Type u) [Field k] (H : Type u) [CommRing H]
    [Bialgebra k H] :
    (1 : WithConv (H →ₐ[k] k)) = toConv (Bialgebra.counitAlgHom k H) :=
  WithConv.ofConv_injective <| AlgHom.ext fun a => by
    rw [AlgHom.convOne_apply, Algebra.algebraMap_self, RingHom.id_apply]; rfl

private theorem toConv_powerSeriesSpecializeHom (k : Type u) [Field k] (D : t.ChevalleyDatum ht)
    (x : Fin t.rank → ℚ) (f : weilFixedAlg k D x →ₐ[PowerSeries k] PowerSeries k) :
    let _ : Algebra (PowerSeries k) k := (PowerSeries.constantCoeff (R := k)).toAlgebra
    toConv (powerSeriesSpecializeHom k (weilFixedAlg k D x) f) =
      AlgHom.baseChangePointsMulEquiv (k := PowerSeries k) (K := k)
        (A := weilFixedAlg k D x) (R := k)
        (toConv ((Algebra.ofId (PowerSeries k) k).comp f)) := by
  dsimp only
  let _ : Algebra (PowerSeries k) k := (PowerSeries.constantCoeff (R := k)).toAlgebra
  apply (AlgHom.baseChangePointsMulEquiv (k := PowerSeries k) (K := k)
    (A := weilFixedAlg k D x) (R := k)).symm.injective
  rw [MulEquiv.symm_apply_apply]; apply WithConv.ofConv_injective; ext a
  rw [AlgHom.baseChangePointsMulEquiv_symm_apply, ofConv_toConv, ofConv_toConv,
    powerSeriesSpecializeHom_one_tmul]; rfl

private theorem toConv_comp_baseChangePointsMulEquiv {O K A C : Type u} [CommRing O] [CommRing K]
    [CommRing A] [CommRing C] [Algebra O K] [Bialgebra O A] [Algebra K C] [Algebra O C]
    [IsScalarTower O K C]
    (hO : A →ₐ[O] C) (ev : C →ₐ[K] K) (evO : C →ₐ[O] K)
    (hev : ∀ c : C, ev c = evO c) :
    toConv (ev.comp (AlgHom.baseChangePointsMulEquiv (k := O) (K := K) (A := A) (R := C)
        (toConv hO)).ofConv) =
      AlgHom.baseChangePointsMulEquiv (k := O) (K := K) (A := A) (R := K)
        (toConv (evO.comp hO)) := by
  apply (AlgHom.baseChangePointsMulEquiv (k := O) (K := K) (A := A) (R := K)).symm.injective
  rw [MulEquiv.symm_apply_apply]; apply WithConv.ofConv_injective; ext a
  rw [AlgHom.baseChangePointsMulEquiv_symm_apply, ofConv_toConv, ofConv_toConv,
    AlgHom.comp_apply, AlgHom.baseChangePointsMulEquiv_apply_tmul, one_smul, ofConv_toConv]
  exact hev (hO a)

private theorem ramified_lTensor_tmul' (k : Type u) [CommRing k] (N : ℕ+)
    {T T' : Type u} [CommRing T] [Algebra (PowerSeries k) T]
    [CommRing T'] [Algebra (PowerSeries k) T']
    (φ : T →ₐ[PowerSeries k] T') (a : RamifiedPowerSeries k N) (b : T) :
    Algebra.TensorProduct.lTensor (S := RamifiedPowerSeries k N) (RamifiedPowerSeries k N) φ
        (a ⊗ₜ[PowerSeries k] b) =
      a ⊗ₜ[PowerSeries k] φ b := by simp

private theorem powerSeriesSpecializeHom_eq_counit_of_weilFixed_one (k : Type u) [Field k]
    (D : t.ChevalleyDatum ht) (x : Fin t.rank → ℚ)
    (f : weilFixedAlg k D x →ₐ[PowerSeries k] PowerSeries k)
    (h1 :
      let _ : Algebra (PowerSeries k) k := (PowerSeries.constantCoeff (R := k)).toAlgebra
      let cHom : PowerSeries k →ₐ[PowerSeries k] k := Algebra.ofId (PowerSeries k) k
      (weilFixedPointsEquiv k D x k (toConv (cHom.comp f))).1 = 1) :
    let _ : Algebra (PowerSeries k) k := (PowerSeries.constantCoeff (R := k)).toAlgebra
    powerSeriesSpecializeHom k (weilFixedAlg k D x) f =
      Bialgebra.counitAlgHom k (k ⊗[PowerSeries k] weilFixedAlg k D x) := by
  dsimp only
  let _ : Algebra (PowerSeries k) k := (PowerSeries.constantCoeff (R := k)).toAlgebra
  let cHom : PowerSeries k →ₐ[PowerSeries k] k := Algebra.ofId (PowerSeries k) k
  have h1' : weilFixedPointsEquiv k D x k (toConv (cHom.comp f)) = 1 := Subtype.ext h1
  have hcf : toConv (cHom.comp f) = 1 :=
    (weilFixedPointsEquiv k D x k).injective (h1'.trans (map_one _).symm)
  have hsp := toConv_powerSeriesSpecializeHom k D x f
  dsimp only at hsp; dsimp only [cHom] at hcf
  rw [hcf, map_one, convOne_eq_toConv_counitAlgHom] at hsp
  exact congrArg WithConv.ofConv hsp

private theorem mem_parahoricIntegralSubgroup_of_specialize_one (k : Type u) [Field k]
    (D : t.ChevalleyDatum ht) (x : Fin t.rank → ℚ) (h : D.points (LaurentSeries k))
    (g_ps : D.points (PowerSeries k))
    (hconj : facetConjMap k D x h = powerSeriesPointsMap k D g_ps)
    (hev :
      let _ : Algebra (PowerSeries k) k := (PowerSeries.constantCoeff (R := k)).toAlgebra
      let cHom : PowerSeries k →ₐ[PowerSeries k] k := Algebra.ofId (PowerSeries k) k
      chevalleyPointsMap D
        (Algebra.TensorProduct.lTensor (S := RamifiedPowerSeries k (facetDenom x))
          (RamifiedPowerSeries k (facetDenom x)) cHom).toRingHom
        (chevalleyPointsMap D
          (ramifiedPowerSeriesRidRingEquiv k (facetDenom x)).symm.toRingHom g_ps) = 1) :
    h ∈ parahoricIntegralSubgroup k D x := by
  obtain ⟨f, hf⟩ := (weilFixed_integral_lift_iff k D x h).mpr ⟨g_ps, hconj.symm⟩
  rw [mem_parahoricIntegralSubgroup_iff]
  refine ⟨f, hf, ?_⟩
  dsimp only
  let _ : Algebra (PowerSeries k) k := (PowerSeries.constantCoeff (R := k)).toAlgebra
  let cHom : PowerSeries k →ₐ[PowerSeries k] k := Algebra.ofId (PowerSeries k) k
  have hrid : chevalleyPointsMap D (ramifiedPowerSeriesRidRingEquiv k (facetDenom x)).toRingHom
      (weilFixedPointsEquiv k D x (PowerSeries k) (toConv f)).1 = g_ps :=
    powerSeriesPointsMap_injective k D
      ((weilFixed_integral_lift_rid k D x h f hf).trans hconj)
  have hfO : (weilFixedPointsEquiv k D x (PowerSeries k) (toConv f)).1 =
      chevalleyPointsMap D
        (ramifiedPowerSeriesRidRingEquiv k (facetDenom x)).symm.toRingHom g_ps := by
    rw [← hrid, ← MonoidHom.comp_apply, ← chevalleyPointsMap_comp]
    have hid : (ramifiedPowerSeriesRidRingEquiv k (facetDenom x)).symm.toRingHom.comp
        (ramifiedPowerSeriesRidRingEquiv k (facetDenom x)).toRingHom =
        RingHom.id _ := RingHom.ext fun z => by simp
    rw [hid, chevalleyPointsMap_id, MonoidHom.id_apply]
  have hnat := weilFixedPointsEquiv_naturality k D x cHom (toConv f)
  rw [ofConv_toConv, hfO] at hnat
  rw [powerSeriesSpecializeHom_eq_counit_of_weilFixed_one k D x f (hnat.trans hev)]
  exact mem_connectedComponent

end ParahoricDef

/-! ### 2. Forward Inclusion (`P_J ≤ parahoricIntegralSubgroup`) -/

section ForwardInclusion

private theorem powerSeries_exists_eq_X_mul' {k : Type u} [CommRing k] {f : PowerSeries k}
    (hf : PowerSeries.constantCoeff f = 0) : ∃ g : PowerSeries k, f = PowerSeries.X * g := by
  refine ⟨PowerSeries.mk fun n => PowerSeries.coeff (n + 1) f, ?_⟩
  ext n; cases n with
  | zero => simp [PowerSeries.coeff_zero_eq_constantCoeff, hf]
  | succ m => rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk]

private theorem chevalleyPointsMap_rootSubgroupPoints' (D : t.ChevalleyDatum ht) {A B : Type u}
    [CommRing A] [CommRing B] (φ : A →+* B) (γ : Fin t.numRoots) (a : A) :
    chevalleyPointsMap D φ (D.rootSubgroupPoints γ A (ofAdd a)) =
      D.rootSubgroupPoints γ B (ofAdd (φ a)) := by
  apply Subtype.ext
  rw [coe_chevalleyPointsMap,
    ← GeneralLinear.IntegralPointsPresentation.coe_map
      (D.pointsPresentation A) (D.pointsPresentation B) φ]
  simpa only [toAdd_ofAdd] using congrArg Subtype.val (D.map_rootSubgroupPoints φ γ (ofAdd a))

private theorem torusPoints_includeRight_mem_twistFixed (k : Type u) [Field k]
    (D : t.ChevalleyDatum ht) (x : Fin t.rank → ℚ)
    (T : Type u) [CommRing T] [Algebra (PowerSeries k) T] (s : Fin t.rank → Tˣ) :
    D.torusPoints (RamifiedPowerSeries k (facetDenom x) ⊗[PowerSeries k] T)
        (fun r => Units.map
          (Algebra.TensorProduct.includeRight (R := PowerSeries k)
            (A := RamifiedPowerSeries k (facetDenom x)) (B := T)).toRingHom.toMonoidHom (s r)) ∈
      twistFixedSubgroup k D x T := by
  let O := PowerSeries k; let N := facetDenom x; let O_N := RamifiedPowerSeries k N
  let R := MuNAlg O N
  let incL : T →ₐ[O] (T ⊗[O] R) := Algebra.TensorProduct.includeLeft
  let incR_T : T →ₐ[O] (O_N ⊗[O] T) := Algebra.TensorProduct.includeRight
  rw [mem_twistFixedSubgroup_iff, twistAct_apply, chevalleyPointsMap_torusPoints,
    chevalleyPointsMap_torusPoints]
  have hfix : ∀ r : Fin t.rank,
      Units.map (ramifyTwist k N (T ⊗[O] R)
          Algebra.TensorProduct.includeRight).toRingHom.toMonoidHom
        (Units.map (Algebra.TensorProduct.lTensor (S := O_N) O_N incL).toRingHom.toMonoidHom
          (Units.map incR_T.toRingHom.toMonoidHom (s r))) =
      Units.map (Algebra.TensorProduct.lTensor (S := O_N) O_N incL).toRingHom.toMonoidHom
        (Units.map incR_T.toRingHom.toMonoidHom (s r)) := by
    intro r; apply Units.ext
    change ramifyTwist k N (T ⊗[O] R) Algebra.TensorProduct.includeRight
        ((Algebra.TensorProduct.lTensor (S := O_N) O_N incL)
          ((1 : O_N) ⊗ₜ[O] (s r : T))) =
      (Algebra.TensorProduct.lTensor (S := O_N) O_N incL) ((1 : O_N) ⊗ₜ[O] (s r : T))
    rw [ramified_lTensor_tmul', ramifyTwist_includeRight]
  have hram : D.torusPoints (O_N ⊗[O] (T ⊗[O] R))
      (fun r => Units.map (ramifyTwist k N (T ⊗[O] R)
          Algebra.TensorProduct.includeRight).toRingHom.toMonoidHom
        (Units.map (Algebra.TensorProduct.lTensor (S := O_N) O_N incL).toRingHom.toMonoidHom
          (Units.map incR_T.toRingHom.toMonoidHom (s r)))) =
      D.torusPoints (O_N ⊗[O] (T ⊗[O] R))
        (fun r => Units.map
          (Algebra.TensorProduct.lTensor (S := O_N) O_N incL).toRingHom.toMonoidHom
          (Units.map incR_T.toRingHom.toMonoidHom (s r))) :=
    congrArg (D.torusPoints _) (funext hfix)
  rw [hram]
  have hcomm : Commute (facetTorusAt k D x (T ⊗[O] R) Algebra.TensorProduct.includeRight)
      (D.torusPoints (O_N ⊗[O] (T ⊗[O] R))
        (fun r => Units.map
          (Algebra.TensorProduct.lTensor (S := O_N) O_N incL).toRingHom.toMonoidHom
          (Units.map incR_T.toRingHom.toMonoidHom (s r)))) := by
    rw [Commute, SemiconjBy, facetTorusAt_def, ← map_mul, ← map_mul]
    congr 1; funext r; exact mul_comm _ _
  rw [hcomm.inv_left.eq, mul_assoc, inv_mul_cancel, mul_one]

private theorem torusPoints_single_mem_parahoric (k : Type u) [Field k] (D : t.ChevalleyDatum ht)
    (x : Fin t.rank → ℚ) (r₀ : Fin t.rank) (u : (PowerSeries k)ˣ) :
    D.torusPoints (LaurentSeries k)
        (Function.update 1 r₀ (Units.map (HahnSeries.ofPowerSeries ℤ k).toMonoidHom u)) ∈
      parahoricIntegralSubgroup k D x := by
  let O := PowerSeries k; let N := facetDenom x; let O_N := RamifiedPowerSeries k N
  let s_O : Fin t.rank → Oˣ := Function.update 1 r₀ u
  let s_K : Fin t.rank → (LaurentSeries k)ˣ :=
    Function.update 1 r₀ (Units.map (HahnSeries.ofPowerSeries ℤ k).toMonoidHom u)
  let s_ram : Fin t.rank → Oˣ := fun r => Units.map (powerSeriesRamify k N).toMonoidHom (s_O r)
  have hconj : facetConjMap k D x (D.torusPoints (LaurentSeries k) s_K) =
      powerSeriesPointsMap k D (D.torusPoints O s_ram) := by
    rw [facetConjMap_torusPoints, powerSeriesPointsMap_torusPoints]
    congr 1; funext r; apply Units.ext
    by_cases hr : r = r₀
    · subst hr; simp only [s_K, s_ram, s_O, Function.update_self, Units.coe_map]
      exact (ofPowerSeries_powerSeriesRamify k N (u : O)).symm
    · simp [s_K, s_ram, s_O, Function.update_of_ne hr]
  obtain ⟨f, hf⟩ :=
    (weilFixed_integral_lift_iff k D x _).mpr ⟨D.torusPoints O s_ram, hconj.symm⟩
  rw [mem_parahoricIntegralSubgroup_iff]
  refine ⟨f, hf, ?_⟩
  dsimp only
  let _ : Algebra O k := (PowerSeries.constantCoeff (R := k)).toAlgebra
  let C := LaurentPolynomial k
  let _ : Algebra O C := Algebra.compHom C (PowerSeries.constantCoeff (R := k))
  let _ : IsScalarTower O k C := IsScalarTower.of_algebraMap_eq' rfl
  let _ : ConnectedSpace (PrimeSpectrum C) := inferInstance
  let tUnit : Cˣ := ⟨LaurentPolynomial.T 1, LaurentPolynomial.T (-1),
    by rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero],
    by rw [← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero]⟩
  let s_C : Fin t.rank → Cˣ := Function.update 1 r₀ tUnit
  let g_C : D.points (O_N ⊗[O] C) :=
    D.torusPoints (O_N ⊗[O] C) fun r =>
      Units.map (Algebra.TensorProduct.includeRight (R := O) (A := O_N)
        (B := C)).toRingHom.toMonoidHom (s_C r)
  have hgC_mem : g_C ∈ twistFixedSubgroup k D x C :=
    torusPoints_includeRight_mem_twistFixed k D x C s_C
  let hO : weilFixedAlg k D x →ₐ[O] C :=
    ((weilFixedPointsEquiv k D x C).symm ⟨g_C, hgC_mem⟩).ofConv
  let h : (k ⊗[O] weilFixedAlg k D x) →ₐ[k] C :=
    (AlgHom.baseChangePointsMulEquiv (k := O) (K := k) (A := weilFixedAlg k D x) (R := C)
      (toConv hO)).ofConv
  let evalAt (v : kˣ) : C →ₐ[k] k :=
    { toRingHom := LaurentPolynomial.eval₂ (RingHom.id k) v
      commutes' := fun c => by
        change LaurentPolynomial.eval₂ (RingHom.id k) v (LaurentPolynomial.C c) = c
        simp }
  let u₀ : kˣ := Units.map (PowerSeries.constantCoeff (R := k)).toMonoidHom u
  have hp1 : (evalAt 1).comp h = Bialgebra.counitAlgHom k (k ⊗[O] weilFixedAlg k D x) := by
    let p1O : C →ₐ[O] k :=
      { toRingHom := (evalAt 1).toRingHom
        commutes' := fun a => by
          change (evalAt 1) (algebraMap k C (PowerSeries.constantCoeff a)) =
            PowerSeries.constantCoeff a
          exact (evalAt 1).commutes _ }
    have hcomp1 := toConv_comp_baseChangePointsMulEquiv hO (evalAt 1) p1O (fun _ => rfl)
    have hpt1 : weilFixedPointsEquiv k D x k (toConv (p1O.comp hO)) = 1 := by
      apply Subtype.ext
      have hnat := weilFixedPointsEquiv_naturality k D x p1O (toConv hO)
      rw [ofConv_toConv] at hnat
      have hhO : (weilFixedPointsEquiv k D x C (toConv hO)).1 = g_C := by
        dsimp only [hO]; rw [toConv_ofConv, MulEquiv.apply_symm_apply]
      rw [hnat, hhO]
      dsimp only [g_C]
      rw [chevalleyPointsMap_torusPoints]
      have hall1 : (fun r => Units.map
          (Algebra.TensorProduct.lTensor (S := O_N) O_N p1O).toRingHom.toMonoidHom
          (Units.map (Algebra.TensorProduct.includeRight (R := O) (A := O_N)
            (B := C)).toRingHom.toMonoidHom (s_C r))) = 1 := by
        funext r; apply Units.ext
        change (Algebra.TensorProduct.lTensor (S := O_N) O_N p1O)
            ((1 : O_N) ⊗ₜ[O] (s_C r : C)) = 1
        rw [ramified_lTensor_tmul']
        by_cases hr : r = r₀
        · subst hr
          have ht1 : p1O (s_C r : C) = 1 := by
            dsimp only [p1O, evalAt, s_C, tUnit]
            rw [Function.update_self]
            change LaurentPolynomial.eval₂ (RingHom.id k) (1 : kˣ) (LaurentPolynomial.T 1) = 1
            rw [LaurentPolynomial.eval₂_T, one_zpow, Units.val_one]
          rw [ht1]; rfl
        · simp [s_C, Function.update_of_ne hr]; rfl
      rw [hall1, map_one]; rfl
    have hp1O_eq : toConv (p1O.comp hO) = 1 :=
      (weilFixedPointsEquiv k D x k).injective (hpt1.trans (map_one _).symm)
    rw [hp1O_eq, map_one, convOne_eq_toConv_counitAlgHom] at hcomp1
    exact congrArg WithConv.ofConv hcomp1
  have hp2 : (evalAt u₀).comp h = powerSeriesSpecializeHom k (weilFixedAlg k D x) f := by
    let p2O : C →ₐ[O] k :=
      { toRingHom := (evalAt u₀).toRingHom
        commutes' := fun a => by
          change (evalAt u₀) (algebraMap k C (PowerSeries.constantCoeff a)) =
            PowerSeries.constantCoeff a
          exact (evalAt u₀).commutes _ }
    let cHom : O →ₐ[O] k := Algebra.ofId O k
    have hcomp2 := toConv_comp_baseChangePointsMulEquiv hO (evalAt u₀) p2O (fun _ => rfl)
    have hsp := toConv_powerSeriesSpecializeHom k D x f
    have hrid : chevalleyPointsMap D (ramifiedPowerSeriesRidRingEquiv k N).toRingHom
        (weilFixedPointsEquiv k D x O (toConv f)).1 = D.torusPoints O s_ram :=
      powerSeriesPointsMap_injective k D
        ((weilFixed_integral_lift_rid k D x _ f hf).trans hconj)
    have hfO : (weilFixedPointsEquiv k D x O (toConv f)).1 =
        D.torusPoints (O_N ⊗[O] O) fun r =>
          Units.map (Algebra.TensorProduct.includeRight (R := O) (A := O_N)
            (B := O)).toRingHom.toMonoidHom (s_O r) := by
      apply chevalleyPointsMap_injective D (φ := (ramifiedPowerSeriesRidRingEquiv k N).toRingHom)
        (ramifiedPowerSeriesRidRingEquiv k N).injective
      rw [hrid, chevalleyPointsMap_torusPoints]
      congr 1; funext r; apply Units.ext
      change (s_ram r : O) =
        ramifiedPowerSeriesRidRingEquiv k N ((1 : O_N) ⊗ₜ[O] (s_O r : O))
      rw [ramifiedPowerSeriesRidRingEquiv_tmul, ramifiedVal_one, mul_one]; rfl
    have hpt2 : weilFixedPointsEquiv k D x k (toConv (p2O.comp hO)) =
        weilFixedPointsEquiv k D x k (toConv (cHom.comp f)) := by
      apply Subtype.ext
      have hnat1 := weilFixedPointsEquiv_naturality k D x p2O (toConv hO)
      have hnat2 := weilFixedPointsEquiv_naturality k D x cHom (toConv f)
      rw [ofConv_toConv] at hnat1 hnat2
      have hhO : (weilFixedPointsEquiv k D x C (toConv hO)).1 = g_C := by
        dsimp only [hO]; rw [toConv_ofConv, MulEquiv.apply_symm_apply]
      rw [hnat1, hnat2, hhO, hfO]
      dsimp only [g_C]
      rw [chevalleyPointsMap_torusPoints, chevalleyPointsMap_torusPoints]
      congr 1; funext r; apply Units.ext
      change (Algebra.TensorProduct.lTensor (S := O_N) O_N p2O) ((1 : O_N) ⊗ₜ[O] (s_C r : C)) =
        (Algebra.TensorProduct.lTensor (S := O_N) O_N cHom) ((1 : O_N) ⊗ₜ[O] (s_O r : O))
      rw [ramified_lTensor_tmul', ramified_lTensor_tmul']
      congr 1
      by_cases hr : r = r₀
      · subst hr
        dsimp only [s_C, s_O, p2O, evalAt, tUnit, cHom, u₀]
        rw [Function.update_self, Function.update_self]
        change LaurentPolynomial.eval₂ (RingHom.id k)
          (Units.map PowerSeries.constantCoeff.toMonoidHom u) (LaurentPolynomial.T 1) =
          PowerSeries.constantCoeff (u : O)
        rw [LaurentPolynomial.eval₂_T, zpow_one]; rfl
      · simp [s_C, s_O, Function.update_of_ne hr]
    have hEqO : toConv (p2O.comp hO) = toConv (cHom.comp f) :=
      (weilFixedPointsEquiv k D x k).injective hpt2
    rw [hEqO, ← hsp] at hcomp2
    exact congrArg WithConv.ofConv hcomp2
  have hpath := kernelPoint_mem_connectedComponent_of_connected_path k h (evalAt u₀) (evalAt 1)
  rwa [hp1, hp2] at hpath

/-- Every integral torus element lies in `parahoricIntegralSubgroup k D x`. -/
theorem integralTorus_le_parahoricIntegralSubgroup (k : Type u) [Field k]
    (D : t.ChevalleyDatum ht) (x : Fin t.rank → ℚ) :
    integralTorus k D ≤ parahoricIntegralSubgroup k D x := by
  classical
  intro g hg
  obtain ⟨s, rfl⟩ := (mem_integralTorus_iff k D g).mp hg
  rw [powerSeriesPointsMap_torusPoints]
  have hind : ∀ S : Finset (Fin t.rank),
      D.torusPoints (LaurentSeries k) (fun r => if r ∈ S then
        Units.map (HahnSeries.ofPowerSeries ℤ k : PowerSeries k →* LaurentSeries k) (s r)
        else 1) ∈ parahoricIntegralSubgroup k D x := fun S => by
    induction S using Finset.induction with
    | empty =>
      have : (fun _ : Fin t.rank => (1 : (LaurentSeries k)ˣ)) = 1 := rfl
      simp only [Finset.notMem_empty, ↓reduceIte, this, map_one]
      exact Subgroup.one_mem _
    | insert r₀ S hr₀ ih =>
      have hsplit : (fun r => if r ∈ insert r₀ S then
            Units.map (HahnSeries.ofPowerSeries ℤ k : PowerSeries k →* LaurentSeries k) (s r)
            else 1) =
          Function.update (1 : Fin t.rank → (LaurentSeries k)ˣ) r₀
            (Units.map (HahnSeries.ofPowerSeries ℤ k).toMonoidHom (s r₀)) *
          (fun r => if r ∈ S then
            Units.map (HahnSeries.ofPowerSeries ℤ k : PowerSeries k →* LaurentSeries k) (s r)
            else 1) := by
        funext r
        by_cases hrr : r = r₀
        · subst hrr; simp [hr₀]
        · simp [hrr]
      rw [hsplit, map_mul]
      exact Subgroup.mul_mem _ (torusPoints_single_mem_parahoric k D x r₀ (s r₀)) ih
  simpa using hind Finset.univ

private theorem rootSubgroupPoints_basis_mem_twistFixed (k : Type u) [Field k]
    (D : t.ChevalleyDatum ht) (x : Fin t.rank → ℚ) (γ : Fin t.numRoots) (m : ℤ)
    (d : Fin (facetDenom x))
    (hd : (d.1 : ℤ) = facetRootInt D x γ + ((facetDenom x : ℕ) : ℤ) * m)
    (T : Type u) [CommRing T] [Algebra (PowerSeries k) T] (b : T) :
    D.rootSubgroupPoints γ (RamifiedPowerSeries k (facetDenom x) ⊗[PowerSeries k] T)
        (ofAdd (ramifiedBasis k (facetDenom x) d ⊗ₜ[PowerSeries k] b)) ∈
      twistFixedSubgroup k D x T := by
  let O := PowerSeries k; let N := facetDenom x; let O_N := RamifiedPowerSeries k N
  let R := MuNAlg O N; let S := T ⊗[O] R
  let incL : T →ₐ[O] S := Algebra.TensorProduct.includeLeft
  let incR_S : S →ₐ[O] (O_N ⊗[O] S) := Algebra.TensorProduct.includeRight
  let ψ : R →ₐ[O] S := Algebra.TensorProduct.includeRight
  let ζ : Sˣ := muNUnit k N ψ
  rw [mem_twistFixedSubgroup_iff, twistAct_apply, chevalleyPointsMap_rootSubgroupPoints',
    chevalleyPointsMap_rootSubgroupPoints']
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [ramified_lTensor_tmul', ramifyTwist_tmul_basis]
  let s_inv : Fin t.rank → (O_N ⊗[O] S)ˣ := fun r =>
    (Units.map incR_S.toRingHom.toMonoidHom ζ) ^ (-facetCocharVec D x r)
  have hinv_t : (facetTorusAt k D x S ψ)⁻¹ = D.torusPoints (O_N ⊗[O] S) s_inv := by
    rw [facetTorusAt_def, ← map_inv]; congr 1; funext r
    simp only [Pi.inv_apply, s_inv, zpow_neg]; rfl
  have htor_eq : facetTorusAt k D x S ψ = (D.torusPoints (O_N ⊗[O] S) s_inv)⁻¹ := by
    rw [← hinv_t, inv_inv]
  rw [hinv_t, htor_eq, D.torusPoints_conj_rootSubgroupPoints]
  congr 2
  have hchar : (TauCeti.torusCharacter s_inv (D.coordinateRoot γ) : (O_N ⊗[O] S)ˣ) =
      (Units.map incR_S.toRingHom.toMonoidHom ζ) ^ (-facetRootInt D x γ) := by
    rw [TauCeti.torusCharacter_def]
    have hsum : facetRootInt D x γ =
        ∑ r : Fin t.rank, D.coordinateRoot γ r * facetCocharVec D x r := by
      have hq : (facetRootInt D x γ : ℚ) =
          ((∑ r : Fin t.rank, D.coordinateRoot γ r * facetCocharVec D x r : ℤ) : ℚ) := by
        rw [← facetDenom_mul_root' D x γ, ← smul_eq_mul, ← map_smul,
          ← cocharRat_facetCocharVec D x, root'_cocharRat]
      exact_mod_cast hq
    have hexp : ∀ r : Fin t.rank,
        (s_inv r) ^ D.coordinateRoot γ r =
        (Units.map incR_S.toRingHom.toMonoidHom ζ) ^
          (-(D.coordinateRoot γ r * facetCocharVec D x r)) := fun r => by
      dsimp only [s_inv]; rw [← zpow_mul]; congr 1; ring
    have hprod_zpow : ∀ (s : Finset (Fin t.rank)) (e : Fin t.rank → ℤ) (u : (O_N ⊗[O] S)ˣ),
        ∏ r ∈ s, u ^ e r = u ^ (∑ r ∈ s, e r) := fun s e u => by
      classical
      induction s using Finset.induction with
      | empty => simp
      | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add]
    simp_rw [hexp]
    rw [hprod_zpow, Finset.sum_neg_distrib, ← hsum]
  rw [hchar]
  have hmul : (((Units.map incR_S.toRingHom.toMonoidHom ζ) ^ (-facetRootInt D x γ) :
        (O_N ⊗[O] S)ˣ) : O_N ⊗[O] S) *
      (ramifiedBasis k N d ⊗ₜ[O] (((ζ : S) ^ d.1) * incL b)) =
      ramifiedBasis k N d ⊗ₜ[O]
        (((ζ ^ (-facetRootInt D x γ + (d.1 : ℤ)) : Sˣ) : S) * incL b) := by
    have hleft : (((Units.map incR_S.toRingHom.toMonoidHom ζ) ^ (-facetRootInt D x γ) :
          (O_N ⊗[O] S)ˣ) : O_N ⊗[O] S) =
        (1 : O_N) ⊗ₜ[O] ((ζ ^ (-facetRootInt D x γ) : Sˣ) : S) := by
      rw [← map_zpow]; rfl
    rw [hleft, Algebra.TensorProduct.tmul_mul_tmul, one_mul, ← mul_assoc,
      ← Units.val_pow_eq_pow_val, ← zpow_natCast, ← Units.val_mul, ← zpow_add]
  rw [hmul]
  have hexp_zero : -facetRootInt D x γ + (d.1 : ℤ) = ((N : ℕ) : ℤ) * m := by
    dsimp only [N]; omega
  have hζN : ζ ^ (N : ℕ) = 1 :=
    Units.ext (by rw [Units.val_pow_eq_pow_val, Units.val_one]; exact muNUnit_pow_N k N ψ)
  rw [hexp_zero, zpow_mul, zpow_natCast, hζN, one_zpow, Units.val_one, one_mul]

/-- Every affine root element `x_γ(c t^m)` with `⟨γ, x⟩ + m ≥ 0` lies in
`parahoricIntegralSubgroup k D x`. -/
theorem rootSubgroupPoints_single_mem_parahoricIntegralSubgroup (k : Type u) [Field k]
    (D : t.ChevalleyDatum ht) (x : Fin t.rank → ℚ) (γ : Fin t.numRoots) (m : ℤ) (c : k)
    (hge : 0 ≤ (t.rationalRootSystem ht).root' γ x + (m : ℚ)) :
    D.rootSubgroupPoints γ (LaurentSeries k) (ofAdd (HahnSeries.single m c)) ∈
      parahoricIntegralSubgroup k D x := by
  let O := PowerSeries k; let N := facetDenom x; let O_N := RamifiedPowerSeries k N
  have hnonneg : 0 ≤ facetRootInt D x γ + ((N : ℕ) : ℤ) * m := by
    have hq : (0 : ℚ) ≤ ((facetRootInt D x γ + ((N : ℕ) : ℤ) * m : ℤ) : ℚ) := by
      push_cast
      rw [← facetDenom_mul_root' D x γ, ← mul_add]
      exact mul_nonneg (by exact_mod_cast (facetDenom x).pos.le) hge
    exact_mod_cast hq
  let r : ℕ := (facetRootInt D x γ + ((N : ℕ) : ℤ) * m).toNat
  have hr_eq : (r : ℤ) = facetRootInt D x γ + ((N : ℕ) : ℤ) * m :=
    Int.toNat_of_nonneg hnonneg
  let q : ℕ := r / N; let d : ℕ := r % N
  have hd_lt : d < N := Nat.mod_lt r N.pos
  have hdiv : (N : ℕ) * q + d = r := Nat.div_add_mod r N
  let g_ps : D.points O := D.rootSubgroupPoints γ O (ofAdd (PowerSeries.C c * PowerSeries.X ^ r))
  have hconj : facetConjMap k D x
      (D.rootSubgroupPoints γ (LaurentSeries k) (ofAdd (HahnSeries.single m c))) =
      powerSeriesPointsMap k D g_ps := by
    rw [facetConjMap_rootSubgroupPoints_single, ← hr_eq, powerSeriesPointsMap_rootSubgroupPoints,
      map_mul, map_pow, HahnSeries.ofPowerSeries_C, HahnSeries.ofPowerSeries_X, HahnSeries.C_apply]
    have hpow : (HahnSeries.single (1 : ℤ) (1 : k)) ^ r =
        HahnSeries.single (r : ℤ) (1 : k) := by
      induction r with
      | zero => simp [HahnSeries.single_zero_one]
      | succ n ih => rw [pow_succ, ih, HahnSeries.single_mul_single, one_mul, Nat.cast_succ]
    rw [hpow, HahnSeries.single_mul_single, zero_add, mul_one]
  have hrid_el : (ramifiedPowerSeriesRidRingEquiv k N).symm
      (PowerSeries.C c * PowerSeries.X ^ r) =
      ramifiedBasis k N ⟨d, hd_lt⟩ ⊗ₜ[O] (PowerSeries.C c * PowerSeries.X ^ q) := by
    have hramC : powerSeriesRamify k N (PowerSeries.C c) = PowerSeries.C c := by
      apply HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := k)
      rw [ofPowerSeries_powerSeriesRamify, HahnSeries.ofPowerSeries_C, HahnSeries.C_apply,
        laurentRamify_single, mul_zero]
    apply (ramifiedPowerSeriesRidRingEquiv k N).injective
    rw [RingEquiv.apply_symm_apply, ramifiedPowerSeriesRidRingEquiv_tmul, ramifiedBasis_apply,
      map_mul, map_pow, hramC, powerSeriesRamify_X, ← pow_mul]
    change PowerSeries.C c * PowerSeries.X ^ r =
      PowerSeries.C c * PowerSeries.X ^ ((N : ℕ) * q) * PowerSeries.X ^ d
    rw [mul_assoc, ← pow_add, hdiv]
  have hgO_eq : chevalleyPointsMap D (ramifiedPowerSeriesRidRingEquiv k N).symm.toRingHom g_ps =
      D.rootSubgroupPoints γ (O_N ⊗[O] O)
        (ofAdd (ramifiedBasis k N ⟨d, hd_lt⟩ ⊗ₜ[O]
          (PowerSeries.C c * PowerSeries.X ^ q))) := by
    dsimp only [g_ps]
    rw [chevalleyPointsMap_rootSubgroupPoints', RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
      hrid_el]
  by_cases hq : q = 0
  · have hd_eq : d = r := by rw [hq, mul_zero, zero_add] at hdiv; exact hdiv
    have hd_int : ((⟨d, hd_lt⟩ : Fin N).1 : ℤ) =
        facetRootInt D x γ + ((N : ℕ) : ℤ) * m := by
      change (d : ℤ) = _; rw [hd_eq, hr_eq]
    obtain ⟨f, hf⟩ := (weilFixed_integral_lift_iff k D x _).mpr ⟨g_ps, hconj.symm⟩
    rw [mem_parahoricIntegralSubgroup_iff]
    refine ⟨f, hf, ?_⟩
    dsimp only
    let _ : Algebra O k := (PowerSeries.constantCoeff (R := k)).toAlgebra
    let C := Polynomial k
    let _ : Algebra O C := Algebra.compHom C (PowerSeries.constantCoeff (R := k))
    let _ : IsScalarTower O k C := IsScalarTower.of_algebraMap_eq' rfl
    let _ : ConnectedSpace (PrimeSpectrum C) := inferInstance
    let g_C : D.points (O_N ⊗[O] C) :=
      D.rootSubgroupPoints γ (O_N ⊗[O] C)
        (ofAdd (ramifiedBasis k N ⟨d, hd_lt⟩ ⊗ₜ[O] (Polynomial.C c * Polynomial.X)))
    have hgC_mem : g_C ∈ twistFixedSubgroup k D x C :=
      rootSubgroupPoints_basis_mem_twistFixed k D x γ m ⟨d, hd_lt⟩ hd_int C
        (Polynomial.C c * Polynomial.X)
    let hO : weilFixedAlg k D x →ₐ[O] C :=
      ((weilFixedPointsEquiv k D x C).symm ⟨g_C, hgC_mem⟩).ofConv
    let h : (k ⊗[O] weilFixedAlg k D x) →ₐ[k] C :=
      (AlgHom.baseChangePointsMulEquiv (k := O) (K := k) (A := weilFixedAlg k D x) (R := C)
        (toConv hO)).ofConv
    let ev0 : C →ₐ[k] k := Polynomial.aeval (0 : k)
    let ev1 : C →ₐ[k] k := Polynomial.aeval (1 : k)
    have hp0 : ev0.comp h = Bialgebra.counitAlgHom k (k ⊗[O] weilFixedAlg k D x) := by
      let ev0O : C →ₐ[O] k :=
        { toRingHom := ev0.toRingHom
          commutes' := fun a => by
            change ev0 (algebraMap k C (PowerSeries.constantCoeff a)) =
              PowerSeries.constantCoeff a
            exact ev0.commutes _ }
      have hcomp0 := toConv_comp_baseChangePointsMulEquiv hO ev0 ev0O (fun _ => rfl)
      have hpt0 : weilFixedPointsEquiv k D x k (toConv (ev0O.comp hO)) = 1 := by
        apply Subtype.ext
        have hnat := weilFixedPointsEquiv_naturality k D x ev0O (toConv hO)
        rw [ofConv_toConv] at hnat
        have hhO : (weilFixedPointsEquiv k D x C (toConv hO)).1 = g_C := by
          dsimp only [hO]; rw [toConv_ofConv, MulEquiv.apply_symm_apply]
        rw [hnat, hhO]
        dsimp only [g_C]
        rw [chevalleyPointsMap_rootSubgroupPoints']
        simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        rw [ramified_lTensor_tmul']
        have h0 : ev0O (Polynomial.C c * Polynomial.X) = 0 := by
          change Polynomial.aeval (0 : k) (Polynomial.C c * Polynomial.X) = 0
          simp
        rw [h0, TensorProduct.tmul_zero, ofAdd_zero, map_one]; rfl
      have hEq0 : toConv (ev0O.comp hO) = 1 :=
        (weilFixedPointsEquiv k D x k).injective (hpt0.trans (map_one _).symm)
      rw [hEq0, map_one, convOne_eq_toConv_counitAlgHom] at hcomp0
      exact congrArg WithConv.ofConv hcomp0
    have hp1 : ev1.comp h = powerSeriesSpecializeHom k (weilFixedAlg k D x) f := by
      let ev1O : C →ₐ[O] k :=
        { toRingHom := ev1.toRingHom
          commutes' := fun a => by
            change ev1 (algebraMap k C (PowerSeries.constantCoeff a)) =
              PowerSeries.constantCoeff a
            exact ev1.commutes _ }
      let cHom : O →ₐ[O] k := Algebra.ofId O k
      have hcomp1 := toConv_comp_baseChangePointsMulEquiv hO ev1 ev1O (fun _ => rfl)
      have hsp := toConv_powerSeriesSpecializeHom k D x f
      have hrid : chevalleyPointsMap D (ramifiedPowerSeriesRidRingEquiv k N).toRingHom
          (weilFixedPointsEquiv k D x O (toConv f)).1 = g_ps :=
        powerSeriesPointsMap_injective k D
          ((weilFixed_integral_lift_rid k D x _ f hf).trans hconj)
      have hfO : (weilFixedPointsEquiv k D x O (toConv f)).1 =
          D.rootSubgroupPoints γ (O_N ⊗[O] O)
            (ofAdd (ramifiedBasis k N ⟨d, hd_lt⟩ ⊗ₜ[O]
              (PowerSeries.C c * PowerSeries.X ^ q))) := by
        rw [← hgO_eq, ← hrid, ← MonoidHom.comp_apply, ← chevalleyPointsMap_comp]
        have hid : (ramifiedPowerSeriesRidRingEquiv k N).symm.toRingHom.comp
            (ramifiedPowerSeriesRidRingEquiv k N).toRingHom = RingHom.id _ :=
          RingHom.ext fun z => by simp
        rw [hid, chevalleyPointsMap_id, MonoidHom.id_apply]
      have hpt1 : weilFixedPointsEquiv k D x k (toConv (ev1O.comp hO)) =
          weilFixedPointsEquiv k D x k (toConv (cHom.comp f)) := by
        apply Subtype.ext
        have hnat1 := weilFixedPointsEquiv_naturality k D x ev1O (toConv hO)
        have hnat2 := weilFixedPointsEquiv_naturality k D x cHom (toConv f)
        rw [ofConv_toConv] at hnat1 hnat2
        have hhO : (weilFixedPointsEquiv k D x C (toConv hO)).1 = g_C := by
          dsimp only [hO]; rw [toConv_ofConv, MulEquiv.apply_symm_apply]
        rw [hnat1, hnat2, hhO, hfO]
        dsimp only [g_C]
        rw [chevalleyPointsMap_rootSubgroupPoints', chevalleyPointsMap_rootSubgroupPoints']
        simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        rw [ramified_lTensor_tmul', ramified_lTensor_tmul']
        have hval : ev1O (Polynomial.C c * Polynomial.X) =
            cHom (PowerSeries.C c * PowerSeries.X ^ q) := by
          change Polynomial.aeval (1 : k) (Polynomial.C c * Polynomial.X) =
            PowerSeries.constantCoeff (PowerSeries.C c * PowerSeries.X ^ q)
          rw [hq]; simp
        rw [hval]
      have hEq1 : toConv (ev1O.comp hO) = toConv (cHom.comp f) :=
        (weilFixedPointsEquiv k D x k).injective hpt1
      rw [hEq1, ← hsp] at hcomp1
      exact congrArg WithConv.ofConv hcomp1
    have hpath := kernelPoint_mem_connectedComponent_of_connected_path k h ev1 ev0
    rwa [hp0, hp1] at hpath
  · refine mem_parahoricIntegralSubgroup_of_specialize_one k D x _ g_ps hconj ?_
    dsimp only
    let _ : Algebra O k := (PowerSeries.constantCoeff (R := k)).toAlgebra
    rw [hgO_eq, chevalleyPointsMap_rootSubgroupPoints']
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [ramified_lTensor_tmul']
    have hconst0 : Algebra.ofId O k (PowerSeries.C c * PowerSeries.X ^ q) = 0 := by
      change PowerSeries.constantCoeff (PowerSeries.C c * PowerSeries.X ^ q) = 0
      rw [map_mul, map_pow, PowerSeries.constantCoeff_X, zero_pow hq, mul_zero]
    rw [hconst0, TensorProduct.tmul_zero, ofAdd_zero, map_one]

private theorem rootSubgroupPoints_div_X_mem_parahoric (k : Type u) [Field k]
    (D : t.ChevalleyDatum ht) (x : Fin t.rank → ℚ) (γ : Fin t.numRoots) (m : ℕ)
    (a : PowerSeries k)
    (hge : ((facetDenom x : ℕ) : ℤ) ≤
      facetRootInt D x γ + ((facetDenom x : ℕ) : ℤ) * (m : ℤ)) :
    D.rootSubgroupPoints γ (LaurentSeries k)
        (ofAdd (HahnSeries.ofPowerSeries ℤ k (PowerSeries.X ^ m * a))) ∈
      parahoricIntegralSubgroup k D x := by
  let O := PowerSeries k; let N := facetDenom x; let O_N := RamifiedPowerSeries k N
  have hgeN : ((N : ℕ) : ℤ) ≤ facetRootInt D x γ + ((N : ℕ) : ℤ) * (m : ℤ) := hge
  let u : ℕ := (facetRootInt D x γ + ((N : ℕ) : ℤ) * (m : ℤ)).toNat
  have hu_nonneg : 0 ≤ facetRootInt D x γ + ((N : ℕ) : ℤ) * (m : ℤ) := by
    have := Int.natCast_nonneg (N : ℕ); omega
  have hu_eq : (u : ℤ) = facetRootInt D x γ + ((N : ℕ) : ℤ) * (m : ℤ) :=
    Int.toNat_of_nonneg hu_nonneg
  have hu_ge : (N : ℕ) ≤ u := by omega
  let q : ℕ := u / N; let d : ℕ := u % N
  have hq_ne : q ≠ 0 := (Nat.div_pos hu_ge N.pos).ne'
  have hd_lt : d < N := Nat.mod_lt u N.pos
  have hdiv : (N : ℕ) * q + d = u := Nat.div_add_mod u N
  let b : O := PowerSeries.X ^ d * powerSeriesRamify k N (PowerSeries.X ^ q * a)
  let g_ps : D.points O := D.rootSubgroupPoints γ O (ofAdd b)
  have hconj : facetConjMap k D x
      (D.rootSubgroupPoints γ (LaurentSeries k)
        (ofAdd (HahnSeries.ofPowerSeries ℤ k (PowerSeries.X ^ m * a)))) =
      powerSeriesPointsMap k D g_ps := by
    rw [facetConjMap_rootSubgroupPoints, powerSeriesPointsMap_rootSubgroupPoints]
    congr 2
    dsimp only [b]
    simp only [map_mul, map_pow]
    rw [ofPowerSeries_powerSeriesRamify, ofPowerSeries_powerSeriesRamify,
      HahnSeries.ofPowerSeries_X, laurentRamify_single, mul_one, ← mul_assoc, ← mul_assoc]
    have hpow : ∀ n : ℕ, (HahnSeries.single ((N : ℕ) : ℤ) (1 : k)) ^ n =
        HahnSeries.single (((N : ℕ) : ℤ) * (n : ℤ)) (1 : k) := fun n => by
      induction n with
      | zero => simp [HahnSeries.single_zero_one]
      | succ l ih =>
        rw [pow_succ, ih, HahnSeries.single_mul_single, one_mul, Nat.cast_succ]; ring_nf
    have hpow1 : ∀ n : ℕ, (HahnSeries.single (1 : ℤ) (1 : k)) ^ n =
        HahnSeries.single (n : ℤ) (1 : k) := fun n => by
      induction n with
      | zero => simp [HahnSeries.single_zero_one]
      | succ l ih => rw [pow_succ, ih, HahnSeries.single_mul_single, one_mul, Nat.cast_succ]
    have hlhs : HahnSeries.single (facetRootInt D x γ) (1 : k) *
        (HahnSeries.single ((N : ℕ) : ℤ) (1 : k)) ^ m =
        HahnSeries.single (u : ℤ) (1 : k) := by
      rw [hpow, HahnSeries.single_mul_single, one_mul, ← hu_eq]
    have hrhs : (HahnSeries.single (1 : ℤ) (1 : k)) ^ d *
        (HahnSeries.single ((N : ℕ) : ℤ) (1 : k)) ^ q =
        HahnSeries.single (u : ℤ) (1 : k) := by
      rw [hpow1, hpow, HahnSeries.single_mul_single, one_mul]
      congr 2; exact_mod_cast (by omega : d + (N : ℕ) * q = u)
    rw [hlhs, hrhs]
  have hrid_el : (ramifiedPowerSeriesRidRingEquiv k N).symm b =
      ramifiedBasis k N ⟨d, hd_lt⟩ ⊗ₜ[O] (PowerSeries.X ^ q * a) := by
    apply (ramifiedPowerSeriesRidRingEquiv k N).injective
    rw [RingEquiv.apply_symm_apply, ramifiedPowerSeriesRidRingEquiv_tmul, ramifiedBasis_apply]
    exact mul_comm _ _
  refine mem_parahoricIntegralSubgroup_of_specialize_one k D x _ g_ps hconj ?_
  dsimp only
  let _ : Algebra O k := (PowerSeries.constantCoeff (R := k)).toAlgebra
  rw [chevalleyPointsMap_rootSubgroupPoints', RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
    hrid_el, chevalleyPointsMap_rootSubgroupPoints']
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [ramified_lTensor_tmul']
  have hconst0 : Algebra.ofId O k (PowerSeries.X ^ q * a) = 0 := by
    change PowerSeries.constantCoeff (PowerSeries.X ^ q * a) = 0
    rw [map_mul, map_pow, PowerSeries.constantCoeff_X, zero_pow hq_ne, zero_mul]
  rw [hconst0, TensorProduct.tmul_zero, ofAdd_zero, map_one]

/-- For every point `x` in the closed fundamental alcove, the standard Iwahori subgroup
`chevalleyIwahori k D` is contained in `parahoricIntegralSubgroup k D x`. -/
theorem chevalleyIwahori_le_parahoricIntegralSubgroup (k : Type u) [Field k]
    (D : t.ChevalleyDatum ht) {x : Fin t.rank → ℚ}
    (hx :
      let _ : Nonempty (Fin t.numRoots) := ⟨t.simpleIndex ht ⟨0, t.rank_pos ht⟩⟩
      x ∈ RootPairing.closedFundamentalAlcove (t.rationalRootSystem ht) (t.rationalBase ht)) :
    chevalleyIwahori k D ≤ parahoricIntegralSubgroup k D x := by
  let _ : Nonempty (Fin t.numRoots) := ⟨t.simpleIndex ht ⟨0, t.rank_pos ht⟩⟩
  intro g hg
  obtain ⟨uNeg, huNeg, t₀, ht₀, uPos, huPos, rfl⟩ :=
    (mem_chevalleyIwahori_iff_exists_neg_torus_pos k D g).mp hg
  clear hg
  refine Subgroup.mul_mem _ (Subgroup.mul_mem _ ?_
    (integralTorus_le_parahoricIntegralSubgroup k D x ht₀)) ?_
  · rw [strictNegIwahori_def] at huNeg
    induction huNeg using Subgroup.closure_induction with
    | mem z hz =>
      obtain ⟨γ, a, hγ_neg, ha0, rfl⟩ := hz
      obtain ⟨a₁, rfl⟩ := powerSeries_exists_eq_X_mul' ha0
      let c₁ : k := PowerSeries.constantCoeff a₁
      obtain ⟨a₂, ha₂⟩ :=
        powerSeries_exists_eq_X_mul' (f := a₁ - PowerSeries.C c₁) (by simp [c₁])
      have ha_split : PowerSeries.X * a₁ =
          PowerSeries.C c₁ * PowerSeries.X + PowerSeries.X ^ 2 * a₂ := by
        have h1 : a₁ = PowerSeries.C c₁ + PowerSeries.X * a₂ := eq_add_of_sub_eq' ha₂
        rw [h1]; ring
      rw [ha_split, map_add, ofAdd_add, map_mul]
      have hroot_ge : -1 ≤ (t.rationalRootSystem ht).root' γ x :=
        (root'_mem_closedFundamentalAlcove_neg hx hγ_neg).1
      have h1 : D.rootSubgroupPoints γ (LaurentSeries k)
            (ofAdd (HahnSeries.ofPowerSeries ℤ k (PowerSeries.C c₁ * PowerSeries.X))) ∈
          parahoricIntegralSubgroup k D x := by
        have hsing : HahnSeries.ofPowerSeries ℤ k (PowerSeries.C c₁ * PowerSeries.X) =
            HahnSeries.single (1 : ℤ) c₁ := by
          rw [map_mul, HahnSeries.ofPowerSeries_C, HahnSeries.ofPowerSeries_X, HahnSeries.C_apply,
            HahnSeries.single_mul_single, zero_add, mul_one]
        rw [hsing]
        exact rootSubgroupPoints_single_mem_parahoricIntegralSubgroup k D x γ 1 c₁
          (by push_cast; linarith)
      have h2 : D.rootSubgroupPoints γ (LaurentSeries k)
            (ofAdd (HahnSeries.ofPowerSeries ℤ k (PowerSeries.X ^ 2 * a₂))) ∈
          parahoricIntegralSubgroup k D x := by
        refine rootSubgroupPoints_div_X_mem_parahoric k D x γ 2 a₂ ?_
        have hq : -((facetDenom x : ℕ) : ℚ) ≤ (facetRootInt D x γ : ℚ) := by
          rw [← facetDenom_mul_root' D x γ]
          have hN : (0 : ℚ) ≤ ((facetDenom x : ℕ) : ℚ) := by
            exact_mod_cast (facetDenom x).pos.le
          nlinarith
        have hint : -((facetDenom x : ℕ) : ℤ) ≤ facetRootInt D x γ := by exact_mod_cast hq
        omega
      exact Subgroup.mul_mem _ h1 h2
    | one => exact Subgroup.one_mem _
    | mul _ _ _ _ ih1 ih2 => exact Subgroup.mul_mem _ ih1 ih2
    | inv _ _ ih => exact Subgroup.inv_mem _ ih
  · obtain ⟨u_ps, hu_ps, rfl⟩ := (mem_integralPosPoints_iff k D uPos).mp huPos
    let lPos := (posRootsFinset (t.rationalRootSystem ht) (t.rationalBase ht)).toList
    have hlPos_mem : ∀ γ, γ ∈ lPos ↔
        γ ∈ posRoots (t.rationalRootSystem ht) (t.rationalBase ht) := fun γ => by
      dsimp only [lPos]; rw [Finset.mem_toList, mem_posRootsFinset]
    obtain ⟨b, hb⟩ := (mem_positivePoints_iff_exists_prod D (PowerSeries k)
      (Finset.nodup_toList _) hlPos_mem u_ps).mp hu_ps
    rw [← hb, map_list_prod, List.map_map]
    refine Subgroup.list_prod_mem _ fun z hz => ?_
    rw [List.mem_map] at hz; obtain ⟨γ, hγ, rfl⟩ := hz
    have hγ_pos := (hlPos_mem γ).mp hγ
    dsimp only [Function.comp_def]
    rw [powerSeriesPointsMap_rootSubgroupPoints]
    let c₀ : k := PowerSeries.constantCoeff (b γ)
    obtain ⟨a₁, ha₁⟩ :=
      powerSeries_exists_eq_X_mul' (f := b γ - PowerSeries.C c₀) (by simp [c₀])
    have hb_split : b γ = PowerSeries.C c₀ + PowerSeries.X ^ 1 * a₁ := by
      rw [pow_one]; exact eq_add_of_sub_eq' ha₁
    rw [hb_split, map_add, ofAdd_add, map_mul]
    have hroot_ge : 0 ≤ (t.rationalRootSystem ht).root' γ x :=
      (root'_mem_closedFundamentalAlcove_pos hx hγ_pos).1
    have h1 : D.rootSubgroupPoints γ (LaurentSeries k)
          (ofAdd (HahnSeries.ofPowerSeries ℤ k (PowerSeries.C c₀))) ∈
        parahoricIntegralSubgroup k D x := by
      rw [HahnSeries.ofPowerSeries_C, HahnSeries.C_apply]
      exact rootSubgroupPoints_single_mem_parahoricIntegralSubgroup k D x γ 0 c₀
        (by push_cast; linarith)
    have h2 : D.rootSubgroupPoints γ (LaurentSeries k)
          (ofAdd (HahnSeries.ofPowerSeries ℤ k (PowerSeries.X ^ 1 * a₁))) ∈
        parahoricIntegralSubgroup k D x := by
      refine rootSubgroupPoints_div_X_mem_parahoric k D x γ 1 a₁ ?_
      have hq : (0 : ℚ) ≤ (facetRootInt D x γ : ℚ) := by
        rw [← facetDenom_mul_root' D x γ]
        exact mul_nonneg (by exact_mod_cast (facetDenom x).pos.le) hroot_ge
      have hint : (0 : ℤ) ≤ facetRootInt D x γ := by exact_mod_cast hq
      omega
    exact Subgroup.mul_mem _ h1 h2

private theorem weylElement_mul_simpleCorootPoints_eq_root_prod' (k : Type u) [Field k]
    (D : t.ChevalleyDatum ht) (i : Fin t.rank) (s : (LaurentSeries k)ˣ) :
    D.weylElement (t.simpleIndex ht i) (LaurentSeries k) 1 *
        D.simpleCorootPoints i (LaurentSeries k) s =
      D.rootSubgroupPoints (t.simpleIndex ht i) (LaurentSeries k)
          (ofAdd (-((s⁻¹ : (LaurentSeries k)ˣ) : LaurentSeries k))) *
        (D.weylElement (t.simpleIndex ht i) (LaurentSeries k) 1 *
          D.rootSubgroupPoints (t.simpleIndex ht i) (LaurentSeries k)
            (ofAdd (-(s : LaurentSeries k))) *
          (D.weylElement (t.simpleIndex ht i) (LaurentSeries k) 1)⁻¹) *
        D.rootSubgroupPoints (t.simpleIndex ht i) (LaurentSeries k)
          (ofAdd (-((s⁻¹ : (LaurentSeries k)ˣ) : LaurentSeries k))) *
        D.simpleCorootPoints i (LaurentSeries k) (-1) := by
  let α := t.simpleIndex ht i
  let n := D.weylElement α (LaurentSeries k) 1
  have hex := D.weylElement_mul_rootSubgroup_mul_weylElement i (LaurentSeries k) (-s)
  simp only [Units.val_neg, inv_neg, neg_neg] at hex
  have h1 : D.simpleCorootPoints i (LaurentSeries k) s⁻¹ * n =
      D.rootSubgroupPoints α (LaurentSeries k)
          (ofAdd (-((s⁻¹ : (LaurentSeries k)ˣ) : LaurentSeries k))) *
        (n * D.rootSubgroupPoints α (LaurentSeries k) (ofAdd (-(s : LaurentSeries k))) * n) *
        D.rootSubgroupPoints α (LaurentSeries k)
          (ofAdd (-((s⁻¹ : (LaurentSeries k)ˣ) : LaurentSeries k))) := by
    have hinv_x : (D.rootSubgroupPoints α (LaurentSeries k)
          (ofAdd ((s⁻¹ : (LaurentSeries k)ˣ) : LaurentSeries k)))⁻¹ =
        D.rootSubgroupPoints α (LaurentSeries k)
          (ofAdd (-((s⁻¹ : (LaurentSeries k)ˣ) : LaurentSeries k))) := by
      rw [ofAdd_neg, map_inv]
    calc D.simpleCorootPoints i (LaurentSeries k) s⁻¹ * n
        = (D.rootSubgroupPoints α (LaurentSeries k)
              (ofAdd ((s⁻¹ : (LaurentSeries k)ˣ) : LaurentSeries k)))⁻¹ *
            (D.rootSubgroupPoints α (LaurentSeries k)
                (ofAdd ((s⁻¹ : (LaurentSeries k)ˣ) : LaurentSeries k)) *
              D.simpleCorootPoints i (LaurentSeries k) s⁻¹ * n *
              D.rootSubgroupPoints α (LaurentSeries k)
                (ofAdd ((s⁻¹ : (LaurentSeries k)ˣ) : LaurentSeries k))) *
            (D.rootSubgroupPoints α (LaurentSeries k)
              (ofAdd ((s⁻¹ : (LaurentSeries k)ˣ) : LaurentSeries k)))⁻¹ := by group
      _ = _ := by rw [hinv_x, ← hex]
  have hn_sq : n * n = D.simpleCorootPoints i (LaurentSeries k) (-1) :=
    D.weylElement_mul_self i (LaurentSeries k)
  have hcomm : D.simpleCorootPoints i (LaurentSeries k) (-1) *
      D.rootSubgroupPoints α (LaurentSeries k)
        (ofAdd (-((s⁻¹ : (LaurentSeries k)ˣ) : LaurentSeries k))) =
      D.rootSubgroupPoints α (LaurentSeries k)
        (ofAdd (-((s⁻¹ : (LaurentSeries k)ˣ) : LaurentSeries k))) *
      D.simpleCorootPoints i (LaurentSeries k) (-1) := by
    have hc := D.simpleCorootPoints_conj_rootSubgroup i (LaurentSeries k) (-1)
      (-((s⁻¹ : (LaurentSeries k)ˣ) : LaurentSeries k))
    simp only [Units.val_neg, Units.val_one, neg_sq, one_pow, one_mul] at hc
    exact mul_inv_eq_iff_eq_mul.mp hc
  rw [D.weylElement_mul_simpleCorootPoints i (LaurentSeries k) s, h1]
  have hn_mid : n * D.rootSubgroupPoints α (LaurentSeries k)
        (ofAdd (-(s : LaurentSeries k))) * n =
      (n * D.rootSubgroupPoints α (LaurentSeries k) (ofAdd (-(s : LaurentSeries k))) * n⁻¹) *
        D.simpleCorootPoints i (LaurentSeries k) (-1) := by
    calc n * D.rootSubgroupPoints α (LaurentSeries k) (ofAdd (-(s : LaurentSeries k))) * n
        = (n * D.rootSubgroupPoints α (LaurentSeries k)
              (ofAdd (-(s : LaurentSeries k))) * n⁻¹) * (n * n) := by group
      _ = _ := by rw [hn_sq]
  rw [hn_mid, mul_assoc, mul_assoc, hcomm]
  dsimp only [α, n]
  group

private theorem simpleCorootPoints_neg_one_mem_integralTorus' (k : Type u) [Field k]
    (D : t.ChevalleyDatum ht) (i : Fin t.rank) :
    D.simpleCorootPoints i (LaurentSeries k) (-1) ∈ integralTorus k D := by
  rw [D.simpleCorootPoints_eq_torusPoints, mem_integralTorus_iff]
  refine ⟨D.simpleCorootParameter i (PowerSeries k) (-1), ?_⟩
  rw [powerSeriesPointsMap_torusPoints]
  congr 1; funext r
  simp [D.simpleCorootParameter_apply]

/-- For a facet point `x ∈ alcoveFacet (affineNodeEquiv '' J)`, every simple reflection
representative `affineSimpleRep k D a` with `a ∈ J` lies in `parahoricIntegralSubgroup k D x`. -/
theorem affineSimpleRep_mem_parahoricIntegralSubgroup (k : Type u) [Field k]
    (D : t.ChevalleyDatum ht) {J : Set (Option (Fin t.rank))} {x : Fin t.rank → ℚ}
    (hx :
      let _ : Nonempty (Fin t.numRoots) := ⟨t.simpleIndex ht ⟨0, t.rank_pos ht⟩⟩
      x ∈ RootPairing.alcoveFacet (t.rationalRootSystem ht) (t.rationalBase ht)
        (affineNodeEquiv t ht '' J))
    {a : Option (Fin t.rank)} (haJ : a ∈ J) :
    (affineSimpleRep k D a : D.points (LaurentSeries k)) ∈ parahoricIntegralSubgroup k D x := by
  let _ : Nonempty (Fin t.numRoots) := ⟨t.simpleIndex ht ⟨0, t.rank_pos ht⟩⟩
  have hzero : (t.rationalBase ht).affineSimpleRoot (affineNodeEquiv t ht a) x = 0 :=
    ((RootPairing.mem_alcoveFacet (t.rationalRootSystem ht) (t.rationalBase ht)).mp hx).1
      (affineNodeEquiv t ht a) ⟨a, haJ, rfl⟩
  cases a with
  | some i =>
    rw [affineNodeEquiv_some, RootPairing.Base.affineSimpleRoot_some] at hzero
    have hneg_zero : (t.rationalRootSystem ht).root'
        ((t.simplyConnectedRootDatum ht).reflectionPerm (t.simpleIndex ht i)
          (t.simpleIndex ht i)) x = 0 := by
      rw [← DynkinType.reflectionPerm_rationalRootSystem, RootPairing.root'_reflectionPerm_self,
        LinearMap.neg_apply, hzero, neg_zero]
    have hrep : (affineSimpleRep k D (some i) : D.points (LaurentSeries k)) =
        D.weylElement (t.simpleIndex ht i) (LaurentSeries k) 1 *
          D.simpleCorootPoints i (LaurentSeries k) 1 := by
      rw [affineSimpleRep_some, map_one, mul_one]
    rw [hrep, weylElement_mul_simpleCorootPoints_eq_root_prod' k D i 1,
      D.weylElement_conj_rootSubgroupPoints i (t.simpleIndex ht i) (LaurentSeries k)]
    simp only [Units.val_one, inv_one]
    have hx1 : D.rootSubgroupPoints (t.simpleIndex ht i) (LaurentSeries k) (ofAdd (-1)) ∈
        parahoricIntegralSubgroup k D x := by
      rw [show (-1 : LaurentSeries k) = HahnSeries.single 0 (-1 : k) by
        simp [HahnSeries.single_zero_one]]
      exact rootSubgroupPoints_single_mem_parahoricIntegralSubgroup k D x (t.simpleIndex ht i) 0
        (-1) (by push_cast; linarith)
    have hy1 : D.rootSubgroupPoints
        ((t.simplyConnectedRootDatum ht).reflectionPerm (t.simpleIndex ht i)
          (t.simpleIndex ht i)) (LaurentSeries k)
        (ofAdd (((t.chevalleyWeylSign ht (t.simpleIndex ht i) (t.simpleIndex ht i) : ℤ) :
          LaurentSeries k) * -1)) ∈ parahoricIntegralSubgroup k D x := by
      have hval : ((t.chevalleyWeylSign ht (t.simpleIndex ht i) (t.simpleIndex ht i) : ℤ) :
            LaurentSeries k) * -1 =
          HahnSeries.single 0
            (-((t.chevalleyWeylSign ht (t.simpleIndex ht i) (t.simpleIndex ht i) : ℤ) : k)) := by
        rw [mul_neg, mul_one, ← Int.cast_neg,
          ← map_intCast (HahnSeries.C (Γ := ℤ) (R := k)), HahnSeries.C_apply, Int.cast_neg]
      rw [hval]
      exact rootSubgroupPoints_single_mem_parahoricIntegralSubgroup k D x _ 0 _
        (by push_cast; linarith)
    have hh1 : D.simpleCorootPoints i (LaurentSeries k) (-1) ∈ parahoricIntegralSubgroup k D x :=
      integralTorus_le_parahoricIntegralSubgroup k D x
        (simpleCorootPoints_neg_one_mem_integralTorus' k D i)
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ hx1 hy1) hx1) hh1
  | none =>
    rw [affineNodeEquiv_none, RootPairing.Base.affineSimpleRoot_none, sub_eq_zero] at hzero
    set θ := (t.rationalBase ht).highestRoot
    set mθ := (t.simplyConnectedRootDatum ht).reflectionPerm θ θ
    set l₀ := highestRootWeylWord t ht
    set i₀ := highestRootSimpleIndex t ht
    set α₀ := t.simpleIndex ht i₀
    set mα₀ := (t.simplyConnectedRootDatum ht).reflectionPerm α₀ α₀
    set m₀ := weylWordElem D (LaurentSeries k) l₀
    have hθ_spec := highestRootWeylWord_spec t ht
    have hm₀_mα₀ : (t.simplyConnectedRootDatum ht).weylGroupToPerm
        (t.geckWeylWordProd ht l₀) mα₀ = mθ := by
      apply (t.rationalRootSystem ht).root.injective
      have hlin : ∀ (l' : List (Fin t.rank)) (β : Fin t.numRoots),
          (t.rationalRootSystem ht).root
            ((t.simplyConnectedRootDatum ht).weylGroupToPerm (t.geckWeylWordProd ht l')
              ((t.simplyConnectedRootDatum ht).reflectionPerm β β)) =
          -(t.rationalRootSystem ht).root
            ((t.simplyConnectedRootDatum ht).weylGroupToPerm (t.geckWeylWordProd ht l') β) := by
        intro l'
        induction l' with
        | nil =>
          intro β
          rw [DynkinType.geckWeylWordProd_nil, map_one, Equiv.Perm.one_apply,
            Equiv.Perm.one_apply, ← DynkinType.reflectionPerm_rationalRootSystem,
            RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self]
        | cons j tl ih =>
          intro β
          rw [DynkinType.geckWeylWordProd_cons, map_mul, Equiv.Perm.mul_apply,
            Equiv.Perm.mul_apply, RootPairing.weylGroupToPerm_ofIdx_apply,
            RootPairing.weylGroupToPerm_ofIdx_apply,
            ← congrFun (DynkinType.reflectionPerm_rationalRootSystem t ht) (t.simpleIndex ht j),
            RootPairing.root_reflectionPerm, RootPairing.root_reflectionPerm, ih, map_neg]
      rw [hlin l₀ α₀, hθ_spec]; dsimp only [mθ]
      rw [← DynkinType.reflectionPerm_rationalRootSystem, RootPairing.root_reflectionPerm,
        RootPairing.reflection_apply_self]
    let K := LaurentSeries k
    obtain ⟨ε₁, hε₁⟩ := weylWordElem_conj_rootSubgroupPoints D K l₀ α₀
    obtain ⟨ε₂, hε₂⟩ := weylWordElem_conj_rootSubgroupPoints D K l₀ mα₀
    rw [hθ_spec] at hε₁; rw [hm₀_mα₀] at hε₂
    have hrootmθ : (t.rationalRootSystem ht).root' mθ x = -1 := by
      dsimp only [mθ]
      rw [← DynkinType.reflectionPerm_rationalRootSystem, RootPairing.root'_reflectionPerm_self,
        LinearMap.neg_apply, ← hzero]
    let u := laurentUniformizer k
    have hdecomp : (affineSimpleRep k D none : D.points K) =
        (m₀ * D.rootSubgroupPoints α₀ K (ofAdd (-((u⁻¹ : Kˣ) : K))) * m₀⁻¹) *
        (m₀ * (D.weylElement α₀ K 1 * D.rootSubgroupPoints α₀ K (ofAdd (-(u : K))) *
            (D.weylElement α₀ K 1)⁻¹) * m₀⁻¹) *
        (m₀ * D.rootSubgroupPoints α₀ K (ofAdd (-((u⁻¹ : Kˣ) : K))) * m₀⁻¹) *
        (m₀ * D.simpleCorootPoints i₀ K (-1) * m₀⁻¹) := by
      rw [affineSimpleRep_none, weylElement_mul_simpleCorootPoints_eq_root_prod' k D i₀ u]
      dsimp only [m₀, α₀, i₀, l₀, u, K]; group
    rw [hdecomp, hε₁, D.weylElement_conj_rootSubgroupPoints i₀ α₀ K, hε₂]
    have hxθ : D.rootSubgroupPoints θ K (ofAdd (((ε₁ : ℤ) : K) * -((u⁻¹ : Kˣ) : K))) ∈
        parahoricIntegralSubgroup k D x := by
      have hv : ((ε₁ : ℤ) : K) * -((u⁻¹ : Kˣ) : K) =
          HahnSeries.single (-1 : ℤ) (-((ε₁ : ℤ) : k)) := by
        have hinv : ((u⁻¹ : Kˣ) : K) = HahnSeries.single (-1 : ℤ) (1 : k) := by
          simpa [u] using laurentUniformizer_zpow k (-1)
        rw [hinv, ← map_intCast (HahnSeries.C (Γ := ℤ) (R := k)), HahnSeries.C_apply,
          ← HahnSeries.single_neg, HahnSeries.single_mul_single]; simp
      rw [hv]
      exact rootSubgroupPoints_single_mem_parahoricIntegralSubgroup k D x θ (-1) _
        (by push_cast; linarith)
    let sg : ℤ := t.chevalleyWeylSign ht α₀ α₀
    have hxmθ : D.rootSubgroupPoints mθ K
        (ofAdd (((ε₂ : ℤ) : K) * ((sg : K) * -(u : K)))) ∈
        parahoricIntegralSubgroup k D x := by
      have hv : ((ε₂ : ℤ) : K) * ((sg : K) * -(u : K)) =
          HahnSeries.single (1 : ℤ) (-(((ε₂ : ℤ) * sg : ℤ) : k)) := by
        have h1 : (u : K) = HahnSeries.single (1 : ℤ) (1 : k) := by
          simpa [u] using laurentUniformizer_zpow k 1
        rw [h1, ← mul_assoc, ← Int.cast_mul,
          ← map_intCast (HahnSeries.C (Γ := ℤ) (R := k)), HahnSeries.C_apply,
          ← HahnSeries.single_neg, HahnSeries.single_mul_single]; simp
      rw [hv]
      exact rootSubgroupPoints_single_mem_parahoricIntegralSubgroup k D x mθ 1 _
        (by push_cast; linarith)
    have hh0 : m₀ * D.simpleCorootPoints i₀ (LaurentSeries k) (-1) * m₀⁻¹ ∈
        parahoricIntegralSubgroup k D x := by
      have hm0W := weylWordElem_mem_weylSubgroup D (LaurentSeries k) l₀
      have htT := simpleCorootPoints_neg_one_mem_integralTorus' k D i₀
      have htW : D.simpleCorootPoints i₀ (LaurentSeries k) (-1) ∈
          D.weylSubgroup (LaurentSeries k) := (chevalleyIwahori_inf_weylSubgroup k D ▸ htT).2
      have hker := (affineWeylProj k D).normal_ker.conj_mem _
        ((mem_ker_affineWeylProj_iff k D ⟨_, htW⟩).mpr htT) ⟨m₀, hm0W⟩
      exact integralTorus_le_parahoricIntegralSubgroup k D x
        ((mem_ker_affineWeylProj_iff k D _).mp hker)
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ hxθ hxmθ) hxθ) hh0

/-- Forward inclusion: `P_J ≤ parahoricIntegralSubgroup k D x` for every facet point
`x ∈ alcoveFacet (affineNodeEquiv '' J)`. -/
theorem ambientParabolic_le_parahoricIntegralSubgroup (k : Type u) [Field k]
    (D : t.ChevalleyDatum ht) {J : Set (Option (Fin t.rank))} {x : Fin t.rank → ℚ}
    (hx :
      let _ : Nonempty (Fin t.numRoots) := ⟨t.simpleIndex ht ⟨0, t.rank_pos ht⟩⟩
      x ∈ RootPairing.alcoveFacet (t.rationalRootSystem ht) (t.rationalBase ht)
        (affineNodeEquiv t ht '' J)) :
    (chevalleyAffineTitsSystem k D).ambientParabolic
        ((chevalleyAffineTitsSimpleEquiv k D) ⁻¹' J) ≤
      parahoricIntegralSubgroup k D x := by
  let _ : Nonempty (Fin t.numRoots) := ⟨t.simpleIndex ht ⟨0, t.rank_pos ht⟩⟩
  rw [ambientParabolic_eq_iwahori_sup_closure_simpleRep]
  refine sup_le
    (chevalleyIwahori_le_parahoricIntegralSubgroup k D
      (RootPairing.alcoveFacet_subset_closedFundamentalAlcove _ _ _ hx)) ?_
  rw [Subgroup.closure_le]
  rintro _ ⟨a, ha, rfl⟩
  exact affineSimpleRep_mem_parahoricIntegralSubgroup k D hx ha

end ForwardInclusion

/-! ### 3. Field-Extension Descent for `chevalleyAffineConnected` -/

section FieldDescent

private noncomputable def laurentSeriesMap {k L : Type u} [Field k] [Field L] (ι : k →+* L) :
    LaurentSeries k →+* LaurentSeries L where
  toFun f := f.map ι
  map_one' := HahnSeries.map_one ι.toMonoidWithZeroHom
  map_mul' _ _ := HahnSeries.map_mul ι.toNonUnitalRingHom
  map_zero' := HahnSeries.map_zero ι.toZeroHom
  map_add' _ _ := HahnSeries.map_add ι.toAddMonoidHom

private theorem laurentSeriesMap_coeff {k L : Type u} [Field k] [Field L] (ι : k →+* L)
    (f : LaurentSeries k) (n : ℤ) :
    (laurentSeriesMap ι f).coeff n = ι (f.coeff n) := rfl

private theorem laurentSeriesMap_order {k L : Type u} [Field k] [Field L] (ι : k →+* L)
    (f : LaurentSeries k) :
    (laurentSeriesMap ι f).order = f.order := by
  by_cases hf : f = 0
  · subst hf; simp
  · have hne : laurentSeriesMap ι f ≠ 0 := by
      intro h0
      apply hf
      ext n
      have hc := congrArg (fun z : LaurentSeries L => z.coeff n) h0
      exact ι.injective (by simpa [laurentSeriesMap_coeff] using hc)
    have hsupp : (laurentSeriesMap ι f).support = f.support := by
      ext n; simp [HahnSeries.mem_support, laurentSeriesMap_coeff, map_ne_zero_iff ι ι.injective]
    rw [HahnSeries.order_of_ne hne, HahnSeries.order_of_ne hf]
    apply le_antisymm
    · exact Set.IsWF.min_le _ (HahnSeries.support_nonempty_iff.mpr hne)
        (by rw [hsupp]; exact Set.IsWF.min_mem _ (HahnSeries.support_nonempty_iff.mpr hf))
    · exact Set.IsWF.min_le _ (HahnSeries.support_nonempty_iff.mpr hf)
        (by rw [← hsupp]; exact Set.IsWF.min_mem _ (HahnSeries.support_nonempty_iff.mpr hne))

private theorem laurentSeriesMap_ofPowerSeries {k L : Type u} [Field k] [Field L] (ι : k →+* L)
    (f : PowerSeries k) :
    laurentSeriesMap ι (HahnSeries.ofPowerSeries ℤ k f) =
      HahnSeries.ofPowerSeries ℤ L (PowerSeries.map ι f) := by
  ext n; rw [laurentSeriesMap_coeff]
  cases n with
  | ofNat m =>
    change ι ((HahnSeries.ofPowerSeries ℤ k f).coeff (m : ℤ)) =
      (HahnSeries.ofPowerSeries ℤ L (PowerSeries.map ι f)).coeff (m : ℤ)
    rw [HahnSeries.ofPowerSeries_apply_coeff, HahnSeries.ofPowerSeries_apply_coeff,
      PowerSeries.coeff_map]
  | negSucc m =>
    have h1 : (HahnSeries.ofPowerSeries ℤ k f).coeff (Int.negSucc m) = 0 :=
      (HahnSeries.mem_nonnegSubring_iff_coeff_eq_zero.mp
        ((mem_nonnegSubring_iff_mem_ofPowerSeries_range k _).mpr ⟨f, rfl⟩)) _ (by omega)
    have h2 : (HahnSeries.ofPowerSeries ℤ L (PowerSeries.map ι f)).coeff (Int.negSucc m) = 0 :=
      (HahnSeries.mem_nonnegSubring_iff_coeff_eq_zero.mp
        ((mem_nonnegSubring_iff_mem_ofPowerSeries_range L _).mpr ⟨_, rfl⟩)) _ (by omega)
    rw [h1, h2, map_zero]

private theorem laurentSeriesMap_single {k L : Type u} [Field k] [Field L] (ι : k →+* L)
    (m : ℤ) (c : k) :
    laurentSeriesMap ι (HahnSeries.single m c) = HahnSeries.single m (ι c) := by
  ext n; rw [laurentSeriesMap_coeff]
  by_cases h : n = m
  · subst h; simp
  · simp [HahnSeries.coeff_single_of_ne h]

private theorem laurentSeriesMap_laurentRamify {k L : Type u} [Field k] [Field L] (ι : k →+* L)
    (N : ℕ+) (f : LaurentSeries k) :
    laurentSeriesMap ι (laurentRamify k N f) = laurentRamify L N (laurentSeriesMap ι f) := by
  ext n; rw [laurentSeriesMap_coeff]
  by_cases hdvd : ((N : ℕ) : ℤ) ∣ n
  · obtain ⟨q, rfl⟩ := hdvd
    rw [laurentRamify_coeff_mul, laurentRamify_coeff_mul, laurentSeriesMap_coeff]
  · rw [laurentRamify_coeff_of_not_dvd k N f hdvd, laurentRamify_coeff_of_not_dvd L N _ hdvd,
      map_zero]

private theorem chevalleyPointsMap_laurentSeriesMap_facetConjMap {k L : Type u} [Field k]
    [Field L] (ι : k →+* L) (D : t.ChevalleyDatum ht) (x : Fin t.rank → ℚ)
    (g : D.points (LaurentSeries k)) :
    chevalleyPointsMap D (laurentSeriesMap ι) (facetConjMap k D x g) =
      facetConjMap L D x (chevalleyPointsMap D (laurentSeriesMap ι) g) := by
  apply Subtype.ext; apply Units.ext; refine Matrix.ext fun i j => ?_
  rw [coe_chevalleyPointsMap, Matrix.GeneralLinearGroup.map_apply, coe_facetConjMap_apply,
    coe_facetConjMap_apply, coe_chevalleyPointsMap, Matrix.GeneralLinearGroup.map_apply, map_mul,
    laurentSeriesMap_single, map_one, laurentSeriesMap_laurentRamify]

private theorem mem_chevalleyAffineConnected_of_field_extension {k L : Type u} [Field k] [Field L]
    (ι : k →+* L) (D : t.ChevalleyDatum ht) (g : D.points (LaurentSeries k))
    (hgL : chevalleyPointsMap D (laurentSeriesMap ι) g ∈ chevalleyAffineConnected L D) :
    g ∈ chevalleyAffineConnected k D := by
  have hg : g ∈ chevalleyElemPoints D (LaurentSeries k) ⊔
      (D.torusPoints (LaurentSeries k)).range := by
    rw [chevalleyElemPoints_sup_torusPoints_eq_gen, chevalleyGenPoints_eq_top]; trivial
  have hnorm := chevalleyElemPoints_normal D (LaurentSeries k)
  rw [← SetLike.mem_coe, Subgroup.coe_mul_of_right_le_normalizer_left _ _ (by
    rw [Subgroup.normalizer_eq_top_iff.mpr hnorm]; exact le_top)] at hg
  obtain ⟨e, he, _, ⟨s, rfl⟩, rfl⟩ := hg
  have heL : chevalleyPointsMap D (laurentSeriesMap ι) e ∈ chevalleyAffineConnected L D := by
    rw [chevalleyAffineConnected_def]; refine Subgroup.mem_sup_left ?_
    rw [chevalleyElemPoints_def] at he ⊢; clear hgL
    induction he using Subgroup.closure_induction with
    | mem y hy =>
      obtain ⟨γ, a, rfl⟩ := Set.mem_iUnion.mp hy
      rw [← ofAdd_toAdd a, chevalleyPointsMap_rootSubgroupPoints']
      exact Subgroup.subset_closure (Set.mem_iUnion.mpr ⟨γ, _, rfl⟩)
    | one => rw [map_one]; exact Subgroup.one_mem _
    | mul _ _ _ _ ih1 ih2 => rw [map_mul]; exact Subgroup.mul_mem _ ih1 ih2
    | inv _ _ ih => rw [map_inv]; exact Subgroup.inv_mem _ ih
  rw [map_mul] at hgL
  have htL : chevalleyPointsMap D (laurentSeriesMap ι) (D.torusPoints (LaurentSeries k) s) ∈
      chevalleyAffineConnected L D := by
    simpa [inv_mul_cancel_left] using Subgroup.mul_mem _ (Subgroup.inv_mem _ heL) hgL
  rw [chevalleyPointsMap_torusPoints, torusPoints_mem_chevalleyAffineConnected_iff] at htL
  have hval : torusValVec L (fun r => Units.map (laurentSeriesMap ι).toMonoidHom (s r)) =
      torusValVec k s := by
    apply Multiplicative.toAdd.injective; ext r
    simp only [torusValVec_apply, Units.coe_map]
    exact laurentSeriesMap_order ι (s r : LaurentSeries k)
  rw [hval] at htL
  exact Subgroup.mul_mem _ (by rw [chevalleyAffineConnected_def]; exact Subgroup.mem_sup_left he)
    ((torusPoints_mem_chevalleyAffineConnected_iff k D s).mpr htL)

end FieldDescent

/-! ### 4. Reverse Inclusion and Exact Parahoric Equality -/

section ExactEquality

/-- **Reverse inclusion into the connected loop group**: for every point `x` in the closed
fundamental alcove, `parahoricIntegralSubgroup k D x ≤ chevalleyAffineConnected k D`. -/
theorem parahoricIntegralSubgroup_le_chevalleyAffineConnected (k : Type u) [Field k]
    (D : t.ChevalleyDatum ht) {x : Fin t.rank → ℚ}
    (hx :
      let _ : Nonempty (Fin t.numRoots) := ⟨t.simpleIndex ht ⟨0, t.rank_pos ht⟩⟩
      x ∈ RootPairing.closedFundamentalAlcove (t.rationalRootSystem ht) (t.rationalBase ht)) :
    parahoricIntegralSubgroup k D x ≤ chevalleyAffineConnected k D := by
  let _ : Nonempty (Fin t.numRoots) := ⟨t.simpleIndex ht ⟨0, t.rank_pos ht⟩⟩
  let _ : Algebra (PowerSeries k) k := (PowerSeries.constantCoeff (R := k)).toAlgebra
  intro g hg
  obtain ⟨f, hf, hconn⟩ := (mem_parahoricIntegralSubgroup_iff k D x g).mp hg
  let q : facetCentralizerAlg k D x →ₐ[k] k :=
    (powerSeriesSpecializeHom k (weilFixedAlg k D x) f).comp
      (weilFixedSpecialToCentralizer k D x).toAlgHom
  have hq_conn : (AlgHom.kernelPoint q : PrimeSpectrum (facetCentralizerAlg k D x)) ∈
      connectedComponent
        (Bialgebra.augmentationPoint k (facetCentralizerAlg k D x) :
          PrimeSpectrum (facetCentralizerAlg k D x)) := by
    let φ := weilFixedSpecialToCentralizer k D x
    have hcomap_q : PrimeSpectrum.comap φ.toAlgHom.toRingHom
        (AlgHom.kernelPoint (powerSeriesSpecializeHom k (weilFixedAlg k D x) f)) =
        AlgHom.kernelPoint q :=
      AlgHom.comap_kernelPoint (powerSeriesSpecializeHom k (weilFixedAlg k D x) f) φ.toAlgHom
    have hcomap_aug : PrimeSpectrum.comap φ.toAlgHom.toRingHom
        (Bialgebra.augmentationPoint k (k ⊗[PowerSeries k] weilFixedAlg k D x) :
          PrimeSpectrum (k ⊗[PowerSeries k] weilFixedAlg k D x)) =
        Bialgebra.augmentationPoint k (facetCentralizerAlg k D x) := by
      have hc : (Bialgebra.counitAlgHom k (k ⊗[PowerSeries k] weilFixedAlg k D x)).comp
          φ.toAlgHom = Bialgebra.counitAlgHom k (facetCentralizerAlg k D x) := by
        ext a; exact LinearMap.congr_fun φ.counit_comp a
      have h1 := AlgHom.comap_kernelPoint
        (Bialgebra.counitAlgHom k (k ⊗[PowerSeries k] weilFixedAlg k D x)) φ.toAlgHom
      rw [hc] at h1; exact h1
    rw [← hcomap_q, ← hcomap_aug]
    exact (PrimeSpectrum.continuous_comap φ.toAlgHom.toRingHom).mapsTo_connectedComponent _ hconn
  let L := AlgebraicClosure k
  let ι : k →+* L := algebraMap k L
  let g_ps : D.points (PowerSeries k) :=
    chevalleyPointsMap D (ramifiedPowerSeriesRidRingEquiv k (facetDenom x)).toRingHom
      (weilFixedPointsEquiv k D x (PowerSeries k) (toConv f)).1
  have hconj : powerSeriesPointsMap k D g_ps = facetConjMap k D x g :=
    weilFixed_integral_lift_rid k D x g f hf
  have hspec : chevalleyBaseChangePointsEquiv D k k
      (toConv (q.comp (Ideal.Quotient.mkₐ k
        (BialgHom.centralizerHopfIdeal (facetMuNHom k D x)).toIdeal))) =
      ev0PointsMap k D g_ps := by
    have hev_eq : chevalleyPointsMap D (PowerSeries.constantCoeff (R := k)) g_ps =
        ev0PointsMap k D g_ps :=
      Subtype.ext (by rw [coe_chevalleyPointsMap, coe_ev0PointsMap])
    rw [← hev_eq]; exact weilFixedSpecialToCentralizer_specialize k D x f
  obtain ⟨p, hp⟩ := facetCentralizerIdCompToPoints_of_connectedComponent k D x L q hq_conn
  rw [hspec] at hp
  obtain ⟨p₁, p₂, hp_mul, hm₁_big, hm₂_big⟩ :=
    exists_mul_mem_bigCell_of_facetCentralizerIdComp k D x p
  let m₁ : D.points L := facetCentralizerIdCompToPoints k D x L p₁
  let m₂ : D.points L := facetCentralizerIdCompToPoints k D x L p₂
  obtain ⟨g₁, hg₁_conn, hg₁_conj⟩ := lift_centralizer_bigCell_point L D x m₁ hm₁_big
    (facetCentralizerIdCompToPoints_commute_muN k D x L p₁)
  obtain ⟨g₂, hg₂_conn, hg₂_conj⟩ := lift_centralizer_bigCell_point L D x m₂ hm₂_big
    (facetCentralizerIdCompToPoints_commute_muN k D x L p₂)
  let g_L : D.points (LaurentSeries L) := chevalleyPointsMap D (laurentSeriesMap ι) g
  let g_ps_L : D.points (PowerSeries L) := chevalleyPointsMap D (PowerSeries.map ι) g_ps
  have hconj_L : facetConjMap L D x g_L = powerSeriesPointsMap L D g_ps_L := by
    dsimp only [g_L, g_ps_L]
    rw [← chevalleyPointsMap_laurentSeriesMap_facetConjMap, ← hconj]
    apply Subtype.ext
    rw [coe_chevalleyPointsMap, coe_powerSeriesPointsMap, coe_powerSeriesPointsMap,
      coe_chevalleyPointsMap D (PowerSeries.map ι) g_ps, ← MonoidHom.comp_apply,
      ← Matrix.GeneralLinearGroup.map_comp, ← MonoidHom.comp_apply,
      ← Matrix.GeneralLinearGroup.map_comp]
    have hring : (laurentSeriesMap ι).comp (HahnSeries.ofPowerSeries ℤ k) =
        (HahnSeries.ofPowerSeries ℤ L).comp (PowerSeries.map ι) :=
      RingHom.ext fun a => laurentSeriesMap_ofPowerSeries ι a
    rw [hring]
  have hev_L : ev0PointsMap L D g_ps_L = m₁ * m₂ := by
    have hev_nat : ev0PointsMap L D g_ps_L = chevalleyPointsMap D ι (ev0PointsMap k D g_ps) := by
      dsimp only [g_ps_L]; apply Subtype.ext
      rw [coe_ev0PointsMap, coe_chevalleyPointsMap D (PowerSeries.map ι) g_ps,
        coe_chevalleyPointsMap D ι, coe_ev0PointsMap, ← MonoidHom.comp_apply,
        ← Matrix.GeneralLinearGroup.map_comp, ← MonoidHom.comp_apply,
        ← Matrix.GeneralLinearGroup.map_comp]
      have hring : (PowerSeries.constantCoeff (R := L)).comp (PowerSeries.map ι) =
          ι.comp (PowerSeries.constantCoeff (R := k)) := RingHom.ext fun a => by
        change PowerSeries.constantCoeff (PowerSeries.map ι a) = ι (PowerSeries.constantCoeff a)
        rw [← PowerSeries.coeff_zero_eq_constantCoeff,
          ← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map]
      rw [hring]
    rw [hev_nat, ← hp, ← hp_mul, map_mul]
  let g' : D.points (LaurentSeries L) := (g₁ * g₂)⁻¹ * g_L
  let h_ps : D.points (PowerSeries L) :=
    (chevalleyPointsMap D (PowerSeries.C (R := L)) (m₁ * m₂))⁻¹ * g_ps_L
  have hconj_g' : facetConjMap L D x g' = powerSeriesPointsMap L D h_ps := by
    dsimp only [g', h_ps]
    rw [map_mul, map_inv, map_mul, hg₁_conj, hg₂_conj, hconj_L, map_mul, map_inv, map_mul,
      map_mul]
  have hev_g' : ev0PointsMap L D h_ps = 1 := by
    dsimp only [h_ps]; rw [map_mul, map_inv, hev_L]
    have hconstC : ev0PointsMap L D (chevalleyPointsMap D (PowerSeries.C (R := L)) (m₁ * m₂)) =
        m₁ * m₂ := by
      apply Subtype.ext
      rw [coe_ev0PointsMap, coe_chevalleyPointsMap, ← MonoidHom.comp_apply,
        ← Matrix.GeneralLinearGroup.map_comp]
      have hid : (PowerSeries.constantCoeff (R := L)).comp (PowerSeries.C (R := L)) =
          RingHom.id L := RingHom.ext fun c => by simp
      rw [hid]; apply Units.ext; refine Matrix.ext fun i j => ?_; simp
    rw [hconstC, inv_mul_cancel]
  have hg'_conn : g' ∈ chevalleyAffineConnected L D :=
    chevalleyIwahori_le_affineConnected L D
      (mem_chevalleyIwahori_of_facetConjMap_constantCoeff_eq_one L D hx hconj_g' hev_g')
  have hgL_conn : g_L ∈ chevalleyAffineConnected L D := by
    have heq : g_L = (g₁ * g₂) * g' := by dsimp only [g']; group
    rw [heq]; exact Subgroup.mul_mem _ (Subgroup.mul_mem _ hg₁_conn hg₂_conn) hg'_conn
  exact mem_chevalleyAffineConnected_of_field_extension ι D g hgL_conn

/-- **Exact identification of the parahoric integral points subgroup with `P_J`**: for every proper
subset `J` of affine Dynkin nodes and every facet point `x ∈ alcoveFacet (affineNodeEquiv '' J)`,
`parahoricIntegralSubgroup k D x = T.ambientParabolic (e ⁻¹' J)`. -/
theorem parahoricIntegralSubgroup_eq_ambientParabolic (k : Type u) [Field k]
    (D : t.ChevalleyDatum ht) {J : Set (Option (Fin t.rank))} {x : Fin t.rank → ℚ}
    (hx :
      let _ : Nonempty (Fin t.numRoots) := ⟨t.simpleIndex ht ⟨0, t.rank_pos ht⟩⟩
      x ∈ RootPairing.alcoveFacet (t.rationalRootSystem ht) (t.rationalBase ht)
        (affineNodeEquiv t ht '' J)) :
    parahoricIntegralSubgroup k D x =
      (chevalleyAffineTitsSystem k D).ambientParabolic
        ((chevalleyAffineTitsSimpleEquiv k D) ⁻¹' J) := by
  let _ : Nonempty (Fin t.numRoots) := ⟨t.simpleIndex ht ⟨0, t.rank_pos ht⟩⟩
  have hxA := RootPairing.alcoveFacet_subset_closedFundamentalAlcove _ _ _ hx
  refine eq_ambientParabolic_of_iwahori_le k D
    (chevalleyIwahori_le_parahoricIntegralSubgroup k D hxA)
    (parahoricIntegralSubgroup_le_chevalleyAffineConnected k D hxA) ?_
  intro a; constructor
  · intro ha
    obtain ⟨f, hf, -⟩ := (mem_parahoricIntegralSubgroup_iff k D x _).mp ha
    have hrange : facetConjMap k D x (affineSimpleRep k D a) ∈ (powerSeriesPointsMap k D).range :=
      (weilFixed_integral_lift_iff k D x _).mp ⟨f, hf⟩
    have hMP := (mem_moyPrasadAutSubgroup_iff_facetConjMap_mem_range k D x _).mpr hrange
    exact (affineSimpleRep_mem_moyPrasad_iff_of_mem_alcoveFacet k D hx a).mp hMP
  · exact affineSimpleRep_mem_parahoricIntegralSubgroup k D hx

end ExactEquality

end AlgebraicGeometry.Parahoric
