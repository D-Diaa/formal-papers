/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicGeometry.BrillNoetherModuli.ModuliNumerics
import PaperLib.AlgebraicGeometry.BrillNoetherModuli.FlagBundleVanish
import PaperLib.AlgebraicGeometry.BrillNoetherModuli.CurvePowerLocus
import TauCeti.FieldTheory.FunctionField.Place.Existence
import TauCeti.AlgebraicGeometry.Scheme.Place.Proper
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.SerreDuality

/-!
# Proof of the Kempf–Kleiman–Laksov Brill–Noether Existence Theorem

This module assembles the flag-bundle vanishing theorem (`FlagBundleVanish`), the
Euler-characteristic-to-cohomology bridge on curve powers (`CurvePowerEuler`), the
Brill–Noether evaluation bundle package (`CurvePowerBundle`, `CurvePowerLocus`), and the
Kempf–Laksov determinantal nonvanishing theorem (`FlagPushDet`) into a complete proof in Lean with
standard axioms of the Kempf–Kleiman–Laksov Brill–Noether existence theorem.

## Main declarations

In `TauCeti.AlgebraicGeometry.RegularProperCurveCat`:

* `kempfKleimanLaksov_existence_proof`: pure-proof under standard Lean axioms that for every
  smooth proper curve $C$
  over an algebraically closed field $k$ of arbitrary characteristic and every $r \in \mathbb{N}$,
  $d \in \mathbb{Z}$ with $\rho(g(C), r, d) \ge 0$, the Brill–Noether locus $W^r_d(C)$ is nonempty.
-/

public section

universe u

open CategoryTheory _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Scheme.Modules
open AlgebraicGeometry.BrillNoetherModuli
open AlgebraicGeometry.BrillNoetherModuli.CurvePowerCohom
open AlgebraicGeometry.BrillNoetherModuli.FlagPushPoly
open AlgebraicGeometry.BrillNoetherModuli.LineBundleFiltration
open AlgebraicGeometry.BrillNoetherModuli.FlagBundleTower
open AlgebraicGeometry.BrillNoetherModuli.CurvePowerEuler
open AlgebraicGeometry.BrillNoetherModuli.CurvePowerEuler.CurveLineBundleSpec
open AlgebraicGeometry.BrillNoetherModuli.CurvePowerBundle
open AlgebraicGeometry.BrillNoetherModuli.CurvePowerLocus
open AlgebraicGeometry.BrillNoetherModuli.FlagBundleVanish

namespace TauCeti.AlgebraicGeometry.RegularProperCurveCat

open scoped PaperLib.AlgebraicGeometry.Curves

/-- Any regular proper curve over an algebraically closed field has arbitrarily many pairwise
distinct `k`-rational points. -/
private lemma exists_injective_kPoints {k : Type u} [Field k] [IsAlgClosed k]
    (C : RegularProperCurveCat k) (f : ℕ) :
    ∃ R : Fin f → (Spec (.of k) ⟶ C.toScheme),
      (∀ i, R i ≫ (C.toScheme ↘ Spec (.of k)) = 𝟙 (Spec (.of k))) ∧
      Function.Injective (fun i : Fin f ↦ R i (IsLocalRing.closedPoint k)) := by
  have _ : Infinite (Place k C.toScheme.functionField) :=
    Place.infinite (PaperLib.AlgebraicGeometry.Curves.isFunctionField C)
  have _ : Infinite (CodimensionOnePoint C.toScheme) :=
    (Equiv.infinite_iff (CodimensionOnePoint.equivPlace (k := k)
      (PaperLib.AlgebraicGeometry.Curves.valuativeCriterion_existence C)
      (PaperLib.AlgebraicGeometry.Curves.coheight_le_one C))).mpr inferInstance
  let pts : Fin f → CodimensionOnePoint C.toScheme :=
    fun i ↦ Infinite.natEmbedding (CodimensionOnePoint C.toScheme) i.val
  have hptsInj : Function.Injective pts :=
    (Infinite.natEmbedding (CodimensionOnePoint C.toScheme)).injective.comp Fin.val_injective
  have hclosed : ∀ i : Fin f, IsClosed ({(pts i : C.toScheme)} : Set C.toScheme) := fun i ↦
    TauCeti.isClosed_singleton_of_forall_coheight_le_one_of_coheight_eq_one
      (PaperLib.AlgebraicGeometry.Curves.coheight_le_one C) (pts i).property
  refine ⟨fun i ↦ pointOfClosedPoint (C.toScheme ↘ Spec (.of k)) (pts i).1 (hclosed i),
    fun i ↦ pointOfClosedPoint_comp (C.toScheme ↘ Spec (.of k)) (pts i).1 (hclosed i), ?_⟩
  intro i j hij
  have hi := pointOfClosedPoint_apply (C.toScheme ↘ Spec (.of k)) (pts i).1 (hclosed i)
    (IsLocalRing.closedPoint k)
  have hj := pointOfClosedPoint_apply (C.toScheme ↘ Spec (.of k)) (pts j).1 (hclosed j)
    (IsLocalRing.closedPoint k)
  exact hptsInj (Subtype.ext (hi.symm.trans (hij.trans hj)))

/-- The Euler degree of `𝒪_C(m P₀)` equals `m`. -/
private lemma eulerDegree_invTensorPow_pointSheaf {k : Type u} [Field k] [IsAlgClosed k]
    (C : RegularProperCurveCat k) (P₀ : Spec (.of k) ⟶ C.toScheme)
    (hP₀ : P₀ ≫ (C.toScheme ↘ Spec (.of k)) = 𝟙 (Spec (.of k))) (m : ℕ) :
    (invTensorPow (pointSheaf C P₀ hP₀) m).eulerDegree k = (m : ℤ) := by
  have := smoothOfRelativeDimension_regularProperCurve C
  rw [← LineBundleClass.eulerDegree_mk, mk_invTensorPow, mk_pointSheaf,
    ← zpow_natCast, eulerDegree_zpow_of_smooth, eulerDegree_pointLineBundleClass_of_smooth,
    mul_one]

/-- For every `m : ℕ`, the effective line bundle `𝒪_C(m P₀)` has `h⁰ ≥ 1`. -/
private lemma one_le_h0_invTensorPow_pointSheaf {k : Type u} [Field k] [IsAlgClosed k]
    (C : RegularProperCurveCat k) (P₀ : Spec (.of k) ⟶ C.toScheme)
    (hP₀ : P₀ ≫ (C.toScheme ↘ Spec (.of k)) = 𝟙 (Spec (.of k))) (m : ℕ) :
    1 ≤ (invTensorPow (pointSheaf C P₀ hP₀) m).h0 k := by
  have := smoothOfRelativeDimension_regularProperCurve C
  have _ : IsClosedImmersion P₀ := Scheme.Hom.isClosedImmersion_of_comp_eq_id P₀ hP₀
  induction m with
  | zero =>
    rw [invTensorPow_zero, InvertibleSheaf.h0_def,
      SchemeWeilDivisor.finrank_cohomology_zero_trivial_eq_one_of_isIntegrallyClosedIn
        (PaperLib.AlgebraicGeometry.Curves.valuativeCriterion_existence C)
        (PaperLib.AlgebraicGeometry.Curves.coheight_le_one C)
        (PaperLib.AlgebraicGeometry.Curves.isFunctionField C)
        isIntegrallyClosedIn_of_isAlgClosed]
  | succ m ih =>
    have hI := (Scheme.Hom.isRelativeEffectiveCartier_ker_of_smoothOfRelativeDimension P₀
      hP₀).isEffectiveCartier
    obtain ⟨S, hS, hS1, hS2, _⟩ :=
      exists_shortExact_twist_cartierDual P₀ hI (invTensorPow (pointSheaf C P₀ hP₀) m)
    have hfinB : FiniteDimensional k
        (Cohomology ((invTensorPow (pointSheaf C P₀ hP₀) m).tensorProduct
          hI.toInvertibleSheaf.dual).obj 0) :=
      InvertibleSheaf.finiteDimensional_cohomology_zero k
        (PaperLib.AlgebraicGeometry.Curves.coheight_le_one C) _
    have _ : FiniteDimensional k (Cohomology S.X₂ 0) := hS2.symm ▸ hfinB
    have _ : Mono S.f := hS.mono_f
    have hinj : Function.Injective (cohomologyMapBaseLinear k C.toScheme S.f 0) := by
      simpa only [coe_cohomologyMapBaseLinear] using cohomologyMap_injective S.f
    have hle : Module.finrank k (Cohomology S.X₁ 0) ≤ Module.finrank k (Cohomology S.X₂ 0) :=
      LinearMap.finrank_le_finrank_of_injective hinj
    have hmk : LineBundleClass.mk
        ((invTensorPow (pointSheaf C P₀ hP₀) m).tensorProduct hI.toInvertibleSheaf.dual) =
        LineBundleClass.mk (invTensorPow (pointSheaf C P₀ hP₀) (m + 1)) := by
      rw [invTensorPow_succ, LineBundleClass.mk_tensorProduct, LineBundleClass.mk_tensorProduct,
        mk_pointSheaf, pointLineBundleClass_def, ← LineBundleClass.inv_mk]
    obtain ⟨e⟩ := LineBundleClass.mk_eq_mk_iff.mp hmk
    have hfinEq : Module.finrank k (Cohomology S.X₂ 0) =
        Module.finrank k (Cohomology (invTensorPow (pointSheaf C P₀ hP₀) (m + 1)).obj 0) := by
      rw [hS2]
      exact (cohomologyBaseLinearEquivOfIso k e 0).finrank_eq
    have hle' : (invTensorPow (pointSheaf C P₀ hP₀) m).h0 k ≤
        (invTensorPow (pointSheaf C P₀ hP₀) (m + 1)).h0 k := by
      rw [InvertibleSheaf.h0_def, InvertibleSheaf.h0_def, ← hS1, ← hfinEq]
      exact hle
    exact ih.trans hle'

/-- Reversing the order of the source Chern roots preserves the evaluation of the degree-`n`
component of `brillPushDeltaPoly (g + n) f p` because `hSeries` is symmetric in `varE`. -/
private lemma aeval_brillSpecVal_eq_brillVal {k : Type u} [Field k] [IsAlgClosed k]
    (C : RegularProperCurveCat k) {n f p q : ℕ} (hg : 1 ≤ C.toScheme.genus k)
    (hp : p ≤ C.toScheme.genus k + n) (hq : C.toScheme.genus k + n + q = f + p)
    (hn : n = p * q)
    (P₀ : Spec (.of k) ⟶ C.toScheme)
    (hP₀ : P₀ ≫ (C.toScheme ↘ Spec (.of k)) = 𝟙 (Spec (.of k)))
    (R : Fin f → (Spec (.of k) ⟶ C.toScheme))
    (hR : ∀ r, R r ≫ (C.toScheme ↘ Spec (.of k)) = 𝟙 (Spec (.of k))) :
    have := smoothOfRelativeDimension_regularProperCurve C
    MvPolynomial.aeval
        (fun v ↦ -((brillSpecVal C n f P₀ hP₀ R hR v).toCohom (C.toScheme.genus k)))
        (MvPolynomial.homogeneousComponent n
          (brillPushDeltaPoly (C.toScheme.genus k + n) f p)) =
      MvPolynomial.aeval (brillVal (C.toScheme.genus k) n f)
        (MvPolynomial.homogeneousComponent n
          (brillPushDeltaPoly (C.toScheme.genus k + n) f p)) := by
  dsimp only
  have := smoothOfRelativeDimension_regularProperCurve C
  let g := C.toScheme.genus k
  let valSpec : FlagVar (g + n) f 0 → EvenCohom g n :=
    fun v ↦ -((brillSpecVal C n f P₀ hP₀ R hR v).toCohom g)
  have hFSpec : ∀ r : Fin f, valSpec (.fVar r) = 0 :=
    neg_toCohom_brillSpecVal_fVar C n f hg P₀ hP₀ R hR
  have hFBrill : ∀ r : Fin f, brillVal g n f (.fVar r) = 0 := brillVal_fVar g n f
  have hefp : g + n ≤ f + p := by omega
  have hqeq : f + p - (g + n) = q := by omega
  have hne : n = p * (f + p - (g + n)) := by rw [hqeq, hn]
  have hkill := killF_homogeneousComponent_brillPushDeltaPoly (f := f) hp hefp
  rw [← hne] at hkill
  rw [← aeval_killF valSpec hFSpec, ← aeval_killF (brillVal g n f) hFBrill,
    hkill, map_zsmul, map_zsmul]
  congr 1
  change (MvPolynomial.aeval valSpec).toRingHom (Matrix.det _) =
    (MvPolynomial.aeval (brillVal g n f)).toRingHom (Matrix.det _)
  rw [RingHom.map_det, RingHom.map_det]
  apply congrArg Matrix.det
  refine Matrix.ext fun i j ↦ ?_
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
  suffices hh : ∀ z : ℤ,
      (MvPolynomial.aeval valSpec).toRingHom (hInt (g + n) f z) =
        (MvPolynomial.aeval (brillVal g n f)).toRingHom (hInt (g + n) f z) from hh _
  intro z
  change (MvPolynomial.aeval valSpec).toRingHom
      (if 0 ≤ z then PowerSeries.coeff z.toNat
        (∏ j : Fin (g + n), geomSeries (varE (g + n) f 0 j)) else 0) =
    (MvPolynomial.aeval (brillVal g n f)).toRingHom
      (if 0 ≤ z then PowerSeries.coeff z.toNat
        (∏ j : Fin (g + n), geomSeries (varE (g + n) f 0 j)) else 0)
  split_ifs with hz
  · rw [← PowerSeries.coeff_map, ← PowerSeries.coeff_map]
    congr 1
    rw [map_prod, map_prod]
    have hL : (∏ j : Fin (g + n),
          PowerSeries.map (MvPolynomial.aeval valSpec).toRingHom
            (geomSeries (varE (g + n) f 0 j))) =
        ∏ j : Fin (g + n), geomSeries (brillChernRoots g n j.rev) := by
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [map_geomSeries, varE_def]
      exact congrArg geomSeries (by
        simpa [valSpec] using neg_toCohom_brillSpecVal_eVar C n f hg P₀ hP₀ R hR j)
    have hR' : (∏ j : Fin (g + n),
          PowerSeries.map (MvPolynomial.aeval (brillVal g n f)).toRingHom
            (geomSeries (varE (g + n) f 0 j))) =
        ∏ j : Fin (g + n), geomSeries (brillChernRoots g n j) := by
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [map_geomSeries, varE_def]
      exact congrArg geomSeries (by simp [brillVal_eVar])
    rw [hL, hR']
    exact Fintype.prod_equiv Fin.revPerm _ _ (fun _ ↦ rfl)
  · rw [map_zero, map_zero]

/-- Complete proof under standard Lean axioms of the **Kempf–Kleiman–Laksov Brill–Noether
Existence Theorem**: for
every smooth proper curve $C$ over an algebraically closed field $k$ of arbitrary characteristic
and all $r \in \mathbb{N}$, $d \in \mathbb{Z}$ satisfying $\rho(g(C), r, d) \ge 0$, there exists an
invertible sheaf $L$ on $C$ lying in the Brill–Noether locus $W^r_d(C)$ (i.e. with Euler degree $d$
and $h^0(C, L) \ge r + 1$). -/
theorem kempfKleimanLaksov_existence_proof {k : Type u} [Field k] [IsAlgClosed k]
    (C : RegularProperCurveCat k) {r : ℕ} {d : ℤ}
    (hρ : 0 ≤ _root_.AlgebraicGeometry.brillNoetherNumber (C.toScheme.genus k) r d) :
    ∃ L : InvertibleSheaf C.toScheme, L.InBrillNoetherLocus k r d := by
  have hSmooth := smoothOfRelativeDimension_regularProperCurve C
  let g : ℕ := C.toScheme.genus k
  rw [brillNoetherNumber_def] at hρ
  change 0 ≤ (g : ℤ) - ((r : ℤ) + 1) * ((g : ℤ) - d + (r : ℤ)) at hρ
  -- Case 1: non-special range `g - d + r ≤ 0` (direct from Riemann–Roch on `𝒪_C(d P₀)`).
  by_cases hspec : (g : ℤ) - d + (r : ℤ) ≤ 0
  · obtain ⟨R₁, hR₁, -⟩ := exists_injective_kPoints C 1
    let P₀ := R₁ 0
    have hP₀ := hR₁ 0
    have hd0 : 0 ≤ d := by omega
    let L := invTensorPow (pointSheaf C P₀ hP₀) d.toNat
    have hdeg : L.eulerDegree k = d := by
      rw [eulerDegree_invTensorPow_pointSheaf]
      omega
    have hk : IsIntegrallyClosedIn k C.toScheme.functionField :=
      isIntegrallyClosedIn_of_isAlgClosed
    have hrr := InvertibleSheaf.h0_sub_h1_eq_eulerDegree_add_one_sub_genus hk L
    change (L.h0 k : ℤ) - (L.h1 k : ℤ) = L.eulerDegree k + 1 - (g : ℤ) at hrr
    refine ⟨L, (InvertibleSheaf.inBrillNoetherLocus_iff k).mpr ⟨hdeg, ?_⟩⟩
    rw [hdeg] at hrr
    change (r : ℕ) + 1 ≤ L.h0 k
    omega
  -- Case 2: rank `r = 0` (`d ≥ 0`, direct from `𝒪_C(d P₀)` having `h⁰ ≥ 1`).
  by_cases hr0 : r = 0
  · subst hr0
    obtain ⟨R₁, hR₁, -⟩ := exists_injective_kPoints C 1
    let P₀ := R₁ 0
    have hP₀ := hR₁ 0
    have hd0 : 0 ≤ d := by
      simp only [Nat.cast_zero, zero_add, one_mul, add_zero] at hρ
      omega
    let L := invTensorPow (pointSheaf C P₀ hP₀) d.toNat
    have hdeg : L.eulerDegree k = d := by
      rw [eulerDegree_invTensorPow_pointSheaf]
      omega
    refine ⟨L, (InvertibleSheaf.inBrillNoetherLocus_iff k).mpr ⟨hdeg, ?_⟩⟩
    rw [← InvertibleSheaf.h0_def]
    exact one_le_h0_invTensorPow_pointSheaf C P₀ hP₀ d.toNat
  -- Case 3: special range `r ≥ 1` and `q = g - d + r ≥ 1`.
  push Not at hspec
  let p : ℕ := r + 1
  let q : ℕ := ((g : ℤ) - d + (r : ℤ)).toNat
  let n : ℕ := p * q
  have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
  have hqZ : (q : ℤ) = (g : ℤ) - d + (r : ℤ) := Int.toNat_of_nonneg (by omega)
  have hq1 : 1 ≤ q := by omega
  have hp2 : 2 ≤ p := by omega
  have hpn : p ≤ n := Nat.le_mul_of_pos_right p (by omega)
  have hng : n ≤ g := by
    have hmul : ((r : ℤ) + 1) * ((g : ℤ) - d + (r : ℤ)) = (n : ℤ) := by
      simp only [n, p, Nat.cast_mul, Nat.cast_add, Nat.cast_one, hqZ]
    omega
  have hg1 : 1 ≤ g := by omega
  let f : ℕ := g + n + q - p
  have hfp : g + n + q = f + p := by omega
  have hp_le_e : p ≤ g + n := by omega
  have hp_step : ∀ j < p, j + 2 ≤ g + n := fun j hj ↦ by omega
  have hd_eq : (2 * (g : ℤ) - 1) + (n : ℤ) - (f : ℤ) = d := by omega
  by_contra hno
  obtain ⟨R₁, hR₁, -⟩ := exists_injective_kPoints C 1
  let P₀ := R₁ 0
  have hP₀ := hR₁ 0
  obtain ⟨R, hR, hInj⟩ := exists_injective_kPoints C f
  have hKerTop : HasKerDimIdealTop (brillEvalHom C n f hg1 P₀ hP₀ R hR) p :=
    hasKerDimIdealTop_brillEvalHom_of_not_exists_inBrillNoetherLocus
      C n f hg1 P₀ hP₀ R hR hInj r d hd_eq hno
  have hfin0 : ∀ m : FlagVar (g + n) f 0 →₀ ℕ,
      HasFiniteCohomClass k (curvePower k C.toScheme n)
        (monomialClass
          (baseFlagVal (brillSourceFilt C n P₀ hP₀) (brillTargetFilt C n f P₀ hP₀ R hR)) m) := by
    intro m
    have hval : (fun v ↦ (brillSpecVal C n f P₀ hP₀ R hR v).toLineBundleClass) =
        baseFlagVal (brillSourceFilt C n P₀ hP₀) (brillTargetFilt C n f P₀ hP₀ R hR) :=
      funext (toLineBundleClass_brillSpecVal C n f P₀ hP₀ R hR)
    rw [← hval]
    exact hasFiniteCohomClass_monomialClass_curvePower C (brillSpecVal C n f P₀ hP₀ R hR) m
  have hvan : evalPolyEuler k (curvePower k C.toScheme n)
      (baseFlagVal (brillSourceFilt C n P₀ hP₀) (brillTargetFilt C n f P₀ hP₀ R hR))
      (flagPushIter (g + n) f p (koszulFlagPoly (g + n) f p)) = 0 :=
    evalFlagPush_koszul_eq_zero k (curvePower k C.toScheme n) hp_step
      (brillSourceDual C n hg1 P₀ hP₀) (brillTargetBundle C n f P₀ hP₀ R hR)
      (brillSourceFilt C n P₀ hP₀) (brillTargetFilt C n f P₀ hP₀ R hR)
      (hasLineBundleFiltration_brillSourceDual C n hg1 P₀ hP₀)
      (hasLineBundleFiltration_brillTargetBundle C n f P₀ hP₀ R hR)
      hfin0 (brillEvalHom C n f hg1 P₀ hP₀ R hR) hKerTop
  have hval : (fun v ↦ (brillSpecVal C n f P₀ hP₀ R hR v).toLineBundleClass) =
      baseFlagVal (brillSourceFilt C n P₀ hP₀) (brillTargetFilt C n f P₀ hP₀ R hR) :=
    funext (toLineBundleClass_brillSpecVal C n f P₀ hP₀ R hR)
  have hdegQ : HasMinDegree n (brillPushDeltaPoly (g + n) f p) := by
    have hq_le : g + n ≤ f + p := by omega
    have hq_sub : f + p - (g + n) = q := by omega
    have h := hasMinDegree_brillPushDeltaPoly hp_le_e hq_le
    rw [hq_sub] at h
    exact h
  have htop_zero : topCoeff g n
      (MvPolynomial.aeval (brillVal g n f)
        (MvPolynomial.homogeneousComponent n (brillPushDeltaPoly (g + n) f p))) = 0 := by
    rw [← aeval_brillSpecVal_eq_brillVal C hg1 hp_le_e hfp rfl P₀ hP₀ R hR,
      ← evalPolyEuler_deltaInv_eq_topCoeff C (brillSpecVal C n f P₀ hP₀ R hR)
        (brillPushDeltaPoly (g + n) f p) hdegQ,
      hval, deltaInv_brillPushDeltaPoly, hvan, Int.cast_zero]
  exact topCoeff_aeval_homogeneousComponent_brillPushDeltaPoly_ne_zero hp_le_e hfp rfl hng htop_zero

end TauCeti.AlgebraicGeometry.RegularProperCurveCat
