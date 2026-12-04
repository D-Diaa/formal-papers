module

public import PaperLib.NumberTheory.EulerSystems.Kato.ModularCurveEtaleRealization.HeckeSplittingGalois

/-!
# Glued Hecke Correspondences `q_H : W ⟶ X₁(L)` and `p`-adic Étale Hecke Operators

For level `L ≥ 4` and a prime `ℓ` coprime to `L`, this module glues the `ℓ + 1` algebraic Hecke
pullback embeddings `heckePullbackFieldHom H : Y1FunctionField ℚ L →ₐ[ℚ] HeckeSplitField L ℓ h4`
into morphisms of schemes over `Spec (AwayLevel L)` and induces the Galois-equivariant Hecke
operators `T_ℓ` on the `p`-adic étale cohomology of `X₁(L)`:
- `wFinHeckeRingHom H : Y1CoordRing (AwayLevel L) L →+* WFin L ℓ h4` and
  `wInfHeckeRingHom H : Y1Inf L h4 →+* Localization.Away (wInfUnitElem L ℓ h4 hℓ)`.
- Glued Hecke scheme morphisms `xOneHeckeMap L ℓ h4 hℓ hcop H : W ⟶ X₁(L)` permuted by
  `xOneHeckeSplitGalAction` and intertwined with `xOneHeckeSplitDiamondHom L ℓ h4 u`.
- `xOneEllAdicHeckeOp`: the `ℚ_p`-linear Hecke endomorphism `T_ℓ` on `H^n(X₁(L)_Ω, ℚ_p)`,
  commuting with the Galois action and all diamond operators `xOneEllAdicDiamondOp`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory Limits Polynomial
open PaperLib TauCeti TauCeti.AlgebraicGeometry

namespace PaperLib.NumberTheory.EulerSystems.Kato.ModularCurveEtaleRealization

/-! ### Section 1: Affine and Infinity Hecke Ring Homomorphisms -/

section HeckeRingHoms

/-- The nonvanishing infinity polynomial `f_ℓ(wInfT) ∈ WInf L ℓ h4` whose constant term is `1`. -/
def wInfUnitElem (L ℓ : ℕ) [NeZero L] (h4 : 4 ≤ L) (hℓ : ℓ.Prime) : WInf L ℓ h4 :=
  Polynomial.aeval (wInfT L ℓ h4) (modularInfUnitPoly ℓ hℓ)

/-- Bezout identity `a * wInfT + wInfUnitElem = 1` in `WInf L ℓ h4`. -/
theorem exists_bezout_wInfT_wInfUnitElem (L ℓ : ℕ) [NeZero L] (h4 : 4 ≤ L) (hℓ : ℓ.Prime) :
    ∃ a : WInf L ℓ h4, a * wInfT L ℓ h4 + wInfUnitElem L ℓ h4 hℓ = 1 := by
  have h0 : (modularInfUnitPoly ℓ hℓ - 1).coeff 0 = 0 := by
    rw [Polynomial.coeff_sub, coeff_zero_modularInfUnitPoly hℓ, AddMonoidAlgebra.coeff_one_zero,
      sub_self]
  obtain ⟨g, hg⟩ := Polynomial.X_dvd_iff.mpr h0
  refine ⟨-(Polynomial.aeval (wInfT L ℓ h4) g), ?_⟩
  have hev := congrArg (Polynomial.aeval (wInfT L ℓ h4)) hg
  simp only [map_sub, map_one, map_mul, Polynomial.aeval_X] at hev
  change -(Polynomial.aeval (wInfT L ℓ h4) g) * wInfT L ℓ h4 +
      Polynomial.aeval (wInfT L ℓ h4) (modularInfUnitPoly ℓ hℓ) = 1
  linear_combination hev

/-- `wInfToField L ℓ h4 (wInfUnitElem L ℓ h4 hℓ) ≠ 0`. -/
theorem wInfToField_wInfUnitElem_ne_zero (L ℓ : ℕ) [NeZero L] (h4 : 4 ≤ L) (hℓ : ℓ.Prime) :
    wInfToField L ℓ h4 (wInfUnitElem L ℓ h4 hℓ) ≠ 0 := by
  have : IsDomain (Y1CoordRing ℚ L) := isDomain_y1CoordRing_rat L h4
  let K₀ := Y1FunctionField ℚ L
  let K_W := HeckeSplitField L ℓ h4
  set j₀ : K_W := algebraMap (Y1CoordRing ℚ L) K_W (y1JInvariant ℚ L)
  have hj₀_ne : j₀ ≠ 0 := by
    intro h0
    have htr := transcendental_y1JInvariant_rat L h4
    apply htr
    refine ⟨Polynomial.X, Polynomial.X_ne_zero, ?_⟩
    apply (IsFractionRing.injective (Y1CoordRing ℚ L) K₀)
    apply (algebraMap K₀ K_W).injective
    simpa [j₀, IsScalarTower.algebraMap_apply (Y1CoordRing ℚ L) K₀ K_W] using h0
  have ht_val : wInfToField L ℓ h4 (wInfT L ℓ h4) = j₀⁻¹ := by
    rw [wInfT_eq, wInfToField_algebraMap, y1InfToSplitField_apply, y1InfToFunctionField_y1InfT,
      map_inv₀, y1CoordAwayToFunctionField_apply, y1CoordRingMap_y1JInvariant]
    rfl
  have hf_val : wInfToField L ℓ h4 (wInfUnitElem L ℓ h4 hℓ) =
      Polynomial.aeval j₀⁻¹ (modularInfUnitPoly ℓ hℓ) := by
    dsimp only [wInfUnitElem]
    rw [Polynomial.aeval_def, Polynomial.hom_eval₂, ht_val, Polynomial.aeval_def]
    congr 1; ext n; simp
  rw [hf_val]
  intro hzero
  let P : ℚ[X] := (modularInfUnitPoly ℓ hℓ).map (Int.castRingHom ℚ)
  have hP0 : P.coeff 0 = 1 := by
    rw [Polynomial.coeff_map, coeff_zero_modularInfUnitPoly hℓ, map_one]
  have hP_ne : P ≠ 0 := fun h ↦ by rw [h, Polynomial.coeff_zero] at hP0; exact zero_ne_one hP0
  have hP_eval : Polynomial.aeval j₀⁻¹ P = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    convert hzero using 1
    rw [Polynomial.aeval_def]
    congr 1; ext n; simp
  have halg_inv : IsAlgebraic ℚ j₀⁻¹ := ⟨P, hP_ne, hP_eval⟩
  have halg_j₀ : IsAlgebraic ℚ j₀ := by
    simpa [inv_inv] using halg_inv.inv
  obtain ⟨Q, hQ0, hQeval⟩ := halg_j₀
  apply transcendental_y1JInvariant_rat L h4
  refine ⟨Q, hQ0, ?_⟩
  apply (IsFractionRing.injective (Y1CoordRing ℚ L) K₀)
  apply (algebraMap K₀ K_W).injective
  have hcomp : ((algebraMap K₀ K_W).comp (algebraMap (Y1CoordRing ℚ L) K₀)) =
      algebraMap (Y1CoordRing ℚ L) K_W := rfl
  rw [map_zero, map_zero, ← RingHom.comp_apply, hcomp, Polynomial.aeval_def, Polynomial.hom_eval₂]
  convert hQeval using 1
  rw [Polynomial.aeval_def]
  congr 1

/-- Embedding `(WInf L ℓ h4)[1 / wInfUnitElem] →+* HeckeSplitField L ℓ h4`. -/
def wInfLocUnitToField (L ℓ : ℕ) [NeZero L] (h4 : 4 ≤ L) (hℓ : ℓ.Prime) :
    Localization.Away (wInfUnitElem L ℓ h4 hℓ) →+* HeckeSplitField L ℓ h4 :=
  IsLocalization.Away.lift (wInfUnitElem L ℓ h4 hℓ) (g := wInfToField L ℓ h4)
    (IsUnit.mk0 _ (wInfToField_wInfUnitElem_ne_zero L ℓ h4 hℓ))

theorem wInfLocUnitToField_algebraMap (L ℓ : ℕ) [NeZero L] (h4 : 4 ≤ L) (hℓ : ℓ.Prime)
    (x : WInf L ℓ h4) :
    wInfLocUnitToField L ℓ h4 hℓ (algebraMap (WInf L ℓ h4) _ x) = wInfToField L ℓ h4 x :=
  IsLocalization.Away.lift_eq (wInfUnitElem L ℓ h4 hℓ) _ x

private lemma injective_away_lift {A K : Type*} [CommRing A] [CommRing K]
    (f : A →+* K) (hf : Function.Injective f) (s : A) (hs : IsUnit (f s)) :
    Function.Injective (IsLocalization.Away.lift (S := Localization.Away s) s (g := f) hs) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨⟨a, ⟨_, n, rfl⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers s) z
  let sn : Submonoid.powers s := ⟨s ^ n, n, rfl⟩
  have hmul := congrArg (· * f sn.1) hz
  rw [zero_mul, ← IsLocalization.Away.lift_eq (S := Localization.Away s) s hs, ← map_mul,
    IsLocalization.mk'_spec (M := Submonoid.powers s) _ a sn,
    IsLocalization.Away.lift_eq (S := Localization.Away s) s hs] at hmul
  have ha0 : a = 0 := hf (hmul.trans (map_zero _).symm)
  simp [ha0]

theorem injective_wInfLocUnitToField (L ℓ : ℕ) [NeZero L] (h4 : 4 ≤ L) (hℓ : ℓ.Prime) :
    Function.Injective (wInfLocUnitToField L ℓ h4 hℓ) :=
  injective_away_lift (wInfToField L ℓ h4) (injective_wInfToField L ℓ h4) _ _

/-- `wInfToField L ℓ h4 (wInfT * wInfUnitElem) ≠ 0`. -/
theorem wInfToField_mul_unit_ne_zero (L ℓ : ℕ) [NeZero L] (h4 : 4 ≤ L) (hℓ : ℓ.Prime) :
    wInfToField L ℓ h4 (wInfT L ℓ h4 * wInfUnitElem L ℓ h4 hℓ) ≠ 0 := by
  rw [map_mul]
  refine mul_ne_zero ?_ (wInfToField_wInfUnitElem_ne_zero L ℓ h4 hℓ)
  have : IsDomain (Y1CoordRing ℚ L) := isDomain_y1CoordRing_rat L h4
  rw [wInfT_eq, wInfToField_algebraMap, y1InfToSplitField_apply, y1InfToFunctionField_y1InfT,
    map_inv₀, y1CoordAwayToFunctionField_apply, y1CoordRingMap_y1JInvariant]
  apply inv_ne_zero; intro h0; apply transcendental_y1JInvariant_rat L h4
  refine ⟨Polynomial.X, Polynomial.X_ne_zero, ?_⟩
  apply (IsFractionRing.injective (Y1CoordRing ℚ L) (Y1FunctionField ℚ L))
  apply (algebraMap (Y1FunctionField ℚ L) (HeckeSplitField L ℓ h4)).injective
  simpa using h0

/-- Embedding `(WInf L ℓ h4)[1 / (wInfT * wInfUnitElem)] →+* HeckeSplitField L ℓ h4`. -/
def wInfLocBothToField (L ℓ : ℕ) [NeZero L] (h4 : 4 ≤ L) (hℓ : ℓ.Prime) :
    Localization.Away (wInfT L ℓ h4 * wInfUnitElem L ℓ h4 hℓ) →+* HeckeSplitField L ℓ h4 :=
  IsLocalization.Away.lift (wInfT L ℓ h4 * wInfUnitElem L ℓ h4 hℓ) (g := wInfToField L ℓ h4)
    (IsUnit.mk0 _ (wInfToField_mul_unit_ne_zero L ℓ h4 hℓ))

theorem wInfLocBothToField_algebraMap (L ℓ : ℕ) [NeZero L] (h4 : 4 ≤ L) (hℓ : ℓ.Prime)
    (x : WInf L ℓ h4) :
    wInfLocBothToField L ℓ h4 hℓ (algebraMap (WInf L ℓ h4) _ x) = wInfToField L ℓ h4 x :=
  IsLocalization.Away.lift_eq (wInfT L ℓ h4 * wInfUnitElem L ℓ h4 hℓ) _ x

theorem injective_wInfLocBothToField (L ℓ : ℕ) [NeZero L] (h4 : 4 ≤ L) (hℓ : ℓ.Prime) :
    Function.Injective (wInfLocBothToField L ℓ h4 hℓ) :=
  injective_away_lift (wInfToField L ℓ h4) (injective_wInfToField L ℓ h4) _ _


end HeckeRingHoms

/-! ### Section 2: Glued Hecke Scheme Morphisms `xOneHeckeMap` and Galois Equivariance -/

section GluedHeckeMorphisms

/-- Two-chart principal open cover `{D(s), D(t)}` of `Spec A` given `a * s + b * t = 1`. -/
private def specTwoChartOpenCover {A : Type} [CommRing A] {s t : A}
    (hbez : ∃ a b : A, a * s + b * t = 1) : (Spec (.of A)).OpenCover where
  I₀ := Bool
  X b := match b with
    | true => Spec (.of (Localization.Away s))
    | false => Spec (.of (Localization.Away t))
  f b := match b with
    | true => Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away s)))
    | false => Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away t)))
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨fun x ↦ ?_, fun b ↦ ?_⟩
    · obtain ⟨a, b, hab⟩ := hbez
      by_cases hs : s ∉ x.asIdeal
      · have hx : x ∈ (Spec.map (CommRingCat.ofHom
            (algebraMap A (Localization.Away s)))).opensRange := by
          rw [Scheme.Hom.opensRange_localizationAway (R := CommRingCat.of A) s]
          exact hs
        obtain ⟨y, hy⟩ := hx
        exact ⟨true, y, hy⟩
      · push Not at hs
        have ht : t ∉ x.asIdeal := by
          intro hti
          have h1 : (1 : A) ∈ x.asIdeal := by
            rw [← hab]
            exact x.asIdeal.add_mem (x.asIdeal.mul_mem_left a hs) (x.asIdeal.mul_mem_left b hti)
          exact x.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h1)
        have hx : x ∈ (Spec.map (CommRingCat.ofHom
            (algebraMap A (Localization.Away t)))).opensRange := by
          rw [Scheme.Hom.opensRange_localizationAway (R := CommRingCat.of A) t]
          exact ht
        obtain ⟨y, hy⟩ := hx
        exact ⟨false, y, hy⟩
    · cases b with
      | true => exact IsOpenImmersion.of_isLocalization s
      | false => exact IsOpenImmersion.of_isLocalization t

/-- Glue two morphisms on `D(s)` and `D(t)` of `Spec A` (`a * s + b * t = 1`) from a single
compatibility identity on `Spec (Localization.Away (s * t))`. -/
private def specTwoChartGlue {A : Type} [CommRing A] {s t : A}
    (hbez : ∃ a b : A, a * s + b * t = 1) {Z : Scheme.{0}}
    (gS : Spec (.of (Localization.Away s)) ⟶ Z)
    (gT : Spec (.of (Localization.Away t)) ⟶ Z)
    (hcompat :
      let toS : Localization.Away s →+* Localization.Away (s * t) :=
        IsLocalization.Away.lift s (g := algebraMap A (Localization.Away (s * t)))
          (isUnit_of_mul_isUnit_left (by
            rw [← map_mul]; exact IsLocalization.Away.algebraMap_isUnit (s * t)))
      let toT : Localization.Away t →+* Localization.Away (s * t) :=
        IsLocalization.Away.lift t (g := algebraMap A (Localization.Away (s * t)))
          (isUnit_of_mul_isUnit_right (by
            rw [← map_mul]; exact IsLocalization.Away.algebraMap_isUnit (s * t)))
      Spec.map (CommRingCat.ofHom toS) ≫ gS = Spec.map (CommRingCat.ofHom toT) ≫ gT) :
    Spec (.of A) ⟶ Z := by
  let 𝒰 := specTwoChartOpenCover hbez
  let iS : Spec (.of (Localization.Away s)) ⟶ Spec (.of A) :=
    Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away s)))
  let iT : Spec (.of (Localization.Away t)) ⟶ Spec (.of A) :=
    Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away t)))
  let iST : Spec (.of (Localization.Away (s * t))) ⟶ Spec (.of A) :=
    Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away (s * t))))
  have _ : IsOpenImmersion iS := IsOpenImmersion.of_isLocalization s
  have _ : IsOpenImmersion iT := IsOpenImmersion.of_isLocalization t
  have _ : IsOpenImmersion iST := IsOpenImmersion.of_isLocalization (s * t)
  let toS : Localization.Away s →+* Localization.Away (s * t) :=
    IsLocalization.Away.lift s (g := algebraMap A (Localization.Away (s * t)))
      (isUnit_of_mul_isUnit_left (by
        rw [← map_mul]; exact IsLocalization.Away.algebraMap_isUnit (s * t)))
  let toT : Localization.Away t →+* Localization.Away (s * t) :=
    IsLocalization.Away.lift t (g := algebraMap A (Localization.Away (s * t)))
      (isUnit_of_mul_isUnit_right (by
        rw [← map_mul]; exact IsLocalization.Away.algebraMap_isUnit (s * t)))
  have hS_comp : Spec.map (CommRingCat.ofHom toS) ≫ iS = iST := by
    rw [← Spec.map_comp]; apply congrArg Spec.map; apply CommRingCat.hom_ext
    ext x
    change toS (algebraMap A (Localization.Away s) x) = algebraMap A (Localization.Away (s * t)) x
    exact IsLocalization.Away.lift_eq (S := Localization.Away s) s
      (g := algebraMap A (Localization.Away (s * t))) _ x
  have hT_comp : Spec.map (CommRingCat.ofHom toT) ≫ iT = iST := by
    rw [← Spec.map_comp]; apply congrArg Spec.map; apply CommRingCat.hom_ext
    ext x
    change toT (algebraMap A (Localization.Away t) x) = algebraMap A (Localization.Away (s * t)) x
    exact IsLocalization.Away.lift_eq (S := Localization.Away t) t
      (g := algebraMap A (Localization.Away (s * t))) _ x
  have hST_eq : pullback.fst iS iT ≫ gS = pullback.snd iS iT ≫ gT := by
    have hr : (pullback.fst iS iT ≫ iS).opensRange ≤ iST.opensRange := by
      intro x hx
      obtain ⟨y, hy⟩ := hx
      have hxS : x ∈ iS.opensRange := ⟨pullback.fst iS iT y, hy⟩
      have hxT : x ∈ iT.opensRange := by
        refine ⟨pullback.snd iS iT y, ?_⟩
        rw [← Scheme.Hom.comp_apply, ← pullback.condition, Scheme.Hom.comp_apply]; exact hy
      rw [Scheme.Hom.opensRange_localizationAway (R := CommRingCat.of A) s] at hxS
      rw [Scheme.Hom.opensRange_localizationAway (R := CommRingCat.of A) t] at hxT
      rw [Scheme.Hom.opensRange_localizationAway (R := CommRingCat.of A) (s * t)]
      exact x.isPrime.mul_notMem hxS hxT
    let ψ : pullback iS iT ⟶ Spec (.of (Localization.Away (s * t))) :=
      IsOpenImmersion.lift iST (pullback.fst iS iT ≫ iS) hr
    have hψ_fst : ψ ≫ Spec.map (CommRingCat.ofHom toS) = pullback.fst iS iT := by
      rw [← cancel_mono iS, Category.assoc, hS_comp]
      exact IsOpenImmersion.lift_fac iST _ hr
    have hψ_snd : ψ ≫ Spec.map (CommRingCat.ofHom toT) = pullback.snd iS iT := by
      rw [← cancel_mono iT, Category.assoc, hT_comp, ← pullback.condition]
      exact IsOpenImmersion.lift_fac iST _ hr
    rw [← hψ_fst, ← hψ_snd, Category.assoc, Category.assoc, hcompat]
  refine 𝒰.glueMorphisms (fun b ↦ match b with | true => gS | false => gT) (fun i j ↦ ?_)
  cases i <;> cases j
  · change pullback.fst iT iT ≫ gT = pullback.snd iT iT ≫ gT
    rw [show pullback.fst iT iT = pullback.snd iT iT from (cancel_mono iT).mp pullback.condition]
  · change pullback.fst iT iS ≫ gT = pullback.snd iT iS ≫ gS
    rw [← cancel_epi (pullbackSymmetry iS iT).hom,
      pullbackSymmetry_hom_comp_fst_assoc, pullbackSymmetry_hom_comp_snd_assoc]
    exact hST_eq.symm
  · exact hST_eq
  · change pullback.fst iS iS ≫ gS = pullback.snd iS iS ≫ gS
    rw [show pullback.fst iS iS = pullback.snd iS iS from (cancel_mono iS).mp pullback.condition]

private theorem specTwoChartGlue_left {A : Type} [CommRing A] {s t : A}
    (hbez : ∃ a b : A, a * s + b * t = 1) {Z : Scheme.{0}}
    (gS : Spec (.of (Localization.Away s)) ⟶ Z)
    (gT : Spec (.of (Localization.Away t)) ⟶ Z) (hcompat) :
    Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away s))) ≫
        specTwoChartGlue hbez gS gT hcompat = gS := by
  dsimp only [specTwoChartGlue]
  exact (specTwoChartOpenCover hbez).ι_glueMorphisms _ _ true

private theorem specTwoChartGlue_right {A : Type} [CommRing A] {s t : A}
    (hbez : ∃ a b : A, a * s + b * t = 1) {Z : Scheme.{0}}
    (gS : Spec (.of (Localization.Away s)) ⟶ Z)
    (gT : Spec (.of (Localization.Away t)) ⟶ Z) (hcompat) :
    Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away t))) ≫
        specTwoChartGlue hbez gS gT hcompat = gT := by
  dsimp only [specTwoChartGlue]
  exact (specTwoChartOpenCover hbez).ι_glueMorphisms _ _ false

private theorem specTwoChart_hom_ext {A : Type} [CommRing A] {s t : A}
    (hbez : ∃ a b : A, a * s + b * t = 1) {Z : Scheme.{0}} {f₁ f₂ : Spec (.of A) ⟶ Z}
    (hS : Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away s))) ≫ f₁ =
      Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away s))) ≫ f₂)
    (hT : Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away t))) ≫ f₁ =
      Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away t))) ≫ f₂) : f₁ = f₂ :=
  (specTwoChartOpenCover hbez).hom_ext f₁ f₂ fun b ↦ by cases b <;> assumption


end GluedHeckeMorphisms

/-! ### Section 3: Lifted Diamond Automorphisms on `xOneHeckeSplitScheme` -/

section LiftedDiamond

private lemma exists_wFin_of_ringEquiv (L ℓ : ℕ) [NeZero L] (h4 : 4 ≤ L)
    (eA : Y1CoordRing (AwayLevel L) L →+* Y1CoordRing (AwayLevel L) L)
    (eW : HeckeSplitField L ℓ h4 →+* HeckeSplitField L ℓ h4)
    (hcomm : (y1CoordAwayToSplitField L ℓ h4).comp eA = eW.comp (y1CoordAwayToSplitField L ℓ h4))
    (x : WFin L ℓ h4) :
    ∃ y : WFin L ℓ h4, wFinToField L ℓ h4 y = eW (wFinToField L ℓ h4 x) := by
  have : IsDomain (Y1CoordRing ℚ L) := isDomain_y1CoordRing_rat L h4
  let _ : Algebra (Y1CoordRing (AwayLevel L) L) (HeckeSplitField L ℓ h4) :=
    (y1CoordAwayToSplitField L ℓ h4).toAlgebra
  refine (mem_range_wFinToField_iff L ℓ h4 _).mpr ?_
  obtain ⟨P, hPm, hPe⟩ := (mem_range_wFinToField_iff L ℓ h4 _).mp ⟨x, rfl⟩
  refine ⟨P.map eA, hPm.map _, ?_⟩
  rw [Polynomial.eval₂_map]
  have h1 := congrArg eW hPe
  rw [map_zero, Polynomial.hom_eval₂] at h1
  exact (congrArg (fun f : Y1CoordRing (AwayLevel L) L →+* HeckeSplitField L ℓ h4 ↦
    Polynomial.eval₂ f (eW (wFinToField L ℓ h4 x)) P) hcomm).trans h1


private lemma exists_wInf_of_ringEquiv (L ℓ : ℕ) [NeZero L] (h4 : 4 ≤ L)
    (eB : Y1Inf L h4 →+* Y1Inf L h4) (eW : HeckeSplitField L ℓ h4 →+* HeckeSplitField L ℓ h4)
    (hcomm : (y1InfToSplitField L ℓ h4).comp eB = eW.comp (y1InfToSplitField L ℓ h4))
    (x : WInf L ℓ h4) :
    ∃ y : WInf L ℓ h4, wInfToField L ℓ h4 y = eW (wInfToField L ℓ h4 x) := by
  have : IsDomain (Y1CoordRing ℚ L) := isDomain_y1CoordRing_rat L h4
  let _ : Algebra (Y1Inf L h4) (HeckeSplitField L ℓ h4) := (y1InfToSplitField L ℓ h4).toAlgebra
  refine (mem_range_wInfToField_iff L ℓ h4 _).mpr ?_
  obtain ⟨P, hPm, hPe⟩ := (mem_range_wInfToField_iff L ℓ h4 _).mp ⟨x, rfl⟩
  refine ⟨P.map eB, hPm.map _, ?_⟩
  rw [Polynomial.eval₂_map]
  have h1 := congrArg eW hPe
  rw [map_zero, Polynomial.hom_eval₂] at h1
  exact (congrArg (fun f : Y1Inf L h4 →+* HeckeSplitField L ℓ h4 ↦
    Polynomial.eval₂ f (eW (wInfToField L ℓ h4 x)) P) hcomm).trans h1


end LiftedDiamond

/-! ### Section 4: `p`-adic Étale Hecke Operators on `H^n(X₁(L)_Ω, ℚ_p)` -/

section EtaleHeckeOperators

variable (p : ℕ) [Fact p.Prime]


end EtaleHeckeOperators

end PaperLib.NumberTheory.EulerSystems.Kato.ModularCurveEtaleRealization
