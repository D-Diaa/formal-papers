/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import TauCeti.AlgebraicGeometry.IdealSheaf.Affine
public import TauCeti.AlgebraicGeometry.IdealSheaf.Locality
public import TauCeti.AlgebraicGeometry.Morphisms.Proper
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ChartEquality
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ClosedImmersion
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.GlobalCoordinates
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Naturality
public import PaperLib.AlgebraicGeometry.AbelianVariety.MulDegree.CoordLine
public import PaperLib.AlgebraicGeometry.AbelianVariety.MulDegree.QuadricBertini
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension

/-!
# Finite Quadric Projections to `ℙᵍ` with Bertini Curve and Point Fibers

Given a normal integral projective `K`-scheme `X ↪ ℙᴺ` of dimension `g ≥ 2` over an algebraically
closed field `K`, with a smooth `K`-rational point `x₀ ↦ [1 : 0 : … : 0]`, this module upgrades
the Bertini quadric sequence `Q₀, …, Q_{g-1}` from `QuadricBertini.lean` to a finite `K`-morphism
`ψ : X ⟶ ℙᵍ`:

1. `quadricProjMorph`: gluing `Proj.fromOfGlobalSections` on `Wₘ = D₊(Fₘ)` for any `(g + 1)`-tuple
   of quadrics `F : Fin (g + 1) → MvPolynomial (Fin (N + 1)) K` into a morphism
   `⨆ m, Wₘ ⟶ ℙᵍ`, verified via `fromOfGlobalSections_eq_of_unit_rescaling`.
2. `exists_quadric_pencil_projection`: choosing a linear form `L` avoiding the finite fiber `Y_pt`,
   setting `F = (L², Q₀, …, Q_{g-1})`, lifting `i_X` to a finite `K`-morphism `ψ : X ⟶ ℙᵍ` whose
   scheme-theoretic preimages of `coordLineIncl K g` and `coordPointZero K g` are precisely
   `Y_curve` and `Y_pt`, and with `ψ⁻¹(D₊(X_g))` nonempty.
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial
open HomogeneousLocalization Opposite TopologicalSpace

attribute [local instance] MvPolynomial.gradedAlgebra

namespace TauCeti.AlgebraicGeometry.AbelianVariety

universe u

section QuadricProjGluing

variable {K : Type u} [Field K]

/-- Package a ring homomorphism into a `CommRingCat` object without unfolding its carrier. -/
noncomputable abbrev toCommRingCatHom {R : Type u} [CommRing R] {S : CommRingCat.{u}}
    (f : R →+* S) : CommRingCat.of R ⟶ S :=
  CommRingCat.ofHom f

/-- On `Wₘ = D₊(Fₘ) ⊆ ℙᴺ`, the `K`-algebra map `K[Z₀, …, Z_g] → Γ(Wₘ, ⊤)` sending
`Zⱼ ↦ Fⱼ / Fₘ`. -/
noncomputable def quadricChartMap {N g : ℕ}
    (F : Fin (g + 1) → MvPolynomial (Fin (N + 1)) K)
    (hF : ∀ m, F m ∈ projSpaceGraded K N 2) (m : Fin (g + 1)) :
    MvPolynomial (Fin (g + 1)) K →+*
      Γ((Proj.basicOpen (projSpaceGraded K N) (F m) : Scheme.{u}), ⊤) :=
  let W_m := Proj.basicOpen (projSpaceGraded K N) (F m)
  MvPolynomial.eval₂Hom
    (((W_m.ι ≫ (projSpace K N ↘ Spec (.of K))).appTop).hom.comp
      (Scheme.ΓSpecIso (.of K)).inv.hom)
    (fun j : Fin (g + 1) ↦
      W_m.topIso.inv (Proj.awayToSection (projSpaceGraded K N) (F m)
        (Away.mk (projSpaceGraded K N) (hF m) 1 (F j) (by simpa using hF j))))

@[simp]
lemma quadricChartMap_X {N g : ℕ}
    (F : Fin (g + 1) → MvPolynomial (Fin (N + 1)) K)
    (hF : ∀ m, F m ∈ projSpaceGraded K N 2) (m j : Fin (g + 1)) :
    quadricChartMap F hF m (X j) =
      (Proj.basicOpen (projSpaceGraded K N) (F m)).topIso.inv
        (Proj.awayToSection (projSpaceGraded K N) (F m)
          (Away.mk (projSpaceGraded K N) (hF m) 1 (F j) (by simpa using hF j))) :=
  MvPolynomial.eval₂Hom_X' _ _ j

lemma quadricChartMap_X_self {N g : ℕ}
    (F : Fin (g + 1) → MvPolynomial (Fin (N + 1)) K)
    (hF : ∀ m, F m ∈ projSpaceGraded K N 2) (m : Fin (g + 1)) :
    quadricChartMap F hF m (X m) = 1 := by
  rw [quadricChartMap_X]
  have h1 : Away.mk (projSpaceGraded K N) (hF m) 1 (F m) (by simpa using hF m) = 1 := by
    apply HomogeneousLocalization.val_injective
    simp [Away.val_mk]
  rw [h1, map_one, map_one]

lemma quadricChartMap_C {N g : ℕ}
    (F : Fin (g + 1) → MvPolynomial (Fin (N + 1)) K)
    (hF : ∀ m, F m ∈ projSpaceGraded K N 2) (m : Fin (g + 1)) (c : K) :
    quadricChartMap F hF m (MvPolynomial.C c) =
      ((Proj.basicOpen (projSpaceGraded K N) (F m)).ι ≫
        (projSpace K N ↘ Spec (.of K))).appTop ((Scheme.ΓSpecIso (.of K)).inv c) :=
  MvPolynomial.eval₂Hom_C _ _ c

lemma quadricChartMap_map_irrelevant {N g : ℕ}
    (F : Fin (g + 1) → MvPolynomial (Fin (N + 1)) K)
    (hF : ∀ m, F m ∈ projSpaceGraded K N 2) (m : Fin (g + 1)) :
    (HomogeneousIdeal.irrelevant (projSpaceGraded K g)).toIdeal.map
      (quadricChartMap F hF m) = ⊤ := by
  rw [Ideal.eq_top_iff_one, ← quadricChartMap_X_self F hF m]
  exact Ideal.mem_map_of_mem _ (HomogeneousIdeal.mem_irrelevant_of_mem _ one_pos
    (X_mem_projSpaceGraded K g m))

/-- The chart morphism `Wₘ = D₊(Fₘ) ⟶ ℙᵍ` defined by `F₀/Fₘ, …, F_g/Fₘ`. -/
noncomputable def quadricChartMorph {N g : ℕ}
    (F : Fin (g + 1) → MvPolynomial (Fin (N + 1)) K)
    (hF : ∀ m, F m ∈ projSpaceGraded K N 2) (m : Fin (g + 1)) :
    (Proj.basicOpen (projSpaceGraded K N) (F m) : Scheme.{u}) ⟶ projSpace K g :=
  Proj.fromOfGlobalSections (projSpaceGraded K g) (quadricChartMap F hF m)
    (quadricChartMap_map_irrelevant F hF m)

lemma quadricChartMorph_eq_toSpecΓ_awayLift {N g : ℕ}
    (F : Fin (g + 1) → MvPolynomial (Fin (N + 1)) K)
    (hF : ∀ m, F m ∈ projSpaceGraded K N 2) (m : Fin (g + 1)) :
    quadricChartMorph F hF m =
      (Proj.basicOpen (projSpaceGraded K N) (F m) : Scheme.{u}).toSpecΓ ≫
        Spec.map (toCommRingCatHom (Away.lift (projSpaceGraded K g) (quadricChartMap F hF m)
          (by rw [quadricChartMap_X_self]; exact isUnit_one))) ≫
        Proj.awayι (projSpaceGraded K g) (X m) (X_mem_projSpaceGraded K g m) one_pos :=
  Proj.fromOfGlobalSections_eq_toSpecΓ_awayLift (quadricChartMap F hF m)
    (quadricChartMap_map_irrelevant F hF m) one_pos (X_mem_projSpaceGraded K g m)
    (by rw [quadricChartMap_X_self]; exact isUnit_one)

lemma quadricChartMorph_over {N g : ℕ}
    (F : Fin (g + 1) → MvPolynomial (Fin (N + 1)) K)
    (hF : ∀ m, F m ∈ projSpaceGraded K N 2) (m : Fin (g + 1)) :
    quadricChartMorph F hF m ≫ (projSpace K g ↘ Spec (.of K)) =
      (Proj.basicOpen (projSpaceGraded K N) (F m)).ι ≫ (projSpace K N ↘ Spec (.of K)) := by
  let W_m := Proj.basicOpen (projSpaceGraded K N) (F m)
  rw [quadricChartMorph_eq_toSpecΓ_awayLift, Category.assoc, Category.assoc, over_projSpace,
    Proj.awayι_toSpecCoeff, ← Spec.map_comp]
  have hring :
      CommRingCat.ofHom (algebraMap K (Away (projSpaceGraded K g) (X m))) ≫
        toCommRingCatHom (Away.lift (projSpaceGraded K g) (quadricChartMap F hF m)
          (by rw [quadricChartMap_X_self]; exact isUnit_one)) =
        (Scheme.ΓSpecIso (.of K)).inv ≫
          (W_m.ι ≫ (projSpace K N ↘ Spec (.of K))).appTop := by
    apply CommRingCat.hom_ext
    ext c
    have hmk : algebraMap K (Away (projSpaceGraded K g) (X m)) c =
        Away.mk (projSpaceGraded K g) (X_mem_projSpaceGraded K g m) 0 (MvPolynomial.C c)
          (by simp) := by
      apply HomogeneousLocalization.val_injective
      simp only [HomogeneousLocalization.algebraMap_eq_comp, RingHom.comp_apply,
        HomogeneousLocalization.val_fromZeroRingHom, Away.val_mk]
      rw [← Localization.mk_one_eq_algebraMap]
      exact (Localization.mk_eq_mk_iff.mpr (by simp [Localization.r_iff_exists])).symm
    simp only [toCommRingCatHom, CommRingCat.hom_comp, CommRingCat.hom_ofHom,
      RingHom.comp_apply, hmk, Away.lift_mk, pow_zero, inv_one, Units.val_one, mul_one,
      quadricChartMap_C]
    rfl
  rw [hring, Spec.map_comp, ← Category.assoc]
  have hspec : W_m.toScheme.toSpecΓ ≫
      Spec.map ((W_m.ι ≫ (projSpace K N ↘ Spec (.of K))).appTop) =
      (W_m.ι ≫ (projSpace K N ↘ Spec (.of K))) ≫ (Spec (.of K)).toSpecΓ :=
    (Scheme.toSpecΓ_naturality (W_m.ι ≫ (projSpace K N ↘ Spec (.of K)))).symm
  rw [hspec, Category.assoc, ← Scheme.isoSpec_Spec_inv, Scheme.toSpecΓ_isoSpec_inv,
    Category.comp_id]

lemma quadricChartMorph_preimage_basicOpen {N g : ℕ}
    (F : Fin (g + 1) → MvPolynomial (Fin (N + 1)) K)
    (hF : ∀ m, F m ∈ projSpaceGraded K N 2) (m j : Fin (g + 1)) :
    quadricChartMorph F hF m ⁻¹ᵁ Proj.basicOpen (projSpaceGraded K g) (X j) =
      (Proj.basicOpen (projSpaceGraded K N) (F m)).ι ⁻¹ᵁ
        Proj.basicOpen (projSpaceGraded K N) (F j) := by
  let W_m := Proj.basicOpen (projSpaceGraded K N) (F m)
  rw [quadricChartMorph, Proj.fromOfGlobalSections_preimage_basicOpen _ _ _ one_pos
    (X_mem_projSpaceGraded K g j), quadricChartMap_X]
  apply W_m.ι.image_injective
  dsimp only
  rw [Scheme.Opens.ι_image_basicOpen_topIso_inv, Proj.basicOpen_awayToSection_mk,
    Proj.basicOpen_mul, Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]

private lemma topIso_inv_comp_homOfLE_appTop {Z : Scheme.{u}} {U V : Z.Opens} (h : U ≤ V) :
    V.topIso.inv ≫ (Z.homOfLE h).appTop = Z.presheaf.map (homOfLE h).op ≫ U.topIso.inv := by
  have htop : ∀ W : Z.Opens, W.topIso.inv = W.ι.appLE W ⊤ W.ι_preimage_self.ge := fun W ↦ by
    rw [Scheme.Opens.topIso_inv, Scheme.Opens.ι_appLE]; rfl
  have happ : (Z.homOfLE h).appTop =
      (Z.homOfLE h).appLE ⊤ ⊤ (Scheme.Hom.preimage_top _).ge :=
    (Scheme.Hom.appLE_eq_app _).symm
  rw [htop V, htop U, happ, Scheme.Hom.appLE_comp_appLE]
  have h2 : U.ι.appLE V ⊤ (U.ι_preimage_self.ge.trans (U.ι.preimage_mono h)) =
      Z.presheaf.map (homOfLE h).op ≫ U.ι.appLE U ⊤ U.ι_preimage_self.ge :=
    (Scheme.Hom.map_appLE U.ι U.ι_preimage_self.ge (homOfLE h).op).symm
  rw [← h2]
  have heq : ∀ {A B : Scheme.{u}} {f g : A ⟶ B} (_ : f = g) (U' : B.Opens) (V' : A.Opens)
      (ef : V' ≤ f ⁻¹ᵁ U') (eg : V' ≤ g ⁻¹ᵁ U'), f.appLE U' V' ef = g.appLE U' V' eg := by
    rintro _ _ _ _ rfl _ _ _ _; rfl
  exact heq (Z.homOfLE_ι h) V ⊤ _ _

/-- Compatibility on overlaps `Wₘ ⊓ Wₙ`, yielding the glued morphism `⨆ m, Wₘ ⟶ ℙᵍ`. -/
lemma quadricChartMorph_compat {N g : ℕ}
    (F : Fin (g + 1) → MvPolynomial (Fin (N + 1)) K)
    (hF : ∀ m, F m ∈ projSpaceGraded K N 2) (m n : Fin (g + 1)) :
    let W : Fin (g + 1) → (projSpace K N).Opens :=
      fun k ↦ Proj.basicOpen (projSpaceGraded K N) (F k)
    let 𝒰 := Scheme.Opens.iSupOpenCover W
    pullback.fst (𝒰.f m) (𝒰.f n) ≫ quadricChartMorph F hF m =
      pullback.snd (𝒰.f m) (𝒰.f n) ≫ quadricChartMorph F hF n := by
  dsimp only
  let W : Fin (g + 1) → (projSpace K N).Opens :=
    fun k ↦ Proj.basicOpen (projSpaceGraded K N) (F k)
  let 𝒰 := Scheme.Opens.iSupOpenCover W
  let P := pullback (𝒰.f m) (𝒰.f n)
  let p₁ : P ⟶ (W m : Scheme.{u}) := pullback.fst (𝒰.f m) (𝒰.f n)
  let p₂ : P ⟶ (W n : Scheme.{u}) := pullback.snd (𝒰.f m) (𝒰.f n)
  -- Factor through the common open `W m ⊓ W n` via `p₁ ≫ (W m).ι = p₂ ≫ (W n).ι`.
  have hpb_ι : p₁ ≫ (W m).ι = p₂ ≫ (W n).ι := by
    have h1 : p₁ ≫ 𝒰.f m = p₂ ≫ 𝒰.f n := pullback.condition
    have h2 := congrArg (· ≫ (⨆ k, W k).ι) h1
    simpa [𝒰, Scheme.Opens.iSupOpenCover, Category.assoc] using h2
  have hrange : Set.range (p₁ ≫ (W m).ι) ⊆ Set.range (W m ⊓ W n).ι := by
    rintro _ ⟨z, rfl⟩
    rw [Scheme.Opens.range_ι]
    refine ⟨?_, ?_⟩
    · exact (p₁ z).2
    · rw [hpb_ι]
      exact (p₂ z).2
  let q : P ⟶ ((W m ⊓ W n : (projSpace K N).Opens) : Scheme.{u}) :=
    IsOpenImmersion.lift (W m ⊓ W n).ι (p₁ ≫ (W m).ι) hrange
  have hq₁ : q ≫ (projSpace K N).homOfLE inf_le_left = p₁ := by
    rw [← cancel_mono (W m).ι, Category.assoc, Scheme.homOfLE_ι]
    exact IsOpenImmersion.lift_fac _ _ _
  have hq₂ : q ≫ (projSpace K N).homOfLE inf_le_right = p₂ := by
    rw [← cancel_mono (W n).ι, Category.assoc, Scheme.homOfLE_ι, hpb_ι.symm]
    exact IsOpenImmersion.lift_fac _ _ _
  -- Check unit rescaling on `Γ(ℙᴺ, W m ⊓ W n)` and transport along `q.appTop`.
  let r_m := (projSpace K N).presheaf.map (homOfLE (inf_le_left : W m ⊓ W n ≤ W m)).op
  let r_n := (projSpace K N).presheaf.map (homOfLE (inf_le_right : W m ⊓ W n ≤ W n)).op
  let s (k j : Fin (g + 1)) : Γ(projSpace K N, W k) :=
    Proj.awayToSection (projSpaceGraded K N) (F k)
      (Away.mk (projSpaceGraded K N) (hF k) 1 (F j) (by simpa using hF j))
  have hmul_inv : r_m (s m n) * r_n (s n m) = 1 := by
    apply Subtype.ext; funext x; apply HomogeneousLocalization.val_injective
    change ((s m n).1 ⟨x.1, x.2.1⟩ * (s n m).1 ⟨x.1, x.2.2⟩).val = HomogeneousLocalization.val 1
    rw [HomogeneousLocalization.val_mul, HomogeneousLocalization.val_one, ← Localization.mk_one]
    change Localization.mk (F n) ⟨F m ^ 1, _⟩ * Localization.mk (F m) ⟨F n ^ 1, _⟩ =
      Localization.mk 1 1
    rw [Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    exact ⟨1, by
      simp only [OneMemClass.coe_one, one_mul, mul_one, pow_one, Submonoid.coe_mul]
      ring⟩
  have hmul_scale (j : Fin (g + 1)) : r_m (s m j) = r_m (s m n) * r_n (s n j) := by
    apply Subtype.ext; funext x; apply HomogeneousLocalization.val_injective
    change ((s m j).1 ⟨x.1, x.2.1⟩).val =
      ((s m n).1 ⟨x.1, x.2.1⟩ * (s n j).1 ⟨x.1, x.2.2⟩).val
    rw [HomogeneousLocalization.val_mul]
    change Localization.mk (F j) ⟨F m ^ 1, _⟩ =
      Localization.mk (F n) ⟨F m ^ 1, _⟩ * Localization.mk (F j) ⟨F n ^ 1, _⟩
    rw [Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    exact ⟨1, by simp only [OneMemClass.coe_one, one_mul, pow_one, Submonoid.coe_mul]; ring⟩
  let u_mn : Γ(projSpace K N, W m ⊓ W n)ˣ :=
    { val := r_m (s m n)
      inv := r_n (s n m)
      val_inv := hmul_inv
      inv_val := by rw [mul_comm]; exact hmul_inv }
  let c : Γ(P, ⊤)ˣ := u_mn.map (q.appTop.hom.comp (W m ⊓ W n).topIso.inv.hom)
  change p₁ ≫ quadricChartMorph F hF m = p₂ ≫ quadricChartMorph F hF n
  rw [quadricChartMorph, quadricChartMorph, Proj.fromOfGlobalSections_naturality,
    Proj.fromOfGlobalSections_naturality]
  refine TauCeti.ProjectiveSpectrum.fromOfGlobalSections_eq_of_unit_rescaling
    (projSpaceGraded K g) (p₂.appTop.hom.comp (quadricChartMap F hF n))
    (p₁.appTop.hom.comp (quadricChartMap F hF m)) c (fun d a ha ↦ ?_) _
  have hC_eq (r : K) :
      p₁.appTop.hom (quadricChartMap F hF m (MvPolynomial.C r)) =
        p₂.appTop.hom (quadricChartMap F hF n (MvPolynomial.C r)) := by
    rw [quadricChartMap_C, quadricChartMap_C]
    change ((Scheme.ΓSpecIso (.of K)).inv ≫
        ((W m).ι ≫ (projSpace K N ↘ Spec (.of K))).appTop ≫ p₁.appTop) r =
      ((Scheme.ΓSpecIso (.of K)).inv ≫
        ((W n).ι ≫ (projSpace K N ↘ Spec (.of K))).appTop ≫ p₂.appTop) r
    rw [← Scheme.Hom.comp_appTop, ← Scheme.Hom.comp_appTop,
      ← Category.assoc, ← Category.assoc, hpb_ι]
  have hX_eq (j : Fin (g + 1)) :
      p₁.appTop.hom (quadricChartMap F hF m (X j)) =
        (c : Γ(P, ⊤)) * p₂.appTop.hom (quadricChartMap F hF n (X j)) := by
    rw [quadricChartMap_X, quadricChartMap_X]
    have hp₁ : (W m).topIso.inv ≫ p₁.appTop =
        r_m ≫ (W m ⊓ W n).topIso.inv ≫ q.appTop := by
      rw [← hq₁, Scheme.Hom.comp_appTop, ← Category.assoc,
        topIso_inv_comp_homOfLE_appTop (inf_le_left : W m ⊓ W n ≤ W m), Category.assoc]
    have hp₂ : (W n).topIso.inv ≫ p₂.appTop =
        r_n ≫ (W m ⊓ W n).topIso.inv ≫ q.appTop := by
      rw [← hq₂, Scheme.Hom.comp_appTop, ← Category.assoc,
        topIso_inv_comp_homOfLE_appTop (inf_le_right : W m ⊓ W n ≤ W n), Category.assoc]
    change ((W m).topIso.inv ≫ p₁.appTop).hom (s m j) =
      (c : Γ(P, ⊤)) * ((W n).topIso.inv ≫ p₂.appTop).hom (s n j)
    rw [hp₁, hp₂]
    simp only [c, u_mn, Units.coe_map, MonoidHom.coe_ofClass, RingHom.comp_apply,
      CommRingCat.hom_comp, ← map_mul, hmul_scale j]
  -- Both ring homs agree on constants `C r` and differ by `c` on each `X j`.
  have ha_hom : a.IsHomogeneous d := (MvPolynomial.mem_homogeneousSubmodule d a).mp ha
  let fC : K →+* Γ(P, ⊤) := (p₂.appTop.hom.comp (quadricChartMap F hF n)).comp MvPolynomial.C
  have h1 : (p₁.appTop.hom.comp (quadricChartMap F hF m)) a =
      MvPolynomial.eval₂ fC
        (fun j ↦ (c : Γ(P, ⊤)) * p₂.appTop.hom (quadricChartMap F hF n (X j))) a := by
    have hφ : p₁.appTop.hom.comp (quadricChartMap F hF m) =
        MvPolynomial.eval₂Hom fC
          (fun j ↦ (c : Γ(P, ⊤)) * p₂.appTop.hom (quadricChartMap F hF n (X j))) := by
      apply MvPolynomial.ringHom_ext
      · intro r; simp [fC, hC_eq r]
      · intro j; simp [hX_eq j]
    exact DFunLike.congr_fun hφ a
  have h2 : (p₂.appTop.hom.comp (quadricChartMap F hF n)) a =
      MvPolynomial.eval₂ fC (fun j ↦ p₂.appTop.hom (quadricChartMap F hF n (X j))) a := by
    have hφ : p₂.appTop.hom.comp (quadricChartMap F hF n) =
        MvPolynomial.eval₂Hom fC (fun j ↦ p₂.appTop.hom (quadricChartMap F hF n (X j))) := by
      apply MvPolynomial.ringHom_ext
      · intro r; simp only [RingHom.comp_apply, MvPolynomial.eval₂Hom_C, fC]
      · intro j; simp only [RingHom.comp_apply, MvPolynomial.eval₂Hom_X']
    exact DFunLike.congr_fun hφ a
  rw [h1, h2]
  exact ha_hom.eval₂_const_mul _ _ _

/-- The glued rational morphism `π_F : (⨆ m, D₊(Fₘ)) ⟶ ℙᵍ`. -/
noncomputable def quadricProjMorph {N g : ℕ}
    (F : Fin (g + 1) → MvPolynomial (Fin (N + 1)) K)
    (hF : ∀ m, F m ∈ projSpaceGraded K N 2) :
    ((⨆ m : Fin (g + 1), Proj.basicOpen (projSpaceGraded K N) (F m) :
      (projSpace K N).Opens) : Scheme.{u}) ⟶ projSpace K g :=
  (Scheme.Opens.iSupOpenCover fun m ↦ Proj.basicOpen (projSpaceGraded K N) (F m)).glueMorphisms
    (quadricChartMorph F hF) (quadricChartMorph_compat F hF)

@[simp]
lemma homOfLE_comp_quadricProjMorph {N g : ℕ}
    (F : Fin (g + 1) → MvPolynomial (Fin (N + 1)) K)
    (hF : ∀ m, F m ∈ projSpaceGraded K N 2) (m : Fin (g + 1)) :
    (projSpace K N).homOfLE (le_iSup (fun k ↦ Proj.basicOpen (projSpaceGraded K N) (F k)) m) ≫
      quadricProjMorph F hF = quadricChartMorph F hF m :=
  (Scheme.Opens.iSupOpenCover fun k ↦ Proj.basicOpen (projSpaceGraded K N) (F k)).ι_glueMorphisms
    (quadricChartMorph F hF) (quadricChartMorph_compat F hF) m

lemma quadricProjMorph_over {N g : ℕ}
    (F : Fin (g + 1) → MvPolynomial (Fin (N + 1)) K)
    (hF : ∀ m, F m ∈ projSpaceGraded K N 2) :
    quadricProjMorph F hF ≫ (projSpace K g ↘ Spec (.of K)) =
      (⨆ m : Fin (g + 1), Proj.basicOpen (projSpaceGraded K N) (F m) :
        (projSpace K N).Opens).ι ≫ (projSpace K N ↘ Spec (.of K)) := by
  let 𝒰 := Scheme.Opens.iSupOpenCover fun m ↦ Proj.basicOpen (projSpaceGraded K N) (F m)
  refine 𝒰.hom_ext _ _ fun (m : Fin (g + 1)) ↦ ?_
  simp only [𝒰, Scheme.Opens.iSupOpenCover]
  rw [← Category.assoc, homOfLE_comp_quadricProjMorph, quadricChartMorph_over,
    ← Category.assoc, Scheme.homOfLE_ι]

lemma quadricProjMorph_preimage_basicOpen {N g : ℕ}
    (F : Fin (g + 1) → MvPolynomial (Fin (N + 1)) K)
    (hF : ∀ m, F m ∈ projSpaceGraded K N 2) (j : Fin (g + 1)) :
    quadricProjMorph F hF ⁻¹ᵁ Proj.basicOpen (projSpaceGraded K g) (X j) =
      (⨆ m : Fin (g + 1), Proj.basicOpen (projSpaceGraded K N) (F m) :
        (projSpace K N).Opens).ι ⁻¹ᵁ Proj.basicOpen (projSpaceGraded K N) (F j) := by
  let W : Fin (g + 1) → (projSpace K N).Opens :=
    fun m ↦ Proj.basicOpen (projSpaceGraded K N) (F m)
  ext x
  obtain ⟨m, hx_m⟩ := TopologicalSpace.Opens.mem_iSup.mp x.2
  let xm : (W m : Scheme.{u}) := ⟨x.1, hx_m⟩
  have hxm : (projSpace K N).homOfLE (le_iSup W m) xm = x := Subtype.ext (by simp [xm])
  rw [← hxm]
  change (projSpace K N).homOfLE (le_iSup W m) xm ∈
      quadricProjMorph F hF ⁻¹ᵁ Proj.basicOpen (projSpaceGraded K g) (X j) ↔
    (projSpace K N).homOfLE (le_iSup W m) xm ∈ (⨆ k, W k).ι ⁻¹ᵁ W j
  rw [← Scheme.Hom.mem_preimage, ← Scheme.Hom.comp_preimage, homOfLE_comp_quadricProjMorph,
    quadricChartMorph_preimage_basicOpen]
  change xm ∈ (W m).ι ⁻¹ᵁ W j ↔ (⨆ k, W k).ι ((projSpace K N).homOfLE (le_iSup W m) xm) ∈ W j
  rw [← Scheme.Hom.comp_apply, Scheme.homOfLE_ι]
  rfl

/-- Action of `quadricChartMorph F hF m` on the coordinate section `Xⱼ / Xₘ`: it pulls back to
`Fⱼ / Fₘ` on `Wₘ`. -/
lemma quadricChartMorph_appLE_projSpaceChartSec {N g : ℕ}
    (F : Fin (g + 1) → MvPolynomial (Fin (N + 1)) K)
    (hF : ∀ m, F m ∈ projSpaceGraded K N 2) (m j : Fin (g + 1)) :
    (quadricChartMorph F hF m).appLE (Proj.basicOpen (projSpaceGraded K g) (X m)) ⊤
        (by
          rw [quadricChartMorph_preimage_basicOpen]
          exact (Proj.basicOpen (projSpaceGraded K N) (F m)).ι_preimage_self.ge)
        (projSpaceChartSec K g m j) =
      (Proj.basicOpen (projSpaceGraded K N) (F m)).topIso.inv
        (Proj.awayToSection (projSpaceGraded K N) (F m)
          (Away.mk (projSpaceGraded K N) (hF m) 1 (F j) (by simpa using hF j))) := by
  let W_m := Proj.basicOpen (projSpaceGraded K N) (F m)
  let V_m := Proj.basicOpen (projSpaceGraded K g) (X m)
  have hu : IsUnit (quadricChartMap F hF m (X m)) := by
    rw [quadricChartMap_X_self]; exact isUnit_one
  let α : Away (projSpaceGraded K g) (X m) →+* Γ(W_m.toScheme, ⊤) :=
    Away.lift (projSpaceGraded K g) (quadricChartMap F hF m) hu
  have hfac : quadricChartMorph F hF m =
      (W_m.toScheme.toSpecΓ ≫ Spec.map (toCommRingCatHom α)) ≫
        Proj.awayι (projSpaceGraded K g) (X m) (X_mem_projSpaceGraded K g m) one_pos := by
    simpa only [Category.assoc] using quadricChartMorph_eq_toSpecΓ_awayLift F hF m
  have haway_app :
      Proj.awayToSection (projSpaceGraded K g) (X m) ≫
        (Proj.awayι (projSpaceGraded K g) (X m) (X_mem_projSpaceGraded K g m) one_pos).appLE
          V_m ⊤ (by
            dsimp only [V_m]
            rw [← Proj.opensRange_awayι (projSpaceGraded K g) (X m)
              (X_mem_projSpaceGraded K g m) one_pos]
            exact (Scheme.Hom.preimage_opensRange _).ge) =
        (Scheme.ΓSpecIso (.of (Away (projSpaceGraded K g) (X m)))).inv := by
    have := (Proj.basicOpenIsoAway (projSpaceGraded K g) (X m)
      (X_mem_projSpaceGraded K g m) one_pos).isIso_hom
    rw [Proj.basicOpenIsoAway_hom] at this
    rw [← IsIso.eq_inv_comp, Iso.eq_comp_inv]
    refine IsIso.eq_inv_of_inv_hom_id ?_
    rw [← cancel_mono V_m.topIso.inv]
    simp only [Category.assoc, Category.id_comp]
    rw [← Proj.basicOpenToSpec_app_top, ← Proj.basicOpenIsoSpec_hom (projSpaceGraded K g)
      (X m) (X_mem_projSpaceGraded K g m) one_pos, Scheme.Hom.app_eq_appLE]
    refine (Scheme.Hom.appLE_comp_appLE _ (Proj.awayι (projSpaceGraded K g) (X m)
      (X_mem_projSpaceGraded K g m) one_pos) _ ⊤ _ _ le_rfl).trans ?_
    simp only [Proj.awayι, Iso.hom_inv_id_assoc]
    rfl
  have happ_eq :
      Proj.awayToSection (projSpaceGraded K g) (X m) ≫
        (quadricChartMorph F hF m).appLE V_m ⊤ (by
          rw [quadricChartMorph_preimage_basicOpen]
          exact W_m.ι_preimage_self.ge) = toCommRingCatHom α := by
    have hsplit : (quadricChartMorph F hF m).appLE V_m ⊤ (by
          rw [quadricChartMorph_preimage_basicOpen]
          exact W_m.ι_preimage_self.ge) =
        (Proj.awayι (projSpaceGraded K g) (X m) (X_mem_projSpaceGraded K g m) one_pos).appLE
          V_m ⊤ (by
            dsimp only [V_m]
            rw [← Proj.opensRange_awayι (projSpaceGraded K g) (X m)
              (X_mem_projSpaceGraded K g m) one_pos]
            exact (Scheme.Hom.preimage_opensRange _).ge) ≫
        (W_m.toScheme.toSpecΓ ≫ Spec.map (toCommRingCatHom α)).appLE ⊤ ⊤
          (Scheme.Hom.preimage_top _).ge := by
      have h1 := Scheme.Hom.appLE_comp_appLE
        (W_m.toScheme.toSpecΓ ≫ Spec.map (toCommRingCatHom α))
        (Proj.awayι (projSpaceGraded K g) (X m) (X_mem_projSpaceGraded K g m) one_pos)
        V_m ⊤ ⊤ (by
          dsimp only [V_m]
          rw [← Proj.opensRange_awayι (projSpaceGraded K g) (X m)
            (X_mem_projSpaceGraded K g m) one_pos]
          exact (Scheme.Hom.preimage_opensRange _).ge) (Scheme.Hom.preimage_top _).ge
      have heq : ∀ {A B : Scheme.{u}} {f g : A ⟶ B} (_ : f = g) (U' : B.Opens) (V' : A.Opens)
          (ef : V' ≤ f ⁻¹ᵁ U') (eg : V' ≤ g ⁻¹ᵁ U'),
          f.appLE U' V' ef = g.appLE U' V' eg := by
        rintro _ _ _ _ rfl _ _ _ _; rfl
      exact (heq hfac V_m ⊤ _ _).trans h1.symm
    rw [hsplit, ← Category.assoc, haway_app]
    have htop : (W_m.toScheme.toSpecΓ ≫ Spec.map (toCommRingCatHom α)).appLE ⊤ ⊤
          (Scheme.Hom.preimage_top _).ge =
        (W_m.toScheme.toSpecΓ ≫ Spec.map (toCommRingCatHom α)).appTop :=
      Scheme.Hom.appLE_eq_app _
    rw [htop, Scheme.Hom.comp_appTop, ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality,
      Category.assoc, Scheme.toSpecΓ_appTop, Iso.inv_hom_id, Category.comp_id]
  have hval := ConcreteCategory.congr_hom happ_eq (projSpaceAwayCoord K g m j)
  rw [CommRingCat.comp_apply, ← projSpaceChartSec_def] at hval
  change (quadricChartMorph F hF m).appLE V_m ⊤ _ (projSpaceChartSec K g m j) =
    α (projSpaceAwayCoord K g m j) at hval
  rw [hval]
  dsimp only [α]
  rw [projSpaceAwayCoord_def, Away.lift_mk]
  have hunit_eq : (hu.unit⁻¹ : Γ(W_m.toScheme, ⊤)ˣ) = 1 := by
    rw [inv_eq_one]
    apply Units.ext
    rw [Units.val_one, IsUnit.unit_spec, quadricChartMap_X_self]
  rw [pow_one, hunit_eq, Units.val_one, mul_one, quadricChartMap_X]

/-- On `D₊(Xₗ) ⊆ ℙᴺ`, `chartCoordAlgHom (𝟙 ℙᴺ) l` sends `dehomogenize l p` to `p / Xₗ²` for any
quadric `p`. -/
lemma chartCoordAlgHom_id_dehomogenize {N : ℕ} (l : Fin (N + 1))
    {p : MvPolynomial (Fin (N + 1)) K} (hp : p ∈ projSpaceGraded K N 2) :
    let W_l := Proj.basicOpen (projSpaceGraded K N) (X l)
    let _ : Algebra K Γ(projSpace K N, W_l) :=
      (((projSpace K N).baseRingToStructurePresheaf K).app (op W_l)).hom.toAlgebra
    chartCoordAlgHom (𝟙 (projSpace K N)) l W_l (Scheme.Hom.id_preimage W_l).ge
        (TauCeti.dehomogenize l p) =
      Proj.awayToSection (projSpaceGraded K N) (X l)
        (Away.mk (projSpaceGraded K N) (X_mem_projSpaceGraded K N l) 2 p (by simpa using hp)) := by
  dsimp only
  let W_l := Proj.basicOpen (projSpaceGraded K N) (X l)
  have hWl_aff : IsAffineOpen W_l :=
    Proj.isAffineOpen_basicOpen _ _ (X_mem_projSpaceGraded K N l) one_pos
  let _ : Algebra K Γ(projSpace K N, W_l) :=
    (((projSpace K N).baseRingToStructurePresheaf K).app (op W_l)).hom.toAlgebra
  have hspec := SpecMap_chartCoordAlgHom (𝟙 (projSpace K N)) l W_l hWl_aff
    (Scheme.Hom.id_preimage W_l).ge
  have hres_id : Scheme.Hom.resLE (𝟙 (projSpace K N)) W_l W_l
      (Scheme.Hom.id_preimage W_l).ge = 𝟙 (W_l : Scheme.{u}) := by
    rw [← cancel_mono W_l.ι, Scheme.Hom.resLE_comp_ι, Category.comp_id, Category.id_comp]
  rw [hres_id, Category.id_comp] at hspec
  -- Compare with `basicOpenIsoSpec` via `projSpaceChartIso_inv_eq`.
  have hiso :
      hWl_aff.isoSpec.hom ≫
        Spec.map (toCommRingCatHom (chartCoordAlgHom (𝟙 (projSpace K N)) l W_l
          (Scheme.Hom.id_preimage W_l).ge).toRingHom) ≫
        Spec.map (CommRingCat.ofHom (projSpaceAwayEquiv K N l).toRingHom) =
        (Proj.basicOpenIsoSpec (projSpaceGraded K N) (X l)
          (X_mem_projSpaceGraded K N l) one_pos).hom := by
    rw [← Category.assoc, hspec]
    rw [← cancel_mono (Proj.basicOpenIsoSpec (projSpaceGraded K N) (X l)
      (X_mem_projSpaceGraded K N l) one_pos).inv]
    simp only [Category.assoc, Iso.hom_inv_id]
    rw [← projSpaceChartIso_inv_eq, Iso.hom_inv_id]
  have hspec_basic :
      (Proj.basicOpenIsoSpec (projSpaceGraded K N) (X l)
        (X_mem_projSpaceGraded K N l) one_pos).hom =
        hWl_aff.isoSpec.hom ≫ Spec.map (Proj.awayToSection (projSpaceGraded K N) (X l)) := by
    rw [hWl_aff.isoSpec_hom, Scheme.Opens.toSpecΓ, Category.assoc, ← Spec.map_comp,
      Proj.basicOpenIsoSpec_hom]
    have hcomp : Proj.awayToSection (projSpaceGraded K N) (X l) ≫ W_l.topIso.inv =
        (Scheme.ΓSpecIso _).inv ≫ (Proj.basicOpenToSpec (projSpaceGraded K N) (X l)).appTop := by
      rw [Scheme.Hom.appTop, Proj.basicOpenToSpec_app_top, ← Category.assoc, Iso.inv_hom_id,
        Category.id_comp]
    rw [hcomp, Spec.map_comp, ← Category.assoc,
      ← Scheme.toSpecΓ_naturality (Proj.basicOpenToSpec (projSpaceGraded K N) (X l)),
      Category.assoc, ← Scheme.isoSpec_Spec_inv, Scheme.toSpecΓ_isoSpec_inv, Category.comp_id]
  rw [hspec_basic, ← Spec.map_comp, cancel_epi] at hiso
  have hring := Spec.map_injective hiso
  have hval := ConcreteCategory.congr_hom hring
    (Away.mk (projSpaceGraded K N) (X_mem_projSpaceGraded K N l) 2 p (by simpa using hp))
  change chartCoordAlgHom (𝟙 (projSpace K N)) l W_l (Scheme.Hom.id_preimage W_l).ge
      ((projSpaceAwayEquiv K N l)
        (Away.mk (projSpaceGraded K N) (X_mem_projSpaceGraded K N l) 2 p (by simpa using hp))) =
    Proj.awayToSection (projSpaceGraded K N) (X l)
      (Away.mk (projSpaceGraded K N) (X_mem_projSpaceGraded K N l) 2 p (by simpa using hp)) at hval
  rw [projSpaceAwayEquiv_mk] at hval
  exact hval

end QuadricProjGluing

section MainProjection

variable {K : Type u} [Field K] [IsAlgClosed K]

/-- Choose a linear form `L` in `K[X₀, …, Xₙ]` not vanishing at any point of a finite subset
indexed by `Y`. -/
private lemma exists_linear_form_avoid_finite {N : ℕ} {Y : Type*} [Finite Y]
    (f : Y → projSpace K N) :
    ∃ L : MvPolynomial (Fin (N + 1)) K, L ∈ projSpaceGraded K N 1 ∧
      ∀ y : Y, L ∉ (f y).asHomogeneousIdeal := by
  let _ : Fintype Y := Fintype.ofFinite Y
  have hpoly : ∀ y : Y, ∃ G : MvPolynomial (Fin (N + 1)) K, G ≠ 0 ∧
      ∀ c : Fin (N + 1) → K, MvPolynomial.eval c G ≠ 0 →
        (∑ r : Fin (N + 1), MvPolynomial.C (c r) * MvPolynomial.X r) ∉
          (f y).asHomogeneousIdeal := by
    intro y
    have hy_cov : f y ∈ ⨆ r : Fin (N + 1), Proj.basicOpen (projSpaceGraded K N) (X r) := by
      rw [iSup_basicOpen_projSpace_eq_top]; trivial
    obtain ⟨r₀, hr₀⟩ := TopologicalSpace.Opens.mem_iSup.mp hy_cov
    obtain ⟨G, hG_ne, hG⟩ :=
      exists_nonzero_linear_poly_notMem_prime (K := K) (f y).asHomogeneousIdeal.toIdeal
        (MvPolynomial.X : Fin (N + 1) → MvPolynomial (Fin (N + 1)) K) ⟨r₀, hr₀⟩
    refine ⟨G, hG_ne, fun c hc hmem ↦ hG c hc ?_⟩
    have heq : (∑ r : Fin (N + 1), c r • (MvPolynomial.X r : MvPolynomial (Fin (N + 1)) K)) =
        ∑ r : Fin (N + 1), MvPolynomial.C (c r) * MvPolynomial.X r :=
      Finset.sum_congr rfl fun r _ ↦ by rw [Algebra.smul_def, MvPolynomial.algebraMap_eq]
    rw [heq]
    exact hmem
  choose G hG_ne hG using hpoly
  let G_tot : MvPolynomial (Fin (N + 1)) K := ∏ y : Y, G y
  have hG_tot_ne : G_tot ≠ 0 := Finset.prod_ne_zero_iff.mpr fun y _ ↦ hG_ne y
  obtain ⟨c, hc⟩ := exists_eval_ne_zero_of_ne_zero hG_tot_ne
  refine ⟨∑ r : Fin (N + 1), MvPolynomial.C (c r) * MvPolynomial.X r, ?_, fun y ↦ ?_⟩
  · refine Submodule.sum_mem _ fun r _ ↦ ?_
    have h0 : MvPolynomial.C (c r) ∈ projSpaceGraded K N 0 :=
      (MvPolynomial.mem_homogeneousSubmodule 0 _).mpr (MvPolynomial.isHomogeneous_C _ _)
    simpa using SetLike.mul_mem_graded h0 (X_mem_projSpaceGraded K N r)
  · apply hG y c
    intro h0
    apply hc
    simp only [G_tot, map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ y) h0

omit [IsAlgClosed K] in
/-- A smooth `0`-dimensional `K`-scheme has every point closed. -/
private lemma isClosed_singleton_of_smoothOfRelativeDimension_zero
    {Y : Scheme.{u}} [Y.Over (Spec (.of K))] [SmoothOfRelativeDimension 0 (Y ↘ Spec (.of K))]
    (w : Y) : IsClosed ({w} : Set Y) := by
  have hY_sm : Smooth (Y ↘ Spec (.of K)) := SmoothOfRelativeDimension.smooth 0 _
  have hY_jac : JacobsonSpace Y := LocallyOfFiniteType.jacobsonSpace (Y ↘ Spec (.of K))
  obtain ⟨_, ⟨U₀, hU₀, rfl⟩, hwU, -⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ w) isOpen_univ
  let U : Y.Opens := U₀
  have hUaff : IsAffineOpen U := hU₀
  let p : PrimeSpectrum Γ(Y, U) := hUaff.primeIdealOf ⟨w, hwU⟩
  obtain ⟨m, hm_max, hpm⟩ := Ideal.exists_le_maximal p.asIdeal p.isPrime.ne_top
  let q : PrimeSpectrum Γ(Y, U) := ⟨m, hm_max.isPrime⟩
  let z : Y := hUaff.fromSpec q
  have hzU : z ∈ U := by
    rw [← SetLike.mem_coe, ← hUaff.range_fromSpec]
    exact ⟨q, rfl⟩
  have hq_eq : hUaff.isoSpec.hom ⟨z, hzU⟩ = q := by
    have h1 : (hUaff.isoSpec.inv ≫ hUaff.isoSpec.hom) q = q := by rw [Iso.inv_hom_id]; rfl
    have h2 : U.ι (hUaff.isoSpec.inv q) = z := by
      change (hUaff.isoSpec.inv ≫ U.ι) q = hUaff.fromSpec q
      rw [hUaff.isoSpec_inv_ι]
    have h3 : hUaff.isoSpec.inv q = ⟨z, hzU⟩ := Subtype.ext h2
    rw [← h3]
    exact h1
  have hz_cl : IsClosed ({z} : Set Y) := by
    have hz_cl_U : IsClosed ({(⟨z, hzU⟩ : (U : Scheme.{u}))} : Set (U : Scheme.{u})) := by
      have hq_cl : IsClosed ({q} : Set (Spec (.of Γ(Y, U)))) :=
        (PrimeSpectrum.isClosed_singleton_iff_isMaximal q).mpr hm_max
      have heq : ({(⟨z, hzU⟩ : (U : Scheme.{u}))} : Set (U : Scheme.{u})) =
          hUaff.isoSpec.hom ⁻¹' ({q} : Set (Spec (.of Γ(Y, U)))) := by
        ext ⟨u, hu⟩
        constructor
        · intro hu_eq
          have hsub : (⟨u, hu⟩ : (U : Scheme.{u})) = ⟨z, hzU⟩ := Set.mem_singleton_iff.mp hu_eq
          change hUaff.isoSpec.hom ⟨u, hu⟩ = q
          rw [hsub, hq_eq]
        · intro h1
          have h1' : hUaff.isoSpec.hom ⟨u, hu⟩ = q := h1
          have h2 : hUaff.fromSpec (hUaff.isoSpec.hom ⟨u, hu⟩) = u := by
            change (hUaff.isoSpec.hom ≫ hUaff.fromSpec) ⟨u, hu⟩ = u
            rw [hUaff.isoSpec_hom_fromSpec]; rfl
          have huz : u = z := by rw [← h2, h1']
          exact Set.mem_singleton_iff.mpr (Subtype.ext huz)
      rw [heq]
      exact hq_cl.preimage hUaff.isoSpec.hom.continuous
    have hz_lc : IsLocallyClosed ({z} : Set Y) := by
      have heq : ({z} : Set Y) = (U : Set Y) ∩ closure ({z} : Set Y) := by
        ext u
        refine ⟨fun hu ↦ ⟨hu ▸ hzU, subset_closure hu⟩, fun ⟨huU, hucl⟩ ↦ ?_⟩
        let zU : (U : Scheme.{u}) := ⟨z, hzU⟩
        let uU : (U : Scheme.{u}) := ⟨u, huU⟩
        have hpre : uU ∈ U.ι ⁻¹' closure (U.ι '' ({zU} : Set (U : Scheme.{u}))) := by
          rw [Set.image_singleton]
          exact hucl
        rw [← U.ι.isOpenEmbedding.isInducing.closure_eq_preimage_closure_image] at hpre
        change uU ∈ closure ({(⟨z, hzU⟩ : (U : Scheme.{u}))} : Set (U : Scheme.{u})) at hpre
        rw [hz_cl_U.closure_eq] at hpre
        exact congrArg Subtype.val (Set.mem_singleton_iff.mp hpre)
      rw [heq]
      exact U.isOpen.isLocallyClosed.inter isClosed_closure.isLocallyClosed
    obtain ⟨y, hy1, hy_cl⟩ := nonempty_inter_closedPoints (Set.singleton_nonempty z) hz_lc
    rw [Set.mem_singleton_iff] at hy1
    exact hy1 ▸ hy_cl
  have hdim0 : ringKrullDim (Y.presheaf.stalk z) = 0 :=
    ((TauCeti.AlgebraicGeometry.smoothOfRelativeDimension_iff_ringKrullDim_stalk_eq
      (Y ↘ Spec (.of K)) 0).mp inferInstance).2 z hz_cl
  have hheight0 : m.height = 0 := by
    have hco : ringKrullDim (Y.presheaf.stalk z) = (m.height : WithBot ℕ∞) := by
      have h1 : ringKrullDim (Localization.AtPrime m) = (m.height : WithBot ℕ∞) :=
        IsLocalization.AtPrime.ringKrullDim_eq_height m (Localization.AtPrime m)
      have hU_iso : IsIso (U.ι.stalkMap ⟨z, hzU⟩) :=
        ((IsOpenImmersion.iff_isIso_stalkMap (f := U.ι)).mp inferInstance).2 ⟨z, hzU⟩
      have hSpec_iso : IsIso (hUaff.isoSpec.hom.stalkMap ⟨z, hzU⟩) :=
        ((IsOpenImmersion.iff_isIso_stalkMap (f := hUaff.isoSpec.hom)).mp inferInstance).2 ⟨z, hzU⟩
      let eStalk : Y.presheaf.stalk z ≅ CommRingCat.of (Localization.AtPrime m) :=
        (@asIso _ _ _ _ (U.ι.stalkMap ⟨z, hzU⟩) hU_iso) ≪≫
          (@asIso _ _ _ _ (hUaff.isoSpec.hom.stalkMap ⟨z, hzU⟩) hSpec_iso).symm ≪≫
          (eqToIso (congrArg (Spec (.of Γ(Y, U))).presheaf.stalk hq_eq)) ≪≫
          (StructureSheaf.stalkIso Γ(Y, U) q).symm.toRingEquiv.toCommRingCatIso
      exact (ringKrullDim_eq_of_ringEquiv eStalk.commRingCatIsoToRingEquiv).trans h1
    rw [hco] at hdim0
    exact WithBot.coe_injective (by simpa using hdim0)
  have hpm_eq : p.asIdeal = m := by
    have hmin : m ∈ minimalPrimes Γ(Y, U) := Ideal.height_eq_zero_iff.mp hheight0
    exact le_antisymm hpm (hmin.2 ⟨p.isPrime, bot_le⟩ hpm)
  have hwz : w = z := by
    have hpq : p = q := PrimeSpectrum.ext hpm_eq
    have h1 : hUaff.fromSpec p = w := by
      change (hUaff.isoSpec.hom ≫ hUaff.fromSpec) ⟨w, hwU⟩ = w
      rw [hUaff.isoSpec_hom_fromSpec]; rfl
    rw [← h1, hpq]
  rwa [hwz]

/-- **Quadric pencil projection**: given a normal integral projective `K`-scheme `X ↪ ℙᴺ` of
dimension `g ≥ 2` over an algebraically closed field `K` with a smooth `K`-rational point `x₀`
mapping to `[1 : 0 : … : 0]`, there exists a finite `K`-morphism `ψ : X ⟶ ℙᵍ` carrying `x₀` to
`coordPointZero K g` whose scheme-theoretic fibers over `coordLineIncl K g` and `coordPointZero K g`
are a smooth `1`-dimensional closed subscheme `Y_curve` (lying inside the smooth locus of `X`) and
a finite smooth `0`-dimensional closed subscheme `Y_pt`, both containing `x₀`, and such that
`ψ⁻¹(D₊(X_g))` is nonempty. -/
theorem exists_quadric_pencil_projection {N g : ℕ} (hg : 2 ≤ g) {X : Scheme.{u}}
    [X.Over (Spec (.of K))] [IsIntegral X] [IsNormalScheme X] [AlgebraicGeometry.IsNoetherian X]
    [LocallyOfFiniteType (X ↘ Spec (.of K))]
    (i_X : X ⟶ projSpace K N) [IsClosedImmersion i_X] [i_X.IsOver (Spec (.of K))]
    (x₀ : Spec (.of K) ⟶ X)
    (hx₀_over : x₀ ≫ (X ↘ Spec (.of K)) = 𝟙 (Spec (.of K)))
    (hx₀_emb : x₀ ≫ i_X = coordPointZero K N)
    (hx₀_reg : x₀ (IsLocalRing.closedPoint K) ∈ X.regularLocus)
    (hdim : topologicalKrullDim X = g) :
    ∃ (ψ : X ⟶ projSpace K g) (_ : ψ.IsOver (Spec (.of K))) (_ : IsFinite ψ)
      (Y_curve : Scheme.{u}) (_ : Y_curve.Over (Spec (.of K)))
      (j_curve : Y_curve ⟶ X) (π_curve : Y_curve ⟶ projectiveLine K)
      (x_c : Spec (.of K) ⟶ Y_curve)
      (Y_pt : Scheme.{u}) (_ : Y_pt.Over (Spec (.of K)))
      (j_pt : Y_pt ⟶ X) (x_p : Spec (.of K) ⟶ Y_pt),
      x₀ ≫ ψ = coordPointZero K g ∧
      (ψ ⁻¹ᵁ Proj.basicOpen (projSpaceGraded K g) (MvPolynomial.X (Fin.last g))).1.Nonempty ∧
      IsClosedImmersion j_curve ∧
      j_curve.IsOver (Spec (.of K)) ∧
      SmoothOfRelativeDimension 1 (Y_curve ↘ Spec (.of K)) ∧
      (∀ y : Y_curve, j_curve y ∈ (X ↘ Spec (.of K)).smoothLocus) ∧
      x_c ≫ j_curve = x₀ ∧
      IsPullback j_curve π_curve ψ (coordLineIncl K g (by omega)) ∧
      IsClosedImmersion j_pt ∧
      j_pt.IsOver (Spec (.of K)) ∧
      SmoothOfRelativeDimension 0 (Y_pt ↘ Spec (.of K)) ∧
      Finite Y_pt ∧
      x_p ≫ j_pt = x₀ ∧
      IsPullback j_pt (Y_pt ↘ Spec (.of K)) ψ (coordPointZero K g) := by
  have hg1 : 1 ≤ g := by omega
  obtain ⟨Q, Y_curve, hYc_over, j_curve, x_c, Y_pt, hYp_over, j_pt, x_p,
    hQ, hjc_cl, hjc_over, hYc_sm1, hjc_sm, hxc_j,
    hjp_cl, hjp_over, hYp_sm0, hYp_fin, hxp_j,
    hker_c, hker_p, hrange_p⟩ :=
    exists_quadric_bertini_sequence hg i_X x₀ hx₀_over hx₀_emb hx₀_reg hdim
  -- Choose a linear form `L` avoiding every point of `i_X (j_pt Y_pt)`.
  obtain ⟨L, hL_deg, hL_avoid⟩ := exists_linear_form_avoid_finite (fun y : Y_pt ↦ i_X (j_pt y))
  have hL2_deg : L ^ 2 ∈ projSpaceGraded K N 2 := by
    simpa using SetLike.pow_mem_graded 2 hL_deg
  let F : Fin (g + 1) → MvPolynomial (Fin (N + 1)) K :=
    Fin.cases (L ^ 2) Q
  have hF : ∀ m, F m ∈ projSpaceGraded K N 2 := fun m ↦ by
    refine Fin.cases ?_ (fun i ↦ (hQ i).1) m
    exact hL2_deg
  let W : Fin (g + 1) → (projSpace K N).Opens :=
    fun m ↦ Proj.basicOpen (projSpaceGraded K N) (F m)
  let W_tot : (projSpace K N).Opens := ⨆ m, W m
  -- Show `Set.range i_X ⊆ Set.range W_tot.ι`.
  have hrange_iX : Set.range i_X ⊆ Set.range W_tot.ι := by
    rintro _ ⟨z, rfl⟩
    rw [Scheme.Opens.range_ι]
    by_cases hmem : z ∈ Set.range j_pt
    · obtain ⟨y, rfl⟩ := hmem
      refine TopologicalSpace.Opens.mem_iSup.mpr ⟨0, ?_⟩
      change L ^ 2 ∉ (i_X (j_pt y)).asHomogeneousIdeal
      intro hsq
      exact hL_avoid y ((i_X (j_pt y)).isPrime.mem_of_pow_mem 2 hsq)
    · have hnot : ¬ ∀ i : Fin g, Q i ∈ (i_X z).asHomogeneousIdeal := fun h ↦
        hmem ((hrange_p z).mpr h)
      push Not at hnot
      obtain ⟨i, hi⟩ := hnot
      exact TopologicalSpace.Opens.mem_iSup.mpr ⟨i.succ, hi⟩
  let i_lift : X ⟶ (W_tot : Scheme.{u}) := IsOpenImmersion.lift W_tot.ι i_X hrange_iX
  have hi_lift_fac : i_lift ≫ W_tot.ι = i_X := IsOpenImmersion.lift_fac W_tot.ι i_X hrange_iX
  let ψ : X ⟶ projSpace K g := i_lift ≫ quadricProjMorph F hF
  have hψ_over : ψ.IsOver (Spec (.of K)) := ⟨by
    dsimp only [ψ]
    rw [Category.assoc, quadricProjMorph_over, ← Category.assoc, hi_lift_fac, comp_over]⟩
  have hψ_pre (m : Fin (g + 1)) :
      ψ ⁻¹ᵁ Proj.basicOpen (projSpaceGraded K g) (MvPolynomial.X m) = i_X ⁻¹ᵁ W m := by
    dsimp only [ψ]
    rw [Scheme.Hom.comp_preimage, quadricProjMorph_preimage_basicOpen,
      ← Scheme.Hom.comp_preimage, hi_lift_fac]
  have hψ_aff : IsAffineHom ψ := by
    refine isAffineHom_of_forall_exists_isAffineOpen ψ fun y ↦ ?_
    have hy : y ∈ ⨆ m : Fin (g + 1),
        Proj.basicOpen (projSpaceGraded K g) (MvPolynomial.X m) := by
      rw [iSup_basicOpen_projSpace_eq_top]; trivial
    obtain ⟨m, hm⟩ := TopologicalSpace.Opens.mem_iSup.mp hy
    refine ⟨Proj.basicOpen (projSpaceGraded K g) (MvPolynomial.X m), hm,
      Proj.isAffineOpen_basicOpen _ _ (X_mem_projSpaceGraded K g m) one_pos, ?_⟩
    rw [hψ_pre m]
    exact (Proj.isAffineOpen_basicOpen _ _ (hF m) two_pos).preimage i_X
  have hX_prop : IsProper (X ↘ Spec (.of K)) := by
    rw [← comp_over i_X (Spec (.of K))]
    infer_instance
  have hψ_prop : IsProper ψ := by
    have : IsProper (ψ ≫ (projSpace K g ↘ Spec (.of K))) := by
      rw [comp_over ψ (Spec (.of K))]
      exact hX_prop
    exact IsProper.of_comp ψ (projSpace K g ↘ Spec (.of K))
  have hψ_fin : IsFinite ψ := IsFinite.iff_isProper_and_isAffineHom.mpr ⟨hψ_prop, hψ_aff⟩
  -- Prove `x₀ ≫ ψ = coordPointZero K g`.
  have hx₀_in_W0 : Set.range (x₀ ≫ i_X) ⊆ Set.range (W 0).ι := by
    rintro _ ⟨pt, rfl⟩
    rw [Scheme.Opens.range_ι]
    have hpt : x₀ pt = j_pt (x_p pt) := by
      rw [← Scheme.Hom.comp_apply, hxp_j]
    rw [Scheme.Hom.comp_apply, hpt]
    change L ^ 2 ∉ (i_X (j_pt (x_p pt))).asHomogeneousIdeal
    intro hsq
    exact hL_avoid (x_p pt) ((i_X (j_pt (x_p pt))).isPrime.mem_of_pow_mem 2 hsq)
  have hx₀_ψ : x₀ ≫ ψ = coordPointZero K g := by
    let x₀_W0 : Spec (.of K) ⟶ (W 0 : Scheme.{u}) :=
      IsOpenImmersion.lift (W 0).ι (x₀ ≫ i_X) hx₀_in_W0
    have hx₀_W0_fac : x₀_W0 ≫ (W 0).ι = x₀ ≫ i_X :=
      IsOpenImmersion.lift_fac (W 0).ι (x₀ ≫ i_X) hx₀_in_W0
    have hx₀_lift : x₀ ≫ i_lift = x₀_W0 ≫ (projSpace K N).homOfLE (le_iSup W 0) := by
      rw [← cancel_mono W_tot.ι, Category.assoc, hi_lift_fac, Category.assoc,
        Scheme.homOfLE_ι, hx₀_W0_fac]
    have hstep1 : x₀ ≫ ψ = x₀_W0 ≫ quadricChartMorph F hF 0 := by
      dsimp only [ψ]
      rw [← Category.assoc, hx₀_lift, Category.assoc, homOfLE_comp_quadricProjMorph]
    have hu0 : IsUnit ((x₀_W0.appTop.hom.comp (quadricChartMap F hF 0)) (MvPolynomial.X 0)) := by
      rw [RingHom.comp_apply, quadricChartMap_X_self, map_one]; exact isUnit_one
    rw [hstep1, quadricChartMorph, Proj.fromOfGlobalSections_naturality,
      Proj.fromOfGlobalSections_eq_toSpecΓ_awayLift _ _ one_pos (X_mem_projSpaceGraded K g 0) hu0]
    rw [coordPointZero_def, projSpaceChartIso_inv_eq, Category.assoc, Proj.basicOpenIsoSpec_inv_ι,
      ← Category.assoc, ← Category.assoc (Spec.map _), ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    have hspec_eq : (Spec (.of K)).toSpecΓ ≫
        Spec.map (toCommRingCatHom (Away.lift (projSpaceGraded K g)
          (x₀_W0.appTop.hom.comp (quadricChartMap F hF 0)) hu0)) =
        Spec.map (CommRingCat.ofHom ((MvPolynomial.eval (0 : Fin g → K)).comp
          (projSpaceAwayEquiv K g 0).toRingHom)) := by
      rw [← SpecMap_ΓSpecIso_hom, ← Spec.map_comp]
      congr 1
      apply CommRingCat.hom_ext
      have hring_eval :
          (Scheme.ΓSpecIso (.of K)).hom.hom.comp
            (x₀_W0.appTop.hom.comp (quadricChartMap F hF 0)) =
            MvPolynomial.eval (Pi.single 0 (1 : K)) := by
        apply MvPolynomial.ringHom_ext
        · intro c
          rw [RingHom.comp_apply, RingHom.comp_apply, quadricChartMap_C, MvPolynomial.eval_C]
          change (Scheme.ΓSpecIso (.of K)).hom.hom
            (x₀_W0.appTop.hom (((W 0).ι ≫ (projSpace K N ↘ Spec (.of K))).appTop
              ((Scheme.ΓSpecIso (.of K)).inv c))) = c
          have hcomp : x₀_W0 ≫ (W 0).ι ≫ (projSpace K N ↘ Spec (.of K)) = 𝟙 (Spec (.of K)) := by
            rw [← Category.assoc, hx₀_W0_fac, Category.assoc, comp_over i_X (Spec (.of K)),
              hx₀_over]
          have h1 : (x₀_W0.appTop.hom
              (((W 0).ι ≫ (projSpace K N ↘ Spec (.of K))).appTop
                ((Scheme.ΓSpecIso (.of K)).inv c))) =
              (Scheme.ΓSpecIso (.of K)).inv c := by
            change (((W 0).ι ≫ (projSpace K N ↘ Spec (.of K))).appTop ≫ x₀_W0.appTop)
              ((Scheme.ΓSpecIso (.of K)).inv c) = _
            rw [← Scheme.Hom.comp_appTop, hcomp, Scheme.Hom.id_appTop]
            rfl
          rw [h1]
          exact ConcreteCategory.congr_hom (Scheme.ΓSpecIso (.of K)).inv_hom_id c
        · intro j
          refine Fin.cases ?_ (fun i ↦ ?_) j
          · rw [RingHom.comp_apply, RingHom.comp_apply, quadricChartMap_X_self, map_one, map_one,
              MvPolynomial.eval_X, Pi.single_eq_same]
          · simp only [RingHom.comp_apply, MvPolynomial.eval_X,
              Pi.single_eq_of_ne (Fin.succ_ne_zero i)]
            -- `Q i / L²` vanishes at `x₀_W0 (closedPoint K)` since `Q i` vanishes at `i_X (x₀ pt)`.
            rw [quadricChartMap_X]
            let s_i := Proj.awayToSection (projSpaceGraded K N) (F 0)
              (Away.mk (projSpaceGraded K N) (hF 0) 1 (F i.succ) (by simpa using hF i.succ))
            change (Scheme.ΓSpecIso (.of K)).hom.hom
              (x₀_W0.appTop.hom ((W 0).topIso.inv s_i)) = 0
            by_contra hne
            have hu_val : IsUnit ((Scheme.ΓSpecIso (.of K)).hom.hom
                (x₀_W0.appTop.hom ((W 0).topIso.inv s_i))) := isUnit_iff_ne_zero.mpr hne
            have hu_top : IsUnit (x₀_W0.appTop.hom ((W 0).topIso.inv s_i)) :=
              (MulEquiv.isUnit_map
                (Scheme.ΓSpecIso (.of K)).commRingCatIsoToRingEquiv.toMulEquiv).mp hu_val
            let pt : Spec (.of K) := IsLocalRing.closedPoint K
            have hmem_bo : pt ∈
                (Spec (.of K)).basicOpen (x₀_W0.appTop.hom ((W 0).topIso.inv s_i)) := by
              rw [Scheme.basicOpen_of_isUnit _ hu_top]; trivial
            rw [← Scheme.Hom.preimage_basicOpen_top] at hmem_bo
            have hmem_W0 : x₀_W0 pt ∈
                (W 0).toScheme.basicOpen ((W 0).topIso.inv s_i) := hmem_bo
            have hmem_img : (W 0).ι (x₀_W0 pt) ∈
                (W 0).ι ''ᵁ (W 0).toScheme.basicOpen ((W 0).topIso.inv s_i) :=
              ⟨_, hmem_W0, rfl⟩
            rw [Scheme.Opens.ι_image_basicOpen_topIso_inv, Proj.basicOpen_awayToSection_mk,
              Proj.basicOpen_mul] at hmem_img
            have hnot_Qi :
                F i.succ ∉ (i_X (x₀ pt)).asHomogeneousIdeal := by
              have hpt_eq : (W 0).ι (x₀_W0 pt) = i_X (x₀ pt) := by
                rw [← Scheme.Hom.comp_apply, hx₀_W0_fac, Scheme.Hom.comp_apply]
              rw [← hpt_eq]
              exact hmem_img.2
            have hQi_mem : Q i ∈ (i_X (x₀ pt)).asHomogeneousIdeal := by
              have hrange_x0 : x₀ pt ∈ Set.range j_pt :=
                ⟨x_p pt, by rw [← Scheme.Hom.comp_apply, hxp_j]⟩
              exact (hrange_p _).mp hrange_x0 i
            exact hnot_Qi hQi_mem
      have hcomp_lift :
          (Scheme.ΓSpecIso (.of K)).hom.hom.comp
            (Away.lift (projSpaceGraded K g) (x₀_W0.appTop.hom.comp (quadricChartMap F hF 0))
              hu0) =
            Away.lift (projSpaceGraded K g) (MvPolynomial.eval (Pi.single 0 (1 : K)))
              (by simp) := by
        rw [RingHom.comp_homogeneousLocalizationAwayLift]
        congr 1
      dsimp only [toCommRingCatHom]
      change (Scheme.ΓSpecIso (.of K)).hom.hom.comp
        (Away.lift (projSpaceGraded K g) (x₀_W0.appTop.hom.comp (quadricChartMap F hF 0)) hu0) = _
      rw [hcomp_lift]
      ext z
      obtain ⟨m, p, hp, rfl⟩ := Away.mk_surjective (projSpaceGraded K g)
        (X_mem_projSpaceGraded K g 0) z
      simp only [Away.lift_mk, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val,
        IsUnit.unit_spec, MvPolynomial.eval_X, Pi.single_eq_same, one_pow, inv_one, mul_one,
        CommRingCat.hom_ofHom, RingHom.comp_apply]
      change MvPolynomial.eval (Pi.single 0 (1 : K)) p =
        MvPolynomial.eval (fun _ : Fin g ↦ (0 : K))
          (projSpaceAwayEquiv K g 0 (Away.mk (projSpaceGraded K g)
            (X_mem_projSpaceGraded K g 0) m p hp))
      rw [projSpaceAwayEquiv_mk]
      have hdehom_eval : MvPolynomial.eval (fun _ : Fin g ↦ (0 : K)) (TauCeti.dehomogenize 0 p) =
          MvPolynomial.eval (Pi.single 0 (1 : K)) p := by
        rw [← MvPolynomial.aeval_eq_eval, TauCeti.aeval_dehomogenize]
        have hins : Fin.insertNth (α := fun _ ↦ K) 0 (1 : K) (fun _ : Fin g ↦ (0 : K)) =
            Pi.single 0 1 := by
          ext k
          refine Fin.cases ?_ (fun r ↦ ?_) k <;> simp
        rw [hins, MvPolynomial.aeval_eq_eval]
      exact hdehom_eval.symm
    rw [hspec_eq]
  -- Prove the ideal-sheaf pullback equations on the affine open cover `U_{m, l}` of `X`.
  let U_ml : Fin (g + 1) × Fin (N + 1) → X.Opens :=
    fun p ↦ i_X ⁻¹ᵁ (W p.1 ⊓ Proj.basicOpen (projSpaceGraded K N) (MvPolynomial.X p.2))
  have hUml_aff (p : Fin (g + 1) × Fin (N + 1)) : IsAffineOpen (U_ml p) := by
    have hW_aff : IsAffineOpen
        (W p.1 ⊓ Proj.basicOpen (projSpaceGraded K N) (MvPolynomial.X p.2)) := by
      have heq : W p.1 ⊓ Proj.basicOpen (projSpaceGraded K N) (MvPolynomial.X p.2) =
          Proj.basicOpen (projSpaceGraded K N) (F p.1 * MvPolynomial.X p.2) :=
        (Proj.basicOpen_mul (projSpaceGraded K N) (F p.1) (MvPolynomial.X p.2)).symm
      rw [heq]
      exact Proj.isAffineOpen_basicOpen _ _
        (SetLike.mul_mem_graded (hF p.1) (X_mem_projSpaceGraded K N p.2)) (by decide)
    exact hW_aff.preimage i_X
  have hUml_cov : ⨆ p : Fin (g + 1) × Fin (N + 1), U_ml p = ⊤ := by
    refine eq_top_iff.mpr fun z _ ↦ TopologicalSpace.Opens.mem_iSup.mpr ?_
    have hz_W : i_X z ∈ W_tot := by
      have : i_X z ∈ Set.range W_tot.ι := hrange_iX ⟨z, rfl⟩
      rwa [Scheme.Opens.range_ι] at this
    obtain ⟨m, hm⟩ := TopologicalSpace.Opens.mem_iSup.mp hz_W
    have hz_X : i_X z ∈ ⨆ l : Fin (N + 1),
        Proj.basicOpen (projSpaceGraded K N) (MvPolynomial.X l) := by
      rw [iSup_basicOpen_projSpace_eq_top]; trivial
    obtain ⟨l, hl⟩ := TopologicalSpace.Opens.mem_iSup.mp hz_X
    exact ⟨(m, l), ⟨hm, hl⟩⟩
  have hUml_le_ψ (m : Fin (g + 1)) (l : Fin (N + 1)) :
      U_ml (m, l) ≤ ψ ⁻¹ᵁ Proj.basicOpen (projSpaceGraded K g) (MvPolynomial.X m) := by
    rw [hψ_pre m]
    exact i_X.preimage_mono inf_le_left
  have hUml_le_l (m : Fin (g + 1)) (l : Fin (N + 1)) :
      U_ml (m, l) ≤ i_X ⁻¹ᵁ Proj.basicOpen (projSpaceGraded K N) (MvPolynomial.X l) :=
    i_X.preimage_mono inf_le_right
  -- Key section relation on each `U_{m, l}`:
  -- `ψ^*(Xⱼ / Xₘ) * uₘ = chartCoordAlgHom i_X l (dehom l (F j))` with `uₘ` a unit.
  have hsec_rel (m : Fin (g + 1)) (l : Fin (N + 1)) :
      let _ : Algebra K Γ(X, U_ml (m, l)) :=
        ((X.baseRingToStructurePresheaf K).app (op (U_ml (m, l)))).hom.toAlgebra
      ∃ u : Γ(X, U_ml (m, l))ˣ, ∀ j : Fin (g + 1),
        (ψ.appLE (Proj.basicOpen (projSpaceGraded K g) (MvPolynomial.X m)) (U_ml (m, l))
          (hUml_le_ψ m l)).hom (projSpaceChartSec K g m j) * (u : Γ(X, U_ml (m, l))) =
          chartCoordAlgHom i_X l (U_ml (m, l)) (hUml_le_l m l)
            (TauCeti.dehomogenize l (F j)) := by
    dsimp only
    let _ : Algebra K Γ(X, U_ml (m, l)) :=
      ((X.baseRingToStructurePresheaf K).app (op (U_ml (m, l)))).hom.toAlgebra
    let W_l := Proj.basicOpen (projSpaceGraded K N) (MvPolynomial.X l)
    let O := W m ⊓ W_l
    let s_j (j : Fin (g + 1)) : Γ(projSpace K N, O) :=
      (projSpace K N).presheaf.map (homOfLE (inf_le_left : O ≤ W m)).op
        (Proj.awayToSection (projSpaceGraded K N) (F m)
          (Away.mk (projSpaceGraded K N) (hF m) 1 (F j) (by simpa using hF j)))
    let t_j (j : Fin (g + 1)) : Γ(projSpace K N, O) :=
      (projSpace K N).presheaf.map (homOfLE (inf_le_right : O ≤ W_l)).op
        (Proj.awayToSection (projSpaceGraded K N) (MvPolynomial.X l)
          (Away.mk (projSpaceGraded K N) (X_mem_projSpaceGraded K N l) 2 (F j)
            (by simpa using hF j)))
    let r_m : Γ(projSpace K N, O) :=
      (projSpace K N).presheaf.map (homOfLE (inf_le_left : O ≤ W m)).op
        (Proj.awayToSection (projSpaceGraded K N) (F m)
          (Away.mk (projSpaceGraded K N) (hF m) 1 (MvPolynomial.X l ^ 2)
            (by simpa using SetLike.pow_mem_graded 2 (X_mem_projSpaceGraded K N l))))
    have htm_inv : t_j m * r_m = 1 := by
      apply Subtype.ext; funext x; apply HomogeneousLocalization.val_injective
      change ((Proj.awayToSection _ (MvPolynomial.X l) _).1 ⟨x.1, x.2.2⟩ *
        (Proj.awayToSection _ (F m) _).1 ⟨x.1, x.2.1⟩).val = HomogeneousLocalization.val 1
      rw [HomogeneousLocalization.val_mul, HomogeneousLocalization.val_one, ← Localization.mk_one]
      let Xl : MvPolynomial (Fin (N + 1)) K := MvPolynomial.X l
      change Localization.mk (F m) ⟨Xl ^ 2, _⟩ *
          Localization.mk (Xl ^ 2) ⟨F m ^ 1, _⟩ =
        Localization.mk 1 1
      rw [Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
      exact ⟨1, by
        simp only [OneMemClass.coe_one, one_mul, mul_one, pow_one, Submonoid.coe_mul]
        ring⟩
    have hst_eq (j : Fin (g + 1)) : s_j j * t_j m = t_j j := by
      apply Subtype.ext; funext x; apply HomogeneousLocalization.val_injective
      change ((Proj.awayToSection _ (F m) _).1 ⟨x.1, x.2.1⟩ *
        (Proj.awayToSection _ (MvPolynomial.X l) _).1 ⟨x.1, x.2.2⟩).val =
        ((Proj.awayToSection _ (MvPolynomial.X l) _).1 ⟨x.1, x.2.2⟩).val
      rw [HomogeneousLocalization.val_mul]
      change Localization.mk (F j) ⟨F m ^ 1, _⟩ *
          Localization.mk (F m) ⟨MvPolynomial.X l ^ 2, _⟩ =
        Localization.mk (F j) ⟨MvPolynomial.X l ^ 2, _⟩
      rw [Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
      exact ⟨1, by simp only [OneMemClass.coe_one, one_mul, pow_one, Submonoid.coe_mul]; ring⟩
    let u_O : Γ(projSpace K N, O)ˣ :=
      { val := t_j m
        inv := r_m
        val_inv := htm_inv
        inv_val := by rw [mul_comm]; exact htm_inv }
    refine ⟨u_O.map (i_X.app O).hom, fun j ↦ ?_⟩
    -- Identify `ψ.appLE` on `projSpaceChartSec` with `(i_X.app O) (s_j j)`.
    have hψ_val : (ψ.appLE (Proj.basicOpen (projSpaceGraded K g) (MvPolynomial.X m)) (U_ml (m, l))
        (hUml_le_ψ m l)).hom (projSpaceChartSec K g m j) = (i_X.app O).hom (s_j j) := by
      let V_m := Proj.basicOpen (projSpaceGraded K g) (MvPolynomial.X m)
      have hfac_U : (U_ml (m, l)).ι ≫ ψ =
          i_X.resLE O (U_ml (m, l)) le_rfl ≫
            (projSpace K N).homOfLE (inf_le_left : O ≤ W m) ≫
            quadricChartMorph F hF m := by
        rw [← homOfLE_comp_quadricProjMorph F hF m, ← Category.assoc, ← Category.assoc]
        rw [← Category.assoc]
        congr 1
        rw [← cancel_mono W_tot.ι, Category.assoc, Category.assoc, Category.assoc,
          Scheme.homOfLE_ι, Scheme.homOfLE_ι, Scheme.Hom.resLE_comp_ι, hi_lift_fac]
      have hres_top : (quadricChartMorph F hF m).appLE V_m ⊤ (by
            rw [quadricChartMorph_preimage_basicOpen]
            exact (W m).ι_preimage_self.ge) ≫
          ((projSpace K N).homOfLE (inf_le_left : O ≤ W m)).appTop ≫
          (i_X.resLE O (U_ml (m, l)) le_rfl).appTop =
          ψ.appLE V_m (U_ml (m, l)) (hUml_le_ψ m l) ≫ (U_ml (m, l)).topIso.inv := by
        have htop_inv : (U_ml (m, l)).topIso.inv =
            (U_ml (m, l)).ι.appLE (U_ml (m, l)) ⊤ (U_ml (m, l)).ι_preimage_self.ge := by
          rw [Scheme.Opens.topIso_inv, Scheme.Opens.ι_appLE]; rfl
        rw [htop_inv, Scheme.Hom.appLE_comp_appLE]
        have h1 : ((projSpace K N).homOfLE (inf_le_left : O ≤ W m)).appTop ≫
            (i_X.resLE O (U_ml (m, l)) le_rfl).appTop =
            (i_X.resLE O (U_ml (m, l)) le_rfl ≫
              (projSpace K N).homOfLE (inf_le_left : O ≤ W m)).appLE ⊤ ⊤
                (Scheme.Hom.preimage_top _).ge := by
          rw [← Scheme.Hom.comp_appTop]
          exact (Scheme.Hom.appLE_eq_app _).symm
        rw [h1, Scheme.Hom.appLE_comp_appLE]
        have heq : ∀ {A B : Scheme.{u}} {f g : A ⟶ B} (_ : f = g) (U' : B.Opens) (V' : A.Opens)
            (ef : V' ≤ f ⁻¹ᵁ U') (eg : V' ≤ g ⁻¹ᵁ U'),
            f.appLE U' V' ef = g.appLE U' V' eg := by
          rintro _ _ _ _ rfl _ _ _ _; rfl
        exact heq hfac_U.symm V_m ⊤ _ _
      have hO_res : (W m).topIso.inv ≫
          ((projSpace K N).homOfLE (inf_le_left : O ≤ W m)).appTop ≫
          (i_X.resLE O (U_ml (m, l)) le_rfl).appTop =
          (projSpace K N).presheaf.map (homOfLE (inf_le_left : O ≤ W m)).op ≫
            i_X.app O ≫ (U_ml (m, l)).topIso.inv := by
        have hstep1 := topIso_inv_comp_homOfLE_appTop (inf_le_left : O ≤ W m)
        have hstep2 : O.topIso.inv ≫ (i_X.resLE O (U_ml (m, l)) le_rfl).appTop =
            i_X.app O ≫ (U_ml (m, l)).topIso.inv := by
          have htop : ∀ {Z : Scheme.{u}} (U' : Z.Opens),
              U'.topIso.inv = U'.ι.appLE U' ⊤ U'.ι_preimage_self.ge := fun U' ↦ by
            rw [Scheme.Opens.topIso_inv, Scheme.Opens.ι_appLE]; rfl
          have h1 : (i_X.resLE O (U_ml (m, l)) le_rfl).appTop =
              (i_X.resLE O (U_ml (m, l)) le_rfl).appLE ⊤ ⊤ (Scheme.Hom.preimage_top _).ge :=
            (Scheme.Hom.appLE_eq_app _).symm
          rw [htop O, htop (U_ml (m, l)), h1, Scheme.Hom.app_eq_appLE,
            Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE]
          have heq : ∀ {A B : Scheme.{u}} {f g : A ⟶ B} (_ : f = g) (U' : B.Opens) (V' : A.Opens)
              (ef : V' ≤ f ⁻¹ᵁ U') (eg : V' ≤ g ⁻¹ᵁ U'),
              f.appLE U' V' ef = g.appLE U' V' eg := by
            rintro _ _ _ _ rfl _ _ _ _; rfl
          exact heq (Scheme.Hom.resLE_comp_ι i_X le_rfl) O ⊤ _ _
        rw [← Category.assoc, hstep1, Category.assoc, hstep2]
      apply (ConcreteCategory.bijective_of_isIso (U_ml (m, l)).topIso.inv).1
      change (ψ.appLE V_m (U_ml (m, l)) (hUml_le_ψ m l) ≫ (U_ml (m, l)).topIso.inv).hom
        (projSpaceChartSec K g m j) =
        (i_X.app O ≫ (U_ml (m, l)).topIso.inv).hom (s_j j)
      rw [← hres_top, CommRingCat.hom_comp, RingHom.comp_apply,
        quadricChartMorph_appLE_projSpaceChartSec]
      have hval2 := ConcreteCategory.congr_hom hO_res
        (Proj.awayToSection (projSpaceGraded K N) (F m)
          (Away.mk (projSpaceGraded K N) (hF m) 1 (F j) (by simpa using hF j)))
      simpa only [CommRingCat.comp_apply, s_j] using hval2
    -- Identify `chartCoordAlgHom i_X l` on `dehomogenize l (F j)` with `(i_X.app O) (t_j j)`.
    have hchart_val : chartCoordAlgHom i_X l (U_ml (m, l)) (hUml_le_l m l)
        (TauCeti.dehomogenize l (F j)) = (i_X.app O).hom (t_j j) := by
      let _ : Algebra K Γ(projSpace K N, W_l) :=
        (((projSpace K N).baseRingToStructurePresheaf K).app (op W_l)).hom.toAlgebra
      have hring_nat :
          toCommRingCatHom
              (chartCoordAlgHom i_X l (U_ml (m, l)) (hUml_le_l m l)).toRingHom =
            toCommRingCatHom
              (chartCoordAlgHom (𝟙 (projSpace K N)) l W_l
                (Scheme.Hom.id_preimage W_l).ge).toRingHom ≫
              (projSpace K N).presheaf.map (homOfLE (inf_le_right : O ≤ W_l)).op ≫
              i_X.app O := by
        apply Spec.map_injective
        rw [Spec.map_comp, Spec.map_comp, ← cancel_epi (hUml_aff (m, l)).isoSpec.hom,
          SpecMap_chartCoordAlgHom i_X l (U_ml (m, l)) (hUml_aff (m, l)) (hUml_le_l m l)]
        have hO_aff : IsAffineOpen O := by
          have heq : O = Proj.basicOpen (projSpaceGraded K N) (F m * MvPolynomial.X l) :=
            (Proj.basicOpen_mul (projSpaceGraded K N) (F m) (MvPolynomial.X l)).symm
          rw [heq]
          exact Proj.isAffineOpen_basicOpen _ _
            (SetLike.mul_mem_graded (hF m) (X_mem_projSpaceGraded K N l)) (by decide)
        have hWl_aff : IsAffineOpen W_l :=
          Proj.isAffineOpen_basicOpen _ _ (X_mem_projSpaceGraded K N l) one_pos
        have h1 : (hUml_aff (m, l)).isoSpec.hom ≫ Spec.map (i_X.app O) =
            (i_X ∣_ O) ≫ hO_aff.isoSpec.hom := by
          rw [(hUml_aff (m, l)).isoSpec_hom, hO_aff.isoSpec_hom]
          exact Scheme.Opens.toSpecΓ_naturality i_X O
        have h2 : hO_aff.isoSpec.hom ≫
            Spec.map ((projSpace K N).presheaf.map (homOfLE (inf_le_right : O ≤ W_l)).op) =
            (projSpace K N).homOfLE (inf_le_right : O ≤ W_l) ≫ hWl_aff.isoSpec.hom := by
          rw [hO_aff.isoSpec_hom, hWl_aff.isoSpec_hom]
          exact Scheme.Opens.toSpecΓ_SpecMap_presheaf_map O W_l inf_le_right
        rw [← Category.assoc, ← Category.assoc, h1, Category.assoc (i_X ∣_ O), h2,
          Category.assoc, Category.assoc,
          SpecMap_chartCoordAlgHom (𝟙 (projSpace K N)) l W_l hWl_aff
            (Scheme.Hom.id_preimage W_l).ge]
        have hres_id : Scheme.Hom.resLE (𝟙 (projSpace K N)) W_l W_l
            (Scheme.Hom.id_preimage W_l).ge = 𝟙 (W_l : Scheme.{u}) := by
          rw [← cancel_mono W_l.ι, Scheme.Hom.resLE_comp_ι, Category.comp_id, Category.id_comp]
        rw [hres_id, Category.id_comp, ← Category.assoc]
        congr 1
        rw [← cancel_mono W_l.ι, Category.assoc, Scheme.homOfLE_ι,
          morphismRestrict_ι, Scheme.Hom.resLE_comp_ι]
      have hval := ConcreteCategory.congr_hom hring_nat (TauCeti.dehomogenize l (F j))
      change chartCoordAlgHom i_X l (U_ml (m, l)) (hUml_le_l m l)
          (TauCeti.dehomogenize l (F j)) =
        (i_X.app O).hom ((projSpace K N).presheaf.map (homOfLE (inf_le_right : O ≤ W_l)).op
          (chartCoordAlgHom (𝟙 (projSpace K N)) l W_l (Scheme.Hom.id_preimage W_l).ge
            (TauCeti.dehomogenize l (F j)))) at hval
      rw [hval, chartCoordAlgHom_id_dehomogenize l (hF j)]
    rw [hψ_val, hchart_val]
    change (i_X.app O).hom (s_j j) * (i_X.app O).hom (t_j m) = (i_X.app O).hom (t_j j)
    rw [← map_mul, hst_eq j]
  -- Deduce `(coordLineIncl K g hg1).ker.comap ψ = j_curve.ker`.
  have hker_curve_eq : (coordLineIncl K g hg1).ker.comap ψ = j_curve.ker := by
    let 𝒰_X : X.OpenCover := X.openCoverOfIsOpenCover U_ml hUml_cov
    refine Scheme.IdealSheafData.ext_of_comap_openCover 𝒰_X fun ⟨m, l⟩ ↦ ?_
    change ((coordLineIncl K g hg1).ker.comap ψ).comap (U_ml (m, l)).ι =
      j_curve.ker.comap (U_ml (m, l)).ι
    rw [Scheme.IdealSheafData.comap_ι_eq_ofIdealTop _ ⟨U_ml (m, l), hUml_aff (m, l)⟩,
      Scheme.IdealSheafData.comap_ι_eq_ofIdealTop _ ⟨U_ml (m, l), hUml_aff (m, l)⟩]
    congr 2
    rw [Scheme.IdealSheafData.ideal_comap_of_le _ ψ
      ⟨Proj.basicOpen (projSpaceGraded K g) (MvPolynomial.X m),
        Proj.isAffineOpen_basicOpen _ _ (X_mem_projSpaceGraded K g m) one_pos⟩
      ⟨U_ml (m, l), hUml_aff (m, l)⟩ (hUml_le_ψ m l),
      ker_coordLineIncl_ideal K g hg m, Ideal.map_span]
    rw [hker_c l ⟨U_ml (m, l), hUml_aff (m, l)⟩ (hUml_le_l m l)]
    let _ : Algebra K Γ(X, U_ml (m, l)) :=
      ((X.baseRingToStructurePresheaf K).app (op (U_ml (m, l)))).hom.toAlgebra
    obtain ⟨u, hu⟩ := hsec_rel m l
    refine le_antisymm ?_ ?_
    · rw [Ideal.span_le]
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      have h1 := hu ⟨i.1 + 1, by omega⟩
      have hF_eq : F ⟨i.1 + 1, by omega⟩ = Q ⟨i.1, by omega⟩ := by
        have hidx : (⟨i.1 + 1, by omega⟩ : Fin (g + 1)) = (⟨i.1, by omega⟩ : Fin g).succ := rfl
        rw [hidx]; rfl
      rw [hF_eq] at h1
      have h2 : (ψ.appLE (Proj.basicOpen (projSpaceGraded K g) (MvPolynomial.X m)) (U_ml (m, l))
          (hUml_le_ψ m l)).hom (projSpaceChartSec K g m ⟨i.1 + 1, by omega⟩) =
          ((u⁻¹ : Γ(X, U_ml (m, l))ˣ) : Γ(X, U_ml (m, l))) *
            chartCoordAlgHom i_X l (U_ml (m, l)) (hUml_le_l m l)
              (TauCeti.dehomogenize l (Q ⟨i.1, by omega⟩)) := by
        rw [← h1, mul_comm _ (u : Γ(X, U_ml (m, l))), ← mul_assoc,
          mul_comm ((u⁻¹ : Γ(X, U_ml (m, l))ˣ) : Γ(X, U_ml (m, l))) (u : Γ(X, U_ml (m, l))),
          Units.mul_inv, one_mul]
      dsimp only
      rw [h2]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
    · rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      have h1 := hu ⟨i.1 + 1, by omega⟩
      have hF_eq : F ⟨i.1 + 1, by omega⟩ = Q ⟨i.1, by omega⟩ := by
        have hidx : (⟨i.1 + 1, by omega⟩ : Fin (g + 1)) = (⟨i.1, by omega⟩ : Fin g).succ := rfl
        rw [hidx]; rfl
      rw [hF_eq] at h1
      dsimp only
      rw [← h1]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨_, ⟨i, rfl⟩, rfl⟩)
  -- Deduce `(coordPointZero K g).ker.comap ψ = j_pt.ker`.
  have hker_pt_eq : (coordPointZero K g).ker.comap ψ = j_pt.ker := by
    let 𝒰_X : X.OpenCover := X.openCoverOfIsOpenCover U_ml hUml_cov
    refine Scheme.IdealSheafData.ext_of_comap_openCover 𝒰_X fun ⟨m, l⟩ ↦ ?_
    change ((coordPointZero K g).ker.comap ψ).comap (U_ml (m, l)).ι =
      j_pt.ker.comap (U_ml (m, l)).ι
    rw [Scheme.IdealSheafData.comap_ι_eq_ofIdealTop _ ⟨U_ml (m, l), hUml_aff (m, l)⟩,
      Scheme.IdealSheafData.comap_ι_eq_ofIdealTop _ ⟨U_ml (m, l), hUml_aff (m, l)⟩]
    congr 2
    rw [Scheme.IdealSheafData.ideal_comap_of_le _ ψ
      ⟨Proj.basicOpen (projSpaceGraded K g) (MvPolynomial.X m),
        Proj.isAffineOpen_basicOpen _ _ (X_mem_projSpaceGraded K g m) one_pos⟩
      ⟨U_ml (m, l), hUml_aff (m, l)⟩ (hUml_le_ψ m l),
      ker_coordPointZero_ideal g m, Ideal.map_span]
    rw [hker_p l ⟨U_ml (m, l), hUml_aff (m, l)⟩ (hUml_le_l m l)]
    let _ : Algebra K Γ(X, U_ml (m, l)) :=
      ((X.baseRingToStructurePresheaf K).app (op (U_ml (m, l)))).hom.toAlgebra
    obtain ⟨u, hu⟩ := hsec_rel m l
    refine le_antisymm ?_ ?_
    · rw [Ideal.span_le]
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      have h1 := hu i.succ
      have hF_eq : F i.succ = Q i := rfl
      rw [hF_eq] at h1
      have h2 : (ψ.appLE (Proj.basicOpen (projSpaceGraded K g) (MvPolynomial.X m)) (U_ml (m, l))
          (hUml_le_ψ m l)).hom (projSpaceChartSec K g m i.succ) =
          ((u⁻¹ : Γ(X, U_ml (m, l))ˣ) : Γ(X, U_ml (m, l))) *
            chartCoordAlgHom i_X l (U_ml (m, l)) (hUml_le_l m l)
              (TauCeti.dehomogenize l (Q i)) := by
        rw [← h1, mul_comm _ (u : Γ(X, U_ml (m, l))), ← mul_assoc,
          mul_comm ((u⁻¹ : Γ(X, U_ml (m, l))ˣ) : Γ(X, U_ml (m, l))) (u : Γ(X, U_ml (m, l))),
          Units.mul_inv, one_mul]
      dsimp only
      rw [h2]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
    · rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      have h1 := hu i.succ
      have hF_eq : F i.succ = Q i := rfl
      rw [hF_eq] at h1
      dsimp only
      rw [← h1]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨_, ⟨i, rfl⟩, rfl⟩)
  -- Build the pullback squares via `IsClosedImmersion.lift` and `isPullback_of_isClosedImmersion`.
  have hle_curve : (coordLineIncl K g hg1).ker ≤ (j_curve ≫ ψ).ker := by
    have hmap : j_curve.ker.map ψ = (j_curve ≫ ψ).ker := by
      dsimp only [Scheme.IdealSheafData.map]
      rw [← Scheme.Hom.ker_comp_of_isIso j_curve.toImage (j_curve.ker.subschemeι ≫ ψ),
        ← Category.assoc, Scheme.Hom.toImage_imageι]
    rw [← hmap, Scheme.IdealSheafData.le_map_iff_comap_le]
    exact hker_curve_eq.le
  let π_curve : Y_curve ⟶ projectiveLine K :=
    IsClosedImmersion.lift (coordLineIncl K g hg1) (j_curve ≫ ψ) hle_curve
  have hpb_curve : IsPullback j_curve π_curve ψ (coordLineIncl K g hg1) :=
    isPullback_of_isClosedImmersion j_curve (coordLineIncl K g hg1) π_curve ψ
      (IsClosedImmersion.lift_fac _ _ _).symm hker_curve_eq
  have : IsClosedImmersion (coordPointZero K g) :=
    isClosedImmersion_of_comp_eq_id (projSpace K g ↘ Spec (.of K)) (coordPointZero K g)
      (coordPointZero_over K g)
  have hle_pt : (coordPointZero K g).ker ≤ (j_pt ≫ ψ).ker := by
    have hmap : j_pt.ker.map ψ = (j_pt ≫ ψ).ker := by
      dsimp only [Scheme.IdealSheafData.map]
      rw [← Scheme.Hom.ker_comp_of_isIso j_pt.toImage (j_pt.ker.subschemeι ≫ ψ),
        ← Category.assoc, Scheme.Hom.toImage_imageι]
    rw [← hmap, Scheme.IdealSheafData.le_map_iff_comap_le]
    exact hker_pt_eq.le
  let π_pt : Y_pt ⟶ Spec (.of K) :=
    IsClosedImmersion.lift (coordPointZero K g) (j_pt ≫ ψ) hle_pt
  have hπ_pt_eq : π_pt = Y_pt ↘ Spec (.of K) := by
    have h1 := congrArg (· ≫ (projSpace K g ↘ Spec (.of K)))
      (IsClosedImmersion.lift_fac (coordPointZero K g) (j_pt ≫ ψ) hle_pt)
    simpa only [Category.assoc, coordPointZero_over, Category.comp_id, comp_over] using h1
  have hpb_pt : IsPullback j_pt (Y_pt ↘ Spec (.of K)) ψ (coordPointZero K g) := by
    rw [← hπ_pt_eq]
    exact isPullback_of_isClosedImmersion j_pt (coordPointZero K g) π_pt ψ
      (IsClosedImmersion.lift_fac _ _ _).symm hker_pt_eq
  -- Prove `(ψ ⁻¹ᵁ D₊(X_g)).1.Nonempty` by showing `Y_curve` has a non-closed point, which cannot
  -- lie in `Y_pt` (whose points are all closed since `SmoothOfRelativeDimension 0`).
  have hnonempty_Dg :
      (ψ ⁻¹ᵁ Proj.basicOpen (projSpaceGraded K g) (MvPolynomial.X (Fin.last g))).1.Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    -- Find a non-closed point `z ∈ Y_curve` specializing to `y₀ := x_c (closedPoint K)`.
    let y₀ : Y_curve := x_c (IsLocalRing.closedPoint K)
    have hxc_over : x_c ≫ (Y_curve ↘ Spec (.of K)) = 𝟙 (Spec (.of K)) := by
      rw [← comp_over j_curve (Spec (.of K)), ← Category.assoc, hxc_j, hx₀_over]
    have hxc_cl : IsClosedImmersion x_c :=
      isClosedImmersion_of_comp_eq_id (Y_curve ↘ Spec (.of K)) x_c hxc_over
    have hy₀_cl : IsClosed ({y₀} : Set Y_curve) := by
      have hrange : ({y₀} : Set Y_curve) = Set.range x_c := by
        ext u; simp only [Set.mem_singleton_iff, Set.mem_range]
        exact ⟨fun h ↦ ⟨IsLocalRing.closedPoint K, h.symm⟩,
          fun ⟨t, ht⟩ ↦ ht ▸ congrArg x_c (Subsingleton.elim t _)⟩
      rw [hrange]
      exact hxc_cl.isClosedEmbedding.isClosed_range
    have hYc_sm : Smooth (Y_curve ↘ Spec (.of K)) := SmoothOfRelativeDimension.smooth 1 _
    have hdim_y₀ : ringKrullDim (Y_curve.presheaf.stalk y₀) = 1 :=
      ((TauCeti.AlgebraicGeometry.smoothOfRelativeDimension_iff_ringKrullDim_stalk_eq
        (Y_curve ↘ Spec (.of K)) 1).mp hYc_sm1).2 y₀ hy₀_cl
    obtain ⟨_, ⟨U₀, hU₀, rfl⟩, hy₀U, -⟩ :=
      Y_curve.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ y₀) isOpen_univ
    let U : Y_curve.Opens := U₀
    have hUaff : IsAffineOpen U := hU₀
    let p₀ : PrimeSpectrum Γ(Y_curve, U) := hUaff.primeIdealOf ⟨y₀, hy₀U⟩
    have hheight1 : p₀.asIdeal.height = 1 := by
      have hU_iso : IsIso (U.ι.stalkMap ⟨y₀, hy₀U⟩) :=
        ((IsOpenImmersion.iff_isIso_stalkMap (f := U.ι)).mp inferInstance).2 ⟨y₀, hy₀U⟩
      have hSpec_iso : IsIso (hUaff.isoSpec.hom.stalkMap ⟨y₀, hy₀U⟩) :=
        ((IsOpenImmersion.iff_isIso_stalkMap (f := hUaff.isoSpec.hom)).mp inferInstance).2
          ⟨y₀, hy₀U⟩
      let eStalk : Y_curve.presheaf.stalk y₀ ≅ CommRingCat.of (Localization.AtPrime p₀.asIdeal) :=
        (@asIso _ _ _ _ (U.ι.stalkMap ⟨y₀, hy₀U⟩) hU_iso) ≪≫
          (@asIso _ _ _ _ (hUaff.isoSpec.hom.stalkMap ⟨y₀, hy₀U⟩) hSpec_iso).symm ≪≫
          (StructureSheaf.stalkIso Γ(Y_curve, U) p₀).symm.toRingEquiv.toCommRingCatIso
      have hco : ringKrullDim (Y_curve.presheaf.stalk y₀) = (p₀.asIdeal.height : WithBot ℕ∞) :=
        (ringKrullDim_eq_of_ringEquiv eStalk.commRingCatIsoToRingEquiv).trans
          (IsLocalization.AtPrime.ringKrullDim_eq_height p₀.asIdeal
            (Localization.AtPrime p₀.asIdeal))
      rw [hco] at hdim_y₀
      exact WithBot.coe_injective (by simpa using hdim_y₀)
    have hmin_ne : ¬ p₀.asIdeal ∈ minimalPrimes Γ(Y_curve, U) := by
      intro hmin
      have h0 : p₀.asIdeal.height = 0 := Ideal.height_eq_zero_iff.mpr hmin
      rw [hheight1] at h0
      exact one_ne_zero h0
    obtain ⟨q, hq_prime, hq_lt⟩ : ∃ q : Ideal Γ(Y_curve, U), q.IsPrime ∧ q < p₀.asIdeal := by
      by_contra hall
      push Not at hall
      refine hmin_ne ⟨⟨p₀.isPrime, bot_le⟩, fun q hq hqp ↦ ?_⟩
      by_contra hnot
      exact hall q hq.1 (lt_of_le_of_ne hqp fun heq ↦ hnot heq.ge)
    let z : Y_curve := hUaff.fromSpec ⟨q, hq_prime⟩
    have hzU : z ∈ U := by
      rw [← SetLike.mem_coe, ← hUaff.range_fromSpec]
      exact ⟨⟨q, hq_prime⟩, rfl⟩
    have hz_ne : z ≠ y₀ := by
      intro heq
      have h1 : hUaff.isoSpec.hom ⟨z, hzU⟩ = ⟨q, hq_prime⟩ := by
        have ha : (hUaff.isoSpec.inv ≫ hUaff.isoSpec.hom) ⟨q, hq_prime⟩ = ⟨q, hq_prime⟩ := by
          rw [Iso.inv_hom_id]; rfl
        have hb : U.ι (hUaff.isoSpec.inv ⟨q, hq_prime⟩) = z := by
          change (hUaff.isoSpec.inv ≫ U.ι) ⟨q, hq_prime⟩ = hUaff.fromSpec ⟨q, hq_prime⟩
          rw [hUaff.isoSpec_inv_ι]
        have hc : hUaff.isoSpec.inv ⟨q, hq_prime⟩ = ⟨z, hzU⟩ := Subtype.ext hb
        rw [← hc]; exact ha
      have h2 : (⟨q, hq_prime⟩ : PrimeSpectrum Γ(Y_curve, U)) = p₀ := by
        rw [← h1]
        congr 1
        exact Subtype.ext heq
      exact hq_lt.ne (congrArg PrimeSpectrum.asIdeal h2)
    have hz_spec : Specializes z y₀ := by
      have hspec_Spec : Specializes (⟨q, hq_prime⟩ : PrimeSpectrum Γ(Y_curve, U)) p₀ :=
        (PrimeSpectrum.le_iff_specializes ⟨q, hq_prime⟩ p₀).mp hq_lt.le
      have hmap := hspec_Spec.map hUaff.fromSpec.continuous
      have hp0_from : hUaff.fromSpec p₀ = y₀ := by
        change (hUaff.isoSpec.hom ≫ hUaff.fromSpec) ⟨y₀, hy₀U⟩ = y₀
        rw [hUaff.isoSpec_hom_fromSpec]; rfl
      rwa [hp0_from] at hmap
    -- `π_curve z` cannot lie in `D₊(coord K 0)` (else `ψ (j_curve z) ∈ D₊(X_g)`, contradicting
    -- `hempty`), so `π_curve z ∈ range infinitySection`, hence `j_curve z ∈ Set.range j_pt`.
    have hnot_chart0 : π_curve z ∉ Set.range (projectiveLine.polynomialChartι K 0) := by
      intro hmem
      rw [← Scheme.Hom.coe_opensRange, projectiveLine.opensRange_polynomialChartι] at hmem
      have hXg : coordLineGradedHom K g (MvPolynomial.X (Fin.last g)) =
          projectiveLine.coord K 0 := by
        have h0_ne : (Fin.last g : Fin (g + 1)) ≠ 0 := by
          intro h; have hv := congrArg Fin.val h; simp at hv; omega
        simp [h0_ne]
      have hmem_Xg : coordLineIncl K g hg1 (π_curve z) ∈
          Proj.basicOpen (projSpaceGraded K g) (MvPolynomial.X (Fin.last g)) := by
        change π_curve z ∈ coordLineIncl K g hg1 ⁻¹ᵁ
          Proj.basicOpen (projSpaceGraded K g) (MvPolynomial.X (Fin.last g))
        rw [coordLineIncl_preimage_basicOpen, hXg]
        exact hmem
      have hmem_ψ : j_curve z ∈
          ψ ⁻¹ᵁ Proj.basicOpen (projSpaceGraded K g) (MvPolynomial.X (Fin.last g)) := by
        change ψ (j_curve z) ∈ Proj.basicOpen (projSpaceGraded K g) (MvPolynomial.X (Fin.last g))
        rw [← Scheme.Hom.comp_apply, hpb_curve.w, Scheme.Hom.comp_apply]
        exact hmem_Xg
      have : j_curve z ∈ (∅ : Set X) := hempty ▸ hmem_ψ
      exact this
    obtain ⟨t_inf, ht_inf⟩ : π_curve z ∈ Set.range (projectiveLine.infinitySection K) := by
      rw [projectiveLine.range_infinitySection]
      exact hnot_chart0
    have hψ_pt : ψ (j_curve z) = coordPointZero K g (IsLocalRing.closedPoint K) := by
      rw [← Scheme.Hom.comp_apply, hpb_curve.w, Scheme.Hom.comp_apply, ← ht_inf,
        ← Scheme.Hom.comp_apply, infinitySection_comp_coordLineIncl K g hg1]
      exact congrArg (coordPointZero K g) (Subsingleton.elim _ _)
    have hmem_pt : j_curve z ∈ Set.range j_pt := by
      have hsup : j_curve z ∈ (((coordPointZero K g).ker.comap ψ).support : Set X) := by
        rw [Scheme.IdealSheafData.support_comap]
        change ψ (j_curve z) ∈ ((coordPointZero K g).ker.support : Set (projSpace K g))
        rw [hψ_pt, Scheme.Hom.support_ker,
          (IsClosedImmersion.isClosedEmbedding _).isClosed_range.closure_eq]
        exact ⟨IsLocalRing.closedPoint K, rfl⟩
      rw [hker_pt_eq, Scheme.Hom.support_ker,
        (IsClosedImmersion.isClosedEmbedding _).isClosed_range.closure_eq] at hsup
      exact hsup
    obtain ⟨w, hw⟩ := hmem_pt
    have hw_cl : IsClosed ({w} : Set Y_pt) :=
      isClosed_singleton_of_smoothOfRelativeDimension_zero (K := K) w
    have hjz_cl : IsClosed ({j_curve z} : Set X) := by
      rw [← hw, ← Set.image_singleton]
      exact hjp_cl.isClosedEmbedding.isClosedMap _ hw_cl
    have hz_cl : IsClosed ({z} : Set Y_curve) := by
      have hpre_z : ({z} : Set Y_curve) = j_curve ⁻¹' ({j_curve z} : Set X) := by
        ext u
        simp only [Set.mem_singleton_iff, Set.mem_preimage]
        exact ⟨fun h ↦ h ▸ rfl, fun h ↦ hjc_cl.isClosedEmbedding.injective h⟩
      rw [hpre_z]
      exact hjz_cl.preimage j_curve.continuous
    exact hz_ne (hz_spec.mem_closed hz_cl rfl).symm
  exact ⟨ψ, hψ_over, hψ_fin, Y_curve, hYc_over, j_curve, π_curve, x_c,
    Y_pt, hYp_over, j_pt, x_p, hx₀_ψ, hnonempty_Dg,
    hjc_cl, hjc_over, hYc_sm1, hjc_sm, hxc_j, hpb_curve,
    hjp_cl, hjp_over, hYp_sm0, hYp_fin, hxp_j, hpb_pt⟩

end MainProjection

end TauCeti.AlgebraicGeometry.AbelianVariety

end
