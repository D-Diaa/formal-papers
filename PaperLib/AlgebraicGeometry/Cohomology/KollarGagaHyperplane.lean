module

public import PaperLib.AlgebraicGeometry.Cohomology.KollarAnalyticMap
public import PaperLib.AlgebraicGeometry.Cohomology.KollarTwistingMap

import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Cokernels
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.QuasiSeparated
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ClosedImmersion
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Functor
import TauCeti.Geometry.Manifold.Complex.StructureSheaf.SmoothComparison

/-!
# Algebraic and Analytic Coordinate Hyperplanes for Serre GAGA

This module builds the hyperplane infrastructure on projective space needed for the induction step
of Serre GAGA:

1. Abstract multiplication-by-a-homogeneous-element morphisms on `Proj.twistingSheaf`.
2. The algebraic coordinate hyperplane `projHyperplane K n : ℙⁿ_K ↪ ℙⁿ⁺¹_K` cut out by `X₀ = 0`,
   its chart compatibility `projChart_comp_projHyperplane`, and its closed-embedding property.
3. The analytic coordinate hyperplane `cpnHyperplane n : ℂℙⁿ ↪ ℂℙⁿ⁺¹` cut out by `Z₀ = 0`, and
   the commuting comparison square `hyperplaneSquare n`.
4. The algebraic hyperplane short exact sequence
   `0 → 𝒪(m - 1) → 𝒪(m) → j_* 𝒪_{ℙⁿ}(m) → 0` (`shortExact_hyperplaneShortComplex`), together with
   coordinate multiplication `mulCoord`, chart generators `twistingChartGen`, and the evaluation
   formula `cpnComparison_coordZeroRatio_apply` for the affine coordinate `X₀ / X_{l+1}`.
-/

public section

open CategoryTheory Limits TopologicalSpace Topology Opposite HomogeneousLocalization
open TauCeti.AlgebraicGeometry.Scheme.Modules
open scoped ContDiff Manifold

attribute [local instance] MvPolynomial.gradedAlgebra

namespace AlgebraicGeometry.Kollar

/-- The zero homogeneous ideal `⊥` in `R[X₀, …, Xₙ]`, parameterized by `[CommRing R]` so its
`CommSemiring` instance matches `projectiveSpace R n`. -/
noncomputable abbrev botHomIdeal (R : Type) [CommRing R] (n : ℕ) :=
  (⊥ : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R))

/-! ### 1. Abstract graded-ring twisting-sheaf multiplication and restriction maps -/

section AbstractGraded

variable {A B σ τ : Type} [CommRing A] [CommRing B]
  [SetLike σ A] [AddSubgroupClass σ A] [SetLike τ B] [AddSubgroupClass τ B]
  (𝒜 : ℕ → σ) [GradedRing 𝒜] (ℬ : ℕ → τ) [GradedRing ℬ]

private lemma twisting_comp_app_apply {m₁ m₂ m₃ : ℤ}
    (φ : Proj.twistingSheaf 𝒜 m₁ ⟶ Proj.twistingSheaf 𝒜 m₂)
    (ψ : Proj.twistingSheaf 𝒜 m₂ ⟶ Proj.twistingSheaf 𝒜 m₃)
    (U : (Proj 𝒜).Opens) (t : Γ(Proj.twistingSheaf 𝒜 m₁, U)) (x : U) :
    ((φ ≫ ψ).app U t).1 x = (ψ.app U (φ.app U t)).1 x := by
  rw [Scheme.Modules.Hom.comp_app]; rfl

private lemma eqToHom_twisting_app_apply {m₁ m₂ : ℤ} (h : m₁ = m₂)
    (U : (Proj 𝒜).Opens) (t : Γ(Proj.twistingSheaf 𝒜 m₁, U)) (x : U) :
    ((eqToHom (congrArg (Proj.twistingSheaf 𝒜) h)).app U t).1 x = t.1 x := by
  subst h; rfl

/-- Multiplication by a degree-`1` homogeneous element `r ∈ 𝒜 1` as a morphism
`Proj.twistingSheaf 𝒜 (m - 1) ⟶ Proj.twistingSheaf 𝒜 m`. -/
private noncomputable def mulOneTwistingHom (m : ℤ) (r : 𝒜 1) :
    (Proj.twistingSheaf 𝒜 (m - 1) : (Proj 𝒜).Modules) ⟶ Proj.twistingSheaf 𝒜 m :=
  let s : Γ(Proj.twistingSheaf 𝒜 (1 : ℤ), ⊤) := Proj.toTwistingSheaf 𝒜 rfl ⊤ r
  let φ : Proj.twistingSheaf 𝒜 (m - 1) ⟶ Proj.twistingSheaf 𝒜 (1 + (m - 1)) :=
    ⟨{ app := fun U ↦ ModuleCat.ofHom
          (X := (Proj.twistingSheaf 𝒜 (m - 1)).val.obj U)
          (Y := (Proj.twistingSheaf 𝒜 (1 + (m - 1))).val.obj U)
          (Proj.twistingSheaf.mul 𝒜 U.unop 1 (m - 1)
            ((Proj.twistingSheaf 𝒜 1).presheaf.map (homOfLE le_top).op s)),
       naturality := fun _ ↦ rfl }⟩
  φ ≫ eqToHom (congrArg (Proj.twistingSheaf 𝒜) (by omega))

private lemma mulOneTwistingHom_app_apply (m : ℤ) (r : 𝒜 1)
    (U : (Proj 𝒜).Opens) (t : Γ(Proj.twistingSheaf 𝒜 (m - 1), U)) (x : U) :
    ((mulOneTwistingHom 𝒜 m r).app U t).1 x = Localization.mk r.1 1 * t.1 x := by
  refine (twisting_comp_app_apply 𝒜 _ _ U t x).trans ?_
  refine (eqToHom_twisting_app_apply 𝒜 (show (1 : ℤ) + (m - 1) = m by omega) U _ x).trans ?_
  change (Proj.twistingSheaf.mul 𝒜 U 1 (m - 1) _ t).1 x = _
  rw [Proj.twistingSheaf.mul_apply, Proj.res_toTwistingSheaf, Proj.toTwistingSheaf_apply_apply]

private lemma mulOneTwistingHom_comp_map (f : 𝒜 →+*ᵍ ℬ)
    (hf : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map f)
    (m : ℤ) (r : 𝒜 1) (hr : f r.1 = 0) :
    mulOneTwistingHom 𝒜 m r ≫ Proj.twistingSheafMap f hf m = 0 := by
  refine Scheme.Modules.hom_ext _ _ fun U ↦ AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun t ↦ ?_
  refine Proj.twistingSheaf.ext fun y ↦ ?_
  obtain ⟨y, hy⟩ := y
  let y' : Proj.map f hf ⁻¹ᵁ U := ⟨y, hy⟩
  rw [Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.zero_app]
  change ((Proj.twistingSheafMap f hf m).app U ((mulOneTwistingHom 𝒜 m r).app U t)).1 y' = 0
  rw [Proj.twistingSheafMap_app]
  refine (Proj.twistingSheaf.comap_apply f hf Set.Subset.rfl _ y').trans ?_
  rw [mulOneTwistingHom_app_apply, map_mul]
  have h0 : ProjectiveSpectrum.TwistingSheaf.localizationsMap f hf y
      (Localization.mk r.1 1) = 0 := by
    refine (ProjectiveSpectrum.TwistingSheaf.localizationsMap_mk f hf y r.1 1).trans ?_
    rw [hr, Localization.mk_zero]
  exact (congrArg (· * _) h0).trans (zero_mul _)

private lemma mulOneTwistingHom_app_chartGen_self (m : ℤ) (r : 𝒜 1)
    (W : (Proj 𝒜).Opens) (hW : W ≤ Proj.basicOpen 𝒜 r.1) :
    (mulOneTwistingHom 𝒜 m r).app W
      (Proj.twistingSheaf.chartGenerator (m - 1) r.1 r.2 W hW) =
      Proj.twistingSheaf.chartGenerator m r.1 r.2 W hW := by
  refine Proj.twistingSheaf.ext fun x ↦ ?_
  obtain ⟨x, hx⟩ := x
  let x' : W := ⟨x, hx⟩
  change ((mulOneTwistingHom 𝒜 m r).app W
      (Proj.twistingSheaf.chartGenerator (m - 1) r.1 r.2 W hW)).1 x' =
    (Proj.twistingSheaf.chartGenerator m r.1 r.2 W hW).1 x'
  rw [mulOneTwistingHom_app_apply, Proj.twistingSheaf.chartGenerator_apply,
    Proj.twistingSheaf.chartGenerator_apply, Localization.mk_mul]
  apply Localization.mk_eq_mk_iff.mpr; apply Localization.r_of_eq
  change r.1 ^ (-m).toNat * (r.1 * r.1 ^ (m - 1).toNat) =
    (1 * r.1 ^ (-(m - 1)).toNat) * r.1 ^ m.toNat
  rw [one_mul, ← pow_succ', ← pow_add, ← pow_add]; congr 1; omega

private lemma mulOneTwistingHom_app_chartGen_other (m : ℤ) (r s : 𝒜 1) :
    (mulOneTwistingHom 𝒜 m r).app (Proj.basicOpen 𝒜 s.1)
      (Proj.twistingSheaf.chartGenerator (m - 1) s.1 s.2 (Proj.basicOpen 𝒜 s.1) le_rfl) =
      Proj.awayToSection 𝒜 s.1 (Away.mk 𝒜 s.2 1 r.1 (by simp [r.2])) •
        Proj.twistingSheaf.chartGenerator m s.1 s.2 (Proj.basicOpen 𝒜 s.1) le_rfl := by
  refine Proj.twistingSheaf.ext fun x ↦ ?_
  obtain ⟨x, hx⟩ := x
  let x' : Proj.basicOpen 𝒜 s.1 := ⟨x, hx⟩
  change ((mulOneTwistingHom 𝒜 m r).app (Proj.basicOpen 𝒜 s.1)
      (Proj.twistingSheaf.chartGenerator (m - 1) s.1 s.2 (Proj.basicOpen 𝒜 s.1) le_rfl)).1 x' =
    (Proj.awayToSection 𝒜 s.1 (Away.mk 𝒜 s.2 1 r.1 (by simp [r.2])) •
      Proj.twistingSheaf.chartGenerator m s.1 s.2 (Proj.basicOpen 𝒜 s.1) le_rfl).1 x'
  rw [mulOneTwistingHom_app_apply, Proj.twistingSheaf.smul_apply,
    Proj.val_awayToSection_mk_apply, Proj.twistingSheaf.chartGenerator_apply,
    Proj.twistingSheaf.chartGenerator_apply, Localization.mk_mul, Localization.mk_mul]
  apply Localization.mk_eq_mk_iff.mpr; apply Localization.r_of_eq
  change (s.1 ^ 1 * s.1 ^ (-m).toNat) * (r.1 * s.1 ^ (m - 1).toNat) =
    (1 * s.1 ^ (-(m - 1)).toNat) * (r.1 * s.1 ^ m.toNat)
  have h1 : s.1 ^ 1 * s.1 ^ (-m).toNat * (r.1 * s.1 ^ (m - 1).toNat) =
      r.1 * s.1 ^ (1 + (-m).toNat + (m - 1).toNat) := by rw [pow_add, pow_add]; ring
  have h2 : 1 * s.1 ^ (-(m - 1)).toNat * (r.1 * s.1 ^ m.toNat) =
      r.1 * s.1 ^ ((-(m - 1)).toNat + m.toNat) := by rw [one_mul, pow_add]; ring
  rw [h1, h2]; congr 2; omega

private lemma mulOneTwistingHom_app_chartSections_self (m : ℤ) (r : 𝒜 1)
    (W : (Proj 𝒜).Opens) (hW : W ≤ Proj.basicOpen 𝒜 r.1) (a : Γ(Proj 𝒜, W)) :
    (mulOneTwistingHom 𝒜 m r).app W
      (Proj.twistingSheaf.chartSectionsLinearEquiv (m - 1) r.1 r.2 W hW a) =
      Proj.twistingSheaf.chartSectionsLinearEquiv m r.1 r.2 W hW a := by
  have h1 := Proj.twistingSheaf.chartSectionsLinearEquiv_apply (m - 1) r.1 r.2 W hW a
  have h2 := Proj.twistingSheaf.chartSectionsLinearEquiv_apply m r.1 r.2 W hW a
  exact (congrArg ((mulOneTwistingHom 𝒜 m r).app W) h1).trans
    (((mulOneTwistingHom 𝒜 m r).app_smul a _).trans
      ((congrArg (a • ·) (mulOneTwistingHom_app_chartGen_self 𝒜 m r W hW)).trans h2.symm))

private lemma mulOneTwistingHom_app_chartSections_other (m : ℤ) (r s : 𝒜 1)
    (a : Γ(Proj 𝒜, Proj.basicOpen 𝒜 s.1)) :
    (mulOneTwistingHom 𝒜 m r).app (Proj.basicOpen 𝒜 s.1)
      (Proj.twistingSheaf.chartSectionsLinearEquiv (m - 1) s.1 s.2
        (Proj.basicOpen 𝒜 s.1) le_rfl a) =
      Proj.twistingSheaf.chartSectionsLinearEquiv m s.1 s.2 (Proj.basicOpen 𝒜 s.1) le_rfl
        (a * Proj.awayToSection 𝒜 s.1
          (Away.mk 𝒜 s.2 1 r.1 (by rw [one_smul]; exact r.2))) := by
  have h1 := Proj.twistingSheaf.chartSectionsLinearEquiv_apply (m - 1) s.1 s.2
    (Proj.basicOpen 𝒜 s.1) le_rfl a
  have h2 := Proj.twistingSheaf.chartSectionsLinearEquiv_apply m s.1 s.2
    (Proj.basicOpen 𝒜 s.1) le_rfl
    (a * Proj.awayToSection 𝒜 s.1 (Away.mk 𝒜 s.2 1 r.1 (by rw [one_smul]; exact r.2)))
  refine (congrArg ((mulOneTwistingHom 𝒜 m r).app (Proj.basicOpen 𝒜 s.1)) h1).trans
    (((mulOneTwistingHom 𝒜 m r).app_smul a _).trans ?_)
  rw [mulOneTwistingHom_app_chartGen_other 𝒜 m r s, ← mul_smul]
  exact h2.symm

private lemma bijective_mulOneTwistingHom_app_of_le (m : ℤ) (r : 𝒜 1)
    (W : (Proj 𝒜).Opens) (hW : W ≤ Proj.basicOpen 𝒜 r.1) :
    Function.Bijective ((mulOneTwistingHom 𝒜 m r).app W) := by
  let e1 := Proj.twistingSheaf.chartSectionsLinearEquiv (m - 1) r.1 r.2 W hW
  let e2 := Proj.twistingSheaf.chartSectionsLinearEquiv m r.1 r.2 W hW
  have hcomp : ⇑((mulOneTwistingHom 𝒜 m r).app W) ∘ ⇑e1 = ⇑e2 :=
    funext fun a ↦ mulOneTwistingHom_app_chartSections_self 𝒜 m r W hW a
  exact (Function.Bijective.of_comp_iff _ e1.bijective).mp (hcomp ▸ e2.bijective)

private lemma mono_mulOneTwistingHom_of_cover {ι : Type} (m : ℤ) (r : 𝒜 1)
    (c : ι → 𝒜 1) (hcov : ⨆ k, Proj.basicOpen 𝒜 (c k).1 = ⊤)
    (hinj : ∀ k, (c k).1 = r.1 ∨
      Function.Injective (· * Proj.awayToSection 𝒜 (c k).1
        (Away.mk 𝒜 (c k).2 1 r.1 (by rw [one_smul]; exact r.2)))) :
    Mono (mulOneTwistingHom 𝒜 m r) := by
  have : (Proj.twistingSheaf 𝒜 (m - 1)).IsQuasicoherent :=
    Proj.isQuasicoherent_twistingSheaf 𝒜 (m - 1)
  have : (Proj.twistingSheaf 𝒜 m).IsQuasicoherent := Proj.isQuasicoherent_twistingSheaf 𝒜 m
  let U : ι → (Proj 𝒜).Opens := fun k ↦ Proj.basicOpen 𝒜 (c k).1
  have haff : ∀ k, IsAffineOpen (U k) := fun k ↦
    Proj.isAffineOpen_basicOpen 𝒜 (c k).1 (c k).2 one_pos
  refine mono_of_injective_on_affine_cover (mulOneTwistingHom 𝒜 m r) U haff hcov fun k ↦ ?_
  rcases hinj k with heq | hreg
  · have hle : U k ≤ Proj.basicOpen 𝒜 r.1 := le_of_eq (congrArg (Proj.basicOpen 𝒜) heq)
    exact (bijective_mulOneTwistingHom_app_of_le 𝒜 m r (U k) hle).1
  · let e1 := Proj.twistingSheaf.chartSectionsLinearEquiv (m - 1) (c k).1 (c k).2 (U k) le_rfl
    let e2 := Proj.twistingSheaf.chartSectionsLinearEquiv m (c k).1 (c k).2 (U k) le_rfl
    intro x y hxy
    apply e1.symm.injective
    have hx := (e1.apply_symm_apply x).symm
    have hy := (e1.apply_symm_apply y).symm
    rw [hx, hy, mulOneTwistingHom_app_chartSections_other,
      mulOneTwistingHom_app_chartSections_other] at hxy
    exact hreg (e2.injective hxy)

private lemma awayToSection_comp_awayι_appLE {f : A} (hf : f ∈ 𝒜 1)
    (e : ⊤ ≤ Proj.awayι 𝒜 f hf Nat.one_pos ⁻¹ᵁ Proj.basicOpen 𝒜 f) :
    Proj.awayToSection 𝒜 f ≫ (Proj.awayι 𝒜 f hf Nat.one_pos).appLE (Proj.basicOpen 𝒜 f) ⊤ e =
      (Scheme.ΓSpecIso (.of (Away 𝒜 f))).inv := by
  have := (Proj.basicOpenIsoAway 𝒜 f hf Nat.one_pos).isIso_hom
  rw [Proj.basicOpenIsoAway_hom] at this
  rw [← IsIso.eq_inv_comp, Iso.eq_comp_inv]
  refine IsIso.eq_inv_of_inv_hom_id ?_
  rw [← cancel_mono (Proj.basicOpen 𝒜 f).topIso.inv]
  simp only [Category.assoc, Category.id_comp]
  rw [← Proj.basicOpenToSpec_app_top, ← Proj.basicOpenIsoSpec_hom 𝒜 f hf Nat.one_pos,
    Scheme.Hom.app_eq_appLE]
  refine (Scheme.Hom.appLE_comp_appLE _ (Proj.awayι 𝒜 f hf Nat.one_pos)
    _ ⊤ _ e le_rfl).trans ?_
  simp only [Proj.awayι, Iso.hom_inv_id_assoc]
  rfl

private lemma specMap_comp_awayι_appLE_awayToSection {R : Type} [CommRing R]
    {f : A} (hf : f ∈ 𝒜 1) (e : Away 𝒜 f →+* R)
    {g : Spec (.of R) ⟶ Proj 𝒜}
    (hg : g = Spec.map (CommRingCat.ofHom e) ≫ Proj.awayι 𝒜 f hf Nat.one_pos)
    (hpre : g ⁻¹ᵁ Proj.basicOpen 𝒜 f = ⊤) (a : Away 𝒜 f) :
    (Spec (.of R)).presheaf.map (homOfLE (le_of_eq hpre.symm)).op
        (g.app (Proj.basicOpen 𝒜 f) (Proj.awayToSection 𝒜 f a)) =
      (Scheme.ΓSpecIso (.of R)).inv (e a) := by
  subst hg
  have hpreA : ⊤ ≤ Proj.awayι 𝒜 f hf Nat.one_pos ⁻¹ᵁ Proj.basicOpen 𝒜 f := by
    rw [Proj.awayι, Scheme.Hom.comp_preimage]
    have hι : (Proj.basicOpen 𝒜 f).ι ⁻¹ᵁ Proj.basicOpen 𝒜 f = ⊤ :=
      (Proj.basicOpen 𝒜 f).ι_preimage_self
    rw [hι]; exact le_rfl
  change (Spec.map (CommRingCat.ofHom e) ≫ Proj.awayι 𝒜 f hf Nat.one_pos).appLE
    (Proj.basicOpen 𝒜 f) ⊤ (le_of_eq hpre.symm) (Proj.awayToSection 𝒜 f a) = _
  have h1 : (Spec.map (CommRingCat.ofHom e) ≫ Proj.awayι 𝒜 f hf Nat.one_pos).appLE
      (Proj.basicOpen 𝒜 f) ⊤ (le_of_eq hpre.symm) =
      (Proj.awayι 𝒜 f hf Nat.one_pos).appLE (Proj.basicOpen 𝒜 f) ⊤ hpreA ≫
        (Spec.map (CommRingCat.ofHom e)).appTop :=
    Scheme.Hom.appLE_comp_appLE (Spec.map (CommRingCat.ofHom e))
      (Proj.awayι 𝒜 f hf Nat.one_pos) (U := Proj.basicOpen 𝒜 f) (V := ⊤) (W := ⊤) hpreA le_rfl
  have happ_g : (Spec.map (CommRingCat.ofHom e) ≫ Proj.awayι 𝒜 f hf Nat.one_pos).appLE
      (Proj.basicOpen 𝒜 f) ⊤ (le_of_eq hpre.symm) (Proj.awayToSection 𝒜 f a) =
      (Spec.map (CommRingCat.ofHom e)).appTop
        ((Proj.awayι 𝒜 f hf Nat.one_pos).appLE (Proj.basicOpen 𝒜 f) ⊤ hpreA
          (Proj.awayToSection 𝒜 f a)) :=
    ConcreteCategory.congr_hom h1 (Proj.awayToSection 𝒜 f a)
  rw [happ_g, ← CommRingCat.comp_apply (Proj.awayToSection 𝒜 f),
    awayToSection_comp_awayι_appLE 𝒜 hf hpreA, ← CommRingCat.comp_apply,
    ← Scheme.ΓSpecIso_inv_naturality]
  rfl

private lemma injective_mul_of_ringEquiv {R S : Type} [CommRing R] [CommRing S]
    (e : R ≃+* S) {c : R} {s : S} (hcs : e c = s)
    (hreg : ∀ x y : S, x * s = y * s → x = y) :
    Function.Injective (· * c) := fun a b hab ↦
  e.injective (hreg (e a) (e b) (by
    change a * c = b * c at hab
    rw [← hcs, ← e.map_mul, ← e.map_mul, hab]))

private lemma ker_mul_of_ringEquiv {R₁ R₂ S₁ S₂ : Type}
    [CommRing R₁] [CommRing R₂] [CommRing S₁] [CommRing S₂]
    (e₁ : R₁ ≃+* S₁) (e₂ : R₂ ≃+* S₂) (f : R₁ → R₂) (g : S₁ → S₂)
    (hfg : ∀ a, e₂ (f a) = g (e₁ a)) {c : R₁} {s : S₁} (hcs : e₁ c = s)
    (hker : ∀ p, g p = 0 → ∃ q, p = s * q) (a : R₁) (ha : f a = 0) :
    ∃ b, b * c = a := by
  obtain ⟨q, hq⟩ := hker (e₁ a) (by rw [← hfg, ha, e₂.map_zero])
  exact ⟨e₁.symm q, e₁.injective (by rw [e₁.map_mul, e₁.apply_symm_apply, hcs, hq, mul_comm])⟩

private lemma awayι_comp_map_eq {R₁ R₂ : Type} [CommRing R₁] [CommRing R₂]
    (f : 𝒜 →+*ᵍ ℬ) (hf : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map f)
    {a : A} (ha : a ∈ 𝒜 1) {b : B} (hb : b ∈ ℬ 1) (hab : f a = b)
    (eA : Away 𝒜 a →+* R₁) (eB : Away ℬ b →+* R₂) (g : R₁ →+* R₂)
    (hcomm : ∀ (d : ℕ) (x : A) (hx : x ∈ 𝒜 (d • 1)),
      eB (Away.mk ℬ hb d (f x) (f.map_mem hx)) = g (eA (Away.mk 𝒜 ha d x hx))) :
    (Spec.map (CommRingCat.ofHom eB) ≫ Proj.awayι ℬ b hb Nat.one_pos) ≫ Proj.map f hf =
      Spec.map (CommRingCat.ofHom g) ≫
        (Spec.map (CommRingCat.ofHom eA) ≫ Proj.awayι 𝒜 a ha Nat.one_pos) := by
  subst hab
  rw [Category.assoc, Proj.awayι_comp_map f hf Nat.one_pos a ha, ← Spec.map_comp_assoc,
    ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
  congr 3
  ext z
  obtain ⟨d, x, hx, rfl⟩ := Away.mk_surjective 𝒜 ha z
  change eB (Away.map f a (Away.mk 𝒜 ha d x hx)) = g (eA (Away.mk 𝒜 ha d x hx))
  rw [Away.map_mk]
  exact hcomm d x hx

private lemma twistingSheafMap_app_chartSections (f : 𝒜 →+*ᵍ ℬ)
    (hf : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map f)
    (m : ℤ) (s : 𝒜 1) (t : ℬ 1) (hst : f s.1 = t.1)
    (a : Γ(Proj 𝒜, Proj.basicOpen 𝒜 s.1)) :
    (Proj.twistingSheaf ℬ m).presheaf.map
        (eqToHom (show Proj.basicOpen ℬ t.1 = Proj.map f hf ⁻¹ᵁ Proj.basicOpen 𝒜 s.1 by
          rw [Proj.map_preimage_basicOpen, hst])).op
        ((Proj.twistingSheafMap f hf m).app (Proj.basicOpen 𝒜 s.1)
          (Proj.twistingSheaf.chartSectionsLinearEquiv m s.1 s.2
            (Proj.basicOpen 𝒜 s.1) le_rfl a)) =
      Proj.twistingSheaf.chartSectionsLinearEquiv m t.1 t.2 (Proj.basicOpen ℬ t.1) le_rfl
        ((Proj.map f hf).appLE (Proj.basicOpen 𝒜 s.1) (Proj.basicOpen ℬ t.1)
          (le_of_eq (by rw [Proj.map_preimage_basicOpen, hst])) a) := by
  simp only [Proj.twistingSheaf.chartSectionsLinearEquiv_apply]
  refine Proj.twistingSheaf.ext fun y ↦ ?_
  obtain ⟨y, hy⟩ := y
  let y0 : Proj.basicOpen ℬ t.1 := ⟨y, hy⟩
  let hle : Proj.basicOpen ℬ t.1 ≤ Proj.map f hf ⁻¹ᵁ Proj.basicOpen 𝒜 s.1 :=
    le_of_eq (by rw [Proj.map_preimage_basicOpen, hst])
  let y' : Proj.map f hf ⁻¹ᵁ Proj.basicOpen 𝒜 s.1 := ⟨y, hle hy⟩
  change ((Proj.twistingSheafMap f hf m).app (Proj.basicOpen 𝒜 s.1)
      (a • Proj.twistingSheaf.chartGenerator m s.1 s.2 (Proj.basicOpen 𝒜 s.1) le_rfl)).1 y' =
    (((Proj.map f hf).appLE (Proj.basicOpen 𝒜 s.1) (Proj.basicOpen ℬ t.1) hle a) •
      Proj.twistingSheaf.chartGenerator m t.1 t.2 (Proj.basicOpen ℬ t.1) le_rfl).1 y0
  rw [Proj.twistingSheafMap_app]
  refine (Proj.twistingSheaf.comap_apply f hf Set.Subset.rfl _ y').trans ?_
  rw [Proj.twistingSheaf.smul_apply, map_mul]
  refine Eq.trans ?_ (Proj.twistingSheaf.smul_apply _ _ y0).symm
  let x0 : Proj.basicOpen 𝒜 s.1 := ⟨(ProjectiveSpectrum.comap f hf) y, hle hy⟩
  have h1 : ProjectiveSpectrum.TwistingSheaf.localizationsMap f hf y (a.1 x0).val =
      (((Proj.map f hf).appLE (Proj.basicOpen 𝒜 s.1) (Proj.basicOpen ℬ t.1) hle a).1 y0).val :=
    (Proj.twistingSheaf.val_map_appLE_apply f hf hle a y0).symm
  have h2 : ProjectiveSpectrum.TwistingSheaf.localizationsMap f hf y
        ((Proj.twistingSheaf.chartGenerator m s.1 s.2 (Proj.basicOpen 𝒜 s.1) le_rfl).1 x0) =
      (Proj.twistingSheaf.chartGenerator m t.1 t.2 (Proj.basicOpen ℬ t.1) le_rfl).1 y0 := by
    rw [Proj.twistingSheaf.chartGenerator_apply, Proj.twistingSheaf.chartGenerator_apply]
    refine (ProjectiveSpectrum.TwistingSheaf.localizationsMap_mk f hf y _ _).trans ?_
    simp only [map_pow, hst]
  exact congrArg₂ (· * ·) h1 h2

private lemma twistingSheafMap_app_chartGenerator (f : 𝒜 →+*ᵍ ℬ)
    (hf : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map f)
    (m : ℤ) (s : 𝒜 1) (t : ℬ 1) (hst : f s.1 = t.1) :
    (Proj.twistingSheaf ℬ m).presheaf.map
        (eqToHom (show Proj.basicOpen ℬ t.1 = Proj.map f hf ⁻¹ᵁ Proj.basicOpen 𝒜 s.1 by
          rw [Proj.map_preimage_basicOpen, hst])).op
        ((Proj.twistingSheafMap f hf m).app (Proj.basicOpen 𝒜 s.1)
          (Proj.twistingSheaf.chartGenerator m s.1 s.2 (Proj.basicOpen 𝒜 s.1) le_rfl)) =
      Proj.twistingSheaf.chartGenerator m t.1 t.2 (Proj.basicOpen ℬ t.1) le_rfl := by
  have h := twistingSheafMap_app_chartSections 𝒜 ℬ f hf m s t hst 1
  rw [Proj.twistingSheaf.chartSectionsLinearEquiv_apply,
    Proj.twistingSheaf.chartSectionsLinearEquiv_apply, one_smul, map_one, one_smul] at h
  exact h

private lemma away_mk_congr {d : ℕ} {f : A} (hf : f ∈ 𝒜 1) {x y : A} (hxy : x = y)
    (hx : x ∈ 𝒜 (d • 1)) (hy : y ∈ 𝒜 (d • 1)) :
    Away.mk 𝒜 hf d x hx = Away.mk 𝒜 hf d y hy := by
  subst hxy; rfl

private lemma map_appLE_awayToSection (f : 𝒜 →+*ᵍ ℬ)
    (hf : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map f)
    {a : A} (ha : a ∈ 𝒜 1) {b : B} (hb : b ∈ ℬ 1) (hab : f a = b)
    (hle : Proj.basicOpen ℬ b ≤ Proj.map f hf ⁻¹ᵁ Proj.basicOpen 𝒜 a)
    (d : ℕ) (x : A) (hx : x ∈ 𝒜 (d • 1)) :
    (Proj.map f hf).appLE (Proj.basicOpen 𝒜 a) (Proj.basicOpen ℬ b) hle
        (Proj.awayToSection 𝒜 a (Away.mk 𝒜 ha d x hx)) =
      Proj.awayToSection ℬ b (Away.mk ℬ hb d (f x) (f.map_mem hx)) := by
  refine Subtype.ext <| funext fun y ↦ HomogeneousLocalization.val_injective _ ?_
  obtain ⟨y, hy⟩ := y
  let y0 : Proj.basicOpen ℬ b := ⟨y, hy⟩
  let x0 : Proj.basicOpen 𝒜 a := ⟨(ProjectiveSpectrum.comap f hf) y, hle hy⟩
  change (((Proj.map f hf).appLE (Proj.basicOpen 𝒜 a) (Proj.basicOpen ℬ b) hle
      (Proj.awayToSection 𝒜 a (Away.mk 𝒜 ha d x hx))).1 y0).val =
    ((Proj.awayToSection ℬ b (Away.mk ℬ hb d (f x) (f.map_mem hx))).1 y0).val
  refine (Proj.twistingSheaf.val_map_appLE_apply f hf hle _ y0).trans ?_
  change ProjectiveSpectrum.TwistingSheaf.localizationsMap f hf y
      ((Proj.awayToSection 𝒜 a (Away.mk 𝒜 ha d x hx)).1 x0).val =
    ((Proj.awayToSection ℬ b (Away.mk ℬ hb d (f x) (f.map_mem hx))).1 y0).val
  rw [Proj.val_awayToSection_mk_apply, Proj.val_awayToSection_mk_apply]
  refine (ProjectiveSpectrum.TwistingSheaf.localizationsMap_mk f hf y _ _).trans ?_
  simp only [map_pow, hab]

private lemma map_appLE_eq_of_away {R₁ R₂ : Type} [CommRing R₁] [CommRing R₂]
    (f : 𝒜 →+*ᵍ ℬ) (hf : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map f)
    {a : A} (ha : a ∈ 𝒜 1) {b : B} (hb : b ∈ ℬ 1) (hab : f a = b)
    (hle : Proj.basicOpen ℬ b ≤ Proj.map f hf ⁻¹ᵁ Proj.basicOpen 𝒜 a)
    (eA : Away 𝒜 a →+* R₁) (eB : Away ℬ b →+* R₂) (g : R₁ →+* R₂)
    (hcomm : ∀ (d : ℕ) (x : A) (hx : x ∈ 𝒜 (d • 1)),
      eB (Away.mk ℬ hb d (f x) (f.map_mem hx)) = g (eA (Away.mk 𝒜 ha d x hx)))
    (s : Γ(Proj 𝒜, Proj.basicOpen 𝒜 a)) :
    eB ((Proj.basicOpenIsoAway ℬ b hb one_pos).inv ((Proj.map f hf).appLE _ _ hle s)) =
      g (eA ((Proj.basicOpenIsoAway 𝒜 a ha one_pos).inv s)) := by
  let e1 := Proj.basicOpenIsoAway 𝒜 a ha one_pos
  let e2 := Proj.basicOpenIsoAway ℬ b hb one_pos
  have hs : Proj.awayToSection 𝒜 a (e1.inv s) = s := by
    rw [← Proj.basicOpenIsoAway_hom 𝒜 a ha one_pos]
    exact ConcreteCategory.congr_hom e1.inv_hom_id s
  obtain ⟨d, x, hx, hz⟩ := Away.mk_surjective 𝒜 ha (e1.inv s)
  have hs' : s = Proj.awayToSection 𝒜 a (Away.mk 𝒜 ha d x hx) := by rw [← hs, ← hz]
  rw [hs', map_appLE_awayToSection 𝒜 ℬ f hf ha hb hab hle d x hx]
  have hL : e2.inv (Proj.awayToSection ℬ b (Away.mk ℬ hb d (f x) (f.map_mem hx))) =
      Away.mk ℬ hb d (f x) (f.map_mem hx) := by
    rw [← Proj.basicOpenIsoAway_hom ℬ b hb one_pos]
    exact ConcreteCategory.congr_hom e2.hom_inv_id _
  have hR : e1.inv (Proj.awayToSection 𝒜 a (Away.mk 𝒜 ha d x hx)) = Away.mk 𝒜 ha d x hx := by
    rw [← Proj.basicOpenIsoAway_hom 𝒜 a ha one_pos]
    exact ConcreteCategory.congr_hom e1.hom_inv_id _
  rw [hL, hR]
  exact hcomm d x hx

private lemma shortExact_mulOneTwistingHom_twistingSheafMap {n : ℕ}
    (f : 𝒜 →+*ᵍ ℬ) (hfsurj : Function.Surjective f)
    (hf : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map f)
    (m : ℤ) (c : Fin (n + 2) → 𝒜 1) (d : Fin (n + 1) → ℬ 1)
    (hf0 : f (c 0).1 = 0) (hfS : ∀ l : Fin (n + 1), f (c l.succ).1 = (d l).1)
    (hcov : ⨆ k, Proj.basicOpen 𝒜 (c k).1 = ⊤)
    (hinj : ∀ l : Fin (n + 1), Function.Injective (· * Proj.awayToSection 𝒜 (c l.succ).1
      (Away.mk 𝒜 (c l.succ).2 1 (c 0).1 (by rw [one_smul]; exact (c 0).2))))
    (hsurj : ∀ l : Fin (n + 1), Function.Surjective
      ((Proj.map f hf).appLE (Proj.basicOpen 𝒜 (c l.succ).1) (Proj.basicOpen ℬ (d l).1)
        (le_of_eq (by rw [Proj.map_preimage_basicOpen, hfS l]))))
    (hker : ∀ (l : Fin (n + 1)) (a : Γ(Proj 𝒜, Proj.basicOpen 𝒜 (c l.succ).1)),
      (Proj.map f hf).appLE (Proj.basicOpen 𝒜 (c l.succ).1) (Proj.basicOpen ℬ (d l).1)
        (le_of_eq (by rw [Proj.map_preimage_basicOpen, hfS l])) a = 0 →
      ∃ b, b * Proj.awayToSection 𝒜 (c l.succ).1
        (Away.mk 𝒜 (c l.succ).2 1 (c 0).1 (by rw [one_smul]; exact (c 0).2)) = a) :
    (ShortComplex.mk (mulOneTwistingHom 𝒜 m (c 0)) (Proj.twistingSheafMap f hf m)
      (mulOneTwistingHom_comp_map 𝒜 ℬ f hf m (c 0) hf0)).ShortExact := by
  let φ := mulOneTwistingHom 𝒜 m (c 0)
  let ψ := Proj.twistingSheafMap f hf m
  have : (Proj.twistingSheaf 𝒜 (m - 1)).IsQuasicoherent :=
    Proj.isQuasicoherent_twistingSheaf 𝒜 (m - 1)
  have : (Proj.twistingSheaf 𝒜 m).IsQuasicoherent := Proj.isQuasicoherent_twistingSheaf 𝒜 m
  have : (Proj.twistingSheaf ℬ m).IsQuasicoherent := Proj.isQuasicoherent_twistingSheaf ℬ m
  have : IsClosedImmersion (Proj.map f hf) := Proj.isClosedImmersion_map f hf hfsurj
  have : ((Scheme.Modules.pushforward (Proj.map f hf)).obj
      (Proj.twistingSheaf ℬ m)).IsQuasicoherent :=
    Scheme.Modules.isQuasicoherent_pushforward (Proj.twistingSheaf ℬ m) (Proj.map f hf)
  let U : Fin (n + 2) → (Proj 𝒜).Opens := fun k ↦ Proj.basicOpen 𝒜 (c k).1
  have haff : ∀ k, IsAffineOpen (U k) := fun k ↦
    Proj.isAffineOpen_basicOpen 𝒜 (c k).1 (c k).2 one_pos
  have hMono : Mono φ := mono_mulOneTwistingHom_of_cover 𝒜 m (c 0) c hcov fun k ↦
    Fin.cases (Or.inl rfl) (fun l ↦ Or.inr (hinj l)) k
  have hEpi : Epi ψ := by
    refine epi_of_surj_on_affine_cover ψ U haff hcov fun k ↦ ?_
    refine Fin.cases ?_ (fun l ↦ ?_) k
    · intro t
      refine ⟨0, ?_⟩
      have hbot : Proj.map f hf ⁻¹ᵁ U 0 = ⊥ := by
        dsimp only [U]
        rw [Proj.map_preimage_basicOpen, hf0]
        exact Proj.basicOpen_zero _
      have hsub : Subsingleton Γ(Proj.twistingSheaf ℬ m, Proj.map f hf ⁻¹ᵁ U 0) :=
        AddCommGrpCat.subsingleton_of_isZero
          ((TopCat.Sheaf.isTerminalOfEqEmpty
            ((SheafOfModules.toSheaf _).obj (Proj.twistingSheaf ℬ m)) hbot).isZero)
      exact hsub.elim _ _
    · intro t
      have heqU : Proj.basicOpen ℬ (d l).1 = Proj.map f hf ⁻¹ᵁ U l.succ := by
        dsimp only [U]
        rw [Proj.map_preimage_basicOpen, hfS l]
      let eM := Proj.twistingSheaf.chartSectionsLinearEquiv m (c l.succ).1 (c l.succ).2
        (U l.succ) le_rfl
      let eL := Proj.twistingSheaf.chartSectionsLinearEquiv m (d l).1 (d l).2
        (Proj.basicOpen ℬ (d l).1) le_rfl
      let t' : Γ(Proj.twistingSheaf ℬ m, Proj.basicOpen ℬ (d l).1) :=
        (Proj.twistingSheaf ℬ m).presheaf.map (eqToIso heqU).op.hom t
      obtain ⟨a, ha⟩ := hsurj l (eL.symm t')
      refine ⟨eM a, ?_⟩
      have : IsIso ((Proj.twistingSheaf ℬ m).presheaf.map (eqToIso heqU).op.hom) :=
        Functor.map_isIso _ _
      apply (ConcreteCategory.bijective_of_isIso
        ((Proj.twistingSheaf ℬ m).presheaf.map (eqToIso heqU).op.hom)).1
      exact (twistingSheafMap_app_chartSections 𝒜 ℬ f hf m (c l.succ) (d l) (hfS l) a).trans
        ((congrArg eL ha).trans (eL.apply_symm_apply t'))
  have hExact :
      (ShortComplex.mk φ ψ (mulOneTwistingHom_comp_map 𝒜 ℬ f hf m (c 0) hf0)).Exact := by
    refine exact_of_exact_on_affine_cover
      (ShortComplex.mk φ ψ (mulOneTwistingHom_comp_map 𝒜 ℬ f hf m (c 0) hf0)) U haff hcov
      fun k ↦ ?_
    refine Fin.cases ?_ (fun l ↦ ?_) k
    · intro y _
      exact (bijective_mulOneTwistingHom_app_of_le 𝒜 m (c 0) (U 0) le_rfl).2 y
    · intro y hy
      have heqU : Proj.basicOpen ℬ (d l).1 = Proj.map f hf ⁻¹ᵁ U l.succ := by
        dsimp only [U]
        rw [Proj.map_preimage_basicOpen, hfS l]
      let eM1 := Proj.twistingSheaf.chartSectionsLinearEquiv (m - 1) (c l.succ).1 (c l.succ).2
        (U l.succ) le_rfl
      let eM := Proj.twistingSheaf.chartSectionsLinearEquiv m (c l.succ).1 (c l.succ).2
        (U l.succ) le_rfl
      let eL := Proj.twistingSheaf.chartSectionsLinearEquiv m (d l).1 (d l).2
        (Proj.basicOpen ℬ (d l).1) le_rfl
      have hy' : (Proj.twistingSheaf ℬ m).presheaf.map (eqToHom heqU).op
          (ψ.app (U l.succ) y) = 0 :=
        (congrArg ((Proj.twistingSheaf ℬ m).presheaf.map (eqToHom heqU).op) hy).trans
          (map_zero _)
      have hy_eq := (eM.apply_symm_apply y).symm
      have hres := twistingSheafMap_app_chartSections 𝒜 ℬ f hf m (c l.succ) (d l) (hfS l)
        (eM.symm y)
      have ha0 : (Proj.map f hf).appLE (U l.succ) (Proj.basicOpen ℬ (d l).1)
          (le_of_eq heqU) (eM.symm y) = 0 := by
        apply eL.injective
        rw [map_zero, ← hres]
        exact (congrArg (fun z ↦ (Proj.twistingSheaf ℬ m).presheaf.map (eqToHom heqU).op
          (ψ.app (U l.succ) z)) hy_eq.symm).trans hy'
      obtain ⟨b, hb⟩ := hker l (eM.symm y) ha0
      refine ⟨eM1 b, ?_⟩
      exact (mulOneTwistingHom_app_chartSections_other 𝒜 m (c 0) (c l.succ) b).trans
        ((congrArg eM hb).trans hy_eq.symm)
  exact ShortComplex.ShortExact.mk' hExact hMono hEpi

end AbstractGraded

/-! ### 2. Algebraic coordinate hyperplane `X₀ = 0` over any field `K` -/

section AlgebraicHyperplane

variable (K : Type) [Field K]

/-- Evaluation of a polynomial in `n + 1` variables at `(0, X₀, …, Xₙ₋₁)`. -/
noncomputable def polyZeroHeadEval (n : ℕ) :
    MvPolynomial (Fin (n + 1)) K →ₐ[K] MvPolynomial (Fin n) K :=
  MvPolynomial.aeval (Fin.cons (0 : MvPolynomial (Fin n) K) MvPolynomial.X)

@[simp]
lemma polyZeroHeadEval_X_zero (n : ℕ) : polyZeroHeadEval K n (MvPolynomial.X 0) = 0 := by
  simp [polyZeroHeadEval]

@[simp]
lemma polyZeroHeadEval_X_succ (n : ℕ) (j : Fin n) :
    polyZeroHeadEval K n (MvPolynomial.X j.succ) = MvPolynomial.X j := by
  simp [polyZeroHeadEval]

lemma surjective_polyZeroHeadEval (n : ℕ) : Function.Surjective (polyZeroHeadEval K n) := by
  intro q
  refine ⟨MvPolynomial.rename Fin.succ q, ?_⟩
  rw [polyZeroHeadEval, MvPolynomial.aeval_rename]
  have h : (Fin.cons (0 : MvPolynomial (Fin n) K) MvPolynomial.X) ∘ Fin.succ = MvPolynomial.X :=
    funext fun _ ↦ rfl
  rw [h, MvPolynomial.aeval_X_left]
  rfl

lemma ker_polyZeroHeadEval (n : ℕ) (P : MvPolynomial (Fin (n + 1)) K) :
    polyZeroHeadEval K n P = 0 ↔ ∃ Q, P = MvPolynomial.X 0 * Q := by
  refine ⟨fun hP ↦ ?_, fun ⟨Q, hQ⟩ ↦ by rw [hQ, map_mul, polyZeroHeadEval_X_zero, zero_mul]⟩
  have hdiv : ∀ R : MvPolynomial (Fin (n + 1)) K,
      ∃ Q, R = MvPolynomial.rename Fin.succ (polyZeroHeadEval K n R) + MvPolynomial.X 0 * Q := by
    intro R
    induction R using MvPolynomial.induction_on with
    | C a => exact ⟨0, by simp [polyZeroHeadEval]⟩
    | add p q hp hq =>
      obtain ⟨Qp, hQp⟩ := hp; obtain ⟨Qq, hQq⟩ := hq
      refine ⟨Qp + Qq, ?_⟩
      rw [map_add, map_add, mul_add]
      conv_lhs => rw [hQp, hQq]
      ring
    | mul_X p i hp =>
      obtain ⟨Qp, hQp⟩ := hp
      refine Fin.cases ⟨p, by simp [polyZeroHeadEval, mul_comm]⟩
        (fun j ↦ ⟨Qp * MvPolynomial.X j.succ, ?_⟩) i
      rw [map_mul, polyZeroHeadEval_X_succ, map_mul, MvPolynomial.rename_X]
      conv_lhs => rw [hQp]
      ring
  obtain ⟨Q, hQ⟩ := hdiv P
  rw [hP, map_zero, zero_add] at hQ
  exact ⟨Q, hQ⟩

private lemma isHomogeneous_polyZeroHeadEval {n d : ℕ} {p : MvPolynomial (Fin (n + 1)) K}
    (hp : p.IsHomogeneous d) : (polyZeroHeadEval K n p).IsHomogeneous d := by
  let vars : Fin (n + 1) → MvPolynomial (Fin n) K :=
    Fin.cons (0 : MvPolynomial (Fin n) K) MvPolynomial.X
  have hvars : ∀ i, (vars i).IsHomogeneous 1 :=
    Fin.cases (MvPolynomial.isHomogeneous_zero _ _ 1) (fun j ↦ MvPolynomial.isHomogeneous_X K j)
  have h := hp.eval₂ MvPolynomial.C vars (fun c ↦ MvPolynomial.isHomogeneous_C _ c) hvars
  simpa only [one_mul, polyZeroHeadEval, MvPolynomial.aeval_def, MvPolynomial.algebraMap_eq] using h

/-- Graded ring homomorphism `K[X₀,…,Xₙ₊₁] ⧸ ⊥ →+*ᵍ K[X₀,…,Xₙ] ⧸ ⊥` sending
`X₀ ↦ 0` and `X_{i+1} ↦ Xᵢ`. -/
noncomputable def projHyperplaneGradedHom (n : ℕ) :
    (botHomIdeal K (n + 1)).quotientGrading →+*ᵍ (botHomIdeal K n).quotientGrading where
  toRingHom :=
    ((Ideal.Quotient.mk (botHomIdeal K n).toIdeal).comp
      (polyZeroHeadEval K (n + 1)).toRingHom).comp
      (AlgEquiv.quotientBot K (MvPolynomial (Fin (n + 2)) K)).toRingHom
  map_mem := by
    intro d x hx
    obtain ⟨p, hp, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mp hx
    have hq : (AlgEquiv.quotientBot K (MvPolynomial (Fin (n + 2)) K))
        (Ideal.Quotient.mk ⊥ p) = p := AlgEquiv.quotientBot_mk p
    change Ideal.Quotient.mk (botHomIdeal K n).toIdeal
      (polyZeroHeadEval K (n + 1) ((AlgEquiv.quotientBot K _) (Ideal.Quotient.mk ⊥ p))) ∈ _
    rw [hq]
    exact TauCeti.GradedAlgebra.mk_mem_quotientPiece _ _
      ((MvPolynomial.mem_homogeneousSubmodule d _).mpr
        (isHomogeneous_polyZeroHeadEval K ((MvPolynomial.mem_homogeneousSubmodule d p).mp hp)))

lemma projHyperplaneGradedHom_mk (n : ℕ) (p : MvPolynomial (Fin (n + 2)) K) :
    projHyperplaneGradedHom K n (Ideal.Quotient.mk (botHomIdeal K (n + 1)).toIdeal p) =
      Ideal.Quotient.mk (botHomIdeal K n).toIdeal (polyZeroHeadEval K (n + 1) p) := by
  change Ideal.Quotient.mk (botHomIdeal K n).toIdeal
    (polyZeroHeadEval K (n + 1) ((AlgEquiv.quotientBot K _) (Ideal.Quotient.mk ⊥ p))) = _
  rw [AlgEquiv.quotientBot_mk]

lemma projHyperplaneGradedHom_coord_zero (n : ℕ) :
    projHyperplaneGradedHom K n (projVar K (n + 1) 0) = 0 := by
  change projHyperplaneGradedHom K n
    (Ideal.Quotient.mk (botHomIdeal K (n + 1)).toIdeal (MvPolynomial.X 0)) = 0
  rw [projHyperplaneGradedHom_mk, polyZeroHeadEval_X_zero, map_zero]

lemma projHyperplaneGradedHom_coord_succ (n : ℕ) (i : Fin (n + 1)) :
    projHyperplaneGradedHom K n (projVar K (n + 1) i.succ) = projVar K n i := by
  change projHyperplaneGradedHom K n
    (Ideal.Quotient.mk (botHomIdeal K (n + 1)).toIdeal (MvPolynomial.X i.succ)) =
    Ideal.Quotient.mk (botHomIdeal K n).toIdeal (MvPolynomial.X i)
  rw [projHyperplaneGradedHom_mk, polyZeroHeadEval_X_succ]

lemma surjective_projHyperplaneGradedHom (n : ℕ) :
    Function.Surjective (projHyperplaneGradedHom K n) := by
  intro y
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨p, hp⟩ := surjective_polyZeroHeadEval K (n + 1) q
  exact ⟨Ideal.Quotient.mk (botHomIdeal K (n + 1)).toIdeal p, by
    rw [projHyperplaneGradedHom_mk, hp]⟩

/-- The coordinate hyperplane closed immersion `X₀ = 0` from `projectiveSpace K n` into
`projectiveSpace K (n + 1)`. -/
noncomputable def projHyperplane (n : ℕ) :
    projectiveSpace K n ⟶ projectiveSpace K (n + 1) :=
  Proj.map (projHyperplaneGradedHom K n)
    (HomogeneousIdeal.irrelevant_le_map_of_surjective _
      (surjective_projHyperplaneGradedHom K n))

instance instIsClosedImmersionProjHyperplane (n : ℕ) :
    IsClosedImmersion (projHyperplane K n) :=
  Proj.isClosedImmersion_map (projHyperplaneGradedHom K n) _
    (surjective_projHyperplaneGradedHom K n)

/-- The underlying topological map of `projHyperplane K n` is a closed embedding. -/
theorem isClosedEmbedding_projHyperplane (n : ℕ) :
    IsClosedEmbedding (projHyperplane K n).base :=
  (projHyperplane K n).isClosedEmbedding

instance instIsOverProjHyperplane (n : ℕ) :
    Scheme.Hom.IsOver (projHyperplane K n) (Spec (.of K)) where
  comp_over := by
    change Proj.map (projHyperplaneGradedHom K n) _ ≫
      Proj.toSpecCoeff (botHomIdeal K (n + 1)).quotientGrading =
      Proj.toSpecCoeff (botHomIdeal K n).quotientGrading
    refine Proj.map_toSpecCoeff (botHomIdeal K (n + 1)).quotientGrading
      (projHyperplaneGradedHom K n) _ fun c ↦ Subtype.ext ?_
    change projHyperplaneGradedHom K n (Ideal.Quotient.mk _ (MvPolynomial.C c)) =
      Ideal.Quotient.mk _ (MvPolynomial.C c)
    rw [projHyperplaneGradedHom_mk, polyZeroHeadEval, MvPolynomial.aeval_C,
      MvPolynomial.algebraMap_eq]

@[simp]
lemma projHyperplane_preimage_basicOpen_zero (n : ℕ) :
    projHyperplane K n ⁻¹ᵁ projectiveSpaceBasicOpen K (n + 1) 0 = ⊥ := by
  change Proj.map (projHyperplaneGradedHom K n) _ ⁻¹ᵁ
    Proj.basicOpen _ (projVar K (n + 1) 0) = ⊥
  rw [Proj.map_preimage_basicOpen, projHyperplaneGradedHom_coord_zero]
  exact Proj.basicOpen_zero _

@[simp]
lemma projHyperplane_preimage_basicOpen_succ (n : ℕ) (l : Fin (n + 1)) :
    projHyperplane K n ⁻¹ᵁ projectiveSpaceBasicOpen K (n + 1) l.succ =
      projectiveSpaceBasicOpen K n l := by
  change Proj.map (projHyperplaneGradedHom K n) _ ⁻¹ᵁ
    Proj.basicOpen _ (projVar K (n + 1) l.succ) = _
  rw [Proj.map_preimage_basicOpen, projHyperplaneGradedHom_coord_succ]
  rfl

private lemma succAbove_succ_eq_succ_succAbove {n : ℕ} (l : Fin (n + 1)) (j : Fin n) :
    l.succ.succAbove j.succ = (l.succAbove j).succ := by
  simp only [Fin.succAbove]
  split_ifs with h1 h2 h2
  · exact Fin.ext rfl
  · exact (h2 (Fin.succ_lt_succ_iff.mp h1)).elim
  · exact (h1 (Fin.succ_lt_succ_iff.mpr h2)).elim
  · exact Fin.ext rfl

private lemma dehomogenize_comp_polyZeroHeadEval (n : ℕ) (l : Fin (n + 1))
    (p : MvPolynomial (Fin (n + 2)) K) :
    TauCeti.dehomogenize l (polyZeroHeadEval K (n + 1) p) =
      polyZeroHeadEval K n (TauCeti.dehomogenize l.succ p) := by
  have hL : ((TauCeti.dehomogenize l).comp (polyZeroHeadEval K (n + 1))) =
      (polyZeroHeadEval K n).comp (TauCeti.dehomogenize l.succ) := by
    apply MvPolynomial.algHom_ext
    intro r
    simp only [AlgHom.comp_apply]
    refine Fin.cases ?_ (fun s ↦ ?_) r
    · have h0 : (0 : Fin (n + 2)) = l.succ.succAbove 0 := by simp [Fin.succAbove]
      rw [polyZeroHeadEval_X_zero, map_zero, h0, TauCeti.dehomogenize_X,
        Fin.insertNth_apply_succAbove, polyZeroHeadEval_X_zero]
    · rw [polyZeroHeadEval_X_succ]
      refine Fin.succAboveCases l ?_ (fun j ↦ ?_) s
      · rw [TauCeti.dehomogenize_X, Fin.insertNth_apply_same, TauCeti.dehomogenize_X,
          Fin.insertNth_apply_same, map_one]
      · rw [TauCeti.dehomogenize_X, Fin.insertNth_apply_succAbove,
          ← succAbove_succ_eq_succ_succAbove l j, TauCeti.dehomogenize_X,
          Fin.insertNth_apply_succAbove, polyZeroHeadEval_X_succ]
  exact congrArg (fun f : MvPolynomial (Fin (n + 2)) K →ₐ[K] MvPolynomial (Fin n) K ↦ f p) hL

private noncomputable def projChartRingEquiv (n : ℕ) (l : Fin (n + 1)) :
    Γ(Proj (botHomIdeal K n).quotientGrading,
      Proj.basicOpen (botHomIdeal K n).quotientGrading (projVar K n l)) ≃+*
      MvPolynomial (Fin n) K :=
  chartRingEquiv K n l

private lemma projChartRingEquiv_awayToSection (n : ℕ) (k : Fin (n + 1))
    (z : Away (botHomIdeal K n).quotientGrading (projVar K n k)) :
    projChartRingEquiv K n k
        (Proj.awayToSection (botHomIdeal K n).quotientGrading (projVar K n k) z) =
      chartAwayEquivMvPoly K n k z := by
  let e := Proj.basicOpenIsoAway (botHomIdeal K n).quotientGrading (projVar K n k)
    ((botHomIdeal K n).mk_X_mem_quotientGrading k) one_pos
  have h1 : e.inv (Proj.awayToSection (botHomIdeal K n).quotientGrading (projVar K n k) z) =
      z := by
    rw [← Proj.basicOpenIsoAway_hom (botHomIdeal K n).quotientGrading (projVar K n k)
      ((botHomIdeal K n).mk_X_mem_quotientGrading k) one_pos]
    exact ConcreteCategory.congr_hom e.hom_inv_id z
  exact congrArg (chartAwayEquivMvPoly K n k) h1

private lemma projChartRingEquiv_awayToSection_succAbove (n : ℕ) (k : Fin (n + 1)) (r : Fin n) :
    projChartRingEquiv K n k
      (Proj.awayToSection (botHomIdeal K n).quotientGrading (projVar K n k)
        (Away.mk (botHomIdeal K n).quotientGrading ((botHomIdeal K n).mk_X_mem_quotientGrading k) 1
          (projVar K n (k.succAbove r))
          (by rw [one_smul]; exact (botHomIdeal K n).mk_X_mem_quotientGrading (k.succAbove r)))) =
      MvPolynomial.X r := by
  rw [projChartRingEquiv_awayToSection, chartAwayEquivMvPoly_mk, TauCeti.dehomogenize_X,
    Fin.insertNth_apply_succAbove]

private lemma projChartRingEquiv_awayToSection_coordZero (n : ℕ) (l : Fin (n + 1)) :
    projChartRingEquiv K (n + 1) l.succ
      (Proj.awayToSection (botHomIdeal K (n + 1)).quotientGrading (projVar K (n + 1) l.succ)
        (Away.mk (botHomIdeal K (n + 1)).quotientGrading
          ((botHomIdeal K (n + 1)).mk_X_mem_quotientGrading l.succ) 1
          (projVar K (n + 1) 0)
          (by rw [one_smul]; exact (botHomIdeal K (n + 1)).mk_X_mem_quotientGrading 0))) =
      MvPolynomial.X 0 := by
  have h0 : l.succ.succAbove 0 = 0 := by simp [Fin.succAbove]
  have h := projChartRingEquiv_awayToSection_succAbove K (n + 1) l.succ 0
  rwa [h0] at h

private lemma chartAwayEquivMvPoly_hyperplane_comm (n : ℕ) (l : Fin (n + 1)) (d : ℕ)
    (x : MvPolynomial (Fin (n + 2)) K ⧸ (botHomIdeal K (n + 1)).toIdeal)
    (hx : x ∈ (botHomIdeal K (n + 1)).quotientGrading (d • 1)) :
    chartAwayEquivMvPoly K n l
        (Away.mk (botHomIdeal K n).quotientGrading ((botHomIdeal K n).mk_X_mem_quotientGrading l) d
          ((projHyperplaneGradedHom K n) x) ((projHyperplaneGradedHom K n).map_mem hx)) =
      polyZeroHeadEval K n (chartAwayEquivMvPoly K (n + 1) l.succ
        (Away.mk (botHomIdeal K (n + 1)).quotientGrading
          ((botHomIdeal K (n + 1)).mk_X_mem_quotientGrading l.succ) d x hx)) := by
  obtain ⟨p, _, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mp hx
  have hmk := away_mk_congr (botHomIdeal K n).quotientGrading
    ((botHomIdeal K n).mk_X_mem_quotientGrading l) (projHyperplaneGradedHom_mk K n p)
    ((projHyperplaneGradedHom K n).map_mem hx)
    (by
      have h := (projHyperplaneGradedHom K n).map_mem hx
      change (projHyperplaneGradedHom K n) (Ideal.Quotient.mk _ p) ∈ _ at h
      rwa [projHyperplaneGradedHom_mk] at h)
  rw [hmk, chartAwayEquivMvPoly_mk, chartAwayEquivMvPoly_mk]
  exact dehomogenize_comp_polyZeroHeadEval K n l p

private lemma projChartRingEquiv_hyperplane_appLE (n : ℕ) (l : Fin (n + 1))
    (a : Γ(Proj (botHomIdeal K (n + 1)).quotientGrading,
      Proj.basicOpen (botHomIdeal K (n + 1)).quotientGrading (projVar K (n + 1) l.succ))) :
    projChartRingEquiv K n l ((Proj.map (projHyperplaneGradedHom K n)
        (HomogeneousIdeal.irrelevant_le_map_of_surjective _
          (surjective_projHyperplaneGradedHom K n))).appLE
        (Proj.basicOpen (botHomIdeal K (n + 1)).quotientGrading (projVar K (n + 1) l.succ))
        (Proj.basicOpen (botHomIdeal K n).quotientGrading (projVar K n l))
        (le_of_eq (by rw [Proj.map_preimage_basicOpen, projHyperplaneGradedHom_coord_succ])) a) =
      polyZeroHeadEval K n (projChartRingEquiv K (n + 1) l.succ a) :=
  map_appLE_eq_of_away (botHomIdeal K (n + 1)).quotientGrading (botHomIdeal K n).quotientGrading
    (projHyperplaneGradedHom K n)
    (HomogeneousIdeal.irrelevant_le_map_of_surjective _ (surjective_projHyperplaneGradedHom K n))
    ((botHomIdeal K (n + 1)).mk_X_mem_quotientGrading l.succ)
    ((botHomIdeal K n).mk_X_mem_quotientGrading l)
    (projHyperplaneGradedHom_coord_succ K n l)
    (le_of_eq (by rw [Proj.map_preimage_basicOpen, projHyperplaneGradedHom_coord_succ]))
    (chartAwayEquivMvPoly K (n + 1) l.succ).toRingHom
    (chartAwayEquivMvPoly K n l).toRingHom
    (polyZeroHeadEval K n).toRingHom
    (chartAwayEquivMvPoly_hyperplane_comm K n l) a

/-- Compatibility of `projHyperplane ℂ n` with the standard affine charts `D₊(X_l)` and
`D₊(X_{l+1})`. -/
theorem projChart_comp_projHyperplane (n : ℕ) (l : Fin (n + 1)) :
    ((kollarChartIso n l).inv ≫ projectiveSpaceChartι ℂ n l) ≫ projHyperplane ℂ n =
      Spec.map (CommRingCat.ofHom (polyZeroHeadEval ℂ n).toRingHom) ≫
        ((kollarChartIso (n + 1) l.succ).inv ≫ projectiveSpaceChartι ℂ (n + 1) l.succ) := by
  have hL : (kollarChartIso n l).inv ≫ projectiveSpaceChartι ℂ n l =
      Spec.map (CommRingCat.ofHom (chartAwayEquivMvPoly ℂ n l).toRingHom) ≫
        Proj.awayι (botHomIdeal ℂ n).quotientGrading (projVar ℂ n l)
          ((botHomIdeal ℂ n).mk_X_mem_quotientGrading l) Nat.one_pos :=
    kollarChartIso_inv_comp_ι n l
  have hR : (kollarChartIso (n + 1) l.succ).inv ≫ projectiveSpaceChartι ℂ (n + 1) l.succ =
      Spec.map (CommRingCat.ofHom (chartAwayEquivMvPoly ℂ (n + 1) l.succ).toRingHom) ≫
        Proj.awayι (botHomIdeal ℂ (n + 1)).quotientGrading (projVar ℂ (n + 1) l.succ)
          ((botHomIdeal ℂ (n + 1)).mk_X_mem_quotientGrading l.succ) Nat.one_pos :=
    kollarChartIso_inv_comp_ι (n + 1) l.succ
  rw [hL, hR]
  change (Spec.map (CommRingCat.ofHom (chartAwayEquivMvPoly ℂ n l).toRingHom) ≫
      Proj.awayι (botHomIdeal ℂ n).quotientGrading (projVar ℂ n l)
        ((botHomIdeal ℂ n).mk_X_mem_quotientGrading l) Nat.one_pos) ≫
      Proj.map (projHyperplaneGradedHom ℂ n) _ = _
  exact awayι_comp_map_eq (botHomIdeal ℂ (n + 1)).quotientGrading (botHomIdeal ℂ n).quotientGrading
    (projHyperplaneGradedHom ℂ n)
    (HomogeneousIdeal.irrelevant_le_map_of_surjective _ (surjective_projHyperplaneGradedHom ℂ n))
    ((botHomIdeal ℂ (n + 1)).mk_X_mem_quotientGrading l.succ)
    ((botHomIdeal ℂ n).mk_X_mem_quotientGrading l)
    (projHyperplaneGradedHom_coord_succ ℂ n l)
    (chartAwayEquivMvPoly ℂ (n + 1) l.succ).toRingHom
    (chartAwayEquivMvPoly ℂ n l).toRingHom
    (polyZeroHeadEval ℂ n).toRingHom fun d x hx ↦ by
      obtain ⟨p, _, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mp hx
      have hmk := away_mk_congr (botHomIdeal ℂ n).quotientGrading
        ((botHomIdeal ℂ n).mk_X_mem_quotientGrading l) (projHyperplaneGradedHom_mk ℂ n p)
        ((projHyperplaneGradedHom ℂ n).map_mem hx)
        (by
          have h := (projHyperplaneGradedHom ℂ n).map_mem hx
          change (projHyperplaneGradedHom ℂ n) (Ideal.Quotient.mk _ p) ∈ _ at h
          rwa [projHyperplaneGradedHom_mk] at h)
      change chartAwayEquivMvPoly ℂ n l _ =
        polyZeroHeadEval ℂ n (chartAwayEquivMvPoly ℂ (n + 1) l.succ _)
      rw [hmk, chartAwayEquivMvPoly_mk, chartAwayEquivMvPoly_mk]
      exact dehomogenize_comp_polyZeroHeadEval ℂ n l p

end AlgebraicHyperplane

/-! ### 3. Analytic coordinate hyperplane `Z₀ = 0` and commuting square -/

section AnalyticHyperplane

open Metric TauCeti.ComplexProjectiveSpace

private noncomputable def sphereConsZero (n : ℕ)
    (v : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :
    sphere (0 : EuclideanSpace ℂ (Fin (n + 2))) 1 :=
  ⟨WithLp.toLp 2 (Fin.cons (α := fun _ ↦ ℂ) (0 : ℂ) v.1.ofLp), by
    rw [mem_sphere_zero_iff_norm]
    have hv : ‖v.1‖ = 1 := mem_sphere_zero_iff_norm.mp v.2
    have hsq : ‖WithLp.toLp 2 (Fin.cons (α := fun _ ↦ ℂ) (0 : ℂ) v.1.ofLp)‖ ^ 2 = ‖v.1‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
      simp
    nlinarith [norm_nonneg (WithLp.toLp 2 (Fin.cons (α := fun _ ↦ ℂ) (0 : ℂ) v.1.ofLp)), hv]⟩

private lemma sphereConsZero_smul (n : ℕ) (c : sphere (0 : ℂ) 1)
    (v : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :
    sphereConsZero n (c • v) = c • sphereConsZero n v := by
  ext j
  refine Fin.cases ?_ (fun _ ↦ rfl) j
  change (0 : ℂ) = c.1 * (0 : ℂ); simp

private lemma continuous_sphereConsZero (n : ℕ) : Continuous (sphereConsZero n) :=
  Continuous.subtype_mk ((PiLp.continuous_toLp 2 (fun _ : Fin (n + 2) ↦ ℂ)).comp
    (continuous_pi fun j ↦ Fin.cases continuous_const
      (fun i ↦ (PiLp.continuous_apply 2 (fun _ : Fin (n + 1) ↦ ℂ) i).comp continuous_subtype_val)
      j)) _

/-- The analytic coordinate hyperplane embedding `ℂℙⁿ → ℂℙⁿ⁺¹` inserting `0` in coordinate `0`. -/
noncomputable def cpnHyperplaneFun (n : ℕ) :
    TauCeti.ComplexProjectiveSpace n → TauCeti.ComplexProjectiveSpace (n + 1) :=
  TauCeti.ComplexProjectiveSpace.lift n (fun v ↦ TauCeti.ComplexProjectiveSpace.mk (n + 1)
    (sphereConsZero n v)) fun c v ↦ by
      rw [sphereConsZero_smul, TauCeti.ComplexProjectiveSpace.mk_smul]

private lemma cpnHyperplaneFun_mk (n : ℕ) (v : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :
    cpnHyperplaneFun n (TauCeti.ComplexProjectiveSpace.mk n v) =
      TauCeti.ComplexProjectiveSpace.mk (n + 1) (sphereConsZero n v) :=
  TauCeti.ComplexProjectiveSpace.lift_mk n _ _ v

lemma cpnHyperplaneFun_notMem_affineOpen_zero (n : ℕ) (p : TauCeti.ComplexProjectiveSpace n) :
    cpnHyperplaneFun n p ∉ affineOpen (0 : Fin (n + 2)) := by
  induction p using TauCeti.ComplexProjectiveSpace.inductionOn with | h v =>
    rw [cpnHyperplaneFun_mk, mk_mem_affineOpen_iff]; simp [sphereConsZero]

lemma cpnHyperplaneFun_mem_affineOpen_succ_iff (n : ℕ) (l : Fin (n + 1))
    (p : TauCeti.ComplexProjectiveSpace n) :
    cpnHyperplaneFun n p ∈ affineOpen l.succ ↔ p ∈ affineOpen l := by
  induction p using TauCeti.ComplexProjectiveSpace.inductionOn with | h v =>
    rw [cpnHyperplaneFun_mk, mk_mem_affineOpen_iff, mk_mem_affineOpen_iff]; simp [sphereConsZero]

/-- On standard affine charts, `cpnHyperplaneFun n` inserts `0` as the first coordinate. -/
@[simp]
theorem cpnHyperplaneFun_affineParam (n : ℕ) (l : Fin (n + 1)) (w : Fin n → ℂ) :
    cpnHyperplaneFun n (affineParam l w) = affineParam l.succ (Fin.cons 0 w) := by
  have hmem : cpnHyperplaneFun n (affineParam l w) ∈ affineOpen l.succ :=
    (cpnHyperplaneFun_mem_affineOpen_succ_iff n l _).mpr (by simp)
  rw [← affineParam_ratio l.succ hmem]
  congr 1; ext j
  refine Fin.cases ?_ (fun i ↦ ?_) j
  · have h0 : l.succ.succAbove 0 = 0 := by simp [Fin.succAbove]
    rw [h0, Fin.cons_zero]
    induction affineParam l w using TauCeti.ComplexProjectiveSpace.inductionOn with | h v =>
      rw [cpnHyperplaneFun_mk, ratio_mk]; simp [sphereConsZero]
  · rw [succAbove_succ_eq_succ_succAbove l i, Fin.cons_succ]
    have hrat : ∀ p : TauCeti.ComplexProjectiveSpace n,
        ratio l.succ (l.succAbove i).succ (cpnHyperplaneFun n p) = ratio l (l.succAbove i) p := by
      intro p
      induction p using TauCeti.ComplexProjectiveSpace.inductionOn with | h v =>
        rw [cpnHyperplaneFun_mk, ratio_mk, ratio_mk]; simp [sphereConsZero]
    rw [hrat, ratio_affineParam, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same, div_one]

theorem continuous_cpnHyperplaneFun (n : ℕ) : Continuous (cpnHyperplaneFun n) := by
  refine (isOpenQuotientMap_mk n).isQuotientMap.continuous_iff.mpr ?_
  have hcomp : cpnHyperplaneFun n ∘ TauCeti.ComplexProjectiveSpace.mk n =
      TauCeti.ComplexProjectiveSpace.mk (n + 1) ∘ sphereConsZero n :=
    funext (cpnHyperplaneFun_mk n)
  rw [hcomp]
  exact (continuous_mk (n + 1)).comp (continuous_sphereConsZero n)

theorem injective_cpnHyperplaneFun (n : ℕ) : Function.Injective (cpnHyperplaneFun n) := by
  intro p q hpq
  induction p using TauCeti.ComplexProjectiveSpace.inductionOn with | h u =>
  induction q using TauCeti.ComplexProjectiveSpace.inductionOn with | h v =>
    rw [cpnHyperplaneFun_mk, cpnHyperplaneFun_mk, mk_eq_mk_iff] at hpq
    obtain ⟨c, hc⟩ := hpq
    refine (mk_eq_mk_iff n u v).mpr ⟨c, Subtype.ext <| by
      ext i; exact congrArg (fun x : sphere (0 : EuclideanSpace ℂ (Fin (n + 2))) 1 ↦
        x.1 i.succ) hc⟩

/-- The analytic hyperplane map `cpnHyperplaneFun n : ℂℙⁿ → ℂℙⁿ⁺¹` is a closed embedding. -/
theorem isClosedEmbedding_cpnHyperplaneFun (n : ℕ) : IsClosedEmbedding (cpnHyperplaneFun n) :=
  (continuous_cpnHyperplaneFun n).isClosedEmbedding (injective_cpnHyperplaneFun n)

/-- Every point of `ℂℙⁿ⁺¹` either lies in `affineOpen 0` or in the range of
`cpnHyperplaneFun n`. -/
theorem mem_affineOpen_zero_or_mem_range_cpnHyperplaneFun (n : ℕ)
    (p : TauCeti.ComplexProjectiveSpace (n + 1)) :
    p ∈ affineOpen (0 : Fin (n + 2)) ∨ p ∈ Set.range (cpnHyperplaneFun n) := by
  induction p using TauCeti.ComplexProjectiveSpace.inductionOn with | h v =>
    by_cases hv0 : v.1 0 = 0
    · right
      let w : EuclideanSpace ℂ (Fin (n + 1)) := WithLp.toLp 2 (fun i : Fin (n + 1) ↦ v.1 i.succ)
      have hw : w ∈ sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 := by
        rw [mem_sphere_zero_iff_norm]
        have hv : ‖v.1‖ = 1 := mem_sphere_zero_iff_norm.mp v.2
        have hsq : ‖w‖ ^ 2 = ‖v.1‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
          conv_rhs => rw [Fin.sum_univ_succ]
          rw [hv0]; simp [w]
        nlinarith [norm_nonneg w, hv]
      refine ⟨TauCeti.ComplexProjectiveSpace.mk n ⟨w, hw⟩, ?_⟩
      rw [cpnHyperplaneFun_mk]; congr 1; ext j
      exact Fin.cases (by simp [sphereConsZero, hv0]) (fun _ ↦ rfl) j
    · exact Or.inl ((mk_mem_affineOpen_iff 0 v).mpr hv0)

/-- `cpnHyperplaneFun n` is `ℂ`-smooth (holomorphic). -/
theorem contMDiff_cpnHyperplaneFun (n : ℕ) :
    ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin (n + 1) → ℂ) ∞ (cpnHyperplaneFun n) := by
  intro p
  obtain ⟨l, hp⟩ := exists_mem_affineOpen p
  let fCons : (Fin n → ℂ) →L[ℂ] (Fin (n + 1) → ℂ) :=
    { toFun := fun w ↦ Fin.cons 0 w
      map_add' := fun _ _ ↦ funext fun j ↦ Fin.cases (by simp) (fun _ ↦ rfl) j
      map_smul' := fun _ _ ↦ funext fun j ↦ Fin.cases (by simp) (fun _ ↦ rfl) j
      cont := continuous_pi fun j ↦ Fin.cases continuous_const (fun i ↦ continuous_apply i) j }
  have hcomp : ContMDiffAt 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin (n + 1) → ℂ) ∞
      (affineParam l.succ ∘ fCons ∘ affineChart l) p :=
    (contMDiff_affineParam l.succ _).comp p
      (fCons.contDiff.contMDiff.contMDiffAt.comp p ((contMDiffOn_affineChart l ∞).contMDiffAt
        ((isOpen_affineOpen l).mem_nhds hp)))
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_affineOpen l).mem_nhds hp] with q hq
  change cpnHyperplaneFun n q = affineParam l.succ (Fin.cons 0 (affineChart l q))
  rw [← cpnHyperplaneFun_affineParam n l (affineChart l q), funext (affineChart_apply l q),
    affineParam_ratio l hq]

/-- The analytic coordinate hyperplane morphism `ℂℙⁿ ⟶ ℂℙⁿ⁺¹` in `LocallyRingedSpace`. -/
@[expose]
noncomputable def cpnHyperplane (n : ℕ) :
    holomorphicLocallyRingedSpace (Fin n → ℂ) (TauCeti.ComplexProjectiveSpace n) ⟶
      holomorphicLocallyRingedSpace (Fin (n + 1) → ℂ) (TauCeti.ComplexProjectiveSpace (n + 1)) :=
  ChartedSpace.locallyRingedSpaceMap (cpnHyperplaneFun n) (contMDiff_cpnHyperplaneFun n)

@[simp]
lemma cpnHyperplane_base_apply (n : ℕ) (p : TauCeti.ComplexProjectiveSpace n) :
    (cpnHyperplane n).base p = cpnHyperplaneFun n p := rfl

/-- The analytic and algebraic hyperplane immersions intertwine `projectiveSpaceComparison`. -/
theorem hyperplaneSquare (n : ℕ) :
    cpnHyperplane n ≫ projectiveSpaceComparison (n + 1) =
      projectiveSpaceComparison n ≫ (projHyperplane ℂ n).toLRSHom := by
  refine holomorphicToScheme_naturality (cpnHyperplaneFun n) (contMDiff_cpnHyperplaneFun n)
    (projHyperplane ℂ n) (cpnToAnalytification n) (continuous_cpnToAnalytification n)
    (contMDiff_evalSection_of_affine_cover (E := Fin n → ℂ) _ _
      (cpnToAnalytification_affine_cover n))
    (cpnToAnalytification (n + 1)) (continuous_cpnToAnalytification (n + 1))
    (contMDiff_evalSection_of_affine_cover (E := Fin (n + 1) → ℂ) _ _
      (cpnToAnalytification_affine_cover (n + 1))) fun p ↦ ?_
  obtain ⟨l, hp⟩ := exists_mem_affineOpen p
  set w := affineChart l p
  have hp_eq : p = affineParam l w := by
    dsimp only [w]
    rw [funext (affineChart_apply l p), affineParam_ratio l hp]
  rw [hp_eq, cpnHyperplaneFun_affineParam, cpnToAnalytification_affineParam,
    cpnToAnalytification_affineParam]
  ext1
  have h1 : (((kollarChartIso n l).inv ≫ projectiveSpaceChartι ℂ n l).analytificationMap
      ((Spec.mvPolynomialAnalytificationHomeomorph ℂ (Fin n)).symm w)).hom ≫
        projHyperplane ℂ n =
      (((Spec.mvPolynomialAnalytificationHomeomorph ℂ (Fin n)).symm w).hom ≫
        Spec.map (CommRingCat.ofHom (polyZeroHeadEval ℂ n).toRingHom)) ≫
        ((kollarChartIso (n + 1) l.succ).inv ≫ projectiveSpaceChartι ℂ (n + 1) l.succ) := by
    rw [Scheme.Hom.analytificationMap_hom, Category.assoc, Category.assoc]
    have hc := projChart_comp_projHyperplane n l
    rw [← Category.assoc ((kollarChartIso n l).inv)]
    exact congrArg (((Spec.mvPolynomialAnalytificationHomeomorph ℂ (Fin n)).symm w).hom ≫ ·) hc
  refine Eq.trans ?_ h1.symm
  rw [Scheme.Hom.analytificationMap_hom]
  congr 1
  rw [Spec.mvPolynomialAnalytificationHomeomorph_symm_apply,
    Spec.mvPolynomialAnalytificationHomeomorph_symm_apply]
  change Spec.map (CommRingCat.ofHom (MvPolynomial.aeval (Fin.cons 0 w)).toRingHom) =
    Spec.map (CommRingCat.ofHom (MvPolynomial.aeval w).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (polyZeroHeadEval ℂ n).toRingHom)
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 2
  apply MvPolynomial.ringHom_ext
  · intro c; simp [polyZeroHeadEval]
  · intro r; exact Fin.cases (by simp [polyZeroHeadEval]) (fun j ↦ by simp [polyZeroHeadEval]) r

/-- Points of the `i`-th analytic chart `affineOpen i` map into the `i`-th algebraic basic open
`projectiveSpaceBasicOpen ℂ n i` under `projectiveSpaceComparison n`. -/
theorem projectiveSpaceComparison_mem_basicOpen {n : ℕ}
    {p : TauCeti.ComplexProjectiveSpace n} {i : Fin (n + 1)}
    (hp : p ∈ TauCeti.ComplexProjectiveSpace.affineOpen i) :
    (projectiveSpaceComparison n).base p ∈ projectiveSpaceBasicOpen ℂ n i := by
  set w := TauCeti.ComplexProjectiveSpace.affineChart i p
  have hp_eq : p = TauCeti.ComplexProjectiveSpace.affineParam i w := by
    dsimp only [w]
    rw [funext (TauCeti.ComplexProjectiveSpace.affineChart_apply i p),
      TauCeti.ComplexProjectiveSpace.affineParam_ratio i hp]
  rw [projectiveSpaceComparison_base_apply, hp_eq, cpnToAnalytification_affineParam]
  let pt := ((Spec.mvPolynomialAnalytificationHomeomorph ℂ (Fin n)).symm w).toScheme
  change ((kollarChartIso n i).inv ≫ projectiveSpaceChartι ℂ n i) pt ∈ _
  rw [Scheme.Hom.comp_apply]
  have hr : projectiveSpaceChartι ℂ n i ((kollarChartIso n i).inv pt) ∈
      (projectiveSpaceChartι ℂ n i).opensRange := Set.mem_range_self _
  rwa [opensRange_projectiveSpaceChartι] at hr

end AnalyticHyperplane

/-! ### 4. Algebraic hyperplane short exact sequence on twisting sheaves -/

section HyperplaneShortExact

variable (K : Type) [Field K]

/-- Multiplication by the homogeneous coordinate `X₀` as a morphism
`𝒪(m - 1) ⟶ 𝒪(m)` on `projectiveSpace K (n + 1)`. -/
noncomputable def mulX0 (n : ℕ) (m : ℤ) :
    twisting K (n + 1) (m - 1) ⟶ twisting K (n + 1) m :=
  mulOneTwistingHom (botHomIdeal K (n + 1)).quotientGrading m
    ⟨projVar K (n + 1) 0, (botHomIdeal K (n + 1)).mk_X_mem_quotientGrading 0⟩

/-- Restriction of sections of `𝒪(m)` to the hyperplane `projHyperplane K n : ℙⁿ ↪ ℙⁿ⁺¹`. -/
noncomputable def resX0 (n : ℕ) (m : ℤ) :
    twisting K (n + 1) m ⟶
      (Scheme.Modules.pushforward (projHyperplane K n)).obj (twisting K n m) :=
  Proj.twistingSheafMap (projHyperplaneGradedHom K n)
    (HomogeneousIdeal.irrelevant_le_map_of_surjective _
      (surjective_projHyperplaneGradedHom K n)) m

private lemma mulX0_comp_resX0_proj (n : ℕ) (m : ℤ) :
    mulOneTwistingHom (botHomIdeal K (n + 1)).quotientGrading m
        ⟨projVar K (n + 1) 0, (botHomIdeal K (n + 1)).mk_X_mem_quotientGrading 0⟩ ≫
      Proj.twistingSheafMap (projHyperplaneGradedHom K n)
        (HomogeneousIdeal.irrelevant_le_map_of_surjective _
          (surjective_projHyperplaneGradedHom K n)) m = 0 :=
  mulOneTwistingHom_comp_map (botHomIdeal K (n + 1)).quotientGrading
    (botHomIdeal K n).quotientGrading (projHyperplaneGradedHom K n)
    (HomogeneousIdeal.irrelevant_le_map_of_surjective _ (surjective_projHyperplaneGradedHom K n))
    m ⟨projVar K (n + 1) 0, (botHomIdeal K (n + 1)).mk_X_mem_quotientGrading 0⟩
    (projHyperplaneGradedHom_coord_zero K n)

lemma mulX0_comp_resX0 (n : ℕ) (m : ℤ) : mulX0 K n m ≫ resX0 K n m = 0 :=
  mulX0_comp_resX0_proj K n m

/-- The algebraic hyperplane short complex `𝒪(m - 1) --(·X₀)--> 𝒪(m) --(res)--> j_* 𝒪_{ℙⁿ}(m)` on
`projectiveSpace K (n + 1)`. -/
@[expose]
noncomputable def hyperplaneShortComplex (n : ℕ) (m : ℤ) :
    ShortComplex (projectiveSpace K (n + 1)).Modules :=
  ShortComplex.mk (mulX0 K n m) (resX0 K n m) (mulX0_comp_resX0 K n m)

/-- First object of `hyperplaneShortComplex`. -/
@[simp]
lemma hyperplaneShortComplex_X₁ (n : ℕ) (m : ℤ) :
    (hyperplaneShortComplex K n m).X₁ = twisting K (n + 1) (m - 1) := rfl

/-- Second object of `hyperplaneShortComplex`. -/
@[simp]
lemma hyperplaneShortComplex_X₂ (n : ℕ) (m : ℤ) :
    (hyperplaneShortComplex K n m).X₂ = twisting K (n + 1) m := rfl

/-- Third object of `hyperplaneShortComplex`. -/
@[simp]
lemma hyperplaneShortComplex_X₃ (n : ℕ) (m : ℤ) :
    (hyperplaneShortComplex K n m).X₃ =
      (Scheme.Modules.pushforward (projHyperplane K n)).obj (twisting K n m) := rfl

/-- First morphism of `hyperplaneShortComplex`. -/
@[simp]
lemma hyperplaneShortComplex_f (n : ℕ) (m : ℤ) :
    (hyperplaneShortComplex K n m).f = mulX0 K n m := rfl

/-- Second morphism of `hyperplaneShortComplex`. -/
@[simp]
lemma hyperplaneShortComplex_g (n : ℕ) (m : ℤ) :
    (hyperplaneShortComplex K n m).g = resX0 K n m := rfl

private lemma hyperplane_chart_inj (n : ℕ) (l : Fin (n + 1)) :
    Function.Injective (· * Proj.awayToSection (botHomIdeal K (n + 1)).quotientGrading
      (projVar K (n + 1) l.succ)
      (Away.mk (botHomIdeal K (n + 1)).quotientGrading
        ((botHomIdeal K (n + 1)).mk_X_mem_quotientGrading l.succ) 1 (projVar K (n + 1) 0)
        (by rw [one_smul]; exact (botHomIdeal K (n + 1)).mk_X_mem_quotientGrading 0))) :=
  injective_mul_of_ringEquiv (projChartRingEquiv K (n + 1) l.succ)
    (projChartRingEquiv_awayToSection_coordZero K n l)
    fun _ _ ↦ mul_right_cancel₀ (MvPolynomial.X_ne_zero (R := K) (0 : Fin (n + 1)))

private lemma hyperplane_chart_surj (n : ℕ) (l : Fin (n + 1)) :
    Function.Surjective ((Proj.map (projHyperplaneGradedHom K n)
      (HomogeneousIdeal.irrelevant_le_map_of_surjective _
        (surjective_projHyperplaneGradedHom K n))).appLE
      (Proj.basicOpen (botHomIdeal K (n + 1)).quotientGrading (projVar K (n + 1) l.succ))
      (Proj.basicOpen (botHomIdeal K n).quotientGrading (projVar K n l))
      (le_of_eq (by rw [Proj.map_preimage_basicOpen, projHyperplaneGradedHom_coord_succ]))) := by
  intro b
  obtain ⟨P, hP⟩ := surjective_polyZeroHeadEval K n (projChartRingEquiv K n l b)
  refine ⟨(projChartRingEquiv K (n + 1) l.succ).symm P, (projChartRingEquiv K n l).injective ?_⟩
  rw [projChartRingEquiv_hyperplane_appLE, RingEquiv.apply_symm_apply, hP]

private lemma hyperplane_chart_ker (n : ℕ) (l : Fin (n + 1))
    (a : Γ(Proj (botHomIdeal K (n + 1)).quotientGrading,
      Proj.basicOpen (botHomIdeal K (n + 1)).quotientGrading (projVar K (n + 1) l.succ)))
    (ha : (Proj.map (projHyperplaneGradedHom K n)
      (HomogeneousIdeal.irrelevant_le_map_of_surjective _
        (surjective_projHyperplaneGradedHom K n))).appLE
      (Proj.basicOpen (botHomIdeal K (n + 1)).quotientGrading (projVar K (n + 1) l.succ))
      (Proj.basicOpen (botHomIdeal K n).quotientGrading (projVar K n l))
      (le_of_eq (by rw [Proj.map_preimage_basicOpen, projHyperplaneGradedHom_coord_succ])) a = 0) :
    ∃ b, b * Proj.awayToSection (botHomIdeal K (n + 1)).quotientGrading
      (projVar K (n + 1) l.succ)
      (Away.mk (botHomIdeal K (n + 1)).quotientGrading
        ((botHomIdeal K (n + 1)).mk_X_mem_quotientGrading l.succ) 1 (projVar K (n + 1) 0)
        (by rw [one_smul]; exact (botHomIdeal K (n + 1)).mk_X_mem_quotientGrading 0)) = a :=
  ker_mul_of_ringEquiv (projChartRingEquiv K (n + 1) l.succ) (projChartRingEquiv K n l)
    ((Proj.map (projHyperplaneGradedHom K n)
      (HomogeneousIdeal.irrelevant_le_map_of_surjective _
        (surjective_projHyperplaneGradedHom K n))).appLE
      (Proj.basicOpen (botHomIdeal K (n + 1)).quotientGrading (projVar K (n + 1) l.succ))
      (Proj.basicOpen (botHomIdeal K n).quotientGrading (projVar K n l))
      (le_of_eq (by rw [Proj.map_preimage_basicOpen, projHyperplaneGradedHom_coord_succ])))
    (polyZeroHeadEval K n)
    (projChartRingEquiv_hyperplane_appLE K n l)
    (projChartRingEquiv_awayToSection_coordZero K n l)
    (fun p hp ↦ (ker_polyZeroHeadEval K n p).mp hp) a ha

private lemma shortExact_hyperplaneShortComplex_proj (n : ℕ) (m : ℤ) :
    (ShortComplex.mk
      (mulOneTwistingHom (botHomIdeal K (n + 1)).quotientGrading m
        ⟨projVar K (n + 1) 0, (botHomIdeal K (n + 1)).mk_X_mem_quotientGrading 0⟩)
      (Proj.twistingSheafMap (projHyperplaneGradedHom K n)
        (HomogeneousIdeal.irrelevant_le_map_of_surjective _
          (surjective_projHyperplaneGradedHom K n)) m)
      (mulOneTwistingHom_comp_map (botHomIdeal K (n + 1)).quotientGrading
        (botHomIdeal K n).quotientGrading (projHyperplaneGradedHom K n)
        (HomogeneousIdeal.irrelevant_le_map_of_surjective _
          (surjective_projHyperplaneGradedHom K n)) m
        ⟨projVar K (n + 1) 0, (botHomIdeal K (n + 1)).mk_X_mem_quotientGrading 0⟩
        (projHyperplaneGradedHom_coord_zero K n))).ShortExact :=
  shortExact_mulOneTwistingHom_twistingSheafMap
    (botHomIdeal K (n + 1)).quotientGrading (botHomIdeal K n).quotientGrading
    (projHyperplaneGradedHom K n) (surjective_projHyperplaneGradedHom K n)
    (HomogeneousIdeal.irrelevant_le_map_of_surjective _ (surjective_projHyperplaneGradedHom K n)) m
    (fun k ↦ ⟨projVar K (n + 1) k, (botHomIdeal K (n + 1)).mk_X_mem_quotientGrading k⟩)
    (fun l ↦ ⟨projVar K n l, (botHomIdeal K n).mk_X_mem_quotientGrading l⟩)
    (projHyperplaneGradedHom_coord_zero K n) (projHyperplaneGradedHom_coord_succ K n)
    (botHomIdeal K (n + 1)).iSup_basicOpen_eq_top
    (hyperplane_chart_inj K n) (hyperplane_chart_surj K n) (hyperplane_chart_ker K n)

/-- The hyperplane sequence `0 → 𝒪(m - 1) → 𝒪(m) → j_* 𝒪_{ℙⁿ}(m) → 0` is short exact in
`(projectiveSpace K (n + 1)).Modules`. -/
theorem shortExact_hyperplaneShortComplex (n : ℕ) (m : ℤ) :
    (hyperplaneShortComplex K n m).ShortExact :=
  shortExact_hyperplaneShortComplex_proj K n m

/-- Multiplication by the `i`-th homogeneous coordinate `Xᵢ` as a morphism
`𝒪(m - 1) ⟶ 𝒪(m)` on `projectiveSpace K n`. -/
noncomputable def mulCoord (n : ℕ) (m : ℤ) (i : Fin (n + 1)) :
    twisting K n (m - 1) ⟶ twisting K n m :=
  mulOneTwistingHom (botHomIdeal K n).quotientGrading m
    ⟨projVar K n i, (botHomIdeal K n).mk_X_mem_quotientGrading i⟩

@[simp]
lemma mulX0_eq_mulCoord (n : ℕ) (m : ℤ) : mulX0 K n m = mulCoord K (n + 1) m 0 := by rfl

private lemma mono_mulCoord_proj (n : ℕ) (m : ℤ) (i : Fin (n + 1)) :
    Mono (mulOneTwistingHom (botHomIdeal K n).quotientGrading m
      ⟨projVar K n i, (botHomIdeal K n).mk_X_mem_quotientGrading i⟩) := by
  refine mono_mulOneTwistingHom_of_cover (botHomIdeal K n).quotientGrading m
    ⟨projVar K n i, (botHomIdeal K n).mk_X_mem_quotientGrading i⟩
    (fun k ↦ ⟨projVar K n k, (botHomIdeal K n).mk_X_mem_quotientGrading k⟩)
    (botHomIdeal K n).iSup_basicOpen_eq_top fun k ↦ ?_
  by_cases hki : i = k
  · exact Or.inl (congrArg (projVar K n) hki.symm)
  · right
    obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq hki
    have hvar : projChartRingEquiv K n k
        (Proj.awayToSection (botHomIdeal K n).quotientGrading (projVar K n k)
          (Away.mk (botHomIdeal K n).quotientGrading ((botHomIdeal K n).mk_X_mem_quotientGrading k)
            1 (projVar K n i)
            (by rw [one_smul]; exact (botHomIdeal K n).mk_X_mem_quotientGrading i))) =
        MvPolynomial.X r := by
      subst hr
      exact projChartRingEquiv_awayToSection_succAbove K n k r
    exact injective_mul_of_ringEquiv (projChartRingEquiv K n k) hvar
      fun _ _ ↦ mul_right_cancel₀ (MvPolynomial.X_ne_zero (R := K) r)

/-- Multiplication by any homogeneous coordinate `Xᵢ` is a monomorphism `𝒪(m - 1) ⟶ 𝒪(m)`. -/
theorem mono_mulCoord (n : ℕ) (m : ℤ) (i : Fin (n + 1)) : Mono (mulCoord K n m i) :=
  mono_mulCoord_proj K n m i

/-- On every open `W ≤ D₊(Xᵢ)`, multiplication by `Xᵢ` is bijective on sections of twisting
sheaves. -/
theorem bijective_mulCoord_app_of_le (n : ℕ) (m : ℤ) (i : Fin (n + 1))
    (W : (projectiveSpace K n).Opens) (hW : W ≤ projectiveSpaceBasicOpen K n i) :
    Function.Bijective ((mulCoord K n m i).app W) :=
  bijective_mulOneTwistingHom_app_of_le (botHomIdeal K n).quotientGrading m
    ⟨projVar K n i, (botHomIdeal K n).mk_X_mem_quotientGrading i⟩ W hW

/-- Standard chart generator of `𝒪(m)` over the basic open `D₊(Xᵢ)` on `projectiveSpace ℂ n`. -/
noncomputable def twistingChartGen (n : ℕ) (m : ℤ) (i : Fin (n + 1)) :
    Γ(twisting ℂ n m, projectiveSpaceBasicOpen ℂ n i) :=
  Proj.twistingSheaf.chartGenerator m (projVar ℂ n i)
    ((botHomIdeal ℂ n).mk_X_mem_quotientGrading i)
    (Proj.basicOpen (botHomIdeal ℂ n).quotientGrading (projVar ℂ n i)) le_rfl

/-- The affine coordinate function `X₀ / X_{l+1}` on the chart `D₊(X_{l+1})` of `ℙⁿ⁺¹_ℂ`. -/
noncomputable def coordZeroRatioSection (n : ℕ) (l : Fin (n + 1)) :
    Γ(projectiveSpace ℂ (n + 1), projectiveSpaceBasicOpen ℂ (n + 1) l.succ) :=
  Proj.awayToSection (botHomIdeal ℂ (n + 1)).quotientGrading (projVar ℂ (n + 1) l.succ)
    (Away.mk (botHomIdeal ℂ (n + 1)).quotientGrading
      ((botHomIdeal ℂ (n + 1)).mk_X_mem_quotientGrading l.succ) 1
      (projVar ℂ (n + 1) 0)
      (by rw [one_smul]; exact (botHomIdeal ℂ (n + 1)).mk_X_mem_quotientGrading 0))

private lemma unitIsoTwistingSheafZero_app_one_proj (n : ℕ) (i : Fin (n + 1)) :
    Scheme.Modules.Hom.app
        (Proj.unitIsoTwistingSheafZero (𝒜 := (botHomIdeal ℂ n).quotientGrading)).hom
        (Proj.basicOpen (botHomIdeal ℂ n).quotientGrading (projVar ℂ n i))
        (1 : Γ(Proj (botHomIdeal ℂ n).quotientGrading,
          Proj.basicOpen (botHomIdeal ℂ n).quotientGrading (projVar ℂ n i))) =
      Proj.twistingSheaf.chartGenerator 0 (projVar ℂ n i)
        ((botHomIdeal ℂ n).mk_X_mem_quotientGrading i)
        (Proj.basicOpen (botHomIdeal ℂ n).quotientGrading (projVar ℂ n i)) le_rfl := by
  refine Proj.twistingSheaf.ext fun x ↦ ?_
  obtain ⟨x, hx⟩ := x
  let x0 : Proj.basicOpen (botHomIdeal ℂ n).quotientGrading (projVar ℂ n i) := ⟨x, hx⟩
  change Localization.mk (1 : _) (1 : _) =
    (Proj.twistingSheaf.chartGenerator 0 (projVar ℂ n i)
      ((botHomIdeal ℂ n).mk_X_mem_quotientGrading i)
      (Proj.basicOpen (botHomIdeal ℂ n).quotientGrading (projVar ℂ n i)) le_rfl).1 x0
  rw [Proj.twistingSheaf.chartGenerator_apply]
  simp [Localization.mk_one]

lemma unitIsoTwistingSheafZero_app_one (n : ℕ) (i : Fin (n + 1)) :
    Scheme.Modules.Hom.app
        (Proj.unitIsoTwistingSheafZero (𝒜 := (botHomIdeal ℂ n).quotientGrading)).hom
        (projectiveSpaceBasicOpen ℂ n i)
        (1 : Γ(projectiveSpace ℂ n, projectiveSpaceBasicOpen ℂ n i)) =
      twistingChartGen n 0 i :=
  unitIsoTwistingSheafZero_app_one_proj n i

private lemma mulCoord_app_twistingChartGen_self_proj (n : ℕ) (m : ℤ) (i : Fin (n + 1)) :
    (mulOneTwistingHom (botHomIdeal ℂ n).quotientGrading m
        ⟨projVar ℂ n i, (botHomIdeal ℂ n).mk_X_mem_quotientGrading i⟩).app
        (Proj.basicOpen (botHomIdeal ℂ n).quotientGrading (projVar ℂ n i))
        (Proj.twistingSheaf.chartGenerator (m - 1) (projVar ℂ n i)
          ((botHomIdeal ℂ n).mk_X_mem_quotientGrading i)
          (Proj.basicOpen (botHomIdeal ℂ n).quotientGrading (projVar ℂ n i)) le_rfl) =
      Proj.twistingSheaf.chartGenerator m (projVar ℂ n i)
        ((botHomIdeal ℂ n).mk_X_mem_quotientGrading i)
        (Proj.basicOpen (botHomIdeal ℂ n).quotientGrading (projVar ℂ n i)) le_rfl :=
  mulOneTwistingHom_app_chartGen_self (botHomIdeal ℂ n).quotientGrading m
    ⟨projVar ℂ n i, (botHomIdeal ℂ n).mk_X_mem_quotientGrading i⟩
    (Proj.basicOpen (botHomIdeal ℂ n).quotientGrading (projVar ℂ n i)) le_rfl

private lemma app_eq_of_heq {X : Scheme} {F G F' G' : X.Modules} {U : X.Opens}
    (φ : F ⟶ G) (s : Γ(F, U)) (t : Γ(G, U)) (hF : F = F') (hG : G = G')
    (φ' : F' ⟶ G') (hφ : HEq φ φ') (s' : Γ(F', U)) (hs : HEq s s')
    (t' : Γ(G', U)) (ht : HEq t t') (h : φ'.app U s' = t') :
    φ.app U s = t := by
  subst hF; subst hG; cases hφ; cases hs; cases ht; exact h

private lemma heq_smul_of_heq {X : Scheme} {G G' : X.Modules} {U : X.Opens}
    (hG : G = G') {a : Γ(X, U)} {t : Γ(G, U)} {t' : Γ(G', U)} (ht : HEq t t') :
    HEq (a • t) (a • t') := by
  subst hG; cases ht; rfl

private lemma twisting_eq_botHomIdeal (n : ℕ) (m : ℤ) :
    twisting ℂ n m = Proj.twistingSheaf (botHomIdeal ℂ n).quotientGrading m :=
  rfl

lemma mulCoord_app_twistingChartGen_self (n : ℕ) (m : ℤ) (i : Fin (n + 1)) :
    (mulCoord ℂ n m i).app (projectiveSpaceBasicOpen ℂ n i) (twistingChartGen n (m - 1) i) =
      twistingChartGen n m i :=
  app_eq_of_heq (mulCoord ℂ n m i) (twistingChartGen n (m - 1) i) (twistingChartGen n m i)
    (twisting_eq_botHomIdeal n (m - 1)) (twisting_eq_botHomIdeal n m)
    (mulOneTwistingHom (botHomIdeal ℂ n).quotientGrading m
      ⟨projVar ℂ n i, (botHomIdeal ℂ n).mk_X_mem_quotientGrading i⟩)
    HEq.rfl _ HEq.rfl _ HEq.rfl
    (mulCoord_app_twistingChartGen_self_proj n m i)

private lemma mulX0_app_twistingChartGen_succ_proj (n : ℕ) (m : ℤ) (l : Fin (n + 1)) :
    (mulOneTwistingHom (botHomIdeal ℂ (n + 1)).quotientGrading m
        ⟨projVar ℂ (n + 1) 0, (botHomIdeal ℂ (n + 1)).mk_X_mem_quotientGrading 0⟩).app
        (Proj.basicOpen (botHomIdeal ℂ (n + 1)).quotientGrading (projVar ℂ (n + 1) l.succ))
        (Proj.twistingSheaf.chartGenerator (m - 1) (projVar ℂ (n + 1) l.succ)
          ((botHomIdeal ℂ (n + 1)).mk_X_mem_quotientGrading l.succ)
          (Proj.basicOpen (botHomIdeal ℂ (n + 1)).quotientGrading (projVar ℂ (n + 1) l.succ))
          le_rfl) =
      Proj.awayToSection (botHomIdeal ℂ (n + 1)).quotientGrading (projVar ℂ (n + 1) l.succ)
          (Away.mk (botHomIdeal ℂ (n + 1)).quotientGrading
            ((botHomIdeal ℂ (n + 1)).mk_X_mem_quotientGrading l.succ) 1
            (projVar ℂ (n + 1) 0)
            (by rw [one_smul]; exact (botHomIdeal ℂ (n + 1)).mk_X_mem_quotientGrading 0)) •
        Proj.twistingSheaf.chartGenerator m (projVar ℂ (n + 1) l.succ)
          ((botHomIdeal ℂ (n + 1)).mk_X_mem_quotientGrading l.succ)
          (Proj.basicOpen (botHomIdeal ℂ (n + 1)).quotientGrading (projVar ℂ (n + 1) l.succ))
          le_rfl :=
  mulOneTwistingHom_app_chartGen_other (botHomIdeal ℂ (n + 1)).quotientGrading m
    ⟨projVar ℂ (n + 1) 0, (botHomIdeal ℂ (n + 1)).mk_X_mem_quotientGrading 0⟩
    ⟨projVar ℂ (n + 1) l.succ, (botHomIdeal ℂ (n + 1)).mk_X_mem_quotientGrading l.succ⟩

lemma mulX0_app_twistingChartGen_succ (n : ℕ) (m : ℤ) (l : Fin (n + 1)) :
    (mulX0 ℂ n m).app (projectiveSpaceBasicOpen ℂ (n + 1) l.succ)
        (twistingChartGen (n + 1) (m - 1) l.succ) =
      coordZeroRatioSection n l • twistingChartGen (n + 1) m l.succ :=
  app_eq_of_heq (mulX0 ℂ n m) (twistingChartGen (n + 1) (m - 1) l.succ)
    (coordZeroRatioSection n l • twistingChartGen (n + 1) m l.succ)
    (twisting_eq_botHomIdeal (n + 1) (m - 1)) (twisting_eq_botHomIdeal (n + 1) m)
    (mulOneTwistingHom (botHomIdeal ℂ (n + 1)).quotientGrading m
      ⟨projVar ℂ (n + 1) 0, (botHomIdeal ℂ (n + 1)).mk_X_mem_quotientGrading 0⟩)
    HEq.rfl _ HEq.rfl _
    (heq_smul_of_heq (twisting_eq_botHomIdeal (n + 1) m)
      (HEq.rfl : HEq (twistingChartGen (n + 1) m l.succ)
        (Proj.twistingSheaf.chartGenerator m (projVar ℂ (n + 1) l.succ)
          ((botHomIdeal ℂ (n + 1)).mk_X_mem_quotientGrading l.succ)
          (Proj.basicOpen (botHomIdeal ℂ (n + 1)).quotientGrading (projVar ℂ (n + 1) l.succ))
          le_rfl)))
    (mulX0_app_twistingChartGen_succ_proj n m l)

lemma resX0_app_twistingChartGen_succ (n : ℕ) (m : ℤ) (l : Fin (n + 1)) :
    (twisting ℂ n m).presheaf.map
        (eqToHom (projHyperplane_preimage_basicOpen_succ ℂ n l).symm).op
        ((resX0 ℂ n m).app (projectiveSpaceBasicOpen ℂ (n + 1) l.succ)
          (twistingChartGen (n + 1) m l.succ)) =
      twistingChartGen n m l :=
  twistingSheafMap_app_chartGenerator (botHomIdeal ℂ (n + 1)).quotientGrading
    (botHomIdeal ℂ n).quotientGrading (projHyperplaneGradedHom ℂ n)
    (HomogeneousIdeal.irrelevant_le_map_of_surjective _ (surjective_projHyperplaneGradedHom ℂ n)) m
    ⟨projVar ℂ (n + 1) l.succ, (botHomIdeal ℂ (n + 1)).mk_X_mem_quotientGrading l.succ⟩
    ⟨projVar ℂ n l, (botHomIdeal ℂ n).mk_X_mem_quotientGrading l⟩
    (projHyperplaneGradedHom_coord_succ ℂ n l)

/-- Evaluating the algebraic coordinate `X₀ / X_{l+1}` on the analytic chart `affineParam l.succ`
recovers the `0`-th complex affine coordinate `v 0`. -/
theorem cpnComparison_coordZeroRatio_apply (n : ℕ) (l : Fin (n + 1)) (v : Fin (n + 1) → ℂ) :
    let ι₂ := projectiveSpaceComparison (n + 1)
    let U := projectiveSpaceBasicOpen ℂ (n + 1) l.succ
    let hp : TauCeti.ComplexProjectiveSpace.affineParam l.succ v ∈ (Opens.map ι₂.base).obj U :=
      projectiveSpaceComparison_mem_basicOpen (by simp)
    (ι₂.c.app (op U) (coordZeroRatioSection n l)).val ⟨_, hp⟩ = v 0 := by
  intro ι₂ U hp
  have hval := holomorphicToScheme_c_app_apply (E := Fin (n + 1) → ℂ)
    (cpnToAnalytification (n + 1)) (continuous_cpnToAnalytification (n + 1))
    (contMDiff_evalSection_of_affine_cover (E := Fin (n + 1) → ℂ) _ _
      (cpnToAnalytification_affine_cover (n + 1)))
    U (coordZeroRatioSection n l) ⟨_, hp⟩
  refine hval.trans ?_
  let g := (kollarChartIso (n + 1) l.succ).inv ≫ projectiveSpaceChartι ℂ (n + 1) l.succ
  let p0 := (Spec.mvPolynomialAnalytificationHomeomorph ℂ (Fin (n + 1))).symm v
  have hpt : cpnToAnalytification (n + 1) (TauCeti.ComplexProjectiveSpace.affineParam l.succ v) =
      g.analytificationMap p0 := cpnToAnalytification_affineParam (n + 1) l.succ v
  have hpre : g ⁻¹ᵁ U = ⊤ := by
    change ((kollarChartIso (n + 1) l.succ).inv ≫
      projectiveSpaceChartι ℂ (n + 1) l.succ) ⁻¹ᵁ U = ⊤
    rw [Scheme.Hom.comp_preimage]
    have hι : projectiveSpaceChartι ℂ (n + 1) l.succ ⁻¹ᵁ U = ⊤ :=
      (projectiveSpaceBasicOpen ℂ (n + 1) l.succ).ι_preimage_self
    rw [hι]; rfl
  have hp0U : (g.analytificationMap p0).toScheme ∈ U := by
    have hp' : (cpnToAnalytification (n + 1) _).toScheme ∈ U := hp
    rwa [hpt] at hp'
  have heq1 : ∀ (q₁ q₂ : Scheme.Analytification ℂ (projectiveSpace ℂ (n + 1)))
      (_ : q₁ = q₂) (h1 : ⊤ ≤ q₁.hom ⁻¹ᵁ U) (h2 : ⊤ ≤ q₂.hom ⁻¹ᵁ U),
      q₁.evalSection U h1 (coordZeroRatioSection n l) =
      q₂.evalSection U h2 (coordZeroRatioSection n l) := by
    rintro q _ rfl _ _; rfl
  refine (heq1 _ _ hpt _
    (Scheme.Analytification.top_le_preimage_iff_toScheme_mem.mpr hp0U)).trans ?_
  refine (Scheme.Hom.evalSection_analytificationMap g p0 U
    (Scheme.Analytification.top_le_preimage_iff_toScheme_mem.mpr hp0U)
    (coordZeroRatioSection n l)).trans ?_
  have hres := Scheme.Analytification.evalSection_res (le_of_eq hpre.symm) p0
    (Scheme.Analytification.top_le_preimage_iff_toScheme_mem.mpr (Set.mem_univ _))
    (Scheme.Analytification.top_le_preimage_iff_toScheme_mem.mpr hp0U)
    (g.app U (coordZeroRatioSection n l))
  rw [← hres, Scheme.Analytification.evalSection_top]
  have happ : (Spec (.of (MvPolynomial (Fin (n + 1)) ℂ))).presheaf.map
        (homOfLE (le_of_eq hpre.symm)).op (g.app U (coordZeroRatioSection n l)) =
      (Scheme.ΓSpecIso (.of (MvPolynomial (Fin (n + 1)) ℂ))).inv (MvPolynomial.X 0) := by
    let 𝒜 := (botHomIdeal ℂ (n + 1)).quotientGrading
    let f := projVar ℂ (n + 1) l.succ
    have hf := (botHomIdeal ℂ (n + 1)).mk_X_mem_quotientGrading l.succ
    let a : Away 𝒜 f := Away.mk 𝒜 hf 1 (projVar ℂ (n + 1) 0)
      (by rw [one_smul]; exact (botHomIdeal ℂ (n + 1)).mk_X_mem_quotientGrading 0)
    have hspec := specMap_comp_awayι_appLE_awayToSection 𝒜 hf
      (chartAwayEquivMvPoly ℂ (n + 1) l.succ).toRingHom
      (kollarChartIso_inv_comp_ι (n + 1) l.succ) hpre a
    refine hspec.trans ?_
    change (Scheme.ΓSpecIso (.of (MvPolynomial (Fin (n + 1)) ℂ))).inv
      (chartAwayEquivMvPoly ℂ (n + 1) l.succ a) = _
    congr 1
    rw [chartAwayEquivMvPoly_mk]
    have h0 : (0 : Fin (n + 2)) = l.succ.succAbove 0 := by simp [Fin.succAbove]
    rw [h0, TauCeti.dehomogenize_X, Fin.insertNth_apply_succAbove]
  rw [happ, ← Spec.analytificationEquivAlgHom_apply]
  dsimp only [p0]
  rw [Spec.mvPolynomialAnalytificationHomeomorph_symm_apply, Equiv.apply_symm_apply,
    MvPolynomial.aeval_eq_eval, MvPolynomial.eval_X]

end HyperplaneShortExact

end AlgebraicGeometry.Kollar
