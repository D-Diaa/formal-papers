module

public import PaperLib.AlgebraicGeometry.AbelianVariety.MulDegree.CurvePencil
public import PaperLib.AlgebraicGeometry.AbelianVariety.MulDegree.CurveCube
public import PaperLib.AlgebraicGeometry.AbelianVariety.MulDegree.ProjectiveModel
public import PaperLib.AlgebraicGeometry.AbelianVariety.MulDegree.ProductLocalization
public import PaperLib.AlgebraicGeometry.AbelianVariety.MulDegree.AmpleBundle
public import PaperLib.AlgebraicGeometry.AbelianVariety.MulDegree.MultiplicationVolume
public import PaperLib.AlgebraicGeometry.AbelianVariety.MulDegree.LinearProjection
import Mathlib.AlgebraicGeometry.Fiber
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.ResidueField
import TauCeti.AlgebraicGeometry.AbelianVariety.DimensionZero
import TauCeti.AlgebraicGeometry.AbelianVariety.MorphismGroup
import TauCeti.AlgebraicGeometry.RationalPoint.Basic
import TauCeti.AlgebraicGeometry.RationalPoint.Image

/-!
# Theorem of the Cube and Mumford's Multiplication-by-`n` Degree Theorem

This module completes the pure-proof under standard Lean axioms of the **Theorem of the Cube**
(`forall_satisfiesCubeIdentity_of_isAlgClosed`) for every line-bundle class `L` on an abelian
variety `A` over an algebraically closed field `K`, and assembles the full proof of **Mumford's
multiplication-by-`n` degree theorem** (`isIsogeny_and_degree_mulBy_proof`) over an arbitrary
field `K`.

## Proof strategy

* `dim A = 0`: `A` is a zero object, so every homomorphism into `A` is trivial.
* `dim A = 1`: `A` is itself a smooth proper geometrically integral curve over `K`, so
  `theoremOfTheCube_curve` applies directly.
* `dim A ≥ 2`: take a centered normal projective model `φ : X ⟶ A`
  (`exists_normal_projective_model_centered`), embed `X ↪ ℙᴺ` centered at `x₀`
  (`exists_centered_projSpace_embedding`), and form the smooth geometrically integral curve pencil
  `p : 𝒞 ⟶ B` (`exists_smooth_curve_pencil`). Base-changing to `T = B ×_K (A ×_K A)`, every
  closed-point fibre factors through a smooth proper curve slice `C_b ×_K (A ×_K A)` where
  `theoremOfTheCube_curve` trivializes the cube defect. The unified curve-family seesaw principle
  (`seesaw_of_curveFamily_of_section`) trivializes the pullback to `𝒞 ×_K (A ×_K A)`. Pulling back
  along the birational section `s_A : U_A ⟶ 𝒞` on a nonempty open `U_A ⊆ A` and applying smooth
  divisor localization (`lineBundleClass_eq_one_of_trivial_on_open_and_section_prod`) gives
  `cubeDefect A L = 1`.
* Finally, combine base change to `AlgebraicClosure K`
  (`isIsogeny_and_degree_mulBy_of_algebraicClosure`), existence of a symmetric ample cube-satisfying
  bundle (`exists_symmetric_isAmple_of_forall_satisfiesCubeIdentity`), and asymptotic volume
  scaling (`isIsogeny_and_degree_mulBy_of_isAmple_of_satisfiesCubeIdentity`).

## Main declarations

* `TauCeti.AlgebraicGeometry.AbelianVariety.forall_satisfiesCubeIdentity_of_isAlgClosed`: every
  line-bundle class on an abelian variety over an algebraically closed field satisfies the
  universal cube identity.
* `TauCeti.AlgebraicGeometry.AbelianVariety.isIsogeny_and_degree_mulBy_proof`: pure-proof under
  standard Lean axioms of
  Mumford's multiplication-by-`n` degree theorem over an arbitrary field `K`.
-/

public section

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry Opposite TopologicalSpace
open TauCeti.AlgebraicGeometry
open scoped TauCeti.AlgebraicGeometry.AbelianVariety
open scoped TauCeti.AlgebraicGeometry.AbelianVariety.Hom

namespace TauCeti.AlgebraicGeometry.AbelianVariety

universe u

noncomputable section

section CubeCoordinateHelpers

variable {K : Type u} [Field K]

private lemma toSchemeHom_prod_fst (A B : AbelianVariety K) :
    Hom.toSchemeHom (prod.fst A B) =
      eqToHom (prod_toScheme A B) ≫ pullback.fst A.toOver.hom B.toOver.hom := by
  have h := congrArg Over.Hom.left (prod.toOverHom_fst A B)
  simp only [Over.comp_left, Over.eqToHom_left, CartesianMonoidalCategory.fst] at h
  exact h

private lemma toSchemeHom_prod_snd (A B : AbelianVariety K) :
    Hom.toSchemeHom (prod.snd A B) =
      eqToHom (prod_toScheme A B) ≫ pullback.snd A.toOver.hom B.toOver.hom := by
  have h := congrArg Over.Hom.left (prod.toOverHom_snd A B)
  simp only [Over.comp_left, Over.eqToHom_left, CartesianMonoidalCategory.snd] at h
  exact h

private lemma prod_toOver_hom_eq (A B : AbelianVariety K) :
    (prod A B).toOver.hom =
      eqToHom (prod_toScheme A B) ≫ pullback.fst A.toOver.hom B.toOver.hom ≫ A.toOver.hom := by
  have h := Over.w (eqToHom (prod_toOver A B))
  rw [Over.tensorObj_hom, Over.eqToHom_left] at h
  exact h.symm

private lemma hom_ext_cube (A : AbelianVariety K) {S : Scheme.{u}}
    {f g : S ⟶ (prod (prod A A) A).toScheme}
    (h1 : f ≫ Hom.toSchemeHom (cubeProj₁ A) = g ≫ Hom.toSchemeHom (cubeProj₁ A))
    (h2 : f ≫ Hom.toSchemeHom (cubeProj₂ A) = g ≫ Hom.toSchemeHom (cubeProj₂ A))
    (h3 : f ≫ Hom.toSchemeHom (cubeProj₃ A) = g ≫ Hom.toSchemeHom (cubeProj₃ A)) :
    f = g := by
  rw [← cancel_mono (eqToHom (prod_toScheme (prod A A) A))]
  apply pullback.hom_ext
  · rw [← cancel_mono (eqToHom (prod_toScheme A A))]
    apply pullback.hom_ext
    · simpa only [cubeProj₁_def, Hom.toSchemeHom_comp, toSchemeHom_prod_fst, Category.assoc]
        using h1
    · simpa only [cubeProj₂_def, Hom.toSchemeHom_comp, toSchemeHom_prod_fst, toSchemeHom_prod_snd,
        Category.assoc] using h2
  · simpa only [cubeProj₃_def, toSchemeHom_prod_snd, Category.assoc] using h3

/-- Canonical isomorphism `A ×_K (A ×_K A) ≅ (A ×_K A) ×_K A` placing the first factor in
`cubeProj₃ A` and the second factor `A ×_K A` in `(cubeProj₁ A, cubeProj₂ A)`. -/
private def cubeSwapIso (A : AbelianVariety K) :
    pullback A.toOver.hom (pullback.fst A.toOver.hom A.toOver.hom ≫ A.toOver.hom) ≅
      (prod (prod A A) A).toScheme := by
  let pA2 := pullback.fst A.toOver.hom A.toOver.hom ≫ A.toOver.hom
  let e₂ : pullback A.toOver.hom A.toOver.hom ≅ (prod A A).toScheme :=
    eqToIso (prod_toScheme A A).symm
  have he₂_over : e₂.hom ≫ (prod A A).toOver.hom = pA2 := by
    dsimp only [e₂, pA2]
    rw [prod_toOver_hom_eq A A, eqToIso.hom, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  have he₂_inv_over : e₂.inv ≫ pA2 = (prod A A).toOver.hom := by
    rw [← he₂_over, Iso.inv_hom_id_assoc]
  let e_map : pullback pA2 A.toOver.hom ≅ pullback (prod A A).toOver.hom A.toOver.hom :=
    { hom := pullback.map pA2 A.toOver.hom (prod A A).toOver.hom A.toOver.hom
        e₂.hom (𝟙 A.toScheme) (𝟙 (Spec (.of K))) (by rw [Category.comp_id, he₂_over]) (by simp)
      inv := pullback.map (prod A A).toOver.hom A.toOver.hom pA2 A.toOver.hom
        e₂.inv (𝟙 A.toScheme) (𝟙 (Spec (.of K))) (by rw [Category.comp_id, he₂_inv_over]) (by simp)
      hom_inv_id := by apply pullback.hom_ext <;> simp
      inv_hom_id := by apply pullback.hom_ext <;> simp }
  exact (pullbackSymmetry A.toOver.hom pA2) ≪≫ e_map ≪≫ eqToIso (prod_toScheme (prod A A) A).symm

private lemma cubeSwapIso_hom_proj₁ (A : AbelianVariety K) :
    (cubeSwapIso A).hom ≫ Hom.toSchemeHom (cubeProj₁ A) =
      pullback.snd A.toOver.hom (pullback.fst A.toOver.hom A.toOver.hom ≫ A.toOver.hom) ≫
        pullback.fst A.toOver.hom A.toOver.hom := by
  dsimp only [cubeSwapIso]
  rw [cubeProj₁_def, Hom.toSchemeHom_comp, toSchemeHom_prod_fst (prod A A) A,
    toSchemeHom_prod_fst A A]
  simp only [Iso.trans_hom, eqToIso.hom, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp, pullback.lift_fst_assoc, pullbackSymmetry_hom_comp_fst_assoc]

private lemma cubeSwapIso_hom_proj₂ (A : AbelianVariety K) :
    (cubeSwapIso A).hom ≫ Hom.toSchemeHom (cubeProj₂ A) =
      pullback.snd A.toOver.hom (pullback.fst A.toOver.hom A.toOver.hom ≫ A.toOver.hom) ≫
        pullback.snd A.toOver.hom A.toOver.hom := by
  dsimp only [cubeSwapIso]
  rw [cubeProj₂_def, Hom.toSchemeHom_comp, toSchemeHom_prod_fst (prod A A) A,
    toSchemeHom_prod_snd A A]
  simp only [Iso.trans_hom, eqToIso.hom, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp, pullback.lift_fst_assoc, pullbackSymmetry_hom_comp_fst_assoc]

private lemma cubeSwapIso_hom_proj₃ (A : AbelianVariety K) :
    (cubeSwapIso A).hom ≫ Hom.toSchemeHom (cubeProj₃ A) =
      pullback.fst A.toOver.hom (pullback.fst A.toOver.hom A.toOver.hom ≫ A.toOver.hom) := by
  dsimp only [cubeSwapIso]
  rw [cubeProj₃_def, toSchemeHom_prod_snd (prod A A) A]
  simp only [Iso.trans_hom, eqToIso.hom, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp, pullback.lift_snd, Category.comp_id, pullbackSymmetry_hom_comp_snd]

/-- The swapped cube defect on `A ×_K (A ×_K A)` is trivial along all three coordinate faces
`{0} × A × A`, `A × {0} × A`, `A × A × {0}`, as well as along the axis `A × {(0, 0)}`. -/
private lemma pullback_cubeSwap_faces (A : AbelianVariety K) (L : LineBundleClass A.toScheme) :
    let pA2 : pullback A.toOver.hom A.toOver.hom ⟶ Spec (.of K) :=
      pullback.fst A.toOver.hom A.toOver.hom ≫ A.toOver.hom
    let Θ : LineBundleClass (pullback A.toOver.hom pA2) :=
      LineBundleClass.pullback (cubeSwapIso A).hom (cubeDefect A L)
    LineBundleClass.pullback
      (pullback.lift (pA2 ≫ A.zeroSection) (𝟙 (pullback A.toOver.hom A.toOver.hom)) (by
        rw [Category.assoc, A.zeroSection_comp_toOver_hom, Category.comp_id, Category.id_comp]))
      Θ = 1 ∧
    LineBundleClass.pullback
      (pullback.map A.toOver.hom A.toOver.hom A.toOver.hom pA2 (𝟙 A.toScheme)
        (pullback.lift (A.toOver.hom ≫ A.zeroSection) (𝟙 A.toScheme) (by
          rw [Category.assoc, A.zeroSection_comp_toOver_hom, Category.comp_id, Category.id_comp]))
        (𝟙 (Spec (.of K))) (by simp) (by simp [pA2, A.zeroSection_comp_toOver_hom]))
      Θ = 1 ∧
    LineBundleClass.pullback
      (pullback.map A.toOver.hom A.toOver.hom A.toOver.hom pA2 (𝟙 A.toScheme)
        (pullback.lift (𝟙 A.toScheme) (A.toOver.hom ≫ A.zeroSection) (by
          rw [Category.assoc, A.zeroSection_comp_toOver_hom, Category.comp_id, Category.id_comp]))
        (𝟙 (Spec (.of K))) (by simp) (by simp [pA2]))
      Θ = 1 ∧
    LineBundleClass.pullback
      (pullback.lift (𝟙 A.toScheme)
        (A.toOver.hom ≫ pullback.lift A.zeroSection A.zeroSection rfl)
        (by simp [pA2, A.zeroSection_comp_toOver_hom]))
      Θ = 1 := by
  intro pA2 Θ
  let e₂ : pullback A.toOver.hom A.toOver.hom ≅ (prod A A).toScheme :=
    eqToIso (prod_toScheme A A).symm
  have he₂_over : e₂.hom ≫ (prod A A).toOver.hom = pA2 := by
    dsimp only [e₂, pA2]
    rw [prod_toOver_hom_eq A A, eqToIso.hom, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  have he₂_fst :
      e₂.hom ≫ Hom.toSchemeHom (prod.fst A A) = pullback.fst A.toOver.hom A.toOver.hom := by
    dsimp only [e₂]
    rw [toSchemeHom_prod_fst, eqToIso.hom, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  have he₂_snd :
      e₂.hom ≫ Hom.toSchemeHom (prod.snd A A) = pullback.snd A.toOver.hom A.toOver.hom := by
    dsimp only [e₂]
    rw [toSchemeHom_prod_snd, eqToIso.hom, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Face 1: `{0} × (A × A)`
    let i₁ := pullback.lift (pA2 ≫ A.zeroSection) (𝟙 (pullback A.toOver.hom A.toOver.hom)) (by
      rw [Category.assoc, A.zeroSection_comp_toOver_hom, Category.comp_id, Category.id_comp])
    have hi₁ : i₁ ≫ (cubeSwapIso A).hom =
        e₂.hom ≫ Hom.toSchemeHom (prod.lift (prod.lift (prod.fst A A) (prod.snd A A)) 1) := by
      apply hom_ext_cube
      · rw [Category.assoc, cubeSwapIso_hom_proj₁, ← Category.assoc, pullback.lift_snd,
          Category.id_comp, Category.assoc, ← Hom.toSchemeHom_comp, lift_cubeProj₁, he₂_fst]
      · rw [Category.assoc, cubeSwapIso_hom_proj₂, ← Category.assoc, pullback.lift_snd,
          Category.id_comp, Category.assoc, ← Hom.toSchemeHom_comp, lift_cubeProj₂, he₂_snd]
      · rw [Category.assoc, cubeSwapIso_hom_proj₃, pullback.lift_fst, Category.assoc e₂.hom,
          ← Hom.toSchemeHom_comp, lift_cubeProj₃, Hom.toSchemeHom_one, ← Category.assoc, he₂_over]
    dsimp only [Θ]
    rw [LineBundleClass.pullback_comp, hi₁, ← LineBundleClass.pullback_comp,
      pullback_lift_cubeDefect]
    simp
  · -- Face 2: `A × ({0} × A)`
    let i₂ := pullback.map A.toOver.hom A.toOver.hom A.toOver.hom pA2 (𝟙 A.toScheme)
      (pullback.lift (A.toOver.hom ≫ A.zeroSection) (𝟙 A.toScheme) (by
        rw [Category.assoc, A.zeroSection_comp_toOver_hom, Category.comp_id, Category.id_comp]))
      (𝟙 (Spec (.of K))) (by simp) (by simp [pA2, A.zeroSection_comp_toOver_hom])
    have hi₂ : i₂ ≫ (cubeSwapIso A).hom =
        e₂.hom ≫ Hom.toSchemeHom (prod.lift (prod.lift 1 (prod.snd A A)) (prod.fst A A)) := by
      apply hom_ext_cube
      · rw [Category.assoc, cubeSwapIso_hom_proj₁, ← Category.assoc, pullback.lift_snd,
          Category.assoc, pullback.lift_fst, Category.assoc e₂.hom, ← Hom.toSchemeHom_comp,
          lift_cubeProj₁, Hom.toSchemeHom_one, ← Category.assoc e₂.hom, he₂_over]
        dsimp only [pA2]
        rw [← Category.assoc, pullback.condition, Category.assoc]
      · rw [Category.assoc, cubeSwapIso_hom_proj₂, ← Category.assoc, pullback.lift_snd,
          Category.assoc, pullback.lift_snd, Category.comp_id, Category.assoc,
          ← Hom.toSchemeHom_comp, lift_cubeProj₂, he₂_snd]
      · rw [Category.assoc, cubeSwapIso_hom_proj₃, pullback.lift_fst, Category.comp_id,
          Category.assoc, ← Hom.toSchemeHom_comp, lift_cubeProj₃, he₂_fst]
    dsimp only [Θ]
    rw [LineBundleClass.pullback_comp, hi₂, ← LineBundleClass.pullback_comp,
      pullback_lift_cubeDefect]
    simp
  · -- Face 3: `A × (A × {0})`
    let i₃ := pullback.map A.toOver.hom A.toOver.hom A.toOver.hom pA2 (𝟙 A.toScheme)
      (pullback.lift (𝟙 A.toScheme) (A.toOver.hom ≫ A.zeroSection) (by
        rw [Category.assoc, A.zeroSection_comp_toOver_hom, Category.comp_id, Category.id_comp]))
      (𝟙 (Spec (.of K))) (by simp) (by simp [pA2])
    have hi₃ : i₃ ≫ (cubeSwapIso A).hom =
        e₂.hom ≫ Hom.toSchemeHom (prod.lift (prod.lift (prod.snd A A) 1) (prod.fst A A)) := by
      apply hom_ext_cube
      · rw [Category.assoc, cubeSwapIso_hom_proj₁, ← Category.assoc, pullback.lift_snd,
          Category.assoc, pullback.lift_fst, Category.comp_id, Category.assoc,
          ← Hom.toSchemeHom_comp, lift_cubeProj₁, he₂_snd]
      · rw [Category.assoc, cubeSwapIso_hom_proj₂, ← Category.assoc, pullback.lift_snd,
          Category.assoc, pullback.lift_snd, Category.assoc e₂.hom, ← Hom.toSchemeHom_comp,
          lift_cubeProj₂, Hom.toSchemeHom_one, ← Category.assoc e₂.hom, he₂_over]
        dsimp only [pA2]
        rw [← Category.assoc, pullback.condition, Category.assoc]
      · rw [Category.assoc, cubeSwapIso_hom_proj₃, pullback.lift_fst, Category.comp_id,
          Category.assoc, ← Hom.toSchemeHom_comp, lift_cubeProj₃, he₂_fst]
    dsimp only [Θ]
    rw [LineBundleClass.pullback_comp, hi₃, ← LineBundleClass.pullback_comp,
      pullback_lift_cubeDefect]
    simp
  · -- Axis: `A × {(0, 0)}`
    let s₀ : A.toScheme ⟶ pullback A.toOver.hom pA2 :=
      pullback.lift (𝟙 A.toScheme)
      (A.toOver.hom ≫ pullback.lift A.zeroSection A.zeroSection rfl)
      (by simp [pA2, A.zeroSection_comp_toOver_hom])
    have hs₀ : s₀ ≫ (cubeSwapIso A).hom =
        Hom.toSchemeHom (prod.lift (prod.lift (1 : A ⟶ A) 1) (𝟙 A)) := by
      apply hom_ext_cube
      · rw [Category.assoc, cubeSwapIso_hom_proj₁, ← Category.assoc, pullback.lift_snd,
          Category.assoc, pullback.lift_fst, ← Hom.toSchemeHom_comp, lift_cubeProj₁,
          Hom.toSchemeHom_one]
      · rw [Category.assoc, cubeSwapIso_hom_proj₂, ← Category.assoc, pullback.lift_snd,
          Category.assoc, pullback.lift_snd, ← Hom.toSchemeHom_comp, lift_cubeProj₂,
          Hom.toSchemeHom_one]
      · rw [Category.assoc, cubeSwapIso_hom_proj₃, pullback.lift_fst, ← Hom.toSchemeHom_comp,
          lift_cubeProj₃, Hom.toSchemeHom_id]
    dsimp only [Θ]
    rw [LineBundleClass.pullback_comp, hs₀, pullback_lift_cubeDefect]
    simp

/-- Pulling back the swapped cube defect `Θ` along `g × id_{A × A} : C ×_K (A ×_K A) ⟶
A ×_K (A ×_K A)` for any `K`-morphism `g : C ⟶ A` sending a `K`-rational point `c₀` to
`A.zeroSection` yields a bundle trivial on all three slices, hence trivial when `C` is a smooth
proper geometrically integral curve over an algebraically closed field `K`. -/
private lemma pullback_cubeSwap_eq_one_on_curve [IsAlgClosed K]
    (A : AbelianVariety K) (L : LineBundleClass A.toScheme)
    {C : Scheme.{u}} [C.Over (Spec (.of K))]
    [C.IsCurveOver K] [∀ z : C, IsRegularLocalRing (C.presheaf.stalk z)]
    [GeometricallyIntegral (C ↘ Spec (.of K))]
    {c₀ : Spec (.of K) ⟶ C} (hc₀ : c₀ ≫ (C ↘ Spec (.of K)) = 𝟙 (Spec (.of K)))
    (g : C ⟶ A.toScheme) (hg_over : g ≫ A.toOver.hom = C ↘ Spec (.of K))
    (hg_c₀ : c₀ ≫ g = A.zeroSection) :
    let pA2 : pullback A.toOver.hom A.toOver.hom ⟶ Spec (.of K) :=
      pullback.fst A.toOver.hom A.toOver.hom ≫ A.toOver.hom
    LineBundleClass.pullback
      (pullback.map (C ↘ Spec (.of K)) pA2 A.toOver.hom pA2 g
        (𝟙 (pullback A.toOver.hom A.toOver.hom)) (𝟙 (Spec (.of K)))
        (by rw [Category.comp_id, hg_over]) (by simp))
      (LineBundleClass.pullback (cubeSwapIso A).hom (cubeDefect A L)) = 1 := by
  intro pA2
  let Θ : LineBundleClass (pullback A.toOver.hom pA2) :=
    LineBundleClass.pullback (cubeSwapIso A).hom (cubeDefect A L)
  obtain ⟨hf₁, hf₂, hf₃, -⟩ := pullback_cubeSwap_faces A L
  let gA2 := pullback.map (C ↘ Spec (.of K)) pA2 A.toOver.hom pA2 g
    (𝟙 (pullback A.toOver.hom A.toOver.hom)) (𝟙 (Spec (.of K)))
    (by rw [Category.comp_id, hg_over]) (by simp)
  have h1 : LineBundleClass.pullback
      (pullback.lift (pA2 ≫ c₀) (𝟙 (pullback A.toOver.hom A.toOver.hom)) (by
        rw [Category.assoc, hc₀, Category.comp_id, Category.id_comp]))
      (LineBundleClass.pullback gA2 Θ) = 1 := by
    rw [LineBundleClass.pullback_comp]
    have hcomp : pullback.lift (pA2 ≫ c₀) (𝟙 (pullback A.toOver.hom A.toOver.hom)) (by
          rw [Category.assoc, hc₀, Category.comp_id, Category.id_comp]) ≫ gA2 =
        pullback.lift (pA2 ≫ A.zeroSection) (𝟙 (pullback A.toOver.hom A.toOver.hom)) (by
          rw [Category.assoc, A.zeroSection_comp_toOver_hom,
            Category.comp_id, Category.id_comp]) := by
      apply pullback.hom_ext
      · simp [gA2, hg_c₀]
      · simp [gA2]
    rw [hcomp]; exact hf₁
  have h2 : LineBundleClass.pullback
      (pullback.map (C ↘ Spec (.of K)) A.toOver.hom (C ↘ Spec (.of K)) pA2 (𝟙 C)
        (pullback.lift (A.toOver.hom ≫ A.zeroSection) (𝟙 A.toScheme) (by
          rw [Category.assoc, A.zeroSection_comp_toOver_hom, Category.comp_id, Category.id_comp]))
        (𝟙 (Spec (.of K))) (by simp) (by simp [pA2, A.zeroSection_comp_toOver_hom]))
      (LineBundleClass.pullback gA2 Θ) = 1 := by
    rw [LineBundleClass.pullback_comp]
    let gA := pullback.map (C ↘ Spec (.of K)) A.toOver.hom A.toOver.hom A.toOver.hom g
      (𝟙 A.toScheme) (𝟙 (Spec (.of K))) (by rw [Category.comp_id, hg_over]) (by simp)
    have hcomp :
        pullback.map (C ↘ Spec (.of K)) A.toOver.hom (C ↘ Spec (.of K)) pA2 (𝟙 C)
          (pullback.lift (A.toOver.hom ≫ A.zeroSection) (𝟙 A.toScheme) (by
            rw [Category.assoc, A.zeroSection_comp_toOver_hom, Category.comp_id, Category.id_comp]))
          (𝟙 (Spec (.of K))) (by simp) (by simp [pA2, A.zeroSection_comp_toOver_hom]) ≫ gA2 =
        gA ≫ pullback.map A.toOver.hom A.toOver.hom A.toOver.hom pA2 (𝟙 A.toScheme)
          (pullback.lift (A.toOver.hom ≫ A.zeroSection) (𝟙 A.toScheme) (by
            rw [Category.assoc, A.zeroSection_comp_toOver_hom, Category.comp_id, Category.id_comp]))
          (𝟙 (Spec (.of K))) (by simp) (by simp [pA2, A.zeroSection_comp_toOver_hom]) := by
      apply pullback.hom_ext <;> simp [gA2, gA]
    rw [hcomp, ← LineBundleClass.pullback_comp, hf₂, LineBundleClass.pullback_one]
  have h3 : LineBundleClass.pullback
      (pullback.map (C ↘ Spec (.of K)) A.toOver.hom (C ↘ Spec (.of K)) pA2 (𝟙 C)
        (pullback.lift (𝟙 A.toScheme) (A.toOver.hom ≫ A.zeroSection) (by
          rw [Category.assoc, A.zeroSection_comp_toOver_hom, Category.comp_id, Category.id_comp]))
        (𝟙 (Spec (.of K))) (by simp) (by simp [pA2]))
      (LineBundleClass.pullback gA2 Θ) = 1 := by
    rw [LineBundleClass.pullback_comp]
    let gA := pullback.map (C ↘ Spec (.of K)) A.toOver.hom A.toOver.hom A.toOver.hom g
      (𝟙 A.toScheme) (𝟙 (Spec (.of K))) (by rw [Category.comp_id, hg_over]) (by simp)
    have hcomp :
        pullback.map (C ↘ Spec (.of K)) A.toOver.hom (C ↘ Spec (.of K)) pA2 (𝟙 C)
          (pullback.lift (𝟙 A.toScheme) (A.toOver.hom ≫ A.zeroSection) (by
            rw [Category.assoc, A.zeroSection_comp_toOver_hom, Category.comp_id, Category.id_comp]))
          (𝟙 (Spec (.of K))) (by simp) (by simp [pA2]) ≫ gA2 =
        gA ≫ pullback.map A.toOver.hom A.toOver.hom A.toOver.hom pA2 (𝟙 A.toScheme)
          (pullback.lift (𝟙 A.toScheme) (A.toOver.hom ≫ A.zeroSection) (by
            rw [Category.assoc, A.zeroSection_comp_toOver_hom, Category.comp_id, Category.id_comp]))
          (𝟙 (Spec (.of K))) (by simp) (by simp [pA2]) := by
      apply pullback.hom_ext <;> simp [gA2, gA]
    rw [hcomp, ← LineBundleClass.pullback_comp, hf₃, LineBundleClass.pullback_one]
  have : IsProper (A.toScheme ↘ Spec (.of K)) := by change IsProper A.toOver.hom; infer_instance
  have : Smooth (A.toScheme ↘ Spec (.of K)) := by change Smooth A.toOver.hom; infer_instance
  have : GeometricallyIntegral (A.toScheme ↘ Spec (.of K)) := by
    change GeometricallyIntegral A.toOver.hom; infer_instance
  exact theoremOfTheCube_curve (K := K) (C := C) (Y := A.toScheme) (Z := A.toScheme)
    hc₀ A.zeroSection_comp_toOver_hom A.zeroSection_comp_toOver_hom
    (LineBundleClass.pullback gA2 Θ) h1 h2 h3

end CubeCoordinateHelpers

section CubeTheoremMain

/-- **Theorem of the Cube** over an algebraically closed field: every line-bundle class `L` on an
abelian variety `A` over an algebraically closed field `K` satisfies the universal cube identity
`cubeDefect A L = 1`. -/
theorem forall_satisfiesCubeIdentity_of_isAlgClosed {K : Type u} [Field K] [IsAlgClosed K]
    (A : AbelianVariety K) (L : LineBundleClass A.toScheme) :
    SatisfiesCubeIdentity A L := by
  let g : ℕ := Module.finrank K A.TangentSpace
  have hdimA : A.dim = (g : WithBot ℕ∞) := (finrank_tangentSpace_eq_dim A).symm
  -- Case 1: `g = 0`.
  by_cases hg0 : g = 0
  · rw [satisfiesCubeIdentity_iff_mumfordCommutator_mul_left]
    intro B f₁ f₂ h
    have hdim0 : A.dim = 0 := by rw [hdimA, hg0]; rfl
    have hzero : IsZero A := (isZero_iff_dim_eq_zero A).mpr hdim0
    rw [hzero.eq_of_tgt (f₁ * f₂) 1, hzero.eq_of_tgt f₁ 1, hzero.eq_of_tgt f₂ 1]
    simp
  -- Setup `A2 = A ×_K A` and `Θ = (cubeSwapIso A)^* (cubeDefect A L)`.
  let A2 : Scheme.{u} := pullback A.toOver.hom A.toOver.hom
  let pA2 : A2 ⟶ Spec (.of K) := pullback.fst A.toOver.hom A.toOver.hom ≫ A.toOver.hom
  let _ : A2.Over (Spec (.of K)) := ⟨pA2⟩
  let Θ : LineBundleClass (pullback A.toOver.hom pA2) :=
    LineBundleClass.pullback (cubeSwapIso A).hom (cubeDefect A L)
  suffices hΘ : Θ = 1 by
    rw [satisfiesCubeIdentity_iff]
    rw [← LineBundleClass.pullback_id (cubeDefect A L), ← (cubeSwapIso A).inv_hom_id,
      ← LineBundleClass.pullback_comp]
    change LineBundleClass.pullback (cubeSwapIso A).inv Θ = 1
    rw [hΘ, LineBundleClass.pullback_one]
  -- Case 2: `g = 1`.
  by_cases hg1 : g = 1
  · have : IsProper (A.toScheme ↘ Spec (.of K)) := by change IsProper A.toOver.hom; infer_instance
    have : GeometricallyIntegral (A.toScheme ↘ Spec (.of K)) := by
      change GeometricallyIntegral A.toOver.hom; infer_instance
    have hdim1 : topologicalKrullDim A.toScheme = 1 := by rw [← A.dim_def, hdimA, hg1]; rfl
    have : A.toScheme.IsCurveOver K :=
      (Scheme.isCurveOver_iff (k := K)).mpr ⟨inferInstance, inferInstance, hdim1⟩
    have : ∀ z : A.toScheme, IsRegularLocalRing (A.toScheme.presheaf.stalk z) :=
      isRegularLocalRing_stalk_of_smooth A.toOver.hom
    have h1 := pullback_cubeSwap_eq_one_on_curve A L (C := A.toScheme)
      A.zeroSection_comp_toOver_hom (𝟙 A.toScheme) (Category.id_comp _) (Category.comp_id _)
    have hid : pullback.map A.toOver.hom pA2 A.toOver.hom pA2 (𝟙 A.toScheme) (𝟙 A2)
        (𝟙 (Spec (.of K))) (by simp) (by simp) =
        𝟙 (pullback A.toOver.hom pA2) := by
      apply pullback.hom_ext <;> simp
    change LineBundleClass.pullback
      (pullback.map A.toOver.hom pA2 A.toOver.hom pA2 (𝟙 A.toScheme) (𝟙 A2)
        (𝟙 (Spec (.of K))) (by simp) (by simp)) Θ = 1 at h1
    rw [hid, LineBundleClass.pullback_id] at h1
    exact h1
  -- Case 3: `g ≥ 2`.
  have hg2 : 2 ≤ g := by omega
  -- Step 1: Centered normal projective model `φ : X ⟶ A` and centered embedding `i_X : X ↪ ℙᴺ`.
  obtain ⟨X, hX_over, φ, W, x₀, hX_proj, hX_int, hX_norm, hX_lnoeth, hX_prop,
    hφ_over, h0_W, hiso_W, hx₀_φ, hx₀_over, hx₀_reg, hdim_X⟩ :=
    exists_normal_projective_model_centered A
  have : AlgebraicGeometry.IsNoetherian X := by
    have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace (X ↘ Spec (.of K))
    exact ⟨⟩
  obtain ⟨N, i_X, hiX_cl, hiX_over, hx₀_emb⟩ := exists_centered_projSpace_embedding x₀ hx₀_over
  -- Step 2: Smooth geometrically integral curve pencil `p : 𝒞 ⟶ B`.
  obtain ⟨B, hB_over, hB_int, hB_noeth, hB_sm, hB_ne,
    𝒞, h𝒞_over, h𝒞_int, h𝒞_noeth, p, hp_over, hp_prop, hp_sm, hp_gi,
    σ, f, hf_over, π, hπ_fin, U_X, hUX_ne, s_X,
    hσ_p, hσ_f, hπ_snd, hsX_f, hfib⟩ :=
    exists_smooth_curve_pencil hg2 i_X x₀ hx₀_over hx₀_emb hx₀_reg hdim_X
  -- Step 3: Base change `p : 𝒞 ⟶ B` to `T := B ×_K A2`, `𝒞_T := 𝒞 ×_K A2`.
  let e₂ : A2 ≅ (prod A A).toScheme := eqToIso (prod_toScheme A A).symm
  have he₂_over : e₂.hom ≫ (prod A A).toOver.hom = pA2 := by
    dsimp only [e₂, pA2]
    rw [prod_toOver_hom_eq A A, eqToIso.hom, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  have hpA2_prop : IsProper pA2 := by
    rw [← he₂_over]; infer_instance
  have hpA2_sm : Smooth pA2 := by
    rw [← he₂_over]; infer_instance
  have hpA2_gi : GeometricallyIntegral pA2 := by
    have hpb : IsPullback e₂.hom pA2 (prod A A).toOver.hom (𝟙 (Spec (.of K))) :=
      IsPullback.of_horiz_isIso ⟨by rw [he₂_over, Category.comp_id]⟩
    exact MorphismProperty.of_isPullback hpb inferInstance
  have hA2_noeth : AlgebraicGeometry.IsNoetherian A2 := by
    have : IsLocallyNoetherian A2 := LocallyOfFiniteType.isLocallyNoetherian pA2
    have : CompactSpace A2 := QuasiCompact.compactSpace_of_compactSpace pA2
    exact ⟨⟩
  let T : Scheme.{u} := pullback (B ↘ Spec (.of K)) pA2
  let p_B : T ⟶ B := pullback.fst (B ↘ Spec (.of K)) pA2
  let p_A2 : T ⟶ A2 := pullback.snd (B ↘ Spec (.of K)) pA2
  let _ : T.Over (Spec (.of K)) := ⟨p_B ≫ (B ↘ Spec (.of K))⟩
  have hT_sm : Smooth (T ↘ Spec (.of K)) := by
    change Smooth (p_B ≫ (B ↘ Spec (.of K))); infer_instance
  have hT_lnoeth : IsLocallyNoetherian T :=
    LocallyOfFiniteType.isLocallyNoetherian (T ↘ Spec (.of K))
  have hT_red : IsReduced T := by
    have : IsRegular T := ⟨fun t ↦ isRegularLocalRing_stalk_of_smooth (T ↘ Spec (.of K)) t⟩
    have : IsNormalScheme T := inferInstance
    infer_instance
  have hpB_prop : IsProper p_B := inferInstance
  let 𝒞_T : Scheme.{u} := pullback (𝒞 ↘ Spec (.of K)) pA2
  let p_T : 𝒞_T ⟶ T :=
    pullback.map (𝒞 ↘ Spec (.of K)) pA2 (B ↘ Spec (.of K)) pA2 p (𝟙 A2) (𝟙 (Spec (.of K)))
      (by rw [Category.comp_id, hp_over.comp_over]) (by simp)
  have hpb_pT : IsPullback (pullback.fst (𝒞 ↘ Spec (.of K)) pA2) p_T p p_B := by
    have hcomp : p_T ≫ p_A2 = pullback.snd (𝒞 ↘ Spec (.of K)) pA2 := by
      dsimp only [p_T, p_A2]; simp
    have houter : IsPullback (pullback.fst (𝒞 ↘ Spec (.of K)) pA2) (p_T ≫ p_A2)
        (p ≫ (B ↘ Spec (.of K))) pA2 := by
      rw [hcomp, hp_over.comp_over]
      exact IsPullback.of_hasPullback (𝒞 ↘ Spec (.of K)) pA2
    exact houter.of_bot (pullback.lift_fst _ _ _).symm
      (IsPullback.of_hasPullback (B ↘ Spec (.of K)) pA2)
  have hpT_flat : Flat p_T := MorphismProperty.of_isPullback hpb_pT inferInstance
  have hpT_gi : GeometricallyIntegral p_T := MorphismProperty.of_isPullback hpb_pT hp_gi
  have hInt_T : ∀ t : T, IsIntegral (p_T.fiber t) := fun t ↦ by
    have : GeometricallyIntegral (p_T.fiberToSpecResidueField t) :=
      MorphismProperty.of_isPullback (IsPullback.of_hasPullback p_T (T.fromSpecResidueField t))
        hpT_gi
    exact GeometricallyIntegral.isIntegral_of_subsingleton (p_T.fiberToSpecResidueField t)
  have hσ_over : σ ≫ (𝒞 ↘ Spec (.of K)) = B ↘ Spec (.of K) := by
    rw [← hp_over.comp_over, ← Category.assoc, hσ_p, Category.id_comp]
  let σ_T : T ⟶ 𝒞_T :=
    pullback.map (B ↘ Spec (.of K)) pA2 (𝒞 ↘ Spec (.of K)) pA2 σ (𝟙 A2) (𝟙 (Spec (.of K)))
      (by rw [Category.comp_id, hσ_over]) (by simp)
  have hσT_pT : σ_T ≫ p_T = 𝟙 T := by
    apply pullback.hom_ext
    · dsimp only [σ_T, p_T]; simp [hσ_p]
    · dsimp only [σ_T, p_T]; simp
  -- Finite projection `π_T : 𝒞_T ⟶ ℙ¹_K ×_K T`.
  let P1T := pullback (projectiveLine K ↘ Spec (.of K)) (T ↘ Spec (.of K))
  let P1B := pullback (projectiveLine K ↘ Spec (.of K)) (B ↘ Spec (.of K))
  let jP_T : P1T ⟶ P1B :=
    pullback.map (projectiveLine K ↘ Spec (.of K)) (T ↘ Spec (.of K))
      (projectiveLine K ↘ Spec (.of K)) (B ↘ Spec (.of K))
      (𝟙 (projectiveLine K)) p_B (𝟙 (Spec (.of K))) (by simp) (by simp; rfl)
  have hpb_jPT : IsPullback jP_T
      (pullback.snd (projectiveLine K ↘ Spec (.of K)) (T ↘ Spec (.of K)))
      (pullback.snd (projectiveLine K ↘ Spec (.of K)) (B ↘ Spec (.of K))) p_B := by
    refine IsPullback.of_right
      (h₁₂ := pullback.fst (projectiveLine K ↘ Spec (.of K)) (B ↘ Spec (.of K)))
      ?_ (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback _ _)
    have hfst : jP_T ≫ pullback.fst (projectiveLine K ↘ Spec (.of K)) (B ↘ Spec (.of K)) =
        pullback.fst (projectiveLine K ↘ Spec (.of K)) (T ↘ Spec (.of K)) := by
      dsimp only [jP_T]; rw [pullback.lift_fst, Category.comp_id]
    rw [hfst]
    exact IsPullback.of_hasPullback (projectiveLine K ↘ Spec (.of K)) (T ↘ Spec (.of K))
  let π_T : 𝒞_T ⟶ P1T :=
    hpb_jPT.lift (pullback.fst (𝒞 ↘ Spec (.of K)) pA2 ≫ π) p_T (by
      rw [Category.assoc, hπ_snd]; exact hpb_pT.w)
  have hπT_jP : π_T ≫ jP_T = pullback.fst (𝒞 ↘ Spec (.of K)) pA2 ≫ π := hpb_jPT.lift_fst _ _ _
  have hπT_pT :
      π_T ≫ pullback.snd (projectiveLine K ↘ Spec (.of K)) (T ↘ Spec (.of K)) = p_T :=
    hpb_jPT.lift_snd _ _ _
  have hπT_fin : IsFinite π_T := by
    have houter : IsPullback (pullback.fst (𝒞 ↘ Spec (.of K)) pA2)
        (π_T ≫ pullback.snd (projectiveLine K ↘ Spec (.of K)) (T ↘ Spec (.of K)))
        (π ≫ pullback.snd (projectiveLine K ↘ Spec (.of K)) (B ↘ Spec (.of K))) p_B := by
      rw [hπT_pT, hπ_snd]; exact hpb_pT
    exact MorphismProperty.of_isPullback (houter.of_bot hπT_jP.symm hpb_jPT) hπ_fin
  -- Step 4: Pullback `ℒ_T := f_T^* Θ` on `𝒞_T`, trivial along `σ_T` and all closed-point fibres.
  have hfφ_over : (f ≫ φ) ≫ A.toOver.hom = 𝒞 ↘ Spec (.of K) := by
    change (f ≫ φ) ≫ (A.toScheme ↘ Spec (.of K)) = 𝒞 ↘ Spec (.of K)
    rw [Category.assoc, hφ_over.comp_over, hf_over.comp_over]
  let f_T : 𝒞_T ⟶ pullback A.toOver.hom pA2 :=
    pullback.map (𝒞 ↘ Spec (.of K)) pA2 A.toOver.hom pA2 (f ≫ φ) (𝟙 A2) (𝟙 (Spec (.of K)))
      (by rw [Category.comp_id, hfφ_over]) (by simp)
  let ℒ_T : LineBundleClass 𝒞_T := LineBundleClass.pullback f_T Θ
  have hℒ_σT : LineBundleClass.pullback σ_T ℒ_T = 1 := by
    obtain ⟨hf₁, -, -, -⟩ := pullback_cubeSwap_faces A L
    have hcomp : σ_T ≫ f_T =
        p_A2 ≫ pullback.lift (pA2 ≫ A.zeroSection) (𝟙 A2) (by
          rw [Category.assoc, A.zeroSection_comp_toOver_hom,
            Category.comp_id, Category.id_comp]) := by
      apply pullback.hom_ext
      · dsimp only [σ_T, f_T, p_A2]
        rw [Category.assoc, pullback.lift_fst, ← Category.assoc, pullback.lift_fst,
          Category.assoc, ← Category.assoc σ, hσ_f, Category.assoc, hx₀_φ, Category.assoc,
          pullback.lift_fst, ← Category.assoc, pullback.condition, Category.assoc]
      · dsimp only [σ_T, f_T, p_A2]
        simp
    dsimp only [ℒ_T]
    rw [LineBundleClass.pullback_comp, hcomp, ← LineBundleClass.pullback_comp, hf₁,
      LineBundleClass.pullback_one]
  have hD_dense : Dense (closedPoints T) := by
    have : JacobsonSpace T := LocallyOfFiniteType.jacobsonSpace (T ↘ Spec (.of K))
    rw [dense_iff_closure_eq]
    simpa only [Set.univ_inter, closure_univ] using
      JacobsonSpace.closure_inter_closedPoints_eq_closure (S := (Set.univ : Set T))
        isOpen_univ.isLocallyClosed
  have hD_triv : ∀ t ∈ closedPoints T, LineBundleClass.pullback (p_T.fiberι t) ℒ_T = 1 := by
    intro t ht_cl
    have hcl_t : IsClosed ({t} : Set T) := mem_closedPoints_iff.mp ht_cl
    have hcl_pBt : IsClosed ({p_B t} : Set B) := by
      simpa only [Set.image_singleton] using p_B.isClosedMap {t} hcl_t
    let b : Spec (.of K) ⟶ B := pointOfClosedPoint (B ↘ Spec (.of K)) (p_B t) hcl_pBt
    have hb : b ≫ (B ↘ Spec (.of K)) = 𝟙 (Spec (.of K)) :=
      pointOfClosedPoint_comp (B ↘ Spec (.of K)) (p_B t) hcl_pBt
    have hb_app : b (IsLocalRing.closedPoint K) = p_B t :=
      pointOfClosedPoint_apply (B ↘ Spec (.of K)) (p_B t) hcl_pBt (IsLocalRing.closedPoint K)
    obtain ⟨C, hC_over, ι_b, c₀, hpb_b, hc₀_over, hc₀_ι, hC_curve, hC_reg, hC_gi⟩ := hfib b hb
    have hιb_over : ι_b ≫ (𝒞 ↘ Spec (.of K)) = C ↘ Spec (.of K) := by
      rw [← hp_over.comp_over, ← Category.assoc, hpb_b.w, Category.assoc, hb, Category.comp_id]
    let j_b : A2 ⟶ T :=
      pullback.lift (pA2 ≫ b) (𝟙 A2)
        (by rw [Category.assoc, hb, Category.comp_id, Category.id_comp])
    let ι_bT : pullback (C ↘ Spec (.of K)) pA2 ⟶ 𝒞_T :=
      pullback.map (C ↘ Spec (.of K)) pA2 (𝒞 ↘ Spec (.of K)) pA2 ι_b (𝟙 A2) (𝟙 (Spec (.of K)))
        (by rw [Category.comp_id, hιb_over]) (by simp)
    have hLb : LineBundleClass.pullback ι_bT ℒ_T = 1 := by
      have hg_over : (ι_b ≫ f ≫ φ) ≫ A.toOver.hom = C ↘ Spec (.of K) := by
        rw [Category.assoc, hfφ_over, hιb_over]
      have hg_c₀ : c₀ ≫ (ι_b ≫ f ≫ φ) = A.zeroSection := by
        rw [← Category.assoc, hc₀_ι, Category.assoc, ← Category.assoc σ, hσ_f, Category.assoc,
          hx₀_φ, ← Category.assoc, hb, Category.id_comp]
      have hcomp : ι_bT ≫ f_T =
          pullback.map (C ↘ Spec (.of K)) pA2 A.toOver.hom pA2 (ι_b ≫ f ≫ φ) (𝟙 A2)
            (𝟙 (Spec (.of K))) (by rw [Category.comp_id, hg_over]) (by simp) := by
        apply pullback.hom_ext <;> simp [ι_bT, f_T]
      dsimp only [ℒ_T]
      rw [LineBundleClass.pullback_comp, hcomp]
      exact pullback_cubeSwap_eq_one_on_curve A L hc₀_over (ι_b ≫ f ≫ φ) hg_over hg_c₀
    have hιbT_pT : ι_bT ≫ p_T = pullback.snd (C ↘ Spec (.of K)) pA2 ≫ j_b := by
      apply pullback.hom_ext
      · dsimp only [ι_bT, p_T, j_b]
        rw [Category.assoc, pullback.lift_fst, ← Category.assoc, pullback.lift_fst,
          Category.assoc, hpb_b.w, Category.assoc, pullback.lift_fst, ← Category.assoc,
          pullback.condition, Category.assoc]
      · dsimp only [ι_bT, p_T, j_b]; simp
    have hpb_ιbT : IsPullback ι_bT (pullback.snd (C ↘ Spec (.of K)) pA2) p_T j_b := by
      refine IsPullback.of_right (h₁₂ := pullback.fst (𝒞 ↘ Spec (.of K)) pA2) ?_ hιbT_pT hpb_pT
      have hfst : ι_bT ≫ pullback.fst (𝒞 ↘ Spec (.of K)) pA2 =
          pullback.fst (C ↘ Spec (.of K)) pA2 ≫ ι_b := pullback.lift_fst _ _ _
      have hjb_pB : j_b ≫ p_B = pA2 ≫ b := pullback.lift_fst _ _ _
      rw [hfst, hjb_pB]
      exact (IsPullback.of_hasPullback (C ↘ Spec (.of K)) pA2).paste_horiz hpb_b
    obtain ⟨z, hz⟩ := exists_slice_apply_eq_of_fst_eq (Y := A2) hb hb_app.symm
    have hz' : j_b z = t := hz
    have hjb_pA2 : j_b ≫ p_A2 = 𝟙 A2 := pullback.lift_snd _ _ _
    have hres_jb : IsIso (j_b.residueFieldMap z) :=
      TauCeti.AlgebraicGeometry.isIso_residueFieldMap_section hjb_pA2 z
    let e_res : T.residueField t ≅ A2.residueField z :=
      (T.residueFieldCongr hz'.symm).trans (@asIso _ _ _ _ (j_b.residueFieldMap z) hres_jb)
    let g_z : Spec (T.residueField t) ⟶ A2 := Spec.map e_res.inv ≫ A2.fromSpecResidueField z
    have hg_z : g_z ≫ j_b = T.fromSpecResidueField t := by
      dsimp only [g_z]
      rw [Category.assoc, ← Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField j_b z,
        ← Spec.map_comp_assoc]
      have h1 : j_b.residueFieldMap z ≫ e_res.inv = (T.residueFieldCongr hz'.symm).inv := by
        dsimp only [e_res]
        rw [Iso.trans_inv, ← Category.assoc]
        change (@asIso _ _ _ _ (j_b.residueFieldMap z) hres_jb).hom ≫
          (@asIso _ _ _ _ (j_b.residueFieldMap z) hres_jb).inv ≫ _ = _
        rw [Iso.hom_inv_id_assoc]
      rw [h1, Scheme.residueFieldCongr_inv]
      exact Scheme.residueFieldCongr_fromSpecResidueField hz'
    let lift_z : p_T.fiber t ⟶ pullback (C ↘ Spec (.of K)) pA2 :=
      hpb_ιbT.lift (p_T.fiberι t) (p_T.fiberToSpecResidueField t ≫ g_z)
        (by rw [Category.assoc, hg_z]; exact pullback.condition)
    have hlift_comp : lift_z ≫ ι_bT = p_T.fiberι t := hpb_ιbT.lift_fst _ _ _
    rw [← hlift_comp, ← LineBundleClass.pullback_comp, hLb, LineBundleClass.pullback_one]
  -- Apply the unified curve-family seesaw principle on `p_T : 𝒞_T ⟶ T`.
  have hℒ_T_one : ℒ_T = 1 :=
    seesaw_of_curveFamily_of_section p_T hσT_pT hInt_T
      (exists_affine_finite_to_projectiveLine_of_finite_to_prod p_T π_T hπT_pT)
      ℒ_T hD_dense hD_triv hℒ_σT
  -- Step 5: Construct a nonempty open `U_A ⊆ A` and a section `s_A : U_A ⟶ 𝒞` of `f ≫ φ`.
  let U_X' : X.Opens := U_X ⊓ (φ ⁻¹ᵁ W)
  have hUX'_ne : Nonempty U_X' := by
    have hφW_ne : (φ ⁻¹ᵁ W : Set X).Nonempty := by
      refine ⟨x₀ (IsLocalRing.closedPoint K), ?_⟩
      change φ (x₀ (IsLocalRing.closedPoint K)) ∈ W
      have h1 : φ (x₀ (IsLocalRing.closedPoint K)) = (x₀ ≫ φ) (IsLocalRing.closedPoint K) := rfl
      rw [h1, hx₀_φ, ← A.zeroPoint_def]
      exact h0_W
    obtain ⟨u, -, huU, huW⟩ := PreirreducibleSpace.isPreirreducible_univ
      (U_X : Set X) (φ ⁻¹ᵁ W : Set X) U_X.isOpen (φ ⁻¹ᵁ W).isOpen
      (by rw [Set.univ_inter]; exact ⟨(Classical.choice hUX_ne).1, (Classical.choice hUX_ne).2⟩)
      (by rw [Set.univ_inter]; exact hφW_ne)
    exact ⟨⟨u, huU, huW⟩⟩
  let j_UX' : (U_X' : Scheme.{u}) ⟶ A.toScheme := U_X'.ι ≫ φ
  have hjUX'_open : IsOpenImmersion j_UX' := by
    have hfac : j_UX' = X.homOfLE (inf_le_right : U_X' ≤ φ ⁻¹ᵁ W) ≫ (φ ∣_ W) ≫ W.ι := by
      dsimp only [j_UX']
      rw [morphismRestrict_ι, Scheme.homOfLE_ι_assoc]
    rw [hfac]; infer_instance
  let U_A : A.toScheme.Opens := j_UX'.opensRange
  have hUA_ne : Nonempty U_A := ⟨⟨j_UX' (Classical.choice hUX'_ne),
    ⟨Classical.choice hUX'_ne, rfl⟩⟩⟩
  let e_UA : (U_X' : Scheme.{u}) ≅ (U_A : Scheme.{u}) :=
    IsOpenImmersion.isoOfRangeEq j_UX' U_A.ι (by simp [U_A])
  let s_A : (U_A : Scheme.{u}) ⟶ 𝒞 :=
    e_UA.inv ≫ X.homOfLE (inf_le_left : U_X' ≤ U_X) ≫ s_X
  have hsA_comp : s_A ≫ (f ≫ φ) = U_A.ι := by
    dsimp only [s_A, e_UA]
    rw [Category.assoc, Category.assoc, ← Category.assoc s_X, hsX_f, Scheme.homOfLE_ι_assoc]
    exact IsOpenImmersion.isoOfRangeEq_inv_fac j_UX' U_A.ι (by simp [U_A])
  have hsA_over : s_A ≫ (𝒞 ↘ Spec (.of K)) = U_A.ι ≫ A.toOver.hom := by
    rw [← hfφ_over, ← Category.assoc, hsA_comp]
  -- Pull back `ℒ_T = 1` along `s_A × id_{A2}` to trivialize `Θ` on `U_A ×_K A2`.
  let q_A := pullback.fst A.toOver.hom pA2
  let s_AT : (q_A ⁻¹ᵁ U_A : Scheme.{u}) ⟶ 𝒞_T :=
    pullback.lift ((q_A ∣_ U_A) ≫ s_A) ((q_A ⁻¹ᵁ U_A).ι ≫ pullback.snd A.toOver.hom pA2) (by
      rw [Category.assoc, hsA_over, ← Category.assoc, morphismRestrict_ι, Category.assoc,
        pullback.condition, Category.assoc])
  have hsAT_fT : s_AT ≫ f_T = (q_A ⁻¹ᵁ U_A).ι := by
    apply pullback.hom_ext
    · dsimp only [s_AT, f_T]
      rw [Category.assoc, pullback.lift_fst, ← Category.assoc, pullback.lift_fst,
        Category.assoc, hsA_comp, morphismRestrict_ι]
    · dsimp only [s_AT, f_T]
      rw [Category.assoc, pullback.lift_snd, Category.comp_id, pullback.lift_snd]
  have hΘ_UA : LineBundleClass.pullback (q_A ⁻¹ᵁ U_A).ι Θ = 1 := by
    rw [← hsAT_fT, ← LineBundleClass.pullback_comp]
    change LineBundleClass.pullback s_AT ℒ_T = 1
    rw [hℒ_T_one, LineBundleClass.pullback_one]
  -- Step 6: Finish by smooth divisor localization on `A ×_K A2`.
  have : AlgebraicGeometry.IsNoetherian A.toScheme := by
    have : CompactSpace A.toScheme := QuasiCompact.compactSpace_of_compactSpace A.toOver.hom
    exact ⟨⟩
  have : IsRegular A.toScheme := IsRegular.of_smooth A.toOver.hom
  obtain ⟨-, -, -, hΘ_s₀⟩ := pullback_cubeSwap_faces A L
  let s₀ : A.toScheme ⟶ pullback A.toOver.hom pA2 :=
    pullback.lift (𝟙 A.toScheme)
      (A.toOver.hom ≫ pullback.lift A.zeroSection A.zeroSection rfl)
      (by simp [pA2, A.zeroSection_comp_toOver_hom])
  have hs₀_fst : s₀ ≫ q_A = 𝟙 A.toScheme := pullback.lift_fst _ _ _
  have : Smooth (A2 ↘ Spec (.of K)) := hpA2_sm
  have : GeometricallyIntegral (A2 ↘ Spec (.of K)) := hpA2_gi
  exact lineBundleClass_eq_one_of_trivial_on_open_and_section_prod (K := K) (X := A.toScheme)
    (Y := A2) U_A hs₀_fst Θ hΘ_UA hΘ_s₀

/-- **Mumford's multiplication-by-`n` degree theorem (pure-proof under standard Lean axioms)**:
for every abelian variety
`A` of dimension `g = Module.finrank K A.TangentSpace` over an arbitrary field `K` and every
nonzero integer `n ≠ 0`, multiplication by `n` is an isogeny of degree `|n|^{2g}`. -/
theorem isIsogeny_and_degree_mulBy_proof {K : Type u} [Field K]
    (A : AbelianVariety K) {n : ℤ} (hn : n ≠ 0) :
    IsIsogeny (mulBy A n) ∧
      PaperLib.AlgebraicGeometry.AbelianVariety.degree (mulBy A n) =
        n.natAbs ^ (2 * Module.finrank K A.TangentSpace) := by
  apply isIsogeny_and_degree_mulBy_of_algebraicClosure A
  let A' := A.baseChange (AlgebraicClosure K)
  obtain ⟨M, hM_amp, -, hM_cube⟩ := exists_symmetric_isAmple_of_forall_satisfiesCubeIdentity A'
    (forall_satisfiesCubeIdentity_of_isAlgClosed A')
  exact isIsogeny_and_degree_mulBy_of_isAmple_of_satisfiesCubeIdentity A' hn hM_amp hM_cube

end CubeTheoremMain

end

end TauCeti.AlgebraicGeometry.AbelianVariety
