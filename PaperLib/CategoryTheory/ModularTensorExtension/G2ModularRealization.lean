module

public import PaperLib.CategoryTheory.ModularTensorExtension.BosonCondensation
public import PaperLib.CategoryTheory.ModularTensorExtension.G2TiltingIso
public import PaperLib.CategoryTheory.ModularTensorExtension.RibbonSemisimplify

import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.StdBasis

/-!
# Categorical Modular Realization of Affine $\mathfrak{g}_2$ WZW Categories

Constructs the semisimplified ribbon category
`D_k := MonoidalQuotient (g2NegligIdeal (Karoubi (Mat_ (G2PowCat v₀))))` at the root of unity
$v_0 = e^{\pi i / (3(k + 4))}$ (`g2RootOfUnityUnit k`), verifies that the alcove tilting projectors
`pSpec k hk p.1 _` form an orthogonal Schur-like split generating family `W : g2Alcove k → D_k`
matching the Kac--Peterson quantum dimensions, ribbon twists, self-duality, and normalized
Hopf-link $S$-matrix, and applies `existsModularRealization_of_sphericalBraided` to prove
`affine_g2_wzw_modularity_aux`.

## Main declarations

- `CategoryTheory.G2Quantum.affine_g2_wzw_modularity_aux`: construction under standard Lean axioms
  of a
  `ModularFusionRing (g2Alcove k)` matching `IsG2KacPetersonRing k (Equiv.refl _)` together with
  `ExistsModularRealization M` for every level $k \ge 1$.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Idempotents
  MonoidalCategory BraidedCategory ExactPairing TauCeti
open scoped Matrix

namespace CategoryTheory

namespace G2Quantum

section ModularRealization

private lemma g2LenNat_eq_aux (u : ℕ × ℕ) : g2LenNat u = u.1 + 2 * u.2 := rfl

private abbrev g2Cat (k : ℕ) : Type :=
  G2PowCat (g2RootOfUnityUnit k) (g2RootOfUnityUnit_valid k)
    (g2RootOfUnityUnit_sq_add_one_ne_zero k)

private abbrev g2Kar (k : ℕ) : Type 1 :=
  Karoubi (Mat_ (g2Cat k))

private abbrev g2Quot (k : ℕ) : Type 1 :=
  MonoidalQuotient (g2NegligIdeal (g2Kar k))

private abbrev g2Embed (k : ℕ) : g2Cat k ⥤ Mat_ (g2Cat k) :=
  Mat_.embedding (g2Cat k)

private abbrev g2QFunc (k : ℕ) : g2Kar k ⥤ g2Quot k :=
  toMonoidalQuotient (g2NegligIdeal (g2Kar k))

private abbrev g2ObjFunc (k : ℕ) : g2Cat k ⥤ g2Quot k :=
  g2Embed k ⋙ toKaroubi (Mat_ (g2Cat k)) ⋙ g2QFunc k

/-! ### 1. Karoubi Embedding Helpers for `G2PowCat` Idempotents -/

private abbrev mkKarObj (k n : ℕ) (e : (⟨n⟩ : g2Cat k) ⟶ ⟨n⟩) (he : e ≫ e = e) : g2Kar k where
  X := (g2Embed k).obj ⟨n⟩
  p := (g2Embed k).map e
  idem := by rw [← Functor.map_comp, he]

private def mkKarHom {k m n : ℕ}
    {e₁ : (⟨m⟩ : g2Cat k) ⟶ ⟨m⟩} {he₁ : e₁ ≫ e₁ = e₁}
    {e₂ : (⟨n⟩ : g2Cat k) ⟶ ⟨n⟩} {he₂ : e₂ ≫ e₂ = e₂}
    (g : (⟨m⟩ : g2Cat k) ⟶ ⟨n⟩) (h₁ : e₁ ≫ g = g) (h₂ : g ≫ e₂ = g) :
    mkKarObj k m e₁ he₁ ⟶ mkKarObj k n e₂ he₂ where
  f := (g2Embed k).map g
  comm := by
    change (g2Embed k).map e₁ ≫ (g2Embed k).map g ≫ (g2Embed k).map e₂ = (g2Embed k).map g
    rw [← Functor.map_comp, h₂, ← Functor.map_comp, h₁]

private def unembedHom {k m n : ℕ}
    {e₁ : (⟨m⟩ : g2Cat k) ⟶ ⟨m⟩} {he₁ : e₁ ≫ e₁ = e₁}
    {e₂ : (⟨n⟩ : g2Cat k) ⟶ ⟨n⟩} {he₂ : e₂ ≫ e₂ = e₂}
    (f : mkKarObj k m e₁ he₁ ⟶ mkKarObj k n e₂ he₂) : (⟨m⟩ : g2Cat k) ⟶ ⟨n⟩ :=
  f.f PUnit.unit PUnit.unit

private lemma unembedHom_id {k n : ℕ} {e : (⟨n⟩ : g2Cat k) ⟶ ⟨n⟩} {he : e ≫ e = e} :
    unembedHom (𝟙 (mkKarObj k n e he)) = e :=
  Mat_.embedding_map_apply (C := g2Cat k) e PUnit.unit PUnit.unit

private lemma map_unembedHom {k m n : ℕ}
    {e₁ : (⟨m⟩ : g2Cat k) ⟶ ⟨m⟩} {he₁ : e₁ ≫ e₁ = e₁}
    {e₂ : (⟨n⟩ : g2Cat k) ⟶ ⟨n⟩} {he₂ : e₂ ≫ e₂ = e₂}
    (f : mkKarObj k m e₁ he₁ ⟶ mkKarObj k n e₂ he₂) :
    (g2Embed k).map (unembedHom f) = f.f := by
  ext u v
  cases u
  cases v
  exact Mat_.embedding_map_apply (unembedHom f) PUnit.unit PUnit.unit

private lemma unembedHom_comp_left {k m n : ℕ}
    {e₁ : (⟨m⟩ : g2Cat k) ⟶ ⟨m⟩} {he₁ : e₁ ≫ e₁ = e₁}
    {e₂ : (⟨n⟩ : g2Cat k) ⟶ ⟨n⟩} {he₂ : e₂ ≫ e₂ = e₂}
    (f : mkKarObj k m e₁ he₁ ⟶ mkKarObj k n e₂ he₂) :
    (unembedHom f).comp e₁ = unembedHom f := by
  apply (g2Embed k).map_injective
  change (g2Embed k).map (e₁ ≫ unembedHom f) = (g2Embed k).map (unembedHom f)
  rw [Functor.map_comp, map_unembedHom]
  exact Karoubi.p_comp f

private lemma unembedHom_comp_right {k m n : ℕ}
    {e₁ : (⟨m⟩ : g2Cat k) ⟶ ⟨m⟩} {he₁ : e₁ ≫ e₁ = e₁}
    {e₂ : (⟨n⟩ : g2Cat k) ⟶ ⟨n⟩} {he₂ : e₂ ≫ e₂ = e₂}
    (f : mkKarObj k m e₁ he₁ ⟶ mkKarObj k n e₂ he₂) :
    e₂.comp (unembedHom f) = unembedHom f := by
  apply (g2Embed k).map_injective
  change (g2Embed k).map (unembedHom f ≫ e₂) = (g2Embed k).map (unembedHom f)
  rw [Functor.map_comp, map_unembedHom]
  exact Karoubi.comp_p f

private def mkKarIsoOfComp {k m n : ℕ}
    {e₁ : (⟨m⟩ : g2Cat k) ⟶ ⟨m⟩} {he₁ : e₁ ≫ e₁ = e₁}
    {e₂ : (⟨n⟩ : g2Cat k) ⟶ ⟨n⟩} {he₂ : e₂ ≫ e₂ = e₂}
    (f : (⟨m⟩ : g2Cat k) ⟶ ⟨n⟩) (g : (⟨n⟩ : g2Cat k) ⟶ ⟨m⟩)
    (hf1 : e₂.comp f = f) (hf2 : f.comp e₁ = f)
    (hg1 : e₁.comp g = g) (hg2 : g.comp e₂ = g)
    (hgf : g.comp f = e₁) (hfg : f.comp g = e₂) :
    mkKarObj k m e₁ he₁ ≅ mkKarObj k n e₂ he₂ where
  hom := mkKarHom f hf2 hf1
  inv := mkKarHom g hg2 hg1
  hom_inv_id := by
    apply Karoubi.Hom.ext
    change (g2Embed k).map f ≫ (g2Embed k).map g = (g2Embed k).map e₁
    rw [← Functor.map_comp]
    exact congrArg (g2Embed k).map hgf
  inv_hom_id := by
    apply Karoubi.Hom.ext
    change (g2Embed k).map g ≫ (g2Embed k).map f = (g2Embed k).map e₂
    rw [← Functor.map_comp]
    exact congrArg (g2Embed k).map hfg

private abbrev tiltingObj (k : ℕ) (hk : 1 ≤ k) (ν : ℕ × ℕ) (hν : g2LenNat ν ≤ k + 1) : g2Kar k :=
  mkKarObj k (g2LenNat ν) (pSpec k hk ν hν) (pSpec_comp_self k hk ν hν)

private def tiltingW (k : ℕ) (hk : 1 ≤ k) (p : g2Alcove k) : g2Quot k :=
  (g2QFunc k).obj (tiltingObj k hk p.1 (by have := p.2; rw [g2LenNat_eq_aux]; omega))

/-! ### 2. Traces, Quantum Dimensions, Twists, and Hopf Links -/

private lemma trace_embed_map {k n : ℕ} (f : (⟨n⟩ : g2Cat k) ⟶ ⟨n⟩) :
    TauCeti.trace ((g2Embed k).map f) =
      powLeftTrace (g2RootOfUnityUnit k) f.toFun • 𝟙 (𝟙_ (Mat_ (g2Cat k))) := by
  rw [Functor.trace_map]
  have htr : TauCeti.trace f =
      powLeftTrace (g2RootOfUnityUnit k) f.toFun • 𝟙 (𝟙_ (g2Cat k)) := by
    rw [← G2PowCat.unitScalar_trace]
    exact G2PowCat.unitHom_eq_smul_id (TauCeti.trace f)
  rw [htr, Functor.map_smul, Functor.map_id, Linear.smul_comp, Linear.comp_smul,
    Category.id_comp, Functor.Monoidal.ε_η]

private lemma trace_mkKarObj {k n : ℕ} {e : (⟨n⟩ : g2Cat k) ⟶ ⟨n⟩} {he : e ≫ e = e}
    (g : mkKarObj k n e he ⟶ mkKarObj k n e he) :
    TauCeti.trace g =
      powLeftTrace (g2RootOfUnityUnit k) (unembedHom g).toFun • 𝟙 (𝟙_ (g2Kar k)) := by
  apply Karoubi.Hom.ext
  rw [Karoubi.g2Tr_f, ← map_unembedHom g, trace_embed_map]
  rfl

private lemma quantumDim_tiltingW (k : ℕ) (hk : 1 ≤ k) (p : g2Alcove k) :
    quantumDim (tiltingW k hk p) = (g2QDim k p : ℂ) • 𝟙 (𝟙_ (g2Quot k)) := by
  have hp : g2LenNat p.1 ≤ k + 1 := by have := p.2; rw [g2LenNat_eq_aux]; omega
  dsimp only [tiltingW]
  rw [MonoidalQuotient.quantumDim_obj, ← trace_id]
  rw [trace_mkKarObj, unembedHom_id, powLeftTrace_pSpec_alcove, Functor.map_smul, Functor.map_id]
  rfl

private lemma tiltingObj_wall_id_eq_zero (k : ℕ) (hk : 1 ≤ k) (ν : ℕ × ℕ)
    (hwall : g2LenNat ν = k + 1) :
    𝟙 ((g2QFunc k).obj (tiltingObj k hk ν (le_of_eq hwall))) = 0 := by
  rw [← (g2QFunc k).map_id, toMonoidalQuotient_negligible_map_eq_zero_iff]
  intro g
  rw [Category.id_comp]
  obtain ⟨c, hc⟩ := pSpec_end_span k hk ν (le_of_eq hwall) (unembedHom g)
    (unembedHom_comp_right g) (unembedHom_comp_left g)
  have htf : (unembedHom g).toFun = (c • pSpec k hk ν (le_of_eq hwall)).toFun :=
    congrArg G2LusModHom.toFun hc
  rw [trace_mkKarObj, htf]
  have htr : powLeftTrace (g2RootOfUnityUnit k) (c • pSpec k hk ν (le_of_eq hwall)).toFun =
      c * powLeftTrace (g2RootOfUnityUnit k) (pSpec k hk ν (le_of_eq hwall)).toFun :=
    powLeftTrace_smul _ c _
  rw [htr, powLeftTrace_pSpec_wall k hk ν hwall, mul_zero, zero_smul]

private lemma toKaroubi_isPivotal {C : Type*} [Category* C] [MonoidalCategory C]
    [RigidCategory C] [PivotalCategory C] : (toKaroubi C).IsPivotal := by
  refine Functor.IsPivotal.mk' fun X ↦ ?_
  have hδ (Y : C) : ((toKaroubi C).mapRightDualIso Y).hom.f = 𝟙 Yᘁ := by
    have h := congrArg Karoubi.Hom.f
      (Functor.mapRightDualIso_hom_whiskerRight_evaluation (F := toKaroubi C) Y)
    apply ExactPairing.rightHom_ext (X := Y) (Y := Yᘁ)
    simpa [Karoubi.rightDual_p, rightAdjointMate_id] using h
  apply Karoubi.Hom.ext
  simp [Karoubi.g2_pivIso_hom_f, Karoubi.rightAdjointMate_f, hδ, rightAdjointMate_id]

private lemma twist_tiltingW (k : ℕ) (hk : 1 ≤ k) (p : g2Alcove k) :
    (balancedOfBraidedPivotal (g2Quot k)).twist.hom.app (tiltingW k hk p) =
      g2Twist k p • 𝟙 (tiltingW k hk p) := by
  have hp : g2LenNat p.1 ≤ k + 1 := by have := p.2; rw [g2LenNat_eq_aux]; omega
  dsimp only [tiltingW]
  rw [MonoidalQuotient.balancedTwist_hom_obj]
  let P := tiltingObj k hk p.1 hp
  suffices hK : (balancedOfBraidedPivotal (g2Kar k)).twist.hom.app P = g2Twist k p • 𝟙 P by
    change (g2QFunc k).map ((balancedOfBraidedPivotal (g2Kar k)).twist.hom.app P) =
      g2Twist k p • 𝟙 ((g2QFunc k).obj P)
    rw [hK, Functor.map_smul]
    exact congrArg (g2Twist k p • ·) ((g2QFunc k).map_id P)
  let _ : (toKaroubi (Mat_ (g2Cat k))).IsPivotal := toKaroubi_isPivotal
  have hKar : (balancedOfBraidedPivotal (g2Kar k)).twist.hom.app
        ((toKaroubi (Mat_ (g2Cat k))).obj P.X) =
      (toKaroubi (Mat_ (g2Cat k))).map
        ((balancedOfBraidedPivotal (Mat_ (g2Cat k))).twist.hom.app P.X) :=
    (((toKaroubi (Mat_ (g2Cat k))).map_balancedOfBraidedPivotal_twist_iff P.X).mpr
      ((toKaroubi (Mat_ (g2Cat k))).map_pivotalIsoApp_hom_comp_mapRightDualIso_hom P.X)).symm
  have hMat : (balancedOfBraidedPivotal (Mat_ (g2Cat k))).twist.hom.app P.X =
      (g2Embed k).map ((balancedOfBraidedPivotal (g2Cat k)).twist.hom.app ⟨g2LenNat p.1⟩) :=
    (((g2Embed k).map_balancedOfBraidedPivotal_twist_iff ⟨g2LenNat p.1⟩).mpr
      ((g2Embed k).map_pivotalIsoApp_hom_comp_mapRightDualIso_hom ⟨g2LenNat p.1⟩)).symm
  let r : (toKaroubi (Mat_ (g2Cat k))).obj P.X ⟶ P := ⟨P.p, by simp⟩
  have hnat := congrArg Karoubi.Hom.f
    ((balancedOfBraidedPivotal (g2Kar k)).twist.hom.naturality r)
  simp only [Functor.id_map, Karoubi.comp_f] at hnat
  have hL : r.f ≫ ((balancedOfBraidedPivotal (g2Kar k)).twist.hom.app P).f =
      ((balancedOfBraidedPivotal (g2Kar k)).twist.hom.app P).f :=
    Karoubi.p_comp ((balancedOfBraidedPivotal (g2Kar k)).twist.hom.app P)
  rw [hL, hKar] at hnat
  apply Karoubi.Hom.ext
  rw [hnat]
  change (balancedOfBraidedPivotal (Mat_ (g2Cat k))).twist.hom.app P.X ≫ P.p =
    g2Twist k p • P.p
  rw [hMat]
  let tw : (⟨g2LenNat p.1⟩ : g2Cat k) ⟶ ⟨g2LenNat p.1⟩ :=
    twistPowHom (g2RootOfUnityUnit_valid k) (g2RootOfUnityUnit_sq_add_one_ne_zero k)
      (g2LenNat p.1)
  let ps : (⟨g2LenNat p.1⟩ : g2Cat k) ⟶ ⟨g2LenNat p.1⟩ := pSpec k hk p.1 hp
  change (g2Embed k).map tw ≫ (g2Embed k).map ps = g2Twist k p • (g2Embed k).map ps
  rw [← Functor.map_comp, ← Functor.map_smul]
  congr 1
  change (pSpec k hk p.1 hp).comp
      (twistPowHom (g2RootOfUnityUnit_valid k) (g2RootOfUnityUnit_sq_add_one_ne_zero k)
        (g2LenNat p.1)) =
    g2Twist k p • pSpec k hk p.1 hp
  rw [← twistPowHom_natural, pSpec_twist_alcove k hk p]

private lemma hopfLink_tiltingW (k : ℕ) (hk : 1 ≤ k) (p q : g2Alcove k) :
    hopfLink (tiltingW k hk p) (tiltingW k hk q) =
      g2SMatrix k p q • 𝟙 (𝟙_ (g2Quot k)) := by
  have hp : g2LenNat p.1 ≤ k + 1 := by have := p.2; rw [g2LenNat_eq_aux]; omega
  have hq : g2LenNat q.1 ≤ k + 1 := by have := q.2; rw [g2LenNat_eq_aux]; omega
  let m := g2LenNat p.1
  let n := g2LenNat q.1
  let eP : (⟨m⟩ : g2Cat k) ⟶ ⟨m⟩ := pSpec k hk p.1 hp
  let eQ : (⟨n⟩ : g2Cat k) ⟶ ⟨n⟩ := pSpec k hk q.1 hq
  let P := tiltingObj k hk p.1 hp
  let Q := tiltingObj k hk q.1 hq
  dsimp only [tiltingW]
  rw [hopfLink_monoidalQuotient_obj]
  suffices hK : hopfLink P Q = g2SMatrix k p q • 𝟙 (𝟙_ (g2Kar k)) by
    rw [hK, Functor.map_smul, Functor.map_id]
    rfl
  apply Karoubi.Hom.ext
  rw [hopfLink_def, Karoubi.g2Tr_f]
  have hf_eq : ((β_ P Q).hom ≫ (β_ Q P).hom).f =
      (P.p ⊗ₘ Q.p) ≫ (β_ P.X Q.X).hom ≫ (β_ Q.X P.X).hom := by
    calc ((β_ P Q).hom ≫ (β_ Q P).hom).f
        = ((β_ P.X Q.X).hom ≫ (Q.p ⊗ₘ P.p)) ≫ (β_ Q.X P.X).hom ≫ (P.p ⊗ₘ Q.p) := by
            simp only [Karoubi.comp_f, Karoubi.g2_braid_hom_f, Category.assoc]
      _ = ((P.p ⊗ₘ Q.p) ≫ (β_ P.X Q.X).hom) ≫ ((Q.p ⊗ₘ P.p) ≫ (β_ Q.X P.X).hom) := by
            rw [← BraidedCategory.braiding_naturality P.p Q.p,
              ← BraidedCategory.braiding_naturality Q.p P.p]
      _ = (P.p ⊗ₘ Q.p) ≫ ((β_ P.X Q.X).hom ≫ (Q.p ⊗ₘ P.p)) ≫ (β_ Q.X P.X).hom := by
            simp only [Category.assoc]
      _ = (P.p ⊗ₘ Q.p) ≫ ((P.p ⊗ₘ Q.p) ≫ (β_ P.X Q.X).hom) ≫ (β_ Q.X P.X).hom := by
            rw [← BraidedCategory.braiding_naturality P.p Q.p]
      _ = ((P.p ⊗ₘ Q.p) ≫ (P.p ⊗ₘ Q.p)) ≫ (β_ P.X Q.X).hom ≫ (β_ Q.X P.X).hom := by
            simp only [Category.assoc]
      _ = (P.p ⊗ₘ Q.p) ≫ (β_ P.X Q.X).hom ≫ (β_ Q.X P.X).hom := by
            rw [tensorHom_comp_tensorHom, P.idem, Q.idem]
  rw [hf_eq]
  let iso : P.X ⊗ Q.X ≅ (g2Embed k).obj (⟨m⟩ ⊗ ⟨n⟩) :=
    Functor.Monoidal.μIso (g2Embed k) ⟨m⟩ ⟨n⟩
  rw [← trace_conj iso]
  have hconj : iso.inv ≫ ((P.p ⊗ₘ Q.p) ≫ (β_ P.X Q.X).hom ≫ (β_ Q.X P.X).hom) ≫ iso.hom =
      (g2Embed k).map ((eP ⊗ₘ eQ) ≫ (β_ (⟨m⟩ : g2Cat k) ⟨n⟩).hom ≫
        (β_ (⟨n⟩ : g2Cat k) ⟨m⟩).hom) := by
    rw [Iso.inv_comp_eq]
    calc ((P.p ⊗ₘ Q.p) ≫ (β_ P.X Q.X).hom ≫ (β_ Q.X P.X).hom) ≫ iso.hom
        = (P.p ⊗ₘ Q.p) ≫ (β_ P.X Q.X).hom ≫
            ((β_ Q.X P.X).hom ≫ Functor.LaxMonoidal.μ (g2Embed k) ⟨m⟩ ⟨n⟩) := by
            simp only [iso, Functor.Monoidal.μIso_hom, Category.assoc]
      _ = (P.p ⊗ₘ Q.p) ≫ (β_ P.X Q.X).hom ≫
            (Functor.LaxMonoidal.μ (g2Embed k) ⟨n⟩ ⟨m⟩ ≫
              (g2Embed k).map (β_ (⟨n⟩ : g2Cat k) ⟨m⟩).hom) := by
            rw [← Functor.Braided.braided (F := g2Embed k) ⟨n⟩ ⟨m⟩]
      _ = (P.p ⊗ₘ Q.p) ≫
            ((β_ P.X Q.X).hom ≫ Functor.LaxMonoidal.μ (g2Embed k) ⟨n⟩ ⟨m⟩) ≫
            (g2Embed k).map (β_ (⟨n⟩ : g2Cat k) ⟨m⟩).hom := by
            simp only [Category.assoc]
      _ = (P.p ⊗ₘ Q.p) ≫
            (Functor.LaxMonoidal.μ (g2Embed k) ⟨m⟩ ⟨n⟩ ≫
              (g2Embed k).map (β_ (⟨m⟩ : g2Cat k) ⟨n⟩).hom) ≫
            (g2Embed k).map (β_ (⟨n⟩ : g2Cat k) ⟨m⟩).hom := by
            rw [← Functor.Braided.braided (F := g2Embed k) ⟨m⟩ ⟨n⟩]
      _ = ((P.p ⊗ₘ Q.p) ≫ Functor.LaxMonoidal.μ (g2Embed k) ⟨m⟩ ⟨n⟩) ≫
            (g2Embed k).map (β_ (⟨m⟩ : g2Cat k) ⟨n⟩).hom ≫
            (g2Embed k).map (β_ (⟨n⟩ : g2Cat k) ⟨m⟩).hom := by
            simp only [Category.assoc]
      _ = (Functor.LaxMonoidal.μ (g2Embed k) ⟨m⟩ ⟨n⟩ ≫ (g2Embed k).map (eP ⊗ₘ eQ)) ≫
            (g2Embed k).map (β_ (⟨m⟩ : g2Cat k) ⟨n⟩).hom ≫
            (g2Embed k).map (β_ (⟨n⟩ : g2Cat k) ⟨m⟩).hom := by
            rw [Functor.LaxMonoidal.μ_natural (g2Embed k) eP eQ]
      _ = iso.hom ≫ (g2Embed k).map ((eP ⊗ₘ eQ) ≫ (β_ (⟨m⟩ : g2Cat k) ⟨n⟩).hom ≫
            (β_ (⟨n⟩ : g2Cat k) ⟨m⟩).hom) := by
            simp only [iso, Functor.Monoidal.μIso_hom, Functor.map_comp, Category.assoc]
  rw [hconj, trace_embed_map]
  have hs : powLeftTrace (g2RootOfUnityUnit k)
        (((eP ⊗ₘ eQ) ≫ (β_ (⟨m⟩ : g2Cat k) ⟨n⟩).hom ≫ (β_ (⟨n⟩ : g2Cat k) ⟨m⟩).hom).toFun) =
      g2SMatrix k p q := by
    rw [← G2PowCat.unitScalar_trace, ← G2PowCat.hopfLinkPow_eq_unitScalar_trace]
    exact hopfLinkPow_pSpec_alcove k hk p q
  rw [hs]
  rfl

/-! ### 3. Unit and Self-Duality Isomorphisms -/

private lemma tiltingW_unit_iso (k : ℕ) (hk : 1 ≤ k) :
    Nonempty (tiltingW k hk (g2Unit k) ≅ 𝟙_ (g2Quot k)) := by
  dsimp only [tiltingW]
  suffices ∀ (u : ℕ × ℕ) (_ : u = (0, 0)) (h0 : g2LenNat u ≤ k + 1),
      Nonempty ((g2QFunc k).obj (tiltingObj k hk u h0) ≅ 𝟙_ (g2Quot k)) from
    this (g2Unit k).1 (g2Unit_val k) (by rw [g2Unit_val, g2LenNat_eq_aux]; omega)
  rintro u rfl h0
  have hp0 : (pSpec k hk (0, 0) h0 : (⟨0⟩ : g2Cat k) ⟶ ⟨0⟩) = 𝟙 (⟨0⟩ : g2Cat k) :=
    pSpec_zero k hk h0
  have hmap : (g2Embed k).map (pSpec k hk (0, 0) h0 : (⟨0⟩ : g2Cat k) ⟶ ⟨0⟩) =
      𝟙 ((g2Embed k).obj (𝟙_ (g2Cat k))) := by
    rw [hp0]; exact (g2Embed k).map_id (𝟙_ (g2Cat k))
  have hKar : tiltingObj k hk (0, 0) h0 ≅ 𝟙_ (g2Kar k) :=
    { hom := ⟨(Mat_.embeddingUnitIso (C := g2Cat k)).inv, by
        change (g2Embed k).map (pSpec k hk (0, 0) h0 : (⟨0⟩ : g2Cat k) ⟶ ⟨0⟩) ≫
          (Mat_.embeddingUnitIso (C := g2Cat k)).inv ≫ 𝟙 _ =
          (Mat_.embeddingUnitIso (C := g2Cat k)).inv
        rw [hmap]
        change 𝟙 _ ≫ (Mat_.embeddingUnitIso (C := g2Cat k)).inv ≫ 𝟙 _ =
          (Mat_.embeddingUnitIso (C := g2Cat k)).inv
        rw [Category.id_comp, Category.comp_id]⟩
      inv := ⟨(Mat_.embeddingUnitIso (C := g2Cat k)).hom, by
        change 𝟙 _ ≫ (Mat_.embeddingUnitIso (C := g2Cat k)).hom ≫
          (g2Embed k).map (pSpec k hk (0, 0) h0 : (⟨0⟩ : g2Cat k) ⟶ ⟨0⟩) =
          (Mat_.embeddingUnitIso (C := g2Cat k)).hom
        rw [hmap]
        change 𝟙 _ ≫ (Mat_.embeddingUnitIso (C := g2Cat k)).hom ≫ 𝟙 _ =
          (Mat_.embeddingUnitIso (C := g2Cat k)).hom
        rw [Category.id_comp, Category.comp_id]⟩
      hom_inv_id := by
        apply Karoubi.Hom.ext
        change (Mat_.embeddingUnitIso (C := g2Cat k)).inv ≫
          (Mat_.embeddingUnitIso (C := g2Cat k)).hom =
          (g2Embed k).map (pSpec k hk (0, 0) h0 : (⟨0⟩ : g2Cat k) ⟶ ⟨0⟩)
        rw [hmap]
        exact (Mat_.embeddingUnitIso (C := g2Cat k)).inv_hom_id
      inv_hom_id := by
        apply Karoubi.Hom.ext
        exact (Mat_.embeddingUnitIso (C := g2Cat k)).hom_inv_id }
  exact ⟨(g2QFunc k).mapIso hKar⟩

private lemma tiltingW_self_dual (k : ℕ) (hk : 1 ≤ k) (p : g2Alcove k) :
    Nonempty (tiltingW k hk p ≅ (tiltingW k hk p)ᘁ) := by
  have hp : g2LenNat p.1 ≤ k + 1 := by have := p.2; rw [g2LenNat_eq_aux]; omega
  let L := g2LenNat p.1
  let p₀ : (⟨L⟩ : g2Cat k) ⟶ ⟨L⟩ := pSpec k hk p.1 hp
  let q₀ : (⟨L⟩ : g2Cat k) ⟶ ⟨L⟩ := rightAdjointMate p₀
  obtain ⟨f₀, g₀, h1, h2, h3, h4, h5, h6⟩ := pSpec_self_dual k hk p.1 hp
  let f₁ : (⟨L⟩ : g2Cat k) ⟶ ⟨L⟩ := f₀
  let g₁ : (⟨L⟩ : g2Cat k) ⟶ ⟨L⟩ := g₀
  have h1' : f₁ ≫ q₀ = f₁ := h1
  have h2' : p₀ ≫ f₁ = f₁ := h2
  have h3' : g₁ ≫ p₀ = g₁ := h3
  have h4' : q₀ ≫ g₁ = g₁ := h4
  have hp_mate : ((g2Embed k).map p₀)ᘁ = (g2Embed k).map q₀ := by
    ext u v
    exact (Mat_.rightAdjointMate_apply ((g2Embed k).map p₀) u v).trans
      ((congrArg rightAdjointMate (Mat_.embedding_map_apply p₀ v u)).trans
        (Mat_.embedding_map_apply q₀ u v).symm)
  let hisoK : tiltingObj k hk p.1 hp ≅ (tiltingObj k hk p.1 hp)ᘁ :=
    { hom := ⟨(g2Embed k).map f₁, by
        change (g2Embed k).map p₀ ≫ (g2Embed k).map f₁ ≫ ((g2Embed k).map p₀)ᘁ =
          (g2Embed k).map f₁
        rw [hp_mate, ← Functor.map_comp, h1', ← Functor.map_comp, h2']⟩
      inv := ⟨(g2Embed k).map g₁, by
        change ((g2Embed k).map p₀)ᘁ ≫ (g2Embed k).map g₁ ≫ (g2Embed k).map p₀ =
          (g2Embed k).map g₁
        rw [hp_mate, ← Functor.map_comp, h3', ← Functor.map_comp, h4']⟩
      hom_inv_id := by
        apply Karoubi.Hom.ext
        change (g2Embed k).map f₁ ≫ (g2Embed k).map g₁ = (g2Embed k).map p₀
        rw [← Functor.map_comp]
        exact congrArg (g2Embed k).map h5
      inv_hom_id := by
        apply Karoubi.Hom.ext
        change (g2Embed k).map g₁ ≫ (g2Embed k).map f₁ = ((g2Embed k).map p₀)ᘁ
        rw [hp_mate, ← Functor.map_comp]
        exact congrArg (g2Embed k).map h6 }
  exact ⟨(g2QFunc k).mapIso hisoK⟩

/-! ### 4. Generic Biproduct and Idempotent-Splitting Lemmas -/

private def biproductSigmaIso {D : Type*} [Category* D] [Preadditive D] [HasFiniteBiproducts D]
    {α : Type} [Fintype α] {β : α → Type} [∀ a, Fintype (β a)]
    (F : ∀ a, β a → D) :
    (⨁ fun a : α ↦ ⨁ fun b : β a ↦ F a b) ≅ ⨁ fun p : Σ a, β a ↦ F p.1 p.2 where
  hom := biproduct.lift fun p ↦
    biproduct.π (fun a ↦ ⨁ fun b : β a ↦ F a b) p.1 ≫
      biproduct.π (fun b ↦ F p.1 b) p.2
  inv := biproduct.lift fun a ↦ biproduct.lift fun b ↦
    biproduct.π (fun p : Σ a, β a ↦ F p.1 p.2) ⟨a, b⟩
  hom_inv_id := by
    apply biproduct.hom_ext
    intro a
    apply biproduct.hom_ext
    intro b
    simp only [Category.assoc, biproduct.lift_π, Category.id_comp]
  inv_hom_id := by
    apply biproduct.hom_ext
    rintro ⟨a, b⟩
    simp only [Category.assoc, biproduct.lift_π_assoc, biproduct.lift_π, Category.id_comp]

private def biproductDropZeroIso {D : Type*} [Category* D] [Preadditive D] [HasFiniteBiproducts D]
    {α : Type} [Fintype α] (P : α → Prop) [DecidablePred P] (X : α → D)
    (hzero : ∀ a, ¬P a → 𝟙 (X a) = 0) :
    (⨁ X) ≅ ⨁ fun a : {a : α // P a} ↦ X a.1 where
  hom := biproduct.lift fun a ↦ biproduct.π X a.1
  inv := biproduct.desc fun a ↦ biproduct.ι X a.1
  hom_inv_id := by
    apply biproduct.hom_ext'
    intro a
    apply biproduct.hom_ext
    intro b
    by_cases ha : P a
    · rw [Category.comp_id, biproduct.lift_desc]
      simp only [Preadditive.comp_sum, Preadditive.sum_comp, Category.assoc]
      rw [Finset.sum_eq_single (⟨a, ha⟩ : {x : α // P x})]
      · rw [← Category.assoc (biproduct.ι X a), biproduct.ι_π_self, Category.id_comp]
      · intro c _ hc
        have hne : a ≠ c.1 := fun h ↦ hc (Subtype.ext h.symm)
        rw [← Category.assoc (biproduct.ι X a), biproduct.ι_π_ne _ hne, zero_comp]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    · have hid : biproduct.ι X a = 0 := by
        rw [← Category.id_comp (biproduct.ι X a), hzero a ha, zero_comp]
      simp [hid]
  inv_hom_id := by
    apply biproduct.hom_ext'
    intro a
    apply biproduct.hom_ext
    intro b
    simp only [Category.assoc, biproduct.ι_desc_assoc, biproduct.lift_π, Category.id_comp]
    by_cases h : a = b
    · subst h; simp
    · have hne : a.1 ≠ b.1 := fun hv ↦ h (Subtype.ext hv)
      simp [h, hne]

private def biproductUnitIso {D : Type*} [Category* D] [Preadditive D]
    (X : D) : X ≅ ⨁ (fun _ : Unit ↦ X) where
  hom := biproduct.lift fun _ ↦ 𝟙 X
  inv := biproduct.π (fun _ : Unit ↦ X) ()
  hom_inv_id := by simp
  inv_hom_id := by
    apply biproduct.hom_ext
    intro u; cases u; simp

private def karoubiOrthIdempIso {C : Type*} [Category* C] [Preadditive C] [HasFiniteBiproducts C]
    {M : C} {J : Type} [Fintype J] [DecidableEq J]
    (e : J → (M ⟶ M)) (he : ∀ j, e j ≫ e j = e j)
    (horth : ∀ i j, i ≠ j → e i ≫ e j = 0)
    (E : M ⟶ M) (hsum : E = ∑ j : J, e j) (hE : E ≫ E = E) :
    (⟨M, E, hE⟩ : Karoubi C) ≅ ⨁ fun j : J ↦ (⟨M, e j, he j⟩ : Karoubi C) := by
  have hEl (j : J) : E ≫ e j = e j := by
    rw [hsum, Preadditive.sum_comp, Finset.sum_eq_single j]
    · exact he j
    · intro i _ hi; exact horth i j hi
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  have hEr (j : J) : e j ≫ E = e j := by
    rw [hsum, Preadditive.comp_sum, Finset.sum_eq_single j]
    · exact he j
    · intro i _ hi; exact horth j i hi.symm
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  let P : Karoubi C := ⟨M, E, hE⟩
  let g (j : J) : P ⟶ ⟨M, e j, he j⟩ :=
    ⟨e j, by change E ≫ e j ≫ e j = e j; rw [he j, hEl j]⟩
  let h (j : J) : (⟨M, e j, he j⟩ : Karoubi C) ⟶ P :=
    ⟨e j, by change e j ≫ e j ≫ E = e j; rw [hEr j, he j]⟩
  refine
    { hom := biproduct.lift g
      inv := biproduct.desc h
      hom_inv_id := ?_
      inv_hom_id := ?_ }
  · rw [biproduct.lift_desc]
    apply Karoubi.Hom.ext
    have hsum_f : ∀ (s : Finset J) (u : J → (P ⟶ P)),
        (∑ j ∈ s, u j).f = ∑ j ∈ s, (u j).f := fun s u ↦ by
      classical
      induction s using Finset.induction with
      | empty => rfl
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        exact congrArg ((u a).f + ·) ih
    rw [hsum_f]
    change ∑ j : J, e j ≫ e j = E
    simp_rw [he]
    exact hsum.symm
  · apply biproduct.hom_ext'
    intro i
    apply biproduct.hom_ext
    intro j
    simp only [Category.assoc, biproduct.ι_desc_assoc, biproduct.lift_π, biproduct.ι_π,
      Category.id_comp]
    apply Karoubi.Hom.ext
    by_cases hij : i = j
    · subst hij; simp [g, h, he i]
    · simp [hij, g, h, horth i j hij]

/-- Over `ℂ`, every idempotent matrix `A : Matrix α α ℂ` factors as `I * R = A`, `R * I = 1`
through `Fin (finrank ℂ (range A.mulVecLin))`. -/
private lemma matrix_idemp_factor {α : Type} [Fintype α]
    (A : Matrix α α ℂ) (hA : A * A = A) :
    ∃ (r : ℕ) (I : Matrix α (Fin r) ℂ) (R : Matrix (Fin r) α ℂ),
      I * R = A ∧ R * I = 1 := by
  classical
  let V : Submodule ℂ (α → ℂ) := LinearMap.range A.mulVecLin
  let r : ℕ := Module.finrank ℂ V
  let b : Module.Basis (Fin r) ℂ V := Module.finBasis ℂ V
  let colVec (a : α) : V := ⟨A.mulVec (Pi.single a 1), ⟨Pi.single a 1, rfl⟩⟩
  let I : Matrix α (Fin r) ℂ := fun a j ↦ (b j).1 a
  let R : Matrix (Fin r) α ℂ := fun j a ↦ b.repr (colVec a) j
  refine ⟨r, I, R, ?_, ?_⟩
  · ext a c
    rw [Matrix.mul_apply]
    have hrepr : ∑ j : Fin r, (b.repr (colVec c) j) • (b j) = colVec c := b.sum_repr (colVec c)
    have hval := congrArg (fun v : V ↦ v.1 a) hrepr
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul] at hval
    have hcol : (colVec c).1 a = A a c := by
      change A.mulVec (Pi.single c 1) a = A a c
      simp [Matrix.mulVec_single]
    rw [hcol] at hval
    calc ∑ j : Fin r, I a j * R j c
        = ∑ j : Fin r, b.repr (colVec c) j * (b j).1 a := by
            refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
      _ = A a c := hval
  · ext j k
    rw [Matrix.mul_apply]
    have hAv : A.mulVec (b k).1 = (b k).1 := by
      obtain ⟨w, hw⟩ := (b k).2
      change A.mulVec w = (b k).1 at hw
      rw [← hw, Matrix.mulVec_mulVec, hA]
    have hsum_v : ∑ a : α, (b k).1 a • colVec a = b k := by
      apply Subtype.ext
      simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower]
      have hexp : (b k).1 = ∑ a : α, (b k).1 a • Pi.single a (1 : ℂ) := by
        funext x; simp [Pi.single_apply]
      calc ∑ a : α, (b k).1 a • A.mulVec (Pi.single a 1)
          = ∑ a : α, A.mulVecLin ((b k).1 a • Pi.single a 1) := by
              refine Finset.sum_congr rfl fun a _ ↦ (map_smul A.mulVecLin _ _).symm
        _ = A.mulVecLin (∑ a : α, (b k).1 a • Pi.single a 1) := (map_sum _ _ _).symm
        _ = A.mulVec (b k).1 := by rw [← hexp]; rfl
        _ = (b k).1 := hAv
    have hr := congrArg (b.coord j) hsum_v
    rw [map_sum] at hr
    simp only [map_smul, smul_eq_mul, Module.Basis.coord_apply,
      Module.Basis.repr_self, Finsupp.single_apply] at hr
    calc ∑ a : α, R j a * I a k
        = ∑ a : α, (b k).1 a * b.repr (colVec a) j := by
            refine Finset.sum_congr rfl fun a _ ↦ mul_comm _ _
      _ = if k = j then 1 else 0 := hr
      _ = (1 : Matrix (Fin r) (Fin r) ℂ) j k := by
            simp only [Matrix.one_apply, @eq_comm _ j k]

/-- Any retract of a finite biproduct of an orthogonal Schur-like family `W : I → D` is isomorphic
to a finite biproduct of `W`. -/
private lemma iso_biproduct_of_retract {D : Type 1} [Category.{0} D] [Preadditive D] [Linear ℂ D]
    [HasFiniteBiproducts D] {I : Type} [Finite I] (W : I → D)
    (hhom : ∀ i j, i ≠ j → ∀ f : W i ⟶ W j, f = 0)
    (hend : ∀ i (f : W i ⟶ W i), ∃ c : ℂ, f = c • 𝟙 (W i))
    (hid : ∀ i, 𝟙 (W i) ≠ 0)
    {X : D} {ι : Type} [Finite ι] (c : ι → I)
    (s : X ⟶ ⨁ fun a ↦ W (c a)) (t : (⨁ fun a ↦ W (c a)) ⟶ X)
    (hst : s ≫ t = 𝟙 X) :
    ∃ (κ : Type) (_ : Fintype κ) (d : κ → I), Nonempty (X ≅ ⨁ fun x ↦ W (d x)) := by
  classical
  let _ : Fintype I := Fintype.ofFinite I
  let _ : Fintype ι := Fintype.ofFinite ι
  let fY : ι → D := fun x ↦ W (c x)
  let Y := ⨁ fY
  let e : Y ⟶ Y := t ≫ s
  have he_idem : e ≫ e = e := by
    dsimp only [e]
    rw [Category.assoc, ← Category.assoc s t s, hst, Category.id_comp]
  have hsmul_inj (i : I) {x y : ℂ} (h : x • 𝟙 (W i) = y • 𝟙 (W i)) : x = y := by
    by_contra hne
    have hsub : (x - y) • 𝟙 (W i) = 0 := by rw [sub_smul, h, sub_self]
    have h1 := congrArg ((x - y)⁻¹ • ·) hsub
    rw [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hne), one_smul, smul_zero] at h1
    exact hid i h1
  let ιp (p : I) : Type := {a : ι // c a = p}
  let entry (p : I) (a b : ιp p) : W p ⟶ W p :=
    eqToHom (congrArg W a.2.symm) ≫
      biproduct.ι fY a.1 ≫ e ≫ biproduct.π fY b.1 ≫ eqToHom (congrArg W b.2)
  let A (p : I) : Matrix (ιp p) (ιp p) ℂ := fun a b ↦
    Classical.choose (hend p (entry p a b))
  have hA_spec (p : I) (a b : ιp p) : entry p a b = A p a b • 𝟙 (W p) :=
    Classical.choose_spec (hend p (entry p a b))
  have hA_idem (p : I) : A p * A p = A p := by
    ext a b
    apply hsmul_inj p
    rw [← hA_spec p a b, Matrix.mul_apply, Finset.sum_smul]
    have hlhs : entry p a b =
        eqToHom (congrArg W a.2.symm) ≫
          biproduct.ι fY a.1 ≫ (e ≫ 𝟙 Y ≫ e) ≫
          biproduct.π fY b.1 ≫ eqToHom (congrArg W b.2) := by
      rw [Category.id_comp, he_idem]
    rw [hlhs, ← biproduct.total (f := fY)]
    simp only [Preadditive.comp_sum, Preadditive.sum_comp, Category.assoc]
    let term (d : ι) : W p ⟶ W p :=
      eqToHom (congrArg W a.2.symm) ≫
        biproduct.ι fY a.1 ≫ e ≫ biproduct.π fY d ≫
        biproduct.ι fY d ≫ e ≫ biproduct.π fY b.1 ≫ eqToHom (congrArg W b.2)
    let sf : Finset ι := Finset.univ.filter (fun d : ι ↦ c d = p)
    have hsub : ∑ d : ι, term d = ∑ d ∈ sf, term d := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun d _ hd ↦ ?_
      have hne : c d ≠ p := by
        simp only [sf, Finset.mem_filter, Finset.mem_univ, true_and] at hd; exact hd
      have hz : biproduct.ι fY a.1 ≫ e ≫ biproduct.π fY d = 0 :=
        hhom (c a.1) (c d) (by rw [a.2]; exact hne.symm) _
      calc term d
          = eqToHom (congrArg W a.2.symm) ≫
              ((biproduct.ι fY a.1 ≫ e ≫ biproduct.π fY d) ≫
                biproduct.ι fY d ≫ e ≫ biproduct.π fY b.1 ≫ eqToHom (congrArg W b.2)) := by
              simp only [term, Category.assoc]
        _ = 0 := by rw [hz, zero_comp, comp_zero]
    have hsplit : ∑ d : ι, term d = ∑ d : ιp p, entry p a d ≫ entry p d b := by
      rw [hsub, Finset.sum_subtype (p := fun d : ι ↦ c d = p) sf (fun d ↦ by simp [sf]) term]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      dsimp only [term, entry]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    symm
    change ∑ d : ι, term d = _
    rw [hsplit]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [hA_spec p a d, hA_spec p d b, Linear.smul_comp, Linear.comp_smul,
      Category.id_comp, smul_smul]
  have hfac (p : I) := matrix_idemp_factor (A p) (hA_idem p)
  let r (p : I) : ℕ := Classical.choose (hfac p)
  let Imat (p : I) : Matrix (ιp p) (Fin (r p)) ℂ :=
    Classical.choose (Classical.choose_spec (hfac p))
  let Rmat (p : I) : Matrix (Fin (r p)) (ιp p) ℂ :=
    Classical.choose (Classical.choose_spec (Classical.choose_spec (hfac p)))
  have hIR (p : I) : Imat p * Rmat p = A p :=
    (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hfac p)))).1
  have hRI (p : I) : Rmat p * Imat p = 1 :=
    (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hfac p)))).2
  let κ : Type := Σ p : I, Fin (r p)
  let d : κ → I := fun q ↦ q.1
  let fZ : κ → D := fun q ↦ W (d q)
  let Z := ⨁ fZ
  let u : Y ⟶ Z := biproduct.matrix fun a q ↦
    if h : c a = q.1 then
      Imat q.1 ⟨a, h⟩ q.2 • eqToHom (congrArg W h)
    else 0
  let v : Z ⟶ Y := biproduct.matrix fun q b ↦
    if h : c b = q.1 then
      Rmat q.1 q.2 ⟨b, h⟩ • eqToHom (congrArg W h.symm)
    else 0
  have huv : u ≫ v = e := by
    apply biproduct.hom_ext'
    intro a
    apply biproduct.hom_ext
    intro b
    simp only [Category.assoc]
    have hcomp : biproduct.ι fY a ≫ u ≫ v ≫ biproduct.π fY b =
        ∑ q : κ, (biproduct.ι fY a ≫ u ≫ biproduct.π fZ q) ≫
          (biproduct.ι fZ q ≫ v ≫ biproduct.π fY b) := by
      calc biproduct.ι fY a ≫ u ≫ v ≫ biproduct.π fY b
          = biproduct.ι fY a ≫ u ≫ 𝟙 Z ≫ v ≫ biproduct.π fY b := by
              rw [Category.id_comp]
        _ = biproduct.ι fY a ≫ u ≫ (∑ q : κ, biproduct.π fZ q ≫ biproduct.ι fZ q) ≫
              v ≫ biproduct.π fY b := by
              rw [biproduct.total (f := fZ)]
        _ = ∑ q : κ, (biproduct.ι fY a ≫ u ≫ biproduct.π fZ q) ≫
              (biproduct.ι fZ q ≫ v ≫ biproduct.π fY b) := by
              simp only [Preadditive.comp_sum, Preadditive.sum_comp, Category.assoc]
    rw [hcomp]
    by_cases hab : c a = c b
    · let p := c a
      have ha : c a = p := rfl
      have hb : c b = p := hab.symm
      rw [← Finset.sum_subset (s₁ := (Finset.univ.image fun j : Fin (r p) ↦ (⟨p, j⟩ : κ)))
        (Finset.subset_univ _)]
      · rw [Finset.sum_image (by intro j₁ _ j₂ _ h; simpa using h)]
        have hterm (j : Fin (r p)) :
            (biproduct.ι fY a ≫ u ≫ biproduct.π fZ ⟨p, j⟩) ≫
              (biproduct.ι fZ ⟨p, j⟩ ≫ v ≫ biproduct.π fY b) =
            (Imat p ⟨a, ha⟩ j * Rmat p j ⟨b, hb⟩) • eqToHom (congrArg W hab) := by
          simp only [u, v, biproduct.matrix_π, biproduct.ι_desc, ha, hb, ↓reduceDIte,
            Linear.smul_comp, Linear.comp_smul, smul_smul, eqToHom_trans]
          rw [mul_comm]
        simp_rw [hterm, ← Finset.sum_smul, ← Matrix.mul_apply, hIR p]
        have hspec := congrArg
          (fun m ↦ eqToHom (congrArg W ha) ≫ m ≫ eqToHom (congrArg W hb.symm))
          (hA_spec p ⟨a, ha⟩ ⟨b, hb⟩)
        dsimp only [entry] at hspec
        simp only [Category.assoc, eqToHom_refl, Category.id_comp,
          eqToHom_trans, Category.comp_id, Linear.comp_smul, Linear.smul_comp] at hspec
        exact hspec.symm
      · intro q _ hq
        have hne : c a ≠ q.1 := by
          intro h
          rcases q with ⟨q₁, q₂⟩
          dsimp only at h
          subst h
          exact hq (Finset.mem_image.mpr ⟨q₂, Finset.mem_univ _, rfl⟩)
        simp [u, biproduct.matrix_π, biproduct.ι_desc, hne]
    · rw [hhom (c a) (c b) hab (biproduct.ι fY a ≫ e ≫ biproduct.π fY b)]
      refine Finset.sum_eq_zero fun q _ ↦ ?_
      simp only [u, v, biproduct.matrix_π, biproduct.ι_desc]
      split_ifs with h1 h2
      · exfalso; exact hab (h1.trans h2.symm)
      · exact comp_zero
      · exact zero_comp
      · exact zero_comp
  have hvu : v ≫ u = 𝟙 Z := by
    apply biproduct.hom_ext'
    rintro ⟨p, j⟩
    apply biproduct.hom_ext
    rintro ⟨p', k⟩
    rw [Category.comp_id]
    simp only [Category.assoc]
    have hcomp : biproduct.ι fZ ⟨p, j⟩ ≫ v ≫ u ≫ biproduct.π fZ ⟨p', k⟩ =
        ∑ a : ι, (biproduct.ι fZ ⟨p, j⟩ ≫ v ≫ biproduct.π fY a) ≫
          (biproduct.ι fY a ≫ u ≫ biproduct.π fZ ⟨p', k⟩) := by
      calc biproduct.ι fZ ⟨p, j⟩ ≫ v ≫ u ≫ biproduct.π fZ ⟨p', k⟩
          = biproduct.ι fZ ⟨p, j⟩ ≫ v ≫ 𝟙 Y ≫ u ≫ biproduct.π fZ ⟨p', k⟩ := by
              rw [Category.id_comp]
        _ = biproduct.ι fZ ⟨p, j⟩ ≫ v ≫ (∑ a : ι, biproduct.π fY a ≫ biproduct.ι fY a) ≫
              u ≫ biproduct.π fZ ⟨p', k⟩ := by
              rw [biproduct.total (f := fY)]
        _ = ∑ a : ι, (biproduct.ι fZ ⟨p, j⟩ ≫ v ≫ biproduct.π fY a) ≫
              (biproduct.ι fY a ≫ u ≫ biproduct.π fZ ⟨p', k⟩) := by
              simp only [Preadditive.comp_sum, Preadditive.sum_comp, Category.assoc]
    rw [hcomp]
    by_cases hpp : p = p'
    · subst hpp
      let sf : Finset ι := Finset.univ.filter (fun a : ι ↦ c a = p)
      let gterm (a : ι) : W p ⟶ W p :=
        (biproduct.ι fZ ⟨p, j⟩ ≫ v ≫ biproduct.π fY a) ≫
          (biproduct.ι fY a ≫ u ≫ biproduct.π fZ ⟨p, k⟩)
      have hsub : ∑ a : ι, gterm a = ∑ a ∈ sf, gterm a := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun a _ ha ↦ ?_
        have hne : c a ≠ p := by
          simp only [sf, Finset.mem_filter, Finset.mem_univ, true_and] at ha; exact ha
        simp [gterm, v, biproduct.matrix_π, biproduct.ι_desc, hne]
      have hsub' : ∑ a ∈ sf, gterm a = ∑ a : ιp p, gterm a.1 :=
        Finset.sum_subtype sf (fun a ↦ by simp [sf]) gterm
      change ∑ a : ι, gterm a = _
      rw [hsub, hsub']
      have hterm (a : ιp p) : gterm a.1 = (Rmat p j a * Imat p a k) • 𝟙 (W p) := by
        dsimp only [gterm]
        simp only [u, v, biproduct.matrix_π, biproduct.ι_desc, a.2, ↓reduceDIte,
          Linear.smul_comp, Linear.comp_smul, smul_smul, eqToHom_trans, eqToHom_refl]
        rw [mul_comm]
      simp_rw [hterm, ← Finset.sum_smul, ← Matrix.mul_apply, hRI p, Matrix.one_apply]
      by_cases hjk : j = k
      · subst hjk
        simp only [↓reduceIte, one_smul]
        rw [biproduct.ι_π_self]
      · have hne : (⟨p, j⟩ : κ) ≠ ⟨p, k⟩ := fun h ↦ hjk (by simpa using h)
        simp only [hjk, ↓reduceIte, zero_smul]
        rw [biproduct.ι_π_ne _ hne]
    · have hne : (⟨p, j⟩ : κ) ≠ ⟨p', k⟩ := fun h ↦ hpp (congrArg Sigma.fst h)
      rw [biproduct.ι_π_ne _ hne]
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      simp only [u, v, biproduct.matrix_π, biproduct.ι_desc]
      split_ifs with h1 h2
      · exfalso; exact hpp (h1.symm.trans h2)
      · exact comp_zero
      · exact zero_comp
      · exact zero_comp
  refine ⟨κ, inferInstance, d, ⟨{
    hom := s ≫ u
    inv := v ≫ t
    hom_inv_id := by
      calc (s ≫ u) ≫ (v ≫ t) = s ≫ (u ≫ v) ≫ t := by simp only [Category.assoc]
        _ = s ≫ (t ≫ s) ≫ t := by rw [huv]
        _ = (s ≫ t) ≫ (s ≫ t) := by simp only [Category.assoc]
        _ = 𝟙 X := by rw [hst, Category.id_comp]
    inv_hom_id := by
      calc (v ≫ t) ≫ (s ≫ u) = v ≫ (t ≫ s) ≫ u := by simp only [Category.assoc]
        _ = v ≫ (u ≫ v) ≫ u := by rw [huv]
        _ = (v ≫ u) ≫ (v ≫ u) := by simp only [Category.assoc]
        _ = 𝟙 Z := by rw [hvu, Category.id_comp] }⟩⟩

/-! ### 5. Split Generator Family Proof for `tiltingW` -/

private lemma tiltingW_tensor_fund_gen (k : ℕ) (hk : 1 ≤ k) (p : g2Alcove k) :
    ∃ (ι : Type) (_ : Fintype ι) (c : ι → g2Alcove k),
      Nonempty (tiltingW k hk p ⊗ (g2ObjFunc k).obj ⟨1⟩ ≅ ⨁ fun a ↦ tiltingW k hk (c a)) := by
  have hp_alc : g2LenNat p.1 ≤ k := by rw [g2LenNat_eq_aux]; exact p.2
  have hp_cl : g2LenNat p.1 ≤ k + 1 := by omega
  let L := g2LenNat p.1
  let eP : (⟨L⟩ : g2Cat k) ⟶ ⟨L⟩ := pSpec k hk p.1 hp_cl
  let eTensor : (⟨L + 1⟩ : g2Cat k) ⟶ ⟨L + 1⟩ :=
    (pSpec k hk p.1 hp_cl).tensor (G2LusModHom.id (g2RootOfUnityUnit k) 1)
  have heTensor_idem : eTensor ≫ eTensor = eTensor := by
    change (eP ⊗ₘ 𝟙 (⟨1⟩ : g2Cat k)) ≫ (eP ⊗ₘ 𝟙 (⟨1⟩ : g2Cat k)) = eP ⊗ₘ 𝟙 (⟨1⟩ : g2Cat k)
    rw [tensorHom_comp_tensorHom, Category.id_comp]
    exact congrArg (· ⊗ₘ 𝟙 (⟨1⟩ : g2Cat k)) (pSpec_comp_self k hk p.1 hp_cl)
  let isoE : (g2Embed k).obj ⟨L⟩ ⊗ (g2Embed k).obj ⟨1⟩ ≅ (g2Embed k).obj ⟨L + 1⟩ :=
    Functor.Monoidal.μIso (g2Embed k) ⟨L⟩ ⟨1⟩
  let P := tiltingObj k hk p.1 hp_cl
  let V := (toKaroubi (Mat_ (g2Cat k))).obj ((g2Embed k).obj ⟨1⟩)
  let Q := mkKarObj k (L + 1) eTensor heTensor_idem
  have hnat : (P.p ⊗ₘ 𝟙 ((g2Embed k).obj ⟨1⟩)) ≫ isoE.hom =
      isoE.hom ≫ (g2Embed k).map eTensor := by
    change ((g2Embed k).map eP ⊗ₘ 𝟙 ((g2Embed k).obj ⟨1⟩)) ≫ isoE.hom = _
    rw [← (g2Embed k).map_id ⟨1⟩]
    exact Functor.LaxMonoidal.μ_natural (g2Embed k) eP (𝟙 (⟨1⟩ : g2Cat k))
  have hnat_inv : (g2Embed k).map eTensor ≫ isoE.inv =
      isoE.inv ≫ (P.p ⊗ₘ 𝟙 ((g2Embed k).obj ⟨1⟩)) := by
    rw [Iso.comp_inv_eq, Category.assoc, hnat, Iso.inv_hom_id_assoc]
  have hisoPQ : P ⊗ V ≅ Q :=
    { hom := ⟨(P.p ⊗ₘ 𝟙 ((g2Embed k).obj ⟨1⟩)) ≫ isoE.hom, by
        change (P.p ⊗ₘ 𝟙 _) ≫ ((P.p ⊗ₘ 𝟙 _) ≫ isoE.hom) ≫ (g2Embed k).map eTensor =
          (P.p ⊗ₘ 𝟙 _) ≫ isoE.hom
        rw [Category.assoc, ← hnat]
        simp only [← Category.assoc, tensorHom_comp_tensorHom, Category.id_comp, P.idem]⟩
      inv := ⟨isoE.inv ≫ (P.p ⊗ₘ 𝟙 ((g2Embed k).obj ⟨1⟩)), by
        change (g2Embed k).map eTensor ≫ (isoE.inv ≫ (P.p ⊗ₘ 𝟙 _)) ≫ (P.p ⊗ₘ 𝟙 _) =
          isoE.inv ≫ (P.p ⊗ₘ 𝟙 _)
        rw [← Category.assoc, ← Category.assoc, hnat_inv]
        simp only [Category.assoc, tensorHom_comp_tensorHom, Category.id_comp, P.idem]⟩
      hom_inv_id := by
        apply Karoubi.Hom.ext
        change ((P.p ⊗ₘ 𝟙 _) ≫ isoE.hom) ≫ isoE.inv ≫ (P.p ⊗ₘ 𝟙 _) = P.p ⊗ₘ 𝟙 _
        simp only [Category.assoc, Iso.hom_inv_id_assoc, tensorHom_comp_tensorHom,
          Category.id_comp, P.idem]
      inv_hom_id := by
        apply Karoubi.Hom.ext
        change (isoE.inv ≫ (P.p ⊗ₘ 𝟙 _)) ≫ (P.p ⊗ₘ 𝟙 _) ≫ isoE.hom = (g2Embed k).map eTensor
        rw [Category.assoc, ← Category.assoc (P.p ⊗ₘ 𝟙 _), tensorHom_comp_tensorHom,
          Category.id_comp, P.idem, hnat, Iso.inv_hom_id_assoc] }
  let J := {ν : ℕ × ℕ // ν ∈ g2PieriWeights p.1}
  let eJ (j : J) : (g2Embed k).obj ⟨L + 1⟩ ⟶ (g2Embed k).obj ⟨L + 1⟩ :=
    (g2Embed k).map (pSpecPieri k hk p.1 hp_alc j.1 j.2)
  have heJ (j : J) : eJ j ≫ eJ j = eJ j := by
    dsimp only [eJ]
    rw [← Functor.map_comp]
    exact congrArg (g2Embed k).map (pSpecPieri_comp_self k hk p.1 hp_alc j.1 j.2)
  have horth (i j : J) (hne : i ≠ j) : eJ i ≫ eJ j = 0 := by
    dsimp only [eJ]
    rw [← Functor.map_comp]
    have hne' : i.1 ≠ j.1 := fun h ↦ hne (Subtype.ext h)
    change (g2Embed k).map
        ((pSpecPieri k hk p.1 hp_alc j.1 j.2).comp (pSpecPieri k hk p.1 hp_alc i.1 i.2)) = 0
    rw [pSpecPieri_orth k hk p.1 hp_alc i.2 j.2 hne', Functor.map_zero]
  have hsum : (g2Embed k).map eTensor = ∑ j : J, eJ j := by
    have hs := pSpecPieri_sum k hk p.1 hp_alc
    have hs' : eTensor = ∑ j : J, pSpecPieri k hk p.1 hp_alc j.1 j.2 := by
      dsimp only [eTensor]
      rw [hs, ← Finset.sum_attach (g2PieriWeights p.1)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [j.2]
    rw [hs', Functor.map_sum]
  let isoSum : Q ≅ ⨁ fun j : J ↦
      mkKarObj k (L + 1) (pSpecPieri k hk p.1 hp_alc j.1 j.2)
        (pSpecPieri_comp_self k hk p.1 hp_alc j.1 j.2) :=
    karoubiOrthIdempIso eJ heJ horth ((g2Embed k).map eTensor) hsum
      (by rw [← Functor.map_comp, heTensor_idem])
  have hj_len (j : J) : g2LenNat j.1 ≤ k + 1 :=
    le_trans (g2LenNat_le_of_mem_pieri j.2) (by omega)
  have hisoJ (j : J) :
      mkKarObj k (L + 1) (pSpecPieri k hk p.1 hp_alc j.1 j.2)
        (pSpecPieri_comp_self k hk p.1 hp_alc j.1 j.2) ≅
        tiltingObj k hk j.1 (hj_len j) := by
    have h := pSpecPieri_iso_pSpec k hk p.1 hp_alc j.1 j.2
    let f₀ : (⟨L + 1⟩ : g2Cat k) ⟶ ⟨g2LenNat j.1⟩ := Classical.choose h
    let g₀ : (⟨g2LenNat j.1⟩ : g2Cat k) ⟶ ⟨L + 1⟩ :=
      Classical.choose (Classical.choose_spec h)
    have hspec := Classical.choose_spec (Classical.choose_spec h)
    exact mkKarIsoOfComp f₀ g₀ hspec.1 hspec.2.1 hspec.2.2.1 hspec.2.2.2.1
      hspec.2.2.2.2.1 hspec.2.2.2.2.2
  let isoAll : tiltingW k hk p ⊗ (g2ObjFunc k).obj ⟨1⟩ ≅
      ⨁ fun j : J ↦ (g2QFunc k).obj (tiltingObj k hk j.1 (hj_len j)) :=
    (g2QFunc k).mapIso (hisoPQ ≪≫ isoSum) ≪≫ (g2QFunc k).mapBiproduct _ ≪≫
      biproduct.mapIso fun j ↦ (g2QFunc k).mapIso (hisoJ j)
  let isoDrop := biproductDropZeroIso (fun j : J ↦ g2LenNat j.1 ≤ k)
    (fun j : J ↦ (g2QFunc k).obj (tiltingObj k hk j.1 (hj_len j)))
    fun j hj ↦ by
      have hwall : g2LenNat j.1 = k + 1 := by have := hj_len j; omega
      exact tiltingObj_wall_id_eq_zero k hk j.1 hwall
  let c : {j : J // g2LenNat j.1 ≤ k} → g2Alcove k := fun j ↦
    ⟨j.1.1, by have := j.2; rw [g2LenNat_eq_aux] at this; exact this⟩
  exact ⟨{j : J // g2LenNat j.1 ≤ k}, inferInstance, c, ⟨isoAll ≪≫ isoDrop⟩⟩

private lemma gen_pow_obj (k : ℕ) (hk : 1 ≤ k) : ∀ n : ℕ,
    ∃ (ι : Type) (_ : Fintype ι) (c : ι → g2Alcove k),
      Nonempty ((g2ObjFunc k).obj ⟨n⟩ ≅ ⨁ fun a ↦ tiltingW k hk (c a))
  | 0 => by
    obtain ⟨eU⟩ := tiltingW_unit_iso k hk
    have h0 : (g2ObjFunc k).obj ⟨0⟩ ≅ 𝟙_ (g2Quot k) :=
      (g2QFunc k).mapIso ((toKaroubi _).mapIso (Mat_.embeddingUnitIso (C := g2Cat k)).symm)
    exact ⟨Unit, inferInstance, fun _ ↦ g2Unit k,
      ⟨h0 ≪≫ eU.symm ≪≫ biproductUnitIso (tiltingW k hk (g2Unit k))⟩⟩
  | n + 1 => by
    obtain ⟨ι, hι, c, ⟨isoN⟩⟩ := gen_pow_obj k hk n
    let _ := hι
    have hsplit : (g2ObjFunc k).obj ⟨n + 1⟩ ≅
        (g2ObjFunc k).obj ⟨n⟩ ⊗ (g2ObjFunc k).obj ⟨1⟩ :=
      (Functor.Monoidal.μIso (g2ObjFunc k) ⟨n⟩ ⟨1⟩).symm
    have hdist : (g2ObjFunc k).obj ⟨n⟩ ⊗ (g2ObjFunc k).obj ⟨1⟩ ≅
        ⨁ fun a : ι ↦ tiltingW k hk (c a) ⊗ (g2ObjFunc k).obj ⟨1⟩ :=
      (isoN ⊗ᵢ Iso.refl _) ≪≫ rightDistributor (fun a ↦ tiltingW k hk (c a)) ((g2ObjFunc k).obj ⟨1⟩)
    let β (a : ι) : Type := Classical.choose (tiltingW_tensor_fund_gen k hk (c a))
    let hβ (a : ι) : Fintype (β a) :=
      Classical.choose (Classical.choose_spec (tiltingW_tensor_fund_gen k hk (c a)))
    let d (a : ι) : β a → g2Alcove k :=
      Classical.choose (Classical.choose_spec
        (Classical.choose_spec (tiltingW_tensor_fund_gen k hk (c a))))
    let isoA (a : ι) : tiltingW k hk (c a) ⊗ (g2ObjFunc k).obj ⟨1⟩ ≅
        ⨁ fun b : β a ↦ tiltingW k hk (d a b) :=
      Classical.choice (Classical.choose_spec (Classical.choose_spec
        (Classical.choose_spec (tiltingW_tensor_fund_gen k hk (c a)))))
    let _ := hβ
    exact ⟨Σ a : ι, β a, inferInstance, fun p ↦ d p.1 p.2,
      ⟨hsplit ≪≫ hdist ≪≫ biproduct.mapIso isoA ≪≫
        biproductSigmaIso (fun a b ↦ tiltingW k hk (d a b))⟩⟩

private lemma gen_mat_obj (k : ℕ) (hk : 1 ≤ k) (M : Mat_ (g2Cat k)) :
    ∃ (ι : Type) (_ : Fintype ι) (c : ι → g2Alcove k),
      Nonempty ((g2QFunc k).obj ((toKaroubi (Mat_ (g2Cat k))).obj M) ≅
        ⨁ fun a ↦ tiltingW k hk (c a)) := by
  let F : Mat_ (g2Cat k) ⥤ g2Quot k := toKaroubi (Mat_ (g2Cat k)) ⋙ g2QFunc k
  have hM : F.obj M ≅ ⨁ fun i : M.ι ↦ (g2ObjFunc k).obj (M.X i) :=
    F.mapIso M.isoBiproductEmbedding ≪≫ F.mapBiproduct _
  let β (i : M.ι) : Type := Classical.choose (gen_pow_obj k hk (M.X i).len)
  let hβ (i : M.ι) : Fintype (β i) :=
    Classical.choose (Classical.choose_spec (gen_pow_obj k hk (M.X i).len))
  let d (i : M.ι) : β i → g2Alcove k :=
    Classical.choose (Classical.choose_spec
      (Classical.choose_spec (gen_pow_obj k hk (M.X i).len)))
  let isoI (i : M.ι) : (g2ObjFunc k).obj (M.X i) ≅ ⨁ fun b : β i ↦ tiltingW k hk (d i b) :=
    Classical.choice (Classical.choose_spec (Classical.choose_spec
      (Classical.choose_spec (gen_pow_obj k hk (M.X i).len))))
  let _ := hβ
  exact ⟨Σ i : M.ι, β i, inferInstance, fun p ↦ d p.1 p.2,
    ⟨hM ≪≫ biproduct.mapIso isoI ≪≫ biproductSigmaIso (fun i b ↦ tiltingW k hk (d i b))⟩⟩

private lemma tiltingW_isSplitGeneratorFamily (k : ℕ) (hk : 1 ≤ k) :
    IsSplitGeneratorFamily (tiltingW k hk) := by
  have hhom : ∀ p q : g2Alcove k, p ≠ q → ∀ f : tiltingW k hk p ⟶ tiltingW k hk q, f = 0 := by
    intro p q hne f
    obtain ⟨g, rfl⟩ := (g2QFunc k).map_surjective f
    have hp : g2LenNat p.1 ≤ k + 1 := by have := p.2; rw [g2LenNat_eq_aux]; omega
    have hq : g2LenNat q.1 ≤ k + 1 := by have := q.2; rw [g2LenNat_eq_aux]; omega
    have hne' : p.1 ≠ q.1 := fun h ↦ hne (Subtype.ext h)
    have hzero : unembedHom g = 0 := by
      have hl := unembedHom_comp_left g
      have hr := unembedHom_comp_right g
      calc unembedHom g = (pSpec k hk q.1 hq).comp ((unembedHom g).comp (pSpec k hk p.1 hp)) := by
            rw [hl, hr]
        _ = 0 := pSpec_hom_zero_of_ne k hk hp hq hne' (unembedHom g)
    have hg0 : g = 0 := by
      apply Karoubi.Hom.ext
      rw [← map_unembedHom g, hzero, Functor.map_zero]
      rfl
    rw [hg0, Functor.map_zero]
    rfl
  have hend : ∀ p : g2Alcove k, ∀ f : tiltingW k hk p ⟶ tiltingW k hk p,
      ∃ c : ℂ, f = c • 𝟙 (tiltingW k hk p) := by
    intro p f
    obtain ⟨g, rfl⟩ := (g2QFunc k).map_surjective f
    have hp : g2LenNat p.1 ≤ k + 1 := by have := p.2; rw [g2LenNat_eq_aux]; omega
    obtain ⟨c, hc⟩ := pSpec_end_span k hk p.1 hp (unembedHom g)
      (unembedHom_comp_right g) (unembedHom_comp_left g)
    refine ⟨c, ?_⟩
    have hg : g = c • 𝟙 (tiltingObj k hk p.1 hp) := by
      apply Karoubi.Hom.ext
      rw [← map_unembedHom g]
      have hc' : (unembedHom g : (⟨g2LenNat p.1⟩ : g2Cat k) ⟶ ⟨g2LenNat p.1⟩) =
          c • (pSpec k hk p.1 hp : (⟨g2LenNat p.1⟩ : g2Cat k) ⟶ ⟨g2LenNat p.1⟩) := hc
      change (g2Embed k).map (unembedHom g) = c • (g2Embed k).map (pSpec k hk p.1 hp)
      rw [hc', Functor.map_smul]
      rfl
    rw [hg, Functor.map_smul, Functor.map_id]
    rfl
  have hid : ∀ p : g2Alcove k, 𝟙 (tiltingW k hk p) ≠ 0 := by
    intro p hz
    have hp : g2LenNat p.1 ≤ k + 1 := by have := p.2; rw [g2LenNat_eq_aux]; omega
    rw [tiltingW, ← (g2QFunc k).map_id, toMonoidalQuotient_negligible_map_eq_zero_iff] at hz
    have htr := hz (𝟙 (tiltingObj k hk p.1 hp))
    rw [Category.id_comp] at htr
    rw [trace_mkKarObj, unembedHom_id, powLeftTrace_pSpec_alcove] at htr
    have hmat : (g2QDim k p : ℂ) • 𝟙 (𝟙_ (Mat_ (g2Cat k))) = 0 :=
      congrArg Karoubi.Hom.f htr
    have hcat : (g2QDim k p : ℂ) • 𝟙 (𝟙_ (g2Cat k)) = 0 := by
      have h0 := congrFun (congrFun hmat PUnit.unit) PUnit.unit
      rw [Mat_.smul_apply, Mat_.id_apply_self] at h0
      exact h0
    have hsc := congrArg G2PowCat.unitScalar hcat
    rw [G2PowCat.unitScalar_smul, G2PowCat.unitScalar_id, mul_one] at hsc
    have h0 : (g2QDim k p : ℂ) = 0 := hsc
    exact (ne_of_gt (g2QDim_pos k p)) (Complex.ofReal_eq_zero.mp h0)
  refine ⟨hhom, hend, hid, ?_⟩
  intro X
  classical
  let P : g2Kar k := X.as
  obtain ⟨ι, hι, c, ⟨isoM⟩⟩ := gen_mat_obj k hk P.X
  let _ := hι
  let inc : P ⟶ (toKaroubi (Mat_ (g2Cat k))).obj P.X := ⟨P.p, by simp⟩
  let ret : (toKaroubi (Mat_ (g2Cat k))).obj P.X ⟶ P := ⟨P.p, by simp⟩
  have hret : inc ≫ ret = 𝟙 P := by apply Karoubi.Hom.ext; exact P.idem
  let s : X ⟶ ⨁ fun a ↦ tiltingW k hk (c a) := (g2QFunc k).map inc ≫ isoM.hom
  let t : (⨁ fun a ↦ tiltingW k hk (c a)) ⟶ X := isoM.inv ≫ (g2QFunc k).map ret
  have hst : s ≫ t = 𝟙 X := by
    calc s ≫ t = (g2QFunc k).map inc ≫ (isoM.hom ≫ isoM.inv) ≫ (g2QFunc k).map ret := by
          simp only [s, t, Category.assoc]
      _ = (g2QFunc k).map (inc ≫ ret) := by
          rw [Iso.hom_inv_id, Category.id_comp, Functor.map_comp]
      _ = 𝟙 X := by rw [hret, Functor.map_id]; rfl
  exact iso_biproduct_of_retract (tiltingW k hk) hhom hend hid c s t hst

/-! ### 6. Final Assembly: Affine $\mathfrak{g}_2$ WZW Modularity -/

/-- **Affine $\mathfrak{g}_2$ WZW Modularity**: for every positive integer level $k \ge 1$, the
semisimplified quantum $\mathfrak{g}_2$ category at $v_0 = e^{\pi i / (3(k + 4))}$ yields a
`ModularFusionRing (g2Alcove k)` matching `IsG2KacPetersonRing k (Equiv.refl _)` together with a
categorical modular realization `ExistsModularRealization M`. -/
theorem affine_g2_wzw_modularity_aux (k : ℕ) (hk : 1 ≤ k) :
    ∃ M : ModularFusionRing (g2Alcove k),
      IsG2KacPetersonRing k (Equiv.refl _) M ∧ ExistsModularRealization M := by
  obtain ⟨M, hunit, _, _, htwist, hsMat, hReal⟩ :=
    existsModularRealization_of_sphericalBraided (g2Quot k)
      (tiltingW k hk) (tiltingW_isSplitGeneratorFamily k hk)
      (g2Unit k) id (g2QDim k) (g2Twist k) (g2SMatrix k)
      (tiltingW_unit_iso k hk)
      (tiltingW_self_dual k hk)
      (g2QDim_pos k)
      (quantumDim_tiltingW k hk)
      (g2Twist_norm k)
      (twist_tiltingW k hk)
      (hopfLink_tiltingW k hk)
      (g2SMatrix_orthog k)
  exact ⟨M,
    { unit_eq := hunit
      twist_eq := fun i ↦ by rw [htwist]; rfl
      sMatrix_eq := fun i j ↦ by rw [hsMat]; rfl },
    hReal⟩

end ModularRealization

end G2Quantum

end CategoryTheory
