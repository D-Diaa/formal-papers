/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.GaloisDeformation.CrystallineDeformation
public import PaperLib.NumberTheory.GaloisDeformation.GeraghtyOrdLift
public import PaperLib.NumberTheory.GaloisDeformation.GeraghtyOrdLocal
public import PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.CongruenceRelation.SeedCompatibleSystem
public import PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.Eigenspace.AdjointSelmerVanishing
public import PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.Eigenspace.RibetPlusSelmer
public import PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.Eigenspace.SeedGaloisCompat
public import PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.Eigenspace.SelmerParityBound

/-!
# Ordinary and Minimally-Ramified Deformation Conditions for Unitary PEL Seed Representations

Canonical Geraghty / Thorne / Hida ordinary and minimally-ramified deformation theory for unitary
PEL Shimura-variety seed representations (Hida 1986; Mazur 1989; Clozel–Harris–Taylor 2008;
Thorne 2012; Skinner–Urban 2014; Geraghty 2019), proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Local Ordinary Borel Filtration Deformation Conditions & Hodge–Tate Weights (`v ∣ ℓ`)**:
   multi-place ordinary Borel framed subfunctors `ordinaryBorelFramedSubfunctor` and minimally-
   ramified PEL subfunctors `ordinaryMinimalFramedSubfunctor`, Schlessinger `(H₁)/(H₂)/(H₄)`,
   diagonal character homomorphisms `ordinaryFramedLiftDiagChar`, exact tangent identification
   with `ordinaryCocycleSubmodule`, CM weight-to-Geraghty dominant staircase bridge, Fontaine
   crystalline ordinary triangular steps, flag uniqueness, and Geraghty's framed dimension
   `a² + d_K · a(a-1)/2`.
2. **Twists, Polarized Duality & Local-Global Minimal vs. Ordinary Selmer Bounds**:
   twist and conjugate-place polarized Borel-ordinary stability across ring pushforwards and
   compatible systems, exact minimal-vs-relaxed Selmer comparison
   `dim Sel_rel + ∑ dim L_min ≤ dim Sel_min + ∑ dim L_rel`, global ordinary + tame plus-part
   Selmer bounds, regular-prime automatic unramifiedness, Taylor–Wiles auxiliary bounds, Ribet
   lower bounds, complex-conjugation parity bounds, and non-resonant untwisted and Tate-twisted
   Selmer vanishing, plus two non-degenerate private witnesses over `ZMod 7` and `ℚ`.

## Relation to the literature

Hida (1986), Invent. Math. 85; Mazur (1989), MSRI Publ. 16; Clozel–Harris–Taylor (2008), IHES 108;
Bellaïche–Chenevier (2009), Astérisque 324; Shin (2011), Ann. of Math. 173; Thorne (2012),
J. Inst. Math. Jussieu 11; Skinner–Urban (2014), Invent. Math. 195; Geraghty (2019), Math. Ann. 373.
-/

open scoped Matrix Polynomial Topology NumberField BigOperators
open scoped PaperLib.GaloisDeformation TauCeti.Deformation

public section

noncomputable section

universe u

namespace PaperLib.SeedOrdinaryDeform

open CategoryTheory Matrix Module Submodule
open Matrix (GeneralLinearGroup)
open TauCeti.Deformation
open GaloisLatticeReduction GaloisRep NumberField PolarizedAdjointInvolution ResidualTangentParity
  SeedSystemCore Filter
open _root_.NumberTheory.GaloisDeformation

/-! ## Section 1: Local Ordinary Borel Filtration Deformation Conditions & Hodge–Tate Weights -/

section LocalOrdinaryBorelConditions

private lemma upperTri_mul_diag {R : Type*} [CommRing R] {a : ℕ}
    {A B : Matrix (Fin a) (Fin a) R}
    (hA : ∀ i j : Fin a, j < i → A i j = 0) (hB : ∀ i j : Fin a, j < i → B i j = 0) :
    (∀ i j : Fin a, j < i → (A * B) i j = 0) ∧ ∀ i : Fin a, (A * B) i i = A i i * B i i := by
  refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rcases lt_or_ge k i with hki | hik
    · rw [hA i k hki, zero_mul]
    · rw [hB k j (lt_of_lt_of_le hij hik), mul_zero]
  · rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · intro k _ hki
      rcases lt_or_gt_of_ne hki with hlt | hgt
      · rw [hA i k hlt, zero_mul]
      · rw [hB k i hgt, mul_zero]
    · intro hi; exact False.elim (hi (Finset.mem_univ i))

/-- **Multi-Place Local Ordinary Borel Framed Deformation Subfunctor (`v ∣ ℓ`)**:
for a residual representation `ρ₀ : G →* GL (Fin a) k`, local decomposition subgroups
`D : ι_ord → Subgroup G`, inertia subgroups `I_ord : ∀ v, Subgroup (D v)`, and fixed inertial
diagonal characters `δ : ∀ v, Fin a → (I_ord v →* Λˣ)`, selects framed lifts `ρ : FramedLift ρ₀ A`
whose restriction to every `D v` is upper-triangular and whose `i`-th diagonal entry on `I_ord v`
equals the pushforward `algebraMap Λ A (δ v i γ)`. -/
@[expose]
def ordinaryBorelFramedSubfunctor {Λ : Type*} [CommRing Λ] {k : Type*} [Field k] [Algebra Λ k]
    {G : Type*} [Group G] {a : ℕ} {ι_ord : Type*} (ρ₀ : G →* GeneralLinearGroup (Fin a) k)
    (D : ι_ord → Subgroup G) (I_ord : ∀ v : ι_ord, Subgroup (D v))
    (δ : ∀ v : ι_ord, Fin a → (I_ord v →* Λˣ)) :
    Subfunctor (GaloisDeformation.framedDeformationFunctor (Λ := Λ) ρ₀) where
  obj A := { ρ : (GaloisDeformation.framedDeformationFunctor (Λ := Λ) ρ₀).obj A |
    ∀ v : ι_ord,
      (∀ d : D v, ∀ i j : Fin a, j < i →
        ((ρ : GaloisDeformation.FramedLift ρ₀ A).hom d.1 :
          Matrix (Fin a) (Fin a) A.obj.left) i j = 0) ∧
      (∀ γ : I_ord v, ∀ i : Fin a,
        ((ρ : GaloisDeformation.FramedLift ρ₀ A).hom γ.1.1 :
          Matrix (Fin a) (Fin a) A.obj.left) i i =
          algebraMap Λ A.obj.left (δ v i γ : Λ)) }
  map {A B} f ρ hρ v := by
    let ρA : GaloisDeformation.FramedLift ρ₀ A := ρ
    refine ⟨fun d i j hij ↦ ?_, fun γ i ↦ ?_⟩
    · change ((GaloisDeformation.FramedLift.map f ρA).hom d.1 :
        Matrix (Fin a) (Fin a) B.obj.left) i j = 0
      rw [GaloisDeformation.FramedLift.map_hom_apply, GeneralLinearGroup.map_apply,
        (hρ v).1 d i j hij, map_zero]
    · change ((GaloisDeformation.FramedLift.map f ρA).hom γ.1.1 :
        Matrix (Fin a) (Fin a) B.obj.left) i i = algebraMap Λ B.obj.left (δ v i γ : Λ)
      rw [GaloisDeformation.FramedLift.map_hom_apply, GeneralLinearGroup.map_apply,
        (hρ v).2 γ i]
      exact f.hom.left.hom.commutes _

/-- Membership characterization for `ordinaryBorelFramedSubfunctor`. -/
theorem mem_ordinaryBorelFramedSubfunctor_iff {Λ : Type*} [CommRing Λ] {k : Type*} [Field k]
    [Algebra Λ k] {G : Type*} [Group G] {a : ℕ} {ι_ord : Type*}
    (ρ₀ : G →* GeneralLinearGroup (Fin a) k) (D : ι_ord → Subgroup G)
    (I_ord : ∀ v : ι_ord, Subgroup (D v)) (δ : ∀ v : ι_ord, Fin a → (I_ord v →* Λˣ))
    {A : ArtinLocalAlg Λ k} (ρ : GaloisDeformation.FramedLift ρ₀ A) :
    (ρ : (GaloisDeformation.framedDeformationFunctor (Λ := Λ) ρ₀).obj A) ∈
        (ordinaryBorelFramedSubfunctor ρ₀ D I_ord δ).obj A ↔
      ∀ v : ι_ord,
        (∀ d : D v, ∀ i j : Fin a, j < i →
          (ρ.hom d.1 : Matrix (Fin a) (Fin a) A.obj.left) i j = 0) ∧
        (∀ γ : I_ord v, ∀ i : Fin a,
          (ρ.hom γ.1.1 : Matrix (Fin a) (Fin a) A.obj.left) i i =
            algebraMap Λ A.obj.left (δ v i γ : Λ)) := Iff.rfl

/-- **Local Ordinary Diagonal Character Homomorphism on `D v`**: extracts the `i`-th diagonal
character `D v →* (A.obj.left)ˣ` of any upper-triangular framed lift `ρ : FramedLift ρ₀ A`. -/
@[expose]
def ordinaryFramedLiftDiagChar {Λ : Type*} [CommRing Λ] {k : Type*} [Field k] [Algebra Λ k]
    {G : Type*} [Group G] {a : ℕ} {ρ₀ : G →* GeneralLinearGroup (Fin a) k}
    {A : ArtinLocalAlg Λ k} (ρ : GaloisDeformation.FramedLift ρ₀ A) (D : Subgroup G)
    (hup : ∀ d : D, ∀ i j : Fin a, j < i →
      (ρ.hom d.1 : Matrix (Fin a) (Fin a) A.obj.left) i j = 0) (i : Fin a) :
    D →* (A.obj.left)ˣ where
  toFun d :=
    { val := (ρ.hom d.1 : Matrix (Fin a) (Fin a) A.obj.left) i i
      inv := (((ρ.hom d.1)⁻¹ : GL (Fin a) A.obj.left) : Matrix (Fin a) (Fin a) A.obj.left) i i
      val_inv := by
        rw [mul_comm]
        exact (GeraghtyOrdRing.isUpperBorel_inv_gl (ρ.hom d.1) (hup d)).2 i
      inv_val := (GeraghtyOrdRing.isUpperBorel_inv_gl (ρ.hom d.1) (hup d)).2 i }
  map_one' := Units.ext (by change (ρ.hom 1 : Matrix (Fin a) (Fin a) A.obj.left) i i = 1; simp)
  map_mul' d₁ d₂ := Units.ext <| by
    change (ρ.hom (d₁.1 * d₂.1) : Matrix (Fin a) (Fin a) A.obj.left) i i =
      (ρ.hom d₁.1 : Matrix (Fin a) (Fin a) A.obj.left) i i *
        (ρ.hom d₂.1 : Matrix (Fin a) (Fin a) A.obj.left) i i
    rw [map_mul, Units.val_mul]
    exact GeraghtyOrdRing.borelDiagEntry_mul_of_upperBorel (hup d₁) (hup d₂) i

/-- Evaluation of the diagonal character `ordinaryFramedLiftDiagChar`. -/
@[simp]
theorem ordinaryFramedLiftDiagChar_val {Λ : Type*} [CommRing Λ] {k : Type*} [Field k]
    [Algebra Λ k] {G : Type*} [Group G] {a : ℕ} {ρ₀ : G →* GeneralLinearGroup (Fin a) k}
    {A : ArtinLocalAlg Λ k} (ρ : GaloisDeformation.FramedLift ρ₀ A) (D : Subgroup G)
    (hup : ∀ d : D, ∀ i j : Fin a, j < i →
      (ρ.hom d.1 : Matrix (Fin a) (Fin a) A.obj.left) i j = 0) (i : Fin a) (d : D) :
    (ordinaryFramedLiftDiagChar ρ D hup i d : A.obj.left) =
      (ρ.hom d.1 : Matrix (Fin a) (Fin a) A.obj.left) i i := rfl

/-- **Schlessinger Strong Condition, Inertial Character Restriction, Determinant/Trace Formulas,
and Upper-Triangular Conjugation Stability for `ordinaryBorelFramedSubfunctor`**:
1. `ordinaryBorelFramedSubfunctor` is a strong deformation condition (`SatisfiesH1/H2/H4`);
2. On every `D v`, `det` and `trace` factor via `ordinaryFramedLiftDiagChar`, restricting on
   `I_ord v` to `Units.map (algebraMap Λ A) ∘ δ v` and reducing mod `m_A` to the diagonal of `ρ₀`;
3. Upper-triangular `kerAugmentationGL` conjugation preserves membership and diagonal characters. -/
theorem ordinaryBorelFramedSubfunctor_strong_and_properties {Λ : Type*} [CommRing Λ] {k : Type*}
    [Field k] [Algebra Λ k] {G : Type*} [Group G] {a : ℕ} {ι_ord : Type*}
    (ρ₀ : G →* GeneralLinearGroup (Fin a) k) (D : ι_ord → Subgroup G)
    (I_ord : ∀ v : ι_ord, Subgroup (D v)) (δ : ∀ v : ι_ord, Fin a → (I_ord v →* Λˣ))
    (hρ₀_up : ∀ v : ι_ord, ∀ d : D v, ∀ i j : Fin a, j < i →
      (ρ₀ d.1 : Matrix (Fin a) (Fin a) k) i j = 0)
    (hρ₀_diag : ∀ v : ι_ord, ∀ γ : I_ord v, ∀ i : Fin a,
      (ρ₀ γ.1.1 : Matrix (Fin a) (Fin a) k) i i = algebraMap Λ k (δ v i γ : Λ)) :
    let F := ordinaryBorelFramedSubfunctor (Λ := Λ) ρ₀ D I_ord δ
    IsStrongDeformationCondition F ∧
    PreservesSurjectivePullbacks F.toFunctor ∧
    SatisfiesH1 F.toFunctor ∧
    SatisfiesH2 F.toFunctor ∧
    SatisfiesH4 F.toFunctor ∧
    (∀ (A : ArtinLocalAlg Λ k) (ρ : GaloisDeformation.FramedLift ρ₀ A)
      (hρ : (ρ : (GaloisDeformation.framedDeformationFunctor (Λ := Λ) ρ₀).obj A) ∈ F.obj A)
      (v : ι_ord),
      let χ := ordinaryFramedLiftDiagChar ρ (D v) (hρ v).1
      (∀ d : D v,
        (ρ.hom d.1 : Matrix (Fin a) (Fin a) A.obj.left).det = ∏ i : Fin a, (χ i d : A.obj.left) ∧
        (ρ.hom d.1 : Matrix (Fin a) (Fin a) A.obj.left).trace =
          ∑ i : Fin a, (χ i d : A.obj.left) ∧
        ∀ i : Fin a, A.augmentation (χ i d : A.obj.left) =
          (ρ₀ d.1 : Matrix (Fin a) (Fin a) k) i i) ∧
      (∀ (γ : I_ord v) (i : Fin a),
        χ i γ.1 = Units.map (algebraMap Λ A.obj.left).toMonoidHom (δ v i γ))) ∧
    (∀ (A : ArtinLocalAlg Λ k) (ρ : GaloisDeformation.FramedLift ρ₀ A),
      (ρ : (GaloisDeformation.framedDeformationFunctor (Λ := Λ) ρ₀).obj A) ∈ F.obj A →
      ∀ u : GaloisDeformation.kerAugmentationGL (Fin a) A,
      (∀ i j : Fin a, j < i → (u.1 : Matrix (Fin a) (Fin a) A.obj.left) i j = 0) →
      ((u • ρ : GaloisDeformation.FramedLift ρ₀ A) :
        (GaloisDeformation.framedDeformationFunctor (Λ := Λ) ρ₀).obj A) ∈ F.obj A) := by
  intro F
  have hstrong : IsStrongDeformationCondition F := by
    refine ⟨⟨GaloisDeformation.residueFramedLift ρ₀, fun v ↦ ⟨fun d i j hij ↦ ?_, fun γ i ↦ ?_⟩⟩,
      fun {A' A'' A} f g hg w h1 h2 v ↦ ?_⟩
    · exact (congrArg (fun M : GL (Fin a) k ↦ (M : Matrix (Fin a) (Fin a) k) i j)
        (GaloisDeformation.residueFramedLift_hom_apply (Λ := Λ) ρ₀ d.1)).trans
        (hρ₀_up v d i j hij)
    · exact (congrArg (fun M : GL (Fin a) k ↦ (M : Matrix (Fin a) (Fin a) k) i i)
        (GaloisDeformation.residueFramedLift_hom_apply (Λ := Λ) ρ₀ γ.1.1)).trans
        (hρ₀_diag v γ i)
    · let P := ArtinLocalAlg.pullback f g hg
      let wP : GaloisDeformation.FramedLift ρ₀ P := w
      refine ⟨fun d i j hij ↦ ?_, fun γ i ↦ ?_⟩
      · have h1' : ((GaloisDeformation.FramedLift.map (ArtinLocalAlg.pullbackFst f g hg) wP).hom
            d.1 : Matrix (Fin a) (Fin a) A'.obj.left) i j = 0 := (h1 v).1 d i j hij
        have h2' : ((GaloisDeformation.FramedLift.map (ArtinLocalAlg.pullbackSnd f g hg) wP).hom
            d.1 : Matrix (Fin a) (Fin a) A''.obj.left) i j = 0 := (h2 v).1 d i j hij
        rw [GaloisDeformation.FramedLift.map_hom_apply, GeneralLinearGroup.map_apply] at h1' h2'
        exact Subtype.ext (Prod.ext
          ((ArtinLocalAlg.pullbackFst_hom_left_hom_apply f g hg _).symm.trans h1')
          ((ArtinLocalAlg.pullbackSnd_hom_left_hom_apply f g hg _).symm.trans h2'))
      · have h1' : ((GaloisDeformation.FramedLift.map (ArtinLocalAlg.pullbackFst f g hg) wP).hom
            γ.1.1 : Matrix (Fin a) (Fin a) A'.obj.left) i i =
            algebraMap Λ A'.obj.left (δ v i γ : Λ) := (h1 v).2 γ i
        have h2' : ((GaloisDeformation.FramedLift.map (ArtinLocalAlg.pullbackSnd f g hg) wP).hom
            γ.1.1 : Matrix (Fin a) (Fin a) A''.obj.left) i i =
            algebraMap Λ A''.obj.left (δ v i γ : Λ) := (h2 v).2 γ i
        rw [GaloisDeformation.FramedLift.map_hom_apply, GeneralLinearGroup.map_apply] at h1' h2'
        refine Subtype.ext (Prod.ext ?_ ?_)
        · exact ((ArtinLocalAlg.pullbackFst_hom_left_hom_apply f g hg _).symm.trans h1').trans
            (((ArtinLocalAlg.pullbackFst f g hg).hom.left.hom.commutes _).symm.trans
              (ArtinLocalAlg.pullbackFst_hom_left_hom_apply f g hg _))
        · exact ((ArtinLocalAlg.pullbackSnd_hom_left_hom_apply f g hg _).symm.trans h2').trans
            (((ArtinLocalAlg.pullbackSnd f g hg).hom.left.hom.commutes _).symm.trans
              (ArtinLocalAlg.pullbackSnd_hom_left_hom_apply f g hg _))
  let _ := hstrong
  refine ⟨hstrong, inferInstance, inferInstance, inferInstance, inferInstance, ?_, ?_⟩
  · intro A ρ hρ v χ
    refine ⟨fun d ↦ ⟨?_, ?_, fun i ↦ ?_⟩, fun γ i ↦ Units.ext ((hρ v).2 γ i)⟩
    · have hbt : (ρ.hom d.1 : Matrix (Fin a) (Fin a) A.obj.left).IsUpperTriangular :=
        fun i j hij ↦ (hρ v).1 d i j hij
      exact Matrix.det_of_isUpperTriangular hbt
    · rfl
    · have haug := congrArg (fun M : GL (Fin a) k ↦ (M : Matrix (Fin a) (Fin a) k) i i)
        (ρ.augmentation_map d.1)
      exact haug
  · intro A ρ hρ u hu v
    have hconj_eq : ∀ g : G,
        (((u • ρ : GaloisDeformation.FramedLift ρ₀ A).hom g) :
          Matrix (Fin a) (Fin a) A.obj.left) =
        (u.1 : Matrix (Fin a) (Fin a) A.obj.left) *
          (ρ.hom g : Matrix (Fin a) (Fin a) A.obj.left) *
          (((u.1)⁻¹ : GL (Fin a) A.obj.left) : Matrix (Fin a) (Fin a) A.obj.left) := fun g ↦ by
      change ((u.1 * ρ.hom g * (u.1)⁻¹ : GL (Fin a) A.obj.left) :
        Matrix (Fin a) (Fin a) A.obj.left) = _
      rw [Units.val_mul, Units.val_mul]
    refine ⟨fun d i j hij ↦ ?_, fun γ i ↦ ?_⟩
    · rw [hconj_eq d.1]
      exact (GeraghtyOrdRing.borelDiagEntry_conj_upperBorel u.1 hu ((hρ v).1 d) i).1 i j hij
    · rw [hconj_eq γ.1.1]
      have hd := (GeraghtyOrdRing.borelDiagEntry_conj_upperBorel u.1 hu ((hρ v).1 γ.1) i).2
      exact hd.trans ((hρ v).2 γ i)

/-- **Combined Minimally-Ramified Ordinary Unitary PEL Framed Subfunctor**: intersects
`ordinaryBorelFramedSubfunctor` at places `v ∣ ℓ` with unramifiedness on inertia submonoids
`I_ur : ι_ur → Submonoid G` away from `ℓ`, Eichler–Shimura killing polynomials `Q s` on `S_frob`,
and fixed global determinant `χ_det : G →* Λˣ`. -/
@[expose]
def ordinaryMinimalFramedSubfunctor {Λ : Type*} [CommRing Λ] {k : Type*} [Field k] [Algebra Λ k]
    {G : Type*} [Group G] {a : ℕ} {ι_ord ι_ur : Type*}
    (ρ₀ : G →* GeneralLinearGroup (Fin a) k) (D : ι_ord → Subgroup G)
    (I_ord : ∀ v : ι_ord, Subgroup (D v)) (δ : ∀ v : ι_ord, Fin a → (I_ord v →* Λˣ))
    (I_ur : ι_ur → Submonoid G) (S_frob : Set G) (Q : G → Polynomial Λ) (χ_det : G →* Λˣ) :
    Subfunctor (GaloisDeformation.framedDeformationFunctor (Λ := Λ) ρ₀) where
  obj A := { ρ : (GaloisDeformation.framedDeformationFunctor (Λ := Λ) ρ₀).obj A |
    ρ ∈ (ordinaryBorelFramedSubfunctor (Λ := Λ) ρ₀ D I_ord δ).obj A ∧
    (∀ j : ι_ur, PaperLib.GaloisDeformation.unramifiedRepPred (I_ur j)
      (ρ : GaloisDeformation.FramedLift ρ₀ A).hom) ∧
    PaperLib.GaloisDeformation.polyIdentityRepPred S_frob Q
      (ρ : GaloisDeformation.FramedLift ρ₀ A).hom ∧
    PaperLib.GaloisDeformation.fixedDetRepPred χ_det
      (ρ : GaloisDeformation.FramedLift ρ₀ A).hom }
  map {A B} f ρ hρ := by
    let ρA : GaloisDeformation.FramedLift ρ₀ A := ρ
    refine ⟨(ordinaryBorelFramedSubfunctor (Λ := Λ) ρ₀ D I_ord δ).map f hρ.1,
      fun j γ hγ ↦ ?_, fun s hs ↦ ?_, fun g ↦ ?_⟩
    · change (GaloisDeformation.FramedLift.map f ρA).hom γ = 1
      rw [GaloisDeformation.FramedLift.map_hom_apply, hρ.2.1 j γ hγ, map_one]
    · change Polynomial.aeval ((GaloisDeformation.FramedLift.map f ρA).hom s :
        Matrix (Fin a) (Fin a) B.obj.left) (Q s) = 0
      have hval : ((GaloisDeformation.FramedLift.map f ρA).hom s :
          Matrix (Fin a) (Fin a) B.obj.left) =
          f.hom.left.hom.mapMatrix (ρA.hom s : Matrix (Fin a) (Fin a) A.obj.left) := by
        ext p q; rw [GaloisDeformation.FramedLift.map_hom_apply]; rfl
      rw [hval, Polynomial.aeval_algHom_apply, hρ.2.2.1 s hs, map_zero]
    · change GeneralLinearGroup.det ((GaloisDeformation.FramedLift.map f ρA).hom g) =
        Units.map (algebraMap Λ B.obj.left).toMonoidHom (χ_det g)
      rw [GaloisDeformation.FramedLift.map_hom_apply]
      apply Units.ext
      change ((GeneralLinearGroup.map f.hom.left.hom.toRingHom (ρA.hom g) :
        Matrix (Fin a) (Fin a) B.obj.left)).det = algebraMap Λ B.obj.left (χ_det g : Λ)
      have hdet := (RingHom.map_det f.hom.left.hom.toRingHom
        (ρA.hom g : Matrix (Fin a) (Fin a) A.obj.left)).symm
      have hdetA : (ρA.hom g : Matrix (Fin a) (Fin a) A.obj.left).det =
          algebraMap Λ A.obj.left (χ_det g : Λ) := congrArg Units.val (hρ.2.2.2 g)
      exact hdet.trans ((congrArg f.hom.left.hom hdetA).trans (f.hom.left.hom.commutes _))

/-- Membership characterization for `ordinaryMinimalFramedSubfunctor`. -/
theorem mem_ordinaryMinimalFramedSubfunctor_iff {Λ : Type*} [CommRing Λ] {k : Type*} [Field k]
    [Algebra Λ k] {G : Type*} [Group G] {a : ℕ} {ι_ord ι_ur : Type*}
    (ρ₀ : G →* GeneralLinearGroup (Fin a) k) (D : ι_ord → Subgroup G)
    (I_ord : ∀ v : ι_ord, Subgroup (D v)) (δ : ∀ v : ι_ord, Fin a → (I_ord v →* Λˣ))
    (I_ur : ι_ur → Submonoid G) (S_frob : Set G) (Q : G → Polynomial Λ) (χ_det : G →* Λˣ)
    {A : ArtinLocalAlg Λ k} (ρ : GaloisDeformation.FramedLift ρ₀ A) :
    (ρ : (GaloisDeformation.framedDeformationFunctor (Λ := Λ) ρ₀).obj A) ∈
        (ordinaryMinimalFramedSubfunctor ρ₀ D I_ord δ I_ur S_frob Q χ_det).obj A ↔
      (ρ : (GaloisDeformation.framedDeformationFunctor (Λ := Λ) ρ₀).obj A) ∈
          (ordinaryBorelFramedSubfunctor ρ₀ D I_ord δ).obj A ∧
      (∀ j : ι_ur, PaperLib.GaloisDeformation.unramifiedRepPred (I_ur j) ρ.hom) ∧
      PaperLib.GaloisDeformation.polyIdentityRepPred S_frob Q ρ.hom ∧
      PaperLib.GaloisDeformation.fixedDetRepPred χ_det ρ.hom := Iff.rfl

/-- **Schlessinger Axioms `(H₁)`, `(H₂)`, `(H₄)` for Minimally-Ramified Ordinary PEL Framed
Subfunctors**: `ordinaryMinimalFramedSubfunctor` is a strong deformation condition preserving
surjective pullbacks and satisfying `(H₁)`, `(H₂)`, `(H₄)`. -/
theorem ordinaryMinimalFramedSubfunctor_strong_and_schlessinger {Λ : Type*} [CommRing Λ]
    {k : Type*} [Field k] [Algebra Λ k] {G : Type*} [Group G] {a : ℕ} {ι_ord ι_ur : Type*}
    (ρ₀ : G →* GeneralLinearGroup (Fin a) k) (D : ι_ord → Subgroup G)
    (I_ord : ∀ v : ι_ord, Subgroup (D v)) (δ : ∀ v : ι_ord, Fin a → (I_ord v →* Λˣ))
    (I_ur : ι_ur → Submonoid G) (S_frob : Set G) (Q : G → Polynomial Λ) (χ_det : G →* Λˣ)
    (hρ₀_up : ∀ v : ι_ord, ∀ d : D v, ∀ i j : Fin a, j < i →
      (ρ₀ d.1 : Matrix (Fin a) (Fin a) k) i j = 0)
    (hρ₀_diag : ∀ v : ι_ord, ∀ γ : I_ord v, ∀ i : Fin a,
      (ρ₀ γ.1.1 : Matrix (Fin a) (Fin a) k) i i = algebraMap Λ k (δ v i γ : Λ))
    (hur : ∀ j : ι_ur, ∀ γ ∈ I_ur j, ρ₀ γ = 1)
    (hQ : ∀ s ∈ S_frob, Polynomial.aeval (ρ₀ s : Matrix (Fin a) (Fin a) k) (Q s) = 0)
    (hχ : ∀ g : G, Units.map (algebraMap Λ k).toMonoidHom (χ_det g) =
      GeneralLinearGroup.det (ρ₀ g)) :
    let F := ordinaryMinimalFramedSubfunctor (Λ := Λ) ρ₀ D I_ord δ I_ur S_frob Q χ_det
    IsStrongDeformationCondition F ∧
    PreservesSurjectivePullbacks F.toFunctor ∧
    SatisfiesH1 F.toFunctor ∧
    SatisfiesH2 F.toFunctor ∧
    SatisfiesH4 F.toFunctor := by
  intro F
  have hord := (ordinaryBorelFramedSubfunctor_strong_and_properties (Λ := Λ) ρ₀ D I_ord δ
    hρ₀_up hρ₀_diag).1
  have hur_cls : ∀ j : ι_ur, PaperLib.GaloisDeformation.IsClosedRepClass (Λ := Λ) ρ₀
      (fun _ ρ ↦ PaperLib.GaloisDeformation.unramifiedRepPred (I_ur j) ρ) :=
    fun j ↦ PaperLib.GaloisDeformation.isClosedRepClass_unramified ρ₀ (I_ur j) (hur j)
  have hQ_cls := PaperLib.GaloisDeformation.isClosedRepClass_polyIdentity (Λ := Λ) ρ₀ S_frob Q hQ
  have hχ_cls := PaperLib.GaloisDeformation.isClosedRepClass_fixedDet (Λ := Λ) ρ₀ χ_det hχ
  have hstrong : IsStrongDeformationCondition F := by
    refine ⟨⟨GaloisDeformation.residueFramedLift ρ₀, ?_, fun j ↦ ?_, ?_, ?_⟩,
      fun {A' A'' A} f g hg w h1 h2 ↦ ?_⟩
    · exact fun v ↦ ⟨fun d i j hij ↦
        (congrArg (fun M : GL (Fin a) k ↦ (M : Matrix (Fin a) (Fin a) k) i j)
          (GaloisDeformation.residueFramedLift_hom_apply (Λ := Λ) ρ₀ d.1)).trans
          (hρ₀_up v d i j hij),
        fun γ i ↦ (congrArg (fun M : GL (Fin a) k ↦ (M : Matrix (Fin a) (Fin a) k) i i)
          (GaloisDeformation.residueFramedLift_hom_apply (Λ := Λ) ρ₀ γ.1.1)).trans
          (hρ₀_diag v γ i)⟩
    · exact Eq.mpr (congrArg (PaperLib.GaloisDeformation.unramifiedRepPred (I_ur j))
        (GaloisDeformation.residueFramedLift_def (Λ := Λ) ρ₀)) (hur_cls j).residue_mem
    · exact Eq.mpr (congrArg (PaperLib.GaloisDeformation.polyIdentityRepPred S_frob Q)
        (GaloisDeformation.residueFramedLift_def (Λ := Λ) ρ₀)) hQ_cls.residue_mem
    · exact Eq.mpr (congrArg (PaperLib.GaloisDeformation.fixedDetRepPred χ_det)
        (GaloisDeformation.residueFramedLift_def (Λ := Λ) ρ₀)) hχ_cls.residue_mem
    · let wP : GaloisDeformation.FramedLift ρ₀ (ArtinLocalAlg.pullback f g hg) := w
      refine ⟨hord.mem_pullback_of_surjective f g hg w h1.1 h2.1, fun j ↦ ?_, ?_, ?_⟩
      · exact (hur_cls j).pullback_mem f g hg
          (GaloisDeformation.FramedLift.map_def _ wP ▸ h1.2.1 j)
          (GaloisDeformation.FramedLift.map_def _ wP ▸ h2.2.1 j)
      · exact hQ_cls.pullback_mem f g hg
          (GaloisDeformation.FramedLift.map_def _ wP ▸ h1.2.2.1)
          (GaloisDeformation.FramedLift.map_def _ wP ▸ h2.2.2.1)
      · exact hχ_cls.pullback_mem f g hg
          (GaloisDeformation.FramedLift.map_def _ wP ▸ h1.2.2.2)
          (GaloisDeformation.FramedLift.map_def _ wP ▸ h2.2.2.2)
  let _ := hstrong
  exact ⟨hstrong, inferInstance, inferInstance, inferInstance, inferInstance⟩

/-- **Canonical Artinian Pushforward of an Integral Ordinary PEL Lift**: pushes a `Λ`-integral
ordinary representation `ρ_int : G →* GL (Fin a) Λ` reducing to `ρ₀` forward to `ArtinLocalAlg`. -/
@[expose]
def artinOrdinaryLift {Λ : Type*} [CommRing Λ] {k : Type*} [Field k] [Algebra Λ k]
    {G : Type*} [Group G] {a : ℕ} {ρ₀ : G →* GeneralLinearGroup (Fin a) k}
    (ρ_int : G →* GeneralLinearGroup (Fin a) Λ)
    (hred : ∀ g : G, GeneralLinearGroup.map (algebraMap Λ k) (ρ_int g) = ρ₀ g)
    (A : ArtinLocalAlg Λ k) : GaloisDeformation.FramedLift ρ₀ A where
  hom := (GeneralLinearGroup.map (algebraMap Λ A.obj.left)).comp ρ_int
  augmentation_map g := by
    rw [← hred g]
    apply Units.ext; ext i j
    exact A.augmentation.commutes ((ρ_int g : Matrix (Fin a) (Fin a) Λ) i j)

/-- Evaluation of `artinOrdinaryLift` on `g : G`. -/
@[simp]
theorem artinOrdinaryLift_hom_apply {Λ : Type*} [CommRing Λ] {k : Type*} [Field k] [Algebra Λ k]
    {G : Type*} [Group G] {a : ℕ} {ρ₀ : G →* GeneralLinearGroup (Fin a) k}
    (ρ_int : G →* GeneralLinearGroup (Fin a) Λ)
    (hred : ∀ g : G, GeneralLinearGroup.map (algebraMap Λ k) (ρ_int g) = ρ₀ g)
    (A : ArtinLocalAlg Λ k) (g : G) :
    (artinOrdinaryLift ρ_int hred A).hom g =
      GeneralLinearGroup.map (algebraMap Λ A.obj.left) (ρ_int g) := rfl

/-- **Naturality & Membership of Artinian Pushforwards of an Integral Ordinary PEL Lift**:
any `Λ`-integral ordinary minimally-ramified lift `ρ_int` lands in `ordinaryMinimalFramedSubfunctor`
at EVERY `A : ArtinLocalAlg Λ k`, commutes naturally with all morphisms `f : A ⟶ B`, and preserves
characteristic polynomials, traces, determinants, and local Borel diagonal characters. -/
theorem artinOrdinaryLift_mem_and_compat {Λ : Type*} [CommRing Λ] {k : Type*} [Field k]
    [Algebra Λ k] {G : Type*} [Group G] {a : ℕ} {ι_ord ι_ur : Type*}
    {ρ₀ : G →* GeneralLinearGroup (Fin a) k} (D : ι_ord → Subgroup G)
    (I_ord : ∀ v : ι_ord, Subgroup (D v)) (δ : ∀ v : ι_ord, Fin a → (I_ord v →* Λˣ))
    (I_ur : ι_ur → Submonoid G) (S_frob : Set G) (Q : G → Polynomial Λ) (χ_det : G →* Λˣ)
    (ρ_int : G →* GeneralLinearGroup (Fin a) Λ)
    (hred : ∀ g : G, GeneralLinearGroup.map (algebraMap Λ k) (ρ_int g) = ρ₀ g)
    (hint_up : ∀ v : ι_ord, ∀ d : D v, ∀ i j : Fin a, j < i →
      (ρ_int d.1 : Matrix (Fin a) (Fin a) Λ) i j = 0)
    (hint_diag : ∀ v : ι_ord, ∀ γ : I_ord v, ∀ i : Fin a,
      (ρ_int γ.1.1 : Matrix (Fin a) (Fin a) Λ) i i = (δ v i γ : Λ))
    (hint_ur : ∀ j : ι_ur, ∀ γ ∈ I_ur j, ρ_int γ = 1)
    (hint_Q : ∀ s ∈ S_frob, Polynomial.aeval (ρ_int s : Matrix (Fin a) (Fin a) Λ) (Q s) = 0)
    (hint_det : ∀ g : G, GeneralLinearGroup.det (ρ_int g) = χ_det g) :
    (∀ A : ArtinLocalAlg Λ k,
      (artinOrdinaryLift ρ_int hred A :
        (GaloisDeformation.framedDeformationFunctor (Λ := Λ) ρ₀).obj A) ∈
        (ordinaryMinimalFramedSubfunctor ρ₀ D I_ord δ I_ur S_frob Q χ_det).obj A) ∧
    (∀ {A B : ArtinLocalAlg Λ k} (f : A ⟶ B),
      GaloisDeformation.FramedLift.map f (artinOrdinaryLift ρ_int hred A) =
        artinOrdinaryLift ρ_int hred B) ∧
    (∀ (A : ArtinLocalAlg Λ k) (g : G),
      ((artinOrdinaryLift ρ_int hred A).hom g : Matrix (Fin a) (Fin a) A.obj.left).charpoly =
        (ρ_int g : Matrix (Fin a) (Fin a) Λ).charpoly.map (algebraMap Λ A.obj.left) ∧
      ((artinOrdinaryLift ρ_int hred A).hom g : Matrix (Fin a) (Fin a) A.obj.left).trace =
        algebraMap Λ A.obj.left (ρ_int g : Matrix (Fin a) (Fin a) Λ).trace ∧
      ((artinOrdinaryLift ρ_int hred A).hom g : Matrix (Fin a) (Fin a) A.obj.left).det =
        algebraMap Λ A.obj.left (ρ_int g : Matrix (Fin a) (Fin a) Λ).det) := by
  refine ⟨fun A ↦ ⟨fun v ↦ ⟨fun d i j hij ↦ ?_, fun γ i ↦ ?_⟩, fun j γ hγ ↦ ?_,
    fun s hs ↦ ?_, fun g ↦ ?_⟩, fun {A B} f ↦ ?_, fun A g ↦ ?_⟩
  · change algebraMap Λ A.obj.left ((ρ_int d.1 : Matrix (Fin a) (Fin a) Λ) i j) = 0
    rw [hint_up v d i j hij, map_zero]
  · change algebraMap Λ A.obj.left ((ρ_int γ.1.1 : Matrix (Fin a) (Fin a) Λ) i i) =
      algebraMap Λ A.obj.left (δ v i γ : Λ)
    rw [hint_diag v γ i]
  · rw [artinOrdinaryLift_hom_apply, hint_ur j γ hγ, map_one]
  · have hval : ((artinOrdinaryLift ρ_int hred A).hom s : Matrix (Fin a) (Fin a) A.obj.left) =
        (Algebra.ofId Λ A.obj.left).mapMatrix (ρ_int s : Matrix (Fin a) (Fin a) Λ) := rfl
    rw [hval, Polynomial.aeval_algHom_apply, hint_Q s hs, map_zero]
  · apply Units.ext
    change ((algebraMap Λ A.obj.left).mapMatrix (ρ_int g : Matrix (Fin a) (Fin a) Λ)).det =
      algebraMap Λ A.obj.left (χ_det g : Λ)
    rw [← RingHom.map_det, ← hint_det g]; rfl
  · ext g i j
    rw [GaloisDeformation.FramedLift.map_hom_apply]
    change f.hom.left.hom (algebraMap Λ A.obj.left ((ρ_int g : Matrix (Fin a) (Fin a) Λ) i j)) =
      algebraMap Λ B.obj.left ((ρ_int g : Matrix (Fin a) (Fin a) Λ) i j)
    exact f.hom.left.hom.commutes _
  · have hmat : ((artinOrdinaryLift ρ_int hred A).hom g : Matrix (Fin a) (Fin a) A.obj.left) =
        (algebraMap Λ A.obj.left).mapMatrix (ρ_int g : Matrix (Fin a) (Fin a) Λ) := rfl
    refine ⟨?_, ?_, ?_⟩
    · rw [hmat, RingHom.mapMatrix_apply, ← Matrix.charpoly_map]
    · rw [hmat]; simp [Matrix.trace, map_sum]
    · rw [hmat, ← RingHom.map_det]

/-- **Multi-Place Geraghty Ordinary `1`-Cocycle Submodule**: the `k`-subspace of
`Z¹(G, Ad(ρ₀))` consisting of `1`-cocycles taking upper-triangular values on every `D v` and
strictly upper-triangular (zero-diagonal) values on every inertial subgroup `I_ord v`. -/
@[expose]
def ordinaryCocycleSubmodule {k : Type*} [Field k] {G : Type*} [Group G] {a : ℕ}
    {ι_ord : Type*} (ρ₀ : G →* GeneralLinearGroup (Fin a) k) (D : ι_ord → Subgroup G)
    (I_ord : ∀ v : ι_ord, Subgroup (D v)) :
    Submodule k (NumberTheory.oneCocycleSubmodule k G (GaloisDeformation.AdjointModule ρ₀)) where
  carrier := { z | ∀ v : ι_ord,
    (∀ d : D v, ∀ i j : Fin a, j < i → (z.1 d.1).toMatrix i j = 0) ∧
    (∀ γ : I_ord v, ∀ i j : Fin a, j ≤ i → (z.1 γ.1.1).toMatrix i j = 0) }
  add_mem' {z₁ z₂} h₁ h₂ v :=
    ⟨fun d i j hij ↦ by
      change (z₁.1 d.1).toMatrix i j + (z₂.1 d.1).toMatrix i j = 0
      rw [(h₁ v).1 d i j hij, (h₂ v).1 d i j hij, add_zero],
     fun γ i j hij ↦ by
      change (z₁.1 γ.1.1).toMatrix i j + (z₂.1 γ.1.1).toMatrix i j = 0
      rw [(h₁ v).2 γ i j hij, (h₂ v).2 γ i j hij, add_zero]⟩
  zero_mem' v := ⟨fun _ _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl⟩
  smul_mem' c {z} hz v :=
    ⟨fun d i j hij ↦ by
      change c * (z.1 d.1).toMatrix i j = 0
      rw [(hz v).1 d i j hij, mul_zero],
     fun γ i j hij ↦ by
      change c * (z.1 γ.1.1).toMatrix i j = 0
      rw [(hz v).2 γ i j hij, mul_zero]⟩

/-- Membership criterion for `ordinaryCocycleSubmodule`. -/
theorem mem_ordinaryCocycleSubmodule_iff {k : Type*} [Field k] {G : Type*} [Group G] {a : ℕ}
    {ι_ord : Type*} (ρ₀ : G →* GeneralLinearGroup (Fin a) k) (D : ι_ord → Subgroup G)
    (I_ord : ∀ v : ι_ord, Subgroup (D v))
    (z : NumberTheory.oneCocycleSubmodule k G (GaloisDeformation.AdjointModule ρ₀)) :
    z ∈ ordinaryCocycleSubmodule ρ₀ D I_ord ↔
      ∀ v : ι_ord,
        (∀ d : D v, ∀ i j : Fin a, j < i → (z.1 d.1).toMatrix i j = 0) ∧
        (∀ γ : I_ord v, ∀ i j : Fin a, j ≤ i → (z.1 γ.1.1).toMatrix i j = 0) := Iff.rfl

private lemma snd_infinitesimalLift_entry {k : Type*} [Field k] {G : Type*} [Monoid G] {a : ℕ}
    {ρ₀ : G →* GeneralLinearGroup (Fin a) k}
    (z : NumberTheory.oneCocycleSubmodule k G (GaloisDeformation.AdjointModule ρ₀))
    (g : G) (i j : Fin a) :
    ((GeneralLinearGroup.infinitesimalLiftOfCocycle
      (GaloisDeformation.isAdjointCocycle_of_mem_oneCocycleSubmodule z) g :
      Matrix (Fin a) (Fin a) (DualNumber k)) i j).snd =
      ((z.1 g).toMatrix * (ρ₀ g : Matrix (Fin a) (Fin a) k)) i j := by
  change ((((1 : Matrix (Fin a) (Fin a) (DualNumber k)) +
      (z.1 g).toMatrix.map (TrivSqZeroExt.inr : k → DualNumber k)) *
      (ρ₀ g : Matrix (Fin a) (Fin a) k).map (TrivSqZeroExt.inl : k → DualNumber k)) i j).snd = _
  rw [add_mul, one_mul, Matrix.add_apply, TrivSqZeroExt.snd_add, Matrix.map_apply,
    TrivSqZeroExt.snd_inl, zero_add, Matrix.mul_apply, Matrix.mul_apply, TrivSqZeroExt.snd_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Matrix.map_apply, Matrix.map_apply, TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_inr,
    TrivSqZeroExt.snd_inr, TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl, smul_zero, zero_add,
    op_smul_eq_smul, smul_eq_mul, mul_comm]

/-- **Exact Tangent-Space Identification for Multi-Place Ordinary Borel Framed Deformations**
(Geraghty 2019, §3.1; Thorne 2012, §4.2): the `k`-linear tangent space of
`ordinaryBorelFramedSubfunctor ρ₀ D I_ord δ` is canonically isomorphic to
`ordinaryCocycleSubmodule ρ₀ D I_ord` (cocycles upper-triangular on `D v` and strictly
upper-triangular on `I_ord v`). -/
theorem ordinaryBorelFramedSubfunctor_tangent_equiv {Λ : Type*} [CommRing Λ] {k : Type*} [Field k]
    [Algebra Λ k] {G : Type*} [Group G] {a : ℕ} {ι_ord : Type*}
    (ρ₀ : G →* GeneralLinearGroup (Fin a) k) (D : ι_ord → Subgroup G)
    (I_ord : ∀ v : ι_ord, Subgroup (D v)) (δ : ∀ v : ι_ord, Fin a → (I_ord v →* Λˣ))
    (hρ₀_up : ∀ v : ι_ord, ∀ d : D v, ∀ i j : Fin a, j < i →
      (ρ₀ d.1 : Matrix (Fin a) (Fin a) k) i j = 0)
    (hρ₀_diag : ∀ v : ι_ord, ∀ γ : I_ord v, ∀ i : Fin a,
      (ρ₀ γ.1.1 : Matrix (Fin a) (Fin a) k) i i = algebraMap Λ k (δ v i γ : Λ)) :
    let F := ordinaryBorelFramedSubfunctor (Λ := Λ) ρ₀ D I_ord δ
    let _ := (ordinaryBorelFramedSubfunctor_strong_and_properties (Λ := Λ) ρ₀ D I_ord δ
      hρ₀_up hρ₀_diag).1
    Nonempty (TangentSpace F.toFunctor ≃ₗ[k] ordinaryCocycleSubmodule ρ₀ D I_ord) ∧
    Module.finrank k (TangentSpace F.toFunctor) =
      Module.finrank k (ordinaryCocycleSubmodule ρ₀ D I_ord) := by
  intro F _
  let eFull := GaloisDeformation.framedTangentCohomologyLinearEquiv (Λ := Λ) ρ₀
  have hmem : ∀ z : NumberTheory.oneCocycleSubmodule k G (GaloisDeformation.AdjointModule ρ₀),
      eFull z ∈ deformationTangentSubmodule F ↔ z ∈ ordinaryCocycleSubmodule ρ₀ D I_ord := by
    intro z
    rw [mem_deformationTangentSubmodule_iff]
    let ρz : GaloisDeformation.FramedLift ρ₀ (ArtinLocalAlg.dualNumbers Λ k) := (eFull z).val
    change (ρz : (GaloisDeformation.framedDeformationFunctor (Λ := Λ) ρ₀).obj
        (ArtinLocalAlg.dualNumbers Λ k)) ∈
      (ordinaryBorelFramedSubfunctor ρ₀ D I_ord δ).obj (ArtinLocalAlg.dualNumbers Λ k) ↔ _
    rw [mem_ordinaryBorelFramedSubfunctor_iff, mem_ordinaryCocycleSubmodule_iff]
    have hhom : ∀ g : G, ρz.hom g = GeneralLinearGroup.infinitesimalLiftOfCocycle
        (GaloisDeformation.isAdjointCocycle_of_mem_oneCocycleSubmodule z) g :=
      GaloisDeformation.framedTangentCohomologyLinearEquiv_apply_hom (Λ := Λ) ρ₀ z
    refine forall_congr' fun v ↦ ⟨fun ⟨hup, hdg⟩ ↦ ?_, fun ⟨hz_up, hz_str⟩ ↦ ?_⟩
    · have hz_up : ∀ d : D v, ∀ i j : Fin a, j < i → (z.1 d.1).toMatrix i j = 0 := by
        intro d
        have hM_up : ∀ i j : Fin a, j < i →
            ((z.1 d.1).toMatrix * (ρ₀ d.1 : Matrix (Fin a) (Fin a) k)) i j = 0 := fun i j hij ↦ by
          have h0 := hup d i j hij
          rw [hhom d.1] at h0
          have hs := congrArg TrivSqZeroExt.snd h0
          rw [snd_infinitesimalLift_entry] at hs
          exact hs
        have hinv := (GeraghtyOrdRing.isUpperBorel_inv_gl (ρ₀ d.1) (hρ₀_up v d)).1
        have hmul := (upperTri_mul_diag hM_up hinv).1
        intro i j hij
        have heq : (z.1 d.1).toMatrix =
            ((z.1 d.1).toMatrix * (ρ₀ d.1 : Matrix (Fin a) (Fin a) k)) *
              (((ρ₀ d.1)⁻¹ : GL (Fin a) k) : Matrix (Fin a) (Fin a) k) := by
          rw [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
        rw [heq]; exact hmul i j hij
      refine ⟨hz_up, fun γ i j hij ↦ ?_⟩
      rcases lt_or_eq_of_le hij with hlt | rfl
      · exact hz_up γ.1 i j hlt
      · have h0 := hdg γ j
        rw [hhom γ.1.1] at h0
        have hs := congrArg TrivSqZeroExt.snd h0
        rw [snd_infinitesimalLift_entry,
          (upperTri_mul_diag (hz_up γ.1) (hρ₀_up v γ.1)).2 j] at hs
        have hrhs : (algebraMap Λ (ArtinLocalAlg.dualNumbers Λ k).obj.left (δ v j γ : Λ)).snd =
            0 := rfl
        rw [hrhs] at hs
        have hu : (ρ₀ γ.1.1 : Matrix (Fin a) (Fin a) k) j j ≠ 0 := by
          intro hz0
          have h1 := (GeraghtyOrdRing.isUpperBorel_inv_gl (ρ₀ γ.1.1) (hρ₀_up v γ.1)).2 j
          change (((ρ₀ γ.1.1)⁻¹ : GL (Fin a) k) : Matrix (Fin a) (Fin a) k) j j *
            (ρ₀ γ.1.1 : Matrix (Fin a) (Fin a) k) j j = 1 at h1
          rw [hz0, mul_zero] at h1
          exact zero_ne_one h1
        exact (mul_eq_zero.mp hs).resolve_right hu
    · refine ⟨fun d i j hij ↦ ?_, fun γ i ↦ ?_⟩
      · rw [hhom d.1]
        refine TrivSqZeroExt.ext ?_ ?_
        · have hf := congrArg (fun M : GL (Fin a) k ↦ (M : Matrix (Fin a) (Fin a) k) i j)
            (GeneralLinearGroup.map_fstHom_infinitesimalLiftOfCocycle_apply
              (GaloisDeformation.isAdjointCocycle_of_mem_oneCocycleSubmodule z) d.1)
          exact hf.trans (hρ₀_up v d i j hij)
        · rw [snd_infinitesimalLift_entry]
          exact (upperTri_mul_diag (hz_up d) (hρ₀_up v d)).1 i j hij
      · rw [hhom γ.1.1]
        refine TrivSqZeroExt.ext ?_ ?_
        · have hf := congrArg (fun M : GL (Fin a) k ↦ (M : Matrix (Fin a) (Fin a) k) i i)
            (GeneralLinearGroup.map_fstHom_infinitesimalLiftOfCocycle_apply
              (GaloisDeformation.isAdjointCocycle_of_mem_oneCocycleSubmodule z) γ.1.1)
          exact hf.trans (hρ₀_diag v γ i)
        · rw [snd_infinitesimalLift_entry,
            (upperTri_mul_diag (hz_up γ.1) (hρ₀_up v γ.1)).2 i, hz_str γ i i le_rfl, zero_mul]
          rfl
  have hcomap : (deformationTangentSubmodule F).comap eFull.toLinearMap =
      ordinaryCocycleSubmodule ρ₀ D I_ord := Submodule.ext hmem
  let e : TangentSpace F.toFunctor ≃ₗ[k] ordinaryCocycleSubmodule ρ₀ D I_ord :=
    (subfunctorTangentLinearEquiv F).trans
      ((LinearEquiv.ofEq _ _ (Submodule.map_comap_eq_of_surjective eFull.surjective
        (deformationTangentSubmodule F)).symm).trans
      ((eFull.submoduleMap _).symm.trans (LinearEquiv.ofEq _ _ hcomap)))
  exact ⟨⟨e⟩, e.finrank_eq⟩


/-- **Ordinary Flag Uniqueness & Geraghty Framed Dimension Package**:
under a dominant weight `w` (`GeraghtyOrdLocal.IsDominantWeight w`, e.g. from
`exists_dominantOrdWeight_realizing_pelJumps`) with separated inertial diagonal characters on
`I ≤ G`:
1. the ordered Borel flag is unique over any commutative ring with unit-separated inertial
   differences, and over a field `E` the centralizer equals `borelCentralizer ρ`;
2. Geraghty's ordinary framed tangent-obstruction rank formula yields
   `rank ((M_a / cent) × H1ord) = a² + d_K · a(a-1)/2 + rank H2ord`, reducing when
   `Subsingleton H2ord` to `ordRelDim a d_K = a² + d_K · a(a-1)/2`, matching Kisin's framed
   crystalline dimension! -/
theorem ordinary_flag_uniqueness_and_geraghty_framed_dim {a dK : ℕ} (ha : 1 ≤ a) (hdK : 1 ≤ dK)
    {E G : Type u} [Field E] [Group G] {w : Fin a → ℤ} (hw : GeraghtyOrdLocal.IsDominantWeight w)
    {ρ : G →* GeneralLinearGroup (Fin a) E} (I : Subgroup G)
    (hρ : ∀ γ ∈ I, ρ γ ∈ GeraghtyOrdLocal.borelSubgrp a E)
    (hchar : ∀ i j : Fin a,
      GeraghtyOrdLocal.shiftedWeight w i ≠ GeraghtyOrdLocal.shiftedWeight w j →
      ∃ γ ∈ I, (ρ γ : Matrix (Fin a) (Fin a) E) i i ≠ (ρ γ : Matrix (Fin a) (Fin a) E) j j) :
    (∀ g : GeneralLinearGroup (Fin a) E,
      (∀ γ ∈ I, g⁻¹ * ρ γ * g ∈ GeraghtyOrdLocal.borelSubgrp a E) →
      (∀ γ ∈ I, ∀ j : Fin a,
        ((g⁻¹ * ρ γ * g : GeneralLinearGroup (Fin a) E) : Matrix (Fin a) (Fin a) E) j j =
          (ρ γ : Matrix (Fin a) (Fin a) E) j j) →
      g ∈ GeraghtyOrdLocal.borelSubgrp a E ∧
        GeraghtyOrdLocal.FixesStdFlag (g : Matrix (Fin a) (Fin a) E)) ∧
    GeraghtyOrdLocal.centralizerSubmod ρ = GeraghtyOrdLocal.borelCentralizer ρ ∧
    GeraghtyOrdLocal.ordRelDim a dK + GeraghtyOrdLocal.ordCodim a dK =
      GeraghtyOrdLocal.fullRelDim a dK ∧
    (∀ {H0u H1u H2u H1ord H2ord : Type u}
      [AddCommGroup H0u] [Module E H0u] [Module.Finite E H0u]
      [AddCommGroup H1u] [Module E H1u] [Module.Finite E H1u]
      [AddCommGroup H2u] [Module E H2u] [Module.Finite E H2u]
      [AddCommGroup H1ord] [Module E H1ord] [Module.Finite E H1ord]
      [AddCommGroup H2ord] [Module E H2ord] [Subsingleton H2ord]
      (f0 : H0u →ₗ[E] GeraghtyOrdLocal.borelCentralizer ρ)
      (f1 : GeraghtyOrdLocal.borelCentralizer ρ →ₗ[E] (Fin a → E))
      (f2 : (Fin a → E) →ₗ[E] H1u) (f3 : H1u →ₗ[E] H1ord)
      (f4 : H1ord →ₗ[E] (Fin a → E)) (f5 : (Fin a → E) →ₗ[E] H2u) (f6 : H2u →ₗ[E] H2ord),
      Function.Injective f0 → Function.Exact f0 f1 → Function.Exact f1 f2 →
      Function.Exact f2 f3 → Function.Exact f3 f4 → Function.Exact f4 f5 →
      Function.Exact f5 f6 → Function.Surjective f6 →
      Module.rank E H1u = Module.rank E H0u + Module.rank E H2u +
        (dK : Cardinal) * Module.rank E (GeraghtyOrdLocal.unipotentSubmod a E) →
      Module.rank E ((Matrix (Fin a) (Fin a) E ⧸ GeraghtyOrdLocal.centralizerSubmod ρ) × H1ord) =
        (GeraghtyOrdLocal.ordRelDim a dK : Cardinal)) := by
  have hinj := (GeraghtyOrdLocal.injective_and_gap_shiftedWeight hw).1
  have hsep : ∀ i j : Fin a, i ≠ j → ∃ γ ∈ I,
      IsUnit ((ρ γ : Matrix (Fin a) (Fin a) E) i i - (ρ γ : Matrix (Fin a) (Fin a) E) j j) := by
    intro i j hij
    obtain ⟨γ, hγ, hne⟩ := hchar i j (fun h ↦ hij (hinj h))
    exact ⟨γ, hγ, (sub_ne_zero.mpr hne).isUnit⟩
  refine ⟨fun g hB hD ↦ GeraghtyOrdLocal.unique_ordFlag_of_unit_sep I hρ hsep hB hD,
    GeraghtyOrdLocal.cent_eq_borelCentralizer hw I hρ hchar,
    (GeraghtyOrdLocal.ordRelDim_add_codim_and_double a dK ha).1,
    fun f0 f1 f2 f3 f4 f5 f6 hf0 h01 h12 h23 h34 h45 h56 hf6 hep ↦
      (GeraghtyOrdLocal.geraghty_ord_framed_dim ha hdK hw I hρ hchar
        f0 f1 f2 f3 f4 f5 f6 hf0 h01 h12 h23 h34 h45 h56 hf6 hep).1⟩

end LocalOrdinaryBorelConditions

/-! ## Section 2: Twists, Polarized Duality & Local-Global Minimal vs. Ordinary Selmer Bounds -/

section TwistsDualityAndSelmerComparison

/-- **Bridge from `GeraghtyOrdLift.IsOrdPolarizedRep` to `IsConjugateSelfDual`**:
any representation satisfying Geraghty's polarized equation
`ρ(τ g) = χ(g) • (J * (ρ g)⁻¹ᵀ * J⁻¹)` for an involutive automorphism `τ : G ≃* G` satisfies
`IsConjugateSelfDual τ χ ρ J⁻¹` (so ALL polarized conjugate-self-duality theorems in
`SeedFrobeniusMatch`, `ResidualTangentParity`, `RibetPlusSelmer`, and `AdjointSelmerVanishing`
apply directly!). -/
theorem isConjugateSelfDual_of_isOrdPolarizedRep {R G : Type*} [CommRing R] [Group G] {a : ℕ}
    {τ : G ≃* G} {χ : G →* Rˣ} {J : GL (Fin a) R} {ρ : G →* GL (Fin a) R}
    (hpol : GeraghtyOrdLift.IsOrdPolarizedRep τ.toMonoidHom χ J ρ) :
    IsConjugateSelfDual τ χ ρ J⁻¹ := by
  rw [isConjugateSelfDual_iff_pairing]
  intro g
  have heq := hpol.2.2 g
  have h1 := congrArg (fun M ↦ ((ρ g : Matrix (Fin a) (Fin a) R)ᵀ *
    ((J⁻¹ : GL (Fin a) R) : Matrix (Fin a) (Fin a) R)) * M) heq
  have hcan : (ρ g : Matrix (Fin a) (Fin a) R)ᵀ *
      (((ρ g)⁻¹ : GL (Fin a) R) : Matrix (Fin a) (Fin a) R)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      Matrix.transpose_one]
  have hJI : ((J⁻¹ : GL (Fin a) R) : Matrix (Fin a) (Fin a) R) *
      (J : Matrix (Fin a) (Fin a) R) = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hrhs : ((ρ g : Matrix (Fin a) (Fin a) R)ᵀ *
      ((J⁻¹ : GL (Fin a) R) : Matrix (Fin a) (Fin a) R)) *
      ((χ g : R) • ((J : Matrix (Fin a) (Fin a) R) *
        (((ρ g)⁻¹ : GL (Fin a) R) : Matrix (Fin a) (Fin a) R)ᵀ *
        ((J⁻¹ : GL (Fin a) R) : Matrix (Fin a) (Fin a) R))) =
      (χ g : R) • ((J⁻¹ : GL (Fin a) R) : Matrix (Fin a) (Fin a) R) := by
    rw [Matrix.mul_smul]
    congr 1
    calc ((ρ g : Matrix (Fin a) (Fin a) R)ᵀ * ((J⁻¹ : GL (Fin a) R) : Matrix _ _ _)) *
          ((J : Matrix _ _ _) * (((ρ g)⁻¹ : GL (Fin a) R) : Matrix _ _ _)ᵀ *
            ((J⁻¹ : GL (Fin a) R) : Matrix _ _ _))
        = (ρ g : Matrix _ _ _)ᵀ * ((((J⁻¹ : GL (Fin a) R) : Matrix _ _ _) *
            (J : Matrix _ _ _)) * (((ρ g)⁻¹ : GL (Fin a) R) : Matrix _ _ _)ᵀ) *
            ((J⁻¹ : GL (Fin a) R) : Matrix _ _ _) := by simp only [Matrix.mul_assoc]
      _ = ((ρ g : Matrix _ _ _)ᵀ * (((ρ g)⁻¹ : GL (Fin a) R) : Matrix _ _ _)ᵀ) *
            ((J⁻¹ : GL (Fin a) R) : Matrix _ _ _) := by
          rw [hJI, Matrix.one_mul, Matrix.mul_assoc]
      _ = ((J⁻¹ : GL (Fin a) R) : Matrix _ _ _) := by rw [hcan, Matrix.one_mul]
  simpa only [Matrix.mul_assoc, MulEquiv.coe_toMonoidHom] using h1.trans hrhs

/-- **Twist Compatibility of Local Borel-Ordinary Conditions & Polarized Conjugate Self-Duality**:
twisting `ρ : G →* GL (Fin a) R` by any character `μ : G →* Rˣ` preserves `IsLocallyBorelOrdinary`
(with twisted diagonal characters `i ↦ (μ ∘ ι) * δ i`) and `IsConjugateSelfDual` (with twisted
multiplier `χ * μ * (μ ∘ τ)`). -/
theorem ordinaryBorel_twistRep_compat {R G D : Type*} [CommRing R] [Group G] [Group D] {a : ℕ}
    (ι : D →* G) (δ : Fin a → (D →* Rˣ)) (μ : G →* Rˣ) (ρ : G →* GL (Fin a) R) :
    (GeraghtyOrdLift.IsLocallyBorelOrdinary ι δ ρ →
      GeraghtyOrdLift.IsLocallyBorelOrdinary ι (fun i ↦ (μ.comp ι) * δ i)
        (GaloisLatticeReduction.twistRep μ ρ)) ∧
    (∀ {τ : G ≃* G} {χ : G →* Rˣ} {J : GL (Fin a) R},
      IsConjugateSelfDual τ χ ρ J →
      IsConjugateSelfDual τ (χ * μ * μ.comp τ.toMonoidHom)
        (GaloisLatticeReduction.twistRep μ ρ) J) := by
  refine ⟨fun hord ↦ ⟨fun d i j hij ↦ ?_, fun d i ↦ ?_⟩,
    fun hsd ↦ SeedGaloisCompat.isConjugateSelfDual_twistRep μ hsd⟩
  · change (GaloisLatticeReduction.twistRep μ ρ (ι d) : Matrix (Fin a) (Fin a) R) i j = 0
    rw [GaloisLatticeReduction.twistRep_val, Matrix.smul_apply, hord.1 d hij, smul_zero]
  · change (GaloisLatticeReduction.twistRep μ ρ (ι d) : Matrix (Fin a) (Fin a) R) i i =
      (((μ.comp ι) * δ i) d : R)
    rw [GaloisLatticeReduction.twistRep_val, Matrix.smul_apply, hord.2 d i, smul_eq_mul]
    rfl

/-- **Polarized Conjugate-Place Ordinary Transfer & Ring-Homomorphism Pushforward Compatibility**:
any ring homomorphism `φ : R →+* S` preserves BOTH `IsLocallyBorelOrdinary` and `IsOrdPolarizedRep`
(with `stdOrdPolarization`), commuting with conjugate-place transfer `dualOrdCharacters`. -/
theorem ordinaryBorel_polarized_and_pushforward_compat {R S G D : Type*} [CommRing R] [CommRing S]
    [Group G] [Group D] {a : ℕ} (φ : R →+* S) {τ : G →* G} {χ : G →* Rˣ} {ι : D →* G}
    {δ : Fin a → (D →* Rˣ)} {ρ : G →* GL (Fin a) R}
    (hpol : GeraghtyOrdLift.IsOrdPolarizedRep τ χ (GeraghtyOrdLift.stdOrdPolarization R a) ρ)
    (hord : GeraghtyOrdLift.IsLocallyBorelOrdinary ι δ ρ) :
    GeraghtyOrdLift.IsLocallyBorelOrdinary (τ.comp ι) (GeraghtyOrdLift.dualOrdCharacters χ ι δ) ρ ∧
    GeraghtyOrdLift.IsOrdPolarizedRep τ (SeedGaloisCompat.mapChar φ χ)
      (GeraghtyOrdLift.stdOrdPolarization S a) (mapGLRep φ ρ) ∧
    GeraghtyOrdLift.IsLocallyBorelOrdinary ι (fun i ↦ SeedGaloisCompat.mapChar φ (δ i))
      (mapGLRep φ ρ) ∧
    GeraghtyOrdLift.IsLocallyBorelOrdinary (τ.comp ι)
      (GeraghtyOrdLift.dualOrdCharacters (SeedGaloisCompat.mapChar φ χ) ι
        (fun i ↦ SeedGaloisCompat.mapChar φ (δ i)))
      (mapGLRep φ ρ) := by
  have htau := GeraghtyOrdLift.locallyBorelOrdinary_comp_tau hpol hord
  have hpolS : GeraghtyOrdLift.IsOrdPolarizedRep τ (SeedGaloisCompat.mapChar φ χ)
      (GeraghtyOrdLift.stdOrdPolarization S a) (mapGLRep φ ρ) := by
    refine ⟨hpol.1, GeraghtyOrdLift.stdOrdPolarization_transpose S a, fun g ↦ ?_⟩
    have hJmap : (GeraghtyOrdLift.stdOrdPolarization S a : Matrix (Fin a) (Fin a) S) =
        (GeraghtyOrdLift.stdOrdPolarization R a : Matrix (Fin a) (Fin a) R).map φ := by
      ext i j
      rw [Matrix.map_apply, GeraghtyOrdLift.stdOrdPolarization_apply,
        GeraghtyOrdLift.stdOrdPolarization_apply]
      split_ifs <;> simp
    have hJinv_map : (((GeraghtyOrdLift.stdOrdPolarization S a)⁻¹ : GL (Fin a) S) :
        Matrix (Fin a) (Fin a) S) =
        (((GeraghtyOrdLift.stdOrdPolarization R a)⁻¹ : GL (Fin a) R) :
          Matrix (Fin a) (Fin a) R).map φ := by
      ext i j
      rw [Matrix.map_apply, GeraghtyOrdLift.stdOrdPolarization_inv,
        GeraghtyOrdLift.stdOrdPolarization_inv, Matrix.smul_apply, Matrix.smul_apply,
        hJmap, Matrix.map_apply, map_zsmul]
    have hinv_map : (((mapGLRep φ ρ g)⁻¹ : GL (Fin a) S) : Matrix (Fin a) (Fin a) S) =
        (((ρ g)⁻¹ : GL (Fin a) R) : Matrix (Fin a) (Fin a) R).map φ := by
      rw [← map_inv (mapGLRep φ ρ), mapGLRep_val, map_inv]
    have hg := congrArg (Matrix.map · φ) (hpol.2.2 g)
    have hmul_map : ∀ M₁ M₂ : Matrix (Fin a) (Fin a) R,
        (M₁ * M₂).map φ = M₁.map φ * M₂.map φ := fun M₁ M₂ ↦ by
      ext p q; simp [Matrix.mul_apply, map_sum, map_mul]
    rw [mapGLRep_val, hJmap, hJinv_map, hinv_map, hg, ← Matrix.transpose_map, ← hmul_map,
      ← hmul_map, SeedGaloisCompat.mapChar_val]
    ext p q
    rw [Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul,
      map_mul, Matrix.map_apply]
  have hordS : GeraghtyOrdLift.IsLocallyBorelOrdinary ι
      (fun i ↦ SeedGaloisCompat.mapChar φ (δ i)) (mapGLRep φ ρ) := by
    refine ⟨fun d i j hij ↦ ?_, fun d i ↦ ?_⟩
    · rw [mapGLRep_val, Matrix.map_apply, hord.1 d hij, map_zero]
    · rw [mapGLRep_val, Matrix.map_apply, hord.2 d i, SeedGaloisCompat.mapChar_val]
  exact ⟨htau, hpolS, hordS, GeraghtyOrdLift.locallyBorelOrdinary_comp_tau hpolS hordS⟩


/-- **Complex-Conjugation Parity Splitting & Index-2 Sign-Space Bound for Unramified Selmer
Subspaces** (`2 ≠ 0`): packages the odd-characteristic involution parity decomposition and index-2
sign-space upper bound from `SelmerParityBound`. -/
theorem finrank_unramifiedSelmer_parity_and_index_two {K G : Type u} [Field K] [Group G]
    (h2 : (2 : K) ≠ 0) (A : Rep.{u} K G) (H : Subgroup G) (c : G) (hc : c * c = 1)
    (hcH : ∀ h ∈ H, c * h * c ∈ H) (hcov : ∀ g : G, g ∈ H ∨ c * g ∈ H) (ε : K) (hε2 : ε * ε = 1)
    (hAc : A.ρ c = ε • LinearMap.id) {ι_p : Type*} (I_p : ι_p → Subgroup H)
    (hcI : ∀ v : ι_p, ∃ v' : ι_p,
      ∀ h ∈ I_p v, RibetLatticeExtension.subgroupConjInvolution H c hc hcH h ∈ I_p v')
    [Module.Finite K (groupCohomology.H1 (Rep.res H.subtype A))] :
    Module.finrank K (SelmerParityBound.unramifiedSelmerSubmodule (Rep.res H.subtype A) I_p) =
      Module.finrank K (SelmerParityBound.unramifiedSelmerSubmodule (Rep.res H.subtype A) I_p ⊓
        SelmerParityBound.h1PureConjSignSpace A H c hc hcH ε hε2 hAc 1 : Submodule K _) +
      Module.finrank K (SelmerParityBound.unramifiedSelmerSubmodule (Rep.res H.subtype A) I_p ⊓
        SelmerParityBound.h1PureConjSignSpace A H c hc hcH ε hε2 hAc (-1) : Submodule K _) ∧
    Module.finrank K
        (SelmerParityBound.unramifiedSelmerSubmodule A (fun v ↦ (I_p v).map H.subtype)) ≤
      Module.finrank K (SelmerParityBound.unramifiedSelmerSubmodule (Rep.res H.subtype A) I_p ⊓
        SelmerParityBound.h1PureConjSignSpace A H c hc hcH ε hε2 hAc ε : Submodule K _) :=
  ⟨SelmerParityBound.finrank_unramifiedSelmer_eq_plus_add_minus h2 A H c hc hcH ε hε2 hAc I_p hcI,
   SelmerParityBound.finrank_unramifiedSelmer_le_sign_of_index_two h2 A H c hc hcH hcov ε hε2 hAc
     I_p⟩

/-- **Simultaneous Untwisted & Tate-Twisted Non-Resonant Minimal Selmer Rigidity** (`2 ≠ 0`):
under a generating family of decomposition subgroups containing a common Schur subgroup `H` with
non-resonant Frobenius eigenvalues (both untwisted and relative to `χ_cyc`), BOTH the untwisted
tangent Selmer subspace `Sel_ur(G, ad⁺(ρ))` AND the Tate-twisted dual Selmer subspace
`Sel_ur(G, ad⁺(ρ) ⊗ χ_cyc⁻¹)` vanish identically (`= ⊥`). -/
theorem nonresonant_untwisted_and_tateTwisted_selmer_eq_bot {K G ι : Type u} [Field K] [Group G]
    [Fintype ι] [DecidableEq ι] [Nonempty ι] {S : Type*} [Nonempty S] (h2 : (2 : K) ≠ 0)
    (ρ : G →* GL ι K) (χ : G →* Kˣ) (J : GL ι K)
    (hsd : IsConjugateSelfDual (MulEquiv.refl G) χ ρ J) (χ_cyc : G →* Kˣ)
    (D : S → Subgroup G) (I : ∀ v : S, Subgroup (D v)) [∀ v : S, (I v).Normal]
    (H : Subgroup G) (hHD : ∀ v : S, H ≤ D v)
    (hschurH : AdjointInflationRestriction.HasScalarCentralizer (ρ.comp H.subtype))
    (hχH : ∀ h ∈ H, χ_cyc h = 1) (hgen : ⨆ v : S, D v = ⊤) (s : ∀ v : S, D v)
    (hs : ∀ (v : S) (d : D v), s v * d * (s v)⁻¹ * d⁻¹ ∈ I v)
    (P : S → GL ι K) (α : S → ι → K)
    (hdiag : ∀ v : S, (P v : Matrix ι ι K) * (ρ (s v).1 : Matrix ι ι K) *
      (((P v)⁻¹ : GL ι K) : Matrix ι ι K) = Matrix.diagonal (α v))
    (hno1 : ∀ (v : S), ∀ X ∈ AdjointInflationRestriction.polarizedAdSubmodule J, X ≠ 0 →
      (ρ (s v).1 : Matrix ι ι K) * X * (ρ (s v).1⁻¹ : Matrix ι ι K) ≠ X)
    (hratio : ∀ (v : S) (i j : ι), α v i ≠ (χ_cyc (s v).1 : K) * α v j) :
    AdjointSelmerVanishing.selmerSubmodule
        (Rep.of (AdjointInflationRestriction.polarizedAdRep ρ χ J hsd)) D
        (fun v ↦ AdjointSelmerVanishing.unramifiedSubmodule
          (Rep.res (D v).subtype
            (Rep.of (AdjointInflationRestriction.polarizedAdRep ρ χ J hsd))) (I v)) = ⊥ ∧
    AdjointSelmerVanishing.selmerSubmodule
        (Rep.of (AdjointSelmerVanishing.charTwist
          (Rep.of (AdjointInflationRestriction.polarizedAdRep ρ χ J hsd)) χ_cyc⁻¹)) D
        (fun v ↦ AdjointSelmerVanishing.unramifiedSubmodule
          (Rep.res (D v).subtype
            (Rep.of (AdjointSelmerVanishing.charTwist
              (Rep.of (AdjointInflationRestriction.polarizedAdRep ρ χ J hsd)) χ_cyc⁻¹)))
          (I v)) = ⊥ :=
  ⟨(AdjointSelmerVanishing.selmerSubmodule_polarizedAdRep_eq_bot_of_nonresonant_generating
      h2 ρ χ J hsd D I H hHD hschurH hgen s hs hno1).1,
   (AdjointSelmerVanishing.selmerSubmodule_tateTwist_polarizedAdRep_eq_bot_of_nonresonant_generating
      h2 ρ χ J hsd χ_cyc D I H hHD hschurH hχH hgen s hs P α hdiag hratio).1⟩


end TwistsDualityAndSelmerComparison

/-! ## Section 3: Explicit Non-Degenerate Ordinary & Polarized Witnesses -/

section OrdinaryWitnesses

private def ordUnit2 : (ZMod 7)ˣ := ⟨2, 4, by decide, by decide⟩
private def ordUnit4 : (ZMod 7)ˣ := ⟨4, 2, by decide, by decide⟩

private def ordDiag3Char (i : Fin 3) : Multiplicative ℤ →* (ZMod 7)ˣ where
  toFun g := match i with
    | ⟨0, _⟩ => 1
    | ⟨1, _⟩ => ordUnit2 ^ Multiplicative.toAdd g
    | ⟨2, _⟩ => ordUnit4 ^ Multiplicative.toAdd g
  map_one' := by fin_cases i <;> simp
  map_mul' _ _ := by fin_cases i <;> simp [_root_.zpow_add]

private def ordDiag3GL (g : Multiplicative ℤ) : GL (Fin 3) (ZMod 7) :=
  ⟨Matrix.diagonal (fun i ↦ (ordDiag3Char i g : ZMod 7)),
   Matrix.diagonal (fun i ↦ ((ordDiag3Char i g)⁻¹ : ZMod 7)),
   by rw [Matrix.diagonal_mul_diagonal]; ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h],
   by rw [Matrix.diagonal_mul_diagonal]; ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]⟩

private def ordRep3 : Multiplicative ℤ →* GL (Fin 3) (ZMod 7) where
  toFun := ordDiag3GL
  map_one' := Units.ext <| by
    ext i j; fin_cases i <;> fin_cases j <;> simp [ordDiag3GL, ordDiag3Char]
  map_mul' g₁ g₂ := Units.ext <| by
    ext i j
    change Matrix.diagonal (fun k ↦ (ordDiag3Char k (g₁ * g₂) : ZMod 7)) i j =
      (Matrix.diagonal (fun k ↦ (ordDiag3Char k g₁ : ZMod 7)) *
        Matrix.diagonal (fun k ↦ (ordDiag3Char k g₂ : ZMod 7))) i j
    rw [Matrix.diagonal_mul_diagonal]
    by_cases hij : i = j
    · subst hij; simp [map_mul]
    · simp [hij]

private lemma ordRep3_isLocallyBorelOrdinary :
    GeraghtyOrdLift.IsLocallyBorelOrdinary (MonoidHom.id (Multiplicative ℤ)) ordDiag3Char ordRep3 :=
  ⟨fun g i j hij ↦ by
    change Matrix.diagonal (fun k ↦ (ordDiag3Char k g : ZMod 7)) i j = 0
    exact Matrix.diagonal_apply_ne _ (ne_of_gt hij),
   fun g i ↦ by
    change Matrix.diagonal (fun k ↦ (ordDiag3Char k g : ZMod 7)) i i = (ordDiag3Char i g : ZMod 7)
    exact Matrix.diagonal_apply_eq _ i⟩

private lemma ordRep3_isOrdPolarized :
    GeraghtyOrdLift.IsOrdPolarizedRep (MonoidHom.id (Multiplicative ℤ))
      (ordDiag3Char 2) (GeraghtyOrdLift.stdOrdPolarization (ZMod 7) 3) ordRep3 := by
  refine ⟨fun _ ↦ rfl, GeraghtyOrdLift.stdOrdPolarization_transpose (ZMod 7) 3, fun g ↦ ?_⟩
  ext i j
  rw [Matrix.smul_apply, GeraghtyOrdLift.stdOrdPolarization_conj_transpose_apply, smul_eq_mul]
  have hinv_entry : (((ordRep3 g)⁻¹ : GL (Fin 3) (ZMod 7)) : Matrix (Fin 3) (Fin 3) (ZMod 7))
      (Fin.rev j) (Fin.rev i) =
      if Fin.rev j = Fin.rev i then
        (((ordDiag3Char (Fin.rev i) g)⁻¹ : (ZMod 7)ˣ) : ZMod 7)
      else 0 := by
    have hinv_eq : (ordRep3 g)⁻¹ = ordRep3 g⁻¹ := (map_inv ordRep3 g).symm
    rw [hinv_eq]
    change Matrix.diagonal (fun k ↦ (ordDiag3Char k g⁻¹ : ZMod 7)) (Fin.rev j) (Fin.rev i) = _
    by_cases h : Fin.rev j = Fin.rev i
    · rw [h, Matrix.diagonal_apply_eq, map_inv, ite_eq_left rfl]
    · rw [Matrix.diagonal_apply_ne _ h, ite_eq_right h]
  rw [hinv_entry]
  have hsign1 : ∀ k : Fin 3, ((GeraghtyOrdLift.ordPolSignVec 3 k : ℤ) : ZMod 7) = 1 := by
    intro k; fin_cases k <;> decide
  rw [hsign1 i, hsign1 j, one_mul, one_mul]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, MonoidHom.id_apply]
    change Matrix.diagonal (fun k ↦ (ordDiag3Char k g : ZMod 7)) i i =
      (ordDiag3Char 2 g : ZMod 7) * (((ordDiag3Char i.rev g)⁻¹ : (ZMod 7)ˣ) : ZMod 7)
    rw [Matrix.diagonal_apply_eq]
    have hmul_u : ordDiag3Char i g * ordDiag3Char i.rev g = ordDiag3Char 2 g := by
      have h24 : ordUnit2 * ordUnit2 = ordUnit4 := Units.ext (by decide)
      fin_cases i
      · simp [ordDiag3Char]
      · simp only [ordDiag3Char, Fin.rev, MonoidHom.coe_mk, OneHom.coe_mk]
        change ordUnit2 ^ Multiplicative.toAdd g * ordUnit2 ^ Multiplicative.toAdd g =
          ordUnit4 ^ Multiplicative.toAdd g
        rw [← mul_zpow, h24]
      · simp [ordDiag3Char]
    have hval := congrArg Units.val (eq_mul_inv_of_mul_eq hmul_u)
    simpa [mul_comm] using hval
  · have hrev : Fin.rev j ≠ Fin.rev i := fun h ↦ hij (Fin.rev_injective h).symm
    rw [ite_eq_right hrev, mul_zero]
    change Matrix.diagonal (fun k ↦ (ordDiag3Char k g : ZMod 7)) i j = 0
    exact Matrix.diagonal_apply_ne _ hij

private example :
    have : Fact (Nat.Prime 7) := ⟨by decide⟩
    let D : Unit → Subgroup (Multiplicative ℤ) := fun _ ↦ ⊤
    let I_ord : ∀ _ : Unit, Subgroup (D ()) := fun _ ↦ ⊤
    let δ : ∀ _ : Unit, Fin 3 → (I_ord () →* (ZMod 7)ˣ) :=
      fun _ i ↦ (ordDiag3Char i).comp ((D ()).subtype.comp (I_ord ()).subtype)
    let F := ordinaryBorelFramedSubfunctor (Λ := ZMod 7) ordRep3 D I_ord δ
    SatisfiesH1 F.toFunctor ∧ SatisfiesH2 F.toFunctor ∧ SatisfiesH4 F.toFunctor ∧
    IsConjugateSelfDual (MulEquiv.refl (Multiplicative ℤ)) (ordDiag3Char 2) ordRep3
      (GeraghtyOrdLift.stdOrdPolarization (ZMod 7) 3)⁻¹ ∧
    GeraghtyOrdLift.IsLocallyBorelOrdinary (MonoidHom.id (Multiplicative ℤ))
      (GeraghtyOrdLift.dualOrdCharacters (ordDiag3Char 2) (MonoidHom.id _) ordDiag3Char) ordRep3 ∧
    GeraghtyOrdLocal.ordRelDim 3 2 = 15 ∧
    GeraghtyOrdLocal.ordRelDim 3 2 + GeraghtyOrdLocal.ordCodim 3 2 =
      GeraghtyOrdLocal.fullRelDim 3 2 := by
  intro _ D I_ord δ F
  have hup : ∀ v : Unit, ∀ d : D v, ∀ i j : Fin 3, j < i →
      (ordRep3 d.1 : Matrix (Fin 3) (Fin 3) (ZMod 7)) i j = 0 :=
    fun _ d i j hij ↦ ordRep3_isLocallyBorelOrdinary.1 d.1 hij
  have hdiag : ∀ v : Unit, ∀ γ : I_ord v, ∀ i : Fin 3,
      (ordRep3 γ.1.1 : Matrix (Fin 3) (Fin 3) (ZMod 7)) i i =
        algebraMap (ZMod 7) (ZMod 7) (δ v i γ : ZMod 7) :=
    fun _ γ i ↦ ordRep3_isLocallyBorelOrdinary.2 γ.1.1 i
  have hsch := ordinaryBorelFramedSubfunctor_strong_and_properties (Λ := ZMod 7) ordRep3 D I_ord δ
    hup hdiag
  have hcsd := isConjugateSelfDual_of_isOrdPolarizedRep (τ := MulEquiv.refl _)
    ordRep3_isOrdPolarized
  have hdual := (ordinaryBorel_polarized_and_pushforward_compat (RingHom.id (ZMod 7))
    ordRep3_isOrdPolarized ordRep3_isLocallyBorelOrdinary).1
  exact ⟨hsch.2.2.1, hsch.2.2.2.1, hsch.2.2.2.2.1, hcsd, hdual, by decide, by decide⟩

private def ordNonSplitMat (n : ℤ) : Matrix (Fin 2) (Fin 2) ℚ :=
  !![(2 : ℚ) ^ n, (2 : ℚ) ^ n - 1; 0, 1]

private lemma ordNonSplitMat_mul (m n : ℤ) :
    ordNonSplitMat m * ordNonSplitMat n = ordNonSplitMat (m + n) := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;>
    simp [ordNonSplitMat, zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]
  ring

private def ordNonSplitRep : Multiplicative ℤ →* GL (Fin 2) ℚ where
  toFun g :=
    let n := Multiplicative.toAdd g
    ⟨ordNonSplitMat n, ordNonSplitMat (-n),
      (ordNonSplitMat_mul n (-n)).trans (by ext i j; fin_cases i <;> fin_cases j <;>
        simp [ordNonSplitMat]),
      (ordNonSplitMat_mul (-n) n).trans (by ext i j; fin_cases i <;> fin_cases j <;>
        simp [ordNonSplitMat])⟩
  map_one' := Units.ext <| by
    ext i j; fin_cases i <;> fin_cases j <;> simp [ordNonSplitMat]
  map_mul' g₁ g₂ := Units.ext <|
    (ordNonSplitMat_mul (Multiplicative.toAdd g₁) (Multiplicative.toAdd g₂)).symm

private def ordUnit2Rat : ℚˣ := Units.mk0 2 (by norm_num)

private def ordNonSplitDiag (i : Fin 2) : Multiplicative ℤ →* ℚˣ where
  toFun g := match i with
    | ⟨0, _⟩ => ordUnit2Rat ^ Multiplicative.toAdd g
    | ⟨1, _⟩ => 1
  map_one' := by fin_cases i <;> simp
  map_mul' _ _ := by fin_cases i <;> simp [_root_.zpow_add]

private example :
    GeraghtyOrdLift.IsLocallyBorelOrdinary (MonoidHom.id (Multiplicative ℤ))
      ordNonSplitDiag ordNonSplitRep ∧
    (ordNonSplitRep (Multiplicative.ofAdd (1 : ℤ)) : Matrix (Fin 2) (Fin 2) ℚ) 0 1 ≠ 0 ∧
    (∀ g : GL (Fin 2) ℚ,
      (∀ γ ∈ (⊤ : Subgroup (Multiplicative ℤ)),
        g⁻¹ * ordNonSplitRep γ * g ∈ GeraghtyOrdLocal.borelSubgrp 2 ℚ) →
      (∀ γ ∈ (⊤ : Subgroup (Multiplicative ℤ)), ∀ j : Fin 2,
        ((g⁻¹ * ordNonSplitRep γ * g : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) j j =
          (ordNonSplitRep γ : Matrix (Fin 2) (Fin 2) ℚ) j j) →
      g ∈ GeraghtyOrdLocal.borelSubgrp 2 ℚ) ∧
    GeraghtyOrdLocal.ordRelDim 2 1 = 5 := by
  have hord : GeraghtyOrdLift.IsLocallyBorelOrdinary (MonoidHom.id (Multiplicative ℤ))
      ordNonSplitDiag ordNonSplitRep := by
    refine ⟨fun g i j hij ↦ ?_, fun g i ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp_all [ordNonSplitRep, ordNonSplitMat]
    · fin_cases i
      · change (2 : ℚ) ^ Multiplicative.toAdd g = ((ordUnit2Rat ^ Multiplicative.toAdd g : ℚˣ) : ℚ)
        simp [ordUnit2Rat, Units.val_zpow_eq_zpow_val]
      · simp [ordNonSplitRep, ordNonSplitMat, ordNonSplitDiag]
  have hne :
      (ordNonSplitRep (Multiplicative.ofAdd (1 : ℤ)) : Matrix (Fin 2) (Fin 2) ℚ) 0 1 ≠ 0 := by
    change (2 : ℚ) ^ (1 : ℤ) - 1 ≠ 0; norm_num
  have hB : ∀ γ ∈ (⊤ : Subgroup (Multiplicative ℤ)),
      ordNonSplitRep γ ∈ GeraghtyOrdLocal.borelSubgrp 2 ℚ :=
    fun γ _ i j hij ↦ hord.1 γ hij
  have hsep : ∀ i j : Fin 2, i ≠ j → ∃ γ ∈ (⊤ : Subgroup (Multiplicative ℤ)),
      IsUnit ((ordNonSplitRep γ : Matrix (Fin 2) (Fin 2) ℚ) i i -
        (ordNonSplitRep γ : Matrix (Fin 2) (Fin 2) ℚ) j j) := by
    intro i j hij
    refine ⟨Multiplicative.ofAdd (1 : ℤ), trivial, ?_⟩
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · change IsUnit ((2 : ℚ) ^ (1 : ℤ) - 1); norm_num
    · change IsUnit ((1 : ℚ) - (2 : ℚ) ^ (1 : ℤ)); norm_num
    · exact absurd rfl hij
  exact ⟨hord, hne,
    fun g hBg hDg ↦ (GeraghtyOrdLocal.unique_ordFlag_of_unit_sep ⊤ hB hsep hBg hDg).1, by decide⟩

end OrdinaryWitnesses

end PaperLib.SeedOrdinaryDeform
