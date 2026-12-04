/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.TorusKunnethBase

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Sylow
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PaperLib.NumberTheory.Iwasawa.SouleChernTower.GlMonomialSylow
import TauCeti.Algebra.Homology.Monoidal.Homology.Kunneth.Basic
import TauCeti.AlgebraicTopology.ClassifyingSpace.Cohomology
import TauCeti.AlgebraicTopology.ClassifyingSpace.Prod
import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient.Field
import TauCeti.AlgebraicTopology.Singular.Kunneth.Basic
import TauCeti.CategoryTheory.GradedObject.Monoidal
import TauCeti.RepresentationTheory.Homological.GroupCohomology.Sylow

/-!
# Field-Coefficient Product Cohomology Injectivity and `ℓ`-adic `|GL_N(𝔽_q)|` Valuations

Establishes the two foundational ingredients for universal mod-`ℓ` Sylow detection on `GL_N(𝔽_q)`
under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`):

1. **Product and Finite-Power Cohomology Injectivity** (`groupCohomology_map_prodMap_injective`,
   `groupCohomology_map_piMap_injective`):
   via field-coefficient universal coefficient duality (`TopCat.singularCohomologyDualEquiv`),
   classifying-space naturality, and the singular Künneth isomorphism on `B(G × H) ≃_w BG × BH`,
   products and finite powers of mod-`k` cohomology injections remain injective in every degree.
   Also provides `map_mulEquiv_injective`, `map_comp_injective`, and
   `map_id_injective_of_sylow_embed`.
2. **Exact `ℓ`-adic Valuations of `|GL_N(𝔽_q)|` and Base-`ℓ` Factorial Splits**:
   * `padicValNat_two_pow_sub_one_of_mod_four_eq_one`: `v_2(q^j - 1) = v_2(q - 1) + v_2(j)` when
     `q ≡ 1 (mod 4)`.
   * `padicValNat_card_GL_field_of_dvd_sub_one`: `v_ℓ(|GL_N(Fq)|) = N · v_ℓ(q - 1) + v_ℓ(N!)` for
     every prime `ℓ ∣ q - 1` with `ℓ ≠ 2 ∨ q ≡ 1 (mod 4)`.
   * `padicValNat_two_card_GL_mod_four_eq_three`: for `q ≡ 3 (mod 4)`,
     `v_2(|GL_N(Fq)|) = (N / 2) · v_2(|GL_2(Fq)|) + v_2((N / 2)!) + N % 2`.
   * `fact_pow_succ` and `exists_block_split_of_not_pow`: exact base-`ℓ` factorial splitting for
     inductive Sylow reductions.

## References

* D. Quillen, *On the cohomology and K-theory of the general linear groups over a finite field*,
  Ann. of Math. (2) **96** (1972), 552–586, Sections 5–9.
* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Sections 3.1–3.B.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory Limits Matrix Module MonoidalCategory Rep groupCohomology
open TauCeti
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.GlMonomialSylow
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.TorusKunnethBase
open scoped BigOperators

namespace PaperLib.NumberTheory.Iwasawa.SouleChernTower.ProductKunnethDetect

/-! ### 1. Field-Coefficient Product Cohomology Injectivity via Künneth Duality -/

section ProductInjectivity

private lemma injective_dual_transpose_iff_surjective {k V W : Type} [Field k]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W] (f : V →ₗ[k] W) :
    Function.Injective (Module.Dual.transpose (R := k) f) ↔ Function.Surjective f := by
  constructor
  · intro hinj w
    by_contra hmem
    let Q := W ⧸ LinearMap.range f
    let q₀ : Q := Submodule.Quotient.mk w
    have hq₀ : q₀ ≠ 0 := fun h0 ↦ hmem ((Submodule.Quotient.mk_eq_zero _).1 h0)
    let B := Module.Basis.ofVectorSpace k Q
    have hne : B.repr q₀ ≠ 0 := fun h0 ↦ hq₀ (B.repr.injective (h0.trans (map_zero _).symm))
    obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 hne
    let φ : Module.Dual k Q := B.coord i
    let α : Module.Dual k W := φ.comp (LinearMap.range f).mkQ
    have hα0 : Module.Dual.transpose (R := k) f α = 0 := by
      ext v
      change φ ((LinearMap.range f).mkQ (f v)) = 0
      rw [Submodule.mkQ_apply,
        (Submodule.Quotient.mk_eq_zero _).2 (LinearMap.mem_range.2 ⟨v, rfl⟩), map_zero]
    have hαeq : α = 0 := hinj (hα0.trans (map_zero _).symm)
    have h0 : B.repr q₀ i = 0 := by
      calc B.repr q₀ i = φ q₀ := rfl
        _ = α w := rfl
        _ = 0 := by rw [hαeq]; rfl
    exact hi h0
  · intro hsurj α β hab
    ext w
    obtain ⟨v, rfl⟩ := hsurj w
    exact LinearMap.congr_fun hab v

private lemma injective_groupCohomology_map_iff_epi_singularHomology {k G H : Type} [Field k]
    [Group G] [Group H] (φ : G →* H) (d : ℕ) :
    Function.Injective
      (groupCohomology.map
        (A := Rep.trivial k H k) (B := Rep.trivial k G k) φ (𝟙 _) d) ↔
      Epi (((singularHomologyFunctor (ModuleCat.{0} k) d).obj (ModuleCat.of k k)).map
        (TopCat.ofHom φ.classifyingSpaceMap)) := by
  let eG := classifyingSpaceSingularCohomologyIsoGroupCohomology k G k d
  let eH := classifyingSpaceSingularCohomologyIsoGroupCohomology k H k d
  have hnat := MonoidHom.classifyingSpaceSingularCohomologyIsoGroupCohomology_hom_naturality φ k k d
  have hinj_iff :
      Function.Injective
        (groupCohomology.map
          (A := Rep.trivial k H k) (B := Rep.trivial k G k) φ (𝟙 _) d) ↔
      Function.Injective
        (TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k) (M := ModuleCat.of k k)
          (TopCat.ofHom φ.classifyingSpaceMap) d) := by
    have hcomp :
        (eG.hom ∘ TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k)
            (M := ModuleCat.of k k) (TopCat.ofHom φ.classifyingSpaceMap) d) =
        (groupCohomology.map (A := Rep.trivial k H k) (B := Rep.trivial k G k) φ (𝟙 _) d ∘
          eH.hom) := by
      funext α
      exact ConcreteCategory.congr_hom hnat α
    have heG : Function.Bijective eG.hom := ConcreteCategory.bijective_of_isIso eG.hom
    have heH : Function.Bijective eH.hom := ConcreteCategory.bijective_of_isIso eH.hom
    constructor
    · intro h
      have hc : Function.Injective
          (eG.hom ∘ TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k)
            (M := ModuleCat.of k k) (TopCat.ofHom φ.classifyingSpaceMap) d) := by
        rw [hcomp]; exact h.comp heH.1
      exact Function.Injective.of_comp hc
    · intro h x y hxy
      obtain ⟨x', rfl⟩ := heH.2 x
      obtain ⟨y', rfl⟩ := heH.2 y
      have h1 : eG.hom (TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k)
            (M := ModuleCat.of k k) (TopCat.ofHom φ.classifyingSpaceMap) d x') =
          eG.hom (TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k)
            (M := ModuleCat.of k k) (TopCat.ofHom φ.classifyingSpaceMap) d y') := by
        change (eG.hom ∘ _) x' = (eG.hom ∘ _) y'
        rw [hcomp]
        exact hxy
      exact congrArg eH.hom (h (heG.1 h1))
  let dG := (TopCat.of (classifyingSpace G)).singularCohomologyDualEquiv (k := k) d
  let dH := (TopCat.of (classifyingSpace H)).singularCohomologyDualEquiv (k := k) d
  let fH := ((singularHomologyFunctor (ModuleCat.{0} k) d).obj (ModuleCat.of k k)).map
    (TopCat.ofHom φ.classifyingSpaceMap)
  have hdual_iff :
      Function.Injective
        (TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k) (M := ModuleCat.of k k)
          (TopCat.ofHom φ.classifyingSpaceMap) d) ↔
      Function.Injective (Module.Dual.transpose (R := k) fH.hom) := by
    have hcomm : dG ∘ TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k)
          (M := ModuleCat.of k k) (TopCat.ofHom φ.classifyingSpaceMap) d =
        Module.Dual.transpose (R := k) fH.hom ∘ dH := by
      funext α
      exact TopCat.singularCohomologyDualEquiv_singularCohomologyMap
        (TopCat.ofHom φ.classifyingSpaceMap) d α
    constructor
    · intro h x y hxy
      obtain ⟨x', rfl⟩ := dH.surjective x
      obtain ⟨y', rfl⟩ := dH.surjective y
      have h1 : dG (TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k)
            (M := ModuleCat.of k k) (TopCat.ofHom φ.classifyingSpaceMap) d x') =
          dG (TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k)
            (M := ModuleCat.of k k) (TopCat.ofHom φ.classifyingSpaceMap) d y') := by
        change (dG ∘ _) x' = (dG ∘ _) y'
        rw [hcomm]; exact hxy
      exact congrArg dH (h (dG.injective h1))
    · intro h x y hxy
      apply dH.injective
      apply h
      change (Module.Dual.transpose (R := k) fH.hom ∘ dH) x =
        (Module.Dual.transpose (R := k) fH.hom ∘ dH) y
      rw [← hcomm]
      exact congrArg dG hxy
  rw [hinj_iff, hdual_iff, injective_dual_transpose_iff_surjective, ModuleCat.epi_iff_surjective]

private lemma epi_tensorHom_moduleCat {k : Type} [Field k] {A B C D : ModuleCat.{0} k}
    (u : A ⟶ B) (v : C ⟶ D) [Epi u] [Epi v] : Epi (u ⊗ₘ v) := by
  rw [ModuleCat.epi_iff_surjective] at *
  intro t
  change ∃ x, TensorProduct.map u.hom v.hom x = t
  induction t using TensorProduct.inductionOn with
  | tmul b d =>
    obtain ⟨a, rfl⟩ := ‹Function.Surjective u.hom› b
    obtain ⟨c, rfl⟩ := ‹Function.Surjective v.hom› d
    exact ⟨a ⊗ₜ[k] c, rfl⟩
  | add x y hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact ⟨a + b, map_add _ _ _⟩

private lemma epi_gradedTensorHom_moduleCat {k : Type} [Field k]
    {X₁ X₂ Y₁ Y₂ : GradedObject ℕ (ModuleCat.{0} k)}
    (f : X₁ ⟶ X₂) (g : Y₁ ⟶ Y₂) [∀ p, Epi (f p)] [∀ q, Epi (g q)] (n : ℕ) :
    Epi (GradedObject.Monoidal.tensorHom f g n) := by
  unfold GradedObject.Monoidal.tensorHom GradedObject.mapBifunctorMapMap
  have hEpi : ∀ ij : ℕ × ℕ,
      Epi (((GradedObject.mapBifunctor (curriedTensor (ModuleCat.{0} k)) ℕ ℕ).map f).app Y₁ ij ≫
        ((GradedObject.mapBifunctor (curriedTensor (ModuleCat.{0} k)) ℕ ℕ).obj X₂).map g ij) := by
    rintro ⟨i, j⟩
    dsimp only [GradedObject.mapBifunctor, curriedTensor]
    rw [← MonoidalCategory.tensorHom_def]
    exact epi_tensorHom_moduleCat (f i) (g j)
  exact @GradedObject.epi_mapMap _ _ _ _ _ _ _ _ _ _ _ hEpi

/-- **Field-Coefficient Product Cohomology Injectivity**: over any field `k`, if `φ : G₁ →* G₂`
and `ψ : H₁ →* H₂` induce injections on `H^d(-; k)` in all degrees `d`, then `φ.prodMap ψ` induces
an injection on `H^d(G₂ × H₂; k) → H^d(G₁ × H₁; k)` in every degree `d`
(`\label{thm:sct-pkd-prod-inj}`). -/
theorem groupCohomology_map_prodMap_injective {k G₁ G₂ H₁ H₂ : Type} [Field k]
    [Group G₁] [Group G₂] [Group H₁] [Group H₂] (φ : G₁ →* G₂) (ψ : H₁ →* H₂)
    (hφ : ∀ d : ℕ, Function.Injective
      (groupCohomology.map (A := Rep.trivial k G₂ k) (B := Rep.trivial k G₁ k) φ (𝟙 _) d))
    (hψ : ∀ d : ℕ, Function.Injective
      (groupCohomology.map (A := Rep.trivial k H₂ k) (B := Rep.trivial k H₁ k) ψ (𝟙 _) d))
    (d : ℕ) :
    Function.Injective
      (groupCohomology.map
        (A := Rep.trivial k (G₂ × H₂) k) (B := Rep.trivial k (G₁ × H₁) k)
        (φ.prodMap ψ) (𝟙 _) d) := by
  have hEpiφ : ∀ p : ℕ, Epi (((singularHomologyFunctor (ModuleCat.{0} k) p).obj
      (ModuleCat.of k k)).map (TopCat.ofHom φ.classifyingSpaceMap)) := fun p ↦
    (injective_groupCohomology_map_iff_epi_singularHomology φ p).1 (hφ p)
  have hEpiψ : ∀ q : ℕ, Epi (((singularHomologyFunctor (ModuleCat.{0} k) q).obj
      (ModuleCat.of k k)).map (TopCat.ofHom ψ.classifyingSpaceMap)) := fun q ↦
    (injective_groupCohomology_map_iff_epi_singularHomology ψ q).1 (hψ q)
  rw [injective_groupCohomology_map_iff_epi_singularHomology]
  let X₁ := TopCat.of (classifyingSpace G₁)
  let X₂ := TopCat.of (classifyingSpace G₂)
  let Y₁ := TopCat.of (classifyingSpace H₁)
  let Y₂ := TopCat.of (classifyingSpace H₂)
  let fX : X₁ ⟶ X₂ := TopCat.ofHom φ.classifyingSpaceMap
  let fY : Y₁ ⟶ Y₂ := TopCat.ofHom ψ.classifyingSpaceMap
  let p₁ : TopCat.of (classifyingSpace (G₁ × H₁)) ⟶ X₁ ⊗ Y₁ :=
    TopCat.ofHom (classifyingSpaceProdMap G₁ H₁)
  let p₂ : TopCat.of (classifyingSpace (G₂ × H₂)) ⟶ X₂ ⊗ Y₂ :=
    TopCat.ofHom (classifyingSpaceProdMap G₂ H₂)
  have hSq : TopCat.ofHom (φ.prodMap ψ).classifyingSpaceMap ≫ p₂ = p₁ ≫ (fX ⊗ₘ fY) := by
    apply ConcreteCategory.hom_ext; intro x
    simp only [ConcreteCategory.comp_apply]
    have hten : (fX ⊗ₘ fY) (p₁ x) = (fX (p₁ x).1, fY (p₁ x).2) :=
      TopCat.tensor_apply fX fY (p₁ x)
    have hp1 : (p₁ x : classifyingSpace G₁ × classifyingSpace H₁) =
        ((MonoidHom.fst G₁ H₁).classifyingSpaceMap x,
         (MonoidHom.snd G₁ H₁).classifyingSpaceMap x) :=
      classifyingSpaceProdMap_apply G₁ H₁ x
    have hp2 : (p₂ ((φ.prodMap ψ).classifyingSpaceMap x) :
          classifyingSpace G₂ × classifyingSpace H₂) =
        ((MonoidHom.fst G₂ H₂).classifyingSpaceMap ((φ.prodMap ψ).classifyingSpaceMap x),
         (MonoidHom.snd G₂ H₂).classifyingSpaceMap ((φ.prodMap ψ).classifyingSpaceMap x)) :=
      classifyingSpaceProdMap_apply G₂ H₂ ((φ.prodMap ψ).classifyingSpaceMap x)
    rw [hten]
    change (p₂ ((φ.prodMap ψ).classifyingSpaceMap x) :
        classifyingSpace G₂ × classifyingSpace H₂) =
      (φ.classifyingSpaceMap (p₁ x : classifyingSpace G₁ × classifyingSpace H₁).1,
       ψ.classifyingSpaceMap (p₁ x : classifyingSpace G₁ × classifyingSpace H₁).2)
    rw [hp1, hp2]
    refine Prod.ext ?_ ?_
    · change ((MonoidHom.fst G₂ H₂).classifyingSpaceMap.comp
          (φ.prodMap ψ).classifyingSpaceMap) x =
        (φ.classifyingSpaceMap.comp (MonoidHom.fst G₁ H₁).classifyingSpaceMap) x
      rw [← MonoidHom.classifyingSpaceMap_comp, ← MonoidHom.classifyingSpaceMap_comp]; rfl
    · change ((MonoidHom.snd G₂ H₂).classifyingSpaceMap.comp
          (φ.prodMap ψ).classifyingSpaceMap) x =
        (ψ.classifyingSpaceMap.comp (MonoidHom.snd G₁ H₁).classifyingSpaceMap) x
      rw [← MonoidHom.classifyingSpaceMap_comp, ← MonoidHom.classifyingSpaceMap_comp]; rfl
  let F := (singularHomologyFunctor (ModuleCat.{0} k) d).obj (ModuleCat.of k k)
  let K := ModuleCat.of k k
  have hIso1 : IsIso (F.map p₁) := isIso_singularHomologyMap_classifyingSpaceProdMap G₁ H₁ k d
  have hIso2 : IsIso (F.map p₂) := isIso_singularHomologyMap_classifyingSpaceProdMap G₂ H₂ k d
  have hNatK := TopCat.singularHomologyKunneth_naturality fX fY K K d
  have hEpiTen : Epi (GradedObject.Monoidal.tensorHom
      (fun p ↦ ((singularHomologyFunctor (ModuleCat.{0} k) p).obj K).map fX)
      (fun q ↦ ((singularHomologyFunctor (ModuleCat.{0} k) q).obj K).map fY) d) :=
    @epi_gradedTensorHom_moduleCat k _ _ _ _ _ _ _ hEpiφ hEpiψ d
  have hEpiLHS : Epi (GradedObject.Monoidal.tensorHom
      (fun p ↦ ((singularHomologyFunctor (ModuleCat.{0} k) p).obj K).map fX)
      (fun q ↦ ((singularHomologyFunctor (ModuleCat.{0} k) q).obj K).map fY) d ≫
        TopCat.singularHomologyKunneth X₂ Y₂ K K d) :=
    epi_comp _ _
  have hEpiProdKK : Epi (((singularHomologyFunctor (ModuleCat.{0} k) d).obj (K ⊗ K)).map
      (fX ⊗ₘ fY)) := by
    rw [hNatK] at hEpiLHS
    exact epi_of_epi (TopCat.singularHomologyKunneth X₁ Y₁ K K d) _
  have hUnitor := ((singularHomologyFunctor (ModuleCat.{0} k) d).map (λ_ K).hom).naturality
    (fX ⊗ₘ fY)
  have hEpiProd : Epi (F.map (fX ⊗ₘ fY)) := by
    have hEpiU : Epi (((singularHomologyFunctor (ModuleCat.{0} k) d).obj (𝟙_ (ModuleCat k) ⊗ K)).map
          (fX ⊗ₘ fY) ≫
        ((singularHomologyFunctor (ModuleCat.{0} k) d).map (λ_ K).hom).app (X₂ ⊗ Y₂)) :=
      epi_comp _ _
    rw [hUnitor] at hEpiU
    exact epi_of_epi
      (((singularHomologyFunctor (ModuleCat.{0} k) d).map (λ_ K).hom).app (X₁ ⊗ Y₁)) _
  have hEqF : F.map (TopCat.ofHom (φ.prodMap ψ).classifyingSpaceMap) ≫ F.map p₂ =
      F.map p₁ ≫ F.map (fX ⊗ₘ fY) := by
    rw [← F.map_comp, ← F.map_comp, hSq]
  have hEpiComp : Epi (F.map (TopCat.ofHom (φ.prodMap ψ).classifyingSpaceMap) ≫ F.map p₂) := by
    rw [hEqF]; exact epi_comp _ _
  have hIso2Inv : F.map (TopCat.ofHom (φ.prodMap ψ).classifyingSpaceMap) =
      (F.map (TopCat.ofHom (φ.prodMap ψ).classifyingSpaceMap) ≫ F.map p₂) ≫ inv (F.map p₂) := by
    rw [Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  rw [hIso2Inv]
  exact epi_comp _ _

/-- Pullback along a group isomorphism `e : G ≃* H` is injective on `H^d(-; k)`
(`\label{lem:sct-pkd-helpers}`). -/
theorem map_mulEquiv_injective {k G H : Type} [CommRing k] [Group G] [Group H]
    (e : G ≃* H) (d : ℕ) :
    Function.Injective
      (groupCohomology.map
        (A := Rep.trivial k H k) (B := Rep.trivial k G k) e.toMonoidHom (𝟙 _) d) := by
  let iso := groupCohomology.mapIso
    (A := Rep.trivial k H k) (B := Rep.trivial k G k)
    e (LinearEquiv.refl k k) (fun _ ↦ rfl) d
  have heq : groupCohomology.map
      (A := Rep.trivial k H k) (B := Rep.trivial k G k) e.toMonoidHom (𝟙 _) d = iso.inv :=
    groupCohomology.map_congr rfl rfl d
  rw [heq]
  exact iso.symm.toLinearEquiv.injective

/-- Composition of group homomorphisms that induce injections on `H^d(-; k)` induces an injection
(`\label{lem:sct-pkd-helpers}`). -/
theorem map_comp_injective {k G₁ G₂ G₃ : Type} [CommRing k]
    [Group G₁] [Group G₂] [Group G₃] (f : G₂ →* G₃) (g : G₁ →* G₂) (d : ℕ)
    (hf : Function.Injective
      (groupCohomology.map (A := Rep.trivial k G₃ k) (B := Rep.trivial k G₂ k) f (𝟙 _) d))
    (hg : Function.Injective
      (groupCohomology.map (A := Rep.trivial k G₂ k) (B := Rep.trivial k G₁ k) g (𝟙 _) d)) :
    Function.Injective
      (groupCohomology.map (A := Rep.trivial k G₃ k) (B := Rep.trivial k G₁ k)
        (f.comp g) (𝟙 _) d) := by
  have hcomp := groupCohomology.map_comp f g
    (A := Rep.trivial k G₃ k) (B := Rep.trivial k G₂ k) (C := Rep.trivial k G₁ k)
    (𝟙 _) (𝟙 _) d
  have hcg : groupCohomology.map
      (A := Rep.trivial k G₃ k) (B := Rep.trivial k G₁ k) (f.comp g) (𝟙 _) d =
      groupCohomology.map (A := Rep.trivial k G₃ k) (B := Rep.trivial k G₂ k) f (𝟙 _) d ≫
      groupCohomology.map (A := Rep.trivial k G₂ k) (B := Rep.trivial k G₁ k) g (𝟙 _) d := by
    rw [← hcomp]
    exact groupCohomology.map_congr rfl rfl d
  rw [hcg]
  exact hg.comp hf

/-- Pullback along an injective Sylow `ℓ`-subgroup embedding `ι : H ↪ G` is injective on
`H^d(G; ZMod ℓ)` (`\label{lem:sct-pkd-helpers}`). -/
theorem map_id_injective_of_sylow_embed {ℓ : ℕ} [Fact ℓ.Prime] {G H : Type}
    [Group G] [Group H] [Finite G] (ι : H →* G) (hinj : Function.Injective ι)
    (hcard : Nat.card H = ℓ ^ (Nat.card G).factorization ℓ) (d : ℕ) :
    Function.Injective
      (groupCohomology.map
        (A := Rep.trivial (ZMod ℓ) G (ZMod ℓ))
        (B := Rep.trivial (ZMod ℓ) H (ZMod ℓ))
        ι (𝟙 _) d) := by
  classical
  have hcardR : Nat.card ι.range = ℓ ^ (Nat.card G).factorization ℓ := by
    rw [← hcard]
    exact (Nat.card_congr (Equiv.ofBijective ι.rangeRestrict
      ⟨fun _ _ h ↦ hinj (congrArg Subtype.val h),
       fun ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩⟩)).symm
  let P : Sylow ℓ G := Sylow.ofCard ι.range hcardR
  have hP_inj : Function.Injective
      (groupCohomology.map
        (A := Rep.trivial (ZMod ℓ) G (ZMod ℓ))
        (B := Rep.trivial (ZMod ℓ) (P : Subgroup G) (ZMod ℓ))
        (P : Subgroup G).subtype (𝟙 _) d) := by
    have hℓgrp : IsAddPGroup ℓ (Rep.trivial (ZMod ℓ) G (ZMod ℓ)) := fun x ↦ ⟨1, by
      rw [pow_one]
      change (ℓ : ℕ) • (x : ZMod ℓ) = 0
      rw [← Nat.cast_smul_eq_nsmul (ZMod ℓ), ZMod.natCast_self, zero_smul]⟩
    exact TauCeti.groupCohomology.map_sylow_injective_of_isAddPGroup _ d ℓ P hℓgrp
  let eP : H ≃* (P : Subgroup G) :=
    MulEquiv.ofBijective ι.rangeRestrict
      ⟨fun _ _ h ↦ hinj (congrArg Subtype.val h),
       fun ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩⟩
  have hhom : (P : Subgroup G).subtype.comp eP.toMonoidHom = ι := MonoidHom.ext fun _ ↦ rfl
  have hcg := groupCohomology.map_congr
    (A := Rep.trivial (ZMod ℓ) G (ZMod ℓ)) (B := Rep.trivial (ZMod ℓ) H (ZMod ℓ))
    (φ := 𝟙 _) (ψ := 𝟙 _) hhom rfl d
  rw [← hcg]
  exact map_comp_injective (P : Subgroup G).subtype eP.toMonoidHom d hP_inj
    (map_mulEquiv_injective eP d)

/-- **Finite-Power Cohomology Injectivity**: over any field `k`, if `φ : G →* H` induces injections
on `H^d(-; k)` for all `d`, then `piMapMonoidHom (fun _ : Fin m ↦ φ)` induces injections on
`H^d((Fin m → H); k) → H^d((Fin m → G); k)` for every `m, d` (`\label{cor:sct-pkd-pi-inj}`). -/
theorem groupCohomology_map_piMap_injective {k G H : Type} [Field k] [Group G] [Group H]
    (φ : G →* H)
    (hφ : ∀ d : ℕ, Function.Injective
      (groupCohomology.map (A := Rep.trivial k H k) (B := Rep.trivial k G k) φ (𝟙 _) d)) :
    ∀ (m d : ℕ), Function.Injective
      (groupCohomology.map
        (A := Rep.trivial k (Fin m → H) k) (B := Rep.trivial k (Fin m → G) k)
        (piMapMonoidHom fun _ : Fin m ↦ φ) (𝟙 _) d)
  | 0, d => by
    let e0 : (Fin 0 → G) ≃* (Fin 0 → H) :=
      { toFun := fun _ ↦ Fin.elim0
        invFun := fun _ ↦ Fin.elim0
        left_inv := fun u ↦ funext fun i ↦ Fin.elim0 i
        right_inv := fun v ↦ funext fun i ↦ Fin.elim0 i
        map_mul' := fun _ _ ↦ funext fun i ↦ Fin.elim0 i }
    have hhom : piMapMonoidHom (fun _ : Fin 0 ↦ φ) = e0.toMonoidHom :=
      MonoidHom.ext fun _ ↦ funext fun i ↦ Fin.elim0 i
    have hcg := groupCohomology.map_congr
      (A := Rep.trivial k (Fin 0 → H) k) (B := Rep.trivial k (Fin 0 → G) k)
      (φ := 𝟙 _) (ψ := 𝟙 _) hhom rfl d
    rw [hcg]
    exact map_mulEquiv_injective e0 d
  | m + 1, d => by
    let eG : (G × (Fin m → G)) ≃* (Fin (m + 1) → G) :=
      { toFun := fun p ↦ Fin.cons p.1 p.2
        invFun := fun u ↦ (u 0, fun i ↦ u i.succ)
        left_inv := fun _ ↦ rfl
        right_inv := fun u ↦ funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i
        map_mul' := fun _ _ ↦ funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i }
    let eH : (H × (Fin m → H)) ≃* (Fin (m + 1) → H) :=
      { toFun := fun p ↦ Fin.cons p.1 p.2
        invFun := fun u ↦ (u 0, fun i ↦ u i.succ)
        left_inv := fun _ ↦ rfl
        right_inv := fun u ↦ funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i
        map_mul' := fun _ _ ↦ funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i }
    have hhom : (piMapMonoidHom fun _ : Fin (m + 1) ↦ φ).comp eG.toMonoidHom =
        eH.toMonoidHom.comp (φ.prodMap (piMapMonoidHom fun _ : Fin m ↦ φ)) := by
      apply MonoidHom.ext; intro ⟨g, u⟩; funext i
      refine Fin.cases rfl (fun j ↦ rfl) i
    have hRHS : Function.Injective
        (groupCohomology.map
          (A := Rep.trivial k (Fin (m + 1) → H) k) (B := Rep.trivial k (G × (Fin m → G)) k)
          (eH.toMonoidHom.comp (φ.prodMap (piMapMonoidHom fun _ : Fin m ↦ φ))) (𝟙 _) d) :=
      map_comp_injective eH.toMonoidHom _ d (map_mulEquiv_injective eH d)
        (groupCohomology_map_prodMap_injective φ (piMapMonoidHom fun _ : Fin m ↦ φ) hφ
          (groupCohomology_map_piMap_injective φ hφ m) d)
    have hcgEq := groupCohomology.map_congr
      (A := Rep.trivial k (Fin (m + 1) → H) k) (B := Rep.trivial k (G × (Fin m → G)) k)
      (φ := 𝟙 _) (ψ := 𝟙 _) hhom rfl d
    have hLHS : Function.Injective
        (groupCohomology.map
          (A := Rep.trivial k (Fin (m + 1) → H) k) (B := Rep.trivial k (G × (Fin m → G)) k)
          ((piMapMonoidHom fun _ : Fin (m + 1) ↦ φ).comp eG.toMonoidHom) (𝟙 _) d) := by
      rwa [hcgEq]
    have hcomp := groupCohomology.map_comp (piMapMonoidHom fun _ : Fin (m + 1) ↦ φ) eG.toMonoidHom
      (A := Rep.trivial k (Fin (m + 1) → H) k) (B := Rep.trivial k (Fin (m + 1) → G) k)
      (C := Rep.trivial k (G × (Fin m → G)) k) (𝟙 _) (𝟙 _) d
    have hcg : groupCohomology.map
        (A := Rep.trivial k (Fin (m + 1) → H) k) (B := Rep.trivial k (G × (Fin m → G)) k)
        ((piMapMonoidHom fun _ : Fin (m + 1) ↦ φ).comp eG.toMonoidHom) (𝟙 _) d =
        groupCohomology.map
          (A := Rep.trivial k (Fin (m + 1) → H) k) (B := Rep.trivial k (Fin (m + 1) → G) k)
          (piMapMonoidHom fun _ : Fin (m + 1) ↦ φ) (𝟙 _) d ≫
        groupCohomology.map
          (A := Rep.trivial k (Fin (m + 1) → G) k) (B := Rep.trivial k (G × (Fin m → G)) k)
          eG.toMonoidHom (𝟙 _) d := by
      rw [← hcomp]
      exact groupCohomology.map_congr rfl rfl d
    rw [hcg] at hLHS
    exact Function.Injective.of_comp hLHS

end ProductInjectivity

/-! ### 2. Exact `ℓ`-adic Valuations of `|GL_N(𝔽_q)|` and Base-`ℓ` Factorial Splits -/

section PadicValuations

private lemma padicValNat_eq_fact {r : ℕ} [Fact r.Prime] (n : ℕ) :
    padicValNat r n = n.factorization r :=
  Nat.padicValNat_def.trans (Nat.factorization_def n Fact.out).symm

/-- `2`-adic Lifting-the-Exponent Lemma for `q ≡ 1 (mod 4)`:
`v_2(q ^ j - 1) = v_2(q - 1) + v_2(j)` for all `j ≥ 1` (`\label{lem:sct-pkd-lte2}`). -/
theorem padicValNat_two_pow_sub_one_of_mod_four_eq_one {q j : ℕ} (hq : 2 ≤ q)
    (hq1 : q % 4 = 1) (hj : 1 ≤ j) :
    padicValNat 2 (q ^ j - 1) = padicValNat 2 (q - 1) + padicValNat 2 j := by
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  induction j using Nat.strong_induction_on generalizing q with
  | ind j ih =>
    by_cases h2j : 2 ∣ j
    · obtain ⟨j', rfl⟩ := h2j
      have hj'_pos : 1 ≤ j' := by omega
      have hj'_lt : j' < 2 * j' := by omega
      have hq2_ge : 2 ≤ q ^ 2 := by nlinarith
      have hq2_mod : q ^ 2 % 4 = 1 := by
        have h := Nat.mul_mod q q 4
        rw [hq1] at h; simpa [sq] using h
      have hstep : padicValNat 2 (q ^ 2 - 1) = padicValNat 2 (q - 1) + 1 := by
        have hfac : q ^ 2 - 1 = (q - 1) * (q + 1) := by
          zify [show 1 ≤ q by omega, show 1 ≤ q ^ 2 by nlinarith]; ring
        have hqp1_v2 : (q + 1).factorization 2 = 1 := by
          have hd1 : 2 ^ 1 ∣ q + 1 := by omega
          have hnd2 : ¬ 2 ^ 2 ∣ q + 1 := by omega
          have hge := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).1 hd1
          have hlt : ¬ 2 ≤ (q + 1).factorization 2 := fun h ↦
            hnd2 ((Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).2 h)
          omega
        simp only [padicValNat_eq_fact]
        rw [hfac, Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply, hqp1_v2]
      rw [pow_mul, ih j' hj'_lt hq2_ge hq2_mod hj'_pos, hstep]
      simp only [padicValNat_eq_fact]
      rw [Nat.factorization_mul (by decide) (by omega : j' ≠ 0), Finsupp.add_apply,
        Nat.Prime.factorization_self Nat.prime_two]
      omega
    · have hdvd : 2 ∣ q - 1 := by omega
      rw [padicValNat_pow_sub_one_of_coprime (r := 2) hq hdvd hj h2j]
      simp only [padicValNat_eq_fact, Nat.factorization_eq_zero_of_not_dvd h2j, add_zero]

/-- Exact `ℓ`-adic valuation of `|GL_N(𝔽_q)|` for every prime `ℓ ∣ |Fq| - 1` with
`ℓ ≠ 2 ∨ |Fq| ≡ 1 (mod 4)` (`\label{prop:sct-pkd-gl-val}`). -/
theorem padicValNat_card_GL_field_of_dvd_sub_one {ℓ : ℕ} [Fact ℓ.Prime]
    (Fq : Type*) [Field Fq] [Fintype Fq] (hdvd : ℓ ∣ Fintype.card Fq - 1)
    (hcase : ℓ ≠ 2 ∨ Fintype.card Fq % 4 = 1) (N : ℕ) :
    padicValNat ℓ (Nat.card (GL (Fin N) Fq)) =
      N * padicValNat ℓ (Fintype.card Fq - 1) + padicValNat ℓ N.factorial := by
  rcases hcase with hne2 | hq1
  · exact padicValNat_card_GL_field_of_odd_prime hne2 Fq hdvd N
  · by_cases h2 : ℓ = 2
    · subst h2
      set q := Fintype.card Fq
      have hq : 2 ≤ q := Fintype.one_lt_card
      have hq_ndvd : ¬ 2 ∣ q := by omega
      rw [Matrix.card_GL_field]
      have hne : ∀ i ∈ (Finset.univ : Finset (Fin N)), q ^ N - q ^ i.val ≠ 0 := fun i _ ↦ by
        have hlt : q ^ i.val < q ^ N := Nat.pow_lt_pow_right (by omega) i.2
        omega
      simp only [padicValNat_eq_fact]
      rw [Nat.factorization_prod_apply hne]
      have hterm : ∀ i : Fin N,
          (q ^ N - q ^ i.val).factorization 2 =
            (q - 1).factorization 2 + (N - i.val).factorization 2 := fun i ↦ by
        have hfac : q ^ N - q ^ i.val = q ^ i.val * (q ^ (N - i.val) - 1) := by
          rw [Nat.mul_sub_left_distrib, mul_one, ← pow_add, Nat.add_sub_of_le (le_of_lt i.2)]
        have h1 : q ^ i.val ≠ 0 := pow_ne_zero _ (by omega)
        have h2' : q ^ (N - i.val) - 1 ≠ 0 := by
          have : 2 ≤ q ^ (N - i.val) := le_trans hq (Nat.le_self_pow (by omega) q)
          omega
        rw [hfac, Nat.factorization_mul h1 h2', Finsupp.add_apply, Nat.factorization_pow,
          Finsupp.smul_apply, smul_eq_mul, Nat.factorization_eq_zero_of_not_dvd hq_ndvd, mul_zero,
          zero_add]
        have hlt := padicValNat_two_pow_sub_one_of_mod_four_eq_one hq hq1 (j := N - i.val)
          (by omega)
        simpa only [padicValNat_eq_fact] using hlt
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul]
      congr 1
      have hfact_eq : N.factorial = ∏ i : Fin N, (N - i.val) := by
        cases N with
        | zero => simp
        | succ M =>
          have hbij : ∏ i : Fin (M + 1), (M + 1 - i.val) =
              ∏ j ∈ Finset.range (M + 1), (j + 1) := by
            refine Finset.prod_nbij' (fun i ↦ M - i.val) (fun j ↦ ⟨M - j, by omega⟩)
              (fun i _ ↦ Finset.mem_range.2 (by omega))
              (fun j _ ↦ Finset.mem_univ _)
              (fun i _ ↦ by ext; dsimp; omega)
              (fun j hj ↦ by rw [Finset.mem_range] at hj; dsimp; omega)
              (fun i _ ↦ by omega)
          rw [hbij, Finset.prod_range_add_one_eq_factorial]
      rw [hfact_eq, Nat.factorization_prod_apply fun i _ ↦ by omega]
    · exact padicValNat_card_GL_field_of_odd_prime h2 Fq hdvd N

private lemma padicValNat_two_pow_sub_one_odd_exp {q k : ℕ} (hq : 2 ≤ q) (hq3 : q % 4 = 3) :
    (q ^ (2 * k + 1) - 1).factorization 2 = 1 := by
  have hq2_mod : q ^ 2 % 4 = 1 := by
    have h := Nat.mul_mod q q 4; rw [hq3] at h; simpa [sq] using h
  have hpow_mod : q ^ (2 * k + 1) % 4 = 3 := by
    rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod, hq2_mod, one_pow, Nat.one_mod, hq3]
  have hge : 3 ≤ q ^ (2 * k + 1) := by
    have hq3le : 3 ≤ q := by omega
    exact hq3le.trans (Nat.le_self_pow (by omega) q)
  have hd1 : 2 ^ 1 ∣ q ^ (2 * k + 1) - 1 := by omega
  have hnd2 : ¬ 2 ^ 2 ∣ q ^ (2 * k + 1) - 1 := by omega
  have hle := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).1 hd1
  have hlt : ¬ 2 ≤ (q ^ (2 * k + 1) - 1).factorization 2 := fun h ↦
    hnd2 ((Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).2 h)
  omega

/-- Exact `2`-adic valuation of `|GL_N(𝔽_q)|` when `|Fq| ≡ 3 (mod 4)`:
`v_2(|GL_N(Fq)|) = (N / 2) · v_2(|GL_2(Fq)|) + v_2((N / 2)!) + N % 2`
(`\label{prop:sct-pkd-gl-val-mod3}`). -/
theorem padicValNat_two_card_GL_mod_four_eq_three
    (Fq : Type*) [Field Fq] [Fintype Fq] (hq3 : Fintype.card Fq % 4 = 3) (N : ℕ) :
    padicValNat 2 (Nat.card (GL (Fin N) Fq)) =
      (N / 2) * padicValNat 2 (Nat.card (GL (Fin 2) Fq)) +
        padicValNat 2 (N / 2).factorial + N % 2 := by
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set q := Fintype.card Fq
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hq3' : q % 4 = 3 := hq3
  have hq_ndvd : ¬ 2 ∣ q := by omega
  have hq2_ge : 2 ≤ q ^ 2 := by nlinarith
  have hq2_mod : q ^ 2 % 4 = 1 := by
    have h := Nat.mul_mod q q 4; rw [hq3'] at h; simpa [sq] using h
  have hgl_val : ∀ n : ℕ, (Nat.card (GL (Fin n) Fq)).factorization 2 =
      ∑ j ∈ Finset.Icc 1 n, (q ^ j - 1).factorization 2 := fun n ↦ by
    rw [Matrix.card_GL_field]
    have hne : ∀ i ∈ (Finset.univ : Finset (Fin n)), q ^ n - q ^ i.val ≠ 0 := fun i _ ↦ by
      have hlt : q ^ i.val < q ^ n := Nat.pow_lt_pow_right (by omega) i.2
      omega
    rw [Nat.factorization_prod_apply hne]
    have hterm : ∀ i : Fin n,
        (q ^ n - q ^ i.val).factorization 2 = (q ^ (n - i.val) - 1).factorization 2 := fun i ↦ by
      have hfac : q ^ n - q ^ i.val = q ^ i.val * (q ^ (n - i.val) - 1) := by
        rw [Nat.mul_sub_left_distrib, mul_one, ← pow_add, Nat.add_sub_of_le (le_of_lt i.2)]
      have h1 : q ^ i.val ≠ 0 := pow_ne_zero _ (by omega)
      have h2' : q ^ (n - i.val) - 1 ≠ 0 := by
        have : 2 ≤ q ^ (n - i.val) := le_trans hq (Nat.le_self_pow (by omega) q)
        omega
      rw [hfac, Nat.factorization_mul h1 h2', Finsupp.add_apply, Nat.factorization_pow,
        Finsupp.smul_apply, smul_eq_mul, Nat.factorization_eq_zero_of_not_dvd hq_ndvd, mul_zero,
        zero_add]
    simp_rw [hterm]
    cases n with
    | zero => simp
    | succ m =>
      refine Finset.sum_nbij' (fun i : Fin (m + 1) ↦ m + 1 - i.val)
        (fun j ↦ if hj : 1 ≤ j then ⟨m + 1 - j, by omega⟩ else 0)
        (fun i _ ↦ Finset.mem_Icc.2 ⟨by have := i.isLt; omega, by omega⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun i _ ↦ by
          have hi : 1 ≤ m + 1 - i.val := by have := i.isLt; omega
          rw [dite_eq_left hi]; ext; dsimp; omega)
        (fun j hj ↦ by
          rw [Finset.mem_Icc] at hj
          rw [dite_eq_left hj.1]; dsimp; omega)
        (fun _ _ ↦ rfl)
  have hgl2 : (Nat.card (GL (Fin 2) Fq)).factorization 2 = 1 + (q ^ 2 - 1).factorization 2 := by
    rw [hgl_val 2]
    have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
    rw [hIcc, Finset.sum_pair (by decide)]
    have h1 : (q ^ 1 - 1).factorization 2 = 1 :=
      padicValNat_two_pow_sub_one_odd_exp hq hq3' (k := 0)
    rw [h1]
  simp only [padicValNat_eq_fact, hgl2]
  have hrec : ∀ n : ℕ, (Nat.card (GL (Fin n) Fq)).factorization 2 =
      (n / 2) * (1 + (q ^ 2 - 1).factorization 2) + (n / 2).factorial.factorization 2 + n % 2 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [hgl_val (n + 1), Finset.sum_Icc_succ_top (by omega), ← hgl_val n, ih]
      rcases Nat.even_or_odd (n + 1) with ⟨k, hk⟩ | ⟨k, hk⟩
      · have h2k : n + 1 = 2 * k := by omega
        have hkpos : 1 ≤ k := by omega
        have hdiv_n : n / 2 = k - 1 := by omega
        have hmod_n : n % 2 = 1 := by omega
        have hdiv_s : (n + 1) / 2 = k := by omega
        have hmod_s : (n + 1) % 2 = 0 := by omega
        have hterm : (q ^ (n + 1) - 1).factorization 2 =
            (q ^ 2 - 1).factorization 2 + k.factorization 2 := by
          rw [h2k, pow_mul]
          have h := padicValNat_two_pow_sub_one_of_mod_four_eq_one hq2_ge hq2_mod hkpos
          simpa only [padicValNat_eq_fact] using h
        have hfact : k.factorial.factorization 2 =
            (k - 1).factorial.factorization 2 + k.factorization 2 := by
          have hk' : k = (k - 1) + 1 := by omega
          conv_lhs => rw [hk', Nat.factorial_succ, mul_comm,
            Nat.factorization_mul (Nat.factorial_ne_zero _) (by omega), Finsupp.add_apply]
          rw [← hk']
        rw [hterm, hdiv_n, hmod_n, hdiv_s, hmod_s, hfact]
        have hmul_k : k * (1 + (q ^ 2 - 1).factorization 2) =
            (k - 1) * (1 + (q ^ 2 - 1).factorization 2) + (1 + (q ^ 2 - 1).factorization 2) := by
          have hk' : k = (k - 1) + 1 := by omega
          conv_lhs => rw [hk']
          ring
        rw [hmul_k]; ring
      · have h2k : n + 1 = 2 * k + 1 := by omega
        have hdiv_n : n / 2 = k := by omega
        have hmod_n : n % 2 = 0 := by omega
        have hdiv_s : (n + 1) / 2 = k := by omega
        have hmod_s : (n + 1) % 2 = 1 := by omega
        have hterm : (q ^ (n + 1) - 1).factorization 2 = 1 := by
          rw [h2k]; exact padicValNat_two_pow_sub_one_odd_exp hq hq3'
        rw [hterm, hdiv_n, hmod_n, hdiv_s, hmod_s, add_zero]
  exact hrec N

private lemma fact_mul_prime {ℓ : ℕ} (hℓ : ℓ.Prime) (k : ℕ) :
    (ℓ * k).factorial.factorization ℓ = k + k.factorial.factorization ℓ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsplit : (ℓ * (k + 1)).factorial =
        (ℓ * k).factorial * ∏ j ∈ Finset.Icc 1 ℓ, (ℓ * k + j) := by
      have hprod : ∀ m : ℕ, (ℓ * k + m).factorial =
          (ℓ * k).factorial * ∏ j ∈ Finset.Icc 1 m, (ℓ * k + j) := fun m ↦ by
        induction m with
        | zero => simp
        | succ m ihm =>
          rw [← add_assoc, Nat.factorial_succ, ihm, Finset.prod_Icc_succ_top (by omega)]
          ring
      simpa [mul_add, mul_one] using hprod ℓ
    have hne_prod : ∏ j ∈ Finset.Icc 1 ℓ, (ℓ * k + j) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun j hj ↦ by rw [Finset.mem_Icc] at hj; omega
    rw [hsplit, Nat.factorization_mul (Nat.factorial_ne_zero _) hne_prod, Finsupp.add_apply, ih,
      Nat.factorization_prod_apply (fun j hj ↦ by rw [Finset.mem_Icc] at hj; omega)]
    rw [Finset.sum_eq_single ℓ]
    · have htop : ℓ * k + ℓ = ℓ * (k + 1) := by ring
      rw [htop, Nat.factorization_mul hℓ.ne_zero (by omega), Finsupp.add_apply,
        hℓ.factorization_self, Nat.factorial_succ,
        Nat.factorization_mul (by omega) (Nat.factorial_ne_zero k), Finsupp.add_apply]
      ring
    · intro j hj hjne
      rw [Finset.mem_Icc] at hj
      refine Nat.factorization_eq_zero_of_not_dvd fun hd ↦ ?_
      have hdj : ℓ ∣ j := (Nat.dvd_add_right (dvd_mul_right ℓ k)).1 hd
      exact absurd (Nat.le_of_dvd (by omega) hdj) (by omega)
    · intro hm; exact absurd (Finset.mem_Icc.2 ⟨hℓ.one_lt.le, le_rfl⟩) hm

/-- Prime-power factorial recursion:
`v_ℓ((ℓ^{t+1})!) = ℓ · v_ℓ((ℓ^t)!) + 1` (`\label{lem:sct-pkd-fact-split}`). -/
theorem fact_pow_succ {ℓ : ℕ} (hℓ : ℓ.Prime) (t : ℕ) :
    (ℓ ^ (t + 1)).factorial.factorization ℓ = ℓ * (ℓ ^ t).factorial.factorization ℓ + 1 := by
  induction t with
  | zero =>
    simp only [pow_zero, pow_one, Nat.factorial_one, Nat.factorization_one, Finsupp.zero_apply,
      mul_zero, zero_add]
    have h := fact_mul_prime hℓ 1
    simpa using h
  | succ t ih =>
    have h1 : (ℓ ^ (t + 2)).factorial.factorization ℓ =
        ℓ ^ (t + 1) + (ℓ ^ (t + 1)).factorial.factorization ℓ := by
      rw [pow_succ', fact_mul_prime hℓ (ℓ ^ (t + 1))]
    have h2 : (ℓ ^ (t + 1)).factorial.factorization ℓ =
        ℓ ^ t + (ℓ ^ t).factorial.factorization ℓ := by
      rw [pow_succ', fact_mul_prime hℓ (ℓ ^ t)]
    rw [h1, ih, pow_succ']
    calc ℓ * ℓ ^ t + (ℓ * (ℓ ^ t).factorial.factorization ℓ + 1)
        = ℓ * (ℓ ^ t + (ℓ ^ t).factorial.factorization ℓ) + 1 := by ring
      _ = ℓ * (ℓ ^ (t + 1)).factorial.factorization ℓ + 1 := by rw [← h2]
      _ = ℓ * (ℓ * (ℓ ^ t).factorial.factorization ℓ + 1) + 1 := by rw [ih]

private lemma fact_add_of_lt_pow {ℓ : ℕ} (hℓ : ℓ.Prime) (d t rem : ℕ) (hrem : rem < ℓ ^ t) :
    (d * ℓ ^ t + rem).factorial.factorization ℓ =
      (d * ℓ ^ t).factorial.factorization ℓ + rem.factorial.factorization ℓ := by
  induction rem with
  | zero => simp
  | succ r ih =>
    rw [← add_assoc, Nat.factorial_succ,
      Nat.factorization_mul (by omega) (Nat.factorial_ne_zero _), Finsupp.add_apply,
      ih (by omega), Nat.factorial_succ,
      Nat.factorization_mul (by omega) (Nat.factorial_ne_zero _), Finsupp.add_apply]
    have hsame : (d * ℓ ^ t + (r + 1)).factorization ℓ = (r + 1).factorization ℓ := by
      set v := (r + 1).factorization ℓ
      have hv_lt : v < t := by
        by_contra hge
        have hle : t ≤ v := by omega
        have hdvd : ℓ ^ t ∣ r + 1 :=
          (hℓ.pow_dvd_iff_le_factorization (by omega)).2 hle
        exact absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)
      have hv_dvd : ℓ ^ v ∣ r + 1 := (hℓ.pow_dvd_iff_le_factorization (by omega)).2 le_rfl
      have hv_ndvd : ¬ ℓ ^ (v + 1) ∣ r + 1 := by
        rw [hℓ.pow_dvd_iff_le_factorization (by omega)]; omega
      have h1 : ℓ ^ v ∣ d * ℓ ^ t + (r + 1) :=
        dvd_add (dvd_mul_of_dvd_right (pow_dvd_pow ℓ hv_lt.le) d) hv_dvd
      have h2 : ¬ ℓ ^ (v + 1) ∣ d * ℓ ^ t + (r + 1) := fun hd ↦
        hv_ndvd ((Nat.dvd_add_right
          (dvd_mul_of_dvd_right (pow_dvd_pow ℓ (by omega)) d)).1 hd)
      have hge1 := (hℓ.pow_dvd_iff_le_factorization (by omega)).1 h1
      have hlt2 : ¬ v + 1 ≤ (d * ℓ ^ t + (r + 1)).factorization ℓ := fun h ↦
        h2 ((hℓ.pow_dvd_iff_le_factorization (by omega)).2 h)
      omega
    rw [show d * ℓ ^ t + r + 1 = d * ℓ ^ t + (r + 1) by omega, hsame]
    ring

private lemma fact_mul_pow_add {ℓ : ℕ} (hℓ : ℓ.Prime) (d t : ℕ) (hd : d + 1 < ℓ) :
    ((d + 1) * ℓ ^ t).factorial.factorization ℓ =
      (d * ℓ ^ t).factorial.factorization ℓ + (ℓ ^ t).factorial.factorization ℓ := by
  have hpos : 0 < ℓ ^ t := pow_pos hℓ.pos t
  have h1 : (d + 1) * ℓ ^ t = (d * ℓ ^ t + (ℓ ^ t - 1)) + 1 := by
    have : (d + 1) * ℓ ^ t = d * ℓ ^ t + ℓ ^ t := by ring
    omega
  have h2 : ℓ ^ t = (ℓ ^ t - 1) + 1 := by omega
  have hlt : ℓ ^ t - 1 < ℓ ^ t := by omega
  conv_lhs => rw [h1]
  rw [Nat.factorial_succ, Nat.factorization_mul (by omega) (Nat.factorial_ne_zero _),
    Finsupp.add_apply, fact_add_of_lt_pow hℓ d t (ℓ ^ t - 1) hlt]
  conv_rhs => rw [h2, Nat.factorial_succ,
    Nat.factorization_mul (by omega) (Nat.factorial_ne_zero _), Finsupp.add_apply]
  have hndvd : ¬ ℓ ∣ d + 1 := fun h ↦ absurd (Nat.le_of_dvd (by omega) h) (by omega)
  have hval : ((d + 1) * ℓ ^ t).factorization ℓ = (ℓ ^ t).factorization ℓ := by
    rw [Nat.factorization_mul (by omega) hpos.ne', Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hndvd, zero_add]
  rw [← h1, ← h2, hval]
  ring

/-- **Base-`ℓ` Factorial Splitting**: every `N ≥ 2` not of the form `ℓ ^ t` splits as `N = a + b`
with `0 < a, b` and `v_ℓ(N!) = v_ℓ(a!) + v_ℓ(b!)` (`\label{lem:sct-pkd-fact-split}`). -/
theorem exists_block_split_of_not_pow {ℓ : ℕ} (hℓ : ℓ.Prime) {N : ℕ}
    (hN : 2 ≤ N) (hnot : ∀ t : ℕ, N ≠ ℓ ^ t) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a + b = N ∧
      N.factorial.factorization ℓ = a.factorial.factorization ℓ + b.factorial.factorization ℓ := by
  let t := Nat.log ℓ N
  have hle : ℓ ^ t ≤ N := Nat.pow_log_le_self ℓ (by omega)
  have hlt : N < ℓ ^ (t + 1) := Nat.lt_pow_succ_log_self hℓ.one_lt N
  let d := N / ℓ ^ t
  let rem := N % ℓ ^ t
  have hpos : 0 < ℓ ^ t := pow_pos hℓ.pos t
  have hd_pos : 1 ≤ d := Nat.div_pos hle hpos
  have hd_lt : d < ℓ := by
    rw [Nat.div_lt_iff_lt_mul hpos]
    simpa [pow_succ'] using hlt
  have hrem_lt : rem < ℓ ^ t := Nat.mod_lt N hpos
  have hdecomp : d * ℓ ^ t + rem = N := by
    have hdm : ℓ ^ t * d + rem = N := Nat.div_add_mod N (ℓ ^ t)
    rwa [mul_comm] at hdm
  by_cases hrem0 : rem = 0
  · have hd2 : 2 ≤ d := by
      by_contra hlt2
      have hd1 : d = 1 := by omega
      exact hnot t (by rw [← hdecomp, hd1, hrem0, one_mul, add_zero])
    have hsum_d : (d - 1) * ℓ ^ t + ℓ ^ t = N := by
      have h1 : (d - 1) * ℓ ^ t + ℓ ^ t = d * ℓ ^ t := by
        have hsub : d = (d - 1) + 1 := by omega
        conv_rhs => rw [hsub]
        ring
      rw [h1, ← hdecomp, hrem0, add_zero]
    have hN_eq : N = ((d - 1) + 1) * ℓ ^ t := by
      have hsub : d = (d - 1) + 1 := by omega
      rw [← hsub, ← hdecomp, hrem0, add_zero]
    refine ⟨(d - 1) * ℓ ^ t, ℓ ^ t, Nat.mul_pos (by omega) hpos, hpos, hsum_d, ?_⟩
    rw [hN_eq]
    exact fact_mul_pow_add hℓ (d - 1) t (by omega)
  · refine ⟨d * ℓ ^ t, rem, Nat.mul_pos (by omega) hpos, Nat.pos_of_ne_zero hrem0, hdecomp, ?_⟩
    rw [← hdecomp]
    exact fact_add_of_lt_pow hℓ d t rem hrem_lt

end PadicValuations

/-! ### 3. Ground Witnesses and Sharpness -/

section GroundAndSharpness

/-- Ground witnesses and sharpness for `ProductKunnethDetect`:
1. `v_2(|GL_4(𝔽_5)|) = 11 = 4 · 2 + 3` (`q = 5 ≡ 1 mod 4`);
2. `v_2(|GL_5(𝔽_3)|) = 10 = 2 · 4 + 1 + 1` (`q = 3 ≡ 3 mod 4`);
3. `exists_block_split_of_not_pow` splits `N = 6` at `ℓ = 2` with `v_2(6!) = 4`;
4. Sharpness: `v_2(|GL_2(𝔽_3)|) = 4 ≠ 2 · v_2(3 - 1) + v_2(2!) = 3`
   (`\label{prop:sct-pkd-ground}`). -/
theorem ground_and_sharpness_productKunnethDetect :
    padicValNat 2 (Nat.card (GL (Fin 4) (ZMod 5))) = 11 ∧
      padicValNat 2 (Nat.card (GL (Fin 5) (ZMod 3))) = 10 ∧
      (6 : ℕ).factorial.factorization 2 = 4 ∧
      padicValNat 2 (Nat.card (GL (Fin 2) (ZMod 3))) = 4 := by
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have _ : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have hgl2_3 : padicValNat 2 (Nat.card (GL (Fin 2) (ZMod 3))) = 4 := by
    have hcard : Nat.card (GL (Fin 2) (ZMod 3)) = 48 := by
      rw [Matrix.card_GL_field, Fin.prod_univ_two]; simp [ZMod.card]
    rw [hcard, padicValNat_eq_fact]
    have : (48 : ℕ) = 2 ^ 4 * 3 := by norm_num
    rw [this, Nat.factorization_mul (by norm_num) (by norm_num), Finsupp.add_apply,
      Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
      Nat.Prime.factorization_self Nat.prime_two, mul_one,
      Nat.factorization_eq_zero_of_not_dvd (by decide), add_zero]
  have hv4 : padicValNat 2 (4 : ℕ) = 2 := by
    rw [padicValNat_eq_fact, show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.factorization_pow,
      Finsupp.smul_apply, smul_eq_mul, Nat.Prime.factorization_self Nat.prime_two, mul_one]
  have hv24 : padicValNat 2 (24 : ℕ) = 3 := by
    rw [padicValNat_eq_fact, show (24 : ℕ) = 2 ^ 3 * 3 by norm_num,
      Nat.factorization_mul (by norm_num) (by norm_num), Finsupp.add_apply,
      Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
      Nat.Prime.factorization_self Nat.prime_two, mul_one,
      Nat.factorization_eq_zero_of_not_dvd (by decide), add_zero]
  have hv2 : padicValNat 2 (2 : ℕ) = 1 := by
    rw [padicValNat_eq_fact, Nat.Prime.factorization_self Nat.prime_two]
  refine ⟨?_, ?_, ?_, hgl2_3⟩
  · rw [padicValNat_card_GL_field_of_dvd_sub_one (ℓ := 2) (ZMod 5) (by decide) (Or.inr (by decide))]
    simp only [ZMod.card]
    rw [show (5 - 1 : ℕ) = 4 by rfl, show (4 : ℕ).factorial = 24 by decide, hv4, hv24]
  · rw [padicValNat_two_card_GL_mod_four_eq_three (ZMod 3) (by decide)]
    rw [show (5 / 2 : ℕ) = 2 by decide, show (5 % 2 : ℕ) = 1 by decide,
      show (2 : ℕ).factorial = 2 by decide, hgl2_3, hv2]
  · rw [show (6 : ℕ).factorial = 2 ^ 4 * 45 by decide,
      Nat.factorization_mul (by norm_num) (by norm_num), Finsupp.add_apply,
      Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
      Nat.Prime.factorization_self Nat.prime_two, mul_one,
      Nat.factorization_eq_zero_of_not_dvd (by decide), add_zero]

end GroundAndSharpness

end PaperLib.NumberTheory.Iwasawa.SouleChernTower.ProductKunnethDetect
