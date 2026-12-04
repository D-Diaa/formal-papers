/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.SimplicialSet.RealizationCW
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.HomotopyInvariance
public import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Coproduct
public import TauCeti.AlgebraicTopology.Singular.ModuleChains.Basic

import PaperLib.CategoryTheory.HigherToposAlgebra.BoorsTwoSegal.RealizationEquiv
import Mathlib.AlgebraicTopology.SimplicialSet.Monomorphisms
import TauCeti.Algebra.Category.ModuleCat.AB
import TauCeti.Algebra.Homology.HomologicalComplex.QuasiIso
import TauCeti.AlgebraicTopology.Singular.Sphere

/-!
# Simplicial Weak-Equivalence Homology Invariance and the Singular Homology Bridge

This module proves that anodyne extensions and weak homotopy equivalences of simplicial sets induce
quasi-isomorphisms on simplicial chain complexes with module coefficients and establishes the
natural comparison isomorphism between simplicial homology `X.homology M k` and the singular
homology of the geometric realization `|X|`.

## Main declarations

- `SSet.preservesColimitsOfSize_chainComplexFunctor_obj`,
  `SSet.preservesMonomorphisms_chainComplexFunctor_obj`: small-colimit and monomorphism
  preservation of `(SSet.chainComplexFunctor (ModuleCat.{u} R)).obj M`.
- `SSet.quasiIso_chainComplexMap_horn_ι`: horn inclusions `Λ[n + 1, k].ι` induce
  quasi-isomorphisms on simplicial chain complexes.
- `SSet.quasiIso_chainComplexMap_of_anodyneExtensions`: anodyne extensions induce
  quasi-isomorphisms on simplicial chain complexes.
- `SSet.quasiIso_chainComplexMap_of_isWeakHomotopyEquivalence`,
  `SSet.isIso_homologyMap_of_isWeakHomotopyEquivalence`: simplicial weak homotopy equivalences
  induce quasi-isomorphisms on simplicial chains and isomorphisms on simplicial homology.
- `SSet.isWeakHomotopyEquivalence_sSetTopAdj_unit_app`: the unit `sSetTopAdj.unit.app X` is a
  simplicial weak homotopy equivalence for every simplicial set `X`.
- `SSet.homologyToTopSingularHomologyIso`, `SSet.homologyToTopSingularHomologyIso_def`,
  `SSet.homologyToTopSingularHomologyIso_hom`,
  `SSet.homologyMap_comp_homologyToTopSingularHomologyIso_hom`,
  `SSet.bijective_toTop_singularHomologyMap_iff`: natural comparison isomorphism between simplicial
  homology of `X` and singular homology of `|X|`.
- `SSet.nontrivial_boundary_two_homology_one_int`,
  `SSet.not_isIso_coprod_stdSimplex_zero_homologyMap_zero_int`: `[Nontrivial]` non-vacuity and
  sharpness witnesses.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory HomotopicalAlgebra
  MorphismProperty AlgebraicTopology TauCeti
open scoped Simplicial

universe u

namespace SSet

section ModuleCoefficients

variable {R : Type*} [CommRing R]

/-! ### 1. Colimit and Monomorphism Preservation of `SSet.chainComplexFunctor` -/

/-- For any `R`-module `M : ModuleCat.{u} R`, the simplicial chain complex functor
`(SSet.chainComplexFunctor (ModuleCat.{u} R)).obj M` preserves colimits of every `u`-small shape. -/
instance preservesColimitsOfSize_chainComplexFunctor_obj (M : ModuleCat.{u} R) :
    PreservesColimitsOfSize.{u, u} ((SSet.chainComplexFunctor.{u} (ModuleCat.{u} R)).obj M) where
  preservesColimitsOfShape := inferInstance

/-- For any `R`-module `M : ModuleCat.{u} R`, the simplicial chain complex functor
`(SSet.chainComplexFunctor (ModuleCat.{u} R)).obj M` preserves monomorphisms. -/
instance preservesMonomorphisms_chainComplexFunctor_obj (M : ModuleCat.{u} R) :
    ((SSet.chainComplexFunctor.{u} (ModuleCat.{u} R)).obj M).PreservesMonomorphisms where
  preserves f _ := SSet.mono_chainComplexMap f M

/-! ### 2. Horn Inclusions Induce Quasi-Isomorphisms on `chainComplex` -/

private lemma quasiIso_chainComplexMap_of_homotopyEquiv {X Y : SSet.{u}}
    (f : X ⟶ Y) (g : Y ⟶ X) (H₁ : SSet.Homotopy (f ≫ g) (𝟙 X))
    (H₂ : SSet.Homotopy (g ≫ f) (𝟙 Y)) (M : ModuleCat.{u} R) :
    QuasiIso (SSet.chainComplexMap f M) := by
  rw [quasiIso_iff]
  intro j
  rw [quasiIsoAt_iff_isIso_homologyMap]
  refine ⟨SSet.homologyMap g M j, ?_, ?_⟩
  · change SSet.homologyMap f M j ≫ SSet.homologyMap g M j = _
    rw [← SSet.homologyMap_comp, H₁.congr_homologyMap M j, SSet.homologyMap_id]
  · change SSet.homologyMap g M j ≫ SSet.homologyMap f M j = _
    rw [← SSet.homologyMap_comp, H₂.congr_homologyMap M j, SSet.homologyMap_id]

private lemma quasiIso_chainComplexMap_stdSimplex_to_zero (n : ℕ) (M : ModuleCat.{u} R) :
    QuasiIso (SSet.chainComplexMap (stdSimplex.isTerminalObj₀.from (Δ[n] : SSet.{u})) M) := by
  let p : (Δ[n] : SSet.{u}) ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from _
  let v₀ : (Δ[n] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  let s : (Δ[0] : SSet.{u}) ⟶ Δ[n] := SSet.const v₀
  have hps : p ≫ s = SSet.const v₀ := by ext _ _; rfl
  have hsp : s ≫ p = 𝟙 Δ[0] := stdSimplex.isTerminalObj₀.hom_ext _ _
  have H₁ : SSet.Homotopy (SSet.const v₀) (𝟙 (Δ[n] : SSet.{u})) := stdSimplex.contraction n
  rw [quasiIso_iff]
  intro j
  rw [quasiIsoAt_iff_isIso_homologyMap]
  refine ⟨SSet.homologyMap s M j, ?_, ?_⟩
  · change SSet.homologyMap p M j ≫ SSet.homologyMap s M j = _
    rw [← SSet.homologyMap_comp, hps, H₁.congr_homologyMap M j, SSet.homologyMap_id]
  · change SSet.homologyMap s M j ≫ SSet.homologyMap p M j = _
    rw [← SSet.homologyMap_comp, hsp, SSet.homologyMap_id]

private lemma mem_horn_vertex {n : ℕ} (k : Fin (n + 2)) :
    stdSimplex.const (n + 1) k (op ⦋0⦌) ∈
      (Λ[n + 1, k] : (Δ[n + 1] : SSet.{u}).Subcomplex).obj _ := by
  rw [mem_horn_iff_notMem_range]
  let j : Fin (n + 2) := if k = 0 then 1 else 0
  have hjk : j ≠ k := by by_cases hk : k = 0 <;> simp [j, hk, Ne.symm]
  exact ⟨j, hjk, fun ⟨_, ha⟩ ↦ hjk ha.symm⟩

private lemma horn_ext_asOrderHom {n : ℕ} {k : Fin (n + 2)} {m : SimplexCategoryᵒᵖ}
    {x y : (Λ[n + 1, k] : SSet.{u}).obj m}
    (h : ∀ i, stdSimplex.asOrderHom x.1 i = stdSimplex.asOrderHom y.1 i) : x = y := by
  apply Subtype.ext; apply stdSimplex.objEquiv.injective; ext i; exact congrArg Fin.val (h i)

private lemma mem_horn_of_eq_self_or_k {n : ℕ} {k : Fin (n + 2)} {m : SimplexCategoryᵒᵖ}
    (x : (Λ[n + 1, k] : SSet.{u}).obj m) (f : Fin (m.unop.len + 1) →o Fin (n + 2))
    (hf : ∀ a, f a = stdSimplex.asOrderHom x.1 a ∨ f a = k) :
    stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk f) ∈
      (Λ[n + 1, k] : (Δ[n + 1] : SSet.{u}).Subcomplex).obj m := by
  rw [mem_horn_iff]; intro huniv; apply (mem_horn_iff k x.1).1 x.2
  rw [Set.eq_univ_iff_forall] at huniv ⊢; intro j
  rcases huniv j with ⟨a, ha⟩ | rfl
  · change f a = j at ha
    rcases hf a with h1 | h2
    · exact Or.inl ⟨a, h1 ▸ ha⟩
    · exact Or.inr (h2 ▸ ha).symm
  · exact Or.inr rfl

private def hornMinMap (n : ℕ) (k : Fin (n + 2)) :
    (Λ[n + 1, k] : SSet.{u}) ⟶ (Λ[n + 1, k] : SSet.{u}) where
  app m := TypeCat.ofHom fun x ↦
    ⟨stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
        ⟨fun i ↦ min (stdSimplex.asOrderHom x.1 i) k,
          fun _ _ hij ↦ min_le_min_right k ((stdSimplex.asOrderHom x.1).monotone hij)⟩),
      mem_horn_of_eq_self_or_k x _ fun a ↦ min_choice (stdSimplex.asOrderHom x.1 a) k⟩
  naturality _ _ _ := by ext _; exact horn_ext_asOrderHom fun _ ↦ rfl

private def hornPrismMap {n : ℕ} {k : Fin (n + 2)} (φ : Fin (n + 2) × Fin 2 →o Fin (n + 2))
    (hφ : ∀ a e, φ (a, e) = a ∨ φ (a, e) = k) :
    (Λ[n + 1, k] : SSet.{u}) ⊗ Δ[1] ⟶ (Λ[n + 1, k] : SSet.{u}) where
  app m := TypeCat.ofHom fun p ↦
    ⟨stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
        (φ.comp ((stdSimplex.objEquiv p.1.1).toOrderHom.prod
          (stdSimplex.objEquiv p.2).toOrderHom))),
      mem_horn_of_eq_self_or_k p.1 _ fun a ↦ hφ _ _⟩
  naturality _ _ _ := by ext _; exact horn_ext_asOrderHom fun _ ↦ rfl

private def hornOrderHom (n : ℕ) (k : Fin (n + 2)) (f : Fin (n + 2) →o Fin (n + 2))
    (hf : ∀ a, min a k ≤ f a) : Fin (n + 2) × Fin 2 →o Fin (n + 2) where
  toFun z := if z.2 = 0 then min z.1 k else f z.1
  monotone' := by
    rintro ⟨a, e⟩ ⟨b, g⟩ ⟨hab, heg⟩; dsimp only; split_ifs with he hg hg
    · exact min_le_min_right k hab
    · exact le_trans (hf a) (f.monotone hab)
    · simp only [Fin.le_def, Fin.ext_iff, Fin.val_zero] at he hg heg; omega
    · exact f.monotone hab

private def hornHomotopyId (n : ℕ) (k : Fin (n + 2)) :
    SSet.Homotopy (hornMinMap.{u} n k) (𝟙 (Λ[n + 1, k] : SSet.{u})) where
  h := hornPrismMap (hornOrderHom n k OrderHom.id fun a ↦ min_le_left a k) fun a e ↦ by
    change (if e = 0 then min a k else a) = a ∨ (if e = 0 then min a k else a) = k
    split_ifs; exacts [min_choice a k, Or.inl rfl]
  h₀ := by ext _ _; exact horn_ext_asOrderHom fun _ ↦ rfl
  h₁ := by ext _ _; exact horn_ext_asOrderHom fun _ ↦ rfl
  rel := by ext _ p; exact False.elim p.1.2

private def hornHomotopyConst (n : ℕ) (k : Fin (n + 2)) :
    SSet.Homotopy (hornMinMap.{u} n k)
      (SSet.const (⟨stdSimplex.const (n + 1) k (op ⦋0⦌), mem_horn_vertex k⟩ :
        (Λ[n + 1, k] : SSet.{u}) _⦋0⦌)) where
  h := hornPrismMap (hornOrderHom n k (OrderHom.const _ k) fun a ↦ min_le_right a k) fun a e ↦ by
    change (if e = 0 then min a k else k) = a ∨ (if e = 0 then min a k else k) = k
    split_ifs; exacts [min_choice a k, Or.inr rfl]
  h₀ := by ext _ _; exact horn_ext_asOrderHom fun _ ↦ rfl
  h₁ := by ext _ _; exact horn_ext_asOrderHom fun _ ↦ rfl
  rel := by ext _ p; exact False.elim p.1.2

private lemma quasiIso_chainComplexMap_horn_to_zero (n : ℕ) (k : Fin (n + 2))
    (M : ModuleCat.{u} R) :
    QuasiIso (SSet.chainComplexMap
      (stdSimplex.isTerminalObj₀.from (Λ[n + 1, k] : SSet.{u})) M) := by
  let p : (Λ[n + 1, k] : SSet.{u}) ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from _
  let v₀ : (Λ[n + 1, k] : SSet.{u}) _⦋0⦌ := ⟨stdSimplex.const (n + 1) k (op ⦋0⦌), mem_horn_vertex k⟩
  let s : (Δ[0] : SSet.{u}) ⟶ (Λ[n + 1, k] : SSet.{u}) := SSet.const v₀
  have hps : p ≫ s = SSet.const v₀ := by ext _ _; rfl
  have hsp : s ≫ p = 𝟙 Δ[0] := stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [quasiIso_iff]
  intro j
  rw [quasiIsoAt_iff_isIso_homologyMap]
  refine ⟨SSet.homologyMap s M j, ?_, ?_⟩
  · change SSet.homologyMap p M j ≫ SSet.homologyMap s M j = _
    rw [← SSet.homologyMap_comp, hps, ← (hornHomotopyConst n k).congr_homologyMap M j,
      (hornHomotopyId n k).congr_homologyMap M j, SSet.homologyMap_id]
  · change SSet.homologyMap s M j ≫ SSet.homologyMap p M j = _
    rw [← SSet.homologyMap_comp, hsp, SSet.homologyMap_id]

/-- Every horn inclusion `Λ[n + 1, k].ι : Λ[n + 1, k] ⟶ Δ[n + 1]` induces a quasi-isomorphism on
simplicial chain complexes with coefficients in `M : ModuleCat.{u} R`. -/
theorem quasiIso_chainComplexMap_horn_ι (n : ℕ) (k : Fin (n + 2)) (M : ModuleCat.{u} R) :
    QuasiIso (SSet.chainComplexMap (Λ[n + 1, k] : (Δ[n + 1] : SSet.{u}).Subcomplex).ι M) := by
  let pΛ : (Λ[n + 1, k] : SSet.{u}) ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from _
  let pΔ : (Δ[n + 1] : SSet.{u}) ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from _
  have hfac : (Λ[n + 1, k] : (Δ[n + 1] : SSet.{u}).Subcomplex).ι ≫ pΔ = pΛ :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  have := quasiIso_chainComplexMap_stdSimplex_to_zero (n + 1) M
  have hcomp : QuasiIso (SSet.chainComplexMap
      (Λ[n + 1, k] : (Δ[n + 1] : SSet.{u}).Subcomplex).ι M ≫ SSet.chainComplexMap pΔ M) := by
    rw [← Functor.map_comp, hfac]
    exact quasiIso_chainComplexMap_horn_to_zero n k M
  exact quasiIso_of_comp_right _ (SSet.chainComplexMap pΔ M)

/-! ### 3. Anodyne Extensions Induce Quasi-Isomorphisms on `chainComplex` -/

private lemma quasiIso_chainComplexMap_of_coproducts_J {A B : SSet.{u}} {m : A ⟶ B}
    (hm : (coproducts.{u} modelCategoryQuillen.J.{u}) m) (M : ModuleCat.{u} R) :
    QuasiIso (SSet.chainComplexMap m M) := by
  let F : SSet.{u} ⥤ ChainComplex (ModuleCat.{u} R) ℕ :=
    (SSet.chainComplexFunctor.{u} (ModuleCat.{u} R)).obj M
  let Q : MorphismProperty (ChainComplex (ModuleCat.{u} R) ℕ) :=
    HomologicalComplex.quasiIso (ModuleCat.{u} R) (ComplexShape.down ℕ)
  have hcoprod : IsStableUnderCoproducts.{u} (Q.inverseImage F) :=
    ⟨fun J ↦ inferInstanceAs ((Q.inverseImage F).IsStableUnderColimitsOfShape (Discrete J))⟩
  have hJ : modelCategoryQuillen.J.{u} ≤ Q.inverseImage F := by
    intro U V g hg
    simp only [modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hg
    obtain ⟨n, ⟨k⟩⟩ := hg
    exact quasiIso_chainComplexMap_horn_ι n k M
  exact (coproducts_le_iff.2 hJ) m hm

private lemma quasiIso_chainComplexMap_of_pushouts_coproducts_J {X Y : SSet.{u}} {f : X ⟶ Y}
    (hf : (coproducts.{u} modelCategoryQuillen.J.{u}).pushouts f) (M : ModuleCat.{u} R) :
    QuasiIso (SSet.chainComplexMap f M) := by
  obtain ⟨U, V, m, a, j, hm, hpo⟩ := hf
  have hmono_m : Mono m :=
    ((coproducts_le_iff (Q := monomorphisms SSet.{u})).2
      modelCategoryQuillen.J_le_monomorphisms) m hm
  have : Mono (SSet.chainComplexMap m M) := SSet.mono_chainComplexMap m M
  have : QuasiIso (SSet.chainComplexMap m M) := quasiIso_chainComplexMap_of_coproducts_J hm M
  exact (hpo.flip.map
    ((SSet.chainComplexFunctor.{u} (ModuleCat.{u} R)).obj M)).quasiIso_inr_of_mono_of_quasiIso

private lemma quasiIso_chainComplexMap_of_transfinite_J {X Y : SSet.{u}} {f : X ⟶ Y}
    (hf : transfiniteCompositionsOfShape
      (coproducts.{u} modelCategoryQuillen.J.{u}).pushouts ℕ f)
    (M : ModuleCat.{u} R) :
    QuasiIso (SSet.chainComplexMap f M) := by
  obtain ⟨c⟩ := hf
  let F : SSet.{u} ⥤ ChainComplex (ModuleCat.{u} R) ℕ :=
    (SSet.chainComplexFunctor.{u} (ModuleCat.{u} R)).obj M
  let Q : MorphismProperty (ChainComplex (ModuleCat.{u} R) ℕ) :=
    HomologicalComplex.quasiIso (ModuleCat.{u} R) (ComplexShape.down ℕ)
  have hbot : ∀ n : ℕ, QuasiIso (F.map (c.F.map (homOfLE (Nat.zero_le n)))) := by
    intro n
    induction n with
    | zero =>
      rw [show homOfLE (Nat.zero_le 0) = 𝟙 (0 : ℕ) from Subsingleton.elim _ _, c.F.map_id,
        F.map_id]
      infer_instance
    | succ n ih =>
      rw [← homOfLE_comp (Nat.zero_le n) n.le_succ, c.F.map_comp, F.map_comp]
      have : QuasiIso (F.map (c.F.map (homOfLE n.le_succ))) :=
        quasiIso_chainComplexMap_of_pushouts_coproducts_J (c.map_mem n (not_isMax n)) M
      exact inferInstance
  have : HasExactColimitsOfShape ℕ (ModuleCat.{u} R) := by
    have : UnivLE.{0, u} := inferInstance
    have : AB5OfSize.{0, 0} (ModuleCat.{u} R) := inferInstance
    infer_instance
  let C₀ : ℕ ⥤ SSet.{u} := (Functor.const ℕ).obj (c.F.obj 0)
  let s₀ : Cocone C₀ :=
    { pt := c.F.obj 0
      ι := { app := fun _ ↦ 𝟙 (c.F.obj 0), naturality := fun _ _ _ ↦ by simp [C₀] } }
  let hs₀ : IsColimit s₀ :=
    { desc := fun s ↦ s.ι.app 0
      fac := fun s j ↦ by simpa [s₀, C₀] using (s.w (homOfLE (Nat.zero_le j))).symm
      uniq := fun s m hm ↦ by
        have h0 : 𝟙 (c.F.obj 0) ≫ m = s.ι.app 0 := hm 0
        rwa [Category.id_comp] at h0 }
  let α : C₀ ⟶ c.F :=
    { app := fun n ↦ c.F.map (homOfLE (Nat.zero_le n))
      naturality := fun i j u ↦ by
        change 𝟙 _ ≫ c.F.map _ = c.F.map _ ≫ c.F.map u
        rw [Category.id_comp, ← c.F.map_comp]
        rfl }
  have hQ_incl0 : (Q.inverseImage F) (c.incl.app 0) :=
    IsStableUnderColimitsOfShape.condition (W := Q.inverseImage F)
      C₀ c.F s₀ (Cocone.mk Y c.incl) hs₀ c.isColimit α hbot (c.incl.app 0)
      (fun j ↦ by
        change 𝟙 _ ≫ c.incl.app 0 = c.F.map (homOfLE (Nat.zero_le j)) ≫ c.incl.app j
        rw [Category.id_comp]
        exact ((c.incl.naturality (homOfLE (Nat.zero_le j))).trans (Category.comp_id _)).symm)
  have : QuasiIso (F.map (c.incl.app 0)) := hQ_incl0
  have hfac : f = c.isoBot.inv ≫ c.incl.app 0 := c.fac.symm
  rw [show SSet.chainComplexMap f M = F.map f from rfl, hfac, F.map_comp]
  infer_instance

/-- Every anodyne extension `i : X ⟶ Y` of simplicial sets induces a quasi-isomorphism on
simplicial chain complexes with coefficients in `M : ModuleCat.{u} R`. -/
theorem quasiIso_chainComplexMap_of_anodyneExtensions {X Y : SSet.{u}} {i : X ⟶ Y}
    (hi : anodyneExtensions i) (M : ModuleCat.{u} R) :
    QuasiIso (SSet.chainComplexMap i M) := by
  rw [anodyneExtensions_eq_retracts_transfiniteCompositionsOfShape] at hi
  obtain ⟨A, B, f, hr, hf⟩ := hi
  have : QuasiIso (SSet.chainComplexMap f M) := quasiIso_chainComplexMap_of_transfinite_J hf M
  exact quasiIso_of_retractArrow (hr.map ((SSet.chainComplexFunctor.{u} (ModuleCat.{u} R)).obj M))

/-! ### 4. Weak Homotopy Equivalences Induce `QuasiIso` and `IsIso` on `SSet.homology` -/

/-- Every weak homotopy equivalence `f : X ⟶ Y` of simplicial sets induces a quasi-isomorphism on
simplicial chain complexes with coefficients in `M : ModuleCat.{u} R`. -/
theorem quasiIso_chainComplexMap_of_isWeakHomotopyEquivalence {X Y : SSet.{u}} (f : X ⟶ Y)
    [IsWeakHomotopyEquivalence f] (M : ModuleCat.{u} R) :
    QuasiIso (SSet.chainComplexMap f M) := by
  open scoped SSet.modelCategoryQuillen in
  let FX := factorizationData anodyneExtensions (fibrations SSet.{u}) (terminal.from X)
  let FY := factorizationData anodyneExtensions (fibrations SSet.{u}) (terminal.from Y)
  have : KanComplex FX.Z := by
    rw [KanComplex, isFibrant_iff, HomotopicalAlgebra.fibration_iff]
    exact Subsingleton.elim FX.p (terminal.from FX.Z) ▸ FX.hp
  have : KanComplex FY.Z := by
    rw [KanComplex, isFibrant_iff, HomotopicalAlgebra.fibration_iff]
    exact Subsingleton.elim FY.p (terminal.from FY.Z) ▸ FY.hp
  have hsq : CommSq (f ≫ FY.i) FX.i FY.p (terminal.from FX.Z) := ⟨terminalIsTerminal.hom_ext _ _⟩
  have : HasLiftingProperty FX.i FY.p := FX.hi FY.p FY.hp
  let f' : FX.Z ⟶ FY.Z := hsq.lift
  have : IsWeakHomotopyEquivalence FX.i := anodyneExtensions.isWeakHomotopyEquivalence FX.hi
  have : IsWeakHomotopyEquivalence FY.i := anodyneExtensions.isWeakHomotopyEquivalence FY.hi
  have : IsWeakHomotopyEquivalence (FX.i ≫ f') :=
    hsq.fac_left.symm ▸ IsWeakHomotopyEquivalence.comp f FY.i
  have hf'_we : IsWeakHomotopyEquivalence f' := IsWeakHomotopyEquivalence.of_precomp FX.i f'
  obtain ⟨g', ⟨H₁⟩, ⟨H₂⟩⟩ := (isWeakHomotopyEquivalence_iff_exists_homotopy_inverse f').1 hf'_we
  have : QuasiIso (SSet.chainComplexMap f' M) :=
    quasiIso_chainComplexMap_of_homotopyEquiv f' g' H₁ H₂ M
  have : QuasiIso (SSet.chainComplexMap FX.i M) :=
    quasiIso_chainComplexMap_of_anodyneExtensions FX.hi M
  have : QuasiIso (SSet.chainComplexMap FY.i M) :=
    quasiIso_chainComplexMap_of_anodyneExtensions FY.hi M
  have hcomp : QuasiIso (SSet.chainComplexMap f M ≫ SSet.chainComplexMap FY.i M) := by
    rw [← Functor.map_comp, ← hsq.fac_left, Functor.map_comp]
    infer_instance
  exact quasiIso_of_comp_right (SSet.chainComplexMap f M) (SSet.chainComplexMap FY.i M)

/-- Every weak homotopy equivalence `f : X ⟶ Y` of simplicial sets induces an isomorphism on
simplicial homology `SSet.homologyMap f M k` in every degree `k : ℕ`. -/
theorem isIso_homologyMap_of_isWeakHomotopyEquivalence {X Y : SSet.{u}} (f : X ⟶ Y)
    [IsWeakHomotopyEquivalence f] (M : ModuleCat.{u} R) (k : ℕ) :
    IsIso (SSet.homologyMap f M k) := by
  have := quasiIso_chainComplexMap_of_isWeakHomotopyEquivalence f M
  exact inferInstanceAs (IsIso (HomologicalComplex.homologyMap (SSet.chainComplexMap f M) k))

/-! ### 5. Simplicial-to-Singular Homology Comparison Isomorphism -/

/-- For every simplicial set `X : SSet.{u}`, the adjunction unit
`sSetTopAdj.unit.app X : X ⟶ TopCat.toSSet.obj |X|` is a simplicial weak homotopy equivalence. -/
instance isWeakHomotopyEquivalence_sSetTopAdj_unit_app (X : SSet.{u}) :
    IsWeakHomotopyEquivalence (sSetTopAdj.unit.app X) := by
  open scoped SSet.modelCategoryQuillen in
  let FX := factorizationData anodyneExtensions (fibrations SSet.{u}) (terminal.from X)
  have : KanComplex FX.Z := by
    rw [KanComplex, isFibrant_iff, HomotopicalAlgebra.fibration_iff]
    exact Subsingleton.elim FX.p (terminal.from FX.Z) ▸ FX.hp
  have : IsWeakHomotopyEquivalence FX.i := anodyneExtensions.isWeakHomotopyEquivalence FX.hi
  have : IsWeakHomotopyEquivalence (TopCat.toSSet.map (toTop.map FX.i)) :=
    isWeakHomotopyEquivalence_toSSet_map (toTop.map FX.i) (isWeakHomotopyEquivalence_toTop_map FX.i)
  have : IsWeakHomotopyEquivalence (sSetTopAdj.unit.app FX.Z) :=
    isWeakHomotopyEquivalence_sSetTopAdj_unit FX.Z
  have : IsWeakHomotopyEquivalence
      (sSetTopAdj.unit.app X ≫ TopCat.toSSet.map (toTop.map FX.i)) :=
    sSetTopAdj.unit.naturality FX.i ▸ IsWeakHomotopyEquivalence.comp FX.i (sSetTopAdj.unit.app FX.Z)
  exact IsWeakHomotopyEquivalence.of_postcomp (sSetTopAdj.unit.app X)
    (TopCat.toSSet.map (toTop.map FX.i))

/-- Natural comparison isomorphism between the simplicial homology `X.homology M k` of a simplicial
set `X : SSet.{u}` and the singular homology of its geometric realization `|X|` with coefficients in
`M : ModuleCat.{u} R`, induced by `sSetTopAdj.unit.app X : X ⟶ TopCat.toSSet.obj |X|`. -/
def homologyToTopSingularHomologyIso (X : SSet.{u}) (M : ModuleCat.{u} R) (k : ℕ) :
    X.homology M k ≅ ((singularHomologyFunctor (ModuleCat.{u} R) k).obj M).obj |X| :=
  @asIso _ _ (X.homology M k) (((singularHomologyFunctor (ModuleCat.{u} R) k).obj M).obj |X|)
    (SSet.homologyMap (sSetTopAdj.unit.app X : X ⟶ TopCat.toSSet.obj |X|) M k)
    (isIso_homologyMap_of_isWeakHomotopyEquivalence
      (sSetTopAdj.unit.app X : X ⟶ TopCat.toSSet.obj |X|) M k)

/-- Definitional unfolding of `SSet.homologyToTopSingularHomologyIso`. -/
lemma homologyToTopSingularHomologyIso_def (X : SSet.{u}) (M : ModuleCat.{u} R) (k : ℕ) :
    homologyToTopSingularHomologyIso X M k =
      @asIso _ _ (X.homology M k) (((singularHomologyFunctor (ModuleCat.{u} R) k).obj M).obj |X|)
        (SSet.homologyMap (sSetTopAdj.unit.app X : X ⟶ TopCat.toSSet.obj |X|) M k)
        (isIso_homologyMap_of_isWeakHomotopyEquivalence
          (sSetTopAdj.unit.app X : X ⟶ TopCat.toSSet.obj |X|) M k) := by
  rw [homologyToTopSingularHomologyIso]

/-- The forward map of `SSet.homologyToTopSingularHomologyIso X M k` is the simplicial homology map
induced by `sSetTopAdj.unit.app X`. -/
@[simp, grind =]
lemma homologyToTopSingularHomologyIso_hom (X : SSet.{u}) (M : ModuleCat.{u} R) (k : ℕ) :
    (homologyToTopSingularHomologyIso X M k).hom =
      SSet.homologyMap (sSetTopAdj.unit.app X : X ⟶ TopCat.toSSet.obj |X|) M k := by
  rw [homologyToTopSingularHomologyIso]
  rfl

/-- Naturality of `SSet.homologyToTopSingularHomologyIso` with respect to morphisms `f : X ⟶ Y` of
simplicial sets. -/
@[reassoc]
theorem homologyMap_comp_homologyToTopSingularHomologyIso_hom {X Y : SSet.{u}} (f : X ⟶ Y)
    (M : ModuleCat.{u} R) (k : ℕ) :
    SSet.homologyMap f M k ≫ (homologyToTopSingularHomologyIso Y M k).hom =
      (homologyToTopSingularHomologyIso X M k).hom ≫
        ((singularHomologyFunctor (ModuleCat.{u} R) k).obj M).map (toTop.map f) := by
  rw [homologyToTopSingularHomologyIso_hom, homologyToTopSingularHomologyIso_hom]
  change SSet.homologyMap f M k ≫
      SSet.homologyMap (sSetTopAdj.unit.app Y : Y ⟶ TopCat.toSSet.obj |Y|) M k =
    SSet.homologyMap (sSetTopAdj.unit.app X : X ⟶ TopCat.toSSet.obj |X|) M k ≫
      SSet.homologyMap (TopCat.toSSet.map (toTop.map f)) M k
  rw [← SSet.homologyMap_comp, ← SSet.homologyMap_comp]
  exact congrArg (fun g : X ⟶ TopCat.toSSet.obj |Y| ↦ SSet.homologyMap g M k)
    (sSetTopAdj.unit.naturality f)

end ModuleCoefficients

/-- For `X, Y : SSet.{0}` and a commutative ring `R : Type`, the induced `R`-linear map on singular
homology of geometric realizations `(SSet.toTop.map f).hom.singularHomologyMap R k` is bijective if
and only if the simplicial homology map `SSet.homologyMap f (ModuleCat.of R R) k` is an
isomorphism. -/
theorem bijective_toTop_singularHomologyMap_iff {X Y : SSet.{0}} (f : X ⟶ Y)
    (R : Type) [CommRing R] (k : ℕ) :
    Function.Bijective ((SSet.toTop.map f).hom.singularHomologyMap R k) ↔
      IsIso (SSet.homologyMap f (ModuleCat.of R R) k) := by
  let M : ModuleCat.{0} R := ModuleCat.of R R
  let eX := homologyToTopSingularHomologyIso X M k
  let eY := homologyToTopSingularHomologyIso Y M k
  have hbij : Function.Bijective ((SSet.toTop.map f).hom.singularHomologyMap R k) ↔
      IsIso (((singularHomologyFunctor (ModuleCat.{0} R) k).obj M).map (toTop.map f)) := by
    rw [ConcreteCategory.isIso_iff_bijective]
    rfl
  rw [hbij]
  have hcomm : eX.hom ≫ ((singularHomologyFunctor (ModuleCat.{0} R) k).obj M).map (toTop.map f) =
      SSet.homologyMap f M k ≫ eY.hom :=
    (homologyMap_comp_homologyToTopSingularHomologyIso_hom f M k).symm
  refine ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩
  · have : IsIso (SSet.homologyMap f M k ≫ eY.hom) := hcomm ▸ inferInstance
    exact IsIso.of_isIso_comp_right (SSet.homologyMap f M k) eY.hom
  · have : IsIso (eX.hom ≫
        ((singularHomologyFunctor (ModuleCat.{0} R) k).obj M).map (toTop.map f)) :=
      hcomm.symm ▸ inferInstance
    exact IsIso.of_isIso_comp_left eX.hom _

/-! ### 6. Non-Vacuity and Sharpness Witnesses -/

/-- Non-vacuity witness: the first integral simplicial homology of `∂Δ[2]` is nontrivial
(`H₁(∂Δ[2]; ℤ) ≅ H₁(|∂Δ[2]|; ℤ) ≅ H₁(S¹; ℤ) ≅ ℤ`). -/
theorem nontrivial_boundary_two_homology_one_int :
    Nontrivial ↥((∂Δ[2] : SSet.{0}).homology (ModuleCat.of ℤ ℤ) 1) := by
  let M : ModuleCat.{0} ℤ := ModuleCat.of ℤ ℤ
  let eSimp : (∂Δ[2] : SSet.{0}).homology M 1 ≅
      ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj M).obj (TopCat.sphere.{0} 1) :=
    homologyToTopSingularHomologyIso (∂Δ[2] : SSet.{0}) M 1 ≪≫
      ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj M).mapIso (boundaryToTopIsoDiskBoundary 2)
  let eSphere : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj M).obj
      (TopCat.sphere.{0} 1)) ≃ₗ[ℤ] ℤ :=
    (((reducedSingularHomologySuccIso M 0).app (TopCat.sphere.{0} 1)).symm ≪≫
      reducedSingularHomologyTopCatSphereIso M 1).toLinearEquiv
  exact (eSimp.toLinearEquiv.trans eSphere).toEquiv.nontrivial

/-- Sharpness witness: on the fold map `coprod.desc (𝟙 Δ[0]) (𝟙 Δ[0]) : Δ[0] ⨿ Δ[0] ⟶ Δ[0]`
(which is not a weak homotopy equivalence), both source and target `H₀(-; ℤ)` are nontrivial, yet
the induced map on degree-`0` integral simplicial homology is not an isomorphism. -/
theorem not_isIso_coprod_stdSimplex_zero_homologyMap_zero_int :
    let M : ModuleCat.{0} ℤ := ModuleCat.of ℤ ℤ
    let f : (Δ[0] ⨿ Δ[0] : SSet.{0}) ⟶ Δ[0] := coprod.desc (𝟙 Δ[0]) (𝟙 Δ[0])
    Nontrivial ↥((Δ[0] ⨿ Δ[0] : SSet.{0}).homology M 0) ∧
      Nontrivial ↥((Δ[0] : SSet.{0}).homology M 0) ∧
      ¬ IsIso (SSet.homologyMap f M 0) := by
  let M : ModuleCat.{0} ℤ := ModuleCat.of ℤ ℤ
  let X : SSet.{0} := Δ[0] ⨿ Δ[0]
  let f : X ⟶ Δ[0] := coprod.desc (𝟙 Δ[0]) (𝟙 Δ[0])
  let v₀ : (Δ[0] : SSet.{0}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  let x₁ : X _⦋0⦌ := (coprod.inl : (Δ[0] : SSet.{0}) ⟶ X).app _ v₀
  let x₂ : X _⦋0⦌ := (coprod.inr : (Δ[0] : SSet.{0}) ⟶ X).app _ v₀
  have hπ_ne : π₀.mk x₁ ≠ π₀.mk x₂ := by
    let p : X ⟶ (Functor.const SimplexCategoryᵒᵖ).obj Bool :=
      coprod.desc
        (stdSimplex.isTerminalObj₀.from _ ≫ SSet.const (false : Bool))
        (stdSimplex.isTerminalObj₀.from _ ≫ SSet.const (true : Bool))
    intro h
    have hp := congrArg (mapπ₀ p) h
    rw [mapπ₀_mk, mapπ₀_mk] at hp
    have hx₁ : p.app (op ⦋0⦌) x₁ = false := by
      change (coprod.inl ≫ p).app (op ⦋0⦌) v₀ = false
      rw [coprod.inl_desc]
      rfl
    have hx₂ : p.app (op ⦋0⦌) x₂ = true := by
      change (coprod.inr ≫ p).app (op ⦋0⦌) v₀ = true
      rw [coprod.inr_desc]
      rfl
    rw [hx₁, hx₂] at hp
    have hrel :=
      (π₀.mk_eq_mk_iff (X := (Functor.const SimplexCategoryᵒᵖ).obj Bool) false true).1 hp
    have hbt : ∀ a b : Bool,
        Relation.EqvGen (π₀Rel (X := (Functor.const SimplexCategoryᵒᵖ).obj Bool)) a b → a = b := by
      intro a b hab
      induction hab with
      | rel u v huv =>
        obtain ⟨e⟩ := huv
        exact e.src_eq.symm.trans e.tgt_eq
      | refl _ => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    exact Bool.false_ne_true (hbt false true hrel)
  have hNT_target : Nontrivial ↥((Δ[0] : SSet.{0}).homology M 0) := by
    refine ⟨SSet.ιHomology₀ M v₀ (1 : ℤ), 0, fun h ↦ ?_⟩
    have hε := congrArg ((Δ[0] : SSet.{0}).homology₀ε M) h
    have h1 : (Δ[0] : SSet.{0}).homology₀ε M (SSet.ιHomology₀ M v₀ (1 : ℤ)) = (1 : ℤ) := by
      change (SSet.ιHomology₀ M v₀ ≫ (Δ[0] : SSet.{0}).homology₀ε M) (1 : ℤ) = (1 : ℤ)
      rw [SSet.ιHomology₀_homology₀ε]
      rfl
    rw [h1, map_zero] at hε
    exact one_ne_zero hε
  have hNT_source : Nontrivial ↥(X.homology M 0) := by
    refine ⟨SSet.ιHomology₀ M x₁ (1 : ℤ), 0, fun h ↦ ?_⟩
    have hε := congrArg (X.homology₀ε M) h
    have h1 : X.homology₀ε M (SSet.ιHomology₀ M x₁ (1 : ℤ)) = (1 : ℤ) := by
      change (SSet.ιHomology₀ M x₁ ≫ X.homology₀ε M) (1 : ℤ) = (1 : ℤ)
      rw [SSet.ιHomology₀_homology₀ε]
      rfl
    rw [h1, map_zero] at hε
    exact one_ne_zero hε
  refine ⟨hNT_source, hNT_target, fun hiso ↦ ?_⟩
  have hinj : Function.Injective (SSet.homologyMap f M 0) :=
    (ConcreteCategory.isIso_iff_bijective (SSet.homologyMap f M 0)).1 hiso |>.1
  have hmap₁ : SSet.homologyMap f M 0 (SSet.ιHomology₀ M x₁ (1 : ℤ)) =
      SSet.ιHomology₀ M v₀ (1 : ℤ) := by
    change (SSet.ιHomology₀ M x₁ ≫ SSet.homologyMap f M 0) (1 : ℤ) = _
    rw [SSet.ιHomology₀_homologyMap]
    have hfx₁ : f.app (op ⦋0⦌) x₁ = v₀ := by
      change (coprod.inl ≫ f).app (op ⦋0⦌) v₀ = v₀
      rw [coprod.inl_desc]
      rfl
    rw [hfx₁]
  have hmap₂ : SSet.homologyMap f M 0 (SSet.ιHomology₀ M x₂ (1 : ℤ)) =
      SSet.ιHomology₀ M v₀ (1 : ℤ) := by
    change (SSet.ιHomology₀ M x₂ ≫ SSet.homologyMap f M 0) (1 : ℤ) = _
    rw [SSet.ιHomology₀_homologyMap]
    have hfx₂ : f.app (op ⦋0⦌) x₂ = v₀ := by
      change (coprod.inr ≫ f).app (op ⦋0⦌) v₀ = v₀
      rw [coprod.inr_desc]
      rfl
    rw [hfx₂]
  have heq_cls : SSet.ιHomology₀ M x₁ (1 : ℤ) = SSet.ιHomology₀ M x₂ (1 : ℤ) :=
    hinj (hmap₁.trans hmap₂.symm)
  let proj₁ : (∐ fun _ : π₀ X ↦ M) ⟶ M :=
    Sigma.desc fun c ↦ by classical exact if c = π₀.mk x₁ then 𝟙 M else 0
  have hp₁ : (X.homology₀Iso M).hom (SSet.ιHomology₀ M x₁ (1 : ℤ)) =
      Sigma.ι (fun _ : π₀ X ↦ M) (π₀.mk x₁) (1 : ℤ) := by
    change (SSet.ιHomology₀ M x₁ ≫ (X.homology₀Iso M).hom) (1 : ℤ) = _
    rw [SSet.ιHomology₀_homology₀Iso_hom]
  have hp₂ : (X.homology₀Iso M).hom (SSet.ιHomology₀ M x₂ (1 : ℤ)) =
      Sigma.ι (fun _ : π₀ X ↦ M) (π₀.mk x₂) (1 : ℤ) := by
    change (SSet.ιHomology₀ M x₂ ≫ (X.homology₀Iso M).hom) (1 : ℤ) = _
    rw [SSet.ιHomology₀_homology₀Iso_hom]
  have hproj₁ : proj₁ ((X.homology₀Iso M).hom (SSet.ιHomology₀ M x₁ (1 : ℤ))) = (1 : ℤ) := by
    rw [hp₁]
    change (Sigma.ι (fun _ : π₀ X ↦ M) (π₀.mk x₁) ≫ proj₁) (1 : ℤ) = (1 : ℤ)
    simp [proj₁]
  have hproj₂ : proj₁ ((X.homology₀Iso M).hom (SSet.ιHomology₀ M x₂ (1 : ℤ))) = (0 : ℤ) := by
    rw [hp₂]
    change (Sigma.ι (fun _ : π₀ X ↦ M) (π₀.mk x₂) ≫ proj₁) (1 : ℤ) = (0 : ℤ)
    simp [proj₁, hπ_ne.symm]
  rw [heq_cls, hproj₂] at hproj₁
  exact zero_ne_one hproj₁

end SSet

end
