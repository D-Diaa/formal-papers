module

public import PaperLib.AlgebraicTopology.PersistentHomology.Interleaving
public import PaperLib.AlgebraicTopology.PersistentHomology.IntervalModule
public import Mathlib.Order.UpperLower.CompleteLattice
public import Mathlib.Order.UpperLower.Principal

import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Pointwise Finite-Dimensional Persistence Modules, Direct Sums, and Cut Subquotients

Foundational definitions and invariance theorems for Crawley–Boevey's barcode decomposition:
pointwise finite-dimensional persistence diagrams, indexed diagram direct sums in `ModuleCat`,
and Crawley–Boevey's functorial lower/upper image and kernel subspaces, cut subquotients, and
interval multiplicities.

## Main declarations

- `CategoryTheory.Preorder.IsPointwiseFiniteDimensional`: pointwise finite-dimensionality class.
- `CategoryTheory.Preorder.directSumDiagram`, `directSumDiagram.ι`, `directSumDiagram.proj`,
  `directSumDiagram.desc`: indexed direct sums of persistence diagrams in `ModuleCat`.
- `CategoryTheory.Preorder.imBelowMinus`, `imBelowPlus`, `kerAboveMinus`, `kerAbovePlus`,
  `cutNum`, `cutDen`, `cutSubquotient`, `cutSubquotientEquiv`, `cutMultiplicity`,
  `intervalLowerCut`, `intervalUpperCut`, `intervalMultiplicity`: Crawley–Boevey functorial
  subspaces, cut subquotients, and canonical interval multiplicities.
-/

@[expose] public section

open DirectSum Module Submodule PaperLib.CategoryTheory PaperLib.CategoryTheory.Preorder

namespace CategoryTheory.Preorder

universe u v w

/-! ### Pointwise finite-dimensional persistence modules -/

section PointwiseFiniteDimensional
variable {P : Type*} [Preorder P] {k : Type u} [Ring k]

/-- A persistence module `M` is pointwise finite-dimensional if every stalk `M.obj p` is finitely
generated over `k`. -/
class IsPointwiseFiniteDimensional (M : Diagram P (ModuleCat.{w} k)) : Prop where
  /-- Every stalk `M.obj p` is finitely generated over `k`. -/
  finite (p : P) : Module.Finite k (M.obj p)

instance IsPointwiseFiniteDimensional.instFiniteObj (M : Diagram P (ModuleCat.{w} k))
    [hM : IsPointwiseFiniteDimensional M] (p : P) : Module.Finite k (M.obj p) := hM.finite p

/-- Characterization of `IsPointwiseFiniteDimensional` as pointwise `Module.Finite`. -/
lemma isPointwiseFiniteDimensional_iff (M : Diagram P (ModuleCat.{w} k)) :
    IsPointwiseFiniteDimensional M ↔ ∀ p : P, Module.Finite k (M.obj p) :=
  ⟨fun h ↦ h.finite, fun h ↦ ⟨h⟩⟩

/-- Definitional equality for `IsPointwiseFiniteDimensional`. -/
lemma isPointwiseFiniteDimensional_def (M : Diagram P (ModuleCat.{w} k)) :
    IsPointwiseFiniteDimensional M = ∀ p : P, Module.Finite k (M.obj p) :=
  propext (isPointwiseFiniteDimensional_iff M)

/-- Pointwise finite-dimensionality transfers across natural isomorphisms. -/
theorem IsPointwiseFiniteDimensional.of_iso {M N : Diagram P (ModuleCat.{w} k)} (e : M ≅ N)
    [IsPointwiseFiniteDimensional M] : IsPointwiseFiniteDimensional N :=
  ⟨fun p ↦ Module.Finite.equiv (e.app p).toLinearEquiv⟩

/-- Naturally isomorphic persistence modules are simultaneously pointwise finite-dimensional. -/
theorem isPointwiseFiniteDimensional_congr_iso {M N : Diagram P (ModuleCat.{w} k)} (e : M ≅ N) :
    IsPointwiseFiniteDimensional M ↔ IsPointwiseFiniteDimensional N :=
  ⟨fun _ ↦ .of_iso e, fun _ ↦ .of_iso e.symm⟩

end PointwiseFiniteDimensional

/-- Every interval persistence module `intervalModule k I` is pointwise finite-dimensional. -/
instance instIsPointwiseFiniteDimensional_intervalModule {P : Type*} [Preorder P] (k : Type u)
    [Ring k] (I : Set P) [I.OrdConnected] : IsPointwiseFiniteDimensional (intervalModule k I) :=
  ⟨fun _ ↦ inferInstance⟩

/-! ### Indexed direct sums of persistence diagrams -/

section DirectSumDiagram
variable {P : Type*} [Preorder P] {k : Type u} [Ring k] {ι : Type v}

/-- Pointwise direct sum of `F : ι → Diagram P (ModuleCat.{w} k)` acting via `DirectSum.lmap`. -/
def directSumDiagram (F : ι → Diagram P (ModuleCat.{w} k)) : Diagram P (ModuleCat.{max w v} k) where
  obj p := ModuleCat.of k (⨁ i : ι, ((F i).obj p : Type w))
  map f := ModuleCat.ofHom (DirectSum.lmap fun i ↦ ((F i).map f).hom)
  map_id _ := by
    classical
    apply ModuleCat.hom_ext; apply DirectSum.linearMap_ext; intro i; ext x; simp
  map_comp _ _ := by
    classical
    apply ModuleCat.hom_ext; apply DirectSum.linearMap_ext; intro i; ext x; simp

/-- Definitional characterization of `directSumDiagram`. -/
lemma directSumDiagram_def (F : ι → Diagram P (ModuleCat.{w} k)) :
    (∀ p : P, (directSumDiagram F).obj p = ModuleCat.of k (⨁ i : ι, ((F i).obj p : Type w))) ∧
      ∀ ⦃p q : P⦄ (f : p ⟶ q),
        ((directSumDiagram F).map f).hom = DirectSum.lmap fun i ↦ ((F i).map f).hom :=
  ⟨fun _ ↦ rfl, fun _ _ _ ↦ rfl⟩

/-- Stalk evaluation of `directSumDiagram`. -/
lemma directSumDiagram_obj (F : ι → Diagram P (ModuleCat.{w} k)) (p : P) :
    (directSumDiagram F).obj p = ModuleCat.of k (⨁ i : ι, ((F i).obj p : Type w)) := rfl

/-- Transition map evaluation of `directSumDiagram`. -/
@[simp, grind =]
lemma directSumDiagram_map (F : ι → Diagram P (ModuleCat.{w} k)) {p q : P} (f : p ⟶ q) :
    ((directSumDiagram F).map f).hom = DirectSum.lmap fun i ↦ ((F i).map f).hom := rfl

end DirectSumDiagram

namespace directSumDiagram
variable {P : Type*} [Preorder P] {k : Type u} [Ring k] {κ : Type v}
  (F : κ → Diagram P (ModuleCat.{max w v} k))

/-- Canonical inclusion morphism from the `i`-th summand `F i` into `directSumDiagram F`. -/
noncomputable def ι (i : κ) : F i ⟶ directSumDiagram F := by
  classical exact
    { app := fun p ↦ ModuleCat.ofHom (DirectSum.lof k κ (fun j ↦ ((F j).obj p : Type (max w v))) i)
      naturality := fun {p q} f ↦ by
        apply ModuleCat.hom_ext; ext x
        exact (DirectSum.lmap_lof (fun j ↦ ((F j).map f).hom) i x).symm }

/-- Component linear map of `directSumDiagram.ι`. -/
@[simp, grind =]
lemma ι_app_hom [DecidableEq κ] (i : κ) (p : P) :
    ((ι F i).app p).hom = DirectSum.lof k κ (fun j ↦ ((F j).obj p : Type (max w v))) i := by
  classical
  change @DirectSum.lof k _ κ (fun j ↦ ((F j).obj p : Type (max w v))) _ _ (Classical.decEq κ) i = _
  congr!

/-- Canonical projection morphism from `directSumDiagram F` onto the `i`-th summand `F i`. -/
def proj (i : κ) : directSumDiagram F ⟶ F i where
  app p := ModuleCat.ofHom (DirectSum.component k κ (fun j ↦ ((F j).obj p : Type (max w v))) i)
  naturality {_ _} _ := by apply ModuleCat.hom_ext; ext x; rfl

/-- Component linear map of `directSumDiagram.proj`. -/
@[simp, grind =]
lemma proj_app_hom (i : κ) (p : P) : ((proj F i).app p).hom =
    DirectSum.component k κ (fun j ↦ ((F j).obj p : Type (max w v))) i := rfl

/-- Universal morphism out of `directSumDiagram F` induced by a family `φ : ∀ i, F i ⟶ M`. -/
noncomputable def desc {M : Diagram P (ModuleCat.{max w v} k)} (φ : ∀ i : κ, F i ⟶ M) :
    directSumDiagram F ⟶ M := by
  classical exact
    { app := fun p ↦ ModuleCat.ofHom
        (DirectSum.toModule k κ (M.obj p : Type (max w v)) fun i ↦ ((φ i).app p).hom)
      naturality := fun {p q} f ↦ by
        apply ModuleCat.hom_ext; apply DirectSum.linearMap_ext; intro i; ext x
        have hnat := congrArg (fun m : (F i).obj p ⟶ M.obj q ↦ m.hom x) ((φ i).naturality f)
        change DirectSum.toModule k κ (M.obj q : Type (max w v)) (fun j ↦ ((φ j).app q).hom)
            (DirectSum.lmap (fun j ↦ ((F j).map f).hom)
              (DirectSum.lof k κ (fun j ↦ ((F j).obj p : Type (max w v))) i x)) =
          (M.map f).hom (DirectSum.toModule k κ (M.obj p : Type (max w v))
            (fun j ↦ ((φ j).app p).hom)
            (DirectSum.lof k κ (fun j ↦ ((F j).obj p : Type (max w v))) i x))
        rw [DirectSum.lmap_lof, DirectSum.toModule_lof, DirectSum.toModule_lof]
        simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hnat; exact hnat }

/-- Component linear map of `directSumDiagram.desc`. -/
@[simp, grind =]
lemma desc_app_hom [DecidableEq κ] {M : Diagram P (ModuleCat.{max w v} k)}
    (φ : ∀ i : κ, F i ⟶ M) (p : P) : ((desc F φ).app p).hom =
      DirectSum.toModule k κ (M.obj p : Type (max w v)) fun i ↦ ((φ i).app p).hom := by
  classical
  change @DirectSum.toModule k _ κ (fun j ↦ ((F j).obj p : Type (max w v)))
      (fun j ↦ ((F j).obj p).isAddCommGroup.toAddCommMonoid)
      (fun j ↦ ((F j).obj p).isModule) (Classical.decEq κ) (M.obj p : Type (max w v))
      (M.obj p).isAddCommGroup.toAddCommMonoid (M.obj p).isModule
      (fun i ↦ ((φ i).app p).hom) = _
  congr!

/-- Precomposing `directSumDiagram.desc F φ` with the `i`-th inclusion recovers `φ i`. -/
@[reassoc (attr := simp)]
lemma ι_desc {M : Diagram P (ModuleCat.{max w v} k)} (φ : ∀ i : κ, F i ⟶ M) (i : κ) :
    ι F i ≫ desc F φ = φ i := by
  classical
  refine NatTrans.ext (funext fun p ↦ ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_))
  rw [NatTrans.comp_app, ModuleCat.hom_comp, LinearMap.comp_apply, ι_app_hom, desc_app_hom]
  exact DirectSum.toModule_lof (R := k) (M := fun j ↦ ((F j).obj p : Type (max w v)))
    (φ := fun j ↦ ((φ j).app p).hom) i x

/-- Morphisms out of `directSumDiagram F` are determined by precomposition with `ι F i`. -/
@[ext]
theorem hom_ext {M : Diagram P (ModuleCat.{max w v} k)} {f g : directSumDiagram F ⟶ M}
    (h : ∀ i : κ, ι F i ≫ f = ι F i ≫ g) : f = g := by
  classical
  refine NatTrans.ext (funext fun p ↦ ModuleCat.hom_ext (DirectSum.linearMap_ext _ fun i ↦
    LinearMap.ext fun x ↦ ?_))
  have hi := congrArg (fun m : F i ⟶ M ↦ (m.app p).hom x) (h i)
  simp only [NatTrans.comp_app, ModuleCat.hom_comp, ι_app_hom] at hi; exact hi

/-- Composing the `i`-th inclusion with the `i`-th projection gives the identity on `F i`. -/
@[reassoc (attr := simp)]
theorem ι_proj_self (i : κ) : ι F i ≫ proj F i = 𝟙 (F i) := by
  classical
  refine NatTrans.ext (funext fun p ↦ ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_))
  rw [NatTrans.comp_app, ModuleCat.hom_comp, LinearMap.comp_apply, ι_app_hom, proj_app_hom]
  exact DirectSum.component.lof_self k (M := fun j ↦ ((F j).obj p : Type (max w v))) i x

/-- Composing the `i`-th inclusion with the `j`-th projection vanishes when `i ≠ j`. -/
@[reassoc]
theorem ι_proj_of_ne {i j : κ} (hij : i ≠ j) : ι F i ≫ proj F j = 0 := by
  classical
  refine NatTrans.ext (funext fun p ↦ ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_))
  simp only [NatTrans.comp_app, ModuleCat.hom_comp, ι_app_hom, proj_app_hom, NatTrans.app_zero,
    ModuleCat.hom_zero, LinearMap.zero_apply]
  exact (DirectSum.component.of k (M := fun m ↦ ((F m).obj p : Type (max w v))) j i x).trans
    (dite_eq_right hij)

end directSumDiagram

/-- Finite direct sums of pointwise finite-dimensional modules are pointwise finite-dimensional. -/
instance instIsPointwiseFiniteDimensional_directSumDiagram {P : Type*} [Preorder P] {k : Type u}
    [Ring k] {ι : Type v} [Finite ι] (F : ι → Diagram P (ModuleCat.{w} k))
    [∀ i, IsPointwiseFiniteDimensional (F i)] :
    IsPointwiseFiniteDimensional (directSumDiagram F) := by
  classical
  have := Fintype.ofFinite ι
  exact ⟨fun p ↦ Module.Finite.equiv
    (DirectSum.linearEquivFunOnFintype k ι (fun i ↦ ((F i).obj p : Type w))).symm⟩

/-! ### Crawley–Boevey functorial subspaces and cut/interval multiplicities -/

section FunctorialSubspaces
variable {R : Type*} [LinearOrder R] {k : Type u}

section RingSubspaces
variable [Ring k] (V : Diagram R (ModuleCat.{w} k))

/-- Lower image subspace `im⁻_t(C) := ⨆_{s ∈ C, s ≤ t} im V(s ≤ t)` in `V.obj t`. -/
noncomputable def imBelowMinus (C : LowerSet R) (t : R) : Submodule k (V.obj t) :=
  ⨆ (s : R) (hs : s ∈ C ∧ s ≤ t), LinearMap.range (V.map (homOfLE hs.2)).hom

/-- Upper image subspace `im⁺_t(C) := ⨅_{s ∉ C, s ≤ t} im V(s ≤ t)` in `V.obj t`. -/
noncomputable def imBelowPlus (C : LowerSet R) (t : R) : Submodule k (V.obj t) :=
  ⨅ (s : R) (hs : s ∉ C ∧ s ≤ t), LinearMap.range (V.map (homOfLE hs.2)).hom

/-- Lower kernel subspace `ker⁻_t(D) := ⨆_{u ∈ D, t ≤ u} ker V(t ≤ u)` in `V.obj t`. -/
noncomputable def kerAboveMinus (D : LowerSet R) (t : R) : Submodule k (V.obj t) :=
  ⨆ (u : R) (hu : u ∈ D ∧ t ≤ u), LinearMap.ker (V.map (homOfLE hu.2)).hom

/-- Upper kernel subspace `ker⁺_t(D) := ⨅_{u ∉ D, t ≤ u} ker V(t ≤ u)` in `V.obj t`. -/
noncomputable def kerAbovePlus (D : LowerSet R) (t : R) : Submodule k (V.obj t) :=
  ⨅ (u : R) (hu : u ∉ D ∧ t ≤ u), LinearMap.ker (V.map (homOfLE hu.2)).hom

/-- Definitional unfolding of `imBelowMinus`. -/
lemma imBelowMinus_def (C : LowerSet R) (t : R) : imBelowMinus V C t =
    ⨆ (s : R) (hs : s ∈ C ∧ s ≤ t), LinearMap.range (V.map (homOfLE hs.2)).hom := rfl

/-- Definitional unfolding of `imBelowPlus`. -/
lemma imBelowPlus_def (C : LowerSet R) (t : R) : imBelowPlus V C t =
    ⨅ (s : R) (hs : s ∉ C ∧ s ≤ t), LinearMap.range (V.map (homOfLE hs.2)).hom := rfl

/-- Definitional unfolding of `kerAboveMinus`. -/
lemma kerAboveMinus_def (D : LowerSet R) (t : R) : kerAboveMinus V D t =
    ⨆ (u : R) (hu : u ∈ D ∧ t ≤ u), LinearMap.ker (V.map (homOfLE hu.2)).hom := rfl

/-- Definitional unfolding of `kerAbovePlus`. -/
lemma kerAbovePlus_def (D : LowerSet R) (t : R) : kerAbovePlus V D t =
    ⨅ (u : R) (hu : u ∉ D ∧ t ≤ u), LinearMap.ker (V.map (homOfLE hu.2)).hom := rfl

private lemma map_homOfLE_comp {a b c : R} (hab : a ≤ b) (hbc : b ≤ c) :
    (V.map (homOfLE (hab.trans hbc))).hom =
      (V.map (homOfLE hbc)).hom.comp (V.map (homOfLE hab)).hom := by
  rw [← ModuleCat.hom_comp, ← V.map_comp,
    Subsingleton.elim (homOfLE hab ≫ homOfLE hbc) (homOfLE (hab.trans hbc))]

private lemma range_map_mono {s₁ s₂ t : R} (h₁₂ : s₁ ≤ s₂) (h₂t : s₂ ≤ t) :
    LinearMap.range (V.map (homOfLE (h₁₂.trans h₂t))).hom ≤
      LinearMap.range (V.map (homOfLE h₂t)).hom := by
  rintro _ ⟨x, rfl⟩; rw [map_homOfLE_comp V h₁₂ h₂t, LinearMap.comp_apply]; exact ⟨_, rfl⟩

private lemma ker_map_mono {t u₁ u₂ : R} (htu : t ≤ u₁) (hu : u₁ ≤ u₂) :
    LinearMap.ker (V.map (homOfLE htu)).hom ≤
      LinearMap.ker (V.map (homOfLE (htu.trans hu))).hom := fun x hx ↦ by
  rw [LinearMap.mem_ker, map_homOfLE_comp V htu hu, LinearMap.comp_apply,
    LinearMap.mem_ker.mp hx, map_zero]

private lemma range_map_refl_eq_top (t : R) :
    LinearMap.range (V.map (homOfLE (le_refl t))).hom = ⊤ := by
  rw [Subsingleton.elim (homOfLE (le_refl t)) (𝟙 t), V.map_id, ModuleCat.hom_id, LinearMap.range_id]

private lemma ker_map_refl_eq_bot (t : R) :
    LinearMap.ker (V.map (homOfLE (le_refl t))).hom = ⊥ := by
  rw [Subsingleton.elim (homOfLE (le_refl t)) (𝟙 t), V.map_id, ModuleCat.hom_id, LinearMap.ker_id]

/-- For every cut `C` and parameter `t`, `imBelowMinus V C t ≤ imBelowPlus V C t`. -/
theorem imBelowMinus_le_imBelowPlus (C : LowerSet R) (t : R) :
    imBelowMinus V C t ≤ imBelowPlus V C t :=
  iSup₂_le fun _ hs₁ ↦ le_iInf₂ fun _ hs₂ ↦
    range_map_mono V (le_of_not_gt fun hgt ↦ hs₂.1 (C.lower hgt.le hs₁.1)) hs₂.2

/-- For every cut `D` and parameter `t`, `kerAboveMinus V D t ≤ kerAbovePlus V D t`. -/
theorem kerAboveMinus_le_kerAbovePlus (D : LowerSet R) (t : R) :
    kerAboveMinus V D t ≤ kerAbovePlus V D t :=
  iSup₂_le fun _ hu₁ ↦ le_iInf₂ fun _ hu₂ ↦
    ker_map_mono V hu₁.2 (le_of_not_gt fun hgt ↦ hu₂.1 (D.lower hgt.le hu₁.1))

/-- Chain inclusion for image cuts: `C₁ < C₂` implies `imBelowPlus V C₁ t ≤ imBelowMinus V C₂ t`.
-/
theorem imBelowPlus_le_imBelowMinus_of_lt {C₁ C₂ : LowerSet R} (hC : C₁ < C₂) (t : R) :
    imBelowPlus V C₁ t ≤ imBelowMinus V C₂ t := by
  by_cases ht : t ∈ C₂
  · exact le_trans le_top (le_iSup₂_of_le t ⟨ht, le_rfl⟩ (by rw [range_map_refl_eq_top]))
  · obtain ⟨r, hr₂, hr₁⟩ := Set.exists_of_ssubset (LowerSet.coe_ssubset_coe.mpr hC)
    have hrt : r ≤ t := le_of_not_gt fun hgt ↦ ht (C₂.lower hgt.le hr₂)
    exact iInf₂_le_of_le r ⟨hr₁, hrt⟩ (le_iSup₂ (f := fun s (hs : s ∈ C₂ ∧ s ≤ t) ↦
      LinearMap.range (V.map (homOfLE hs.2)).hom) r ⟨hr₂, hrt⟩)

/-- Chain inclusion for kernel cuts: `D₁ < D₂` implies `kerAbovePlus V D₁ t ≤ kerAboveMinus V D₂ t`.
-/
theorem kerAbovePlus_le_kerAboveMinus_of_lt {D₁ D₂ : LowerSet R} (hD : D₁ < D₂) (t : R) :
    kerAbovePlus V D₁ t ≤ kerAboveMinus V D₂ t := by
  by_cases ht : t ∈ D₁
  · obtain ⟨r, hr₂, hr₁⟩ := Set.exists_of_ssubset (LowerSet.coe_ssubset_coe.mpr hD)
    have htr : t ≤ r := le_of_not_gt fun hlt ↦ hr₁ (D₁.lower hlt.le ht)
    exact iInf₂_le_of_le r ⟨hr₁, htr⟩ (le_iSup₂ (f := fun u (hu : u ∈ D₂ ∧ t ≤ u) ↦
      LinearMap.ker (V.map (homOfLE hu.2)).hom) r ⟨hr₂, htr⟩)
  · refine le_trans (iInf₂_le (f := fun u (hu : u ∉ D₁ ∧ t ≤ u) ↦
      LinearMap.ker (V.map (homOfLE hu.2)).hom) t ⟨ht, le_rfl⟩) ?_
    rw [ker_map_refl_eq_bot]; exact bot_le

/-- Monotonicity of `imBelowMinus` in `C`. -/
theorem imBelowMinus_mono {C₁ C₂ : LowerSet R} (hC : C₁ ≤ C₂) (t : R) :
    imBelowMinus V C₁ t ≤ imBelowMinus V C₂ t :=
  iSup₂_le fun s hs ↦ le_iSup₂ (f := fun s (hs : s ∈ C₂ ∧ s ≤ t) ↦
    LinearMap.range (V.map (homOfLE hs.2)).hom) s ⟨hC hs.1, hs.2⟩

/-- Monotonicity of `imBelowPlus` in `C`. -/
theorem imBelowPlus_mono {C₁ C₂ : LowerSet R} (hC : C₁ ≤ C₂) (t : R) :
    imBelowPlus V C₁ t ≤ imBelowPlus V C₂ t :=
  le_iInf₂ fun s hs ↦ iInf₂_le (f := fun s (hs : s ∉ C₁ ∧ s ≤ t) ↦
    LinearMap.range (V.map (homOfLE hs.2)).hom) s ⟨fun hs₁ ↦ hs.1 (hC hs₁), hs.2⟩

/-- Monotonicity of `kerAboveMinus` in `D`. -/
theorem kerAboveMinus_mono {D₁ D₂ : LowerSet R} (hD : D₁ ≤ D₂) (t : R) :
    kerAboveMinus V D₁ t ≤ kerAboveMinus V D₂ t :=
  iSup₂_le fun u hu ↦ le_iSup₂ (f := fun u (hu : u ∈ D₂ ∧ t ≤ u) ↦
    LinearMap.ker (V.map (homOfLE hu.2)).hom) u ⟨hD hu.1, hu.2⟩

/-- Monotonicity of `kerAbovePlus` in `D`. -/
theorem kerAbovePlus_mono {D₁ D₂ : LowerSet R} (hD : D₁ ≤ D₂) (t : R) :
    kerAbovePlus V D₁ t ≤ kerAbovePlus V D₂ t :=
  le_iInf₂ fun u hu ↦ iInf₂_le (f := fun u (hu : u ∉ D₁ ∧ t ≤ u) ↦
    LinearMap.ker (V.map (homOfLE hu.2)).hom) u ⟨fun hu₁ ↦ hu.1 (hD hu₁), hu.2⟩

@[simp] lemma imBelowMinus_bot (t : R) : imBelowMinus V ⊥ t = ⊥ := by simp [imBelowMinus_def]

@[simp] lemma imBelowPlus_Iio (t : R) : imBelowPlus V (LowerSet.Iio t) t = ⊤ := by
  refine eq_top_iff.mpr (le_iInf₂ fun s hs ↦ ?_)
  obtain rfl : s = t := le_antisymm hs.2 (le_of_not_gt (by simpa using hs.1))
  rw [range_map_refl_eq_top]

@[simp] lemma kerAbovePlus_top (t : R) : kerAbovePlus V ⊤ t = ⊤ := by simp [kerAbovePlus_def]

@[simp] lemma kerAboveMinus_Iic (t : R) : kerAboveMinus V (LowerSet.Iic t) t = ⊥ := by
  refine eq_bot_iff.mpr (iSup₂_le fun u hu ↦ ?_)
  obtain rfl : u = t := le_antisymm (by simpa using hu.1) hu.2; rw [ker_map_refl_eq_bot]

/-- Upper subquotient numerator `imBelowPlus V C t ⊓ kerAbovePlus V D t`. -/
noncomputable def cutNum (C D : LowerSet R) (t : R) : Submodule k (V.obj t) :=
  imBelowPlus V C t ⊓ kerAbovePlus V D t

/-- Lower subquotient denominator
`(imBelowMinus V C t ⊓ kerAbovePlus V D t) ⊔ (imBelowPlus V C t ⊓ kerAboveMinus V D t)`. -/
noncomputable def cutDen (C D : LowerSet R) (t : R) : Submodule k (V.obj t) :=
  (imBelowMinus V C t ⊓ kerAbovePlus V D t) ⊔ (imBelowPlus V C t ⊓ kerAboveMinus V D t)

/-- Definitional unfolding of `cutNum`. -/
lemma cutNum_def (C D : LowerSet R) (t : R) :
    cutNum V C D t = imBelowPlus V C t ⊓ kerAbovePlus V D t := rfl

/-- Definitional unfolding of `cutDen`. -/
lemma cutDen_def (C D : LowerSet R) (t : R) : cutDen V C D t =
    (imBelowMinus V C t ⊓ kerAbovePlus V D t) ⊔ (imBelowPlus V C t ⊓ kerAboveMinus V D t) := rfl

/-- The denominator submodule `cutDen` is contained in the numerator `cutNum`. -/
theorem cutDen_le_cutNum (C D : LowerSet R) (t : R) : cutDen V C D t ≤ cutNum V C D t :=
  sup_le (inf_le_inf_right _ (imBelowMinus_le_imBelowPlus V C t))
    (inf_le_inf_left _ (kerAboveMinus_le_kerAbovePlus V D t))

/-- The canonical Crawley–Boevey cut subquotient at `t` associated with cuts `C, D : LowerSet R`. -/
abbrev cutSubquotient (C D : LowerSet R) (t : R) : Type _ :=
  ↥(cutNum V C D t) ⧸ (cutDen V C D t).comap (cutNum V C D t).subtype

end RingSubspaces

section CutInvariance
variable [Field k] (V : Diagram R (ModuleCat.{u} k))

/-- Pushing `imBelowMinus V C s` forward along `V(s ≤ t)` gives `imBelowMinus V C t` for `s ∉ C`.
-/
theorem map_imBelowMinus_eq {C : LowerSet R} {s t : R} (hs : s ∉ C) (hst : s ≤ t) :
    (imBelowMinus V C s).map (V.map (homOfLE hst)).hom = imBelowMinus V C t := by
  refine le_antisymm ?_ (iSup₂_le fun r hr ↦ ?_)
  · rw [imBelowMinus_def, Submodule.map_iSup]; refine iSup_le fun r ↦ ?_; rw [Submodule.map_iSup]
    refine iSup_le fun hr ↦ ?_; rw [← LinearMap.range_comp, ← map_homOfLE_comp V hr.2 hst]
    exact le_iSup₂ (f := fun r (hr : r ∈ C ∧ r ≤ t) ↦
      LinearMap.range (V.map (homOfLE hr.2)).hom) r ⟨hr.1, hr.2.trans hst⟩
  · have hrs : r ≤ s := le_of_not_gt fun hgt ↦ hs (C.lower hgt.le hr.1)
    rw [map_homOfLE_comp V hrs hst, LinearMap.range_comp]
    exact Submodule.map_mono (le_iSup₂ (f := fun r (hr : r ∈ C ∧ r ≤ s) ↦
      LinearMap.range (V.map (homOfLE hr.2)).hom) r ⟨hr.1, hrs⟩)

/-- Pushing `imBelowPlus V C s` forward along `V(s ≤ t)` recovers `imBelowPlus V C t` for `s ∉ C`.
-/
theorem map_imBelowPlus_eq [IsPointwiseFiniteDimensional V] {C : LowerSet R} {s t : R}
    (hs : s ∉ C) (hst : s ≤ t) :
    (imBelowPlus V C s).map (V.map (homOfLE hst)).hom = imBelowPlus V C t := by
  let S : Set R := {r : R | r ∉ C ∧ r ≤ s}
  let rk : S → ℕ := fun r ↦ Module.finrank k (LinearMap.range (V.map (homOfLE r.2.2)).hom)
  obtain ⟨⟨r₀, hr₀⟩, -, hr₀_eq⟩ := Nat.sInf_mem (show (rk '' Set.univ).Nonempty from
    ⟨rk ⟨s, hs, le_rfl⟩, ⟨s, hs, le_rfl⟩, Set.mem_univ _, rfl⟩)
  have hr₀_min : ∀ r : S, LinearMap.range (V.map (homOfLE hr₀.2)).hom ≤
      LinearMap.range (V.map (homOfLE r.2.2)).hom := fun ⟨r, hr⟩ ↦
    (le_total r₀ r).elim (fun h ↦ range_map_mono V h hr.2) fun h ↦
      (Submodule.eq_of_le_of_finrank_le (range_map_mono V h hr₀.2)
        (le_of_eq_of_le hr₀_eq (Nat.sInf_le ⟨⟨r, hr⟩, Set.mem_univ _, rfl⟩))).ge
  have him_s : imBelowPlus V C s = LinearMap.range (V.map (homOfLE hr₀.2)).hom :=
    le_antisymm (iInf₂_le (f := fun r (hr : r ∉ C ∧ r ≤ s) ↦
      LinearMap.range (V.map (homOfLE hr.2)).hom) r₀ hr₀) (le_iInf₂ fun r hr ↦ hr₀_min ⟨r, hr⟩)
  have him_t : imBelowPlus V C t = LinearMap.range (V.map (homOfLE (hr₀.2.trans hst))).hom := by
    refine le_antisymm (iInf₂_le (f := fun r (hr : r ∉ C ∧ r ≤ t) ↦
      LinearMap.range (V.map (homOfLE hr.2)).hom) r₀ ⟨hr₀.1, hr₀.2.trans hst⟩)
      (le_iInf₂ fun r hr ↦ ?_)
    rcases le_total r s with hrs | hsr
    · rw [map_homOfLE_comp V hr₀.2 hst, map_homOfLE_comp V hrs hst, LinearMap.range_comp,
        LinearMap.range_comp]; exact Submodule.map_mono (hr₀_min ⟨r, hr.1, hrs⟩)
    · exact range_map_mono V (hr₀.2.trans hsr) hr.2
  rw [him_s, him_t, map_homOfLE_comp V hr₀.2 hst, LinearMap.range_comp]

/-- Pulling `kerAboveMinus V D t` back along `V(s ≤ t)` recovers `kerAboveMinus V D s` for `t ∈ D`.
-/
theorem comap_kerAboveMinus_eq {D : LowerSet R} {s t : R} (ht : t ∈ D) (hst : s ≤ t) :
    (kerAboveMinus V D t).comap (V.map (homOfLE hst)).hom = kerAboveMinus V D s := by
  refine le_antisymm ?_ (iSup₂_le fun u hu ↦ ?_)
  · intro x hx
    have hdir : Directed (· ≤ ·) fun u : {u : R // u ∈ D ∧ t ≤ u} ↦
        LinearMap.ker (V.map (homOfLE u.2.2)).hom := fun ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩ ↦
      (le_total u₁ u₂).elim (fun h ↦ ⟨⟨u₂, hu₂⟩, ker_map_mono V hu₁.2 h, le_rfl⟩)
        (fun h ↦ ⟨⟨u₁, hu₁⟩, le_rfl, ker_map_mono V hu₂.2 h⟩)
    have hne : Nonempty {u : R // u ∈ D ∧ t ≤ u} := ⟨⟨t, ht, le_rfl⟩⟩
    obtain ⟨⟨u, hu⟩, hxu⟩ := (Submodule.mem_iSup_of_directed _ hdir).mp
      (by simpa only [kerAboveMinus_def, iSup_subtype'] using Submodule.mem_comap.mp hx)
    refine le_iSup₂ (f := fun u (hu : u ∈ D ∧ s ≤ u) ↦
      LinearMap.ker (V.map (homOfLE hu.2)).hom) u ⟨hu.1, hst.trans hu.2⟩ ?_
    rw [LinearMap.mem_ker, map_homOfLE_comp V hst hu.2, LinearMap.comp_apply]
    exact LinearMap.mem_ker.mp hxu
  · rcases le_total u t with hut | htu
    · intro x hx; rw [Submodule.mem_comap, map_homOfLE_comp V hu.2 hut, LinearMap.comp_apply,
        LinearMap.mem_ker.mp hx, map_zero]; exact zero_mem _
    · intro x hx; refine Submodule.mem_comap.mpr (le_iSup₂ (f := fun u (hu : u ∈ D ∧ t ≤ u) ↦
        LinearMap.ker (V.map (homOfLE hu.2)).hom) u ⟨hu.1, htu⟩ ?_)
      rw [LinearMap.mem_ker, ← LinearMap.comp_apply, ← map_homOfLE_comp V hst htu]
      exact LinearMap.mem_ker.mp hx

/-- Pulling `kerAbovePlus V D t` back along `V(s ≤ t)` recovers `kerAbovePlus V D s` for `t ∈ D`.
-/
theorem comap_kerAbovePlus_eq {D : LowerSet R} {s t : R} (ht : t ∈ D) (hst : s ≤ t) :
    (kerAbovePlus V D t).comap (V.map (homOfLE hst)).hom = kerAbovePlus V D s := by
  have hsub : ∀ u ∉ D, t ≤ u ∧ s ≤ u := fun u hu ↦
    have htu : t ≤ u := le_of_not_gt fun hgt ↦ hu (D.lower hgt.le ht); ⟨htu, hst.trans htu⟩
  rw [kerAbovePlus_def, kerAbovePlus_def]; simp_rw [Submodule.comap_iInf]
  refine le_antisymm (le_iInf₂ fun u hu ↦ ?_) (le_iInf₂ fun u hu ↦ ?_)
  · refine iInf_le_of_le u (iInf_le_of_le ⟨hu.1, (hsub u hu.1).1⟩ fun x hx ↦ ?_)
    rw [LinearMap.mem_ker, map_homOfLE_comp V hst (hsub u hu.1).1, LinearMap.comp_apply]
    exact LinearMap.mem_ker.mp (Submodule.mem_comap.mp hx)
  · refine iInf₂_le_of_le (f := fun u (hu : u ∉ D ∧ s ≤ u) ↦
      LinearMap.ker (V.map (homOfLE hu.2)).hom) u ⟨hu.1, (hsub u hu.1).2⟩ fun x hx ↦ ?_
    rw [Submodule.mem_comap, LinearMap.mem_ker, ← LinearMap.comp_apply,
      ← map_homOfLE_comp V hst hu.2]; exact LinearMap.mem_ker.mp hx

/-- On `(Cᶜ : Set R) ∩ D`, `V(s ≤ t)` maps `cutNum V C D s` surjectively onto `cutNum V C D t`.
-/
theorem map_cutNum_eq [IsPointwiseFiniteDimensional V] {C D : LowerSet R} {s t : R}
    (hs : s ∈ (Cᶜ : Set R) ∩ D) (ht : t ∈ (Cᶜ : Set R) ∩ D) (hst : s ≤ t) :
    (cutNum V C D s).map (V.map (homOfLE hst)).hom = cutNum V C D t := by
  rw [cutNum_def, cutNum_def, ← comap_kerAbovePlus_eq V ht.2 hst]
  refine le_antisymm (le_trans (Submodule.map_inf_le _) (inf_le_inf
      (map_imBelowPlus_eq V hs.1 hst).le (Submodule.map_comap_le _ _))) fun y ⟨hy1, hy2⟩ ↦ ?_
  have hy1' : y ∈ (imBelowPlus V C s).map (V.map (homOfLE hst)).hom := by
    rw [map_imBelowPlus_eq V hs.1 hst]; exact hy1
  obtain ⟨x, hx1, rfl⟩ := Submodule.mem_map.mp hy1'; exact ⟨x, ⟨hx1, hy2⟩, rfl⟩

/-- For `x ∈ cutNum V C D s`, `(V.map (homOfLE hst)).hom x ∈ cutDen V C D t ↔ x ∈ cutDen V C D s`.
-/
theorem mem_cutDen_iff_map_mem [IsPointwiseFiniteDimensional V] {C D : LowerSet R} {s t : R}
    (hs : s ∈ (Cᶜ : Set R) ∩ D) (ht : t ∈ (Cᶜ : Set R) ∩ D) (hst : s ≤ t)
    {x : V.obj s} (hx : x ∈ cutNum V C D s) :
    (V.map (homOfLE hst)).hom x ∈ cutDen V C D t ↔ x ∈ cutDen V C D s := by
  let f := (V.map (homOfLE hst)).hom; refine ⟨fun hfx ↦ ?_, fun hxs ↦ ?_⟩
  · obtain ⟨y₁, hy₁, y₂, hy₂, hsum⟩ := Submodule.mem_sup.mp (cutDen_def V C D t ▸ hfx)
    obtain ⟨x₁, hx₁_im, hx₁_eq⟩ := Submodule.mem_map.mp
      ((map_imBelowMinus_eq V hs.1 hst).symm ▸ hy₁.1 : y₁ ∈ (imBelowMinus V C s).map f)
    have hx₁_den : x₁ ∈ cutDen V C D s := Submodule.mem_sup_left ⟨hx₁_im, by
      rw [← comap_kerAbovePlus_eq V ht.2 hst]; exact Submodule.mem_comap.mpr (hx₁_eq ▸ hy₁.2)⟩
    have hdiff_ker : x - x₁ ∈ kerAboveMinus V D s := by
      rw [← comap_kerAboveMinus_eq V ht.2 hst, Submodule.mem_comap, map_sub, hx₁_eq,
        show f x - y₁ = y₂ by rw [← hsum]; abel]; exact hy₂.2
    simpa using (cutDen V C D s).add_mem (Submodule.mem_sup_right
      ⟨((cutNum V C D s).sub_mem hx (cutDen_le_cutNum V C D s hx₁_den)).1, hdiff_ker⟩) hx₁_den
  · have hmap_sub : (cutDen V C D s).map f ≤ cutDen V C D t := by
      rw [cutDen_def, Submodule.map_sup, cutDen_def]
      exact sup_le (le_sup_of_le_left (le_trans (Submodule.map_inf_le _) (inf_le_inf
          (map_imBelowMinus_eq V hs.1 hst).le
          (Submodule.map_le_iff_le_comap.mpr (comap_kerAbovePlus_eq V ht.2 hst).ge))))
        (le_sup_of_le_right (le_trans (Submodule.map_inf_le _) (inf_le_inf
          (map_imBelowPlus_eq V hs.1 hst).le
          (Submodule.map_le_iff_le_comap.mpr (comap_kerAboveMinus_eq V ht.2 hst).ge))))
    exact hmap_sub (Submodule.mem_map_of_mem hxs)

/-- For `s ≤ t` in `(Cᶜ : Set R) ∩ D` on a pointwise finite-dimensional module, `V(s ≤ t)`
induces a canonical `k`-linear isomorphism `cutSubquotient V C D s ≃ₗ[k] cutSubquotient V C D t`.
-/
noncomputable def cutSubquotientEquiv [IsPointwiseFiniteDimensional V] {C D : LowerSet R}
    {s t : R} (hs : s ∈ (Cᶜ : Set R) ∩ D) (ht : t ∈ (Cᶜ : Set R) ∩ D) (hst : s ≤ t) :
    cutSubquotient V C D s ≃ₗ[k] cutSubquotient V C D t :=
  let f : V.obj s →ₗ[k] V.obj t := (V.map (homOfLE hst)).hom
  let fNum : cutNum V C D s →ₗ[k] cutNum V C D t :=
    (f.comp (cutNum V C D s).subtype).codRestrict (cutNum V C D t) fun ⟨_, hx⟩ ↦
      (map_cutNum_eq V hs ht hst) ▸ Submodule.mem_map_of_mem hx
  let ψ : cutNum V C D s →ₗ[k] cutSubquotient V C D t :=
    ((cutDen V C D t).comap (cutNum V C D t).subtype).mkQ.comp fNum
  have hsurj : Function.Surjective ψ := fun q ↦ by
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    have hy : y.1 ∈ (cutNum V C D s).map f := by rw [map_cutNum_eq V hs ht hst]; exact y.2
    obtain ⟨x, hx, hfx⟩ := Submodule.mem_map.mp hy
    exact ⟨⟨x, hx⟩, congrArg Submodule.Quotient.mk (Subtype.ext hfx)⟩
  have hker : LinearMap.ker ψ = (cutDen V C D s).comap (cutNum V C D s).subtype := by
    ext ⟨x, hx⟩; simp only [ψ, LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.coe_subtype,
      LinearMap.codRestrict_apply, fNum]; exact mem_cutDen_iff_map_mem V hs ht hst hx
  (Submodule.quotEquivOfEq _ _ hker).symm.trans (ψ.quotKerEquivOfSurjective hsurj)

/-- Evaluation of `cutSubquotientEquiv` on a quotient class. -/
@[simp]
lemma cutSubquotientEquiv_mk [IsPointwiseFiniteDimensional V] {C D : LowerSet R}
    {s t : R} (hs : s ∈ (Cᶜ : Set R) ∩ D) (ht : t ∈ (Cᶜ : Set R) ∩ D) (hst : s ≤ t)
    (x : cutNum V C D s) : cutSubquotientEquiv V hs ht hst (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk ⟨(V.map (homOfLE hst)).hom x.1,
        (map_cutNum_eq V hs ht hst) ▸ Submodule.mem_map_of_mem x.2⟩ := by
  dsimp [cutSubquotientEquiv]; exact LinearMap.quotKerEquivOfSurjective_apply_mk _ _ _

/-- Any strict inclusion of lower sets `C < D` yields a nonempty interval `(Cᶜ : Set R) ∩ D`. -/
lemma exists_mem_compl_inter_of_lt {C D : LowerSet R} (hCD : C < D) :
    ((Cᶜ : Set R) ∩ D).Nonempty := by
  obtain ⟨t, htD, htC⟩ := Set.exists_of_ssubset (LowerSet.coe_ssubset_coe.mpr hCD)
  exact ⟨t, htC, htD⟩

/-- Canonical multiplicity of cuts `C, D : LowerSet R` in `V` when `C < D`, and `0` otherwise. -/
noncomputable def cutMultiplicity (C D : LowerSet R) : ℕ := by
  classical exact if h : C < D then
    Module.finrank k (cutSubquotient V C D (exists_mem_compl_inter_of_lt h).choose) else 0

/-- Definitional unfolding of `cutMultiplicity`. -/
lemma cutMultiplicity_def (C D : LowerSet R) : cutMultiplicity V C D =
    if h : C < D then
      Module.finrank k (cutSubquotient V C D (exists_mem_compl_inter_of_lt h).choose) else 0 := by
  classical change (if h : C < D then _ else 0) = _; congr!

/-- On a pointwise finite-dimensional module, `cutMultiplicity V C D` equals the subquotient
dimension at any `t ∈ (Cᶜ : Set R) ∩ D`. -/
theorem cutMultiplicity_eq_finrank [IsPointwiseFiniteDimensional V] {C D : LowerSet R}
    (hCD : C < D) {t : R} (ht : t ∈ (Cᶜ : Set R) ∩ D) :
    cutMultiplicity V C D = Module.finrank k (cutSubquotient V C D t) := by
  rw [cutMultiplicity_def, dite_eq_left hCD]
  set t₀ := (exists_mem_compl_inter_of_lt hCD).choose
  have ht₀ : t₀ ∈ (Cᶜ : Set R) ∩ D := (exists_mem_compl_inter_of_lt hCD).choose_spec
  exact (le_total t₀ t).elim (fun h ↦ (cutSubquotientEquiv V ht₀ ht h).finrank_eq)
    fun h ↦ (cutSubquotientEquiv V ht ht₀ h).symm.finrank_eq

/-- Lower cut `{x : R | ∀ y ∈ J, x < y}` associated with an interval `J : Set R`. -/
def intervalLowerCut (J : Set R) : LowerSet R where
  carrier := {x : R | ∀ y ∈ J, x < y}; lower' _ _ hle hx y hy := lt_of_le_of_lt hle (hx y hy)

/-- Upper cut `{x : R | ∃ y ∈ J, x ≤ y}` associated with an interval `J : Set R`. -/
def intervalUpperCut (J : Set R) : LowerSet R where
  carrier := {x : R | ∃ y ∈ J, x ≤ y}; lower' _ _ hle := fun ⟨y, hy, hxy⟩ ↦ ⟨y, hy, hle.trans hxy⟩

@[simp] lemma mem_intervalLowerCut_iff {J : Set R} {x : R} :
    x ∈ intervalLowerCut J ↔ ∀ y ∈ J, x < y := Iff.rfl

@[simp] lemma mem_intervalUpperCut_iff {J : Set R} {x : R} :
    x ∈ intervalUpperCut J ↔ ∃ y ∈ J, x ≤ y := Iff.rfl

/-- For any nonempty subset `J : Set R`, `intervalLowerCut J < intervalUpperCut J`. -/
theorem intervalLowerCut_lt_intervalUpperCut {J : Set R} (hJ : J.Nonempty) :
    intervalLowerCut J < intervalUpperCut J := by
  obtain ⟨y₀, hy₀⟩ := hJ
  refine lt_of_le_of_ne (fun _ hx ↦ mem_intervalUpperCut_iff.mpr ⟨y₀, hy₀, (hx y₀ hy₀).le⟩)
    fun heq ↦ ?_
  have hmem : y₀ ∈ intervalUpperCut J := mem_intervalUpperCut_iff.mpr ⟨y₀, hy₀, le_rfl⟩
  rw [← heq] at hmem; exact (hmem y₀ hy₀).false

/-- For a nonempty order-convex subset `J`, `(intervalLowerCut J)ᶜ ∩ intervalUpperCut J = J`. -/
@[simp]
theorem compl_intervalLowerCut_inter_intervalUpperCut {J : Set R} (_hJ : J.Nonempty)
    (hord : J.OrdConnected) : ((intervalLowerCut J : Set R)ᶜ ∩ intervalUpperCut J) = J := by
  ext x; simp only [Set.mem_inter_iff, Set.mem_compl_iff, SetLike.mem_coe,
    mem_intervalLowerCut_iff, mem_intervalUpperCut_iff, not_forall, not_lt]
  exact ⟨fun ⟨⟨y₁, hy₁, hy₁x⟩, ⟨y₂, hy₂, hxy₂⟩⟩ ↦ hord.out hy₁ hy₂ ⟨hy₁x, hxy₂⟩,
    fun hx ↦ ⟨⟨x, hx, le_rfl⟩, ⟨x, hx, le_rfl⟩⟩⟩

/-- Uniqueness of the cut representation: `C < D` and `(Cᶜ) ∩ D = J` determine `C, D`. -/
theorem eq_intervalLowerCut_and_intervalUpperCut_of_compl_inter_eq {C D : LowerSet R} (hCD : C < D)
    {J : Set R} (hJ : ((Cᶜ : Set R) ∩ D) = J) :
    C = intervalLowerCut J ∧ D = intervalUpperCut J := by
  obtain ⟨y₀, hy₀⟩ := exists_mem_compl_inter_of_lt hCD; have hy₀J : y₀ ∈ J := hJ ▸ hy₀
  have hC : C = intervalLowerCut J := by
    ext x; simp only [SetLike.mem_coe, mem_intervalLowerCut_iff]
    refine ⟨fun hx y hy ↦ lt_of_not_ge fun hle ↦ (hJ ▸ hy).1 (C.lower hle hx), fun hx ↦ ?_⟩
    by_contra hxC; exact (hx x (hJ ▸ ⟨hxC, D.lower (hx y₀ hy₀J).le hy₀.2⟩)).false
  have hD : D = intervalUpperCut J := by
    ext x; simp only [SetLike.mem_coe, mem_intervalUpperCut_iff]
    refine ⟨fun hx ↦ ?_, fun ⟨y, hy, hxy⟩ ↦ D.lower hxy (hJ ▸ hy).2⟩
    by_cases hxC : x ∈ C
    · rw [hC] at hxC; exact ⟨y₀, hy₀J, (mem_intervalLowerCut_iff.mp hxC y₀ hy₀J).le⟩
    · exact ⟨x, hJ ▸ ⟨hxC, hx⟩, le_rfl⟩
  exact ⟨hC, hD⟩

/-- The canonical multiplicity of an interval `J : Set R` in a persistence module `V`. -/
noncomputable def intervalMultiplicity (J : Set R) : ℕ :=
  cutMultiplicity V (intervalLowerCut J) (intervalUpperCut J)

/-- Definitional unfolding of `intervalMultiplicity`. -/
lemma intervalMultiplicity_def (J : Set R) :
    intervalMultiplicity V J = cutMultiplicity V (intervalLowerCut J) (intervalUpperCut J) := rfl

/-- For nonempty order-convex `J` and `t ∈ J`, `intervalMultiplicity V J` is the subquotient
dimension at `t`. -/
theorem intervalMultiplicity_eq_finrank [IsPointwiseFiniteDimensional V] {J : Set R}
    (hne : J.Nonempty) (hord : J.OrdConnected) {t : R} (ht : t ∈ J) :
    intervalMultiplicity V J =
      Module.finrank k (cutSubquotient V (intervalLowerCut J) (intervalUpperCut J) t) :=
  cutMultiplicity_eq_finrank V (intervalLowerCut_lt_intervalUpperCut hne)
    ((compl_intervalLowerCut_inter_intervalUpperCut hne hord).symm ▸ ht)

end CutInvariance
end FunctorialSubspaces
end CategoryTheory.Preorder
