module

public import PaperLib.Topology.Sheaves.SoftSheaf.Acyclicity
public import PaperLib.Topology.Sheaves.SoftSheaf.Basic
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.ContinuousMap.Algebra

import Mathlib.Topology.EMetricSpace.Paracompact
import Mathlib.Topology.PartitionOfUnity
import Mathlib.Topology.TietzeExtension

/-!
# Fine Sheaves, Partitions of Unity, and Continuous Real-Valued Function Modules

This module develops fine sheaves admitting sheaf partitions of unity (`TopCat.Sheaf.IsFine`),
their softness and cohomological acyclicity on paracompact Hausdorff spaces, and the sheaves of
continuous real-valued functions (`TopCat.continuousRealCommRingSheaf`,
`TopCat.continuousRealRingSheaf`, `TopCat.continuousRealAbSheaf`) and their module sheaves.

An abelian sheaf `F` on a topological space `X` is fine (`F.IsFine`) when every locally finite open
cover `{U_a}` of `X` admits sheaf endomorphisms `{χ_a : F ⟶ F}` whose section supports lie in
closed subsets `K_a ⊆ U_a` and which are locally finitely supported and sum to the identity on the
open subsets of an open neighborhood of each point. Every fine sheaf is neighborhood-soft on
arbitrary topological spaces (`TopCat.Sheaf.IsFine.isNhdsSoft`), hence soft and acyclic on
paracompact Hausdorff spaces (`TopCat.Sheaf.IsFine.isSoft`,
`TauCeti.Topology.subsingleton_H_succ_of_isFine`).

Using normality, Tietze's extension theorem, and continuous partitions of unity:
- On any normal space `X`, `continuousRealAbSheaf X` is neighborhood-soft
  (`TopCat.isNhdsSoft_continuousRealAbSheaf`).
- On any paracompact Hausdorff space `X`, the underlying abelian sheaf of every sheaf of modules
  over `continuousRealRingSheaf X` is fine and soft (`SheafOfModules.isFine_toSheaf_continuousReal`,
  `SheafOfModules.isSoft_toSheaf_continuousReal`); in particular `continuousRealAbSheaf X` is fine
  and soft (`TopCat.isFine_continuousRealAbSheaf`, `TopCat.isSoft_continuousRealAbSheaf`).
- On `ℝ`, `continuousRealAbSheaf (TopCat.of ℝ)` is fine and soft yet not flasque
  (`TopCat.not_isFlasque_continuousRealAbSheaf_real`), strictly separating fine and soft sheaves
  from flasque sheaves (`TopCat.exists_nontrivial_isFine_and_isSoft_and_not_isFlasque`), while
  `locallyConstantAbSheaf (TopCat.of ℝ) ℤ` is not fine
  (`TopCat.not_isFine_locallyConstant_real_int`).

## Main declarations

- `TopCat.Sheaf.IsFine`, `TopCat.Sheaf.isFine_iff`, `TopCat.Sheaf.IsFine.of_iso`,
  `TopCat.Sheaf.IsFine.isNhdsSoft`, `TopCat.Sheaf.IsFine.isSoft`: fine sheaves (sheaf partitions of
  unity) and the implications fine `⇒` neighborhood-soft and fine `⇒` soft.
- `TopCat.continuousRealCommRingSheaf`, `TopCat.continuousRealRingSheaf`,
  `TopCat.continuousRealAbSheaf`, `TopCat.isNhdsSoft_continuousRealAbSheaf`,
  `TopCat.isFine_continuousRealAbSheaf`, `TopCat.isSoft_continuousRealAbSheaf`,
  `TopCat.not_isFlasque_continuousRealAbSheaf_real`,
  `TopCat.exists_nontrivial_isFine_and_isSoft_and_not_isFlasque`: sheaves of continuous real-valued
  functions, Tietze softness, partition-of-unity fineness, and non-flasqueness on `ℝ`.
- `SheafOfModules.globalSectionSMulEnd`, `SheafOfModules.isFine_toSheaf_continuousReal`,
  `SheafOfModules.isSoft_toSheaf_continuousReal`: scalar-multiplication endomorphisms and fineness
  and softness of `C⁰_X`-module sheaves on paracompact Hausdorff spaces.
- `TauCeti.Topology.subsingleton_H_succ_of_isFine`: vanishing of positive-degree sheaf cohomology
  `Hⁿ⁺¹(X, F) = 0` for fine abelian sheaves on paracompact Hausdorff spaces.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace Topology

universe u

/-! ### Fine sheaves and the implication fine `⇒` soft -/

namespace TopCat.Sheaf

section IsFine

variable {X : TopCat.{u}}

private theorem hom_naturality_apply {F G : X.Sheaf AddCommGrpCat.{u}}
    (φ : F ⟶ G) {U V : Opens X} (i : V ⟶ U) (s : F.presheaf.obj (op U)) :
    φ.hom.app (op V) (F.presheaf.map i.op s) =
      G.presheaf.map i.op (φ.hom.app (op U) s) :=
  ConcreteCategory.congr_hom (φ.hom.naturality i.op) s

/-- A sheaf of abelian groups `F : X.Sheaf AddCommGrpCat.{u}` is *fine* (or *admits sheaf
partitions of unity*) if for every locally finite open cover `{U_a}_{a : α}` of `X`, there exists a
family of sheaf endomorphisms `{χ_a : F ⟶ F}_{a : α}` such that:
1. for each `a : α`, there is a closed subset `K_a ⊆ U_a` containing
   `F.presheaf.sectionSupport W ((χ_a).hom.app (op W) s)` for all opens `W` and `s ∈ F(W)`;
2. every point `x : X` has an open neighborhood `V ∋ x` and a finite set `A₀ : Finset α` such that
   on every open subset `O ≤ V`, `(χ_a).hom.app (op O) = 0` outside `A₀` and
   `∑ a ∈ A₀, (χ_a).hom.app (op O) = 𝟙 (F(O))`. -/
class IsFine (F : X.Sheaf AddCommGrpCat.{u}) : Prop where
  /-- Existence of a sheaf partition of unity subordinate to any locally finite open cover. -/
  exists_partition :
    ∀ {α : Type u} (U : α → Opens X),
      iSup U = ⊤ → LocallyFinite (fun a ↦ (U a : Set X)) →
      ∃ χ : α → (F ⟶ F),
        (∀ a : α, ∃ K : Closeds X, (K : Set X) ⊆ (U a : Set X) ∧
          ∀ (W : Opens X) (s : F.presheaf.obj (op W)),
            F.presheaf.sectionSupport W ((χ a).hom.app (op W) s) ⊆ (K : Set X)) ∧
        (∀ x : X, ∃ (V : Opens X), x ∈ V ∧ ∃ A₀ : Finset α,
          ∀ ⦃O : Opens X⦄, O ≤ V →
            (∀ a, a ∉ A₀ → (χ a).hom.app (op O) = 0) ∧
            ∑ a ∈ A₀, (χ a).hom.app (op O) = 𝟙 (F.presheaf.obj (op O)))

/-- Characterization of `TopCat.Sheaf.IsFine` by existence of a locally finite sheaf partition of
unity subordinate to every locally finite open cover. -/
@[grind =]
theorem isFine_iff (F : X.Sheaf AddCommGrpCat.{u}) :
    F.IsFine ↔
      ∀ {α : Type u} (U : α → Opens X),
        iSup U = ⊤ → LocallyFinite (fun a ↦ (U a : Set X)) →
        ∃ χ : α → (F ⟶ F),
          (∀ a : α, ∃ K : Closeds X, (K : Set X) ⊆ (U a : Set X) ∧
            ∀ (W : Opens X) (s : F.presheaf.obj (op W)),
              F.presheaf.sectionSupport W ((χ a).hom.app (op W) s) ⊆ (K : Set X)) ∧
          (∀ x : X, ∃ (V : Opens X), x ∈ V ∧ ∃ A₀ : Finset α,
            ∀ ⦃O : Opens X⦄, O ≤ V →
              (∀ a, a ∉ A₀ → (χ a).hom.app (op O) = 0) ∧
              ∑ a ∈ A₀, (χ a).hom.app (op O) = 𝟙 (F.presheaf.obj (op O))) :=
  ⟨fun h ↦ h.exists_partition, fun h ↦ ⟨h⟩⟩

/-- Fineness transfers across isomorphisms of abelian sheaves `F ≅ G`. -/
theorem IsFine.of_iso {F G : X.Sheaf AddCommGrpCat.{u}} [hF : F.IsFine] (e : F ≅ G) : G.IsFine := by
  refine ⟨fun {α} U hcov hlf ↦ ?_⟩
  obtain ⟨χ, hsupp, hsum⟩ := hF.exists_partition U hcov hlf
  refine ⟨fun a ↦ e.inv ≫ χ a ≫ e.hom, fun a ↦ ?_, fun x ↦ ?_⟩
  · obtain ⟨K, hKU, hK⟩ := hsupp a
    refine ⟨K, hKU, fun W s ↦ ?_⟩
    have happ : (e.inv ≫ χ a ≫ e.hom).hom.app (op W) s =
        e.hom.hom.app (op W) ((χ a).hom.app (op W) (e.inv.hom.app (op W) s)) := rfl
    rw [happ]
    exact (TopCat.Presheaf.sectionSupport_app_subset e.hom.hom W _).trans (hK W _)
  · obtain ⟨V, hxV, A₀, hV⟩ := hsum x
    refine ⟨V, hxV, A₀, fun O hOV ↦ ?_⟩
    obtain ⟨hzero, hid⟩ := hV hOV
    refine ⟨fun a ha ↦ ?_, ?_⟩
    · change e.inv.hom.app (op O) ≫ (χ a).hom.app (op O) ≫ e.hom.hom.app (op O) = 0
      rw [hzero a ha, Limits.zero_comp, Limits.comp_zero]
    · have hterm : ∀ a ∈ A₀, (e.inv ≫ χ a ≫ e.hom).hom.app (op O) =
          e.inv.hom.app (op O) ≫ (χ a).hom.app (op O) ≫ e.hom.hom.app (op O) :=
        fun _ _ ↦ rfl
      rw [Finset.sum_congr rfl hterm, ← Preadditive.comp_sum, ← Preadditive.sum_comp,
        hid, Category.id_comp]
      have hinv : e.inv.hom.app (op O) ≫ e.hom.hom.app (op O) =
          (e.inv ≫ e.hom).hom.app (op O) := rfl
      rw [hinv, e.inv_hom_id]
      rfl

/-- Isomorphisms of abelian sheaves preserve `TopCat.Sheaf.IsFine`. -/
theorem isFine_congr {F G : X.Sheaf AddCommGrpCat.{u}} (e : F ≅ G) : F.IsFine ↔ G.IsFine :=
  ⟨fun _ ↦ IsFine.of_iso e, fun _ ↦ IsFine.of_iso e.symm⟩

/-- Every fine sheaf of abelian groups on any topological space is neighborhood-soft. -/
theorem IsFine.isNhdsSoft (F : X.Sheaf AddCommGrpCat.{u}) [hF : F.IsFine] :
    F.IsNhdsSoft := by
  refine ⟨fun S U hSU s ↦ ?_⟩
  let cov : ULift.{u} Bool → Opens X := fun b ↦ cond b.down U S.compl
  have hcov : iSup cov = ⊤ := top_unique fun x _ ↦ by
    by_cases hxS : x ∈ (S : Set X)
    · exact Opens.mem_iSup.mpr ⟨⟨true⟩, hSU hxS⟩
    · exact Opens.mem_iSup.mpr ⟨⟨false⟩, hxS⟩
  have hlf : LocallyFinite (fun b ↦ (cov b : Set X)) := locallyFinite_of_finite _
  obtain ⟨χ, hsupp, hsum⟩ := hF.exists_partition cov hcov hlf
  obtain ⟨K₁, hK₁U, hK₁_supp⟩ := hsupp ⟨true⟩
  obtain ⟨K₂, hK₂S, hK₂_supp⟩ := hsupp ⟨false⟩
  let t : F.presheaf.obj (op ⊤) :=
    F.extendByZeroOfClosedSupport ((χ ⟨true⟩).hom.app (op U) s) K₁ hK₁U (hK₁_supp U s)
  have hchi_sum : χ ⟨true⟩ + χ ⟨false⟩ = 𝟙 F := by
    apply ObjectProperty.hom_ext
    ext ⟨W⟩ w
    refine TopCat.Presheaf.section_ext F W _ _ fun x hxW ↦ ?_
    obtain ⟨V₀, hxV₀, A₀, hV₀⟩ := hsum x
    let V : Opens X := W ⊓ V₀
    have hxV : x ∈ V := ⟨hxW, hxV₀⟩
    obtain ⟨hzero, hid⟩ := hV₀ (inf_le_right : V ≤ V₀)
    have hsum_V : (χ ⟨true⟩).hom.app (op V) + (χ ⟨false⟩).hom.app (op V) =
        𝟙 (F.presheaf.obj (op V)) := by
      have hsub : A₀ ⊆ ({⟨true⟩, ⟨false⟩} : Finset (ULift.{u} Bool)) := by
        intro b _
        rcases b with ⟨_ | _⟩ <;> simp
      have hne : (⟨true⟩ : ULift.{u} Bool) ≠ ⟨false⟩ :=
        fun h ↦ Bool.noConfusion (congrArg ULift.down h)
      have hpair : ∑ b ∈ ({⟨true⟩, ⟨false⟩} : Finset (ULift.{u} Bool)),
          (χ b).hom.app (op V) =
          (χ ⟨true⟩).hom.app (op V) + (χ ⟨false⟩).hom.app (op V) :=
        Finset.sum_pair hne
      have hsub_eq : ∑ a ∈ A₀, (χ a).hom.app (op V) =
          ∑ b ∈ ({⟨true⟩, ⟨false⟩} : Finset (ULift.{u} Bool)), (χ b).hom.app (op V) :=
        Finset.sum_subset hsub (fun b _ hb ↦ hzero b hb)
      exact hpair.symm.trans (hsub_eq.symm.trans hid)
    rw [← F.presheaf.germ_res_apply (homOfLE (inf_le_left : V ≤ W)) x hxV]
    have hnat₁ := hom_naturality_apply (χ ⟨true⟩) (homOfLE (inf_le_left : V ≤ W)) w
    have hnat₂ := hom_naturality_apply (χ ⟨false⟩) (homOfLE (inf_le_left : V ≤ W)) w
    change F.presheaf.germ V x hxV
        (F.presheaf.map (homOfLE inf_le_left).op
          ((χ ⟨true⟩).hom.app (op W) w + (χ ⟨false⟩).hom.app (op W) w)) =
      F.presheaf.germ W x hxW w
    rw [map_add, ← hnat₁, ← hnat₂]
    have heval := ConcreteCategory.congr_hom hsum_V
      (F.presheaf.map (homOfLE (inf_le_left : V ≤ W)).op w)
    have hadd_app : ((χ ⟨true⟩).hom.app (op V) + (χ ⟨false⟩).hom.app (op V))
        (F.presheaf.map (homOfLE inf_le_left).op w) =
        (χ ⟨true⟩).hom.app (op V) (F.presheaf.map (homOfLE inf_le_left).op w) +
          (χ ⟨false⟩).hom.app (op V) (F.presheaf.map (homOfLE inf_le_left).op w) := rfl
    rw [← hadd_app, heval, AddCommGrpCat.id_apply, F.presheaf.germ_res_apply]
  let V : Opens X := U ⊓ K₂.compl
  have hSV : (S : Set X) ⊆ (V : Set X) :=
    fun x hxS ↦ ⟨hSU hxS, fun hxK₂ ↦ hK₂S hxK₂ hxS⟩
  have hVU : V ≤ U := inf_le_left
  refine ⟨V, hSV, hVU, t, ?_⟩
  dsimp only [t]
  rw [F.map_extendByZeroOfClosedSupport_of_le hVU ((χ ⟨true⟩).hom.app (op U) s) K₁ hK₁U
      (hK₁_supp U s),
    ← hom_naturality_apply (χ ⟨true⟩) (homOfLE hVU) s]
  have hchi2_zero : (χ ⟨false⟩).hom.app (op V) (F.presheaf.map (homOfLE hVU).op s) = 0 := by
    rw [← F.sectionSupport_eq_empty_iff V]
    refine Set.subset_empty_iff.mp fun x hx ↦ ?_
    have hxV : x ∈ V := F.presheaf.sectionSupport_subset V _ hx
    exact hxV.2 (hK₂_supp V _ hx)
  have hsum_s := ConcreteCategory.congr_hom
    (congrArg (fun φ ↦ φ.hom.app (op V)) hchi_sum) (F.presheaf.map (homOfLE hVU).op s)
  change (χ ⟨true⟩).hom.app (op V) (F.presheaf.map (homOfLE hVU).op s) +
      (χ ⟨false⟩).hom.app (op V) (F.presheaf.map (homOfLE hVU).op s) =
    F.presheaf.map (homOfLE hVU).op s at hsum_s
  rw [hchi2_zero, add_zero] at hsum_s
  exact hsum_s

/-- On a paracompact Hausdorff space, every fine sheaf of abelian groups is soft. -/
theorem IsFine.isSoft [ParacompactSpace X] [T2Space X]
    (F : X.Sheaf AddCommGrpCat.{u}) [F.IsFine] : F.IsSoft :=
  have := IsFine.isNhdsSoft F
  IsNhdsSoft.isSoft F

end IsFine

end TopCat.Sheaf

/-! ### Continuous real-valued function sheaves, `C⁰_X`-modules, Tietze, and non-flasqueness -/

namespace TopCat

section ContinuousRealSheaf

variable (X : TopCat.{u})

/-- The presheaf of commutative rings `U ↦ C(U, ℝ)` of continuous real-valued functions on `X`. -/
def continuousRealCommRingPresheaf : X.Presheaf CommRingCat.{u} where
  obj U := CommRingCat.of C(U.unop, ℝ)
  map i := CommRingCat.ofHom
    { toFun f := f.comp ⟨Set.inclusion i.unop.le, continuous_inclusion i.unop.le⟩
      map_one' := rfl
      map_mul' _ _ := rfl
      map_zero' := rfl
      map_add' _ _ := rfl }
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl

/-- Definitional expansion of `TopCat.continuousRealCommRingPresheaf` on objects. -/
@[simp]
theorem continuousRealCommRingPresheaf_obj (U : (Opens X)ᵒᵖ) :
    (continuousRealCommRingPresheaf X).obj U = CommRingCat.of C(U.unop, ℝ) := rfl

/-- Restriction of a continuous real-valued function along an open inclusion in
`TopCat.continuousRealCommRingPresheaf`. -/
theorem continuousRealCommRingPresheaf_map_apply {U V : (Opens X)ᵒᵖ} (i : U ⟶ V)
    (f : C(U.unop, ℝ)) :
    (continuousRealCommRingPresheaf X).map i f =
      f.comp ⟨Set.inclusion i.unop.le, continuous_inclusion i.unop.le⟩ := rfl

/-- Continuous real-valued functions satisfy the sheaf condition on every topological space `X`. -/
theorem isSheaf_continuousRealCommRingPresheaf :
    (continuousRealCommRingPresheaf X).IsSheaf := by
  rw [TopCat.Presheaf.isSheaf_iff_isSheaf_comp (CategoryTheory.forget CommRingCat.{u})]
  let e : continuousRealCommRingPresheaf X ⋙ CategoryTheory.forget CommRingCat.{u} ≅
      (TopCat.subsheafToTypes (TopCat.continuousLocal X ℝ)).presheaf :=
    NatIso.ofComponents
      (fun U ↦ Equiv.toIso
        { toFun := fun (f : C(U.unop, ℝ)) ↦ (⟨f, f.continuous⟩ :
            (TopCat.subsheafToTypes (TopCat.continuousLocal X ℝ)).presheaf.obj U)
          invFun := fun g ↦ (⟨g.1, g.2⟩ : C(U.unop, ℝ))
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl })
      (fun _ ↦ rfl)
  exact TopCat.Presheaf.isSheaf_of_iso e.symm (TopCat.subsheafToTypes _).property

/-- The sheaf of commutative rings `C⁰_X` of continuous real-valued functions on `X`. -/
def continuousRealCommRingSheaf : X.Sheaf CommRingCat.{u} :=
  ⟨continuousRealCommRingPresheaf X, isSheaf_continuousRealCommRingPresheaf X⟩

/-- Definitional expansion of `TopCat.continuousRealCommRingSheaf`. -/
theorem continuousRealCommRingSheaf_def :
    continuousRealCommRingSheaf X =
      ⟨continuousRealCommRingPresheaf X, isSheaf_continuousRealCommRingPresheaf X⟩ := rfl

/-- The underlying presheaf of `TopCat.continuousRealCommRingSheaf X` is
`TopCat.continuousRealCommRingPresheaf X`. -/
@[simp]
theorem continuousRealCommRingSheaf_presheaf :
    (continuousRealCommRingSheaf X).presheaf = continuousRealCommRingPresheaf X := rfl

/-- The sheaf of rings `C⁰_X` of continuous real-valued functions on `X`, obtained from
`continuousRealCommRingSheaf X` by forgetting commutativity, suitable as the base ring sheaf of
`SheafOfModules`. -/
noncomputable abbrev continuousRealRingSheaf : X.Sheaf RingCat.{u} :=
  (sheafCompose (Opens.grothendieckTopology X)
    (forget₂ CommRingCat.{u} RingCat.{u})).obj (continuousRealCommRingSheaf X)

/-- The sheaf of abelian groups `C⁰_X` of continuous real-valued functions on `X`. -/
noncomputable abbrev continuousRealAbSheaf : X.Sheaf AddCommGrpCat.{u} :=
  (sheafCompose (Opens.grothendieckTopology X)
    (forget₂ RingCat.{u} AddCommGrpCat.{u})).obj (continuousRealRingSheaf X)

/-- Converting a global continuous map `f : C(X, ℝ)` into a global section of
`continuousRealRingSheaf X` over `⊤ : Opens X`. -/
def toContinuousRealRingGlobalSection (f : C(X, ℝ)) :
    (continuousRealRingSheaf X).obj.obj (op ⊤) :=
  (f.comp ⟨Subtype.val, continuous_subtype_val⟩ : C((⊤ : Opens X), ℝ))

/-- Definitional expansion of `TopCat.toContinuousRealRingGlobalSection`. -/
theorem toContinuousRealRingGlobalSection_def (f : C(X, ℝ)) :
    toContinuousRealRingGlobalSection X f =
      (f.comp ⟨Subtype.val, continuous_subtype_val⟩ : C((⊤ : Opens X), ℝ)) := rfl

/-- On any normal topological space `X`, the sheaf `C⁰_X` of continuous real-valued functions is
neighborhood-soft (by normality and the Tietze extension theorem). -/
instance isNhdsSoft_continuousRealAbSheaf [NormalSpace X] :
    (continuousRealAbSheaf X).IsNhdsSoft := by
  refine ⟨fun S U hSU s ↦ ?_⟩
  let s_fun : C(U, ℝ) := s
  obtain ⟨V_set, hVo, hSV, hclVU⟩ := normal_exists_closure_subset S.isClosed U.isOpen hSU
  let V : Opens X := ⟨V_set, hVo⟩
  have hVU : V ≤ U := subset_closure.trans hclVU
  let s_cl : C(closure V_set, ℝ) :=
    s_fun.comp ⟨fun y ↦ ⟨y.1, hclVU y.2⟩, continuous_subtype_val.subtype_mk _⟩
  obtain ⟨g, hg⟩ := ContinuousMap.exists_restrict_eq isClosed_closure s_cl
  let t : C((⊤ : Opens X), ℝ) := g.comp ⟨Subtype.val, continuous_subtype_val⟩
  refine ⟨V, hSV, hVU, (t : (continuousRealAbSheaf X).presheaf.obj (op ⊤)), ?_⟩
  change t.comp ⟨Set.inclusion (le_top : V ≤ ⊤), continuous_inclusion _⟩ =
    s_fun.comp ⟨Set.inclusion hVU, continuous_inclusion hVU⟩
  refine ContinuousMap.ext fun y ↦ ?_
  have hy_cl : y.1 ∈ closure V_set := subset_closure y.2
  exact DFunLike.congr_fun hg ⟨y.1, hy_cl⟩

end ContinuousRealSheaf

end TopCat

namespace SheafOfModules

section ContinuousRealModules

variable {X : TopCat.{u}}

/-- The abelian-sheaf endomorphism of `(SheafOfModules.toSheaf R).obj M` given by scalar
multiplication by the restrictions of a global ring section `r ∈ R(⊤)`. -/
noncomputable def globalSectionSMulEnd {R : X.Sheaf RingCat.{u}}
    (M : SheafOfModules.{u} R) (r : R.obj.obj (op ⊤)) :
    ((SheafOfModules.toSheaf R).obj M : X.Sheaf AddCommGrpCat.{u}) ⟶
      ((SheafOfModules.toSheaf R).obj M : X.Sheaf AddCommGrpCat.{u}) :=
  ObjectProperty.homMk
    { app U := AddCommGrpCat.ofHom
        { toFun (s : M.val.obj U) :=
            (R.obj.map (homOfLE (le_top : U.unop ≤ ⊤)).op r) • s
          map_zero' := smul_zero _
          map_add' _ _ := smul_add _ _ _ }
      naturality {U V} i := by
        ext (s : M.val.obj U)
        have h1 := M.val.map_smul i (R.obj.map (homOfLE (le_top : U.unop ≤ ⊤)).op r) s
        have h2 : R.obj.map i (R.obj.map (homOfLE (le_top : U.unop ≤ ⊤)).op r) =
            R.obj.map (homOfLE (le_top : V.unop ≤ ⊤)).op r := by
          rw [← ConcreteCategory.comp_apply, ← R.obj.map_comp]
          rfl
        exact (h1.trans (congrArg (· • M.val.map i s) h2)).symm }

/-- Definitional characterization of `SheafOfModules.globalSectionSMulEnd` on sections. -/
theorem globalSectionSMulEnd_def {R : X.Sheaf RingCat.{u}}
    (M : SheafOfModules.{u} R) (r : R.obj.obj (op ⊤)) (U : Opens X) (s : M.val.obj (op U)) :
    ((globalSectionSMulEnd M r).hom.app (op U) s : M.val.obj (op U)) =
      (R.obj.map (homOfLE (le_top : U ≤ ⊤)).op r) • s := rfl

private theorem globalSectionSMulEnd_app_eq_zero_of_res_eq_zero {R : X.Sheaf RingCat.{u}}
    (M : SheafOfModules.{u} R) (r : R.obj.obj (op ⊤)) (U : Opens X)
    (hr : R.obj.map (homOfLE (le_top : U ≤ ⊤)).op r = 0) :
    (globalSectionSMulEnd M r).hom.app (op U) = 0 := by
  ext (s : M.val.obj (op U))
  change (R.obj.map (homOfLE (le_top : U ≤ ⊤)).op r) • s = (0 : M.val.obj (op U))
  rw [hr, zero_smul]

private theorem sum_globalSectionSMulEnd_app_apply {R : X.Sheaf RingCat.{u}}
    (M : SheafOfModules.{u} R) {α : Type u} (A₀ : Finset α) (r : α → R.obj.obj (op ⊤))
    (U : Opens X) (s : M.val.obj (op U)) :
    (∑ a ∈ A₀, (globalSectionSMulEnd M (r a)).hom.app (op U)) s =
      ∑ a ∈ A₀, ((globalSectionSMulEnd M (r a)).hom.app (op U) s : M.val.obj (op U)) := by
  classical
  induction A₀ using Finset.induction_on with
  | empty => rfl
  | insert b B hb ih =>
    rw [Finset.sum_insert hb, Finset.sum_insert hb]
    have hadd : ((globalSectionSMulEnd M (r b)).hom.app (op U) +
        ∑ a ∈ B, (globalSectionSMulEnd M (r a)).hom.app (op U)) s =
        (globalSectionSMulEnd M (r b)).hom.app (op U) s +
          (∑ a ∈ B, (globalSectionSMulEnd M (r a)).hom.app (op U)) s := rfl
    exact hadd.trans (congrArg _ ih)

private theorem sum_globalSectionSMulEnd_app_eq_id_of_sum_res_eq_one {R : X.Sheaf RingCat.{u}}
    (M : SheafOfModules.{u} R) {α : Type u} (A₀ : Finset α) (r : α → R.obj.obj (op ⊤))
    (U : Opens X)
    (hsum : ∑ a ∈ A₀, R.obj.map (homOfLE (le_top : U ≤ ⊤)).op (r a) = 1) :
    ∑ a ∈ A₀, (globalSectionSMulEnd M (r a)).hom.app (op U) =
      𝟙 (((SheafOfModules.toSheaf R).obj M).obj.obj (op U)) := by
  ext (s : M.val.obj (op U))
  rw [sum_globalSectionSMulEnd_app_apply]
  have h2 : (∑ a ∈ A₀, ((globalSectionSMulEnd M (r a)).hom.app (op U) s : M.val.obj (op U))) =
      (∑ a ∈ A₀, R.obj.map (homOfLE (le_top : U ≤ ⊤)).op (r a)) • s := by
    rw [Finset.sum_smul]
    rfl
  rw [h2, hsum, one_smul]
  rfl

/-- Scalar multiplication by a continuous function `ρ : C(X, ℝ)` on any sheaf of `C⁰_X`-modules
lands in sections with germ support contained in `tsupport ρ`. -/
theorem sectionSupport_globalSectionSMulEnd_subset_tsupport
    (M : SheafOfModules.{u} (TopCat.continuousRealRingSheaf X)) (ρ : C(X, ℝ))
    (W : Opens X)
    (s : ((SheafOfModules.toSheaf _).obj M).obj.obj (op W)) :
    TopCat.Presheaf.sectionSupport (((SheafOfModules.toSheaf _).obj M).obj) W
        ((globalSectionSMulEnd M (TopCat.toContinuousRealRingGlobalSection X ρ)).hom.app (op W) s) ⊆
      tsupport ρ := by
  let F : X.Sheaf AddCommGrpCat.{u} := (SheafOfModules.toSheaf _).obj M
  let r₀ := TopCat.toContinuousRealRingGlobalSection X ρ
  rintro x ⟨hxW, hg⟩
  by_contra hxtsupp
  let O : Opens X :=
    ⟨(W : Set X) ∩ (tsupport ρ)ᶜ, W.isOpen.inter (isClosed_tsupport ρ).isOpen_compl⟩
  have hxO : x ∈ O := ⟨hxW, hxtsupp⟩
  have hOW : O ≤ W := Set.inter_subset_left
  have hρO : (TopCat.continuousRealRingSheaf X).obj.map (homOfLE (le_top : O ≤ ⊤)).op r₀ = 0 :=
    ContinuousMap.ext fun y ↦ image_eq_zero_of_notMem_tsupport (f := ρ) y.2.2
  have hres : F.presheaf.map (homOfLE hOW).op
      ((globalSectionSMulEnd M r₀).hom.app (op W) s) = 0 := by
    rw [← ConcreteCategory.comp_apply,
      ← (globalSectionSMulEnd M r₀).hom.naturality (homOfLE hOW).op,
      ConcreteCategory.comp_apply,
      globalSectionSMulEnd_app_eq_zero_of_res_eq_zero M r₀ O hρO,
      AddCommGrpCat.zero_apply]
  apply hg
  rw [← F.presheaf.germ_res_apply (homOfLE hOW) x hxO, hres, map_zero]

/-- On a paracompact Hausdorff space `X`, the underlying abelian sheaf of every sheaf of modules
over `continuousRealRingSheaf X` is fine. -/
instance isFine_toSheaf_continuousReal [ParacompactSpace X] [T2Space X]
    (M : SheafOfModules.{u} (TopCat.continuousRealRingSheaf X)) :
    TopCat.Sheaf.IsFine ((SheafOfModules.toSheaf _).obj M) := by
  refine ⟨fun {α} U hcov hlf ↦ ?_⟩
  have hcov_univ : (⋃ a : α, (U a : Set X)) = Set.univ := by
    rw [← Opens.coe_iSup, hcov, Opens.coe_top]
  obtain ⟨ρ, hsub⟩ := PartitionOfUnity.exists_isSubordinate_of_locallyFinite
    isClosed_univ (fun a ↦ (U a : Set X)) (fun a ↦ (U a).isOpen) hlf hcov_univ.superset
  refine ⟨fun a ↦ globalSectionSMulEnd M (TopCat.toContinuousRealRingGlobalSection X (ρ a)),
    fun a ↦ ?_, fun x ↦ ?_⟩
  · refine ⟨⟨tsupport (ρ a), isClosed_tsupport (ρ a)⟩, hsub a, fun W s ↦ ?_⟩
    exact sectionSupport_globalSectionSMulEnd_subset_tsupport M (ρ a) W s
  · obtain ⟨A₀, hnhds⟩ := ρ.exists_finset_nhds x
    obtain ⟨V_set, hV_sub, hV_open, hxV⟩ := mem_nhds_iff.mp hnhds
    let V : Opens X := ⟨V_set, hV_open⟩
    refine ⟨V, hxV, A₀, fun O hOV ↦ ⟨fun a ha ↦ ?_, ?_⟩⟩
    · refine globalSectionSMulEnd_app_eq_zero_of_res_eq_zero M _ O (ContinuousMap.ext fun y ↦ ?_)
      by_contra hne
      exact ha ((hV_sub (hOV y.2)).2 (Function.mem_support.mpr hne))
    · refine sum_globalSectionSMulEnd_app_eq_id_of_sum_res_eq_one M A₀ _ O ?_
      change (∑ a ∈ A₀, ((ρ a).comp ⟨Subtype.val, continuous_subtype_val⟩ : C(O, ℝ))) =
        (1 : C(O, ℝ))
      refine ContinuousMap.ext fun y ↦ ?_
      rw [ContinuousMap.coe_sum, Finset.sum_apply]
      exact (hV_sub (hOV y.2)).1

/-- On a paracompact Hausdorff space `X`, the underlying abelian sheaf of every sheaf of modules
over `continuousRealRingSheaf X` is soft. -/
instance isSoft_toSheaf_continuousReal [ParacompactSpace X] [T2Space X]
    (M : SheafOfModules.{u} (TopCat.continuousRealRingSheaf X)) :
    TopCat.Sheaf.IsSoft ((SheafOfModules.toSheaf _).obj M) :=
  TopCat.Sheaf.IsFine.isSoft ((SheafOfModules.toSheaf _).obj M)

end ContinuousRealModules

end SheafOfModules

namespace TopCat

section ContinuousRealProperties

/-- On a paracompact Hausdorff space `X`, the abelian sheaf `continuousRealAbSheaf X` of continuous
real-valued functions is fine. -/
instance isFine_continuousRealAbSheaf (X : TopCat.{u}) [ParacompactSpace X] [T2Space X] :
    (continuousRealAbSheaf X).IsFine := by
  let M : SheafOfModules.{u} (continuousRealRingSheaf X) :=
    SheafOfModules.unit (continuousRealRingSheaf X)
  have hIso : ((SheafOfModules.toSheaf _).obj M : X.Sheaf AddCommGrpCat.{u}) ≅
      continuousRealAbSheaf X :=
    ObjectProperty.isoMk _ (NatIso.ofComponents (fun U ↦ AddEquiv.toAddCommGrpIso (AddEquiv.refl _))
      fun _ ↦ rfl)
  exact TopCat.Sheaf.IsFine.of_iso hIso

/-- On a paracompact Hausdorff space `X`, the abelian sheaf `continuousRealAbSheaf X` of continuous
real-valued functions is soft. -/
instance isSoft_continuousRealAbSheaf (X : TopCat.{u}) [ParacompactSpace X] [T2Space X] :
    (continuousRealAbSheaf X).IsSoft :=
  TopCat.Sheaf.IsFine.isSoft (continuousRealAbSheaf X)

/-- On `ℝ`, the abelian sheaf `C⁰_ℝ` of continuous real-valued functions is fine. -/
theorem isFine_continuousRealAbSheaf_real :
    (continuousRealAbSheaf (TopCat.of ℝ)).IsFine :=
  have : ParacompactSpace (TopCat.of ℝ) := inferInstanceAs (ParacompactSpace ℝ)
  isFine_continuousRealAbSheaf (TopCat.of ℝ)

/-- On `ℝ`, the abelian sheaf `C⁰_ℝ` of continuous real-valued functions is soft. -/
theorem isSoft_continuousRealAbSheaf_real :
    (continuousRealAbSheaf (TopCat.of ℝ)).IsSoft :=
  have : ParacompactSpace (TopCat.of ℝ) := inferInstanceAs (ParacompactSpace ℝ)
  isSoft_continuousRealAbSheaf (TopCat.of ℝ)

/-- On `ℝ`, the sheaf `C⁰_ℝ` of continuous real-valued functions is *not* flasque: the continuous
function `x ↦ x⁻¹` on `(0, ∞)` admits no continuous extension to `ℝ`. -/
theorem not_isFlasque_continuousRealAbSheaf_real :
    ¬ (continuousRealAbSheaf (TopCat.of ℝ)).IsFlasque := by
  intro hfl
  let U : Opens (TopCat.of ℝ) := ⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩
  have hinv_cont : Continuous fun x : U ↦ (x.1 : ℝ)⁻¹ :=
    continuous_subtype_val.inv₀ fun x ↦ ne_of_gt x.2
  let s_fun : C(U, ℝ) := ⟨fun x : U ↦ (x.1 : ℝ)⁻¹, hinv_cont⟩
  let s : (continuousRealAbSheaf (TopCat.of ℝ)).presheaf.obj (op U) := s_fun
  have hepi : Epi ((continuousRealAbSheaf (TopCat.of ℝ)).presheaf.map
      (homOfLE (le_top : U ≤ ⊤)).op) := inferInstance
  obtain ⟨t, ht⟩ := (AddCommGrpCat.epi_iff_surjective _).mp hepi s
  let t_fun : C((⊤ : Opens (TopCat.of ℝ)), ℝ) := t
  let g : C(ℝ, ℝ) := t_fun.comp ⟨fun x : ℝ ↦ ⟨x, True.intro⟩, continuous_id.subtype_mk _⟩
  have hbdd : Bornology.IsBounded (g '' Set.Icc (0 : ℝ) 1) :=
    (isCompact_Icc.image g.continuous).isBounded
  obtain ⟨M, hM⟩ := hbdd.subset_closedBall 0
  let n : ℕ := ⌊max M 0⌋₊ + 1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  let x₀ : ℝ := (n : ℝ)⁻¹
  have hx₀_pos : 0 < x₀ := inv_pos.mpr hn_pos
  have hx₀_le_one : x₀ ≤ 1 := by
    dsimp only [x₀]
    rw [inv_le_one₀ hn_pos]
    have h1 : (1 : ℕ) ≤ n := Nat.le_add_left 1 _
    exact_mod_cast h1
  have hx₀_Icc : x₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨hx₀_pos.le, hx₀_le_one⟩
  have ht_eq : t_fun.comp ⟨Set.inclusion (le_top : U ≤ ⊤), continuous_inclusion _⟩ = s_fun := ht
  have hgx₀ : g x₀ = (n : ℝ) := by
    have heval := DFunLike.congr_fun ht_eq ⟨x₀, hx₀_pos⟩
    change g x₀ = x₀⁻¹ at heval
    rw [heval, inv_inv]
  have hle_M : |g x₀| ≤ M := by
    have hball := hM (Set.mem_image_of_mem g hx₀_Icc)
    rwa [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hball
  rw [hgx₀, abs_of_pos hn_pos] at hle_M
  have hlt : M < (n : ℝ) := by
    dsimp only [n]
    push_cast
    exact (le_max_left M 0).trans_lt (Nat.lt_floor_add_one (max M 0))
  exact not_lt_of_ge hle_M hlt

/-- Non-vacuity and strict separation witness on the nontrivial space `ℝ`: `C⁰_ℝ` is both fine and
soft, yet not flasque. -/
theorem exists_nontrivial_isFine_and_isSoft_and_not_isFlasque :
    ∃ (X : TopCat.{0}) (_ : Nontrivial X) (_ : ParacompactSpace X) (_ : T2Space X)
      (F : X.Sheaf AddCommGrpCat.{0}), F.IsFine ∧ F.IsSoft ∧ ¬ F.IsFlasque :=
  ⟨TopCat.of ℝ, inferInstanceAs (Nontrivial ℝ), inferInstanceAs (ParacompactSpace ℝ),
    inferInstanceAs (T2Space ℝ), continuousRealAbSheaf (TopCat.of ℝ),
    isFine_continuousRealAbSheaf_real, isSoft_continuousRealAbSheaf_real,
    not_isFlasque_continuousRealAbSheaf_real⟩

/-- Negative `[Nontrivial]` witness: on `ℝ`, the locally constant sheaf `ℤ_ℝ` is not fine. -/
theorem not_isFine_locallyConstant_real_int :
    ¬ (locallyConstantAbSheaf (TopCat.of ℝ) ℤ).IsFine :=
  fun h ↦ not_isNhdsSoft_locallyConstant_real_int (@TopCat.Sheaf.IsFine.isNhdsSoft _ _ h)

end ContinuousRealProperties

end TopCat

namespace TauCeti.Topology

/-- **Acyclicity of fine sheaves**: on a paracompact Hausdorff space `X`, every fine sheaf of
abelian groups has vanishing positive-degree sheaf cohomology `Hⁿ⁺¹(X, F) = 0` for all `n : ℕ`. -/
theorem subsingleton_H_succ_of_isFine
    {X : TopCat.{u}} [ParacompactSpace X] [T2Space X]
    (F : X.Sheaf AddCommGrpCat.{u}) [F.IsFine] (n : ℕ) :
    Subsingleton (_root_.CategoryTheory.Sheaf.H.{u} F (n + 1)) :=
  have := TopCat.Sheaf.IsFine.isSoft F
  subsingleton_H_succ_of_isSoft F n

end TauCeti.Topology
