module

public import PaperLib.Topology.Sheaves.FlasqueDimension
public import Mathlib.Topology.KrullDimension
public import TauCeti.Topology.Sheaves.LocallyConstant.Basic

import Mathlib.Topology.Sheaves.MayerVietoris
import TauCeti.Algebra.Homology.Single.Kernel
import TauCeti.CategoryTheory.Sites.SheafCohomology.AcyclicResolution
import TauCeti.CategoryTheory.Sites.SheafCohomology.SectionsQuotient
import TauCeti.Topology.KrullDimension.Irreducible

/-!
# Sharpness Witnesses and Strict Separation on Finite Topological Spaces

This module proves exactness and higher-cohomology vanishing of minimal-open-neighborhood section
functors on general topological spaces, and constructs finite witnesses separating global sheaf
cohomological dimension, local sheaf cohomological dimension, the supremum of sheaf flasque
dimensions, and topological Krull dimension across the empty space, `Bool`, Mathlib's canonical
Sierpiński space `Prop` (`sierpinskiSpace`), and McCord's pseudocircle
`PaperLib.TopologicalSpace.PseudocircleFour`.

## Main definitions

- `PaperLib.TopCat.isTerminalOpOpenNhds`, `PaperLib.TopCat.Sheaf.evaluationStalkNatIso`
- `PaperLib.TopologicalSpace.Sierpinski.openPtOpen`,
  `PaperLib.TopologicalSpace.Sierpinski.closedPtClosed`,
  `PaperLib.TopologicalSpace.Sierpinski.openSheaf`,
  `PaperLib.TopologicalSpace.Sierpinski.supportedHOneAddEquivInt`
- `PaperLib.TopologicalSpace.PseudocircleFour`,
  `PaperLib.TopologicalSpace.PseudocircleFour.constZSheaf`,
  `PaperLib.TopologicalSpace.PseudocircleFour.h1ConstZAddEquivInt`

## Main results

- `PaperLib.TopCat.Sheaf.preservesHomology_evaluation_of_minimal`,
  `PaperLib.CategoryTheory.Sheaf.subsingleton_H'_succ_of_minimal`
- `PaperLib.topologicalKrullDim_of_isEmpty`, `PaperLib.topologicalKrullDim_bool`,
  `PaperLib.TopCat.iSup_flasqueDim_bool`, `PaperLib.TopCat.bool_dimensions_eq_zero`
- `PaperLib.TopologicalSpace.Sierpinski.isOpen_prop_iff`,
  `PaperLib.TopologicalSpace.Sierpinski.isClosed_prop_iff`,
  `PaperLib.TopologicalSpace.Sierpinski.topologicalKrullDim_eq_one`,
  `PaperLib.TopologicalSpace.Sierpinski.flasqueDim_openSheaf`,
  `PaperLib.TopologicalSpace.Sierpinski.iSup_flasqueDim_eq_one`,
  `PaperLib.TopologicalSpace.Sierpinski.dimension_separation_summary`
- `PaperLib.TopologicalSpace.PseudocircleFour.topologicalKrullDim_eq_one`,
  `PaperLib.TopologicalSpace.PseudocircleFour.sheafCohomologicalDim_eq_one`,
  `PaperLib.TopologicalSpace.PseudocircleFour.localSheafCohomologicalDim_eq_one`,
  `PaperLib.TopologicalSpace.PseudocircleFour.dimension_sharpness_summary`

## References

- M. C. McCord, *Singular homology groups and homotopy groups of finite topological spaces*,
  Duke Math. J. 33 (1966), 465–474.
- G. E. Bredon, *Sheaf Theory*, 2nd ed., Graduate Texts in Mathematics 170, Springer-Verlag,
  New York, 1997.
- R. Hartshorne, *Algebraic Geometry*, Graduate Texts in Mathematics 52, Springer-Verlag,
  New York, 1977.
-/

public section

open CategoryTheory Limits Opposite TopologicalSpace Abelian Order
open TauCeti.CategoryTheory (freeYonedaSheafFunctor freeYonedaSheafSectionsEquiv
  cohomologyZeroSectionsEquiv mayerVietorisSectionsDifference
  mayerVietorisSectionsDifference_apply mayerVietorisSectionsQuotientEquiv)

universe u

namespace PaperLib.TopCat

variable {X : TopCat.{u}} {U : Opens X} {x : X}

/-- When $U \subseteq X$ is minimal among open neighborhoods of $x \in U$, `op ⟨U, hxU⟩` is
terminal in `(OpenNhds x)ᵒᵖ`. -/
@[expose] noncomputable def isTerminalOpOpenNhds (hxU : x ∈ U)
    (hmin : ∀ W : Opens X, x ∈ W → U ≤ W) :
    IsTerminal (op (⟨U, hxU⟩ : OpenNhds x)) :=
  IsTerminal.ofUniqueHom (fun W ↦ (homOfLE (hmin W.unop.1 W.unop.2)).op)
    (fun _ _ ↦ Quiver.Hom.unop_inj (Subsingleton.elim _ _))

theorem isTerminalOpOpenNhds_def (hxU : x ∈ U) (hmin : ∀ W : Opens X, x ∈ W → U ≤ W) :
    isTerminalOpOpenNhds hxU hmin = IsTerminal.ofUniqueHom
      (fun W ↦ (homOfLE (hmin W.unop.1 W.unop.2)).op)
      (fun _ _ ↦ Quiver.Hom.unop_inj (Subsingleton.elim _ _)) := rfl

/-- If $U \subseteq X$ is the smallest open neighborhood of $x \in U$, `P.germ U x hxU` is an
isomorphism for every abelian presheaf $P$. -/
theorem Presheaf.isIso_germ_of_minimal (hxU : x ∈ U) (hmin : ∀ W : Opens X, x ∈ W → U ≤ W)
    (P : X.Presheaf AddCommGrpCat.{u}) : IsIso (_root_.TopCat.Presheaf.germ P U x hxU) :=
  isIso_ι_of_isTerminal (isTerminalOpOpenNhds hxU hmin) ((OpenNhds.inclusion x).op ⋙ P)

/-- Evaluating abelian sheaves on a minimal open neighborhood $U \ni x$ is naturally isomorphic via
`germ` to taking stalks at $x$. -/
@[expose] noncomputable def Sheaf.evaluationStalkNatIso (hxU : x ∈ U)
    (hmin : ∀ W : Opens X, x ∈ W → U ≤ W) :
    sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u} ⋙
        (evaluation (Opens X)ᵒᵖ AddCommGrpCat.{u}).obj (op U) ≅
      _root_.TopCat.Sheaf.forget AddCommGrpCat.{u} X ⋙
        _root_.TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x :=
  NatIso.ofComponents
    (fun F ↦ @asIso _ _ _ _ (_root_.TopCat.Presheaf.germ (X := X) F.obj U x hxU)
      (Presheaf.isIso_germ_of_minimal hxU hmin F.obj))
    (fun {_ _} φ ↦ (_root_.TopCat.Presheaf.stalkFunctor_map_germ U x hxU φ.hom).symm)

theorem Sheaf.evaluationStalkNatIso_def (hxU : x ∈ U) (hmin : ∀ W : Opens X, x ∈ W → U ≤ W) :
    Sheaf.evaluationStalkNatIso hxU hmin =
      NatIso.ofComponents
        (fun (F : X.Sheaf AddCommGrpCat.{u}) ↦ @asIso _ _ _ _
          (_root_.TopCat.Presheaf.germ (X := X) F.obj U x hxU)
          (Presheaf.isIso_germ_of_minimal hxU hmin F.obj))
        (fun {F G : X.Sheaf AddCommGrpCat.{u}} (φ : F ⟶ G) ↦
          (_root_.TopCat.Presheaf.stalkFunctor_map_germ U x hxU φ.hom).symm) := rfl

@[simp]
theorem Sheaf.evaluationStalkNatIso_hom_app (hxU : x ∈ U)
    (hmin : ∀ W : Opens X, x ∈ W → U ≤ W) (F : X.Sheaf AddCommGrpCat.{u}) :
    (Sheaf.evaluationStalkNatIso hxU hmin).hom.app F =
      _root_.TopCat.Presheaf.germ F.obj U x hxU := rfl

/-- If $U \subseteq X$ is the smallest open neighborhood of $x \in U$, section evaluation
$\Gamma(U, -)$ on abelian sheaves is exact (`PreservesHomology`). -/
theorem Sheaf.preservesHomology_evaluation_of_minimal (hxU : x ∈ U)
    (hmin : ∀ W : Opens X, x ∈ W → U ≤ W) :
    (sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u} ⋙
      (evaluation (Opens X)ᵒᵖ AddCommGrpCat.{u}).obj (op U)).PreservesHomology where
  preservesKernels _ _ f :=
    have := Functor.PreservesHomology.preservesKernel
      (_root_.TopCat.Sheaf.forget AddCommGrpCat.{u} X ⋙
        _root_.TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x) f
    preservesLimit_of_natIso _ (Sheaf.evaluationStalkNatIso hxU hmin).symm
  preservesCokernels _ _ f :=
    have := Functor.PreservesHomology.preservesCokernel
      (_root_.TopCat.Sheaf.forget AddCommGrpCat.{u} X ⋙
        _root_.TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x) f
    preservesColimit_of_natIso _ (Sheaf.evaluationStalkNatIso hxU hmin).symm

end PaperLib.TopCat

namespace PaperLib.CategoryTheory.Sheaf

/-- If $U \subseteq X$ is the smallest open neighborhood of $x \in U$, then $H^{k+1}(U, F) = 0$
for every $k \in \mathbb{N}$ and every abelian sheaf $F$ on $X$. -/
theorem subsingleton_H'_succ_of_minimal {X : TopCat.{u}} {U : Opens X} {x : X}
    (hxU : x ∈ U) (hmin : ∀ W : Opens X, x ∈ W → U ≤ W) (k : ℕ)
    (F : X.Sheaf AddCommGrpCat.{u}) : Subsingleton (F.H' (k + 1) U) := by
  let K := ((TauCeti.Topology.toGodement AddCommGrpCat.{u} X).resolution).obj F
  let ιK := (TauCeti.Topology.toGodement AddCommGrpCat.{u} X).toResolution.app F
  have : QuasiIso ιK := TauCeti.Topology.quasiIso_toGodementResolution_app AddCommGrpCat.{u} X F
  let ι₀ : F ⟶ K.X 0 := (CochainComplex.fromSingle₀Equiv K F ιK).1
  have hι₀ : ι₀ ≫ K.d 0 1 = 0 := (CochainComplex.fromSingle₀Equiv K F ιK).2
  have : Mono ι₀ := inferInstanceAs (Mono (ιK.f 0))
  have hKV : ∀ j m, Subsingleton ((K.X j).H' (m + 1) U) := fun j _ ↦
    ((hasFlasqueDimLE_zero_iff_isFlasque (K.X j)).2
      (TauCeti.Topology.isFlasque_godementResolution_obj_X AddCommGrpCat.{u} X F j)).subsingleton_H'
      (by omega) U
  let evU := sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u} ⋙
    (evaluation (Opens X)ᵒᵖ AddCommGrpCat.{u}).obj (op U)
  have := PaperLib.TopCat.Sheaf.preservesHomology_evaluation_of_minimal hxU hmin
  have hqi := HomologicalComplex.quasiIso_map_of_preservesHomology ιK evU
  rw [quasiIso_iff] at hqi
  have hEx := (quasiIsoAt_iff_exactAt ((evU.mapHomologicalComplex _).map ιK) (k + 1)
    (HomologicalComplex.ExactAt.of_isZero
      (evU.map_isZero (HomologicalComplex.isZero_single_obj_X _ 0 F (k + 1) (by omega))))).1
    (hqi (k + 1))
  have : Subsingleton (((evU.mapHomologicalComplex _).obj K).homology (k + 1)) :=
    AddCommGrpCat.subsingleton_of_isZero hEx.isZero_homology
  exact (_root_.CategoryTheory.Sheaf.H'.addEquivHomologyOfResolution ι₀ hι₀
    (CochainComplex.exact_f_zero_of_quasiIsoAt ιK)
    (fun j ↦ CochainComplex.exactAt_succ_of_quasiIsoAt ιK j) U hKV (k + 1)).injective.subsingleton

/-- Sheaf cohomology over $\bot \subseteq X$ vanishes in every degree $k$. -/
theorem subsingleton_H'_bot {X : TopCat.{u}} (k : ℕ) (F : X.Sheaf AddCommGrpCat.{u}) :
    Subsingleton (F.H' k (⊥ : Opens X)) := by
  have := TauCeti.subsingleton_ext_of_isZero_left isZero_freeYonedaSheaf_bot F k
  exact (F.H'AddEquivExt k ⊥).injective.subsingleton

end PaperLib.CategoryTheory.Sheaf

namespace PaperLib

/-- On an empty topological space, `topologicalKrullDim = ⊥`. -/
theorem topologicalKrullDim_of_isEmpty (X : Type*) [TopologicalSpace X] [IsEmpty X] :
    topologicalKrullDim X = ⊥ := by
  have : IsEmpty (IrreducibleCloseds X) := ⟨fun Z ↦ IsEmpty.false Z.isIrreducible.nonempty.some⟩
  exact Order.krullDim_eq_bot

/-- The topological Krull dimension of the discrete two-point space `Bool` is $0$. -/
theorem topologicalKrullDim_bool : topologicalKrullDim Bool = 0 := by
  refine le_antisymm (topologicalKrullDim_zero_of_discreteTopology Bool) ?_
  rw [← not_lt, WithBot.lt_zero_iff_eq_bot]; intro hbot
  let z : IrreducibleCloseds Bool := ⟨{true}, isIrreducible_singleton, isClosed_discrete _⟩
  let p : LTSeries (IrreducibleCloseds Bool) := RelSeries.singleton _ z
  have hle : (0 : WithBot ℕ∞) ≤ topologicalKrullDim Bool := p.length_le_krullDim
  rw [hbot] at hle; exact absurd hle (by decide)

end PaperLib

namespace PaperLib.TopCat

/-- On an empty topological space $X$, `sheafCohomologicalDim = ⊥`. -/
theorem sheafCohomologicalDim_of_isEmpty (X : TopCat.{u}) [hX : IsEmpty X] :
    sheafCohomologicalDim X = ⊥ := (sheafCohomologicalDim_eq_bot_iff_isEmpty X).2 hX

/-- On an empty topological space $X$, `localSheafCohomologicalDim = ⊥`. -/
theorem localSheafCohomologicalDim_of_isEmpty (X : TopCat.{u}) [hX : IsEmpty X] :
    localSheafCohomologicalDim X = ⊥ := (localSheafCohomologicalDim_eq_bot_iff_isEmpty X).2 hX

/-- On an empty topological space $X$, `⨆ F, flasqueDim F = ⊥`. -/
theorem iSup_flasqueDim_of_isEmpty (X : TopCat.{u}) [hX : IsEmpty X] :
    (⨆ F : X.Sheaf AddCommGrpCat.{u}, PaperLib.CategoryTheory.Sheaf.flasqueDim F) = ⊥ := by
  rw [eq_bot_iff, iSup_le_iff]; intro F
  have hpre : IsZero F.obj := (Functor.isZero_iff _).2 fun V ↦
    (_root_.TopCat.Sheaf.isTerminalOfEqEmpty F (by ext x; exact (hX.false x).elim)).isZero
  exact le_of_eq ((PaperLib.CategoryTheory.Sheaf.flasqueDim_eq_bot_iff F).2
    ((IsZero.iff_id_eq_zero F).2
      ((fullyFaithfulSheafToPresheaf _ _).map_injective (hpre.eq_of_src _ _))))

/-- Every sheaf of abelian groups on `TopCat.of Bool` has flasque dimension at most $0$. -/
theorem hasFlasqueDimLE_zero_sheaf_bool (F : (TopCat.of Bool).Sheaf AddCommGrpCat.{0}) :
    PaperLib.CategoryTheory.Sheaf.HasFlasqueDimLE F 0 :=
  (PaperLib.CategoryTheory.Sheaf.hasFlasqueDimLE_zero_iff_isFlasque F).2
    (isFlasque_sheaf_bool_obj F)

/-- On `TopCat.of Bool`, `⨆ F, flasqueDim F = 0`. -/
theorem iSup_flasqueDim_bool :
    (⨆ F : (TopCat.of Bool).Sheaf AddCommGrpCat.{0},
      PaperLib.CategoryTheory.Sheaf.flasqueDim F) = 0 :=
  le_antisymm (iSup_le fun F ↦ (PaperLib.CategoryTheory.Sheaf.flasqueDim_le_natCast_iff F 0).2
    (hasFlasqueDimLE_zero_sheaf_bool F))
    (localSheafCohomologicalDim_bool ▸ localSheafCohomologicalDim_le_iSup_flasqueDim _)

/-- Complete dimensional agreement on `Bool`: all four invariants equal $0$. -/
theorem bool_dimensions_eq_zero :
    sheafCohomologicalDim (TopCat.of Bool) = 0 ∧
      localSheafCohomologicalDim (TopCat.of Bool) = 0 ∧
      (⨆ F : (TopCat.of Bool).Sheaf AddCommGrpCat.{0},
        PaperLib.CategoryTheory.Sheaf.flasqueDim F) = 0 ∧
      topologicalKrullDim Bool = 0 :=
  ⟨sheafCohomologicalDim_bool, localSheafCohomologicalDim_bool, iSup_flasqueDim_bool,
    PaperLib.topologicalKrullDim_bool⟩

end PaperLib.TopCat

namespace PaperLib.TopologicalSpace

namespace Sierpinski

/-- Open subsets of Mathlib's Sierpiński space `Prop` (`sierpinskiSpace`) are precisely the upward
sets: containing `False` forces containing `True`. -/
theorem isOpen_prop_iff (s : Set Prop) : IsOpen s ↔ (False ∈ s → True ∈ s) := by
  constructor
  · intro hs hF
    have hmem : s ∈ nhds False := hs.mem_nhds hF
    rw [nhds_false, Filter.mem_top] at hmem
    exact hmem.symm ▸ Set.mem_univ True
  · intro h
    rw [isOpen_iff_mem_nhds]
    intro p hp
    by_cases hp' : p
    · rw [eq_true hp'] at hp ⊢; simpa using hp
    · rw [eq_false hp'] at hp ⊢
      rw [nhds_false, Filter.mem_top]
      ext q
      simp only [Set.mem_univ, iff_true]
      by_cases hq : q
      · exact (eq_true hq).symm ▸ h hp
      · exact (eq_false hq).symm ▸ hp

/-- Closed subsets of Mathlib's Sierpiński space `Prop` (`sierpinskiSpace`) are precisely the
downward sets: containing `True` forces containing `False`. -/
theorem isClosed_prop_iff (s : Set Prop) : IsClosed s ↔ (True ∈ s → False ∈ s) := by
  rw [← isOpen_compl_iff, isOpen_prop_iff]; simp only [Set.mem_compl_iff]; tauto

/-- The singleton `{False}` is closed in `Prop` (`sierpinskiSpace`). -/
theorem isClosed_singleton_false : IsClosed ({False} : Set Prop) :=
  (isClosed_prop_iff _).2 (by simp)

/-- `Prop` equipped with `sierpinskiSpace` is a $T_0$ topological space. -/
scoped instance instT0SpaceProp : T0Space Prop :=
  ⟨fun _ _ h ↦ propext (by simpa using h.mem_open_iff isOpen_singleton_true)⟩

/-- `Prop` equipped with `sierpinskiSpace` is an irreducible topological space with generic point
`True`. -/
scoped instance instIrreducibleSpaceProp : IrreducibleSpace Prop where
  isPreirreducible_univ u v hu hv := fun ⟨x, _, hxu⟩ ⟨y, _, hyv⟩ ↦
    ⟨True, trivial,
      by by_cases hx : x
         · exact eq_true hx ▸ hxu
         · exact (isOpen_prop_iff u).1 hu (eq_false hx ▸ hxu),
      by by_cases hy : y
         · exact eq_true hy ▸ hyv
         · exact (isOpen_prop_iff v).1 hv (eq_false hy ▸ hyv)⟩
  toNonempty := ⟨False⟩

private lemma closed_eq_cases {s : Set Prop} (hs : IsClosed s) :
    s = ∅ ∨ s = {False} ∨ s = Set.univ := by
  by_cases h1 : True ∈ s
  · refine Or.inr (Or.inr (Set.eq_univ_iff_forall.2 fun p ↦ ?_))
    by_cases hp : p
    · exact (eq_true hp).symm ▸ h1
    · exact (eq_false hp).symm ▸ (isClosed_prop_iff s).1 hs h1
  · by_cases h0 : False ∈ s
    · refine Or.inr (Or.inl (Set.ext fun p ↦ ?_))
      by_cases hp : p <;> simp [hp, h0, h1]
    · refine Or.inl (Set.ext fun p ↦ ?_)
      by_cases hp : p <;> simp [hp, h0, h1]

/-- The topological Krull dimension of `Prop` (`sierpinskiSpace`) equals $1$. -/
theorem topologicalKrullDim_eq_one : topologicalKrullDim Prop = 1 := by
  refine le_antisymm ?_ ?_
  · rw [topologicalKrullDim, Order.krullDim_le_one_iff]; intro Z
    rcases closed_eq_cases Z.isClosed with h | h | h
    · exact absurd h Z.isIrreducible.nonempty.ne_empty
    · left; intro W hWZ
      rcases closed_eq_cases W.isClosed with hW | hW | hW
      · exact absurd hW W.isIrreducible.nonempty.ne_empty
      · exact (IrreducibleCloseds.ext (h.trans hW.symm)).le
      · have hz : True ∈ (Z : Set Prop) :=
          hWZ (show True ∈ (W : Set Prop) by rw [hW]; trivial)
        rw [h] at hz; simp at hz
    · right; intro _ _ x _; change x ∈ (Z : Set Prop); rw [h]; trivial
  · have : IrreducibleSpace ({False} : Set Prop) :=
      Subtype.irreducibleSpace isIrreducible_singleton
    have hsing := (TauCeti.topologicalKrullDim_eq_zero_iff_subsingleton
      (X := ({False} : Set Prop))).2 inferInstance
    have hle := isClosed_singleton_false.topologicalKrullDim_add_one_le fun h ↦ by
      have : True ∈ ({False} : Set Prop) := by rw [h]; trivial
      simp at this
    simpa [hsing] using hle

/-- Bundled `TopCat` object underlying `Prop` (`sierpinskiSpace`). -/
abbrev topObj : TopCat.{0} := TopCat.of Prop

/-- The open singleton $\{1\} = \{\mathrm{True}\}$ in `Prop` (`sierpinskiSpace`). -/
@[expose] def openPtOpen : Opens Prop := ⟨{True}, isOpen_singleton_true⟩

theorem openPtOpen_def : openPtOpen = ⟨{True}, isOpen_singleton_true⟩ := rfl

@[simp, grind =]
theorem mem_openPtOpen_iff (x : Prop) : x ∈ openPtOpen ↔ x := by
  change x ∈ ({True} : Set Prop) ↔ x
  simp

/-- The closed singleton $\{0\} = \{\mathrm{False}\}$ in `Prop` (`sierpinskiSpace`). -/
@[expose] def closedPtClosed : Closeds Prop := ⟨{False}, isClosed_singleton_false⟩

theorem closedPtClosed_def : closedPtClosed = ⟨{False}, isClosed_singleton_false⟩ := rfl

@[simp, grind =]
theorem mem_closedPtClosed_iff (x : Prop) : x ∈ closedPtClosed ↔ ¬ x := by
  change x ∈ ({False} : Set Prop) ↔ ¬ x
  simp

private lemma open_eq_cases (U : Opens topObj) : U = ⊥ ∨ U = openPtOpen ∨ U = ⊤ := by
  by_cases h0 : False ∈ U
  · refine Or.inr (Or.inr (Opens.ext (Set.eq_univ_iff_forall.2 fun p ↦ ?_)))
    by_cases hp : p
    · exact (eq_true hp).symm ▸ (isOpen_prop_iff U).1 U.isOpen h0
    · exact (eq_false hp).symm ▸ h0
  · by_cases h1 : True ∈ U
    · exact Or.inr (Or.inl (by ext p; by_cases hp : p <;> simp [hp, h0, h1]))
    · exact Or.inl (by ext p; by_cases hp : p <;> simp [hp, h0, h1])

private lemma top_minimal_at_false :
    ∀ W : Opens topObj, (False : topObj) ∈ W → (⊤ : Opens topObj) ≤ W :=
  fun W h0W p _ ↦ by
    by_cases hp : p
    · exact (eq_true hp).symm ▸ (isOpen_prop_iff W).1 W.isOpen h0W
    · exact (eq_false hp).symm ▸ h0W

private lemma openPtOpen_minimal_at_true :
    ∀ W : Opens topObj, (True : topObj) ∈ W → openPtOpen ≤ W :=
  fun _ h1W p hp ↦ (eq_true ((mem_openPtOpen_iff p).1 hp)).symm ▸ h1W

/-- Global sections $\Gamma(\Sigma_2, -)$ form an exact functor on abelian sheaves on `Prop`. -/
scoped instance instPreservesHomologyEvaluationTop :
    (sheafToPresheaf (Opens.grothendieckTopology topObj) AddCommGrpCat.{0} ⋙
      (evaluation (Opens topObj)ᵒᵖ AddCommGrpCat.{0}).obj
        (op (⊤ : Opens topObj))).PreservesHomology :=
  PaperLib.TopCat.Sheaf.preservesHomology_evaluation_of_minimal (x := (False : topObj)) trivial
    top_minimal_at_false

/-- Open-point sections $\Gamma(\{\mathrm{True}\}, -)$ form an exact functor on sheaves on
`Prop`. -/
instance instPreservesHomologyEvaluationOpenPtOpen :
    (sheafToPresheaf (Opens.grothendieckTopology topObj) AddCommGrpCat.{0} ⋙
      (evaluation (Opens topObj)ᵒᵖ AddCommGrpCat.{0}).obj (op openPtOpen)).PreservesHomology :=
  PaperLib.TopCat.Sheaf.preservesHomology_evaluation_of_minimal (x := (True : topObj)) rfl
    openPtOpen_minimal_at_true

/-- `Prop` (`sierpinskiSpace`) satisfies `PaperLib.TopCat.HasLocalSheafCohomologicalDimLE 0`. -/
theorem hasLocalSheafCohomologicalDimLE_zero :
    PaperLib.TopCat.HasLocalSheafCohomologicalDimLE topObj 0 := by
  intro k hk U F; obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk; rw [Nat.add_comm 1 m]
  rcases open_eq_cases U with rfl | rfl | rfl
  · exact PaperLib.CategoryTheory.Sheaf.subsingleton_H'_bot (m + 1) F
  · exact PaperLib.CategoryTheory.Sheaf.subsingleton_H'_succ_of_minimal
      (x := (True : topObj)) rfl openPtOpen_minimal_at_true m F
  · exact PaperLib.CategoryTheory.Sheaf.subsingleton_H'_succ_of_minimal
      (x := (False : topObj)) trivial top_minimal_at_false m F

/-- The local sheaf cohomological dimension of `Prop` (`sierpinskiSpace`) equals $0$. -/
theorem localSheafCohomologicalDim_eq_zero :
    PaperLib.TopCat.localSheafCohomologicalDim topObj = 0 := by
  refine le_antisymm ((PaperLib.TopCat.localSheafCohomologicalDim_le_natCast_iff topObj 0).2
    hasLocalSheafCohomologicalDimLE_zero) ?_
  rw [← not_lt, WithBot.lt_zero_iff_eq_bot,
    PaperLib.TopCat.localSheafCohomologicalDim_eq_bot_iff_isEmpty]
  exact not_isEmpty_of_nonempty topObj

/-- The global sheaf cohomological dimension of `Prop` (`sierpinskiSpace`) equals $0$. -/
theorem sheafCohomologicalDim_eq_zero : PaperLib.TopCat.sheafCohomologicalDim topObj = 0 := by
  refine le_antisymm
    ((PaperLib.TopCat.sheafCohomologicalDim_le_localSheafCohomologicalDim topObj).trans
      localSheafCohomologicalDim_eq_zero.le) ?_
  rw [← not_lt, WithBot.lt_zero_iff_eq_bot,
    PaperLib.TopCat.sheafCohomologicalDim_eq_bot_iff_isEmpty]
  exact not_isEmpty_of_nonempty topObj

/-- Strict gap $\mathrm{cd}(\Sigma_2) = 0 < 1 = \dim_{\mathrm{Krull}}(\Sigma_2)$. -/
theorem sheafCohomologicalDim_lt_topologicalKrullDim :
    PaperLib.TopCat.sheafCohomologicalDim topObj < topologicalKrullDim Prop := by
  rw [sheafCohomologicalDim_eq_zero, topologicalKrullDim_eq_one]; decide

/-- Strict gap $\mathrm{lcd}(\Sigma_2) = 0 < 1 = \dim_{\mathrm{Krull}}(\Sigma_2)$. -/
theorem localSheafCohomologicalDim_lt_topologicalKrullDim :
    PaperLib.TopCat.localSheafCohomologicalDim topObj < topologicalKrullDim Prop := by
  rw [localSheafCohomologicalDim_eq_zero, topologicalKrullDim_eq_one]; decide

/-- The free representable extension-by-zero abelian sheaf $\mathbb{Z}_{\{\mathrm{True}\}}$ on
`Prop` (`sierpinskiSpace`). -/
@[expose] noncomputable def openSheaf : topObj.Sheaf AddCommGrpCat.{0} :=
  (freeYonedaSheafFunctor (Opens.grothendieckTopology topObj)).obj openPtOpen

theorem openSheaf_def :
    openSheaf = (freeYonedaSheafFunctor (Opens.grothendieckTopology topObj)).obj openPtOpen := rfl

private def rawOpenPresheaf : topObj.Presheaf AddCommGrpCat.{0} :=
  yoneda.obj openPtOpen ⋙ AddCommGrpCat.free

/-- Global sections of `openSheaf` ($\mathbb{Z}_{\{\mathrm{True}\}}$) over `Prop` vanish. -/
theorem subsingleton_openSheaf_top :
    Subsingleton (openSheaf.obj.obj (op (⊤ : Opens topObj))) := by
  have hraw : IsZero (rawOpenPresheaf.obj (op (⊤ : Opens topObj))) := by
    rw [AddCommGrpCat.isZero_iff_subsingleton]
    have : IsEmpty ((⊤ : Opens topObj) ⟶ openPtOpen) :=
      ⟨fun i ↦ by have : (False : topObj) ∈ openPtOpen := i.le trivial; simp at this⟩
    dsimp [rawOpenPresheaf]; infer_instance
  have hstalk0 : IsZero (_root_.TopCat.Presheaf.stalk (X := topObj) rawOpenPresheaf False) := by
    rw [_root_.TopCat.Presheaf.isZero_stalk_iff]; intro U _ hxU
    obtain rfl : U = ⊤ := le_antisymm le_top (top_minimal_at_false U hxU)
    exact ⟨⊤, le_rfl, trivial, (AddCommGrpCat.subsingleton_of_isZero hraw).elim _ _⟩
  have hsheafStalk0 :=
    (_root_.TopCat.Presheaf.isZero_stalk_sheafify_iff (X := topObj) False rawOpenPresheaf).2 hstalk0
  have hiso := PaperLib.TopCat.Presheaf.isIso_germ_of_minimal trivial top_minimal_at_false
    openSheaf.obj
  exact AddCommGrpCat.subsingleton_of_isZero (hsheafStalk0.of_iso (@asIso _ _ _ _ _ hiso))

/-- The unique endomorphism of `openPtOpen` in `Opens Prop`. -/
instance instUniqueHomOpenPtOpen : Unique (openPtOpen ⟶ openPtOpen) :=
  ⟨⟨𝟙 openPtOpen⟩, fun _ ↦ Subsingleton.elim _ _⟩

/-- Sections of `openSheaf` ($\mathbb{Z}_{\{\mathrm{True}\}}$) over `{True}` are additively
equivalent to $\mathbb{Z}$. -/
noncomputable def openSheafOpenPtAddEquivInt :
    openSheaf.obj.obj (op openPtOpen) ≃+ ℤ := by
  have hiso1 := PaperLib.TopCat.Presheaf.isIso_germ_of_minimal (x := (True : topObj)) rfl
    openPtOpen_minimal_at_true openSheaf.obj
  have hiso2 := _root_.TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso
    (True : topObj) AddCommGrpCat.{0} rawOpenPresheaf
  have hiso3 := PaperLib.TopCat.Presheaf.isIso_germ_of_minimal (x := (True : topObj)) rfl
    openPtOpen_minimal_at_true rawOpenPresheaf
  exact (@asIso _ _ _ _ _ hiso1 ≪≫ (@asIso _ _ _ _ _ hiso2).symm ≪≫
    (@asIso _ _ _ _ _ hiso3).symm).addCommGroupIsoToAddEquiv.trans
    (FreeAbelianGroup.uniqueEquiv (openPtOpen ⟶ openPtOpen))

/-- The sections of `openSheaf` over `{True}` form a nontrivial abelian group. -/
instance instNontrivialOpenSheafOpenPt : Nontrivial (openSheaf.obj.obj (op openPtOpen)) :=
  openSheafOpenPtAddEquivInt.symm.injective.nontrivial

/-- `openSheaf` on `Prop` (`sierpinskiSpace`) is not flasque. -/
theorem not_isFlasque_openSheaf : ¬ _root_.TopCat.Presheaf.IsFlasque openSheaf.obj := fun hFl ↦ by
  have hsurj : Function.Surjective (openSheaf.obj.map (homOfLE (le_top : openPtOpen ≤ ⊤)).op) :=
    (AddCommGrpCat.epi_iff_surjective _).1 (hFl.epi _)
  have := subsingleton_openSheaf_top
  exact not_subsingleton (openSheaf.obj.obj (op openPtOpen)) hsurj.subsingleton

private lemma top_inf_closedPtClosed_compl :
    (⊤ : Opens topObj) ⊓ closedPtClosed.compl = openPtOpen := by
  ext p; by_cases hp : p <;> simp [hp]

private theorem bijective_δ_openSheaf_closedPt :
    Function.Bijective (_root_.CategoryTheory.Sheaf.relativeH'.δ openSheaf
      (Closeds.complInclusion (X := topObj) closedPtClosed ⊤) (add_zero 1)) := by
  let i := Closeds.complInclusion (X := topObj) closedPtClosed ⊤
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx ↦ ?_, fun y ↦ ?_⟩
  · obtain ⟨z, rfl⟩ := (_root_.CategoryTheory.Sheaf.relativeH'.exact_cohomologyPresheaf_map_δ
      openSheaf i (add_zero 1) x).1 hx
    have := subsingleton_openSheaf_top
    rw [((cohomologyZeroSectionsEquiv openSheaf ⊤).injective.subsingleton).elim z 0, map_zero]
  · exact (_root_.CategoryTheory.Sheaf.relativeH'.exact_δ_toH' openSheaf i (add_zero 1) y).1
      ((hasLocalSheafCohomologicalDimLE_zero 1 le_rfl ⊤ openSheaf).elim _ _)

/-- Degree-one cohomology of `openSheaf` ($\mathbb{Z}_{\{\mathrm{True}\}}$) supported at
`{False}` is additively equivalent to $\mathbb{Z}$. -/
noncomputable def supportedHOneAddEquivInt :
    openSheaf.supportedH closedPtClosed ⊤ 1 ≃+ ℤ :=
  (AddEquiv.ofBijective _ bijective_δ_openSheaf_closedPt).symm.trans
    (((cohomologyZeroSectionsEquiv openSheaf _).trans
      (openSheaf.obj.mapIso
        (eqToIso top_inf_closedPtClosed_compl).op).symm.addCommGroupIsoToAddEquiv).trans
      openSheafOpenPtAddEquivInt)

/-- Degree-one cohomology of `openSheaf` with supports in `{False}` is nontrivial. -/
theorem nontrivial_supportedH_one_openSheaf :
    Nontrivial (openSheaf.supportedH closedPtClosed ⊤ 1) :=
  supportedHOneAddEquivInt.symm.injective.nontrivial

/-- The extension-by-zero sheaf `openSheaf` on `Prop` (`sierpinskiSpace`) has exact flasque
dimension $1$. -/
theorem flasqueDim_openSheaf : PaperLib.CategoryTheory.Sheaf.flasqueDim openSheaf = 1 := by
  refine le_antisymm ((PaperLib.CategoryTheory.Sheaf.flasqueDim_le_natCast_iff openSheaf 1).2
    (hasLocalSheafCohomologicalDimLE_zero.hasFlasqueDimLE_succ openSheaf)) ?_
  rw [← not_lt, show (1 : WithBot ℕ∞) = (0 : ℕ) + 1 from rfl, ENat.WithBot.lt_add_one_iff,
    PaperLib.CategoryTheory.Sheaf.flasqueDim_le_natCast_iff,
    PaperLib.CategoryTheory.Sheaf.hasFlasqueDimLE_zero_iff_isFlasque]
  exact not_isFlasque_openSheaf

/-- On `Prop` (`sierpinskiSpace`), the supremum of flasque dimensions over all abelian sheaves
equals $1$. -/
theorem iSup_flasqueDim_eq_one :
    (⨆ F : topObj.Sheaf AddCommGrpCat.{0}, PaperLib.CategoryTheory.Sheaf.flasqueDim F) = 1 := by
  refine le_antisymm ?_ (le_iSup_of_le openSheaf flasqueDim_openSheaf.ge)
  have h := PaperLib.TopCat.iSup_flasqueDim_le_localSheafCohomologicalDim_add_one topObj
  rwa [localSheafCohomologicalDim_eq_zero, zero_add] at h

/-- `Prop` (`sierpinskiSpace`) attains
$\sup_{\mathcal{F}} \mathrm{fdim}(\mathcal{F}) = \mathrm{lcd}(\Sigma_2) + 1 = 1$. -/
theorem iSup_flasqueDim_eq_localSheafCohomologicalDim_add_one :
    (⨆ F : topObj.Sheaf AddCommGrpCat.{0}, PaperLib.CategoryTheory.Sheaf.flasqueDim F) =
      PaperLib.TopCat.localSheafCohomologicalDim topObj + 1 := by
  rw [iSup_flasqueDim_eq_one, localSheafCohomologicalDim_eq_zero, zero_add]

/-- Complete dimension separation ledger on `Prop` (`sierpinskiSpace`). -/
theorem dimension_separation_summary :
    PaperLib.TopCat.sheafCohomologicalDim topObj = 0 ∧
      PaperLib.TopCat.localSheafCohomologicalDim topObj = 0 ∧
      (⨆ F : topObj.Sheaf AddCommGrpCat.{0}, PaperLib.CategoryTheory.Sheaf.flasqueDim F) = 1 ∧
      topologicalKrullDim Prop = 1 :=
  ⟨sheafCohomologicalDim_eq_zero, localSheafCohomologicalDim_eq_zero, iSup_flasqueDim_eq_one,
    topologicalKrullDim_eq_one⟩

end Sierpinski

/-- McCord's four-point pseudocircle $P_4 = \{0, 1, 2, 3\}$. -/
inductive PseudocircleFour : Type
  /-- First closed point $0 \in P_4$. -/ | closedZero
  /-- Second closed point $1 \in P_4$. -/ | closedOne
  /-- First open generic point $2 \in P_4$. -/ | openTwo
  /-- Second open generic point $3 \in P_4$. -/ | openThree
  deriving DecidableEq

namespace PseudocircleFour

/-- Finite enumeration of `PseudocircleFour`. -/
instance instFintype : Fintype PseudocircleFour :=
  ⟨{closedZero, closedOne, openTwo, openThree}, fun x ↦ by cases x <;> simp⟩

/-- `PseudocircleFour` is nontrivial. -/
instance instNontrivial : Nontrivial PseudocircleFour := ⟨⟨closedZero, closedOne, by decide⟩⟩

/-- McCord's pseudocircle topology on `PseudocircleFour`. -/
instance instTopologicalSpace : TopologicalSpace PseudocircleFour where
  IsOpen s := (closedZero ∈ s → openTwo ∈ s ∧ openThree ∈ s) ∧
    (closedOne ∈ s → openTwo ∈ s ∧ openThree ∈ s)
  isOpen_univ := ⟨fun _ ↦ ⟨trivial, trivial⟩, fun _ ↦ ⟨trivial, trivial⟩⟩
  isOpen_inter _ _ hs ht :=
    ⟨fun h ↦ ⟨⟨(hs.1 h.1).1, (ht.1 h.2).1⟩, ⟨(hs.1 h.1).2, (ht.1 h.2).2⟩⟩,
     fun h ↦ ⟨⟨(hs.2 h.1).1, (ht.2 h.2).1⟩, ⟨(hs.2 h.1).2, (ht.2 h.2).2⟩⟩⟩
  isOpen_sUnion _ hS :=
    ⟨fun ⟨t, htS, h0t⟩ ↦ ⟨⟨t, htS, ((hS t htS).1 h0t).1⟩, ⟨t, htS, ((hS t htS).1 h0t).2⟩⟩,
     fun ⟨t, htS, h1t⟩ ↦ ⟨⟨t, htS, ((hS t htS).2 h1t).1⟩, ⟨t, htS, ((hS t htS).2 h1t).2⟩⟩⟩

@[grind =]
theorem isOpen_iff (s : Set PseudocircleFour) :
    IsOpen s ↔ (closedZero ∈ s → openTwo ∈ s ∧ openThree ∈ s) ∧
      (closedOne ∈ s → openTwo ∈ s ∧ openThree ∈ s) := Iff.rfl

@[grind =]
theorem isClosed_iff (s : Set PseudocircleFour) :
    IsClosed s ↔ (openTwo ∈ s → closedZero ∈ s ∧ closedOne ∈ s) ∧
      (openThree ∈ s → closedZero ∈ s ∧ closedOne ∈ s) := by
  rw [← isOpen_compl_iff, isOpen_iff]; simp only [Set.mem_compl_iff]; tauto

/-- Bundled `TopCat` object underlying `PseudocircleFour`. -/
abbrev topObj : TopCat.{0} := TopCat.of PseudocircleFour

/-- The open singleton $\{2\} \subseteq P_4$. -/
@[expose] def openSingletonTwo : Opens PseudocircleFour := ⟨{openTwo}, by simp [isOpen_iff]⟩

theorem openSingletonTwo_def : openSingletonTwo = ⟨{openTwo}, by simp [isOpen_iff]⟩ := rfl

@[simp, grind =] theorem mem_openSingletonTwo_iff (x : PseudocircleFour) :
    x ∈ openSingletonTwo ↔ x = openTwo := Iff.rfl

/-- The open singleton $\{3\} \subseteq P_4$. -/
@[expose] def openSingletonThree : Opens PseudocircleFour := ⟨{openThree}, by simp [isOpen_iff]⟩

theorem openSingletonThree_def : openSingletonThree = ⟨{openThree}, by simp [isOpen_iff]⟩ := rfl

@[simp, grind =] theorem mem_openSingletonThree_iff (x : PseudocircleFour) :
    x ∈ openSingletonThree ↔ x = openThree := Iff.rfl

/-- The two-point discrete open overlap $\{2, 3\} \subseteq P_4$. -/
@[expose] def openPairTwoThree : Opens PseudocircleFour :=
  ⟨{openTwo, openThree}, by simp [isOpen_iff]⟩

theorem openPairTwoThree_def :
    openPairTwoThree = ⟨{openTwo, openThree}, by simp [isOpen_iff]⟩ := rfl

@[simp, grind =] theorem mem_openPairTwoThree_iff (x : PseudocircleFour) :
    x ∈ openPairTwoThree ↔ x = openTwo ∨ x = openThree := Iff.rfl

/-- The first open arc $U_0 = \{0, 2, 3\} \subseteq P_4$, minimal open neighborhood of $0$. -/
@[expose] def upperArcZero : Opens PseudocircleFour :=
  ⟨{closedZero, openTwo, openThree}, by simp [isOpen_iff]⟩

theorem upperArcZero_def :
    upperArcZero = ⟨{closedZero, openTwo, openThree}, by simp [isOpen_iff]⟩ := rfl

@[simp, grind =] theorem mem_upperArcZero_iff (x : PseudocircleFour) :
    x ∈ upperArcZero ↔ x = closedZero ∨ x = openTwo ∨ x = openThree := Iff.rfl

/-- The second open arc $U_1 = \{1, 2, 3\} \subseteq P_4$, minimal open neighborhood of $1$. -/
@[expose] def lowerArcOne : Opens PseudocircleFour :=
  ⟨{closedOne, openTwo, openThree}, by simp [isOpen_iff]⟩

theorem lowerArcOne_def :
    lowerArcOne = ⟨{closedOne, openTwo, openThree}, by simp [isOpen_iff]⟩ := rfl

@[simp, grind =] theorem mem_lowerArcOne_iff (x : PseudocircleFour) :
    x ∈ lowerArcOne ↔ x = closedOne ∨ x = openTwo ∨ x = openThree := Iff.rfl

/-- `PseudocircleFour` is a $T_0$ space. -/
instance instT0Space : T0Space PseudocircleFour :=
  ⟨fun x y h ↦ by
    cases x <;> cases y
    all_goals first
      | rfl
      | exfalso
        have h2 := h.mem_open_iff openSingletonTwo.isOpen
        have h3 := h.mem_open_iff openSingletonThree.isOpen
        have h0 := h.mem_open_iff upperArcZero.isOpen
        simp [openSingletonTwo_def, openSingletonThree_def, upperArcZero_def] at h2 h3 h0⟩

/-- `PseudocircleFour` is a connected topological space. -/
instance instConnectedSpace : ConnectedSpace PseudocircleFour where
  isPreconnected_univ u v hu hv hcov := fun ⟨x, _, hxu⟩ ⟨y, _, hyv⟩ ↦ by
    rcases hcov (Set.mem_univ closedZero) with h0u | h0v
    · have h23u := ((isOpen_iff u).1 hu).1 h0u
      cases y <;> first
        | exact ⟨openTwo, trivial, h23u.1, ((isOpen_iff v).1 hv).1 hyv |>.1⟩
        | exact ⟨openTwo, trivial, h23u.1, ((isOpen_iff v).1 hv).2 hyv |>.1⟩
        | exact ⟨openTwo, trivial, h23u.1, hyv⟩
        | exact ⟨openThree, trivial, h23u.2, hyv⟩
    · have h23v := ((isOpen_iff v).1 hv).1 h0v
      cases x <;> first
        | exact ⟨openTwo, trivial, ((isOpen_iff u).1 hu).1 hxu |>.1, h23v.1⟩
        | exact ⟨openTwo, trivial, ((isOpen_iff u).1 hu).2 hxu |>.1, h23v.1⟩
        | exact ⟨openTwo, trivial, hxu, h23v.1⟩
        | exact ⟨openThree, trivial, hxu, h23v.2⟩
  toNonempty := ⟨closedZero⟩

/-- Being finite, `PseudocircleFour` is a Noetherian topological space. -/
instance instNoetherianSpace : NoetherianSpace PseudocircleFour := inferInstance

/-- Complete classification of the seven open subsets of `PseudocircleFour`. -/
theorem open_eq_cases (U : Opens topObj) :
    U = ⊥ ∨ U = openSingletonTwo ∨ U = openSingletonThree ∨ U = openPairTwoThree ∨
      U = upperArcZero ∨ U = lowerArcOne ∨ U = ⊤ := by
  have hU := (isOpen_iff U).1 U.isOpen
  by_cases h0 : closedZero ∈ U <;> by_cases h1 : closedOne ∈ U
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (by ext x; cases x <;> simp [h0, h1, (hU.1 h0).1, (hU.1 h0).2]))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      (by ext x; cases x <;> simp [h0, h1, (hU.1 h0).1, (hU.1 h0).2])))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      (by ext x; cases x <;> simp [h0, h1, (hU.2 h1).1, (hU.2 h1).2]))))))
  · by_cases h2 : openTwo ∈ U <;> by_cases h3 : openThree ∈ U <;>
      [exact Or.inr (Or.inr (Or.inr (Or.inl (by ext x; cases x <;> simp [h0, h1, h2, h3]))));
       exact Or.inr (Or.inl (by ext x; cases x <;> simp [h0, h1, h2, h3]));
       exact Or.inr (Or.inr (Or.inl (by ext x; cases x <;> simp [h0, h1, h2, h3])));
       exact Or.inl (by ext x; cases x <;> simp [h0, h1, h2, h3])]

private lemma closure_singleton_eq {p : PseudocircleFour} (hp : p = openTwo ∨ p = openThree)
    (hmin : ∀ u : Set PseudocircleFour, IsOpen u →
      (closedZero ∈ u → p ∈ u) ∧ (closedOne ∈ u → p ∈ u)) :
    closure ({p} : Set PseudocircleFour) = {closedZero, closedOne, p} := by
  refine Set.Subset.antisymm
    (closure_minimal (by simp) (by rcases hp with rfl | rfl <;> simp [isClosed_iff])) fun x hx ↦
    mem_closure_iff.2 fun u hu hxu ↦ ⟨p, ?_, rfl⟩
  rcases hx with rfl | rfl | rfl <;>
    [exact (hmin u hu).1 hxu; exact (hmin u hu).2 hxu; exact hxu]

/-- Exact classification of the irreducible closed subsets of `PseudocircleFour`: $\{0\}$, $\{1\}$,
$\overline{\{2\}} = \{0, 1, 2\}$, and $\overline{\{3\}} = \{0, 1, 3\}$. -/
theorem irreducibleClosed_iff (s : Set PseudocircleFour) :
    (IsClosed s ∧ IsIrreducible s) ↔
      s = {closedZero} ∨ s = {closedOne} ∨
        s = {closedZero, closedOne, openTwo} ∨ s = {closedZero, closedOne, openThree} := by
  constructor
  · rintro ⟨hsC, hsI⟩; have hZ := (isClosed_iff s).1 hsC
    by_cases h2 : openTwo ∈ s <;> by_cases h3 : openThree ∈ s
    · obtain ⟨_, -, hw2, hw3⟩ := hsI.isPreirreducible
        {openTwo} {openThree} (by simp [isOpen_iff]) (by simp [isOpen_iff])
        ⟨openTwo, h2, rfl⟩ ⟨openThree, h3, rfl⟩
      exact absurd (hw2.symm.trans hw3) (by decide)
    · have ⟨h0, h1⟩ := hZ.1 h2
      exact Or.inr (Or.inr (Or.inl (by ext x; cases x <;> simp [h0, h1, h2, h3])))
    · have ⟨h0, h1⟩ := hZ.2 h3
      exact Or.inr (Or.inr (Or.inr (by ext x; cases x <;> simp [h0, h1, h2, h3])))
    · by_cases h0 : closedZero ∈ s <;> by_cases h1 : closedOne ∈ s
      · obtain ⟨w, _, _, _⟩ := hsI.isPreirreducible
          {closedZero, openTwo, openThree} {closedOne, openTwo, openThree}
          (by simp [isOpen_iff]) (by simp [isOpen_iff])
          ⟨closedZero, h0, by simp⟩ ⟨closedOne, h1, by simp⟩
        cases w <;> simp_all
      · exact Or.inl (by ext x; cases x <;> simp [h0, h1, h2, h3])
      · exact Or.inr (Or.inl (by ext x; cases x <;> simp [h0, h1, h2, h3]))
      · obtain ⟨x, _⟩ := hsI.nonempty; cases x <;> simp_all
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨by simp [isClosed_iff], isIrreducible_singleton⟩
    · exact ⟨by simp [isClosed_iff], isIrreducible_singleton⟩
    · rw [← closure_singleton_eq (Or.inl rfl) fun u hu ↦
        ⟨fun h ↦ (((isOpen_iff u).1 hu).1 h).1, fun h ↦ (((isOpen_iff u).1 hu).2 h).1⟩]
      exact ⟨isClosed_closure, isIrreducible_singleton.closure⟩
    · rw [← closure_singleton_eq (Or.inr rfl) fun u hu ↦
        ⟨fun h ↦ (((isOpen_iff u).1 hu).1 h).2, fun h ↦ (((isOpen_iff u).1 hu).2 h).2⟩]
      exact ⟨isClosed_closure, isIrreducible_singleton.closure⟩

private lemma le_of_irreducible_subset {W Z : IrreducibleCloseds PseudocircleFour} (h : W ≤ Z)
    {S : Set PseudocircleFour} (hZ : (Z : Set PseudocircleFour) = S)
    {x : PseudocircleFour} (hxS : x ∉ S)
    (himp : ∀ T : Set PseudocircleFour,
      (T = {closedZero} ∨ T = {closedOne} ∨ T = {closedZero, closedOne, openTwo} ∨
        T = {closedZero, closedOne, openThree}) → T ≠ S → x ∈ T) : Z ≤ W := by
  rcases (irreducibleClosed_iff W).1 ⟨W.isClosed, W.isIrreducible⟩ with hW | hW | hW | hW
  all_goals
    by_cases hWS : (W : Set PseudocircleFour) = S
    · exact (IrreducibleCloseds.ext (hZ.trans hWS.symm)).le
    · exact absurd (hZ ▸ h (himp W (by simp [hW]) hWS)) hxS

private lemma ge_of_irreducible_superset {W Z : IrreducibleCloseds PseudocircleFour} (h : Z ≤ W)
    {S : Set PseudocircleFour} (hZ : (Z : Set PseudocircleFour) = S)
    {x : PseudocircleFour} (hxS : x ∈ S)
    (himp : ∀ T : Set PseudocircleFour,
      (T = {closedZero} ∨ T = {closedOne} ∨ T = {closedZero, closedOne, openTwo} ∨
        T = {closedZero, closedOne, openThree}) → T ≠ S → x ∉ T) : W ≤ Z := by
  rcases (irreducibleClosed_iff W).1 ⟨W.isClosed, W.isIrreducible⟩ with hW | hW | hW | hW
  all_goals
    by_cases hWS : (W : Set PseudocircleFour) = S
    · exact (IrreducibleCloseds.ext (hWS.trans hZ.symm)).le
    · have hxZ : x ∈ (Z : Set PseudocircleFour) := by rwa [hZ]
      exact absurd (h hxZ) (himp W (by simp [hW]) hWS)

/-- The topological Krull dimension of `PseudocircleFour` equals $1$. -/
theorem topologicalKrullDim_eq_one : topologicalKrullDim PseudocircleFour = 1 := by
  refine le_antisymm ?_ ?_
  · rw [topologicalKrullDim, Order.krullDim_le_one_iff]; intro Z
    rcases (irreducibleClosed_iff Z).1 ⟨Z.isClosed, Z.isIrreducible⟩ with h | h | h | h
    · exact Or.inl fun W hWZ ↦ le_of_irreducible_subset hWZ h (x := closedOne) (by simp)
        (by rintro _ (rfl | rfl | rfl | rfl) hne <;> simp_all)
    · exact Or.inl fun W hWZ ↦ le_of_irreducible_subset hWZ h (x := closedZero) (by simp)
        (by rintro _ (rfl | rfl | rfl | rfl) hne <;> simp_all)
    · exact Or.inr fun W hZW ↦ ge_of_irreducible_superset hZW h (x := openTwo) (by simp)
        (by rintro _ (rfl | rfl | rfl | rfl) hne <;> simp_all)
    · exact Or.inr fun W hZW ↦ ge_of_irreducible_superset hZW h (x := openThree) (by simp)
        (by rintro _ (rfl | rfl | rfl | rfl) hne <;> simp_all)
  · have hz₂ := (irreducibleClosed_iff _).2 (Or.inr (Or.inr (Or.inl rfl)))
    let z₀ : IrreducibleCloseds PseudocircleFour :=
      ⟨{closedZero}, isIrreducible_singleton, by simp [isClosed_iff]⟩
    let z₂ : IrreducibleCloseds PseudocircleFour := ⟨{closedZero, closedOne, openTwo}, hz₂.2, hz₂.1⟩
    have hz : z₀ < z₂ := lt_of_le_of_ne
      (fun x hx ↦ by
        change x ∈ ({closedZero, closedOne, openTwo} : Set _); simp [show x = _ from hx])
      fun h ↦ by
        have heq : ({closedZero} : Set PseudocircleFour) = {closedZero, closedOne, openTwo} :=
          congrArg SetLike.coe h
        have : openTwo ∈ ({closedZero} : Set PseudocircleFour) := by rw [heq]; simp
        simp at this
    let p : LTSeries (IrreducibleCloseds PseudocircleFour) :=
      { length := 1, toFun := ![z₀, z₂], step := fun i ↦ by fin_cases i; exact hz }
    exact p.length_le_krullDim

private lemma upperArcZero_minimal :
    ∀ W : Opens topObj, (closedZero : topObj) ∈ W → upperArcZero ≤ W := fun W hW x hx ↦ by
  have ⟨h2, h3⟩ := ((isOpen_iff W).1 W.isOpen).1 hW
  rcases (mem_upperArcZero_iff x).1 hx with rfl | rfl | rfl <;> assumption

private lemma lowerArcOne_minimal :
    ∀ W : Opens topObj, (closedOne : topObj) ∈ W → lowerArcOne ≤ W := fun W hW x hx ↦ by
  have ⟨h2, h3⟩ := ((isOpen_iff W).1 W.isOpen).2 hW
  rcases (mem_lowerArcOne_iff x).1 hx with rfl | rfl | rfl <;> assumption

/-- Section evaluation $\Gamma(U_0, -)$ over the upper arc $U_0 \subseteq P_4$ is exact. -/
instance instPreservesHomologyEvaluationUpperArcZero :
    (sheafToPresheaf (Opens.grothendieckTopology topObj) AddCommGrpCat.{0} ⋙
      (evaluation (Opens topObj)ᵒᵖ AddCommGrpCat.{0}).obj (op upperArcZero)).PreservesHomology :=
  PaperLib.TopCat.Sheaf.preservesHomology_evaluation_of_minimal (x := (closedZero : topObj))
    (by simp) upperArcZero_minimal

/-- Section evaluation $\Gamma(U_1, -)$ over the lower arc $U_1 \subseteq P_4$ is exact. -/
instance instPreservesHomologyEvaluationLowerArcOne :
    (sheafToPresheaf (Opens.grothendieckTopology topObj) AddCommGrpCat.{0} ⋙
      (evaluation (Opens topObj)ᵒᵖ AddCommGrpCat.{0}).obj (op lowerArcOne)).PreservesHomology :=
  PaperLib.TopCat.Sheaf.preservesHomology_evaluation_of_minimal (x := (closedOne : topObj))
    (by simp) lowerArcOne_minimal

/-- Every abelian sheaf $F$ on `PseudocircleFour` is acyclic over $U_0$: $H^{k+1}(U_0, F) = 0$. -/
theorem subsingleton_H'_succ_upperArcZero (k : ℕ) (F : topObj.Sheaf AddCommGrpCat.{0}) :
    Subsingleton (F.H' (k + 1) upperArcZero) :=
  PaperLib.CategoryTheory.Sheaf.subsingleton_H'_succ_of_minimal (by simp) upperArcZero_minimal k F

/-- Every abelian sheaf $F$ on `PseudocircleFour` is acyclic over $U_1$: $H^{k+1}(U_1, F) = 0$. -/
theorem subsingleton_H'_succ_lowerArcOne (k : ℕ) (F : topObj.Sheaf AddCommGrpCat.{0}) :
    Subsingleton (F.H' (k + 1) lowerArcOne) :=
  PaperLib.CategoryTheory.Sheaf.subsingleton_H'_succ_of_minimal (by simp) lowerArcOne_minimal k F

private lemma subsingleton_H'_succ_openPairTwoThree (k : ℕ) (F : topObj.Sheaf AddCommGrpCat.{0}) :
    Subsingleton (F.H' (k + 1) openPairTwoThree) := by
  let S := _root_.Opens.mayerVietorisSquare openSingletonTwo openSingletonThree
  have h1 : Subsingleton (F.H' k S.X₁) := by
    rw [show S.X₁ = ⊥ by ext x; cases x <;> simp [S]]
    exact PaperLib.CategoryTheory.Sheaf.subsingleton_H'_bot k F
  have h2 := PaperLib.CategoryTheory.Sheaf.subsingleton_H'_succ_of_minimal (U := openSingletonTwo)
    (x := (openTwo : topObj)) (by simp)
    (fun _ hW x hx ↦ ((mem_openSingletonTwo_iff x).1 hx) ▸ hW) k F
  have h3 := PaperLib.CategoryTheory.Sheaf.subsingleton_H'_succ_of_minimal (U := openSingletonThree)
    (x := (openThree : topObj)) (by simp)
    (fun _ hW x hx ↦ ((mem_openSingletonThree_iff x).1 hx) ▸ hW) k F
  have h4 := S.subsingleton_H'_X₄ F k (k + 1) rfl h1 h2 h3
  rwa [show S.X₄ = openPairTwoThree by ext x; cases x <;> simp [S]] at h4

private lemma upperArcZero_sup_lowerArcOne : upperArcZero ⊔ lowerArcOne = ⊤ := by
  ext x; cases x <;> simp

private lemma upperArcZero_inf_lowerArcOne : upperArcZero ⊓ lowerArcOne = openPairTwoThree := by
  ext x; cases x <;> simp

/-- `PseudocircleFour` has local sheaf cohomological dimension at most $1$. -/
theorem hasLocalSheafCohomologicalDimLE_one :
    PaperLib.TopCat.HasLocalSheafCohomologicalDimLE topObj 1 := by
  intro n hn U F; obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [show 1 + 1 + k = (k + 1) + 1 by omega]
  rcases open_eq_cases U with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact PaperLib.CategoryTheory.Sheaf.subsingleton_H'_bot ((k + 1) + 1) F
  · exact PaperLib.CategoryTheory.Sheaf.subsingleton_H'_succ_of_minimal
      (x := (openTwo : topObj)) (by simp)
      (fun _ hW x hx ↦ ((mem_openSingletonTwo_iff x).1 hx) ▸ hW) (k + 1) F
  · exact PaperLib.CategoryTheory.Sheaf.subsingleton_H'_succ_of_minimal
      (x := (openThree : topObj)) (by simp)
      (fun _ hW x hx ↦ ((mem_openSingletonThree_iff x).1 hx) ▸ hW) (k + 1) F
  · exact subsingleton_H'_succ_openPairTwoThree (k + 1) F
  · exact subsingleton_H'_succ_upperArcZero (k + 1) F
  · exact subsingleton_H'_succ_lowerArcOne (k + 1) F
  · let S := _root_.Opens.mayerVietorisSquare upperArcZero lowerArcOne
    have h1 : Subsingleton (F.H' (k + 1) S.X₁) := by
      rw [show S.X₁ = openPairTwoThree from upperArcZero_inf_lowerArcOne]
      exact subsingleton_H'_succ_openPairTwoThree k F
    have h4 := S.subsingleton_H'_X₄ F (k + 1) ((k + 1) + 1) rfl h1
      (subsingleton_H'_succ_upperArcZero (k + 1) F) (subsingleton_H'_succ_lowerArcOne (k + 1) F)
    rwa [show S.X₄ = ⊤ from upperArcZero_sup_lowerArcOne] at h4

/-- `PseudocircleFour` has global sheaf cohomological dimension at most $1$. -/
theorem hasSheafCohomologicalDimLE_one : PaperLib.TopCat.HasSheafCohomologicalDimLE topObj 1 := by
  rw [← PaperLib.TopCat.sheafCohomologicalDim_le_natCast_iff]
  exact (PaperLib.TopCat.sheafCohomologicalDim_le_localSheafCohomologicalDim topObj).trans
    ((PaperLib.TopCat.localSheafCohomologicalDim_le_natCast_iff topObj 1).2
      hasLocalSheafCohomologicalDimLE_one)

/-- Global sheaf cohomology $H^{k+2}(P_4, F)$ vanishes for all $k \ge 0$. -/
theorem subsingleton_H_add_two (k : ℕ) (F : topObj.Sheaf AddCommGrpCat.{0}) :
    Subsingleton (_root_.CategoryTheory.Sheaf.H.{0} F (k + 2)) :=
  hasSheafCohomologicalDimLE_one (k + 2) (by omega) F

private lemma preconnected_arc {W : Opens topObj} {p : PseudocircleFour}
    (hpW : p ∈ W) (ho₂W : openTwo ∈ W) (ho₃W : openThree ∈ W)
    (hminW : ∀ U : Set PseudocircleFour, IsOpen U → p ∈ U → openTwo ∈ U ∧ openThree ∈ U)
    (hpts : ∀ z : PseudocircleFour, z ∈ W → z = p ∨ z = openTwo ∨ z = openThree) :
    PreconnectedSpace ↥W :=
  ⟨fun u v hu hv hcov ⟨⟨x, hxW⟩, _, hxu⟩ ⟨⟨y, hyW⟩, _, hyv⟩ ↦ by
    obtain ⟨U, hU, rfl⟩ := isOpen_induced_iff.1 hu
    obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.1 hv
    rcases hcov (Set.mem_univ (⟨p, hpW⟩ : ↥W)) with hpU | hpV
    · have h23U := hminW U hU hpU
      rcases hpts y hyW with rfl | rfl | rfl <;>
        [exact ⟨⟨openTwo, ho₂W⟩, trivial, h23U.1, (hminW V hV hyv).1⟩;
         exact ⟨⟨openTwo, ho₂W⟩, trivial, h23U.1, hyv⟩;
         exact ⟨⟨openThree, ho₃W⟩, trivial, h23U.2, hyv⟩]
    · have h23V := hminW V hV hpV
      rcases hpts x hxW with rfl | rfl | rfl <;>
        [exact ⟨⟨openTwo, ho₂W⟩, trivial, (hminW U hU hxu).1, h23V.1⟩;
         exact ⟨⟨openTwo, ho₂W⟩, trivial, hxu, h23V.1⟩;
         exact ⟨⟨openThree, ho₃W⟩, trivial, hxu, h23V.2⟩]⟩

/-- The upper open arc $U_0 = \{0, 2, 3\}$ is preconnected. -/
instance instPreconnectedSpaceUpperArcZero : PreconnectedSpace ↥upperArcZero :=
  preconnected_arc (p := closedZero) (by simp) (by simp) (by simp)
    (fun U hU hp ↦ ((isOpen_iff U).1 hU).1 hp) (fun z hz ↦ (mem_upperArcZero_iff z).1 hz)

/-- The lower open arc $U_1 = \{1, 2, 3\}$ is preconnected. -/
instance instPreconnectedSpaceLowerArcOne : PreconnectedSpace ↥lowerArcOne :=
  preconnected_arc (p := closedOne) (by simp) (by simp) (by simp)
    (fun U hU hp ↦ ((isOpen_iff U).1 hU).2 hp) (fun z hz ↦ (mem_lowerArcOne_iff z).1 hz)

/-- The open overlap $\{2, 3\}$ carries the discrete subspace topology. -/
instance instDiscreteTopologyOpenPairTwoThree : DiscreteTopology ↥openPairTwoThree := by
  rw [discreteTopology_iff_isOpen_singleton]; rintro ⟨x, hx⟩; rw [isOpen_induced_iff]
  rcases (mem_openPairTwoThree_iff x).1 hx with rfl | rfl
  · exact ⟨{openTwo}, by simp [isOpen_iff], by ext ⟨y, _⟩; cases y <;> simp⟩
  · exact ⟨{openThree}, by simp [isOpen_iff], by ext ⟨y, _⟩; cases y <;> simp⟩

/-- The constant integral sheaf $\mathbb{Z}_{P_4}$ of locally constant $\mathbb{Z}$-valued
functions on `PseudocircleFour`. -/
@[expose] noncomputable def constZSheaf : topObj.Sheaf AddCommGrpCat.{0} :=
  (sheafCompose (Opens.grothendieckTopology topObj)
    (forget₂ RingCat.{0} AddCommGrpCat.{0})).obj
      (_root_.TopCat.locallyConstantRingCatSheaf topObj ℤ)

theorem constZSheaf_def :
    constZSheaf = (sheafCompose (Opens.grothendieckTopology topObj)
      (forget₂ RingCat.{0} AddCommGrpCat.{0})).obj
        (_root_.TopCat.locallyConstantRingCatSheaf topObj ℤ) := rfl

private noncomputable abbrev mvSquareArcs :
    (Opens.grothendieckTopology topObj).MayerVietorisSquare :=
  _root_.Opens.mayerVietorisSquare upperArcZero lowerArcOne

private lemma mem_inter_openTwo : openTwo ∈ upperArcZero ⊓ lowerArcOne := by simp

private lemma mem_inter_openThree : openThree ∈ upperArcZero ⊓ lowerArcOne := by simp

private noncomputable def overlapSectionsEquiv :
    constZSheaf.obj.obj (op mvSquareArcs.X₁) ≃+
      LocallyConstant ↥(upperArcZero ⊓ lowerArcOne) ℤ :=
  AddEquiv.refl (LocallyConstant ↥(upperArcZero ⊓ lowerArcOne) ℤ)

private noncomputable def diffEvalHom : constZSheaf.obj.obj (op mvSquareArcs.X₁) →+ ℤ :=
  ((LocallyConstant.evalRingHom (X := ↥(upperArcZero ⊓ lowerArcOne)) (Y := ℤ)
      ⟨openTwo, mem_inter_openTwo⟩).toAddMonoidHom -
    (LocallyConstant.evalRingHom (X := ↥(upperArcZero ⊓ lowerArcOne)) (Y := ℤ)
      ⟨openThree, mem_inter_openThree⟩).toAddMonoidHom).comp overlapSectionsEquiv.toAddMonoidHom

private lemma diffEvalHom_apply (f : constZSheaf.obj.obj (op mvSquareArcs.X₁)) :
    diffEvalHom f = (overlapSectionsEquiv f) ⟨openTwo, mem_inter_openTwo⟩ -
      (overlapSectionsEquiv f) ⟨openThree, mem_inter_openThree⟩ := by simp [diffEvalHom]

private lemma ker_diffEvalHom_eq_range :
    diffEvalHom.ker = (mayerVietorisSectionsDifference mvSquareArcs constZSheaf).range := by
  ext f; rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_range]; constructor
  · intro hf; rw [diffEvalHom_apply, sub_eq_zero] at hf
    let a : ℤ := (overlapSectionsEquiv f) ⟨openTwo, mem_inter_openTwo⟩
    let s₂ : constZSheaf.obj.obj (op mvSquareArcs.X₂) :=
      (LocallyConstant.const ↥upperArcZero a : LocallyConstant ↥upperArcZero ℤ)
    refine ⟨(s₂, 0), overlapSectionsEquiv.injective ?_⟩
    rw [mayerVietorisSectionsDifference_apply, map_sub]
    have hmap₂ : overlapSectionsEquiv (constZSheaf.obj.map mvSquareArcs.f₁₂.op s₂) =
        LocallyConstant.const ↥(upperArcZero ⊓ lowerArcOne) a := by ext ⟨_, _⟩; rfl
    rw [hmap₂, show overlapSectionsEquiv (constZSheaf.obj.map mvSquareArcs.f₁₃.op 0) = 0 from
      map_zero _, sub_zero]
    ext ⟨x, hx⟩; rw [LocallyConstant.coe_const, Function.const_apply]
    cases x <;> [simp at hx; simp at hx; rfl; exact hf]
  · rintro ⟨⟨s₂, s₃⟩, rfl⟩
    rw [mayerVietorisSectionsDifference_apply, diffEvalHom_apply, map_sub]
    let s₂' : LocallyConstant ↥upperArcZero ℤ := s₂
    let s₃' : LocallyConstant ↥lowerArcOne ℤ := s₃
    have hs₂ : s₂' ⟨openTwo, by simp⟩ = s₂' ⟨openThree, by simp⟩ :=
      s₂'.isLocallyConstant.apply_eq_of_preconnectedSpace _ _
    have hs₃ : s₃' ⟨openTwo, by simp⟩ = s₃' ⟨openThree, by simp⟩ :=
      s₃'.isLocallyConstant.apply_eq_of_preconnectedSpace _ _
    change (s₂' ⟨openTwo, by simp⟩ - s₃' ⟨openTwo, by simp⟩) -
      (s₂' ⟨openThree, by simp⟩ - s₃' ⟨openThree, by simp⟩) = 0
    omega

private def indicatorOpenTwo (n : ℤ) : LocallyConstant ↥(upperArcZero ⊓ lowerArcOne) ℤ where
  toFun x := if x.1 = openTwo then n else 0
  isLocallyConstant := by
    have : DiscreteTopology ↥(upperArcZero ⊓ lowerArcOne) := by
      rw [upperArcZero_inf_lowerArcOne]; infer_instance
    exact IsLocallyConstant.of_discrete _

private lemma rightInverse_diffEvalHom :
    Function.RightInverse (fun n : ℤ ↦ overlapSectionsEquiv.symm (indicatorOpenTwo n))
      diffEvalHom := fun n ↦ by
  rw [diffEvalHom_apply, AddEquiv.apply_symm_apply]; dsimp [indicatorOpenTwo]; simp

/-- Mayer–Vietoris computation of $H^1(P_4, \mathbb{Z}_{P_4}) \simeq_+ \mathbb{Z}$ on $P_4$. -/
noncomputable def h1ConstZAddEquivInt :
    _root_.CategoryTheory.Sheaf.H.{0} constZSheaf 1 ≃+ ℤ :=
  (((constZSheaf.cohomologyPresheaf 1).mapIso
      (eqToIso upperArcZero_sup_lowerArcOne).op).symm.addCommGroupIsoToAddEquiv.trans
    (constZSheaf.cohomologyPresheafObjIsoH 1 isTerminalTop).addCommGroupIsoToAddEquiv).symm.trans
    ((mayerVietorisSectionsQuotientEquiv mvSquareArcs constZSheaf
      (subsingleton_H'_succ_upperArcZero 0 constZSheaf)
      (subsingleton_H'_succ_lowerArcOne 0 constZSheaf)).symm.trans
      ((QuotientAddGroup.quotientAddEquivOfEq ker_diffEvalHom_eq_range.symm).trans
        (QuotientAddGroup.quotientKerEquivOfRightInverse diffEvalHom _ rightInverse_diffEvalHom)))

/-- The first global sheaf cohomology group $H^1(P_4, \mathbb{Z}_{P_4})$ is nontrivial. -/
theorem nontrivial_h1_constZSheaf : Nontrivial (_root_.CategoryTheory.Sheaf.H.{0} constZSheaf 1) :=
  h1ConstZAddEquivInt.symm.injective.nontrivial

/-- `PseudocircleFour` does not have global sheaf cohomological dimension at most $0$. -/
theorem not_hasSheafCohomologicalDimLE_zero :
    ¬ PaperLib.TopCat.HasSheafCohomologicalDimLE topObj 0 := fun h0 ↦
  have := nontrivial_h1_constZSheaf
  not_subsingleton (_root_.CategoryTheory.Sheaf.H.{0} constZSheaf 1) (h0 1 le_rfl constZSheaf)

/-- The global sheaf cohomological dimension of McCord's pseudocircle equals $1$. -/
theorem sheafCohomologicalDim_eq_one : PaperLib.TopCat.sheafCohomologicalDim topObj = 1 := by
  refine le_antisymm
    ((PaperLib.TopCat.sheafCohomologicalDim_le_natCast_iff topObj 1).2
      hasSheafCohomologicalDimLE_one) ?_
  rw [← not_lt, show (1 : WithBot ℕ∞) = (0 : ℕ) + 1 from rfl, ENat.WithBot.lt_add_one_iff,
    PaperLib.TopCat.sheafCohomologicalDim_le_natCast_iff]
  exact not_hasSheafCohomologicalDimLE_zero

/-- The local sheaf cohomological dimension of McCord's pseudocircle equals $1$. -/
theorem localSheafCohomologicalDim_eq_one :
    PaperLib.TopCat.localSheafCohomologicalDim topObj = 1 := by
  refine le_antisymm ((PaperLib.TopCat.localSheafCohomologicalDim_le_natCast_iff topObj 1).2
    hasLocalSheafCohomologicalDimLE_one) ?_
  rw [← sheafCohomologicalDim_eq_one]
  exact PaperLib.TopCat.sheafCohomologicalDim_le_localSheafCohomologicalDim topObj

/-- Sharpness in dimension $1$: $\mathrm{cd}(P_4) = \dim_{\mathrm{Krull}}(P_4)$. -/
theorem sheafCohomologicalDim_eq_topologicalKrullDim :
    PaperLib.TopCat.sheafCohomologicalDim topObj = topologicalKrullDim PseudocircleFour :=
  sheafCohomologicalDim_eq_one.trans topologicalKrullDim_eq_one.symm

/-- Complete sharpness summary on $P_4$. -/
theorem dimension_sharpness_summary :
    PaperLib.TopCat.sheafCohomologicalDim topObj = 1 ∧
      PaperLib.TopCat.localSheafCohomologicalDim topObj = 1 ∧
      topologicalKrullDim PseudocircleFour = 1 :=
  ⟨sheafCohomologicalDim_eq_one, localSheafCohomologicalDim_eq_one, topologicalKrullDim_eq_one⟩

end PseudocircleFour

end PaperLib.TopologicalSpace
