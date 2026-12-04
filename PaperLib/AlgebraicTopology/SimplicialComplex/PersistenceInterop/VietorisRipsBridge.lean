/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicTopology.PersistentHomology.StabilityInterop.InterleavingBottleneckBridge
public import PaperLib.AlgebraicTopology.PersistentHomology.VietorisRips
public import PaperLib.AlgebraicTopology.SimplicialComplex.ContiguityHomology
public import PaperLib.AlgebraicTopology.SimplicialComplex.MetricComplex
public import TauCeti.AlgebraicTopology.SimplicialComplex.Acyclic
public import TauCeti.AlgebraicTopology.SimplicialComplex.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.ChainComplex
public import TauCeti.AlgebraicTopology.SimplicialComplex.Collapse.Basic

/-!
# Vietoris--Rips Filtered Chain Complexes, Simplicial Collapse, and Metric Interleaving Bridges

Constructs the filtered `TauCeti.orderedSimplicialChainComplex` persistence diagram functor on
monotone `PreAbstractSimplicialComplex` and `VietorisRips` metric filtrations, proves homology
invariance of elementary and multi-step simplicial collapses (`ElementaryCollapsesTo`,
`CollapsesTo`, `Collapsible`) via explicit ordered chain retractions and homotopies alongside cone
exactness, establishes the flag property, $L^\infty$ equality, and multiplicative De Silva--Ghrist
Čech--Vietoris--Rips interleaving, and proves Chazal--de Silva--Oudot correspondence stability for
Vietoris--Rips persistent homology and bottleneck distance.

## Main declarations
* `precomplexChainDiagram`, `vietorisRipsChainDiagram`, `vietorisRipsChainHomologyDiagramIso`,
  `vietorisRips_to_tauCetiSimplicialFiltration`: filtered ordered chain-complex persistence functor
  and natural identification with `precomplexHomologyDiagram`.
* `elementaryCollapse_isIso_precomplexHomologyMap`,
  `simplicialCollapse_isIso_precomplexHomologyMap`,
  `simplicialCollapse_preserves_chainHomology`, `collapsible_vanishing_higher_homology`,
  `cone_exact_and_augmentation_quasiIso`: simplicial collapse homology invariance and cone
  acyclicity.
* `mem_vietorisRipsComplex_iff_edges`, `cech_eq_vietorisRips_pi_linfty`,
  `vietorisRips_cech_flag_interleaving`: flag characterization, $(\mathbb{R}^d, \|\cdot\|_\infty)$
  Čech--Vietoris--Rips equality, and $\log 2$ persistence interleaving.
* `vietorisRipsOpenFiltration`, `lipschitzCorrespondence_vr_interleaving`,
  `correspondence_vr_bottleneck_le_distortion`: correspondence interleaving and bottleneck bounds.
* `edge_elementaryCollapse_and_cech_vr_witness`: concrete collapse and separation witnesses.
-/

@[expose] public section

noncomputable section

open CategoryTheory Finsupp PaperLib.CategoryTheory
open scoped NNReal ENNReal

namespace AlgebraicTopology.SimplicialComplex.PersistenceInterop

universe u v

/-! ### 1. Filtered `TauCeti.orderedSimplicialChainComplex` Persistence Functor -/

section FilteredChainDiagram

open PreAbstractSimplicialComplex

/-- Ordered simplicial chain complex of a precomplex `K` on a linearly ordered vertex type `V`,
defined via its active-vertex abstract simplicial complex `K.vertexComplex`. -/
def precomplexChainComplex (R : Type v) [Ring R]
    {V : Type u} [LinearOrder V] (K : PreAbstractSimplicialComplex V) :
    ChainComplex (ModuleCat.{max u v} R) ℕ :=
  TauCeti.orderedSimplicialChainComplex K.vertexComplex R

/-- Chain map on `precomplexChainComplex` induced by a simplicial map `f : SimplicialMap K L`
between precomplexes on linearly ordered vertex types. -/
def precomplexChainMap (R : Type v) [Ring R]
    {V W : Type u} [LinearOrder V] [LinearOrder W]
    {K : PreAbstractSimplicialComplex V} {L : PreAbstractSimplicialComplex W}
    (f : SimplicialMap K L) :
    precomplexChainComplex R K ⟶ precomplexChainComplex R L :=
  TauCeti.orderedSimplicialChainComplexMap R (castSimplicialMap f.onVertexComplex)

private lemma precomplexChainMap_id (R : Type v) [Ring R]
    {V : Type u} [LinearOrder V] (K : PreAbstractSimplicialComplex V) :
    precomplexChainMap R (SimplicialMap.id K) = 𝟙 (precomplexChainComplex R K) := by
  have hid :
      castSimplicialMap (d₁ := Subtype.instDecidableEq) (d₂ := LinearOrder.toDecidableEq)
        (SimplicialMap.id K).onVertexComplex =
      @SimplicialMap.id K.vertices LinearOrder.toDecidableEq
        K.vertexComplex.toPreAbstractSimplicialComplex :=
    DFunLike.ext _ _ fun _ ↦ by simp
  change TauCeti.orderedSimplicialChainComplexMap R
      (castSimplicialMap (d₁ := Subtype.instDecidableEq) (d₂ := LinearOrder.toDecidableEq)
        (SimplicialMap.id K).onVertexComplex) =
    𝟙 (TauCeti.orderedSimplicialChainComplex K.vertexComplex R)
  rw [hid, TauCeti.orderedSimplicialChainComplexMap_id]

private lemma precomplexChainMap_comp (R : Type v) [Ring R]
    {V W Z : Type u} [LinearOrder V] [LinearOrder W] [LinearOrder Z]
    {K : PreAbstractSimplicialComplex V} {L : PreAbstractSimplicialComplex W}
    {P : PreAbstractSimplicialComplex Z}
    (g : SimplicialMap L P) (f : SimplicialMap K L) :
    precomplexChainMap R (g.comp f) =
      precomplexChainMap R f ≫ precomplexChainMap R g := by
  have hcomp :
      castSimplicialMap (d₁ := Subtype.instDecidableEq) (d₂ := LinearOrder.toDecidableEq)
        (g.comp f).onVertexComplex =
      @SimplicialMap.comp K.vertices L.vertices P.vertices
        LinearOrder.toDecidableEq LinearOrder.toDecidableEq
        K.vertexComplex.toPreAbstractSimplicialComplex
        L.vertexComplex.toPreAbstractSimplicialComplex
        P.vertexComplex.toPreAbstractSimplicialComplex
        (castSimplicialMap (d₁ := Subtype.instDecidableEq) (d₂ := LinearOrder.toDecidableEq)
          g.onVertexComplex)
        (castSimplicialMap (d₁ := Subtype.instDecidableEq) (d₂ := LinearOrder.toDecidableEq)
          f.onVertexComplex) :=
    DFunLike.ext _ _ fun _ ↦ by simp
  change TauCeti.orderedSimplicialChainComplexMap R
      (castSimplicialMap (d₁ := Subtype.instDecidableEq) (d₂ := LinearOrder.toDecidableEq)
        (g.comp f).onVertexComplex) =
    TauCeti.orderedSimplicialChainComplexMap R _ ≫
      TauCeti.orderedSimplicialChainComplexMap R _
  rw [hcomp, TauCeti.orderedSimplicialChainComplexMap_comp]

/-- Order-free ordered simplicial chain complex of `K : PreAbstractSimplicialComplex V`, equipping
`V` internally with `wellOrderLinearOrder V`. -/
def precomplexChainComplexOrderFree (R : Type v) [Ring R]
    {V : Type u} (K : PreAbstractSimplicialComplex V) :
    ChainComplex (ModuleCat.{max u v} R) ℕ :=
  let _ := wellOrderLinearOrder V
  precomplexChainComplex R K

/-- Order-free chain map on `precomplexChainComplexOrderFree` induced by `f : SimplicialMap K L`. -/
def precomplexChainMapOrderFree (R : Type v) [Ring R]
    {V W : Type u} [dW : DecidableEq W]
    {K : PreAbstractSimplicialComplex V} {L : PreAbstractSimplicialComplex W}
    (f : @SimplicialMap V W dW K L) :
    precomplexChainComplexOrderFree R K ⟶ precomplexChainComplexOrderFree R L :=
  let instV := wellOrderLinearOrder V
  let instW := wellOrderLinearOrder W
  @precomplexChainMap R _ V W instV instW K L
    (@castSimplicialMap V W dW instW.toDecidableEq K L f)

private lemma precomplexChainMapOrderFree_id (R : Type v) [Ring R]
    {V : Type u} [dV : DecidableEq V] (K : PreAbstractSimplicialComplex V) :
    precomplexChainMapOrderFree R (SimplicialMap.id K) =
      𝟙 (precomplexChainComplexOrderFree R K) := by
  let instV := wellOrderLinearOrder V
  have hid : @castSimplicialMap V V dV instV.toDecidableEq K K (SimplicialMap.id K) =
      @SimplicialMap.id V instV.toDecidableEq K :=
    DFunLike.ext _ _ fun _ ↦ by simp
  change @precomplexChainMap R _ V V instV instV K K
      (@castSimplicialMap V V dV instV.toDecidableEq K K (SimplicialMap.id K)) =
    𝟙 (@precomplexChainComplex R _ V instV K)
  rw [hid]
  exact @precomplexChainMap_id R _ V instV K

private lemma precomplexChainMapOrderFree_comp (R : Type v) [Ring R]
    {V W Z : Type u} [dW : DecidableEq W] [dZ : DecidableEq Z]
    {K : PreAbstractSimplicialComplex V} {L : PreAbstractSimplicialComplex W}
    {P : PreAbstractSimplicialComplex Z}
    (g : @SimplicialMap W Z dZ L P) (f : @SimplicialMap V W dW K L) :
    precomplexChainMapOrderFree R (g.comp f) =
      precomplexChainMapOrderFree R f ≫ precomplexChainMapOrderFree R g := by
  let instV := wellOrderLinearOrder V
  let instW := wellOrderLinearOrder W
  let instZ := wellOrderLinearOrder Z
  have hcomp : @castSimplicialMap V Z dZ instZ.toDecidableEq K P (g.comp f) =
      @SimplicialMap.comp V W Z instW.toDecidableEq instZ.toDecidableEq K L P
        (@castSimplicialMap W Z dZ instZ.toDecidableEq L P g)
        (@castSimplicialMap V W dW instW.toDecidableEq K L f) :=
    DFunLike.ext _ _ fun _ ↦ by simp
  change @precomplexChainMap R _ V Z instV instZ K P
      (@castSimplicialMap V Z dZ instZ.toDecidableEq K P (g.comp f)) =
    @precomplexChainMap R _ V W instV instW K L
        (@castSimplicialMap V W dW instW.toDecidableEq K L f) ≫
      @precomplexChainMap R _ W Z instW instZ L P
        (@castSimplicialMap W Z dZ instZ.toDecidableEq L P g)
  rw [hcomp]
  exact @precomplexChainMap_comp R _ V W Z instV instW instZ K L P
    (@castSimplicialMap W Z dZ instZ.toDecidableEq L P g)
    (@castSimplicialMap V W dW instW.toDecidableEq K L f)

/-- Order-free filtered `TauCeti.orderedSimplicialChainComplex` diagram over `ℝ` induced by any
monotone `PreAbstractSimplicialComplex` filtration `F : ℝ → PreAbstractSimplicialComplex V`. -/
def precomplexChainDiagram (R : Type v) [Ring R]
    {V : Type u} {F : ℝ → PreAbstractSimplicialComplex V}
    (hF : ∀ {s t : ℝ}, s ≤ t → F s ≤ F t) :
    Preorder.Diagram ℝ (ChainComplex (ModuleCat.{max u v} R) ℕ) where
  obj t := precomplexChainComplexOrderFree R (F t)
  map {t₁ t₂} ht :=
    let _ := wellOrderLinearOrder V
    precomplexChainMapOrderFree R (SimplicialMap.inclusion (hF ht.le))
  map_id t := by
    let instV := wellOrderLinearOrder V
    have hinc : @SimplicialMap.inclusion V (F t) (F t) instV.toDecidableEq (hF (le_refl t)) =
        @SimplicialMap.id V instV.toDecidableEq (F t) :=
      DFunLike.ext _ _ fun _ ↦ by simp
    change @precomplexChainMapOrderFree R _ V V instV.toDecidableEq (F t) (F t)
        (@SimplicialMap.inclusion V (F t) (F t) instV.toDecidableEq (hF (le_refl t))) =
      𝟙 (precomplexChainComplexOrderFree R (F t))
    rw [hinc]
    exact @precomplexChainMapOrderFree_id R _ V instV.toDecidableEq (F t)
  map_comp {t₁ t₂ t₃} h₁₂ h₂₃ := by
    let instV := wellOrderLinearOrder V
    have hinc : @SimplicialMap.inclusion V (F t₁) (F t₃) instV.toDecidableEq
          (hF (h₁₂.le.trans h₂₃.le)) =
        @SimplicialMap.comp V V V instV.toDecidableEq instV.toDecidableEq (F t₁) (F t₂) (F t₃)
          (@SimplicialMap.inclusion V (F t₂) (F t₃) instV.toDecidableEq (hF h₂₃.le))
          (@SimplicialMap.inclusion V (F t₁) (F t₂) instV.toDecidableEq (hF h₁₂.le)) :=
      DFunLike.ext _ _ fun _ ↦ by simp
    change @precomplexChainMapOrderFree R _ V V instV.toDecidableEq (F t₁) (F t₃)
        (@SimplicialMap.inclusion V (F t₁) (F t₃) instV.toDecidableEq
          (hF (h₁₂.le.trans h₂₃.le))) = _ ≫ _
    rw [hinc]
    exact @precomplexChainMapOrderFree_comp R _ V V V instV.toDecidableEq instV.toDecidableEq
      (F t₁) (F t₂) (F t₃)
      (@SimplicialMap.inclusion V (F t₂) (F t₃) instV.toDecidableEq (hF h₂₃.le))
      (@SimplicialMap.inclusion V (F t₁) (F t₂) instV.toDecidableEq (hF h₁₂.le))

/-- Definitional unfolding of `precomplexChainDiagram`. -/
lemma precomplexChainDiagram_def (R : Type v) [Ring R]
    {V : Type u} {F : ℝ → PreAbstractSimplicialComplex V}
    (hF : ∀ {s t : ℝ}, s ≤ t → F s ≤ F t) :
    precomplexChainDiagram R hF =
      { obj := fun t ↦
          let _ := wellOrderLinearOrder V
          TauCeti.orderedSimplicialChainComplex (F t).vertexComplex R
        map := fun {_ _} ht ↦
          let _ := wellOrderLinearOrder V
          precomplexChainMapOrderFree R (SimplicialMap.inclusion (hF ht.le))
        map_id := (precomplexChainDiagram R hF).map_id
        map_comp := fun {_ _ _} h₁₂ h₂₃ ↦ (precomplexChainDiagram R hF).map_comp h₁₂ h₂₃ } := rfl

/-- Object evaluation of `precomplexChainDiagram` at scale `t : ℝ`. -/
@[simp]
lemma precomplexChainDiagram_obj (R : Type v) [Ring R]
    {V : Type u} {F : ℝ → PreAbstractSimplicialComplex V}
    (hF : ∀ {s t : ℝ}, s ≤ t → F s ≤ F t) (t : ℝ) :
    (precomplexChainDiagram R hF).obj t =
      let _ := wellOrderLinearOrder V
      TauCeti.orderedSimplicialChainComplex (F t).vertexComplex R := rfl

/-- Filtered `TauCeti.orderedSimplicialChainComplex` persistence diagram functor induced by the
Vietoris--Rips filtration `PreAbstractSimplicialComplex.vietorisRipsSubcomplex S` on a finite
vertex subset `S : Finset V` of a pseudometric space `V`. -/
def vietorisRipsChainDiagram (R : Type v) [Ring R]
    {V : Type u} [PseudoMetricSpace V] (S : Finset V) :
    Preorder.Diagram ℝ (ChainComplex (ModuleCat.{max u v} R) ℕ) :=
  precomplexChainDiagram R
    (fun hab ↦ PreAbstractSimplicialComplex.vietorisRipsSubcomplex_mono S hab)

/-- Definitional unfolding of `vietorisRipsChainDiagram`. -/
lemma vietorisRipsChainDiagram_def (R : Type v) [Ring R]
    {V : Type u} [PseudoMetricSpace V] (S : Finset V) :
    vietorisRipsChainDiagram R S =
      precomplexChainDiagram R
        (fun hab ↦ PreAbstractSimplicialComplex.vietorisRipsSubcomplex_mono S hab) := rfl

/-- Object evaluation of `vietorisRipsChainDiagram` at scale `τ : ℝ`. -/
@[simp]
lemma vietorisRipsChainDiagram_obj (R : Type v) [Ring R]
    {V : Type u} [PseudoMetricSpace V] (S : Finset V) (τ : ℝ) :
    (vietorisRipsChainDiagram R S).obj τ =
      let _ := wellOrderLinearOrder V
      TauCeti.orderedSimplicialChainComplex
        (PreAbstractSimplicialComplex.vietorisRipsSubcomplex S τ).vertexComplex R := rfl

/-- Composing `vietorisRipsChainDiagram R S` with the degree-`k` homology functor is naturally
isomorphic to `precomplexHomologyDiagram` on `vietorisRipsSubcomplex S`. -/
def vietorisRipsChainHomologyDiagramIso (R : Type v) [Ring R]
    {V : Type u} [PseudoMetricSpace V] (S : Finset V) (k : ℕ) :
    (vietorisRipsChainDiagram R S ⋙
        HomologicalComplex.homologyFunctor (ModuleCat.{max u v} R) (ComplexShape.down ℕ) k) ≅
      PreAbstractSimplicialComplex.precomplexHomologyDiagram R
        (fun hab ↦ PreAbstractSimplicialComplex.vietorisRipsSubcomplex_mono S hab) k :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) fun {_ _} ht ↦ by
    let F := vietorisRipsChainDiagram R S ⋙
      HomologicalComplex.homologyFunctor (ModuleCat.{max u v} R) (ComplexShape.down ℕ) k
    change F.map ht ≫ 𝟙 (F.obj _) = 𝟙 (F.obj _) ≫ F.map ht
    rw [Category.comp_id, Category.id_comp]

/-- For negative scales `τ < 0`, every chain group of `vietorisRipsChainDiagram R S` at `τ` is a
zero object. -/
theorem isZero_vietorisRips_chain_of_lt_zero (R : Type v) [Ring R]
    {V : Type u} [PseudoMetricSpace V] (S : Finset V) {τ : ℝ} (hτ : τ < 0) (n : ℕ) :
    Limits.IsZero (((vietorisRipsChainDiagram R S).obj τ).X n) := by
  let _ : LinearOrder V := wellOrderLinearOrder V
  have hbot : PreAbstractSimplicialComplex.vietorisRipsSubcomplex S τ = ⊥ :=
    PreAbstractSimplicialComplex.vietorisRipsSubcomplex_eq_bot_of_lt_zero S hτ
  have hemp : IsEmpty (AbstractSimplicialComplex.RealizationCell
      (PreAbstractSimplicialComplex.vietorisRipsSubcomplex S τ).vertexComplex n) :=
    ⟨fun c ↦ by
      have hmem : c.1.1.image Subtype.val ∈
          PreAbstractSimplicialComplex.vietorisRipsSubcomplex S τ :=
        PreAbstractSimplicialComplex.mem_vertexComplex.mp c.1.2
      have hmem' : c.1.1.image Subtype.val ∈ (⊥ : PreAbstractSimplicialComplex V) :=
        hbot ▸ hmem
      exact hmem'⟩
  have hX : ((vietorisRipsChainDiagram R S).obj τ).X n =
      ModuleCat.of R (TauCeti.OrderedSimplicialChain
        (PreAbstractSimplicialComplex.vietorisRipsSubcomplex S τ).vertexComplex R n) :=
    TauCeti.orderedSimplicialChainComplex_X R n
  have hsub : Subsingleton (((vietorisRipsChainDiagram R S).obj τ).X n) := by
    rw [hX]
    change Subsingleton (TauCeti.OrderedSimplicialChain
      (PreAbstractSimplicialComplex.vietorisRipsSubcomplex S τ).vertexComplex R n)
    infer_instance
  exact (Limits.IsZero.iff_id_eq_zero _).mpr
    (ModuleCat.hom_ext <| LinearMap.ext fun _ ↦ hsub.elim _ _)

/-- Above the diameter `vietorisRipsWeight S`, every transition chain map of
`vietorisRipsChainDiagram R S` is an isomorphism. -/
theorem isIso_vietorisRips_chainMap_of_weight_le (R : Type v) [Ring R]
    {V : Type u} [PseudoMetricSpace V] (S : Finset V) {τ₁ τ₂ : ℝ}
    (hτ₁ : 0 ≤ τ₁) (h₁₂ : τ₁ ≤ τ₂)
    (hw : PreAbstractSimplicialComplex.vietorisRipsWeight S ≤ τ₁) :
    IsIso ((vietorisRipsChainDiagram R S).map (homOfLE h₁₂)) := by
  have hS₁ : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ τ₁ := fun x hx y hy ↦
    (PreAbstractSimplicialComplex.dist_le_vietorisRipsWeight hx hy).trans hw
  have heq₁ : PreAbstractSimplicialComplex.vietorisRipsSubcomplex S τ₁ =
      PreAbstractSimplicialComplex.completeOnFinset S :=
    PreAbstractSimplicialComplex.vietorisRipsSubcomplex_eq_completeOnFinset S hτ₁ hS₁
  have heq₂ : PreAbstractSimplicialComplex.vietorisRipsSubcomplex S τ₂ =
      PreAbstractSimplicialComplex.completeOnFinset S :=
    PreAbstractSimplicialComplex.vietorisRipsSubcomplex_eq_completeOnFinset S (hτ₁.trans h₁₂)
      fun x hx y hy ↦ (hS₁ x hx y hy).trans h₁₂
  let F := vietorisRipsChainDiagram R S
  have heqF : ∀ {a b : ℝ} (ha : PreAbstractSimplicialComplex.vietorisRipsSubcomplex S a =
        PreAbstractSimplicialComplex.vietorisRipsSubcomplex S b) (hab : a ≤ b),
      IsIso (F.map (homOfLE hab)) := by
    intro a b ha hab
    let instV := wellOrderLinearOrder V
    let K₁ := PreAbstractSimplicialComplex.vietorisRipsSubcomplex S a
    let K₂ := PreAbstractSimplicialComplex.vietorisRipsSubcomplex S b
    have hba : K₂ ≤ K₁ := ha.symm.le
    let inc₁ : @SimplicialMap V V instV.toDecidableEq K₁ K₂ :=
      @SimplicialMap.inclusion V K₁ K₂ instV.toDecidableEq
        (PreAbstractSimplicialComplex.vietorisRipsSubcomplex_mono S hab)
    let inc₂ : @SimplicialMap V V instV.toDecidableEq K₂ K₁ :=
      @SimplicialMap.inclusion V K₂ K₁ instV.toDecidableEq hba
    let invMap := @precomplexChainMapOrderFree R _ V V instV.toDecidableEq K₂ K₁ inc₂
    refine ⟨⟨invMap, ?_, ?_⟩⟩
    · change @precomplexChainMapOrderFree R _ V V instV.toDecidableEq K₁ K₂ inc₁ ≫ invMap = 𝟙 _
      rw [← @precomplexChainMapOrderFree_comp R _ V V V instV.toDecidableEq instV.toDecidableEq
        K₁ K₂ K₁ inc₂ inc₁]
      have hid : inc₂.comp inc₁ = @SimplicialMap.id V instV.toDecidableEq K₁ :=
        DFunLike.ext _ _ fun _ ↦ by simp [inc₁, inc₂]
      rw [hid]
      exact @precomplexChainMapOrderFree_id R _ V instV.toDecidableEq K₁
    · change invMap ≫ @precomplexChainMapOrderFree R _ V V instV.toDecidableEq K₁ K₂ inc₁ = 𝟙 _
      rw [← @precomplexChainMapOrderFree_comp R _ V V V instV.toDecidableEq instV.toDecidableEq
        K₂ K₁ K₂ inc₁ inc₂]
      have hid : inc₁.comp inc₂ = @SimplicialMap.id V instV.toDecidableEq K₂ :=
        DFunLike.ext _ _ fun _ ↦ by simp [inc₁, inc₂]
      rw [hid]
      exact @precomplexChainMapOrderFree_id R _ V instV.toDecidableEq K₂
  exact heqF (heq₁.trans heq₂.symm) h₁₂

/-- **Vietoris--Rips filtered ordered simplicial chain bridge**: packages degree-`k` homology
naturality, negative-scale chain vanishing, and diameter stabilization of
`vietorisRipsChainDiagram R S`. -/
theorem vietorisRips_to_tauCetiSimplicialFiltration (R : Type v) [Ring R]
    {V : Type u} [PseudoMetricSpace V] (S : Finset V) (k : ℕ) :
    Nonempty
      ((vietorisRipsChainDiagram R S ⋙
          HomologicalComplex.homologyFunctor (ModuleCat.{max u v} R) (ComplexShape.down ℕ) k) ≅
        PreAbstractSimplicialComplex.precomplexHomologyDiagram R
          (fun hab ↦ PreAbstractSimplicialComplex.vietorisRipsSubcomplex_mono S hab) k) ∧
    (∀ {τ : ℝ}, τ < 0 → ∀ n : ℕ, Limits.IsZero (((vietorisRipsChainDiagram R S).obj τ).X n)) ∧
    (∀ {τ₁ τ₂ : ℝ}, 0 ≤ τ₁ → ∀ (h₁₂ : τ₁ ≤ τ₂),
      PreAbstractSimplicialComplex.vietorisRipsWeight S ≤ τ₁ →
        IsIso ((vietorisRipsChainDiagram R S).map (homOfLE h₁₂))) :=
  ⟨⟨vietorisRipsChainHomologyDiagramIso R S k⟩,
    fun hτ n ↦ isZero_vietorisRips_chain_of_lt_zero R S hτ n,
    fun hτ₁ h₁₂ hw ↦ isIso_vietorisRips_chainMap_of_weight_le R S hτ₁ h₁₂ hw⟩

end FilteredChainDiagram

/-! ### 2. Homology Invariance of Simplicial Collapse and Cone Acyclicity -/

section SimplicialCollapseHomology

open AbstractSimplicialComplex PreAbstractSimplicialComplex TauCeti TauCeti.OrderedSimplicialChain

private def liftVertexCell {V : Type u} [DecidableEq V] {K : PreAbstractSimplicialComplex V}
    {n : ℕ} (ω : Finset V) (hω : ω ∈ K) (hcard : ω.card = n + 1) :
    RealizationCell K.vertexComplex n := by
  classical
  let s : Finset K.vertices := ω.subtype (· ∈ K.vertices)
  have himg : s.image Subtype.val = ω := by
    simpa only [s, Finset.map_eq_image, Function.Embedding.coe_subtype] using
      Finset.subtype_map_of_mem (s := ω) (p := (· ∈ K.vertices))
        fun _ hv ↦ mem_vertices_of_mem hω hv
  refine ⟨⟨s, mem_vertexComplex.mpr (himg.symm ▸ hω)⟩, ?_⟩
  rw [← Finset.card_image_of_injective s Subtype.val_injective, himg, hcard]

private lemma liftVertexCell_image_val {V : Type u} [DecidableEq V]
    {K : PreAbstractSimplicialComplex V} {n : ℕ} (ω : Finset V) (hω : ω ∈ K)
    (hcard : ω.card = n + 1) :
    (liftVertexCell ω hω hcard).1.1.image Subtype.val = ω := by
  classical
  simpa only [liftVertexCell, Finset.map_eq_image, Function.Embedding.coe_subtype] using
    Finset.subtype_map_of_mem (s := ω) (p := (· ∈ K.vertices))
      fun _ hv ↦ mem_vertices_of_mem hω hv

private lemma eq_liftVertexCell {V : Type u} [DecidableEq V] {K : PreAbstractSimplicialComplex V}
    {n : ℕ} (d : RealizationCell K.vertexComplex n) (ω : Finset V) (hω : ω ∈ K)
    (hcard : ω.card = n + 1) (heq : d.1.1.image Subtype.val = ω) :
    d = liftVertexCell ω hω hcard :=
  RealizationCell.ext <| Finset.image_injective Subtype.val_injective
    (heq.trans (liftVertexCell_image_val ω hω hcard).symm)

/-- **Elementary collapse induces an isomorphism on ordered simplicial homology**: if
`ElementaryCollapsesTo K L`, then the inclusion `L ≤ K` induces an isomorphism on
`precomplexHomology R · k` in every degree `k` over any ring `R`. -/
theorem elementaryCollapse_isIso_precomplexHomologyMap {V : Type u} [LinearOrder V]
    (R : Type v) [Ring R] {K L : PreAbstractSimplicialComplex V}
    (h : ElementaryCollapsesTo K L) (k : ℕ) :
    IsIso (precomplexHomologyMap R (SimplicialMap.inclusion h.le) k) := by
  let _ : DecidablePred (· ∈ L) := Classical.decPred _
  obtain ⟨σ, τ, hfree, hcov, hmem⟩ := h.exists_pair
  have hσ_ne : σ.Nonempty := (K.isRelLowerSet_faces hfree.lower_mem).1
  have hσ_pos : 0 < σ.card := Finset.card_pos.mpr hσ_ne
  obtain ⟨m, hσ_card⟩ : ∃ m : ℕ, σ.card = m + 1 := ⟨σ.card - 1, by omega⟩
  obtain ⟨a₀, ha₀τ, ha₀σ⟩ := Finset.exists_of_ssubset hcov.lt
  have hτ_ins : insert a₀ σ = τ := by
    have hss : σ ⊂ insert a₀ σ := Finset.ssubset_insert ha₀σ
    have hsub : insert a₀ σ ⊆ τ := Finset.insert_subset ha₀τ hcov.le
    exact eq_of_le_of_not_lt hsub fun hlt ↦ hcov.2 hss hlt
  have hτ_card : τ.card = m + 2 := by
    rw [← hτ_ins, Finset.card_insert_of_notMem ha₀σ, hσ_card]
  let cσ : RealizationCell K.vertexComplex m := liftVertexCell σ hfree.lower_mem hσ_card
  let cτ : RealizationCell K.vertexComplex (m + 1) := liftVertexCell τ hfree.upper_mem hτ_card
  have hcσ_img : cσ.1.1.image Subtype.val = σ :=
    liftVertexCell_image_val σ hfree.lower_mem hσ_card
  have hcτ_img : cτ.1.1.image Subtype.val = τ :=
    liftVertexCell_image_val τ hfree.upper_mem hτ_card
  have hcσ_sub_cτ : cσ.1.1 ⊆ cτ.1.1 := fun v hv ↦ by
    have hvτ : v.1 ∈ τ := hcov.le (hcσ_img ▸ Finset.mem_image_of_mem Subtype.val hv)
    obtain ⟨w, hw, hw_eq⟩ := Finset.mem_image.mp (hcτ_img.symm ▸ hvτ)
    exact Subtype.ext hw_eq ▸ hw
  obtain ⟨j₀, hj₀⟩ := (cτ.exists_face_eq_iff_subset cσ).mpr hcσ_sub_cτ
  let fV : @SimplicialMap L.vertices K.vertices LinearOrder.toDecidableEq
      L.vertexComplex.toPreAbstractSimplicialComplex
      K.vertexComplex.toPreAbstractSimplicialComplex :=
    castSimplicialMap (SimplicialMap.inclusion h.le).onVertexComplex
  have hfV_val (v : L.vertices) : (fV v).1 = v.1 := by
    simp [fV]
  have hfV_strict : StrictMono fV := fun u w huw ↦ by
    change (fV u).1 < (fV w).1
    rw [hfV_val, hfV_val]
    exact huw
  let mapCell {n : ℕ} (dL : RealizationCell L.vertexComplex n) :
      RealizationCell K.vertexComplex n :=
    @RealizationCell.map _ _ _ _ _ LinearOrder.toDecidableEq dL fV
      (hfV_strict.strictMonoOn _).injOn
  have hmap_fV {n : ℕ} (dL : RealizationCell L.vertexComplex n) :
      OrderedSimplicialChain.map R fV n (single dL 1) = single (mapCell dL) 1 :=
    OrderedSimplicialChain.map_single_of_strictMonoOn fV dL (hfV_strict.strictMonoOn _) 1
  have himg_map_fV {n : ℕ} (dL : RealizationCell L.vertexComplex n) :
      (mapCell dL).1.1.image Subtype.val = dL.1.1.image Subtype.val := by
    ext x
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨w, hw, rfl⟩
      have hw' : w ∈ fV '' (↑dL.1.1 : Set L.vertices) := by
        rwa [← @RealizationCell.coe_map_face _ _ _ _ _ LinearOrder.toDecidableEq dL fV _]
      obtain ⟨u, hu, rfl⟩ := hw'
      exact ⟨u, hu, (hfV_val u).symm⟩
    · rintro ⟨u, hu, rfl⟩
      refine ⟨fV u, ?_, hfV_val u⟩
      change fV u ∈ (↑(mapCell dL).1.1 : Set K.vertices)
      rw [@RealizationCell.coe_map_face _ _ _ _ _ LinearOrder.toDecidableEq dL fV _]
      exact ⟨u, hu, rfl⟩
  have hcard_img {W : Type u} [DecidableEq W] {P : PreAbstractSimplicialComplex W} {n : ℕ}
      (d : RealizationCell P.vertexComplex n) :
      (d.1.1.image Subtype.val).card = n + 1 := by
    rw [Finset.card_image_of_injective _ Subtype.val_injective, d.2]
  have hface_mem_L (j : Fin (m + 2)) (hj : j ≠ j₀) :
      (cτ.face j).1.1.image Subtype.val ∈ L := by
    refine (hmem _).mpr ⟨mem_vertexComplex.mp (cτ.face j).1.2, ?_, ?_⟩
    · intro heq
      exact hj (cτ.face_injective (by
        rw [hj₀]
        exact eq_liftVertexCell (cτ.face j) σ hfree.lower_mem hσ_card heq))
    · intro heq
      have hc := hcard_img (cτ.face j)
      rw [heq, hτ_card] at hc
      omega
  let ε₀ : R := (-1 : R) ^ (j₀ : ℕ)
  have hε₀_sq : ε₀ * ε₀ = 1 := by
    dsimp [ε₀]
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  let rτ : OrderedSimplicialChain L.vertexComplex R m :=
    ∑ j ∈ (Finset.univ.erase j₀).attach,
      (-1 : R) ^ (j.1 : ℕ) •
        single (liftVertexCell ((cτ.face j.1).1.1.image Subtype.val)
          (hface_mem_L j.1 (Finset.ne_of_mem_erase j.2)) (hcard_img (cτ.face j.1))) 1
  have hmap_lift {n : ℕ} (d : RealizationCell K.vertexComplex n)
      (hdL : d.1.1.image Subtype.val ∈ L) :
      OrderedSimplicialChain.map R fV n
        (single (liftVertexCell (d.1.1.image Subtype.val) hdL (hcard_img d)) 1) = single d 1 := by
    rw [hmap_fV]
    congr 1
    apply RealizationCell.ext
    apply Finset.image_injective Subtype.val_injective
    rw [himg_map_fV, liftVertexCell_image_val]
  have hbd_cτ : boundary R m (single cτ (1 : R)) =
      ε₀ • single cσ 1 + OrderedSimplicialChain.map R fV m rτ := by
    rw [boundary_single, ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀), hj₀]
    congr 1
    dsimp [rτ]
    rw [map_sum, ← (Finset.univ.erase j₀).sum_attach]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, hmap_lift (cτ.face j.1) (hface_mem_L j.1 (Finset.ne_of_mem_erase j.2))]
  let ρCell (n : ℕ) (d : RealizationCell K.vertexComplex n) :
      OrderedSimplicialChain L.vertexComplex R n :=
    if hdL : d.1.1.image Subtype.val ∈ L then
      single (liftVertexCell (d.1.1.image Subtype.val) hdL (hcard_img d)) 1
    else if hnm : n = m then
      hnm ▸ (-ε₀ • rτ)
    else 0
  let ρ₀ (n : ℕ) : OrderedSimplicialChain K.vertexComplex R n →ₗ[R]
      OrderedSimplicialChain L.vertexComplex R n :=
    linearCombination R (ρCell n)
  let HCell (n : ℕ) (d : RealizationCell K.vertexComplex n) :
      OrderedSimplicialChain K.vertexComplex R (n + 1) :=
    if hσd : d.1.1.image Subtype.val = σ then
      have hnm : n = m := by have hc := hcard_img d; rw [hσd, hσ_card] at hc; omega
      hnm ▸ (ε₀ • single cτ 1)
    else 0
  let H (n : ℕ) : OrderedSimplicialChain K.vertexComplex R n →ₗ[R]
      OrderedSimplicialChain K.vertexComplex R (n + 1) :=
    linearCombination R (HCell n)
  have h_retract (n : ℕ) : ρ₀ n ∘ₗ OrderedSimplicialChain.map R fV n = LinearMap.id := by
    refine lhom_ext' fun dL ↦ LinearMap.ext_ring ?_
    simp only [LinearMap.comp_apply, lsingle_apply, LinearMap.id_apply, hmap_fV, ρ₀,
      linearCombination_single, one_smul, ρCell]
    have hdL_mem : (mapCell dL).1.1.image Subtype.val ∈ L := by
      rw [himg_map_fV]
      exact mem_vertexComplex.mp dL.1.2
    rw [dite_eq_left hdL_mem]
    congr 1
    exact (eq_liftVertexCell dL _ hdL_mem _ (himg_map_fV dL).symm).symm
  have hH_map_zero (n : ℕ) (z : OrderedSimplicialChain L.vertexComplex R n) :
      H n (OrderedSimplicialChain.map R fV n z) = 0 := by
    have hcomp0 : H n ∘ₗ OrderedSimplicialChain.map R fV n = 0 := by
      refine lhom_ext' fun dL ↦ LinearMap.ext_ring ?_
      simp only [LinearMap.comp_apply, lsingle_apply, LinearMap.zero_apply, hmap_fV, H,
        linearCombination_single, one_smul, HCell]
      have hne : (mapCell dL).1.1.image Subtype.val ≠ σ := by
        rw [himg_map_fV]
        exact ((hmem _).mp (mem_vertexComplex.mp dL.1.2)).2.1
      rw [dite_eq_right hne]
    exact LinearMap.congr_fun hcomp0 z
  have hH_ne_dim {n : ℕ} (hne : n ≠ m) : H n = 0 := by
    refine lhom_ext' fun d ↦ LinearMap.ext_ring ?_
    simp only [LinearMap.comp_apply, lsingle_apply, LinearMap.zero_apply, H,
      linearCombination_single, one_smul, HCell]
    refine dite_eq_right fun hσd ↦ ?_
    have hc := hcard_img d
    rw [hσd, hσ_card] at hc
    omega
  have hP_cσ : (OrderedSimplicialChain.map R fV m ∘ₗ ρ₀ m) (single cσ 1) =
      single cσ 1 - ε₀ • boundary R m (single cτ 1) := by
    have hnL : cσ.1.1.image Subtype.val ∉ L := by
      rw [hcσ_img, hmem]
      exact fun h ↦ h.2.1 rfl
    have hρ_cσ : ρ₀ m (single cσ 1) = -ε₀ • rτ := by
      rw [show ρ₀ m (single cσ 1) = ρCell m cσ by
        simp only [ρ₀, linearCombination_single, one_smul]]
      dsimp only [ρCell]
      rw [dite_eq_right hnL, dite_eq_left rfl]
    rw [LinearMap.comp_apply, hρ_cσ, neg_smul, map_neg, map_smul, hbd_cτ, smul_add, smul_smul,
      hε₀_sq, one_smul, sub_add_eq_sub_sub, sub_self, zero_sub]
  have h_htpy_zero :
      LinearMap.id - OrderedSimplicialChain.map R fV 0 ∘ₗ ρ₀ 0 = boundary R 0 ∘ₗ H 0 := by
    refine lhom_ext' fun d ↦ LinearMap.ext_ring ?_
    simp only [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply, lsingle_apply]
    by_cases hdL : d.1.1.image Subtype.val ∈ L
    · have hneσ : d.1.1.image Subtype.val ≠ σ := ((hmem _).mp hdL).2.1
      have hρd : ρ₀ 0 (single d 1) =
          single (liftVertexCell (d.1.1.image Subtype.val) hdL (hcard_img d)) 1 := by
        simp only [ρ₀, linearCombination_single, one_smul, ρCell]
        exact dite_eq_left hdL
      have hHd : H 0 (single d 1) = 0 := by
        simp only [H, linearCombination_single, one_smul, HCell]
        exact dite_eq_right hneσ
      rw [hρd, hmap_lift d hdL, sub_self, hHd, map_zero]
    · have hdK : d.1.1.image Subtype.val ∈ K := mem_vertexComplex.mp d.1.2
      have hneτ : d.1.1.image Subtype.val ≠ τ := by
        intro hτd
        have hc := hcard_img d
        rw [hτd, hτ_card] at hc
        omega
      have hσd : d.1.1.image Subtype.val = σ := by
        by_contra hneσ
        exact hdL ((hmem _).mpr ⟨hdK, hneσ, hneτ⟩)
      have hm0 : m = 0 := by
        have hc := hcard_img d
        rw [hσd, hσ_card] at hc
        omega
      subst hm0
      have hd_eq : d = cσ := eq_liftVertexCell d σ hfree.lower_mem hσ_card hσd
      subst hd_eq
      have hH_cσ : H 0 (single cσ 1) = ε₀ • single cτ 1 := by
        simp only [H, linearCombination_single, one_smul, HCell]
        exact dite_eq_left hcσ_img
      change single cσ 1 - (OrderedSimplicialChain.map R fV 0 ∘ₗ ρ₀ 0) (single cσ 1) =
        boundary R 0 (H 0 (single cσ 1))
      rw [hP_cσ, sub_sub_cancel, hH_cσ, map_smul]
  have h_htpy_succ (n : ℕ) :
      LinearMap.id - OrderedSimplicialChain.map R fV (n + 1) ∘ₗ ρ₀ (n + 1) =
        boundary R (n + 1) ∘ₗ H (n + 1) + H n ∘ₗ boundary R n := by
    refine lhom_ext' fun d ↦ LinearMap.ext_ring ?_
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.id_apply,
      LinearMap.comp_apply, lsingle_apply]
    by_cases hdL : d.1.1.image Subtype.val ∈ L
    · have hneσ : d.1.1.image Subtype.val ≠ σ := ((hmem _).mp hdL).2.1
      have hneτ : d.1.1.image Subtype.val ≠ τ := ((hmem _).mp hdL).2.2
      have hH1 : H (n + 1) (single d 1) = 0 := by
        simp only [H, linearCombination_single, one_smul, HCell]
        exact dite_eq_right hneσ
      have hH0 : H n (boundary R n (single d 1)) = 0 := by
        rw [boundary_single, map_sum]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [map_smul]
        have hf_ne : (d.face j).1.1.image Subtype.val ≠ σ := by
          intro hfσ
          have hsub : σ ⊆ d.1.1.image Subtype.val := by
            rw [← hfσ]
            exact Finset.image_subset_image (d.face_val_subset j)
          rcases hfree.eq_lower_or_eq_upper (mem_vertexComplex.mp d.1.2) hsub with h1 | h2
          · exact hneσ h1
          · exact hneτ h2
        have hH_face : H n (single (d.face j) 1) = 0 := by
          simp only [H, linearCombination_single, one_smul, HCell]
          exact dite_eq_right hf_ne
        rw [hH_face, smul_zero]
      have hρd : ρ₀ (n + 1) (single d 1) =
          single (liftVertexCell (d.1.1.image Subtype.val) hdL (hcard_img d)) 1 := by
        simp only [ρ₀, linearCombination_single, one_smul, ρCell]
        exact dite_eq_left hdL
      rw [hH1, map_zero, hH0, add_zero, hρd, hmap_lift d hdL, sub_self]
    · have hdK : d.1.1.image Subtype.val ∈ K := mem_vertexComplex.mp d.1.2
      have hσ_or_τ : d.1.1.image Subtype.val = σ ∨ d.1.1.image Subtype.val = τ := by
        by_contra hneither
        push Not at hneither
        exact hdL ((hmem _).mpr ⟨hdK, hneither.1, hneither.2⟩)
      rcases hσ_or_τ with hσd | hτd
      · have hnm : m = n + 1 := by
          have hc := hcard_img d
          rw [hσd, hσ_card] at hc
          omega
        have hH0 : H n = 0 := hH_ne_dim (by omega)
        rw [hH0, LinearMap.zero_apply, add_zero]
        subst hnm
        have hd_eq : d = cσ := eq_liftVertexCell d σ hfree.lower_mem hσ_card hσd
        subst hd_eq
        have hH_cσ : H (n + 1) (single cσ 1) = ε₀ • single cτ 1 := by
          simp only [H, linearCombination_single, one_smul, HCell]
          exact dite_eq_left hcσ_img
        change single cσ 1 -
          (OrderedSimplicialChain.map R fV (n + 1) ∘ₗ ρ₀ (n + 1)) (single cσ 1) =
            boundary R (n + 1) (H (n + 1) (single cσ 1))
        rw [hP_cσ, sub_sub_cancel, hH_cσ, map_smul]
      · have hnm : m = n := by
          have hc := hcard_img d
          rw [hτd, hτ_card] at hc
          omega
        subst hnm
        have hd_eq : d = cτ := eq_liftVertexCell d τ hfree.upper_mem hτ_card hτd
        subst hd_eq
        have hρ0 : ρ₀ (m + 1) (single cτ 1) = 0 := by
          rw [show ρ₀ (m + 1) (single cτ 1) = ρCell (m + 1) cτ by
            simp only [ρ₀, linearCombination_single, one_smul]]
          dsimp only [ρCell]
          rw [dite_eq_right hdL, dite_eq_right (Nat.succ_ne_self m)]
        have hH1 : H (m + 1) (single cτ 1) = 0 := by
          rw [hH_ne_dim (Nat.succ_ne_self m), LinearMap.zero_apply]
        have hH_cσ : H m (single cσ 1) = ε₀ • single cτ 1 := by
          simp only [H, linearCombination_single, one_smul, HCell]
          exact dite_eq_left hcσ_img
        rw [hρ0, map_zero, sub_zero, hH1, map_zero, zero_add, hbd_cτ, map_add,
          hH_map_zero m rτ, add_zero, map_smul, hH_cσ, smul_smul, hε₀_sq, one_smul]
  have hρ_comm (n : ℕ) : boundary R n ∘ₗ ρ₀ (n + 1) = ρ₀ n ∘ₗ boundary R n := by
    have hmap_eq : OrderedSimplicialChain.map R fV n ∘ₗ (boundary R n ∘ₗ ρ₀ (n + 1)) =
        OrderedSimplicialChain.map R fV n ∘ₗ (ρ₀ n ∘ₗ boundary R n) := by
      have hP1 : OrderedSimplicialChain.map R fV (n + 1) ∘ₗ ρ₀ (n + 1) =
          LinearMap.id - (boundary R (n + 1) ∘ₗ H (n + 1) + H n ∘ₗ boundary R n) := by
        rw [← h_htpy_succ n, sub_sub_cancel]
      rw [← LinearMap.comp_assoc, ← OrderedSimplicialChain.boundary_comp_map fV n,
        LinearMap.comp_assoc, hP1, LinearMap.comp_sub, LinearMap.comp_add, LinearMap.comp_id,
        ← LinearMap.comp_assoc (H (n + 1)) (boundary R (n + 1)) (boundary R n),
        OrderedSimplicialChain.boundary_boundary, LinearMap.zero_comp, zero_add]
      cases n with
      | zero =>
        have hP0 : boundary R 0 ∘ₗ H 0 =
            LinearMap.id - OrderedSimplicialChain.map R fV 0 ∘ₗ ρ₀ 0 := h_htpy_zero.symm
        rw [← LinearMap.comp_assoc (boundary R 0) (H 0) (boundary R 0), hP0, LinearMap.sub_comp,
          LinearMap.id_comp, sub_sub_cancel, LinearMap.comp_assoc]
      | succ j =>
        have hPj : boundary R (j + 1) ∘ₗ H (j + 1) =
            LinearMap.id - OrderedSimplicialChain.map R fV (j + 1) ∘ₗ ρ₀ (j + 1) -
              H j ∘ₗ boundary R j := by
          rw [h_htpy_succ j, add_sub_cancel_right]
        rw [← LinearMap.comp_assoc (boundary R (j + 1)) (H (j + 1)) (boundary R (j + 1)), hPj,
          LinearMap.sub_comp, LinearMap.sub_comp, LinearMap.id_comp,
          LinearMap.comp_assoc (boundary R (j + 1)) (boundary R j) (H j),
          OrderedSimplicialChain.boundary_boundary, LinearMap.comp_zero, sub_zero, sub_sub_cancel,
          LinearMap.comp_assoc]
    calc
      boundary R n ∘ₗ ρ₀ (n + 1)
        = (ρ₀ n ∘ₗ OrderedSimplicialChain.map R fV n) ∘ₗ (boundary R n ∘ₗ ρ₀ (n + 1)) := by
            rw [h_retract n, LinearMap.id_comp]
      _ = ρ₀ n ∘ₗ (OrderedSimplicialChain.map R fV n ∘ₗ (boundary R n ∘ₗ ρ₀ (n + 1))) :=
            LinearMap.comp_assoc _ _ _
      _ = ρ₀ n ∘ₗ (OrderedSimplicialChain.map R fV n ∘ₗ (ρ₀ n ∘ₗ boundary R n)) := by
            rw [hmap_eq]
      _ = (ρ₀ n ∘ₗ OrderedSimplicialChain.map R fV n) ∘ₗ (ρ₀ n ∘ₗ boundary R n) :=
            (LinearMap.comp_assoc _ _ _).symm
      _ = ρ₀ n ∘ₗ boundary R n := by
            rw [h_retract n, LinearMap.id_comp]
  let ρChain :
      orderedSimplicialChainComplex K.vertexComplex R ⟶
        orderedSimplicialChainComplex L.vertexComplex R :=
    { f := fun n ↦
        eqToHom (orderedSimplicialChainComplex_X R n) ≫
          ModuleCat.ofHom (ρ₀ n) ≫
            eqToHom (orderedSimplicialChainComplex_X R n).symm
      comm' := fun i j hij ↦ by
        subst i
        simp only [orderedSimplicialChainComplex_d, Category.assoc, eqToHom_trans_assoc,
          eqToHom_refl, Category.id_comp]
        congr 1
        simp only [← Category.assoc]
        congr 1
        exact ModuleCat.hom_ext (hρ_comm j) }
  let incChain := orderedSimplicialChainComplexMap R fV
  have h_left_inv : incChain ≫ ρChain = 𝟙 _ := by
    ext n : 1
    simp only [incChain, ρChain, orderedSimplicialChainComplexMap_f, HomologicalComplex.comp_f,
      HomologicalComplex.id_f, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [← Category.assoc (ModuleCat.ofHom _), ← ModuleCat.ofHom_comp, h_retract n,
      ModuleCat.ofHom_id, Category.id_comp, eqToHom_trans, eqToHom_refl]
  let hfn (i j : ℕ) :
      (orderedSimplicialChainComplex K.vertexComplex R).X i ⟶
        (orderedSimplicialChainComplex K.vertexComplex R).X j :=
    if hij : i + 1 = j then
      eqToHom (orderedSimplicialChainComplex_X R i) ≫
        ModuleCat.ofHom (H i) ≫
          eqToHom (by subst hij; exact (orderedSimplicialChainComplex_X R (i + 1)).symm)
    else 0
  have hhom (n : ℕ) : hfn n (n + 1) =
      eqToHom (orderedSimplicialChainComplex_X R n) ≫
        ModuleCat.ofHom (H n) ≫
          eqToHom (orderedSimplicialChainComplex_X R (n + 1)).symm :=
    dite_eq_left rfl
  have hHtpy : Homotopy (𝟙 _) (ρChain ≫ incChain) :=
    { hom := hfn
      zero := fun _ _ hij ↦ dite_eq_right hij
      comm := fun i ↦ by
        cases i with
        | zero =>
          rw [Homotopy.dNext_zero_chainComplex, Homotopy.prevD_chainComplex, zero_add, hhom 0]
          simp only [ρChain, incChain, orderedSimplicialChainComplexMap_f,
            HomologicalComplex.comp_f, HomologicalComplex.id_f, orderedSimplicialChainComplex_d,
            Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
          rw [← cancel_mono (eqToHom (orderedSimplicialChainComplex_X R 0))]
          simp only [Category.id_comp, Preadditive.add_comp, Category.assoc, eqToHom_trans,
            eqToHom_refl, Category.comp_id]
          rw [← cancel_epi (eqToHom (orderedSimplicialChainComplex_X R 0).symm)]
          simp only [Preadditive.comp_add, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl,
            Category.id_comp, ← ModuleCat.ofHom_comp, ← ModuleCat.ofHom_add]
          refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
          have hx := LinearMap.congr_fun h_htpy_zero x
          simp only [ModuleCat.hom_id, ModuleCat.hom_ofHom, LinearMap.id_apply,
            LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply] at hx ⊢
          rw [← hx, sub_add_cancel]
        | succ n =>
          rw [Homotopy.dNext_succ_chainComplex, Homotopy.prevD_chainComplex, hhom n, hhom (n + 1)]
          simp only [ρChain, incChain, orderedSimplicialChainComplexMap_f,
            HomologicalComplex.comp_f, HomologicalComplex.id_f, orderedSimplicialChainComplex_d,
            Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
          rw [← cancel_mono (eqToHom (orderedSimplicialChainComplex_X R (n + 1)))]
          simp only [Category.id_comp, Preadditive.add_comp, Category.assoc, eqToHom_trans,
            eqToHom_refl, Category.comp_id]
          rw [← cancel_epi (eqToHom (orderedSimplicialChainComplex_X R (n + 1)).symm)]
          simp only [Preadditive.comp_add, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl,
            Category.id_comp, ← ModuleCat.ofHom_comp, ← ModuleCat.ofHom_add]
          refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
          have hx := LinearMap.congr_fun (h_htpy_succ n) x
          simp only [ModuleCat.hom_id, ModuleCat.hom_ofHom, LinearMap.id_apply,
            LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply] at hx ⊢
          rw [add_comm (H n _) _, ← hx, sub_add_cancel] }
  have hIso : IsIso (HomologicalComplex.homologyMap incChain k) :=
    ⟨⟨HomologicalComplex.homologyMap ρChain k,
      by rw [← HomologicalComplex.homologyMap_comp, h_left_inv,
           HomologicalComplex.homologyMap_id],
      by rw [← HomologicalComplex.homologyMap_comp, ← hHtpy.homologyMap_eq k,
           HomologicalComplex.homologyMap_id]⟩⟩
  rw [precomplexHomologyMap_def]
  exact hIso

/-- Multi-step simplicial collapse `CollapsesTo K L` over a linearly ordered vertex type preserves
ordered simplicial homology (`IsIso` on `precomplexHomologyMap`). -/
theorem simplicialCollapse_isIso_precomplexHomologyMap {V : Type u} [LinearOrder V]
    (R : Type v) [Ring R] {K L : PreAbstractSimplicialComplex V}
    (h : CollapsesTo K L) (k : ℕ) :
    IsIso (precomplexHomologyMap R (SimplicialMap.inclusion h.le) k) := by
  refine CollapsesTo.trans_induction_on h (fun A ↦ ?_) (fun hEL ↦ ?_) (fun h₁ h₂ ih₁ ih₂ ↦ ?_)
  · have hid : SimplicialMap.inclusion (CollapsesTo.refl A).le = SimplicialMap.id A :=
      DFunLike.ext _ _ fun _ ↦ by simp
    rw [hid, precomplexHomologyMap_id]
    infer_instance
  · exact elementaryCollapse_isIso_precomplexHomologyMap R hEL k
  · have hcomp : SimplicialMap.inclusion (h₁.trans h₂).le =
        (SimplicialMap.inclusion h₁.le).comp (SimplicialMap.inclusion h₂.le) :=
      DFunLike.ext _ _ fun _ ↦ by simp
    rw [hcomp, precomplexHomologyMap_comp]
    infer_instance

/-- **Simplicial collapse preserves chain homology (`CollapsesTo` order-free homology invariance)**:
if `CollapsesTo K L` on any vertex type `V`, then the canonical inclusion `L ≤ K` induces an
isomorphism `precomplexHomologyOrderFree R L k ≅ precomplexHomologyOrderFree R K k` in every
degree `k` over any coefficient ring `R`. -/
theorem simplicialCollapse_preserves_chainHomology {V : Type u} [dV : DecidableEq V]
    (R : Type v) [Ring R] {K L : PreAbstractSimplicialComplex V}
    (h : CollapsesTo K L) (k : ℕ) :
    IsIso (precomplexHomologyMapOrderFree R (SimplicialMap.inclusion h.le) k) ∧
      Nonempty (precomplexHomologyOrderFree R L k ≅ precomplexHomologyOrderFree R K k) := by
  let instV := wellOrderLinearOrder V
  have hcast :
      @castSimplicialMap V V dV instV.toDecidableEq L K (SimplicialMap.inclusion h.le) =
        @SimplicialMap.inclusion V L K instV.toDecidableEq h.le :=
    DFunLike.ext _ _ fun _ ↦ by simp
  have hiso : IsIso (precomplexHomologyMapOrderFree R (SimplicialMap.inclusion h.le) k) := by
    rw [precomplexHomologyMapOrderFree_def]
    dsimp only
    rw [hcast]
    exact @simplicialCollapse_isIso_precomplexHomologyMap V instV R _ K L h k
  exact ⟨hiso, ⟨@asIso _ _ _ _ _ hiso⟩⟩

/-- **Higher-degree homology vanishing of collapsible complexes**: if `Collapsible K`, then
`precomplexHomologyOrderFree R K (k + 1)` is a zero object for all `k : ℕ` and any ring `R`. -/
theorem collapsible_vanishing_higher_homology {V : Type u}
    (R : Type v) [Ring R] {K : PreAbstractSimplicialComplex V}
    (h : Collapsible K) (k : ℕ) :
    Limits.IsZero (precomplexHomologyOrderFree R K (k + 1)) := by
  classical
  obtain ⟨v, hv⟩ := collapsible_iff.mp h
  obtain ⟨e⟩ := (simplicialCollapse_preserves_chainHomology R hv (k + 1)).2
  refine Limits.IsZero.of_iso ?_ e.symm
  let instV := wellOrderLinearOrder V
  let _ : LinearOrder V := instV
  let C := orderedSimplicialChainComplex (point v).vertexComplex R
  have hemp : IsEmpty (RealizationCell (point v).vertexComplex (k + 1)) :=
    ⟨fun c ↦ by
      have hmem : c.1.1.image Subtype.val = {v} :=
        mem_point.mp (mem_vertexComplex.mp c.1.2)
      have hc : (c.1.1.image Subtype.val).card = k + 2 := by
        rw [Finset.card_image_of_injective _ Subtype.val_injective, c.2]
      rw [hmem, Finset.card_singleton] at hc
      omega⟩
  have hX : C.X (k + 1) =
      ModuleCat.of R (OrderedSimplicialChain (point v).vertexComplex R (k + 1)) :=
    orderedSimplicialChainComplex_X R (k + 1)
  have hsubX : Subsingleton (C.X (k + 1)) := by
    rw [hX]
    change Subsingleton (OrderedSimplicialChain (point v).vertexComplex R (k + 1))
    infer_instance
  let S := C.sc (k + 1)
  have hsubX₂ : Subsingleton S.X₂ := hsubX
  have hsubH : Subsingleton S.moduleCatLeftHomologyData.H := by
    change Subsingleton (LinearMap.ker S.g.hom ⧸ LinearMap.range S.moduleCatToCycles)
    infer_instance
  have hZeroH : Limits.IsZero S.moduleCatLeftHomologyData.H :=
    (Limits.IsZero.iff_id_eq_zero _).mpr
      (ModuleCat.hom_ext <| LinearMap.ext fun _ ↦ hsubH.elim _ _)
  exact Limits.IsZero.of_iso hZeroH S.moduleCatLeftHomologyData.homologyIso

/-- **Simplicial cone exactness and augmentation quasi-isomorphism** (bridging `TauCeti.Acyclic`):
if every finite set of vertices in `K : AbstractSimplicialComplex V` admits a larger cone vertex,
then `orderedSimplicialChainComplex K R` is exact in all positive degrees and its augmentation to
`R` is a quasi-isomorphism. -/
theorem cone_exact_and_augmentation_quasiIso {V : Type u} [LinearOrder V]
    {K : AbstractSimplicialComplex V} (R : Type u) [Ring R]
    (hcone : ∀ s : Finset V, ∃ v, (∀ w ∈ s, w < v) ∧ ∀ σ ∈ K, σ ⊆ s → insert v σ ∈ K) :
    (∀ n : ℕ, (TauCeti.orderedSimplicialChainComplex K R).ExactAt (n + 1)) ∧
      QuasiIso (TauCeti.orderedSimplicialChainComplexAugmentation K R) :=
  ⟨fun n ↦ TauCeti.exactAt_orderedSimplicialChainComplex_of_cone hcone n,
    TauCeti.quasiIso_orderedSimplicialChainComplexAugmentation_of_cone hcone⟩

end SimplicialCollapseHomology

/-! ### 3. Flag Characterization and Multiplicative De Silva--Ghrist Čech--Vietoris--Rips Bridge -/

section CechVietorisRipsBridge

open AbstractSimplicialComplex PreAbstractSimplicialComplex

private lemma areContiguous_of_eq {V W : Type u} [DecidableEq W]
    {K : PreAbstractSimplicialComplex V} {L : PreAbstractSimplicialComplex W}
    {f g : SimplicialMap K L} (h : f = g) : AreContiguous f g :=
  h ▸ AreContiguous.refl f

/-- **Flag / clique characterization of `vietorisRipsComplex`**: a finite subset `σ` belongs to
`vietorisRipsComplex X r hr` if and only if `σ` is nonempty and every pair `{x, y}` (`x, y ∈ σ`)
belongs to `vietorisRipsComplex X r hr`. -/
theorem mem_vietorisRipsComplex_iff_edges {X : Type*} [PseudoMetricSpace X] [DecidableEq X]
    {r : ℝ} (hr : 0 < r) {σ : Finset X} :
    σ ∈ vietorisRipsComplex X r hr ↔
      σ.Nonempty ∧ ∀ x ∈ σ, ∀ y ∈ σ, ({x, y} : Finset X) ∈ vietorisRipsComplex X r hr := by
  rw [mem_vietorisRipsComplex_iff]
  refine ⟨fun ⟨hσ, hd⟩ ↦ ⟨hσ, fun x hx y hy ↦ mem_vietorisRipsComplex_iff.mpr
    ⟨Finset.insert_nonempty x {y}, fun a ha b hb ↦ ?_⟩⟩,
    fun ⟨hσ, hedge⟩ ↦ ⟨hσ, fun x hx y hy ↦ (mem_vietorisRipsComplex_iff.mp (hedge x hx y hy)).2
      x (Finset.mem_insert_self x {y}) y (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))⟩⟩
  rcases Finset.mem_insert.mp ha with ha_eq | ha' <;>
    rcases Finset.mem_insert.mp hb with hb_eq | hb'
  · rw [ha_eq, hb_eq, dist_self]; exact hr
  · rw [ha_eq, Finset.mem_singleton.mp hb']; exact hd x hx y hy
  · rw [Finset.mem_singleton.mp ha', hb_eq]; exact hd y hy x hx
  · rw [Finset.mem_singleton.mp ha', Finset.mem_singleton.mp hb', dist_self]; exact hr

/-- **Exact Čech--Vietoris--Rips equality in $(\mathbb{R}^d, \|\cdot\|_\infty)$**: for any subset
`A : Set (Fin d → ℝ)` and `r > 0`, `cechComplex A r hr` coincides with
`vietorisRipsComplex A (2 * r) (mul_pos zero_lt_two hr)`. -/
theorem cech_eq_vietorisRips_pi_linfty {d : ℕ} (A : Set (Fin d → ℝ)) {r : ℝ} (hr : 0 < r) :
    cechComplex A r hr = vietorisRipsComplex A (2 * r) (mul_pos zero_lt_two hr) := by
  refine le_antisymm (cechComplex_le_vietorisRipsComplex A r hr) fun σ hσ ↦ ?_
  obtain ⟨hne, hdist⟩ := mem_vietorisRipsComplex_iff.mp hσ
  let lo (i : Fin d) : ℝ := σ.inf' hne fun x ↦ (x : Fin d → ℝ) i
  let hi (i : Fin d) : ℝ := σ.sup' hne fun x ↦ (x : Fin d → ℝ) i
  let z : Fin d → ℝ := fun i ↦ (lo i + hi i) / 2
  refine mem_cechComplex_iff.mpr ⟨hne, z, fun x hx ↦ (dist_pi_lt_iff hr).mpr fun i ↦ ?_⟩
  obtain ⟨x₁, hx₁, hlo⟩ := Finset.exists_mem_eq_inf' hne fun y : A ↦ (y : Fin d → ℝ) i
  obtain ⟨x₂, hx₂, hhi⟩ := Finset.exists_mem_eq_sup' hne fun y : A ↦ (y : Fin d → ℝ) i
  have hle_lo : lo i ≤ (x : Fin d → ℝ) i :=
    Finset.inf'_le (fun y : A ↦ (y : Fin d → ℝ) i) hx
  have hle_hi : (x : Fin d → ℝ) i ≤ hi i :=
    Finset.le_sup' (fun y : A ↦ (y : Fin d → ℝ) i) hx
  have hspan : hi i - lo i < 2 * r := by
    have hd12 : dist x₂ x₁ < 2 * r := hdist x₂ hx₂ x₁ hx₁
    have hcoord : dist ((x₂ : Fin d → ℝ) i) ((x₁ : Fin d → ℝ) i) ≤ dist (x₂ : Fin d → ℝ) x₁ :=
      dist_le_pi_dist (x₂ : Fin d → ℝ) (x₁ : Fin d → ℝ) i
    rw [Real.dist_eq] at hcoord
    have hsub_le : (x₂ : Fin d → ℝ) i - (x₁ : Fin d → ℝ) i ≤
        |(x₂ : Fin d → ℝ) i - (x₁ : Fin d → ℝ) i| := le_abs_self _
    change hi i - lo i < 2 * r
    linarith [show lo i = (x₁ : Fin d → ℝ) i from hlo,
      show hi i = (x₂ : Fin d → ℝ) i from hhi, show dist (x₂ : Fin d → ℝ) x₁ = dist x₂ x₁ from rfl]
  rw [Real.dist_eq, abs_lt]
  dsimp [z]
  exact ⟨by linarith, by linarith⟩

/-- Log-scale ambient Čech filtration $t \mapsto \check{\mathrm{C}}(A; e^t)$ over $\mathbb{R}$. -/
def cechLogFiltration {Z : Type u} [PseudoMetricSpace Z] (A : Set Z) (t : ℝ) :
    PreAbstractSimplicialComplex A :=
  (cechComplex A (Real.exp t) (Real.exp_pos t)).toPreAbstractSimplicialComplex

/-- Monotonicity of `cechLogFiltration` in the log-scale parameter $t \in \mathbb{R}$. -/
theorem cechLogFiltration_mono {Z : Type u} [PseudoMetricSpace Z] (A : Set Z)
    {s t : ℝ} (hst : s ≤ t) : cechLogFiltration A s ≤ cechLogFiltration A t :=
  cechComplex_mono A (Real.exp_pos s) (Real.exp_pos t) (Real.exp_le_exp.mpr hst)

/-- Log-scale Vietoris--Rips filtration $t \mapsto \mathrm{VR}(X; e^t)$ over $\mathbb{R}$. -/
def vietorisRipsLogFiltration (X : Type u) [PseudoMetricSpace X] (t : ℝ) :
    PreAbstractSimplicialComplex X :=
  (vietorisRipsComplex X (Real.exp t) (Real.exp_pos t)).toPreAbstractSimplicialComplex

/-- Monotonicity of `vietorisRipsLogFiltration` in the log-scale parameter $t \in \mathbb{R}$. -/
theorem vietorisRipsLogFiltration_mono (X : Type u) [PseudoMetricSpace X]
    {s t : ℝ} (hst : s ≤ t) : vietorisRipsLogFiltration X s ≤ vietorisRipsLogFiltration X t :=
  vietorisRipsComplex_mono X (Real.exp_pos s) (Real.exp_pos t) (Real.exp_le_exp.mpr hst)

/-- **De Silva--Ghrist Čech--Vietoris--Rips Flag Sandwich and Log-Scale Interleaving**:
for any subset $A \subseteq Z$ of a pseudometric space $Z$,
(1) `vietorisRipsComplex` is determined by its $1$-skeleton edges,
(2) $\check{\mathrm{C}}(A; r) \le \mathrm{VR}(A; 2r) \le \check{\mathrm{C}}(A; 2r)$ for all $r > 0$,
and (3) the log-scale Čech and Vietoris--Rips persistent homology diagrams over any ring $R$ have
real interleaving distance at most $\log 2$. -/
theorem vietorisRips_cech_flag_interleaving (R : Type v) [Ring R]
    {Z : Type u} [PseudoMetricSpace Z] (A : Set Z) [DecidableEq A] (k : ℕ) :
    (∀ {r : ℝ} (hr : 0 < r) (σ : Finset A),
      σ ∈ vietorisRipsComplex A r hr ↔
        σ.Nonempty ∧ ∀ x ∈ σ, ∀ y ∈ σ, ({x, y} : Finset A) ∈ vietorisRipsComplex A r hr) ∧
    (∀ {r : ℝ} (hr : 0 < r),
      cechComplex A r hr ≤ vietorisRipsComplex A (2 * r) (mul_pos zero_lt_two hr) ∧
        vietorisRipsComplex A (2 * r) (mul_pos zero_lt_two hr) ≤
          cechComplex A (2 * r) (mul_pos zero_lt_two hr)) ∧
    PaperLib.CategoryTheory.realInterleavingDist
      (precomplexHomologyDiagram R (cechLogFiltration_mono A) k)
      (precomplexHomologyDiagram R (vietorisRipsLogFiltration_mono A) k) ≤
        ENNReal.ofReal (Real.log 2) := by
  refine ⟨fun hr σ ↦ mem_vietorisRipsComplex_iff_edges hr,
    fun hr ↦ ⟨cechComplex_le_vietorisRipsComplex A _ hr,
      vietorisRipsComplex_le_cechComplex A _ (mul_pos zero_lt_two hr)⟩, ?_⟩
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  have hle_φ (t : ℝ) : cechLogFiltration A t ≤ vietorisRipsLogFiltration A (t + Real.log 2) := by
    intro σ hσ
    have hexp : Real.exp (t + Real.log 2) = 2 * Real.exp t := by
      rw [Real.exp_add, Real.exp_log zero_lt_two, mul_comm]
    obtain ⟨hne, hd⟩ := mem_vietorisRipsComplex_iff.mp
      (cechComplex_le_vietorisRipsComplex A (Real.exp t) (Real.exp_pos t) hσ)
    exact ⟨hne, fun x hx y hy ↦ hexp ▸ hd x hx y hy⟩
  have hle_ψ (t : ℝ) : vietorisRipsLogFiltration A t ≤ cechLogFiltration A (t + Real.log 2) :=
    (vietorisRipsComplex_le_cechComplex A (Real.exp t) (Real.exp_pos t)).trans
      (cechLogFiltration_mono A (le_add_of_nonneg_right hlog2))
  exact realInterleavingDist_precomplexHomologyDiagram_le_of_contiguity R
    (cechLogFiltration_mono A) (vietorisRipsLogFiltration_mono A) k hlog2
    (fun t ↦ SimplicialMap.inclusion (hle_φ t))
    (fun t ↦ SimplicialMap.inclusion (hle_ψ t))
    (fun _ ↦ areContiguous_of_eq (DFunLike.ext _ _ fun _ ↦ by simp))
    (fun _ ↦ areContiguous_of_eq (DFunLike.ext _ _ fun _ ↦ by simp))
    (fun _ ↦ areContiguous_of_eq (DFunLike.ext _ _ fun _ ↦ by simp))
    (fun _ ↦ areContiguous_of_eq (DFunLike.ext _ _ fun _ ↦ by simp))

end CechVietorisRipsBridge

/-! ### 4. Chazal--de Silva--Oudot Correspondence & Vietoris--Rips Persistence Interleaving -/

section CorrespondenceInterleaving

open AbstractSimplicialComplex PreAbstractSimplicialComplex
open AlgebraicTopology.PersistentHomology.StabilityInterop

/-- Open Vietoris--Rips filtration on $\mathbb{R}$, equal to `vietorisRipsComplex X τ hτ` for
$\tau > 0$ and $\bot$ for $\tau \le 0$. -/
def vietorisRipsOpenFiltration (X : Type u) [PseudoMetricSpace X] (τ : ℝ) :
    PreAbstractSimplicialComplex X :=
  if hτ : 0 < τ then (vietorisRipsComplex X τ hτ).toPreAbstractSimplicialComplex else ⊥

@[simp]
lemma vietorisRipsOpenFiltration_of_le_zero (X : Type u) [PseudoMetricSpace X]
    {τ : ℝ} (hτ : τ ≤ 0) : vietorisRipsOpenFiltration X τ = ⊥ :=
  dite_eq_right (not_lt.mpr hτ)

@[simp]
lemma vietorisRipsOpenFiltration_of_pos (X : Type u) [PseudoMetricSpace X]
    {τ : ℝ} (hτ : 0 < τ) :
    vietorisRipsOpenFiltration X τ =
      (vietorisRipsComplex X τ hτ).toPreAbstractSimplicialComplex :=
  dite_eq_left hτ

/-- Monotonicity of `vietorisRipsOpenFiltration` in the scale parameter $\tau \in \mathbb{R}$. -/
theorem vietorisRipsOpenFiltration_mono (X : Type u) [PseudoMetricSpace X]
    {s t : ℝ} (hst : s ≤ t) : vietorisRipsOpenFiltration X s ≤ vietorisRipsOpenFiltration X t := by
  by_cases hs : 0 < s
  · rw [vietorisRipsOpenFiltration_of_pos X hs,
      vietorisRipsOpenFiltration_of_pos X (lt_of_lt_of_le hs hst)]
    exact vietorisRipsComplex_mono X hs (lt_of_lt_of_le hs hst) hst
  · rw [vietorisRipsOpenFiltration_of_le_zero X (le_of_not_gt hs)]
    exact bot_le

/-- **Chazal--de Silva--Oudot Correspondence Vietoris--Rips Persistence Interleaving**:
for any correspondence $C \subseteq X \times Y$ with finite distortion $\mathrm{edis}(C) < \infty$,
the Vietoris--Rips persistent homology diagrams of $X$ and $Y$ in degree $k$ over any ring $R$
satisfy $d_{\mathrm{int}} \le \mathrm{dis}(C) \le 2\,\mathrm{dis}(C)$. -/
theorem lipschitzCorrespondence_vr_interleaving (R : Type v) [Ring R]
    {X Y : Type u} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {C : Set (X × Y)} (hC : Metric.IsCorrespondence C) (hfin : Metric.edistortion C ≠ ⊤) (k : ℕ) :
    PaperLib.CategoryTheory.realInterleavingDist
        (precomplexHomologyDiagram R (vietorisRipsOpenFiltration_mono X) k)
        (precomplexHomologyDiagram R (vietorisRipsOpenFiltration_mono Y) k) ≤
      ENNReal.ofReal (Metric.distortion C) ∧
    PaperLib.CategoryTheory.realInterleavingDist
        (precomplexHomologyDiagram R (vietorisRipsOpenFiltration_mono X) k)
        (precomplexHomologyDiagram R (vietorisRipsOpenFiltration_mono Y) k) ≤
      ENNReal.ofReal (2 * Metric.distortion C) := by
  classical
  set δ : ℝ := Metric.distortion C
  have hδ : 0 ≤ δ := Metric.distortion_nonneg C
  let g : X → Y := fun x ↦ (hC.exists_right x).choose
  let f : Y → X := fun y ↦ (hC.exists_left y).choose
  have hg (x : X) : (x, g x) ∈ C := (hC.exists_right x).choose_spec
  have hf (y : Y) : (f y, y) ∈ C := (hC.exists_left y).choose_spec
  let φ (τ : ℝ) :
      SimplicialMap (vietorisRipsOpenFiltration X τ) (vietorisRipsOpenFiltration Y (τ + δ)) :=
    { toFun := g
      map_face' := fun σ hσ ↦ by
        by_cases hτ : 0 < τ
        · rw [vietorisRipsOpenFiltration_of_pos X hτ] at hσ
          have hτδ : 0 < τ + δ := by linarith
          rw [vietorisRipsOpenFiltration_of_pos Y hτδ]
          refine ⟨hσ.1.image g, fun _ hu _ hv ↦ ?_⟩
          obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_image.mp hu
          obtain ⟨x₂, hx₂, rfl⟩ := Finset.mem_image.mp hv
          have hd := Metric.abs_dist_sub_le_distortion hfin (hg x₁) (hg x₂)
          linarith [(abs_sub_le_iff.mp hd).2, hσ.2 x₁ hx₁ x₂ hx₂]
        · rw [vietorisRipsOpenFiltration_of_le_zero X (le_of_not_gt hτ)] at hσ
          exact hσ.elim }
  let ψ (τ : ℝ) :
      SimplicialMap (vietorisRipsOpenFiltration Y τ) (vietorisRipsOpenFiltration X (τ + δ)) :=
    { toFun := f
      map_face' := fun σ hσ ↦ by
        by_cases hτ : 0 < τ
        · rw [vietorisRipsOpenFiltration_of_pos Y hτ] at hσ
          have hτδ : 0 < τ + δ := by linarith
          rw [vietorisRipsOpenFiltration_of_pos X hτδ]
          refine ⟨hσ.1.image f, fun _ hu _ hv ↦ ?_⟩
          obtain ⟨y₁, hy₁, rfl⟩ := Finset.mem_image.mp hu
          obtain ⟨y₂, hy₂, rfl⟩ := Finset.mem_image.mp hv
          have hd := Metric.abs_dist_sub_le_distortion hfin (hf y₁) (hf y₂)
          linarith [(abs_sub_le_iff.mp hd).1, hσ.2 y₁ hy₁ y₂ hy₂]
        · rw [vietorisRipsOpenFiltration_of_le_zero Y (le_of_not_gt hτ)] at hσ
          exact hσ.elim }
  have hbound :
      PaperLib.CategoryTheory.realInterleavingDist
        (precomplexHomologyDiagram R (vietorisRipsOpenFiltration_mono X) k)
        (precomplexHomologyDiagram R (vietorisRipsOpenFiltration_mono Y) k) ≤
          ENNReal.ofReal δ :=
    realInterleavingDist_precomplexHomologyDiagram_le_of_contiguity R
      (vietorisRipsOpenFiltration_mono X) (vietorisRipsOpenFiltration_mono Y) k hδ φ ψ
      (fun _ ↦ areContiguous_of_eq (DFunLike.ext _ _ fun _ ↦ by simp [φ]))
      (fun _ ↦ areContiguous_of_eq (DFunLike.ext _ _ fun _ ↦ by simp [ψ]))
      (fun τ σ hσ ↦ by
        by_cases hτ : 0 < τ
        · rw [vietorisRipsOpenFiltration_of_pos X hτ] at hσ
          have hτ2 : 0 < (τ + δ) + δ := by linarith
          have hunion :
              σ.image ((ψ (τ + δ)).comp (φ τ)) ∪
                σ.image (SimplicialMap.inclusion (vietorisRipsOpenFiltration_mono X (s := τ)
                  ((le_add_of_nonneg_right hδ).trans (le_add_of_nonneg_right hδ)))) =
              σ.image (f ∘ g) ∪ σ := by
            ext w
            simp [φ, ψ]
          rw [hunion, vietorisRipsOpenFiltration_of_pos X hτ2]
          refine ⟨(hσ.1.image _).mono Finset.subset_union_left, fun u hu v hv ↦ ?_⟩
          have hrel {w : X} (hw : w ∈ σ.image (f ∘ g) ∪ σ) : ∃ x ∈ σ, (w, g x) ∈ C := by
            rcases Finset.mem_union.mp hw with hwL | hwR
            · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hwL
              exact ⟨x, hx, hf (g x)⟩
            · exact ⟨w, hwR, hg w⟩
          obtain ⟨x₁, hx₁, huC⟩ := hrel hu
          obtain ⟨x₂, hx₂, hvC⟩ := hrel hv
          have hd₁ := Metric.abs_dist_sub_le_distortion hfin huC hvC
          have hd₂ := Metric.abs_dist_sub_le_distortion hfin (hg x₁) (hg x₂)
          linarith [(abs_sub_le_iff.mp hd₁).1, (abs_sub_le_iff.mp hd₂).2, hσ.2 x₁ hx₁ x₂ hx₂]
        · rw [vietorisRipsOpenFiltration_of_le_zero X (le_of_not_gt hτ)] at hσ
          exact hσ.elim)
      (fun τ σ hσ ↦ by
        by_cases hτ : 0 < τ
        · rw [vietorisRipsOpenFiltration_of_pos Y hτ] at hσ
          have hτ2 : 0 < (τ + δ) + δ := by linarith
          have hunion :
              σ.image ((φ (τ + δ)).comp (ψ τ)) ∪
                σ.image (SimplicialMap.inclusion (vietorisRipsOpenFiltration_mono Y (s := τ)
                  ((le_add_of_nonneg_right hδ).trans (le_add_of_nonneg_right hδ)))) =
              σ.image (g ∘ f) ∪ σ := by
            ext w
            simp [φ, ψ]
          rw [hunion, vietorisRipsOpenFiltration_of_pos Y hτ2]
          refine ⟨(hσ.1.image _).mono Finset.subset_union_left, fun u hu v hv ↦ ?_⟩
          have hrel {w : Y} (hw : w ∈ σ.image (g ∘ f) ∪ σ) : ∃ y ∈ σ, (f y, w) ∈ C := by
            rcases Finset.mem_union.mp hw with hwL | hwR
            · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hwL
              exact ⟨y, hy, hg (f y)⟩
            · exact ⟨w, hwR, hf w⟩
          obtain ⟨y₁, hy₁, huC⟩ := hrel hu
          obtain ⟨y₂, hy₂, hvC⟩ := hrel hv
          have hd₁ := Metric.abs_dist_sub_le_distortion hfin huC hvC
          have hd₂ := Metric.abs_dist_sub_le_distortion hfin (hf y₁) (hf y₂)
          linarith [(abs_sub_le_iff.mp hd₁).2, (abs_sub_le_iff.mp hd₂).1, hσ.2 y₁ hy₁ y₂ hy₂]
        · rw [vietorisRipsOpenFiltration_of_le_zero Y (le_of_not_gt hτ)] at hσ
          exact hσ.elim)
  exact ⟨hbound, hbound.trans (ENNReal.ofReal_le_ofReal (by linarith))⟩

/-- **Cross-stack correspondence bottleneck stability**: combining
`lipschitzCorrespondence_vr_interleaving` with Bauer--Lesnick algebraic stability
(`ofReal_bottleneck_le_realInterleavingDist`), any finite bounded interval decompositions of the
degree-$k$ Vietoris--Rips persistent homology of $X$ and $Y$ over a field $K$ satisfy
$d_\infty(D_1, D_2) \le \mathrm{dis}(C) \le 2\,\mathrm{dis}(C)$. -/
theorem correspondence_vr_bottleneck_le_distortion {K : Type u} [Field K]
    {X Y : Type u} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {C : Set (X × Y)} (hC : Metric.IsCorrespondence C) (hfin : Metric.edistortion C ≠ ⊤) (k : ℕ)
    {ι₁ ι₂ : Type u} [Fintype ι₁] [Fintype ι₂]
    (I : ι₁ → Set ℝ) (hI_ne : ∀ i, (I i).Nonempty) [∀ i, (I i).OrdConnected]
    (hI_bL : ∀ i, BddBelow (I i)) (hI_bU : ∀ i, BddAbove (I i))
    (J : ι₂ → Set ℝ) (hJ_ne : ∀ j, (J j).Nonempty) [∀ j, (J j).OrdConnected]
    (hJ_bL : ∀ j, BddBelow (J j)) (hJ_bU : ∀ j, BddAbove (J j))
    (e₁ : precomplexHomologyDiagram K (vietorisRipsOpenFiltration_mono X) k ≅
      Preorder.directSumDiagram fun i : ι₁ ↦ intervalModule K (I i))
    (e₂ : precomplexHomologyDiagram K (vietorisRipsOpenFiltration_mono Y) k ≅
      Preorder.directSumDiagram fun j : ι₂ ↦ intervalModule K (J j)) :
    diagramBottleneckDist (fun i ↦ (sInf (I i), sSup (I i)))
      (fun j ↦ (sInf (J j), sSup (J j))) ≤ Metric.distortion C := by
  have halg := ofReal_bottleneck_le_realInterleavingDist I hI_ne hI_bL hI_bU J hJ_ne hJ_bL hJ_bU
    e₁ e₂
  have hint := (lipschitzCorrespondence_vr_interleaving K hC hfin k).1
  exact (ENNReal.ofReal_le_ofReal_iff (Metric.distortion_nonneg C)).mp (halg.trans hint)

end CorrespondenceInterleaving

/-! ### 5. Non-Vacuity and Strict Separation Witnesses -/

section Witnesses

open AbstractSimplicialComplex PreAbstractSimplicialComplex

/-- Positive witnesses:
(1) the $1$-simplex on `Fin 2` elementarily collapses to `point 0`, is collapsible, and has zero
first homology over any ring $R$;
(2) in the two-point metric space $Z = \{0, 2\} \subset \mathbb{R}$, the ambient Čech complex at
radius $3/2$ is strictly contained in the Vietoris--Rips complex at radius $3$. -/
theorem edge_elementaryCollapse_and_cech_vr_witness (R : Type v) [Ring R] :
    ElementaryCollapsesTo (simplex ({0, 1} : Finset (Fin 2))) (point (0 : Fin 2)) ∧
      Limits.IsZero
        (precomplexHomologyOrderFree R (simplex ({0, 1} : Finset (Fin 2))) 1) ∧
      let Z := ({(0 : ℝ), (2 : ℝ)} : Set ℝ)
      let A : Set Z := Set.univ
      cechComplex A (3 / 2 : ℝ) (by norm_num) <
        vietorisRipsComplex A (2 * (3 / 2 : ℝ)) (by norm_num) := by
  have hfree : IsFreePair (simplex ({0, 1} : Finset (Fin 2))) {1} {0, 1} :=
    { lower_mem := mem_simplex.mpr ⟨Finset.singleton_nonempty 1, by decide⟩
      upper_mem := mem_simplex.mpr ⟨by decide, Finset.Subset.rfl⟩
      lower_ssubset_upper := by decide
      eq_lower_or_eq_upper := fun ω hω h1ω ↦ by
        have hsub : ω ⊆ {0, 1} := (mem_simplex.mp hω).2
        by_cases h0 : (0 : Fin 2) ∈ ω
        · right
          ext x
          fin_cases x <;> simp [h0, h1ω (Finset.mem_singleton_self 1)]
        · left
          ext x
          fin_cases x
          · simp [h0]
          · simp [h1ω (Finset.mem_singleton_self 1)] }
  have hdel : point (0 : Fin 2) = deletion (simplex ({0, 1} : Finset (Fin 2))) {1} := by
    refine SetLike.ext fun ω ↦ ?_
    rw [mem_point, mem_deletion, mem_simplex, Finset.singleton_subset_iff]
    refine ⟨fun h ↦ by subst h; decide,
      fun ⟨⟨⟨x, hx⟩, _⟩, hn1⟩ ↦ Finset.eq_singleton_iff_unique_mem.mpr ⟨?_, fun y hy ↦ ?_⟩⟩
    · fin_cases x
      · exact hx
      · exact (hn1 hx).elim
    · fin_cases y
      · rfl
      · exact (hn1 hy).elim
  have hel : ElementaryCollapsesTo (simplex ({0, 1} : Finset (Fin 2))) (point (0 : Fin 2)) :=
    ElementaryCollapsesTo.of_isFreePair hfree hdel
  have hcol : Collapsible (simplex ({0, 1} : Finset (Fin 2))) :=
    collapsible_iff.mpr ⟨0, CollapsesTo.single hel⟩
  refine ⟨hel, collapsible_vanishing_higher_homology R hcol 0, ?_⟩
  intro Z A
  refine lt_of_le_of_ne (cechComplex_le_vietorisRipsComplex A (3 / 2 : ℝ) (by norm_num)) ?_
  intro heq
  let p₀ : Z := ⟨0, Or.inl rfl⟩
  let p₂ : Z := ⟨2, Or.inr rfl⟩
  let q₀ : A := ⟨p₀, trivial⟩
  let q₂ : A := ⟨p₂, trivial⟩
  have hmem_vr : ({q₀, q₂} : Finset A) ∈ vietorisRipsComplex A (2 * (3 / 2 : ℝ)) (by norm_num) := by
    rw [mem_vietorisRipsComplex_iff]
    refine ⟨Finset.insert_nonempty q₀ {q₂}, fun x hx y hy ↦ ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | hx' <;>
      rcases Finset.mem_insert.mp hy with rfl | hy'
    · rw [dist_self]; norm_num
    · rw [Finset.mem_singleton.mp hy']
      change dist (0 : ℝ) (2 : ℝ) < 2 * (3 / 2)
      rw [Real.dist_eq]
      norm_num
    · rw [Finset.mem_singleton.mp hx']
      change dist (2 : ℝ) (0 : ℝ) < 2 * (3 / 2)
      rw [Real.dist_eq]
      norm_num
    · rw [Finset.mem_singleton.mp hx', Finset.mem_singleton.mp hy', dist_self]; norm_num
  have hmem_cech : ({q₀, q₂} : Finset A) ∈ cechComplex A (3 / 2 : ℝ) (by norm_num) :=
    heq ▸ hmem_vr
  obtain ⟨_, z, hz⟩ := mem_cechComplex_iff.mp hmem_cech
  rcases z.2 with hz0 | hz2
  · have h2 := hz q₂ (Finset.mem_insert_of_mem (Finset.mem_singleton_self q₂))
    change dist z.1 (2 : ℝ) < 3 / 2 at h2
    rw [hz0, Real.dist_eq] at h2
    norm_num at h2
  · have h0 := hz q₀ (Finset.mem_insert_self q₀ {q₂})
    change dist z.1 (0 : ℝ) < 3 / 2 at h0
    rw [hz2, Real.dist_eq] at h0
    norm_num at h0

end Witnesses

end AlgebraicTopology.SimplicialComplex.PersistenceInterop
