module

public import PaperLib.Topology.BorsukUlam.InvarianceDomain
public import Mathlib.GroupTheory.ResiduallyFinite
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Instances.CantorSet
public import Mathlib.Topology.Metrizable.Uniformity

import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Topology.Connected.LocallyConnected

/-!
# Surjunctivity, Closed-Manifold Incompressibility, and Residually Finite Shifts

Foundational theory of equivariant maps, surjunctive dynamical systems, topological
incompressibility, closed topological manifold incompressibility, full shift spaces $S^\Gamma$, and
surjunctivity of residually finite shifts over finite-power-incompressible and closed-manifold
alphabets.

## Main declarations

- `Dynamics.IsEquivariant`, `Dynamics.IsSurjunctive`, `Dynamics.IsSurjunctive.isHomeomorph`,
  `Dynamics.IsSurjunctive.toHomeomorph`: equivariance, surjunctivity, and compact Hausdorff
  homeomorphism upgrades.
- `Topology.IsIncompressible`, `Topology.not_isIncompressible_Icc`,
  `Topology.not_isIncompressible_cantorSet`,
  `Topology.IsIncompressible.of_compact_locallyConnected_isOpenMap`,
  `Topology.IsIncompressible.of_compact_manifold`: incompressibility, compressible witnesses, and
  closed topological manifold incompressibility via
  `ChartedSpace.isOpenMap_of_continuous_injective`.
- `Dynamics.ShiftSpace`,
  `Dynamics.ShiftSpace.isSurjunctive_of_residuallyFinite_of_isIncompressible_pi`,
  `Dynamics.ShiftSpace.isSurjunctive_of_residuallyFinite_of_compact_manifold`: full shift spaces
  $S^\Gamma$ and surjunctivity for residually finite groups over finite-power-incompressible and
  closed-manifold alphabets.
-/

@[expose] public section

open Filter Function Set TopologicalSpace UniformSpace
open scoped Pointwise Topology Uniformity

section EquivarianceAndSurjunctivity

namespace Dynamics

variable (Γ : Type*) {X Y Z : Type*} [SMul Γ X] [SMul Γ Y] [SMul Γ Z]

/-- A map $\tau : X \to Y$ is *$\Gamma$-equivariant* if
$\tau(\gamma \cdot x) = \gamma \cdot \tau(x)$ for all $\gamma \in \Gamma$ and $x \in X$. -/
def IsEquivariant (τ : X → Y) : Prop :=
  ∀ (γ : Γ) (x : X), τ (γ • x) = γ • τ x

/-- Definitional unfolding of `Dynamics.IsEquivariant`. -/
theorem isEquivariant_def (τ : X → Y) :
    IsEquivariant Γ τ = ∀ (γ : Γ) (x : X), τ (γ • x) = γ • τ x := rfl

variable {Γ}

/-- Equivalence characterization of `Dynamics.IsEquivariant`. -/
@[simp, grind =]
lemma isEquivariant_iff {τ : X → Y} :
    IsEquivariant Γ τ ↔ ∀ (γ : Γ) (x : X), τ (γ • x) = γ • τ x :=
  Iff.rfl

variable (Γ X) in
/-- The identity map on $X$ is $\Gamma$-equivariant. -/
lemma isEquivariant_id : IsEquivariant Γ (id : X → X) :=
  fun _ _ ↦ rfl

/-- The composition of two $\Gamma$-equivariant maps is $\Gamma$-equivariant. -/
lemma IsEquivariant.comp {σ : Y → Z} {τ : X → Y} (hσ : IsEquivariant Γ σ)
    (hτ : IsEquivariant Γ τ) : IsEquivariant Γ (σ ∘ τ) :=
  fun γ x ↦ by simp only [Function.comp_apply, hτ γ x, hσ γ (τ x)]

/-- Every iterate $\tau^{[n]}$ of a $\Gamma$-equivariant self-map is $\Gamma$-equivariant. -/
lemma IsEquivariant.iterate {τ : X → X} (hτ : IsEquivariant Γ τ) (n : ℕ) :
    IsEquivariant Γ (τ^[n]) := by
  induction n with
  | zero => exact isEquivariant_id Γ X
  | succ n ih => rw [Function.iterate_succ]; exact ih.comp hτ

/-- The inverse of a $\Gamma$-equivariant equivalence $e : X \simeq Y$ is $\Gamma$-equivariant. -/
lemma IsEquivariant.symm {e : X ≃ Y} (he : IsEquivariant Γ e) : IsEquivariant Γ e.symm := by
  intro γ y
  apply e.injective
  rw [e.apply_symm_apply, he γ (e.symm y), e.apply_symm_apply]

variable (Γ X) [TopologicalSpace X]

/-- A dynamical system $(X, \Gamma)$ is *surjunctive* if every continuous, $\Gamma$-equivariant,
injective map $\tau : X \to X$ is surjective. -/
def IsSurjunctive : Prop :=
  ∀ τ : X → X, Continuous τ → IsEquivariant Γ τ → Function.Injective τ → Function.Surjective τ

/-- Definitional unfolding of `Dynamics.IsSurjunctive`. -/
theorem isSurjunctive_def :
    IsSurjunctive Γ X =
      ∀ τ : X → X, Continuous τ → IsEquivariant Γ τ → Function.Injective τ →
        Function.Surjective τ := rfl

variable {Γ X}

/-- Equivalence characterization of `Dynamics.IsSurjunctive`. -/
@[simp, grind =]
lemma isSurjunctive_iff :
    IsSurjunctive Γ X ↔
      ∀ τ : X → X, Continuous τ → IsEquivariant Γ τ → Function.Injective τ →
        Function.Surjective τ :=
  Iff.rfl

/-- On a compact Hausdorff space $X$, every continuous, $\Gamma$-equivariant, injective self-map
of a surjunctive system $(X, \Gamma)$ is a homeomorphism. -/
lemma IsSurjunctive.isHomeomorph [CompactSpace X] [T2Space X] (h : IsSurjunctive Γ X) {τ : X → X}
    (hcont : Continuous τ) (hequiv : IsEquivariant Γ τ) (hinj : Function.Injective τ) :
    IsHomeomorph τ :=
  isHomeomorph_iff_continuous_bijective.mpr ⟨hcont, hinj, h τ hcont hequiv hinj⟩

/-- Construct the homeomorphism $X \simeq_t X$ from a continuous, $\Gamma$-equivariant, injective
self-map of a compact Hausdorff surjunctive system $(X, \Gamma)$. -/
noncomputable def IsSurjunctive.toHomeomorph [CompactSpace X] [T2Space X] (h : IsSurjunctive Γ X)
    {τ : X → X} (hcont : Continuous τ) (hequiv : IsEquivariant Γ τ)
    (hinj : Function.Injective τ) : X ≃ₜ X :=
  (h.isHomeomorph hcont hequiv hinj).homeomorph τ

/-- Coercion of `IsSurjunctive.toHomeomorph` recovers $\tau$. -/
@[simp]
lemma IsSurjunctive.coe_toHomeomorph [CompactSpace X] [T2Space X] (h : IsSurjunctive Γ X)
    {τ : X → X} (hcont : Continuous τ) (hequiv : IsEquivariant Γ τ)
    (hinj : Function.Injective τ) :
    ⇑(h.toHomeomorph hcont hequiv hinj) = τ :=
  rfl

/-- Applying the inverse of `IsSurjunctive.toHomeomorph` to $\tau(x)$ recovers $x$. -/
@[simp]
lemma IsSurjunctive.toHomeomorph_symm_apply [CompactSpace X] [T2Space X] (h : IsSurjunctive Γ X)
    {τ : X → X} (hcont : Continuous τ) (hequiv : IsEquivariant Γ τ)
    (hinj : Function.Injective τ) (x : X) :
    (h.toHomeomorph hcont hequiv hinj).symm (τ x) = x :=
  (h.toHomeomorph hcont hequiv hinj).symm_apply_apply x

/-- Surjunctivity is preserved under $\Gamma$-equivariant homeomorphisms. -/
lemma IsSurjunctive.of_equivariant_homeomorph [TopologicalSpace Y] (e : X ≃ₜ Y)
    (he : IsEquivariant Γ e) (h : IsSurjunctive Γ X) : IsSurjunctive Γ Y := by
  intro τ hcont hequiv hinj
  have hτ' : Surjective (e.symm ∘ τ ∘ e) :=
    h (e.symm ∘ τ ∘ e) (e.symm.continuous.comp (hcont.comp e.continuous))
      ((IsEquivariant.symm (e := e.toEquiv) he).comp (hequiv.comp he))
      (e.symm.injective.comp (hinj.comp e.injective))
  intro y
  obtain ⟨x, hx⟩ := hτ' (e.symm y)
  exact ⟨e x, by
    simpa only [Function.comp_apply, Homeomorph.symm_apply_eq,
      Homeomorph.apply_symm_apply] using congrArg e hx⟩

variable (Γ X) in
/-- Every dynamical system on a finite phase space $X$ is surjunctive. -/
lemma IsSurjunctive.of_finite [Finite X] : IsSurjunctive Γ X :=
  fun _ _ _ hinj ↦ Finite.surjective_of_injective hinj

end Dynamics

end EquivarianceAndSurjunctivity

section IncompressibilityAndManifolds

namespace Topology

variable (X : Type*) [TopologicalSpace X]

/-- A topological space $X$ is *incompressible* if every continuous injective self-map
$f : X \to X$ is surjective. -/
def IsIncompressible : Prop :=
  ∀ f : X → X, Continuous f → Function.Injective f → Function.Surjective f

/-- Definitional unfolding of `Topology.IsIncompressible`. -/
theorem isIncompressible_def :
    IsIncompressible X =
      ∀ f : X → X, Continuous f → Function.Injective f → Function.Surjective f := rfl

variable {X}

/-- Equivalence characterization of `Topology.IsIncompressible`. -/
@[simp, grind =]
lemma isIncompressible_iff :
    IsIncompressible X ↔
      ∀ f : X → X, Continuous f → Function.Injective f → Function.Surjective f :=
  Iff.rfl

/-- A compact Hausdorff space $X$ is incompressible iff every topological embedding $X \to X$ is
surjective. -/
lemma isIncompressible_iff_isEmbedding [CompactSpace X] [T2Space X] :
    IsIncompressible X ↔ ∀ f : X → X, Topology.IsEmbedding f → Function.Surjective f :=
  ⟨fun h f hf ↦ h f hf.continuous hf.injective,
    fun h f hcont hinj ↦ h f (hcont.isClosedEmbedding hinj).isEmbedding⟩

/-- A compact Hausdorff space $X$ is incompressible iff no proper subset of $X$ is homeomorphic to
$X$. -/
lemma isIncompressible_iff_forall_homeomorph_subset [CompactSpace X] [T2Space X] :
    IsIncompressible X ↔ ∀ s : Set X, Nonempty (X ≃ₜ s) → s = Set.univ := by
  rw [isIncompressible_iff_isEmbedding]
  constructor
  · intro h s ⟨e⟩
    have hsurj : Surjective ((Subtype.val : s → X) ∘ e) :=
      h _ (Topology.IsEmbedding.subtypeVal.comp e.isEmbedding)
    rw [← range_eq_univ, range_comp, Surjective.range_eq e.surjective, image_univ,
      Subtype.range_coe] at hsurj
    exact hsurj
  · intro h f hf
    rw [← range_eq_univ]
    exact h (range f) ⟨hf.toHomeomorph⟩

variable (X) in
/-- Every finite topological space is incompressible. -/
lemma IsIncompressible.of_finite [Finite X] : IsIncompressible X :=
  fun _ _ hinj ↦ Finite.surjective_of_injective hinj

/-- Incompressibility is preserved under homeomorphisms. -/
lemma IsIncompressible.of_homeomorph {Y : Type*} [TopologicalSpace Y] (e : X ≃ₜ Y)
    (h : IsIncompressible X) : IsIncompressible Y := by
  intro f hcont hinj
  have h' : Surjective (e.symm ∘ f ∘ e) :=
    h _ (e.symm.continuous.comp (hcont.comp e.continuous))
      (e.symm.injective.comp (hinj.comp e.injective))
  intro y
  obtain ⟨x, hx⟩ := h' (e.symm y)
  exact ⟨e x, by
    simpa only [Function.comp_apply, Homeomorph.symm_apply_eq,
      Homeomorph.apply_symm_apply] using congrArg e hx⟩

/-- The halving map $x \mapsto x / 2$ on $[0, 1] \subset \mathbb{R}$. -/
noncomputable def unitIntervalHalfMap (x : Set.Icc (0 : ℝ) 1) : Set.Icc (0 : ℝ) 1 :=
  ⟨(x : ℝ) / 2, ⟨by linarith [x.2.1], by linarith [x.2.2]⟩⟩

/-- Real coordinate of `Topology.unitIntervalHalfMap`. -/
@[simp]
lemma coe_unitIntervalHalfMap (x : Set.Icc (0 : ℝ) 1) :
    (unitIntervalHalfMap x : ℝ) = (x : ℝ) / 2 :=
  rfl

/-- The closed unit interval $[0, 1] \subset \mathbb{R}$ is compressible (via $x \mapsto x / 2$). -/
theorem not_isIncompressible_Icc : ¬ IsIncompressible (Set.Icc (0 : ℝ) 1) := by
  intro h
  have hcont : Continuous unitIntervalHalfMap :=
    Continuous.subtype_mk (continuous_subtype_val.div_const 2) _
  have hinj : Injective unitIntervalHalfMap := fun x y hxy ↦ by
    ext; have hval : (x : ℝ) / 2 = (y : ℝ) / 2 := congrArg Subtype.val hxy; linarith
  obtain ⟨x, hx⟩ := h unitIntervalHalfMap hcont hinj ⟨1, by norm_num, by norm_num⟩
  have hval : (x : ℝ) / 2 = 1 := congrArg Subtype.val hx
  linarith [x.2.2]

/-- The point $1$ belongs to the ternary Cantor set. -/
lemma one_mem_cantorSet : (1 : ℝ) ∈ cantorSet := by
  refine Set.mem_iInter.mpr fun n ↦ ?_
  induction n with
  | zero => exact ⟨by norm_num, by norm_num⟩
  | succ n ih => exact Or.inr ⟨1, ih, by norm_num⟩

/-- The contraction map $x \mapsto x / 3$ on the ternary Cantor set. -/
noncomputable def cantorSetThirdMap (x : cantorSet) : cantorSet :=
  ⟨(x : ℝ) / 3, cantorSet_eq_union_halves.ge (Or.inl ⟨x.1, x.2, rfl⟩)⟩

/-- Real coordinate of `Topology.cantorSetThirdMap`. -/
@[simp]
lemma coe_cantorSetThirdMap (x : cantorSet) :
    (cantorSetThirdMap x : ℝ) = (x : ℝ) / 3 :=
  rfl

/-- The ternary Cantor set is compressible (via $x \mapsto x / 3$). -/
theorem not_isIncompressible_cantorSet : ¬ IsIncompressible cantorSet := by
  intro h
  have hcont : Continuous cantorSetThirdMap :=
    Continuous.subtype_mk (continuous_subtype_val.div_const 3) _
  have hinj : Injective cantorSetThirdMap := fun x y hxy ↦ by
    ext; have hval : (x : ℝ) / 3 = (y : ℝ) / 3 := congrArg Subtype.val hxy; linarith
  obtain ⟨x, hx⟩ := h cantorSetThirdMap hcont hinj ⟨1, one_mem_cantorSet⟩
  have hval : (x : ℝ) / 3 = 1 := congrArg Subtype.val hx
  linarith [(cantorSet_subset_unitInterval x.2).2]

/-- Every compact Hausdorff locally connected space in which every continuous injective self-map is
open is incompressible. -/
theorem IsIncompressible.of_compact_locallyConnected_isOpenMap {M : Type*}
    [TopologicalSpace M] [CompactSpace M] [T2Space M] [LocallyConnectedSpace M]
    (hopen : ∀ f : M → M, Continuous f → Function.Injective f → IsOpenMap f) :
    IsIncompressible M := by
  intro f hf_cont hf_inj
  have hf_open : IsOpenMap f := hopen f hf_cont hf_inj
  have hf_img_eq : ∀ x : M, f '' connectedComponent x = connectedComponent (f x) := fun x ↦ by
    have hsub : f '' connectedComponent x ⊆ connectedComponent (f x) :=
      (isConnected_connectedComponent.image f hf_cont.continuousOn).subset_connectedComponent
        (mem_image_of_mem f mem_connectedComponent)
    have hcl : IsClosed (f '' connectedComponent x) :=
      (isClosed_connectedComponent.isCompact.image hf_cont).isClosed
    have hop : IsOpen (f '' connectedComponent x) := hf_open _ isOpen_connectedComponent
    have hclop_sub : IsClopen ((Subtype.val : connectedComponent (f x) → M) ⁻¹'
        (f '' connectedComponent x)) :=
      ⟨hcl.preimage continuous_subtype_val, hop.preimage continuous_subtype_val⟩
    have : PreconnectedSpace (connectedComponent (f x)) :=
      Subtype.preconnectedSpace isPreconnected_connectedComponent
    rcases isClopen_iff.mp hclop_sub with hempty | huniv
    · exfalso
      have hmem : (⟨f x, hsub (mem_image_of_mem f mem_connectedComponent)⟩ :
          connectedComponent (f x)) ∈
          (Subtype.val : connectedComponent (f x) → M) ⁻¹' (f '' connectedComponent x) :=
        mem_image_of_mem f mem_connectedComponent
      rw [hempty] at hmem; exact hmem
    · refine Subset.antisymm hsub fun z hz ↦ ?_
      have hmem : (⟨z, hz⟩ : connectedComponent (f x)) ∈ Set.univ := trivial
      rw [← huniv] at hmem; exact hmem
  let F : ConnectedComponents M → ConnectedComponents M :=
    Quotient.map' f fun a b (hab : connectedComponent a = connectedComponent b) ↦ by
      have hb : b ∈ connectedComponent a := hab ▸ mem_connectedComponent
      exact connectedComponent_eq
        ((isConnected_connectedComponent.image f hf_cont.continuousOn).subset_connectedComponent
          (mem_image_of_mem f mem_connectedComponent) (mem_image_of_mem f hb))
  have hF_mk : ∀ x : M, F (ConnectedComponents.mk x) = ConnectedComponents.mk (f x) := fun _ ↦ rfl
  have hF_inj : Function.Injective F := by
    intro c₁ c₂ hc
    obtain ⟨x₁, rfl⟩ := ConnectedComponents.surjective_coe c₁
    obtain ⟨x₂, rfl⟩ := ConnectedComponents.surjective_coe c₂
    rw [hF_mk, hF_mk] at hc
    have hcomp_eq : connectedComponent (f x₁) = connectedComponent (f x₂) :=
      ConnectedComponents.coe_eq_coe.mp hc
    have hfx₂ : f x₂ ∈ f '' connectedComponent x₁ := by
      rw [hf_img_eq x₁, hcomp_eq]; exact mem_connectedComponent
    obtain ⟨w, hw, hfw⟩ := hfx₂
    have hwx₂ : w = x₂ := hf_inj hfw
    exact ConnectedComponents.coe_eq_coe.mpr (connectedComponent_eq (hwx₂ ▸ hw))
  have hF_surj : Function.Surjective F := Finite.surjective_of_injective hF_inj
  intro y
  obtain ⟨c, hc⟩ := hF_surj (ConnectedComponents.mk y)
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
  rw [hF_mk] at hc
  have hy_comp : y ∈ connectedComponent (f x) := by
    rw [ConnectedComponents.coe_eq_coe.mp hc]; exact mem_connectedComponent
  rw [← hf_img_eq x] at hy_comp
  rcases hy_comp with ⟨z, _, rfl⟩
  exact ⟨z, rfl⟩

/-- **Closed topological manifold incompressibility**: every compact Hausdorff topological
$n$-manifold without boundary (`[ChartedSpace (EuclideanSpace ℝ (Fin n)) M]`) is incompressible. -/
theorem IsIncompressible.of_compact_manifold (n : ℕ) {M : Type*} [TopologicalSpace M]
    [CompactSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] :
    IsIncompressible M := by
  have : LocallyConnectedSpace M :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin n)) M
  exact IsIncompressible.of_compact_locallyConnected_isOpenMap fun f hf_cont hf_inj ↦
    ChartedSpace.isOpenMap_of_continuous_injective n hf_cont hf_inj

end Topology

namespace Dynamics

/-- Every dynamical system on an incompressible phase space is surjunctive. -/
lemma IsSurjunctive.of_isIncompressible {Γ X : Type*} [SMul Γ X] [TopologicalSpace X]
    (h : Topology.IsIncompressible X) : IsSurjunctive Γ X :=
  fun f hcont _ hinj ↦ h f hcont hinj

/-- A space carrying a trivial $\Gamma$-action is incompressible iff $(X, \Gamma)$ is
surjunctive. -/
lemma _root_.Topology.isIncompressible_iff_isSurjunctive_of_forall_smul_eq {Γ X : Type*}
    [SMul Γ X] [TopologicalSpace X] (htriv : ∀ (γ : Γ) (x : X), γ • x = x) :
    Topology.IsIncompressible X ↔ IsSurjunctive Γ X :=
  ⟨IsSurjunctive.of_isIncompressible,
    fun h f hcont hinj ↦ h f hcont (fun γ x ↦ by rw [htriv, htriv]) hinj⟩

end Dynamics

end IncompressibilityAndManifolds

section ShiftSpacesAndResiduallyFinite

namespace Dynamics

/-- The configuration space $S^\Gamma = (\Gamma \to S)$, carrying the product topology and left
shift action $(\gamma \cdot x)(\gamma') = x(\gamma^{-1}\gamma')$. -/
def ShiftSpace (Γ S : Type*) : Type _ := Γ → S

namespace ShiftSpace

variable {Γ S S' S'' : Type*}

/-- View a configuration in `ShiftSpace Γ S` as a function `Γ → S`. -/
def toFun (x : ShiftSpace Γ S) : Γ → S := x

/-- Construct a configuration in `ShiftSpace Γ S` from a function `Γ → S`. -/
def ofFun (f : Γ → S) : ShiftSpace Γ S := f

/-- Coercion from `ShiftSpace Γ S` to functions `Γ → S`. -/
instance instCoeFun : CoeFun (ShiftSpace Γ S) (fun _ ↦ Γ → S) := ⟨toFun⟩

@[simp] lemma toFun_ofFun (f : Γ → S) : toFun (ofFun f) = f := rfl

@[simp] lemma ofFun_toFun (x : ShiftSpace Γ S) : ofFun (toFun x) = x := rfl

@[simp] lemma ofFun_apply (f : Γ → S) (γ : Γ) : ofFun f γ = f γ := rfl

@[ext] lemma ext {x y : ShiftSpace Γ S} (h : ∀ γ : Γ, x γ = y γ) : x = y := funext h

/-- The constant configuration in `ShiftSpace Γ S` taking value $s \in S$ everywhere. -/
def const (s : S) : ShiftSpace Γ S := ofFun fun _ ↦ s

@[simp] lemma const_apply (s : S) (γ : Γ) : (const s : ShiftSpace Γ S) γ = s := rfl

lemma const_injective [Nonempty Γ] : Function.Injective (const : S → ShiftSpace Γ S) :=
  fun _ _ hab ↦ let ⟨γ⟩ := ‹Nonempty Γ›; congrFun hab γ

/-- Product topology on `ShiftSpace Γ S`. -/
instance instTopologicalSpace [TopologicalSpace S] : TopologicalSpace (ShiftSpace Γ S) :=
  inferInstanceAs (TopologicalSpace (Γ → S))

/-- Product uniformity on `ShiftSpace Γ S`. -/
instance instUniformSpace [UniformSpace S] : UniformSpace (ShiftSpace Γ S) :=
  inferInstanceAs (UniformSpace (Γ → S))

/-- Tychonoff compactness of `ShiftSpace Γ S`. -/
instance instCompactSpace [TopologicalSpace S] [CompactSpace S] : CompactSpace (ShiftSpace Γ S) :=
  inferInstanceAs (CompactSpace (Γ → S))

/-- Hausdorff separation on `ShiftSpace Γ S`. -/
instance instT2Space [TopologicalSpace S] [T2Space S] : T2Space (ShiftSpace Γ S) :=
  inferInstanceAs (T2Space (Γ → S))

/-- Second countability of `ShiftSpace Γ S` for countable $\Gamma$. -/
instance instSecondCountableTopology [Countable Γ] [TopologicalSpace S]
    [SecondCountableTopology S] : SecondCountableTopology (ShiftSpace Γ S) :=
  inferInstanceAs (SecondCountableTopology (Γ → S))

/-- Metrizability of `ShiftSpace Γ S` for countable $\Gamma$ and metrizable $S$. -/
instance instMetrizableSpace [Countable Γ] [TopologicalSpace S]
    [MetrizableSpace S] : MetrizableSpace (ShiftSpace Γ S) := by
  let _ : UniformSpace S := pseudoMetrizableSpaceUniformity S
  have := pseudoMetrizableSpaceUniformity_countably_generated S
  have : (𝓤 (ShiftSpace Γ S)).IsCountablyGenerated := by
    change (𝓤 (Γ → S)).IsCountablyGenerated; rw [Pi.uniformity]; exact inferInstance
  have := UniformSpace.pseudoMetrizableSpace (X := ShiftSpace Γ S)
  exact PseudoMetrizableSpace.toMetrizableSpace

/-- Product measurable space structure on `ShiftSpace Γ S`. -/
instance instMeasurableSpace [MeasurableSpace S] : MeasurableSpace (ShiftSpace Γ S) :=
  inferInstanceAs (MeasurableSpace (Γ → S))

/-- Borel space structure on `ShiftSpace Γ S` for countable $\Gamma$ and second-countable $S$. -/
instance instBorelSpace [Countable Γ] [TopologicalSpace S] [SecondCountableTopology S]
    [MeasurableSpace S] [BorelSpace S] : BorelSpace (ShiftSpace Γ S) :=
  inferInstanceAs (BorelSpace (Γ → S))

/-- Pointwise group structure on `ShiftSpace Γ S`. -/
instance instGroup [Group S] : Group (ShiftSpace Γ S) := inferInstanceAs (Group (Γ → S))

/-- Pointwise commutative group structure on `ShiftSpace Γ S`. -/
instance instCommGroup [CommGroup S] : CommGroup (ShiftSpace Γ S) :=
  inferInstanceAs (CommGroup (Γ → S))

/-- Pointwise additive group structure on `ShiftSpace Γ S`. -/
instance instAddGroup [AddGroup S] : AddGroup (ShiftSpace Γ S) := inferInstanceAs (AddGroup (Γ → S))

/-- Pointwise commutative additive group structure on `ShiftSpace Γ S`. -/
instance instAddCommGroup [AddCommGroup S] : AddCommGroup (ShiftSpace Γ S) :=
  inferInstanceAs (AddCommGroup (Γ → S))

/-- Pointwise topological group structure on `ShiftSpace Γ S`. -/
instance instIsTopologicalGroup [TopologicalSpace S] [Group S] [IsTopologicalGroup S] :
    IsTopologicalGroup (ShiftSpace Γ S) := inferInstanceAs (IsTopologicalGroup (Γ → S))

/-- Pointwise topological additive group structure on `ShiftSpace Γ S`. -/
instance instIsTopologicalAddGroup [TopologicalSpace S] [AddGroup S] [IsTopologicalAddGroup S] :
    IsTopologicalAddGroup (ShiftSpace Γ S) := inferInstanceAs (IsTopologicalAddGroup (Γ → S))

/-- Nontriviality of `ShiftSpace Γ S`. -/
instance instNontrivial [Nonempty Γ] [Nontrivial S] : Nontrivial (ShiftSpace Γ S) :=
  inferInstanceAs (Nontrivial (Γ → S))

/-- Finiteness of `ShiftSpace Γ S` when $\Gamma$ and $S$ are finite. -/
instance instFinite [Finite Γ] [Finite S] : Finite (ShiftSpace Γ S) :=
  inferInstanceAs (Finite (Γ → S))

/-- Discrete topology on `ShiftSpace Γ S` when $\Gamma$ is finite and $S$ is discrete. -/
instance instDiscreteTopology [Finite Γ] [TopologicalSpace S] [DiscreteTopology S] :
    DiscreteTopology (ShiftSpace Γ S) :=
  inferInstanceAs (DiscreteTopology (Γ → S))

@[simp] lemma one_apply [Group S] (γ : Γ) : (1 : ShiftSpace Γ S) γ = 1 := rfl

@[simp] lemma mul_apply [Group S] (x y : ShiftSpace Γ S) (γ : Γ) : (x * y) γ = x γ * y γ := rfl

@[simp] lemma inv_apply [Group S] (x : ShiftSpace Γ S) (γ : Γ) : (x⁻¹) γ = (x γ)⁻¹ := rfl

@[simp] lemma zero_apply [AddGroup S] (γ : Γ) : (0 : ShiftSpace Γ S) γ = 0 := rfl

@[simp] lemma add_apply [AddGroup S] (x y : ShiftSpace Γ S) (γ : Γ) : (x + y) γ = x γ + y γ := rfl

@[simp] lemma neg_apply [AddGroup S] (x : ShiftSpace Γ S) (γ : Γ) : (-x) γ = -(x γ) := rfl

lemma continuous_eval [TopologicalSpace S] (γ : Γ) : Continuous (fun x : ShiftSpace Γ S ↦ x γ) :=
  continuous_apply γ

lemma continuous_iff {α : Type*} [TopologicalSpace α] [TopologicalSpace S]
    {f : α → ShiftSpace Γ S} : Continuous f ↔ ∀ γ : Γ, Continuous (fun a ↦ f a γ) :=
  continuous_pi_iff

lemma uniformContinuous_eval [UniformSpace S] (γ : Γ) :
    UniformContinuous (fun x : ShiftSpace Γ S ↦ x γ) := Pi.uniformContinuous_proj (fun _ ↦ S) γ

lemma uniformContinuous_const [UniformSpace S] : UniformContinuous (const : S → ShiftSpace Γ S) :=
  uniformContinuous_pi.mpr fun _ ↦ uniformContinuous_id

/-- Left shift action of $\Gamma$ on `ShiftSpace Γ S`:
$(\gamma \cdot x)(\gamma') = x(\gamma^{-1}\gamma')$. -/
instance instMulAction [Group Γ] : MulAction Γ (ShiftSpace Γ S) where
  smul γ x := ofFun fun γ' ↦ x (γ⁻¹ * γ')
  one_smul x := ext fun γ' ↦ by change x (1⁻¹ * γ') = x γ'; rw [inv_one, one_mul]
  mul_smul γ₁ γ₂ x := ext fun γ' ↦ by
    change x ((γ₁ * γ₂)⁻¹ * γ') = x (γ₂⁻¹ * (γ₁⁻¹ * γ')); rw [mul_inv_rev, mul_assoc]

@[simp] lemma smul_apply [Group Γ] (γ : Γ) (x : ShiftSpace Γ S) (γ' : Γ) :
    (γ • x) γ' = x (γ⁻¹ * γ') := rfl

@[simp] lemma smul_const [Group Γ] (γ : Γ) (s : S) :
    γ • (const s : ShiftSpace Γ S) = const s := rfl

/-- Continuity of the left shift action in the configuration variable. -/
instance instContinuousConstSMul [Group Γ] [TopologicalSpace S] :
    ContinuousConstSMul Γ (ShiftSpace Γ S) where
  continuous_const_smul γ := continuous_pi fun γ' ↦ continuous_eval (γ⁻¹ * γ')

/-- Group-automorphism left shift action when $S$ is a group. -/
instance instMulDistribMulAction [Group Γ] [Group S] : MulDistribMulAction Γ (ShiftSpace Γ S) where
  smul_one _ := rfl
  smul_mul _ _ _ := rfl

/-- Additive-group-automorphism left shift action when $S$ is an additive group. -/
instance instDistribMulAction [Group Γ] [AddGroup S] : DistribMulAction Γ (ShiftSpace Γ S) where
  smul_zero _ := rfl
  smul_add _ _ _ := rfl

/-- Continuous group automorphism $x \mapsto \gamma \cdot x$ of `ShiftSpace Γ S`. -/
@[simps! apply symm_apply]
def toContinuousMulEquiv [Group Γ] [Group S] [TopologicalSpace S] (γ : Γ) :
    ShiftSpace Γ S ≃ₜ* ShiftSpace Γ S where
  __ := MulDistribMulAction.toMulEquiv (ShiftSpace Γ S) γ
  continuous_toFun := continuous_const_smul γ
  continuous_invFun := continuous_const_smul γ⁻¹

/-- Continuous additive group automorphism $x \mapsto \gamma \cdot x$ of `ShiftSpace Γ S`. -/
@[simps! apply symm_apply]
def toContinuousAddEquiv [Group Γ] [AddGroup S] [TopologicalSpace S] (γ : Γ) :
    ShiftSpace Γ S ≃ₜ+ ShiftSpace Γ S where
  __ := DistribMulAction.toAddEquiv (ShiftSpace Γ S) γ
  continuous_toFun := continuous_const_smul γ
  continuous_invFun := continuous_const_smul γ⁻¹

/-- The pointwise map `ShiftSpace Γ S → ShiftSpace Γ S'` induced by $f : S \to S'$. -/
def map (f : S → S') (x : ShiftSpace Γ S) : ShiftSpace Γ S' := ofFun fun γ ↦ f (x γ)

@[simp] lemma map_apply (f : S → S') (x : ShiftSpace Γ S) (γ : Γ) : map f x γ = f (x γ) := rfl

@[simp] lemma map_id : map (id : S → S) = (id : ShiftSpace Γ S → ShiftSpace Γ S) := rfl

lemma map_comp (g : S' → S'') (f : S → S') : map (Γ := Γ) (g ∘ f) = map g ∘ map f := rfl

lemma continuous_map [TopologicalSpace S] [TopologicalSpace S'] {f : S → S'} (hf : Continuous f) :
    Continuous (map (Γ := Γ) f) := continuous_pi fun γ ↦ hf.comp (continuous_eval γ)

lemma isEquivariant_map [Group Γ] (f : S → S') : IsEquivariant Γ (map (Γ := Γ) f) := fun _ _ ↦ rfl

lemma injective_map {f : S → S'} (hf : Function.Injective f) :
    Function.Injective (map (Γ := Γ) f) := fun _ _ hxy ↦ ext fun γ ↦ hf (congrFun hxy γ)

lemma surjective_map_iff [Nonempty Γ] {f : S → S'} :
    Function.Surjective (map (Γ := Γ) f) ↔ Function.Surjective f :=
  ⟨fun hsurj s' ↦ let ⟨γ₀⟩ := ‹Nonempty Γ›; let ⟨x, hx⟩ := hsurj (const s'); ⟨x γ₀, congrFun hx γ₀⟩,
    fun hsurj y ↦ ⟨ofFun fun γ ↦ Classical.choose (hsurj (y γ)),
      ext fun γ ↦ Classical.choose_spec (hsurj (y γ))⟩⟩

/-- Set of configurations in `ShiftSpace Γ S` fixed by a subgroup $N \le \Gamma$. -/
def fixedBy [Group Γ] (N : Subgroup Γ) : Set (ShiftSpace Γ S) :=
  {x : ShiftSpace Γ S | ∀ h ∈ N, h • x = x}

@[simp] lemma mem_fixedBy_iff [Group Γ] {N : Subgroup Γ} {x : ShiftSpace Γ S} :
    x ∈ fixedBy (S := S) N ↔ ∀ h ∈ N, h • x = x := Iff.rfl

/-- For a normal subgroup $N \trianglelefteq \Gamma$, `fixedBy N` is homeomorphic to
$(\Gamma / N) \to S$. -/
noncomputable def fixedBySubgroupHomeomorphQuotientPi [Group Γ] [TopologicalSpace S]
    (N : Subgroup Γ) [hN : N.Normal] :
    fixedBy (S := S) N ≃ₜ (Γ ⧸ N → S) where
  toFun x := Quotient.lift (fun γ : Γ ↦ x.1 γ) fun a b hab ↦ by
    have hmem : a * b⁻¹ ∈ N := by
      have h' : a⁻¹ * b ∈ N := QuotientGroup.leftRel_apply.mp hab
      have hconj : a * (a⁻¹ * b)⁻¹ * a⁻¹ = a * b⁻¹ := by group
      rw [← hconj]
      exact hN.conj_mem _ (N.inv_mem h') a
    have hfix := congrArg (fun z : ShiftSpace Γ S ↦ z a) (x.2 (a * b⁻¹) hmem)
    simpa [ShiftSpace.smul_apply, mul_inv_rev, mul_assoc] using hfix.symm
  invFun f := ⟨ofFun fun γ ↦ f (QuotientGroup.mk γ), fun h hh ↦ ext fun γ ↦ by
    change f (QuotientGroup.mk (h⁻¹ * γ)) = f (QuotientGroup.mk γ)
    have hmk : QuotientGroup.mk (s := N) (h⁻¹ * γ) = QuotientGroup.mk γ := by
      rw [QuotientGroup.eq]
      have hconj : (h⁻¹ * γ)⁻¹ * γ = γ⁻¹ * h * (γ⁻¹)⁻¹ := by group
      rw [hconj]
      exact hN.conj_mem h hh γ⁻¹
    rw [hmk]⟩
  left_inv x := Subtype.ext <| ext fun γ ↦ rfl
  right_inv f := funext fun q ↦ by obtain ⟨γ, rfl⟩ := QuotientGroup.mk_surjective q; rfl
  continuous_toFun := continuous_pi fun q ↦ by
    obtain ⟨γ, rfl⟩ := QuotientGroup.mk_surjective q
    exact (continuous_eval γ).comp continuous_subtype_val
  continuous_invFun := Continuous.subtype_mk
    (continuous_pi fun γ ↦ continuous_apply (QuotientGroup.mk γ)) _

/-- When $\Gamma$ is residually finite, the union of `fixedBy N.toSubgroup` over all finite-index
normal subgroups $N \trianglelefteq \Gamma$ is dense in `ShiftSpace Γ S`. -/
theorem dense_iUnion_fixedBy_finiteIndex [Group Γ] [Group.ResiduallyFinite Γ]
    [TopologicalSpace S] :
    Dense (⋃ N : FiniteIndexNormalSubgroup Γ, fixedBy (S := S) N.toSubgroup) := by
  rw [dense_iff_inter_open]
  intro U hU ⟨x, hxU⟩
  have hU_pi : @IsOpen (Γ → S) Pi.topologicalSpace U := hU
  obtain ⟨I, u, hu, hIU⟩ := isOpen_pi_iff.mp hU_pi x hxU
  classical
  let pairs : Finset (Γ × Γ) := (I ×ˢ I).filter fun p ↦ p.1 ≠ p.2
  have hchoose : ∀ p : pairs, ∃ N : FiniteIndexNormalSubgroup Γ,
      (p.1.1 : Γ ⧸ N.toSubgroup) ≠ (p.1.2 : Γ ⧸ N.toSubgroup) := fun p ↦ by
    have hne1 : p.1.1⁻¹ * p.1.2 ≠ 1 :=
      fun h1 ↦ (Finset.mem_filter.mp p.2).2 (inv_mul_eq_one.mp h1)
    obtain ⟨N, hnot⟩ := Group.exists_finiteIndexNormalSubgroup_notMem (p.1.1⁻¹ * p.1.2) hne1
    exact ⟨N, fun heq ↦ hnot (QuotientGroup.eq.mp heq)⟩
  choose Nf hNf using hchoose
  let Nsub : Subgroup Γ := ⨅ p : pairs, (Nf p).toSubgroup
  have hNnorm : Nsub.Normal := Subgroup.normal_iInf_normal fun p ↦ (Nf p).isNormal'
  have hNfin : Nsub.FiniteIndex := Subgroup.finiteIndex_iInf fun p ↦ (Nf p).isFiniteIndex'
  let N : FiniteIndexNormalSubgroup Γ := ⟨Nsub, hNnorm, hNfin⟩
  have hinj_I : Set.InjOn (QuotientGroup.mk (s := N.toSubgroup)) (I : Set Γ) := by
    intro a ha b hb hab
    by_contra hne
    have hp : (a, b) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hne⟩
    refine hNf ⟨(a, b), hp⟩ ?_
    rw [QuotientGroup.eq] at hab ⊢
    exact (iInf_le (fun q : pairs ↦ (Nf q).toSubgroup) ⟨(a, b), hp⟩) hab
  let f : Γ ⧸ N.toSubgroup → S := fun q ↦
    if h : ∃ a ∈ I, QuotientGroup.mk (s := N.toSubgroup) a = q then x h.choose else x 1
  let y := (fixedBySubgroupHomeomorphQuotientPi (S := S) N.toSubgroup).symm f
  refine ⟨y.1, ⟨?_, mem_iUnion.mpr ⟨N, y.2⟩⟩⟩
  refine hIU fun a ha ↦ ?_
  have hex : ∃ b ∈ I, QuotientGroup.mk (s := N.toSubgroup) b =
      QuotientGroup.mk (s := N.toSubgroup) a := ⟨a, ha, rfl⟩
  have hval : y.1 a = x a := by
    change f (QuotientGroup.mk (s := N.toSubgroup) a) = x a
    simp only [f, hex, ↓reduceDIte]
    exact congrArg x (hinj_I hex.choose_spec.1 ha hex.choose_spec.2)
  rw [hval]
  exact (hu a ha).2

/-- **Surjunctivity of residually finite shifts over finite-power-incompressible alphabets**: if
$\Gamma$ is residually finite and $S$ is compact Hausdorff with `Fin k → S` incompressible for
every $k \in \mathbb{N}$, then `ShiftSpace Γ S` is surjunctive. -/
theorem isSurjunctive_of_residuallyFinite_of_isIncompressible_pi [Group Γ]
    [Group.ResiduallyFinite Γ] [TopologicalSpace S] [CompactSpace S] [T2Space S]
    (hinc : ∀ k : ℕ, Topology.IsIncompressible (Fin k → S)) :
    IsSurjunctive Γ (ShiftSpace Γ S) := by
  intro τ hcont hequiv hinj
  rw [← Set.range_eq_univ]
  have hcl : IsClosed (Set.range τ) := (isCompact_range hcont).isClosed
  have hdense : Dense (Set.range τ) := by
    refine dense_iUnion_fixedBy_finiteIndex.mono (iUnion_subset fun N ↦ ?_)
    have hNfin : Finite (Γ ⧸ N.toSubgroup) := Subgroup.finite_quotient_of_finiteIndex
    have _ : Fintype (Γ ⧸ N.toSubgroup) := Fintype.ofFinite (Γ ⧸ N.toSubgroup)
    let eFin : (Γ ⧸ N.toSubgroup) ≃ Fin (Fintype.card (Γ ⧸ N.toSubgroup)) :=
      Fintype.equivFin (Γ ⧸ N.toSubgroup)
    have hinc_quot : Topology.IsIncompressible (Γ ⧸ N.toSubgroup → S) :=
      (hinc (Fintype.card (Γ ⧸ N.toSubgroup))).of_homeomorph (Homeomorph.piCongrLeft eFin.symm)
    have hinc_fix : Topology.IsIncompressible (fixedBy (S := S) N.toSubgroup) :=
      hinc_quot.of_homeomorph (fixedBySubgroupHomeomorphQuotientPi N.toSubgroup).symm
    have hmap : ∀ x : fixedBy (S := S) N.toSubgroup, τ x.1 ∈ fixedBy (S := S) N.toSubgroup :=
      fun x h hh ↦ by rw [← hequiv h x.1, x.2 h hh]
    let τN : fixedBy (S := S) N.toSubgroup → fixedBy (S := S) N.toSubgroup :=
      fun x ↦ ⟨τ x.1, hmap x⟩
    have hτN_cont : Continuous τN := Continuous.subtype_mk (hcont.comp continuous_subtype_val) _
    have hτN_inj : Function.Injective τN :=
      fun x₁ x₂ h ↦ Subtype.ext (hinj (congrArg Subtype.val h))
    have hτN_surj : Function.Surjective τN := hinc_fix τN hτN_cont hτN_inj
    intro z hz
    obtain ⟨w, hw⟩ := hτN_surj ⟨z, hz⟩
    exact ⟨w.1, congrArg Subtype.val hw⟩
  rw [← hcl.closure_eq, hdense.closure_eq]

private def euclideanPiProdHomeomorph (k n : ℕ) :
    (Fin k → EuclideanSpace ℝ (Fin n)) ≃ₜ EuclideanSpace ℝ (Fin (k * n)) where
  toFun f := WithLp.toLp 2 fun j : Fin (k * n) ↦
    f (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2
  invFun v := fun i ↦ WithLp.toLp 2 fun r : Fin n ↦ v (finProdFinEquiv (i, r))
  left_inv f := funext fun i ↦ by
    ext r; change (WithLp.toLp 2 fun j : Fin (k * n) ↦
      f (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2) (finProdFinEquiv (i, r)) = f i r
    simp [finProdFinEquiv.symm_apply_apply]
  right_inv v := by
    ext j
    change v (finProdFinEquiv ((finProdFinEquiv.symm j).1, (finProdFinEquiv.symm j).2)) = v j
    rw [Prod.mk.eta, finProdFinEquiv.apply_symm_apply]
  continuous_toFun := by
    rw [← (EuclideanSpace.equiv (Fin (k * n)) ℝ).comp_continuous_iff]
    refine continuous_pi fun j ↦ ?_
    exact (EuclideanSpace.proj (finProdFinEquiv.symm j).2).continuous.comp
      (continuous_apply (finProdFinEquiv.symm j).1)
  continuous_invFun := by
    refine continuous_pi fun i ↦ ?_
    rw [← (EuclideanSpace.equiv (Fin n) ℝ).comp_continuous_iff]
    refine continuous_pi fun r ↦ ?_
    exact (EuclideanSpace.proj (finProdFinEquiv (i, r))).continuous

@[instance_reducible]
private def piChartedSpaceEuclidean (k n : ℕ) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] :
    ChartedSpace (EuclideanSpace ℝ (Fin (k * n))) (Fin k → M) where
  atlas := Set.range fun x : Fin k → M ↦
    (OpenPartialHomeomorph.pi fun i ↦ chartAt (EuclideanSpace ℝ (Fin n)) (x i)).transHomeomorph
      (euclideanPiProdHomeomorph k n)
  chartAt x :=
    (OpenPartialHomeomorph.pi fun i ↦ chartAt (EuclideanSpace ℝ (Fin n)) (x i)).transHomeomorph
      (euclideanPiProdHomeomorph k n)
  mem_chart_source x := fun i _ ↦ mem_chart_source _ (x i)
  chart_mem_atlas x := ⟨x, rfl⟩

/-- **Surjunctivity of residually finite shifts over closed topological manifolds**
(`\[csc-concrete, Corollary 7.8\]`): if $\Gamma$ is residually finite and $M$ is a compact Hausdorff
topological $n$-manifold without boundary, then $(M^\Gamma, \Gamma)$ is surjunctive. -/
theorem isSurjunctive_of_residuallyFinite_of_compact_manifold (n : ℕ) {Γ M : Type*} [Group Γ]
    [Group.ResiduallyFinite Γ] [TopologicalSpace M] [CompactSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] :
    IsSurjunctive Γ (ShiftSpace Γ M) := by
  refine isSurjunctive_of_residuallyFinite_of_isIncompressible_pi fun k ↦ ?_
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin (k * n))) (Fin k → M) :=
    piChartedSpaceEuclidean k n
  exact Topology.IsIncompressible.of_compact_manifold (k * n)

end ShiftSpace

/-- If the alphabet $S$ is compressible, $(S^\Gamma, \Gamma)$ is not surjunctive. -/
theorem not_isSurjunctive_shiftSpace_of_not_isIncompressible {Γ S : Type*} [Group Γ]
    [TopologicalSpace S] (hS : ¬ Topology.IsIncompressible S) :
    ¬ IsSurjunctive Γ (ShiftSpace Γ S) := by
  rw [Topology.isIncompressible_iff] at hS; push Not at hS
  rcases hS with ⟨f, hcont, hinj, hnsurj⟩
  exact fun hsurj ↦ hnsurj (ShiftSpace.surjective_map_iff.mp
    (hsurj (ShiftSpace.map f) (ShiftSpace.continuous_map hcont)
      (ShiftSpace.isEquivariant_map f) (ShiftSpace.injective_map hinj)))

variable (Γ : Type*) in
/-- For any group $\Gamma$, the $\Gamma$-shift $([0, 1]^\Gamma, \Gamma)$ is not surjunctive. -/
theorem not_isSurjunctive_shiftSpace_Icc [Group Γ] :
    ¬ IsSurjunctive Γ (ShiftSpace Γ (Set.Icc (0 : ℝ) 1)) :=
  not_isSurjunctive_shiftSpace_of_not_isIncompressible Topology.not_isIncompressible_Icc

variable (Γ : Type*) in
/-- For any group $\Gamma$, the $\Gamma$-shift $(K^\Gamma, \Gamma)$ over the Cantor set is not
surjunctive. -/
theorem not_isSurjunctive_shiftSpace_cantorSet [Group Γ] :
    ¬ IsSurjunctive Γ (ShiftSpace Γ cantorSet) :=
  not_isSurjunctive_shiftSpace_of_not_isIncompressible Topology.not_isIncompressible_cantorSet

end Dynamics

end ShiftSpacesAndResiduallyFinite
