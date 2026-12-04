/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Bundle
public import Mathlib.Topology.Homotopy.Basic
public import TauCeti.Topology.Compactification.OnePoint.Collapse

import TauCeti.Topology.Compactification.OnePoint.Map

/-!
# Pointed Pontryagin–Thom Collapse, Cylinder Boundaries, and Radial Smash Transfer

Point-set, topological, homotopy-theoretic, and Hilbert-geometric foundations of the
Pontryagin–Thom collapse on Alexandroff one-point compactifications, built on
`TauCeti.onePointCollapse` and `TauCeti.Topology.Compactification.OnePoint.Map`:
ambient and pointed tubular collapse with zero-section preimage recovery and ambient isotopy
invariance; closed cylinder boundary embeddings and two-torsion in graded modules over semirings
with $1 + 1 = 0$; and radial unit-sphere collapse, polar quotient bijections, and smashed
fiberwise Becker–Gottlieb transfers on complemented subspaces of real inner product spaces.
All theorems are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.Cobordism.PontryaginThom.tubularCollapse`,
  `PaperLib.Cobordism.PontryaginThom.pointedOnePointCollapse`,
  `PaperLib.Cobordism.PontryaginThom.thomZeroSection`,
  `PaperLib.Cobordism.PontryaginThom.zeroSectionIncl`,
  `PaperLib.Cobordism.PontryaginThom.tubularCollapseContinuousMap`,
  `PaperLib.Cobordism.PontryaginThom.pointedOnePointCollapseContinuousMap`,
  `PaperLib.Cobordism.PontryaginThom.pointedOnePointCollapseHomeomorph`,
  `PaperLib.Cobordism.PontryaginThom.tubularCollapseHomotopyOfAmbientIsotopy`,
  `PaperLib.Cobordism.PontryaginThom.openUnitTube`: ambient and pointed Pontryagin–Thom
  collapse maps, bundle zero-section locus, induced compactification homeomorphisms, ambient
  isotopy homotopies, and the translated open interval tube.
- `PaperLib.Cobordism.PontryaginThom.cylinderInl`,
  `PaperLib.Cobordism.PontryaginThom.cylinderInr`,
  `PaperLib.Cobordism.PontryaginThom.cylinderDoubleBoundary`,
  `PaperLib.Cobordism.PontryaginThom.cylinderFlipHomeomorph`: closed cylinder boundary inclusions,
  coproduct double-boundary map, and interval reflection homeomorphism.
- `PaperLib.Cobordism.PontryaginThom.SpherePolesRel`,
  `PaperLib.Cobordism.PontryaginThom.spherePolesSetoid`,
  `PaperLib.Cobordism.PontryaginThom.unitSphereRadialProj`,
  `PaperLib.Cobordism.PontryaginThom.spherePontryaginThom`,
  `PaperLib.Cobordism.PontryaginThom.spherePontryaginThomInv`,
  `PaperLib.Cobordism.PontryaginThom.spherePontryaginThomQuotientEquiv`,
  `PaperLib.Cobordism.PontryaginThom.sphereZeroSectionMap`,
  `PaperLib.Cobordism.PontryaginThom.sphereCollapseProj`,
  `PaperLib.Cobordism.PontryaginThom.sphereBeckerGottliebMap`: radial unit-sphere collapse,
  polar equivalence relation and quotient bijection, and point-set sphere Becker–Gottlieb map.
- `PaperLib.Cobordism.PontryaginThom.MemOrthogonalSphere`,
  `PaperLib.Cobordism.PontryaginThom.OrthogonalSphereRel`,
  `PaperLib.Cobordism.PontryaginThom.orthogonalSphereSetoid`,
  `PaperLib.Cobordism.PontryaginThom.pontryaginThomSmashId`,
  `PaperLib.Cobordism.PontryaginThom.pontryaginThomSmashIdInv`,
  `PaperLib.Cobordism.PontryaginThom.beckerGottliebFibreMap`,
  `PaperLib.Cobordism.PontryaginThom.orthogonalQuotientEquiv`: orthogonal-complement sphere
  relation, smashed Pontryagin–Thom collapse, fiberwise Becker–Gottlieb map, and smash quotient
  bijection.

## Main results

- `PaperLib.Cobordism.PontryaginThom.surjective_tubularCollapse_iff`,
  `PaperLib.Cobordism.PontryaginThom.tubularCollapse_comp`,
  `PaperLib.Cobordism.PontryaginThom.pointedOnePointCollapse_comp`,
  `PaperLib.Cobordism.PontryaginThom.preimage_thomZeroSection_tubularCollapse`,
  `PaperLib.Cobordism.PontryaginThom.continuous_tubularCollapse`,
  `PaperLib.Cobordism.PontryaginThom.continuous_pointedOnePointCollapse`,
  `PaperLib.Cobordism.PontryaginThom.homotopic_tubularCollapseContinuousMap_of_ambientIsotopy`,
  `PaperLib.Cobordism.PontryaginThom.homotopic_tubularCollapseContinuousMap_openUnitTube`,
  `PaperLib.Cobordism.PontryaginThom.not_continuous_tubularCollapse_closedInterval`:
  contravariant functoriality, zero-section preimage recovery, continuity, ambient isotopy
  invariance, and real-line homotopy/sharpness results.
- `PaperLib.Cobordism.PontryaginThom.disjoint_range_cylinderInl_cylinderInr`,
  `PaperLib.Cobordism.PontryaginThom.range_cylinderDoubleBoundary`,
  `PaperLib.Cobordism.PontryaginThom.isClosedEmbedding_cylinderDoubleBoundary`,
  `PaperLib.Cobordism.PontryaginThom.involutive_cylinderFlipHomeomorph`,
  `PaperLib.Cobordism.PontryaginThom.cylinderFlipHomeomorph_comp_cylinderDoubleBoundary`,
  `PaperLib.Cobordism.PontryaginThom.gradedModule_add_self_eq_zero`,
  `PaperLib.Cobordism.PontryaginThom.gradedModule_two_nsmul_eq_zero`,
  `PaperLib.Cobordism.PontryaginThom.gradedModule_neg_eq_self`,
  `PaperLib.Cobordism.PontryaginThom.zmodTwo_one_add_one_eq_zero`,
  `PaperLib.Cobordism.PontryaginThom.int_one_add_one_ne_zero`: closed cylinder boundary
  embedding, reflection equivariance, and two-torsion in graded modules over semirings with
  $1 + 1 = 0$ (together with $\mathbb{Z}/2\mathbb{Z}$ and $\mathbb{Z}$ contrast witnesses).
- `PaperLib.Cobordism.PontryaginThom.norm_exp_smul_unitSphere`,
  `PaperLib.Cobordism.PontryaginThom.log_norm_exp_smul_unitSphere`,
  `PaperLib.Cobordism.PontryaginThom.spherePontryaginThomInv_spherePontryaginThom`,
  `PaperLib.Cobordism.PontryaginThom.surjective_spherePontryaginThom`,
  `PaperLib.Cobordism.PontryaginThom.spherePolesRel_iff_spherePontryaginThom_eq`,
  `PaperLib.Cobordism.PontryaginThom.injective_sphereZeroSectionMap`,
  `PaperLib.Cobordism.PontryaginThom.preimage_sphereBeckerGottliebMap_infty`: radial
  invertibility, polar quotient characterization, and sphere Becker–Gottlieb basepoint preimage.
- `PaperLib.Cobordism.PontryaginThom.pontryaginThomSmashIdInv_pontryaginThomSmashId_of_notMem`,
  `PaperLib.Cobordism.PontryaginThom.surjective_pontryaginThomSmashId`,
  `PaperLib.Cobordism.PontryaginThom.beckerGottliebFibreMap_onePointMap_subtype`,
  `PaperLib.Cobordism.PontryaginThom.beckerGottliebFibreMap_congr`,
  `PaperLib.Cobordism.PontryaginThom.beckerGottliebFibreMap_onePointMap_linearIsometryEquiv`,
  `PaperLib.Cobordism.PontryaginThom.pontryaginThomSmashId_eq_iff_orthogonalSphereRel`:
  subspace restriction, isometric equivariance, and smash quotient characterization.

## References

* J. C. Becker and D. H. Gottlieb, *The transfer map and fiber bundles* (1975), Topology 14, 1–12,
  §§2–3, doi:10.1016/0040-9383(75)90029-4, MR377873.
* J. W. Milnor, *Topology from the Differentiable Viewpoint* (1965), Princeton University Press,
  Princeton, NJ, §7, ISBN 0-691-04833-9.
* R. E. Stong, *Notes on Cobordism Theory* (1968), Mathematical Notes, Ch. II, ISBN 0-691-08067-4.
* J. W. Milnor and J. D. Stasheff, *Characteristic Classes* (1974), Annals of Mathematics Studies
  76, Ch. 18, ISBN 0-691-08122-0.
* [A. Hatcher, *Algebraic topology*][hatcher02] (2002), Cambridge: Cambridge University Press, Ch.
  0, ISBN 0-521-79540-0, Zbl 1044.55001.

## Tags

cobordism, Pontryagin–Thom collapse, Thom space, Becker–Gottlieb transfer, one-point
compactification
-/

public section

namespace PaperLib.Cobordism.PontryaginThom

open Function OnePoint Set Topology TauCeti

private lemma equivalence_eq_or_both {α : Type*} (P : α → Prop) :
    Equivalence fun a₁ a₂ ↦ a₁ = a₂ ∨ P a₁ ∧ P a₂ where
  refl _ := .inl rfl
  symm := by rintro _ _ (rfl | ⟨h1, h2⟩); exacts [.inl rfl, .inr ⟨h2, h1⟩]
  trans := by
    rintro _ _ _ (rfl | ⟨h1, h2⟩) (rfl | ⟨h2, h3⟩)
    exacts [.inl rfl, .inr ⟨h2, h3⟩, .inr ⟨h1, h2⟩, .inr ⟨h1, h3⟩]

private lemma eq_iff_eq_or_eq_of_leftInv {α β : Type*} {f : α → β} {g : β → α} {b₀ : β}
    (hg : ∀ a, f a ≠ b₀ → g (f a) = a) {a₁ a₂ : α} :
    f a₁ = f a₂ ↔ a₁ = a₂ ∨ f a₁ = b₀ ∧ f a₂ = b₀ := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · by_cases h1 : f a₁ = b₀
    · exact .inr ⟨h1, h ▸ h1⟩
    · exact .inl ((hg a₁ h1).symm.trans ((congrArg g h).trans (hg a₂ (h ▸ h1))))
  · rintro (rfl | ⟨h1, h2⟩); exacts [rfl, h1.trans h2.symm]

/-! ### Ambient and pointed Pontryagin–Thom collapse and bundle zero-section locus -/

section PointedCollapseAndZeroSection

variable {U V W X : Type*}

/-- Ambient Pontryagin–Thom tubular collapse $c_\tau = c_{\tau, \mathrm{id}_U} : X \to U^+$. -/
noncomputable def tubularCollapse (τ : U → X) : X → OnePoint U := onePointCollapse τ id

/-- Definitional unfolding of `PaperLib.Cobordism.PontryaginThom.tubularCollapse` via
`TauCeti.onePointCollapse`. -/
theorem tubularCollapse_def (τ : U → X) : tubularCollapse τ = onePointCollapse τ id := by rfl

/-- For injective $\tau$, `tubularCollapse τ` sends $\tau(u)$ to $(u : U^+)$. -/
@[simp] theorem tubularCollapse_apply {τ : U → X} (hτ : Injective τ) (u : U) :
    tubularCollapse τ (τ u) = (u : OnePoint U) := onePointCollapse_apply hτ id u

/-- Points outside $\mathrm{range}(\tau)$ are collapsed to $\infty$ by `tubularCollapse τ`. -/
@[simp, grind =] theorem tubularCollapse_of_notMem_range {τ : U → X} {x : X} (hx : x ∉ range τ) :
    tubularCollapse τ x = ∞ := onePointCollapse_of_notMem_range hx

/-- For injective $\tau$, `tubularCollapse τ x = ∞` if and only if $x \notin \mathrm{range}(\tau)$.
-/
@[grind =] theorem tubularCollapse_eq_infty_iff {τ : U → X} (hτ : Injective τ) {x : X} :
    tubularCollapse τ x = ∞ ↔ x ∉ range τ := onePointCollapse_eq_infty_iff hτ

/-- For injective $\tau$, $c_\tau(x) = u$ holds in $U^+$ if and only if $\tau(u) = x$. -/
theorem tubularCollapse_eq_coe_iff {τ : U → X} (hτ : Injective τ) {x : X} {u : U} :
    tubularCollapse τ x = (u : OnePoint U) ↔ τ u = x := by
  rw [tubularCollapse_def, onePointCollapse_eq_coe_iff hτ]
  exact ⟨fun ⟨_, hu', hx'⟩ ↦ hu' ▸ hx', fun hx ↦ ⟨u, rfl, hx⟩⟩

/-- Collapsing along $\mathrm{id}_U$ is the canonical inclusion $U \hookrightarrow U^+$. -/
@[simp, grind =] theorem tubularCollapse_id (U : Type*) :
    tubularCollapse (id : U → U) = ((↑) : U → OnePoint U) :=
  funext (tubularCollapse_apply injective_id)

/-- For injective $\tau$, `tubularCollapse τ` is surjective iff $\mathrm{range}(\tau) \neq X$. -/
theorem surjective_tubularCollapse_iff {τ : U → X} (hτ : Injective τ) :
    Surjective (tubularCollapse τ) ↔ range τ ≠ univ := by
  refine ⟨fun hsurj hrange ↦ ?_, fun hne z ↦ OnePoint.rec ?_ (fun u ↦ ⟨τ u, ?_⟩) z⟩
  · obtain ⟨x, hx⟩ := hsurj ∞
    exact ((tubularCollapse_eq_infty_iff hτ).mp hx) (hrange ▸ mem_univ x)
  · obtain ⟨x, hx⟩ : ∃ x : X, x ∉ range τ := by by_contra! hall; exact hne (eq_univ_of_forall hall)
    exact ⟨x, tubularCollapse_of_notMem_range hx⟩
  · exact tubularCollapse_apply hτ u

/-- Pointed Pontryagin–Thom collapse $\widehat{c}_\tau : X^+ \to U^+$ extending $c_\tau$. -/
noncomputable def pointedOnePointCollapse (τ : U → X) : OnePoint X → OnePoint U :=
  OnePoint.rec ∞ (tubularCollapse τ)

/-- Definitional unfolding of `PaperLib.Cobordism.PontryaginThom.pointedOnePointCollapse`. -/
theorem pointedOnePointCollapse_def (τ : U → X) :
    pointedOnePointCollapse τ = OnePoint.rec ∞ (tubularCollapse τ) := by rfl

/-- `pointedOnePointCollapse τ` preserves the basepoint $\infty$. -/
@[simp, grind =] theorem pointedOnePointCollapse_infty (τ : U → X) :
    pointedOnePointCollapse τ ∞ = ∞ := by rfl

/-- On finite points $(x : X^+)$, `pointedOnePointCollapse τ` agrees with `tubularCollapse τ x`. -/
@[simp, grind =] theorem pointedOnePointCollapse_coe (τ : U → X) (x : X) :
    pointedOnePointCollapse τ (x : OnePoint X) = tubularCollapse τ x := by rfl

/-- For injective $\tau$, `pointedOnePointCollapse τ` maps $(\tau(u) : X^+)$ to $(u : U^+)$. -/
theorem pointedOnePointCollapse_coe_apply {τ : U → X} (hτ : Injective τ) (u : U) :
    pointedOnePointCollapse τ (τ u : OnePoint X) = (u : OnePoint U) := tubularCollapse_apply hτ u

/-- `pointedOnePointCollapse` of $\mathrm{id}_U$ is the identity on $U^+$. -/
@[simp, grind =] theorem pointedOnePointCollapse_id (U : Type*) :
    pointedOnePointCollapse (id : U → U) = id := by
  funext z; induction z using OnePoint.rec <;> simp

/-- Contravariant composition $c_{\tau_2 \circ \tau_1} = \widehat{c}_{\tau_1} \circ c_{\tau_2}$. -/
theorem tubularCollapse_comp {τ₁ : U → V} {τ₂ : V → W} (hτ₁ : Injective τ₁) (hτ₂ : Injective τ₂) :
    tubularCollapse (τ₂ ∘ τ₁) = pointedOnePointCollapse τ₁ ∘ tubularCollapse τ₂ := by
  funext w; by_cases hw : w ∈ range τ₂
  · obtain ⟨v, rfl⟩ := hw
    simp only [comp_apply, tubularCollapse_apply hτ₂, pointedOnePointCollapse_coe]
    by_cases hv : v ∈ range τ₁
    · obtain ⟨u, rfl⟩ := hv
      rw [tubularCollapse_apply hτ₁]; exact tubularCollapse_apply (hτ₂.comp hτ₁) u
    · rw [tubularCollapse_of_notMem_range (show τ₂ v ∉ range (τ₂ ∘ τ₁) from fun ⟨u, hu⟩ ↦
        hv ⟨u, hτ₂ hu⟩), tubularCollapse_of_notMem_range hv]
  · rw [comp_apply, tubularCollapse_of_notMem_range (show w ∉ range (τ₂ ∘ τ₁) from fun ⟨u, hu⟩ ↦
      hw ⟨τ₁ u, hu⟩), tubularCollapse_of_notMem_range hw, pointedOnePointCollapse_infty]

/-- Contravariant functoriality $\widehat{c}_{\tau_2 \circ \tau_1} = \widehat{c}_{\tau_1} \circ
\widehat{c}_{\tau_2}$. -/
theorem pointedOnePointCollapse_comp {τ₁ : U → V} {τ₂ : V → W}
    (hτ₁ : Injective τ₁) (hτ₂ : Injective τ₂) :
    pointedOnePointCollapse (τ₂ ∘ τ₁) =
      pointedOnePointCollapse τ₁ ∘ pointedOnePointCollapse τ₂ :=
  funext (OnePoint.rec rfl fun w ↦ congrFun (tubularCollapse_comp hτ₁ hτ₂) w)

/-- Thom zero-section locus $B_0 = \{(b, 0_b) \mid b \in B\} \subset E^+$ of `TotalSpace F E`. -/
def thomZeroSection {B : Type*} (F : Type*) (E : B → Type*) [∀ b, Zero (E b)] :
    Set (OnePoint (Bundle.TotalSpace F E)) :=
  ((↑) : Bundle.TotalSpace F E → OnePoint (Bundle.TotalSpace F E)) '' {v | v.snd = 0}

/-- Definitional unfolding of `PaperLib.Cobordism.PontryaginThom.thomZeroSection`. -/
theorem thomZeroSection_def {B : Type*} (F : Type*) (E : B → Type*) [∀ b, Zero (E b)] :
    thomZeroSection F E =
      ((↑) : Bundle.TotalSpace F E → OnePoint (Bundle.TotalSpace F E)) '' {v | v.snd = 0} := by rfl

/-- A finite point $(v : E^+)$ lies in `thomZeroSection F E` if and only if its fiber coordinate
$v.\mathrm{snd}$ is zero. -/
@[simp, grind =] theorem coe_mem_thomZeroSection_iff {B F : Type*} {E : B → Type*} [∀ b, Zero (E b)]
    {v : Bundle.TotalSpace F E} :
    (v : OnePoint (Bundle.TotalSpace F E)) ∈ thomZeroSection F E ↔ v.snd = 0 :=
  coe_injective.mem_set_image

/-- The point at infinity $\infty$ does not lie in `thomZeroSection F E`. -/
@[simp] theorem infty_notMem_thomZeroSection {B : Type*} (F : Type*) (E : B → Type*)
    [∀ b, Zero (E b)] : ∞ ∉ thomZeroSection F E := by rintro ⟨v, -, hv⟩; exact coe_ne_infty v hv

/-- Zero-section inclusion $\iota_\tau : B \to X$, $b \mapsto \tau(\langle b, 0 \rangle)$. -/
def zeroSectionIncl {B F : Type*} {E : B → Type*} [∀ b, Zero (E b)]
    (τ : Bundle.TotalSpace F E → X) (b : B) : X := τ ⟨b, 0⟩

/-- Definitional unfolding of `PaperLib.Cobordism.PontryaginThom.zeroSectionIncl`. -/
theorem zeroSectionIncl_def {B F : Type*} {E : B → Type*} [∀ b, Zero (E b)]
    (τ : Bundle.TotalSpace F E → X) : zeroSectionIncl τ = fun b ↦ τ ⟨b, 0⟩ := by rfl

/-- Pointwise evaluation of `PaperLib.Cobordism.PontryaginThom.zeroSectionIncl` at $b \in B$. -/
@[simp, grind =] theorem zeroSectionIncl_apply {B F : Type*} {E : B → Type*} [∀ b, Zero (E b)]
    (τ : Bundle.TotalSpace F E → X) (b : B) : zeroSectionIncl τ b = τ ⟨b, 0⟩ := by rfl

/-- Preimage of `thomZeroSection F E` under `tubularCollapse τ` for injective $\tau$. -/
theorem preimage_thomZeroSection_tubularCollapse {B F : Type*} {E : B → Type*} [∀ b, Zero (E b)]
    {τ : Bundle.TotalSpace F E → X} (hτ : Injective τ) :
    tubularCollapse τ ⁻¹' thomZeroSection F E = range (zeroSectionIncl τ) := by
  rw [tubularCollapse_def, preimage_onePointCollapse hτ (infty_notMem_thomZeroSection F E)]
  ext x; refine ⟨?_, fun ⟨b, hb⟩ ↦ ⟨⟨b, 0⟩, coe_mem_thomZeroSection_iff.mpr rfl, hb⟩⟩
  rintro ⟨⟨b, v⟩, hv, rfl⟩; obtain rfl : v = 0 := coe_mem_thomZeroSection_iff.mp hv; exact ⟨b, rfl⟩

end PointedCollapseAndZeroSection

/-! ### Continuity, compactification homeomorphisms, ambient isotopies, and `ℝ` witnesses -/

section OpenEmbedding

variable {U X : Type*} [TopologicalSpace U] [TopologicalSpace X] [T2Space X] {τ : U → X}

/-- Continuity of `tubularCollapse` for an open embedding $\tau : U \to X$ into Hausdorff $X$. -/
@[fun_prop] theorem continuous_tubularCollapse (hτ : IsOpenEmbedding τ) :
    Continuous (tubularCollapse τ) :=
  continuous_onePointCollapse hτ isProperMap_id

/-- Continuity of `pointedOnePointCollapse` for an open embedding $\tau : U \to X$ into Hausdorff
$X$. -/
@[fun_prop] theorem continuous_pointedOnePointCollapse (hτ : IsOpenEmbedding τ) :
    Continuous (pointedOnePointCollapse τ) := by
  refine continuous_def.mpr fun s hs ↦ ?_
  by_cases hinf : ∞ ∈ s
  · rw [OnePoint.isOpen_iff_of_mem (show ∞ ∈ pointedOnePointCollapse τ ⁻¹' s from hinf)]
    obtain ⟨-, hK⟩ := (OnePoint.isOpen_iff_of_mem hinf).mp hs
    have hpre : (((↑) : X → OnePoint X) ⁻¹' (pointedOnePointCollapse τ ⁻¹' s))ᶜ =
        τ '' (((↑) : U → OnePoint U) ⁻¹' s)ᶜ := by
      change (tubularCollapse τ ⁻¹' s)ᶜ = _
      rw [← preimage_compl, tubularCollapse_def,
        preimage_onePointCollapse hτ.injective (by simpa using hinf), preimage_id, preimage_compl]
    rw [hpre]; exact ⟨(hK.image hτ.continuous).isClosed, hK.image hτ.continuous⟩
  · rw [OnePoint.isOpen_iff_of_notMem (show ∞ ∉ pointedOnePointCollapse τ ⁻¹' s from hinf)]
    have hpre : ((↑) : X → OnePoint X) ⁻¹' (pointedOnePointCollapse τ ⁻¹' s) =
        τ '' (((↑) : U → OnePoint U) ⁻¹' s) := by
      change tubularCollapse τ ⁻¹' s = _
      rw [tubularCollapse_def, preimage_onePointCollapse hτ.injective hinf, preimage_id]
    rw [hpre]; exact hτ.isOpenMap _ ((OnePoint.isOpen_iff_of_notMem hinf).mp hs)

/-- Bundled continuous Pontryagin–Thom tubular collapse map $C(X, U^+)$. -/
noncomputable def tubularCollapseContinuousMap (hτ : IsOpenEmbedding τ) : C(X, OnePoint U) :=
  ⟨tubularCollapse τ, continuous_tubularCollapse hτ⟩

/-- Pointwise evaluation of `tubularCollapseContinuousMap`. -/
@[simp, grind =] theorem tubularCollapseContinuousMap_apply (hτ : IsOpenEmbedding τ) (x : X) :
    tubularCollapseContinuousMap hτ x = tubularCollapse τ x := by rfl

/-- Bundled continuous pointed Pontryagin–Thom collapse map $C(X^+, U^+)$. -/
noncomputable def pointedOnePointCollapseContinuousMap (hτ : IsOpenEmbedding τ) :
    C(OnePoint X, OnePoint U) := ⟨pointedOnePointCollapse τ, continuous_pointedOnePointCollapse hτ⟩

/-- Pointwise evaluation of `pointedOnePointCollapseContinuousMap`. -/
@[simp, grind =] theorem pointedOnePointCollapseContinuousMap_apply (hτ : IsOpenEmbedding τ)
    (z : OnePoint X) :
    pointedOnePointCollapseContinuousMap hτ z = pointedOnePointCollapse τ z := by rfl

end OpenEmbedding

section PointedHomeomorph

variable {U X : Type*} [TopologicalSpace U] [TopologicalSpace X] [T2Space U] [T2Space X]

/-- Homeomorphism $X^+ \simeq_t U^+$ induced by $e : U \simeq_t X$ between Hausdorff spaces. -/
noncomputable def pointedOnePointCollapseHomeomorph (e : U ≃ₜ X) : OnePoint X ≃ₜ OnePoint U where
  toFun := pointedOnePointCollapse e
  invFun := pointedOnePointCollapse e.symm
  left_inv z := by
    simpa [show (e : U → X) ∘ (e.symm : X → U) = id from funext e.apply_symm_apply] using
      (congrFun (pointedOnePointCollapse_comp e.symm.injective e.injective) z).symm
  right_inv w := by
    simpa [show (e.symm : X → U) ∘ (e : U → X) = id from funext e.symm_apply_apply] using
      (congrFun (pointedOnePointCollapse_comp e.injective e.symm.injective) w).symm
  continuous_toFun := continuous_pointedOnePointCollapse e.isOpenEmbedding
  continuous_invFun := continuous_pointedOnePointCollapse e.symm.isOpenEmbedding

/-- Pointwise evaluation of `pointedOnePointCollapseHomeomorph`. -/
@[simp, grind =] theorem pointedOnePointCollapseHomeomorph_apply (e : U ≃ₜ X) (z : OnePoint X) :
    pointedOnePointCollapseHomeomorph e z = pointedOnePointCollapse e z := by rfl

/-- The inverse of `pointedOnePointCollapseHomeomorph e` is
`pointedOnePointCollapseHomeomorph e.symm`. -/
@[simp, grind =] theorem pointedOnePointCollapseHomeomorph_symm (e : U ≃ₜ X) :
    (pointedOnePointCollapseHomeomorph e).symm = pointedOnePointCollapseHomeomorph e.symm := by rfl

end PointedHomeomorph

/-- Postcomposing an injective map $\tau$ with a bijection $\varphi$ pulls
$c_{\varphi \circ \tau}$ back along $\varphi^{-1}$. -/
theorem tubularCollapse_equiv_comp {U X Y : Type*} (φ : X ≃ Y) {τ : U → X} (hτ : Injective τ)
    (y : Y) : tubularCollapse (φ ∘ τ) y = tubularCollapse τ (φ.symm y) := by
  rw [tubularCollapse_comp hτ φ.injective, comp_apply]
  conv_lhs => rw [← φ.apply_symm_apply y]
  rw [tubularCollapse_apply φ.injective, pointedOnePointCollapse_coe]

section AmbientIsotopy

variable {U X Y : Type*} [TopologicalSpace U] [TopologicalSpace X] [TopologicalSpace Y]
  [T2Space X] [T2Space Y] {τ : U → X}

/-- Homotopy between collapse maps of $\varphi_0 \circ \tau$ and $\varphi_1 \circ \tau$. -/
noncomputable def tubularCollapseHomotopyOfAmbientIsotopy (hτ : IsOpenEmbedding τ) (φ₀ φ₁ : X ≃ₜ Y)
    (H : ContinuousMap.Homotopy (φ₀.symm : C(Y, X)) (φ₁.symm : C(Y, X))) :
    ContinuousMap.Homotopy
      (tubularCollapseContinuousMap (φ₀.isOpenEmbedding.comp hτ))
      (tubularCollapseContinuousMap (φ₁.isOpenEmbedding.comp hτ)) where
  toContinuousMap := (tubularCollapseContinuousMap hτ).comp H.toContinuousMap
  map_zero_left y := (congrArg (tubularCollapse τ) (H.apply_zero y)).trans
    (tubularCollapse_equiv_comp φ₀.toEquiv hτ.injective y).symm
  map_one_left y := (congrArg (tubularCollapse τ) (H.apply_one y)).trans
    (tubularCollapse_equiv_comp φ₁.toEquiv hτ.injective y).symm

/-- Pointwise evaluation of `tubularCollapseHomotopyOfAmbientIsotopy` at $(t, y)$. -/
@[simp, grind =] theorem tubularCollapseHomotopyOfAmbientIsotopy_apply (hτ : IsOpenEmbedding τ)
    (φ₀ φ₁ : X ≃ₜ Y) (H : ContinuousMap.Homotopy (φ₀.symm : C(Y, X)) (φ₁.symm : C(Y, X)))
    (t : unitInterval) (y : Y) :
    tubularCollapseHomotopyOfAmbientIsotopy hτ φ₀ φ₁ H (t, y) =
      tubularCollapse τ (H (t, y)) := by
  rfl

/-- Ambient isotopy homotopy invariance of `tubularCollapseContinuousMap`. -/
theorem homotopic_tubularCollapseContinuousMap_of_ambientIsotopy (hτ : IsOpenEmbedding τ)
    {φ₀ φ₁ : X ≃ₜ Y} (hH : (φ₀.symm : C(Y, X)).Homotopic (φ₁.symm : C(Y, X))) :
    (tubularCollapseContinuousMap (φ₀.isOpenEmbedding.comp hτ)).Homotopic
      (tubularCollapseContinuousMap (φ₁.isOpenEmbedding.comp hτ)) :=
  let ⟨H⟩ := hH; ⟨tubularCollapseHomotopyOfAmbientIsotopy hτ φ₀ φ₁ H⟩

end AmbientIsotopy

/-- Translated Euclidean open unit tube $(-1, 1) \hookrightarrow \mathbb{R}$, $u \mapsto u + a$. -/
def openUnitTube (a : ℝ) (u : Ioo (-1 : ℝ) 1) : ℝ := (u : ℝ) + a

/-- Definitional unfolding of `PaperLib.Cobordism.PontryaginThom.openUnitTube`. -/
theorem openUnitTube_def (a : ℝ) : openUnitTube a = fun u : Ioo (-1 : ℝ) 1 ↦ (u : ℝ) + a := by rfl

/-- Pointwise evaluation of `PaperLib.Cobordism.PontryaginThom.openUnitTube`. -/
@[simp, grind =] theorem openUnitTube_apply (a : ℝ) (u : Ioo (-1 : ℝ) 1) :
    openUnitTube a u = (u : ℝ) + a := by rfl

/-- Every `openUnitTube a` is an open topological embedding into $\mathbb{R}$. -/
theorem isOpenEmbedding_openUnitTube (a : ℝ) : IsOpenEmbedding (openUnitTube a) :=
  (Homeomorph.addRight a).isOpenEmbedding.comp isOpen_Ioo.isOpenEmbedding_subtypeVal

/-- Non-constancy witness: collapses of `openUnitTube 0` and `openUnitTube 2` disagree at $0$. -/
theorem tubularCollapse_openUnitTube_zero_ne :
    tubularCollapse (openUnitTube 0) 0 ≠ tubularCollapse (openUnitTube 2) 0 := by
  have hu0 : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hc0 : tubularCollapse (openUnitTube 0) 0 = (⟨0, hu0⟩ : Ioo (-1 : ℝ) 1) :=
    (tubularCollapse_eq_coe_iff (isOpenEmbedding_openUnitTube 0).injective).mpr (add_zero 0)
  have hnot2 : (0 : ℝ) ∉ range (openUnitTube 2) := by
    rintro ⟨u, htu⟩; linarith [u.2.1, openUnitTube_apply 2 u ▸ htu]
  rw [hc0, tubularCollapse_of_notMem_range hnot2]; exact coe_ne_infty _

/-- All `tubularCollapseContinuousMap (isOpenEmbedding_openUnitTube a)` are homotopic. -/
theorem homotopic_tubularCollapseContinuousMap_openUnitTube (a b : ℝ) :
    (tubularCollapseContinuousMap (isOpenEmbedding_openUnitTube a)).Homotopic
      (tubularCollapseContinuousMap (isOpenEmbedding_openUnitTube b)) := by
  have heq (c : ℝ) : tubularCollapseContinuousMap (isOpenEmbedding_openUnitTube c) =
      tubularCollapseContinuousMap
        ((Homeomorph.addRight c).isOpenEmbedding.comp (isOpenEmbedding_openUnitTube 0)) := by
    ext x; simp [show openUnitTube c = Homeomorph.addRight c ∘ openUnitTube 0 by funext u; simp]
  rw [heq a, heq b]
  refine homotopic_tubularCollapseContinuousMap_of_ambientIsotopy (isOpenEmbedding_openUnitTube 0)
    ⟨{ toContinuousMap := ⟨fun p : unitInterval × ℝ ↦
          p.2 - ((1 - (p.1 : ℝ)) * a + (p.1 : ℝ) * b), by fun_prop⟩
       map_zero_left x := by
         change x - ((1 - (0 : ℝ)) * a + (0 : ℝ) * b) = x + -a
         ring
       map_one_left x := by
         change x - ((1 - (1 : ℝ)) * a + (1 : ℝ) * b) = x + -b
         ring }⟩

/-- Discontinuity witness: `tubularCollapse` of `Icc (-1 : ℝ) 1 ↪ ℝ` is not continuous. -/
theorem not_continuous_tubularCollapse_closedInterval :
    ¬ Continuous (tubularCollapse (Subtype.val : Icc (-1 : ℝ) 1 → ℝ)) := by
  intro hcont
  let s : Set (OnePoint (Icc (-1 : ℝ) 1)) := range ((↑) : Icc (-1 : ℝ) 1 → _)
  have hs_open : IsOpen s := by
    rw [OnePoint.isOpen_iff_of_notMem (by rintro ⟨u, hu⟩; exact coe_ne_infty u hu), preimage_range]
    exact isOpen_univ
  have hpre : tubularCollapse (Subtype.val : Icc (-1 : ℝ) 1 → ℝ) ⁻¹' s = Icc (-1 : ℝ) 1 := by
    rw [tubularCollapse_def, preimage_onePointCollapse_range_coe Subtype.val_injective,
      Subtype.range_coe]
  have hicc : IsOpen (Icc (-1 : ℝ) 1) := hpre ▸ hs_open.preimage hcont
  have hmem : (1 : ℝ) ∈ interior (Icc (-1 : ℝ) 1) := hicc.interior_eq.symm ▸ ⟨by norm_num, le_rfl⟩
  rw [interior_Icc] at hmem; exact lt_irrefl 1 hmem.2

/-! ### Closed cylinder boundary embedding and two-torsion in graded modules -/

/-- Incoming ($t = 0$) boundary inclusion $M \to M \times [0, 1]$ of the closed cylinder. -/
def cylinderInl (M : Type*) (x : M) : M × unitInterval := (x, 0)

/-- Definitional unfolding of `PaperLib.Cobordism.PontryaginThom.cylinderInl`. -/
theorem cylinderInl_def (M : Type*) : cylinderInl M = fun x ↦ (x, 0) := by rfl

/-- Pointwise evaluation of `PaperLib.Cobordism.PontryaginThom.cylinderInl`. -/
@[simp, grind =] theorem cylinderInl_apply {M : Type*} (x : M) : cylinderInl M x = (x, 0) := by rfl

/-- Outgoing ($t = 1$) boundary inclusion $M \to M \times [0, 1]$ of the closed cylinder. -/
def cylinderInr (M : Type*) (x : M) : M × unitInterval := (x, 1)

/-- Definitional unfolding of `PaperLib.Cobordism.PontryaginThom.cylinderInr`. -/
theorem cylinderInr_def (M : Type*) : cylinderInr M = fun x ↦ (x, 1) := by rfl

/-- Pointwise evaluation of `PaperLib.Cobordism.PontryaginThom.cylinderInr`. -/
@[simp, grind =] theorem cylinderInr_apply {M : Type*} (x : M) : cylinderInr M x = (x, 1) := by rfl

/-- Incoming ($t = 0$) and outgoing ($t = 1$) cylinder boundary faces have disjoint images. -/
theorem disjoint_range_cylinderInl_cylinderInr (M : Type*) :
    Disjoint (range (cylinderInl M)) (range (cylinderInr M)) := by
  rw [Set.disjoint_iff]; rintro ⟨x, t⟩ ⟨⟨x₀, hx₀⟩, ⟨x₁, hx₁⟩⟩
  exact zero_ne_one ((Prod.mk.inj hx₀).2.trans (Prod.mk.inj hx₁).2.symm)

/-- Coproduct boundary map $\iota_0 \sqcup \iota_1 : M \oplus M \to M \times [0, 1]$. -/
def cylinderDoubleBoundary (M : Type*) : M ⊕ M → M × unitInterval :=
  Sum.elim (cylinderInl M) (cylinderInr M)

/-- Definitional unfolding of `PaperLib.Cobordism.PontryaginThom.cylinderDoubleBoundary`. -/
theorem cylinderDoubleBoundary_def (M : Type*) :
    cylinderDoubleBoundary M = Sum.elim (cylinderInl M) (cylinderInr M) := by rfl

/-- Evaluation of `cylinderDoubleBoundary M` on the left summand `Sum.inl x`. -/
@[simp, grind =] theorem cylinderDoubleBoundary_inl {M : Type*} (x : M) :
    cylinderDoubleBoundary M (Sum.inl x) = (x, 0) := by rfl

/-- Evaluation of `cylinderDoubleBoundary M` on the right summand `Sum.inr x`. -/
@[simp, grind =] theorem cylinderDoubleBoundary_inr {M : Type*} (x : M) :
    cylinderDoubleBoundary M (Sum.inr x) = (x, 1) := by rfl

/-- The image of `cylinderDoubleBoundary M` is $M \times \{0, 1\}$. -/
theorem range_cylinderDoubleBoundary (M : Type*) :
    range (cylinderDoubleBoundary M) = univ ×ˢ ({0, 1} : Set unitInterval) := by
  ext ⟨x, t⟩; constructor
  · rintro ⟨y | y, hy⟩
    exacts [⟨trivial, .inl (Prod.mk.inj hy).2.symm⟩, ⟨trivial, .inr (Prod.mk.inj hy).2.symm⟩]
  · rintro ⟨-, rfl | rfl⟩; exacts [⟨.inl x, rfl⟩, ⟨.inr x, rfl⟩]

section CylinderTopology

variable (M : Type*) [TopologicalSpace M]

/-- `cylinderDoubleBoundary M` is a closed topological embedding into $M \times [0, 1]$. -/
theorem isClosedEmbedding_cylinderDoubleBoundary :
    IsClosedEmbedding (cylinderDoubleBoundary M) := by
  refine IsClosedEmbedding.of_continuous_injective_isClosedMap
    ((continuous_id.prodMk continuous_const).sumElim (continuous_id.prodMk continuous_const)) ?_ ?_
  · rintro (x | x) (y | y) hxy
    exacts [congrArg Sum.inl (Prod.mk.inj hxy).1, (zero_ne_one (Prod.mk.inj hxy).2).elim,
      (one_ne_zero (Prod.mk.inj hxy).2).elim, congrArg Sum.inr (Prod.mk.inj hxy).1]
  · intro s hs
    have himg : cylinderDoubleBoundary M '' s =
        (Sum.inl ⁻¹' s) ×ˢ {(0 : unitInterval)} ∪ (Sum.inr ⁻¹' s) ×ˢ {(1 : unitInterval)} := by
      ext ⟨x, t⟩; simp [cylinderDoubleBoundary, Sum.exists, eq_comm]
    rw [himg]
    exact ((isClosed_sum_iff.mp hs).1.prod isClosed_singleton).union
      ((isClosed_sum_iff.mp hs).2.prod isClosed_singleton)

/-- Interval reflection homeomorphism $(x, t) \mapsto (x, 1 - t)$ on $M \times [0, 1]$. -/
def cylinderFlipHomeomorph : M × unitInterval ≃ₜ M × unitInterval :=
  Homeomorph.prodCongr (Homeomorph.refl M)
    { toFun := unitInterval.symm, invFun := unitInterval.symm,
      left_inv := unitInterval.symm_symm, right_inv := unitInterval.symm_symm }

/-- `cylinderFlipHomeomorph M` equals its own inverse homeomorphism. -/
@[simp, grind =] theorem cylinderFlipHomeomorph_symm :
    (cylinderFlipHomeomorph M).symm = cylinderFlipHomeomorph M := by rfl

/-- `cylinderFlipHomeomorph M` is an involution on $M \times [0, 1]$. -/
theorem involutive_cylinderFlipHomeomorph : Involutive (cylinderFlipHomeomorph M) :=
  fun ⟨_, t⟩ ↦ Prod.ext rfl (unitInterval.symm_symm t)

variable {M}

/-- Pointwise evaluation of `cylinderFlipHomeomorph M` at $(x, t)$. -/
@[simp, grind =] theorem cylinderFlipHomeomorph_apply (x : M) (t : unitInterval) :
    cylinderFlipHomeomorph M (x, t) = (x, unitInterval.symm t) := by rfl

/-- `cylinderFlipHomeomorph` maps the incoming boundary inclusion `cylinderInl` to `cylinderInr`. -/
@[grind =] theorem cylinderFlipHomeomorph_cylinderInl (x : M) :
    cylinderFlipHomeomorph M (cylinderInl M x) = cylinderInr M x := by simp

/-- `cylinderFlipHomeomorph` maps the outgoing boundary inclusion `cylinderInr` to `cylinderInl`. -/
@[grind =] theorem cylinderFlipHomeomorph_cylinderInr (x : M) :
    cylinderFlipHomeomorph M (cylinderInr M x) = cylinderInl M x := by simp

variable (M) in
/-- `cylinderFlipHomeomorph` intertwines `cylinderDoubleBoundary` with `Equiv.sumComm M M`. -/
theorem cylinderFlipHomeomorph_comp_cylinderDoubleBoundary :
    cylinderFlipHomeomorph M ∘ cylinderDoubleBoundary M =
      cylinderDoubleBoundary M ∘ Equiv.sumComm M M := by
  funext z; rcases z with x | x <;> simp

end CylinderTopology

section GradedTwoTorsion

variable {Ω₀ : Type*} {Ω : ℕ → Type*} [Semiring Ω₀]

/-- When $1 + 1 = 0$ in $\Omega_0$, every $x \in \Omega_n$ satisfies $x + x = 0$. -/
theorem gradedModule_add_self_eq_zero [∀ n, AddCommMonoid (Ω n)] [∀ n, Module Ω₀ (Ω n)]
    (htwo : (1 : Ω₀) + 1 = 0) {n : ℕ} (x : Ω n) : x + x = 0 := by
  rw [← one_smul Ω₀ x, ← add_smul, htwo, zero_smul]

/-- When $1 + 1 = 0$ in $\Omega_0$, every $x \in \Omega_n$ satisfies $(2 : \mathbb{N}) \cdot x = 0$.
-/
theorem gradedModule_two_nsmul_eq_zero [∀ n, AddCommMonoid (Ω n)] [∀ n, Module Ω₀ (Ω n)]
    (htwo : (1 : Ω₀) + 1 = 0) {n : ℕ} (x : Ω n) : (2 : ℕ) • x = 0 :=
  (two_nsmul x).trans (gradedModule_add_self_eq_zero htwo x)

/-- When $1 + 1 = 0$ in $\Omega_0$, every $x \in \Omega_n$ in a graded group satisfies $-x = x$. -/
theorem gradedModule_neg_eq_self [∀ n, AddCommGroup (Ω n)] [∀ n, Module Ω₀ (Ω n)]
    (htwo : (1 : Ω₀) + 1 = 0) {n : ℕ} (x : Ω n) : -x = x :=
  neg_eq_iff_add_eq_zero.mpr (gradedModule_add_self_eq_zero htwo x)

end GradedTwoTorsion

/-- In $\mathbb{Z}/2\mathbb{Z}$, $1 + 1 = 0$. -/
theorem zmodTwo_one_add_one_eq_zero : (1 : ZMod 2) + 1 = 0 := by rfl

/-- Every element of the constant graded $\mathbb{Z}/2\mathbb{Z}$-module satisfies $x + x = 0$. -/
theorem zmodTwo_gradedModule_add_self_eq_zero (n : ℕ) (x : (fun _ : ℕ ↦ ZMod 2) n) : x + x = 0 :=
  gradedModule_add_self_eq_zero (Ω₀ := ZMod 2) (Ω := fun _ : ℕ ↦ ZMod 2)
    zmodTwo_one_add_one_eq_zero (n := n) x

/-- Active witness on the graded $\mathbb{Z}/2\mathbb{Z}$-module: $\exists x \neq 0$, $x + x = 0$.
-/
theorem exists_ne_zero_zmodTwo_add_self_eq_zero (n : ℕ) :
    ∃ x : (fun _ : ℕ ↦ ZMod 2) n, x ≠ 0 ∧ x + x = 0 :=
  ⟨1, one_ne_zero, zmodTwo_gradedModule_add_self_eq_zero n 1⟩

/-- Over $\mathbb{Z}$, $1 + 1 \neq 0$. -/
theorem int_one_add_one_ne_zero : (1 : ℤ) + 1 ≠ 0 := by decide

/-- Non-tautology witness on the graded $\mathbb{Z}$-module: $\exists x$, $x + x \neq 0$. -/
theorem exists_int_gradedModule_add_self_ne_zero (n : ℕ) :
    ∃ x : (fun _ : ℕ ↦ ℤ) n, x + x ≠ 0 := ⟨1, int_one_add_one_ne_zero⟩

/-! ### Radial sphere collapse, polar quotient bijection, and sphere Becker–Gottlieb map -/

section RadialSphereTransfer

/-- Polar identification relation $\sim_{S^0}$ on $V^+$ identifying $\{0, \infty\}$. -/
def SpherePolesRel {V : Type*} [Zero V] (z₁ z₂ : OnePoint V) : Prop :=
  z₁ = z₂ ∨ ((z₁ = ∞ ∨ z₁ = OnePoint.some 0) ∧ (z₂ = ∞ ∨ z₂ = OnePoint.some 0))

/-- Logical characterization of `PaperLib.Cobordism.PontryaginThom.SpherePolesRel`. -/
@[grind =] theorem spherePolesRel_iff {V : Type*} [Zero V] (z₁ z₂ : OnePoint V) :
    SpherePolesRel z₁ z₂ ↔
      z₁ = z₂ ∨ ((z₁ = ∞ ∨ z₁ = OnePoint.some 0) ∧ (z₂ = ∞ ∨ z₂ = OnePoint.some 0)) := Iff.rfl

/-- `SpherePolesRel` is an equivalence relation on $V^+$. -/
theorem equivalence_spherePolesRel {V : Type*} [Zero V] : Equivalence (SpherePolesRel (V := V)) :=
  equivalence_eq_or_both _

/-- Setoid on $V^+$ induced by `SpherePolesRel`. -/
def spherePolesSetoid (V : Type*) [Zero V] : Setoid (OnePoint V) :=
  ⟨SpherePolesRel, equivalence_spherePolesRel⟩

/-- On $\mathbb{R}^+$, `SpherePolesRel` identifies $\infty$ and $0$. -/
theorem spherePolesRel_infty_zero : SpherePolesRel (∞ : OnePoint ℝ) (OnePoint.some 0) :=
  .inr ⟨.inl rfl, .inr rfl⟩

/-- Non-reflexivity witness on $\mathbb{R}^+$: distinct poles $\infty$ and $0$ are related. -/
theorem exists_ne_spherePolesRel : ∃ z₁ : OnePoint ℝ, ∃ z₂ ≠ z₁, SpherePolesRel z₁ z₂ :=
  ⟨∞, OnePoint.some 0, coe_ne_infty 0, spherePolesRel_infty_zero⟩

/-- Non-tautology witness on $\mathbb{R}^+$: `SpherePolesRel` separates $\infty$ from $1$. -/
theorem not_spherePolesRel_infty_one : ¬ SpherePolesRel (∞ : OnePoint ℝ) (OnePoint.some 1) := by
  simp [spherePolesRel_iff]

variable {V : Type*} [NormedAddCommGroup V]

/-- Every element $u \in S(V)$ is nonzero in $V$. -/
theorem coe_unitSphere_ne_zero (u : Metric.sphere (0 : V) 1) : (u : V) ≠ 0 :=
  norm_ne_zero_iff.mp ((mem_sphere_zero_iff_norm.mp u.2).trans_ne one_ne_zero)

variable (V) in
/-- Unit-sphere projection $(S(V) \times E)^+ \to E^+$ sending $(u, y) \mapsto y$. -/
def sphereCollapseProj (E : Type*) : OnePoint (Metric.sphere (0 : V) 1 × E) → OnePoint E :=
  OnePoint.map Prod.snd

variable (V) in
/-- Definitional unfolding of `PaperLib.Cobordism.PontryaginThom.sphereCollapseProj`. -/
theorem sphereCollapseProj_def (E : Type*) :
    sphereCollapseProj V E = OnePoint.map Prod.snd := by rfl

/-- `sphereCollapseProj V E` preserves the basepoint $\infty$. -/
@[simp, grind =] theorem sphereCollapseProj_infty (E : Type*) :
    sphereCollapseProj V E ∞ = ∞ := by rfl

/-- On finite points $(u, y)$, `sphereCollapseProj V E` forgets the sphere coordinate $u$. -/
@[simp, grind =] theorem sphereCollapseProj_coe {E : Type*} (u : Metric.sphere (0 : V) 1) (y : E) :
    sphereCollapseProj V E (OnePoint.some (u, y)) = OnePoint.some y := by rfl

variable [NormedSpace ℝ V]

/-- Radial projection $V \setminus \{0\} \to S(V)$ sending $v \neq 0$ to $\|v\|^{-1} v \in S(V)$. -/
noncomputable def unitSphereRadialProj (v : V) (hv : v ≠ 0) : Metric.sphere (0 : V) 1 :=
  ⟨‖v‖⁻¹ • v, mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hv)⟩

/-- Definitional unfolding of `PaperLib.Cobordism.PontryaginThom.unitSphereRadialProj`. -/
theorem unitSphereRadialProj_def (v : V) (hv : v ≠ 0) :
    unitSphereRadialProj v hv =
      ⟨‖v‖⁻¹ • v, mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hv)⟩ := by
  rfl

/-- Underlying ambient vector of `unitSphereRadialProj v hv` is $\|v\|^{-1} v$. -/
@[simp, grind =] theorem coe_unitSphereRadialProj (v : V) (hv : v ≠ 0) :
    (unitSphereRadialProj v hv : V) = ‖v‖⁻¹ • v := by rfl

/-- Every vector produced by `unitSphereRadialProj` has norm $1$. -/
theorem norm_coe_unitSphereRadialProj (v : V) (hv : v ≠ 0) :
    ‖(unitSphereRadialProj v hv : V)‖ = 1 := norm_smul_inv_norm hv

/-- For $u \in S(V)$ and $t \in \mathbb{R}$, $\|e^t u\| = e^t$. -/
theorem norm_exp_smul_unitSphere (u : Metric.sphere (0 : V) 1) (t : ℝ) :
    ‖Real.exp t • (u : V)‖ = Real.exp t := by
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos t).le, mem_sphere_zero_iff_norm.mp u.2, mul_one]

/-- For $u \in S(V)$ and $t \in \mathbb{R}$, $\log \|e^t u\| = t$. -/
theorem log_norm_exp_smul_unitSphere (u : Metric.sphere (0 : V) 1) (t : ℝ) :
    Real.log ‖Real.exp t • (u : V)‖ = t := by rw [norm_exp_smul_unitSphere, Real.log_exp]

/-- Rescaling `unitSphereRadialProj v hv` by $e^{\log \|v\|}$ recovers $v$. -/
theorem exp_log_norm_smul_unitSphereRadialProj (v : V) (hv : v ≠ 0) :
    Real.exp (Real.log ‖v‖) • (unitSphereRadialProj v hv : V) = v := by
  rw [Real.exp_log (norm_pos_iff.mpr hv), coe_unitSphereRadialProj, smul_smul,
    mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv), one_smul]

/-- Applying `unitSphereRadialProj` to $e^t u$ ($u \in S(V)$) recovers $u$. -/
@[simp, grind =] theorem unitSphereRadialProj_exp_smul (u : Metric.sphere (0 : V) 1) (t : ℝ) :
    unitSphereRadialProj (Real.exp t • (u : V))
      (smul_ne_zero (Real.exp_ne_zero t) (coe_unitSphere_ne_zero u)) = u := by
  ext; rw [coe_unitSphereRadialProj, norm_exp_smul_unitSphere, smul_smul,
    inv_mul_cancel₀ (Real.exp_ne_zero t), one_smul]

/-- Radial Pontryagin–Thom collapse $\mathrm{PT}_V : V^+ \to (S(V) \times \mathbb{R})^+$. -/
noncomputable def spherePontryaginThom (z : OnePoint V) :
    OnePoint (Metric.sphere (0 : V) 1 × ℝ) := by
  classical
  exact OnePoint.elim z ∞ fun v ↦
    if hv : v = 0 then ∞ else OnePoint.some (unitSphereRadialProj v hv, Real.log ‖v‖)

/-- `spherePontryaginThom` preserves the basepoint $\infty$. -/
@[simp, grind =] theorem spherePontryaginThom_infty :
    spherePontryaginThom (∞ : OnePoint V) = ∞ := by rfl

/-- `spherePontryaginThom` sends the origin $0 \in V$ to $\infty$. -/
@[simp, grind =] theorem spherePontryaginThom_zero :
    spherePontryaginThom (OnePoint.some (0 : V)) = ∞ := by simp [spherePontryaginThom]

/-- On $v \neq 0$, `spherePontryaginThom` maps $v$ to $(\|v\|^{-1} v, \log \|v\|)$. -/
@[simp, grind =] theorem spherePontryaginThom_coe_of_ne_zero {v : V} (hv : v ≠ 0) :
    spherePontryaginThom (OnePoint.some v) =
      OnePoint.some (unitSphereRadialProj v hv, Real.log ‖v‖) := by simp [spherePontryaginThom, hv]

/-- Radial reconstruction $(S(V) \times \mathbb{R})^+ \to V^+$ sending $(u, t) \mapsto e^t u$. -/
noncomputable def spherePontryaginThomInv :
    OnePoint (Metric.sphere (0 : V) 1 × ℝ) → OnePoint V :=
  OnePoint.map fun p ↦ Real.exp p.2 • (p.1 : V)

/-- Definitional unfolding of `PaperLib.Cobordism.PontryaginThom.spherePontryaginThomInv`. -/
theorem spherePontryaginThomInv_def :
    (spherePontryaginThomInv : OnePoint (Metric.sphere (0 : V) 1 × ℝ) → OnePoint V) =
      OnePoint.map fun p ↦ Real.exp p.2 • (p.1 : V) := by rfl

/-- `spherePontryaginThomInv` preserves the basepoint $\infty$. -/
@[simp, grind =] theorem spherePontryaginThomInv_infty :
    spherePontryaginThomInv (∞ : OnePoint (Metric.sphere (0 : V) 1 × ℝ)) = ∞ := by rfl

/-- On finite points $(u, t)$, `spherePontryaginThomInv` returns $e^t u$. -/
@[simp, grind =] theorem spherePontryaginThomInv_coe (u : Metric.sphere (0 : V) 1) (t : ℝ) :
    spherePontryaginThomInv (OnePoint.some (u, t)) = OnePoint.some (Real.exp t • (u : V)) := by rfl

/-- On $V \setminus \{0\}$, `spherePontryaginThomInv` is a left inverse. -/
theorem spherePontryaginThomInv_spherePontryaginThom {v : V} (hv : v ≠ 0) :
    spherePontryaginThomInv (spherePontryaginThom (OnePoint.some v)) = OnePoint.some v := by
  rw [spherePontryaginThom_coe_of_ne_zero hv, spherePontryaginThomInv_coe]
  exact congrArg OnePoint.some (exp_log_norm_smul_unitSphereRadialProj v hv)

/-- `spherePontryaginThomInv` is a right inverse to `spherePontryaginThom` everywhere. -/
@[simp, grind =] theorem spherePontryaginThom_spherePontryaginThomInv
    (w : OnePoint (Metric.sphere (0 : V) 1 × ℝ)) :
    spherePontryaginThom (spherePontryaginThomInv w) = w := by
  induction w using OnePoint.rec with
  | infty => rfl
  | coe p =>
    rcases p with ⟨u, t⟩
    rw [spherePontryaginThomInv_coe, spherePontryaginThom_coe_of_ne_zero
      (smul_ne_zero (Real.exp_ne_zero t) (coe_unitSphere_ne_zero u))]
    exact congrArg OnePoint.some
      (Prod.ext (unitSphereRadialProj_exp_smul u t) (log_norm_exp_smul_unitSphere u t))

/-- `spherePontryaginThom` is surjective. -/
theorem surjective_spherePontryaginThom : Surjective (spherePontryaginThom (V := V)) :=
  RightInverse.surjective spherePontryaginThom_spherePontryaginThomInv

/-- `spherePontryaginThom z = ∞` if and only if $z = \infty$ or $z = 0$. -/
@[simp, grind =] theorem spherePontryaginThom_eq_infty_iff (z : OnePoint V) :
    spherePontryaginThom z = ∞ ↔ z = ∞ ∨ z = OnePoint.some 0 := by
  induction z using OnePoint.rec with
  | infty => simp
  | coe v => by_cases hv : v = 0 <;> simp [hv]

/-- `SpherePolesRel` characterizes fiber equality of `spherePontryaginThom`. -/
theorem spherePolesRel_iff_spherePontryaginThom_eq (z₁ z₂ : OnePoint V) :
    SpherePolesRel z₁ z₂ ↔ spherePontryaginThom z₁ = spherePontryaginThom z₂ := by
  symm
  rw [eq_iff_eq_or_eq_of_leftInv (g := spherePontryaginThomInv) (b₀ := ∞) ?_,
    spherePontryaginThom_eq_infty_iff, spherePontryaginThom_eq_infty_iff, spherePolesRel_iff]
  exact OnePoint.rec (fun hz ↦ (hz rfl).elim) fun v hz ↦
    spherePontryaginThomInv_spherePontryaginThom (fun hv ↦ hz (hv.symm ▸ spherePontryaginThom_zero))

variable (V) in
/-- Canonical polar quotient bijection $V^+ / {\sim_{S^0}} \simeq (S(V) \times \mathbb{R})^+$. -/
noncomputable def spherePontryaginThomQuotientEquiv :
    Quotient (spherePolesSetoid V) ≃ OnePoint (Metric.sphere (0 : V) 1 × ℝ) where
  toFun := Quotient.lift spherePontryaginThom fun z₁ z₂ h ↦
    (spherePolesRel_iff_spherePontryaginThom_eq z₁ z₂).mp h
  invFun w := Quotient.mk (spherePolesSetoid V) (spherePontryaginThomInv w)
  left_inv := Quotient.ind fun z ↦ Quotient.sound
    ((spherePolesRel_iff_spherePontryaginThom_eq
      (spherePontryaginThomInv (spherePontryaginThom z)) z).mpr
      (spherePontryaginThom_spherePontryaginThomInv (spherePontryaginThom z)))
  right_inv := spherePontryaginThom_spherePontryaginThomInv

/-- Evaluation of `spherePontryaginThomQuotientEquiv V` on a quotient class `[z]`. -/
@[simp, grind =] theorem spherePontryaginThomQuotientEquiv_mk (z : OnePoint V) :
    spherePontryaginThomQuotientEquiv V (Quotient.mk (spherePolesSetoid V) z) =
      spherePontryaginThom z := by rfl

/-- Evaluation of `(spherePontryaginThomQuotientEquiv V).symm` at $w$. -/
@[simp, grind =] theorem spherePontryaginThomQuotientEquiv_symm_apply
    (w : OnePoint (Metric.sphere (0 : V) 1 × ℝ)) :
    (spherePontryaginThomQuotientEquiv V).symm w =
      Quotient.mk (spherePolesSetoid V) (spherePontryaginThomInv w) := by rfl

variable (V) in
/-- Pointed zero-section map $(S(V) \times \mathbb{R})^+ \to (S(V) \times V)^+$. -/
def sphereZeroSectionMap :
    OnePoint (Metric.sphere (0 : V) 1 × ℝ) → OnePoint (Metric.sphere (0 : V) 1 × V) :=
  OnePoint.map fun p ↦ (p.1, p.2 • (p.1 : V))

variable (V) in
/-- Definitional unfolding of `PaperLib.Cobordism.PontryaginThom.sphereZeroSectionMap`. -/
theorem sphereZeroSectionMap_def :
    sphereZeroSectionMap V = OnePoint.map fun p ↦ (p.1, p.2 • (p.1 : V)) := by rfl

/-- `sphereZeroSectionMap V` preserves the basepoint $\infty$. -/
@[simp, grind =] theorem sphereZeroSectionMap_infty : sphereZeroSectionMap V ∞ = ∞ := by rfl

/-- On finite points $(u, t)$, `sphereZeroSectionMap V` maps $(u, t)$ to $(u, t u)$. -/
@[simp, grind =] theorem sphereZeroSectionMap_coe (u : Metric.sphere (0 : V) 1) (t : ℝ) :
    sphereZeroSectionMap V (OnePoint.some (u, t)) = OnePoint.some (u, t • (u : V)) := by rfl

variable (V) in
/-- The pointed zero-section map `sphereZeroSectionMap V` is injective. -/
theorem injective_sphereZeroSectionMap : Injective (sphereZeroSectionMap V) := by
  rw [sphereZeroSectionMap_def, onePointMap_injective_iff]
  rintro ⟨u₁, t₁⟩ ⟨u₂, t₂⟩ h; obtain ⟨rfl, ht⟩ := Prod.mk.inj h
  have hsub : (t₁ - t₂) • (u₁ : V) = 0 := by rw [sub_smul, ht, sub_self]
  exact Prod.ext rfl
    (sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right (coe_unitSphere_ne_zero u₁)))

/-- Point-set sphere Becker–Gottlieb map $b_S(V) : V^+ \to V^+$. -/
noncomputable def sphereBeckerGottliebMap (z : OnePoint V) : OnePoint V :=
  sphereCollapseProj V V (sphereZeroSectionMap V (spherePontryaginThom z))

/-- Definitional unfolding of `PaperLib.Cobordism.PontryaginThom.sphereBeckerGottliebMap`. -/
theorem sphereBeckerGottliebMap_def (z : OnePoint V) :
    sphereBeckerGottliebMap z =
      sphereCollapseProj V V (sphereZeroSectionMap V (spherePontryaginThom z)) := by rfl

/-- `sphereBeckerGottliebMap` preserves the basepoint $\infty$. -/
@[simp, grind =] theorem sphereBeckerGottliebMap_infty :
    sphereBeckerGottliebMap (∞ : OnePoint V) = ∞ := by rfl

/-- `sphereBeckerGottliebMap` sends the origin $0 \in V$ to $\infty$. -/
@[simp, grind =] theorem sphereBeckerGottliebMap_zero :
    sphereBeckerGottliebMap (OnePoint.some (0 : V)) = ∞ := by simp [sphereBeckerGottliebMap]

/-- On $v \neq 0$, `sphereBeckerGottliebMap` maps $v$ to $(\log \|v\|) \|v\|^{-1} v$. -/
@[simp, grind =] theorem sphereBeckerGottliebMap_coe_of_ne_zero {v : V} (hv : v ≠ 0) :
    sphereBeckerGottliebMap (OnePoint.some v) =
      OnePoint.some (Real.log ‖v‖ • (unitSphereRadialProj v hv : V)) := by
  simp [sphereBeckerGottliebMap, spherePontryaginThom_coe_of_ne_zero hv]

/-- `sphereBeckerGottliebMap z = ∞` if and only if $z = \infty$ or $z = 0$. -/
@[simp, grind =] theorem sphereBeckerGottliebMap_eq_infty_iff (z : OnePoint V) :
    sphereBeckerGottliebMap z = ∞ ↔ z = ∞ ∨ z = OnePoint.some 0 := by
  induction z using OnePoint.rec with
  | infty => simp
  | coe v => by_cases hv : v = 0 <;> simp [hv]

variable (V) in
/-- On $V^+$, the preimage of $\{\infty\}$ under `sphereBeckerGottliebMap` is $\{0, \infty\}$. -/
theorem preimage_sphereBeckerGottliebMap_infty :
    (sphereBeckerGottliebMap (V := V)) ⁻¹' {∞} = {OnePoint.some (0 : V), ∞} := by
  ext z; simp [or_comm]

/-- Non-vacuity witness on $\mathbb{R}$: `sphereBeckerGottliebMap` sends $e$ to $1 \neq \infty$. -/
theorem sphereBeckerGottliebMap_real_exp_one :
    sphereBeckerGottliebMap (OnePoint.some (Real.exp 1)) = OnePoint.some (1 : ℝ) := by
  have he : Real.exp 1 ≠ 0 := Real.exp_ne_zero 1
  rw [sphereBeckerGottliebMap_coe_of_ne_zero he, coe_unitSphereRadialProj,
    Real.norm_of_nonneg (Real.exp_pos 1).le, Real.log_exp, one_smul, smul_eq_mul,
    inv_mul_cancel₀ he]

end RadialSphereTransfer

/-! ### Smashed fiberwise Pontryagin–Thom collapse and Becker–Gottlieb transfer -/

section FiberwiseSmashTransfer

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Orthogonal sphere subset $S^{W^\perp} = \{\infty\} \cup W^\perp \subseteq E^+$ for $W \le E$. -/
def MemOrthogonalSphere (W : Submodule ℝ E) (z : OnePoint E) : Prop :=
  z = ∞ ∨ ∃ v ∈ Wᗮ, z = OnePoint.some v

/-- Logical characterization of `PaperLib.Cobordism.PontryaginThom.MemOrthogonalSphere`. -/
@[grind =] theorem memOrthogonalSphere_iff (W : Submodule ℝ E) (z : OnePoint E) :
    MemOrthogonalSphere W z ↔ z = ∞ ∨ ∃ v ∈ Wᗮ, z = OnePoint.some v := Iff.rfl

/-- The point at infinity $\infty$ belongs to `MemOrthogonalSphere W`. -/
@[simp] theorem memOrthogonalSphere_infty (W : Submodule ℝ E) : MemOrthogonalSphere W ∞ := .inl rfl

/-- A finite point $(v : E^+)$ belongs to `MemOrthogonalSphere W` if and only if $v \in W^\perp$.
-/
@[simp, grind =] theorem memOrthogonalSphere_coe_iff (W : Submodule ℝ E) (v : E) :
    MemOrthogonalSphere W (OnePoint.some v) ↔ v ∈ Wᗮ := by rw [memOrthogonalSphere_iff]; simp

/-- On any nontrivial real inner product space $E$, there exists $v \neq 0$ in $S^{\{0\}^\perp}$. -/
theorem exists_ne_zero_memOrthogonalSphere_bot [Nontrivial E] :
    ∃ v ≠ (0 : E), MemOrthogonalSphere (⊥ : Submodule ℝ E) (OnePoint.some v) :=
  let ⟨v, hv⟩ := exists_ne (0 : E); ⟨v, hv, (memOrthogonalSphere_coe_iff ⊥ v).mpr (by simp)⟩

/-- On $\mathbb{R}^+$, the finite point $1$ does not lie in $S^{\mathbb{R}^\perp}$. -/
theorem not_memOrthogonalSphere_top_one :
    ¬ MemOrthogonalSphere (⊤ : Submodule ℝ ℝ) (OnePoint.some 1) := by simp

/-- Smash reconstruction $((S(V) \times \mathbb{R}) \times V^\perp)^+ \to E^+$ sending $((u, t), w)$
to $e^t u + w$. -/
noncomputable def pontryaginThomSmashIdInv (V : Submodule ℝ E) :
    OnePoint ((Metric.sphere (0 : V) 1 × ℝ) × ↥Vᗮ) → OnePoint E :=
  OnePoint.map fun p ↦ Real.exp p.1.2 • ((p.1.1 : V) : E) + (p.2 : E)

/-- Definitional unfolding of `PaperLib.Cobordism.PontryaginThom.pontryaginThomSmashIdInv`. -/
theorem pontryaginThomSmashIdInv_def (V : Submodule ℝ E) :
    pontryaginThomSmashIdInv V =
      OnePoint.map fun p ↦ Real.exp p.1.2 • ((p.1.1 : V) : E) + (p.2 : E) := by rfl

/-- `pontryaginThomSmashIdInv V` preserves the basepoint $\infty$. -/
@[simp, grind =] theorem pontryaginThomSmashIdInv_infty (V : Submodule ℝ E) :
    pontryaginThomSmashIdInv V ∞ = ∞ := by rfl

/-- On finite points $((u, t), w)$, `pontryaginThomSmashIdInv V` returns $e^t u + w$. -/
@[simp, grind =] theorem pontryaginThomSmashIdInv_coe (V : Submodule ℝ E)
    (u : Metric.sphere (0 : V) 1) (t : ℝ) (w : ↥Vᗮ) :
    pontryaginThomSmashIdInv V (OnePoint.some ((u, t), w)) =
      OnePoint.some (Real.exp t • ((u : V) : E) + (w : E)) := by rfl

/-- Orthogonal sphere relation $\sim_{S^{W^\perp}}$ collapsing $S^{W^\perp}$ to a basepoint. -/
def OrthogonalSphereRel (W : Submodule ℝ E) (z₁ z₂ : OnePoint E) : Prop :=
  z₁ = z₂ ∨ (MemOrthogonalSphere W z₁ ∧ MemOrthogonalSphere W z₂)

/-- Logical characterization of `PaperLib.Cobordism.PontryaginThom.OrthogonalSphereRel`. -/
@[grind =] theorem orthogonalSphereRel_iff (W : Submodule ℝ E) (z₁ z₂ : OnePoint E) :
    OrthogonalSphereRel W z₁ z₂ ↔
      z₁ = z₂ ∨ (MemOrthogonalSphere W z₁ ∧ MemOrthogonalSphere W z₂) := Iff.rfl

/-- For every linear subspace $W \le E$, `OrthogonalSphereRel W` is an equivalence relation. -/
theorem equivalence_orthogonalSphereRel (W : Submodule ℝ E) :
    Equivalence (OrthogonalSphereRel W) := equivalence_eq_or_both _

/-- Setoid on $E^+$ collapsing $S^{W^\perp}$ to a single basepoint. -/
def orthogonalSphereSetoid (W : Submodule ℝ E) : Setoid (OnePoint E) :=
  ⟨OrthogonalSphereRel W, equivalence_orthogonalSphereRel W⟩

section ComplementedSubspace

variable (V : Submodule ℝ E) [V.HasOrthogonalProjection]

/-- Smashed Pontryagin–Thom collapse $\mathrm{PT}_V \wedge \mathrm{id}_{S^{V^\perp}}$. -/
noncomputable def pontryaginThomSmashId (z : OnePoint E) :
    OnePoint ((Metric.sphere (0 : V) 1 × ℝ) × ↥Vᗮ) := by
  classical
  exact OnePoint.elim z ∞ fun x ↦
    if hx : x ∈ Vᗮ then ∞
    else OnePoint.some ((unitSphereRadialProj (V.orthogonalProjectionOnto x)
        (mt (Submodule.orthogonalProjectionOnto_eq_zero_iff (K := V)).mp hx),
      Real.log ‖V.orthogonalProjectionOnto x‖), Vᗮ.orthogonalProjectionOnto x)

/-- `pontryaginThomSmashId V` preserves the basepoint $\infty$. -/
@[simp, grind =] theorem pontryaginThomSmashId_infty : pontryaginThomSmashId V ∞ = ∞ := by rfl

/-- Vectors $x \in V^\perp$ are collapsed to $\infty$ by `pontryaginThomSmashId V`. -/
@[simp, grind =] theorem pontryaginThomSmashId_coe_of_mem_orthogonal {x : E} (hx : x ∈ Vᗮ) :
    pontryaginThomSmashId V (OnePoint.some x) = ∞ := by simp [pontryaginThomSmashId, hx]

/-- Formula for `pontryaginThomSmashId V` on a vector $x \notin V^\perp$. -/
@[simp, grind =] theorem pontryaginThomSmashId_coe_of_notMem_orthogonal {x : E} (hx : x ∉ Vᗮ) :
    pontryaginThomSmashId V (OnePoint.some x) =
      OnePoint.some ((unitSphereRadialProj (V.orthogonalProjectionOnto x)
          (mt (Submodule.orthogonalProjectionOnto_eq_zero_iff (K := V)).mp hx),
        Real.log ‖V.orthogonalProjectionOnto x‖), Vᗮ.orthogonalProjectionOnto x) := by
  simp [pontryaginThomSmashId, hx]

/-- `pontryaginThomSmashIdInv V` is a right inverse to `pontryaginThomSmashId V` everywhere. -/
@[simp, grind =] theorem pontryaginThomSmashId_pontryaginThomSmashIdInv
    (q : OnePoint ((Metric.sphere (0 : V) 1 × ℝ) × ↥Vᗮ)) :
    pontryaginThomSmashId V (pontryaginThomSmashIdInv V q) = q := by
  induction q using OnePoint.rec with
  | infty => rfl
  | coe p =>
    rcases p with ⟨⟨u, t⟩, w⟩
    have hv : V.orthogonalProjectionOnto (Real.exp t • ((u : V) : E) + (w : E)) =
        Real.exp t • (u : V) := by
      rw [map_add, map_smul, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (u : V),
        (Submodule.orthogonalProjectionOnto_eq_zero_iff (K := V)).mpr w.2, add_zero]
    have hw : Vᗮ.orthogonalProjectionOnto (Real.exp t • ((u : V) : E) + (w : E)) = w := by
      rw [map_add, map_smul, (Submodule.orthogonalProjectionOnto_eq_zero_iff (K := Vᗮ)).mpr
        (Submodule.le_orthogonal_orthogonal V (u : V).2), smul_zero, zero_add,
        Submodule.orthogonalProjectionOnto_mem_subspace_eq_self w]
    have hnotMem : Real.exp t • ((u : V) : E) + (w : E) ∉ Vᗮ := by
      rw [← Submodule.orthogonalProjectionOnto_eq_zero_iff (K := V), hv]
      exact smul_ne_zero (Real.exp_ne_zero t) (coe_unitSphere_ne_zero u)
    rw [pontryaginThomSmashIdInv_coe, pontryaginThomSmashId_coe_of_notMem_orthogonal V hnotMem]
    refine congrArg OnePoint.some (Prod.ext (Prod.ext (Subtype.ext (by simp [hv])) ?_) hw)
    dsimp only; rw [hv, log_norm_exp_smul_unitSphere]

/-- On $E \setminus V^\perp$, `pontryaginThomSmashIdInv V` is a left inverse. -/
theorem pontryaginThomSmashIdInv_pontryaginThomSmashId_of_notMem {x : E} (hx : x ∉ Vᗮ) :
    pontryaginThomSmashIdInv V (pontryaginThomSmashId V (OnePoint.some x)) = OnePoint.some x := by
  rw [pontryaginThomSmashId_coe_of_notMem_orthogonal V hx, pontryaginThomSmashIdInv_coe]
  have h1 := congrArg (Subtype.val : V → E)
    (exp_log_norm_smul_unitSphereRadialProj (V.orthogonalProjectionOnto x)
      (mt (Submodule.orthogonalProjectionOnto_eq_zero_iff (K := V)).mp hx))
  dsimp only [Submodule.coe_smul_of_tower] at h1
  refine congrArg OnePoint.some ?_
  rw [h1, Submodule.coe_orthogonalProjectionOnto_apply,
    Submodule.coe_orthogonalProjectionOnto_apply,
    Submodule.starProjection_add_starProjection_orthogonal]

/-- `pontryaginThomSmashId V` is surjective. -/
theorem surjective_pontryaginThomSmashId : Surjective (pontryaginThomSmashId V) :=
  RightInverse.surjective (pontryaginThomSmashId_pontryaginThomSmashIdInv V)

/-- `pontryaginThomSmashId V z = ∞` if and only if $z \in S^{V^\perp}$. -/
@[simp, grind =] theorem pontryaginThomSmashId_eq_infty_iff (z : OnePoint E) :
    pontryaginThomSmashId V z = ∞ ↔ MemOrthogonalSphere V z := by
  induction z using OnePoint.rec with
  | infty => simp
  | coe x => by_cases hx : x ∈ Vᗮ <;> simp [hx]

/-- Fiberwise Becker–Gottlieb map $\tau_V : E^+ \to E^+$ for orthogonally complemented $V \le E$. -/
noncomputable def beckerGottliebFibreMap (z : OnePoint E) : OnePoint E :=
  OnePoint.map (fun p : (Metric.sphere (0 : V) 1 × ℝ) × ↥Vᗮ ↦
    p.1.2 • ((p.1.1 : V) : E) + (p.2 : E)) (pontryaginThomSmashId V z)

/-- Definitional unfolding of `PaperLib.Cobordism.PontryaginThom.beckerGottliebFibreMap`. -/
theorem beckerGottliebFibreMap_def (z : OnePoint E) :
    beckerGottliebFibreMap V z = OnePoint.map (fun p : (Metric.sphere (0 : V) 1 × ℝ) × ↥Vᗮ ↦
      p.1.2 • ((p.1.1 : V) : E) + (p.2 : E)) (pontryaginThomSmashId V z) := by rfl

/-- `beckerGottliebFibreMap V` preserves the basepoint $\infty$. -/
@[simp, grind =] theorem beckerGottliebFibreMap_infty : beckerGottliebFibreMap V ∞ = ∞ := by rfl

/-- Vectors $x \in V^\perp$ are mapped to $\infty$ by `beckerGottliebFibreMap V`. -/
@[simp, grind =] theorem beckerGottliebFibreMap_coe_of_mem_orthogonal {x : E} (hx : x ∈ Vᗮ) :
    beckerGottliebFibreMap V (OnePoint.some x) = ∞ := by simp [beckerGottliebFibreMap, hx]

/-- `beckerGottliebFibreMap V` sends $0 \in E$ to $\infty$. -/
theorem beckerGottliebFibreMap_zero : beckerGottliebFibreMap V (OnePoint.some (0 : E)) = ∞ :=
  beckerGottliebFibreMap_coe_of_mem_orthogonal V (Submodule.zero_mem Vᗮ)

/-- Formula for `beckerGottliebFibreMap V` on a vector $x \notin V^\perp$. -/
@[simp, grind =] theorem beckerGottliebFibreMap_coe_of_notMem_orthogonal {x : E} (hx : x ∉ Vᗮ) :
    beckerGottliebFibreMap V (OnePoint.some x) =
      OnePoint.some (Real.log ‖V.orthogonalProjectionOnto x‖ •
          ((unitSphereRadialProj (V.orthogonalProjectionOnto x)
            (mt (Submodule.orthogonalProjectionOnto_eq_zero_iff (K := V)).mp hx) : V) : E) +
        (Vᗮ.orthogonalProjectionOnto x : E)) := by
  simp [beckerGottliebFibreMap, pontryaginThomSmashId_coe_of_notMem_orthogonal V hx]

/-- `beckerGottliebFibreMap V z = ∞` if and only if $z \in S^{V^\perp}$. -/
@[simp, grind =] theorem beckerGottliebFibreMap_eq_infty_iff (z : OnePoint E) :
    beckerGottliebFibreMap V z = ∞ ↔ MemOrthogonalSphere V z := by
  induction z using OnePoint.rec with
  | infty => simp
  | coe x => by_cases hx : x ∈ Vᗮ <;> simp [hx]

/-- On $v \in V$, `beckerGottliebFibreMap V` agrees with `sphereBeckerGottliebMap`. -/
@[simp, grind =] theorem beckerGottliebFibreMap_coe_subspace (v : V) :
    beckerGottliebFibreMap V (OnePoint.some (v : E)) =
      OnePoint.map (Subtype.val : V → E) (sphereBeckerGottliebMap (OnePoint.some v)) := by
  by_cases hv : v = 0
  · subst hv; simp
  · have hnotMem : (v : E) ∉ Vᗮ := by
      rw [← Submodule.orthogonalProjectionOnto_eq_zero_iff (K := V),
        Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]; exact hv
    have horth : Vᗮ.orthogonalProjectionOnto (v : E) = 0 :=
      (Submodule.orthogonalProjectionOnto_eq_zero_iff (K := Vᗮ)).mpr
        (Submodule.le_orthogonal_orthogonal V v.2)
    rw [beckerGottliebFibreMap_coe_of_notMem_orthogonal V hnotMem,
      sphereBeckerGottliebMap_coe_of_ne_zero hv, OnePoint.map_some]
    exact congrArg OnePoint.some
      (by simp [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self, horth])

/-- On $V^+$, `beckerGottliebFibreMap V` restricts to `sphereBeckerGottliebMap`. -/
theorem beckerGottliebFibreMap_onePointMap_subtype (z : OnePoint V) :
    beckerGottliebFibreMap V (OnePoint.map (Subtype.val : V → E) z) =
      OnePoint.map (Subtype.val : V → E) (sphereBeckerGottliebMap z) :=
  OnePoint.rec rfl (beckerGottliebFibreMap_coe_subspace V) z

/-- `OrthogonalSphereRel V` characterizes fiber equality of `pontryaginThomSmashId V`. -/
theorem pontryaginThomSmashId_eq_iff_orthogonalSphereRel (z₁ z₂ : OnePoint E) :
    pontryaginThomSmashId V z₁ = pontryaginThomSmashId V z₂ ↔ OrthogonalSphereRel V z₁ z₂ := by
  rw [eq_iff_eq_or_eq_of_leftInv (g := pontryaginThomSmashIdInv V) (b₀ := ∞) ?_,
    pontryaginThomSmashId_eq_infty_iff, pontryaginThomSmashId_eq_infty_iff, orthogonalSphereRel_iff]
  exact OnePoint.rec (fun hz ↦ (hz rfl).elim) fun x hz ↦
    pontryaginThomSmashIdInv_pontryaginThomSmashId_of_notMem V
      (fun hx ↦ hz (pontryaginThomSmashId_coe_of_mem_orthogonal V hx))

/-- Canonical smash quotient bijection $E^+ / {\sim_{S^{V^\perp}}} \simeq ((S(V) \times \mathbb{R})
\times V^\perp)^+$. -/
noncomputable def orthogonalQuotientEquiv :
    Quotient (orthogonalSphereSetoid V) ≃ OnePoint ((Metric.sphere (0 : V) 1 × ℝ) × ↥Vᗮ) where
  toFun := Quotient.lift (pontryaginThomSmashId V) fun z₁ z₂ h ↦
    (pontryaginThomSmashId_eq_iff_orthogonalSphereRel V z₁ z₂).mpr h
  invFun q := Quotient.mk (orthogonalSphereSetoid V) (pontryaginThomSmashIdInv V q)
  left_inv := Quotient.ind fun z ↦ Quotient.sound
    ((pontryaginThomSmashId_eq_iff_orthogonalSphereRel V
      (pontryaginThomSmashIdInv V (pontryaginThomSmashId V z)) z).mp
      (pontryaginThomSmashId_pontryaginThomSmashIdInv V (pontryaginThomSmashId V z)))
  right_inv := pontryaginThomSmashId_pontryaginThomSmashIdInv V

/-- Evaluation of `orthogonalQuotientEquiv V` on a quotient class `[z]`. -/
@[simp, grind =] theorem orthogonalQuotientEquiv_mk (z : OnePoint E) :
    orthogonalQuotientEquiv V (Quotient.mk (orthogonalSphereSetoid V) z) =
      pontryaginThomSmashId V z := by rfl

/-- Evaluation of `(orthogonalQuotientEquiv V).symm` at $q$. -/
@[simp, grind =] theorem orthogonalQuotientEquiv_symm_apply
    (q : OnePoint ((Metric.sphere (0 : V) 1 × ℝ) × ↥Vᗮ)) :
    (orthogonalQuotientEquiv V).symm q =
      Quotient.mk (orthogonalSphereSetoid V) (pontryaginThomSmashIdInv V q) := by rfl

end ComplementedSubspace

/-- Subspace congruence for `beckerGottliebFibreMap` along $V_1 = V_2$. -/
theorem beckerGottliebFibreMap_congr {V₁ V₂ : Submodule ℝ E}
    [V₁.HasOrthogonalProjection] [V₂.HasOrthogonalProjection]
    (hV : V₁ = V₂) (z : OnePoint E) :
    beckerGottliebFibreMap V₁ z = beckerGottliebFibreMap V₂ z := by subst hV; rfl

/-- Isometric equivariance of `beckerGottliebFibreMap` under $\Phi : E \simeq_{\ell_i} E'$. -/
theorem beckerGottliebFibreMap_onePointMap_linearIsometryEquiv
    {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
    (Φ : E ≃ₗᵢ[ℝ] E') (V : Submodule ℝ E) [V.HasOrthogonalProjection] (z : OnePoint E) :
    beckerGottliebFibreMap (V.map (Φ.toLinearEquiv : E →ₗ[ℝ] E')) (OnePoint.map Φ z) =
      OnePoint.map Φ (beckerGottliebFibreMap V z) := by
  induction z using OnePoint.rec with
  | infty => rfl
  | coe x =>
    let V' : Submodule ℝ E' := V.map (Φ.toLinearEquiv : E →ₗ[ℝ] E')
    have hprojV : V'.starProjection (Φ x) = Φ (V.starProjection x) := by
      simp [V', Submodule.starProjection_map_apply]
    have hprojOrth : V'ᗮ.starProjection (Φ x) = Φ (Vᗮ.starProjection x) := by simp [hprojV]
    have hmem_iff : Φ x ∈ V'ᗮ ↔ x ∈ Vᗮ := by
      rw [← Submodule.orthogonalProjectionOnto_eq_zero_iff (K := V'),
        ← Submodule.orthogonalProjectionOnto_eq_zero_iff (K := V),
        ← Submodule.coe_eq_zero, ← Submodule.coe_eq_zero]
      simp [hprojV]
    by_cases hx : x ∈ Vᗮ
    · rw [OnePoint.map_some, beckerGottliebFibreMap_coe_of_mem_orthogonal V hx, OnePoint.map_infty]
      exact beckerGottliebFibreMap_coe_of_mem_orthogonal V' (hmem_iff.mpr hx)
    · rw [OnePoint.map_some, beckerGottliebFibreMap_coe_of_notMem_orthogonal V hx,
        OnePoint.map_some]
      refine (beckerGottliebFibreMap_coe_of_notMem_orthogonal V' (mt hmem_iff.mp hx)).trans
        (congrArg OnePoint.some ?_)
      simp only [coe_unitSphereRadialProj, Submodule.coe_smul_of_tower,
        Submodule.coe_orthogonalProjectionOnto_apply]
      change Real.log ‖V'.starProjection (Φ x)‖ • (‖V'.starProjection (Φ x)‖⁻¹ •
          V'.starProjection (Φ x)) + V'ᗮ.starProjection (Φ x) =
        Φ (Real.log ‖V.starProjection x‖ • (‖V.starProjection x‖⁻¹ •
          V.starProjection x) + Vᗮ.starProjection x)
      rw [hprojV, hprojOrth, Φ.norm_map, ← map_smul, ← map_smul, ← map_add]

/-- On $\mathbb{R}^+$, `OrthogonalSphereRel ⊥` identifies $\infty$ and $1$. -/
theorem orthogonalSphereRel_bot_infty_one :
    OrthogonalSphereRel (⊥ : Submodule ℝ ℝ) ∞ (OnePoint.some 1) :=
  .inr ⟨memOrthogonalSphere_infty ⊥, (memOrthogonalSphere_coe_iff ⊥ 1).mpr (by simp)⟩

/-- Non-reflexivity witness: distinct $\infty, 1 \in \mathbb{R}^+$ satisfy
`OrthogonalSphereRel ⊥`. -/
theorem exists_ne_orthogonalSphereRel_bot :
    ∃ z₁ : OnePoint ℝ, ∃ z₂ ≠ z₁, OrthogonalSphereRel (⊥ : Submodule ℝ ℝ) z₁ z₂ :=
  ⟨∞, OnePoint.some 1, coe_ne_infty 1, orthogonalSphereRel_bot_infty_one⟩

/-- Non-tautology witness on $\mathbb{R}^+$: `OrthogonalSphereRel ⊤` separates $\infty$ and $1$. -/
theorem not_orthogonalSphereRel_top_infty_one :
    ¬ OrthogonalSphereRel (⊤ : Submodule ℝ ℝ) ∞ (OnePoint.some 1) := by
  simp [orthogonalSphereRel_iff]

end FiberwiseSmashTransfer

end PaperLib.Cobordism.PontryaginThom
