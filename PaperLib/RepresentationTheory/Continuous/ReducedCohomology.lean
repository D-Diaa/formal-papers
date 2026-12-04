/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Normed.BoundedEquivariantRenorming
public import PaperLib.GroupTheory.Amenable.ControlledFoelner

/-!
# Continuous Representation 1-Cohomology, Almost Coboundaries, and Reduced Cohomology

This module develops first continuous representation cohomology (`IsOneCocycle`, `IsCoboundary`,
`IsAlmostCoboundary`, `reducedOneCohomology`, `HasVanishingReducedCohomology`) for continuous
representations `ContRepresentation R G E` under standard Lean axioms, together with the
Cornulier–Tessera vanishing theorem for sublinear $1$-cocycles on groups admitting controlled
Følner sequences.

## Main definitions

* `ContRepresentation.IsOneCocycle`, `ContRepresentation.oneCocycleSubmodule`: $1$-cocycles and
  their `R`-submodule $Z^1(\pi)$ in `G → E`.
* `ContRepresentation.IsCoboundary`, `ContRepresentation.coboundarySubmodule`: $1$-coboundaries
  and their `R`-submodule $B^1(\pi)$ in `G → E`.
* `ContRepresentation.IsAlmostCoboundary`, `ContRepresentation.reducedOneCohomology`,
  `ContRepresentation.HasVanishingReducedCohomology`: almost coboundaries, the reduced first
  cohomology quotient $H^1_{\mathrm{red}}(\pi) = Z^1(\pi) / (\overline{B^1(\pi)} \cap Z^1(\pi))$,
  and vanishing reduced $1$-cohomology.
* `ContRepresentation.intToRealCocycle`: the additive homomorphism `Multiplicative ℤ → ℝ`
  providing a nontrivial $1$-cocycle witness for the trivial action.

## Main results

* `ContRepresentation.IsOneCocycle.isCoboundary_of_finite`: finite-group averaging shows that every
  $1$-cocycle of a finite group over a characteristic-zero division ring is an exact coboundary.
* `ContRepresentation.isAlmostCoboundary_iff_mem_closure_coboundary`,
  `ContRepresentation.isClosed_oneCocycleSubmodule`,
  `ContRepresentation.hasVanishingReducedCohomology_iff_subsingleton_reducedOneCohomology`:
  pointwise-convergence closure characterization of almost coboundaries, closedness of $Z^1(\pi)$
  for Hausdorff targets, and equivalence between vanishing reduced $1$-cohomology and subsingleton
  `reducedOneCohomology`.
* `ContRepresentation.isAlmostCoboundary_of_controlledFoelner_of_sublinear`,
  `ContRepresentation.isAlmostCoboundary_of_hasControlledFoelnerSeq_of_sublinear`,
  `ContRepresentation.isAlmostCoboundary_of_controlledFoelner_of_sublinear_of_symmGen`,
  `ContRepresentation.isAlmostCoboundary_of_hasControlledFoelnerSeq_of_sublinear_of_symmGen`:
  Cornulier–Tessera vanishing criterion for $1$-cocycles of sublinear Cayley word-length growth
  along controlled right Følner sequences, with invariance under change of finite symmetric
  generating set.
* `ContRepresentation.hasVanishingReducedCohomology_zmodTwo`,
  `ContRepresentation.not_isAlmostCoboundary_intToRealCocycle`,
  `ContRepresentation.not_hasVanishingReducedCohomology_trivial_int`: positive finite-group and
  negative trivial-action linear-cocycle witnesses.

## References

* A. Guichardet, *Cohomologie des groupes topologiques et des algèbres de Lie*, CEDIC, 1980.
* B. Bekka, P. de la Harpe, and A. Valette, *Kazhdan's Property (T)*, Cambridge University Press,
  2008, `doi:10.1017/cbo9780511542749`.
* R. J. Zimmer, *Ergodic Theory and Semisimple Groups*, Birkhäuser, 1984,
  `doi:10.1007/978-1-4684-9488-4`.
* Y. Cornulier and R. Tessera, *On the vanishing of reduced 1-cohomology for Banach
  representations*, Ann. Inst. Fourier 70 (2020), no. 5, 1951–2003, Proposition 5.6,
  `doi:10.5802/aif.3363`.

## Tags

continuous representation, 1-cocycle, coboundary, reduced cohomology, controlled Foelner sequence
-/

public section

open Filter Set Topology
open scoped Pointwise symmDiff

namespace ContRepresentation

private lemma symm_intertwining {R G E F : Type*} [Ring R] [Monoid G] [AddCommGroup E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [Module R E] [AddCommGroup F]
    [TopologicalSpace F] [IsTopologicalAddGroup F] [Module R F]
    {π₁ : ContRepresentation R G E} {π₂ : ContRepresentation R G F} (e : E ≃L[R] F)
    (he : ∀ (g : G) (x : E), e (π₁ g x) = π₂ g (e x)) (g : G) (y : F) :
    e.symm (π₂ g y) = π₁ g (e.symm y) := by
  calc e.symm (π₂ g y) = e.symm (π₂ g (e (e.symm y))) := by rw [e.apply_symm_apply]
    _ = e.symm (e (π₁ g (e.symm y))) := by rw [he g (e.symm y)]
    _ = π₁ g (e.symm y) := e.symm_apply_apply _

/-! ### 1-Cocycles and 1-Coboundaries -/

section OneCocyclesAndCoboundaries

section Basic

variable {R G E : Type*} [Ring R] [Monoid G] [AddCommGroup E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [Module R E]

/-- A map `b : G → E` is a **$1$-cocycle** for `π : ContRepresentation R G E` if
`b (g * h) = b g + π g (b h)` for all `g, h : G`. -/
def IsOneCocycle (π : ContRepresentation R G E) (b : G → E) : Prop :=
  ∀ g h : G, b (g * h) = b g + π g (b h)

/-- Definitional unfolding of `ContRepresentation.IsOneCocycle`. -/
theorem isOneCocycle_def (π : ContRepresentation R G E) (b : G → E) :
    π.IsOneCocycle b = (∀ g h : G, b (g * h) = b g + π g (b h)) := by
  rfl

/-- Characterization of `ContRepresentation.IsOneCocycle`. -/
@[simp, grind =]
theorem isOneCocycle_iff {π : ContRepresentation R G E} {b : G → E} :
    π.IsOneCocycle b ↔ ∀ g h : G, b (g * h) = b g + π g (b h) :=
  Iff.rfl

/-- Evaluation of the $1$-cocycle identity on a product `g * h`. -/
theorem IsOneCocycle.map_mul {π : ContRepresentation R G E} {b : G → E}
    (hb : π.IsOneCocycle b) (g h : G) : b (g * h) = b g + π g (b h) :=
  hb g h

/-- Every $1$-cocycle vanishes at the identity element `1 : G`. -/
theorem IsOneCocycle.map_one {π : ContRepresentation R G E} {b : G → E}
    (hb : π.IsOneCocycle b) : b 1 = 0 := by
  have h := hb 1 1
  rw [mul_one, _root_.map_one π, one_apply_eq_self] at h
  exact left_eq_add.mp h

/-- Inverse formula `b g⁻¹ = -π g⁻¹ (b g)` for a $1$-cocycle of a group representation. -/
theorem IsOneCocycle.map_inv {G' : Type*} [Group G'] {π : ContRepresentation R G' E}
    {b : G' → E} (hb : π.IsOneCocycle b) (g : G') : b g⁻¹ = -π g⁻¹ (b g) := by
  have h := hb g⁻¹ g
  rw [inv_mul_cancel, hb.map_one] at h
  exact eq_neg_of_add_eq_zero_left h.symm

/-- The zero map is a $1$-cocycle. -/
theorem isOneCocycle_zero (π : ContRepresentation R G E) : π.IsOneCocycle 0 := fun g h ↦ by
  simp

/-- The sum of two $1$-cocycles is a $1$-cocycle. -/
theorem IsOneCocycle.add {π : ContRepresentation R G E} {b₁ b₂ : G → E}
    (hb₁ : π.IsOneCocycle b₁) (hb₂ : π.IsOneCocycle b₂) : π.IsOneCocycle (b₁ + b₂) := by
  intro g h
  simp only [Pi.add_apply, hb₁ g h, hb₂ g h, map_add]
  abel

/-- The negation of a $1$-cocycle is a $1$-cocycle. -/
theorem IsOneCocycle.neg {π : ContRepresentation R G E} {b : G → E}
    (hb : π.IsOneCocycle b) : π.IsOneCocycle (-b) := by
  intro g h
  simp only [Pi.neg_apply, hb g h, map_neg]
  abel

/-- The difference of two $1$-cocycles is a $1$-cocycle. -/
theorem IsOneCocycle.sub {π : ContRepresentation R G E} {b₁ b₂ : G → E}
    (hb₁ : π.IsOneCocycle b₁) (hb₂ : π.IsOneCocycle b₂) : π.IsOneCocycle (b₁ - b₂) := by
  intro g h
  simp only [Pi.sub_apply, hb₁ g h, hb₂ g h, map_sub]
  abel

/-- Scaling a $1$-cocycle by `r : R` yields a $1$-cocycle. -/
theorem IsOneCocycle.smul {π : ContRepresentation R G E} {b : G → E}
    (r : R) (hb : π.IsOneCocycle b) : π.IsOneCocycle (r • b) := by
  intro g h
  simp only [Pi.smul_apply, hb g h, map_smul, smul_add]

/-- Pulling back a $1$-cocycle along a monoid homomorphism `φ : H →* G` yields a $1$-cocycle
for `π.restrict φ`. -/
theorem IsOneCocycle.restrict {H : Type*} [Monoid H] {π : ContRepresentation R G E} {b : G → E}
    (hb : π.IsOneCocycle b) (φ : H →* G) : (π.restrict φ).IsOneCocycle (b ∘ φ) := by
  intro h₁ h₂
  dsimp only [Function.comp_apply]
  rw [_root_.map_mul φ, restrict_apply_apply]
  exact hb (φ h₁) (φ h₂)

/-- Restricting scalars of a continuous representation preserves $1$-cocycles. -/
theorem IsOneCocycle.restrictScalars (R₀ : Type*) [Ring R₀] [Module R₀ E]
    [LinearMap.CompatibleSMul E E R₀ R] {π : ContRepresentation R G E} {b : G → E}
    (hb : π.IsOneCocycle b) : (π.restrictScalars R₀).IsOneCocycle b := fun g h ↦ by
  simpa only [restrictScalars_apply_apply] using hb g h

/-- A function is a $1$-cocycle for `π.restrictScalars R₀` iff it is a $1$-cocycle for `π`. -/
theorem isOneCocycle_restrictScalars_iff (R₀ : Type*) [Ring R₀] [Module R₀ E]
    [LinearMap.CompatibleSMul E E R₀ R] (π : ContRepresentation R G E) (b : G → E) :
    (π.restrictScalars R₀).IsOneCocycle b ↔ π.IsOneCocycle b :=
  ⟨fun hb g h ↦ by simpa only [restrictScalars_apply_apply] using hb g h,
    fun hb ↦ hb.restrictScalars R₀⟩

/-- Transporting a $1$-cocycle across an intertwining continuous linear equivalence
`e : E ≃L[R] F`. -/
theorem IsOneCocycle.comp_continuousLinearEquiv {F : Type*} [AddCommGroup F] [TopologicalSpace F]
    [IsTopologicalAddGroup F] [Module R F] {π₁ : ContRepresentation R G E}
    {π₂ : ContRepresentation R G F} {b : G → E} (hb : π₁.IsOneCocycle b) (e : E ≃L[R] F)
    (he : ∀ (g : G) (x : E), e (π₁ g x) = π₂ g (e x)) :
    π₂.IsOneCocycle (e ∘ b) := by
  intro g h
  simp only [Function.comp_apply, hb g h, map_add, he]

/-- Transporting a $1$-cocycle forward along a continuous representation equivalence
`e : π₁.Equiv π₂`. -/
theorem Equiv.isOneCocycle_comp {F : Type*} [AddCommGroup F] [TopologicalSpace F]
    [IsTopologicalAddGroup F] [Module R F] {π₁ : ContRepresentation R G E}
    {π₂ : ContRepresentation R G F} (e : π₁.Equiv π₂) {b : G → E} (hb : π₁.IsOneCocycle b) :
    π₂.IsOneCocycle (fun g ↦ e (b g)) :=
  hb.comp_continuousLinearEquiv e.toContinuousLinearEquiv fun g x ↦ by
    simpa only [Equiv.toContinuousLinearEquiv_apply] using
      e.toContIntertwiningMap.isIntertwining g x

/-- Invariance of the $1$-cocycle property under a continuous representation equivalence. -/
theorem Equiv.isOneCocycle_comp_iff {F : Type*} [AddCommGroup F] [TopologicalSpace F]
    [IsTopologicalAddGroup F] [Module R F] {π₁ : ContRepresentation R G E}
    {π₂ : ContRepresentation R G F} (e : π₁.Equiv π₂) (b : G → E) :
    π₁.IsOneCocycle b ↔ π₂.IsOneCocycle (fun g ↦ e (b g)) := by
  refine ⟨e.isOneCocycle_comp, fun h ↦ ?_⟩
  have h' := e.symm.isOneCocycle_comp h
  simpa only [Equiv.symm_apply_apply] using h'

/-- The `R`-submodule of $1$-cocycles for `π : ContRepresentation R G E` in `G → E`. -/
def oneCocycleSubmodule (π : ContRepresentation R G E) : Submodule R (G → E) where
  carrier := {b : G → E | π.IsOneCocycle b}
  zero_mem' := isOneCocycle_zero π
  add_mem' ha hb := ha.add hb
  smul_mem' r _ hb := hb.smul r

/-- Definitional carrier characterization of `ContRepresentation.oneCocycleSubmodule`. -/
theorem oneCocycleSubmodule_def (π : ContRepresentation R G E) :
    (oneCocycleSubmodule π : Set (G → E)) = {b : G → E | π.IsOneCocycle b} := by
  rfl

/-- Membership characterization for `ContRepresentation.oneCocycleSubmodule`. -/
@[simp, grind =]
theorem mem_oneCocycleSubmodule_iff {π : ContRepresentation R G E} {b : G → E} :
    b ∈ oneCocycleSubmodule π ↔ π.IsOneCocycle b :=
  Iff.rfl

/-- A map `b : G → E` is a **$1$-coboundary** for `π : ContRepresentation R G E` if there exists
`v : E` such that `b g = v - π g v` for all `g : G`. -/
def IsCoboundary (π : ContRepresentation R G E) (b : G → E) : Prop :=
  ∃ v : E, ∀ g : G, b g = v - π g v

/-- Definitional unfolding of `ContRepresentation.IsCoboundary`. -/
theorem isCoboundary_def (π : ContRepresentation R G E) (b : G → E) :
    π.IsCoboundary b = (∃ v : E, ∀ g : G, b g = v - π g v) := by
  rfl

/-- Characterization of `ContRepresentation.IsCoboundary`. -/
@[simp, grind =]
theorem isCoboundary_iff {π : ContRepresentation R G E} {b : G → E} :
    π.IsCoboundary b ↔ ∃ v : E, ∀ g : G, b g = v - π g v :=
  Iff.rfl

/-- Sign-reversed characterization of coboundaries: `b g = π g v - v`. -/
theorem isCoboundary_iff_exists_apply_sub {π : ContRepresentation R G E} {b : G → E} :
    π.IsCoboundary b ↔ ∃ v : E, ∀ g : G, b g = π g v - v := by
  constructor <;> rintro ⟨v, hv⟩ <;> exact ⟨-v, fun g ↦ by
    rw [hv g, map_neg, sub_neg_eq_add, neg_add_eq_sub]⟩

/-- Every $1$-coboundary is a $1$-cocycle. -/
theorem IsCoboundary.isOneCocycle {π : ContRepresentation R G E} {b : G → E}
    (hb : π.IsCoboundary b) : π.IsOneCocycle b := by
  obtain ⟨v, hv⟩ := hb
  intro g h
  rw [hv (g * h), hv g, hv h, _root_.map_mul π, mul_apply_eq_comp, map_sub]
  abel

/-- The zero map is a $1$-coboundary. -/
theorem isCoboundary_zero (π : ContRepresentation R G E) : π.IsCoboundary 0 :=
  ⟨0, fun g ↦ by simp⟩

/-- The sum of two $1$-coboundaries is a $1$-coboundary. -/
theorem IsCoboundary.add {π : ContRepresentation R G E} {b₁ b₂ : G → E}
    (hb₁ : π.IsCoboundary b₁) (hb₂ : π.IsCoboundary b₂) : π.IsCoboundary (b₁ + b₂) := by
  obtain ⟨v₁, hv₁⟩ := hb₁
  obtain ⟨v₂, hv₂⟩ := hb₂
  refine ⟨v₁ + v₂, fun g ↦ ?_⟩
  simp only [Pi.add_apply, hv₁ g, hv₂ g, map_add]
  abel

/-- The negation of a $1$-coboundary is a $1$-coboundary. -/
theorem IsCoboundary.neg {π : ContRepresentation R G E} {b : G → E}
    (hb : π.IsCoboundary b) : π.IsCoboundary (-b) := by
  obtain ⟨v, hv⟩ := hb
  refine ⟨-v, fun g ↦ ?_⟩
  simp only [Pi.neg_apply, hv g, map_neg]
  abel

/-- The difference of two $1$-coboundaries is a $1$-coboundary. -/
theorem IsCoboundary.sub {π : ContRepresentation R G E} {b₁ b₂ : G → E}
    (hb₁ : π.IsCoboundary b₁) (hb₂ : π.IsCoboundary b₂) : π.IsCoboundary (b₁ - b₂) := by
  obtain ⟨v₁, hv₁⟩ := hb₁
  obtain ⟨v₂, hv₂⟩ := hb₂
  refine ⟨v₁ - v₂, fun g ↦ ?_⟩
  simp only [Pi.sub_apply, hv₁ g, hv₂ g, map_sub]
  abel

/-- Scaling a $1$-coboundary by `r : R` yields a $1$-coboundary. -/
theorem IsCoboundary.smul {π : ContRepresentation R G E} {b : G → E}
    (r : R) (hb : π.IsCoboundary b) : π.IsCoboundary (r • b) := by
  obtain ⟨v, hv⟩ := hb
  refine ⟨r • v, fun g ↦ ?_⟩
  simp only [Pi.smul_apply, hv g, map_smul, smul_sub]

/-- Pulling back a $1$-coboundary along a monoid homomorphism `φ : H →* G` yields a
$1$-coboundary for `π.restrict φ`. -/
theorem IsCoboundary.restrict {H : Type*} [Monoid H] {π : ContRepresentation R G E} {b : G → E}
    (hb : π.IsCoboundary b) (φ : H →* G) : (π.restrict φ).IsCoboundary (b ∘ φ) := by
  obtain ⟨v, hv⟩ := hb
  exact ⟨v, fun h ↦ hv (φ h)⟩

/-- Restricting scalars of a continuous representation preserves $1$-coboundaries. -/
theorem IsCoboundary.restrictScalars (R₀ : Type*) [Ring R₀] [Module R₀ E]
    [LinearMap.CompatibleSMul E E R₀ R] {π : ContRepresentation R G E} {b : G → E}
    (hb : π.IsCoboundary b) : (π.restrictScalars R₀).IsCoboundary b := by
  obtain ⟨v, hv⟩ := hb
  exact ⟨v, fun g ↦ by simpa only [restrictScalars_apply_apply] using hv g⟩

/-- A function is a $1$-coboundary for `π.restrictScalars R₀` iff it is a $1$-coboundary
for `π`. -/
theorem isCoboundary_restrictScalars_iff (R₀ : Type*) [Ring R₀] [Module R₀ E]
    [LinearMap.CompatibleSMul E E R₀ R] (π : ContRepresentation R G E) (b : G → E) :
    (π.restrictScalars R₀).IsCoboundary b ↔ π.IsCoboundary b :=
  ⟨fun ⟨v, hv⟩ ↦ ⟨v, fun g ↦ by simpa only [restrictScalars_apply_apply] using hv g⟩,
    fun hb ↦ hb.restrictScalars R₀⟩

/-- Transporting a $1$-coboundary across an intertwining continuous linear equivalence
`e : E ≃L[R] F`. -/
theorem IsCoboundary.comp_continuousLinearEquiv {F : Type*} [AddCommGroup F] [TopologicalSpace F]
    [IsTopologicalAddGroup F] [Module R F] {π₁ : ContRepresentation R G E}
    {π₂ : ContRepresentation R G F} {b : G → E} (hb : π₁.IsCoboundary b) (e : E ≃L[R] F)
    (he : ∀ (g : G) (x : E), e (π₁ g x) = π₂ g (e x)) :
    π₂.IsCoboundary (e ∘ b) := by
  obtain ⟨v, hv⟩ := hb
  exact ⟨e v, fun g ↦ by simp only [Function.comp_apply, hv g, map_sub, he]⟩

/-- Invariance of the $1$-coboundary property across an intertwining continuous linear
equivalence. -/
theorem isCoboundary_comp_continuousLinearEquiv_iff {F : Type*} [AddCommGroup F]
    [TopologicalSpace F] [IsTopologicalAddGroup F] [Module R F] {π₁ : ContRepresentation R G E}
    {π₂ : ContRepresentation R G F} (b : G → E) (e : E ≃L[R] F)
    (he : ∀ (g : G) (x : E), e (π₁ g x) = π₂ g (e x)) :
    π₁.IsCoboundary b ↔ π₂.IsCoboundary (e ∘ b) := by
  refine ⟨fun hb ↦ hb.comp_continuousLinearEquiv e he, fun hb ↦ ?_⟩
  have hback := hb.comp_continuousLinearEquiv e.symm (symm_intertwining e he)
  simpa only [Function.comp_def, ContinuousLinearEquiv.symm_apply_apply] using hback

/-- Invariance of the $1$-coboundary property under a continuous representation equivalence. -/
theorem Equiv.isCoboundary_comp_iff {F : Type*} [AddCommGroup F] [TopologicalSpace F]
    [IsTopologicalAddGroup F] [Module R F] {π₁ : ContRepresentation R G E}
    {π₂ : ContRepresentation R G F} (e : π₁.Equiv π₂) (b : G → E) :
    π₁.IsCoboundary b ↔ π₂.IsCoboundary (fun g ↦ e (b g)) :=
  isCoboundary_comp_continuousLinearEquiv_iff b e.toContinuousLinearEquiv fun g x ↦ by
    simpa only [Equiv.toContinuousLinearEquiv_apply] using
      e.toContIntertwiningMap.isIntertwining g x

/-- The `R`-submodule of $1$-coboundaries for `π : ContRepresentation R G E` in `G → E`. -/
def coboundarySubmodule (π : ContRepresentation R G E) : Submodule R (G → E) where
  carrier := {b : G → E | π.IsCoboundary b}
  zero_mem' := isCoboundary_zero π
  add_mem' ha hb := ha.add hb
  smul_mem' r _ hb := hb.smul r

/-- Definitional carrier characterization of `ContRepresentation.coboundarySubmodule`. -/
theorem coboundarySubmodule_def (π : ContRepresentation R G E) :
    (coboundarySubmodule π : Set (G → E)) = {b : G → E | π.IsCoboundary b} := by
  rfl

/-- Membership characterization for `ContRepresentation.coboundarySubmodule`. -/
@[simp, grind =]
theorem mem_coboundarySubmodule_iff {π : ContRepresentation R G E} {b : G → E} :
    b ∈ coboundarySubmodule π ↔ π.IsCoboundary b :=
  Iff.rfl

/-- Every $1$-coboundary lies in the $1$-cocycle submodule:
`coboundarySubmodule π ≤ oneCocycleSubmodule π`. -/
theorem coboundarySubmodule_le_oneCocycleSubmodule (π : ContRepresentation R G E) :
    coboundarySubmodule π ≤ oneCocycleSubmodule π := fun _ hb ↦
  IsCoboundary.isOneCocycle hb

end Basic

/-- **Finite-group averaging of $1$-cocycles**: for any finite group `G` and any continuous
representation `π` over a division ring `𝕜` of characteristic zero, every $1$-cocycle `b : G → E`
is an exact coboundary witnessed by `v = |G|⁻¹ • ∑ h : G, b h`. -/
theorem IsOneCocycle.isCoboundary_of_finite {𝕜 G E : Type*} [DivisionRing 𝕜] [CharZero 𝕜]
    [Group G] [Finite G] [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [Module 𝕜 E] {π : ContRepresentation 𝕜 G E} {b : G → E} (hb : π.IsOneCocycle b) :
    π.IsCoboundary b := by
  let _ : Fintype G := Fintype.ofFinite G
  let s : E := ∑ h : G, b h
  have hcard_ne : (Fintype.card G : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  refine ⟨(Fintype.card G : 𝕜)⁻¹ • s, fun g ↦ ?_⟩
  have hsum : π g s = s - (Fintype.card G : ℕ) • b g := by
    dsimp [s]
    rw [map_sum]
    have hpt : (fun h : G ↦ π g (b h)) = fun h : G ↦ b (g * h) - b g := by
      ext h
      exact eq_sub_of_add_eq' (hb g h).symm
    rw [hpt, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ]
    have hshift : (∑ h : G, b (g * h)) = ∑ h : G, b h :=
      Fintype.sum_equiv (Equiv.mulLeft g) (fun h ↦ b (g * h)) b fun _ ↦ rfl
    rw [hshift]
  rw [map_smul, hsum, ← smul_sub, sub_sub_cancel, ← Nat.cast_smul_eq_nsmul 𝕜 (Fintype.card G),
    smul_smul, inv_mul_cancel₀ hcard_ne, one_smul]

end OneCocyclesAndCoboundaries

/-! ### Almost Coboundaries and Reduced 1-Cohomology -/

section AlmostCoboundariesAndReducedCohomology

section Seminormed

variable {R G E : Type*} [Ring R] [Monoid G] [SeminormedAddCommGroup E] [Module R E]

/-- A map `b : G → E` is an **almost coboundary** for `π : ContRepresentation R G E` if on every
finite subset `K : Finset G` and for every `ε > 0`, `b` can be approximated within `ε` by a
coboundary `g ↦ v - π g v`. -/
def IsAlmostCoboundary (π : ContRepresentation R G E) (b : G → E) : Prop :=
  ∀ (K : Finset G) (ε : ℝ), 0 < ε → ∃ v : E, ∀ g ∈ K, ‖b g - (v - π g v)‖ < ε

/-- Definitional unfolding of `ContRepresentation.IsAlmostCoboundary`. -/
theorem isAlmostCoboundary_def (π : ContRepresentation R G E) (b : G → E) :
    π.IsAlmostCoboundary b =
      (∀ (K : Finset G) (ε : ℝ), 0 < ε → ∃ v : E, ∀ g ∈ K, ‖b g - (v - π g v)‖ < ε) := by
  rfl

/-- Characterization of `ContRepresentation.IsAlmostCoboundary`. -/
@[simp, grind =]
theorem isAlmostCoboundary_iff {π : ContRepresentation R G E} {b : G → E} :
    π.IsAlmostCoboundary b ↔
      ∀ (K : Finset G) (ε : ℝ), 0 < ε → ∃ v : E, ∀ g ∈ K, ‖b g - (v - π g v)‖ < ε :=
  Iff.rfl

/-- Sign-reversed characterization of almost coboundaries: `‖b g - (π g v - v)‖ < ε`. -/
theorem isAlmostCoboundary_iff_exists_apply_sub {π : ContRepresentation R G E} {b : G → E} :
    π.IsAlmostCoboundary b ↔
      ∀ (K : Finset G) (ε : ℝ), 0 < ε → ∃ v : E, ∀ g ∈ K, ‖b g - (π g v - v)‖ < ε := by
  constructor
  · intro hb K ε hε
    obtain ⟨v, hv⟩ := hb K ε hε
    refine ⟨-v, fun g hg ↦ ?_⟩
    simpa only [map_neg, neg_sub_neg, neg_sub] using hv g hg
  · intro hb K ε hε
    obtain ⟨v, hv⟩ := hb K ε hε
    refine ⟨-v, fun g hg ↦ ?_⟩
    simpa only [map_neg, sub_neg_eq_add, neg_add_eq_sub] using hv g hg

/-- Every $1$-coboundary is an almost coboundary. -/
theorem IsCoboundary.isAlmostCoboundary {π : ContRepresentation R G E} {b : G → E}
    (hb : π.IsCoboundary b) : π.IsAlmostCoboundary b := by
  obtain ⟨v, hv⟩ := hb
  intro K ε hε
  exact ⟨v, fun g _ ↦ by simpa only [hv g, sub_self, norm_zero] using hε⟩

/-- The zero map is an almost coboundary. -/
theorem isAlmostCoboundary_zero (π : ContRepresentation R G E) : π.IsAlmostCoboundary 0 :=
  (isCoboundary_zero π).isAlmostCoboundary

/-- **Topological characterization of almost coboundaries**: `b : G → E` is an almost coboundary
for `π` if and only if `b` belongs to the closure of `coboundarySubmodule π` in the product
topology (topology of pointwise convergence) on `G → E`. -/
theorem isAlmostCoboundary_iff_mem_closure_coboundary {π : ContRepresentation R G E} {b : G → E} :
    π.IsAlmostCoboundary b ↔ b ∈ closure (coboundarySubmodule π : Set (G → E)) := by
  constructor
  · intro hb
    rw [mem_closure_iff_nhds]
    intro U hU
    rw [nhds_pi, Filter.mem_pi'] at hU
    obtain ⟨K, t, ht, hKsub⟩ := hU
    have hball : ∀ g : G, ∃ r : ℝ, 0 < r ∧ Metric.ball (b g) r ⊆ t g := fun g ↦
      Metric.mem_nhds_iff.mp (ht g)
    choose r hrpos hrsub using hball
    by_cases hK : K.Nonempty
    · let ε : ℝ := K.inf' hK r
      have hε : 0 < ε := (Finset.lt_inf'_iff hK).mpr fun g _ ↦ hrpos g
      obtain ⟨v, hv⟩ := hb K ε hε
      refine ⟨fun g ↦ v - π g v, hKsub fun g hg ↦ ?_, ⟨v, fun _ ↦ rfl⟩⟩
      have hle : ε ≤ r g := Finset.inf'_le r hg
      refine hrsub g ?_
      rw [Metric.mem_ball, dist_comm, dist_eq_norm]
      exact (hv g hg).trans_le hle
    · have hKemp : K = ∅ := Finset.not_nonempty_iff_eq_empty.mp hK
      refine ⟨0, hKsub fun g hg ↦ ?_, ⟨0, fun _ ↦ by simp⟩⟩
      simp [hKemp] at hg
  · intro hmem K ε hε
    let U : Set (G → E) := Set.pi (K : Set G) fun g ↦ Metric.ball (b g) ε
    have hUopen : IsOpen U := isOpen_set_pi K.finite_toSet fun _ _ ↦ Metric.isOpen_ball
    have hbU : b ∈ U := fun g _ ↦ Metric.mem_ball_self hε
    obtain ⟨f, hfU, hfcob⟩ := mem_closure_iff.mp hmem U hUopen hbU
    obtain ⟨v, hv⟩ := mem_coboundarySubmodule_iff.mp hfcob
    refine ⟨v, fun g hg ↦ ?_⟩
    have hdist : dist (f g) (b g) < ε := hfU g hg
    simpa only [hv g, dist_comm, dist_eq_norm] using hdist

/-- Pulling back an almost coboundary along a monoid homomorphism `φ : H →* G` yields an almost
coboundary for `π.restrict φ`. -/
theorem IsAlmostCoboundary.restrict {H : Type*} [Monoid H] {π : ContRepresentation R G E}
    {b : G → E} (hb : π.IsAlmostCoboundary b) (φ : H →* G) :
    (π.restrict φ).IsAlmostCoboundary (b ∘ φ) := by
  classical
  intro K ε hε
  obtain ⟨v, hv⟩ := hb (K.image φ) ε hε
  exact ⟨v, fun h hh ↦ hv (φ h) (Finset.mem_image_of_mem φ hh)⟩

/-- Transporting an almost coboundary across an intertwining continuous linear equivalence
`e : E ≃L[R] F`. -/
theorem IsAlmostCoboundary.congr {F : Type*} [SeminormedAddCommGroup F] [Module R F]
    {π₁ : ContRepresentation R G E} {π₂ : ContRepresentation R G F} {b : G → E}
    (hb : π₁.IsAlmostCoboundary b) (e : E ≃L[R] F)
    (he : ∀ (g : G) (x : E), e (π₁ g x) = π₂ g (e x)) :
    π₂.IsAlmostCoboundary (e ∘ b) := by
  rw [isAlmostCoboundary_iff_mem_closure_coboundary] at hb ⊢
  let Φ : (G → E) → (G → F) := fun f g ↦ e (f g)
  have hΦ_cont : Continuous Φ := continuous_pi fun g ↦ e.continuous.comp (continuous_apply g)
  have hΦ_maps : MapsTo Φ (coboundarySubmodule π₁ : Set (G → E))
      (coboundarySubmodule π₂ : Set (G → F)) := fun f hf ↦
    (IsCoboundary.comp_continuousLinearEquiv (mem_coboundarySubmodule_iff.mp hf) e he)
  exact (hΦ_maps.closure hΦ_cont) hb

/-- Invariance of the almost-coboundary property across an intertwining continuous linear
equivalence. -/
theorem isAlmostCoboundary_congr_iff {F : Type*} [SeminormedAddCommGroup F] [Module R F]
    {π₁ : ContRepresentation R G E} {π₂ : ContRepresentation R G F} (b : G → E) (e : E ≃L[R] F)
    (he : ∀ (g : G) (x : E), e (π₁ g x) = π₂ g (e x)) :
    π₁.IsAlmostCoboundary b ↔ π₂.IsAlmostCoboundary (e ∘ b) := by
  refine ⟨fun hb ↦ hb.congr e he, fun hb ↦ ?_⟩
  have hback := hb.congr e.symm (symm_intertwining e he)
  simpa only [Function.comp_def, ContinuousLinearEquiv.symm_apply_apply] using hback

/-- Restricting scalars of a continuous representation preserves almost coboundaries. -/
theorem IsAlmostCoboundary.restrictScalars (R₀ : Type*) [Ring R₀] [Module R₀ E]
    [LinearMap.CompatibleSMul E E R₀ R] {π : ContRepresentation R G E} {b : G → E}
    (hb : π.IsAlmostCoboundary b) : (π.restrictScalars R₀).IsAlmostCoboundary b :=
  fun K ε hε ↦ by simpa only [restrictScalars_apply_apply] using hb K ε hε

/-- A function is an almost coboundary for `π.restrictScalars R₀` iff it is an almost coboundary
for `π`. -/
theorem isAlmostCoboundary_restrictScalars_iff (R₀ : Type*) [Ring R₀] [Module R₀ E]
    [LinearMap.CompatibleSMul E E R₀ R] (π : ContRepresentation R G E) (b : G → E) :
    (π.restrictScalars R₀).IsAlmostCoboundary b ↔ π.IsAlmostCoboundary b :=
  ⟨fun hb K ε hε ↦ by simpa only [restrictScalars_apply_apply] using hb K ε hε,
    fun hb ↦ hb.restrictScalars R₀⟩

/-- Transporting an almost coboundary forward along a continuous representation equivalence
`e : π₁.Equiv π₂`. -/
theorem Equiv.isAlmostCoboundary_comp {F : Type*} [SeminormedAddCommGroup F] [Module R F]
    {π₁ : ContRepresentation R G E} {π₂ : ContRepresentation R G F} (e : π₁.Equiv π₂)
    {b : G → E} (hb : π₁.IsAlmostCoboundary b) :
    π₂.IsAlmostCoboundary (fun g ↦ e (b g)) :=
  hb.congr e.toContinuousLinearEquiv fun g x ↦ by
    simpa only [Equiv.toContinuousLinearEquiv_apply] using
      e.toContIntertwiningMap.isIntertwining g x

/-- Invariance of the almost-coboundary property under a continuous representation equivalence. -/
theorem Equiv.isAlmostCoboundary_comp_iff {F : Type*} [SeminormedAddCommGroup F] [Module R F]
    {π₁ : ContRepresentation R G E} {π₂ : ContRepresentation R G F} (e : π₁.Equiv π₂)
    (b : G → E) :
    π₁.IsAlmostCoboundary b ↔ π₂.IsAlmostCoboundary (fun g ↦ e (b g)) :=
  isAlmostCoboundary_congr_iff b e.toContinuousLinearEquiv fun g x ↦ by
    simpa only [Equiv.toContinuousLinearEquiv_apply] using
      e.toContIntertwiningMap.isIntertwining g x

/-- On a discrete topological monoid `G`, `IsAlmostCoboundary` is equivalent to uniform
coboundary approximation on compact subsets of `G`. -/
theorem isAlmostCoboundary_iff_forall_isCompact [TopologicalSpace G] [DiscreteTopology G]
    (π : ContRepresentation R G E) (b : G → E) :
    π.IsAlmostCoboundary b ↔
      ∀ (K : Set G), IsCompact K → ∀ (ε : ℝ), 0 < ε →
        ∃ v : E, ∀ g ∈ K, ‖b g - (v - π g v)‖ < ε := by
  constructor
  · intro hb K hK ε hε
    obtain ⟨v, hv⟩ := hb hK.finite_of_discrete.toFinset ε hε
    exact ⟨v, fun g hg ↦ hv g (hK.finite_of_discrete.mem_toFinset.mpr hg)⟩
  · intro h K ε hε
    exact h (K : Set G) K.finite_toSet.isCompact ε hε

/-- The sum of two almost coboundaries is an almost coboundary. -/
theorem IsAlmostCoboundary.add {π : ContRepresentation R G E} {b₁ b₂ : G → E}
    (hb₁ : π.IsAlmostCoboundary b₁) (hb₂ : π.IsAlmostCoboundary b₂) :
    π.IsAlmostCoboundary (b₁ + b₂) := by
  intro K ε hε
  obtain ⟨v₁, hv₁⟩ := hb₁ K (ε / 2) (half_pos hε)
  obtain ⟨v₂, hv₂⟩ := hb₂ K (ε / 2) (half_pos hε)
  refine ⟨v₁ + v₂, fun g hg ↦ ?_⟩
  have hsub : (b₁ + b₂) g - ((v₁ + v₂) - π g (v₁ + v₂)) =
      (b₁ g - (v₁ - π g v₁)) + (b₂ g - (v₂ - π g v₂)) := by
    simp only [Pi.add_apply, map_add]
    abel
  rw [hsub]
  calc ‖(b₁ g - (v₁ - π g v₁)) + (b₂ g - (v₂ - π g v₂))‖
      ≤ ‖b₁ g - (v₁ - π g v₁)‖ + ‖b₂ g - (v₂ - π g v₂)‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add (hv₁ g hg) (hv₂ g hg)
    _ = ε := add_halves ε

/-- The negation of an almost coboundary is an almost coboundary. -/
theorem IsAlmostCoboundary.neg {π : ContRepresentation R G E} {b : G → E}
    (hb : π.IsAlmostCoboundary b) : π.IsAlmostCoboundary (-b) := by
  intro K ε hε
  obtain ⟨v, hv⟩ := hb K ε hε
  refine ⟨-v, fun g hg ↦ ?_⟩
  have hsub : (-b) g - (-v - π g (-v)) = -(b g - (v - π g v)) := by
    simp only [Pi.neg_apply, map_neg]
    abel
  rw [hsub, norm_neg]
  exact hv g hg

/-- The difference of two almost coboundaries is an almost coboundary. -/
theorem IsAlmostCoboundary.sub {π : ContRepresentation R G E} {b₁ b₂ : G → E}
    (hb₁ : π.IsAlmostCoboundary b₁) (hb₂ : π.IsAlmostCoboundary b₂) :
    π.IsAlmostCoboundary (b₁ - b₂) := by
  simpa only [sub_eq_add_neg] using hb₁.add hb₂.neg

/-- Scaling an almost coboundary by `r : R` preserves almost coboundaries when scalar
multiplication by constants is continuous on `E`. -/
theorem IsAlmostCoboundary.smul [ContinuousConstSMul R E] {π : ContRepresentation R G E}
    {b : G → E} (r : R) (hb : π.IsAlmostCoboundary b) : π.IsAlmostCoboundary (r • b) := by
  rw [isAlmostCoboundary_iff_mem_closure_coboundary] at hb ⊢
  exact (coboundarySubmodule π).smul_closure_subset r ⟨b, hb, rfl⟩

end Seminormed

section ClosednessAndReducedQuotient

/-- **Closedness of $1$-cocycles**: when `E` is Hausdorff, `oneCocycleSubmodule π` is closed in
the product topology on `G → E`. -/
theorem isClosed_oneCocycleSubmodule {R G E : Type*} [Ring R] [Monoid G] [AddCommGroup E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [T2Space E] [Module R E]
    (π : ContRepresentation R G E) :
    IsClosed (oneCocycleSubmodule π : Set (G → E)) := by
  have heq : (oneCocycleSubmodule π : Set (G → E)) =
      ⋂ g : G, ⋂ h : G, {b : G → E | b (g * h) = b g + π g (b h)} := by
    ext b
    simp only [SetLike.mem_coe, mem_oneCocycleSubmodule_iff, isOneCocycle_iff, Set.mem_iInter,
      Set.mem_ofPred_eq]
  rw [heq]
  refine isClosed_iInter fun g ↦ isClosed_iInter fun h ↦ ?_
  exact isClosed_eq (continuous_apply (g * h))
    ((continuous_apply g).add ((π g).continuous.comp (continuous_apply h)))

/-- When `E` is Hausdorff and scalar multiplication by constants is continuous, the topological
closure of `coboundarySubmodule π` is contained in `oneCocycleSubmodule π`. -/
theorem coboundarySubmodule_topologicalClosure_le_oneCocycleSubmodule {R G E : Type*} [Ring R]
    [Monoid G] [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E] [T2Space E]
    [Module R E] [ContinuousConstSMul R E] (π : ContRepresentation R G E) :
    (coboundarySubmodule π).topologicalClosure ≤ oneCocycleSubmodule π :=
  (coboundarySubmodule π).topologicalClosure_minimal
    (coboundarySubmodule_le_oneCocycleSubmodule π) (isClosed_oneCocycleSubmodule π)

/-- When `E` is Hausdorff, every almost coboundary is a $1$-cocycle. -/
theorem IsAlmostCoboundary.isOneCocycle {R G E : Type*} [Ring R] [Monoid G]
    [SeminormedAddCommGroup E] [T2Space E] [Module R E] {π : ContRepresentation R G E} {b : G → E}
    (hb : π.IsAlmostCoboundary b) : π.IsOneCocycle b :=
  (isClosed_oneCocycleSubmodule π).closure_subset_iff.mpr
    (coboundarySubmodule_le_oneCocycleSubmodule π)
    (isAlmostCoboundary_iff_mem_closure_coboundary.mp hb)

/-- The **first reduced cohomology** `reducedOneCohomology π` (`H¹_red(G, E)`), defined as the
quotient of the $1$-cocycle submodule by the closure of the $1$-coboundary submodule. -/
abbrev reducedOneCohomology {R G E : Type*} [Ring R] [Monoid G] [AddCommGroup E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [Module R E] [ContinuousConstSMul R E]
    (π : ContRepresentation R G E) :=
  oneCocycleSubmodule π ⧸
    (coboundarySubmodule π).topologicalClosure.comap (oneCocycleSubmodule π).subtype

/-- A continuous representation `π` has **vanishing reduced $1$-cohomology** if every
$1$-cocycle for `π` is an almost coboundary. -/
def HasVanishingReducedCohomology {R G E : Type*} [Ring R] [Monoid G]
    [SeminormedAddCommGroup E] [Module R E] (π : ContRepresentation R G E) : Prop :=
  ∀ b : G → E, π.IsOneCocycle b → π.IsAlmostCoboundary b

/-- Definitional unfolding of `ContRepresentation.HasVanishingReducedCohomology`. -/
theorem hasVanishingReducedCohomology_def {R G E : Type*} [Ring R] [Monoid G]
    [SeminormedAddCommGroup E] [Module R E] (π : ContRepresentation R G E) :
    π.HasVanishingReducedCohomology =
      (∀ b : G → E, π.IsOneCocycle b → π.IsAlmostCoboundary b) := by
  rfl

/-- Characterization of `ContRepresentation.HasVanishingReducedCohomology`. -/
@[simp, grind =]
theorem hasVanishingReducedCohomology_iff {R G E : Type*} [Ring R] [Monoid G]
    [SeminormedAddCommGroup E] [Module R E] {π : ContRepresentation R G E} :
    π.HasVanishingReducedCohomology ↔ ∀ b : G → E, π.IsOneCocycle b → π.IsAlmostCoboundary b :=
  Iff.rfl

/-- Extract almost-coboundary approximation of any $1$-cocycle from
`HasVanishingReducedCohomology`. -/
theorem HasVanishingReducedCohomology.isAlmostCoboundary {R G E : Type*} [Ring R] [Monoid G]
    [SeminormedAddCommGroup E] [Module R E] {π : ContRepresentation R G E}
    (hπ : π.HasVanishingReducedCohomology) {b : G → E} (hb : π.IsOneCocycle b) :
    π.IsAlmostCoboundary b :=
  hπ b hb

/-- Vanishing reduced $1$-cohomology transfers across any intertwining continuous linear
equivalence `e : E ≃L[R] F`. -/
theorem HasVanishingReducedCohomology.congr {R G E F : Type*} [Ring R] [Monoid G]
    [SeminormedAddCommGroup E] [Module R E] [SeminormedAddCommGroup F] [Module R F]
    {π₁ : ContRepresentation R G E} {π₂ : ContRepresentation R G F}
    (hπ₁ : π₁.HasVanishingReducedCohomology) (e : E ≃L[R] F)
    (he : ∀ (g : G) (x : E), e (π₁ g x) = π₂ g (e x)) :
    π₂.HasVanishingReducedCohomology := by
  intro b₂ hb₂
  have hb₁ : π₁.IsOneCocycle (e.symm ∘ b₂) :=
    hb₂.comp_continuousLinearEquiv e.symm (symm_intertwining e he)
  have halm := (hπ₁ (e.symm ∘ b₂) hb₁).congr e he
  simpa only [Function.comp_def, ContinuousLinearEquiv.apply_symm_apply] using halm

/-- Intertwining continuous linear equivalences preserve vanishing reduced $1$-cohomology. -/
theorem hasVanishingReducedCohomology_congr {R G E F : Type*} [Ring R] [Monoid G]
    [SeminormedAddCommGroup E] [Module R E] [SeminormedAddCommGroup F] [Module R F]
    {π₁ : ContRepresentation R G E} {π₂ : ContRepresentation R G F} (e : E ≃L[R] F)
    (he : ∀ (g : G) (x : E), e (π₁ g x) = π₂ g (e x)) :
    π₁.HasVanishingReducedCohomology ↔ π₂.HasVanishingReducedCohomology :=
  ⟨fun h ↦ h.congr e he, fun h ↦ h.congr e.symm (symm_intertwining e he)⟩

/-- Restricting scalars of a continuous representation preserves vanishing reduced
$1$-cohomology. -/
theorem HasVanishingReducedCohomology.restrictScalars (R₀ : Type*) {R G E : Type*} [Ring R₀]
    [Ring R] [Monoid G] [SeminormedAddCommGroup E] [Module R₀ E] [Module R E]
    [LinearMap.CompatibleSMul E E R₀ R] {π : ContRepresentation R G E}
    (hπ : π.HasVanishingReducedCohomology) :
    (π.restrictScalars R₀).HasVanishingReducedCohomology := fun b hb ↦
  (hπ b ((isOneCocycle_restrictScalars_iff R₀ π b).mp hb)).restrictScalars R₀

/-- Vanishing reduced $1$-cohomology is invariant under scalar restriction. -/
theorem hasVanishingReducedCohomology_restrictScalars_iff (R₀ : Type*) {R G E : Type*} [Ring R₀]
    [Ring R] [Monoid G] [SeminormedAddCommGroup E] [Module R₀ E] [Module R E]
    [LinearMap.CompatibleSMul E E R₀ R] (π : ContRepresentation R G E) :
    (π.restrictScalars R₀).HasVanishingReducedCohomology ↔ π.HasVanishingReducedCohomology :=
  ⟨fun h b hb ↦ (isAlmostCoboundary_restrictScalars_iff R₀ π b).mp
    (h b ((isOneCocycle_restrictScalars_iff R₀ π b).mpr hb)),
    fun h ↦ h.restrictScalars R₀⟩

/-- Equivalence of `HasVanishingReducedCohomology` across a continuous representation equivalence
`e : π₁.Equiv π₂`. -/
theorem Equiv.hasVanishingReducedCohomology_iff {R G E F : Type*} [Ring R] [Monoid G]
    [SeminormedAddCommGroup E] [Module R E] [SeminormedAddCommGroup F] [Module R F]
    {π₁ : ContRepresentation R G E} {π₂ : ContRepresentation R G F} (e : π₁.Equiv π₂) :
    π₁.HasVanishingReducedCohomology ↔ π₂.HasVanishingReducedCohomology :=
  hasVanishingReducedCohomology_congr e.toContinuousLinearEquiv fun g x ↦ by
    simpa only [Equiv.toContinuousLinearEquiv_apply] using
      e.toContIntertwiningMap.isIntertwining g x

/-- Vanishing reduced $1$-cohomology holds if and only if the quotient space
`reducedOneCohomology π` is a subsingleton. -/
theorem hasVanishingReducedCohomology_iff_subsingleton_reducedOneCohomology {R G E : Type*}
    [Ring R] [Monoid G] [SeminormedAddCommGroup E] [Module R E] [ContinuousConstSMul R E]
    (π : ContRepresentation R G E) :
    π.HasVanishingReducedCohomology ↔ Subsingleton (reducedOneCohomology π) := by
  rw [Submodule.Quotient.subsingleton_iff, Submodule.eq_top_iff',
    hasVanishingReducedCohomology_iff]
  constructor
  · intro h b
    rw [Submodule.mem_comap, Submodule.coe_subtype]
    change (b : G → E) ∈ ((coboundarySubmodule π).topologicalClosure : Set (G → E))
    rw [Submodule.topologicalClosure_coe, ← isAlmostCoboundary_iff_mem_closure_coboundary]
    exact h b.1 (mem_oneCocycleSubmodule_iff.mp b.2)
  · intro h b hb
    rw [isAlmostCoboundary_iff_mem_closure_coboundary, ← Submodule.topologicalClosure_coe]
    exact h ⟨b, mem_oneCocycleSubmodule_iff.mpr hb⟩

/-- Every continuous representation of a finite group over a division ring of characteristic zero
has vanishing reduced $1$-cohomology. -/
theorem hasVanishingReducedCohomology_of_finite {𝕜 G E : Type*} [DivisionRing 𝕜] [CharZero 𝕜]
    [Group G] [Finite G] [SeminormedAddCommGroup E] [Module 𝕜 E]
    (π : ContRepresentation 𝕜 G E) : π.HasVanishingReducedCohomology := fun _ hb ↦
  (hb.isCoboundary_of_finite).isAlmostCoboundary

end ClosednessAndReducedQuotient

end AlmostCoboundariesAndReducedCohomology

/-! ### Vanishing Criterion for Sublinear Cocycles on Controlled Følner Sequences -/

section ControlledFoelnerVanishing

private lemma exists_norm_le_add_mul_cayleyWordLength {𝕜 G E : Type*} [RCLike 𝕜] [Group G]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {S : Set G} (hS : Group.IsFiniteSymmGenSet S)
    {π : ContRepresentation 𝕜 G E} {b : G → E} (hb : π.IsOneCocycle b)
    (hsub : Tendsto (fun g : G ↦ ‖b g‖ / (Group.cayleyWordLength S g : ℝ)) cofinite (𝓝 0))
    {η : ℝ} (hη : 0 < η) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x : G, ‖b x‖ ≤ B + η * (Group.cayleyWordLength S x : ℝ) := by
  classical
  have hev : ∀ᶠ g : G in cofinite, ‖b g‖ / (Group.cayleyWordLength S g : ℝ) < η :=
    hsub.eventually (gt_mem_nhds hη)
  rw [Filter.eventually_cofinite] at hev
  let T : Finset G := hev.toFinset
  refine ⟨∑ g ∈ T, ‖b g‖, Finset.sum_nonneg fun _ _ ↦ norm_nonneg _, fun x ↦ ?_⟩
  by_cases hxT : x ∈ T
  · have hle : ‖b x‖ ≤ ∑ g ∈ T, ‖b g‖ :=
      Finset.single_le_sum (f := fun g ↦ ‖b g‖) (fun _ _ ↦ norm_nonneg _) hxT
    exact hle.trans (le_add_of_nonneg_right (mul_nonneg hη.le (Nat.cast_nonneg _)))
  · by_cases hx1 : x = 1
    · subst hx1
      rw [hb.map_one, norm_zero, Group.cayleyWordLength_one, Nat.cast_zero, mul_zero, add_zero]
      exact Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    · have hlen_pos : (0 : ℝ) < (Group.cayleyWordLength S x : ℝ) := by
        exact_mod_cast Nat.pos_of_ne_zero fun h0 ↦
          hx1 ((hS.cayleyWordLength_eq_zero_iff x).mp h0)
      have hxnot : ¬ ¬ (‖b x‖ / (Group.cayleyWordLength S x : ℝ) < η) := by
        intro hnot
        exact hxT (hev.mem_toFinset.mpr hnot)
      have hdiv : ‖b x‖ / (Group.cayleyWordLength S x : ℝ) < η := not_not.mp hxnot
      have hmul : ‖b x‖ < η * (Group.cayleyWordLength S x : ℝ) := (div_lt_iff₀ hlen_pos).mp hdiv
      exact hmul.le.trans (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))

private lemma smul_cocycle_sub_coboundary_eq {𝕜 G E : Type*} [RCLike 𝕜] [Group G]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [DecidableEq G] {π : ContRepresentation 𝕜 G E}
    {b : G → E} (hb : π.IsOneCocycle b) (A : Finset G) (hA : A.Nonempty) (g : G) :
    let v : E := (A.card : 𝕜)⁻¹ • ∑ u ∈ A, b u
    (A.card : 𝕜) • (b g - (v - π g v)) =
      (∑ x ∈ (g • A) \ A, b x) - (∑ x ∈ A \ (g • A), b x) := by
  intro v
  have hcard_ne : (A.card : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr hA.card_pos.ne'
  have hv_sum : (A.card : 𝕜) • v = ∑ u ∈ A, b u := by
    dsimp [v]
    rw [smul_smul, mul_inv_cancel₀ hcard_ne, one_smul]
  have hπv_sum : (A.card : 𝕜) • (π g v) = ∑ u ∈ A, π g (b u) := by
    dsimp [v]
    rw [map_smul, smul_smul, mul_inv_cancel₀ hcard_ne, one_smul, map_sum]
  have hcard_bg : (A.card : 𝕜) • b g = ∑ _u ∈ A, b g := by
    rw [Nat.cast_smul_eq_nsmul, Finset.sum_const]
  have hsmul_sum : ∑ x ∈ g • A, b x = ∑ u ∈ A, b (g * u) := by
    rw [← Finset.image_smul]
    change ∑ x ∈ A.image (fun u ↦ g * u), b x = _
    exact Finset.sum_image fun _ _ _ _ h ↦ mul_left_cancel h
  have hleft : (A.card : 𝕜) • (b g - (v - π g v)) =
      (∑ x ∈ g • A, b x) - (∑ x ∈ A, b x) := by
    rw [smul_sub, smul_sub, hv_sum, hπv_sum, hcard_bg, hsmul_sum]
    have hadd : (∑ _u ∈ A, b g) + ∑ u ∈ A, π g (b u) = ∑ u ∈ A, b (g * u) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ ↦ (hb.map_mul g u).symm
    rw [← hadd]
    abel
  have hA1 : ∑ x ∈ g • A, b x =
      (∑ x ∈ (g • A) \ A, b x) + ∑ x ∈ (g • A) ∩ A, b x := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter (g • A) A), Finset.sdiff_union_inter]
  have hA2 : ∑ x ∈ A, b x =
      (∑ x ∈ A \ (g • A), b x) + ∑ x ∈ (g • A) ∩ A, b x := by
    rw [Finset.inter_comm (g • A) A,
      ← Finset.sum_union (Finset.disjoint_sdiff_inter A (g • A)), Finset.sdiff_union_inter]
  rw [hleft, hA1, hA2]
  abel

private lemma norm_sum_sdiff_sub_le_sum_symmDiff {α E : Type*} [DecidableEq α]
    [SeminormedAddCommGroup E] (s t : Finset α) (f : α → E) :
    ‖(∑ x ∈ s \ t, f x) - (∑ x ∈ t \ s, f x)‖ ≤ ∑ x ∈ s ∆ t, ‖f x‖ := by
  have hdisj : Disjoint (s \ t) (t \ s) :=
    Finset.disjoint_left.mpr fun _ hx₁ hx₂ ↦
      (Finset.mem_sdiff.mp hx₁).2 (Finset.mem_sdiff.mp hx₂).1
  rw [Finset.symmDiff_def, Finset.sum_union hdisj]
  exact (norm_sub_le _ _).trans (add_le_add (norm_sum_le _ _) (norm_sum_le _ _))

private lemma cayleyWordLength_le_of_mem_symmDiff_invLeftTranslate {G : Type*} [Group G]
    [DecidableEq G] {S : Set G} (hS : Group.IsFiniteSymmGenSet S) {h₀ : G} {F : Finset G}
    (hh₀ : h₀ ∈ F) {g x : G}
    (hx : x ∈ (g • Group.invLeftTranslate h₀ F) ∆ Group.invLeftTranslate h₀ F) :
    Group.cayleyWordLength S x ≤ Group.cayleyWordLength S g + Group.wordDiam S F := by
  rcases Finset.mem_symmDiff.mp hx with ⟨hxL, _⟩ | ⟨hxR, _⟩
  · rw [Finset.mem_smul_finset] at hxL
    obtain ⟨u, hu, rfl⟩ := hxL
    rw [smul_eq_mul]
    exact (hS.cayleyWordLength_mul_le g u).trans
      (Nat.add_le_add_left
        (Group.cayleyWordLength_le_wordDiam_of_mem_invLeftTranslate S hh₀ hu) _)
  · exact (Group.cayleyWordLength_le_wordDiam_of_mem_invLeftTranslate S hh₀ hxR).trans
      (Nat.le_add_left _ _)

/-- **Cornulier--Tessera vanishing criterion for sublinear $1$-cocycles**: if `S` is a finite
symmetric generating set of `G` with $1 \in S$, `F` is a controlled right $S$-Følner sequence, and
`b : G → E` is a $1$-cocycle for a continuous `𝕜`-linear representation `π` (`RCLike 𝕜`, normed
space `E`) having sublinear word-length growth along `Filter.cofinite`, then `b` is an almost
coboundary (`π.IsAlmostCoboundary b`). -/
theorem isAlmostCoboundary_of_controlledFoelner_of_sublinear {𝕜 G E : Type*} [RCLike 𝕜]
    [Group G] [NormedAddCommGroup E] [NormedSpace 𝕜 E] {S : Set G}
    (hS : Group.IsFiniteSymmGenSet S) {F : ℕ → Finset G}
    (hF : Group.IsControlledRightFoelnerSeq S F) (π : ContRepresentation 𝕜 G E) {b : G → E}
    (hb : π.IsOneCocycle b)
    (hsub : Tendsto (fun g : G ↦ ‖b g‖ / (Group.cayleyWordLength S g : ℝ)) cofinite (𝓝 0)) :
    π.IsAlmostCoboundary b := by
  classical
  intro K ε hε
  -- Step 1: Choose linear growth tolerance η and obtain the affine bound ‖b x‖ ≤ B + η ℓ_S(x).
  obtain ⟨C, hCpos, hCbd⟩ := (Group.isControlledRightFoelnerSeq_iff.mp hF).2
  let M : ℕ := K.sup (Group.cayleyWordLength S)
  let η : ℝ := ε / (4 * ((M : ℝ) + 1) * C)
  have hη : 0 < η := by positivity
  obtain ⟨B, hBnonneg, hB⟩ :=
    exists_norm_le_add_mul_cayleyWordLength hS hb hsub hη
  -- Step 2: Select a large Følner set F n and form its inverted left translate E_n.
  let A : ℝ := 2 * (M : ℝ) * (B + η * (M : ℝ))
  have hAtend : Tendsto (fun n : ℕ ↦
      A * (((Group.folnerRightBoundary S (F n)).ncard : ℝ) / (F n).card)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hF.isRightBoundaryFoelnerSeq.tendsto.const_mul A
  obtain ⟨n, hn⟩ := eventually_atTop.mp (hAtend.eventually (gt_mem_nhds (half_pos hε)))
  obtain ⟨h₀, hh₀⟩ := hF.nonempty n
  have hFn_ne : (F n).Nonempty := ⟨h₀, hh₀⟩
  let E_n : Finset G := Group.invLeftTranslate h₀ (F n)
  have hE_ne : E_n.Nonempty := Group.nonempty_invLeftTranslate h₀ hFn_ne
  have hE_card_eq : E_n.card = (F n).card := Group.card_invLeftTranslate h₀ (F n)
  have hE_card_pos : (0 : ℝ) < (E_n.card : ℝ) := by exact_mod_cast hE_ne.card_pos
  -- Step 3: Average b over E_n and bound the coboundary defect via (g • E_n) ∆ E_n.
  refine ⟨(E_n.card : 𝕜)⁻¹ • ∑ u ∈ E_n, b u, fun g hg ↦ ?_⟩
  set v : E := (E_n.card : 𝕜)⁻¹ • ∑ u ∈ E_n, b u
  have hdiff_id := smul_cocycle_sub_coboundary_eq hb E_n hE_ne g
  have hnorm_smul : (E_n.card : ℝ) * ‖b g - (v - π g v)‖ =
      ‖(E_n.card : 𝕜) • (b g - (v - π g v))‖ := by
    rw [norm_smul, RCLike.norm_natCast]
  let D_n : ℕ := Group.wordDiam S (F n)
  have hpt_le : ∀ x ∈ (g • E_n) ∆ E_n, ‖b x‖ ≤ B + η * ((M : ℝ) + (D_n : ℝ)) := by
    intro x hx
    have hlen : Group.cayleyWordLength S x ≤ M + D_n := by
      have h1 := cayleyWordLength_le_of_mem_symmDiff_invLeftTranslate hS hh₀ hx
      have hgM : Group.cayleyWordLength S g ≤ M := Finset.le_sup hg
      exact h1.trans (Nat.add_le_add_right hgM D_n)
    have hlen_r : (Group.cayleyWordLength S x : ℝ) ≤ (M : ℝ) + (D_n : ℝ) := by
      exact_mod_cast hlen
    exact (hB x).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hlen_r hη.le))
  have hsum_le : ∑ x ∈ (g • E_n) ∆ E_n, ‖b x‖ ≤
      (((g • E_n) ∆ E_n).card : ℝ) * (B + η * ((M : ℝ) + (D_n : ℝ))) := by
    simpa only [nsmul_eq_mul] using Finset.sum_le_card_nsmul _ _ _ hpt_le
  have hcard_symm : (((g • E_n) ∆ E_n).card : ℝ) ≤
      2 * (M : ℝ) * ((Group.folnerRightBoundary S (F n)).ncard : ℝ) := by
    have h1 : ((g • E_n) ∆ E_n).card ≤
        2 * Group.cayleyWordLength S g * (Group.folnerRightBoundary S (F n)).ncard :=
      Group.card_smul_symmDiff_invLeftTranslate_le hS h₀ (F n) g
    have hgM : Group.cayleyWordLength S g ≤ M := Finset.le_sup hg
    have h2 : ((g • E_n) ∆ E_n).card ≤
        2 * M * (Group.folnerRightBoundary S (F n)).ncard :=
      h1.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hgM))
    exact_mod_cast h2
  have hcoeff_nonneg : 0 ≤ B + η * ((M : ℝ) + (D_n : ℝ)) := by positivity
  have hcomb : (E_n.card : ℝ) * ‖b g - (v - π g v)‖ ≤
      2 * (M : ℝ) * ((Group.folnerRightBoundary S (F n)).ncard : ℝ) *
        (B + η * ((M : ℝ) + (D_n : ℝ))) := by
    calc (E_n.card : ℝ) * ‖b g - (v - π g v)‖
        = ‖(E_n.card : 𝕜) • (b g - (v - π g v))‖ := hnorm_smul
      _ = ‖(∑ x ∈ (g • E_n) \ E_n, b x) - (∑ x ∈ E_n \ (g • E_n), b x)‖ := by rw [hdiff_id]
      _ ≤ ∑ x ∈ (g • E_n) ∆ E_n, ‖b x‖ := norm_sum_sdiff_sub_le_sum_symmDiff (g • E_n) E_n b
      _ ≤ (((g • E_n) ∆ E_n).card : ℝ) * (B + η * ((M : ℝ) + (D_n : ℝ))) := hsum_le
      _ ≤ 2 * (M : ℝ) * ((Group.folnerRightBoundary S (F n)).ncard : ℝ) *
            (B + η * ((M : ℝ) + (D_n : ℝ))) :=
          mul_le_mul_of_nonneg_right hcard_symm hcoeff_nonneg
  -- Step 4: Combine the Følner boundary-ratio bound and controlled-diameter bound to get < ε.
  have hdiv : ‖b g - (v - π g v)‖ ≤
      A * (((Group.folnerRightBoundary S (F n)).ncard : ℝ) / (F n).card) +
        (2 * (M : ℝ) * η) *
          (((Group.folnerRightBoundary S (F n)).ncard : ℝ) * (D_n : ℝ) / (F n).card) := by
    have hdiv0 := (le_div_iff₀' hE_card_pos).mpr hcomb
    rw [hE_card_eq] at hdiv0
    refine hdiv0.trans_eq ?_
    dsimp [A]
    ring
  have hctrl_bd :
      ((Group.folnerRightBoundary S (F n)).ncard : ℝ) * (D_n : ℝ) / (F n).card ≤ C := by
    have hF_pos : (0 : ℝ) < ((F n).card : ℝ) := by exact_mod_cast hFn_ne.card_pos
    exact (div_le_iff₀ hF_pos).mpr (hCbd n).2
  have hsecond : (2 * (M : ℝ) * η) *
      (((Group.folnerRightBoundary S (F n)).ncard : ℝ) * (D_n : ℝ) / (F n).card) < ε / 2 := by
    have h1 : (2 * (M : ℝ) * η) *
        (((Group.folnerRightBoundary S (F n)).ncard : ℝ) * (D_n : ℝ) / (F n).card) ≤
        2 * (M : ℝ) * η * C :=
      mul_le_mul_of_nonneg_left hctrl_bd (by positivity)
    have h2 : 2 * (M : ℝ) * η * C < ε / 2 := by
      dsimp [η]
      have hMlt : (M : ℝ) < (M : ℝ) + 1 := lt_add_one _
      calc 2 * (M : ℝ) * (ε / (4 * ((M : ℝ) + 1) * C)) * C
          = ε / 2 * ((M : ℝ) / ((M : ℝ) + 1)) := by
            field_simp
            ring
        _ < ε / 2 * 1 := by
            gcongr
            exact (div_lt_one (by positivity)).mpr hMlt
        _ = ε / 2 := mul_one _
    exact h1.trans_lt h2
  have hfirst : A * (((Group.folnerRightBoundary S (F n)).ncard : ℝ) / (F n).card) < ε / 2 :=
    hn n le_rfl
  calc ‖b g - (v - π g v)‖
      ≤ A * (((Group.folnerRightBoundary S (F n)).ncard : ℝ) / (F n).card) +
          (2 * (M : ℝ) * η) *
            (((Group.folnerRightBoundary S (F n)).ncard : ℝ) * (D_n : ℝ) / (F n).card) := hdiv
    _ < ε / 2 + ε / 2 := add_lt_add hfirst hsecond
    _ = ε := add_halves ε

/-- Generator invariance of sublinear word-length growth along `Filter.cofinite`: if `S₁` and `S₂`
are finite symmetric generating sets of `G` containing `1`, and `‖b g‖ / ℓ_{S₁}(g) → 0` along
`cofinite`, then `‖b g‖ / ℓ_{S₂}(g) → 0` along `cofinite`. -/
theorem tendsto_norm_div_cayleyWordLength_of_isFiniteSymmGenSet {G E : Type*} [Group G]
    [SeminormedAddCommGroup E] {S₁ S₂ : Set G} (hS₁ : Group.IsFiniteSymmGenSet S₁)
    (hS₂ : Group.IsFiniteSymmGenSet S₂) (b : G → E)
    (hsub : Tendsto (fun g : G ↦ ‖b g‖ / (Group.cayleyWordLength S₁ g : ℝ)) cofinite (𝓝 0)) :
    Tendsto (fun g : G ↦ ‖b g‖ / (Group.cayleyWordLength S₂ g : ℝ)) cofinite (𝓝 0) := by
  obtain ⟨L, _, hball⟩ := Group.exists_cayleyBall_subset_mul_of_isFiniteSymmGenSet hS₁ hS₂
  have hlen_le : ∀ g : G, Group.cayleyWordLength S₁ g ≤ L * Group.cayleyWordLength S₂ g :=
    fun g ↦ Group.cayleyWordLength_le_of_mem
      ((hball (Group.cayleyWordLength S₂ g)).2 (hS₂.mem_cayleyBall_cayleyWordLength g))
  have hlim_mul :
      Tendsto (fun g : G ↦ (L : ℝ) * (‖b g‖ / (Group.cayleyWordLength S₁ g : ℝ)))
        cofinite (𝓝 0) := by
    simpa only [mul_zero] using hsub.const_mul (L : ℝ)
  have hnonneg : ∀ g : G, 0 ≤ ‖b g‖ / (Group.cayleyWordLength S₂ g : ℝ) := fun g ↦
    div_nonneg (norm_nonneg _) (Nat.cast_nonneg _)
  have hev_ne : ∀ᶠ g : G in cofinite, g ≠ 1 :=
    Filter.eventually_cofinite.mpr ((Set.finite_singleton (1 : G)).subset fun _ hg ↦
      Set.mem_singleton_iff.mpr (not_not.mp hg))
  have hle_ev : ∀ᶠ g : G in cofinite,
      ‖b g‖ / (Group.cayleyWordLength S₂ g : ℝ) ≤
        (L : ℝ) * (‖b g‖ / (Group.cayleyWordLength S₁ g : ℝ)) := by
    filter_upwards [hev_ne] with g hg
    have h1_pos : (0 : ℝ) < (Group.cayleyWordLength S₁ g : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero fun h0 ↦ hg ((hS₁.cayleyWordLength_eq_zero_iff g).mp h0)
    have h2_pos : (0 : ℝ) < (Group.cayleyWordLength S₂ g : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero fun h0 ↦ hg ((hS₂.cayleyWordLength_eq_zero_iff g).mp h0)
    have hcast :
        (Group.cayleyWordLength S₁ g : ℝ) ≤ (L : ℝ) * (Group.cayleyWordLength S₂ g : ℝ) := by
      exact_mod_cast hlen_le g
    rw [← mul_div_assoc, div_le_div_iff₀ h2_pos h1_pos]
    calc ‖b g‖ * (Group.cayleyWordLength S₁ g : ℝ)
        ≤ ‖b g‖ * ((L : ℝ) * (Group.cayleyWordLength S₂ g : ℝ)) :=
          mul_le_mul_of_nonneg_left hcast (norm_nonneg _)
      _ = (L : ℝ) * ‖b g‖ * (Group.cayleyWordLength S₂ g : ℝ) := by ring
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_mul
    (Eventually.of_forall hnonneg) hle_ev

/-- **Cornulier--Tessera vanishing for groups admitting a controlled Følner sequence**: if `G`
admits a controlled Følner sequence (`Group.HasControlledFoelnerSeq G`), then every $1$-cocycle
`b : G → E` having sublinear growth with respect to any finite symmetric generating set `S` is an
almost coboundary. -/
theorem isAlmostCoboundary_of_hasControlledFoelnerSeq_of_sublinear {𝕜 G E : Type*} [RCLike 𝕜]
    [Group G] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (hctrl : Group.HasControlledFoelnerSeq G) {S : Set G} (hS : Group.IsFiniteSymmGenSet S)
    (π : ContRepresentation 𝕜 G E) {b : G → E} (hb : π.IsOneCocycle b)
    (hsub : Tendsto (fun g : G ↦ ‖b g‖ / (Group.cayleyWordLength S g : ℝ)) cofinite (𝓝 0)) :
    π.IsAlmostCoboundary b := by
  obtain ⟨S', hS', F, hF⟩ := Group.hasControlledFoelnerSeq_iff.mp hctrl
  exact isAlmostCoboundary_of_controlledFoelner_of_sublinear hS' hF π hb
    (tendsto_norm_div_cayleyWordLength_of_isFiniteSymmGenSet hS hS' b hsub)

/-- Generator invariance of sublinear word-length growth along `Filter.cofinite` for arbitrary
finite symmetric generating sets `S₁` and `S₂` (without requiring `1 ∈ S₁` or `1 ∈ S₂`). -/
theorem tendsto_norm_div_cayleyWordLength_of_isSymmetricGeneratingSet {G E : Type*} [Group G]
    [SeminormedAddCommGroup E] {S₁ S₂ : Set G} (hS₁fin : S₁.Finite)
    (hS₁ : Group.IsSymmetricGeneratingSet S₁) (hS₂fin : S₂.Finite)
    (hS₂ : Group.IsSymmetricGeneratingSet S₂) (b : G → E)
    (hsub : Tendsto (fun g : G ↦ ‖b g‖ / (Group.cayleyWordLength S₁ g : ℝ)) cofinite (𝓝 0)) :
    Tendsto (fun g : G ↦ ‖b g‖ / (Group.cayleyWordLength S₂ g : ℝ)) cofinite (𝓝 0) := by
  simp only [← Group.cayleyWordLength_insert_one S₂]
  refine tendsto_norm_div_cayleyWordLength_of_isFiniteSymmGenSet
    (Group.isFiniteSymmGenSet_insert_one hS₁fin hS₁)
    (Group.isFiniteSymmGenSet_insert_one hS₂fin hS₂) b ?_
  simpa only [Group.cayleyWordLength_insert_one] using hsub

/-- **Cornulier--Tessera vanishing criterion for sublinear $1$-cocycles** (without requiring
`1 ∈ S`): if `S` is a finite symmetric generating set of `G`, `F` is a controlled right
`S`-Følner sequence, and `b : G → E` is a sublinear $1$-cocycle for `π`, then `b` is an almost
coboundary. -/
theorem isAlmostCoboundary_of_controlledFoelner_of_sublinear_of_symmGen {𝕜 G E : Type*} [RCLike 𝕜]
    [Group G] [NormedAddCommGroup E] [NormedSpace 𝕜 E] {S : Set G} (hSfin : S.Finite)
    (hS : Group.IsSymmetricGeneratingSet S) {F : ℕ → Finset G}
    (hF : Group.IsControlledRightFoelnerSeq S F) (π : ContRepresentation 𝕜 G E) {b : G → E}
    (hb : π.IsOneCocycle b)
    (hsub : Tendsto (fun g : G ↦ ‖b g‖ / (Group.cayleyWordLength S g : ℝ)) cofinite (𝓝 0)) :
    π.IsAlmostCoboundary b :=
  isAlmostCoboundary_of_controlledFoelner_of_sublinear
    (Group.isFiniteSymmGenSet_insert_one hSfin hS)
    ((Group.isControlledRightFoelnerSeq_insert_one S F).mpr hF) π hb
    (by simpa only [Group.cayleyWordLength_insert_one] using hsub)

/-- **Cornulier--Tessera vanishing for groups admitting a controlled Følner sequence** (without
requiring `1 ∈ S`): if `G` admits a controlled Følner sequence, then every $1$-cocycle `b : G → E`
with sublinear growth relative to any finite symmetric generating set `S` is an almost
coboundary. -/
theorem isAlmostCoboundary_of_hasControlledFoelnerSeq_of_sublinear_of_symmGen {𝕜 G E : Type*}
    [RCLike 𝕜] [Group G] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (hctrl : Group.HasControlledFoelnerSeq G) {S : Set G} (hSfin : S.Finite)
    (hS : Group.IsSymmetricGeneratingSet S) (π : ContRepresentation 𝕜 G E) {b : G → E}
    (hb : π.IsOneCocycle b)
    (hsub : Tendsto (fun g : G ↦ ‖b g‖ / (Group.cayleyWordLength S g : ℝ)) cofinite (𝓝 0)) :
    π.IsAlmostCoboundary b := by
  obtain ⟨S', hS', F, hF⟩ := Group.hasControlledFoelnerSeq_iff.mp hctrl
  exact isAlmostCoboundary_of_controlledFoelner_of_sublinear hS' hF π hb
    (tendsto_norm_div_cayleyWordLength_of_isSymmetricGeneratingSet hSfin hS hS'.finite
      ⟨hS'.inv_eq_self, hS'.closure_eq_top⟩ b hsub)

end ControlledFoelnerVanishing

/-! ### Positive and Negative Witnesses -/

section Witnesses

/-- Positive witness: every continuous real representation of the finite group
`Multiplicative (ZMod 2)` on `ℝ` has vanishing reduced $1$-cohomology (in fact, every $1$-cocycle
is an exact coboundary). -/
theorem hasVanishingReducedCohomology_zmodTwo
    (π : ContRepresentation ℝ (Multiplicative (ZMod 2)) ℝ) :
    π.HasVanishingReducedCohomology :=
  hasVanishingReducedCohomology_of_finite π

/-- Negative witness cocycle: the additive homomorphism `ofAdd n ↦ (n : ℝ)` from
`Multiplicative ℤ` to `ℝ`. -/
def intToRealCocycle (g : Multiplicative ℤ) : ℝ :=
  ((Multiplicative.toAdd g : ℤ) : ℝ)

/-- Definitional unfolding of `ContRepresentation.intToRealCocycle`. -/
theorem intToRealCocycle_def (g : Multiplicative ℤ) :
    intToRealCocycle g = ((Multiplicative.toAdd g : ℤ) : ℝ) := by
  rfl

/-- Evaluation of `ContRepresentation.intToRealCocycle` on `Multiplicative.ofAdd n`. -/
@[simp]
theorem intToRealCocycle_apply (n : ℤ) :
    intToRealCocycle (Multiplicative.ofAdd n) = (n : ℝ) := by
  simp only [intToRealCocycle_def, toAdd_ofAdd]

/-- `ContRepresentation.intToRealCocycle` is a $1$-cocycle for the trivial representation of
`Multiplicative ℤ` on `ℝ`. -/
theorem isOneCocycle_intToRealCocycle :
    (ContRepresentation.trivial ℝ (Multiplicative ℤ) ℝ).IsOneCocycle intToRealCocycle := by
  intro g h
  simp only [intToRealCocycle_def, toAdd_mul, Int.cast_add, trivial_apply]

/-- For the trivial representation `ContRepresentation.trivial R G E`, no map `b : G → E`
attaining a positive-norm value is an almost coboundary. -/
theorem not_isAlmostCoboundary_trivial_of_norm_pos {R G E : Type*} [Ring R] [Monoid G]
    [SeminormedAddCommGroup E] [Module R E] {b : G → E} {g₀ : G} (hg₀ : 0 < ‖b g₀‖) :
    ¬ (ContRepresentation.trivial R G E).IsAlmostCoboundary b := by
  intro halm
  obtain ⟨v, hv⟩ := halm {g₀} ‖b g₀‖ hg₀
  have hlt := hv g₀ (Finset.mem_singleton_self g₀)
  simp only [trivial_apply, sub_self, sub_zero] at hlt
  exact hlt.false

/-- `ContRepresentation.intToRealCocycle` is not an almost coboundary for the trivial
representation of `Multiplicative ℤ` on `ℝ`. -/
theorem not_isAlmostCoboundary_intToRealCocycle :
    ¬ (ContRepresentation.trivial ℝ (Multiplicative ℤ) ℝ).IsAlmostCoboundary
      intToRealCocycle := by
  refine not_isAlmostCoboundary_trivial_of_norm_pos (g₀ := Multiplicative.ofAdd 1) ?_
  simp only [intToRealCocycle_apply, Int.cast_one, norm_one, zero_lt_one]

/-- Negative witness: the trivial representation of `Multiplicative ℤ` on `ℝ` does not have
vanishing reduced $1$-cohomology, demonstrating that sublinear cocycle growth is essential even on
groups admitting controlled Følner sequences. -/
theorem not_hasVanishingReducedCohomology_trivial_int :
    ¬ (ContRepresentation.trivial ℝ (Multiplicative ℤ) ℝ).HasVanishingReducedCohomology :=
  fun h ↦ not_isAlmostCoboundary_intToRealCocycle
    (h intToRealCocycle isOneCocycle_intToRealCocycle)

end Witnesses

end ContRepresentation
