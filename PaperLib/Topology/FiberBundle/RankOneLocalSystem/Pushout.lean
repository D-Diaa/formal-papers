/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Topology.FiberBundle.RankOneLocalSystem.Positive
public import PaperLib.Topology.FiberBundle.RankOneLocalSystem.Torsor

/-!
# Norm-Power Push-Outs and Section Conjugation Equivalences

Building on `PaperLib.RankOneLocalSystem.RankOneCocycle`,
`PaperLib.RankOneLocalSystem.RankOneCocycleIso`, `PaperLib.RankOneLocalSystem.TorsorSection`,
`PaperLib.RankOneLocalSystem.IsPositiveCocycle`, and the multiplicative norm-power characters
`NormedDivisionRing.chiKappa` and `NormedDivisionRing.chiRealUnits`, this module formalizes
open-cover complex and real norm-power push-outs $|\mathcal{L}|^\kappa$ and
$|\mathcal{L}|^s_{\mathbb{R}}$ of rank-one transition cocycles, cocycle isomorphisms, and torsor
sections over an arbitrary normed division ring $K$ relative to an open cover
$U : I \to \mathrm{Opens}(X)$, their compatibility with complex norm reduction
$|\cdot|_{\mathbb{R}}$ and pointwise norm `absSection`, pointwise complex conjugation
`conjSection` and its induced $\mathbb{R}$-linear and $\mathbb{C}$-antilinear equivalences on
locally constant and compactly supported locally constant section submodules, and separating
realizations on $\mathbb{Z} \times [0, 1]$, all under `namespace PaperLib.RankOneLocalSystem`.

All results are proved under standard Lean axioms.

## Main definitions

* `PaperLib.RankOneLocalSystem.RankOneCocycle.pushoutKappa`,
  `PaperLib.RankOneLocalSystem.RankOneCocycle.pushoutReal`: complex and real norm-power push-out
  cocycles $|\mathcal{L}|^\kappa$ and $|\mathcal{L}|^s_{\mathbb{R}}$ over a normed division ring
  $K$ relative to an open cover $U : I \to \mathrm{Opens}(X)$.
* `PaperLib.RankOneLocalSystem.RankOneCocycleIso.pushoutKappa`,
  `PaperLib.RankOneLocalSystem.RankOneCocycleIso.pushoutReal`: complex and real norm-power
  push-outs $|\alpha|^\kappa$ and $|\alpha|^s$ of cocycle isomorphisms.
* `PaperLib.RankOneLocalSystem.TorsorSection.pushoutKappa`,
  `PaperLib.RankOneLocalSystem.TorsorSection.pushoutReal`: induced complex and real norm-power
  global section families $|s|^\kappa$ and $|s|^r$ associated to a torsor section $s$.
* `PaperLib.RankOneLocalSystem.conjSection`,
  `PaperLib.RankOneLocalSystem.conjSectionRealLinearEquiv`,
  `PaperLib.RankOneLocalSystem.conjSectionSemilinearEquiv`,
  `PaperLib.RankOneLocalSystem.conjCompactlySupportedSectionSemilinearEquiv`: pointwise complex
  conjugation on chart-domain families and induced $\mathbb{R}$-linear and $\mathbb{C}$-antilinear
  equivalences between locally constant and compactly supported locally constant section submodules
  at $\kappa$ and $\bar{\kappa}$.

## Main results

* `PaperLib.RankOneLocalSystem.RankOneCocycle.pushoutKappa_add_exp`,
  `PaperLib.RankOneLocalSystem.RankOneCocycle.pushoutKappa_neg_exp`,
  `PaperLib.RankOneLocalSystem.RankOneCocycle.pushoutReal_add_exp`,
  `PaperLib.RankOneLocalSystem.RankOneCocycle.pushoutReal_neg_exp`: exponential additivity and
  duality of complex and real norm-power push-outs.
* `PaperLib.RankOneLocalSystem.RankOneCocycle.absReal_pushoutKappa_eq_pushoutReal`,
  `PaperLib.RankOneLocalSystem.RankOneCocycle.absReal_tensor_pushoutKappa_eq`,
  `PaperLib.RankOneLocalSystem.TorsorSection.absSection_pushoutKappa`,
  `PaperLib.RankOneLocalSystem.absSection_mul_pushoutKappa_eq`: norm-reduction identities
  $\bigl||\mathcal{L}|^\kappa\bigr|_{\mathbb{R}} = |\mathcal{L}|^{\mathrm{Re}(\kappa)}_{\mathbb{R}}$
  and $\bigl||s|^\kappa\bigr| = |s|^{\mathrm{Re}(\kappa)}$, together with their tensor/product
  corollaries.
* `PaperLib.RankOneLocalSystem.IsSection.conjSection_pushoutKappa`,
  `PaperLib.RankOneLocalSystem.IsLocallyConstantSection.conjSection_pushoutKappa`,
  `PaperLib.RankOneLocalSystem.IsCompactlySupportedLocallyConstantSection.conjSection_pushoutKappa`:
  compatibility of pointwise complex conjugation with global, locally constant, and compactly
  supported locally constant sections of $|\mathcal{L}|^\kappa$.
* `PaperLib.RankOneLocalSystem.pushoutReal_intUnitIntervalTorsor_transition_ne_one`,
  `PaperLib.RankOneLocalSystem.pushoutKappa_intUnitIntervalTorsor_transition_ne_one`: nontrivial
  separating realizations of real and complex norm-power push-outs on $\mathbb{Z} \times [0, 1]$.

## References

* D. Husemoller, *Fibre Bundles* (1994), Springer-Verlag, New York, Chapter 5,
  doi:10.1007/978-1-4757-2261-1, ISBN 0-387-94087-1, MR1249482.
* [M. Kashiwara and P. Schapira, *Categories and Sheaves*][Kashiwara2006] (2006), Springer Berlin
  Heidelberg, Chapter II, doi:10.1007/3-540-27950-4.

## Tags

fiber bundle, local system, rank-one cocycle, norm-power push-out, torsor section, conjugation
-/

public section

namespace PaperLib.RankOneLocalSystem

open NormedDivisionRing

section NormPowerPushout

variable {I X Y K : Type*}

namespace RankOneCocycle

/-- Let $K$ be a normed division ring, $X$ a topological space, $U : I \to \mathrm{Opens}(X)$ an
open cover, and $\kappa \in \mathbb{C}$. `PaperLib.RankOneLocalSystem.RankOneCocycle.pushoutKappa`
is the complex norm-power push-out $|\mathcal{L}|^\kappa$ of a rank-one transition cocycle
$\mathcal{L}$ over $K$ along $\chi_\kappa$. -/
@[expose] noncomputable def pushoutKappa [TopologicalSpace X] [NormedDivisionRing K]
    {U : I → TopologicalSpace.Opens X} (κ : ℂ) (L : RankOneCocycle U K) :
    RankOneCocycle U ℂ :=
  L.mapUnits (chiKappa K κ)

/-- Definitional unfolding of `pushoutKappa` as the unit push-out along `chiKappa`. -/
lemma pushoutKappa_def [TopologicalSpace X] [NormedDivisionRing K]
    {U : I → TopologicalSpace.Opens X} (κ : ℂ) (L : RankOneCocycle U K) :
    pushoutKappa κ L = L.mapUnits (chiKappa K κ) := by rfl

/-- The chart transition of `pushoutKappa` at $(i, j, x)$ on $U_i \cap U_j$ applies `chiKappa` to
$g_{ij}(x)$. -/
@[simp, grind =] lemma pushoutKappa_transition [TopologicalSpace X] [NormedDivisionRing K]
    {U : I → TopologicalSpace.Opens X} (κ : ℂ) (L : RankOneCocycle U K) (i j : I)
    (x : ↥(U i ⊓ U j)) :
    (pushoutKappa κ L).transition i j x = chiKappa K κ (L.transition i j x) := by
  rw [pushoutKappa_def, mapUnits_transition]

/-- Pushing out the trivial cocycle $\underline{K}$ along $\chi_\kappa$ yields
$\underline{\mathbb{C}}$. -/
@[simp, grind =] lemma pushoutKappa_trivial [TopologicalSpace X] [NormedDivisionRing K]
    (U : I → TopologicalSpace.Opens X) (hU : ⨆ i, U i = ⊤) (κ : ℂ) :
    pushoutKappa κ (trivial U K hU) = trivial U ℂ hU :=
  mapUnits_trivial hU (chiKappa K κ)

/-- At exponent $0 \in \mathbb{C}$, the complex norm-power push-out $|\mathcal{L}|^0$ equals
$\underline{\mathbb{C}}$. -/
@[simp, grind =] lemma pushoutKappa_zero [TopologicalSpace X] [NormedDivisionRing K]
    {U : I → TopologicalSpace.Opens X} (L : RankOneCocycle U K) :
    pushoutKappa 0 L = trivial U ℂ L.cover := by
  ext i j x
  simp only [pushoutKappa_transition, chiKappa_zero, MonoidHom.one_apply, trivial_transition]

/-- Base pullback along $f : C(X, Y)$ commutes with `pushoutKappa`. -/
lemma pushoutKappa_pullback [TopologicalSpace X] [TopologicalSpace Y] [NormedDivisionRing K]
    {V : I → TopologicalSpace.Opens Y} (f : C(X, Y)) (κ : ℂ) (L : RankOneCocycle V K) :
    (pushoutKappa κ L).pullback f = pushoutKappa κ (L.pullback f) :=
  pullback_mapUnits f (chiKappa K κ) L

/-- Exponential additivity $|\mathcal{L}|^{\kappa_1 + \kappa_2} =
|\mathcal{L}|^{\kappa_1} \otimes_{\mathbb{C}} |\mathcal{L}|^{\kappa_2}$ of complex norm-power
push-outs over a normed division ring $K$. -/
lemma pushoutKappa_add_exp [TopologicalSpace X] [NormedDivisionRing K]
    {U : I → TopologicalSpace.Opens X} (κ₁ κ₂ : ℂ) (L : RankOneCocycle U K) :
    pushoutKappa (κ₁ + κ₂) L = (pushoutKappa κ₁ L).tensor (pushoutKappa κ₂ L) :=
  ext fun i j x ↦ by
    simpa only [pushoutKappa_transition, tensor_transition] using
      chiKappa_add_exp κ₁ κ₂ (L.transition i j x)

/-- Negating the complex exponent dualizes the push-out cocycle:
$|\mathcal{L}|^{-\kappa} = (|\mathcal{L}|^\kappa)^{-1}$. -/
@[simp, grind =] lemma pushoutKappa_neg_exp [TopologicalSpace X] [NormedDivisionRing K]
    {U : I → TopologicalSpace.Opens X} (κ : ℂ) (L : RankOneCocycle U K) :
    pushoutKappa (-κ) L = (pushoutKappa κ L).inv :=
  ext fun i j x ↦ by
    simpa only [pushoutKappa_transition, inv_transition] using
      chiKappa_neg_exp κ (L.transition i j x)

/-- Pushing a locally constant $K^\times$-cocycle forward along $\chi_\kappa$ yields a locally
constant complex cocycle. -/
instance instIsLocallyConstantCocyclePushoutKappa [TopologicalSpace X] [NormedDivisionRing K]
    {U : I → TopologicalSpace.Opens X} (κ : ℂ) (L : RankOneCocycle U K)
    [hL : IsLocallyConstantCocycle L] :
    IsLocallyConstantCocycle (pushoutKappa κ L) :=
  hL.mapUnits (chiKappa K κ)

/-- Let $K$ be a normed division ring, $X$ a topological space, $U : I \to \mathrm{Opens}(X)$ an
open cover, and $s \in \mathbb{R}$. `PaperLib.RankOneLocalSystem.RankOneCocycle.pushoutReal` is
the real norm-power push-out $|\mathcal{L}|^s_{\mathbb{R}}$ of a rank-one transition cocycle
$\mathcal{L}$ over $K$ along $\chi_s$. -/
@[expose] noncomputable def pushoutReal [TopologicalSpace X] [NormedDivisionRing K]
    {U : I → TopologicalSpace.Opens X} (s : ℝ) (L : RankOneCocycle U K) :
    RankOneCocycle U ℝ :=
  L.mapUnits (chiRealUnits K s)

/-- Definitional unfolding of `pushoutReal` as the unit push-out along `chiRealUnits`. -/
lemma pushoutReal_def [TopologicalSpace X] [NormedDivisionRing K]
    {U : I → TopologicalSpace.Opens X} (s : ℝ) (L : RankOneCocycle U K) :
    pushoutReal s L = L.mapUnits (chiRealUnits K s) := by rfl

/-- The chart transition of `pushoutReal` at $(i, j, x)$ on $U_i \cap U_j$ applies `chiRealUnits`
to $g_{ij}(x)$. -/
@[simp, grind =] lemma pushoutReal_transition [TopologicalSpace X] [NormedDivisionRing K]
    {U : I → TopologicalSpace.Opens X} (s : ℝ) (L : RankOneCocycle U K) (i j : I)
    (x : ↥(U i ⊓ U j)) :
    (pushoutReal s L).transition i j x = chiRealUnits K s (L.transition i j x) := by
  rw [pushoutReal_def, mapUnits_transition]

/-- Pushing out the trivial cocycle $\underline{K}$ along $\chi_s$ yields
$\underline{\mathbb{R}}$. -/
@[simp, grind =] lemma pushoutReal_trivial [TopologicalSpace X] [NormedDivisionRing K]
    (U : I → TopologicalSpace.Opens X) (hU : ⨆ i, U i = ⊤) (s : ℝ) :
    pushoutReal s (trivial U K hU) = trivial U ℝ hU :=
  mapUnits_trivial hU (chiRealUnits K s)

/-- At exponent $0 \in \mathbb{R}$, the real norm-power push-out $|\mathcal{L}|^0_{\mathbb{R}}$
equals $\underline{\mathbb{R}}$. -/
@[simp, grind =] lemma pushoutReal_zero [TopologicalSpace X] [NormedDivisionRing K]
    {U : I → TopologicalSpace.Opens X} (L : RankOneCocycle U K) :
    pushoutReal 0 L = trivial U ℝ L.cover := by
  ext i j x
  simp only [pushoutReal_transition, chiRealUnits_zero, MonoidHom.one_apply, trivial_transition]

/-- Base pullback along $f : C(X, Y)$ commutes with `pushoutReal`. -/
lemma pushoutReal_pullback [TopologicalSpace X] [TopologicalSpace Y] [NormedDivisionRing K]
    {V : I → TopologicalSpace.Opens Y} (f : C(X, Y)) (s : ℝ) (L : RankOneCocycle V K) :
    (pushoutReal s L).pullback f = pushoutReal s (L.pullback f) :=
  pullback_mapUnits f (chiRealUnits K s) L

/-- Exponential additivity $|\mathcal{L}|^{s_1 + s_2}_{\mathbb{R}} =
|\mathcal{L}|^{s_1}_{\mathbb{R}} \otimes_{\mathbb{R}} |\mathcal{L}|^{s_2}_{\mathbb{R}}$ of real
norm-power push-outs over a normed division ring $K$. -/
lemma pushoutReal_add_exp [TopologicalSpace X] [NormedDivisionRing K]
    {U : I → TopologicalSpace.Opens X} (s₁ s₂ : ℝ) (L : RankOneCocycle U K) :
    pushoutReal (s₁ + s₂) L = (pushoutReal s₁ L).tensor (pushoutReal s₂ L) :=
  ext fun i j x ↦ by
    simpa only [pushoutReal_transition, tensor_transition] using
      chiRealUnits_add_exp s₁ s₂ (L.transition i j x)

/-- Negating the real exponent dualizes the push-out cocycle:
$|\mathcal{L}|^{-s}_{\mathbb{R}} = (|\mathcal{L}|^s_{\mathbb{R}})^{-1}$. -/
@[simp, grind =] lemma pushoutReal_neg_exp [TopologicalSpace X] [NormedDivisionRing K]
    {U : I → TopologicalSpace.Opens X} (s : ℝ) (L : RankOneCocycle U K) :
    pushoutReal (-s) L = (pushoutReal s L).inv :=
  ext fun i j x ↦ by
    simpa only [pushoutReal_transition, inv_transition] using
      chiRealUnits_neg_exp s (L.transition i j x)

/-- Pushing a locally constant $K^\times$-cocycle forward along $\chi_s$ yields a positive real
rank-one cocycle. -/
instance instIsPositiveCocyclePushoutReal [TopologicalSpace X] [NormedDivisionRing K]
    {U : I → TopologicalSpace.Opens X} (s : ℝ) (L : RankOneCocycle U K)
    [hL : IsLocallyConstantCocycle L] :
    IsPositiveCocycle (pushoutReal s L) where
  toIsLocallyConstantCocycle := hL.mapUnits (chiRealUnits K s)
  transition_pos i j x := by
    rw [pushoutReal_transition]
    exact chiRealUnits_pos s (L.transition i j x)

/-- Let $K$ be a normed division ring, $\mathcal{L}$ a rank-one transition cocycle over $K$, and
$\kappa \in \mathbb{C}$. The norm real push-out $\bigl||\mathcal{L}|^\kappa\bigr|_{\mathbb{R}}$
equals the real norm-power push-out $|\mathcal{L}|^{\mathrm{Re}(\kappa)}_{\mathbb{R}}$. -/
@[simp, grind =] lemma absReal_pushoutKappa_eq_pushoutReal [TopologicalSpace X]
    [NormedDivisionRing K] {U : I → TopologicalSpace.Opens X} (κ : ℂ) (L : RankOneCocycle U K) :
    (pushoutKappa κ L).absReal = pushoutReal κ.re L := by
  ext i j x
  simp only [coe_absReal_transition, pushoutKappa_transition, norm_coe_chiKappa_apply,
    pushoutReal_transition, coe_chiRealUnits_apply]

/-- Let $K$ be a normed division ring, $\mathcal{L}_1, \mathcal{L}_2$ be rank-one transition
cocycles over $K$, and $\kappa_1, \kappa_2 \in \mathbb{C}$. The norm real push-out of
$|\mathcal{L}_1|^{\kappa_1} \otimes_{\mathbb{C}} |\mathcal{L}_2|^{\kappa_2}$ equals
$|\mathcal{L}_1|^{\mathrm{Re}(\kappa_1)}_{\mathbb{R}} \otimes_{\mathbb{R}}
|\mathcal{L}_2|^{\mathrm{Re}(\kappa_2)}_{\mathbb{R}}$. -/
lemma absReal_tensor_pushoutKappa_eq [TopologicalSpace X] [NormedDivisionRing K]
    {U : I → TopologicalSpace.Opens X} (κ₁ κ₂ : ℂ) (L₁ L₂ : RankOneCocycle U K) :
    ((pushoutKappa κ₁ L₁).tensor (pushoutKappa κ₂ L₂)).absReal =
      (pushoutReal κ₁.re L₁).tensor (pushoutReal κ₂.re L₂) := by
  rw [absReal_tensor, absReal_pushoutKappa_eq_pushoutReal, absReal_pushoutKappa_eq_pushoutReal]

end RankOneCocycle

/-- Let $K$ be a normed division ring and $X$ a topological space. For any $\kappa \in \mathbb{C}$
and locally constant $K^\times$-cocycle $\mathcal{L}$ on $X$ relative to $U$, the complex
norm-power push-out $|\mathcal{L}|^\kappa$ satisfies `IsLocallyConstantCocycle`. -/
lemma IsLocallyConstantCocycle.pushoutKappa [TopologicalSpace X] [NormedDivisionRing K]
    {U : I → TopologicalSpace.Opens X} (κ : ℂ) {L : RankOneCocycle U K}
    (hL : IsLocallyConstantCocycle L) :
    IsLocallyConstantCocycle (RankOneCocycle.pushoutKappa κ L) :=
  hL.mapUnits (chiKappa K κ)

/-- Let $K$ be a normed division ring and $X$ a topological space. For any $s \in \mathbb{R}$ and
locally constant $K^\times$-cocycle $\mathcal{L}$ on $X$ relative to $U$, the real norm-power
push-out $|\mathcal{L}|^s_{\mathbb{R}}$ satisfies `IsPositiveCocycle`. -/
lemma IsPositiveCocycle.pushoutReal [TopologicalSpace X] [NormedDivisionRing K]
    {U : I → TopologicalSpace.Opens X} (s : ℝ) {L : RankOneCocycle U K}
    (hL : IsLocallyConstantCocycle L) :
    IsPositiveCocycle (RankOneCocycle.pushoutReal s L) :=
  @RankOneCocycle.instIsPositiveCocyclePushoutReal _ _ _ _ _ _ s L hL

namespace RankOneCocycleIso

/-- Let $K$ be a normed division ring and $\kappa \in \mathbb{C}$.
`PaperLib.RankOneLocalSystem.RankOneCocycleIso.pushoutKappa` pushes a $K^\times$-cocycle
isomorphism $\alpha : \mathcal{L}_1 \to \mathcal{L}_2$ forward along $\chi_\kappa$ to
$|\alpha|^\kappa : |\mathcal{L}_1|^\kappa \to |\mathcal{L}_2|^\kappa$. -/
noncomputable def pushoutKappa [TopologicalSpace X] [NormedDivisionRing K]
    {U : I → TopologicalSpace.Opens X} {L₁ L₂ : RankOneCocycle U K} (κ : ℂ)
    (α : RankOneCocycleIso L₁ L₂) :
    RankOneCocycleIso (RankOneCocycle.pushoutKappa κ L₁) (RankOneCocycle.pushoutKappa κ L₂) :=
  α.mapUnits (chiKappa K κ)

/-- Definitional unfolding of `RankOneCocycleIso.pushoutKappa` as the unit push-out along
`chiKappa`. -/
lemma pushoutKappa_def [TopologicalSpace X] [NormedDivisionRing K]
    {U : I → TopologicalSpace.Opens X} {L₁ L₂ : RankOneCocycle U K} (κ : ℂ)
    (α : RankOneCocycleIso L₁ L₂) :
    pushoutKappa κ α = α.mapUnits (chiKappa K κ) := by rfl

/-- Evaluating `RankOneCocycleIso.pushoutKappa` at chart $i$ and point $x \in U_i$ applies
`chiKappa` to $\alpha_i(x)$. -/
@[simp, grind =] lemma pushoutKappa_scale [TopologicalSpace X] [NormedDivisionRing K]
    {U : I → TopologicalSpace.Opens X} {L₁ L₂ : RankOneCocycle U K} (κ : ℂ)
    (α : RankOneCocycleIso L₁ L₂) (i : I) (x : ↥(U i)) :
    (pushoutKappa κ α).scale i x = chiKappa K κ (α.scale i x) := by
  rw [pushoutKappa_def, mapUnits_scale]

/-- Pushing a locally constant $K^\times$-cocycle isomorphism forward along $\chi_\kappa$ preserves
`IsLocallyConstantIso`. -/
instance instIsLocallyConstantIsoPushoutKappa [TopologicalSpace X] [NormedDivisionRing K]
    {U : I → TopologicalSpace.Opens X} {L₁ L₂ : RankOneCocycle U K} (κ : ℂ)
    (α : RankOneCocycleIso L₁ L₂) [hα : IsLocallyConstantIso α] :
    IsLocallyConstantIso (pushoutKappa κ α) :=
  ⟨fun i ↦ by
    simp only [pushoutKappa_scale]
    exact (hα.isLocallyConstant_units i).comp fun u : Kˣ ↦ (chiKappa K κ u : ℂ)⟩

/-- Let $K$ be a normed division ring and $X$ a topological space. For any $\kappa \in \mathbb{C}$
and locally constant isomorphism $\alpha : \mathcal{L}_1 \to \mathcal{L}_2$ of
$K^\times$-cocycles, $|\alpha|^\kappa$ is a locally constant complex cocycle isomorphism from
$|\mathcal{L}_1|^\kappa$ to $|\mathcal{L}_2|^\kappa$. -/
lemma isLocallyConstantIso_pushoutKappa [TopologicalSpace X] [NormedDivisionRing K] (κ : ℂ)
    {U : I → TopologicalSpace.Opens X} {L₁ L₂ : RankOneCocycle U K}
    {α : RankOneCocycleIso L₁ L₂} (hα : IsLocallyConstantIso α) :
    IsLocallyConstantIso (pushoutKappa κ α) :=
  @instIsLocallyConstantIsoPushoutKappa _ _ _ _ _ _ _ _ κ α hα

/-- Let $K$ be a normed division ring and $s \in \mathbb{R}$.
`PaperLib.RankOneLocalSystem.RankOneCocycleIso.pushoutReal` pushes a $K^\times$-cocycle
isomorphism $\alpha : \mathcal{L}_1 \to \mathcal{L}_2$ forward along $\chi_s$ to
$|\alpha|^s : |\mathcal{L}_1|^s_{\mathbb{R}} \to |\mathcal{L}_2|^s_{\mathbb{R}}$. -/
noncomputable def pushoutReal [TopologicalSpace X] [NormedDivisionRing K]
    {U : I → TopologicalSpace.Opens X} {L₁ L₂ : RankOneCocycle U K} (s : ℝ)
    (α : RankOneCocycleIso L₁ L₂) :
    RankOneCocycleIso (RankOneCocycle.pushoutReal s L₁) (RankOneCocycle.pushoutReal s L₂) :=
  α.mapUnits (chiRealUnits K s)

/-- Definitional unfolding of `RankOneCocycleIso.pushoutReal` as the unit push-out along
`chiRealUnits`. -/
lemma pushoutReal_def [TopologicalSpace X] [NormedDivisionRing K]
    {U : I → TopologicalSpace.Opens X} {L₁ L₂ : RankOneCocycle U K} (s : ℝ)
    (α : RankOneCocycleIso L₁ L₂) :
    pushoutReal s α = α.mapUnits (chiRealUnits K s) := by rfl

/-- Evaluating `RankOneCocycleIso.pushoutReal` at chart $i$ and point $x \in U_i$ applies
`chiRealUnits` to $\alpha_i(x)$. -/
@[simp, grind =] lemma pushoutReal_scale [TopologicalSpace X] [NormedDivisionRing K]
    {U : I → TopologicalSpace.Opens X} {L₁ L₂ : RankOneCocycle U K} (s : ℝ)
    (α : RankOneCocycleIso L₁ L₂) (i : I) (x : ↥(U i)) :
    (pushoutReal s α).scale i x = chiRealUnits K s (α.scale i x) := by
  rw [pushoutReal_def, mapUnits_scale]

/-- Pushing a locally constant $K^\times$-cocycle isomorphism forward along $\chi_s$ yields a
positive real cocycle isomorphism. -/
instance instIsPositiveCocycleIsoPushoutReal [TopologicalSpace X] [NormedDivisionRing K]
    {U : I → TopologicalSpace.Opens X} {L₁ L₂ : RankOneCocycle U K} (s : ℝ)
    (α : RankOneCocycleIso L₁ L₂) [hα : IsLocallyConstantIso α] :
    IsPositiveCocycleIso (pushoutReal s α) where
  toIsLocallyConstantIso :=
    ⟨fun i ↦ by
      simp only [pushoutReal_scale]
      exact (hα.isLocallyConstant_units i).comp fun u : Kˣ ↦ (chiRealUnits K s u : ℝ)⟩
  scale_pos i x := by
    rw [pushoutReal_scale]
    exact chiRealUnits_pos s (α.scale i x)

/-- Let $K$ be a normed division ring and $X$ a topological space. For any $s \in \mathbb{R}$ and
locally constant isomorphism $\alpha : \mathcal{L}_1 \to \mathcal{L}_2$ of $K^\times$-cocycles,
$|\alpha|^s$ is a positive real cocycle isomorphism from $|\mathcal{L}_1|^s_{\mathbb{R}}$ to
$|\mathcal{L}_2|^s_{\mathbb{R}}$. -/
lemma isPositiveCocycleIso_pushoutReal [TopologicalSpace X] [NormedDivisionRing K] (s : ℝ)
    {U : I → TopologicalSpace.Opens X} {L₁ L₂ : RankOneCocycle U K}
    {α : RankOneCocycleIso L₁ L₂} (hα : IsLocallyConstantIso α) :
    IsPositiveCocycleIso (pushoutReal s α) :=
  @instIsPositiveCocycleIsoPushoutReal _ _ _ _ _ _ _ _ s α hα

end RankOneCocycleIso

namespace TorsorSection

/-- Let $K$ be a normed division ring, $\kappa \in \mathbb{C}$, and $s$ a torsor section of
$\mathcal{L}$ over $K$ relative to $U$. `PaperLib.RankOneLocalSystem.TorsorSection.pushoutKappa`
is the induced complex chart-domain family $|s|^\kappa : \forall i, U_i \to \mathbb{C}$ given by
$|s|^\kappa_i(x) = (\chi_\kappa(s_i(x)) : \mathbb{C})$. -/
noncomputable def pushoutKappa [TopologicalSpace X] [NormedDivisionRing K]
    {U : I → TopologicalSpace.Opens X} {L : RankOneCocycle U K} (κ : ℂ) (s : TorsorSection L) :
    ∀ i : I, ↥(U i) → ℂ :=
  (s.mapUnits (chiKappa K κ)).toSection

/-- Definitional unfolding of `TorsorSection.pushoutKappa` as the underlying section of the unit
push-out along `chiKappa`. -/
lemma pushoutKappa_def [TopologicalSpace X] [NormedDivisionRing K]
    {U : I → TopologicalSpace.Opens X} {L : RankOneCocycle U K} (κ : ℂ) (s : TorsorSection L) :
    pushoutKappa κ s = (s.mapUnits (chiKappa K κ)).toSection := by rfl

/-- Evaluating `TorsorSection.pushoutKappa` at chart $i$ and point $x \in U_i$ gives
$(\chi_\kappa(s_i(x)) : \mathbb{C})$. -/
@[simp, grind =] lemma pushoutKappa_apply [TopologicalSpace X] [NormedDivisionRing K]
    {U : I → TopologicalSpace.Opens X} {L : RankOneCocycle U K} (κ : ℂ) (s : TorsorSection L)
    (i : I) (x : ↥(U i)) :
    pushoutKappa κ s i x = (chiKappa K κ (s.val i x) : ℂ) := by
  rw [pushoutKappa_def, toSection_apply, mapUnits_val]

/-- For any torsor section $s$ of $\mathcal{L}$ over $K$ and $\kappa \in \mathbb{C}$, $|s|^\kappa$
is a global section of $|\mathcal{L}|^\kappa$. -/
lemma isSection_pushoutKappa [TopologicalSpace X] [NormedDivisionRing K]
    {U : I → TopologicalSpace.Opens X} {L : RankOneCocycle U K} (κ : ℂ) (s : TorsorSection L) :
    IsSection (RankOneCocycle.pushoutKappa κ L) (pushoutKappa κ s) :=
  (s.mapUnits (chiKappa K κ)).isSection_toSection

/-- Let $K$ be a normed division ring, $r \in \mathbb{R}$, and $s$ a torsor section of
$\mathcal{L}$ over $K$ relative to $U$. `PaperLib.RankOneLocalSystem.TorsorSection.pushoutReal` is
the induced real chart-domain family $|s|^r : \forall i, U_i \to \mathbb{R}$ given by
$|s|^r_i(x) = \|s_i(x)\|^r$. -/
noncomputable def pushoutReal [TopologicalSpace X] [NormedDivisionRing K]
    {U : I → TopologicalSpace.Opens X} {L : RankOneCocycle U K} (r : ℝ) (s : TorsorSection L) :
    ∀ i : I, ↥(U i) → ℝ :=
  (s.mapUnits (chiRealUnits K r)).toSection

/-- Definitional unfolding of `TorsorSection.pushoutReal` as the underlying section of the unit
push-out along `chiRealUnits`. -/
lemma pushoutReal_def [TopologicalSpace X] [NormedDivisionRing K]
    {U : I → TopologicalSpace.Opens X} {L : RankOneCocycle U K} (r : ℝ) (s : TorsorSection L) :
    pushoutReal r s = (s.mapUnits (chiRealUnits K r)).toSection := by rfl

/-- Evaluating `TorsorSection.pushoutReal` at chart $i$ and point $x \in U_i$ gives
`normRealPow` $r$ $(s_i(x) : K)$. -/
@[simp, grind =] lemma pushoutReal_apply [TopologicalSpace X] [NormedDivisionRing K]
    {U : I → TopologicalSpace.Opens X} {L : RankOneCocycle U K} (r : ℝ) (s : TorsorSection L)
    (i : I) (x : ↥(U i)) :
    pushoutReal r s i x = normRealPow r (s.val i x : K) := by
  rw [pushoutReal_def, toSection_apply, mapUnits_val, coe_chiRealUnits_apply]

/-- For any torsor section $s$ of $\mathcal{L}$ over $K$ and $r \in \mathbb{R}$, $|s|^r$ is a
strictly positive global section of $|\mathcal{L}|^r_{\mathbb{R}}$. -/
lemma isPosSection_pushoutReal [TopologicalSpace X] [NormedDivisionRing K]
    {U : I → TopologicalSpace.Opens X} {L : RankOneCocycle U K} (r : ℝ) (s : TorsorSection L) :
    IsPosSection (RankOneCocycle.pushoutReal r L) (pushoutReal r s) :=
  (isPosSection_iff _ _).mpr
    ⟨(s.mapUnits (chiRealUnits K r)).isSection_toSection,
      fun i x ↦ by
        rw [pushoutReal_apply]
        exact normRealPow_units_pos r (s.val i x)⟩

/-- Taking `absSection` of $|s|^\kappa$ recovers the real norm-power section family
$|s|^{\mathrm{Re}(\kappa)}$. -/
@[simp, grind =] lemma absSection_pushoutKappa [TopologicalSpace X] [NormedDivisionRing K]
    {U : I → TopologicalSpace.Opens X} {L : RankOneCocycle U K} (κ : ℂ) (s : TorsorSection L) :
    absSection (pushoutKappa κ s) = pushoutReal κ.re s := by
  ext i x
  simp only [absSection_apply, pushoutKappa_apply, norm_coe_chiKappa_apply, pushoutReal_apply]

end TorsorSection

/-- A locally constant torsor section $s$ of $\mathcal{L}$ induces a locally constant global
section $|s|^\kappa$ of $|\mathcal{L}|^\kappa$. -/
lemma IsLocallyConstantTorsorSection.isLocallyConstantSection_pushoutKappa [TopologicalSpace X]
    [NormedDivisionRing K] {U : I → TopologicalSpace.Opens X} (κ : ℂ)
    {L : RankOneCocycle U K} {s : TorsorSection L} (hs : IsLocallyConstantTorsorSection s) :
    IsLocallyConstantSection (RankOneCocycle.pushoutKappa κ L) (TorsorSection.pushoutKappa κ s) :=
  (hs.mapUnits (chiKappa K κ)).isLocallyConstantSection_toSection

/-- A locally constant torsor section $s$ of $\mathcal{L}$ induces a locally constant global
section $|s|^r$ of $|\mathcal{L}|^r_{\mathbb{R}}$. -/
lemma IsLocallyConstantTorsorSection.isLocallyConstantSection_pushoutReal [TopologicalSpace X]
    [NormedDivisionRing K] {U : I → TopologicalSpace.Opens X} (r : ℝ)
    {L : RankOneCocycle U K} {s : TorsorSection L} (hs : IsLocallyConstantTorsorSection s) :
    IsLocallyConstantSection (RankOneCocycle.pushoutReal r L) (TorsorSection.pushoutReal r s) :=
  (hs.mapUnits (chiRealUnits K r)).isLocallyConstantSection_toSection

/-- Let $K$ be a normed division ring, $s_1, s_2$ be torsor sections on $X$ relative to $U$, and
$\kappa_1, \kappa_2 \in \mathbb{C}$. Then $\bigl||s_1|^{\kappa_1} \cdot |s_2|^{\kappa_2}\bigr| =
|s_1|^{\mathrm{Re}(\kappa_1)} \cdot |s_2|^{\mathrm{Re}(\kappa_2)}$. -/
lemma absSection_mul_pushoutKappa_eq [TopologicalSpace X] [NormedDivisionRing K]
    {U : I → TopologicalSpace.Opens X} {L₁ L₂ : RankOneCocycle U K} (κ₁ κ₂ : ℂ)
    (s₁ : TorsorSection L₁) (s₂ : TorsorSection L₂) :
    absSection (TorsorSection.pushoutKappa κ₁ s₁ * TorsorSection.pushoutKappa κ₂ s₂) =
      TorsorSection.pushoutReal κ₁.re s₁ * TorsorSection.pushoutReal κ₂.re s₂ := by
  rw [absSection_mul, TorsorSection.absSection_pushoutKappa, TorsorSection.absSection_pushoutKappa]

end NormPowerPushout

section SectionConjugation

variable {I X K : Type*}

/-- Pointwise complex conjugation $\varphi \mapsto \bar{\varphi}$ on chart-domain complex section
families $\forall i, U_i \to \mathbb{C}$. -/
def conjSection [TopologicalSpace X] {U : I → TopologicalSpace.Opens X}
    (φ : ∀ i : I, ↥(U i) → ℂ) : ∀ i : I, ↥(U i) → ℂ :=
  fun i x ↦ star (φ i x)

/-- Definitional unfolding of `conjSection` as pointwise complex conjugation
$(i, x) \mapsto \overline{\varphi_i(x)}$. -/
lemma conjSection_def [TopologicalSpace X] {U : I → TopologicalSpace.Opens X}
    (φ : ∀ i : I, ↥(U i) → ℂ) :
    conjSection φ = fun i x ↦ star (φ i x) := by rfl

/-- Evaluating `conjSection` at chart $i$ and point $x \in U_i$ gives $\overline{\varphi_i(x)}$.
-/
@[simp, grind =] lemma conjSection_apply [TopologicalSpace X] {U : I → TopologicalSpace.Opens X}
    (φ : ∀ i : I, ↥(U i) → ℂ) (i : I) (x : ↥(U i)) :
    conjSection φ i x = star (φ i x) := by rfl

/-- Pointwise complex conjugation fixes the zero chart-domain family. -/
@[simp, grind =] lemma conjSection_zero [TopologicalSpace X] {U : I → TopologicalSpace.Opens X} :
    conjSection (0 : ∀ i : I, ↥(U i) → ℂ) = 0 := by
  ext i x
  simp only [conjSection_apply, Pi.zero_apply, star_zero]

/-- Pointwise complex conjugation distributes over addition of chart-domain families. -/
@[simp, grind =] lemma conjSection_add [TopologicalSpace X] {U : I → TopologicalSpace.Opens X}
    (φ ψ : ∀ i : I, ↥(U i) → ℂ) :
    conjSection (φ + ψ) = conjSection φ + conjSection ψ := by
  ext i x
  simp only [conjSection_apply, Pi.add_apply, star_add]

/-- Pointwise complex conjugation is an involution on complex chart-domain families. -/
@[simp, grind =] lemma conjSection_conjSection [TopologicalSpace X]
    {U : I → TopologicalSpace.Opens X} (φ : ∀ i : I, ↥(U i) → ℂ) :
    conjSection (conjSection φ) = φ := by
  ext i x
  simp only [conjSection_apply, star_star]

/-- Pointwise complex conjugation preserves the global support `sectionSupport` in $X$. -/
@[simp, grind =] lemma sectionSupport_conjSection [TopologicalSpace X]
    {U : I → TopologicalSpace.Opens X} (φ : ∀ i : I, ↥(U i) → ℂ) :
    sectionSupport U (conjSection φ) = sectionSupport U φ := by
  ext x
  simp only [mem_sectionSupport, conjSection_apply, ne_eq, star_eq_zero]

/-- Let $K$ be a normed division ring and $\mathcal{L}$ a rank-one transition cocycle over $K$ on
$X$ relative to $U$. Complex conjugation maps global sections of $|\mathcal{L}|^\kappa$ to global
sections of $|\mathcal{L}|^{\bar{\kappa}}$. -/
lemma IsSection.conjSection_pushoutKappa [TopologicalSpace X] [NormedDivisionRing K]
    {U : I → TopologicalSpace.Opens X} {κ : ℂ} {L : RankOneCocycle U K}
    {φ : ∀ i : I, ↥(U i) → ℂ} (hφ : IsSection (RankOneCocycle.pushoutKappa κ L) φ) :
    IsSection (RankOneCocycle.pushoutKappa (star κ) L) (conjSection φ) := by
  rw [isSection_iff] at hφ ⊢
  intro i j x hi hj
  simp only [conjSection_apply, hφ i j x hi hj, star_mul',
    RankOneCocycle.pushoutKappa_transition, star_coe_chiKappa_apply]

/-- Let $X$ be a topological space and $K$ a normed division ring. Complex conjugation maps locally
constant global sections of $|\mathcal{L}|^\kappa$ to locally constant global sections of
$|\mathcal{L}|^{\bar{\kappa}}$. -/
lemma IsLocallyConstantSection.conjSection_pushoutKappa [TopologicalSpace X]
    [NormedDivisionRing K] {U : I → TopologicalSpace.Opens X} {κ : ℂ}
    {L : RankOneCocycle U K} {φ : ∀ i : I, ↥(U i) → ℂ}
    (hφ : IsLocallyConstantSection (RankOneCocycle.pushoutKappa κ L) φ) :
    IsLocallyConstantSection (RankOneCocycle.pushoutKappa (star κ) L) (conjSection φ) :=
  (isLocallyConstantSection_iff _ _).mpr
    ⟨IsSection.conjSection_pushoutKappa hφ.isSection,
      fun i ↦ (hφ.isLocallyConstant i).comp (star : ℂ → ℂ)⟩

/-- Let $X$ be a topological space and $K$ a normed division ring. Complex conjugation maps
compactly supported locally constant sections of $|\mathcal{L}|^\kappa$ to compactly supported
locally constant sections of $|\mathcal{L}|^{\bar{\kappa}}$. -/
lemma IsCompactlySupportedLocallyConstantSection.conjSection_pushoutKappa [TopologicalSpace X]
    [NormedDivisionRing K] {U : I → TopologicalSpace.Opens X} {κ : ℂ}
    {L : RankOneCocycle U K} {φ : ∀ i : I, ↥(U i) → ℂ}
    (hφ : IsCompactlySupportedLocallyConstantSection (RankOneCocycle.pushoutKappa κ L) φ) :
    IsCompactlySupportedLocallyConstantSection (RankOneCocycle.pushoutKappa (star κ) L)
      (conjSection φ) :=
  (isCompactlySupportedLocallyConstantSection_iff _ _).mpr
    ⟨IsLocallyConstantSection.conjSection_pushoutKappa hφ.isLocallyConstantSection,
      by simpa only [sectionSupport_conjSection] using hφ.isCompact_closure_sectionSupport⟩

/-- Let $X$ be a topological space and $K$ a normed division ring. `conjSectionRealLinearEquiv` is
the $\mathbb{R}$-linear equivalence
$\Gamma^{\mathrm{lc}}(X, |\mathcal{L}|^\kappa) \simeq_{\mathbb{R}}
\Gamma^{\mathrm{lc}}(X, |\mathcal{L}|^{\bar{\kappa}})$ given by pointwise complex conjugation. -/
def conjSectionRealLinearEquiv [TopologicalSpace X] [NormedDivisionRing K]
    {U : I → TopologicalSpace.Opens X} (κ : ℂ) (L : RankOneCocycle U K) :
    locallyConstantSectionSubmodule (RankOneCocycle.pushoutKappa κ L) ≃ₗ[ℝ]
      locallyConstantSectionSubmodule (RankOneCocycle.pushoutKappa (starRingEnd ℂ κ) L) where
  toFun φ := ⟨conjSection φ.val,
    mem_locallyConstantSectionSubmodule_iff.mpr
      (IsLocallyConstantSection.conjSection_pushoutKappa
        (mem_locallyConstantSectionSubmodule_iff.mp φ.property))⟩
  invFun ψ := ⟨conjSection ψ.val,
    mem_locallyConstantSectionSubmodule_iff.mpr
      (by
        simpa only [← Complex.star_def, star_star] using
          IsLocallyConstantSection.conjSection_pushoutKappa
            (mem_locallyConstantSectionSubmodule_iff.mp ψ.property))⟩
  map_add' _ _ := by ext i x; simp only [Submodule.coe_add, conjSection_add, Pi.add_apply]
  map_smul' _ _ := by
    ext i x
    simp only [SetLike.val_smul_of_tower, RingHom.id_apply, Pi.smul_apply, Complex.real_smul,
      conjSection_apply, star_mul', Complex.star_def, Complex.conj_ofReal]
  left_inv _ := by ext i x; simp only [conjSection_conjSection]
  right_inv _ := by ext i x; simp only [conjSection_conjSection]

/-- Definitional unfolding of `conjSectionRealLinearEquiv` on underlying section elements. -/
lemma conjSectionRealLinearEquiv_def [TopologicalSpace X] [NormedDivisionRing K]
    {U : I → TopologicalSpace.Opens X} (κ : ℂ) (L : RankOneCocycle U K) :
    (conjSectionRealLinearEquiv κ L :
        locallyConstantSectionSubmodule (RankOneCocycle.pushoutKappa κ L) →
          locallyConstantSectionSubmodule (RankOneCocycle.pushoutKappa (starRingEnd ℂ κ) L)) =
      fun φ ↦ ⟨conjSection φ.val,
        mem_locallyConstantSectionSubmodule_iff.mpr
          (IsLocallyConstantSection.conjSection_pushoutKappa
            (mem_locallyConstantSectionSubmodule_iff.mp φ.property))⟩ := by
  rfl

/-- Evaluating `conjSectionRealLinearEquiv` on a locally constant section $\varphi$ yields
`conjSection`. -/
@[simp, grind =] lemma coe_conjSectionRealLinearEquiv_apply [TopologicalSpace X]
    [NormedDivisionRing K] {U : I → TopologicalSpace.Opens X} (κ : ℂ)
    (L : RankOneCocycle U K)
    (φ : locallyConstantSectionSubmodule (RankOneCocycle.pushoutKappa κ L)) :
    (conjSectionRealLinearEquiv κ L φ : ∀ i : I, ↥(U i) → ℂ) = conjSection φ.val := by rfl

/-- Evaluating `LinearEquiv.symm` on `conjSectionRealLinearEquiv` on a locally constant section
$\psi$ yields `conjSection`. -/
@[simp, grind =] lemma coe_conjSectionRealLinearEquiv_symm_apply [TopologicalSpace X]
    [NormedDivisionRing K] {U : I → TopologicalSpace.Opens X} (κ : ℂ)
    (L : RankOneCocycle U K)
    (ψ : locallyConstantSectionSubmodule (RankOneCocycle.pushoutKappa (starRingEnd ℂ κ) L)) :
    ((conjSectionRealLinearEquiv κ L).symm ψ : ∀ i : I, ↥(U i) → ℂ) =
      conjSection ψ.val := by rfl

/-- Let $X$ be a topological space and $K$ a normed division ring. `conjSectionSemilinearEquiv` is
the $\mathbb{C}$-antilinear equivalence
$\Gamma^{\mathrm{lc}}(X, |\mathcal{L}|^\kappa) \simeq_{\bar{\mathbb{C}}}
\Gamma^{\mathrm{lc}}(X, |\mathcal{L}|^{\bar{\kappa}})$ given by pointwise complex conjugation. -/
def conjSectionSemilinearEquiv [TopologicalSpace X] [NormedDivisionRing K]
    {U : I → TopologicalSpace.Opens X} (κ : ℂ) (L : RankOneCocycle U K) :
    locallyConstantSectionSubmodule (RankOneCocycle.pushoutKappa κ L) ≃ₛₗ[starRingEnd ℂ]
      locallyConstantSectionSubmodule (RankOneCocycle.pushoutKappa (starRingEnd ℂ κ) L) where
  toFun φ := ⟨conjSection φ.val,
    mem_locallyConstantSectionSubmodule_iff.mpr
      (IsLocallyConstantSection.conjSection_pushoutKappa
        (mem_locallyConstantSectionSubmodule_iff.mp φ.property))⟩
  invFun ψ := ⟨conjSection ψ.val,
    mem_locallyConstantSectionSubmodule_iff.mpr
      (by
        simpa only [← Complex.star_def, star_star] using
          IsLocallyConstantSection.conjSection_pushoutKappa
            (mem_locallyConstantSectionSubmodule_iff.mp ψ.property))⟩
  map_add' _ _ := by ext i x; simp only [Submodule.coe_add, conjSection_add, Pi.add_apply]
  map_smul' _ _ := by
    ext i x
    simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, conjSection_apply, star_mul',
      Complex.star_def]
  left_inv _ := by ext i x; simp only [conjSection_conjSection]
  right_inv _ := by ext i x; simp only [conjSection_conjSection]

/-- Definitional unfolding of `conjSectionSemilinearEquiv` on underlying section elements. -/
lemma conjSectionSemilinearEquiv_def [TopologicalSpace X] [NormedDivisionRing K]
    {U : I → TopologicalSpace.Opens X} (κ : ℂ) (L : RankOneCocycle U K) :
    (conjSectionSemilinearEquiv κ L :
        locallyConstantSectionSubmodule (RankOneCocycle.pushoutKappa κ L) →
          locallyConstantSectionSubmodule (RankOneCocycle.pushoutKappa (starRingEnd ℂ κ) L)) =
      fun φ ↦ ⟨conjSection φ.val,
        mem_locallyConstantSectionSubmodule_iff.mpr
          (IsLocallyConstantSection.conjSection_pushoutKappa
            (mem_locallyConstantSectionSubmodule_iff.mp φ.property))⟩ := by
  rfl

/-- Evaluating `conjSectionSemilinearEquiv` on a locally constant section $\varphi$ yields
`conjSection`. -/
@[simp, grind =] lemma coe_conjSectionSemilinearEquiv_apply [TopologicalSpace X]
    [NormedDivisionRing K] {U : I → TopologicalSpace.Opens X} (κ : ℂ)
    (L : RankOneCocycle U K)
    (φ : locallyConstantSectionSubmodule (RankOneCocycle.pushoutKappa κ L)) :
    (conjSectionSemilinearEquiv κ L φ : ∀ i : I, ↥(U i) → ℂ) = conjSection φ.val := by rfl

/-- Evaluating `LinearEquiv.symm` on `conjSectionSemilinearEquiv` on a locally constant section
$\psi$ yields `conjSection`. -/
@[simp, grind =] lemma coe_conjSectionSemilinearEquiv_symm_apply [TopologicalSpace X]
    [NormedDivisionRing K] {U : I → TopologicalSpace.Opens X} (κ : ℂ)
    (L : RankOneCocycle U K)
    (ψ : locallyConstantSectionSubmodule (RankOneCocycle.pushoutKappa (starRingEnd ℂ κ) L)) :
    ((conjSectionSemilinearEquiv κ L).symm ψ : ∀ i : I, ↥(U i) → ℂ) =
      conjSection ψ.val := by rfl

/-- Let $X$ be a topological space and $K$ a normed division ring.
`conjCompactlySupportedSectionSemilinearEquiv` is the $\mathbb{C}$-antilinear equivalence
$\Gamma_c^{\mathrm{lc}}(X, |\mathcal{L}|^\kappa) \simeq_{\bar{\mathbb{C}}}
\Gamma_c^{\mathrm{lc}}(X, |\mathcal{L}|^{\bar{\kappa}})$ given by pointwise complex conjugation.
-/
def conjCompactlySupportedSectionSemilinearEquiv [TopologicalSpace X] [NormedDivisionRing K]
    {U : I → TopologicalSpace.Opens X} (κ : ℂ) (L : RankOneCocycle U K) :
    compactlySupportedLocallyConstantSectionSubmodule (RankOneCocycle.pushoutKappa κ L)
        ≃ₛₗ[starRingEnd ℂ]
      compactlySupportedLocallyConstantSectionSubmodule
        (RankOneCocycle.pushoutKappa (starRingEnd ℂ κ) L) where
  toFun φ := ⟨conjSection φ.val,
    mem_compactlySupportedLocallyConstantSectionSubmodule_iff.mpr
      (IsCompactlySupportedLocallyConstantSection.conjSection_pushoutKappa
        (mem_compactlySupportedLocallyConstantSectionSubmodule_iff.mp φ.property))⟩
  invFun ψ := ⟨conjSection ψ.val,
    mem_compactlySupportedLocallyConstantSectionSubmodule_iff.mpr
      (by
        simpa only [← Complex.star_def, star_star] using
          IsCompactlySupportedLocallyConstantSection.conjSection_pushoutKappa
            (mem_compactlySupportedLocallyConstantSectionSubmodule_iff.mp ψ.property))⟩
  map_add' _ _ := by ext i x; simp only [Submodule.coe_add, conjSection_add, Pi.add_apply]
  map_smul' _ _ := by
    ext i x
    simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, conjSection_apply, star_mul',
      Complex.star_def]
  left_inv _ := by ext i x; simp only [conjSection_conjSection]
  right_inv _ := by ext i x; simp only [conjSection_conjSection]

/-- Definitional unfolding of `conjCompactlySupportedSectionSemilinearEquiv` on underlying section
elements. -/
lemma conjCompactlySupportedSectionSemilinearEquiv_def [TopologicalSpace X] [NormedDivisionRing K]
    {U : I → TopologicalSpace.Opens X} (κ : ℂ) (L : RankOneCocycle U K) :
    (conjCompactlySupportedSectionSemilinearEquiv κ L :
        compactlySupportedLocallyConstantSectionSubmodule (RankOneCocycle.pushoutKappa κ L) →
          compactlySupportedLocallyConstantSectionSubmodule
            (RankOneCocycle.pushoutKappa (starRingEnd ℂ κ) L)) =
      fun φ ↦ ⟨conjSection φ.val,
        mem_compactlySupportedLocallyConstantSectionSubmodule_iff.mpr
          (IsCompactlySupportedLocallyConstantSection.conjSection_pushoutKappa
            (mem_compactlySupportedLocallyConstantSectionSubmodule_iff.mp φ.property))⟩ := by
  rfl

/-- Evaluating `conjCompactlySupportedSectionSemilinearEquiv` on a compactly supported locally
constant section $\varphi$ yields `conjSection`. -/
@[simp, grind =] lemma coe_conjCompactlySupportedSectionSemilinearEquiv_apply [TopologicalSpace X]
    [NormedDivisionRing K] {U : I → TopologicalSpace.Opens X} (κ : ℂ)
    (L : RankOneCocycle U K)
    (φ : compactlySupportedLocallyConstantSectionSubmodule (RankOneCocycle.pushoutKappa κ L)) :
    (conjCompactlySupportedSectionSemilinearEquiv κ L φ : ∀ i : I, ↥(U i) → ℂ) =
      conjSection φ.val := by rfl

/-- Evaluating `LinearEquiv.symm` on `conjCompactlySupportedSectionSemilinearEquiv` on a compactly
supported locally constant section $\psi$ yields `conjSection`. -/
@[simp, grind =] lemma coe_conjCompactlySupportedSectionSemilinearEquiv_symm_apply
    [TopologicalSpace X] [NormedDivisionRing K] {U : I → TopologicalSpace.Opens X} (κ : ℂ)
    (L : RankOneCocycle U K)
    (ψ : compactlySupportedLocallyConstantSectionSubmodule
      (RankOneCocycle.pushoutKappa (starRingEnd ℂ κ) L)) :
    ((conjCompactlySupportedSectionSemilinearEquiv κ L).symm ψ : ∀ i : I, ↥(U i) → ℂ) =
      conjSection ψ.val := by rfl

end SectionConjugation

section SeparatingRealizations

/-- Pushing out `intUnitIntervalTorsor` along $\chi_1$ yields a positive real rank-one cocycle on
the non-discrete space $\mathbb{Z} \times [0, 1]$. -/
lemma isPositiveCocycle_pushoutReal_intUnitIntervalTorsor :
    IsPositiveCocycle (RankOneCocycle.pushoutReal 1 intUnitIntervalTorsor) := inferInstance

/-- Applying `RankOneCocycle.pushoutReal` at exponent $1$ to `intUnitIntervalTorsor` gives
transition factor $2 \ne 1$ between charts $1$ and $0$ at $(0, 0)$. -/
lemma pushoutReal_intUnitIntervalTorsor_transition_ne_one :
    ((RankOneCocycle.pushoutReal 1 intUnitIntervalTorsor).transition 1 0
      ⟨intUnitIntervalBase, trivial, trivial⟩ : ℝ) ≠ 1 := by
  norm_num [RankOneCocycle.pushoutReal_transition, coe_chiRealUnits_apply, normRealPow_one_exp,
    intUnitIntervalTorsor_transition_eq, intUnitIntervalBase_eq]

/-- Pushing out `intUnitIntervalTorsor` along $\chi_1 : \mathbb{R}^\times \to \mathbb{C}^\times$
produces a locally constant complex rank-one cocycle on $\mathbb{Z} \times [0, 1]$. -/
lemma isLocallyConstantCocycle_pushoutKappa_intUnitIntervalTorsor :
    IsLocallyConstantCocycle (RankOneCocycle.pushoutKappa 1 intUnitIntervalTorsor) := inferInstance

/-- Applying `RankOneCocycle.pushoutKappa` at exponent $1$ to `intUnitIntervalTorsor` gives
transition factor $2 \ne 1$ between charts $1$ and $0$ at $(0, 0)$. -/
lemma pushoutKappa_intUnitIntervalTorsor_transition_ne_one :
    ((RankOneCocycle.pushoutKappa 1 intUnitIntervalTorsor).transition 1 0
      ⟨intUnitIntervalBase, trivial, trivial⟩ : ℂ) ≠ 1 := by
  norm_num [RankOneCocycle.pushoutKappa_transition, coe_chiKappa_apply, normComplexPow_one_exp,
    intUnitIntervalTorsor_transition_eq, intUnitIntervalBase_eq]

private lemma isLocallyConstantIso_pushoutKappa_witness :
    IsLocallyConstantIso (RankOneCocycleIso.pushoutKappa 1 witnessRankOneCocycleIso) :=
  inferInstance

private lemma isPositiveCocycleIso_pushoutReal_witness :
    IsPositiveCocycleIso (RankOneCocycleIso.pushoutReal 1 witnessRankOneCocycleIso) :=
  inferInstance

end SeparatingRealizations

end PaperLib.RankOneLocalSystem
