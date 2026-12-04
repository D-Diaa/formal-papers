/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.LinearAlgebra.Multilinear.Basic
public import Mathlib.Topology.Algebra.Module.Multilinear.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.Order.LocalExtr

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Multilinear.Curry
import Mathlib.Topology.Constructions
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Maps.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Pi

/-!
# Pointwise Local Openness, Reparametrization Transfer, and Multilinear Open Mapping

This module develops pointwise and set-restricted local openness of maps between topological spaces
in `namespace Optimization` (`Optimization.IsLocallyOpenAt`, `Optimization.IsLocallyOpenOn`),
neighborhood and pseudo-metric characterizations, permanence under composition, finite products,
and homeomorphisms, bidirectional transfer of local extrema under continuous and locally open
reparametrizations (Levin, Kileel, and Boumal 2024), and the multilinear open mapping theorem
(Balcerzak, Majchrzak, and Wachowicz 2016, Theorem 1.2) together with sharpness witnesses and
finite-product and Hadamard-product openness corollaries.

## Main declarations

- `Optimization.IsLocallyOpenAt`, `Optimization.isLocallyOpenAt_def`,
  `Optimization.isLocallyOpenAt_iff`, `Optimization.IsLocallyOpenOn`,
  `Optimization.isLocallyOpenOn_def`, `Optimization.isLocallyOpenOn_iff`,
  `Optimization.isLocallyOpenAt_iff_nhds_le`, `Optimization.IsLocallyOpenAt.image_mem_nhds`,
  `Optimization.IsLocallyOpenAt.map_nhds_eq`, `Optimization.isLocallyOpenAt_iff_ball`,
  `Optimization.isOpenMap_iff_forall_isLocallyOpenAt`, `Optimization.IsLocallyOpenAt.of_isOpenMap`,
  `Optimization.isLocallyOpenOn_univ_iff`, `Optimization.IsLocallyOpenOn.mono`: definitions,
  filter and metric-ball characterizations, and equivalence with global openness.
- `Optimization.IsLocallyOpenAt.id`, `Optimization.IsLocallyOpenOn.id`,
  `Optimization.IsLocallyOpenAt.comp`, `Optimization.IsLocallyOpenOn.comp`,
  `Optimization.IsLocallyOpenAt.prodMap`, `Optimization.IsLocallyOpenOn.prodMap`,
  `Optimization.IsLocallyOpenAt.pi`, `Optimization.isLocallyOpenAt_homeomorph`,
  `Optimization.isLocallyOpenAt_homeomorph_comp_left`,
  `Optimization.isLocallyOpenAt_homeomorph_comp_right`: structural permanence rules.
- `Optimization.IsLocallyOpenAt.isLocalMin`, `Optimization.IsLocallyOpenAt.isLocalMax`,
  `Optimization.IsLocallyOpenAt.isLocalExtr`, `Optimization.isLocalMin_comp_iff`,
  `Optimization.isLocalMax_comp_iff`, `Optimization.isLocalExtr_comp_iff`,
  `Optimization.isLocalMin_comp_of_continuousAt`,
  `Optimization.isLocalMin_of_comp_of_isLocallyOpenAt`,
  `Optimization.isLocalMin_comp_iff_of_continuousAt_of_isLocallyOpenAt`,
  `Optimization.isLocalMax_comp_of_continuousAt`,
  `Optimization.isLocalMax_of_comp_of_isLocallyOpenAt`,
  `Optimization.isLocalMax_comp_iff_of_continuousAt_of_isLocallyOpenAt`,
  `Optimization.isLocalExtr_comp_of_continuousAt`,
  `Optimization.isLocalExtr_of_comp_of_isLocallyOpenAt`,
  `Optimization.isLocalExtr_comp_iff_of_continuousAt_of_isLocallyOpenAt`: forward and backward
  transfer of local extrema across continuous and locally open reparametrizations.
- `MultilinearMap.isOpenMap_of_ne_zero`, `ContinuousMultilinearMap.isOpenMap_of_ne_zero`,
  `MultilinearMap.not_isOpenMap_zero`, `MultilinearMap.not_isOpenMap_fin_zero`,
  `ContinuousMultilinearMap.not_isOpenMap_zero`,
  `ContinuousMultilinearMap.not_isOpenMap_fin_zero`: global openness of nonzero finite-arity
  multilinear and continuous multilinear functionals on normed spaces over nontrivially normed
  fields, with zero-functional and empty-arity sharpness witnesses.
- `Optimization.isOpenMap_pi_prod`, `Optimization.isOpenMap_mul`,
  `Optimization.isLocallyOpenAt_mul`, `Optimization.isLocallyOpenAt_hadamard`,
  `Optimization.isOpenMap_hadamard`, `Optimization.isOpenMap_pi_prod_real`,
  `Optimization.isOpenMap_multilinear_prod_real`, `Optimization.isLocallyOpenAt_mul_real`,
  `Optimization.isOpenMap_mul_real`, `Optimization.isLocallyOpenAt_hadamard_pi`,
  `Optimization.isOpenMap_hadamard_pi`: global and local openness of finite products and
  coordinatewise Hadamard products over nontrivially normed fields and `ℝ`.
-/

public section

open Filter Set Topology

namespace Optimization

/-! ### Pointwise and set-restricted local openness -/

section TopologicalSpace

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A map `f : X → Y` between topological spaces is **locally open at `x : X`** if the image of
every neighborhood of `x` is a neighborhood of `f x`. -/
@[expose] def IsLocallyOpenAt (f : X → Y) (x : X) : Prop :=
  ∀ U ∈ 𝓝 x, f '' U ∈ 𝓝 (f x)

/-- Definitional equality for `Optimization.IsLocallyOpenAt`. -/
lemma isLocallyOpenAt_def (f : X → Y) (x : X) :
    IsLocallyOpenAt f x = ∀ U ∈ 𝓝 x, f '' U ∈ 𝓝 (f x) :=
  rfl

/-- Unfolding equivalence for `Optimization.IsLocallyOpenAt`. -/
lemma isLocallyOpenAt_iff {f : X → Y} {x : X} :
    IsLocallyOpenAt f x ↔ ∀ U ∈ 𝓝 x, f '' U ∈ 𝓝 (f x) :=
  Iff.rfl

/-- A map `f : X → Y` between topological spaces is **locally open on `s : Set X`** if it is
locally open at every point `x ∈ s`. -/
@[expose] def IsLocallyOpenOn (f : X → Y) (s : Set X) : Prop :=
  ∀ x ∈ s, IsLocallyOpenAt f x

/-- Definitional equality for `Optimization.IsLocallyOpenOn`. -/
lemma isLocallyOpenOn_def (f : X → Y) (s : Set X) :
    IsLocallyOpenOn f s = ∀ x ∈ s, IsLocallyOpenAt f x :=
  rfl

/-- Unfolding equivalence for `Optimization.IsLocallyOpenOn`. -/
lemma isLocallyOpenOn_iff {f : X → Y} {s : Set X} :
    IsLocallyOpenOn f s ↔ ∀ x ∈ s, IsLocallyOpenAt f x :=
  Iff.rfl

/-- Local openness of `f` at `x` is equivalent to the filter inequality
`𝓝 (f x) ≤ Filter.map f (𝓝 x)`. -/
theorem isLocallyOpenAt_iff_nhds_le {f : X → Y} {x : X} :
    IsLocallyOpenAt f x ↔ 𝓝 (f x) ≤ Filter.map f (𝓝 x) :=
  isLocallyOpenAt_iff.trans Filter.le_map_iff.symm

/-- If `f` is locally open at `x`, then `f '' U ∈ 𝓝 (f x)` for every `U ∈ 𝓝 x`. -/
lemma IsLocallyOpenAt.image_mem_nhds {f : X → Y} {x : X} (hf : IsLocallyOpenAt f x)
    {U : Set X} (hU : U ∈ 𝓝 x) : f '' U ∈ 𝓝 (f x) :=
  isLocallyOpenAt_iff.mp hf U hU

/-- If `f` is both continuous at `x` and locally open at `x`, then
`Filter.map f (𝓝 x) = 𝓝 (f x)`. -/
theorem IsLocallyOpenAt.map_nhds_eq {f : X → Y} {x : X} (hf : IsLocallyOpenAt f x)
    (hcont : ContinuousAt f x) : Filter.map f (𝓝 x) = 𝓝 (f x) :=
  le_antisymm hcont (isLocallyOpenAt_iff_nhds_le.mp hf)

/-- A map `f : X → Y` is globally open (`IsOpenMap f`) if and only if it is locally open at
every point `x : X`. -/
theorem isOpenMap_iff_forall_isLocallyOpenAt {f : X → Y} :
    IsOpenMap f ↔ ∀ x, IsLocallyOpenAt f x :=
  isOpenMap_iff_nhds_le.trans (forall_congr' fun _ ↦ isLocallyOpenAt_iff_nhds_le.symm)

/-- Every globally open map is locally open at every point. -/
theorem IsLocallyOpenAt.of_isOpenMap {f : X → Y} (hf : IsOpenMap f) (x : X) :
    IsLocallyOpenAt f x :=
  isOpenMap_iff_forall_isLocallyOpenAt.mp hf x

/-- A map is locally open on `Set.univ` if and only if it is globally open. -/
theorem isLocallyOpenOn_univ_iff {f : X → Y} :
    IsLocallyOpenOn f Set.univ ↔ IsOpenMap f := by
  simp [isLocallyOpenOn_iff, isOpenMap_iff_forall_isLocallyOpenAt]

/-- Restricting `IsLocallyOpenOn` to a subset preserves local openness. -/
theorem IsLocallyOpenOn.mono {f : X → Y} {s t : Set X} (hf : IsLocallyOpenOn f t)
    (hst : s ⊆ t) : IsLocallyOpenOn f s :=
  fun x hx ↦ isLocallyOpenOn_iff.mp hf x (hst hx)

/-- The identity map is locally open at every point. -/
protected theorem IsLocallyOpenAt.id (x : X) : IsLocallyOpenAt (@id X) x :=
  isLocallyOpenAt_iff.mpr fun U hU ↦ by simpa using hU

/-- The identity map is locally open on every subset. -/
protected theorem IsLocallyOpenOn.id (s : Set X) : IsLocallyOpenOn (@id X) s :=
  isLocallyOpenOn_iff.mpr fun x _ ↦ IsLocallyOpenAt.id x

/-- Local openness is closed under composition: if `g` is locally open at `f x` and `f` is
locally open at `x`, then `g ∘ f` is locally open at `x`. -/
protected theorem IsLocallyOpenAt.comp {Z : Type*} [TopologicalSpace Z]
    {g : Y → Z} {f : X → Y} {x : X}
    (hg : IsLocallyOpenAt g (f x)) (hf : IsLocallyOpenAt f x) :
    IsLocallyOpenAt (g ∘ f) x :=
  isLocallyOpenAt_iff.mpr fun U hU ↦ by
    rw [Set.image_comp]
    exact hg.image_mem_nhds (hf.image_mem_nhds hU)

/-- Set-restricted local openness is closed under composition when `f '' s ⊆ t`. -/
protected theorem IsLocallyOpenOn.comp {Z : Type*} [TopologicalSpace Z]
    {g : Y → Z} {f : X → Y} {s : Set X} {t : Set Y}
    (hg : IsLocallyOpenOn g t) (hf : IsLocallyOpenOn f s) (hst : MapsTo f s t) :
    IsLocallyOpenOn (g ∘ f) s :=
  isLocallyOpenOn_iff.mpr fun x hx ↦
    (isLocallyOpenOn_iff.mp hg (f x) (hst hx)).comp (isLocallyOpenOn_iff.mp hf x hx)

/-- Local openness is preserved by binary Cartesian products `Prod.map`. -/
protected theorem IsLocallyOpenAt.prodMap {Z W : Type*} [TopologicalSpace Z] [TopologicalSpace W]
    {f : X → Y} {g : Z → W} {p : X × Z}
    (hf : IsLocallyOpenAt f p.1) (hg : IsLocallyOpenAt g p.2) :
    IsLocallyOpenAt (Prod.map f g) p := by
  rw [isLocallyOpenAt_iff_nhds_le, nhds_prod_eq, nhds_prod_eq, ← Filter.prod_map_map_eq']
  exact Filter.prod_mono (isLocallyOpenAt_iff_nhds_le.mp hf) (isLocallyOpenAt_iff_nhds_le.mp hg)

/-- Set-restricted local openness is preserved by binary Cartesian products `Prod.map`. -/
protected theorem IsLocallyOpenOn.prodMap {Z W : Type*} [TopologicalSpace Z] [TopologicalSpace W]
    {f : X → Y} {g : Z → W} {s : Set X} {t : Set Z}
    (hf : IsLocallyOpenOn f s) (hg : IsLocallyOpenOn g t) :
    IsLocallyOpenOn (Prod.map f g) (s ×ˢ t) :=
  isLocallyOpenOn_iff.mpr fun _ hp ↦
    (isLocallyOpenOn_iff.mp hf _ hp.1).prodMap (isLocallyOpenOn_iff.mp hg _ hp.2)

/-- Local openness is preserved by finite dependent products `Pi.map`. -/
protected theorem IsLocallyOpenAt.pi {ι : Type*} [Finite ι] {X Y : ι → Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, TopologicalSpace (Y i)]
    {f : ∀ i, X i → Y i} {x : ∀ i, X i}
    (hf : ∀ i, IsLocallyOpenAt (f i) (x i)) :
    IsLocallyOpenAt (Pi.map f) x := by
  rw [isLocallyOpenAt_iff_nhds_le, nhds_pi, nhds_pi, Filter.map_piMap_pi_finite]
  exact Filter.pi_mono fun i ↦ isLocallyOpenAt_iff_nhds_le.mp (hf i)

/-- Every homeomorphism is locally open at every point. -/
theorem isLocallyOpenAt_homeomorph (e : X ≃ₜ Y) (x : X) : IsLocallyOpenAt e x :=
  IsLocallyOpenAt.of_isOpenMap e.isOpenMap x

/-- Post-composing with a homeomorphism preserves local openness at `x`. -/
theorem isLocallyOpenAt_homeomorph_comp_left {Z : Type*} [TopologicalSpace Z]
    (e : Y ≃ₜ Z) {f : X → Y} {x : X} :
    IsLocallyOpenAt (e ∘ f) x ↔ IsLocallyOpenAt f x := by
  refine ⟨fun h ↦ ?_, fun h ↦ (isLocallyOpenAt_homeomorph e (f x)).comp h⟩
  have hcomp : f = e.symm ∘ (e ∘ f) := by ext y; simp
  rw [hcomp]
  exact (isLocallyOpenAt_homeomorph e.symm (e (f x))).comp (f := e ∘ f) h

/-- Pre-composing with a homeomorphism transforms local openness via `e x`. -/
theorem isLocallyOpenAt_homeomorph_comp_right {Z : Type*} [TopologicalSpace Z]
    (e : X ≃ₜ Y) {g : Y → Z} {x : X} :
    IsLocallyOpenAt (g ∘ e) x ↔ IsLocallyOpenAt g (e x) := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp (isLocallyOpenAt_homeomorph e x)⟩
  have hcomp : g = (g ∘ e) ∘ e.symm := by ext y; simp
  rw [hcomp]
  have h' : IsLocallyOpenAt (g ∘ e) (e.symm (e x)) := by simpa using h
  exact h'.comp (isLocallyOpenAt_homeomorph e.symm (e x))

end TopologicalSpace

/-! ### Pseudo-metric characterization -/

section PseudoMetricSpace

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- On pseudo-metric spaces, `f : X → Y` is locally open at `x` if and only if for every
`ε > 0`, there exists `δ > 0` such that `Metric.ball (f x) δ ⊆ f '' Metric.ball x ε`. -/
theorem isLocallyOpenAt_iff_ball {f : X → Y} {x : X} :
    IsLocallyOpenAt f x ↔
      ∀ ε > 0, ∃ δ > 0, Metric.ball (f x) δ ⊆ f '' Metric.ball x ε := by
  rw [isLocallyOpenAt_iff]
  refine ⟨fun h ε hε ↦ ?_, fun h U hU ↦ ?_⟩
  · exact Metric.mem_nhds_iff.mp (h _ (Metric.ball_mem_nhds x hε))
  · obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp hU
    obtain ⟨δ, hδ, hball⟩ := h ε hε
    exact Metric.mem_nhds_iff.mpr ⟨δ, hδ, hball.trans (Set.image_mono hsub)⟩

end PseudoMetricSpace

/-! ### Reparametrization local-extrema preservation (Levin, Kileel, and Boumal 2024) -/

section Reparametrization

/-- If `f ∘ g` attains a local minimum at `x` and `g` is locally open at `x`, then `f` attains a
local minimum at `g x`. -/
theorem IsLocallyOpenAt.isLocalMin {X Y R : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [Preorder R]
    {f : Y → R} {g : X → Y} {x : X}
    (hg : IsLocallyOpenAt g x) (hf : IsLocalMin (f ∘ g) x) :
    IsLocalMin f (g x) :=
  (Filter.eventually_map (m := g) (P := fun y ↦ f (g x) ≤ f y).mpr hf).filter_mono
    (isLocallyOpenAt_iff_nhds_le.mp hg)

/-- If `f ∘ g` attains a local maximum at `x` and `g` is locally open at `x`, then `f` attains a
local maximum at `g x`. -/
theorem IsLocallyOpenAt.isLocalMax {X Y R : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [Preorder R]
    {f : Y → R} {g : X → Y} {x : X}
    (hg : IsLocallyOpenAt g x) (hf : IsLocalMax (f ∘ g) x) :
    IsLocalMax f (g x) :=
  (Filter.eventually_map (m := g) (P := fun y ↦ f y ≤ f (g x)).mpr hf).filter_mono
    (isLocallyOpenAt_iff_nhds_le.mp hg)

/-- If `f ∘ g` attains a local extremum at `x` and `g` is locally open at `x`, then `f` attains a
local extremum at `g x`. -/
theorem IsLocallyOpenAt.isLocalExtr {X Y R : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [Preorder R]
    {f : Y → R} {g : X → Y} {x : X}
    (hg : IsLocallyOpenAt g x) (hf : IsLocalExtr (f ∘ g) x) :
    IsLocalExtr f (g x) :=
  hf.elim (fun h ↦ (hg.isLocalMin h).isExtrFilter)
    (fun h ↦ (hg.isLocalMax h).isExtrFilter)

/-- If `g` is continuous and locally open at `x`, then `f ∘ g` attains a local minimum at `x`
if and only if `f` attains a local minimum at `g x`. -/
theorem isLocalMin_comp_iff {X Y R : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [Preorder R]
    {f : Y → R} {g : X → Y} {x : X}
    (hcont : ContinuousAt g x) (hopen : IsLocallyOpenAt g x) :
    IsLocalMin (f ∘ g) x ↔ IsLocalMin f (g x) :=
  ⟨fun h ↦ hopen.isLocalMin h, fun h ↦ IsLocalMin.comp_continuous h hcont⟩

/-- If `g` is continuous and locally open at `x`, then `f ∘ g` attains a local maximum at `x`
if and only if `f` attains a local maximum at `g x`. -/
theorem isLocalMax_comp_iff {X Y R : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [Preorder R]
    {f : Y → R} {g : X → Y} {x : X}
    (hcont : ContinuousAt g x) (hopen : IsLocallyOpenAt g x) :
    IsLocalMax (f ∘ g) x ↔ IsLocalMax f (g x) :=
  ⟨fun h ↦ hopen.isLocalMax h, fun h ↦ IsLocalMax.comp_continuous h hcont⟩

/-- If `g` is continuous and locally open at `x`, then `f ∘ g` attains a local extremum at `x`
if and only if `f` attains a local extremum at `g x`. -/
theorem isLocalExtr_comp_iff {X Y R : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [Preorder R]
    {f : Y → R} {g : X → Y} {x : X}
    (hcont : ContinuousAt g x) (hopen : IsLocallyOpenAt g x) :
    IsLocalExtr (f ∘ g) x ↔ IsLocalExtr f (g x) :=
  ⟨fun h ↦ hopen.isLocalExtr h, fun h ↦ IsLocalExtr.comp_continuous h hcont⟩

/-- Forward transfer of local minima under continuous reparametrization: if `(ψ, b) ↦ P ψ b`
attains a local minimum at `(ψ₀, K ξ₀)` and `K` is continuous at `ξ₀`, then `(ψ, ξ) ↦ P ψ (K ξ)`
attains a local minimum at `(ψ₀, ξ₀)` (Levin, Kileel, and Boumal 2024). -/
theorem isLocalMin_comp_of_continuousAt {Ψ B Ξ R : Type*}
    [TopologicalSpace Ψ] [TopologicalSpace B] [TopologicalSpace Ξ] [Preorder R]
    {P : Ψ → B → R} {K : Ξ → B} {ψ₀ : Ψ} {ξ₀ : Ξ}
    (hmin : IsLocalMin (fun p : Ψ × B ↦ P p.1 p.2) (ψ₀, K ξ₀))
    (hK : ContinuousAt K ξ₀) :
    IsLocalMin (fun p : Ψ × Ξ ↦ P p.1 (K p.2)) (ψ₀, ξ₀) :=
  IsLocalMin.comp_continuous (f := fun p : Ψ × B ↦ P p.1 p.2) (g := Prod.map id K)
    hmin (continuousAt_id.prodMap hK)

/-- Backward transfer of local minima under locally open reparametrization: if
`(ψ, ξ) ↦ P ψ (K ξ)` attains a local minimum at `(ψ₀, ξ₀)` and `K` is locally open at `ξ₀`,
then `(ψ, b) ↦ P ψ b` attains a local minimum at `(ψ₀, K ξ₀)`
(Levin, Kileel, and Boumal 2024). -/
theorem isLocalMin_of_comp_of_isLocallyOpenAt {Ψ B Ξ R : Type*}
    [TopologicalSpace Ψ] [TopologicalSpace B] [TopologicalSpace Ξ] [Preorder R]
    {P : Ψ → B → R} {K : Ξ → B} {ψ₀ : Ψ} {ξ₀ : Ξ}
    (hmin : IsLocalMin (fun p : Ψ × Ξ ↦ P p.1 (K p.2)) (ψ₀, ξ₀))
    (hK : IsLocallyOpenAt K ξ₀) :
    IsLocalMin (fun p : Ψ × B ↦ P p.1 p.2) (ψ₀, K ξ₀) := by
  have hg : IsLocallyOpenAt (Prod.map (@id Ψ) K) (ψ₀, ξ₀) :=
    (IsLocallyOpenAt.id ψ₀).prodMap hK
  have hmin' : IsLocalMin ((fun p : Ψ × B ↦ P p.1 p.2) ∘ Prod.map (@id Ψ) K) (ψ₀, ξ₀) := hmin
  simpa using hg.isLocalMin hmin'

/-- Equivalence of local minima under a reparametrization `K` that is both continuous and locally
open at `ξ₀` (Levin, Kileel, and Boumal 2024). -/
theorem isLocalMin_comp_iff_of_continuousAt_of_isLocallyOpenAt {Ψ B Ξ R : Type*}
    [TopologicalSpace Ψ] [TopologicalSpace B] [TopologicalSpace Ξ] [Preorder R]
    {P : Ψ → B → R} {K : Ξ → B} {ψ₀ : Ψ} {ξ₀ : Ξ}
    (hcont : ContinuousAt K ξ₀) (hopen : IsLocallyOpenAt K ξ₀) :
    IsLocalMin (fun p : Ψ × Ξ ↦ P p.1 (K p.2)) (ψ₀, ξ₀) ↔
      IsLocalMin (fun p : Ψ × B ↦ P p.1 p.2) (ψ₀, K ξ₀) :=
  ⟨fun h ↦ isLocalMin_of_comp_of_isLocallyOpenAt h hopen,
    fun h ↦ isLocalMin_comp_of_continuousAt h hcont⟩

/-- Forward transfer of local maxima under continuous reparametrization. -/
theorem isLocalMax_comp_of_continuousAt {Ψ B Ξ R : Type*}
    [TopologicalSpace Ψ] [TopologicalSpace B] [TopologicalSpace Ξ] [Preorder R]
    {P : Ψ → B → R} {K : Ξ → B} {ψ₀ : Ψ} {ξ₀ : Ξ}
    (hmax : IsLocalMax (fun p : Ψ × B ↦ P p.1 p.2) (ψ₀, K ξ₀))
    (hK : ContinuousAt K ξ₀) :
    IsLocalMax (fun p : Ψ × Ξ ↦ P p.1 (K p.2)) (ψ₀, ξ₀) :=
  IsLocalMax.comp_continuous (f := fun p : Ψ × B ↦ P p.1 p.2) (g := Prod.map id K)
    hmax (continuousAt_id.prodMap hK)

/-- Backward transfer of local maxima under locally open reparametrization. -/
theorem isLocalMax_of_comp_of_isLocallyOpenAt {Ψ B Ξ R : Type*}
    [TopologicalSpace Ψ] [TopologicalSpace B] [TopologicalSpace Ξ] [Preorder R]
    {P : Ψ → B → R} {K : Ξ → B} {ψ₀ : Ψ} {ξ₀ : Ξ}
    (hmax : IsLocalMax (fun p : Ψ × Ξ ↦ P p.1 (K p.2)) (ψ₀, ξ₀))
    (hK : IsLocallyOpenAt K ξ₀) :
    IsLocalMax (fun p : Ψ × B ↦ P p.1 p.2) (ψ₀, K ξ₀) := by
  have hg : IsLocallyOpenAt (Prod.map (@id Ψ) K) (ψ₀, ξ₀) :=
    (IsLocallyOpenAt.id ψ₀).prodMap hK
  have hmax' : IsLocalMax ((fun p : Ψ × B ↦ P p.1 p.2) ∘ Prod.map (@id Ψ) K) (ψ₀, ξ₀) := hmax
  simpa using hg.isLocalMax hmax'

/-- Equivalence of local maxima under a reparametrization `K` that is both continuous and locally
open at `ξ₀`. -/
theorem isLocalMax_comp_iff_of_continuousAt_of_isLocallyOpenAt {Ψ B Ξ R : Type*}
    [TopologicalSpace Ψ] [TopologicalSpace B] [TopologicalSpace Ξ] [Preorder R]
    {P : Ψ → B → R} {K : Ξ → B} {ψ₀ : Ψ} {ξ₀ : Ξ}
    (hcont : ContinuousAt K ξ₀) (hopen : IsLocallyOpenAt K ξ₀) :
    IsLocalMax (fun p : Ψ × Ξ ↦ P p.1 (K p.2)) (ψ₀, ξ₀) ↔
      IsLocalMax (fun p : Ψ × B ↦ P p.1 p.2) (ψ₀, K ξ₀) :=
  ⟨fun h ↦ isLocalMax_of_comp_of_isLocallyOpenAt h hopen,
    fun h ↦ isLocalMax_comp_of_continuousAt h hcont⟩

/-- Forward transfer of local extrema under continuous reparametrization. -/
theorem isLocalExtr_comp_of_continuousAt {Ψ B Ξ R : Type*}
    [TopologicalSpace Ψ] [TopologicalSpace B] [TopologicalSpace Ξ] [Preorder R]
    {P : Ψ → B → R} {K : Ξ → B} {ψ₀ : Ψ} {ξ₀ : Ξ}
    (hextr : IsLocalExtr (fun p : Ψ × B ↦ P p.1 p.2) (ψ₀, K ξ₀))
    (hK : ContinuousAt K ξ₀) :
    IsLocalExtr (fun p : Ψ × Ξ ↦ P p.1 (K p.2)) (ψ₀, ξ₀) :=
  IsLocalExtr.comp_continuous (f := fun p : Ψ × B ↦ P p.1 p.2) (g := Prod.map id K)
    hextr (continuousAt_id.prodMap hK)

/-- Backward transfer of local extrema under locally open reparametrization. -/
theorem isLocalExtr_of_comp_of_isLocallyOpenAt {Ψ B Ξ R : Type*}
    [TopologicalSpace Ψ] [TopologicalSpace B] [TopologicalSpace Ξ] [Preorder R]
    {P : Ψ → B → R} {K : Ξ → B} {ψ₀ : Ψ} {ξ₀ : Ξ}
    (hextr : IsLocalExtr (fun p : Ψ × Ξ ↦ P p.1 (K p.2)) (ψ₀, ξ₀))
    (hK : IsLocallyOpenAt K ξ₀) :
    IsLocalExtr (fun p : Ψ × B ↦ P p.1 p.2) (ψ₀, K ξ₀) := by
  have hg : IsLocallyOpenAt (Prod.map (@id Ψ) K) (ψ₀, ξ₀) :=
    (IsLocallyOpenAt.id ψ₀).prodMap hK
  have hextr' : IsLocalExtr ((fun p : Ψ × B ↦ P p.1 p.2) ∘ Prod.map (@id Ψ) K) (ψ₀, ξ₀) := hextr
  simpa using hg.isLocalExtr hextr'

/-- Equivalence of local extrema under a reparametrization `K` that is both continuous and locally
open at `ξ₀`. -/
theorem isLocalExtr_comp_iff_of_continuousAt_of_isLocallyOpenAt {Ψ B Ξ R : Type*}
    [TopologicalSpace Ψ] [TopologicalSpace B] [TopologicalSpace Ξ] [Preorder R]
    {P : Ψ → B → R} {K : Ξ → B} {ψ₀ : Ψ} {ξ₀ : Ξ}
    (hcont : ContinuousAt K ξ₀) (hopen : IsLocallyOpenAt K ξ₀) :
    IsLocalExtr (fun p : Ψ × Ξ ↦ P p.1 (K p.2)) (ψ₀, ξ₀) ↔
      IsLocalExtr (fun p : Ψ × B ↦ P p.1 p.2) (ψ₀, K ξ₀) :=
  ⟨fun h ↦ isLocalExtr_of_comp_of_isLocallyOpenAt h hopen,
    fun h ↦ isLocalExtr_comp_of_continuousAt h hcont⟩

end Reparametrization

end Optimization

/-! ### Multilinear open mapping theorem (Balcerzak, Majchrzak, and Wachowicz 2016) -/

section MultilinearOpenMapping

private lemma multilinear_exists_ne_zero {𝕜 : Type*} [Semiring 𝕜] {ι : Type*}
    {X : ι → Type*} [∀ i, AddCommMonoid (X i)] [∀ i, Module 𝕜 (X i)]
    {T : (∀ i, X i) →ₘₗ[𝕜] 𝕜} (hT : T ≠ 0) : ∃ v : ∀ i, X i, T v ≠ 0 := by
  by_contra h
  push Not at h
  apply hT
  ext v
  exact h v

private lemma exists_mem_ball_apply_ne_zero {𝕜 : Type*} [NontriviallyNormedField 𝕜] :
    ∀ {k : ℕ} {X : Fin k → Type*} [∀ i, SeminormedAddCommGroup (X i)]
      [∀ i, NormedSpace 𝕜 (X i)] (T : (∀ i, X i) →ₘₗ[𝕜] 𝕜),
      T ≠ 0 → ∀ (x : ∀ i, X i) {r : ℝ}, 0 < r → ∃ y ∈ Metric.ball x r, T y ≠ 0
  | 0, _, _, _, T, hT, x, r, hr => by
    obtain ⟨v, hv⟩ := multilinear_exists_ne_zero hT
    exact ⟨x, Metric.mem_ball_self hr, Subsingleton.elim x v ▸ hv⟩
  | k + 1, X, _, _, T, hT, x, r, hr => by
    obtain ⟨v, hv⟩ := multilinear_exists_ne_zero hT
    let T' : (∀ i : Fin k, X i.succ) →ₘₗ[𝕜] 𝕜 := T.curryLeft (v 0)
    have hT' : T' ≠ 0 := by
      intro hz
      apply hv
      have h0 : T' (Fin.tail v) = 0 := by rw [hz]; rfl
      simpa [T', MultilinearMap.curryLeft_apply, Fin.cons_self_tail] using h0
    obtain ⟨y', hy'_ball, hy'_ne⟩ :=
      exists_mem_ball_apply_ne_zero T' hT' (Fin.tail x) hr
    have hy'_dist : ∀ i : Fin k, dist (y' i) (Fin.tail x i) < r :=
      (dist_pi_lt_iff hr).mp (Metric.mem_ball.mp hy'_ball)
    by_cases hx0 : T (Fin.cons (x 0) y') ≠ 0
    · refine ⟨Fin.cons (x 0) y', Metric.mem_ball.mpr ((dist_pi_lt_iff hr).mpr ?_), hx0⟩
      refine Fin.forall_fin_succ.mpr ⟨?_, hy'_dist⟩
      simpa using hr
    · push Not at hx0
      have hden : 0 < ‖v 0‖ + 1 := add_pos_of_nonneg_of_pos (norm_nonneg (v 0)) zero_lt_one
      obtain ⟨c, hc_pos, hc_lt⟩ := NormedField.exists_norm_lt 𝕜 (div_pos hr hden)
      have hc_ne : c ≠ 0 := norm_pos_iff.mp hc_pos
      let y₀ : X 0 := x 0 + c • v 0
      refine ⟨Fin.cons y₀ y', Metric.mem_ball.mpr ((dist_pi_lt_iff hr).mpr ?_), ?_⟩
      · refine Fin.forall_fin_succ.mpr ⟨?_, hy'_dist⟩
        rw [Fin.cons_zero, dist_eq_norm, show y₀ - x 0 = c • v 0 from add_sub_cancel_left _ _,
          norm_smul]
        calc
          ‖c‖ * ‖v 0‖ ≤ ‖c‖ * (‖v 0‖ + 1) :=
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (norm_nonneg c)
          _ < r := (lt_div_iff₀ hden).mp hc_lt
      · have hval : T (Fin.cons y₀ y') =
            T (Fin.cons (x 0) y') + c * T (Fin.cons (v 0) y') := by
          calc
            T (Fin.cons (x 0 + c • v 0) y') = T.curryLeft (x 0 + c • v 0) y' :=
              (T.curryLeft_apply (x 0 + c • v 0) y').symm
            _ = T.curryLeft (x 0) y' + c * T.curryLeft (v 0) y' := by
              rw [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
            _ = T (Fin.cons (x 0) y') + c * T (Fin.cons (v 0) y') := by
              rw [T.curryLeft_apply, T.curryLeft_apply]
        rw [hval, hx0, zero_add]
        have hTy' : T (Fin.cons (v 0) y') ≠ 0 := by
          simpa [T', MultilinearMap.curryLeft_apply] using hy'_ne
        exact mul_ne_zero hc_ne hTy'

private lemma isLocallyOpenAt_fin_succ {𝕜 : Type*} [NontriviallyNormedField 𝕜] :
    ∀ {m : ℕ} {X : Fin (m + 1) → Type*} [∀ i, SeminormedAddCommGroup (X i)]
      [∀ i, NormedSpace 𝕜 (X i)] (T : (∀ i, X i) →ₘₗ[𝕜] 𝕜),
      T ≠ 0 → ∀ x : ∀ i, X i, Optimization.IsLocallyOpenAt T x
  | 0, X, _, _, T, hT, x => by
    rw [Optimization.isLocallyOpenAt_iff_ball]
    intro r hr
    obtain ⟨v, hv⟩ := multilinear_exists_ne_zero hT
    have hden : 0 < ‖v 0‖ + 1 := add_pos_of_nonneg_of_pos (norm_nonneg (v 0)) zero_lt_one
    have hTv_pos : 0 < ‖T v‖ := norm_pos_iff.mpr hv
    refine ⟨r * ‖T v‖ / (‖v 0‖ + 1), div_pos (mul_pos hr hTv_pos) hden, ?_⟩
    intro z hz
    rw [Metric.mem_ball, dist_eq_norm] at hz
    let t : 𝕜 := (z - T x) / T v
    let y : ∀ i : Fin 1, X i := Fin.cons (x 0 + t • v 0) (Fin.tail x)
    refine ⟨y, Metric.mem_ball.mpr ((dist_pi_lt_iff hr).mpr ?_), ?_⟩
    · refine Fin.forall_fin_succ.mpr ⟨?_, fun i ↦ Fin.elim0 i⟩
      dsimp only [y]
      rw [Fin.cons_zero, dist_eq_norm,
        show (x 0 + t • v 0) - x 0 = t • v 0 from add_sub_cancel_left _ _, norm_smul]
      have ht_norm : ‖t‖ = ‖z - T x‖ / ‖T v‖ := by simp [t]
      calc
        ‖t‖ * ‖v 0‖ ≤ ‖t‖ * (‖v 0‖ + 1) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (norm_nonneg t)
        _ = (‖z - T x‖ / ‖T v‖) * (‖v 0‖ + 1) := by rw [ht_norm]
        _ < ((r * ‖T v‖ / (‖v 0‖ + 1)) / ‖T v‖) * (‖v 0‖ + 1) := by
          gcongr
        _ = r := by
          field_simp [hden.ne', hTv_pos.ne']
    · have htail : Fin.tail x = Fin.tail v := Subsingleton.elim _ _
      have hTv : T (Fin.cons (v 0) (Fin.tail x)) = T v := by
        rw [htail, Fin.cons_self_tail]
      have hTx : T (Fin.cons (x 0) (Fin.tail x)) = T x := by
        rw [Fin.cons_self_tail]
      have hlin : T y = T (Fin.cons (x 0) (Fin.tail x)) +
          t * T (Fin.cons (v 0) (Fin.tail x)) := by
        calc
          T (Fin.cons (x 0 + t • v 0) (Fin.tail x)) =
              T.curryLeft (x 0 + t • v 0) (Fin.tail x) :=
            (T.curryLeft_apply (x 0 + t • v 0) (Fin.tail x)).symm
          _ = T.curryLeft (x 0) (Fin.tail x) + t * T.curryLeft (v 0) (Fin.tail x) := by
            rw [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
          _ = T (Fin.cons (x 0) (Fin.tail x)) + t * T (Fin.cons (v 0) (Fin.tail x)) := by
            rw [T.curryLeft_apply, T.curryLeft_apply]
      rw [hlin, hTx, hTv]
      simp [t, div_mul_cancel₀ _ hv]
  | m + 1, X, _, _, T, hT, x => by
    let T' : (∀ i : Fin (m + 1), X i.succ) →ₘₗ[𝕜] 𝕜 := T.curryLeft (x 0)
    by_cases hT' : T' ≠ 0
    · rw [Optimization.isLocallyOpenAt_iff_ball]
      intro r hr
      obtain ⟨δ, hδ, hball⟩ :=
        Optimization.isLocallyOpenAt_iff_ball.mp
          (isLocallyOpenAt_fin_succ T' hT' (Fin.tail x)) r hr
      refine ⟨δ, hδ, fun z hz ↦ ?_⟩
      have hTx' : T' (Fin.tail x) = T x := by
        simp [T', MultilinearMap.curryLeft_apply, Fin.cons_self_tail]
      obtain ⟨y', hy'_ball, hy'_eq⟩ := hball (hTx'.symm ▸ hz)
      have hy'_dist : ∀ i : Fin (m + 1), dist (y' i) (Fin.tail x i) < r :=
        (dist_pi_lt_iff hr).mp (Metric.mem_ball.mp hy'_ball)
      refine ⟨Fin.cons (x 0) y', Metric.mem_ball.mpr ((dist_pi_lt_iff hr).mpr ?_), ?_⟩
      · refine Fin.forall_fin_succ.mpr ⟨?_, hy'_dist⟩
        simpa using hr
      · simpa [T', MultilinearMap.curryLeft_apply] using hy'_eq
    · push Not at hT'
      have hx_vanish : ∀ u' : ∀ i : Fin (m + 1), X i.succ, T (Fin.cons (x 0) u') = 0 :=
        fun u' ↦ by
          have h0 : T' u' = 0 := by rw [hT']; rfl
          simpa [T', MultilinearMap.curryLeft_apply] using h0
      have hTx : T x = 0 := by
        simpa [Fin.cons_self_tail] using hx_vanish (Fin.tail x)
      obtain ⟨v, hv⟩ := multilinear_exists_ne_zero hT
      let Tv : (∀ i : Fin (m + 1), X i.succ) →ₘₗ[𝕜] 𝕜 := T.curryLeft (v 0)
      have hTv : Tv ≠ 0 := by
        intro hz
        apply hv
        have h0 : Tv (Fin.tail v) = 0 := by rw [hz]; rfl
        simpa [Tv, MultilinearMap.curryLeft_apply, Fin.cons_self_tail] using h0
      rw [Optimization.isLocallyOpenAt_iff_ball]
      intro r hr
      obtain ⟨y', hy'_ball, hy'_ne⟩ :=
        exists_mem_ball_apply_ne_zero Tv hTv (Fin.tail x) hr
      let a : 𝕜 := T (Fin.cons (v 0) y')
      have ha_ne : a ≠ 0 := by simpa [a, Tv, MultilinearMap.curryLeft_apply] using hy'_ne
      have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha_ne
      have hden : 0 < ‖v 0‖ + 1 := add_pos_of_nonneg_of_pos (norm_nonneg (v 0)) zero_lt_one
      refine ⟨r * ‖a‖ / (‖v 0‖ + 1), div_pos (mul_pos hr ha_pos) hden, fun z hz ↦ ?_⟩
      rw [Metric.mem_ball, hTx, dist_zero_right] at hz
      let t : 𝕜 := z / a
      let y : ∀ i : Fin (m + 2), X i := Fin.cons (x 0 + t • v 0) y'
      have hy'_dist : ∀ i : Fin (m + 1), dist (y' i) (Fin.tail x i) < r :=
        (dist_pi_lt_iff hr).mp (Metric.mem_ball.mp hy'_ball)
      refine ⟨y, Metric.mem_ball.mpr ((dist_pi_lt_iff hr).mpr ?_), ?_⟩
      · refine Fin.forall_fin_succ.mpr ⟨?_, hy'_dist⟩
        dsimp only [y]
        rw [Fin.cons_zero, dist_eq_norm,
          show (x 0 + t • v 0) - x 0 = t • v 0 from add_sub_cancel_left _ _, norm_smul]
        have ht_norm : ‖t‖ = ‖z‖ / ‖a‖ := by simp [t]
        calc
          ‖t‖ * ‖v 0‖ ≤ ‖t‖ * (‖v 0‖ + 1) :=
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (norm_nonneg t)
          _ = (‖z‖ / ‖a‖) * (‖v 0‖ + 1) := by rw [ht_norm]
          _ < ((r * ‖a‖ / (‖v 0‖ + 1)) / ‖a‖) * (‖v 0‖ + 1) := by
            gcongr
          _ = r := by
            field_simp [hden.ne', ha_pos.ne']
      · have hlin : T y = T (Fin.cons (x 0) y') + t * T (Fin.cons (v 0) y') := by
          calc
            T (Fin.cons (x 0 + t • v 0) y') = T.curryLeft (x 0 + t • v 0) y' :=
              (T.curryLeft_apply (x 0 + t • v 0) y').symm
            _ = T.curryLeft (x 0) y' + t * T.curryLeft (v 0) y' := by
              rw [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
            _ = T (Fin.cons (x 0) y') + t * T (Fin.cons (v 0) y') := by
              rw [T.curryLeft_apply, T.curryLeft_apply]
        rw [hlin, hx_vanish y', zero_add]
        exact div_mul_cancel₀ z ha_ne

private lemma not_isOpen_singleton_normedField {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (c : 𝕜) : ¬ IsOpen ({c} : Set 𝕜) := by
  intro hc
  obtain ⟨r, hr, hr_sub⟩ := Metric.isOpen_iff.mp hc c (Set.mem_singleton c)
  obtain ⟨h, hh_pos, hh_lt⟩ := NormedField.exists_norm_lt 𝕜 hr
  have hh_ne : h ≠ 0 := norm_pos_iff.mp hh_pos
  have hmem : c + h ∈ Metric.ball c r := by
    simpa [Metric.mem_ball, dist_eq_norm] using hh_lt
  have heq : c + h = c := Set.mem_singleton_iff.mp (hr_sub hmem)
  exact hh_ne (by simpa using heq)

namespace MultilinearMap

/-- **Multilinear Open Mapping Theorem** (Balcerzak, Majchrzak, and Wachowicz 2016, Theorem 1.2):
every nonzero finite-arity multilinear functional `T : (∀ i, X i) →ₘₗ[𝕜] 𝕜` on normed spaces
over a nontrivially normed field `𝕜` is a globally open map. -/
theorem isOpenMap_of_ne_zero {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {ι : Type*} [Finite ι] [Nonempty ι] {X : ι → Type*}
    [∀ i, SeminormedAddCommGroup (X i)] [∀ i, NormedSpace 𝕜 (X i)]
    (T : (∀ i, X i) →ₘₗ[𝕜] 𝕜) (hT : T ≠ 0) : IsOpenMap T := by
  have : Fintype ι := Fintype.ofFinite ι
  let k : ℕ := Fintype.card ι
  have hk_pos : 0 < k := Fintype.card_pos
  obtain ⟨m, hm⟩ : ∃ m : ℕ, k = m + 1 := ⟨k - 1, (Nat.sub_add_cancel hk_pos).symm⟩
  let σ : ι ≃ Fin (m + 1) := (Fintype.equivFin ι).trans (finCongr hm)
  let T' : (∀ j : Fin (m + 1), X (σ.symm j)) →ₘₗ[𝕜] 𝕜 :=
    MultilinearMap.domDomCongrLinearEquiv' 𝕜 (.id 𝕜) X 𝕜 σ T
  have hT' : T' ≠ 0 :=
    (MultilinearMap.domDomCongrLinearEquiv' 𝕜 (.id 𝕜) X 𝕜 σ).map_ne_zero_iff.mpr hT
  let e : (∀ i : ι, X i) ≃ₜ (∀ j : Fin (m + 1), X (σ.symm j)) :=
    (Homeomorph.piCongrLeft (Y := X) σ.symm).symm
  have hopen' : IsOpenMap T' :=
    Optimization.isOpenMap_iff_forall_isLocallyOpenAt.mpr fun y ↦
      isLocallyOpenAt_fin_succ T' hT' y
  have hfac : (T : (∀ i, X i) → 𝕜) = (T' : _ → 𝕜) ∘ e := by
    ext x
    have he : (σ.piCongrLeft' X).symm (e x) = x := by
      apply (σ.piCongrLeft' X).injective
      rw [Equiv.apply_symm_apply]
      ext j
      rfl
    change T x = T ((σ.piCongrLeft' X).symm (e x))
    rw [he]
  rw [hfac]
  exact hopen'.comp e.isOpenMap

/-- The zero multilinear functional is never an open map onto a nontrivially normed field. -/
theorem not_isOpenMap_zero {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {ι : Type*} {X : ι → Type*} [∀ i, AddCommMonoid (X i)] [∀ i, Module 𝕜 (X i)]
    [∀ i, TopologicalSpace (X i)] :
    ¬ IsOpenMap ((0 : (∀ i, X i) →ₘₗ[𝕜] 𝕜) : (∀ i, X i) → 𝕜) := by
  intro hopen
  have himg : ((0 : (∀ i, X i) →ₘₗ[𝕜] 𝕜) '' (Set.univ : Set (∀ i, X i))) = {(0 : 𝕜)} := by
    ext z
    simp
  have h0 : IsOpen ({(0 : 𝕜)} : Set 𝕜) := himg ▸ hopen Set.univ isOpen_univ
  exact not_isOpen_singleton_normedField (0 : 𝕜) h0

/-- Sharpness of `MultilinearMap.isOpenMap_of_ne_zero`: on an empty index type `Fin 0`, no
multilinear functional into a nontrivially normed field is an open map. -/
theorem not_isOpenMap_fin_zero {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {X : Fin 0 → Type*} [∀ i, AddCommMonoid (X i)] [∀ i, Module 𝕜 (X i)]
    [∀ i, TopologicalSpace (X i)] (T : (∀ i, X i) →ₘₗ[𝕜] 𝕜) :
    ¬ IsOpenMap (T : (∀ i, X i) → 𝕜) := by
  intro hopen
  have himg : (T '' (Set.univ : Set (∀ i, X i))) = {T 0} := by
    ext z
    constructor
    · rintro ⟨x, _, rfl⟩
      exact Set.mem_singleton_iff.mpr (congrArg T (Subsingleton.elim x 0))
    · intro hz
      exact ⟨0, Set.mem_univ 0, (Set.mem_singleton_iff.mp hz).symm⟩
  have hopen_s : IsOpen ({T 0} : Set 𝕜) := himg ▸ hopen Set.univ isOpen_univ
  exact not_isOpen_singleton_normedField (T 0) hopen_s

end MultilinearMap

namespace ContinuousMultilinearMap

/-- **Continuous Multilinear Open Mapping Theorem** (Balcerzak, Majchrzak, and Wachowicz 2016):
every nonzero finite-arity continuous multilinear functional on normed spaces over a nontrivially
normed field `𝕜` is a globally open map. -/
theorem isOpenMap_of_ne_zero {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {ι : Type*} [Finite ι] [Nonempty ι] {X : ι → Type*}
    [∀ i, SeminormedAddCommGroup (X i)] [∀ i, NormedSpace 𝕜 (X i)]
    (T : ContinuousMultilinearMap 𝕜 X 𝕜) (hT : T ≠ 0) : IsOpenMap T := by
  have hT' : T.toMultilinearMap ≠ 0 := by
    intro hzero
    apply hT
    ext x
    exact congrFun (congrArg DFunLike.coe hzero) x
  exact MultilinearMap.isOpenMap_of_ne_zero T.toMultilinearMap hT'

/-- The zero continuous multilinear functional is never an open map onto a nontrivially normed
field. -/
theorem not_isOpenMap_zero {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {ι : Type*} {X : ι → Type*} [∀ i, AddCommMonoid (X i)] [∀ i, Module 𝕜 (X i)]
    [∀ i, TopologicalSpace (X i)] :
    ¬ IsOpenMap ((0 : ContinuousMultilinearMap 𝕜 X 𝕜) : (∀ i, X i) → 𝕜) := by
  intro hopen
  have himg :
      ((0 : ContinuousMultilinearMap 𝕜 X 𝕜) '' (Set.univ : Set (∀ i, X i))) = {(0 : 𝕜)} := by
    ext z
    simp
  have h0 : IsOpen ({(0 : 𝕜)} : Set 𝕜) := himg ▸ hopen Set.univ isOpen_univ
  exact not_isOpen_singleton_normedField (0 : 𝕜) h0

/-- On an empty index type `Fin 0`, no continuous multilinear functional into a nontrivially normed
field is an open map. -/
theorem not_isOpenMap_fin_zero {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {X : Fin 0 → Type*} [∀ i, AddCommMonoid (X i)] [∀ i, Module 𝕜 (X i)]
    [∀ i, TopologicalSpace (X i)] (T : ContinuousMultilinearMap 𝕜 X 𝕜) :
    ¬ IsOpenMap (T : (∀ i, X i) → 𝕜) :=
  MultilinearMap.not_isOpenMap_fin_zero T.toMultilinearMap

end ContinuousMultilinearMap

end MultilinearOpenMapping

/-! ### Real multilinear products and Hadamard products -/

namespace Optimization

section HadamardOpenness

/-- The finite product map `u ↦ ∏ i, u i` on `ι → ℝ` is globally open for any nonempty finite
index type `ι`. -/
theorem isOpenMap_pi_prod_real {ι : Type*} [Fintype ι] [Nonempty ι] :
    IsOpenMap (fun u : ι → ℝ ↦ ∏ i, u i) := by
  let T : (ι → ℝ) →ₘₗ[ℝ] ℝ := MultilinearMap.mkPiRing ℝ ι (1 : ℝ)
  have hT : T ≠ 0 := by
    intro hzero
    have h1 : T (fun _ ↦ 1) = (0 : ℝ) := by rw [hzero]; rfl
    simp [T] at h1
  have hfun : (fun u : ι → ℝ ↦ ∏ i, u i) = T := by
    ext u
    simp [T]
  rw [hfun]
  exact MultilinearMap.isOpenMap_of_ne_zero T hT

/-- For `1 ≤ k`, the `k`-fold real product map `u ↦ ∏ l : Fin k, u l` is globally open. -/
theorem isOpenMap_multilinear_prod_real {k : ℕ} (hk : 1 ≤ k) :
    IsOpenMap (fun u : Fin k → ℝ ↦ ∏ l, u l) := by
  have : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp hk
  exact isOpenMap_pi_prod_real

/-- Multiplication `(u, v) ↦ u * v` on `ℝ × ℝ` is a globally open map. -/
theorem isOpenMap_mul_real : IsOpenMap (fun p : ℝ × ℝ ↦ p.1 * p.2) := by
  let e : ℝ × ℝ ≃ₜ (Fin 2 → ℝ) :=
    { toFun := fun p i ↦ if i = 0 then p.1 else p.2
      invFun := fun u ↦ (u 0, u 1)
      left_inv := fun p ↦ by ext <;> rfl
      right_inv := fun u ↦ by
        ext i
        fin_cases i <;> rfl
      continuous_toFun := continuous_pi fun i ↦ by
        fin_cases i
        · simpa using continuous_fst
        · simpa using continuous_snd
      continuous_invFun := (continuous_apply 0).prodMk (continuous_apply 1) }
  have hfac : (fun p : ℝ × ℝ ↦ p.1 * p.2) = (fun u : Fin 2 → ℝ ↦ ∏ l, u l) ∘ e := by
    ext p
    simp [e, Fin.prod_univ_two]
  rw [hfac]
  exact (isOpenMap_multilinear_prod_real (by omega : 1 ≤ 2)).comp e.isOpenMap

/-- Scalar multiplication `(u, v) ↦ u * v` on `ℝ × ℝ` is locally open at every pair `(u, v)`. -/
theorem isLocallyOpenAt_mul_real (u v : ℝ) :
    IsLocallyOpenAt (fun p : ℝ × ℝ ↦ p.1 * p.2) (u, v) :=
  IsLocallyOpenAt.of_isOpenMap isOpenMap_mul_real (u, v)

/-- Coordinatewise Hadamard product `(u, v) ↦ (fun i ↦ u i * v i)` on `(ι → ℝ) × (ι → ℝ)` is
locally open everywhere for any finite index type `ι`. -/
theorem isLocallyOpenAt_hadamard_pi {ι : Type*} [Finite ι] (u v : ι → ℝ) :
    IsLocallyOpenAt (fun p : (ι → ℝ) × (ι → ℝ) ↦ fun i ↦ p.1 i * p.2 i) (u, v) := by
  let e : (ι → ℝ) × (ι → ℝ) ≃ₜ (ι → ℝ × ℝ) :=
    { toFun := fun p i ↦ (p.1 i, p.2 i)
      invFun := fun q ↦ (fun i ↦ (q i).1, fun i ↦ (q i).2)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := continuous_pi fun i ↦
        ((continuous_apply i).comp continuous_fst).prodMk
          ((continuous_apply i).comp continuous_snd)
      continuous_invFun :=
        (continuous_pi fun i ↦ continuous_fst.comp (continuous_apply i)).prodMk
          (continuous_pi fun i ↦ continuous_snd.comp (continuous_apply i)) }
  change IsLocallyOpenAt ((Pi.map fun _ : ι ↦ fun q : ℝ × ℝ ↦ q.1 * q.2) ∘ e) (u, v)
  rw [isLocallyOpenAt_homeomorph_comp_right e]
  exact IsLocallyOpenAt.pi fun i ↦ isLocallyOpenAt_mul_real (u i) (v i)

/-- Coordinatewise Hadamard product `(u, v) ↦ (fun i ↦ u i * v i)` on `(ι → ℝ) × (ι → ℝ)` is a
globally open map for any finite index type `ι`. -/
theorem isOpenMap_hadamard_pi {ι : Type*} [Finite ι] :
    IsOpenMap (fun p : (ι → ℝ) × (ι → ℝ) ↦ fun i ↦ p.1 i * p.2 i) :=
  isOpenMap_iff_forall_isLocallyOpenAt.mpr fun p ↦ isLocallyOpenAt_hadamard_pi p.1 p.2

end HadamardOpenness

end Optimization

end
