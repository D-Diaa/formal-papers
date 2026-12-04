/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Topology.Sets.Opens
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Basic
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Examples.Disc
public import TauCeti.Analysis.Sobolev.W1p.Basic
public import TauCeti.Analysis.Sobolev.Wkp.Basic

import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Sobolev.W1p.ChangeOfVariables
import TauCeti.Analysis.Sobolev.W1p.Restriction
import TauCeti.Analysis.Sobolev.Wkp.ChangeOfVariables
import TauCeti.Analysis.Sobolev.Wkp.Classical

/-!
# Homogeneous Sobolev Spaces and Planar Reference Domains

This module develops the homogeneous Sobolev spaces $L^{1,q}(\Omega)$ and $L^{2,p}(\Omega)$
on open subsets $\Omega \subseteq E$ of a finite-dimensional real inner product space $E$ equipped
with an additive Haar measure, built directly on `TauCeti.W1p` and `TauCeti.Wkp`, together with
translation and positive-dilation scaling laws, open planar squares, open annuli in normed spaces,
and the 1-Lipschitz domain structure of the planar unit square. All definitions and theorems in
this file are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.Analysis.Sobolev.Planar`: abbreviation for `EuclideanSpace ℝ (Fin 2)`.
* `PaperLib.Analysis.Sobolev.openSquare`, `PaperLib.Analysis.Sobolev.openAnnulus`: open planar
  squares and open annuli in arbitrary normed additive commutative groups.
* `PaperLib.Analysis.Sobolev.InHomogeneousW1q`,
  `PaperLib.Analysis.Sobolev.homogeneousW1qSeminorm`: homogeneous first-order Sobolev space
  $L^{1,q}(\Omega)$ and its seminorm $(\int_\Omega \|\nabla F\|^q)^{1/q}$.
* `PaperLib.Analysis.Sobolev.IsHomogeneousW2pWitness`,
  `PaperLib.Analysis.Sobolev.InHomogeneousW2p`,
  `PaperLib.Analysis.Sobolev.homogeneousW2pGrad`,
  `PaperLib.Analysis.Sobolev.homogeneousW2pSeminorm`: homogeneous second-order Sobolev space
  $L^{2,p}(\Omega)$, its witness predicate, canonical continuous gradient on $\Omega$, and
  seminorm $(\int_\Omega \|D^2 F\|^p)^{1/p}$.
* `PaperLib.Analysis.Sobolev.planarEquiv`, `PaperLib.Analysis.Sobolev.unitSquareProd`: isometric
  identification of `Planar` with `WithLp 2 (ℝ × ℝ)` and the open unit square `(-1/2, 1/2)^2`.

## Main results

* `PaperLib.Analysis.Sobolev.InHomogeneousW1q.comp_add_smul`,
  `PaperLib.Analysis.Sobolev.InHomogeneousW2p.comp_add_smul`: translation and positive dilation
  scaling invariance for homogeneous Sobolev spaces on finite-dimensional inner product spaces.
* `PaperLib.Analysis.Sobolev.InHomogeneousW2p.inner_grad_inHomogeneousW1q`: directional derivatives
  of the gradient of an $L^{2,r}(\Omega)$ function lie in $L^{1,r}(\Omega)$.
* `PaperLib.Analysis.Sobolev.isLipschitzDomainWith_unitSquareProd`: the open unit square
  `(-1/2, 1/2)^2` is a `1`-Lipschitz domain.

## References

* G. P. Galdi, *An Introduction to the Mathematical Theory of the Navier-Stokes Equations* (1994),
  Springer New York, DOI `10.1007/978-1-4757-3866-7` (`galdi1994`).
* W. P. Ziemer, *Weakly Differentiable Functions* (1989), Springer New York,
  DOI `10.1007/978-1-4612-1015-3` (`ziemer1989`).
* V. Maz'ya, *Sobolev Spaces* (2011), Springer Berlin Heidelberg,
  DOI `10.1007/978-3-642-15564-2` (`mazya2011`).
* G. Leoni, *A First Course in Sobolev Spaces* (2017), American Mathematical Society,
  DOI `10.1090/gsm/181` (`leoni2017`).
* J. Nečas, *Direct Methods in the Theory of Elliptic Equations* (2011), Springer Berlin
  Heidelberg, DOI `10.1007/978-3-642-10455-8` (`necas2011`).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped ContDiff ENNReal Gradient InnerProductSpace NNReal Topology

namespace PaperLib.Analysis.Sobolev

/-! ### Section 1: Open Planar Squares and Normed Open Annuli -/

section Domains

/-- Abbreviation for the Euclidean plane `ℝ²`. -/
abbrev Planar := EuclideanSpace ℝ (Fin 2)

/-- The open axis-aligned square `(x₀ 0 - δ/2, x₀ 0 + δ/2) × (x₀ 1 - δ/2, x₀ 1 + δ/2)` of
side length `δ` centered at `x₀`. -/
def openSquare (x₀ : Planar) (δ : ℝ) : Opens Planar where
  carrier := {x : Planar |
    x₀ 0 - δ / 2 < x 0 ∧ x 0 < x₀ 0 + δ / 2 ∧
    x₀ 1 - δ / 2 < x 1 ∧ x 1 < x₀ 1 + δ / 2}
  is_open' := by
    have h0 : Continuous fun x : Planar => x 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).continuous
    have h1 : Continuous fun x : Planar => x 1 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).continuous
    have h_eq : {x : Planar |
        x₀ 0 - δ / 2 < x 0 ∧ x 0 < x₀ 0 + δ / 2 ∧
        x₀ 1 - δ / 2 < x 1 ∧ x 1 < x₀ 1 + δ / 2} =
      ({x : Planar | x₀ 0 - δ / 2 < x 0} ∩ {x : Planar | x 0 < x₀ 0 + δ / 2}) ∩
      ({x : Planar | x₀ 1 - δ / 2 < x 1} ∩ {x : Planar | x 1 < x₀ 1 + δ / 2}) := by
      ext x
      simp [and_assoc]
    rw [h_eq]
    exact ((isOpen_lt continuous_const h0).inter (isOpen_lt h0 continuous_const)).inter
      ((isOpen_lt continuous_const h1).inter (isOpen_lt h1 continuous_const))

/-- Membership characterization for `openSquare`. -/
theorem mem_openSquare_iff {x₀ x : Planar} {δ : ℝ} :
    x ∈ openSquare x₀ δ ↔
      x₀ 0 - δ / 2 < x 0 ∧ x 0 < x₀ 0 + δ / 2 ∧
      x₀ 1 - δ / 2 < x 1 ∧ x 1 < x₀ 1 + δ / 2 :=
  Iff.rfl

/-- Every `openSquare` is bounded. -/
theorem isBounded_openSquare (x₀ : Planar) (δ : ℝ) :
    Bornology.IsBounded (openSquare x₀ δ : Set Planar) := by
  refine (Metric.isBounded_ball (x := x₀) (r := |δ| + 1)).subset fun x hx => ?_
  rw [Metric.mem_ball, EuclideanSpace.dist_eq, Fin.sum_univ_two]
  have hx0 : |x 0 - x₀ 0| ≤ |δ| / 2 := by
    rw [abs_le]
    rcases le_or_gt 0 δ with hδ | hδ
    · rw [abs_of_nonneg hδ]; constructor <;> linarith [hx.1, hx.2.1]
    · linarith [hx.1, hx.2.1]
  have hx1 : |x 1 - x₀ 1| ≤ |δ| / 2 := by
    rw [abs_le]
    rcases le_or_gt 0 δ with hδ | hδ
    · rw [abs_of_nonneg hδ]; constructor <;> linarith [hx.2.2.1, hx.2.2.2]
    · linarith [hx.2.2.1, hx.2.2.2]
  have hsq : dist (x 0) (x₀ 0) ^ 2 + dist (x 1) (x₀ 1) ^ 2 < (|δ| + 1) ^ 2 := by
    rw [Real.dist_eq, Real.dist_eq]
    nlinarith [abs_nonneg δ, abs_nonneg (x 0 - x₀ 0), abs_nonneg (x 1 - x₀ 1)]
  calc √(dist (x 0) (x₀ 0) ^ 2 + dist (x 1) (x₀ 1) ^ 2)
      < √((|δ| + 1) ^ 2) := Real.sqrt_lt_sqrt (by positivity) hsq
    _ = |δ| + 1 := Real.sqrt_sq (by positivity)

/-- Every `openSquare` is convex. -/
theorem convex_openSquare (x₀ : Planar) (δ : ℝ) :
    Convex ℝ (openSquare x₀ δ : Set Planar) := by
  intro x hx y hy a b ha hb hab
  simp only [SetLike.mem_coe, mem_openSquare_iff, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul] at hx hy ⊢
  have h0 := convex_Ioo (x₀ 0 - δ / 2) (x₀ 0 + δ / 2) ⟨hx.1, hx.2.1⟩ ⟨hy.1, hy.2.1⟩ ha hb hab
  have h1 := convex_Ioo (x₀ 1 - δ / 2) (x₀ 1 + δ / 2)
    ⟨hx.2.2.1, hx.2.2.2⟩ ⟨hy.2.2.1, hy.2.2.2⟩ ha hb hab
  simp only [smul_eq_mul, Set.mem_Ioo] at h0 h1
  exact ⟨h0.1, h0.2, h1.1, h1.2⟩

/-- An `openSquare` of positive side length is nonempty (containing its center `x₀`). -/
theorem nonempty_openSquare {x₀ : Planar} {δ : ℝ} (hδ : 0 < δ) :
    (openSquare x₀ δ : Set Planar).Nonempty := by
  refine ⟨x₀, ?_⟩
  simp only [SetLike.mem_coe, mem_openSquare_iff]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- The open annulus `{x : E | r < ‖x - x₀‖ ∧ ‖x - x₀‖ < R}` centered at `x₀` in a normed
additive commutative group `E`. -/
def openAnnulus {E : Type*} [NormedAddCommGroup E] (x₀ : E) (r R : ℝ) : Opens E where
  carrier := {x : E | r < ‖x - x₀‖ ∧ ‖x - x₀‖ < R}
  is_open' := by
    have hcont : Continuous fun x : E => ‖x - x₀‖ :=
      (continuous_id.sub continuous_const).norm
    exact (isOpen_lt continuous_const hcont).inter (isOpen_lt hcont continuous_const)

/-- Membership characterization for `openAnnulus`. -/
theorem mem_openAnnulus_iff {E : Type*} [NormedAddCommGroup E] {x₀ x : E} {r R : ℝ} :
    x ∈ openAnnulus x₀ r R ↔ r < ‖x - x₀‖ ∧ ‖x - x₀‖ < R :=
  Iff.rfl

/-- Every `openAnnulus` is bounded. -/
theorem isBounded_openAnnulus {E : Type*} [NormedAddCommGroup E] (x₀ : E) (r R : ℝ) :
    Bornology.IsBounded (openAnnulus x₀ r R : Set E) := by
  refine (Metric.isBounded_ball (x := x₀) (r := max R 1)).subset fun x hx => ?_
  rw [Metric.mem_ball, dist_eq_norm]
  exact hx.2.trans_le (le_max_left R 1)

/-- In a nontrivial real normed vector space, every `openAnnulus` with `0 ≤ r < R` is nonempty. -/
theorem nonempty_openAnnulus {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
    {x₀ : E} {r R : ℝ} (hr : 0 ≤ r) (hrR : r < R) :
    (openAnnulus x₀ r R : Set E).Nonempty := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.2 hv
  have hmid_pos : 0 < (r + R) / 2 := by linarith
  refine ⟨x₀ + (((r + R) / 2) / ‖v‖) • v, ?_⟩
  have hnorm : ‖(((r + R) / 2) / ‖v‖) • v‖ = (r + R) / 2 := by
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hmid_pos.le hv_pos.le),
      div_mul_cancel₀ _ hv_pos.ne']
  simp only [SetLike.mem_coe, mem_openAnnulus_iff, add_sub_cancel_left, hnorm]
  constructor <;> linarith

end Domains

/-! ### Section 2: Homogeneous Sobolev Spaces `L^{1,q}(Ω)` and `L^{2,p}(Ω)` -/

section HomogeneousSpaces

private theorem ae_eq_of_forall_bounded_ball {E F : Type*} [NormedAddCommGroup E]
    [MeasureSpace E] [BorelSpace E] {Ω : Opens E} {f₁ f₂ : E → F}
    (h : ∀ (U : Opens E), (U : Set E) ⊆ Ω → Bornology.IsBounded (U : Set E) →
      f₁ =ᵐ[volume.restrict (U : Set E)] f₂) :
    f₁ =ᵐ[volume.restrict (Ω : Set E)] f₂ := by
  let U : ℕ → Opens E := fun n => Ω ⊓ ⟨Metric.ball 0 (n + 1), Metric.isOpen_ball⟩
  have h_each : ∀ n : ℕ, ∀ᵐ x ∂volume, x ∈ (U n : Set E) → f₁ x = f₂ x := fun n =>
    (ae_restrict_iff' (U n).isOpen.measurableSet).1
      (h (U n) Set.inter_subset_left (Metric.isBounded_ball.subset Set.inter_subset_right))
  change ∀ᵐ x ∂volume.restrict (Ω : Set E), f₁ x = f₂ x
  rw [ae_restrict_iff' Ω.isOpen.measurableSet]
  filter_upwards [ae_all_iff.2 h_each] with x hx hxΩ
  obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖
  refine hx n ⟨hxΩ, ?_⟩
  simp only [Opens.coe_mk, Metric.mem_ball, dist_zero_right]
  linarith

private theorem eqOn_of_continuousOn_of_forall_bounded_ball {E F : Type*}
    [NormedAddCommGroup E] [MeasureSpace E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure E)]
    [NormedAddCommGroup F] {Ω : Opens E} {f₁ f₂ : E → F}
    (hc₁ : ContinuousOn f₁ Ω) (hc₂ : ContinuousOn f₂ Ω)
    (h : ∀ (U : Opens E), (U : Set E) ⊆ Ω → Bornology.IsBounded (U : Set E) →
      f₁ =ᵐ[volume.restrict (U : Set E)] f₂) :
    Set.EqOn f₁ f₂ Ω := by
  intro x hx
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_ball.mem_iff.1 (Ω.isOpen.mem_nhds hx)
  let B : Opens E := ⟨Metric.ball x r, Metric.isOpen_ball⟩
  have hae : f₁ =ᵐ[volume.restrict (B : Set E)] f₂ :=
    h B hball Metric.isBounded_ball
  by_contra hne
  have hc1' : Continuous fun y : ↥(B : Set E) => f₁ y :=
    continuousOn_iff_continuous_domRestrict.1 (hc₁.mono hball)
  have hc2' : Continuous fun y : ↥(B : Set E) => f₂ y :=
    continuousOn_iff_continuous_domRestrict.1 (hc₂.mono hball)
  have hopen : IsOpen (Subtype.val '' {y : ↥(B : Set E) | f₁ y ≠ f₂ y}) :=
    B.isOpen.isOpenMap_subtype_val _ (isOpen_ne_fun hc1' hc2')
  have hpos : 0 < volume (Subtype.val '' {y : ↥(B : Set E) | f₁ y ≠ f₂ y}) :=
    hopen.measure_pos volume ⟨x, ⟨⟨x, Metric.mem_ball_self hr⟩, hne, rfl⟩⟩
  have hsub : Subtype.val '' {y : ↥(B : Set E) | f₁ y ≠ f₂ y} ⊆
      {y : E | f₁ y ≠ f₂ y} ∩ (B : Set E) := by
    rintro _ ⟨⟨y, hyB⟩, hy, rfl⟩
    exact ⟨hy, hyB⟩
  have hzero : volume (Subtype.val '' {y : ↥(B : Set E) | f₁ y ≠ f₂ y}) = 0 :=
    measure_mono_null hsub
      (by rw [← Measure.restrict_apply' B.isOpen.measurableSet]; exact ae_iff.1 hae)
  exact hpos.ne' hzero

section W1q

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

/-- Homogeneous first-order Sobolev space $L^{1,q}(\Omega)$: continuous functions on an open set
$\Omega \subseteq E$ admitting a weak gradient $g \in L^q(\Omega; E)$ such that $F \in W^{1,q}(U)$
with weak gradient $g$ on every bounded open subset $U \subseteq \Omega$. -/
structure InHomogeneousW1q (Ω : Opens E) (q : ℝ) (F : E → ℝ) : Prop where
  /-- Integrability exponent satisfies `1 ≤ q`. -/
  one_le : 1 ≤ q
  /-- The function `F` is continuous on `Ω`. -/
  continuousOn : ContinuousOn F Ω
  /-- Existence of a global `L^q(Ω)` weak gradient restricting to `W^{1,q}(U)` on every bounded
  open `U ⊆ Ω`. -/
  exists_grad :
    have : Fact (1 ≤ ENNReal.ofReal q) := ⟨ENNReal.one_le_ofReal.2 one_le⟩
    ∃ g : E → E,
      MemLp g (ENNReal.ofReal q) (volume.restrict (Ω : Set E)) ∧
      ∀ (U : Opens E),
        (U : Set E) ⊆ Ω →
        Bornology.IsBounded (U : Set E) →
        ∃ u : TauCeti.W1p volume U (ENNReal.ofReal q),
          (TauCeti.W1p.value u =ᵐ[volume.restrict (U : Set E)] F) ∧
          (TauCeti.W1p.gradient u =ᵐ[volume.restrict (U : Set E)] g)

/-- On every bounded open subset `U ⊆ Ω`, a function in `InHomogeneousW1q Ω q F` admits a
`TauCeti.W1p volume U (ENNReal.ofReal q)` representative with gradient equal almost everywhere to
the chosen weak-gradient witness. -/
theorem InHomogeneousW1q.exists_w1p {Ω : Opens E} {q : ℝ} {F : E → ℝ}
    (hF : InHomogeneousW1q Ω q F) (U : Opens E)
    (hUΩ : (U : Set E) ⊆ Ω) (hUb : Bornology.IsBounded (U : Set E)) :
    ∃ _ : Fact (1 ≤ ENNReal.ofReal q), ∃ u : TauCeti.W1p volume U (ENNReal.ofReal q),
      (TauCeti.W1p.value u =ᵐ[volume.restrict (U : Set E)] F) ∧
      (TauCeti.W1p.gradient u =ᵐ[volume.restrict (U : Set E)]
        Classical.choose hF.exists_grad) := by
  have hfact : Fact (1 ≤ ENNReal.ofReal q) := ⟨ENNReal.one_le_ofReal.2 hF.one_le⟩
  obtain ⟨_, hu⟩ := Classical.choose_spec hF.exists_grad
  obtain ⟨u, hv, hg⟩ := hu U hUΩ hUb
  exact ⟨hfact, u, hv, hg⟩

/-- The homogeneous $L^{1,q}(\Omega)$ seminorm $(\int_\Omega \|\nabla F\|^q)^{1/q}$ of a function
in $L^{1,q}(\Omega)$, and `0` otherwise. -/
def homogeneousW1qSeminorm (Ω : Opens E) (q : ℝ) (F : E → ℝ) : ℝ := by
  classical
  exact if h : InHomogeneousW1q Ω q F then
    (∫ x in (Ω : Set E), ‖Classical.choose h.exists_grad x‖ ^ q) ^ (1 / q)
  else 0

/-- The homogeneous $L^{1,q}(\Omega)$ seminorm is non-negative. -/
theorem homogeneousW1qSeminorm_nonneg (Ω : Opens E) (q : ℝ) (F : E → ℝ) :
    0 ≤ homogeneousW1qSeminorm Ω q F := by
  classical
  simp only [homogeneousW1qSeminorm]
  split_ifs with h
  · exact Real.rpow_nonneg
      (setIntegral_nonneg Ω.isOpen.measurableSet fun x _ => Real.rpow_nonneg (norm_nonneg _) q) _
  · exact le_rfl

/-- Membership in `InHomogeneousW1q` is antitone under open subset inclusion. -/
theorem InHomogeneousW1q.mono {Ω₁ Ω₂ : Opens E} (hΩ : Ω₁ ≤ Ω₂) {q : ℝ} {F : E → ℝ}
    (hF : InHomogeneousW1q Ω₂ q F) : InHomogeneousW1q Ω₁ q F := by
  obtain ⟨hq, hc, g, hmem, hu⟩ := hF
  refine ⟨hq, hc.mono hΩ, g, hmem.mono_measure (Measure.restrict_mono hΩ le_rfl), ?_⟩
  intro U hUΩ₁ hUb
  exact hu U (hUΩ₁.trans hΩ) hUb

end W1q

section FiniteDim

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

/-- Any two weak-gradient witnesses for `InHomogeneousW1q Ω q F` agree almost everywhere on `Ω`,
so `homogeneousW1qSeminorm Ω q F` can be evaluated using any valid weak gradient `g`. -/
theorem homogeneousW1qSeminorm_eq_of_ae_eq {Ω : Opens E} {q : ℝ} {F : E → ℝ}
    (hF : InHomogeneousW1q Ω q F) {g : E → E}
    (hg : ∀ (U : Opens E), (U : Set E) ⊆ Ω → Bornology.IsBounded (U : Set E) →
      ∃ _ : Fact (1 ≤ ENNReal.ofReal q), ∃ u : TauCeti.W1p volume U (ENNReal.ofReal q),
        (TauCeti.W1p.value u =ᵐ[volume.restrict (U : Set E)] F) ∧
        (TauCeti.W1p.gradient u =ᵐ[volume.restrict (U : Set E)] g)) :
    homogeneousW1qSeminorm Ω q F =
      (∫ x in (Ω : Set E), ‖g x‖ ^ q) ^ (1 / q) := by
  classical
  set g₀ := Classical.choose hF.exists_grad
  have hq : 1 ≤ q := hF.one_le
  have : Fact (1 ≤ ENNReal.ofReal q) := ⟨ENNReal.one_le_ofReal.2 hq⟩
  obtain ⟨_, hu₀⟩ := Classical.choose_spec hF.exists_grad
  simp only [homogeneousW1qSeminorm, hF, ↓reduceDIte]
  change (∫ x in (Ω : Set E), ‖g₀ x‖ ^ q) ^ (1 / q) = _
  have hae : g₀ =ᵐ[volume.restrict (Ω : Set E)] g := by
    refine ae_eq_of_forall_bounded_ball fun U hUΩ hUb => ?_
    obtain ⟨u₀, hv₀, hg₀⟩ := hu₀ U hUΩ hUb
    obtain ⟨_, u₁, hv₁, hg₁⟩ := hg U hUΩ hUb
    have hu_eq : u₀ = u₁ :=
      TauCeti.W1p.ext_value (Lp.ext (hv₀.trans hv₁.symm))
    exact hg₀.symm.trans (hu_eq ▸ hg₁)
  congr 1
  refine setIntegral_congr_ae Ω.isOpen.measurableSet ?_
  filter_upwards [(ae_restrict_iff' Ω.isOpen.measurableSet).1 hae] with x hx hxΩ
  rw [hx hxΩ]

/-- Every `C^1` function on `E` whose gradient lies in `L^q(Ω)` belongs to
`InHomogeneousW1q Ω q F`. -/
theorem InHomogeneousW1q.of_contDiff {Ω : Opens E} {q : ℝ} (hq : 1 ≤ q) {F : E → ℝ}
    (hF : ContDiff ℝ 1 F)
    (hgrad : MemLp (∇ F) (ENNReal.ofReal q) (volume.restrict (Ω : Set E))) :
    InHomogeneousW1q Ω q F := by
  have : Fact (1 ≤ ENNReal.ofReal q) := ⟨ENNReal.one_le_ofReal.2 hq⟩
  refine ⟨hq, hF.continuous.continuousOn, ∇ F, hgrad, fun U _ hUb => ?_⟩
  exact TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
    isOpen_univ hF.contDiffOn hUb.isCompact_closure subset_closure (Set.subset_univ _)

/-- Every `C^1` function on `Ω` belonging to `L^q(Ω)` with gradient in `L^q(Ω)` belongs to
`InHomogeneousW1q Ω q F`. -/
theorem InHomogeneousW1q.of_contDiffOn {Ω : Opens E} {q : ℝ} (hq : 1 ≤ q) {F : E → ℝ}
    (hF : ContDiffOn ℝ 1 F Ω)
    (hval : MemLp F (ENNReal.ofReal q) (volume.restrict (Ω : Set E)))
    (hgrad : MemLp (∇ F) (ENNReal.ofReal q) (volume.restrict (Ω : Set E))) :
    InHomogeneousW1q Ω q F := by
  have : Fact (1 ≤ ENNReal.ofReal q) := ⟨ENNReal.one_le_ofReal.2 hq⟩
  refine ⟨hq, hF.continuousOn, ∇ F, hgrad, fun U hUΩ _ => ?_⟩
  have hUle : U ≤ Ω := hUΩ
  obtain ⟨u, hu, hg⟩ := TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn hF hval hgrad
  refine ⟨TauCeti.W1p.restrictL hUle u, ?_, ?_⟩
  · exact (TauCeti.W1p.value_restrictL_ae hUle u).trans
      (ae_restrict_of_ae_restrict_of_subset hUΩ hu)
  · exact (TauCeti.W1p.gradient_restrictL_ae hUle u).trans
      (ae_restrict_of_ae_restrict_of_subset hUΩ hg)

/-- Witness predicate for membership in the homogeneous second-order Sobolev space
$L^{2,p}(\Omega)$: `gradF` is continuous on `Ω`, `hessF` lies in $L^p(\Omega)$, and on every
bounded open subset `U ⊆ Ω`, `F` restricts to a `TauCeti.Wkp` element of order `2` with weak
first gradient `gradF` and weak Hessian `hessF`. -/
structure IsHomogeneousW2pWitness (Ω : Opens E) (p : ℝ) (F : E → ℝ)
    (gradF : E → E) (hessF : E → TauCeti.IteratedGradient E 1) : Prop where
  /-- The gradient representative is continuous on `Ω`. -/
  continuousOn_grad : ContinuousOn gradF Ω
  /-- The weak Hessian representative lies in `L^p(Ω)`. -/
  memLp_hess : MemLp hessF (ENNReal.ofReal p) (volume.restrict (Ω : Set E))
  /-- Local `W^{2,p}(U)` realization on every bounded open `U ⊆ Ω`. -/
  exists_wkp :
    ∀ (U : Opens E),
      (U : Set E) ⊆ Ω →
      Bornology.IsBounded (U : Set E) →
      ∃ _ : Fact (1 ≤ ENNReal.ofReal p),
        ∃ u : TauCeti.Wkp volume U (ENNReal.ofReal p) 2,
          (TauCeti.Wkp.value 2 u =ᵐ[volume.restrict (U : Set E)] F) ∧
          (TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 u) =ᵐ[
            volume.restrict (U : Set E)] gradF) ∧
          (TauCeti.Wkp.iteratedGradient 1 u =ᵐ[volume.restrict (U : Set E)] hessF)

/-- Homogeneous second-order Sobolev space $L^{2,p}(\Omega)$: continuous functions on an open set
$\Omega \subseteq E$ with continuous gradient $\nabla F$ on $\Omega$ and weak Hessian
$D^2 F \in L^p(\Omega)$ such that $F \in W^{2,p}(U)$ on every bounded open subset
$U \subseteq \Omega$. -/
structure InHomogeneousW2p (Ω : Opens E) (p : ℝ) (F : E → ℝ) : Prop where
  /-- Integrability exponent satisfies `1 ≤ p`. -/
  one_le : 1 ≤ p
  /-- The function `F` is continuous on `Ω`. -/
  continuousOn : ContinuousOn F Ω
  /-- Existence of a compatible continuous gradient and `L^p(Ω)` weak Hessian witness pair. -/
  exists_witness :
    ∃ pair : (E → E) × (E → TauCeti.IteratedGradient E 1),
      IsHomogeneousW2pWitness Ω p F pair.fst pair.snd

/-- The canonical continuous gradient field on `Ω` of a function in `InHomogeneousW2p Ω p F`
(falling back to the classical gradient `∇ F` when `F` is not in `L^{2,p}(Ω)`). -/
def homogeneousW2pGrad (Ω : Opens E) (F : E → ℝ) : E → E := by
  classical
  exact if h : ∃ p, InHomogeneousW2p Ω p F then
    (Classical.choose (Classical.choose_spec h).exists_witness).fst
  else ∇ F

/-- The homogeneous $L^{2,p}(\Omega)$ seminorm $(\int_\Omega \|D^2 F\|^p)^{1/p}$ of a function
in $L^{2,p}(\Omega)$, and `0` otherwise. -/
def homogeneousW2pSeminorm (Ω : Opens E) (p : ℝ) (F : E → ℝ) : ℝ := by
  classical
  exact if h : InHomogeneousW2p Ω p F then
    (∫ x in (Ω : Set E), ‖(Classical.choose h.exists_witness).snd x‖ ^ p) ^ (1 / p)
  else 0

/-- The homogeneous $L^{2,p}(\Omega)$ seminorm is non-negative. -/
theorem homogeneousW2pSeminorm_nonneg (Ω : Opens E) (p : ℝ) (F : E → ℝ) :
    0 ≤ homogeneousW2pSeminorm Ω p F := by
  classical
  simp only [homogeneousW2pSeminorm]
  split_ifs with h
  · exact Real.rpow_nonneg
      (setIntegral_nonneg Ω.isOpen.measurableSet fun x _ => Real.rpow_nonneg (norm_nonneg _) p) _
  · exact le_rfl

/-- Any continuous gradient witness for `InHomogeneousW2p Ω p F` agrees pointwise on `Ω` with
`homogeneousW2pGrad Ω F`. -/
theorem homogeneousW2pGrad_eqOn {Ω : Opens E} {p : ℝ} {F : E → ℝ}
    (hF : InHomogeneousW2p Ω p F) {gradF : E → E} (hc : ContinuousOn gradF Ω)
    (hg : ∀ (U : Opens E), (U : Set E) ⊆ Ω → Bornology.IsBounded (U : Set E) →
      ∃ _ : Fact (1 ≤ ENNReal.ofReal p), ∃ u : TauCeti.Wkp volume U (ENNReal.ofReal p) 2,
        (TauCeti.Wkp.value 2 u =ᵐ[volume.restrict (U : Set E)] F) ∧
        (TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 u)
          =ᵐ[volume.restrict (U : Set E)] gradF)) :
    Set.EqOn (homogeneousW2pGrad Ω F) gradF Ω := by
  classical
  have hex : ∃ q, InHomogeneousW2p Ω q F := ⟨p, hF⟩
  set w := Classical.choose (Classical.choose_spec hex).exists_witness
  have hw : IsHomogeneousW2pWitness Ω (Classical.choose hex) F w.fst w.snd :=
    Classical.choose_spec (Classical.choose_spec hex).exists_witness
  simp only [homogeneousW2pGrad, hex, ↓reduceDIte]
  change Set.EqOn w.fst gradF Ω
  refine eqOn_of_continuousOn_of_forall_bounded_ball hw.continuousOn_grad hc fun U hUΩ hUb => ?_
  obtain ⟨_, u₀, hv₀, hg₀, _⟩ := hw.exists_wkp U hUΩ hUb
  obtain ⟨_, u₁, hv₁, hg₁⟩ := hg U hUΩ hUb
  have hd₀ : TauCeti.HasWeakFDerivOn volume U F
      (fun x => innerSL ℝ (w.fst x)) := by
    have hweak := TauCeti.Wkp.hasWeakFDerivOn_value (TauCeti.Wkp.lowerOrder 1 u₀)
    rw [TauCeti.Wkp.value_one, TauCeti.Wkp.value_lowerOrder_one] at hweak
    refine (hweak.congr_ae hv₀).congr_ae_deriv ?_
    filter_upwards [hg₀] with x hx
    rw [hx]
  have hd₁ : TauCeti.HasWeakFDerivOn volume U F
      (fun x => innerSL ℝ (gradF x)) := by
    have hweak := TauCeti.Wkp.hasWeakFDerivOn_value (TauCeti.Wkp.lowerOrder 1 u₁)
    rw [TauCeti.Wkp.value_one, TauCeti.Wkp.value_lowerOrder_one] at hweak
    refine (hweak.congr_ae hv₁).congr_ae_deriv ?_
    filter_upwards [hg₁] with x hx
    rw [hx]
  filter_upwards [hd₀.ae_eq hd₁] with x hx
  exact (innerSL_inj (𝕜 := ℝ)).1 hx

/-- Any weak-Hessian witness for `InHomogeneousW2p Ω p F` agrees almost everywhere on `Ω` with
the chosen witness, so `homogeneousW2pSeminorm Ω p F` equals
`(∫ x in Ω, ‖hessF x‖ ^ p) ^ (1 / p)`. -/
theorem homogeneousW2pSeminorm_eq_of_ae_eq {Ω : Opens E} {p : ℝ} {F : E → ℝ}
    (hF : InHomogeneousW2p Ω p F)
    {hessF : E → TauCeti.IteratedGradient E 1}
    (hh : ∀ (U : Opens E), (U : Set E) ⊆ Ω → Bornology.IsBounded (U : Set E) →
      ∃ _ : Fact (1 ≤ ENNReal.ofReal p), ∃ u : TauCeti.Wkp volume U (ENNReal.ofReal p) 2,
        (TauCeti.Wkp.value 2 u =ᵐ[volume.restrict (U : Set E)] F) ∧
        (TauCeti.Wkp.iteratedGradient 1 u =ᵐ[volume.restrict (U : Set E)] hessF)) :
    homogeneousW2pSeminorm Ω p F =
      (∫ x in (Ω : Set E), ‖hessF x‖ ^ p) ^ (1 / p) := by
  classical
  set w := Classical.choose hF.exists_witness
  have hw : IsHomogeneousW2pWitness Ω p F w.fst w.snd := Classical.choose_spec hF.exists_witness
  simp only [homogeneousW2pSeminorm, hF, ↓reduceDIte]
  change (∫ x in (Ω : Set E), ‖w.snd x‖ ^ p) ^ (1 / p) = _
  have hae : w.snd =ᵐ[volume.restrict (Ω : Set E)] hessF := by
    refine ae_eq_of_forall_bounded_ball fun U hUΩ hUb => ?_
    obtain ⟨_, u₀, hv₀, _, hh₀⟩ := hw.exists_wkp U hUΩ hUb
    obtain ⟨_, u₁, hv₁, hh₁⟩ := hh U hUΩ hUb
    have hu_eq : u₀ = u₁ :=
      TauCeti.Wkp.ext 2 (Lp.ext (hv₀.trans hv₁.symm))
    exact hh₀.symm.trans (hu_eq ▸ hh₁)
  congr 1
  refine setIntegral_congr_ae Ω.isOpen.measurableSet ?_
  filter_upwards [(ae_restrict_iff' Ω.isOpen.measurableSet).1 hae] with x hx hxΩ
  rw [hx hxΩ]

/-- Membership in `InHomogeneousW2p` is antitone under open subset inclusion. -/
theorem InHomogeneousW2p.mono {Ω₁ Ω₂ : Opens E} (hΩ : Ω₁ ≤ Ω₂) {p : ℝ} {F : E → ℝ}
    (hF : InHomogeneousW2p Ω₂ p F) : InHomogeneousW2p Ω₁ p F := by
  obtain ⟨hp, hc, ⟨gradF, hessF⟩, hgc, hmem, hu⟩ := hF
  refine ⟨hp, hc.mono hΩ, ⟨gradF, hessF⟩, ⟨hgc.mono hΩ,
    hmem.mono_measure (Measure.restrict_mono hΩ le_rfl), fun U hUΩ₁ hUb =>
      hu U (hUΩ₁.trans hΩ) hUb⟩⟩

private theorem exists_wkp2_of_contDiff {U : Opens E} {p : ℝ} (hp : 1 ≤ p)
    (hUb : Bornology.IsBounded (U : Set E)) {F : E → ℝ} (hF : ContDiff ℝ 2 F) :
    ∃ _ : Fact (1 ≤ ENNReal.ofReal p), ∃ u : TauCeti.Wkp volume U (ENNReal.ofReal p) 2,
      (TauCeti.Wkp.value 2 u =ᵐ[volume.restrict (U : Set E)] F) ∧
      (TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 u) =ᵐ[
        volume.restrict (U : Set E)] ∇ F) ∧
      (TauCeti.Wkp.iteratedGradient 1 u =ᵐ[volume.restrict (U : Set E)] fderiv ℝ (∇ F)) := by
  have hfact : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.2 hp⟩
  obtain ⟨u, hu⟩ := TauCeti.Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact
    (mu := volume) (Omega := U) (p := ENNReal.ofReal p) 2 isOpen_univ
    hF.contDiffOn hUb.isCompact_closure subset_closure (Set.subset_univ _)
  have hval1 : (TauCeti.Wkp.value 1 (TauCeti.Wkp.lowerOrder 1 u) : E → ℝ) =ᵐ[
      volume.restrict (U : Set E)] F := by
    rw [TauCeti.Wkp.value_one, TauCeti.Wkp.value_lowerOrder_one]; exact hu
  have hg := TauCeti.Wkp.iteratedGradient_ae_eq_of_contDiffOn 0 (TauCeti.Wkp.lowerOrder 1 u)
    (hF.contDiffOn.of_le (by norm_num)) hval1
  have hh := TauCeti.Wkp.iteratedGradient_ae_eq_of_contDiffOn 1 u hF.contDiffOn hu
  simp only [TauCeti.iteratedGradientChain_succ, TauCeti.iteratedGradientChain_zero] at hg hh
  exact ⟨hfact, u, hu, hg, hh⟩

/-- Every `C^2` function on `E` whose Hessian has finite `L^p(Ω)` norm belongs to
`InHomogeneousW2p Ω p F`. -/
theorem InHomogeneousW2p.of_contDiff {Ω : Opens E} {p : ℝ} (hp : 1 ≤ p) {F : E → ℝ}
    (hF : ContDiff ℝ 2 F)
    (hhess : MemLp (fderiv ℝ (∇ F)) (ENNReal.ofReal p) (volume.restrict (Ω : Set E))) :
    InHomogeneousW2p Ω p F := by
  have hgrad_cd : ContDiff ℝ 1 (∇ F) :=
    (InnerProductSpace.toDual ℝ E).symm.contDiff.comp (hF.fderiv_right (by norm_num))
  refine ⟨hp, hF.continuous.continuousOn, ⟨∇ F, fderiv ℝ (∇ F)⟩,
    ⟨hgrad_cd.continuous.continuousOn, hhess, fun U _ hUb =>
      exists_wkp2_of_contDiff hp hUb hF⟩⟩

/-- For a `C^2` function on `E` whose Hessian lies in `L^p(Ω)`, `homogeneousW2pSeminorm Ω p F`
equals `(∫ x in Ω, ‖fderiv ℝ (∇ F) x‖ ^ p) ^ (1 / p)`. -/
theorem InHomogeneousW2p.homogeneousW2pSeminorm_of_contDiff {Ω : Opens E} {p : ℝ}
    (hp : 1 ≤ p) {F : E → ℝ} (hF : ContDiff ℝ 2 F)
    (hhess : MemLp (fderiv ℝ (∇ F)) (ENNReal.ofReal p) (volume.restrict (Ω : Set E))) :
    homogeneousW2pSeminorm Ω p F =
      (∫ x in (Ω : Set E), ‖fderiv ℝ (∇ F) x‖ ^ p) ^ (1 / p) := by
  refine homogeneousW2pSeminorm_eq_of_ae_eq (InHomogeneousW2p.of_contDiff hp hF hhess)
    fun U _ hUb => ?_
  obtain ⟨hfact, u, hu, _, hh⟩ := exists_wkp2_of_contDiff hp hUb hF
  exact ⟨hfact, u, hu, hh⟩

/-- Every affine function `x ↦ a + ⟪v, x⟫` belongs to `InHomogeneousW2p Ω p` on every open set
`Ω` with `homogeneousW2pSeminorm Ω p _ = 0`. -/
theorem InHomogeneousW2p.of_affine (Ω : Opens E) {p : ℝ} (hp : 1 ≤ p) (a : ℝ) (v : E) :
    InHomogeneousW2p Ω p (fun x => a + inner ℝ v x) ∧
      homogeneousW2pSeminorm Ω p (fun x => a + inner ℝ v x) = 0 := by
  have hF : ContDiff ℝ 2 (fun x : E => a + inner ℝ v x) :=
    contDiff_const.add (innerSL ℝ v).contDiff
  have hgrad : ∇ (fun x : E => a + inner ℝ v x) = fun _ => v := by
    ext x; rw [gradient_eq]; intro y
    have h2 : innerSL ℝ v = InnerProductSpace.toDual ℝ E v := by ext w; simp
    exact hasGradientAt_iff_hasFDerivAt.2
      (h2 ▸ by simpa using (innerSL ℝ v).hasFDerivAt.const_add a)
  have hhess0 : fderiv ℝ (∇ (fun x : E => a + inner ℝ v x)) = 0 := by
    rw [hgrad]; ext x w; simp
  have hmem : MemLp (fderiv ℝ (∇ (fun x : E => a + inner ℝ v x))) (ENNReal.ofReal p)
      (volume.restrict (Ω : Set E)) := by rw [hhess0]; exact MemLp.zero
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  refine ⟨InHomogeneousW2p.of_contDiff hp hF hmem, ?_⟩
  rw [InHomogeneousW2p.homogeneousW2pSeminorm_of_contDiff hp hF hmem, hhess0]
  simp [Real.zero_rpow hp0.ne', Real.zero_rpow (inv_ne_zero hp0.ne')]

/-- Every directional derivative `x ↦ ⟪∇F x, v⟫` of `F ∈ InHomogeneousW2p Ω r` lies in
`InHomogeneousW1q Ω r` with seminorm at most `‖v‖ * homogeneousW2pSeminorm Ω r F`. -/
theorem InHomogeneousW2p.inner_grad_inHomogeneousW1q {Ω : Opens E} {r : ℝ} {F : E → ℝ}
    (hF : InHomogeneousW2p Ω r F) (v : E) :
    InHomogeneousW1q Ω r (fun x => inner ℝ (homogeneousW2pGrad Ω F x) v) ∧
      homogeneousW1qSeminorm Ω r (fun x => inner ℝ (homogeneousW2pGrad Ω F x) v) ≤
        ‖v‖ * homogeneousW2pSeminorm Ω r F := by
  obtain ⟨hr, hcF, ⟨gradF, hessF⟩, hgc, hmem, hu⟩ := hF
  have hW2p : InHomogeneousW2p Ω r F := ⟨hr, hcF, ⟨gradF, hessF⟩, hgc, hmem, hu⟩
  have hgrad_eq : Set.EqOn (homogeneousW2pGrad Ω F) gradF Ω :=
    homogeneousW2pGrad_eqOn hW2p hgc fun U hUΩ hUb => by
      obtain ⟨hfact, u, hv, hg, _⟩ := hu U hUΩ hUb; exact ⟨hfact, u, hv, hg⟩
  let g_v : E → E := fun x => (hessF x).adjoint v
  have hg_norm : ∀ x, ‖g_v x‖ ≤ ‖v‖ * ‖hessF x‖ := fun x => by
    calc ‖(hessF x).adjoint v‖ ≤ ‖(hessF x).adjoint‖ * ‖v‖ := (hessF x).adjoint.le_opNorm v
      _ = ‖v‖ * ‖hessF x‖ := by rw [LinearIsometryEquiv.norm_map, mul_comm]
  have hg_mem : MemLp g_v (ENNReal.ofReal r) (volume.restrict (Ω : Set E)) :=
    (hmem.norm.const_mul ‖v‖).mono'
      (((ContinuousLinearMap.apply ℝ E v).continuous.comp
        (LinearIsometryEquiv.continuous _)).comp_aestronglyMeasurable hmem.aestronglyMeasurable)
      (.of_forall hg_norm)
  have h_all : ∀ (U : Opens E),
      (U : Set E) ⊆ Ω → Bornology.IsBounded (U : Set E) →
      ∃ (hr' : Fact (1 ≤ ENNReal.ofReal r)) (w : TauCeti.W1p volume U (ENNReal.ofReal r)),
        (TauCeti.W1p.value w =ᵐ[volume.restrict (U : Set E)]
          fun x => inner ℝ (homogeneousW2pGrad Ω F x) v) ∧
        (TauCeti.W1p.gradient w =ᵐ[volume.restrict (U : Set E)] g_v) := by
    intro U hUΩ hUb
    obtain ⟨hfact, u, _, hg, hh⟩ := hu U hUΩ hUb
    have hweak_g : TauCeti.HasWeakFDerivOn volume U gradF hessF :=
      ((TauCeti.Wkp.hasWeakFDerivOn_iteratedGradient 0 u).congr_ae hg).congr_ae_deriv hh
    have hweak_gv : TauCeti.HasWeakFDerivOn volume U
        (fun x => inner ℝ (homogeneousW2pGrad Ω F x) v) (fun x => innerSL ℝ (g_v x)) := by
      have hae1 : (fun x => innerSL ℝ v (gradF x)) =ᵐ[volume.restrict (U : Set E)]
          fun x => inner ℝ (homogeneousW2pGrad Ω F x) v := by
        filter_upwards [ae_restrict_mem U.isOpen.measurableSet] with x hxU
        rw [innerSL_apply_apply, real_inner_comm, hgrad_eq (hUΩ hxU)]
      refine ((hweak_g.clm_comp (innerSL ℝ v)).congr_ae hae1).congr_ae_deriv ?_
      filter_upwards with x; ext w; simp [g_v, ContinuousLinearMap.adjoint_inner_left]
    have hval_mem : MemLp (fun x => inner ℝ (homogeneousW2pGrad Ω F x) v)
        (ENNReal.ofReal r) (volume.restrict (U : Set E)) := by
      have h1 := (innerSL ℝ v).comp_memLp'
        ((Lp.memLp (TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 u))).ae_eq hg)
      refine h1.ae_eq ?_
      filter_upwards [ae_restrict_mem U.isOpen.measurableSet] with x hxU
      simp [real_inner_comm, hgrad_eq (hUΩ hxU)]
    obtain ⟨w, hwv, hwg⟩ := TauCeti.W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn
      hval_mem ((innerSL ℝ (E := E)).comp_memLp'
        (hg_mem.mono_measure (Measure.restrict_mono hUΩ le_rfl))) hweak_gv
    refine ⟨hfact, w, hwv, ?_⟩
    filter_upwards [hwg] with x hx
    rw [hx]; exact LinearIsometryEquiv.symm_apply_apply _ _
  have hW1q : InHomogeneousW1q Ω r (fun x => inner ℝ (homogeneousW2pGrad Ω F x) v) :=
    ⟨hr, ((innerSL ℝ v).continuous.comp_continuousOn hgc).congr fun x hx => by
      simp [real_inner_comm, hgrad_eq hx], g_v, hg_mem, fun U hUΩ hUb => by
        obtain ⟨_, w, hwv, hwg⟩ := h_all U hUΩ hUb; exact ⟨w, hwv, hwg⟩⟩
  refine ⟨hW1q, ?_⟩
  rw [homogeneousW1qSeminorm_eq_of_ae_eq hW1q h_all,
    homogeneousW2pSeminorm_eq_of_ae_eq hW2p fun U hUΩ hUb => by
      obtain ⟨hfact, u, hv, _, hh⟩ := hu U hUΩ hUb; exact ⟨hfact, u, hv, hh⟩]
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hr_ne : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.2 hr0).ne'
  have hg_int : IntegrableOn (fun x => ‖g_v x‖ ^ r) (Ω : Set E) volume := by
    simpa [IntegrableOn, ENNReal.toReal_ofReal hr0.le] using
      hg_mem.integrable_norm_rpow hr_ne ENNReal.ofReal_ne_top
  have hh_int : IntegrableOn (fun x => ‖hessF x‖ ^ r) (Ω : Set E) volume := by
    simpa [IntegrableOn, ENNReal.toReal_ofReal hr0.le] using
      hmem.integrable_norm_rpow hr_ne ENNReal.ofReal_ne_top
  have hint_le : ∫ x in (Ω : Set E), ‖g_v x‖ ^ r ≤
      ‖v‖ ^ r * ∫ x in (Ω : Set E), ‖hessF x‖ ^ r := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on hg_int (hh_int.const_mul _) Ω.isOpen.measurableSet fun x _ => ?_
    calc ‖g_v x‖ ^ r ≤ (‖v‖ * ‖hessF x‖) ^ r :=
          Real.rpow_le_rpow (norm_nonneg _) (hg_norm x) hr0.le
      _ = ‖v‖ ^ r * ‖hessF x‖ ^ r := Real.mul_rpow (norm_nonneg _) (norm_nonneg _)
  calc (∫ x in (Ω : Set E), ‖g_v x‖ ^ r) ^ (1 / r)
      ≤ (‖v‖ ^ r * ∫ x in (Ω : Set E), ‖hessF x‖ ^ r) ^ (1 / r) :=
        Real.rpow_le_rpow
          (setIntegral_nonneg Ω.isOpen.measurableSet fun _ _ => Real.rpow_nonneg (norm_nonneg _) r)
          hint_le (one_div_nonneg.2 hr0.le)
    _ = (‖v‖ ^ r) ^ (1 / r) * (∫ x in (Ω : Set E), ‖hessF x‖ ^ r) ^ (1 / r) :=
        Real.mul_rpow (Real.rpow_nonneg (norm_nonneg _) r)
          (setIntegral_nonneg Ω.isOpen.measurableSet fun _ _ => Real.rpow_nonneg (norm_nonneg _) r)
    _ = ‖v‖ * (∫ x in (Ω : Set E), ‖hessF x‖ ^ r) ^ (1 / r) := by
        rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hr0.ne', Real.rpow_one]

end FiniteDim

end HomogeneousSpaces

/-! ### Section 3: Translation and Positive Dilation Invariance -/

section ScalingInvariance

private def scaleCLE {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : ℝ} (hs : 0 < s) : E ≃L[ℝ] E where
  toLinearEquiv := LinearEquiv.smulOfNeZero ℝ E s hs.ne'
  continuous_toFun := continuous_const_smul s
  continuous_invFun := continuous_const_smul s⁻¹

@[simp]
private theorem scaleCLE_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : ℝ} (hs : 0 < s) (x : E) : scaleCLE hs x = s • x := rfl

private theorem det_scaleCLE {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : ℝ} (hs : 0 < s) :
    LinearMap.det (((scaleCLE hs : E ≃L[ℝ] E).toContinuousLinearMap) : E →ₗ[ℝ] E) =
      s ^ Module.finrank ℝ E := by
  have h1 : (((scaleCLE hs : E ≃L[ℝ] E).toContinuousLinearMap) : E →ₗ[ℝ] E) =
      s • LinearMap.id := by ext x; simp
  rw [h1, LinearMap.det_smul, LinearMap.det_id, mul_one]

private theorem adjoint_scaleCLE {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {s : ℝ} (hs : 0 < s) :
    ContinuousLinearMap.adjoint (scaleCLE (E := E) hs : E ≃L[ℝ] E).toContinuousLinearMap =
      (scaleCLE (E := E) hs : E ≃L[ℝ] E).toContinuousLinearMap := by
  refine ContinuousLinearMap.ext fun u => ext_inner_right ℝ fun v => ?_
  rw [ContinuousLinearMap.adjoint_inner_left]
  simp only [ContinuousLinearEquiv.coe_coe, scaleCLE_apply, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real]

private def affineScaleHomeo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x₀ : E) {s : ℝ} (hs : 0 < s) : E ≃ₜ E :=
  (scaleCLE hs).toHomeomorph.trans (Homeomorph.addLeft x₀)

private theorem affineScaleHomeo_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x₀ : E) {s : ℝ} (hs : 0 < s) (x : E) :
    affineScaleHomeo x₀ hs x = x₀ + s • x := rfl

private def affineScaleOpens {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x₀ : E) {s : ℝ} (hs : 0 < s) (U : Opens E) :
    Opens E :=
  ⟨(affineScaleHomeo x₀ hs) '' (U : Set E), (affineScaleHomeo x₀ hs).isOpenMap _ U.isOpen⟩

private theorem isBounded_affineScaleOpens {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x₀ : E) {s : ℝ} (hs : 0 < s)
    {U' : Opens E} (hU'b : Bornology.IsBounded (U' : Set E)) :
    Bornology.IsBounded (affineScaleOpens x₀ hs U' : Set E) :=
  (LipschitzWith.of_dist_le_mul fun x y => by
    simp only [affineScaleHomeo_apply]
    rw [dist_add_left, dist_smul₀, Real.norm_of_nonneg hs.le,
      Real.coe_toNNReal s hs.le]).isBounded_image hU'b

private theorem fderiv_affineScale {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x₀ : E) (s : ℝ) (x : E) :
    fderiv ℝ (fun z : E => x₀ + s • z) x = s • ContinuousLinearMap.id ℝ E :=
  (by simpa using ((hasFDerivAt_id x).const_smul s).const_add x₀ :
    HasFDerivAt (fun z : E => x₀ + s • z) (s • ContinuousLinearMap.id ℝ E) x).fderiv

private theorem norm_fderiv_affineScale_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x₀ : E) {s : ℝ} (hs : 0 < s) (x : E) :
    ‖fderiv ℝ (fun z : E => x₀ + s • z) x‖ ≤ s := by
  rw [fderiv_affineScale, norm_smul, Real.norm_of_nonneg hs.le]
  exact mul_le_of_le_one_right hs.le ContinuousLinearMap.norm_id_le

private theorem abs_det_fderiv_affineScale {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x₀ : E) {s : ℝ} (hs : 0 < s) (x : E) :
    |(fderiv ℝ (fun z : E => x₀ + s • z) x).det| = s ^ Module.finrank ℝ E := by
  have h1 : fderiv ℝ (fun z : E => x₀ + s • z) x =
      (scaleCLE hs : E ≃L[ℝ] E).toContinuousLinearMap := by
    refine ContinuousLinearMap.ext fun v => ?_
    rw [fderiv_affineScale, smul_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearEquiv.coe_coe, scaleCLE_apply]
  rw [h1, ContinuousLinearMap.det, det_scaleCLE hs,
    abs_of_pos (pow_pos hs (Module.finrank ℝ E))]

private theorem map_volume_affineScale {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure E)] (x₀ : E) {s : ℝ} (hs : 0 < s) :
    (volume : Measure E).map (fun x : E => x₀ + s • x) =
      ENNReal.ofReal (s⁻¹ ^ Module.finrank ℝ E) • (volume : Measure E) := by
  change (volume : Measure E).map ((fun y : E => x₀ + y) ∘ (fun x => s • x)) = _
  rw [← Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_addHaar_smul volume hs.ne', Measure.map_smul _ (by fun_prop),
    (measurePreserving_add_left volume x₀).map_eq,
    inv_pow, abs_of_pos (by positivity)]

private theorem measurePreserving_affineScale {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure E)] (x₀ : E) {s : ℝ} (hs : 0 < s)
    (Ω Ω' : Opens E)
    (hΩ' : (Ω' : Set E) = (fun x => x₀ + s • x) ⁻¹' (Ω : Set E)) :
    MeasurePreserving (fun x : E => x₀ + s • x)
      (volume.restrict (Ω' : Set E))
      ((ENNReal.ofReal (s⁻¹ ^ Module.finrank ℝ E) • (volume : Measure E)).restrict
        (Ω : Set E)) := by
  have hT : Measurable (fun x : E => x₀ + s • x) := by fun_prop
  refine ⟨hT, ?_⟩
  ext A hA
  rw [Measure.map_apply hT hA, Measure.restrict_apply (hT hA),
    Measure.restrict_apply hA, hΩ', ← Set.preimage_inter,
    ← Measure.map_apply hT (hA.inter Ω.isOpen.measurableSet),
    map_volume_affineScale x₀ hs, smul_apply, smul_eq_mul]

private theorem setIntegral_affineScale {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure E)]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (x₀ : E) {s : ℝ} (hs : 0 < s) (Ω Ω' : Opens E)
    (hΩ' : (Ω' : Set E) = (fun x => x₀ + s • x) ⁻¹' (Ω : Set E))
    (f : E → F) :
    ∫ x in (Ω' : Set E), f (x₀ + s • x) =
      s⁻¹ ^ Module.finrank ℝ E • ∫ y in (Ω : Set E), f y := by
  have h1 := (measurePreserving_affineScale x₀ hs Ω Ω' hΩ').integral_comp
    (affineScaleHomeo x₀ hs).measurableEmbedding f
  rwa [Measure.restrict_smul, integral_smul_measure, ENNReal.toReal_ofReal (by positivity)] at h1

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

/-- Translation and positive dilation invariance of `InHomogeneousW1q`: if `F ∈ L^{1,q}(Ω)` and
`Ω' = {x | x₀ + s • x ∈ Ω}` with `s > 0`, then `x ↦ F (x₀ + s • x)` lies in `L^{1,q}(Ω')` with
seminorm `s ^ (1 - (Module.finrank ℝ E : ℝ) / q) * homogeneousW1qSeminorm Ω q F`. -/
theorem InHomogeneousW1q.comp_add_smul {Ω Ω' : Opens E} {q : ℝ} {F : E → ℝ}
    (hF : InHomogeneousW1q Ω q F) (x₀ : E) {s : ℝ} (hs : 0 < s)
    (hΩ' : (Ω' : Set E) = (fun x => x₀ + s • x) ⁻¹' (Ω : Set E)) :
    InHomogeneousW1q Ω' q (fun x => F (x₀ + s • x)) ∧
      homogeneousW1qSeminorm Ω' q (fun x => F (x₀ + s • x)) =
        s ^ (1 - (Module.finrank ℝ E : ℝ) / q) * homogeneousW1qSeminorm Ω q F := by
  obtain ⟨hq, hcF, g, hg_mem, hu⟩ := hF
  have hfact : Fact (1 ≤ ENNReal.ofReal q) := ⟨ENNReal.one_le_ofReal.2 hq⟩
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hq_top : ENNReal.ofReal q ≠ ⊤ := ENNReal.ofReal_ne_top
  let T : E → E := fun x => x₀ + s • x
  have hT_cont : Continuous T := by fun_prop
  have hT_diff : Differentiable ℝ T :=
    (differentiable_const x₀).add (differentiable_id.const_smul s)
  have hT_inj : Function.Injective T :=
    (add_right_injective x₀).comp (smul_right_injective E hs.ne')
  have hT_maps : MapsTo T Ω' Ω := fun x hx => by rwa [hΩ'] at hx
  let g' : E → E := fun x => s • g (T x)
  have hg'_mem : MemLp g' (ENNReal.ofReal q) (volume.restrict (Ω' : Set E)) := by
    have h1 : MemLp g (ENNReal.ofReal q)
        ((ENNReal.ofReal (s⁻¹ ^ Module.finrank ℝ E) • (volume : Measure E)).restrict
          (Ω : Set E)) := by
      rw [Measure.restrict_smul]
      exact hg_mem.smul_measure ENNReal.ofReal_ne_top
    exact (h1.comp_measurePreserving (measurePreserving_affineScale x₀ hs Ω Ω' hΩ')).const_smul s
  have h_all : ∀ (U' : Opens E),
      (U' : Set E) ⊆ Ω' → Bornology.IsBounded (U' : Set E) →
      ∃ _ : Fact (1 ≤ ENNReal.ofReal q), ∃ w : TauCeti.W1p volume U' (ENNReal.ofReal q),
        (TauCeti.W1p.value w =ᵐ[volume.restrict (U' : Set E)] fun x => F (T x)) ∧
        (TauCeti.W1p.gradient w =ᵐ[volume.restrict (U' : Set E)] g') := by
    intro U' hU'Ω' hU'b
    let U : Opens E := affineScaleOpens x₀ hs U'
    have hUΩ : (U : Set E) ⊆ Ω := by
      rintro _ ⟨x, hx, rfl⟩
      exact hT_maps (hU'Ω' hx)
    have hUb : Bornology.IsBounded (U : Set E) := isBounded_affineScaleOpens x₀ hs hU'b
    have hmapsU : MapsTo T U' U := fun x hx => ⟨x, hx, rfl⟩
    have hdet_pos : 0 < s ^ Module.finrank ℝ E := pow_pos hs _
    have hdet_le : ∀ x ∈ (U' : Set E), s ^ Module.finrank ℝ E ≤ |(fderiv ℝ T x).det| :=
      fun x _ => (abs_det_fderiv_affineScale x₀ hs x).ge
    obtain ⟨u, huv, hug⟩ := hu U hUΩ hUb
    let C_comp := TauCeti.W1p.compL (mu := volume) (U := U') (V := U) (p := ENNReal.ofReal q)
      T hq_top hT_diff.differentiableOn hT_inj.injOn hmapsU
      (fun x _ => norm_fderiv_affineScale_le x₀ hs x) hdet_pos hdet_le
    have hqmpU : QuasiMeasurePreserving T (volume.restrict (U' : Set E))
        (volume.restrict (U : Set E)) :=
      ⟨hT_cont.measurable.aemeasurable,
        Measure.absolutelyContinuous_of_le_smul
          (map_restrict_le_smul_restrict_of_differentiableOn volume U'.isOpen
            hT_diff.differentiableOn hT_inj.injOn hmapsU hdet_pos hdet_le)⟩
    refine ⟨hfact, C_comp u, ?_, ?_⟩
    · exact (TauCeti.W1p.value_compL_ae T hq_top hT_diff.differentiableOn hT_inj.injOn hmapsU
        (fun x _ => norm_fderiv_affineScale_le x₀ hs x) hdet_pos hdet_le u).trans
        (hqmpU.ae huv)
    · filter_upwards [TauCeti.W1p.gradient_compL_ae T hq_top hT_diff.differentiableOn hT_inj.injOn
        hmapsU (fun x _ => norm_fderiv_affineScale_le x₀ hs x) hdet_pos hdet_le u,
        hqmpU.ae hug] with x h1 h2
      rw [h1, fderiv_affineScale, map_smul, ContinuousLinearMap.adjoint_id,
        smul_apply, ContinuousLinearMap.id_apply, h2]
  have hW1q' : InHomogeneousW1q Ω' q (fun x => F (T x)) :=
    ⟨hq, hcF.comp hT_cont.continuousOn hT_maps, g', hg'_mem, fun U' hU'Ω' hU'b => by
      obtain ⟨_, w, hwv, hwg⟩ := h_all U' hU'Ω' hU'b
      exact ⟨w, hwv, hwg⟩⟩
  refine ⟨hW1q', ?_⟩
  rw [homogeneousW1qSeminorm_eq_of_ae_eq hW1q' h_all,
    homogeneousW1qSeminorm_eq_of_ae_eq ⟨hq, hcF, g, hg_mem, hu⟩
      fun U hUΩ hUb => ⟨hfact, hu U hUΩ hUb⟩]
  have hint_eq : ∫ x in (Ω' : Set E), ‖g' x‖ ^ q =
      s ^ (q - (Module.finrank ℝ E : ℝ)) * ∫ y in (Ω : Set E), ‖g y‖ ^ q := by
    have hpt : (fun x => ‖g' x‖ ^ q) = fun x => s ^ q * ‖g (T x)‖ ^ q := by
      ext x
      simp only [g', norm_smul, Real.norm_of_nonneg hs.le]
      exact Real.mul_rpow hs.le (norm_nonneg _)
    rw [hpt, integral_const_mul, setIntegral_affineScale x₀ hs Ω Ω' hΩ' (fun y => ‖g y‖ ^ q),
      smul_eq_mul, ← mul_assoc]
    congr 1
    rw [inv_pow, ← Real.rpow_natCast s (Module.finrank ℝ E), ← Real.rpow_neg hs.le,
      ← Real.rpow_add hs, ← sub_eq_add_neg]
  rw [hint_eq, Real.mul_rpow (Real.rpow_nonneg hs.le _)
    (setIntegral_nonneg Ω.isOpen.measurableSet fun _ _ => Real.rpow_nonneg (norm_nonneg _) q),
    ← Real.rpow_mul hs.le]
  congr 2
  field_simp

private theorem inHomogeneousW2p_comp_add_witness {Ω Ω' : Opens E} {p : ℝ}
    (hp : 1 ≤ p) {F : E → ℝ}
    {gradF : E → E} {hessF : E → TauCeti.IteratedGradient E 1}
    (hu : ∀ (U : Opens E), (U : Set E) ⊆ Ω → Bornology.IsBounded (U : Set E) →
      ∃ _ : Fact (1 ≤ ENNReal.ofReal p), ∃ u : TauCeti.Wkp volume U (ENNReal.ofReal p) 2,
        (TauCeti.Wkp.value 2 u =ᵐ[volume.restrict (U : Set E)] F) ∧
        (TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 u)
          =ᵐ[volume.restrict (U : Set E)] gradF) ∧
        (TauCeti.Wkp.iteratedGradient 1 u =ᵐ[volume.restrict (U : Set E)] hessF))
    (x₀ : E) (hΩ' : (Ω' : Set E) = (fun x => x₀ + x) ⁻¹' (Ω : Set E)) :
    ∀ (U' : Opens E), (U' : Set E) ⊆ Ω' → Bornology.IsBounded (U' : Set E) →
      ∃ _ : Fact (1 ≤ ENNReal.ofReal p), ∃ w : TauCeti.Wkp volume U' (ENNReal.ofReal p) 2,
        (TauCeti.Wkp.value 2 w =ᵐ[volume.restrict (U' : Set E)] fun x => F (x₀ + x)) ∧
        (TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 w)
          =ᵐ[volume.restrict (U' : Set E)] fun x => gradF (x₀ + x)) ∧
        (TauCeti.Wkp.iteratedGradient 1 w
          =ᵐ[volume.restrict (U' : Set E)] fun x => hessF (x₀ + x)) := by
  have hfact : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.2 hp⟩
  have hmp : MeasurePreserving (fun x : E => x₀ + x) volume volume :=
    measurePreserving_add_left volume x₀
  intro U' hU'Ω' hU'b
  let U : Opens E := ⟨(Homeomorph.addLeft x₀) '' (U' : Set E),
    (Homeomorph.addLeft x₀).isOpenMap _ U'.isOpen⟩
  have hUΩ : (U : Set E) ⊆ Ω := by
    rintro _ ⟨x, hx, rfl⟩; have hx' := hU'Ω' hx; rwa [hΩ'] at hx'
  have hUb : Bornology.IsBounded (U : Set E) :=
    (isometry_add_left x₀).lipschitzWith.isBounded_image hU'b
  have hmpU : MeasurePreserving (fun x : E => x₀ + x)
      (volume.restrict (U' : Set E)) (volume.restrict (U : Set E)) := by
    refine ⟨by fun_prop, ?_⟩
    ext A hA
    rw [Measure.map_apply (by fun_prop) hA,
      Measure.restrict_apply ((measurable_const_add x₀) hA), Measure.restrict_apply hA]
    have hpre : (fun x : E => x₀ + x) ⁻¹' (A ∩ U) =
        ((fun x : E => x₀ + x) ⁻¹' A) ∩ U' := by ext x; simp [U]
    rw [← hpre, ← Measure.map_apply (by fun_prop) (hA.inter U.isOpen.measurableSet), hmp.map_eq]
  obtain ⟨_, u, huv, hug, huh⟩ := hu U hUΩ hUb
  have hmapsU : MapsTo (fun x => (ContinuousLinearEquiv.refl ℝ E) x + x₀) U' U :=
    fun x hx => ⟨x, hx, add_comm _ _⟩
  have hd0 : TauCeti.HasWeakFDerivOn volume U' (fun x => F (x₀ + x))
      (fun x => innerSL ℝ (gradF (x₀ + x))) := by
    have hweak := TauCeti.Wkp.hasWeakFDerivOn_value (TauCeti.Wkp.lowerOrder 1 u)
    rw [TauCeti.Wkp.value_one, TauCeti.Wkp.value_lowerOrder_one] at hweak
    have h1 := ((hweak.congr_ae huv).congr_ae_deriv
      (hug.mono fun x hx => congrArg (innerSL ℝ) hx)).comp_continuousLinearEquiv_add
      (ContinuousLinearEquiv.refl ℝ E) x₀ hmapsU
    exact (h1.congr_ae (.of_eq (funext fun x => by simp [add_comm]))).congr_ae_deriv
      (.of_eq (funext fun x => ContinuousLinearMap.ext fun v => by simp [add_comm]))
  have hd1 : TauCeti.HasWeakFDerivOn volume U' (fun x => gradF (x₀ + x))
      (fun x => hessF (x₀ + x)) := by
    have h1 := (((TauCeti.Wkp.hasWeakFDerivOn_iteratedGradient 0 u).congr_ae hug).congr_ae_deriv
      huh).comp_continuousLinearEquiv_add (ContinuousLinearEquiv.refl ℝ E) x₀ hmapsU
    exact (h1.congr_ae (.of_eq (funext fun x => by simp [add_comm]))).congr_ae_deriv
      (.of_eq (funext fun x => ContinuousLinearMap.ext fun v => by simp [add_comm]))
  obtain ⟨w₁, hw₁v, hw₁g⟩ := TauCeti.W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn
    (((Lp.memLp (TauCeti.Wkp.value 2 u)).ae_eq huv).comp_measurePreserving hmpU)
    ((innerSL ℝ (E := E)).comp_memLp'
      (((Lp.memLp (TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 u))).ae_eq
        hug).comp_measurePreserving hmpU)) hd0
  set b := stdOrthonormalBasis ℝ E
  have h_ae_b : ∀ j, (fun x => innerSL ℝ (b j) (TauCeti.W1p.gradient w₁ x)) =ᵐ[
      volume.restrict (U' : Set E)] fun x => innerSL ℝ (b j) (gradF (x₀ + x)) := fun j => by
    filter_upwards [hw₁g] with x hx
    rw [hx, Function.comp_apply, innerSL_apply_apply, real_inner_comm _ (b j),
      InnerProductSpace.toDual_symm_apply, innerSL_apply_apply, real_inner_comm]
    exact (innerSL_apply_apply ℝ (b j) _).symm
  obtain ⟨w, hw⟩ := TauCeti.W1p.exists_lowerOrder_eq_of_forall_hasWeakLineDerivOn w₁ b fun i j => by
    have hcomp := (hd1.clm_comp (innerSL ℝ (b j))).hasWeakLineDerivOn (b i)
    have h_ae_inner : (fun x => inner ℝ (TauCeti.W1p.gradient w₁ x) (b j)) =ᵐ[
        volume.restrict (U' : Set E)] fun x => innerSL ℝ (b j) (gradF (x₀ + x)) := by
      filter_upwards [h_ae_b j] with x hx
      rw [← hx, innerSL_apply_apply, real_inner_comm]
    have hcol_mem : MemLp (fun x => hessF (x₀ + x) (b i)) (ENNReal.ofReal p)
        (volume.restrict (U' : Set E)) :=
      (ContinuousLinearMap.apply ℝ E (b i)).comp_memLp'
        (((Lp.memLp (TauCeti.Wkp.iteratedGradient 1 u)).ae_eq huh).comp_measurePreserving hmpU)
    refine ⟨(innerSL ℝ (b j)).compLp (hcol_mem.toLp _), ?_⟩
    refine (hcomp.congr_ae h_ae_inner.symm).congr_ae_deriv ?_
    filter_upwards [(innerSL ℝ (b j)).coeFn_compLp (hcol_mem.toLp _), hcol_mem.coeFn_toLp]
      with x h1 h2
    rw [h1, h2, innerSL_apply_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      real_inner_comm]
  refine ⟨hfact, w, ?_, ?_, ?_⟩
  · rw [TauCeti.Wkp.value_succ, hw,
      TauCeti.Wkp.value_one (w₁ : TauCeti.Wkp volume U' (ENNReal.ofReal p) 1)]
    exact hw₁v
  · rw [hw, TauCeti.Wkp.iteratedGradient_zero (w₁ : TauCeti.Wkp volume U' (ENNReal.ofReal p) 1)]
    filter_upwards [hw₁g] with x hx
    rw [hx]; exact LinearIsometryEquiv.symm_apply_apply _ _
  · filter_upwards [ae_all_iff.2 fun i => ae_all_iff.2 fun j => by
      have hline := ((TauCeti.Wkp.hasWeakFDerivOn_iteratedGradient 0 w).clm_comp
        (innerSL ℝ (b j))).hasWeakLineDerivOn (b i)
      rw [hw, TauCeti.Wkp.iteratedGradient_zero (w₁ : TauCeti.Wkp volume U' (ENNReal.ofReal p) 1)]
        at hline
      exact hline.ae_eq (((hd1.clm_comp (innerSL ℝ (b j))).hasWeakLineDerivOn (b i)).congr_ae
        (h_ae_b j).symm)] with x hx
    exact ContinuousLinearMap.coe_injective (b.toBasis.ext fun i =>
      InnerProductSpace.ext_inner_right_basis b.toBasis fun j => by
        have hij := hx i j
        simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply] at hij
        rw [real_inner_comm _ (b j), real_inner_comm _ (b j)] at hij
        exact hij)

private theorem inHomogeneousW2p_comp_smul_witness {Ω Ω' : Opens E} {p : ℝ}
    (hp : 1 ≤ p) {F : E → ℝ}
    {gradF : E → E} {hessF : E → TauCeti.IteratedGradient E 1}
    (hu : ∀ (U : Opens E), (U : Set E) ⊆ Ω → Bornology.IsBounded (U : Set E) →
      ∃ _ : Fact (1 ≤ ENNReal.ofReal p), ∃ u : TauCeti.Wkp volume U (ENNReal.ofReal p) 2,
        (TauCeti.Wkp.value 2 u =ᵐ[volume.restrict (U : Set E)] F) ∧
        (TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 u)
          =ᵐ[volume.restrict (U : Set E)] gradF) ∧
        (TauCeti.Wkp.iteratedGradient 1 u =ᵐ[volume.restrict (U : Set E)] hessF))
    {s : ℝ} (hs : 0 < s)
    (hΩ' : (Ω' : Set E) = (fun x => s • x) ⁻¹' (Ω : Set E)) :
    ∀ (U' : Opens E), (U' : Set E) ⊆ Ω' → Bornology.IsBounded (U' : Set E) →
      ∃ _ : Fact (1 ≤ ENNReal.ofReal p), ∃ w : TauCeti.Wkp volume U' (ENNReal.ofReal p) 2,
        (TauCeti.Wkp.value 2 w =ᵐ[volume.restrict (U' : Set E)] fun x => F (s • x)) ∧
        (TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 w)
          =ᵐ[volume.restrict (U' : Set E)] fun x => s • gradF (s • x)) ∧
        (TauCeti.Wkp.iteratedGradient 1 w
          =ᵐ[volume.restrict (U' : Set E)] fun x => s ^ 2 • hessF (s • x)) := by
  have hfact : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.2 hp⟩
  have hp_top : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  intro U' hU'Ω' hU'b
  let U : Opens E := affineScaleOpens 0 hs U'
  have hUΩ : (U : Set E) ⊆ Ω := by
    rintro _ ⟨x, hx, rfl⟩; have hx' := hU'Ω' hx; rw [hΩ'] at hx'
    simpa [affineScaleHomeo_apply] using hx'
  have hU'pre : (U' : Set E) = (scaleCLE hs) ⁻¹' (U : Set E) := by
    ext x; simp [U, affineScaleOpens, affineScaleHomeo_apply, smul_right_inj hs.ne']
  have hqmp : QuasiMeasurePreserving (scaleCLE hs)
      (volume.restrict (U' : Set E)) (volume.restrict (U : Set E)) := by
    have hdet0 : LinearMap.det
        (((scaleCLE hs : E ≃L[ℝ] E).toContinuousLinearMap) : E →ₗ[ℝ] E) ≠ 0 := by
      rw [det_scaleCLE hs]; exact (pow_pos hs _).ne'
    exact (Measure.ContinuousLinearMap.quasiMeasurePreserving volume
      (scaleCLE hs : E ≃L[ℝ] E).toContinuousLinearMap hdet0).restrict
      fun x hx => by rwa [hU'pre] at hx
  obtain ⟨_, u, huv, hug, huh⟩ := hu U hUΩ (isBounded_affineScaleOpens 0 hs hU'b)
  obtain ⟨w, hwv, hwh, _⟩ := TauCeti.Wkp.exists_value_ae_eq_comp_continuousLinearEquiv
    hp_top (scaleCLE hs) hU'pre u
  have hwv' : TauCeti.Wkp.value 2 w =ᵐ[volume.restrict (U' : Set E)]
      fun x => F (s • x) := hwv.trans (hqmp.ae huv)
  have hwg : TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 w) =ᵐ[
      volume.restrict (U' : Set E)] fun x => s • gradF (s • x) := by
    have hd1 : TauCeti.HasWeakFDerivOn volume U' (fun x => F (s • x))
        (fun x => innerSL ℝ (s • gradF (s • x))) := by
      have hweak := TauCeti.Wkp.hasWeakFDerivOn_value (TauCeti.Wkp.lowerOrder 1 u)
      rw [TauCeti.Wkp.value_one, TauCeti.Wkp.value_lowerOrder_one] at hweak
      have h1 := ((hweak.congr_ae huv).congr_ae_deriv
        (hug.mono fun x hx => congrArg (innerSL ℝ) hx)).comp_continuousLinearEquiv_add
        (scaleCLE hs) 0 fun x hx => by
          have : scaleCLE hs x ∈ (U : Set E) := by rwa [hU'pre] at hx
          simpa using this
      exact (h1.congr_ae (.of_eq (funext fun x => by simp))).congr_ae_deriv
        (.of_eq (funext fun x => ContinuousLinearMap.ext fun v => by
          simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply,
            ContinuousLinearEquiv.coe_apply, scaleCLE_apply, add_zero,
            inner_smul_left, inner_smul_right, RCLike.conj_to_real]))
    have hd2 : TauCeti.HasWeakFDerivOn volume U' (fun x => F (s • x))
        (fun x => innerSL ℝ (TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 w) x)) := by
      have hweak := TauCeti.Wkp.hasWeakFDerivOn_value (TauCeti.Wkp.lowerOrder 1 w)
      rw [TauCeti.Wkp.value_one, TauCeti.Wkp.value_lowerOrder_one] at hweak
      exact hweak.congr_ae hwv'
    filter_upwards [hd2.ae_eq hd1] with x hx
    exact (innerSL_inj (𝕜 := ℝ)).1 hx
  refine ⟨hfact, w, hwv', hwg, ?_⟩
  filter_upwards [hwh, hqmp.ae huh] with x h1 h2
  rw [h1, h2, adjoint_scaleCLE hs]
  refine ContinuousLinearMap.ext fun v => ?_
  simp [ContinuousLinearMap.comp_apply, smul_smul, sq]

/-- Translation and positive dilation invariance of `InHomogeneousW2p`: if `F ∈ L^{2,p}(Ω)` and
`Ω' = {x | x₀ + s • x ∈ Ω}` with `s > 0`, then `F' x = F (x₀ + s • x)` lies in `L^{2,p}(Ω')`,
its gradient on `Ω'` is `x ↦ s • homogeneousW2pGrad Ω F (x₀ + s • x)`, and its seminorm is
`s ^ (2 - (Module.finrank ℝ E : ℝ) / p) * homogeneousW2pSeminorm Ω p F`. -/
theorem InHomogeneousW2p.comp_add_smul {Ω Ω' : Opens E} {p : ℝ} {F : E → ℝ}
    (hF : InHomogeneousW2p Ω p F) (x₀ : E) {s : ℝ} (hs : 0 < s)
    (hΩ' : (Ω' : Set E) = (fun x => x₀ + s • x) ⁻¹' (Ω : Set E)) :
    InHomogeneousW2p Ω' p (fun x => F (x₀ + s • x)) ∧
      Set.EqOn (homogeneousW2pGrad Ω' (fun x => F (x₀ + s • x)))
        (fun x => s • homogeneousW2pGrad Ω F (x₀ + s • x)) Ω' ∧
      homogeneousW2pSeminorm Ω' p (fun x => F (x₀ + s • x)) =
        s ^ (2 - (Module.finrank ℝ E : ℝ) / p) * homogeneousW2pSeminorm Ω p F := by
  obtain ⟨hp, hcF, ⟨gradF, hessF⟩, hgc, hh_mem, hu⟩ := hF
  have hW2p : InHomogeneousW2p Ω p F := ⟨hp, hcF, ⟨gradF, hessF⟩, hgc, hh_mem, hu⟩
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  let Ω₁ : Opens E := ⟨(fun y => x₀ + y) ⁻¹' (Ω : Set E),
    Ω.isOpen.preimage (by fun_prop)⟩
  have hΩ'₁ : (Ω' : Set E) = (fun x => s • x) ⁻¹' (Ω₁ : Set E) := by
    ext x; simp [Ω₁, hΩ']
  have hu₂ := inHomogeneousW2p_comp_smul_witness hp
    (inHomogeneousW2p_comp_add_witness (Ω' := Ω₁) hp hu x₀ rfl) hs hΩ'₁
  let grad' : E → E := fun x => s • gradF (x₀ + s • x)
  let hess' : E → TauCeti.IteratedGradient E 1 := fun x => s ^ 2 • hessF (x₀ + s • x)
  have hmaps : MapsTo (fun x : E => x₀ + s • x) Ω' Ω := fun x hx => by rwa [hΩ'] at hx
  have hcT : Continuous (fun x : E => x₀ + s • x) :=
    continuous_const.add (continuous_const_smul s)
  have hgrad'_cont : ContinuousOn grad' Ω' :=
    (continuousOn_const (c := s)).smul (hgc.comp hcT.continuousOn hmaps)
  have hh'_mem : MemLp hess' (ENNReal.ofReal p) (volume.restrict (Ω' : Set E)) := by
    have h1 : MemLp hessF (ENNReal.ofReal p)
        ((ENNReal.ofReal (s⁻¹ ^ Module.finrank ℝ E) • (volume : Measure E)).restrict
          (Ω : Set E)) := by
      rw [Measure.restrict_smul]; exact hh_mem.smul_measure ENNReal.ofReal_ne_top
    exact (h1.comp_measurePreserving
      (measurePreserving_affineScale x₀ hs Ω Ω' hΩ')).const_smul (s ^ 2)
  have hW2p' : InHomogeneousW2p Ω' p (fun x => F (x₀ + s • x)) :=
    ⟨hp, hcF.comp hcT.continuousOn hmaps, ⟨grad', hess'⟩,
      ⟨hgrad'_cont, hh'_mem, hu₂⟩⟩
  have hgrad_orig : Set.EqOn (homogeneousW2pGrad Ω F) gradF Ω :=
    homogeneousW2pGrad_eqOn hW2p hgc fun U hUΩ hUb => by
      obtain ⟨hfact, u, hv, hg, _⟩ := hu U hUΩ hUb; exact ⟨hfact, u, hv, hg⟩
  have hgrad_new : Set.EqOn (homogeneousW2pGrad Ω' (fun x => F (x₀ + s • x))) grad' Ω' :=
    homogeneousW2pGrad_eqOn hW2p' hgrad'_cont fun U' hU'Ω' hU'b => by
      obtain ⟨hfact, w, hv, hg, _⟩ := hu₂ U' hU'Ω' hU'b; exact ⟨hfact, w, hv, hg⟩
  refine ⟨hW2p', fun x hx => ?_, ?_⟩
  · rw [hgrad_new hx]; dsimp only [grad']; rw [hgrad_orig (hmaps hx)]
  · rw [homogeneousW2pSeminorm_eq_of_ae_eq hW2p' fun U' hU'Ω' hU'b => by
          obtain ⟨hfact, w, hv, _, hh⟩ := hu₂ U' hU'Ω' hU'b; exact ⟨hfact, w, hv, hh⟩,
      homogeneousW2pSeminorm_eq_of_ae_eq hW2p fun U hUΩ hUb => by
        obtain ⟨hfact, u, hv, _, hh⟩ := hu U hUΩ hUb; exact ⟨hfact, u, hv, hh⟩]
    have hint_eq : ∫ x in (Ω' : Set E), ‖hess' x‖ ^ p =
        s ^ (2 * p - (Module.finrank ℝ E : ℝ)) * ∫ y in (Ω : Set E), ‖hessF y‖ ^ p := by
      have hpt : (fun x => ‖hess' x‖ ^ p) =
          fun x => s ^ (2 * p) * ‖hessF (x₀ + s • x)‖ ^ p := by
        ext x; simp only [hess']
        rw [norm_smul, Real.norm_of_nonneg (sq_nonneg s),
          Real.mul_rpow (sq_nonneg s) (norm_nonneg _), ← Real.rpow_two s,
          ← Real.rpow_mul hs.le, mul_comm (2 : ℝ) p]
      rw [hpt, integral_const_mul,
        setIntegral_affineScale x₀ hs Ω Ω' hΩ' (fun y => ‖hessF y‖ ^ p),
        smul_eq_mul, ← mul_assoc]
      congr 1
      rw [inv_pow, ← Real.rpow_natCast s (Module.finrank ℝ E), ← Real.rpow_neg hs.le,
        ← Real.rpow_add hs, ← sub_eq_add_neg]
    rw [hint_eq, Real.mul_rpow (Real.rpow_nonneg hs.le _)
      (setIntegral_nonneg Ω.isOpen.measurableSet fun _ _ => Real.rpow_nonneg (norm_nonneg _) p),
      ← Real.rpow_mul hs.le]
    congr 2; field_simp

end ScalingInvariance

/-! ### Section 4: Reference Unit Square and Unit Disc Geometry -/

section ReferenceDomains

/-- Linear isometry equivalence identifying `Planar = EuclideanSpace ℝ (Fin 2)` with
`WithLp 2 (ℝ × ℝ)`. -/
@[expose] def planarEquiv : Planar ≃ₗᵢ[ℝ] WithLp 2 (ℝ × ℝ) where
  toLinearEquiv :=
    { toFun := fun x => WithLp.toLp 2 (x 0, x 1)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun p => !₂[p.ofLp.1, p.ofLp.2]
      left_inv := fun x => by ext i; fin_cases i <;> rfl
      right_inv := fun _ => rfl }
  norm_map' := fun x => by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      WithLp.prod_norm_sq_eq_of_L2]
    simp [Fin.sum_univ_two]
    rfl

/-- First coordinate of `planarEquiv x` equals `x 0`. -/
@[simp]
theorem planarEquiv_fst (x : Planar) : (planarEquiv x).fst = x 0 :=
  rfl

/-- Second coordinate of `planarEquiv x` equals `x 1`. -/
@[simp]
theorem planarEquiv_snd (x : Planar) : (planarEquiv x).snd = x 1 :=
  rfl

/-- Open unit square `(-1/2, 1/2)^2` in `WithLp 2 (ℝ × ℝ)` realized as a `TauCeti` normal
cylinder. -/
def unitSquareProd : Opens (WithLp 2 (ℝ × ℝ)) :=
  ⟨TauCeti.normalCylinder (1 / 2) (1 / 2), TauCeti.isOpen_normalCylinder _ _⟩

/-- The preimage of `unitSquareProd` under `planarEquiv` is `openSquare 0 1`. -/
theorem preimage_unitSquareProd_eq_openSquare :
    planarEquiv ⁻¹' (unitSquareProd : Set (WithLp 2 (ℝ × ℝ))) =
      (openSquare 0 1 : Set Planar) := by
  ext x
  simp only [Set.mem_preimage, SetLike.mem_coe, unitSquareProd, Opens.coe_mk,
    TauCeti.mem_normalCylinder, Real.norm_eq_abs, abs_lt, mem_openSquare_iff,
    planarEquiv_fst, planarEquiv_snd, WithLp.ofLp_zero, Pi.zero_apply]
  constructor <;> rintro ⟨h1, h2, h3, h4⟩ <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- The preimage of `TauCeti.unitDisc` under `planarEquiv` is the open unit ball `Metric.ball 0 1`
in `Planar`. -/
theorem preimage_unitDisc_eq_ball :
    planarEquiv ⁻¹' (TauCeti.unitDisc : Set (WithLp 2 (ℝ × ℝ))) =
      Metric.ball 0 1 := by
  ext x
  simp [TauCeti.coe_unitDisc]

private def reflSignLIE (s₁ s₂ : ℝ) (hs₁ : s₁ ^ 2 = 1) (hs₂ : s₂ ^ 2 = 1) :
    WithLp 2 (ℝ × ℝ) ≃ₗᵢ[ℝ] WithLp 2 (ℝ × ℝ) where
  toLinearEquiv :=
    { toFun := fun p => WithLp.toLp 2 (s₁ * p.ofLp.1, s₂ * p.ofLp.2)
      map_add' := fun p q => by apply WithLp.ofLp_injective; ext <;> simp [mul_add]
      map_smul' := fun c p => by apply WithLp.ofLp_injective; ext <;> simp [mul_left_comm]
      invFun := fun p => WithLp.toLp 2 (s₁ * p.ofLp.1, s₂ * p.ofLp.2)
      left_inv := fun p => by
        apply WithLp.ofLp_injective
        ext
        · simp [← mul_assoc, ← sq, hs₁]
        · simp [← mul_assoc, ← sq, hs₂]
      right_inv := fun p => by
        apply WithLp.ofLp_injective
        ext
        · simp [← mul_assoc, ← sq, hs₁]
        · simp [← mul_assoc, ← sq, hs₂] }
  norm_map' := fun p => by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
    simp [mul_pow, hs₁, hs₂]

@[simp]
private theorem reflSignLIE_fst (s₁ s₂ : ℝ) (hs₁ : s₁ ^ 2 = 1) (hs₂ : s₂ ^ 2 = 1)
    (p : WithLp 2 (ℝ × ℝ)) :
    (reflSignLIE s₁ s₂ hs₁ hs₂ p).fst = s₁ * p.fst :=
  rfl

@[simp]
private theorem reflSignLIE_snd (s₁ s₂ : ℝ) (hs₁ : s₁ ^ 2 = 1) (hs₂ : s₂ ^ 2 = 1)
    (p : WithLp 2 (ℝ × ℝ)) :
    (reflSignLIE s₁ s₂ hs₁ hs₂ p).snd = s₂ * p.snd :=
  rfl

private def rot45LIE : WithLp 2 (ℝ × ℝ) ≃ₗᵢ[ℝ] WithLp 2 (ℝ × ℝ) where
  toLinearEquiv :=
    { toFun := fun p => WithLp.toLp 2
        ((p.ofLp.1 + p.ofLp.2) / Real.sqrt 2, (-p.ofLp.1 + p.ofLp.2) / Real.sqrt 2)
      map_add' := fun p q => by apply WithLp.ofLp_injective; ext <;> simp <;> ring
      map_smul' := fun c p => by apply WithLp.ofLp_injective; ext <;> simp <;> ring
      invFun := fun p => WithLp.toLp 2
        ((p.ofLp.1 - p.ofLp.2) / Real.sqrt 2, (p.ofLp.1 + p.ofLp.2) / Real.sqrt 2)
      left_inv := fun p => by
        have hs2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.2 (by norm_num)
        apply WithLp.ofLp_injective; ext <;> simp <;> field_simp <;>
          simp [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] <;> ring
      right_inv := fun p => by
        have hs2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.2 (by norm_num)
        apply WithLp.ofLp_injective; ext <;> simp <;> field_simp <;>
          simp [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] <;> ring }
  norm_map' := fun p => by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
    simp [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    ring

@[simp]
private theorem rot45LIE_symm_fst (p : WithLp 2 (ℝ × ℝ)) :
    (rot45LIE.symm p).fst = (p.fst - p.snd) / Real.sqrt 2 :=
  rfl

@[simp]
private theorem rot45LIE_symm_snd (p : WithLp 2 (ℝ × ℝ)) :
    (rot45LIE.symm p).snd = (p.fst + p.snd) / Real.sqrt 2 :=
  rfl

/-- The open unit square `(-1/2, 1/2)^2` in `WithLp 2 (ℝ × ℝ)` is a `1`-Lipschitz domain. -/
theorem isLipschitzDomainWith_unitSquareProd :
    (unitSquareProd : Set (WithLp 2 (ℝ × ℝ))).IsLipschitzDomainWith 1 := by
  rw [Set.isLipschitzDomainWith_iff]
  refine ⟨TauCeti.isOpen_normalCylinder _ _, fun x hx => ?_⟩
  have hcl : x ∈ closure (unitSquareProd : Set (WithLp 2 (ℝ × ℝ))) := frontier_subset_closure hx
  have hnot : x ∉ (unitSquareProd : Set (WithLp 2 (ℝ × ℝ))) := by
    have h2 := hx.2; dsimp [unitSquareProd] at h2
    rwa [(TauCeti.isOpen_normalCylinder (1 / 2) (1 / 2)).interior_eq] at h2
  have hbd : |x.fst| ≤ 1 / 2 ∧ |x.snd| ≤ 1 / 2 := by
    let B : Set (WithLp 2 (ℝ × ℝ)) :=
      ({z | -(1 / 2) ≤ z.fst} ∩ {z | z.fst ≤ 1 / 2}) ∩
        ({z | -(1 / 2) ≤ z.snd} ∩ {z | z.snd ≤ 1 / 2})
    have hsub : (unitSquareProd : Set (WithLp 2 (ℝ × ℝ))) ⊆ B := fun z hz => by
      simp only [unitSquareProd, Opens.coe_mk, TauCeti.mem_normalCylinder, Real.norm_eq_abs,
        abs_lt] at hz
      exact ⟨⟨hz.1.le, hz.2.1.le⟩, ⟨hz.2.2.1.le, hz.2.2.2.le⟩⟩
    have hf : Continuous fun z : WithLp 2 (ℝ × ℝ) => z.fst :=
      (WithLp.prod_continuous_ofLp 2 ℝ ℝ).fst
    have hs : Continuous fun z : WithLp 2 (ℝ × ℝ) => z.snd :=
      (WithLp.prod_continuous_ofLp 2 ℝ ℝ).snd
    have hxB :=
      (((isClosed_le continuous_const hf).inter (isClosed_le hf continuous_const)).inter
        ((isClosed_le continuous_const hs).inter (isClosed_le hs continuous_const)))
      |>.closure_subset_iff.2 hsub hcl
    exact ⟨abs_le.2 hxB.1, abs_le.2 hxB.2⟩
  have heq : |x.fst| = 1 / 2 ∨ |x.snd| = 1 / 2 := by
    simp only [unitSquareProd, Opens.coe_mk, TauCeti.mem_normalCylinder, Real.norm_eq_abs,
      abs_lt, not_and_or, not_lt] at hnot
    rcases hnot with h1 | h2 | h3 | h4
    · exact Or.inl (le_antisymm hbd.1 (by linarith [neg_abs_le x.fst]))
    · exact Or.inl (le_antisymm hbd.1 (h2.trans (le_abs_self x.fst)))
    · exact Or.inr (le_antisymm hbd.2 (by linarith [neg_abs_le x.snd]))
    · exact Or.inr (le_antisymm hbd.2 (h4.trans (le_abs_self x.snd)))
  let s₁ : ℝ := if x.fst ≤ 0 then 1 else -1
  let s₂ : ℝ := if x.snd ≤ 0 then 1 else -1
  have hs₁ : s₁ ^ 2 = 1 := by dsimp [s₁]; split_ifs <;> norm_num
  have hs₂ : s₂ ^ 2 = 1 := by dsimp [s₂]; split_ifs <;> norm_num
  let g := (reflSignLIE s₁ s₂ hs₁ hs₂).trans rot45LIE
  let e := g.toAffineIsometryEquiv.trans (AffineIsometryEquiv.vaddConst ℝ (-g x))
  set u₀ : ℝ := (g x).fst
  set v₀ : ℝ := (g x).snd
  set s2 : ℝ := Real.sqrt 2
  have hs2 : 0 < s2 := Real.sqrt_pos.2 (by norm_num)
  have hx1 : s₁ * x.fst = -|x.fst| := by
    dsimp [s₁]; split_ifs with h
    · rw [abs_of_nonpos h]; ring
    · rw [abs_of_pos (lt_of_not_ge h)]; ring
  have hx2 : s₂ * x.snd = -|x.snd| := by
    dsimp [s₂]; split_ifs with h
    · rw [abs_of_nonpos h]; ring
    · rw [abs_of_pos (lt_of_not_ge h)]; ring
  have hu_eq : u₀ = (-|x.fst| + -|x.snd|) / s2 := by
    simp [u₀, g, reflSignLIE, rot45LIE, hx1, hx2, s2]
  have hv_eq : v₀ = (|x.fst| - |x.snd|) / s2 := by
    simp [v₀, g, reflSignLIE, rot45LIE, hx1, hx2, s2]; ring
  have hu₀ : u₀ ≤ -1 / (2 * s2) := by
    have hdiv : -1 / (2 * s2) = (-1 / 2) / s2 := by ring
    rw [hu_eq, hdiv, div_le_div_iff_of_pos_right hs2]
    rcases heq with h1 | h2 <;> linarith [abs_nonneg x.fst, abs_nonneg x.snd]
  have hv₀ : |v₀| = 1 / s2 + u₀ := by
    rw [hv_eq, hu_eq, abs_div, abs_of_pos hs2]
    rcases heq with h1 | h2
    · rw [h1, abs_of_nonneg (by linarith [hbd.2])]; ring
    · rw [h2, abs_of_nonpos (by linarith [hbd.1])]; ring
  let φ : ℝ → ℝ := fun t => |v₀ + t| - 1 / s2 - u₀
  have hφlip : LipschitzWith 1 φ := LipschitzWith.of_dist_le_mul fun a b => by
    simp only [φ, Real.dist_eq, sub_sub_sub_cancel_right]
    have hsub : v₀ + a - (v₀ + b) = a - b := by ring
    rw [← hsub, NNReal.coe_one, one_mul]; exact abs_abs_sub_abs_le_abs_sub (v₀ + a) (v₀ + b)
  rw [Set.isLipschitzDomainAtWith_iff]
  refine ⟨e, φ, 1 / (4 * s2), 1 / (4 * s2), by simp [e],
    (Set.isLipschitzChartWith_iff ..).2 ⟨by positivity, by positivity, by simp [φ, hv₀], hφlip, ?_⟩⟩
  intro z hz
  simp only [TauCeti.mem_normalCylinder, Real.norm_eq_abs] at hz
  have hsymm : e.symm z = (reflSignLIE s₁ s₂ hs₁ hs₂) (rot45LIE.symm (g x + z)) := by
    rw [e.symm_apply_eq]; dsimp [e, g]
    simp only [map_add, LinearIsometryEquiv.symm_apply_apply,
      LinearIsometryEquiv.coe_toAffineIsometryEquiv, LinearIsometryEquiv.trans_apply]
    apply WithLp.ofLp_injective
    ext <;> simp [reflSignLIE, ← mul_assoc, ← sq, hs₁, hs₂] <;>
      simp [rot45LIE] <;> field_simp <;>
      simp [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] <;> ring
  have hmem_refl : ∀ w : WithLp 2 (ℝ × ℝ),
      reflSignLIE s₁ s₂ hs₁ hs₂ w ∈ (unitSquareProd : Set (WithLp 2 (ℝ × ℝ))) ↔
        w ∈ (unitSquareProd : Set (WithLp 2 (ℝ × ℝ))) := fun w => by
    simp only [unitSquareProd, Opens.coe_mk, TauCeti.mem_normalCylinder, Real.norm_eq_abs,
      reflSignLIE_fst, reflSignLIE_snd, abs_lt]
    have h1 : s₁ = 1 ∨ s₁ = -1 := by dsimp [s₁]; split_ifs <;> simp
    have h2 : s₂ = 1 ∨ s₂ = -1 := by dsimp [s₂]; split_ifs <;> simp
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [h1, h2] <;>
      constructor <;> rintro ⟨a, b, c, d⟩ <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  rw [hsymm, hmem_refl]
  set U : ℝ := u₀ + z.fst
  set V : ℝ := v₀ + z.snd
  have hU_lt : U < 1 / s2 - |V| := by
    have ha : 1 / s2 = 4 * (1 / (4 * s2)) := by field_simp
    have hb : -1 / (2 * s2) = -2 * (1 / (4 * s2)) := by field_simp; norm_num
    have hV : |V| ≤ |v₀| + |z.snd| := abs_add_le v₀ z.snd
    linarith [hz.1, hz.2.1, hz.2.2, hv₀, hu₀]
  have hs2_inv : (1 / 2) * s2 = 1 / s2 := by
    field_simp; exact Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  simp only [unitSquareProd, Opens.coe_mk, TauCeti.mem_normalCylinder, Real.norm_eq_abs,
    rot45LIE_symm_fst, rot45LIE_symm_snd, WithLp.add_fst, WithLp.add_snd, abs_lt]
  rw [div_lt_iff₀ hs2, div_lt_iff₀ hs2, lt_div_iff₀ hs2, lt_div_iff₀ hs2]
  constructor
  · rintro ⟨h1, _, h3, _⟩; dsimp [φ]
    rcases le_total 0 V with hV | hV
    · rw [abs_of_nonneg hV]; linarith
    · rw [abs_of_nonpos hV]; linarith
  · intro hφz; dsimp [φ] at hφz
    have habsV : -V ≤ |V| ∧ V ≤ |V| := ⟨neg_le_abs _, le_abs_self _⟩
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

end ReferenceDomains

end PaperLib.Analysis.Sobolev

end
