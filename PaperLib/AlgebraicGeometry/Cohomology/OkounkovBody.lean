/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.Cohomology.KollarBundleForm
public import PaperLib.Analysis.Complex.MultiTaylor
public import Mathlib.Data.DFinsupp.WellFounded
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace

import Mathlib.Analysis.Complex.Liouville

/-!
# Admissible Complete Flags, Canonical Flag Valuations, and Okounkov Bodies

This module constructs admissible complete flags of holomorphic submanifolds on complex manifolds,
trivialization-independent lexicographic flag valuations on global holomorphic sections of line
bundle powers, and the associated closed convex Okounkov bodies, together with canonical
constructions and sharpness witnesses on `PUnit` and complex projective space
`TauCeti.ComplexProjectiveSpace n`. All definitions and results are proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `AlgebraicGeometry.Kollar.IsHolomorphicSubmanifoldOfCodim`: predicate asserting that a subset of
  an `n`-dimensional complex manifold is locally cut out by the first `j` coordinates of a centered
  holomorphic chart.
* `AlgebraicGeometry.Kollar.AdmissibleFlag`: an admissible complete flag
  `X = Y₀ ⊇ Y₁ ⊇ ... ⊇ Yₙ = {point}` of closed connected holomorphic submanifolds equipped with a
  centered holomorphic slice chart `coord`.
* `AlgebraicGeometry.Kollar.localSectionFun`, `AlgebraicGeometry.Kollar.taylorSupport`,
  `AlgebraicGeometry.Kollar.flagValuation`: local coordinate representatives, Taylor supports, and
  the trivialization-independent lexicographic flag valuation on global holomorphic sections of
  `L.npow k`.
* `AlgebraicGeometry.Kollar.monicSections`, `AlgebraicGeometry.Kollar.okounkovSlice`,
  `AlgebraicGeometry.Kollar.okounkovBody`: normalized monic sections, degree-`k` valuation slices,
  and the closed convex Okounkov body `Δ_Y(L) ⊆ ℝⁿ`.
* `AlgebraicGeometry.Kollar.punitFlag`: canonical admissible complete flag on `PUnit` (`n = 0`).
* `AlgebraicGeometry.Kollar.hyperplaneBundle`, `AlgebraicGeometry.Kollar.coordSection`,
  `AlgebraicGeometry.Kollar.monomialSection`, `AlgebraicGeometry.Kollar.stdProjectiveFlag`:
  the hyperplane bundle `𝒪(1)` on `ComplexProjectiveSpace n`, homogeneous coordinate and monomial
  sections, and the standard linear projective flag at `[1 : 0 : ... : 0]`.

## Main results

* `AlgebraicGeometry.Kollar.taylorSupport_nonempty_iff`,
  `AlgebraicGeometry.Kollar.taylorSupport_min_eq`,
  `AlgebraicGeometry.Kollar.flagValuation_eq_some_iff`,
  `AlgebraicGeometry.Kollar.flagValuation_eq_none_iff`: trivialization independence and exact
  Taylor-coefficient characterizations of `flagValuation`.
* `AlgebraicGeometry.Kollar.flagValuation_zero`, `AlgebraicGeometry.Kollar.flagValuation_smul`,
  `AlgebraicGeometry.Kollar.monicSections_nonempty_of_mem_okounkovSlice`: vanishing, nonzero scalar
  invariance, and existence of normalized monic sections.
* `AlgebraicGeometry.Kollar.isClosed_okounkovBody`,
  `AlgebraicGeometry.Kollar.convex_okounkovBody`: closedness and convexity of `okounkovBody L Y`.
* `AlgebraicGeometry.Kollar.okounkovBody_trivial_punitFlag`: `Δ(𝒪) = Set.univ` on `PUnit`.
* `AlgebraicGeometry.Kollar.flagValuation_monomialSection`,
  `AlgebraicGeometry.Kollar.okounkovBody_hyperplaneBundle_one`,
  `AlgebraicGeometry.Kollar.okounkovBody_dual_hyperplaneBundle_one_eq_empty`: exact projective
  monomial valuations, `Δ(𝒪_{ℂℙ¹}(1)) = [0, 1]`, and dual-bundle sharpness `Δ(𝒪_{ℂℙ¹}(-1)) = ∅`.

## References

* R. Lazarsfeld and M. Mustață, *Convex bodies associated to linear series*, Ann. Sci. Éc. Norm.
  Supér. (4) **42** (2009), no. 5, 783–835, Sections 1–2.
* A. Okounkov, *Brunn–Minkowski inequality for multiplicities*, Invent. Math. **125** (1996),
  405–411.
* [R. Hartshorne, *Algebraic geometry*][har77] (1977), Graduate Texts in Mathematics **52**,
  Springer-Verlag, New York–Heidelberg, Ch. II, §§5, 7, ISBN 0-387-90244-9, MR463157.
* [R. Schneider, *Convex bodies: the Brunn–Minkowski theory*][schneider2014] (2014), 2nd ed.,
  Encyclopedia of Mathematics and its Applications **151**, Cambridge University Press,
  doi:10.1017/CBO9781139003858, ISBN 978-1-107-60101-7, Zbl 1287.52001.
* [W. Rudin, *Real and Complex Analysis*][rudin1987] (1987), 3rd ed., McGraw-Hill Book Company,
  Ch. 10, ISBN 0-07-100276-6.

## Tags

Okounkov body, admissible flag, flag valuation, holomorphic line bundle, complex projective space
-/

public section

noncomputable section

open Filter Finset Function Metric Set TopologicalSpace Topology
open scoped ContDiff Manifold

namespace AlgebraicGeometry.Kollar

/-! ### 1. Admissible complete flags of holomorphic submanifolds -/

section AdmissibleFlags

/-- A subset `S` of an `n`-dimensional complex manifold `X` is a holomorphic submanifold of complex
codimension `j` (`j ≤ n`) if near every point `y ∈ S` there is a centered holomorphic coordinate
chart `e` identifying `e.source ∩ S` with the slice `{x ∈ e.source | ∀ m < j, e x m = 0}`. -/
@[expose]
def IsHolomorphicSubmanifoldOfCodim {n : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Fin n → ℂ) X] (j : ℕ) (S : Set X) : Prop :=
  j ≤ n ∧ ∀ y ∈ S, ∃ e : OpenPartialHomeomorph X (Fin n → ℂ),
    y ∈ e.source ∧ e y = 0 ∧
    ContMDiffOn 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ∞ e e.source ∧
    ContMDiffOn 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ∞ e.symm e.target ∧
    e.source ∩ S = {x ∈ e.source | ∀ m : Fin n, m.val < j → e x m = 0}

/-- Defining formula for `AlgebraicGeometry.Kollar.IsHolomorphicSubmanifoldOfCodim`. -/
theorem isHolomorphicSubmanifoldOfCodim_def {n : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Fin n → ℂ) X] (j : ℕ) (S : Set X) :
    IsHolomorphicSubmanifoldOfCodim (n := n) j S ↔
      j ≤ n ∧ ∀ y ∈ S, ∃ e : OpenPartialHomeomorph X (Fin n → ℂ),
        y ∈ e.source ∧ e y = 0 ∧
        ContMDiffOn 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ∞ e e.source ∧
        ContMDiffOn 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ∞ e.symm e.target ∧
        e.source ∩ S = {x ∈ e.source | ∀ m : Fin n, m.val < j → e x m = 0} :=
  Iff.rfl

/-- An admissible complete flag of closed connected holomorphic submanifolds
`X = Y₀ ⊇ Y₁ ⊇ ... ⊇ Yₙ = {point}` on a complex `n`-manifold `X`, equipped with a centered
holomorphic slice chart `coord` around `point`. -/
@[ext]
structure AdmissibleFlag (n : ℕ) (X : Type*) [TopologicalSpace X]
    [ChartedSpace (Fin n → ℂ) X] where
  /-- Flag strata `Y_j` of complex codimension `j`, indexed from `0` to `n`. -/
  subvariety : Fin (n + 1) → Set X
  /-- Base point `Y_n = {point}` of the complete flag. -/
  point : X
  /-- Top stratum `Y_0` is all of `X`. -/
  subvariety_zero : subvariety 0 = Set.univ
  /-- Bottom stratum `Y_n` is the singleton `{point}`. -/
  subvariety_last : subvariety (Fin.last n) = {point}
  /-- Decreasing flag nesting `Y_i ⊇ Y_j` for `i ≤ j`. -/
  antitone : Antitone subvariety
  /-- Each stratum `Y_j` is closed in `X`. -/
  isClosed : ∀ j, IsClosed (subvariety j)
  /-- Each stratum `Y_j` is connected. -/
  isConnected : ∀ j, IsConnected (subvariety j)
  /-- Each stratum `Y_j` is a holomorphic submanifold of codimension `j`. -/
  isSubmanifold : ∀ j : Fin (n + 1), IsHolomorphicSubmanifoldOfCodim (n := n) j.val (subvariety j)
  /-- Centered holomorphic slice chart around `point`. -/
  coord : OpenPartialHomeomorph X (Fin n → ℂ)
  /-- `point` lies in the domain of `coord`. -/
  point_mem_coord : point ∈ coord.source
  /-- `coord` sends `point` to the origin `0 ∈ ℂⁿ`. -/
  coord_point : coord point = 0
  /-- `coord` is holomorphic on `coord.source`. -/
  contMDiffOn_coord : ContMDiffOn 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ∞ coord coord.source
  /-- `coord.symm` is holomorphic on `coord.target`. -/
  contMDiffOn_coord_symm :
    ContMDiffOn 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ∞ coord.symm coord.target
  /-- `coord` straightens every flag stratum `Y_j` into the first `j` coordinate equations. -/
  coord_slice : ∀ j : Fin (n + 1),
    coord.source ∩ subvariety j = {x ∈ coord.source | ∀ m : Fin n, m.val < j.val → coord x m = 0}

end AdmissibleFlags

/-! ### 2. Canonical flag valuations and Okounkov bodies -/

section FlagValuationAndBody

variable {n : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]

/-- Local coordinate representative `z ↦ s_i(Y.coord.symm z)` of a global holomorphic section `s`
of `L^{⊗ k}` in the trivialization `i : L.ι` and flag chart `Y.coord`. -/
@[expose]
def localSectionFun (L : HolomorphicLineBundle (Fin n → ℂ) X) (Y : AdmissibleFlag n X)
    (i : L.ι) (k : ℕ) (s : HolomorphicSection (L.npow k)) : (Fin n → ℂ) → ℂ :=
  fun z ↦ s.eval i (Y.coord.symm z)

/-- Defining formula for `AlgebraicGeometry.Kollar.localSectionFun`. -/
theorem localSectionFun_def (L : HolomorphicLineBundle (Fin n → ℂ) X) (Y : AdmissibleFlag n X)
    (i : L.ι) (k : ℕ) (s : HolomorphicSection (L.npow k)) (z : Fin n → ℂ) :
    localSectionFun L Y i k s z = s.eval i (Y.coord.symm z) := rfl

private lemma zero_mem_coord_target (Y : AdmissibleFlag n X) :
    (0 : Fin n → ℂ) ∈ Y.coord.target := by
  rw [← Y.coord_point]
  exact Y.coord.map_source Y.point_mem_coord

private lemma coord_symm_zero (Y : AdmissibleFlag n X) :
    Y.coord.symm 0 = Y.point := by
  rw [← Y.coord_point]
  exact Y.coord.left_inv Y.point_mem_coord

private lemma contMDiffAt_coord_symm_zero (Y : AdmissibleFlag n X) :
    ContMDiffAt 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ∞ Y.coord.symm 0 :=
  Y.contMDiffOn_coord_symm.contMDiffAt (Y.coord.open_target.mem_nhds (zero_mem_coord_target Y))

private lemma eventually_coord_symm_mem_cover (L : HolomorphicLineBundle (Fin n → ℂ) X)
    (Y : AdmissibleFlag n X) {i : L.ι} (hi : Y.point ∈ L.cover i) :
    ∀ᶠ z in 𝓝 (0 : Fin n → ℂ), Y.coord.symm z ∈ (L.cover i : Set X) := by
  let S : Set (Fin n → ℂ) := Y.coord.target ∩ Y.coord.symm ⁻¹' (L.cover i : Set X)
  have hS_open : IsOpen S :=
    Y.coord.continuousOn_symm.isOpen_inter_preimage Y.coord.open_target (L.cover i).isOpen
  have h0S : (0 : Fin n → ℂ) ∈ S :=
    ⟨zero_mem_coord_target Y,
      by simpa only [Set.mem_preimage, coord_symm_zero Y] using SetLike.mem_coe.mpr hi⟩
  filter_upwards [hS_open.mem_nhds h0S] with z hz
  exact hz.2

private lemma contDiffAt_localSectionFun
    (L : HolomorphicLineBundle (Fin n → ℂ) X)
    (Y : AdmissibleFlag n X) {i : L.ι} (hi : Y.point ∈ L.cover i) (k : ℕ)
    (s : HolomorphicSection (L.npow k)) :
    ContDiffAt ℂ ∞ (localSectionFun L Y i k s) 0 := by
  let g : X → ℂ := fun x ↦ by
    classical
    exact if hx : x ∈ (L.npow k).cover i then s.sec i ⟨x, hx⟩ else 0
  have hg_sub : (fun y : ((L.npow k).cover i : Opens X) ↦ g y.1) = s.sec i := by
    ext ⟨x, hx⟩
    classical
    exact dite_eq_left hx
  have hs_at : ContMDiffAt 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ) ∞ g Y.point := by
    have hsub : ContMDiffAt 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ) ∞ (s.sec i) ⟨Y.point, hi⟩ :=
      (s.holomorphic i).contMDiffAt
    have h1 : ContMDiffAt 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ) ∞
        (fun y : ((L.npow k).cover i : Opens X) ↦ g y) ⟨Y.point, hi⟩ := by
      rw [hg_sub]
      exact hsub
    exact contMDiffAt_subtype_iff.mp h1
  have hs_at0 : ContMDiffAt 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ) ∞ g (Y.coord.symm 0) := by
    rw [coord_symm_zero Y]; exact hs_at
  have hcd : ContDiffAt ℂ ∞ (fun z ↦ g (Y.coord.symm z)) 0 :=
    contMDiffAt_iff_contDiffAt.mp (hs_at0.comp 0 (contMDiffAt_coord_symm_zero Y))
  refine hcd.congr_of_eventuallyEq ?_
  filter_upwards [eventually_coord_symm_mem_cover L Y hi] with z hz
  dsimp only [localSectionFun, g]
  have hmem : Y.coord.symm z ∈ (L.npow k).cover i := SetLike.mem_coe.mp hz
  rw [s.eval_of_mem i hmem]
  classical
  change s.sec i ⟨Y.coord.symm z, hmem⟩ =
    if hx : Y.coord.symm z ∈ (L.npow k).cover i then s.sec i ⟨Y.coord.symm z, hx⟩ else 0
  rw [dite_eq_left hmem]

private lemma contDiffAt_cocycle_chart
    (L : HolomorphicLineBundle (Fin n → ℂ) X)
    (Y : AdmissibleFlag n X) {i₁ i₂ : L.ι} (hi₁ : Y.point ∈ L.cover i₁)
    (hi₂ : Y.point ∈ L.cover i₂) (k : ℕ) :
    ContDiffAt ℂ ∞ (fun z ↦ (L.npow k).cocycle i₁ i₂ (Y.coord.symm z)) 0 := by
  let O : Opens X := L.cover i₁ ⊓ L.cover i₂
  have h0O : Y.point ∈ O := ⟨hi₁, hi₂⟩
  have hcoc : ContMDiffAt 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ) ∞
      (fun x : O ↦ (L.npow k).cocycle i₁ i₂ x.1) ⟨Y.point, h0O⟩ :=
    ((L.npow k).holomorphic_cocycle i₁ i₂).contMDiffAt
  have hcoe : ContMDiffAt 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ) ∞
      (fun x : X ↦ (L.npow k).cocycle i₁ i₂ x) Y.point :=
    contMDiffAt_subtype_iff.mp hcoc
  have hcoe0 : ContMDiffAt 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ) ∞
      (fun x : X ↦ (L.npow k).cocycle i₁ i₂ x) (Y.coord.symm 0) := by
    rw [coord_symm_zero Y]; exact hcoe
  exact contMDiffAt_iff_contDiffAt.mp (hcoe0.comp 0 (contMDiffAt_coord_symm_zero Y))

private lemma localSectionFun_compat_nhds (L : HolomorphicLineBundle (Fin n → ℂ) X)
    (Y : AdmissibleFlag n X) {i₁ i₂ : L.ι} (hi₁ : Y.point ∈ L.cover i₁)
    (hi₂ : Y.point ∈ L.cover i₂) (k : ℕ) (s : HolomorphicSection (L.npow k)) :
    localSectionFun L Y i₁ k s =ᶠ[𝓝 0]
      fun z ↦ (L.npow k).cocycle i₁ i₂ (Y.coord.symm z) * localSectionFun L Y i₂ k s z := by
  filter_upwards [eventually_coord_symm_mem_cover L Y hi₁,
    eventually_coord_symm_mem_cover L Y hi₂] with z hz₁ hz₂
  have hz₁' : Y.coord.symm z ∈ (L.npow k).cover i₁ := SetLike.mem_coe.mp hz₁
  have hz₂' : Y.coord.symm z ∈ (L.npow k).cover i₂ := SetLike.mem_coe.mp hz₂
  simp only [localSectionFun, s.eval_of_mem i₁ hz₁', s.eval_of_mem i₂ hz₂']
  exact s.compat i₁ i₂ (Y.coord.symm z) hz₁' hz₂'

/-- The Taylor support `{α : Lex (Fin n → ℕ) | multiTaylorCoeff (localSectionFun L Y i k s)
(ofLex α) ≠ 0}` of a global holomorphic section `s` in trivialization `i`. -/
@[expose]
def taylorSupport (L : HolomorphicLineBundle (Fin n → ℂ) X) (Y : AdmissibleFlag n X)
    (i : L.ι) (k : ℕ) (s : HolomorphicSection (L.npow k)) : Set (Lex (Fin n → ℕ)) :=
  {α | Complex.multiTaylorCoeff (localSectionFun L Y i k s) (ofLex α) ≠ 0}

/-- Membership in `AlgebraicGeometry.Kollar.taylorSupport`. -/
@[simp]
theorem mem_taylorSupport_iff (L : HolomorphicLineBundle (Fin n → ℂ) X) (Y : AdmissibleFlag n X)
    (i : L.ι) (k : ℕ) (s : HolomorphicSection (L.npow k)) (α : Lex (Fin n → ℕ)) :
    α ∈ taylorSupport L Y i k s ↔
      Complex.multiTaylorCoeff (localSectionFun L Y i k s) (ofLex α) ≠ 0 :=
  Iff.rfl

private lemma taylorSupport_subset_of_mem_cover
    (L : HolomorphicLineBundle (Fin n → ℂ) X)
    (Y : AdmissibleFlag n X) {i₁ i₂ : L.ι} (hi₁ : Y.point ∈ L.cover i₁)
    (hi₂ : Y.point ∈ L.cover i₂) (k : ℕ) (s : HolomorphicSection (L.npow k))
    (hne : (taylorSupport L Y i₂ k s).Nonempty) :
    wellFounded_lt.min (taylorSupport L Y i₂ k s) hne ∈ taylorSupport L Y i₁ k s ∧
      ∀ β ∈ taylorSupport L Y i₁ k s,
        ¬β < wellFounded_lt.min (taylorSupport L Y i₂ k s) hne := by
  let α₀ := wellFounded_lt.min (taylorSupport L Y i₂ k s) hne
  have hα₀_mem : Complex.multiTaylorCoeff (localSectionFun L Y i₂ k s) (ofLex α₀) ≠ 0 :=
    wellFounded_lt.min_mem (taylorSupport L Y i₂ k s) hne
  have hmin : ∀ β < α₀,
      Complex.multiTaylorCoeff (localSectionFun L Y i₂ k s) (ofLex β) = 0 := fun β hβ ↦ by
    by_contra hne0
    exact wellFounded_lt.not_lt_min (taylorSupport L Y i₂ k s) hne0 hβ
  let u : (Fin n → ℂ) → ℂ := fun z ↦ (L.npow k).cocycle i₁ i₂ (Y.coord.symm z)
  have hu : ContDiffAt ℂ ∞ u 0 := contDiffAt_cocycle_chart L Y hi₁ hi₂ k
  have hf : ContDiffAt ℂ ∞ (localSectionFun L Y i₂ k s) 0 :=
    contDiffAt_localSectionFun L Y hi₂ k s
  have hu0 : u 0 ≠ 0 := by
    dsimp only [u]; rw [coord_symm_zero Y]; exact (L.npow k).cocycle_ne_zero i₁ i₂ Y.point hi₁ hi₂
  have hlex := Complex.multiTaylorCoeff_mul_lexMin_ne_zero hu hf hu0 hα₀_mem hmin
  have heq := localSectionFun_compat_nhds L Y hi₁ hi₂ k s
  refine ⟨?_, fun β hβ hblt ↦ ?_⟩
  · rw [mem_taylorSupport_iff, Complex.multiTaylorCoeff_congr_nhds heq]; exact hlex.2.1
  · rw [mem_taylorSupport_iff, Complex.multiTaylorCoeff_congr_nhds heq] at hβ
    exact hβ (hlex.2.2 β hblt)

/-- Nonemptiness of the Taylor support of `s` at `Y.point` is independent of the choice of
trivializing open containing `Y.point`. -/
theorem taylorSupport_nonempty_iff
    (L : HolomorphicLineBundle (Fin n → ℂ) X) (Y : AdmissibleFlag n X)
    {i₁ i₂ : L.ι} (hi₁ : Y.point ∈ L.cover i₁) (hi₂ : Y.point ∈ L.cover i₂)
    (k : ℕ) (s : HolomorphicSection (L.npow k)) :
    (taylorSupport L Y i₁ k s).Nonempty ↔ (taylorSupport L Y i₂ k s).Nonempty :=
  ⟨fun h₁ ↦ ⟨_, (taylorSupport_subset_of_mem_cover L Y hi₂ hi₁ k s h₁).1⟩,
    fun h₂ ↦ ⟨_, (taylorSupport_subset_of_mem_cover L Y hi₁ hi₂ k s h₂).1⟩⟩

/-- The lexicographic minimum of `taylorSupport L Y i k s` is independent of the choice of
trivialization `i` containing `Y.point`. -/
theorem taylorSupport_min_eq
    (L : HolomorphicLineBundle (Fin n → ℂ) X) (Y : AdmissibleFlag n X)
    {i₁ i₂ : L.ι} (hi₁ : Y.point ∈ L.cover i₁) (hi₂ : Y.point ∈ L.cover i₂)
    (k : ℕ) (s : HolomorphicSection (L.npow k))
    (h₁ : (taylorSupport L Y i₁ k s).Nonempty)
    (h₂ : (taylorSupport L Y i₂ k s).Nonempty) :
    wellFounded_lt.min (taylorSupport L Y i₁ k s) h₁ =
      wellFounded_lt.min (taylorSupport L Y i₂ k s) h₂ := by
  have hcov := taylorSupport_subset_of_mem_cover L Y hi₁ hi₂ k s h₂
  exact wellFounded_lt.min_eq_of_forall_not_lt hcov.1 hcov.2

/-- Canonical lexicographic flag valuation `ν_Y(s) : Option (Fin n → ℕ)` of a global holomorphic
section `s` of `L^{⊗ k}`, returning `none` when `s` vanishes to infinite order at `Y.point` and
`some (ofLex (min (taylorSupport L Y i₀ k s)))` otherwise. -/
@[expose]
def flagValuation (L : HolomorphicLineBundle (Fin n → ℂ) X) (Y : AdmissibleFlag n X)
    (k : ℕ) (s : HolomorphicSection (L.npow k)) : Option (Fin n → ℕ) := by
  classical
  let i₀ := (L.exists_mem_cover Y.point).choose
  exact if h : (taylorSupport L Y i₀ k s).Nonempty then
    some (ofLex (wellFounded_lt.min (taylorSupport L Y i₀ k s) h)) else none

/-- Defining formula for `AlgebraicGeometry.Kollar.flagValuation` via the chosen cover index. -/
theorem flagValuation_def (L : HolomorphicLineBundle (Fin n → ℂ) X) (Y : AdmissibleFlag n X)
    (k : ℕ) (s : HolomorphicSection (L.npow k)) :
    flagValuation L Y k s =
      let i₀ := (L.exists_mem_cover Y.point).choose
      by
        classical
        exact if h : (taylorSupport L Y i₀ k s).Nonempty then
          some (ofLex (wellFounded_lt.min (taylorSupport L Y i₀ k s) h)) else none := by
  classical
  rfl

/-- Characterization of `flagValuation L Y k s = some α` in ANY trivializing open `L.cover i`
containing `Y.point`. -/
theorem flagValuation_eq_some_iff
    (L : HolomorphicLineBundle (Fin n → ℂ) X) (Y : AdmissibleFlag n X)
    {i : L.ι} (hi : Y.point ∈ L.cover i) (k : ℕ) (s : HolomorphicSection (L.npow k))
    (α : Fin n → ℕ) :
    flagValuation L Y k s = some α ↔
      Complex.multiTaylorCoeff (localSectionFun L Y i k s) α ≠ 0 ∧
        ∀ β : Fin n → ℕ, toLex β < toLex α →
          Complex.multiTaylorCoeff (localSectionFun L Y i k s) β = 0 := by
  classical
  let i₀ := (L.exists_mem_cover Y.point).choose
  have hi₀ : Y.point ∈ L.cover i₀ := (L.exists_mem_cover Y.point).choose_spec
  rw [flagValuation_def]; dsimp only
  constructor
  · intro hval
    by_cases hne : (taylorSupport L Y i₀ k s).Nonempty
    · rw [dite_eq_left hne] at hval; simp only [Option.some.injEq] at hval
      have hne_i : (taylorSupport L Y i k s).Nonempty :=
        (taylorSupport_nonempty_iff L Y hi₀ hi k s).mp hne
      have hmin_eq : wellFounded_lt.min (taylorSupport L Y i k s) hne_i = toLex α := by
        rw [← taylorSupport_min_eq L Y hi₀ hi k s hne hne_i, ← hval]; rfl
      refine ⟨?_, fun β hβ ↦ ?_⟩
      · exact (mem_taylorSupport_iff L Y i k s (toLex α)).mp
          (hmin_eq ▸ wellFounded_lt.min_mem (taylorSupport L Y i k s) hne_i)
      · by_contra hne0
        have hmem := (mem_taylorSupport_iff L Y i k s (toLex β)).mpr hne0
        exact wellFounded_lt.not_lt_min (taylorSupport L Y i k s) hmem (hmin_eq ▸ hβ)
    · rw [dite_eq_right hne] at hval; cases hval
  · rintro ⟨hα, hlt⟩
    have hne_i : (taylorSupport L Y i k s).Nonempty :=
      ⟨toLex α, (mem_taylorSupport_iff L Y i k s (toLex α)).mpr hα⟩
    have hne_i₀ : (taylorSupport L Y i₀ k s).Nonempty :=
      (taylorSupport_nonempty_iff L Y hi₀ hi k s).mpr hne_i
    rw [dite_eq_left hne_i₀]
    have hmin_i : wellFounded_lt.min (taylorSupport L Y i k s) hne_i = toLex α :=
      wellFounded_lt.min_eq_of_forall_not_lt
        ((mem_taylorSupport_iff L Y i k s (toLex α)).mpr hα) fun β hβ hblt ↦
          hβ (hlt (ofLex β) hblt)
    rw [taylorSupport_min_eq L Y hi₀ hi k s hne_i₀ hne_i, hmin_i]; rfl

/-- Characterization of `flagValuation L Y k s = none` in any trivializing open containing
`Y.point`. -/
theorem flagValuation_eq_none_iff
    (L : HolomorphicLineBundle (Fin n → ℂ) X) (Y : AdmissibleFlag n X)
    {i : L.ι} (hi : Y.point ∈ L.cover i) (k : ℕ) (s : HolomorphicSection (L.npow k)) :
    flagValuation L Y k s = none ↔
      ∀ β : Fin n → ℕ, Complex.multiTaylorCoeff (localSectionFun L Y i k s) β = 0 := by
  classical
  let i₀ := (L.exists_mem_cover Y.point).choose
  have hi₀ : Y.point ∈ L.cover i₀ := (L.exists_mem_cover Y.point).choose_spec
  rw [flagValuation_def]; dsimp only
  by_cases hne : (taylorSupport L Y i₀ k s).Nonempty
  · rw [dite_eq_left hne]; simp only [reduceCtorEq, false_iff, not_forall]
    obtain ⟨α, hα⟩ := (taylorSupport_nonempty_iff L Y hi₀ hi k s).mp hne
    exact ⟨ofLex α, (mem_taylorSupport_iff L Y i k s α).mp hα⟩
  · rw [dite_eq_right hne]; simp only [true_iff]
    intro β; by_contra hne0
    exact hne ((taylorSupport_nonempty_iff L Y hi₀ hi k s).mpr
      ⟨toLex β, (mem_taylorSupport_iff L Y i k s (toLex β)).mpr hne0⟩)

private lemma localSectionFun_smul_nhds
    (L : HolomorphicLineBundle (Fin n → ℂ) X) (Y : AdmissibleFlag n X) {i : L.ι}
    (hi : Y.point ∈ L.cover i) (k : ℕ) (c : ℂ) (s : HolomorphicSection (L.npow k)) :
    localSectionFun L Y i k (c • s) =ᶠ[𝓝 0] c • localSectionFun L Y i k s := by
  filter_upwards [eventually_coord_symm_mem_cover L Y hi] with z hz
  have hz_mem : Y.coord.symm z ∈ (L.npow k).cover i := SetLike.mem_coe.mp hz
  simp only [localSectionFun, Pi.smul_apply, smul_eq_mul, (c • s).eval_of_mem i hz_mem,
    s.eval_of_mem i hz_mem]
  rfl

/-- The zero section has `flagValuation = none`. -/
@[simp]
theorem flagValuation_zero
    (L : HolomorphicLineBundle (Fin n → ℂ) X) (Y : AdmissibleFlag n X)
    (k : ℕ) : flagValuation L Y k (0 : HolomorphicSection (L.npow k)) = none := by
  obtain ⟨i, hi⟩ := L.exists_mem_cover Y.point
  refine (flagValuation_eq_none_iff L Y hi k 0).mpr fun β ↦ ?_
  have heq : localSectionFun L Y i k (0 : HolomorphicSection (L.npow k)) =ᶠ[𝓝 0] 0 := by
    filter_upwards [eventually_coord_symm_mem_cover L Y hi] with z hz
    have hz_mem : Y.coord.symm z ∈ (L.npow k).cover i := SetLike.mem_coe.mp hz
    simp only [localSectionFun, (0 : HolomorphicSection (L.npow k)).eval_of_mem i hz_mem]
    rfl
  rw [Complex.multiTaylorCoeff_congr_nhds heq, Complex.multiTaylorCoeff_zero]

/-- Scaling a global section by a nonzero complex constant leaves its flag valuation unchanged. -/
@[simp]
theorem flagValuation_smul
    (L : HolomorphicLineBundle (Fin n → ℂ) X) (Y : AdmissibleFlag n X)
    (k : ℕ) {c : ℂ} (hc : c ≠ 0) (s : HolomorphicSection (L.npow k)) :
    flagValuation L Y k (c • s) = flagValuation L Y k s := by
  obtain ⟨i, hi⟩ := L.exists_mem_cover Y.point
  have hfun := localSectionFun_smul_nhds L Y hi k c s
  cases hval : flagValuation L Y k s with
  | none =>
    have h0 := (flagValuation_eq_none_iff L Y hi k s).mp hval
    refine (flagValuation_eq_none_iff L Y hi k (c • s)).mpr fun β ↦ ?_
    rw [Complex.multiTaylorCoeff_congr_nhds hfun, Complex.multiTaylorCoeff_smul, h0 β, mul_zero]
  | some α =>
    obtain ⟨hα, hlt⟩ := (flagValuation_eq_some_iff L Y hi k s α).mp hval
    refine (flagValuation_eq_some_iff L Y hi k (c • s) α).mpr ⟨?_, fun β hβ ↦ ?_⟩
    · rw [Complex.multiTaylorCoeff_congr_nhds hfun, Complex.multiTaylorCoeff_smul]
      exact mul_ne_zero hc hα
    · rw [Complex.multiTaylorCoeff_congr_nhds hfun, Complex.multiTaylorCoeff_smul,
        hlt β hβ, mul_zero]

/-- Global holomorphic sections of `L^{⊗ k}` with valuation `α` and normalized leading Taylor
coefficient `1` in trivialization `i₀`. -/
@[expose]
def monicSections (L : HolomorphicLineBundle (Fin n → ℂ) X) (Y : AdmissibleFlag n X)
    {i₀ : L.ι} (_hi₀ : Y.point ∈ L.cover i₀) (k : ℕ) (α : Fin n → ℕ) :
    Set (HolomorphicSection (L.npow k)) :=
  {s | flagValuation L Y k s = some α ∧
    Complex.multiTaylorCoeff (localSectionFun L Y i₀ k s) α = 1}

/-- Membership characterization for `AlgebraicGeometry.Kollar.monicSections`. -/
@[simp]
theorem mem_monicSections_iff (L : HolomorphicLineBundle (Fin n → ℂ) X) (Y : AdmissibleFlag n X)
    {i₀ : L.ι} (hi₀ : Y.point ∈ L.cover i₀) (k : ℕ) (α : Fin n → ℕ)
    (s : HolomorphicSection (L.npow k)) :
    s ∈ monicSections L Y hi₀ k α ↔
      flagValuation L Y k s = some α ∧
        Complex.multiTaylorCoeff (localSectionFun L Y i₀ k s) α = 1 :=
  Iff.rfl

/-- The degree-`k` valuation slice `okounkovSlice L Y k ⊆ ℕⁿ`, consisting of all finite flag
valuations realized by global holomorphic sections of `L^{⊗ k}`. -/
@[expose]
def okounkovSlice (L : HolomorphicLineBundle (Fin n → ℂ) X) (Y : AdmissibleFlag n X) (k : ℕ) :
    Set (Fin n → ℕ) :=
  {α | ∃ s : HolomorphicSection (L.npow k), flagValuation L Y k s = some α}

/-- Membership characterization for `AlgebraicGeometry.Kollar.okounkovSlice`. -/
@[simp]
theorem mem_okounkovSlice_iff (L : HolomorphicLineBundle (Fin n → ℂ) X) (Y : AdmissibleFlag n X)
    (k : ℕ) (α : Fin n → ℕ) :
    α ∈ okounkovSlice L Y k ↔
      ∃ s : HolomorphicSection (L.npow k), flagValuation L Y k s = some α :=
  Iff.rfl

/-- Every valuation in `okounkovSlice L Y k` is realized by a section normalized to leading Taylor
coefficient `1` in any trivialization `i₀` containing `Y.point`. -/
theorem monicSections_nonempty_of_mem_okounkovSlice
    (L : HolomorphicLineBundle (Fin n → ℂ) X) (Y : AdmissibleFlag n X)
    {i₀ : L.ι} (hi₀ : Y.point ∈ L.cover i₀) (k : ℕ) {α : Fin n → ℕ}
    (hα : α ∈ okounkovSlice L Y k) :
    (monicSections L Y hi₀ k α).Nonempty := by
  obtain ⟨s, hs⟩ := hα
  have hc : Complex.multiTaylorCoeff (localSectionFun L Y i₀ k s) α ≠ 0 :=
    ((flagValuation_eq_some_iff L Y hi₀ k s α).mp hs).1
  let c := (Complex.multiTaylorCoeff (localSectionFun L Y i₀ k s) α)⁻¹
  refine ⟨c • s, ?_⟩
  rw [mem_monicSections_iff, flagValuation_smul L Y k (inv_ne_zero hc) s]
  refine ⟨hs, ?_⟩
  have hfun := localSectionFun_smul_nhds L Y hi₀ k c s
  rw [Complex.multiTaylorCoeff_congr_nhds hfun, Complex.multiTaylorCoeff_smul]
  exact inv_mul_cancel₀ hc

/-- The Okounkov body `Δ_Y(L) ⊆ ℝⁿ` of a holomorphic line bundle `L` with respect to an admissible
complete flag `Y`, defined as the closed convex hull of the rescaled valuation slices
`α / k` for `1 ≤ k`. -/
@[expose]
def okounkovBody (L : HolomorphicLineBundle (Fin n → ℂ) X) (Y : AdmissibleFlag n X) :
    Set (Fin n → ℝ) :=
  closure (convexHull ℝ
    (⋃ (k : ℕ) (_ : 1 ≤ k), (fun α : Fin n → ℕ ↦ fun m ↦ (α m : ℝ) / (k : ℝ)) ''
      okounkovSlice L Y k))

/-- Defining formula for `AlgebraicGeometry.Kollar.okounkovBody`. -/
theorem okounkovBody_def (L : HolomorphicLineBundle (Fin n → ℂ) X) (Y : AdmissibleFlag n X) :
    okounkovBody L Y =
      closure (convexHull ℝ
        (⋃ (k : ℕ) (_ : 1 ≤ k), (fun α : Fin n → ℕ ↦ fun m ↦ (α m : ℝ) / (k : ℝ)) ''
          okounkovSlice L Y k)) := rfl

/-- Every Okounkov body `okounkovBody L Y` is closed in `Fin n → ℝ`. -/
theorem isClosed_okounkovBody (L : HolomorphicLineBundle (Fin n → ℂ) X) (Y : AdmissibleFlag n X) :
    IsClosed (okounkovBody L Y) :=
  isClosed_closure

/-- Every Okounkov body `okounkovBody L Y` is convex in `Fin n → ℝ`. -/
theorem convex_okounkovBody (L : HolomorphicLineBundle (Fin n → ℂ) X) (Y : AdmissibleFlag n X) :
    Convex ℝ (okounkovBody L Y) :=
  (convex_convexHull ℝ _).closure

end FlagValuationAndBody

/-! ### 3. Canonical zero-dimensional model on `PUnit` -/

section PUnitModel

/-- Discrete complex `0`-manifold charted-space structure on `PUnit`. -/
local instance instChartedSpacePUnitZero : ChartedSpace (Fin 0 → ℂ) PUnit :=
  ChartedSpace.ofDiscreteTopology

/-- The canonical admissible complete flag on `PUnit` (`n = 0`). -/
@[expose]
def punitFlag : AdmissibleFlag 0 PUnit where
  subvariety _ := Set.univ
  point := PUnit.unit
  subvariety_zero := rfl
  subvariety_last := by ext x; simp
  antitone _ _ _ := subset_rfl
  isClosed _ := isClosed_univ
  isConnected _ := isConnected_univ
  isSubmanifold _ := ⟨by omega, fun y _ ↦
    ⟨OpenPartialHomeomorph.const (isOpen_discrete {y}) (isOpen_discrete {(0 : Fin 0 → ℂ)}),
      Set.mem_singleton y, Subsingleton.elim _ 0, contMDiffOn_const, contMDiffOn_const,
      by ext x; simp⟩⟩
  coord :=
    OpenPartialHomeomorph.const (isOpen_discrete {PUnit.unit}) (isOpen_discrete {(0 : Fin 0 → ℂ)})
  point_mem_coord := Set.mem_singleton PUnit.unit
  coord_point := Subsingleton.elim _ 0
  contMDiffOn_coord := contMDiffOn_const
  contMDiffOn_coord_symm := contMDiffOn_const
  coord_slice _ := by ext x; simp

/-- The Okounkov body of the trivial line bundle on `PUnit` (`n = 0`) with respect to `punitFlag`
is the entire zero-dimensional space `Set.univ : Set (Fin 0 → ℝ)`. -/
theorem okounkovBody_trivial_punitFlag :
    okounkovBody (HolomorphicLineBundle.trivial (Fin 0 → ℂ) PUnit) punitFlag = Set.univ := by
  ext x
  refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
  rw [Subsingleton.elim x (fun m ↦ ((0 : Fin 0 → ℕ) m : ℝ) / (1 : ℝ))]
  let s : HolomorphicSection ((HolomorphicLineBundle.trivial (Fin 0 → ℂ) PUnit).npow 1) :=
    ⟨fun _ _ ↦ 1, ⟨fun _ ↦ contMDiff_const, fun i j y _ _ ↦ by
      have hcoc : ((HolomorphicLineBundle.trivial (Fin 0 → ℂ) PUnit).npow 1).cocycle i j y = 1 :=
        by
          have h1 : (HolomorphicLineBundle.trivial (Fin 0 → ℂ) PUnit).cocycle i j y = 1 :=
            HolomorphicLineBundle.trivial_cocycle i j y
          change (HolomorphicLineBundle.trivial (Fin 0 → ℂ) PUnit).cocycle i j y ^ 1 = 1
          rw [h1, one_pow]
      change (1 : ℂ) =
        ((HolomorphicLineBundle.trivial (Fin 0 → ℂ) PUnit).npow 1).cocycle i j y * 1
      rw [hcoc, one_mul]⟩⟩
  have hs_val : flagValuation (HolomorphicLineBundle.trivial (Fin 0 → ℂ) PUnit) punitFlag 1 s =
      some 0 := by
    refine (flagValuation_eq_some_iff _ _ (i := PUnit.unit) trivial 1 s 0).mpr ⟨?_, fun β hβ ↦ ?_⟩
    · have hfun : localSectionFun (HolomorphicLineBundle.trivial (Fin 0 → ℂ) PUnit) punitFlag
          PUnit.unit 1 s = fun _ ↦ 1 := by
        ext z; simp only [localSectionFun]
        have hmem : punitFlag.coord.symm z ∈
            ((HolomorphicLineBundle.trivial (Fin 0 → ℂ) PUnit).npow 1).cover PUnit.unit := trivial
        exact s.eval_of_mem PUnit.unit hmem
      rw [hfun, Complex.multiTaylorCoeff_apply_zero]; exact one_ne_zero
    · exfalso; exact ne_of_lt hβ (Subsingleton.elim _ _)
  refine subset_closure (subset_convexHull ℝ _ ?_)
  refine Set.mem_iUnion₂.mpr ⟨1, le_rfl, 0, ⟨s, hs_val⟩, ?_⟩
  simp

end PUnitModel

/-! ### 4. Canonical projective models and sharpness witnesses on `ComplexProjectiveSpace` -/

section ProjectiveModels

open TauCeti TauCeti.ComplexProjectiveSpace

section ProjectiveBundles

lemma ratio_mul_ratio {n : ℕ} (i j k : Fin (n + 1)) {p : ComplexProjectiveSpace n}
    (hj : p ∈ affineOpen j) :
    ratio i j p * ratio j k p = ratio i k p := by
  obtain ⟨v, rfl⟩ := mk_surjective n p
  have hvj : v.1 j ≠ 0 := (mk_mem_affineOpen_iff j v).mp hj
  simp only [ratio_mk]
  field_simp [hvj]

lemma contMDiff_ratio_on_affineOpen {n : ℕ} (i j : Fin (n + 1)) :
    ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ) ∞
      (fun x : (⟨affineOpen i, isOpen_affineOpen i⟩ : Opens (ComplexProjectiveSpace n)) ↦
        ratio i j x.1) := by
  intro x
  have hmem : x.1 ∈ affineOpen i := x.2
  have hcont : ContMDiffAt 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ) ∞ (ratio i j) x.1 := by
    induction j using i.succAboveCases with
    | x =>
      have h1 : (ratio i i : ComplexProjectiveSpace n → ℂ) =ᶠ[𝓝 x.1] fun _ ↦ 1 := by
        filter_upwards [(isOpen_affineOpen i).mem_nhds hmem] with q hq
        exact ratio_self_eq_one i hq
      exact contMDiffAt_const.congr_of_eventuallyEq h1
    | p j =>
      have hproj : ContMDiffAt 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ) ∞ (fun q ↦ (affineChart i q) j) x.1 :=
        (contDiff_apply ℂ (fun _ : Fin n ↦ ℂ) j).contDiffAt.comp_contMDiffAt
          ((contMDiffOn_affineChart i ∞).contMDiffAt ((isOpen_affineOpen i).mem_nhds hmem))
      simpa only [affineChart_apply] using hproj
  exact contMDiffAt_subtype_iff.mpr hcont

/-- The tautological hyperplane line bundle `𝒪(1)` on `ComplexProjectiveSpace n`, trivialized
over the standard affine opens `affineOpen i` with cocycle `g_{ij} = ratio i j = X_j / X_i`. -/
@[expose]
def hyperplaneBundle (n : ℕ) :
    HolomorphicLineBundle (Fin n → ℂ) (ComplexProjectiveSpace n) where
  ι := Fin (n + 1)
  cover i := ⟨affineOpen i, isOpen_affineOpen i⟩
  iSup_cover := le_antisymm le_top fun p _ ↦
    let ⟨i, hi⟩ := exists_mem_affineOpen p
    Opens.mem_iSup.mpr ⟨i, hi⟩
  cocycle := ratio
  holomorphic_cocycle i j x := by
    have hi : x.1 ∈ affineOpen i := x.2.1
    have hsub : ContMDiffAt 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ) ∞
        (fun y : (⟨affineOpen i, isOpen_affineOpen i⟩ : Opens (ComplexProjectiveSpace n)) ↦
          ratio i j y.1) ⟨x.1, hi⟩ :=
      contMDiff_ratio_on_affineOpen i j ⟨x.1, hi⟩
    have hcont : ContMDiffAt 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ) ∞ (ratio i j) x.1 :=
      (contMDiffAt_subtype_iff (U := ⟨affineOpen i, isOpen_affineOpen i⟩) (f := ratio i j)
        (x := ⟨x.1, hi⟩)).mp hsub
    exact (contMDiffAt_subtype_iff (f := ratio i j)
      (U := ({ carrier := affineOpen i, is_open' := isOpen_affineOpen i } :
        Opens (ComplexProjectiveSpace n)) ⊓
        { carrier := affineOpen j, is_open' := isOpen_affineOpen j })).mpr hcont
  cocycle_ne_zero i j p hi hj h0 := by
    have h1 : ratio i j p * ratio j i p = 1 := by
      rw [ratio_mul_ratio i j i hj, ratio_self_eq_one i hi]
    rw [h0, zero_mul] at h1
    exact zero_ne_one h1
  cocycle_self i _ hi := ratio_self_eq_one i hi
  cocycle_mul i j k p _ hj _ := ratio_mul_ratio i j k hj

/-- The `i`-th trivializing open of `hyperplaneBundle n` is `affineOpen i`. -/
@[simp]
theorem hyperplaneBundle_cover (n : ℕ) (i : Fin (n + 1)) :
    ((hyperplaneBundle n).cover i : Set (ComplexProjectiveSpace n)) = affineOpen i := rfl

/-- The transition cocycle of `hyperplaneBundle n` is `ratio`. -/
@[simp]
theorem hyperplaneBundle_cocycle (n : ℕ) (i j : Fin (n + 1)) (p : ComplexProjectiveSpace n) :
    (hyperplaneBundle n).cocycle i j p = ratio i j p := rfl

/-- The global holomorphic coordinate section `X_j` of `hyperplaneBundle n = 𝒪(1)`, represented
on `affineOpen i` by `ratio i j = X_j / X_i`. -/
@[expose]
def coordSection (n : ℕ) (j : Fin (n + 1)) : HolomorphicSection (hyperplaneBundle n) :=
  ⟨fun i x ↦ ratio i j x.1,
    ⟨fun i ↦ contMDiff_ratio_on_affineOpen i j,
      fun i l _ _ hl ↦ (ratio_mul_ratio i l j hl).symm⟩⟩

/-- Local evaluation of `coordSection n j` on `affineOpen i`. -/
@[simp]
theorem coordSection_eval_of_mem {n : ℕ} (j i : Fin (n + 1)) {p : ComplexProjectiveSpace n}
    (hp : p ∈ affineOpen i) :
    (coordSection n j).eval i p = ratio i j p :=
  (coordSection n j).eval_of_mem i hp

/-- Global monomial section `∏ r : Fin (n + 1), X_r^{γ r}` of `(hyperplaneBundle n).npow k`
whenever `∑ r, γ r = k`, represented on `affineOpen i` by `∏ r, (ratio i r)^{γ r}`. -/
@[expose]
def monomialSection (n k : ℕ) (γ : Fin (n + 1) → ℕ) (hγ : ∑ r : Fin (n + 1), γ r = k) :
    HolomorphicSection ((hyperplaneBundle n).npow k) :=
  ⟨fun i x ↦ ∏ r : Fin (n + 1), ratio i r x.1 ^ γ r,
    ⟨fun i ↦ ContMDiff.prod fun r _ ↦ (contMDiff_ratio_on_affineOpen i r).pow (γ r),
      fun i l p _ hl ↦ by
        dsimp only
        have hstep : ∀ r : Fin (n + 1),
            ratio i r p ^ γ r = ratio i l p ^ γ r * ratio l r p ^ γ r := fun r ↦ by
          rw [← mul_pow, ratio_mul_ratio i l r hl]
        rw [Finset.prod_congr rfl fun r _ ↦ hstep r, Finset.prod_mul_distrib,
          Finset.prod_pow_eq_pow_sum, hγ]
        rfl⟩⟩

/-- Local evaluation of `monomialSection` on `affineOpen i`. -/
@[simp]
theorem monomialSection_eval_of_mem {n k : ℕ} (γ : Fin (n + 1) → ℕ)
    (hγ : ∑ r : Fin (n + 1), γ r = k) (i : Fin (n + 1)) {p : ComplexProjectiveSpace n}
    (hp : p ∈ affineOpen i) :
    (monomialSection n k γ hγ).eval i p = ∏ r : Fin (n + 1), ratio i r p ^ γ r :=
  (monomialSection n k γ hγ).eval_of_mem i hp

end ProjectiveBundles

section StandardFlag

private lemma mk_coord_eq_zero_of_ratio_eq_zero {n : ℕ} {l r : Fin (n + 1)}
    {v : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1}
    (hl : mk n v ∈ affineOpen l) (hr : ratio l r (mk n v) = 0) :
    v.1 r = 0 :=
  (div_eq_zero_iff.mp (by simpa [ratio_mk] using hr)).resolve_right
    ((mk_mem_affineOpen_iff l v).mp hl)

private lemma stdFlag_mem_iff_lift {n : ℕ} (j : Fin (n + 1))
    (v : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :
    mk n v ∈ {p : ComplexProjectiveSpace n |
        ∀ m : Fin n, m.val < j.val → ∀ l : Fin (n + 1), ratio l m.succ p = 0} ↔
      ∀ m : Fin n, m.val < j.val → v.1 m.succ = 0 := by
  refine ⟨fun h m hm ↦ ?_, fun h m hm l ↦ by simp only [ratio_mk]; rw [h m hm, zero_div]⟩
  obtain ⟨l, hl⟩ := exists_mem_affineOpen (mk n v)
  exact mk_coord_eq_zero_of_ratio_eq_zero hl (h m hm l)

lemma stdFlag_isClosed {n : ℕ} (j : Fin (n + 1)) :
    IsClosed {p : ComplexProjectiveSpace n |
      ∀ m : Fin n, m.val < j.val → ∀ l : Fin (n + 1), ratio l m.succ p = 0} := by
  rw [← (isOpenQuotientMap_mk n).isQuotientMap.isClosed_preimage]
  have hpre : mk n ⁻¹' {p : ComplexProjectiveSpace n |
        ∀ m : Fin n, m.val < j.val → ∀ l : Fin (n + 1), ratio l m.succ p = 0} =
      ⋂ (m : Fin n) (_ : m.val < j.val),
        {v : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 | v.1 m.succ = 0} := by
    ext v
    simpa only [Set.mem_preimage, Set.mem_iInter, Set.mem_ofPred_eq] using stdFlag_mem_iff_lift j v
  rw [hpre]
  exact isClosed_iInter fun m ↦ isClosed_iInter fun _ ↦ isClosed_eq
    ((PiLp.continuous_apply 2 (fun _ : Fin (n + 1) ↦ ℂ) m.succ).comp continuous_subtype_val)
    continuous_const

lemma stdFlag_isConnected {n : ℕ} (j : Fin (n + 1)) :
    IsConnected {p : ComplexProjectiveSpace n |
      ∀ m : Fin n, m.val < j.val → ∀ l : Fin (n + 1), ratio l m.succ p = 0} := by
  let S : Set (ComplexProjectiveSpace n) :=
    {p | ∀ m : Fin n, m.val < j.val → ∀ l : Fin (n + 1), ratio l m.succ p = 0}
  let P0 : ComplexProjectiveSpace n := affineParam 0 0
  have hP0 : P0 ∈ S := fun m _ l ↦ by
    rw [ratio_affineParam, show Fin.succ m = Fin.succAbove 0 m from rfl,
      Fin.insertNth_apply_succAbove, Pi.zero_apply, zero_div]
  have hpc : IsPathConnected S := by
    refine ⟨P0, hP0, fun q hq ↦ ?_⟩
    -- Step 1: lift `q` to the unit sphere and match `P0 = [1 : 0 : ... : 0]`.
    obtain ⟨v, rfl⟩ := mk_surjective n q
    have hv : ∀ m : Fin n, m.val < j.val → v.1 m.succ = 0 := (stdFlag_mem_iff_lift j v).mp hq
    let w0 : EuclideanSpace ℂ (Fin (n + 1)) := EuclideanSpace.single 0 1
    have hw0_norm : ‖w0‖ = 1 := by simp [w0]
    have hw0_eq : mk n ⟨w0, mem_sphere_zero_iff_norm.mpr hw0_norm⟩ = P0 := by
      have h0 : mk n ⟨w0, mem_sphere_zero_iff_norm.mpr hw0_norm⟩ ∈ affineOpen 0 := by
        rw [mk_mem_affineOpen_iff]; simp [w0]
      rw [← affineParam_ratio 0 h0]
      congr 1; ext m; rw [ratio_mk]; simp [w0]
    -- Step 2: join `P0` to `[v]` directly if collinear, or via the normalized linear segment.
    by_cases hv_col : ∃ c : ℂ, v.1 = c • w0
    · obtain ⟨c, hc⟩ := hv_col
      have hcnorm : ‖c‖ = 1 := by
        have hv1 : ‖v.1‖ = 1 := mem_sphere_zero_iff_norm.mp v.2
        simpa [hc, norm_smul, hw0_norm] using hv1
      have hmk_eq : mk n v = P0 := by
        rw [← hw0_eq, mk_eq_mk_iff]
        exact ⟨⟨c, mem_sphere_zero_iff_norm.mpr hcnorm⟩, Subtype.ext hc.symm⟩
      rw [hmk_eq]; exact JoinedIn.refl hP0
    · have hlin : ∀ t : ℝ, (1 - t) • w0 + t • v.1 ≠ 0 := by
        intro t ht
        by_cases ht0 : t = 0
        · subst ht0; simp only [sub_zero, one_smul, zero_smul, add_zero] at ht
          simp [ht] at hw0_norm
        · refine hv_col ⟨-((1 - t : ℝ) : ℂ) / (t : ℂ), ?_⟩
          have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0
          have h1 : ((1 - t : ℝ) : ℂ) • w0 + (t : ℂ) • v.1 = 0 := by
            simpa only [Complex.coe_smul] using ht
          have hsc : (t : ℂ) • v.1 = (-((1 - t : ℝ) : ℂ)) • w0 := by
            rw [neg_smul]; exact eq_neg_of_add_eq_zero_right h1
          calc v.1 = (t : ℂ)⁻¹ • ((t : ℂ) • v.1) := (inv_smul_smul₀ htC v.1).symm
            _ = (t : ℂ)⁻¹ • ((-((1 - t : ℝ) : ℂ)) • w0) := by rw [hsc]
            _ = (-((1 - t : ℝ) : ℂ) / (t : ℂ)) • w0 := by rw [smul_smul, div_eq_inv_mul]
      let g : ℝ → EuclideanSpace ℂ (Fin (n + 1)) := fun s ↦ (1 - s) • w0 + s • v.1
      let γ : Path P0 (mk n v) :=
        { toFun := fun t ↦ mk n (normalizeToSphere g (by fun_prop) hlin t)
          continuous_toFun :=
            (continuous_mk n).comp ((normalizeToSphere g (by fun_prop) hlin).continuous.comp
              continuous_subtype_val)
          source' := by rw [← hw0_eq]; exact congrArg (mk n) (Subtype.ext (by simp [g,
            NormedSpace.normalize, hw0_norm]))
          target' := by
            refine congrArg (mk n) (Subtype.ext ?_)
            have hv1 : ‖v.1‖ = 1 := mem_sphere_zero_iff_norm.mp v.2
            simp [g, NormedSpace.normalize, hv1] }
      refine ⟨γ, fun t ↦ ?_⟩
      change mk n (normalizeToSphere g (by fun_prop) hlin t) ∈ S
      rw [stdFlag_mem_iff_lift]
      intro m hm
      simp only [coe_normalizeToSphere_apply, NormedSpace.normalize, PiLp.smul_apply,
        g, PiLp.add_apply, Complex.real_smul]
      have hw0m : w0 m.succ = 0 := by simp [w0, Fin.succ_ne_zero]
      rw [hw0m, hv m hm, mul_zero, mul_zero, add_zero, mul_zero]
  exact hpc.isConnected

private def shiftedPermChart (n : ℕ) (k : Fin (n + 1)) (σ : Equiv.Perm (Fin n))
    (c : Fin n → ℂ) : OpenPartialHomeomorph (ComplexProjectiveSpace n) (Fin n → ℂ) :=
  (affineChart k).transHomeomorph
    { toFun := fun z m ↦ z (σ m) - c m
      invFun := fun w r ↦ w (σ.symm r) + c (σ.symm r)
      left_inv := fun _ ↦ funext fun _ ↦ by simp
      right_inv := fun _ ↦ funext fun _ ↦ by simp
      continuous_toFun := continuous_pi fun m ↦ (continuous_apply (σ m)).sub continuous_const
      continuous_invFun := continuous_pi fun r ↦
        (continuous_apply (σ.symm r)).add continuous_const }

private lemma contMDiffOn_shiftedPermChart {n : ℕ} (k : Fin (n + 1)) (σ : Equiv.Perm (Fin n))
    (c : Fin n → ℂ) :
    ContMDiffOn 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ∞
      (shiftedPermChart n k σ c) (shiftedPermChart n k σ c).source := by
  let L : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ) :=
    { toFun := fun z m ↦ z (σ m)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := continuous_pi fun m ↦ continuous_apply (σ m) }
  have hsrc : (shiftedPermChart n k σ c).source = affineOpen k := by
    simp [shiftedPermChart, OpenPartialHomeomorph.transHomeomorph_source, affineChart_source]
  rw [hsrc]
  exact (L.contDiff.contMDiff.sub contMDiff_const).comp_contMDiffOn (contMDiffOn_affineChart k ∞)

private lemma contMDiffOn_shiftedPermChart_symm {n : ℕ} (k : Fin (n + 1))
    (σ : Equiv.Perm (Fin n)) (c : Fin n → ℂ) :
    ContMDiffOn 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ∞
      (shiftedPermChart n k σ c).symm (shiftedPermChart n k σ c).target := by
  let L : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ) :=
    { toFun := fun w r ↦ w (σ.symm r)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := continuous_pi fun r ↦ continuous_apply (σ.symm r) }
  have htgt : (shiftedPermChart n k σ c).target = Set.univ := by
    simp [shiftedPermChart, OpenPartialHomeomorph.transHomeomorph_target, affineChart_target]
  rw [htgt]
  exact ((contMDiff_affineChart_symm k ∞).comp
    (L.contDiff.contMDiff.add contMDiff_const)).contMDiffOn

lemma stdFlag_isSubmanifold {n : ℕ} (j : Fin (n + 1)) :
    IsHolomorphicSubmanifoldOfCodim (n := n) j.val
      {p : ComplexProjectiveSpace n |
        ∀ m : Fin n, m.val < j.val → ∀ l : Fin (n + 1), ratio l m.succ p = 0} := by
  classical
  refine ⟨Nat.lt_succ_iff.mp j.isLt, fun y hy ↦ ?_⟩
  -- Step 1: pick an affine open `affineOpen k` around `y` and align vanishing coordinates via `σ`.
  obtain ⟨k, hk⟩ := exists_mem_affineOpen y
  let A := {m : Fin n // m.val < j.val}
  have hk_ne : ∀ a : A, a.1.succ ≠ k := fun a h ↦ by
    have h0 : ratio k k y = 0 := h ▸ hy a.1 a.2 k
    exact (mem_affineOpen_iff k y).mp hk h0
  let fA : A → Fin n := fun a ↦ (Fin.exists_succAbove_eq (hk_ne a)).choose
  have hfA_spec : ∀ a : A, k.succAbove (fA a) = a.1.succ :=
    fun a ↦ (Fin.exists_succAbove_eq (hk_ne a)).choose_spec
  have hfA_inj : Function.Injective fA := fun a₁ a₂ h ↦
    Subtype.ext (Fin.succ_injective _ ((hfA_spec a₁).symm.trans (h ▸ hfA_spec a₂)))
  obtain ⟨σ, hσ⟩ :=
    Equiv.Perm.exists_extending_pair (fun a : A ↦ a.1) fA Subtype.val_injective hfA_inj
  -- Step 2: construct the centered shifted chart `e` and verify the slice property.
  let c : Fin n → ℂ := fun m ↦ affineChart k y (σ m)
  let e := shiftedPermChart n k σ c
  have hsrc : e.source = affineOpen k := by
    simp [e, shiftedPermChart, OpenPartialHomeomorph.transHomeomorph_source, affineChart_source]
  refine ⟨e, hsrc ▸ hk, funext fun m ↦ by simp [e, shiftedPermChart, c],
    contMDiffOn_shiftedPermChart k σ c, contMDiffOn_shiftedPermChart_symm k σ c, ?_⟩
  ext p
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, hsrc]
  refine ⟨fun ⟨hp, hpS⟩ ↦ ⟨hp, fun m hm ↦ ?_⟩, fun ⟨hp, hslice⟩ ↦ ⟨hp, fun m hm l ↦ ?_⟩⟩
  · have hc0 : c m = 0 := by
      dsimp only [c]; rw [hσ ⟨m, hm⟩, affineChart_apply, hfA_spec ⟨m, hm⟩]; exact hy m hm k
    have hp0 : affineChart k p (σ m) = 0 := by
      rw [hσ ⟨m, hm⟩, affineChart_apply, hfA_spec ⟨m, hm⟩]; exact hpS m hm k
    change affineChart k p (σ m) - c m = 0; rw [hp0, hc0, sub_zero]
  · have hc0 : c m = 0 := by
      dsimp only [c]; rw [hσ ⟨m, hm⟩, affineChart_apply, hfA_spec ⟨m, hm⟩]; exact hy m hm k
    have hkp : ratio k m.succ p = 0 := by
      have h1 : affineChart k p (σ m) - c m = 0 := hslice m hm
      rwa [hc0, sub_zero, hσ ⟨m, hm⟩, affineChart_apply, hfA_spec ⟨m, hm⟩] at h1
    obtain ⟨v, rfl⟩ := mk_surjective n p
    have hvm : v.1 m.succ = 0 := mk_coord_eq_zero_of_ratio_eq_zero hp hkp
    simp [ratio_mk, hvm]

/-- The standard admissible complete flag on `ComplexProjectiveSpace n`:
`Y_j = {[Z₀ : ... : Zₙ] | Z₁ = ... = Z_j = 0}`, with base point `[1 : 0 : ... : 0]` and centered
chart `affineChart 0`. -/
@[expose]
def stdProjectiveFlag (n : ℕ) : AdmissibleFlag n (ComplexProjectiveSpace n) where
  subvariety j := {p | ∀ m : Fin n, m.val < j.val → ∀ l : Fin (n + 1), ratio l m.succ p = 0}
  point := affineParam 0 0
  subvariety_zero := by ext p; simp
  subvariety_last := by
    ext p; simp only [Set.mem_ofPred_eq, Fin.val_last, Set.mem_singleton_iff]
    refine ⟨fun hp ↦ ?_, fun h m _ l ↦ ?_⟩
    · have hp0 : p ∈ affineOpen 0 := by
        obtain ⟨l, hl⟩ := exists_mem_affineOpen p; by_contra h0
        obtain ⟨v, rfl⟩ := mk_surjective n p
        have hv0 : v.1 0 = 0 := not_not.mp fun hv ↦ h0 ((mk_mem_affineOpen_iff 0 v).mpr hv)
        have hvm : ∀ m : Fin n, v.1 m.succ = 0 := fun m ↦
          mk_coord_eq_zero_of_ratio_eq_zero hl (hp m m.isLt l)
        have hv_zero : v.1 = 0 := by
          ext r
          exact Fin.cases hv0 (fun m ↦ hvm m) r
        simpa [hv_zero] using v.2
      rw [← affineParam_ratio 0 hp0]
      exact congrArg (affineParam 0) (funext fun m ↦ hp m m.isLt 0)
    · rw [h, ratio_affineParam, show Fin.succ m = Fin.succAbove 0 m from rfl,
        Fin.insertNth_apply_succAbove, Pi.zero_apply, zero_div]
  antitone _ _ hij _ hp m hm l := hp m (lt_of_lt_of_le hm hij) l
  isClosed j := stdFlag_isClosed j
  isConnected j := stdFlag_isConnected j
  isSubmanifold j := stdFlag_isSubmanifold j
  coord := affineChart 0
  point_mem_coord := by simp
  coord_point := by ext m; simp
  contMDiffOn_coord := by rw [affineChart_source]; exact contMDiffOn_affineChart 0 ∞
  contMDiffOn_coord_symm := by
    rw [affineChart_target]; exact (contMDiff_affineChart_symm 0 ∞).contMDiffOn
  coord_slice j := by
    ext p
    simp only [Set.mem_inter_iff, affineChart_source, Set.mem_ofPred_eq, affineChart_apply]
    refine ⟨fun ⟨hp, hpS⟩ ↦ ⟨hp, fun m hm ↦ hpS m hm 0⟩, fun ⟨hp, hslice⟩ ↦ ⟨hp, fun m hm l ↦ ?_⟩⟩
    obtain ⟨v, rfl⟩ := mk_surjective n p
    have hvm : v.1 m.succ = 0 := mk_coord_eq_zero_of_ratio_eq_zero hp (hslice m hm)
    simp [ratio_mk, hvm]

/-- The flag valuation of a homogeneous monomial section `∏ r, X_r^{γ r}` of degree `k` on
`ComplexProjectiveSpace n` with respect to `stdProjectiveFlag n` is `(γ 1, ..., γ n)`. -/
theorem flagValuation_monomialSection {n k : ℕ} (γ : Fin (n + 1) → ℕ)
    (hγ : ∑ r : Fin (n + 1), γ r = k) :
    flagValuation (hyperplaneBundle n) (stdProjectiveFlag n) k (monomialSection n k γ hγ) =
      some (fun m : Fin n ↦ γ m.succ) := by
  have hi0 : (stdProjectiveFlag n).point ∈ (hyperplaneBundle n).cover (0 : Fin (n + 1)) := by
    change affineParam 0 0 ∈ affineOpen 0; simp
  let α : Fin n → ℕ := fun m ↦ γ m.succ
  have hfun : localSectionFun (hyperplaneBundle n) (stdProjectiveFlag n) (0 : Fin (n + 1)) k
      (monomialSection n k γ hγ) = fun z : Fin n → ℂ ↦ ∏ m : Fin n, z m ^ α m := by
    ext z
    simp only [localSectionFun, stdProjectiveFlag, affineChart_symm_apply]
    have hmem : affineParam 0 z ∈ ((hyperplaneBundle n).npow k).cover (0 : Fin (n + 1)) := by
      change affineParam 0 z ∈ affineOpen 0; simp
    rw [(monomialSection n k γ hγ).eval_of_mem (0 : Fin (n + 1)) hmem]
    change ∏ r : Fin (n + 1), ratio 0 r (affineParam 0 z) ^ γ r = _
    rw [Fin.prod_univ_succ]
    have h0 : ratio 0 0 (affineParam 0 z) = 1 := by rw [ratio_affineParam]; simp
    have hm : ∀ m : Fin n, ratio 0 m.succ (affineParam 0 z) = z m := fun m ↦ by
      rw [ratio_affineParam, show Fin.succ m = Fin.succAbove 0 m from rfl,
        Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same, div_one]
    simp [hm, α]
  refine (flagValuation_eq_some_iff (hyperplaneBundle n) (stdProjectiveFlag n) hi0 k
    (monomialSection n k γ hγ) α).mpr ⟨?_, fun β hβ ↦ ?_⟩
  · rw [hfun, Complex.multiTaylorCoeff_monomial]; simp
  · rw [hfun, Complex.multiTaylorCoeff_monomial, ite_eq_right]
    intro h; exact absurd (congrArg toLex h) (ne_of_lt hβ)

private lemma cp1_affineParam_zero_differentiable {k : ℕ}
    {L : HolomorphicLineBundle (Fin 1 → ℂ) (ComplexProjectiveSpace 1)} {i0 : L.ι}
    (h0 : ∀ w : ℂ, affineParam (n := 1) 0 (fun _ ↦ w) ∈ L.cover i0)
    (s : HolomorphicSection (L.npow k)) :
    Differentiable ℂ (fun w : ℂ ↦ s.eval i0 (affineParam (n := 1) 0 (fun _ ↦ w))) := by
  intro w
  let Llin : ℂ →L[ℂ] (Fin 1 → ℂ) :=
    { toFun := fun t _ ↦ t
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := continuous_pi fun _ ↦ continuous_id }
  have hparam : ContMDiff 𝓘(ℂ, Fin 1 → ℂ) 𝓘(ℂ, Fin 1 → ℂ) ∞ (affineParam (n := 1) 0) :=
    (funext (affineChart_symm_apply 0)) ▸ contMDiff_affineChart_symm 0 ∞
  let φ : ℂ → (L.npow k).cover i0 := fun t ↦ ⟨affineParam 0 (Llin t), h0 t⟩
  have hφ : ContMDiff 𝓘(ℂ) 𝓘(ℂ, Fin 1 → ℂ) ∞ φ :=
    (ContMDiff.subtypeVal_comp_iff _ _).mp (hparam.comp Llin.contDiff.contMDiff)
  have hcomp : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ (fun t ↦ s.sec i0 (φ t)) := (s.holomorphic i0).comp hφ
  have hfun : (fun t ↦ s.sec i0 (φ t)) =
      fun t : ℂ ↦ s.eval i0 (affineParam (n := 1) 0 (fun _ ↦ t)) :=
    funext fun t ↦ (s.eval_of_mem i0 (h0 t)).symm
  rw [hfun] at hcomp
  exact mdifferentiableAt_iff_differentiableAt.mp ((hcomp w).mdifferentiableAt (by simp))

private lemma cp1_affineParam_one_continuousAt {k : ℕ}
    {L : HolomorphicLineBundle (Fin 1 → ℂ) (ComplexProjectiveSpace 1)} {i1 : L.ι}
    (h1 : ∀ z : ℂ, affineParam (n := 1) 1 (fun _ ↦ z) ∈ L.cover i1)
    (s : HolomorphicSection (L.npow k)) :
    ContinuousAt (fun z : ℂ ↦ s.eval i1 (affineParam (n := 1) 1 (fun _ ↦ z))) 0 := by
  let g1 : ℂ → (L.npow k).cover i1 := fun z ↦ ⟨affineParam (n := 1) 1 (fun _ ↦ z), h1 z⟩
  have hg1 : Continuous g1 := Continuous.subtype_mk
    ((continuous_affineParam 1).comp (continuous_pi fun _ ↦ continuous_id)) _
  have heq : (fun z : ℂ ↦ s.eval i1 (affineParam (n := 1) 1 (fun _ ↦ z))) =
      fun z ↦ s.sec i1 (g1 z) := funext fun z ↦ s.eval_of_mem i1 (g1 z).2
  rw [heq]
  exact (((s.holomorphic i1).continuous).comp hg1).continuousAt

private lemma cp1_affineParam_zero_eq_one {w : ℂ} (hw : w ≠ 0) :
    affineParam (n := 1) 0 (fun _ ↦ w) = affineParam (n := 1) 1 (fun _ ↦ w⁻¹) := by
  have h1 : affineParam (n := 1) 0 (fun _ ↦ w) ∈ affineOpen 1 := by simp [hw]
  rw [← affineParam_ratio 1 h1]
  congr 1; ext m; rw [Fin.fin_one_eq_zero m, ratio_affineParam]; simp [Fin.succAbove]

private lemma cp1_eval_zero_eq_cocycle_eval_one {k : ℕ}
    {L : HolomorphicLineBundle (Fin 1 → ℂ) (ComplexProjectiveSpace 1)} {i0 i1 : L.ι}
    (h0 : ∀ w : ℂ, affineParam (n := 1) 0 (fun _ ↦ w) ∈ L.cover i0)
    (h1 : ∀ w : ℂ, w ≠ 0 → affineParam (n := 1) 0 (fun _ ↦ w) ∈ L.cover i1)
    (s : HolomorphicSection (L.npow k)) {w : ℂ} (hw : w ≠ 0) :
    s.eval i0 (affineParam (n := 1) 0 (fun _ ↦ w)) =
      (L.npow k).cocycle i0 i1 (affineParam (n := 1) 0 (fun _ ↦ w)) *
        s.eval i1 (affineParam (n := 1) 1 (fun _ ↦ w⁻¹)) := by
  have hcompat := s.compat i0 i1 (affineParam (n := 1) 0 (fun _ ↦ w)) (h0 w) (h1 w hw)
  rw [s.eval_of_mem i0 (h0 w), hcompat, ← s.eval_of_mem i1 (h1 w hw),
    cp1_affineParam_zero_eq_one hw]

private lemma global_section_hyperplane_one_eq_polynomial (k : ℕ)
    (s : HolomorphicSection ((hyperplaneBundle 1).npow k)) :
    ∃ P : Polynomial ℂ, P.natDegree ≤ k ∧
      ∀ w : ℂ, localSectionFun (hyperplaneBundle 1) (stdProjectiveFlag 1) (0 : Fin 2) k s
        (fun _ ↦ w) = P.eval w := by
  have h0_mem : ∀ w : ℂ,
      affineParam (n := 1) 0 (fun _ ↦ w) ∈ (hyperplaneBundle 1).cover (0 : Fin 2) := fun w ↦ by
    change affineParam (n := 1) 0 (fun _ ↦ w) ∈ affineOpen 0; simp
  have h1_mem : ∀ z : ℂ,
      affineParam (n := 1) 1 (fun _ ↦ z) ∈ (hyperplaneBundle 1).cover (1 : Fin 2) := fun z ↦ by
    change affineParam (n := 1) 1 (fun _ ↦ z) ∈ affineOpen 1; simp
  let f : ℂ → ℂ := fun w ↦ localSectionFun (hyperplaneBundle 1) (stdProjectiveFlag 1)
    (0 : Fin 2) k s (fun _ ↦ w)
  have hf_eq : f = fun w : ℂ ↦ s.eval (0 : Fin 2) (affineParam (n := 1) 0 (fun _ ↦ w)) := by
    ext w; simp only [f, localSectionFun, stdProjectiveFlag, affineChart_symm_apply]
  have hf_diff : Differentiable ℂ f := by
    rw [hf_eq]
    exact cp1_affineParam_zero_differentiable h0_mem s
  have hg_cont : ContinuousAt
      (fun z : ℂ ↦ s.eval (1 : Fin 2) (affineParam (n := 1) 1 (fun _ ↦ z))) 0 :=
    cp1_affineParam_one_continuousAt h1_mem s
  have hbound : (fun w : ℂ ↦ s.eval (1 : Fin 2) (affineParam (n := 1) 1 (fun _ ↦ w⁻¹)))
      =O[Bornology.cobounded ℂ] (fun _ : ℂ ↦ (1 : ℂ)) :=
    (hg_cont.tendsto.comp Filter.tendsto_inv₀_cobounded).isBigO_one ℂ
  have hgrowth : f =O[Bornology.cobounded ℂ] (· ^ k) := by
    refine ((Asymptotics.isBigO_refl (fun w : ℂ ↦ w ^ k) (Bornology.cobounded ℂ)).mul
      hbound).congr' ?_ (Filter.Eventually.of_forall fun _ ↦ mul_one _)
    filter_upwards [Bornology.eventually_ne_cobounded (0 : ℂ)] with w hw
    have h1 : affineParam (n := 1) 0 (fun _ ↦ w) ∈
        (hyperplaneBundle 1).cover (1 : Fin 2) := by
      change affineParam (n := 1) 0 (fun _ ↦ w) ∈ affineOpen 1; simp [hw]
    have hrat : ((hyperplaneBundle 1).npow k).cocycle (0 : Fin 2) (1 : Fin 2)
        (affineParam (n := 1) 0 (fun _ ↦ w)) = w ^ k := by
      change ratio 0 1 (affineParam (n := 1) 0 (fun _ ↦ w)) ^ k = w ^ k
      rw [ratio_affineParam]; simp
    rw [congrFun hf_eq w, cp1_eval_zero_eq_cocycle_eval_one h0_mem (fun w hw ↦ by
      change affineParam (n := 1) 0 (fun _ ↦ w) ∈ affineOpen 1; simp [hw]) s hw, hrat]
  obtain ⟨P, hPdeg, hP⟩ := hf_diff.exists_eq_polynomial_eval_of_isBigO_pow hgrowth
  exact ⟨P, hPdeg, fun w ↦ congrFun hP w⟩

private lemma multiTaylorCoeff_polynomial_eval_finOne (f : (Fin 1 → ℂ) → ℂ) (P : Polynomial ℂ)
    (hP : ∀ w : ℂ, f (fun _ ↦ w) = P.eval w) (d : ℕ) :
    Complex.multiTaylorCoeff f (fun _ ↦ d) = P.coeff d := by
  have hfun : f = fun z : Fin 1 → ℂ ↦ ∑ j ∈ Finset.range (P.natDegree + 1),
      P.coeff j * (∏ m : Fin 1, z m ^ (fun _ ↦ j) m) := by
    ext z
    rw [show z = fun _ ↦ z 0 from funext fun m ↦ by rw [Fin.fin_one_eq_zero m], hP (z 0),
      Polynomial.eval_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; simp [mul_comm]
  have hsum_coeff : Complex.multiTaylorCoeff
      (fun z : Fin 1 → ℂ ↦ ∑ j ∈ Finset.range (P.natDegree + 1),
        P.coeff j * (∏ m : Fin 1, z m ^ (fun _ ↦ j) m)) (fun _ ↦ d) =
      ∑ j ∈ Finset.range (P.natDegree + 1), Complex.multiTaylorCoeff
        (fun z : Fin 1 → ℂ ↦ P.coeff j * (∏ m : Fin 1, z m ^ (fun _ ↦ j) m)) (fun _ ↦ d) :=
    Complex.multiTaylorCoeff_sum _ (fun j _ ↦ (contDiff_const.mul
      (contDiff_prod fun m _ ↦ (contDiff_apply ℂ (fun _ : Fin 1 ↦ ℂ) m).pow j)).contDiffAt) _
  rw [hfun, hsum_coeff]
  simp_rw [Complex.multiTaylorCoeff_const_mul, Complex.multiTaylorCoeff_monomial]
  by_cases hd : d < P.natDegree + 1
  · rw [Finset.sum_eq_single d]
    · simp
    · intro j _ hj; simp [show (fun _ : Fin 1 ↦ d) ≠ (fun _ : Fin 1 ↦ j) from
        fun h ↦ hj (congrFun h 0).symm]
    · intro hmem; exact absurd (Finset.mem_range.mpr hd) hmem
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
    exact Finset.sum_eq_zero fun j hj ↦ by
      have hjlt := Finset.mem_range.mp hj
      simp [show (fun _ : Fin 1 ↦ d) ≠ (fun _ : Fin 1 ↦ j) from
        fun h ↦ by have := congrFun h 0; omega]

/-- **Canonical projective Okounkov body on `ℂℙ¹`**: for the hyperplane bundle `𝒪(1)` and the
standard flag `stdProjectiveFlag 1` on `ComplexProjectiveSpace 1`, the Okounkov body is exactly
the unit interval `[0, 1]`. -/
theorem okounkovBody_hyperplaneBundle_one :
    okounkovBody (hyperplaneBundle 1) (stdProjectiveFlag 1) =
      {x : Fin 1 → ℝ | 0 ≤ x 0 ∧ x 0 ≤ 1} := by
  have hi0 : (stdProjectiveFlag 1).point ∈ (hyperplaneBundle 1).cover (0 : Fin 2) := by
    change affineParam 0 0 ∈ affineOpen 0; simp
  -- Step 1: every degree-`k` section comes from a polynomial of degree `≤ k`, so `Δ ⊆ [0, 1]`.
  have hslice_sub : ∀ (k : ℕ), 1 ≤ k → ∀ α ∈ okounkovSlice (hyperplaneBundle 1)
      (stdProjectiveFlag 1) k, (α 0 : ℝ) / (k : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
    intro k hk α ⟨s, hs⟩
    obtain ⟨hα_ne, _⟩ := (flagValuation_eq_some_iff (hyperplaneBundle 1) (stdProjectiveFlag 1)
      hi0 k s α).mp hs
    obtain ⟨P, hPdeg, hP⟩ := global_section_hyperplane_one_eq_polynomial k s
    have hcoeff_eq := multiTaylorCoeff_polynomial_eval_finOne
      (localSectionFun (hyperplaneBundle 1) (stdProjectiveFlag 1) (0 : Fin 2) k s) P hP (α 0)
    have hPα_ne : P.coeff (α 0) ≠ 0 := by
      have hα_c : α = fun _ ↦ α 0 := funext fun m ↦ by rw [Fin.fin_one_eq_zero m]
      rw [← hcoeff_eq, ← hα_c]; exact hα_ne
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    refine ⟨by positivity, (div_le_one hk_pos).mpr ?_⟩
    exact_mod_cast (Polynomial.le_natDegree_of_ne_zero hPα_ne).trans hPdeg
  have htarget_closed : IsClosed {x : Fin 1 → ℝ | 0 ≤ x 0 ∧ x 0 ≤ 1} :=
    (isClosed_le continuous_const (continuous_apply 0)).inter
      (isClosed_le (continuous_apply 0) continuous_const)
  have htarget_convex : Convex ℝ {x : Fin 1 → ℝ | 0 ≤ x 0 ∧ x 0 ≤ 1} :=
    fun x hx y hy a b ha hb _ ↦ by
      change 0 ≤ a * x 0 + b * y 0 ∧ a * x 0 + b * y 0 ≤ 1
      exact ⟨by nlinarith [hx.1, hy.1], by nlinarith [hx.2, hy.2]⟩
  refine Set.Subset.antisymm ?_ ?_
  · rw [okounkovBody_def]
    refine closure_minimal (convexHull_min ?_ htarget_convex) htarget_closed
    rintro x hx; obtain ⟨k, hk, α, hα, rfl⟩ := Set.mem_iUnion₂.mp hx; exact hslice_sub k hk α hα
  -- Step 2: the degree-1 coordinate monomials `Z₀` and `Z₁` realize the endpoints `0` and `1`.
  · intro x hx
    have h0_mem : (0 : Fin 1 → ℝ) ∈ okounkovBody (hyperplaneBundle 1) (stdProjectiveFlag 1) := by
      let γ0 : Fin 2 → ℕ := ![1, 0]
      have hγ0 : ∑ r : Fin 2, γ0 r = 1 := by simp [γ0]
      refine subset_closure (subset_convexHull ℝ _ (Set.mem_iUnion₂.mpr
        ⟨1, le_rfl, fun _ ↦ 0, ⟨monomialSection 1 1 γ0 hγ0, ?_⟩, by ext m; simp⟩))
      convert flagValuation_monomialSection γ0 hγ0 using 2
      ext m; simp [γ0, Fin.fin_one_eq_zero m]
    have h1_mem : (fun _ : Fin 1 ↦ (1 : ℝ)) ∈
        okounkovBody (hyperplaneBundle 1) (stdProjectiveFlag 1) := by
      let γ1 : Fin 2 → ℕ := ![0, 1]
      have hγ1 : ∑ r : Fin 2, γ1 r = 1 := by simp [γ1]
      refine subset_closure (subset_convexHull ℝ _ (Set.mem_iUnion₂.mpr
        ⟨1, le_rfl, fun _ ↦ 1, ⟨monomialSection 1 1 γ1 hγ1, ?_⟩, by ext m; simp⟩))
      convert flagValuation_monomialSection γ1 hγ1 using 2
      ext m; simp [γ1, Fin.fin_one_eq_zero m]
    have hconv := (convex_okounkovBody (hyperplaneBundle 1) (stdProjectiveFlag 1)) h0_mem h1_mem
      (show (0 : ℝ) ≤ 1 - x 0 by linarith [hx.2]) hx.1 (by ring)
    have hEq : (1 - x 0) • (0 : Fin 1 → ℝ) + x 0 • (fun _ : Fin 1 ↦ (1 : ℝ)) = x := by
      ext m; rw [Fin.fin_one_eq_zero m]; simp
    rwa [hEq] at hconv

/-- **Ampleness sharpness witness on `ℂℙ¹`**: the dual bundle `𝒪(-1) = (hyperplaneBundle 1).dual`
has no nonzero global holomorphic sections in any positive tensor power `k ≥ 1`, so its Okounkov
body is empty. -/
theorem okounkovBody_dual_hyperplaneBundle_one_eq_empty :
    okounkovBody (hyperplaneBundle 1).dual (stdProjectiveFlag 1) = ∅ := by
  have hslice_empty : ∀ (k : ℕ), 1 ≤ k →
      okounkovSlice (hyperplaneBundle 1).dual (stdProjectiveFlag 1) k = ∅ := by
    intro k hk; ext α
    simp only [mem_okounkovSlice_iff, Set.mem_empty_iff_false, iff_false, not_exists]
    intro s hs
    -- Step 1: evaluate `s` on the `U₀` chart and compare with `U₁` at `w⁻¹`.
    let i0 : Fin 2 := 0
    let i1 : Fin 2 := 1
    have h0_mem : ∀ w : ℂ,
        affineParam (n := 1) 0 (fun _ ↦ w) ∈ (hyperplaneBundle 1).dual.cover i0 := fun w ↦ by
      change affineParam (n := 1) 0 (fun _ ↦ w) ∈ affineOpen 0; simp
    have h1_mem : ∀ z : ℂ,
        affineParam (n := 1) 1 (fun _ ↦ z) ∈ (hyperplaneBundle 1).dual.cover i1 := fun z ↦ by
      change affineParam (n := 1) 1 (fun _ ↦ z) ∈ affineOpen 1; simp
    let f : ℂ → ℂ := fun w ↦ s.eval i0 (affineParam (n := 1) 0 (fun _ ↦ w))
    have hf_diff : Differentiable ℂ f := cp1_affineParam_zero_differentiable h0_mem s
    have hg_cont : ContinuousAt
        (fun z : ℂ ↦ s.eval i1 (affineParam (n := 1) 1 (fun _ ↦ z))) 0 :=
      cp1_affineParam_one_continuousAt h1_mem s
    -- Step 2: since `w⁻¹ ^ k → 0` for `k ≥ 1`, `f → 0` at `∞` so `f ≡ 0` by Liouville's theorem.
    have htend0 : Filter.Tendsto f (cocompact ℂ) (𝓝 0) := by
      rw [← Metric.cobounded_eq_cocompact]
      have hpow0 : Filter.Tendsto (fun w : ℂ ↦ w⁻¹ ^ k) (Bornology.cobounded ℂ) (𝓝 0) := by
        simpa [zero_pow (by omega : k ≠ 0)] using (Filter.tendsto_inv₀_cobounded (α := ℂ)).pow k
      have hbdd : Filter.Tendsto
          (fun w : ℂ ↦ s.eval i1 (affineParam (n := 1) 1 (fun _ ↦ w⁻¹)))
          (Bornology.cobounded ℂ) (𝓝 (s.eval i1 (affineParam (n := 1) 1 0))) :=
        hg_cont.tendsto.comp Filter.tendsto_inv₀_cobounded
      have hmul : Filter.Tendsto
          (fun w : ℂ ↦ w⁻¹ ^ k * s.eval i1 (affineParam (n := 1) 1 (fun _ ↦ w⁻¹)))
          (Bornology.cobounded ℂ) (𝓝 0) := by simpa using hpow0.mul hbdd
      refine hmul.congr' ?_
      filter_upwards [Bornology.eventually_ne_cobounded (0 : ℂ)] with w hw
      have hrat : ((hyperplaneBundle 1).dual.npow k).cocycle i0 i1
          (affineParam (n := 1) 0 (fun _ ↦ w)) = w⁻¹ ^ k := by
        change ratio 1 0 (affineParam (n := 1) 0 (fun _ ↦ w)) ^ k = w⁻¹ ^ k
        rw [ratio_affineParam]; simp
      have hcompat := cp1_eval_zero_eq_cocycle_eval_one h0_mem (fun t ht ↦ by
        change affineParam (n := 1) 0 (fun _ ↦ t) ∈ affineOpen 1; simp [ht]) s hw
      rw [hrat] at hcompat
      exact hcompat.symm
    have hloc0 : localSectionFun (hyperplaneBundle 1).dual (stdProjectiveFlag 1)
        (0 : Fin 2) k s = 0 := by
      ext z
      rw [show z = fun _ ↦ z 0 from funext fun m ↦ by rw [Fin.fin_one_eq_zero m]]
      simp only [localSectionFun, stdProjectiveFlag, affineChart_symm_apply, Pi.zero_apply]
      exact hf_diff.apply_eq_of_tendsto_cocompact (z 0) htend0
    have hi0 : (stdProjectiveFlag 1).point ∈ (hyperplaneBundle 1).dual.cover (0 : Fin 2) := by
      change affineParam 0 0 ∈ affineOpen 0; simp
    have hcoeff0 := ((flagValuation_eq_some_iff (hyperplaneBundle 1).dual (stdProjectiveFlag 1)
      hi0 k s α).mp hs).1
    rw [hloc0, Complex.multiTaylorCoeff_zero] at hcoeff0
    exact hcoeff0 rfl
  have hiU : (⋃ (k : ℕ) (_ : 1 ≤ k),
      (fun α : Fin 1 → ℕ ↦ fun m ↦ (α m : ℝ) / (k : ℝ)) ''
        okounkovSlice (hyperplaneBundle 1).dual (stdProjectiveFlag 1) k) = ∅ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_image, Set.mem_empty_iff_false, iff_false, not_exists,
      not_and]
    intro k hk α hα _
    rw [hslice_empty k hk] at hα
    exact hα
  rw [okounkovBody_def, hiU, convexHull_empty, closure_empty]

end StandardFlag

end ProjectiveModels

end AlgebraicGeometry.Kollar
