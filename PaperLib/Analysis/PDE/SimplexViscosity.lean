/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Convex.SemiconvexSmooth
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.Semicontinuity.Basic

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Closed-Simplex Viscosity Solutions and Semicontinuous Envelopes

Closed-domain Crandall–Lions viscosity subsolutions, supersolutions, and solutions for stationary
Hamilton–Jacobi equations on the Euclidean probability simplex `Convex.probSimplex S`, together
with semicontinuous envelopes on arbitrary sets and classical evaluation at points admitting a
quadratic first-order expansion.

## Main declarations

* **Simplex test functions & envelopes**: `PDE.simplexHyperplaneProj`, `PDE.IsSimplexTestFun`,
  `PDE.ambientGrad`, `PDE.uscEnvelopeOn`, `PDE.lscEnvelopeOn`,
  `PDE.upperSemicontinuousOn_uscEnvelopeOn`, `PDE.lowerSemicontinuousOn_lscEnvelopeOn`,
  `PDE.lscEnvelopeOn_le`, `PDE.le_uscEnvelopeOn`,
  `PDE.continuousOn_of_uscEnvelopeOn_le_lscEnvelopeOn`.
* **Closed-simplex viscosity solutions**: `PDE.IsSimplexViscositySubsol`,
  `PDE.IsSimplexViscositySupersol`, `PDE.IsSimplexViscositySol`,
  `PDE.isSimplexViscositySupersol_iff_subsol_neg_mul`,
  `PDE.eq_of_isSimplexViscositySol_of_abs_quad_bound`.
-/

public section

noncomputable section

open Filter Metric Set Topology
open scoped InnerProductSpace

namespace PDE

/-! ### 1. Simplex hyperplane projection and test functions -/

section SimplexTestFun

variable {S : Type*} [Fintype S]

/-- Orthogonal affine projection `x ↦ x - ((∑ i, x i - 1) / |S|) • 1` onto
`Convex.simplexHyperplane S`. -/
def simplexHyperplaneProj (x : EuclideanSpace ℝ S) : EuclideanSpace ℝ S :=
  x - (((∑ i, x i) - 1) / (Fintype.card S : ℝ)) • WithLp.toLp 2 (fun _ : S ↦ (1 : ℝ))

/-- Definitional expansion of `PDE.simplexHyperplaneProj`. -/
theorem simplexHyperplaneProj_def (x : EuclideanSpace ℝ S) :
    simplexHyperplaneProj x =
      x - (((∑ i, x i) - 1) / (Fintype.card S : ℝ)) • WithLp.toLp 2 (fun _ : S ↦ (1 : ℝ)) := by
  rw [simplexHyperplaneProj]

@[simp, grind =] theorem simplexHyperplaneProj_apply (x : EuclideanSpace ℝ S) (i : S) :
    simplexHyperplaneProj x i = x i - ((∑ j, x j) - 1) / (Fintype.card S : ℝ) := by
  simp [simplexHyperplaneProj_def]

/-- `PDE.simplexHyperplaneProj` fixes every point of `Convex.simplexHyperplane S`. -/
@[simp] theorem simplexHyperplaneProj_eq_self {x : EuclideanSpace ℝ S}
    (hx : x ∈ Convex.simplexHyperplane S) : simplexHyperplaneProj x = x := by
  ext i
  rw [simplexHyperplaneProj_apply, Convex.mem_simplexHyperplane_iff.1 hx, sub_self, zero_div,
    sub_zero]

/-- For nonempty `S`, `PDE.simplexHyperplaneProj` maps into `Convex.simplexHyperplane S`. -/
theorem simplexHyperplaneProj_mem [Nonempty S] (x : EuclideanSpace ℝ S) :
    simplexHyperplaneProj x ∈ Convex.simplexHyperplane S := by
  have hN : (Fintype.card S : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [Convex.mem_simplexHyperplane_iff]
  simp only [simplexHyperplaneProj_apply, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  field_simp [hN]; ring

/-- `PDE.simplexHyperplaneProj` is `C¹` with Fréchet derivative `Convex.simplexTangentProj S`. -/
theorem hasFDerivAt_simplexHyperplaneProj (x : EuclideanSpace ℝ S) :
    HasFDerivAt (simplexHyperplaneProj (S := S)) (Convex.simplexTangentProj S) x := by
  have haff : (simplexHyperplaneProj (S := S)) =
      fun y ↦ Convex.simplexTangentProj S y +
        ((Fintype.card S : ℝ)⁻¹ • WithLp.toLp 2 (fun _ : S ↦ (1 : ℝ))) := by
    ext y i
    simp only [simplexHyperplaneProj_apply, PiLp.add_apply, Convex.simplexTangentProj_apply,
      PiLp.smul_apply, smul_eq_mul, mul_one, sub_div, inv_eq_one_div]
    ring
  rw [haff]
  exact (Convex.simplexTangentProj S).hasFDerivAt.add_const _

/-- A test function `φ : EuclideanSpace ℝ S → ℝ` on `Convex.probSimplex S` is `C¹` on an open
neighborhood `U` of `Convex.probSimplex S` in `EuclideanSpace ℝ S`. By orthogonal projection
`PDE.simplexHyperplaneProj`, this agrees after restriction to `Convex.probSimplex S` with `C¹`
functions defined on relative neighborhoods in `Convex.simplexHyperplane S`. -/
def IsSimplexTestFun (φ : EuclideanSpace ℝ S → ℝ) : Prop :=
  ∃ U : Set (EuclideanSpace ℝ S), IsOpen U ∧ Convex.probSimplex S ⊆ U ∧ ContDiffOn ℝ 1 φ U

/-- Definitional unfolding of `PDE.IsSimplexTestFun`. -/
theorem isSimplexTestFun_def (φ : EuclideanSpace ℝ S → ℝ) :
    IsSimplexTestFun φ =
      (∃ U : Set (EuclideanSpace ℝ S),
        IsOpen U ∧ Convex.probSimplex S ⊆ U ∧ ContDiffOn ℝ 1 φ U) := by
  rw [IsSimplexTestFun]

@[simp, grind =] theorem isSimplexTestFun_iff (φ : EuclideanSpace ℝ S → ℝ) :
    IsSimplexTestFun φ ↔
      ∃ U : Set (EuclideanSpace ℝ S),
        IsOpen U ∧ Convex.probSimplex S ⊆ U ∧ ContDiffOn ℝ 1 φ U := by
  rw [isSimplexTestFun_def]

/-- Every globally `C¹` function is a simplex test function. -/
theorem isSimplexTestFun_of_contDiff {φ : EuclideanSpace ℝ S → ℝ} (hφ : ContDiff ℝ 1 φ) :
    IsSimplexTestFun φ :=
  ⟨Set.univ, isOpen_univ, subset_univ _, hφ.contDiffOn⟩

/-- Every simplex test function has a Fréchet derivative at every `η ∈ Convex.probSimplex S`. -/
theorem IsSimplexTestFun.hasFDerivAt {φ : EuclideanSpace ℝ S → ℝ} (hφ : IsSimplexTestFun φ)
    {η : EuclideanSpace ℝ S} (hη : η ∈ Convex.probSimplex S) :
    HasFDerivAt φ (fderiv ℝ φ η) η := by
  obtain ⟨U, hUopen, hUsub, hUcd⟩ := (isSimplexTestFun_iff φ).1 hφ
  exact (hUcd.differentiableOn one_ne_zero η (hUsub hη)).differentiableAt
    (hUopen.mem_nhds (hUsub hη)) |>.hasFDerivAt

/-- The ambient gradient vector `(InnerProductSpace.toDual ℝ _).symm (fderiv ℝ φ η)` of a test
function `φ` at `η`. -/
def ambientGrad (φ : EuclideanSpace ℝ S → ℝ) (η : EuclideanSpace ℝ S) : EuclideanSpace ℝ S :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ S)).symm (fderiv ℝ φ η)

/-- Definitional expansion of `PDE.ambientGrad`. -/
theorem ambientGrad_def (φ : EuclideanSpace ℝ S → ℝ) (η : EuclideanSpace ℝ S) :
    ambientGrad φ η = (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ S)).symm (fderiv ℝ φ η) := by
  rw [ambientGrad]

/-- Evaluation of `fderiv ℝ φ η` via `PDE.ambientGrad`. -/
@[simp] theorem inner_ambientGrad (φ : EuclideanSpace ℝ S → ℝ) (η h : EuclideanSpace ℝ S) :
    ⟪ambientGrad φ η, h⟫_ℝ = fderiv ℝ φ η h := by
  rw [ambientGrad_def]
  simp

/-- `PDE.IsSimplexTestFun` is closed under scalar multiplication. -/
theorem IsSimplexTestFun.const_mul {φ : EuclideanSpace ℝ S → ℝ} (hφ : IsSimplexTestFun φ) (c : ℝ) :
    IsSimplexTestFun (fun x ↦ c * φ x) := by
  obtain ⟨U, hUo, hUs, hUc⟩ := (isSimplexTestFun_iff φ).1 hφ
  exact (isSimplexTestFun_iff _).2 ⟨U, hUo, hUs, contDiffOn_const.mul hUc⟩

/-- Ambient gradient of `c * φ` at a point of `Convex.probSimplex S`. -/
theorem ambientGrad_const_mul {φ : EuclideanSpace ℝ S → ℝ} (hφ : IsSimplexTestFun φ) (c : ℝ)
    {η : EuclideanSpace ℝ S} (hη : η ∈ Convex.probSimplex S) :
    ambientGrad (fun x ↦ c * φ x) η = c • ambientGrad φ η := by
  have hd : HasFDerivAt (fun x ↦ c * φ x) (c • fderiv ℝ φ η) η :=
    (hφ.hasFDerivAt hη).const_mul c
  rw [ambientGrad_def, hd.fderiv, map_smul, ← ambientGrad_def]

/-- Ambient gradient of a function with known Fréchet gradient `g` at `η`. -/
theorem ambientGrad_eq_of_hasFDerivAt {φ : EuclideanSpace ℝ S → ℝ} {η g : EuclideanSpace ℝ S}
    (hd : HasFDerivAt φ (innerSL ℝ g) η) : ambientGrad φ η = g := by
  rw [ambientGrad_def, hd.fderiv]
  apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ S)).injective
  ext v
  simp [InnerProductSpace.toDual_apply_apply, innerSL_apply_apply]

/-- Composing a `C¹` function on an open neighborhood of `Convex.probSimplex S` with
`PDE.simplexHyperplaneProj` produces a simplex test function. -/
theorem isSimplexTestFun_comp_simplexHyperplaneProj {φ : EuclideanSpace ℝ S → ℝ}
    {U : Set (EuclideanSpace ℝ S)} (hUo : IsOpen U) (hUs : Convex.probSimplex S ⊆ U)
    (hUc : ContDiffOn ℝ 1 φ U) :
    IsSimplexTestFun (fun x ↦ φ (simplexHyperplaneProj x)) := by
  have hproj_cd : ContDiff ℝ 1 (simplexHyperplaneProj (S := S)) := by
    have haff : (simplexHyperplaneProj (S := S)) =
        fun y ↦ Convex.simplexTangentProj S y +
          ((Fintype.card S : ℝ)⁻¹ • WithLp.toLp 2 (fun _ : S ↦ (1 : ℝ))) := by
      ext y i
      simp only [simplexHyperplaneProj_apply, PiLp.add_apply, Convex.simplexTangentProj_apply,
        PiLp.smul_apply, smul_eq_mul, mul_one, sub_div, inv_eq_one_div]
      ring
    rw [haff]
    exact (Convex.simplexTangentProj S).contDiff.add contDiff_const
  refine (isSimplexTestFun_iff _).2 ⟨simplexHyperplaneProj ⁻¹' U, hUo.preimage hproj_cd.continuous,
    fun η hη ↦ ?_, hUc.comp hproj_cd.contDiffOn (fun _ hx ↦ hx)⟩
  simp only [mem_preimage,
    simplexHyperplaneProj_eq_self (Convex.probSimplex_subset_simplexHyperplane S hη)]
  exact hUs hη

end SimplexTestFun

/-! ### 2. Semicontinuous envelopes on a set -/

section Envelopes

variable {X : Type*} [TopologicalSpace X]

/-- Upper semicontinuous envelope `x ↦ limsup_{y → x, y ∈ s} f y` on `s`. -/
def uscEnvelopeOn (s : Set X) (f : X → ℝ) (x : X) : ℝ :=
  Filter.limsup f (𝓝[s] x)

/-- Definitional unfolding of `PDE.uscEnvelopeOn`. -/
theorem uscEnvelopeOn_def (s : Set X) (f : X → ℝ) (x : X) :
    uscEnvelopeOn s f x = Filter.limsup f (𝓝[s] x) := by
  rw [uscEnvelopeOn]

/-- Lower semicontinuous envelope `x ↦ liminf_{y → x, y ∈ s} f y` on `s`. -/
def lscEnvelopeOn (s : Set X) (f : X → ℝ) (x : X) : ℝ :=
  Filter.liminf f (𝓝[s] x)

/-- Definitional unfolding of `PDE.lscEnvelopeOn`. -/
theorem lscEnvelopeOn_def (s : Set X) (f : X → ℝ) (x : X) :
    lscEnvelopeOn s f x = Filter.liminf f (𝓝[s] x) := by
  rw [lscEnvelopeOn]

private lemma isBoundedUnder_le_of_abs_le {s : Set X} {f : X → ℝ} {M : ℝ}
    (hbdd : ∀ y ∈ s, |f y| ≤ M) (x : X) :
    Filter.IsBoundedUnder (· ≤ ·) (𝓝[s] x) f :=
  ⟨M, Filter.eventually_map.2
    (eventually_nhdsWithin_of_forall fun y hy ↦ (abs_le.1 (hbdd y hy)).2)⟩

private lemma isBoundedUnder_ge_of_abs_le {s : Set X} {f : X → ℝ} {M : ℝ}
    (hbdd : ∀ y ∈ s, |f y| ≤ M) (x : X) :
    Filter.IsBoundedUnder (· ≥ ·) (𝓝[s] x) f :=
  ⟨-M, Filter.eventually_map.2
    (eventually_nhdsWithin_of_forall fun y hy ↦ (abs_le.1 (hbdd y hy)).1)⟩

private lemma isCoboundedUnder_le_of_abs_le {s : Set X} {f : X → ℝ} {M : ℝ}
    (hbdd : ∀ y ∈ s, |f y| ≤ M) {x : X} (hx : x ∈ s) :
    Filter.IsCoboundedUnder (· ≤ ·) (𝓝[s] x) f := by
  have : (𝓝[s] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (subset_closure hx)
  exact (isBoundedUnder_ge_of_abs_le hbdd x).isCoboundedUnder_le

private lemma isCoboundedUnder_ge_of_abs_le {s : Set X} {f : X → ℝ} {M : ℝ}
    (hbdd : ∀ y ∈ s, |f y| ≤ M) {x : X} (hx : x ∈ s) :
    Filter.IsCoboundedUnder (· ≥ ·) (𝓝[s] x) f := by
  have : (𝓝[s] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (subset_closure hx)
  exact (isBoundedUnder_le_of_abs_le hbdd x).isCoboundedUnder_ge

/-- For a bounded function `f` on `s`, `f x ≤ uscEnvelopeOn s f x` for all `x ∈ s`. -/
theorem le_uscEnvelopeOn {s : Set X} {f : X → ℝ} {M : ℝ} (hbdd : ∀ y ∈ s, |f y| ≤ M)
    {x : X} (hx : x ∈ s) : f x ≤ uscEnvelopeOn s f x := by
  rw [uscEnvelopeOn_def]
  have hle : pure x ≤ 𝓝[s] x := pure_le_nhdsWithin hx
  have hcob : Filter.IsCoboundedUnder (· ≤ ·) (pure x) f := by
    refine ⟨-M, ?_⟩
    simp only [Filter.eventually_map, Filter.eventually_pure]
    exact fun _ h ↦ ((abs_le.1 (hbdd x hx)).1).trans h
  have hmono := Filter.limsup_le_limsup_of_le hle hcob (isBoundedUnder_le_of_abs_le hbdd x)
  simpa using hmono

/-- For a bounded function `f` on `s`, `lscEnvelopeOn s f x ≤ f x` for all `x ∈ s`. -/
theorem lscEnvelopeOn_le {s : Set X} {f : X → ℝ} {M : ℝ} (hbdd : ∀ y ∈ s, |f y| ≤ M)
    {x : X} (hx : x ∈ s) : lscEnvelopeOn s f x ≤ f x := by
  rw [lscEnvelopeOn_def]
  have hle : pure x ≤ 𝓝[s] x := pure_le_nhdsWithin hx
  have hcob : Filter.IsCoboundedUnder (· ≥ ·) (pure x) f := by
    refine ⟨M, ?_⟩
    simp only [Filter.eventually_map, Filter.eventually_pure]
    exact fun _ h ↦ h.trans (abs_le.1 (hbdd x hx)).2
  have hmono := Filter.liminf_le_liminf_of_le hle (isBoundedUnder_ge_of_abs_le hbdd x) hcob
  simpa using hmono

/-- Uniform bound on `PDE.uscEnvelopeOn` inherited from a uniform bound on `f`. -/
theorem abs_uscEnvelopeOn_le {s : Set X} {f : X → ℝ} {M : ℝ} (hbdd : ∀ y ∈ s, |f y| ≤ M)
    {x : X} (hx : x ∈ s) : |uscEnvelopeOn s f x| ≤ M := by
  have : (𝓝[s] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (subset_closure hx)
  refine abs_le.2 ⟨((abs_le.1 (hbdd x hx)).1).trans (le_uscEnvelopeOn hbdd hx), ?_⟩
  rw [uscEnvelopeOn_def]
  exact Filter.limsup_le_of_le (isCoboundedUnder_le_of_abs_le hbdd hx)
    (eventually_nhdsWithin_of_forall fun y hy ↦ (abs_le.1 (hbdd y hy)).2)

/-- Uniform bound on `PDE.lscEnvelopeOn` inherited from a uniform bound on `f`. -/
theorem abs_lscEnvelopeOn_le {s : Set X} {f : X → ℝ} {M : ℝ} (hbdd : ∀ y ∈ s, |f y| ≤ M)
    {x : X} (hx : x ∈ s) : |lscEnvelopeOn s f x| ≤ M := by
  have : (𝓝[s] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (subset_closure hx)
  refine abs_le.2 ⟨?_, (lscEnvelopeOn_le hbdd hx).trans (abs_le.1 (hbdd x hx)).2⟩
  rw [lscEnvelopeOn_def]
  exact Filter.le_liminf_of_le (isCoboundedUnder_ge_of_abs_le hbdd hx)
    (eventually_nhdsWithin_of_forall fun y hy ↦ (abs_le.1 (hbdd y hy)).1)

/-- `PDE.uscEnvelopeOn s f` is upper semicontinuous on `s`. -/
theorem upperSemicontinuousOn_uscEnvelopeOn {s : Set X} {f : X → ℝ} {M : ℝ}
    (hbdd : ∀ y ∈ s, |f y| ≤ M) : UpperSemicontinuousOn (uscEnvelopeOn s f) s := by
  intro x hx b hb
  rw [uscEnvelopeOn_def] at hb
  obtain ⟨c, hxc, hcb⟩ := exists_between hb
  have hev : ∀ᶠ y in 𝓝[s] x, f y < c :=
    Filter.eventually_lt_of_limsup_lt hxc (isBoundedUnder_le_of_abs_le hbdd x)
  rw [eventually_nhdsWithin_iff, _root_.eventually_nhds_iff] at hev
  obtain ⟨U, hUsub, hUopen, hxU⟩ := hev
  refine eventually_nhdsWithin_iff.2
    (Filter.mem_of_superset (hUopen.mem_nhds hxU) fun y hyU hys ↦ ?_)
  have : (𝓝[s] y).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (subset_closure hys)
  have hle : uscEnvelopeOn s f y ≤ c := by
    rw [uscEnvelopeOn_def]
    exact Filter.limsup_le_of_le (isCoboundedUnder_le_of_abs_le hbdd hys)
      (eventually_nhdsWithin_iff.2
        (Filter.mem_of_superset (hUopen.mem_nhds hyU) fun z hzU hzs ↦ (hUsub z hzU hzs).le))
  exact hle.trans_lt hcb

/-- `PDE.lscEnvelopeOn s f` is lower semicontinuous on `s`. -/
theorem lowerSemicontinuousOn_lscEnvelopeOn {s : Set X} {f : X → ℝ} {M : ℝ}
    (hbdd : ∀ y ∈ s, |f y| ≤ M) : LowerSemicontinuousOn (lscEnvelopeOn s f) s := by
  intro x hx a ha
  rw [lscEnvelopeOn_def] at ha
  obtain ⟨c, hac, hcx⟩ := exists_between ha
  have hev : ∀ᶠ y in 𝓝[s] x, c < f y :=
    Filter.eventually_lt_of_lt_liminf hcx (isBoundedUnder_ge_of_abs_le hbdd x)
  rw [eventually_nhdsWithin_iff, _root_.eventually_nhds_iff] at hev
  obtain ⟨U, hUsub, hUopen, hxU⟩ := hev
  refine eventually_nhdsWithin_iff.2
    (Filter.mem_of_superset (hUopen.mem_nhds hxU) fun y hyU hys ↦ ?_)
  have : (𝓝[s] y).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (subset_closure hys)
  have hge : c ≤ lscEnvelopeOn s f y := by
    rw [lscEnvelopeOn_def]
    exact Filter.le_liminf_of_le (isCoboundedUnder_ge_of_abs_le hbdd hys)
      (eventually_nhdsWithin_iff.2
        (Filter.mem_of_superset (hUopen.mem_nhds hyU) fun z hzU hzs ↦ (hUsub z hzU hzs).le))
  exact hac.trans_le hge

/-- On a first-countable space, `uscEnvelopeOn s f x` is attained along a sequence `y_n ∈ s`
converging to `x`. -/
theorem exists_seq_tendsto_uscEnvelopeOn [FirstCountableTopology X] {s : Set X} {f : X → ℝ}
    {M : ℝ} (hbdd : ∀ y ∈ s, |f y| ≤ M) {x : X} (hx : x ∈ s) :
    ∃ u : ℕ → X, (∀ n, u n ∈ s) ∧ Tendsto u atTop (𝓝 x) ∧
      Tendsto (f ∘ u) atTop (𝓝 (uscEnvelopeOn s f x)) := by
  have : (𝓝[s] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (subset_closure hx)
  obtain ⟨U, hUbasis, hUanti⟩ := (𝓝[s] x).exists_antitone_basis
  have hfreq : ∀ n, ∃ y ∈ U n ∩ s, uscEnvelopeOn s f x - ((n : ℝ) + 1)⁻¹ < f y := fun n ↦ by
    have hlt : uscEnvelopeOn s f x - ((n : ℝ) + 1)⁻¹ < Filter.limsup f (𝓝[s] x) := by
      rw [← uscEnvelopeOn_def]; linarith [show (0 : ℝ) < ((n : ℝ) + 1)⁻¹ by positivity]
    have hf := Filter.frequently_lt_of_lt_limsup (isCoboundedUnder_le_of_abs_le hbdd hx) hlt
    have hmem : U n ∩ s ∈ 𝓝[s] x :=
      Filter.inter_mem (hUbasis.mem_of_mem trivial) self_mem_nhdsWithin
    exact (hf.and_eventually hmem).exists.imp fun y ⟨hy1, hy2⟩ ↦ ⟨hy2, hy1⟩
  choose u hu_mem hu_gt using hfreq
  have hlim : Tendsto u atTop (𝓝[s] x) := hUbasis.tendsto_right_iff.2 fun n _ ↦
    Filter.eventually_atTop.2 ⟨n, fun m hm ↦ hUanti hm (hu_mem m).1⟩
  refine ⟨u, fun n ↦ (hu_mem n).2, hlim.mono_right nhdsWithin_le_nhds, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hlt_ev : ∀ᶠ y in 𝓝[s] x, f y < uscEnvelopeOn s f x + ε :=
    Filter.eventually_lt_of_limsup_lt (by rw [← uscEnvelopeOn_def]; linarith)
      (isBoundedUnder_le_of_abs_le hbdd x)
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.1 (hlim.eventually hlt_ev)
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt ε⁻¹
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  have hupper : f (u n) < uscEnvelopeOn s f x + ε := hN₁ n (le_trans (le_max_left _ _) hn)
  have hinv : ((n : ℝ) + 1)⁻¹ < ε := by
    have hgt : ε⁻¹ < (n : ℝ) + 1 := by
      have hN2n : (N₂ : ℝ) ≤ (n : ℝ) := Nat.cast_le.2 (le_trans (le_max_right _ _) hn)
      linarith
    simpa using inv_strictAnti₀ (inv_pos.2 hε) hgt
  have hlower : uscEnvelopeOn s f x - ε < f (u n) := by linarith [hu_gt n]
  rw [Real.dist_eq, abs_lt]
  exact ⟨by dsimp [Function.comp]; linarith, by dsimp [Function.comp]; linarith⟩

/-- On a first-countable space, `lscEnvelopeOn s f x` is attained along a sequence `y_n ∈ s`
converging to `x`. -/
theorem exists_seq_tendsto_lscEnvelopeOn [FirstCountableTopology X] {s : Set X} {f : X → ℝ}
    {M : ℝ} (hbdd : ∀ y ∈ s, |f y| ≤ M) {x : X} (hx : x ∈ s) :
    ∃ u : ℕ → X, (∀ n, u n ∈ s) ∧ Tendsto u atTop (𝓝 x) ∧
      Tendsto (f ∘ u) atTop (𝓝 (lscEnvelopeOn s f x)) := by
  have : (𝓝[s] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (subset_closure hx)
  obtain ⟨U, hUbasis, hUanti⟩ := (𝓝[s] x).exists_antitone_basis
  have hfreq : ∀ n, ∃ y ∈ U n ∩ s, f y < lscEnvelopeOn s f x + ((n : ℝ) + 1)⁻¹ := fun n ↦ by
    have hlt : Filter.liminf f (𝓝[s] x) < lscEnvelopeOn s f x + ((n : ℝ) + 1)⁻¹ := by
      rw [← lscEnvelopeOn_def]; linarith [show (0 : ℝ) < ((n : ℝ) + 1)⁻¹ by positivity]
    have hf := Filter.frequently_lt_of_liminf_lt (isCoboundedUnder_ge_of_abs_le hbdd hx) hlt
    have hmem : U n ∩ s ∈ 𝓝[s] x :=
      Filter.inter_mem (hUbasis.mem_of_mem trivial) self_mem_nhdsWithin
    exact (hf.and_eventually hmem).exists.imp fun y ⟨hy1, hy2⟩ ↦ ⟨hy2, hy1⟩
  choose u hu_mem hu_lt using hfreq
  have hlim : Tendsto u atTop (𝓝[s] x) := hUbasis.tendsto_right_iff.2 fun n _ ↦
    Filter.eventually_atTop.2 ⟨n, fun m hm ↦ hUanti hm (hu_mem m).1⟩
  refine ⟨u, fun n ↦ (hu_mem n).2, hlim.mono_right nhdsWithin_le_nhds, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hgt_ev : ∀ᶠ y in 𝓝[s] x, lscEnvelopeOn s f x - ε < f y :=
    Filter.eventually_lt_of_lt_liminf (by rw [← lscEnvelopeOn_def]; linarith)
      (isBoundedUnder_ge_of_abs_le hbdd x)
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.1 (hlim.eventually hgt_ev)
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt ε⁻¹
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  have hlower : lscEnvelopeOn s f x - ε < f (u n) := hN₁ n (le_trans (le_max_left _ _) hn)
  have hinv : ((n : ℝ) + 1)⁻¹ < ε := by
    have hgt : ε⁻¹ < (n : ℝ) + 1 := by
      have hN2n : (N₂ : ℝ) ≤ (n : ℝ) := Nat.cast_le.2 (le_trans (le_max_right _ _) hn)
      linarith
    simpa using inv_strictAnti₀ (inv_pos.2 hε) hgt
  have hupper : f (u n) < lscEnvelopeOn s f x + ε := by linarith [hu_lt n]
  rw [Real.dist_eq, abs_lt]
  exact ⟨by dsimp [Function.comp]; linarith, by dsimp [Function.comp]; linarith⟩

/-- If `uscEnvelopeOn s f x ≤ lscEnvelopeOn s f x` on `s`, then `f` is continuous on `s` and
agrees with both envelopes on `s`. -/
theorem continuousOn_of_uscEnvelopeOn_le_lscEnvelopeOn {s : Set X} {f : X → ℝ} {M : ℝ}
    (hbdd : ∀ y ∈ s, |f y| ≤ M) (hle : ∀ x ∈ s, uscEnvelopeOn s f x ≤ lscEnvelopeOn s f x) :
    ContinuousOn f s ∧ EqOn (uscEnvelopeOn s f) f s ∧ EqOn (lscEnvelopeOn s f) f s := by
  have heqU : EqOn (uscEnvelopeOn s f) f s := fun x hx ↦
    le_antisymm ((hle x hx).trans (lscEnvelopeOn_le hbdd hx)) (le_uscEnvelopeOn hbdd hx)
  have heqL : EqOn (lscEnvelopeOn s f) f s := fun x hx ↦
    le_antisymm (lscEnvelopeOn_le hbdd hx) ((le_uscEnvelopeOn hbdd hx).trans (hle x hx))
  have husc : UpperSemicontinuousOn f s := fun x hx b hb ↦ by
    have hb' : uscEnvelopeOn s f x < b := by simpa only [heqU hx] using hb
    have h' := upperSemicontinuousOn_uscEnvelopeOn hbdd x hx b hb'
    exact (h'.and self_mem_nhdsWithin).mono fun y ⟨hy1, hy2⟩ ↦ by
      simpa only [heqU hy2] using hy1
  have hlsc : LowerSemicontinuousOn f s := fun x hx a ha ↦ by
    have ha' : a < lscEnvelopeOn s f x := by simpa only [heqL hx] using ha
    have h' := lowerSemicontinuousOn_lscEnvelopeOn hbdd x hx a ha'
    exact (h'.and self_mem_nhdsWithin).mono fun y ⟨hy1, hy2⟩ ↦ by
      simpa only [heqL hy2] using hy1
  refine ⟨fun x hx ↦ continuousWithinAt_iff_lower_upperSemicontinuousWithinAt.2
    ⟨hlsc x hx, husc x hx⟩, heqU, heqL⟩

end Envelopes

/-! ### 3. Closed-simplex viscosity solutions -/

section SimplexViscosityDefs

variable {S : Type*} [Fintype S]

/-- Closed-simplex Crandall–Lions **viscosity subsolution** of `ρ * u(η) - H(η, Du(η)) = 0` on
`Convex.probSimplex S`: `u` is bounded and upper semicontinuous on `Convex.probSimplex S`, and
whenever `u - φ` attains a local maximum at `η₀ ∈ Convex.probSimplex S` relative to
`Convex.probSimplex S` for a simplex test function `φ`, one has
`ρ * u η₀ - H η₀ (ambientGrad φ η₀) ≤ 0`. -/
def IsSimplexViscositySubsol (ρ : ℝ) (H : EuclideanSpace ℝ S → EuclideanSpace ℝ S → ℝ)
    (u : EuclideanSpace ℝ S → ℝ) : Prop :=
  (∃ M : ℝ, ∀ η ∈ Convex.probSimplex S, |u η| ≤ M) ∧
  UpperSemicontinuousOn u (Convex.probSimplex S) ∧
  ∀ ⦃φ : EuclideanSpace ℝ S → ℝ⦄ ⦃η₀ : EuclideanSpace ℝ S⦄,
    IsSimplexTestFun φ → η₀ ∈ Convex.probSimplex S →
    IsLocalMaxOn (fun η ↦ u η - φ η) (Convex.probSimplex S) η₀ →
    ρ * u η₀ - H η₀ (ambientGrad φ η₀) ≤ 0

/-- Definitional unfolding of `PDE.IsSimplexViscositySubsol`. -/
theorem isSimplexViscositySubsol_def (ρ : ℝ) (H : EuclideanSpace ℝ S → EuclideanSpace ℝ S → ℝ)
    (u : EuclideanSpace ℝ S → ℝ) :
    IsSimplexViscositySubsol ρ H u =
      ((∃ M : ℝ, ∀ η ∈ Convex.probSimplex S, |u η| ≤ M) ∧
      UpperSemicontinuousOn u (Convex.probSimplex S) ∧
      ∀ ⦃φ : EuclideanSpace ℝ S → ℝ⦄ ⦃η₀ : EuclideanSpace ℝ S⦄,
        IsSimplexTestFun φ → η₀ ∈ Convex.probSimplex S →
        IsLocalMaxOn (fun η ↦ u η - φ η) (Convex.probSimplex S) η₀ →
        ρ * u η₀ - H η₀ (ambientGrad φ η₀) ≤ 0) := by
  rw [IsSimplexViscositySubsol]

@[simp, grind =] theorem isSimplexViscositySubsol_iff {ρ : ℝ}
    {H : EuclideanSpace ℝ S → EuclideanSpace ℝ S → ℝ} {u : EuclideanSpace ℝ S → ℝ} :
    IsSimplexViscositySubsol ρ H u ↔
      (∃ M : ℝ, ∀ η ∈ Convex.probSimplex S, |u η| ≤ M) ∧
      UpperSemicontinuousOn u (Convex.probSimplex S) ∧
      ∀ ⦃φ : EuclideanSpace ℝ S → ℝ⦄ ⦃η₀ : EuclideanSpace ℝ S⦄,
        IsSimplexTestFun φ → η₀ ∈ Convex.probSimplex S →
        IsLocalMaxOn (fun η ↦ u η - φ η) (Convex.probSimplex S) η₀ →
        ρ * u η₀ - H η₀ (ambientGrad φ η₀) ≤ 0 := by
  rw [isSimplexViscositySubsol_def]

/-- Closed-simplex Crandall–Lions **viscosity supersolution** of `ρ * u(η) - H(η, Du(η)) = 0` on
`Convex.probSimplex S`. -/
def IsSimplexViscositySupersol (ρ : ℝ) (H : EuclideanSpace ℝ S → EuclideanSpace ℝ S → ℝ)
    (u : EuclideanSpace ℝ S → ℝ) : Prop :=
  (∃ M : ℝ, ∀ η ∈ Convex.probSimplex S, |u η| ≤ M) ∧
  LowerSemicontinuousOn u (Convex.probSimplex S) ∧
  ∀ ⦃φ : EuclideanSpace ℝ S → ℝ⦄ ⦃η₀ : EuclideanSpace ℝ S⦄,
    IsSimplexTestFun φ → η₀ ∈ Convex.probSimplex S →
    IsLocalMinOn (fun η ↦ u η - φ η) (Convex.probSimplex S) η₀ →
    0 ≤ ρ * u η₀ - H η₀ (ambientGrad φ η₀)

/-- Definitional unfolding of `PDE.IsSimplexViscositySupersol`. -/
theorem isSimplexViscositySupersol_def (ρ : ℝ) (H : EuclideanSpace ℝ S → EuclideanSpace ℝ S → ℝ)
    (u : EuclideanSpace ℝ S → ℝ) :
    IsSimplexViscositySupersol ρ H u =
      ((∃ M : ℝ, ∀ η ∈ Convex.probSimplex S, |u η| ≤ M) ∧
      LowerSemicontinuousOn u (Convex.probSimplex S) ∧
      ∀ ⦃φ : EuclideanSpace ℝ S → ℝ⦄ ⦃η₀ : EuclideanSpace ℝ S⦄,
        IsSimplexTestFun φ → η₀ ∈ Convex.probSimplex S →
        IsLocalMinOn (fun η ↦ u η - φ η) (Convex.probSimplex S) η₀ →
        0 ≤ ρ * u η₀ - H η₀ (ambientGrad φ η₀)) := by
  rw [IsSimplexViscositySupersol]

@[simp, grind =] theorem isSimplexViscositySupersol_iff {ρ : ℝ}
    {H : EuclideanSpace ℝ S → EuclideanSpace ℝ S → ℝ} {u : EuclideanSpace ℝ S → ℝ} :
    IsSimplexViscositySupersol ρ H u ↔
      (∃ M : ℝ, ∀ η ∈ Convex.probSimplex S, |u η| ≤ M) ∧
      LowerSemicontinuousOn u (Convex.probSimplex S) ∧
      ∀ ⦃φ : EuclideanSpace ℝ S → ℝ⦄ ⦃η₀ : EuclideanSpace ℝ S⦄,
        IsSimplexTestFun φ → η₀ ∈ Convex.probSimplex S →
        IsLocalMinOn (fun η ↦ u η - φ η) (Convex.probSimplex S) η₀ →
        0 ≤ ρ * u η₀ - H η₀ (ambientGrad φ η₀) := by
  rw [isSimplexViscositySupersol_def]

/-- Closed-simplex **viscosity solution** of `ρ * u(η) - H(η, Du(η)) = 0` on
`Convex.probSimplex S`: both a viscosity subsolution and a viscosity supersolution (hence
continuous on `Convex.probSimplex S`). -/
def IsSimplexViscositySol (ρ : ℝ) (H : EuclideanSpace ℝ S → EuclideanSpace ℝ S → ℝ)
    (u : EuclideanSpace ℝ S → ℝ) : Prop :=
  IsSimplexViscositySubsol ρ H u ∧ IsSimplexViscositySupersol ρ H u

/-- Definitional unfolding of `PDE.IsSimplexViscositySol`. -/
theorem isSimplexViscositySol_def (ρ : ℝ) (H : EuclideanSpace ℝ S → EuclideanSpace ℝ S → ℝ)
    (u : EuclideanSpace ℝ S → ℝ) :
    IsSimplexViscositySol ρ H u =
      (IsSimplexViscositySubsol ρ H u ∧ IsSimplexViscositySupersol ρ H u) := by
  rw [IsSimplexViscositySol]

@[simp, grind =] theorem isSimplexViscositySol_iff {ρ : ℝ}
    {H : EuclideanSpace ℝ S → EuclideanSpace ℝ S → ℝ} {u : EuclideanSpace ℝ S → ℝ} :
    IsSimplexViscositySol ρ H u ↔
      IsSimplexViscositySubsol ρ H u ∧ IsSimplexViscositySupersol ρ H u := by
  rw [isSimplexViscositySol_def]

/-- Every closed-simplex viscosity solution is continuous on `Convex.probSimplex S`. -/
theorem IsSimplexViscositySol.continuousOn {ρ : ℝ}
    {H : EuclideanSpace ℝ S → EuclideanSpace ℝ S → ℝ} {u : EuclideanSpace ℝ S → ℝ}
    (hu : IsSimplexViscositySol ρ H u) : ContinuousOn u (Convex.probSimplex S) := by
  have hu' := (isSimplexViscositySol_iff.1 hu)
  exact fun x hx ↦ continuousWithinAt_iff_lower_upperSemicontinuousWithinAt.2
    ⟨(isSimplexViscositySupersol_iff.1 hu'.2).2.1 x hx,
     (isSimplexViscositySubsol_iff.1 hu'.1).2.1 x hx⟩

/-- Negation-scaling duality: for `c > 0`, `u` is a viscosity supersolution of `ρ u - H(η, Du) ≥ 0`
iff `-c * u` is a viscosity subsolution of `ρ w - (-c * H(η, (-c)⁻¹ • Dw)) ≤ 0`. -/
theorem isSimplexViscositySupersol_iff_subsol_neg_mul {ρ c : ℝ} (hc : 0 < c)
    {H : EuclideanSpace ℝ S → EuclideanSpace ℝ S → ℝ} {u : EuclideanSpace ℝ S → ℝ} :
    IsSimplexViscositySupersol ρ H u ↔
      IsSimplexViscositySubsol ρ (fun η p ↦ -c * H η ((-c)⁻¹ • p)) (fun η ↦ -c * u η) := by
  have hnc : -c ≠ 0 := by linarith
  rw [isSimplexViscositySupersol_iff, isSimplexViscositySubsol_iff]
  constructor
  · rintro ⟨⟨M, hM⟩, hlsc, hmin⟩
    refine ⟨⟨c * M, fun η hη ↦ ?_⟩, ?_, ?_⟩
    · rw [abs_mul, abs_neg, abs_of_pos hc]; exact mul_le_mul_of_nonneg_left (hM η hη) hc.le
    · intro x hx b hb
      have hgt : -b / c < u x := (div_lt_iff₀ hc).2 (by dsimp at hb; linarith)
      have h' := hlsc x hx (-b / c) hgt
      filter_upwards [h'] with y hy
      have hmul := mul_lt_mul_of_pos_left hy hc
      rw [mul_div_cancel₀ _ hc.ne'] at hmul
      linarith
    · intro φ η₀ hφ hη₀ hmax
      let ψ : EuclideanSpace ℝ S → ℝ := fun x ↦ (-c)⁻¹ * φ x
      have hψ : IsSimplexTestFun ψ := hφ.const_mul (-c)⁻¹
      have hminψ : IsLocalMinOn (fun η ↦ u η - ψ η) (Convex.probSimplex S) η₀ := by
        filter_upwards [hmax] with η hη
        have h1 : -c * u η - φ η ≤ -c * u η₀ - φ η₀ := hη
        have h2 : (-c) * (u η - ψ η) = -c * u η - φ η := by
          dsimp only [ψ]; field_simp [hnc]; ring
        have h3 : (-c) * (u η₀ - ψ η₀) = -c * u η₀ - φ η₀ := by
          dsimp only [ψ]; field_simp [hnc]; ring
        nlinarith
      have hineq := hmin hψ hη₀ hminψ
      have hg : ambientGrad ψ η₀ = (-c)⁻¹ • ambientGrad φ η₀ :=
        ambientGrad_const_mul hφ (-c)⁻¹ hη₀
      rw [hg] at hineq
      nlinarith
  · rintro ⟨⟨M, hM⟩, husc, hmax⟩
    refine ⟨⟨M / c, fun η hη ↦ ?_⟩, ?_, ?_⟩
    · rw [le_div_iff₀ hc, mul_comm]
      have := hM η hη; rwa [abs_mul, abs_neg, abs_of_pos hc] at this
    · intro x hx a ha
      have h' := husc x hx (-c * a) (by dsimp; nlinarith)
      filter_upwards [h'] with y hy; nlinarith
    · intro φ η₀ hφ hη₀ hmin
      let ψ : EuclideanSpace ℝ S → ℝ := fun x ↦ -c * φ x
      have hψ : IsSimplexTestFun ψ := hφ.const_mul (-c)
      have hmaxψ : IsLocalMaxOn (fun η ↦ -c * u η - ψ η) (Convex.probSimplex S) η₀ := by
        filter_upwards [hmin] with η hη
        have h1 : u η₀ - φ η₀ ≤ u η - φ η := hη
        dsimp only [ψ]; nlinarith
      have hineq := hmax hψ hη₀ hmaxψ
      have hg : ambientGrad ψ η₀ = (-c) • ambientGrad φ η₀ := ambientGrad_const_mul hφ (-c) hη₀
      rw [hg, smul_smul, inv_mul_cancel₀ hnc, one_smul] at hineq
      nlinarith

private lemma contDiff_norm_sq_sub (c : EuclideanSpace ℝ S) :
    ContDiff ℝ 1 (fun η : EuclideanSpace ℝ S ↦ ‖η - c‖ ^ 2) :=
  (contDiff_id.sub contDiff_const).norm_sq ℝ

private lemma hasFDerivAt_norm_sq_sub (x c : EuclideanSpace ℝ S) :
    HasFDerivAt (fun η : EuclideanSpace ℝ S ↦ ‖η - c‖ ^ 2) ((2 : ℝ) • innerSL ℝ (x - c)) x := by
  have h1 : HasFDerivAt (fun η : EuclideanSpace ℝ S ↦ η - c)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ S)) x := (hasFDerivAt_id x).sub_const c
  have h2 := h1.norm_sq
  convert h2 using 1
  ext v
  simp only [smul_apply, innerSL_apply_apply, ContinuousLinearMap.comp_id,
    smul_eq_mul, real_inner_comm]
  ring

/-- Pointwise classical evaluation of a closed-simplex viscosity solution at a point `η₀` where `u`
admits a quadratic first-order expansion `|u η - u η₀ - ⟪g, η - η₀⟫| ≤ C * ‖η - η₀‖^2` on
`Convex.probSimplex S` (in particular at every interior point of a locally `C^{1,1}` viscosity
solution). -/
theorem eq_of_isSimplexViscositySol_of_abs_quad_bound {ρ : ℝ}
    {H : EuclideanSpace ℝ S → EuclideanSpace ℝ S → ℝ} {u : EuclideanSpace ℝ S → ℝ}
    (hu : IsSimplexViscositySol ρ H u) {η₀ g : EuclideanSpace ℝ S} {C : ℝ}
    (hη₀ : η₀ ∈ Convex.probSimplex S)
    (hquad : ∀ η ∈ Convex.probSimplex S, |u η - u η₀ - ⟪g, η - η₀⟫_ℝ| ≤ C * ‖η - η₀‖ ^ 2) :
    ρ * u η₀ = H η₀ g := by
  have hu' := isSimplexViscositySol_iff.1 hu
  have hsub := isSimplexViscositySubsol_iff.1 hu'.1
  have hsup := isSimplexViscositySupersol_iff.1 hu'.2
  have hlin_cd : ContDiff ℝ 1 (fun η : EuclideanSpace ℝ S ↦ ⟪g, η - η₀⟫_ℝ) :=
    (innerSL ℝ g).contDiff.comp (contDiff_id.sub contDiff_const)
  have hlin_fd : HasFDerivAt (fun η : EuclideanSpace ℝ S ↦ u η₀ + ⟪g, η - η₀⟫_ℝ)
      (innerSL ℝ g) η₀ := by
    have h2 : HasFDerivAt (fun η : EuclideanSpace ℝ S ↦ ⟪g, η - η₀⟫_ℝ) (innerSL ℝ g) η₀ := by
      have heq : (fun η : EuclideanSpace ℝ S ↦ ⟪g, η - η₀⟫_ℝ) =
          fun η ↦ (innerSL ℝ g) η - ⟪g, η₀⟫_ℝ := by ext η; simp [inner_sub_right]
      rw [heq]
      exact (innerSL ℝ g).hasFDerivAt.sub_const ⟪g, η₀⟫_ℝ
    exact h2.const_add (u η₀)
  have hsq_fd : HasFDerivAt (fun η : EuclideanSpace ℝ S ↦ C * ‖η - η₀‖ ^ 2)
      (0 : EuclideanSpace ℝ S →L[ℝ] ℝ) η₀ := by
    have h := (hasFDerivAt_norm_sq_sub η₀ η₀).const_mul C
    simpa [sub_self] using h
  have hsub_le : ρ * u η₀ ≤ H η₀ g := by
    let φ : EuclideanSpace ℝ S → ℝ := fun η ↦ u η₀ + ⟪g, η - η₀⟫_ℝ + C * ‖η - η₀‖ ^ 2
    have hφ_cd : ContDiff ℝ 1 φ :=
      (contDiff_const.add hlin_cd).add (contDiff_const.mul (contDiff_norm_sq_sub η₀))
    have hφ_grad : ambientGrad φ η₀ = g :=
      ambientGrad_eq_of_hasFDerivAt (by simpa [φ] using hlin_fd.fun_add hsq_fd)
    have hmax : IsLocalMaxOn (fun η ↦ u η - φ η) (Convex.probSimplex S) η₀ := by
      refine Filter.eventually_of_mem self_mem_nhdsWithin fun η hη ↦ ?_
      have hbd := (abs_le.1 (hquad η hη)).2
      simp only [φ, sub_self, inner_zero_right, norm_zero, sq, mul_zero, add_zero]
      linarith
    have hineq := hsub.2.2 (isSimplexTestFun_of_contDiff hφ_cd) hη₀ hmax
    rw [hφ_grad] at hineq
    linarith
  have hsup_ge : H η₀ g ≤ ρ * u η₀ := by
    let φ : EuclideanSpace ℝ S → ℝ := fun η ↦ u η₀ + ⟪g, η - η₀⟫_ℝ - C * ‖η - η₀‖ ^ 2
    have hφ_cd : ContDiff ℝ 1 φ :=
      (contDiff_const.add hlin_cd).sub (contDiff_const.mul (contDiff_norm_sq_sub η₀))
    have hφ_grad : ambientGrad φ η₀ = g :=
      ambientGrad_eq_of_hasFDerivAt (by simpa [φ] using hlin_fd.fun_sub hsq_fd)
    have hmin : IsLocalMinOn (fun η ↦ u η - φ η) (Convex.probSimplex S) η₀ := by
      refine Filter.eventually_of_mem self_mem_nhdsWithin fun η hη ↦ ?_
      have hbd := (abs_le.1 (hquad η hη)).1
      simp only [φ, sub_self, inner_zero_right, norm_zero, sq, mul_zero, add_zero, sub_zero]
      linarith
    have hineq := hsup.2.2 (isSimplexTestFun_of_contDiff hφ_cd) hη₀ hmin
    rw [hφ_grad] at hineq
    linarith
  exact le_antisymm hsub_le hsup_ge

end SimplexViscosityDefs

end PDE
