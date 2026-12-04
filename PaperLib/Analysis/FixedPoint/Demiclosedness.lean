module

public import PaperLib.Analysis.FixedPoint.KrasnoselskiiAveraging
public import Mathlib.Analysis.Convex.Uniform
public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import Mathlib.Analysis.Normed.Lp.lpSpace

import PaperLib.Analysis.BanachLocalTheory.MaureyPisier
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.InnerProductSpace.l2Space
import TauCeti.Analysis.Normed.Lp.Dual
import TauCeti.Analysis.LocallyConvex.Mazur
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Demiclosedness Principle in Uniformly Convex Normed Spaces

This module defines demiclosedness on a subset (`IsDemiclosedAtOn`, `IsDemiclosedOn`) for maps on
real normed spaces and proves Browder's demiclosedness principle for nonexpansive maps on closed
convex subsets of uniformly convex real normed spaces without assuming completeness:

- **Demiclosedness predicates and API**: `IsDemiclosedAtOn`, `IsDemiclosedOn`, unfolding lemmas,
  fixed-point extraction (`IsDemiclosedAtOn.mem_fixedPointsOn`), scalar-shift and scaling
  characterizations, and compactness/proper-space criteria (`IsCompact.isDemiclosedOn`,
  `isDemiclosedOn_of_properSpace`).
- **Browder's demiclosedness principle**: every nonexpansive map $K$ on a closed convex subset
  $C$ of a uniformly convex real normed space $E$ has $I - K$ demiclosed on $C$
  (`IsNonexpansiveOn.isDemiclosedAtOn_sub_zero`, `IsNonexpansiveOn.isDemiclosedOn_sub`),
  proved via Maurey--Pisier nontrivial Rademacher type (excluding finite representability of
  $\ell^1(\mathbb{N})$), Maurey's empirical approximation, Göhde's dyadic midpoint tree lemma, and
  Mazur's lemma.
- **Krasnoselskii-averaged and Hilbert strictly pseudocontractive extensions**:
  `isDemiclosedOn_sub_of_isNonexpansiveOn_krasnoselskiiAvg` and
  `IsStrictlyPseudocontractiveOn.isDemiclosedOn_sub`.
- **Examples and hypothesis-sharpness counterexamples**: positive demiclosedness on
  $\ell^2(\mathbb{N})$ and $[-1, 1] \subseteq \mathbb{R}$, together with separating counterexamples
  showing that uniform convexity (on $\ell^2(\mathbb{N}) \times \mathbb{R}$), closedness of $C$,
  convexity of $C$ (on the unit sphere of $\ell^2(\mathbb{N})$), and nonexpansiveness cannot be
  omitted.

## Main declarations

- `IsDemiclosedAtOn`, `isDemiclosedAtOn_def`, `isDemiclosedAtOn_iff`
- `IsDemiclosedOn`, `isDemiclosedOn_def`, `isDemiclosedOn_iff`,
  `IsDemiclosedOn.isDemiclosedAtOn`
- `IsDemiclosedAtOn.mem_fixedPointsOn`,
  `IsDemiclosedAtOn.mem_fixedPointsOn_of_tendsto_norm_sub_zero`, `isDemiclosedAtOn_smul_iff`,
  `isDemiclosedOn_smul_iff`, `isDemiclosedAtOn_sub_iff_add_const`, `isDemiclosedOn_sub_iff`,
  `IsCompact.isDemiclosedOn`, `isDemiclosedOn_of_properSpace`
- `IsNonexpansiveOn.isDemiclosedAtOn_sub_zero`, `IsNonexpansiveOn.isDemiclosedOn_sub`,
  `IsNonexpansiveOn.isDemiclosedAtOn_sub`,
  `IsNonexpansiveOn.mem_fixedPointsOn_of_tendsto_weak_of_tendsto_norm_sub_zero`,
  `IsNonexpansiveOn.mem_fixedPointsOn_of_tendsto_weak_of_tendsto_sub_zero`,
  `isDemiclosedOn_sub_of_isNonexpansiveOn_krasnoselskiiAvg`,
  `IsStrictlyPseudocontractiveOn.isDemiclosedOn_sub`
- `isDemiclosedOn_sub_lp_two`, `isDemiclosedOn_sub_neg_Icc`,
  `not_isDemiclosedAtOn_closedBall_lp_two_prod_real`, `not_isDemiclosedAtOn_Ioo_real`,
  `not_isDemiclosedAtOn_sphere_lp_two`, `not_isDemiclosedAtOn_continuous_closedBall_lp_two`
-/

open Bornology Filter Metric Set
open scoped BigOperators ENNReal NNReal Topology

section DemiclosednessDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A map `f : E → E` on a real normed space `E` is **demiclosed on `C` at `y`** if whenever a
sequence `(u n)` in `C` converges weakly to `x` and `(f (u n))` converges in norm to `y`,
then `x ∈ C` and `f x = y`. -/
@[expose] public def IsDemiclosedAtOn (C : Set E) (f : E → E) (y : E) : Prop :=
  ∀ ⦃u : ℕ → E⦄ ⦃x : E⦄, (∀ n, u n ∈ C) →
    Tendsto (fun n ↦ toWeakSpace ℝ E (u n)) atTop (𝓝 (toWeakSpace ℝ E x)) →
    Tendsto (fun n ↦ f (u n)) atTop (𝓝 y) →
    x ∈ C ∧ f x = y

/-- Definitional equality for `IsDemiclosedAtOn`. -/
public theorem isDemiclosedAtOn_def (C : Set E) (f : E → E) (y : E) :
    IsDemiclosedAtOn C f y =
      (∀ ⦃u : ℕ → E⦄ ⦃x : E⦄, (∀ n, u n ∈ C) →
        Tendsto (fun n ↦ toWeakSpace ℝ E (u n)) atTop (𝓝 (toWeakSpace ℝ E x)) →
        Tendsto (fun n ↦ f (u n)) atTop (𝓝 y) →
        x ∈ C ∧ f x = y) := rfl

/-- Unfolding equivalence for `IsDemiclosedAtOn`. -/
public theorem isDemiclosedAtOn_iff {C : Set E} {f : E → E} {y : E} :
    IsDemiclosedAtOn C f y ↔
      ∀ ⦃u : ℕ → E⦄ ⦃x : E⦄, (∀ n, u n ∈ C) →
        Tendsto (fun n ↦ toWeakSpace ℝ E (u n)) atTop (𝓝 (toWeakSpace ℝ E x)) →
        Tendsto (fun n ↦ f (u n)) atTop (𝓝 y) →
        x ∈ C ∧ f x = y := Iff.rfl

/-- A map `f : E → E` on a real normed space `E` is **demiclosed on `C`** if it is demiclosed on
`C` at every `y : E`. -/
@[expose] public def IsDemiclosedOn (C : Set E) (f : E → E) : Prop :=
  ∀ y : E, IsDemiclosedAtOn C f y

/-- Definitional equality for `IsDemiclosedOn`. -/
public theorem isDemiclosedOn_def (C : Set E) (f : E → E) :
    IsDemiclosedOn C f = (∀ y : E, IsDemiclosedAtOn C f y) := rfl

/-- Unfolding equivalence for `IsDemiclosedOn`. -/
public theorem isDemiclosedOn_iff {C : Set E} {f : E → E} :
    IsDemiclosedOn C f ↔ ∀ y : E, IsDemiclosedAtOn C f y := Iff.rfl

/-- Specializing `IsDemiclosedOn` at a point `y : E`. -/
public theorem IsDemiclosedOn.isDemiclosedAtOn {C : Set E} {f : E → E} (hf : IsDemiclosedOn C f)
    (y : E) : IsDemiclosedAtOn C f y := hf y

/-- If `x ↦ x - K x` is demiclosed on `C` at `0`, then the weak limit `x` of any sequence
`(u n)` in `C` with `u n - K (u n) → 0` in norm belongs to `fixedPointsOn C K`. -/
public theorem IsDemiclosedAtOn.mem_fixedPointsOn {C : Set E} {K : E → E}
    (hdemi : IsDemiclosedAtOn C (fun x ↦ x - K x) 0) {u : ℕ → E} {x : E}
    (huC : ∀ n, u n ∈ C)
    (hu_weak : Tendsto (fun n ↦ toWeakSpace ℝ E (u n)) atTop (𝓝 (toWeakSpace ℝ E x)))
    (hu_sub : Tendsto (fun n ↦ u n - K (u n)) atTop (𝓝 0)) :
    x ∈ fixedPointsOn C K := by
  obtain ⟨hxC, hx⟩ := (isDemiclosedAtOn_iff.mp hdemi) huC hu_weak hu_sub
  exact mem_fixedPointsOn_iff.mpr ⟨hxC, (sub_eq_zero.mp hx).symm⟩

/-- Variant of `IsDemiclosedAtOn.mem_fixedPointsOn` assuming `‖K (u n) - u n‖ → 0`. -/
public theorem IsDemiclosedAtOn.mem_fixedPointsOn_of_tendsto_norm_sub_zero {C : Set E} {K : E → E}
    (hdemi : IsDemiclosedAtOn C (fun x ↦ x - K x) 0) {u : ℕ → E} {x : E}
    (huC : ∀ n, u n ∈ C)
    (hu_weak : Tendsto (fun n ↦ toWeakSpace ℝ E (u n)) atTop (𝓝 (toWeakSpace ℝ E x)))
    (hu_afps : Tendsto (fun n ↦ ‖K (u n) - u n‖) atTop (𝓝 0)) :
    x ∈ fixedPointsOn C K := by
  refine hdemi.mem_fixedPointsOn huC hu_weak (tendsto_zero_iff_norm_tendsto_zero.mpr ?_)
  simpa only [norm_sub_rev] using hu_afps

/-- Scaling a map and target point by a nonzero scalar preserves demiclosedness at a point. -/
public theorem isDemiclosedAtOn_smul_iff {C : Set E} {f : E → E} {y : E} {c : ℝ} (hc : c ≠ 0) :
    IsDemiclosedAtOn C (fun x ↦ c • f x) (c • y) ↔ IsDemiclosedAtOn C f y := by
  simp only [isDemiclosedAtOn_iff, smul_right_inj hc]
  refine forall₄_congr fun u x _ _ ↦ ?_
  constructor <;> intro h hlim
  · exact h (hlim.const_smul c)
  · refine h ?_
    have := hlim.const_smul c⁻¹
    simpa only [smul_smul, inv_mul_cancel₀ hc, one_smul] using this

/-- Scaling a map by a nonzero scalar preserves demiclosedness on `C`. -/
public theorem isDemiclosedOn_smul_iff {C : Set E} {f : E → E} {c : ℝ} (hc : c ≠ 0) :
    IsDemiclosedOn C (fun x ↦ c • f x) ↔ IsDemiclosedOn C f := by
  simp only [isDemiclosedOn_iff]
  constructor
  · intro h y; exact (isDemiclosedAtOn_smul_iff hc).mp (h (c • y))
  · intro h y
    have heq : y = c • (c⁻¹ • y) := by rw [smul_inv_smul₀ hc]
    rw [heq, isDemiclosedAtOn_smul_iff hc]
    exact h (c⁻¹ • y)

/-- Demiclosedness of `x ↦ x - K x` at `y` is equivalent to demiclosedness of
`x ↦ x - (K x + y)` at `0`. -/
public theorem isDemiclosedAtOn_sub_iff_add_const (C : Set E) (K : E → E) (y : E) :
    IsDemiclosedAtOn C (fun x ↦ x - K x) y ↔
      IsDemiclosedAtOn C (fun x ↦ x - (fun z ↦ K z + y) x) 0 := by
  simp only [isDemiclosedAtOn_iff]
  refine forall₄_congr fun u x _ _ ↦ ?_
  have hrew : (fun n ↦ u n - (K (u n) + y)) = fun n ↦ (u n - K (u n)) - y := by
    ext n; abel
  have heq : x - (K x + y) = 0 ↔ x - K x = y := by
    rw [sub_eq_zero, sub_eq_iff_eq_add, add_comm]
  rw [hrew, tendsto_sub_nhds_zero_iff, heq]

/-- Demiclosedness of `x ↦ x - K x` on `C` holds if and only if `x ↦ x - (K x + y)` is
demiclosed on `C` at `0` for every `y : E`. -/
public theorem isDemiclosedOn_sub_iff (C : Set E) (K : E → E) :
    IsDemiclosedOn C (fun x ↦ x - K x) ↔
      ∀ y : E, IsDemiclosedAtOn C (fun x ↦ x - (fun z ↦ K z + y) x) 0 := by
  rw [isDemiclosedOn_iff]
  exact forall_congr' fun y ↦ isDemiclosedAtOn_sub_iff_add_const C K y

/-- Every continuous map on a compact subset `C` of a real normed space is demiclosed on `C`. -/
public theorem IsCompact.isDemiclosedOn {C : Set E} (hC : IsCompact C) {f : E → E}
    (hf : ContinuousOn f C) : IsDemiclosedOn C f := by
  intro y u x huC hu_weak hfu
  have hu_norm : Tendsto u atTop (𝓝 x) :=
    TauCeti.tendsto_of_tendsto_toWeakSpace_of_isCompact hC (Eventually.of_forall huC) hu_weak
  have hxC : x ∈ C := hC.isClosed.mem_of_tendsto hu_norm (Eventually.of_forall huC)
  have hfx : Tendsto (fun n ↦ f (u n)) atTop (𝓝 (f x)) :=
    (hf x hxC).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u hu_norm (Eventually.of_forall huC))
  exact ⟨hxC, tendsto_nhds_unique hfx hfu⟩

/-- Every map continuous on a closed subset `C` of a proper (e.g. finite-dimensional) real normed
space is demiclosed on `C`. -/
public theorem isDemiclosedOn_of_properSpace [ProperSpace E] {C : Set E} (hC : IsClosed C)
    {f : E → E} (hf : ContinuousOn f C) : IsDemiclosedOn C f := by
  intro y u x huC hu_weak hfu
  obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.mp hu_weak.isBounded_range_of_toWeakSpace
  have hu_mem : ∀ᶠ n in atTop, u n ∈ closedBall (0 : E) B :=
    Eventually.of_forall fun n ↦ mem_closedBall_zero_iff.mpr (hB (u n) (mem_range_self n))
  have hu_norm : Tendsto u atTop (𝓝 x) :=
    TauCeti.tendsto_of_tendsto_toWeakSpace_of_isCompact (isCompact_closedBall (0 : E) B)
      hu_mem hu_weak
  have hxC : x ∈ C := hC.mem_of_tendsto hu_norm (Eventually.of_forall huC)
  have hfx : Tendsto (fun n ↦ f (u n)) atTop (𝓝 (f x)) :=
    (hf x hxC).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u hu_norm (Eventually.of_forall huC))
  exact ⟨hxC, tendsto_nhds_unique hfx hfu⟩

end DemiclosednessDefs

section BrowderDemiclosedness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma uniformConvexSpace_not_finitelyRepresentable_lp_one [UniformConvexSpace E] :
    ¬ TauCeti.FinitelyRepresentable ℝ (lp (fun _ : ℕ ↦ ℝ) 1) E := by
  classical
  intro hFR
  set e0 : lp (fun _ : ℕ ↦ ℝ) 1 := lp.single 1 0 (1 : ℝ)
  set e1 : lp (fun _ : ℕ ↦ ℝ) 1 := lp.single 1 1 (1 : ℝ)
  set S : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) 1) := Submodule.span ℝ ({e0, e1} : Set _)
  have hSfin : FiniteDimensional ℝ S :=
    FiniteDimensional.span_of_finite ℝ (Set.toFinite ({e0, e1} : Set _))
  have he0 : ‖e0‖ = 1 := by
    simp [e0]
  have he1 : ‖e1‖ = 1 := by
    simp [e1]
  have hsub_norm : ‖e0 - e1‖ = 2 := by
    have hsum := lp.norm_sum_single (E := fun _ : ℕ ↦ ℝ) (p := 1) (by simp)
      (fun k : ℕ ↦ if k = 0 then (1 : ℝ) else (-1 : ℝ)) ({0, 1} : Finset ℕ)
    rw [Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)] at hsum
    have h2 : (1 : ℝ) + 1 = 2 := by norm_num
    simpa [e0, e1, sub_eq_add_neg, Real.rpow_one, h2] using hsum
  have hadd_norm : ‖e0 + e1‖ = 2 := by
    have hsum := lp.norm_sum_single (E := fun _ : ℕ ↦ ℝ) (p := 1) (by simp)
      (fun _ : ℕ ↦ (1 : ℝ)) ({0, 1} : Finset ℕ)
    rw [Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)] at hsum
    simpa [e0, e1, Real.rpow_one] using hsum
  obtain ⟨δ, hδ, huc⟩ := exists_forall_closed_ball_dist_add_le_two_sub E (ε := 1) zero_lt_one
  set ε : ℝ := min (1 / 4) (δ / 8)
  have hε : 0 < ε := lt_min (by positivity) (by positivity)
  have hε_q : ε ≤ 1 / 4 := min_le_left _ _
  have hε_d : ε ≤ δ / 8 := min_le_right _ _
  have h1p : 0 < 1 + ε := by linarith
  obtain ⟨T, hT⟩ := hFR.exists_continuousLinearMap S hε
  set s0 : S := ⟨e0, Submodule.subset_span (Set.mem_insert e0 _)⟩
  set s1 : S := ⟨e1, Submodule.subset_span (Set.mem_insert_of_mem e0 (Set.mem_singleton e1))⟩
  set u : E := (1 + ε)⁻¹ • T s0
  set v : E := (1 + ε)⁻¹ • T s1
  have hu : ‖u‖ ≤ 1 := by
    rw [norm_smul_of_nonneg (inv_nonneg.mpr h1p.le), inv_mul_le_iff₀ h1p, mul_one]
    have hs0 : ‖s0‖ = 1 := by change ‖e0‖ = 1; exact he0
    simpa [hs0] using (hT s0).2
  have hv : ‖v‖ ≤ 1 := by
    rw [norm_smul_of_nonneg (inv_nonneg.mpr h1p.le), inv_mul_le_iff₀ h1p, mul_one]
    have hs1 : ‖s1‖ = 1 := by change ‖e1‖ = 1; exact he1
    simpa [hs1] using (hT s1).2
  have huv_sub : 1 ≤ ‖u - v‖ := by
    have heq : u - v = (1 + ε)⁻¹ • T (s0 - s1) := by
      dsimp [u, v]; rw [map_sub, smul_sub]
    have hs : ‖s0 - s1‖ = 2 := by change ‖e0 - e1‖ = 2; exact hsub_norm
    rw [heq, norm_smul_of_nonneg (inv_nonneg.mpr h1p.le), le_inv_mul_iff₀' h1p, one_mul]
    calc 1 + ε ≤ 2 * (1 - ε) := by linarith
      _ = (1 - ε) * ‖s0 - s1‖ := by rw [hs, mul_comm]
      _ ≤ ‖T (s0 - s1)‖ := (hT (s0 - s1)).1
  have huv_add : 2 - δ < ‖u + v‖ := by
    have heq : u + v = (1 + ε)⁻¹ • T (s0 + s1) := by
      dsimp [u, v]; rw [map_add, smul_add]
    have hs : ‖s0 + s1‖ = 2 := by change ‖e0 + e1‖ = 2; exact hadd_norm
    rw [heq, norm_smul_of_nonneg (inv_nonneg.mpr h1p.le), lt_inv_mul_iff₀' h1p]
    have hlow := (hT (s0 + s1)).1
    rw [hs] at hlow
    have hlt : (2 - δ) * (1 + ε) < (1 - ε) * 2 := by nlinarith
    exact hlt.trans_le hlow
  linarith [huc hu hv huv_sub]

private lemma exists_nontrivial_type_of_uniformConvexSpace [UniformConvexSpace E] :
    ∃ (p : ℝ≥0∞), 1 < p ∧ p ≤ 2 ∧ ∃ C : ℝ≥0, TauCeti.HasType E p C :=
  TauCeti.exists_nontrivial_type_iff_not_finitelyRepresentable_lp_one.mpr
    uniformConvexSpace_not_finitelyRepresentable_lp_one

private lemma gohde_midpoint [UniformConvexSpace E] {C : Set E} (hCconv : Convex ℝ C)
    {K : E → E} (hK : IsNonexpansiveOn C K) {R : ℝ} (hR : 0 ≤ R) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ ⦃u v : E⦄, u ∈ C → v ∈ C → ‖u - v‖ ≤ R → ‖u - K u‖ < δ → ‖v - K v‖ < δ →
      ((2⁻¹ : ℝ) • (u + v)) ∈ C ∧ ‖(2⁻¹ : ℝ) • (u + v) - K ((2⁻¹ : ℝ) • (u + v))‖ < ε := by
  obtain ⟨δ₁, hδ₁, huc⟩ :=
    exists_forall_closed_ball_dist_add_le_two_sub E (div_pos hε (by linarith : 0 < R / 2 + 1))
  set δ : ℝ := min (ε / 2) (min 1 (δ₁ * ε / 8))
  have hδ : 0 < δ := lt_min (by positivity) (lt_min one_pos (by positivity))
  have hδ_eps : δ ≤ ε / 2 := min_le_left _ _
  have hδ_one : δ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_uc : δ ≤ δ₁ * ε / 8 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨δ, hδ, fun u v huC hvC huvR huK hvK ↦ ?_⟩
  set m : E := (2⁻¹ : ℝ) • (u + v)
  have hmC : m ∈ C := by
    rw [show m = (2⁻¹ : ℝ) • u + (2⁻¹ : ℝ) • v by dsimp [m]; rw [smul_add]]
    exact hCconv huC hvC (by positivity) (by positivity) (by norm_num)
  refine ⟨hmC, ?_⟩
  rcases le_or_gt ‖u - v‖ (ε / 2) with huv_le | huv_gt
  · have hmu : m - u = (2⁻¹ : ℝ) • (v - u) := by dsimp [m]; module
    have hnorm_mu : ‖m - u‖ = ‖u - v‖ / 2 := by
      rw [hmu, norm_smul_of_nonneg (by positivity), norm_sub_rev, div_eq_inv_mul]
    have hKuKm : ‖K u - K m‖ ≤ ‖m - u‖ := by
      rw [norm_sub_rev m u]; exact isNonexpansiveOn_iff.mp hK huC hmC
    calc ‖m - K m‖ = ‖(m - u) + (u - K u) + (K u - K m)‖ := by abel_nf
      _ ≤ ‖m - u‖ + ‖u - K u‖ + ‖K u - K m‖ := norm_add₃_le
      _ ≤ ‖m - u‖ + ‖u - K u‖ + ‖m - u‖ := by gcongr
      _ = ‖u - v‖ + ‖u - K u‖ := by rw [hnorm_mu]; ring
      _ < ε / 2 + δ := by linarith
      _ ≤ ε := by linarith
  · by_contra! hm_ge
    set c : ℝ := ‖u - v‖ / 2 + δ
    have hc_pos : 0 < c := by dsimp [c]; linarith [norm_nonneg (u - v)]
    have hc_le : c ≤ R / 2 + 1 := by dsimp [c]; linarith
    have hnorm_um : ‖u - m‖ = ‖u - v‖ / 2 := by
      have : u - m = (2⁻¹ : ℝ) • (u - v) := by dsimp [m]; module
      rw [this, norm_smul_of_nonneg (by positivity), div_eq_inv_mul]
    have hnorm_mv : ‖m - v‖ = ‖u - v‖ / 2 := by
      have : m - v = (2⁻¹ : ℝ) • (u - v) := by dsimp [m]; module
      rw [this, norm_smul_of_nonneg (by positivity), div_eq_inv_mul]
    set a : E := c⁻¹ • (u - K m)
    set b : E := c⁻¹ • (K m - v)
    have ha : ‖a‖ ≤ 1 := by
      rw [norm_smul_of_nonneg (inv_nonneg.mpr hc_pos.le), inv_mul_le_iff₀ hc_pos, mul_one]
      have huKm : ‖u - K m‖ ≤ ‖u - K u‖ + ‖K u - K m‖ := by
        rw [show u - K m = (u - K u) + (K u - K m) by abel]; exact norm_add_le _ _
      have hKum := isNonexpansiveOn_iff.mp hK huC hmC
      dsimp [c]; linarith
    have hb : ‖b‖ ≤ 1 := by
      rw [norm_smul_of_nonneg (inv_nonneg.mpr hc_pos.le), inv_mul_le_iff₀ hc_pos, mul_one]
      have hKmv : ‖K m - v‖ ≤ ‖K m - K v‖ + ‖K v - v‖ := by
        rw [show K m - v = (K m - K v) + (K v - v) by abel]; exact norm_add_le _ _
      have hKmv_le := isNonexpansiveOn_iff.mp hK hmC hvC
      rw [norm_sub_rev (K v) v] at hKmv
      dsimp [c]; linarith
    have hab_sub : ε / (R / 2 + 1) ≤ ‖a - b‖ := by
      have hsub : a - b = (2 * c⁻¹) • (m - K m) := by
        dsimp [a, b, m]; module
      rw [hsub, norm_smul_of_nonneg (by positivity)]
      calc ε / (R / 2 + 1) ≤ 2 * (R / 2 + 1)⁻¹ * ε := by
            rw [div_eq_mul_inv]; nlinarith [inv_pos.mpr (by linarith : 0 < R / 2 + 1)]
        _ ≤ 2 * c⁻¹ * ε := by gcongr
        _ ≤ 2 * c⁻¹ * ‖m - K m‖ := by gcongr
    have hab_add := huc ha hb hab_sub
    have hadd_eq : a + b = c⁻¹ • (u - v) := by
      dsimp [a, b]; rw [← smul_add]; congr 1; abel
    rw [hadd_eq, norm_smul_of_nonneg (inv_nonneg.mpr hc_pos.le),
      inv_mul_le_iff₀' hc_pos] at hab_add
    have hineq : δ₁ * (‖u - v‖ / 2) ≤ (2 - δ₁) * δ := by dsimp [c] at hab_add; linarith
    nlinarith

private lemma gohde_tree_avg [UniformConvexSpace E] {C : Set E} (hCconv : Convex ℝ C)
    {K : E → E} (hK : IsNonexpansiveOn C K) (k : ℕ) {R : ℝ} (hR : 0 ≤ R) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ δ > 0, ∀ (z₀ : E) (x : Fin (2 ^ k) → E),
      (∀ i, x i ∈ C) → (∀ i, ‖x i - z₀‖ ≤ R) → (∀ i, ‖x i - K (x i)‖ < δ) →
      (((2 ^ k : ℕ) : ℝ)⁻¹ • ∑ i, x i) ∈ C ∧
        ‖((2 ^ k : ℕ) : ℝ)⁻¹ • ∑ i, x i - K (((2 ^ k : ℕ) : ℝ)⁻¹ • ∑ i, x i)‖ < ε := by
  induction k generalizing ε with
  | zero =>
    refine ⟨ε, hε, fun z₀ x hxC _ hxK ↦ ?_⟩
    simpa [Finset.univ_unique] using ⟨hxC 0, hxK 0⟩
  | succ k ih =>
    obtain ⟨δ_mid, hδ_mid, hmid⟩ := gohde_midpoint hCconv hK (mul_nonneg two_pos.le hR) hε
    obtain ⟨δ, hδ, hih⟩ := ih hδ_mid
    refine ⟨δ, hδ, fun z₀ x hxC hxR hxK ↦ ?_⟩
    have hpow : 2 ^ k + 2 ^ k = 2 ^ (k + 1) := by ring
    let xL : Fin (2 ^ k) → E := fun i ↦ x (Fin.cast hpow (Fin.castAdd (2 ^ k) i))
    let xR : Fin (2 ^ k) → E := fun i ↦ x (Fin.cast hpow (Fin.natAdd (2 ^ k) i))
    set mL : E := ((2 ^ k : ℕ) : ℝ)⁻¹ • ∑ i, xL i
    set mR : E := ((2 ^ k : ℕ) : ℝ)⁻¹ • ∑ i, xR i
    obtain ⟨hmLC, hmLK⟩ := hih z₀ xL (fun i ↦ hxC _) (fun i ↦ hxR _) (fun i ↦ hxK _)
    obtain ⟨hmRC, hmRK⟩ := hih z₀ xR (fun i ↦ hxC _) (fun i ↦ hxR _) (fun i ↦ hxK _)
    have havg_dist : ∀ (y : Fin (2 ^ k) → E), (∀ i, ‖y i - z₀‖ ≤ R) →
        ‖((2 ^ k : ℕ) : ℝ)⁻¹ • ∑ i, y i - z₀‖ ≤ R := fun y hy ↦ by
      have hpow_ne : ((2 ^ k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
      have heq : ((2 ^ k : ℕ) : ℝ)⁻¹ • ∑ i, y i - z₀ =
          ((2 ^ k : ℕ) : ℝ)⁻¹ • ∑ i : Fin (2 ^ k), (y i - z₀) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
          smul_sub, inv_smul_smul₀ hpow_ne]
      rw [heq, norm_smul_of_nonneg (by positivity)]
      calc ((2 ^ k : ℕ) : ℝ)⁻¹ * ‖∑ i : Fin (2 ^ k), (y i - z₀)‖
          ≤ ((2 ^ k : ℕ) : ℝ)⁻¹ * ∑ i : Fin (2 ^ k), ‖y i - z₀‖ := by
            gcongr; exact norm_sum_le _ _
        _ ≤ ((2 ^ k : ℕ) : ℝ)⁻¹ * ∑ _i : Fin (2 ^ k), R := by
            gcongr with i _; exact hy i
        _ = R := by
            rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, inv_mul_cancel_left₀ hpow_ne]
    have hmLR_dist : ‖mL - mR‖ ≤ 2 * R := by
      calc ‖mL - mR‖ = ‖(mL - z₀) + (z₀ - mR)‖ := by abel_nf
        _ ≤ ‖mL - z₀‖ + ‖z₀ - mR‖ := norm_add_le _ _
        _ = ‖mL - z₀‖ + ‖mR - z₀‖ := by rw [norm_sub_rev z₀ mR]
        _ ≤ R + R := add_le_add (havg_dist xL fun i ↦ hxR _) (havg_dist xR fun i ↦ hxR _)
        _ = 2 * R := by ring
    have hsum_split : ∑ i : Fin (2 ^ (k + 1)), x i = ∑ i, xL i + ∑ i, xR i := by
      rw [← Fintype.sum_equiv (finCongr hpow) (fun j ↦ x (Fin.cast hpow j)) x (fun _ ↦ rfl)]
      exact Fin.sum_univ_add (fun j ↦ x (Fin.cast hpow j))
    have havg_eq : (2⁻¹ : ℝ) • (mL + mR) = ((2 ^ (k + 1) : ℕ) : ℝ)⁻¹ • ∑ i, x i := by
      rw [hsum_split]
      dsimp [mL, mR]
      rw [← smul_add, smul_smul, pow_succ', Nat.cast_mul, Nat.cast_ofNat, mul_inv]
    rw [← havg_eq]
    exact hmid hmLC hmRC hmLR_dist hmLK hmRK

private lemma maurey_rademacher_moment_bound {p : ℝ≥0∞} (hp_pos : 0 < p.toReal) {C_typ : ℝ≥0}
    (hType : TauCeti.HasType E p C_typ) {M : ℝ} (hM : 0 ≤ M) {L D : ℕ} (hL_pos : 0 < L)
    (hD : 0 < D) {z : Fin D → E} (hz_sum : ∑ a : Fin D, z a = 0)
    (hz_norm : ∀ a, ‖z a‖ ≤ 2 * M) :
    𝔼 f : Fin L → Fin D, ‖∑ i : Fin L, z (f i)‖ ^ 2 ≤
      (C_typ : ℝ) ^ 2 * (4 * M) ^ 2 * (L : ℝ) ^ (2 / p.toReal) := by
  have hL_real_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL_pos
  have : Nonempty (Fin D) := ⟨⟨0, hD⟩⟩
  let Ω := Fin L → Fin D
  have hcoord_sum : ∀ i : Fin L, ∑ g : Ω, z (g i) = 0 := fun i ↦ by
    let e : Fin D × ({j : Fin L // j ≠ i} → Fin D) ≃ Ω :=
      { toFun := fun p j ↦ if h : j = i then p.1 else p.2 ⟨j, h⟩
        invFun := fun g ↦ (g i, fun j ↦ g j.1)
        left_inv := fun pr ↦ Prod.ext (by simp) (funext fun j ↦ by simp [j.2])
        right_inv := fun g ↦ funext fun j ↦ by
          dsimp
          split_ifs with h
          · simp [h]
          · rfl }
    rw [← Fintype.sum_equiv e (fun pr ↦ z pr.1) (fun g ↦ z (g i)) (fun pr ↦ by simp [e])]
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, ← Finset.smul_sum, hz_sum, smul_zero]
  have hsum_sum : ∑ g : Ω, ∑ i : Fin L, z (g i) = 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun i _ ↦ hcoord_sum i
  have hjensen : ∀ f : Ω, ‖∑ i : Fin L, z (f i)‖ ^ 2 ≤
      𝔼 g : Ω, ‖∑ i : Fin L, (z (f i) - z (g i))‖ ^ 2 := fun f ↦ by
    have hcard_pos : (0 : ℝ) < Fintype.card Ω := Nat.cast_pos.mpr Fintype.card_pos
    have hmean : ∑ i : Fin L, z (f i) =
        (Fintype.card Ω : ℝ)⁻¹ • ∑ g : Ω, ∑ i : Fin L, (z (f i) - z (g i)) := by
      have h1 : ∑ g : Ω, ∑ i : Fin L, (z (f i) - z (g i)) =
          (Fintype.card Ω : ℝ) • ∑ i : Fin L, z (f i) := by
        simp_rw [Finset.sum_sub_distrib]
        rw [Finset.sum_const, Finset.card_univ, hsum_sum, sub_zero, ← Nat.cast_smul_eq_nsmul ℝ]
      rw [h1, inv_smul_smul₀ hcard_pos.ne']
    have hnorm_expect :
        ‖(Fintype.card Ω : ℝ)⁻¹ • ∑ g : Ω, ∑ i : Fin L, (z (f i) - z (g i))‖ ≤
          𝔼 g : Ω, ‖∑ i : Fin L, (z (f i) - z (g i))‖ := by
      rw [norm_smul_of_nonneg (inv_nonneg.mpr hcard_pos.le), Fintype.expect_eq_sum_div_card,
        div_eq_inv_mul]
      gcongr; exact norm_sum_le _ _
    calc ‖∑ i : Fin L, z (f i)‖ ^ 2
        = ‖(Fintype.card Ω : ℝ)⁻¹ • ∑ g : Ω, ∑ i : Fin L, (z (f i) - z (g i))‖ ^ 2 := by
            rw [hmean]
      _ ≤ (𝔼 g : Ω, ‖∑ i : Fin L, (z (f i) - z (g i))‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hnorm_expect 2
      _ = (𝔼 g : Ω, (1 : ℝ) * ‖∑ i : Fin L, (z (f i) - z (g i))‖) ^ 2 := by simp
      _ ≤ (𝔼 _g : Ω, (1 : ℝ) ^ 2) * (𝔼 g : Ω, ‖∑ i : Fin L, (z (f i) - z (g i))‖ ^ 2) :=
          Finset.expect_mul_sq_le_sq_mul_sq Finset.univ (fun _ ↦ (1 : ℝ)) _
      _ = 𝔼 g : Ω, ‖∑ i : Fin L, (z (f i) - z (g i))‖ ^ 2 := by simp
  have hsymm : ∀ ε_sign : Fin L → ℤˣ,
      𝔼 q : Ω × Ω, ‖∑ i : Fin L, (z (q.1 i) - z (q.2 i))‖ ^ 2 =
        𝔼 q : Ω × Ω, ‖∑ i : Fin L, ε_sign i • (z (q.1 i) - z (q.2 i))‖ ^ 2 := fun ε_sign ↦ by
    let swapPair : (Ω × Ω) ≃ (Ω × Ω) :=
      { toFun := fun q ↦
          (fun i ↦ if ε_sign i = 1 then q.1 i else q.2 i,
           fun i ↦ if ε_sign i = 1 then q.2 i else q.1 i)
        invFun := fun q ↦
          (fun i ↦ if ε_sign i = 1 then q.1 i else q.2 i,
           fun i ↦ if ε_sign i = 1 then q.2 i else q.1 i)
        left_inv := fun q ↦ by
          ext i <;> dsimp <;> split_ifs <;> rfl
        right_inv := fun q ↦ by
          ext i <;> dsimp <;> split_ifs <;> rfl }
    refine Fintype.expect_equiv swapPair _ _ fun q ↦ ?_
    congr 1; congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp [swapPair]
    rcases Int.units_eq_one_or (ε_sign i) with h | h <;> simp [h, Units.smul_def, neg_sub]
  have hbound_pair : ∀ q : Ω × Ω,
      (𝔼 ε_sign : Fin L → ℤˣ, ‖∑ i : Fin L, ε_sign i • (z (q.1 i) - z (q.2 i))‖ ^ 2) ≤
        (C_typ : ℝ) ^ 2 * (4 * M) ^ 2 * (L : ℝ) ^ (2 / p.toReal) := fun q ↦ by
    let w : Fin L → E := fun i ↦ z (q.1 i) - z (q.2 i)
    rw [← TauCeti.rademacherSecondMoment_sq w]
    have htype_w : TauCeti.rademacherSecondMoment w ≤ (C_typ : ℝ) * ‖WithLp.toLp p w‖ :=
      hType.rademacherSecondMoment_le w
    have hw_norm : ∀ i, ‖w i‖ ≤ 4 * M := fun i ↦ by
      calc ‖z (q.1 i) - z (q.2 i)‖ ≤ ‖z (q.1 i)‖ + ‖z (q.2 i)‖ := norm_sub_le _ _
        _ ≤ 2 * M + 2 * M := add_le_add (hz_norm _) (hz_norm _)
        _ = 4 * M := by ring
    have hl_norm : ‖WithLp.toLp p w‖ ≤ (4 * M) * (L : ℝ) ^ (1 / p.toReal) := by
      rw [PiLp.norm_eq_sum hp_pos]
      calc (∑ i : Fin L, ‖(WithLp.toLp p w).ofLp i‖ ^ p.toReal) ^ (1 / p.toReal)
          ≤ (∑ _i : Fin L, (4 * M) ^ p.toReal) ^ (1 / p.toReal) :=
            Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity)
              (Finset.sum_le_sum fun i _ ↦
                Real.rpow_le_rpow (norm_nonneg _) (hw_norm i) hp_pos.le)
              (by positivity)
        _ = ((L : ℝ) * (4 * M) ^ p.toReal) ^ (1 / p.toReal) := by
            rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        _ = (L : ℝ) ^ (1 / p.toReal) * ((4 * M) ^ p.toReal) ^ (1 / p.toReal) :=
            Real.mul_rpow hL_real_pos.le (Real.rpow_nonneg (by linarith) _)
        _ = (4 * M) * (L : ℝ) ^ (1 / p.toReal) := by
            rw [← Real.rpow_mul (by linarith), mul_one_div_cancel hp_pos.ne', Real.rpow_one,
              mul_comm]
    have hr2_le : TauCeti.rademacherSecondMoment w ≤
        (C_typ : ℝ) * (4 * M) * (L : ℝ) ^ (1 / p.toReal) :=
      htype_w.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hl_norm C_typ.coe_nonneg)
    calc TauCeti.rademacherSecondMoment w ^ 2
        ≤ ((C_typ : ℝ) * (4 * M) * (L : ℝ) ^ (1 / p.toReal)) ^ 2 :=
          pow_le_pow_left₀ (TauCeti.rademacherSecondMoment_nonneg w) hr2_le 2
      _ = (C_typ : ℝ) ^ 2 * (4 * M) ^ 2 * (L : ℝ) ^ (2 / p.toReal) := by
          rw [mul_pow, mul_pow, ← Real.rpow_natCast ((L : ℝ) ^ (1 / p.toReal)) 2,
            ← Real.rpow_mul hL_real_pos.le, Nat.cast_ofNat, one_div_mul_eq_div]
  calc 𝔼 f : Ω, ‖∑ i : Fin L, z (f i)‖ ^ 2
      ≤ 𝔼 f : Ω, 𝔼 g : Ω, ‖∑ i : Fin L, (z (f i) - z (g i))‖ ^ 2 :=
        Finset.expect_le_expect fun f _ ↦ hjensen f
    _ = 𝔼 q : Ω × Ω, ‖∑ i : Fin L, (z (q.1 i) - z (q.2 i))‖ ^ 2 := by
        rw [← Finset.univ_product_univ, Finset.expect_product]
    _ = 𝔼 ε_sign : Fin L → ℤˣ,
          𝔼 q : Ω × Ω, ‖∑ i : Fin L, (z (q.1 i) - z (q.2 i))‖ ^ 2 :=
        (Finset.expect_const Finset.univ_nonempty _).symm
    _ = 𝔼 ε_sign : Fin L → ℤˣ,
          𝔼 q : Ω × Ω, ‖∑ i : Fin L, ε_sign i • (z (q.1 i) - z (q.2 i))‖ ^ 2 :=
        Finset.expect_congr rfl fun ε_sign _ ↦ hsymm ε_sign
    _ = 𝔼 q : Ω × Ω,
          𝔼 ε_sign : Fin L → ℤˣ, ‖∑ i : Fin L, ε_sign i • (z (q.1 i) - z (q.2 i))‖ ^ 2 :=
        Finset.expect_comm _ _ _
    _ ≤ 𝔼 _q : Ω × Ω, (C_typ : ℝ) ^ 2 * (4 * M) ^ 2 * (L : ℝ) ^ (2 / p.toReal) :=
        Finset.expect_le_expect fun q _ ↦ hbound_pair q
    _ = (C_typ : ℝ) ^ 2 * (4 * M) ^ 2 * (L : ℝ) ^ (2 / p.toReal) :=
        Finset.expect_const Finset.univ_nonempty _

private lemma maurey_empirical_approx {p : ℝ≥0∞} (hp1 : 1 < p) (hp2 : p ≤ 2) {C_typ : ℝ≥0}
    (hType : TauCeti.HasType E p C_typ) {M : ℝ} (hM : 0 ≤ M) {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ, ∀ (D : ℕ), 0 < D → ∀ (y : Fin D → E), (∀ a, ‖y a‖ ≤ M) →
      ∃ f : Fin (2 ^ k) → Fin D,
        ‖((2 ^ k : ℕ) : ℝ)⁻¹ • ∑ i : Fin (2 ^ k), y (f i) - (D : ℝ)⁻¹ • ∑ a : Fin D, y a‖ < ε := by
  have hp_ne_top : p ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofNat_ne_top hp2
  have hp_gt_one : 1 < p.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp_ne_top).mpr hp1
  have hp_pos : 0 < p.toReal := zero_lt_one.trans hp_gt_one
  have hneg : 2 / p.toReal - 2 < 0 := by
    have : 2 / p.toReal < 2 / 1 := div_lt_div_of_pos_left two_pos zero_lt_one hp_gt_one
    linarith
  have htend_pow : Tendsto (fun k : ℕ ↦ ((2 : ℝ) ^ k) ^ (2 / p.toReal - 2)) atTop (𝓝 0) := by
    have hpow_top : Tendsto (fun k : ℕ ↦ (2 : ℝ) ^ k) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt one_lt_two
    have hrpow := (tendsto_rpow_neg_atTop (by linarith : 0 < -(2 / p.toReal - 2))).comp hpow_top
    simpa only [Function.comp_def, neg_neg] using hrpow
  have htend :
      Tendsto (fun k : ℕ ↦ (C_typ : ℝ) ^ 2 * (4 * M) ^ 2 * ((2 : ℝ) ^ k) ^ (2 / p.toReal - 2))
        atTop (𝓝 0) := by
    simpa using htend_pow.const_mul ((C_typ : ℝ) ^ 2 * (4 * M) ^ 2)
  obtain ⟨k, hk_lt⟩ := (htend.eventually (gt_mem_nhds (sq_pos_of_pos hε))).exists
  refine ⟨k, fun D hD y hyM ↦ ?_⟩
  set L : ℕ := 2 ^ k
  have hL_pos : 0 < L := by positivity
  have hL_real_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL_pos
  have hD_real_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have : Nonempty (Fin D) := ⟨⟨0, hD⟩⟩
  set v : E := (D : ℝ)⁻¹ • ∑ a : Fin D, y a
  have hv_norm : ‖v‖ ≤ M := by
    dsimp [v]; rw [norm_smul_of_nonneg (inv_nonneg.mpr hD_real_pos.le)]
    calc (D : ℝ)⁻¹ * ‖∑ a : Fin D, y a‖ ≤ (D : ℝ)⁻¹ * ∑ a : Fin D, ‖y a‖ := by
          gcongr; exact norm_sum_le _ _
      _ ≤ (D : ℝ)⁻¹ * ∑ _a : Fin D, M := by gcongr with a _; exact hyM a
      _ = M := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, inv_mul_cancel_left₀ hD_real_pos.ne']
  set z : Fin D → E := fun a ↦ y a - v
  have hz_sum : ∑ a : Fin D, z a = 0 := by
    simp only [z, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin]
    rw [← Nat.cast_smul_eq_nsmul ℝ D v]
    dsimp [v]
    rw [smul_inv_smul₀ hD_real_pos.ne', sub_self]
  have hz_norm : ∀ a, ‖z a‖ ≤ 2 * M := fun a ↦ by
    calc ‖y a - v‖ ≤ ‖y a‖ + ‖v‖ := norm_sub_le _ _
      _ ≤ M + M := add_le_add (hyM a) hv_norm
      _ = 2 * M := by ring
  let Ω := Fin L → Fin D
  have hE_sum := maurey_rademacher_moment_bound hp_pos hType hM hL_pos hD hz_sum hz_norm
  have hE_avg : 𝔼 f : Ω, ‖(L : ℝ)⁻¹ • ∑ i : Fin L, y (f i) - v‖ ^ 2 < ε ^ 2 := by
    have hrew : ∀ f : Ω,
        ‖(L : ℝ)⁻¹ • ∑ i : Fin L, y (f i) - v‖ ^ 2 =
          (L : ℝ) ^ (-2 : ℝ) * ‖∑ i : Fin L, z (f i)‖ ^ 2 := fun f ↦ by
      have heq : (L : ℝ)⁻¹ • ∑ i : Fin L, y (f i) - v = (L : ℝ)⁻¹ • ∑ i : Fin L, z (f i) := by
        simp only [z, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin,
          ← Nat.cast_smul_eq_nsmul ℝ, smul_sub, inv_smul_smul₀ hL_real_pos.ne']
      rw [heq, norm_smul_of_nonneg (inv_nonneg.mpr hL_real_pos.le), mul_pow,
        ← Real.rpow_natCast (L : ℝ)⁻¹ 2, Real.inv_rpow hL_real_pos.le,
        ← Real.rpow_neg hL_real_pos.le, Nat.cast_ofNat]
    simp_rw [hrew, ← Finset.mul_expect]
    calc (L : ℝ) ^ (-2 : ℝ) * 𝔼 f : Ω, ‖∑ i : Fin L, z (f i)‖ ^ 2
        ≤ (L : ℝ) ^ (-2 : ℝ) * ((C_typ : ℝ) ^ 2 * (4 * M) ^ 2 * (L : ℝ) ^ (2 / p.toReal)) := by
          gcongr
      _ = (C_typ : ℝ) ^ 2 * (4 * M) ^ 2 * ((L : ℝ) ^ (-2 : ℝ) * (L : ℝ) ^ (2 / p.toReal)) := by
          ring
      _ = (C_typ : ℝ) ^ 2 * (4 * M) ^ 2 * (L : ℝ) ^ (2 / p.toReal - 2) := by
          rw [← Real.rpow_add hL_real_pos, add_comm (-2 : ℝ) (2 / p.toReal), sub_eq_add_neg]
      _ = (C_typ : ℝ) ^ 2 * (4 * M) ^ 2 * ((2 : ℝ) ^ k) ^ (2 / p.toReal - 2) := by
          dsimp [L]; push_cast; rfl
      _ < ε ^ 2 := hk_lt
  obtain ⟨f, _, hf_lt⟩ := Finset.exists_lt_of_expect_lt Finset.univ_nonempty hE_avg
  exact ⟨f, lt_of_pow_lt_pow_left₀ 2 hε.le hf_lt⟩

private lemma exists_rational_avg_approx {s : Finset ℕ} {α : ℕ → ℝ}
    (hα_nonneg : ∀ i ∈ s, 0 ≤ α i) (hα_sum : ∑ i ∈ s, α i = 1) {v : ℕ → E} {M : ℝ}
    (hM_nonneg : 0 ≤ M) (hM : ∀ i ∈ s, ‖v i‖ ≤ M) {η : ℝ} (hη : 0 < η) :
    ∃ (D : ℕ) (y : Fin D → E), 0 < D ∧ (∀ a, ∃ i ∈ s, y a = v i) ∧
      ‖∑ i ∈ s, α i • v i - (D : ℝ)⁻¹ • ∑ a : Fin D, y a‖ < η := by
  classical
  have hs_ne : s.Nonempty := by
    by_contra hs_emp
    rw [Finset.not_nonempty_iff_eq_empty] at hs_emp
    simp [hs_emp] at hα_sum
  set m : ℕ := s.card
  have hm_pos : 0 < m := hs_ne.card_pos
  obtain ⟨Q, hQ_lt⟩ := exists_nat_gt (max (m : ℝ) (2 * (m : ℝ) * (M + 1) / η))
  have hQ_gt_m : m < Q := by exact_mod_cast (le_max_left _ _).trans_lt hQ_lt
  have hQ_pos : 0 < Q := hm_pos.trans hQ_gt_m
  have hQ_real_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ_pos
  have hQ_eps : 2 * (m : ℝ) * (M + 1) / (Q : ℝ) < η := by
    have hgt : 2 * (m : ℝ) * (M + 1) / η < (Q : ℝ) := (le_max_right _ _).trans_lt hQ_lt
    rw [div_lt_iff₀ hη] at hgt
    rw [div_lt_iff₀ hQ_real_pos]
    linarith
  set q : ℕ → ℕ := fun i ↦ Nat.floor ((Q : ℝ) * α i)
  set D : ℕ := ∑ i ∈ s, q i
  have hq_le : ∀ i ∈ s, (q i : ℝ) ≤ (Q : ℝ) * α i := fun i hi ↦
    Nat.floor_le (mul_nonneg hQ_real_pos.le (hα_nonneg i hi))
  have hlt_q : ∀ i ∈ s, (Q : ℝ) * α i < (q i : ℝ) + 1 := fun i _ ↦ Nat.lt_floor_add_one _
  have hD_le_Q : (D : ℝ) ≤ (Q : ℝ) := by
    calc (D : ℝ) = ∑ i ∈ s, (q i : ℝ) := by dsimp [D]; push_cast; rfl
      _ ≤ ∑ i ∈ s, (Q : ℝ) * α i := Finset.sum_le_sum hq_le
      _ = (Q : ℝ) * ∑ i ∈ s, α i := (Finset.mul_sum _ _ _).symm
      _ = (Q : ℝ) := by rw [hα_sum, mul_one]
  have hQ_lt_Dm : (Q : ℝ) < (D : ℝ) + (m : ℝ) := by
    calc (Q : ℝ) = (Q : ℝ) * ∑ i ∈ s, α i := by rw [hα_sum, mul_one]
      _ = ∑ i ∈ s, (Q : ℝ) * α i := Finset.mul_sum _ _ _
      _ < ∑ i ∈ s, ((q i : ℝ) + 1) := Finset.sum_lt_sum (fun i hi ↦ (hlt_q i hi).le)
          (let ⟨i₀, hi₀⟩ := hs_ne; ⟨i₀, hi₀, hlt_q i₀ hi₀⟩)
      _ = (D : ℝ) + (m : ℝ) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
          dsimp [D, m]; push_cast; rfl
  have hD_pos : 0 < D := by
    have : (0 : ℝ) < (D : ℝ) := by linarith [show (m : ℝ) + 1 ≤ (Q : ℝ) by exact_mod_cast hQ_gt_m]
    exact_mod_cast this
  have hD_real_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD_pos
  have hrat_diff :
      ‖∑ i ∈ s, α i • v i - ∑ i ∈ s, ((q i : ℝ) / (D : ℝ)) • v i‖ < η := by
    have hcoeff : ∑ i ∈ s, |α i - (q i : ℝ) / (D : ℝ)| ≤ 2 * (m : ℝ) / (Q : ℝ) := by
      have h1 : ∑ i ∈ s, |α i - (q i : ℝ) / (Q : ℝ)| ≤ (m : ℝ) / (Q : ℝ) := by
        calc ∑ i ∈ s, |α i - (q i : ℝ) / (Q : ℝ)|
            = ∑ i ∈ s, (α i - (q i : ℝ) / (Q : ℝ)) := Finset.sum_congr rfl fun i hi ↦ by
              rw [abs_of_nonneg]; rw [sub_nonneg, div_le_iff₀ hQ_real_pos, mul_comm]
              exact hq_le i hi
          _ ≤ ∑ _i ∈ s, (1 / (Q : ℝ)) := Finset.sum_le_sum fun i hi ↦ by
              rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hQ_real_pos]
              linarith [hlt_q i hi]
          _ = (m : ℝ) / (Q : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
      have h2 : ∑ i ∈ s, |(q i : ℝ) / (Q : ℝ) - (q i : ℝ) / (D : ℝ)| ≤ (m : ℝ) / (Q : ℝ) := by
        calc ∑ i ∈ s, |(q i : ℝ) / (Q : ℝ) - (q i : ℝ) / (D : ℝ)|
            = ∑ i ∈ s, ((q i : ℝ) / (D : ℝ) - (q i : ℝ) / (Q : ℝ)) :=
              Finset.sum_congr rfl fun i _ ↦ by
                rw [abs_sub_comm, abs_of_nonneg]
                exact sub_nonneg.mpr (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hD_real_pos
                  hD_le_Q)
          _ = (∑ i ∈ s, (q i : ℝ)) / (D : ℝ) - (∑ i ∈ s, (q i : ℝ)) / (Q : ℝ) := by
              rw [Finset.sum_sub_distrib, Finset.sum_div, Finset.sum_div]
          _ = 1 - (D : ℝ) / (Q : ℝ) := by
              have hDs : ∑ i ∈ s, (q i : ℝ) = (D : ℝ) := by dsimp [D]; push_cast; rfl
              rw [hDs, div_self hD_real_pos.ne']
          _ = ((Q : ℝ) - (D : ℝ)) / (Q : ℝ) := by field_simp [hQ_real_pos.ne']
          _ ≤ (m : ℝ) / (Q : ℝ) := by gcongr; linarith
      calc ∑ i ∈ s, |α i - (q i : ℝ) / (D : ℝ)|
          ≤ ∑ i ∈ s, (|α i - (q i : ℝ) / (Q : ℝ)| + |(q i : ℝ) / (Q : ℝ) - (q i : ℝ) / (D : ℝ)|) :=
            Finset.sum_le_sum fun i _ ↦ abs_sub_le _ _ _
        _ = ∑ i ∈ s, |α i - (q i : ℝ) / (Q : ℝ)| +
              ∑ i ∈ s, |(q i : ℝ) / (Q : ℝ) - (q i : ℝ) / (D : ℝ)| := Finset.sum_add_distrib
        _ ≤ (m : ℝ) / (Q : ℝ) + (m : ℝ) / (Q : ℝ) := add_le_add h1 h2
        _ = 2 * (m : ℝ) / (Q : ℝ) := by ring
    calc ‖∑ i ∈ s, α i • v i - ∑ i ∈ s, ((q i : ℝ) / (D : ℝ)) • v i‖
        = ‖∑ i ∈ s, (α i - (q i : ℝ) / (D : ℝ)) • v i‖ := by
          rw [← Finset.sum_sub_distrib]; refine congrArg norm (Finset.sum_congr rfl fun i _ ↦ ?_)
          rw [sub_smul]
      _ ≤ ∑ i ∈ s, ‖(α i - (q i : ℝ) / (D : ℝ)) • v i‖ := norm_sum_le _ _
      _ = ∑ i ∈ s, |α i - (q i : ℝ) / (D : ℝ)| * ‖v i‖ :=
          Finset.sum_congr rfl fun i _ ↦ by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ∑ i ∈ s, |α i - (q i : ℝ) / (D : ℝ)| * M := by gcongr with i hi; exact hM i hi
      _ = (∑ i ∈ s, |α i - (q i : ℝ) / (D : ℝ)|) * M := (Finset.sum_mul _ _ _).symm
      _ ≤ (2 * (m : ℝ) / (Q : ℝ)) * M := by gcongr
      _ ≤ 2 * (m : ℝ) * (M + 1) / (Q : ℝ) := by
          rw [div_mul_eq_mul_div]; gcongr; linarith
      _ < η := hQ_eps
  let e : Fin D ≃ Σ i : s, Fin (q i.1) :=
    (Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma, Finset.sum_attach, D])).symm
  let y : Fin D → E := fun a ↦ v (e a).1.1
  have hy_avg : (D : ℝ)⁻¹ • ∑ a : Fin D, y a = ∑ i ∈ s, ((q i : ℝ) / (D : ℝ)) • v i := by
    have hsum : ∑ a : Fin D, y a = ∑ i ∈ s, (q i : ℝ) • v i := by
      calc ∑ a : Fin D, y a
          = ∑ p : (Σ i : s, Fin (q i.1)), v p.1.1 :=
            Fintype.sum_equiv e y (fun p ↦ v p.1.1) fun a ↦ rfl
        _ = ∑ i : s, ∑ _j : Fin (q i.1), v i.1 := Fintype.sum_sigma _
        _ = ∑ i : s, (q i.1 : ℝ) • v i.1 := Finset.sum_congr rfl fun i _ ↦ by
            rw [Finset.sum_const, Finset.card_fin, ← Nat.cast_smul_eq_nsmul ℝ]
        _ = ∑ i ∈ s, (q i : ℝ) • v i := Finset.sum_attach s (fun i ↦ (q i : ℝ) • v i)
    rw [hsum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_smul, div_eq_inv_mul, mul_comm]
  refine ⟨D, y, hD_pos, fun a ↦ ⟨(e a).1.1, (e a).1.2, rfl⟩, ?_⟩
  rwa [hy_avg]

/-- **Browder's Demiclosedness Principle (at `0`)**: in a uniformly convex real normed space `E`
(without assuming completeness), if `C ⊆ E` is closed and convex and `K : E → E` is nonexpansive
on `C`, then `x ↦ x - K x` is demiclosed on `C` at `0`. -/
public theorem IsNonexpansiveOn.isDemiclosedAtOn_sub_zero [UniformConvexSpace E]
    {C : Set E} (hCcl : IsClosed C) (hCconv : Convex ℝ C)
    {K : E → E} (hK : IsNonexpansiveOn C K) :
    IsDemiclosedAtOn C (fun x ↦ x - K x) 0 := by
  intro u x huC hu_weak hu_sub
  have hxC : x ∈ C := hCconv.mem_of_tendsto_weak hCcl huC hu_weak
  refine ⟨hxC, ?_⟩
  suffices hzero : ‖x - K x‖ ≤ 0 from norm_le_zero_iff.mp hzero
  refine le_of_forall_pos_le_add fun ε_goal hε_goal ↦ ?_
  rw [zero_add]
  set ε : ℝ := ε_goal / 3
  have hε : 0 < ε := by positivity
  obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.mp hu_weak.isBounded_range_of_toWeakSpace
  set M : ℝ := max B ‖x‖
  have hM_nonneg : 0 ≤ M := (norm_nonneg x).trans (le_max_right B ‖x‖)
  have huM : ∀ n, ‖u n‖ ≤ M := fun n ↦
    (hB (u n) (mem_range_self n)).trans (le_max_left B ‖x‖)
  have hxM : ‖x‖ ≤ M := le_max_right B ‖x‖
  obtain ⟨p, hp1, hp2, C_typ, hType⟩ := exists_nontrivial_type_of_uniformConvexSpace (E := E)
  obtain ⟨k, hk⟩ :=
    maurey_empirical_approx (E := E) hp1 hp2 hType hM_nonneg (show 0 < ε / 3 by positivity)
  obtain ⟨δ, hδ, htree⟩ :=
    gohde_tree_avg hCconv hK k (mul_nonneg two_pos.le hM_nonneg) hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hu_sub δ hδ
  obtain ⟨s, α, hα_nonneg, hα_sum, hmaz⟩ :=
    TauCeti.exists_sum_smul_mem_of_tendsto_weak hu_weak N
      (ball_mem_nhds x (by positivity : 0 < ε / 3))
  rw [mem_ball_iff_norm] at hmaz
  obtain ⟨D, y, hD_pos, hy_mem, hrat⟩ := exists_rational_avg_approx hα_nonneg hα_sum hM_nonneg
    (fun i _ ↦ huM (N + i)) (show 0 < ε / 3 by positivity)
  have hyM : ∀ a, ‖y a‖ ≤ M := fun a ↦ by
    obtain ⟨i, _, ha⟩ := hy_mem a; rw [ha]; exact huM (N + i)
  obtain ⟨f, hf⟩ := hk D hD_pos y hyM
  set w : E := ((2 ^ k : ℕ) : ℝ)⁻¹ • ∑ i : Fin (2 ^ k), y (f i)
  have hw_tree := htree x (fun i ↦ y (f i))
    (fun i ↦ by obtain ⟨j, _, hj⟩ := hy_mem (f i); rw [hj]; exact huC _)
    (fun i ↦ (norm_sub_le _ _).trans (by linarith [hyM (f i), hxM]))
    (fun i ↦ by
      obtain ⟨j, _, hj⟩ := hy_mem (f i)
      rw [hj]
      simpa [Real.dist_eq] using hN (N + j) (Nat.le_add_right N j))
  have hwC : w ∈ C := hw_tree.1
  have hwK : ‖w - K w‖ < ε := hw_tree.2
  have hwx : ‖w - x‖ < ε := by
    calc ‖w - x‖
        = ‖(w - (D : ℝ)⁻¹ • ∑ a : Fin D, y a) +
            ((D : ℝ)⁻¹ • ∑ a : Fin D, y a - ∑ i ∈ s, α i • u (N + i)) +
            (∑ i ∈ s, α i • u (N + i) - x)‖ := by abel_nf
      _ ≤ ‖w - (D : ℝ)⁻¹ • ∑ a : Fin D, y a‖ +
            ‖(D : ℝ)⁻¹ • ∑ a : Fin D, y a - ∑ i ∈ s, α i • u (N + i)‖ +
            ‖∑ i ∈ s, α i • u (N + i) - x‖ := norm_add₃_le
      _ < ε / 3 + ε / 3 + ε / 3 := by
          rw [norm_sub_rev ((D : ℝ)⁻¹ • ∑ a : Fin D, y a)]
          linarith [hf, hrat, hmaz]
      _ = ε := by ring
  have hKwx : ‖K w - K x‖ < ε := (isNonexpansiveOn_iff.mp hK hwC hxC).trans_lt hwx
  refine le_of_lt ?_
  calc ‖x - K x‖ = ‖(x - w) + (w - K w) + (K w - K x)‖ := by abel_nf
    _ ≤ ‖x - w‖ + ‖w - K w‖ + ‖K w - K x‖ := norm_add₃_le
    _ = ‖w - x‖ + ‖w - K w‖ + ‖K w - K x‖ := by rw [norm_sub_rev x w]
    _ < ε + ε + ε := by linarith
    _ = ε_goal := by dsimp [ε]; ring

/-- **Browder's Demiclosedness Principle**: in a uniformly convex real normed space `E` (without
assuming completeness), if `C ⊆ E` is closed and convex and `K : E → E` is nonexpansive on `C`,
then `x ↦ x - K x` is demiclosed on `C`. -/
public theorem IsNonexpansiveOn.isDemiclosedOn_sub [UniformConvexSpace E]
    {C : Set E} (hCcl : IsClosed C) (hCconv : Convex ℝ C)
    {K : E → E} (hK : IsNonexpansiveOn C K) :
    IsDemiclosedOn C (fun x ↦ x - K x) := by
  rw [isDemiclosedOn_sub_iff]
  intro y
  have hKy : IsNonexpansiveOn C (fun z ↦ K z + y) := by
    rw [isNonexpansiveOn_iff]
    intro a ha b hb
    simpa only [add_sub_add_right_eq_sub] using isNonexpansiveOn_iff.mp hK ha hb
  exact hKy.isDemiclosedAtOn_sub_zero hCcl hCconv

/-- Specialization of `IsNonexpansiveOn.isDemiclosedOn_sub` at `y : E`. -/
theorem IsNonexpansiveOn.isDemiclosedAtOn_sub [UniformConvexSpace E]
    {C : Set E} (hCcl : IsClosed C) (hCconv : Convex ℝ C)
    {K : E → E} (hK : IsNonexpansiveOn C K) (y : E) :
    IsDemiclosedAtOn C (fun x ↦ x - K x) y :=
  (hK.isDemiclosedOn_sub hCcl hCconv).isDemiclosedAtOn y

/-- Fixed-point extraction from weak convergence and approximate fixed-point residuals
`‖K (u n) - u n‖ → 0` for a nonexpansive map on a closed convex subset of a uniformly convex real
normed space. -/
theorem IsNonexpansiveOn.mem_fixedPointsOn_of_tendsto_weak_of_tendsto_norm_sub_zero
    [UniformConvexSpace E] {C : Set E} (hCcl : IsClosed C) (hCconv : Convex ℝ C)
    {K : E → E} (hK : IsNonexpansiveOn C K)
    {u : ℕ → E} {x : E} (huC : ∀ n, u n ∈ C)
    (hu_weak : Tendsto (fun n ↦ toWeakSpace ℝ E (u n)) atTop (𝓝 (toWeakSpace ℝ E x)))
    (hu_afps : Tendsto (fun n ↦ ‖K (u n) - u n‖) atTop (𝓝 0)) :
    x ∈ fixedPointsOn C K :=
  (hK.isDemiclosedAtOn_sub_zero hCcl hCconv).mem_fixedPointsOn_of_tendsto_norm_sub_zero
    huC hu_weak hu_afps

/-- Fixed-point extraction from weak convergence and `u n - K (u n) → 0` in norm for a
nonexpansive map on a closed convex subset of a uniformly convex real normed space. -/
theorem IsNonexpansiveOn.mem_fixedPointsOn_of_tendsto_weak_of_tendsto_sub_zero
    [UniformConvexSpace E] {C : Set E} (hCcl : IsClosed C) (hCconv : Convex ℝ C)
    {K : E → E} (hK : IsNonexpansiveOn C K)
    {u : ℕ → E} {x : E} (huC : ∀ n, u n ∈ C)
    (hu_weak : Tendsto (fun n ↦ toWeakSpace ℝ E (u n)) atTop (𝓝 (toWeakSpace ℝ E x)))
    (hu_sub : Tendsto (fun n ↦ u n - K (u n)) atTop (𝓝 0)) :
    x ∈ fixedPointsOn C K :=
  (hK.isDemiclosedAtOn_sub_zero hCcl hCconv).mem_fixedPointsOn huC hu_weak hu_sub

/-- If some nonzero Krasnoselskii average `krasnoselskiiAvg t₀ K` (`t₀ ≠ 0`) is nonexpansive on
a closed convex subset `C` of a uniformly convex real normed space `E`, then `x ↦ x - K x` is
demiclosed on `C`. -/
theorem isDemiclosedOn_sub_of_isNonexpansiveOn_krasnoselskiiAvg [UniformConvexSpace E]
    {C : Set E} (hCcl : IsClosed C) (hCconv : Convex ℝ C)
    {K : E → E} {t₀ : ℝ} (ht₀ : t₀ ≠ 0)
    (hK : IsNonexpansiveOn C (krasnoselskiiAvg t₀ K)) :
    IsDemiclosedOn C (fun x ↦ x - K x) := by
  have hdemi := hK.isDemiclosedOn_sub hCcl hCconv
  have heq : (fun x ↦ x - krasnoselskiiAvg t₀ K x) = fun x ↦ t₀ • (x - K x) := by
    ext x
    rw [← neg_sub (krasnoselskiiAvg t₀ K x) x, krasnoselskiiAvg_sub_self, ← smul_neg, neg_sub]
  rw [heq, isDemiclosedOn_smul_iff ht₀] at hdemi
  exact hdemi

/-- In a real inner product space, every $k$-strictly pseudocontractive map $K$ ($k < 1$) on a
closed convex subset $C$ has $I - K$ demiclosed on $C$. -/
theorem IsStrictlyPseudocontractiveOn.isDemiclosedOn_sub
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {C : Set H} (hCcl : IsClosed C) (hCconv : Convex ℝ C)
    {k : ℝ} {K : H → H} (hK : IsStrictlyPseudocontractiveOn C k K) :
    IsDemiclosedOn C (fun x ↦ x - K x) := by
  have hk₁ : k < 1 := (isStrictlyPseudocontractiveOn_iff.mp hK).1
  have hne : IsNonexpansiveOn C (krasnoselskiiAvg (1 - k) K) :=
    (isStrictlyPseudocontractiveOn_iff_isNonexpansiveOn_krasnoselskiiAvg hk₁).mp hK
  exact isDemiclosedOn_sub_of_isNonexpansiveOn_krasnoselskiiAvg hCcl hCconv
    (sub_pos.mpr hk₁).ne' hne

end BrowderDemiclosedness

section Witnesses

private lemma tendsto_weak_lp_two_single_zero :
    Tendsto (fun n : ℕ ↦ toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) (lp.single 2 n (1 : ℝ)))
      atTop (𝓝 (toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) 0)) := by
  rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
  intro g
  have hsumm : Summable (fun n : ℕ ↦ ‖g (lp.single 2 n (1 : ℝ))‖ ^ (2 : ℝ)) := by
    refine summable_of_sum_le (c := ‖g‖ ^ (2 : ℝ)) (fun _ ↦ by positivity) (fun s ↦ ?_)
    simpa using g.sum_norm_lp_single_rpow_le (p := 2) (by simp) s
  have hsq0 : Tendsto (fun n ↦ ‖g (lp.single 2 n (1 : ℝ))‖ ^ (2 : ℝ)) atTop (𝓝 0) :=
    hsumm.tendsto_atTop_zero
  rw [map_zero, tendsto_zero_iff_norm_tendsto_zero]
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq0
  rw [Real.sqrt_zero] at hsqrt
  refine hsqrt.congr fun n ↦ ?_
  rw [Function.comp_apply, Real.rpow_two, Real.sqrt_sq (norm_nonneg _)]

/-- Positive infinite-dimensional non-vacuity witness: on any closed convex subset `C` of
`ℓ²(ℕ, ℝ)`, `I - K` is demiclosed on `C` for every nonexpansive map `K` on `C`. -/
theorem isDemiclosedOn_sub_lp_two {C : Set (lp (fun _ : ℕ ↦ ℝ) 2)} (hCcl : IsClosed C)
    (hCconv : Convex ℝ C) {K : lp (fun _ : ℕ ↦ ℝ) 2 → lp (fun _ : ℕ ↦ ℝ) 2}
    (hK : IsNonexpansiveOn C K) :
    IsDemiclosedOn C (fun x ↦ x - K x) :=
  hK.isDemiclosedOn_sub hCcl hCconv

/-- Positive finite-dimensional witness: on `[-1, 1] ⊆ ℝ`, `x ↦ x - (-x)` is demiclosed. -/
theorem isDemiclosedOn_sub_neg_Icc :
    IsDemiclosedOn (Icc (-1 : ℝ) 1) (fun x ↦ x - (-x)) :=
  isNonexpansiveOn_neg_Icc.isDemiclosedOn_sub isClosed_Icc (convex_Icc (-1) 1)

/-- **Hypothesis-sharpness counterexample (uniform convexity is essential)**: on the reflexive
Banach space `ℓ²(ℕ, ℝ) × ℝ` with the supremum norm, the map `K (x, t) = (x, 1 - ‖x‖)` is
nonexpansive on the nonempty closed bounded convex ball `C = closedBall 0 1` (and maps `C` into
`C`), yet `I - K` is not demiclosed on `C` at `0` (witnessed by `u n = (e_n, 0)`). -/
theorem not_isDemiclosedAtOn_closedBall_lp_two_prod_real :
    ∃ (C : Set (lp (fun _ : ℕ ↦ ℝ) 2 × ℝ))
      (K : lp (fun _ : ℕ ↦ ℝ) 2 × ℝ → lp (fun _ : ℕ ↦ ℝ) 2 × ℝ),
      C.Nonempty ∧ IsBounded C ∧ IsClosed C ∧ Convex ℝ C ∧ MapsTo K C C ∧
        IsNonexpansiveOn C K ∧ ¬ IsDemiclosedAtOn C (fun z ↦ z - K z) 0 := by
  let E := lp (fun _ : ℕ ↦ ℝ) 2 × ℝ
  let C : Set E := closedBall (0 : E) 1
  let K : E → E := fun z ↦ (z.1, 1 - ‖z.1‖)
  refine ⟨C, K, ⟨0, mem_closedBall_self zero_le_one⟩, isBounded_closedBall,
    isClosed_closedBall, convex_closedBall 0 1, ?_, ?_, ?_⟩
  · intro z hz
    rw [mem_closedBall_zero_iff, Prod.norm_def] at hz ⊢
    have hx1 : ‖z.1‖ ≤ 1 := (le_max_left _ _).trans hz
    have h2 : ‖1 - ‖z.1‖‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hx1)]
      linarith [norm_nonneg z.1]
    exact max_le hx1 h2
  · rw [isNonexpansiveOn_iff]
    intro a _ b _
    rw [Prod.norm_def, Prod.norm_def]
    have hsub : K a - K b = (a.1 - b.1, ‖b.1‖ - ‖a.1‖) :=
      Prod.ext rfl (by change (1 - ‖a.1‖) - (1 - ‖b.1‖) = ‖b.1‖ - ‖a.1‖; ring)
    rw [hsub]
    have hrev : ‖‖b.1‖ - ‖a.1‖‖ ≤ ‖a.1 - b.1‖ := by
      rw [Real.norm_eq_abs, norm_sub_rev a.1 b.1]
      exact abs_norm_sub_norm_le b.1 a.1
    exact max_le ((le_max_left _ _)) (hrev.trans (le_max_left _ _))
  · intro hdemi
    let u : ℕ → E := fun n ↦ (lp.single 2 n (1 : ℝ), (0 : ℝ))
    have huC : ∀ n, u n ∈ C := fun n ↦ by
      dsimp [C, u]
      rw [mem_closedBall_zero_iff, Prod.norm_def,
        lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)]
      norm_num
    have hu_weak : Tendsto (fun n ↦ toWeakSpace ℝ E (u n)) atTop (𝓝 (toWeakSpace ℝ E 0)) := by
      rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
      intro f
      let g : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2) :=
        f.comp (ContinuousLinearMap.inl ℝ (lp (fun _ : ℕ ↦ ℝ) 2) ℝ)
      exact TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp
        tendsto_weak_lp_two_single_zero g
    have hu_sub : Tendsto (fun n ↦ u n - K (u n)) atTop (𝓝 0) := by
      have hzero : ∀ n, u n - K (u n) = 0 := fun n ↦ by
        refine Prod.ext (by simp [u, K]) ?_
        simp [u, K, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)]
      simp [hzero]
    have hres := ((isDemiclosedAtOn_iff.mp hdemi) huC hu_weak hu_sub).2
    have h2 : ((0 - K 0 : E).2 : ℝ) = 0 := congrArg Prod.snd hres
    dsimp [K] at h2
    rw [zero_sub, Prod.snd_neg] at h2
    norm_num at h2

/-- **Hypothesis-sharpness counterexample (`IsClosed C` is essential)**: on the convex open
interval `(0, 1) ⊆ ℝ`, `id` is nonexpansive, yet `x ↦ x - id x` is not demiclosed on `(0, 1)` at
`0` because `(n + 2)⁻¹ → 0 ∉ (0, 1)`. -/
theorem not_isDemiclosedAtOn_Ioo_real :
    Convex ℝ (Ioo (0 : ℝ) 1) ∧ IsNonexpansiveOn (Ioo (0 : ℝ) 1) id ∧
      ¬ IsDemiclosedAtOn (Ioo (0 : ℝ) 1) (fun x : ℝ ↦ x - id x) 0 := by
  refine ⟨convex_Ioo 0 1, fun _ _ _ _ ↦ le_rfl, fun hdemi ↦ ?_⟩
  let u : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 2)
  have huC : ∀ n, u n ∈ Ioo (0 : ℝ) 1 := fun n ↦ by
    refine ⟨by positivity, ?_⟩
    dsimp [u]; rw [div_lt_one (by positivity)]; linarith
  have hu_tend : Tendsto u atTop (𝓝 (0 : ℝ)) := by
    have h : Tendsto (fun n : ℕ ↦ 1 / (((n + 1 : ℕ) : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
    refine h.congr fun n ↦ by dsimp [u]; push_cast; ring_nf
  have hu_weak : Tendsto (fun n ↦ toWeakSpace ℝ ℝ (u n)) atTop (𝓝 (toWeakSpace ℝ ℝ 0)) :=
    (toWeakSpaceCLM ℝ ℝ).continuous.continuousAt.tendsto.comp hu_tend
  have hx0 := ((isDemiclosedAtOn_iff.mp hdemi) huC hu_weak (by simp)).1
  norm_num at hx0

/-- **Hypothesis-sharpness counterexample (`Convex ℝ C` is essential)**: on the closed unit sphere
`C = sphere 0 1` in `ℓ²(ℕ, ℝ)`, `id` is nonexpansive, yet `x ↦ x - id x` is not demiclosed on
`C` at `0` because the unit basis sequence `(e_n)` in `C` converges weakly to `0 ∉ C`. -/
theorem not_isDemiclosedAtOn_sphere_lp_two :
    IsClosed (sphere (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1) ∧
      IsNonexpansiveOn (sphere (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1) id ∧
      ¬ IsDemiclosedAtOn (sphere (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1) (fun x ↦ x - id x) 0 := by
  refine ⟨isClosed_sphere, fun _ _ _ _ ↦ le_rfl, fun hdemi ↦ ?_⟩
  let u : ℕ → lp (fun _ : ℕ ↦ ℝ) 2 := fun n ↦ lp.single 2 n (1 : ℝ)
  have huC : ∀ n, u n ∈ sphere (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1 := fun n ↦ by
    simp [u, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)]
  have hx0 := ((isDemiclosedAtOn_iff.mp hdemi) huC tendsto_weak_lp_two_single_zero (by simp)).1
  simp at hx0

/-- **Hypothesis-sharpness counterexample (`IsNonexpansiveOn C K` is essential)**: on the closed
unit ball `C = closedBall 0 1` in `ℓ²(ℕ, ℝ)`, the continuous map
`K x = x + (1 - ‖x‖) • e₀` fails demiclosedness of `I - K` at `0`. -/
theorem not_isDemiclosedAtOn_continuous_closedBall_lp_two :
    ∃ K : lp (fun _ : ℕ ↦ ℝ) 2 → lp (fun _ : ℕ ↦ ℝ) 2,
      Continuous K ∧ ¬ IsDemiclosedAtOn (closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1)
        (fun x ↦ x - K x) 0 := by
  let e0 : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 (1 : ℝ)
  let K : lp (fun _ : ℕ ↦ ℝ) 2 → lp (fun _ : ℕ ↦ ℝ) 2 := fun x ↦ x + (1 - ‖x‖) • e0
  refine ⟨K, continuous_id.add ((continuous_const.sub continuous_norm).smul continuous_const),
    fun hdemi ↦ ?_⟩
  let u : ℕ → lp (fun _ : ℕ ↦ ℝ) 2 := fun n ↦ lp.single 2 n (1 : ℝ)
  have huC : ∀ n, u n ∈ closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1 := fun n ↦ by
    simp [u, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)]
  have hu_sub : Tendsto (fun n ↦ u n - K (u n)) atTop (𝓝 0) := by
    have hzero : ∀ n, u n - K (u n) = 0 := fun n ↦ by
      simp [K, u, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)]
    simp [hzero]
  have hx := ((isDemiclosedAtOn_iff.mp hdemi) huC tendsto_weak_lp_two_single_zero hu_sub).2
  have hnorm : ‖(0 : lp (fun _ : ℕ ↦ ℝ) 2) - K 0‖ = 1 := by
    simp [K, e0, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)]
  rw [hx, norm_zero] at hnorm
  norm_num at hnorm

end Witnesses
