/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.NonsmoothOptimization.WeakConvexity
public import PaperLib.Optimization.VariationalAnalysis.ClarkeRegularity

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Generalized Goldstein Subdifferentials, Concave Deviation, and Deterministic Bisection

Generalized Goldstein `δ`-subdifferentials for arbitrary subdifferential operators, right
directional derivative calculus for pointwise maxima, one-dimensional concave deviation and the
multivariate nonconvexity modulus `Λ_h(δ)`, minimum-norm segment projection, and Kong--Lewis
deterministic bisection search for approximate minimal-norm Goldstein subgradients.

## Main declarations

- `NonsmoothOptimization.genGoldsteinSubdiff`: Goldstein `δ`-subdifferential relative to a
  general subdifferential operator `subdiff : (E → ℝ) → E → Set E`.
- `NonsmoothOptimization.IsGenApproxGoldsteinStationary`: `(δ, ε)`-Goldstein stationarity with
  respect to `subdiff`, with bridge `IsGenApproxGoldsteinStationary.to_isApproxGoldsteinStationary`
  to Clarke-Goldstein stationarity.
- `VariationalAnalysis.HasRightDirDerivAt.max_sub_const`: right directional derivative
  piecewise rule for `z ↦ max (f z - c) (g z)`, Lipschitz bound, and calculus helpers.
- `NonsmoothOptimization.concaveDeviation`, `NonsmoothOptimization.nonconvexityModulus`,
  `NonsmoothOptimization.HasFiniteNonconvexityModulus`: one-dimensional concave deviation and
  nonconvexity modulus with subadditivity `nonconvexityModulus_max_sub_const_le`.
- `NonsmoothOptimization.minNormSegment`: exact minimum-norm projection onto a line segment in a
  real inner product space with inverse-squared-norm growth `inv_norm_minNormSegment_sq_ge`.
- `NonsmoothOptimization.BisecSearchResult`, `NonsmoothOptimization.bisecLineSearch`,
  `NonsmoothOptimization.bisecSearch`: Kong--Lewis one-dimensional search and deterministic
  minimum-norm Goldstein subgradient subroutine with oracle complexity bound `bisecSearch_spec`.
-/

public section

open Filter Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace NonsmoothOptimization

/-! ### Generalized Goldstein Subdifferential -/

section GenGoldstein

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- The generalized Goldstein `δ`-subdifferential of `f` at `x` with respect to a
subdifferential map `subdiff : (E → ℝ) → E → Set E`. -/
def genGoldsteinSubdiff (subdiff : (E → ℝ) → E → Set E) (f : E → ℝ) (δ : ℝ) (x : E) : Set E :=
  convexHull ℝ (⋃ y ∈ Metric.closedBall x δ, subdiff f y)

/-- Definitional unfolding of `genGoldsteinSubdiff`. -/
theorem genGoldsteinSubdiff_def (subdiff : (E → ℝ) → E → Set E) (f : E → ℝ) (δ : ℝ) (x : E) :
    genGoldsteinSubdiff subdiff f δ x =
      convexHull ℝ (⋃ y ∈ Metric.closedBall x δ, subdiff f y) := by
  unfold genGoldsteinSubdiff; rfl

/-- Every element of `subdiff f y` for `y ∈ Metric.closedBall x δ` lies in `genGoldsteinSubdiff`. -/
theorem mem_genGoldsteinSubdiff_of_mem {subdiff : (E → ℝ) → E → Set E} {f : E → ℝ} {δ : ℝ}
    {x y g : E} (hy : y ∈ Metric.closedBall x δ) (hg : g ∈ subdiff f y) :
    g ∈ genGoldsteinSubdiff subdiff f δ x :=
  subset_convexHull ℝ _ (Set.mem_biUnion hy hg)

/-- `genGoldsteinSubdiff subdiff f δ x` is convex. -/
theorem convex_genGoldsteinSubdiff (subdiff : (E → ℝ) → E → Set E) (f : E → ℝ) (δ : ℝ) (x : E) :
    Convex ℝ (genGoldsteinSubdiff subdiff f δ x) :=
  convex_convexHull ℝ _

/-- Monotonicity of `genGoldsteinSubdiff` in the radius `δ`. -/
theorem genGoldsteinSubdiff_mono (subdiff : (E → ℝ) → E → Set E) (f : E → ℝ) {δ₁ δ₂ : ℝ}
    (hδ : δ₁ ≤ δ₂) (x : E) :
    genGoldsteinSubdiff subdiff f δ₁ x ⊆ genGoldsteinSubdiff subdiff f δ₂ x :=
  convexHull_mono (Set.biUnion_mono (Metric.closedBall_subset_closedBall hδ) fun _ _ ↦ Subset.rfl)

/-- A finite convex combination of subgradients at points in `Metric.closedBall x δ` belongs to
`genGoldsteinSubdiff subdiff f δ x`. -/
theorem sum_smul_mem_genGoldsteinSubdiff {ι : Type*} (s : Finset ι)
    {subdiff : (E → ℝ) → E → Set E} {f : E → ℝ} {δ : ℝ} {x : E}
    {w : ι → ℝ} {z g : ι → E}
    (hw0 : ∀ i ∈ s, 0 ≤ w i) (hw1 : ∑ i ∈ s, w i = 1)
    (hz : ∀ i ∈ s, z i ∈ Metric.closedBall x δ) (hg : ∀ i ∈ s, g i ∈ subdiff f (z i)) :
    ∑ i ∈ s, w i • g i ∈ genGoldsteinSubdiff subdiff f δ x :=
  (convex_genGoldsteinSubdiff subdiff f δ x).sum_mem hw0 hw1 fun i hi ↦
    mem_genGoldsteinSubdiff_of_mem (hz i hi) (hg i hi)

/-- Every element of `genGoldsteinSubdiff subdiff f δ x` is a finite convex combination of
subgradients at points in `Metric.closedBall x δ`. -/
theorem exists_fin_sum_of_mem_genGoldsteinSubdiff {subdiff : (E → ℝ) → E → Set E} {f : E → ℝ}
    {δ : ℝ} {x v : E} (hv : v ∈ genGoldsteinSubdiff subdiff f δ x) :
    ∃ (t : ℕ) (z : Fin t → E) (w : Fin t → ℝ) (g : Fin t → E),
      (∀ i, z i ∈ Metric.closedBall x δ) ∧ (∀ i, g i ∈ subdiff f (z i)) ∧
      (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧ ∑ i, w i • g i = v := by
  rw [genGoldsteinSubdiff_def, mem_convexHull_iff_exists_fintype] at hv
  obtain ⟨ι, _inst, w, p, hw0, hw1, hp, rfl⟩ := hv
  let e := Fintype.equivFin ι
  choose z hz hg using fun i ↦ Set.mem_iUnion₂.1 (hp (e.symm i))
  refine ⟨Fintype.card ι, z, fun i ↦ w (e.symm i), fun i ↦ p (e.symm i), hz, hg,
    fun i ↦ hw0 (e.symm i), ?_, ?_⟩
  · rw [← hw1]; exact Equiv.sum_comp e.symm w
  · exact Equiv.sum_comp e.symm (fun j ↦ w j • p j)

/-- `x : E` is `(δ, ε)`-Goldstein stationary for `f` relative to `subdiff` if
`genGoldsteinSubdiff subdiff f δ x` contains a vector of norm at most `ε`. -/
def IsGenApproxGoldsteinStationary (subdiff : (E → ℝ) → E → Set E) (f : E → ℝ) (δ ε : ℝ)
    (x : E) : Prop :=
  ∃ g ∈ genGoldsteinSubdiff subdiff f δ x, ‖g‖ ≤ ε

/-- Logical characterization of `IsGenApproxGoldsteinStationary`. -/
@[simp, grind =] theorem isGenApproxGoldsteinStationary_iff {subdiff : (E → ℝ) → E → Set E}
    {f : E → ℝ} {δ ε : ℝ} {x : E} :
    IsGenApproxGoldsteinStationary subdiff f δ ε x ↔
      ∃ g ∈ genGoldsteinSubdiff subdiff f δ x, ‖g‖ ≤ ε := Iff.rfl

end GenGoldstein

section ClarkeBridge

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- `genGoldsteinSubdiff clarkeGradSet` is contained in `goldsteinSubdiff`. -/
theorem genGoldsteinSubdiff_clarkeGradSet_subset (f : E → ℝ) (δ : ℝ) (x : E) :
    genGoldsteinSubdiff clarkeGradSet f δ x ⊆ goldsteinSubdiff f δ x := by
  rw [genGoldsteinSubdiff_def, goldsteinSubdiff_def, clarkeGradBall_def]
  exact subset_closure

/-- Generalized Goldstein stationarity relative to `clarkeGradSet` implies
`IsApproxGoldsteinStationary`. -/
theorem IsGenApproxGoldsteinStationary.to_isApproxGoldsteinStationary {f : E → ℝ} {δ ε : ℝ} {x : E}
    (h : IsGenApproxGoldsteinStationary clarkeGradSet f δ ε x) :
    IsApproxGoldsteinStationary f δ ε x :=
  let ⟨g, hg, hgn⟩ := h
  ⟨g, genGoldsteinSubdiff_clarkeGradSet_subset f δ x hg, hgn⟩

end ClarkeBridge

end NonsmoothOptimization

/-! ### Right Directional Derivatives -/

namespace VariationalAnalysis

section RightDirDeriv

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Subtracting a constant preserves the right directional derivative. -/
theorem HasRightDirDerivAt.sub_const {h : E → ℝ} {x v : E} {d : ℝ}
    (hd : HasRightDirDerivAt h x v d) (c : ℝ) :
    HasRightDirDerivAt (fun y ↦ h y - c) x v d := by
  rw [hasRightDirDerivAt_iff] at hd ⊢
  simpa [sub_sub_sub_cancel_right] using hd

/-- Continuity along the ray `t ↦ h (x + t • v)` as `t → 0⁺` from `HasRightDirDerivAt`. -/
theorem HasRightDirDerivAt.tendsto_ray {h : E → ℝ} {x v : E} {d : ℝ}
    (hd : HasRightDirDerivAt h x v d) :
    Filter.Tendsto (fun t : ℝ ↦ h (x + t • v)) (𝓝[>] (0 : ℝ)) (𝓝 (h x)) := by
  have hmul : Filter.Tendsto (fun t : ℝ ↦ ((h (x + t • v) - h x) / t) * t)
      (𝓝[>] (0 : ℝ)) (𝓝 (d * 0)) :=
    hd.mul (tendsto_id.mono_left nhdsWithin_le_nhds)
  rw [mul_zero] at hmul
  have heq : (fun t : ℝ ↦ ((h (x + t • v) - h x) / t) * t) =ᶠ[𝓝[>] (0 : ℝ)]
      fun t : ℝ ↦ h (x + t • v) - h x := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    exact div_mul_cancel₀ _ ht.ne'
  have hsub := hmul.congr' heq
  simpa using hsub.add_const (h x)

/-- Piecewise formula for the right directional derivative of `z ↦ max (f z - c) (g z)`. -/
theorem HasRightDirDerivAt.max_sub_const {f g : E → ℝ} {c : ℝ} {z v : E} {df dg : ℝ}
    (hf : HasRightDirDerivAt f z v df) (hg : HasRightDirDerivAt g z v dg) :
    HasRightDirDerivAt (fun y ↦ max (f y - c) (g y)) z v
      (if f z - c > g z then df else if f z - c = g z then max df dg else dg) := by
  by_cases hgt : f z - c > g z
  · simp only [hgt, ↓reduceIte]
    have hfc := (hf.sub_const c).tendsto_ray
    have hgc := hg.tendsto_ray
    have hev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
        (max (f (z + t • v) - c) (g (z + t • v)) - max (f z - c) (g z)) / t =
          ((f (z + t • v) - c) - (f z - c)) / t := by
      have hdiff : Filter.Tendsto (fun t : ℝ ↦ (f (z + t • v) - c) - g (z + t • v))
          (𝓝[>] (0 : ℝ)) (𝓝 ((f z - c) - g z)) := hfc.sub hgc
      filter_upwards [hdiff.eventually (lt_mem_nhds (sub_pos.2 hgt))] with t ht
      rw [max_eq_left (sub_pos.1 ht).le, max_eq_left hgt.le]
    exact (hf.sub_const c).congr' (hev.mono fun _ h ↦ h.symm)
  · simp only [hgt, ↓reduceIte]
    by_cases heq : f z - c = g z
    · simp only [heq, ↓reduceIte]
      have hfc' : Filter.Tendsto (fun t : ℝ ↦ ((f (z + t • v) - c) - (f z - c)) / t)
          (𝓝[>] (0 : ℝ)) (𝓝 df) := hf.sub_const c
      have hgc' : Filter.Tendsto (fun t : ℝ ↦ (g (z + t • v) - g z) / t)
          (𝓝[>] (0 : ℝ)) (𝓝 dg) := hg
      have hsup : Filter.Tendsto
          (fun t : ℝ ↦ max (((f (z + t • v) - c) - (f z - c)) / t) ((g (z + t • v) - g z) / t))
          (𝓝[>] (0 : ℝ)) (𝓝 (max df dg)) := by
        have havg : Filter.Tendsto
            (fun t : ℝ ↦
              ((((f (z + t • v) - c) - (f z - c)) / t + (g (z + t • v) - g z) / t) +
                |((f (z + t • v) - c) - (f z - c)) / t - (g (z + t • v) - g z) / t|) / 2)
            (𝓝[>] (0 : ℝ)) (𝓝 (((df + dg) + |df - dg|) / 2)) :=
          ((hfc'.add hgc').add (hfc'.sub hgc').abs).div_const 2
        have hlim_eq : ((df + dg) + |df - dg|) / 2 = max df dg := by
          rcases le_total df dg with hle | hle
          · rw [max_eq_right hle, abs_of_nonpos (sub_nonpos.2 hle)]; ring
          · rw [max_eq_left hle, abs_of_nonneg (sub_nonneg.2 hle)]; ring
        rw [hlim_eq] at havg
        refine havg.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t _
        set a := ((f (z + t • v) - c) - (f z - c)) / t
        set b := (g (z + t • v) - g z) / t
        rcases le_total a b with hle | hle
        · rw [max_eq_right hle, abs_of_nonpos (sub_nonpos.2 hle)]; ring
        · rw [max_eq_left hle, abs_of_nonneg (sub_nonneg.2 hle)]; ring
      refine hsup.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      rw [max_eq_left heq.ge, ← heq, ← max_sub_sub_right,
        div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv,
        max_mul_of_nonneg _ _ (inv_nonneg.2 ht.le)]
    · simp only [heq, ↓reduceIte]
      have hlt : f z - c < g z := lt_of_le_of_ne (not_lt.1 hgt) heq
      have hfc := (hf.sub_const c).tendsto_ray
      have hgc := hg.tendsto_ray
      have hev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
          (max (f (z + t • v) - c) (g (z + t • v)) - max (f z - c) (g z)) / t =
            (g (z + t • v) - g z) / t := by
        have hdiff : Filter.Tendsto (fun t : ℝ ↦ g (z + t • v) - (f (z + t • v) - c))
            (𝓝[>] (0 : ℝ)) (𝓝 (g z - (f z - c))) := hgc.sub hfc
        filter_upwards [hdiff.eventually (lt_mem_nhds (sub_pos.2 hlt))] with t ht
        rw [max_eq_right (sub_pos.1 ht).le, max_eq_right hlt.le]
      exact hg.congr' (hev.mono fun _ h ↦ h.symm)

/-- A right directional derivative of a locally `M`-Lipschitz function satisfies `|d| ≤ M * ‖v‖`. -/
theorem HasRightDirDerivAt.abs_le_of_lipschitzOnWith {h : E → ℝ} {M : ℝ≥0} {s : Set E}
    (hlip : LipschitzOnWith M h s) {x v : E} (hx : x ∈ s)
    (hs : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), x + t • v ∈ s) {d : ℝ}
    (hd : HasRightDirDerivAt h x v d) : |d| ≤ (M : ℝ) * ‖v‖ := by
  refine le_of_tendsto hd.abs ?_
  filter_upwards [self_mem_nhdsWithin, hs] with t (ht : 0 < t) hxs
  rw [abs_div, abs_of_pos ht, div_le_iff₀ ht, ← Real.norm_eq_abs, ← dist_eq_norm]
  calc dist (h (x + t • v)) (h x) ≤ (M : ℝ) * dist (x + t • v) x := hlip.dist_le_mul _ hxs _ hx
    _ = (M : ℝ) * (t * ‖v‖) := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le]
    _ = (M : ℝ) * ‖v‖ * t := by ring

end RightDirDeriv

end VariationalAnalysis

namespace NonsmoothOptimization

/-! ### Concave Deviation and Multivariate Nonconvexity Modulus -/

section ConcaveDeviation

/-- One-dimensional concave deviation `c_δ(ℓ)` on `[0, δ]`: the infimum of `M ≥ 0` such that
`ℓ + s` is convex on `[0, δ]` for some convex `M`-Lipschitz function `s : ℝ → ℝ`. -/
noncomputable def concaveDeviation (δ : ℝ) (ℓ : ℝ → ℝ) : ℝ :=
  sInf { M : ℝ | ∃ (hM : 0 ≤ M) (s : ℝ → ℝ),
    ConvexOn ℝ (Set.Icc 0 δ) s ∧ LipschitzOnWith ⟨M, hM⟩ s (Set.Icc 0 δ) ∧
    ConvexOn ℝ (Set.Icc 0 δ) (ℓ + s) }

/-- Finiteness certificate for `concaveDeviation δ ℓ`. -/
def HasFiniteConcaveDeviation (δ : ℝ) (ℓ : ℝ → ℝ) : Prop :=
  ∃ (M : ℝ) (hM : 0 ≤ M) (s : ℝ → ℝ),
    ConvexOn ℝ (Set.Icc 0 δ) s ∧ LipschitzOnWith ⟨M, hM⟩ s (Set.Icc 0 δ) ∧
    ConvexOn ℝ (Set.Icc 0 δ) (ℓ + s)

/-- `concaveDeviation δ ℓ` is always nonnegative. -/
theorem concaveDeviation_nonneg (δ : ℝ) (ℓ : ℝ → ℝ) : 0 ≤ concaveDeviation δ ℓ :=
  Real.sInf_nonneg fun _ ⟨hM, _⟩ ↦ hM

/-- Whenever `concaveDeviation δ ℓ < B` and `HasFiniteConcaveDeviation δ ℓ` holds, there exists a
convex `B`-Lipschitz function `s` on `[0, δ]` making `ℓ + s` convex on `[0, δ]`. -/
theorem exists_convex_lipschitz_of_concaveDeviation_lt {δ B : ℝ} {ℓ : ℝ → ℝ}
    (hfin : HasFiniteConcaveDeviation δ ℓ) (hB : concaveDeviation δ ℓ < B) :
    ∃ (hB0 : 0 ≤ B) (s : ℝ → ℝ),
      ConvexOn ℝ (Set.Icc 0 δ) s ∧ LipschitzOnWith ⟨B, hB0⟩ s (Set.Icc 0 δ) ∧
      ConvexOn ℝ (Set.Icc 0 δ) (ℓ + s) := by
  have hne : { M : ℝ | ∃ (hM : 0 ≤ M) (s : ℝ → ℝ),
      ConvexOn ℝ (Set.Icc 0 δ) s ∧ LipschitzOnWith ⟨M, hM⟩ s (Set.Icc 0 δ) ∧
      ConvexOn ℝ (Set.Icc 0 δ) (ℓ + s) }.Nonempty := by
    obtain ⟨M, hM, s, hsc, hsl, hlsc⟩ := hfin
    exact ⟨M, hM, s, hsc, hsl, hlsc⟩
  obtain ⟨M, ⟨hM0, s, hs_conv, hs_lip, hls_conv⟩, hMB⟩ := exists_lt_of_csInf_lt hne hB
  have hB0 : 0 ≤ B := hM0.trans hMB.le
  refine ⟨hB0, s, hs_conv, hs_lip.weaken (Subtype.mk_le_mk.2 hMB.le), hls_conv⟩

/-- Subadditivity of `concaveDeviation` for `r ↦ max (ℓ₁ r - c) (ℓ₂ r)` on `[0, δ]`. -/
theorem hasFiniteConcaveDeviation_max_sub_const {δ c : ℝ} {ℓ₁ ℓ₂ : ℝ → ℝ}
    (h₁ : HasFiniteConcaveDeviation δ ℓ₁) (h₂ : HasFiniteConcaveDeviation δ ℓ₂) :
    HasFiniteConcaveDeviation δ (fun r ↦ max (ℓ₁ r - c) (ℓ₂ r)) := by
  obtain ⟨M₁, hM₁, s₁, hs₁_conv, hs₁_lip, hls₁⟩ := h₁
  obtain ⟨M₂, hM₂, s₂, hs₂_conv, hs₂_lip, hls₂⟩ := h₂
  refine ⟨M₁ + M₂, add_nonneg hM₁ hM₂, s₁ + s₂, hs₁_conv.add hs₂_conv, hs₁_lip.add hs₂_lip, ?_⟩
  have hsub : ConvexOn ℝ (Set.Icc 0 δ) (fun r ↦ (ℓ₁ r + s₁ r - c) + s₂ r) :=
    ((hls₁.add (convexOn_const (-c) (convex_Icc 0 δ))).add hs₂_conv).congr fun r _ ↦ by
      simp only [Pi.add_apply]; ring
  have hright : ConvexOn ℝ (Set.Icc 0 δ) (fun r ↦ (ℓ₂ r + s₂ r) + s₁ r) :=
    hls₂.add hs₁_conv
  refine (hsub.sup hright).congr fun r _ ↦ ?_
  simp only [Pi.add_apply]
  rw [Pi.sup_apply]
  apply le_antisymm
  · refine max_le ?_ ?_
    · calc ℓ₁ r + s₁ r - c + s₂ r = (ℓ₁ r - c) + (s₁ r + s₂ r) := by
            rw [← sub_add_eq_add_sub, add_assoc]
        _ ≤ max (ℓ₁ r - c) (ℓ₂ r) + (s₁ r + s₂ r) := add_le_add_left (le_max_left _ _) _
    · calc ℓ₂ r + s₂ r + s₁ r = ℓ₂ r + (s₁ r + s₂ r) := by ac_rfl
        _ ≤ max (ℓ₁ r - c) (ℓ₂ r) + (s₁ r + s₂ r) := add_le_add_left (le_max_right _ _) _
  · rcases le_total (ℓ₁ r - c) (ℓ₂ r) with hle | hle
    · rw [max_eq_right hle]
      calc ℓ₂ r + (s₁ r + s₂ r) = ℓ₂ r + s₂ r + s₁ r := by ac_rfl
        _ ≤ max (ℓ₁ r + s₁ r - c + s₂ r) (ℓ₂ r + s₂ r + s₁ r) := le_max_right _ _
    · rw [max_eq_left hle]
      calc ℓ₁ r - c + (s₁ r + s₂ r) = ℓ₁ r + s₁ r - c + s₂ r := by
            rw [← add_assoc, sub_add_eq_add_sub]
        _ ≤ max (ℓ₁ r + s₁ r - c + s₂ r) (ℓ₂ r + s₂ r + s₁ r) := le_max_left _ _

/-- Subadditivity of `concaveDeviation` for `r ↦ max (ℓ₁ r - c) (ℓ₂ r)` on `[0, δ]`. -/
theorem concaveDeviation_max_sub_const_le {δ c : ℝ} {ℓ₁ ℓ₂ : ℝ → ℝ}
    (h₁ : HasFiniteConcaveDeviation δ ℓ₁) (h₂ : HasFiniteConcaveDeviation δ ℓ₂) :
    concaveDeviation δ (fun r ↦ max (ℓ₁ r - c) (ℓ₂ r)) ≤
      concaveDeviation δ ℓ₁ + concaveDeviation δ ℓ₂ := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨hB₁0, s₁, hs₁_conv, hs₁_lip, hls₁⟩ :=
    exists_convex_lipschitz_of_concaveDeviation_lt h₁ (lt_add_of_pos_right _ (half_pos hε))
  obtain ⟨hB₂0, s₂, hs₂_conv, hs₂_lip, hls₂⟩ :=
    exists_convex_lipschitz_of_concaveDeviation_lt h₂ (lt_add_of_pos_right _ (half_pos hε))
  have hsub : ConvexOn ℝ (Set.Icc 0 δ) (fun r ↦ (ℓ₁ r + s₁ r - c) + s₂ r) :=
    ((hls₁.add (convexOn_const (-c) (convex_Icc 0 δ))).add hs₂_conv).congr fun r _ ↦ by
      simp only [Pi.add_apply]; ring
  have hright : ConvexOn ℝ (Set.Icc 0 δ) (fun r ↦ (ℓ₂ r + s₂ r) + s₁ r) :=
    hls₂.add hs₁_conv
  have hsup : ConvexOn ℝ (Set.Icc 0 δ) ((fun r ↦ max (ℓ₁ r - c) (ℓ₂ r)) + (s₁ + s₂)) := by
    refine (hsub.sup hright).congr fun r _ ↦ ?_
    simp only [Pi.add_apply]
    rw [Pi.sup_apply]
    apply le_antisymm
    · refine max_le ?_ ?_
      · calc ℓ₁ r + s₁ r - c + s₂ r = (ℓ₁ r - c) + (s₁ r + s₂ r) := by
              rw [← sub_add_eq_add_sub, add_assoc]
          _ ≤ max (ℓ₁ r - c) (ℓ₂ r) + (s₁ r + s₂ r) := add_le_add_left (le_max_left _ _) _
      · calc ℓ₂ r + s₂ r + s₁ r = ℓ₂ r + (s₁ r + s₂ r) := by ac_rfl
          _ ≤ max (ℓ₁ r - c) (ℓ₂ r) + (s₁ r + s₂ r) := add_le_add_left (le_max_right _ _) _
    · rcases le_total (ℓ₁ r - c) (ℓ₂ r) with hle | hle
      · rw [max_eq_right hle]
        calc ℓ₂ r + (s₁ r + s₂ r) = ℓ₂ r + s₂ r + s₁ r := by ac_rfl
          _ ≤ max (ℓ₁ r + s₁ r - c + s₂ r) (ℓ₂ r + s₂ r + s₁ r) := le_max_right _ _
      · rw [max_eq_left hle]
        calc ℓ₁ r - c + (s₁ r + s₂ r) = ℓ₁ r + s₁ r - c + s₂ r := by
              rw [← add_assoc, sub_add_eq_add_sub]
          _ ≤ max (ℓ₁ r + s₁ r - c + s₂ r) (ℓ₂ r + s₂ r + s₁ r) := le_max_left _ _
  let S := { M : ℝ | ∃ (hM : 0 ≤ M) (s : ℝ → ℝ),
    ConvexOn ℝ (Set.Icc 0 δ) s ∧ LipschitzOnWith ⟨M, hM⟩ s (Set.Icc 0 δ) ∧
    ConvexOn ℝ (Set.Icc 0 δ) ((fun r ↦ max (ℓ₁ r - c) (ℓ₂ r)) + s) }
  have hmem : (concaveDeviation δ ℓ₁ + ε / 2) + (concaveDeviation δ ℓ₂ + ε / 2) ∈ S :=
    ⟨add_nonneg hB₁0 hB₂0, s₁ + s₂, hs₁_conv.add hs₂_conv, hs₁_lip.add hs₂_lip, hsup⟩
  have hbdd : BddBelow S := ⟨0, fun _ ⟨hM, _⟩ ↦ hM⟩
  have hle : concaveDeviation δ (fun r ↦ max (ℓ₁ r - c) (ℓ₂ r)) ≤
      (concaveDeviation δ ℓ₁ + ε / 2) + (concaveDeviation δ ℓ₂ + ε / 2) :=
    csInf_le hbdd hmem
  linarith

section NonconvexityModulus

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Line-segment restriction `ℓ_{h, x, y}(r) = h(x + (r / δ) • (y - x))` on `[0, δ]`. -/
noncomputable def segmentRestriction (h : E → ℝ) (δ : ℝ) (x y : E) (r : ℝ) : ℝ :=
  h (x + (r / δ) • (y - x))

/-- Definitional unfolding of `segmentRestriction`. -/
theorem segmentRestriction_def (h : E → ℝ) (δ : ℝ) (x y : E) (r : ℝ) :
    segmentRestriction h δ x y r = h (x + (r / δ) • (y - x)) := by
  unfold segmentRestriction; rfl

/-- Multivariate nonconvexity modulus `Λ_h(δ) = sup_{dist x y ≤ δ} c_δ(ℓ_{h, x, y})`. -/
noncomputable def nonconvexityModulus (h : E → ℝ) (δ : ℝ) : ℝ :=
  sSup { m : ℝ | ∃ x y : E, dist x y ≤ δ ∧ m = concaveDeviation δ (segmentRestriction h δ x y) }

/-- Uniform finiteness certificate for `nonconvexityModulus h δ`. -/
def HasFiniteNonconvexityModulus (h : E → ℝ) (δ : ℝ) : Prop :=
  ∃ B : ℝ, ∀ x y : E, dist x y ≤ δ →
    ∃ (M : ℝ) (_ : M ≤ B) (hM : 0 ≤ M) (s : ℝ → ℝ),
      ConvexOn ℝ (Set.Icc 0 δ) s ∧ LipschitzOnWith ⟨M, hM⟩ s (Set.Icc 0 δ) ∧
      ConvexOn ℝ (Set.Icc 0 δ) (segmentRestriction h δ x y + s)

/-- Definitional characterization of `HasFiniteNonconvexityModulus`. -/
theorem hasFiniteNonconvexityModulus_iff {h : E → ℝ} {δ : ℝ} :
    HasFiniteNonconvexityModulus h δ ↔
      ∃ B : ℝ, ∀ x y : E, dist x y ≤ δ →
        ∃ (M : ℝ) (_ : M ≤ B) (hM : 0 ≤ M) (s : ℝ → ℝ),
          ConvexOn ℝ (Set.Icc 0 δ) s ∧ LipschitzOnWith ⟨M, hM⟩ s (Set.Icc 0 δ) ∧
          ConvexOn ℝ (Set.Icc 0 δ) (segmentRestriction h δ x y + s) := Iff.rfl

/-- `HasFiniteNonconvexityModulus h δ` implies `HasFiniteConcaveDeviation` on every `δ`-segment. -/
theorem HasFiniteNonconvexityModulus.hasFiniteConcaveDeviation {h : E → ℝ} {δ : ℝ}
    (hh : HasFiniteNonconvexityModulus h δ) {x y : E} (hxy : dist x y ≤ δ) :
    HasFiniteConcaveDeviation δ (segmentRestriction h δ x y) := by
  obtain ⟨B, hB⟩ := hh
  obtain ⟨M, _, hM, s, hsc, hsl, hlsc⟩ := hB x y hxy
  exact ⟨M, hM, s, hsc, hsl, hlsc⟩

/-- For `dist x y ≤ δ` and `HasFiniteNonconvexityModulus h δ`,
`concaveDeviation δ (segmentRestriction h δ x y) ≤ nonconvexityModulus h δ`. -/
theorem HasFiniteNonconvexityModulus.concaveDeviation_le {h : E → ℝ} {δ : ℝ}
    (hh : HasFiniteNonconvexityModulus h δ) {x y : E} (hxy : dist x y ≤ δ) :
    concaveDeviation δ (segmentRestriction h δ x y) ≤ nonconvexityModulus h δ := by
  obtain ⟨B, hB⟩ := hh
  refine le_csSup ⟨max B 0, ?_⟩ ⟨x, y, hxy, rfl⟩
  rintro _ ⟨x', y', hxy', rfl⟩
  obtain ⟨M, hMB, hM0, s, hsc, hsl, hlsc⟩ := hB x' y' hxy'
  let S := { M' : ℝ | ∃ (hM' : 0 ≤ M') (s' : ℝ → ℝ),
    ConvexOn ℝ (Set.Icc 0 δ) s' ∧ LipschitzOnWith ⟨M', hM'⟩ s' (Set.Icc 0 δ) ∧
    ConvexOn ℝ (Set.Icc 0 δ) (segmentRestriction h δ x' y' + s') }
  have hbdd : BddBelow S := ⟨0, fun _ ⟨hM', _⟩ ↦ hM'⟩
  have hcs : concaveDeviation δ (segmentRestriction h δ x' y') ≤ M :=
    csInf_le hbdd ⟨hM0, s, hsc, hsl, hlsc⟩
  exact hcs.trans (hMB.trans (le_max_left _ _))

/-- `nonconvexityModulus h δ` is nonnegative when `0 ≤ δ` and `Nonempty E`. -/
theorem HasFiniteNonconvexityModulus.nonconvexityModulus_nonneg [Nonempty E] {h : E → ℝ} {δ : ℝ}
    (hδ : 0 ≤ δ) (hh : HasFiniteNonconvexityModulus h δ) :
    0 ≤ nonconvexityModulus h δ := by
  obtain ⟨x₀⟩ := ‹Nonempty E›
  have hx₀ : dist x₀ x₀ ≤ δ := by simpa [dist_self] using hδ
  exact (concaveDeviation_nonneg δ _).trans (hh.concaveDeviation_le hx₀)

/-- Subadditivity of the nonconvexity modulus for `z ↦ max (f z - c) (g z)`:
`Λ_{max(f - c, g)}(δ) ≤ Λ_f(δ) + Λ_g(δ)`. -/
theorem nonconvexityModulus_max_sub_const_le [Nonempty E] {f g : E → ℝ} {δ c : ℝ}
    (hδ : 0 ≤ δ) (hf : HasFiniteNonconvexityModulus f δ) (hg : HasFiniteNonconvexityModulus g δ) :
    HasFiniteNonconvexityModulus (fun z ↦ max (f z - c) (g z)) δ ∧
      nonconvexityModulus (fun z ↦ max (f z - c) (g z)) δ ≤
        nonconvexityModulus f δ + nonconvexityModulus g δ := by
  have hfin : HasFiniteNonconvexityModulus (fun z ↦ max (f z - c) (g z)) δ := by
    obtain ⟨Bf, hBf⟩ := hf
    obtain ⟨Bg, hBg⟩ := hg
    refine ⟨max Bf 0 + max Bg 0, fun x y hxy ↦ ?_⟩
    obtain ⟨Mf, hMfB, hMf0, sf, hsfc, hsfl, hlsf⟩ := hBf x y hxy
    obtain ⟨Mg, hMgB, hMg0, sg, hsgc, hsgl, hlsg⟩ := hBg x y hxy
    have hsub : ConvexOn ℝ (Set.Icc 0 δ)
        (fun r ↦ (segmentRestriction f δ x y r + sf r - c) + sg r) :=
      ((hlsf.add (convexOn_const (-c) (convex_Icc 0 δ))).add hsgc).congr fun r _ ↦ by
        simp only [Pi.add_apply]; ring
    have hright : ConvexOn ℝ (Set.Icc 0 δ)
        (fun r ↦ (segmentRestriction g δ x y r + sg r) + sf r) :=
      hlsg.add hsfc
    have hsup : ConvexOn ℝ (Set.Icc 0 δ)
        (segmentRestriction (fun z ↦ max (f z - c) (g z)) δ x y + (sf + sg)) := by
      refine (hsub.sup hright).congr fun r _ ↦ ?_
      simp only [Pi.add_apply, segmentRestriction]
      set p := x + (r / δ) • (y - x)
      rw [Pi.sup_apply]
      apply le_antisymm
      · refine max_le ?_ ?_
        · calc f p + sf r - c + sg r = (f p - c) + (sf r + sg r) := by
                rw [← sub_add_eq_add_sub, add_assoc]
            _ ≤ max (f p - c) (g p) + (sf r + sg r) := add_le_add_left (le_max_left _ _) _
        · calc g p + sg r + sf r = g p + (sf r + sg r) := by ac_rfl
            _ ≤ max (f p - c) (g p) + (sf r + sg r) := add_le_add_left (le_max_right _ _) _
      · rcases le_total (f p - c) (g p) with hle | hle
        · rw [max_eq_right hle]
          calc g p + (sf r + sg r) = g p + sg r + sf r := by ac_rfl
            _ ≤ max (f p + sf r - c + sg r) (g p + sg r + sf r) := le_max_right _ _
        · rw [max_eq_left hle]
          calc f p - c + (sf r + sg r) = f p + sf r - c + sg r := by
                rw [← add_assoc, sub_add_eq_add_sub]
            _ ≤ max (f p + sf r - c + sg r) (g p + sg r + sf r) := le_max_left _ _
    exact ⟨Mf + Mg, add_le_add (hMfB.trans (le_max_left _ _)) (hMgB.trans (le_max_left _ _)),
      add_nonneg hMf0 hMg0, sf + sg, hsfc.add hsgc, hsfl.add hsgl, hsup⟩
  refine ⟨hfin, csSup_le ?_ ?_⟩
  · obtain ⟨x₀⟩ := ‹Nonempty E›
    exact ⟨_, ⟨x₀, x₀, by simpa [dist_self] using hδ, rfl⟩⟩
  · rintro _ ⟨x, y, hxy, rfl⟩
    have hsub := concaveDeviation_max_sub_const_le (c := c)
      (hf.hasFiniteConcaveDeviation hxy) (hg.hasFiniteConcaveDeviation hxy)
    exact hsub.trans (add_le_add (hf.concaveDeviation_le hxy) (hg.concaveDeviation_le hxy))

end NonconvexityModulus

end ConcaveDeviation

/-! ### Minimum-Norm Segment Projection -/

section MinNormSegment

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Exact minimum-norm point on the line segment `[u, v]` in a real inner product space. -/
noncomputable def minNormSegment (u v : E) : E := by
  classical
  let d := v - u
  exact if d = 0 then u else u + max 0 (min 1 (⟪u, -d⟫ / ‖d‖ ^ 2)) • d

/-- Affine-combination expansion of `minNormSegment u v`. -/
theorem minNormSegment_eq_affine (u v : E) :
    minNormSegment u v =
      (1 - max 0 (min 1 (⟪u, -(v - u)⟫ / ‖v - u‖ ^ 2))) • u +
        max 0 (min 1 (⟪u, -(v - u)⟫ / ‖v - u‖ ^ 2)) • v := by
  classical
  dsimp only [minNormSegment]
  split_ifs with hd
  · have hv : v = u := sub_eq_zero.1 hd
    subst hv
    module
  · module

/-- `minNormSegment u v` belongs to `segment ℝ u v`. -/
theorem minNormSegment_mem_segment (u v : E) : minNormSegment u v ∈ segment ℝ u v := by
  classical
  dsimp only [minNormSegment]
  split_ifs with hd
  · exact left_mem_segment ℝ u v
  · set t := max 0 (min 1 (⟪u, -(v - u)⟫ / ‖v - u‖ ^ 2))
    have ht0 : 0 ≤ t := le_max_left _ _
    have ht1 : t ≤ 1 := max_le zero_le_one (min_le_left _ _)
    rw [segment_eq_image']
    exact ⟨t, ⟨ht0, ht1⟩, rfl⟩

/-- Minimum-norm property: `‖minNormSegment u v‖ ≤ ‖w‖` for every `w ∈ segment ℝ u v`. -/
theorem norm_minNormSegment_le {u v w : E} (hw : w ∈ segment ℝ u v) :
    ‖minNormSegment u v‖ ≤ ‖w‖ := by
  classical
  rw [segment_eq_image'] at hw
  obtain ⟨s, ⟨hs0, hs1⟩, rfl⟩ := hw
  dsimp only [minNormSegment]
  split_ifs with hd
  · have hv : v = u := sub_eq_zero.1 hd
    simp [hv]
  · set d := v - u
    set r := ⟪u, -d⟫ / ‖d‖ ^ 2
    set t := max 0 (min 1 r)
    have hd_pos : 0 < ‖d‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hd)
    have hquad : ∀ α : ℝ, ‖u + α • d‖ ^ 2 =
        ‖u‖ ^ 2 - 2 * α * ⟪u, -d⟫ + α ^ 2 * ‖d‖ ^ 2 := by
      intro α
      rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inner_smul_right,
        inner_neg_right]
      ring
    suffices hsq : ‖u + t • d‖ ^ 2 ≤ ‖u + s • d‖ ^ 2 from
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq
    rw [hquad t, hquad s]
    have hr : ⟪u, -d⟫ = r * ‖d‖ ^ 2 := (div_mul_cancel₀ _ hd_pos.ne').symm
    rw [hr]
    have hdiff :
        (‖u‖ ^ 2 - 2 * s * (r * ‖d‖ ^ 2) + s ^ 2 * ‖d‖ ^ 2) -
          (‖u‖ ^ 2 - 2 * t * (r * ‖d‖ ^ 2) + t ^ 2 * ‖d‖ ^ 2) =
        ((s - t) ^ 2 + 2 * (s - t) * (t - r)) * ‖d‖ ^ 2 := by ring
    suffices hnonneg : 0 ≤ (s - t) ^ 2 + 2 * (s - t) * (t - r) by
      linarith [mul_nonneg hnonneg hd_pos.le]
    have hprod : 0 ≤ (s - t) * (t - r) := by
      by_cases hr0 : r ≤ 0
      · have ht : t = 0 := max_eq_left (min_le_of_right_le hr0)
        rw [ht]
        exact mul_nonneg (sub_nonneg.2 hs0) (sub_nonneg.2 hr0)
      · push Not at hr0
        by_cases hr1 : 1 ≤ r
        · have ht : t = 1 :=
            (max_eq_right (le_min (zero_le_one : (0 : ℝ) ≤ 1) (zero_le_one.trans hr1))).trans
              (min_eq_left hr1)
          rw [ht]
          exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 hs1) (sub_nonpos.2 hr1)
        · push Not at hr1
          have ht : t = r :=
            (max_eq_right (le_min (zero_le_one : (0 : ℝ) ≤ 1) hr0.le)).trans (min_eq_right hr1.le)
          simp [ht]
    nlinarith [sq_nonneg (s - t)]

/-- Quantitative inverse-squared-norm growth when `⟪v, u⟫ ≤ (1/2) * ‖u‖^2`, `‖u‖ ≤ M`,
`‖v‖ ≤ M`, and `0 < ε < ‖u‖`: either `‖minNormSegment u v‖ ≤ ε`, or
`1 / ‖u‖ ^ 2 + 1 / (16 * M ^ 2) ≤ 1 / ‖minNormSegment u v‖ ^ 2`. -/
theorem inv_norm_minNormSegment_sq_ge {u v : E} {ε M : ℝ}
    (hε : 0 < ε) (hM : 0 < M) (hu : ε < ‖u‖) (huM : ‖u‖ ≤ M) (hvM : ‖v‖ ≤ M)
    (hinner : ⟪v, u⟫ ≤ (1 / 2) * ‖u‖ ^ 2) :
    ‖minNormSegment u v‖ ≤ ε ∨
      (ε < ‖minNormSegment u v‖ ∧
        1 / ‖u‖ ^ 2 + 1 / (16 * M ^ 2) ≤ 1 / ‖minNormSegment u v‖ ^ 2) := by
  classical
  by_cases hstop : ‖minNormSegment u v‖ ≤ ε
  · exact Or.inl hstop
  · push Not at hstop
    refine Or.inr ⟨hstop, ?_⟩
    have hu_pos : 0 < ‖u‖ := hε.trans hu
    have hu_sq_pos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos hu_pos
    have hM_sq_pos : 0 < M ^ 2 := sq_pos_of_pos hM
    set d := v - u
    have hud : ⟪u, -d⟫ = ‖u‖ ^ 2 - ⟪v, u⟫ := by
      simp only [d, neg_sub, inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm v u]
    have hud_ge : (1 / 2) * ‖u‖ ^ 2 ≤ ⟪u, -d⟫ := by linarith
    have hd_ne : d ≠ 0 := by
      intro hd0
      have hv_eq : v = u := sub_eq_zero.1 hd0
      rw [hv_eq, real_inner_self_eq_norm_sq] at hinner
      linarith
    have hd_pos : 0 < ‖d‖ := norm_pos_iff.2 hd_ne
    have hd_sq_pos : 0 < ‖d‖ ^ 2 := sq_pos_of_pos hd_pos
    set r := ⟪u, -d⟫ / ‖d‖ ^ 2
    have hr_pos : 0 < r := div_pos (lt_of_lt_of_le (by positivity) hud_ge) hd_sq_pos
    have hmin_eq : minNormSegment u v = u + min 1 r • d := by
      have hd_ne' : v - u ≠ 0 := hd_ne
      simp only [minNormSegment, hd_ne', ↓reduceIte]
      change u + max 0 (min 1 r) • d = u + min 1 r • d
      rw [max_eq_right (le_min zero_le_one hr_pos.le)]
    by_cases hr1 : 1 ≤ r
    · have hmin_v : minNormSegment u v = v := by
        rw [hmin_eq, min_eq_left hr1, one_smul]; simp [d]
      rw [hmin_v]
      have hv_pos : 0 < ‖v‖ := hε.trans (by rwa [hmin_v] at hstop)
      have hv_sq_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos hv_pos
      have hd_le_hud : ‖d‖ ^ 2 ≤ ⟪u, -d⟫ := (one_le_div hd_sq_pos).1 hr1
      have hd_expand : ‖d‖ ^ 2 = ‖v‖ ^ 2 - 2 * ⟪v, u⟫ + ‖u‖ ^ 2 := by
        simp only [d, norm_sub_sq_real, real_inner_comm u v]
      have hv_sq_le : ‖v‖ ^ 2 ≤ (1 / 2) * ‖u‖ ^ 2 := by linarith
      have h1 : 1 / ‖u‖ ^ 2 + 1 / ‖u‖ ^ 2 ≤ 1 / ‖v‖ ^ 2 := by
        rw [← two_mul, mul_one_div, div_le_div_iff₀ hu_sq_pos hv_sq_pos]
        nlinarith
      have h2 : 1 / (16 * M ^ 2) ≤ 1 / ‖u‖ ^ 2 := by
        rw [div_le_div_iff₀ (by positivity) hu_sq_pos]
        nlinarith [sq_le_sq₀ (norm_nonneg u) hM.le |>.2 huM]
      linarith
    · push Not at hr1
      have hmin_r : minNormSegment u v = u + r • d := by
        rw [hmin_eq, min_eq_right hr1.le]
      have hnorm_sq : ‖minNormSegment u v‖ ^ 2 = ‖u‖ ^ 2 - ⟪u, -d⟫ ^ 2 / ‖d‖ ^ 2 := by
        rw [hmin_r, norm_add_sq_real, norm_smul, Real.norm_of_nonneg hr_pos.le, inner_smul_right]
        have hud_neg : ⟪u, d⟫ = -⟪u, -d⟫ := by rw [inner_neg_right, neg_neg]
        have hr_mul : r * ‖d‖ ^ 2 = ⟪u, -d⟫ := div_mul_cancel₀ _ hd_sq_pos.ne'
        rw [hud_neg]
        calc ‖u‖ ^ 2 + 2 * (r * -⟪u, -d⟫) + (r * ‖d‖) ^ 2
            = ‖u‖ ^ 2 - 2 * r * ⟪u, -d⟫ + r * (r * ‖d‖ ^ 2) := by ring
          _ = ‖u‖ ^ 2 - r * ⟪u, -d⟫ := by rw [hr_mul]; ring
          _ = ‖u‖ ^ 2 - ⟪u, -d⟫ ^ 2 / ‖d‖ ^ 2 := by simp only [r]; ring
      have hd_le_2M : ‖d‖ ≤ 2 * M := by
        calc ‖v - u‖ ≤ ‖v‖ + ‖u‖ := norm_sub_le v u
          _ ≤ M + M := add_le_add hvM huM
          _ = 2 * M := by ring
      have hd_sq_le : ‖d‖ ^ 2 ≤ 4 * M ^ 2 := by
        calc ‖d‖ ^ 2 ≤ (2 * M) ^ 2 := (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 hd_le_2M
          _ = 4 * M ^ 2 := by ring
      have hdrop : ‖u‖ ^ 4 / (16 * M ^ 2) ≤ ⟪u, -d⟫ ^ 2 / ‖d‖ ^ 2 := by
        rw [div_le_div_iff₀ (by positivity) hd_sq_pos]
        have hhud_sq : ((1 / 2) * ‖u‖ ^ 2) ^ 2 ≤ ⟪u, -d⟫ ^ 2 :=
          (sq_le_sq₀ (by positivity) (by linarith)).2 hud_ge
        nlinarith
      have hmin_sq_le : ‖minNormSegment u v‖ ^ 2 ≤ ‖u‖ ^ 2 * (1 - ‖u‖ ^ 2 / (16 * M ^ 2)) := by
        rw [hnorm_sq]
        have hu4 : ‖u‖ ^ 2 * (‖u‖ ^ 2 / (16 * M ^ 2)) = ‖u‖ ^ 4 / (16 * M ^ 2) := by ring
        linarith
      have hmin_sq_pos : 0 < ‖minNormSegment u v‖ ^ 2 :=
        sq_pos_of_pos (hε.trans hstop)
      have hprod_le :
          ‖minNormSegment u v‖ ^ 2 * (1 / ‖u‖ ^ 2 + 1 / (16 * M ^ 2)) ≤ 1 := by
        calc ‖minNormSegment u v‖ ^ 2 * (1 / ‖u‖ ^ 2 + 1 / (16 * M ^ 2))
            ≤ (‖u‖ ^ 2 * (1 - ‖u‖ ^ 2 / (16 * M ^ 2))) *
                (1 / ‖u‖ ^ 2 + 1 / (16 * M ^ 2)) :=
              mul_le_mul_of_nonneg_right hmin_sq_le (by positivity)
          _ = 1 - (‖u‖ ^ 2 / (16 * M ^ 2)) ^ 2 := by
              field_simp; ring
          _ ≤ 1 := sub_le_self _ (sq_nonneg _)
      exact (le_div_iff₀' hmin_sq_pos).2 hprod_le

end MinNormSegment

/-! ### Kong--Lewis Deterministic Line Search and Minimal-Norm Goldstein Subroutine -/

section BisecSearch

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Point along the segment `[z - δ • u, z]` parameterized by `r ∈ [0, δ]`. -/
def bisecSegmentPoint (z u : E) (δ r : ℝ) : E :=
  z + (r - δ) • u

/-- Definitional unfolding of `bisecSegmentPoint`. -/
theorem bisecSegmentPoint_def (z u : E) (δ r : ℝ) :
    bisecSegmentPoint z u δ r = z + (r - δ) • u := by
  unfold bisecSegmentPoint; rfl

/-- `bisecSegmentPoint z u δ r` lies in `Metric.closedBall z δ` whenever `0 ≤ r ≤ δ` and
`‖u‖ ≤ 1`. -/
theorem bisecSegmentPoint_mem_closedBall {z u : E} {δ r : ℝ}
    (hr0 : 0 ≤ r) (hrδ : r ≤ δ) (hu : ‖u‖ ≤ 1) :
    bisecSegmentPoint z u δ r ∈ Metric.closedBall z δ := by
  rw [Metric.mem_closedBall, bisecSegmentPoint, dist_eq_norm, add_sub_cancel_left, norm_smul,
    Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.2 hrδ)]
  nlinarith [norm_nonneg u]

/-- Recursive prefix search over grid points `0, …, k` of `(n + 1)` uniform subdivisions of
`[0, δ]` used by `bisecLineSearch`. -/
noncomputable def bisecLineSearchGo (H : E → E → E) (z u : E) (δ ε : ℝ) (n : ℕ) :
    ℕ → ℝ × ℕ
  | 0 => (0, 1)
  | k + 1 =>
    let prev := bisecLineSearchGo H z u δ ε n k
    if ⟪H (bisecSegmentPoint z u δ prev.1) u, u⟫ < ε / 2 then prev
    else
      let rk := ((k + 1 : ℕ) : ℝ) * δ / (n + 1 : ℕ)
      (rk, k + 2)

/-- Deterministic uniform-grid / bisection line search finding `r ∈ [0, δ]` with
`⟪H (bisecSegmentPoint z u δ r) u, u⟫ < ε / 2` within at most `N = 1 + ⌊12 Λ_h(δ) / ε⌋`
oracle evaluations. -/
noncomputable def bisecLineSearch (H : E → E → E) (z u : E) (δ ε : ℝ) (N : ℕ) : ℝ × ℕ :=
  match N with
  | 0 => (0, 0)
  | n + 1 => bisecLineSearchGo H z u δ ε n n

/-- Oracle evaluation bound and correctness of `bisecLineSearch` under finite nonconvexity
modulus `Λ_h(δ)` (Kong & Lewis 2023, Theorem 1 & Corollary 1). -/
theorem bisecLineSearch_spec {h : E → ℝ} {H : E → E → E} {z u : E} {δ ε : ℝ}
    (hδ : 0 < δ) (hε : 0 < ε) (hu : ‖u‖ = 1)
    (hdrop : h z - h (z - δ • u) < δ * ε / 3)
    (hh_mod : HasFiniteNonconvexityModulus h δ)
    (hH_dir : ∀ y ∈ Metric.closedBall z δ,
      VariationalAnalysis.HasRightDirDerivAt h y u (⟪H y u, u⟫)) :
    let res := bisecLineSearch H z u δ ε (1 + Nat.floor (12 * nonconvexityModulus h δ / ε))
    res.1 ∈ Set.Icc 0 δ ∧ res.2 ≤ 1 + Nat.floor (12 * nonconvexityModulus h δ / ε) ∧
      ⟪H (bisecSegmentPoint z u δ res.1) u, u⟫ < ε / 2 := by
  set N := 1 + Nat.floor (12 * nonconvexityModulus h δ / ε)
  have hN_pos : 0 < N := by dsimp only [N]; omega
  have hN_real_pos : (0 : ℝ) < N := Nat.cast_pos.2 hN_pos
  have hmod_nonneg : 0 ≤ nonconvexityModulus h δ :=
    @HasFiniteNonconvexityModulus.nonconvexityModulus_nonneg _ _ _ ⟨z⟩ h δ hδ.le hh_mod
  have hN_gt : 12 * nonconvexityModulus h δ / ε < (N : ℝ) := by
    have hlt := Nat.lt_floor_add_one (12 * nonconvexityModulus h δ / ε)
    push_cast [N]; linarith
  set L := (nonconvexityModulus h δ + (N : ℝ) * ε / 12) / 2
  have hL_gt_mod : nonconvexityModulus h δ < L := by
    dsimp only [L]
    have : nonconvexityModulus h δ < (N : ℝ) * ε / 12 := by
      have h1 := (div_lt_iff₀ hε).1 hN_gt
      linarith
    linarith
  have h2L_lt : 2 * L < (N : ℝ) * (ε / 6) := by
    dsimp only [L]
    have : nonconvexityModulus h δ < (N : ℝ) * ε / 12 := by
      have h1 := (div_lt_iff₀ hε).1 hN_gt
      linarith
    linarith
  have hseg_dist : dist (z - δ • u) z ≤ δ := by
    rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hδ.le, hu,
      mul_one]
  have hseg_eq : segmentRestriction h δ (z - δ • u) z = fun r ↦ h (bisecSegmentPoint z u δ r) := by
    ext r
    simp only [segmentRestriction, bisecSegmentPoint, sub_eq_add_neg, add_assoc]
    congr 2
    rw [show z + -(z + -(δ • u)) = δ • u by abel, smul_smul, div_mul_cancel₀ _ hδ.ne']
    module
  have hcd_lt : concaveDeviation δ (fun r ↦ h (bisecSegmentPoint z u δ r)) < L := by
    rw [← hseg_eq]
    exact (hh_mod.concaveDeviation_le hseg_dist).trans_lt hL_gt_mod
  have hfin_seg : HasFiniteConcaveDeviation δ (fun r ↦ h (bisecSegmentPoint z u δ r)) := by
    rw [← hseg_eq]; exact hh_mod.hasFiniteConcaveDeviation hseg_dist
  obtain ⟨hL0, s, hs_conv, hs_lip, hls_conv⟩ :=
    exists_convex_lipschitz_of_concaveDeviation_lt hfin_seg hcd_lt
  let l : ℝ → ℝ := fun r ↦ h (bisecSegmentPoint z u δ r) - (ε / 2) * r
  let φ : ℝ → ℝ := l + s
  have hφ_conv : ConvexOn ℝ (Set.Icc 0 δ) φ := by
    have hlin : ConvexOn ℝ (Set.Icc 0 δ) (fun r : ℝ ↦ -(ε / 2) * r) :=
      ⟨convex_Icc 0 δ, fun x _ y _ a b ha hb hab ↦ by
        simp only [smul_eq_mul]
        nlinarith⟩
    convert (hls_conv.add hlin) using 1
    ext r; simp only [φ, l, Pi.add_apply]; ring
  let rPt : ℕ → ℝ := fun j ↦ (j : ℝ) * δ / (N : ℝ)
  have hrPt_mem : ∀ j ≤ N, rPt j ∈ Set.Icc 0 δ := by
    intro j hj
    refine ⟨div_nonneg (mul_nonneg (Nat.cast_nonneg _) hδ.le) hN_real_pos.le, ?_⟩
    rw [div_le_iff₀ hN_real_pos]
    have hj_cast : (j : ℝ) ≤ (N : ℝ) := Nat.cast_le.2 hj
    nlinarith
  have hrPt_step : ∀ j : ℕ, rPt (j + 1) - rPt j = δ / (N : ℝ) := by
    intro j; dsimp only [rPt]; push_cast; ring
  have hex_good : ∃ j < N, ⟪H (bisecSegmentPoint z u δ (rPt j)) u, u⟫ < ε / 2 := by
    by_contra hall
    push Not at hall
    have hstep_l : ∀ j < N,
        (s (rPt (j + 1)) - s (rPt j)) + (l (rPt (j + 1)) - l (rPt j)) ≥
          (if hj0 : j = 0 then -L * (δ / (N : ℝ)) else s (rPt j) - s (rPt (j - 1))) := by
      intro j hj
      have hj_mem := hrPt_mem j hj.le
      have hj1_mem := hrPt_mem (j + 1) (Nat.succ_le_of_lt hj)
      have hy_ball : bisecSegmentPoint z u δ (rPt j) ∈ Metric.closedBall z δ :=
        bisecSegmentPoint_mem_closedBall hj_mem.1 hj_mem.2 hu.le
      have hdir_h : VariationalAnalysis.HasRightDirDerivAt
          (fun r ↦ h (bisecSegmentPoint z u δ r)) (rPt j) 1
          (⟪H (bisecSegmentPoint z u δ (rPt j)) u, u⟫) := by
        have hraw := hH_dir (bisecSegmentPoint z u δ (rPt j)) hy_ball
        refine hraw.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t _
        simp only [bisecSegmentPoint, smul_eq_mul, mul_one, add_assoc, ← add_smul]
        congr 2
        ring_nf
      have hdir_l : VariationalAnalysis.HasRightDirDerivAt l (rPt j) 1
          (⟪H (bisecSegmentPoint z u δ (rPt j)) u, u⟫ - ε / 2) := by
        have hlin : VariationalAnalysis.HasRightDirDerivAt
            (fun r : ℝ ↦ (ε / 2) * r) (rPt j) 1 (ε / 2) := by
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
          simp only [smul_eq_mul, mul_one]; field_simp; ring
        have hsub := Tendsto.sub hdir_h hlin
        refine hsub.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t _
        dsimp only [l]; ring
      have hstep_ineq :
          (if hj0 : j = 0 then -L * (δ / (N : ℝ)) else s (rPt j) - s (rPt (j - 1))) ≤
            (s (rPt (j + 1)) - s (rPt j)) + (l (rPt (j + 1)) - l (rPt j)) := by
        have hstep_pos : 0 < δ / (N : ℝ) := div_pos hδ hN_real_pos
        have hr_lt : rPt j < rPt (j + 1) := by linarith [hrPt_step j]
        have hφ_slope : ∀ t ∈ Set.Ioo (0 : ℝ) (δ / (N : ℝ)),
            (φ (rPt j + t) - φ (rPt j)) / t ≤
              (φ (rPt (j + 1)) - φ (rPt j)) / (rPt (j + 1) - rPt j) := by
          intro t ht
          have h := hφ_conv.slope_mono_adjacent hj_mem hj1_mem
            (show rPt j < rPt j + t by linarith [ht.1])
            (show rPt j + t < rPt (j + 1) by linarith [ht.2, hrPt_step j])
          rw [add_sub_cancel_left] at h
          have hcross1 :
              (φ (rPt j + t) - φ (rPt j)) * (rPt (j + 1) - (rPt j + t)) ≤
                (φ (rPt (j + 1)) - φ (rPt j + t)) * t :=
            (div_le_div_iff₀ ht.1 (by linarith [ht.2, hrPt_step j])).1 h
          have hcross2 :
              (φ (rPt j + t) - φ (rPt j)) * (rPt (j + 1) - rPt j) ≤
                (φ (rPt (j + 1)) - φ (rPt j)) * t := by
            linarith [show (φ (rPt j + t) - φ (rPt j)) * (rPt (j + 1) - rPt j) =
                (φ (rPt j + t) - φ (rPt j)) * (rPt (j + 1) - (rPt j + t)) +
                  (φ (rPt j + t) - φ (rPt j)) * t by ring,
              show (φ (rPt (j + 1)) - φ (rPt j)) * t =
                (φ (rPt (j + 1)) - φ (rPt j + t)) * t +
                  (φ (rPt j + t) - φ (rPt j)) * t by ring]
          exact (div_le_div_iff₀ ht.1 (sub_pos.2 hr_lt)).2 hcross2
        have hdir_l_nonneg : 0 ≤ ⟪H (bisecSegmentPoint z u δ (rPt j)) u, u⟫ - ε / 2 :=
          sub_nonneg.2 (hall j hj)
        split_ifs with hj0
        · subst hj0
          have hsl : -L ≤ (φ (rPt 1) - φ (rPt 0)) / (rPt 1 - rPt 0) := by
            have hlim : Filter.Tendsto (fun t : ℝ ↦ (l (rPt 0 + t • 1) - l (rPt 0)) / t - L)
                (𝓝[>] 0) (𝓝 ((⟪H (bisecSegmentPoint z u δ (rPt 0)) u, u⟫ - ε / 2) - L)) :=
              Tendsto.sub_const hdir_l L
            have hle_lim : (⟪H (bisecSegmentPoint z u δ (rPt 0)) u, u⟫ - ε / 2) - L ≤
                (φ (rPt 1) - φ (rPt 0)) / (rPt 1 - rPt 0) := by
              refine le_of_tendsto hlim ?_
              filter_upwards [Ioo_mem_nhdsGT hstep_pos] with t ht
              have h0t_mem : rPt 0 + t ∈ Set.Icc 0 δ :=
                ⟨by linarith [hj_mem.1, ht.1], by linarith [hj1_mem.2, ht.2, hrPt_step 0]⟩
              have hs_lip_t : |s (rPt 0 + t) - s (rPt 0)| ≤ L * t := by
                have hd := hs_lip.dist_le_mul (rPt 0 + t) h0t_mem (rPt 0) hj_mem
                rw [Real.dist_eq, Real.dist_eq, add_sub_cancel_left, abs_of_pos ht.1] at hd
                exact hd
              have hs_div : -L ≤ (s (rPt 0 + t) - s (rPt 0)) / t := by
                rw [le_div_iff₀ ht.1]
                linarith [(abs_le.1 hs_lip_t).1]
              have hφ_split : (φ (rPt 0 + t) - φ (rPt 0)) / t =
                  (l (rPt 0 + t) - l (rPt 0)) / t + (s (rPt 0 + t) - s (rPt 0)) / t := by
                simp only [φ, Pi.add_apply]; ring
              have h1 := hφ_slope t ht
              rw [hφ_split] at h1
              simp only [smul_eq_mul, mul_one]
              linarith
            linarith
          have hmul := (le_div_iff₀ (sub_pos.2 hr_lt)).1 hsl
          simp only [φ, Pi.add_apply] at hmul
          rw [hrPt_step 0] at hmul
          linarith
        · have hj_pos : 0 < j := Nat.pos_of_ne_zero hj0
          have hj_pred : (j - 1) + 1 = j := Nat.sub_add_cancel hj_pos
          have hj_pred_mem : rPt (j - 1) ∈ Set.Icc 0 δ :=
            hrPt_mem (j - 1) ((Nat.sub_le j 1).trans hj.le)
          have hr_pred_step : rPt j - rPt (j - 1) = δ / (N : ℝ) := by
            conv_lhs => rw [← hj_pred]
            exact hrPt_step (j - 1)
          have hr_pred_lt : rPt (j - 1) < rPt j := by linarith
          set q := (s (rPt j) - s (rPt (j - 1))) / (rPt j - rPt (j - 1))
          have hsl : q ≤ (φ (rPt (j + 1)) - φ (rPt j)) / (rPt (j + 1) - rPt j) := by
            have hlim : Filter.Tendsto (fun t : ℝ ↦ (l (rPt j + t • 1) - l (rPt j)) / t + q)
                (𝓝[>] 0) (𝓝 ((⟪H (bisecSegmentPoint z u δ (rPt j)) u, u⟫ - ε / 2) + q)) :=
              Filter.Tendsto.add_const q hdir_l
            have hle_lim : (⟪H (bisecSegmentPoint z u δ (rPt j)) u, u⟫ - ε / 2) + q ≤
                (φ (rPt (j + 1)) - φ (rPt j)) / (rPt (j + 1) - rPt j) := by
              refine le_of_tendsto hlim ?_
              filter_upwards [Ioo_mem_nhdsGT hstep_pos] with t ht
              have hxt_mem : rPt j + t ∈ Set.Icc 0 δ :=
                ⟨by linarith [hj_mem.1, ht.1], by linarith [hj1_mem.2, ht.2, hrPt_step j]⟩
              have hs_mono := hs_conv.slope_mono_adjacent hj_pred_mem hxt_mem
                hr_pred_lt (by linarith [ht.1])
              rw [add_sub_cancel_left] at hs_mono
              have hφ_split : (φ (rPt j + t) - φ (rPt j)) / t =
                  (l (rPt j + t) - l (rPt j)) / t + (s (rPt j + t) - s (rPt j)) / t := by
                simp only [φ, Pi.add_apply]; ring
              have h1 := hφ_slope t ht
              rw [hφ_split] at h1
              simp only [smul_eq_mul, mul_one]
              linarith
            linarith
          have hmul := (le_div_iff₀ (sub_pos.2 hr_lt)).1 hsl
          simp only [q, φ, Pi.add_apply] at hmul
          rw [hrPt_step j, hr_pred_step, div_mul_cancel₀ _ hstep_pos.ne'] at hmul
          linarith
      linarith
    obtain ⟨n, hnN⟩ : ∃ n, N = n + 1 := ⟨N - 1, (Nat.sub_add_cancel hN_pos).symm⟩
    have hsum_le :
        (∑ j ∈ Finset.range N,
          if hj0 : j = 0 then -L * (δ / (N : ℝ)) else s (rPt j) - s (rPt (j - 1))) ≤
        ∑ j ∈ Finset.range N,
          ((s (rPt (j + 1)) - s (rPt j)) + (l (rPt (j + 1)) - l (rPt j))) :=
      Finset.sum_le_sum fun j hj ↦ hstep_l j (Finset.mem_range.1 hj)
    have hsum_rhs :
        (∑ j ∈ Finset.range N,
          ((s (rPt (j + 1)) - s (rPt j)) + (l (rPt (j + 1)) - l (rPt j)))) =
        (s (rPt N) - s (rPt 0)) + (l (rPt N) - l (rPt 0)) := by
      rw [Finset.sum_add_distrib, Finset.sum_range_sub (fun j ↦ s (rPt j)),
        Finset.sum_range_sub (fun j ↦ l (rPt j))]
    have hsum_lhs :
        (∑ j ∈ Finset.range N,
          if hj0 : j = 0 then -L * (δ / (N : ℝ)) else s (rPt j) - s (rPt (j - 1))) =
        -L * (δ / (N : ℝ)) + (s (rPt n) - s (rPt 0)) := by
      rw [hnN, Finset.sum_range_succ']
      simp only [↓reduceDIte, Nat.succ_ne_zero, Nat.add_sub_cancel]
      rw [Finset.sum_range_sub (fun j ↦ s (rPt j)), add_comm]
    rw [hsum_lhs, hsum_rhs] at hsum_le
    have hstep_pos : 0 < δ / (N : ℝ) := div_pos hδ hN_real_pos
    have hs_last_lip : s (rPt N) - s (rPt n) ≤ L * (δ / (N : ℝ)) := by
      have hd := hs_lip.dist_le_mul (rPt N) (hrPt_mem N le_rfl)
        (rPt n) (hrPt_mem n (by omega))
      have hstepN : rPt N - rPt n = δ / (N : ℝ) := by
        have hstepN' := hrPt_step n
        rwa [← hnN] at hstepN'
      rw [Real.dist_eq, Real.dist_eq, hstepN, abs_of_pos hstep_pos] at hd
      exact (le_abs_self _).trans hd
    have hl_diff_ge : -2 * L * (δ / (N : ℝ)) ≤ l (rPt N) - l (rPt 0) := by
      linarith
    have hr_end : rPt N = δ := by
      dsimp only [rPt]
      exact mul_div_cancel_left₀ δ hN_real_pos.ne'
    have hr_zero : rPt 0 = 0 := by
      dsimp only [rPt]; simp
    have hl_end : l (rPt N) - l (rPt 0) = h z - h (z - δ • u) - δ * ε / 2 := by
      rw [hr_end, hr_zero]
      simp only [l, bisecSegmentPoint, sub_self, zero_smul, add_zero, zero_sub, neg_smul,
        ← sub_eq_add_neg]
      ring
    have h2L_bound : -((δ * ε) / 6) < -2 * L * (δ / (N : ℝ)) := by
      have hmul := mul_lt_mul_of_pos_right h2L_lt hstep_pos
      have heq : (N : ℝ) * (ε / 6) * (δ / (N : ℝ)) = δ * ε / 6 := by
        field_simp [hN_real_pos.ne']
      linarith
    linarith
  obtain ⟨n, hnN⟩ : ∃ n, N = n + 1 := ⟨N - 1, (Nat.sub_add_cancel hN_pos).symm⟩
  have hr0_eq : rPt 0 = 0 := by dsimp only [rPt]; simp
  have hgo_inv : ∀ k ≤ n,
      let p := bisecLineSearchGo H z u δ ε n k
      p.1 ∈ Set.Icc 0 δ ∧ p.2 ≤ k + 1 ∧
        (⟪H (bisecSegmentPoint z u δ p.1) u, u⟫ < ε / 2 ∨
          (p.1 = rPt k ∧ ∀ j < k, ¬ ⟪H (bisecSegmentPoint z u δ (rPt j)) u, u⟫ < ε / 2)) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [bisecLineSearchGo]
      have h0mem := hrPt_mem 0 (Nat.zero_le _)
      rw [hr0_eq] at h0mem
      refine ⟨h0mem, le_rfl, Or.inr ⟨hr0_eq.symm, fun j hj ↦ (Nat.not_lt_zero j hj).elim⟩⟩
    | succ k ih =>
      intro hk
      obtain ⟨h1, h2, h3⟩ := ih (Nat.le_of_succ_le hk)
      simp only [bisecLineSearchGo]
      split_ifs with hcond
      · exact ⟨h1, h2.trans (Nat.le_succ _), Or.inl hcond⟩
      · have hrk1_eq : ((k + 1 : ℕ) : ℝ) * δ / (n + 1 : ℕ) = rPt (k + 1) := by
          dsimp only [rPt]; rw [hnN]
        refine ⟨by rw [hrk1_eq]; exact hrPt_mem (k + 1) (by omega), le_rfl,
          Or.inr ⟨hrk1_eq, fun j hj ↦ ?_⟩⟩
        rcases h3 with h3l | ⟨h3eq, h3all⟩
        · exact (hcond h3l).elim
        · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hlt | rfl
          · exact h3all j hlt
          · rwa [h3eq] at hcond
  obtain ⟨h1, h2, h3⟩ := hgo_inv n le_rfl
  rw [hnN]
  simp only [bisecLineSearch]
  refine ⟨h1, h2, ?_⟩
  rcases h3 with h3l | ⟨h3eq, h3all⟩
  · exact h3l
  · by_contra hnot
    obtain ⟨j, hjN, hjok⟩ := hex_good
    rw [hnN] at hjN
    rcases Nat.lt_succ_iff_lt_or_eq.1 hjN with hlt | rfl
    · exact h3all j hlt hjok
    · rw [← h3eq] at hjok
      exact hnot hjok

/-- Output of the Kong--Lewis deterministic minimum-norm Goldstein subgradient search:
the approximate minimal-norm subgradient `dir`, the number `evals` of directional subgradient
oracle calls, and the finite convex-combination witness `(numPts, pts, dirs, weights, subgrads)` in
`Metric.closedBall z δ`. -/
structure BisecSearchResult (E : Type*) where
  /-- Approximate minimal-norm element of the generalized Goldstein `δ`-subdifferential. -/
  dir : E
  /-- Total number of directional subgradient oracle evaluations performed. -/
  evals : ℕ
  /-- Number of sample points in the convex combination representing `dir`. -/
  numPts : ℕ
  /-- Sample points in `Metric.closedBall z δ`. -/
  pts : Fin numPts → E
  /-- Query directions passed to the directional subgradient oracle at each sample point. -/
  dirs : Fin numPts → E
  /-- Nonnegative convex combination weights summing to `1`. -/
  weights : Fin numPts → ℝ
  /-- Directional subgradient vectors evaluated at `(pts, dirs)`. -/
  subgrads : Fin numPts → E

/-- Recursive `t`-step minimum-norm Goldstein subgradient iteration used by `bisecSearch`. -/
noncomputable def bisecSearchGo (h : E → ℝ) (H : E → E → E) (z : E) (δ ε : ℝ) (N : ℕ) :
    ℕ → BisecSearchResult E
  | 0 =>
    { dir := H z 0
      evals := 1
      numPts := 1
      pts := fun _ ↦ z
      dirs := fun _ ↦ 0
      weights := fun _ ↦ 1
      subgrads := fun _ ↦ H z 0 }
  | t + 1 =>
    let prev := bisecSearchGo h H z δ ε N t
    if ‖prev.dir‖ ≤ ε then prev
    else
      let u := (‖prev.dir‖)⁻¹ • prev.dir
      if δ * ε / 3 ≤ h z - h (z - δ • u) then prev
      else
        let lineRes := bisecLineSearch H z u δ ε N
        let y := bisecSegmentPoint z u δ lineRes.1
        let g := H y u
        let d := g - prev.dir
        let α :=
          let _ := Classical.propDecidable (d = 0)
          if d = 0 then (0 : ℝ) else max 0 (min 1 (⟪prev.dir, -d⟫ / ‖d‖ ^ 2))
        { dir := minNormSegment prev.dir g
          evals := prev.evals + lineRes.2
          numPts := prev.numPts + 1
          pts := Fin.snoc prev.pts y
          dirs := Fin.snoc prev.dirs u
          weights := Fin.snoc (fun i ↦ (1 - α) * prev.weights i) α
          subgrads := Fin.snoc prev.subgrads g }

/-- Base-case unfolding of `bisecSearchGo` at `t = 0`. -/
theorem bisecSearchGo_zero (h : E → ℝ) (H : E → E → E) (z : E) (δ ε : ℝ) (N : ℕ) :
    bisecSearchGo h H z δ ε N 0 =
      { dir := H z 0
        evals := 1
        numPts := 1
        pts := fun _ ↦ z
        dirs := fun _ ↦ 0
        weights := fun _ ↦ 1
        subgrads := fun _ ↦ H z 0 } := by
  unfold bisecSearchGo; rfl

/-- Step unfolding of `bisecSearchGo` at `t + 1`. -/
theorem bisecSearchGo_succ (h : E → ℝ) (H : E → E → E) (z : E) (δ ε : ℝ) (N t : ℕ) :
    bisecSearchGo h H z δ ε N (t + 1) =
      let prev := bisecSearchGo h H z δ ε N t
      if ‖prev.dir‖ ≤ ε then prev
      else
        let u := (‖prev.dir‖)⁻¹ • prev.dir
        if δ * ε / 3 ≤ h z - h (z - δ • u) then prev
        else
          let lineRes := bisecLineSearch H z u δ ε N
          let y := bisecSegmentPoint z u δ lineRes.1
          let g := H y u
          let d := g - prev.dir
          let α :=
            let _ := Classical.propDecidable (d = 0)
            if d = 0 then (0 : ℝ) else max 0 (min 1 (⟪prev.dir, -d⟫ / ‖d‖ ^ 2))
          { dir := minNormSegment prev.dir g
            evals := prev.evals + lineRes.2
            numPts := prev.numPts + 1
            pts := Fin.snoc prev.pts y
            dirs := Fin.snoc prev.dirs u
            weights := Fin.snoc (fun i ↦ (1 - α) * prev.weights i) α
            subgrads := Fin.snoc prev.subgrads g } := by
  rw [bisecSearchGo]

/-- Kong--Lewis deterministic minimum-norm Goldstein subgradient subroutine (`BisecSearch`). -/
noncomputable def bisecSearch (h : E → ℝ) (H : E → E → E) (z : E) (δ ε : ℝ) (K N : ℕ) :
    BisecSearchResult E :=
  bisecSearchGo h H z δ ε N K

/-- Definitional unfolding of `bisecSearch`. -/
theorem bisecSearch_def (h : E → ℝ) (H : E → E → E) (z : E) (δ ε : ℝ) (K N : ℕ) :
    bisecSearch h H z δ ε K N = bisecSearchGo h H z δ ε N K := by
  unfold bisecSearch; rfl

/-- Exact oracle complexity and descent/stationarity guarantee for `bisecSearch`
(Kong & Lewis 2023, Theorem 1 & Corollary 1 with `σ = ε / 6`): using at most
`⌈16 * M ^ 2 / ε ^ 2⌉ * (1 + ⌊12 * Λ_h(δ) / ε⌋)` directional subgradient oracle evaluations,
`bisecSearch` returns a convex combination `ζ ∈ genGoldsteinSubdiff subdiff h δ z` satisfying
`‖ζ‖ ≤ ε` or `h z - h (z - δ • (‖ζ‖⁻¹ • ζ)) ≥ δ * ε / 3`. -/
theorem bisecSearch_spec {subdiff : (E → ℝ) → E → Set E} {h : E → ℝ} {H : E → E → E}
    {z : E} {δ ε M : ℝ}
    (hδ : 0 < δ) (hε : 0 < ε) (hM : 0 < M)
    (hH_mem : ∀ y ∈ Metric.closedBall z δ, ∀ v : E, H y v ∈ subdiff h y)
    (hH_bound : ∀ y ∈ Metric.closedBall z δ, ∀ v : E, ‖H y v‖ ≤ M)
    (hH_dir : ∀ y ∈ Metric.closedBall z δ, ∀ u : E, ‖u‖ = 1 →
      VariationalAnalysis.HasRightDirDerivAt h y u (⟪H y u, u⟫))
    (hh_mod : HasFiniteNonconvexityModulus h δ) :
    let K := Nat.ceil (16 * M ^ 2 / ε ^ 2)
    let N := 1 + Nat.floor (12 * nonconvexityModulus h δ / ε)
    let res := bisecSearch h H z δ ε (K - 1) N
    res.evals ≤ K * N ∧
      res.dir ∈ genGoldsteinSubdiff subdiff h δ z ∧
      (∀ i, res.pts i ∈ Metric.closedBall z δ) ∧
      (∀ i, res.subgrads i ∈ subdiff h (res.pts i)) ∧
      (∀ i, H (res.pts i) (res.dirs i) = res.subgrads i) ∧
      (∀ i, 0 ≤ res.weights i) ∧
      (∑ i, res.weights i = 1) ∧
      (∑ i, res.weights i • res.subgrads i = res.dir) ∧
      (‖res.dir‖ ≤ ε ∨ δ * ε / 3 ≤ h z - h (z - δ • ((‖res.dir‖)⁻¹ • res.dir))) := by
  classical
  intro K N
  have hN_pos : 1 ≤ N := Nat.le_add_right 1 _
  have hK_ge : 16 * M ^ 2 / ε ^ 2 ≤ (K : ℝ) := Nat.le_ceil _
  have hK_pos : 1 ≤ K := Nat.one_le_iff_ne_zero.2 fun hK0 ↦ by
    have hpos : (0 : ℝ) < 16 * M ^ 2 / ε ^ 2 := by positivity
    rw [hK0, Nat.cast_zero] at hK_ge
    linarith
  have hz_mem : z ∈ Metric.closedBall z δ := Metric.mem_closedBall_self hδ.le
  have hgo : ∀ t < K,
      let r := bisecSearchGo h H z δ ε N t
      r.evals ≤ 1 + t * N ∧
        r.dir ∈ genGoldsteinSubdiff subdiff h δ z ∧
        (∀ i, r.pts i ∈ Metric.closedBall z δ) ∧
        (∀ i, r.subgrads i ∈ subdiff h (r.pts i)) ∧
        (∀ i, H (r.pts i) (r.dirs i) = r.subgrads i) ∧
        (∀ i, 0 ≤ r.weights i) ∧
        (∑ i, r.weights i = 1) ∧
        (∑ i, r.weights i • r.subgrads i = r.dir) ∧
        ((‖r.dir‖ ≤ ε ∨ δ * ε / 3 ≤ h z - h (z - δ • ((‖r.dir‖)⁻¹ • r.dir))) ∨
          (ε < ‖r.dir‖ ∧ 1 / M ^ 2 + (t : ℝ) / (16 * M ^ 2) ≤ 1 / ‖r.dir‖ ^ 2)) := by
    intro t
    induction t with
    | zero =>
      intro _
      have h0_mem : H z 0 ∈ subdiff h z := hH_mem z hz_mem 0
      have h0_norm : ‖H z 0‖ ≤ M := hH_bound z hz_mem 0
      dsimp only [bisecSearchGo]
      refine ⟨by simp, mem_genGoldsteinSubdiff_of_mem hz_mem h0_mem, fun _ ↦ hz_mem,
        fun _ ↦ h0_mem, fun _ ↦ rfl, fun _ ↦ zero_le_one,
        by simp, by simp, ?_⟩
      by_cases hstop : ‖H z 0‖ ≤ ε
      · exact Or.inl (Or.inl hstop)
      · push Not at hstop
        refine Or.inr ⟨hstop, ?_⟩
        rw [Nat.cast_zero, zero_div, add_zero,
          div_le_div_iff₀ (sq_pos_of_pos hM) (sq_pos_of_pos (hε.trans hstop)), one_mul, one_mul]
        exact (sq_le_sq₀ (norm_nonneg _) hM.le).2 h0_norm
    | succ t ih =>
      intro htK
      obtain ⟨hevals, hmem, hpts, hsubg, hdirs, hw0, hw1, hsum, hinv⟩ := ih (Nat.lt_of_succ_lt htK)
      set prev := bisecSearchGo h H z δ ε N t
      dsimp only [bisecSearchGo]
      by_cases hnorm : ‖prev.dir‖ ≤ ε
      · rw [ite_eq_left hnorm]
        exact ⟨hevals.trans (by nlinarith [hN_pos]), hmem, hpts, hsubg, hdirs, hw0, hw1, hsum,
          Or.inl (Or.inl hnorm)⟩
      · rw [ite_eq_right hnorm]
        by_cases hdrop : δ * ε / 3 ≤ h z - h (z - δ • ((‖prev.dir‖)⁻¹ • prev.dir))
        · rw [ite_eq_left hdrop]
          exact ⟨hevals.trans (by nlinarith [hN_pos]), hmem, hpts, hsubg, hdirs, hw0, hw1, hsum,
            Or.inl (Or.inr hdrop)⟩
        · rw [ite_eq_right hdrop]
          push Not at hnorm hdrop
          have hprev_pos : 0 < ‖prev.dir‖ := hε.trans hnorm
          set u := (‖prev.dir‖)⁻¹ • prev.dir
          have hu_norm : ‖u‖ = 1 := by
            rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hprev_pos.le),
              inv_mul_cancel₀ hprev_pos.ne']
          have hline := bisecLineSearch_spec (H := H) hδ hε hu_norm hdrop hh_mod
            (fun y hy ↦ hH_dir y hy u hu_norm)
          dsimp only at hline
          set lineRes := bisecLineSearch H z u δ ε N
          set y := bisecSegmentPoint z u δ lineRes.1
          have hy_mem : y ∈ Metric.closedBall z δ :=
            bisecSegmentPoint_mem_closedBall hline.1.1 hline.1.2 hu_norm.le
          set g := H y u
          have hg_mem : g ∈ subdiff h y := hH_mem y hy_mem u
          have hg_norm : ‖g‖ ≤ M := hH_bound y hy_mem u
          set d := g - prev.dir
          set α := if d = 0 then (0 : ℝ) else max 0 (min 1 (⟪prev.dir, -d⟫ / ‖d‖ ^ 2))
          have hα0 : 0 ≤ α := by
            dsimp only [α]; split_ifs
            · exact le_rfl
            · exact le_max_left _ _
          have hα1 : α ≤ 1 := by
            dsimp only [α]; split_ifs
            · exact zero_le_one
            · exact max_le zero_le_one (min_le_left _ _)
          have hmin_eq : minNormSegment prev.dir g = (1 - α) • prev.dir + α • g := by
            dsimp only [minNormSegment, α, d]
            split_ifs with hd
            · simp
            · module
          have hpts' : ∀ i : Fin (prev.numPts + 1),
              (Fin.snoc prev.pts y : Fin (prev.numPts + 1) → E) i ∈ Metric.closedBall z δ :=
            Fin.lastCases (by simpa using hy_mem) (fun i ↦ by simpa using hpts i)
          have hsubg' : ∀ i : Fin (prev.numPts + 1),
              (Fin.snoc prev.subgrads g : Fin (prev.numPts + 1) → E) i ∈
                subdiff h ((Fin.snoc prev.pts y : Fin (prev.numPts + 1) → E) i) :=
            Fin.lastCases (by simpa using hg_mem) (fun i ↦ by simpa using hsubg i)
          have hdirs' : ∀ i : Fin (prev.numPts + 1),
              H ((Fin.snoc prev.pts y : Fin (prev.numPts + 1) → E) i)
                ((Fin.snoc prev.dirs u : Fin (prev.numPts + 1) → E) i) =
              (Fin.snoc prev.subgrads g : Fin (prev.numPts + 1) → E) i :=
            Fin.lastCases (by simp [g]) (fun i ↦ by simpa using hdirs i)
          have hw0' : ∀ i : Fin (prev.numPts + 1),
              0 ≤ (Fin.snoc (fun j ↦ (1 - α) * prev.weights j) α : Fin (prev.numPts + 1) → ℝ) i :=
            Fin.lastCases (by simpa using hα0)
              (fun j ↦ by simpa using mul_nonneg (sub_nonneg.2 hα1) (hw0 j))
          have hw1' : ∑ i : Fin (prev.numPts + 1),
              (Fin.snoc (fun j ↦ (1 - α) * prev.weights j) α :
                Fin (prev.numPts + 1) → ℝ) i = 1 := by
            rw [Fin.sum_univ_castSucc]
            simp only [Fin.snoc_castSucc, Fin.snoc_last, ← Finset.mul_sum, hw1]
            ring
          have hsum' : ∑ i : Fin (prev.numPts + 1),
              (Fin.snoc (fun j ↦ (1 - α) * prev.weights j) α : Fin (prev.numPts + 1) → ℝ) i •
                (Fin.snoc prev.subgrads g : Fin (prev.numPts + 1) → E) i =
              minNormSegment prev.dir g := by
            rw [Fin.sum_univ_castSucc]
            simp only [Fin.snoc_castSucc, Fin.snoc_last, mul_smul, ← Finset.smul_sum, hsum]
            rw [hmin_eq]
          have hmem' : minNormSegment prev.dir g ∈ genGoldsteinSubdiff subdiff h δ z := by
            rw [← hsum']
            exact sum_smul_mem_genGoldsteinSubdiff Finset.univ
              (fun i _ ↦ hw0' i) hw1' (fun i _ ↦ hpts' i) (fun i _ ↦ hsubg' i)
          have hprev_norm_M : ‖prev.dir‖ ≤ M := by
            rcases hinv with hstop' | ⟨_, hinv_ge⟩
            · rcases hstop' with h1 | h2
              · exact (not_le.2 hnorm h1).elim
              · exact (not_le.2 hdrop h2).elim
            · have hle : 1 / M ^ 2 ≤ 1 / ‖prev.dir‖ ^ 2 := by
                have : 0 ≤ (t : ℝ) / (16 * M ^ 2) := by positivity
                linarith
              rw [div_le_div_iff₀ (sq_pos_of_pos hM) (sq_pos_of_pos hprev_pos),
                one_mul, one_mul] at hle
              exact (sq_le_sq₀ (norm_nonneg _) hM.le).1 hle
          have hinner : ⟪g, prev.dir⟫ ≤ (1 / 2) * ‖prev.dir‖ ^ 2 := by
            have hgu : ⟪g, u⟫ < ε / 2 := hline.2.2
            have hgu_eq : ⟪g, prev.dir⟫ = ‖prev.dir‖ * ⟪g, u⟫ := by
              simp only [u, real_inner_smul_right]
              rw [← mul_assoc, mul_inv_cancel₀ hprev_pos.ne', one_mul]
            rw [hgu_eq]
            nlinarith [hnorm]
          have hgrowth := inv_norm_minNormSegment_sq_ge hε hM hnorm hprev_norm_M hg_norm hinner
          have hevals' : prev.evals + lineRes.2 ≤ 1 + (t + 1) * N := by
            calc prev.evals + lineRes.2 ≤ (1 + t * N) + N := Nat.add_le_add hevals hline.2.1
              _ = 1 + (t + 1) * N := by ring
          refine ⟨hevals', hmem', hpts', hsubg', hdirs', hw0', hw1', hsum', ?_⟩
          rcases hgrowth with hstop_new | ⟨hmin_gt, hsq_ge⟩
          · exact Or.inl (Or.inl hstop_new)
          · change ε < ‖minNormSegment prev.dir g‖ at hmin_gt
            change 1 / ‖prev.dir‖ ^ 2 + 1 / (16 * M ^ 2) ≤ 1 / ‖minNormSegment prev.dir g‖ ^ 2
              at hsq_ge
            rcases hinv with hstop' | ⟨_, hinv_ge⟩
            · rcases hstop' with h1 | h2
              · exact (not_le.2 hnorm h1).elim
              · exact (not_le.2 hdrop h2).elim
            · refine Or.inr ⟨hmin_gt, ?_⟩
              calc 1 / M ^ 2 + ((t + 1 : ℕ) : ℝ) / (16 * M ^ 2) =
                    (1 / M ^ 2 + (t : ℝ) / (16 * M ^ 2)) + 1 / (16 * M ^ 2) := by {
                  push_cast
                  ring }
                _ ≤ 1 / ‖prev.dir‖ ^ 2 + 1 / (16 * M ^ 2) := add_le_add_left hinv_ge _
                _ ≤ 1 / ‖minNormSegment prev.dir g‖ ^ 2 := hsq_ge
  obtain ⟨hevals, hmem, hpts, hsubg, hdirs, hw0, hw1, hsum, hfinal⟩ :=
    hgo (K - 1) (Nat.sub_lt hK_pos zero_lt_one)
  have hevals_le : (bisecSearch h H z δ ε (K - 1) N).evals ≤ K * N := by
    have h1 : 1 + (K - 1) * N ≤ K * N := by
      obtain ⟨k, hkK⟩ : ∃ k, K = k + 1 := ⟨K - 1, (Nat.sub_add_cancel hK_pos).symm⟩
      rw [hkK]
      simp [Nat.succ_mul]
      omega
    exact hevals.trans h1
  refine ⟨hevals_le, hmem, hpts, hsubg, hdirs, hw0, hw1, hsum, ?_⟩
  rcases hfinal with hstop | ⟨hgt_ε, hinv_K⟩
  · exact hstop
  · exfalso
    set res := bisecSearchGo h H z δ ε N (K - 1)
    have hres_pos : 0 < ‖res.dir‖ := hε.trans hgt_ε
    have hinv_le : 1 / ‖res.dir‖ ^ 2 ≤ 1 / ε ^ 2 := by
      rw [div_le_div_iff₀ (sq_pos_of_pos hres_pos) (sq_pos_of_pos hε), one_mul, one_mul]
      exact (sq_le_sq₀ hε.le (norm_nonneg _)).2 hgt_ε.le
    have hK_cast : ((K - 1 : ℕ) : ℝ) = (K : ℝ) - 1 := by simpa using Nat.cast_sub hK_pos
    have hmul := mul_le_mul_of_nonneg_left
      (show 1 / M ^ 2 + ((K - 1 : ℕ) : ℝ) / (16 * M ^ 2) ≤ 1 / ε ^ 2 by linarith)
      (show 0 ≤ 16 * M ^ 2 by positivity)
    have hlhs : 16 * M ^ 2 * (1 / M ^ 2 + ((K - 1 : ℕ) : ℝ) / (16 * M ^ 2)) =
        16 + ((K : ℝ) - 1) := by
      rw [hK_cast]; field_simp [hM.ne']
    have hrhs : 16 * M ^ 2 * (1 / ε ^ 2) = 16 * M ^ 2 / ε ^ 2 := by ring
    linarith

end BisecSearch

end NonsmoothOptimization
