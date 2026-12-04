module

public import PaperLib.Analysis.FractionalSobolev.InteriorBall
public import PaperLib.Analysis.ParabolicEllipticSchauder.DefiningBoundary

import PaperLib.Analysis.ParabolicEllipticSchauder.UnitBallDomain
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Calculus.Gradient

/-!
# Boundary Test Functions, Uniform Ball Conditions, and Exterior-Ball Normal Estimates

This module develops boundary-geometry results on `EuclideanSpace ℝ (Fin d)` built on
`TauCeti.PDE.HasCkHolderDefiningBoundary`, `TauCeti.PDE.inwardUnitNormal`, and
`PaperLib.Metric.HasUniformInteriorSphereCondition` / `PaperLib.Metric.HasUniformExteriorBall`
under standard Lean axioms:

1. **Outward unit normal (`TauCeti.PDE.definingOutwardUnitNormal`)**: defined as
   `-inwardUnitNormal Ω z`, with unit norm and boundary continuity inherited from
   `HasCkHolderDefiningBoundary`.
2. **Uniform exterior ball normal inequality
   (`TauCeti.PDE.inner_definingOutwardUnitNormal_sub_ge`)**: on any domain with a uniformly
   $C^{k,\gamma}$ defining-function boundary and a uniform exterior ball of radius `r₀ > 0`,
   `-(1 / (2 * r₀)) * ‖x - x₀‖ ^ 2 ≤ ⟪definingOutwardUnitNormal Ω x₀, x₀ - x⟫_ℝ` for all
   `x₀ ∈ frontier Ω` and `x ∈ closure Ω`.
3. **Smooth oblique boundary test function
   (`TauCeti.PDE.exists_contDiff_nonneg_inner_ge_one`)**: for a bounded domain `Ω` with a
   uniformly $C^{k,\gamma}$ defining-function boundary and a continuous vector field `ν` on
   `frontier Ω` strictly outward-pointing (`0 < ⟪definingOutwardUnitNormal Ω x, ν x⟫_ℝ`), there
   exists `φ ∈ C^∞(ℝ^d)` such that `0 ≤ φ` on `closure Ω` and `1 ≤ ⟪ν x, gradient φ x⟫_ℝ` on
   `frontier Ω`.
4. **$C^{1,1}$ implies uniform interior and exterior balls
   (`TauCeti.PDE.hasUniformInteriorSphereCondition_of_c11`,
   `TauCeti.PDE.hasUniformExteriorBall_of_c11`)**: every domain with a uniformly $C^{1,1}$
   defining-function boundary (`(r₀, M)`) satisfies both the uniform interior sphere condition and
   the uniform exterior ball condition of radius `min (r₀ / 3) (1 / (3 * M))`.
5. **Positive and negative witnesses on the 2D unit disk**: regularity, outward normal
   identification, and smooth oblique test function existence on `ball 0 1 ⊂ ℝ²`, alongside a
   sharpness counterexample showing that the tangential vector field `ν(x) = (-x 1, x 0)` fails
   strict positivity and admits no $C^1$ function with `1 ≤ ⟪ν x, gradient φ x⟫_ℝ` on
   `frontier (ball 0 1)`.

## Main declarations

* `TauCeti.PDE.definingOutwardUnitNormal`, `TauCeti.PDE.definingOutwardUnitNormal_def`,
  `TauCeti.PDE.definingOutwardUnitNormal_apply`, `TauCeti.PDE.norm_definingOutwardUnitNormal`,
  `TauCeti.PDE.continuousOn_definingOutwardUnitNormal`.
* `TauCeti.PDE.inner_definingOutwardUnitNormal_sub_ge`.
* `TauCeti.PDE.exists_contDiff_nonneg_inner_ge_one`.
* `TauCeti.PDE.hasUniformInteriorSphereCondition_of_c11`,
  `TauCeti.PDE.hasUniformExteriorBall_of_c11`.
* `TauCeti.PDE.hasCkHolderDefiningBoundary_unitDisk2D`,
  `TauCeti.PDE.definingOutwardUnitNormal_unitBall`,
  `TauCeti.PDE.exists_contDiff_nonneg_inner_ge_one_unitDisk2D`,
  `TauCeti.PDE.not_exists_contDiff_inner_ge_one_unitDisk2D_tangent`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff Convolution Gradient InnerProductSpace

namespace TauCeti.PDE

/-! ### 1. Defining Outward Unit Normal -/

section OutwardUnitNormal

variable {d : ℕ}

/-- Intrinsic chart-free outward unit normal to `Ω` at `z`, defined as `-inwardUnitNormal Ω z`. -/
def definingOutwardUnitNormal (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (z : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  -inwardUnitNormal Ω z

/-- Definitional unfolding of `TauCeti.PDE.definingOutwardUnitNormal`. -/
theorem definingOutwardUnitNormal_def (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    definingOutwardUnitNormal Ω = fun z ↦ -inwardUnitNormal Ω z := by
  funext z
  rw [definingOutwardUnitNormal]

/-- Pointwise evaluation of `TauCeti.PDE.definingOutwardUnitNormal`. -/
@[simp, grind =]
theorem definingOutwardUnitNormal_apply (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (z : EuclideanSpace ℝ (Fin d)) :
    definingOutwardUnitNormal Ω z = -inwardUnitNormal Ω z := by
  rw [definingOutwardUnitNormal]

/-- At every boundary point `z ∈ frontier Ω` of a domain satisfying `HasCkHolderDefiningBoundary`,
`definingOutwardUnitNormal Ω z` has unit Euclidean norm. -/
theorem norm_definingOutwardUnitNormal {k : ℕ} {γ r₀ M : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (h : HasCkHolderDefiningBoundary k γ r₀ M Ω)
    {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ frontier Ω) :
    ‖definingOutwardUnitNormal Ω z‖ = 1 := by
  rw [definingOutwardUnitNormal_apply, norm_neg]
  exact h.norm_inwardUnitNormal hz

/-- On any domain satisfying `HasCkHolderDefiningBoundary`, `definingOutwardUnitNormal Ω` is
continuous on `frontier Ω`. -/
theorem continuousOn_definingOutwardUnitNormal {k : ℕ} {γ r₀ M : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (h : HasCkHolderDefiningBoundary k γ r₀ M Ω) :
    ContinuousOn (definingOutwardUnitNormal Ω) (frontier Ω) :=
  h.continuousOn_inwardUnitNormal.neg.congr fun z _ ↦ definingOutwardUnitNormal_apply Ω z

end OutwardUnitNormal

/-! ### 2. Uniform Exterior Ball Normal Inequality -/

section ExteriorBallNormal

/-- Quadratic exterior-ball inequality along the outward unit normal: if `Ω` satisfies
`HasCkHolderDefiningBoundary` and `PaperLib.Metric.HasUniformExteriorBall Ω r₀`, then for all
`x₀ ∈ frontier Ω` and `x ∈ closure Ω`,
`-(1 / (2 * r₀)) * ‖x - x₀‖ ^ 2 ≤ ⟪definingOutwardUnitNormal Ω x₀, x₀ - x⟫_ℝ`. -/
theorem inner_definingOutwardUnitNormal_sub_ge
    {d k : ℕ} {γ r₁ M r₀ : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hbd : HasCkHolderDefiningBoundary k γ r₁ M Ω)
    (hext : PaperLib.Metric.HasUniformExteriorBall Ω r₀)
    {x₀ x : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ frontier Ω) (hx : x ∈ closure Ω) :
    -(1 / (2 * r₀)) * ‖x - x₀‖ ^ 2 ≤ ⟪definingOutwardUnitNormal Ω x₀, x₀ - x⟫_ℝ := by
  obtain ⟨hr₀, hex⟩ := PaperLib.Metric.hasUniformExteriorBall_iff.mp hext
  obtain ⟨y₀, hy₀_sub, hx₀_sph⟩ := hex x₀ hx₀
  have hin := hbd.hasInwardUnitNormalAt hx₀
  obtain ⟨_, hν_norm, ⟨ε, hε, hray⟩, htan⟩ := hasInwardUnitNormalAt_iff.mp hin
  let νin := inwardUnitNormal Ω x₀
  have hnot_ball : ∀ z ∈ closure Ω, z ∉ ball y₀ r₀ := fun z hz hzb ↦ by
    have hmem : z ∈ interior Ωᶜ := interior_maximal hy₀_sub isOpen_ball hzb
    rw [interior_compl] at hmem
    exact hmem hz
  have hnorm_x₀ : ‖x₀ - y₀‖ = r₀ := by simpa [mem_sphere, dist_eq_norm] using hx₀_sph
  have horth : ∀ τ : EuclideanSpace ℝ (Fin d), ⟪τ, νin⟫_ℝ = 0 → ⟪τ, x₀ - y₀⟫_ℝ = 0 := by
    intro τ hτ
    obtain ⟨γ, hγ0, hγd, hγfr⟩ := htan τ hτ
    let g : ℝ → ℝ := fun t ↦ ⟪γ t - y₀, γ t - y₀⟫_ℝ
    have hg_min : IsLocalMin g 0 := by
      refine hγfr.mono fun t ht ↦ ?_
      have hge : r₀ ≤ ‖γ t - y₀‖ := by
        rw [← dist_eq_norm, ← not_lt]
        exact hnot_ball (γ t) (frontier_subset_closure ht)
      have hsq : r₀ ^ 2 ≤ ‖γ t - y₀‖ ^ 2 := pow_le_pow_left₀ hr₀.le hge 2
      simpa [g, hγ0, hnorm_x₀, real_inner_self_eq_norm_sq] using hsq
    have hg_deriv : HasDerivAt g (2 * ⟪τ, x₀ - y₀⟫_ℝ) 0 := by
      have hd : HasDerivAt (fun t ↦ γ t - y₀) τ 0 := hγd.sub_const y₀
      have hinner := hd.inner ℝ hd
      rw [hγ0] at hinner
      refine hinner.congr_deriv ?_
      rw [real_inner_comm (x₀ - y₀) τ]
      ring
    have hzero := hg_min.hasDerivAt_eq_zero hg_deriv
    linarith
  let c : ℝ := ⟪y₀ - x₀, νin⟫_ℝ
  let w : EuclideanSpace ℝ (Fin d) := (y₀ - x₀) - c • νin
  have hw_orth : ⟪w, νin⟫_ℝ = 0 := by
    dsimp only [w, c]
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hν_norm]
    ring
  have hw_self : ⟪w, w⟫_ℝ = 0 := by
    have hwy : ⟪w, x₀ - y₀⟫_ℝ = 0 := horth w hw_orth
    have hwc : ⟪w, c • νin⟫_ℝ = 0 := by rw [real_inner_smul_right, hw_orth, mul_zero]
    calc ⟪w, w⟫_ℝ = ⟪w, y₀ - x₀⟫_ℝ - ⟪w, c • νin⟫_ℝ := inner_sub_right w (y₀ - x₀) (c • νin)
      _ = -⟪w, x₀ - y₀⟫_ℝ - 0 := by rw [hwc, ← inner_neg_right, neg_sub]
      _ = 0 := by rw [hwy]; ring
  have hy₀_sub_eq : y₀ - x₀ = c • νin := sub_eq_zero.mp (inner_self_eq_zero.mp hw_self)
  have hc_abs : |c| = r₀ := by
    have hn : ‖y₀ - x₀‖ = r₀ := by rw [norm_sub_rev]; exact hnorm_x₀
    rw [hy₀_sub_eq, norm_smul, Real.norm_eq_abs, hν_norm, mul_one] at hn
    exact hn
  have hc_ne : c ≠ r₀ := by
    intro hcr
    have hy₀_eq : y₀ = x₀ + r₀ • νin := by
      rw [← hcr, ← hy₀_sub_eq]; abel
    let t : ℝ := min (r₀ / 2) (ε / 2)
    have ht_pos : 0 < t := lt_min (half_pos hr₀) (half_pos hε)
    have ht_lt_ε : t < ε := (min_le_right _ _).trans_lt (half_lt_self hε)
    have ht_lt_r₀ : t < r₀ := (min_le_left _ _).trans_lt (half_lt_self hr₀)
    have hmem_Ω : x₀ + t • νin ∈ Ω := hray t ⟨ht_pos, ht_lt_ε⟩
    have hmem_ball : x₀ + t • νin ∈ ball y₀ r₀ := by
      rw [mem_ball, dist_eq_norm, hy₀_eq, add_sub_add_left_eq_sub, ← sub_smul, norm_smul,
        Real.norm_eq_abs, hν_norm, mul_one, abs_of_neg (sub_neg.mpr ht_lt_r₀), neg_sub]
      linarith
    exact hy₀_sub hmem_ball hmem_Ω
  have hc_eq : c = -r₀ := by
    rcases abs_eq hr₀.le |>.mp hc_abs with h1 | h2
    · exact absurd h1 hc_ne
    · exact h2
  have hy₀_eq : y₀ = x₀ + r₀ • definingOutwardUnitNormal Ω x₀ := by
    rw [definingOutwardUnitNormal_apply, smul_neg, ← neg_smul, ← hc_eq, ← hy₀_sub_eq]
    abel
  have hx_ge : r₀ ≤ ‖x - y₀‖ := by
    rw [← dist_eq_norm, ← not_lt]
    exact hnot_ball x hx
  have hsq : r₀ ^ 2 ≤ ‖x - y₀‖ ^ 2 := pow_le_pow_left₀ hr₀.le hx_ge 2
  have hnorm_out : ‖definingOutwardUnitNormal Ω x₀‖ = 1 := by
    rw [definingOutwardUnitNormal_apply, norm_neg]; exact hν_norm
  have hexpand : ‖x - y₀‖ ^ 2 =
      ‖x - x₀‖ ^ 2 + 2 * r₀ * ⟪definingOutwardUnitNormal Ω x₀, x₀ - x⟫_ℝ + r₀ ^ 2 := by
    have hsub : x - y₀ = (x - x₀) - r₀ • definingOutwardUnitNormal Ω x₀ := by
      rw [hy₀_eq]; abel
    rw [hsub, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hr₀.le, hnorm_out, mul_one,
      real_inner_smul_right]
    have hneg : ⟪x - x₀, definingOutwardUnitNormal Ω x₀⟫_ℝ =
        -⟪definingOutwardUnitNormal Ω x₀, x₀ - x⟫_ℝ := by
      rw [real_inner_comm, ← inner_neg_right, neg_sub]
    rw [hneg]
    ring
  rw [hexpand] at hsq
  have hmul : -‖x - x₀‖ ^ 2 ≤ 2 * r₀ * ⟪definingOutwardUnitNormal Ω x₀, x₀ - x⟫_ℝ := by
    linarith
  have h2r₀ : 0 < 2 * r₀ := by positivity
  calc -(1 / (2 * r₀)) * ‖x - x₀‖ ^ 2 = -‖x - x₀‖ ^ 2 / (2 * r₀) := by ring
    _ ≤ ⟪definingOutwardUnitNormal Ω x₀, x₀ - x⟫_ℝ := (div_le_iff₀' h2r₀).mpr hmul

end ExteriorBallNormal

/-! ### 3. Smooth Oblique Boundary Test Function -/

section ObliqueTestFunction

private lemma inter_subset_defining_eq_btf {α : Type*} {A B B' : Set α} {P : α → Prop}
    (hsub : B' ⊆ B) (h : A ∩ B = {x ∈ B | P x}) :
    A ∩ B' = {x ∈ B' | P x} := by
  ext x
  simp only [mem_inter_iff, mem_ofPred_eq]
  refine ⟨fun ⟨ha, hb'⟩ ↦ ⟨hb', ?_⟩, fun ⟨hb', hp⟩ ↦ ⟨?_, hb'⟩⟩
  · have hm : x ∈ A ∩ B := ⟨ha, hsub hb'⟩; rw [h] at hm; exact hm.2
  · have hm : x ∈ {w ∈ B | P w} := ⟨hsub hb', hp⟩; rw [← h] at hm; exact hm.1

private lemma precompR_lsmul_eq (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).precompR E =
      (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] (E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ)) := by
  ext c f
  simp

private lemma fderiv_mul_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {x : E} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    fderiv ℝ (fun y ↦ f y * g y) x = f x • fderiv ℝ g x + g x • fderiv ℝ f x := by
  have h := (hf.hasFDerivAt.fun_mul hg.hasFDerivAt).fderiv
  simpa [smul_eq_mul, add_comm] using h

private lemma gradient_mul_smooth {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f g : E → ℝ} {x : E} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) :
    gradient (fun y ↦ f y * g y) x = f x • gradient g x + g x • gradient f x := by
  simp only [gradient, fderiv_mul_smooth hf hg, map_add, map_smul]

private lemma gradient_sum_smooth {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (s : Finset ι) {f : ι → E → ℝ} {x : E}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) x) :
    gradient (fun y ↦ ∑ i ∈ s, f i y) x = ∑ i ∈ s, gradient (f i) x := by
  have hsum_fn : (fun y ↦ ∑ i ∈ s, f i y) = ∑ i ∈ s, f i :=
    funext fun y ↦ (Finset.sum_apply y s f).symm
  have hfd : HasFDerivAt (fun y ↦ ∑ i ∈ s, f i y) (∑ i ∈ s, fderiv ℝ (f i) x) x := by
    rw [hsum_fn]
    exact HasFDerivAt.sum fun i hi ↦ (hf i hi).hasFDerivAt
  simp only [gradient, hfd.fderiv, map_sum]

/-- Existence of a globally smooth oblique boundary test function: if `Ω ⊆ ℝ^d` is bounded with a
uniformly $C^{k,\gamma}$ defining-function boundary and `ν` is continuous on `frontier Ω` with
`0 < ⟪definingOutwardUnitNormal Ω x, ν x⟫_ℝ` for every `x ∈ frontier Ω`, then there exists
`φ ∈ C^∞(ℝ^d)` such that `0 ≤ φ x` on `closure Ω` and `1 ≤ ⟪ν x, gradient φ x⟫_ℝ` on
`frontier Ω`. -/
theorem exists_contDiff_nonneg_inner_ge_one
    {d k : ℕ} {γ r₀ M : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hbdd : Bornology.IsBounded Ω)
    (hbd : HasCkHolderDefiningBoundary k γ r₀ M Ω)
    {ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hν_cont : ContinuousOn ν (frontier Ω))
    (hν_pos : ∀ x ∈ frontier Ω, 0 < ⟪definingOutwardUnitNormal Ω x, ν x⟫_ℝ) :
    ∃ φ : EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiff ℝ ∞ φ ∧
      (∀ x ∈ closure Ω, 0 ≤ φ x) ∧
      (∀ x ∈ frontier Ω, 1 ≤ ⟪ν x, gradient φ x⟫_ℝ) := by
  by_cases hfr_empty : frontier Ω = ∅
  · exact ⟨fun _ ↦ 0, contDiff_const, fun _ _ ↦ le_rfl, fun x hx ↦ by simp [hfr_empty] at hx⟩
  have hfr_ne : (frontier Ω).Nonempty := Set.nonempty_iff_ne_empty.mpr hfr_empty
  have hcl_compact : IsCompact (closure Ω) := hbdd.isCompact_closure
  have hfr_compact : IsCompact (frontier Ω) :=
    hcl_compact.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨_, hk, _, hr₀, _, _, hdef⟩ := hasCkHolderDefiningBoundary_iff.mp hbd
  have hloc : ∀ z : frontier Ω,
      ∃ (φz : EuclideanSpace ℝ (Fin d) → ℝ) (ρz : ℝ),
        ContDiff ℝ 1 φz ∧ 0 < ρz ∧ ρz ≤ r₀ ∧
        (∀ x ∈ ball (z : EuclideanSpace ℝ (Fin d)) ρz, 1 / 2 ≤ ‖gradient φz x‖) ∧
        Ω ∩ ball (z : EuclideanSpace ℝ (Fin d)) r₀ =
          {x ∈ ball (z : EuclideanSpace ℝ (Fin d)) r₀ | 0 < φz x} ∧
        frontier Ω ∩ ball (z : EuclideanSpace ℝ (Fin d)) r₀ =
          {x ∈ ball (z : EuclideanSpace ℝ (Fin d)) r₀ | φz x = 0} := by
    rintro ⟨z, hz⟩
    obtain ⟨φz, hφ_cd, _, hgrad1, _, _, hΩ_eq, hfr_eq⟩ := hdef z hz
    have hφ_c1 : ContDiff ℝ 1 φz := hφ_cd.of_le (by exact_mod_cast hk)
    have hgrad_cont : Continuous (gradient φz) :=
      (InnerProductSpace.toDual ℝ _).symm.continuous.comp (hφ_c1.continuous_fderiv one_ne_zero)
    have hopen_nbhd : IsOpen {x : EuclideanSpace ℝ (Fin d) | 1 / 2 < ‖gradient φz x‖} :=
      isOpen_lt continuous_const hgrad_cont.norm
    have hz_in : z ∈ {x : EuclideanSpace ℝ (Fin d) | 1 / 2 < ‖gradient φz x‖} := by
      dsimp only [mem_ofPred_eq]; linarith
    obtain ⟨ρ₁, hρ₁_pos, hρ₁_sub⟩ := Metric.isOpen_iff.mp hopen_nbhd z hz_in
    refine ⟨φz, min ρ₁ r₀, hφ_c1, lt_min hρ₁_pos hr₀, min_le_right _ _, fun x hx ↦ ?_,
      hΩ_eq, hfr_eq⟩
    exact (hρ₁_sub (ball_subset_ball (min_le_left _ _) hx)).le
  choose φ_fn ρ_fn hφ_c1 hρ_pos hρ_le hgrad_lb hΩ_def hfr_def using hloc
  obtain ⟨t, ht_cover⟩ := hfr_compact.elim_finite_subcover
    (fun z : frontier Ω ↦ ball (z : EuclideanSpace ℝ (Fin d)) (ρ_fn z / 2))
    (fun _ ↦ isOpen_ball) fun x hx ↦
      Set.mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (half_pos (hρ_pos ⟨x, hx⟩))⟩
  let χ : frontier Ω → ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) := fun z ↦
    ⟨ρ_fn z / 2, 3 * ρ_fn z / 4, half_pos (hρ_pos z), by linarith [hρ_pos z]⟩
  let bump : frontier Ω → EuclideanSpace ℝ (Fin d) → ℝ := fun z x ↦
    (χ z) (x - (z : EuclideanSpace ℝ (Fin d)))
  have hbump_cd : ∀ z : frontier Ω, ContDiff ℝ ∞ (bump z) := fun z ↦
    (χ z).contDiff.comp (contDiff_id.sub contDiff_const)
  have hbump_nonneg : ∀ (z : frontier Ω) (x : EuclideanSpace ℝ (Fin d)), 0 ≤ bump z x :=
    fun z x ↦ (χ z).nonneg
  have hbump_one : ∀ (z : frontier Ω) (x : EuclideanSpace ℝ (Fin d)),
      x ∈ ball (z : EuclideanSpace ℝ (Fin d)) (ρ_fn z / 2) → bump z x = 1 := fun z x hx ↦ by
    apply (χ z).one_of_mem_closedBall
    rw [mem_closedBall, dist_zero_right]
    rw [mem_ball, dist_eq_norm] at hx
    exact hx.le
  have hbump_tsupport : ∀ z : frontier Ω, tsupport (bump z) =
      closedBall (z : EuclideanSpace ℝ (Fin d)) (3 * ρ_fn z / 4) := by
    intro z
    have hsupp : Function.support (bump z) =
        ball (z : EuclideanSpace ℝ (Fin d)) (3 * ρ_fn z / 4) := by
      ext x
      have hne : bump z x ≠ 0 ↔ x - (z : EuclideanSpace ℝ (Fin d)) ∈ Function.support (χ z) :=
        Iff.rfl
      rw [Function.mem_support, hne, (χ z).support_eq, mem_ball, dist_zero_right, mem_ball,
        dist_eq_norm]
    change closure (Function.support (bump z)) =
      closedBall (z : EuclideanSpace ℝ (Fin d)) (3 * ρ_fn z / 4)
    rw [hsupp, closure_ball _ (by linarith [hρ_pos z])]
  have hbump_cs : ∀ z : frontier Ω, HasCompactSupport (bump z) := fun z ↦ by
    rw [HasCompactSupport, hbump_tsupport z]
    exact isCompact_closedBall _ _
  let term : frontier Ω → EuclideanSpace ℝ (Fin d) → ℝ := fun z x ↦ bump z x * (-φ_fn z x)
  have hterm_cd : ∀ z : frontier Ω, ContDiff ℝ 1 (term z) := fun z ↦
    ((hbump_cd z).of_le (by simp)).mul (hφ_c1 z).neg
  have hterm_cs : ∀ z : frontier Ω, HasCompactSupport (term z) := fun z ↦
    (hbump_cs z).mul_right
  let ψ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ∑ z ∈ t, term z x
  have hψ_cd : ContDiff ℝ 1 ψ := ContDiff.sum fun z _ ↦ hterm_cd z
  have hψ_cs : HasCompactSupport ψ := by
    refine HasCompactSupport.of_support_subset_isCompact
      (t.isCompact_biUnion fun z _ ↦ hterm_cs z) fun x hx ↦ ?_
    by_contra hnot
    apply hx
    refine Finset.sum_eq_zero fun z hz ↦ ?_
    have hz_not : x ∉ tsupport (term z) := fun hmem ↦ hnot (mem_biUnion hz hmem)
    exact image_eq_zero_of_notMem_tsupport hz_not
  have hterm_grad : ∀ z : frontier Ω, ∀ x ∈ frontier Ω,
      gradient (term z) x =
        (bump z x * ‖gradient (φ_fn z) x‖) • definingOutwardUnitNormal Ω x := by
    intro z x hx
    by_cases hbx : x ∈ ball (z : EuclideanSpace ℝ (Fin d)) (ρ_fn z)
    · have hbx_r0 : x ∈ ball (z : EuclideanSpace ℝ (Fin d)) r₀ :=
        ball_subset_ball (hρ_le z) hbx
      have hφx0 : φ_fn z x = 0 := by
        have hm : x ∈ frontier Ω ∩ ball (z : EuclideanSpace ℝ (Fin d)) r₀ := ⟨hx, hbx_r0⟩
        rw [hfr_def z] at hm; exact hm.2
      have hgrad_pos : 0 < ‖gradient (φ_fn z) x‖ := by linarith [hgrad_lb z x hbx]
      have hrx_pos : 0 < r₀ - dist x (z : EuclideanSpace ℝ (Fin d)) :=
        sub_pos.mpr (mem_ball.mp hbx_r0)
      have hsub : ball x (r₀ - dist x (z : EuclideanSpace ℝ (Fin d))) ⊆
          ball (z : EuclideanSpace ℝ (Fin d)) r₀ := ball_subset_ball' (by linarith)
      have hin : inwardUnitNormal Ω x =
          ‖gradient (φ_fn z) x‖⁻¹ • gradient (φ_fn z) x := by
        refine inwardUnitNormal_eq_of_localDefining hrx_pos (hφ_c1 z).contDiffOn hφx0
          (norm_pos_iff.mp hgrad_pos) ?_ ?_
        · exact inter_subset_defining_eq_btf hsub (hΩ_def z)
        · exact inter_subset_defining_eq_btf hsub (hfr_def z)
      have hout : -gradient (φ_fn z) x =
          ‖gradient (φ_fn z) x‖ • definingOutwardUnitNormal Ω x := by
        rw [definingOutwardUnitNormal_apply, hin, smul_neg, smul_smul,
          mul_inv_cancel₀ hgrad_pos.ne', one_smul]
      have hdiff_b : DifferentiableAt ℝ (bump z) x :=
        ((hbump_cd z).differentiable (by simp)) x
      have hdiff_n : DifferentiableAt ℝ (fun y ↦ -φ_fn z y) x :=
        ((hφ_c1 z).neg.differentiable one_ne_zero) x
      rw [show term z = fun y ↦ bump z y * (-φ_fn z y) from rfl,
        gradient_mul_smooth hdiff_b hdiff_n]
      have hneg_zero : (-φ_fn z x) • gradient (bump z) x = 0 := by
        simp [hφx0]
      rw [hneg_zero, add_zero, show (fun y ↦ -φ_fn z y) = -φ_fn z from rfl,
        TauCeti.gradient_neg, hout, smul_smul]
    · have hx_out : x ∈ (closedBall (z : EuclideanSpace ℝ (Fin d)) (3 * ρ_fn z / 4))ᶜ := by
        rw [mem_compl_iff, mem_closedBall, not_le]
        rw [mem_ball, not_lt] at hbx
        linarith [hρ_pos z]
      have hbx0 : bump z x = 0 := image_eq_zero_of_notMem_tsupport (by rwa [hbump_tsupport z])
      have hev0 : term z =ᶠ[𝓝 x] 0 := by
        filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hx_out] with y hy
        have hy_not : y ∉ tsupport (bump z) := by rwa [hbump_tsupport z]
        simp [term, image_eq_zero_of_notMem_tsupport hy_not]
      have hgrad0 : gradient (term z) x = 0 := by
        simp [gradient, hev0.fderiv_eq]
      rw [hgrad0, hbx0, zero_mul, zero_smul]
  have hψ_grad : ∀ x ∈ frontier Ω,
      ∃ c : ℝ, 1 / 2 ≤ c ∧ gradient ψ x = c • definingOutwardUnitNormal Ω x := by
    intro x hx
    have hdiff_t : ∀ z ∈ t, DifferentiableAt ℝ (term z) x := fun z _ ↦
      ((hterm_cd z).differentiable one_ne_zero) x
    have hsum : gradient ψ x = ∑ z ∈ t, gradient (term z) x :=
      gradient_sum_smooth t hdiff_t
    have hrew : ∑ z ∈ t, gradient (term z) x =
        (∑ z ∈ t, bump z x * ‖gradient (φ_fn z) x‖) • definingOutwardUnitNormal Ω x := by
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun z _ ↦ hterm_grad z x hx
    refine ⟨∑ z ∈ t, bump z x * ‖gradient (φ_fn z) x‖, ?_, hsum.trans hrew⟩
    obtain ⟨z₀, hz₀t, hxz₀⟩ := mem_iUnion₂.mp (ht_cover hx)
    have hnonneg : ∀ z ∈ t, 0 ≤ bump z x * ‖gradient (φ_fn z) x‖ := fun z _ ↦
      mul_nonneg (hbump_nonneg z x) (norm_nonneg _)
    have hz₀_term : 1 / 2 ≤ bump z₀ x * ‖gradient (φ_fn z₀) x‖ := by
      rw [hbump_one z₀ x hxz₀, one_mul]
      exact hgrad_lb z₀ x (ball_subset_ball (half_le_self (hρ_pos z₀).le) hxz₀)
    exact hz₀_term.trans (Finset.single_le_sum hnonneg hz₀t)
  have hψ_fd_cont : Continuous (fderiv ℝ ψ) := hψ_cd.continuous_fderiv one_ne_zero
  have hψ_grad_cont : Continuous (gradient ψ) :=
    (InnerProductSpace.toDual ℝ _).symm.continuous.comp hψ_fd_cont
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ⟪ν x, gradient ψ x⟫_ℝ
  have hg_cont : ContinuousOn g (frontier Ω) := hν_cont.inner hψ_grad_cont.continuousOn
  have hg_pos : ∀ x ∈ frontier Ω, 0 < g x := fun x hx ↦ by
    obtain ⟨c, hc, hgrad_eq⟩ := hψ_grad x hx
    dsimp only [g]
    rw [hgrad_eq, real_inner_smul_right, real_inner_comm]
    exact mul_pos (by linarith) (hν_pos x hx)
  obtain ⟨x_m, hx_m_mem, hx_m_min⟩ := hfr_compact.exists_isMinOn hfr_ne hg_cont
  let c₀ : ℝ := g x_m / 2
  have hc₀_pos : 0 < c₀ := half_pos (hg_pos x_m hx_m_mem)
  have hg_lb : ∀ x ∈ frontier Ω, 2 * c₀ ≤ g x := fun x hx ↦ by
    have hle : g x_m ≤ g x := hx_m_min hx
    dsimp only [c₀]; linarith
  obtain ⟨x_M, _, hx_M_max⟩ := hfr_compact.exists_isMaxOn hfr_ne hν_cont.norm
  let Nν : ℝ := ‖ν x_M‖ + 1
  have hNν_pos : 0 < Nν := by positivity
  have hν_bd : ∀ x ∈ frontier Ω, ‖ν x‖ ≤ Nν := fun x hx ↦
    (hx_M_max hx).trans (by dsimp only [Nν]; linarith)
  let ε : ℝ := c₀ / Nν
  have hε_pos : 0 < ε := div_pos hc₀_pos hNν_pos
  have huc : UniformContinuous (fderiv ℝ ψ) :=
    hψ_fd_cont.uniformContinuous_of_tendsto_cocompact (hψ_cs.fderiv ℝ).is_zero_at_infty
  obtain ⟨δ, hδ_pos, hδ_spec⟩ := Metric.uniformContinuous_iff.mp huc ε hε_pos
  let κ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) :=
    ⟨δ / 2, δ, half_pos hδ_pos, half_lt_self hδ_pos⟩
  let ψδ : EuclideanSpace ℝ (Fin d) → ℝ :=
    κ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] ψ
  have hψδ_smooth : ContDiff ℝ ∞ ψδ :=
    κ.hasCompactSupport_normed.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
      κ.contDiff_normed hψ_cd.continuous.locallyIntegrable
  have hψδ_fderiv : ∀ x : EuclideanSpace ℝ (Fin d),
      fderiv ℝ ψδ x =
        (κ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] fderiv ℝ ψ) x := fun x ↦ by
    have hfd := hψ_cs.hasFDerivAt_convolution_right (μ := volume)
      (ContinuousLinearMap.lsmul ℝ ℝ) κ.integrable_normed.locallyIntegrable hψ_cd x
    rw [precompR_lsmul_eq] at hfd
    exact hfd.fderiv
  have hψδ_grad_close : ∀ x : EuclideanSpace ℝ (Fin d),
      ‖gradient ψδ x - gradient ψ x‖ ≤ ε := fun x ↦ by
    rw [TauCeti.norm_gradient_sub_gradient_eq_norm_fderiv_sub, ← dist_eq_norm, hψδ_fderiv x]
    refine κ.dist_normed_convolution_le hψ_fd_cont.aestronglyMeasurable fun y hy ↦ ?_
    exact (hδ_spec (by simpa [mem_ball] using hy)).le
  have hψδ_inner : ∀ x ∈ frontier Ω, c₀ ≤ ⟪ν x, gradient ψδ x⟫_ℝ := fun x hx ↦ by
    have hdiff_le : ⟪ν x, gradient ψ x - gradient ψδ x⟫_ℝ ≤ c₀ := by
      calc ⟪ν x, gradient ψ x - gradient ψδ x⟫_ℝ
          ≤ ‖ν x‖ * ‖gradient ψ x - gradient ψδ x‖ := real_inner_le_norm _ _
        _ = ‖ν x‖ * ‖gradient ψδ x - gradient ψ x‖ := by rw [norm_sub_rev]
        _ ≤ Nν * ε := mul_le_mul (hν_bd x hx) (hψδ_grad_close x) (norm_nonneg _) hNν_pos.le
        _ = c₀ := by dsimp only [ε]; field_simp
    have hsplit : ⟪ν x, gradient ψ x⟫_ℝ - ⟪ν x, gradient ψδ x⟫_ℝ =
        ⟪ν x, gradient ψ x - gradient ψδ x⟫_ℝ := by
      rw [inner_sub_right]
    linarith [hg_lb x hx]
  have hcl_ne : (closure Ω).Nonempty := ⟨x_m, frontier_subset_closure hx_m_mem⟩
  obtain ⟨x_min, _, hx_min_le⟩ := hcl_compact.exists_isMinOn hcl_ne
    (hψδ_smooth.continuous.const_smul c₀⁻¹).continuousOn
  let C : ℝ := -(c₀⁻¹ * ψδ x_min)
  let φ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ c₀⁻¹ * ψδ x + C
  refine ⟨φ, (contDiff_const.mul hψδ_smooth).add contDiff_const, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hle : c₀⁻¹ * ψδ x_min ≤ c₀⁻¹ * ψδ x := hx_min_le hx
    dsimp only [φ, C]
    linarith
  · have hgrad_φ : gradient φ x = c₀⁻¹ • gradient ψδ x := by
      have hfd : HasFDerivAt φ (c₀⁻¹ • fderiv ℝ ψδ x) x :=
        ((hψδ_smooth.differentiable (by simp) x).hasFDerivAt.const_mul c₀⁻¹).add_const C
      simp only [gradient, hfd.fderiv, map_smul]
    rw [hgrad_φ, real_inner_smul_right]
    have h1 : c₀⁻¹ * c₀ ≤ c₀⁻¹ * ⟪ν x, gradient ψδ x⟫_ℝ :=
      mul_le_mul_of_nonneg_left (hψδ_inner x hx) (inv_nonneg.mpr hc₀_pos.le)
    rw [inv_mul_cancel₀ hc₀_pos.ne'] at h1
    exact h1

end ObliqueTestFunction

/-! ### 4. $C^{1,1}$ Implies Uniform Interior and Exterior Balls -/

section C11SphereConditions

private lemma abs_sub_add_inner_le_of_c11 {d : ℕ} {r₀ M : ℝ}
    (hM : 0 ≤ M) {z : EuclideanSpace ℝ (Fin d)}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hhold : ∀ x ∈ ball z r₀, ∀ y ∈ ball z r₀,
      ‖iteratedFDeriv ℝ 1 φ x - iteratedFDeriv ℝ 1 φ y‖ ≤ M * ‖x - y‖ ^ (1 : ℝ))
    (hz : z ∈ ball z r₀) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ ball z r₀) :
    |φ x - (φ z + ⟪gradient φ z, x - z⟫_ℝ)| ≤ M * ‖x - z‖ ^ 2 := by
  let g : ℝ → ℝ := fun t ↦ φ (z + t • (x - z)) - φ z - t * ⟪gradient φ z, x - z⟫_ℝ
  have hg_deriv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt g
        (fderiv ℝ φ (z + t • (x - z)) (x - z) - fderiv ℝ φ z (x - z)) (Icc 0 1) t := by
    intro t _
    have hline : HasDerivAt (fun s : ℝ ↦ z + s • (x - z)) (x - z) t := by
      simpa using ((hasDerivAt_id t).smul_const (x - z)).const_add z
    have hφ_fd : HasFDerivAt φ (fderiv ℝ φ (z + t • (x - z))) (z + t • (x - z)) :=
      (hφ.differentiable one_ne_zero _).hasFDerivAt
    have h1 : HasDerivAt (fun s : ℝ ↦ φ (z + s • (x - z)) - φ z)
        (fderiv ℝ φ (z + t • (x - z)) (x - z)) t :=
      (hφ_fd.comp_hasDerivAt t hline).sub_const (φ z)
    have h2 : HasDerivAt (fun s : ℝ ↦ s * ⟪gradient φ z, x - z⟫_ℝ)
        ⟪gradient φ z, x - z⟫_ℝ t := by
      simpa using (hasDerivAt_id t).mul_const ⟪gradient φ z, x - z⟫_ℝ
    have h3 : HasDerivAt g
        (fderiv ℝ φ (z + t • (x - z)) (x - z) - ⟪gradient φ z, x - z⟫_ℝ) t :=
      h1.sub h2
    rw [inner_gradient_left] at h3
    exact h3.hasDerivWithinAt
  have hg_bound : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ φ (z + t • (x - z)) (x - z) - fderiv ℝ φ z (x - z)‖ ≤ M * ‖x - z‖ ^ 2 := by
    intro t ht
    have hmem : z + t • (x - z) ∈ ball z r₀ := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg ht.1]
      have hx_norm : ‖x - z‖ < r₀ := by simpa [mem_ball, dist_eq_norm] using hx
      nlinarith [ht.2, norm_nonneg (x - z)]
    have hsub_apply :
        fderiv ℝ φ (z + t • (x - z)) (x - z) - fderiv ℝ φ z (x - z) =
          (iteratedFDeriv ℝ 1 φ (z + t • (x - z)) - iteratedFDeriv ℝ 1 φ z) (fun _ ↦ x - z) := by
      simp [iteratedFDeriv_one_apply]
    have hlip :
        ‖iteratedFDeriv ℝ 1 φ (z + t • (x - z)) - iteratedFDeriv ℝ 1 φ z‖ ≤
          M * (t * ‖x - z‖) := by
      have hh := hhold (z + t • (x - z)) hmem z hz
      rw [Real.rpow_one, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1] at hh
      exact hh
    have hle :
        ‖(iteratedFDeriv ℝ 1 φ (z + t • (x - z)) - iteratedFDeriv ℝ 1 φ z) (fun _ ↦ x - z)‖ ≤
          ‖iteratedFDeriv ℝ 1 φ (z + t • (x - z)) - iteratedFDeriv ℝ 1 φ z‖ *
            ∏ _ : Fin 1, ‖x - z‖ :=
      ContinuousMultilinearMap.le_opNorm _ _
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one] at hle
    rw [hsub_apply]
    calc ‖(iteratedFDeriv ℝ 1 φ (z + t • (x - z)) - iteratedFDeriv ℝ 1 φ z) (fun _ ↦ x - z)‖
        ≤ (M * (t * ‖x - z‖)) * ‖x - z‖ :=
          hle.trans (mul_le_mul_of_nonneg_right hlip (norm_nonneg _))
      _ ≤ (M * (1 * ‖x - z‖)) * ‖x - z‖ := by
          gcongr; exact ht.2
      _ = M * ‖x - z‖ ^ 2 := by ring
  have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le hg_deriv hg_bound
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  simpa [g, Real.norm_eq_abs, sub_add_eq_sub_sub] using hmvt

/-- Every domain satisfying a uniformly $C^{1,1}$ defining-function boundary condition with
parameters `(r₀, M)` satisfies the uniform interior sphere condition with radius
`min (r₀ / 3) (1 / (3 * M))`. -/
theorem hasUniformInteriorSphereCondition_of_c11
    {d : ℕ} {r₀ M : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hbd : HasCkHolderDefiningBoundary 1 1 r₀ M Ω) :
    PaperLib.Metric.HasUniformInteriorSphereCondition Ω (min (r₀ / 3) (1 / (3 * M))) := by
  obtain ⟨_, _, _, hr₀, hM, _, hdef⟩ := hasCkHolderDefiningBoundary_iff.mp hbd
  let r : ℝ := min (r₀ / 3) (1 / (3 * M))
  have hr_pos : 0 < r := lt_min (by positivity) (by positivity)
  have hr_le_r₀ : r ≤ r₀ / 3 := min_le_left _ _
  have hr_le_M : r ≤ 1 / (3 * M) := min_le_right _ _
  refine PaperLib.Metric.hasUniformInteriorSphereCondition_iff.mpr ⟨hr_pos, fun z hz ↦ ?_⟩
  obtain ⟨φ, hφ, hφz, hgrad1, _, hhold, hΩ_eq, _⟩ := hdef z hz
  have hhold1 := hhold zero_lt_one
  have hgrad_pos : 0 < ‖gradient φ z‖ := lt_of_lt_of_le zero_lt_one hgrad1
  let ν : EuclideanSpace ℝ (Fin d) := ‖gradient φ z‖⁻¹ • gradient φ z
  have hν_norm : ‖ν‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hgrad_pos.le),
      inv_mul_cancel₀ hgrad_pos.ne']
  let y₀ : EuclideanSpace ℝ (Fin d) := z + r • ν
  refine ⟨y₀, hr_pos, fun x hx ↦ ?_, hz, ?_⟩
  · have hx_ball_r₀ : x ∈ ball z r₀ := by
      rw [mem_ball, dist_eq_norm] at hx ⊢
      have h1 : ‖x - z‖ ≤ ‖x - y₀‖ + ‖y₀ - z‖ := by
        simpa [sub_add_sub_cancel] using norm_add_le (x - y₀) (y₀ - z)
      have hyz : ‖y₀ - z‖ = r := by
        simp [y₀, norm_smul, Real.norm_of_nonneg hr_pos.le, hν_norm]
      linarith
    have hx_ne : x ≠ z := by
      intro hxz
      rw [hxz, mem_ball, dist_eq_norm, show z - y₀ = -(r • ν) by simp [y₀], norm_neg, norm_smul,
        Real.norm_of_nonneg hr_pos.le, hν_norm, mul_one] at hx
      exact lt_irrefl r hx
    have hxz_pos : 0 < ‖x - z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hx_ne))
    have hball_sq : ‖x - z‖ ^ 2 < 2 * r * ⟪ν, x - z⟫_ℝ := by
      rw [mem_ball, dist_eq_norm] at hx
      have hsq : ‖x - y₀‖ ^ 2 < r ^ 2 := pow_lt_pow_left₀ hx (norm_nonneg _) two_ne_zero
      have hexp : ‖x - y₀‖ ^ 2 = ‖x - z‖ ^ 2 - 2 * r * ⟪ν, x - z⟫_ℝ + r ^ 2 := by
        rw [show x - y₀ = (x - z) - r • ν by simp [y₀]; abel, norm_sub_sq_real, norm_smul,
          Real.norm_of_nonneg hr_pos.le, hν_norm, mul_one, real_inner_smul_right,
          real_inner_comm (x - z) ν]
        ring
      linarith
    have hgrad_inner : (1 / (2 * r)) * ‖x - z‖ ^ 2 < ⟪gradient φ z, x - z⟫_ℝ := by
      have h1 : (1 / (2 * r)) * ‖x - z‖ ^ 2 < ⟪ν, x - z⟫_ℝ := by
        rw [one_div, mul_comm, ← div_eq_mul_inv]
        exact (div_lt_iff₀ (by positivity : 0 < 2 * r)).mpr (by linarith)
      have h2 : ⟪gradient φ z, x - z⟫_ℝ = ‖gradient φ z‖ * ⟪ν, x - z⟫_ℝ := by
        dsimp only [ν]
        rw [real_inner_smul_left, ← mul_assoc, mul_inv_cancel₀ hgrad_pos.ne', one_mul]
      have h3 : (1 / (2 * r)) * ‖x - z‖ ^ 2 ≤
          ‖gradient φ z‖ * ((1 / (2 * r)) * ‖x - z‖ ^ 2) :=
        le_mul_of_one_le_left (by positivity) hgrad1
      have h4 : ‖gradient φ z‖ * ((1 / (2 * r)) * ‖x - z‖ ^ 2) <
          ‖gradient φ z‖ * ⟪ν, x - z⟫_ℝ :=
        mul_lt_mul_of_pos_left h1 hgrad_pos
      linarith
    have hmvt := abs_sub_add_inner_le_of_c11 hM.le hφ hhold1 (mem_ball_self hr₀) hx_ball_r₀
    rw [hφz, zero_add] at hmvt
    have hφ_pos : 0 < φ x := by
      have hM_lt : M < 1 / (2 * r) := by
        have hMr : M * (2 * r) ≤ 2 / 3 := by
          have := mul_le_mul_of_nonneg_left hr_le_M hM.le
          have h3M : M * (1 / (3 * M)) = 1 / 3 := by field_simp
          linarith
        exact (lt_div_iff₀ (by positivity : 0 < 2 * r)).mpr (by linarith)
      have hle : M * ‖x - z‖ ^ 2 < (1 / (2 * r)) * ‖x - z‖ ^ 2 :=
        mul_lt_mul_of_pos_right hM_lt hxz_pos
      linarith [(abs_le.mp hmvt).1]
    have hm : x ∈ {w ∈ ball z r₀ | 0 < φ w} := ⟨hx_ball_r₀, hφ_pos⟩
    rw [← hΩ_eq] at hm
    exact hm.1
  · rw [mem_sphere, dist_eq_norm, show z - y₀ = -(r • ν) by simp [y₀], norm_neg, norm_smul,
      Real.norm_of_nonneg hr_pos.le, hν_norm, mul_one]

/-- Every domain satisfying a uniformly $C^{1,1}$ defining-function boundary condition with
parameters `(r₀, M)` satisfies the uniform exterior ball condition with radius
`min (r₀ / 3) (1 / (3 * M))`. -/
theorem hasUniformExteriorBall_of_c11
    {d : ℕ} {r₀ M : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hbd : HasCkHolderDefiningBoundary 1 1 r₀ M Ω) :
    PaperLib.Metric.HasUniformExteriorBall Ω (min (r₀ / 3) (1 / (3 * M))) := by
  obtain ⟨_, _, _, hr₀, hM, _, hdef⟩ := hasCkHolderDefiningBoundary_iff.mp hbd
  let r : ℝ := min (r₀ / 3) (1 / (3 * M))
  have hr_pos : 0 < r := lt_min (by positivity) (by positivity)
  have hr_le_r₀ : r ≤ r₀ / 3 := min_le_left _ _
  have hr_le_M : r ≤ 1 / (3 * M) := min_le_right _ _
  refine PaperLib.Metric.hasUniformExteriorBall_iff.mpr ⟨hr_pos, fun z hz ↦ ?_⟩
  obtain ⟨φ, hφ, hφz, hgrad1, _, hhold, hΩ_eq, _⟩ := hdef z hz
  have hhold1 := hhold zero_lt_one
  have hgrad_pos : 0 < ‖gradient φ z‖ := lt_of_lt_of_le zero_lt_one hgrad1
  let ν : EuclideanSpace ℝ (Fin d) := ‖gradient φ z‖⁻¹ • gradient φ z
  have hν_norm : ‖ν‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hgrad_pos.le),
      inv_mul_cancel₀ hgrad_pos.ne']
  let y₀ : EuclideanSpace ℝ (Fin d) := z - r • ν
  refine ⟨y₀, fun x hx hxΩ ↦ ?_, ?_⟩
  · have hx_ball_r₀ : x ∈ ball z r₀ := by
      rw [mem_ball, dist_eq_norm] at hx ⊢
      have h1 : ‖x - z‖ ≤ ‖x - y₀‖ + ‖y₀ - z‖ := by
        simpa [sub_add_sub_cancel] using norm_add_le (x - y₀) (y₀ - z)
      have hyz : ‖y₀ - z‖ = r := by
        simp [y₀, norm_neg, norm_smul, Real.norm_of_nonneg hr_pos.le, hν_norm]
      linarith
    have hx_ne : x ≠ z := by
      intro hxz
      rw [hxz, mem_ball, dist_eq_norm, show z - y₀ = r • ν by simp [y₀], norm_smul,
        Real.norm_of_nonneg hr_pos.le, hν_norm, mul_one] at hx
      exact lt_irrefl r hx
    have hxz_pos : 0 < ‖x - z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hx_ne))
    have hball_sq : ‖x - z‖ ^ 2 + 2 * r * ⟪ν, x - z⟫_ℝ < 0 := by
      rw [mem_ball, dist_eq_norm] at hx
      have hsq : ‖x - y₀‖ ^ 2 < r ^ 2 := pow_lt_pow_left₀ hx (norm_nonneg _) two_ne_zero
      have hexp : ‖x - y₀‖ ^ 2 = ‖x - z‖ ^ 2 + 2 * r * ⟪ν, x - z⟫_ℝ + r ^ 2 := by
        rw [show x - y₀ = (x - z) + r • ν by simp [y₀]; abel, norm_add_sq_real, norm_smul,
          Real.norm_of_nonneg hr_pos.le, hν_norm, mul_one, real_inner_smul_right,
          real_inner_comm (x - z) ν]
        ring
      linarith
    have hgrad_inner : ⟪gradient φ z, x - z⟫_ℝ < -(1 / (2 * r)) * ‖x - z‖ ^ 2 := by
      have h1 : ⟪ν, x - z⟫_ℝ < -(1 / (2 * r)) * ‖x - z‖ ^ 2 := by
        have hdiv : ‖x - z‖ ^ 2 / (2 * r) < -⟪ν, x - z⟫_ℝ :=
          (div_lt_iff₀ (by positivity : 0 < 2 * r)).mpr (by linarith)
        have : -(1 / (2 * r)) * ‖x - z‖ ^ 2 = -(‖x - z‖ ^ 2 / (2 * r)) := by ring
        linarith
      have h2 : ⟪gradient φ z, x - z⟫_ℝ = ‖gradient φ z‖ * ⟪ν, x - z⟫_ℝ := by
        dsimp only [ν]
        rw [real_inner_smul_left, ← mul_assoc, mul_inv_cancel₀ hgrad_pos.ne', one_mul]
      have h3 : ‖gradient φ z‖ * ⟪ν, x - z⟫_ℝ <
          ‖gradient φ z‖ * (-(1 / (2 * r)) * ‖x - z‖ ^ 2) :=
        mul_lt_mul_of_pos_left h1 hgrad_pos
      have h4 : ‖gradient φ z‖ * (-(1 / (2 * r)) * ‖x - z‖ ^ 2) ≤
          -(1 / (2 * r)) * ‖x - z‖ ^ 2 := by
        have hle : (1 / (2 * r)) * ‖x - z‖ ^ 2 ≤
            ‖gradient φ z‖ * ((1 / (2 * r)) * ‖x - z‖ ^ 2) :=
          le_mul_of_one_le_left (by positivity) hgrad1
        linarith
      linarith
    have hmvt := abs_sub_add_inner_le_of_c11 hM.le hφ hhold1 (mem_ball_self hr₀) hx_ball_r₀
    rw [hφz, zero_add] at hmvt
    have hφ_neg : φ x < 0 := by
      have hM_lt : M < 1 / (2 * r) := by
        have hMr : M * (2 * r) ≤ 2 / 3 := by
          have := mul_le_mul_of_nonneg_left hr_le_M hM.le
          have h3M : M * (1 / (3 * M)) = 1 / 3 := by field_simp
          linarith
        exact (lt_div_iff₀ (by positivity : 0 < 2 * r)).mpr (by linarith)
      have hle : M * ‖x - z‖ ^ 2 < (1 / (2 * r)) * ‖x - z‖ ^ 2 :=
        mul_lt_mul_of_pos_right hM_lt hxz_pos
      linarith [(abs_le.mp hmvt).2]
    have hm : x ∈ Ω ∩ ball z r₀ := ⟨hxΩ, hx_ball_r₀⟩
    rw [hΩ_eq] at hm
    exact lt_asymm hφ_neg hm.2
  · rw [mem_sphere, dist_eq_norm, show z - y₀ = r • ν by simp [y₀], norm_smul,
      Real.norm_of_nonneg hr_pos.le, hν_norm, mul_one]

end C11SphereConditions

/-! ### 5. Positive and Negative Witnesses on the 2D Unit Disk -/

section Witnesses

/-- Positive witness: the open unit disk `ball 0 1 ⊂ ℝ²` admits a uniformly $C^{1,1}$
defining-function boundary. -/
theorem hasCkHolderDefiningBoundary_unitDisk2D :
    ∃ r₀ M : ℝ, HasCkHolderDefiningBoundary 1 1 r₀ M
      (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  obtain ⟨r₀, M, hbd⟩ := exists_hasCkHolderBoundary_ball (d := 2) (k := 1) (γ := 1) (R := 1)
    le_rfl le_rfl zero_le_one le_rfl zero_lt_one 0
  obtain ⟨M', _, hdef⟩ := hbd.exists_hasCkHolderDefiningBoundary
  exact ⟨r₀, M', hdef⟩

/-- Positive witness: on the boundary of any open unit ball `ball 0 1 ⊂ ℝ^d`, the defining
outward unit normal `definingOutwardUnitNormal (ball 0 1) x` equals `x`. -/
theorem definingOutwardUnitNormal_unitBall {d : ℕ}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ frontier (ball (0 : EuclideanSpace ℝ (Fin d)) 1)) :
    definingOutwardUnitNormal (ball (0 : EuclideanSpace ℝ (Fin d)) 1) x = x := by
  have hx_sph : ‖x‖ = 1 := by
    simpa [frontier_ball (0 : EuclideanSpace ℝ (Fin d)) one_ne_zero, mem_sphere,
      dist_zero_right] using hx
  let φ : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ 1 - ‖y‖ ^ 2
  have hφ_cd : ContDiffOn ℝ 1 φ (ball x 1) :=
    (contDiff_const.sub (contDiff_norm_sq ℝ)).contDiffOn
  have hφ_x : φ x = 0 := by simp [φ, hx_sph]
  have hgrad_x : gradient φ x = -(2 : ℝ) • x := by
    have hfd : HasFDerivAt φ (-(2 • innerSL ℝ x)) x :=
      (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_sub 1
    refine ext_inner_right ℝ fun v ↦ ?_
    rw [inner_gradient_left, hfd.fderiv]
    simp [real_inner_smul_left]
  have hgrad_ne : gradient φ x ≠ 0 := by
    rw [hgrad_x]
    refine smul_ne_zero (by norm_num) ?_
    intro hx0
    rw [hx0, norm_zero] at hx_sph
    norm_num at hx_sph
  have hΩ_eq : ball (0 : EuclideanSpace ℝ (Fin d)) 1 ∩ ball x 1 =
      {y ∈ ball x 1 | 0 < φ y} := by
    ext y
    simp only [mem_inter_iff, mem_ball, dist_zero_right, mem_ofPred_eq, φ, sub_pos]
    constructor
    · rintro ⟨hy1, hyx⟩
      exact ⟨hyx, by nlinarith [norm_nonneg y]⟩
    · rintro ⟨hyx, hy1⟩
      exact ⟨by nlinarith [norm_nonneg y], hyx⟩
  have hfr_eq : frontier (ball (0 : EuclideanSpace ℝ (Fin d)) 1) ∩ ball x 1 =
      {y ∈ ball x 1 | φ y = 0} := by
    ext y
    simp only [frontier_ball (0 : EuclideanSpace ℝ (Fin d)) one_ne_zero, mem_inter_iff,
      mem_sphere, dist_zero_right, mem_ofPred_eq, φ, sub_eq_zero]
    constructor
    · rintro ⟨hy1, hyx⟩
      exact ⟨hyx, by rw [hy1, one_pow]⟩
    · rintro ⟨hyx, hy1⟩
      have _hsq : ‖y‖ ^ 2 = 1 := hy1.symm
      exact ⟨by nlinarith [norm_nonneg y], hyx⟩
  have hin : inwardUnitNormal (ball (0 : EuclideanSpace ℝ (Fin d)) 1) x =
      ‖gradient φ x‖⁻¹ • gradient φ x :=
    inwardUnitNormal_eq_of_localDefining zero_lt_one hφ_cd hφ_x hgrad_ne hΩ_eq hfr_eq
  rw [definingOutwardUnitNormal_apply, hin, hgrad_x]
  have hnorm_grad : ‖(-(2 : ℝ)) • x‖ = 2 := by
    rw [norm_smul, norm_neg, Real.norm_of_nonneg zero_le_two, hx_sph, mul_one]
  rw [hnorm_grad]
  module

/-- Positive witness: on `ball 0 1 ⊂ ℝ²` with the radial outward field `ν x = x`, there exists
`φ ∈ C^∞(ℝ²)` nonnegative on `closedBall 0 1` satisfying `1 ≤ ⟪x, gradient φ x⟫_ℝ` on
`frontier (ball 0 1)`. -/
theorem exists_contDiff_nonneg_inner_ge_one_unitDisk2D :
    ∃ φ : EuclideanSpace ℝ (Fin 2) → ℝ,
      ContDiff ℝ ∞ φ ∧
      (∀ x ∈ closure (ball (0 : EuclideanSpace ℝ (Fin 2)) 1), 0 ≤ φ x) ∧
      (∀ x ∈ frontier (ball (0 : EuclideanSpace ℝ (Fin 2)) 1), 1 ≤ ⟪x, gradient φ x⟫_ℝ) := by
  obtain ⟨r₀, M, hbd⟩ := hasCkHolderDefiningBoundary_unitDisk2D
  refine exists_contDiff_nonneg_inner_ge_one isBounded_ball hbd continuous_id.continuousOn
    fun x hx ↦ ?_
  rw [definingOutwardUnitNormal_unitBall hx, real_inner_self_eq_norm_sq]
  have hx_sph : ‖x‖ = 1 := by
    simpa [frontier_ball (0 : EuclideanSpace ℝ (Fin 2)) one_ne_zero, mem_sphere,
      dist_zero_right] using hx
  rw [hx_sph, one_pow]
  exact zero_lt_one

/-- Negative sharpness witness: on `ball 0 1 ⊂ ℝ²`, the tangential continuous vector field
`ν(x) = (-x 1, x 0)` satisfies `⟪definingOutwardUnitNormal (ball 0 1) x, ν x⟫_ℝ = 0` everywhere on
`frontier (ball 0 1)`, and no $C^1$ function `φ : ℝ² → ℝ` can satisfy `1 ≤ ⟪ν x, gradient φ x⟫_ℝ`
everywhere on `frontier (ball 0 1)`. -/
theorem not_exists_contDiff_inner_ge_one_unitDisk2D_tangent :
    let ν : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ WithLp.toLp 2 ![-x 1, x 0]
    (∀ x ∈ frontier (ball (0 : EuclideanSpace ℝ (Fin 2)) 1),
      ⟪definingOutwardUnitNormal (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) x, ν x⟫_ℝ = 0) ∧
    ¬ ∃ φ : EuclideanSpace ℝ (Fin 2) → ℝ,
      ContDiff ℝ 1 φ ∧
      ∀ x ∈ frontier (ball (0 : EuclideanSpace ℝ (Fin 2)) 1), 1 ≤ ⟪ν x, gradient φ x⟫_ℝ := by
  intro ν
  refine ⟨fun x hx ↦ ?_, ?_⟩
  · rw [definingOutwardUnitNormal_unitBall hx, PiLp.inner_apply, Fin.sum_univ_two]
    simp [ν]
    ring
  · rintro ⟨φ, hφ, hge⟩
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ Real.cos t • e₀ + Real.sin t • e₁
    have hγ_coord : ∀ t : ℝ, γ t 0 = Real.cos t ∧ γ t 1 = Real.sin t := fun t ↦ by
      simp [γ, e₀, e₁]
    have hγ_fr : ∀ t : ℝ, γ t ∈ frontier (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) := fun t ↦ by
      rw [frontier_ball (0 : EuclideanSpace ℝ (Fin 2)) one_ne_zero, mem_sphere, dist_zero_right,
        ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
        (hγ_coord t).1, (hγ_coord t).2, one_pow]
      exact Real.cos_sq_add_sin_sq t
    have hν_γ : ∀ t : ℝ, ν (γ t) = (-Real.sin t) • e₀ + Real.cos t • e₁ := fun t ↦ by
      ext i
      fin_cases i <;> simp [ν, e₀, e₁, (hγ_coord t).1, (hγ_coord t).2]
    have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (ν (γ t)) t := fun t ↦ by
      rw [hν_γ t]
      exact ((Real.hasDerivAt_cos t).smul_const e₀).add ((Real.hasDerivAt_sin t).smul_const e₁)
    let g : ℝ → ℝ := fun t ↦ φ (γ t)
    have hg_deriv : ∀ t : ℝ, HasDerivAt g ⟪ν (γ t), gradient φ (γ t)⟫_ℝ t := fun t ↦ by
      have hfd : HasFDerivAt φ (fderiv ℝ φ (γ t)) (γ t) :=
        ((hφ.differentiable one_ne_zero) (γ t)).hasFDerivAt
      refine (hfd.comp_hasDerivAt t (hγ_deriv t)).congr_deriv ?_
      rw [← InnerProductSpace.toDual_symm_apply (𝕜 := ℝ), real_inner_comm]
      rfl
    have hg_cont : ContinuousOn g (Icc 0 (2 * Real.pi)) :=
      fun t _ ↦ (hg_deriv t).continuousAt.continuousWithinAt
    have hg_eq : g 0 = g (2 * Real.pi) := by
      have hγ_eq : γ 0 = γ (2 * Real.pi) := by
        simp [γ, Real.cos_two_pi, Real.sin_two_pi]
      simp [g, hγ_eq]
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_zero Real.two_pi_pos hg_cont hg_eq
      fun t _ ↦ hg_deriv t
    linarith [hge (γ c) (hγ_fr c)]

end Witnesses

end TauCeti.PDE

end
