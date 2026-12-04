/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Convex.DirectionalDerivative
public import PaperLib.Optimization.FirstOrder.SemismoothCalculus

/-!
# Hadamard Directional Differentiability, Continuity, and Chain Rules

Theory of Hadamard directional differentiability on real normed vector spaces:

1. **Definition, uniqueness, and directional structure**: `Optimization.HasHadamardDirDerivAt`,
   `Optimization.hasHadamardDirDerivAt_def`, `Optimization.hasHadamardDirDerivAt_iff`, uniqueness,
   implication to `Optimization.HasRightDirDerivAt`, vanishing at `0`, nonnegative homogeneity,
   local congruence, and automatic continuity of the directional derivative `D` with no Lipschitz
   assumption on `f` (`Optimization.HasHadamardDirDerivAt.continuous`).
2. **Algebraic closure and chain rules**: closure under addition, negation, subtraction, constant
   scalar multiplication, and scalar-function vector multiplication; Fréchet-to-Hadamard
   implication (`HasFDerivAt.hasHadamardDirDerivAt`), the general Hadamard chain rule
   (`Optimization.HasHadamardDirDerivAt.comp`), and mixed Fréchet/Hadamard composition corollaries
   (`Optimization.HasHadamardDirDerivAt.comp_hasFDerivAt`,
   `HasFDerivAt.comp_hasHadamardDirDerivAt`).
3. **Locally Lipschitz and convex equivalences**: equivalence with `Optimization.HasRightDirDerivAt`
   for locally Lipschitz maps
   (`Optimization.HasRightDirDerivAt.hasHadamardDirDerivAt_of_lipschitzOnWith`,
   `Optimization.hasHadamardDirDerivAt_iff_hasRightDirDerivAt_of_isLocallyLipschitzAt`), and
   Hadamard directional differentiability of continuous convex functions with derivative
   `TauCeti.rightDirDeriv` (`Optimization.hasHadamardDirDerivAt_of_convexOn_continuousAt`).
4. **Non-vacuity and separation witnesses**: positive witness `norm` at `0`
   (`Optimization.hasHadamardDirDerivAt_norm_zero`, `Optimization.not_differentiableAt_norm_zero`,
   `Optimization.exists_hasHadamardDirDerivAt_not_differentiableAt`) separating Hadamard from
   Fréchet differentiability on every nontrivial normed space, and the parabolic-branch witness on
   `EuclideanSpace ℝ (Fin 2)` (`Optimization.exists_hasRightDirDerivAt_not_hasHadamardDirDerivAt`)
   separating right directional differentiability from Hadamard directional differentiability.

## Main declarations

- `Optimization.HasHadamardDirDerivAt`, `Optimization.hasHadamardDirDerivAt_def`,
  `Optimization.hasHadamardDirDerivAt_iff`, `Optimization.HasHadamardDirDerivAt.unique`,
  `Optimization.HasHadamardDirDerivAt.hasRightDirDerivAt`,
  `Optimization.HasHadamardDirDerivAt.map_zero`,
  `Optimization.HasHadamardDirDerivAt.map_smul_nonneg`,
  `Optimization.HasHadamardDirDerivAt.congr_of_eventuallyEq`,
  `Optimization.HasHadamardDirDerivAt.continuous`.
- `Optimization.hasHadamardDirDerivAt_const`, `Optimization.HasHadamardDirDerivAt.add`,
  `Optimization.HasHadamardDirDerivAt.neg`, `Optimization.HasHadamardDirDerivAt.sub`,
  `Optimization.HasHadamardDirDerivAt.const_smul`,
  `Optimization.HasHadamardDirDerivAt.smul_const`.
- `HasFDerivAt.hasHadamardDirDerivAt`, `Optimization.HasHadamardDirDerivAt.comp`,
  `Optimization.HasHadamardDirDerivAt.comp_hasFDerivAt`,
  `HasFDerivAt.comp_hasHadamardDirDerivAt`.
- `Optimization.HasRightDirDerivAt.hasHadamardDirDerivAt_of_lipschitzOnWith`,
  `Optimization.hasHadamardDirDerivAt_iff_hasRightDirDerivAt_of_isLocallyLipschitzAt`,
  `Optimization.hasHadamardDirDerivAt_of_convexOn_continuousAt`.
- `Optimization.hasHadamardDirDerivAt_norm_zero`, `Optimization.not_differentiableAt_norm_zero`,
  `Optimization.exists_hasHadamardDirDerivAt_not_differentiableAt`,
  `Optimization.exists_hasRightDirDerivAt_not_hasHadamardDirDerivAt`.
-/

public section

open Filter Set
open scoped Topology NNReal

namespace Optimization

/-! ### Section 1: Definition, Automatic Continuity, and Algebraic Closure -/

section HadamardCore

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Hadamard directional differentiability of `f : E → F` at `x : E` with directional derivative
`D : E → F`: for every direction `d : E`, the joint difference quotient
`(t, d') ↦ t⁻¹ • (f (x + t • d') - f x)` converges to `D d` along `𝓝[>] (0 : ℝ) ×ˢ 𝓝 d`. -/
@[expose]
def HasHadamardDirDerivAt (f : E → F) (D : E → F) (x : E) : Prop :=
  ∀ d : E, Tendsto (fun p : ℝ × E ↦ p.1⁻¹ • (f (x + p.1 • p.2) - f x))
    (𝓝[>] (0 : ℝ) ×ˢ 𝓝 d) (𝓝 (D d))

/-- Definitional unfolding of `Optimization.HasHadamardDirDerivAt`. -/
theorem hasHadamardDirDerivAt_def (f : E → F) (D : E → F) (x : E) :
    HasHadamardDirDerivAt f D x =
      ∀ d : E, Tendsto (fun p : ℝ × E ↦ p.1⁻¹ • (f (x + p.1 • p.2) - f x))
        (𝓝[>] (0 : ℝ) ×ˢ 𝓝 d) (𝓝 (D d)) := rfl

/-- Characterization of `Optimization.HasHadamardDirDerivAt` as a joint directional limit. -/
theorem hasHadamardDirDerivAt_iff {f : E → F} {D : E → F} {x : E} :
    HasHadamardDirDerivAt f D x ↔
      ∀ d : E, Tendsto (fun p : ℝ × E ↦ p.1⁻¹ • (f (x + p.1 • p.2) - f x))
        (𝓝[>] (0 : ℝ) ×ˢ 𝓝 d) (𝓝 (D d)) := Iff.rfl

/-- Uniqueness of the Hadamard directional derivative at a point `x`. -/
theorem HasHadamardDirDerivAt.unique {f : E → F} {D₁ D₂ : E → F} {x : E}
    (h₁ : HasHadamardDirDerivAt f D₁ x) (h₂ : HasHadamardDirDerivAt f D₂ x) : D₁ = D₂ :=
  funext fun d ↦ tendsto_nhds_unique (h₁ d) (h₂ d)

/-- Hadamard directional differentiability implies right directional differentiability with the same
directional derivative map. -/
theorem HasHadamardDirDerivAt.hasRightDirDerivAt {f : E → F} {D : E → F} {x : E}
    (h : HasHadamardDirDerivAt f D x) : HasRightDirDerivAt f D x := by
  rw [hasRightDirDerivAt_iff]
  intro d
  exact (h d).comp (tendsto_id.prodMk tendsto_const_nhds)

/-- Every Hadamard directional derivative vanishes in the zero direction. -/
theorem HasHadamardDirDerivAt.map_zero {f : E → F} {D : E → F} {x : E}
    (h : HasHadamardDirDerivAt f D x) : D 0 = 0 :=
  h.hasRightDirDerivAt.map_zero

/-- Nonnegative homogeneity of a Hadamard directional derivative: `D (c • d) = c • D d` for
`0 ≤ c`. -/
theorem HasHadamardDirDerivAt.map_smul_nonneg {f : E → F} {D : E → F} {x : E}
    (h : HasHadamardDirDerivAt f D x) {c : ℝ} (hc : 0 ≤ c) (d : E) : D (c • d) = c • D d :=
  h.hasRightDirDerivAt.map_smul_nonneg hc d

private lemma tendsto_add_smul_nhds {x d : E} :
    Tendsto (fun p : ℝ × E ↦ x + p.1 • p.2) (𝓝[>] (0 : ℝ) ×ˢ 𝓝 d) (𝓝 x) := by
  have hcont : Continuous (fun p : ℝ × E ↦ x + p.1 • p.2) :=
    continuous_const.add (continuous_fst.smul continuous_snd)
  have h0 : Tendsto (fun p : ℝ × E ↦ x + p.1 • p.2) (𝓝 ((0 : ℝ), d)) (𝓝 x) := by
    simpa using hcont.tendsto ((0 : ℝ), d)
  exact h0.mono_left (by rw [nhds_prod_eq]; exact prod_mono_left _ nhdsWithin_le_nhds)

/-- Local congruence: if `f₁ =ᶠ[𝓝 x] f`, then `HasHadamardDirDerivAt f D x` transfers to `f₁`. -/
theorem HasHadamardDirDerivAt.congr_of_eventuallyEq {f f₁ : E → F} {D : E → F} {x : E}
    (h : HasHadamardDirDerivAt f D x) (h₁ : f₁ =ᶠ[𝓝 x] f) :
    HasHadamardDirDerivAt f₁ D x := by
  intro d
  have hx : f₁ x = f x := h₁.self_of_nhds
  refine (h d).congr' ?_
  filter_upwards [tendsto_add_smul_nhds.eventually h₁] with p hp
  simp only [hp, hx]

/-- **Automatic directional continuity.** If `f : E → F` is Hadamard directionally differentiable
at `x` with derivative `D`, then `D : E → F` is continuous everywhere, with no Lipschitz assumption
on `f`. -/
theorem HasHadamardDirDerivAt.continuous {f : E → F} {D : E → F} {x : E}
    (h : HasHadamardDirDerivAt f D x) : Continuous D := by
  rw [continuous_iff_continuousAt]
  intro d₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have hmem : ∀ᶠ p : ℝ × E in 𝓝[>] (0 : ℝ) ×ˢ 𝓝 d₀,
      p.1⁻¹ • (f (x + p.1 • p.2) - f x) ∈ Metric.closedBall (D d₀) (ε / 2) :=
    (h d₀).eventually (Metric.closedBall_mem_nhds (D d₀) (half_pos hε))
  obtain ⟨A, hA, B, hB, hAB⟩ := Filter.mem_prod_iff.1 hmem
  filter_upwards [hB] with d hdB
  have hlim : Tendsto (fun t : ℝ ↦ t⁻¹ • (f (x + t • d) - f x)) (𝓝[>] (0 : ℝ)) (𝓝 (D d)) :=
    (hasRightDirDerivAt_iff.1 h.hasRightDirDerivAt) d
  have hev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      t⁻¹ • (f (x + t • d) - f x) ∈ Metric.closedBall (D d₀) (ε / 2) :=
    Filter.mem_of_superset hA fun t ht ↦ hAB (mk_mem_prod ht hdB)
  have hcl : D d ∈ Metric.closedBall (D d₀) (ε / 2) :=
    Metric.isClosed_closedBall.mem_of_tendsto hlim hev
  exact (Metric.mem_closedBall.1 hcl).trans_lt (half_lt_self hε)

/-- Constant maps have zero Hadamard directional derivative everywhere. -/
theorem hasHadamardDirDerivAt_const (c : F) (x : E) :
    HasHadamardDirDerivAt (fun _ : E ↦ c) (fun _ : E ↦ (0 : F)) x := by
  intro d
  simp

/-- Closure of `HasHadamardDirDerivAt` under pointwise addition. -/
theorem HasHadamardDirDerivAt.add {f g : E → F} {Df Dg : E → F} {x : E}
    (hf : HasHadamardDirDerivAt f Df x) (hg : HasHadamardDirDerivAt g Dg x) :
    HasHadamardDirDerivAt (fun y ↦ f y + g y) (fun d ↦ Df d + Dg d) x := by
  intro d
  refine ((hf d).add (hg d)).congr' (Eventually.of_forall fun p ↦ ?_)
  dsimp only
  rw [add_sub_add_comm, smul_add]

/-- Closure of `HasHadamardDirDerivAt` under pointwise negation. -/
theorem HasHadamardDirDerivAt.neg {f : E → F} {D : E → F} {x : E}
    (h : HasHadamardDirDerivAt f D x) :
    HasHadamardDirDerivAt (fun y ↦ -f y) (fun d ↦ -D d) x := by
  intro d
  refine (h d).neg.congr' (Eventually.of_forall fun p ↦ ?_)
  dsimp only
  rw [← smul_neg, show -(f (x + p.1 • p.2) - f x) = -f (x + p.1 • p.2) - -f x by abel]

/-- Closure of `HasHadamardDirDerivAt` under pointwise subtraction. -/
theorem HasHadamardDirDerivAt.sub {f g : E → F} {Df Dg : E → F} {x : E}
    (hf : HasHadamardDirDerivAt f Df x) (hg : HasHadamardDirDerivAt g Dg x) :
    HasHadamardDirDerivAt (fun y ↦ f y - g y) (fun d ↦ Df d - Dg d) x := by
  intro d
  refine ((hf d).sub (hg d)).congr' (Eventually.of_forall fun p ↦ ?_)
  dsimp only
  rw [sub_sub_sub_comm, ← smul_sub]

/-- Closure of `HasHadamardDirDerivAt` under multiplication by a constant scalar `c : ℝ`. -/
theorem HasHadamardDirDerivAt.const_smul {f : E → F} {D : E → F} {x : E}
    (h : HasHadamardDirDerivAt f D x) (c : ℝ) :
    HasHadamardDirDerivAt (fun y ↦ c • f y) (fun d ↦ c • D d) x := by
  intro d
  refine ((h d).const_smul c).congr' (Eventually.of_forall fun p ↦ ?_)
  dsimp only
  rw [← smul_sub, smul_comm]

/-- Closure of `HasHadamardDirDerivAt` under scalar multiplication of a scalar Hadamard
differentiable map `c : E → ℝ` by a constant vector `v : F`. -/
theorem HasHadamardDirDerivAt.smul_const {c : E → ℝ} {D : E → ℝ} {x : E}
    (h : HasHadamardDirDerivAt c D x) (v : F) :
    HasHadamardDirDerivAt (fun y ↦ c y • v) (fun d ↦ D d • v) x := by
  intro d
  refine ((h d).smul_const v).congr' (Eventually.of_forall fun p ↦ ?_)
  dsimp only
  rw [← sub_smul, smul_assoc]

end HadamardCore

end Optimization

section FrechetToHadamard

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Fréchet differentiability with derivative `L` implies Hadamard directional differentiability
with the same derivative `L`. -/
theorem HasFDerivAt.hasHadamardDirDerivAt {f : E → F} {L : E →L[ℝ] F} {x : E}
    (h : HasFDerivAt f L x) : Optimization.HasHadamardDirDerivAt f L x := by
  intro d
  have hrem : Tendsto (fun p : ℝ × E ↦ p.1⁻¹ • (f (x + p.1 • p.2) - f x - L (p.1 • p.2)))
      (𝓝[>] (0 : ℝ) ×ˢ 𝓝 d) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    let δ : ℝ := ε / (2 * (‖d‖ + 1))
    have hδ : 0 < δ := div_pos hε (by positivity)
    have hbound :=
      (Optimization.tendsto_add_smul_nhds (x := x) (d := d)).eventually (h.isLittleO.bound hδ)
    have hpos : ∀ᶠ p : ℝ × E in 𝓝[>] (0 : ℝ) ×ˢ 𝓝 d, 0 < p.1 :=
      tendsto_fst.eventually (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))
    have hball : ∀ᶠ p : ℝ × E in 𝓝[>] (0 : ℝ) ×ˢ 𝓝 d, p.2 ∈ Metric.ball d 1 :=
      tendsto_snd.eventually (Metric.ball_mem_nhds d zero_lt_one)
    filter_upwards [hbound, hpos, hball] with p hp htp hdp
    have hp2 : ‖p.2‖ ≤ ‖d‖ + 1 := by
      have hsub : ‖p.2 - d‖ < 1 := by simpa [dist_eq_norm] using Metric.mem_ball.1 hdp
      calc ‖p.2‖ = ‖(p.2 - d) + d‖ := by abel_nf
        _ ≤ ‖p.2 - d‖ + ‖d‖ := norm_add_le _ _
        _ ≤ 1 + ‖d‖ := add_le_add hsub.le le_rfl
        _ = ‖d‖ + 1 := add_comm _ _
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg htp.le] at hp
    have hpnorm : ‖p.1⁻¹ • (f (x + p.1 • p.2) - f x - L (p.1 • p.2))‖ ≤
        p.1⁻¹ * (δ * (p.1 * ‖p.2‖)) := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 htp.le)]
      exact mul_le_mul_of_nonneg_left hp (inv_nonneg.2 htp.le)
    have hmul : p.1⁻¹ * (δ * (p.1 * ‖p.2‖)) = δ * ‖p.2‖ := by field_simp [htp.ne']
    rw [hmul] at hpnorm
    have hhalf : δ * ‖p.2‖ ≤ ε / 2 := by
      calc δ * ‖p.2‖ ≤ δ * (‖d‖ + 1) := mul_le_mul_of_nonneg_left hp2 hδ.le
        _ = ε / 2 := by dsimp [δ]; field_simp
    rw [dist_zero_right]
    exact hpnorm.trans_lt (hhalf.trans_lt (half_lt_self hε))
  have hlin : Tendsto (fun p : ℝ × E ↦ L p.2) (𝓝[>] (0 : ℝ) ×ˢ 𝓝 d) (𝓝 (L d)) :=
    L.continuous.continuousAt.tendsto.comp tendsto_snd
  have hsum := hrem.add hlin
  rw [zero_add] at hsum
  refine hsum.congr' ?_
  filter_upwards [prod_mem_prod (self_mem_nhdsWithin (s := Ioi (0 : ℝ))) univ_mem] with p hp
  have htp : 0 < p.1 := hp.1
  rw [L.map_smul, smul_sub, smul_smul, inv_mul_cancel₀ htp.ne', one_smul, sub_add_cancel]

end FrechetToHadamard

namespace Optimization

/-! ### Section 2: Hadamard Chain Rules -/

section ChainRule

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- **Hadamard chain rule.** Hadamard directional differentiability is closed under composition:
if `f : E → F` is Hadamard directionally differentiable at `x` with derivative `D_f` and
`c : F → G` is Hadamard directionally differentiable at `f x` with derivative `D_c`, then
`c ∘ f` is Hadamard directionally differentiable at `x` with derivative `D_c ∘ D_f`. -/
theorem HasHadamardDirDerivAt.comp {f : E → F} {c : F → G} {D_c : F → G} {D_f : E → F} {x : E}
    (hc : HasHadamardDirDerivAt c D_c (f x)) (hf : HasHadamardDirDerivAt f D_f x) :
    HasHadamardDirDerivAt (c ∘ f) (D_c ∘ D_f) x := by
  intro d
  have hq : Tendsto (fun p : ℝ × E ↦ (p.1, p.1⁻¹ • (f (x + p.1 • p.2) - f x)))
      (𝓝[>] (0 : ℝ) ×ˢ 𝓝 d) (𝓝[>] (0 : ℝ) ×ˢ 𝓝 (D_f d)) :=
    tendsto_fst.prodMk (hf d)
  refine ((hc (D_f d)).comp hq).congr' ?_
  filter_upwards [prod_mem_prod (self_mem_nhdsWithin (s := Ioi (0 : ℝ))) univ_mem] with p hp
  have ht : 0 < p.1 := hp.1
  dsimp only [Function.comp_apply]
  rw [smul_inv_smul₀ ht.ne', add_sub_cancel]

/-- Composition of a Hadamard directionally differentiable outer map `c : F → G` with a Fréchet
differentiable inner map `f : E → F`. -/
theorem HasHadamardDirDerivAt.comp_hasFDerivAt {f : E → F} {f' : E →L[ℝ] F} {c : F → G}
    {D_c : F → G} {x : E} (hc : HasHadamardDirDerivAt c D_c (f x)) (hf : HasFDerivAt f f' x) :
    HasHadamardDirDerivAt (c ∘ f) (D_c ∘ f') x :=
  hc.comp hf.hasHadamardDirDerivAt

end ChainRule

end Optimization

section FrechetCompHadamard

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Composition of a Fréchet differentiable outer map `c : F → G` with a Hadamard directionally
differentiable inner map `f : E → F`. -/
theorem HasFDerivAt.comp_hasHadamardDirDerivAt {f : E → F} {c : F → G} {c' : F →L[ℝ] G}
    {D_f : E → F} {x : E} (hc : HasFDerivAt c c' (f x))
    (hf : Optimization.HasHadamardDirDerivAt f D_f x) :
    Optimization.HasHadamardDirDerivAt (c ∘ f) (c' ∘ D_f) x :=
  hc.hasHadamardDirDerivAt.comp hf

end FrechetCompHadamard

namespace Optimization

/-! ### Section 3: Locally Lipschitz Equivalence and Convex Differentiability -/

section LipschitzEquiv

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- On arbitrary real normed spaces `E` and `F`, if `f : E → F` is Lipschitz on a neighborhood
`U` of `x` and right directionally differentiable at `x` with derivative `D`, then `f` is Hadamard
directionally differentiable at `x` with the same derivative `D`. -/
theorem HasRightDirDerivAt.hasHadamardDirDerivAt_of_lipschitzOnWith {f : E → F} {D : E → F}
    {K : ℝ≥0} {U : Set E} {x : E} (hD : HasRightDirDerivAt f D x) (hU : U ∈ 𝓝 x)
    (hf : LipschitzOnWith K f U) : HasHadamardDirDerivAt f D x := by
  intro d
  rw [Metric.tendsto_nhds]
  intro ε hε
  have ht_line : Tendsto (fun t : ℝ ↦ x + t • d) (𝓝[>] (0 : ℝ)) (𝓝 x) := by
    have hcont : Continuous (fun t : ℝ ↦ x + t • d) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have h0 : Tendsto (fun t : ℝ ↦ x + t • d) (𝓝 (0 : ℝ)) (𝓝 x) := by
      simpa using hcont.tendsto (0 : ℝ)
    exact h0.mono_left nhdsWithin_le_nhds
  have hU1 : ∀ᶠ p : ℝ × E in 𝓝[>] (0 : ℝ) ×ˢ 𝓝 d, x + p.1 • p.2 ∈ U :=
    tendsto_add_smul_nhds.eventually hU
  have hU2 : ∀ᶠ p : ℝ × E in 𝓝[>] (0 : ℝ) ×ˢ 𝓝 d, x + p.1 • d ∈ U :=
    (ht_line.comp tendsto_fst).eventually hU
  have hpos : ∀ᶠ p : ℝ × E in 𝓝[>] (0 : ℝ) ×ˢ 𝓝 d, 0 < p.1 :=
    tendsto_fst.eventually (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))
  let r : ℝ := ε / (2 * ((K : ℝ) + 1))
  have hr : 0 < r := div_pos hε (by positivity)
  have hd_ball : ∀ᶠ p : ℝ × E in 𝓝[>] (0 : ℝ) ×ˢ 𝓝 d, p.2 ∈ Metric.ball d r :=
    tendsto_snd.eventually (Metric.ball_mem_nhds d hr)
  have hright : ∀ᶠ p : ℝ × E in 𝓝[>] (0 : ℝ) ×ˢ 𝓝 d,
      dist (p.1⁻¹ • (f (x + p.1 • d) - f x)) (D d) < ε / 2 :=
    ((hasRightDirDerivAt_iff.1 hD d).comp tendsto_fst).eventually
      (Metric.ball_mem_nhds (D d) (half_pos hε))
  filter_upwards [hU1, hU2, hpos, hd_ball, hright] with p hpU1 hpU2 htp hdp hpr
  have hlip : dist (f (x + p.1 • p.2)) (f (x + p.1 • d)) ≤
      (K : ℝ) * dist (x + p.1 • p.2) (x + p.1 • d) :=
    (lipschitzOnWith_iff_dist_le_mul.1 hf) _ hpU1 _ hpU2
  have hdist : dist (x + p.1 • p.2) (x + p.1 • d) = p.1 * dist p.2 d := by
    rw [dist_eq_norm, add_sub_add_left_eq_sub, ← smul_sub, norm_smul,
      Real.norm_of_nonneg htp.le, dist_eq_norm]
  rw [hdist] at hlip
  have hterm1 : dist (p.1⁻¹ • (f (x + p.1 • p.2) - f x)) (p.1⁻¹ • (f (x + p.1 • d) - f x)) <
      ε / 2 := by
    rw [dist_eq_norm, ← smul_sub, sub_sub_sub_cancel_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.2 htp.le), ← dist_eq_norm]
    calc p.1⁻¹ * dist (f (x + p.1 • p.2)) (f (x + p.1 • d))
        ≤ p.1⁻¹ * ((K : ℝ) * (p.1 * dist p.2 d)) :=
          mul_le_mul_of_nonneg_left hlip (inv_nonneg.2 htp.le)
      _ = (K : ℝ) * dist p.2 d := by field_simp [htp.ne']
      _ ≤ ((K : ℝ) + 1) * dist p.2 d :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) dist_nonneg
      _ < ((K : ℝ) + 1) * r :=
          mul_lt_mul_of_pos_left (Metric.mem_ball.1 hdp) (by positivity)
      _ = ε / 2 := by dsimp [r]; field_simp
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add hterm1 hpr).trans_eq (add_halves ε))

end LipschitzEquiv

section ScalarLipschitzConvex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- For a scalar function `f : E → ℝ` that is locally Lipschitz at `x`, Hadamard directional
differentiability at `x` is equivalent to right directional differentiability at `x`. -/
theorem hasHadamardDirDerivAt_iff_hasRightDirDerivAt_of_isLocallyLipschitzAt
    {f : E → ℝ} {D : E → ℝ} {x : E} (hf : VariationalAnalysis.IsLocallyLipschitzAt f x) :
    HasHadamardDirDerivAt f D x ↔ HasRightDirDerivAt f D x := by
  refine ⟨HasHadamardDirDerivAt.hasRightDirDerivAt, fun hD ↦ ?_⟩
  obtain ⟨K, hK⟩ := VariationalAnalysis.isLocallyLipschitzAt_iff.1 hf
  have hcoe : VariationalAnalysis.IsLocallyLipschitzWithAt ((Real.toNNReal K : ℝ≥0) : ℝ) f x := by
    rwa [Real.coe_toNNReal K hK.nonneg]
  obtain ⟨U, hU, hlip⟩ :=
    VariationalAnalysis.isLocallyLipschitzWithAt_coe_iff_exists_lipschitzOnWith.1 hcoe
  exact hD.hasHadamardDirDerivAt_of_lipschitzOnWith hU hlip

/-- Every convex function `g : E → ℝ` continuous at `x : E` is Hadamard directionally
differentiable at `x` with directional derivative `TauCeti.rightDirDeriv g x`. -/
theorem hasHadamardDirDerivAt_of_convexOn_continuousAt {g : E → ℝ} {x : E}
    (hg : ConvexOn ℝ Set.univ g) (hcont : ContinuousAt g x) :
    HasHadamardDirDerivAt g (TauCeti.rightDirDeriv g x) x := by
  have hlip : VariationalAnalysis.IsLocallyLipschitzAt g x :=
    VariationalAnalysis.isLocallyLipschitzAt_of_convexOn_of_continuousAt hg hcont
  rw [hasHadamardDirDerivAt_iff_hasRightDirDerivAt_of_isLocallyLipschitzAt hlip,
    hasRightDirDerivAt_iff]
  intro v
  have htend := TauCeti.tendsto_rightDirDerivOn hg (mem_univ x) (u := v)
    ⟨1, zero_lt_one, mem_univ _, mem_univ _⟩
  rw [TauCeti.rightDirDerivOn_univ] at htend
  refine htend.congr (fun t ↦ ?_)
  rw [smul_eq_mul, inv_mul_eq_div]

end ScalarLipschitzConvex

/-! ### Section 4: Non-Vacuity and Separation Witnesses -/

section Witnesses

/-- Positive witness: on any real normed space `E`, `norm : E → ℝ` is Hadamard directionally
differentiable at `0` with directional derivative `norm`. -/
theorem hasHadamardDirDerivAt_norm_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    HasHadamardDirDerivAt (norm : E → ℝ) (norm : E → ℝ) 0 := by
  intro d
  have hcont : Tendsto (fun p : ℝ × E ↦ ‖p.2‖) (𝓝[>] (0 : ℝ) ×ˢ 𝓝 d) (𝓝 ‖d‖) :=
    continuous_norm.continuousAt.tendsto.comp tendsto_snd
  refine hcont.congr' ?_
  filter_upwards [prod_mem_prod (self_mem_nhdsWithin (s := Ioi (0 : ℝ))) univ_mem] with p hp
  have ht : 0 < p.1 := hp.1
  rw [zero_add, norm_zero, sub_zero, smul_eq_mul, norm_smul, Real.norm_of_nonneg ht.le,
    inv_mul_cancel_left₀ ht.ne']

/-- On any nontrivial real normed space `E`, `norm : E → ℝ` is not Fréchet differentiable at `0`
(while being Hadamard directionally differentiable there). -/
theorem not_differentiableAt_norm_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] : ¬ DifferentiableAt ℝ (norm : E → ℝ) 0 := by
  rintro ⟨L, hL⟩
  have hEq : (L : E → ℝ) = norm := hL.hasHadamardDirDerivAt.unique hasHadamardDirDerivAt_norm_zero
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have h1 : L v = ‖v‖ := congrFun hEq v
  have h2 : L (-v) = ‖-v‖ := congrFun hEq (-v)
  rw [L.map_neg, norm_neg, h1] at h2
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.2 hv
  linarith

/-- Nontrivial separation between Hadamard directional differentiability and Fréchet
differentiability on every nontrivial real normed space `E`. -/
theorem exists_hasHadamardDirDerivAt_not_differentiableAt (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E] :
    ∃ (f D : E → ℝ) (x : E),
      HasHadamardDirDerivAt f D x ∧ (∃ v : E, D v ≠ 0 ∧ D (-v) ≠ -D v) ∧
        ¬ DifferentiableAt ℝ f x := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.2 hv
  exact ⟨norm, norm, 0, hasHadamardDirDerivAt_norm_zero,
    ⟨v, hv_pos.ne', by rw [norm_neg]; linarith⟩, not_differentiableAt_norm_zero⟩

/-- **Negative separation witness.** On `EuclideanSpace ℝ (Fin 2)`, the parabolic-branch indicator
`fun x ↦ if x 1 = (x 0) ^ 2 ∧ 0 < x 0 then x 0 else 0` is right directionally differentiable at
`0` with derivative `0` yet fails to be Hadamard directionally differentiable at `0`. -/
theorem exists_hasRightDirDerivAt_not_hasHadamardDirDerivAt :
    ∃ f : EuclideanSpace ℝ (Fin 2) → ℝ,
      HasRightDirDerivAt f 0 0 ∧ ¬ ∃ D, HasHadamardDirDerivAt f D 0 := by
  let f : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun x ↦ if x 1 = (x 0) ^ 2 ∧ 0 < x 0 then x 0 else 0
  have hf0 : f 0 = 0 := by simp [f]
  have hright : HasRightDirDerivAt f 0 0 := by
    rw [hasRightDirDerivAt_iff]
    intro v
    let r : ℝ := if 0 < v 0 ∧ 0 < v 1 then v 1 / (v 0) ^ 2 else 1
    have hr : 0 < r := by
      dsimp [r]
      split_ifs with h
      · exact div_pos h.2 (sq_pos_of_pos h.1)
      · exact zero_lt_one
    have hev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t⁻¹ • (f (0 + t • v) - f 0) = (0 : ℝ) := by
      filter_upwards [Ioo_mem_nhdsGT hr] with t ht
      have ht0 : 0 < t := ht.1
      have hcond : ¬ ((0 + t • v) 1 = ((0 + t • v) 0) ^ 2 ∧ 0 < (0 + t • v) 0) := by
        rintro ⟨heq, hpos⟩
        simp only [zero_add, PiLp.smul_apply, smul_eq_mul] at heq hpos
        have hv0 : 0 < v 0 := pos_of_mul_pos_right hpos ht0.le
        have hv1 : 0 < v 1 := by
          have hmul : t * v 1 = t * (t * (v 0) ^ 2) := by rw [heq]; ring
          have hv1_eq : v 1 = t * (v 0) ^ 2 := mul_left_cancel₀ ht0.ne' hmul
          rw [hv1_eq]
          exact mul_pos ht0 (sq_pos_of_pos hv0)
        have hr_eq : r = v 1 / (v 0) ^ 2 := ite_eq_left ⟨hv0, hv1⟩
        have hlt : t < v 1 / (v 0) ^ 2 := hr_eq ▸ ht.2
        have hmul_lt : t * (v 0) ^ 2 < v 1 := (lt_div_iff₀ (sq_pos_of_pos hv0)).1 hlt
        nlinarith [mul_left_cancel₀ ht0.ne' (show t * v 1 = t * (t * (v 0) ^ 2) by
          rw [heq]; ring)]
      have hite : f (0 + t • v) = 0 := by
        dsimp only [f]
        exact ite_eq_right hcond
      rw [hite, hf0, sub_zero, smul_zero]
    exact tendsto_const_nhds.congr' (hev.mono fun _ ht ↦ ht.symm)
  refine ⟨f, hright, ?_⟩
  rintro ⟨D, hD⟩
  have hDeq : D = 0 := hD.hasRightDirDerivAt.unique hright
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
  let t : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  let d : ℕ → EuclideanSpace ℝ (Fin 2) := fun n ↦ e₀ + t n • e₁
  have ht_pos : ∀ n : ℕ, 0 < t n := fun n ↦ by positivity
  have ht_lim : Tendsto t atTop (𝓝 (0 : ℝ)) := tendsto_one_div_add_atTop_nhds_zero_nat
  have ht_gt : Tendsto t atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.2 ⟨ht_lim, .of_forall ht_pos⟩
  have hd_lim : Tendsto d atTop (𝓝 e₀) := by
    have hsm : Tendsto (fun n : ℕ ↦ t n • e₁) atTop (𝓝 (0 : EuclideanSpace ℝ (Fin 2))) := by
      simpa using ht_lim.smul_const e₁
    simpa [d] using (tendsto_const_nhds (x := e₀)).add hsm
  have hlim := ((hasHadamardDirDerivAt_iff.1 hD) e₀).comp (ht_gt.prodMk hd_lim)
  rw [hDeq, Pi.zero_apply] at hlim
  have hconst : ∀ n : ℕ, (t n)⁻¹ • (f (0 + t n • d n) - f 0) = (1 : ℝ) := fun n ↦ by
    have h0 : (0 + t n • d n) 0 = t n := by
      simp [d, e₀, e₁]
    have h1 : (0 + t n • d n) 1 = (t n) ^ 2 := by
      simp [d, e₀, e₁]; ring
    have hfval : f (0 + t n • d n) = t n := by
      dsimp only [f]
      rw [ite_eq_left ⟨by rw [h1, h0], by rw [h0]; exact ht_pos n⟩, h0]
    rw [hfval, hf0, sub_zero, smul_eq_mul, inv_mul_cancel₀ (ht_pos n).ne']
  have h1 : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 (0 : ℝ)) :=
    hlim.congr (fun n ↦ hconst n)
  exact zero_ne_one (tendsto_nhds_unique h1 tendsto_const_nhds)

end Witnesses

end Optimization
