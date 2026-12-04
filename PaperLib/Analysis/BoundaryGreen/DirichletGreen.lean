module

public import PaperLib.Analysis.BoundaryGreen.DistanceCollar
public import PaperLib.Analysis.BoundaryGreen.FundamentalSolution
public import TauCeti.Analysis.PDE.Perron.Barrier

import PaperLib.Analysis.BoundaryGreen.GreenCollarCutoff
import PaperLib.Analysis.EllipticPDE.DomainGeometry
import TauCeti.Analysis.InnerProductSpace.Harmonic.Isometry
import TauCeti.Analysis.InnerProductSpace.Harmonic.Subharmonic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Comparison
import TauCeti.Analysis.InnerProductSpace.Laplacian.StrongMaximumPrinciple
import TauCeti.Analysis.InnerProductSpace.Laplacian.WeakMaximumPrinciple

/-!
# Dirichlet Green Function, Positivity, Orthogonal Invariance, and Boundary-Strip Bounds

This module constructs the Dirichlet Green function $G_\Omega(x, y)$ and Green potential operator
$\mathcal{G}_\Omega f(x) = \int_\Omega G_\Omega(x, y)\,f(y)\,dy$ on any bounded $C^2$ domain
$\Omega \subset \mathbb{R}^N$ ($N \ge 1$) via Perron's method, and establishes:

1. Harmonicity of the boundary corrector $h^x$, global continuity up to $\overline{\Omega}$, and
   exact matching $h^x(z) = \Gamma_N(x - z)$ on $\partial\Omega$.
2. Linear boundary decay $|v(x)| \le C\,\mathrm{dist}(x, \partial\Omega)$ for harmonic functions
   vanishing on $\partial\Omega$.
3. Nonnegativity $G_\Omega(x, y) \ge 0$, strict positivity $G_\Omega(x, y) > 0$ on connected
   components of $\Omega$, strict positivity of $\mathcal{G}_\Omega f$ for positive continuous $f$,
   orthogonal invariance on the unit ball $B_1(0)$, and boundary-strip decay and gradient bounds for
   $G_\Omega(x, \cdot)$.

## Main declarations

* `TauCeti.PDE.boundaryGreenCorrector`, `TauCeti.PDE.boundaryGreenKernel`,
  `TauCeti.PDE.dirichletGreenOp`: harmonic corrector, Dirichlet Green kernel, and Green potential
  operator on $\Omega \subseteq \mathbb{R}^N$.
* `TauCeti.PDE.harmonicOnNhd_boundaryGreenCorrector`,
  `TauCeti.PDE.continuousOn_boundaryGreenCorrector`,
  `TauCeti.PDE.boundaryGreenCorrector_eq_of_mem_frontier`: interior harmonicity and continuous
  boundary matching of the corrector on bounded $C^2$ domains.
* `TauCeti.PDE.IsC2Domain.exists_linear_boundary_bound_of_harmonicOnNhd`: linear boundary decay
  $|v(x)| \le C\,\mathrm{dist}(x, \partial\Omega)$ for harmonic functions vanishing on
  $\partial\Omega$.
* `TauCeti.PDE.boundaryGreenKernel_nonneg`,
  `TauCeti.PDE.boundaryGreenKernel_pos_of_same_component`,
  `TauCeti.PDE.boundaryGreenKernel_pos_of_connected`,
  `TauCeti.PDE.dirichletGreenOp_pos_of_continuousOn_pos`: nonnegativity and strict positivity of
  the Dirichlet Green kernel and operator.
* `TauCeti.PDE.boundaryGreenKernel_ball_map_linearIsometryEquiv`,
  `TauCeti.PDE.dirichletGreenOp_ball_map_linearIsometryEquiv`: orthogonal invariance of the
  unit-ball Dirichlet Green kernel and operator.
* `TauCeti.PDE.IsC2Domain.exists_linear_boundary_and_grad_bound_boundaryGreenKernel`:
  interior boundary-strip linear decay and gradient bound for $G_\Omega(x, \cdot)$.
-/

public section

noncomputable section

namespace TauCeti.PDE

open Filter InnerProductSpace Laplacian MeasureTheory Metric Module Real Set Topology
open PaperLib.PDE
open scoped ContDiff ENNReal Gradient NNReal RealInnerProductSpace

/-! ### 1. Harmonic Corrector, Dirichlet Green Kernel, and Green Operator -/

section Defs

/-- The harmonic boundary corrector `y ↦ h^x(y)` for the Dirichlet Green function on `Ω ⊆ ℝ^N`
with pole `x`, defined via Perron's solution with boundary data `z ↦ fundamentalSolution N (x - z)`
for `x ∈ Ω` and totalized to `0` for `x ∉ Ω`. -/
def boundaryGreenCorrector (N : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (x y : EuclideanSpace ℝ (Fin N)) : ℝ := by
  classical
  exact if x ∈ Ω then TauCeti.perronSolution Ω (fun z ↦ fundamentalSolution N (x - z)) y else 0

/-- Unfolding equality for `TauCeti.PDE.boundaryGreenCorrector`. -/
theorem boundaryGreenCorrector_def (N : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (x y : EuclideanSpace ℝ (Fin N)) :
    boundaryGreenCorrector N Ω x y =
      @ite ℝ (x ∈ Ω) (Classical.propDecidable _)
        (TauCeti.perronSolution Ω (fun z ↦ fundamentalSolution N (x - z)) y) 0 := by
  rw [boundaryGreenCorrector]

/-- Outside `Ω`, `boundaryGreenCorrector N Ω x` vanishes identically. -/
@[simp, grind =]
theorem boundaryGreenCorrector_eq_zero_of_notMem {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∉ Ω) (y : EuclideanSpace ℝ (Fin N)) :
    boundaryGreenCorrector N Ω x y = 0 := by
  simp [boundaryGreenCorrector_def, hx]

/-- For a pole `x ∈ Ω`, `boundaryGreenCorrector N Ω x` is the Perron solution of
`z ↦ fundamentalSolution N (x - z)`. -/
theorem boundaryGreenCorrector_eq_perronSolution {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ Ω) (y : EuclideanSpace ℝ (Fin N)) :
    boundaryGreenCorrector N Ω x y =
      TauCeti.perronSolution Ω (fun z ↦ fundamentalSolution N (x - z)) y := by
  simp [boundaryGreenCorrector_def, hx]

private lemma boundaryGreenCorrector_fun_eq {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ Ω) :
    boundaryGreenCorrector N Ω x =
      TauCeti.perronSolution Ω (fun z ↦ fundamentalSolution N (x - z)) :=
  funext fun y ↦ boundaryGreenCorrector_eq_perronSolution hx y

private lemma continuousOn_fundamentalSolution_sub_frontier {N : ℕ} (hN : 1 ≤ N)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω) {x : EuclideanSpace ℝ (Fin N)}
    (hx : x ∈ Ω) :
    ContinuousOn (fun z ↦ fundamentalSolution N (x - z)) (frontier Ω) := by
  have hsub : MapsTo (fun z ↦ x - z) (frontier Ω) ({0}ᶜ) := by
    intro z hz h0
    have hxz : x = z := sub_eq_zero.mp h0
    exact (hΩ.frontier_eq ▸ hz).2 (hxz ▸ hx)
  exact (contDiffOn_fundamentalSolution_compl_zero hN).continuousOn.comp
    (continuous_const.sub continuous_id).continuousOn hsub

private lemma isBounded_image_fundamentalSolution_sub_frontier {N : ℕ} {hN : 1 ≤ N}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsC2Domain hN Ω)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ Ω) :
    Bornology.IsBounded ((fun z ↦ fundamentalSolution N (x - z)) '' frontier Ω) :=
  (hΩ.isCompact_frontier.image_of_continuousOn
    (continuousOn_fundamentalSolution_sub_frontier hN hΩ.isOpen hx)).isBounded

/-- On a bounded `C²` domain `Ω ⊆ ℝ^N` (`1 ≤ N`), the Green corrector
`boundaryGreenCorrector N Ω x` for any pole `x ∈ Ω` is harmonic throughout `Ω`. -/
theorem harmonicOnNhd_boundaryGreenCorrector {N : ℕ} {hN : 1 ≤ N}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsC2Domain hN Ω)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ Ω) :
    HarmonicOnNhd (boundaryGreenCorrector N Ω x) Ω := by
  have hgb := isBounded_image_fundamentalSolution_sub_frontier hΩ hx
  rw [boundaryGreenCorrector_fun_eq hx]
  exact TauCeti.harmonicOnNhd_perronSolution hΩ.isOpen hΩ.isBounded hgb.bddAbove
    (TauCeti.perronFamily_nonempty hgb.bddBelow)

/-- On a bounded `C²` domain `Ω ⊆ ℝ^N` (`1 ≤ N`), the Green corrector
`boundaryGreenCorrector N Ω x` for any pole `x ∈ Ω` extends continuously to `closure Ω`. -/
theorem continuousOn_boundaryGreenCorrector {N : ℕ} {hN : 1 ≤ N}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsC2Domain hN Ω)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ Ω) :
    ContinuousOn (boundaryGreenCorrector N Ω x) (closure Ω) := by
  rw [boundaryGreenCorrector_fun_eq hx]
  exact TauCeti.continuousOn_perronSolution hΩ.isOpen hΩ.isBounded
    (exists_isBarrier_of_isC2AlphaDomain hΩ.isC2AlphaDomain_zero)
    (continuousOn_fundamentalSolution_sub_frontier hN hΩ.isOpen hx)

/-- On a bounded `C²` domain `Ω ⊆ ℝ^N` (`1 ≤ N`), for any pole `x ∈ Ω` and boundary point
`z ∈ frontier Ω`, `boundaryGreenCorrector N Ω x z = fundamentalSolution N (x - z)`. -/
theorem boundaryGreenCorrector_eq_of_mem_frontier {N : ℕ} {hN : 1 ≤ N}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsC2Domain hN Ω)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ Ω) {z : EuclideanSpace ℝ (Fin N)}
    (hz : z ∈ frontier Ω) :
    boundaryGreenCorrector N Ω x z = fundamentalSolution N (x - z) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin N)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  obtain ⟨w, hw⟩ := exists_isBarrier_of_isC2AlphaDomain hΩ.isC2AlphaDomain_zero z hz
  have hcont := continuousOn_fundamentalSolution_sub_frontier hN hΩ.isOpen hx
  have hgb := isBounded_image_fundamentalSolution_sub_frontier hΩ hx
  rw [boundaryGreenCorrector_eq_perronSolution hx]
  exact TauCeti.perronSolution_eq_of_isBarrier hΩ.isOpen hΩ.isBounded hgb hw (hcont z hz)
    (frontier_subset_closure hz)

/-- The Dirichlet Green kernel `G_Ω(x, y)` of `-Δ` on `Ω ⊆ ℝ^N`, defined by
`fundamentalSolution N (x - y) - boundaryGreenCorrector N Ω x y` for distinct `x, y ∈ Ω` and
totalized to `0` on the diagonal `x = y` and outside `Ω × Ω`. -/
def boundaryGreenKernel (N : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (x y : EuclideanSpace ℝ (Fin N)) : ℝ := by
  classical
  exact if x ∈ Ω ∧ y ∈ Ω ∧ x ≠ y then
    fundamentalSolution N (x - y) - boundaryGreenCorrector N Ω x y
  else 0

/-- Unfolding equality for `TauCeti.PDE.boundaryGreenKernel`. -/
theorem boundaryGreenKernel_def (N : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (x y : EuclideanSpace ℝ (Fin N)) :
    boundaryGreenKernel N Ω x y =
      @ite ℝ (x ∈ Ω ∧ y ∈ Ω ∧ x ≠ y) (Classical.propDecidable _)
        (fundamentalSolution N (x - y) - boundaryGreenCorrector N Ω x y) 0 := by
  rw [boundaryGreenKernel]
  congr

/-- By convention, `boundaryGreenKernel N Ω x x = 0` on the diagonal. -/
@[simp, grind =]
theorem boundaryGreenKernel_self (N : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (x : EuclideanSpace ℝ (Fin N)) :
    boundaryGreenKernel N Ω x x = 0 := by
  classical
  simp [boundaryGreenKernel_def]

/-- When `x ∉ Ω`, `boundaryGreenKernel N Ω x y = 0`. -/
@[simp, grind =]
theorem boundaryGreenKernel_eq_zero_of_notMem_left {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∉ Ω) (y : EuclideanSpace ℝ (Fin N)) :
    boundaryGreenKernel N Ω x y = 0 := by
  classical
  simp [boundaryGreenKernel_def, hx]

/-- When `y ∉ Ω`, `boundaryGreenKernel N Ω x y = 0`. -/
@[simp, grind =]
theorem boundaryGreenKernel_eq_zero_of_notMem_right {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (x : EuclideanSpace ℝ (Fin N)) {y : EuclideanSpace ℝ (Fin N)} (hy : y ∉ Ω) :
    boundaryGreenKernel N Ω x y = 0 := by
  classical
  simp [boundaryGreenKernel_def, hy]

/-- Off the diagonal inside `Ω`, `boundaryGreenKernel N Ω x y` equals
`fundamentalSolution N (x - y) - boundaryGreenCorrector N Ω x y`. -/
theorem boundaryGreenKernel_eq_sub {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {x y : EuclideanSpace ℝ (Fin N)} (hx : x ∈ Ω) (hy : y ∈ Ω) (hxy : x ≠ y) :
    boundaryGreenKernel N Ω x y =
      fundamentalSolution N (x - y) - boundaryGreenCorrector N Ω x y := by
  classical
  simp [boundaryGreenKernel_def, hx, hy, hxy]

private lemma harmonicAt_fundamentalSolution_sub_left {N : ℕ} (hN : 1 ≤ N)
    {x y : EuclideanSpace ℝ (Fin N)} (hxy : x ≠ y) :
    HarmonicAt (fun z ↦ fundamentalSolution N (x - z)) y := by
  have h1 := harmonicOnNhd_fundamentalSolution_compl_zero hN (x - y) (sub_ne_zero.mpr hxy)
  have hcomp : HarmonicAt (fun z ↦ fundamentalSolution N (z + x)) (-y) :=
    (TauCeti.harmonicAt_comp_add_right_iff (a := x)).mpr (by
      simpa [sub_eq_add_neg, add_comm] using h1)
  have hneg : HarmonicAt ((fun z ↦ fundamentalSolution N (z + x)) ∘
      (LinearIsometryEquiv.neg ℝ : EuclideanSpace ℝ (Fin N) ≃ₗᵢ[ℝ] _)) y :=
    (TauCeti.harmonicAt_comp_linearIsometryEquiv_right_iff
      (LinearIsometryEquiv.neg ℝ)).mpr hcomp
  exact (harmonicAt_congr_nhds (Eventually.of_forall fun z ↦ by
    simp [sub_eq_add_neg, add_comm])).mp hneg

/-- For `x ∈ Ω` on a bounded `C²` domain, `y ↦ boundaryGreenKernel N Ω x y` is harmonic on
`Ω \ {x}`. -/
theorem harmonicOnNhd_boundaryGreenKernel {N : ℕ} {hN : 1 ≤ N}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsC2Domain hN Ω)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ Ω) :
    HarmonicOnNhd (boundaryGreenKernel N Ω x) (Ω \ {x}) := by
  intro y hy
  have hyΩ : y ∈ Ω := hy.1
  have hxy : x ≠ y := Ne.symm hy.2
  have hev : boundaryGreenKernel N Ω x =ᶠ[𝓝 y]
      fun z ↦ fundamentalSolution N (x - z) - boundaryGreenCorrector N Ω x z := by
    filter_upwards [(hΩ.isOpen.sdiff isClosed_singleton).mem_nhds hy] with z hz
    exact boundaryGreenKernel_eq_sub hx hz.1 (Ne.symm hz.2)
  exact (harmonicAt_congr_nhds hev).mpr
    ((harmonicAt_fundamentalSolution_sub_left hN hxy).sub
      (harmonicOnNhd_boundaryGreenCorrector hΩ hx y hyΩ))

/-- The Dirichlet Green potential operator
`dirichletGreenOp N Ω f x = ∫ y in Ω, boundaryGreenKernel N Ω x y * f y`
(evaluating to `0` by Bochner integral convention when not integrable). -/
def dirichletGreenOp (N : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (f : EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  ∫ y in Ω, boundaryGreenKernel N Ω x y * f y

/-- Unfolding equality for `TauCeti.PDE.dirichletGreenOp`. -/
theorem dirichletGreenOp_def (N : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (f : EuclideanSpace ℝ (Fin N) → ℝ) :
    dirichletGreenOp N Ω f = fun x ↦ ∫ y in Ω, boundaryGreenKernel N Ω x y * f y := by
  rfl

/-- Evaluation formula for `TauCeti.PDE.dirichletGreenOp`. -/
@[simp, grind =]
theorem dirichletGreenOp_apply (N : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (f : EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    dirichletGreenOp N Ω f x = ∫ y in Ω, boundaryGreenKernel N Ω x y * f y := by
  rfl

/-- Outside `Ω`, `dirichletGreenOp N Ω f x = 0`. -/
@[simp 1100, grind =]
theorem dirichletGreenOp_eq_zero_of_notMem {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (f : EuclideanSpace ℝ (Fin N) → ℝ) {x : EuclideanSpace ℝ (Fin N)} (hx : x ∉ Ω) :
    dirichletGreenOp N Ω f x = 0 := by
  simp [dirichletGreenOp_apply, hx]

/-- Scalar homogeneity of `dirichletGreenOp`. -/
theorem dirichletGreenOp_const_mul (N : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin N))) (c : ℝ)
    (f : EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    dirichletGreenOp N Ω (fun y ↦ c * f y) x = c * dirichletGreenOp N Ω f x := by
  simp only [dirichletGreenOp_apply]
  have hrew : (fun y ↦ boundaryGreenKernel N Ω x y * (c * f y)) =
      fun y ↦ c * (boundaryGreenKernel N Ω x y * f y) := funext fun y ↦ by ring
  rw [hrew, integral_const_mul]

/-- Additivity of `dirichletGreenOp` for integrable sources. -/
theorem dirichletGreenOp_add {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {f g : EuclideanSpace ℝ (Fin N) → ℝ} {x : EuclideanSpace ℝ (Fin N)}
    (hf : IntegrableOn (fun y ↦ boundaryGreenKernel N Ω x y * f y) Ω volume)
    (hg : IntegrableOn (fun y ↦ boundaryGreenKernel N Ω x y * g y) Ω volume) :
    dirichletGreenOp N Ω (fun y ↦ f y + g y) x =
      dirichletGreenOp N Ω f x + dirichletGreenOp N Ω g x := by
  simp only [dirichletGreenOp_apply, mul_add]
  exact integral_add hf hg

end Defs

/-! ### 2. Linear Boundary Decay, Positivity, Orthogonal Invariance, and Symmetry -/

section PositivityAndInvariance

private lemma nontrivial_euclideanSpace {N : ℕ} (hN : 1 ≤ N) :
    Nontrivial (EuclideanSpace ℝ (Fin N)) :=
  Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)

/-- **Linear boundary decay for harmonic functions vanishing on `∂Ω`**: on a bounded `C²` domain
`Ω ⊆ ℝ^N` (`1 ≤ N`), if `v` is continuous on `closure Ω`, harmonic on an interior boundary strip
`Metric.boundaryStrip Ω δ` (`0 < δ`), and vanishes on `frontier Ω`, then
`|v x| ≤ C * Metric.boundaryDist Ω x` on `closure Ω` for a constant `C > 0`. -/
theorem IsC2Domain.exists_linear_boundary_bound_of_harmonicOnNhd {N : ℕ} {hN : 1 ≤ N}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsC2Domain hN Ω) {δ : ℝ} (hδ : 0 < δ)
    {v : EuclideanSpace ℝ (Fin N) → ℝ}
    (hv_harm : HarmonicOnNhd v (Metric.boundaryStrip Ω δ))
    (hv_cont : ContinuousOn v (closure Ω))
    (hv_fr : ∀ z ∈ frontier Ω, v z = 0) :
    ∃ C > 0, ∀ x ∈ closure Ω, |v x| ≤ C * Metric.boundaryDist Ω x := by
  have : Nontrivial (EuclideanSpace ℝ (Fin N)) := nontrivial_euclideanSpace hN
  obtain ⟨δ₀, W, ρ_tilde, c₁, c₂, c₃, c₄, M₀, hδ₀, hW_open, hfr_W, hcl_strip_W,
    hρ_cd, hρ_fr0, hc₁_pos, hc₁_le_c₂, hc₃_pos, hc₃_le_c₄, hM₀_nn, hρ_strip⟩ :=
    hΩ.exists_collarDefiningFunction
  obtain ⟨k, hk_eq⟩ : ∃ k : ℝ, k = (M₀ + 1) / c₃ ^ 2 := ⟨_, rfl⟩
  have hk_pos : 0 < k := by rw [hk_eq]; positivity
  have hc₂_pos : 0 < c₂ := hc₁_pos.trans_le hc₁_le_c₂
  obtain ⟨δ₁, hδ₁_eq⟩ : ∃ δ₁ : ℝ,
      δ₁ = min (min (δ₀ / 2) (δ / 2))
        (min (1 / (2 * k * c₂)) (1 / (2 * k * c₂ * (M₀ + 1)))) := ⟨_, rfl⟩
  have hδ₁_pos : 0 < δ₁ := by rw [hδ₁_eq]; positivity
  have hδ₁_lt_δ₀ : δ₁ < δ₀ := by
    rw [hδ₁_eq]
    exact ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hδ₀)
  have hδ₁_le_δ₀ : δ₁ ≤ δ₀ := hδ₁_lt_δ₀.le
  have hδ₁_lt_δ : δ₁ < δ := by
    rw [hδ₁_eq]
    exact ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hδ)
  have hδ₁_le_1 : δ₁ ≤ 1 / (2 * k * c₂) := by
    rw [hδ₁_eq]; exact (min_le_right _ _).trans (min_le_left _ _)
  let K : Set (EuclideanSpace ℝ (Fin N)) :=
    {z ∈ closure Ω | Metric.boundaryDist Ω z ≤ δ₁}
  have hK_closed : IsClosed K :=
    isClosed_closure.inter (isClosed_le (Metric.continuous_boundaryDist Ω) continuous_const)
  have hK_sub_cl : K ⊆ closure Ω := fun _ hz ↦ hz.1
  have hK_cpt : IsCompact K := hΩ.isCompact_closure.of_isClosed_subset hK_closed hK_sub_cl
  have hstrip_sub_int : Metric.boundaryStrip Ω δ₁ ⊆ interior K :=
    interior_maximal (fun z hz ↦ ⟨subset_closure hz.1, hz.2.le⟩)
      (hΩ.isOpen.boundaryStrip δ₁)
  have hint_sub_strip0 : interior K ⊆ Metric.boundaryStrip Ω δ₀ := by
    intro z hz
    have hzΩ : z ∈ Ω := hΩ.interior_closure_eq ▸ interior_mono hK_sub_cl hz
    have hz_le : Metric.boundaryDist Ω z ≤ δ₁ := (interior_subset hz).2
    exact Metric.mem_boundaryStrip_iff.mpr ⟨hzΩ, hz_le.trans_lt hδ₁_lt_δ₀⟩
  have hint_sub_strip : interior K ⊆ Metric.boundaryStrip Ω δ := by
    intro z hz
    have hzΩ : z ∈ Ω := hΩ.interior_closure_eq ▸ interior_mono hK_sub_cl hz
    have hz_le : Metric.boundaryDist Ω z ≤ δ₁ := (interior_subset hz).2
    exact Metric.mem_boundaryStrip_iff.mpr ⟨hzΩ, hz_le.trans_lt hδ₁_lt_δ⟩
  have hfr_K : ∀ z ∈ frontier K, z ∈ frontier Ω ∨ (z ∈ Ω ∧ Metric.boundaryDist Ω z = δ₁) := by
    intro z hz
    rw [hK_closed.frontier_eq] at hz
    by_cases hzΩ : z ∈ Ω
    · right
      have hnot_strip : z ∉ Metric.boundaryStrip Ω δ₁ := fun hs ↦ hz.2 (hstrip_sub_int hs)
      have hnot_lt : ¬ Metric.boundaryDist Ω z < δ₁ := fun hlt ↦ hnot_strip ⟨hzΩ, hlt⟩
      exact ⟨hzΩ, le_antisymm hz.1.2 (not_lt.mp hnot_lt)⟩
    · left
      exact hΩ.isOpen.frontier_eq ▸ ⟨hz.1.1, hzΩ⟩
  obtain ⟨M₀_v, hM₀_v⟩ :=
    hΩ.isCompact_closure.exists_bound_of_continuousOn hv_cont
  obtain ⟨M_v, hM_v_eq⟩ : ∃ M_v : ℝ, M_v = max 1 M₀_v := ⟨_, rfl⟩
  have hM_v_pos : 0 < M_v := by rw [hM_v_eq]; positivity
  have hv_bdd : ∀ z ∈ closure Ω, |v z| ≤ M_v := fun z hz ↦ by
    have h := hM₀_v z hz
    rw [Real.norm_eq_abs] at h
    rw [hM_v_eq]
    exact h.trans (le_max_right _ _)
  obtain ⟨A, hA_eq⟩ : ∃ A : ℝ, A = 2 * M_v / (c₁ * δ₁) := ⟨_, rfl⟩
  have hA_pos : 0 < A := by rw [hA_eq]; positivity
  let B : EuclideanSpace ℝ (Fin N) → ℝ := fun z ↦ A * (ρ_tilde z - k * ρ_tilde z ^ 2)
  have hB_cd : ContDiffOn ℝ 2 B W :=
    contDiffOn_const.mul (hρ_cd.sub (contDiffOn_const.mul (hρ_cd.pow 2)))
  have hB_lap_nonpos : ∀ y ∈ interior K, Δ B y ≤ 0 := by
    intro y hy
    have hy₀ : y ∈ Metric.boundaryStrip Ω δ₀ := hint_sub_strip0 hy
    obtain ⟨hρ_lo, hρ_hi, hg_lo, _, hΔ_le⟩ := hρ_strip y hy₀
    have hyW : y ∈ W := hcl_strip_W (subset_closure hy₀)
    have hρ_at : ContDiffAt ℝ 2 ρ_tilde y := hρ_cd.contDiffAt (hW_open.mem_nhds hyW)
    have hρsq_at : ContDiffAt ℝ 2 (fun z ↦ ρ_tilde z ^ 2) y := hρ_at.pow 2
    have hsub_at : ContDiffAt ℝ 2 (fun z ↦ ρ_tilde z - k * ρ_tilde z ^ 2) y :=
      hρ_at.sub (hρsq_at.const_smul k)
    have hΔ_sq : Δ (fun z ↦ ρ_tilde z ^ 2) y =
        2 * ρ_tilde y * Δ ρ_tilde y + 2 * ‖∇ ρ_tilde y‖ ^ 2 := by
      have hmul := hρ_at.laplacian_fun_mul hρ_at
      have hsq_eq : (fun z ↦ ρ_tilde z ^ 2) = fun z ↦ ρ_tilde z * ρ_tilde z := funext fun z ↦ sq _
      rw [hsq_eq, hmul, real_inner_self_eq_norm_sq]
      ring
    have hΔ_B : Δ B y =
        A * ((1 - 2 * k * ρ_tilde y) * Δ ρ_tilde y - 2 * k * ‖∇ ρ_tilde y‖ ^ 2) := by
      have h1 := laplacian_smul A hsub_at
      have h2 := hρ_at.laplacian_sub (hρsq_at.const_smul k)
      have h3 : Δ (fun z ↦ k • ρ_tilde z ^ 2) y = k • Δ (fun z ↦ ρ_tilde z ^ 2) y :=
        laplacian_smul k hρsq_at
      have hB_eq : B = A • fun z ↦ ρ_tilde z - k * ρ_tilde z ^ 2 :=
        funext fun z ↦ by simp [B, smul_eq_mul]
      have hsub_eq : (fun z ↦ ρ_tilde z - k * ρ_tilde z ^ 2) =
          ρ_tilde - fun z ↦ k • ρ_tilde z ^ 2 :=
        funext fun z ↦ by simp [smul_eq_mul]
      rw [hB_eq, h1, hsub_eq, h2, h3, hΔ_sq, smul_eq_mul, smul_eq_mul]
      ring
    have hρ_nn : 0 ≤ ρ_tilde y :=
      (mul_nonneg hc₁_pos.le (Metric.boundaryDist_nonneg Ω y)).trans hρ_lo
    have hkρ_nn : 0 ≤ 2 * k * ρ_tilde y := by positivity
    have hρ_small : 2 * k * ρ_tilde y ≤ 1 := by
      have h1 : ρ_tilde y ≤ c₂ * δ₁ := hρ_hi.trans
        (mul_le_mul_of_nonneg_left (interior_subset hy).2 hc₂_pos.le)
      calc 2 * k * ρ_tilde y ≤ 2 * k * (c₂ * δ₁) := by gcongr
        _ ≤ 2 * k * (c₂ * (1 / (2 * k * c₂))) := by gcongr
        _ = 1 := by field_simp
    have hgrad_sq : 2 * (M₀ + 1) ≤ 2 * k * ‖∇ ρ_tilde y‖ ^ 2 := by
      have h1 : c₃ ^ 2 ≤ ‖∇ ρ_tilde y‖ ^ 2 := by nlinarith
      calc 2 * (M₀ + 1) = 2 * k * c₃ ^ 2 := by rw [hk_eq]; field_simp
        _ ≤ 2 * k * ‖∇ ρ_tilde y‖ ^ 2 := by gcongr
    have hΔ_term : (1 - 2 * k * ρ_tilde y) * Δ ρ_tilde y ≤ M₀ := by
      have h1 : |(1 - 2 * k * ρ_tilde y) * Δ ρ_tilde y| ≤ 1 * M₀ := by
        rw [abs_mul, abs_of_nonneg (by linarith)]
        exact mul_le_mul (by linarith) hΔ_le (abs_nonneg _) zero_le_one
      linarith [(abs_le.mp h1).2]
    rw [hΔ_B]
    exact mul_nonpos_of_nonneg_of_nonpos hA_pos.le (by linarith)
  have hB_bdry : ∀ z ∈ frontier K, |v z| ≤ B z := by
    intro z hz
    rcases hfr_K z hz with hz_fr | ⟨hzΩ, hz_dist⟩
    · rw [hv_fr z hz_fr, abs_zero]
      dsimp only [B]
      rw [hρ_fr0 z hz_fr]
      simp
    · have hz₀ : z ∈ Metric.boundaryStrip Ω δ₀ :=
        Metric.mem_boundaryStrip_iff.mpr ⟨hzΩ, hz_dist ▸ hδ₁_lt_δ₀⟩
      obtain ⟨hρ_lo, hρ_hi, _, _, _⟩ := hρ_strip z hz₀
      rw [hz_dist] at hρ_lo hρ_hi
      have hkρ : k * ρ_tilde z ≤ 1 / 2 := by
        calc k * ρ_tilde z ≤ k * (c₂ * δ₁) := by gcongr
          _ ≤ k * (c₂ * (1 / (2 * k * c₂))) := by gcongr
          _ = 1 / 2 := by field_simp
      have hB_ge : M_v ≤ B z := by
        have h1 : 1 / 2 ≤ 1 - k * ρ_tilde z := by linarith
        have hfactor : (1 / 2 : ℝ) * (c₁ * δ₁) ≤ ρ_tilde z - k * ρ_tilde z ^ 2 := by
          calc (1 / 2 : ℝ) * (c₁ * δ₁) ≤ (1 - k * ρ_tilde z) * ρ_tilde z :=
                mul_le_mul h1 hρ_lo (by positivity) (by linarith)
            _ = ρ_tilde z - k * ρ_tilde z ^ 2 := by ring
        calc M_v = A * ((1 / 2 : ℝ) * (c₁ * δ₁)) := by rw [hA_eq]; field_simp
          _ ≤ A * (ρ_tilde z - k * ρ_tilde z ^ 2) := by gcongr
      exact (hv_bdd z (subset_closure hzΩ)).trans hB_ge
  have hK_W' : K ⊆ W := by
    intro z hz
    by_cases hzΩ : z ∈ Ω
    · exact hcl_strip_W (subset_closure ⟨hzΩ, hz.2.trans_lt hδ₁_lt_δ₀⟩)
    · exact hfr_W (hΩ.isOpen.frontier_eq ▸ ⟨hz.1, hzΩ⟩)
  have hv_le_B : ∀ z ∈ K, v z ≤ B z := by
    refine TauCeti.le_of_laplacian_le_of_le_frontier hK_cpt (hv_cont.mono hK_sub_cl)
      (hB_cd.mono hK_W').continuousOn
      (fun y hy ↦ (hv_harm y (hint_sub_strip hy)).1)
      (fun y hy ↦ hB_cd.contDiffAt (hW_open.mem_nhds (hK_W' (interior_subset hy))))
      (fun y hy ↦ by
        have hv0 : Δ v y = 0 :=
          (hv_harm y (hint_sub_strip hy)).2.self_of_nhds
        linarith [hB_lap_nonpos y hy])
      (fun z hz ↦ (le_abs_self (v z)).trans (hB_bdry z hz))
  have hneg_v_le_B : ∀ z ∈ K, -v z ≤ B z := by
    refine TauCeti.le_of_laplacian_le_of_le_frontier hK_cpt (hv_cont.neg.mono hK_sub_cl)
      (hB_cd.mono hK_W').continuousOn
      (fun y hy ↦ (hv_harm.neg y (hint_sub_strip hy)).1)
      (fun y hy ↦ hB_cd.contDiffAt (hW_open.mem_nhds (hK_W' (interior_subset hy))))
      (fun y hy ↦ by
        have hv0 : Δ (fun z ↦ -v z) y = 0 :=
          (hv_harm.neg y (hint_sub_strip hy)).2.self_of_nhds
        linarith [hB_lap_nonpos y hy])
      (fun z hz ↦ (neg_le_abs (v z)).trans (hB_bdry z hz))
  refine ⟨max (A * c₂) (M_v / δ₁), by positivity, fun x hx ↦ ?_⟩
  by_cases hxK : x ∈ K
  · have habs : |v x| ≤ B x := abs_le.mpr ⟨by linarith [hneg_v_le_B x hxK], hv_le_B x hxK⟩
    by_cases hxΩ : x ∈ Ω
    · have hx₀ : x ∈ Metric.boundaryStrip Ω δ₀ :=
        Metric.mem_boundaryStrip_iff.mpr ⟨hxΩ, hxK.2.trans_lt hδ₁_lt_δ₀⟩
      obtain ⟨hρ_lo, hρ_hi, _, _, _⟩ := hρ_strip x hx₀
      have hsub : ρ_tilde x - k * ρ_tilde x ^ 2 ≤ ρ_tilde x :=
        sub_le_self _ (mul_nonneg hk_pos.le (sq_nonneg _))
      have hB_le : B x ≤ A * c₂ * Metric.boundaryDist Ω x := by
        calc A * (ρ_tilde x - k * ρ_tilde x ^ 2) ≤ A * ρ_tilde x :=
              mul_le_mul_of_nonneg_left hsub hA_pos.le
          _ ≤ A * (c₂ * Metric.boundaryDist Ω x) := by gcongr
          _ = A * c₂ * Metric.boundaryDist Ω x := by ring
      exact habs.trans (hB_le.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (Metric.boundaryDist_nonneg Ω x)))
    · have hx_fr : x ∈ frontier Ω := hΩ.isOpen.frontier_eq ▸ ⟨hx, hxΩ⟩
      rw [hv_fr x hx_fr, abs_zero]
      exact mul_nonneg (by positivity) (Metric.boundaryDist_nonneg Ω x)
  · have hgt : δ₁ < Metric.boundaryDist Ω x := not_le.mp fun hle ↦ hxK ⟨hx, hle⟩
    calc |v x| ≤ M_v := hv_bdd x hx
      _ = (M_v / δ₁) * δ₁ := by field_simp
      _ ≤ (M_v / δ₁) * Metric.boundaryDist Ω x := by gcongr
      _ ≤ max (A * c₂) (M_v / δ₁) * Metric.boundaryDist Ω x :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Metric.boundaryDist_nonneg Ω x)

private lemma exists_pos_boundaryGreenKernel_ball_sdiff_singleton {N : ℕ} {hN : 1 ≤ N}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsC2Domain hN Ω)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ Ω) :
    ∃ r₀ > 0, ball x r₀ ⊆ Ω ∧
      ∀ z ∈ ball x r₀ \ {x}, 0 < boundaryGreenKernel N Ω x z := by
  have : Nontrivial (EuclideanSpace ℝ (Fin N)) := nontrivial_euclideanSpace hN
  obtain ⟨r₁, hr₁, hr₁_sub⟩ := nhds_basis_closedBall.mem_iff.mp (hΩ.isOpen.mem_nhds hx)
  let h_x := boundaryGreenCorrector N Ω x
  have hh_harm : HarmonicOnNhd h_x Ω := harmonicOnNhd_boundaryGreenCorrector hΩ hx
  have hh_cont : ContinuousOn h_x (closure Ω) := continuousOn_boundaryGreenCorrector hΩ hx
  have hh_fr : ∀ ξ ∈ frontier Ω, h_x ξ = fundamentalSolution N (x - ξ) :=
    fun ξ hξ ↦ boundaryGreenCorrector_eq_of_mem_frontier hΩ hx hξ
  rcases (by omega : N = 1 ∨ N = 2 ∨ 3 ≤ N) with rfl | rfl | hN3
  · have hfr_neg : ∀ ξ ∈ frontier Ω, h_x ξ < 0 := by
      intro ξ hξ
      rw [hh_fr ξ hξ, fundamentalSolution_one]
      have hne : x - ξ ≠ 0 := by
        intro h0
        exact (hΩ.isOpen.frontier_eq ▸ hξ).2 (sub_eq_zero.mp h0 ▸ hx)
      have hpos : 0 < ‖x - ξ‖ := norm_pos_iff.mpr hne
      linarith
    obtain ⟨ξ₀, hξ₀_fr, hξ₀_max⟩ :=
      hΩ.isCompact_frontier.exists_isMaxOn hΩ.frontier_nonempty
        (hh_cont.mono frontier_subset_closure)
    set m₀ : ℝ := -(h_x ξ₀)
    have hm₀_pos : 0 < m₀ := by dsimp only [m₀]; linarith [hfr_neg ξ₀ hξ₀_fr]
    have hh_le : ∀ z ∈ closure Ω, h_x z ≤ -m₀ := by
      refine TauCeti.le_of_laplacian_nonneg_le_frontier hΩ.isCompact_closure hh_cont
        (fun z hz ↦ by rw [hΩ.interior_closure_eq] at hz; exact (hh_harm z hz).1)
        (fun z hz ↦ by rw [hΩ.interior_closure_eq] at hz; exact ((hh_harm z hz).2.self_of_nhds).ge)
        (fun ξ hξ ↦ by
          rw [hΩ.frontier_closure_eq] at hξ
          have hle := isMaxOn_iff.mp hξ₀_max ξ hξ
          dsimp only [m₀]; linarith)
    refine ⟨min r₁ m₀, lt_min hr₁ hm₀_pos,
      (ball_subset_closedBall.trans (closedBall_subset_closedBall (min_le_left _ _))).trans hr₁_sub,
      fun z hz ↦ ?_⟩
    have hzΩ : z ∈ Ω :=
      ((ball_subset_closedBall.trans (closedBall_subset_closedBall (min_le_left _ _))).trans
        hr₁_sub) hz.1
    rw [boundaryGreenKernel_eq_sub hx hzΩ (Ne.symm hz.2), fundamentalSolution_one]
    have hz_lt : ‖x - z‖ < m₀ := by
      rw [norm_sub_rev]
      exact (mem_ball_iff_norm.mp hz.1).trans_le (min_le_right _ _)
    have h1 := hh_le z (subset_closure hzΩ)
    dsimp only [h_x] at h1
    linarith
  · obtain ⟨M₀, hM₀⟩ := hΩ.isCompact_closure.exists_bound_of_continuousOn hh_cont
    set M : ℝ := max 1 M₀
    have hM_pos : 0 < M := by positivity
    have hh_le : ∀ z ∈ closure Ω, h_x z ≤ M := fun z hz ↦ by
      have h := hM₀ z hz
      rw [Real.norm_eq_abs] at h
      exact (le_abs_self _).trans (h.trans (le_max_right _ _))
    set r₀ : ℝ := min (r₁ / 2) (Real.exp (-(2 * Real.pi * M + 1)))
    have hr₀_pos : 0 < r₀ := lt_min (half_pos hr₁) (Real.exp_pos _)
    refine ⟨r₀, hr₀_pos,
      (ball_subset_closedBall.trans (closedBall_subset_closedBall
        ((min_le_left _ _).trans (half_le_self hr₁.le)))).trans hr₁_sub,
      fun z hz ↦ ?_⟩
    have hzΩ : z ∈ Ω :=
      ((ball_subset_closedBall.trans (closedBall_subset_closedBall
        ((min_le_left _ _).trans (half_le_self hr₁.le)))).trans hr₁_sub) hz.1
    rw [boundaryGreenKernel_eq_sub hx hzΩ (Ne.symm hz.2), fundamentalSolution_two]
    have hxz_pos : 0 < ‖x - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hz.2))
    have hxz_lt : ‖x - z‖ < Real.exp (-(2 * Real.pi * M + 1)) := by
      rw [norm_sub_rev]
      exact (mem_ball_iff_norm.mp hz.1).trans_le (min_le_right _ _)
    have hlog : Real.log ‖x - z‖ < -(2 * Real.pi * M + 1) :=
      (Real.log_lt_log hxz_pos hxz_lt).trans_eq (Real.log_exp _)
    have hpi : 0 < 2 * Real.pi := mul_pos two_pos Real.pi_pos
    have hfund_gt : M + 1 / (2 * Real.pi) < -(1 / (2 * Real.pi)) * Real.log ‖x - z‖ := by
      rw [neg_mul, lt_neg]
      have hmul : 2 * Real.pi * (M + 1 / (2 * Real.pi)) < -Real.log ‖x - z‖ := by
        have : 2 * Real.pi * (M + 1 / (2 * Real.pi)) = 2 * Real.pi * M + 1 := by field_simp
        linarith
      calc 1 / (2 * Real.pi) * Real.log ‖x - z‖
          < 1 / (2 * Real.pi) * (-(2 * Real.pi * (M + 1 / (2 * Real.pi)))) := by gcongr; linarith
        _ = -(M + 1 / (2 * Real.pi)) := by field_simp
    have h1 := hh_le z (subset_closure hzΩ)
    dsimp only [h_x] at h1
    linarith [show (0 : ℝ) < 1 / (2 * Real.pi) by positivity]
  · obtain ⟨M₀, hM₀⟩ := hΩ.isCompact_closure.exists_bound_of_continuousOn hh_cont
    set M : ℝ := max 1 M₀
    have hM_pos : 0 < M := by positivity
    have hh_le : ∀ z ∈ closure Ω, h_x z ≤ M := fun z hz ↦ by
      have h := hM₀ z hz
      rw [Real.norm_eq_abs] at h
      exact (le_abs_self _).trans (h.trans (le_max_right _ _))
    set c_N : ℝ :=
      ((N : ℝ) * ((N : ℝ) - 2) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1))⁻¹
    have hω_pos : 0 < volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1) :=
      ENNReal.toReal_pos (measure_ball_pos volume 0 zero_lt_one).ne' measure_ball_lt_top.ne
    have hN2_pos : (0 : ℝ) < (N : ℝ) - 2 := by
      have : (3 : ℝ) ≤ N := by exact_mod_cast hN3
      linarith
    have hc_N_pos : 0 < c_N := by positivity
    set r₀ : ℝ := min (r₁ / 2) ((c_N / (M + 1)) ^ ((1 : ℝ) / ((N : ℝ) - 2)))
    have hr₀_pos : 0 < r₀ := lt_min (half_pos hr₁) (Real.rpow_pos_of_pos (by positivity) _)
    refine ⟨r₀, hr₀_pos,
      (ball_subset_closedBall.trans (closedBall_subset_closedBall
        ((min_le_left _ _).trans (half_le_self hr₁.le)))).trans hr₁_sub,
      fun z hz ↦ ?_⟩
    have hzΩ : z ∈ Ω :=
      ((ball_subset_closedBall.trans (closedBall_subset_closedBall
        ((min_le_left _ _).trans (half_le_self hr₁.le)))).trans hr₁_sub) hz.1
    rw [boundaryGreenKernel_eq_sub hx hzΩ (Ne.symm hz.2), fundamentalSolution_of_three_le hN3,
      TauCeti.newtonianKernel_def]
    have hxz_pos : 0 < ‖x - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hz.2))
    have hxz_lt : ‖x - z‖ < (c_N / (M + 1)) ^ ((1 : ℝ) / ((N : ℝ) - 2)) := by
      rw [norm_sub_rev]
      exact (mem_ball_iff_norm.mp hz.1).trans_le (min_le_right _ _)
    have hpow_lt : ‖x - z‖ ^ ((N : ℝ) - 2) < c_N / (M + 1) := by
      have h1 := Real.rpow_lt_rpow hxz_pos.le hxz_lt hN2_pos
      rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hN2_pos.ne', Real.rpow_one] at h1
    have hinv_gt : M + 1 < c_N * ‖x - z‖ ^ (2 - (N : ℝ)) := by
      have hrew : 2 - (N : ℝ) = -((N : ℝ) - 2) := by ring
      rw [hrew, Real.rpow_neg hxz_pos.le, ← div_eq_mul_inv,
        lt_div_iff₀ (Real.rpow_pos_of_pos hxz_pos _)]
      have hmul := (lt_div_iff₀ (lt_of_lt_of_le hM_pos (by linarith))).mp hpow_lt
      linarith
    have h1 := hh_le z (subset_closure hzΩ)
    dsimp only [h_x, c_N] at h1 hinv_gt
    linarith

/-- **Nonnegativity of the Dirichlet Green kernel**: on any bounded `C²` domain `Ω ⊆ ℝ^N`
(`1 ≤ N`), `0 ≤ boundaryGreenKernel N Ω x y` for all `x, y ∈ ℝ^N`. -/
theorem boundaryGreenKernel_nonneg {N : ℕ} {hN : 1 ≤ N}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsC2Domain hN Ω)
    (x y : EuclideanSpace ℝ (Fin N)) :
    0 ≤ boundaryGreenKernel N Ω x y := by
  by_cases hmem : x ∈ Ω ∧ y ∈ Ω ∧ x ≠ y
  swap
  · simp [boundaryGreenKernel_def, hmem]
  rcases hmem with ⟨hx, hy, hxy⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin N)) := nontrivial_euclideanSpace hN
  obtain ⟨r₀, hr₀, hr₀_sub, hpos_ball⟩ :=
    exists_pos_boundaryGreenKernel_ball_sdiff_singleton hΩ hx
  set ε : ℝ := min (r₀ / 2) (‖x - y‖ / 2)
  have hε_pos : 0 < ε := lt_min (half_pos hr₀) (half_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxy)))
  have hε_lt_r₀ : ε < r₀ := (min_le_left _ _).trans_lt (half_lt_self hr₀)
  have hε_lt_xy : ε < ‖x - y‖ :=
    (min_le_right _ _).trans_lt (half_lt_self (norm_pos_iff.mpr (sub_ne_zero.mpr hxy)))
  let K : Set (EuclideanSpace ℝ (Fin N)) := closure Ω \ ball x ε
  have hK_cpt : IsCompact K := hΩ.isCompact_closure.diff isOpen_ball
  have hyK : y ∈ K := by
    refine ⟨subset_closure hy, ?_⟩
    rw [mem_ball, dist_eq_norm, norm_sub_rev]
    exact not_lt.mpr hε_lt_xy.le
  have hfr_K : ∀ z ∈ frontier K, z ∈ frontier Ω ∨ z ∈ sphere x ε := by
    intro z hz
    have hz_cl : z ∈ closure K := hz.1
    have hz_not_int : z ∉ interior K := hz.2
    have hK_sub : K ⊆ closure Ω := sdiff_subset
    have hz_clΩ : z ∈ closure Ω := by
      simpa only [closure_closure] using closure_mono hK_sub hz_cl
    by_cases hzΩ : z ∈ Ω
    · right
      have hz_not_ball : z ∉ ball x ε := by
        intro hzb
        obtain ⟨w, hwK, hwb⟩ := Metric.mem_closure_iff.mp hz_cl (ε - dist z x)
          (sub_pos.mpr (mem_ball.mp hzb))
        have hw_in_ball : w ∈ ball x ε := by
          rw [mem_ball]
          linarith [dist_triangle w z x, dist_comm z w]
        exact hwK.2 hw_in_ball
      have hz_cb : z ∈ closedBall x ε := by
        by_contra hncb
        have hop : IsOpen (Ω \ closedBall x ε) := hΩ.isOpen.sdiff isClosed_closedBall
        have hsub_K : Ω \ closedBall x ε ⊆ K :=
          fun w hw ↦ ⟨subset_closure hw.1, fun hwb ↦ hw.2 (ball_subset_closedBall hwb)⟩
        exact hz_not_int (interior_maximal hsub_K hop ⟨hzΩ, hncb⟩)
      exact mem_sphere.mpr (le_antisymm (mem_closedBall.mp hz_cb)
        (not_lt.mp (mem_ball.not.mp hz_not_ball)))
    · left
      exact hΩ.isOpen.frontier_eq ▸ ⟨hz_clΩ, hzΩ⟩
  have hint_K : interior K ⊆ Ω \ {x} := by
    intro z hz
    have hzK : z ∈ K := interior_subset hz
    have hzΩ : z ∈ Ω := hΩ.interior_closure_eq ▸ interior_mono sdiff_subset hz
    refine ⟨hzΩ, fun hzx ↦ hzK.2 ?_⟩
    rw [Set.mem_singleton_iff.mp hzx]
    exact mem_ball_self hε_pos
  have hfund_harm : HarmonicOnNhd (fun z ↦ fundamentalSolution N (x - z)) (Ω \ {x}) :=
    fun z hz ↦ harmonicAt_fundamentalSolution_sub_left hN (Ne.symm hz.2)
  have hfund_cont : ContinuousOn (fun z ↦ fundamentalSolution N (x - z)) K := by
    have hsub : MapsTo (fun z ↦ x - z) K ({0}ᶜ) := by
      intro z hz h0
      exact hz.2 (by rw [sub_eq_zero.mp h0]; exact mem_ball_self hε_pos)
    exact (contDiffOn_fundamentalSolution_compl_zero hN).continuousOn.comp
      (continuous_const.sub continuous_id).continuousOn hsub
  have hh_le : boundaryGreenCorrector N Ω x y ≤ fundamentalSolution N (x - y) := by
    refine TauCeti.le_of_laplacian_le_of_le_frontier hK_cpt
      ((continuousOn_boundaryGreenCorrector hΩ hx).mono sdiff_subset) hfund_cont
      (fun z hz ↦ (harmonicOnNhd_boundaryGreenCorrector hΩ hx z (hint_K hz).1).1)
      (fun z hz ↦ (hfund_harm z (hint_K hz)).1)
      (fun z hz ↦ by
        rw [(harmonicOnNhd_boundaryGreenCorrector hΩ hx z (hint_K hz).1).2.self_of_nhds,
          (hfund_harm z (hint_K hz)).2.self_of_nhds])
      (fun z hz ↦ ?_) hyK
    rcases hfr_K z hz with hz_fr | hz_sph
    · exact (boundaryGreenCorrector_eq_of_mem_frontier hΩ hx hz_fr).le
    · have hz_r₀ : z ∈ ball x r₀ \ {x} := by
        refine ⟨closedBall_subset_ball hε_lt_r₀ (sphere_subset_closedBall hz_sph), fun hzx ↦ ?_⟩
        rw [Set.mem_singleton_iff.mp hzx, mem_sphere, dist_self] at hz_sph
        linarith
      have hpos := hpos_ball z hz_r₀
      have hzΩ : z ∈ Ω := hr₀_sub hz_r₀.1
      rw [boundaryGreenKernel_eq_sub hx hzΩ (Ne.symm hz_r₀.2)] at hpos
      linarith
  rw [boundaryGreenKernel_eq_sub hx hy hxy]
  linarith

/-- Monotonicity of `dirichletGreenOp` on bounded `C²` domains. -/
theorem dirichletGreenOp_mono_of_nonneg {N : ℕ} {hN : 1 ≤ N}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsC2Domain hN Ω)
    {f g : EuclideanSpace ℝ (Fin N) → ℝ} {x : EuclideanSpace ℝ (Fin N)}
    (hf : IntegrableOn (fun y ↦ boundaryGreenKernel N Ω x y * f y) Ω volume)
    (hg : IntegrableOn (fun y ↦ boundaryGreenKernel N Ω x y * g y) Ω volume)
    (hfg : ∀ y ∈ Ω, f y ≤ g y) :
    dirichletGreenOp N Ω f x ≤ dirichletGreenOp N Ω g x := by
  simp only [dirichletGreenOp_apply]
  refine setIntegral_mono_on hf hg hΩ.isOpen.measurableSet fun y hy ↦ ?_
  exact mul_le_mul_of_nonneg_left (hfg y hy) (boundaryGreenKernel_nonneg hΩ x y)

/-- **Strict positivity on connected components**: if `Ω ⊆ ℝ^N` (`1 ≤ N`) is a bounded `C²` domain
and `x, y` are distinct points lying in the same connected component of `Ω`, then
`0 < boundaryGreenKernel N Ω x y`. -/
theorem boundaryGreenKernel_pos_of_same_component {N : ℕ} {hN : 1 ≤ N}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsC2Domain hN Ω)
    {x y : EuclideanSpace ℝ (Fin N)} (hx : x ∈ Ω) (hy : y ∈ connectedComponentIn Ω x)
    (hxy : x ≠ y) :
    0 < boundaryGreenKernel N Ω x y := by
  have : Nontrivial (EuclideanSpace ℝ (Fin N)) := nontrivial_euclideanSpace hN
  refine lt_of_le_of_ne (boundaryGreenKernel_nonneg hΩ x y) (Ne.symm ?_)
  intro hzero
  let U : Set (EuclideanSpace ℝ (Fin N)) := connectedComponentIn Ω x
  have hU_open : IsOpen U := hΩ.isOpen.connectedComponentIn
  have hU_pre : IsPreconnected U := isPreconnected_connectedComponentIn
  let V : Set (EuclideanSpace ℝ (Fin N)) := connectedComponentIn (U \ {x}) y
  have hV_open : IsOpen V := (hU_open.sdiff isClosed_singleton).connectedComponentIn
  have hV_pre : IsPreconnected V := isPreconnected_connectedComponentIn
  have hyV : y ∈ V := mem_connectedComponentIn ⟨hy, Ne.symm hxy⟩
  have hV_sub_sdiff : V ⊆ U \ {x} := connectedComponentIn_subset _ _
  have hV_sub_U : V ⊆ U := fun _ hz ↦ (hV_sub_sdiff hz).1
  have hx_mem_clV : x ∈ closure V := by
    by_contra hx_not_cl
    have hV_closed_U : closure V ∩ U = V := by
      ext z
      refine ⟨fun ⟨hz_cl, hzU⟩ ↦ ?_, fun hzV ↦ ⟨subset_closure hzV, hV_sub_U hzV⟩⟩
      have hzx : z ≠ x := fun h ↦ hx_not_cl (h ▸ hz_cl)
      have hins_pre : IsPreconnected (insert z V) :=
        hV_pre.subset_closure (subset_insert z V)
          (insert_subset_iff.mpr ⟨hz_cl, subset_closure⟩)
      have hins_sub : insert z V ⊆ U \ {x} :=
        insert_subset_iff.mpr ⟨⟨hzU, hzx⟩, hV_sub_sdiff⟩
      exact (hins_pre.subset_connectedComponentIn (Or.inr hyV) hins_sub) (Or.inl rfl)
    have hdisj : Disjoint V (closure V)ᶜ := disjoint_compl_right.mono_left subset_closure
    have hcov : U ⊆ V ∪ (closure V)ᶜ := fun z hzU ↦ by
      by_cases hz_cl : z ∈ closure V
      · exact Or.inl (hV_closed_U ▸ ⟨hz_cl, hzU⟩)
      · exact Or.inr hz_cl
    rcases hU_pre.subset_or_subset hV_open isClosed_closure.isOpen_compl
      hdisj hcov with hsub1 | hsub2
    · exact (hV_sub_sdiff (hsub1 (mem_connectedComponentIn hx))).2 (mem_singleton x)
    · exact hsub2 hy (subset_closure hyV)
  obtain ⟨r₀, hr₀, _, hpos_ball⟩ :=
    exists_pos_boundaryGreenKernel_ball_sdiff_singleton hΩ hx
  obtain ⟨z₀, hz₀_V, hz₀_ball⟩ :=
    Metric.mem_closure_iff.mp hx_mem_clV r₀ hr₀
  have hz₀_ne : z₀ ≠ x := (hV_sub_sdiff hz₀_V).2
  have hz₀_pos : 0 < boundaryGreenKernel N Ω x z₀ :=
    hpos_ball z₀ ⟨by rwa [mem_ball, dist_comm], hz₀_ne⟩
  have hV_harm : HarmonicOnNhd (boundaryGreenKernel N Ω x) V :=
    (harmonicOnNhd_boundaryGreenKernel hΩ hx).mono
      (fun z hz ↦ ⟨connectedComponentIn_subset _ _ (hV_sub_U hz), (hV_sub_sdiff hz).2⟩)
  have hV_eq_zero : EqOn (boundaryGreenKernel N Ω x) 0 V :=
    TauCeti.eq_zero_on_of_harmonicOnNhd_of_nonneg_of_eq_zero_of_isOpen hV_open hyV
      hV_pre hV_harm (fun z _ ↦ boundaryGreenKernel_nonneg hΩ x z) hzero
  have hz₀_zero := hV_eq_zero hz₀_V
  simp only [Pi.zero_apply] at hz₀_zero
  linarith

/-- **Strict positivity on connected domains**: if `Ω ⊆ ℝ^N` (`1 ≤ N`) is a connected bounded `C²`
domain and `x, y ∈ Ω` with `x ≠ y`, then `0 < boundaryGreenKernel N Ω x y`. -/
theorem boundaryGreenKernel_pos_of_connected {N : ℕ} {hN : 1 ≤ N}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsC2Domain hN Ω) (hconn : IsConnected Ω)
    {x y : EuclideanSpace ℝ (Fin N)} (hx : x ∈ Ω) (hy : y ∈ Ω) (hxy : x ≠ y) :
    0 < boundaryGreenKernel N Ω x y := by
  have hy_comp : y ∈ connectedComponentIn Ω x :=
    hconn.isPreconnected.subset_connectedComponentIn hx subset_rfl hy
  exact boundaryGreenKernel_pos_of_same_component hΩ hx hy_comp hxy

/-- **Strict positivity of the Green potential for strictly positive continuous sources**:
on any bounded `C²` domain `Ω ⊆ ℝ^N` (`1 ≤ N`), if `f` is continuous and strictly positive on `Ω`
and `y ↦ boundaryGreenKernel N Ω x y * f y` is integrable on `Ω`, then
`0 < dirichletGreenOp N Ω f x` for every `x ∈ Ω` (even if `Ω` is disconnected). -/
theorem dirichletGreenOp_pos_of_continuousOn_pos {N : ℕ} {hN : 1 ≤ N}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsC2Domain hN Ω)
    {f : EuclideanSpace ℝ (Fin N) → ℝ} (hf_pos : ∀ y ∈ Ω, 0 < f y)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ Ω)
    (hf_int : IntegrableOn (fun y ↦ boundaryGreenKernel N Ω x y * f y) Ω volume) :
    0 < dirichletGreenOp N Ω f x := by
  have : Nontrivial (EuclideanSpace ℝ (Fin N)) := nontrivial_euclideanSpace hN
  obtain ⟨r, hr, hr_sub⟩ := Metric.isOpen_iff.mp hΩ.isOpen x hx
  have hball_comp : ball x r ⊆ connectedComponentIn Ω x :=
    (convex_ball x r).isPreconnected.subset_connectedComponentIn (mem_ball_self hr) hr_sub
  let B₀ : Set (EuclideanSpace ℝ (Fin N)) := ball x r \ {x}
  have hB₀_sub : B₀ ⊆ Ω := sdiff_subset.trans hr_sub
  have hB₀_pos : 0 < volume B₀ := by
    rw [measure_sdiff_null (measure_singleton x)]
    exact measure_ball_pos volume x hr
  have hsub_le : (∫ y in B₀, boundaryGreenKernel N Ω x y * f y) ≤
      dirichletGreenOp N Ω f x := by
    rw [dirichletGreenOp_apply]
    refine setIntegral_mono_set hf_int (Eventually.of_forall fun y ↦ ?_) hB₀_sub.eventuallySubset
    by_cases hyΩ : y ∈ Ω
    · exact mul_nonneg (boundaryGreenKernel_nonneg hΩ x y) (hf_pos y hyΩ).le
    · simp [hyΩ]
  have hB₀_int_pos : 0 < ∫ y in B₀, boundaryGreenKernel N Ω x y * f y := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (Eventually.of_forall fun y ↦ by
        by_cases hyΩ : y ∈ Ω
        · exact mul_nonneg (boundaryGreenKernel_nonneg hΩ x y) (hf_pos y hyΩ).le
        · simp [hyΩ])
      (hf_int.mono_set hB₀_sub)]
    have hsupp : B₀ ⊆ Function.support (fun y ↦ boundaryGreenKernel N Ω x y * f y) ∩ B₀ := by
      intro y hy
      refine ⟨?_, hy⟩
      have hG := boundaryGreenKernel_pos_of_same_component hΩ hx (hball_comp hy.1) (Ne.symm hy.2)
      exact mul_ne_zero hG.ne' (hf_pos y (hB₀_sub hy)).ne'
    exact lt_of_lt_of_le hB₀_pos (measure_mono hsupp)
  exact hB₀_int_pos.trans_le hsub_le

/-- **Orthogonal invariance of the unit-ball Dirichlet Green kernel**: for `1 ≤ N` and any
linear isometric equivalence `e : EuclideanSpace ℝ (Fin N) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N)`,
`boundaryGreenKernel N (Metric.ball 0 1) (e x) (e y) =`
`boundaryGreenKernel N (Metric.ball 0 1) x y`. -/
theorem boundaryGreenKernel_ball_map_linearIsometryEquiv {N : ℕ} (hN : 1 ≤ N)
    (e : EuclideanSpace ℝ (Fin N) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N))
    (x y : EuclideanSpace ℝ (Fin N)) :
    boundaryGreenKernel N (Metric.ball 0 1) (e x) (e y) =
      boundaryGreenKernel N (Metric.ball 0 1) x y := by
  have : Nontrivial (EuclideanSpace ℝ (Fin N)) := nontrivial_euclideanSpace hN
  have hΩ : IsC2Domain hN (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1) := isC2Domain_unitBall hN
  have he_ball : ∀ z : EuclideanSpace ℝ (Fin N), z ∈ Metric.ball 0 1 ↔ e z ∈ Metric.ball 0 1 :=
    fun z ↦ by simp
  have he_cl : ∀ z : EuclideanSpace ℝ (Fin N),
      z ∈ closure (Metric.ball 0 1) ↔ e z ∈ closure (Metric.ball 0 1) :=
    fun z ↦ by rw [closure_ball (0 : EuclideanSpace ℝ (Fin N)) one_ne_zero]; simp
  have he_fr : ∀ z ∈ frontier (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1),
      e z ∈ frontier (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1) := by
    intro z hz
    rw [hΩ.isOpen.frontier_eq] at hz ⊢
    exact ⟨(he_cl z).mp hz.1, fun h ↦ hz.2 ((he_ball z).mpr h)⟩
  by_cases hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1
  swap
  · have hex : e x ∉ Metric.ball 0 1 := fun h ↦ hx ((he_ball x).mpr h)
    rw [boundaryGreenKernel_eq_zero_of_notMem_left hex,
      boundaryGreenKernel_eq_zero_of_notMem_left hx]
  by_cases hy : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1
  swap
  · have hey : e y ∉ Metric.ball 0 1 := fun h ↦ hy ((he_ball y).mpr h)
    rw [boundaryGreenKernel_eq_zero_of_notMem_right _ hey,
      boundaryGreenKernel_eq_zero_of_notMem_right _ hy]
  by_cases hxy : x = y
  · subst hxy; simp
  have hex : e x ∈ Metric.ball 0 1 := (he_ball x).mp hx
  have hey : e y ∈ Metric.ball 0 1 := (he_ball y).mp hy
  have hexy : e x ≠ e y := e.injective.ne hxy
  have hcorr : boundaryGreenCorrector N (Metric.ball 0 1) (e x) (e y) =
      boundaryGreenCorrector N (Metric.ball 0 1) x y := by
    let v : EuclideanSpace ℝ (Fin N) → ℝ :=
      fun z ↦ boundaryGreenCorrector N (Metric.ball 0 1) (e x) (e z)
    have hv_harm : HarmonicOnNhd v (interior (closure (Metric.ball 0 1))) := by
      rw [hΩ.interior_closure_eq]
      have hpre : Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1 =
          e ⁻¹' Metric.ball 0 1 := by ext z; exact he_ball z
      rw [hpre]
      exact (TauCeti.harmonicOnNhd_comp_linearIsometryEquiv_right_iff e).mpr
        (harmonicOnNhd_boundaryGreenCorrector hΩ hex)
    have hv_cont : ContinuousOn v (closure (Metric.ball 0 1)) :=
      (continuousOn_boundaryGreenCorrector hΩ hex).comp e.continuous.continuousOn
        fun z hz ↦ (he_cl z).mp hz
    have hcorr_harm : HarmonicOnNhd (boundaryGreenCorrector N (Metric.ball 0 1) x)
        (interior (closure (Metric.ball 0 1))) := by
      rw [hΩ.interior_closure_eq]
      exact harmonicOnNhd_boundaryGreenCorrector hΩ hx
    have heq := TauCeti.eqOn_of_harmonicOnNhd_of_eqOn_frontier hΩ.isCompact_closure hv_cont
      (continuousOn_boundaryGreenCorrector hΩ hx) hv_harm hcorr_harm fun z hz ↦ by
        rw [hΩ.frontier_closure_eq] at hz
        dsimp only [v]
        rw [boundaryGreenCorrector_eq_of_mem_frontier hΩ hex (he_fr z hz),
          boundaryGreenCorrector_eq_of_mem_frontier hΩ hx hz, ← map_sub,
          fundamentalSolution_map_linearIsometryEquiv]
    exact heq (subset_closure hy)
  rw [boundaryGreenKernel_eq_sub hex hey hexy, boundaryGreenKernel_eq_sub hx hy hxy, ← map_sub,
    fundamentalSolution_map_linearIsometryEquiv, hcorr]

/-- **Orthogonal invariance of the unit-ball Dirichlet Green operator**: for `1 ≤ N` and any
linear isometric equivalence `e : EuclideanSpace ℝ (Fin N) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N)`,
`dirichletGreenOp N (Metric.ball 0 1) (f ∘ e) x = dirichletGreenOp N (Metric.ball 0 1) f (e x)`. -/
theorem dirichletGreenOp_ball_map_linearIsometryEquiv {N : ℕ} (hN : 1 ≤ N)
    (e : EuclideanSpace ℝ (Fin N) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N))
    (f : EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    dirichletGreenOp N (Metric.ball 0 1) (f ∘ e) x =
      dirichletGreenOp N (Metric.ball 0 1) f (e x) := by
  simp only [dirichletGreenOp_apply, Function.comp_apply]
  have hpre : Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1 = e ⁻¹' Metric.ball 0 1 := by
    ext z; simp
  have hmp : MeasurePreserving e volume volume := e.measurePreserving
  calc ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1,
          boundaryGreenKernel N (Metric.ball 0 1) x y * f (e y)
      = ∫ y in e ⁻¹' Metric.ball 0 1,
          boundaryGreenKernel N (Metric.ball 0 1) (e x) (e y) * f (e y) := by
          rw [← hpre]
          refine setIntegral_congr_fun measurableSet_ball fun y _ ↦ ?_
          rw [boundaryGreenKernel_ball_map_linearIsometryEquiv hN e x y]
    _ = ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1,
          boundaryGreenKernel N (Metric.ball 0 1) (e x) z * f z :=
          hmp.setIntegral_preimage_emb e.toHomeomorph.measurableEmbedding
            (fun z ↦ boundaryGreenKernel N (Metric.ball 0 1) (e x) z * f z)
            (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1)

/-- **Interior boundary-strip decay and gradient bound for `G_Ω(x, ·)`**: on a bounded `C²`
domain `Ω ⊆ ℝ^N` (`1 ≤ N`), for every pole `x ∈ Ω`, there exist
`δ_b ∈ (0, Metric.boundaryDist Ω x / 2)`, `C_x > 0`, and `C_gx > 0` such that
`boundaryGreenKernel N Ω x z ≤ C_x * Metric.boundaryDist Ω z` and
`‖fderiv ℝ (boundaryGreenKernel N Ω x) z‖ ≤ C_gx` for all `z ∈ Metric.boundaryStrip Ω δ_b`. -/
theorem IsC2Domain.exists_linear_boundary_and_grad_bound_boundaryGreenKernel {N : ℕ} {hN : 1 ≤ N}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsC2Domain hN Ω)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ Ω) :
    ∃ (δ_b C_x C_gx : ℝ), 0 < δ_b ∧ 0 < C_x ∧ 0 < C_gx ∧
      δ_b < Metric.boundaryDist Ω x / 2 ∧
      (∀ z ∈ Metric.boundaryStrip Ω δ_b,
        boundaryGreenKernel N Ω x z ≤ C_x * Metric.boundaryDist Ω z ∧
          ‖fderiv ℝ (boundaryGreenKernel N Ω x) z‖ ≤ C_gx) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin N)) := nontrivial_euclideanSpace hN
  obtain ⟨r_x, hr_x_eq⟩ : ∃ r_x : ℝ, r_x = Metric.boundaryDist Ω x / 2 := ⟨_, rfl⟩
  have hr_x : 0 < r_x := by
    rw [hr_x_eq]
    exact half_pos (Metric.boundaryDist_pos_of_isOpen hΩ.isOpen
      (Set.nonempty_compl.mpr hΩ.ne_univ) hx)
  let v_x : EuclideanSpace ℝ (Fin N) → ℝ := fun z ↦
    (1 - unitRadialBump N ((2 / r_x) • (z - x))) * boundaryGreenKernel N Ω x z
  have hv_nhds_strip : ∀ z ∈ Metric.boundaryStrip Ω (r_x / 2),
      v_x =ᶠ[𝓝 z] boundaryGreenKernel N Ω x := by
    intro z hz
    filter_upwards [Metric.ball_mem_nhds z (half_pos hr_x)] with w hw
    have hw_dist : r_x < dist w x := by
      have h1 : Metric.boundaryDist Ω x ≤ Metric.boundaryDist Ω z + dist x z :=
        sub_le_iff_le_add'.mp (abs_le.mp (Metric.abs_boundaryDist_sub_le Ω x z)).2
      have htri : dist x z ≤ dist w x + dist w z := by
        simpa [dist_comm x w] using dist_triangle x w z
      have h2 : Metric.boundaryDist Ω z + dist x z < r_x / 2 + (dist w x + r_x / 2) :=
        add_lt_add hz.2 (lt_of_le_of_lt htri (add_lt_add_right (mem_ball.mp hw) (dist w x)))
      have h3 : r_x / 2 + (dist w x + r_x / 2) = r_x + dist w x := by ring
      have h4 : r_x + r_x < r_x + dist w x := by
        have hdx : r_x + r_x = Metric.boundaryDist Ω x := by rw [hr_x_eq]; ring
        rw [hdx]
        exact lt_of_le_of_lt h1 (h3 ▸ h2)
      exact lt_of_add_lt_add_left h4
    have hnorm1 : 1 ≤ ‖(2 / r_x) • (w - x)‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), ← dist_eq_norm]
      have : 1 ≤ (2 / r_x) * r_x := by
        have : (2 / r_x) * r_x = 2 := by field_simp [hr_x.ne']
        linarith
      exact this.trans (mul_le_mul_of_nonneg_left hw_dist.le (by positivity))
    simp [v_x, unitRadialBump_eq_zero_of_one_le_norm hnorm1]
  have hv_harm : HarmonicOnNhd v_x (Metric.boundaryStrip Ω (r_x / 2)) := by
    intro z hz
    have hne : z ≠ x := by
      intro h
      rw [h] at hz
      have h2 := hz.2
      linarith
    exact (harmonicAt_congr_nhds (hv_nhds_strip z hz)).mpr
      (harmonicOnNhd_boundaryGreenKernel hΩ hx z ⟨hz.1, hne⟩)
  have hv_cont : ContinuousOn v_x (closure Ω) := by
    intro z hz
    by_cases hzx : dist z x < r_x / 4
    · have heq0 : v_x =ᶠ[𝓝 z] 0 := by
        filter_upwards [Metric.ball_mem_nhds z (show 0 < r_x / 4 - dist z x by linarith)] with w hw
        have hwx : ‖(2 / r_x) • (w - x)‖ ≤ 1 / 2 := by
          rw [norm_smul, Real.norm_of_nonneg (by positivity), ← dist_eq_norm]
          have htri : dist w x ≤ dist w z + dist z x := dist_triangle w z x
          have hlt : dist w x < r_x / 4 := by linarith [mem_ball.mp hw]
          have : (2 / r_x) * (r_x / 4) = 1 / 2 := by field_simp [hr_x.ne']; norm_num
          linarith [mul_le_mul_of_nonneg_left hlt.le (show 0 ≤ 2 / r_x by positivity)]
        simp [v_x, unitRadialBump_eq_one_of_norm_le_half hwx]
      exact ((continuousWithinAt_const (x := z) (b := (0 : ℝ))).congr_of_eventuallyEq
        (heq0.filter_mono nhdsWithin_le_nhds) heq0.self_of_nhds)
    · push Not at hzx
      have hne : z ≠ x := fun h ↦ by subst h; simp at hzx; linarith
      have hg_eq : EqOn (boundaryGreenKernel N Ω x)
          (fun w ↦ fundamentalSolution N (x - w) - boundaryGreenCorrector N Ω x w)
          (closure Ω \ {x}) := by
        intro w hw
        by_cases hwΩ : w ∈ Ω
        · exact boundaryGreenKernel_eq_sub hx hwΩ (Ne.symm hw.2)
        · have hw_fr : w ∈ frontier Ω := hΩ.isOpen.frontier_eq ▸ ⟨hw.1, hwΩ⟩
          dsimp only
          rw [boundaryGreenKernel_eq_zero_of_notMem_right _ hwΩ,
            boundaryGreenCorrector_eq_of_mem_frontier hΩ hx hw_fr, sub_self]
      have hg_cont : ContinuousWithinAt (boundaryGreenKernel N Ω x) (closure Ω \ {x}) z := by
        refine (((contDiffOn_fundamentalSolution_compl_zero hN).continuousOn.comp
          (continuous_const.sub continuous_id).continuousOn
          fun (w : EuclideanSpace ℝ (Fin N)) (hw : w ∈ closure Ω \ {x}) ↦
            sub_ne_zero.mpr (Ne.symm hw.2)).sub
          ((continuousOn_boundaryGreenCorrector hΩ hx).mono sdiff_subset) z ⟨hz, hne⟩).congr
          hg_eq (hg_eq ⟨hz, hne⟩)
      have hg_cont_cl : ContinuousWithinAt (boundaryGreenKernel N Ω x) (closure Ω) z := by
        have hnhds : closure Ω \ {x} ∈ 𝓝[closure Ω] z := by
          rw [Set.sdiff_eq]
          exact inter_mem_nhdsWithin (closure Ω) (isClosed_singleton.isOpen_compl.mem_nhds hne)
        exact hg_cont.mono_of_mem_nhdsWithin hnhds
      have hb_cont : Continuous
          (fun w : EuclideanSpace ℝ (Fin N) ↦ 1 - unitRadialBump N ((2 / r_x) • (w - x))) :=
        continuous_const.sub ((contDiff_unitRadialBump N).continuous.comp
          ((continuous_id.sub continuous_const).const_smul (2 / r_x)))
      exact hb_cont.continuousWithinAt.mul hg_cont_cl
  have hv_fr : ∀ z ∈ frontier Ω, v_x z = 0 := fun z hz ↦ by
    have hzΩ : z ∉ Ω := (hΩ.isOpen.frontier_eq ▸ hz).2
    simp [v_x, boundaryGreenKernel_eq_zero_of_notMem_right _ hzΩ]
  obtain ⟨C_x, hC_x, hlin⟩ :=
    IsC2Domain.exists_linear_boundary_bound_of_harmonicOnNhd hΩ
      (half_pos hr_x) hv_harm hv_cont hv_fr
  obtain ⟨C_gx, hC_gx, hgrad⟩ :=
    IsC2Domain.exists_harmonic_grad_bound_of_eq_zero_frontier hΩ
      (half_pos hr_x) hC_x hv_harm hlin
  refine ⟨r_x / 4, C_x, C_gx, by positivity, hC_x, hC_gx, by linarith, fun z hz ↦ ?_⟩
  have hz2 : z ∈ Metric.boundaryStrip Ω (r_x / 2) :=
    Metric.boundaryStrip_mono_right Ω (by linarith) hz
  have heq_z := hv_nhds_strip z hz2
  refine ⟨?_, ?_⟩
  · rw [← heq_z.self_of_nhds]
    exact (le_abs_self _).trans (hlin z (subset_closure hz.1))
  · rw [← heq_z.fderiv_eq]
    exact hgrad z (Metric.boundaryStrip_mono_right Ω (by linarith) hz)


end PositivityAndInvariance

end TauCeti.PDE
