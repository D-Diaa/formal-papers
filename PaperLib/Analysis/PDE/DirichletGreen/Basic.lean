module

public import Mathlib.Analysis.Distribution.TestFunction
public import TauCeti.Analysis.PDE.GreenFunction.Ball
public import TauCeti.Analysis.PDE.Perron.Barrier

import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Distribution
import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.DistributionalLaplacian
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian

/-!
# Generalized Dirichlet Green Functions on Bounded Open Sets

For any bounded open subset `U ⊆ ℝⁿ` (`EuclideanSpace ℝ (Fin n)`), Perron's method of subharmonic
lower envelopes constructs the harmonic corrector `h_x(y)` for the pole-shifted Newtonian boundary
datum `z ↦ Φₙ(x - z)` without assuming any geometric regularity of `frontier U`. Subtracting
`h_x(y)` from `Φₙ(x - y)` yields the generalized Dirichlet Green kernel `G_U(x, y)` of the
negative Laplacian `-Δ` on `U`.

This module develops the complete pointwise, distributional, measurability, boundary-regularity,
and unit-ball identification theory of `dirichletGreenCorrector` and `dirichletGreenKernel`:

* **Two-sided Newtonian comparison** (`3 ≤ n`): `0 ≤ dirichletGreenCorrector n U x y`,
  `dirichletGreenCorrector n U x y ≤ newtonianKernel n (x - y)` for `x ≠ y` in `U`, and
  `0 ≤ dirichletGreenKernel n U x y ≤ newtonianKernel n (x - y)` globally, proved by applying the
  subharmonic comparison principle on punctured domains `U \ closedBall x r` with small `r > 0`.
* **Interior harmonicity and distributional Poisson identity**: `dirichletGreenCorrector n U x` is
  harmonic on `U`, `dirichletGreenKernel n U x` is harmonic on `U \ {x}`, and for `3 ≤ n` and any
  compactly supported test function `φ ∈ 𝓓(U, ℝ)`,
  `∫ y, Δ φ y * dirichletGreenKernel n U x y = -φ x`.
* **Pole stability, joint continuity, and joint Borel measurability**: uniform boundary control of
  `|Φₙ(x₁ - z) - Φₙ(x₂ - z)|` on `frontier U` controls
  `|dirichletGreenCorrector n U x₁ y - dirichletGreenCorrector n U x₂ y|` on `U`, implying joint
  continuity of `(x, y) ↦ dirichletGreenCorrector n U x y` on `U ×ˢ U` and joint and separate
  Borel measurability of `dirichletGreenKernel n U`.
* **Regular boundary vanishing and unit-ball identification**: at every Wiener-regular boundary
  point `ξ ∈ frontier U` admitting a barrier (`TauCeti.IsBarrier`), `dirichletGreenKernel n U x`
  tends to `0` within `U`; on the Euclidean unit ball `ball 0 1`, `dirichletGreenKernel` agrees off
  the interior diagonal with the method-of-images kernel `TauCeti.ballGreenKernel`, is strictly
  positive there for `3 ≤ n`, and agrees almost everywhere with `(ball 0 1).indicator` of
  `TauCeti.ballGreenKernel`.

## Main definitions

* `PaperLib.PDE.dirichletGreenCorrector`: Perron harmonic corrector `h_x(y)` on `U`, totalized to
  `0` outside `U ×ˢ U`.
* `PaperLib.PDE.dirichletGreenKernel`: generalized Dirichlet Green kernel `G_U(x, y)` of `-Δ` on
  `U`, totalized to `0` on the diagonal and outside `U ×ˢ U`.

## Main results

* `PaperLib.PDE.zero_mem_perronFamily_newtonianKernel_sub`: `0` lies in the Perron family of
  `z ↦ Φₙ(x - z)` when `3 ≤ n`.
* `PaperLib.PDE.dirichletGreenCorrector_nonneg`,
  `PaperLib.PDE.dirichletGreenCorrector_le_newtonianKernel`: two-sided bounds on the Perron
  corrector for `3 ≤ n`.
* `PaperLib.PDE.dirichletGreenKernel_nonneg`,
  `PaperLib.PDE.dirichletGreenKernel_le_newtonianKernel`,
  `PaperLib.PDE.dirichletGreenKernel_le_inv_mul_norm_rpow`: global nonnegativity and Newtonian
  upper bounds for `dirichletGreenKernel` when `3 ≤ n`.
* `PaperLib.PDE.harmonicOnNhd_dirichletGreenCorrector`,
  `PaperLib.PDE.harmonicOnNhd_dirichletGreenKernel`: interior harmonicity of the corrector on `U`
  and the Green kernel on `U \ {x}`.
* `PaperLib.PDE.integral_laplacian_mul_dirichletGreenKernel`: distributional Poisson equation
  `∫ y, Δ φ y * dirichletGreenKernel n U x y = -φ x` for `φ ∈ 𝓓(U, ℝ)` (`3 ≤ n`).
* `PaperLib.PDE.abs_dirichletGreenCorrector_sub_le`,
  `PaperLib.PDE.abs_dirichletGreenCorrector_sub_le_sSup`: uniform boundary stability of the
  corrector in its pole.
* `PaperLib.PDE.continuousOn_uncurry_dirichletGreenCorrector`: joint continuity of the corrector on
  `U ×ˢ U`.
* `PaperLib.PDE.measurable_uncurry_dirichletGreenCorrector`,
  `PaperLib.PDE.measurable_uncurry_dirichletGreenKernel`,
  `PaperLib.PDE.measurable_dirichletGreenKernel`,
  `PaperLib.PDE.measurable_dirichletGreenKernel_left`: joint and separate Borel measurability.
* `PaperLib.PDE.dirichletGreenCorrector_eq_of_harmonicOnNhd`,
  `PaperLib.PDE.exists_continuousOn_closure_eqOn_dirichletGreenCorrector`,
  `PaperLib.PDE.tendsto_dirichletGreenKernel_nhdsWithin_zero_of_isBarrier`,
  `PaperLib.PDE.tendsto_dirichletGreenKernel_nhdsWithin_zero`: agreement with classical harmonic
  extensions and continuous boundary vanishing at regular boundary points.
* `PaperLib.PDE.dirichletGreenCorrector_ball_eq_ballGreenCorrector`,
  `PaperLib.PDE.dirichletGreenKernel_ball_eq_ballGreenKernel`,
  `PaperLib.PDE.dirichletGreenKernel_ball_pos`,
  `PaperLib.PDE.dirichletGreenKernel_ball_ae_eq_indicator`: unit-ball identification with
  `TauCeti.ballGreenCorrector` and `TauCeti.ballGreenKernel`, strict interior positivity (`3 ≤ n`),
  and almost-everywhere indicator equality.

## References

* David Gilbarg and Neil S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Classics in Mathematics, Springer, Berlin, 2001 (DOI: `10.1007/978-3-642-61798-0`).
* David H. Armitage and Stephen J. Gardiner, *Classical Potential Theory*, Springer Monographs in
  Mathematics, Springer, London, 2001 (DOI: `10.1007/978-1-4471-0233-5`).
-/

public section

noncomputable section

namespace PaperLib.PDE

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set Topology TopologicalSpace
open scoped Distributions RealInnerProductSpace

/-! ### Definitions and Basic Evaluation Lemmas -/

section Defs

/-- The Perron harmonic corrector `h_x(y)` for the Dirichlet Green kernel of `-Δ` on
`U ⊆ EuclideanSpace ℝ (Fin n)`: for `x ∈ U` and `y ∈ U`, the Perron solution at `y` of the
Dirichlet problem on `U` with Newtonian boundary data `z ↦ newtonianKernel n (x - z)`; outside
`U ×ˢ U`, totalized to `0`. -/
def dirichletGreenCorrector (n : ℕ) (U : Set (EuclideanSpace ℝ (Fin n)))
    (x y : EuclideanSpace ℝ (Fin n)) : ℝ := by
  classical
  exact if x ∈ U ∧ y ∈ U then
    TauCeti.perronSolution U (fun z ↦ TauCeti.newtonianKernel n (x - z)) y
  else 0

/-- Defining formula for `PaperLib.PDE.dirichletGreenCorrector`. -/
theorem dirichletGreenCorrector_def (n : ℕ) (U : Set (EuclideanSpace ℝ (Fin n)))
    (x y : EuclideanSpace ℝ (Fin n)) :
    dirichletGreenCorrector n U x y = by
      classical
      exact if x ∈ U ∧ y ∈ U then
        TauCeti.perronSolution U (fun z ↦ TauCeti.newtonianKernel n (x - z)) y
      else 0 := by
  rw [dirichletGreenCorrector]

/-- Inside `U ×ˢ U`, `dirichletGreenCorrector n U x y` agrees with the Perron solution of
`z ↦ newtonianKernel n (x - z)`. -/
theorem dirichletGreenCorrector_of_mem {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) (hy : y ∈ U) :
    dirichletGreenCorrector n U x y =
      TauCeti.perronSolution U (fun z ↦ TauCeti.newtonianKernel n (x - z)) y := by
  simp [dirichletGreenCorrector, hx, hy]

@[simp, grind =]
theorem dirichletGreenCorrector_of_notMem_left {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∉ U) (y : EuclideanSpace ℝ (Fin n)) :
    dirichletGreenCorrector n U x y = 0 := by
  simp [dirichletGreenCorrector, hx]

@[simp, grind =]
theorem dirichletGreenCorrector_of_notMem_right {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    (x : EuclideanSpace ℝ (Fin n)) {y : EuclideanSpace ℝ (Fin n)} (hy : y ∉ U) :
    dirichletGreenCorrector n U x y = 0 := by
  simp [dirichletGreenCorrector, hy]

/-- On the empty domain `∅`, `dirichletGreenCorrector` vanishes identically. -/
@[grind =]
theorem dirichletGreenCorrector_empty (n : ℕ) (x y : EuclideanSpace ℝ (Fin n)) :
    dirichletGreenCorrector n ∅ x y = 0 :=
  dirichletGreenCorrector_of_notMem_left (notMem_empty x) y

/-- The generalized Dirichlet Green kernel `G_U(x, y)` of `-Δ` on `U ⊆ EuclideanSpace ℝ (Fin n)`:
for distinct points `x, y ∈ U`, the Newtonian kernel `newtonianKernel n (x - y)` minus the Perron
harmonic corrector `dirichletGreenCorrector n U x y`; on the diagonal `x = y` and outside `U ×ˢ U`,
totalized to `0`. -/
def dirichletGreenKernel (n : ℕ) (U : Set (EuclideanSpace ℝ (Fin n)))
    (x y : EuclideanSpace ℝ (Fin n)) : ℝ := by
  classical
  exact if x ∈ U ∧ y ∈ U ∧ x ≠ y then
    TauCeti.newtonianKernel n (x - y) - dirichletGreenCorrector n U x y
  else 0

/-- Defining formula for `PaperLib.PDE.dirichletGreenKernel`. -/
theorem dirichletGreenKernel_def (n : ℕ) (U : Set (EuclideanSpace ℝ (Fin n)))
    (x y : EuclideanSpace ℝ (Fin n)) :
    dirichletGreenKernel n U x y = by
      classical
      exact if x ∈ U ∧ y ∈ U ∧ x ≠ y then
        TauCeti.newtonianKernel n (x - y) - dirichletGreenCorrector n U x y
      else 0 := by
  rw [dirichletGreenKernel]

/-- For distinct points `x, y ∈ U`, `dirichletGreenKernel n U x y` equals
`newtonianKernel n (x - y) - dirichletGreenCorrector n U x y`. -/
theorem dirichletGreenKernel_of_mem_of_ne {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) (hy : y ∈ U) (hxy : x ≠ y) :
    dirichletGreenKernel n U x y =
      TauCeti.newtonianKernel n (x - y) - dirichletGreenCorrector n U x y := by
  simp [dirichletGreenKernel, hx, hy, hxy]

@[simp, grind =]
theorem dirichletGreenKernel_self (n : ℕ) (U : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) :
    dirichletGreenKernel n U x x = 0 := by
  simp [dirichletGreenKernel]

@[simp, grind =]
theorem dirichletGreenKernel_of_notMem_left {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∉ U) (y : EuclideanSpace ℝ (Fin n)) :
    dirichletGreenKernel n U x y = 0 := by
  simp [dirichletGreenKernel, hx]

@[simp, grind =]
theorem dirichletGreenKernel_of_notMem_right {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    (x : EuclideanSpace ℝ (Fin n)) {y : EuclideanSpace ℝ (Fin n)} (hy : y ∉ U) :
    dirichletGreenKernel n U x y = 0 := by
  simp [dirichletGreenKernel, hy]

/-- On the empty domain `∅`, `dirichletGreenKernel` vanishes identically. -/
@[grind =]
theorem dirichletGreenKernel_empty (n : ℕ) (x y : EuclideanSpace ℝ (Fin n)) :
    dirichletGreenKernel n ∅ x y = 0 :=
  dirichletGreenKernel_of_notMem_left (notMem_empty x) y

end Defs

/-! ### Frontier Regularity Helpers -/

section Helpers

private lemma nontrivial_euclideanSpace_of_pos {n : ℕ} (hn : 0 < n) :
    Nontrivial (EuclideanSpace ℝ (Fin n)) := by
  apply Module.nontrivial_of_finrank_pos (R := ℝ)
  rwa [finrank_euclideanSpace_fin]

private lemma newtonianKernel_nonneg {n : ℕ} (hn : 3 ≤ n) (z : EuclideanSpace ℝ (Fin n)) :
    0 ≤ TauCeti.newtonianKernel n z := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  · exact (TauCeti.newtonianKernel_pos n hn hz).le

private lemma ne_of_mem_of_mem_frontier {E : Type*} [TopologicalSpace E] {U : Set E}
    (hU : IsOpen U) {x z : E} (hx : x ∈ U) (hz : z ∈ frontier U) : z ≠ x := by
  rintro rfl
  exact (hU.frontier_eq ▸ hz).2 hx

private lemma continuousAt_newtonianKernel_sub_left {n : ℕ} {x z : EuclideanSpace ℝ (Fin n)}
    (hzx : z ≠ x) : ContinuousAt (fun w ↦ TauCeti.newtonianKernel n (x - w)) z := by
  have heq : (fun w ↦ TauCeti.newtonianKernel n (x - w)) =
      fun w ↦ TauCeti.newtonianKernel n (w - x) :=
    funext fun w ↦ TauCeti.newtonianKernel_sub_comm n x w
  rw [heq]
  exact (TauCeti.harmonicAt_newtonianKernel_sub n hzx).1.continuousAt

private lemma continuousOn_frontier_newtonianKernel_sub {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ U) :
    ContinuousOn (fun z ↦ TauCeti.newtonianKernel n (x - z)) (frontier U) := fun _ hz ↦
  (continuousAt_newtonianKernel_sub_left (ne_of_mem_of_mem_frontier hU hx hz)).continuousWithinAt

private lemma isBounded_image_frontier_newtonianKernel_sub {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hb : Bornology.IsBounded U)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) :
    Bornology.IsBounded ((fun z ↦ TauCeti.newtonianKernel n (x - z)) '' frontier U) :=
  ((hb.isCompact_closure.of_isClosed_subset isClosed_frontier
    frontier_subset_closure).image_of_continuousOn
    (continuousOn_frontier_newtonianKernel_sub hU hx)).isBounded

end Helpers

/-! ### Positivity and Two-Sided Newtonian Comparison -/

section Bounds

/-- In dimensions `3 ≤ n`, the identically zero function belongs to the Perron family of the
pole-shifted Newtonian kernel `z ↦ newtonianKernel n (x - z)` on any set `U`. -/
theorem zero_mem_perronFamily_newtonianKernel_sub {n : ℕ} (hn : 3 ≤ n)
    (U : Set (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n)) :
    (0 : EuclideanSpace ℝ (Fin n) → ℝ) ∈
      TauCeti.perronFamily U (fun z ↦ TauCeti.newtonianKernel n (x - z)) :=
  TauCeti.mem_perronFamily.2 ⟨(harmonicOnNhd_const 0).subharmonicOn, continuousOn_const,
    fun z _ ↦ newtonianKernel_nonneg hn (x - z)⟩

/-- In dimensions `3 ≤ n`, the Perron harmonic corrector on a bounded open set `U` is nonnegative
for all `x, y`. -/
theorem dirichletGreenCorrector_nonneg {n : ℕ} (hn : 3 ≤ n)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (x y : EuclideanSpace ℝ (Fin n)) :
    0 ≤ dirichletGreenCorrector n U x y := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanSpace_of_pos (by omega)
  by_cases h : x ∈ U ∧ y ∈ U
  · rw [dirichletGreenCorrector_of_mem h.1 h.2]
    exact TauCeti.le_perronSolution hU hb
      (isBounded_image_frontier_newtonianKernel_sub hU hb h.1).bddAbove
      (zero_mem_perronFamily_newtonianKernel_sub hn U x) (subset_closure h.2)
  · simp [dirichletGreenCorrector_def, h]

/-- In dimensions `3 ≤ n`, for distinct points `x, y` in a bounded open set `U`, the Perron
harmonic corrector `dirichletGreenCorrector n U x y` is bounded above by
`newtonianKernel n (x - y)`. -/
theorem dirichletGreenCorrector_le_newtonianKernel {n : ℕ} (hn : 3 ≤ n)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hb : Bornology.IsBounded U)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) (hy : y ∈ U) (hxy : x ≠ y) :
    dirichletGreenCorrector n U x y ≤ TauCeti.newtonianKernel n (x - y) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanSpace_of_pos (by omega)
  set g : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ TauCeti.newtonianKernel n (x - z)
  rw [dirichletGreenCorrector_of_mem hx hy]
  refine TauCeti.perronSolution_le_of_forall_le
    ⟨0, zero_mem_perronFamily_newtonianKernel_sub hn U x⟩ fun v hv ↦ ?_
  obtain ⟨hv_sub, hv_cont, hv_fr⟩ := TauCeti.mem_perronFamily.1 hv
  -- Continuous competitor `v` is bounded above on the compact closure `closure U` by `M ≥ 1`.
  obtain ⟨M₀, -, hM₀⟩ :=
    (hb.isCompact_closure.image_of_continuousOn hv_cont).isBounded.exists_pos_norm_le
  set M : ℝ := max M₀ 1
  have hM1 : 1 ≤ M := le_max_right M₀ 1
  have hMpos : 0 < M := zero_lt_one.trans_le hM1
  have hvM : ∀ z ∈ closure U, v z ≤ M := fun z hz ↦
    (le_abs_self (v z)).trans ((Real.norm_eq_abs (v z) ▸ hM₀ (v z) (mem_image_of_mem v hz)).trans
      (le_max_left M₀ 1))
  -- Choose a small radius `r > 0` around the pole `x` so `g ≥ M` on `sphere x r`.
  set cₙ : ℝ := ((n : ℝ) * ((n : ℝ) - 2) *
    volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1))⁻¹
  have hnℝ : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hcₙ : 0 < cₙ := by
    refine inv_pos.2 (mul_pos (mul_pos (by linarith) (by linarith)) ?_)
    exact TauCeti.volume_real_unitBall_pos n
  obtain ⟨r₁, hr₁, _⟩ := nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hx)
  have hxy_pos : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
  set r : ℝ := min (min r₁ (‖x - y‖ / 2)) (min 1 (cₙ / M))
  have hr : 0 < r := lt_min (lt_min hr₁ (half_pos hxy_pos)) (lt_min zero_lt_one (div_pos hcₙ hMpos))
  have hr_xy : r < ‖x - y‖ :=
    ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hxy_pos)
  have hr_one : r ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hr_cM : r ≤ cₙ / M := (min_le_right _ _).trans (min_le_right _ _)
  have hM_le_rpow : M ≤ cₙ * r ^ (2 - (n : ℝ)) := by
    have h1 : M ≤ cₙ * r⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hr, mul_comm]
      exact (le_div_iff₀ hMpos).1 hr_cM
    have h2 : r⁻¹ ≤ r ^ (2 - (n : ℝ)) := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_ge hr hr_one (by linarith)
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hcₙ.le)
  -- Apply the subharmonic comparison principle on the punctured open set `W = U \ closedBall x r`.
  set W : Set (EuclideanSpace ℝ (Fin n)) := U \ closedBall x r
  have hW_open : IsOpen W := hU.sdiff isClosed_closedBall
  have hW_bdd : Bornology.IsBounded W := hb.subset sdiff_subset
  have hclW_compl : closure W ⊆ (ball x r)ᶜ :=
    closure_minimal (sdiff_subset_sdiff Subset.rfl ball_subset_closedBall |>.trans
      fun _ hz ↦ hz.2) isOpen_ball.isClosed_compl
  have hclW_ne : ∀ z ∈ closure W, z ≠ x := fun z hz hzx ↦
    hclW_compl hz (hzx ▸ mem_ball_self hr)
  have hg_harm : HarmonicOnNhd g W := fun z hz ↦ by
    have heq : g = fun w ↦ TauCeti.newtonianKernel n (w - x) :=
      funext fun w ↦ TauCeti.newtonianKernel_sub_comm n x w
    rw [heq]
    exact TauCeti.harmonicAt_newtonianKernel_sub n (hclW_ne z (subset_closure hz))
  have hg_cont : ContinuousOn g (closure W) := fun _ hz ↦
    (continuousAt_newtonianKernel_sub_left (hclW_ne _ hz)).continuousWithinAt
  have hyW : y ∈ W := ⟨hy, by
    rw [mem_closedBall, dist_eq_norm, norm_sub_rev]
    exact hr_xy.not_ge⟩
  refine (hv_sub.mono sdiff_subset).le_of_le_frontier hW_open hW_bdd
    (hv_cont.mono (closure_mono sdiff_subset)) hg_harm hg_cont (fun z hz ↦ ?_) y
    (subset_closure hyW)
  obtain ⟨hz_clW, hz_notW⟩ := hW_open.frontier_eq ▸ hz
  have hz_clU : z ∈ closure U := closure_mono sdiff_subset hz_clW
  by_cases hzU : z ∈ U
  · have hz_cb : z ∈ closedBall x r := by
      by_contra hncb
      exact hz_notW ⟨hzU, hncb⟩
    have hnorm : ‖x - z‖ = r := by
      rw [← dist_eq_norm, dist_comm]
      exact le_antisymm (mem_closedBall.1 hz_cb)
        (not_lt.1 (mt mem_ball.2 (hclW_compl hz_clW)))
    calc v z ≤ M := hvM z hz_clU
      _ ≤ cₙ * r ^ (2 - (n : ℝ)) := hM_le_rpow
      _ = g z := by rw [← hnorm, ← TauCeti.newtonianKernel_def]
  · exact hv_fr z (hU.frontier_eq ▸ ⟨hz_clU, hzU⟩)

/-- In dimensions `3 ≤ n`, the generalized Dirichlet Green kernel on a bounded open set `U` is
everywhere nonnegative. -/
theorem dirichletGreenKernel_nonneg {n : ℕ} (hn : 3 ≤ n)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (x y : EuclideanSpace ℝ (Fin n)) :
    0 ≤ dirichletGreenKernel n U x y := by
  by_cases h : x ∈ U ∧ y ∈ U ∧ x ≠ y
  · rw [dirichletGreenKernel_of_mem_of_ne h.1 h.2.1 h.2.2, sub_nonneg]
    exact dirichletGreenCorrector_le_newtonianKernel hn hU hb h.1 h.2.1 h.2.2
  · simp [dirichletGreenKernel_def, h]

/-- In dimensions `3 ≤ n`, the generalized Dirichlet Green kernel on a bounded open set `U` is
everywhere bounded above by the Euclidean Newtonian kernel `newtonianKernel n (x - y)`. -/
theorem dirichletGreenKernel_le_newtonianKernel {n : ℕ} (hn : 3 ≤ n)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (x y : EuclideanSpace ℝ (Fin n)) :
    dirichletGreenKernel n U x y ≤ TauCeti.newtonianKernel n (x - y) := by
  by_cases h : x ∈ U ∧ y ∈ U ∧ x ≠ y
  · rw [dirichletGreenKernel_of_mem_of_ne h.1 h.2.1 h.2.2]
    linarith [dirichletGreenCorrector_nonneg hn hU hb x y]
  · rw [dirichletGreenKernel_def, ite_eq_right_of_eq_false _ _ (eq_false h)]
    exact newtonianKernel_nonneg hn (x - y)

/-- Explicit inverse-norm-power upper bound for `dirichletGreenKernel` on a bounded open set `U` in
dimensions `3 ≤ n`. -/
theorem dirichletGreenKernel_le_inv_mul_norm_rpow {n : ℕ} (hn : 3 ≤ n)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (x y : EuclideanSpace ℝ (Fin n)) :
    dirichletGreenKernel n U x y ≤
      ((n : ℝ) * ((n : ℝ) - 2) *
        volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1))⁻¹ *
        ‖x - y‖ ^ (2 - (n : ℝ)) := by
  rw [← TauCeti.newtonianKernel_def]
  exact dirichletGreenKernel_le_newtonianKernel hn hU hb x y

end Bounds

/-! ### Harmonicity and Distributional Laplacian -/

section HarmonicityAndDistribution

/-- For a pole `x` in a bounded open set `U`, the Perron harmonic corrector
`dirichletGreenCorrector n U x` is harmonic throughout `U`. -/
theorem harmonicOnNhd_dirichletGreenCorrector {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hb : Bornology.IsBounded U)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) :
    HarmonicOnNhd (dirichletGreenCorrector n U x) U := by
  have hgb := isBounded_image_frontier_newtonianKernel_sub hU hb hx
  have hP := TauCeti.harmonicOnNhd_perronSolution hU hb hgb.bddAbove
    (TauCeti.perronFamily_nonempty hgb.bddBelow)
  intro y hy
  refine (harmonicAt_congr_nhds ?_).2 (hP y hy)
  filter_upwards [hU.mem_nhds hy] with z hz
  exact dirichletGreenCorrector_of_mem hx hz

/-- For a pole `x` in a bounded open set `U`, the Dirichlet Green kernel
`dirichletGreenKernel n U x` is harmonic on the punctured open set `U \ {x}`. -/
theorem harmonicOnNhd_dirichletGreenKernel {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hb : Bornology.IsBounded U)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) :
    HarmonicOnNhd (dirichletGreenKernel n U x) (U \ {x}) := by
  have hcorr := harmonicOnNhd_dirichletGreenCorrector hU hb hx
  have hUx_open : IsOpen (U \ {x}) := hU.sdiff isClosed_singleton
  intro y hy
  have hN : HarmonicAt (fun z ↦ TauCeti.newtonianKernel n (z - x)) y :=
    TauCeti.harmonicAt_newtonianKernel_sub n hy.2
  refine (harmonicAt_congr_nhds ?_).2 (hN.sub (hcorr y hy.1))
  filter_upwards [hUx_open.mem_nhds hy] with z hz
  rw [Pi.sub_apply, dirichletGreenKernel_of_mem_of_ne hx hz.1 (Ne.symm hz.2),
    TauCeti.newtonianKernel_sub_comm]

/-- **Distributional Poisson identity for `dirichletGreenKernel`.** In dimensions `3 ≤ n`, for any
bounded open set `U ⊆ EuclideanSpace ℝ (Fin n)`, any pole `x ∈ U`, and any smooth compactly
supported test function `φ` on `U`, pairing `Δ φ` against `dirichletGreenKernel n U x` recovers
`-φ x`. -/
@[simp]
theorem integral_laplacian_mul_dirichletGreenKernel {n : ℕ} (hn : 3 ≤ n)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hb : Bornology.IsBounded U)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U)
    (φ : 𝓓((⟨U, hU⟩ : Opens (EuclideanSpace ℝ (Fin n))), ℝ)) :
    ∫ y, Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) y * dirichletGreenKernel n U x y =
      -(φ : EuclideanSpace ℝ (Fin n) → ℝ) x := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanSpace_of_pos (by omega)
  let Ω : Opens (EuclideanSpace ℝ (Fin n)) := ⟨U, hU⟩
  let ψ := LineDeriv.laplacianCLM ℝ (EuclideanSpace ℝ (Fin n)) _ φ
  have hψ : ∀ y, (ψ : EuclideanSpace ℝ (Fin n) → ℝ) y = Δ (φ : _ → ℝ) y :=
    fun y ↦ TestFunction.laplacianCLM_apply φ y
  have hharm := harmonicOnNhd_dirichletGreenCorrector hU hb hx
  have hc : LocallyIntegrableOn (dirichletGreenCorrector n U x) Ω volume :=
    hharm.contDiffOn.continuousOn.locallyIntegrableOn hU.measurableSet
  have hcint : Integrable (fun y ↦ Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) y *
      dirichletGreenCorrector n U x y) volume := by
    simpa only [← hψ, smul_eq_mul] using ψ.integrable_smul hc
  have hni : Integrable (fun y ↦ Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) y *
      TauCeti.newtonianKernel n (y - x)) volume := by
    let g : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ Δ (φ : _ → ℝ) (y + x)
    have hgcont : Continuous g := by
      have hψcont : Continuous (ψ : EuclideanSpace ℝ (Fin n) → ℝ) := ψ.contDiff.continuous
      have hgeq : g = (ψ : EuclideanSpace ℝ (Fin n) → ℝ) ∘ fun y ↦ y + x :=
        funext fun y ↦ (hψ (y + x)).symm
      rw [hgeq]
      exact hψcont.comp (continuous_id.add continuous_const)
    have hgcpt : HasCompactSupport g := by
      have hgeq : g = (ψ : EuclideanSpace ℝ (Fin n) → ℝ) ∘ Homeomorph.addRight x :=
        funext fun y ↦ (hψ (y + x)).symm
      rw [hgeq]
      exact ψ.hasCompactSupport.comp_homeomorph (Homeomorph.addRight x)
    have hgi : Integrable (fun y ↦ TauCeti.newtonianKernel n y * g y) volume :=
      (TauCeti.locallyIntegrable_newtonianKernel n).integrable_smul_right_of_hasCompactSupport
        hgcont hgcpt
    simpa only [g, sub_add_cancel, mul_comm] using hgi.comp_sub_right x
  have hae : (fun y ↦ Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) y * dirichletGreenKernel n U x y)
      =ᵐ[volume]
      fun y ↦ Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) y * TauCeti.newtonianKernel n (y - x) -
        Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) y * dirichletGreenCorrector n U x y := by
    filter_upwards [volume.ae_ne x] with y hyx
    by_cases hyU : y ∈ U
    · rw [dirichletGreenKernel_of_mem_of_ne hx hyU hyx.symm,
        TauCeti.newtonianKernel_sub_comm, mul_sub]
    · have h0 : Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) y = 0 := by
        rw [← hψ y]
        exact ψ.zero_on_compl hyU
      simp [h0]
  have hcorrector : ∫ y, Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) y *
      dirichletGreenCorrector n U x y = 0 := by
    simpa only [smul_eq_mul] using
      (hharm : HarmonicOnNhd (dirichletGreenCorrector n U x) Ω).integral_laplacian_smul_eq_zero
        (μ := volume) φ
  rw [integral_congr_ae hae, integral_sub hni hcint, hcorrector, sub_zero]
  exact TauCeti.integral_laplacian_mul_newtonianKernel_sub (by omega) (by omega)
    (φ.contDiff.of_le (by norm_num)) φ.hasCompactSupport x

end HarmonicityAndDistribution

/-! ### Pole Stability, Joint Continuity, and Joint Borel Measurability -/

section JointRegularity

private lemma perronSolution_newtonianKernel_le_add {n : ℕ}
    (hnt : Nontrivial (EuclideanSpace ℝ (Fin n)))
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hb : Bornology.IsBounded U)
    {x₁ x₂ y : EuclideanSpace ℝ (Fin n)} (hx₁ : x₁ ∈ U) (hx₂ : x₂ ∈ U) (hy : y ∈ U)
    {ε : ℝ}
    (hfr : ∀ z ∈ frontier U,
      TauCeti.newtonianKernel n (x₁ - z) - TauCeti.newtonianKernel n (x₂ - z) ≤ ε) :
    TauCeti.perronSolution U (fun z ↦ TauCeti.newtonianKernel n (x₁ - z)) y ≤
      TauCeti.perronSolution U (fun z ↦ TauCeti.newtonianKernel n (x₂ - z)) y + ε := by
  have := hnt
  set g₁ : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ TauCeti.newtonianKernel n (x₁ - z)
  set g₂ : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ TauCeti.newtonianKernel n (x₂ - z)
  have hg₁ := isBounded_image_frontier_newtonianKernel_sub hU hb hx₁
  have hg₂ := isBounded_image_frontier_newtonianKernel_sub hU hb hx₂
  refine TauCeti.perronSolution_le_of_forall_le (TauCeti.perronFamily_nonempty hg₁.bddBelow)
    fun v hv ↦ ?_
  obtain ⟨hv_sub, hv_cont, hv_fr⟩ := TauCeti.mem_perronFamily.1 hv
  have hvε : (fun z ↦ v z - ε) ∈ TauCeti.perronFamily U g₂ := by
    refine TauCeti.mem_perronFamily.2
      ⟨hv_sub.sub_harmonicOnNhd (harmonicOnNhd_const ε) hU,
        hv_cont.sub continuousOn_const, fun z hz ↦ ?_⟩
    linarith [hv_fr z hz, hfr z hz]
  have hle := TauCeti.le_perronSolution hU hb hg₂.bddAbove hvε (subset_closure hy)
  linarith

/-- **Uniform boundary stability of `dirichletGreenCorrector`.** If two poles `x₁, x₂ ∈ U` have
boundary Newtonian traces within `ε ≥ 0` on `frontier U`, then their Perron correctors differ by at
most `ε` throughout `U`. -/
theorem abs_dirichletGreenCorrector_sub_le {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hb : Bornology.IsBounded U)
    {x₁ x₂ y : EuclideanSpace ℝ (Fin n)} (hx₁ : x₁ ∈ U) (hx₂ : x₂ ∈ U) (hy : y ∈ U)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hfr : ∀ z ∈ frontier U,
      |TauCeti.newtonianKernel n (x₁ - z) - TauCeti.newtonianKernel n (x₂ - z)| ≤ ε) :
    |dirichletGreenCorrector n U x₁ y - dirichletGreenCorrector n U x₂ y| ≤ ε := by
  rcases subsingleton_or_nontrivial (EuclideanSpace ℝ (Fin n)) with hsub | hnt
  · rw [Subsingleton.elim x₁ x₂, sub_self, abs_zero]
    exact hε
  · rw [dirichletGreenCorrector_of_mem hx₁ hy, dirichletGreenCorrector_of_mem hx₂ hy, abs_le]
    have h₁ := perronSolution_newtonianKernel_le_add (ε := ε) hnt hU hb hx₁ hx₂ hy fun z hz ↦
      (abs_le.1 (hfr z hz)).2
    have h₂ := perronSolution_newtonianKernel_le_add (ε := ε) hnt hU hb hx₂ hx₁ hy fun z hz ↦ by
      linarith [(abs_le.1 (hfr z hz)).1]
    constructor <;> linarith

/-- **Boundary-supremum stability of `dirichletGreenCorrector`.** For poles `x₁, x₂ ∈ U` and
`y ∈ U` in a bounded open set `U`, `|dirichletGreenCorrector n U x₁ y -
dirichletGreenCorrector n U x₂ y|` is bounded by the supremum of
`|newtonianKernel n (x₁ - z) - newtonianKernel n (x₂ - z)|` over `z ∈ frontier U`. -/
theorem abs_dirichletGreenCorrector_sub_le_sSup {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hb : Bornology.IsBounded U)
    {x₁ x₂ y : EuclideanSpace ℝ (Fin n)} (hx₁ : x₁ ∈ U) (hx₂ : x₂ ∈ U) (hy : y ∈ U) :
    |dirichletGreenCorrector n U x₁ y - dirichletGreenCorrector n U x₂ y| ≤
      sSup ((fun z ↦
        |TauCeti.newtonianKernel n (x₁ - z) - TauCeti.newtonianKernel n (x₂ - z)|) ''
          frontier U) := by
  rcases (frontier U).eq_empty_or_nonempty with hfr_emp | hfr_ne
  · rcases subsingleton_or_nontrivial (EuclideanSpace ℝ (Fin n)) with hsub | hnt
    · rw [Subsingleton.elim x₁ x₂, hfr_emp]
      simp
    · have := hnt
      have hcl : IsClosed U := isClosed_of_closure_subset fun z hz ↦ by
        by_contra hzU
        exact notMem_empty z (hfr_emp ▸ hU.frontier_eq ▸ ⟨hz, hzU⟩)
      rcases isClopen_iff.1 ⟨hcl, hU⟩ with rfl | rfl
      · exact (notMem_empty x₁ hx₁).elim
      · exact (NormedSpace.unbounded_univ ℝ (EuclideanSpace ℝ (Fin n)) hb).elim
  · set f : EuclideanSpace ℝ (Fin n) → ℝ :=
      fun z ↦ |TauCeti.newtonianKernel n (x₁ - z) - TauCeti.newtonianKernel n (x₂ - z)|
    have hf_cont : ContinuousOn f (frontier U) :=
      ((continuousOn_frontier_newtonianKernel_sub hU hx₁).sub
        (continuousOn_frontier_newtonianKernel_sub hU hx₂)).abs
    have hbdd : BddAbove (f '' frontier U) :=
      ((hb.isCompact_closure.of_isClosed_subset isClosed_frontier
        frontier_subset_closure).image_of_continuousOn hf_cont).isBounded.bddAbove
    obtain ⟨z₀, hz₀⟩ := hfr_ne
    have hε : 0 ≤ sSup (f '' frontier U) :=
      (abs_nonneg _).trans (le_csSup hbdd (mem_image_of_mem f hz₀))
    exact abs_dirichletGreenCorrector_sub_le hU hb hx₁ hx₂ hy hε
      fun z hz ↦ le_csSup hbdd (mem_image_of_mem f hz)

/-- **Joint continuity of the Perron harmonic corrector.** On any bounded open set `U`, the
uncurried corrector `(x, y) ↦ dirichletGreenCorrector n U x y` is continuous on `U ×ˢ U`. -/
theorem continuousOn_uncurry_dirichletGreenCorrector {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hb : Bornology.IsBounded U) :
    ContinuousOn (Function.uncurry (dirichletGreenCorrector n U)) (U ×ˢ U) := by
  intro p₀ hp₀
  obtain ⟨hx₀, hy₀⟩ := hp₀
  refine ContinuousAt.continuousWithinAt ?_
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨r, hr, hrU⟩ := nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hx₀)
  -- Uniform continuity of `(x, z) ↦ Φₙ(x - z)` on the compact set `closedBall p₀.1 (r / 2) ×ˢ ∂U`.
  set K : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
    closedBall p₀.1 (r / 2) ×ˢ frontier U
  have hK_cpt : IsCompact K := (isCompact_closedBall p₀.1 (r / 2)).prod
    (hb.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure)
  have hK_cont : ContinuousOn (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      TauCeti.newtonianKernel n (q.1 - q.2)) K := by
    refine (TauCeti.harmonicOnNhd_newtonianKernel n).continuousOn.comp
      (continuous_fst.sub continuous_snd).continuousOn fun q hq ↦ ?_
    rw [mem_compl_singleton_iff, sub_ne_zero]
    have hq₁U : q.1 ∈ U := hrU (closedBall_subset_closedBall (by linarith) hq.1)
    exact (ne_of_mem_of_mem_frontier hU hq₁U hq.2).symm
  obtain ⟨δ₁, hδ₁, hδ₁K⟩ :=
    Metric.uniformContinuousOn_iff.1 (hK_cpt.uniformContinuousOn_of_continuous hK_cont)
      (ε / 2) (half_pos hε)
  -- Continuity of `y ↦ h_{x₀}(y)` at `p₀.2 ∈ U`.
  have hcorr_cont : ContinuousAt (dirichletGreenCorrector n U p₀.1) p₀.2 :=
    (harmonicOnNhd_dirichletGreenCorrector hU hb hx₀ p₀.2 hy₀).1.continuousAt
  obtain ⟨δ₂, hδ₂, hδ₂y⟩ := Metric.continuousAt_iff.1 hcorr_cont (ε / 2) (half_pos hε)
  obtain ⟨δ₃, hδ₃, hδ₃U⟩ := Metric.isOpen_iff.1 hU p₀.2 hy₀
  refine ⟨min (min (r / 2) δ₁) (min δ₂ δ₃),
    lt_min (lt_min (half_pos hr) hδ₁) (lt_min hδ₂ hδ₃), fun p hp ↦ ?_⟩
  rw [Prod.dist_eq] at hp
  have hp₁_r : dist p.1 p₀.1 < r / 2 :=
    (le_max_left _ _).trans_lt (hp.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
  have hp₁_δ₁ : dist p.1 p₀.1 < δ₁ :=
    (le_max_left _ _).trans_lt (hp.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
  have hp₂_δ₂ : dist p.2 p₀.2 < δ₂ :=
    (le_max_right _ _).trans_lt (hp.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have hp₂_δ₃ : dist p.2 p₀.2 < δ₃ :=
    (le_max_right _ _).trans_lt (hp.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  have hp₁U : p.1 ∈ U :=
    hrU (closedBall_subset_closedBall (by linarith) (ball_subset_closedBall hp₁_r))
  have hp₂U : p.2 ∈ U := hδ₃U hp₂_δ₃
  have hfr_le : ∀ z ∈ frontier U,
      |TauCeti.newtonianKernel n (p.1 - z) - TauCeti.newtonianKernel n (p₀.1 - z)| ≤ ε / 2 := by
    intro z hz
    have hq₁ : (p.1, z) ∈ K := ⟨ball_subset_closedBall hp₁_r, hz⟩
    have hq₂ : (p₀.1, z) ∈ K := ⟨mem_closedBall_self (by linarith), hz⟩
    have hdist : dist (p.1, z) (p₀.1, z) < δ₁ := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
      exact hp₁_δ₁
    exact (Real.dist_eq _ _ ▸ hδ₁K (p.1, z) hq₁ (p₀.1, z) hq₂ hdist).le
  have hstep₁ := abs_dirichletGreenCorrector_sub_le hU hb hp₁U hx₀ hp₂U (half_pos hε).le hfr_le
  have hstep₂ : |dirichletGreenCorrector n U p₀.1 p.2 - dirichletGreenCorrector n U p₀.1 p₀.2| <
      ε / 2 := Real.dist_eq _ _ ▸ hδ₂y hp₂_δ₂
  rw [Function.uncurry_apply_pair, Function.uncurry_apply_pair, Real.dist_eq]
  calc |dirichletGreenCorrector n U p.1 p.2 - dirichletGreenCorrector n U p₀.1 p₀.2|
      ≤ |dirichletGreenCorrector n U p.1 p.2 - dirichletGreenCorrector n U p₀.1 p.2| +
          |dirichletGreenCorrector n U p₀.1 p.2 - dirichletGreenCorrector n U p₀.1 p₀.2| :=
        abs_sub_le _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt hstep₁ hstep₂
    _ = ε := add_halves ε

/-- Joint Borel measurability of `(x, y) ↦ dirichletGreenCorrector n U x y` on a bounded open set
`U`. -/
theorem measurable_uncurry_dirichletGreenCorrector {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hb : Bornology.IsBounded U) :
    Measurable (Function.uncurry (dirichletGreenCorrector n U)) := by
  classical
  have heq : Function.uncurry (dirichletGreenCorrector n U) =
      (U ×ˢ U).piecewise
        (fun p ↦ TauCeti.perronSolution U (fun z ↦ TauCeti.newtonianKernel n (p.1 - z)) p.2) 0 := by
    ext ⟨x, y⟩
    by_cases h : x ∈ U ∧ y ∈ U
    · have hp : (x, y) ∈ U ×ˢ U := h
      rw [Function.uncurry_apply_pair, dirichletGreenCorrector_of_mem h.1 h.2,
        piecewise_eq_of_mem (U ×ˢ U) _ _ hp]
    · have hp : (x, y) ∉ U ×ˢ U := h
      rw [Function.uncurry_apply_pair, dirichletGreenCorrector_def,
        ite_eq_right_of_eq_false _ _ (eq_false h), piecewise_eq_of_notMem (U ×ˢ U) _ _ hp,
        Pi.zero_apply]
  have hcont : ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        TauCeti.perronSolution U (fun z ↦ TauCeti.newtonianKernel n (p.1 - z)) p.2)
      (U ×ˢ U) :=
    (continuousOn_uncurry_dirichletGreenCorrector hU hb).congr fun p hp ↦
      (dirichletGreenCorrector_of_mem hp.1 hp.2).symm
  rw [heq]
  exact hcont.measurable_piecewise continuousOn_const (hU.prod hU).measurableSet

/-- **Joint Borel measurability of `dirichletGreenKernel`.** On any bounded open set `U`, the
uncurried kernel `(x, y) ↦ dirichletGreenKernel n U x y` is Borel measurable on
`EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)`. -/
theorem measurable_uncurry_dirichletGreenKernel {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hb : Bornology.IsBounded U) :
    Measurable (Function.uncurry (dirichletGreenKernel n U)) := by
  classical
  set S : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
    (U ×ˢ U) ∩ {p | p.1 ≠ p.2}
  have hS_open : IsOpen S := (hU.prod hU).inter (isOpen_ne_fun continuous_fst continuous_snd)
  have heq : Function.uncurry (dirichletGreenKernel n U) =
      S.piecewise
        (fun p ↦ TauCeti.newtonianKernel n (p.1 - p.2) - dirichletGreenCorrector n U p.1 p.2)
        0 := by
    ext ⟨x, y⟩
    have hmem : (x, y) ∈ S ↔ x ∈ U ∧ y ∈ U ∧ x ≠ y := by
      simp [S, and_assoc]
    by_cases h : x ∈ U ∧ y ∈ U ∧ x ≠ y
    · rw [Function.uncurry_apply_pair, dirichletGreenKernel_of_mem_of_ne h.1 h.2.1 h.2.2,
        piecewise_eq_of_mem S _ _ (hmem.2 h)]
    · rw [Function.uncurry_apply_pair, dirichletGreenKernel_def,
        ite_eq_right_of_eq_false _ _ (eq_false h), piecewise_eq_of_notMem S _ _ (hmem.not.2 h),
        Pi.zero_apply]
  have hN_cont : ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        TauCeti.newtonianKernel n (p.1 - p.2)) S :=
    (TauCeti.harmonicOnNhd_newtonianKernel n).continuousOn.comp
      (continuous_fst.sub continuous_snd).continuousOn fun p hp ↦
      mem_compl_singleton_iff.2 (sub_ne_zero.2 hp.2)
  have hcorr_cont : ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        dirichletGreenCorrector n U p.1 p.2) S :=
    (continuousOn_uncurry_dirichletGreenCorrector hU hb).mono inter_subset_left
  rw [heq]
  exact (hN_cont.sub hcorr_cont).measurable_piecewise continuousOn_const hS_open.measurableSet

/-- Borel measurability of `y ↦ dirichletGreenKernel n U x y` for any bounded open set `U` and
`x : EuclideanSpace ℝ (Fin n)`. -/
theorem measurable_dirichletGreenKernel {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (x : EuclideanSpace ℝ (Fin n)) :
    Measurable (dirichletGreenKernel n U x) :=
  (measurable_uncurry_dirichletGreenKernel hU hb).comp
    (Measurable.prodMk (measurable_const (a := x)) measurable_id)

/-- Borel measurability of `x ↦ dirichletGreenKernel n U x y` for any bounded open set `U` and
`y : EuclideanSpace ℝ (Fin n)`. -/
theorem measurable_dirichletGreenKernel_left {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (y : EuclideanSpace ℝ (Fin n)) :
    Measurable (fun x ↦ dirichletGreenKernel n U x y) :=
  (measurable_uncurry_dirichletGreenKernel hU hb).comp
    (Measurable.prodMk measurable_id (measurable_const (a := y)))

end JointRegularity

/-! ### Regular Boundary Vanishing and Unit-Ball Identification -/

section BoundaryAndBall

/-- In positive dimensions (`1 ≤ n`), if `u` is harmonic on a bounded open set `U`, continuous on
`closure U`, and equal to `z ↦ newtonianKernel n (x - z)` on `frontier U` (`x ∈ U`), then
`dirichletGreenCorrector n U x` agrees with `u` throughout `U`. -/
theorem dirichletGreenCorrector_eq_of_harmonicOnNhd {n : ℕ} (hn : 1 ≤ n)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hb : Bornology.IsBounded U)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_harm : HarmonicOnNhd u U) (hu_cont : ContinuousOn u (closure U))
    (hu_fr : EqOn u (fun z ↦ TauCeti.newtonianKernel n (x - z)) (frontier U)) :
    EqOn (dirichletGreenCorrector n U x) u U := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanSpace_of_pos hn
  set g : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ TauCeti.newtonianKernel n (x - z)
  have hgb := isBounded_image_frontier_newtonianKernel_sub hU hb hx
  have hu_mem : u ∈ TauCeti.perronFamily U g :=
    TauCeti.mem_perronFamily.2 ⟨hu_harm.subharmonicOn, hu_cont, fun z hz ↦ (hu_fr hz).le⟩
  intro y hy
  rw [dirichletGreenCorrector_of_mem hx hy]
  refine le_antisymm ?_ (TauCeti.le_perronSolution hU hb hgb.bddAbove hu_mem (subset_closure hy))
  refine TauCeti.perronSolution_le_of_forall_le ⟨u, hu_mem⟩ fun v hv ↦ ?_
  obtain ⟨hv_sub, hv_cont, hv_fr⟩ := TauCeti.mem_perronFamily.1 hv
  exact hv_sub.le_of_le_frontier hU hb hv_cont hu_harm hu_cont
    (fun z hz ↦ (hv_fr z hz).trans_eq (hu_fr hz).symm) y (subset_closure hy)

/-- In positive dimensions (`1 ≤ n`), if every boundary point of a bounded open set `U` admits a
barrier (`TauCeti.IsBarrier`), then for every `x ∈ U` there is a function `u` harmonic on `U` and
continuous on `closure U` with boundary values `z ↦ newtonianKernel n (x - z)` on `frontier U`
that agrees with `dirichletGreenCorrector n U x` on `U`. -/
theorem exists_continuousOn_closure_eqOn_dirichletGreenCorrector {n : ℕ} (hn : 1 ≤ n)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (hreg : ∀ ξ ∈ frontier U, ∃ w, TauCeti.IsBarrier U ξ w)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) :
    ∃ u : EuclideanSpace ℝ (Fin n) → ℝ,
      HarmonicOnNhd u U ∧ ContinuousOn u (closure U) ∧
        EqOn u (fun z ↦ TauCeti.newtonianKernel n (x - z)) (frontier U) ∧
        EqOn (dirichletGreenCorrector n U x) u U := by
  obtain ⟨u, hu_harm, hu_cont, hu_fr⟩ :=
    TauCeti.exists_harmonicOnNhd_continuousOn_closure_eqOn_frontier hU hb hreg
      (continuousOn_frontier_newtonianKernel_sub hU hx)
  exact ⟨u, hu_harm, hu_cont, hu_fr,
    dirichletGreenCorrector_eq_of_harmonicOnNhd hn hU hb hx hu_harm hu_cont hu_fr⟩

/-- **Continuous boundary vanishing at a Wiener-regular boundary point.** If `ξ ∈ frontier U`
admits a barrier relative to the bounded open set `U`, then for every pole `x ∈ U`,
`dirichletGreenKernel n U x` tends to `0` along `𝓝[U] ξ`. -/
theorem tendsto_dirichletGreenKernel_nhdsWithin_zero_of_isBarrier {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hb : Bornology.IsBounded U)
    {x ξ : EuclideanSpace ℝ (Fin n)} {w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hw : TauCeti.IsBarrier U ξ w) (hx : x ∈ U) (hξ : ξ ∈ frontier U) :
    Tendsto (dirichletGreenKernel n U x) (𝓝[U] ξ) (𝓝 0) := by
  have hξx : ξ ≠ x := ne_of_mem_of_mem_frontier hU hx hξ
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := ⟨⟨ξ, x, hξx⟩⟩
  set g : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ TauCeti.newtonianKernel n (x - z)
  have hgb := isBounded_image_frontier_newtonianKernel_sub hU hb hx
  have hgξ : ContinuousAt g ξ := continuousAt_newtonianKernel_sub_left hξx
  have hP : Tendsto (TauCeti.perronSolution U g) (𝓝[U] ξ) (𝓝 (g ξ)) :=
    (TauCeti.tendsto_perronSolution_of_isBarrier hU hb hgb hw
      hgξ.continuousWithinAt).mono_left (nhdsWithin_mono ξ subset_closure)
  have hzero : Tendsto (fun y ↦ g y - TauCeti.perronSolution U g y) (𝓝[U] ξ) (𝓝 0) := by
    simpa only [sub_self] using (hgξ.tendsto.mono_left nhdsWithin_le_nhds).sub hP
  refine hzero.congr' ?_
  have hne_nhds : {x}ᶜ ∈ 𝓝[U] ξ := nhdsWithin_le_nhds (eventually_ne_nhds hξx)
  filter_upwards [self_mem_nhdsWithin, hne_nhds] with y hyU hyx
  rw [dirichletGreenKernel_of_mem_of_ne hx hyU (Ne.symm hyx), dirichletGreenCorrector_of_mem hx hyU]

/-- **Continuous boundary vanishing on a Wiener-regular domain.** If every point of `frontier U`
admits a barrier relative to the bounded open set `U`, then for every pole `x ∈ U` and every
boundary point `ξ ∈ frontier U`, `dirichletGreenKernel n U x` tends to `0` along `𝓝[U] ξ`. -/
theorem tendsto_dirichletGreenKernel_nhdsWithin_zero {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (hreg : ∀ ξ ∈ frontier U, ∃ w, TauCeti.IsBarrier U ξ w)
    {x ξ : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) (hξ : ξ ∈ frontier U) :
    Tendsto (dirichletGreenKernel n U x) (𝓝[U] ξ) (𝓝 0) := by
  obtain ⟨w, hw⟩ := hreg ξ hξ
  exact tendsto_dirichletGreenKernel_nhdsWithin_zero_of_isBarrier hU hb hw hx hξ

/-- **Unit-ball corrector identification.** In positive dimensions (`1 ≤ n`), on the open unit ball
`ball 0 1 ⊆ EuclideanSpace ℝ (Fin n)`, the Perron harmonic corrector
`dirichletGreenCorrector n (ball 0 1) x y` coincides with the method-of-images corrector
`TauCeti.ballGreenCorrector n x y` for all `x, y ∈ ball 0 1`. -/
theorem dirichletGreenCorrector_ball_eq_ballGreenCorrector {n : ℕ} (hn : 1 ≤ n)
    {x y : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1) (hy : y ∈ ball 0 1) :
    dirichletGreenCorrector n (ball 0 1) x y = TauCeti.ballGreenCorrector n x y := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanSpace_of_pos hn
  have hx_norm : ‖x‖ < 1 := by simpa using hx
  have hharm : HarmonicOnNhd (TauCeti.ballGreenCorrector n x) (ball 0 1) :=
    TauCeti.harmonicOnNhd_ballGreenCorrector hx_norm.le
  have hcont : ContinuousOn (TauCeti.ballGreenCorrector n x) (closure (ball 0 1)) := by
    rw [closure_ball (0 : EuclideanSpace ℝ (Fin n)) one_ne_zero]
    intro z hz
    have hz_norm : ‖z‖ ≤ 1 := by simpa using hz
    have hxz : ‖x‖ * ‖z‖ < 1 :=
      (mul_le_of_le_one_right (norm_nonneg x) hz_norm).trans_lt hx_norm
    exact (TauCeti.harmonicAt_ballGreenCorrector
      (TauCeti.norm_sq_mul_norm_sq_sub_two_mul_inner_add_one_pos hxz.ne)).1.continuousAt
      |>.continuousWithinAt
  have hfr : EqOn (TauCeti.ballGreenCorrector n x)
      (fun z ↦ TauCeti.newtonianKernel n (x - z)) (frontier (ball 0 1)) := by
    rw [frontier_ball (0 : EuclideanSpace ℝ (Fin n)) one_ne_zero]
    intro z hz
    have hz_norm : ‖z‖ = 1 := by simpa using hz
    rw [TauCeti.ballGreenCorrector_eq_newtonianKernel_sub_of_norm_eq_one_right x hz_norm,
      TauCeti.newtonianKernel_sub_comm]
  exact dirichletGreenCorrector_eq_of_harmonicOnNhd hn isOpen_ball isBounded_ball hx
    hharm hcont hfr hy

/-- **Unit-ball identification.** On the open unit ball `ball 0 1 ⊆ EuclideanSpace ℝ (Fin n)`, for
any distinct points `x, y ∈ ball 0 1`, the generalized Perron Green kernel
`dirichletGreenKernel n (ball 0 1) x y` coincides with the method-of-images kernel
`TauCeti.ballGreenKernel n x y`. -/
theorem dirichletGreenKernel_ball_eq_ballGreenKernel {n : ℕ}
    {x y : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1) (hy : y ∈ ball 0 1) (hxy : x ≠ y) :
    dirichletGreenKernel n (ball 0 1) x y = TauCeti.ballGreenKernel n x y := by
  have hn : 1 ≤ n := TauCeti.pos_of_ne_euclideanSpace hxy
  rw [dirichletGreenKernel_of_mem_of_ne hx hy hxy,
    dirichletGreenCorrector_ball_eq_ballGreenCorrector hn hx hy,
    TauCeti.ballGreenKernel_def, TauCeti.newtonianKernel_sub_comm]

/-- **Strict positivity on the unit ball.** In dimensions `3 ≤ n`, for distinct points
`x, y ∈ ball 0 1`, `0 < dirichletGreenKernel n (ball 0 1) x y`. -/
theorem dirichletGreenKernel_ball_pos {n : ℕ} (hn : 3 ≤ n)
    {x y : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1) (hy : y ∈ ball 0 1) (hxy : x ≠ y) :
    0 < dirichletGreenKernel n (ball 0 1) x y := by
  rw [dirichletGreenKernel_ball_eq_ballGreenKernel hx hy hxy]
  exact TauCeti.ballGreenKernel_pos (by omega) (by simpa using hx) (by simpa using hy) hxy.symm

/-- In dimensions `3 ≤ n`, for every pole `x ∈ ball 0 1`, `dirichletGreenKernel n (ball 0 1) x`
agrees almost everywhere with respect to Lebesgue volume with
`(ball 0 1).indicator (TauCeti.ballGreenKernel n x)`. -/
theorem dirichletGreenKernel_ball_ae_eq_indicator {n : ℕ} (hn : 3 ≤ n)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1) :
    dirichletGreenKernel n (ball 0 1) x =ᵐ[volume]
      (ball 0 1).indicator (TauCeti.ballGreenKernel n x) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanSpace_of_pos (by omega)
  filter_upwards [volume.ae_ne x] with y hyx
  by_cases hy : y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1
  · rw [dirichletGreenKernel_ball_eq_ballGreenKernel hx hy hyx.symm, indicator_of_mem hy]
  · rw [dirichletGreenKernel_of_notMem_right x hy, indicator_of_notMem hy]

end BoundaryAndBall

end PaperLib.PDE

end
