/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Basic
public import TauCeti.Analysis.PDE.FundamentalSolution.Planar.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import PaperLib.Analysis.SemilinearEllipticSplitting.NewtonianPotential
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.InnerProductSpace.Harmonic.Weyl
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Distribution
import TauCeti.Analysis.PDE.FundamentalSolution.Planar.DistributionalLaplacian
import TauCeti.Analysis.Sobolev.W1p.PreciseRepresentative

/-!
# Interior Calderón–Zygmund, Trudinger, and Morrey Regularity for Weak Poisson Equations

Proves under standard Lean axioms the single-step interior regularity theory for distributional
solutions $u \in L_{\mathrm{loc}}^1(\Omega)$ of Poisson's equation $-\Delta u = f$ on an open
domain $\Omega \subseteq \mathbb{R}^N$ ($N \ge 2$) with $f \in L_{\mathrm{loc}}^r(\Omega)$
($r > 1$):

* **Local Newtonian-potential + harmonic splitting** via Weyl's lemma: on every ball
  $\overline{B_R(x_0)} \subseteq \Omega$, $u = G_N \star (\mathbf{1}_{B_R(x_0)} f) + h$ a.e. on
  $B_R(x_0)$ for a harmonic function $h$ on $B_R(x_0)$ (for $N \ge 3$ via the Euclidean Newtonian
  kernel and for $N = 2$ via the planar logarithmic kernel).
* **Subcritical regime ($1 < r < N / 2$)**: $u \in L_{\mathrm{loc}}^{N r / (N - 2 r)}(\Omega)$ via
  Hardy–Littlewood–Sobolev bounds on the Newtonian potential.
* **Critical regime ($r = N / 2$)**: $u \in L_{\mathrm{loc}}^s(\Omega)$ for every $s \ge 1$ via
  exponent reduction to $1 < r' < N / 2$.
* **Supercritical regime ($r > N / 2$)**: for every $\alpha \in (0, \min(1, 2 - N / r))$, $u$
  admits a representative $u_{\mathrm{rep}}$ (the precise representative of $u$) satisfying an
  $\alpha$-Hölder bound on every compact $K \subseteq \Omega$.

Also provides reusable measure-theoretic, harmonic, and Hölder-gluing lemmas.

## Main declarations

* `PaperLib.Analysis.PDE.memLp_restrict_finset_biUnion`: $L^p$ membership over a finite union of
  sets from $L^p$ membership on each piece.
* `PaperLib.Analysis.PDE.harmonicOnNhd_holder_closedBall`: interior $\alpha$-Hölder bound on a
  concentric closed ball for any harmonic function on an open ball in a finite-dimensional real
  inner product space.
* `PaperLib.Analysis.PDE.exists_holder_bound_isCompact_of_locally_ball_holder`: local-to-compact
  Hölder gluing between normed additive groups.
* `PaperLib.Analysis.PDE.weakPoisson_local_harmonic_decomp_ge_three`,
  `PaperLib.Analysis.PDE.weakPoisson_local_harmonic_decomp_planar`: local Newtonian-potential plus
  harmonic splitting for distributional solutions of $-\Delta u = f$ in dimensions $N \ge 3$ and
  $N = 2$.
* `PaperLib.Analysis.PDE.weakPoisson_interior_subcritical`: subcritical
  $L_{\mathrm{loc}}^{N r / (N - 2 r)}(\Omega)$ regularity for $1 < r < N / 2$.
* `PaperLib.Analysis.PDE.weakPoisson_interior_calderonZygmund_morrey`: unified three-regime
  interior Calderón–Zygmund, Trudinger, and Morrey regularity theorem in dimensions $N \ge 2$.

## References

* A. P. Calderón and A. Zygmund, *On singular integrals*, Amer. J. Math. **78** (1956), no. 2,
  289–309, `doi:10.2307/2372517`.
* D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Classics in Mathematics, Springer, Berlin, 2001, Chapters 4, 7, and 9.
* S. Agmon, *Lectures on Elliptic Boundary Value Problems*, AMS Chelsea Publishing, 2010,
  `doi:10.1090/chel/369`.
-/

public section
noncomputable section

namespace PaperLib.Analysis.PDE

open Filter InnerProductSpace Laplacian _root_.MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped ContDiff Convolution Distributions ENNReal InnerProductSpace NNReal Topology

local notation "ℝ^[" N "]" => EuclideanSpace ℝ (Fin N)

/-! ### Reusable measure-theoretic, harmonic, and Hölder-gluing lemmas -/

/-- If a function belongs to $L^p(\mu|_{U_a})$ for every $a$ in a finite index set $s$, then it
belongs to $L^p(\mu|_{\bigcup_{a \in s} U_a})$. -/
theorem memLp_restrict_finset_biUnion {α ι E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} {f : α → E} {p : ℝ≥0∞} (s : Finset ι) (U : ι → Set α)
    (hU : ∀ a ∈ s, MemLp f p (μ.restrict (U a))) :
    MemLp f p (μ.restrict (⋃ a ∈ s, U a)) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty, Measure.restrict_empty]
    rw [MemLp, eLpNorm_measure_zero]
    exact ENNReal.zero_lt_top
  | @insert a s ha ih =>
    have h1 := hU a (Finset.mem_insert_self a s)
    have h2 := ih fun b hb ↦ hU b (Finset.mem_insert_of_mem hb)
    have hunion : (⋃ b ∈ insert a s, U b) = U a ∪ ⋃ b ∈ s, U b := by
      ext x; simp
    rw [hunion]
    exact (memLp_add_measure.mpr ⟨h1, h2⟩).mono_measure
      (Measure.restrict_union_le (U a) (⋃ b ∈ s, U b))

/-- Every harmonic function on an open ball $B_R(x_0)$ in a finite-dimensional real inner product
space satisfies an $\alpha$-Hölder bound on every strictly smaller concentric closed ball
$\overline{B_{r_1}(x_0)}$ ($0 < r_1 < R$, $0 < \alpha < 1$). -/
theorem harmonicOnNhd_holder_closedBall {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {x₀ : E} {R r₁ α : ℝ} (hr₁ : 0 < r₁) (hr₁R : r₁ < R) (hα0 : 0 < α) (hα1 : α < 1)
    {h : E → ℝ} (hh : HarmonicOnNhd h (ball x₀ R)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ closedBall x₀ r₁, ∀ y ∈ closedBall x₀ r₁,
      |h x - h y| ≤ C * ‖x - y‖ ^ α := by
  have hsub : closedBall x₀ r₁ ⊆ ball x₀ R := closedBall_subset_ball hr₁R
  have h1 : ContDiffOn ℝ 1 h (ball x₀ R) := hh.contDiffOn.of_le (by norm_num)
  have hfd_cont : ContinuousOn (fderiv ℝ h) (closedBall x₀ r₁) :=
    (h1.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).mono hsub
  obtain ⟨M, hM⟩ := (isCompact_closedBall x₀ r₁).exists_bound_of_continuousOn hfd_cont
  let M₀ : ℝ := max M 0
  have hM₀ : 0 ≤ M₀ := le_max_right M 0
  have hlip : ∀ x ∈ closedBall x₀ r₁, ∀ y ∈ closedBall x₀ r₁, |h x - h y| ≤ M₀ * ‖x - y‖ := by
    intro x hx y hy
    have hbound := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := h) (f' := fderiv ℝ h) (s := closedBall x₀ r₁) (C := M₀)
      (fun z hz ↦ ((h1.differentiableOn one_ne_zero z (hsub hz)).differentiableAt
        (isOpen_ball.mem_nhds (hsub hz))).hasFDerivAt.hasFDerivWithinAt)
      (fun z hz ↦ (hM z hz).trans (le_max_left M 0))
      (convex_closedBall x₀ r₁) hy hx
    simpa only [Real.norm_eq_abs] using hbound
  refine ⟨M₀ * (2 * r₁) ^ (1 - α), by positivity, fun x hx y hy ↦ ?_⟩
  rcases eq_or_ne x y with rfl | hne
  · simp [Real.zero_rpow hα0.ne']
  have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hle2r : ‖x - y‖ ≤ 2 * r₁ := by
    have hx' : dist x x₀ ≤ r₁ := mem_closedBall.mp hx
    have hy' : dist y x₀ ≤ r₁ := mem_closedBall.mp hy
    rw [← dist_eq_norm]
    linarith [dist_triangle_right x y x₀]
  have hrpow : ‖x - y‖ ≤ (2 * r₁) ^ (1 - α) * ‖x - y‖ ^ α := by
    calc
      ‖x - y‖ = ‖x - y‖ ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ = ‖x - y‖ ^ ((1 - α) + α) := by congr 1; ring
      _ = ‖x - y‖ ^ (1 - α) * ‖x - y‖ ^ α := Real.rpow_add hpos (1 - α) α
      _ ≤ (2 * r₁) ^ (1 - α) * ‖x - y‖ ^ α :=
        mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow hpos.le hle2r (by linarith)) (Real.rpow_nonneg hpos.le _)
  calc
    |h x - h y| ≤ M₀ * ‖x - y‖ := hlip x hx y hy
    _ ≤ M₀ * ((2 * r₁) ^ (1 - α) * ‖x - y‖ ^ α) := mul_le_mul_of_nonneg_left hrpow hM₀
    _ = M₀ * (2 * r₁) ^ (1 - α) * ‖x - y‖ ^ α := by ring

/-- **Local-to-compact Hölder gluing.** If $f : E \to F$ between normed additive groups is
$\alpha$-Hölder ($\alpha > 0$) on some open ball around every point of a set $\Omega \subseteq E$,
then $f$ is $\alpha$-Hölder on every compact subset $K \subseteq \Omega$. -/
theorem exists_holder_bound_isCompact_of_locally_ball_holder {E F : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup F]
    {Ω : Set E} {α : ℝ} (hα0 : 0 < α) {f : E → F}
    (hloc : ∀ x₀ ∈ Ω, ∃ r > 0, ∃ C ≥ 0,
      ∀ x ∈ ball x₀ r, ∀ y ∈ ball x₀ r, ‖f x - f y‖ ≤ C * ‖x - y‖ ^ α)
    {K : Set E} (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ∀ y ∈ K, ‖f x - f y‖ ≤ C * ‖x - y‖ ^ α := by
  classical
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨0, le_rfl, fun _ hx ↦ hx.elim⟩
  have hcont : ContinuousOn f Ω := by
    intro x₀ hx₀
    obtain ⟨r, hr, C, hC, hCb⟩ := hloc x₀ hx₀
    refine ContinuousAt.continuousWithinAt ?_
    rw [Metric.continuousAt_iff]
    intro ε hε
    have hδ0 : 0 < min (r / 2) ((ε / (C + 1)) ^ (1 / α)) := by
      have : 0 < ε / (C + 1) := div_pos hε (by linarith)
      positivity
    refine ⟨min (r / 2) ((ε / (C + 1)) ^ (1 / α)), hδ0, fun x hx ↦ ?_⟩
    have hxball : x ∈ ball x₀ r := by
      rw [mem_ball]
      exact hx.trans_le ((min_le_left _ _).trans (by linarith))
    have hdist_le : ‖x - x₀‖ ≤ (ε / (C + 1)) ^ (1 / α) := by
      rw [← dist_eq_norm]
      exact hx.le.trans (min_le_right _ _)
    have hpow : ‖x - x₀‖ ^ α ≤ ε / (C + 1) := by
      calc ‖x - x₀‖ ^ α ≤ ((ε / (C + 1)) ^ (1 / α)) ^ α :=
            Real.rpow_le_rpow (norm_nonneg _) hdist_le hα0.le
        _ = (ε / (C + 1)) ^ ((1 / α) * α) :=
            (Real.rpow_mul (div_nonneg hε.le (by linarith)) _ _).symm
        _ = ε / (C + 1) := by
            rw [one_div_mul_cancel hα0.ne', Real.rpow_one]
    rw [dist_eq_norm]
    calc
      ‖f x - f x₀‖ ≤ C * ‖x - x₀‖ ^ α := hCb x hxball x₀ (mem_ball_self hr)
      _ ≤ C * (ε / (C + 1)) := mul_le_mul_of_nonneg_left hpow hC
      _ < (C + 1) * (ε / (C + 1)) :=
        mul_lt_mul_of_pos_right (by linarith) (div_pos hε (by linarith))
      _ = ε := mul_div_cancel₀ ε (by linarith)
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hcont.mono hKΩ)
  let M₀ : ℝ := max M 0
  have hM₀ : 0 ≤ M₀ := le_max_right M 0
  have hK_loc : ∀ x : K, ∃ r > 0, ∃ C ≥ 0,
      ∀ y ∈ ball (x : E) r, ∀ z ∈ ball (x : E) r, ‖f y - f z‖ ≤ C * ‖y - z‖ ^ α :=
    fun x ↦ hloc x.1 (hKΩ x.2)
  choose rad hrad C_pt hC_pt hC_bound using hK_loc
  have hcov : K ⊆ ⋃ x : K, ball (x : E) (rad x / 2) := by
    intro y hy
    exact mem_iUnion.mpr ⟨⟨y, hy⟩, mem_ball_self (half_pos (hrad ⟨y, hy⟩))⟩
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun x : K ↦ ball (x : E) (rad x / 2))
    (fun _ ↦ isOpen_ball) hcov
  have hsne : s.Nonempty := by
    obtain ⟨y, hy⟩ := hKne
    obtain ⟨x, hx, _⟩ := mem_iUnion₂.mp (hs hy)
    exact ⟨x, hx⟩
  let δ : ℝ := s.inf' hsne (fun x ↦ rad x / 2)
  have hδpos : 0 < δ := by
    rw [Finset.lt_inf'_iff]
    intro x _
    exact half_pos (hrad x)
  let C₀ : ℝ := s.sup' hsne C_pt
  have hC₀ : 0 ≤ C₀ := by
    obtain ⟨x, hx⟩ := hsne
    exact (hC_pt x).trans (Finset.le_sup' C_pt hx)
  let C_tot : ℝ := max C₀ (2 * M₀ / δ ^ α)
  have hC_tot : 0 ≤ C_tot := le_max_of_le_left hC₀
  refine ⟨C_tot, hC_tot, fun x hx y hy ↦ ?_⟩
  by_cases hxy : ‖x - y‖ < δ
  · obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.mp (hs hx)
    have hδa : δ ≤ rad a / 2 := Finset.inf'_le (fun b ↦ rad b / 2) ha
    have hxa' : x ∈ ball (a : E) (rad a) :=
      ball_subset_ball (half_le_self (hrad a).le) hxa
    have hya' : y ∈ ball (a : E) (rad a) := by
      rw [mem_ball] at hxa ⊢
      have hdist_xy : dist y x < δ := by rwa [dist_comm, dist_eq_norm]
      linarith [dist_triangle y x a]
    have hCa : C_pt a ≤ C_tot :=
      (Finset.le_sup' C_pt ha).trans (le_max_left _ _)
    calc
      ‖f x - f y‖ ≤ C_pt a * ‖x - y‖ ^ α := hC_bound a x hxa' y hya'
      _ ≤ C_tot * ‖x - y‖ ^ α :=
        mul_le_mul_of_nonneg_right hCa (Real.rpow_nonneg (norm_nonneg _) _)
  · push Not at hxy
    have hδpow : δ ^ α ≤ ‖x - y‖ ^ α := Real.rpow_le_rpow hδpos.le hxy hα0.le
    have hxM : ‖f x‖ ≤ M₀ := (hM x hx).trans (le_max_left M 0)
    have hyM : ‖f y‖ ≤ M₀ := (hM y hy).trans (le_max_left M 0)
    calc
      ‖f x - f y‖ ≤ ‖f x‖ + ‖f y‖ := norm_sub_le _ _
      _ ≤ 2 * M₀ := by linarith
      _ = (2 * M₀ / δ ^ α) * δ ^ α := by
        rw [div_mul_cancel₀ _ (Real.rpow_pos_of_pos hδpos α).ne']
      _ ≤ C_tot * ‖x - y‖ ^ α :=
        mul_le_mul (le_max_right _ _) hδpow (Real.rpow_nonneg hδpos.le _) hC_tot

/-! ### Local Newtonian + harmonic splitting on balls via Weyl's lemma -/

private lemma locallyIntegrableOn_of_compact_memLp {N : ℕ} (Omega : Opens ℝ^[N]) {f : ℝ^[N] → ℝ}
    {r : ℝ} (hr : 1 ≤ r)
    (hf : ∀ K : Set ℝ^[N], IsCompact K → K ⊆ (Omega : Set ℝ^[N]) →
      MemLp f (ENNReal.ofReal r) (volume.restrict K)) :
    LocallyIntegrableOn f (Omega : Set ℝ^[N]) volume := by
  rw [locallyIntegrableOn_iff Omega.isOpen.isLocallyClosed]
  intro K hKΩ hK
  have hfin : IsFiniteMeasure (volume.restrict K) := ⟨by simp [hK.measure_lt_top]⟩
  have hmem1 : MemLp f 1 (volume.restrict K) :=
    (hf K hK hKΩ).mono_exponent (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hr)
  exact memLp_one_iff_integrable.mp hmem1

private lemma indicator_ball_props_of_locallyIntegrableOn {N : ℕ} (Omega : Opens ℝ^[N])
    {f : ℝ^[N] → ℝ} (hf_loc : LocallyIntegrableOn f (Omega : Set ℝ^[N]) volume)
    {x₀ : ℝ^[N]} {R : ℝ} (hB : closedBall x₀ R ⊆ (Omega : Set ℝ^[N])) :
    let g := (ball x₀ R).indicator f
    Integrable g volume ∧ HasCompactSupport g := by
  intro g
  have hint_cb : IntegrableOn f (closedBall x₀ R) volume :=
    hf_loc.integrableOn_compact_subset hB (isCompact_closedBall x₀ R)
  have hint_g : Integrable g volume :=
    (integrable_indicator_iff measurableSet_ball).mpr (hint_cb.mono_set ball_subset_closedBall)
  have hcomp_g : HasCompactSupport g :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x₀ R)
      (Set.support_indicator_subset.trans ball_subset_closedBall)
  exact ⟨hint_g, hcomp_g⟩

private lemma indicator_ball_memLp_of_compact_memLp {N : ℕ} (Omega : Opens ℝ^[N]) {f : ℝ^[N] → ℝ}
    {r : ℝ} (hf : ∀ K : Set ℝ^[N], IsCompact K → K ⊆ (Omega : Set ℝ^[N]) →
      MemLp f (ENNReal.ofReal r) (volume.restrict K))
    {x₀ : ℝ^[N]} {R : ℝ} (hB : closedBall x₀ R ⊆ (Omega : Set ℝ^[N])) :
    MemLp ((ball x₀ R).indicator f) (ENNReal.ofReal r) volume := by
  have hmem_cb : MemLp f (ENNReal.ofReal r) (volume.restrict (closedBall x₀ R)) :=
    hf (closedBall x₀ R) (isCompact_closedBall x₀ R) hB
  have hmem_b : MemLp f (ENNReal.ofReal r) (volume.restrict (ball x₀ R)) :=
    hmem_cb.mono_measure (Measure.restrict_mono ball_subset_closedBall le_rfl)
  exact (memLp_indicator_iff_restrict measurableSet_ball.nullMeasurableSet).mpr hmem_b

/-- **Local Newtonian-potential plus harmonic splitting in dimension $N \ge 3$.** For any locally
integrable distributional solution $u$ of $-\Delta u = f$ on an open set
$\Omega \subseteq \mathbb{R}^N$ ($N \ge 3$) with $f \in L_{\mathrm{loc}}^1(\Omega)$ and any closed
ball $\overline{B_R(x_0)} \subseteq \Omega$, there exists a function $h$ harmonic on $B_R(x_0)$
such that $u = G_N \star (\mathbf{1}_{B_R(x_0)} f) + h$ almost everywhere on $B_R(x_0)$. -/
theorem weakPoisson_local_harmonic_decomp_ge_three {N : ℕ} (hN : 3 ≤ N) (Omega : Opens ℝ^[N])
    {u f : ℝ^[N] → ℝ}
    (hu_loc : LocallyIntegrableOn u (Omega : Set ℝ^[N]) volume)
    (hf_loc : LocallyIntegrableOn f (Omega : Set ℝ^[N]) volume)
    (hpoisson : ∀ φ : 𝓓(Omega, ℝ),
      ∫ x, Δ (φ : ℝ^[N] → ℝ) x * u x = -∫ x, (φ : ℝ^[N] → ℝ) x * f x)
    {x₀ : ℝ^[N]} {R : ℝ} (hB : closedBall x₀ R ⊆ (Omega : Set ℝ^[N])) :
    let g := (ball x₀ R).indicator f
    ∃ h : ℝ^[N] → ℝ, HarmonicOnNhd h (ball x₀ R) ∧
      u =ᵐ[volume.restrict (ball x₀ R)] (newtonianKernel N ⋆ g + h) := by
  intro g
  obtain ⟨hg_int, hg_comp⟩ := indicator_ball_props_of_locallyIntegrableOn Omega hf_loc hB
  let w : ℝ^[N] → ℝ := newtonianKernel N ⋆ g
  let B : Opens ℝ^[N] := ⟨ball x₀ R, isOpen_ball⟩
  have hBΩ : (B : Set ℝ^[N]) ⊆ (Omega : Set ℝ^[N]) := ball_subset_closedBall.trans hB
  have huB : LocallyIntegrableOn u (B : Set ℝ^[N]) volume := hu_loc.mono_set hBΩ
  have hw_loc : LocallyIntegrableOn w (B : Set ℝ^[N]) volume :=
    (locallyIntegrable_convolution_of_hasCompactSupport
      (locallyIntegrable_newtonianKernel N) hg_int hg_comp).locallyIntegrableOn (B : Set ℝ^[N])
  have hwh : WeaklyHarmonicOn volume B (u - w) := by
    rw [weaklyHarmonicOn_iff]
    refine ⟨huB.sub hw_loc, fun φ ↦ ?_⟩
    let φΩ : 𝓓(Omega, ℝ) := ⟨φ, φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset.trans hBΩ⟩
    have hint_u : Integrable (fun x ↦ Δ (φ : ℝ^[N] → ℝ) x * u x) volume := by
      simpa only [TestFunction.laplacianCLM_apply, smul_eq_mul] using
        TestFunction.integrable_smul (LineDeriv.laplacianCLM ℝ ℝ^[N] (𝓓(B, ℝ)) φ) huB
    have hint_w : Integrable (fun x ↦ Δ (φ : ℝ^[N] → ℝ) x * w x) volume := by
      simpa only [TestFunction.laplacianCLM_apply, smul_eq_mul] using
        TestFunction.integrable_smul (LineDeriv.laplacianCLM ℝ ℝ^[N] (𝓓(B, ℝ)) φ) hw_loc
    have hu_eq : ∫ x, Δ (φ : ℝ^[N] → ℝ) x * u x = -∫ x, (φ : ℝ^[N] → ℝ) x * g x := by
      refine (hpoisson φΩ).trans ?_
      congr 1
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      by_cases hx : x ∈ ball x₀ R
      · simp [g, φΩ, hx]
      · simp [φΩ, φ.zero_on_compl hx]
    have hw_eq : ∫ x, Δ (φ : ℝ^[N] → ℝ) x * w x = -∫ x, (φ : ℝ^[N] → ℝ) x * g x :=
      integral_laplacian_mul_newtonianKernel_convolution_of_integrable hN hg_int hg_comp
        (φ.contDiff.of_le (by simp)) φ.hasCompactSupport
    have hsub : (fun x ↦ Δ (φ : ℝ^[N] → ℝ) x • (u x - w x)) =
        fun x ↦ Δ (φ : ℝ^[N] → ℝ) x * u x - Δ (φ : ℝ^[N] → ℝ) x * w x := by
      funext x; simp [smul_eq_mul, mul_sub]
    simp only [Pi.sub_apply]
    rw [hsub, integral_sub hint_u hint_w, hu_eq, hw_eq, sub_self]
  obtain ⟨h, hh, hae⟩ := hwh.exists_harmonicOnNhd_ae_eq
  refine ⟨h, hh, hae.mono fun x hx ↦ ?_⟩
  simp only [Pi.sub_apply, Pi.add_apply] at hx ⊢
  linarith

/-- **Local planar Newtonian-potential plus harmonic splitting in dimension $N = 2$.** For any
locally integrable distributional solution $u$ of $-\Delta u = f$ on an open set
$\Omega \subseteq \mathbb{R}^2$ with $f \in L_{\mathrm{loc}}^1(\Omega)$ and any closed ball
$\overline{B_R(x_0)} \subseteq \Omega$, there exists a function $h$ harmonic on $B_R(x_0)$ such
that $u = w + h$ almost everywhere on $B_R(x_0)$, where $w$ is the pullback of the planar Newtonian
potential $G_2 \star ((\mathbf{1}_{B_R(x_0)} f) \circ e^{-1})$ along the canonical linear isometry
$e : \mathbb{R}^2 \simeq_{\mathrm{li}} \mathbb{C}$. -/
theorem weakPoisson_local_harmonic_decomp_planar (Omega : Opens ℝ^[2])
    {u f : ℝ^[2] → ℝ}
    (hu_loc : LocallyIntegrableOn u (Omega : Set ℝ^[2]) volume)
    (hf_loc : LocallyIntegrableOn f (Omega : Set ℝ^[2]) volume)
    (hpoisson : ∀ φ : 𝓓(Omega, ℝ),
      ∫ x, Δ (φ : ℝ^[2] → ℝ) x * u x = -∫ x, (φ : ℝ^[2] → ℝ) x * f x)
    {x₀ : ℝ^[2]} {R : ℝ} (hB : closedBall x₀ R ⊆ (Omega : Set ℝ^[2])) :
    let e : ℝ^[2] ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm
    let g := (ball x₀ R).indicator f
    let w : ℝ^[2] → ℝ := fun x ↦ (planarNewtonianKernel ⋆ (g ∘ e.symm)) (e x)
    ∃ h : ℝ^[2] → ℝ, HarmonicOnNhd h (ball x₀ R) ∧
      u =ᵐ[volume.restrict (ball x₀ R)] (w + h) := by
  intro e g w
  obtain ⟨hg_int, hg_comp⟩ := indicator_ball_props_of_locallyIntegrableOn Omega hf_loc hB
  have he_mp : MeasurePreserving e volume volume := e.measurePreserving
  have he_emb : MeasurableEmbedding e := e.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  have hgC_int : Integrable (g ∘ e.symm) volume :=
    (e.symm.measurePreserving.integrable_comp_emb
      e.symm.toHomeomorph.toMeasurableEquiv.measurableEmbedding).mpr hg_int
  have hgC_comp : HasCompactSupport (g ∘ e.symm) := hg_comp.comp_homeomorph e.symm.toHomeomorph
  have hwC_loc : LocallyIntegrable (planarNewtonianKernel ⋆ (g ∘ e.symm)) volume :=
    locallyIntegrable_convolution_of_hasCompactSupport
      locallyIntegrable_planarNewtonianKernel hgC_int hgC_comp
  have hw_loc_all : LocallyIntegrable w volume := by
    rw [locallyIntegrable_iff]
    intro K hK
    have hK' : IsCompact (e '' K) := hK.image e.continuous
    have hint' : IntegrableOn (planarNewtonianKernel ⋆ (g ∘ e.symm)) (e '' K) volume :=
      hwC_loc.integrableOn_isCompact hK'
    have hpre : e ⁻¹' (e '' K) = K := Set.preimage_image_eq K e.injective
    have := (he_mp.integrableOn_comp_preimage he_emb).mpr hint'
    rwa [hpre] at this
  let B : Opens ℝ^[2] := ⟨ball x₀ R, isOpen_ball⟩
  have hBΩ : (B : Set ℝ^[2]) ⊆ (Omega : Set ℝ^[2]) := ball_subset_closedBall.trans hB
  have huB : LocallyIntegrableOn u (B : Set ℝ^[2]) volume := hu_loc.mono_set hBΩ
  have hw_loc : LocallyIntegrableOn w (B : Set ℝ^[2]) volume :=
    hw_loc_all.locallyIntegrableOn (B : Set ℝ^[2])
  have hwh : WeaklyHarmonicOn volume B (u - w) := by
    rw [weaklyHarmonicOn_iff]
    refine ⟨huB.sub hw_loc, fun φ ↦ ?_⟩
    let φΩ : 𝓓(Omega, ℝ) := ⟨φ, φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset.trans hBΩ⟩
    have hint_u : Integrable (fun x ↦ Δ (φ : ℝ^[2] → ℝ) x * u x) volume := by
      simpa only [TestFunction.laplacianCLM_apply, smul_eq_mul] using
        TestFunction.integrable_smul (LineDeriv.laplacianCLM ℝ ℝ^[2] (𝓓(B, ℝ)) φ) huB
    have hint_w : Integrable (fun x ↦ Δ (φ : ℝ^[2] → ℝ) x * w x) volume := by
      simpa only [TestFunction.laplacianCLM_apply, smul_eq_mul] using
        TestFunction.integrable_smul (LineDeriv.laplacianCLM ℝ ℝ^[2] (𝓓(B, ℝ)) φ) hw_loc
    have hu_eq : ∫ x, Δ (φ : ℝ^[2] → ℝ) x * u x = -∫ x, (φ : ℝ^[2] → ℝ) x * g x := by
      refine (hpoisson φΩ).trans ?_
      congr 1
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      by_cases hx : x ∈ ball x₀ R
      · simp [g, φΩ, hx]
      · simp [φΩ, φ.zero_on_compl hx]
    let ψ : ℂ → ℝ := (φ : ℝ^[2] → ℝ) ∘ e.symm
    have hψ : ContDiff ℝ 2 ψ := (φ.contDiff.of_le (by simp)).comp e.symm.contDiff
    have hψc : HasCompactSupport ψ := φ.hasCompactSupport.comp_homeomorph e.symm.toHomeomorph
    have hψ_comp : ψ ∘ e = (φ : ℝ^[2] → ℝ) := by
      funext x; simp [ψ]
    have hΔψ : ∀ x : ℝ^[2], Δ (φ : ℝ^[2] → ℝ) x = Δ ψ (e x) := fun x ↦ by
      rw [← hψ_comp]
      exact congrFun (laplacian_comp_linearIsometryEquiv_right e ψ) x
    have hw_eq : ∫ x, Δ (φ : ℝ^[2] → ℝ) x * w x = -∫ x, (φ : ℝ^[2] → ℝ) x * g x := by
      calc
        ∫ x, Δ (φ : ℝ^[2] → ℝ) x * w x
            = ∫ x, Δ ψ (e x) * (planarNewtonianKernel ⋆ (g ∘ e.symm)) (e x) := by
              refine integral_congr_ae (.of_forall fun x ↦ ?_)
              dsimp only
              rw [hΔψ x]
        _ = ∫ z, Δ ψ z * (planarNewtonianKernel ⋆ (g ∘ e.symm)) z :=
              he_mp.integral_comp he_emb
                (fun z ↦ Δ ψ z * (planarNewtonianKernel ⋆ (g ∘ e.symm)) z)
        _ = -∫ z, ψ z * (g ∘ e.symm) z :=
              integral_laplacian_mul_planarNewtonianKernel_convolution_of_integrable
                hgC_int hgC_comp hψ hψc
        _ = -∫ x, ψ (e x) * (g ∘ e.symm) (e x) := by
              rw [he_mp.integral_comp he_emb (fun z ↦ ψ z * (g ∘ e.symm) z)]
        _ = -∫ x, (φ : ℝ^[2] → ℝ) x * g x := by
              congr 1
              refine integral_congr_ae (.of_forall fun x ↦ ?_)
              simp [ψ]
    have hsub : (fun x ↦ Δ (φ : ℝ^[2] → ℝ) x • (u x - w x)) =
        fun x ↦ Δ (φ : ℝ^[2] → ℝ) x * u x - Δ (φ : ℝ^[2] → ℝ) x * w x := by
      funext x; simp [smul_eq_mul, mul_sub]
    simp only [Pi.sub_apply]
    rw [hsub, integral_sub hint_u hint_w, hu_eq, hw_eq, sub_self]
  obtain ⟨h, hh, hae⟩ := hwh.exists_harmonicOnNhd_ae_eq
  refine ⟨h, hh, hae.mono fun x hx ↦ ?_⟩
  simp only [Pi.sub_apply, Pi.add_apply] at hx ⊢
  linarith

/-! ### Interior Calderón–Zygmund, Trudinger, and Morrey regularity for weak Poisson equations -/

/-- **Subcritical interior $L^p$ gain for weak Poisson equations.**
If $u \in L_{\mathrm{loc}}^1(\Omega)$ solves $-\Delta u = f$ distributionally on an open set
$\Omega \subseteq \mathbb{R}^N$ with $f \in L_{\mathrm{loc}}^r(\Omega)$ and $1 < r < N / 2$,
then $u \in L_{\mathrm{loc}}^{N r / (N - 2 r)}(\Omega)$. -/
theorem weakPoisson_interior_subcritical {N : ℕ} (Omega : Opens ℝ^[N]) {u f : ℝ^[N] → ℝ}
    {r : ℝ} (hu_loc : LocallyIntegrableOn u (Omega : Set ℝ^[N]) volume)
    (hpoisson : ∀ φ : 𝓓(Omega, ℝ),
      ∫ x, Δ (φ : ℝ^[N] → ℝ) x * u x = -∫ x, (φ : ℝ^[N] → ℝ) x * f x)
    (hr : 1 < r) (hrN : r < (N : ℝ) / 2)
    (hf : ∀ K : Set ℝ^[N], IsCompact K → K ⊆ (Omega : Set ℝ^[N]) →
      MemLp f (ENNReal.ofReal r) (volume.restrict K))
    (K : Set ℝ^[N]) (hK : IsCompact K) (hKΩ : K ⊆ (Omega : Set ℝ^[N])) :
    MemLp u (ENNReal.ofReal ((N : ℝ) * r / ((N : ℝ) - 2 * r))) (volume.restrict K) := by
  classical
  have hN3 : 3 ≤ N := by
    have : (2 : ℝ) < (N : ℝ) := by linarith
    have : 2 < N := by exact_mod_cast this
    omega
  have hf_loc : LocallyIntegrableOn f (Omega : Set ℝ^[N]) volume :=
    locallyIntegrableOn_of_compact_memLp Omega hr.le hf
  let q : ℝ := (N : ℝ) * r / ((N : ℝ) - 2 * r)
  have hball_memLp : ∀ x : K, ∃ ρ > 0,
      MemLp u (ENNReal.ofReal q) (volume.restrict (ball (x : ℝ^[N]) ρ)) := by
    intro x
    obtain ⟨ε, hε, hεΩ⟩ := Metric.isOpen_iff.mp Omega.isOpen x.1 (hKΩ x.2)
    let ρ : ℝ := ε / 3
    have hρ : 0 < ρ := by dsimp [ρ]; linarith
    have hcb : closedBall x.1 (2 * ρ) ⊆ (Omega : Set ℝ^[N]) :=
      (closedBall_subset_ball (by dsimp [ρ]; linarith)).trans hεΩ
    have hg_memLp : MemLp ((ball x.1 (2 * ρ)).indicator f) (ENNReal.ofReal r) volume :=
      indicator_ball_memLp_of_compact_memLp Omega hf hcb
    obtain ⟨h, hh, hae⟩ :=
      weakPoisson_local_harmonic_decomp_ge_three hN3 Omega hu_loc hf_loc hpoisson hcb
    have hw_memLp : MemLp (newtonianKernel N ⋆ (ball x.1 (2 * ρ)).indicator f)
        (ENNReal.ofReal q) (volume.restrict (ball x.1 ρ)) :=
      (memLp_newtonianKernel_convolution hN3 hr hrN hg_memLp).restrict (ball x.1 ρ)
    have hh_cont : ContinuousOn h (closedBall x.1 ρ) :=
      hh.contDiffOn.continuousOn.mono (closedBall_subset_ball (by linarith))
    obtain ⟨M, hM⟩ := (isCompact_closedBall x.1 ρ).exists_bound_of_continuousOn hh_cont
    have hh_memLp : MemLp h (ENNReal.ofReal q) (volume.restrict (ball x.1 ρ)) := by
      have hfin : IsFiniteMeasure (volume.restrict (ball x.1 ρ)) :=
        ⟨by simp [measure_ball_lt_top]⟩
      refine MemLp.of_bound
        ((hh_cont.mono ball_subset_closedBall).aestronglyMeasurable measurableSet_ball) M ?_
      filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
      exact hM y (ball_subset_closedBall hy)
    have hae' : u =ᵐ[volume.restrict (ball x.1 ρ)]
        (newtonianKernel N ⋆ (ball x.1 (2 * ρ)).indicator f + h) :=
      ae_restrict_of_ae_restrict_of_subset (ball_subset_ball (by linarith)) hae
    exact ⟨ρ, hρ, (hw_memLp.add hh_memLp).ae_eq hae'.symm⟩
  choose ρ hρ hρ_memLp using hball_memLp
  have hcov : K ⊆ ⋃ x : K, ball (x : ℝ^[N]) (ρ x) := by
    intro y hy
    exact mem_iUnion.mpr ⟨⟨y, hy⟩, mem_ball_self (hρ ⟨y, hy⟩)⟩
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun x : K ↦ ball (x : ℝ^[N]) (ρ x))
    (fun _ ↦ isOpen_ball) hcov
  let U : ℝ^[N] → Set ℝ^[N] := fun y ↦
    if hy : y ∈ K then ball y (ρ ⟨y, hy⟩) else ∅
  have hs_sub : K ⊆ ⋃ y ∈ s.image Subtype.val, U y := by
    intro z hz
    obtain ⟨x, hx, hzx⟩ := mem_iUnion₂.mp (hs hz)
    refine mem_iUnion₂.mpr ⟨x.1, Finset.mem_image_of_mem Subtype.val hx, ?_⟩
    simpa [U, x.2] using hzx
  have hU_memLp : ∀ y ∈ s.image Subtype.val,
      MemLp u (ENNReal.ofReal q) (volume.restrict (U y)) := by
    intro y hy
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hy
    simpa [U, x.2] using hρ_memLp x
  exact (memLp_restrict_finset_biUnion (s.image Subtype.val) U hU_memLp).mono_measure
    (Measure.restrict_mono hs_sub le_rfl)

/-- **Interior Calderón–Zygmund, Sobolev, Trudinger, and Morrey regularity for distributional
Poisson solutions.** In dimension $N \ge 2$, let $\Omega \subseteq \mathbb{R}^N$ be open and let
$u \in L_{\mathrm{loc}}^1(\Omega)$ satisfy $\int \Delta \varphi \cdot u = -\int \varphi \cdot f$
for all $\varphi \in \mathcal{D}(\Omega, \mathbb{R})$ with $f \in L_{\mathrm{loc}}^r(\Omega)$
($r > 1$). Then:
1. if $r < N / 2$, then $u \in L_{\mathrm{loc}}^{N r / (N - 2 r)}(\Omega)$;
2. if $r = N / 2$, then $u \in L_{\mathrm{loc}}^s(\Omega)$ for every $s \ge 1$;
3. if $r > N / 2$, then for every $\alpha \in (0, \min(1, 2 - N / r))$, there exists
   $u_{\mathrm{rep}} : \mathbb{R}^N \to \mathbb{R}$ satisfying an $\alpha$-Hölder bound on every
   compact $K \subseteq \Omega$ with $u = u_{\mathrm{rep}}$ almost everywhere on $\Omega$. -/
theorem weakPoisson_interior_calderonZygmund_morrey {N : ℕ} (hN : 2 ≤ N)
    (Omega : Opens ℝ^[N]) {u f : ℝ^[N] → ℝ} {r : ℝ}
    (hu_loc : LocallyIntegrableOn u (Omega : Set ℝ^[N]) volume)
    (hpoisson : ∀ φ : 𝓓(Omega, ℝ),
      ∫ x, Δ (φ : ℝ^[N] → ℝ) x * u x = -∫ x, (φ : ℝ^[N] → ℝ) x * f x)
    (hr : 1 < r)
    (hf : ∀ K : Set ℝ^[N], IsCompact K → K ⊆ (Omega : Set ℝ^[N]) →
      MemLp f (ENNReal.ofReal r) (volume.restrict K)) :
    (r < (N : ℝ) / 2 →
      ∀ K : Set ℝ^[N], IsCompact K → K ⊆ (Omega : Set ℝ^[N]) →
        MemLp u (ENNReal.ofReal ((N : ℝ) * r / ((N : ℝ) - 2 * r))) (volume.restrict K)) ∧
    (r = (N : ℝ) / 2 →
      ∀ s : ℝ, 1 ≤ s → ∀ K : Set ℝ^[N], IsCompact K → K ⊆ (Omega : Set ℝ^[N]) →
        MemLp u (ENNReal.ofReal s) (volume.restrict K)) ∧
    ((N : ℝ) / 2 < r →
      ∀ alpha : ℝ, 0 < alpha → alpha < min 1 (2 - (N : ℝ) / r) →
        ∃ u_rep : ℝ^[N] → ℝ,
          (∀ K : Set ℝ^[N], IsCompact K → K ⊆ (Omega : Set ℝ^[N]) →
            ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ∀ y ∈ K, |u_rep x - u_rep y| ≤ C * ‖x - y‖ ^ alpha) ∧
          u =ᵐ[volume.restrict (Omega : Set ℝ^[N])] u_rep) := by
  refine ⟨fun hrN K hK hKΩ ↦ weakPoisson_interior_subcritical Omega hu_loc hpoisson hr hrN hf K hK
    hKΩ, ?_, ?_⟩
  · -- Critical case: `r = N / 2`.
    intro hrN s hs K hK hKΩ
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    let r' : ℝ := max ((1 + (N : ℝ) / 2) / 2) ((N : ℝ) * s / ((N : ℝ) + 2 * s))
    have hr'1 : 1 < r' := by
      have : 1 < (1 + (N : ℝ) / 2) / 2 := by linarith
      exact this.trans_le (le_max_left _ _)
    have hr'lt : r' < (N : ℝ) / 2 := by
      refine max_lt (by linarith) ?_
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have hf' : ∀ K₁ : Set ℝ^[N], IsCompact K₁ → K₁ ⊆ (Omega : Set ℝ^[N]) →
        MemLp f (ENNReal.ofReal r') (volume.restrict K₁) := by
      intro K₁ hK₁ hK₁Ω
      have hfin : IsFiniteMeasure (volume.restrict K₁) := ⟨by simp [hK₁.measure_lt_top]⟩
      exact (hf K₁ hK₁ hK₁Ω).mono_exponent (ENNReal.ofReal_le_ofReal (by linarith))
    have hsub := weakPoisson_interior_subcritical Omega hu_loc hpoisson hr'1 hr'lt hf' K hK hKΩ
    have hs_le : s ≤ (N : ℝ) * r' / ((N : ℝ) - 2 * r') := by
      rw [le_div_iff₀ (by linarith)]
      have hr's : (N : ℝ) * s / ((N : ℝ) + 2 * s) ≤ r' := le_max_right _ _
      rw [div_le_iff₀ (by positivity)] at hr's
      linarith
    have hfinK : IsFiniteMeasure (volume.restrict K) := ⟨by simp [hK.measure_lt_top]⟩
    exact hsub.mono_exponent (ENNReal.ofReal_le_ofReal hs_le)
  · -- Supercritical case: `r > N / 2`.
    intro hrN alpha hα0 hαmin
    have hα1 : alpha < 1 := lt_of_lt_of_le hαmin (min_le_left _ _)
    have hαr : alpha < 2 - (N : ℝ) / r := lt_of_lt_of_le hαmin (min_le_right _ _)
    let u_rep : ℝ^[N] → ℝ := TauCeti.MeasureTheory.preciseRepresentative volume u
    refine ⟨u_rep, ?_,
      TauCeti.MeasureTheory.ae_eq_restrict_preciseRepresentative Omega.isOpen hu_loc⟩
    let r1 : ℝ := (N : ℝ) / (2 - alpha)
    have hr1_gt : 1 < r1 := by
      dsimp [r1]
      rw [one_lt_div (by linarith)]
      have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      linarith
    have hr1_le : r1 ≤ r := by
      dsimp [r1]
      rw [div_le_iff₀ (by linarith)]
      have h1 : (N : ℝ) / r < 2 - alpha := by linarith
      rw [div_lt_iff₀ (by linarith)] at h1
      linarith
    have hf1 : ∀ K₁ : Set ℝ^[N], IsCompact K₁ → K₁ ⊆ (Omega : Set ℝ^[N]) →
        MemLp f (ENNReal.ofReal r1) (volume.restrict K₁) := by
      intro K₁ hK₁ hK₁Ω
      have hfin : IsFiniteMeasure (volume.restrict K₁) := ⟨by simp [hK₁.measure_lt_top]⟩
      exact (hf K₁ hK₁ hK₁Ω).mono_exponent (ENNReal.ofReal_le_ofReal hr1_le)
    have hf_loc : LocallyIntegrableOn f (Omega : Set ℝ^[N]) volume :=
      locallyIntegrableOn_of_compact_memLp Omega hr.le hf
    have hball_holder : ∀ x₀ ∈ (Omega : Set ℝ^[N]), ∃ R > 0, ∃ C ≥ 0,
        ∀ x ∈ ball x₀ R, ∀ y ∈ ball x₀ R, ‖u_rep x - u_rep y‖ ≤ C * ‖x - y‖ ^ alpha := by
      intro x₀ hx₀
      obtain ⟨ε, hε, hεΩ⟩ := Metric.isOpen_iff.mp Omega.isOpen x₀ hx₀
      let R : ℝ := ε / 3
      have hR : 0 < R := by dsimp [R]; linarith
      have hcb : closedBall x₀ (2 * R) ⊆ (Omega : Set ℝ^[N]) :=
        (closedBall_subset_ball (by dsimp [R]; linarith)).trans hεΩ
      have hBΩ : ball x₀ (2 * R) ⊆ (Omega : Set ℝ^[N]) := ball_subset_closedBall.trans hcb
      have hdecomp : ∃ w h : ℝ^[N] → ℝ,
          (∃ Cw ≥ 0, ∀ x y : ℝ^[N], |w x - w y| ≤ Cw * ‖x - y‖ ^ alpha) ∧
          HarmonicOnNhd h (ball x₀ (2 * R)) ∧
          u =ᵐ[volume.restrict (ball x₀ (2 * R))] (w + h) := by
        rcases (show N = 2 ∨ 3 ≤ N by omega) with rfl | hN3
        · let e : ℝ^[2] ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm
          let g := (ball x₀ (2 * R)).indicator f
          let w : ℝ^[2] → ℝ := fun x ↦ (planarNewtonianKernel ⋆ (g ∘ e.symm)) (e x)
          have hg_memLp : MemLp g (ENNReal.ofReal r1) volume :=
            indicator_ball_memLp_of_compact_memLp Omega hf1 hcb
          obtain ⟨_, hg_comp⟩ := indicator_ball_props_of_locallyIntegrableOn Omega hf_loc hcb
          obtain ⟨h, hh, hae⟩ :=
            weakPoisson_local_harmonic_decomp_planar Omega hu_loc hf_loc hpoisson hcb
          have hgC_memLp : MemLp (g ∘ e.symm) (ENNReal.ofReal (2 / (2 - alpha))) volume := by
            simpa [r1] using hg_memLp.comp_measurePreserving e.symm.measurePreserving
          have hgC_comp : HasCompactSupport (g ∘ e.symm) :=
            hg_comp.comp_homeomorph e.symm.toHomeomorph
          obtain ⟨Cw, hCw, hCw_bound⟩ :=
            exists_holder_bound_planarNewtonianKernel_convolution hα0 hα1 hgC_memLp hgC_comp
          refine ⟨w, h, ⟨Cw, hCw, fun x y ↦ ?_⟩, hh, hae⟩
          have hnorm : ‖e x - e y‖ = ‖x - y‖ := by
            rw [← map_sub, e.norm_map]
          simpa [w, hnorm] using hCw_bound (e x) (e y)
        · let g := (ball x₀ (2 * R)).indicator f
          let w : ℝ^[N] → ℝ := newtonianKernel N ⋆ g
          have hg_memLp : MemLp g (ENNReal.ofReal r1) volume :=
            indicator_ball_memLp_of_compact_memLp Omega hf1 hcb
          obtain ⟨_, hg_comp⟩ := indicator_ball_props_of_locallyIntegrableOn Omega hf_loc hcb
          obtain ⟨h, hh, hae⟩ :=
            weakPoisson_local_harmonic_decomp_ge_three hN3 Omega hu_loc hf_loc hpoisson hcb
          obtain ⟨Cw, hCw, hCw_bound⟩ :=
            exists_holder_bound_newtonianKernel_convolution hN3 hα0 hα1 hg_memLp hg_comp
          exact ⟨w, h, ⟨Cw, hCw, hCw_bound⟩, hh, hae⟩
      obtain ⟨w, h, ⟨Cw, hCw, hCw_bound⟩, hh, hae⟩ := hdecomp
      have hw_cont : Continuous w := by
        rw [Metric.continuous_iff]
        intro y ε₁ hε₁
        refine ⟨(ε₁ / (Cw + 1)) ^ (1 / alpha), by positivity, fun x hx ↦ ?_⟩
        have hpow : ‖x - y‖ ^ alpha < ε₁ / (Cw + 1) := by
          calc ‖x - y‖ ^ alpha < ((ε₁ / (Cw + 1)) ^ (1 / alpha)) ^ alpha :=
                Real.rpow_lt_rpow (norm_nonneg _) (by simpa [dist_eq_norm] using hx) hα0
            _ = ε₁ / (Cw + 1) := by
                rw [← Real.rpow_mul (div_nonneg hε₁.le (by linarith)),
                  one_div_mul_cancel hα0.ne', Real.rpow_one]
        rw [Real.dist_eq]
        calc |w x - w y| ≤ Cw * ‖x - y‖ ^ alpha := hCw_bound x y
          _ ≤ Cw * (ε₁ / (Cw + 1)) := mul_le_mul_of_nonneg_left hpow.le hCw
          _ < (Cw + 1) * (ε₁ / (Cw + 1)) :=
            mul_lt_mul_of_pos_right (by linarith) (div_pos hε₁ (by linarith))
          _ = ε₁ := mul_div_cancel₀ ε₁ (by linarith)
      have heqOn : EqOn u_rep (w + h) (ball x₀ (2 * R)) :=
        TauCeti.MeasureTheory.eqOn_preciseRepresentative_of_continuousOn isOpen_ball
          (hu_loc.mono_set hBΩ) hae (hw_cont.continuousOn.add hh.contDiffOn.continuousOn)
      obtain ⟨Ch, hCh, hCh_bound⟩ :=
        harmonicOnNhd_holder_closedBall hR (by linarith : R < 2 * R) hα0 hα1 hh
      refine ⟨R, hR, Cw + Ch, add_nonneg hCw hCh, fun x hx y hy ↦ ?_⟩
      have hx2 : x ∈ ball x₀ (2 * R) := ball_subset_ball (by linarith) hx
      have hy2 : y ∈ ball x₀ (2 * R) := ball_subset_ball (by linarith) hy
      rw [Real.norm_eq_abs, heqOn hx2, heqOn hy2, Pi.add_apply, Pi.add_apply]
      have hsplit : (w x + h x) - (w y + h y) = (w x - w y) + (h x - h y) := by ring
      rw [hsplit]
      calc
        |(w x - w y) + (h x - h y)| ≤ |w x - w y| + |h x - h y| := abs_add_le _ _
        _ ≤ Cw * ‖x - y‖ ^ alpha + Ch * ‖x - y‖ ^ alpha :=
          add_le_add (hCw_bound x y)
            (hCh_bound x (ball_subset_closedBall hx) y (ball_subset_closedBall hy))
        _ = (Cw + Ch) * ‖x - y‖ ^ alpha := by ring
    intro K hK hKΩ
    obtain ⟨C, hC, hCb⟩ :=
      exists_holder_bound_isCompact_of_locally_ball_holder hα0 hball_holder hK hKΩ
    exact ⟨C, hC, fun x hx y hy ↦ by simpa only [Real.norm_eq_abs] using hCb x hx y hy⟩

/-! ### Non-vacuity witness -/

example :
    ∃ (Omega : Opens ℝ^[3]) (u f : ℝ^[3] → ℝ),
      (Omega : Set ℝ^[3]).Nonempty ∧
      (∀ x ∈ (Omega : Set ℝ^[3]), u x ≠ 0) ∧
      LocallyIntegrableOn u (Omega : Set ℝ^[3]) volume ∧
      (∀ φ : 𝓓(Omega, ℝ),
        ∫ x, Δ (φ : ℝ^[3] → ℝ) x * u x = -∫ x, (φ : ℝ^[3] → ℝ) x * f x) ∧
      (∀ K : Set ℝ^[3], IsCompact K → K ⊆ (Omega : Set ℝ^[3]) →
        MemLp f (ENNReal.ofReal 2) (volume.restrict K)) := by
  refine ⟨⟨ball 0 1, isOpen_ball⟩, fun _ ↦ (1 : ℝ), fun _ ↦ (0 : ℝ),
    ⟨0, mem_ball_self zero_lt_one⟩, fun _ _ ↦ one_ne_zero,
    locallyIntegrableOn_const (1 : ℝ), fun φ ↦ ?_,
    fun K _ _ ↦ MemLp.zero⟩
  have hharm : WeaklyHarmonicOn volume (⟨ball 0 1, isOpen_ball⟩ : Opens ℝ^[3]) (fun _ ↦ (1 : ℝ)) :=
    (harmonicOnNhd_const (1 : ℝ)).weaklyHarmonicOn
  have h0 := (weaklyHarmonicOn_iff.mp hharm).2 φ
  simpa only [smul_eq_mul, mul_zero, integral_zero, neg_zero] using h0

end PaperLib.Analysis.PDE
