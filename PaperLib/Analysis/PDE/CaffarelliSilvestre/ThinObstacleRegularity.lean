module

public import PaperLib.Analysis.PDE.CaffarelliSilvestre.ThinObstacle

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import PaperLib.Analysis.PDE.CaffarelliSilvestre.WeightedLiouville
import PaperLib.Meta.Megatheorem

/-!
# Caffarelli–Silvestre Thin Obstacle Regularity, Normal Flux, and Weighted Liouville Theorems

Canonical leaf for the degenerate-elliptic regularity pillars of the Caffarelli–Silvestre extension
operator `L_a u = div (|x_{N+1}|^a ∇ u)` (`-1 < a < 1`), together with their
`@[megatheorem_corollary]` consequences, the weighted Liouville theorem and its Cauchy–Kovalevskaya
upgrade (proved directly under standard Lean axioms via `WeightedLiouville`), and unmarked base
cases and hypothesis-sharpness counterexamples.

## Main results

1. **Canonical megatheorems** (in `PaperLib.Analysis.PDE.CaffarelliSilvestre`):
   - `perronInfimum_regularity`: continuity, global Neumann-tested distributional
     `L_a`-supersolution regularity, and off-coincidence Neumann-tested distributional
     `L_a`-harmonicity of `perronInfimum a ψ` (Caffarelli–Silvestre 2007;
     Caffarelli–Salsa–Silvestre 2008; Heinonen–Kilpeläinen–Martio 1993/2006).
   - `exists_bounded_normal_flux_of_solvesGlobalThinObstacle`: existence of a bounded nonpositive
     one-sided normal-flux density `g` on a compact coincidence set satisfying
     `L_a u = 2 g H^N ⌞ {u(·, 0) = 0}` in the Neumann-tested distributional sense
     (Caffarelli–Salsa–Silvestre 2008, §§2–3 & Theorem 1; Caffarelli–Silvestre 2007, §3;
     Athanasopoulos–Caffarelli–Salsa 2008).
2. **`@[megatheorem_corollary]` consequences** (in `PaperLib.Analysis.PDE.CaffarelliSilvestre`):
   - `solvesThinObstacleZeroAtInfty_perronInfimum`: full zero-at-infinity Perron existence
     theorem combining `perronInfimum_regularity` with Riesz barriers and global minimum
     comparison proved under standard Lean axioms.
   - `exists_riesz_rep_of_solvesGlobalThinObstacle`: surface Riesz-potential matching of `L_a u`
     with surface density `2 * g` (one-sided normal flux `g`), combining
     `exists_bounded_normal_flux_of_solvesGlobalThinObstacle` with `RieszRegularity` theorems
     proved under standard Lean axioms.
3. **Weighted Liouville theorem, base cases, and hypothesis-sharpness counterexamples** (in
   `PaperLib.Analysis.PDE.CaffarelliSilvestre`, proved under standard Lean axioms):
   - `weighted_liouville`: polynomial classification of continuous vertically even entire
     Neumann-tested distributionally `L_a`-harmonic functions of at most polynomial growth
     (Caffarelli–Salsa–Silvestre 2008, Lemma 2.7; Fabes–Kenig–Serapioni 1982, §2).
   - `exists_laHarmonicExt_of_isDistributionalLaHarmonic`: Cauchy–Kovalevskaya degree-`m`
     polynomial upgrade of `weighted_liouville`.
   - `perronInfimum_eq_zero_of_nonpos`: vanishing of `perronInfimum a ψ` for nonpositive thin
     obstacles.
   - `solvesThinObstacleZeroAtInfty_perronInfimum_of_nonpos`: unconditional Perron existence for
     nonpositive thin obstacles.
   - `perronSupersolFamily_const_one_eq_empty`: emptiness of `perronSupersolFamily` for the
     constant obstacle `ψ = 1`.
   - `satisfiesSurfaceMeasureLa_zero_of_zeroCoincidenceSet_eq_empty`: zero-flux representation when
     `zeroCoincidenceSet u = ∅`.
   - `satisfiesSurfaceMeasureLa_pos_flux_counterexample`: positive-flux counterexample when
     `IsNeumannDistributionalLaSupersol` is omitted.
   - `weighted_liouville_dim_zero`: `N = 0` base case of `weighted_liouville`.
   - `weighted_liouville_discontinuous_counterexample`: sharpness of continuity in
     `weighted_liouville`.
   - `weighted_liouville_exp_counterexample`: sharpness of polynomial growth in
     `weighted_liouville`.

## References

- L. Caffarelli and L. Silvestre, *An extension problem related to the fractional Laplacian*,
  Comm. Partial Differential Equations **32** (2007), no. 7–9, 1245–1260,
  DOI: `10.1080/03605300600987306`.
- L. A. Caffarelli, S. Salsa, and L. Silvestre, *Regularity estimates for the solution and the
  free boundary of the obstacle problem for the fractional Laplacian*, Invent. Math. **171**
  (2008), no. 2, 425–461, DOI: `10.1007/s00222-007-0086-6`.
- I. Athanasopoulos, L. A. Caffarelli, and S. Salsa, *The structure of the free boundary for
  lower dimensional obstacle problems*, Amer. J. Math. **130** (2008), no. 2, 485–498,
  DOI: `10.1353/ajm.2008.0016`.
- E. B. Fabes, C. E. Kenig, and R. P. Serapioni, *The local regularity of solutions of degenerate
  elliptic equations*, Comm. Partial Differential Equations **7** (1982), no. 1, 77–116,
  DOI: `10.1080/03605308208820218`.
- J. Heinonen, T. Kilpeläinen, and O. Martio, *Nonlinear Potential Theory of Degenerate Elliptic
  Equations*, Oxford Mathematical Monographs, Oxford Univ. Press, 1993 (Dover reprint, 2006),
  ISBN `0-19-853669-0`.
- L. Silvestre, *Regularity of the obstacle problem for a fractional power of the Laplace
  operator*, Comm. Pure Appl. Math. **60** (2007), no. 1, 67–112, DOI: `10.1002/cpa.20153`.
- L. Caffarelli and S. Salsa, *A Geometric Approach to Free Boundary Problems*, Graduate Studies
  in Mathematics **68**, Amer. Math. Soc., 2005, DOI: `10.1090/gsm/068`.
- A. Petrosyan, H. Shahgholian, and N. Uraltseva, *Regularity of Free Boundaries in Obstacle-Type
  Problems*, Graduate Studies in Mathematics **136**, Amer. Math. Soc., 2012,
  DOI: `10.1090/gsm/136`.
-/

public section

noncomputable section

namespace PaperLib.Analysis.PDE.CaffarelliSilvestre

open Filter Laplacian MeasureTheory Metric Set
open PaperLib.Analysis.PDE (partialDeriv partialDeriv_apply partialDeriv_zero
  laplacian_eq_sum_partialDeriv_of_contDiffAt)
open scoped _root_.ContDiff Topology

/-! ### 1. Canonical Degenerate-Elliptic Regularity Megatheorems -/

/-- **Perron infimum regularity for the Caffarelli–Silvestre thin obstacle problem**
(Caffarelli–Silvestre 2007, *Comm. Partial Differential Equations* **32**, 1245–1260,
DOI: `10.1080/03605300600987306`; Caffarelli–Salsa–Silvestre 2008, *Invent. Math.* **171**, no. 2,
425–461, §2, DOI: `10.1007/s00222-007-0086-6`; Heinonen–Kilpeläinen–Martio 1993/2006, *Nonlinear
Potential Theory of Degenerate Elliptic Equations*, Chs. 3, 6, 9, ISBN `0-19-853669-0`): for
`-1 < a < 1` with `0 < N - 1 + a` and any continuous obstacle `ψ : ℝ^{N+1} → ℝ` whose positive
thin trace `{x' ∈ ℝ^N | 0 < ψ (x', 0)}` is bounded, the Perron infimum `perronInfimum a ψ` is
continuous on `ℝ^{N+1}`, is a global Neumann-tested distributional `L_a`-supersolution, and is
Neumann-tested distributionally `L_a`-harmonic outside the thin coincidence set
`thinCoincidenceSet ψ (perronInfimum a ψ)`. -/
megatheorem perronInfimum_regularity {N : ℕ} {a : ℝ} (ha_gt : -1 < a) (ha_lt : a < 1)
    (hα : 0 < (N : ℝ) - 1 + a) {ψ : EuclideanSpace ℝ (Fin (N + 1)) → ℝ}
    (hψ_cont : Continuous ψ)
    (hψ_bdd : Bornology.IsBounded {x' : EuclideanSpace ℝ (Fin N) | 0 < ψ (thinEmbed x')}) :
    Continuous (perronInfimum a ψ) ∧
      IsNeumannDistributionalLaSupersol a Set.univ (perronInfimum a ψ) ∧
      IsNeumannDistributionalLaHarmonic a (thinCoincidenceSet ψ (perronInfimum a ψ))ᶜ
        (perronInfimum a ψ)

/-- **Bounded normal-flux Euler–Lagrange equation for global thin obstacle solutions**
(Caffarelli–Salsa–Silvestre 2008, *Invent. Math.* **171**, no. 2, 425–461, §§2–3 & Theorem 1,
DOI: `10.1007/s00222-007-0086-6`; Caffarelli–Silvestre 2007, *Comm. Partial Differential
Equations* **32**, 1245–1260, §3, DOI: `10.1080/03605300600987306`;
Athanasopoulos–Caffarelli–Salsa 2008, *Amer. J. Math.* **130**, no. 2, 485–498,
DOI: `10.1353/ajm.2008.0016`, for `a = 0`): for `1 ≤ N` and `-1 < a < 1`, every global solution
`u` of the zero-obstacle Caffarelli–Silvestre thin obstacle problem with compact coincidence set
`zeroCoincidenceSet u` admits a measurable normal-flux density `g : ℝ^N → ℝ` that is nonpositive
and uniformly bounded on `horizontalCoincidenceSet u` and satisfies
`L_a u = 2 g H^N ⌞ (thinEmbed '' horizontalCoincidenceSet u)` in the Neumann-tested distributional
sense on `ℝ^{N+1}`. -/
megatheorem exists_bounded_normal_flux_of_solvesGlobalThinObstacle {N : ℕ} (hN : 1 ≤ N)
    {a : ℝ} (ha_gt : -1 < a) (ha_lt : a < 1) {u : EuclideanSpace ℝ (Fin (N + 1)) → ℝ}
    (hu : SolvesGlobalThinObstacle a u) (hK : IsCompact (zeroCoincidenceSet u)) :
    ∃ (M : ℝ) (g : EuclideanSpace ℝ (Fin N) → ℝ),
      0 ≤ M ∧ Measurable g ∧ (∀ y' ∈ horizontalCoincidenceSet u, g y' ≤ 0 ∧ |g y'| ≤ M) ∧
      SatisfiesNeumannSurfaceMeasureLa a Set.univ u (horizontalCoincidenceSet u)
        (fun y' ↦ 2 * g y')

/-- **Weighted Liouville theorem for vertically even entire `L_a`-harmonic functions**
(Caffarelli–Salsa–Silvestre 2008, *Invent. Math.* **171**, no. 2, 425–461, Lemma 2.7,
DOI: `10.1007/s00222-007-0086-6`; Fabes–Kenig–Serapioni 1982, *Comm. Partial Differential
Equations* **7**, no. 1, 77–116, §2, DOI: `10.1080/03605308208820218`): for `-1 < a < 1` and
arbitrary `N : ℕ`, every continuous vertically even function `w : ℝ^{N+1} → ℝ` of at most
polynomial growth that is globally Neumann-tested distributionally `L_a`-harmonic on `ℝ^{N+1}` is
the evaluation of a multivariate polynomial `p ∈ ℝ[x_1, …, x_{N+1}]`. -/
theorem weighted_liouville {N : ℕ} {a : ℝ} (ha_gt : -1 < a) (ha_lt : a < 1)
    {w : EuclideanSpace ℝ (Fin (N + 1)) → ℝ} (hw_cont : Continuous w)
    (hw_even : IsVerticallyEven w) (hw_growth : HasAtMostPolynomialGrowth w)
    (hw_harm : IsNeumannDistributionalLaHarmonic a Set.univ w) :
    ∃ p : MvPolynomial (Fin (N + 1)) ℝ, w = evalEuclidean p :=
  exists_poly_of_isDistributionalLaHarmonic_of_growth ha_gt ha_lt hw_cont hw_even hw_growth hw_harm

/-! ### 2. Standard Corollaries of the Regularity Megatheorems -/

/-- **Perron existence theorem for the zero-at-infinity thin obstacle problem**: combining
`perronInfimum_regularity` with surface Riesz barriers (`nonempty_perronSupersolFamily`) and the
global minimum principle (`nonneg_of_isDistributionalLaSupersol_of_tendsto_zero`), proved under
standard Lean axioms, yields `SolvesThinObstacleZeroAtInfty a ψ (perronInfimum a ψ)`. -/
@[megatheorem_corollary]
theorem solvesThinObstacleZeroAtInfty_perronInfimum {N : ℕ} {a : ℝ}
    (ha_gt : -1 < a) (ha_lt : a < 1) (hα : 0 < (N : ℝ) - 1 + a)
    {ψ : EuclideanSpace ℝ (Fin (N + 1)) → ℝ} (hψ_cont : Continuous ψ)
    (hψ_bdd : Bornology.IsBounded {x' : EuclideanSpace ℝ (Fin N) | 0 < ψ (thinEmbed x')}) :
    SolvesThinObstacleZeroAtInfty a ψ (perronInfimum a ψ) := by
  obtain ⟨w, hw⟩ := nonempty_perronSupersolFamily ha_gt ha_lt hα hψ_cont hψ_bdd
  obtain ⟨hv_cont, hv_sup, hv_harm⟩ := perronInfimum_regularity ha_gt ha_lt hα hψ_cont hψ_bdd
  have hnn : ∀ v ∈ perronSupersolFamily a ψ, ∀ x, 0 ≤ v x := fun v hv x ↦
    nonneg_of_isDistributionalLaSupersol_of_tendsto_zero ha_gt ha_lt hv.1 hv.2.1 hv.2.2.2.2 x
  exact ⟨hv_cont, le_perronInfimum_thinEmbed ⟨w, hw⟩, isVerticallyEven_perronInfimum a ψ,
    hv_harm, hv_sup, tendsto_perronInfimum_atTop hw hnn⟩

/-- **Weighted Euler–Lagrange surface Riesz representation**: combining
`exists_bounded_normal_flux_of_solvesGlobalThinObstacle` with Riesz-potential continuity and
Neumann-tested distributional surface-measure equations (`RieszRegularity`), proved under standard
Lean axioms, produces an explicit scaling constant `α = (thinRieszFluxConst N a)⁻¹ > 0` whose
surface Riesz potential is continuous and satisfies `SatisfiesNeumannSurfaceMeasureLa` with surface
density `2 * g` (corresponding to one-sided normal flux `g`) across `horizontalCoincidenceSet u`,
matching `L_a u`. -/
@[megatheorem_corollary]
theorem exists_riesz_rep_of_solvesGlobalThinObstacle {N : ℕ} (hN : 1 ≤ N) {a : ℝ}
    (ha_gt : -1 < a) (ha_lt : a < 1) (hα : 0 < (N : ℝ) - 1 + a)
    {u : EuclideanSpace ℝ (Fin (N + 1)) → ℝ} (hu : SolvesGlobalThinObstacle a u)
    (hK : IsCompact (zeroCoincidenceSet u)) :
    ∃ (α M : ℝ) (g : EuclideanSpace ℝ (Fin N) → ℝ),
      0 < α ∧ 0 ≤ M ∧ Measurable g ∧ (∀ y' ∈ horizontalCoincidenceSet u, g y' ≤ 0 ∧ |g y'| ≤ M) ∧
      Continuous (thinRieszPotential N a (horizontalCoincidenceSet u)
        (fun y' ↦ -2 * α * g y')) ∧
      SatisfiesNeumannSurfaceMeasureLa a Set.univ u (horizontalCoincidenceSet u)
        (fun y' ↦ 2 * g y') ∧
      SatisfiesNeumannSurfaceMeasureLa a Set.univ
        (thinRieszPotential N a (horizontalCoincidenceSet u) (fun y' ↦ -2 * α * g y'))
        (horizontalCoincidenceSet u) (fun y' ↦ 2 * g y') := by
  obtain ⟨M, g, hM_nn, hg_meas, hg_bdd, hu_surf⟩ :=
    exists_bounded_normal_flux_of_solvesGlobalThinObstacle hN ha_gt ha_lt hu hK
  have hK'_comp : IsCompact (horizontalCoincidenceSet u) :=
    (isCompact_horizontalCoincidenceSet_iff u).mpr hK
  have hK'_meas : MeasurableSet (horizontalCoincidenceSet u) := hK'_comp.isClosed.measurableSet
  have hK'_bdd : Bornology.IsBounded (horizontalCoincidenceSet u) := hK'_comp.isBounded
  let α : ℝ := (thinRieszFluxConst N a)⁻¹
  have hα_pos : 0 < α := inv_pos.mpr (thinRieszFluxConst_pos hN ha_gt hα)
  have hdens_meas : AEStronglyMeasurable (fun y' ↦ -2 * α * g y')
      (volume.restrict (horizontalCoincidenceSet u)) :=
    (hg_meas.const_mul (-2 * α)).aestronglyMeasurable
  have hdens_bdd : ∀ y' ∈ horizontalCoincidenceSet u, |-2 * α * g y'| ≤ |-2 * α| * M :=
    fun y' hy' ↦ by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hg_bdd y' hy').2 (abs_nonneg _)
  exact ⟨α, M, g, hα_pos, hM_nn, hg_meas, hg_bdd,
    continuous_thinRieszPotential hN ha_lt hα.le hK'_meas hK'_bdd hdens_meas hdens_bdd,
    hu_surf,
    satisfiesSurfaceMeasureLa_thinRieszPotential hN ha_gt hα hK'_meas hK'_bdd
      hg_meas.aestronglyMeasurable fun y' hy' ↦ (hg_bdd y' hy').2⟩

/-- **Weighted Liouville Cauchy–Kovalevskaya degree upgrade** (under standard Lean axioms):
combining `weighted_liouville` with polynomial bridges upgrades any continuous, vertically even,
globally Neumann-tested distributionally `L_a`-harmonic function of growth order `m` (`-1 < a < 1`)
to `laHarmonicExt a q` with `totalDegree ≤ m`. -/
theorem exists_laHarmonicExt_of_isDistributionalLaHarmonic {N : ℕ} {a : ℝ}
    (ha_gt : -1 < a) (ha_lt : a < 1) {m : ℕ}
    {w : EuclideanSpace ℝ (Fin (N + 1)) → ℝ}
    (hw_cont : Continuous w) (hw_even : IsVerticallyEven w)
    (hw_grow : HasGrowthOfOrder m w) (hw_harm : IsNeumannDistributionalLaHarmonic a Set.univ w) :
    ∃ p : MvPolynomial (Fin (N + 1)) ℝ,
      w = evalEuclidean p ∧ IsVerticallyEvenPoly p ∧ laPolyOp a p = 0 ∧
        p = laHarmonicExt a (restrictHorizontalPoly p) ∧ p.totalDegree ≤ m := by
  obtain ⟨p, rfl⟩ := weighted_liouville ha_gt ha_lt hw_cont hw_even
    hw_grow.hasAtMostPolynomialGrowth hw_harm
  have hp_even : IsVerticallyEvenPoly p := (isVerticallyEven_evalEuclidean_iff p).mp hw_even
  have hp_la : laPolyOp a p = 0 :=
    (isDistributionalLaHarmonic_evalEuclidean_iff ha_gt hp_even).mp hw_harm
  exact ⟨p, rfl, hp_even, hp_la, eq_laHarmonicExt_of_laPolyOp_eq_zero ha_gt hp_even hp_la,
    hasGrowthOfOrder_evalEuclidean_iff.mp hw_grow⟩

/-! ### 3. Base Cases and Hypothesis-Sharpness Counterexamples (under standard Lean axioms) -/

/-- **Base case (under standard Lean axioms) of `perronInfimum_regularity` (nonpositive
obstacle)**: when `-1 < a < 1` and `ψ (x', 0) ≤ 0` everywhere on `ℝ^N`, `perronInfimum a ψ`
vanishes identically on `ℝ^{N+1}`. -/
theorem perronInfimum_eq_zero_of_nonpos {N : ℕ} {a : ℝ} (ha_gt : -1 < a) (ha_lt : a < 1)
    {ψ : EuclideanSpace ℝ (Fin (N + 1)) → ℝ} (hψ : ∀ x', ψ (thinEmbed x') ≤ 0) :
    perronInfimum a ψ = 0 := by
  have h0 : (0 : EuclideanSpace ℝ (Fin (N + 1)) → ℝ) ∈ perronSupersolFamily a ψ :=
    zero_mem_perronSupersolFamily_of_nonpos a hψ
  have hnn : ∀ v ∈ perronSupersolFamily a ψ, ∀ x, 0 ≤ v x := fun v hv x ↦
    nonneg_of_isDistributionalLaSupersol_of_tendsto_zero ha_gt ha_lt hv.1 hv.2.1 hv.2.2.2.2 x
  ext x
  exact le_antisymm (perronInfimum_le_of_mem h0 fun v hv ↦ hnn v hv x)
    (perronInfimum_nonneg_of_forall_nonneg ⟨0, h0⟩ hnn x)

/-- **Base case (under standard Lean axioms) of Perron existence (nonpositive obstacle)**: when
`-1 < a < 1` and `ψ (x', 0) ≤ 0` everywhere on `ℝ^N`, `perronInfimum a ψ` solves
`SolvesThinObstacleZeroAtInfty a ψ` unconditionally under standard Lean axioms without requiring
`0 < N - 1 + a` or `perronInfimum_regularity`. -/
theorem solvesThinObstacleZeroAtInfty_perronInfimum_of_nonpos {N : ℕ} {a : ℝ}
    (ha_gt : -1 < a) (ha_lt : a < 1) {ψ : EuclideanSpace ℝ (Fin (N + 1)) → ℝ}
    (hψ : ∀ x', ψ (thinEmbed x') ≤ 0) :
    SolvesThinObstacleZeroAtInfty a ψ (perronInfimum a ψ) := by
  rw [perronInfimum_eq_zero_of_nonpos ha_gt ha_lt hψ]
  exact ⟨continuous_const, hψ, isVerticallyEven_zero,
    isNeumannDistributionalLaHarmonic_zero a (thinCoincidenceSet ψ 0)ᶜ,
    (isNeumannDistributionalLaHarmonic_zero a Set.univ).isNeumannDistributionalLaSupersol,
    tendsto_const_nhds⟩

/-- **Sharpness of bounded positive trace in `perronInfimum_regularity`**: for `1 ≤ N` and any
`a : ℝ`, the constant positive obstacle `ψ = 1` is continuous on `ℝ^{N+1}` with unbounded positive
thin trace `Set.univ`, and `perronSupersolFamily a (fun _ ↦ 1)` is empty (so `perronInfimum`
collapses to the junk value `sInf ∅ = 0 < 1`, violating the obstacle constraint). -/
theorem perronSupersolFamily_const_one_eq_empty {N : ℕ} (hN : 1 ≤ N) (a : ℝ) :
    perronSupersolFamily a (fun _ : EuclideanSpace ℝ (Fin (N + 1)) ↦ (1 : ℝ)) = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro v hv
  let e₀ : EuclideanSpace ℝ (Fin N) := EuclideanSpace.single ⟨0, hN⟩ 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have hnorm_ray : Tendsto (fun t : ℝ ↦ ‖thinEmbed (t • e₀)‖) atTop atTop := by
    have heq : (fun t : ℝ ↦ ‖thinEmbed (t • e₀)‖) = fun t : ℝ ↦ |t| := funext fun t ↦ by
      rw [norm_thinEmbed, norm_smul, Real.norm_eq_abs, he₀_norm, mul_one]
    rw [heq]; exact tendsto_abs_atTop_atTop
  have hlim : Tendsto (fun t : ℝ ↦ v (thinEmbed (t • e₀))) atTop (𝓝 0) :=
    hv.2.2.2.2.comp (Filter.tendsto_comap_iff.mpr hnorm_ray)
  obtain ⟨t, ht⟩ := (hlim.eventually (gt_mem_nhds zero_lt_one)).exists
  linarith [hv.2.2.2.1 (t • e₀)]

/-- **Base case (under standard Lean axioms) of
`exists_bounded_normal_flux_of_solvesGlobalThinObstacle` (empty coincidence set)**: when
`zeroCoincidenceSet u = ∅`, any global thin obstacle solution `u` satisfies
`SatisfiesNeumannSurfaceMeasureLa a Set.univ u (horizontalCoincidenceSet u) 0` unconditionally
under standard Lean axioms with `M = 0` and `g = 0`. -/
theorem satisfiesSurfaceMeasureLa_zero_of_zeroCoincidenceSet_eq_empty {N : ℕ} {a : ℝ}
    {u : EuclideanSpace ℝ (Fin (N + 1)) → ℝ} (hu : SolvesGlobalThinObstacle a u)
    (hK : zeroCoincidenceSet u = ∅) :
    SatisfiesNeumannSurfaceMeasureLa a Set.univ u (horizontalCoincidenceSet u) 0 := by
  have hK' : horizontalCoincidenceSet u = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro x' hx'
    have hmem : thinEmbed x' ∈ zeroCoincidenceSet u :=
      ⟨hx', verticalCoord_thinEmbed x'⟩
    rw [hK] at hmem; exact hmem
  have hcompl : (zeroCoincidenceSet u)ᶜ = Set.univ := by rw [hK, compl_empty]
  have hharm : IsNeumannDistributionalLaHarmonic a Set.univ u := hcompl ▸ hu.2.2.2.1
  intro φ hφ
  obtain ⟨hint, hz⟩ := hharm φ hφ
  rw [hK']
  exact ⟨hint, integrableOn_empty, by simp [hz]⟩

/-- **Sharpness of the supersolution sign in
`exists_bounded_normal_flux_of_solvesGlobalThinObstacle`**: for `1 ≤ N`, `-1 < a < 1`, and
`0 < N - 1 + a`, the negative-density surface Riesz potential on `closedBall 0 1 ⊆ ℝ^N` is
continuous, vertically even, and vanishes at infinity, yet has strictly positive surface-flux
density `2` (one-sided normal flux `1 > 0`) because it violates
`IsNeumannDistributionalLaSupersol`. -/
theorem satisfiesSurfaceMeasureLa_pos_flux_counterexample {N : ℕ} (hN : 1 ≤ N) {a : ℝ}
    (ha_gt : -1 < a) (ha_lt : a < 1) (hα : 0 < (N : ℝ) - 1 + a) :
    ∃ u : EuclideanSpace ℝ (Fin (N + 1)) → ℝ,
      Continuous u ∧ IsVerticallyEven u ∧
      Tendsto u (Filter.comap norm atTop) (𝓝 0) ∧
      SatisfiesNeumannSurfaceMeasureLa a Set.univ u (closedBall 0 1) (fun _ ↦ (2 : ℝ)) ∧
      ¬ IsNeumannDistributionalLaSupersol a Set.univ u := by
  let K : Set (EuclideanSpace ℝ (Fin N)) := closedBall 0 1
  let c : ℝ := -2 * (thinRieszFluxConst N a)⁻¹
  let u : EuclideanSpace ℝ (Fin (N + 1)) → ℝ := thinRieszPotential N a K (fun _ ↦ c)
  have hflux_pos : 0 < thinRieszFluxConst N a := thinRieszFluxConst_pos hN ha_gt hα
  have hK_meas : MeasurableSet K := isClosed_closedBall.measurableSet
  have hK_bdd : Bornology.IsBounded K := isBounded_closedBall
  have hu_cont : Continuous u :=
    continuous_thinRieszPotential hN ha_lt hα.le hK_meas hK_bdd
      aestronglyMeasurable_const (fun _ _ ↦ le_refl |c|)
  have hu_even : IsVerticallyEven u := thinRieszPotential_isVerticallyEven N a K (fun _ ↦ c)
  have hu_lim : Tendsto u (Filter.comap norm atTop) (𝓝 0) :=
    tendsto_thinRieszPotential_atTop hK_meas subset_rfl aestronglyMeasurable_const
      (fun _ _ ↦ le_refl |c|) hα
  have hu_surf : SatisfiesNeumannSurfaceMeasureLa a Set.univ u K (fun _ ↦ (2 : ℝ)) := by
    have hraw := satisfiesSurfaceMeasureLa_thinRieszPotential (g := fun _ ↦ (1 : ℝ)) (M := 1)
      hN ha_gt hα hK_meas hK_bdd aestronglyMeasurable_const (fun _ _ ↦ by norm_num)
    simpa only [mul_one] using hraw
  refine ⟨u, hu_cont, hu_even, hu_lim, hu_surf, fun hu_sup ↦ ?_⟩
  have hnn : 0 ≤ u 0 :=
    nonneg_of_isDistributionalLaSupersol_of_tendsto_zero ha_gt ha_lt hu_cont hu_sup hu_lim 0
  have hc_neg : c < 0 := by
    dsimp [c]; linarith [inv_pos.mpr hflux_pos]
  have hu0_eq : u 0 = c * thinRieszPotential N a K (fun _ ↦ (1 : ℝ)) (thinEmbed 0) := by
    simp only [u, thinEmbed_zero, thinRieszPotential_def, one_mul, integral_const_mul]
  obtain ⟨γ, hγ_pos, hγ_le⟩ := exists_pos_le_thinRieszPotential_const_thinEmbed
    (Ω := ball 0 1) isOpen_ball ⟨0, mem_ball_self zero_lt_one⟩ ball_subset_closedBall
    ha_lt hα.le 1
  have hpos_one : 0 < thinRieszPotential N a K (fun _ ↦ (1 : ℝ)) (thinEmbed 0) := by
    have h1 : 1 ≤ γ * thinRieszPotential N a (ball 0 1) (fun _ ↦ (1 : ℝ)) (thinEmbed 0) := by
      simpa only [thinRieszPotential_def, integral_const_mul, one_mul] using
        hγ_le 0 (mem_closedBall_self zero_le_one)
    have hpos_ball : 0 < thinRieszPotential N a (ball 0 1) (fun _ ↦ (1 : ℝ)) (thinEmbed 0) :=
      by nlinarith
    have hmono : thinRieszPotential N a (ball 0 1) (fun _ ↦ (1 : ℝ)) (thinEmbed 0) ≤
        thinRieszPotential N a K (fun _ ↦ (1 : ℝ)) (thinEmbed 0) := by
      by_cases hintK : IntegrableOn (fun y' ↦ thinRieszKernel N a (thinEmbed 0) y') K volume
      · simpa only [thinRieszPotential_def, one_mul] using
          setIntegral_mono_set hintK
            (Eventually.of_forall fun y' ↦ thinRieszKernel_nonneg N a (thinEmbed 0) y')
            (Eventually.of_forall fun _ h ↦ ball_subset_closedBall h)
      · exfalso
        have hint_ball : IntegrableOn (fun y' ↦ thinRieszKernel N a (thinEmbed 0) y') (ball 0 1)
            volume := by
          by_contra hni
          rw [thinRieszPotential_def] at hpos_ball
          simp only [one_mul] at hpos_ball
          rw [integral_undef hni] at hpos_ball
          exact lt_irrefl 0 hpos_ball
        have hker0_meas : Measurable (fun y' : EuclideanSpace ℝ (Fin N) ↦
            thinRieszKernel N a (thinEmbed 0) y') := by
          have heq : (fun y' : EuclideanSpace ℝ (Fin N) ↦
              thinRieszKernel N a (thinEmbed 0) y') =
              fun y' ↦ ‖(0 : EuclideanSpace ℝ (Fin N)) - y'‖ ^ (-((N : ℝ) - 1 + a)) :=
            funext fun y' ↦ thinRieszKernel_apply_thinEmbed N a 0 y'
          rw [heq]
          exact (continuous_const.sub continuous_id).norm.measurable.pow_const _
        have hint_diff : IntegrableOn (fun y' ↦ thinRieszKernel N a (thinEmbed 0) y')
            (K \ ball 0 1) volume := by
          refine (integrableOn_const (C := 1)
            ((hK_bdd.subset sdiff_subset).measure_lt_top (μ := volume)).ne).mono'
            hker0_meas.aestronglyMeasurable ?_
          filter_upwards [ae_restrict_mem (hK_meas.diff isOpen_ball.measurableSet)]
            with y' ⟨_, hy'nb⟩
          have hy'_ge : 1 ≤ ‖y'‖ := not_lt.mp (by simpa [mem_ball_zero_iff] using hy'nb)
          rw [thinRieszKernel_apply_thinEmbed, zero_sub, norm_neg, Real.norm_eq_abs,
            abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
          exact Real.rpow_le_one_of_one_le_of_nonpos hy'_ge (by linarith)
        have hunion : ball 0 1 ∪ (K \ ball 0 1) = K := Set.union_sdiff_cancel ball_subset_closedBall
        exact hintK (hunion ▸ hint_ball.union hint_diff)
    exact hpos_ball.trans_le hmono
  nlinarith [hu0_eq]

/-- **1D base case (`N = 0`) of `weighted_liouville` (under standard Lean axioms)**: for `N = 0`
and any `a < 1`, every continuous vertically even entire Neumann-tested distributionally
`L_a`-harmonic function `w : ℝ^1 → ℝ` is constant (`w = evalEuclidean (MvPolynomial.C (w 0))`),
unconditionally under standard Lean axioms and without requiring polynomial growth. -/
theorem weighted_liouville_dim_zero {a : ℝ} (ha_lt : a < 1)
    {w : EuclideanSpace ℝ (Fin 1) → ℝ} (hw_cont : Continuous w)
    (hw_even : IsVerticallyEven w) (hw_harm : IsNeumannDistributionalLaHarmonic a Set.univ w) :
    w = evalEuclidean (MvPolynomial.C (w 0)) := by
  let e : ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) :=
    { toFun := fun t ↦ splitVec 0 t
      invFun := verticalCoord
      left_inv := fun t ↦ verticalCoord_splitVec 0 t
      right_inv := fun x ↦ by
        change splitVec 0 (verticalCoord x) = x
        rw [Subsingleton.elim (0 : EuclideanSpace ℝ (Fin 0)) (horizontalProj x)]
        exact splitVec_horizontalProj_verticalCoord x
      map_add' := fun s t ↦ by rw [← splitVec_add, add_zero]
      map_smul' := fun c t ↦ by rw [← splitVec_smul, smul_zero]; rfl
      norm_map' := fun t ↦ by
        have hsq := norm_splitVec_sq (0 : EuclideanSpace ℝ (Fin 0)) t
        simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          zero_add, ← sq_abs t] at hsq
        rw [Real.norm_eq_abs]
        exact (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp hsq }
  let g : ℝ → ℝ := fun t ↦ w (e t)
  have hg_cont : Continuous g := hw_cont.comp e.continuous
  have hg_even : ∀ t, g (-t) = g t := fun t ↦ by
    dsimp [g, e]; rw [← reflectVertical_splitVec, hw_even (splitVec 0 t)]
  have hint : ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ → deriv χ 0 = 0 →
      ∫ t, g t * deriv (fun s : ℝ ↦ |s| ^ a * deriv χ s) t = 0 := by
    intro χ hχ_cd hχ_c hdχ0
    let φ : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ χ (verticalCoord x)
    have hφ_cd : ContDiff ℝ ∞ φ :=
      hχ_cd.comp (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last 0)).contDiff
    obtain ⟨R, hR⟩ := hχ_c.isCompact.isBounded.subset_closedBall 0
    have hφ_c : HasCompactSupport φ := by
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R) fun x hx ↦ ?_
      have hmem : verticalCoord x ∈ tsupport χ :=
        subset_tsupport χ (Function.mem_support.mp hx)
      have hv_le : |verticalCoord x| ≤ R := by
        simpa [mem_closedBall_zero_iff, Real.norm_eq_abs] using hR hmem
      have hnorm : ‖x‖ = |verticalCoord x| := by
        calc ‖x‖ = ‖e (verticalCoord x)‖ := congrArg norm (e.right_inv x).symm
          _ = ‖verticalCoord x‖ := e.norm_map (verticalCoord x)
          _ = |verticalCoord x| := Real.norm_eq_abs _
      rwa [mem_closedBall_zero_iff, hnorm]
    have hφ_test : IsVerticallyNeumannTestFun Set.univ φ := by
      refine ⟨hφ_cd, hφ_c, subset_univ _, fun y' ↦ ?_⟩
      rw [partialDeriv_last_comp_verticalCoord (hχ_cd.differentiable (by simp) _),
        verticalCoord_thinEmbed, hdχ0]
    obtain ⟨_, h0⟩ := hw_harm φ hφ_test
    let F_χ : ℝ → ℝ := fun s ↦ |s| ^ a * deriv χ s
    have hflux_eq : weightedVerticalFlux a φ = fun z ↦ F_χ (verticalCoord z) := funext fun z ↦ by
      rw [weightedVerticalFlux_def,
        partialDeriv_last_comp_verticalCoord (hχ_cd.differentiable (by simp) _)]
    have hmp := e.measurePreserving.integral_comp e.toHomeomorph.measurableEmbedding
      (g := fun x ↦ w x * caffarelliSilvestreOp a φ x)
    rw [h0] at hmp
    refine Eq.trans ?_ hmp
    have hae0 : ∀ᵐ t : ℝ, t ≠ 0 := by
      rw [ae_iff]; simp
    have he_apply : ∀ t : ℝ, e t = splitVec 0 t := fun _ ↦ rfl
    refine integral_congr_ae (hae0.mono fun t ht ↦ ?_)
    dsimp only [Function.comp_def, g]
    congr 1
    rw [he_apply t]
    have hhl : horizontalLaplacian φ (splitVec 0 t) = 0 := by
      simp [horizontalLaplacian_def]
    have hdF : DifferentiableAt ℝ F_χ (verticalCoord (splitVec (0 : EuclideanSpace ℝ (Fin 0)) t)) :=
      by rw [verticalCoord_splitVec]; exact differentiableAt_weightedFlux_1d hχ_cd ht
    have hv : weightedVerticalDiv a φ (splitVec 0 t) = deriv F_χ t := by
      rw [weightedVerticalDiv_def, hflux_eq, partialDeriv_last_comp_verticalCoord hdF,
        verticalCoord_splitVec]
    rw [caffarelliSilvestreOp_def, hhl, mul_zero, zero_add, hv]
  have hconst := eq_const_of_even_of_integral_weightedVerticalDiv_eq_zero ha_lt hg_cont hg_even hint
  ext x
  calc w x = w (e (verticalCoord x)) := congrArg w (e.right_inv x).symm
    _ = g (verticalCoord x) := rfl
    _ = g 0 := hconst (verticalCoord x)
    _ = w 0 := by simp [g, e]
    _ = evalEuclidean (MvPolynomial.C (w 0)) x := by simp

/-- **Sharpness of continuity in `weighted_liouville`**: the indicator function of the thin
hyperplane `{x_{N+1} = 0}` is vertically even, bounded (`HasAtMostPolynomialGrowth`), and globally
Neumann-tested distributionally `L_a`-harmonic (since `volume (thinHyperplane N) = 0`), yet is not
equal to `evalEuclidean p` for any polynomial `p`. -/
theorem weighted_liouville_discontinuous_counterexample (N : ℕ) (a : ℝ) :
    ∃ w : EuclideanSpace ℝ (Fin (N + 1)) → ℝ,
      IsVerticallyEven w ∧ HasAtMostPolynomialGrowth w ∧
      IsNeumannDistributionalLaHarmonic a Set.univ w ∧
      ¬ ∃ p : MvPolynomial (Fin (N + 1)) ℝ, w = evalEuclidean p := by
  let w : EuclideanSpace ℝ (Fin (N + 1)) → ℝ := (thinHyperplane N).indicator 1
  have hw_even : IsVerticallyEven w := fun x ↦ by
    by_cases hx : verticalCoord x = 0 <;> simp [w, mem_thinHyperplane_iff, hx]
  have hw_grow : HasAtMostPolynomialGrowth w := by
    refine ⟨0, 1, zero_lt_one, fun x ↦ ?_⟩
    by_cases hx : x ∈ thinHyperplane N <;> simp [w, hx]
  have hnull : volume (thinHyperplane N) = 0 := by
    have hpre : (fun p : EuclideanSpace ℝ (Fin N) × ℝ ↦ splitVec p.1 p.2) ⁻¹' thinHyperplane N =
        Set.univ ×ˢ ({0} : Set ℝ) := by ext ⟨x', t⟩; simp
    rw [← (measurePreserving_splitVec (N := N)).measure_preimage
      isClosed_thinHyperplane.measurableSet.nullMeasurableSet, hpre, Measure.prod_prod]
    simp
  have hw_ae : w =ᵐ[volume] 0 := by
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null (fun x hx ↦ ?_) hnull
    by_contra hnot
    exact hx (Set.indicator_of_notMem hnot 1)
  have hw_harm : IsNeumannDistributionalLaHarmonic a Set.univ w := by
    intro φ _
    have hmul_ae : (fun x ↦ w x * caffarelliSilvestreOp a φ x) =ᵐ[volume] 0 :=
      hw_ae.mono fun x hx ↦ by
        change w x * caffarelliSilvestreOp a φ x = 0
        change w x = 0 at hx
        rw [hx, zero_mul]
    exact ⟨(integrable_zero _ _ _).congr hmul_ae.symm, integral_eq_zero_of_ae hmul_ae⟩
  refine ⟨w, hw_even, hw_grow, hw_harm, ?_⟩
  rintro ⟨p, hp⟩
  have hw_cont : Continuous w := hp.symm ▸ continuous_evalEuclidean p
  have h0 : Tendsto (fun n : ℕ ↦ (((n : ℝ) + 1)⁻¹)) atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hseq : Tendsto (fun n : ℕ ↦ splitVec (0 : EuclideanSpace ℝ (Fin N)) (((n : ℝ) + 1)⁻¹))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, splitVec_zero] using
      (continuous_splitVec.tendsto (0, 0)).comp (tendsto_const_nhds.prodMk_nhds h0)
  have hval := (hw_cont.tendsto 0).comp hseq
  have hconst : (w ∘ fun n : ℕ ↦ splitVec (0 : EuclideanSpace ℝ (Fin N)) (((n : ℝ) + 1)⁻¹)) =
      fun _ ↦ 0 := funext fun n ↦ Set.indicator_of_notMem
    (by rw [mem_thinHyperplane_iff, verticalCoord_splitVec]; positivity) 1
  rw [hconst] at hval
  have hw0 : w 0 = 0 := tendsto_nhds_unique hval tendsto_const_nhds
  have hw0_one : w 0 = 1 := Set.indicator_of_mem (by simp) 1
  linarith

/-- **Sharpness of polynomial growth in `weighted_liouville`**: for `1 ≤ N` and `a = 0`, the smooth
vertically even entire Neumann-tested distributionally `L_0`-harmonic function
`w(x) = cos(x_1) cosh(x_{N+1})` satisfies all hypotheses of `weighted_liouville` except
`HasAtMostPolynomialGrowth`, and is not equal to `evalEuclidean p` for any polynomial `p`. -/
theorem weighted_liouville_exp_counterexample {N : ℕ} (hN : 1 ≤ N) :
    ∃ w : EuclideanSpace ℝ (Fin (N + 1)) → ℝ,
      Continuous w ∧ IsVerticallyEven w ∧ IsNeumannDistributionalLaHarmonic 0 Set.univ w ∧
      ¬ ∃ p : MvPolynomial (Fin (N + 1)) ℝ, w = evalEuclidean p := by
  let i₀ : Fin N := ⟨0, hN⟩
  let w : EuclideanSpace ℝ (Fin (N + 1)) → ℝ :=
    fun x ↦ Real.cos (x i₀.castSucc) * Real.cosh (x (Fin.last N))
  have hw_cd : ContDiff ℝ ∞ w :=
    (Real.contDiff_cos.comp (EuclideanSpace.proj (𝕜 := ℝ) i₀.castSucc).contDiff).mul
      (Real.contDiff_cosh.comp (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last N)).contDiff)
  have hw_even : IsVerticallyEven w := fun x ↦ by
    dsimp [w]
    have h1 : reflectVertical x i₀.castSucc = x i₀.castSucc := by
      rw [← horizontalProj_apply, horizontalProj_reflectVertical, horizontalProj_apply]
    have h2 : reflectVertical x (Fin.last N) = -x (Fin.last N) := by
      rw [← verticalCoord_def, verticalCoord_reflectVertical, verticalCoord_def]
    rw [h1, h2, Real.cosh_neg]
  have hfd_cos : ∀ x : EuclideanSpace ℝ (Fin (N + 1)),
      HasFDerivAt (fun y : EuclideanSpace ℝ (Fin (N + 1)) ↦ Real.cos (y i₀.castSucc))
        ((-Real.sin (x i₀.castSucc)) • EuclideanSpace.proj (𝕜 := ℝ) i₀.castSucc) x := fun x ↦ by
    simpa [Function.comp_def] using (Real.hasDerivAt_cos (x i₀.castSucc)).comp_hasFDerivAt x
      (EuclideanSpace.proj (𝕜 := ℝ) i₀.castSucc).hasFDerivAt
  have hfd_neg_sin : ∀ x : EuclideanSpace ℝ (Fin (N + 1)),
      HasFDerivAt (fun y : EuclideanSpace ℝ (Fin (N + 1)) ↦ -Real.sin (y i₀.castSucc))
        ((-Real.cos (x i₀.castSucc)) • EuclideanSpace.proj (𝕜 := ℝ) i₀.castSucc) x := fun x ↦ by
    simpa [Function.comp_def] using ((Real.hasDerivAt_sin (x i₀.castSucc)).comp_hasFDerivAt x
      (EuclideanSpace.proj (𝕜 := ℝ) i₀.castSucc).hasFDerivAt).fun_neg
  have hfd_cosh : ∀ x : EuclideanSpace ℝ (Fin (N + 1)),
      HasFDerivAt (fun y : EuclideanSpace ℝ (Fin (N + 1)) ↦ Real.cosh (y (Fin.last N)))
        ((Real.sinh (x (Fin.last N))) • EuclideanSpace.proj (𝕜 := ℝ) (Fin.last N)) x := fun x ↦ by
    simpa [Function.comp_def] using (Real.hasDerivAt_cosh (x (Fin.last N))).comp_hasFDerivAt x
      (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last N)).hasFDerivAt
  have hfd_sinh : ∀ x : EuclideanSpace ℝ (Fin (N + 1)),
      HasFDerivAt (fun y : EuclideanSpace ℝ (Fin (N + 1)) ↦ Real.sinh (y (Fin.last N)))
        ((Real.cosh (x (Fin.last N))) • EuclideanSpace.proj (𝕜 := ℝ) (Fin.last N)) x := fun x ↦ by
    simpa [Function.comp_def] using (Real.hasDerivAt_sinh (x (Fin.last N))).comp_hasFDerivAt x
      (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last N)).hasFDerivAt
  have hpd_i₀ : partialDeriv i₀.castSucc (partialDeriv i₀.castSucc w) = -w := by
    have h1 : partialDeriv i₀.castSucc w =
        fun x ↦ -Real.sin (x i₀.castSucc) * Real.cosh (x (Fin.last N)) := funext fun x ↦ by
      rw [partialDeriv_apply]; dsimp only [w]
      rw [((hfd_cos x).fun_mul (hfd_cosh x)).fderiv]; simp [Fin.castSucc_ne_last]; ring
    exact funext fun x ↦ by
      rw [h1, partialDeriv_apply, ((hfd_neg_sin x).fun_mul (hfd_cosh x)).fderiv]
      simp [w, Fin.castSucc_ne_last]; ring
  have hpd_last : partialDeriv (Fin.last N) (partialDeriv (Fin.last N) w) = w := by
    have h1 : partialDeriv (Fin.last N) w =
        fun x ↦ Real.cos (x i₀.castSucc) * Real.sinh (x (Fin.last N)) := funext fun x ↦ by
      rw [partialDeriv_apply]; dsimp only [w]
      rw [((hfd_cos x).fun_mul (hfd_cosh x)).fderiv]; simp
    exact funext fun x ↦ by
      rw [h1, partialDeriv_apply, ((hfd_cos x).fun_mul (hfd_sinh x)).fderiv]
      simp [w]
  have hpd_other : ∀ i : Fin N, i ≠ i₀ →
      partialDeriv i.castSucc (partialDeriv i.castSucc w) = 0 := fun i hi ↦ by
    have hne1 : i.castSucc ≠ i₀.castSucc := fun h ↦ hi (Fin.castSucc_inj.mp h)
    have h1 : partialDeriv i.castSucc w = 0 := funext fun x ↦ by
      rw [partialDeriv_apply]; dsimp only [w]
      rw [((hfd_cos x).fun_mul (hfd_cosh x)).fderiv]
      simp [hne1, Fin.castSucc_ne_last]
    rw [h1]; exact funext fun x ↦ partialDeriv_zero i.castSucc x
  have hw_harm : IsNeumannDistributionalLaHarmonic 0 Set.univ w :=
    isNeumannDistributionalLaHarmonic_of_contDiff_of_even (by norm_num : (-1 : ℝ) < 0)
      (hw_cd.of_le (by simp)) hw_even fun x _ ↦ by
        rw [caffarelliSilvestreOp_zero_eq_laplacian (hw_cd.of_le (by simp)).contDiffAt,
          laplacian_eq_sum_partialDeriv_of_contDiffAt (hw_cd.of_le (by simp)).contDiffAt,
          Fin.sum_univ_castSucc, hpd_last,
          Finset.sum_eq_single i₀ (fun i _ hi ↦ by rw [hpd_other i hi]; rfl)
            (fun h ↦ absurd (Finset.mem_univ i₀) h),
          hpd_i₀]
        simp
  refine ⟨w, hw_cd.continuous, hw_even, hw_harm, ?_⟩
  rintro ⟨p, hp⟩
  obtain ⟨C, _, hbound⟩ := hp.symm ▸ hasGrowthOfOrder_evalEuclidean p
  set m := p.totalDegree
  have hdom : Tendsto (fun t : ℝ ↦ 2 * C * ((1 + t ^ m) * Real.exp (-t))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ ↦ (1 + t ^ m) * Real.exp (-t)) atTop (𝓝 0) := by
      simpa [add_mul] using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).add
        (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero m)
    simpa only [mul_zero] using h1.const_mul (2 * C)
  obtain ⟨t, ht0, htlt⟩ :=
    ((Filter.eventually_ge_atTop (0 : ℝ)).and (hdom.eventually (gt_mem_nhds zero_lt_one))).exists
  have hb := hbound (splitVec 0 t)
  have hw_eval : w (splitVec 0 t) = Real.cosh t := by simp [w]
  have hnorm_t : ‖splitVec (0 : EuclideanSpace ℝ (Fin N)) t‖ = t := by
    have hsq := norm_splitVec_sq (0 : EuclideanSpace ℝ (Fin N)) t
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add] at hsq
    nlinarith [norm_nonneg (splitVec (0 : EuclideanSpace ℝ (Fin N)) t)]
  have hcosh_ge : Real.exp t / 2 ≤ Real.cosh t := by
    rw [Real.cosh_eq]; linarith [Real.exp_pos (-t)]
  have hcosh_pos : 0 < Real.cosh t := lt_of_lt_of_le (half_pos (Real.exp_pos t)) hcosh_ge
  rw [hw_eval, abs_of_pos hcosh_pos, hnorm_t] at hb
  have hexp_le : Real.exp t ≤ 2 * C * (1 + t ^ m) := by linarith
  have hmul := mul_le_mul_of_nonneg_right hexp_le (Real.exp_pos (-t)).le
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_assoc] at hmul
  linarith

end PaperLib.Analysis.PDE.CaffarelliSilvestre
