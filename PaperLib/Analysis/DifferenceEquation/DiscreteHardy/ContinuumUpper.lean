module

public import PaperLib.Analysis.DifferenceEquation.DiscreteHardy.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Continuum Rayleigh Upper Bound for the Discrete Hardy Constant

Formalization of the continuum approximation upper bound
`PaperLib.Lattice.discreteHardyConst d ≤ PaperLib.Lattice.continuumHardyConst d` for every
`d ≥ 3`, proved under standard Lean axioms:

1. **Lattice Riemann sums**: `PaperLib.Lattice.latticeRiemannCube`,
   `PaperLib.Lattice.tendsto_latticeRiemannSum_integral`, and
   `PaperLib.Lattice.tendsto_euclidLatticeRiemannSum_integral`, proving convergence of scaled
   lattice Riemann sums to Lebesgue integrals on `Fin d → ℝ` and `EuclideanSpace ℝ (Fin d)`.
2. **Smooth radial test function**: `PaperLib.Lattice.radialBump`,
   `PaperLib.Lattice.radialProfile`, and `PaperLib.Lattice.radialTestFun`, together with exact
   polar-coordinate evaluations of the continuum Hardy mass and Dirichlet energy integrals
   (`PaperLib.Lattice.integral_radialTestFun_div_norm_sq`,
   `PaperLib.Lattice.integral_norm_gradient_radialTestFun_sq`,
   `PaperLib.Lattice.continuum_rayleigh_radialTestFun`).
3. **Lattice sampling and sharp upper bound**: `PaperLib.Lattice.sampledTestFinsupp`, convergence
   of the scaled discrete functionals `PaperLib.Lattice.tendsto_hardyMass_sampledTestFinsupp` and
   `PaperLib.Lattice.tendsto_dirichletEnergy_sampledTestFinsupp`, existence of an approaching
   sequence `PaperLib.Lattice.exists_seq_tendsto_discreteHardyConst`, and
   `PaperLib.Lattice.discreteHardyConst_le`.

## Main definitions

* `PaperLib.Lattice.latticeRiemannCube`, `PaperLib.Lattice.radialBump`,
  `PaperLib.Lattice.radialProfile`, `PaperLib.Lattice.radialTestFun`,
  `PaperLib.Lattice.sampledTestFinsupp`.

## Main results

* `PaperLib.Lattice.latticeRiemannCube_def`, `PaperLib.Lattice.mem_latticeRiemannCube`,
  `PaperLib.Lattice.tendsto_latticeRiemannSum_integral`,
  `PaperLib.Lattice.tendsto_euclidLatticeRiemannSum_integral`.
* `PaperLib.Lattice.radialBump_def`, `PaperLib.Lattice.radialProfile_def`,
  `PaperLib.Lattice.radialTestFun_def`, `PaperLib.Lattice.radialTestFun_eq_zero_of_le_exp`,
  `PaperLib.Lattice.radialTestFun_eq_zero_of_mem_ball_one`,
  `PaperLib.Lattice.radialTestFun_eq_zero_of_exp_le`,
  `PaperLib.Lattice.contDiff_radialTestFun`, `PaperLib.Lattice.hasCompactSupport_radialTestFun`,
  `PaperLib.Lattice.integral_radialTestFun_div_norm_sq`,
  `PaperLib.Lattice.integral_radialTestFun_div_norm_sq_pos`,
  `PaperLib.Lattice.integral_norm_gradient_radialTestFun_sq`,
  `PaperLib.Lattice.continuum_rayleigh_radialTestFun`.
* `PaperLib.Lattice.sampledTestFinsupp_apply`, `PaperLib.Lattice.sampledTestFinsupp_zero_apply`,
  `PaperLib.Lattice.tendsto_hardyMass_sampledTestFinsupp`,
  `PaperLib.Lattice.tendsto_dirichletEnergy_sampledTestFinsupp`,
  `PaperLib.Lattice.exists_seq_tendsto_discreteHardyConst`,
  `PaperLib.Lattice.discreteHardyConst_le`.

## References

* S. Golénia, *Hardy inequality and asymptotic eigenvalue distribution for discrete Laplacians*,
  J. Funct. Anal. **266** (2014), no. 5, 2662–2688, DOI `10.1016/j.jfa.2013.10.012`.
* A. A. Balinsky, W. D. Evans, and R. T. Lewis, *The Analysis and Geometry of Hardy's Inequality*,
  Springer, 2015, DOI `10.1007/978-3-319-22870-9`.
* L. Kapitanski and A. Laptev, *On continuous and discrete Hardy inequalities*,
  J. Spectral Theory **6** (2016), no. 4, 837–858, DOI `10.4171/jst/144`.
* S. Gupta, *Hardy and Rellich inequality on lattices*,
  Calc. Var. Partial Differential Equations **62** (2023), no. 3, DOI `10.1007/s00526-022-02407-0`.
* V. Maz'ya, *Sobolev Spaces*, Springer, 2011, DOI `10.1007/978-3-642-15564-2`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped BigOperators ContDiff Gradient Topology

namespace PaperLib.Lattice

/-! ### 1. Multidimensional lattice Riemann sum convergence -/

/-- Lattice cube `[-M * N, M * N]^d ∩ ℤ^d` used for Riemann sum approximations at mesh `1 / N`. -/
def latticeRiemannCube (d M N : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun _ ↦ Finset.Icc (-((M * N : ℕ) : ℤ)) ((M * N : ℕ) : ℤ)

/-- Unfolding formula for `PaperLib.Lattice.latticeRiemannCube`. -/
theorem latticeRiemannCube_def (d M N : ℕ) :
    latticeRiemannCube d M N =
      Fintype.piFinset fun _ ↦ Finset.Icc (-((M * N : ℕ) : ℤ)) ((M * N : ℕ) : ℤ) := by rfl

@[simp]
theorem mem_latticeRiemannCube {d M N : ℕ} {x : Fin d → ℤ} :
    x ∈ latticeRiemannCube d M N ↔
      ∀ j : Fin d, -((M * N : ℕ) : ℤ) ≤ x j ∧ x j ≤ ((M * N : ℕ) : ℤ) := by
  simp [latticeRiemannCube_def, Fintype.mem_piFinset, Finset.mem_Icc]

private lemma card_latticeRiemannCube_le {d M N : ℕ} (hN : 1 ≤ N) :
    ((latticeRiemannCube d M N).card : ℝ) * (N : ℝ) ^ (-(d : ℝ)) ≤ (2 * (M : ℝ) + 1) ^ d := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hcard : (latticeRiemannCube d M N).card = (2 * (M * N) + 1) ^ d := by
    rw [latticeRiemannCube_def, Fintype.card_piFinset]
    simp only [Int.card_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    omega
  rw [hcard, Nat.cast_pow, Real.rpow_neg hNpos.le, Real.rpow_natCast, ← inv_pow, ← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ d
  have hNge : (1 : ℝ) ≤ N := by exact_mod_cast hN
  calc
    ((2 * (M * N) + 1 : ℕ) : ℝ) * (N : ℝ)⁻¹ = (2 * (M : ℝ) * N + 1) / N := by
      push_cast; ring
    _ = 2 * (M : ℝ) + (N : ℝ)⁻¹ := by
      field_simp [hNpos.ne']
    _ ≤ 2 * (M : ℝ) + 1 := by
      gcongr
      exact inv_le_one_of_one_le₀ hNge

private lemma integrable_of_bound_box {d M : ℕ} {F : (Fin d → ℝ) → ℝ} (hFc : Continuous F)
    (hFM : ∀ y : Fin d → ℝ, (∃ j : Fin d, (M : ℝ) ≤ |y j|) → F y = 0) : Integrable F := by
  have hsupp : Function.support F ⊆ Set.pi Set.univ fun _ : Fin d ↦ Icc (-(M : ℝ)) M := by
    intro y hy
    simp only [Function.mem_support, ne_eq] at hy
    rw [Set.mem_pi]
    intro j _
    by_contra hj
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hj
    refine hy (hFM y ⟨j, ?_⟩)
    rcases hj with hlt | hgt
    · exact le_trans (by linarith) (neg_le_abs _)
    · exact le_trans hgt.le (le_abs_self _)
  have hK : IsCompact (Set.pi Set.univ fun _ : Fin d ↦ Icc (-(M : ℝ)) M) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  exact hFc.integrable_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact hK hsupp)

private lemma riemannCell_disjoint_and_vol {d M N : ℕ} (hN : 1 ≤ N) :
    let cell := fun x : Fin d → ℤ ↦
      Set.pi Set.univ fun j ↦ Ico ((x j : ℝ) / N) (((x j : ℝ) + 1) / N)
    (latticeRiemannCube d M N : Set (Fin d → ℤ)).PairwiseDisjoint cell ∧
      ∀ x : Fin d → ℤ, volume.real (cell x) = (N : ℝ) ^ (-(d : ℝ)) ∧ volume (cell x) < ⊤ := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  refine ⟨fun x₁ _ x₂ _ hne ↦ ?_, fun x ↦ ?_⟩
  · rw [Function.onFun, Set.disjoint_left]
    intro y hy₁ hy₂
    apply hne
    ext j
    have hj₁ := (Set.mem_Ico).mp (hy₁ j (Set.mem_univ j))
    have hj₂ := (Set.mem_Ico).mp (hy₂ j (Set.mem_univ j))
    have hlt1 : (x₁ j : ℤ) < x₂ j + 1 := by
      exact_mod_cast ((div_le_iff₀' hNpos).mp hj₁.1).trans_lt ((lt_div_iff₀' hNpos).mp hj₂.2)
    have hlt2 : (x₂ j : ℤ) < x₁ j + 1 := by
      exact_mod_cast ((div_le_iff₀' hNpos).mp hj₂.1).trans_lt ((lt_div_iff₀' hNpos).mp hj₁.2)
    omega
  · have hle : (fun j ↦ (x j : ℝ) / N) ≤ (fun j ↦ ((x j : ℝ) + 1) / N) := fun j ↦
      div_le_div_of_nonneg_right (by linarith) hNpos.le
    refine ⟨?_, ?_⟩
    · dsimp only
      rw [MeasureTheory.measureReal_def, Real.volume_pi_Ico_toReal hle]
      have hdiff : ∀ j : Fin d, ((x j : ℝ) + 1) / N - (x j : ℝ) / N = (N : ℝ)⁻¹ := fun j ↦ by
        field_simp [hNpos.ne']; ring
      simp_rw [hdiff, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        Real.rpow_neg hNpos.le, Real.rpow_natCast, inv_pow]
    · rw [Real.volume_pi_Ico]
      exact ENNReal.prod_lt_top fun _ _ ↦ ENNReal.ofReal_lt_top

private lemma riemannCell_compl_eq_zero {d M N : ℕ} (hN : 1 ≤ N) {F : (Fin d → ℝ) → ℝ}
    (hFM : ∀ y : Fin d → ℝ, (∃ j : Fin d, (M : ℝ) ≤ |y j|) → F y = 0) :
    ∀ y : Fin d → ℝ, y ∉ ⋃ x ∈ latticeRiemannCube d M N,
      Set.pi Set.univ (fun j ↦ Ico ((x j : ℝ) / N) (((x j : ℝ) + 1) / N)) → F y = 0 := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  intro y hy
  by_contra hFy
  have hyM : ∀ j : Fin d, |y j| < M := fun j ↦ by
    by_contra hge; push Not at hge; exact hFy (hFM y ⟨j, hge⟩)
  let x : Fin d → ℤ := fun j ↦ ⌊(N : ℝ) * y j⌋
  have hx_mem : x ∈ latticeRiemannCube d M N := by
    rw [mem_latticeRiemannCube]
    intro j
    have hbd := abs_lt.mp (hyM j)
    have hlo : (↑(-((M * N : ℕ) : ℤ)) : ℝ) ≤ (N : ℝ) * y j := by push_cast; nlinarith
    have hhi : (N : ℝ) * y j ≤ (↑((M * N : ℕ) : ℤ) : ℝ) := by push_cast; nlinarith
    exact ⟨Int.le_floor.mpr hlo, by exact_mod_cast (Int.floor_le ((N : ℝ) * y j)).trans hhi⟩
  have hy_cell : y ∈ Set.pi Set.univ fun j ↦ Ico ((x j : ℝ) / N) (((x j : ℝ) + 1) / N) := by
    intro j _; rw [Set.mem_Ico]
    exact ⟨(div_le_iff₀' hNpos).mpr (Int.floor_le _),
      (lt_div_iff₀' hNpos).mpr (Int.lt_floor_add_one _)⟩
  exact hy (Set.mem_iUnion₂.mpr ⟨x, hx_mem, hy_cell⟩)

/-- Convergence of lattice Riemann sums `(N : ℝ) ^ (-(d : ℝ)) * ∑ x, F (x / N)` to `∫ y, F y`
for continuous functions `F : (Fin d → ℝ) → ℝ` supported inside `[-M, M]^d`. -/
theorem tendsto_latticeRiemannSum_integral {d M : ℕ} (F : (Fin d → ℝ) → ℝ)
    (hFc : Continuous F) (hFM : ∀ y : Fin d → ℝ, (∃ j : Fin d, (M : ℝ) ≤ |y j|) → F y = 0) :
    Tendsto
      (fun N : ℕ ↦
        (N : ℝ) ^ (-(d : ℝ)) *
          ∑ x ∈ latticeRiemannCube d M N, F (fun j ↦ (x j : ℝ) / N))
      atTop (𝓝 (∫ y : Fin d → ℝ, F y)) := by
  have hFint : Integrable F := integrable_of_bound_box hFc hFM
  let K : Set (Fin d → ℝ) := Set.pi Set.univ fun _ : Fin d ↦ Icc (-((M : ℝ) + 1)) ((M : ℝ) + 1)
  have hFuc : UniformContinuousOn F K :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).uniformContinuousOn_of_continuous hFc.continuousOn
  rw [Metric.tendsto_atTop]
  intro ε hε
  let Cvol : ℝ := (2 * (M : ℝ) + 1) ^ d
  have hCvol : 0 < Cvol := by positivity
  let η : ℝ := ε / (2 * Cvol)
  have hη : 0 < η := by positivity
  obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuousOn_iff.mp hFuc η hη
  obtain ⟨N₁, hN₁⟩ := exists_nat_one_div_lt hδ
  refine ⟨N₁ + 1, fun N hN ↦ ?_⟩
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hinv_lt : (N : ℝ)⁻¹ < δ := by
    have hle : (N₁ + 1 : ℝ) ≤ N := by exact_mod_cast hN
    rw [one_div] at hN₁
    exact (inv_anti₀ (by positivity) hle).trans_lt hN₁
  let cube := latticeRiemannCube d M N
  let cell (x : Fin d → ℤ) : Set (Fin d → ℝ) :=
    Set.pi Set.univ fun j ↦ Ico ((x j : ℝ) / N) (((x j : ℝ) + 1) / N)
  let pt (x : Fin d → ℤ) : Fin d → ℝ := fun j ↦ (x j : ℝ) / N
  obtain ⟨hcell_disj, hcell_vol⟩ := riemannCell_disjoint_and_vol (d := d) (M := M) hN1
  have hcell_meas : ∀ x ∈ cube, MeasurableSet (cell x) := fun _ _ ↦
    MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico
  have hint_eq : ∫ y : Fin d → ℝ, F y = ∑ x ∈ cube, ∫ y in cell x, F y := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (riemannCell_compl_eq_zero hN1 hFM)]
    exact integral_biUnion_finset cube hcell_meas hcell_disj fun _ _ ↦ hFint.integrableOn
  have hsum_eq : (N : ℝ) ^ (-(d : ℝ)) * ∑ x ∈ cube, F (pt x) =
      ∑ x ∈ cube, ∫ _ in cell x, F (pt x) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [setIntegral_const, smul_eq_mul, (hcell_vol x).1]
  have hcell_bound : ∀ x ∈ cube,
      ‖(∫ y in cell x, F y) - (∫ _ in cell x, F (pt x))‖ ≤ η * (N : ℝ) ^ (-(d : ℝ)) := by
    intro x hx
    rw [mem_latticeRiemannCube] at hx
    have hpt_bd : ∀ j : Fin d, -(M : ℝ) ≤ (x j : ℝ) / N ∧ (x j : ℝ) / N ≤ M := fun j ↦ by
      have hlo : -((M * N : ℕ) : ℝ) ≤ (x j : ℝ) := by exact_mod_cast (hx j).1
      have hhi : (x j : ℝ) ≤ ((M * N : ℕ) : ℝ) := by exact_mod_cast (hx j).2
      push_cast at hlo hhi
      exact ⟨(le_div_iff₀ hNpos).mpr (by linarith), (div_le_iff₀ hNpos).mpr (by linarith)⟩
    have hptK : pt x ∈ K := fun j _ ↦ Set.mem_Icc.mpr
      ⟨by linarith [(hpt_bd j).1], by linarith [(hpt_bd j).2]⟩
    have hsub : ∫ y in cell x, (F y - F (pt x)) =
        (∫ y in cell x, F y) - (∫ _ in cell x, F (pt x)) :=
      integral_sub hFint.integrableOn ((integrableOn_const_iff).mpr (Or.inr (hcell_vol x).2))
    rw [← hsub, ← (hcell_vol x).1]
    refine norm_setIntegral_le_of_norm_le_const (hcell_vol x).2 fun y hy ↦ ?_
    have hyK : y ∈ K := fun j _ ↦ by
      have hj := Set.mem_Ico.mp (hy j (Set.mem_univ j))
      have h3 : (N : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hN1)
      have h2 : ((x j : ℝ) + 1) / N = (x j : ℝ) / N + (N : ℝ)⁻¹ := by ring
      exact Set.mem_Icc.mpr ⟨by linarith [(hpt_bd j).1, hj.1], by linarith [(hpt_bd j).2, hj.2]⟩
    have hdist : dist y (pt x) < δ := by
      rw [dist_pi_lt_iff hδ]
      intro j
      have hj := Set.mem_Ico.mp (hy j (Set.mem_univ j))
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hj.1)]
      have h1 : ((x j : ℝ) + 1) / N - (x j : ℝ) / N = (N : ℝ)⁻¹ := by
        field_simp [hNpos.ne']; ring
      exact (by linarith [hj.2] : y j - (x j : ℝ) / N < (N : ℝ)⁻¹).trans hinv_lt
    exact (huc y hyK (pt x) hptK hdist).le
  rw [Real.dist_eq, abs_sub_comm, hint_eq, hsum_eq, ← Finset.sum_sub_distrib]
  calc
    ‖∑ x ∈ cube, ((∫ y in cell x, F y) - ∫ _ in cell x, F (pt x))‖
      ≤ ∑ x ∈ cube, ‖(∫ y in cell x, F y) - ∫ _ in cell x, F (pt x)‖ := norm_sum_le _ _
    _ ≤ ∑ _x ∈ cube, η * (N : ℝ) ^ (-(d : ℝ)) := Finset.sum_le_sum hcell_bound
    _ = ((cube.card : ℝ) * (N : ℝ) ^ (-(d : ℝ))) * η := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ Cvol * η := mul_le_mul_of_nonneg_right (card_latticeRiemannCube_le hN1) hη.le
    _ = ε / 2 := by dsimp [η]; field_simp [hCvol.ne']
    _ < ε := half_lt_self hε

/-- Euclidean-space version of `PaperLib.Lattice.tendsto_latticeRiemannSum_integral` via the
volume-preserving isomorphism `WithLp.toLp 2`. -/
theorem tendsto_euclidLatticeRiemannSum_integral {d M : ℕ}
    (G : EuclideanSpace ℝ (Fin d) → ℝ) (hGc : Continuous G)
    (hGM : ∀ y : EuclideanSpace ℝ (Fin d), (M : ℝ) ≤ ‖y‖ → G y = 0) :
    Tendsto
      (fun N : ℕ ↦
        (N : ℝ) ^ (-(d : ℝ)) *
          ∑ x ∈ latticeRiemannCube d M N, G (WithLp.toLp 2 (fun j ↦ (x j : ℝ) / N)))
      atTop (𝓝 (∫ y : EuclideanSpace ℝ (Fin d), G y)) := by
  let F : (Fin d → ℝ) → ℝ := fun z ↦ G (WithLp.toLp 2 z)
  have hFc : Continuous F := hGc.comp (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ))
  have hFM : ∀ z : Fin d → ℝ, (∃ j : Fin d, (M : ℝ) ≤ |z j|) → F z = 0 := by
    rintro z ⟨j, hj⟩
    refine hGM (WithLp.toLp 2 z) ?_
    have hnorm : |z j| ≤ ‖WithLp.toLp 2 z‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (WithLp.toLp 2 z) j
    exact hj.trans hnorm
  have hInt : ∫ y : EuclideanSpace ℝ (Fin d), G y = ∫ z : Fin d → ℝ, F z :=
    ((PiLp.volume_preserving_toLp (Fin d)).integral_comp
      (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding G).symm
  rw [hInt]
  exact tendsto_latticeRiemannSum_integral F hFc hFM

/-! ### 2. Smooth radial test function and continuum Rayleigh quotient -/

/-- Fixed `C^∞` bump function on `ℝ` supported on `[1/4, 3/4] ⊂ (0, 1)` with
`radialBump (1/2) = 1`. -/
def radialBump : ContDiffBump (1 / 2 : ℝ) :=
  ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩

/-- Unfolding formula for `PaperLib.Lattice.radialBump`. -/
theorem radialBump_def : radialBump = ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩ := by rfl

private lemma radialBump_eq_zero_of_le_quarter {u : ℝ} (hu : u ≤ 1 / 4) :
    radialBump u = 0 := by
  refine radialBump.zero_of_le_dist ?_
  rw [radialBump_def, Real.dist_eq, abs_of_nonpos (by linarith)]
  linarith

private lemma radialBump_eq_zero_of_three_quarters_le {u : ℝ} (hu : 3 / 4 ≤ u) :
    radialBump u = 0 := by
  refine radialBump.zero_of_le_dist ?_
  rw [radialBump_def, Real.dist_eq, abs_of_nonneg (by linarith)]
  linarith

private lemma radialBump_half : radialBump (1 / 2) = 1 := by
  rw [radialBump_def]
  exact ContDiffBump.one_of_mem_closedBall _ (Metric.mem_closedBall_self (by norm_num))

private lemma deriv_radialBump_eq_zero_of_le_quarter {u : ℝ} (hu : u ≤ 1 / 4) :
    deriv radialBump u = 0 := by
  have hdiff : DifferentiableAt ℝ (radialBump : ℝ → ℝ) u :=
    (radialBump.contDiff (n := 1)).differentiable one_ne_zero u
  have hcongr : EqOn (radialBump : ℝ → ℝ) (fun _ ↦ 0) (Iic u) := fun v hv ↦
    radialBump_eq_zero_of_le_quarter (hv.trans hu)
  rw [← hdiff.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic u),
    derivWithin_congr hcongr (hcongr (mem_Iic.mpr le_rfl))]
  exact (hasDerivWithinAt_const u (Iic u) (0 : ℝ)).derivWithin (uniqueDiffWithinAt_Iic u)

private lemma deriv_radialBump_eq_zero_of_three_quarters_le {u : ℝ} (hu : 3 / 4 ≤ u) :
    deriv radialBump u = 0 := by
  have hdiff : DifferentiableAt ℝ (radialBump : ℝ → ℝ) u :=
    (radialBump.contDiff (n := 1)).differentiable one_ne_zero u
  have hcongr : EqOn (radialBump : ℝ → ℝ) (fun _ ↦ 0) (Ici u) := fun v hv ↦
    radialBump_eq_zero_of_three_quarters_le (hu.trans hv)
  rw [← hdiff.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici u),
    derivWithin_congr hcongr (hcongr (mem_Ici.mpr le_rfl))]
  exact (hasDerivWithinAt_const u (Ici u) (0 : ℝ)).derivWithin (uniqueDiffWithinAt_Ici u)

private lemma intervalIntegral_radialBump_sq_pos :
    0 < ∫ u in (0 : ℝ)..1, (radialBump u) ^ 2 := by
  refine intervalIntegral.integral_pos zero_lt_one ?_ ?_ ?_
  · exact (radialBump.continuous.pow 2).continuousOn
  · intro u _; exact sq_nonneg _
  · exact ⟨1 / 2, ⟨by norm_num, by norm_num⟩, by rw [radialBump_half]; norm_num⟩

private lemma continuous_deriv_radialBump : Continuous (deriv (radialBump : ℝ → ℝ)) := by
  have hc1 : Continuous (fderiv ℝ (radialBump : ℝ → ℝ)) :=
    (radialBump.contDiff (n := 1)).continuous_fderiv one_ne_zero
  have hEq : deriv (radialBump : ℝ → ℝ) =
      fun x ↦ ContinuousLinearMap.apply ℝ ℝ (1 : ℝ) (fderiv ℝ (radialBump : ℝ → ℝ) x) :=
    funext fun x ↦ fderiv_apply_one_eq_deriv.symm
  rw [hEq]
  exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).continuous.comp hc1

private lemma intervalIntegral_deriv_radialBump_mul :
    ∫ u in (0 : ℝ)..1, deriv radialBump u * radialBump u = 0 := by
  have hderiv : ∀ u ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ (radialBump t) ^ 2 / 2)
        (deriv radialBump u * radialBump u) u := by
    intro u _
    have hd := ((radialBump.contDiff (n := 1)).differentiable one_ne_zero u).hasDerivAt
    convert ((hd.pow 2).div_const 2) using 1
    ring
  have hcont : Continuous (fun u : ℝ ↦ deriv radialBump u * radialBump u) :=
    continuous_deriv_radialBump.mul radialBump.continuous
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)]
  rw [radialBump_eq_zero_of_three_quarters_le (by norm_num),
    radialBump_eq_zero_of_le_quarter (by norm_num)]
  norm_num

/-- Radial profile `r ↦ r ^ (-((d - 2) / 2)) * radialBump (log r / L)` extended by `0` on
`r ≤ 0`. -/
def radialProfile (d : ℕ) (L r : ℝ) : ℝ :=
  if 0 < r then r ^ (-(((d : ℝ) - 2) / 2)) * radialBump (Real.log r / L) else 0

/-- Unfolding formula for `PaperLib.Lattice.radialProfile`. -/
theorem radialProfile_def (d : ℕ) (L r : ℝ) :
    radialProfile d L r =
      if 0 < r then r ^ (-(((d : ℝ) - 2) / 2)) * radialBump (Real.log r / L) else 0 := by rfl

/-- Smooth compactly supported radial test function `y ↦ radialProfile d L ‖y‖` on `ℝ^d`. -/
def radialTestFun (d : ℕ) (L : ℝ) (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  radialProfile d L ‖y‖

/-- Unfolding formula for `PaperLib.Lattice.radialTestFun`. -/
theorem radialTestFun_def (d : ℕ) (L : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    radialTestFun d L y = radialProfile d L ‖y‖ := by rfl

/-- Vanishing of `radialTestFun d L y` inside the inner ball `‖y‖ ≤ exp (L / 4)` for `1 ≤ L`. -/
theorem radialTestFun_eq_zero_of_le_exp {d : ℕ} {L : ℝ} (hL : 1 ≤ L)
    {y : EuclideanSpace ℝ (Fin d)} (hy : ‖y‖ ≤ Real.exp (L / 4)) :
    radialTestFun d L y = 0 := by
  rw [radialTestFun_def, radialProfile_def]
  split_ifs with hpos
  · have hlog : Real.log ‖y‖ / L ≤ 1 / 4 :=
      (div_le_iff₀ (by linarith)).mpr (by linarith [(Real.log_le_iff_le_exp hpos).mpr hy])
    rw [radialBump_eq_zero_of_le_quarter hlog, mul_zero]
  · rfl

/-- Vanishing of `radialTestFun d L y` on `ball 0 1` for `1 ≤ L`. -/
theorem radialTestFun_eq_zero_of_mem_ball_one {d : ℕ} {L : ℝ} (hL : 1 ≤ L)
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ Metric.ball 0 1) :
    radialTestFun d L y = 0 := by
  refine radialTestFun_eq_zero_of_le_exp hL ?_
  rw [mem_ball_zero_iff] at hy
  exact hy.le.trans (Real.one_le_exp (by linarith))

/-- Vanishing of `radialTestFun d L y` outside `‖y‖ ≥ exp (3 * L / 4)` (in particular `‖y‖ ≥ exp L`)
for `1 ≤ L`. -/
theorem radialTestFun_eq_zero_of_exp_le {d : ℕ} {L : ℝ} (hL : 1 ≤ L)
    {y : EuclideanSpace ℝ (Fin d)} (hy : Real.exp L ≤ ‖y‖) :
    radialTestFun d L y = 0 := by
  rw [radialTestFun_def, radialProfile_def]
  split_ifs with hpos
  · have hy' : Real.exp (3 * L / 4) ≤ ‖y‖ := (Real.exp_le_exp.mpr (by linarith)).trans hy
    have hlog : 3 / 4 ≤ Real.log ‖y‖ / L :=
      (le_div_iff₀ (by linarith)).mpr (by linarith [(Real.le_log_iff_exp_le hpos).mpr hy'])
    rw [radialBump_eq_zero_of_three_quarters_le hlog, mul_zero]
  · rfl

/-- Smoothness (`C^∞`) of `radialTestFun d L` for `1 ≤ L`. -/
theorem contDiff_radialTestFun {d : ℕ} {L : ℝ} (hL : 1 ≤ L) :
    ContDiff ℝ (⊤ : ℕ∞) (radialTestFun d L) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  rcases eq_or_ne y 0 with rfl | hy
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    refine Filter.eventually_of_mem (Metric.ball_mem_nhds 0 (Real.exp_pos (L / 4))) fun x hx ↦ ?_
    exact radialTestFun_eq_zero_of_le_exp hL (mem_ball_zero_iff.mp hx).le
  · have hnorm_ne : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
    have hnorm : ContDiffAt ℝ (⊤ : ℕ∞) norm y := contDiffAt_norm ℝ hy
    have hrpow : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ (-(((d : ℝ) - 2) / 2))) y := by
      change ContDiffAt ℝ (⊤ : ℕ∞)
        ((fun p : ℝ × ℝ ↦ p.1 ^ p.2) ∘ fun x ↦ (‖x‖, -(((d : ℝ) - 2) / 2))) y
      exact (Real.contDiffAt_rpow_of_ne (‖y‖, -(((d : ℝ) - 2) / 2)) hnorm_ne).comp y
        (hnorm.prodMk contDiffAt_const)
    have hlog : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun x : EuclideanSpace ℝ (Fin d) ↦ Real.log ‖x‖ / L) y :=
      ((Real.contDiffAt_log.mpr hnorm_ne).comp y hnorm).div_const L
    have hbump : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun x : EuclideanSpace ℝ (Fin d) ↦ radialBump (Real.log ‖x‖ / L)) y :=
      (radialBump.contDiff.contDiffAt).comp y hlog
    refine (hrpow.mul hbump).congr_of_eventuallyEq ?_
    refine Filter.eventually_of_mem (isOpen_ne.mem_nhds hy) fun x hx ↦ ?_
    have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    simp only [radialTestFun_def, radialProfile_def, hxpos, ↓reduceIte]

/-- Compact support of `radialTestFun d L` for `1 ≤ L`. -/
theorem hasCompactSupport_radialTestFun {d : ℕ} {L : ℝ} (hL : 1 ≤ L) :
    HasCompactSupport (radialTestFun d L) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : _) (Real.exp L))
    fun y hy ↦ ?_
  rw [Function.mem_support] at hy
  rw [mem_closedBall_zero_iff]
  by_contra hgt
  push Not at hgt
  exact hy (radialTestFun_eq_zero_of_exp_le hL hgt.le)

private lemma hasGradientAt_norm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {y : E} (hy : y ≠ 0) : HasGradientAt norm (‖y‖⁻¹ • y) y := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hsq : HasStrictFDerivAt (fun x : E ↦ ‖x‖ ^ 2) (2 • innerSL ℝ y) y :=
    hasStrictFDerivAt_norm_sq y
  have hne : ‖y‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hy)
  have hsqrt := hsq.hasFDerivAt.sqrt hne
  have hfun : (fun x : E ↦ √(‖x‖ ^ 2)) = norm := funext fun x ↦ Real.sqrt_sq (norm_nonneg x)
  rw [hfun] at hsqrt
  convert hsqrt using 1
  ext v
  rw [InnerProductSpace.toDual_apply_apply, real_inner_smul_left]
  simp only [smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
    Real.sqrt_sq (norm_nonneg y)]
  rw [show (innerSL ℝ y) v = inner ℝ y v from rfl]
  field_simp [(norm_pos_iff.mpr hy).ne']

private noncomputable def radialDerivFactor (d : ℕ) (L r : ℝ) : ℝ :=
  r ^ (-(((d : ℝ) - 2) / 2) - 1) *
    (L⁻¹ * deriv radialBump (Real.log r / L) -
      (((d : ℝ) - 2) / 2) * radialBump (Real.log r / L))

private lemma hasGradientAt_radialTestFun {d : ℕ} {L : ℝ} (_hL : 1 ≤ L)
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ≠ 0) :
    HasGradientAt (radialTestFun d L)
      ((radialDerivFactor d L ‖y‖ * ‖y‖⁻¹) • y) y := by
  let α : ℝ := ((d : ℝ) - 2) / 2
  have hpos : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have h1 : HasDerivAt (fun r : ℝ ↦ r ^ (-α)) (-α * ‖y‖ ^ (-α - 1)) ‖y‖ :=
    (Real.hasStrictDerivAt_rpow_const_of_ne hpos.ne' (-α)).hasDerivAt
  have h2 : HasDerivAt (fun r : ℝ ↦ radialBump (Real.log r / L))
      (deriv radialBump (Real.log ‖y‖ / L) * (‖y‖⁻¹ / L)) ‖y‖ := by
    have hlog := (Real.hasDerivAt_log hpos.ne').div_const L
    have hbd : HasDerivAt (fun t : ℝ ↦ radialBump t)
        (deriv radialBump (Real.log ‖y‖ / L)) (Real.log ‖y‖ / L) :=
      ((radialBump.contDiff (n := 1)).differentiable one_ne_zero
        (Real.log ‖y‖ / L)).hasDerivAt
    exact HasDerivAt.comp (h₂ := (radialBump : ℝ → ℝ)) (h := fun r : ℝ ↦ Real.log r / L)
      ‖y‖ hbd hlog
  have hprod : HasDerivAt (fun r : ℝ ↦ r ^ (-α) * radialBump (Real.log r / L))
      (radialDerivFactor d L ‖y‖) ‖y‖ := by
    convert h1.mul h2 using 1
    have hrpow : ‖y‖ ^ (-α - 1) = ‖y‖ ^ (-α) * ‖y‖⁻¹ := by
      rw [Real.rpow_sub hpos, Real.rpow_one, div_eq_mul_inv]
    dsimp [radialDerivFactor, α]
    rw [hrpow]
    ring
  have hfderiv : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin d) ↦
      ‖x‖ ^ (-α) * radialBump (Real.log ‖x‖ / L))
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
        ((radialDerivFactor d L ‖y‖ * ‖y‖⁻¹) • y)) y := by
    have hc := hprod.comp_hasFDerivAt y (hasGradientAt_norm hy).hasFDerivAt
    convert hc using 1
    · rfl
    · rw [map_smul, map_smul, ← smul_assoc, smul_eq_mul]
  rw [hasGradientAt_iff_hasFDerivAt]
  refine hfderiv.congr_of_eventuallyEq ?_
  refine Filter.eventually_of_mem (isOpen_ne.mem_nhds hy) fun x hx ↦ ?_
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  dsimp only [α]
  simp only [radialTestFun_def, radialProfile_def, hxpos, ↓reduceIte]

private lemma norm_gradient_radialTestFun_sq {d : ℕ} {L : ℝ} (hL : 1 ≤ L)
    (y : EuclideanSpace ℝ (Fin d)) :
    ‖∇ (radialTestFun d L) y‖ ^ 2 =
      if 0 < ‖y‖ then (radialDerivFactor d L ‖y‖) ^ 2 else 0 := by
  by_cases hy : y = 0
  · subst hy
    have hzero : radialTestFun d L =ᶠ[𝓝 (0 : EuclideanSpace ℝ (Fin d))] 0 :=
      Filter.eventually_of_mem (Metric.ball_mem_nhds 0 (Real.exp_pos (L / 4))) fun x hx ↦
        radialTestFun_eq_zero_of_le_exp hL (mem_ball_zero_iff.mp hx).le
    have hgrad0 : ∇ (radialTestFun d L) 0 = 0 := by
      rw [hzero.gradient_eq]
      exact gradient_fun_const 0 0
    simp [hgrad0]
  · have hpos : 0 < ‖y‖ := norm_pos_iff.mpr hy
    simp only [hpos, ↓reduceIte]
    rw [(hasGradientAt_radialTestFun hL hy).gradient, norm_smul, Real.norm_eq_abs,
      abs_mul, abs_of_nonneg (inv_nonneg.mpr hpos.le), mul_assoc, inv_mul_cancel₀ hpos.ne',
      mul_one, sq_abs]

private lemma c_d_pos {d : ℕ} (hd : 1 ≤ d) :
    0 < (d : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hvol_pos : 0 < volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr zero_lt_one)
  have hvol_lt : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) < ⊤ :=
    MeasureTheory.measure_ball_lt_top
  have hreal_pos : 0 < volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    ENNReal.toReal_pos hvol_pos.ne' hvol_lt.ne
  exact mul_pos hdpos hreal_pos

private lemma radial_Ioi_change_var {d : ℕ} (hd : 1 ≤ d) {L : ℝ} (hL : 1 ≤ L) (g : ℝ → ℝ)
    (hg_cont : Continuous g) (hg_supp : ∀ u : ℝ, u ≤ 1 / 4 ∨ 3 / 4 ≤ u → g u = 0) :
    ∫ r in Ioi (0 : ℝ), r ^ (d - 1) *
        (if 0 < r then (r ^ (-(((d : ℝ) - 2) / 2) - 1)) ^ 2 * g (Real.log r / L) else 0) =
      L * ∫ u in (0 : ℝ)..1, g u := by
  have hLpos : 0 < L := by linarith
  let h : ℝ → ℝ := fun r ↦ r⁻¹ * g (Real.log r / L)
  have heq : EqOn
      (fun r : ℝ ↦ r ^ (d - 1) *
        (if 0 < r then (r ^ (-(((d : ℝ) - 2) / 2) - 1)) ^ 2 * g (Real.log r / L) else 0))
      h (Ioi 0) := by
    intro r hr
    have hrpos : 0 < r := hr
    have hd1 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
      rw [Nat.cast_pred (Nat.pos_of_ne_zero (by omega))]
    have hpow : r ^ (d - 1) * (r ^ (-(((d : ℝ) - 2) / 2) - 1)) ^ 2 = r⁻¹ := by
      rw [← Real.rpow_natCast r (d - 1), hd1, ← Real.rpow_two (r ^ _),
        ← Real.rpow_mul hrpos.le, ← Real.rpow_add hrpos]
      have hexp : (d : ℝ) - 1 + (-(((d : ℝ) - 2) / 2) - 1) * 2 = -1 := by ring
      rw [hexp, Real.rpow_neg_one]
    dsimp only [h]
    simp only [hrpos, ↓reduceIte]
    rw [← mul_assoc, hpow]
  have hsupp : ∀ r ∈ Ioi (0 : ℝ) \ Ioc 1 (Real.exp L), h r = 0 := by
    rintro r ⟨hrpos, hrn⟩
    dsimp only [h]
    have hgt : r ≤ 1 ∨ Real.exp L < r := by
      by_contra hcon
      push Not at hcon
      exact hrn ⟨hcon.1, hcon.2⟩
    rcases hgt with hr1 | hrexp
    · have hlog : Real.log r / L ≤ 1 / 4 := by
        have h1 : Real.log r ≤ 0 := Real.log_nonpos hrpos.le hr1
        exact (div_le_iff₀ hLpos).mpr (by linarith)
      rw [hg_supp _ (Or.inl hlog), mul_zero]
    · have hlog : 3 / 4 ≤ Real.log r / L := by
        have h1 : L < Real.log r := (Real.lt_log_iff_exp_lt hrpos).mpr hrexp
        exact (le_div_iff₀ hLpos).mpr (by linarith)
      rw [hg_supp _ (Or.inr hlog), mul_zero]
  have hsub : Ioc 1 (Real.exp L) ⊆ Ioi (0 : ℝ) := fun r hr ↦ lt_trans zero_lt_one hr.1
  rw [setIntegral_congr_fun measurableSet_Ioi heq,
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi hsub hsupp,
    ← intervalIntegral.integral_of_le (Real.one_le_exp hLpos.le)]
  let f : ℝ → ℝ := fun u ↦ Real.exp (L * u)
  let f' : ℝ → ℝ := fun u ↦ L * Real.exp (L * u)
  have hf_deriv : ∀ u ∈ uIcc (0 : ℝ) 1, HasDerivAt f (f' u) u := fun u _ ↦ by
    have hmul : HasDerivAt (fun t : ℝ ↦ L * t) L u := by
      simpa using (hasDerivAt_id u).const_mul L
    convert hmul.exp using 1
    dsimp [f']
    ring
  have hf'_cont : ContinuousOn f' (uIcc (0 : ℝ) 1) := by
    have hc : Continuous (fun u : ℝ ↦ L * Real.exp (L * u)) :=
      continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
    exact hc.continuousOn
  have hh_cont : ContinuousOn h (f '' uIcc (0 : ℝ) 1) := by
    refine ContinuousOn.mono ?_ (fun r hr ↦ by
      rcases hr with ⟨u, _, rfl⟩
      exact mem_Ioi.mpr (Real.exp_pos _))
    intro r hr
    have hrpos : 0 < r := hr
    have h1 : ContinuousAt (Inv.inv : ℝ → ℝ) r := continuousAt_inv₀ hrpos.ne'
    have h2 : ContinuousAt (fun x : ℝ ↦ g (Real.log x / L)) r :=
      (hg_cont.continuousAt).comp ((Real.continuousAt_log hrpos.ne').div_const L)
    exact (h1.mul h2).continuousWithinAt
  have hcomp := intervalIntegral.integral_comp_mul_deriv' hf_deriv hf'_cont hh_cont
  have hf0 : f 0 = 1 := by simp [f]
  have hf1 : f 1 = Real.exp L := by simp [f]
  rw [hf0, hf1] at hcomp
  rw [← hcomp, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  dsimp only [Function.comp_apply, h, f, f']
  have hexp_ne : Real.exp (L * u) ≠ 0 := (Real.exp_pos _).ne'
  rw [Real.log_exp, mul_div_cancel_left₀ _ hLpos.ne']
  field_simp [hexp_ne]

/-- Exact continuum Hardy mass integral of `radialTestFun d L` for `1 ≤ d` and `1 ≤ L`. -/
theorem integral_radialTestFun_div_norm_sq {d : ℕ} (hd : 1 ≤ d) {L : ℝ} (hL : 1 ≤ L) :
    ∫ y : EuclideanSpace ℝ (Fin d), (radialTestFun d L y / ‖y‖) ^ 2 =
      (d : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) *
        L * ∫ u in (0 : ℝ)..1, (radialBump u) ^ 2 := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := ⟨⟨EuclideanSpace.single ⟨0, hd⟩ 1, 0, fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v ⟨0, hd⟩) h
    simp at h0⟩⟩
  let φ : ℝ → ℝ := fun r ↦ (radialProfile d L r / r) ^ 2
  have hfun : (fun y : EuclideanSpace ℝ (Fin d) ↦ (radialTestFun d L y / ‖y‖) ^ 2) =
      fun y ↦ φ ‖y‖ := funext fun y ↦ by simp [φ, radialTestFun_def]
  rw [hfun, MeasureTheory.integral_fun_norm_addHaar (volume : Measure (EuclideanSpace ℝ (Fin d))) φ]
  simp only [finrank_euclideanSpace_fin, nsmul_eq_mul, smul_eq_mul]
  have hphi : EqOn (fun r : ℝ ↦ r ^ (d - 1) * φ r)
      (fun r : ℝ ↦ r ^ (d - 1) *
        (if 0 < r then (r ^ (-(((d : ℝ) - 2) / 2) - 1)) ^ 2 * (radialBump (Real.log r / L)) ^ 2
          else 0))
      (Ioi 0) := by
    intro r hr
    have hrpos : 0 < r := hr
    dsimp only [φ]
    simp only [radialProfile_def, hrpos, ↓reduceIte]
    have hrpow : r ^ (-(((d : ℝ) - 2) / 2)) / r = r ^ (-(((d : ℝ) - 2) / 2) - 1) := by
      rw [Real.rpow_sub hrpos, Real.rpow_one]
    rw [mul_div_right_comm, hrpow, mul_pow]
  rw [setIntegral_congr_fun measurableSet_Ioi hphi,
    radial_Ioi_change_var hd hL (fun u ↦ (radialBump u) ^ 2) (radialBump.continuous.pow 2)
      (fun u hu ↦ by
        rcases hu with hu | hu
        · rw [radialBump_eq_zero_of_le_quarter hu]; ring
        · rw [radialBump_eq_zero_of_three_quarters_le hu]; ring)]
  ring

/-- Strict positivity of the continuum Hardy mass integral of `radialTestFun d L`. -/
theorem integral_radialTestFun_div_norm_sq_pos {d : ℕ} (hd : 1 ≤ d) {L : ℝ} (hL : 1 ≤ L) :
    0 < ∫ y : EuclideanSpace ℝ (Fin d), (radialTestFun d L y / ‖y‖) ^ 2 := by
  rw [integral_radialTestFun_div_norm_sq hd hL]
  exact mul_pos (mul_pos (c_d_pos hd) (by linarith)) intervalIntegral_radialBump_sq_pos

/-- Exact continuum Dirichlet energy integral of `radialTestFun d L` for `1 ≤ d` and `1 ≤ L`. -/
theorem integral_norm_gradient_radialTestFun_sq {d : ℕ} (hd : 1 ≤ d) {L : ℝ} (hL : 1 ≤ L) :
    ∫ y : EuclideanSpace ℝ (Fin d), ‖∇ (radialTestFun d L) y‖ ^ 2 =
      (d : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) * L *
        (continuumHardyConst d * (∫ u in (0 : ℝ)..1, (radialBump u) ^ 2) +
          L⁻¹ ^ 2 * (∫ u in (0 : ℝ)..1, deriv radialBump u ^ 2)) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := ⟨⟨EuclideanSpace.single ⟨0, hd⟩ 1, 0, fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v ⟨0, hd⟩) h
    simp at h0⟩⟩
  let α : ℝ := ((d : ℝ) - 2) / 2
  let g : ℝ → ℝ := fun u ↦ (L⁻¹ * deriv radialBump u - α * radialBump u) ^ 2
  have hg_cont : Continuous g :=
    ((continuous_const.mul continuous_deriv_radialBump).sub
      (continuous_const.mul radialBump.continuous)).pow 2
  have hg_supp : ∀ u : ℝ, u ≤ 1 / 4 ∨ 3 / 4 ≤ u → g u = 0 := by
    intro u hu
    dsimp only [g]
    rcases hu with hu | hu
    · rw [radialBump_eq_zero_of_le_quarter hu, deriv_radialBump_eq_zero_of_le_quarter hu]; ring
    · rw [radialBump_eq_zero_of_three_quarters_le hu,
        deriv_radialBump_eq_zero_of_three_quarters_le hu]; ring
  let φ : ℝ → ℝ := fun r ↦ if 0 < r then (radialDerivFactor d L r) ^ 2 else 0
  have hfun : (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖∇ (radialTestFun d L) y‖ ^ 2) =
      fun y ↦ φ ‖y‖ := funext fun y ↦ norm_gradient_radialTestFun_sq hL y
  rw [hfun, MeasureTheory.integral_fun_norm_addHaar (volume : Measure (EuclideanSpace ℝ (Fin d))) φ]
  simp only [finrank_euclideanSpace_fin, nsmul_eq_mul, smul_eq_mul]
  have hphi : EqOn (fun r : ℝ ↦ r ^ (d - 1) * φ r)
      (fun r : ℝ ↦ r ^ (d - 1) *
        (if 0 < r then (r ^ (-α - 1)) ^ 2 * g (Real.log r / L) else 0)) (Ioi 0) := by
    intro r hr
    have hrpos : 0 < r := hr
    dsimp only [φ, radialDerivFactor, g, α]
    simp only [hrpos, ↓reduceIte, mul_pow]
  rw [setIntegral_congr_fun measurableSet_Ioi hphi, radial_Ioi_change_var hd hL g hg_cont hg_supp]
  have hi1 : IntervalIntegrable (fun u ↦ L⁻¹ ^ 2 * deriv radialBump u ^ 2) volume 0 1 :=
    (continuous_const.mul (continuous_deriv_radialBump.pow 2)).intervalIntegrable 0 1
  have hi2 : IntervalIntegrable
      (fun u ↦ 2 * L⁻¹ * α * (deriv radialBump u * radialBump u)) volume 0 1 := by
    have hc : Continuous (fun u ↦ 2 * L⁻¹ * α * (deriv radialBump u * radialBump u)) :=
      continuous_const.mul (continuous_deriv_radialBump.mul radialBump.continuous)
    exact hc.intervalIntegrable 0 1
  have hi3 : IntervalIntegrable (fun u ↦ α ^ 2 * (radialBump u) ^ 2) volume 0 1 :=
    (continuous_const.mul (radialBump.continuous.pow 2)).intervalIntegrable 0 1
  have hsplit : ∫ u in (0 : ℝ)..1, g u =
      (∫ u in (0 : ℝ)..1, L⁻¹ ^ 2 * deriv radialBump u ^ 2) -
        (∫ u in (0 : ℝ)..1, 2 * L⁻¹ * α * (deriv radialBump u * radialBump u)) +
        (∫ u in (0 : ℝ)..1, α ^ 2 * (radialBump u) ^ 2) := by
    have hg_eq : ∀ u : ℝ, g u =
        L⁻¹ ^ 2 * deriv radialBump u ^ 2 -
          2 * L⁻¹ * α * (deriv radialBump u * radialBump u) +
          α ^ 2 * (radialBump u) ^ 2 := fun u ↦ by dsimp [g]; ring
    simp_rw [hg_eq]
    rw [intervalIntegral.integral_add (hi1.sub hi2) hi3, intervalIntegral.integral_sub hi1 hi2]
  rw [hsplit, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral_deriv_radialBump_mul, mul_zero, sub_zero]
  have hconst : α ^ 2 = continuumHardyConst d := by
    rw [continuumHardyConst_def]
    dsimp [α]; ring
  rw [hconst]
  ring

/-- Exact continuum Rayleigh quotient identity for `radialTestFun d L` (`1 ≤ d`, `1 ≤ L`). -/
theorem continuum_rayleigh_radialTestFun {d : ℕ} (hd : 1 ≤ d) {L : ℝ} (hL : 1 ≤ L) :
    (∫ y : EuclideanSpace ℝ (Fin d), ‖∇ (radialTestFun d L) y‖ ^ 2) /
        (∫ y : EuclideanSpace ℝ (Fin d), (radialTestFun d L y / ‖y‖) ^ 2) =
      continuumHardyConst d +
        L⁻¹ ^ 2 * (∫ u in (0 : ℝ)..1, deriv radialBump u ^ 2) /
          (∫ u in (0 : ℝ)..1, (radialBump u) ^ 2) := by
  have hLpos : 0 < L := by linarith
  have hcd_ne : ((d : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)) ≠ 0 :=
    (c_d_pos hd).ne'
  have hphi_ne : (∫ u in (0 : ℝ)..1, (radialBump u) ^ 2) ≠ 0 :=
    intervalIntegral_radialBump_sq_pos.ne'
  rw [integral_norm_gradient_radialTestFun_sq hd hL, integral_radialTestFun_div_norm_sq hd hL]
  have hmul : (d : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) * L ≠ 0 :=
    mul_ne_zero hcd_ne hLpos.ne'
  rw [mul_div_mul_left _ _ hmul, add_div, mul_div_cancel_right₀ _ hphi_ne, mul_div_assoc]

/-! ### 3. Lattice sampling and continuum upper bound -/

/-- Lattice-sampled finitely supported test function `x ↦ (radialTestFun d L (x / N) : ℂ)`
on `ℤ^d`. -/
def sampledTestFinsupp (d : ℕ) (L : ℝ) (N : ℕ) : (Fin d → ℤ) →₀ ℂ :=
  Finsupp.onFinset
    (latticeRiemannCube d (Nat.ceil (Real.exp L) + 1) N)
    (fun x ↦ (radialTestFun d L (WithLp.toLp 2 (fun j ↦ (x j : ℝ) / N)) : ℂ))
    (fun x hx ↦ by
      rw [mem_latticeRiemannCube]
      let y : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun j ↦ (x j : ℝ) / N)
      have hne : radialTestFun d L y ≠ 0 := fun h0 ↦ hx (by simp [y, h0])
      rw [radialTestFun_def, radialProfile_def] at hne
      split_ifs at hne with hpos
      · have hN : N ≠ 0 := by
          intro hN0
          subst hN0
          have hy0 : y = 0 := by ext j; simp [y]
          rw [hy0, norm_zero] at hpos
          exact lt_irrefl 0 hpos
        have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
        have hmem : Real.log ‖y‖ / L ∈ Metric.ball (1 / 2 : ℝ) (1 / 4) := by
          rw [show (1 / 4 : ℝ) = radialBump.rOut from rfl, ← radialBump.support_eq,
            Function.mem_support]
          intro hb
          exact hne (by simp [hb])
        rw [mem_ball, Real.dist_eq, abs_lt] at hmem
        have hnorm_lt : ‖y‖ < (Nat.ceil (Real.exp L) + 1 : ℕ) := by
          rcases lt_trichotomy L 0 with hLneg | rfl | hLpos
          · have hlog : Real.log ‖y‖ < L / 4 := by
              have h1 : 1 / 4 < Real.log ‖y‖ / L := by linarith [hmem.1]
              have h2 := (lt_div_iff_of_neg hLneg).mp h1
              linarith
            have hlt1 : ‖y‖ < 1 := by
              simpa using (Real.log_lt_iff_lt_exp hpos).mp (by linarith : Real.log ‖y‖ < 0)
            have hM1 : (1 : ℝ) ≤ (Nat.ceil (Real.exp L) + 1 : ℕ) := by norm_cast; omega
            exact hlt1.trans_le hM1
          · exfalso
            rw [div_zero] at hmem
            linarith [hmem.1]
          · have hlog : Real.log ‖y‖ < L := by
              have h1 : Real.log ‖y‖ / L < 3 / 4 := by linarith [hmem.2]
              have h2 := (div_lt_iff₀ hLpos).mp h1
              linarith
            have hexp : ‖y‖ < Real.exp L := (Real.log_lt_iff_lt_exp hpos).mp hlog
            have hceil : Real.exp L ≤ (Nat.ceil (Real.exp L) : ℝ) := Nat.le_ceil _
            have hsucc : (Nat.ceil (Real.exp L) : ℝ) < (Nat.ceil (Real.exp L) + 1 : ℕ) := by
              push_cast; linarith
            exact hexp.trans (hceil.trans_lt hsucc)
        intro j
        have hjnorm : |(x j : ℝ)| / N ≤ ‖y‖ := by
          simpa [y, Real.norm_eq_abs] using PiLp.norm_apply_le y j
        have hjlt : |(x j : ℝ)| / N < (Nat.ceil (Real.exp L) + 1 : ℕ) :=
          hjnorm.trans_lt hnorm_lt
        have hjbd : |((x j : ℤ) : ℝ)| < ((Nat.ceil (Real.exp L) + 1) * N : ℕ) := by
          push_cast at hjlt ⊢
          exact (div_lt_iff₀ hNpos).mp hjlt
        have habs := abs_lt.mp hjbd
        exact ⟨by exact_mod_cast habs.1.le, by exact_mod_cast habs.2.le⟩
      · exact False.elim (hne rfl))

@[simp]
theorem sampledTestFinsupp_apply (d : ℕ) (L : ℝ) (N : ℕ) (x : Fin d → ℤ) :
    sampledTestFinsupp d L N x =
      (radialTestFun d L (WithLp.toLp 2 (fun j ↦ (x j : ℝ) / N)) : ℂ) := by rfl

/-- The sampled test function vanishes at the origin. -/
theorem sampledTestFinsupp_zero_apply (d : ℕ) (L : ℝ) (N : ℕ) :
    sampledTestFinsupp d L N 0 = 0 := by
  rw [sampledTestFinsupp_apply]
  have hy : WithLp.toLp 2 (fun j : Fin d ↦ ((0 : Fin d → ℤ) j : ℝ) / N) = 0 := by
    ext j; simp
  rw [hy, radialTestFun_def, radialProfile_def, norm_zero]
  simp only [lt_irrefl, ↓reduceIte, Complex.ofReal_zero]

/-- Convergence of the scaled discrete Hardy mass of `sampledTestFinsupp d L N` to the continuum
Hardy mass integral. -/
theorem tendsto_hardyMass_sampledTestFinsupp {d : ℕ} {L : ℝ} (hL : 1 ≤ L) :
    Tendsto
      (fun N : ℕ ↦ (N : ℝ) ^ (2 - (d : ℝ)) * hardyMass (sampledTestFinsupp d L N))
      atTop (𝓝 (∫ y : EuclideanSpace ℝ (Fin d), (radialTestFun d L y / ‖y‖) ^ 2)) := by
  let M : ℕ := Nat.ceil (Real.exp L) + 1
  let G : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ (radialTestFun d L y / ‖y‖) ^ 2
  have hGc : Continuous G := by
    rw [continuous_iff_continuousAt]
    intro y
    rcases eq_or_ne y 0 with rfl | hy
    · have hzero : G =ᶠ[𝓝 (0 : EuclideanSpace ℝ (Fin d))] 0 := by
        refine Filter.eventually_of_mem (Metric.ball_mem_nhds 0 zero_lt_one) fun x hx ↦ ?_
        simp [G, radialTestFun_eq_zero_of_mem_ball_one hL hx]
      exact (continuousAt_const (y := (0 : ℝ))).congr hzero.symm
    · have hcont : ContinuousAt (radialTestFun d L) y :=
        (contDiff_radialTestFun hL).continuous.continuousAt
      exact ((hcont.div continuous_norm.continuousAt (norm_ne_zero_iff.mpr hy)).pow 2)
  have hGM : ∀ y : EuclideanSpace ℝ (Fin d), (M : ℝ) ≤ ‖y‖ → G y = 0 := fun y hy ↦ by
    have hexp : Real.exp L ≤ (M : ℝ) := by
      have h1 : Real.exp L ≤ (Nat.ceil (Real.exp L) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (Real.exp L) : ℝ) ≤ M := by
        dsimp [M]; push_cast; linarith
      exact h1.trans h2
    simp [G, radialTestFun_eq_zero_of_exp_le hL (hexp.trans hy)]
  have hlim := tendsto_euclidLatticeRiemannSum_integral G hGc hGM
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hS : (sampledTestFinsupp d L N).support.erase 0 ⊆ (latticeRiemannCube d M N).erase 0 :=
    Finset.erase_subset_erase 0 Finsupp.support_onFinset_subset
  have h0 : (0 : Fin d → ℤ) ∉ (latticeRiemannCube d M N).erase 0 := Finset.notMem_erase 0 _
  rw [hardyMass_eq_sum_of_subset _ hS h0]
  have hterm : ∀ x ∈ (latticeRiemannCube d M N).erase 0,
      ‖sampledTestFinsupp d L N x‖ ^ 2 / (latticeNormSq x : ℝ) =
        (N : ℝ) ^ (-2 : ℝ) * G (WithLp.toLp 2 (fun j ↦ (x j : ℝ) / N)) := by
    intro x _
    have hcast : (latticeNormSq x : ℝ) =
        (N : ℝ) ^ 2 * ‖WithLp.toLp 2 (fun j ↦ (x j : ℝ) / N)‖ ^ 2 := by
      rw [cast_latticeNormSq, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change ((x j : ℝ) ^ 2) = (N : ℝ) ^ 2 * ((x j : ℝ) / N) ^ 2
      field_simp [hNpos.ne']
    have hnorm : ‖sampledTestFinsupp d L N x‖ ^ 2 =
        (radialTestFun d L (WithLp.toLp 2 (fun j ↦ (x j : ℝ) / N))) ^ 2 := by
      rw [sampledTestFinsupp_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [hnorm, hcast]
    dsimp only [G]
    rw [Real.rpow_neg hNpos.le, Real.rpow_two, div_pow]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have h0term : G (WithLp.toLp 2 (fun j : Fin d ↦ ((0 : Fin d → ℤ) j : ℝ) / N)) = 0 := by
    have hy0 : WithLp.toLp 2 (fun j : Fin d ↦ ((0 : Fin d → ℤ) j : ℝ) / N) = 0 := by
      ext j; simp
    rw [hy0]
    simp [G]
  have h0mem : (0 : Fin d → ℤ) ∈ latticeRiemannCube d M N := by
    rw [mem_latticeRiemannCube]
    intro j
    have hMN : (0 : ℤ) ≤ ((M * N : ℕ) : ℤ) := Int.natCast_nonneg _
    simp only [Pi.zero_apply]
    exact ⟨by linarith, hMN⟩
  have hadd0 : ∑ x ∈ (latticeRiemannCube d M N).erase 0,
      G (WithLp.toLp 2 (fun j ↦ (x j : ℝ) / N)) =
      ∑ x ∈ latticeRiemannCube d M N, G (WithLp.toLp 2 (fun j ↦ (x j : ℝ) / N)) := by
    rw [← Finset.add_sum_erase _ _ h0mem, h0term, zero_add]
  rw [hadd0, ← mul_assoc, ← Real.rpow_add hNpos, show (2 - (d : ℝ)) + (-2 : ℝ) = -(d : ℝ) by ring]

private lemma edgeSupport_sampledTestFinsupp_subset {d N : ℕ} (hN : 1 ≤ N) (L : ℝ) :
    edgeSupport (sampledTestFinsupp d L N) ⊆
      latticeRiemannCube d (Nat.ceil (Real.exp L) + 2) N := by
  let M : ℕ := Nat.ceil (Real.exp L) + 1
  intro x hx
  rw [mem_latticeRiemannCube]
  rcases (mem_edgeSupport_iff _ x).mp hx with hx0 | ⟨j, hj⟩
  · have hxM : x ∈ latticeRiemannCube d M N :=
      Finsupp.support_onFinset_subset (Finsupp.mem_support_iff.mpr hx0)
    rw [mem_latticeRiemannCube] at hxM
    intro i
    have hMM'z : ((M * N : ℕ) : ℤ) ≤ (((M + 1) * N : ℕ) : ℤ) := by
      exact_mod_cast Nat.mul_le_mul_right N (Nat.le_succ M)
    exact ⟨by linarith [(hxM i).1], by linarith [(hxM i).2]⟩
  · have hjM : x + Pi.single j 1 ∈ latticeRiemannCube d M N :=
      Finsupp.support_onFinset_subset (Finsupp.mem_support_iff.mpr hj)
    rw [mem_latticeRiemannCube] at hjM
    intro i
    have hi := hjM i
    have hle : ((M * N : ℕ) : ℤ) + 1 ≤ (((M + 1) * N : ℕ) : ℤ) := by
      exact_mod_cast (by nlinarith [hN] : M * N + 1 ≤ (M + 1) * N)
    by_cases hij : i = j
    · subst hij; simp only [Pi.add_apply, Pi.single_eq_same] at hi
      exact ⟨by linarith [hi.1], by linarith [hi.2]⟩
    · simp only [Pi.add_apply, Pi.single_eq_of_ne hij, add_zero] at hi
      exact ⟨by linarith [hi.1], by linarith [hi.2]⟩

private lemma radialTestFun_fderiv_props {d : ℕ} {L : ℝ} (hL : 1 ≤ L) :
    let φ := radialTestFun d L
    Continuous (fderiv ℝ φ) ∧ UniformContinuous (fderiv ℝ φ) ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ z : EuclideanSpace ℝ (Fin d), ‖fderiv ℝ φ z‖ ≤ C) ∧
      (∀ y : EuclideanSpace ℝ (Fin d),
        (Nat.ceil (Real.exp L) + 2 : ℕ) ≤ ‖y‖ → ‖∇ φ y‖ ^ 2 = 0) := by
  let φ := radialTestFun d L
  have hφ_cd : ContDiff ℝ (⊤ : ℕ∞) φ := contDiff_radialTestFun hL
  have hfd_cont : Continuous (fderiv ℝ φ) := hφ_cd.continuous_fderiv (by simp)
  have hfd_zero : ∀ y : EuclideanSpace ℝ (Fin d), Real.exp L < ‖y‖ → fderiv ℝ φ y = 0 := by
    intro y hy
    have hzero : φ =ᶠ[𝓝 y] 0 := by
      refine Filter.eventually_of_mem (isOpen_lt continuous_const continuous_norm |>.mem_nhds hy)
        fun z hz ↦ radialTestFun_eq_zero_of_exp_le hL (le_of_lt hz)
    exact hzero.fderiv_eq.trans (fderiv_const_apply (0 : ℝ))
  have hfd_cpt : HasCompactSupport (fderiv ℝ φ) := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) (Real.exp L)) fun y hy ↦ ?_
    rw [Function.mem_support] at hy; rw [mem_closedBall_zero_iff]
    by_contra hgt; push Not at hgt; exact hy (hfd_zero y hgt)
  obtain ⟨C₀, hC₀⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) (Real.exp L)).bddAbove_image
      hfd_cont.norm.continuousOn
  refine ⟨hfd_cont, hfd_cpt.uniformContinuous_of_continuous hfd_cont,
    ⟨max C₀ 0, le_max_right _ _, fun z ↦ ?_⟩, fun y hy ↦ ?_⟩
  · by_cases hz : z ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) (Real.exp L)
    · exact (hC₀ ⟨z, hz, rfl⟩).trans (le_max_left _ _)
    · rw [mem_closedBall_zero_iff, not_le] at hz; rw [hfd_zero z hz, norm_zero]
      exact le_max_right _ _
  · have hexp : Real.exp L < ‖y‖ := by
      have h1 : Real.exp L ≤ (Nat.ceil (Real.exp L) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (Real.exp L) : ℝ) < ((Nat.ceil (Real.exp L) + 2 : ℕ) : ℝ) := by
        push_cast; linarith
      exact h1.trans_lt (h2.trans_le hy)
    have hgrad : ∇ φ y = 0 := by
      rw [← (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).injective.eq_iff,
        toDual_gradient, hfd_zero y hexp, map_zero]
    dsimp only [φ] at hgrad
    simp [hgrad]

private lemma dirichletEnergy_sampledTestFinsupp_eq {d N : ℕ} (hN : 1 ≤ N) (L : ℝ) :
    (N : ℝ) ^ (2 - (d : ℝ)) * dirichletEnergy (sampledTestFinsupp d L N) =
      (N : ℝ) ^ (-(d : ℝ)) *
        ∑ x ∈ latticeRiemannCube d (Nat.ceil (Real.exp L) + 2) N,
          ∑ j : Fin d,
            ((N : ℝ) * (radialTestFun d L
              (WithLp.toLp 2 (fun i ↦ (x i : ℝ) / N) +
                (N : ℝ)⁻¹ • EuclideanSpace.basisFun (Fin d) ℝ j) -
              radialTestFun d L (WithLp.toLp 2 (fun i ↦ (x i : ℝ) / N)))) ^ 2 := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [dirichletEnergy_eq_sum_of_subset _ (edgeSupport_sampledTestFinsupp_subset hN L)]
  have hterm : ∀ x : Fin d → ℤ, ∀ j : Fin d,
      ‖sampledTestFinsupp d L N (x + Pi.single j 1) - sampledTestFinsupp d L N x‖ ^ 2 =
        (N : ℝ) ^ (-2 : ℝ) *
          ((N : ℝ) * (radialTestFun d L
            (WithLp.toLp 2 (fun i ↦ (x i : ℝ) / N) +
              (N : ℝ)⁻¹ • EuclideanSpace.basisFun (Fin d) ℝ j) -
            radialTestFun d L (WithLp.toLp 2 (fun i ↦ (x i : ℝ) / N)))) ^ 2 := by
    intro x j
    have hshift : WithLp.toLp 2 (fun i ↦ (((x + Pi.single j 1 : Fin d → ℤ) i : ℝ) / N)) =
        WithLp.toLp 2 (fun i ↦ (x i : ℝ) / N) +
          (N : ℝ)⁻¹ • EuclideanSpace.basisFun (Fin d) ℝ j := by
      ext i
      simp only [EuclideanSpace.basisFun_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        EuclideanSpace.single, PiLp.single_apply, Pi.add_apply, Pi.single_apply]
      by_cases hij : i = j
      · subst hij; simp only [↓reduceIte, Int.cast_add, Int.cast_one, mul_one]; ring
      · simp only [hij, ↓reduceIte, add_zero, mul_zero]
    rw [sampledTestFinsupp_apply, sampledTestFinsupp_apply, hshift, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs, sq_abs]
    change (radialTestFun d L _ - radialTestFun d L _) ^ 2 = _
    rw [mul_pow, Real.rpow_neg hNpos.le, Real.rpow_two, ← mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero 2 hNpos.ne'), one_mul]
  simp_rw [hterm, ← Finset.mul_sum, ← mul_assoc, ← Real.rpow_add hNpos,
    show (2 - (d : ℝ)) + (-2 : ℝ) = -(d : ℝ) by ring]

/-- Convergence of the scaled discrete Dirichlet energy of `sampledTestFinsupp d L N` to the
continuum Dirichlet energy integral. -/
theorem tendsto_dirichletEnergy_sampledTestFinsupp {d : ℕ} (hd : 1 ≤ d) {L : ℝ} (hL : 1 ≤ L) :
    Tendsto
      (fun N : ℕ ↦ (N : ℝ) ^ (2 - (d : ℝ)) * dirichletEnergy (sampledTestFinsupp d L N))
      atTop (𝓝 (∫ y : EuclideanSpace ℝ (Fin d), ‖∇ (radialTestFun d L) y‖ ^ 2)) := by
  let φ := radialTestFun d L
  let M' : ℕ := Nat.ceil (Real.exp L) + 2
  have hφ_diff : Differentiable ℝ φ := (contDiff_radialTestFun hL).differentiable (by simp)
  obtain ⟨hfd_cont, hfd_uc, ⟨C, hC0, hC_bd⟩, hgrad_supp⟩ := radialTestFun_fderiv_props hL
  have hgrad_cont : Continuous (fun y ↦ ‖∇ φ y‖ ^ 2) := by
    have hEq : ∇ φ = fun y ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm
        (fderiv ℝ φ y) := rfl
    rw [hEq]
    exact (((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp
      hfd_cont).norm).pow 2
  have hRiem := tendsto_euclidLatticeRiemannSum_integral (M := M') (fun y ↦ ‖∇ φ y‖ ^ 2)
    hgrad_cont hgrad_supp
  rw [Metric.tendsto_atTop] at hRiem ⊢
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := hRiem (ε / 2) (half_pos hε)
  let Cvol : ℝ := (2 * (M' : ℝ) + 1) ^ d
  have hCvol : 0 < Cvol := by positivity
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  let K : ℝ := Cvol * d
  have hK : 0 < K := mul_pos hCvol hd_pos
  let η : ℝ := min 1 (ε / (4 * K * (1 + 2 * C)))
  have hη : 0 < η := lt_min zero_lt_one (by positivity)
  obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuous_iff.mp hfd_uc η hη
  obtain ⟨N₁, hN₁⟩ := exists_nat_one_div_lt hδ
  refine ⟨max N₀ (N₁ + 1), fun N hN ↦ ?_⟩
  have hN_N0 : N₀ ≤ N := (le_max_left _ _).trans hN
  have hN_N1 : N₁ + 1 ≤ N := (le_max_right _ _).trans hN
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hinv_lt : (N : ℝ)⁻¹ < δ := by
    have hle : (N₁ + 1 : ℝ) ≤ N := by exact_mod_cast hN_N1
    rw [one_div] at hN₁
    exact (inv_anti₀ (by positivity) hle).trans_lt hN₁
  let cube := latticeRiemannCube d M' N
  let xPt (x : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun i ↦ (x i : ℝ) / N)
  let eVec (j : Fin d) : EuclideanSpace ℝ (Fin d) := EuclideanSpace.basisFun (Fin d) ℝ j
  have heVec_norm : ∀ j : Fin d, ‖eVec j‖ = 1 := fun j ↦
    (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.1 j
  have hGradSum : ∀ y : EuclideanSpace ℝ (Fin d),
      ∑ j : Fin d, (fderiv ℝ φ y (eVec j)) ^ 2 = ‖∇ φ y‖ ^ 2 := fun y ↦ by
    rw [EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have heq : fderiv ℝ φ y (eVec j) = (∇ φ y) j :=
      (inner_gradient_left (f := φ) (x := y) (y := eVec j)).symm.trans
        (EuclideanSpace.inner_basisFun_real (Fin d) (∇ φ y) j)
    rw [heq]
  have hSqDiff : ∀ x ∈ cube, ∀ j : Fin d,
      |((N : ℝ) * (φ (xPt x + (N : ℝ)⁻¹ • eVec j) - φ (xPt x))) ^ 2 -
          (fderiv ℝ φ (xPt x) (eVec j)) ^ 2| ≤ η * (1 + 2 * C) := by
    intro x _ j
    let h := (N : ℝ)⁻¹ • eVec j
    have hh_norm : ‖h‖ = (N : ℝ)⁻¹ := by
      dsimp [h]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hNpos), heVec_norm j, mul_one]
    have hball_bd : ∀ z ∈ closedBall (xPt x) (N : ℝ)⁻¹,
        ‖fderiv ℝ φ z - fderiv ℝ φ (xPt x)‖ ≤ η := fun z hz ↦ by
      rw [mem_closedBall] at hz; rw [← dist_eq_norm]
      exact (huc (hz.trans_lt hinv_lt)).le
    have hmvt := (convex_closedBall (xPt x) (N : ℝ)⁻¹).norm_image_sub_le_of_norm_fderiv_le'
      (fun z _ ↦ hφ_diff z) hball_bd
      (mem_closedBall_self (inv_nonneg.mpr hNpos.le))
      (mem_closedBall.mpr (by rw [dist_add_self_left, hh_norm]))
    rw [add_comm h (xPt x), add_sub_cancel_left, hh_norm, Real.norm_eq_abs] at hmvt
    have hlin : fderiv ℝ φ (xPt x) h = (N : ℝ)⁻¹ * fderiv ℝ φ (xPt x) (eVec j) := by
      dsimp [h]; rw [map_smul, smul_eq_mul]
    rw [hlin] at hmvt
    have hmul := mul_le_mul_of_nonneg_left hmvt hNpos.le
    rw [← abs_of_pos hNpos, ← abs_mul, abs_of_pos hNpos] at hmul
    have hdiff : |(N : ℝ) * (φ (xPt x + (N : ℝ)⁻¹ • eVec j) - φ (xPt x)) -
        fderiv ℝ φ (xPt x) (eVec j)| ≤ η := by
      convert hmul using 1
      · congr 1; dsimp [h]; field_simp [hNpos.ne']
      · field_simp [hNpos.ne']
    set a := (N : ℝ) * (φ (xPt x + (N : ℝ)⁻¹ • eVec j) - φ (xPt x))
    set b := fderiv ℝ φ (xPt x) (eVec j)
    have hb_bd : |b| ≤ C := by
      have h1 : ‖fderiv ℝ φ (xPt x) (eVec j)‖ ≤ ‖fderiv ℝ φ (xPt x)‖ * ‖eVec j‖ :=
        ContinuousLinearMap.le_opNorm _ _
      rw [heVec_norm j, mul_one, Real.norm_eq_abs] at h1
      exact h1.trans (hC_bd (xPt x))
    have hsum_bd : |a + b| ≤ 1 + 2 * C := by
      rw [show a + b = (a - b) + 2 * b by ring]
      calc
        |(a - b) + 2 * b| ≤ |a - b| + |2 * b| := abs_add_le _ _
        _ = |a - b| + 2 * |b| := by rw [abs_mul, abs_two]
        _ ≤ η + 2 * C := add_le_add hdiff (mul_le_mul_of_nonneg_left hb_bd zero_le_two)
        _ ≤ 1 + 2 * C := add_le_add (min_le_left _ _) le_rfl
    rw [show a ^ 2 - b ^ 2 = (a - b) * (a + b) by ring, abs_mul]
    exact mul_le_mul hdiff hsum_bd (abs_nonneg _) hη.le
  have hErr :
      dist ((N : ℝ) ^ (2 - (d : ℝ)) * dirichletEnergy (sampledTestFinsupp d L N))
        ((N : ℝ) ^ (-(d : ℝ)) * ∑ x ∈ cube, ‖∇ φ (xPt x)‖ ^ 2) < ε / 2 := by
    rw [dirichletEnergy_sampledTestFinsupp_eq hN1 L]
    simp_rw [← hGradSum]
    rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg (Real.rpow_nonneg hNpos.le _),
      ← Finset.sum_sub_distrib]
    calc
      (N : ℝ) ^ (-(d : ℝ)) *
          |∑ x ∈ cube,
            (∑ j : Fin d, ((N : ℝ) * (φ (xPt x + (N : ℝ)⁻¹ • eVec j) - φ (xPt x))) ^ 2 -
            ∑ j : Fin d, (fderiv ℝ φ (xPt x) (eVec j)) ^ 2)|
        ≤ (N : ℝ) ^ (-(d : ℝ)) *
            ∑ x ∈ cube, |∑ j : Fin d,
              ((N : ℝ) * (φ (xPt x + (N : ℝ)⁻¹ • eVec j) - φ (xPt x))) ^ 2 -
              ∑ j : Fin d, (fderiv ℝ φ (xPt x) (eVec j)) ^ 2| := by
            gcongr; exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ (N : ℝ) ^ (-(d : ℝ)) * ∑ x ∈ cube, ∑ j : Fin d, (η * (1 + 2 * C)) := by
            gcongr with x hx
            rw [← Finset.sum_sub_distrib]
            exact (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun j _ ↦ hSqDiff x hx j)
      _ = ((cube.card : ℝ) * (N : ℝ) ^ (-(d : ℝ))) * (d : ℝ) * (η * (1 + 2 * C)) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ Cvol * (d : ℝ) * (η * (1 + 2 * C)) := by gcongr; exact card_latticeRiemannCube_le hN1
      _ = K * (1 + 2 * C) * η := by dsimp [K]; ring
      _ ≤ K * (1 + 2 * C) * (ε / (4 * K * (1 + 2 * C))) := by gcongr; exact min_le_right _ _
      _ = ε / 4 := by
            have h12C : (1 + 2 * C) ≠ 0 := by linarith
            field_simp [hK.ne', h12C]
      _ < ε / 2 := by linarith
  exact (dist_triangle _ _ _).trans_lt (by linarith [hErr, hN₀ N hN_N0])

private lemma exists_seq_tendsto_of_one_le {d : ℕ} (hd : 1 ≤ d) :
    ∃ u : ℕ → ((Fin d → ℤ) →₀ ℂ),
      (∀ k : ℕ, u k 0 = 0 ∧ u k ≠ 0) ∧
      Tendsto (fun k : ℕ ↦ dirichletEnergy (u k) / hardyMass (u k))
        atTop (𝓝 (continuumHardyConst d)) := by
  let R₀ : ℝ :=
    (∫ u in (0 : ℝ)..1, deriv radialBump u ^ 2) / (∫ u in (0 : ℝ)..1, (radialBump u) ^ 2)
  have hseq : ∀ k : ℕ, ∃ N : ℕ,
      let L : ℝ := (k : ℝ) + 1
      sampledTestFinsupp d L N ≠ 0 ∧
      dist (dirichletEnergy (sampledTestFinsupp d L N) / hardyMass (sampledTestFinsupp d L N))
        (continuumHardyConst d + L⁻¹ ^ 2 * R₀) < ((k : ℝ) + 1)⁻¹ := by
    intro k
    let L : ℝ := (k : ℝ) + 1
    have hL : 1 ≤ L := by dsimp [L]; linarith
    have hMass := tendsto_hardyMass_sampledTestFinsupp (d := d) hL
    have hEner := tendsto_dirichletEnergy_sampledTestFinsupp hd hL
    have hMass_pos : 0 < ∫ y : EuclideanSpace ℝ (Fin d), (radialTestFun d L y / ‖y‖) ^ 2 :=
      integral_radialTestFun_div_norm_sq_pos hd hL
    have hQuot : Tendsto
        (fun N : ℕ ↦
          ((N : ℝ) ^ (2 - (d : ℝ)) * dirichletEnergy (sampledTestFinsupp d L N)) /
            ((N : ℝ) ^ (2 - (d : ℝ)) * hardyMass (sampledTestFinsupp d L N)))
        atTop (𝓝 (continuumHardyConst d + L⁻¹ ^ 2 * R₀)) := by
      have hdiv := hEner.div hMass hMass_pos.ne'
      rw [continuum_rayleigh_radialTestFun hd hL, mul_div_assoc] at hdiv
      exact hdiv
    have hev1 : ∀ᶠ N : ℕ in atTop, 1 ≤ N := eventually_ge_atTop 1
    have hev2 : ∀ᶠ N : ℕ in atTop,
        0 < (N : ℝ) ^ (2 - (d : ℝ)) * hardyMass (sampledTestFinsupp d L N) :=
      hMass.eventually (Ioi_mem_nhds hMass_pos)
    have hev3 : ∀ᶠ N : ℕ in atTop,
        dist (((N : ℝ) ^ (2 - (d : ℝ)) * dirichletEnergy (sampledTestFinsupp d L N)) /
            ((N : ℝ) ^ (2 - (d : ℝ)) * hardyMass (sampledTestFinsupp d L N)))
          (continuumHardyConst d + L⁻¹ ^ 2 * R₀) < ((k : ℝ) + 1)⁻¹ :=
      hQuot.eventually (Metric.ball_mem_nhds _ (by positivity))
    obtain ⟨N, hN1, hNpos_prod, hdist⟩ := (hev1.and (hev2.and hev3)).exists
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
    have hpow_pos : 0 < (N : ℝ) ^ (2 - (d : ℝ)) := Real.rpow_pos_of_pos hNpos _
    have hm_pos : 0 < hardyMass (sampledTestFinsupp d L N) :=
      (mul_pos_iff_of_pos_left hpow_pos).mp hNpos_prod
    have hne : sampledTestFinsupp d L N ≠ 0 := by
      intro hz
      rw [hz, hardyMass_zero] at hm_pos
      exact lt_irrefl 0 hm_pos
    refine ⟨N, hne, ?_⟩
    rwa [mul_div_mul_left _ _ hpow_pos.ne'] at hdist
  choose N hN using hseq
  let u : ℕ → ((Fin d → ℤ) →₀ ℂ) := fun k ↦ sampledTestFinsupp d ((k : ℝ) + 1) (N k)
  refine ⟨u, fun k ↦ ⟨sampledTestFinsupp_zero_apply d ((k : ℝ) + 1) (N k), (hN k).1⟩, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hinv : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  have htail : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹ + (((k : ℝ) + 1)⁻¹) ^ 2 * |R₀|)
      atTop (𝓝 0) := by
    simpa using hinv.add ((hinv.pow 2).mul_const |R₀|)
  rw [Metric.tendsto_atTop] at htail
  obtain ⟨K, hK⟩ := htail ε hε
  refine ⟨K, fun k hk ↦ ?_⟩
  have hbound : dist (dirichletEnergy (u k) / hardyMass (u k)) (continuumHardyConst d) ≤
      ((k : ℝ) + 1)⁻¹ + (((k : ℝ) + 1)⁻¹) ^ 2 * |R₀| := by
    refine (dist_triangle _ (continuumHardyConst d + (((k : ℝ) + 1)⁻¹) ^ 2 * R₀) _).trans ?_
    have h1 := (hN k).2.le
    have h2 : dist (continuumHardyConst d + (((k : ℝ) + 1)⁻¹) ^ 2 * R₀) (continuumHardyConst d) =
        (((k : ℝ) + 1)⁻¹) ^ 2 * |R₀| := by
      rw [Real.dist_eq, add_sub_cancel_left, abs_mul, abs_of_nonneg (sq_nonneg _)]
    linarith
  have hK' := hK k hk
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hK'
  exact hbound.trans_lt hK'

/-- Existence of a sequence of origin-vanishing nonzero finitely supported functions whose
discrete Rayleigh quotients converge to `PaperLib.Lattice.continuumHardyConst d` for `d ≥ 3`. -/
theorem exists_seq_tendsto_discreteHardyConst (d : ℕ) (hd : 3 ≤ d) :
    ∃ u : ℕ → ((Fin d → ℤ) →₀ ℂ),
      (∀ k : ℕ, u k 0 = 0 ∧ u k ≠ 0) ∧
      Tendsto (fun k : ℕ ↦ dirichletEnergy (u k) / hardyMass (u k))
        atTop (𝓝 (continuumHardyConst d)) :=
  exists_seq_tendsto_of_one_le (by omega)

/-- Continuum upper bound `discreteHardyConst d ≤ continuumHardyConst d` for every `d ≥ 3`. -/
theorem discreteHardyConst_le (d : ℕ) (hd : 3 ≤ d) :
    discreteHardyConst d ≤ continuumHardyConst d := by
  obtain ⟨u, hu, hlim⟩ := exists_seq_tendsto_discreteHardyConst d hd
  have hd1 : 1 ≤ d := by omega
  refine ge_of_tendsto hlim (Eventually.of_forall fun k ↦ ?_)
  have hmass : 0 < hardyMass (u k) := hardyMass_pos_of_ne_zero (hu k).1 (hu k).2
  exact (le_div_iff₀ hmass).mpr (mul_hardyMass_le_dirichletEnergy hd1 (hu k).1)

end PaperLib.Lattice
