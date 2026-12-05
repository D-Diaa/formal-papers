module

public import PaperLib.Analysis.PDE.CaffarelliSilvestre.MinPrinciple
public import PaperLib.Analysis.PDE.CaffarelliSilvestre.Polynomial
public import PaperLib.Analysis.PDE.CaffarelliSilvestre.RieszRegularity

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Caffarelli–Silvestre Thin Obstacle Problems, Perron Infimum, and Excised Comparison

Localized and global Caffarelli–Silvestre thin obstacle problems on `ℝ^{N+1}`: bridges linking
algebraic `L_a`-harmonic polynomials and surface Riesz potentials to the Neumann-tested
distributional operator `L_a`, localized/global formulations and shift invariance, Perron
supersolution families and infima, Riesz-barrier nonemptiness of the Perron family, and
unconditional excised-domain boundary minimum comparison principles proved under standard Lean
axioms.

## Main definitions

- `PaperLib.Analysis.PDE.CaffarelliSilvestre.IsVerticallySymmetricSet`: invariance of a subset of
  `ℝ^{N+1}` under vertical reflection across `{x_{N+1} = 0}`.
- `PaperLib.Analysis.PDE.CaffarelliSilvestre.IsLocalizedThinObstacleSupersol`,
  `PaperLib.Analysis.PDE.CaffarelliSilvestre.SolvesLocalizedThinObstacle`,
  `PaperLib.Analysis.PDE.CaffarelliSilvestre.SolvesGlobalThinObstacle`,
  `PaperLib.Analysis.PDE.CaffarelliSilvestre.SolvesThinObstacleZeroAtInfty`: localized and global
  `L_a` thin obstacle supersolutions and solutions.
- `PaperLib.Analysis.PDE.CaffarelliSilvestre.perronSupersolFamily`,
  `PaperLib.Analysis.PDE.CaffarelliSilvestre.perronInfimum`: Perron supersolution family and its
  pointwise infimum.

## Main results

- **Bridges** (in `PaperLib.Analysis.PDE.CaffarelliSilvestre`):
  `isVerticallyEven_evalEuclidean_iff`, `evalEuclidean_restrictHorizontalPoly_eq_thinEmbed`,
  `caffarelliSilvestreOp_evalEuclidean_eq`,
  `isDistributionalLaHarmonic_evalEuclidean_of_laPolyOp_eq_zero`,
  `isDistributionalLaHarmonic_evalEuclidean_iff`,
  `isDistributionalLaHarmonic_evalEuclidean_laHarmonicExt`,
  `thinRieszKernel_eq_norm_sub_thinEmbed`, `thinRieszKernel_apply_thinEmbed`,
  `thinRieszPotential_isVerticallyEven`, `isDistributionalLaHarmonic_thinRieszKernel`,
  `exists_pos_le_thinRieszPotential_const_thinEmbed`.
- **Thin obstacle API & shift invariance** (in `PaperLib.Analysis.PDE.CaffarelliSilvestre`):
  `solvesGlobalThinObstacle_add_iff_of_harmonic`,
  `SolvesThinObstacleZeroAtInfty.solvesLocalizedThinObstacle`,
  `SolvesGlobalThinObstacle.solvesLocalizedThinObstacle`.
- **Perron family & infimum**:
  `PaperLib.Analysis.PDE.CaffarelliSilvestre.perronInfimum_le_of_mem`,
  `PaperLib.Analysis.PDE.CaffarelliSilvestre.le_perronInfimum_of_forall_le`,
  `PaperLib.Analysis.PDE.CaffarelliSilvestre.perronInfimum_nonneg_of_forall_nonneg`,
  `PaperLib.Analysis.PDE.CaffarelliSilvestre.isVerticallyEven_perronInfimum`,
  `PaperLib.Analysis.PDE.CaffarelliSilvestre.le_perronInfimum_thinEmbed`,
  `PaperLib.Analysis.PDE.CaffarelliSilvestre.tendsto_perronInfimum_atTop`,
  `PaperLib.Analysis.PDE.CaffarelliSilvestre.zero_mem_perronSupersolFamily_of_nonpos`,
  `PaperLib.Analysis.PDE.CaffarelliSilvestre.nonempty_perronSupersolFamily`.
- **Excised comparison & global minimum principles**:
  `PaperLib.Analysis.PDE.CaffarelliSilvestre.le_on_of_excised_harmonic_of_supersol`,
  `PaperLib.Analysis.PDE.CaffarelliSilvestre.le_on_of_solvesLocalizedThinObstacle`,
  `PaperLib.Analysis.PDE.CaffarelliSilvestre.nonneg_of_isDistributionalLaSupersol_of_tendsto_zero`,
  `PaperLib.Analysis.PDE.CaffarelliSilvestre.nonneg_of_excised_ball_supersol`.
- **Non-vacuity & witnesses**:
  `PaperLib.Analysis.PDE.CaffarelliSilvestre.isVerticallySymmetricSet_ball`,
  `PaperLib.Analysis.PDE.CaffarelliSilvestre.not_isVerticallySymmetricSet_pos_halfspace`,
  `PaperLib.Analysis.PDE.CaffarelliSilvestre.solvesGlobalThinObstacle_const_one`,
  `PaperLib.Analysis.PDE.CaffarelliSilvestre.not_solvesGlobalThinObstacle_const_neg_one`,
  `PaperLib.Analysis.PDE.CaffarelliSilvestre.solvesLocalizedThinObstacle_const_one`,
  `PaperLib.Analysis.PDE.CaffarelliSilvestre.not_solvesLocalizedThinObstacle_const_neg_one`.

## References

- L. Caffarelli and L. Silvestre, *An Extension Problem Related to the Fractional Laplacian*,
  Comm. Partial Differential Equations **32** (2007), no. 7–9, 1245–1260,
  DOI `10.1080/03605300600987306`.
- I. Athanasopoulos, L. A. Caffarelli, and S. Salsa, *The Structure of the Free Boundary for Lower
  Dimensional Obstacle Problems*, Amer. J. Math. **130** (2008), no. 2, 485–498,
  DOI `10.1353/ajm.2008.0016`.
- L. Caffarelli and S. Salsa, *A Geometric Approach to Free Boundary Problems*, Graduate Studies in
  Mathematics **68**, Amer. Math. Soc., 2005, DOI `10.1090/gsm/068`.
- A. Petrosyan, H. Shahgholian, and N. Uraltseva, *Regularity of Free Boundaries in Obstacle-Type
  Problems*, Graduate Studies in Mathematics **136**, Amer. Math. Soc., 2012,
  DOI `10.1090/gsm/136`.
-/

public section

noncomputable section

namespace PaperLib.Analysis.PDE.CaffarelliSilvestre

open Filter MeasureTheory Metric Set
open PaperLib.Analysis.PDE (partialDeriv partialDeriv_zero partialDeriv_congr_nhds
  laplacian_eq_sum_partialDeriv_of_contDiffAt)
open scoped _root_.ContDiff Topology

/-! ### Bridges Between Polynomial, Operator, and Riesz Potential Modules -/

section Bridges

variable {N : ℕ}

private lemma reflectVertical_eq_equiv_symm (x : EuclideanSpace ℝ (Fin (N + 1))) :
    reflectVertical x =
      (WithLp.equiv 2 (Fin (N + 1) → ℝ)).symm
        (Fin.lastCases (-x (Fin.last N)) fun i ↦ x i.castSucc) := by
  ext j; exact Fin.lastCases (by simp [reflectVertical_def, verticalCoord_def])
    (fun i ↦ by simp [reflectVertical_def]) j

private lemma thinEmbed_eq_equiv_symm (y' : EuclideanSpace ℝ (Fin N)) :
    thinEmbed y' =
      (WithLp.equiv 2 (Fin (N + 1) → ℝ)).symm (Fin.lastCases 0 fun i ↦ y' i) := by
  rw [thinEmbed_def, splitVec_def]

/-- A multivariate polynomial is vertically even iff its Euclidean evaluation is vertically even. -/
theorem isVerticallyEven_evalEuclidean_iff (p : MvPolynomial (Fin (N + 1)) ℝ) :
    IsVerticallyEven (evalEuclidean p) ↔ IsVerticallyEvenPoly p := by
  rw [isVerticallyEven_iff, isVerticallyEvenPoly_iff_eval]
  simp only [reflectVertical_eq_equiv_symm]

/-- Evaluating `restrictHorizontalPoly p` at `x'` equals evaluating `p` at `thinEmbed x'`. -/
@[simp, grind =]
theorem evalEuclidean_restrictHorizontalPoly_eq_thinEmbed
    (p : MvPolynomial (Fin (N + 1)) ℝ) (x' : EuclideanSpace ℝ (Fin N)) :
    evalEuclidean (restrictHorizontalPoly p) x' = evalEuclidean p (thinEmbed x') := by
  rw [evalEuclidean_restrictHorizontalPoly, thinEmbed_eq_equiv_symm]

/-- Off `{x_{N+1} = 0}`, the classical Caffarelli–Silvestre operator applied to a vertically even
polynomial `p` equals `|x_{N+1}|^a * evalEuclidean (laPolyOp a p) x`. -/
theorem caffarelliSilvestreOp_evalEuclidean_eq (a : ℝ) {p : MvPolynomial (Fin (N + 1)) ℝ}
    (hp : IsVerticallyEvenPoly p) {x : EuclideanSpace ℝ (Fin (N + 1))}
    (hx : verticalCoord x ≠ 0) :
    caffarelliSilvestreOp a (evalEuclidean p) x =
      |verticalCoord x| ^ a * evalEuclidean (laPolyOp a p) x := by
  have hx' : x (Fin.last N) ≠ 0 := by rwa [← verticalCoord_def]
  rw [caffarelliSilvestreOp_def,
    weightedVerticalDiv_eq_of_verticalCoord_ne_zero (contDiff_evalEuclidean p 2).contDiffAt hx,
    horizontalLaplacian_def, ← mul_add, evalEuclidean_laPolyOp a hp hx', verticalCoord_def]
  ring

/-- For `-1 < a`, any vertically even polynomial annihilated by `laPolyOp a` is globally
Neumann-tested distributionally `L_a`-harmonic. -/
theorem isDistributionalLaHarmonic_evalEuclidean_of_laPolyOp_eq_zero {a : ℝ} (ha : -1 < a)
    {p : MvPolynomial (Fin (N + 1)) ℝ} (hp : IsVerticallyEvenPoly p) (hla : laPolyOp a p = 0) :
    IsNeumannDistributionalLaHarmonic a Set.univ (evalEuclidean p) :=
  isNeumannDistributionalLaHarmonic_of_contDiff_of_even ha (contDiff_evalEuclidean p 2)
    ((isVerticallyEven_evalEuclidean_iff p).mpr hp) fun x hx ↦ by
      rw [caffarelliSilvestreOp_evalEuclidean_eq a hp hx, hla, evalEuclidean_zero, mul_zero]

/-- For `-1 < a` and a vertically even polynomial `p`, `evalEuclidean p` is globally
Neumann-tested distributionally `L_a`-harmonic iff `laPolyOp a p = 0`. -/
theorem isDistributionalLaHarmonic_evalEuclidean_iff {a : ℝ} (ha : -1 < a)
    {p : MvPolynomial (Fin (N + 1)) ℝ} (hp : IsVerticallyEvenPoly p) :
    IsNeumannDistributionalLaHarmonic a Set.univ (evalEuclidean p) ↔ laPolyOp a p = 0 := by
  refine ⟨fun hharm ↦ ?_, isDistributionalLaHarmonic_evalEuclidean_of_laPolyOp_eq_zero ha hp⟩
  have hzero_off : ∀ x : EuclideanSpace ℝ (Fin (N + 1)), verticalCoord x ≠ 0 →
      evalEuclidean (laPolyOp a p) x = 0 := by
    intro x hx; by_contra hne
    set q := evalEuclidean (laPolyOp a p)
    have hopen : IsOpen {y : EuclideanSpace ℝ (Fin (N + 1)) |
        verticalCoord y ≠ 0 ∧ 0 < q x * q y} :=
      (isOpen_ne.preimage continuous_verticalCoord).inter
        (isOpen_lt continuous_const (continuous_const.mul (continuous_evalEuclidean _)))
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hopen x ⟨hx, mul_self_pos.mpr hne⟩
    let b : ContDiffBump x := ⟨r / 4, r / 2, by linarith, by linarith⟩
    have hsupp_sub : tsupport (b : EuclideanSpace ℝ (Fin (N + 1)) → ℝ) ⊆ ball x r :=
      b.tsupport_eq.symm ▸ closedBall_subset_ball (by linarith : r / 2 < r)
    have htest : IsVerticallyNeumannTestFun Set.univ b := by
      refine ⟨b.contDiff, b.hasCompactSupport, subset_univ _, fun y' ↦ ?_⟩
      have hnot : thinEmbed y' ∉ tsupport (b : EuclideanSpace ℝ (Fin (N + 1)) → ℝ) :=
        fun hm ↦ (hr_sub (hsupp_sub hm)).1 (verticalCoord_thinEmbed y')
      rw [partialDeriv_congr_nhds (Fin.last N) (notMem_tsupport_iff_eventuallyEq.mp hnot),
        partialDeriv_zero]
    obtain ⟨_, hiR, heq_ibp⟩ := integral_mul_caffarelliSilvestreOp_eq ha
      (contDiff_evalEuclidean p 2) ((isVerticallyEven_evalEuclidean_iff p).mpr hp) htest
    have hnonneg : ∀ᵐ y, 0 ≤ q x * (caffarelliSilvestreOp a (evalEuclidean p) y * b y) := by
      filter_upwards with y
      by_cases hy : y ∈ tsupport (b : EuclideanSpace ℝ (Fin (N + 1)) → ℝ)
      · obtain ⟨hyv, hqy⟩ := hr_sub (hsupp_sub hy)
        rw [caffarelliSilvestreOp_evalEuclidean_eq a hp hyv,
          show q x * (|verticalCoord y| ^ a * q y * b y) =
            |verticalCoord y| ^ a * (q x * q y) * b y by ring]
        exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) a) hqy.le) b.nonneg
      · rw [image_eq_zero_of_notMem_tsupport hy, mul_zero, mul_zero]
    have hae_zero :
        (fun y ↦ q x * (caffarelliSilvestreOp a (evalEuclidean p) y * b y)) =ᵐ[volume] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hnonneg (hiR.const_mul (q x))).mp
        (by rw [integral_const_mul, heq_ibp.symm.trans (hharm b htest).2, mul_zero])
    have hex : ∃ y ∈ ball x (r / 4),
        q x * (caffarelliSilvestreOp a (evalEuclidean p) y * b y) = 0 := by
      by_contra hall; push Not at hall; rw [Filter.EventuallyEq, ae_iff] at hae_zero
      exact (isOpen_ball.measure_pos volume ⟨x, mem_ball_self (by linarith)⟩).ne'
        (measure_mono_null (fun y hy ↦ hall y hy) hae_zero)
    obtain ⟨y, hy_ball, hy0⟩ := hex
    obtain ⟨hyv, hqy⟩ := hr_sub (ball_subset_ball (by linarith : r / 4 ≤ r) hy_ball)
    rw [caffarelliSilvestreOp_evalEuclidean_eq a hp hyv,
      b.one_of_mem_closedBall (ball_subset_closedBall hy_ball), mul_one,
      show q x * (|verticalCoord y| ^ a * q y) = |verticalCoord y| ^ a * (q x * q y) by ring]
      at hy0
    linarith [mul_pos (Real.rpow_pos_of_pos (abs_pos.mpr hyv) a) hqy]
  refine evalEuclidean_injective (funext fun x ↦ ?_)
  rw [evalEuclidean_zero]
  by_cases hx : verticalCoord x = 0
  · have h0 : Tendsto (fun n : ℕ ↦ (((n : ℝ) + 1)⁻¹)) atTop (𝓝 (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hseq : Tendsto (fun n : ℕ ↦ splitVec (horizontalProj x) (((n : ℝ) + 1)⁻¹))
        atTop (𝓝 x) := by
      simpa only [Function.comp_def, ← hx, splitVec_horizontalProj_verticalCoord] using
        (continuous_splitVec.tendsto (horizontalProj x, 0)).comp (tendsto_const_nhds.prodMk_nhds h0)
    have hval := ((continuous_evalEuclidean (laPolyOp a p)).tendsto x).comp hseq
    have hconst : (evalEuclidean (laPolyOp a p) ∘
        fun n : ℕ ↦ splitVec (horizontalProj x) (((n : ℝ) + 1)⁻¹)) = fun _ ↦ 0 :=
      funext fun n ↦ hzero_off _ (by rw [verticalCoord_splitVec]; positivity)
    rw [hconst] at hval; exact tendsto_nhds_unique hval tendsto_const_nhds
  · exact hzero_off x hx

/-- For `-1 < a`, the Cauchy–Kovalevskaya extension `laHarmonicExt a q` is globally
Neumann-tested distributionally `L_a`-harmonic. -/
theorem isDistributionalLaHarmonic_evalEuclidean_laHarmonicExt {a : ℝ} (ha : -1 < a)
    (q : MvPolynomial (Fin N) ℝ) :
    IsNeumannDistributionalLaHarmonic a Set.univ (evalEuclidean (laHarmonicExt a q)) :=
  isDistributionalLaHarmonic_evalEuclidean_of_laPolyOp_eq_zero ha
    (isVerticallyEvenPoly_laHarmonicExt a q) (laPolyOp_laHarmonicExt ha q)

/-- The thin Riesz kernel expressed directly in terms of `thinEmbed`. -/
theorem thinRieszKernel_eq_norm_sub_thinEmbed (N : ℕ) (a : ℝ)
    (x : EuclideanSpace ℝ (Fin (N + 1))) (y' : EuclideanSpace ℝ (Fin N)) :
    thinRieszKernel N a x y' = ‖x - thinEmbed y'‖ ^ (-((N : ℝ) - 1 + a)) := by
  rw [thinRieszKernel_def, thinEmbed_eq_equiv_symm]

/-- Evaluation of the thin Riesz kernel on the thin hyperplane `{x_{N+1} = 0}`. -/
@[simp, grind =]
theorem thinRieszKernel_apply_thinEmbed (N : ℕ) (a : ℝ)
    (x' y' : EuclideanSpace ℝ (Fin N)) :
    thinRieszKernel N a (thinEmbed x') y' = ‖x' - y'‖ ^ (-((N : ℝ) - 1 + a)) := by
  rw [thinRieszKernel_eq_norm_sub_thinEmbed, ← thinEmbed_sub, norm_thinEmbed]

/-- Every surface Riesz potential is vertically even across `{x_{N+1} = 0}`. -/
theorem thinRieszPotential_isVerticallyEven (N : ℕ) (a : ℝ)
    (K : Set (EuclideanSpace ℝ (Fin N))) (f : EuclideanSpace ℝ (Fin N) → ℝ) :
    IsVerticallyEven (thinRieszPotential N a K f) := fun x ↦ by
  rw [reflectVertical_eq_equiv_symm]; exact thinRieszPotential_reflectVertical N a K f x

/-- For `-1 < a` and any thin pole `y' ∈ ℝ^N`, the thin Riesz kernel
`x ↦ thinRieszKernel N a x y'` is Neumann-tested distributionally `L_a`-harmonic on
`ℝ^{N+1} \ {thinEmbed y'}`. -/
theorem isDistributionalLaHarmonic_thinRieszKernel {a : ℝ} (ha : -1 < a)
    (y' : EuclideanSpace ℝ (Fin N)) :
    IsNeumannDistributionalLaHarmonic a ({thinEmbed y'}ᶜ)
      (fun x ↦ thinRieszKernel N a x y') := by
  let z₀ : EuclideanSpace ℝ (Fin (N + 1)) := thinEmbed y'
  let K : EuclideanSpace ℝ (Fin (N + 1)) → ℝ := fun x ↦ thinRieszKernel N a x y'
  have hae_vert : ∀ᵐ y : EuclideanSpace ℝ (Fin (N + 1)), verticalCoord y ≠ 0 := by
    rw [ae_iff, show {y : EuclideanSpace ℝ (Fin (N + 1)) | ¬verticalCoord y ≠ 0} = thinHyperplane N
      by ext y; simp only [mem_ofPred_eq, not_not, mem_thinHyperplane_iff]]
    have hpre : (fun p : EuclideanSpace ℝ (Fin N) × ℝ ↦ splitVec p.1 p.2) ⁻¹' thinHyperplane N =
        Set.univ ×ˢ ({0} : Set ℝ) := by ext ⟨x', t⟩; simp
    rw [← (measurePreserving_splitVec (N := N)).measure_preimage
      isClosed_thinHyperplane.measurableSet.nullMeasurableSet, hpre, Measure.prod_prod]
    simp
  intro φ hφ
  have hz₀_not : z₀ ∉ tsupport φ := fun hmem ↦ hφ.2.2.1 hmem (mem_singleton z₀)
  obtain ⟨δ, hδ_pos, hδ_disj⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((isClosed_tsupport φ).isOpen_compl.mem_nhds hz₀_not)
  let ρ := δ / 2
  have hρ_pos : 0 < ρ := half_pos hδ_pos
  have hρ_lt : ρ < δ := half_lt_self hδ_pos
  let b : ContDiffBump z₀ := ⟨ρ / 2, ρ, half_pos hρ_pos, half_lt_self hρ_pos⟩
  let cutoff : EuclideanSpace ℝ (Fin (N + 1)) → ℝ :=
    fun y ↦ 1 - (1 / 2 : ℝ) * (b y + b (reflectVertical y))
  let K_reg : EuclideanSpace ℝ (Fin (N + 1)) → ℝ := fun y ↦ cutoff y * K y
  have href_z₀ : reflectVertical z₀ = z₀ := by
    dsimp only [z₀]; exact reflectVertical_thinEmbed y'
  have hdist_ref : ∀ y : EuclideanSpace ℝ (Fin (N + 1)), dist (reflectVertical y) z₀ = dist y z₀ :=
    fun y ↦ by
      conv_lhs => rw [← href_z₀]
      rw [dist_eq_norm, ← reflectVertical_sub, norm_reflectVertical, ← dist_eq_norm]
  have hK_even : IsVerticallyEven K := fun y ↦ by
    dsimp only [K]; rw [reflectVertical_eq_equiv_symm]
    exact thinRieszKernel_reflectVertical N a y y'
  have hKreg_even : IsVerticallyEven K_reg := fun y ↦ by
    dsimp only [K_reg, cutoff]
    rw [reflectVertical_reflectVertical, add_comm (b (reflectVertical y)) (b y), hK_even y]
  have hKreg_zero_ball : ∀ y ∈ ball z₀ (ρ / 2), K_reg y = 0 := fun y hy ↦ by
    have hby : b y = 1 := b.one_of_mem_closedBall (ball_subset_closedBall hy)
    have hbry : b (reflectVertical y) = 1 := b.one_of_mem_closedBall (by
      rw [mem_closedBall, hdist_ref]; exact (mem_ball.mp hy).le)
    dsimp only [K_reg, cutoff]; rw [hby, hbry]; ring
  have hKreg_cd : ContDiff ℝ 2 K_reg := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y = z₀
    · subst hy
      exact contDiffAt_const.congr_of_eventuallyEq (Filter.eventually_of_mem
        (ball_mem_nhds z₀ (half_pos hρ_pos)) fun z hz ↦ hKreg_zero_ball z hz)
    · have hcut_cd : ContDiff ℝ ∞ cutoff :=
        contDiff_const.sub (contDiff_const.mul
          (b.contDiff.add (b.contDiff.comp reflectVerticalLIE.contDiff)))
      have hy' : y ≠ (WithLp.equiv 2 (Fin (N + 1) → ℝ)).symm (Fin.lastCases 0 fun i ↦ y' i) := by
        rwa [← thinEmbed_eq_equiv_symm]
      exact (hcut_cd.contDiffAt.of_le (by simp)).mul
        ((contDiffAt_thinRieszKernel hy').of_le (by simp))
  have hφ_univ : IsVerticallyNeumannTestFun Set.univ φ := hφ.mono (subset_univ _)
  obtain ⟨hiL, _, hibp⟩ := integral_mul_caffarelliSilvestreOp_eq ha hKreg_cd hKreg_even hφ_univ
  have hLa_φ_zero_near : ∀ y, dist y z₀ < δ → caffarelliSilvestreOp a φ y = 0 := fun y hy ↦ by
    have hnot : y ∉ tsupport φ := hδ_disj (ball_subset_closedBall (mem_ball.mpr hy))
    have h0 := notMem_tsupport_iff_eventuallyEq.mp hnot
    have hhl0 : horizontalLaplacian φ y = 0 := by
      rw [horizontalLaplacian_def]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have h1 : partialDeriv i.castSucc φ =ᶠ[𝓝 y] 0 := by
        filter_upwards [h0.eventually_nhds] with z hz
        rw [partialDeriv_congr_nhds i.castSucc hz, partialDeriv_zero]; rfl
      rw [partialDeriv_congr_nhds i.castSucc h1, partialDeriv_zero]
    have hvd0 : weightedVerticalDiv a φ y = 0 := by
      have hflux : weightedVerticalFlux a φ =ᶠ[𝓝 y] 0 := by
        filter_upwards [h0.eventually_nhds] with z hz
        rw [Pi.zero_apply, weightedVerticalFlux_def,
          partialDeriv_congr_nhds (Fin.last N) hz, partialDeriv_zero, mul_zero]
      rw [weightedVerticalDiv_def, partialDeriv_congr_nhds (Fin.last N) hflux, partialDeriv_zero]
    rw [caffarelliSilvestreOp_def, hhl0, hvd0, mul_zero, add_zero]
  have hcongrL : (fun y ↦ K y * caffarelliSilvestreOp a φ y) =
      fun y ↦ K_reg y * caffarelliSilvestreOp a φ y := funext fun y ↦ by
    by_cases hy : dist y z₀ < δ
    · rw [hLa_φ_zero_near y hy, mul_zero, mul_zero]
    · push Not at hy
      have hby : b y = 0 := b.zero_of_le_dist (by linarith)
      have hbry : b (reflectVertical y) = 0 := b.zero_of_le_dist (by rw [hdist_ref]; linarith)
      dsimp only [K_reg, cutoff]; rw [hby, hbry]; ring
  have hzeroR : ∫ y, caffarelliSilvestreOp a K_reg y * φ y = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hae_vert] with y hy_vert
    rw [Pi.zero_apply]
    by_cases hyφ : φ y = 0
    · rw [hyφ, mul_zero]
    · have hy_supp : y ∈ tsupport φ := subset_tsupport φ hyφ
      have hy_gt : ρ < dist y z₀ := by
        have hge : δ ≤ dist y z₀ := not_lt.mp fun hlt ↦
          hδ_disj (ball_subset_closedBall (mem_ball.mpr hlt)) hy_supp
        linarith
      have hev_eq : K_reg =ᶠ[𝓝 y] K := by
        filter_upwards [(isOpen_lt continuous_const (continuous_id.dist continuous_const)).mem_nhds
          hy_gt] with z hz
        have hbz : b z = 0 := b.zero_of_le_dist hz.le
        have hbrz : b (reflectVertical z) = 0 := b.zero_of_le_dist (by rw [hdist_ref]; exact hz.le)
        dsimp only [K_reg, cutoff]; rw [hbz, hbrz]; ring
      have hy_ne : y ≠ (WithLp.equiv 2 (Fin (N + 1) → ℝ)).symm (Fin.lastCases 0 fun i ↦ y' i) := by
        rw [← thinEmbed_eq_equiv_symm]
        intro h0; rw [h0, dist_self] at hy_gt; linarith
      have hLa_eq : caffarelliSilvestreOp a K_reg y = caffarelliSilvestreOp a K y := by
        have hhl : horizontalLaplacian K_reg y = horizontalLaplacian K y := by
          rw [horizontalLaplacian_def, horizontalLaplacian_def]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have h1 : partialDeriv i.castSucc K_reg =ᶠ[𝓝 y] partialDeriv i.castSucc K := by
            filter_upwards [hev_eq.eventually_nhds] with z hz
            exact partialDeriv_congr_nhds i.castSucc hz
          exact partialDeriv_congr_nhds i.castSucc h1
        have hvd : weightedVerticalDiv a K_reg y = weightedVerticalDiv a K y := by
          have hflux : weightedVerticalFlux a K_reg =ᶠ[𝓝 y] weightedVerticalFlux a K := by
            filter_upwards [hev_eq.eventually_nhds] with z hz
            simp only [weightedVerticalFlux_def, partialDeriv_congr_nhds (Fin.last N) hz]
          exact partialDeriv_congr_nhds (Fin.last N) hflux
        rw [caffarelliSilvestreOp_def, caffarelliSilvestreOp_def, hhl, hvd]
      have hK_cd_at : ContDiffAt ℝ 2 K y := (contDiffAt_thinRieszKernel hy_ne).of_le (by simp)
      have hK_La0 : caffarelliSilvestreOp a K y = 0 := by
        rw [caffarelliSilvestreOp_eq_of_verticalCoord_ne_zero hK_cd_at hy_vert,
          laplacian_eq_sum_partialDeriv_of_contDiffAt hK_cd_at, Fin.sum_univ_castSucc]
        have hrad := thinRieszKernel_L_a_eq_zero (N := N) (a := a) (y' := y') hy_ne hy_vert
        dsimp only [K]
        rw [verticalCoord_def, add_assoc] at *
        rw [hrad, mul_zero]
      rw [hLa_eq, hK_La0, zero_mul]
  rw [hcongrL]
  exact ⟨hiL, hibp.trans hzeroR⟩

/-- Perron barrier domination formulated directly in terms of `thinEmbed`. -/
theorem exists_pos_le_thinRieszPotential_const_thinEmbed {N : ℕ} {a R : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty)
    (hΩR : Ω ⊆ closedBall (0 : EuclideanSpace ℝ (Fin N)) R) (ha : a < 1)
    (hα : 0 ≤ (N : ℝ) - 1 + a) (M : ℝ) :
    ∃ c > 0, ∀ x' ∈ closedBall (0 : EuclideanSpace ℝ (Fin N)) R,
      M ≤ thinRieszPotential N a Ω (fun _ ↦ c) (thinEmbed x') := by
  simpa only [← thinEmbed_eq_equiv_symm] using
    exists_pos_le_thinRieszPotential_const hΩ_open hΩ_ne hΩR ha hα M

end Bridges

/-! ### Localized and Global Thin Obstacle Problems -/

section ThinObstacleProblems

variable {N : ℕ}

/-- A set `U ⊆ ℝ^{N+1}` is vertically symmetric if it is invariant under `reflectVertical`. -/
@[expose] def IsVerticallySymmetricSet (U : Set (EuclideanSpace ℝ (Fin (N + 1)))) : Prop :=
  ∀ x ∈ U, reflectVertical x ∈ U

theorem isVerticallySymmetricSet_def (U : Set (EuclideanSpace ℝ (Fin (N + 1)))) :
    IsVerticallySymmetricSet U ↔ ∀ x ∈ U, reflectVertical x ∈ U := Iff.rfl

theorem isVerticallySymmetricSet_iff (U : Set (EuclideanSpace ℝ (Fin (N + 1)))) :
    IsVerticallySymmetricSet U ↔ ∀ x ∈ U, reflectVertical x ∈ U := Iff.rfl

theorem isVerticallySymmetricSet_univ :
    IsVerticallySymmetricSet (Set.univ : Set (EuclideanSpace ℝ (Fin (N + 1)))) :=
  fun _ _ ↦ Set.mem_univ _

/-- Every open ball centered at the origin is vertically symmetric. -/
theorem isVerticallySymmetricSet_ball (r : ℝ) :
    IsVerticallySymmetricSet (ball (0 : EuclideanSpace ℝ (Fin (N + 1))) r) := fun x hx ↦ by
  simpa [mem_ball_zero_iff] using mem_ball_zero_iff.mp hx

theorem isVerticallySymmetricSet_closedBall (r : ℝ) :
    IsVerticallySymmetricSet (closedBall (0 : EuclideanSpace ℝ (Fin (N + 1))) r) :=
  fun x hx ↦ by simpa [mem_closedBall_zero_iff] using mem_closedBall_zero_iff.mp hx

/-- A localized Neumann-tested supersolution of the `L_a` thin obstacle problem with obstacle `φ`
in `U`. -/
@[expose] def IsLocalizedThinObstacleSupersol (a : ℝ) (U : Set (EuclideanSpace ℝ (Fin (N + 1))))
    (φ u : EuclideanSpace ℝ (Fin (N + 1)) → ℝ) : Prop :=
  ContinuousOn u (closure U) ∧ (∀ x ∈ U ∩ thinHyperplane N, φ x ≤ u x) ∧
    (∀ x ∈ U, u (reflectVertical x) = u x) ∧ IsNeumannDistributionalLaSupersol a U u

/-- A localized Neumann-tested solution of the `L_a` thin obstacle problem with obstacle `φ` in
`U`. -/
@[expose] def SolvesLocalizedThinObstacle (a : ℝ) (U : Set (EuclideanSpace ℝ (Fin (N + 1))))
    (φ u : EuclideanSpace ℝ (Fin (N + 1)) → ℝ) : Prop :=
  IsLocalizedThinObstacleSupersol a U φ u ∧
    IsNeumannDistributionalLaHarmonic a (U \ thinCoincidenceSet φ u) u

/-- A global Neumann-tested solution of the zero-obstacle thin obstacle problem `(*)_a` on
`ℝ^{N+1}`. -/
@[expose] def SolvesGlobalThinObstacle (a : ℝ) (u : EuclideanSpace ℝ (Fin (N + 1)) → ℝ) : Prop :=
  Continuous u ∧ (∀ x', 0 ≤ u (thinEmbed x')) ∧ IsVerticallyEven u ∧
    IsNeumannDistributionalLaHarmonic a (zeroCoincidenceSet u)ᶜ u ∧
    IsNeumannDistributionalLaSupersol a Set.univ u

/-- A global Neumann-tested solution of the thin obstacle problem with obstacle `ψ` and zero limit
at infinity. -/
@[expose] def SolvesThinObstacleZeroAtInfty (a : ℝ) (ψ v : EuclideanSpace ℝ (Fin (N + 1)) → ℝ) :
    Prop :=
  Continuous v ∧ (∀ x', ψ (thinEmbed x') ≤ v (thinEmbed x')) ∧ IsVerticallyEven v ∧
    IsNeumannDistributionalLaHarmonic a (thinCoincidenceSet ψ v)ᶜ v ∧
    IsNeumannDistributionalLaSupersol a Set.univ v ∧ Tendsto v (Filter.comap norm atTop) (𝓝 0)

section ThinObstacleAPI

variable {a : ℝ} {U : Set (EuclideanSpace ℝ (Fin (N + 1)))}
  {φ ψ u v p : EuclideanSpace ℝ (Fin (N + 1)) → ℝ}

theorem isLocalizedThinObstacleSupersol_def : IsLocalizedThinObstacleSupersol a U φ u ↔
    ContinuousOn u (closure U) ∧ (∀ x ∈ U ∩ thinHyperplane N, φ x ≤ u x) ∧
      (∀ x ∈ U, u (reflectVertical x) = u x) ∧ IsNeumannDistributionalLaSupersol a U u := Iff.rfl

theorem isLocalizedThinObstacleSupersol_iff :
    IsLocalizedThinObstacleSupersol a U φ u ↔
      ContinuousOn u (closure U) ∧ (∀ x ∈ U ∩ thinHyperplane N, φ x ≤ u x) ∧
        (∀ x ∈ U, u (reflectVertical x) = u x) ∧
        IsNeumannDistributionalLaSupersol a U u := Iff.rfl

theorem solvesLocalizedThinObstacle_def : SolvesLocalizedThinObstacle a U φ u ↔
    IsLocalizedThinObstacleSupersol a U φ u ∧
      IsNeumannDistributionalLaHarmonic a (U \ thinCoincidenceSet φ u) u := Iff.rfl

theorem solvesLocalizedThinObstacle_iff : SolvesLocalizedThinObstacle a U φ u ↔
    IsLocalizedThinObstacleSupersol a U φ u ∧
      IsNeumannDistributionalLaHarmonic a (U \ thinCoincidenceSet φ u) u := Iff.rfl

theorem solvesGlobalThinObstacle_def : SolvesGlobalThinObstacle a u ↔
    Continuous u ∧ (∀ x', 0 ≤ u (thinEmbed x')) ∧ IsVerticallyEven u ∧
      IsNeumannDistributionalLaHarmonic a (zeroCoincidenceSet u)ᶜ u ∧
      IsNeumannDistributionalLaSupersol a Set.univ u := Iff.rfl

theorem solvesGlobalThinObstacle_iff : SolvesGlobalThinObstacle a u ↔
    Continuous u ∧ (∀ x', 0 ≤ u (thinEmbed x')) ∧ IsVerticallyEven u ∧
      IsNeumannDistributionalLaHarmonic a (zeroCoincidenceSet u)ᶜ u ∧
      IsNeumannDistributionalLaSupersol a Set.univ u := Iff.rfl

theorem solvesThinObstacleZeroAtInfty_def : SolvesThinObstacleZeroAtInfty a ψ v ↔
    Continuous v ∧ (∀ x', ψ (thinEmbed x') ≤ v (thinEmbed x')) ∧ IsVerticallyEven v ∧
      IsNeumannDistributionalLaHarmonic a (thinCoincidenceSet ψ v)ᶜ v ∧
      IsNeumannDistributionalLaSupersol a Set.univ v ∧
      Tendsto v (Filter.comap norm atTop) (𝓝 0) := Iff.rfl

theorem solvesThinObstacleZeroAtInfty_iff :
    SolvesThinObstacleZeroAtInfty a ψ v ↔
      Continuous v ∧ (∀ x', ψ (thinEmbed x') ≤ v (thinEmbed x')) ∧ IsVerticallyEven v ∧
        IsNeumannDistributionalLaHarmonic a (thinCoincidenceSet ψ v)ᶜ v ∧
        IsNeumannDistributionalLaSupersol a Set.univ v ∧
        Tendsto v (Filter.comap norm atTop) (𝓝 0) := Iff.rfl

/-- Shift invariance of the global thin obstacle problem under adding a globally Neumann-tested
distributionally `L_a`-harmonic, continuous, vertically even function `p`. -/
theorem solvesGlobalThinObstacle_add_iff_of_harmonic
    (hp_cont : Continuous p) (hp_even : IsVerticallyEven p)
    (hp_harm : IsNeumannDistributionalLaHarmonic a Set.univ p) :
    SolvesGlobalThinObstacle a (p + v) ↔
      Continuous v ∧ (∀ x', (-p) (thinEmbed x') ≤ v (thinEmbed x')) ∧ IsVerticallyEven v ∧
        IsNeumannDistributionalLaHarmonic a (thinCoincidenceSet (-p) v)ᶜ v ∧
        IsNeumannDistributionalLaSupersol a Set.univ v := by
  have hcoinc : thinCoincidenceSet (-p) v = zeroCoincidenceSet (p + v) := by
    rw [thinCoincidenceSet_neg_eq_zeroCoincidenceSet_add, add_comm v p]
  rw [solvesGlobalThinObstacle_iff, hcoinc]
  constructor
  · rintro ⟨hc, hobs, heven, hharm, hsup⟩
    have hsub : p + v - p = v := add_sub_cancel_left p v
    have hharm' := hharm.sub (hp_harm.mono (subset_univ _)); rw [hsub] at hharm'
    have hadd_neg : p + v + (-p) = v := by ext x; simp
    refine ⟨hsub ▸ hc.sub hp_cont, fun x' ↦ by have := hobs x'; simp at this ⊢; linarith,
      hsub ▸ heven.sub hp_even, hharm',
      hadd_neg ▸ hsup.add hp_harm.neg.isNeumannDistributionalLaSupersol⟩
  · rintro ⟨hc, hobs, heven, hharm, hsup⟩
    exact ⟨hp_cont.add hc, fun x' ↦ by have := hobs x'; simp at this ⊢; linarith,
      hp_even.add heven, (hp_harm.mono (subset_univ _)).add hharm,
      hp_harm.isNeumannDistributionalLaSupersol.add hsup⟩

/-- Global zero-at-infinity solutions restrict to localized solutions on every `U ⊆ ℝ^{N+1}`. -/
theorem SolvesThinObstacleZeroAtInfty.solvesLocalizedThinObstacle
    (hv : SolvesThinObstacleZeroAtInfty a ψ v) (U : Set (EuclideanSpace ℝ (Fin (N + 1)))) :
    SolvesLocalizedThinObstacle a U ψ v := by
  refine ⟨⟨hv.1.continuousOn, fun x ⟨_, hx⟩ ↦ ?_, fun x _ ↦ hv.2.2.1 x,
    hv.2.2.2.2.1.mono (subset_univ U)⟩, hv.2.2.2.1.mono fun x hx ↦ hx.2⟩
  simpa only [thinEmbed_horizontalProj_of_mem_thinHyperplane hx] using hv.2.1 (horizontalProj x)

/-- Global zero-obstacle solutions restrict to localized zero-obstacle solutions on every `U`. -/
theorem SolvesGlobalThinObstacle.solvesLocalizedThinObstacle
    (hu : SolvesGlobalThinObstacle a u) (U : Set (EuclideanSpace ℝ (Fin (N + 1)))) :
    SolvesLocalizedThinObstacle a U 0 u := by
  refine ⟨⟨hu.1.continuousOn, fun x ⟨_, hx⟩ ↦ ?_, fun x _ ↦ hu.2.2.1 x,
    hu.2.2.2.2.mono (subset_univ U)⟩, ?_⟩
  · simpa only [Pi.zero_apply, thinEmbed_horizontalProj_of_mem_thinHyperplane hx] using
      hu.2.1 (horizontalProj x)
  · rw [← zeroCoincidenceSet_def]; exact hu.2.2.2.1.mono fun x hx ↦ hx.2

end ThinObstacleAPI
end ThinObstacleProblems

/-! ### Perron Supersolution Family and Perron Infimum -/

section Perron

variable {N : ℕ}

/-- The Perron supersolution family `K_ψ` of continuous, vertically even, globally Neumann-tested
distributional `L_a`-supersolution functions lying above `ψ` on `ℝ^N × {0}` and vanishing at
infinity. -/
@[expose] def perronSupersolFamily (a : ℝ) (ψ : EuclideanSpace ℝ (Fin (N + 1)) → ℝ) :
    Set (EuclideanSpace ℝ (Fin (N + 1)) → ℝ) :=
  {v | Continuous v ∧ IsNeumannDistributionalLaSupersol a Set.univ v ∧ IsVerticallyEven v ∧
    (∀ x', ψ (thinEmbed x') ≤ v (thinEmbed x')) ∧
    Tendsto v (Filter.comap norm atTop) (𝓝 0)}

/-- The Perron infimum `v_ψ(x) = inf {v(x) | v ∈ K_ψ}`. -/
@[expose] def perronInfimum (a : ℝ) (ψ : EuclideanSpace ℝ (Fin (N + 1)) → ℝ)
    (x : EuclideanSpace ℝ (Fin (N + 1))) : ℝ :=
  sInf ((fun v ↦ v x) '' perronSupersolFamily a ψ)

theorem perronSupersolFamily_def (a : ℝ) (ψ : EuclideanSpace ℝ (Fin (N + 1)) → ℝ) :
    perronSupersolFamily a ψ =
      {v | Continuous v ∧ IsNeumannDistributionalLaSupersol a Set.univ v ∧ IsVerticallyEven v ∧
        (∀ x', ψ (thinEmbed x') ≤ v (thinEmbed x')) ∧
        Tendsto v (Filter.comap norm atTop) (𝓝 0)} := rfl

theorem mem_perronSupersolFamily_iff {a : ℝ}
    {ψ v : EuclideanSpace ℝ (Fin (N + 1)) → ℝ} :
    v ∈ perronSupersolFamily a ψ ↔
      Continuous v ∧ IsNeumannDistributionalLaSupersol a Set.univ v ∧ IsVerticallyEven v ∧
        (∀ x', ψ (thinEmbed x') ≤ v (thinEmbed x')) ∧
        Tendsto v (Filter.comap norm atTop) (𝓝 0) := Iff.rfl

theorem perronInfimum_def (a : ℝ) (ψ : EuclideanSpace ℝ (Fin (N + 1)) → ℝ)
    (x : EuclideanSpace ℝ (Fin (N + 1))) :
    perronInfimum a ψ x = sInf ((fun v ↦ v x) '' perronSupersolFamily a ψ) := rfl

/-- Every element of `perronSupersolFamily a ψ` dominates `perronInfimum a ψ` wherever the family
is bounded below. -/
theorem perronInfimum_le_of_mem {a b : ℝ} {ψ w : EuclideanSpace ℝ (Fin (N + 1)) → ℝ}
    {x : EuclideanSpace ℝ (Fin (N + 1))} (hw : w ∈ perronSupersolFamily a ψ)
    (hb : ∀ v ∈ perronSupersolFamily a ψ, b ≤ v x) : perronInfimum a ψ x ≤ w x :=
  csInf_le ⟨b, by rintro _ ⟨v, hv, rfl⟩; exact hb v hv⟩ ⟨w, hw, rfl⟩

/-- Any pointwise lower bound for a nonempty `perronSupersolFamily a ψ` bounds `perronInfimum a ψ`
from below. -/
theorem le_perronInfimum_of_forall_le {a b : ℝ} {ψ : EuclideanSpace ℝ (Fin (N + 1)) → ℝ}
    {x : EuclideanSpace ℝ (Fin (N + 1))} (hne : (perronSupersolFamily a ψ).Nonempty)
    (hb : ∀ v ∈ perronSupersolFamily a ψ, b ≤ v x) : b ≤ perronInfimum a ψ x :=
  le_csInf (hne.image _) (by rintro _ ⟨v, hv, rfl⟩; exact hb v hv)

/-- Nonnegativity of all supersolutions in a nonempty `perronSupersolFamily a ψ` implies
nonnegativity of `perronInfimum a ψ`. -/
theorem perronInfimum_nonneg_of_forall_nonneg {a : ℝ}
    {ψ : EuclideanSpace ℝ (Fin (N + 1)) → ℝ} (hne : (perronSupersolFamily a ψ).Nonempty)
    (hnn : ∀ v ∈ perronSupersolFamily a ψ, ∀ x, 0 ≤ v x)
    (x : EuclideanSpace ℝ (Fin (N + 1))) : 0 ≤ perronInfimum a ψ x :=
  le_perronInfimum_of_forall_le hne fun v hv ↦ hnn v hv x

/-- The Perron infimum is vertically even across `{x_{N+1} = 0}`. -/
theorem isVerticallyEven_perronInfimum (a : ℝ) (ψ : EuclideanSpace ℝ (Fin (N + 1)) → ℝ) :
    IsVerticallyEven (perronInfimum a ψ) :=
  isVerticallyEven_sInf (perronSupersolFamily a ψ) fun _ hv ↦ hv.2.2.1

/-- When `perronSupersolFamily a ψ` is nonempty, `perronInfimum a ψ` lies above the thin obstacle
`ψ` on `{x_{N+1} = 0}`. -/
theorem le_perronInfimum_thinEmbed {a : ℝ} {ψ : EuclideanSpace ℝ (Fin (N + 1)) → ℝ}
    (hne : (perronSupersolFamily a ψ).Nonempty) (x' : EuclideanSpace ℝ (Fin N)) :
    ψ (thinEmbed x') ≤ perronInfimum a ψ (thinEmbed x') :=
  le_perronInfimum_of_forall_le hne fun _ hv ↦ hv.2.2.2.1 x'

/-- Sandwiching `perronInfimum a ψ` between `0` and an element `w ∈ perronSupersolFamily a ψ`
forces `perronInfimum a ψ` to vanish uniformly at infinity. -/
theorem tendsto_perronInfimum_atTop {a : ℝ} {ψ w : EuclideanSpace ℝ (Fin (N + 1)) → ℝ}
    (hw : w ∈ perronSupersolFamily a ψ)
    (hnn : ∀ v ∈ perronSupersolFamily a ψ, ∀ x, 0 ≤ v x) :
    Tendsto (perronInfimum a ψ) (Filter.comap norm atTop) (𝓝 0) :=
  squeeze_zero (fun x ↦ perronInfimum_nonneg_of_forall_nonneg ⟨w, hw⟩ hnn x)
    (fun x ↦ perronInfimum_le_of_mem hw fun v hv ↦ hnn v hv x) hw.2.2.2.2

/-- When the thin obstacle `ψ` is nonpositive on `{x_{N+1} = 0}`, the zero function belongs to
`perronSupersolFamily a ψ`. -/
theorem zero_mem_perronSupersolFamily_of_nonpos (a : ℝ)
    {ψ : EuclideanSpace ℝ (Fin (N + 1)) → ℝ} (hψ : ∀ x', ψ (thinEmbed x') ≤ 0) :
    (0 : EuclideanSpace ℝ (Fin (N + 1)) → ℝ) ∈ perronSupersolFamily a ψ :=
  ⟨continuous_const,
    (isNeumannDistributionalLaHarmonic_zero a Set.univ).isNeumannDistributionalLaSupersol,
    isVerticallyEven_zero, hψ, tendsto_const_nhds⟩

end Perron

/-! ### Excised-Domain Comparison and Riesz-Barrier Perron Nonemptiness -/

section ExcisedComparison

variable {N : ℕ}

private lemma frontier_sdiff_closed_subset {E : Type*} [TopologicalSpace E] {U K : Set E}
    (hU : IsOpen U) (hK : IsClosed K) : frontier (U \ K) ⊆ frontier U ∪ (U ∩ K) := by
  intro x ⟨hxcl, hxnint⟩
  have hxnot : x ∉ U \ K := by rwa [(hU.sdiff hK).interior_eq] at hxnint
  by_cases hxU : x ∈ U
  · exact Or.inr ⟨hxU, by by_contra h; exact hxnot ⟨hxU, h⟩⟩
  · exact Or.inl ⟨closure_mono sdiff_subset hxcl, by rwa [hU.interior_eq]⟩

/-- **Excised-domain localized thin obstacle comparison** (`-1 < a < 1`): on a bounded open set
`U ⊆ ℝ^{N+1}`, if `u₁` is Neumann-tested distributionally `L_a`-harmonic on
`U \ thinCoincidenceSet φ u₁` and `u₂` is a Neumann-tested distributional `L_a`-supersolution on
`U` lying above `φ` on `U ∩ {x_{N+1} = 0}` and above `u₁` on `frontier U`, then `u₁ ≤ u₂` on
`U`. -/
theorem le_on_of_excised_harmonic_of_supersol {a : ℝ} (ha_gt : -1 < a) (ha_lt : a < 1)
    {U : Set (EuclideanSpace ℝ (Fin (N + 1)))} {φ u₁ u₂ : EuclideanSpace ℝ (Fin (N + 1)) → ℝ}
    (hU_open : IsOpen U) (hU_bdd : Bornology.IsBounded U) (hφ : ContinuousOn φ U)
    (hu₁_cont : ContinuousOn u₁ (closure U)) (hu₂_cont : ContinuousOn u₂ (closure U))
    (hu₂_obs : ∀ x ∈ U ∩ thinHyperplane N, φ x ≤ u₂ x)
    (hu₁_harm : IsNeumannDistributionalLaHarmonic a (U \ thinCoincidenceSet φ u₁) u₁)
    (hu₂_sup : IsNeumannDistributionalLaSupersol a U u₂)
    (hbdry : ∀ x ∈ frontier U, u₁ x ≤ u₂ x) :
    ∀ x ∈ U, u₁ x ≤ u₂ x := by
  set U' := U \ thinCoincidenceSet φ u₁
  have hU'_open : IsOpen U' :=
    isOpen_sdiff_thinCoincidenceSet hU_open hφ (hu₁_cont.mono subset_closure)
  have hsup_sub : IsNeumannDistributionalLaSupersol a U' (u₂ - u₁) := by
    rw [sub_eq_add_neg]
    exact (hu₂_sup.mono sdiff_subset).add hu₁_harm.neg.isNeumannDistributionalLaSupersol
  have hbdry' : ∀ x ∈ frontier U', 0 ≤ (u₂ - u₁) x := fun x hx ↦ by
    rcases frontier_sdiff_thinCoincidenceSet_subset hU_open hφ (hu₁_cont.mono subset_closure) hx
      with hfr | ⟨hxU, hxC⟩
    · exact sub_nonneg.mpr (hbdry x hfr)
    · rw [Pi.sub_apply, sub_nonneg, hxC.1]; exact hu₂_obs x ⟨hxU, hxC.2⟩
  intro x hxU; by_cases hxC : x ∈ thinCoincidenceSet φ u₁
  · rw [hxC.1]; exact hu₂_obs x ⟨hxU, hxC.2⟩
  · exact sub_nonneg.mp (weighted_min_principle (M := 0) ha_gt ha_lt hU'_open
      (hU_bdd.subset sdiff_subset)
      ((hu₂_cont.sub hu₁_cont).mono (closure_mono sdiff_subset)) hsup_sub hbdry' ⟨hxU, hxC⟩)

/-- **Localized thin obstacle comparison principle** (`-1 < a < 1`): on a bounded open set `U`, a
localized thin obstacle solution lies below any localized supersolution dominating it on
`frontier U`. -/
theorem le_on_of_solvesLocalizedThinObstacle {a : ℝ} (ha_gt : -1 < a) (ha_lt : a < 1)
    {U : Set (EuclideanSpace ℝ (Fin (N + 1)))}
    {φ u₁ u₂ : EuclideanSpace ℝ (Fin (N + 1)) → ℝ}
    (hU_open : IsOpen U) (hU_bdd : Bornology.IsBounded U) (hφ : ContinuousOn φ U)
    (hu₁ : SolvesLocalizedThinObstacle a U φ u₁) (hu₂ : IsLocalizedThinObstacleSupersol a U φ u₂)
    (hbdry : ∀ x ∈ frontier U, u₁ x ≤ u₂ x) : ∀ x ∈ U, u₁ x ≤ u₂ x :=
  le_on_of_excised_harmonic_of_supersol ha_gt ha_lt hU_open hU_bdd hφ hu₁.1.1 hu₂.1 hu₂.2.1 hu₁.2
    hu₂.2.2.2 hbdry

/-- **Global minimum principle for vanishing supersolutions** (`-1 < a < 1`): every continuous
global Neumann-tested distributional `L_a`-supersolution vanishing at infinity is nonnegative
everywhere. -/
theorem nonneg_of_isDistributionalLaSupersol_of_tendsto_zero {a : ℝ}
    (ha_gt : -1 < a) (ha_lt : a < 1) {w : EuclideanSpace ℝ (Fin (N + 1)) → ℝ}
    (hw_cont : Continuous w) (hw_sup : IsNeumannDistributionalLaSupersol a Set.univ w)
    (hw_lim : Tendsto w (Filter.comap norm atTop) (𝓝 0))
    (x : EuclideanSpace ℝ (Fin (N + 1))) : 0 ≤ w x := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hev : ∀ᶠ y in Filter.comap norm atTop, |w y| < ε := by
    filter_upwards [hw_lim (Metric.ball_mem_nhds 0 hε)] with y hy
    simpa [Metric.mem_ball, Real.dist_eq] using hy
  obtain ⟨R₀, hR₀⟩ := Filter.eventually_atTop.mp (Filter.eventually_comap.mp hev)
  set R := max R₀ (‖x‖ + 1)
  have hsup_eps : IsNeumannDistributionalLaSupersol a (ball 0 R)
      (w + fun _ : EuclideanSpace ℝ (Fin (N + 1)) ↦ ε) :=
    (hw_sup.mono (subset_univ _)).add
      (isNeumannDistributionalLaHarmonic_const ha_gt (ball 0 R)
        ε).isNeumannDistributionalLaSupersol
  have hbdry : ∀ y ∈ frontier (ball (0 : EuclideanSpace ℝ (Fin (N + 1))) R),
      0 ≤ (w + fun _ : EuclideanSpace ℝ (Fin (N + 1)) ↦ ε) y := fun y hy ↦ by
    have hnorm : ‖y‖ = R := by
      simpa [mem_sphere_zero_iff_norm] using frontier_ball_subset_sphere hy
    have hwy : |w y| < ε := hR₀ ‖y‖ (hnorm ▸ le_max_left R₀ (‖x‖ + 1)) y rfl
    rw [Pi.add_apply]; linarith [(abs_lt.mp hwy).1]
  have hx_mem : x ∈ ball (0 : EuclideanSpace ℝ (Fin (N + 1))) R :=
    mem_ball_zero_iff.mpr (lt_of_lt_of_le (lt_add_one ‖x‖) (le_max_right R₀ (‖x‖ + 1)))
  have hnn := weighted_min_principle (M := 0) ha_gt ha_lt isOpen_ball isBounded_ball
    (hw_cont.add continuous_const).continuousOn hsup_eps hbdry hx_mem
  simpa [zero_add] using hnn

/-- **Excised-ball boundary minimum principle** (`-1 < a < 1`) on `ball 0 R \ K` for closed `K`. -/
theorem nonneg_of_excised_ball_supersol {a R : ℝ} (ha_gt : -1 < a) (ha_lt : a < 1)
    {K : Set (EuclideanSpace ℝ (Fin (N + 1)))} {w : EuclideanSpace ℝ (Fin (N + 1)) → ℝ}
    (hK : IsClosed K) (hw_cont : ContinuousOn w (closure (ball 0 R)))
    (hw_sup : IsNeumannDistributionalLaSupersol a (ball 0 R \ K) w)
    (hbdry : ∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin (N + 1))) R, 0 ≤ w x)
    (hK_nn : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin (N + 1))) R ∩ K, 0 ≤ w x) :
    ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin (N + 1))) R, 0 ≤ w x := by
  have hfr : ∀ x ∈ frontier (ball (0 : EuclideanSpace ℝ (Fin (N + 1))) R \ K), 0 ≤ w x :=
    fun x hx ↦ by
      rcases frontier_sdiff_closed_subset isOpen_ball hK hx with h1 | h2
      · exact hbdry x (frontier_ball_subset_sphere h1)
      · exact hK_nn x h2
  intro x hx; by_cases hxK : x ∈ K
  · exact hK_nn x ⟨hx, hxK⟩
  · exact weighted_min_principle (M := 0) ha_gt ha_lt (isOpen_ball.sdiff hK)
      (isBounded_ball.subset sdiff_subset) (hw_cont.mono (closure_mono sdiff_subset))
      hw_sup hfr ⟨hx, hxK⟩

/-- **Riesz-barrier nonemptiness of the Perron family** (`-1 < a < 1`, `0 < N - 1 + a`): for any
continuous obstacle `ψ` whose positive thin trace `{x' ∈ ℝ^N | 0 < ψ (x', 0)}` is bounded, the
Perron supersolution family `perronSupersolFamily a ψ` is nonempty. -/
theorem nonempty_perronSupersolFamily {a : ℝ} (ha_gt : -1 < a) (ha_lt : a < 1)
    (hα : 0 < (N : ℝ) - 1 + a) {ψ : EuclideanSpace ℝ (Fin (N + 1)) → ℝ}
    (hψ_cont : Continuous ψ)
    (hψ_bdd : Bornology.IsBounded {x' : EuclideanSpace ℝ (Fin N) | 0 < ψ (thinEmbed x')}) :
    (perronSupersolFamily a ψ).Nonempty := by
  have hN : 1 ≤ N := by
    by_contra hlt; push Not at hlt
    have hN0 : N = 0 := Nat.lt_one_iff.mp hlt
    subst hN0; norm_num at hα; linarith
  set Ω : Set (EuclideanSpace ℝ (Fin N)) := {x' | 0 < ψ (thinEmbed x')}
  rcases Ω.eq_empty_or_nonempty with hΩ_emp | hΩ_ne
  · refine ⟨0, zero_mem_perronSupersolFamily_of_nonpos a fun x' ↦ ?_⟩
    by_contra hlt; push Not at hlt
    have hmem : x' ∈ Ω := hlt; rw [hΩ_emp] at hmem; exact hmem
  · have hΩ_open : IsOpen Ω := isOpen_lt continuous_const (hψ_cont.comp continuous_thinEmbed)
    obtain ⟨R, hΩR⟩ := hψ_bdd.subset_closedBall (0 : EuclideanSpace ℝ (Fin N))
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin N)) R
      ).exists_bound_of_continuousOn (hψ_cont.comp continuous_thinEmbed).continuousOn
    obtain ⟨c, hc_pos, hc_ge⟩ :=
      exists_pos_le_thinRieszPotential_const_thinEmbed hΩ_open hΩ_ne hΩR ha_lt hα.le M
    have hw_cont : Continuous (thinRieszPotential N a Ω (fun _ ↦ c)) :=
      continuous_thinRieszPotential hN ha_lt hα.le hΩ_open.measurableSet hψ_bdd
        aestronglyMeasurable_const (fun _ _ ↦ le_refl |c|)
    have hw_sup :
        IsNeumannDistributionalLaSupersol a Set.univ (thinRieszPotential N a Ω (fun _ ↦ c)) :=
      isDistributionalLaSupersol_thinRieszPotential hN ha_gt hα hΩ_open.measurableSet
        hψ_bdd aestronglyMeasurable_const (fun _ _ ↦ hc_pos.le) (fun _ _ ↦ le_refl |c|)
    refine ⟨thinRieszPotential N a Ω (fun _ ↦ c), hw_cont, hw_sup,
      thinRieszPotential_isVerticallyEven N a Ω (fun _ ↦ c), fun x' ↦ ?_,
      tendsto_thinRieszPotential_atTop hΩ_open.measurableSet hΩR aestronglyMeasurable_const
        (fun _ _ ↦ le_refl |c|) hα⟩
    by_cases hx' : x' ∈ Ω
    · exact ((le_abs_self _).trans (hM x' (hΩR hx'))).trans (hc_ge x' (hΩR hx'))
    · exact (le_of_not_gt hx').trans (thinRieszPotential_nonneg hΩ_open.measurableSet
        (fun _ _ ↦ hc_pos.le) (thinEmbed x'))

end ExcisedComparison

/-! ### Non-Vacuity Witnesses -/

section Witnesses

variable {N : ℕ}

/-- The open upper half-space `{x_{N+1} > 0}` is not vertically symmetric. -/
theorem not_isVerticallySymmetricSet_pos_halfspace :
    ¬ IsVerticallySymmetricSet {x : EuclideanSpace ℝ (Fin (N + 1)) | 0 < verticalCoord x} := by
  intro hsym; have h := hsym (splitVec 0 1) (by simp); simp at h; linarith

/-- Constant `+1` is a global thin obstacle solution whenever `-1 < a`. -/
theorem solvesGlobalThinObstacle_const_one {a : ℝ} (ha : -1 < a) :
    SolvesGlobalThinObstacle a (fun _ : EuclideanSpace ℝ (Fin (N + 1)) ↦ (1 : ℝ)) :=
  ⟨continuous_const, fun _ ↦ zero_le_one, isVerticallyEven_const 1,
    isNeumannDistributionalLaHarmonic_const ha _ 1,
    (isNeumannDistributionalLaHarmonic_const ha Set.univ 1).isNeumannDistributionalLaSupersol⟩

/-- Constant `-1` violates the thin obstacle constraint and is not a global thin obstacle
solution. -/
theorem not_solvesGlobalThinObstacle_const_neg_one (a : ℝ) :
    ¬ SolvesGlobalThinObstacle a (fun _ : EuclideanSpace ℝ (Fin (N + 1)) ↦ (-1 : ℝ)) :=
  fun h ↦ by have := h.2.1 0; linarith

/-- Constant `+1` solves the localized zero-obstacle problem on `ball 0 1` whenever `-1 < a`. -/
theorem solvesLocalizedThinObstacle_const_one {a : ℝ} (ha : -1 < a) :
    SolvesLocalizedThinObstacle a (ball (0 : EuclideanSpace ℝ (Fin (N + 1))) 1) 0
      (fun _ : EuclideanSpace ℝ (Fin (N + 1)) ↦ (1 : ℝ)) :=
  (solvesGlobalThinObstacle_const_one ha).solvesLocalizedThinObstacle (ball 0 1)

/-- Constant `-1` does not solve the localized zero-obstacle problem on `ball 0 1`. -/
theorem not_solvesLocalizedThinObstacle_const_neg_one (a : ℝ) :
    ¬ SolvesLocalizedThinObstacle a (ball (0 : EuclideanSpace ℝ (Fin (N + 1))) 1) 0
      (fun _ : EuclideanSpace ℝ (Fin (N + 1)) ↦ (-1 : ℝ)) := fun h ↦ by
  have h0 := h.1.2.1 0 ⟨mem_ball_self zero_lt_one, verticalCoord_zero⟩; simp at h0; linarith

end Witnesses

end PaperLib.Analysis.PDE.CaffarelliSilvestre
