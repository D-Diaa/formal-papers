module

public import PaperLib.Analysis.SeveralComplexVariablesDbar.PseudoconvexHormander

import PaperLib.Analysis.SeveralComplexVariablesDbar.ExhaustionDelBar
import PaperLib.Analysis.SeveralComplexVariablesDbar.LeviDomainProof
import PaperLib.Analysis.SeveralComplexVariablesDbar.LeviExhaustionProof

/-!
# The Oka–Cartan–Norguet–Grauert Solution of the Levi Problem

This module registers the canonical Oka–Cartan–Norguet–Grauert Levi Problem `megatheorem`
(`Complex.okaCartanNorguet_levi_problem`) on finite-dimensional coordinate spaces `ι → ℂ`, derives
the full five-way equivalence between pseudoconvexity, smooth strictly plurisubharmonic
exhaustions, plurisubharmonic convexity, holomorphic convexity, and domains of holomorphy (both on
`ι → ℂ` and on `EuclideanSpace ℂ (Fin n)`) together with geometric, intersection, smooth `(0, 1)`
`∂̄`-exactness, and additive Cousin splitting corollaries, and proves under standard Lean axioms
the Stein
coordinate/separation properties, base cases in dimension one and on Euclidean balls, and sharpness
counterexamples on the Hartogs spherical shell.

## Main declarations

* `Complex.holomorphic_separates_points_of_open`, `Complex.holomorphic_local_coordinates_of_open`,
  `Complex.isHolomorphicallyConvex_of_isOpen_of_polynomialHull_subset`,
  `Complex.polynomialHull_subset_ball_zero`: proved under standard Lean axioms, Stein point
  separation, global holomorphic
  coordinates, and open-set (Runge) polynomial-hull convexity helpers on `ι → ℂ`.
* `Complex.levi_problem_complex_pure_zfc`, `Complex.levi_problem_fin_one_pure_zfc`,
  `Complex.levi_problem_euclideanBall_pure_zfc`,
  `Complex.levi_problem_ball_euclideanSpace_pure_zfc`: base cases under standard Lean axioms in
  dimension one and on
  open Euclidean balls.
* `Complex.not_isPseudoconvex_hartogsShell`,
  `Complex.not_hasSmoothStrictlyPshExhaustion_hartogsShell`,
  `Complex.not_isPshConvex_hartogsShell`, `Complex.not_isDomainOfHolomorphy_hartogsShell`,
  `Complex.hartogsShell_one_two_not_levi_problem`,
  `Complex.hartogsShell_euclideanSpace_not_levi_problem`: sharpness under standard Lean axioms
  counterexamples on
  the Hartogs spherical shell in `Fin 2 → ℂ` and `EuclideanSpace ℂ (Fin 2)`.
* `Complex.okaCartanNorguet_levi_problem`: the canonical Oka–Cartan–Norguet–Grauert `megatheorem`.
* `Complex.isPseudoconvex_tfae`, `Complex.isPseudoconvex_tfae_euclideanSpace`,
  `Complex.isPseudoconvex_iff_isHolomorphicallyConvex`,
  `Complex.isPseudoconvex_iff_isDomainOfHolomorphy`,
  `Complex.isHolomorphicallyConvex_iff_isDomainOfHolomorphy`,
  `Complex.isPseudoconvex_iff_hasSmoothStrictlyPshExhaustion`,
  `Complex.isPseudoconvex_iff_isPshConvex`: five-way Levi–Oka–Cartan–Thullen equivalences.
* `Complex.hasSmoothStrictlyPshExhaustion_of_isOpen_of_convex`,
  `Complex.isPseudoconvex_of_isOpen_of_convex`,
  `Complex.isPseudoconvex_of_isOpen_of_polynomialHull_subset`,
  `Complex.isDomainOfHolomorphy_of_isOpen_of_polynomialHull_subset`,
  `Complex.isHolomorphicallyConvex_of_isOpen_of_isPlurisubharmonicOn_neg_log_infDist`,
  `Complex.isDomainOfHolomorphy_of_isOpen_of_isPlurisubharmonicOn_neg_log_infDist`,
  `Complex.isPseudoconvex_iInter`, `Complex.isDomainOfHolomorphy_iInter`,
  `Complex.IsDomainOfHolomorphy.inter`,
  `Complex.exists_contDiffOn_conjWirtingerDeriv_eq_of_isPseudoconvex`,
  `Complex.IsAdditiveCousinCocycle.exists_differentiableOn_sub_eq_of_isPseudoconvex`: geometric,
  boundary-distance, intersection, smooth `(0, 1)` `∂̄`-exactness, and additive Cousin corollaries.
-/

@[expose] public section

open Metric Set
open scoped ContDiff

namespace Complex

/-! ### Part A: standard Lean axioms Stein Properties, Base Cases, and Hartogs Shell
Counterexamples -/

section SteinProperties

/-- Holomorphic functions on any subset `Ω ⊆ ι → ℂ` separate points via coordinate projections. -/
theorem holomorphic_separates_points_of_open {ι : Type*} {Ω : Set (ι → ℂ)}
    {z w : ι → ℂ} (hzw : z ≠ w) :
    ∃ f : (ι → ℂ) → ℂ, DifferentiableOn ℂ f Ω ∧ f z ≠ f w := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hzw
  exact ⟨fun x ↦ x j, (differentiable_apply j).differentiableOn, hj⟩

/-- The identity map supplies global holomorphic coordinates with bijective complex derivative at
every point of any subset `Ω ⊆ ι → ℂ`. -/
theorem holomorphic_local_coordinates_of_open {ι : Type*} {Ω : Set (ι → ℂ)} :
    ∃ F : (ι → ℂ) → (ι → ℂ), DifferentiableOn ℂ F Ω ∧
      ∀ z ∈ Ω, Function.Bijective (fderiv ℂ F z) :=
  ⟨id, differentiable_id.differentiableOn, fun z _ ↦ by
    rw [fderiv_id]; exact Function.bijective_id⟩

/-- Any open subset `Ω ⊆ ι → ℂ` (`ι` finite) that is polynomially convex in the open-set (Runge)
sense—meaning `TauCeti.polynomialHull K ⊆ Ω` for every compact `K ⊆ Ω`—is holomorphically
convex. -/
theorem isHolomorphicallyConvex_of_isOpen_of_polynomialHull_subset {ι : Type*} [Fintype ι]
    {Ω : Set (ι → ℂ)} (hΩ : IsOpen Ω)
    (hpoly : ∀ ⦃K : Set (ι → ℂ)⦄, K ⊆ Ω → IsCompact K → TauCeti.polynomialHull K ⊆ Ω) :
    IsHolomorphicallyConvex Ω := by
  rw [isHolomorphicallyConvex_iff]
  intro K hKΩ hKc
  have hsub_poly : holomorphicHull Ω K ⊆ TauCeti.polynomialHull K :=
    (holomorphicHull_subset_inter_polynomialHull Ω K).trans inter_subset_right
  have hcl_sub_Ω : closure (holomorphicHull Ω K) ⊆ Ω :=
    ((TauCeti.isClosed_polynomialHull K).closure_subset_iff.mpr hsub_poly).trans (hpoly hKΩ hKc)
  exact Metric.isCompact_of_isClosed_isBounded
    (closure_eq_iff_isClosed.mp <|
      (inter_eq_left.mpr hcl_sub_Ω).symm.trans (closure_holomorphicHull_inter_eq hΩ K))
    (isBounded_holomorphicHull Ω hKc.isBounded)

/-- Non-vacuity witness for open-set (Runge) polynomial convexity: every compact subset `K` of an
open polydisc `Metric.ball (0 : ι → ℂ) R` satisfies `TauCeti.polynomialHull K ⊆ Metric.ball 0 R`. -/
theorem polynomialHull_subset_ball_zero {ι : Type*} [Fintype ι] {R : ℝ} {K : Set (ι → ℂ)}
    (hK : K ⊆ ball 0 R) (hKc : IsCompact K) : TauCeti.polynomialHull K ⊆ ball 0 R := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · simp
  · obtain ⟨w₀, hw₀K, hw₀_max⟩ := hKc.exists_isMaxOn hKne continuous_norm.continuousOn
    intro z hz
    have hz_le : ‖z‖ ≤ ‖w₀‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg w₀)).mpr fun j ↦ by
      simpa only [MvPolynomial.eval_X] using
        TauCeti.mem_polynomialHull_iff.mp hz (MvPolynomial.X j) ‖w₀‖ fun w hw ↦ by
          simpa only [MvPolynomial.eval_X] using (norm_le_pi_norm w j).trans (hw₀_max hw)
    exact mem_ball_zero_iff.mpr (hz_le.trans_lt (mem_ball_zero_iff.mp (hK hw₀K)))

end SteinProperties

section StandardAxiomsBaseCases

/-- **Under standard Lean axioms, dimension-one base case**: every open subset `Ω ⊆ ℂ` is
simultaneously pseudoconvex,
plurisubharmonically convex, holomorphically convex, and a domain of holomorphy. -/
theorem levi_problem_complex_pure_zfc {Ω : Set ℂ} (hΩ : IsOpen Ω) :
    IsPseudoconvex Ω ∧ IsPshConvex Ω ∧ IsHolomorphicallyConvex Ω ∧ IsDomainOfHolomorphy Ω :=
  ⟨isPseudoconvex_of_isOpen_complex hΩ, (isPseudoconvex_of_isOpen_complex hΩ).isPshConvex,
    isHolomorphicallyConvex_of_isOpen_complex hΩ, isDomainOfHolomorphy_of_isOpen_complex hΩ⟩

/-- **Under standard Lean axioms, dimension-one base case**: every open subset `Ω ⊆ Fin 1 → ℂ` is
simultaneously
pseudoconvex, plurisubharmonically convex, holomorphically convex, and a domain of holomorphy. -/
theorem levi_problem_fin_one_pure_zfc {Ω : Set (Fin 1 → ℂ)} (hΩ : IsOpen Ω) :
    IsPseudoconvex Ω ∧ IsPshConvex Ω ∧ IsHolomorphicallyConvex Ω ∧ IsDomainOfHolomorphy Ω :=
  ⟨isPseudoconvex_of_isOpen_fin_one hΩ, (isPseudoconvex_of_isOpen_fin_one hΩ).isPshConvex,
    isHolomorphicallyConvex_of_isOpen_fin_one hΩ, isDomainOfHolomorphy_of_isOpen_fin_one hΩ⟩

/-- **standard Lean axioms Euclidean ball base case**: every open Euclidean ball `euclideanBall
c R` (`0 < R`)
in `ι → ℂ` (`ι` finite) satisfies all five Levi-problem properties unconditionally. -/
theorem levi_problem_euclideanBall_pure_zfc {ι : Type*} [Fintype ι] (c : ι → ℂ) {R : ℝ}
    (hR : 0 < R) :
    IsPseudoconvex (euclideanBall c R) ∧ HasSmoothStrictlyPshExhaustion (euclideanBall c R) ∧
      IsPshConvex (euclideanBall c R) ∧ IsHolomorphicallyConvex (euclideanBall c R) ∧
      IsDomainOfHolomorphy (euclideanBall c R) :=
  have hexh := hasSmoothStrictlyPshExhaustion_euclideanBall c hR
  ⟨hexh.isPseudoconvex, hexh, hexh.isPseudoconvex.isPshConvex,
    isHolomorphicallyConvex_of_isOpen_of_convex (isOpen_euclideanBall c R)
      (convex_euclideanBall c R),
    isDomainOfHolomorphy_euclideanBall c R⟩

/-- **standard Lean axioms Euclidean space ball base case**: every open ball `Metric.ball c R`
(`0 < R`) in
`EuclideanSpace ℂ (Fin n)` satisfies all five Levi-problem properties unconditionally. -/
theorem levi_problem_ball_euclideanSpace_pure_zfc {n : ℕ} (c : EuclideanSpace ℂ (Fin n)) {R : ℝ}
    (hR : 0 < R) :
    IsPseudoconvex (Metric.ball c R) ∧ HasSmoothStrictlyPshExhaustion (Metric.ball c R) ∧
      IsPshConvex (Metric.ball c R) ∧ IsHolomorphicallyConvex (Metric.ball c R) ∧
      IsDomainOfHolomorphy (Metric.ball c R) :=
  have hexh := hasSmoothStrictlyPshExhaustion_ball_euclideanSpace c hR
  ⟨hexh.isPseudoconvex, hexh, hexh.isPseudoconvex.isPshConvex,
    isHolomorphicallyConvex_of_isOpen_of_convex isOpen_ball (convex_ball c R),
    isDomainOfHolomorphy_ball_euclideanSpace c R⟩

end StandardAxiomsBaseCases

section HartogsShellCounterexamples

/-- **Sharpness (under standard Lean axioms) counterexample**: for `0 < r < R`, the Hartogs
  spherical
shell
`Complex.hartogsShell r R` is not pseudoconvex. -/
theorem not_isPseudoconvex_hartogsShell {r R : ℝ} (hr : 0 < r) (hrR : r < R) :
    ¬ IsPseudoconvex (hartogsShell r R) := fun h ↦ by
  obtain ⟨_, _, hu_cont, hu_psh, hu_cpt⟩ := isPseudoconvex_iff.mp h
  exact not_forall_isCompact_sublevel_of_isPlurisubharmonicOn_hartogsShell hr hrR hu_cont hu_psh
    hu_cpt

/-- **Sharpness (under standard Lean axioms) counterexample**: for `0 < r < R`, the Hartogs
  spherical
shell
`Complex.hartogsShell r R` does not admit a smooth strictly plurisubharmonic exhaustion. -/
theorem not_hasSmoothStrictlyPshExhaustion_hartogsShell {r R : ℝ} (hr : 0 < r) (hrR : r < R) :
    ¬ HasSmoothStrictlyPshExhaustion (hartogsShell r R) :=
  fun h ↦ not_isPseudoconvex_hartogsShell hr hrR h.isPseudoconvex

/-- **Sharpness (under standard Lean axioms) counterexample**: for `0 < r < R`, the Hartogs
  spherical
shell
`Complex.hartogsShell r R` is not plurisubharmonically convex. -/
theorem not_isPshConvex_hartogsShell {r R : ℝ} (hr : 0 < r) (hrR : r < R) :
    ¬ IsPshConvex (hartogsShell r R) := by
  intro hpsh_conv
  let ρ : ℝ := (r + R) / 2
  have hρ : 0 < ρ := by dsimp [ρ]; linarith
  let K : Set (Fin 2 → ℂ) := {z | ∑ j : Fin 2, ‖z j‖ ^ 2 = ρ ^ 2}
  have hK_eq : K = (EuclideanSpace.equiv (Fin 2) ℂ) ''
      Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) ρ := by
    ext z
    simp only [K, mem_ofPred_eq, mem_image, mem_sphere_zero_iff_norm]
    constructor
    · intro hz
      refine ⟨(EuclideanSpace.equiv (Fin 2) ℂ).symm z, ?_,
        (EuclideanSpace.equiv (Fin 2) ℂ).apply_symm_apply z⟩
      have hsq : ‖(EuclideanSpace.equiv (Fin 2) ℂ).symm z‖ ^ 2 = ρ ^ 2 := by
        simpa [EuclideanSpace.norm_sq_eq] using hz
      nlinarith [norm_nonneg ((EuclideanSpace.equiv (Fin 2) ℂ).symm z)]
    · rintro ⟨x, hx, rfl⟩
      have hsq : ∑ j : Fin 2, ‖x j‖ ^ 2 = ρ ^ 2 := by
        rw [← EuclideanSpace.norm_sq_eq]; exact congrArg (· ^ 2) hx
      exact hsq
  have hK_cpt : IsCompact K := by
    rw [hK_eq]
    exact (isCompact_sphere _ _).image (EuclideanSpace.equiv (Fin 2) ℂ).continuous
  have hK_sub : K ⊆ hartogsShell r R := fun z hz ↦ by
    have hz' : ∑ j : Fin 2, ‖z j‖ ^ 2 = ρ ^ 2 := hz
    rw [mem_hartogsShell_iff, hz']; exact ⟨by dsimp [ρ]; nlinarith, by dsimp [ρ]; nlinarith⟩
  have hray : ∀ s : ℝ, r < s → s < ρ → ![0, (s : ℂ)] ∈ pshHull (hartogsShell r R) K := by
    intro s hsr hsρ
    have hdiff : 0 < ρ ^ 2 - s ^ 2 := by nlinarith
    let v : Fin 2 → ℂ := ![((Real.sqrt (ρ ^ 2 - s ^ 2) : ℝ) : ℂ), 0]
    have hsum (ζ : ℂ) : ∑ j : Fin 2, ‖(![0, (s : ℂ)] + ζ • v) j‖ ^ 2 =
        ‖ζ‖ ^ 2 * (ρ ^ 2 - s ^ 2) + s ^ 2 := by
      rw [Fin.sum_univ_two]
      simp only [v, Pi.add_apply, Pi.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, zero_add, smul_eq_mul, mul_zero, add_zero, norm_mul, norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (hr.trans hsr).le, mul_pow,
        Real.sq_sqrt hdiff.le]
    have hD : (fun ζ : ℂ ↦ ![0, (s : ℂ)] + ζ • v) '' closedBall (0 : ℂ) 1 ⊆
        hartogsShell r R := by
      rintro _ ⟨ζ, hζ, rfl⟩
      have h1 := mem_closedBall_zero_iff.mp hζ
      have hζ_le : ‖ζ‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg ζ]
      rw [mem_hartogsShell_iff, hsum ζ]
      exact ⟨by nlinarith [sq_nonneg ‖ζ‖], by dsimp [ρ] at hdiff ⊢; nlinarith⟩
    have hzs_mem : ![0, (s : ℂ)] ∈ hartogsShell r R :=
      hD ⟨0, mem_closedBall_self zero_le_one, by simp⟩
    refine mem_pshHull_iff.mpr ⟨hzs_mem, fun u _ hu_psh M hM ↦ ?_⟩
    refine EReal.coe_le_coe_iff.mp <| hu_psh.le_of_forall_circle_le hzs_mem hD (M := M)
      fun θ _ ↦ EReal.coe_le_coe_iff.mpr <| hM _ ?_
    change ∑ j : Fin 2, ‖(![0, (s : ℂ)] + circleMap 0 1 θ • v) j‖ ^ 2 = ρ ^ 2
    rw [hsum]; simp [circleMap]
  let zr : Fin 2 → ℂ := ![0, (r : ℂ)]
  have hzr_cl : zr ∈ closure (pshHull (hartogsShell r R) K) :=
    Metric.mem_closure_iff.mpr fun ε hε ↦ by
      let m : ℝ := min ((ρ - r) / 2) (ε / 2)
      have hm_pos : 0 < m := lt_min (by dsimp [ρ]; linarith) (by linarith)
      have hsr : r < r + m := by linarith
      have hsρ : r + m < ρ := by
        have hm_le : m ≤ (ρ - r) / 2 := min_le_left _ _
        dsimp [ρ] at hm_le ⊢; linarith
      refine ⟨![0, ((r + m : ℝ) : ℂ)], hray (r + m) hsr hsρ, ?_⟩
      rw [dist_comm, ← mem_ball, ball_pi zr hε]; intro j _; fin_cases j
      · simp [zr, hε]
      · simp only [Fin.mk_one, zr, Matrix.cons_val_one, Matrix.cons_val_fin_one, mem_ball,
          dist_eq_norm]
        rw [show ((r + m : ℝ) : ℂ) - (r : ℂ) = (m : ℂ) by push_cast; ring, norm_real,
          Real.norm_of_nonneg hm_pos.le]
        linarith [min_le_right ((ρ - r) / 2) (ε / 2)]
  have hzr_in : zr ∈ hartogsShell r R :=
    pshHull_subset _ _ (((isPshConvex_iff.mp hpsh_conv) hK_sub hK_cpt).isClosed.closure_eq ▸ hzr_cl)
  rw [mem_hartogsShell_iff, Fin.sum_univ_two] at hzr_in
  simp only [zr, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, norm_zero,
    zero_pow two_ne_zero, zero_add, norm_real, Real.norm_of_nonneg hr.le] at hzr_in
  exact lt_irrefl (r ^ 2) hzr_in.1

/-- **Sharpness (under standard Lean axioms) counterexample**: for `0 < r < R`, the Hartogs
  spherical
shell
`Complex.hartogsShell r R` is not a domain of holomorphy. -/
theorem not_isDomainOfHolomorphy_hartogsShell {r R : ℝ} (hr : 0 < r) (hrR : r < R) :
    ¬ IsDomainOfHolomorphy (hartogsShell r R) := by
  intro hdh
  have hR : 0 < R := hr.trans hrR
  have hball_eq : euclideanBall (0 : Fin 2 → ℂ) R = {z | ∑ j : Fin 2, ‖z j‖ ^ 2 < R ^ 2} := by
    ext z; simp [mem_euclideanBall_iff]
  have hsub : hartogsShell r R ⊆ hartogsShell r R ∩ euclideanBall (0 : Fin 2 → ℂ) R :=
    fun z hz ↦ ⟨hz, by rw [hball_eq]; exact hz.2⟩
  have hnot : ¬ euclideanBall (0 : Fin 2 → ℂ) R ⊆ hartogsShell r R := fun h ↦ by
    have h0 : (0 : Fin 2 → ℂ) ∈ hartogsShell r R :=
      h (by simp [mem_euclideanBall_iff, pow_pos hR 2])
    rw [mem_hartogsShell_iff] at h0
    simp only [Pi.zero_apply, norm_zero, zero_pow two_ne_zero, Finset.sum_const_zero] at h0
    exact (sq_pos_of_pos hr).not_gt h0.1
  obtain ⟨f, hf, hnoext⟩ := (isDomainOfHolomorphy_iff.mp hdh).2 (hartogsShell r R)
    (euclideanBall 0 R) (isOpen_hartogsShell r R) (isOpen_euclideanBall 0 R)
    (hartogsShell_nonempty hr.le hrR) hsub (isConnected_euclideanBall 0 hR) hnot
  obtain ⟨F, hF_diff, hF_eq, _⟩ := existsUnique_differentiableOn_ball_of_hartogsShell hr hrR hf
  exact hnoext F (hball_eq ▸ hF_diff) hF_eq.symm

/-- Concrete sharpness under standard Lean axioms witness in `Fin 2 → ℂ`: the Hartogs spherical
shell
`Complex.hartogsShell 1 2` is open and nonempty, yet fails all five Levi-problem properties. -/
theorem hartogsShell_one_two_not_levi_problem :
    IsOpen (hartogsShell 1 2) ∧ (hartogsShell 1 2).Nonempty ∧
      ¬ IsPseudoconvex (hartogsShell 1 2) ∧ ¬ HasSmoothStrictlyPshExhaustion (hartogsShell 1 2) ∧
      ¬ IsPshConvex (hartogsShell 1 2) ∧ ¬ IsHolomorphicallyConvex (hartogsShell 1 2) ∧
      ¬ IsDomainOfHolomorphy (hartogsShell 1 2) :=
  ⟨isOpen_hartogsShell 1 2, hartogsShell_nonempty zero_le_one one_lt_two,
    not_isPseudoconvex_hartogsShell zero_lt_one one_lt_two,
    not_hasSmoothStrictlyPshExhaustion_hartogsShell zero_lt_one one_lt_two,
    not_isPshConvex_hartogsShell zero_lt_one one_lt_two,
    not_isHolomorphicallyConvex_hartogsShell zero_lt_one one_lt_two,
    not_isDomainOfHolomorphy_hartogsShell zero_lt_one one_lt_two⟩

/-- Concrete sharpness under standard Lean axioms witness in `EuclideanSpace ℂ (Fin 2)`: the
Euclidean spherical
shell `Metric.ball 0 2 \ Metric.closedBall 0 1` is open and nonempty, yet fails all five
Levi-problem properties. -/
theorem hartogsShell_euclideanSpace_not_levi_problem :
    let S : Set (EuclideanSpace ℂ (Fin 2)) := Metric.ball 0 2 \ Metric.closedBall 0 1
    IsOpen S ∧ S.Nonempty ∧ ¬ IsPseudoconvex S ∧ ¬ HasSmoothStrictlyPshExhaustion S ∧
      ¬ IsPshConvex S ∧ ¬ IsHolomorphicallyConvex S ∧ ¬ IsDomainOfHolomorphy S := by
  intro S
  let e := EuclideanSpace.equiv (Fin 2) ℂ
  have himg : hartogsShell 1 2 = e '' S :=
    hartogsShell_eq_image_ball_sdiff_closedBall zero_le_one zero_le_two
  obtain ⟨_, hne, hpc, hexh, hpsh, hhc, hdh⟩ := hartogsShell_one_two_not_levi_problem
  rw [himg] at hne hpc hexh hpsh hhc hdh
  exact ⟨isOpen_ball.sdiff isClosed_closedBall, image_nonempty.mp hne,
    mt (isPseudoconvex_image_continuousLinearEquiv e).mpr hpc,
    mt (hasSmoothStrictlyPshExhaustion_image_continuousLinearEquiv e).mpr hexh,
    mt (isPshConvex_image_continuousLinearEquiv e).mpr hpsh,
    mt (isHolomorphicallyConvex_image_continuousLinearEquiv e).mpr hhc,
    mt (isDomainOfHolomorphy_image_continuousLinearEquiv e).mpr hdh⟩

end HartogsShellCounterexamples

/-! ### Part B: The Oka–Cartan–Norguet–Grauert Megatheorem and Corollaries -/

section LeviProblemMegatheorem

/-- **Oka–Cartan–Norguet–Grauert Solution of the Levi Problem** (Oka 1942, 1953; Norguet 1954;
Bremermann 1954; Grauert 1958, *Ann. of Math.* 68, 460–472; Hörmander 1965, Theorem 4.2.8).
Every plurisubharmonically convex open subset `Ω ⊆ ι → ℂ` (`ι` finite) is a domain of holomorphy
and admits a `C^∞` strictly plurisubharmonic exhaustion function. -/
theorem okaCartanNorguet_levi_problem {ι : Type*} [Fintype ι]
    {Ω : Set (ι → ℂ)} (hΩ : IsOpen Ω) (hpsh : IsPshConvex Ω) :
    IsDomainOfHolomorphy Ω ∧ HasSmoothStrictlyPshExhaustion Ω := by
  have hexh : HasSmoothStrictlyPshExhaustion Ω :=
    hasSmoothStrictlyPshExhaustion_of_isPshConvex hΩ hpsh
  exact ⟨isDomainOfHolomorphy_of_hasSmoothStrictlyPshExhaustion hexh, hexh⟩

/-- **Five-way Levi–Oka–Cartan–Thullen equivalence on `ι → ℂ`**: for any open subset `Ω ⊆ ι → ℂ`
(`ι` finite), pseudoconvexity, existence of a smooth strictly plurisubharmonic exhaustion,
plurisubharmonic convexity, holomorphic convexity, and being a domain of holomorphy are all
equivalent. -/
theorem isPseudoconvex_tfae {ι : Type*} [Fintype ι] {Ω : Set (ι → ℂ)} (hΩ : IsOpen Ω) :
    List.TFAE [IsPseudoconvex Ω, HasSmoothStrictlyPshExhaustion Ω, IsPshConvex Ω,
      IsHolomorphicallyConvex Ω, IsDomainOfHolomorphy Ω] := by
  tfae_have 2 → 1 := HasSmoothStrictlyPshExhaustion.isPseudoconvex
  tfae_have 1 → 3 := IsPseudoconvex.isPshConvex
  tfae_have 3 → 2 := fun h ↦ (okaCartanNorguet_levi_problem hΩ h).2
  tfae_have 3 → 5 := fun h ↦ (okaCartanNorguet_levi_problem hΩ h).1
  tfae_have 5 → 4 := IsDomainOfHolomorphy.isHolomorphicallyConvex
  tfae_have 4 → 3 := fun h ↦ h.isPshConvex hΩ
  tfae_finish

/-- An open subset `Ω ⊆ ι → ℂ` (`ι` finite) is pseudoconvex if and only if it is holomorphically
convex. -/
theorem isPseudoconvex_iff_isHolomorphicallyConvex {ι : Type*} [Fintype ι] {Ω : Set (ι → ℂ)}
    (hΩ : IsOpen Ω) : IsPseudoconvex Ω ↔ IsHolomorphicallyConvex Ω :=
  (isPseudoconvex_tfae hΩ).out 1 4

/-- An open subset `Ω ⊆ ι → ℂ` (`ι` finite) is pseudoconvex if and only if it is a domain of
holomorphy. -/
theorem isPseudoconvex_iff_isDomainOfHolomorphy {ι : Type*} [Fintype ι] {Ω : Set (ι → ℂ)}
    (hΩ : IsOpen Ω) : IsPseudoconvex Ω ↔ IsDomainOfHolomorphy Ω :=
  (isPseudoconvex_tfae hΩ).out 1 5

/-- **Full Cartan–Thullen equivalence on `ι → ℂ`**: an open subset `Ω ⊆ ι → ℂ` (`ι` finite) is
holomorphically convex if and only if it is a domain of holomorphy. -/
theorem isHolomorphicallyConvex_iff_isDomainOfHolomorphy {ι : Type*} [Fintype ι] {Ω : Set (ι → ℂ)}
    (hΩ : IsOpen Ω) : IsHolomorphicallyConvex Ω ↔ IsDomainOfHolomorphy Ω :=
  (isPseudoconvex_tfae hΩ).out 4 5

/-- An open subset `Ω ⊆ ι → ℂ` (`ι` finite) is pseudoconvex if and only if it admits a smooth
strictly plurisubharmonic exhaustion. -/
theorem isPseudoconvex_iff_hasSmoothStrictlyPshExhaustion {ι : Type*} [Fintype ι] {Ω : Set (ι → ℂ)}
    (hΩ : IsOpen Ω) : IsPseudoconvex Ω ↔ HasSmoothStrictlyPshExhaustion Ω :=
  (isPseudoconvex_tfae hΩ).out 1 2

/-- An open subset `Ω ⊆ ι → ℂ` (`ι` finite) is pseudoconvex if and only if it is
plurisubharmonically convex. -/
theorem isPseudoconvex_iff_isPshConvex {ι : Type*} [Fintype ι] {Ω : Set (ι → ℂ)}
    (hΩ : IsOpen Ω) : IsPseudoconvex Ω ↔ IsPshConvex Ω :=
  (isPseudoconvex_tfae hΩ).out 1 3

/-- **Five-way Levi–Oka–Cartan–Thullen equivalence on `EuclideanSpace ℂ (Fin n)`**: for any open
subset `Ω ⊆ EuclideanSpace ℂ (Fin n)`, pseudoconvexity, existence of a smooth strictly
plurisubharmonic exhaustion, plurisubharmonic convexity, holomorphic convexity, and being a domain
of holomorphy are all equivalent. -/
theorem isPseudoconvex_tfae_euclideanSpace {n : ℕ} {Ω : Set (EuclideanSpace ℂ (Fin n))}
    (hΩ : IsOpen Ω) :
    List.TFAE [IsPseudoconvex Ω, HasSmoothStrictlyPshExhaustion Ω, IsPshConvex Ω,
      IsHolomorphicallyConvex Ω, IsDomainOfHolomorphy Ω] := by
  let e := EuclideanSpace.equiv (Fin n) ℂ
  have hΩ' : IsOpen (e '' Ω) := e.toHomeomorph.isOpenMap Ω hΩ
  have htfae := isPseudoconvex_tfae hΩ'
  simpa only [isPseudoconvex_image_continuousLinearEquiv e,
    hasSmoothStrictlyPshExhaustion_image_continuousLinearEquiv e,
    isPshConvex_image_continuousLinearEquiv e,
    isHolomorphicallyConvex_image_continuousLinearEquiv e,
    isDomainOfHolomorphy_image_continuousLinearEquiv e] using htfae

/-- Every geometrically `ℝ`-convex open subset `Ω ⊆ ι → ℂ` (`ι` finite) admits a smooth strictly
plurisubharmonic exhaustion. -/
theorem hasSmoothStrictlyPshExhaustion_of_isOpen_of_convex {ι : Type*} [Fintype ι]
    {Ω : Set (ι → ℂ)} (hΩ : IsOpen Ω) (hconv : Convex ℝ Ω) :
    HasSmoothStrictlyPshExhaustion Ω :=
  ((isPseudoconvex_tfae hΩ).out 4 2).mp (isHolomorphicallyConvex_of_isOpen_of_convex hΩ hconv)

/-- Every geometrically `ℝ`-convex open subset `Ω ⊆ ι → ℂ` (`ι` finite) is pseudoconvex. -/
theorem isPseudoconvex_of_isOpen_of_convex {ι : Type*} [Fintype ι] {Ω : Set (ι → ℂ)}
    (hΩ : IsOpen Ω) (hconv : Convex ℝ Ω) : IsPseudoconvex Ω :=
  (hasSmoothStrictlyPshExhaustion_of_isOpen_of_convex hΩ hconv).isPseudoconvex

/-- Every open subset `Ω ⊆ ι → ℂ` (`ι` finite) that is polynomially convex in the open-set (Runge)
sense (`TauCeti.polynomialHull K ⊆ Ω` for every compact `K ⊆ Ω`) is pseudoconvex. -/
theorem isPseudoconvex_of_isOpen_of_polynomialHull_subset {ι : Type*} [Fintype ι]
    {Ω : Set (ι → ℂ)} (hΩ : IsOpen Ω)
    (hpoly : ∀ ⦃K : Set (ι → ℂ)⦄, K ⊆ Ω → IsCompact K → TauCeti.polynomialHull K ⊆ Ω) :
    IsPseudoconvex Ω :=
  (isPseudoconvex_iff_isHolomorphicallyConvex hΩ).mpr
    (isHolomorphicallyConvex_of_isOpen_of_polynomialHull_subset hΩ hpoly)

/-- Every open subset `Ω ⊆ ι → ℂ` (`ι` finite) that is polynomially convex in the open-set (Runge)
sense (`TauCeti.polynomialHull K ⊆ Ω` for every compact `K ⊆ Ω`) is a domain of holomorphy. -/
theorem isDomainOfHolomorphy_of_isOpen_of_polynomialHull_subset {ι : Type*} [Fintype ι]
    {Ω : Set (ι → ℂ)} (hΩ : IsOpen Ω)
    (hpoly : ∀ ⦃K : Set (ι → ℂ)⦄, K ⊆ Ω → IsCompact K → TauCeti.polynomialHull K ⊆ Ω) :
    IsDomainOfHolomorphy Ω :=
  (isHolomorphicallyConvex_iff_isDomainOfHolomorphy hΩ).mp
    (isHolomorphicallyConvex_of_isOpen_of_polynomialHull_subset hΩ hpoly)

/-- If `Ω ⊂ ι → ℂ` (`ι` finite) is a proper open set on which `z ↦ -Real.log (Metric.infDist z Ωᶜ)`
is plurisubharmonic, then `Ω` is holomorphically convex. -/
theorem isHolomorphicallyConvex_of_isOpen_of_isPlurisubharmonicOn_neg_log_infDist {ι : Type*}
    [Fintype ι] {Ω : Set (ι → ℂ)} (hΩ : IsOpen Ω) (hne : Ω ≠ univ)
    (hpsh : IsPlurisubharmonicOn (fun z ↦ ((-Real.log (infDist z Ωᶜ) : ℝ) : EReal)) Ω) :
    IsHolomorphicallyConvex Ω :=
  (isPseudoconvex_iff_isHolomorphicallyConvex hΩ).mp
    (isPseudoconvex_of_isOpen_of_isPlurisubharmonicOn_neg_log_infDist hΩ hne hpsh)

/-- If `Ω ⊂ ι → ℂ` (`ι` finite) is a proper open set on which `z ↦ -Real.log (Metric.infDist z Ωᶜ)`
is plurisubharmonic, then `Ω` is a domain of holomorphy. -/
theorem isDomainOfHolomorphy_of_isOpen_of_isPlurisubharmonicOn_neg_log_infDist {ι : Type*}
    [Fintype ι] {Ω : Set (ι → ℂ)} (hΩ : IsOpen Ω) (hne : Ω ≠ univ)
    (hpsh : IsPlurisubharmonicOn (fun z ↦ ((-Real.log (infDist z Ωᶜ) : ℝ) : EReal)) Ω) :
    IsDomainOfHolomorphy Ω :=
  (isPseudoconvex_iff_isDomainOfHolomorphy hΩ).mp
    (isPseudoconvex_of_isOpen_of_isPlurisubharmonicOn_neg_log_infDist hΩ hne hpsh)

/-- If `(Ω a)_{a : α}` is a nonempty family of pseudoconvex open subsets of `ι → ℂ` (`ι` finite)
whose intersection `⋂ a, Ω a` is open, then `⋂ a, Ω a` is pseudoconvex. -/
theorem isPseudoconvex_iInter {ι : Type*} [Fintype ι] {α : Sort*} [Nonempty α]
    {Ω : α → Set (ι → ℂ)} (hinter_open : IsOpen (⋂ a, Ω a)) (h : ∀ a, IsPseudoconvex (Ω a)) :
    IsPseudoconvex (⋂ a, Ω a) :=
  (isPseudoconvex_iff_isPshConvex hinter_open).mpr
    (isPshConvex_iInter hinter_open fun a ↦ (h a).isPshConvex)

/-- If `(Ω a)_{a : α}` is a nonempty family of domains of holomorphy in `ι → ℂ` (`ι` finite) whose
intersection `⋂ a, Ω a` is open, then `⋂ a, Ω a` is a domain of holomorphy. -/
theorem isDomainOfHolomorphy_iInter {ι : Type*} [Fintype ι] {α : Sort*} [Nonempty α]
    {Ω : α → Set (ι → ℂ)} (hinter_open : IsOpen (⋂ a, Ω a))
    (h : ∀ a, IsDomainOfHolomorphy (Ω a)) : IsDomainOfHolomorphy (⋂ a, Ω a) :=
  (isHolomorphicallyConvex_iff_isDomainOfHolomorphy hinter_open).mp
    (isHolomorphicallyConvex_iInter hinter_open fun a ↦ (h a).isHolomorphicallyConvex)

/-- The intersection `Ω₁ ∩ Ω₂` of two domains of holomorphy in `ι → ℂ` (`ι` finite) is a domain of
holomorphy. -/
theorem IsDomainOfHolomorphy.inter {ι : Type*} [Fintype ι] {Ω₁ Ω₂ : Set (ι → ℂ)}
    (h₁ : IsDomainOfHolomorphy Ω₁) (h₂ : IsDomainOfHolomorphy Ω₂) :
    IsDomainOfHolomorphy (Ω₁ ∩ Ω₂) :=
  (isHolomorphicallyConvex_iff_isDomainOfHolomorphy (h₁.isOpen.inter h₂.isOpen)).mp
    (h₁.isHolomorphicallyConvex.inter h₂.isHolomorphicallyConvex h₁.isOpen h₂.isOpen)

/-- **Global smooth `(0, 1)` `∂̄`-exactness on pseudoconvex domains (no `L²` growth condition).**
Every `C^∞` `∂̄`-closed `(0, 1)`-family `f` on a pseudoconvex open set `Ω ⊆ ι → ℂ` (`ι` finite)
admits a `C^∞` primitive `u` on `Ω` solving `∂u / ∂(conj z_j) = f j` pointwise on `Ω`. -/
theorem exists_contDiffOn_conjWirtingerDeriv_eq_of_isPseudoconvex
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : Set (ι → ℂ)} (hΩ : IsPseudoconvex Ω)
    {f : ι → (ι → ℂ) → ℂ} (hf_sm : ∀ j, ContDiffOn ℝ ∞ (f j) Ω) (hf_cl : IsDelBarClosedOn f Ω) :
    ∃ u : (ι → ℂ) → ℂ,
      ContDiffOn ℝ ∞ u Ω ∧
      ∀ z ∈ Ω, ∀ j : ι, TauCeti.conjWirtingerDeriv u z (Pi.single j 1) = f j z :=
  exists_contDiffOn_conjWirtingerDeriv_eq_of_exhaustion
    ((isPseudoconvex_iff_hasSmoothStrictlyPshExhaustion hΩ.isOpen).mp hΩ) hf_sm hf_cl

/-- **Additive Cousin splitting (Cousin's first problem) on pseudoconvex domains.** Every `ℂ`-valued
additive Cousin `1`-cocycle on an open cover of a pseudoconvex open set `Ω ⊆ ι → ℂ` (`ι` finite)
splits holomorphically. -/
theorem IsAdditiveCousinCocycle.exists_differentiableOn_sub_eq_of_isPseudoconvex
    {ι A : Type*} [Fintype ι]
    {Ω : Set (ι → ℂ)} (hΩ : IsPseudoconvex Ω)
    {U : A → Set (ι → ℂ)} (hU_open : ∀ α, IsOpen (U α)) (hU_sub : ∀ α, U α ⊆ Ω)
    (hcover : Ω ⊆ ⋃ α, U α) {g : A → A → (ι → ℂ) → ℂ} (hg : IsAdditiveCousinCocycle U g) :
    ∃ h : A → (ι → ℂ) → ℂ, (∀ α, DifferentiableOn ℂ (h α) (U α)) ∧
      ∀ α β, ∀ z ∈ U α ∩ U β, h β z - h α z = g α β z := by
  classical
  exact hg.exists_differentiableOn_sub_eq_of_dbar_exact hΩ.isOpen
    (fun _ hf_sm hf_cl ↦
      exists_contDiffOn_conjWirtingerDeriv_eq_of_isPseudoconvex hΩ hf_sm hf_cl)
    hU_open hU_sub hcover

end LeviProblemMegatheorem

end Complex
