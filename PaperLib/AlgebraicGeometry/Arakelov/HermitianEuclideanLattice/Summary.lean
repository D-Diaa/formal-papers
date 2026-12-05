module

public
import PaperLib.AlgebraicGeometry.Arakelov.HermitianEuclideanLattice.ArakelovVanishingRigidity
public import PaperLib.AlgebraicGeometry.Arakelov.HermitianEuclideanLattice.BlichfeldtBallCount
public
import PaperLib.AlgebraicGeometry.Arakelov.HermitianEuclideanLattice.DualLatticeTransference
public
import PaperLib.AlgebraicGeometry.Arakelov.HermitianEuclideanLattice.EuclideanArakelovDegree
public import PaperLib.AlgebraicGeometry.Arakelov.HermitianEuclideanLattice.GaussianShellDecay
public import PaperLib.AlgebraicGeometry.Arakelov.HermitianEuclideanLattice.HermitianSplitSheaf

/-!
# Hermitian Euclidean Lattices, Gillet–Soulé Theta Comparison, and Split Bundle Rigidity

Following H. Gillet and C. Soulé (*Israel J. Math.* **74** (1991), 347–357) and J.-B. Bost (*Duke
Math. J.* **82** (1996), 21–70), this headline module synthesizes the six foundational sub-pillars
of Euclidean geometry of numbers and arithmetic vector bundles inside `namespace
HermitianEuclideanLattice`:

1. **Polar-Dual Euclidean Arakelov Degree and Primal-or-Dual Short Vectors**:
   anti-symmetry of `ZLattice.eucArakelovDegree` and `ZLattice.eucArakelovSlope` and inversion of
   `ZLattice.eucArakelovNorm` on `ZLattice.polarDualLattice`, rank-one primal-or-dual unit-ball
   short vectors (`3 ≤ max ncard`), and planar unimodular diagonal sharpness (`λ₁(L) λ₁(L^∨) < ε`).
2. **Blichfeldt–Minkowski Small-Section Bounds via Euclidean Arakelov Degree**:
   equality of open-ball and closed-ball Haar measures, Blichfeldt's lower bound and
   Davenport–Henk–Minkowski's upper bound on `(ZLattice.arakelovSmallBall L 1).ncard` via
   `Real.exp (ZLattice.eucArakelovDegree L)`, and Minkowski's non-vanishing criterion.
3. **Euclidean Discrete Small-Ball $h^0$ vs. Gaussian Theta $h^0$ Comparison**:
   `euclideanBallH0`, `euclideanThetaH0`, and `splitSectionH0`, sub-minimum vanishing equivalence,
   Gillet–Soulé's uniform sandwich `|euclideanThetaH0 L - euclideanBallH0 L 1| ≤ max π c_n`,
   radius-`R` homothety comparison, and the Blichfeldt–Arakelov lower bound on `euclideanThetaH0`.
4. **Split Hermitian Vector Bundles over $\mathrm{Spec}\,\mathcal{O}_K$ & Multi-Pillar Sharpness**:
   Serre canonical-dual vanishing above `2 * arakelovGenus K` for split slope-semistable bundles,
   degree-zero summand vanishing, coordinate principality rigidity, torsion-unit upper bound
   `(w_K + 1) ^ r`, principal saturation equivalence, and sharpness witnesses across `ℤ^n`, `2ℤ^n`,
   `ℚ`, and `CyclotomicField 5 ℚ`.

## Main declarations

- `HermitianEuclideanLattice.eucArakelovDegree_polarDualLattice`,
  `HermitianEuclideanLattice.eucArakelovSlope_polarDualLattice`,
  `HermitianEuclideanLattice.eucArakelovNorm_polarDualLattice`,
  `HermitianEuclideanLattice.rank_one_exists_nonzero_smallBall_or_polarDual`,
  `HermitianEuclideanLattice.planar_unimodular_exists_arakelovFirstMin_mul_lt`.
- `HermitianEuclideanLattice.blichfeldt_ncard_smallBall_one_ge_of_eucArakelovDegree`,
  `HermitianEuclideanLattice.blichfeldtCovolume_ncard_smallBall_one_le_of_eucArakelovDegree`,
  `HermitianEuclideanLattice.minkowski_exists_nonzero_smallBall_one_of_eucArakelovDegree`,
  `HermitianEuclideanLattice.minkowski_three_le_ncard_smallBall_one_of_eucArakelovDegree`.
- `HermitianEuclideanLattice.euclideanBallH0`, `HermitianEuclideanLattice.euclideanThetaH0`,
  `HermitianEuclideanLattice.splitSectionH0`,
  `HermitianEuclideanLattice.euclideanBallH0_eq_zero_iff`,
  `HermitianEuclideanLattice.abs_euclideanThetaH0_sub_euclideanBallH0_one_le`,
  `HermitianEuclideanLattice.abs_euclideanThetaH0_inv_smul_sub_euclideanBallH0_le`,
  `HermitianEuclideanLattice.blichfeldt_eucArakelovDegree_le_euclideanThetaH0`.
- `HermitianEuclideanLattice.canonicalDualBundle_globalSections_of_two_mul_genus_lt`,
  `HermitianEuclideanLattice.natCard_canonicalDualBundle_of_two_mul_genus_lt`,
  `HermitianEuclideanLattice.mk_lineSummands_eq_zero_of_mem_globalSections`,
  `HermitianEuclideanLattice.natCard_globalSections_le_torsionOrder_pow`,
  `HermitianEuclideanLattice.natCard_globalSections_le_card_torsion_pow`,
  `HermitianEuclideanLattice.natCard_globalSections_eq_torsionOrder_pow_iff`.
- `HermitianEuclideanLattice.euclideanBallH0_eucArakelovStdLattice_one`,
  `HermitianEuclideanLattice.euclideanBallH0_eucArakelovTwoStdLattice_one`,
  `HermitianEuclideanLattice.natCard_semistablePrincipalRatBundle_globalSections`,
  `HermitianEuclideanLattice.natCard_unstableBalancedRatBundle_globalSections`,
  `HermitianEuclideanLattice.exists_balanced_rat_bundle_natCard_gt_torsion_bound`,
  `HermitianEuclideanLattice.cyclotomic_five_exists_semistable_degree_zero_vanishing`.

`\label{subsec:hermitian-euclidean-lattice}`, synthesizing Bost (1996, *Duke Math. J.* **82**,
21–70) and Gillet–Soulé (1991, *Israel J. Math.* **74**, 347–357):

- `\label{thm:hel-polar-dual-degree-and-minima}`: `polarDualLattice_eq_dual`,
  `eucArakelovDegree_polarDualLattice`, `eucArakelovSlope_polarDualLattice`,
  `eucArakelovNorm_polarDualLattice`, `eucArakelovDegree_add_polarDualLattice`,
  `eucArakelovSlope_add_polarDualLattice`, `eucArakelovNorm_mul_polarDualLattice`,
  `arakelovFirstMin_eq_polarDualUnitBall_successiveMin`,
  `one_le_arakelovFirstMin_mul_last_polarDual`, `arakelovFirstMin_mul_polarDual_rank_one`,
  `rank_one_exists_nonzero_smallBall_or_polarDual`,
  `rank_one_three_le_max_ncard_smallBall_polarDual`,
  `planar_unimodular_exists_arakelovFirstMin_mul_lt`.
- `\label{thm:hel-blichfeldt-minkowski-arakelov-degree}`: `measureReal_ball_eq_closedBall`,
  `blichfeldt_ncard_smallBall_ge_of_eucArakelovDegree`,
  `blichfeldt_ncard_smallBall_one_ge_of_eucArakelovDegree`,
  `blichfeldtCovolume_ncard_smallBall_le_of_eucArakelovDegree`,
  `blichfeldtCovolume_ncard_smallBall_one_le_of_eucArakelovDegree`,
  `minkowski_exists_nonzero_smallBall_one_of_eucArakelovDegree`,
  `minkowski_three_le_ncard_smallBall_one_of_eucArakelovDegree`.
- `\label{def:hel-euclidean-ball-and-theta-h0}`: `euclideanBallH0`, `euclideanBallH0_def`,
  `euclideanThetaH0`, `euclideanThetaH0_def`, `splitSectionH0`, `splitSectionH0_def`.
- `\label{thm:hel-gillet-soule-theta-comparison}`: `euclideanBallH0_zero`, `euclideanBallH0_smul`,
  `euclideanBallH0_nonneg`, `euclideanBallH0_mono`, `euclideanBallH0_eq_zero_iff`,
  `log_three_le_euclideanBallH0_of_firstMin_le`, `euclideanThetaH0_bot`, `euclideanThetaH0_nonneg`,
  `euclideanBallH0_one_sub_pi_le_euclideanThetaH0`,
  `euclideanThetaH0_le_euclideanBallH0_one_add_gsShellLogOffset`,
  `abs_euclideanThetaH0_sub_euclideanBallH0_one_le`, `euclideanThetaH0_inv_smul`,
  `abs_euclideanThetaH0_inv_smul_sub_euclideanBallH0_le`,
  `blichfeldt_eucArakelovDegree_le_euclideanBallH0_one`,
  `blichfeldt_eucArakelovDegree_le_euclideanThetaH0`.
- `\label{thm:hel-split-serre-vanishing-and-rigidity}`: `splitSectionH0_directSum`,
  `splitSectionH0_nonneg`, `splitSectionH0_eq_zero_iff`,
  `canonicalDualBundle_globalSections_of_forall_two_mul_genus_lt`,
  `canonicalDualBundle_globalSections_of_two_mul_genus_lt`,
  `natCard_canonicalDualBundle_of_two_mul_genus_lt`,
  `splitSectionH0_canonicalDualBundle_of_two_mul_genus_lt`,
  `arakelovSlope_eq_zero_of_arakelovDegree_eq_zero`,
  `degree_lineSummands_eq_zero_of_semistable_deg_zero`,
  `mk_lineSummands_eq_zero_of_mem_globalSections`,
  `archNormAt_eq_one_of_mem_globalSections_of_semistable_deg_zero`,
  `natCard_globalSections_le_torsionOrder_pow`, `natCard_globalSections_le_card_torsion_pow`,
  `splitSectionH0_le_mul_log_torsionOrder_of_semistable_deg_zero`,
  `natCard_globalSections_eq_torsionOrder_pow_of_mk_zero`,
  `natCard_globalSections_eq_card_torsion_pow_of_mk_zero`,
  `natCard_globalSections_eq_torsionOrder_pow_iff`,
  `globalSections_eq_singleton_zero_iff_forall_mk_ne_zero`.
- `\label{prop:hel-concrete-witnesses-and-sharpness}`:
  `eucArakelovStdLattice_eq_blichfeldtStdLattice`,
  `eucArakelovTwoStdLattice_eq_two_smul_blichfeldtStdLattice`,
  `euclideanBallH0_eucArakelovStdLattice_one`, `euclideanBallH0_eucArakelovStdLattice_dim_one`,
  `euclideanBallH0_eucArakelovTwoStdLattice_one`,
  `not_minkowski_degree_cond_eucArakelovTwoStdLattice_dim_one`,
  `euclideanThetaH0_eucArakelovStdLattice_pos`,
  `abs_euclideanThetaH0_eucArakelovStdLattice_sub_log_le`,
  `euclideanThetaH0_eucArakelovTwoStdLattice_pos`, `euclideanThetaH0_eucArakelovTwoStdLattice_le`,
  `splitSectionH0_negOneRatBundle`, `natCard_semistablePrincipalRatBundle_globalSections`,
  `splitSectionH0_semistablePrincipalRatBundle`,
  `natCard_unstableBalancedRatBundle_globalSections`,
  `unstableBalancedRatBundle_exists_coord_ne_zero_mk_ne_zero`,
  `exists_balanced_rat_bundle_natCard_gt_torsion_bound`, `natCard_trivialBundle_cyclotomic_five`,
  `cyclotomic_five_exists_semistable_degree_zero_vanishing`.
-/

@[expose] public section

open IsDedekindDomain MeasureTheory Module NumberField Set Submodule
open scoped ENNReal nonZeroDivisors Pointwise RealInnerProductSpace Topology

namespace HermitianEuclideanLattice

/-! ### 1. Polar-Dual Euclidean Arakelov Degree and Primal-or-Dual Short Vectors -/

section PolarDualIdentification

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `ZLattice.polarDualLattice L` coincides with `ZLattice.dual L`. -/
theorem polarDualLattice_eq_dual (L : Submodule ℤ E) :
    ZLattice.polarDualLattice L = ZLattice.dual L := by
  ext y
  rw [ZLattice.mem_polarDualLattice_iff, ZLattice.mem_dual]
  refine forall₂_congr fun x _ ↦ ?_
  rw [real_inner_comm]

end PolarDualIdentification

section PolarDualArakelovDegree

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Polar-dual anti-symmetry of Euclidean Arakelov degree**. -/
@[simp]
theorem eucArakelovDegree_polarDualLattice (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] :
    ZLattice.eucArakelovDegree (ZLattice.polarDualLattice L) = -ZLattice.eucArakelovDegree L := by
  rw [ZLattice.eucArakelovDegree_def, ZLattice.polarDualLattice_neg_log_covolume L,
    ZLattice.eucArakelovDegree_def, neg_neg]

/-- **Polar-dual anti-symmetry of Euclidean Arakelov slope**. -/
@[simp]
theorem eucArakelovSlope_polarDualLattice (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] :
    ZLattice.eucArakelovSlope (ZLattice.polarDualLattice L) = -ZLattice.eucArakelovSlope L := by
  rw [ZLattice.eucArakelovSlope_def, eucArakelovDegree_polarDualLattice L, neg_div,
    ← ZLattice.eucArakelovSlope_def]

/-- **Polar-dual inversion of exponential volume norm**. -/
@[simp]
theorem eucArakelovNorm_polarDualLattice (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] :
    ZLattice.eucArakelovNorm (ZLattice.polarDualLattice L) = (ZLattice.eucArakelovNorm L)⁻¹ := by
  rw [ZLattice.eucArakelovNorm_def, eucArakelovDegree_polarDualLattice L, Real.exp_neg,
    ← ZLattice.eucArakelovNorm_def]

/-- **Degree sum cancellation** between a full Euclidean lattice and its polar dual. -/
theorem eucArakelovDegree_add_polarDualLattice (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] :
    ZLattice.eucArakelovDegree L + ZLattice.eucArakelovDegree (ZLattice.polarDualLattice L) =
      0 := by
  rw [eucArakelovDegree_polarDualLattice L, add_neg_cancel]

/-- **Slope sum cancellation** between a full Euclidean lattice and its polar dual. -/
theorem eucArakelovSlope_add_polarDualLattice (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] :
    ZLattice.eucArakelovSlope L + ZLattice.eucArakelovSlope (ZLattice.polarDualLattice L) = 0 := by
  rw [eucArakelovSlope_polarDualLattice L, add_neg_cancel]

/-- **Exponential volume norm reciprocity** between `L` and `polarDualLattice L`. -/
theorem eucArakelovNorm_mul_polarDualLattice (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] :
    ZLattice.eucArakelovNorm L * ZLattice.eucArakelovNorm (ZLattice.polarDualLattice L) = 1 := by
  rw [eucArakelovNorm_polarDualLattice L]
  exact mul_inv_cancel₀ (ZLattice.eucArakelovNorm_ne_zero L)

end PolarDualArakelovDegree

section PolarDualShortVectors

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- `ZLattice.arakelovFirstMin L` agrees with the `0`-th successive minimum on
`ZLattice.polarDualUnitBall E`. -/
theorem arakelovFirstMin_eq_polarDualUnitBall_successiveMin (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] (hE : 0 < Module.finrank ℝ E) :
    ZLattice.arakelovFirstMin L =
      ZLattice.successiveMin L (ZLattice.polarDualUnitBall E) ⟨0, hE⟩ := by
  have hball : ConvexBody.closedBall (0 : E) 1 zero_le_one = ZLattice.polarDualUnitBall E := by
    ext x
    simp [ConvexBody.coe_closedBall]
  rw [ZLattice.arakelovFirstMin_eq_successiveMin L hE, hball]

/-- **Gillet–Soulé transference in `arakelovFirstMin` form** (`0 < finrank ℝ E`). -/
theorem one_le_arakelovFirstMin_mul_last_polarDual (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] (hE : 0 < Module.finrank ℝ E) :
    1 ≤ ZLattice.arakelovFirstMin L *
      ZLattice.successiveMin (ZLattice.polarDualLattice L) (ZLattice.polarDualUnitBall E)
        ⟨Module.finrank ℝ E - 1, Nat.sub_lt hE zero_lt_one⟩ := by
  rw [arakelovFirstMin_eq_polarDualUnitBall_successiveMin L hE]
  exact ZLattice.polarDualLattice_transference L hE

/-- **Rank-one first-minimum reciprocity**: `arakelovFirstMin L * arakelovFirstMin L^∨ = 1`. -/
theorem arakelovFirstMin_mul_polarDual_rank_one (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] (h1 : Module.finrank ℝ E = 1) :
    ZLattice.arakelovFirstMin L * ZLattice.arakelovFirstMin (ZLattice.polarDualLattice L) = 1 := by
  have hpos : 0 < Module.finrank ℝ E := by omega
  let _ : DiscreteTopology (ZLattice.polarDualLattice L) :=
    ZLattice.polarDualLattice_discreteTopology L
  have _ : IsZLattice ℝ (ZLattice.polarDualLattice L) := ZLattice.polarDualLattice_isZLattice L
  rw [arakelovFirstMin_eq_polarDualUnitBall_successiveMin L hpos,
    arakelovFirstMin_eq_polarDualUnitBall_successiveMin (ZLattice.polarDualLattice L) hpos]
  exact ZLattice.polarDualLattice_rank_one_reciprocity L h1

/-- **Rank-one primal-or-dual unit-ball non-vanishing**: when `finrank ℝ E = 1`, either `L` or
`polarDualLattice L` has a nonzero vector in the unit closed ball. -/
theorem rank_one_exists_nonzero_smallBall_or_polarDual (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] (h1 : Module.finrank ℝ E = 1) :
    (∃ x ∈ ZLattice.arakelovSmallBall L 1, x ≠ 0) ∨
      (∃ y ∈ ZLattice.arakelovSmallBall (ZLattice.polarDualLattice L) 1, y ≠ 0) := by
  have hpos : 0 < Module.finrank ℝ E := by omega
  let _ : DiscreteTopology (ZLattice.polarDualLattice L) :=
    ZLattice.polarDualLattice_discreteTopology L
  have _ : IsZLattice ℝ (ZLattice.polarDualLattice L) := ZLattice.polarDualLattice_isZLattice L
  have hrec := arakelovFirstMin_mul_polarDual_rank_one L h1
  have hmin_le : ZLattice.arakelovFirstMin L ≤ 1 ∨
      ZLattice.arakelovFirstMin (ZLattice.polarDualLattice L) ≤ 1 := by
    by_contra! hgt
    nlinarith [hgt.1, hgt.2]
  rcases hmin_le with hL1 | hD1
  · obtain ⟨x, hxL, hx0, hnorm⟩ := ZLattice.blichfeldt_exists_mem_norm_eq_firstMin L hpos
    exact Or.inl ⟨x, ZLattice.arakelovSmallBall_mem_iff.mpr ⟨hxL, hnorm.le.trans hL1⟩, hx0⟩
  · obtain ⟨y, hyD, hy0, hnorm⟩ :=
      ZLattice.blichfeldt_exists_mem_norm_eq_firstMin (ZLattice.polarDualLattice L) hpos
    exact Or.inr ⟨y, ZLattice.arakelovSmallBall_mem_iff.mpr ⟨hyD, hnorm.le.trans hD1⟩, hy0⟩

/-- **Rank-one primal-or-dual unit-ball cardinality bound** (`3 ≤ max ncard`). -/
theorem rank_one_three_le_max_ncard_smallBall_polarDual (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] (h1 : Module.finrank ℝ E = 1) :
    3 ≤ max (ZLattice.arakelovSmallBall L 1).ncard
      (ZLattice.arakelovSmallBall (ZLattice.polarDualLattice L) 1).ncard := by
  let _ : DiscreteTopology (ZLattice.polarDualLattice L) :=
    ZLattice.polarDualLattice_discreteTopology L
  rcases rank_one_exists_nonzero_smallBall_or_polarDual L h1 with hexL | hexD
  · exact (ZLattice.blichfeldt_three_le_ncard_of_exists_nonzero L hexL).trans (le_max_left _ _)
  · exact (ZLattice.blichfeldt_three_le_ncard_of_exists_nonzero
      (ZLattice.polarDualLattice L) hexD).trans (le_max_right _ _)

end PolarDualShortVectors

/-- **Planar unimodular diagonal sharpness**: for every `ε > 0`, some `α ∈ (0, 1)` gives
`eucArakelovDegree L = eucArakelovDegree L^∨ = 0` on `L = polarDualDiagLattice α α⁻¹` while
`arakelovFirstMin L * arakelovFirstMin L^∨ < ε`. -/
theorem planar_unimodular_exists_arakelovFirstMin_mul_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧
      ZLattice.eucArakelovDegree (ZLattice.polarDualDiagLattice α α⁻¹) = 0 ∧
      ZLattice.eucArakelovDegree
        (ZLattice.polarDualLattice (ZLattice.polarDualDiagLattice α α⁻¹)) = 0 ∧
      ZLattice.arakelovFirstMin (ZLattice.polarDualDiagLattice α α⁻¹) *
        ZLattice.arakelovFirstMin
          (ZLattice.polarDualLattice (ZLattice.polarDualDiagLattice α α⁻¹)) < ε := by
  obtain ⟨α, hα0, hα1, hcov, hprod, hlt⟩ := ZLattice.polarDualDiagLattice_exists_sharpness hε
  let L := ZLattice.polarDualDiagLattice α α⁻¹
  let _ : DiscreteTopology L :=
    ZLattice.polarDualDiagLattice_discreteTopology hα0.ne' (inv_ne_zero hα0.ne')
  have _ : IsZLattice ℝ L :=
    ZLattice.polarDualDiagLattice_isZLattice hα0.ne' (inv_ne_zero hα0.ne')
  let _ : DiscreteTopology (ZLattice.polarDualLattice L) :=
    ZLattice.polarDualLattice_discreteTopology L
  have _ : IsZLattice ℝ (ZLattice.polarDualLattice L) := ZLattice.polarDualLattice_isZLattice L
  have hdegL : ZLattice.eucArakelovDegree L = 0 :=
    (ZLattice.eucArakelovDegree_eq_zero_iff L).mpr hcov
  have hdegD : ZLattice.eucArakelovDegree (ZLattice.polarDualLattice L) = 0 := by
    rw [eucArakelovDegree_polarDualLattice L, hdegL, neg_zero]
  have hdim : 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) := by simp
  refine ⟨α, hα0, hα1, hdegL, hdegD, ?_⟩
  rw [arakelovFirstMin_eq_polarDualUnitBall_successiveMin L hdim,
    arakelovFirstMin_eq_polarDualUnitBall_successiveMin (ZLattice.polarDualLattice L) hdim]
  linarith

/-! ### 2. Blichfeldt–Minkowski Small-Section Bounds via Euclidean Arakelov Degree -/

section BlichfeldtMinkowskiArakelov

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Open and closed Euclidean balls of radius `R > 0` have equal real Haar volume. -/
theorem measureReal_ball_eq_closedBall {R : ℝ} (hR : 0 < R) :
    volume.real (Metric.ball (0 : E) R) = volume.real (Metric.closedBall (0 : E) R) := by
  have hmeas : volume (Metric.ball (0 : E) R) = volume (Metric.closedBall (0 : E) R) :=
    (Measure.addHaar_ball_of_pos volume (0 : E) hR).trans
      (Measure.addHaar_closedBall volume (0 : E) hR.le).symm
  rw [measureReal_def, measureReal_def, hmeas]

/-- **Blichfeldt multiplicity lower bound at radius `R > 0` in Euclidean Arakelov degree form**. -/
theorem blichfeldt_ncard_smallBall_ge_of_eucArakelovDegree (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] {R : ℝ} (hR : 0 < R) :
    volume.real (Metric.ball (0 : E) R) / (2 : ℝ) ^ Module.finrank ℝ E *
        Real.exp (ZLattice.eucArakelovDegree L) ≤
      ((ZLattice.arakelovSmallBall L R).ncard : ℝ) := by
  have hbl := ZLattice.blichfeldt_measureReal_div_two_pow_covolume_le_ncard L volume hR.le
  rw [← measureReal_ball_eq_closedBall hR, ZLattice.eucArakelovCovolume_eq_exp_neg_degree L] at hbl
  have hexp :
      volume.real (Metric.ball (0 : E) R) /
          ((2 : ℝ) ^ Module.finrank ℝ E * Real.exp (-ZLattice.eucArakelovDegree L)) =
        volume.real (Metric.ball (0 : E) R) / (2 : ℝ) ^ Module.finrank ℝ E *
          Real.exp (ZLattice.eucArakelovDegree L) := by
    rw [Real.exp_neg, div_mul_eq_div_div, div_inv_eq_mul]
  rwa [hexp] at hbl

/-- **Blichfeldt unit-ball lower bound in terms of `ZLattice.eucArakelovDegree`**. -/
theorem blichfeldt_ncard_smallBall_one_ge_of_eucArakelovDegree (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] :
    volume.real (Metric.ball (0 : E) 1) / (2 : ℝ) ^ Module.finrank ℝ E *
        Real.exp (ZLattice.eucArakelovDegree L) ≤
      ((ZLattice.arakelovSmallBall L 1).ncard : ℝ) :=
  blichfeldt_ncard_smallBall_ge_of_eucArakelovDegree L zero_lt_one

/-- **Davenport–Henk–Minkowski small-ball upper bound at radius `R > 0` via Arakelov degree**. -/
theorem blichfeldtCovolume_ncard_smallBall_le_of_eucArakelovDegree (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] (hE : 0 < Module.finrank ℝ E) {R : ℝ} (hR : 0 < R) :
    ((ZLattice.arakelovSmallBall L R).ncard : ℝ) ≤
      (2 * (1 + (Module.finrank ℝ E : ℝ) ^ 2)) ^ Module.finrank ℝ E *
        max ((max 1 (R / ZLattice.arakelovFirstMin L)) ^ (Module.finrank ℝ E - 1))
          ((Module.finrank ℝ E).factorial * volume.real (Metric.ball (0 : E) R) /
            (2 : ℝ) ^ Module.finrank ℝ E * Real.exp (ZLattice.eucArakelovDegree L)) := by
  have hcov := ZLattice.blichfeldtCovolume_ncard_le L volume hE hR
  have hballR : volume.real (Metric.closedBall (0 : E) 1) * R ^ Module.finrank ℝ E =
      volume.real (Metric.ball (0 : E) R) := by
    rw [mul_comm, ← Measure.addHaar_real_closedBall' volume (0 : E) hR.le]
    exact (measureReal_ball_eq_closedBall hR).symm
  have hrhs :
      (Module.finrank ℝ E).factorial * volume.real (Metric.closedBall (0 : E) 1) *
          R ^ Module.finrank ℝ E / ((2 : ℝ) ^ Module.finrank ℝ E * ZLattice.covolume L volume) =
        (Module.finrank ℝ E).factorial * volume.real (Metric.ball (0 : E) R) /
          (2 : ℝ) ^ Module.finrank ℝ E * Real.exp (ZLattice.eucArakelovDegree L) := by
    rw [mul_assoc ((Module.finrank ℝ E).factorial : ℝ), hballR,
      ZLattice.eucArakelovCovolume_eq_exp_neg_degree L, Real.exp_neg, div_mul_eq_div_div,
      div_inv_eq_mul]
  rwa [hrhs] at hcov

/-- **Davenport–Henk–Minkowski unit-ball upper bound via `ZLattice.eucArakelovDegree`**. -/
theorem blichfeldtCovolume_ncard_smallBall_one_le_of_eucArakelovDegree (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] (hE : 0 < Module.finrank ℝ E) :
    ((ZLattice.arakelovSmallBall L 1).ncard : ℝ) ≤
      (2 * (1 + (Module.finrank ℝ E : ℝ) ^ 2)) ^ Module.finrank ℝ E *
        max ((max 1 (1 / ZLattice.arakelovFirstMin L)) ^ (Module.finrank ℝ E - 1))
          ((Module.finrank ℝ E).factorial * volume.real (Metric.ball (0 : E) 1) /
            (2 : ℝ) ^ Module.finrank ℝ E * Real.exp (ZLattice.eucArakelovDegree L)) :=
  blichfeldtCovolume_ncard_smallBall_le_of_eucArakelovDegree L hE zero_lt_one

/-- **Minkowski non-vanishing criterion via `ZLattice.eucArakelovDegree`**. -/
theorem minkowski_exists_nonzero_smallBall_one_of_eucArakelovDegree (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] (hE : 0 < Module.finrank ℝ E)
    (hdeg : (2 : ℝ) ^ Module.finrank ℝ E ≤
      volume.real (Metric.ball (0 : E) 1) * Real.exp (ZLattice.eucArakelovDegree L)) :
    ∃ v ∈ ZLattice.arakelovSmallBall L 1, v ≠ 0 := by
  have hmul := mul_le_mul_of_nonneg_right hdeg (ZLattice.covolume_pos L volume).le
  rw [← ZLattice.eucArakelovNorm_def, mul_assoc, ZLattice.eucArakelovNorm_mul_covolume L,
    mul_one, measureReal_ball_eq_closedBall zero_lt_one] at hmul
  obtain ⟨v, hv, hv0, _⟩ :=
    ZLattice.blichfeldtMinkowski_exists_nonzero_of_le L volume hE zero_le_one hmul
  exact ⟨v, hv, hv0⟩

/-- **Minkowski cardinality criterion via `ZLattice.eucArakelovDegree`** (`3 ≤ ncard`). -/
theorem minkowski_three_le_ncard_smallBall_one_of_eucArakelovDegree (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] (hE : 0 < Module.finrank ℝ E)
    (hdeg : (2 : ℝ) ^ Module.finrank ℝ E ≤
      volume.real (Metric.ball (0 : E) 1) * Real.exp (ZLattice.eucArakelovDegree L)) :
    3 ≤ (ZLattice.arakelovSmallBall L 1).ncard :=
  ZLattice.blichfeldt_three_le_ncard_of_exists_nonzero L
    (minkowski_exists_nonzero_smallBall_one_of_eucArakelovDegree L hE hdeg)

end BlichfeldtMinkowskiArakelov

/-! ### 3. Euclidean Discrete Small-Ball $h^0$ vs. Gaussian Theta $h^0$ Comparison -/

section EuclideanH0Defs

variable {E : Type*} [NormedAddCommGroup E]

/-- **Discrete Euclidean small-ball $h^0$ invariant** `log ((arakelovSmallBall L R).ncard : ℝ)`. -/
noncomputable def euclideanBallH0 (L : Submodule ℤ E) (R : ℝ) : ℝ :=
  Real.log ((ZLattice.arakelovSmallBall L R).ncard : ℝ)

/-- Definitional unfolding of `euclideanBallH0`. -/
theorem euclideanBallH0_def (L : Submodule ℤ E) (R : ℝ) :
    euclideanBallH0 L R = Real.log ((ZLattice.arakelovSmallBall L R).ncard : ℝ) := rfl

/-- **Continuous Euclidean Gaussian theta $h^0$ invariant** `log (∑' x : L, exp (-π ‖x‖^2))`. -/
noncomputable def euclideanThetaH0 (L : Submodule ℤ E) : ℝ :=
  Real.log (∑' x : L, Real.exp (-Real.pi * ‖(x : E)‖ ^ 2))

/-- Definitional unfolding of `euclideanThetaH0`. -/
theorem euclideanThetaH0_def (L : Submodule ℤ E) :
    euclideanThetaH0 L = Real.log (∑' x : L, Real.exp (-Real.pi * ‖(x : E)‖ ^ 2)) := rfl

/-- At radius `0`, `euclideanBallH0 L 0 = 0`. -/
@[simp]
theorem euclideanBallH0_zero (L : Submodule ℤ E) : euclideanBallH0 L 0 = 0 := by
  rw [euclideanBallH0_def, ZLattice.arakelovSmallBall_zero, Set.ncard_singleton, Nat.cast_one,
    Real.log_one]

/-- For the zero submodule `⊥`, `euclideanThetaH0 ⊥ = 0`. -/
@[simp]
theorem euclideanThetaH0_bot : euclideanThetaH0 (⊥ : Submodule ℤ E) = 0 := by
  rw [euclideanThetaH0_def]
  have htsum : (∑' x : (⊥ : Submodule ℤ E), Real.exp (-Real.pi * ‖(x : E)‖ ^ 2)) = 1 := by
    rw [tsum_eq_single (0 : (⊥ : Submodule ℤ E))]
    · simp
    · exact fun x hx ↦ absurd (Subsingleton.elim x 0) hx
  rw [htsum, Real.log_one]
end EuclideanH0Defs

/-- **Discrete global-section $h^0$ invariant** of a split Hermitian vector bundle. -/
noncomputable def splitSectionH0 {K : Type*} [Field K] [NumberField K] {r : ℕ}
    (E : NumberField.HermitianSplitSheaf K r) : ℝ :=
  Real.log (Nat.card E.globalSections : ℝ)

/-- Definitional unfolding of `splitSectionH0`. -/
theorem splitSectionH0_def {K : Type*} [Field K] [NumberField K] {r : ℕ}
    (E : NumberField.HermitianSplitSheaf K r) :
    splitSectionH0 E = Real.log (Nat.card E.globalSections : ℝ) := rfl

section EuclideanH0Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Homothety scale invariance of `euclideanBallH0` for `c ≠ 0` in `ℝ`. -/
theorem euclideanBallH0_smul {c : ℝ} (hc : c ≠ 0) (L : Submodule ℤ E) (R : ℝ) :
    euclideanBallH0 (c • L) (|c| * R) = euclideanBallH0 L R := by
  rw [euclideanBallH0_def, euclideanBallH0_def, ZLattice.arakelovSmallBall_ncard_smul hc L R]

/-- **Radius-`R` Gaussian rescaling identity** on `R⁻¹ • L` (`0 < R`). -/
theorem euclideanThetaH0_inv_smul (L : Submodule ℤ E) {R : ℝ} (hR : 0 < R) :
    euclideanThetaH0 (R⁻¹ • L) =
      Real.log (∑' x : L, Real.exp (-Real.pi * (‖(x : E)‖ / R) ^ 2)) := by
  have hR0 : R ≠ 0 := hR.ne'
  let e : L ≃ (R⁻¹ • L : Submodule ℤ E) :=
    { toFun := fun x ↦ ⟨R⁻¹ • (x : E), Submodule.smul_mem_pointwise_smul (x : E) R⁻¹ L x.2⟩
      invFun := fun y ↦ ⟨R • (y : E), by
        obtain ⟨z, hzL, hz_eq⟩ := (Submodule.mem_smul_pointwise_iff_exists (y : E) R⁻¹ L).mp y.2
        have hzy : R • (y : E) = z := by rw [← hz_eq, smul_inv_smul₀ hR0]
        rwa [hzy]⟩
      left_inv := fun x ↦ Subtype.ext (smul_inv_smul₀ hR0 (x : E))
      right_inv := fun y ↦ Subtype.ext (inv_smul_smul₀ hR0 (y : E)) }
  rw [euclideanThetaH0_def, ← e.tsum_eq]
  congr 1
  refine tsum_congr fun x ↦ ?_
  have hnorm : ‖(e x : E)‖ = ‖(x : E)‖ / R := by
    change ‖R⁻¹ • (x : E)‖ = ‖(x : E)‖ / R
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le), div_eq_inv_mul]
  rw [hnorm]

variable [FiniteDimensional ℝ E]

/-- Nonnegativity `0 ≤ euclideanBallH0 L R` whenever `0 ≤ R` and `L` is discrete. -/
theorem euclideanBallH0_nonneg (L : Submodule ℤ E) [DiscreteTopology L] {R : ℝ} (hR : 0 ≤ R) :
    0 ≤ euclideanBallH0 L R := by
  have h1 : 1 ≤ (ZLattice.arakelovSmallBall L R).ncard :=
    (Set.ncard_pos (ZLattice.finite_arakelovSmallBall L R)).mpr
      ⟨0, ZLattice.arakelovSmallBall_zero_mem L hR⟩
  rw [euclideanBallH0_def]
  exact Real.log_nonneg (by exact_mod_cast h1)

/-- Monotonicity of `euclideanBallH0 L R` in `R` for `0 ≤ R₁ ≤ R₂`. -/
theorem euclideanBallH0_mono (L : Submodule ℤ E) [DiscreteTopology L] {R₁ R₂ : ℝ}
    (hR₁ : 0 ≤ R₁) (hR : R₁ ≤ R₂) :
    euclideanBallH0 L R₁ ≤ euclideanBallH0 L R₂ := by
  have hpos : (0 : ℝ) < ((ZLattice.arakelovSmallBall L R₁).ncard : ℝ) := by
    exact_mod_cast (Set.ncard_pos (ZLattice.finite_arakelovSmallBall L R₁)).mpr
      ⟨0, ZLattice.arakelovSmallBall_zero_mem L hR₁⟩
  have hle := Set.ncard_le_ncard (ZLattice.arakelovSmallBall_mono L hR)
    (ZLattice.finite_arakelovSmallBall L R₂)
  rw [euclideanBallH0_def, euclideanBallH0_def]
  exact Real.log_le_log hpos (by exact_mod_cast hle)

/-- **Sub-minimum vanishing equivalence**: for `0 ≤ R`, `euclideanBallH0 L R = 0 ↔ R < λ₁(L)`. -/
theorem euclideanBallH0_eq_zero_iff (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (hE : 0 < Module.finrank ℝ E) {R : ℝ} (hR : 0 ≤ R) :
    euclideanBallH0 L R = 0 ↔ R < ZLattice.arakelovFirstMin L := by
  have h1 : 1 ≤ (ZLattice.arakelovSmallBall L R).ncard :=
    (Set.ncard_pos (ZLattice.finite_arakelovSmallBall L R)).mpr
      ⟨0, ZLattice.arakelovSmallBall_zero_mem L hR⟩
  have h1R : (1 : ℝ) ≤ ((ZLattice.arakelovSmallBall L R).ncard : ℝ) := by exact_mod_cast h1
  rw [euclideanBallH0_def, Real.log_eq_zero]
  have hlog_iff :
      (((ZLattice.arakelovSmallBall L R).ncard : ℝ) = 0 ∨
          ((ZLattice.arakelovSmallBall L R).ncard : ℝ) = 1 ∨
          ((ZLattice.arakelovSmallBall L R).ncard : ℝ) = -1) ↔
        (ZLattice.arakelovSmallBall L R).ncard = 1 := by
    refine ⟨?_, fun hone ↦ Or.inr (Or.inl (by exact_mod_cast hone))⟩
    rintro (h0 | hone | hneg)
    · linarith
    · exact_mod_cast hone
    · linarith
  rw [hlog_iff]
  exact ZLattice.arakelovSmallBall_ncard_eq_one_iff L hE hR

/-- Above the first minimum (`arakelovFirstMin L ≤ R`), `log 3 ≤ euclideanBallH0 L R`. -/
theorem log_three_le_euclideanBallH0_of_firstMin_le (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] (hE : 0 < Module.finrank ℝ E) {R : ℝ} (hR : ZLattice.arakelovFirstMin L ≤ R) :
    Real.log 3 ≤ euclideanBallH0 L R := by
  obtain ⟨x, hxL, hx0, hnorm⟩ := ZLattice.blichfeldt_exists_mem_norm_eq_firstMin L hE
  have h3 := ZLattice.blichfeldt_three_le_ncard_of_exists_nonzero L
    ⟨x, ZLattice.arakelovSmallBall_mem_iff.mpr ⟨hxL, hnorm.le.trans hR⟩, hx0⟩
  rw [euclideanBallH0_def]
  exact Real.log_le_log (by norm_num) (by exact_mod_cast h3)

/-- Nonnegativity `0 ≤ euclideanThetaH0 L` for any discrete `ℤ`-submodule `L ⊆ E`. -/
theorem euclideanThetaH0_nonneg (L : Submodule ℤ E) [DiscreteTopology L] :
    0 ≤ euclideanThetaH0 L := by
  rw [euclideanThetaH0_def]
  simpa only [Submodule.norm_coe] using
    Real.log_nonneg (ZLattice.gsShell_one_le_tsum_exp_neg_pi_norm_sq L)

/-- **Lower Gillet–Soulé comparison**: `euclideanBallH0 L 1 - π ≤ euclideanThetaH0 L`. -/
theorem euclideanBallH0_one_sub_pi_le_euclideanThetaH0 (L : Submodule ℤ E) [DiscreteTopology L] :
    euclideanBallH0 L 1 - Real.pi ≤ euclideanThetaH0 L := by
  have hN_pos : (0 : ℝ) < ((ZLattice.arakelovSmallBall L 1).ncard : ℝ) := by
    exact_mod_cast (Set.ncard_pos (ZLattice.finite_arakelovSmallBall L 1)).mpr
      ⟨0, ZLattice.arakelovSmallBall_zero_mem L zero_le_one⟩
  have hlo := ZLattice.gsShell_exp_neg_pi_mul_ncard_closedBall_le_tsum L
  rw [← ZLattice.arakelovSmallBall_def] at hlo
  have hlog := Real.log_le_log (mul_pos (Real.exp_pos _) hN_pos) hlo
  rw [Real.log_mul (Real.exp_pos _).ne' hN_pos.ne', Real.log_exp] at hlog
  rw [euclideanBallH0_def, euclideanThetaH0_def]
  simpa only [Submodule.norm_coe] using (by linarith :
    Real.log ((ZLattice.arakelovSmallBall L 1).ncard : ℝ) - Real.pi ≤
      Real.log (∑' x : L, Real.exp (-Real.pi * ‖x‖ ^ 2)))

/-- **Upper Gillet–Soulé comparison**: `euclideanThetaH0 L ≤ euclideanBallH0 L 1 + c_n`. -/
theorem euclideanThetaH0_le_euclideanBallH0_one_add_gsShellLogOffset (L : Submodule ℤ E)
    [DiscreteTopology L] :
    euclideanThetaH0 L ≤
      euclideanBallH0 L 1 + ZLattice.gsShellLogOffset (Module.finrank ℝ E) := by
  have hN_pos : (0 : ℝ) < ((ZLattice.arakelovSmallBall L 1).ncard : ℝ) := by
    exact_mod_cast (Set.ncard_pos (ZLattice.finite_arakelovSmallBall L 1)).mpr
      ⟨0, ZLattice.arakelovSmallBall_zero_mem L zero_le_one⟩
  have htsum_pos : 0 < ∑' x : L, Real.exp (-Real.pi * ‖x‖ ^ 2) :=
    lt_of_lt_of_le zero_lt_one (ZLattice.gsShell_one_le_tsum_exp_neg_pi_norm_sq L)
  have hhi := ZLattice.gsShell_tsum_exp_neg_pi_norm_sq_le_mul_ncard_closedBall L
  rw [← ZLattice.arakelovSmallBall_def] at hhi
  have hlog := Real.log_le_log htsum_pos hhi
  have hoff : Real.log (ZLattice.gsShellConst (Module.finrank ℝ E)) =
      ZLattice.gsShellLogOffset (Module.finrank ℝ E) := by
    rw [← ZLattice.gsShellLogOffset_exp (Module.finrank ℝ E), Real.log_exp]
  rw [Real.log_mul (ZLattice.gsShellConst_pos _).ne' hN_pos.ne', hoff] at hlog
  rw [euclideanThetaH0_def, euclideanBallH0_def]
  simpa only [Submodule.norm_coe] using (by linarith :
    Real.log (∑' x : L, Real.exp (-Real.pi * ‖x‖ ^ 2)) ≤
      Real.log ((ZLattice.arakelovSmallBall L 1).ncard : ℝ) +
        ZLattice.gsShellLogOffset (Module.finrank ℝ E))

/-- **Gillet–Soulé two-sided Euclidean comparison** (Gillet–Soulé 1991, Lemma 2 & Theorem 1). -/
theorem abs_euclideanThetaH0_sub_euclideanBallH0_one_le (L : Submodule ℤ E) [DiscreteTopology L] :
    |euclideanThetaH0 L - euclideanBallH0 L 1| ≤
      max Real.pi (ZLattice.gsShellLogOffset (Module.finrank ℝ E)) := by
  have h := ZLattice.gsShell_abs_log_tsum_sub_log_ncard_closedBall_le L
  rw [← ZLattice.arakelovSmallBall_def, ← euclideanBallH0_def] at h
  simpa only [euclideanThetaH0_def, Submodule.norm_coe] using h

/-- **Radius-`R` Gillet–Soulé comparison via homothety** (`0 < R`). -/
theorem abs_euclideanThetaH0_inv_smul_sub_euclideanBallH0_le (L : Submodule ℤ E)
    [DiscreteTopology L] {R : ℝ} (hR : 0 < R) :
    |euclideanThetaH0 (R⁻¹ • L) - euclideanBallH0 L R| ≤
      max Real.pi (ZLattice.gsShellLogOffset (Module.finrank ℝ E)) := by
  rw [euclideanThetaH0_inv_smul L hR, euclideanBallH0_def, ZLattice.arakelovSmallBall_def]
  simpa only [Submodule.norm_coe] using
    ZLattice.gsShell_abs_log_tsum_div_sq_sub_log_ncard_closedBall_le L R hR

end EuclideanH0Normed

section EuclideanH0ArakelovLowerBound

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Blichfeldt–Arakelov logarithmic lower bound on `euclideanBallH0 L 1`**. -/
theorem blichfeldt_eucArakelovDegree_le_euclideanBallH0_one (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] :
    ZLattice.eucArakelovDegree L + Real.log (volume.real (Metric.ball (0 : E) 1)) -
        (Module.finrank ℝ E : ℝ) * Real.log 2 ≤
      euclideanBallH0 L 1 := by
  have hV_pos : 0 < volume.real (Metric.ball (0 : E) 1) := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos
      (Metric.isOpen_ball.measure_pos volume ⟨0, Metric.mem_ball_self zero_lt_one⟩).ne'
      Metric.isBounded_ball.measure_lt_top.ne
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ Module.finrank ℝ E := by positivity
  have hlhs_pos : 0 < volume.real (Metric.ball (0 : E) 1) / (2 : ℝ) ^ Module.finrank ℝ E *
      Real.exp (ZLattice.eucArakelovDegree L) :=
    mul_pos (div_pos hV_pos hpow_pos) (Real.exp_pos _)
  have hlog := Real.log_le_log hlhs_pos (blichfeldt_ncard_smallBall_one_ge_of_eucArakelovDegree L)
  rw [Real.log_mul (div_pos hV_pos hpow_pos).ne' (Real.exp_pos _).ne',
    Real.log_div hV_pos.ne' hpow_pos.ne', Real.log_pow, Real.log_exp] at hlog
  rw [euclideanBallH0_def]
  linarith

/-- **Blichfeldt–Gillet–Soulé lower bound on `euclideanThetaH0 L`** via `eucArakelovDegree`. -/
theorem blichfeldt_eucArakelovDegree_le_euclideanThetaH0 (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] :
    ZLattice.eucArakelovDegree L + Real.log (volume.real (Metric.ball (0 : E) 1)) -
        (Module.finrank ℝ E : ℝ) * Real.log 2 - Real.pi ≤
      euclideanThetaH0 L :=
  le_trans (sub_le_sub_right (blichfeldt_eucArakelovDegree_le_euclideanBallH0_one L) Real.pi)
    (euclideanBallH0_one_sub_pi_le_euclideanThetaH0 L)

end EuclideanH0ArakelovLowerBound

/-! ### 4. Split Hermitian Vector Bundles: Serre Vanishing & Degree-Zero Rigidity -/

section SplitBundleRigidity

variable {K : Type*} [Field K] [NumberField K]

/-- Additivity of `splitSectionH0` across `HermitianSplitSheaf.directSum`. -/
@[simp]
theorem splitSectionH0_directSum {r s : ℕ} (E : NumberField.HermitianSplitSheaf K r)
    (F : NumberField.HermitianSplitSheaf K s) :
    splitSectionH0 (E.directSum F) = splitSectionH0 E + splitSectionH0 F := by
  have hE : (0 : ℝ) < (Nat.card E.globalSections : ℝ) := by
    exact_mod_cast E.one_le_natCard_globalSections
  have hF : (0 : ℝ) < (Nat.card F.globalSections : ℝ) := by
    exact_mod_cast F.one_le_natCard_globalSections
  rw [splitSectionH0_def, splitSectionH0_def, splitSectionH0_def,
    E.natCard_globalSections_directSum F, Nat.cast_mul, Real.log_mul hE.ne' hF.ne']

/-- Nonnegativity `0 ≤ splitSectionH0 E` for every split Hermitian bundle `E`. -/
theorem splitSectionH0_nonneg {r : ℕ} (E : NumberField.HermitianSplitSheaf K r) :
    0 ≤ splitSectionH0 E := by
  rw [splitSectionH0_def]
  exact Real.log_nonneg (by exact_mod_cast E.one_le_natCard_globalSections)

/-- Vanishing equivalence `splitSectionH0 E = 0 ↔ E.globalSections = {0}`. -/
theorem splitSectionH0_eq_zero_iff {r : ℕ} (E : NumberField.HermitianSplitSheaf K r) :
    splitSectionH0 E = 0 ↔ E.globalSections = {0} := by
  have h1_card : (1 : ℝ) ≤ (Nat.card E.globalSections : ℝ) := by
    exact_mod_cast E.one_le_natCard_globalSections
  rw [splitSectionH0_def, Real.log_eq_zero]
  constructor
  · rintro (h0 | h1 | hneg)
    · linarith
    · have hprod_nat : (∏ i : Fin r, Nat.card (E.lineSummands i).globalSections) = 1 := by
        rw [← E.natCard_globalSections]
        exact_mod_cast h1
      have hall1 : ∀ i : Fin r, Nat.card (E.lineSummands i).globalSections = 1 := fun i ↦ by
        classical
        have hp := hprod_nat
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)] at hp
        exact Nat.eq_one_of_mul_eq_one_right hp
      ext s
      rw [Set.mem_singleton_iff]
      refine ⟨fun hs ↦ funext fun i ↦ ?_, fun hs ↦ hs ▸ E.zero_mem_globalSections⟩
      have hvan := (ArakelovDivisor.smallSectionVanishing_iff_natCard_eq_one _).mpr (hall1 i)
      exact (ArakelovDivisor.smallSectionVanishing_iff_forall_eq_zero _).mp hvan (s i) (hs i)
    · linarith
  · intro hzero
    rw [hzero]
    exact Or.inr (Or.inl (by simp))

/-- Summand-wise Serre canonical-dual vanishing above `2 * arakelovGenus K`. -/
theorem canonicalDualBundle_globalSections_of_forall_two_mul_genus_lt {r : ℕ}
    {E : NumberField.HermitianSplitSheaf K r}
    (h : ∀ i : Fin r, 2 * NumberField.arakelovGenus K < (E.lineSummands i).degree) :
    E.canonicalDualBundle.globalSections = {0} := by
  ext s
  rw [Set.mem_singleton_iff]
  refine ⟨fun hs ↦ funext fun i ↦ ?_, fun hs ↦ hs ▸ E.canonicalDualBundle.zero_mem_globalSections⟩
  have hsi : s i ∈ (ArakelovDivisor.canonicalDivisor K - E.lineSummands i).globalSections := hs i
  rwa [ArakelovDivisor.vanishing_canonicalDivisor_sub_globalSections_of_two_mul_arakelovGenus_lt
    (h i), Set.mem_singleton_iff] at hsi

/-- **Serre canonical-dual vanishing for split semistable bundles** (set form). -/
theorem canonicalDualBundle_globalSections_of_two_mul_genus_lt {r : ℕ}
    {E : NumberField.HermitianSplitSheaf K r} (hss : E.IsSplitSemistable)
    (hμ : 2 * NumberField.arakelovGenus K < E.arakelovSlope) :
    E.canonicalDualBundle.globalSections = {0} := by
  apply canonicalDualBundle_globalSections_of_forall_two_mul_genus_lt
  intro i
  rw [(NumberField.HermitianSplitSheaf.isSplitSemistable_iff_degree_eq_arakelovSlope E).mp hss i]
  exact hμ

/-- **Serre canonical-dual vanishing for split semistable bundles** (cardinality form). -/
theorem natCard_canonicalDualBundle_of_two_mul_genus_lt {r : ℕ}
    {E : NumberField.HermitianSplitSheaf K r} (hss : E.IsSplitSemistable)
    (hμ : 2 * NumberField.arakelovGenus K < E.arakelovSlope) :
    Nat.card E.canonicalDualBundle.globalSections = 1 := by
  rw [canonicalDualBundle_globalSections_of_two_mul_genus_lt hss hμ]
  simp

/-- **Serre canonical-dual vanishing for split semistable bundles** (`splitSectionH0` form). -/
theorem splitSectionH0_canonicalDualBundle_of_two_mul_genus_lt {r : ℕ}
    {E : NumberField.HermitianSplitSheaf K r} (hss : E.IsSplitSemistable)
    (hμ : 2 * NumberField.arakelovGenus K < E.arakelovSlope) :
    splitSectionH0 E.canonicalDualBundle = 0 :=
  (splitSectionH0_eq_zero_iff E.canonicalDualBundle).mpr
    (canonicalDualBundle_globalSections_of_two_mul_genus_lt hss hμ)

/-- In positive rank `[NeZero r]`, `E.arakelovDegree = 0` forces `E.arakelovSlope = 0`. -/
theorem arakelovSlope_eq_zero_of_arakelovDegree_eq_zero {r : ℕ} [NeZero r]
    {E : NumberField.HermitianSplitSheaf K r} (hdeg : E.arakelovDegree = 0) :
    E.arakelovSlope = 0 := by
  have hr : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne r)
  exact (mul_eq_zero.mp (E.mul_arakelovSlope.trans hdeg)).resolve_left hr

/-- **Degree-zero split-semistable summand rigidity**: every summand has degree `0`. -/
theorem degree_lineSummands_eq_zero_of_semistable_deg_zero {r : ℕ} [NeZero r]
    {E : NumberField.HermitianSplitSheaf K r} (hss : E.IsSplitSemistable)
    (hdeg : E.arakelovDegree = 0) (i : Fin r) :
    (E.lineSummands i).degree = 0 := by
  rw [(NumberField.HermitianSplitSheaf.isSplitSemistable_iff_degree_eq_arakelovSlope E).mp hss i]
  exact arakelovSlope_eq_zero_of_arakelovDegree_eq_zero hdeg

/-- **Coordinate principality rigidity at degree zero**: any `s ∈ E.globalSections` with `s i ≠ 0`
forces `ArakelovClassGroup.mk (E.lineSummands i) = 0`. -/
theorem mk_lineSummands_eq_zero_of_mem_globalSections {r : ℕ} [NeZero r]
    {E : NumberField.HermitianSplitSheaf K r} (hss : E.IsSplitSemistable)
    (hdeg : E.arakelovDegree = 0) {s : Fin r → K} (hs : s ∈ E.globalSections) {i : Fin r}
    (hsi : s i ≠ 0) :
    ArakelovClassGroup.mk (E.lineSummands i) = 0 :=
  ArakelovDivisor.degreeZero_mk_eq_zero_of_mem_globalSections
    (degree_lineSummands_eq_zero_of_semistable_deg_zero hss hdeg i) (hs i) hsi

/-- **Coordinate archimedean norm saturation at degree zero** (`archNormAt w (s i) = 1`). -/
theorem archNormAt_eq_one_of_mem_globalSections_of_semistable_deg_zero {r : ℕ} [NeZero r]
    {E : NumberField.HermitianSplitSheaf K r} (hss : E.IsSplitSemistable)
    (hdeg : E.arakelovDegree = 0) {s : Fin r → K} (hs : s ∈ E.globalSections) {i : Fin r}
    (hsi : s i ≠ 0) (w : InfinitePlace K) :
    (E.lineSummands i).archNormAt w (s i) = 1 :=
  ArakelovDivisor.degreeZero_archNormAt_eq_one
    (degree_lineSummands_eq_zero_of_semistable_deg_zero hss hdeg i) (hs i) hsi w

/-- **Degree-zero split-semistable torsion-unit upper bound** (`torsionOrder` form). -/
theorem natCard_globalSections_le_torsionOrder_pow {r : ℕ} [NeZero r]
    {E : NumberField.HermitianSplitSheaf K r} (hss : E.IsSplitSemistable)
    (hdeg : E.arakelovDegree = 0) :
    Nat.card E.globalSections ≤ (NumberField.Units.torsionOrder K + 1) ^ r := by
  rw [E.natCard_globalSections]
  calc ∏ i : Fin r, Nat.card (E.lineSummands i).globalSections
      ≤ ∏ _i : Fin r, (NumberField.Units.torsionOrder K + 1) := by
        refine Finset.prod_le_prod fun i _ ↦ ?_
        rw [← ArakelovDivisor.degreeZero_zero_natCard_globalSections_eq_torsionOrder_add_one]
        exact ArakelovDivisor.degreeZero_natCard_globalSections_le
          (degree_lineSummands_eq_zero_of_semistable_deg_zero hss hdeg i)
    _ = (NumberField.Units.torsionOrder K + 1) ^ r := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- **Degree-zero split-semistable torsion-unit upper bound** (`Fintype.card` form). -/
theorem natCard_globalSections_le_card_torsion_pow {r : ℕ} [NeZero r]
    {E : NumberField.HermitianSplitSheaf K r} (hss : E.IsSplitSemistable)
    (hdeg : E.arakelovDegree = 0) [Fintype (NumberField.Units.torsion K)] :
    Nat.card E.globalSections ≤ (Fintype.card (NumberField.Units.torsion K) + 1) ^ r := by
  have htor : NumberField.Units.torsionOrder K = Fintype.card (NumberField.Units.torsion K) :=
    Nat.card_eq_fintype_card
  rw [← htor]
  exact natCard_globalSections_le_torsionOrder_pow hss hdeg

/-- Logarithmic degree-zero split-semistable bound on `splitSectionH0 E`. -/
theorem splitSectionH0_le_mul_log_torsionOrder_of_semistable_deg_zero {r : ℕ} [NeZero r]
    {E : NumberField.HermitianSplitSheaf K r} (hss : E.IsSplitSemistable)
    (hdeg : E.arakelovDegree = 0) :
    splitSectionH0 E ≤ (r : ℝ) * Real.log ((NumberField.Units.torsionOrder K : ℝ) + 1) := by
  have hpos : (0 : ℝ) < (Nat.card E.globalSections : ℝ) := by
    exact_mod_cast E.one_le_natCard_globalSections
  have hle : (Nat.card E.globalSections : ℝ) ≤
      (((NumberField.Units.torsionOrder K : ℝ) + 1) ^ r) := by
    exact_mod_cast natCard_globalSections_le_torsionOrder_pow hss hdeg
  rw [splitSectionH0_def, ← Real.log_pow]
  exact Real.log_le_log hpos hle

/-- **Principal summand saturation** (`torsionOrder` form). -/
theorem natCard_globalSections_eq_torsionOrder_pow_of_mk_zero {r : ℕ}
    {E : NumberField.HermitianSplitSheaf K r}
    (hprin : ∀ i : Fin r, ArakelovClassGroup.mk (E.lineSummands i) = 0) :
    Nat.card E.globalSections = (NumberField.Units.torsionOrder K + 1) ^ r := by
  rw [E.natCard_globalSections]
  have hcongr : (∏ i : Fin r, Nat.card (E.lineSummands i).globalSections) =
      ∏ _i : Fin r, (NumberField.Units.torsionOrder K + 1) := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [ArakelovDivisor.degreeZero_natCard_globalSections_of_mk_eq_zero (hprin i)]
    exact ArakelovDivisor.degreeZero_zero_natCard_globalSections_eq_torsionOrder_add_one
  rw [hcongr, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- **Principal summand saturation** (`Fintype.card` form). -/
theorem natCard_globalSections_eq_card_torsion_pow_of_mk_zero {r : ℕ}
    {E : NumberField.HermitianSplitSheaf K r}
    (hprin : ∀ i : Fin r, ArakelovClassGroup.mk (E.lineSummands i) = 0)
    [Fintype (NumberField.Units.torsion K)] :
    Nat.card E.globalSections = (Fintype.card (NumberField.Units.torsion K) + 1) ^ r := by
  have htor : NumberField.Units.torsionOrder K = Fintype.card (NumberField.Units.torsion K) :=
    Nat.card_eq_fintype_card
  rw [← htor]
  exact natCard_globalSections_eq_torsionOrder_pow_of_mk_zero hprin

/-- **Exact torsion-bound saturation equivalence**: for split semistable `E` of degree `0`,
`Nat.card E.globalSections = (torsionOrder K + 1) ^ r` iff all summands are principal. -/
theorem natCard_globalSections_eq_torsionOrder_pow_iff {r : ℕ} [NeZero r]
    {E : NumberField.HermitianSplitSheaf K r} (hss : E.IsSplitSemistable)
    (hdeg : E.arakelovDegree = 0) :
    Nat.card E.globalSections = (NumberField.Units.torsionOrder K + 1) ^ r ↔
      ∀ i : Fin r, ArakelovClassGroup.mk (E.lineSummands i) = 0 := by
  refine ⟨fun heq i₀ ↦ ?_, natCard_globalSections_eq_torsionOrder_pow_of_mk_zero⟩
  classical
  by_contra hne
  have hdeg_i := degree_lineSummands_eq_zero_of_semistable_deg_zero hss hdeg
  have hi₀_one := ArakelovDivisor.degreeZero_natCard_globalSections_of_mk_ne_zero (hdeg_i i₀) hne
  have hle_rest : (∏ i ∈ Finset.univ.erase i₀, Nat.card (E.lineSummands i).globalSections) ≤
      ∏ _i ∈ Finset.univ.erase i₀, (NumberField.Units.torsionOrder K + 1) := by
    refine Finset.prod_le_prod fun i _ ↦ ?_
    rw [← ArakelovDivisor.degreeZero_zero_natCard_globalSections_eq_torsionOrder_add_one]
    exact ArakelovDivisor.degreeZero_natCard_globalSections_le (hdeg_i i)
  have hprod_pos : 0 < ∏ _i ∈ Finset.univ.erase i₀, (NumberField.Units.torsionOrder K + 1) :=
    Finset.prod_pos fun _ _ ↦ Nat.succ_pos _
  have hthree : 3 ≤ NumberField.Units.torsionOrder K + 1 := by
    rw [← ArakelovDivisor.degreeZero_zero_natCard_globalSections_eq_torsionOrder_add_one]
    exact ArakelovDivisor.degreeZero_three_le_zero_natCard_globalSections (K := K)
  have hstrict : Nat.card E.globalSections < (NumberField.Units.torsionOrder K + 1) ^ r := by
    rw [E.natCard_globalSections, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
      hi₀_one, one_mul]
    have hpow_split : (NumberField.Units.torsionOrder K + 1) ^ r =
        (NumberField.Units.torsionOrder K + 1) *
          ∏ _i ∈ Finset.univ.erase i₀, (NumberField.Units.torsionOrder K + 1) := by
      have hconst : (∏ _i : Fin r, (NumberField.Units.torsionOrder K + 1)) =
          (NumberField.Units.torsionOrder K + 1) ^ r := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [← hconst, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
    rw [hpow_split]
    nlinarith
  omega

/-- **Degree-zero small-section vanishing equivalence**: for split semistable `E` of degree `0`,
`E.globalSections = {0}` iff `ArakelovClassGroup.mk (E.lineSummands i) ≠ 0` for all `i`. -/
theorem globalSections_eq_singleton_zero_iff_forall_mk_ne_zero {r : ℕ} [NeZero r]
    {E : NumberField.HermitianSplitSheaf K r} (hss : E.IsSplitSemistable)
    (hdeg : E.arakelovDegree = 0) :
    E.globalSections = {0} ↔ ∀ i : Fin r, ArakelovClassGroup.mk (E.lineSummands i) ≠ 0 := by
  have hdeg_i := degree_lineSummands_eq_zero_of_semistable_deg_zero hss hdeg
  refine ⟨fun hzero i hmk ↦ ?_, fun hne ↦ ?_⟩
  · classical
    have hnot_van :=
      (ArakelovDivisor.degreeZero_mk_eq_zero_iff_not_smallSectionVanishing (hdeg_i i)).mp hmk
    rw [ArakelovDivisor.smallSectionVanishing_iff_forall_eq_zero] at hnot_van
    push Not at hnot_van
    obtain ⟨f, hf, hf0⟩ := hnot_van
    have hs : Pi.single i f ∈ E.globalSections := fun j ↦ by
      rcases eq_or_ne j i with rfl | hji
      · simpa using hf
      · rw [Pi.single_eq_of_ne hji]
        exact (E.lineSummands j).zero_mem_globalSections
    rw [hzero, Set.mem_singleton_iff] at hs
    have heval := congrFun hs i
    simp only [Pi.single_eq_same, Pi.zero_apply] at heval
    exact hf0 heval
  · ext s
    rw [Set.mem_singleton_iff]
    refine ⟨fun hs ↦ funext fun i ↦ ?_, fun hs ↦ hs ▸ E.zero_mem_globalSections⟩
    by_contra hsi
    exact hne i (mk_lineSummands_eq_zero_of_mem_globalSections hss hdeg hs hsi)

end SplitBundleRigidity

/-! ### 5. Concrete Multi-Pillar Witnesses & Sharpness Suite -/

section EuclideanLatticeWitnesses

/-- Identification `ZLattice.eucArakelovStdLattice n = ZLattice.blichfeldtStdLattice n`. -/
theorem eucArakelovStdLattice_eq_blichfeldtStdLattice (n : ℕ) :
    ZLattice.eucArakelovStdLattice n = ZLattice.blichfeldtStdLattice n := by
  rw [ZLattice.eucArakelovStdLattice_eq_span_basisFun, ZLattice.blichfeldtStdLattice_def,
    OrthonormalBasis.coe_toBasis]

/-- Identification `ZLattice.eucArakelovTwoStdLattice n = (2 : ℝ) • blichfeldtStdLattice n`. -/
theorem eucArakelovTwoStdLattice_eq_two_smul_blichfeldtStdLattice (n : ℕ) :
    ZLattice.eucArakelovTwoStdLattice n = (2 : ℝ) • ZLattice.blichfeldtStdLattice n := by
  rw [ZLattice.eucArakelovTwoStdLattice_eq_two_smul, eucArakelovStdLattice_eq_blichfeldtStdLattice]

/-- **Concrete evaluation of `euclideanBallH0` on `ℤ^n`**: `log (2 * n + 1)`. -/
@[simp]
theorem euclideanBallH0_eucArakelovStdLattice_one (n : ℕ) :
    euclideanBallH0 (ZLattice.eucArakelovStdLattice n) 1 = Real.log (2 * (n : ℝ) + 1) := by
  rw [euclideanBallH0_def, eucArakelovStdLattice_eq_blichfeldtStdLattice,
    ZLattice.blichfeldt_ncard_stdLattice_one]
  push_cast
  rfl

/-- Dimension-`1` evaluation `euclideanBallH0 (eucArakelovStdLattice 1) 1 = log 3`. -/
theorem euclideanBallH0_eucArakelovStdLattice_dim_one :
    euclideanBallH0 (ZLattice.eucArakelovStdLattice 1) 1 = Real.log 3 := by
  rw [euclideanBallH0_eucArakelovStdLattice_one]
  norm_num

/-- **Concrete evaluation of `euclideanBallH0` on `2ℤ^n`**: identically `0` in every dimension. -/
@[simp]
theorem euclideanBallH0_eucArakelovTwoStdLattice_one (n : ℕ) :
    euclideanBallH0 (ZLattice.eucArakelovTwoStdLattice n) 1 = 0 := by
  rw [euclideanBallH0_def, eucArakelovTwoStdLattice_eq_two_smul_blichfeldtStdLattice,
    ZLattice.blichfeldt_ncard_two_smul_stdLattice_one, Nat.cast_one, Real.log_one]

/-- **Sharpness of Minkowski's Euclidean Arakelov degree threshold** on `2ℤ ⊆ ℝ¹`. -/
theorem not_minkowski_degree_cond_eucArakelovTwoStdLattice_dim_one :
    ¬ ((2 : ℝ) ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) ≤
      volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1) *
        Real.exp (ZLattice.eucArakelovDegree (ZLattice.eucArakelovTwoStdLattice 1))) ∧
      euclideanBallH0 (ZLattice.eucArakelovTwoStdLattice 1) 1 = 0 := by
  refine ⟨fun hcond ↦ ?_, euclideanBallH0_eucArakelovTwoStdLattice_one 1⟩
  let _ : DiscreteTopology (ZLattice.eucArakelovTwoStdLattice 1) :=
    ZLattice.eucArakelovTwoStdLattice_discreteTopology 1
  have _ : IsZLattice ℝ (ZLattice.eucArakelovTwoStdLattice 1) :=
    ZLattice.eucArakelovTwoStdLattice_isZLattice 1
  have h3 := minkowski_three_le_ncard_smallBall_one_of_eucArakelovDegree
    (ZLattice.eucArakelovTwoStdLattice 1) (by simp) hcond
  rw [eucArakelovTwoStdLattice_eq_two_smul_blichfeldtStdLattice,
    ZLattice.blichfeldt_ncard_two_smul_stdLattice_one] at h3
  omega

private lemma euclideanThetaH0_pos_of_exists_ne_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (L : Submodule ℤ E) [DiscreteTopology L]
    (hex : ∃ v ∈ L, v ≠ 0) : 0 < euclideanThetaH0 L := by
  classical
  obtain ⟨v₀, hv₀L, hv₀0⟩ := hex
  let v : L := ⟨v₀, hv₀L⟩
  have hv0 : (0 : L) ≠ v := fun h0 ↦ hv₀0 (congrArg Subtype.val h0).symm
  have hsum := (ZLattice.gsShell_summable_exp_neg_pi_norm_sq L).sum_le_tsum
    ({(0 : L), v} : Finset L) (fun _ _ ↦ (Real.exp_pos _).le)
  rw [Finset.sum_pair hv0] at hsum
  have hgt1 : 1 < ∑' x : L, Real.exp (-Real.pi * ‖(x : E)‖ ^ 2) := by
    have h0_term : Real.exp (-Real.pi * ‖(0 : L)‖ ^ 2) = 1 := by simp
    have hv_pos : 0 < Real.exp (-Real.pi * ‖v‖ ^ 2) := Real.exp_pos _
    simpa only [Submodule.norm_coe] using (by linarith :
      1 < ∑' x : L, Real.exp (-Real.pi * ‖x‖ ^ 2))
  rw [euclideanThetaH0_def]
  exact Real.log_pos hgt1

/-- Strict positivity `0 < euclideanThetaH0 (eucArakelovStdLattice n)` when `1 ≤ n`. -/
theorem euclideanThetaH0_eucArakelovStdLattice_pos {n : ℕ} (hn : 1 ≤ n) :
    0 < euclideanThetaH0 (ZLattice.eucArakelovStdLattice n) := by
  let _ : DiscreteTopology (ZLattice.eucArakelovStdLattice n) :=
    ZLattice.eucArakelovStdLattice_discreteTopology n
  apply euclideanThetaH0_pos_of_exists_ne_zero
  refine ⟨(1 : ℝ) • EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ), ?_, ?_⟩
  · rw [ZLattice.eucArakelovStdLattice_def]
    exact ZLattice.eucArakelovSingle_mem_diagLattice
      (fun _ : Fin n ↦ (1 : ℝ)) (fun _ ↦ one_pos) ⟨0, hn⟩
  · intro h0
    have heval := congrArg (fun u : EuclideanSpace ℝ (Fin n) ↦ u ⟨0, hn⟩) h0
    simp at heval

/-- Concrete Gillet–Soulé theta approximation bound on `eucArakelovStdLattice n`. -/
theorem abs_euclideanThetaH0_eucArakelovStdLattice_sub_log_le (n : ℕ) :
    |euclideanThetaH0 (ZLattice.eucArakelovStdLattice n) - Real.log (2 * (n : ℝ) + 1)| ≤
      max Real.pi (ZLattice.gsShellLogOffset n) := by
  let _ : DiscreteTopology (ZLattice.eucArakelovStdLattice n) :=
    ZLattice.eucArakelovStdLattice_discreteTopology n
  have h := abs_euclideanThetaH0_sub_euclideanBallH0_one_le (ZLattice.eucArakelovStdLattice n)
  rwa [euclideanBallH0_eucArakelovStdLattice_one, finrank_euclideanSpace_fin] at h

/-- Strict positivity `0 < euclideanThetaH0 (eucArakelovTwoStdLattice n)` when `1 ≤ n`. -/
theorem euclideanThetaH0_eucArakelovTwoStdLattice_pos {n : ℕ} (hn : 1 ≤ n) :
    0 < euclideanThetaH0 (ZLattice.eucArakelovTwoStdLattice n) := by
  let _ : DiscreteTopology (ZLattice.eucArakelovTwoStdLattice n) :=
    ZLattice.eucArakelovTwoStdLattice_discreteTopology n
  apply euclideanThetaH0_pos_of_exists_ne_zero
  refine ⟨(2 : ℝ) • EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ), ?_, ?_⟩
  · rw [ZLattice.eucArakelovTwoStdLattice_def]
    exact ZLattice.eucArakelovSingle_mem_diagLattice
      (fun _ : Fin n ↦ (2 : ℝ)) (fun _ ↦ two_pos) ⟨0, hn⟩
  · intro h0
    have heval := congrArg (fun u : EuclideanSpace ℝ (Fin n) ↦ u ⟨0, hn⟩) h0
    simp at heval

/-- Upper bound `euclideanThetaH0 (eucArakelovTwoStdLattice n) ≤ gsShellLogOffset n`. -/
theorem euclideanThetaH0_eucArakelovTwoStdLattice_le (n : ℕ) :
    euclideanThetaH0 (ZLattice.eucArakelovTwoStdLattice n) ≤ ZLattice.gsShellLogOffset n := by
  let _ : DiscreteTopology (ZLattice.eucArakelovTwoStdLattice n) :=
    ZLattice.eucArakelovTwoStdLattice_discreteTopology n
  have h := euclideanThetaH0_le_euclideanBallH0_one_add_gsShellLogOffset
    (ZLattice.eucArakelovTwoStdLattice n)
  rwa [euclideanBallH0_eucArakelovTwoStdLattice_one, zero_add, finrank_euclideanSpace_fin] at h

end EuclideanLatticeWitnesses

section SplitBundleWitnesses

private lemma rat_infinitePlace_intCast {K : Type*} [Field K]
    (w : InfinitePlace K) (z : ℤ) : w (z : K) = |(z : ℝ)| := by
  rw [← InfinitePlace.norm_embedding_eq, map_intCast,
    show (z : ℂ) = ((z : ℝ) : ℂ) by norm_cast, Complex.norm_real, Real.norm_eq_abs]

private lemma mem_ofInfinite_const_rat_globalSections_iff {c : ℝ} {f : ℚ} :
    f ∈ (ArakelovDivisor.ofInfinite fun _ : InfinitePlace ℚ ↦ c).globalSections ↔
      ∃ z : ℤ, (z : ℚ) = f ∧ |(z : ℝ)| ≤ Real.exp c := by
  rw [ArakelovDivisor.mem_globalSections, ArakelovDivisor.fractionalIdeal_ofInfinite,
    Units.val_one, FractionalIdeal.mem_one_iff]
  constructor
  · rintro ⟨⟨y, hy⟩, harch⟩
    obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp y.2
    have hzf : (z : ℚ) = f := hz.trans hy
    refine ⟨z, hzf, ?_⟩
    have hw := harch Rat.infinitePlace
    rw [ArakelovDivisor.archNormAt_def, ArakelovDivisor.ofInfinite_infPart, ← hzf,
      rat_infinitePlace_intCast Rat.infinitePlace z] at hw
    have hmul := mul_le_mul_of_nonneg_right hw (Real.exp_pos c).le
    have hexp_cancel : Real.exp (-c) * Real.exp c = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    rwa [mul_assoc, hexp_cancel, mul_one, one_mul] at hmul
  · rintro ⟨z, rfl, habs⟩
    refine ⟨⟨(z : 𝓞 ℚ), map_intCast (algebraMap (𝓞 ℚ) ℚ) z⟩, fun w ↦ ?_⟩
    rw [ArakelovDivisor.archNormAt_def, ArakelovDivisor.ofInfinite_infPart,
      rat_infinitePlace_intCast w z]
    calc |(z : ℝ)| * Real.exp (-c)
        ≤ Real.exp c * Real.exp (-c) := mul_le_mul_of_nonneg_right habs (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

private lemma exp_one_bounds_two_three : (2 : ℝ) ≤ Real.exp 1 ∧ Real.exp 1 < 3 := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h56 : (5 / 6 : ℝ) ≤ Real.exp (-1 / 6) := by linarith [Real.add_one_le_exp (-1 / 6 : ℝ)]
  have hpow : (5 / 6 : ℝ) ^ 6 ≤ Real.exp (-1 / 6) ^ 6 := pow_le_pow_left₀ (by norm_num) h56 6
  have hexp6 : Real.exp (-1 / 6) ^ 6 * Real.exp 1 = 1 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    norm_num
  have hmul := mul_le_mul_of_nonneg_right hpow (Real.exp_pos 1).le
  have hnum : (5 / 6 : ℝ) ^ 6 = 15625 / 46656 := by norm_num
  rw [hexp6, hnum] at hmul
  exact ⟨h2, by linarith⟩

/-- Concrete evaluation `splitSectionH0 negOneRatBundle = 0`. -/
@[simp]
theorem splitSectionH0_negOneRatBundle :
    splitSectionH0 NumberField.HermitianSplitSheaf.negOneRatBundle = 0 :=
  (splitSectionH0_eq_zero_iff _).mpr
    NumberField.HermitianSplitSheaf.globalSections_negOneRatBundle

/-- **Exact cardinality on `semistablePrincipalRatBundle`**: `9 = (w_ℚ + 1) ^ 2`. -/
theorem natCard_semistablePrincipalRatBundle_globalSections :
    Nat.card NumberField.HermitianSplitSheaf.semistablePrincipalRatBundle.globalSections = 9 := by
  have hprin : ∀ i : Fin 2, ArakelovClassGroup.mk
      (NumberField.HermitianSplitSheaf.semistablePrincipalRatBundle.lineSummands i) = 0 := by
    intro i
    fin_cases i
    · exact map_zero _
    · exact ArakelovClassGroup.mk_principalDivisor _
  rw [natCard_globalSections_eq_torsionOrder_pow_of_mk_zero hprin,
    NumberField.Units.torsionOrder_eq_two_of_odd_finrank (by simp)]
  norm_num

/-- Concrete evaluation `splitSectionH0 semistablePrincipalRatBundle = log 9`. -/
@[simp]
theorem splitSectionH0_semistablePrincipalRatBundle :
    splitSectionH0 NumberField.HermitianSplitSheaf.semistablePrincipalRatBundle = Real.log 9 := by
  rw [splitSectionH0_def, natCard_semistablePrincipalRatBundle_globalSections]
  norm_num

/-- **Exact cardinality on `unstableBalancedRatBundle`**: `Nat.card = 5`. -/
theorem natCard_unstableBalancedRatBundle_globalSections :
    Nat.card NumberField.HermitianSplitSheaf.unstableBalancedRatBundle.globalSections = 5 := by
  classical
  let D₁ : ArakelovDivisor ℚ := ArakelovDivisor.ofInfinite fun _ ↦ (1 : ℝ)
  have hprod :
      Nat.card NumberField.HermitianSplitSheaf.unstableBalancedRatBundle.globalSections =
        Nat.card D₁.globalSections * Nat.card (-D₁).globalSections := by
    rw [NumberField.HermitianSplitSheaf.natCard_globalSections, Fin.prod_univ_two]
    rfl
  have hneg : (-D₁).degree < 0 := by
    rw [map_neg, ArakelovDivisor.degree_ofInfinite, ← Finset.sum_mul, ← Nat.cast_sum,
      InfinitePlace.sum_mult_eq, Module.finrank_self]
    norm_num
  obtain ⟨he2, he3⟩ := exp_one_bounds_two_three
  let S₁ : Finset ℚ := (Finset.Icc (-2 : ℤ) 2).image (Int.cast : ℤ → ℚ)
  have hS₁_card : S₁.card = 5 := by
    rw [Finset.card_image_of_injective _ Int.cast_injective, Int.card_Icc]
    omega
  have hset : D₁.globalSections = (S₁ : Set ℚ) := by
    ext f
    rw [mem_ofInfinite_const_rat_globalSections_iff, Finset.mem_coe, Finset.mem_image]
    refine ⟨fun ⟨z, hzf, hz⟩ ↦ ⟨z, Finset.mem_Icc.mpr ?_, hzf⟩,
      fun ⟨z, hz, hzf⟩ ↦ ⟨z, hzf, ?_⟩⟩
    · have hlt3 := abs_lt.mp (hz.trans_lt he3)
      have hlo_z : (-3 : ℤ) < z := by exact_mod_cast hlt3.1
      have hhi_z : z < (3 : ℤ) := by exact_mod_cast hlt3.2
      omega
    · obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hz
      have hlo_r : (-2 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hlo
      have hhi_r : (z : ℝ) ≤ 2 := by exact_mod_cast hhi
      exact (abs_le.mpr ⟨hlo_r, hhi_r⟩).trans he2
  have hcard_D1 : Nat.card D₁.globalSections = 5 := by
    rw [Nat.card_coe_set_eq, hset, Set.ncard_coe_finset, hS₁_card]
  rw [hprod, hcard_D1, ArakelovDivisor.vanishing_natCard_globalSections_of_degree_neg hneg, mul_one]

/-- **Failure of coordinate principality without `IsSplitSemistable`** on
`unstableBalancedRatBundle`. -/
theorem unstableBalancedRatBundle_exists_coord_ne_zero_mk_ne_zero :
    NumberField.HermitianSplitSheaf.unstableBalancedRatBundle.arakelovDegree = 0 ∧
      (![1, 0] : Fin 2 → ℚ) ∈
        NumberField.HermitianSplitSheaf.unstableBalancedRatBundle.globalSections ∧
      (![1, 0] : Fin 2 → ℚ) 0 ≠ 0 ∧
      ArakelovClassGroup.mk
        (NumberField.HermitianSplitSheaf.unstableBalancedRatBundle.lineSummands 0) ≠ 0 := by
  refine ⟨NumberField.HermitianSplitSheaf.arakelovDegree_unstableBalancedRatBundle,
    NumberField.HermitianSplitSheaf.pair_one_zero_mem_globalSections_unstableBalancedRatBundle,
    by norm_num, fun hmk ↦ ?_⟩
  have hdeg0 : (NumberField.HermitianSplitSheaf.unstableBalancedRatBundle.lineSummands 0).degree =
      0 := by rw [← ArakelovClassGroup.degree_mk, hmk, map_zero]
  have hdeg1 : (NumberField.HermitianSplitSheaf.unstableBalancedRatBundle.lineSummands 0).degree =
      1 := by
    have hsum0 : NumberField.HermitianSplitSheaf.unstableBalancedRatBundle.lineSummands 0 =
        ArakelovDivisor.ofInfinite fun _ : InfinitePlace ℚ ↦ (1 : ℝ) := rfl
    rw [hsum0, ArakelovDivisor.degree_ofInfinite, ← Finset.sum_mul, ← Nat.cast_sum,
      InfinitePlace.sum_mult_eq, Module.finrank_self]
    norm_num
  linarith

/-- **Failure of the degree-zero torsion-unit upper bound without `IsSplitSemistable`**: some
balanced degree-`0` rank-`2` bundle over `ℚ` satisfies `17 ≤ Nat.card E.globalSections` (`> 9`). -/
theorem exists_balanced_rat_bundle_natCard_gt_torsion_bound :
    ∃ E : NumberField.HermitianSplitSheaf ℚ 2,
      E.arakelovDegree = 0 ∧ E.arakelovSlope = 0 ∧ ¬ E.IsSplitSemistable ∧
        (NumberField.Units.torsionOrder ℚ + 1) ^ 2 < Nat.card E.globalSections ∧
        17 ≤ Nat.card E.globalSections := by
  classical
  set D₃ : ArakelovDivisor ℚ := ArakelovDivisor.ofInfinite fun _ ↦ (3 : ℝ)
  set E : NumberField.HermitianSplitSheaf ℚ 2 := NumberField.HermitianSplitSheaf.ofPair D₃ (-D₃)
  have hdeg_D3 : D₃.degree = 3 := by
    rw [ArakelovDivisor.degree_ofInfinite, ← Finset.sum_mul, ← Nat.cast_sum,
      InfinitePlace.sum_mult_eq, Module.finrank_self]
    norm_num
  have hdegE : E.arakelovDegree = 0 := by
    rw [NumberField.HermitianSplitSheaf.arakelovDegree_ofPair, map_neg, add_neg_cancel]
  have hμE : E.arakelovSlope = 0 := arakelovSlope_eq_zero_of_arakelovDegree_eq_zero hdegE
  have hnot_ss : ¬ E.IsSplitSemistable := by
    rw [NumberField.HermitianSplitSheaf.isSplitSemistable_iff_degree_eq_arakelovSlope]
    intro hall
    have h0 := hall 0
    rw [NumberField.HermitianSplitSheaf.ofPair_lineSummands_zero, hdeg_D3, hμE] at h0
    norm_num at h0
  have he3_ge : (8 : ℝ) ≤ Real.exp 3 := by
    have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    calc (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
      _ ≤ Real.exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) he1 3
      _ = Real.exp 3 := by
          rw [← Real.exp_nat_mul]
          norm_num
  let S : Finset ℚ := (Finset.Icc (-8 : ℤ) 8).image (Int.cast : ℤ → ℚ)
  have hS_card : S.card = 17 := by
    rw [Finset.card_image_of_injective _ Int.cast_injective, Int.card_Icc]
    omega
  have hS_sub : (S : Set ℚ) ⊆ D₃.globalSections := by
    intro f hf
    rw [Finset.mem_coe, Finset.mem_image] at hf
    obtain ⟨z, hz, rfl⟩ := hf
    obtain ⟨hz_lo, hz_hi⟩ := Finset.mem_Icc.mp hz
    have hlo_r : (-8 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz_lo
    have hhi_r : (z : ℝ) ≤ 8 := by exact_mod_cast hz_hi
    exact mem_ofInfinite_const_rat_globalSections_iff.mpr
      ⟨z, rfl, (abs_le.mpr ⟨hlo_r, hhi_r⟩).trans he3_ge⟩
  have h17_D3 : 17 ≤ Nat.card D₃.globalSections := by
    rw [Nat.card_coe_set_eq, ← hS_card, ← Set.ncard_coe_finset S]
    exact Set.ncard_le_ncard hS_sub D₃.finite_globalSections
  have h17_E : 17 ≤ Nat.card E.globalSections := by
    rw [E.natCard_globalSections, Fin.prod_univ_two,
      NumberField.HermitianSplitSheaf.ofPair_lineSummands_zero,
      NumberField.HermitianSplitSheaf.ofPair_lineSummands_one]
    calc 17 = 17 * 1 := (mul_one 17).symm
      _ ≤ Nat.card D₃.globalSections * Nat.card (-D₃).globalSections :=
          Nat.mul_le_mul h17_D3 (-D₃).one_le_natCard_globalSections
  have htor_rat : (NumberField.Units.torsionOrder ℚ + 1) ^ 2 = 9 := by
    rw [NumberField.Units.torsionOrder_eq_two_of_odd_finrank (by simp)]
    norm_num
  refine ⟨E, hdegE, hμE, hnot_ss, ?_, h17_E⟩
  rw [htor_rat]
  omega

/-- **Exact cardinality on the rank-`r` trivial bundle over `CyclotomicField 5 ℚ`** (`11 ^ r`). -/
theorem natCard_trivialBundle_cyclotomic_five (r : ℕ) :
    Nat.card
        (NumberField.HermitianSplitSheaf.trivialBundle (CyclotomicField 5 ℚ) r).globalSections =
      11 ^ r := by
  have hprin : ∀ i : Fin r, ArakelovClassGroup.mk
      ((NumberField.HermitianSplitSheaf.trivialBundle (CyclotomicField 5 ℚ) r).lineSummands i) =
        0 := fun i ↦ by
    rw [NumberField.HermitianSplitSheaf.trivialBundle_lineSummands, map_zero]
  rw [natCard_globalSections_eq_torsionOrder_pow_of_mk_zero hprin]
  have : IsCyclotomicExtension {5} ℚ (CyclotomicField 5 ℚ) :=
    CyclotomicField.isCyclotomicExtension 5 ℚ
  rw [IsCyclotomicExtension.Rat.torsionOrder_eq (n := 5) (K := CyclotomicField 5 ℚ)]
  have hnot : ¬ Even (5 : ℕ) := by decide
  simp [hnot]

/-- **Concrete rank-`r` split-semistable degree-zero vanishing witness over `ℚ(ζ₅)`**. -/
theorem cyclotomic_five_exists_semistable_degree_zero_vanishing (r : ℕ) [NeZero r] :
    ∃ E : NumberField.HermitianSplitSheaf (CyclotomicField 5 ℚ) r,
      E.IsSplitSemistable ∧ E.arakelovDegree = 0 ∧ E.arakelovSlope = 0 ∧
        (∀ i : Fin r, ArakelovClassGroup.mk (E.lineSummands i) ≠ 0) ∧
        E.globalSections = {0} ∧ Nat.card E.globalSections = 1 := by
  obtain ⟨D, _, hdegD, hmkD, _, _⟩ :=
    ArakelovDivisor.degreeZero_exists_nonprincipal_vanishing_cyclotomic_five
  let E := NumberField.HermitianSplitSheaf.constBundle r D
  have hss : E.IsSplitSemistable := NumberField.HermitianSplitSheaf.isSplitSemistable_constBundle D
  have hdegE : E.arakelovDegree = 0 := by
    rw [NumberField.HermitianSplitSheaf.arakelovDegree_constBundle, hdegD, mul_zero]
  have hμE : E.arakelovSlope = 0 := arakelovSlope_eq_zero_of_arakelovDegree_eq_zero hdegE
  have hmkE : ∀ i : Fin r, ArakelovClassGroup.mk (E.lineSummands i) ≠ 0 := fun i ↦ by
    rw [NumberField.HermitianSplitSheaf.constBundle_lineSummands]
    exact hmkD
  have hsecE : E.globalSections = {0} :=
    (globalSections_eq_singleton_zero_iff_forall_mk_ne_zero hss hdegE).mpr hmkE
  have hcardE : Nat.card E.globalSections = 1 := by
    rw [hsecE]
    simp
  exact ⟨E, hss, hdegE, hμE, hmkE, hsecE, hcardE⟩

end SplitBundleWitnesses

end HermitianEuclideanLattice
