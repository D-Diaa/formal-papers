module

public import PaperLib.AlgebraicGeometry.Arakelov.ArithmeticChowRing
public import PaperLib.AlgebraicGeometry.Arakelov.AmpleAsymptotics.BargmannGramDet
public import PaperLib.AlgebraicGeometry.Arakelov.AmpleAsymptotics.GradedVolumeLimit
public import PaperLib.AlgebraicGeometry.Arakelov.AmpleAsymptotics.MonomialHilbertRank
public import PaperLib.AlgebraicGeometry.Arakelov.AmpleAsymptotics.PolycircleSupNorm
public import PaperLib.AlgebraicGeometry.Arakelov.AmpleAsymptotics.StirlingHarmonic
public import PaperLib.AlgebraicGeometry.Arakelov.LatticeCovectorDeterminant

import Mathlib.Algebra.MvPolynomial.Coeff

/-!
# Gillet–Soulé and Zhang Arithmetic Hilbert–Samuel Asymptotics on $\mathbb{P}^d_{\mathbb{Z}}$

On projective space $\mathbb{P}^d_{\mathbb{Z}}$ of relative dimension $d \ge 0$ over
$\mathrm{Spec}\,\mathbb{Z}$ (arithmetic dimension $d + 1$), let $\overline{\mathcal{O}(1)}_\lambda$
denote the canonical hyperplane bundle endowed with the Fubini–Study Hermitian metric rescaled by
$e^{-\lambda}$ ($\lambda \in \mathbb{R}$), represented in `ProjectiveArithChowRing (d + 1)` by
`AmpleAsymptotics.fsArithHyperplane d lam` with self-intersection
$\widehat{\mathrm{vol}}(\widehat{H}_{\mathrm{FS}}(d, \lambda)) = \beta_{\mathrm{BGS}}(d) +
(d + 1)\lambda$. Identifying $H^0(\mathbb{P}^d_{\mathbb{Z}}, \mathcal{O}(k))$ with
`MvPolynomial.homogeneousSubmodule (Fin (d + 1)) ℤ k` of rank $\binom{k + d}{d}$, this synthesis
module establishes:
1. **Bost–Gillet–Soulé Harmonic Self-Intersection & Exact $\widehat{\chi}$ Asymptotics**: alignment
   between `fsHeightSlope` and `bgsSelfIntersection`, identification of `fubiniStudyArithChi` with
   `CovectorVolume.weightedArithChi` and dual-covector log-products in diagonal Bargmann frames of
   unit Hadamard orthogonality defect, and unconditional Hilbert–Samuel limits for Fubini–Study,
   Bombieri, and toric $\widehat{\chi}$ across all $d \in \mathbb{N}$ and $\lambda \in \mathbb{R}$.
2. **Integral Global Section Norms & Finite Sets of Small Sections**: monomial coordinate
   equivalence `sectionCoeffEquiv` onto `AntidiagIndex d k → ℤ`, exact isometry with
   `CovectorVolume.l2LatticeNorm`, the Gromov–Bernstein sandwich `twistedSectionSupNorm_bounds`,
   and `Finset`s `ampleSupSmallSections`, `ampleL2SmallSections`, and `toricL2SmallSections`.
3. **Master Gillet–Soulé & Zhang Arithmetic Hilbert–Samuel Theorem**: for all $d \in \mathbb{N}$
   and $\lambda > 0$ (and toric $\mu > 0$), normalized logarithmic counts of supremum-small and
   $L^2$-small integral global sections converge to $\widehat{\mathrm{vol}}$, with $o(k^{d + 1})$
   Gromov equivalence, tensor-power homogeneity, constant-metric shifts, and hyperplane exactness.
4. **Low-Dimensional Evaluations & Negative-Curvature Collapse Sharpness**: explicit limits
   $1/2 + 2\lambda$, $5/4 + 3\lambda$, and $13/6 + 4\lambda$ on $\mathbb{P}^1_{\mathbb{Z}},
   \mathbb{P}^2_{\mathbb{Z}}, \mathbb{P}^3_{\mathbb{Z}}$ across non-isomorphic Chow rings, and
   collapse `ampleSupSmallSections d k lam = {0}` ($k \ge 1$) for $\lambda < -\frac{1}{2}\log(d+1)$.

## Main declarations

- `AntidiagIndex`, `bargmannDiagBasis`, `mul_fsHeightSlope_eq_bgsSelfIntersection`,
  `arithVol_fsArithHyperplane_eq_bgsSelfIntersection`, `fubiniStudyArithChi_eq_weightedArithChi`,
  `orthogonalityDefect_bargmannDiagBasis`, `tendsto_fubiniStudyArithChi_arithVol`,
  `tendsto_bombieriArithChi_arithVol`, `tendsto_fubiniStudyToricArithChi_arithVol`.
- `antidiagMonomialBasis`, `sectionCoeffLinearEquiv`, `sectionCoeffEquiv`, `twistedSectionFSNorm`,
  `twistedSectionSupNorm`, `toricSectionFSNorm`, `twistedSectionFSNorm_eq_l2LatticeNorm`,
  `twistedSectionSupNorm_bounds`, `ampleSupSmallSections`, `ampleL2SmallSections`,
  `toricL2SmallSections`, `mem_ampleSupSmallSections_iff`, `mem_ampleL2SmallSections_iff`,
  `mem_toricL2SmallSections_iff`.
- `logCard_ampleSupSmallSections_bounds`, `tendsto_ampleSupSmallSections_arithVol`,
  `tendsto_ampleL2SmallSections_arithVol`, `tendsto_toricL2SmallSections_arithVol`,
  `tendsto_logCard_ampleSup_sub_ampleL2_div_pow_zero`,
  `tendsto_logCard_ampleSup_sub_fubiniStudyArithChi_div_pow_zero`,
  `tendsto_ampleSupSmallSections_nsmul_arithVol`,
  `tendsto_ampleSupSmallSections_add_constMetric`,
  `projectiveHyperplaneRestriction_exact_and_rank_limit`.
- `tendsto_ampleSupSmallSections_dimOne`, `tendsto_ampleSupSmallSections_dimTwo`,
  `tendsto_ampleSupSmallSections_dimThree`, `lowDim_ampleSupSmallSections_and_nonisomorphic_rings`,
  `one_lt_twistedSectionSupNorm_of_lt`, `ampleSupSmallSections_eq_singleton_zero_of_lt`,
  `ampleSupSmallSections_collapse_and_chi_separation_of_lt`,
  `ampleSupSmallSections_neg_two_separation_lowDim`.
-/

@[expose] public section

namespace AlgebraicGeometry.Arakelov

open Filter AmpleAsymptotics CovectorVolume
open scoped BigOperators Topology

/-! ### Subsection 1. Bost–Gillet–Soulé Harmonic Self-Intersection & Exact $\widehat{\chi}$ -/

section BGSHarmonicAndArithChi
/-- Subtype of multi-indices $\alpha \in \mathbb{N}^{d + 1}$ with $\sum_{i = 0}^d \alpha_i = k$,
carrying automatic `Fintype` and `DecidableEq` instances from its defining `Finset`. -/
abbrev AntidiagIndex (d k : ℕ) : Type :=
  ↑((Finset.univ : Finset (Fin (d + 1))).finsuppAntidiag k)
/-- Exact stars-and-bars cardinality `Fintype.card (AntidiagIndex d k) = (k + d).choose d`. -/
theorem card_antidiagIndex (d k : ℕ) : Fintype.card (AntidiagIndex d k) = (k + d).choose d := by
  rw [Fintype.card_coe, multinomialFactorialProd_card_finsuppAntidiag]
/-- Cardinality of `AntidiagIndex d k` expressed as `projectiveSectionRank d k`. -/
theorem card_antidiagIndex_eq_projectiveSectionRank (d k : ℕ) :
    Fintype.card (AntidiagIndex d k) = projectiveSectionRank d k := by
  rw [card_antidiagIndex, projectiveSectionRank_def]
/-- Nonemptiness of `AntidiagIndex d k` for every `d, k : ℕ`, witnessed by `Finsupp.single 0 k`. -/
theorem antidiagIndex_nonempty (d k : ℕ) : Nonempty (AntidiagIndex d k) :=
  ⟨⟨Finsupp.single 0 k, single_mem_finsuppAntidiag_univ d k 0⟩⟩
private lemma sum_antidiagIndex {M : Type*} [AddCommMonoid M] (d k : ℕ)
    (f : (Fin (d + 1) →₀ ℕ) → M) :
    (∑ α : AntidiagIndex d k, f α.1) =
      ∑ α ∈ (Finset.univ : Finset (Fin (d + 1))).finsuppAntidiag k, f α := by
  rw [Finset.univ_eq_attach, Finset.sum_attach]
private lemma prod_antidiagIndex {M : Type*} [CommMonoid M] (d k : ℕ)
    (f : (Fin (d + 1) →₀ ℕ) → M) :
    (∏ α : AntidiagIndex d k, f α.1) =
      ∏ α ∈ (Finset.univ : Finset (Fin (d + 1))).finsuppAntidiag k, f α := by
  rw [Finset.univ_eq_attach, Finset.prod_attach]
/-- Canonical equivalence indexing `AntidiagIndex d k` by `Fin (projectiveSectionRank d k)`. -/
noncomputable def antidiagEquivFin (d k : ℕ) :
    AntidiagIndex d k ≃ Fin (projectiveSectionRank d k) :=
  Fintype.equivFinOfCardEq (card_antidiagIndex_eq_projectiveSectionRank d k)
/-- Twisted Fubini–Study monomial $L^2$ weights transported to `Fin (projectiveSectionRank d k)`. -/
noncomputable def twistedFSEuclideanWeights (d k : ℕ) (lam : ℝ)
    (j : Fin (projectiveSectionRank d k)) : ℝ :=
  twistedFSWeight d k lam ((antidiagEquivFin d k).symm j).1
/-- Strict positivity of every Euclidean Bargmann–Fubini–Study coordinate weight. -/
theorem twistedFSEuclideanWeights_pos (d k : ℕ) (lam : ℝ) (j : Fin (projectiveSectionRank d k)) :
    0 < twistedFSEuclideanWeights d k lam j :=
  twistedFSWeight_pos d k lam ((antidiagEquivFin d k).symm j).1
/-- Diagonal Euclidean basis on $\mathbb{R}^{\binom{k + d}{d}}$ modeling the orthogonal monomial
basis of $H^0(\mathbb{P}^d_{\mathbb{Z}}, \mathcal{O}(k))$ under the $\lambda$-twisted Fubini–Study
metric. -/
noncomputable def bargmannDiagBasis (d k : ℕ) (lam : ℝ) :
    Module.Basis (Fin (projectiveSectionRank d k)) ℝ
      (EuclideanSpace ℝ (Fin (projectiveSectionRank d k))) :=
  diagBasis (twistedFSEuclideanWeights d k lam) (twistedFSEuclideanWeights_pos d k lam)
/-- **Bost–Gillet–Soulé Slope Identity**: `(d + 1) * fsHeightSlope d = bgsSelfIntersection d`. -/
theorem mul_fsHeightSlope_eq_bgsSelfIntersection (d : ℕ) :
    (d + 1 : ℝ) * fsHeightSlope d = bgsSelfIntersection d := by
  rw [mul_fsHeightSlope, bgsSelfIntersection_def]
  simp_rw [harmonicReal_def]
/-- **Projective Fubini–Study Self-Intersection Formula**: for every `d : ℕ` and `lam : ℝ`,
`arithVol ... (fsArithHyperplane d lam) = bgsSelfIntersection d + (d + 1) * lam`. -/
theorem arithVol_fsArithHyperplane_eq_bgsSelfIntersection (d : ℕ) (lam : ℝ) :
    arithVol (projectiveArithDeg (d + 1) 0) (d + 1) (fsArithHyperplane d lam) =
      bgsSelfIntersection d + (d + 1 : ℝ) * lam := by
  rw [arithVol_fsArithHyperplane, ← mul_fsHeightSlope, mul_fsHeightSlope_eq_bgsSelfIntersection]
/-- Closed-form single-harmonic evaluation of `arithVol ... (fsArithHyperplane d lam)`. -/
theorem arithVol_fsArithHyperplane_eq_harmonicReal (d : ℕ) (lam : ℝ) :
    arithVol (projectiveArithDeg (d + 1) 0) (d + 1) (fsArithHyperplane d lam) =
      ((d + 1 : ℝ) / 2) * (harmonicReal (d + 1) - 1) + (d + 1 : ℝ) * lam := by
  rw [arithVol_fsArithHyperplane_eq_bgsSelfIntersection, bgsSelfIntersection_eq_closed_form]
/-- Arithmetic volume of `toricArithHyperplane d μ + constMetric ... (fsHeightSlope d)`:
equals `bgsSelfIntersection d + ∑ i, μ i`. -/
theorem arithVol_toricArithHyperplane_add_fsHeightSlope (d : ℕ) (μ : Fin (d + 1) → ℝ) :
    arithVol (projectiveArithDeg (d + 1) 0) (d + 1)
        (toricArithHyperplane d μ +
          constMetric (projectivePureArchClosed (d + 1)) (fsHeightSlope d)) =
      bgsSelfIntersection d + ∑ i : Fin (d + 1), μ i := by
  have hInst := isArithmeticChowRing_projective (d + 1) 0
  have hshift := @arithVol_add_constMetric _ _ _ _ _ _ (d + 1) _ _ _ _ hInst (d + 1)
    (Nat.le_add_left 1 d) (toricArithHyperplane d μ) (fsHeightSlope d)
  rw [hshift, arithVol_toricArithHyperplane, complexVol_toricArithHyperplane, mul_one,
    Nat.cast_add, Nat.cast_one, mul_fsHeightSlope_eq_bgsSelfIntersection, add_comm]
/-- For `1 ≤ d`, `fubiniStudyLogSum d k = simplexLogFactorialSum d k`. -/
theorem fubiniStudyLogSum_eq_simplexLogFactorialSum {d : ℕ} (hd : 1 ≤ d) (k : ℕ) :
    fubiniStudyLogSum d k = simplexLogFactorialSum d k := by
  rw [fubiniStudyLogSum_eq_one_var_sum hd k, simplexLogFactorialSum_def]
/-- Expansion of `fubiniStudyArithChi d k lam` into `(1 / 2) * fubiniStudyLogSum d k` plus shift. -/
theorem fubiniStudyArithChi_eq_half_fubiniStudyLogSum_add (d k : ℕ) (lam : ℝ) :
    fubiniStudyArithChi d k lam =
      (1 / 2 : ℝ) * fubiniStudyLogSum d k + ((k + d).choose d : ℝ) * (k : ℝ) * lam :=
  fubiniStudyArithChi_eq_half_sum_log_add_twist d k lam
/-- Exact bridge identifying `fubiniStudyArithChi d k lam` with `weightedArithChi`. -/
theorem fubiniStudyArithChi_eq_weightedArithChi (d k : ℕ) (lam : ℝ) :
    fubiniStudyArithChi d k lam =
      weightedArithChi (fun α : AntidiagIndex d k ↦ twistedFSWeight d k lam α.1) := by
  rw [weightedArithChi_def, sum_antidiagIndex d k (fun α ↦ Real.log (twistedFSWeight d k lam α))]
  rfl
/-- Exact bridge identifying `bombieriArithChi d k lam` with `weightedArithChi`. -/
theorem bombieriArithChi_eq_weightedArithChi (d k : ℕ) (lam : ℝ) :
    bombieriArithChi d k lam =
      weightedArithChi (fun α : AntidiagIndex d k ↦ bombieriTwistedWeight d k lam α.1) := by
  rw [weightedArithChi_def,
    sum_antidiagIndex d k (fun α ↦ Real.log (bombieriTwistedWeight d k lam α))]
  rfl
/-- Exact bridge identifying `fubiniStudyToricArithChi d k μ` with `weightedArithChi`. -/
theorem fubiniStudyToricArithChi_eq_weightedArithChi (d k : ℕ) (μ : Fin (d + 1) → ℝ) :
    fubiniStudyToricArithChi d k μ =
      weightedArithChi (fun α : AntidiagIndex d k ↦ toricFSWeight d k μ α.1) := by
  rw [weightedArithChi_def, sum_antidiagIndex d k (fun α ↦ Real.log (toricFSWeight d k μ α))]
  rfl
/-- Exact bridge identifying `fubiniStudyArithChi d k lam` with `covolLog`. -/
theorem fubiniStudyArithChi_eq_covolLog (d k : ℕ) (lam : ℝ) :
    fubiniStudyArithChi d k lam =
      covolLog (fun α : AntidiagIndex d k ↦ twistedFSWeight d k lam α.1) := by
  rw [covolLog_def, sum_antidiagIndex d k (fun α ↦ Real.log (twistedFSWeight d k lam α))]
  rfl
/-- Pairwise orthogonal monomials give `orthogonalityDefect (bargmannDiagBasis d k lam) = 1`. -/
theorem orthogonalityDefect_bargmannDiagBasis (d k : ℕ) (lam : ℝ) :
    orthogonalityDefect (bargmannDiagBasis d k lam) = 1 :=
  orthogonalityDefect_diagBasis _ _
/-- At `lam = 0`, `(Matrix.gram ℝ (bargmannDiagBasis d k 0)).det = fubiniStudyGramDet d k`. -/
theorem det_gram_bargmannDiagBasis_zero (d k : ℕ) :
    (Matrix.gram ℝ (bargmannDiagBasis d k 0)).det = fubiniStudyGramDet d k := by
  rw [bargmannDiagBasis, det_gram_diagBasis]
  have hreidx : (∏ j : Fin (projectiveSectionRank d k), (twistedFSEuclideanWeights d k 0 j) ^ 2) =
      ∏ α : AntidiagIndex d k, (twistedFSWeight d k 0 α.1) ^ 2 :=
    Fintype.prod_equiv (antidiagEquivFin d k).symm _ _ fun _ ↦ rfl
  rw [hreidx]
  have hsq : ∀ α : AntidiagIndex d k,
      (twistedFSWeight d k 0 α.1) ^ 2 = fubiniStudySqWeight d k α.1 := fun α ↦ by
    rw [twistedFSWeight_zero_twist, fubiniStudyWeight_sq]
  simp_rw [hsq]
  rw [prod_antidiagIndex d k (fubiniStudySqWeight d k)]
  rfl
/-- Dual covector norm product `covectorNormProd (bargmannDiagBasis d k lam)` equals reciprocal
`weightedCovolume`. -/
theorem covectorNormProd_bargmannDiagBasis_eq_inv_weightedCovolume (d k : ℕ) (lam : ℝ) :
    covectorNormProd (bargmannDiagBasis d k lam) =
      (weightedCovolume (fun α : AntidiagIndex d k ↦ twistedFSWeight d k lam α.1))⁻¹ := by
  rw [bargmannDiagBasis, covectorNormProd_diagBasis, weightedCovolume_def]
  congr 1
  exact Fintype.prod_equiv (antidiagEquivFin d k).symm _ _ fun _ ↦ rfl
/-- `Real.log (covectorNormProd (bargmannDiagBasis d k lam)) = fubiniStudyArithChi d k lam`. -/
theorem log_covectorNormProd_bargmannDiagBasis (d k : ℕ) (lam : ℝ) :
    Real.log (covectorNormProd (bargmannDiagBasis d k lam)) = fubiniStudyArithChi d k lam := by
  have hwpos : ∀ α : AntidiagIndex d k, 0 < twistedFSWeight d k lam α.1 :=
    fun α ↦ twistedFSWeight_pos d k lam α.1
  rw [covectorNormProd_bargmannDiagBasis_eq_inv_weightedCovolume, Real.log_inv,
    ← weightedArithChi_eq_neg_log_weightedCovolume hwpos, ← fubiniStudyArithChi_eq_weightedArithChi]
/-- Basis-span lattice of `bargmannDiagBasis d k lam` as `diagLattice`. -/
theorem covectorSpanLattice_bargmannDiagBasis (d k : ℕ) (lam : ℝ) :
    covectorSpanLattice (bargmannDiagBasis d k lam) =
      diagLattice (twistedFSEuclideanWeights d k lam) (twistedFSEuclideanWeights_pos d k lam) :=
  rfl
/-- Exact identification of `weightedArithChi (basisNormWeight (bargmannDiagBasis d k lam))`
with `fubiniStudyArithChi d k lam`. -/
theorem weightedArithChi_basisNormWeight_bargmannDiagBasis (d k : ℕ) (lam : ℝ) :
    weightedArithChi (basisNormWeight (bargmannDiagBasis d k lam)) =
      fubiniStudyArithChi d k lam := by
  have hbw : basisNormWeight (bargmannDiagBasis d k lam) = twistedFSEuclideanWeights d k lam :=
    funext fun j ↦ norm_diagBasis _ _ j
  rw [hbw, fubiniStudyArithChi_eq_weightedArithChi, weightedArithChi_def, weightedArithChi_def]
  congr 1
  exact Fintype.sum_equiv (antidiagEquivFin d k).symm _ _ fun _ ↦ rfl
/-- Logarithmic Gram-determinant covolume of `bargmannDiagBasis d k lam` equals
`fubiniStudyArithChi d k lam`. -/
theorem neg_half_log_det_gram_bargmannDiagBasis (d k : ℕ) (lam : ℝ) :
    -(1 / 2 : ℝ) * Real.log (Matrix.gram ℝ (bargmannDiagBasis d k lam)).det =
      fubiniStudyArithChi d k lam := by
  have h := weightedArithChi_basisNormWeight_eq_neg_half_log_det_sub_log_defect
    (bargmannDiagBasis d k lam)
  rw [weightedArithChi_basisNormWeight_bargmannDiagBasis, orthogonalityDefect_bargmannDiagBasis,
    Real.log_one, sub_zero] at h
  exact h.symm
/-- Untwisted Fubini–Study $\widehat{\chi}$ limit valid for ALL `d : ℕ` (including `d = 0`). -/
theorem tendsto_fubiniStudyArithChi_zero_bgsSelfIntersection (d : ℕ) :
    Tendsto (hilbertSamuelRatio d (fun k ↦ fubiniStudyArithChi d k 0))
      atTop (nhds (bgsSelfIntersection d)) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [bgsSelfIntersection_zero]
    refine tendsto_const_nhds.congr fun k ↦ ?_
    rw [hilbertSamuelRatio_def, fubiniStudyArithChi_eq_half_fubiniStudyLogSum_add,
      fubiniStudyLogSum_zero_dim]
    ring
  · refine (simplexLogFactorialSum_tendsto_bgsSelfIntersection hd).congr fun k ↦ ?_
    rw [hilbertSamuelRatio_def, fubiniStudyArithChi_eq_half_fubiniStudyLogSum_add,
      fubiniStudyLogSum_eq_simplexLogFactorialSum hd k, mul_zero, add_zero]
/-- **Unconditional Fubini–Study $\widehat{\chi}$ Hilbert–Samuel Limit**: for EVERY `d : ℕ` and
EVERY `lam : ℝ`, `hilbertSamuelRatio d (fubiniStudyArithChi d · lam)` converges to
`arithVol (projectiveArithDeg (d + 1) 0) (d + 1) (fsArithHyperplane d lam)`. -/
theorem tendsto_fubiniStudyArithChi_arithVol (d : ℕ) (lam : ℝ) :
    Tendsto (hilbertSamuelRatio d (fun k ↦ fubiniStudyArithChi d k lam)) atTop
      (nhds (arithVol (projectiveArithDeg (d + 1) 0) (d + 1) (fsArithHyperplane d lam))) := by
  have hInst := isArithmeticChowRing_projective (d + 1) 0
  have hVol0 : Tendsto (hilbertSamuelRatio d (fun k ↦ fubiniStudyArithChi d k 0)) atTop
      (nhds (arithVol (projectiveArithDeg (d + 1) 0) (d + 1) (fsArithHyperplane d 0))) := by
    rw [arithVol_fsArithHyperplane_eq_bgsSelfIntersection, mul_zero, add_zero]
    exact tendsto_fubiniStudyArithChi_zero_bgsSelfIntersection d
  have hRank : Tendsto (fun k : ℕ ↦ (d.factorial : ℝ) * projectiveRankSeq d k / (k : ℝ) ^ d)
      atTop (nhds (complexVol (projectiveChern (d + 1)) (truncatedComplexInt (d + 1)) (d + 1)
        (fsArithHyperplane d 0))) := by
    rw [complexVol_fsArithHyperplane]
    exact tendsto_projectiveRankSeq d
  have hErr : Tendsto (fun k : ℕ ↦
      (fubiniStudyArithChi d k lam -
        (fubiniStudyArithChi d k 0 + lam * (k : ℝ) * projectiveRankSeq d k)) *
        ((d + 1).factorial : ℝ) / (k : ℝ) ^ (d + 1)) atTop (nhds 0) := by
    refine tendsto_const_nhds.congr fun k ↦ ?_
    rw [fubiniStudyArithChi_eq_half_fubiniStudyLogSum_add d k lam,
      fubiniStudyArithChi_eq_half_fubiniStudyLogSum_add d k 0, projectiveRankSeq_def]
    ring
  have hShift := tendsto_hilbertSamuelRatio_add_constMetric hInst hVol0 hRank hErr
  have hClass : fsArithHyperplane d 0 + constMetric (projectivePureArchClosed (d + 1)) lam =
      fsArithHyperplane d lam := by rw [← fsArithHyperplane_add, zero_add]
  rwa [hClass] at hShift
/-- Harmonic closed-form limit of `fubiniStudyArithChi d k lam` for all `d : ℕ` and `lam : ℝ`. -/
theorem tendsto_fubiniStudyArithChi_bgsSelfIntersection (d : ℕ) (lam : ℝ) :
    Tendsto (hilbertSamuelRatio d (fun k ↦ fubiniStudyArithChi d k lam)) atTop
      (nhds (bgsSelfIntersection d + (d + 1 : ℝ) * lam)) := by
  rw [← arithVol_fsArithHyperplane_eq_bgsSelfIntersection]
  exact tendsto_fubiniStudyArithChi_arithVol d lam
/-- **Unconditional Bargmann–Bombieri $\widehat{\chi}$ Hilbert–Samuel Limit**: `bombieriArithChi`
has the exact same normalized limit as `fubiniStudyArithChi` for all `d : ℕ` and `lam : ℝ`. -/
theorem tendsto_bombieriArithChi_arithVol (d : ℕ) (lam : ℝ) :
    Tendsto (hilbertSamuelRatio d (fun k ↦ bombieriArithChi d k lam)) atTop
      (nhds (arithVol (projectiveArithDeg (d + 1) 0) (d + 1) (fsArithHyperplane d lam))) := by
  have hsub := (tendsto_fubiniStudyArithChi_arithVol d lam).sub
    (fubiniStudyArithChi_sub_bombieriArithChi_tendsto_zero d lam)
  rw [sub_zero] at hsub
  refine hsub.congr fun k ↦ ?_
  rw [hilbertSamuelRatio_def, hilbertSamuelRatio_def]
  ring
/-- Harmonic closed-form limit of `bombieriArithChi d k lam` for all `d : ℕ` and `lam : ℝ`. -/
theorem tendsto_bombieriArithChi_bgsSelfIntersection (d : ℕ) (lam : ℝ) :
    Tendsto (hilbertSamuelRatio d (fun k ↦ bombieriArithChi d k lam)) atTop
      (nhds (bgsSelfIntersection d + (d + 1 : ℝ) * lam)) := by
  rw [← arithVol_fsArithHyperplane_eq_bgsSelfIntersection]
  exact tendsto_bombieriArithChi_arithVol d lam
/-- Exact barycenter reduction: `fubiniStudyToricArithChi d k μ` equals `fubiniStudyArithChi` at
`(∑ i, μ i) / (d + 1)`. -/
theorem fubiniStudyToricArithChi_eq_barycenter_fubiniStudyArithChi
    (d k : ℕ) (μ : Fin (d + 1) → ℝ) :
    fubiniStudyToricArithChi d k μ =
      fubiniStudyArithChi d k ((∑ i : Fin (d + 1), μ i) / (d + 1 : ℝ)) := by
  rw [fubiniStudyToricArithChi_eq_barycenter_shift,
    fubiniStudyArithChi_eq_half_fubiniStudyLogSum_add d k 0,
    fubiniStudyArithChi_eq_half_fubiniStudyLogSum_add]
  ring
/-- **Unconditional Toric $\widehat{\chi}$ Limit (Harmonic Form)**: for every `d : ℕ` and
`μ : Fin (d + 1) → ℝ`, converges to `bgsSelfIntersection d + ∑ i, μ i`. -/
theorem tendsto_fubiniStudyToricArithChi_bgsSelfIntersection (d : ℕ) (μ : Fin (d + 1) → ℝ) :
    Tendsto (hilbertSamuelRatio d (fun k ↦ fubiniStudyToricArithChi d k μ)) atTop
      (nhds (bgsSelfIntersection d + ∑ i : Fin (d + 1), μ i)) := by
  have hd_ne : (d + 1 : ℝ) ≠ 0 := by positivity
  have hlim := tendsto_fubiniStudyArithChi_bgsSelfIntersection d
    ((∑ i : Fin (d + 1), μ i) / (d + 1 : ℝ))
  rw [mul_div_cancel₀ _ hd_ne] at hlim
  refine hlim.congr fun k ↦ ?_
  rw [hilbertSamuelRatio_def, hilbertSamuelRatio_def,
    fubiniStudyToricArithChi_eq_barycenter_fubiniStudyArithChi]
/-- **Unconditional Toric $\widehat{\chi}$ Limit (Arithmetic Chow Volume Form)**. -/
theorem tendsto_fubiniStudyToricArithChi_arithVol (d : ℕ) (μ : Fin (d + 1) → ℝ) :
    Tendsto (hilbertSamuelRatio d (fun k ↦ fubiniStudyToricArithChi d k μ)) atTop
      (nhds (arithVol (projectiveArithDeg (d + 1) 0) (d + 1)
        (toricArithHyperplane d μ +
          constMetric (projectivePureArchClosed (d + 1)) (fsHeightSlope d)))) := by
  rw [arithVol_toricArithHyperplane_add_fsHeightSlope]
  exact tendsto_fubiniStudyToricArithChi_bgsSelfIntersection d μ

end BGSHarmonicAndArithChi

/-! ### Subsection 2. Integral Global Section Norms, Coordinates, and Small-Section `Finset`s -/

section IntegralSectionNormsAndFinsets
/-- Monomial basis of $H^0(\mathbb{P}^d_R, \mathcal{O}(k))$ indexed by `AntidiagIndex d k`. -/
noncomputable def antidiagMonomialBasis (R : Type*) [CommSemiring R] (d k : ℕ) :
    Module.Basis (AntidiagIndex d k) R (MvPolynomial.homogeneousSubmodule (Fin (d + 1)) R k) :=
  (projectiveMonomialBasis R d k).reindex (simplexExponentsEquivAntidiag d k)
/-- Evaluating `antidiagMonomialBasis R d k` at `α` yields `MvPolynomial.monomial α.1 1`. -/
theorem coe_antidiagMonomialBasis (R : Type*) [CommSemiring R] (d k : ℕ) (α : AntidiagIndex d k) :
    ((antidiagMonomialBasis R d k α :
      MvPolynomial.homogeneousSubmodule (Fin (d + 1)) R k) :
      MvPolynomial (Fin (d + 1)) R) = MvPolynomial.monomial α.1 1 := by
  rw [antidiagMonomialBasis, Module.Basis.reindex_apply, coe_projectiveMonomialBasis,
    coe_simplexExponentsEquivAntidiag_symm_apply]
/-- `ℤ`-linear coordinate equivalence identifying $H^0(\mathbb{P}^d_{\mathbb{Z}}, \mathcal{O}(k))$
with `AntidiagIndex d k → ℤ`. -/
noncomputable def sectionCoeffLinearEquiv (d k : ℕ) :
    MvPolynomial.homogeneousSubmodule (Fin (d + 1)) ℤ k ≃ₗ[ℤ] (AntidiagIndex d k → ℤ) :=
  (antidiagMonomialBasis ℤ d k).equivFun
/-- Coordinate equivalence `MvPolynomial.homogeneousSubmodule (Fin (d + 1)) ℤ k ≃
(AntidiagIndex d k → ℤ)` extracting monomial coefficients on the degree-`k` simplex. -/
noncomputable def sectionCoeffEquiv (d k : ℕ) :
    MvPolynomial.homogeneousSubmodule (Fin (d + 1)) ℤ k ≃ (AntidiagIndex d k → ℤ) :=
  (sectionCoeffLinearEquiv d k).toEquiv
/-- `sectionCoeffLinearEquiv d k P α` extracts the polynomial coefficient `P.1.coeff α.1`. -/
theorem sectionCoeffLinearEquiv_apply (d k : ℕ)
    (P : MvPolynomial.homogeneousSubmodule (Fin (d + 1)) ℤ k) (α : AntidiagIndex d k) :
    sectionCoeffLinearEquiv d k P α = P.1.coeff α.1 := by
  rw [sectionCoeffLinearEquiv, Module.Basis.equivFun_apply, antidiagMonomialBasis,
    Module.Basis.repr_reindex, Finsupp.equivMapDomain_apply, projectiveMonomialBasis_repr_apply,
    coe_simplexExponentsEquivAntidiag_symm_apply]
/-- `(sectionCoeffEquiv d k P) α` equals the degree-`k` polynomial coefficient `P.1.coeff α.1`. -/
@[scoped simp]
theorem sectionCoeffEquiv_apply (d k : ℕ)
    (P : MvPolynomial.homogeneousSubmodule (Fin (d + 1)) ℤ k) (α : AntidiagIndex d k) :
    sectionCoeffEquiv d k P α = P.1.coeff α.1 :=
  sectionCoeffLinearEquiv_apply d k P α
/-- `sectionCoeffEquiv d k` maps `0` to `0`. -/
theorem sectionCoeffEquiv_zero (d k : ℕ) : sectionCoeffEquiv d k 0 = 0 :=
  map_zero (sectionCoeffLinearEquiv d k)
/-- `sectionCoeffEquiv d k` commutes with negation of global sections. -/
theorem sectionCoeffEquiv_neg (d k : ℕ)
    (P : MvPolynomial.homogeneousSubmodule (Fin (d + 1)) ℤ k) :
    sectionCoeffEquiv d k (-P) = -sectionCoeffEquiv d k P :=
  map_neg (sectionCoeffLinearEquiv d k) P
/-- `sectionCoeffEquiv d k` commutes with addition of global sections. -/
theorem sectionCoeffEquiv_add (d k : ℕ)
    (P Q : MvPolynomial.homogeneousSubmodule (Fin (d + 1)) ℤ k) :
    sectionCoeffEquiv d k (P + Q) = sectionCoeffEquiv d k P + sectionCoeffEquiv d k Q :=
  map_add (sectionCoeffLinearEquiv d k) P Q
/-- Inverse monomial reconstruction: `(sectionCoeffEquiv d k).symm c` expands in
`MvPolynomial (Fin (d + 1)) ℤ` as `∑ α : AntidiagIndex d k, MvPolynomial.monomial α.1 (c α)`. -/
theorem coe_sectionCoeffEquiv_symm (d k : ℕ) (c : AntidiagIndex d k → ℤ) :
    (((sectionCoeffEquiv d k).symm c :
      MvPolynomial.homogeneousSubmodule (Fin (d + 1)) ℤ k) :
      MvPolynomial (Fin (d + 1)) ℤ) =
      ∑ α : AntidiagIndex d k, MvPolynomial.monomial α.1 (c α) := by
  change (((antidiagMonomialBasis ℤ d k).equivFun.symm c :
    MvPolynomial.homogeneousSubmodule (Fin (d + 1)) ℤ k) : MvPolynomial (Fin (d + 1)) ℤ) = _
  rw [Module.Basis.equivFun_symm_apply, Submodule.coe_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [SetLike.val_smul, coe_antidiagMonomialBasis, MvPolynomial.smul_monomial, smul_eq_mul,
    mul_one]
/-- Twisted Fubini–Study $L^2$ norm $e^{-k\lambda} \lVert P_{\mathbb{C}} \rVert_{\mathrm{FS}}$ of
an integral global section $P \in H^0(\mathbb{P}^d_{\mathbb{Z}}, \mathcal{O}(k))$. -/
noncomputable def twistedSectionFSNorm (d k : ℕ) (lam : ℝ)
    (P : MvPolynomial.homogeneousSubmodule (Fin (d + 1)) ℤ k) : ℝ :=
  Real.exp (-(k : ℝ) * lam) * polyFSNorm d k (MvPolynomial.map (Int.castRingHom ℂ) P.1)
/-- Definitional unfolding of `twistedSectionFSNorm`. -/
theorem twistedSectionFSNorm_def (d k : ℕ) (lam : ℝ)
    (P : MvPolynomial.homogeneousSubmodule (Fin (d + 1)) ℤ k) :
    twistedSectionFSNorm d k lam P =
      Real.exp (-(k : ℝ) * lam) * polyFSNorm d k (MvPolynomial.map (Int.castRingHom ℂ) P.1) := rfl
/-- Twisted unit-sphere supremum norm $e^{-k\lambda} \lVert P_{\mathbb{C}} \rVert_{\sup}$ of an
integral global section $P \in H^0(\mathbb{P}^d_{\mathbb{Z}}, \mathcal{O}(k))$. -/
noncomputable def twistedSectionSupNorm (d k : ℕ) (lam : ℝ)
    (P : MvPolynomial.homogeneousSubmodule (Fin (d + 1)) ℤ k) : ℝ :=
  Real.exp (-(k : ℝ) * lam) * sphereSupNorm d (MvPolynomial.map (Int.castRingHom ℂ) P.1)
/-- Definitional unfolding of `twistedSectionSupNorm`. -/
theorem twistedSectionSupNorm_def (d k : ℕ) (lam : ℝ)
    (P : MvPolynomial.homogeneousSubmodule (Fin (d + 1)) ℤ k) :
    twistedSectionSupNorm d k lam P =
      Real.exp (-(k : ℝ) * lam) * sphereSupNorm d (MvPolynomial.map (Int.castRingHom ℂ) P.1) := rfl
/-- Diagonal toric Fubini–Study $L^2$ norm on $H^0(\mathbb{P}^d_{\mathbb{Z}}, \mathcal{O}(k))$. -/
noncomputable def toricSectionFSNorm (d k : ℕ) (μ : Fin (d + 1) → ℝ)
    (P : MvPolynomial.homogeneousSubmodule (Fin (d + 1)) ℤ k) : ℝ :=
  Real.sqrt (∑ α ∈ (Finset.univ : Finset (Fin (d + 1))).finsuppAntidiag k,
    ‖(MvPolynomial.map (Int.castRingHom ℂ) P.1).coeff α‖ ^ 2 * toricFSWeight d k μ α ^ 2)
/-- Coordinate gauge on `AntidiagIndex d k → ℤ` transporting `twistedSectionSupNorm d k lam`. -/
noncomputable def twistedSupCoordNorm (d k : ℕ) (lam : ℝ) (c : AntidiagIndex d k → ℤ) : ℝ :=
  twistedSectionSupNorm d k lam ((sectionCoeffEquiv d k).symm c)
private lemma isHomogeneous_map_intCast_complex {d k : ℕ}
    (P : MvPolynomial.homogeneousSubmodule (Fin (d + 1)) ℤ k) :
    (MvPolynomial.map (Int.castRingHom ℂ) P.1).IsHomogeneous k :=
  ((MvPolynomial.mem_homogeneousSubmodule k P.1).mp P.2).map (Int.castRingHom ℂ)
private lemma map_intCast_complex_eq_zero_iff {d : ℕ} (P : MvPolynomial (Fin (d + 1)) ℤ) :
    MvPolynomial.map (Int.castRingHom ℂ) P = 0 ↔ P = 0 := by
  constructor
  · intro h
    ext α
    have hc := congrArg (fun Q : MvPolynomial (Fin (d + 1)) ℂ ↦ Q.coeff α) h
    rw [MvPolynomial.coeff_map, eq_intCast] at hc
    change (P.coeff α : ℂ) = 0 at hc
    exact Int.cast_eq_zero.mp hc
  · rintro rfl
    exact map_zero _
private lemma norm_sq_coeff_map_intCast_complex {d : ℕ} (P : MvPolynomial (Fin (d + 1)) ℤ)
    (α : Fin (d + 1) →₀ ℕ) :
    ‖(MvPolynomial.map (Int.castRingHom ℂ) P).coeff α‖ ^ 2 = (P.coeff α : ℝ) ^ 2 := by
  rw [MvPolynomial.coeff_map, eq_intCast, Complex.norm_intCast, sq_abs]
private lemma factorial_div_eq_fubiniStudyWeight_sq (d k : ℕ) (α : Fin (d + 1) →₀ ℕ) :
    ((∏ i : Fin (d + 1), ((α i).factorial : ℝ)) / (k.factorial : ℝ)) / ((k + d).choose d : ℝ) =
      fubiniStudyWeight d k α ^ 2 := by
  have hbom : (∏ i : Fin (d + 1), ((α i).factorial : ℝ)) / (k.factorial : ℝ) =
      bombieriSqWeight d k α := by
    rw [← Nat.cast_prod]
    rfl
  rw [hbom, ← fubiniStudySqWeight_eq_bombieriSqWeight_div_choose, fubiniStudyWeight_sq]
/-- **Exact $L^2$ Section-to-Lattice Norm Bridge**: under `sectionCoeffEquiv d k`,
`twistedSectionFSNorm d k lam P` equals `l2LatticeNorm` weighted by `twistedFSWeight d k lam`. -/
theorem twistedSectionFSNorm_eq_l2LatticeNorm (d k : ℕ) (lam : ℝ)
    (P : MvPolynomial.homogeneousSubmodule (Fin (d + 1)) ℤ k) :
    twistedSectionFSNorm d k lam P =
      l2LatticeNorm (fun α : AntidiagIndex d k ↦ twistedFSWeight d k lam α.1)
        (sectionCoeffEquiv d k P) := by
  have huntwist : polyFSNorm d k (MvPolynomial.map (Int.castRingHom ℂ) P.1) =
      l2LatticeNorm (fun α : AntidiagIndex d k ↦ fubiniStudyWeight d k α.1)
        (sectionCoeffEquiv d k P) := by
    rw [← Real.sqrt_sq (polyFSNorm_nonneg d k _), l2LatticeNorm_def]
    congr 1
    simp_rw [sectionCoeffEquiv_apply]
    rw [polyFSNorm_sq, polyBombieriNorm_sq, Finset.sum_div,
      sum_antidiagIndex d k (fun α ↦ ((P.1.coeff α : ℝ) * fubiniStudyWeight d k α) ^ 2)]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [norm_sq_coeff_map_intCast_complex, mul_div_assoc, factorial_div_eq_fubiniStudyWeight_sq,
      mul_pow]
  have hw_eq : (fun α : AntidiagIndex d k ↦ twistedFSWeight d k lam α.1) =
      fun α : AntidiagIndex d k ↦ Real.exp (-(k : ℝ) * lam) * fubiniStudyWeight d k α.1 := by
    ext α
    have hadd := twistedFSWeight_add_twist d k lam 0 α.1
    rwa [add_zero, twistedFSWeight_zero_twist] at hadd
  rw [twistedSectionFSNorm_def, huntwist, hw_eq, l2LatticeNorm_scale_weight (Real.exp_pos _).le]
/-- **Exact Toric $L^2$ Section-to-Lattice Norm Bridge**: `toricSectionFSNorm d k μ P` equals
`l2LatticeNorm` weighted by `toricFSWeight d k μ`. -/
theorem toricSectionFSNorm_eq_l2LatticeNorm (d k : ℕ) (μ : Fin (d + 1) → ℝ)
    (P : MvPolynomial.homogeneousSubmodule (Fin (d + 1)) ℤ k) :
    toricSectionFSNorm d k μ P =
      l2LatticeNorm (fun α : AntidiagIndex d k ↦ toricFSWeight d k μ α.1)
        (sectionCoeffEquiv d k P) := by
  rw [toricSectionFSNorm, l2LatticeNorm_def]
  congr 1
  simp_rw [sectionCoeffEquiv_apply, mul_pow, norm_sq_coeff_map_intCast_complex]
  exact (sum_antidiagIndex d k
    (fun α ↦ (P.1.coeff α : ℝ) ^ 2 * toricFSWeight d k μ α ^ 2)).symm
/-- Uniform toric weights `fun _ ↦ lam` specialize `toricSectionFSNorm` to
`twistedSectionFSNorm d k lam`. -/
theorem toricSectionFSNorm_const_eq_twistedSectionFSNorm (d k : ℕ) (lam : ℝ)
    (P : MvPolynomial.homogeneousSubmodule (Fin (d + 1)) ℤ k) :
    toricSectionFSNorm d k (fun _ ↦ lam) P = twistedSectionFSNorm d k lam P := by
  rw [toricSectionFSNorm_eq_l2LatticeNorm, twistedSectionFSNorm_eq_l2LatticeNorm]
  have hw : (fun α : AntidiagIndex d k ↦ toricFSWeight d k (fun _ ↦ lam) α.1) =
      fun α : AntidiagIndex d k ↦ twistedFSWeight d k lam α.1 := by
    ext α
    exact toricFSWeight_const_eq_twistedFSWeight lam α.2
  rw [hw]
/-- `twistedSectionFSNorm` vanishes on `0`. -/
@[scoped simp]
theorem twistedSectionFSNorm_zero (d k : ℕ) (lam : ℝ) : twistedSectionFSNorm d k lam 0 = 0 := by
  rw [twistedSectionFSNorm_def, Submodule.coe_zero, map_zero, polyFSNorm_zero, mul_zero]
/-- `twistedSectionFSNorm` is invariant under negation of sections. -/
@[scoped simp]
theorem twistedSectionFSNorm_neg (d k : ℕ) (lam : ℝ)
    (P : MvPolynomial.homogeneousSubmodule (Fin (d + 1)) ℤ k) :
    twistedSectionFSNorm d k lam (-P) = twistedSectionFSNorm d k lam P := by
  rw [twistedSectionFSNorm_def, twistedSectionFSNorm_def, Submodule.coe_neg, map_neg,
    polyFSNorm_neg]
/-- Nonnegativity of `twistedSectionFSNorm`. -/
theorem twistedSectionFSNorm_nonneg (d k : ℕ) (lam : ℝ)
    (P : MvPolynomial.homogeneousSubmodule (Fin (d + 1)) ℤ k) :
    0 ≤ twistedSectionFSNorm d k lam P :=
  mul_nonneg (Real.exp_pos _).le (polyFSNorm_nonneg d k _)
/-- `twistedSectionSupNorm` vanishes on `0`. -/
@[scoped simp]
theorem twistedSectionSupNorm_zero (d k : ℕ) (lam : ℝ) : twistedSectionSupNorm d k lam 0 = 0 := by
  rw [twistedSectionSupNorm_def, Submodule.coe_zero, map_zero, sphereSupNorm_zero, mul_zero]
/-- `twistedSectionSupNorm` is invariant under negation of sections. -/
@[scoped simp]
theorem twistedSectionSupNorm_neg (d k : ℕ) (lam : ℝ)
    (P : MvPolynomial.homogeneousSubmodule (Fin (d + 1)) ℤ k) :
    twistedSectionSupNorm d k lam (-P) = twistedSectionSupNorm d k lam P := by
  rw [twistedSectionSupNorm_def, twistedSectionSupNorm_def, Submodule.coe_neg, map_neg,
    sphereSupNorm_neg]
/-- Nonnegativity of `twistedSectionSupNorm`. -/
theorem twistedSectionSupNorm_nonneg (d k : ℕ) (lam : ℝ)
    (P : MvPolynomial.homogeneousSubmodule (Fin (d + 1)) ℤ k) :
    0 ≤ twistedSectionSupNorm d k lam P :=
  mul_nonneg (Real.exp_pos _).le (sphereSupNorm_nonneg d _)
/-- `toricSectionFSNorm` vanishes on `0`. -/
@[scoped simp]
theorem toricSectionFSNorm_zero (d k : ℕ) (μ : Fin (d + 1) → ℝ) :
    toricSectionFSNorm d k μ 0 = 0 := by
  rw [toricSectionFSNorm_eq_l2LatticeNorm, sectionCoeffEquiv_zero, l2LatticeNorm_zero]
/-- `toricSectionFSNorm` is invariant under negation of sections. -/
@[scoped simp]
theorem toricSectionFSNorm_neg (d k : ℕ) (μ : Fin (d + 1) → ℝ)
    (P : MvPolynomial.homogeneousSubmodule (Fin (d + 1)) ℤ k) :
    toricSectionFSNorm d k μ (-P) = toricSectionFSNorm d k μ P := by
  rw [toricSectionFSNorm_eq_l2LatticeNorm, toricSectionFSNorm_eq_l2LatticeNorm,
    sectionCoeffEquiv_neg, l2LatticeNorm_neg]
/-- Nonnegativity of `toricSectionFSNorm`. -/
theorem toricSectionFSNorm_nonneg (d k : ℕ) (μ : Fin (d + 1) → ℝ)
    (P : MvPolynomial.homogeneousSubmodule (Fin (d + 1)) ℤ k) :
    0 ≤ toricSectionFSNorm d k μ P :=
  Real.sqrt_nonneg _
/-- Multiplicative rescaling of `twistedSectionFSNorm` under addition of metric twists. -/
theorem twistedSectionFSNorm_add_twist (d k : ℕ) (lam₁ lam₂ : ℝ)
    (P : MvPolynomial.homogeneousSubmodule (Fin (d + 1)) ℤ k) :
    twistedSectionFSNorm d k (lam₁ + lam₂) P =
      Real.exp (-(k : ℝ) * lam₁) * twistedSectionFSNorm d k lam₂ P := by
  rw [twistedSectionFSNorm_def, twistedSectionFSNorm_def,
    show -(k : ℝ) * (lam₁ + lam₂) = -(k : ℝ) * lam₁ + -(k : ℝ) * lam₂ by ring,
    Real.exp_add, mul_assoc]
/-- Multiplicative rescaling of `twistedSectionSupNorm` under addition of metric twists. -/
theorem twistedSectionSupNorm_add_twist (d k : ℕ) (lam₁ lam₂ : ℝ)
    (P : MvPolynomial.homogeneousSubmodule (Fin (d + 1)) ℤ k) :
    twistedSectionSupNorm d k (lam₁ + lam₂) P =
      Real.exp (-(k : ℝ) * lam₁) * twistedSectionSupNorm d k lam₂ P := by
  rw [twistedSectionSupNorm_def, twistedSectionSupNorm_def,
    show -(k : ℝ) * (lam₁ + lam₂) = -(k : ℝ) * lam₁ + -(k : ℝ) * lam₂ by ring,
    Real.exp_add, mul_assoc]
/-- Nondegeneracy of `twistedSectionFSNorm` on $H^0(\mathbb{P}^d_{\mathbb{Z}}, \mathcal{O}(k))$. -/
theorem twistedSectionFSNorm_eq_zero_iff (d k : ℕ) (lam : ℝ)
    (P : MvPolynomial.homogeneousSubmodule (Fin (d + 1)) ℤ k) :
    twistedSectionFSNorm d k lam P = 0 ↔ P = 0 := by
  rw [twistedSectionFSNorm_def, mul_eq_zero_iff_left (Real.exp_pos _).ne',
    polyFSNorm_eq_zero_iff_of_isHomogeneous (isHomogeneous_map_intCast_complex P),
    map_intCast_complex_eq_zero_iff, Subtype.ext_iff, Submodule.coe_zero]
/-- Nondegeneracy of `twistedSectionSupNorm` on $H^0(\mathbb{P}^d_{\mathbb{Z}}, \mathcal{O}(k))$. -/
theorem twistedSectionSupNorm_eq_zero_iff (d k : ℕ) (lam : ℝ)
    (P : MvPolynomial.homogeneousSubmodule (Fin (d + 1)) ℤ k) :
    twistedSectionSupNorm d k lam P = 0 ↔ P = 0 := by
  rw [twistedSectionSupNorm_def, mul_eq_zero_iff_left (Real.exp_pos _).ne',
    sphereSupNorm_eq_zero_iff_of_isHomogeneous (isHomogeneous_map_intCast_complex P),
    map_intCast_complex_eq_zero_iff, Subtype.ext_iff, Submodule.coe_zero]
/-- **Gromov–Bernstein Two-Sided Section Norm Sandwich**:
`√(choose(k + d, d))⁻¹ * twistedSectionFSNorm ≤ twistedSectionSupNorm ≤
√(choose(k + d, d)) * twistedSectionFSNorm`. -/
theorem twistedSectionSupNorm_bounds (d k : ℕ) (lam : ℝ)
    (P : MvPolynomial.homogeneousSubmodule (Fin (d + 1)) ℤ k) :
    (Real.sqrt ((k + d).choose d : ℝ))⁻¹ * twistedSectionFSNorm d k lam P ≤
        twistedSectionSupNorm d k lam P ∧
      twistedSectionSupNorm d k lam P ≤
        Real.sqrt ((k + d).choose d : ℝ) * twistedSectionFSNorm d k lam P := by
  obtain ⟨hlo, hup⟩ :=
    polyFSNorm_div_sqrt_choose_le_and_le_sqrt_choose_mul (isHomogeneous_map_intCast_complex P)
  have hexp_nn : 0 ≤ Real.exp (-(k : ℝ) * lam) := (Real.exp_pos _).le
  refine ⟨?_, ?_⟩
  · rw [twistedSectionFSNorm_def, twistedSectionSupNorm_def, ← mul_left_comm]
    rw [div_eq_inv_mul] at hlo
    exact mul_le_mul_of_nonneg_left hlo hexp_nn
  · rw [twistedSectionFSNorm_def, twistedSectionSupNorm_def, ← mul_left_comm]
    exact mul_le_mul_of_nonneg_left hup hexp_nn
/-- Evaluating `twistedSupCoordNorm` on `sectionCoeffEquiv d k P` recovers
`twistedSectionSupNorm d k lam P`. -/
theorem twistedSupCoordNorm_apply_sectionCoeffEquiv (d k : ℕ) (lam : ℝ)
    (P : MvPolynomial.homogeneousSubmodule (Fin (d + 1)) ℤ k) :
    twistedSupCoordNorm d k lam (sectionCoeffEquiv d k P) = twistedSectionSupNorm d k lam P := by
  rw [twistedSupCoordNorm, Equiv.symm_apply_apply]
/-- Two-sided Gromov–Bernstein comparison on coordinate vectors `c : AntidiagIndex d k → ℤ`. -/
theorem twistedSupCoordNorm_bounds (d k : ℕ) (lam : ℝ) (c : AntidiagIndex d k → ℤ) :
    (Real.sqrt ((k + d).choose d : ℝ))⁻¹ *
          l2LatticeNorm (fun α : AntidiagIndex d k ↦ twistedFSWeight d k lam α.1) c ≤
        twistedSupCoordNorm d k lam c ∧
      twistedSupCoordNorm d k lam c ≤
        Real.sqrt ((k + d).choose d : ℝ) *
          l2LatticeNorm (fun α : AntidiagIndex d k ↦ twistedFSWeight d k lam α.1) c := by
  have hb := twistedSectionSupNorm_bounds d k lam ((sectionCoeffEquiv d k).symm c)
  rwa [twistedSectionFSNorm_eq_l2LatticeNorm, Equiv.apply_symm_apply, ← twistedSupCoordNorm] at hb
/-- Logarithmic Gromov–Bernstein bound for nonzero integral global sections. -/
theorem abs_log_twistedSectionSupNorm_sub_twistedSectionFSNorm_le (d k : ℕ) (lam : ℝ)
    {P : MvPolynomial.homogeneousSubmodule (Fin (d + 1)) ℤ k} (hP0 : P ≠ 0) :
    |Real.log (twistedSectionSupNorm d k lam P) - Real.log (twistedSectionFSNorm d k lam P)| ≤
      (1 / 2 : ℝ) * Real.log ((k + d).choose d : ℝ) := by
  have hP1 : P.1 ≠ 0 := fun h ↦ hP0 (Subtype.ext h)
  have hPC0 : MvPolynomial.map (Int.castRingHom ℂ) P.1 ≠ 0 :=
    fun h ↦ hP1 ((map_intCast_complex_eq_zero_iff P.1).mp h)
  have hhom := isHomogeneous_map_intCast_complex P
  have hsup_ne : sphereSupNorm d (MvPolynomial.map (Int.castRingHom ℂ) P.1) ≠ 0 :=
    fun h ↦ hPC0 ((sphereSupNorm_eq_zero_iff_of_isHomogeneous hhom).mp h)
  have hfs_ne : polyFSNorm d k (MvPolynomial.map (Int.castRingHom ℂ) P.1) ≠ 0 :=
    fun h ↦ hPC0 ((polyFSNorm_eq_zero_iff_of_isHomogeneous hhom).mp h)
  rw [twistedSectionSupNorm_def, twistedSectionFSNorm_def,
    Real.log_mul (Real.exp_pos _).ne' hsup_ne, Real.log_mul (Real.exp_pos _).ne' hfs_ne,
    add_sub_add_left_eq_sub]
  exact abs_log_sphereSupNorm_sub_log_polyFSNorm_le hhom hPC0
/-- Finite set $\{P \in H^0(\mathbb{P}^d_{\mathbb{Z}}, \mathcal{O}(k)) \mid
e^{-k\lambda}\lVert P_{\mathbb{C}} \rVert_{\sup} \le 1\}$ of supremum-small integral sections. -/
noncomputable def ampleSupSmallSections (d k : ℕ) (lam : ℝ) :
    Finset (MvPolynomial.homogeneousSubmodule (Fin (d + 1)) ℤ k) :=
  (distortedBallFinset (fun α : AntidiagIndex d k ↦ twistedFSWeight d k lam α.1)
    (twistedSupCoordNorm d k lam) (Real.sqrt ((k + d).choose d : ℝ))⁻¹ 1).map
    (sectionCoeffEquiv d k).symm.toEmbedding
/-- Finite set $\{P \in H^0(\mathbb{P}^d_{\mathbb{Z}}, \mathcal{O}(k)) \mid
e^{-k\lambda}\lVert P_{\mathbb{C}} \rVert_{\mathrm{FS}} \le 1\}$ of $L^2$-small sections. -/
noncomputable def ampleL2SmallSections (d k : ℕ) (lam : ℝ) :
    Finset (MvPolynomial.homogeneousSubmodule (Fin (d + 1)) ℤ k) :=
  (distortedBallFinset (fun α : AntidiagIndex d k ↦ twistedFSWeight d k lam α.1)
    (l2LatticeNorm (fun α : AntidiagIndex d k ↦ twistedFSWeight d k lam α.1)) 1 1).map
    (sectionCoeffEquiv d k).symm.toEmbedding
/-- Finite set $\{P \in H^0(\mathbb{P}^d_{\mathbb{Z}}, \mathcal{O}(k)) \mid
\lVert P \rVert_{\mathrm{tor}, \mu} \le 1\}$ of toric $L^2$-small integral sections. -/
noncomputable def toricL2SmallSections (d k : ℕ) (μ : Fin (d + 1) → ℝ) :
    Finset (MvPolynomial.homogeneousSubmodule (Fin (d + 1)) ℤ k) :=
  (distortedBallFinset (fun α : AntidiagIndex d k ↦ toricFSWeight d k μ α.1)
    (l2LatticeNorm (fun α : AntidiagIndex d k ↦ toricFSWeight d k μ α.1)) 1 1).map
    (sectionCoeffEquiv d k).symm.toEmbedding
/-- Cardinality of `ampleSupSmallSections d k lam` matches `distortedBallFinset`. -/
theorem card_ampleSupSmallSections_eq_distortedBall (d k : ℕ) (lam : ℝ) :
    (ampleSupSmallSections d k lam).card =
      (distortedBallFinset (fun α : AntidiagIndex d k ↦ twistedFSWeight d k lam α.1)
        (twistedSupCoordNorm d k lam) (Real.sqrt ((k + d).choose d : ℝ))⁻¹ 1).card :=
  Finset.card_map _
/-- Cardinality of `ampleL2SmallSections d k lam` matches `distortedBallFinset`. -/
theorem card_ampleL2SmallSections_eq_distortedBall (d k : ℕ) (lam : ℝ) :
    (ampleL2SmallSections d k lam).card =
      (distortedBallFinset (fun α : AntidiagIndex d k ↦ twistedFSWeight d k lam α.1)
        (l2LatticeNorm (fun α : AntidiagIndex d k ↦ twistedFSWeight d k lam α.1)) 1 1).card :=
  Finset.card_map _
/-- Cardinality of `toricL2SmallSections d k μ` matches `distortedBallFinset`. -/
theorem card_toricL2SmallSections_eq_distortedBall (d k : ℕ) (μ : Fin (d + 1) → ℝ) :
    (toricL2SmallSections d k μ).card =
      (distortedBallFinset (fun α : AntidiagIndex d k ↦ toricFSWeight d k μ α.1)
        (l2LatticeNorm (fun α : AntidiagIndex d k ↦ toricFSWeight d k μ α.1)) 1 1).card :=
  Finset.card_map _
/-- **Exact Membership Characterization for Supremum-Small Integral Global Sections**. -/
theorem mem_ampleSupSmallSections_iff (d k : ℕ) (lam : ℝ)
    (P : MvPolynomial.homogeneousSubmodule (Fin (d + 1)) ℤ k) :
    P ∈ ampleSupSmallSections d k lam ↔ twistedSectionSupNorm d k lam P ≤ 1 := by
  have hw : ∀ α : AntidiagIndex d k, 0 < twistedFSWeight d k lam α.1 :=
    fun α ↦ twistedFSWeight_pos d k lam α.1
  have hc₁ : 0 < (Real.sqrt ((k + d).choose d : ℝ))⁻¹ :=
    inv_pos.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (multinomialFactorialProd_choose_pos d k)))
  have hlo : ∀ c : AntidiagIndex d k → ℤ,
      (Real.sqrt ((k + d).choose d : ℝ))⁻¹ *
        l2LatticeNorm (fun α : AntidiagIndex d k ↦ twistedFSWeight d k lam α.1) c ≤
        twistedSupCoordNorm d k lam c := fun c ↦ (twistedSupCoordNorm_bounds d k lam c).1
  rw [ampleSupSmallSections, Finset.mem_map_equiv, Equiv.symm_symm,
    distortedBallFinset_mem_iff hw hc₁ hlo 1 (sectionCoeffEquiv d k P),
    twistedSupCoordNorm_apply_sectionCoeffEquiv]
/-- **Exact Membership Characterization for $L^2$-Small Integral Global Sections**. -/
theorem mem_ampleL2SmallSections_iff (d k : ℕ) (lam : ℝ)
    (P : MvPolynomial.homogeneousSubmodule (Fin (d + 1)) ℤ k) :
    P ∈ ampleL2SmallSections d k lam ↔ twistedSectionFSNorm d k lam P ≤ 1 := by
  have hw : ∀ α : AntidiagIndex d k, 0 < twistedFSWeight d k lam α.1 :=
    fun α ↦ twistedFSWeight_pos d k lam α.1
  have hlo : ∀ c : AntidiagIndex d k → ℤ,
      (1 : ℝ) * l2LatticeNorm (fun α : AntidiagIndex d k ↦ twistedFSWeight d k lam α.1) c ≤
        l2LatticeNorm (fun α : AntidiagIndex d k ↦ twistedFSWeight d k lam α.1) c := fun _ ↦ by simp
  rw [ampleL2SmallSections, Finset.mem_map_equiv, Equiv.symm_symm,
    distortedBallFinset_mem_iff hw zero_lt_one hlo 1 (sectionCoeffEquiv d k P),
    ← twistedSectionFSNorm_eq_l2LatticeNorm]
/-- **Exact Membership Characterization for Toric $L^2$-Small Integral Global Sections**. -/
theorem mem_toricL2SmallSections_iff (d k : ℕ) (μ : Fin (d + 1) → ℝ)
    (P : MvPolynomial.homogeneousSubmodule (Fin (d + 1)) ℤ k) :
    P ∈ toricL2SmallSections d k μ ↔ toricSectionFSNorm d k μ P ≤ 1 := by
  have hw : ∀ α : AntidiagIndex d k, 0 < toricFSWeight d k μ α.1 :=
    fun α ↦ toricFSWeight_pos d k μ α.1
  have hlo : ∀ c : AntidiagIndex d k → ℤ,
      (1 : ℝ) * l2LatticeNorm (fun α : AntidiagIndex d k ↦ toricFSWeight d k μ α.1) c ≤
        l2LatticeNorm (fun α : AntidiagIndex d k ↦ toricFSWeight d k μ α.1) c := fun _ ↦ by simp
  rw [toricL2SmallSections, Finset.mem_map_equiv, Equiv.symm_symm,
    distortedBallFinset_mem_iff hw zero_lt_one hlo 1 (sectionCoeffEquiv d k P),
    ← toricSectionFSNorm_eq_l2LatticeNorm]
/-- Uniform toric weights `fun _ ↦ lam` specialize `toricL2SmallSections` to
`ampleL2SmallSections d k lam`. -/
@[scoped simp]
theorem toricL2SmallSections_const (d k : ℕ) (lam : ℝ) :
    toricL2SmallSections d k (fun _ ↦ lam) = ampleL2SmallSections d k lam := by
  ext P
  rw [mem_toricL2SmallSections_iff, mem_ampleL2SmallSections_iff,
    toricSectionFSNorm_const_eq_twistedSectionFSNorm]
/-- `0` always belongs to `ampleSupSmallSections d k lam`. -/
theorem zero_mem_ampleSupSmallSections (d k : ℕ) (lam : ℝ) :
    (0 : MvPolynomial.homogeneousSubmodule (Fin (d + 1)) ℤ k) ∈ ampleSupSmallSections d k lam := by
  rw [mem_ampleSupSmallSections_iff, twistedSectionSupNorm_zero]
  exact zero_le_one
/-- `0` always belongs to `ampleL2SmallSections d k lam`. -/
theorem zero_mem_ampleL2SmallSections (d k : ℕ) (lam : ℝ) :
    (0 : MvPolynomial.homogeneousSubmodule (Fin (d + 1)) ℤ k) ∈ ampleL2SmallSections d k lam := by
  rw [mem_ampleL2SmallSections_iff, twistedSectionFSNorm_zero]
  exact zero_le_one
/-- `0` always belongs to `toricL2SmallSections d k μ`. -/
theorem zero_mem_toricL2SmallSections (d k : ℕ) (μ : Fin (d + 1) → ℝ) :
    (0 : MvPolynomial.homogeneousSubmodule (Fin (d + 1)) ℤ k) ∈ toricL2SmallSections d k μ := by
  rw [mem_toricL2SmallSections_iff, toricSectionFSNorm_zero]
  exact zero_le_one
/-- Symmetry of `ampleSupSmallSections` under negation of sections. -/
theorem neg_mem_ampleSupSmallSections_iff (d k : ℕ) (lam : ℝ)
    (P : MvPolynomial.homogeneousSubmodule (Fin (d + 1)) ℤ k) :
    -P ∈ ampleSupSmallSections d k lam ↔ P ∈ ampleSupSmallSections d k lam := by
  rw [mem_ampleSupSmallSections_iff, mem_ampleSupSmallSections_iff, twistedSectionSupNorm_neg]
/-- Symmetry of `ampleL2SmallSections` under negation of sections. -/
theorem neg_mem_ampleL2SmallSections_iff (d k : ℕ) (lam : ℝ)
    (P : MvPolynomial.homogeneousSubmodule (Fin (d + 1)) ℤ k) :
    -P ∈ ampleL2SmallSections d k lam ↔ P ∈ ampleL2SmallSections d k lam := by
  rw [mem_ampleL2SmallSections_iff, mem_ampleL2SmallSections_iff, twistedSectionFSNorm_neg]
/-- `1 ≤ (ampleSupSmallSections d k lam).card` for all `d, k, lam`. -/
theorem one_le_card_ampleSupSmallSections (d k : ℕ) (lam : ℝ) :
    1 ≤ (ampleSupSmallSections d k lam).card :=
  Finset.card_pos.mpr ⟨0, zero_mem_ampleSupSmallSections d k lam⟩
/-- `1 ≤ (ampleL2SmallSections d k lam).card` for all `d, k, lam`. -/
theorem one_le_card_ampleL2SmallSections (d k : ℕ) (lam : ℝ) :
    1 ≤ (ampleL2SmallSections d k lam).card :=
  Finset.card_pos.mpr ⟨0, zero_mem_ampleL2SmallSections d k lam⟩
/-- `1 ≤ (toricL2SmallSections d k μ).card` for all `d, k, μ`. -/
theorem one_le_card_toricL2SmallSections (d k : ℕ) (μ : Fin (d + 1) → ℝ) :
    1 ≤ (toricL2SmallSections d k μ).card :=
  Finset.card_pos.mpr ⟨0, zero_mem_toricL2SmallSections d k μ⟩
/-- Nonnegativity of `Real.log ((ampleSupSmallSections d k lam).card : ℝ)`. -/
theorem log_card_ampleSupSmallSections_nonneg (d k : ℕ) (lam : ℝ) :
    0 ≤ Real.log ((ampleSupSmallSections d k lam).card : ℝ) :=
  Real.log_nonneg (by exact_mod_cast one_le_card_ampleSupSmallSections d k lam)
/-- Nonnegativity of `Real.log ((ampleL2SmallSections d k lam).card : ℝ)`. -/
theorem log_card_ampleL2SmallSections_nonneg (d k : ℕ) (lam : ℝ) :
    0 ≤ Real.log ((ampleL2SmallSections d k lam).card : ℝ) :=
  Real.log_nonneg (by exact_mod_cast one_le_card_ampleL2SmallSections d k lam)
/-- Monotonicity of `ampleSupSmallSections` under `lam₁ ≤ lam₂`. -/
theorem ampleSupSmallSections_mono_twist (d k : ℕ) {lam₁ lam₂ : ℝ} (hlam : lam₁ ≤ lam₂) :
    ampleSupSmallSections d k lam₁ ⊆ ampleSupSmallSections d k lam₂ := by
  intro P hP
  rw [mem_ampleSupSmallSections_iff] at hP ⊢
  refine le_trans ?_ hP
  rw [twistedSectionSupNorm_def, twistedSectionSupNorm_def]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (sphereSupNorm_nonneg d _)
  nlinarith [Nat.cast_nonneg (α := ℝ) k]
/-- Monotonicity of `ampleL2SmallSections` under `lam₁ ≤ lam₂`. -/
theorem ampleL2SmallSections_mono_twist (d k : ℕ) {lam₁ lam₂ : ℝ} (hlam : lam₁ ≤ lam₂) :
    ampleL2SmallSections d k lam₁ ⊆ ampleL2SmallSections d k lam₂ := by
  intro P hP
  rw [mem_ampleL2SmallSections_iff] at hP ⊢
  refine le_trans ?_ hP
  rw [twistedSectionFSNorm_def, twistedSectionFSNorm_def]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (polyFSNorm_nonneg d k _)
  nlinarith [Nat.cast_nonneg (α := ℝ) k]

end IntegralSectionNormsAndFinsets

/-! ### Subsection 3. Master Gillet–Soulé & Zhang Arithmetic Hilbert–Samuel Theorem -/

section MasterGilletSouleTheorem
private lemma sqrt_choose_bounds (d k : ℕ) :
    1 ≤ Real.sqrt ((k + d).choose d : ℝ) ∧
      Real.sqrt ((k + d).choose d : ℝ) ≤ ((k : ℝ) + 1) ^ d := by
  have h1 : (1 : ℝ) ≤ ((k + d).choose d : ℝ) := by
    exact_mod_cast multinomialFactorialProd_choose_pos d k
  have hsq : ((k + d).choose d : ℝ) ≤ ((k + d).choose d : ℝ) ^ 2 := by nlinarith
  have hle_self : Real.sqrt ((k + d).choose d : ℝ) ≤ ((k + d).choose d : ℝ) :=
    (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by linarith))
  have hpow : ((k + d).choose d : ℝ) ≤ ((k : ℝ) + 1) ^ d := by
    exact_mod_cast multinomialFactorialProd_choose_le_pow d k
  exact ⟨Real.one_le_sqrt.mpr h1, hle_self.trans hpow⟩
private lemma inv_choose_le_inv_sqrt_card (d k : ℕ) :
    1 / ((k + d).choose d : ℝ) ≤
      1 / ((1 : ℝ) * Real.sqrt (Fintype.card (AntidiagIndex d k) : ℝ)) := by
  rw [one_mul, card_antidiagIndex]
  have h1 : (1 : ℝ) ≤ ((k + d).choose d : ℝ) := by
    exact_mod_cast multinomialFactorialProd_choose_pos d k
  have hsq : ((k + d).choose d : ℝ) ≤ ((k + d).choose d : ℝ) ^ 2 := by nlinarith
  have hsqrt_le : Real.sqrt ((k + d).choose d : ℝ) ≤ ((k + d).choose d : ℝ) :=
    (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by linarith))
  exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one h1)) hsqrt_le
/-- **Finite-Degree Quantitative Log-Cardinality Sandwich for Supremum-Small Sections**. -/
theorem logCard_ampleSupSmallSections_bounds {d k : ℕ} {lam : ℝ}
    (hw_small : ∀ α ∈ (Finset.univ : Finset (Fin (d + 1))).finsuppAntidiag k,
      twistedFSWeight d k lam α ≤ 1 / ((k + d).choose d : ℝ)) :
    fubiniStudyArithChi d k lam - ((k + d).choose d : ℝ) * Real.log ((k + d).choose d : ℝ) ≤
        Real.log ((ampleSupSmallSections d k lam).card : ℝ) ∧
      Real.log ((ampleSupSmallSections d k lam).card : ℝ) ≤
        fubiniStudyArithChi d k lam +
          ((k + d).choose d : ℝ) * Real.log (3 * Real.sqrt ((k + d).choose d : ℝ)) := by
  have hc₂_ge1 : 1 ≤ Real.sqrt ((k + d).choose d : ℝ) := (sqrt_choose_bounds d k).1
  have hc₂ : 0 < Real.sqrt ((k + d).choose d : ℝ) := lt_of_lt_of_le zero_lt_one hc₂_ge1
  have hprod_eq :
      Real.sqrt ((k + d).choose d : ℝ) * Real.sqrt (Fintype.card (AntidiagIndex d k) : ℝ) =
        ((k + d).choose d : ℝ) := by
    rw [card_antidiagIndex, Real.mul_self_sqrt (Nat.cast_nonneg _)]
  have hc₁₂ : (Real.sqrt ((k + d).choose d : ℝ))⁻¹ ≤
      Real.sqrt ((k + d).choose d : ℝ) * Real.sqrt (Fintype.card (AntidiagIndex d k) : ℝ) := by
    rw [hprod_eq]
    have h1 : (1 : ℝ) ≤ ((k + d).choose d : ℝ) := by
      exact_mod_cast multinomialFactorialProd_choose_pos d k
    exact (inv_le_one_of_one_le₀ hc₂_ge1).trans h1
  have hw : ∀ α : AntidiagIndex d k,
      0 < twistedFSWeight d k lam α.1 ∧
        twistedFSWeight d k lam α.1 ≤
          1 / (Real.sqrt ((k + d).choose d : ℝ) *
            Real.sqrt (Fintype.card (AntidiagIndex d k) : ℝ)) := by
    intro α
    refine ⟨twistedFSWeight_pos d k lam α.1, ?_⟩
    rw [hprod_eq]
    exact hw_small α.1 α.2
  have hbds := @distortedBallFinset_log_card_bounds (AntidiagIndex d k) _
    (antidiagIndex_nonempty d k) (fun α : AntidiagIndex d k ↦ twistedFSWeight d k lam α.1)
    (twistedSupCoordNorm d k lam) (Real.sqrt ((k + d).choose d : ℝ))⁻¹
    (Real.sqrt ((k + d).choose d : ℝ)) 1 (inv_pos.mpr hc₂) hc₂ hc₁₂ hw
    (twistedSupCoordNorm_bounds d k lam)
  rw [← card_ampleSupSmallSections_eq_distortedBall, ← fubiniStudyArithChi_eq_covolLog,
    hprod_eq, card_antidiagIndex, one_div, Real.log_inv, mul_neg, ← sub_eq_add_neg,
    mul_one, div_inv_eq_mul] at hbds
  exact hbds
/-- **Finite-Degree Quantitative Log-Cardinality Sandwich for $L^2$-Small Sections**. -/
theorem logCard_ampleL2SmallSections_bounds {d k : ℕ} {lam : ℝ}
    (hw_small : ∀ α ∈ (Finset.univ : Finset (Fin (d + 1))).finsuppAntidiag k,
      twistedFSWeight d k lam α ≤ 1 / Real.sqrt ((k + d).choose d : ℝ)) :
    fubiniStudyArithChi d k lam -
          (1 / 2 : ℝ) * ((k + d).choose d : ℝ) * Real.log ((k + d).choose d : ℝ) ≤
        Real.log ((ampleL2SmallSections d k lam).card : ℝ) ∧
      Real.log ((ampleL2SmallSections d k lam).card : ℝ) ≤
        fubiniStudyArithChi d k lam + ((k + d).choose d : ℝ) * Real.log 3 := by
  have hc₁₂ : (1 : ℝ) ≤ 1 * Real.sqrt (Fintype.card (AntidiagIndex d k) : ℝ) := by
    rw [one_mul, card_antidiagIndex]
    exact (sqrt_choose_bounds d k).1
  have hw : ∀ α : AntidiagIndex d k,
      0 < twistedFSWeight d k lam α.1 ∧
        twistedFSWeight d k lam α.1 ≤
          1 / ((1 : ℝ) * Real.sqrt (Fintype.card (AntidiagIndex d k) : ℝ)) := by
    intro α
    refine ⟨twistedFSWeight_pos d k lam α.1, ?_⟩
    rw [one_mul, card_antidiagIndex]
    exact hw_small α.1 α.2
  have hN : ∀ c : AntidiagIndex d k → ℤ,
      (1 : ℝ) * l2LatticeNorm (fun α : AntidiagIndex d k ↦ twistedFSWeight d k lam α.1) c ≤
        l2LatticeNorm (fun α : AntidiagIndex d k ↦ twistedFSWeight d k lam α.1) c ∧
      l2LatticeNorm (fun α : AntidiagIndex d k ↦ twistedFSWeight d k lam α.1) c ≤
        (1 : ℝ) * l2LatticeNorm (fun α : AntidiagIndex d k ↦ twistedFSWeight d k lam α.1) c :=
    fun _ ↦ by simp
  have hbds := @distortedBallFinset_log_card_bounds (AntidiagIndex d k) _
    (antidiagIndex_nonempty d k) (fun α : AntidiagIndex d k ↦ twistedFSWeight d k lam α.1)
    (l2LatticeNorm (fun α : AntidiagIndex d k ↦ twistedFSWeight d k lam α.1))
    1 1 1 zero_lt_one zero_lt_one hc₁₂ hw hN
  rw [← card_ampleL2SmallSections_eq_distortedBall, ← fubiniStudyArithChi_eq_covolLog,
    card_antidiagIndex, one_mul, one_div, Real.log_inv, Real.log_sqrt (Nat.cast_nonneg _),
    mul_one, div_one] at hbds
  exact ⟨by linarith [hbds.1], hbds.2⟩
/-- **Master Gillet–Soulé & Zhang Arithmetic Hilbert–Samuel Theorem (Supremum Norm)**: for EVERY
dimension `d : ℕ` and EVERY ample twist `0 < lam`, `hilbertSamuelRatio` of
`Real.log ((ampleSupSmallSections d k lam).card : ℝ)` converges to
`arithVol (projectiveArithDeg (d + 1) 0) (d + 1) (fsArithHyperplane d lam)`. -/
theorem tendsto_ampleSupSmallSections_arithVol (d : ℕ) {lam : ℝ} (hlam : 0 < lam) :
    Tendsto
      (hilbertSamuelRatio d (fun k ↦ Real.log ((ampleSupSmallSections d k lam).card : ℝ)))
      atTop (nhds (arithVol (projectiveArithDeg (d + 1) 0) (d + 1) (fsArithHyperplane d lam))) := by
  have hM : ∀ᶠ k : ℕ in atTop,
      1 ≤ Real.sqrt ((k + d).choose d : ℝ) ∧
        Real.sqrt ((k + d).choose d : ℝ) ≤ ((k : ℝ) + 1) ^ d :=
    Eventually.of_forall (sqrt_choose_bounds d)
  have hcard : ∀ᶠ k : ℕ in atTop, Fintype.card (AntidiagIndex d k) ≤ 1 * (k + 1) ^ d :=
    Eventually.of_forall fun k ↦ by
      rw [one_mul, card_antidiagIndex]
      exact multinomialFactorialProd_choose_le_pow d k
  have hw : ∀ᶠ k : ℕ in atTop, ∀ α : AntidiagIndex d k,
      0 < twistedFSWeight d k lam α.1 ∧
        twistedFSWeight d k lam α.1 ≤
          1 / (Real.sqrt ((k + d).choose d : ℝ) *
            Real.sqrt (Fintype.card (AntidiagIndex d k) : ℝ)) := by
    refine (twistedFSWeight_eventually_le_inv_choose d hlam).mono fun k hk α ↦ ?_
    refine ⟨twistedFSWeight_pos d k lam α.1, ?_⟩
    rw [card_antidiagIndex, Real.mul_self_sqrt (Nat.cast_nonneg _)]
    exact hk α.1 α.2
  have hN : ∀ᶠ k : ℕ in atTop, ∀ c : AntidiagIndex d k → ℤ,
      (Real.sqrt ((k + d).choose d : ℝ))⁻¹ *
          l2LatticeNorm (fun α : AntidiagIndex d k ↦ twistedFSWeight d k lam α.1) c ≤
        twistedSupCoordNorm d k lam c ∧
      twistedSupCoordNorm d k lam c ≤
        Real.sqrt ((k + d).choose d : ℝ) *
          l2LatticeNorm (fun α : AntidiagIndex d k ↦ twistedFSWeight d k lam α.1) c :=
    Eventually.of_forall (twistedSupCoordNorm_bounds d · lam)
  have hcovol : Tendsto (fun k : ℕ ↦ ((d + 1).factorial : ℝ) *
      (-∑ α : AntidiagIndex d k, Real.log (twistedFSWeight d k lam α.1)) / (k : ℝ) ^ (d + 1))
      atTop (nhds (arithVol (projectiveArithDeg (d + 1) 0) (d + 1) (fsArithHyperplane d lam))) := by
    refine (tendsto_fubiniStudyArithChi_arithVol d lam).congr fun k ↦ ?_
    rw [hilbertSamuelRatio_def, fubiniStudyArithChi_eq_weightedArithChi, weightedArithChi_def]
  have hmain := @tendsto_logCard_of_poly_distortion d d 1 (AntidiagIndex d)
    inferInstance (antidiagIndex_nonempty d)
    (fun k α ↦ twistedFSWeight d k lam α.1) (fun k ↦ twistedSupCoordNorm d k lam)
    (fun k ↦ Real.sqrt ((k + d).choose d : ℝ))
    (arithVol (projectiveArithDeg (d + 1) 0) (d + 1) (fsArithHyperplane d lam))
    hM hcard hw hN hcovol
  refine hmain.congr fun k ↦ ?_
  rw [hilbertSamuelRatio_def, card_ampleSupSmallSections_eq_distortedBall]
/-- Harmonic self-intersection form of the supremum-norm arithmetic Hilbert–Samuel theorem. -/
theorem tendsto_ampleSupSmallSections_bgsSelfIntersection (d : ℕ) {lam : ℝ} (hlam : 0 < lam) :
    Tendsto
      (hilbertSamuelRatio d (fun k ↦ Real.log ((ampleSupSmallSections d k lam).card : ℝ)))
      atTop (nhds (bgsSelfIntersection d + (d + 1 : ℝ) * lam)) := by
  rw [← arithVol_fsArithHyperplane_eq_bgsSelfIntersection]
  exact tendsto_ampleSupSmallSections_arithVol d hlam
private lemma tendsto_l2AntidiagBall_of_eventually_le_inv_choose (d : ℕ)
    (w : (k : ℕ) → (Fin (d + 1) →₀ ℕ) → ℝ) (V : ℝ) (hw_pos : ∀ k α, 0 < w k α)
    (hw_le : ∀ᶠ k : ℕ in atTop, ∀ α ∈ (Finset.univ : Finset (Fin (d + 1))).finsuppAntidiag k,
      w k α ≤ 1 / ((k + d).choose d : ℝ))
    (hcovol : Tendsto (hilbertSamuelRatio d
      (fun k ↦ weightedArithChi (fun α : AntidiagIndex d k ↦ w k α.1))) atTop (nhds V)) :
    Tendsto (fun k : ℕ ↦ ((d + 1).factorial : ℝ) *
      Real.log ((distortedBallFinset (fun α : AntidiagIndex d k ↦ w k α.1)
        (l2LatticeNorm (fun α : AntidiagIndex d k ↦ w k α.1)) 1 1).card : ℝ) /
      (k : ℝ) ^ (d + 1)) atTop (nhds V) := by
  have hM : ∀ᶠ k : ℕ in atTop, (1 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ ((k : ℝ) + 1) ^ 0 :=
    Eventually.of_forall fun _ ↦ ⟨le_rfl, by simp⟩
  have hcard : ∀ᶠ k : ℕ in atTop, Fintype.card (AntidiagIndex d k) ≤ 1 * (k + 1) ^ d :=
    Eventually.of_forall fun k ↦ by
      rw [one_mul, card_antidiagIndex]
      exact multinomialFactorialProd_choose_le_pow d k
  have hw : ∀ᶠ k : ℕ in atTop, ∀ α : AntidiagIndex d k,
      0 < w k α.1 ∧ w k α.1 ≤ 1 / ((1 : ℝ) * Real.sqrt (Fintype.card (AntidiagIndex d k) : ℝ)) :=
    hw_le.mono fun k hk α ↦ ⟨hw_pos k α.1, (hk α.1 α.2).trans (inv_choose_le_inv_sqrt_card d k)⟩
  have hN : ∀ᶠ k : ℕ in atTop, ∀ c : AntidiagIndex d k → ℤ,
      (1 : ℝ)⁻¹ * l2LatticeNorm (fun α : AntidiagIndex d k ↦ w k α.1) c ≤
        l2LatticeNorm (fun α : AntidiagIndex d k ↦ w k α.1) c ∧
      l2LatticeNorm (fun α : AntidiagIndex d k ↦ w k α.1) c ≤
        (1 : ℝ) * l2LatticeNorm (fun α : AntidiagIndex d k ↦ w k α.1) c :=
    Eventually.of_forall fun _ _ ↦ by simp
  have hcov : Tendsto (fun k : ℕ ↦ ((d + 1).factorial : ℝ) *
      (-∑ α : AntidiagIndex d k, Real.log (w k α.1)) / (k : ℝ) ^ (d + 1)) atTop (nhds V) :=
    hcovol.congr fun k ↦ by rw [hilbertSamuelRatio_def, weightedArithChi_def]
  have hmain := @tendsto_logCard_of_poly_distortion d 0 1 (AntidiagIndex d)
    inferInstance (antidiagIndex_nonempty d)
    (fun k α ↦ w k α.1) (fun k ↦ l2LatticeNorm (fun α : AntidiagIndex d k ↦ w k α.1))
    (fun _ ↦ 1) V hM hcard hw hN hcov
  simpa only [inv_one] using hmain
/-- **Ample $L^2$ Arithmetic Hilbert–Samuel Theorem**: for EVERY `d : ℕ` and `0 < lam`,
`hilbertSamuelRatio` of `Real.log #(ampleL2SmallSections)` converges to `arithVol`. -/
theorem tendsto_ampleL2SmallSections_arithVol (d : ℕ) {lam : ℝ} (hlam : 0 < lam) :
    Tendsto
      (hilbertSamuelRatio d (fun k ↦ Real.log ((ampleL2SmallSections d k lam).card : ℝ)))
      atTop (nhds (arithVol (projectiveArithDeg (d + 1) 0) (d + 1) (fsArithHyperplane d lam))) := by
  have hcov : Tendsto (hilbertSamuelRatio d
      (fun k ↦ weightedArithChi (fun α : AntidiagIndex d k ↦ twistedFSWeight d k lam α.1)))
      atTop (nhds (arithVol (projectiveArithDeg (d + 1) 0) (d + 1) (fsArithHyperplane d lam))) :=
    (tendsto_fubiniStudyArithChi_arithVol d lam).congr fun k ↦ by
      rw [hilbertSamuelRatio_def, hilbertSamuelRatio_def, fubiniStudyArithChi_eq_weightedArithChi]
  refine (tendsto_l2AntidiagBall_of_eventually_le_inv_choose d
    (fun k α ↦ twistedFSWeight d k lam α) _ (fun k α ↦ twistedFSWeight_pos d k lam α)
    (twistedFSWeight_eventually_le_inv_choose d hlam) hcov).congr fun k ↦ ?_
  rw [hilbertSamuelRatio_def, card_ampleL2SmallSections_eq_distortedBall]
/-- Harmonic self-intersection form of the $L^2$ arithmetic Hilbert–Samuel theorem. -/
theorem tendsto_ampleL2SmallSections_bgsSelfIntersection (d : ℕ) {lam : ℝ} (hlam : 0 < lam) :
    Tendsto
      (hilbertSamuelRatio d (fun k ↦ Real.log ((ampleL2SmallSections d k lam).card : ℝ)))
      atTop (nhds (bgsSelfIntersection d + (d + 1 : ℝ) * lam)) := by
  rw [← arithVol_fsArithHyperplane_eq_bgsSelfIntersection]
  exact tendsto_ampleL2SmallSections_arithVol d hlam
private lemma fin_projectiveSectionRank_nonempty (d k : ℕ) :
    Nonempty (Fin (projectiveSectionRank d k)) :=
  Fin.pos_iff_nonempty.mp (by
    rw [projectiveSectionRank_def]
    exact multinomialFactorialProd_choose_pos d k)
/-- **Bargmann Basis-Lattice Arithmetic Hilbert–Samuel Limit**: applying
`tendsto_basisSmallCoordFinset_of_poly_defect` directly to `bargmannDiagBasis d · lam` yields
convergence of `basisSmallCoordFinset` to `arithVol` for `0 < lam`. -/
theorem tendsto_basisSmallCoordFinset_bargmannDiagBasis_arithVol (d : ℕ) {lam : ℝ}
    (hlam : 0 < lam) :
    Tendsto
      (hilbertSamuelRatio d
        (fun k ↦ Real.log ((basisSmallCoordFinset (bargmannDiagBasis d k lam) 1).card : ℝ)))
      atTop
      (nhds (arithVol (projectiveArithDeg (d + 1) 0) (d + 1) (fsArithHyperplane d lam))) := by
  have hcard : ∀ᶠ k : ℕ in atTop,
      Fintype.card (Fin (projectiveSectionRank d k)) ≤ 1 * (k + 1) ^ d :=
    Eventually.of_forall fun k ↦ by
      rw [one_mul, Fintype.card_fin, projectiveSectionRank_def]
      exact multinomialFactorialProd_choose_le_pow d k
  have hdef : ∀ᶠ k : ℕ in atTop,
      orthogonalityDefect (bargmannDiagBasis d k lam) ≤ ((k : ℝ) + 1) ^ 0 :=
    Eventually.of_forall fun k ↦ by rw [orthogonalityDefect_bargmannDiagBasis, pow_zero]
  have hsmall : ∀ᶠ k : ℕ in atTop, ∀ j : Fin (projectiveSectionRank d k),
      ‖bargmannDiagBasis d k lam j‖ *
        (Fintype.card (Fin (projectiveSectionRank d k)) : ℝ) ≤ 1 := by
    refine (twistedFSWeight_eventually_le_inv_choose d hlam).mono fun k hk j ↦ ?_
    have hpos : (0 : ℝ) < ((k + d).choose d : ℝ) :=
      Nat.cast_pos.mpr (multinomialFactorialProd_choose_pos d k)
    have hj := hk ((antidiagEquivFin d k).symm j).1 ((antidiagEquivFin d k).symm j).2
    rw [bargmannDiagBasis, norm_diagBasis, Fintype.card_fin, projectiveSectionRank_def,
      ← le_div_iff₀ hpos]
    exact hj
  have hgram : Tendsto (fun k : ℕ ↦ ((d + 1).factorial : ℝ) *
      (-(1 / 2 : ℝ) * Real.log (Matrix.gram ℝ (bargmannDiagBasis d k lam)).det) /
      (k : ℝ) ^ (d + 1)) atTop
      (nhds (arithVol (projectiveArithDeg (d + 1) 0) (d + 1) (fsArithHyperplane d lam))) := by
    refine (tendsto_fubiniStudyArithChi_arithVol d lam).congr fun k ↦ ?_
    rw [neg_half_log_det_gram_bargmannDiagBasis, hilbertSamuelRatio_def]
  have hmain := (@tendsto_basisSmallCoordFinset_of_poly_defect d 0 1
    (fun k ↦ EuclideanSpace ℝ (Fin (projectiveSectionRank d k)))
    (fun k ↦ Fin (projectiveSectionRank d k)) inferInstance inferInstance inferInstance
    inferInstance (fin_projectiveSectionRank_nonempty d)
    (fun k ↦ bargmannDiagBasis d k lam)
    (arithVol (projectiveArithDeg (d + 1) 0) (d + 1) (fsArithHyperplane d lam))
    hcard hdef hsmall hgram).2
  exact hmain.congr fun k ↦ by rw [hilbertSamuelRatio_def]
private lemma tendsto_sub_div_pow_zero_of_hilbertSamuelRatio {d : ℕ} {a b : ℕ → ℝ} {V : ℝ}
    (ha : Tendsto (hilbertSamuelRatio d a) atTop (nhds V))
    (hb : Tendsto (hilbertSamuelRatio d b) atTop (nhds V)) :
    Tendsto (fun k : ℕ ↦ (a k - b k) / (k : ℝ) ^ (d + 1)) atTop (nhds 0) := by
  have hfac_ne : (((d + 1).factorial : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (d + 1))
  have hdiff := (ha.sub hb).const_mul (1 / (((d + 1).factorial : ℕ) : ℝ))
  rw [sub_self, mul_zero] at hdiff
  refine hdiff.congr fun k ↦ ?_
  rw [hilbertSamuelRatio_def, hilbertSamuelRatio_def]
  field_simp [hfac_ne]
/-- **Asymptotic Gromov Equivalence ($L^\infty$ vs. $L^2$ Section Counts)**: for `0 < lam`,
`Real.log #(ampleSupSmallSections) - Real.log #(ampleL2SmallSections)` is $o(k^{d + 1})$. -/
theorem tendsto_logCard_ampleSup_sub_ampleL2_div_pow_zero (d : ℕ) {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (fun k : ℕ ↦
      (Real.log ((ampleSupSmallSections d k lam).card : ℝ) -
        Real.log ((ampleL2SmallSections d k lam).card : ℝ)) / (k : ℝ) ^ (d + 1))
      atTop (nhds 0) :=
  tendsto_sub_div_pow_zero_of_hilbertSamuelRatio
    (tendsto_ampleSupSmallSections_arithVol d hlam) (tendsto_ampleL2SmallSections_arithVol d hlam)
/-- **Asymptotic Gillet–Soulé Comparison ($L^\infty$ Section Count vs. $\widehat{\chi}$)**. -/
theorem tendsto_logCard_ampleSup_sub_fubiniStudyArithChi_div_pow_zero
    (d : ℕ) {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (fun k : ℕ ↦
      (Real.log ((ampleSupSmallSections d k lam).card : ℝ) -
        fubiniStudyArithChi d k lam) / (k : ℝ) ^ (d + 1)) atTop (nhds 0) :=
  tendsto_sub_div_pow_zero_of_hilbertSamuelRatio
    (tendsto_ampleSupSmallSections_arithVol d hlam) (tendsto_fubiniStudyArithChi_arithVol d lam)
/-- **Asymptotic Minkowski Comparison ($L^2$ Section Count vs. $\widehat{\chi}$)**. -/
theorem tendsto_logCard_ampleL2_sub_fubiniStudyArithChi_div_pow_zero
    (d : ℕ) {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (fun k : ℕ ↦
      (Real.log ((ampleL2SmallSections d k lam).card : ℝ) -
        fubiniStudyArithChi d k lam) / (k : ℝ) ^ (d + 1)) atTop (nhds 0) :=
  tendsto_sub_div_pow_zero_of_hilbertSamuelRatio
    (tendsto_ampleL2SmallSections_arithVol d hlam) (tendsto_fubiniStudyArithChi_arithVol d lam)
/-- **Toric Ample Arithmetic Hilbert–Samuel Theorem (Harmonic Form)**: for `∀ i, 0 < μ i`,
converges to `bgsSelfIntersection d + ∑ i, μ i`. -/
theorem tendsto_toricL2SmallSections_bgsSelfIntersection (d : ℕ) {μ : Fin (d + 1) → ℝ}
    (hμ : ∀ i : Fin (d + 1), 0 < μ i) :
    Tendsto (hilbertSamuelRatio d (fun k ↦ Real.log ((toricL2SmallSections d k μ).card : ℝ)))
      atTop (nhds (bgsSelfIntersection d + ∑ i : Fin (d + 1), μ i)) := by
  have hcov : Tendsto (hilbertSamuelRatio d
      (fun k ↦ weightedArithChi (fun α : AntidiagIndex d k ↦ toricFSWeight d k μ α.1)))
      atTop (nhds (bgsSelfIntersection d + ∑ i : Fin (d + 1), μ i)) :=
    (tendsto_fubiniStudyToricArithChi_bgsSelfIntersection d μ).congr fun k ↦ by
      rw [hilbertSamuelRatio_def, hilbertSamuelRatio_def,
        fubiniStudyToricArithChi_eq_weightedArithChi]
  refine (tendsto_l2AntidiagBall_of_eventually_le_inv_choose d
    (fun k α ↦ toricFSWeight d k μ α) _ (fun k α ↦ toricFSWeight_pos d k μ α)
    (toricFSWeight_eventually_le_inv_choose d hμ) hcov).congr fun k ↦ ?_
  rw [hilbertSamuelRatio_def, card_toricL2SmallSections_eq_distortedBall]
/-- **Toric Ample Arithmetic Hilbert–Samuel Theorem (Arithmetic Chow Volume Form)**. -/
theorem tendsto_toricL2SmallSections_arithVol (d : ℕ) {μ : Fin (d + 1) → ℝ}
    (hμ : ∀ i : Fin (d + 1), 0 < μ i) :
    Tendsto (hilbertSamuelRatio d (fun k ↦ Real.log ((toricL2SmallSections d k μ).card : ℝ)))
      atTop (nhds (arithVol (projectiveArithDeg (d + 1) 0) (d + 1)
        (toricArithHyperplane d μ +
          constMetric (projectivePureArchClosed (d + 1)) (fsHeightSlope d)))) := by
  rw [arithVol_toricArithHyperplane_add_fsHeightSlope]
  exact tendsto_toricL2SmallSections_bgsSelfIntersection d hμ
/-- Asymptotic $o(k^{d + 1})$ agreement between `Real.log #(toricL2SmallSections)` and
`fubiniStudyToricArithChi d k μ` for `∀ i, 0 < μ i`. -/
theorem tendsto_logCard_toricL2_sub_toricArithChi_div_pow_zero (d : ℕ) {μ : Fin (d + 1) → ℝ}
    (hμ : ∀ i : Fin (d + 1), 0 < μ i) :
    Tendsto (fun k : ℕ ↦
      (Real.log ((toricL2SmallSections d k μ).card : ℝ) -
        fubiniStudyToricArithChi d k μ) / (k : ℝ) ^ (d + 1)) atTop (nhds 0) :=
  tendsto_sub_div_pow_zero_of_hilbertSamuelRatio
    (tendsto_toricL2SmallSections_bgsSelfIntersection d hμ)
    (tendsto_fubiniStudyToricArithChi_bgsSelfIntersection d μ)
/-- **Tensor-Power Homogeneity for Supremum-Small Sections** (`k ↦ m * k`, `1 ≤ m`). -/
theorem tendsto_ampleSupSmallSections_nsmul_arithVol (d : ℕ) {lam : ℝ} (hlam : 0 < lam)
    {m : ℕ} (hm : 1 ≤ m) :
    Tendsto
      (hilbertSamuelRatio d (fun k ↦ Real.log ((ampleSupSmallSections d (m * k) lam).card : ℝ)))
      atTop (nhds (arithVol (projectiveArithDeg (d + 1) 0) (d + 1)
        (m • fsArithHyperplane d lam))) :=
  tendsto_hilbertSamuelRatio_mul_arithVol (projectiveArithDeg (d + 1) 0)
    (tendsto_ampleSupSmallSections_arithVol d hlam) hm
/-- **Tensor-Power Homogeneity for $L^2$-Small Sections** (`k ↦ m * k`, `1 ≤ m`). -/
theorem tendsto_ampleL2SmallSections_nsmul_arithVol (d : ℕ) {lam : ℝ} (hlam : 0 < lam)
    {m : ℕ} (hm : 1 ≤ m) :
    Tendsto
      (hilbertSamuelRatio d (fun k ↦ Real.log ((ampleL2SmallSections d (m * k) lam).card : ℝ)))
      atTop (nhds (arithVol (projectiveArithDeg (d + 1) 0) (d + 1)
        (m • fsArithHyperplane d lam))) :=
  tendsto_hilbertSamuelRatio_mul_arithVol (projectiveArithDeg (d + 1) 0)
    (tendsto_ampleL2SmallSections_arithVol d hlam) hm
/-- **Constant-Metric Shift Error Vanishing for Small Sections** (`0 < lam`, `0 < lam + c`). -/
theorem tendsto_ampleSupSmallSections_shift_error_zero (d : ℕ) {lam c : ℝ}
    (hlam : 0 < lam) (hlamc : 0 < lam + c) :
    Tendsto (fun k : ℕ ↦
      (Real.log ((ampleSupSmallSections d k (lam + c)).card : ℝ) -
        (Real.log ((ampleSupSmallSections d k lam).card : ℝ) +
          c * (k : ℝ) *
            (Module.finrank ℤ (MvPolynomial.homogeneousSubmodule (Fin (d + 1)) ℤ k) : ℝ))) *
        ((d + 1).factorial : ℝ) / (k : ℝ) ^ (d + 1)) atTop (nhds 0) := by
  have heq : ∀ k : ℕ,
      Real.log ((ampleSupSmallSections d k (lam + c)).card : ℝ) -
        (Real.log ((ampleSupSmallSections d k lam).card : ℝ) +
          c * (k : ℝ) *
            (Module.finrank ℤ (MvPolynomial.homogeneousSubmodule (Fin (d + 1)) ℤ k) : ℝ)) =
        (Real.log ((ampleSupSmallSections d k (lam + c)).card : ℝ) -
          fubiniStudyArithChi d k (lam + c)) -
        (Real.log ((ampleSupSmallSections d k lam).card : ℝ) -
          fubiniStudyArithChi d k lam) := fun k ↦ by
    rw [finrank_int_homogeneousSubmodule, projectiveSectionRank_def,
      fubiniStudyArithChi_eq_half_fubiniStudyLogSum_add d k (lam + c),
      fubiniStudyArithChi_eq_half_fubiniStudyLogSum_add d k lam]
    ring
  have h1 := (tendsto_logCard_ampleSup_sub_fubiniStudyArithChi_div_pow_zero d hlamc).sub
    (tendsto_logCard_ampleSup_sub_fubiniStudyArithChi_div_pow_zero d hlam)
  rw [sub_zero] at h1
  have h2 := h1.const_mul (((d + 1).factorial : ℕ) : ℝ)
  rw [mul_zero] at h2
  refine h2.congr fun k ↦ ?_
  rw [heq k]
  ring
/-- **Constant-Metric Shift Limit in `ProjectiveArithChowRing (d + 1)`** (`0 < lam + c`). -/
theorem tendsto_ampleSupSmallSections_add_constMetric (d : ℕ) {lam c : ℝ}
    (hlam : 0 < lam) (hlamc : 0 < lam + c) :
    Tendsto
      (hilbertSamuelRatio d
        (fun k ↦ Real.log ((ampleSupSmallSections d k (lam + c)).card : ℝ)))
      atTop (nhds (arithVol (projectiveArithDeg (d + 1) 0) (d + 1)
        (fsArithHyperplane d lam + constMetric (projectivePureArchClosed (d + 1)) c))) := by
  have hInst := isArithmeticChowRing_projective (d + 1) 0
  have hRank : Tendsto (fun k : ℕ ↦ (d.factorial : ℝ) *
      (Module.finrank ℤ (MvPolynomial.homogeneousSubmodule (Fin (d + 1)) ℤ k) : ℝ) / (k : ℝ) ^ d)
      atTop (nhds (complexVol (projectiveChern (d + 1)) (truncatedComplexInt (d + 1)) (d + 1)
        (fsArithHyperplane d lam))) := by
    rw [complexVol_fsArithHyperplane]
    have hfin := (tendsto_finrank_homogeneousSubmodule_div_pow ℤ d).const_mul (d.factorial : ℝ)
    rw [mul_one_div_cancel (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d))] at hfin
    exact hfin.congr fun k ↦ by ring
  exact tendsto_hilbertSamuelRatio_add_constMetric hInst
    (tendsto_ampleSupSmallSections_arithVol d hlam) hRank
    (tendsto_ampleSupSmallSections_shift_error_zero d hlam hlamc)
/-- **Hyperplane Restriction Exact Sequence and Classical Module-Rank Limit** over $\mathbb{Z}$. -/
theorem projectiveHyperplaneRestriction_exact_and_rank_limit (d k : ℕ) :
    Function.Injective (mulLastCoordLinearMap ℤ (d + 1) k) ∧
      Function.Surjective (hyperplaneRestrictLinearMap ℤ d (k + 1)) ∧
      Function.Exact (mulLastCoordLinearMap ℤ (d + 1) k)
        (hyperplaneRestrictLinearMap ℤ d (k + 1)) ∧
      Tendsto (fun j : ℕ ↦
        (Module.finrank ℤ (MvPolynomial.homogeneousSubmodule (Fin (d + 1)) ℤ j) : ℝ) / (j : ℝ) ^ d)
        atTop (nhds (1 / (d.factorial : ℝ))) :=
  ⟨mulLastCoordLinearMap_injective ℤ (d + 1) k,
   hyperplaneRestrictLinearMap_surjective ℤ d (k + 1),
   exact_mulLastCoord_hyperplaneRestrict ℤ d k,
   tendsto_finrank_homogeneousSubmodule_div_pow ℤ d⟩

end MasterGilletSouleTheorem

/-! ### Subsection 4. Concrete Projective Evaluations & Negative-Curvature Collapse -/

section LowDimEvaluationsAndCollapse
/-- **Explicit Arithmetic Hilbert–Samuel Limit on $\mathbb{P}^1_{\mathbb{Z}}$** (`1/2 + 2*lam`). -/
theorem tendsto_ampleSupSmallSections_dimOne {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (hilbertSamuelRatio 1 (fun k ↦ Real.log ((ampleSupSmallSections 1 k lam).card : ℝ)))
      atTop (nhds (1 / 2 + 2 * lam)) := by
  have h := tendsto_ampleSupSmallSections_arithVol 1 hlam
  rwa [arithVol_fsArithHyperplane_dimOne] at h
/-- **Explicit Arithmetic Hilbert–Samuel Limit on $\mathbb{P}^2_{\mathbb{Z}}$** (`5/4 + 3*lam`). -/
theorem tendsto_ampleSupSmallSections_dimTwo {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (hilbertSamuelRatio 2 (fun k ↦ Real.log ((ampleSupSmallSections 2 k lam).card : ℝ)))
      atTop (nhds (5 / 4 + 3 * lam)) := by
  have h := tendsto_ampleSupSmallSections_arithVol 2 hlam
  rwa [arithVol_fsArithHyperplane_dimTwo] at h
/-- **Explicit Arithmetic Hilbert–Samuel Limit on $\mathbb{P}^3_{\mathbb{Z}}$** (`13/6 + 4*lam`). -/
theorem tendsto_ampleSupSmallSections_dimThree {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (hilbertSamuelRatio 3 (fun k ↦ Real.log ((ampleSupSmallSections 3 k lam).card : ℝ)))
      atTop (nhds (13 / 6 + 4 * lam)) := by
  have h := tendsto_ampleSupSmallSections_arithVol 3 hlam
  rwa [arithVol_fsArithHyperplane_dimThree] at h
/-- Low-dimensional ample Hilbert–Samuel limits paired with pairwise ring non-isomorphism of
`ProjectiveArithChowRing 2, 3, 4`. -/
theorem lowDim_ampleSupSmallSections_and_nonisomorphic_rings {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (hilbertSamuelRatio 1 (fun k ↦ Real.log ((ampleSupSmallSections 1 k lam).card : ℝ)))
        atTop (nhds (1 / 2 + 2 * lam)) ∧
      Tendsto (hilbertSamuelRatio 2 (fun k ↦ Real.log ((ampleSupSmallSections 2 k lam).card : ℝ)))
        atTop (nhds (5 / 4 + 3 * lam)) ∧
      Tendsto (hilbertSamuelRatio 3 (fun k ↦ Real.log ((ampleSupSmallSections 3 k lam).card : ℝ)))
        atTop (nhds (13 / 6 + 4 * lam)) ∧
      (IsEmpty (ProjectiveArithChowRing 2 ≃+* ProjectiveArithChowRing 3) ∧
        IsEmpty (ProjectiveArithChowRing 2 ≃+* ProjectiveArithChowRing 4) ∧
        IsEmpty (ProjectiveArithChowRing 3 ≃+* ProjectiveArithChowRing 4)) :=
  ⟨tendsto_ampleSupSmallSections_dimOne hlam,
   tendsto_ampleSupSmallSections_dimTwo hlam,
   tendsto_ampleSupSmallSections_dimThree hlam,
   nonisomorphic_projectiveArithChowRing_two_three_four⟩
/-- **Strict Lower Bound $> 1$ on Nonzero Integral Global Sections under Negative Curvature**:
for `lam < -(1 / 2) * Real.log (d + 1)`, `1 ≤ k`, `P ≠ 0`, `1 < twistedSectionSupNorm`. -/
theorem one_lt_twistedSectionSupNorm_of_lt {d k : ℕ} {lam : ℝ}
    (hlam : lam < -(1 / 2 : ℝ) * Real.log ((d + 1 : ℕ) : ℝ)) (hk : 1 ≤ k)
    {P : MvPolynomial.homogeneousSubmodule (Fin (d + 1)) ℤ k} (hP0 : P ≠ 0) :
    1 < twistedSectionSupNorm d k lam P := by
  have hP1 : P.1 ≠ 0 := fun h ↦ hP0 (Subtype.ext h)
  have hsup_ge := rpow_neg_half_dim_pow_le_sphereSupNorm_map_intCast P.2 hP1
  have hd_pos : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos d)
  have hrpow : ((d + 1 : ℕ) : ℝ) ^ (-(k : ℝ) / 2) =
      Real.exp (Real.log ((d + 1 : ℕ) : ℝ) * (-(k : ℝ) / 2)) :=
    Real.rpow_def_of_pos hd_pos (-(k : ℝ) / 2)
  have hexp_gt : 1 < Real.exp (-(k : ℝ) * lam) * ((d + 1 : ℕ) : ℝ) ^ (-(k : ℝ) / 2) := by
    rw [hrpow, ← Real.exp_add, Real.one_lt_exp_iff]
    have hgap : 0 < -lam - (1 / 2 : ℝ) * Real.log ((d + 1 : ℕ) : ℝ) := by linarith
    have hrew : -(k : ℝ) * lam + Real.log ((d + 1 : ℕ) : ℝ) * (-(k : ℝ) / 2) =
        (k : ℝ) * (-lam - (1 / 2 : ℝ) * Real.log ((d + 1 : ℕ) : ℝ)) := by ring
    rw [hrew]
    exact mul_pos (Nat.cast_pos.mpr hk) hgap
  refine lt_of_lt_of_le hexp_gt ?_
  rw [twistedSectionSupNorm_def]
  exact mul_le_mul_of_nonneg_left hsup_ge (Real.exp_pos _).le
/-- **Negative-Curvature Small-Section Collapse**: for `lam < -(1 / 2) * Real.log (d + 1)` and
`1 ≤ k`, `ampleSupSmallSections d k lam = {0}`. -/
theorem ampleSupSmallSections_eq_singleton_zero_of_lt {d k : ℕ} {lam : ℝ}
    (hlam : lam < -(1 / 2 : ℝ) * Real.log ((d + 1 : ℕ) : ℝ)) (hk : 1 ≤ k) :
    ampleSupSmallSections d k lam = {0} := by
  ext P
  rw [Finset.mem_singleton]
  constructor
  · intro hP
    by_contra hP0
    linarith [(mem_ampleSupSmallSections_iff d k lam P).mp hP,
      one_lt_twistedSectionSupNorm_of_lt hlam hk hP0]
  · rintro rfl
    exact zero_mem_ampleSupSmallSections d k lam
/-- Under `lam < -(1 / 2) * Real.log (d + 1)` and `1 ≤ k`, `#(ampleSupSmallSections) = 1`. -/
theorem card_ampleSupSmallSections_eq_one_of_lt {d k : ℕ} {lam : ℝ}
    (hlam : lam < -(1 / 2 : ℝ) * Real.log ((d + 1 : ℕ) : ℝ)) (hk : 1 ≤ k) :
    (ampleSupSmallSections d k lam).card = 1 := by
  rw [ampleSupSmallSections_eq_singleton_zero_of_lt hlam hk, Finset.card_singleton]
/-- Under `lam < -(1 / 2) * Real.log (d + 1)` and `1 ≤ k`, `log #(ampleSupSmallSections) = 0`. -/
theorem log_card_ampleSupSmallSections_eq_zero_of_lt {d k : ℕ} {lam : ℝ}
    (hlam : lam < -(1 / 2 : ℝ) * Real.log ((d + 1 : ℕ) : ℝ)) (hk : 1 ≤ k) :
    Real.log ((ampleSupSmallSections d k lam).card : ℝ) = 0 := by
  rw [card_ampleSupSmallSections_eq_one_of_lt hlam hk, Nat.cast_one, Real.log_one]
/-- **Sharpness of Ampleness / Metric Positivity**: whenever
`lam < min (-fsHeightSlope d) (-(1 / 2) * Real.log (d + 1))`, every `k ≥ 1` has
`ampleSupSmallSections d k lam = {0}` and small-section Hilbert–Samuel limit `0`, whereas
`fubiniStudyArithChi d k lam` converges to `arithVol ... (fsArithHyperplane d lam) < 0`. -/
theorem ampleSupSmallSections_collapse_and_chi_separation_of_lt (d : ℕ) {lam : ℝ}
    (hlam : lam < min (-fsHeightSlope d) (-(1 / 2 : ℝ) * Real.log ((d + 1 : ℕ) : ℝ))) :
    (∀ k : ℕ, 1 ≤ k → ampleSupSmallSections d k lam = {0}) ∧
      Tendsto (hilbertSamuelRatio d
        (fun k ↦ Real.log ((ampleSupSmallSections d k lam).card : ℝ))) atTop (nhds 0) ∧
      Tendsto (hilbertSamuelRatio d (fun k ↦ fubiniStudyArithChi d k lam)) atTop
        (nhds (arithVol (projectiveArithDeg (d + 1) 0) (d + 1) (fsArithHyperplane d lam))) ∧
      arithVol (projectiveArithDeg (d + 1) 0) (d + 1) (fsArithHyperplane d lam) < 0 ∧
      ¬ Tendsto (hilbertSamuelRatio d
        (fun k ↦ Real.log ((ampleSupSmallSections d k lam).card : ℝ))) atTop
        (nhds (arithVol (projectiveArithDeg (d + 1) 0) (d + 1) (fsArithHyperplane d lam))) := by
  have hlt_fs : lam < -fsHeightSlope d := lt_of_lt_of_le hlam (min_le_left _ _)
  have hlt_log : lam < -(1 / 2 : ℝ) * Real.log ((d + 1 : ℕ) : ℝ) :=
    lt_of_lt_of_le hlam (min_le_right _ _)
  refine ⟨fun _ hk ↦ ampleSupSmallSections_eq_singleton_zero_of_lt hlt_log hk, ?_,
    tendsto_fubiniStudyArithChi_arithVol d lam, arithVol_fsArithHyperplane_neg_of_lt d hlt_fs,
    not_tendsto_hilbertSamuelRatio_fs_of_lt d hlt_fs
      (fun k ↦ log_card_ampleSupSmallSections_nonneg d k lam)⟩
  refine tendsto_const_nhds.congr fun k ↦ ?_
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact (hilbertSamuelRatio_zero_right d _).symm
  · rw [hilbertSamuelRatio_def, log_card_ampleSupSmallSections_eq_zero_of_lt hlt_log hk, mul_zero,
      zero_div]
/-- Whenever `lam < -fsHeightSlope d`, even `ampleL2SmallSections` cannot converge to `arithVol`. -/
theorem not_tendsto_ampleL2SmallSections_arithVol_of_lt (d : ℕ) {lam : ℝ}
    (hlam : lam < -fsHeightSlope d) :
    ¬ Tendsto
      (hilbertSamuelRatio d (fun k ↦ Real.log ((ampleL2SmallSections d k lam).card : ℝ)))
      atTop (nhds (arithVol (projectiveArithDeg (d + 1) 0) (d + 1) (fsArithHyperplane d lam))) :=
  not_tendsto_hilbertSamuelRatio_fs_of_lt d hlam
    (fun k ↦ log_card_ampleL2SmallSections_nonneg d k lam)
private lemma neg_two_lt_threshold_of_le_three {d : ℕ} (hd1 : 1 ≤ d) (hd3 : d ≤ 3) :
    (-2 : ℝ) < min (-fsHeightSlope d) (-(1 / 2 : ℝ) * Real.log ((d + 1 : ℕ) : ℝ)) := by
  refine lt_min ?_ ?_
  · have hslopes := fsHeightSlope_evals
    interval_cases d
    · linarith [hslopes.1]
    · linarith [hslopes.2.1]
    · linarith [hslopes.2.2]
  · have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hexp4 : (16 : ℝ) ≤ Real.exp 4 := by
      have hp : (2 : ℝ) ^ 4 ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) hexp1 4
      have he4 : (Real.exp 1) ^ 4 = Real.exp 4 := by
        rw [← Real.exp_nat_mul]
        norm_num
      norm_num at hp
      linarith
    have hd4 : ((d + 1 : ℕ) : ℝ) ≤ 4 := by exact_mod_cast Nat.add_le_add_right hd3 1
    have hlog4 : Real.log ((d + 1 : ℕ) : ℝ) < 4 :=
      (Real.log_lt_iff_lt_exp (Nat.cast_pos.mpr (Nat.succ_pos d))).mpr (by linarith)
    linarith
/-- **Concrete Separation at $\lambda = -2$ on $\mathbb{P}^1_{\mathbb{Z}},
\mathbb{P}^2_{\mathbb{Z}}, \mathbb{P}^3_{\mathbb{Z}}$**: `0` vs. `-7/2, -19/4, -35/6`. -/
theorem ampleSupSmallSections_neg_two_separation_lowDim :
    (∀ k : ℕ, 1 ≤ k → ampleSupSmallSections 1 k (-2) = {0} ∧
        ampleSupSmallSections 2 k (-2) = {0} ∧ ampleSupSmallSections 3 k (-2) = {0}) ∧
      Tendsto (hilbertSamuelRatio 1 (fun k ↦ Real.log ((ampleSupSmallSections 1 k (-2)).card : ℝ)))
        atTop (nhds 0) ∧
      Tendsto (hilbertSamuelRatio 1 (fun k ↦ fubiniStudyArithChi 1 k (-2)))
        atTop (nhds (-7 / 2 : ℝ)) ∧
      Tendsto (hilbertSamuelRatio 2 (fun k ↦ Real.log ((ampleSupSmallSections 2 k (-2)).card : ℝ)))
        atTop (nhds 0) ∧
      Tendsto (hilbertSamuelRatio 2 (fun k ↦ fubiniStudyArithChi 2 k (-2)))
        atTop (nhds (-19 / 4 : ℝ)) ∧
      Tendsto (hilbertSamuelRatio 3 (fun k ↦ Real.log ((ampleSupSmallSections 3 k (-2)).card : ℝ)))
        atTop (nhds 0) ∧
      Tendsto (hilbertSamuelRatio 3 (fun k ↦ fubiniStudyArithChi 3 k (-2)))
        atTop (nhds (-35 / 6 : ℝ)) := by
  have h1 := ampleSupSmallSections_collapse_and_chi_separation_of_lt 1
    (neg_two_lt_threshold_of_le_three (by norm_num) (by norm_num))
  have h2 := ampleSupSmallSections_collapse_and_chi_separation_of_lt 2
    (neg_two_lt_threshold_of_le_three (by norm_num) (by norm_num))
  have h3 := ampleSupSmallSections_collapse_and_chi_separation_of_lt 3
    (neg_two_lt_threshold_of_le_three (by norm_num) (by norm_num))
  obtain ⟨ev1, ev2, ev3⟩ := arithVol_fsArithHyperplane_neg_two_evals
  rw [ev1] at h1
  rw [ev2] at h2
  rw [ev3] at h3
  exact ⟨fun k hk ↦ ⟨h1.1 k hk, h2.1 k hk, h3.1 k hk⟩,
    h1.2.1, h1.2.2.1, h2.2.1, h2.2.2.1, h3.2.1, h3.2.2.1⟩

end LowDimEvaluationsAndCollapse

end AlgebraicGeometry.Arakelov
