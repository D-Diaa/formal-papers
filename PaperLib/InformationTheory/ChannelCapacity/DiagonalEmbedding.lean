/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.ChannelCapacity.Classical
public import PaperLib.InformationTheory.ChannelCapacity.Holevo

/-!
# Diagonal Embedding of Classical Channels into Classical-Quantum Channels

Embedding classical discrete channels `W : DiscreteChannel X Y` into diagonal density-matrix
channels `fun x ↦ diagonal (fun y ↦ ((W x y).toReal : 𝕜))` preserves Hermitian functional
calculus, the density-matrix property, Shannon/von Neumann entropy, relative entropy, mutual/Holevo
information, and classical/Holevo channel capacity. All results in this module are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

* `PaperLib.InformationTheory.ChannelCapacity.cfc_diagonal`: Hermitian functional calculus acts
  entrywise on real diagonal matrices (`cfc f (diagonal v) = diagonal (f ∘ v)`).
* `PaperLib.InformationTheory.ChannelCapacity.isDensityMatrix_diagonal_toReal`: diagonal embedding
  of a finite probability mass function produces a quantum density matrix.
* `PaperLib.InformationTheory.ChannelCapacity.vonNeumannEntropy_diagonal_toReal`: exact agreement
  between von Neumann entropy of a diagonal state and classical Shannon entropy.
* `PaperLib.InformationTheory.ChannelCapacity.relativeEntropy_diagonal_toReal`: exact agreement
  between Umegaki quantum relative entropy on diagonal states and extended classical KL divergence.
* `PaperLib.InformationTheory.ChannelCapacity.holevoInfo_diagonal_eq_channelMutualInfoReal`:
  Holevo information of a diagonally embedded classical channel equals classical mutual information.
* `PaperLib.InformationTheory.ChannelCapacity.cqChannelCapacity_diagonal_eq_classicalCapacity`:
  Holevo capacity of a diagonally embedded classical channel equals classical Shannon capacity.

## References

* C. E. Shannon, *A Mathematical Theory of Communication* (1948), The Bell System Technical Journal
  27(3), 379–423, Part I, Section 7; Part II, Sections 12–16,
  doi:10.1002/j.1538-7305.1948.tb01338.x.
* T. M. Cover and J. A. Thomas, *Elements of Information Theory* (2006), Wiley-Interscience,
  Hoboken, NJ, Chapters 2 and 7, doi:10.1002/047174882x, ISBN 978-0-471-24195-9.
* R. A. Horn and C. R. Johnson, *Matrix Analysis* (2013), Cambridge University Press, §§2.5 and 4.1,
  ISBN 978-0-521-54823-6.

## Tags

classical-quantum channel, diagonal embedding, functional calculus, von Neumann entropy,
relative entropy, Holevo information, channel capacity
-/

public section

noncomputable section

open ProbabilityTheory Matrix
open scoped BigOperators ComplexOrder ENNReal
open _root_.InformationTheory

namespace PaperLib.InformationTheory.ChannelCapacity

section MatrixDiagonal

variable {𝕜 d : Type*} [RCLike 𝕜] [Fintype d] [DecidableEq d]

private lemma toEuclideanLin_diagonal_basisFun (w : d → ℝ) (k : d) :
    toEuclideanLin (diagonal fun i ↦ (w i : 𝕜)) (EuclideanSpace.basisFun d 𝕜 k) =
      (w k : 𝕜) • EuclideanSpace.basisFun d 𝕜 k := by
  ext j
  simp only [toEuclideanLin, toLpLin_apply, mulVec_diagonal, PiLp.smul_apply, smul_eq_mul,
    EuclideanSpace.basisFun_apply, PiLp.ofLp_single, Pi.single_apply, mul_ite, mul_zero]
  by_cases hjk : j = k <;> simp [hjk]

/-- Hermitian functional calculus acts entrywise on real diagonal matrices:
`cfc f (diagonal v) = diagonal (f ∘ v)`. -/
theorem cfc_diagonal (v : d → ℝ) (f : ℝ → ℝ) :
    cfc f (diagonal (fun i ↦ (v i : 𝕜))) = diagonal (fun i ↦ (f (v i) : 𝕜)) := by
  let D : Matrix d d 𝕜 := diagonal (fun i ↦ (v i : 𝕜))
  have hD : D.IsHermitian := isHermitian_diagonal_iff.mpr fun i ↦ by
    simp [IsSelfAdjoint, RCLike.star_def]
  refine toEuclideanLin.injective ((EuclideanSpace.basisFun d 𝕜).toBasis.ext fun k ↦ ?_)
  have heig : toEuclideanLin D (EuclideanSpace.basisFun d 𝕜 k) =
      (v k : 𝕜) • EuclideanSpace.basisFun d 𝕜 k :=
    toEuclideanLin_diagonal_basisFun v k
  simp only [OrthonormalBasis.coe_toBasis]
  rw [hD.toEuclideanLin_cfc_apply_of_apply_eq_smul f heig, toEuclideanLin_diagonal_basisFun]

/-- Diagonal embedding of a finite probability distribution yields a density matrix. -/
theorem isDensityMatrix_diagonal_toReal (q : PMF d) :
    (diagonal (fun i ↦ ((q i).toReal : 𝕜))).IsDensityMatrix := by
  rw [isDensityMatrix_iff]
  refine ⟨posSemidef_diagonal_iff.mpr fun i ↦ by
    exact_mod_cast ENNReal.toReal_nonneg (a := q i), ?_⟩
  have hsum : ∑ x : d, (q x).toReal = 1 := by
    simpa [PMF.toProbDist_apply] using q.isProbDist_toProbDist.sum_eq_one
  rw [trace_diagonal, ← map_sum, hsum, map_one]

/-- Diagonal embedding preserves Shannon/von Neumann entropy:
`S(diag q) = pmfShannonEntropyReal q`. -/
theorem vonNeumannEntropy_diagonal_toReal (q : PMF d) :
    (diagonal (fun i ↦ ((q i).toReal : 𝕜))).vonNeumannEntropy = pmfShannonEntropyReal q := by
  rw [vonNeumannEntropy_def, cfc_diagonal, trace_diagonal, map_sum, pmfShannonEntropyReal_def]
  simp

private lemma ker_diagonal_toReal_le_iff (p q : PMF d) :
    LinearMap.ker (diagonal (fun i ↦ ((q i).toReal : 𝕜))).mulVecLin ≤
      LinearMap.ker (diagonal (fun i ↦ ((p i).toReal : 𝕜))).mulVecLin ↔
      p.support ⊆ q.support := by
  refine ⟨fun h i hi ↦ ?_, fun hsub v hv ↦ ?_⟩
  · by_contra hi_not
    have hqi0 : q i = 0 := (q.apply_eq_zero_iff i).2 hi_not
    have hsing : Pi.single i (1 : 𝕜) ∈
        LinearMap.ker (diagonal (fun j ↦ ((q j).toReal : 𝕜))).mulVecLin := by
      rw [LinearMap.mem_ker, mulVecLin_apply]
      ext j
      by_cases hji : j = i <;> simp [hji, hqi0]
    have hdp := LinearMap.mem_ker.mp (h hsing)
    have h0 := congrArg (fun u : d → 𝕜 ↦ u i) hdp
    simp only [mulVecLin_apply, mulVec_diagonal, Pi.single_eq_same, mul_one,
      Pi.zero_apply, RCLike.ofReal_eq_zero] at h0
    have hpi0 : p i = 0 := ((ENNReal.toReal_eq_zero_iff _).1 h0).resolve_right (p.apply_ne_top i)
    exact ((p.mem_support_iff i).1 hi) hpi0
  · rw [LinearMap.mem_ker, mulVecLin_apply] at hv ⊢
    ext i
    have hvi := congrArg (fun u : d → 𝕜 ↦ u i) hv
    simp only [mulVec_diagonal, Pi.zero_apply] at hvi ⊢
    by_cases hqi : q i = 0
    · have hpi : p i = 0 := by
        by_contra hne
        exact ((q.mem_support_iff i).1 (hsub ((p.mem_support_iff i).2 hne))) hqi
      simp [hpi]
    · have hqi_ne : ((q i).toReal : 𝕜) ≠ 0 :=
        RCLike.ofReal_ne_zero.mpr (ENNReal.toReal_pos hqi (q.apply_ne_top i)).ne'
      have hvi0 : v i = 0 := (mul_eq_zero.mp hvi).resolve_left hqi_ne
      simp [hvi0]

/-- Diagonal embedding preserves relative entropy:
`D(diag p ‖ diag q) = (pmfEKLDiv p q).toEReal`. -/
theorem relativeEntropy_diagonal_toReal (p q : PMF d) :
    relativeEntropy (diagonal (fun i ↦ ((p i).toReal : 𝕜)))
      (diagonal (fun i ↦ ((q i).toReal : 𝕜))) = (pmfEKLDiv p q).toEReal := by
  by_cases hsub : p.support ⊆ q.support
  · have hker := (ker_diagonal_toReal_le_iff (𝕜 := 𝕜) p q).2 hsub
    have hfin : pmfEKLDiv p q ≠ ∞ := (pmfEKLDiv_ne_top_iff p q).2 hsub
    rw [relativeEntropy_of_ker_le hker, cfc_diagonal, cfc_diagonal, ← ENNReal.ofReal_toReal hfin,
      EReal.coe_ennreal_ofReal, max_eq_left ENNReal.toReal_nonneg,
      toReal_pmfEKLDiv_eq_sum hsub, EReal.coe_eq_coe_iff, diagonal_sub,
      diagonal_mul_diagonal, trace_diagonal, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [← RCLike.ofReal_sub, ← RCLike.ofReal_mul, RCLike.ofReal_re]
    by_cases hpi : p i = 0
    · simp [hpi]
    · have hqi : q i ≠ 0 := hsub ((p.mem_support_iff i).2 hpi)
      have hp_pos : 0 < (p i).toReal := ENNReal.toReal_pos hpi (p.apply_ne_top i)
      have hq_pos : 0 < (q i).toReal := ENNReal.toReal_pos hqi (q.apply_ne_top i)
      rw [Real.log_div hp_pos.ne' hq_pos.ne']
  · have hnot : ¬ LinearMap.ker (diagonal (fun i ↦ ((q i).toReal : 𝕜))).mulVecLin ≤
        LinearMap.ker (diagonal (fun i ↦ ((p i).toReal : 𝕜))).mulVecLin := by
      rwa [ker_diagonal_toReal_le_iff]
    rw [relativeEntropy_of_not_ker_le hnot, (pmfEKLDiv_eq_top_iff p q).2 hsub,
      EReal.coe_ennreal_top]

end MatrixDiagonal

section ChannelDiagonal

variable {𝕜 X Y : Type*} [RCLike 𝕜] [Fintype X] [Fintype Y] [DecidableEq Y]

/-- Diagonal embedding preserves mutual information:
`holevoInfo p (fun x ↦ diag (W x)) = channelMutualInfoReal hp.toPMF W`. -/
theorem holevoInfo_diagonal_eq_channelMutualInfoReal {p : X → ℝ} (hp : IsProbDist p)
    (W : DiscreteChannel X Y) :
    holevoInfo p (fun x ↦ diagonal (fun y ↦ ((W x y).toReal : 𝕜))) =
      channelMutualInfoReal hp.toPMF W := by
  have hdiag_out : cqChannelOutput p (fun x ↦ diagonal (fun y ↦ ((W x y).toReal : 𝕜))) =
      diagonal (fun y ↦ ((channelOutputPMF hp.toPMF W y).toReal : 𝕜)) := by
    rw [cqChannelOutput_def]
    ext y₁ y₂
    simp only [Matrix.sum_apply, Matrix.smul_apply, RCLike.real_smul_eq_coe_mul]
    by_cases hy : y₁ = y₂
    · subst hy
      simp only [diagonal_apply_eq, toReal_channelOutputPMF_apply, RCLike.ofReal_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [hp.toReal_toPMF_apply, RCLike.ofReal_mul]
    · simp [hy]
  rw [holevoInfo_def, hdiag_out, vonNeumannEntropy_diagonal_toReal,
    channelMutualInfoReal_eq_sub_sum_pmfShannonEntropyReal]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [hp.toReal_toPMF_apply, vonNeumannEntropy_diagonal_toReal]

/-- Diagonal embedding preserves channel capacity:
`cqChannelCapacity (fun x ↦ diag (W x)) = classicalCapacity W`. -/
theorem cqChannelCapacity_diagonal_eq_classicalCapacity (W : DiscreteChannel X Y) :
    cqChannelCapacity (𝕜 := 𝕜) (fun x ↦ diagonal (fun y ↦ ((W x y).toReal : 𝕜))) =
      classicalCapacity W := by
  rw [cqChannelCapacity_def, classicalCapacity_def]
  by_cases hne : Nonempty X
  · let x₀ := hne.some
    have hneProb : Nonempty {p : X → ℝ // IsProbDist p} :=
      ⟨⟨(PMF.pure x₀).toProbDist, (PMF.pure x₀).isProbDist_toProbDist⟩⟩
    refine le_antisymm ?_ ?_
    · refine ciSup_le fun p ↦ ?_
      rw [holevoInfo_diagonal_eq_channelMutualInfoReal p.2 W]
      exact le_ciSup (bddAbove_range_channelMutualInfoReal W) p.2.toPMF
    · refine ciSup_le fun p ↦ ?_
      have hle := holevoInfo_diagonal_eq_channelMutualInfoReal (𝕜 := 𝕜) p.isProbDist_toProbDist W
      rw [p.toPMF_toProbDist] at hle
      rw [← hle]
      exact le_ciSup (bddAbove_range_holevoInfo fun x ↦ isDensityMatrix_diagonal_toReal (W x))
        ⟨p.toProbDist, p.isProbDist_toProbDist⟩
  · have hEmp : IsEmpty X := not_nonempty_iff.mp hne
    have hEmpProb : IsEmpty {p : X → ℝ // IsProbDist p} :=
      ⟨fun p ↦ hEmp.elim p.2.nonempty.some⟩
    have hEmpPMF : IsEmpty (PMF X) := ⟨fun p ↦ hEmp.elim p.support_nonempty.some⟩
    rw [iSup_of_empty', iSup_of_empty']

end ChannelDiagonal

example :
    cqChannelCapacity (𝕜 := ℂ)
        (fun x ↦ diagonal (fun y ↦
          ((binarySymmetricChannel (1 / 4) (by norm_num) (by norm_num) x y).toReal : ℂ))) =
      Real.log 2 - Real.binEntropy (1 / 4) :=
  (cqChannelCapacity_diagonal_eq_classicalCapacity (𝕜 := ℂ)
    (binarySymmetricChannel (1 / 4) (by norm_num) (by norm_num))).trans
    (classicalCapacity_binarySymmetricChannel (1 / 4) (by norm_num) (by norm_num))

end PaperLib.InformationTheory.ChannelCapacity
