module

public import PaperLib.AlgebraicGeometry.Real.RealDessin.Harmonic
public import Mathlib.Data.Set.Card
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.UnitInterval

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Complex.RealDeriv
import TauCeti.Analysis.Analytic.Inverse
import TauCeti.Topology.ConnectedComponents

/-!
# Split Real Rational Maps: Upper-Half-Plane Branches and $1$-Point Characterization

Upper-half-plane branch-component theory for regular split real rational maps
$\varphi(z) = c \prod_{k \in \iota} (a_k + b_k z)^{\lambda_k}$ with $|\iota| \ge 2$ whose finite
non-special critical points are all real:

* Positive-determinant real Möbius action on $\mathbb{H}$, the $\det = 1$ rotation exchanging
  $\infty$ and $0$, and projective non-special critical points on $\mathbb{RP}^1$.
* Upper dessin $\Gamma_+ = \{z \in \mathbb{H} \mid \widehat{\varphi}(z) \in \mathbb{RP}^1\}$,
  branch components, boundary incidence, pair branch sets and counts, dessin neighbors, and
  upper branch arcs, with inversion and positive-determinant Möbius covariance.
* Constancy of the harmonic argument $\Theta = m \pi$ along each branch component, finiteness of
  projective fibers, exclusion of regular real boundary points, global injectivity and interval
  homeomorphism $\varphi|_B : B \xrightarrow{\sim} J \subseteq \mathbb{R} \setminus \{0\}$, and
  the unique $1$-point characterization on zero--pole upper branches.

## Main declarations

* `RealDessin.rotMatrix`, `RealDessin.mobiusComplex`, `RealDessin.IsPosDet.inv`
* `RealDessin.SplitRatMap.IsProjNonSpecialCritPoint`,
  `RealDessin.SplitRatMap.isProjNonSpecialCritPoint_mobiusPullback_iff`
* `RealDessin.SplitRatMap.upperDessinSet`, `RealDessin.SplitRatMap.upperBranchComponents`,
  `RealDessin.SplitRatMap.incidentUpperComponents`, `RealDessin.SplitRatMap.upperPairBranchSet`,
  `RealDessin.SplitRatMap.upperPairBranchCount`, `RealDessin.SplitRatMap.AreDessinNeighbors`,
  `RealDessin.SplitRatMap.IsUpperBranchArc`
* `RealDessin.SplitRatMap.upperPairBranchSet_inv_eq`,
  `RealDessin.SplitRatMap.upperPairBranchSet_mobiusPullback_eq`
* `RealDessin.SplitRatMap.exists_harmonicArg_eq_int_mul_pi_on_upperBranchComponent`,
  `RealDessin.SplitRatMap.finite_preimage_evalProj_singleton`,
  `RealDessin.SplitRatMap.incidentUpperComponents_eq_empty_of_not_special_not_crit`,
  `RealDessin.SplitRatMap.exists_homeomorph_interval_of_mem_upperBranchComponents`,
  `RealDessin.SplitRatMap.injOn_evalComplex_of_mem_upperBranchComponents`,
  `RealDessin.SplitRatMap.subsingleton_onePoint_on_upperBranchComponent`,
  `RealDessin.SplitRatMap.existsUnique_onePoint_on_upperBranchComponent_iff`
-/

public section

open Filter Set Topology
open scoped ComplexConjugate OnePoint Polynomial unitInterval

namespace RealDessin

/-! ### Positive-determinant Möbius action on $\mathbb{H}$ and $\det = 1$ rotation -/

section MobiusUpperHalf

private def rotMat : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0]

private def rotMatInv : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -1, 0]

/-- The determinant-$1$ rotation matrix $\begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix} \in
\mathrm{GL}_2(\mathbb{R})$, inducing $z \mapsto -z^{-1}$ and preserving $\mathbb{H}$. -/
def rotMatrix : GL (Fin 2) ℝ :=
  ⟨rotMat, rotMatInv,
    by ext i j; fin_cases i <;> fin_cases j <;> simp [rotMat, rotMatInv, Matrix.mul_apply],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [rotMat, rotMatInv, Matrix.mul_apply]⟩

lemma isPosDet_rotMatrix : IsPosDet rotMatrix := by
  rw [isPosDet_iff, Matrix.det_fin_two]; simp [rotMatrix, rotMat]

@[simp, grind =] lemma mobiusActionReal_rotMatrix_infty :
    mobiusActionReal rotMatrix ∞ = ((0 : ℝ) : OnePoint ℝ) := by
  rw [mobiusActionReal_infty_of_ne_zero (by simp [rotMatrix, rotMat])]; simp [rotMatrix, rotMat]

@[simp, grind =] lemma mobiusActionReal_rotMatrix_zero :
    mobiusActionReal rotMatrix ((0 : ℝ) : OnePoint ℝ) = ∞ := by
  rw [mobiusActionReal_coe_of_eq_zero]; simp [rotMatrix, rotMat]

@[simp, grind =] lemma mobiusActionReal_rotMatrix_inv_infty :
    mobiusActionReal rotMatrix⁻¹ ∞ = ((0 : ℝ) : OnePoint ℝ) := by
  rw [mobiusActionReal_infty_of_ne_zero (by simp [rotMatrix, rotMatInv])]
  simp [rotMatrix, rotMatInv]

@[simp, grind =] lemma mobiusActionReal_rotMatrix_inv_zero :
    mobiusActionReal rotMatrix⁻¹ ((0 : ℝ) : OnePoint ℝ) = ∞ := by
  rw [mobiusActionReal_coe_of_eq_zero]; simp [rotMatrix, rotMatInv]

/-- The inverse of a positive-determinant matrix in $\mathrm{GL}_2(\mathbb{R})$ has positive
determinant. -/
theorem IsPosDet.inv {M : GL (Fin 2) ℝ} (hM : IsPosDet M) : IsPosDet M⁻¹ := by
  rw [isPosDet_iff] at hM ⊢
  have hmul : M.1.det * (M⁻¹).1.det = 1 := by
    rw [← Matrix.det_mul, show M.1 * (M⁻¹).1 = (M * M⁻¹).1 from rfl, mul_inv_cancel,
      Units.val_one, Matrix.det_one]
  nlinarith

/-- Affine complex formula $(a z + b) / (c z + d)$ for $M \in \mathrm{GL}_2(\mathbb{R})$. -/
noncomputable def mobiusComplex (M : GL (Fin 2) ℝ) (z : ℂ) : ℂ :=
  ((M.1 0 0 : ℂ) * z + (M.1 0 1 : ℂ)) / ((M.1 1 0 : ℂ) * z + (M.1 1 1 : ℂ))

lemma mobiusComplex_def (M : GL (Fin 2) ℝ) (z : ℂ) :
    mobiusComplex M z =
      ((M.1 0 0 : ℂ) * z + (M.1 0 1 : ℂ)) / ((M.1 1 0 : ℂ) * z + (M.1 1 1 : ℂ)) := (rfl)

lemma mobiusDen_ne_zero_of_im_ne_zero (M : GL (Fin 2) ℝ) {z : ℂ} (hz : z.im ≠ 0) :
    (M.1 1 0 : ℂ) * z + (M.1 1 1 : ℂ) ≠ 0 := fun h0 ↦ by
  have hc : M.1 1 0 = 0 :=
    (mul_eq_zero.mp (by simpa using congr_arg Complex.im h0)).resolve_right hz
  have hd : M.1 1 1 = 0 := by simpa [hc] using h0
  have hdet := M.det_ne_zero; rw [Matrix.det_fin_two, hc, hd] at hdet; simp at hdet

lemma mobiusAction_coe_eq_mobiusComplex (M : GL (Fin 2) ℝ) {z : ℂ}
    (hden : (M.1 1 0 : ℂ) * z + (M.1 1 1 : ℂ) ≠ 0) :
    mobiusAction M (z : OnePoint ℂ) = (mobiusComplex M z : OnePoint ℂ) :=
  mobiusAction_coe_of_ne_zero hden

lemma mobiusAction_coe_eq_mobiusComplex_of_im_ne_zero (M : GL (Fin 2) ℝ) {z : ℂ}
    (hz : z.im ≠ 0) :
    mobiusAction M (z : OnePoint ℂ) = (mobiusComplex M z : OnePoint ℂ) :=
  mobiusAction_coe_of_ne_zero (mobiusDen_ne_zero_of_im_ne_zero M hz)

lemma mobiusComplex_mem_upperHalfSet {M : GL (Fin 2) ℝ} (hM : IsPosDet M) {z : ℂ}
    (hz : z ∈ upperHalfSet) : mobiusComplex M z ∈ upperHalfSet := by
  obtain ⟨w, hw, hEq⟩ := mobiusAction_mem_upperHalfSet hM hz
  have h1 := mobiusAction_coe_eq_mobiusComplex_of_im_ne_zero M
    ((mem_upperHalfSet_iff z).mp hz).ne'
  rw [OnePoint.coe_injective (h1.symm.trans hEq)]; exact hw

lemma mobiusComplex_inv_mobiusComplex {M : GL (Fin 2) ℝ} (hM : IsPosDet M) {z : ℂ}
    (hz : z ∈ upperHalfSet) : mobiusComplex M⁻¹ (mobiusComplex M z) = z := by
  apply OnePoint.coe_injective
  rw [← mobiusAction_coe_eq_mobiusComplex_of_im_ne_zero M⁻¹
        ((mem_upperHalfSet_iff _).mp (mobiusComplex_mem_upperHalfSet hM hz)).ne',
      ← mobiusAction_coe_eq_mobiusComplex_of_im_ne_zero M
        ((mem_upperHalfSet_iff z).mp hz).ne',
      mobiusAction_inv_mobiusAction]

lemma mobiusComplex_mobiusComplex_inv {M : GL (Fin 2) ℝ} (hM : IsPosDet M) {z : ℂ}
    (hz : z ∈ upperHalfSet) : mobiusComplex M (mobiusComplex M⁻¹ z) = z := by
  simpa using mobiusComplex_inv_mobiusComplex hM.inv hz

lemma continuousOn_mobiusComplex_upperHalfSet (M : GL (Fin 2) ℝ) :
    ContinuousOn (mobiusComplex M) upperHalfSet :=
  (continuousOn_const.mul continuousOn_id |>.add continuousOn_const).div
    (continuousOn_const.mul continuousOn_id |>.add continuousOn_const)
    fun _ hz ↦ mobiusDen_ne_zero_of_im_ne_zero M ((mem_upperHalfSet_iff _).mp hz).ne'

lemma hasDerivAt_mobiusComplex (M : GL (Fin 2) ℝ) {z : ℂ}
    (hden : (M.1 1 0 : ℂ) * z + (M.1 1 1 : ℂ) ≠ 0) :
    HasDerivAt (mobiusComplex M)
      ((M.1.det : ℂ) / ((M.1 1 0 : ℂ) * z + (M.1 1 1 : ℂ)) ^ 2) z := by
  have h1 : HasDerivAt (fun w : ℂ ↦ (M.1 0 0 : ℂ) * w + (M.1 0 1 : ℂ)) (M.1 0 0 : ℂ) z := by
    simpa using ((hasDerivAt_id z).const_mul (M.1 0 0 : ℂ)).add_const (M.1 0 1 : ℂ)
  have h2 : HasDerivAt (fun w : ℂ ↦ (M.1 1 0 : ℂ) * w + (M.1 1 1 : ℂ)) (M.1 1 0 : ℂ) z := by
    simpa using ((hasDerivAt_id z).const_mul (M.1 1 0 : ℂ)).add_const (M.1 1 1 : ℂ)
  refine (h1.div h2 hden).congr_deriv ?_
  rw [Matrix.det_fin_two, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_mul]
  congr 1; ring

/-- Positive-determinant real Möbius transformations preserve `upperHalfProj`. -/
theorem image_mobiusAction_upperHalfProj {M : GL (Fin 2) ℝ} (hM : IsPosDet M) :
    mobiusAction M '' upperHalfProj = upperHalfProj := by
  ext p; constructor
  · rintro ⟨q, hq, rfl⟩
    induction q using OnePoint.rec with
    | infty => exact (infty_notMem_upperHalfProj hq).elim
    | coe z =>
      have hz : z ∈ upperHalfSet :=
        (mem_upperHalfSet_iff z).mpr ((coe_mem_upperHalfProj_iff z).mp hq)
      rw [mobiusAction_coe_eq_mobiusComplex_of_im_ne_zero M ((mem_upperHalfSet_iff z).mp hz).ne',
        coe_mem_upperHalfProj_iff]
      exact (mem_upperHalfSet_iff _).mp (mobiusComplex_mem_upperHalfSet hM hz)
  · intro hp
    induction p using OnePoint.rec with
    | infty => exact (infty_notMem_upperHalfProj hp).elim
    | coe z =>
      have hz : z ∈ upperHalfSet :=
        (mem_upperHalfSet_iff z).mpr ((coe_mem_upperHalfProj_iff z).mp hp)
      have hinv := mobiusComplex_mem_upperHalfSet hM.inv hz
      refine ⟨(mobiusComplex M⁻¹ z : OnePoint ℂ),
        (coe_mem_upperHalfProj_iff _).mpr ((mem_upperHalfSet_iff _).mp hinv), ?_⟩
      rw [mobiusAction_coe_eq_mobiusComplex_of_im_ne_zero M ((mem_upperHalfSet_iff _).mp hinv).ne',
        mobiusComplex_mobiusComplex_inv hM hz]

end MobiusUpperHalf

/-! ### Projective non-special critical points on $\mathbb{RP}^1$ -/

section ProjCritPoints

namespace SplitRatMap

variable {ι : Type*} [Fintype ι]

lemma factorEval_ne_zero_of_im_ne_zero {φ : SplitRatMap ι} (hφ : φ.IsRegular) {z : ℂ}
    (hz : z.im ≠ 0) (k : ι) : φ.factorEval k z ≠ 0 := fun h0 ↦ by
  have h1 := (factorEval_eq_zero_iff (hφ.factor_nontrivial k) z).mp h0
  exact hz ((coe_mem_realProjLine_iff z).mp (h1 ▸ embedRealProj_mem_realProjLine _))

lemma evalProj_coe_of_im_ne_zero {φ : SplitRatMap ι} (hφ : φ.IsRegular) {z : ℂ} (hz : z.im ≠ 0) :
    φ.evalProj (z : OnePoint ℂ) = (φ.evalComplex z : OnePoint ℂ) :=
  evalProj_coe_of_forall_ne_zero φ (factorEval_ne_zero_of_im_ne_zero hφ hz)

private lemma evalComplex_mobiusPullback_eq {φ : SplitRatMap ι} (hφ : φ.IsRegular)
    (M : GL (Fin 2) ℝ) {w : ℂ} (hw : (M.1 1 0 : ℂ) * w + (M.1 1 1 : ℂ) ≠ 0) :
    (φ.mobiusPullback M).evalComplex w = φ.evalComplex (mobiusComplex M w) := by
  simp only [evalComplex_def, mobiusPullback_leadConst, mobiusPullback_mult]
  congr 1
  have hc : ∏ k : ι, ((M.1 1 0 : ℂ) * w + (M.1 1 1 : ℂ)) ^ φ.mult k = 1 := by
    have : ∀ s : Finset ι, ∏ k ∈ s, ((M.1 1 0 : ℂ) * w + (M.1 1 1 : ℂ)) ^ φ.mult k =
        ((M.1 1 0 : ℂ) * w + (M.1 1 1 : ℂ)) ^ (∑ k ∈ s, φ.mult k) := fun s ↦ by
      classical
      induction s using Finset.induction with
      | empty => simp
      | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add₀ hw]
    rw [this Finset.univ, hφ.sum_mult_eq_zero, zpow_zero]
  simp_rw [factorEval_mobiusPullback_of_den_ne_zero M φ _ hw, mobiusComplex_def,
    mul_zpow, Finset.prod_mul_distrib, hc, one_mul]

lemma isNonSpecialCritPoint_mobiusPullback_iff_of_den_ne_zero {φ : SplitRatMap ι} (hφ : φ.IsRegular)
    (M : GL (Fin 2) ℝ) {z : ℂ} (hden : (M.1 1 0 : ℂ) * z + (M.1 1 1 : ℂ) ≠ 0) :
    (φ.mobiusPullback M).IsNonSpecialCritPoint z ↔
      φ.IsNonSpecialCritPoint (mobiusComplex M z) := by
  have hfac_iff : (∀ k : ι, (φ.mobiusPullback M).factorEval k z ≠ 0) ↔
      (∀ k : ι, φ.factorEval k (mobiusComplex M z) ≠ 0) :=
    forall_congr' fun k ↦ by
      rw [factorEval_mobiusPullback_of_den_ne_zero M φ k hden, mobiusComplex_def,
        mul_ne_zero_iff, and_iff_right hden]
  have hcomp_eq : (φ.mobiusPullback M).evalComplex =ᶠ[𝓝 z]
      fun w ↦ φ.evalComplex (mobiusComplex M w) := by
    have hden_ev := (continuous_const.mul continuous_id |>.add continuous_const)
      |>.continuousAt.eventually_ne hden
    filter_upwards [hden_ev] with w hw using evalComplex_mobiusPullback_eq hφ M hw
  have hderiv : (∀ k : ι, φ.factorEval k (mobiusComplex M z) ≠ 0) →
      deriv (φ.mobiusPullback M).evalComplex z = deriv φ.evalComplex (mobiusComplex M z) *
        ((M.1.det : ℂ) / ((M.1 1 0 : ℂ) * z + (M.1 1 1 : ℂ)) ^ 2) := fun hfac ↦ by
    rw [hcomp_eq.deriv_eq]
    exact ((φ.hasDerivAt_evalComplex hfac).differentiableAt.hasDerivAt.comp z
      (hasDerivAt_mobiusComplex M hden)).deriv
  have hdet_ne : (M.1.det : ℂ) / ((M.1 1 0 : ℂ) * z + (M.1 1 1 : ℂ)) ^ 2 ≠ 0 :=
    div_ne_zero (Complex.ofReal_ne_zero.mpr M.det_ne_zero) (pow_ne_zero 2 hden)
  rw [isNonSpecialCritPoint_iff, isNonSpecialCritPoint_iff]
  exact ⟨fun ⟨hM, hdM⟩ ↦ ⟨hfac_iff.mp hM,
      (mul_eq_zero.mp (hderiv (hfac_iff.mp hM) ▸ hdM)).resolve_right hdet_ne⟩,
    fun ⟨h, hd⟩ ↦ ⟨hfac_iff.mpr h, by rw [hderiv h, hd, zero_mul]⟩⟩

/-- Predicate that $p \in \mathbb{RP}^1$ is a projective non-special critical point of $\varphi$:
at finite $x \in \mathbb{R}$ this means `φ.IsNonSpecialCritPoint x`, and at $\infty$ this means
$0$ is a finite non-special critical point of $\varphi \circ \mathrm{rotMatrix}$. -/
def IsProjNonSpecialCritPoint (φ : SplitRatMap ι) (p : OnePoint ℝ) : Prop :=
  OnePoint.rec ((φ.mobiusPullback rotMatrix).IsNonSpecialCritPoint 0)
    (fun x : ℝ ↦ φ.IsNonSpecialCritPoint (x : ℂ)) p

@[simp, grind =] lemma isProjNonSpecialCritPoint_coe (φ : SplitRatMap ι) (x : ℝ) :
    φ.IsProjNonSpecialCritPoint (x : OnePoint ℝ) ↔ φ.IsNonSpecialCritPoint (x : ℂ) := Iff.rfl

lemma isProjNonSpecialCritPoint_infty (φ : SplitRatMap ι) :
    φ.IsProjNonSpecialCritPoint ∞ ↔ (φ.mobiusPullback rotMatrix).IsNonSpecialCritPoint 0 := Iff.rfl

/-- Real Möbius covariance of `IsProjNonSpecialCritPoint`. -/
theorem isProjNonSpecialCritPoint_mobiusPullback_iff {φ : SplitRatMap ι} (hφ : φ.IsRegular)
    (M : GL (Fin 2) ℝ) (p : OnePoint ℝ) :
    (φ.mobiusPullback M).IsProjNonSpecialCritPoint p ↔
      φ.IsProjNonSpecialCritPoint (mobiusActionReal M p) := by
  have hfin_to_fin : ∀ (ψ : SplitRatMap ι), ψ.IsRegular → ∀ (N : GL (Fin 2) ℝ) (x : ℝ),
      N.1 1 0 * x + N.1 1 1 ≠ 0 →
      ((ψ.mobiusPullback N).IsNonSpecialCritPoint (x : ℂ) ↔
        ψ.IsNonSpecialCritPoint
          (((N.1 0 0 * x + N.1 0 1) / (N.1 1 0 * x + N.1 1 1) : ℝ) : ℂ)) :=
    fun ψ hψ N x hden ↦ by
      have hdenC : (N.1 1 0 : ℂ) * (x : ℂ) + (N.1 1 1 : ℂ) ≠ 0 := by
        simpa [← Complex.ofReal_mul, ← Complex.ofReal_add] using Complex.ofReal_ne_zero.mpr hden
      rw [isNonSpecialCritPoint_mobiusPullback_iff_of_den_ne_zero hψ N hdenC, mobiusComplex_def]
      simp [Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_mul]
  have hfin_to_inf : ∀ (ψ : SplitRatMap ι), ψ.IsRegular → ∀ (N : GL (Fin 2) ℝ) (x : ℝ),
      N.1 1 0 * x + N.1 1 1 = 0 →
      ((ψ.mobiusPullback N).IsNonSpecialCritPoint (x : ℂ) ↔
        (ψ.mobiusPullback rotMatrix).IsNonSpecialCritPoint 0) := fun ψ hψ N x hden ↦ by
    have hnum_ne : N.1 0 0 * x + N.1 0 1 ≠ 0 := fun hnum ↦ N.det_ne_zero <| by
      rw [Matrix.det_fin_two]; linear_combination N.1 0 0 * hden - N.1 1 0 * hnum
    have hden' : (rotMatrix⁻¹ * N).1 1 0 * x + (rotMatrix⁻¹ * N).1 1 1 ≠ 0 := by
      have : (rotMatrix⁻¹ * N).1 1 0 * x + (rotMatrix⁻¹ * N).1 1 1 = -(N.1 0 0 * x + N.1 0 1) := by
        simp [rotMatrix, rotMatInv, Matrix.mul_apply, Fin.sum_univ_two]; ring
      rw [this]; exact neg_ne_zero.mpr hnum_ne
    have hval0 : ((rotMatrix⁻¹ * N).1 0 0 * x + (rotMatrix⁻¹ * N).1 0 1) /
        ((rotMatrix⁻¹ * N).1 1 0 * x + (rotMatrix⁻¹ * N).1 1 1) = 0 := by
      have : (rotMatrix⁻¹ * N).1 0 0 * x + (rotMatrix⁻¹ * N).1 0 1 = N.1 1 0 * x + N.1 1 1 := by
        simp [rotMatrix, rotMatInv, Matrix.mul_apply, Fin.sum_univ_two]
      rw [this, hden, zero_div]
    rw [show ψ.mobiusPullback N = (ψ.mobiusPullback rotMatrix).mobiusPullback (rotMatrix⁻¹ * N)
        by rw [← mobiusPullback_mul, mul_inv_cancel_left],
      hfin_to_fin _ (hψ.mobiusPullback rotMatrix) _ x hden', hval0, Complex.ofReal_zero]
  induction p using OnePoint.rec with
  | coe x =>
    by_cases hden : M.1 1 0 * x + M.1 1 1 = 0
    · rw [isProjNonSpecialCritPoint_coe, mobiusActionReal_coe_of_eq_zero hden,
        isProjNonSpecialCritPoint_infty]; exact hfin_to_inf φ hφ M x hden
    · rw [isProjNonSpecialCritPoint_coe, mobiusActionReal_coe_of_ne_zero hden,
        isProjNonSpecialCritPoint_coe]; exact hfin_to_fin φ hφ M x hden
  | infty =>
    rw [isProjNonSpecialCritPoint_infty, ← mobiusPullback_mul]
    by_cases hc : M.1 1 0 = 0
    · rw [mobiusActionReal_infty_of_eq_zero hc, isProjNonSpecialCritPoint_infty]
      simpa using hfin_to_inf φ hφ (M * rotMatrix) 0 (by
        simp [rotMatrix, rotMat, Matrix.mul_apply, Fin.sum_univ_two, hc])
    · rw [mobiusActionReal_infty_of_ne_zero hc, isProjNonSpecialCritPoint_coe]
      have hden : (M * rotMatrix).1 1 0 * 0 + (M * rotMatrix).1 1 1 ≠ 0 := by
        simp [rotMatrix, rotMat, Matrix.mul_apply, Fin.sum_univ_two, hc]
      have hval : ((M * rotMatrix).1 0 0 * 0 + (M * rotMatrix).1 0 1) /
          ((M * rotMatrix).1 1 0 * 0 + (M * rotMatrix).1 1 1) = M.1 0 0 / M.1 1 0 := by
        simp [rotMatrix, rotMat, Matrix.mul_apply, Fin.sum_univ_two]
      have h1 := hfin_to_fin φ hφ (M * rotMatrix) 0 hden
      rwa [Complex.ofReal_zero, hval] at h1

end SplitRatMap

end ProjCritPoints

/-! ### Upper dessin set, branch components, incidence, neighbors, and arcs -/

section UpperBranchDefs

namespace SplitRatMap

variable {ι : Type*} [Fintype ι]

/-- The upper-half-plane dessin set
$\Gamma_+ = \{z \in \mathbb{H} \mid \widehat{\varphi}(z) \in \mathbb{RP}^1\}$. -/
noncomputable def upperDessinSet (φ : SplitRatMap ι) : Set ℂ :=
  {z : ℂ | 0 < z.im ∧ ((z : OnePoint ℂ) ∈ φ.dessinSet)}

lemma upperDessinSet_def (φ : SplitRatMap ι) :
    φ.upperDessinSet = {z : ℂ | 0 < z.im ∧ ((z : OnePoint ℂ) ∈ φ.dessinSet)} := (rfl)

@[simp, grind =] lemma mem_upperDessinSet_iff (φ : SplitRatMap ι) (z : ℂ) :
    z ∈ φ.upperDessinSet ↔ 0 < z.im ∧ ((z : OnePoint ℂ) ∈ φ.dessinSet) := Iff.rfl

lemma upperDessinSet_subset_upperHalfSet (φ : SplitRatMap ι) :
    φ.upperDessinSet ⊆ upperHalfSet := fun _ hz ↦ (mem_upperHalfSet_iff _).mpr hz.1

/-- Connected components of the upper-half-plane dessin $\Gamma_+$. -/
noncomputable def upperBranchComponents (φ : SplitRatMap ι) : Set (Set ℂ) :=
  {B : Set ℂ | ∃ z ∈ φ.upperDessinSet, B = connectedComponentIn φ.upperDessinSet z}

lemma upperBranchComponents_def (φ : SplitRatMap ι) :
    φ.upperBranchComponents =
      {B : Set ℂ | ∃ z ∈ φ.upperDessinSet, B = connectedComponentIn φ.upperDessinSet z} := (rfl)

@[simp, grind =] lemma mem_upperBranchComponents_iff (φ : SplitRatMap ι) (B : Set ℂ) :
    B ∈ φ.upperBranchComponents ↔
      ∃ z ∈ φ.upperDessinSet, B = connectedComponentIn φ.upperDessinSet z := Iff.rfl

lemma connectedComponentIn_mem_upperBranchComponents {φ : SplitRatMap ι} {z : ℂ}
    (hz : z ∈ φ.upperDessinSet) :
    connectedComponentIn φ.upperDessinSet z ∈ φ.upperBranchComponents := ⟨z, hz, rfl⟩

lemma subset_upperDessinSet_of_mem_upperBranchComponents {φ : SplitRatMap ι} {B : Set ℂ}
    (hB : B ∈ φ.upperBranchComponents) : B ⊆ φ.upperDessinSet := by
  rcases hB with ⟨z, _, rfl⟩; exact connectedComponentIn_subset _ _

lemma nonempty_of_mem_upperBranchComponents {φ : SplitRatMap ι} {B : Set ℂ}
    (hB : B ∈ φ.upperBranchComponents) : B.Nonempty := by
  rcases hB with ⟨z, hz, rfl⟩; exact ⟨z, mem_connectedComponentIn hz⟩

lemma isPreconnected_of_mem_upperBranchComponents {φ : SplitRatMap ι} {B : Set ℂ}
    (hB : B ∈ φ.upperBranchComponents) : IsPreconnected B := by
  rcases hB with ⟨_, _, rfl⟩; exact isPreconnected_connectedComponentIn

lemma isConnected_of_mem_upperBranchComponents {φ : SplitRatMap ι} {B : Set ℂ}
    (hB : B ∈ φ.upperBranchComponents) : IsConnected B :=
  ⟨nonempty_of_mem_upperBranchComponents hB, isPreconnected_of_mem_upperBranchComponents hB⟩

lemma disjoint_or_eq_of_mem_upperBranchComponents {φ : SplitRatMap ι} {B₁ B₂ : Set ℂ}
    (hB₁ : B₁ ∈ φ.upperBranchComponents) (hB₂ : B₂ ∈ φ.upperBranchComponents) :
    Disjoint B₁ B₂ ∨ B₁ = B₂ := by
  rcases hB₁ with ⟨z₁, _, rfl⟩; rcases hB₂ with ⟨z₂, _, rfl⟩
  by_cases hne : (connectedComponentIn φ.upperDessinSet z₁ ∩
      connectedComponentIn φ.upperDessinSet z₂).Nonempty
  · rcases hne with ⟨w, hw₁, hw₂⟩
    exact Or.inr ((connectedComponentIn_eq hw₁).trans (connectedComponentIn_eq hw₂).symm)
  · exact Or.inl (Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hne))

/-- Upper-half-plane branch components incident to a real projective point $p \in \mathbb{RP}^1$. -/
noncomputable def incidentUpperComponents (φ : SplitRatMap ι) (p : OnePoint ℝ) : Set (Set ℂ) :=
  {B ∈ φ.upperBranchComponents | embedRealProj p ∈ closure ((↑) '' B : Set (OnePoint ℂ))}

lemma incidentUpperComponents_def (φ : SplitRatMap ι) (p : OnePoint ℝ) :
    φ.incidentUpperComponents p =
      {B ∈ φ.upperBranchComponents | embedRealProj p ∈ closure ((↑) '' B : Set (OnePoint ℂ))} :=
  (rfl)

@[simp, grind =] lemma mem_incidentUpperComponents_iff (φ : SplitRatMap ι) (p : OnePoint ℝ)
    (B : Set ℂ) :
    B ∈ φ.incidentUpperComponents p ↔
      B ∈ φ.upperBranchComponents ∧ embedRealProj p ∈ closure ((↑) '' B : Set (OnePoint ℂ)) :=
  Iff.rfl

/-- Upper-half-plane branch components joining distinct real projective points $p \neq q$. -/
noncomputable def upperPairBranchSet (φ : SplitRatMap ι) (p q : OnePoint ℝ) : Set (Set ℂ) :=
  {B ∈ φ.upperBranchComponents |
    p ≠ q ∧ B ∈ φ.incidentUpperComponents p ∧ B ∈ φ.incidentUpperComponents q}

lemma upperPairBranchSet_def (φ : SplitRatMap ι) (p q : OnePoint ℝ) :
    φ.upperPairBranchSet p q =
      {B ∈ φ.upperBranchComponents |
        p ≠ q ∧ B ∈ φ.incidentUpperComponents p ∧ B ∈ φ.incidentUpperComponents q} := (rfl)

@[simp, grind =] lemma mem_upperPairBranchSet_iff (φ : SplitRatMap ι) (p q : OnePoint ℝ)
    (B : Set ℂ) :
    B ∈ φ.upperPairBranchSet p q ↔
      p ≠ q ∧ B ∈ φ.incidentUpperComponents p ∧ B ∈ φ.incidentUpperComponents q :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨h.2.1.1, h⟩⟩

lemma upperPairBranchSet_comm (φ : SplitRatMap ι) (p q : OnePoint ℝ) :
    φ.upperPairBranchSet p q = φ.upperPairBranchSet q p := by
  ext B; simp only [mem_upperPairBranchSet_iff]
  exact ⟨fun ⟨hne, hp, hq⟩ ↦ ⟨hne.symm, hq, hp⟩, fun ⟨hne, hq, hp⟩ ↦ ⟨hne.symm, hp, hq⟩⟩

/-- Number of upper-half-plane dessin branches joining $p$ and $q$ in $\mathbb{RP}^1$. -/
noncomputable def upperPairBranchCount (φ : SplitRatMap ι) (p q : OnePoint ℝ) : ℕ :=
  (φ.upperPairBranchSet p q).ncard

lemma upperPairBranchCount_def (φ : SplitRatMap ι) (p q : OnePoint ℝ) :
    φ.upperPairBranchCount p q = (φ.upperPairBranchSet p q).ncard := (rfl)

lemma upperPairBranchCount_comm (φ : SplitRatMap ι) (p q : OnePoint ℝ) :
    φ.upperPairBranchCount p q = φ.upperPairBranchCount q p := by
  rw [upperPairBranchCount_def, upperPairBranchCount_def, upperPairBranchSet_comm]

/-- Predicate that $p, q \in \mathbb{RP}^1$ are joined by an upper-half-plane dessin branch. -/
def AreDessinNeighbors (φ : SplitRatMap ι) (p q : OnePoint ℝ) : Prop :=
  (φ.upperPairBranchSet p q).Nonempty

lemma areDessinNeighbors_def (φ : SplitRatMap ι) (p q : OnePoint ℝ) :
    φ.AreDessinNeighbors p q ↔ (φ.upperPairBranchSet p q).Nonempty := Iff.rfl

lemma AreDessinNeighbors.symm {φ : SplitRatMap ι} {p q : OnePoint ℝ}
    (h : φ.AreDessinNeighbors p q) : φ.AreDessinNeighbors q p := by
  rwa [areDessinNeighbors_def, upperPairBranchSet_comm]

lemma areDessinNeighbors_symm (φ : SplitRatMap ι) (p q : OnePoint ℝ) :
    φ.AreDessinNeighbors p q ↔ φ.AreDessinNeighbors q p :=
  ⟨AreDessinNeighbors.symm, AreDessinNeighbors.symm⟩

lemma AreDessinNeighbors.ne {φ : SplitRatMap ι} {p q : OnePoint ℝ}
    (h : φ.AreDessinNeighbors p q) : p ≠ q := by
  rcases h with ⟨_, hB⟩; exact ((mem_upperPairBranchSet_iff φ p q _).mp hB).1

/-- Predicate that a continuous curve $\gamma : [0, 1] \to \mathbb{CP}^1$ is a simple
upper-half-plane dessin branch arc from $p$ to $q$ in $\mathbb{RP}^1$. -/
def IsUpperBranchArc (φ : SplitRatMap ι) (p q : OnePoint ℝ)
    (γ : C(unitInterval, OnePoint ℂ)) : Prop :=
  Function.Injective γ ∧ γ 0 = embedRealProj p ∧ γ 1 = embedRealProj q ∧
    ∀ t : unitInterval, (0 : ℝ) < (t : ℝ) → (t : ℝ) < 1 →
      ∃ z ∈ φ.upperDessinSet, γ t = (z : OnePoint ℂ)

@[simp, grind =] lemma isUpperBranchArc_iff (φ : SplitRatMap ι) (p q : OnePoint ℝ)
    (γ : C(unitInterval, OnePoint ℂ)) :
    φ.IsUpperBranchArc p q γ ↔
      Function.Injective γ ∧ γ 0 = embedRealProj p ∧ γ 1 = embedRealProj q ∧
        ∀ t : unitInterval, (0 : ℝ) < (t : ℝ) → (t : ℝ) < 1 →
          ∃ z ∈ φ.upperDessinSet, γ t = (z : OnePoint ℂ) := Iff.rfl

lemma IsUpperBranchArc.symm {φ : SplitRatMap ι} {p q : OnePoint ℝ}
    {γ : C(unitInterval, OnePoint ℂ)} (hγ : φ.IsUpperBranchArc p q γ) :
    φ.IsUpperBranchArc q p (γ.comp ⟨unitInterval.symm, unitInterval.continuous_symm⟩) := by
  rcases hγ with ⟨hinj, h0, h1, hint⟩
  refine ⟨hinj.comp (Function.Involutive.injective unitInterval.symm_symm), by simp [h1],
    by simp [h0], fun t ht0 ht1 ↦ hint (unitInterval.symm t) ?_ ?_⟩ <;>
    · rw [unitInterval.coe_symm_eq]; linarith

/-! #### Inversion and positive-determinant Möbius covariance -/

@[grind =] lemma upperDessinSet_inv {φ : SplitRatMap ι} (hφ : φ.IsRegular) :
    φ.inv.upperDessinSet = φ.upperDessinSet := by
  ext z; simp [upperDessinSet, dessinSet_inv hφ]

@[grind =] lemma upperBranchComponents_inv {φ : SplitRatMap ι} (hφ : φ.IsRegular) :
    φ.inv.upperBranchComponents = φ.upperBranchComponents := by
  ext B; simp [upperBranchComponents, upperDessinSet_inv hφ]

@[grind =] lemma incidentUpperComponents_inv {φ : SplitRatMap ι} (hφ : φ.IsRegular)
    (p : OnePoint ℝ) : φ.inv.incidentUpperComponents p = φ.incidentUpperComponents p := by
  ext B; simp [incidentUpperComponents, upperBranchComponents_inv hφ]

@[grind =] lemma upperPairBranchSet_inv_eq {φ : SplitRatMap ι} (hφ : φ.IsRegular)
    (p q : OnePoint ℝ) : φ.inv.upperPairBranchSet p q = φ.upperPairBranchSet p q := by
  ext B; simp [upperPairBranchSet_def, upperBranchComponents_inv hφ, incidentUpperComponents_inv hφ]

@[grind =] lemma upperPairBranchCount_inv {φ : SplitRatMap ι} (hφ : φ.IsRegular)
    (p q : OnePoint ℝ) : φ.inv.upperPairBranchCount p q = φ.upperPairBranchCount p q := by
  rw [upperPairBranchCount_def, upperPairBranchCount_def, upperPairBranchSet_inv_eq hφ]

@[grind =] lemma areDessinNeighbors_inv_iff {φ : SplitRatMap ι} (hφ : φ.IsRegular)
    (p q : OnePoint ℝ) : φ.inv.AreDessinNeighbors p q ↔ φ.AreDessinNeighbors p q := by
  rw [areDessinNeighbors_def, areDessinNeighbors_def, upperPairBranchSet_inv_eq hφ]

private lemma injOn_image_mobiusComplex {M : GL (Fin 2) ℝ} (hM : IsPosDet M)
    {S : Set (Set ℂ)} (hS : ∀ B ∈ S, B ⊆ upperHalfSet) :
    Set.InjOn (fun B : Set ℂ ↦ mobiusComplex M '' B) S := by
  have hsub : ∀ {A B : Set ℂ}, A ⊆ upperHalfSet → B ⊆ upperHalfSet →
      mobiusComplex M '' A ⊆ mobiusComplex M '' B → A ⊆ B := fun hA hB hAB z hz ↦ by
    rcases hAB ⟨z, hz, rfl⟩ with ⟨w, hw, hzw⟩
    have hwz : w = z := by
      have h1 := congr_arg (mobiusComplex M⁻¹) hzw
      rwa [mobiusComplex_inv_mobiusComplex hM (hB hw),
        mobiusComplex_inv_mobiusComplex hM (hA hz)] at h1
    exact hwz ▸ hw
  intro B₁ hB₁ B₂ hB₂ hEq
  exact subset_antisymm (hsub (hS B₁ hB₁) (hS B₂ hB₂) hEq.subset)
    (hsub (hS B₂ hB₂) (hS B₁ hB₁) hEq.symm.subset)

lemma image_mobiusComplex_upperDessinSet {φ : SplitRatMap ι} (hφ : φ.IsRegular)
    {M : GL (Fin 2) ℝ} (hM : IsPosDet M) :
    mobiusComplex M '' (φ.mobiusPullback M).upperDessinSet = φ.upperDessinSet := by
  ext w; constructor
  · rintro ⟨z, ⟨hzim, hzdes⟩, rfl⟩
    refine ⟨(mem_upperHalfSet_iff _).mp
        (mobiusComplex_mem_upperHalfSet hM ((mem_upperHalfSet_iff z).mpr hzim)), ?_⟩
    rwa [← mobiusAction_coe_eq_mobiusComplex_of_im_ne_zero M hzim.ne',
      ← Set.mem_preimage, preimage_mobiusAction_dessinSet hφ M]
  · intro ⟨hwim, hwdes⟩
    have hwU : w ∈ upperHalfSet := (mem_upperHalfSet_iff w).mpr hwim
    have hinvU := mobiusComplex_mem_upperHalfSet hM.inv hwU
    refine ⟨mobiusComplex M⁻¹ w, ⟨(mem_upperHalfSet_iff _).mp hinvU, ?_⟩,
      mobiusComplex_mobiusComplex_inv hM hwU⟩
    rwa [← preimage_mobiusAction_dessinSet hφ M, Set.mem_preimage,
      mobiusAction_coe_eq_mobiusComplex_of_im_ne_zero M ((mem_upperHalfSet_iff _).mp hinvU).ne',
      mobiusComplex_mobiusComplex_inv hM hwU]

private lemma image_mobiusComplex_connectedComponentIn {φ : SplitRatMap ι} (hφ : φ.IsRegular)
    {M : GL (Fin 2) ℝ} (hM : IsPosDet M) {z : ℂ} (hz : z ∈ (φ.mobiusPullback M).upperDessinSet) :
    mobiusComplex M '' connectedComponentIn (φ.mobiusPullback M).upperDessinSet z =
      connectedComponentIn φ.upperDessinSet (mobiusComplex M z) := by
  have himg := image_mobiusComplex_upperDessinSet hφ hM
  have hsub₁ : mobiusComplex M '' connectedComponentIn (φ.mobiusPullback M).upperDessinSet z ⊆
      connectedComponentIn φ.upperDessinSet (mobiusComplex M z) :=
    (isPreconnected_connectedComponentIn.image (mobiusComplex M)
      ((continuousOn_mobiusComplex_upperHalfSet M).mono
        ((connectedComponentIn_subset _ _).trans (upperDessinSet_subset_upperHalfSet _))))
      |>.subset_connectedComponentIn ⟨z, mem_connectedComponentIn hz, rfl⟩
        ((Set.image_mono (connectedComponentIn_subset _ _)).trans himg.subset)
  have hinv_img : mobiusComplex M⁻¹ '' φ.upperDessinSet = (φ.mobiusPullback M).upperDessinSet := by
    rw [← himg]; ext u; constructor
    · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      rwa [mobiusComplex_inv_mobiusComplex hM ((mem_upperHalfSet_iff v).mpr hv.1)]
    · intro hu; exact ⟨mobiusComplex M u, ⟨u, hu, rfl⟩,
        mobiusComplex_inv_mobiusComplex hM ((mem_upperHalfSet_iff u).mpr hu.1)⟩
  have hsub₂ : mobiusComplex M⁻¹ '' connectedComponentIn φ.upperDessinSet (mobiusComplex M z) ⊆
      connectedComponentIn (φ.mobiusPullback M).upperDessinSet z :=
    (isPreconnected_connectedComponentIn.image (mobiusComplex M⁻¹)
      ((continuousOn_mobiusComplex_upperHalfSet M⁻¹).mono
        ((connectedComponentIn_subset _ _).trans (upperDessinSet_subset_upperHalfSet _))))
      |>.subset_connectedComponentIn
        ⟨mobiusComplex M z, mem_connectedComponentIn (himg ▸ ⟨z, hz, rfl⟩),
          mobiusComplex_inv_mobiusComplex hM ((mem_upperHalfSet_iff z).mpr hz.1)⟩
        ((Set.image_mono (connectedComponentIn_subset _ _)).trans hinv_img.subset)
  refine subset_antisymm hsub₁ fun w hw ↦ ⟨mobiusComplex M⁻¹ w, hsub₂ ⟨w, hw, rfl⟩,
    mobiusComplex_mobiusComplex_inv hM
      ((mem_upperHalfSet_iff w).mpr (connectedComponentIn_subset _ _ hw).1)⟩

private lemma image_coe_mobiusComplex_eq {M : GL (Fin 2) ℝ} {B : Set ℂ} (hB : B ⊆ upperHalfSet) :
    ((↑) : ℂ → OnePoint ℂ) '' (mobiusComplex M '' B) =
      mobiusHomeomorph M '' (((↑) : ℂ → OnePoint ℂ) '' B) := by
  ext p; simp only [Set.mem_image, mobiusHomeomorph_apply]; constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨(z : OnePoint ℂ), ⟨z, hz, rfl⟩,
      mobiusAction_coe_eq_mobiusComplex_of_im_ne_zero M ((mem_upperHalfSet_iff z).mp (hB hz)).ne'⟩
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨mobiusComplex M z, ⟨z, hz, rfl⟩,
      (mobiusAction_coe_eq_mobiusComplex_of_im_ne_zero M
        ((mem_upperHalfSet_iff z).mp (hB hz)).ne').symm⟩

/-- Positive-determinant Möbius covariance of `incidentUpperComponents`. -/
theorem incidentUpperComponents_mobiusPullback_eq {φ : SplitRatMap ι} (hφ : φ.IsRegular)
    {M : GL (Fin 2) ℝ} (hM : IsPosDet M) (p : OnePoint ℝ) :
    (fun B ↦ mobiusComplex M '' B) '' ((φ.mobiusPullback M).incidentUpperComponents p) =
      φ.incidentUpperComponents (mobiusActionReal M p) := by
  have hcl_iff : ∀ B : Set ℂ, B ⊆ upperHalfSet →
      (embedRealProj p ∈ closure ((↑) '' B : Set (OnePoint ℂ)) ↔
        embedRealProj (mobiusActionReal M p) ∈
          closure ((↑) '' (mobiusComplex M '' B) : Set (OnePoint ℂ))) := fun B hB ↦ by
    rw [image_coe_mobiusComplex_eq hB, ← (mobiusHomeomorph M).image_closure,
      ← mobiusAction_embedRealProj, ← mobiusHomeomorph_apply]
    exact (mobiusHomeomorph M).injective.mem_set_image.symm
  ext C; constructor
  · rintro ⟨B, ⟨⟨z, hz, rfl⟩, hBcl⟩, rfl⟩
    refine ⟨⟨mobiusComplex M z, image_mobiusComplex_upperDessinSet hφ hM ▸ ⟨z, hz, rfl⟩,
      image_mobiusComplex_connectedComponentIn hφ hM hz⟩, ?_⟩
    exact (hcl_iff _ ((connectedComponentIn_subset _ _).trans
      (upperDessinSet_subset_upperHalfSet _))).mp hBcl
  · rintro ⟨⟨w, hw, rfl⟩, hCcl⟩
    rcases (image_mobiusComplex_upperDessinSet hφ hM).symm ▸ hw with ⟨z, hz, hzw⟩
    have hEqC : mobiusComplex M '' connectedComponentIn (φ.mobiusPullback M).upperDessinSet z =
        connectedComponentIn φ.upperDessinSet w := by
      rw [image_mobiusComplex_connectedComponentIn hφ hM hz, hzw]
    refine ⟨connectedComponentIn (φ.mobiusPullback M).upperDessinSet z,
      ⟨connectedComponentIn_mem_upperBranchComponents hz, ?_⟩, hEqC⟩
    rw [hcl_iff _ ((connectedComponentIn_subset _ _).trans (upperDessinSet_subset_upperHalfSet _)),
      hEqC]
    exact hCcl

/-- Positive-determinant Möbius covariance of `upperPairBranchSet`. -/
theorem upperPairBranchSet_mobiusPullback_eq {φ : SplitRatMap ι} (hφ : φ.IsRegular)
    {M : GL (Fin 2) ℝ} (hM : IsPosDet M) (p q : OnePoint ℝ) :
    (fun B ↦ mobiusComplex M '' B) '' ((φ.mobiusPullback M).upperPairBranchSet p q) =
      φ.upperPairBranchSet (mobiusActionReal M p) (mobiusActionReal M q) := by
  have hinj := injOn_image_mobiusComplex hM (S := (φ.mobiusPullback M).upperBranchComponents)
    fun _ hB ↦ (subset_upperDessinSet_of_mem_upperBranchComponents hB).trans
      (upperDessinSet_subset_upperHalfSet _)
  have hinc_p := incidentUpperComponents_mobiusPullback_eq hφ hM p
  have hinc_q := incidentUpperComponents_mobiusPullback_eq hφ hM q
  ext C; constructor
  · rintro ⟨B, hB, rfl⟩
    rcases (mem_upperPairBranchSet_iff _ _ _ _).mp hB with ⟨hne, hp, hq⟩
    exact (mem_upperPairBranchSet_iff _ _ _ _).mpr
      ⟨fun hEq ↦ hne ((mobiusRealHomeomorph M).injective (by simpa using hEq)),
        hinc_p ▸ ⟨B, hp, rfl⟩, hinc_q ▸ ⟨B, hq, rfl⟩⟩
  · intro hC
    rcases (mem_upperPairBranchSet_iff _ _ _ _).mp hC with ⟨hne, hp, hq⟩
    rcases hinc_p.symm ▸ hp with ⟨B₁, hB₁p, hB₁C⟩
    rcases hinc_q.symm ▸ hq with ⟨B₂, hB₂q, hB₂C⟩
    obtain rfl : B₁ = B₂ := hinj hB₁p.1 hB₂q.1 (hB₁C.trans hB₂C.symm)
    exact ⟨B₁, (mem_upperPairBranchSet_iff _ _ _ _).mpr
      ⟨fun h ↦ hne (congr_arg _ h), hB₁p, hB₂q⟩, hB₁C⟩

/-- Positive-determinant Möbius invariance of `upperPairBranchCount`. -/
theorem upperPairBranchCount_mobiusPullback {φ : SplitRatMap ι} (hφ : φ.IsRegular)
    {M : GL (Fin 2) ℝ} (hM : IsPosDet M) (p q : OnePoint ℝ) :
    (φ.mobiusPullback M).upperPairBranchCount p q =
      φ.upperPairBranchCount (mobiusActionReal M p) (mobiusActionReal M q) := by
  rw [upperPairBranchCount_def, upperPairBranchCount_def,
    ← upperPairBranchSet_mobiusPullback_eq hφ hM]
  exact (Set.InjOn.ncard_image (injOn_image_mobiusComplex hM
    (S := (φ.mobiusPullback M).upperPairBranchSet p q) fun _ hB ↦
      (subset_upperDessinSet_of_mem_upperBranchComponents hB.1).trans
        (upperDessinSet_subset_upperHalfSet _))).symm

/-- Positive-determinant Möbius invariance of `AreDessinNeighbors`. -/
theorem areDessinNeighbors_mobiusPullback_iff {φ : SplitRatMap ι} (hφ : φ.IsRegular)
    {M : GL (Fin 2) ℝ} (hM : IsPosDet M) (p q : OnePoint ℝ) :
    (φ.mobiusPullback M).AreDessinNeighbors p q ↔
      φ.AreDessinNeighbors (mobiusActionReal M p) (mobiusActionReal M q) := by
  rw [areDessinNeighbors_def, areDessinNeighbors_def,
    ← upperPairBranchSet_mobiusPullback_eq hφ hM, Set.image_nonempty]

/-- Positive-determinant Möbius invariance of `ncard` of `incidentUpperComponents`. -/
theorem ncard_incidentUpperComponents_mobiusPullback {φ : SplitRatMap ι} (hφ : φ.IsRegular)
    {M : GL (Fin 2) ℝ} (hM : IsPosDet M) (p : OnePoint ℝ) :
    ((φ.mobiusPullback M).incidentUpperComponents p).ncard =
      (φ.incidentUpperComponents (mobiusActionReal M p)).ncard := by
  rw [← incidentUpperComponents_mobiusPullback_eq hφ hM p]
  exact (Set.InjOn.ncard_image (injOn_image_mobiusComplex hM
    (S := (φ.mobiusPullback M).incidentUpperComponents p) fun _ hB ↦
      (subset_upperDessinSet_of_mem_upperBranchComponents hB.1).trans
        (upperDessinSet_subset_upperHalfSet _))).symm

/-- Positive-determinant Möbius covariance of `IsUpperBranchArc`. -/
theorem isUpperBranchArc_mobiusPullback_iff {φ : SplitRatMap ι} (hφ : φ.IsRegular)
    {M : GL (Fin 2) ℝ} (hM : IsPosDet M) (p q : OnePoint ℝ) (γ : C(unitInterval, OnePoint ℂ)) :
    (φ.mobiusPullback M).IsUpperBranchArc p q γ ↔
      φ.IsUpperBranchArc (mobiusActionReal M p) (mobiusActionReal M q)
        (ContinuousMap.comp ⟨mobiusHomeomorph M, (mobiusHomeomorph M).continuous⟩ γ) := by
  simp only [isUpperBranchArc_iff, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
    mobiusHomeomorph_apply, ← mobiusAction_embedRealProj]
  have hinjM : Function.Injective (mobiusHomeomorph M) := (mobiusHomeomorph M).injective
  have hinjAct : Function.Injective (mobiusAction M) := fun a b h ↦ hinjM (by simpa using h)
  refine ⟨fun ⟨hinj, h0, h1, hint⟩ ↦ ⟨hinjM.comp hinj, by rw [h0], by rw [h1], fun t ht0 ht1 ↦ ?_⟩,
    fun ⟨hinj, h0, h1, hint⟩ ↦ ⟨fun s t hst ↦ hinj (congr_arg (mobiusHomeomorph M) hst),
      hinjAct h0, hinjAct h1, fun t ht0 ht1 ↦ ?_⟩⟩
  · rcases hint t ht0 ht1 with ⟨z, hz, hzt⟩
    exact ⟨mobiusComplex M z, image_mobiusComplex_upperDessinSet hφ hM ▸ ⟨z, hz, rfl⟩,
      by rw [hzt, mobiusAction_coe_eq_mobiusComplex_of_im_ne_zero M hz.1.ne']⟩
  · rcases hint t ht0 ht1 with ⟨w, hw, hwt⟩
    rcases (image_mobiusComplex_upperDessinSet hφ hM).symm ▸ hw with ⟨z, hz, rfl⟩
    exact ⟨z, hz, hinjAct (by rw [hwt, mobiusAction_coe_eq_mobiusComplex_of_im_ne_zero M hz.1.ne'])⟩

end SplitRatMap

end UpperBranchDefs

/-! ### Harmonic constancy, fiber finiteness, and regular real exclusion -/

section HarmonicConstancyAndFibers

namespace SplitRatMap

variable {ι : Type*} [Fintype ι]

/-- The harmonic argument $\Theta$ is continuous on the open upper half-plane $\mathbb{H}$. -/
theorem continuousOn_harmonicArg_upperHalfSet (φ : SplitRatMap ι) :
    ContinuousOn φ.harmonicArg upperHalfSet := by
  classical
  have hterm : ∀ k : ι,
      ContinuousOn (fun z : ℂ ↦ (φ.mult k : ℝ) * Complex.arg (φ.factorEval k z)) upperHalfSet := by
    intro k
    refine continuousOn_const.mul fun z hz ↦ ContinuousAt.continuousWithinAt ?_
    by_cases hb : φ.linCoeff k = 0
    · rw [show (fun w : ℂ ↦ Complex.arg (φ.factorEval k w)) =
          fun _ ↦ Complex.arg (φ.constCoeff k : ℂ) from funext fun w ↦ by simp [factorEval_def, hb]]
      exact continuousAt_const
    · have him : (φ.factorEval k z).im ≠ 0 := by
        rw [factorEval_def, Complex.add_im, Complex.ofReal_im, zero_add, Complex.im_ofReal_mul]
        exact mul_ne_zero hb ((mem_upperHalfSet_iff z).mp hz).ne'
      have hcf : Continuous (φ.factorEval k) := by
        rw [show φ.factorEval k = fun w ↦ (φ.constCoeff k : ℂ) + (φ.linCoeff k : ℂ) * w
          from funext (φ.factorEval_def k)]
        exact continuous_const.add (continuous_const.mul continuous_id)
      exact (Complex.continuousAt_arg (Or.inr him)).comp hcf.continuousAt
  have hsum : ∀ s : Finset ι,
      ContinuousOn (fun z ↦ ∑ k ∈ s, (φ.mult k : ℝ) * Complex.arg (φ.factorEval k z))
        upperHalfSet := fun s ↦ by
    induction s using Finset.induction with
    | empty => simpa using (continuousOn_const : ContinuousOn (fun _ : ℂ ↦ (0 : ℝ)) upperHalfSet)
    | insert a s ha ih =>
      exact ((hterm a).add ih).congr fun z _ ↦ by simp [Finset.sum_insert ha]
  rw [show φ.harmonicArg =
      fun z ↦ φ.leadArg + ∑ k : ι, (φ.mult k : ℝ) * Complex.arg (φ.factorEval k z)
    from funext φ.harmonicArg_def]
  exact continuousOn_const.add (hsum Finset.univ)

/-- On any connected component of $\Gamma_+$, the harmonic argument $\Theta$ is constant. -/
theorem harmonicArg_eq_on_connectedComponentIn {φ : SplitRatMap ι} (hφ : φ.IsRegular)
    {z₀ z : ℂ} (hz : z ∈ connectedComponentIn φ.upperDessinSet z₀) :
    φ.harmonicArg z = φ.harmonicArg z₀ := by
  have hz₀ : z₀ ∈ φ.upperDessinSet := by
    by_contra hnot; rw [connectedComponentIn_eq_empty hnot] at hz; exact hz
  have hcont : ContinuousOn φ.harmonicArg (connectedComponentIn φ.upperDessinSet z₀) :=
    (continuousOn_harmonicArg_upperHalfSet φ).mono
      ((connectedComponentIn_subset _ _).trans (upperDessinSet_subset_upperHalfSet φ))
  have hint : ∀ w ∈ connectedComponentIn φ.upperDessinSet z₀,
      ∃ m : ℤ, φ.harmonicArg w = m * Real.pi := fun w hw ↦
    (mem_dessinSet_coe_iff_exists_harmonicArg_eq_int_mul_pi hφ.leadConst_ne_zero
      (factorEval_ne_zero_of_im_ne_zero hφ (connectedComponentIn_subset _ _ hw).1.ne')).mp
      (connectedComponentIn_subset _ _ hw).2
  obtain ⟨m₀, hm₀⟩ := hint z₀ (mem_connectedComponentIn hz₀)
  obtain ⟨m, hm⟩ := hint z hz
  by_contra hne
  have hconn := isPreconnected_connectedComponentIn.image φ.harmonicArg hcont
  have hbetween : ∀ {a b : ℤ}, a < b →
      (a : ℝ) * Real.pi ∈ φ.harmonicArg '' connectedComponentIn φ.upperDessinSet z₀ →
      (b : ℝ) * Real.pi ∈ φ.harmonicArg '' connectedComponentIn φ.upperDessinSet z₀ → False := by
    intro a b hab ha hb
    have hab1 : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hab
    obtain ⟨w, hw, hw_eq⟩ := hconn.Icc_subset ha hb
      (⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩ :
        ((a : ℝ) + 1 / 2) * Real.pi ∈ Set.Icc ((a : ℝ) * Real.pi) ((b : ℝ) * Real.pi))
    obtain ⟨k, hk⟩ := hint w hw
    have hreal : (k : ℝ) = (a : ℝ) + 1 / 2 :=
      mul_right_cancel₀ Real.pi_pos.ne' (hk.symm.trans hw_eq)
    have h2 : (2 * k : ℤ) = 2 * a + 1 := by exact_mod_cast (by linarith : (2 * k : ℝ) = 2 * a + 1)
    omega
  rcases lt_or_gt_of_ne (show m ≠ m₀ from fun h ↦ hne (by rw [hm, hm₀, h])) with hlt | hgt
  · exact hbetween hlt ⟨z, hz, hm⟩ ⟨z₀, mem_connectedComponentIn hz₀, hm₀⟩
  · exact hbetween hgt ⟨z₀, mem_connectedComponentIn hz₀, hm₀⟩ ⟨z, hz, hm⟩

/-- Every upper-half-plane branch component $B$ has a unique integer level $m \in \mathbb{Z}$
with $\Theta(z) = m \pi$ for all $z \in B$. -/
theorem exists_harmonicArg_eq_int_mul_pi_on_upperBranchComponent {φ : SplitRatMap ι}
    (hφ : φ.IsRegular) {B : Set ℂ} (hB : B ∈ φ.upperBranchComponents) :
    ∃! m : ℤ, ∀ z ∈ B, φ.harmonicArg z = m * Real.pi := by
  rcases hB with ⟨z₀, hz₀, rfl⟩
  obtain ⟨m, hm⟩ := (mem_dessinSet_coe_iff_exists_harmonicArg_eq_int_mul_pi hφ.leadConst_ne_zero
    (factorEval_ne_zero_of_im_ne_zero hφ hz₀.1.ne')).mp hz₀.2
  refine ⟨m, fun z hz ↦ (harmonicArg_eq_on_connectedComponentIn hφ hz).trans hm, fun m' hm' ↦ ?_⟩
  exact_mod_cast mul_right_cancel₀ Real.pi_pos.ne'
    ((hm' z₀ (mem_connectedComponentIn hz₀)).symm.trans hm)

/-- Every projective fiber $\widehat{\varphi}^{-1}(\{v\})$ of a regular split real rational map
with $|\iota| \ge 2$ is finite. -/
theorem finite_preimage_evalProj_singleton {φ : SplitRatMap ι} (hφ : φ.IsRegular)
    (hm : 2 ≤ Fintype.card ι) (v : OnePoint ℂ) : (φ.evalProj ⁻¹' {v}).Finite := by
  classical
  have hspec_fin : (Set.range (embedRealProj ∘ φ.projRoot)).Finite := Set.finite_range _
  induction v using OnePoint.rec with
  | infty =>
    refine hspec_fin.subset fun p hp ↦ ?_
    obtain ⟨k, rfl, _⟩ := (isPolePoint_iff_exists_neg hφ p).mp ((isPolePoint_iff φ p).mpr hp)
    exact ⟨k, rfl⟩
  | coe w =>
    by_cases hw : w = 0
    · subst hw; refine hspec_fin.subset fun p hp ↦ ?_
      obtain ⟨k, rfl, _⟩ := (isZeroPoint_iff_exists_pos hφ p).mp ((isZeroPoint_iff φ p).mpr hp)
      exact ⟨k, rfl⟩
    · let Spos : Finset ι := Finset.univ.filter fun k ↦ 0 < φ.mult k
      let Sneg : Finset ι := Finset.univ.filter fun k ↦ φ.mult k < 0
      let Ppos : ℂ[X] := Polynomial.C (φ.leadConst : ℂ) *
        ∏ k ∈ Spos, ((φ.factorPoly k).map (algebraMap ℝ ℂ)) ^ (φ.mult k).toNat
      let Pneg : ℂ[X] :=
        ∏ k ∈ Sneg, ((φ.factorPoly k).map (algebraMap ℝ ℂ)) ^ (-φ.mult k).toNat
      let Q : ℂ[X] := Ppos - Polynomial.C w * Pneg
      have hPpos_eval : ∀ z : ℂ, Ppos.eval z = (φ.leadConst : ℂ) *
          ∏ k ∈ Spos, (φ.factorEval k z) ^ (φ.mult k).toNat := fun z ↦ by
        simp only [Ppos, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
          Polynomial.eval_pow, Polynomial.eval_map, ← Polynomial.aeval_def, aeval_factorPoly]
      have hPneg_eval : ∀ z : ℂ, Pneg.eval z =
          ∏ k ∈ Sneg, (φ.factorEval k z) ^ (-φ.mult k).toNat := fun z ↦ by
        simp only [Pneg, Polynomial.eval_prod, Polynomial.eval_pow, Polynomial.eval_map,
          ← Polynomial.aeval_def, aeval_factorPoly]
      have hQ_eval : ∀ z : ℂ, Q.eval z = Ppos.eval z - w * Pneg.eval z := fun z ↦ by
        simp only [Q, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C]
      obtain ⟨k₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card ι)
      obtain ⟨k₁, hk₁⟩ : ∃ k₁ : ι, 0 < φ.mult k₁ := by
        by_contra hall; push Not at hall
        linarith [Finset.sum_neg (fun k _ ↦ lt_of_le_of_ne (hall k) (hφ.mult_ne_zero k))
          ⟨k₀, Finset.mem_univ k₀⟩, hφ.sum_mult_eq_zero]
      obtain ⟨k₂, hk₂⟩ : ∃ k₂ : ι, φ.mult k₂ < 0 := by
        by_contra hall; push Not at hall
        linarith [Finset.sum_pos (fun k _ ↦ lt_of_le_of_ne (hall k) (hφ.mult_ne_zero k).symm)
          ⟨k₀, Finset.mem_univ k₀⟩, hφ.sum_mult_eq_zero]
      have hroot_unique : ∀ (k j : ι) (z : ℂ), φ.factorEval k z = 0 → φ.factorEval j z = 0 →
          k = j := fun k j z hk hj ↦
        hφ.projRoot_injective <| embedRealProj_injective <|
          ((factorEval_eq_zero_iff (hφ.factor_nontrivial k) z).mp hk).symm.trans
            ((factorEval_eq_zero_iff (hφ.factor_nontrivial j) z).mp hj)
      have hQ_ne : Q ≠ 0 := by
        by_cases hb₁ : φ.linCoeff k₁ ≠ 0
        · set z₁ : ℂ := ((-φ.constCoeff k₁ / φ.linCoeff k₁ : ℝ) : ℂ)
          have h0 : φ.factorEval k₁ z₁ = 0 :=
            (factorEval_eq_zero_iff (hφ.factor_nontrivial k₁) z₁).mpr
              (by rw [projRoot_of_linCoeff_ne_zero hb₁, embedRealProj_coe])
          have hPpos0 : Ppos.eval z₁ = 0 := by
            rw [hPpos_eval, Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ k₁, hk₁⟩)
              (by rw [h0, zero_pow (by omega)]), mul_zero]
          have hPneg_ne : Pneg.eval z₁ ≠ 0 := by
            rw [hPneg_eval]
            refine Finset.prod_ne_zero_iff.mpr fun k hk ↦ pow_ne_zero _ fun hk0 ↦ ?_
            obtain rfl := hroot_unique k k₁ z₁ hk0 h0; have := (Finset.mem_filter.mp hk).2; omega
          intro hQ0; have hEv := congr_arg (Polynomial.eval z₁) hQ0
          rw [hQ_eval, hPpos0, Polynomial.eval_zero, zero_sub, neg_eq_zero] at hEv
          exact mul_ne_zero hw hPneg_ne hEv
        · push Not at hb₁
          have hb₂ : φ.linCoeff k₂ ≠ 0 := fun hb₂0 ↦ by
            have hEq := hφ.projRoot_injective <| (projRoot_eq_infty_iff φ k₁).mpr hb₁
              |>.trans ((projRoot_eq_infty_iff φ k₂).mpr hb₂0).symm
            subst hEq; omega
          set z₂ : ℂ := ((-φ.constCoeff k₂ / φ.linCoeff k₂ : ℝ) : ℂ)
          have h0 : φ.factorEval k₂ z₂ = 0 :=
            (factorEval_eq_zero_iff (hφ.factor_nontrivial k₂) z₂).mpr
              (by rw [projRoot_of_linCoeff_ne_zero hb₂, embedRealProj_coe])
          have hPneg0 : Pneg.eval z₂ = 0 := by
            rw [hPneg_eval, Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ k₂, hk₂⟩)
              (by rw [h0, zero_pow (by omega)])]
          have hPpos_ne : Ppos.eval z₂ ≠ 0 := by
            rw [hPpos_eval]; refine mul_ne_zero (Complex.ofReal_ne_zero.mpr hφ.leadConst_ne_zero)
              (Finset.prod_ne_zero_iff.mpr fun k hk ↦ pow_ne_zero _ fun hk0 ↦ ?_)
            obtain rfl := hroot_unique k k₂ z₂ hk0 h0; have := (Finset.mem_filter.mp hk).2; omega
          intro hQ0; have hEv := congr_arg (Polynomial.eval z₂) hQ0
          rw [hQ_eval, hPneg0, Polynomial.eval_zero, mul_zero, sub_zero] at hEv
          exact hPpos_ne hEv
      refine (((Q.roots.toFinset.finite_toSet).image ((↑) : ℂ → OnePoint ℂ)).insert ∞).subset
        fun p hp ↦ ?_
      induction p using OnePoint.rec with
      | infty => exact Set.mem_insert ∞ _
      | coe z =>
        refine Set.mem_insert_of_mem ∞ ⟨z, ?_, rfl⟩
        have hfac : ∀ k : ι, φ.factorEval k z ≠ 0 := fun k hk0 ↦ by
          have hEq := (factorEval_eq_zero_iff (hφ.factor_nontrivial k) z).mp hk0
          rcases lt_or_gt_of_ne (hφ.mult_ne_zero k) with hneg | hpos
          · exact OnePoint.infty_ne_coe w ((hEq ▸ evalProj_projRoot_of_neg hφ hneg).symm.trans hp)
          · exact hw (OnePoint.coe_injective
              ((hEq ▸ evalProj_projRoot_of_pos hφ hpos).symm.trans hp)).symm
        have heval : φ.evalComplex z = w := by
          rw [Set.mem_preimage, Set.mem_singleton_iff, evalProj_coe_of_forall_ne_zero φ hfac,
            OnePoint.coe_eq_coe] at hp
          exact hp
        rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hQ_ne,
          Polynomial.IsRoot, hQ_eval, sub_eq_zero, hPpos_eval, hPneg_eval]
        have hunion : (Finset.univ : Finset ι) = Spos ∪ Sneg := by
          ext k; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and,
            true_iff, Spos, Sneg]; exact (lt_or_gt_of_ne (hφ.mult_ne_zero k)).symm
        have hsplit : (∏ k : ι, (φ.factorEval k z) ^ φ.mult k) =
            (∏ k ∈ Spos, (φ.factorEval k z) ^ (φ.mult k).toNat) /
              ∏ k ∈ Sneg, (φ.factorEval k z) ^ (-φ.mult k).toNat := by
          rw [hunion, Finset.prod_union (Finset.disjoint_filter.mpr fun _ _ ↦ lt_asymm),
            div_eq_mul_inv, ← Finset.prod_inv_distrib]
          congr 1
          · exact Finset.prod_congr rfl fun k hk ↦ by
              rw [← zpow_natCast, Int.toNat_of_nonneg (Finset.mem_filter.mp hk).2.le]
          · exact Finset.prod_congr rfl fun k hk ↦ by
              rw [← zpow_natCast,
                Int.toNat_of_nonneg (neg_nonneg.mpr (Finset.mem_filter.mp hk).2.le),
                zpow_neg, inv_inv]
        have hden_ne : (∏ k ∈ Sneg, (φ.factorEval k z) ^ (-φ.mult k).toNat) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun k _ ↦ pow_ne_zero _ (hfac k)
        rwa [evalComplex_def, hsplit, mul_div_assoc', div_eq_iff hden_ne] at heval

private lemma exists_ball_disjoint_upperDessinSet_of_regular_real {φ : SplitRatMap ι}
    (hφ : φ.IsRegular) {x₀ : ℝ} (hfac : ∀ k : ι, φ.factorEval k (x₀ : ℂ) ≠ 0)
    (hd : deriv φ.evalComplex (x₀ : ℂ) ≠ 0) :
    ∃ δ > 0, ∀ z ∈ Metric.ball (x₀ : ℂ) δ, z ∉ φ.upperDessinSet := by
  have hd_real : deriv φ.evalComplex (x₀ : ℂ) = ((deriv φ.evalReal x₀ : ℝ) : ℂ) := by
    have hfacR : ∀ k : ι, φ.constCoeff k + φ.linCoeff k * x₀ ≠ 0 := fun k h0 ↦
      hfac k (by rw [factorEval_ofReal, h0, Complex.ofReal_zero])
    rw [(φ.hasDerivAt_evalComplex hfac).deriv, (φ.hasDerivAt_evalReal hfacR).deriv]
    have hprod : (∏ j ∈ φ.finFactorSet, φ.factorEval j (x₀ : ℂ)) =
        ((∏ j ∈ φ.finFactorSet, (φ.constCoeff j + φ.linCoeff j * x₀) : ℝ) : ℂ) := by
      rw [Complex.ofReal_prod]; exact Finset.prod_congr rfl fun j _ ↦ φ.factorEval_ofReal j x₀
    have haeval : Polynomial.aeval (x₀ : ℂ) φ.logDerivNumPoly =
        ((φ.logDerivNumPoly.eval x₀ : ℝ) : ℂ) := by
      rw [← Complex.coe_algebraMap, Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval]
    rw [evalComplex_ofReal, haeval, hprod]; push_cast; rfl
  have hd_re_ne : (deriv φ.evalComplex (x₀ : ℂ)).re ≠ 0 := by
    rw [hd_real, Complex.ofReal_re]
    exact fun h0 ↦ hd (by rw [hd_real, h0, Complex.ofReal_zero])
  have hfac_ev : ∀ᶠ z in 𝓝 (x₀ : ℂ), ∀ k : ι, φ.factorEval k z ≠ 0 :=
    Filter.eventually_all.mpr fun k ↦ by
      have hcf : Continuous (φ.factorEval k) := by
        rw [show φ.factorEval k = fun w ↦ (φ.constCoeff k : ℂ) + (φ.linCoeff k : ℂ) * w
          from funext (φ.factorEval_def k)]
        exact continuous_const.add (continuous_const.mul continuous_id)
      exact hcf.continuousAt.eventually_ne (hfac k)
  have hsign_ev : ∀ᶠ z in 𝓝 (x₀ : ℂ),
      0 < (deriv φ.evalComplex (x₀ : ℂ)).re * (deriv φ.evalComplex z).re :=
    (continuousAt_const.mul (Complex.continuous_re.continuousAt.comp
      (φ.analyticAt_evalComplex hfac).deriv.continuousAt)).eventually
      (Ioi_mem_nhds (mul_self_pos.mpr hd_re_ne))
  obtain ⟨δ, hδ, hball⟩ := Metric.nhds_basis_ball.mem_iff.mp (hfac_ev.and hsign_ev)
  refine ⟨δ, hδ, fun z hz_ball hz_up ↦ ?_⟩
  let g : ℝ → ℝ := fun t ↦ (φ.evalComplex ((z.re : ℂ) + (t : ℂ) * Complex.I)).im
  have hseg_ball : ∀ t ∈ Set.Icc 0 z.im,
      ((z.re : ℂ) + (t : ℂ) * Complex.I) ∈ Metric.ball (x₀ : ℂ) δ := fun t ht ↦ by
    rw [Metric.mem_ball, dist_eq_norm] at hz_ball ⊢
    have hnorm_sq : ‖((z.re : ℂ) + (t : ℂ) * Complex.I) - (x₀ : ℂ)‖ ^ 2 ≤ ‖z - (x₀ : ℂ)‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
        Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        mul_zero, Complex.ofReal_im, Complex.I_im, sub_zero, add_zero, Complex.sub_im,
        Complex.add_im, Complex.mul_im, mul_one, zero_add]
      nlinarith [ht.1, ht.2]
    exact lt_of_le_of_lt (le_of_sq_le_sq hnorm_sq (norm_nonneg _)) hz_ball
  have hderiv_g : ∀ t ∈ Set.Icc 0 z.im,
      HasDerivAt g (deriv φ.evalComplex ((z.re : ℂ) + (t : ℂ) * Complex.I)).re t := fun t ht ↦ by
    have hline : HasDerivAt (fun s : ℝ ↦ (z.re : ℂ) + (s : ℂ) * Complex.I) Complex.I t := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const Complex.I).const_add (z.re : ℂ)
    have hcd := (φ.hasDerivAt_evalComplex (hball (hseg_ball t ht)).1).differentiableAt.hasDerivAt
    have hcomp : HasDerivAt (fun s : ℝ ↦ φ.evalComplex ((z.re : ℂ) + (s : ℂ) * Complex.I))
        (deriv φ.evalComplex ((z.re : ℂ) + (t : ℂ) * Complex.I) * Complex.I) t :=
      (hcd.hasFDerivAt.restrictScalars ℝ |>.comp t hline.hasFDerivAt).hasDerivAt
        |>.congr_deriv (by simp [mul_comm])
    exact (Complex.imCLM.hasFDerivAt.comp t hcomp.hasFDerivAt).hasDerivAt.congr_deriv (by simp)
  have hgz : g z.im = 0 := by
    have hmem := (mem_dessinSet_iff φ (z : OnePoint ℂ)).mp hz_up.2
    rw [evalProj_coe_of_im_ne_zero hφ hz_up.1.ne', coe_mem_realProjLine_iff] at hmem
    simpa [g, Complex.re_add_im z] using hmem
  obtain ⟨c, hc_mem, hc_d0⟩ := exists_deriv_eq_zero hz_up.1
    (fun t ht ↦ (hderiv_g t ht).continuousAt.continuousWithinAt)
    ((by simp [g, evalComplex_ofReal] : g 0 = 0).trans hgz.symm)
  have hc_Icc : c ∈ Set.Icc 0 z.im := ⟨hc_mem.1.le, hc_mem.2.le⟩
  have hpos := (hball (hseg_ball c hc_Icc)).2
  rw [(hderiv_g c hc_Icc).deriv.symm.trans hc_d0, mul_zero] at hpos
  exact lt_irrefl 0 hpos

/-- No upper-half-plane branch component is incident to a real projective point that is neither a
special point nor a projective non-special critical point. -/
theorem incidentUpperComponents_eq_empty_of_not_special_not_crit {φ : SplitRatMap ι}
    (hφ : φ.IsRegular) {p : OnePoint ℝ} (hnspec : ∀ k : ι, p ≠ φ.projRoot k)
    (hncrit : ¬ φ.IsProjNonSpecialCritPoint p) :
    φ.incidentUpperComponents p = ∅ := by
  have hfin : ∀ (ψ : SplitRatMap ι), ψ.IsRegular → ∀ x₀ : ℝ,
      (∀ k : ι, (x₀ : OnePoint ℝ) ≠ ψ.projRoot k) → ¬ ψ.IsNonSpecialCritPoint (x₀ : ℂ) →
      ψ.incidentUpperComponents (x₀ : OnePoint ℝ) = ∅ := fun ψ hψ x₀ hns hnc ↦ by
    have hfac : ∀ k : ι, ψ.factorEval k (x₀ : ℂ) ≠ 0 := fun k hk0 ↦
      hns k (embedRealProj_injective (by
        rw [embedRealProj_coe]; exact (factorEval_eq_zero_iff (hψ.factor_nontrivial k) _).mp hk0))
    have hd : deriv ψ.evalComplex (x₀ : ℂ) ≠ 0 := fun hd0 ↦
      hnc ((isNonSpecialCritPoint_iff ψ _).mpr ⟨hfac, hd0⟩)
    obtain ⟨δ, hδ, hdisj⟩ := exists_ball_disjoint_upperDessinSet_of_regular_real hψ hfac hd
    ext B; simp only [mem_incidentUpperComponents_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro hB hcl
    obtain ⟨_, ⟨z, hz_ball, rfl⟩, ⟨w, hwB, hwz⟩⟩ := mem_closure_iff.mp hcl _
      (OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball)
      ⟨(x₀ : ℂ), Metric.mem_ball_self hδ, (embedRealProj_coe x₀).symm⟩
    exact hdisj z hz_ball (OnePoint.coe_injective hwz ▸
      subset_upperDessinSet_of_mem_upperBranchComponents hB hwB)
  induction p using OnePoint.rec with
  | coe x₀ => exact hfin φ hφ x₀ hnspec hncrit
  | infty =>
    have h0_nspec : ∀ k : ι, ((0 : ℝ) : OnePoint ℝ) ≠ (φ.mobiusPullback rotMatrix).projRoot k := by
      intro k hEq
      rw [projRoot_mobiusPullback rotMatrix (hφ.factor_nontrivial k)] at hEq
      have h1 := congr_arg (mobiusActionReal rotMatrix) hEq
      rw [mobiusActionReal_rotMatrix_zero, mobiusActionReal_mobiusActionReal_inv] at h1
      exact hnspec k h1
    have hemp := hfin _ (hφ.mobiusPullback rotMatrix) 0 h0_nspec (by rwa [Complex.ofReal_zero])
    have himg := incidentUpperComponents_mobiusPullback_eq hφ isPosDet_rotMatrix
      ((0 : ℝ) : OnePoint ℝ)
    rw [mobiusActionReal_rotMatrix_zero, hemp, Set.image_empty] at himg
    exact himg.symm

end SplitRatMap

end HarmonicConstancyAndFibers

/-! ### Global interval homeomorphism and unique $1$-points on zero--pole branches -/

section BranchHomeomorphismAndOnePoints

namespace SplitRatMap

variable {ι : Type*} [Fintype ι]

/-- Local analytic inverse of `φ.evalComplex` around any point $z_0 \in \Gamma_+$ whose image is a
ball avoiding $0$ inside $\mathbb{C}$. -/
lemma local_inverse_evalComplex_upperDessin {φ : SplitRatMap ι} (hφ : φ.IsRegular)
    (hreal : ∀ z : ℂ, φ.IsNonSpecialCritPoint z → z.im = 0) {z₀ : ℂ}
    (hz₀ : z₀ ∈ φ.upperDessinSet) :
    ∃ (e : OpenPartialHomeomorph ℂ ℂ) (δ : ℝ), 0 < δ ∧
      z₀ ∈ e.source ∧ e.source ⊆ upperHalfSet ∧ (∀ z ∈ e.source, e z = φ.evalComplex z) ∧
      e.target = Metric.ball (φ.evalComplex z₀) δ ∧
      Metric.ball (φ.evalComplex z₀) δ ⊆ {w : ℂ | w ≠ 0} := by
  have hfac : ∀ k : ι, φ.factorEval k z₀ ≠ 0 := factorEval_ne_zero_of_im_ne_zero hφ hz₀.1.ne'
  have hd : deriv φ.evalComplex z₀ ≠ 0 := fun hd0 ↦
    hz₀.1.ne' (hreal z₀ ((isNonSpecialCritPoint_iff φ z₀).mpr ⟨hfac, hd0⟩))
  have hana : AnalyticAt ℂ φ.evalComplex z₀ := φ.analyticAt_evalComplex hfac
  have hstrict : HasStrictDerivAt φ.evalComplex (deriv φ.evalComplex z₀) z₀ := hana.hasStrictDerivAt
  let L : ℂ ≃L[ℂ] ℂ := ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 _ hd)
  have hL : fderiv ℂ φ.evalComplex z₀ = (L : ℂ →L[ℂ] ℂ) := by
    ext; simp [L, hstrict.hasDerivAt.hasFDerivAt.fderiv]
  obtain ⟨e₀, he₀_coe, hz₀_src, he₀_sub, _, _⟩ :=
    hana.exists_openPartialHomeomorph hL (isOpen_upperHalfSet.mem_nhds
      ((mem_upperHalfSet_iff z₀).mpr hz₀.1))
  have htgt_mem : φ.evalComplex z₀ ∈ e₀.target ∩ {w : ℂ | w ≠ 0} :=
    ⟨he₀_coe ▸ e₀.map_source hz₀_src, evalComplex_ne_zero_of_forall_ne_zero hφ hfac⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (e₀.open_target.inter isOpen_ne) _ htgt_mem
  have hopen_img : IsOpen (e₀.symm '' Metric.ball (φ.evalComplex z₀) δ) := by
    rw [show e₀.symm '' Metric.ball (φ.evalComplex z₀) δ =
        e₀.source ∩ e₀ ⁻¹' Metric.ball (φ.evalComplex z₀) δ by
      ext u; constructor
      · rintro ⟨w, hw, rfl⟩
        exact ⟨e₀.map_target (hball hw).1,
          Set.mem_preimage.mpr (by rw [e₀.right_inv (hball hw).1]; exact hw)⟩
      · rintro ⟨hus, huw⟩; exact ⟨e₀ u, huw, e₀.left_inv hus⟩]
    exact e₀.continuousOn_toFun.isOpen_inter_preimage e₀.open_source Metric.isOpen_ball
  let e : OpenPartialHomeomorph ℂ ℂ := e₀.restr (e₀.symm '' Metric.ball (φ.evalComplex z₀) δ)
  have he_src_eq : e.source = e₀.source ∩ e₀ ⁻¹' Metric.ball (φ.evalComplex z₀) δ := by
    ext z; simp only [e, OpenPartialHomeomorph.restr_source, hopen_img.interior_eq,
      Set.mem_inter_iff, Set.mem_preimage]
    exact ⟨fun ⟨hzs, ⟨w, hw, hwz⟩⟩ ↦ ⟨hzs, by rw [← hwz, e₀.right_inv (hball hw).1]; exact hw⟩,
      fun ⟨hzs, hzw⟩ ↦ ⟨hzs, ⟨e₀ z, hzw, e₀.left_inv hzs⟩⟩⟩
  have he_tgt_eq : e.target = Metric.ball (φ.evalComplex z₀) δ := by
    ext w; simp only [e, OpenPartialHomeomorph.restr_target, hopen_img.interior_eq,
      Set.mem_inter_iff, Set.mem_preimage]
    exact ⟨fun ⟨hwt, ⟨u, hu, huw⟩⟩ ↦ by rwa [← e₀.right_inv hwt, ← huw, e₀.right_inv (hball hu).1],
      fun hw ↦ ⟨(hball hw).1, ⟨w, hw, rfl⟩⟩⟩
  refine ⟨e, δ, hδ, ?_, ?_, fun z _ ↦ congr_fun he₀_coe z, he_tgt_eq, fun w hw ↦ (hball hw).2⟩
  · rw [he_src_eq]; exact ⟨hz₀_src, by rw [he₀_coe]; exact Metric.mem_ball_self hδ⟩
  · rw [he_src_eq]; exact Set.inter_subset_left.trans he₀_sub

/-- Real section along a ball target of a local inverse of `φ.evalComplex` on $\Gamma_+$. -/
lemma real_section_of_local_inverse {φ : SplitRatMap ι} (hφ : φ.IsRegular)
    {e : OpenPartialHomeomorph ℂ ℂ} {y δ : ℝ}
    (hsub_up : e.source ⊆ upperHalfSet) (he_eq : ∀ z ∈ e.source, e z = φ.evalComplex z)
    (htgt : e.target = Metric.ball (y : ℂ) δ) :
    ContinuousOn (fun t : ℝ ↦ e.symm (t : ℂ)) (Metric.ball y δ) ∧
      ∀ t ∈ Metric.ball y δ,
        e.symm (t : ℂ) ∈ φ.upperDessinSet ∧ φ.evalComplex (e.symm (t : ℂ)) = (t : ℂ) := by
  have hmem_tgt : ∀ t ∈ Metric.ball y δ, (t : ℂ) ∈ e.target := fun t ht ↦ by
    rw [htgt, Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real]
    exact Metric.mem_ball.mp ht
  refine ⟨e.continuousOn_invFun.comp Complex.continuous_ofReal.continuousOn hmem_tgt, fun t ht ↦ ?_⟩
  have ht_src : e.symm (t : ℂ) ∈ e.source := e.map_target (hmem_tgt t ht)
  have hev : φ.evalComplex (e.symm (t : ℂ)) = (t : ℂ) := by
    rw [← he_eq _ ht_src, e.right_inv (hmem_tgt t ht)]
  have him : 0 < (e.symm (t : ℂ)).im := (mem_upperHalfSet_iff _).mp (hsub_up ht_src)
  exact ⟨⟨him, by
    rw [mem_dessinSet_iff, evalProj_coe_of_im_ne_zero hφ him.ne', hev,
      coe_mem_realProjLine_iff, Complex.ofReal_im]⟩, hev⟩

private lemma eqOn_of_section_evalComplex {φ : SplitRatMap ι} (hφ : φ.IsRegular)
    (hreal : ∀ z : ℂ, φ.IsNonSpecialCritPoint z → z.im = 0) {T : Set ℝ} (hT : IsPreconnected T)
    {g₁ g₂ : ℝ → ℂ} (hg₁ : ContinuousOn g₁ T) (hg₂ : ContinuousOn g₂ T)
    (hup₁ : ∀ t ∈ T, g₁ t ∈ φ.upperDessinSet)
    (heq₁ : ∀ t ∈ T, φ.evalComplex (g₁ t) = (t : ℂ))
    (heq₂ : ∀ t ∈ T, φ.evalComplex (g₂ t) = (t : ℂ))
    {t₀ : ℝ} (ht₀ : t₀ ∈ T) (h0 : g₁ t₀ = g₂ t₀) : Set.EqOn g₁ g₂ T := by
  have hclopen : IsClopen {x : T | g₁ x.1 = g₂ x.1} := by
    refine ⟨isClosed_eq (continuousOn_iff_continuous_domRestrict.mp hg₁)
        (continuousOn_iff_continuous_domRestrict.mp hg₂), ?_⟩
    rw [isOpen_iff_mem_nhds]; rintro ⟨t, htT⟩ hgt
    obtain ⟨e, _, _, hmem, _, he_eq, _, _⟩ :=
      local_inverse_evalComplex_upperDessin hφ hreal (hup₁ t htT)
    have hU : (g₁ ⁻¹' e.source ∩ g₂ ⁻¹' e.source) ∩ T ∈ 𝓝[T] t :=
      Filter.inter_mem (Filter.inter_mem (hg₁ t htT (e.open_source.mem_nhds hmem))
        (hg₂ t htT (e.open_source.mem_nhds (hgt ▸ hmem)))) self_mem_nhdsWithin
    rw [nhdsWithin_eq_map_subtype_coe htT] at hU
    exact Filter.mem_of_superset hU fun ⟨s, hsT⟩ ⟨⟨hs₁, hs₂⟩, _⟩ ↦
      e.injOn hs₁ hs₂ (by rw [he_eq _ hs₁, he_eq _ hs₂, heq₁ s hsT, heq₂ s hsT])
  have _ : PreconnectedSpace T := isPreconnected_iff_preconnectedSpace.mp hT
  have huniv := (isClopen_iff.mp hclopen).resolve_left (Set.Nonempty.ne_empty ⟨⟨t₀, ht₀⟩, h0⟩)
  intro t ht
  have : (⟨t, ht⟩ : T) ∈ {x : T | g₁ x.1 = g₂ x.1} := by rw [huniv]; trivial
  exact this

/-- Global interval homeomorphism for every upper-half-plane branch component $B$:
$\varphi|_B$ is injective and $z \mapsto \mathrm{Re}\,\varphi(z)$ is a homeomorphism from $B$ onto
a nonempty open interval $J \subseteq (0, \infty)$ or $J \subseteq (-\infty, 0)$. -/
theorem exists_homeomorph_interval_of_mem_upperBranchComponents {φ : SplitRatMap ι}
    (hφ : φ.IsRegular) (hreal : ∀ z : ℂ, φ.IsNonSpecialCritPoint z → z.im = 0)
    {B : Set ℂ} (hB : B ∈ φ.upperBranchComponents) :
    ∃ (J : Set ℝ) (e : B ≃ₜ J),
      J.Nonempty ∧ IsOpen J ∧ J.OrdConnected ∧ (J ⊆ Set.Ioi 0 ∨ J ⊆ Set.Iio 0) ∧
      (∀ z : B, (e z : ℝ) = (φ.evalComplex z.1).re) ∧
      (∀ z ∈ B, φ.evalComplex z = ((φ.evalComplex z).re : ℂ)) := by
  classical
  rcases hB with ⟨z₀, hz₀, rfl⟩
  let B := connectedComponentIn φ.upperDessinSet z₀
  have hre_eq : ∀ z ∈ φ.upperDessinSet, φ.evalComplex z = ((φ.evalComplex z).re : ℂ) :=
    fun z hz ↦ by
      have him : (φ.evalComplex z).im = 0 := by
        have h1 := (mem_dessinSet_iff φ (z : OnePoint ℂ)).mp hz.2
        rwa [evalProj_coe_of_im_ne_zero hφ hz.1.ne', coe_mem_realProjLine_iff] at h1
      exact Complex.ext (by simp) (by simp [him])
  let y₀ : ℝ := (φ.evalComplex z₀).re
  let Reach : Set ℝ := {y : ℝ | ∃ g : ℝ → ℂ, ContinuousOn g (Set.uIcc y₀ y) ∧
    g y₀ = z₀ ∧ (∀ t ∈ Set.uIcc y₀ y, g t ∈ φ.upperDessinSet ∧ φ.evalComplex (g t) = (t : ℂ))}
  have hy₀_mem : y₀ ∈ Reach := ⟨fun _ ↦ z₀, continuousOn_const, rfl, fun t ht ↦ by
    have hty : t = y₀ := by rw [Set.uIcc_self] at ht; exact ht
    exact ⟨hz₀, hty ▸ hre_eq z₀ hz₀⟩⟩
  have hReach_ord : Reach.OrdConnected := ⟨fun y₁ hy₁ y₂ hy₂ t ht ↦ by
    rcases le_total t y₀ with hty₀ | hy₀t
    · have hsub : Set.uIcc y₀ t ⊆ Set.uIcc y₀ y₁ := by
        rw [Set.uIcc_of_ge hty₀, Set.uIcc_of_ge (ht.1.trans hty₀)]
        exact Set.Icc_subset_Icc_left ht.1
      rcases hy₁ with ⟨g, hg, hg0, hgs⟩
      exact ⟨g, hg.mono hsub, hg0, fun s hs ↦ hgs s (hsub hs)⟩
    · have hsub : Set.uIcc y₀ t ⊆ Set.uIcc y₀ y₂ := by
        rw [Set.uIcc_of_le hy₀t, Set.uIcc_of_le (hy₀t.trans ht.2)]
        exact Set.Icc_subset_Icc_right ht.2
      rcases hy₂ with ⟨g, hg, hg0, hgs⟩
      exact ⟨g, hg.mono hsub, hg0, fun s hs ↦ hgs s (hsub hs)⟩⟩
  have hReach_ne0 : ∀ y ∈ Reach, y ≠ 0 := fun y ⟨g, _, _, hgs⟩ hy0 ↦ by
    subst hy0
    have hspec := hgs 0 Set.right_mem_uIcc
    exact evalComplex_ne_zero_of_forall_ne_zero hφ
      (factorEval_ne_zero_of_im_ne_zero hφ hspec.1.1.ne') (by simpa using hspec.2)
  have hglue : ∀ {y y' : ℝ} {g₁ g₂ : ℝ → ℂ},
      ContinuousOn g₁ (Set.uIcc y₀ y) → g₁ y₀ = z₀ →
      (∀ t ∈ Set.uIcc y₀ y, g₁ t ∈ φ.upperDessinSet ∧ φ.evalComplex (g₁ t) = (t : ℂ)) →
      ContinuousOn g₂ (Set.uIcc y y') → g₂ y = g₁ y →
      (∀ t ∈ Set.uIcc y y', g₂ t ∈ φ.upperDessinSet ∧ φ.evalComplex (g₂ t) = (t : ℂ)) →
      y' ∈ Reach ∧ (∀ g : ℝ → ℂ, ContinuousOn g (Set.uIcc y₀ y') → g y₀ = z₀ →
        (∀ t ∈ Set.uIcc y₀ y', g t ∈ φ.upperDessinSet ∧ φ.evalComplex (g t) = (t : ℂ)) →
        g y' = g₂ y') := by
    have hpaste : ∀ {a b c : ℝ} {f₁ f₂ : ℝ → ℂ}, a ≤ b → b ≤ c →
        ContinuousOn f₁ (Set.Icc a b) → ContinuousOn f₂ (Set.Icc b c) → f₁ b = f₂ b →
        ContinuousOn (fun t ↦ if t ≤ b then f₁ t else f₂ t) (Set.Icc a c) :=
      fun {_ b _ _ _} hab hbc hf₁ hf₂ hfb ↦ by
        rw [← Set.Icc_union_Icc_eq_Icc hab hbc]
        refine (hf₁.congr fun t ht ↦ by simp [ht.2]).union_of_isClosed
          (hf₂.congr fun t ht ↦ by
            by_cases hle : t ≤ b
            · simp [le_antisymm hle ht.1, hfb]
            · simp [hle]) isClosed_Icc isClosed_Icc
    intro y y' g₁ g₂ hg₁ hg₁0 hgs₁ hg₂ hmatch hgs₂
    have hext : ∃ g : ℝ → ℂ, ContinuousOn g (Set.uIcc y₀ y') ∧ g y₀ = z₀ ∧
        (∀ t ∈ Set.uIcc y₀ y', g t ∈ φ.upperDessinSet ∧ φ.evalComplex (g t) = (t : ℂ)) ∧
        g y' = g₂ y' := by
      by_cases hy'in : y' ∈ Set.uIcc y₀ y
      · have hsub₁ := Set.uIcc_subset_uIcc Set.left_mem_uIcc hy'in
        have hsub₂ := Set.uIcc_subset_uIcc Set.right_mem_uIcc hy'in
        have heq_ov := eqOn_of_section_evalComplex hφ hreal isPreconnected_uIcc (hg₁.mono hsub₂) hg₂
          (fun t ht ↦ (hgs₁ t (hsub₂ ht)).1) (fun t ht ↦ (hgs₁ t (hsub₂ ht)).2)
          (fun t ht ↦ (hgs₂ t ht).2) Set.left_mem_uIcc hmatch.symm
        exact ⟨g₁, hg₁.mono hsub₁, hg₁0, fun t ht ↦ hgs₁ t (hsub₁ ht), heq_ov Set.right_mem_uIcc⟩
      · by_cases hy₀in : y₀ ∈ Set.uIcc y y'
        · have hsub₁ := Set.uIcc_subset_uIcc hy₀in Set.right_mem_uIcc
          have hsub₂ : Set.uIcc y y₀ ⊆ Set.uIcc y y' :=
            Set.uIcc_subset_uIcc Set.left_mem_uIcc hy₀in
          have heq_ov := eqOn_of_section_evalComplex hφ hreal isPreconnected_uIcc
            (Set.uIcc_comm y₀ y ▸ hg₁) (hg₂.mono hsub₂)
            (fun t ht ↦ (hgs₁ t (Set.uIcc_comm y y₀ ▸ ht)).1)
            (fun t ht ↦ (hgs₁ t (Set.uIcc_comm y y₀ ▸ ht)).2)
            (fun t ht ↦ (hgs₂ t (hsub₂ ht)).2) Set.left_mem_uIcc hmatch.symm
          exact ⟨g₂, hg₂.mono hsub₁, (heq_ov Set.right_mem_uIcc).symm.trans hg₁0,
            fun t ht ↦ hgs₂ t (hsub₁ ht), rfl⟩
        · have hyin : (y₀ ≤ y ∧ y ≤ y') ∨ (y' ≤ y ∧ y ≤ y₀) := by
            simp only [Set.mem_uIcc] at hy'in hy₀in
            rcases le_total y₀ y with hle | hge <;> rcases le_total y y' with hle' | hge'
            · exact Or.inl ⟨hle, hle'⟩
            · exfalso
              rcases le_total y₀ y' with h | h
              · exact hy'in (Or.inl ⟨h, hge'⟩)
              · exact hy₀in (Or.inr ⟨h, hle⟩)
            · exfalso
              rcases le_total y' y₀ with h | h
              · exact hy'in (Or.inr ⟨hle', h⟩)
              · exact hy₀in (Or.inl ⟨hge, h⟩)
            · exact Or.inr ⟨hge', hge⟩
          rcases hyin with ⟨hy₀y, hyy'⟩ | ⟨hy'y, hyy₀⟩
          · refine ⟨fun t ↦ if t ≤ y then g₁ t else g₂ t, ?_, by simp [hy₀y, hg₁0], fun t ht ↦ ?_,
              ?_⟩
            · rw [Set.uIcc_of_le (hy₀y.trans hyy')]
              exact hpaste hy₀y hyy' (Set.uIcc_of_le hy₀y ▸ hg₁) (Set.uIcc_of_le hyy' ▸ hg₂)
                hmatch.symm
            · rw [Set.uIcc_of_le (hy₀y.trans hyy')] at ht
              by_cases hle : t ≤ y
              · simpa [hle] using hgs₁ t (by rw [Set.uIcc_of_le hy₀y]; exact ⟨ht.1, hle⟩)
              · simpa [hle] using hgs₂ t
                  (by rw [Set.uIcc_of_le hyy']; exact ⟨(not_le.mp hle).le, ht.2⟩)
            · by_cases h : y' ≤ y
              · simp [le_antisymm h hyy', hmatch]
              · simp [h]
          · refine ⟨fun t ↦ if t ≤ y then g₂ t else g₁ t, ?_, ?_, fun t ht ↦ ?_, by simp [hy'y]⟩
            · rw [Set.uIcc_of_ge (hy'y.trans hyy₀)]
              exact hpaste hy'y hyy₀ (Set.uIcc_of_ge hy'y ▸ hg₂) (Set.uIcc_of_ge hyy₀ ▸ hg₁) hmatch
            · by_cases hle : y₀ ≤ y
              · have hEq := le_antisymm hle hyy₀
                simp only [hle, ite_true]; rw [hEq, hmatch, ← hEq, hg₁0]
              · simp [hle, hg₁0]
            · rw [Set.uIcc_of_ge (hy'y.trans hyy₀)] at ht
              by_cases hle : t ≤ y
              · simpa [hle] using hgs₂ t (by rw [Set.uIcc_of_ge hy'y]; exact ⟨ht.1, hle⟩)
              · simpa [hle] using hgs₁ t
                  (by rw [Set.uIcc_of_ge hyy₀]; exact ⟨(not_le.mp hle).le, ht.2⟩)
    rcases hext with ⟨g, hg, hg0, hgs, hgy'⟩
    refine ⟨⟨g, hg, hg0, hgs⟩, fun g' hg' hg'0 hgs' ↦ ?_⟩
    exact (eqOn_of_section_evalComplex hφ hreal isPreconnected_uIcc hg' hg
      (fun t ht ↦ (hgs' t ht).1) (fun t ht ↦ (hgs' t ht).2)
      (fun t ht ↦ (hgs t ht).2) Set.left_mem_uIcc (hg'0.trans hg0.symm)
      Set.right_mem_uIcc).trans hgy'
  let s : ℝ → ℂ := fun y ↦ if hy : y ∈ Reach then (Classical.choose hy) y else 0
  have hs_eq : ∀ {y : ℝ} (hy : y ∈ Reach) {g : ℝ → ℂ}, ContinuousOn g (Set.uIcc y₀ y) → g y₀ = z₀ →
      (∀ t ∈ Set.uIcc y₀ y, g t ∈ φ.upperDessinSet ∧ φ.evalComplex (g t) = (t : ℂ)) →
      s y = g y := fun {y} hy g hg hg0 hgs ↦ by
    simp only [s, hy, dite_true]
    obtain ⟨hgc, hgc0, hgcs⟩ := Classical.choose_spec hy
    exact eqOn_of_section_evalComplex hφ hreal isPreconnected_uIcc hgc hg
      (fun t ht ↦ (hgcs t ht).1) (fun t ht ↦ (hgcs t ht).2)
      (fun t ht ↦ (hgs t ht).2) Set.left_mem_uIcc (hgc0.trans hg0.symm) Set.right_mem_uIcc
  have hs_spec : ∀ y ∈ Reach, s y ∈ φ.upperDessinSet ∧ φ.evalComplex (s y) = (y : ℂ) :=
    fun y hy ↦ by
      simp only [s, hy, dite_true]; exact (Classical.choose_spec hy).2.2 y Set.right_mem_uIcc
  have hs_y₀ : s y₀ = z₀ := by
    obtain ⟨g, hg, hg0, hgs⟩ := id hy₀_mem; rw [hs_eq hy₀_mem hg hg0 hgs, hg0]
  have hlocal_s : ∀ y ∈ Reach, ∃ (e : OpenPartialHomeomorph ℂ ℂ) (δ : ℝ), 0 < δ ∧
      s y ∈ e.source ∧ e.source ⊆ upperHalfSet ∧ (∀ z ∈ e.source, e z = φ.evalComplex z) ∧
      e.target = Metric.ball (y : ℂ) δ ∧ Metric.ball y δ ⊆ Reach ∧
      (∀ t ∈ Metric.ball y δ, s t = e.symm (t : ℂ)) := fun y hy ↦ by
    obtain ⟨hsy_up, hsy_ev⟩ := hs_spec y hy
    obtain ⟨e, δ, hδ, hsrc, hsub_up, he_eq, htgt, _⟩ :=
      local_inverse_evalComplex_upperDessin hφ hreal hsy_up
    rw [hsy_ev] at htgt
    obtain ⟨hcont_loc, hg_loc⟩ := real_section_of_local_inverse hφ hsub_up he_eq htgt
    have hsymm_y : e.symm (y : ℂ) = s y := by rw [← hsy_ev, ← he_eq _ hsrc, e.left_inv hsrc]
    obtain ⟨g₁, hg₁, hg₁0, hgs₁⟩ := id hy
    have hball_reach : ∀ t ∈ Metric.ball y δ, t ∈ Reach ∧ s t = e.symm (t : ℂ) := fun t ht ↦ by
      have hsub_u := (convex_ball y δ).ordConnected.uIcc_subset (Metric.mem_ball_self hδ) ht
      obtain ⟨ht_r, huniq⟩ := hglue hg₁ hg₁0 hgs₁ (hcont_loc.mono hsub_u)
        (hsymm_y.trans (hs_eq hy hg₁ hg₁0 hgs₁)) (fun u hu ↦ hg_loc u (hsub_u hu))
      obtain ⟨gt, hgt, hgt0, hgst⟩ := id ht_r
      exact ⟨ht_r, by rw [hs_eq ht_r hgt hgt0 hgst, huniq gt hgt hgt0 hgst]⟩
    exact ⟨e, δ, hδ, hsrc, hsub_up, he_eq, htgt, fun t ht ↦ (hball_reach t ht).1,
      fun t ht ↦ (hball_reach t ht).2⟩
  have hReach_open : IsOpen Reach := Metric.isOpen_iff.mpr fun y hy ↦ by
    obtain ⟨_, δ, hδ, _, _, _, _, hsub, _⟩ := hlocal_s y hy; exact ⟨δ, hδ, hsub⟩
  have hs_cont : ContinuousOn s Reach := fun y hy ↦ by
    obtain ⟨e, δ, hδ, _, _, _, htgt, _, hmatch⟩ := hlocal_s y hy
    exact (((e.continuousOn_invFun.continuousAt (e.open_target.mem_nhds
        (htgt ▸ Metric.mem_ball_self hδ))).comp Complex.continuous_ofReal.continuousAt).congr
      (Filter.eventually_of_mem (Metric.ball_mem_nhds y hδ) fun t ht ↦
        (hmatch t ht).symm)).continuousWithinAt
  have himg_sub_B : s '' Reach ⊆ B :=
    (hReach_ord.isPreconnected.image s hs_cont).subset_connectedComponentIn ⟨y₀, hy₀_mem, hs_y₀⟩
      (by rintro _ ⟨y, hy, rfl⟩; exact (hs_spec y hy).1)
  have hB_sub_img : B ⊆ s '' Reach := by
    have hmem_ball_re : ∀ {a b δ : ℝ}, (a : ℂ) ∈ Metric.ball (b : ℂ) δ → a ∈ Metric.ball b δ :=
      fun h ↦ by
        rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real] at h
        exact Metric.mem_ball.mpr h
    have hclopen : IsClopen {z : B | z.1 ∈ s '' Reach} := by
      refine ⟨?_, ?_⟩
      · rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
        rintro ⟨z, hzB⟩ hznot
        have hz_up := connectedComponentIn_subset _ _ hzB
        obtain ⟨e, δ, hδ, hsrc, hsub_up, he_eq, htgt, _⟩ :=
          local_inverse_evalComplex_upperDessin hφ hreal hz_up
        obtain ⟨r, hr, hr_sub⟩ := Metric.isOpen_iff.mp e.open_source z hsrc
        rw [Metric.nhds_basis_ball.mem_iff]
        refine ⟨r, hr, fun ⟨w, hwB⟩ hw_ball ⟨y₁, hy₁, hsy₁⟩ ↦ hznot ?_⟩
        dsimp only at hsy₁
        have hw_src : w ∈ e.source := hr_sub hw_ball
        have hy_eq := hre_eq z hz_up; let y : ℝ := (φ.evalComplex z).re
        rw [hy_eq] at htgt
        obtain ⟨hcont_loc, hg_loc⟩ := real_section_of_local_inverse hφ hsub_up he_eq htgt
        have hy₁_ball : y₁ ∈ Metric.ball y δ := hmem_ball_re <| by
          have := htgt ▸ e.map_source hw_src
          rwa [he_eq w hw_src, ← hsy₁, (hs_spec y₁ hy₁).2] at this
        have hsub_u := (convex_ball y δ).ordConnected.uIcc_subset hy₁_ball (Metric.mem_ball_self hδ)
        have hsymm_y₁ : e.symm (y₁ : ℂ) = w := by
          rw [← (hs_spec y₁ hy₁).2, hsy₁, ← he_eq w hw_src, e.left_inv hw_src]
        obtain ⟨g₁, hg₁, hg₁0, hgs₁⟩ := id hy₁
        obtain ⟨hy_r, huniq⟩ := hglue hg₁ hg₁0 hgs₁ (hcont_loc.mono hsub_u)
          (hsymm_y₁.trans ((hs_eq hy₁ hg₁ hg₁0 hgs₁).symm.trans hsy₁).symm)
          (fun u hu ↦ hg_loc u (hsub_u hu))
        obtain ⟨gy, hgy, hgy0, hgsy⟩ := id hy_r
        exact ⟨y, hy_r, by rw [hs_eq hy_r hgy hgy0 hgsy, huniq gy hgy hgy0 hgsy,
          ← hy_eq, ← he_eq z hsrc, e.left_inv hsrc]⟩
      · rw [isOpen_iff_mem_nhds]
        rintro ⟨z, hzB⟩ ⟨y, hy, hsy⟩
        dsimp only at hsy
        obtain ⟨e, δ, _, hsrc, _, he_eq, htgt, hball_r, hmatch⟩ := hlocal_s y hy
        obtain ⟨r, hr, hr_sub⟩ := Metric.isOpen_iff.mp e.open_source z (hsy ▸ hsrc)
        rw [Metric.nhds_basis_ball.mem_iff]
        refine ⟨r, hr, fun ⟨w, hwB⟩ hw_ball ↦ ?_⟩
        have hw_src : w ∈ e.source := hr_sub hw_ball
        have hw_eq := hre_eq w (connectedComponentIn_subset _ _ hwB)
        have ht_ball : (φ.evalComplex w).re ∈ Metric.ball y δ := hmem_ball_re <| by
          have := htgt ▸ e.map_source hw_src; rwa [he_eq w hw_src, hw_eq] at this
        exact ⟨_, hball_r ht_ball, by
          rw [hmatch _ ht_ball, ← hw_eq, ← he_eq w hw_src, e.left_inv hw_src]⟩
    have _ : PreconnectedSpace B :=
      isPreconnected_iff_preconnectedSpace.mp isPreconnected_connectedComponentIn
    have huniv := (isClopen_iff.mp hclopen).resolve_left
      (Set.Nonempty.ne_empty ⟨⟨z₀, mem_connectedComponentIn hz₀⟩, ⟨y₀, hy₀_mem, hs_y₀⟩⟩)
    intro z hzB
    have : (⟨z, hzB⟩ : B) ∈ {x : B | x.1 ∈ s '' Reach} := by rw [huniv]; trivial
    exact this
  have hB_eq : B = s '' Reach := subset_antisymm hB_sub_img himg_sub_B
  have hsign : Reach ⊆ Set.Ioi 0 ∨ Reach ⊆ Set.Iio 0 := by
    rcases lt_or_gt_of_ne (hReach_ne0 y₀ hy₀_mem) with hneg | hpos
    · right; intro y hy; by_contra hge
      exact hReach_ne0 0 (hReach_ord.out hy₀_mem hy ⟨hneg.le, not_lt.mp hge⟩) rfl
    · left; intro y hy; by_contra hle
      exact hReach_ne0 0 (hReach_ord.out hy hy₀_mem ⟨not_lt.mp hle, hpos.le⟩) rfl
  let fwd : B → Reach := fun z ↦ ⟨(φ.evalComplex z.1).re, by
    rcases (hB_eq ▸ z.2 : z.1 ∈ s '' Reach) with ⟨y, hy, hsy⟩
    rwa [← hsy, (hs_spec y hy).2, Complex.ofReal_re]⟩
  let inv : Reach → B := fun y ↦ ⟨s y.1, hB_eq ▸ ⟨y.1, y.2, rfl⟩⟩
  refine ⟨Reach, ⟨⟨fwd, inv, fun z ↦ Subtype.ext ?_, fun y ↦ Subtype.ext ?_⟩, ?_, ?_⟩,
    ⟨y₀, hy₀_mem⟩, hReach_open, hReach_ord, hsign, fun _ ↦ rfl,
    fun z hz ↦ hre_eq z (connectedComponentIn_subset _ _ hz)⟩
  · rcases (hB_eq ▸ z.2 : z.1 ∈ s '' Reach) with ⟨y, hy, hsy⟩
    dsimp only [inv, fwd]; rw [← hsy, (hs_spec y hy).2, Complex.ofReal_re]
  · dsimp only [inv, fwd]; rw [(hs_spec y.1 y.2).2, Complex.ofReal_re]
  · exact (Complex.continuous_re.comp_continuousOn fun z (hz : z ∈ B) ↦
      (φ.analyticAt_evalComplex (factorEval_ne_zero_of_im_ne_zero hφ
        (connectedComponentIn_subset _ _ hz).1.ne')).continuousAt.continuousWithinAt).domRestrict
      |>.subtype_mk _
  · exact (continuousOn_iff_continuous_domRestrict.mp hs_cont).subtype_mk _

/-- Complex evaluation $\varphi$ is injective on every upper-half-plane branch component when all
finite non-special critical points are real. -/
theorem injOn_evalComplex_of_mem_upperBranchComponents {φ : SplitRatMap ι} (hφ : φ.IsRegular)
    (hreal : ∀ z : ℂ, φ.IsNonSpecialCritPoint z → z.im = 0)
    {B : Set ℂ} (hB : B ∈ φ.upperBranchComponents) : Set.InjOn φ.evalComplex B := by
  obtain ⟨_, e, _, _, _, _, he, _⟩ :=
    exists_homeomorph_interval_of_mem_upperBranchComponents hφ hreal hB
  intro z₁ hz₁ z₂ hz₂ hEq
  have hsub : (e ⟨z₁, hz₁⟩ : ℝ) = (e ⟨z₂, hz₂⟩ : ℝ) := by rw [he, he, hEq]
  exact congr_arg Subtype.val (e.injective (Subtype.ext hsub))

private lemma evalComplex_eq_one_of_isOnePoint {φ : SplitRatMap ι} (hφ : φ.IsRegular)
    {B : Set ℂ} (hB : B ∈ φ.upperBranchComponents) {z : ℂ} (hzB : z ∈ B)
    (hz1 : φ.IsOnePoint (z : OnePoint ℂ)) : φ.evalComplex z = 1 :=
  OnePoint.coe_injective <| by
    rw [← evalProj_coe_of_im_ne_zero hφ
      (subset_upperDessinSet_of_mem_upperBranchComponents hB hzB).1.ne']
    exact (isOnePoint_iff φ _).mp hz1

/-- Every upper-half-plane branch component contains at most one $1$-point of $\varphi$. -/
theorem subsingleton_onePoint_on_upperBranchComponent {φ : SplitRatMap ι} (hφ : φ.IsRegular)
    (hreal : ∀ z : ℂ, φ.IsNonSpecialCritPoint z → z.im = 0)
    {B : Set ℂ} (hB : B ∈ φ.upperBranchComponents) :
    {z ∈ B | φ.IsOnePoint (z : OnePoint ℂ)}.Subsingleton := fun _ h₁ _ h₂ ↦
  injOn_evalComplex_of_mem_upperBranchComponents hφ hreal hB h₁.1 h₂.1
    ((evalComplex_eq_one_of_isOnePoint hφ hB h₁.1 h₁.2).trans
      (evalComplex_eq_one_of_isOnePoint hφ hB h₂.1 h₂.2).symm)

/-- An upper-half-plane branch component where $\mathrm{Re}\,\varphi < 0$ contains no $1$-points. -/
theorem not_isOnePoint_on_upperBranchComponent_of_re_neg {φ : SplitRatMap ι} (hφ : φ.IsRegular)
    (hreal : ∀ z : ℂ, φ.IsNonSpecialCritPoint z → z.im = 0)
    {B : Set ℂ} (hB : B ∈ φ.upperBranchComponents)
    (hneg : ∃ z ∈ B, (φ.evalComplex z).re < 0) {z : ℂ} (hz : z ∈ B) :
    ¬ φ.IsOnePoint (z : OnePoint ℂ) := by
  obtain ⟨J, e, _, _, _, hsign, he, _⟩ :=
    exists_homeomorph_interval_of_mem_upperBranchComponents hφ hreal hB
  rcases hneg with ⟨w, hwB, hw_neg⟩
  have hJ_neg : J ⊆ Set.Iio 0 := hsign.resolve_left fun hpos ↦
    lt_asymm hw_neg (by simpa [he ⟨w, hwB⟩] using hpos (e ⟨w, hwB⟩).2)
  intro h1
  have hz_neg : (φ.evalComplex z).re < 0 := by simpa [he ⟨z, hz⟩] using hJ_neg (e ⟨z, hz⟩).2
  rw [evalComplex_eq_one_of_isOnePoint hφ hB hz h1, Complex.one_re] at hz_neg; linarith

/-- Unique $1$-point characterization on zero--pole upper branches: an upper branch component $B$
joining a zero $p$ and a pole $q$ contains a unique $1$-point if and only if
$\mathrm{Re}\,\varphi > 0$ on $B$. -/
theorem existsUnique_onePoint_on_upperBranchComponent_iff {φ : SplitRatMap ι} (hφ : φ.IsRegular)
    (hreal : ∀ z : ℂ, φ.IsNonSpecialCritPoint z → z.im = 0)
    {p q : OnePoint ℝ} {B : Set ℂ} (hB : B ∈ φ.upperPairBranchSet p q)
    (hp : φ.IsZeroPoint (embedRealProj p)) (hq : φ.IsPolePoint (embedRealProj q)) :
    (∃! z : ℂ, z ∈ B ∧ φ.IsOnePoint (z : OnePoint ℂ)) ↔
      ∃ z ∈ B, 0 < (φ.evalComplex z).re := by
  rcases (mem_upperPairBranchSet_iff φ p q B).mp hB with ⟨_, hpB, hqB⟩
  have hBcomp : B ∈ φ.upperBranchComponents := hpB.1
  constructor
  · rintro ⟨z, ⟨hzB, hz1⟩, _⟩
    exact ⟨z, hzB, by
      rw [evalComplex_eq_one_of_isOnePoint hφ hBcomp hzB hz1, Complex.one_re]; norm_num⟩
  · rintro ⟨w₀, hw₀B, hw₀_pos⟩
    obtain ⟨J, e, _, _, hJ_ord, hsign, he, hre_eq⟩ :=
      exists_homeomorph_interval_of_mem_upperBranchComponents hφ hreal hBcomp
    have hJ_pos : J ⊆ Set.Ioi 0 := hsign.resolve_right fun hneg ↦
      lt_asymm hw₀_pos (by simpa [he ⟨w₀, hw₀B⟩] using hneg (e ⟨w₀, hw₀B⟩).2)
    have h0_cl :
        ((0 : ℂ) : OnePoint ℂ) ∈ closure (φ.evalProj '' ((↑) '' B : Set (OnePoint ℂ))) := by
      rw [← (isZeroPoint_iff φ _).mp hp]
      exact image_closure_subset_closure_image (φ.continuous_evalProj hφ) ⟨_, hpB.2, rfl⟩
    have hinf_cl : (∞ : OnePoint ℂ) ∈ closure (φ.evalProj '' ((↑) '' B : Set (OnePoint ℂ))) := by
      rw [← (isPolePoint_iff φ _).mp hq]
      exact image_closure_subset_closure_image (φ.continuous_evalProj hφ) ⟨_, hqB.2, rfl⟩
    obtain ⟨_, ⟨z₁, hz₁_ball, rfl⟩, ⟨_, ⟨w₁, hw₁B, rfl⟩, hEq₁⟩⟩ := mem_closure_iff.mp h0_cl _
      (OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball)
      ⟨(0 : ℂ), Metric.mem_ball_self zero_lt_one, rfl⟩
    have hw₁_ev : φ.evalComplex w₁ = z₁ := OnePoint.coe_injective <| by
      rw [← evalProj_coe_of_im_ne_zero hφ
        (subset_upperDessinSet_of_mem_upperBranchComponents hBcomp hw₁B).1.ne', hEq₁]
    have hy₁_lt : (e ⟨w₁, hw₁B⟩ : ℝ) < 1 := by
      have hnorm : |(e ⟨w₁, hw₁B⟩ : ℝ)| < 1 := by
        rw [← Real.norm_eq_abs, he ⟨w₁, hw₁B⟩, ← Complex.norm_real, ← hre_eq w₁ hw₁B, hw₁_ev]
        simpa [Metric.mem_ball, dist_zero_right] using hz₁_ball
      rwa [abs_of_pos (hJ_pos (e ⟨w₁, hw₁B⟩).2)] at hnorm
    obtain ⟨_, hnot_cb, ⟨_, ⟨w₂, hw₂B, rfl⟩, hEq₂⟩⟩ := mem_closure_iff.mp hinf_cl _
      ((isCompact_closedBall (0 : ℂ) 1 |>.image OnePoint.continuous_coe).isClosed.isOpen_compl)
      (by rintro ⟨_, _, h⟩; exact OnePoint.coe_ne_infty _ h)
    have hy₂_gt : 1 < (e ⟨w₂, hw₂B⟩ : ℝ) := by
      by_contra hle; push Not at hle; apply hnot_cb
      refine ⟨φ.evalComplex w₂, ?_, by
        rw [← evalProj_coe_of_im_ne_zero hφ
          (subset_upperDessinSet_of_mem_upperBranchComponents hBcomp hw₂B).1.ne', hEq₂]⟩
      rwa [Metric.mem_closedBall, dist_zero_right, hre_eq w₂ hw₂B, Complex.norm_real,
        ← he ⟨w₂, hw₂B⟩, Real.norm_eq_abs, abs_of_pos (hJ_pos (e ⟨w₂, hw₂B⟩).2)]
    have h1_mem : (1 : ℝ) ∈ J :=
      hJ_ord.out (e ⟨w₁, hw₁B⟩).2 (e ⟨w₂, hw₂B⟩).2 ⟨hy₁_lt.le, hy₂_gt.le⟩
    let z : ℂ := (e.symm ⟨1, h1_mem⟩).1
    have hzB : z ∈ B := (e.symm ⟨1, h1_mem⟩).2
    have hz_ev : φ.evalComplex z = 1 := by
      have hre : (φ.evalComplex z).re = 1 := by simpa [z] using (he (e.symm ⟨1, h1_mem⟩)).symm
      rw [hre_eq z hzB, hre, Complex.ofReal_one]
    have hz1 : φ.IsOnePoint (z : OnePoint ℂ) := (isOnePoint_iff φ _).mpr <| by
      rw [evalProj_coe_of_im_ne_zero hφ
        (subset_upperDessinSet_of_mem_upperBranchComponents hBcomp hzB).1.ne', hz_ev]
    exact ⟨z, ⟨hzB, hz1⟩, fun w hw ↦
      subsingleton_onePoint_on_upperBranchComponent hφ hreal hBcomp hw ⟨hzB, hz1⟩⟩

/-- Parity form of the unique $1$-point characterization: an upper branch component $B$ joining a
zero $p$ and a pole $q$ contains a unique $1$-point if and only if its constant harmonic argument
level is an even integer multiple of $\pi$. -/
theorem existsUnique_onePoint_on_upperBranchComponent_iff_even_harmonicArg {φ : SplitRatMap ι}
    (hφ : φ.IsRegular) (hreal : ∀ z : ℂ, φ.IsNonSpecialCritPoint z → z.im = 0)
    {p q : OnePoint ℝ} {B : Set ℂ} (hB : B ∈ φ.upperPairBranchSet p q)
    (hp : φ.IsZeroPoint (embedRealProj p)) (hq : φ.IsPolePoint (embedRealProj q)) :
    (∃! z : ℂ, z ∈ B ∧ φ.IsOnePoint (z : OnePoint ℂ)) ↔
      ∃ m : ℤ, Even m ∧ ∀ z ∈ B, φ.harmonicArg z = m * Real.pi := by
  have hBcomp : B ∈ φ.upperBranchComponents :=
    ((mem_upperPairBranchSet_iff φ p q B).mp hB).2.1.1
  rw [existsUnique_onePoint_on_upperBranchComponent_iff hφ hreal hB hp hq]
  obtain ⟨m, hm, _⟩ := exists_harmonicArg_eq_int_mul_pi_on_upperBranchComponent hφ hBcomp
  obtain ⟨z₀, hz₀B⟩ := nonempty_of_mem_upperBranchComponents hBcomp
  constructor
  · rintro ⟨z, hzB, hz_pos⟩
    refine ⟨m, ?_, hm⟩
    rcases Int.even_or_odd m with hev | hodd
    · exact hev
    · exfalso
      have hneg := evalComplex_re_neg_of_harmonicArg_eq_odd_mul_pi hφ.leadConst_ne_zero
        (factorEval_ne_zero_of_im_ne_zero hφ
          (subset_upperDessinSet_of_mem_upperBranchComponents hBcomp hzB).1.ne') (hm z hzB) hodd
      linarith
  · rintro ⟨m', hm'_even, hm'⟩
    exact ⟨z₀, hz₀B, evalComplex_re_pos_of_harmonicArg_eq_even_mul_pi hφ.leadConst_ne_zero
      (factorEval_ne_zero_of_im_ne_zero hφ
        (subset_upperDessinSet_of_mem_upperBranchComponents hBcomp hz₀B).1.ne')
      (hm' z₀ hz₀B) hm'_even⟩

end SplitRatMap

end BranchHomeomorphismAndOnePoints

end RealDessin
