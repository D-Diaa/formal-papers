/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Logic.Equiv.Fin.Basic

import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shimura Holomorphic Boundary Weight Specialization on Hermitian Tube Domains

Self-contained formalization of G. Shimura's boundary specialization of the Hermitian confluent
hypergeometric Whittaker function at the holomorphic and unitary Siegel-Weil boundary point
$\gamma = s - \kappa / 2 = 0$, that is, $s_0 = \kappa / 2 = (m - r) / 2$ for general tube rank
$r \ge 2$ and ambient dimension $m > r$ under explicit subtraction and even parity guards:
* G. Shimura, *Confluent hypergeometric functions on tube domains*, Math. Ann. 260 (1982),
  269-302, Section 3 and Theorem 4.2.
* G. Shimura, *Euler Products and Eisenstein Series*, CBMS Regional Conference Series in
  Mathematics 93, American Mathematical Society (1997), Section 16.5 and Theorem 17.5.
-/

@[expose] public section

open Filter Matrix MeasureTheory Set Topology
open scoped BigOperators ComplexOrder

namespace NumberTheory.Automorphic.BoundaryWeightValue

/-! ### 1. Hermitian Cone Geometry, Self-Duality, and Spectral Inertia -/
/-- Real part of the Hermitian sesquilinear quadratic form $v^\dagger \beta v$ on $\mathbb{C}^r$. -/
def hermQuad {r : ℕ} (β : Matrix (Fin r) (Fin r) ℂ) (v : Fin r → ℂ) : ℝ :=
  Complex.re (star v ⬝ᵥ (β *ᵥ v))
/-- Evaluation of `hermQuad` at the zero vector yields `0`. -/
@[scoped simp] theorem hermQuad_zero_right {r : ℕ} (β : Matrix (Fin r) (Fin r) ℂ) :
    hermQuad β 0 = 0 := by simp [hermQuad]
private lemma ofReal_hermQuad_of_isHermitian {r : ℕ} {β : Matrix (Fin r) (Fin r) ℂ}
    (hβ : β.IsHermitian) (v : Fin r → ℂ) : (hermQuad β v : ℂ) = star v ⬝ᵥ (β *ᵥ v) :=
  Complex.ext rfl (by simpa using (hβ.im_star_dotProduct_mulVec_self v).symm)
/-- Congruence identity $(v, (h^\dagger \beta h) v) = (h v, \beta (h v))$ for `hermQuad`. -/
theorem hermQuad_congruence {r : ℕ} (β h : Matrix (Fin r) (Fin r) ℂ) (v : Fin r → ℂ) :
    hermQuad (hᴴ * β * h) v = hermQuad β (h *ᵥ v) := by
  unfold hermQuad
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.star_mulVec]
/-- Real determinant `Re(det g)` of a complex $r \times r$ matrix. -/
noncomputable def coneDet {r : ℕ} (g : Matrix (Fin r) (Fin r) ℂ) : ℝ := Complex.re g.det
private lemma re_prod_ofReal {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    Complex.re (∏ i ∈ s, (@RCLike.ofReal ℂ _ (f i))) = ∏ i ∈ s, f i := by
  change Complex.re (∏ i ∈ s, (f i : ℂ)) = ∏ i ∈ s, f i
  rw [← Complex.ofReal_prod, Complex.ofReal_re]
private lemma ofReal_detReal_of_isHermitian {r : ℕ} {g : Matrix (Fin r) (Fin r) ℂ}
    (hg : g.IsHermitian) : (coneDet g : ℂ) = g.det := by
  rw [coneDet, hg.det_eq_prod_eigenvalues, re_prod_ofReal Finset.univ]
  exact Complex.ofReal_prod Finset.univ hg.eigenvalues
/-- Congruence scaling of `coneDet` under $g \mapsto h^\dagger g h$ for Hermitian $g$. -/
theorem detReal_congruence {r : ℕ} {g : Matrix (Fin r) (Fin r) ℂ} (hg : g.IsHermitian)
    (h : Matrix (Fin r) (Fin r) ℂ) : coneDet (hᴴ * g * h) = Complex.normSq h.det * coneDet g := by
  have hdet : (hᴴ * g * h).det = ((Complex.normSq h.det * coneDet g : ℝ) : ℂ) := by
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose,
      ← ofReal_detReal_of_isHermitian hg, Complex.star_def, Complex.ofReal_mul, ← Complex.mul_conj]
    ring
  simpa [coneDet] using congrArg Complex.re hdet
/-- Positive-definite complex Hermitian matrices have positive `coneDet` and unit determinant. -/
theorem detReal_pos_and_isUnit_of_posDef {r : ℕ} {g : Matrix (Fin r) (Fin r) ℂ}
    (hg : g.PosDef) : 0 < coneDet g ∧ IsUnit g.det := by
  have hpos : 0 < coneDet g := by
    rw [coneDet, hg.isHermitian.det_eq_prod_eigenvalues, re_prod_ofReal Finset.univ]
    exact Finset.prod_pos fun i _ ↦ hg.eigenvalues_pos i
  refine ⟨hpos, Ne.isUnit ?_⟩
  rw [← ofReal_detReal_of_isHermitian hg.isHermitian]
  exact Complex.ofReal_ne_zero.mpr hpos.ne'
private lemma detReal_nonneg_of_posSemidef {r : ℕ} {β : Matrix (Fin r) (Fin r) ℂ}
    (hβ : β.PosSemidef) : 0 ≤ coneDet β := by
  rw [coneDet, hβ.isHermitian.det_eq_prod_eigenvalues, re_prod_ofReal Finset.univ]
  exact Finset.prod_nonneg fun i _ ↦ hβ.eigenvalues_nonneg i
/-- Characterization of `Matrix.PosDef` via strict positivity of `hermQuad` on nonzero vectors. -/
theorem posDef_iff_hermQuad_pos {r : ℕ} {g : Matrix (Fin r) (Fin r) ℂ} :
    g.PosDef ↔ g.IsHermitian ∧ ∀ v : Fin r → ℂ, v ≠ 0 → 0 < hermQuad g v := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine and_congr_right fun hg ↦ forall_congr' fun v ↦ imp_congr_right fun _ ↦ ?_
  rw [← ofReal_hermQuad_of_isHermitian hg v]
  exact Complex.zero_lt_real
/-- Characterization of `Matrix.PosSemidef` via nonnegativity of `hermQuad`. -/
theorem posSemidef_iff_hermQuad_nonneg {r : ℕ} {β : Matrix (Fin r) (Fin r) ℂ} :
    β.PosSemidef ↔ β.IsHermitian ∧ ∀ v : Fin r → ℂ, 0 ≤ hermQuad β v := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine and_congr_right fun hβ ↦ forall_congr' fun v ↦ ?_
  rw [← ofReal_hermQuad_of_isHermitian hβ v]
  exact Complex.zero_le_real
private lemma im_trace_mul_of_isHermitian {r : ℕ} {β g : Matrix (Fin r) (Fin r) ℂ}
    (hβ : β.IsHermitian) (hg : g.IsHermitian) : Complex.im (β * g).trace = 0 := by
  have hconj : star (β * g).trace = (β * g).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hg.eq, hβ.eq]
    exact Matrix.trace_mul_comm g β
  have him : (star (β * g).trace).im = (β * g).trace.im := congrArg Complex.im hconj
  simp only [Complex.star_def, Complex.conj_im] at him
  linarith
/-- Spectral trace expansion of $\mathrm{Re}\,\mathrm{tr}(\beta g)$ along eigenvectors of $g$. -/
theorem re_trace_mul_eq_sum_eigenvalues {r : ℕ} {β g : Matrix (Fin r) (Fin r) ℂ}
    (hg : g.IsHermitian) : Complex.re (β * g).trace =
      ∑ i : Fin r, hg.eigenvalues i * hermQuad β (hg.eigenvectorBasis i) := by
  let U : Matrix (Fin r) (Fin r) ℂ := hg.eigenvectorUnitary
  let D : Matrix (Fin r) (Fin r) ℂ := Matrix.diagonal (RCLike.ofReal ∘ hg.eigenvalues)
  have hbg : (β * g).trace = (β * (U * D * Uᴴ)).trace := by
    have hspec : g = U * D * star U := by
      simpa [U, D, Unitary.conjStarAlgAut_apply] using hg.spectral_theorem
    rw [hspec, Matrix.star_eq_conjTranspose]
  have htr : (β * g).trace = ∑ i : Fin r, (hg.eigenvalues i : ℂ) * (Uᴴ * β * U) i i := by
    have hcyc : (β * (U * D * Uᴴ)).trace = ((Uᴴ * β * U) * D).trace := by
      calc
        (β * (U * D * Uᴴ)).trace = (((β * U * D)) * Uᴴ).trace := by simp only [Matrix.mul_assoc]
        _ = (Uᴴ * (β * U * D)).trace := Matrix.trace_mul_comm _ Uᴴ
        _ = ((Uᴴ * β * U) * D).trace := by simp only [Matrix.mul_assoc]
    rw [hbg, hcyc]
    simp [Matrix.trace, Matrix.diag, D, mul_comm]
  rw [htr, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Complex.re_ofReal_mul]
  have hquad : hermQuad (Uᴴ * β * U) (Pi.single i 1) = hermQuad β (hg.eigenvectorBasis i) := by
    rw [hermQuad_congruence, hg.eigenvectorUnitary_mulVec i]
  have hlhs : hermQuad (Uᴴ * β * U) (Pi.single i 1) = Complex.re ((Uᴴ * β * U) i i) := by
    simp [hermQuad, Matrix.col_apply]
  rw [← hlhs, hquad]
private lemma re_trace_mul_nonneg_of_posSemidef {r : ℕ} {β g : Matrix (Fin r) (Fin r) ℂ}
    (hβ : β.PosSemidef) (hg : g.PosDef) : 0 ≤ Complex.re (β * g).trace := by
  rw [re_trace_mul_eq_sum_eigenvalues hg.isHermitian]
  exact Finset.sum_nonneg fun i _ ↦
    mul_nonneg (hg.eigenvalues_pos i).le ((posSemidef_iff_hermQuad_nonneg.mp hβ).2 _)
/-- For $g \in P_r$ and $\beta \in P_r$ with $1 \le r$, $\mathrm{Re}\,\mathrm{tr}(\beta g) > 0$. -/
theorem re_trace_mul_pos_of_posDef {r : ℕ} (hr : 1 ≤ r) {β g : Matrix (Fin r) (Fin r) ℂ}
    (hβ : β.PosDef) (hg : g.PosDef) : 0 < Complex.re (β * g).trace := by
  have : Nonempty (Fin r) := Fin.pos_iff_nonempty.mp hr
  rw [re_trace_mul_eq_sum_eigenvalues hg.isHermitian]
  refine Finset.sum_pos (fun i _ ↦ ?_) Finset.univ_nonempty
  have hne : (⇑(hg.isHermitian.eigenvectorBasis i) : Fin r → ℂ) ≠ 0 :=
    (WithLp.ofLp_eq_zero 2).ne.mpr (hg.isHermitian.eigenvectorBasis.orthonormal.ne_zero i)
  exact mul_pos (hg.eigenvalues_pos i) ((posDef_iff_hermQuad_pos.mp hβ).2 _ hne)
/-- Predicate that Hermitian $\beta$ has a vector $v \ne 0$ with $v^\dagger \beta v < 0$. -/
def HasNegHermitianDir {r : ℕ} (β : Matrix (Fin r) (Fin r) ℂ) : Prop :=
  β.IsHermitian ∧ ∃ v : Fin r → ℂ, v ≠ 0 ∧ hermQuad β v < 0
/-- Predicate that Hermitian $\beta$ has both positive and negative quadratic directions. -/
def IsStrictlyIndefinite {r : ℕ} (β : Matrix (Fin r) (Fin r) ℂ) : Prop :=
  β.IsHermitian ∧ (∃ vPos : Fin r → ℂ, vPos ≠ 0 ∧ 0 < hermQuad β vPos) ∧
    (∃ vNeg : Fin r → ℂ, vNeg ≠ 0 ∧ hermQuad β vNeg < 0)
/-- Every strictly indefinite Hermitian matrix possesses a negative quadratic direction. -/
theorem IsStrictlyIndefinite.hasNegHermitianDir {r : ℕ} {β : Matrix (Fin r) (Fin r) ℂ}
    (hβ : IsStrictlyIndefinite β) : HasNegHermitianDir β := ⟨hβ.1, hβ.2.2⟩
/-- For Hermitian $\beta$, `HasNegHermitianDir β` holds iff $\beta$ is not positive semidefinite. -/
theorem hasNegHermitianDir_iff_not_posSemidef {r : ℕ} {β : Matrix (Fin r) (Fin r) ℂ}
    (hβ : β.IsHermitian) : HasNegHermitianDir β ↔ ¬ β.PosSemidef := by
  rw [HasNegHermitianDir, posSemidef_iff_hermQuad_nonneg]
  refine ⟨fun ⟨_, v, _, hv⟩ ⟨_, hall⟩ ↦ by linarith [hall v], fun hnot ↦ ⟨hβ, ?_⟩⟩
  push Not at hnot
  obtain ⟨v, hv⟩ := hnot hβ
  refine ⟨v, fun hv0 ↦ ?_, hv⟩
  rw [hv0, hermQuad_zero_right] at hv
  exact lt_irrefl 0 hv
/-- Rank-one positive perturbation $g + R v v^\dagger$ along a vector $v \in \mathbb{C}^r$. -/
def rankOnePerturbation {r : ℕ} (g : Matrix (Fin r) (Fin r) ℂ) (v : Fin r → ℂ) (R : ℝ) :
    Matrix (Fin r) (Fin r) ℂ := g + (R : ℂ) • Matrix.vecMulVec v (star v)
/-- Whenever $g \in P_r$ and $0 \le R$, `rankOnePerturbation g v R` remains inside $P_r$. -/
theorem posDef_rankOnePerturbation {r : ℕ} {g : Matrix (Fin r) (Fin r) ℂ} (hg : g.PosDef)
    (v : Fin r → ℂ) {R : ℝ} (hR : 0 ≤ R) : (rankOnePerturbation g v R).PosDef := by
  have hpsd : ((R : ℂ) • Matrix.vecMulVec v (star v)).PosSemidef :=
    (Matrix.posSemidef_vecMulVec_self_star v).smul (Complex.real_le_real.mpr hR)
  rw [posDef_iff_hermQuad_pos]
  refine ⟨hg.isHermitian.add hpsd.isHermitian, fun w hw ↦ ?_⟩
  have hadd : hermQuad (rankOnePerturbation g v R) w =
      hermQuad g w + hermQuad ((R : ℂ) • Matrix.vecMulVec v (star v)) w := by
    simp only [rankOnePerturbation, hermQuad, Matrix.add_mulVec, dotProduct_add, Complex.add_re]
  linarith [(posDef_iff_hermQuad_pos.mp hg).2 w hw, (posSemidef_iff_hermQuad_nonneg.mp hpsd).2 w]
/-- Affine trace formula for `rankOnePerturbation g v R` paired against $\beta$. -/
theorem re_trace_mul_rankOnePerturbation {r : ℕ} (β g : Matrix (Fin r) (Fin r) ℂ)
    (v : Fin r → ℂ) (R : ℝ) : Complex.re (β * rankOnePerturbation g v R).trace =
      Complex.re (β * g).trace + R * hermQuad β v := by
  have hvv : (β * Matrix.vecMulVec v (star v)).trace = star v ⬝ᵥ (β *ᵥ v) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply, dotProduct,
      Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  unfold rankOnePerturbation
  rw [Matrix.mul_add, Matrix.trace_add, Matrix.mul_smul, Matrix.trace_smul, hvv, Complex.add_re,
    smul_eq_mul, Complex.re_ofReal_mul]
  rfl
/-- Exact self-duality of the closed Hermitian cone ($\overline{P_r} = P_r^*$). -/
theorem posSemidef_iff_re_trace_mul_nonneg_on_posDef {r : ℕ} {β : Matrix (Fin r) (Fin r) ℂ}
    (hβ : β.IsHermitian) :
    β.PosSemidef ↔ ∀ T : Matrix (Fin r) (Fin r) ℂ, T.PosDef → 0 ≤ Complex.re (β * T).trace := by
  refine ⟨fun hpsd _ hT ↦ re_trace_mul_nonneg_of_posSemidef hpsd hT, fun hdual ↦ ?_⟩
  by_contra hnot
  obtain ⟨_, v, _, hvneg⟩ := (hasNegHermitianDir_iff_not_posSemidef hβ).mpr hnot
  let B : ℝ := |Complex.re (β * 1).trace| + 1
  have hden : 0 < -hermQuad β v := by linarith
  have hmul : (B / (-hermQuad β v)) * hermQuad β v = -B := by
    have hne : hermQuad β v ≠ 0 := hvneg.ne
    field_simp [hne]
  have hge := hdual _ (posDef_rankOnePerturbation Matrix.PosDef.one v
    (div_nonneg (by positivity : 0 ≤ B) hden.le))
  rw [re_trace_mul_rankOnePerturbation, hmul] at hge
  linarith [le_abs_self (Complex.re (β * 1).trace)]
/-- Hermitian part $(1 / 2)(\beta + \beta^\dagger)$ of any $r \times r$ complex matrix. -/
noncomputable def symmetrizeHermitian {r : ℕ} (β : Matrix (Fin r) (Fin r) ℂ) :
    Matrix (Fin r) (Fin r) ℂ := (2⁻¹ : ℂ) • (β + βᴴ)
/-- `symmetrizeHermitian β` is unconditionally Hermitian for every matrix $\beta$. -/
theorem isHermitian_symmetrizeHermitian {r : ℕ} (β : Matrix (Fin r) (Fin r) ℂ) :
    (symmetrizeHermitian β).IsHermitian := by
  simp [symmetrizeHermitian, Matrix.IsHermitian, Matrix.conjTranspose_add, add_comm]
/-- On a Hermitian matrix $\beta$, `symmetrizeHermitian β` equals $\beta$. -/
@[scoped simp] theorem symmetrizeHermitian_of_isHermitian {r : ℕ} {β : Matrix (Fin r) (Fin r) ℂ}
    (hβ : β.IsHermitian) : symmetrizeHermitian β = β := by
  rw [symmetrizeHermitian, hβ.eq, ← two_smul ℂ β, smul_smul]
  norm_num
/-- Real eigenvalue tuple of the Hermitian part of $\beta$. -/
noncomputable def hermEigenvalues {r : ℕ} (β : Matrix (Fin r) (Fin r) ℂ) : Fin r → ℝ :=
  (isHermitian_symmetrizeHermitian β).eigenvalues
/-- Positive inertia index $p(\beta) = \#\{i \mid 0 < \lambda_i(\beta)\}$. -/
noncomputable def posInertia {r : ℕ} (β : Matrix (Fin r) (Fin r) ℂ) : ℕ :=
  (Finset.univ.filter fun i : Fin r ↦ 0 < hermEigenvalues β i).card
/-- Negative inertia index $q(\beta) = \#\{i \mid \lambda_i(\beta) < 0\}$. -/
noncomputable def negInertia {r : ℕ} (β : Matrix (Fin r) (Fin r) ℂ) : ℕ :=
  (Finset.univ.filter fun i : Fin r ↦ hermEigenvalues β i < 0).card
/-- Spectral absolute trace $\sum_i |\lambda_i(\beta)|\, \mathrm{hermQuad}\,g\,u_i(\beta)$. -/
noncomputable def spectralAbsTrace {r : ℕ} (g β : Matrix (Fin r) (Fin r) ℂ) : ℝ := ∑ i : Fin r,
    |hermEigenvalues β i| * hermQuad g ⇑((isHermitian_symmetrizeHermitian β).eigenvectorBasis i)
/-- Spectral agreement of `hermEigenvalues β` and eigenvalue product formula for `coneDet β`. -/
theorem hermEigenvalues_and_detReal_eq_prod {r : ℕ} {β : Matrix (Fin r) (Fin r) ℂ}
    (hβ : β.IsHermitian) :
    hermEigenvalues β = hβ.eigenvalues ∧ coneDet β = ∏ i : Fin r, hermEigenvalues β i := by
  have heq : hermEigenvalues β = hβ.eigenvalues := by
    unfold hermEigenvalues
    rw [Matrix.IsHermitian.eigenvalues_eq_eigenvalues_iff]
    exact congrArg Matrix.charpoly (symmetrizeHermitian_of_isHermitian hβ)
  refine ⟨heq, ?_⟩
  rw [heq, coneDet, hβ.det_eq_prod_eigenvalues, re_prod_ofReal Finset.univ]
/-- Sum of positive and negative inertia indices never exceeds the rank $r$. -/
theorem posInertia_add_negInertia_le {r : ℕ} (β : Matrix (Fin r) (Fin r) ℂ) :
    posInertia β + negInertia β ≤ r := by
  have hdisj : Disjoint (Finset.univ.filter fun i : Fin r ↦ 0 < hermEigenvalues β i)
      (Finset.univ.filter fun i : Fin r ↦ hermEigenvalues β i < 0) :=
    Finset.disjoint_filter.mpr fun _ _ hp hn ↦ by linarith
  exact (Finset.card_union_of_disjoint hdisj).symm.le.trans
    ((Finset.card_le_univ _).trans (by simp))
/-- For Hermitian $\beta$, $\beta$ is positive semidefinite iff `negInertia β = 0`. -/
theorem posSemidef_iff_negInertia_eq_zero {r : ℕ} {β : Matrix (Fin r) (Fin r) ℂ}
    (hβ : β.IsHermitian) : β.PosSemidef ↔ negInertia β = 0 := by
  rw [hβ.posSemidef_iff_eigenvalues_nonneg, ← (hermEigenvalues_and_detReal_eq_prod hβ).1,
    negInertia, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact ⟨fun hall i _ ↦ not_lt.mpr (hall i), fun hall i ↦ not_lt.mp (hall (Finset.mem_univ i))⟩
/-- For Hermitian $\beta$, `HasNegHermitianDir β` holds iff `1 ≤ negInertia β`. -/
theorem hasNegHermitianDir_iff_one_le_negInertia {r : ℕ} {β : Matrix (Fin r) (Fin r) ℂ}
    (hβ : β.IsHermitian) : HasNegHermitianDir β ↔ 1 ≤ negInertia β := by
  rw [hasNegHermitianDir_iff_not_posSemidef hβ, posSemidef_iff_negInertia_eq_zero hβ]
  omega
/-- A positive quadratic witness `0 < hermQuad β v` on Hermitian $\beta$ forces `1 ≤ posInertia`. -/
theorem one_le_posInertia_of_hermQuad_pos {r : ℕ} {β : Matrix (Fin r) (Fin r) ℂ}
    (hβ : β.IsHermitian) {v : Fin r → ℂ} (hv : 0 < hermQuad β v) : 1 ≤ posInertia β := by
  by_contra hlt
  have hall : ∀ i : Fin r, hβ.eigenvalues i ≤ 0 := fun i ↦ by
    by_contra hgt
    rw [← (hermEigenvalues_and_detReal_eq_prod hβ).1] at hgt
    have hc : 0 < posInertia β := Finset.card_pos.mpr ⟨i, by simp [not_le.mp hgt]⟩
    omega
  have h1 := re_trace_mul_rankOnePerturbation β 0 v 1
  simp only [rankOnePerturbation, Matrix.mul_zero, Matrix.trace_zero, Complex.zero_re, zero_add,
    one_mul, Complex.ofReal_one, one_smul] at h1
  rw [← h1, Matrix.trace_mul_comm, re_trace_mul_eq_sum_eigenvalues hβ] at hv
  have hpsd := posSemidef_iff_hermQuad_nonneg.mp (Matrix.posSemidef_vecMulVec_self_star v)
  have hle : ∑ i : Fin r,
      hβ.eigenvalues i * hermQuad (Matrix.vecMulVec v (star v)) (hβ.eigenvectorBasis i) ≤ 0 :=
    Finset.sum_nonpos fun i _ ↦ mul_nonpos_of_nonpos_of_nonneg (hall i) (hpsd.2 _)
  linarith
/-- Congruence invariance of `negInertia β = 0` under $h \in \mathrm{GL}_r(\mathbb{C})$. -/
theorem negInertia_congruence_eq_zero_iff {r : ℕ} {β h : Matrix (Fin r) (Fin r) ℂ}
    (hβ : β.IsHermitian) (hh : IsUnit h.det) : negInertia (hᴴ * β * h) = 0 ↔ negInertia β = 0 := by
  have hhUnit : IsUnit h := (Matrix.isUnit_iff_isUnit_det h).mpr hh
  rw [← posSemidef_iff_negInertia_eq_zero (Matrix.isHermitian_conjTranspose_mul_mul h hβ),
    ← posSemidef_iff_negInertia_eq_zero hβ, ← Matrix.star_eq_conjTranspose]
  exact hhUnit.posSemidef_star_left_conjugate_iff
/-- Trace agreement on $\overline{P_r}$ and nonnegativity on $P_r$ for `spectralAbsTrace`. -/
theorem spectralAbsTrace_eq_and_nonneg {r : ℕ} (g β : Matrix (Fin r) (Fin r) ℂ) :
    (β.PosSemidef → spectralAbsTrace g β = Complex.re (β * g).trace) ∧
      (g.PosDef → 0 ≤ spectralAbsTrace g β) := by
  refine ⟨fun hβ ↦ ?_, fun hg ↦ Finset.sum_nonneg fun i _ ↦
    mul_nonneg (abs_nonneg _) ((posSemidef_iff_hermQuad_nonneg.mp hg.posSemidef).2 _)⟩
  have heig : ∀ i : Fin r, 0 ≤ hermEigenvalues β i := fun i ↦
    (hermEigenvalues_and_detReal_eq_prod hβ.isHermitian).1.symm ▸ hβ.eigenvalues_nonneg i
  have hcomm : Complex.re (β * g).trace = Complex.re (g * symmetrizeHermitian β).trace := by
    rw [symmetrizeHermitian_of_isHermitian hβ.isHermitian, Matrix.trace_mul_comm β g]
  rw [hcomm, re_trace_mul_eq_sum_eigenvalues (isHermitian_symmetrizeHermitian β)]
  unfold spectralAbsTrace
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [abs_of_nonneg (heig i)]
  rfl

/-! ### 2. Siegel's Hermitian Gamma Factor and Cholesky-Siegel Cone Laplace Transform -/
/-- Number $\sum_{j = 0}^{r - 1} j = r(r - 1) / 2$ of strictly lower-triangular complex entries. -/
def offDiagComplexPairs (r : ℕ) : ℕ := ∑ j : Fin r, (j : ℕ)
/-- Guarded parity identity `offDiagComplexPairs r = r * (r - 1) / 2` and block addition law. -/
theorem offDiagComplexPairs_identities (r r₁ r₂ : ℕ) :
    2 * offDiagComplexPairs r = r * (r - 1) ∧ Even (r * (r - 1)) ∧
      offDiagComplexPairs r = r * (r - 1) / 2 ∧ offDiagComplexPairs (r₁ + r₂) =
        offDiagComplexPairs r₁ + offDiagComplexPairs r₂ + r₁ * r₂ := by
  have hmul : ∀ n : ℕ, 2 * offDiagComplexPairs n = n * (n - 1) := fun n ↦ by
    induction n with
    | zero => rfl
    | succ k ih =>
      rw [show offDiagComplexPairs (k + 1) = offDiagComplexPairs k + k by
        simp [offDiagComplexPairs, Fin.sum_univ_castSucc], Nat.mul_add]
      rcases k with _ | m
      · rfl
      · simp only [Nat.add_sub_cancel] at ih ⊢
        linarith
  have hexp : (r₁ + r₂) * (r₁ + r₂ - 1) = r₁ * (r₁ - 1) + r₂ * (r₂ - 1) + 2 * (r₁ * r₂) := by
    rcases r₁ with _ | a
    · simp
    · rcases r₂ with _ | b
      · simp
      · rw [show a + 1 + (b + 1) - 1 = a + b + 1 by omega, Nat.add_sub_cancel, Nat.add_sub_cancel]
        ring
  have hr := hmul r
  have h12 := hmul (r₁ + r₂)
  have h1 := hmul r₁
  have h2 := hmul r₂
  exact ⟨hr, ⟨offDiagComplexPairs r, by linarith⟩, by omega, by omega⟩
/-- Siegel's complex Hermitian Gamma factor $\Gamma_r(\alpha)$. -/
noncomputable def coneGamma (r : ℕ) (α : ℂ) : ℂ :=
  (Real.pi : ℂ) ^ offDiagComplexPairs r * ∏ j : Fin r, Complex.Gamma (α - (j : ℂ))
/-- Siegel's real Hermitian Gamma factor on $\mathbb{R}$. -/
noncomputable def siegelGammaReal (r : ℕ) (α : ℝ) : ℝ :=
  Real.pi ^ offDiagComplexPairs r * ∏ j : Fin r, Real.Gamma (α - (j : ℝ))
/-- Entire reciprocal Siegel Gamma factor $\Gamma_d(z)^{-1}$. -/
noncomputable def invConeGamma (d : ℕ) (z : ℂ) : ℂ :=
  ((Real.pi : ℂ) ^ offDiagComplexPairs d)⁻¹ * ∏ j : Fin d, (Complex.Gamma (z - (j : ℂ)))⁻¹
/-- Rank-zero evaluation `invConeGamma 0 z = 1`. -/
@[scoped simp] theorem invSiegelGamma_zero (z : ℂ) : invConeGamma 0 z = 1 := by
  simp [invConeGamma, offDiagComplexPairs]
/-- Real-to-complex compatibility and positivity for `siegelGammaReal` when $r - 1 < \alpha$. -/
theorem siegelGammaReal_coe_and_pos (r : ℕ) (α : ℝ) :
    (siegelGammaReal r α : ℂ) = coneGamma r (α : ℂ) ∧
      ((r : ℝ) - 1 < α → 0 < siegelGammaReal r α) := by
  refine ⟨?_, fun hα ↦ mul_pos (pow_pos Real.pi_pos _) (Finset.prod_pos fun j _ ↦ ?_)⟩
  · unfold siegelGammaReal coneGamma
    push_cast
    exact congrArg _ (Finset.prod_congr rfl fun j _ ↦ by rw [← Complex.Gamma_ofReal,
      Complex.ofReal_sub, Complex.ofReal_natCast])
  · have hjcast : ((j : ℕ) : ℝ) + 1 ≤ (r : ℝ) := by exact_mod_cast j.isLt
    exact Real.Gamma_pos_of_pos (by linarith)
/-- Non-polar regularity predicate for $\Gamma_r(\alpha)$ avoiding $\{-n : n \in \mathbb{N}\}$. -/
def IsSiegelGammaNonPolar (r : ℕ) (α : ℂ) : Prop := ∀ (j : Fin r) (n : ℕ), α - (j : ℂ) ≠ -(n : ℂ)
/-- Equivalence of `IsSiegelGammaNonPolar r α` with `coneGamma r α ≠ 0` and half-plane bound. -/
theorem isSiegelGammaNonPolar_iff_and_of_re_gt (r : ℕ) (α : ℂ) :
    (IsSiegelGammaNonPolar r α ↔ coneGamma r α ≠ 0) ∧
      ((r : ℝ) - 1 < α.re → IsSiegelGammaNonPolar r α) := by
  refine ⟨?_, fun hα j n heq ↦ ?_⟩
  · unfold IsSiegelGammaNonPolar coneGamma
    rw [mul_ne_zero_iff_left (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)),
      Finset.prod_ne_zero_iff]
    refine ⟨fun h j _ ↦ Complex.Gamma_ne_zero (h j), fun h j n heq ↦ ?_⟩
    have hgj : Complex.Gamma (α - (j : ℂ)) ≠ 0 := h j (Finset.mem_univ j)
    rw [heq, Complex.Gamma_neg_nat_eq_zero] at hgj
    exact hgj rfl
  · have hre : (α - (j : ℂ)).re = (-(n : ℂ)).re := congrArg Complex.re heq
    simp only [Complex.sub_re, Complex.natCast_re, Complex.neg_re] at hre
    have hjcast : ((j : ℕ) : ℝ) + 1 ≤ (r : ℝ) := by exact_mod_cast j.isLt
    linarith [Nat.cast_nonneg (α := ℝ) n]
/-- Integer-weight non-polarity `r ≤ k` and factorial formula for `coneGamma r k`. -/
theorem siegelGamma_natCast_nonPolar_and_eq (r k : ℕ) : (IsSiegelGammaNonPolar r (k : ℂ) ↔ r ≤ k) ∧
      (r ≤ k → coneGamma r (k : ℂ) = (Real.pi : ℂ) ^ offDiagComplexPairs r *
          ∏ j : Fin r, ((k - 1 - (j : ℕ)).factorial : ℂ)) := by
  refine ⟨⟨fun hnp ↦ by
    by_contra hlt
    exact hnp ⟨k, Nat.lt_of_not_ge hlt⟩ 0 (by simp), fun hrk ↦ ?_⟩, fun hrk ↦ ?_⟩
  · refine (isSiegelGammaNonPolar_iff_and_of_re_gt r (k : ℂ)).2 ?_
    have hcast : (r : ℝ) ≤ (k : ℝ) := by exact_mod_cast hrk
    simp only [Complex.natCast_re]
    linarith
  · refine congrArg _ (Finset.prod_congr rfl fun j _ ↦ ?_)
    have hj : (j : ℕ) + 1 ≤ k := Nat.le_trans j.isLt hrk
    have hc : (((k - 1 - (j : ℕ) + 1 + (j : ℕ)) : ℕ) : ℂ) = (k : ℂ) :=
      congrArg Nat.cast (show k - 1 - (j : ℕ) + 1 + (j : ℕ) = k by omega)
    push_cast at hc
    rw [show (k : ℂ) - (j : ℂ) = ((k - 1 - (j : ℕ) : ℕ) : ℂ) + 1 by linear_combination -hc,
      Complex.Gamma_nat_eq_factorial]
/-- Algebraic inverse identity and entirety of `invConeGamma d` on $\mathbb{C}$. -/
theorem invSiegelGamma_eq_inv_and_differentiable (d : ℕ) :
    (∀ z : ℂ, invConeGamma d z = (coneGamma d z)⁻¹) ∧ Differentiable ℂ (invConeGamma d) := by
  refine ⟨fun z ↦ by rw [invConeGamma, coneGamma, mul_inv, Finset.prod_inv_distrib], ?_⟩
  have hfin : ∀ s : Finset (Fin d),
      Differentiable ℂ (fun w : ℂ ↦ ∏ j ∈ s, (Complex.Gamma (w - (j : ℂ)))⁻¹) := fun s ↦ by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons j t _ ih =>
      simp only [Finset.prod_cons]
      exact Differentiable.mul (fun w ↦
        (Complex.differentiable_one_div_Gamma.differentiableAt).comp w
          (differentiableAt_id.sub_const (j : ℂ))) ih
  exact (hfin Finset.univ).const_mul _
/-- For $1 \le q$, `invConeGamma q 0 = 0` and $(\Gamma_q(\gamma))^{-1} \to 0$ at $0$. -/
theorem invSiegelGamma_zero_and_tendsto_punctured {q : ℕ} (hq : 1 ≤ q) : invConeGamma q 0 = 0 ∧
      Tendsto (fun γ : ℂ ↦ (coneGamma q γ)⁻¹) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
  have hval : invConeGamma q 0 = 0 :=
    mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ (⟨0, hq⟩ : Fin q)) (by simp))
  have htend : Tendsto (invConeGamma q) (𝓝[≠] (0 : ℂ)) (𝓝 (invConeGamma q 0)) :=
    ((invSiegelGamma_eq_inv_and_differentiable q).2 0).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  rw [hval] at htend
  exact ⟨hval, htend.congr fun γ ↦ (invSiegelGamma_eq_inv_and_differentiable q).1 γ⟩
/-- Block-rank Gindikin-Siegel factorization of `coneGamma (r₁ + r₂) α`. -/
theorem siegelGamma_add (r₁ r₂ : ℕ) (α : ℂ) : coneGamma (r₁ + r₂) α =
      (Real.pi : ℂ) ^ (r₁ * r₂) * coneGamma r₁ α * coneGamma r₂ (α - (r₁ : ℂ)) := by
  unfold coneGamma
  rw [(offDiagComplexPairs_identities 0 r₁ r₂).2.2.2, pow_add, pow_add]
  have hprod : (∏ j : Fin (r₁ + r₂), Complex.Gamma (α - (j : ℂ))) =
      (∏ j : Fin r₁, Complex.Gamma (α - (j : ℂ))) *
        (∏ k : Fin r₂, Complex.Gamma (α - (r₁ : ℂ) - (k : ℂ))) := by
    rw [← Equiv.prod_comp finSumFinEquiv, Fintype.prod_sum_type]
    exact congrArg₂ (· * ·)
      (Finset.prod_congr rfl fun _ _ ↦ by simp)
      (Finset.prod_congr rfl fun _ _ ↦ by simp [sub_sub])
  rw [hprod]
  ring
/-- $k$-th Cholesky diagonal Euler integral on $(0, \infty)$. -/
noncomputable def choleskyDiagIntegral (α : ℂ) (k : ℕ) : ℂ := ∫ u : ℝ in Ioi (0 : ℝ),
    (u : ℂ) ^ (α - (k : ℂ) - 1) * Complex.exp (-((2 * Real.pi * u : ℝ) : ℂ))
/-- Off-diagonal complex Gaussian Cholesky integral on $\mathbb{R}^2$. -/
noncomputable def choleskyOffDiagIntegral : ℂ :=
  (∫ x : ℝ, Complex.exp (-((2 * Real.pi * x ^ 2 : ℝ) : ℂ))) *
    (∫ y : ℝ, Complex.exp (-((2 * Real.pi * y ^ 2 : ℝ) : ℂ)))
/-- Cholesky-Siegel Laplace transform over $P_r$ evaluated at $Z \in P_r$. -/
noncomputable def coneLaplaceTransform {r : ℕ} (Z : Matrix (Fin r) (Fin r) ℂ) (α : ℂ) : ℂ :=
  (coneDet Z : ℂ) ^ (-α) * (∏ j : Fin r, choleskyDiagIntegral α (j : ℕ)) *
    choleskyOffDiagIntegral ^ offDiagComplexPairs r
/-- Closed Gaussian evaluation `choleskyOffDiagIntegral = 1 / 2`. -/
theorem choleskyOffDiagIntegral_eq_half : choleskyOffDiagIntegral = (1 / 2 : ℂ) := by
  have hcoe : ∀ t : ℝ, (t : ℂ) = @RCLike.ofReal ℂ _ t := fun _ ↦ rfl
  have h1d : (∫ x : ℝ, Complex.exp (-((2 * Real.pi * x ^ 2 : ℝ) : ℂ))) =
      ((Real.sqrt (Real.pi / (2 * Real.pi)) : ℝ) : ℂ) := by
    have hc : (fun x : ℝ ↦ Complex.exp (-((2 * Real.pi * x ^ 2 : ℝ) : ℂ))) =
        (fun x : ℝ ↦ @RCLike.ofReal ℂ _ (Real.exp (-(2 * Real.pi) * x ^ 2))) := by
      ext x
      rw [← hcoe, Complex.ofReal_exp]
      exact congrArg _ (by
        push_cast
        ring)
    rw [hc, integral_ofReal, ← hcoe, integral_gaussian (2 * Real.pi)]
  rw [choleskyOffDiagIntegral, h1d, ← Complex.ofReal_mul]
  have hdiv : Real.pi / (2 * Real.pi) = (1 / 2 : ℝ) := by
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hpi]
  rw [hdiv, Real.mul_self_sqrt (by norm_num)]
  norm_num
/-- Evaluation of the $k$-th Cholesky diagonal Euler integral for $\mathrm{Re}(\alpha) > k$. -/
theorem choleskyDiagIntegral_eq {α : ℂ} {k : ℕ} (hα : (k : ℝ) < α.re) : choleskyDiagIntegral α k =
      (2 * (Real.pi : ℂ)) ^ (-(α - (k : ℂ))) * Complex.Gamma (α - (k : ℂ)) := by
  have hre : 0 < (α - (k : ℂ)).re := by
    simp only [Complex.sub_re, Complex.natCast_re]
    linarith
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hcongr : choleskyDiagIntegral α k = ∫ u : ℝ in Ioi (0 : ℝ),
      (u : ℂ) ^ (α - (k : ℂ) - 1) * Complex.exp (-(((2 * Real.pi : ℝ) : ℂ) * (u : ℂ))) :=
    setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ congrArg _ (congrArg _ (by
      push_cast
      ring))
  rw [hcongr, Complex.integral_cpow_mul_exp_neg_mul_Ioi hre h2pi]
  congr 1
  have harg : ((2 * Real.pi : ℝ) : ℂ).arg ≠ Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg h2pi.le]
    exact Real.pi_ne_zero.symm
  rw [one_div, Complex.inv_cpow_eq_ite]
  simp only [harg, ↓reduceIte, ← Complex.cpow_neg]
  push_cast
  rfl
/-- Siegel Laplace transform identity on $P_r$ for $\mathrm{Re}(\alpha) > r - 1$. -/
theorem coneLaplaceTransform_eq_siegelGamma {r : ℕ} {Z : Matrix (Fin r) (Fin r) ℂ}
    (hZ : Z.PosDef) {α : ℂ} (hα : (r : ℝ) - 1 < α.re) : coneLaplaceTransform Z α =
      (2 * (Real.pi : ℂ)) ^ (-((r : ℂ) * α)) * coneGamma r α * Z.det ^ (-α) := by
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have h2pi_coe : (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) := by simp
  have hprod : (∏ j : Fin r, choleskyDiagIntegral α (j : ℕ)) =
      (∏ j : Fin r, (2 * (Real.pi : ℂ)) ^ (-(α - (j : ℂ)))) *
        (∏ j : Fin r, Complex.Gamma (α - (j : ℂ))) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ choleskyDiagIntegral_eq ?_
    have hjcast : ((j : ℕ) : ℝ) + 1 ≤ (r : ℝ) := by exact_mod_cast j.isLt
    linarith
  have hpow_prod : (∏ j : Fin r, (2 * (Real.pi : ℂ)) ^ (-(α - (j : ℂ)))) =
      (2 * (Real.pi : ℂ)) ^ (-((r : ℂ) * α)) * (2 * (Real.pi : ℂ)) ^ offDiagComplexPairs r := by
    have hsplit : ∀ j : Fin r, (2 * (Real.pi : ℂ)) ^ (-(α - (j : ℂ))) =
        (2 * (Real.pi : ℂ)) ^ (-α) * (2 * (Real.pi : ℂ)) ^ (j : ℕ) := fun j ↦ by
      rw [show -(α - (j : ℂ)) = -α + ((j : ℕ) : ℂ) by ring, h2pi_coe,
        Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr h2pi_pos.ne'), Complex.cpow_natCast]
    simp_rw [hsplit, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Finset.prod_pow_eq_pow_sum]
    rw [h2pi_coe, ← Complex.cpow_nat_mul, show (r : ℂ) * -α = -((r : ℂ) * α) by ring]
    rfl
  have hhalf : (2 * (Real.pi : ℂ)) ^ offDiagComplexPairs r * (1 / 2 : ℂ) ^ offDiagComplexPairs r =
      (Real.pi : ℂ) ^ offDiagComplexPairs r :=
    (mul_pow _ _ _).symm.trans (congrArg (· ^ offDiagComplexPairs r) (by ring))
  unfold coneLaplaceTransform coneGamma
  rw [ofReal_detReal_of_isHermitian hZ.isHermitian, hprod, hpow_prod,
    choleskyOffDiagIntegral_eq_half]
  linear_combination (2 * (Real.pi : ℂ)) ^ (-((r : ℂ) * α)) *
    (∏ j : Fin r, Complex.Gamma (α - (j : ℂ))) * Z.det ^ (-α) * hhalf
/-- Paley-Wiener and Koecher support theorem on $P_r$: bounded modes vanish off $\overline{P_r}$. -/
theorem holomorphicMode_eq_zero_of_hasNegHermitianDir {r : ℕ}
    {β g₀ : Matrix (Fin r) (Fin r) ℂ} (hβ : HasNegHermitianDir β) (hg₀ : g₀.PosDef)
    {W : Matrix (Fin r) (Fin r) ℂ → ℂ}
    (hshift : ∀ g T : Matrix (Fin r) (Fin r) ℂ, g.PosDef → T.PosDef →
      W (g + T) = Complex.exp (-2 * (Real.pi : ℂ) * (β * T).trace) * W g)
    (hbound : ∃ M : ℝ, ∀ T : Matrix (Fin r) (Fin r) ℂ, T.PosDef → ‖W (g₀ + T)‖ ≤ M) :
    ∀ g : Matrix (Fin r) (Fin r) ℂ, g.PosDef → W g = 0 := by
  obtain ⟨_, v, _, hvneg⟩ := hβ
  obtain ⟨M, hM⟩ := hbound
  have hw₀ : W g₀ = 0 := by
    by_contra hne
    have hnorm_pos : 0 < ‖W g₀‖ := norm_pos_iff.mpr hne
    have hcpos : 0 < -2 * Real.pi * hermQuad β v := by nlinarith [Real.pi_pos]
    let c₀ : ℝ := -2 * Real.pi * Complex.re (β * 1).trace
    let K : ℝ := max M 0 / ‖W g₀‖ + 1
    let R₀ : ℝ := (Real.log K - c₀) / (-2 * Real.pi * hermQuad β v)
    let R : ℝ := max 0 R₀
    have hTPos := posDef_rankOnePerturbation Matrix.PosDef.one v (le_max_left 0 R₀)
    have hle : ‖W (g₀ + rankOnePerturbation 1 v R)‖ ≤ M := hM _ hTPos
    rw [hshift g₀ (rankOnePerturbation 1 v R) hg₀ hTPos, norm_mul, Complex.norm_exp] at hle
    have hreexp : (-2 * (Real.pi : ℂ) * (β * rankOnePerturbation 1 v R).trace).re =
        c₀ + R * (-2 * Real.pi * hermQuad β v) := by
      rw [show -2 * (Real.pi : ℂ) * (β * rankOnePerturbation 1 v R).trace =
        ((-2 * Real.pi : ℝ) : ℂ) * (β * rankOnePerturbation 1 v R).trace by simp [mul_assoc],
        Complex.re_ofReal_mul, re_trace_mul_rankOnePerturbation]
      unfold c₀
      ring
    rw [hreexp] at hle
    have hexp_ge : K ≤ Real.exp (c₀ + R * (-2 * Real.pi * hermQuad β v)) := by
      rw [← Real.exp_log (by positivity : 0 < K)]
      apply Real.exp_le_exp.mpr
      have hmul_le := mul_le_mul_of_nonneg_right (le_max_right 0 R₀) hcpos.le
      unfold R₀ at hmul_le
      rw [div_mul_cancel₀ _ hcpos.ne'] at hmul_le
      linarith
    have hKM : M < K * ‖W g₀‖ := by
      unfold K
      rw [add_mul, div_mul_cancel₀ _ hnorm_pos.ne', one_mul]
      linarith [le_max_left M 0]
    linarith [mul_le_mul_of_nonneg_right hexp_ge hnorm_pos.le]
  intro g hg
  have hsym1 := hshift g₀ g hg₀ hg
  have hsym2 := hshift g g₀ hg hg₀
  rw [add_comm, hw₀, mul_zero] at hsym1
  exact (mul_eq_zero.mp (hsym1 ▸ hsym2).symm).resolve_left (Complex.exp_ne_zero _)

/-! ### 3. Holomorphic Boundary Weight Parametrization and Shimura Specialization Dichotomy -/
/-- Recursive floor-half function $n \mapsto \lfloor n / 2 \rfloor$ on $\mathbb{N}$. -/
def halfFloor : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | n + 2 => halfFloor n + 1
/-- Base evaluation `halfFloor 0 = 0`. -/
@[scoped simp] theorem halfFloor_zero : halfFloor 0 = 0 := rfl
/-- Step recursion `halfFloor (n + 2) = halfFloor n + 1`. -/
@[scoped simp] theorem halfFloor_add_two (n : ℕ) : halfFloor (n + 2) = halfFloor n + 1 := rfl
/-- Exact parity characterization: for `Even n`, `2 * halfFloor n = n` and `halfFloor n = n / 2`. -/
theorem halfFloor_of_even {n : ℕ} (hn : Even n) : 2 * halfFloor n = n ∧ halfFloor n = n / 2 := by
  have h2 : ∀ k : ℕ, halfFloor (2 * k) = k := fun k ↦ by
    induction k with
    | zero => rfl
    | succ m ih => rw [show 2 * (m + 1) = 2 * m + 2 by ring, halfFloor_add_two, ih]
  obtain ⟨k, rfl⟩ := hn
  rw [show k + k = 2 * k by ring, h2 k]
  exact ⟨by omega, by omega⟩
/-- Arithmetic rank, ambient Hermitian dimension, and scalar automorphy weight $(r, m, \kappa)$. -/
structure BoundaryWeightInvariants where
  /-- Tube rank $r \ge 2$ of $\mathrm{Herm}_r(\mathbb{C})$. -/
  tubeRank : ℕ
  /-- Ambient Hermitian dimension $m > r$ of the unitary dual pair. -/
  ambientDim : ℕ
  /-- Scalar automorphy weight parameter $\kappa \in \mathbb{N}$. -/
  scalarWeight : ℕ
/-- Recursive Siegel-Weil critical point `halfFloor (m - r)` on $\mathbb{N}$. -/
def BoundaryWeightInvariants.weilPointNat (C : BoundaryWeightInvariants) : ℕ :=
  halfFloor (C.ambientDim - C.tubeRank)
/-- Recursive half-weight `halfFloor κ` on $\mathbb{N}$. -/
def BoundaryWeightInvariants.halfWeightNat (C : BoundaryWeightInvariants) : ℕ :=
  halfFloor C.scalarWeight
/-- Recursive boundary weight offset `halfFloor (κ - (m - r))` on $\mathbb{N}$. -/
def BoundaryWeightInvariants.weightOffsetNat (C : BoundaryWeightInvariants) : ℕ :=
  halfFloor (C.scalarWeight - (C.ambientDim - C.tubeRank))
/-- Complex Siegel-Weil evaluation point $s_0 = ((m : \mathbb{C}) - (r : \mathbb{C})) / 2$. -/
noncomputable def BoundaryWeightInvariants.weilPointComplex (C : BoundaryWeightInvariants) : ℂ :=
  ((C.ambientDim : ℂ) - (C.tubeRank : ℂ)) / 2
/-- Shimura holomorphic weight parameter $\alpha(s) = s + \kappa / 2$. -/
noncomputable def BoundaryWeightInvariants.alphaParam (C : BoundaryWeightInvariants) (s : ℂ) : ℂ :=
  s + (C.scalarWeight : ℂ) / 2
/-- Shimura antiholomorphic weight parameter $\gamma(s) = s - \kappa / 2$. -/
noncomputable def BoundaryWeightInvariants.gammaParam (C : BoundaryWeightInvariants) (s : ℂ) : ℂ :=
  s - (C.scalarWeight : ℂ) / 2
/-- Admissibility predicate $2 \le r < m$ ($r \le m$), $r \le \kappa$, and even parity guards. -/
def IsHolomorphicBoundaryConfig (C : BoundaryWeightInvariants) : Prop :=
  (2 ≤ C.tubeRank ∧ C.tubeRank < C.ambientDim ∧ C.tubeRank ≤ C.ambientDim) ∧
    (C.tubeRank ≤ C.scalarWeight ∧ Even (C.ambientDim - C.tubeRank) ∧
      Even C.scalarWeight ∧ Even (C.scalarWeight - (C.ambientDim - C.tubeRank)))
/-- Matched unitary Siegel-Weil boundary configuration where $\kappa = m - r$. -/
def IsSiegelWeilMatchedConfig (C : BoundaryWeightInvariants) : Prop :=
  IsHolomorphicBoundaryConfig C ∧ C.scalarWeight = C.ambientDim - C.tubeRank
/-- Exact evaluation of $(\alpha, \gamma)$ at the parity-guarded half-weight $s = \kappa / 2$. -/
theorem boundary_params_at_halfWeight (C : BoundaryWeightInvariants) (hκ : Even C.scalarWeight) :
    C.halfWeightNat = C.scalarWeight / 2 ∧ (C.halfWeightNat : ℂ) = (C.scalarWeight : ℂ) / 2 ∧
      C.alphaParam (C.halfWeightNat : ℂ) = (C.scalarWeight : ℂ) ∧
      C.gammaParam (C.halfWeightNat : ℂ) = 0 := by
  have hev := halfFloor_of_even hκ
  have hcoe : (C.halfWeightNat : ℂ) = (C.scalarWeight : ℂ) / 2 := by
    have hmul : ((2 * C.halfWeightNat : ℕ) : ℂ) = (C.scalarWeight : ℂ) := congrArg Nat.cast hev.1
    push_cast at hmul
    linear_combination (1 / 2 : ℂ) * hmul
  refine ⟨hev.2, hcoe, by
    rw [BoundaryWeightInvariants.alphaParam, hcoe]
    ring, by
    rw [BoundaryWeightInvariants.gammaParam, hcoe]
    ring⟩
/-- Guarded natural-division identities for `weilPointNat` and `weightOffsetNat`. -/
theorem weilPointNat_and_weightOffsetNat_eq_div_two {C : BoundaryWeightInvariants}
    (hC : IsHolomorphicBoundaryConfig C) (hle : C.ambientDim - C.tubeRank ≤ C.scalarWeight) :
    2 * C.weilPointNat + C.tubeRank = C.ambientDim ∧
      C.weilPointNat = (C.ambientDim - C.tubeRank) / 2 ∧
      2 * (C.weilPointNat + C.weightOffsetNat) = C.scalarWeight ∧
      C.weightOffsetNat = (C.scalarWeight - (C.ambientDim - C.tubeRank)) / 2 := by
  have hrm := hC.1.2.2
  have hw := halfFloor_of_even hC.2.2.1
  have ho := halfFloor_of_even hC.2.2.2.2
  unfold BoundaryWeightInvariants.weilPointNat BoundaryWeightInvariants.weightOffsetNat
  exact ⟨by omega, hw.2, by omega, ho.2⟩
/-- Evaluation of `weilPointComplex`, `alphaParam`, `gammaParam`, and `weightOffsetNat` at $s_0$. -/
theorem siegelWeil_matched_params {C : BoundaryWeightInvariants}
    (hC : IsSiegelWeilMatchedConfig C) : C.weilPointComplex = (C.weilPointNat : ℂ) ∧
      C.alphaParam C.weilPointComplex = (C.scalarWeight : ℂ) ∧
      C.gammaParam C.weilPointComplex = 0 ∧ C.weightOffsetNat = 0 := by
  have hw := halfFloor_of_even hC.1.2.2.1
  have hmul : ((2 * halfFloor (C.ambientDim - C.tubeRank) : ℕ) : ℂ) =
      ((C.ambientDim - C.tubeRank : ℕ) : ℂ) := congrArg Nat.cast hw.1
  push_cast at hmul
  have hwcomplex : C.weilPointComplex = (C.weilPointNat : ℂ) := by
    rw [BoundaryWeightInvariants.weilPointComplex, BoundaryWeightInvariants.weilPointNat,
      ← Nat.cast_sub hC.1.1.2.2, ← hmul]
    ring
  have hκeq : (C.scalarWeight : ℂ) = 2 * (C.weilPointNat : ℂ) := by
    rw [BoundaryWeightInvariants.weilPointNat, hC.2, ← hmul]
  refine ⟨hwcomplex, by
    rw [BoundaryWeightInvariants.alphaParam, hwcomplex, hκeq]
    ring, by
    rw [BoundaryWeightInvariants.gammaParam, hwcomplex, hκeq]
    ring, by rw [BoundaryWeightInvariants.weightOffsetNat, hC.2, Nat.sub_self, halfFloor_zero]⟩
/-- Archimedean Gaussian Siegel-Weil theta kernel $\exp(-2\pi\,\mathrm{tr}(\beta g))$. -/
noncomputable def gaussianThetaKernel {r : ℕ} (g β : Matrix (Fin r) (Fin r) ℂ) : ℂ :=
  Complex.exp (-2 * (Real.pi : ℂ) * (β * g).trace)
/-- Normalized archimedean Siegel-Weil Fourier-Whittaker coefficient at $\beta > 0$. -/
noncomputable def archimedeanSiegelWeilWhittaker {r : ℕ}
    (g β : Matrix (Fin r) (Fin r) ℂ) (α : ℂ) : ℂ :=
  (2 * (Real.pi : ℂ)) ^ ((r : ℂ) * α) * (coneGamma r α)⁻¹ *
    β.det ^ (α - (r : ℂ)) * gaussianThetaKernel g β
/-- Shimura's holomorphic boundary Fourier-Whittaker function at $\gamma = 0$. -/
noncomputable def xiHolomorphic {r : ℕ} (g β : Matrix (Fin r) (Fin r) ℂ) (α : ℂ) : ℂ :=
  (2 * (Real.pi : ℂ)) ^ ((r : ℂ) * α) * invConeGamma r α * invConeGamma (negInertia β) 0 *
    (coneDet β : ℂ) ^ (α - (r : ℂ)) * gaussianThetaKernel g β
/-- Classical Tricomi-Shimura 1D confluent hypergeometric integral on $(0, \infty)$. -/
noncomputable def tricomiKernel (b : ℝ) (α γ : ℂ) : ℂ :=
  (Complex.Gamma α)⁻¹ * ∫ u : ℝ in Ioi (0 : ℝ),
    (u : ℂ) ^ (α - 1) * ((1 : ℂ) + (u : ℂ)) ^ (γ - 1) * Complex.exp (-((b * u : ℝ) : ℂ))
/-- Spectral-confluent Whittaker continuation extending `xiHolomorphic` away from $\gamma = 0$. -/
noncomputable def xiConfluentFace {r : ℕ} (g β : Matrix (Fin r) (Fin r) ℂ) (α γ : ℂ) : ℂ :=
  (2 * (Real.pi : ℂ)) ^ ((r : ℂ) * (α + γ)) * invConeGamma r α *
    invConeGamma (negInertia β) γ * Complex.ofReal (|coneDet β|) ^ (α + γ - (r : ℂ)) *
    (tricomiKernel (1 + 4 * Real.pi * spectralAbsTrace g β) α γ) ^ negInertia β *
    Complex.exp (-2 * (Real.pi : ℂ) * (spectralAbsTrace g β : ℂ))
private lemma two_pi_cpow_ne_zero (w : ℂ) : (2 * (Real.pi : ℂ)) ^ w ≠ 0 := by
  have hpos : (0 : ℝ) < 2 * Real.pi := by positivity
  rw [show (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by simp]
  exact Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr hpos.ne'))
/-- **Strict Indefinite Vanishing (Shimura 1982 Thm. 4.2)** off $\overline{P_r}$. -/
theorem xiHolomorphic_eq_zero_of_hasNegHermitianDir {r : ℕ}
    (g : Matrix (Fin r) (Fin r) ℂ) {β : Matrix (Fin r) (Fin r) ℂ}
    (hβ : HasNegHermitianDir β) (α : ℂ) : xiHolomorphic g β α = 0 := by
  unfold xiHolomorphic
  rw [(invSiegelGamma_zero_and_tendsto_punctured
    ((hasNegHermitianDir_iff_one_le_negInertia hβ.1).mp hβ)).1]
  ring
/-- **Strict Indefinite Vanishing** on strictly indefinite Hermitian matrices. -/
theorem xiHolomorphic_eq_zero_of_isStrictlyIndefinite {r : ℕ}
    (g : Matrix (Fin r) (Fin r) ℂ) {β : Matrix (Fin r) (Fin r) ℂ}
    (hβ : IsStrictlyIndefinite β) (α : ℂ) : xiHolomorphic g β α = 0 :=
  xiHolomorphic_eq_zero_of_hasNegHermitianDir g hβ.hasNegHermitianDir α
/-- **Exact Positive-Definite Exponential Formula (Shimura 1982, 1997)**. -/
theorem xiHolomorphic_posDef_eq_archimedeanSiegelWeil {r : ℕ}
    {g β : Matrix (Fin r) (Fin r) ℂ} (hg : g.PosDef) (hβ : β.PosDef)
    {α : ℂ} (hα : IsSiegelGammaNonPolar r α) : 0 < coneDet g ∧ 0 < coneDet β ∧
      xiHolomorphic g β α = archimedeanSiegelWeilWhittaker g β α ∧ xiHolomorphic g β α ≠ 0 := by
  have hβdet := (detReal_pos_and_isUnit_of_posDef hβ).1
  have hdetβ := ofReal_detReal_of_isHermitian hβ.isHermitian
  have heq : xiHolomorphic g β α = archimedeanSiegelWeilWhittaker g β α := by
    unfold xiHolomorphic archimedeanSiegelWeilWhittaker
    rw [(posSemidef_iff_negInertia_eq_zero hβ.isHermitian).mp hβ.posSemidef, invSiegelGamma_zero,
      (invSiegelGamma_eq_inv_and_differentiable r).1, hdetβ, mul_one]
  have hβpow_ne : β.det ^ (α - (r : ℂ)) ≠ 0 :=
    hdetβ ▸ Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr hβdet.ne'))
  exact ⟨(detReal_pos_and_isUnit_of_posDef hg).1, hβdet, heq, heq ▸ mul_ne_zero
    (mul_ne_zero (mul_ne_zero (two_pi_cpow_ne_zero _)
      (inv_ne_zero ((isSiegelGammaNonPolar_iff_and_of_re_gt r α).1.mp hα))) hβpow_ne)
    (Complex.exp_ne_zero _)⟩
/-- Complete Siegel-Weil boundary specialization dichotomy at $s_0 = (m - r) / 2 = \kappa / 2$. -/
theorem siegelWeil_boundary_dichotomy {C : BoundaryWeightInvariants}
    (hC : IsSiegelWeilMatchedConfig C) {g β : Matrix (Fin C.tubeRank) (Fin C.tubeRank) ℂ}
    (hg : g.PosDef) :
    (HasNegHermitianDir β → xiHolomorphic g β (C.alphaParam C.weilPointComplex) = 0) ∧ (β.PosDef →
        xiHolomorphic g β (C.alphaParam C.weilPointComplex) =
          archimedeanSiegelWeilWhittaker g β (C.scalarWeight : ℂ) ∧
        xiHolomorphic g β (C.alphaParam C.weilPointComplex) ≠ 0) := by
  have hnp : IsSiegelGammaNonPolar C.tubeRank (C.scalarWeight : ℂ) :=
    (siegelGamma_natCast_nonPolar_and_eq C.tubeRank C.scalarWeight).1.mpr hC.1.2.1
  refine ⟨fun hneg ↦ xiHolomorphic_eq_zero_of_hasNegHermitianDir g hneg _, fun hpos ↦ ?_⟩
  rw [(siegelWeil_matched_params hC).2.1]
  have hmain := xiHolomorphic_posDef_eq_archimedeanSiegelWeil hg hpos hnp
  exact ⟨hmain.2.2.1, hmain.2.2.2⟩
/-- At $\gamma = 0$, `xiConfluentFace` specializes to `xiHolomorphic` on Hermitian pairs. -/
theorem xiConfluentFace_zero_gamma_eq_xiHolomorphic {r : ℕ}
    {g β : Matrix (Fin r) (Fin r) ℂ} (hg : g.IsHermitian) (hβ : β.IsHermitian) (α : ℂ) :
    xiConfluentFace g β α 0 = xiHolomorphic g β α := by
  by_cases hpsd : β.PosSemidef
  · have hq0 := (posSemidef_iff_negInertia_eq_zero hβ).mp hpsd
    have htr_eq : (spectralAbsTrace g β : ℂ) = (β * g).trace :=
      Complex.ext ((spectralAbsTrace_eq_and_nonneg g β).1 hpsd)
        (by simp [im_trace_mul_of_isHermitian hβ hg])
    unfold xiConfluentFace xiHolomorphic gaussianThetaKernel
    rw [hq0, add_zero, abs_of_nonneg (detReal_nonneg_of_posSemidef hpsd), pow_zero, mul_one, htr_eq]
  · have hneg := (hasNegHermitianDir_iff_not_posSemidef hβ).mpr hpsd
    have hq := (hasNegHermitianDir_iff_one_le_negInertia hβ).mp hneg
    rw [xiHolomorphic_eq_zero_of_hasNegHermitianDir g hneg α]
    unfold xiConfluentFace
    rw [(invSiegelGamma_zero_and_tendsto_punctured hq).1]
    ring

/-! ### 4. Congruence Covariance, Block-Diagonal Factorization, and Rapid Radial Decay -/
/-- Contragredient trace invariance under $h \in \mathrm{GL}_r(\mathbb{C})$. -/
theorem trace_congruence_contragredient {r : ℕ} (g β h : Matrix (Fin r) (Fin r) ℂ)
    (hh : IsUnit h.det) : ((hᴴ * β * h) * (h⁻¹ * g * (hᴴ)⁻¹)).trace = (β * g).trace := by
  have hhH : IsUnit hᴴ.det := by
    rw [Matrix.det_conjTranspose]
    exact hh.star
  calc
    ((hᴴ * β * h) * (h⁻¹ * g * (hᴴ)⁻¹)).trace
        = (((hᴴ * β * (h * h⁻¹) * g)) * (hᴴ)⁻¹).trace := by simp only [Matrix.mul_assoc]
    _ = ((hᴴ)⁻¹ * (hᴴ * β * (h * h⁻¹) * g)).trace := Matrix.trace_mul_comm _ (hᴴ)⁻¹
    _ = (((hᴴ)⁻¹ * hᴴ) * β * (h * h⁻¹) * g).trace := by simp only [Matrix.mul_assoc]
    _ = (β * g).trace := by
          rw [Matrix.mul_nonsing_inv h hh, Matrix.nonsing_inv_mul hᴴ hhH, Matrix.one_mul,
            Matrix.mul_one]
/-- Exact $\mathrm{GL}_r(\mathbb{C})$ congruence covariance of `xiHolomorphic`. -/
theorem xiHolomorphic_congruence {r : ℕ} (g : Matrix (Fin r) (Fin r) ℂ)
    {β h : Matrix (Fin r) (Fin r) ℂ} (hβ : β.IsHermitian) (hh : IsUnit h.det) (α : ℂ) :
    xiHolomorphic (h⁻¹ * g * (hᴴ)⁻¹) (hᴴ * β * h) α =
      (Complex.normSq h.det : ℂ) ^ (α - (r : ℂ)) * xiHolomorphic g β α := by
  have hHerm : (hᴴ * β * h).IsHermitian := Matrix.isHermitian_conjTranspose_mul_mul h hβ
  by_cases hpsd : β.PosSemidef
  · have hq0 := (posSemidef_iff_negInertia_eq_zero hβ).mp hpsd
    have hq0' := (negInertia_congruence_eq_zero_iff hβ hh).mpr hq0
    have hpow : (coneDet (hᴴ * β * h) : ℂ) ^ (α - (r : ℂ)) =
        (Complex.normSq h.det : ℂ) ^ (α - (r : ℂ)) * (coneDet β : ℂ) ^ (α - (r : ℂ)) := by
      rw [detReal_congruence hβ h, Complex.ofReal_mul]
      exact Complex.mul_cpow_ofReal_nonneg (Complex.normSq_nonneg h.det)
        (detReal_nonneg_of_posSemidef hpsd) (α - (r : ℂ))
    unfold xiHolomorphic gaussianThetaKernel
    rw [hq0, hq0', hpow, trace_congruence_contragredient g β h hh]
    ring
  · have hneg := (hasNegHermitianDir_iff_not_posSemidef hβ).mpr hpsd
    have hneg' : HasNegHermitianDir (hᴴ * β * h) := by
      rw [hasNegHermitianDir_iff_one_le_negInertia hHerm]
      have hne0 : negInertia (hᴴ * β * h) ≠ 0 := fun h0 ↦
        hpsd ((posSemidef_iff_negInertia_eq_zero hβ).mpr
          ((negInertia_congruence_eq_zero_iff hβ hh).mp h0))
      omega
    rw [xiHolomorphic_eq_zero_of_hasNegHermitianDir _ hneg' α,
      xiHolomorphic_eq_zero_of_hasNegHermitianDir _ hneg α, mul_zero]
/-- Unitary congruence invariance of `xiHolomorphic` under $u \in \mathrm{U}(r)$. -/
theorem xiHolomorphic_unitary_invariance {r : ℕ} (g : Matrix (Fin r) (Fin r) ℂ)
    {β u : Matrix (Fin r) (Fin r) ℂ} (hβ : β.IsHermitian) (hu : uᴴ * u = 1) (α : ℂ) :
    xiHolomorphic (uᴴ * g * u) (uᴴ * β * u) α = xiHolomorphic g β α := by
  have hnorm : Complex.normSq u.det = 1 := by
    have hdet1 : (uᴴ * u).det = 1 := by rw [hu, Matrix.det_one]
    rw [Matrix.det_mul, Matrix.det_conjTranspose, Complex.star_def, mul_comm, Complex.mul_conj]
      at hdet1
    exact_mod_cast hdet1
  have hu_ne : u.det ≠ 0 := fun h0 ↦ by
    rw [h0, Complex.normSq_zero] at hnorm
    norm_num at hnorm
  have hcong := xiHolomorphic_congruence g hβ (Ne.isUnit hu_ne) α
  rw [Matrix.inv_eq_right_inv (mul_eq_one_comm.mp hu), Matrix.inv_eq_right_inv hu, hnorm,
    Complex.ofReal_one, Complex.one_cpow, one_mul] at hcong
  exact hcong
/-- Reindexed block-diagonal Hermitian matrix $\mathrm{diag}(A, B)$ on `Fin (r₁ + r₂)`. -/
def blockDiagHerm {r₁ r₂ : ℕ} (A : Matrix (Fin r₁) (Fin r₁) ℂ)
    (B : Matrix (Fin r₂) (Fin r₂) ℂ) : Matrix (Fin (r₁ + r₂)) (Fin (r₁ + r₂)) ℂ :=
  (Matrix.fromBlocks A 0 0 B).reindex finSumFinEquiv finSumFinEquiv
/-- Multiplicativity, trace additivity, and determinant multiplicativity of `blockDiagHerm`. -/
theorem blockDiagHerm_mul_and_trace {r₁ r₂ : ℕ}
    (A C : Matrix (Fin r₁) (Fin r₁) ℂ) (B D : Matrix (Fin r₂) (Fin r₂) ℂ) :
    blockDiagHerm A B * blockDiagHerm C D = blockDiagHerm (A * C) (B * D) ∧
      (blockDiagHerm A B).trace = A.trace + B.trace ∧ (blockDiagHerm A B).det = A.det * B.det := by
  unfold blockDiagHerm
  refine ⟨?_, ?_, by rw [Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁]⟩
  · simp [Matrix.reindex_apply, Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]
  · simp only [Matrix.reindex_apply, Matrix.trace, Matrix.diag, Matrix.submatrix_apply]
    refine (Equiv.sum_comp finSumFinEquiv.symm fun i ↦ Matrix.fromBlocks A 0 0 B i i).trans ?_
    simp [Fintype.sum_sum_type]
/-- Exact block-diagonal multiplicativity of `gaussianThetaKernel`. -/
theorem gaussianThetaKernel_blockDiag {r₁ r₂ : ℕ}
    (g₁ β₁ : Matrix (Fin r₁) (Fin r₁) ℂ) (g₂ β₂ : Matrix (Fin r₂) (Fin r₂) ℂ) :
    gaussianThetaKernel (blockDiagHerm g₁ g₂) (blockDiagHerm β₁ β₂) =
      gaussianThetaKernel g₁ β₁ * gaussianThetaKernel g₂ β₂ := by
  unfold gaussianThetaKernel
  rw [(blockDiagHerm_mul_and_trace β₁ g₁ β₂ g₂).1,
    (blockDiagHerm_mul_and_trace (β₁ * g₁) 0 (β₂ * g₂) 0).2.1, mul_add, Complex.exp_add]
/-- Positive definiteness of `blockDiagHerm A B` when $A \in P_{r_1}$ and $B \in P_{r_2}$. -/
theorem posDef_blockDiagHerm {r₁ r₂ : ℕ} {A : Matrix (Fin r₁) (Fin r₁) ℂ}
    {B : Matrix (Fin r₂) (Fin r₂) ℂ} (hA : A.PosDef) (hB : B.PosDef) :
    (blockDiagHerm A B).PosDef := by
  have hfb : (Matrix.fromBlocks A 0 0 B).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨Matrix.IsHermitian.fromBlocks hA.isHermitian (by simp) hB.isHermitian, fun x hx ↦ ?_⟩
    let x₁ : Fin r₁ → ℂ := x ∘ Sum.inl
    let x₂ : Fin r₂ → ℂ := x ∘ Sum.inr
    have hsum : x = Sum.elim x₁ x₂ := funext fun | Sum.inl _ => rfl | Sum.inr _ => rfl
    rw [show star x ⬝ᵥ (Matrix.fromBlocks A 0 0 B *ᵥ x) =
        star x₁ ⬝ᵥ (A *ᵥ x₁) + star x₂ ⬝ᵥ (B *ᵥ x₂) by
      conv_lhs => rw [hsum]
      simp [Matrix.fromBlocks_mulVec, dotProduct, Fintype.sum_sum_type]]
    by_cases hx₁ : x₁ = 0
    · have hx₂ : x₂ ≠ 0 := fun hx₂0 ↦ hx (by
        rw [hsum, hx₁, hx₂0]
        exact funext fun | Sum.inl _ => rfl | Sum.inr _ => rfl)
      simpa [hx₁] using hB.dotProduct_mulVec_pos hx₂
    · exact add_pos_of_pos_of_nonneg (hA.dotProduct_mulVec_pos hx₁)
        (hB.posSemidef.dotProduct_mulVec_nonneg x₂)
  exact hfb.submatrix finSumFinEquiv.symm.injective
/-- Exact Gindikin-Siegel block-diagonal factorization of `xiHolomorphic` on positive blocks. -/
theorem xiHolomorphic_blockDiag_posDef {r₁ r₂ : ℕ}
    {g₁ β₁ : Matrix (Fin r₁) (Fin r₁) ℂ} {g₂ β₂ : Matrix (Fin r₂) (Fin r₂) ℂ}
    (hg₁ : g₁.PosDef) (hβ₁ : β₁.PosDef) (hg₂ : g₂.PosDef) (hβ₂ : β₂.PosDef)
    {α : ℂ} (hα : ((r₁ + r₂ : ℕ) : ℝ) - 1 < α.re) :
    xiHolomorphic (blockDiagHerm g₁ g₂) (blockDiagHerm β₁ β₂) α =
      (2 : ℂ) ^ (r₁ * r₂) * β₁.det ^ (-(r₂ : ℂ)) *
        xiHolomorphic g₁ β₁ α * xiHolomorphic g₂ β₂ (α - (r₁ : ℂ)) := by
  have hnpB := (isSiegelGammaNonPolar_iff_and_of_re_gt (r₁ + r₂) α).2 hα
  have hnp₁ : IsSiegelGammaNonPolar r₁ α := (isSiegelGammaNonPolar_iff_and_of_re_gt r₁ α).2 (by
    have hrle : (r₁ : ℝ) ≤ ((r₁ + r₂ : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right r₁ r₂
    linarith)
  have hnp₂ : IsSiegelGammaNonPolar r₂ (α - (r₁ : ℂ)) :=
    (isSiegelGammaNonPolar_iff_and_of_re_gt r₂ (α - (r₁ : ℂ))).2 (by
      simp only [Complex.sub_re, Complex.natCast_re, Nat.cast_add] at hα ⊢
      linarith)
  rw [(xiHolomorphic_posDef_eq_archimedeanSiegelWeil (posDef_blockDiagHerm hg₁ hg₂)
      (posDef_blockDiagHerm hβ₁ hβ₂) hnpB).2.2.1,
    (xiHolomorphic_posDef_eq_archimedeanSiegelWeil hg₁ hβ₁ hnp₁).2.2.1,
    (xiHolomorphic_posDef_eq_archimedeanSiegelWeil hg₂ hβ₂ hnp₂).2.2.1]
  unfold archimedeanSiegelWeilWhittaker
  rw [gaussianThetaKernel_blockDiag, siegelGamma_add]
  have hdet₁_pos := (detReal_pos_and_isUnit_of_posDef hβ₁).1
  have hdet₂_pos := (detReal_pos_and_isUnit_of_posDef hβ₂).1
  have hdetB : (blockDiagHerm β₁ β₂).det ^ (α - ((r₁ + r₂ : ℕ) : ℂ)) =
      β₁.det ^ (-(r₂ : ℂ)) * β₁.det ^ (α - (r₁ : ℂ)) * β₂.det ^ (α - (r₁ : ℂ) - (r₂ : ℂ)) := by
    rw [(blockDiagHerm_mul_and_trace β₁ 0 β₂ 0).2.2,
      ← ofReal_detReal_of_isHermitian hβ₁.isHermitian,
      ← ofReal_detReal_of_isHermitian hβ₂.isHermitian,
      Complex.mul_cpow_ofReal_nonneg hdet₁_pos.le hdet₂_pos.le,
      show α - ((r₁ + r₂ : ℕ) : ℂ) = -(r₂ : ℂ) + (α - (r₁ : ℂ)) by
        rw [Nat.cast_add]
        ring,
      Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hdet₁_pos.ne')]
    exact congrArg _ (congrArg _ (by ring))
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have h2pi_split : (2 * (Real.pi : ℂ)) ^ (((r₁ + r₂ : ℕ) : ℂ) * α) =
      (2 * (Real.pi : ℂ)) ^ (r₁ * r₂) * (2 * (Real.pi : ℂ)) ^ ((r₁ : ℂ) * α) *
        (2 * (Real.pi : ℂ)) ^ ((r₂ : ℂ) * (α - (r₁ : ℂ))) := by
    have hne : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h2pi_pos.ne'
    rw [show ((r₁ + r₂ : ℕ) : ℂ) * α =
        ((r₁ * r₂ : ℕ) : ℂ) + (r₁ : ℂ) * α + (r₂ : ℂ) * (α - (r₁ : ℂ)) by
      rw [Nat.cast_add, Nat.cast_mul]
      ring, show (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by simp,
      Complex.cpow_add _ _ hne, Complex.cpow_add _ _ hne, Complex.cpow_natCast]
  rw [hdetB, h2pi_split, mul_inv, mul_inv, mul_pow]
  have hpi_ne : (Real.pi : ℂ) ^ (r₁ * r₂) ≠ 0 :=
    pow_ne_zero _ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  field_simp [hpi_ne]
/-- Rapid exponential decay of `xiHolomorphic` along positive radial rays $t \cdot g$. -/
theorem tendsto_xiHolomorphic_smul_atTop {r : ℕ} (hr : 1 ≤ r)
    {g β : Matrix (Fin r) (Fin r) ℂ} (hg : g.PosDef) (hβ : β.PosDef) (α : ℂ) :
    Tendsto (fun t : ℝ ↦ xiHolomorphic ((t : ℂ) • g) β α) atTop (𝓝 0) := by
  have hcpos : 0 < 2 * Real.pi * Complex.re (β * g).trace :=
    mul_pos (by positivity) (re_trace_mul_pos_of_posDef hr hβ hg)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  let C₀ : ℝ := ‖(2 * (Real.pi : ℂ)) ^ ((r : ℂ) * α) *
    invConeGamma r α * invConeGamma (negInertia β) 0 * (coneDet β : ℂ) ^ (α - (r : ℂ))‖
  have hnorm_eq : ∀ t : ℝ, ‖xiHolomorphic ((t : ℂ) • g) β α‖ =
      C₀ * Real.exp (-(2 * Real.pi * Complex.re (β * g).trace) * t) := fun t ↦ by
    unfold xiHolomorphic gaussianThetaKernel
    rw [norm_mul, Complex.norm_exp]
    congr 2
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
      show -2 * (Real.pi : ℂ) * ((t : ℂ) * (β * g).trace) =
        ((-2 * Real.pi * t : ℝ) : ℂ) * (β * g).trace by simp [mul_assoc], Complex.re_ofReal_mul]
    ring
  simp_rw [hnorm_eq]
  simpa [mul_zero] using ((Real.tendsto_exp_atBot.comp
    (Filter.tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hcpos))).const_mul C₀)

/-! ### 5. Coupled Non-Diagonal Ground Realizations and Sharpness Counterexamples -/
/-- Type-valued Hermitian pair $(g, \beta)$ on `Fin r` pairing a tube point with a Fourier index. -/
structure TubeFourierPair (r : ℕ) where
  /-- Tube-domain Hermitian matrix $g \in M_r(\mathbb{C})$. -/
  tubePoint : Matrix (Fin r) (Fin r) ℂ
  /-- Fourier-Whittaker index matrix $\beta \in M_r(\mathbb{C})$. -/
  fourierIndex : Matrix (Fin r) (Fin r) ℂ
/-- Admissibility predicate certifying positive definiteness and distinctness of `(g, β)`. -/
def IsPosDefFourierPair {r : ℕ} (P : TubeFourierPair r) : Prop :=
  P.tubePoint.PosDef ∧ P.fourierIndex.PosDef ∧ P.tubePoint ≠ P.fourierIndex
/-- Indefinite Hermitian realization $(g, \beta_{\mathrm{indef}}, v_+, v_-)$ on `Fin r`. -/
structure IndefiniteFourierFrame (r : ℕ) where
  /-- Positive-definite tube-domain matrix $g \in M_r(\mathbb{C})$. -/
  tubePoint : Matrix (Fin r) (Fin r) ℂ
  /-- Indefinite Hermitian Fourier index $\beta_{\mathrm{indef}} \in M_r(\mathbb{C})$. -/
  indefIndex : Matrix (Fin r) (Fin r) ℂ
  /-- Vector $v_+ \in \mathbb{C}^r$ on which $\beta_{\mathrm{indef}}$ takes a positive value. -/
  posDir : Fin r → ℂ
  /-- Vector $v_- \in \mathbb{C}^r$ on which $\beta_{\mathrm{indef}}$ takes a negative value. -/
  negDir : Fin r → ℂ
/-- Positive quadratic evaluation `hermQuad F.indefIndex F.posDir`. -/
def IndefiniteFourierFrame.posQuadVal {r : ℕ} (F : IndefiniteFourierFrame r) : ℝ :=
  hermQuad F.indefIndex F.posDir
/-- Negative quadratic evaluation `hermQuad F.indefIndex F.negDir`. -/
def IndefiniteFourierFrame.negQuadVal {r : ℕ} (F : IndefiniteFourierFrame r) : ℝ :=
  hermQuad F.indefIndex F.negDir
/-- Perturbation ray `rankOnePerturbation F.tubePoint F.negDir R` inside $P_r$. -/
def IndefiniteFourierFrame.perturbationRay {r : ℕ} (F : IndefiniteFourierFrame r) (R : ℝ) :
    Matrix (Fin r) (Fin r) ℂ := rankOnePerturbation F.tubePoint F.negDir R
/-- Certification predicate for an `IndefiniteFourierFrame`. -/
def IsCertifiedIndefiniteFrame {r : ℕ} (F : IndefiniteFourierFrame r) : Prop :=
  F.tubePoint.PosDef ∧ F.indefIndex.IsHermitian ∧
    F.posDir ≠ 0 ∧ F.negDir ≠ 0 ∧ 0 < F.posQuadVal ∧ F.negQuadVal < 0
/-- Every `IsCertifiedIndefiniteFrame` has strictly indefinite index and zero boundary value. -/
theorem certifiedIndefiniteFrame_vanish {r : ℕ}
    {F : IndefiniteFourierFrame r} (hF : IsCertifiedIndefiniteFrame F) (α : ℂ) :
    IsStrictlyIndefinite F.indefIndex ∧ xiHolomorphic F.tubePoint F.indefIndex α = 0 ∧
      (F.perturbationRay 1).PosDef := by
  have hindef : IsStrictlyIndefinite F.indefIndex :=
    ⟨hF.2.1, ⟨F.posDir, hF.2.2.1, hF.2.2.2.2.1⟩, ⟨F.negDir, hF.2.2.2.1, hF.2.2.2.2.2⟩⟩
  exact ⟨hindef, xiHolomorphic_eq_zero_of_isStrictlyIndefinite F.tubePoint hindef α,
    posDef_rankOnePerturbation hF.1 F.negDir zero_le_one⟩
/-- Closed ground producer 1 for `BoundaryWeightInvariants`: $(r, m, \kappa) = (2, 6, 4)$. -/
def boundaryConfigRankTwo : BoundaryWeightInvariants := ⟨2, 6, 4⟩
/-- Closed ground producer 2 for `BoundaryWeightInvariants`: $(r, m, \kappa) = (3, 7, 4)$. -/
def boundaryConfigRankThree : BoundaryWeightInvariants := ⟨3, 7, 4⟩
/-- Closed verification of `boundaryConfigRankTwo` ($r = 2, m = 6, \kappa = 4$). -/
theorem isSiegelWeilMatchedConfig_rankTwo : IsSiegelWeilMatchedConfig boundaryConfigRankTwo ∧
      boundaryConfigRankTwo.tubeRank < boundaryConfigRankTwo.ambientDim ∧
      boundaryConfigRankTwo.alphaParam boundaryConfigRankTwo.weilPointComplex =
        boundaryConfigRankTwo.scalarWeight ∧
      boundaryConfigRankTwo.gammaParam boundaryConfigRankTwo.weilPointComplex = 0 := by
  have hm : IsSiegelWeilMatchedConfig boundaryConfigRankTwo :=
    ⟨⟨⟨by decide, by decide, by decide⟩, ⟨by decide, ⟨2, by decide⟩, ⟨2, by decide⟩,
      ⟨0, by decide⟩⟩⟩, by decide⟩
  have hp := siegelWeil_matched_params hm
  exact ⟨hm, hm.1.1.2.1, hp.2.1, hp.2.2.1⟩
/-- Standalone holomorphic boundary configuration certificate for `boundaryConfigRankTwo`. -/
theorem isHolomorphicBoundaryConfig_rankTwo : IsHolomorphicBoundaryConfig boundaryConfigRankTwo :=
  isSiegelWeilMatchedConfig_rankTwo.1.1
/-- Standalone Siegel-Weil matched configuration certificate for `boundaryConfigRankTwo`. -/
theorem isSiegelWeilMatchedConfig_groundTwo : IsSiegelWeilMatchedConfig boundaryConfigRankTwo :=
  isSiegelWeilMatchedConfig_rankTwo.1
/-- Closed verification of `boundaryConfigRankThree` ($r = 3, m = 7, \kappa = 4$). -/
theorem isSiegelWeilMatchedConfig_rankThree : IsSiegelWeilMatchedConfig boundaryConfigRankThree ∧
      boundaryConfigRankThree.tubeRank < boundaryConfigRankThree.ambientDim ∧
      boundaryConfigRankThree.alphaParam boundaryConfigRankThree.weilPointComplex =
        boundaryConfigRankThree.scalarWeight ∧
      boundaryConfigRankThree.gammaParam boundaryConfigRankThree.weilPointComplex = 0 := by
  have hm : IsSiegelWeilMatchedConfig boundaryConfigRankThree :=
    ⟨⟨⟨by decide, by decide, by decide⟩, ⟨by decide, ⟨2, by decide⟩, ⟨2, by decide⟩,
      ⟨0, by decide⟩⟩⟩, by decide⟩
  have hp := siegelWeil_matched_params hm
  exact ⟨hm, hm.1.1.2.1, hp.2.1, hp.2.2.1⟩
private lemma normSq_sum_pos {r : ℕ} {v : Fin r → ℂ} (hv : v ≠ 0) :
    0 < ∑ i : Fin r, ((v i).re ^ 2 + (v i).im ^ 2) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  refine Finset.sum_pos' (fun j _ ↦ by positivity) ⟨i, Finset.mem_univ i, ?_⟩
  have hns : 0 < Complex.normSq (v i) := Complex.normSq_pos.mpr hi
  rw [Complex.normSq_apply] at hns
  nlinarith
/-- Coupled non-diagonal $2 \times 2$ positive-definite Hermitian pair $(g_2, \beta_{2,+})$. -/
def posPairRankTwo : TubeFourierPair 2 where
  tubePoint := Matrix.of ![![3, 1 + Complex.I], ![1 - Complex.I, 2]]
  fourierIndex := Matrix.of ![![4, 1 - 2 * Complex.I], ![1 + 2 * Complex.I, 3]]
/-- Coupled non-diagonal $3 \times 3$ positive-definite Hermitian pair $(g_3, \beta_{3,+})$. -/
def posPairRankThree : TubeFourierPair 3 where
  tubePoint := Matrix.of
    ![![4, Complex.I, 0], ![-Complex.I, 3, 1 + Complex.I], ![0, 1 - Complex.I, 5]]
  fourierIndex := Matrix.of ![![5, -1, -Complex.I], ![-1, 3, 0], ![Complex.I, 0, 2]]
/-- Closed positive-definiteness and boundary evaluation for `posPairRankTwo`. -/
theorem xiHolomorphic_posPairRankTwo_eval : IsPosDefFourierPair posPairRankTwo ∧
      coneDet posPairRankTwo.tubePoint = 4 ∧ coneDet posPairRankTwo.fourierIndex = 7 ∧
      xiHolomorphic posPairRankTwo.tubePoint posPairRankTwo.fourierIndex 4 =
        (3136 / 3 : ℂ) * (Real.pi : ℂ) ^ 7 * Complex.exp (-32 * (Real.pi : ℂ)) := by
  have hgH : posPairRankTwo.tubePoint.IsHermitian := Matrix.IsHermitian.ext <| by
    norm_num [Fin.forall_fin_two, posPairRankTwo, Complex.ext_iff]
  have hβH : posPairRankTwo.fourierIndex.IsHermitian := Matrix.IsHermitian.ext <| by
    norm_num [Fin.forall_fin_two, posPairRankTwo, Complex.ext_iff]
  have hgPos : posPairRankTwo.tubePoint.PosDef := posDef_iff_hermQuad_pos.mpr ⟨hgH, fun v hv ↦ by
    have hns := normSq_sum_pos hv
    rw [Fin.sum_univ_two] at hns
    norm_num [hermQuad, posPairRankTwo, dotProduct, Matrix.mulVec, Fin.sum_univ_two,
      Complex.star_def]
    nlinarith [sq_nonneg ((v 0).re + (v 0).im + (v 1).re),
      sq_nonneg ((v 0).im - (v 0).re + (v 1).im)]⟩
  have hβPos : posPairRankTwo.fourierIndex.PosDef := posDef_iff_hermQuad_pos.mpr ⟨hβH,
    fun v hv ↦ by
      have hns := normSq_sum_pos hv
      rw [Fin.sum_univ_two] at hns
      norm_num [hermQuad, posPairRankTwo, dotProduct, Matrix.mulVec, Fin.sum_univ_two,
        Complex.star_def]
      nlinarith [sq_nonneg ((v 0).re - 2 * (v 0).im + 2 * (v 1).re),
        sq_nonneg ((v 0).im + 2 * (v 0).re + 2 * (v 1).im)]⟩
  have hne : posPairRankTwo.tubePoint ≠ posPairRankTwo.fourierIndex :=
    fun heq ↦ by simpa [posPairRankTwo] using congrFun (congrFun heq 0) 0
  have hnp : IsSiegelGammaNonPolar 2 4 := by
    simpa using (siegelGamma_natCast_nonPolar_and_eq 2 4).1.mpr (by decide)
  have hgam : coneGamma 2 4 = 12 * (Real.pi : ℂ) := by
    have h := (siegelGamma_natCast_nonPolar_and_eq 2 4).2 (by decide)
    norm_num [offDiagComplexPairs, Fin.sum_univ_two, Fin.prod_univ_two, Nat.factorial] at h
    linear_combination h
  have htr : (posPairRankTwo.fourierIndex * posPairRankTwo.tubePoint).trace = 16 := by
    simp [posPairRankTwo, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
    ring_nf
    norm_num [Complex.I_sq]
  refine ⟨⟨hgPos, hβPos, hne⟩, by norm_num [coneDet, posPairRankTwo, Matrix.det_fin_two],
    by norm_num [coneDet, posPairRankTwo, Matrix.det_fin_two], ?_⟩
  rw [(xiHolomorphic_posDef_eq_archimedeanSiegelWeil hgPos hβPos hnp).2.2.1]
  unfold archimedeanSiegelWeilWhittaker gaussianThetaKernel
  rw [hgam, show posPairRankTwo.fourierIndex.det = 7 by
      norm_num [posPairRankTwo, Matrix.det_fin_two, Complex.ext_iff],
    htr, show ((2 : ℕ) : ℂ) * (4 : ℂ) = ((8 : ℕ) : ℂ) by norm_num,
    show (4 : ℂ) - ((2 : ℕ) : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast,
    Complex.cpow_natCast, show -2 * (Real.pi : ℂ) * 16 = -32 * (Real.pi : ℂ) by ring]
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hpi_ne]
  ring
/-- Standalone positive-definite pair certificate for `posPairRankTwo`. -/
theorem isPosDefFourierPair_rankTwo : IsPosDefFourierPair posPairRankTwo :=
  xiHolomorphic_posPairRankTwo_eval.1
/-- Closed positive-definiteness and boundary evaluation for `posPairRankThree`. -/
theorem xiHolomorphic_posPairRankThree_eval : IsPosDefFourierPair posPairRankThree ∧
      coneDet posPairRankThree.tubePoint = 47 ∧ coneDet posPairRankThree.fourierIndex = 25 ∧
      xiHolomorphic posPairRankThree.tubePoint posPairRankThree.fourierIndex 4 =
        (25600 / 3 : ℂ) * (Real.pi : ℂ) ^ 9 * Complex.exp (-78 * (Real.pi : ℂ)) := by
  have hgH : posPairRankThree.tubePoint.IsHermitian := Matrix.IsHermitian.ext <| by
    norm_num [Fin.forall_fin_succ, Fin.forall_fin_two, posPairRankThree, Complex.ext_iff]
  have hβH : posPairRankThree.fourierIndex.IsHermitian := Matrix.IsHermitian.ext <| by
    norm_num [Fin.forall_fin_succ, Fin.forall_fin_two, posPairRankThree, Complex.ext_iff]
  have hgPos : posPairRankThree.tubePoint.PosDef := posDef_iff_hermQuad_pos.mpr ⟨hgH,
    fun v hv ↦ by
      have hns := normSq_sum_pos hv
      rw [Fin.sum_univ_three] at hns
      norm_num [hermQuad, posPairRankThree, dotProduct, Matrix.mulVec, Fin.sum_univ_three,
        Complex.star_def]
      nlinarith [sq_nonneg ((v 0).re - (v 1).im), sq_nonneg ((v 0).im + (v 1).re),
        sq_nonneg ((v 1).re + (v 2).re - (v 2).im), sq_nonneg ((v 1).im + (v 2).re + (v 2).im)]⟩
  have hβPos : posPairRankThree.fourierIndex.PosDef := posDef_iff_hermQuad_pos.mpr ⟨hβH,
    fun v hv ↦ by
      have hns := normSq_sum_pos hv
      rw [Fin.sum_univ_three] at hns
      norm_num [hermQuad, posPairRankThree, dotProduct, Matrix.mulVec, Fin.sum_univ_three,
        Complex.star_def]
      nlinarith [sq_nonneg ((v 0).re - (v 1).re), sq_nonneg ((v 0).im - (v 1).im),
        sq_nonneg ((v 0).re + (v 2).im), sq_nonneg ((v 0).im - (v 2).re)]⟩
  have hne : posPairRankThree.tubePoint ≠ posPairRankThree.fourierIndex :=
    fun heq ↦ by simpa [posPairRankThree] using congrFun (congrFun heq 0) 0
  have hnp : IsSiegelGammaNonPolar 3 4 := by
    simpa using (siegelGamma_natCast_nonPolar_and_eq 3 4).1.mpr (by decide)
  have hgam : coneGamma 3 4 = 12 * (Real.pi : ℂ) ^ 3 := by
    have h := (siegelGamma_natCast_nonPolar_and_eq 3 4).2 (by decide)
    norm_num [offDiagComplexPairs, Fin.sum_univ_three, Fin.prod_univ_three, Nat.factorial] at h
    linear_combination h
  have htr : (posPairRankThree.fourierIndex * posPairRankThree.tubePoint).trace = 39 := by
    simp [posPairRankThree, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_three]
    ring_nf
  refine ⟨⟨hgPos, hβPos, hne⟩, by norm_num [coneDet, posPairRankThree, Matrix.det_fin_three],
    by norm_num [coneDet, posPairRankThree, Matrix.det_fin_three], ?_⟩
  rw [(xiHolomorphic_posDef_eq_archimedeanSiegelWeil hgPos hβPos hnp).2.2.1]
  unfold archimedeanSiegelWeilWhittaker gaussianThetaKernel
  rw [hgam, show posPairRankThree.fourierIndex.det = 25 by
      norm_num [posPairRankThree, Matrix.det_fin_three, Complex.ext_iff], htr,
    show ((3 : ℕ) : ℂ) * (4 : ℂ) = ((12 : ℕ) : ℂ) by norm_num,
    show (4 : ℂ) - ((3 : ℕ) : ℂ) = ((1 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast,
    Complex.cpow_natCast, show -2 * (Real.pi : ℂ) * 39 = -78 * (Real.pi : ℂ) by ring]
  have hpi1 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hpi1]
  ring
/-- Coupled non-diagonal $2 \times 2$ indefinite Hermitian realization of signature $(1, 1)$. -/
def indefFrameRankTwo : IndefiniteFourierFrame 2 where
  tubePoint := posPairRankTwo.tubePoint
  indefIndex := Matrix.of ![![1, 2 + Complex.I], ![2 - Complex.I, -1]]
  posDir := ![2, 1]
  negDir := ![1, -2]
/-- Coupled non-diagonal $3 \times 3$ indefinite Hermitian realization of signature $(2, 1)$. -/
def indefFrameRankThree : IndefiniteFourierFrame 3 where
  tubePoint := posPairRankThree.tubePoint
  indefIndex := Matrix.of
    ![![3, 1 + Complex.I, 0], ![1 - Complex.I, 2, 2 * Complex.I], ![0, -2 * Complex.I, -2]]
  posDir := ![2, 1, Complex.I]
  negDir := ![1, -1, 3]
/-- Closed quadratic and directional evaluations on both indefinite ground frames. -/
theorem indefFrames_quad_and_dirs :
    indefFrameRankTwo.posQuadVal = 11 ∧ indefFrameRankTwo.negQuadVal = -11 ∧
      indefFrameRankTwo.posDir ≠ indefFrameRankTwo.negDir ∧
      hermQuad indefFrameRankThree.indefIndex indefFrameRankThree.posDir = 12 ∧
      hermQuad indefFrameRankThree.indefIndex indefFrameRankThree.negDir = -15 := by
  refine ⟨?_, ?_, fun h ↦ by simpa [indefFrameRankTwo] using congrFun h 0, ?_, ?_⟩
  · norm_num [IndefiniteFourierFrame.posQuadVal, hermQuad, indefFrameRankTwo, dotProduct,
      Matrix.mulVec, Fin.sum_univ_two]
  · norm_num [IndefiniteFourierFrame.negQuadVal, hermQuad, indefFrameRankTwo, dotProduct,
      Matrix.mulVec, Fin.sum_univ_two]
  · norm_num [hermQuad, indefFrameRankThree, dotProduct, Matrix.mulVec, Fin.sum_univ_three]
  · norm_num [hermQuad, indefFrameRankThree, dotProduct, Matrix.mulVec, Fin.sum_univ_three]
/-- Closed verification of `indefFrameRankTwo`: signature $(1, 1)$ and boundary vanishing. -/
theorem indefFrameRankTwo_signature_and_vanish : IsCertifiedIndefiniteFrame indefFrameRankTwo ∧
      posInertia indefFrameRankTwo.indefIndex = 1 ∧ negInertia indefFrameRankTwo.indefIndex = 1 ∧
      xiHolomorphic indefFrameRankTwo.tubePoint indefFrameRankTwo.indefIndex 4 = 0 ∧
      (indefFrameRankTwo.perturbationRay 1).PosDef := by
  have hgPos := xiHolomorphic_posPairRankTwo_eval.1.1
  have hβH : indefFrameRankTwo.indefIndex.IsHermitian := Matrix.IsHermitian.ext <| by
    norm_num [Fin.forall_fin_two, indefFrameRankTwo, Complex.ext_iff]
  have hpne : indefFrameRankTwo.posDir ≠ 0 :=
    fun h0 ↦ by simpa [indefFrameRankTwo] using congrFun h0 0
  have hnne : indefFrameRankTwo.negDir ≠ 0 :=
    fun h0 ↦ by simpa [indefFrameRankTwo] using congrFun h0 0
  have hqv := indefFrames_quad_and_dirs
  have hcert : IsCertifiedIndefiniteFrame indefFrameRankTwo :=
    ⟨hgPos, hβH, hpne, hnne, by linarith [hqv.1], by linarith [hqv.2.1]⟩
  have hp_ge := one_le_posInertia_of_hermQuad_pos hβH
    (show 0 < indefFrameRankTwo.posQuadVal by linarith [hqv.1])
  have hsv := certifiedIndefiniteFrame_vanish hcert 4
  have hq_ge := (hasNegHermitianDir_iff_one_le_negInertia hβH).mp hsv.1.hasNegHermitianDir
  have hsum_le := posInertia_add_negInertia_le indefFrameRankTwo.indefIndex
  exact ⟨hcert, by omega, by omega, hsv.2.1, hsv.2.2⟩
/-- Standalone certified indefinite frame witness for `indefFrameRankTwo`. -/
theorem isCertifiedIndefiniteFrame_rankTwo : IsCertifiedIndefiniteFrame indefFrameRankTwo :=
  indefFrameRankTwo_signature_and_vanish.1
/-- Standalone strict-indefiniteness certificate for `indefFrameRankTwo.indefIndex`. -/
theorem isStrictlyIndefinite_indefFrameRankTwo :
    IsStrictlyIndefinite indefFrameRankTwo.indefIndex :=
  (certifiedIndefiniteFrame_vanish indefFrameRankTwo_signature_and_vanish.1 0).1
/-- Closed verification of `indefFrameRankThree`: signature $(2, 1)$ and boundary vanishing. -/
theorem indefFrameRankThree_signature_and_vanish : IsCertifiedIndefiniteFrame indefFrameRankThree ∧
      posInertia indefFrameRankThree.indefIndex = 2 ∧
      negInertia indefFrameRankThree.indefIndex = 1 ∧
      xiHolomorphic indefFrameRankThree.tubePoint indefFrameRankThree.indefIndex 4 = 0 := by
  have hgPos := xiHolomorphic_posPairRankThree_eval.1.1
  have hβH : indefFrameRankThree.indefIndex.IsHermitian := Matrix.IsHermitian.ext <| by
    norm_num [Fin.forall_fin_succ, Fin.forall_fin_two, indefFrameRankThree, Complex.ext_iff]
  have hpne : indefFrameRankThree.posDir ≠ 0 :=
    fun h0 ↦ by simpa [indefFrameRankThree] using congrFun h0 0
  have hnne : indefFrameRankThree.negDir ≠ 0 :=
    fun h0 ↦ by simpa [indefFrameRankThree] using congrFun h0 0
  have hqv := indefFrames_quad_and_dirs
  have hposQ : 0 < indefFrameRankThree.posQuadVal := by
    linarith [show indefFrameRankThree.posQuadVal = 12 from hqv.2.2.2.1]
  have hnegQ : indefFrameRankThree.negQuadVal < 0 := by
    linarith [show indefFrameRankThree.negQuadVal = -15 from hqv.2.2.2.2]
  have hcert : IsCertifiedIndefiniteFrame indefFrameRankThree :=
    ⟨hgPos, hβH, hpne, hnne, hposQ, hnegQ⟩
  have hprod_eig : ∏ i : Fin 3, hermEigenvalues indefFrameRankThree.indefIndex i = -20 := by
    rw [← (hermEigenvalues_and_detReal_eq_prod hβH).2]
    norm_num [coneDet, indefFrameRankThree, Matrix.det_fin_three]
  have heig_ne : ∀ i : Fin 3, hermEigenvalues indefFrameRankThree.indefIndex i ≠ 0 :=
    fun i hi0 ↦ by linarith [Finset.prod_eq_zero (s := Finset.univ) (Finset.mem_univ i) hi0]
  have hsum3 : posInertia indefFrameRankThree.indefIndex +
      negInertia indefFrameRankThree.indefIndex = 3 := by
    have hdisj : Disjoint
        (Finset.univ.filter fun i : Fin 3 ↦ 0 < hermEigenvalues indefFrameRankThree.indefIndex i)
        (Finset.univ.filter fun i : Fin 3 ↦ hermEigenvalues indefFrameRankThree.indefIndex i < 0) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by linarith
    have hu : (Finset.univ.filter fun i : Fin 3 ↦
          0 < hermEigenvalues indefFrameRankThree.indefIndex i) ∪
        (Finset.univ.filter fun i : Fin 3 ↦
          hermEigenvalues indefFrameRankThree.indefIndex i < 0) = Finset.univ :=
      Finset.ext fun i ↦ by simp [(lt_or_gt_of_ne (heig_ne i)).symm]
    simpa [posInertia, negInertia, hu] using (Finset.card_union_of_disjoint hdisj).symm
  have hp_ge := one_le_posInertia_of_hermQuad_pos hβH hposQ
  have hsv := certifiedIndefiniteFrame_vanish hcert 4
  have hq_ge := (hasNegHermitianDir_iff_one_le_negInertia hβH).mp hsv.1.hasNegHermitianDir
  have hp_ne1 : posInertia indefFrameRankThree.indefIndex ≠ 1 := fun hp1 ↦ by
    obtain ⟨ip, hip⟩ := Finset.card_eq_one.mp hp1
    have hmem : ip ∈ Finset.univ.filter (fun i : Fin 3 ↦
        0 < hermEigenvalues indefFrameRankThree.indefIndex i) := by
      rw [hip]
      simp
    have hip_pos := (Finset.mem_filter.mp hmem).2
    have hneg_j : ∀ j : Fin 3, j ≠ ip →
        hermEigenvalues indefFrameRankThree.indefIndex j < 0 := fun j hj ↦
      (lt_or_gt_of_ne (heig_ne j)).resolve_right fun hgt ↦ hj <| by
        have hmj : j ∈ Finset.univ.filter (fun i : Fin 3 ↦
            0 < hermEigenvalues indefFrameRankThree.indefIndex i) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ j, hgt⟩
        rw [hip] at hmj
        exact Finset.mem_singleton.mp hmj
    have hsgn : 0 < ∏ i : Fin 3, hermEigenvalues indefFrameRankThree.indefIndex i := by
      rw [Fin.prod_univ_three]
      fin_cases ip
      · exact mul_pos_of_neg_of_neg
          (mul_neg_of_pos_of_neg hip_pos (hneg_j 1 (by decide))) (hneg_j 2 (by decide))
      · exact mul_pos_of_neg_of_neg
          (mul_neg_of_neg_of_pos (hneg_j 0 (by decide)) hip_pos) (hneg_j 2 (by decide))
      · exact mul_pos (mul_pos_of_neg_of_neg (hneg_j 0 (by decide))
          (hneg_j 1 (by decide))) hip_pos
    linarith
  exact ⟨hcert, by omega, by omega, hsv.2.1⟩
/-- Exact non-holomorphic ($\gamma = 1$) evaluation `tricomiKernel b α 1 = (1 / b) ^ α ≠ 0`. -/
theorem tricomiKernel_gamma_one_eq {b : ℝ} (hb : 0 < b) {α : ℂ} (hα : 0 < α.re) :
    tricomiKernel b α 1 = (1 / (b : ℂ)) ^ α ∧ tricomiKernel b α 1 ≠ 0 := by
  have heq : tricomiKernel b α 1 = (1 / (b : ℂ)) ^ α := by
    unfold tricomiKernel
    have hcongr : (∫ u : ℝ in Ioi (0 : ℝ),
        (u : ℂ) ^ (α - 1) * ((1 : ℂ) + (u : ℂ)) ^ ((1 : ℂ) - 1) *
          Complex.exp (-((b * u : ℝ) : ℂ))) =
        (∫ u : ℝ in Ioi (0 : ℝ), (u : ℂ) ^ (α - 1) * Complex.exp (-((b : ℂ) * (u : ℂ)))) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
      rw [sub_self, Complex.cpow_zero, mul_one]
      exact congrArg _ (congrArg _ (by
        push_cast
        ring))
    rw [hcongr, Complex.integral_cpow_mul_exp_neg_mul_Ioi hα hb]
    have hgam_ne : Complex.Gamma α ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hα
    field_simp [hgam_ne]
  exact ⟨heq, heq ▸ Complex.cpow_ne_zero_iff.mpr
    (Or.inl (one_div_ne_zero (Complex.ofReal_ne_zero.mpr hb.ne')))⟩
/-- **Sharpness 1 ($\gamma = 1 \ne 0$)**: `xiConfluentFace g β α 1 ≠ 0` when `negInertia β = 1`. -/
theorem xiConfluentFace_gamma_one_ne_zero {r : ℕ} (hr : 2 ≤ r)
    {g β : Matrix (Fin r) (Fin r) ℂ} (hg : g.PosDef)
    (hq1 : negInertia β = 1) (hdet : coneDet β ≠ 0) {α : ℂ} (hα : (r : ℝ) - 1 < α.re) :
    xiConfluentFace g β α 1 ≠ 0 := by
  have hb_pos : 0 < 1 + 4 * Real.pi * spectralAbsTrace g β := by
    have hnn := (spectralAbsTrace_eq_and_nonneg g β).2 hg
    nlinarith [Real.pi_pos]
  have hα_pos : 0 < α.re := by
    have hrcast : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    linarith
  have htric_ne := (tricomiKernel_gamma_one_eq hb_pos hα_pos).2
  have hinv_r_ne : invConeGamma r α ≠ 0 := by
    rw [(invSiegelGamma_eq_inv_and_differentiable r).1]
    exact inv_ne_zero ((isSiegelGammaNonPolar_iff_and_of_re_gt r α).1.mp
      ((isSiegelGammaNonPolar_iff_and_of_re_gt r α).2 hα))
  have hinv_1_ne : invConeGamma (negInertia β) 1 ≠ 0 := by
    rw [hq1]
    simp [invConeGamma, offDiagComplexPairs]
  have habs_ne : Complex.ofReal (|coneDet β|) ^ (α + 1 - (r : ℂ)) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr (abs_ne_zero.mpr hdet)))
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (mul_ne_zero (two_pi_cpow_ne_zero _) hinv_r_ne) hinv_1_ne) habs_ne) (pow_ne_zero _ htric_ne))
    (Complex.exp_ne_zero _)
/-- Closed $\gamma = 1$ sharpness verification on both indefinite ground frames. -/
theorem sharpness_gamma_one_indefinite_frames :
    xiConfluentFace indefFrameRankTwo.tubePoint indefFrameRankTwo.indefIndex 4 0 = 0 ∧
      xiConfluentFace indefFrameRankTwo.tubePoint indefFrameRankTwo.indefIndex 4 1 ≠ 0 ∧
      xiConfluentFace indefFrameRankThree.tubePoint indefFrameRankThree.indefIndex 4 0 = 0 ∧
      xiConfluentFace indefFrameRankThree.tubePoint indefFrameRankThree.indefIndex 4 1 ≠ 0 := by
  have hs2 := indefFrameRankTwo_signature_and_vanish
  have hs3 := indefFrameRankThree_signature_and_vanish
  exact ⟨(xiConfluentFace_zero_gamma_eq_xiHolomorphic hs2.1.1.isHermitian hs2.1.2.1 4).trans
      hs2.2.2.2.1,
    xiConfluentFace_gamma_one_ne_zero (by decide) hs2.1.1 hs2.2.2.1
      (by norm_num [coneDet, indefFrameRankTwo, Matrix.det_fin_two]) (by norm_num),
    (xiConfluentFace_zero_gamma_eq_xiHolomorphic hs3.1.1.isHermitian hs3.1.2.1 4).trans hs3.2.2.2,
    xiConfluentFace_gamma_one_ne_zero (by decide) hs3.1.1 hs3.2.2.1
      (by norm_num [coneDet, indefFrameRankThree, Matrix.det_fin_three]) (by norm_num)⟩
/-- Rank-deficient coupled positive-semidefinite $2 \times 2$ Hermitian matrix. -/
def singularBetaRankTwo : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![1, Complex.I], ![-Complex.I, 1]]
/-- **Sharpness 2 (Rank-deficient $\det \beta = 0$ dichotomy at $\alpha \ne r$ vs $r$)**. -/
theorem sharpness_degenerate_det_dichotomy :
    (∀ {r : ℕ} (g : Matrix (Fin r) (Fin r) ℂ) {β₀ : Matrix (Fin r) (Fin r) ℂ},
        β₀.PosSemidef → coneDet β₀ = 0 → (∀ α : ℂ, α ≠ (r : ℂ) → xiHolomorphic g β₀ α = 0) ∧
          xiHolomorphic g β₀ (r : ℂ) ≠ 0) ∧ coneDet singularBetaRankTwo = 0 ∧
      xiHolomorphic posPairRankTwo.tubePoint singularBetaRankTwo 3 = 0 ∧
      xiHolomorphic posPairRankTwo.tubePoint singularBetaRankTwo 2 ≠ 0 := by
  have hgen : ∀ {r : ℕ} (g : Matrix (Fin r) (Fin r) ℂ) {β₀ : Matrix (Fin r) (Fin r) ℂ},
      β₀.PosSemidef → coneDet β₀ = 0 →
      (∀ α : ℂ, α ≠ (r : ℂ) → xiHolomorphic g β₀ α = 0) ∧
        xiHolomorphic g β₀ (r : ℂ) ≠ 0 := by
    intro r g β₀ hpsd hdet0
    refine ⟨fun α hαne ↦ ?_, ?_⟩
    · unfold xiHolomorphic
      rw [hdet0, Complex.ofReal_zero, Complex.zero_cpow (sub_ne_zero.mpr hαne)]
      ring
    · have hq0 := (posSemidef_iff_negInertia_eq_zero hpsd.isHermitian).mp hpsd
      have hnp := (siegelGamma_natCast_nonPolar_and_eq r r).1.mpr (le_refl r)
      have hinv_ne : invConeGamma r (r : ℂ) ≠ 0 := by
        rw [(invSiegelGamma_eq_inv_and_differentiable r).1]
        exact inv_ne_zero ((isSiegelGammaNonPolar_iff_and_of_re_gt r (r : ℂ)).1.mp hnp)
      unfold xiHolomorphic gaussianThetaKernel
      rw [hq0, invSiegelGamma_zero, sub_self, Complex.cpow_zero, mul_one, mul_one]
      exact mul_ne_zero (mul_ne_zero (two_pi_cpow_ne_zero _) hinv_ne) (Complex.exp_ne_zero _)
  have hsH : singularBetaRankTwo.IsHermitian := Matrix.IsHermitian.ext <| by
    norm_num [Fin.forall_fin_two, singularBetaRankTwo, Complex.ext_iff]
  have hsPSD : singularBetaRankTwo.PosSemidef := posSemidef_iff_hermQuad_nonneg.mpr ⟨hsH,
    fun v ↦ by
      norm_num [hermQuad, singularBetaRankTwo, dotProduct, Matrix.mulVec, Fin.sum_univ_two,
        Complex.star_def]
      nlinarith [sq_nonneg ((v 0).re - (v 1).im), sq_nonneg ((v 0).im + (v 1).re)]⟩
  have hsDet : coneDet singularBetaRankTwo = 0 := by
    norm_num [coneDet, singularBetaRankTwo, Matrix.det_fin_two]
  have hinst := hgen posPairRankTwo.tubePoint hsPSD hsDet
  exact ⟨hgen, hsDet, hinst.1 3 (by norm_num), by simpa using hinst.2⟩
/-- **Sharpness 3 (Odd-parity $m - r$ obstruction without half-integral metaplectic shift)**. -/
theorem sharpness_odd_parity_obstruction : (∀ {r m : ℕ}, r ≤ m → Odd (m - r) →
        2 * halfFloor (m - r) ≠ m - r ∧
          ∀ κ : ℕ, Even κ → ((m : ℂ) - (r : ℂ)) / 2 - (κ : ℂ) / 2 ≠ 0) ∧
      (∀ κ : ℕ, Even κ → ((5 : ℂ) - (2 : ℂ)) / 2 - (κ : ℂ) / 2 ≠ 0) := by
  have hodd_hf : ∀ d : ℕ, halfFloor (2 * d + 1) = d := fun d ↦ by
    induction d with
    | zero => rfl
    | succ a ih => rw [show 2 * (a + 1) + 1 = (2 * a + 1) + 2 by ring, halfFloor_add_two, ih]
  have hgen : ∀ {r m : ℕ}, r ≤ m → Odd (m - r) →
      2 * halfFloor (m - r) ≠ m - r ∧
        ∀ κ : ℕ, Even κ → ((m : ℂ) - (r : ℂ)) / 2 - (κ : ℂ) / 2 ≠ 0 := by
    intro r m hrm ⟨d, hd⟩
    refine ⟨by
      rw [hd, hodd_hf d]
      omega, fun κ ⟨k, hk⟩ heq ↦ ?_⟩
    rw [← Nat.cast_sub hrm, hd, hk] at heq
    have hcast : ((2 * d + 1 : ℕ) : ℂ) = ((2 * k : ℕ) : ℂ) := by
      push_cast at heq ⊢
      linear_combination 2 * heq
    have hnat : 2 * d + 1 = 2 * k := Nat.cast_injective hcast
    omega
  exact ⟨hgen, (hgen (by decide : 2 ≤ 5) ⟨1, by decide⟩).2⟩

end NumberTheory.Automorphic.BoundaryWeightValue
